(* parse.ml — driver around the ocamllex lexer and Menhir parser. *)

exception Parse_error of string * Ast.range

let range_of (s : Lexing.position) (e : Lexing.position) : Ast.range =
  { Ast.file = s.pos_fname;
    rstart = (s.pos_lnum, s.pos_cnum - s.pos_bol);
    rend   = (e.pos_lnum, e.pos_cnum - e.pos_bol) }

(* What to add to "syntax error at "->"" when the rejected `->` is inside the formula of
   a lemma, where an arrow can only be a slip: for implication (`p -> q`, as in Coq or
   Lean), or after the variables of a quantifier (`forall (x:t) -> p`). [before] is the
   tokens read before the arrow, in order. The result is "" anywhere else, so that an
   arrow rejected for another reason gets no hint. *)
let arrow_hint (before : Parser.token list) : string =
  (* one entry per bracket still open, innermost first: is it the `(` of `Lemma(…)`,
     `(requires …)` or `(ensures …)`, and has it a `forall`/`exists` whose `.` has not
     come yet *)
  let rec go stack prev = function
    | [] -> stack
    | tok :: rest ->
      let stack =
        match tok, stack with
        | Parser.(LPAREN | LBRACE | LBRACK | LBRACK_AT_AT), _ ->
          (prev = Some Parser.LEMMA, false) :: stack
        | Parser.(RPAREN | RBRACE | RBRACK), _ :: outer -> outer
        | Parser.(REQUIRES | ENSURES), (_, q) :: outer when prev = Some Parser.LPAREN ->
          (true, q) :: outer
        | Parser.(FORALL | EXISTS), (f, _) :: outer -> (f, true) :: outer
        | Parser.DOT, (f, _) :: outer -> (f, false) :: outer
        | _ -> stack
      in
      go stack (Some tok) rest
  in
  match go [] None before with
  | (_, quantifier_open) :: _ as stack when List.exists fst stack ->
    if quantifier_open then
      ": the variables of a forall or exists are followed by a dot, as in `forall (x:t). p`"
    else ": inside a formula, implication is written `==>`"
  | _ -> ""

let parse_lexbuf (lexbuf : Lexing.lexbuf) : Ast.modul =
  (* the tokens the parser has read, the latest first; the last one is the one it
     rejected *)
  let read = ref [] in
  let next lb = let tok = Lexer.token lb in read := tok :: !read; tok in
  try Parser.modul next lexbuf with
  | Lexer.Lex_error (msg, pos) ->
    raise (Parse_error (msg, range_of pos pos))
  | Parser.Error ->
    let s = Lexing.lexeme_start_p lexbuf and e = Lexing.lexeme_end_p lexbuf in
    let hint =
      match !read with
      | Parser.ARROW :: before -> arrow_hint (List.rev before)
      | _ -> ""
    in
    raise (Parse_error
             (Printf.sprintf "syntax error at %S%s" (Lexing.lexeme lexbuf) hint, range_of s e))
  | Failure msg ->
    (* ill-formed construct raised from a semantic action *)
    let s = Lexing.lexeme_start_p lexbuf and e = Lexing.lexeme_end_p lexbuf in
    raise (Parse_error (msg, range_of s e))

let parse_string (src : string) : Ast.modul =
  let lexbuf = Lexing.from_string src in
  lexbuf.lex_curr_p <- { lexbuf.lex_curr_p with pos_fname = "<string>" };
  parse_lexbuf lexbuf

let parse_file (fn : string) : Ast.modul =
  let ic = open_in fn in
  Fun.protect ~finally:(fun () -> close_in ic) (fun () ->
    let lexbuf = Lexing.from_channel ic in
    lexbuf.lex_curr_p <- { lexbuf.lex_curr_p with pos_fname = fn };
    parse_lexbuf lexbuf)
