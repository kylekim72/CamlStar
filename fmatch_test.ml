(* fmatch_test.ml — unit tests for fmatch.ml (todo item 53b): `match` and `if` in
   formula position rewritten into connectives. No solver involved.

   Usage: fmatch_test   (exits nonzero if a test fails) *)

open Ast

let failures = ref 0

let check_bool (name : string) (ok : bool) (detail : string) =
  if ok then Printf.printf "  PASS  %s\n" name
  else begin incr failures; Printf.printf "  FAIL  %s\n        %s\n" name detail end

(* [got] must be alpha-equal to [want]: the rewrite introduces fresh binders. *)
let check (name : string) (got : term) (want : term) =
  check_bool name (Subst.alpha_equal_term got want)
    (Printf.sprintf "got:  %s\n        want: %s" (string_of_term got) (string_of_term want))

(* The module and VCs of a source text, through the real pipeline. *)
let vcs_of (src : string) : modul * Vc.t list =
  let m = Infer.infer_module (Parse.parse_string src) in
  (m, Check.check_module m)

(* ===== B2: a formula without `match` or `if` is left unchanged ===== *)

let () =
  print_endline "unchanged without match/if:";
  let m, vcs = vcs_of {|
module Plain
type nat = | Z : nat | S : nat -> nat
let rec plus (x:nat) (y:nat) = match x with | Z -> y | S a -> S (plus a y)
assume plus_z : forall (n:nat). plus Z n = n
val plus_s : a:nat -> b:nat -> Lemma(ensures plus (S a) b = S (plus a b))
let plus_s a b = ()
|} in
  let ctx = Fmatch.ctx_of_module m in
  check_bool "the source has VCs" (vcs <> []) "no VC";
  List.iteri (fun i vc ->
    let vc' = Fmatch.eliminate_vc ctx vc in
    let same a b = List.length a = List.length b && List.for_all2 Subst.alpha_equal_term a b in
    check (Printf.sprintf "VC %d: goal" (i + 1)) vc'.Vc.goal vc.Vc.goal;
    check_bool (Printf.sprintf "VC %d: hypotheses" (i + 1)) (same vc'.Vc.hyps vc.Vc.hyps)
      "hypotheses changed";
    check_bool (Printf.sprintf "VC %d: axioms (the assume among them)" (i + 1))
      (same vc'.Vc.axioms vc.Vc.axioms && vc.Vc.axioms <> []) "axioms changed or missing")
    vcs

(* ===== B3: the constructor table ===== *)

let () =
  print_endline "constructor table:";
  let m, _ = vcs_of {|
module Ctors
type nat = | Z : nat | S : nat -> nat
type nlist = | NNil : nlist | NCons : nat -> nlist -> nlist
type colour = | Red : colour | Green : colour | Blue : colour
type list 'a = | Nil : list 'a | Cons : 'a -> list 'a -> list 'a
|} in
  let ctx = Fmatch.ctx_of_module m in
  let sibs ci = String.concat "; " (List.map (fun (l, n) -> Printf.sprintf "%s/%d" l.bname n)
                                      ci.Fmatch.ci_siblings) in
  let fields ci = String.concat "; " (List.map string_of_typ ci.Fmatch.ci_fields) in
  let base_name ty = match ty with
    | T_refine { rbase = B_app (l, _); _ } -> l.bname
    | T_refine { rbase = B_var tv; _ } -> "'" ^ tv.tvname
    | _ -> "?" in
  let expect name c ~datatype ~siblings ~field_bases ~poly =
    match Fmatch.lookup_ctor ctx c with
    | None -> check_bool name false (c ^ " not found")
    | Some ci ->
      let got_fields = List.map base_name ci.Fmatch.ci_fields in
      check_bool name
        (ci.Fmatch.ci_datatype = datatype && sibs ci = siblings
         && got_fields = field_bases && ci.Fmatch.ci_poly = poly)
        (Printf.sprintf "datatype %s, siblings [%s], fields [%s], poly %b"
           ci.Fmatch.ci_datatype (sibs ci) (fields ci) ci.Fmatch.ci_poly) in
  expect "S: recursive datatype, one field" "S"
    ~datatype:"nat" ~siblings:"Z/0; S/1" ~field_bases:[ "nat" ] ~poly:false;
  expect "Z: nullary, same siblings" "Z"
    ~datatype:"nat" ~siblings:"Z/0; S/1" ~field_bases:[] ~poly:false;
  expect "NCons: two fields, in order" "NCons"
    ~datatype:"nlist" ~siblings:"NNil/0; NCons/2" ~field_bases:[ "nat"; "nlist" ] ~poly:false;
  expect "Green: an enumeration, three siblings" "Green"
    ~datatype:"colour" ~siblings:"Red/0; Green/0; Blue/0" ~field_bases:[] ~poly:false;
  expect "Cons: polymorphic, a field of type 'a" "Cons"
    ~datatype:"list" ~siblings:"Nil/0; Cons/2" ~field_bases:[ "'a"; "list" ] ~poly:true;
  check_bool "not a constructor: none" (Fmatch.lookup_ctor ctx "len" = None) "found";
  check_bool "true is not in the table (booleans are constants, B5)"
    (Fmatch.lookup_ctor ctx "true" = None) "found"

(* ===== B4: a `let` in formula position ===== *)

let fv s = Tm_fvar (lid_of_str s)
let v x = Tm_var x
let app f args = mk_app f args
let let1 ?(rec_ = false) x def body =
  Tm_let ({ lb_rec = rec_;
            lbs = [ { lb_name = x; lb_scheme = None; lb_def = def; lb_measure = None } ] },
          body)
let arm pat body = { br_pat = pat; br_when = None; br_body = body }

let () =
  print_endline "let in a formula:";
  let ctx = Fmatch.ctx_of_module (fst (vcs_of "module E\n")) in
  let el = Fmatch.eliminate ctx in
  let x = fresh_var "x" and y = fresh_var "y" and s = fresh_var "s"
  and a = fresh_var "a" and b = fresh_var "b" in
  let le_xy = app (fv "le") [ v x; v y ] in

  (* let s = le x y in s  ~>  le x y *)
  check "let of a condition" (el (let1 s le_xy (v s))) le_xy;

  (* nested: let a = S x in let b = S a in b = S (S x)  ~>  S (S x) = S (S x) *)
  let ssx = app (fv "S") [ app (fv "S") [ v x ] ] in
  check "nested lets"
    (el (let1 a (app (fv "S") [ v x ]) (let1 b (app (fv "S") [ v a ]) (mk_eq (v b) ssx))))
    (mk_eq ssx ssx);

  (* the shape of an `if` (mk_if): the let goes, the condition becomes the scrutinee;
     the `match` itself stays until B5 *)
  let ifm sc = Tm_match (sc, [ arm (P_const (C_bool true)) (mk_eq (v x) (v y));
                               arm (P_const (C_bool false)) mk_true ]) in
  check "the shape of an if: the let goes" (el (let1 s le_xy (ifm (v s)))) (ifm le_xy);

  (* stays: a let rec (rejected at B9) *)
  let recl = let1 ~rec_:true s le_xy (v s) in
  check "a let rec stays" (el recl) recl

let () =
  if !failures > 0 then begin
    Printf.printf "%d failure(s)\n" !failures;
    exit 1
  end else print_endline "all passed"
