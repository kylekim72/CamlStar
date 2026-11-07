(* fmatch.ml — see fmatch.mli. *)

open Ast

type ctor_info = {
  ci_datatype : string;
  ci_siblings : (lid * int) list;
  ci_fields   : typ list;
  ci_poly     : bool;
}

(* constructor name -> its info, from the module's inductive declarations *)
type ctx = (string, ctor_info) Hashtbl.t

(* A constructor's type is an arrow from its field types to the datatype. *)
let rec fields (ty : typ) : typ list =
  match ty with
  | T_arrow a -> a.adom :: fields a.acod
  | T_refine _ -> []

let ctx_of_module (m : modul) : ctx =
  let tbl = Hashtbl.create 16 in
  List.iter (fun se -> match se.sig_el with
    | Sig_inductive ind ->
      let siblings =
        List.map (fun dc -> (dc.dc_name, List.length (fields dc.dc_typ.ts_typ))) ind.ind_ctors in
      List.iter (fun dc ->
        Hashtbl.replace tbl dc.dc_name.bname
          { ci_datatype = ind.ind_name.bname; ci_siblings = siblings;
            ci_fields = fields dc.dc_typ.ts_typ; ci_poly = ind.ind_params <> [] })
        ind.ind_ctors
    | _ -> ()) m.mod_decls;
  tbl

let lookup_ctor (ctx : ctx) (c : string) : ctor_info option = Hashtbl.find_opt ctx c

(* B4: a `let` in formula position is substituted away, `let x = e in φ` ~> `φ[x := e]`:
   formulas are pure, so this is sound, and it is how every `if` arrives (`mk_if` binds
   a non-variable condition, `let s = c in match s with true -> … | false -> …`). A
   `let rec` or an `and` group stays (B9 rejects it). *)
type polarity = Pos | Neg

(* [elim ctx pol univ phi]: [phi] sits at polarity [pol] (Pos: asserted as is, a
   hypothesis or an axiom; Neg: under the query's negation, the goal), and [univ] says
   whether an enclosing quantifier is effectively universal (a user `∀` at Pos, a user
   `∃` at Neg). Only B6 depends on them. *)
let rec elim (ctx : ctx) (pol : polarity) (univ : bool) (phi : term) : term =
  match phi with
  | Tm_let ({ lb_rec = false; lbs = [ lb ] }, body) ->
    elim ctx pol univ (Subst.subst_term [ (lb.lb_name, lb.lb_def) ] body)
  | Tm_match (s, brs) when is_const_match brs -> const_match ctx pol univ s brs
  | Tm_match (s, brs) ->
    (match ctor_match ctx pol univ s brs with Some f -> f | None -> phi)
  | Tm_quant q ->
    let universal = (q.qk = Forall) = (pol = Pos) in
    Tm_quant { q with qbody = elim ctx pol (univ || universal) q.qbody }
  | Tm_app _ when not (is_atom phi) -> connective ctx pol univ phi
  | _ when is_atom phi ->
    (match split phi with
     | Some (Tm_let ({ lb_rec = false; lbs = [ lb ] }, b), hole) ->
       elim ctx pol univ (hole (Subst.subst_term [ (lb.lb_name, lb.lb_def) ] b))
     | Some (Tm_match (s, brs), hole) ->
       elim ctx pol univ (Tm_match (s, List.map (fun br -> { br with br_body = hole br.br_body }) brs))
     | _ -> phi)
  | _ -> phi

(* B8: the whole formula. A quantifier is entered with [univ] set when it is
   effectively universal (a `∀` at Pos, an `∃` at Neg, which the negation turns into a
   `∀`); a connective's operands get their polarity: `/\` and `\/` keep it, `~` and the
   left side of `==>` flip it. An operand of `<==>` has both polarities, so when one
   contains a `match` or `let` the `<==>` becomes `(a ==> b) /\ (b ==> a)`, in which
   each copy has one polarity and gets the form B6 chooses for it; without one it is
   left as it is. *)
and connective (ctx : ctx) (pol : polarity) (univ : bool) (phi : term) : term =
  let flip = function Pos -> Neg | Neg -> Pos in
  let el p t = elim ctx p univ t in
  match spine phi with
  | (Tm_fvar l, [ a; b ]) when l.bname = and_lid.bname -> mk_and (el pol a) (el pol b)
  | (Tm_fvar l, [ a; b ]) when l.bname = or_lid.bname -> mk_or (el pol a) (el pol b)
  | (Tm_fvar l, [ a; b ]) when l.bname = imp_lid.bname -> mk_imp (el (flip pol) a) (el pol b)
  | (Tm_fvar l, [ a ]) when l.bname = not_lid.bname -> mk_not (el (flip pol) a)
  | (Tm_fvar l, [ a; b ]) when l.bname = iff_lid.bname && (mentions_match a || mentions_match b) ->
    el pol (mk_and (mk_imp a b) (mk_imp b a))
  | _ -> phi

and mentions_match (t : term) : bool =
  match t with
  | Tm_match _ | Tm_let _ -> true
  | Tm_app (f, a) -> mentions_match f || mentions_match a
  | Tm_quant q -> mentions_match q.qbody
  | Tm_ascribed (e, _) -> mentions_match e
  | Tm_var _ | Tm_fvar _ | Tm_const _ | Tm_abs _ -> false

(* B7: an atom (a predicate application, an equality: anything but a connective or a
   quantifier, which B8 descends into) may contain a `match` or a `let` in a term
   position, `S (match n with …) = …`. The outermost leftmost one is moved out, the
   atom's context copied into each arm:
     P(…, match s with p_i -> e_i, …)  ~>  match s with p_i -> P(…, e_i, …)
     P(…, let x = e in b, …)           ~>  P(…, b[x := e], …)
   and the result, now a `match` in formula position, goes through B5/B6 at the same
   polarity (terms are pure, so the move is sound). Outermost first, so the lifted
   scrutinee mentions no variable bound inside the atom. The `match` is freshened
   before it is moved: B4 may have duplicated it, and the copies must not share
   pattern binders. Lambdas are not entered. The formula counterpart of 53a's
   `lift-match` for definition bodies. *)
and is_atom (phi : term) : bool =
  match phi with
  | Tm_quant _ -> false
  | Tm_app _ ->
    (match fst (spine phi) with
     | Tm_fvar l -> not (Smtlib.is_connective l.bname)
     | _ -> true)
  | _ -> true

and spine (t : term) : term * term list =
  let rec go t args = match t with Tm_app (f, a) -> go f (a :: args) | h -> (h, args) in
  go t []

(* the outermost leftmost `match` or `let` in a term position of [t], and the context
   around it as a function of what fills the hole *)
and split (t : term) : (term * (term -> term)) option =
  match t with
  | Tm_match _ | Tm_let _ -> Some (Subst.freshen_term t, fun h -> h)
  | Tm_app (f, a) ->
    (match split f with
     | Some (m, hole) -> Some (m, fun h -> Tm_app (hole h, a))
     | None ->
       (match split a with
        | Some (m, hole) -> Some (m, fun h -> Tm_app (f, hole h))
        | None -> None))
  | Tm_ascribed (e, ty) ->
    Option.map (fun (m, hole) -> (m, fun h -> Tm_ascribed (hole h, ty))) (split e)
  | Tm_var _ | Tm_fvar _ | Tm_const _ | Tm_abs _ | Tm_quant _ -> None

(* B5: a `match` whose arms are constants (`true`/`false`, an `int`, a `string`) and at
   most one default arm (`_` or a variable), without `when` guards (B9). The arms are
   tried in order, so each becomes `cond ==> body`, conjoined:
   - constant `k`: `s = k`, or `s` / `~s` for `true` / `false`. Distinct constants are
     disjoint, so no earlier arm needs excluding; a constant already seen is an
     unreachable arm and is dropped;
   - default: no earlier constant, `~(s = k1) /\ … `, with `x := s` for a variable
     pattern; the arms after it are unreachable.
   So `if c then φ else ψ` (after B4) is `(c ==> φ) /\ (~c ==> ψ)`. The bodies are in
   formula position and are rewritten in turn. *)
and is_const_match (brs : branch list) : bool =
  List.for_all (fun br -> br.br_when = None
                          && (match br.br_pat with P_cons _ -> false | _ -> true)) brs

and const_match (ctx : ctx) (pol : polarity) (univ : bool) (s : term) (brs : branch list)
  : term =
  let eliminate ctx body = elim ctx pol univ body in
  let cond k = match k with
    | C_bool true -> s
    | C_bool false -> mk_not s
    | k -> mk_eq s (Tm_const k) in
  let conj = function [] -> mk_true | c :: cs -> List.fold_left mk_and c cs in
  let guarded c body = match c with Tm_const (C_bool true) -> body | _ -> mk_imp c body in
  let rec go seen brs =
    match brs with
    | [] -> []
    | br :: rest ->
      (match br.br_pat with
       | P_const k when List.mem k seen -> go seen rest
       | P_const k -> guarded (cond k) (eliminate ctx br.br_body) :: go (k :: seen) rest
       | P_wild _ ->
         [ guarded (conj (List.rev_map (fun k -> mk_not (cond k)) seen)) (eliminate ctx br.br_body) ]
       | P_var x ->
         let body = Subst.subst_term [ (x, s) ] br.br_body in
         [ guarded (conj (List.rev_map (fun k -> mk_not (cond k)) seen)) (eliminate ctx body) ]
       | P_cons _ -> assert false) in
  conj (go [] brs)

(* B6: a `match` on a datatype's constructors (no `when` guard; flat sub-patterns, a
   nested one is left for B9 to report). Default arms are first expanded into
   constructor arms by [Exhaust.expand]; a repeated constructor is unreachable and
   dropped. Each arm `C x̄ -> φ` is then, with the field sorts T̄ from the table, one of
     ∧ form   ∀x̄:T̄. s = C x̄ ==> φ    (arms conjoined)
     ∨ form   ∃x̄:T̄. s = C x̄ /\ φ     (arms disjoined; a constructor no arm names gets
                                        `∃ȳ. s = C ȳ`, i.e. body `true`, as in the ∧ form)
   Both mean the `match` on every value that is a constructor (a real value always is),
   so either is sound anywhere; the choice keeps the quantifier inside the decidable
   fragment. The arm's quantifier must not become a universal the user did not write:
   - no enclosing universal: make it effectively existential, so it Skolemizes to ground
     constants: the ∨ form at Pos, the ∧ form at Neg (the negation turns its ∀ into ∃);
   - under an effective universal: make it effectively universal, merging with the
     user's quantifier, because an existential there is a Skolem *function* (a ∀∃
     alternation, a new sort edge): the ∧ form at Pos, the ∨ form at Neg.
   Hence the ∨ form exactly when [pol = Pos] differs from [univ]. A new `∀x:Int` (a
   constructor with an `int` field: EPR + quantified LIA) therefore appears only inside
   a universal the user wrote. [None] for what B9 reports instead: a `when` guard, a
   nested sub-pattern, an unknown constructor, a polymorphic datatype (its field sorts
   mention `'a`, which a VC does not instantiate). *)
and ctor_match (ctx : ctx) (pol : polarity) (univ : bool) (s : term) (brs : branch list)
  : term option =
  let first_ctor = List.find_map (fun br -> match br.br_pat with
    | P_cons (c, _) -> Some c.bname | _ -> None) brs in
  match Option.bind first_ctor (lookup_ctor ctx) with
  | None -> None
  | Some ci when ci.ci_poly || List.exists (fun br -> br.br_when <> None) brs -> None
  | Some ci ->
    let flat = function P_var x | P_wild x -> Some x | _ -> None in
    (* a constructor of this datatype, its sub-patterns all variables, as many as its
       fields (the checker accepts `S m when g m` as `S` applied to four patterns where
       `when` is not lexed as a keyword); anything else is left for B9 to report *)
    let arity c = List.assoc_opt c (List.map (fun ((l : lid), n) -> (l.bname, n)) ci.ci_siblings) in
    let arms = List.map (fun br -> match br.br_pat with
      | P_cons (c, subs) ->
        let xs = List.filter_map flat subs in
        if List.length xs = List.length subs && arity c.bname = Some (List.length subs)
        then Some (c.bname, xs, br.br_body) else None
      | _ -> None) (Exhaust.expand ci.ci_siblings s brs) in
    if List.mem None arms then None
    else
      let arms = List.fold_left (fun acc a -> match a with
        | Some (c, xs, b) when not (List.exists (fun (c', _, _) -> c' = c) acc) -> acc @ [ (c, xs, b) ]
        | _ -> acc) [] arms in
      let exists_form = (pol = Pos) <> univ in
      let arms =
        if not exists_form then arms
        else arms @ List.filter_map (fun ((c : lid), n) ->
            if List.exists (fun (c', _, _) -> c' = c.bname) arms then None
            else Some (c.bname, List.init n (fun _ -> fresh_var "_"), mk_true)) ci.ci_siblings in
      let arm (c, xs, body) =
        let fields = match lookup_ctor ctx c with Some ci -> ci.ci_fields | None -> [] in
        let eq = mk_eq s (mk_app (Tm_fvar (lid_of_str c)) (List.map (fun x -> Tm_var x) xs)) in
        let body = elim ctx pol univ body in
        if exists_form then
          let core = (match body with Tm_const (C_bool true) -> eq | _ -> mk_and eq body) in
          List.fold_right2 (fun x ty acc -> mk_exists x (Some ty) acc) xs fields core
        else
          List.fold_right2 (fun x ty acc -> mk_forall x (Some ty) acc) xs fields (mk_imp eq body) in
      let join op = function [] -> mk_true | a :: rest -> List.fold_left op a rest in
      Some (join (if exists_form then mk_or else mk_and) (List.map arm arms))

let eliminate (ctx : ctx) ?(under_universal = false) (pol : polarity) (phi : term) : term =
  elim ctx pol under_universal phi

(* ===== B9: what the rules leave is reported, never handed to ANF ===== *)

exception Unsupported of string

(* the first `match` or `let` left in a formula *)
let rec leftover (t : term) : term option =
  match t with
  | Tm_match _ | Tm_let _ -> Some t
  | Tm_app (f, a) -> (match leftover f with Some x -> Some x | None -> leftover a)
  | Tm_quant q -> leftover q.qbody
  | Tm_ascribed (e, _) -> leftover e
  | Tm_var _ | Tm_fvar _ | Tm_const _ | Tm_abs _ -> None

(* why the rules left it: the cases [elim] declines *)
let why (ctx : ctx) (t : term) : string =
  match t with
  | Tm_let ({ lb_rec = true; _ }, _) -> "a `let rec` inside a formula is not supported"
  | Tm_let _ -> "a `let … and …` inside a formula is not supported"
  | Tm_match (_, brs) when List.exists (fun br -> br.br_when <> None) brs ->
    "a `when` guard in a `match` inside a formula is not supported"
  | Tm_match (_, brs) ->
    (match List.find_map (fun br -> match br.br_pat with
       | P_cons (c, _) -> Some c.bname | _ -> None) brs with
     | None -> "this `match` inside a formula is not supported"
     | Some c ->
       (match lookup_ctor ctx c with
        | None -> Printf.sprintf "a `match` on `%s`, which is not a constructor of this module" c
        | Some ci when ci.ci_poly ->
          Printf.sprintf "a `match` on the polymorphic datatype `%s` inside a formula is not \
                          supported (the sorts of its fields are not known there); use a \
                          monomorphic copy of the type" ci.ci_datatype
        | Some _ ->
          "a `match` inside a formula with a nested pattern, or a constructor applied to \
           the wrong number of patterns, is not supported; match one constructor level at \
           a time"))
  | _ -> "this formula is not supported"

(* A VC is refuted as `axioms /\ hyps /\ ~goal`: its hypotheses and axioms are at Pos, its
   goal at Neg, none under a quantifier. Raises [Unsupported], naming the VC, if a
   `match` or `let` survives the rules (ANF would crash on it). *)
let eliminate_vc (ctx : ctx) (vc : Vc.t) : Vc.t =
  let vc' = { vc with Vc.hyps = List.map (eliminate ctx Pos) vc.Vc.hyps;
                      goal = eliminate ctx Neg vc.Vc.goal;
                      axioms = List.map (eliminate ctx Pos) vc.Vc.axioms } in
  List.iter (fun phi -> match leftover phi with
    | None -> ()
    | Some t ->
      raise (Unsupported (Printf.sprintf "%s: %s: %s"
        (string_of_range vc.Vc.range) vc.Vc.reason (why ctx t))))
    (vc'.Vc.goal :: vc'.Vc.hyps @ vc'.Vc.axioms);
  vc'
