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
let rec eliminate (ctx : ctx) (phi : term) : term =
  match phi with
  | Tm_let ({ lb_rec = false; lbs = [ lb ] }, body) ->
    eliminate ctx (Subst.subst_term [ (lb.lb_name, lb.lb_def) ] body)
  | Tm_match (s, brs) when is_const_match brs -> const_match ctx s brs
  | _ -> phi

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

and const_match (ctx : ctx) (s : term) (brs : branch list) : term =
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

let eliminate_vc (ctx : ctx) (vc : Vc.t) : Vc.t =
  { vc with Vc.hyps = List.map (eliminate ctx) vc.Vc.hyps;
            goal = eliminate ctx vc.Vc.goal;
            axioms = List.map (eliminate ctx) vc.Vc.axioms }
