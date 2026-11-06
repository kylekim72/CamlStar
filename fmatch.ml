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

let eliminate (_ : ctx) (phi : term) : term = phi

let eliminate_vc (ctx : ctx) (vc : Vc.t) : Vc.t =
  { vc with Vc.hyps = List.map (eliminate ctx) vc.Vc.hyps;
            goal = eliminate ctx vc.Vc.goal;
            axioms = List.map (eliminate ctx) vc.Vc.axioms }
