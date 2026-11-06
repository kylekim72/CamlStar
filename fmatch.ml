(* fmatch.ml — see fmatch.mli. *)

open Ast

type ctx = unit

let ctx_of_module (_ : modul) : ctx = ()

let eliminate (_ : ctx) (phi : term) : term = phi

let eliminate_vc (ctx : ctx) (vc : Vc.t) : Vc.t =
  { vc with Vc.hyps = List.map (eliminate ctx) vc.Vc.hyps;
            goal = eliminate ctx vc.Vc.goal;
            axioms = List.map (eliminate ctx) vc.Vc.axioms }
