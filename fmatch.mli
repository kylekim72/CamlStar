(* fmatch.mli — `match` and `if` in formula position (todo item 53b).

   A formula (an `ensures`, a refinement, an `assert`, an `assume`, and the hypotheses
   these become at call sites) may contain a `match` or an `if`; ANF reads neither and
   dies (`anf: unexpected node in formula position`). This pass rewrites them into
   connectives before ANF:
     match s with C x̄ -> φ | D -> ψ   ~>   (∀x̄. s = C x̄ ==> φ) /\ (s = D ==> ψ)
     if c then φ else ψ               ~>   (c ==> φ) /\ (~c ==> ψ)
   It runs once per VC, in [Smt.solve_module] before the first query, so the query,
   CEGQI and the countermodel all see the rewritten VC.

   Currently the identity (plan step B2). *)

(* What the rewrite needs to know about the module: its constructors. *)
type ctx

val ctx_of_module : Ast.modul -> ctx

(* A constructor, as the rewrite of a `match` on its datatype needs it: the datatype's
   name, all its constructors with their arities (what [Exhaust.expand] takes, to turn a
   default arm into constructor arms), this constructor's field types (the sorts of the
   `∀x̄` of its arm), and whether the datatype has type parameters (then a field type
   may mention `'a`, which a VC does not instantiate). *)
type ctor_info = {
  ci_datatype : string;
  ci_siblings : (Ast.lid * int) list;
  ci_fields   : Ast.typ list;
  ci_poly     : bool;
}

(* [lookup_ctor ctx c]: constructor [c] of the module, if it is one. *)
val lookup_ctor : ctx -> string -> ctor_info option

(* [eliminate ctx phi]: [phi] with every `match` and `if` in formula position rewritten
   into connectives. *)
val eliminate : ctx -> Ast.term -> Ast.term

(* [eliminate_vc ctx vc]: [eliminate] on the VC's hypotheses, goal and axioms (the
   `assume`d formulas are among the axioms). *)
val eliminate_vc : ctx -> Vc.t -> Vc.t
