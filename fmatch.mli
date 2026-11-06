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

(* What the rewrite needs to know about the module (its constructors; plan step B3). *)
type ctx

val ctx_of_module : Ast.modul -> ctx

(* [eliminate ctx phi]: [phi] with every `match` and `if` in formula position rewritten
   into connectives. *)
val eliminate : ctx -> Ast.term -> Ast.term

(* [eliminate_vc ctx vc]: [eliminate] on the VC's hypotheses, goal and axioms (the
   `assume`d formulas are among the axioms). *)
val eliminate_vc : ctx -> Vc.t -> Vc.t
