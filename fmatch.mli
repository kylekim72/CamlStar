(* fmatch.mli — `match` and `if` in formula position (todo item 53b).

   A formula (an `ensures`, a refinement, an `assert`, an `assume`, and the hypotheses
   these become at call sites) may contain a `match` or an `if`; ANF reads neither and
   dies (`anf: unexpected node in formula position`). This pass rewrites them into
   connectives before ANF:
     match s with C x̄ -> φ | D -> ψ   ~>   (∀x̄. s = C x̄ ==> φ) /\ (s = D ==> ψ)
                                      or   (∃x̄. s = C x̄ /\ φ) \/ (s = D /\ ψ)
     if c then φ else ψ               ~>   (c ==> φ) /\ (~c ==> ψ)
   the constructor form chosen by polarity (see [eliminate]). It runs once per VC, in
   [Smt.solve_module] before the first query, so the query, CEGQI and the countermodel
   all see the rewritten VC; what it does not cover raises [Unsupported]. *)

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

(* Where a formula sits in the query `axioms /\ hyps /\ ~goal`: [Pos] asserted as is (a
   hypothesis, an axiom), [Neg] under the negation (the goal). *)
type polarity = Pos | Neg

(* [eliminate ctx ?under_universal pol phi]: [phi] with every `match` and `if` in
   formula position rewritten into connectives. A `match` on constructors becomes
   `∧ ∀x̄. s = C x̄ ==> φ` or `∨ ∃x̄. s = C x̄ /\ φ`, chosen so that the field quantifier is
   effectively existential (Skolemized to ground constants) unless the `match` is
   [under_universal] (inside a quantifier that is effectively universal at [pol]), where
   it is effectively universal and merges with that quantifier: the rewrite never adds
   a `∀∃` alternation, nor a universal (say over `Int`) the user did not write. *)
val eliminate : ctx -> ?under_universal:bool -> polarity -> Ast.term -> Ast.term

(* What the rewrite does not cover, reported instead of reaching ANF (where it would be
   `Fatal error: anf: unexpected node`): a `let rec` or `let … and …` in a formula, a
   `when` guard, a nested pattern or a constructor applied to the wrong number of
   patterns, a polymorphic datatype. The message starts with the VC's location and
   reason. *)
exception Unsupported of string

(* [eliminate_vc ctx vc]: [eliminate] on the VC's hypotheses (Pos), goal (Neg) and axioms
   (Pos; the `assume`d formulas are among them). Raises [Unsupported] if a `match` or
   `let` is left. *)
val eliminate_vc : ctx -> Vc.t -> Vc.t
