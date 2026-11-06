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

let () =
  if !failures > 0 then begin
    Printf.printf "%d failure(s)\n" !failures;
    exit 1
  end else print_endline "all passed"
