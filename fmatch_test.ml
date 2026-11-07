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
  let el = Fmatch.eliminate ctx Fmatch.Neg in               (* B4 does not depend on polarity *)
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

  (* the let's variable used twice: both occurrences get the definition (the `if` shape,
     `let s = c in match s …`, is B5's first test) *)
  check "a variable used twice" (el (let1 s le_xy (mk_and (v s) (v s)))) (mk_and le_xy le_xy);

  (* stays: a let rec (rejected at B9) *)
  let recl = let1 ~rec_:true s le_xy (v s) in
  check "a let rec stays" (el recl) recl

(* ===== B5: constant patterns, `if` included ===== *)

let () =
  print_endline "constant patterns:";
  let ctx = Fmatch.ctx_of_module (fst (vcs_of "module E\n")) in
  let el = Fmatch.eliminate ctx Fmatch.Neg in               (* B5 makes no quantifier *)
  let x = fresh_var "x" and y = fresh_var "y" and s = fresh_var "s" and n = fresh_var "n"
  and m = fresh_var "m" and c = fresh_var "c" and d = fresh_var "d" in
  let p name = app (fv name) [ v x ] in                  (* formula placeholders *)
  let int k = Tm_const (C_int k) and tt = P_const (C_bool true) and ff = P_const (C_bool false) in
  let ifm sc a b = Tm_match (sc, [ arm tt a; arm ff b ]) in
  let le_xy = app (fv "le") [ v x; v y ] in

  (* an `if` as it arrives: let s = le x y in match s with true -> φ | false -> ψ
     ~>  (le x y ==> φ) /\ (~(le x y) ==> ψ) *)
  check "if: (c ==> φ) /\\ (~c ==> ψ)"
    (el (let1 s le_xy (ifm (v s) (p "phi") (p "psi"))))
    (mk_and (mk_imp le_xy (p "phi")) (mk_imp (mk_not le_xy) (p "psi")));

  (* bool with a default arm *)
  check "bool, default arm"
    (el (Tm_match (v c, [ arm tt (p "phi"); arm (P_wild (fresh_var "_")) (p "psi") ])))
    (mk_and (mk_imp (v c) (p "phi")) (mk_imp (mk_not (v c)) (p "psi")));

  (* int: two constants and a default
     ~>  (n = 0 ==> φ) /\ (n = 1 ==> χ) /\ (~(n = 0) /\ ~(n = 1) ==> ψ) *)
  check "int, two constants and a default"
    (el (Tm_match (v n, [ arm (P_const (C_int 0)) (p "phi"); arm (P_const (C_int 1)) (p "chi");
                          arm (P_wild (fresh_var "_")) (p "psi") ])))
    (mk_and (mk_and (mk_imp (mk_eq (v n) (int 0)) (p "phi"))
                    (mk_imp (mk_eq (v n) (int 1)) (p "chi")))
       (mk_imp (mk_and (mk_not (mk_eq (v n) (int 0))) (mk_not (mk_eq (v n) (int 1)))) (p "psi")));

  (* a variable default binds the scrutinee: match n with 0 -> φ | m -> m = m
     ~>  (n = 0 ==> φ) /\ (~(n = 0) ==> n = n) *)
  check "variable default: x := s"
    (el (Tm_match (v n, [ arm (P_const (C_int 0)) (p "phi"); arm (P_var m) (mk_eq (v m) (v m)) ])))
    (mk_and (mk_imp (mk_eq (v n) (int 0)) (p "phi"))
       (mk_imp (mk_not (mk_eq (v n) (int 0))) (mk_eq (v n) (v n))));

  (* a repeated constant is unreachable: match n with 0 -> φ | 0 -> χ | _ -> ψ *)
  check "repeated constant dropped"
    (el (Tm_match (v n, [ arm (P_const (C_int 0)) (p "phi"); arm (P_const (C_int 0)) (p "chi");
                          arm (P_wild (fresh_var "_")) (p "psi") ])))
    (mk_and (mk_imp (mk_eq (v n) (int 0)) (p "phi"))
       (mk_imp (mk_not (mk_eq (v n) (int 0))) (p "psi")));

  (* arms after a default are unreachable: match n with _ -> φ | 0 -> χ  ~>  φ *)
  check "default first: the rest dropped"
    (el (Tm_match (v n, [ arm (P_wild (fresh_var "_")) (p "phi"); arm (P_const (C_int 0)) (p "chi") ])))
    (p "phi");

  (* an `if` nested in an arm is rewritten too (arm bodies are formulas) *)
  check "nested if in an arm"
    (el (ifm (v c) (let1 s (v d) (ifm (v s) (p "phi") (p "psi"))) (p "chi")))
    (mk_and (mk_imp (v c) (mk_and (mk_imp (v d) (p "phi")) (mk_imp (mk_not (v d)) (p "psi"))))
       (mk_imp (mk_not (v c)) (p "chi")));

  (* left alone here: constructor patterns of a type this module does not declare (B6
     needs the constructor table), a `when` guard (B9) *)
  let cons_m = Tm_match (v n, [ arm (P_cons (lid_of_str "Z", [])) (p "phi");
                                arm (P_cons (lid_of_str "S", [ P_var m ])) (p "psi") ]) in
  check "constructors not in the table: unchanged" (el cons_m) cons_m;
  let guarded = Tm_match (v n, [ { (arm (P_const (C_int 0)) (p "phi")) with br_when = Some (v c) };
                                 arm (P_wild (fresh_var "_")) (p "psi") ]) in
  check "a when guard: unchanged (B9)" (el guarded) guarded

(* ===== B6: constructor patterns, the form chosen by polarity ===== *)

(* does [t] contain a quantifier of kind [qk]? *)
let rec has_quant (qk : quantifier) (t : term) : bool =
  match t with
  | Tm_quant q -> q.qk = qk || has_quant qk q.qbody
  | Tm_app (f, a) -> has_quant qk f || has_quant qk a
  | Tm_abs a -> has_quant qk a.xbody
  | Tm_let (lbs, b) -> List.exists (fun lb -> has_quant qk lb.lb_def) lbs.lbs || has_quant qk b
  | Tm_match (s, brs) -> has_quant qk s || List.exists (fun br -> has_quant qk br.br_body) brs
  | Tm_ascribed (e, _) -> has_quant qk e
  | Tm_var _ | Tm_fvar _ | Tm_const _ -> false

let () =
  print_endline "constructor patterns:";
  let m0, _ = vcs_of {|
module Ctors
type nat = | Z : nat | S : nat -> nat
type nlist = | NNil : nlist | NCons : nat -> nlist -> nlist
type item = | Empty : item | Count : int -> item
type list 'a = | Nil : list 'a | Cons : 'a -> list 'a -> list 'a
|} in
  let ctx = Fmatch.ctx_of_module m0 in
  let neg = Fmatch.eliminate ctx Fmatch.Neg and pos = Fmatch.eliminate ctx Fmatch.Pos in
  let pos_u = Fmatch.eliminate ctx ~under_universal:true Fmatch.Pos
  and neg_u = Fmatch.eliminate ctx ~under_universal:true Fmatch.Neg in
  let nat = Some (mk_base (B_app (lid_of_str "nat", [])))
  and nlist = Some (mk_base (B_app (lid_of_str "nlist", []))) and int = Some t_int in
  let n = fresh_var "n" and m = fresh_var "m" and l = fresh_var "l" and x = fresh_var "x"
  and r = fresh_var "r" and it = fresh_var "it" and k = fresh_var "k" and y = fresh_var "y"
  and c = fresh_var "c" in
  let p name args = app (fv name) args in                  (* formula placeholders *)
  let pc name subs = P_cons (lid_of_str name, subs) in
  let z = fv "Z" and s_ t = app (fv "S") [ t ] in

  (* match n with Z -> P | S m -> Q m *)
  let nat_m = Tm_match (v n, [ arm (pc "Z" []) (p "P" []); arm (pc "S" [ P_var m ]) (p "Q" [ v m ]) ]) in
  let and_form = mk_and (mk_imp (mk_eq (v n) z) (p "P" []))
                   (mk_forall m nat (mk_imp (mk_eq (v n) (s_ (v m))) (p "Q" [ v m ]))) in
  let or_form = mk_or (mk_and (mk_eq (v n) z) (p "P" []))
                  (mk_exists m nat (mk_and (mk_eq (v n) (s_ (v m))) (p "Q" [ v m ]))) in
  check "goal (Neg): ∧ ∀, Skolemized under the negation" (neg nat_m) and_form;
  check "hypothesis (Pos): ∨ ∃, Skolemized" (pos nat_m) or_form;
  check "hypothesis under a user ∀: ∧ ∀, merged, no ∀∃" (pos_u nat_m) and_form;
  check "goal under a user ∃ (universal once negated): ∨ ∃" (neg_u nat_m) or_form;

  (* a default arm, expanded into the missing constructor with fresh fields:
     match l with NNil -> P | _ -> Q  ~>  (l = NNil ==> P) /\ ∀x:nat ∀r:nlist. l = NCons x r ==> Q *)
  check "default arm: expanded, field sorts nat and nlist"
    (neg (Tm_match (v l, [ arm (pc "NNil" []) (p "P" []); arm (P_wild (fresh_var "_")) (p "Q" []) ])))
    (mk_and (mk_imp (mk_eq (v l) (fv "NNil")) (p "P" []))
       (mk_forall x nat (mk_forall r nlist
          (mk_imp (mk_eq (v l) (app (fv "NCons") [ v x; v r ])) (p "Q" [])))));

  (* not exhaustive: the ∨ form adds the constructor no arm names (body `true`), so it
     agrees with the ∧ form, where that constructor is simply unconstrained *)
  let only_s = Tm_match (v n, [ arm (pc "S" [ P_var m ]) (p "Q" [ v m ]) ]) in
  check "missing constructor, Pos: `\\/ n = Z` added"
    (pos only_s)
    (mk_or (mk_exists m nat (mk_and (mk_eq (v n) (s_ (v m))) (p "Q" [ v m ]))) (mk_eq (v n) z));
  check "missing constructor, Neg: nothing added"
    (neg only_s) (mk_forall m nat (mk_imp (mk_eq (v n) (s_ (v m))) (p "Q" [ v m ])));

  (* an int field (EPR + LIA): outside any user quantifier no ∀ is made, the field is a
     ground Skolem constant; only under a user's universal does a ∀k:int appear, merged *)
  let item_m = Tm_match (v it, [ arm (pc "Empty" []) (p "R" []); arm (pc "Count" [ P_var k ]) (p "P" [ v k ]) ]) in
  check_bool "int field, hypothesis: no ∀ (∃k:int, Skolemized)"
    (not (has_quant Forall (pos item_m)) && has_quant Exists (pos item_m)) (string_of_term (pos item_m));
  check_bool "int field, goal: only ∀ under the negation (∃ once negated)"
    (not (has_quant Exists (neg item_m))) (string_of_term (neg item_m));
  check "int field, hypothesis under a user ∀: ∀k:int, merged"
    (pos_u item_m)
    (mk_and (mk_imp (mk_eq (v it) (fv "Empty")) (p "R" []))
       (mk_forall k int (mk_imp (mk_eq (v it) (app (fv "Count") [ v k ])) (p "P" [ v k ]))));

  (* a match in an arm is rewritten at the same polarity *)
  check "nested match in an arm"
    (neg (Tm_match (v l, [ arm (pc "NNil" []) (p "P" []);
                           arm (pc "NCons" [ P_var x; P_var r ])
                             (Tm_match (v x, [ arm (pc "Z" []) (p "Q" []);
                                               arm (pc "S" [ P_var y ]) (p "R" [ v y ]) ])) ])))
    (mk_and (mk_imp (mk_eq (v l) (fv "NNil")) (p "P" []))
       (mk_forall x nat (mk_forall r nlist
          (mk_imp (mk_eq (v l) (app (fv "NCons") [ v x; v r ]))
             (mk_and (mk_imp (mk_eq (v x) z) (p "Q" []))
                (mk_forall y nat (mk_imp (mk_eq (v x) (s_ (v y))) (p "R" [ v y ]))))))));

  (* a repeated constructor is unreachable *)
  check "repeated constructor dropped"
    (neg (Tm_match (v n, [ arm (pc "Z" []) (p "P" []); arm (pc "Z" []) (p "Q" []);
                           arm (pc "S" [ P_var m ]) (p "R" [ v m ]) ])))
    (mk_and (mk_imp (mk_eq (v n) z) (p "P" []))
       (mk_forall m nat (mk_imp (mk_eq (v n) (s_ (v m))) (p "R" [ v m ]))));

  (* left for B9: a polymorphic datatype, a when guard *)
  let poly = Tm_match (v l, [ arm (pc "Nil" []) (p "P" []); arm (pc "Cons" [ P_var x; P_var r ]) (p "Q" []) ]) in
  check "polymorphic datatype: unchanged (B9)" (neg poly) poly;
  let guarded = Tm_match (v n, [ { (arm (pc "Z" []) (p "P" [])) with br_when = Some (v c) };
                                 arm (pc "S" [ P_var m ]) (p "Q" []) ]) in
  check "a when guard: unchanged (B9)" (neg guarded) guarded

(* ===== B7: a `match` or `let` inside an atom ===== *)

(* does a `match` or `let` remain anywhere in [t]? *)
let rec has_match_or_let (t : term) : bool =
  match t with
  | Tm_match _ | Tm_let _ -> true
  | Tm_app (f, a) -> has_match_or_let f || has_match_or_let a
  | Tm_quant q -> has_match_or_let q.qbody
  | Tm_abs a -> has_match_or_let a.xbody
  | Tm_ascribed (e, _) -> has_match_or_let e
  | Tm_var _ | Tm_fvar _ | Tm_const _ -> false

let () =
  print_endline "lifting out of an atom:";
  let m0, _ = vcs_of {|
module Atoms
type nat = | Z : nat | S : nat -> nat
|} in
  let ctx = Fmatch.ctx_of_module m0 in
  let neg = Fmatch.eliminate ctx Fmatch.Neg and pos = Fmatch.eliminate ctx Fmatch.Pos in
  let nat = Some (mk_base (B_app (lid_of_str "nat", []))) in
  let n = fresh_var "n" and m = fresh_var "m" and k = fresh_var "k" and x = fresh_var "x"
  and y = fresh_var "y" and a = fresh_var "a" and c = fresh_var "c" and s = fresh_var "s" in
  let pc name subs = P_cons (lid_of_str name, subs) in
  let z = fv "Z" and s_ t = app (fv "S") [ t ] in
  let pred_n = Tm_match (v n, [ arm (pc "Z" []) z; arm (pc "S" [ P_var m ]) (v m) ]) in

  (* case 5's shape: S (match n with Z -> Z | S m -> m) = k *)
  let atom = mk_eq (s_ pred_n) (v k) in
  check "goal: lifted, then the ∧ form"
    (neg atom)
    (mk_and (mk_imp (mk_eq (v n) z) (mk_eq (s_ z) (v k)))
       (mk_forall m nat (mk_imp (mk_eq (v n) (s_ (v m))) (mk_eq (s_ (v m)) (v k)))));
  check "hypothesis: lifted, then the ∨ form"
    (pos atom)
    (mk_or (mk_and (mk_eq (v n) z) (mk_eq (s_ z) (v k)))
       (mk_exists m nat (mk_and (mk_eq (v n) (s_ (v m))) (mk_eq (s_ (v m)) (v k)))));

  (* a let in a term position is substituted: le (let a = S x in a) y  ~>  le (S x) y *)
  check "let inside an atom"
    (neg (app (fv "le") [ let1 a (s_ (v x)) (v a); v y ]))
    (app (fv "le") [ s_ (v x); v y ]);

  (* an if inside an atom (let s = c in match s …): f (if c then x else y) = k
     ~>  (c ==> f x = k) /\ (~c ==> f y = k) *)
  let if_cy = let1 s (v c) (Tm_match (v s, [ arm (P_const (C_bool true)) (v x);
                                             arm (P_const (C_bool false)) (v y) ])) in
  check "if inside an atom"
    (neg (mk_eq (app (fv "f") [ if_cy ]) (v k)))
    (mk_and (mk_imp (v c) (mk_eq (app (fv "f") [ v x ]) (v k)))
       (mk_imp (mk_not (v c)) (mk_eq (app (fv "f") [ v y ]) (v k))));

  (* case 5 in full, a match on each side: nothing of either remains *)
  let rhs = Tm_match (v n, [ arm (pc "Z" []) (s_ z); arm (pc "S" [ P_var (fresh_var "m") ]) (v n) ]) in
  let both = neg (mk_eq (s_ pred_n) rhs) in
  check_bool "two matches in one atom: both lifted" (not (has_match_or_let both))
    (string_of_term both);

  (* a match duplicated by B4's substitution (let a = match … in a = a): the copies are
     freshened when lifted, and nothing remains *)
  let dup = neg (let1 a pred_n (mk_eq (v a) (v a))) in
  check_bool "a match duplicated by a let: lifted, nothing remains" (not (has_match_or_let dup))
    (string_of_term dup);

  (* a connective is not an atom: B7 leaves it; B8 descends into it (next section) *)
  ignore (mk_and (v c) (mk_eq (s_ pred_n) (v k)))

(* ===== B8: the whole formula, polarity through connectives and quantifiers ===== *)

let () =
  print_endline "the whole formula:";
  let m0, _ = vcs_of {|
module Whole
type nat = | Z : nat | S : nat -> nat
|} in
  let ctx = Fmatch.ctx_of_module m0 in
  let neg = Fmatch.eliminate ctx Fmatch.Neg and pos = Fmatch.eliminate ctx Fmatch.Pos in
  let nat = Some (mk_base (B_app (lid_of_str "nat", []))) in
  let n = fresh_var "n" and m = fresh_var "m" and k = fresh_var "k" and a = fresh_var "a" in
  let pc name subs = P_cons (lid_of_str name, subs) in
  let z = fv "Z" and s_ t = app (fv "S") [ t ] in
  let p name args = app (fv name) args in
  (* match t with Z -> P t | S m -> Q m, and its two forms *)
  let mt t = Tm_match (t, [ arm (pc "Z" []) (p "P" [ t ]); arm (pc "S" [ P_var m ]) (p "Q" [ v m ]) ]) in
  let and_f t = mk_and (mk_imp (mk_eq t z) (p "P" [ t ]))
                  (mk_forall m nat (mk_imp (mk_eq t (s_ (v m))) (p "Q" [ v m ]))) in
  let or_f t = mk_or (mk_and (mk_eq t z) (p "P" [ t ]))
                 (mk_exists m nat (mk_and (mk_eq t (s_ (v m))) (p "Q" [ v m ]))) in
  let av = p "A" [] in

  (* /\ and \/ keep the polarity *)
  check "goal: A /\\ match  ~>  A /\\ (∧ form)" (neg (mk_and av (mt (v n)))) (mk_and av (and_f (v n)));
  check "hypothesis: A \\/ match  ~>  A \\/ (∨ form)" (pos (mk_or av (mt (v n)))) (mk_or av (or_f (v n)));
  (* ~ flips it *)
  check "goal: ~match  ~>  ~(∨ form)" (neg (mk_not (mt (v n)))) (mk_not (or_f (v n)));
  (* the left side of ==> is flipped, the right kept *)
  check "goal: match ==> match  ~>  (∨ form) ==> (∧ form)"
    (neg (mk_imp (mt (v n)) (mt (v a)))) (mk_imp (or_f (v n)) (and_f (v a)));

  (* quantifiers: effectively universal (∀ at Pos, ∃ at Neg) sets under_universal *)
  check "goal: ∀k. match k  ~>  ∀k. (∧ form) (∃ once negated: ground)"
    (neg (mk_forall k nat (mt (v k)))) (mk_forall k nat (and_f (v k)));
  check "hypothesis: ∀k. match k  ~>  ∀k. (∧ form) (merged, no ∀∃)"
    (pos (mk_forall k nat (mt (v k)))) (mk_forall k nat (and_f (v k)));
  check "goal: ∃k. match k  ~>  ∃k. (∨ form) (∀ once negated: merged)"
    (neg (mk_exists k nat (mt (v k)))) (mk_exists k nat (or_f (v k)));
  check "hypothesis: ∃k. match k  ~>  ∃k. (∨ form) (ground)"
    (pos (mk_exists k nat (mt (v k)))) (mk_exists k nat (or_f (v k)));
  (* the polarity at the quantifier counts, not at the top: ~∀ in a goal is a ∀ at Pos *)
  check "goal: ~(∀k. match k)  ~>  ~(∀k. (∧ form))"
    (neg (mk_not (mk_forall k nat (mt (v k))))) (mk_not (mk_forall k nat (and_f (v k))));

  (* <==> with a match: split into both implications, each copy in its own polarity *)
  check "goal: A <==> match  ~>  (A ==> ∧ form) /\\ (∨ form ==> A)"
    (neg (app (Tm_fvar iff_lid) [ av; mt (v n) ]))
    (mk_and (mk_imp av (and_f (v n))) (mk_imp (or_f (v n)) av));
  let plain_iff = app (Tm_fvar iff_lid) [ av; p "B" [] ] in
  check "<==> without a match: unchanged" (neg plain_iff) plain_iff;

  (* an if inside a conjunction (match_formula.cst's case 8) *)
  check_bool "an if inside /\\: nothing remains"
    (not (has_match_or_let (neg (mk_and av (let1 a (p "c" []) (Tm_match (v a,
       [ arm (P_const (C_bool true)) (p "P" []); arm (P_const (C_bool false)) mk_true ])))))))
    "a match or let remains"

(* ===== B9: what the rules do not cover is reported ===== *)

let () =
  print_endline "unsupported, reported:";
  let rejects name src want =
    let m, vcs = vcs_of src in
    let ctx = Fmatch.ctx_of_module m in
    match List.map (Fmatch.eliminate_vc ctx) vcs with
    | _ -> check_bool name false "accepted"
    | exception Fmatch.Unsupported msg ->
      let contains s sub =
        let n = String.length sub in
        let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
        go 0 in
      check_bool name (contains msg want) ("message: " ^ msg) in
  let nat = "type nat = | Z : nat | S : nat -> nat\n" in
  rejects "a polymorphic datatype" ("module Pl\n" ^ nat ^ {|
type list 'a = | Nil : list 'a | Cons : 'a -> list 'a -> list 'a
val p : l:list nat -> Lemma(ensures (match l with | Nil -> true | Cons x r -> true))
let p l = ()
|}) "definition of p: a `match` on the polymorphic datatype `list` inside a formula";
  rejects "a let rec in a formula" ("module Lr\n" ^ nat ^ {|
val r : n:nat -> Lemma(ensures (let rec id (x:nat) = x in id n) = n)
let r n = ()
|}) "definition of r: a `let rec` inside a formula is not supported";
  rejects "a nested pattern" ("module Ne\n" ^ nat ^ {|
val q : n:nat -> Lemma(ensures (match n with | S (S m) -> true | _ -> true))
let q n = ()
|}) "definition of q: a `match` inside a formula with a nested pattern";
  (* `when` is not a keyword on this base: `S m when isz m` is `S` applied to four
     patterns, which the checker accepts; reported, not a crash in fold_right2 *)
  rejects "a constructor with the wrong number of patterns" ("module G\n" ^ nat ^ {|
let isz (m:nat) = match m with | Z -> true | S k -> false
val g : n:nat -> Lemma(ensures (match n with | S m when isz m -> true | _ -> true))
let g n = ()
|}) "or a constructor applied to the wrong number of patterns";
  (* and what is covered raises nothing: the test file's ten cases *)
  let m, vcs = vcs_of {|
module Ok
type nat = | Z : nat | S : nat -> nat
let pred (n:nat) = match n with | Z -> Z | S m -> m
val pred_spec : n:nat -> Lemma(ensures (match n with | Z -> pred n = Z | S m -> pred n = m))
let pred_spec n = ()
|} in
  let ctx = Fmatch.ctx_of_module m in
  check_bool "a covered match: no error"
    (match List.map (Fmatch.eliminate_vc ctx) vcs with _ -> true | exception Fmatch.Unsupported _ -> false)
    "raised"

let () =
  if !failures > 0 then begin
    Printf.printf "%d failure(s)\n" !failures;
    exit 1
  end else print_endline "all passed"
