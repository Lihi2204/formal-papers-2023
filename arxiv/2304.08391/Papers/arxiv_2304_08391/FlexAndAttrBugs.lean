module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Reimplementing Mizar in
   Rust", arXiv:2304.08391, https://arxiv.org/abs/2304.08391. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08391.Analyzer
public import Papers.arxiv_2304_08391.Requirements

import Mathlib.Tactic.Linarith

/-!
# Mizar Soundness Bugs: Exhibits 3, 4, and 5 (Flex-And Bugs & Non-Existent Attributes)

This module formalizes Sections 5.3, 5.4, and 5.5 of Mario Carneiro, *Reimplementing Mizar in Rust*
(`arXiv:2304.08391`, `main.tex:502-575`):

1. **Exhibit 3 — Flex-and unfolding (`main.tex:502-516`)**:
   - Models Mizar's internal forall-expansion of flex-and
     `∀ i : Nat, ¬(a ≤ i ∧ i ≤ b ∧ ¬φ(i))` using `mkNeg` and `mkConj` from `Syntax`.
   - Proves that on `φ(i) = (i = 1 ∨ 1 = 1)`, double-negation cancellation and conjunction
     flattening produce a **4-element** conjunction `[1 ≤ i, i ≤ 2, ¬(i = 1), ¬(1 = 1)]`
     (`main.tex:515`).
   - Formalizes Mizar's buggy unfolder (extracting only index `2`, yielding `1 = 1 ∧ 2 = 1`) and
     proves it derives `False` (`exhibit3_buggyUnfold_unsound`), while the repaired unfolder
     negating `cs.drop 2` is sound for all formulas `φ` (`exhibit3_soundUnfold_sound`).
2. **Exhibit 4 — Flex-and substitution (`main.tex:517-549`)**:
   - Models the 5-component internal flex-and record `(a, b, expansion, φ(a), φ(b))` and
     Mizar's endpoint-only equality check (`main.tex:538`, `main.tex:544`).
   - Proves that `⋀_{i=1+1}^{2+2} (i ≠ 3)` (false) and `⋀_{i=1}^{2} (i + i ≠ 3)` (true) share
     identical endpoints `1+1 ≠ 3` and `2+2 ≠ 3`, deriving `False` from endpoint-only equality
     (`exhibit4_endpointEq_unsound`), together with the sound index-shift equivalence
     `⋀_{i=a+c}^{b+c} φ(i) ↔ ⋀_{i=a}^{b} φ(i + c)` (`main.tex:548`).
3. **Exhibit 5 — Honorable mention: attributes that don't exist (`main.tex:550-575`)**:
   - Proves the true `ZFSet` theorem `for x, B being set, A being Element of bool B st x in A
     holds x in B` (`main.tex:560`) along the exact 3-step inference chain (`main.tex:564-568`).
   - Formalizes the double-bug cancellation on requirement index `0` when `BOOLE` is absent, and
     proves that restoring the nonzero guard requires `requirements BOOLE;` (`main.tex:570-574`).

## Main definitions

- `Papers.arxiv_2304_08391.natCoreModel`, `flexForallExpansion`, `buggyUnfoldFlexAnd`,
  `soundUnfoldFlexAnd`.
- `Papers.arxiv_2304_08391.FlexAndRecord`, `FlexAndRecord.endpointEq`,
  `exhibit4F1`, `exhibit4F2`.
- `Papers.arxiv_2304_08391.ReqEnv`, `buggyStep2AddNonEmpty`, `buggyStep3FindsNonEmpty`,
  `guardedStep2AddNonEmpty`, `guardedStep3FindsNonEmpty`.

## Main results

- `Papers.arxiv_2304_08391.exhibit3_flattening_four_conjuncts`,
  `exhibit3_buggyUnfold_unsound`, `exhibit3_soundUnfold_sound` (`main.tex:502-516`).
- `Papers.arxiv_2304_08391.exhibit4_partA`, `exhibit4_endpointEq_unsound`,
  `exhibit4_flexConj_shift_iff` (`main.tex:517-549`).
- `Papers.arxiv_2304_08391.exhibit5_mem_of_element_powerset`, `exhibit5_step2`,
  `exhibit5_step3`, `exhibit5_double_bug_cancellation`, `exhibit5_guarded_requires_boole`
  (`main.tex:550-575`).
-/

public section

namespace Papers.arxiv_2304_08391

universe u

/-! ### Standard `ℕ` arithmetic model for Exhibits 3 and 4 -/

/-- Standard `CoreModel ℕ` interpreting:
- numerals by `id`, `leNat` by `≤`,
- functor `0` as binary addition `+`,
- predicate `0` as `=`, predicate `1` as `≤`,
- mode `0` as `Nat` (`True`). -/
public def natCoreModel : CoreModel ℕ where
  defaultVal := 0
  ofNat := id
  leNat := fun x y ↦ x ≤ y
  funInterp := fun _ id args ↦
    match id, args with
    | 0, [x, y] => x + y
    | _, _ => 0
  predInterp := fun _ id args ↦
    match id, args with
    | 0, [x, y] => x = y
    | 1, [x, y] => x ≤ y
    | _, _ => False
  attrInterp := fun _ _ _ ↦ False
  baseTypeInterp := fun _ id _ _ ↦
    match id with
    | 0 => True
    | _ => False
  fraenkelOp := fun _ ↦ 0

/-- Empty evaluation environment on `ℕ`. -/
public def natEmptyEnv : Env ℕ where
  locus := fun _ ↦ 0
  bound := []
  const := fun _ ↦ 0
  infConst := fun _ ↦ 0
  equivClass := fun _ ↦ 0

/-- Mode `Nat` in `natCoreModel`. -/
@[expose]
public def natMode : MizarType :=
  .mk [] .mode 0 []

/-- Term `t₁ + t₂` in `natCoreModel`. -/
@[expose]
public def addTerm (t₁ t₂ : Term) : Term :=
  .functor .regular 0 [t₁, t₂]

/-- Formula `t₁ = t₂` in `natCoreModel`. -/
@[expose]
public def eqForm (t₁ t₂ : Term) : Formula :=
  .pred .regular 0 [t₁, t₂]

/-- Formula `t₁ ≤ t₂` in `natCoreModel`. -/
@[expose]
public def leForm (t₁ t₂ : Term) : Formula :=
  .pred .regular 1 [t₁, t₂]

@[simp]
private theorem natCoreModel_ofNat (n : ℕ) : natCoreModel.ofNat n = n := rfl

@[simp]
private theorem natCoreModel_add (k : FunctorKind) (x y : ℕ) :
    natCoreModel.funInterp k 0 [x, y] = x + y := rfl

@[simp]
private theorem natCoreModel_eq (k : PredKind) (x y : ℕ) :
    natCoreModel.predInterp k 0 [x, y] ↔ x = y := Iff.rfl

@[simp]
private theorem natCoreModel_le (k : PredKind) (x y : ℕ) :
    natCoreModel.predInterp k 1 [x, y] ↔ x ≤ y := Iff.rfl

@[simp]
private theorem natCoreModel_natMode (ρ : Env ℕ) (x : ℕ) :
    evalType natCoreModel ρ natMode x ↔ True := by
  simp [natMode, natCoreModel]

/-! ### Exhibit 3: Flex-and unfolding (`main.tex:502-516`) -/

/-- Mizar's internal forall-expansion of `⋀_{i=a}^b φ(i)` in negation-and-flattened-conjunction
normal form: `∀ i : Nat, ¬(a ≤ i ∧ i ≤ b ∧ ¬φ(i))` (`main.tex:515`). -/
@[expose]
public def flexForallExpansion (a b : Term) (φ : Formula) : Formula :=
  .forall_ natMode
    (mkNeg (mkConj [leForm a (.var .bound 0), leForm (.var .bound 0) b, mkNeg φ]))

/-- The body formula `(b₀ = 1) ∨ (1 = 1)` from Exhibit 3 (`main.tex:506`). -/
@[expose]
public def exhibit3Body : Formula :=
  mkOr (eqForm (.var .bound 0) (.numeral 1)) (eqForm (.numeral 1) (.numeral 1))

/-- Exact flattening phenomenon of Exhibit 3 (`main.tex:515`):
in Mizar's internal representation, `flexForallExpansion 1 2 ((i = 1) ∨ (1 = 1))` cancels double
negation and flattens the inner conjunction into **4** conjuncts
`[1 ≤ b₀, b₀ ≤ 2, ¬(b₀ = 1), ¬(1 = 1)]`. -/
public theorem exhibit3_flattening_four_conjuncts :
    flexForallExpansion (.numeral 1) (.numeral 2) exhibit3Body =
      .forall_ natMode (.neg (.conj
        [ leForm (.numeral 1) (.var .bound 0),
          leForm (.var .bound 0) (.numeral 2),
          .neg (eqForm (.var .bound 0) (.numeral 1)),
          .neg (eqForm (.numeral 1) (.numeral 1)) ])) := rfl

/-- Instantiate a body formula `body(b₀)` at every numeral `i ∈ [a, b]` and conjoin them. -/
@[expose]
public def unfoldBodyRange (a b : ℕ) (body : Formula) : Formula :=
  mkConj ((List.range (b + 1 - a)).map (fun k ↦ instBound0Formula (.numeral (a + k)) body))

/-- Buggy Mizar flex-and unfolder (`main.tex:515`): inspects the forall-expansion
`∀ i : Nat, ¬(⋀ cs)` and extracts **only the 3rd conjunct** (`cs[2]?`), forgetting all
subsequent conjuncts created by conjunction flattening! -/
@[expose]
public def buggyUnfoldFlexAnd (a b : ℕ) : Formula → Option Formula
  | .forall_ _ (.neg (.conj cs)) =>
    match cs[2]? with
    | some third => some (unfoldBodyRange a b (mkNeg third))
    | none => none
  | _ => none

/-- Repaired flex-and unfolder (`main.tex:515`): extracts the **entire tail** `cs.drop 2` past
the two bound inequalities and negates their conjunction `¬(⋀ (cs.drop 2))`. -/
@[expose]
public def soundUnfoldFlexAnd (a b : ℕ) : Formula → Option Formula
  | .forall_ _ (.neg (.conj cs)) =>
    some (unfoldBodyRange a b (mkNeg (.conj (cs.drop 2))))
  | _ => none

/-- Semantics of `flexForallExpansion`: for numeral bounds `a, b : ℕ`, evaluates to
`∀ i : ℕ, a ≤ i ∧ i ≤ b → evalFormula natCoreModel (natEmptyEnv.pushBound i) body`. -/
public theorem evalFormula_flexForallExpansion (a b : ℕ) (body : Formula) :
    evalFormula natCoreModel natEmptyEnv (flexForallExpansion (.numeral a) (.numeral b) body) ↔
      ∀ i : ℕ, a ≤ i ∧ i ≤ b → evalFormula natCoreModel (natEmptyEnv.pushBound i) body := by
  simp only [flexForallExpansion, evalFormula_forall, natCoreModel_natMode, forall_true_left,
    evalFormula_mkNeg, evalFormula_mkConj, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, leForm, evalFormula_pred, evalTerms_cons, evalTerms_nil,
    evalTerm_numeral, evalTerm_var, natCoreModel_ofNat, natCoreModel_le]
  have hpush : ∀ i : ℕ, (natEmptyEnv.pushBound i).lookup natCoreModel .bound 0 = i := by
    intro i
    simpa [natEmptyEnv] using Env.lookup_pushBound_length natCoreModel natEmptyEnv i
  simp only [hpush]
  constructor
  · intro h i ⟨h1, h2⟩
    by_contra hnb
    exact h i ⟨h1, h2, hnb⟩
  · intro h i ⟨h1, h2, hnb⟩
    exact hnb (h i ⟨h1, h2⟩)

/-- The asserted flex-and `(1 = 1 ∨ 1 = 1) & ... & (2 = 1 ∨ 1 = 1)` in Exhibit 3 is true
(`main.tex:511`). -/
public theorem exhibit3_expansion_true :
    evalFormula natCoreModel natEmptyEnv
      (flexForallExpansion (.numeral 1) (.numeral 2) exhibit3Body) := by
  rw [evalFormula_flexForallExpansion]
  intro i _
  rw [exhibit3Body, evalFormula_mkOr]
  right
  simp [eqForm]

/-- The buggy flex-and unfolder turns Exhibit 3 into `(1 = 1) ∧ (2 = 1)` (`main.tex:513`), which
is false! -/
public theorem exhibit3_buggyUnfold_eq_and_false :
    buggyUnfoldFlexAnd 1 2 (flexForallExpansion (.numeral 1) (.numeral 2) exhibit3Body) =
      some (.conj [eqForm (.numeral 1) (.numeral 1), eqForm (.numeral 2) (.numeral 1)]) ∧
      ¬ evalFormula natCoreModel natEmptyEnv
        (.conj [eqForm (.numeral 1) (.numeral 1), eqForm (.numeral 2) (.numeral 1)]) := by
  refine ⟨?_, ?_⟩
  · rw [exhibit3_flattening_four_conjuncts]
    simp only [buggyUnfoldFlexAnd, List.getElem?_cons_succ, List.getElem?_cons_zero, mkNeg_neg,
      unfoldBodyRange, Nat.reduceAdd, Nat.reduceSub, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, eqForm,
      instBound0Formula_pred, instBound0Terms_cons, instBound0Terms_nil, instBound0Term_bound_zero,
      instBound0Term_numeral, add_zero, Nat.reduceAdd]
    exact congrArg some (mkConj_pair_pred .regular .regular 0 0 _ _)
  · simp [eqForm]

/-- **Exhibit 3 soundness bug (`main.tex:502-516`)**:
assuming the buggy pre-checker's flex-and unfolding preserves truth derives `False`. -/
public theorem exhibit3_buggyUnfold_unsound :
    ¬ (∀ (a b : ℕ) (φ unfolded : Formula),
        a ≤ b →
        buggyUnfoldFlexAnd a b (flexForallExpansion (.numeral a) (.numeral b) φ) = some unfolded →
        evalFormula natCoreModel natEmptyEnv (flexForallExpansion (.numeral a) (.numeral b) φ) →
        evalFormula natCoreModel natEmptyEnv unfolded) := by
  intro hbug
  have h1 := exhibit3_buggyUnfold_eq_and_false.1
  have h2 := exhibit3_buggyUnfold_eq_and_false.2
  exact h2 (hbug 1 2 exhibit3Body _ (by omega) h1 exhibit3_expansion_true)

/-- **Soundness of the repaired flex-and unfolder (`main.tex:515`)**:
for all numeral bounds `a ≤ b` and ANY formula `φ`, `soundUnfoldFlexAnd` succeeds and produces
an unfolded conjunction semantically equivalent to `flexForallExpansion a b φ`. -/
public theorem exhibit3_soundUnfold_sound (a b : ℕ) (hab : a ≤ b) (φ : Formula) :
    ∃ unfolded : Formula,
      soundUnfoldFlexAnd a b (flexForallExpansion (.numeral a) (.numeral b) φ) = some unfolded ∧
      (evalFormula natCoreModel natEmptyEnv unfolded ↔
        evalFormula natCoreModel natEmptyEnv
          (flexForallExpansion (.numeral a) (.numeral b) φ)) := by
  let cs := flattenConjList
    [leForm (.numeral a) (.var .bound 0), leForm (.var .bound 0) (.numeral b), mkNeg φ]
  have hdrop : cs.drop 2 = flattenConjList [mkNeg φ] := by
    simp [cs, leForm]
  have hhead : flexForallExpansion (.numeral a) (.numeral b) φ =
      .forall_ natMode (.neg (.conj cs)) := rfl
  refine ⟨unfoldBodyRange a b (mkNeg (.conj (cs.drop 2))), ?_, ?_⟩
  · rw [hhead]
    rfl
  · rw [evalFormula_flexForallExpansion]
    have hbody : ∀ i : ℕ,
        evalFormula natCoreModel natEmptyEnv
          (instBound0Formula (.numeral i) (mkNeg (.conj (cs.drop 2)))) ↔
          evalFormula natCoreModel (natEmptyEnv.pushBound i) φ := by
      intro i
      rw [evalFormula_instBound0 natCoreModel natEmptyEnv rfl (.numeral i)
        (termNoBound_numeral i)]
      simp only [evalTerm_numeral, natCoreModel_ofNat]
      rw [evalFormula_mkNeg, evalFormula_conj, hdrop, evalFormulas_flattenConjList,
        evalFormulas_cons, evalFormulas_nil, and_true, evalFormula_mkNeg, not_not]
    simp only [unfoldBodyRange, evalFormula_mkConj, List.mem_map, List.mem_range,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hbody]
    have heq := (flexConj_iff_forall_le
      (fun i ↦ evalFormula natCoreModel (natEmptyEnv.pushBound i) φ) hab)
    constructor
    · intro h i h1 h2
      exact heq.mpr (fun k hk ↦ h k (by omega)) i ⟨h1, h2⟩
    · intro h k hk
      exact heq.mp (fun i ⟨h1, h2⟩ ↦ h i h1 h2) k (by omega)

/-! ### Exhibit 4: Flex-and substitution (`main.tex:517-549`) -/

/-- Mizar's 5-piece internal representation of a flex-and expression (`main.tex:538`):
lower bound `a`, upper bound `b`, body `φ(b₀)` (generating the expansion
`∀ i : Nat, a ≤ i ≤ b → φ(i)`), and cached endpoints `φ(a)` and `φ(b)`. -/
public structure FlexAndRecord : Type where
  /-- Lower bound term `a`. -/
  lower : Term
  /-- Upper bound term `b`. -/
  upper : Term
  /-- Body formula `φ(b₀)` with free de Bruijn level `0`. -/
  body : Formula
  /-- Cached left endpoint `φ(a)`. -/
  leftEndpoint : Formula
  /-- Cached right endpoint `φ(b)`. -/
  rightEndpoint : Formula
  /-- Well-formedness invariant `leftEndpoint = φ[0 ↦ a]`. -/
  left_eq : leftEndpoint = instBound0Formula lower body
  /-- Well-formedness invariant `rightEndpoint = φ[0 ↦ b]`. -/
  right_eq : rightEndpoint = instBound0Formula upper body

/-- The forall-expansion stored in a `FlexAndRecord` (`main.tex:538`). -/
@[expose]
public def FlexAndRecord.expansion (F : FlexAndRecord) : Formula :=
  flexForallExpansion F.lower F.upper F.body

/-- Mizar's buggy flex-and equality check (`main.tex:544`): compares ONLY the two endpoints
`φ(a) = φ'(a') ∧ φ(b) = φ'(b')`, ignoring the expansion! -/
public def FlexAndRecord.endpointEq (F₁ F₂ : FlexAndRecord) : Prop :=
  F₁.leftEndpoint = F₂.leftEndpoint ∧ F₁.rightEndpoint = F₂.rightEndpoint

/-- First flex-and of Exhibit 4 (`main.tex:542`):
`⋀_{i = 1+1}^{2+2} (i ≠ 3)`, obtained by substituting `n := 2 + 2` into
`⋀_{i = 1+1}^{n} (i ≠ 3)`. -/
@[expose]
public def exhibit4F1 : FlexAndRecord where
  lower := addTerm (.numeral 1) (.numeral 1)
  upper := addTerm (.numeral 2) (.numeral 2)
  body := .neg (eqForm (.var .bound 0) (.numeral 3))
  leftEndpoint := .neg (eqForm (addTerm (.numeral 1) (.numeral 1)) (.numeral 3))
  rightEndpoint := .neg (eqForm (addTerm (.numeral 2) (.numeral 2)) (.numeral 3))
  left_eq := by simp [eqForm, addTerm]
  right_eq := by simp [eqForm, addTerm]

/-- Second flex-and of Exhibit 4 (`main.tex:542`):
`⋀_{i = 1}^{2} (i + i ≠ 3)`, inferred by diffing `1 + 1 ≠ 3` and `2 + 2 ≠ 3`. -/
@[expose]
public def exhibit4F2 : FlexAndRecord where
  lower := .numeral 1
  upper := .numeral 2
  body := .neg (eqForm (addTerm (.var .bound 0) (.var .bound 0)) (.numeral 3))
  leftEndpoint := .neg (eqForm (addTerm (.numeral 1) (.numeral 1)) (.numeral 3))
  rightEndpoint := .neg (eqForm (addTerm (.numeral 2) (.numeral 2)) (.numeral 3))
  left_eq := by simp [eqForm, addTerm]
  right_eq := by simp [eqForm, addTerm]

/-- `exhibit4F1` and `exhibit4F2` have syntactically identical endpoints (`main.tex:544`). -/
public theorem exhibit4_endpointEq : exhibit4F1.endpointEq exhibit4F2 :=
  ⟨rfl, rfl⟩

/-- Step **A** of Exhibit 4 (`main.tex:524-528`):
for every `n : ℕ`, `n > 3 ∧ (⋀_{i=1+1}^n i ≠ 3)` is false (witness `i = 3`). -/
public theorem exhibit4_partA (n : ℕ) :
    ¬ (3 < n ∧ ∀ i : ℕ, 1 + 1 ≤ i ∧ i ≤ n → i ≠ 3) := by
  rintro ⟨hgt, hflex⟩
  exact hflex 3 ⟨by omega, by omega⟩ rfl

/-- `exhibit4F1` (`⋀_{i=1+1}^{2+2} i ≠ 3`) evaluates to `False`, whereas `exhibit4F2`
(`⋀_{i=1}^{2} i + i ≠ 3`) evaluates to `True` (`main.tex:544`). -/
public theorem exhibit4_truth_divergence :
    ¬ evalFormula natCoreModel natEmptyEnv exhibit4F1.expansion ∧
      evalFormula natCoreModel natEmptyEnv exhibit4F2.expansion := by
  have hpush : ∀ i : ℕ, (natEmptyEnv.pushBound i).lookup natCoreModel .bound 0 = i := by
    intro i
    simpa [natEmptyEnv] using Env.lookup_pushBound_length natCoreModel natEmptyEnv i
  constructor
  · intro h1
    simp only [FlexAndRecord.expansion, exhibit4F1, flexForallExpansion, evalFormula_forall,
      natCoreModel_natMode, forall_true_left, evalFormula_mkNeg, evalFormula_mkConj,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, leForm, eqForm,
      addTerm, evalFormula_neg, evalFormula_pred, evalTerms_cons, evalTerms_nil, evalTerm_functor,
      evalTerm_numeral, evalTerm_var, natCoreModel_ofNat, natCoreModel_add, natCoreModel_le,
      natCoreModel_eq, hpush, not_not] at h1
    exact h1 3 ⟨by omega, by omega, rfl⟩
  · simp only [FlexAndRecord.expansion, exhibit4F2, flexForallExpansion, evalFormula_forall,
      natCoreModel_natMode, forall_true_left, evalFormula_mkNeg, evalFormula_mkConj,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, leForm, eqForm,
      addTerm, evalFormula_neg, evalFormula_pred, evalTerms_cons, evalTerms_nil, evalTerm_functor,
      evalTerm_numeral, evalTerm_var, natCoreModel_ofNat, natCoreModel_add, natCoreModel_le,
      natCoreModel_eq, hpush, not_not]
    intro i ⟨hlo, hhi, hsum⟩
    omega

/-- **Exhibit 4 soundness bug (`main.tex:517-546`)**:
assuming Mizar's endpoint-only flex-and equality rule preserves truth derives `False`. -/
public theorem exhibit4_endpointEq_unsound :
    ¬ (∀ F₁ F₂ : FlexAndRecord, F₁.endpointEq F₂ →
        (evalFormula natCoreModel natEmptyEnv F₁.expansion ↔
          evalFormula natCoreModel natEmptyEnv F₂.expansion)) := by
  intro hbug
  have hequiv := hbug exhibit4F1 exhibit4F2 exhibit4_endpointEq
  exact exhibit4_truth_divergence.1 (hequiv.mpr exhibit4_truth_divergence.2)

/-- **Sound flex-and index-shift equivalence (`main.tex:548`)**:
`(⋀_{i = a + c}^{b + c} φ(i)) ↔ (⋀_{i = a}^{b} φ(i + c))`, which holds universally and
justifies the `aofa_l00.miz` pattern safely. -/
public theorem exhibit4_flexConj_shift_iff (a b c : ℕ) (P : ℕ → Prop) :
    (∀ i : ℕ, a + c ≤ i ∧ i ≤ b + c → P i) ↔ (∀ i : ℕ, a ≤ i ∧ i ≤ b → P (i + c)) := by
  constructor
  · intro h i ⟨h1, h2⟩
    exact h (i + c) ⟨by omega, by omega⟩
  · intro h i ⟨h1, h2⟩
    have hsub : i - c + c = i := by omega
    rw [← hsub]
    exact h (i - c) ⟨by omega, by omega⟩

/-! ### Exhibit 5: Honorable mention — attributes that don't exist (`main.tex:550-575`) -/

/-- Step 2 of Exhibit 5's inference chain (`main.tex:566`):
from `A : Element of powerset B` and `x ∈ A`, it follows that `B ≠ ∅` and `x : Element of B`. -/
public theorem exhibit5_step2 {x B A : ZFSet.{u}}
    (hA : isElementOf A B.powerset) (hx : x ∈ A) :
    B ≠ ∅ ∧ isElementOf x B := by
  have hPne : B.powerset ≠ ∅ := by
    intro hpe
    have hmem : (∅ : ZFSet.{u}) ∈ B.powerset :=
      ZFSet.mem_powerset.mpr (fun _ h ↦ False.elim (ZFSet.notMem_empty _ h))
    rw [hpe] at hmem
    exact ZFSet.notMem_empty _ hmem
  have hAsub : A ⊆ B := ZFSet.mem_powerset.mp (mem_of_isElementOf_nonempty hA hPne)
  have hxB : x ∈ B := hAsub hx
  have hBne : B ≠ ∅ := by
    intro hBe
    rw [hBe] at hxB
    exact ZFSet.notMem_empty _ hxB
  exact ⟨hBne, isElementOf_of_mem hxB⟩

/-- Step 3 of Exhibit 5's inference chain (`main.tex:567`):
from `x ∉ B`, `B ≠ ∅`, and `x : Element of B`, contradiction follows. -/
public theorem exhibit5_step3 {x B : ZFSet.{u}}
    (hnot : x ∉ B) (hBne : B ≠ ∅) (hxB : isElementOf x B) : False :=
  hnot (mem_of_isElementOf_nonempty hxB hBne)

/-- **Exhibit 5 true set-theoretic statement (`main.tex:560`)**:
`for x, B being set, A being Element of bool B st x in A holds x in B`. -/
public theorem exhibit5_mem_of_element_powerset (x B A : ZFSet.{u})
    (hA : isElementOf A B.powerset) (hx : x ∈ A) : x ∈ B := by
  by_contra hnot
  obtain ⟨hBne, hxB⟩ := exhibit5_step2 hA hx
  exact exhibit5_step3 hnot hBne hxB

/-- Requirement index table for Exhibit 5 (`main.tex:572`): `emptyAttrReq = 0` encodes that the
`BOOLE` requirement is not loaded; any nonzero value is the actual attribute index for `empty`. -/
@[ext]
public structure ReqEnv : Type where
  /-- Requirement index for the `empty` attribute (`0` = unavailable). -/
  emptyAttrReq : ℕ
  deriving DecidableEq, Repr

/-- Attribute-validity invariant: every attribute recorded in a cluster has a nonzero index
(`main.tex:572`). -/
public def AllAttrIdsValid (attrs : List (Bool × ℕ)) : Prop :=
  ∀ a ∈ attrs, a.2 ≠ 0

/-- Buggy Step 2 (`main.tex:572`): omits the `emptyAttrReq ≠ 0` guard and unconditionally inserts
`(false, env.emptyAttrReq)` onto `B`. -/
@[expose]
public def buggyStep2AddNonEmpty (env : ReqEnv) (attrs : List (Bool × ℕ)) : List (Bool × ℕ) :=
  (false, env.emptyAttrReq) :: attrs

/-- Buggy Step 3 (`main.tex:572`): omits the `emptyAttrReq ≠ 0` guard and checks whether
`(false, env.emptyAttrReq)` is present in `B`'s cluster. -/
@[expose]
public def buggyStep3FindsNonEmpty (env : ReqEnv) (attrs : List (Bool × ℕ)) : Bool :=
  (false, env.emptyAttrReq) ∈ attrs

/-- Guarded Step 2 (`main.tex:572`): checks `env.emptyAttrReq ≠ 0` before inserting `¬empty`. -/
@[expose]
public def guardedStep2AddNonEmpty (env : ReqEnv) (attrs : List (Bool × ℕ)) : List (Bool × ℕ) :=
  if env.emptyAttrReq ≠ 0 then (false, env.emptyAttrReq) :: attrs else attrs

/-- Guarded Step 3 (`main.tex:572`): checks `env.emptyAttrReq ≠ 0` before reading `¬empty`. -/
@[expose]
public def guardedStep3FindsNonEmpty (env : ReqEnv) (attrs : List (Bool × ℕ)) : Bool :=
  decide (env.emptyAttrReq ≠ 0 ∧ (false, env.emptyAttrReq) ∈ attrs)

/-- **Exhibit 5 double-bug cancellation (`main.tex:570-574`)**:
when `BOOLE` is absent (`emptyAttrReq = 0`), the unguarded Step 2 injects the non-existent
attribute `0` (violating `AllAttrIdsValid`), yet the unguarded Step 3 still matches attribute `0`
and returns `true`. -/
public theorem exhibit5_double_bug_cancellation :
    let env : ReqEnv := ⟨0⟩
    let attrsAfterStep2 := buggyStep2AddNonEmpty env []
    ¬ AllAttrIdsValid attrsAfterStep2 ∧
      buggyStep3FindsNonEmpty env attrsAfterStep2 = true := by
  intro env attrsAfterStep2
  constructor
  · intro hvalid
    exact hvalid (false, 0) (List.mem_cons_self ..) rfl
  · simp [buggyStep3FindsNonEmpty, attrsAfterStep2, buggyStep2AddNonEmpty, env]

/-- **Exhibit 5 guarded behavior (`main.tex:574`)**:
once both steps check `emptyAttrReq ≠ 0`, `AllAttrIdsValid` is always preserved, and the 3-step
refutation succeeds if and only if the `BOOLE` requirement is enabled (`emptyAttrReq ≠ 0`). -/
public theorem exhibit5_guarded_requires_boole (env : ReqEnv) :
    AllAttrIdsValid (guardedStep2AddNonEmpty env []) ∧
      (guardedStep3FindsNonEmpty env (guardedStep2AddNonEmpty env []) = true ↔
        env.emptyAttrReq ≠ 0) := by
  by_cases h : env.emptyAttrReq = 0
  · simp [guardedStep2AddNonEmpty, guardedStep3FindsNonEmpty, AllAttrIdsValid, h]
  · simp [guardedStep2AddNonEmpty, guardedStep3FindsNonEmpty, AllAttrIdsValid, h]

end Papers.arxiv_2304_08391
