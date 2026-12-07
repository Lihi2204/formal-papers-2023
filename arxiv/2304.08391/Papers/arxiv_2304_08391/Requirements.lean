module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Reimplementing Mizar in
   Rust", arXiv:2304.08391v1, https://arxiv.org/abs/2304.08391. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Mathlib.SetTheory.ZFC.Basic

import Mathlib.Tactic.Linarith

/-!
# Mizar Requirements and Flex-Conjunction Soundness Metatheorem

This module formalizes Section 3.3 of Mario Carneiro, *Reimplementing Mizar in Rust*
(`arXiv:2304.08391v1`, `main.tex:358-402`), covering:
1. The `BOOLE` and `SUBSET` requirement semantics on `ZFSet`, including `Element of A`
   (`main.tex:369-370`).
2. The explicit **Theorem (sketch)** of Section 3.3.1 (`main.tex:385-395`): syntactic derivability
   of `a ≤ i ∧ i ≤ succⁿ(a) → i = a ∨ i = succ(a) ∨ ... ∨ i = succⁿ(a)` inside a minimal
   `Cslib.Logic.InferenceSystem` containing `REAL` antisymmetry and the `NUMERALS + REAL`
   compatibility lemma `a ≤ i → i = a ∨ succ(a) ≤ i`.
3. Semantic soundness, the full `↔` interval characterization (`main.tex:383`), and the
   flex-conjunction equivalence (`main.tex:319`, `main.tex:374`, `main.tex:383`).
4. A counterexample non-standard linear order on `ℕ` proving that the `NUMERALS + REAL`
   compatibility lemma is genuinely independent of the `REAL` order axioms alone
   (`main.tex:397-401`).

## Main definitions

- `Papers.arxiv_2304_08391.isElementOf`, `setsMeet`: `SUBSET` and `BOOLE` requirement
  predicates on `ZFSet` (`main.tex:369-370`).
- `Papers.arxiv_2304_08391.ArithTerm`, `ArithFormula`, `FlexDerivation`, `FlexND`: arithmetic
  fragment and `Cslib.Logic.InferenceSystem` for Section 3.3.1 (`main.tex:385-395`).

## Main results

- `Papers.arxiv_2304_08391.isElementOf_nonempty`, `isElementOf_of_mem`,
  `mem_of_isElementOf_nonempty`: properties of Mizar's `Element of A` (`main.tex:370`).
- `Papers.arxiv_2304_08391.theorem_3_3_1_flexRange_derivable`: syntactic derivability of the
  Section 3.3.1 theorem (`main.tex:385-395`).
- `Papers.arxiv_2304_08391.flexDerivation_sound` and `nat_interval_iff_disjRange`: soundness
  and full equivalence on `ℕ` (`main.tex:383-384`).
- `Papers.arxiv_2304_08391.flexConj_iff_forall_le` and `flexConj_one_three_iff`: equivalence
  between bounded universal quantification and finite conjunction (`main.tex:319`, `main.tex:383`).
- `Papers.arxiv_2304_08391.compatibility_axiom_necessary`: sharpness counterexample showing
  a linear order on `ℕ` without the compatibility lemma violates the flex-range implication
  (`main.tex:397-401`).
-/

public section

namespace Papers.arxiv_2304_08391

universe u

/-! ### `BOOLE` and `SUBSET` requirements on `ZFSet` (`main.tex:369-370`) -/

/-- Mizar's `SUBSET` requirement mode `x : Element of A` (`main.tex:370`):
defined as `x ∈ A ∨ (A = ∅ ∧ x = ∅)` so that `Element of A` is nonempty even when `A = ∅`. -/
public def isElementOf (x A : ZFSet.{u}) : Prop :=
  x ∈ A ∨ (A = ∅ ∧ x = ∅)

/-- Mizar's `BOOLE` requirement relation `A meets B` (`main.tex:369`), meaning `A ∩ B ≠ ∅`. -/
public def setsMeet (A B : ZFSet.{u}) : Prop :=
  A ∩ B ≠ ∅

/-- Characterization of `isElementOf`. -/
public theorem isElementOf_iff (x A : ZFSet.{u}) :
    isElementOf x A ↔ x ∈ A ∨ (A = ∅ ∧ x = ∅) := Iff.rfl

/-- Characterization of `setsMeet`. -/
public theorem setsMeet_iff_exists (A B : ZFSet.{u}) :
    setsMeet A B ↔ ∃ x : ZFSet.{u}, x ∈ A ∧ x ∈ B := by
  unfold setsMeet
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne
    ext x
    simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false, not_and]
    exact h x
  · rintro ⟨x, hxA, hxB⟩ hempty
    have hx : x ∈ A ∩ B := ZFSet.mem_inter.mpr ⟨hxA, hxB⟩
    rw [hempty] at hx
    exact ZFSet.notMem_empty x hx

/-- Every `Element of A` type is nonempty (`main.tex:311`, `main.tex:370`). -/
public theorem isElementOf_nonempty (A : ZFSet.{u}) : ∃ x : ZFSet.{u}, isElementOf x A := by
  by_cases hA : A = ∅
  · exact ⟨∅, Or.inr ⟨hA, rfl⟩⟩
  · have hex : ∃ x : ZFSet.{u}, x ∈ A := by
      by_contra h
      push Not at h
      apply hA
      ext x
      simp [h x]
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, Or.inl hx⟩

/-- Forward `SUBSET` checker rule (`main.tex:370`): if `x ∈ A` then `x : Element of A`. -/
public theorem isElementOf_of_mem {x A : ZFSet.{u}} (h : x ∈ A) : isElementOf x A :=
  Or.inl h

/-- Reverse `SUBSET` checker rule (`main.tex:370`):
`(x : Element of A) ∧ ¬(A is empty) → x ∈ A`. -/
public theorem mem_of_isElementOf_nonempty {x A : ZFSet.{u}}
    (hx : isElementOf x A) (hA : A ≠ ∅) : x ∈ A := by
  rcases hx with hmem | ⟨hAe, _⟩
  · exact hmem
  · exact False.elim (hA hAe)

/-- `x : Element of ∅ ↔ x = ∅` (`main.tex:370`). -/
@[simp]
public theorem isElementOf_empty_iff (x : ZFSet.{u}) : isElementOf x ∅ ↔ x = ∅ := by
  simp [isElementOf]

/-- `BOOLE` equalizer identity `A ∪ ∅ = A` (`main.tex:369`). -/
@[simp]
public theorem boole_union_empty (A : ZFSet.{u}) : A ∪ ∅ = A := by
  ext x
  simp

/-- No set meets `∅` (`BOOLE` requirement, `main.tex:369`). -/
public theorem not_setsMeet_empty (A : ZFSet.{u}) : ¬ setsMeet A ∅ := by
  rw [setsMeet_iff_exists]
  rintro ⟨x, _, hx⟩
  exact ZFSet.notMem_empty x hx

/-! ### Section 3.3.1 Theorem (sketch): Syntactic derivability via `Cslib.Logic.InferenceSystem` -/

/-- Arithmetic terms over a single free natural variable `i : ℕ`, numerals, and `succ`
(`main.tex:385-395`). -/
public inductive ArithTerm : Type
  | varI : ArithTerm
  | num (n : ℕ) : ArithTerm
  | succ (t : ArithTerm) : ArithTerm
  deriving DecidableEq, Repr

/-- Iterated successor `succⁿ(t)` applied `n` times (`main.tex:388`). -/
@[expose]
public def ArithTerm.succPow : ℕ → ArithTerm → ArithTerm
  | 0, t => t
  | n + 1, t => succPow n (.succ t)

/-- `succPow (n + 1) t` equals `succ (succPow n t)`. -/
public theorem ArithTerm.succPow_succ_eq (n : ℕ) (t : ArithTerm) :
    ArithTerm.succPow (n + 1) t = .succ (ArithTerm.succPow n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [ArithTerm.succPow]
    exact ih (.succ t)

/-- Evaluate an `ArithTerm` in `ℕ` at `i : ℕ`. -/
@[expose]
public def evalArithTerm (i : ℕ) : ArithTerm → ℕ
  | .varI => i
  | .num n => n
  | .succ t => evalArithTerm i t + 1

/-- Evaluation of `succPow n t` adds `n` to `evalArithTerm i t`. -/
@[simp]
public theorem evalArithTerm_succPow (i n : ℕ) (t : ArithTerm) :
    evalArithTerm i (ArithTerm.succPow n t) = evalArithTerm i t + n := by
  induction n generalizing t with
  | zero => simp [ArithTerm.succPow]
  | succ k ih =>
    simp only [ArithTerm.succPow, ih, evalArithTerm]
    omega

/-- Propositional arithmetic formulas over `i : ℕ` with `=` and `≤` (`main.tex:385-395`). -/
public inductive ArithFormula : Type
  | eq (t₁ t₂ : ArithTerm) : ArithFormula
  | le (t₁ t₂ : ArithTerm) : ArithFormula
  | and (φ ψ : ArithFormula) : ArithFormula
  | or (φ ψ : ArithFormula) : ArithFormula
  | imp (φ ψ : ArithFormula) : ArithFormula
  deriving DecidableEq, Repr

/-- The finite disjunction `i = t ∨ i = succ(t) ∨ ... ∨ i = succⁿ(t)` (`main.tex:388`). -/
@[expose]
public def disjRangeTerm (t : ArithTerm) : ℕ → ArithFormula
  | 0 => .eq .varI t
  | n + 1 => .or (.eq .varI t) (disjRangeTerm (.succ t) n)

/-- Standard semantics of `ArithFormula` in `ℕ` at `i : ℕ`. -/
@[expose]
public def evalArithFormula (i : ℕ) : ArithFormula → Prop
  | .eq t₁ t₂ => evalArithTerm i t₁ = evalArithTerm i t₂
  | .le t₁ t₂ => evalArithTerm i t₁ ≤ evalArithTerm i t₂
  | .and φ ψ => evalArithFormula i φ ∧ evalArithFormula i ψ
  | .or φ ψ => evalArithFormula i φ ∨ evalArithFormula i ψ
  | .imp φ ψ => evalArithFormula i φ → evalArithFormula i ψ

/-- Natural-deduction derivations `Γ ⊢ φ` for the Section 3.3.1 metatheorem (`main.tex:385-395`),
using only propositional rules, `REAL` antisymmetry (`t ≤ i ∧ i ≤ t → i = t`), and the
`NUMERALS + REAL` compatibility lemma (`t ≤ i → i = t ∨ succ(t) ≤ i`). -/
public inductive FlexDerivation : List ArithFormula → ArithFormula → Type
  | ass {Γ : List ArithFormula} {φ : ArithFormula} : φ ∈ Γ → FlexDerivation Γ φ
  | andIntro {Γ : List ArithFormula} {φ ψ : ArithFormula} :
      FlexDerivation Γ φ → FlexDerivation Γ ψ → FlexDerivation Γ (.and φ ψ)
  | andLeft {Γ : List ArithFormula} {φ ψ : ArithFormula} :
      FlexDerivation Γ (.and φ ψ) → FlexDerivation Γ φ
  | andRight {Γ : List ArithFormula} {φ ψ : ArithFormula} :
      FlexDerivation Γ (.and φ ψ) → FlexDerivation Γ ψ
  | orInl {Γ : List ArithFormula} {φ ψ : ArithFormula} :
      FlexDerivation Γ φ → FlexDerivation Γ (.or φ ψ)
  | orInr {Γ : List ArithFormula} {φ ψ : ArithFormula} :
      FlexDerivation Γ ψ → FlexDerivation Γ (.or φ ψ)
  | orElim {Γ : List ArithFormula} {φ ψ χ : ArithFormula} :
      FlexDerivation Γ (.or φ ψ) →
      FlexDerivation (φ :: Γ) χ →
      FlexDerivation (ψ :: Γ) χ →
      FlexDerivation Γ χ
  | impIntro {Γ : List ArithFormula} {φ ψ : ArithFormula} :
      FlexDerivation (φ :: Γ) ψ → FlexDerivation Γ (.imp φ ψ)
  | impElim {Γ : List ArithFormula} {φ ψ : ArithFormula} :
      FlexDerivation Γ (.imp φ ψ) → FlexDerivation Γ φ → FlexDerivation Γ ψ
  | weaken {Γ Δ : List ArithFormula} {φ : ArithFormula} :
      (∀ ψ ∈ Γ, ψ ∈ Δ) → FlexDerivation Γ φ → FlexDerivation Δ φ
  | leAntisymm {Γ : List ArithFormula} (t : ArithTerm) :
      FlexDerivation Γ (.imp (.and (.le t .varI) (.le .varI t)) (.eq .varI t))
  | leCompat {Γ : List ArithFormula} (t : ArithTerm) :
      FlexDerivation Γ (.imp (.le t .varI) (.or (.eq .varI t) (.le (.succ t) .varI)))

/-- Tag for the sequent-level `Cslib.Logic.InferenceSystem` of Section 3.3.1. -/
public inductive FlexNDSeq : Type
  | mk

/-- Tag for closed (`i : ℕ ⊢ φ`) derivations in the Section 3.3.1 `Cslib.Logic.InferenceSystem`. -/
public inductive FlexND : Type
  | mk

/-- `Cslib.Logic.InferenceSystem` instance for sequents `Γ ⊢ φ`. -/
public instance instInferenceSystemFlexNDSeq :
    Cslib.Logic.InferenceSystem FlexNDSeq (List ArithFormula × ArithFormula) where
  derivation s := FlexDerivation s.1 s.2

/-- `Cslib.Logic.InferenceSystem` instance for closed theorems `i : ℕ ⊢ φ`. -/
public instance instInferenceSystemFlexND :
    Cslib.Logic.InferenceSystem FlexND ArithFormula where
  derivation φ := FlexDerivation [] φ

/-- Core inductive derivation for Section 3.3.1 **Theorem (sketch)** (`main.tex:385-395`)
for any base term `t` and step count `n`. -/
public def flexRangeDerivation (n : ℕ) (t : ArithTerm) :
    FlexDerivation []
      (.imp (.and (.le t .varI) (.le .varI (ArithTerm.succPow n t))) (disjRangeTerm t n)) := by
  induction n generalizing t with
  | zero =>
    exact .leAntisymm t
  | succ k ih =>
    -- Apply the induction hypothesis to `succ(t)` and `k` (`main.tex:392-393`).
    let hih := ih (.succ t)
    apply FlexDerivation.impIntro
    let hPrem := ArithFormula.and (.le t .varI) (.le .varI (ArithTerm.succPow (k + 1) t))
    have hLow : FlexDerivation [hPrem] (.le t .varI) :=
      .andLeft (.ass (List.mem_cons_self ..))
    have hHigh : FlexDerivation [hPrem] (.le .varI (ArithTerm.succPow k (.succ t))) :=
      .andRight (.ass (List.mem_cons_self ..))
    -- Apply the `NUMERALS + REAL` compatibility lemma `t ≤ i → i = t ∨ succ(t) ≤ i`
    -- (`main.tex:394`).
    have hSplit : FlexDerivation [hPrem] (.or (.eq .varI t) (.le (.succ t) .varI)) :=
      .impElim (.leCompat t) hLow
    refine .orElim hSplit ?_ ?_
    · -- Case `i = t`.
      exact .orInl (.ass (List.mem_cons_self ..))
    · -- Case `succ(t) ≤ i`: combine with `i ≤ succ^k(succ(t))` and apply IH.
      have hSubLow : FlexDerivation (.le (.succ t) .varI :: [hPrem]) (.le (.succ t) .varI) :=
        .ass (List.mem_cons_self ..)
      have hSubHigh : FlexDerivation (.le (.succ t) .varI :: [hPrem])
          (.le .varI (ArithTerm.succPow k (.succ t))) :=
        .weaken (fun ψ hψ ↦ List.mem_cons_of_mem _ hψ) hHigh
      have hIHWeak : FlexDerivation (.le (.succ t) .varI :: [hPrem])
          (.imp (.and (.le (.succ t) .varI) (.le .varI (ArithTerm.succPow k (.succ t))))
            (disjRangeTerm (.succ t) k)) :=
        .weaken (fun _ hψ ↦ False.elim (List.not_mem_nil hψ)) hih
      exact .orInr (.impElim hIHWeak (.andIntro hSubLow hSubHigh))

/-- **Section 3.3.1 Theorem (sketch)** (`main.tex:385-395`):
For all numerals `a, n : ℕ`, the implication
`i : ℕ ⊢ a ≤ i ∧ i ≤ succⁿ(a) → i = a ∨ i = succ(a) ∨ ... ∨ i = succⁿ(a)`
is syntactically derivable in `FlexND` (`Cslib.Logic.InferenceSystem.DerivableIn`). -/
public theorem theorem_3_3_1_flexRange_derivable (a n : ℕ) :
    Cslib.Logic.InferenceSystem.DerivableIn FlexND
      (ArithFormula.imp
        (.and (.le (.num a) .varI) (.le .varI (ArithTerm.succPow n (.num a))))
        (disjRangeTerm (.num a) n)) :=
  Cslib.Logic.InferenceSystem.DerivableIn.fromDerivation
    (S := FlexND) (flexRangeDerivation n (.num a))

/-- Soundness of `FlexDerivation` in standard `ℕ` arithmetic. -/
public theorem flexDerivation_sound {Γ : List ArithFormula} {φ : ArithFormula}
    (d : FlexDerivation Γ φ) (i : ℕ) (hΓ : ∀ ψ ∈ Γ, evalArithFormula i ψ) :
    evalArithFormula i φ := by
  induction d with
  | ass hmem => exact hΓ _ hmem
  | andIntro _ _ ih1 ih2 => exact ⟨ih1 hΓ, ih2 hΓ⟩
  | andLeft _ ih => exact (ih hΓ).1
  | andRight _ ih => exact (ih hΓ).2
  | orInl _ ih => exact Or.inl (ih hΓ)
  | orInr _ ih => exact Or.inr (ih hΓ)
  | orElim _ _ _ ihOr ihL ihR =>
    rcases ihOr hΓ with hL | hR
    · refine ihL ?_
      intro ψ hψ
      rcases List.mem_cons.mp hψ with rfl | htail
      · exact hL
      · exact hΓ ψ htail
    · refine ihR ?_
      intro ψ hψ
      rcases List.mem_cons.mp hψ with rfl | htail
      · exact hR
      · exact hΓ ψ htail
  | impIntro _ ih =>
    intro hφ
    refine ih ?_
    intro ψ hψ
    rcases List.mem_cons.mp hψ with rfl | htail
    · exact hφ
    · exact hΓ ψ htail
  | impElim _ _ ihImp ihArg => exact (ihImp hΓ) (ihArg hΓ)
  | weaken hsub _ ih => exact ih (fun ψ hψ ↦ hΓ ψ (hsub ψ hψ))
  | leAntisymm t =>
    rintro ⟨h1, h2⟩
    exact le_antisymm h2 h1
  | leCompat t =>
    intro hle
    change evalArithTerm i t ≤ i at hle
    change i = evalArithTerm i t ∨ evalArithTerm i t + 1 ≤ i
    omega

/-- Semantic characterization of `disjRangeTerm`: `i` satisfies `disjRangeTerm t n` iff
`∃ k ≤ n, i = evalArithTerm i t + k`. -/
public theorem evalArithFormula_disjRangeTerm_iff (i n : ℕ) (t : ArithTerm) :
    evalArithFormula i (disjRangeTerm t n) ↔ ∃ k ≤ n, i = evalArithTerm i t + k := by
  induction n generalizing t with
  | zero =>
    simp [disjRangeTerm, evalArithFormula, evalArithTerm]
  | succ m ih =>
    simp only [disjRangeTerm, evalArithFormula, ih, evalArithTerm]
    constructor
    · rintro (heq | ⟨k, hk, heq⟩)
      · exact ⟨0, Nat.zero_le _, by omega⟩
      · exact ⟨k + 1, Nat.succ_le_succ hk, by omega⟩
    · rintro ⟨k, hk, heq⟩
      cases k with
      | zero => exact Or.inl (by omega)
      | succ j => exact Or.inr ⟨j, Nat.le_of_succ_le_succ hk, by omega⟩

/-- Full equivalence between an arithmetic interval `a ≤ i ≤ a + n` and the finite disjunction
`i = a ∨ i = succ(a) ∨ ... ∨ i = succⁿ(a)` (`main.tex:383-384`), combining forward derivability
(`theorem_3_3_1_flexRange_derivable`) with reverse numerical evaluation. -/
public theorem nat_interval_iff_disjRange (a n i : ℕ) :
    (a ≤ i ∧ i ≤ a + n) ↔ evalArithFormula i (disjRangeTerm (.num a) n) := by
  constructor
  · intro h
    have hsound := flexDerivation_sound (flexRangeDerivation n (.num a)) i (by simp)
    exact hsound (by simpa [evalArithFormula, evalArithTerm] using h)
  · intro h
    rw [evalArithFormula_disjRangeTerm_iff] at h
    rcases h with ⟨k, hk, heq⟩
    simp only [evalArithTerm] at heq
    omega

/-- Flex-conjunction equivalence (`main.tex:319`, `main.tex:374`, `main.tex:383`):
for `a ≤ b`, `∀ i : ℕ, a ≤ i ∧ i ≤ b → P i` is equivalent to the bounded finite conjunction
over offsets `k ≤ b - a`. -/
public theorem flexConj_iff_forall_le (P : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) :
    (∀ i : ℕ, a ≤ i ∧ i ≤ b → P i) ↔ ∀ k ≤ b - a, P (a + k) := by
  constructor
  · intro h k hk
    exact h (a + k) ⟨by omega, by omega⟩
  · intro h i ⟨h1, h2⟩
    have hmem : evalArithFormula i (disjRangeTerm (.num a) (b - a)) :=
      (nat_interval_iff_disjRange a (b - a) i).mp ⟨h1, by omega⟩
    rw [evalArithFormula_disjRangeTerm_iff] at hmem
    rcases hmem with ⟨k, hk, heq⟩
    simp only [evalArithTerm] at heq
    rw [heq]
    exact h k hk

/-- Concrete flex-conjunction expansion for `1 ≤ i ≤ 3` (`main.tex:319`, `main.tex:383`):
`∀ i : ℕ, 1 ≤ i ∧ i ≤ 3 → P i` is equivalent to `P 1 ∧ P 2 ∧ P 3`. -/
public theorem flexConj_one_three_iff (P : ℕ → Prop) :
    (∀ i : ℕ, 1 ≤ i ∧ i ≤ 3 → P i) ↔ P 1 ∧ P 2 ∧ P 3 := by
  rw [flexConj_iff_forall_le P (by omega : 1 ≤ 3)]
  constructor
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega)⟩
  · rintro ⟨h1, h2, h3⟩ k hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3

/-! ### Sharpness of the `NUMERALS + REAL` compatibility lemma (`main.tex:397-401`) -/

/-- Auxiliary involution on `ℕ` swapping `1` and `2`, used to build a non-standard linear order
on `ℕ` where `0 ≺ 2 ≺ 1 ≺ 3 ≺ ...`. -/
@[expose]
public def swap12 : ℕ → ℕ
  | 1 => 2
  | 2 => 1
  | n => n

/-- `swap12` is injective (indeed involutive). -/
public theorem swap12_injective : Function.Injective swap12 := by
  intro x y h
  match x, y with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 2, 2 => rfl
  | n + 3, m + 3 =>
    simp only [swap12] at h
    exact h
  | 0, 1 | 0, 2 | 0, _ + 3 | 1, 0 | 1, 2 | 1, _ + 3
  | 2, 0 | 2, 1 | 2, _ + 3 | _ + 3, 0 | _ + 3, 1 | _ + 3, 2 =>
    simp [swap12] at h

/-- Non-standard total order relation `x ≼ y` on `ℕ` defined by `swap12 x ≤ swap12 y`
(`0 ≺ 2 ≺ 1 ≺ 3 ≺ ...`). -/
public def swap12LE (x y : ℕ) : Prop :=
  swap12 x ≤ swap12 y

/-- Sharpness of the `NUMERALS + REAL` compatibility lemma (`main.tex:397-401`):
`swap12LE` is a genuine linear order on `ℕ` (reflexive, transitive, antisymmetric, total)
satisfying `0 ≼ succ 0`, yet it violates `0 ≼ i ∧ i ≼ succ 0 → i = 0 ∨ i = succ 0` at `i = 2`
because it lacks the cross-requirement compatibility property `a ≼ i → i = a ∨ succ a ≼ i`. -/
public theorem compatibility_axiom_necessary :
    (∀ x, swap12LE x x) ∧
    (∀ x y z, swap12LE x y → swap12LE y z → swap12LE x z) ∧
    (∀ x y, swap12LE x y → swap12LE y x → x = y) ∧
    (∀ x y, swap12LE x y ∨ swap12LE y x) ∧
    swap12LE 0 (Nat.succ 0) ∧
    ¬ (∀ i, swap12LE 0 i ∧ swap12LE i (Nat.succ 0) → i = 0 ∨ i = Nat.succ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact le_refl (swap12 x)
  · intro x y z h1 h2
    exact le_trans h1 h2
  · intro x y h1 h2
    exact swap12_injective (le_antisymm h1 h2)
  · intro x y
    exact le_total (swap12 x) (swap12 y)
  · change swap12 0 ≤ swap12 1
    decide
  · intro h
    have h2 : (2 : ℕ) = 0 ∨ (2 : ℕ) = Nat.succ 0 :=
      h 2 ⟨by change swap12 0 ≤ swap12 2; decide, by change swap12 2 ≤ swap12 1; decide⟩
    omega

end Papers.arxiv_2304_08391
