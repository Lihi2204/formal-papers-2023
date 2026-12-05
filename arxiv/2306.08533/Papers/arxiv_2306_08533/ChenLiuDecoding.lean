module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-fu Chou, "Early-Stopped Technique for
   BCH Decoding Algorithm Under Tolerant Fault Probability", arXiv:2306.08533 (v1),
   https://arxiv.org/abs/2306.08533. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_08533/README.md.
-/

public import PaperLib.InformationTheory.Coding.BerlekampMassey.SyndromeDecoding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Five-Step BCH Syndrome Decoding, Chien Search, and Chen--Liu Stopping Conditions

This module formalizes the five-step BCH decoding pipeline, reciprocal error-locator polynomials
and Chien root recovery, Chen--Liu early-stopping conditions (`Condition 1` and `Condition 2`)
for both standard and characteristic-$2$ binary Berlekamp--Massey algorithms, and a concrete
$\mathrm{GF}(2^3)$ counterexample demonstrating why a shortened `(t - l_u - 1)`-step window is
insufficient, following Section 2 of Hong-fu Chou, *Early-Stopped Technique for BCH Decoding
Algorithm Under Tolerant Fault Probability* (`arXiv:2306.08533v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2306_08533.reciprocalErrorLocatorPoly`,
  `Papers.arxiv_2306_08533.reciprocalErrorLocatorPoly_eq_prod`,
  `Papers.arxiv_2306_08533.reciprocalErrorLocatorPoly_monic`,
  `Papers.arxiv_2306_08533.errorLocatorPoly_eval_inv_eq_zero_iff`,
  `Papers.arxiv_2306_08533.reciprocalErrorLocatorPoly_eval_eq_zero_iff`: reciprocal
  error-locator polynomial and primitive-root zero characterizations.
* `Papers.arxiv_2306_08533.chienErrorVector`,
  `Papers.arxiv_2306_08533.chienErrorVector_errorLocatorPoly_eq`,
  `Papers.arxiv_2306_08533.bchDecodeStep`,
  `Papers.arxiv_2306_08533.binaryBCHDecodeStep`,
  `Papers.arxiv_2306_08533.bchDecodeStep_eq_codeword`,
  `Papers.arxiv_2306_08533.binaryBCHDecodeStep_eq_codeword`: Chien-search error recovery and
  exact BCH decoding theorems for standard and binary BM runs.
* `Papers.arxiv_2306_08533.Condition1Window`,
  `Papers.arxiv_2306_08533.Condition2At`,
  `Papers.arxiv_2306_08533.condition1Window_implies_condition2At`,
  `Papers.arxiv_2306_08533.condition1Window_certification`: Chen--Liu `Condition 1` and
  `Condition 2` and exact decoding certification.
* `Papers.arxiv_2306_08533.BinaryCondition1Window`,
  `Papers.arxiv_2306_08533.BinaryCondition2At`,
  `Papers.arxiv_2306_08533.binaryCondition1Window_implies_binaryCondition2At`,
  `Papers.arxiv_2306_08533.binaryCondition1Window_certification`: characteristic-$2$ binary BM
  Chen--Liu stopping conditions and decoding certification.
* `Papers.arxiv_2306_08533.not_condition1_short_window_of_t_sub_l_sub_one`: explicit
  $\mathrm{GF}(2^3)$ (`n = 7, t = 2`) counterexample showing that stopping after `t - l_u - 1`
  additional steps fails to recover the error-locator polynomial and codeword.

## Source correspondence

Formalizes Section 2 (five-step BCH decoder outline and `Condition 1` / `Condition 2`, lines
88–104) of `esbm010821.tex` (`arXiv:2306.08533v1`).

## Formalization Notes

* **Chen--Liu `Condition 1` window length `t - l_u - 1` vs. `t + l_u - u`** (`esbm010821.tex`,
  line 101): Line 101 states that after iteration $u$ with discrepancy $d_u$ and register length
  $l_u$, the next $t - l_u - 1$ discrepancies vanish, whereas Chen's theorem (`\cite{CLChen}`)
  and `Condition 2` (`t + v` total steps) require vanishing up to step $t + l_u$ (i.e.,
  $t + l_u - u$ subsequent steps, or $\lceil(t + l_u + 1)/2\rceil - u$ even steps in the
  characteristic-$2$ binary BM algorithm). Over $\mathrm{GF}(2^3)$ ($n = 7, t = 2$) with
  $e = (1, 1, 0, 0, 0, 0, 0)$, at $u = 1$ (and $u = 2$) we have $l_u = 1$ and
  $t - l_u - 1 = 0$, yet `berlekampMasseyDisc S 2 ≠ 0` and stopping at $M \in \{1, 2\} < 3$
  fails to recover `errorLocatorPoly α e` and `0`
  (`not_condition1_short_window_of_t_sub_l_sub_one`).
-/

@[expose] public section

namespace Papers.arxiv_2306_08533

open Finset Polynomial

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma charTwo_add_self {K : Type*} [Field K] [Algebra (ZMod 2) K] (x : K) :
    x + x = 0 := by
  have h2 : (2 : K) = 0 := by
    change ((2 : ℕ) : K) = 0
    rw [← map_natCast (algebraMap (ZMod 2) K) 2]
    have hz : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [hz, map_zero]
  calc
    x + x = 2 * x := (two_mul x).symm
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

/-! ### 1. Five-Step BCH Syndrome Decoding and Chien Root Recovery -/

section ChienDecoding

/-- Reciprocal error-locator polynomial `Polynomial.reverse (errorLocatorPoly α e)`. -/
noncomputable def reciprocalErrorLocatorPoly {F K : Type*} [Field F] [DecidableEq F] [Field K]
    {n : ℕ} (α : K) (e : Fin n → F) : K[X] :=
  Polynomial.reverse (InformationTheory.errorLocatorPoly α e)

/-- Definitional expansion of `reciprocalErrorLocatorPoly`. -/
theorem reciprocalErrorLocatorPoly_def {F K : Type*} [Field F] [DecidableEq F] [Field K]
    {n : ℕ} (α : K) (e : Fin n → F) :
    reciprocalErrorLocatorPoly α e =
      Polynomial.reverse (InformationTheory.errorLocatorPoly α e) :=
  rfl

/-- Evaluation of `reciprocalErrorLocatorPoly` at the zero error vector. -/
@[simp, grind =]
theorem reciprocalErrorLocatorPoly_zero {F K : Type*} [Field F] [DecidableEq F] [Field K]
    {n : ℕ} (α : K) :
    reciprocalErrorLocatorPoly α (0 : Fin n → F) = 1 := by
  rw [reciprocalErrorLocatorPoly_def, InformationTheory.errorLocatorPoly_zero,
    ← Polynomial.C_1, Polynomial.reverse_C, Polynomial.C_1]

private lemma reverse_one_sub_C_mul_X {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X : K[X]).reverse = Polynomial.X - Polynomial.C a := by
  let p : K[X] := 1 - Polynomial.C a * Polynomial.X
  have hc0 : p.coeff 0 = 1 := by simp [p]
  have hc1 : p.coeff 1 = -a := by
    dsimp only [p]
    rw [← Polynomial.C_1, Polynomial.coeff_sub,
      Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0), Polynomial.coeff_mul_X,
      Polynomial.coeff_C_zero, zero_sub]
  have hdeg : p.natDegree = 1 := by
    refine le_antisymm ?_
      (Polynomial.le_natDegree_of_ne_zero (by rw [hc1]; exact neg_ne_zero.mpr ha))
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
    exact le_trans Polynomial.natDegree_mul_le (by simp)
  ext k
  rw [Polynomial.coeff_reverse, hdeg]
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
  · obtain rfl : k = 0 := by omega
    rw [revAt_le (by omega), Nat.sub_zero, hc1]; simp
  · rw [revAt_le (by omega), Nat.sub_self, hc0]; simp
  · rw [revAt_eq_self_of_lt hk1, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hk1)]
    have hk0 : k ≠ 0 := by omega
    have hk1' : 1 ≠ k := by omega
    simp [Polynomial.coeff_X, Polynomial.coeff_C, hk0, hk1']

/-- Explicit monic root-product form of `reciprocalErrorLocatorPoly α e` when `α ≠ 0`. -/
theorem reciprocalErrorLocatorPoly_eq_prod {F K : Type*} [Field F] [DecidableEq F] [Field K]
    {n : ℕ} {α : K} (hα : α ≠ 0) (e : Fin n → F) :
    reciprocalErrorLocatorPoly α e =
      ∏ i ∈ Finset.univ.filter (fun i ↦ e i ≠ 0),
        (Polynomial.X - Polynomial.C (α ^ (i : ℕ))) := by
  classical
  rw [reciprocalErrorLocatorPoly_def, InformationTheory.errorLocatorPoly_def]
  induction (Finset.univ.filter (fun i : Fin n ↦ e i ≠ 0)) using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← Polynomial.C_1, Polynomial.reverse_C,
      Polynomial.C_1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.reverse_mul_of_domain, ih,
      reverse_one_sub_C_mul_X (pow_ne_zero (a : ℕ) hα)]

/-- When `α ≠ 0`, `reciprocalErrorLocatorPoly α e` is monic. -/
theorem reciprocalErrorLocatorPoly_monic {F K : Type*} [Field F] [DecidableEq F] [Field K]
    {n : ℕ} {α : K} (hα : α ≠ 0) (e : Fin n → F) :
    (reciprocalErrorLocatorPoly α e).Monic := by
  rw [reciprocalErrorLocatorPoly_eq_prod hα e]
  exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _

/-- Root characterization for `InformationTheory.errorLocatorPoly`: for a primitive `n`-th
root of unity `α`, `(errorLocatorPoly α e).eval ((α ^ i)⁻¹) = 0 ↔ e i ≠ 0`. -/
theorem errorLocatorPoly_eval_inv_eq_zero_iff {F K : Type*} [Field F] [DecidableEq F]
    [Field K] {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n)
    (e : Fin n → F) (i : Fin n) :
    (InformationTheory.errorLocatorPoly α e).eval ((α ^ (i : ℕ))⁻¹) = 0 ↔ e i ≠ 0 := by
  have hα0 : α ≠ 0 := hα.ne_zero (Fin.pos i).ne'
  have hxi : α ^ (i : ℕ) ≠ 0 := pow_ne_zero (i : ℕ) hα0
  constructor
  · intro hev
    rw [InformationTheory.errorLocatorPoly_def, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hev
    obtain ⟨j, hj, hj_eval⟩ := hev
    rw [Finset.mem_filter] at hj
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_eq_zero] at hj_eval
    have hpow_eq : α ^ (j : ℕ) = α ^ (i : ℕ) := by
      calc
        α ^ (j : ℕ) = (α ^ (j : ℕ) * (α ^ (i : ℕ))⁻¹) * α ^ (i : ℕ) := by
          rw [mul_assoc, inv_mul_cancel₀ hxi, mul_one]
        _ = 1 * α ^ (i : ℕ) := by rw [hj_eval.symm]
        _ = α ^ (i : ℕ) := one_mul _
    exact (Fin.ext (hα.injOn_pow (Finset.mem_range.mpr j.2)
      (Finset.mem_range.mpr i.2) hpow_eq)) ▸ hj.2
  · intro hei
    exact InformationTheory.errorLocatorPoly_eval_inv_pow α e hei hxi

/-- Root characterization for `reciprocalErrorLocatorPoly`: for a primitive `n`-th root of
unity `α`, `(reciprocalErrorLocatorPoly α e).eval (α ^ i) = 0 ↔ e i ≠ 0`. -/
theorem reciprocalErrorLocatorPoly_eval_eq_zero_iff {F K : Type*} [Field F] [DecidableEq F]
    [Field K] {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n)
    (e : Fin n → F) (i : Fin n) :
    (reciprocalErrorLocatorPoly α e).eval (α ^ (i : ℕ)) = 0 ↔ e i ≠ 0 := by
  have hxi : α ^ (i : ℕ) ≠ 0 := pow_ne_zero (i : ℕ) (hα.ne_zero (Fin.pos i).ne')
  rw [reciprocalErrorLocatorPoly_def, TauCeti.eval_reverse_eq_pow_mul _ hxi, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hxi)]
  exact errorLocatorPoly_eval_inv_eq_zero_iff hα e i

/-- Binary error vector reconstructed via Chien search at `(α ^ (i : ℕ))⁻¹`. -/
noncomputable def chienErrorVector {K : Type*} [Field K] (α : K) (n : ℕ) (Λ : K[X]) :
    Fin n → ZMod 2 :=
  let _ := Classical.propDecidable
  fun i : Fin n ↦ if Λ.eval ((α ^ (i : ℕ))⁻¹) = 0 then (1 : ZMod 2) else 0

/-- Definitional expansion of `chienErrorVector`. -/
theorem chienErrorVector_def {K : Type*} [Field K] (α : K) (n : ℕ) (Λ : K[X]) :
    chienErrorVector α n Λ =
      let _ := Classical.propDecidable
      fun i : Fin n ↦ if Λ.eval ((α ^ (i : ℕ))⁻¹) = 0 then (1 : ZMod 2) else 0 :=
  rfl

/-- Coordinate evaluation of `chienErrorVector α n Λ` at index `i`. -/
@[simp, grind =]
theorem chienErrorVector_apply {K : Type*} [Field K] (α : K) (n : ℕ) (Λ : K[X]) (i : Fin n) :
    chienErrorVector α n Λ i =
      let _ := Classical.propDecidable
      if Λ.eval ((α ^ (i : ℕ))⁻¹) = 0 then (1 : ZMod 2) else 0 :=
  rfl

/-- Equivalence characterizing when coordinate `i` of `chienErrorVector α n Λ` equals `1`. -/
theorem chienErrorVector_apply_eq_one_iff {K : Type*} [Field K] (α : K) (n : ℕ) (Λ : K[X])
    (i : Fin n) :
    chienErrorVector α n Λ i = 1 ↔ Λ.eval ((α ^ (i : ℕ))⁻¹) = 0 := by
  classical
  rw [chienErrorVector_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Equivalence characterizing when coordinate `i` of `chienErrorVector α n Λ` equals `0`. -/
theorem chienErrorVector_apply_eq_zero_iff {K : Type*} [Field K] (α : K) (n : ℕ) (Λ : K[X])
    (i : Fin n) :
    chienErrorVector α n Λ i = 0 ↔ Λ.eval ((α ^ (i : ℕ))⁻¹) ≠ 0 := by
  classical
  rw [chienErrorVector_apply]
  split_ifs with h
  · exact iff_of_false (by decide) (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Chien search on `InformationTheory.errorLocatorPoly α e` recovers `e`. -/
theorem chienErrorVector_errorLocatorPoly_eq {K : Type*} [Field K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) (e : Fin n → ZMod 2) :
    chienErrorVector α n (InformationTheory.errorLocatorPoly α e) = e := by
  ext i
  rcases zmod_two_eq_zero_or_one (e i) with hi | hi
  · rw [hi, chienErrorVector_apply_eq_zero_iff, ne_eq,
      errorLocatorPoly_eval_inv_eq_zero_iff hα e i, hi]
    exact not_not.mpr rfl
  · rw [hi, chienErrorVector_apply_eq_one_iff, errorLocatorPoly_eval_inv_eq_zero_iff hα e i, hi]
    exact one_ne_zero

/-- Five-step BCH syndrome decoder running `M` standard BM iterations. -/
noncomputable def bchDecodeStep {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (M : ℕ) : Fin n → ZMod 2 :=
  r + chienErrorVector α n
    (InformationTheory.berlekampMasseyRun (InformationTheory.bchSyndrome α r) M).connPoly

/-- Definitional expansion of `bchDecodeStep`. -/
theorem bchDecodeStep_def {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (M : ℕ) :
    bchDecodeStep α r M =
      r + chienErrorVector α n
        (InformationTheory.berlekampMasseyRun (InformationTheory.bchSyndrome α r) M).connPoly :=
  rfl

/-- Five-step binary BCH syndrome decoder running `μ` even-step binary BM iterations. -/
noncomputable def binaryBCHDecodeStep {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (μ : ℕ) : Fin n → ZMod 2 :=
  r + chienErrorVector α n
    (InformationTheory.binaryBMRun (InformationTheory.bchSyndrome α r) μ).connPoly

/-- Definitional expansion of `binaryBCHDecodeStep`. -/
theorem binaryBCHDecodeStep_def {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (α : K) (r : Fin n → ZMod 2) (μ : ℕ) :
    binaryBCHDecodeStep α r μ =
      r + chienErrorVector α n
        (InformationTheory.binaryBMRun (InformationTheory.bchSyndrome α r) μ).connPoly :=
  rfl

private lemma zmod_two_add_add_cancel {n : ℕ} (c e : Fin n → ZMod 2) : (c + e) + e = c := by
  ext i
  rcases zmod_two_eq_zero_or_one (c i) with hc | hc <;>
    rcases zmod_two_eq_zero_or_one (e i) with he | he
  · simp only [Pi.add_apply, hc, he]; decide
  · simp only [Pi.add_apply, hc, he]; decide
  · simp only [Pi.add_apply, hc, he]; decide
  · simp only [Pi.add_apply, hc, he]; decide

/-- Exact decoding guarantee for `bchDecodeStep` under `2 * hammingNorm e ≤ M ≤ 2 * t`. -/
theorem bchDecodeStep_eq_codeword {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {t M : ℕ} {c e : Fin n → ZMod 2}
    (hc : c ∈ InformationTheory.narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hM1 : 2 * hammingNorm e ≤ M) (hM2 : M ≤ 2 * t) :
    bchDecodeStep α (c + e) M = c := by
  rw [bchDecodeStep_def,
    (InformationTheory.berlekampMassey_eq_errorLocatorPoly hα hc hM1 hM2).1,
    chienErrorVector_errorLocatorPoly_eq hα e, zmod_two_add_add_cancel]

/-- Exact decoding guarantee for `binaryBCHDecodeStep` under `hammingNorm e ≤ μ ≤ t`. -/
theorem binaryBCHDecodeStep_eq_codeword {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {t μ : ℕ} {c e : Fin n → ZMod 2}
    (hc : c ∈ InformationTheory.narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (hμ1 : hammingNorm e ≤ μ) (hμ2 : μ ≤ t) :
    binaryBCHDecodeStep α (c + e) μ = c := by
  rw [binaryBCHDecodeStep_def,
    (InformationTheory.binaryBM_eq_errorLocatorPoly hα hc hμ1 hμ2).1,
    chienErrorVector_errorLocatorPoly_eq hα e, zmod_two_add_add_cancel]

end ChienDecoding

/-! ### 2. Chen--Liu Stopping Conditions (`Condition 1` and `Condition 2`) -/

section ChenLiuConditions

/-- Chen--Liu **Condition 1** window predicate at step `u` for error-correction capability `t`. -/
def Condition1Window {K : Type*} [Field K] (S : ℕ → K) (u t : ℕ) : Prop :=
  let v := (InformationTheory.berlekampMasseyRun S u).lfsrLen
  u ≤ t + v ∧ v ≤ t ∧
    ∀ k, u ≤ k → k < t + v → InformationTheory.berlekampMasseyDisc S k = 0

/-- Definitional expansion of `Condition1Window`. -/
theorem condition1Window_def {K : Type*} [Field K] (S : ℕ → K) (u t : ℕ) :
    Condition1Window S u t =
      (let v := (InformationTheory.berlekampMasseyRun S u).lfsrLen
      u ≤ t + v ∧ v ≤ t ∧
        ∀ k, u ≤ k → k < t + v → InformationTheory.berlekampMasseyDisc S k = 0) :=
  rfl

/-- Logical equivalence expanding `Condition1Window S u t`. -/
@[simp, grind =]
theorem condition1Window_iff {K : Type*} [Field K] (S : ℕ → K) (u t : ℕ) :
    Condition1Window S u t ↔
      let v := (InformationTheory.berlekampMasseyRun S u).lfsrLen
      u ≤ t + v ∧ v ≤ t ∧
        ∀ k, u ≤ k → k < t + v → InformationTheory.berlekampMasseyDisc S k = 0 :=
  Iff.rfl

/-- Chen--Liu **Condition 2** predicate at `(t, v)`. -/
def Condition2At {K : Type*} [Field K] (S : ℕ → K) (t v : ℕ) : Prop :=
  v ≤ t ∧ (InformationTheory.berlekampMasseyRun S (t + v)).lfsrLen = v

/-- Definitional expansion of `Condition2At`. -/
theorem condition2At_def {K : Type*} [Field K] (S : ℕ → K) (t v : ℕ) :
    Condition2At S t v =
      (v ≤ t ∧ (InformationTheory.berlekampMasseyRun S (t + v)).lfsrLen = v) :=
  rfl

/-- Logical equivalence expanding `Condition2At S t v`. -/
@[simp, grind =]
theorem condition2At_iff {K : Type*} [Field K] (S : ℕ → K) (t v : ℕ) :
    Condition2At S t v ↔
      v ≤ t ∧ (InformationTheory.berlekampMasseyRun S (t + v)).lfsrLen = v :=
  Iff.rfl

private lemma berlekampMasseyRun_eq_of_disc_eq_zero {K : Type*} [Field K] (S : ℕ → K)
    {u M : ℕ} (huM : u ≤ M)
    (hzero : ∀ k, u ≤ k → k < M → InformationTheory.berlekampMasseyDisc S k = 0) :
    (InformationTheory.berlekampMasseyRun S M).lfsrLen =
        (InformationTheory.berlekampMasseyRun S u).lfsrLen ∧
      (InformationTheory.berlekampMasseyRun S M).connPoly =
        (InformationTheory.berlekampMasseyRun S u).connPoly := by
  induction M with
  | zero =>
    obtain rfl : u = 0 := Nat.le_zero.mp huM
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    rcases Nat.le_succ_iff.mp huM with hum | rfl
    · have ihm := ih hum (fun k hk1 hk2 ↦ hzero k hk1 (Nat.lt_succ_of_lt hk2))
      have hdm : (InformationTheory.berlekampMasseyRun S m).discrepancy S m = 0 :=
        hzero m hum (Nat.lt_succ_self m)
      rw [InformationTheory.berlekampMasseyRun_succ,
        InformationTheory.BMState.step_of_discrepancy_eq_zero hdm]
      exact ihm
    · exact ⟨rfl, rfl⟩

/-- **Condition 1 implies Condition 2**: if `Condition1Window S u t` holds, then
`Condition2At S t (berlekampMasseyRun S u).lfsrLen` holds. -/
theorem condition1Window_implies_condition2At {K : Type*} [Field K] {S : ℕ → K} {u t : ℕ}
    (h : Condition1Window S u t) :
    Condition2At S t (InformationTheory.berlekampMasseyRun S u).lfsrLen :=
  ⟨h.2.1, (berlekampMasseyRun_eq_of_disc_eq_zero S h.1 h.2.2).1⟩

/-- **Condition 1 Early-Stopping Certification**: when `Condition1Window` holds for the syndrome
sequence of `c + e` with `hammingNorm e ≤ t`, stopping at `t + v` recovers `hammingNorm e`,
`errorLocatorPoly α e`, and `c`. -/
theorem condition1Window_certification {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {u t : ℕ} {c e : Fin n → ZMod 2}
    (hc : c ∈ InformationTheory.narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (he : hammingNorm e ≤ t)
    (hcond : Condition1Window (InformationTheory.bchSyndrome α (c + e)) u t) :
    let S := InformationTheory.bchSyndrome α (c + e)
    let v := (InformationTheory.berlekampMasseyRun S u).lfsrLen
    v = hammingNorm e ∧
      (InformationTheory.berlekampMasseyRun S (t + v)).connPoly =
        InformationTheory.errorLocatorPoly α e ∧
      bchDecodeStep α (c + e) (t + v) = c := by
  dsimp only
  set S := InformationTheory.bchSyndrome α (c + e)
  set v := (InformationTheory.berlekampMasseyRun S u).lfsrLen
  obtain ⟨hvt, hlen⟩ := condition1Window_implies_condition2At hcond
  obtain ⟨hv_eq, hconn⟩ := InformationTheory.chenLiu_earlyStop_certification hα hc he hvt hlen
  refine ⟨hv_eq, hconn, ?_⟩
  rw [bchDecodeStep_def]
  change (c + e) + chienErrorVector α n
    (InformationTheory.berlekampMasseyRun S (t + v)).connPoly = c
  rw [hconn, chienErrorVector_errorLocatorPoly_eq hα e, zmod_two_add_add_cancel]

/-- Binary Berlekamp--Massey **Condition 1** window predicate at binary iteration `u`. -/
def BinaryCondition1Window {K : Type*} [Field K] (S : ℕ → K) (u t : ℕ) : Prop :=
  let v := (InformationTheory.binaryBMRun S u).lfsrLen
  u ≤ (t + v + 1) / 2 ∧ v ≤ t ∧
    ∀ k, u ≤ k → k < (t + v + 1) / 2 → InformationTheory.binaryBMDisc S k = 0

/-- Definitional expansion of `BinaryCondition1Window`. -/
theorem binaryCondition1Window_def {K : Type*} [Field K] (S : ℕ → K) (u t : ℕ) :
    BinaryCondition1Window S u t =
      (let v := (InformationTheory.binaryBMRun S u).lfsrLen
      u ≤ (t + v + 1) / 2 ∧ v ≤ t ∧
        ∀ k, u ≤ k → k < (t + v + 1) / 2 → InformationTheory.binaryBMDisc S k = 0) :=
  rfl

/-- Logical equivalence expanding `BinaryCondition1Window S u t`. -/
@[simp, grind =]
theorem binaryCondition1Window_iff {K : Type*} [Field K] (S : ℕ → K) (u t : ℕ) :
    BinaryCondition1Window S u t ↔
      let v := (InformationTheory.binaryBMRun S u).lfsrLen
      u ≤ (t + v + 1) / 2 ∧ v ≤ t ∧
        ∀ k, u ≤ k → k < (t + v + 1) / 2 → InformationTheory.binaryBMDisc S k = 0 :=
  Iff.rfl

/-- Binary Berlekamp--Massey **Condition 2** predicate at `(t, v, μ)`. -/
def BinaryCondition2At {K : Type*} [Field K] (S : ℕ → K) (t v μ : ℕ) : Prop :=
  v ≤ t ∧ t + v ≤ 2 * μ ∧ μ ≤ t ∧ (InformationTheory.binaryBMRun S μ).lfsrLen = v

/-- Definitional expansion of `BinaryCondition2At`. -/
theorem binaryCondition2At_def {K : Type*} [Field K] (S : ℕ → K) (t v μ : ℕ) :
    BinaryCondition2At S t v μ =
      (v ≤ t ∧ t + v ≤ 2 * μ ∧ μ ≤ t ∧ (InformationTheory.binaryBMRun S μ).lfsrLen = v) :=
  rfl

/-- Logical equivalence expanding `BinaryCondition2At S t v μ`. -/
@[simp, grind =]
theorem binaryCondition2At_iff {K : Type*} [Field K] (S : ℕ → K) (t v μ : ℕ) :
    BinaryCondition2At S t v μ ↔
      v ≤ t ∧ t + v ≤ 2 * μ ∧ μ ≤ t ∧ (InformationTheory.binaryBMRun S μ).lfsrLen = v :=
  Iff.rfl

private lemma binaryBMRun_eq_of_disc_eq_zero {K : Type*} [Field K] (S : ℕ → K)
    {u μ : ℕ} (huμ : u ≤ μ)
    (hzero : ∀ k, u ≤ k → k < μ → InformationTheory.binaryBMDisc S k = 0) :
    (InformationTheory.binaryBMRun S μ).lfsrLen =
        (InformationTheory.binaryBMRun S u).lfsrLen ∧
      (InformationTheory.binaryBMRun S μ).connPoly =
        (InformationTheory.binaryBMRun S u).connPoly := by
  induction μ with
  | zero =>
    obtain rfl : u = 0 := Nat.le_zero.mp huμ
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    rcases Nat.le_succ_iff.mp huμ with hum | rfl
    · have ihm := ih hum (fun k hk1 hk2 ↦ hzero k hk1 (Nat.lt_succ_of_lt hk2))
      have hdm : (InformationTheory.binaryBMRun S m).discrepancy S (2 * m) = 0 :=
        hzero m hum (Nat.lt_succ_self m)
      rw [InformationTheory.binaryBMRun_succ,
        InformationTheory.binaryBMStep_of_discrepancy_eq_zero hdm]
      exact ihm
    · exact ⟨rfl, rfl⟩

/-- **Binary Condition 1 implies Binary Condition 2**. -/
theorem binaryCondition1Window_implies_binaryCondition2At {K : Type*} [Field K]
    {S : ℕ → K} {u t : ℕ} (h : BinaryCondition1Window S u t) :
    let v := (InformationTheory.binaryBMRun S u).lfsrLen
    BinaryCondition2At S t v ((t + v + 1) / 2) := by
  dsimp only
  rcases h with ⟨huμ, hvt, hzero⟩
  exact ⟨hvt, by omega, by omega, (binaryBMRun_eq_of_disc_eq_zero S huμ hzero).1⟩

/-- **Binary Condition 1 Early-Stopping Certification**. -/
theorem binaryCondition1Window_certification {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} {α : K} (hα : IsPrimitiveRoot α n) {u t : ℕ} {c e : Fin n → ZMod 2}
    (hc : c ∈ InformationTheory.narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1))
    (he : hammingNorm e ≤ t)
    (hcond : BinaryCondition1Window (InformationTheory.bchSyndrome α (c + e)) u t) :
    let S := InformationTheory.bchSyndrome α (c + e)
    let v := (InformationTheory.binaryBMRun S u).lfsrLen
    let μ := (t + v + 1) / 2
    v = hammingNorm e ∧
      (InformationTheory.binaryBMRun S μ).connPoly = InformationTheory.errorLocatorPoly α e ∧
      binaryBCHDecodeStep α (c + e) μ = c := by
  dsimp only
  set S := InformationTheory.bchSyndrome α (c + e)
  set v := (InformationTheory.binaryBMRun S u).lfsrLen
  set μ := (t + v + 1) / 2
  obtain ⟨-, hμ_ge, hμ_le, hlen⟩ := binaryCondition1Window_implies_binaryCondition2At hcond
  obtain ⟨hv_eq, hconn⟩ :=
    InformationTheory.binaryBM_earlyStop_certification hα hc he hμ_ge hμ_le hlen
  refine ⟨hv_eq, hconn, ?_⟩
  rw [binaryBCHDecodeStep_def]
  change (c + e) + chienErrorVector α n (InformationTheory.binaryBMRun S μ).connPoly = c
  rw [hconn, chienErrorVector_errorLocatorPoly_eq hα e, zmod_two_add_add_cancel]

private lemma coeff_one_sub_C_mul_X_one {K : Type*} [CommRing K] (a : K) :
    (1 - Polynomial.C a * Polynomial.X : K[X]).coeff 1 = -a := by
  rw [← Polynomial.C_1, Polynomial.coeff_sub,
    Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0), Polynomial.coeff_mul_X,
    Polynomial.coeff_C_zero, zero_sub]

/-- Sharpness counterexample over `GaloisField 2 3` (`n = 7, t = 2`): checking only
`t - l_u - 1 = 0` additional steps after `u = 1` (or after 1-based step `u = 2`, after
processing two syndrome symbols) stops at `M < 3 = t + 1` and fails to recover
`errorLocatorPoly α e` or decode to `0`, whereas `M = 3 = t + 1` detects
`berlekampMasseyDisc S 2 ≠ 0` and recovers `errorLocatorPoly α e` and `0`. -/
theorem not_condition1_short_window_of_t_sub_l_sub_one :
    ∃ (α : GaloisField 2 3) (e : Fin 7 → ZMod 2),
      IsPrimitiveRoot α 7 ∧ hammingNorm e = 2 ∧
      (InformationTheory.berlekampMasseyRun (InformationTheory.bchSyndrome α e) 1).lfsrLen = 1 ∧
      InformationTheory.berlekampMasseyDisc (InformationTheory.bchSyndrome α e) 1 = 0 ∧
      InformationTheory.berlekampMasseyDisc (InformationTheory.bchSyndrome α e) 2 ≠ 0 ∧
      ¬ Condition1Window (InformationTheory.bchSyndrome α e) 1 2 ∧
      (InformationTheory.berlekampMasseyRun (InformationTheory.bchSyndrome α e) 1).connPoly ≠
        InformationTheory.errorLocatorPoly α e ∧
      bchDecodeStep α e 1 ≠ 0 ∧
      (InformationTheory.berlekampMasseyRun (InformationTheory.bchSyndrome α e) 2).lfsrLen = 1 ∧
      (InformationTheory.berlekampMasseyRun (InformationTheory.bchSyndrome α e) 2).connPoly ≠
        InformationTheory.errorLocatorPoly α e ∧
      bchDecodeStep α e 2 ≠ 0 ∧
      (InformationTheory.berlekampMasseyRun (InformationTheory.bchSyndrome α e) 3).connPoly =
        InformationTheory.errorLocatorPoly α e ∧
      bchDecodeStep α e 3 = 0 := by
  obtain ⟨α, hα, -⟩ := InformationTheory.exists_bch_length_seven_earlyStop_witness
  have hα0 : α ≠ 0 := hα.ne_zero (by decide)
  have hα1 : α ≠ 1 := fun h ↦ by have := hα.dvd_of_pow_eq_one 1 (by simp [h]); omega
  have h1α_ne : (1 : GaloisField 2 3) + α ≠ 0 := fun h ↦ hα1 (by
    calc α = (1 + α) + 1 := by rw [add_comm 1 α, add_assoc, charTwo_add_self, add_zero]
      _ = 1 := by rw [h, zero_add])
  let e : Fin 7 → ZMod 2 := fun i ↦ if i.1 = 0 ∨ i.1 = 1 then 1 else 0
  have he_wt : hammingNorm e = 2 := by decide
  set S : ℕ → GaloisField 2 3 := InformationTheory.bchSyndrome α e
  have hS_eq : ∀ k : ℕ, S k = 1 + α ^ (k + 1) := fun k ↦ by
    dsimp only [S]
    rw [InformationTheory.bchSyndrome_def, Fin.sum_univ_seven]
    have he0 : e 0 = 1 := by decide
    have he1 : e 1 = 1 := by decide
    have he2 : e 2 = 0 := by decide
    have he3 : e 3 = 0 := by decide
    have he4 : e 4 = 0 := by decide
    have he5 : e 5 = 0 := by decide
    have he6 : e 6 = 0 := by decide
    simp [he0, he1, he2, he3, he4, he5, he6]
  have hd0 : (InformationTheory.BMState.init (GaloisField 2 3)).discrepancy S 0 = 1 + α := by
    simpa using hS_eq 0
  have hst1 : InformationTheory.berlekampMasseyRun S 1 =
      ⟨1 - Polynomial.C (1 + α) * Polynomial.X, 1, 1, 1, 1 + α⟩ := by
    rw [InformationTheory.berlekampMasseyRun_succ, InformationTheory.berlekampMasseyRun_zero,
      InformationTheory.BMState.step_of_discrepancy_ne_zero_of_le (hd0 ▸ h1α_ne) (by simp), hd0]
    ext <;> simp
  have hc0 : (1 - Polynomial.C (1 + α) * Polynomial.X).coeff 0 = 1 := by simp
  have hd1 : InformationTheory.berlekampMasseyDisc S 1 = 0 := by
    rw [InformationTheory.berlekampMasseyDisc_def, hst1,
      InformationTheory.BMState.discrepancy_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [tsub_zero, coeff_one_sub_C_mul_X_one, hc0, tsub_self, hS_eq 1, hS_eq 0,
      Nat.reduceAdd, pow_one]
    have hmul : (1 : GaloisField 2 3) * (1 + α ^ 2) + -(1 + α) * (1 + α) = -(α + α) := by ring
    rw [hmul, charTwo_add_self, neg_zero]
  have hst2 : InformationTheory.berlekampMasseyRun S 2 =
      ⟨1 - Polynomial.C (1 + α) * Polynomial.X, 1, 1, 2, 1 + α⟩ := by
    rw [InformationTheory.berlekampMasseyRun_succ,
      InformationTheory.BMState.step_of_discrepancy_eq_zero hd1, hst1]
  have hd2_eq : InformationTheory.berlekampMasseyDisc S 2 = -(α * (1 + α)) := by
    rw [InformationTheory.berlekampMasseyDisc_def, hst2,
      InformationTheory.BMState.discrepancy_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [tsub_zero, coeff_one_sub_C_mul_X_one, hc0, show 2 - 1 = 1 by rfl,
      hS_eq 2, hS_eq 1]
    ring
  have hd2_ne : InformationTheory.berlekampMasseyDisc S 2 ≠ 0 :=
    hd2_eq ▸ neg_ne_zero.mpr (mul_ne_zero hα0 h1α_ne)
  have hnot_cond1 : ¬ Condition1Window S 1 2 := fun hcond ↦
    hd2_ne (((condition1Window_iff S 1 2).mp hcond).2.2 2
      (by omega) (by rw [hst1]; simp))
  have hconn1_ne : (InformationTheory.berlekampMasseyRun S 1).connPoly ≠
      InformationTheory.errorLocatorPoly α e := fun heq ↦ by
    have hdeg1 : (InformationTheory.berlekampMasseyRun S 1).connPoly.natDegree ≤ 1 := by
      rw [hst1]
      exact le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
    have hdeg2 : (InformationTheory.errorLocatorPoly α e).natDegree = 2 := by
      rw [InformationTheory.errorLocatorPoly_natDegree hα0 e, he_wt]
    rw [heq] at hdeg1
    omega
  have hdec1_ne : bchDecodeStep α e 1 ≠ 0 := fun heq ↦ by
    have h0 := congrFun heq 0
    rw [bchDecodeStep_def, Pi.add_apply, Pi.zero_apply] at h0
    have hchi0 :
        chienErrorVector α 7 (InformationTheory.berlekampMasseyRun S 1).connPoly 0 = 0 := by
      rw [chienErrorVector_apply_eq_zero_iff, hst1]; simp [hα0]
    have he0 : e 0 = 1 := by decide
    rw [hchi0, he0, add_zero] at h0
    exact one_ne_zero h0
  have hconn2_eq : (InformationTheory.berlekampMasseyRun S 2).connPoly =
      (InformationTheory.berlekampMasseyRun S 1).connPoly := by
    rw [hst2, hst1]
  have hconn2_ne : (InformationTheory.berlekampMasseyRun S 2).connPoly ≠
      InformationTheory.errorLocatorPoly α e :=
    hconn2_eq ▸ hconn1_ne
  have hdec2_ne : bchDecodeStep α e 2 ≠ 0 := by
    rw [bchDecodeStep_def, hconn2_eq]
    exact hdec1_ne
  have hneg_α : -α = α := by
    calc -α = -α + (α + α) := by rw [charTwo_add_self α, add_zero]
      _ = α := by ring
  have hst3 : InformationTheory.berlekampMasseyRun S 3 =
      ⟨1 - Polynomial.C (1 + α) * Polynomial.X - Polynomial.C α * Polynomial.X ^ 2,
        1 - Polynomial.C (1 + α) * Polynomial.X, 2, 1, -(α * (1 + α))⟩ := by
    have hd2_st : (InformationTheory.berlekampMasseyRun S 2).discrepancy S 2 = -(α * (1 + α)) :=
      hd2_eq
    rw [InformationTheory.berlekampMasseyRun_succ,
      InformationTheory.BMState.step_of_discrepancy_ne_zero_of_le
        (hd2_st ▸ neg_ne_zero.mpr (mul_ne_zero hα0 h1α_ne)) (by rw [hst2]; simp),
      hd2_st, hst2]
    have hdiv : -(α * (1 + α)) / (1 + α) = -α := by
      rw [neg_div, mul_div_cancel_right₀ α h1α_ne]
    ext <;> simp [hdiv, hneg_α]
  have hconn3_eq : (InformationTheory.berlekampMasseyRun S 3).connPoly =
      InformationTheory.errorLocatorPoly α e := by
    have hfilt : Finset.univ.filter (fun i : Fin 7 ↦ e i ≠ 0) = {0, 1} := by decide
    rw [hst3, InformationTheory.errorLocatorPoly_def, hfilt, Finset.prod_pair (by decide)]
    dsimp only
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
    calc
      1 - Polynomial.C (1 + α) * Polynomial.X - Polynomial.C α * Polynomial.X ^ 2
          = 1 - Polynomial.C (1 + α) * Polynomial.X - Polynomial.C (-α) * Polynomial.X ^ 2 := by
            rw [hneg_α]
      _ = (1 - Polynomial.C 1 * Polynomial.X) * (1 - Polynomial.C α * Polynomial.X) := by
            rw [Polynomial.C_1, map_add, map_one, map_neg]; ring
  have hdec3_eq : bchDecodeStep α e 3 = 0 := by
    rw [bchDecodeStep_def]
    change e + chienErrorVector α 7 (InformationTheory.berlekampMasseyRun S 3).connPoly = 0
    rw [hconn3_eq, chienErrorVector_errorLocatorPoly_eq hα e]
    ext i
    rcases zmod_two_eq_zero_or_one (e i) with hi | hi
    · simp only [Pi.add_apply, Pi.zero_apply, hi]; decide
    · simp only [Pi.add_apply, Pi.zero_apply, hi]; decide
  exact ⟨α, e, hα, he_wt, by rw [hst1], hd1, hd2_ne, hnot_cond1, hconn1_ne, hdec1_ne,
    by rw [hst2], hconn2_ne, hdec2_ne, hconn3_eq, hdec3_eq⟩

end ChenLiuConditions

end Papers.arxiv_2306_08533

end
