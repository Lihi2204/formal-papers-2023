module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278v2, https://arxiv.org/abs/2304.07278v2, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2023–2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07278.FrankWolfe

import Papers.arxiv_2304_07278.CategoricalConcentration
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Thresholded Empirical Transitions, Recursive Occupancies, and Sample Thresholds

This module formalizes the empirical transition kernel, recursive empirical occupancy
distributions, active exploration pairs, analytical lower sample bounds, and finite-type `PMF`
product and sequential bind probability lemmas from `arXiv:2304.07278`:

1. **Thresholded empirical transition kernel**: `Papers.arxiv_2304_07278.visitCount` and
   `Papers.arxiv_2304_07278.threshEmpiricalKernel`, with nonnegativity, zero-below-threshold
   suppression, and substochasticity / stochasticity above threshold.
2. **Recursive empirical occupancies**: `Papers.arxiv_2304_07278.empStateOcc` and
   `Papers.arxiv_2304_07278.empOcc`, with zero/step equations, nonnegativity, total mass `≤ 1`,
   and prefix-locality congruence lemmas (`empStateOcc_congr_lt`, `empOcc_congr_le`).
3. **Active exploration pairs and `lowerSampleBoundNat` bounds**:
   `Papers.arxiv_2304_07278.activeExplorePairs` and lower/inverse bounds on
   `lowerSampleBoundNat` on active pairs.
4. **Analytical inequalities and sample-threshold implications**: `min_div_le_add_div`,
   `min_sqrt_div_le`, `le_of_le_mul_sqrt_add`, `exists_cN_of_target_K_H4S2A`, and
   `exists_cN_of_target_N_div`.
5. **Finite-type `PMF` product and bind probability bounds**:
   `Papers.arxiv_2304_07278.pmfPi`, `pmfPi_toMeasure_eq`, `pmf_bind_toMeasure_real_apply`, and
   `pmf_bind_pair_bad_le`.

## Source correspondence

- `algorithm.tex`: eq.,
  eq., eq.,
  eq..
- `analysis.tex`: eq., and Steps 2–4
  (ll. 247–437).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2304_07278

/-! ### 1. Thresholded empirical transition kernel -/

section ThresholdedKernel

/-- Visit count `N_h(s, a)` of state-action pair `(s, a)` across `N` trajectories. -/
def visitCount {N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (sCurr : Fin N → S) (aCurr : Fin N → A) (s : S) (a : A) : ℕ :=
  (Finset.univ.filter fun n : Fin N ↦ sCurr n = s ∧ aCurr n = a).card

/-- Definitional unfolding of `Papers.arxiv_2304_07278.visitCount`. -/
theorem visitCount_def {N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (sCurr : Fin N → S) (aCurr : Fin N → A) :
    visitCount sCurr aCurr = fun s a ↦
      (Finset.univ.filter fun n : Fin N ↦ sCurr n = s ∧ aCurr n = a).card := by rfl

/-- Evaluation formula for `Papers.arxiv_2304_07278.visitCount`. -/
@[simp, grind =]
theorem visitCount_apply {N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (sCurr : Fin N → S) (aCurr : Fin N → A) (s : S) (a : A) :
    visitCount sCurr aCurr s a =
      (Finset.univ.filter fun n : Fin N ↦ sCurr n = s ∧ aCurr n = a).card := by rfl

/-- Indicator-sum representation of `visitCount`. -/
theorem visitCount_eq_sum_ite {N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (sCurr : Fin N → S) (aCurr : Fin N → A) (s : S) (a : A) :
    visitCount sCurr aCurr s a =
      ∑ n : Fin N, if sCurr n = s ∧ aCurr n = a then 1 else 0 := by
  rw [visitCount_apply, Finset.card_filter]

/-- Pointwise upper bound `visitCount sCurr aCurr s a ≤ N`. -/
theorem visitCount_le {N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (sCurr : Fin N → S) (aCurr : Fin N → A) (s : S) (a : A) :
    visitCount sCurr aCurr s a ≤ N := by
  simpa [visitCount_apply] using
    Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun n ↦ sCurr n = s ∧ aCurr n = a)

/-- Total visit count across all state-action pairs `(s, a)` equals `N`. -/
theorem sum_visitCount_eq {N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (sCurr : Fin N → S) (aCurr : Fin N → A) :
    ∑ s : S, ∑ a : A, visitCount sCurr aCurr s a = N := by
  simp_rw [visitCount_eq_sum_ite]
  have h1 (s : S) :
      (∑ a : A, ∑ n : Fin N, if sCurr n = s ∧ aCurr n = a then (1 : ℕ) else 0) =
        ∑ n : Fin N, if sCurr n = s then 1 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases hs : sCurr n = s <;> simp [hs, eq_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp

/-- Hard-thresholded empirical transition kernel `P̂_h(s' | s, a)`. -/
def threshEmpiricalKernel {N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (sCurr : Fin N → S) (aCurr : Fin N → A) (sNext : Fin N → S)
    (s : S) (a : A) (s' : S) : ℝ :=
  if ξ < (visitCount sCurr aCurr s a : ℝ) then
    (∑ n : Fin N, if sCurr n = s ∧ aCurr n = a ∧ sNext n = s' then (1 : ℝ) else 0) /
      max (visitCount sCurr aCurr s a : ℝ) 1
  else 0

/-- Definitional unfolding of `Papers.arxiv_2304_07278.threshEmpiricalKernel`. -/
theorem threshEmpiricalKernel_def {N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (sCurr : Fin N → S) (aCurr : Fin N → A) (sNext : Fin N → S) :
    threshEmpiricalKernel ξ sCurr aCurr sNext = fun s a s' ↦
      if ξ < (visitCount sCurr aCurr s a : ℝ) then
        (∑ n : Fin N, if sCurr n = s ∧ aCurr n = a ∧ sNext n = s' then (1 : ℝ) else 0) /
          max (visitCount sCurr aCurr s a : ℝ) 1
      else 0 := by rfl

/-- Evaluation formula for `Papers.arxiv_2304_07278.threshEmpiricalKernel`. -/
@[simp, grind =]
theorem threshEmpiricalKernel_apply {N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (sCurr : Fin N → S) (aCurr : Fin N → A) (sNext : Fin N → S)
    (s : S) (a : A) (s' : S) :
    threshEmpiricalKernel ξ sCurr aCurr sNext s a s' =
      if ξ < (visitCount sCurr aCurr s a : ℝ) then
        (∑ n : Fin N, if sCurr n = s ∧ aCurr n = a ∧ sNext n = s' then (1 : ℝ) else 0) /
          max (visitCount sCurr aCurr s a : ℝ) 1
      else 0 := by rfl

/-- Every entry of `threshEmpiricalKernel` is nonnegative. -/
theorem threshEmpiricalKernel_nonneg {N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (sCurr : Fin N → S) (aCurr : Fin N → A) (sNext : Fin N → S)
    (s : S) (a : A) (s' : S) :
    0 ≤ threshEmpiricalKernel ξ sCurr aCurr sNext s a s' := by
  rw [threshEmpiricalKernel_apply]; split_ifs
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (by positivity)
  · exact le_rfl

/-- Below or at threshold `(visitCount sCurr aCurr s a : ℝ) ≤ ξ`, `threshEmpiricalKernel`
vanishes. -/
theorem threshEmpiricalKernel_eq_zero_of_le {N : ℕ} {S A : Type*}
    [DecidableEq S] [DecidableEq A] {ξ : ℝ} {sCurr : Fin N → S} {aCurr : Fin N → A}
    {sNext : Fin N → S} {s : S} {a : A}
    (hle : (visitCount sCurr aCurr s a : ℝ) ≤ ξ) (s' : S) :
    threshEmpiricalKernel ξ sCurr aCurr sNext s a s' = 0 := by
  rw [threshEmpiricalKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hle)]

/-- Above a nonnegative threshold `0 ≤ ξ < visitCount`, `threshEmpiricalKernel` reduces to
division by `visitCount`. -/
theorem threshEmpiricalKernel_eq_div_of_gt {N : ℕ} {S A : Type*}
    [DecidableEq S] [DecidableEq A] {ξ : ℝ} {sCurr : Fin N → S} {aCurr : Fin N → A}
    {sNext : Fin N → S} {s : S} {a : A} (hξ : 0 ≤ ξ)
    (hgt : ξ < (visitCount sCurr aCurr s a : ℝ)) (s' : S) :
    threshEmpiricalKernel ξ sCurr aCurr sNext s a s' =
      (∑ n : Fin N, if sCurr n = s ∧ aCurr n = a ∧ sNext n = s' then (1 : ℝ) else 0) /
        (visitCount sCurr aCurr s a : ℝ) := by
  have hone : (1 : ℝ) ≤ visitCount sCurr aCurr s a :=
    Nat.one_le_cast.mpr (by exact_mod_cast hξ.trans_lt hgt)
  rw [threshEmpiricalKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hgt h, max_eq_left hone]

/-- Above a nonnegative threshold `0 ≤ ξ < visitCount`, `threshEmpiricalKernel` sums to `1`
over next states `s'`. -/
theorem sum_threshEmpiricalKernel_eq_one_of_gt {N : ℕ} {S A : Type*} [Fintype S]
    [DecidableEq S] [DecidableEq A] {ξ : ℝ} {sCurr : Fin N → S} {aCurr : Fin N → A}
    {sNext : Fin N → S} {s : S} {a : A} (hξ : 0 ≤ ξ)
    (hgt : ξ < (visitCount sCurr aCurr s a : ℝ)) :
    ∑ s' : S, threshEmpiricalKernel ξ sCurr aCurr sNext s a s' = 1 := by
  have hne : (visitCount sCurr aCurr s a : ℝ) ≠ 0 := (hξ.trans_lt hgt).ne'
  simp_rw [threshEmpiricalKernel_eq_div_of_gt hξ hgt]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner (n : Fin N) :
      (∑ s' : S, if sCurr n = s ∧ aCurr n = a ∧ sNext n = s' then (1 : ℝ) else 0) =
        if sCurr n = s ∧ aCurr n = a then 1 else 0 := by
    by_cases h : sCurr n = s ∧ aCurr n = a
    · simp [h]
    · simp [← and_assoc, h]
  have hnum : (∑ n : Fin N, if sCurr n = s ∧ aCurr n = a then (1 : ℝ) else 0) =
      visitCount sCurr aCurr s a := by
    rw [visitCount_eq_sum_ite, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [hinner, hnum, div_self hne]

/-- For `0 ≤ ξ`, `threshEmpiricalKernel` is substochastic (`∑ s', P̂_h(s' | s, a) ≤ 1`). -/
theorem sum_threshEmpiricalKernel_le_one {N : ℕ} {S A : Type*} [Fintype S]
    [DecidableEq S] [DecidableEq A] {ξ : ℝ} (hξ : 0 ≤ ξ) (sCurr : Fin N → S)
    (aCurr : Fin N → A) (sNext : Fin N → S) (s : S) (a : A) :
    ∑ s' : S, threshEmpiricalKernel ξ sCurr aCurr sNext s a s' ≤ 1 := by
  by_cases hgt : ξ < (visitCount sCurr aCurr s a : ℝ)
  · exact (sum_threshEmpiricalKernel_eq_one_of_gt hξ hgt).le
  · simp_rw [threshEmpiricalKernel_eq_zero_of_le (not_lt.mp hgt)]; norm_num

/-- Unconditionally for any `ξ : ℝ`, `threshEmpiricalKernel` is substochastic
(`∑ s', P̂_h(s' | s, a) ≤ 1`). -/
theorem sum_threshEmpiricalKernel_le_one_all {N : ℕ} {S A : Type*} [Fintype S]
    [DecidableEq S] [DecidableEq A] (ξ : ℝ) (sCurr : Fin N → S)
    (aCurr : Fin N → A) (sNext : Fin N → S) (s : S) (a : A) :
    ∑ s' : S, threshEmpiricalKernel ξ sCurr aCurr sNext s a s' ≤ 1 := by
  by_cases hgt : 0 < visitCount sCurr aCurr s a
  · have hpos : (0 : ℝ) < visitCount sCurr aCurr s a := Nat.cast_pos.mpr hgt
    have hone : (1 : ℝ) ≤ visitCount sCurr aCurr s a := Nat.one_le_cast.mpr hgt
    by_cases hξ : ξ < (visitCount sCurr aCurr s a : ℝ)
    · simp_rw [threshEmpiricalKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hξ h,
        max_eq_left hone]
      rw [← Finset.sum_div, Finset.sum_comm]
      have hinner (n : Fin N) :
          (∑ s' : S, if sCurr n = s ∧ aCurr n = a ∧ sNext n = s' then (1 : ℝ) else 0) =
            if sCurr n = s ∧ aCurr n = a then 1 else 0 := by
        by_cases h : sCurr n = s ∧ aCurr n = a <;> simp [← and_assoc, h]
      have hnum : (∑ n : Fin N, if sCurr n = s ∧ aCurr n = a then (1 : ℝ) else 0) =
          visitCount sCurr aCurr s a := by
        rw [visitCount_eq_sum_ite, Nat.cast_sum]
        simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [hinner, hnum, div_self hpos.ne']
      exact le_rfl
    · simp_rw [threshEmpiricalKernel_eq_zero_of_le (not_lt.mp hξ)]; norm_num
  · have h0 : visitCount sCurr aCurr s a = 0 := Nat.eq_zero_of_not_pos hgt
    have hnone : ∀ n : Fin N, ¬ (sCurr n = s ∧ aCurr n = a) := by
      intro n hn
      have hle : 1 ≤ visitCount sCurr aCurr s a := by
        rw [visitCount_eq_sum_ite]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ n) |>.trans_eq'
          (by simp [hn])
      omega
    have hsum0 : ∀ s' : S, threshEmpiricalKernel ξ sCurr aCurr sNext s a s' = 0 := fun s' ↦ by
      rw [threshEmpiricalKernel_apply]
      split_ifs
      · have hzero : (∑ n : Fin N, if sCurr n = s ∧ aCurr n = a ∧ sNext n = s' then (1 : ℝ) else
            0) = 0 := Finset.sum_eq_zero fun n _ ↦ ite_eq_right_iff.mpr fun h ↦
          (hnone n ⟨h.1, h.2.1⟩).elim
        rw [hzero, zero_div]
      · rfl
    simp_rw [hsum0]; norm_num

end ThresholdedKernel

/-! ### 2. Recursive empirical occupancy distributions -/

section EmpiricalOccupancies

/-- Recursive empirical state occupancy distribution `d̂_j^pol(s)` (`j : Fin (H + 1)`). -/
def empStateOcc {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (d₀ : S → ℝ) (Phat : Fin H → S → A → S → ℝ) (pol : Fin H → S → A) :
    Fin (H + 1) → S → ℝ :=
  Fin.induction d₀
    (fun h dPrev s' ↦ ∑ s : S, ∑ a : A, (if pol h s = a then dPrev s else 0) * Phat h s a s')

/-- Definitional unfolding of `Papers.arxiv_2304_07278.empStateOcc`. -/
theorem empStateOcc_def {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (d₀ : S → ℝ) (Phat : Fin H → S → A → S → ℝ) (pol : Fin H → S → A) :
    empStateOcc d₀ Phat pol = Fin.induction d₀
      (fun h dPrev s' ↦ ∑ s : S, ∑ a : A, (if pol h s = a then dPrev s else 0) * Phat h s a s') :=
  by rfl

/-- Initial empirical state occupancy `empStateOcc d₀ Phat pol 0 = d₀`. -/
@[simp, grind =]
theorem empStateOcc_zero {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (d₀ : S → ℝ) (Phat : Fin H → S → A → S → ℝ) (pol : Fin H → S → A) :
    empStateOcc d₀ Phat pol 0 = d₀ := by rw [empStateOcc_def]; exact Fin.induction_zero _ _

/-- Recursive step equation for `empStateOcc d₀ Phat pol h.succ s'`. -/
@[simp, grind =]
theorem empStateOcc_succ {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (d₀ : S → ℝ) (Phat : Fin H → S → A → S → ℝ) (pol : Fin H → S → A)
    (h : Fin H) (s' : S) :
    empStateOcc d₀ Phat pol h.succ s' = ∑ s : S, ∑ a : A,
      (if pol h s = a then empStateOcc d₀ Phat pol h.castSucc s else 0) * Phat h s a s' := by
  rw [empStateOcc_def]; dsimp only; rw [Fin.induction_succ]

/-- Recursive empirical state-action occupancy distribution `d̂_h^pol(s, a)` (`h : Fin H`). -/
def empOcc {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (d₀ : S → ℝ) (Phat : Fin H → S → A → S → ℝ) (pol : Fin H → S → A)
    (h : Fin H) (s : S) (a : A) : ℝ :=
  if pol h s = a then empStateOcc d₀ Phat pol h.castSucc s else 0

/-- Definitional unfolding of `Papers.arxiv_2304_07278.empOcc`. -/
theorem empOcc_def {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (d₀ : S → ℝ) (Phat : Fin H → S → A → S → ℝ) (pol : Fin H → S → A) :
    empOcc d₀ Phat pol =
      fun h s a ↦ if pol h s = a then empStateOcc d₀ Phat pol h.castSucc s else 0 := by rfl

/-- Evaluation formula for `Papers.arxiv_2304_07278.empOcc`. -/
@[simp, grind =]
theorem empOcc_apply {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    (d₀ : S → ℝ) (Phat : Fin H → S → A → S → ℝ) (pol : Fin H → S → A)
    (h : Fin H) (s : S) (a : A) :
    empOcc d₀ Phat pol h s a =
      if pol h s = a then empStateOcc d₀ Phat pol h.castSucc s else 0 := by rfl

/-- Inner-product transition step `d̂_{h+1}^pol(s') = ∑ s a, d̂_h^pol(s, a) * P̂_h(s' | s, a)`. -/
theorem empStateOcc_succ_eq_inner {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq A] (d₀ : S → ℝ) (Phat : Fin H → S → A → S → ℝ) (pol : Fin H → S → A)
    (h : Fin H) (s' : S) :
    empStateOcc d₀ Phat pol h.succ s' =
      ∑ s : S, ∑ a : A, empOcc d₀ Phat pol h s a * Phat h s a s' := by
  simp only [empStateOcc_succ, empOcc_apply]

/-- Summing `empOcc` over actions recovers `empStateOcc`. -/
theorem sum_empOcc_eq_empStateOcc {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq A] (d₀ : S → ℝ) (Phat : Fin H → S → A → S → ℝ) (pol : Fin H → S → A)
    (h : Fin H) (s : S) :
    ∑ a : A, empOcc d₀ Phat pol h s a = empStateOcc d₀ Phat pol h.castSucc s := by
  simp [empOcc_apply]

/-- Nonnegativity of `empStateOcc` for nonnegative `d₀` and `Phat`. -/
theorem empStateOcc_nonneg {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {d₀ : S → ℝ} {Phat : Fin H → S → A → S → ℝ} (pol : Fin H → S → A)
    (hd₀ : ∀ s, 0 ≤ d₀ s) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (j : Fin (H + 1)) (s : S) :
    0 ≤ empStateOcc d₀ Phat pol j s := by
  induction j using Fin.induction generalizing s with
  | zero => simp [hd₀ s]
  | succ h ih =>
    rw [empStateOcc_succ]
    refine Finset.sum_nonneg fun s₁ _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg ?_ (hP h s₁ a s)
    split_ifs <;> [exact ih s₁; exact le_rfl]

/-- Nonnegativity of `empOcc` for nonnegative `d₀` and `Phat`. -/
theorem empOcc_nonneg {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {d₀ : S → ℝ} {Phat : Fin H → S → A → S → ℝ} (pol : Fin H → S → A)
    (hd₀ : ∀ s, 0 ≤ d₀ s) (hP : ∀ h s a s', 0 ≤ Phat h s a s')
    (h : Fin H) (s : S) (a : A) :
    0 ≤ empOcc d₀ Phat pol h s a := by
  rw [empOcc_apply]; split_ifs <;> [exact empStateOcc_nonneg pol hd₀ hP h.castSucc s; exact le_rfl]

/-- Total empirical state occupancy at any step `j : Fin (H + 1)` is at most `1` for
substochastic `Phat` and `d₀`. -/
theorem sum_empStateOcc_le_one {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {d₀ : S → ℝ} {Phat : Fin H → S → A → S → ℝ} (pol : Fin H → S → A)
    (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (j : Fin (H + 1)) :
    ∑ s : S, empStateOcc d₀ Phat pol j s ≤ 1 := by
  induction j using Fin.induction with
  | zero => simpa using hd₀_sum
  | succ h ih =>
    simp_rw [empStateOcc_succ_eq_inner]
    calc
      ∑ s' : S, ∑ s : S, ∑ a : A, empOcc d₀ Phat pol h s a * Phat h s a s'
          = ∑ s : S, ∑ a : A, empOcc d₀ Phat pol h s a * ∑ s' : S, Phat h s a s' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ s : S, ∑ a : A, empOcc d₀ Phat pol h s a * 1 :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (hP_sum h s a) (empOcc_nonneg pol hd₀ hP h s a)
      _ = ∑ s : S, empStateOcc d₀ Phat pol h.castSucc s := by
            simp only [mul_one, sum_empOcc_eq_empStateOcc]
      _ ≤ 1 := ih

/-- Total empirical state-action occupancy at any step `h : Fin H` is at most `1`. -/
theorem sum_empOcc_le_one {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {d₀ : S → ℝ} {Phat : Fin H → S → A → S → ℝ} (pol : Fin H → S → A)
    (hd₀ : ∀ s, 0 ≤ d₀ s) (hd₀_sum : ∑ s : S, d₀ s ≤ 1)
    (hP : ∀ h s a s', 0 ≤ Phat h s a s') (hP_sum : ∀ h s a, ∑ s' : S, Phat h s a s' ≤ 1)
    (h : Fin H) :
    ∑ s : S, ∑ a : A, empOcc d₀ Phat pol h s a ≤ 1 := by
  simp_rw [sum_empOcc_eq_empStateOcc]
  exact sum_empStateOcc_le_one pol hd₀ hd₀_sum hP hP_sum h.castSucc

/-- Prefix-locality of `empStateOcc`: `empStateOcc d₀ Phat pol j` depends only on `Phat k` for
`k.val < j.val`. -/
theorem empStateOcc_congr_lt {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {d₀ : S → ℝ} {Phat₁ Phat₂ : Fin H → S → A → S → ℝ} {pol : Fin H → S → A}
    {j : Fin (H + 1)} (hP : ∀ k : Fin H, k.val < j.val → Phat₁ k = Phat₂ k) :
    empStateOcc d₀ Phat₁ pol j = empStateOcc d₀ Phat₂ pol j := by
  induction j using Fin.induction with
  | zero => simp
  | succ h ih =>
    have hprev := ih fun k hk ↦
      hP k (by simp only [Fin.val_castSucc] at hk; simp only [Fin.val_succ]; omega)
    ext s'
    simp only [empStateOcc_succ, hprev, hP h (by simp [Fin.val_succ])]

/-- Prefix-locality of `empOcc`: `empOcc d₀ Phat pol h` depends only on `Phat k` for
`k.val < h.val`. -/
theorem empOcc_congr_le {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq A]
    {d₀ : S → ℝ} {Phat₁ Phat₂ : Fin H → S → A → S → ℝ} {pol : Fin H → S → A}
    {h : Fin H} (hP : ∀ k : Fin H, k.val < h.val → Phat₁ k = Phat₂ k) :
    empOcc d₀ Phat₁ pol h = empOcc d₀ Phat₂ pol h := by
  ext s a
  simp only [empOcc_apply, empStateOcc_congr_lt (j := h.castSucc)
    fun k hk ↦ hP k (by simpa [Fin.val_castSucc] using hk)]

end EmpiricalOccupancies

/-! ### 3. Active exploration pairs and `lowerSampleBoundNat` lower bounds -/

section ActiveExplorePairs

/-- Active exploration pair set `ℐ_h = {(s, a) | 4 * ξ / N ≤ meanDHat s a}`. -/
def activeExplorePairs {S A : Type*} [Fintype S] [Fintype A] (N : ℕ) (ξ : ℝ)
    (meanDHat : S → A → ℝ) : Finset (S × A) :=
  Finset.univ.filter fun p ↦ 4 * ξ / (N : ℝ) ≤ meanDHat p.1 p.2

/-- Definitional unfolding of `Papers.arxiv_2304_07278.activeExplorePairs`. -/
theorem activeExplorePairs_def {S A : Type*} [Fintype S] [Fintype A] (N : ℕ) (ξ : ℝ)
    (meanDHat : S → A → ℝ) :
    activeExplorePairs N ξ meanDHat =
      Finset.univ.filter fun p ↦ 4 * ξ / (N : ℝ) ≤ meanDHat p.1 p.2 := by rfl

/-- Membership characterization for `Papers.arxiv_2304_07278.activeExplorePairs`. -/
@[simp, grind =]
theorem mem_activeExplorePairs_iff {S A : Type*} [Fintype S] [Fintype A] (N : ℕ) (ξ : ℝ)
    (meanDHat : S → A → ℝ) (p : S × A) :
    p ∈ activeExplorePairs N ξ meanDHat ↔ 4 * ξ / (N : ℝ) ≤ meanDHat p.1 p.2 := by
  simp [activeExplorePairs_def]

/-- Lower bound on `lowerSampleBoundNat` on active exploration pairs `(s, a) ∈ ℐ_h`:
`(1 / 8) * (1 / H + K * meanDHat s a) ≤ lowerSampleBoundNat ...` and
`1 ≤ lowerSampleBoundNat ...`. -/
theorem one_add_mul_le_lowerSampleBoundNat_of_mem_activeExplorePairs
    {S A : Type*} [Fintype S] [Fintype A] {K N H : ℕ} {ξ δ c_xi : ℝ}
    {meanDHat : S → A → ℝ} {s : S} {a : A}
    (hH : 1 ≤ H) (hN : 1 ≤ N) (hNKH : N ≤ K * H)
    (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc_xi : 16 ≤ c_xi)
    (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
      Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ))
    (hmem : (s, a) ∈ activeExplorePairs N ξ meanDHat) :
    (1 / 8 : ℝ) * (1 / (H : ℝ) + (K : ℝ) * meanDHat s a) ≤
        (lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A)
          (meanDHat s a) : ℝ) ∧
      1 ≤ lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A) (meanDHat s a) := by
  have hS1 : (1 : ℝ) ≤ Fintype.card S :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hHSA)
  have hA1 : (1 : ℝ) ≤ Fintype.card A :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hHSA)
  set Hr : ℝ := (H : ℝ); set Sr : ℝ := (Fintype.card S : ℝ)
  set Ar : ℝ := (Fintype.card A : ℝ); set Kr : ℝ := (K : ℝ); set Nr : ℝ := (N : ℝ)
  set L0 : ℝ := Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ)
  have hH1 : 1 ≤ Hr := Nat.one_le_cast.mpr hH
  have hN1 : 1 ≤ Nr := Nat.one_le_cast.mpr hN
  have hNKHr : Nr ≤ Kr * Hr := by dsimp only [Nr, Kr, Hr]; exact_mod_cast hNKH
  have hHSA_real : (2 : ℝ) ≤ Hr * Sr * Ar := by dsimp only [Hr, Sr, Ar]; exact_mod_cast hHSA
  have h2_lt : (2 : ℝ) < (H * Fintype.card S * Fintype.card A : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]
    have : (H * Fintype.card S * Fintype.card A : ℝ) = Hr * Sr * Ar := by simp [Hr, Sr, Ar]
    nlinarith
  have hL0_d : (0.69 : ℝ) < L0 :=
    (by linarith [Real.log_two_gt_d9] : (0.69 : ℝ) < Real.log 2).trans
      (Real.log_lt_log zero_lt_two h2_lt)
  have hξ_nn : 0 ≤ ξ := by rw [hξ]; positivity
  have hmean : 4 * ξ / Nr ≤ meanDHat s a := by simpa [mem_activeExplorePairs_iff, Nr] using hmem
  have hKd : 4 * Kr * ξ / Nr ≤ Kr * meanDHat s a := by
    rw [show 4 * Kr * ξ / Nr = Kr * (4 * ξ / Nr) by ring]
    exact mul_le_mul_of_nonneg_left hmean (by positivity)
  have hK_div_N : 1 / Hr ≤ Kr / Nr :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have hHSA_sq : 4 ≤ Hr ^ 2 * Sr ^ 3 * Ar ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hHSA_real 2
    have := one_le_mul_of_one_le_of_one_le hS1 hA1
    nlinarith
  have hKξ_div_N : 64 * L0 ≤ Kr * ξ / Nr := by
    have hξ_div_H : 64 * L0 ≤ ξ / Hr := by
      rw [hξ, show c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
          Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) / Hr =
          c_xi * (Hr ^ 2 * Sr ^ 3 * Ar ^ 3) * L0 by field_simp [(by positivity : Hr ≠ 0)]; rfl]
      nlinarith [mul_le_mul_of_nonneg_right hHSA_sq (by positivity : 0 ≤ c_xi * L0)]
    calc 64 * L0 ≤ ξ / Hr := hξ_div_H
      _ = (1 / Hr) * ξ := by ring
      _ ≤ (Kr / Nr) * ξ := mul_le_mul_of_nonneg_right hK_div_N hξ_nn
      _ = Kr * ξ / Nr := by ring
  have hinvH : 1 / Hr ≤ 1 := div_le_one_of_le₀ hH1 (by positivity)
  set R : ℝ := lowerSampleBoundReal K N ξ δ H (Fintype.card S) (Fintype.card A) (meanDHat s a)
  have hR_lb : (1 / 8 : ℝ) * (1 / Hr + Kr * meanDHat s a) + 1 ≤ R := by
    have h1 : Kr * ξ / (8 * Nr) + 3 * (Kr * ξ / (8 * Nr)) ≤
        (1 / 8 : ℝ) * (Kr * meanDHat s a) := by
      rw [show Kr * ξ / (8 * Nr) + 3 * (Kr * ξ / (8 * Nr)) =
          (1 / 8 : ℝ) * (4 * Kr * ξ / Nr) by ring]
      exact mul_le_mul_of_nonneg_left hKd (by norm_num)
    have h38 : 24 * L0 ≤ 3 * (Kr * ξ / (8 * Nr)) := by
      rw [show 3 * (Kr * ξ / (8 * Nr)) = (3 / 8 : ℝ) * (Kr * ξ / Nr) by ring]; linarith
    have hcore : (1 / 8 : ℝ) * (1 / Hr + Kr * meanDHat s a) + 1 ≤
        Kr / 4 * meanDHat s a - Kr * ξ / (8 * Nr) - 3 * L0 := by linarith
    rw [show R = max (Kr / 4 * meanDHat s a - Kr * ξ / (8 * Nr) - 3 * L0) 0 by
      simp [R, lowerSampleBoundReal_def, Kr, Nr, L0]]
    exact hcore.trans (le_max_left _ _)
  have hmean_nn : 0 ≤ meanDHat s a := (div_nonneg (by positivity) (by positivity)).trans hmean
  have htarget_nn : 0 ≤ (1 / 8 : ℝ) * (1 / Hr + Kr * meanDHat s a) := by
    have : 0 < Hr := Nat.cast_pos.mpr hH; have : 0 ≤ Kr := Nat.cast_nonneg K; positivity
  constructor
  · have hlt : R < (lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A)
        (meanDHat s a) : ℝ) + 1 := by rw [lowerSampleBoundNat_def]; exact Nat.lt_floor_add_one R
    linarith
  · rw [lowerSampleBoundNat_def]
    exact Nat.le_floor (by rw [Nat.cast_one]; linarith)

/-- Inverse upper bound on `lowerSampleBoundNat` on active exploration pairs `(s, a) ∈ ℐ_h`. -/
theorem one_div_lowerSampleBoundNat_le_of_mem_activeExplorePairs
    {S A : Type*} [Fintype S] [Fintype A] {K N H : ℕ} {ξ δ c_xi : ℝ}
    {meanDHat : S → A → ℝ} {s : S} {a : A}
    (hH : 1 ≤ H) (hN : 1 ≤ N) (hNKH : N ≤ K * H)
    (hHSA : 2 ≤ H * Fintype.card S * Fintype.card A)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hc_xi : 16 ≤ c_xi)
    (hξ : ξ = c_xi * (H : ℝ) ^ 3 * (Fintype.card S : ℝ) ^ 3 * (Fintype.card A : ℝ) ^ 3 *
      Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ))
    (hmem : (s, a) ∈ activeExplorePairs N ξ meanDHat) :
    1 / (lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A)
        (meanDHat s a) : ℝ) ≤
      8 / (1 / (H : ℝ) + (K : ℝ) * meanDHat s a) := by
  obtain ⟨hle, _⟩ := one_add_mul_le_lowerSampleBoundNat_of_mem_activeExplorePairs
    hH hN hNKH hHSA hδ0 hδ1 hc_xi hξ hmem
  have hHSA_r : (2 : ℝ) ≤ (H * Fintype.card S * Fintype.card A : ℝ) := by exact_mod_cast hHSA
  have hL0 : 0 < Real.log ((H * Fintype.card S * Fintype.card A : ℝ) / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hξ_nn : 0 ≤ ξ := by rw [hξ]; positivity
  have hmean_nn : 0 ≤ meanDHat s a :=
    (div_nonneg (by positivity) (Nat.cast_nonneg N)).trans
      ((mem_activeExplorePairs_iff N ξ meanDHat (s, a)).mp hmem)
  have hden_pos : 0 < (1 / 8 : ℝ) * (1 / (H : ℝ) + (K : ℝ) * meanDHat s a) := by
    have : (0 : ℝ) < H := Nat.cast_pos.mpr hH; positivity
  calc 1 / (lowerSampleBoundNat K N ξ δ H (Fintype.card S) (Fintype.card A) (meanDHat s a) : ℝ)
      ≤ 1 / ((1 / 8 : ℝ) * (1 / (H : ℝ) + (K : ℝ) * meanDHat s a)) :=
          one_div_le_one_div_of_le hden_pos hle
    _ = 8 / (1 / (H : ℝ) + (K : ℝ) * meanDHat s a) := by
          rw [show (1 / 8 : ℝ) * (1 / (H : ℝ) + (K : ℝ) * meanDHat s a) =
              (1 / (H : ℝ) + (K : ℝ) * meanDHat s a) / 8 by ring, one_div_div]

end ActiveExplorePairs

/-! ### 4. Analytical inequalities and sample-threshold implications -/

section AnalyticalInequalities

/-- Elementary ratio inequality `min (x / y) (u / w) ≤ (x + u) / (y + w)` for `0 < y, w`. -/
theorem min_div_le_add_div {x y u w : ℝ} (hy : 0 < y) (hw : 0 < w) :
    min (x / y) (u / w) ≤ (x + u) / (y + w) := by
  rw [le_div_iff₀ (add_pos hy hw)]
  have h1 := (mul_le_mul_of_nonneg_right (min_le_left (x / y) (u / w)) hy.le).trans_eq
    (div_mul_cancel₀ x hy.ne')
  have h2 := (mul_le_mul_of_nonneg_right (min_le_right (x / y) (u / w)) hw.le).trans_eq
    (div_mul_cancel₀ u hw.ne')
  linarith

/-- Square-root clipping bound `min (√(a / y)) H ≤ √((a + H) / (y + 1 / H))` for `0 < y, H`. -/
theorem min_sqrt_div_le {a y H : ℝ} (hy : 0 < y) (hH : 0 < H) :
    min (√(a / y)) H ≤ √((a + H) / (y + 1 / H)) := by
  have hdiv := min_div_le_add_div (x := a) (u := H) hy (one_div_pos.mpr hH)
  have hmin : min (√(a / y)) H ≤ √(min (a / y) (H / (1 / H))) := by
    rcases le_total (a / y) (H / (1 / H)) with h | h
    · rw [min_eq_left h]; exact min_le_left _ _
    · rw [min_eq_right h, show H / (1 / H) = H ^ 2 by field_simp [hH.ne'], Real.sqrt_sq hH.le]
      exact min_le_right _ _
  exact hmin.trans (Real.sqrt_le_sqrt hdiv)

/-- Quadratic self-bounding inequality: if `0 ≤ x` and `x ≤ a * √x + b`, then `x ≤ a ^ 2 + 2b`. -/
theorem le_of_le_mul_sqrt_add {x a b : ℝ} (hx : 0 ≤ x) (hle : x ≤ a * √x + b) :
    x ≤ a ^ 2 + 2 * b := by
  have hsq : 0 ≤ (√x - a) ^ 2 := sq_nonneg _
  have hsub : (√x - a) ^ 2 = x - 2 * a * √x + a ^ 2 := by rw [sub_sq, Real.sq_sqrt hx]; ring
  linarith

private lemma pow3_mono {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    x ^ a₁ * y ^ b₁ * z ^ c₁ ≤ x ^ a₂ * y ^ b₂ * z ^ c₂ := by
  gcongr

private lemma le_sqrt_K_of_le_N {c_N : ℝ} (hcN : 0 < c_N) {H SCard ACard K N : ℕ} {δ : ℝ}
    (hH : 1 ≤ H) (hHSA : 2 ≤ H * SCard * ACard) (hK : 1 ≤ K)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hNKH : N ≤ K * H)
    (hN : c_N * √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) *
      Real.log ((H * SCard * ACard : ℝ) / δ) ≤ (N : ℝ)) :
    Real.log 2 < Real.log ((H * SCard * ACard : ℝ) / δ) ∧
      √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) =
        (H : ℝ) * √((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) * √(K : ℝ) ∧
      c_N * √((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) *
          Real.log ((H * SCard * ACard : ℝ) / δ) ≤ √(K : ℝ) ∧
      c_N ^ 2 * ((H : ℝ) ^ 7 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7) *
          (Real.log ((H * SCard * ACard : ℝ) / δ)) ^ 2 ≤ (K : ℝ) := by
  set Hr : ℝ := (H : ℝ); set Sr : ℝ := (SCard : ℝ); set Ar : ℝ := (ACard : ℝ)
  set Kr : ℝ := (K : ℝ); set Nr : ℝ := (N : ℝ)
  set L0 : ℝ := Real.log ((H * SCard * ACard : ℝ) / δ)
  have hH_pos : 0 < Hr := Nat.cast_pos.mpr hH
  have hK_pos : 0 < Kr := Nat.cast_pos.mpr hK
  have hNKHr : Nr ≤ Kr * Hr := by dsimp only [Nr, Kr, Hr]; exact_mod_cast hNKH
  have hHSA_real : (2 : ℝ) ≤ (H * SCard * ACard : ℝ) := by exact_mod_cast hHSA
  have hL0_gt : Real.log 2 < L0 := Real.log_lt_log zero_lt_two (by rw [lt_div_iff₀ hδ0]; nlinarith)
  have hsplit : √(Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr) = Hr * √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * √Kr := by
    rw [show Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr = Hr ^ 2 * ((Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * Kr) by ring,
      Real.sqrt_mul (sq_nonneg Hr), Real.sqrt_sq hH_pos.le, Real.sqrt_mul (by positivity)]
    ring
  have hK_cancel : c_N * √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * √Kr * L0 ≤ Kr := by
    have hKH : c_N * Hr * √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * √Kr * L0 ≤ Kr * Hr := by
      rw [show c_N * Hr * √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * √Kr * L0 =
          c_N * (Hr * √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * √Kr) * L0 by ring, ← hsplit]
      exact hN.trans hNKHr
    exact le_of_mul_le_mul_right (by linarith) hH_pos
  have hsqrt_le : c_N * √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * L0 ≤ √Kr := le_of_mul_le_mul_right
    (by rw [Real.mul_self_sqrt hK_pos.le]; linarith) (Real.sqrt_pos.mpr hK_pos)
  have hsq : c_N ^ 2 * (Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * L0 ^ 2 ≤ Kr := by
    have hL0_pos : 0 < L0 := lt_trans (by linarith [Real.log_two_gt_d9]) hL0_gt
    have hpow := pow_le_pow_left₀ (by positivity) hsqrt_le 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hK_pos.le] at hpow
    linarith
  exact ⟨hL0_gt, hsplit, hsqrt_le, hsq⟩

/-- For any `M > 0`, choosing `c_N > 0` large enough ensures that
`K * H ≥ N ≥ c_N * √(H^9 * S^7 * A^7 * K) * log(HSA / δ)` implies
`K ≥ M * H^4 * S^2 * A * log(K * H / δ)`. -/
theorem exists_cN_of_target_K_H4S2A {M : ℝ} (hM : 0 < M) :
    ∃ c_N : ℝ, 0 < c_N ∧
      ∀ {H SCard ACard K N : ℕ} {δ : ℝ},
        1 ≤ H → 1 ≤ SCard → 1 ≤ ACard → 2 ≤ H * SCard * ACard → 1 ≤ K →
        0 < δ → δ < 1 → N ≤ K * H →
        c_N * √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) *
            Real.log ((H * SCard * ACard : ℝ) / δ) ≤ (N : ℝ) →
        M * (H : ℝ) ^ 4 * (SCard : ℝ) ^ 2 * (ACard : ℝ) * Real.log ((K * H : ℝ) / δ) ≤
          (K : ℝ) := by
  have hL2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨max (64 * M ^ 2 / Real.log 2 ^ 3 + 1) (2 * M / Real.log 2 + 1), by positivity, ?_⟩
  intro H SCard ACard K N δ hH hS hA hHSA hK hδ0 hδ1 hNKH hN
  set c_N : ℝ := max (64 * M ^ 2 / Real.log 2 ^ 3 + 1) (2 * M / Real.log 2 + 1)
  have hcN1 : 1 ≤ c_N := (by linarith [div_pos (by linarith : 0 < 2 * M) hL2_pos] :
    1 ≤ 2 * M / Real.log 2 + 1).trans (le_max_right _ _)
  have hcN_pos : 0 < c_N := by linarith
  have hcN_cubed : 64 * M ^ 2 ≤ c_N ^ 3 * Real.log 2 ^ 3 :=
    ((div_le_iff₀ (pow_pos hL2_pos 3)).mp (le_trans (by linarith) (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hcN1 (by norm_num)) (pow_nonneg hL2_pos.le 3))
  have hcN_sq : 2 * M ≤ c_N ^ 2 * Real.log 2 :=
    ((div_le_iff₀ hL2_pos).mp (le_trans (by linarith) (le_max_right _ _))).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hcN1 (by norm_num)) hL2_pos.le)
  obtain ⟨hL0_gt, _, hsqrt_le, hsq⟩ := le_sqrt_K_of_le_N hcN_pos hH hHSA hK hδ0 hδ1 hNKH hN
  set Hr : ℝ := (H : ℝ); set Sr : ℝ := (SCard : ℝ); set Ar : ℝ := (ACard : ℝ); set Kr : ℝ := (K : ℝ)
  set L0 : ℝ := Real.log ((H * SCard * ACard : ℝ) / δ)
  have hH1 : 1 ≤ Hr := Nat.one_le_cast.mpr hH
  have hS1 : 1 ≤ Sr := Nat.one_le_cast.mpr hS
  have hA1 : 1 ≤ Ar := Nat.one_le_cast.mpr hA
  have hL0_pos : 0 < L0 := hL2_pos.trans hL0_gt
  have hL0_sq : Real.log 2 * L0 ≤ L0 ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hL0_gt.le hL0_pos.le
  have hhalf1 : M * Hr ^ 4 * Sr ^ 2 * Ar * L0 ≤ Kr / 2 := by
    have hmono1 : Hr ^ 4 * Sr ^ 2 * Ar ≤ Hr ^ 7 * Sr ^ 7 * Ar ^ 7 := by
      simpa only [pow_one] using pow3_mono hH1 hS1 hA1
        (show 4 ≤ 7 by norm_num) (show 2 ≤ 7 by norm_num) (show 1 ≤ 7 by norm_num)
    have h2K : 2 * (M * Hr ^ 4 * Sr ^ 2 * Ar * L0) ≤ Kr := calc
      2 * (M * Hr ^ 4 * Sr ^ 2 * Ar * L0) = (2 * M) * (Hr ^ 4 * Sr ^ 2 * Ar) * L0 := by ring
      _ ≤ (c_N ^ 2 * Real.log 2) * (Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * L0 := by gcongr
      _ = c_N ^ 2 * (Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * (Real.log 2 * L0) := by ring
      _ ≤ c_N ^ 2 * (Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * L0 ^ 2 := by gcongr
      _ ≤ Kr := hsq
    linarith
  set t : ℝ := √(√Kr)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK))
  have ht2 : t ^ 2 = √Kr := Real.sq_sqrt (Real.sqrt_nonneg Kr)
  have ht4 : t ^ 4 = Kr := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2, Real.sq_sqrt (by positivity)]
  have hlogK_le : Real.log Kr ≤ 4 * t := by
    have hlogt : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
    rw [← ht4, Real.log_pow]; norm_num; linarith
  have hsqrt_lb : c_N * (Hr ^ 3 * Sr ^ 3 * Ar ^ 3) * L0 ≤ √Kr := by
    have hsqrt_HSA : Hr ^ 3 * Sr ^ 3 * Ar ^ 3 ≤ √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7) := by
      rw [Real.le_sqrt' (by positivity),
        show (Hr ^ 3 * Sr ^ 3 * Ar ^ 3) ^ 2 = Hr ^ 6 * Sr ^ 6 * Ar ^ 6 by ring]
      exact pow3_mono hH1 hS1 hA1 (by norm_num) (by norm_num) (by norm_num)
    exact (by gcongr : c_N * (Hr ^ 3 * Sr ^ 3 * Ar ^ 3) * L0 ≤
      c_N * √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * L0).trans hsqrt_le
  have ht3_sq : (8 * M * Hr ^ 4 * Sr ^ 2 * Ar) ^ 2 ≤ (t ^ 3) ^ 2 := by
    have hpow_HSA : (Hr ^ 4 * Sr ^ 2 * Ar) ^ 2 ≤ Hr ^ 10 * Sr ^ 10 * Ar ^ 10 := by
      rw [show (Hr ^ 4 * Sr ^ 2 * Ar) ^ 2 = Hr ^ 8 * Sr ^ 4 * Ar ^ 2 by ring]
      exact pow3_mono hH1 hS1 hA1 (by norm_num) (by norm_num) (by norm_num)
    rw [show (t ^ 3) ^ 2 = Kr * √Kr by rw [show (t ^ 3) ^ 2 = t ^ 4 * t ^ 2 by ring, ht4, ht2]]
    calc (8 * M * Hr ^ 4 * Sr ^ 2 * Ar) ^ 2 = (64 * M ^ 2) * (Hr ^ 4 * Sr ^ 2 * Ar) ^ 2 := by ring
      _ ≤ (c_N ^ 3 * Real.log 2 ^ 3) * (Hr ^ 10 * Sr ^ 10 * Ar ^ 10) := by gcongr
      _ ≤ (c_N ^ 3 * L0 ^ 3) * (Hr ^ 10 * Sr ^ 10 * Ar ^ 10) := by gcongr
      _ = (c_N ^ 2 * (Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * L0 ^ 2) *
            (c_N * (Hr ^ 3 * Sr ^ 3 * Ar ^ 3) * L0) := by ring
      _ ≤ Kr * √Kr := mul_le_mul hsq hsqrt_lb (by positivity) (by positivity)
  have hhalf2 : M * Hr ^ 4 * Sr ^ 2 * Ar * Real.log Kr ≤ Kr / 2 := by
    have ht3_lb := (abs_le_of_sq_le_sq' ht3_sq (by positivity)).2
    calc M * Hr ^ 4 * Sr ^ 2 * Ar * Real.log Kr
        ≤ M * Hr ^ 4 * Sr ^ 2 * Ar * (4 * t) := by gcongr
      _ = (t / 2) * (8 * M * Hr ^ 4 * Sr ^ 2 * Ar) := by ring
      _ ≤ (t / 2) * t ^ 3 := mul_le_mul_of_nonneg_left ht3_lb (by positivity)
      _ = Kr / 2 := by rw [← ht4]; ring
  have hlog_split : Real.log ((K * H : ℝ) / δ) ≤ Real.log Kr + L0 := by
    have hHr_pos : 0 < Hr / δ := div_pos (by linarith) hδ0
    have hSA : 1 ≤ Sr * Ar := one_le_mul_of_one_le_of_one_le hS1 hA1
    have hle_HSA : Hr / δ ≤ (H * SCard * ACard : ℝ) / δ :=
      div_le_div_of_nonneg_right (by calc Hr = Hr * 1 := by ring
        _ ≤ Hr * (Sr * Ar) := mul_le_mul_of_nonneg_left hSA (by positivity)
        _ = (H * SCard * ACard : ℝ) := by simp [Hr, Sr, Ar]; ring) hδ0.le
    rw [show (K * H : ℝ) / δ = Kr * (Hr / δ) by simp [Kr, Hr]; ring,
      Real.log_mul (by positivity) hHr_pos.ne']
    exact add_le_add le_rfl (Real.log_le_log hHr_pos hle_HSA)
  calc M * Hr ^ 4 * Sr ^ 2 * Ar * Real.log ((K * H : ℝ) / δ)
      ≤ M * Hr ^ 4 * Sr ^ 2 * Ar * (Real.log Kr + L0) := by gcongr
    _ = M * Hr ^ 4 * Sr ^ 2 * Ar * Real.log Kr + M * Hr ^ 4 * Sr ^ 2 * Ar * L0 := by ring
    _ ≤ Kr / 2 + Kr / 2 := add_le_add hhalf2 hhalf1
    _ = Kr := by ring

/-- For any `M > 0` and `c_xi ≥ 0`, choosing `c_N > 0` large enough ensures that
`K * H ≥ N ≥ c_N * √(H^9 * S^7 * A^7 * K) * log(HSA / δ)` implies both
`N ≥ M * H * S * A * ξ` and `N ≥ M * √(H * S * A * K) * ξ`, where
`ξ = c_xi * H^3 * S^3 * A^3 * log(HSA / δ)`. -/
theorem exists_cN_of_target_N_div {M c_xi : ℝ} (hM : 0 < M) (hc_xi : 0 ≤ c_xi) :
    ∃ c_N : ℝ, 0 < c_N ∧
      ∀ {H SCard ACard K N : ℕ} {δ : ℝ},
        1 ≤ H → 1 ≤ SCard → 1 ≤ ACard → 2 ≤ H * SCard * ACard → 1 ≤ K →
        0 < δ → δ < 1 → N ≤ K * H →
        c_N * √((H : ℝ) ^ 9 * (SCard : ℝ) ^ 7 * (ACard : ℝ) ^ 7 * (K : ℝ)) *
            Real.log ((H * SCard * ACard : ℝ) / δ) ≤ (N : ℝ) →
        M * (H : ℝ) * (SCard : ℝ) * (ACard : ℝ) *
            (c_xi * (H : ℝ) ^ 3 * (SCard : ℝ) ^ 3 * (ACard : ℝ) ^ 3 *
              Real.log ((H * SCard * ACard : ℝ) / δ)) ≤ (N : ℝ) ∧
          M * √((H : ℝ) * (SCard : ℝ) * (ACard : ℝ) * (K : ℝ)) *
            (c_xi * (H : ℝ) ^ 3 * (SCard : ℝ) ^ 3 * (ACard : ℝ) ^ 3 *
              Real.log ((H * SCard * ACard : ℝ) / δ)) ≤ (N : ℝ) := by
  have hL2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨max (M * c_xi / Real.log 2 + 1) (M * c_xi + 1), by positivity, ?_⟩
  intro H SCard ACard K N δ hH hS hA hHSA hK hδ0 hδ1 hNKH hN
  set c_N : ℝ := max (M * c_xi / Real.log 2 + 1) (M * c_xi + 1)
  have hcN1 : 1 ≤ c_N :=
    (by linarith [mul_nonneg hM.le hc_xi] : 1 ≤ M * c_xi + 1).trans (le_max_right _ _)
  have hcN_pos : 0 < c_N := by linarith
  have hcN_ge : M * c_xi ≤ c_N := le_trans (by linarith) (le_max_right _ _)
  have hcN_sq : M * c_xi ≤ c_N ^ 2 * Real.log 2 :=
    ((div_le_iff₀ hL2_pos).mp (le_trans (by linarith) (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hcN1 (by norm_num)) hL2_pos.le)
  obtain ⟨hL0_gt, hsplit, hsqrt_le, _⟩ := le_sqrt_K_of_le_N hcN_pos hH hHSA hK hδ0 hδ1 hNKH hN
  set Hr : ℝ := (H : ℝ); set Sr : ℝ := (SCard : ℝ); set Ar : ℝ := (ACard : ℝ)
  set Kr : ℝ := (K : ℝ); set Nr : ℝ := (N : ℝ)
  set L0 : ℝ := Real.log ((H * SCard * ACard : ℝ) / δ)
  have hH1 : 1 ≤ Hr := Nat.one_le_cast.mpr hH
  have hS1 : 1 ≤ Sr := Nat.one_le_cast.mpr hS
  have hA1 : 1 ≤ Ar := Nat.one_le_cast.mpr hA
  have hL0_pos : 0 < L0 := hL2_pos.trans hL0_gt
  constructor
  · have hN_sq : c_N ^ 2 * Hr ^ 8 * Sr ^ 7 * Ar ^ 7 * L0 ^ 2 ≤ Nr := calc
      c_N ^ 2 * Hr ^ 8 * Sr ^ 7 * Ar ^ 7 * L0 ^ 2
          = c_N * Hr * (√(Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7)) *
              (c_N * L0) * L0 := by rw [Real.mul_self_sqrt (by positivity)]; ring
      _ = c_N * Hr * √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7) *
            (c_N * √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * L0) * L0 := by ring
      _ ≤ c_N * Hr * √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7) * √Kr * L0 := by gcongr
      _ = c_N * √(Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr) * L0 := by rw [hsplit]; ring
      _ ≤ Nr := hN
    have hpow := pow3_mono hH1 hS1 hA1
      (show 4 ≤ 8 by norm_num) (show 4 ≤ 7 by norm_num) (show 4 ≤ 7 by norm_num)
    have hL0_sq : Real.log 2 * L0 ≤ L0 ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hL0_gt.le hL0_pos.le
    calc M * Hr * Sr * Ar * (c_xi * Hr ^ 3 * Sr ^ 3 * Ar ^ 3 * L0)
        = (M * c_xi) * (Hr ^ 4 * Sr ^ 4 * Ar ^ 4) * L0 := by ring
      _ ≤ (c_N ^ 2 * Real.log 2) * (Hr ^ 8 * Sr ^ 7 * Ar ^ 7) * L0 := by gcongr
      _ = c_N ^ 2 * Hr ^ 8 * Sr ^ 7 * Ar ^ 7 * (Real.log 2 * L0) := by ring
      _ ≤ c_N ^ 2 * Hr ^ 8 * Sr ^ 7 * Ar ^ 7 * L0 ^ 2 := by gcongr
      _ ≤ Nr := hN_sq
  · have hsqrt_eq : Hr ^ 3 * Sr ^ 3 * Ar ^ 3 * √(Hr * Sr * Ar * Kr) =
        √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7 * Kr) := by
      rw [show Hr ^ 3 * Sr ^ 3 * Ar ^ 3 = √((Hr ^ 3 * Sr ^ 3 * Ar ^ 3) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm, ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have hH79 : Hr ^ 7 ≤ Hr ^ 9 := pow_le_pow_right₀ hH1 (by norm_num)
    have hsqrt_le_9 : √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7 * Kr) ≤ √(Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr) :=
      Real.sqrt_le_sqrt (by gcongr)
    calc M * √(Hr * Sr * Ar * Kr) * (c_xi * Hr ^ 3 * Sr ^ 3 * Ar ^ 3 * L0)
        = (M * c_xi) * (Hr ^ 3 * Sr ^ 3 * Ar ^ 3 * √(Hr * Sr * Ar * Kr)) * L0 := by ring
      _ = (M * c_xi) * √(Hr ^ 7 * Sr ^ 7 * Ar ^ 7 * Kr) * L0 := by rw [hsqrt_eq]
      _ ≤ c_N * √(Hr ^ 9 * Sr ^ 7 * Ar ^ 7 * Kr) * L0 := by gcongr
      _ ≤ Nr := hN

end AnalyticalInequalities

/-! ### 5. Finite-type `PMF` product and sequential bind probability bounds -/

section PMFProductAndBind

/-- Product `PMF` over a finite index type `ι` of independent `PMF (α i)` distributions. -/
def pmfPi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  PMF.ofFintype (fun f ↦ ∏ i : ι, p i (f i)) (by
    rw [← Fintype.prod_sum (fun i a ↦ p i a)]
    exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype _).symm.trans (p i).tsum_coe)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.pmfPi`. -/
theorem pmfPi_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) :
    pmfPi p = PMF.ofFintype (fun f ↦ ∏ i : ι, p i (f i)) (by
      rw [← Fintype.prod_sum (fun i a ↦ p i a)]
      exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype _).symm.trans (p i).tsum_coe) := by rfl

/-- Evaluation formula for `Papers.arxiv_2304_07278.pmfPi`. -/
@[simp, grind =]
theorem pmfPi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (f : ∀ i, α i) :
    pmfPi p f = ∏ i : ι, p i (f i) := by rw [pmfPi_def, PMF.ofFintype_apply]

/-- Identification of `(pmfPi p).toMeasure` with the Mathlib product measure `Measure.pi`. -/
theorem pmfPi_toMeasure_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] (p : ∀ i, PMF (α i)) :
    (pmfPi p).toMeasure = Measure.pi (fun i ↦ (p i).toMeasure) := by
  have : ∀ i, SigmaFinite ((p i).toMeasure) := fun i ↦ inferInstance
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hs_pi : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi fun i ↦ hs i
  rw [PMF.toMeasure_apply (pmfPi p) hs_pi, tsum_fintype]
  have hind (f : ∀ i, α i) :
      (Set.pi Set.univ s).indicator (pmfPi p) f = ∏ i : ι, (s i).indicator (p i) (f i) := by
    by_cases hf : f ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hf, pmfPi_apply]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hf i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hf]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hf
      obtain ⟨i₀, hi₀⟩ := hf
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ (p i₀))).symm
  simp_rw [hind]
  rw [← Fintype.prod_sum (fun i a ↦ (s i).indicator (p i) a)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [PMF.toMeasure_apply (p i) (hs i), tsum_fintype]

/-- Real-valued probability of a measurable set under `p.bind f`. -/
theorem pmf_bind_toMeasure_real_apply {α β : Type*} [MeasurableSpace β]
    (p : PMF α) (f : α → PMF β) {s : Set β} (hs : MeasurableSet s) :
    ((p.bind f).toMeasure).real s = ∑' a, (p a).toReal * ((f a).toMeasure).real s := by
  rw [measureReal_def, PMF.toMeasure_bind_apply p f s hs]
  have hne_top : ∀ a, p a * (f a).toMeasure s ≠ ⊤ := fun a ↦
    ENNReal.mul_ne_top (p.apply_ne_top a) (measure_ne_top (f a).toMeasure s)
  rw [ENNReal.tsum_toReal_eq hne_top]
  exact tsum_congr fun a ↦ by rw [ENNReal.toReal_mul, measureReal_def]

/-- Sequential union bound for two-stage `PMF` bind `(μ.bind fun a ↦ (k a).map (a, ·))`:
if `P(¬ GoodA a) ≤ δ₁` and `GoodA a → P_a(¬ GoodB a b) ≤ δ₂` (`0 ≤ δ₂`), then
`P(¬ (GoodA a ∧ GoodB a b)) ≤ δ₁ + δ₂`. -/
theorem pmf_bind_pair_bad_le {α β : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : PMF α) (k : α → PMF β) {GoodA : α → Prop} {GoodB : α → β → Prop}
    {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hA : (μ.toMeasure).real {a | ¬ GoodA a} ≤ δ₁)
    (hB : ∀ a, GoodA a → ((k a).toMeasure).real {b | ¬ GoodB a b} ≤ δ₂) :
    ((μ.bind fun a ↦ (k a).map (a, ·)).toMeasure).real
        {ab | ¬ (GoodA ab.1 ∧ GoodB ab.1 ab.2)} ≤ δ₁ + δ₂ := by
  have hδ₁ : 0 ≤ δ₁ := le_trans measureReal_nonneg hA
  let S : Set (α × β) := {ab | ¬ (GoodA ab.1 ∧ GoodB ab.1 ab.2)}
  have hterm (a : α) : μ a * ((k a).map (a, ·)).toOuterMeasure S ≤
      {a' | ¬ GoodA a'}.indicator μ a + μ a * ENNReal.ofReal δ₂ := by
    rw [PMF.toOuterMeasure_map_apply, ← PMF.toMeasure_apply_eq_toOuterMeasure]
    by_cases ha : GoodA a
    · rw [show (fun b ↦ (a, b)) ⁻¹' S = {b | ¬ GoodB a b} by ext b; simp [S, ha]]
      have hkb : (k a).toMeasure {b | ¬ GoodB a b} ≤ ENNReal.ofReal δ₂ := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (k a).toMeasure _)]
        exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hB a ha)
      exact (mul_le_mul_of_nonneg_left hkb (zero_le : 0 ≤ μ a)).trans le_add_self
    · have hle1 : (k a).toMeasure ((fun b ↦ (a, b)) ⁻¹' S) ≤ 1 := prob_le_one
      calc μ a * (k a).toMeasure ((fun b ↦ (a, b)) ⁻¹' S) ≤ μ a * 1 := by gcongr
        _ = {a' | ¬ GoodA a'}.indicator μ a := by rw [mul_one, Set.indicator_of_mem ha μ]
        _ ≤ {a' | ¬ GoodA a'}.indicator μ a + μ a * ENNReal.ofReal δ₂ := le_self_add
  have hmeas_le :
      (μ.bind fun a ↦ (k a).map (a, ·)).toMeasure S ≤ ENNReal.ofReal (δ₁ + δ₂) := by
    rw [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_bind_apply]
    calc ∑' a, μ a * ((k a).map (a, ·)).toOuterMeasure S
        ≤ ∑' a, ({a' | ¬ GoodA a'}.indicator μ a + μ a * ENNReal.ofReal δ₂) := tsum_le_tsum hterm
      _ = (∑' a, {a' | ¬ GoodA a'}.indicator μ a) + ∑' a, μ a * ENNReal.ofReal δ₂ := tsum_add
      _ = μ.toMeasure {a | ¬ GoodA a} + (∑' a, μ a) * ENNReal.ofReal δ₂ := by
            rw [← PMF.toOuterMeasure_apply, ← PMF.toMeasure_apply_eq_toOuterMeasure,
              ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal δ₁ + 1 * ENNReal.ofReal δ₂ := by
            refine add_le_add ?_ (by rw [μ.tsum_coe])
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ.toMeasure _)]
            exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hA)
      _ = ENNReal.ofReal (δ₁ + δ₂) := by rw [one_mul, ENNReal.ofReal_add hδ₁ hδ₂]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg hδ₁ hδ₂))

end PMFProductAndBind

end Papers.arxiv_2304_07278
