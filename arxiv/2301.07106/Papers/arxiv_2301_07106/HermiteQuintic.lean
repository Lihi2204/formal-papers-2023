module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Hermite Quintic Transition Polynomial and `C³` Piecewise Gluing

This module formalizes the `C³` piecewise gluing lemma `contDiff_three_ite_le` and the degree `≤ 5`
Hermite quintic transition polynomial `hermiteQuinticPoly` (`\label{polynomial2}`, repaired).

## Main declarations

* `contDiff_three_ite_le`: gluing two `C³` functions across a point `b` when values and
  derivatives up to order `3` match.
* `hermiteQuinticPoly`, `polynomial2`: degree `≤ 5` Hermite transition polynomial matching
  `(a₀, a₁, a₂)` at `m` and `(0, 0, 0)` at `m + 1 / m`, with uniform `L^∞` bound on
  `[m, m + 1 / m]` and `L¹` bound on its third derivative (repaired version of
  `\label{polynomial2}`).

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * `\label{polynomial2}`: `hermiteQuinticPoly`, `polynomial2` (repaired).

## Formalization Notes

* `\label{polynomial2}` (`main.tex`, lines 265--279): the third
  derivative cannot remain sign-definite on `[m, m + 1 / m]` for general `(a₀, a₁, a₂)`, nor is
  `∫_m^{m + 1 / m} |h'''| = |a₂|` valid (for `(a₀, a₁, a₂) = (1, 0, 0)` any `C³` match has
  `∫_m^{m + 1 / m} |h'''| ≥ 2 m² > 0`). We prove the repaired `L¹` bound
  `∫_m^{m + 1 / m} |h'''| ≤ 780 m² |a₀| + 408 m |a₁| + 75 |a₂|`.
-/

public section
noncomputable section

open MeasureTheory Filter Polynomial
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2301_07106

private lemma hasDerivAt_ite_le {u v u' v' : ℝ → ℝ} {b : ℝ}
    (hu_eq : u b = v b) (huv' : u' b = v' b)
    (hu : ∀ x ≤ b, HasDerivAt u (u' x) x)
    (hv : ∀ x ≥ b, HasDerivAt v (v' x) x) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ if t ≤ b then u t else v t) (if x ≤ b then u' x else v' x) x := by
  let g : ℝ → ℝ := fun t ↦ if t ≤ b then u t else v t
  rcases lt_trichotomy x b with hlt | hxb | hgt
  · rw [ite_eq_left hlt.le]
    refine (hu x hlt.le).congr_of_eventuallyEq ?_
    filter_upwards [eventually_le_nhds hlt] with t ht
    exact ite_eq_left ht
  · subst hxb
    rw [ite_eq_left le_rfl]
    have hL : HasDerivWithinAt g (u' x) (Set.Iic x) x := by
      refine (hu x le_rfl).hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
      · dsimp [g]; exact ite_eq_left ht
      · dsimp [g]; exact ite_eq_left le_rfl
    have hR : HasDerivWithinAt g (u' x) (Set.Ici x) x := by
      rw [huv']
      refine (hv x le_rfl).hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
      · rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hbt
        · dsimp [g]; rw [ite_eq_left le_rfl, hu_eq]
        · dsimp [g]; exact ite_eq_right (not_le.mpr hbt)
      · dsimp [g]; rw [ite_eq_left le_rfl, hu_eq]
    have hU := hL.union hR
    rw [Set.Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · rw [ite_eq_right (not_le.mpr hgt)]
    refine (hv x hgt.le).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with t ht
    exact ite_eq_right (not_le.mpr ht)

/-- Glue two `C³` functions across `b` when values and derivatives up to order `3` match. -/
theorem contDiff_three_ite_le {u v u₁ v₁ u₂ v₂ u₃ v₃ : ℝ → ℝ} {b : ℝ}
    (hu0 : u b = v b) (hu1 : u₁ b = v₁ b) (hu2 : u₂ b = v₂ b) (hu3 : u₃ b = v₃ b)
    (hu_0 : ∀ x ≤ b, HasDerivAt u (u₁ x) x) (hv_0 : ∀ x ≥ b, HasDerivAt v (v₁ x) x)
    (hu_1 : ∀ x ≤ b, HasDerivAt u₁ (u₂ x) x) (hv_1 : ∀ x ≥ b, HasDerivAt v₁ (v₂ x) x)
    (hu_2 : ∀ x ≤ b, HasDerivAt u₂ (u₃ x) x) (hv_2 : ∀ x ≥ b, HasDerivAt v₂ (v₃ x) x)
    (hu3_cont : ContinuousOn u₃ (Set.Iic b)) (hv3_cont : ContinuousOn v₃ (Set.Ici b)) :
    ContDiff ℝ 3 (fun t : ℝ ↦ if t ≤ b then u t else v t) ∧
      (deriv^[1] (fun t : ℝ ↦ if t ≤ b then u t else v t) =
        fun t : ℝ ↦ if t ≤ b then u₁ t else v₁ t) ∧
      (deriv^[2] (fun t : ℝ ↦ if t ≤ b then u t else v t) =
        fun t : ℝ ↦ if t ≤ b then u₂ t else v₂ t) ∧
      (deriv^[3] (fun t : ℝ ↦ if t ≤ b then u t else v t) =
        fun t : ℝ ↦ if t ≤ b then u₃ t else v₃ t) := by
  let g0 : ℝ → ℝ := fun t ↦ if t ≤ b then u t else v t
  let g1 : ℝ → ℝ := fun t ↦ if t ≤ b then u₁ t else v₁ t
  let g2 : ℝ → ℝ := fun t ↦ if t ≤ b then u₂ t else v₂ t
  let g3 : ℝ → ℝ := fun t ↦ if t ≤ b then u₃ t else v₃ t
  have hd0 : ∀ x : ℝ, HasDerivAt g0 (g1 x) x := hasDerivAt_ite_le hu0 hu1 hu_0 hv_0
  have hd1 : ∀ x : ℝ, HasDerivAt g1 (g2 x) x := hasDerivAt_ite_le hu1 hu2 hu_1 hv_1
  have hd2 : ∀ x : ℝ, HasDerivAt g2 (g3 x) x := hasDerivAt_ite_le hu2 hu3 hu_2 hv_2
  have hg3_cont : Continuous g3 :=
    continuous_if_le continuous_id continuous_const hu3_cont hv3_cont fun x hx ↦ by
      rw [show x = b from hx, hu3]
  have hderiv0 : deriv g0 = g1 := funext fun x ↦ (hd0 x).deriv
  have hderiv1 : deriv g1 = g2 := funext fun x ↦ (hd1 x).deriv
  have hderiv2 : deriv g2 = g3 := funext fun x ↦ (hd2 x).deriv
  have hc2 : ContDiff ℝ 1 g2 :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd2 x).differentiableAt, by rwa [hderiv2]⟩
  have hc1 : ContDiff ℝ 2 g1 := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hd1 x).differentiableAt, by simp, ?_⟩
    rwa [hderiv1]
  have hc0 : ContDiff ℝ 3 g0 := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hd0 x).differentiableAt, by simp, ?_⟩
    rwa [hderiv0]
  refine ⟨hc0, ?_, ?_, ?_⟩
  · simpa [g0, g1] using hderiv0
  · change deriv (deriv g0) = g2
    rw [hderiv0, hderiv1]
  · change deriv (deriv (deriv g0)) = g3
    rw [hderiv0, hderiv1, hderiv2]

/-! ### Hermite quintic transition polynomial -/

private def quinticBase0 : Polynomial ℝ :=
  1 - 10 * X ^ 3 + 15 * X ^ 4 - 6 * X ^ 5

private def quinticBase1 : Polynomial ℝ :=
  X - 6 * X ^ 3 + 8 * X ^ 4 - 3 * X ^ 5

private def quinticBase2 : Polynomial ℝ :=
  C (1 / 2) * (X ^ 2 - 3 * X ^ 3 + 3 * X ^ 4 - X ^ 5)

private lemma quinticBase0_natDegree : quinticBase0.natDegree ≤ 5 := by
  dsimp [quinticBase0]; compute_degree!

private lemma quinticBase1_natDegree : quinticBase1.natDegree ≤ 5 := by
  dsimp [quinticBase1]; compute_degree!

private lemma quinticBase2_natDegree : quinticBase2.natDegree ≤ 5 := by
  dsimp [quinticBase2]; compute_degree!

private lemma quinticBase0_eval_eq (t : ℝ) :
    quinticBase0.eval t = (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by
  dsimp [quinticBase0]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_one,
    eval_X]; ring

private lemma quinticBase1_eval_eq (t : ℝ) :
    quinticBase1.eval t = (1 - t) ^ 3 * (t + 3 * t ^ 2) := by
  dsimp [quinticBase1]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X]; ring

private lemma quinticBase2_eval_eq (t : ℝ) :
    quinticBase2.eval t = (1 / 2) * t ^ 2 * (1 - t) ^ 3 := by
  dsimp [quinticBase2]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_ofNat,
    eval_X]; ring

private lemma quinticBase0_deriv1 :
    derivative quinticBase0 = -30 * X ^ 2 + 60 * X ^ 3 - 30 * X ^ 4 := by
  dsimp [quinticBase0]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_ofNat,
    derivative_one, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma quinticBase0_deriv2 :
    derivative (derivative quinticBase0) = -60 * X + 180 * X ^ 2 - 120 * X ^ 3 := by
  rw [quinticBase0_deriv1]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_neg,
    derivative_ofNat, derivative_X, zero_mul, neg_zero, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma quinticBase0_deriv3 :
    derivative (derivative (derivative quinticBase0)) = -60 + 360 * X - 360 * X ^ 2 := by
  rw [quinticBase0_deriv2]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_neg,
    derivative_ofNat, derivative_X, zero_mul, neg_zero, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma quinticBase1_deriv1 :
    derivative quinticBase1 = 1 - 18 * X ^ 2 + 32 * X ^ 3 - 15 * X ^ 4 := by
  dsimp [quinticBase1]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_ofNat,
    derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma quinticBase1_deriv2 :
    derivative (derivative quinticBase1) = -36 * X + 96 * X ^ 2 - 60 * X ^ 3 := by
  rw [quinticBase1_deriv1]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_ofNat,
    derivative_one, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma quinticBase1_deriv3 :
    derivative (derivative (derivative quinticBase1)) = -36 + 192 * X - 180 * X ^ 2 := by
  rw [quinticBase1_deriv2]
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_neg,
    derivative_ofNat, derivative_X, zero_mul, neg_zero, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma quinticBase2_deriv1 :
    derivative quinticBase2 = C (1 / 2) * (2 * X - 9 * X ^ 2 + 12 * X ^ 3 - 5 * X ^ 4) := by
  dsimp [quinticBase2]
  rw [derivative_C_mul]
  congr 1
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma quinticBase2_deriv2 :
    derivative (derivative quinticBase2) =
      C (1 / 2) * (2 - 18 * X + 36 * X ^ 2 - 20 * X ^ 3) := by
  rw [quinticBase2_deriv1, derivative_C_mul]
  congr 1
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

private lemma quinticBase2_deriv3 :
    derivative (derivative (derivative quinticBase2)) =
      C (1 / 2) * (-18 + 72 * X - 60 * X ^ 2) := by
  rw [quinticBase2_deriv2, derivative_C_mul]
  congr 1
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow,
    derivative_ofNat, derivative_X, zero_mul, zero_add, mul_one, C_eq_natCast]
  simp only [Nat.cast_ofNat]
  ring

/-- Degree `≤ 5` Hermite quintic polynomial on `[m, m + 1 / m]` matching `(a₀, a₁, a₂)` at `m`
and `(0, 0, 0)` at `m + 1 / m`. -/
def hermiteQuinticPoly (m a₀ a₁ a₂ : ℝ) : Polynomial ℝ :=
  let s : Polynomial ℝ := C m * (X - C m)
  C a₀ * quinticBase0.comp s + C (a₁ / m) * quinticBase1.comp s +
    C (a₂ / m ^ 2) * quinticBase2.comp s

private lemma poly_comp_affine_deriv (p : Polynomial ℝ) (m : ℝ) :
    derivative (p.comp (C m * (X - C m))) = C m * (derivative p).comp (C m * (X - C m)) := by
  rw [derivative_comp]
  simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, zero_mul, zero_add,
    sub_zero, mul_one]

private lemma hermiteQuinticPoly_eval (m a₀ a₁ a₂ x : ℝ) :
    (hermiteQuinticPoly m a₀ a₁ a₂).eval x =
      a₀ * quinticBase0.eval (m * (x - m)) +
        (a₁ / m) * quinticBase1.eval (m * (x - m)) +
        (a₂ / m ^ 2) * quinticBase2.eval (m * (x - m)) := by
  dsimp [hermiteQuinticPoly]
  simp [eval_mul, eval_sub, eval_C, eval_X]

private lemma hermiteQuinticPoly_deriv1 {m : ℝ} (hm : m ≠ 0) (a₀ a₁ a₂ : ℝ) :
    derivative (hermiteQuinticPoly m a₀ a₁ a₂) =
      let s : Polynomial ℝ := C m * (X - C m)
      C (m * a₀) * (derivative quinticBase0).comp s +
        C a₁ * (derivative quinticBase1).comp s +
        C (a₂ / m) * (derivative quinticBase2).comp s := by
  dsimp [hermiteQuinticPoly]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    poly_comp_affine_deriv]
  have h1 : C (a₁ / m) * (C m * (derivative quinticBase1).comp (C m * (X - C m))) =
      C a₁ * (derivative quinticBase1).comp (C m * (X - C m)) := by
    rw [← mul_assoc, ← C_mul, div_mul_cancel₀ a₁ hm]
  have h2 : C (a₂ / m ^ 2) * (C m * (derivative quinticBase2).comp (C m * (X - C m))) =
      C (a₂ / m) * (derivative quinticBase2).comp (C m * (X - C m)) := by
    rw [← mul_assoc, ← C_mul]
    congr 2
    field_simp [hm]
  rw [h1, h2]
  simp only [C_mul, mul_assoc]
  ring

private lemma hermiteQuinticPoly_deriv2 {m : ℝ} (hm : m ≠ 0) (a₀ a₁ a₂ : ℝ) :
    derivative (derivative (hermiteQuinticPoly m a₀ a₁ a₂)) =
      let s : Polynomial ℝ := C m * (X - C m)
      C (m ^ 2 * a₀) * (derivative (derivative quinticBase0)).comp s +
        C (m * a₁) * (derivative (derivative quinticBase1)).comp s +
        C a₂ * (derivative (derivative quinticBase2)).comp s := by
  rw [hermiteQuinticPoly_deriv1 hm]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    poly_comp_affine_deriv]
  have h2 : C (a₂ / m) * (C m * (derivative (derivative quinticBase2)).comp (C m * (X - C m))) =
      C a₂ * (derivative (derivative quinticBase2)).comp (C m * (X - C m)) := by
    rw [← mul_assoc, ← C_mul, div_mul_cancel₀ a₂ hm]
  rw [h2]
  simp only [C_mul, C_pow]
  ring

private lemma hermiteQuinticPoly_deriv3 {m : ℝ} (hm : m ≠ 0) (a₀ a₁ a₂ : ℝ) :
    derivative (derivative (derivative (hermiteQuinticPoly m a₀ a₁ a₂))) =
      let s : Polynomial ℝ := C m * (X - C m)
      C (m ^ 3 * a₀) * (derivative (derivative (derivative quinticBase0))).comp s +
        C (m ^ 2 * a₁) * (derivative (derivative (derivative quinticBase1))).comp s +
        C (m * a₂) * (derivative (derivative (derivative quinticBase2))).comp s := by
  rw [hermiteQuinticPoly_deriv2 hm]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    poly_comp_affine_deriv]
  simp only [C_mul, C_pow]
  ring

/-- **Lemma `polynomial2` (repaired)**: for every `m ≥ 1` and `a₀, a₁, a₂ : ℝ`, the Hermite quintic
`h = hermiteQuinticPoly m a₀ a₁ a₂` has degree `≤ 5`, matches `(a₀, a₁, a₂)` at `m` and
`(0, 0, 0)` at `m + 1 / m`, satisfies the uniform bound `|h x| ≤ 10 |a₀| + 4 |a₁| + (1 / 2) |a₂|`
on `[m, m + 1 / m]`, and satisfies
`∫ x in m..(m + 1 / m), |h''' x| ≤ 780 m² |a₀| + 408 m |a₁| + 75 |a₂|`. -/
theorem polynomial2 {m : ℝ} (hm : 1 ≤ m) (a₀ a₁ a₂ : ℝ) :
    let h := hermiteQuinticPoly m a₀ a₁ a₂
    h.natDegree ≤ 5 ∧
      h.eval m = a₀ ∧ (derivative h).eval m = a₁ ∧ (derivative (derivative h)).eval m = a₂ ∧
      h.eval (m + 1 / m) = 0 ∧ (derivative h).eval (m + 1 / m) = 0 ∧
        (derivative (derivative h)).eval (m + 1 / m) = 0 ∧
      (∀ x ∈ Set.Icc m (m + 1 / m),
        |h.eval x| ≤ 10 * |a₀| + 4 * |a₁| + (1 / 2) * |a₂|) ∧
      (∫ x in m..(m + 1 / m), |(derivative (derivative (derivative h))).eval x| ≤
        780 * m ^ 2 * |a₀| + 408 * m * |a₁| + 75 * |a₂|) := by
  have hm_pos : 0 < m := by linarith
  have hm_ne : m ≠ 0 := hm_pos.ne'
  dsimp only
  have hdeg : (hermiteQuinticPoly m a₀ a₁ a₂).natDegree ≤ 5 := by
    dsimp [hermiteQuinticPoly]
    have hs : (C m * (X - C m)).natDegree ≤ 1 := by compute_degree!
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (natDegree_mul_le).trans (by
        simpa using (natDegree_comp_le).trans (Nat.mul_le_mul quinticBase0_natDegree hs))
    · exact (natDegree_mul_le).trans (by
        simpa using (natDegree_comp_le).trans (Nat.mul_le_mul quinticBase1_natDegree hs))
    · exact (natDegree_mul_le).trans (by
        simpa using (natDegree_comp_le).trans (Nat.mul_le_mul quinticBase2_natDegree hs))
  have hs0 : m * (m - m) = 0 := by ring
  have hs1 : m * (m + 1 / m - m) = 1 := by field_simp [hm_ne]; ring
  have hm0 : (hermiteQuinticPoly m a₀ a₁ a₂).eval m = a₀ := by
    rw [hermiteQuinticPoly_eval, hs0, quinticBase0_eval_eq, quinticBase1_eval_eq,
      quinticBase2_eval_eq]
    norm_num
  have hm1 : (derivative (hermiteQuinticPoly m a₀ a₁ a₂)).eval m = a₁ := by
    rw [hermiteQuinticPoly_deriv1 hm_ne]
    simp only [eval_add, eval_mul, eval_comp, eval_C, eval_sub, eval_X, hs0]
    rw [quinticBase0_deriv1, quinticBase1_deriv1, quinticBase2_deriv1]
    simp
  have hm2 : (derivative (derivative (hermiteQuinticPoly m a₀ a₁ a₂))).eval m = a₂ := by
    rw [hermiteQuinticPoly_deriv2 hm_ne]
    simp only [eval_add, eval_mul, eval_comp, eval_C, eval_sub, eval_X, hs0]
    rw [quinticBase0_deriv2, quinticBase1_deriv2, quinticBase2_deriv2]
    simp
  have hr0 : (hermiteQuinticPoly m a₀ a₁ a₂).eval (m + 1 / m) = 0 := by
    rw [hermiteQuinticPoly_eval, hs1, quinticBase0_eval_eq, quinticBase1_eval_eq,
      quinticBase2_eval_eq]
    norm_num
  have hr1 : (derivative (hermiteQuinticPoly m a₀ a₁ a₂)).eval (m + 1 / m) = 0 := by
    rw [hermiteQuinticPoly_deriv1 hm_ne]
    simp only [eval_add, eval_mul, eval_comp, eval_C, eval_sub, eval_X, hs1]
    rw [quinticBase0_deriv1, quinticBase1_deriv1, quinticBase2_deriv1]
    simp; ring
  have hr2 : (derivative (derivative (hermiteQuinticPoly m a₀ a₁ a₂))).eval (m + 1 / m) = 0 := by
    rw [hermiteQuinticPoly_deriv2 hm_ne]
    simp only [eval_add, eval_mul, eval_comp, eval_C, eval_sub, eval_X, hs1]
    rw [quinticBase0_deriv2, quinticBase1_deriv2, quinticBase2_deriv2]
    simp; ring
  have hsup : ∀ x ∈ Set.Icc m (m + 1 / m),
      |(hermiteQuinticPoly m a₀ a₁ a₂).eval x| ≤ 10 * |a₀| + 4 * |a₁| + (1 / 2) * |a₂| := by
    intro x hx
    let t : ℝ := m * (x - m)
    have ht0 : 0 ≤ t := mul_nonneg hm_pos.le (sub_nonneg.mpr hx.1)
    have ht1 : t ≤ 1 := by
      have hx_le : x - m ≤ 1 / m := by linarith [hx.2]
      calc t = m * (x - m) := rfl
        _ ≤ m * (1 / m) := mul_le_mul_of_nonneg_left hx_le hm_pos.le
        _ = 1 := mul_one_div_cancel hm_ne
    have h1mt0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have h1mt1 : 1 - t ≤ 1 := by linarith
    have hp0 : |quinticBase0.eval t| ≤ 10 := by
      rw [quinticBase0_eval_eq, abs_mul, abs_pow, abs_of_nonneg h1mt0]
      have ha : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ h1mt0 h1mt1
      have hb : |1 + 3 * t + 6 * t ^ 2| ≤ 10 := by
        have htsq : t ^ 2 ≤ 1 := by nlinarith
        rw [abs_of_nonneg (by positivity)]
        linarith
      nlinarith [pow_nonneg h1mt0 3]
    have hp1 : |quinticBase1.eval t| ≤ 4 := by
      rw [quinticBase1_eval_eq, abs_mul, abs_pow, abs_of_nonneg h1mt0]
      have ha : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ h1mt0 h1mt1
      have hb : |t + 3 * t ^ 2| ≤ 4 := by
        have htsq : t ^ 2 ≤ 1 := by nlinarith
        rw [abs_of_nonneg (by positivity)]
        linarith
      nlinarith [pow_nonneg h1mt0 3]
    have hp2 : |quinticBase2.eval t| ≤ 1 / 2 := by
      rw [quinticBase2_eval_eq, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg ht0,
        abs_of_nonneg h1mt0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have htsq : t ^ 2 ≤ 1 := by nlinarith
      have ha : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ h1mt0 h1mt1
      nlinarith [pow_nonneg ht0 2, pow_nonneg h1mt0 3]
    rw [hermiteQuinticPoly_eval]
    change |a₀ * quinticBase0.eval t + (a₁ / m) * quinticBase1.eval t +
      (a₂ / m ^ 2) * quinticBase2.eval t| ≤ 10 * |a₀| + 4 * |a₁| + 1 / 2 * |a₂|
    have h_a1 : |a₁ / m| ≤ |a₁| := by
      rw [abs_div, abs_of_pos hm_pos]
      exact div_le_self (abs_nonneg a₁) hm
    have h_a2 : |a₂ / m ^ 2| ≤ |a₂| := by
      rw [abs_div, abs_pow, abs_of_pos hm_pos]
      exact div_le_self (abs_nonneg a₂) (by nlinarith)
    have htri : |a₀ * quinticBase0.eval t + (a₁ / m) * quinticBase1.eval t +
          (a₂ / m ^ 2) * quinticBase2.eval t| ≤
        |a₀ * quinticBase0.eval t| + |(a₁ / m) * quinticBase1.eval t| +
          |(a₂ / m ^ 2) * quinticBase2.eval t| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc
      |a₀ * quinticBase0.eval t + (a₁ / m) * quinticBase1.eval t +
          (a₂ / m ^ 2) * quinticBase2.eval t|
          ≤ |a₀ * quinticBase0.eval t| + |(a₁ / m) * quinticBase1.eval t| +
            |(a₂ / m ^ 2) * quinticBase2.eval t| := htri
      _ = |a₀| * |quinticBase0.eval t| + |a₁ / m| * |quinticBase1.eval t| +
            |a₂ / m ^ 2| * |quinticBase2.eval t| := by
        simp only [abs_mul]
      _ ≤ |a₀| * 10 + |a₁| * 4 + |a₂| * (1 / 2) := by
        gcongr
      _ = 10 * |a₀| + 4 * |a₁| + (1 / 2) * |a₂| := by ring
  have hL1 : ∫ x in m..(m + 1 / m),
      |(derivative (derivative (derivative (hermiteQuinticPoly m a₀ a₁ a₂)))).eval x| ≤
      780 * m ^ 2 * |a₀| + 408 * m * |a₁| + 75 * |a₂| := by
    let M : ℝ := 780 * m ^ 3 * |a₀| + 408 * m ^ 2 * |a₁| + 75 * m * |a₂|
    have hpt : ∀ x ∈ Set.Icc m (m + 1 / m),
        |(derivative (derivative (derivative (hermiteQuinticPoly m a₀ a₁ a₂)))).eval x| ≤ M := by
      intro x hx
      let t : ℝ := m * (x - m)
      have ht0 : 0 ≤ t := mul_nonneg hm_pos.le (sub_nonneg.mpr hx.1)
      have ht1 : t ≤ 1 := by
        have hx_le : x - m ≤ 1 / m := by linarith [hx.2]
        calc t = m * (x - m) := rfl
          _ ≤ m * (1 / m) := mul_le_mul_of_nonneg_left hx_le hm_pos.le
          _ = 1 := mul_one_div_cancel hm_ne
      have htsq : t ^ 2 ≤ 1 := by nlinarith
      have hq0 : |(derivative (derivative (derivative quinticBase0))).eval t| ≤ 780 := by
        rw [quinticBase0_deriv3]
        simp only [eval_sub, eval_add, eval_neg, eval_mul, eval_pow, eval_ofNat, eval_X]
        calc
          |-60 + 360 * t - 360 * t ^ 2| ≤ |-60 + 360 * t| + |360 * t ^ 2| := abs_sub _ _
          _ ≤ (|-60| + |360 * t|) + |360 * t ^ 2| := add_le_add (abs_add_le _ _) le_rfl
          _ = 60 + 360 * t + 360 * t ^ 2 := by
            rw [abs_neg, abs_of_nonneg (by norm_num), abs_mul, abs_of_nonneg (by norm_num),
              abs_of_nonneg ht0, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg t)]
          _ ≤ 780 := by linarith
      have hq1 : |(derivative (derivative (derivative quinticBase1))).eval t| ≤ 408 := by
        rw [quinticBase1_deriv3]
        simp only [eval_sub, eval_add, eval_neg, eval_mul, eval_pow, eval_ofNat, eval_X]
        calc
          |-36 + 192 * t - 180 * t ^ 2| ≤ |-36 + 192 * t| + |180 * t ^ 2| := abs_sub _ _
          _ ≤ (|-36| + |192 * t|) + |180 * t ^ 2| := add_le_add (abs_add_le _ _) le_rfl
          _ = 36 + 192 * t + 180 * t ^ 2 := by
            rw [abs_neg, abs_of_nonneg (by norm_num), abs_mul, abs_of_nonneg (by norm_num),
              abs_of_nonneg ht0, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg t)]
          _ ≤ 408 := by linarith
      have hq2 : |(derivative (derivative (derivative quinticBase2))).eval t| ≤ 75 := by
        rw [quinticBase2_deriv3]
        simp only [eval_sub, eval_add, eval_neg, eval_mul, eval_pow, eval_C, eval_ofNat, eval_X]
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h150 : |-18 + 72 * t - 60 * t ^ 2| ≤ 150 := by
          calc
            |-18 + 72 * t - 60 * t ^ 2| ≤ |-18 + 72 * t| + |60 * t ^ 2| := abs_sub _ _
            _ ≤ (|-18| + |72 * t|) + |60 * t ^ 2| := add_le_add (abs_add_le _ _) le_rfl
            _ = 18 + 72 * t + 60 * t ^ 2 := by
              rw [abs_neg, abs_of_nonneg (by norm_num), abs_mul, abs_of_nonneg (by norm_num),
                abs_of_nonneg ht0, abs_mul, abs_of_nonneg (by norm_num),
                abs_of_nonneg (sq_nonneg t)]
            _ ≤ 150 := by linarith
        linarith
      rw [hermiteQuinticPoly_deriv3 hm_ne]
      simp only [eval_add, eval_mul, eval_comp, eval_C, eval_sub, eval_X]
      change |m ^ 3 * a₀ * (derivative (derivative (derivative quinticBase0))).eval t +
          m ^ 2 * a₁ * (derivative (derivative (derivative quinticBase1))).eval t +
          m * a₂ * (derivative (derivative (derivative quinticBase2))).eval t| ≤ M
      have htri : |m ^ 3 * a₀ * (derivative (derivative (derivative quinticBase0))).eval t +
            m ^ 2 * a₁ * (derivative (derivative (derivative quinticBase1))).eval t +
            m * a₂ * (derivative (derivative (derivative quinticBase2))).eval t| ≤
          |m ^ 3 * a₀ * (derivative (derivative (derivative quinticBase0))).eval t| +
            |m ^ 2 * a₁ * (derivative (derivative (derivative quinticBase1))).eval t| +
            |m * a₂ * (derivative (derivative (derivative quinticBase2))).eval t| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      calc
        |m ^ 3 * a₀ * (derivative (derivative (derivative quinticBase0))).eval t +
            m ^ 2 * a₁ * (derivative (derivative (derivative quinticBase1))).eval t +
            m * a₂ * (derivative (derivative (derivative quinticBase2))).eval t|
            ≤ |m ^ 3 * a₀ * (derivative (derivative (derivative quinticBase0))).eval t| +
              |m ^ 2 * a₁ * (derivative (derivative (derivative quinticBase1))).eval t| +
              |m * a₂ * (derivative (derivative (derivative quinticBase2))).eval t| := htri
        _ = m ^ 3 * |a₀| * |(derivative (derivative (derivative quinticBase0))).eval t| +
            m ^ 2 * |a₁| * |(derivative (derivative (derivative quinticBase1))).eval t| +
            m * |a₂| * |(derivative (derivative (derivative quinticBase2))).eval t| := by
          simp only [abs_mul, abs_pow, abs_of_pos hm_pos]
        _ ≤ m ^ 3 * |a₀| * 780 + m ^ 2 * |a₁| * 408 + m * |a₂| * 75 := by gcongr
        _ = M := by dsimp [M]; ring
    have hm_le : m ≤ m + 1 / m := by linarith [show (0 : ℝ) ≤ 1 / m by positivity]
    have hint_lhs : IntervalIntegrable (fun x : ℝ ↦
        |(derivative (derivative (derivative (hermiteQuinticPoly m a₀ a₁ a₂)))).eval x|)
        volume m (m + 1 / m) :=
      let p3 := derivative (derivative (derivative (hermiteQuinticPoly m a₀ a₁ a₂)))
      (p3.continuous.abs).intervalIntegrable
        m (m + 1 / m)
    have hint_rhs : IntervalIntegrable (fun _ : ℝ ↦ M) volume m (m + 1 / m) :=
      intervalIntegrable_const
    have hle_int := intervalIntegral.integral_mono_on hm_le hint_lhs hint_rhs hpt
    calc
      ∫ x in m..(m + 1 / m),
          |(derivative (derivative (derivative (hermiteQuinticPoly m a₀ a₁ a₂)))).eval x|
          ≤ ∫ _ in m..(m + 1 / m), M := hle_int
      _ = ((m + 1 / m) - m) • M := intervalIntegral.integral_const M
      _ = 780 * m ^ 2 * |a₀| + 408 * m * |a₁| + 75 * |a₂| := by
        rw [smul_eq_mul, add_sub_cancel_left]
        dsimp [M]; field_simp [hm_ne]
  exact ⟨hdeg, hm0, hm1, hm2, hr0, hr1, hr2, hsup, hL1⟩

end Papers.arxiv_2301_07106
