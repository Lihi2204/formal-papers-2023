/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Localization and the landscape function for regular Sturm-Liouville operators",
   arXiv:2306.16137, https://arxiv.org/abs/2306.16137. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16137.AsymptoticSmoothExpansion

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Eigenvalue Boundary Condition, Oscillatory Primitive Integrals, and `L²` Norm Shift

Formalizes the boundary asymptotics at `y = B` from `v_λ(B) = 0`, the oscillatory primitive
integrals of `I₁(y) = ∫_0^y Q(s) ds`, and the `O(λ^{-3/2})` asymptotic expansion of
`λ² ‖v_λ‖₂⁴ / v'_λ(0)⁴` when `Q ∈ C⁴([0, B])` (`arXiv:2306.16137`, Section 4, lines 351–389).

## Main declarations

* `exists_sin_liouvilleLength_asymptotic`: boundary asymptotics at `y = B` from `v_λ(B) = 0`.
* `exists_integral_sin_cos_mul_primitive_asymptotic`,
  `exists_integral_sin_cubed_cos_mul_primitive_asymptotic`: oscillatory primitive integral bounds.
* `smoothAsymptoticShift`: the `O(λ⁻¹)` shift constant `s`.
* `exists_liouvilleMode_sq_integral_smooth_asymptotic`: `O(λ^{-3/2})` asymptotic expansion of
  `λ² ‖v_λ‖₂⁴ / v'_λ(0)⁴`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2306.16137`), lines 351–389 and 400.

## Formalization Notes

In `main.tex` lines 345, 388, and 400, the nested integral `I₂(y)` inside `s` is printed with a
`+` sign instead of `-I₂(y)`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2306_16137

/-! ### 1. Elementary Power, Trigonometric, Integral, and Regularity Helpers -/

section Helpers

private lemma abs_intervalIntegral_le_mul_of_le_const {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hbd : ∀ x ∈ Icc a b, |f x| ≤ C) :
    |∫ x in a..b, f x| ≤ C * (b - a) := by
  have h1 : |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have h2 : ∫ x in a..b, |f x| ≤ ∫ _ in a..b, C :=
    intervalIntegral.integral_mono_on hab hf.abs intervalIntegrable_const fun x hx ↦ hbd x hx
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1.trans h2

private lemma rpow_neg_half_eq_inv_sqrt {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-(1 : ℝ) / 2) = (Real.sqrt lam)⁻¹ := by
  rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) from by ring, Real.rpow_neg hlam.le,
    ← Real.sqrt_eq_rpow]

private lemma rpow_neg_three_halves_eq {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-(3 : ℝ) / 2) = lam⁻¹ * lam ^ (-(1 : ℝ) / 2) := by
  rw [show -(3 : ℝ) / 2 = (-1 : ℝ) + -(1 : ℝ) / 2 from by ring, Real.rpow_add hlam,
    Real.rpow_neg_one]

private lemma rpow_neg_two_eq {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-2 : ℝ) = lam⁻¹ * lam⁻¹ := by
  rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) from by ring, Real.rpow_add hlam, Real.rpow_neg_one]

private lemma rpow_neg_five_halves_eq {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-(5 : ℝ) / 2) = lam ^ (-2 : ℝ) * lam ^ (-(1 : ℝ) / 2) := by
  rw [show -(5 : ℝ) / 2 = (-2 : ℝ) + -(1 : ℝ) / 2 from by ring, Real.rpow_add hlam]

private lemma rpow_neg_three_eq {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-3 : ℝ) = lam ^ (-2 : ℝ) * lam⁻¹ := by
  rw [show (-3 : ℝ) = (-2 : ℝ) + (-1 : ℝ) from by ring, Real.rpow_add hlam, Real.rpow_neg_one]

private lemma rpow_neg_seven_halves_eq {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-(7 : ℝ) / 2) = lam ^ (-2 : ℝ) * lam ^ (-(3 : ℝ) / 2) := by
  rw [show -(7 : ℝ) / 2 = (-2 : ℝ) + -(3 : ℝ) / 2 from by ring, Real.rpow_add hlam]

private lemma rpow_neg_half_sq {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2) = lam⁻¹ := by
  rw [rpow_neg_half_eq_inv_sqrt hlam, ← mul_inv, Real.mul_self_sqrt hlam.le]

private lemma rpow_neg_half_le_one {lam : ℝ} (hlam : 1 ≤ lam) :
    lam ^ (-(1 : ℝ) / 2) ≤ 1 := by
  have hpos : 0 < lam := zero_lt_one.trans_le hlam
  rw [rpow_neg_half_eq_inv_sqrt hpos]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hlam)

private lemma inv_le_rpow_neg_half {lam : ℝ} (hlam : 1 ≤ lam) :
    lam⁻¹ ≤ lam ^ (-(1 : ℝ) / 2) := by
  have hpos : 0 < lam := zero_lt_one.trans_le hlam
  rw [← rpow_neg_half_sq hpos]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) (rpow_neg_half_le_one hlam)

private lemma rpow_neg_two_le_rpow_neg_three_halves {lam : ℝ} (hlam : 1 ≤ lam) :
    lam ^ (-2 : ℝ) ≤ lam ^ (-(3 : ℝ) / 2) := by
  have hpos : 0 < lam := zero_lt_one.trans_le hlam
  rw [rpow_neg_two_eq hpos, rpow_neg_three_halves_eq hpos]
  exact mul_le_mul_of_nonneg_left (inv_le_rpow_neg_half hlam) (inv_nonneg.mpr hpos.le)

private lemma rpow_neg_five_halves_le_rpow_neg_two {lam : ℝ} (hlam : 1 ≤ lam) :
    lam ^ (-(5 : ℝ) / 2) ≤ lam ^ (-2 : ℝ) := by
  have hpos : 0 < lam := zero_lt_one.trans_le hlam
  rw [rpow_neg_five_halves_eq hpos]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) (rpow_neg_half_le_one hlam)

private lemma rpow_neg_three_le_rpow_neg_two {lam : ℝ} (hlam : 1 ≤ lam) :
    lam ^ (-3 : ℝ) ≤ lam ^ (-2 : ℝ) := by
  have hpos : 0 < lam := zero_lt_one.trans_le hlam
  rw [rpow_neg_three_eq hpos]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) (inv_le_one_of_one_le₀ hlam)

private lemma rpow_neg_seven_halves_le_rpow_neg_two {lam : ℝ} (hlam : 1 ≤ lam) :
    lam ^ (-(7 : ℝ) / 2) ≤ lam ^ (-2 : ℝ) := by
  have hpos : 0 < lam := zero_lt_one.trans_le hlam
  rw [rpow_neg_seven_halves_eq hpos, rpow_neg_three_halves_eq hpos]
  have h1 : lam⁻¹ * lam ^ (-(1 : ℝ) / 2) ≤ 1 := by
    calc lam⁻¹ * lam ^ (-(1 : ℝ) / 2) ≤ 1 * 1 :=
          mul_le_mul (inv_le_one_of_one_le₀ hlam) (rpow_neg_half_le_one hlam)
            (Real.rpow_nonneg hpos.le _) zero_le_one
      _ = 1 := one_mul 1
  exact mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) h1

private lemma sin_mul_sin_eq_half_cos_sub (a b : ℝ) :
    Real.sin a * Real.sin b = (1 / 2) * Real.cos (a - b) - (1 / 2) * Real.cos (a + b) := by
  have h1 := Real.cos_sub a b
  have h2 := Real.cos_add a b
  linarith

private lemma sin_mul_cos_eq_half_sin_add (a b : ℝ) :
    Real.sin a * Real.cos b = (1 / 2) * Real.sin (a + b) + (1 / 2) * Real.sin (a - b) := by
  have h1 := Real.sin_add a b
  have h2 := Real.sin_sub a b
  linarith

private lemma sin_sq_eq (θ : ℝ) :
    Real.sin θ ^ 2 = 1 / 2 - (1 / 2) * Real.cos (2 * θ) := by
  have h := Real.cos_two_mul θ
  have hsc := Real.sin_sq_add_cos_sq θ
  linarith

private lemma cos_sq_eq (θ : ℝ) :
    Real.cos θ ^ 2 = 1 / 2 + (1 / 2) * Real.cos (2 * θ) := by
  have h := Real.cos_two_mul θ
  linarith

private lemma sin_pow_four_eq (θ : ℝ) :
    Real.sin θ ^ 4 = 3 / 8 - (1 / 2) * Real.cos (2 * θ) + (1 / 8) * Real.cos (4 * θ) := by
  have h1 : Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 := by ring
  have h2 := sin_sq_eq θ
  have h3 := Real.cos_two_mul (2 * θ)
  rw [h1, h2]
  have h4 : 2 * (2 * θ) = 4 * θ := by ring
  rw [h4] at h3
  nlinarith

private lemma sin_cubed_mul_cos_eq (θ : ℝ) :
    Real.sin θ ^ 3 * Real.cos θ = (1 / 4) * Real.sin (2 * θ) - (1 / 8) * Real.sin (4 * θ) := by
  have hsin2 := Real.sin_two_mul θ
  have hsin4 := Real.sin_two_mul (2 * θ)
  have hcos2 := Real.cos_two_mul θ
  have hsc := Real.sin_sq_add_cos_sq θ
  have h4 : 2 * (2 * θ) = 4 * θ := by ring
  rw [h4] at hsin4
  calc Real.sin θ ^ 3 * Real.cos θ
      = Real.sin θ ^ 2 * (Real.sin θ * Real.cos θ) := by ring
    _ = ((1 - Real.cos (2 * θ)) / 2) * (Real.sin (2 * θ) / 2) := by
        rw [show Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 by linarith,
          show Real.sin θ * Real.cos θ = Real.sin (2 * θ) / 2 by linarith]
    _ = (1 / 4) * Real.sin (2 * θ) - (1 / 8) * (2 * Real.sin (2 * θ) * Real.cos (2 * θ)) := by
        ring
    _ = (1 / 4) * Real.sin (2 * θ) - (1 / 8) * Real.sin (4 * θ) := by rw [← hsin4]

private lemma sin_sq_mul_cos_sq_eq (θ : ℝ) :
    Real.sin θ ^ 2 * Real.cos θ ^ 2 = 1 / 8 - (1 / 8) * Real.cos (4 * θ) := by
  have hsin2 := Real.sin_two_mul θ
  have hcos4 := Real.cos_two_mul (2 * θ)
  have hsc := Real.sin_sq_add_cos_sq (2 * θ)
  have h4 : 2 * (2 * θ) = 4 * θ := by ring
  rw [h4] at hcos4
  calc Real.sin θ ^ 2 * Real.cos θ ^ 2
      = (Real.sin θ * Real.cos θ) ^ 2 := by ring
    _ = (Real.sin (2 * θ) / 2) ^ 2 := by
        rw [show Real.sin θ * Real.cos θ = Real.sin (2 * θ) / 2 by linarith]
    _ = (1 - Real.cos (4 * θ)) / 8 := by linarith
    _ = 1 / 8 - (1 / 8) * Real.cos (4 * θ) := by ring

private lemma integral_cos_mul (k B : ℝ) (hk : k ≠ 0) :
    ∫ y in (0 : ℝ)..B, Real.cos (k * y) = Real.sin (k * B) / k := by
  let F : ℝ → ℝ := fun y ↦ Real.sin (k * y) / k
  have hF : ∀ y ∈ uIcc (0 : ℝ) B, HasDerivAt F (Real.cos (k * y)) y := fun y _ ↦ by
    have hd : HasDerivAt F (Real.cos (k * y) * k / k) y :=
      ((Real.hasDerivAt_sin (k * y)).comp y
        (by simpa using (hasDerivAt_id y).const_mul k)).div_const k
    exact hd.congr_deriv (mul_div_cancel_right₀ _ hk)
  have hint : IntervalIntegrable (fun y ↦ Real.cos (k * y)) volume 0 B :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 B
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F]

private lemma integral_sin_sq {μ B : ℝ} (hμ : μ ≠ 0) :
    ∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 2 = B / 2 - Real.sin (2 * μ * B) / (4 * μ) := by
  have h2μ : 2 * μ ≠ 0 := mul_ne_zero two_ne_zero hμ
  have hcongr : ∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 2 =
      ∫ y in (0 : ℝ)..B, ((1 / 2 : ℝ) - (1 / 2) * Real.cos ((2 * μ) * y)) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [sin_sq_eq (μ * y), mul_assoc]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 B := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun y ↦ (1 / 2) * Real.cos ((2 * μ) * y)) volume 0 B :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable 0 B).const_mul _
  rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_cos_mul (2 * μ) B h2μ]
  simp only [sub_zero, smul_eq_mul]
  ring

private lemma integral_sin_pow_four {μ B : ℝ} (hμ : μ ≠ 0) :
    ∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 4 =
      3 * B / 8 - Real.sin (2 * μ * B) / (4 * μ) + Real.sin (4 * μ * B) / (32 * μ) := by
  have h2μ : 2 * μ ≠ 0 := mul_ne_zero two_ne_zero hμ
  have h4μ : 4 * μ ≠ 0 := mul_ne_zero (by norm_num) hμ
  have hcongr : ∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 4 =
      ∫ y in (0 : ℝ)..B,
        ((3 / 8 : ℝ) - (1 / 2) * Real.cos ((2 * μ) * y) + (1 / 8) * Real.cos ((4 * μ) * y)) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [sin_pow_four_eq (μ * y), show 2 * (μ * y) = (2 * μ) * y by ring,
      show 4 * (μ * y) = (4 * μ) * y by ring]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (3 / 8 : ℝ)) volume 0 B := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun y ↦ (1 / 2) * Real.cos ((2 * μ) * y)) volume 0 B :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable 0 B).const_mul _
  have hi3 : IntervalIntegrable (fun y ↦ (1 / 8) * Real.cos ((4 * μ) * y)) volume 0 B :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).intervalIntegrable 0 B).const_mul _
  rw [hcongr, intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_mul (2 * μ) B h2μ,
    integral_cos_mul (4 * μ) B h4μ]
  simp only [sub_zero, smul_eq_mul]
  ring

private lemma abs_integral_mul_cos_sub_two_mul_le {B μ y : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 B)) (hg : BoundedVariationOn g (Icc 0 B)) (hy : y ∈ Icc 0 B) :
    |∫ z in (0 : ℝ)..y, g z * Real.cos (μ * (y - 2 * z))| ≤
      2 * (|g 0| + (eVariationOn g (Icc 0 B)).toReal) * μ⁻¹ := by
  have h2μ : 2 * μ ≠ 0 := (mul_pos two_pos hμ).ne'
  have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
  have hi_cos : IntervalIntegrable (fun z ↦ g z * Real.cos ((2 * μ) * z)) volume 0 y :=
    ((hg_cont.mono hsub).mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hy.1
  have hi_sin : IntervalIntegrable (fun z ↦ g z * Real.sin ((2 * μ) * z)) volume 0 y :=
    ((hg_cont.mono hsub).mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hy.1
  have hcongr : ∫ z in (0 : ℝ)..y, g z * Real.cos (μ * (y - 2 * z)) =
      ∫ z in (0 : ℝ)..y,
        (Real.cos (μ * y) * (g z * Real.cos ((2 * μ) * z)) +
          Real.sin (μ * y) * (g z * Real.sin ((2 * μ) * z))) := by
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    have htrig : Real.cos (μ * (y - 2 * z)) =
        Real.cos (μ * y) * Real.cos ((2 * μ) * z) + Real.sin (μ * y) * Real.sin ((2 * μ) * z) := by
      rw [show μ * (y - 2 * z) = μ * y - (2 * μ) * z by ring, Real.cos_sub]
    rw [htrig]
    ring
  rw [hcongr, intervalIntegral.integral_add (hi_cos.const_mul _) (hi_sin.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let K : ℝ := |g 0| + (eVariationOn g (Icc 0 B)).toReal
  have hK_nn : 0 ≤ K := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hfrac : 2 / |2 * μ| = μ⁻¹ := by
    rw [abs_of_pos (mul_pos two_pos hμ)]
    field_simp [hμ.ne']
  have hb1 : |∫ z in (0 : ℝ)..y, g z * Real.cos ((2 * μ) * z)| ≤ K * μ⁻¹ := by
    simpa only [K, hfrac] using
      intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn_of_mem_Icc h2μ hg hy
  have hb2 : |∫ z in (0 : ℝ)..y, g z * Real.sin ((2 * μ) * z)| ≤ K * μ⁻¹ := by
    simpa only [K, hfrac] using
      intervalIntegral.abs_integral_mul_sin_le_of_boundedVariationOn_of_mem_Icc h2μ hg hy
  calc |Real.cos (μ * y) * (∫ z in (0 : ℝ)..y, g z * Real.cos ((2 * μ) * z)) +
          Real.sin (μ * y) * (∫ z in (0 : ℝ)..y, g z * Real.sin ((2 * μ) * z))|
      ≤ |Real.cos (μ * y) * (∫ z in (0 : ℝ)..y, g z * Real.cos ((2 * μ) * z))| +
          |Real.sin (μ * y) * (∫ z in (0 : ℝ)..y, g z * Real.sin ((2 * μ) * z))| := abs_add_le _ _
    _ = |Real.cos (μ * y)| * |∫ z in (0 : ℝ)..y, g z * Real.cos ((2 * μ) * z)| +
          |Real.sin (μ * y)| * |∫ z in (0 : ℝ)..y, g z * Real.sin ((2 * μ) * z)| := by
          rw [abs_mul, abs_mul]
    _ ≤ 1 * (K * μ⁻¹) + 1 * (K * μ⁻¹) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
    _ = 2 * K * μ⁻¹ := by ring

private lemma abs_integral_mul_sin_sub_two_mul_le {B μ y : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 B)) (hg : BoundedVariationOn g (Icc 0 B)) (hy : y ∈ Icc 0 B) :
    |∫ z in (0 : ℝ)..y, g z * Real.sin (μ * (y - 2 * z))| ≤
      2 * (|g 0| + (eVariationOn g (Icc 0 B)).toReal) * μ⁻¹ := by
  have h2μ : 2 * μ ≠ 0 := (mul_pos two_pos hμ).ne'
  have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
  have hi_cos : IntervalIntegrable (fun z ↦ g z * Real.cos ((2 * μ) * z)) volume 0 y :=
    ((hg_cont.mono hsub).mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hy.1
  have hi_sin : IntervalIntegrable (fun z ↦ g z * Real.sin ((2 * μ) * z)) volume 0 y :=
    ((hg_cont.mono hsub).mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hy.1
  have hcongr : ∫ z in (0 : ℝ)..y, g z * Real.sin (μ * (y - 2 * z)) =
      ∫ z in (0 : ℝ)..y,
        (Real.sin (μ * y) * (g z * Real.cos ((2 * μ) * z)) -
          Real.cos (μ * y) * (g z * Real.sin ((2 * μ) * z))) := by
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    have htrig : Real.sin (μ * (y - 2 * z)) =
        Real.sin (μ * y) * Real.cos ((2 * μ) * z) - Real.cos (μ * y) * Real.sin ((2 * μ) * z) := by
      rw [show μ * (y - 2 * z) = μ * y - (2 * μ) * z by ring, Real.sin_sub]
    rw [htrig]
    ring
  rw [hcongr, intervalIntegral.integral_sub (hi_cos.const_mul _) (hi_sin.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let K : ℝ := |g 0| + (eVariationOn g (Icc 0 B)).toReal
  have hK_nn : 0 ≤ K := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hfrac : 2 / |2 * μ| = μ⁻¹ := by
    rw [abs_of_pos (mul_pos two_pos hμ)]
    field_simp [hμ.ne']
  have hb1 : |∫ z in (0 : ℝ)..y, g z * Real.cos ((2 * μ) * z)| ≤ K * μ⁻¹ := by
    simpa only [K, hfrac] using
      intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn_of_mem_Icc h2μ hg hy
  have hb2 : |∫ z in (0 : ℝ)..y, g z * Real.sin ((2 * μ) * z)| ≤ K * μ⁻¹ := by
    simpa only [K, hfrac] using
      intervalIntegral.abs_integral_mul_sin_le_of_boundedVariationOn_of_mem_Icc h2μ hg hy
  calc |Real.sin (μ * y) * (∫ z in (0 : ℝ)..y, g z * Real.cos ((2 * μ) * z)) -
          Real.cos (μ * y) * (∫ z in (0 : ℝ)..y, g z * Real.sin ((2 * μ) * z))|
      ≤ |Real.sin (μ * y) * (∫ z in (0 : ℝ)..y, g z * Real.cos ((2 * μ) * z))| +
          |Real.cos (μ * y) * (∫ z in (0 : ℝ)..y, g z * Real.sin ((2 * μ) * z))| := abs_sub _ _
    _ = |Real.sin (μ * y)| * |∫ z in (0 : ℝ)..y, g z * Real.cos ((2 * μ) * z)| +
          |Real.cos (μ * y)| * |∫ z in (0 : ℝ)..y, g z * Real.sin ((2 * μ) * z)| := by
          rw [abs_mul, abs_mul]
    _ ≤ 1 * (K * μ⁻¹) + 1 * (K * μ⁻¹) := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
    _ = 2 * K * μ⁻¹ := by ring

private lemma contDiffOn_one_derivWithin_of_contDiffOn_four {B : ℝ} (hB : 0 < B) {Q : ℝ → ℝ}
    (hQ4 : ContDiffOn ℝ 4 Q (Icc 0 B)) :
    ContDiffOn ℝ 1 (derivWithin Q (Icc 0 B)) (Icc 0 B) := by
  have hu := uniqueDiffOn_Icc hB
  have h2 : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞ω) Q (Icc 0 B) := hQ4.of_le (by norm_num)
  have h := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hu).mp h2
  simpa only [iteratedDerivWithin_one] using h.2

private lemma hasDerivWithinAt_primitive {B : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 B)) {y : ℝ} (hy : y ∈ Icc 0 B) :
    HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (g y) (Icc 0 B) y := by
  have hfact : Fact (y ∈ Icc 0 B) := ⟨hy⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hg.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y) (hg y hy)

private lemma contDiffOn_one_primitive {B : ℝ} (hB : 0 < B) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 B)) :
    ContDiffOn ℝ 1 (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Icc 0 B) := by
  have hu := uniqueDiffOn_Icc hB
  rw [contDiffOn_one_iff_derivWithin hu]
  refine ⟨fun y hy ↦ (hasDerivWithinAt_primitive hg hy).differentiableWithinAt, ?_⟩
  exact hg.congr fun y hy ↦ (hasDerivWithinAt_primitive hg hy).derivWithin (hu y hy)

private lemma integral_primitive_mul_sin_eq {B k : ℝ} (hB : 0 < B) (hk : k ≠ 0) {Q : ℝ → ℝ}
    (hQ_cont : ContinuousOn Q (Icc 0 B)) :
    ∫ y in (0 : ℝ)..B, (∫ s in (0 : ℝ)..y, Q s) * Real.sin (k * y) =
      -(∫ s in (0 : ℝ)..B, Q s) * Real.cos (k * B) / k +
        (1 / k) * ∫ y in (0 : ℝ)..B, Q y * Real.cos (k * y) := by
  let I₁ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Q s
  have hI₁_cont : ContinuousOn I₁ (Icc 0 B) := (contDiffOn_one_primitive hB hQ_cont).continuousOn
  let F : ℝ → ℝ := fun y ↦ -I₁ y * Real.cos (k * y) / k
  have hF_cont : ContinuousOn F (Icc 0 B) :=
    ((hI₁_cont.neg.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).div_const k)
  have hF_deriv : ∀ y ∈ Ioo 0 B,
      HasDerivAt F (I₁ y * Real.sin (k * y) - (1 / k) * (Q y * Real.cos (k * y))) y := by
    intro y hy
    have hy_icc : y ∈ Icc 0 B := Ioo_subset_Icc_self hy
    have hnhds : Icc 0 B ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
    have hI₁_d : HasDerivAt I₁ (Q y) y :=
      (hasDerivWithinAt_primitive hQ_cont hy_icc).hasDerivAt hnhds
    have hcos_d : HasDerivAt (fun s ↦ Real.cos (k * s)) (-Real.sin (k * y) * k) y := by
      have hlin : HasDerivAt (fun s ↦ k * s) k y := by
        simpa using (hasDerivAt_id y).const_mul k
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (k * y)).comp y hlin
    have hF_d : HasDerivAt F
        (((-Q y) * Real.cos (k * y) + (-I₁ y) * (-Real.sin (k * y) * k)) / k) y :=
      (hI₁_d.neg.mul hcos_d).div_const k
    refine hF_d.congr_deriv ?_
    field_simp [hk]
    ring
  have hi1 : IntervalIntegrable (fun y ↦ I₁ y * Real.sin (k * y)) volume 0 B :=
    (hI₁_cont.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hB.le
  have hi2 : IntervalIntegrable (fun y ↦ (1 / k) * (Q y * Real.cos (k * y))) volume 0 B :=
    ((hQ_cont.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).continuousOn).const_mul _).intervalIntegrable_of_Icc
      hB.le
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB.le hF_cont hF_deriv (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  have hF0 : F 0 = 0 := by simp [F, I₁]
  dsimp only [F, I₁] at hftc hF0
  linarith

end Helpers

/-! ### 3. Boundary Condition at `B` and Oscillatory Primitive Integrals -/

section BoundaryAndOscillatoryIntegrals

/-- Boundary asymptotics at `y = B` deduced from the Dirichlet condition `v_λ(B) = 0`
(`arXiv:2306.16137`, Section 4, lines 351–365). -/
theorem exists_sin_liouvilleLength_asymptotic {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQ4 : ContDiffOn ℝ 4 (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ},
      Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      let B : ℝ := liouvilleLength op
      let Q : ℝ → ℝ := liouvillePotential op
      let I₁ : ℝ := ∫ s in (0 : ℝ)..B, Q s
      |Real.sin (Real.sqrt lam * B)| ≤ C * lam ^ (-(1 : ℝ) / 2) ∧
        |Real.sin (2 * Real.sqrt lam * B) - lam ^ (-(1 : ℝ) / 2) * I₁| ≤ C * lam⁻¹ ∧
        |Real.sin (4 * Real.sqrt lam * B) - 2 * lam ^ (-(1 : ℝ) / 2) * I₁| ≤ C * lam⁻¹ ∧
        |Real.cos (2 * Real.sqrt lam * B) - 1| ≤ C * lam⁻¹ ∧
        |Real.cos (4 * Real.sqrt lam * B) - 1| ≤ C * lam⁻¹ := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  set I₁B : ℝ := ∫ s in (0 : ℝ)..B, Q s
  have hB : 0 < B := liouvilleLength_pos op
  have hQ_cont : ContinuousOn Q (Icc 0 B) := hQ4.continuousOn
  have hMQ_nn : 0 ≤ supNormOn 0 B Q := supNormOn_nonneg hB.le hQ_cont
  let C₂ : ℝ := B * supNormOn 0 B Q * (2 * B * supNormOn 0 B Q) +
    (|Q 0| + (eVariationOn Q (Icc 0 B)).toReal)
  have hC₂_nn : 0 ≤ C₂ :=
    add_nonneg (by positivity) (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
  let C_s : ℝ := (1 / 2) * |I₁B| + C₂
  have hCs_nn : 0 ≤ C_s := add_nonneg (by positivity) hC₂_nn
  let C_2s : ℝ := 2 * C₂ + |I₁B| * C_s ^ 2
  let C_4s : ℝ := 2 * C_2s + 4 * |I₁B| * C_s ^ 2
  let C : ℝ := max (max C_s C_2s) (max C_4s (8 * C_s ^ 2)) + 1
  let Λ₀ : ℝ := max ((2 * B * supNormOn 0 B Q) ^ 2 + 1) 1
  refine ⟨C, by positivity, Λ₀, by positivity, ?_⟩
  intro lam φ hlam hφ
  have hlam1 : (2 * B * supNormOn 0 B Q) ^ 2 + 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam_ge1 : 1 ≤ lam := (le_max_right _ _).trans hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  have hμ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  set μ : ℝ := Real.sqrt lam
  have hB_mem : B ∈ Icc 0 B := right_mem_Icc.mpr hB.le
  have hvB : liouvilleMode op φ B = 0 :=
    liouvilleMode_length op ((isClassicalEigenpair_iff op lam φ).mp hφ).2.2.1
  have h2nd := exists_smooth_mode_secondOrder op hp2 hw2 hQ4 hlam1 hφ B hB_mem
  rw [hvB, zero_div, zero_sub, abs_neg] at h2nd
  have h_inv_sqrt := rpow_neg_half_eq_inv_sqrt hlam_pos
  have h_sin_core :
      |Real.sin (μ * B) - (1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B| ≤
        C₂ * lam⁻¹ := by
    have hlhs : μ * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * B) -
          (1 / (2 * lam)) * Real.cos (μ * B) * I₁B) =
        Real.sin (μ * B) - (1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B := by
      rw [h_inv_sqrt]
      have hμ_sq : μ * μ = lam := Real.mul_self_sqrt hlam_pos.le
      calc μ * (μ⁻¹ * Real.sin (μ * B) - (1 / (2 * lam)) * Real.cos (μ * B) * I₁B)
          = (μ * μ⁻¹) * Real.sin (μ * B) -
              (1 / 2) * ((μ * (μ * μ)⁻¹) * Real.cos (μ * B) * I₁B) := by rw [hμ_sq]; ring
        _ = Real.sin (μ * B) - (1 / 2) * μ⁻¹ * Real.cos (μ * B) * I₁B := by
            field_simp [hμ_pos.ne']
    have hrhs : μ * (C₂ * lam ^ (-(3 : ℝ) / 2)) = C₂ * lam⁻¹ := by
      rw [rpow_neg_three_halves_eq hlam_pos, h_inv_sqrt]
      dsimp only [μ]
      field_simp [hμ_pos.ne']
    calc |Real.sin (μ * B) - (1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B|
        = |μ * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * B) -
            (1 / (2 * lam)) * Real.cos (μ * B) * I₁B)| := by rw [hlhs]
      _ = μ * |lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * B) -
            (1 / (2 * lam)) * Real.cos (μ * B) * I₁B| := by
          rw [abs_mul, abs_of_pos hμ_pos]
      _ ≤ μ * (C₂ * lam ^ (-(3 : ℝ) / 2)) := mul_le_mul_of_nonneg_left h2nd hμ_pos.le
      _ = C₂ * lam⁻¹ := hrhs
  have hsin_bd : |Real.sin (μ * B)| ≤ C_s * lam ^ (-(1 : ℝ) / 2) := by
    have h1 : |Real.sin (μ * B)| ≤
        |(1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B| + C₂ * lam⁻¹ := by
      calc |Real.sin (μ * B)|
          = |(Real.sin (μ * B) - (1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B) +
              (1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B| := by ring_nf
        _ ≤ |Real.sin (μ * B) - (1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B| +
              |(1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B| := abs_add_le _ _
        _ ≤ C₂ * lam⁻¹ + |(1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B| := by gcongr
        _ = _ := add_comm _ _
    have h2 : |(1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B| ≤
        (1 / 2) * |I₁B| * lam ^ (-(1 : ℝ) / 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity),
        abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
      calc (1 / 2) * lam ^ (-(1 : ℝ) / 2) * |Real.cos (μ * B)| * |I₁B|
          ≤ (1 / 2) * lam ^ (-(1 : ℝ) / 2) * 1 * |I₁B| := by
            gcongr; exact Real.abs_cos_le_one _
        _ = (1 / 2) * |I₁B| * lam ^ (-(1 : ℝ) / 2) := by ring
    calc |Real.sin (μ * B)| ≤ (1 / 2) * |I₁B| * lam ^ (-(1 : ℝ) / 2) + C₂ * lam⁻¹ := by linarith
      _ ≤ (1 / 2) * |I₁B| * lam ^ (-(1 : ℝ) / 2) + C₂ * lam ^ (-(1 : ℝ) / 2) := by
          gcongr; exact inv_le_rpow_neg_half hlam_ge1
      _ = C_s * lam ^ (-(1 : ℝ) / 2) := by dsimp only [C_s]; ring
  have hcos_sq_bd : |Real.cos (μ * B) ^ 2 - 1| ≤ C_s ^ 2 * lam⁻¹ := by
    have hsc := Real.sin_sq_add_cos_sq (μ * B)
    have heq : Real.cos (μ * B) ^ 2 - 1 = -(Real.sin (μ * B) ^ 2) := by linarith
    rw [heq, abs_neg, abs_pow]
    calc |Real.sin (μ * B)| ^ 2 ≤ (C_s * lam ^ (-(1 : ℝ) / 2)) ^ 2 := by gcongr
      _ = C_s ^ 2 * (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) := by ring
      _ = C_s ^ 2 * lam⁻¹ := by rw [rpow_neg_half_sq hlam_pos]
  have hsin2_bd : |Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁B| ≤ C_2s * lam⁻¹ := by
    have hsplit2 : Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁B =
        2 * Real.cos (μ * B) *
          (Real.sin (μ * B) - (1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B) +
        lam ^ (-(1 : ℝ) / 2) * I₁B * (Real.cos (μ * B) ^ 2 - 1) := by
      rw [show 2 * μ * B = 2 * (μ * B) by ring, Real.sin_two_mul]
      ring
    rw [hsplit2]
    calc |2 * Real.cos (μ * B) *
            (Real.sin (μ * B) - (1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B) +
          lam ^ (-(1 : ℝ) / 2) * I₁B * (Real.cos (μ * B) ^ 2 - 1)|
        ≤ |2 * Real.cos (μ * B) *
              (Real.sin (μ * B) - (1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B)| +
            |lam ^ (-(1 : ℝ) / 2) * I₁B * (Real.cos (μ * B) ^ 2 - 1)| := abs_add_le _ _
      _ = 2 * |Real.cos (μ * B)| *
              |Real.sin (μ * B) - (1 / 2) * lam ^ (-(1 : ℝ) / 2) * Real.cos (μ * B) * I₁B| +
            lam ^ (-(1 : ℝ) / 2) * |I₁B| * |Real.cos (μ * B) ^ 2 - 1| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
      _ ≤ 2 * 1 * (C₂ * lam⁻¹) + 1 * |I₁B| * (C_s ^ 2 * lam⁻¹) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact rpow_neg_half_le_one hlam_ge1
      _ = C_2s * lam⁻¹ := by dsimp only [C_2s]; ring
  have hcos2_bd : |Real.cos (2 * μ * B) - 1| ≤ 2 * C_s ^ 2 * lam⁻¹ := by
    have h1 : Real.cos (2 * μ * B) - 1 = -2 * Real.sin (μ * B) ^ 2 := by
      have h := sin_sq_eq (μ * B)
      rw [show 2 * μ * B = 2 * (μ * B) by ring]
      linarith
    rw [h1, abs_mul, abs_neg, abs_of_pos two_pos, abs_pow]
    calc 2 * |Real.sin (μ * B)| ^ 2 ≤ 2 * (C_s * lam ^ (-(1 : ℝ) / 2)) ^ 2 := by gcongr
      _ = 2 * C_s ^ 2 * (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) := by ring
      _ = 2 * C_s ^ 2 * lam⁻¹ := by rw [rpow_neg_half_sq hlam_pos]
  have hsin4_bd : |Real.sin (4 * μ * B) - 2 * lam ^ (-(1 : ℝ) / 2) * I₁B| ≤ C_4s * lam⁻¹ := by
    have hsplit4 : Real.sin (4 * μ * B) - 2 * lam ^ (-(1 : ℝ) / 2) * I₁B =
        2 * Real.cos (2 * μ * B) * (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁B) +
        2 * lam ^ (-(1 : ℝ) / 2) * I₁B * (Real.cos (2 * μ * B) - 1) := by
      rw [show 4 * μ * B = 2 * (2 * μ * B) by ring, Real.sin_two_mul]
      ring
    rw [hsplit4]
    calc |2 * Real.cos (2 * μ * B) * (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁B) +
          2 * lam ^ (-(1 : ℝ) / 2) * I₁B * (Real.cos (2 * μ * B) - 1)|
        ≤ |2 * Real.cos (2 * μ * B) * (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁B)| +
            |2 * lam ^ (-(1 : ℝ) / 2) * I₁B * (Real.cos (2 * μ * B) - 1)| := abs_add_le _ _
      _ = 2 * |Real.cos (2 * μ * B)| * |Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁B| +
            2 * lam ^ (-(1 : ℝ) / 2) * |I₁B| * |Real.cos (2 * μ * B) - 1| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
      _ ≤ 2 * 1 * (C_2s * lam⁻¹) + 2 * 1 * |I₁B| * (2 * C_s ^ 2 * lam⁻¹) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact rpow_neg_half_le_one hlam_ge1
      _ = C_4s * lam⁻¹ := by dsimp only [C_4s]; ring
  have hcos4_bd : |Real.cos (4 * μ * B) - 1| ≤ 8 * C_s ^ 2 * lam⁻¹ := by
    have hsin2_abs : |Real.sin (2 * μ * B)| ≤ 2 * C_s * lam ^ (-(1 : ℝ) / 2) := by
      rw [show 2 * μ * B = 2 * (μ * B) by ring, Real.sin_two_mul, abs_mul, abs_mul,
        abs_of_pos two_pos]
      calc 2 * |Real.sin (μ * B)| * |Real.cos (μ * B)|
          ≤ 2 * (C_s * lam ^ (-(1 : ℝ) / 2)) * 1 := by
            gcongr
            exact Real.abs_cos_le_one _
        _ = 2 * C_s * lam ^ (-(1 : ℝ) / 2) := by ring
    have h1 : Real.cos (4 * μ * B) - 1 = -2 * Real.sin (2 * μ * B) ^ 2 := by
      have h := sin_sq_eq (2 * μ * B)
      rw [show 4 * μ * B = 2 * (2 * μ * B) by ring]
      linarith
    rw [h1, abs_mul, abs_neg, abs_of_pos two_pos, abs_pow]
    calc 2 * |Real.sin (2 * μ * B)| ^ 2 ≤ 2 * (2 * C_s * lam ^ (-(1 : ℝ) / 2)) ^ 2 := by gcongr
      _ = 8 * C_s ^ 2 * (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) := by ring
      _ = 8 * C_s ^ 2 * lam⁻¹ := by rw [rpow_neg_half_sq hlam_pos]
  have hCs_le : C_s ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (by linarith))
  have hC2s_le : C_2s ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (by linarith))
  have hC4s_le : C_4s ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (by linarith))
  have h8Cs_le : 8 * C_s ^ 2 ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (by linarith))
  have h2Cs_le : 2 * C_s ^ 2 ≤ C := (by nlinarith : 2 * C_s ^ 2 ≤ 8 * C_s ^ 2).trans h8Cs_le
  refine ⟨hsin_bd.trans (by gcongr), hsin2_bd.trans (by gcongr), hsin4_bd.trans (by gcongr),
    hcos2_bd.trans (by gcongr), hcos4_bd.trans (by gcongr)⟩

/-- Oscillatory integral identity `∫_0^B sin(√λ y) cos(√λ y) I₁(y) dy = -I₁(B)/(4√λ) + O(λ⁻¹)`
(`arXiv:2306.16137`, Section 4, line 368). -/
theorem exists_integral_sin_cos_mul_primitive_asymptotic {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQ4 : ContDiffOn ℝ 4 (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ},
      Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      let B : ℝ := liouvilleLength op
      let Q : ℝ → ℝ := liouvillePotential op
      let I₁ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
      |(∫ y in (0 : ℝ)..B, Real.sin (Real.sqrt lam * y) * Real.cos (Real.sqrt lam * y) * I₁ y) -
        (-I₁ B / (4 * Real.sqrt lam))| ≤ C * lam⁻¹ := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  set I₁ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
  have hB : 0 < B := liouvilleLength_pos op
  have hQ_cont : ContinuousOn Q (Icc 0 B) := hQ4.continuousOn
  have hQ_bv : BoundedVariationOn Q (Icc 0 B) :=
    intervalIntegral.boundedVariationOn_of_contDiffOn_one hB.le (hQ4.of_le (by norm_num))
  have hI₁1 : ContDiffOn ℝ 1 I₁ (Icc 0 B) := contDiffOn_one_primitive hB hQ_cont
  have hI₁_ac : AbsolutelyContinuousOnInterval I₁ 0 B :=
    intervalIntegral.absolutelyContinuousOnInterval_of_contDiffOn_one hB.le hI₁1
  obtain ⟨Cb, hCb, Λb, hΛb, hbnd⟩ := exists_sin_liouvilleLength_asymptotic op hp2 hw2 hQ4
  let K_Q : ℝ := |Q 0| + (eVariationOn Q (Icc 0 B)).toReal
  have hKQ_nn : 0 ≤ K_Q := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  let C : ℝ := (|I₁ B| / 4) * Cb + K_Q / 4 + 1
  refine ⟨C, by positivity, max Λb 1, by positivity, ?_⟩
  intro lam φ hlam hφ
  have hlam_ge1 : 1 ≤ lam := (le_max_right _ _).trans hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  have hμ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have h2μ_ne : 2 * Real.sqrt lam ≠ 0 := (mul_pos two_pos hμ_pos).ne'
  set μ : ℝ := Real.sqrt lam
  have hcos2_bd : |Real.cos (2 * μ * B) - 1| ≤ Cb * lam⁻¹ :=
    (hbnd ((le_max_left _ _).trans hlam) hφ).2.2.2.1
  have hcongr : ∫ y in (0 : ℝ)..B, Real.sin (μ * y) * Real.cos (μ * y) * I₁ y =
      (1 / 2) * ∫ y in (0 : ℝ)..B, I₁ y * Real.sin ((2 * μ) * y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hsin2 := Real.sin_two_mul (μ * y)
    have h2 : 2 * (μ * y) = (2 * μ) * y := by ring
    rw [h2] at hsin2
    calc Real.sin (μ * y) * Real.cos (μ * y) * I₁ y
        = (1 / 2) * (I₁ y * (2 * Real.sin (μ * y) * Real.cos (μ * y))) := by ring
      _ = (1 / 2) * (I₁ y * Real.sin ((2 * μ) * y)) := by rw [← hsin2]
  have hibp := integral_primitive_mul_sin_eq hB h2μ_ne hQ_cont
  have hosc2 : |∫ y in (0 : ℝ)..B, Q y * Real.cos ((2 * μ) * y)| ≤ K_Q * μ⁻¹ := by
    have hfrac : 2 / |2 * μ| = μ⁻¹ := by
      rw [abs_of_pos (mul_pos two_pos hμ_pos)]
      field_simp [hμ_pos.ne']
    simpa only [K_Q, hfrac] using
      intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn hB.le h2μ_ne hQ_bv
  have hdiff : (∫ y in (0 : ℝ)..B, Real.sin (μ * y) * Real.cos (μ * y) * I₁ y) -
        (-I₁ B / (4 * μ)) =
      -(I₁ B / (4 * μ)) * (Real.cos (2 * μ * B) - 1) +
        (1 / (4 * μ)) * ∫ y in (0 : ℝ)..B, Q y * Real.cos ((2 * μ) * y) := by
    rw [hcongr, hibp]
    ring
  have hμ_inv_le1 : μ⁻¹ ≤ 1 := by
    rw [← rpow_neg_half_eq_inv_sqrt hlam_pos]
    exact rpow_neg_half_le_one hlam_ge1
  have hμ_inv_sq : μ⁻¹ * μ⁻¹ = lam⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hlam_pos.le]
  dsimp only
  rw [hdiff]
  calc |-(I₁ B / (4 * μ)) * (Real.cos (2 * μ * B) - 1) +
          (1 / (4 * μ)) * ∫ y in (0 : ℝ)..B, Q y * Real.cos ((2 * μ) * y)|
      ≤ |-(I₁ B / (4 * μ)) * (Real.cos (2 * μ * B) - 1)| +
          |(1 / (4 * μ)) * ∫ y in (0 : ℝ)..B, Q y * Real.cos ((2 * μ) * y)| := abs_add_le _ _
    _ = (|I₁ B| / 4) * μ⁻¹ * |Real.cos (2 * μ * B) - 1| +
          (1 / 4) * μ⁻¹ * |∫ y in (0 : ℝ)..B, Q y * Real.cos ((2 * μ) * y)| := by
        rw [abs_mul, abs_neg, abs_mul, abs_div, abs_div, abs_one,
          abs_of_pos (mul_pos (by norm_num) hμ_pos)]
        ring
    _ ≤ (|I₁ B| / 4) * 1 * (Cb * lam⁻¹) + (1 / 4) * μ⁻¹ * (K_Q * μ⁻¹) := by
        gcongr
    _ = ((|I₁ B| / 4) * Cb + K_Q / 4) * lam⁻¹ := by
        calc (|I₁ B| / 4) * 1 * (Cb * lam⁻¹) + (1 / 4) * μ⁻¹ * (K_Q * μ⁻¹)
            = (|I₁ B| / 4) * Cb * lam⁻¹ + (K_Q / 4) * (μ⁻¹ * μ⁻¹) := by ring
          _ = ((|I₁ B| / 4) * Cb + K_Q / 4) * lam⁻¹ := by rw [hμ_inv_sq]; ring
    _ ≤ C * lam⁻¹ := by
        gcongr
        dsimp only [C]
        linarith

/-- Oscillatory integral identity `∫_0^B sin³(√λ y) cos(√λ y) I₁(y) dy = -3 I₁(B)/(32√λ) + O(λ⁻¹)`
(`arXiv:2306.16137`, Section 4, line 378). -/
theorem exists_integral_sin_cubed_cos_mul_primitive_asymptotic {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQ4 : ContDiffOn ℝ 4 (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ},
      Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      let B : ℝ := liouvilleLength op
      let Q : ℝ → ℝ := liouvillePotential op
      let I₁ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
      |(∫ y in (0 : ℝ)..B, Real.sin (Real.sqrt lam * y) ^ 3 * Real.cos (Real.sqrt lam * y) * I₁ y) -
        (-3 * I₁ B / (32 * Real.sqrt lam))| ≤ C * lam⁻¹ := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  set I₁ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
  have hB : 0 < B := liouvilleLength_pos op
  have hQ_cont : ContinuousOn Q (Icc 0 B) := hQ4.continuousOn
  have hQ_bv : BoundedVariationOn Q (Icc 0 B) :=
    intervalIntegral.boundedVariationOn_of_contDiffOn_one hB.le (hQ4.of_le (by norm_num))
  have hI₁_cont : ContinuousOn I₁ (Icc 0 B) := (contDiffOn_one_primitive hB hQ_cont).continuousOn
  obtain ⟨Cb, hCb, Λb, hΛb, hbnd⟩ := exists_sin_liouvilleLength_asymptotic op hp2 hw2 hQ4
  let K_Q : ℝ := |Q 0| + (eVariationOn Q (Icc 0 B)).toReal
  have hKQ_nn : 0 ≤ K_Q := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  let C : ℝ := (|I₁ B| / 8) * Cb + (|I₁ B| / 32) * Cb + K_Q / 8 + K_Q / 64 + 1
  refine ⟨C, by positivity, max Λb 1, by positivity, ?_⟩
  intro lam φ hlam hφ
  have hlam_ge1 : 1 ≤ lam := (le_max_right _ _).trans hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  have hμ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have h2μ_ne : 2 * Real.sqrt lam ≠ 0 := (mul_pos two_pos hμ_pos).ne'
  have h4μ_ne : 4 * Real.sqrt lam ≠ 0 := (mul_pos (by norm_num) hμ_pos).ne'
  set μ : ℝ := Real.sqrt lam
  have hcos2_bd : |Real.cos (2 * μ * B) - 1| ≤ Cb * lam⁻¹ :=
    (hbnd ((le_max_left _ _).trans hlam) hφ).2.2.2.1
  have hcos4_bd : |Real.cos (4 * μ * B) - 1| ≤ Cb * lam⁻¹ :=
    (hbnd ((le_max_left _ _).trans hlam) hφ).2.2.2.2
  have hi_s2 : IntervalIntegrable (fun y ↦ I₁ y * Real.sin ((2 * μ) * y)) volume 0 B :=
    (hI₁_cont.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hB.le
  have hi_s4 : IntervalIntegrable (fun y ↦ I₁ y * Real.sin ((4 * μ) * y)) volume 0 B :=
    (hI₁_cont.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hB.le
  have hcongr : ∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y =
      (1 / 4) * (∫ y in (0 : ℝ)..B, I₁ y * Real.sin ((2 * μ) * y)) -
        (1 / 8) * (∫ y in (0 : ℝ)..B, I₁ y * Real.sin ((4 * μ) * y)) := by
    have hpt : ∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y =
        ∫ y in (0 : ℝ)..B,
          ((1 / 4) * (I₁ y * Real.sin ((2 * μ) * y)) -
            (1 / 8) * (I₁ y * Real.sin ((4 * μ) * y))) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hsc := sin_cubed_mul_cos_eq (μ * y)
      rw [show 2 * (μ * y) = (2 * μ) * y by ring, show 4 * (μ * y) = (4 * μ) * y by ring] at hsc
      calc Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y
          = (Real.sin (μ * y) ^ 3 * Real.cos (μ * y)) * I₁ y := by ring
        _ = ((1 / 4) * Real.sin ((2 * μ) * y) - (1 / 8) * Real.sin ((4 * μ) * y)) * I₁ y := by
            rw [hsc]
        _ = (1 / 4) * (I₁ y * Real.sin ((2 * μ) * y)) -
              (1 / 8) * (I₁ y * Real.sin ((4 * μ) * y)) := by ring
    rw [hpt, intervalIntegral.integral_sub (hi_s2.const_mul _) (hi_s4.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hibp2 := integral_primitive_mul_sin_eq hB h2μ_ne hQ_cont
  have hibp4 := integral_primitive_mul_sin_eq hB h4μ_ne hQ_cont
  have hosc2 : |∫ y in (0 : ℝ)..B, Q y * Real.cos ((2 * μ) * y)| ≤ K_Q * μ⁻¹ := by
    have hfrac : 2 / |2 * μ| = μ⁻¹ := by
      rw [abs_of_pos (mul_pos two_pos hμ_pos)]
      field_simp [hμ_pos.ne']
    simpa only [K_Q, hfrac] using
      intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn hB.le h2μ_ne hQ_bv
  have hosc4 : |∫ y in (0 : ℝ)..B, Q y * Real.cos ((4 * μ) * y)| ≤ K_Q * ((1 / 2) * μ⁻¹) := by
    have hfrac : 2 / |4 * μ| = (1 / 2) * μ⁻¹ := by
      rw [abs_of_pos (mul_pos (by norm_num) hμ_pos)]
      field_simp [hμ_pos.ne']
      ring
    simpa only [K_Q, hfrac] using
      intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn hB.le h4μ_ne hQ_bv
  have hdiff : (∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y) -
        (-3 * I₁ B / (32 * μ)) =
      -(I₁ B / (8 * μ)) * (Real.cos (2 * μ * B) - 1) +
        (I₁ B / (32 * μ)) * (Real.cos (4 * μ * B) - 1) +
        (1 / (8 * μ)) * (∫ y in (0 : ℝ)..B, Q y * Real.cos ((2 * μ) * y)) -
        (1 / (32 * μ)) * (∫ y in (0 : ℝ)..B, Q y * Real.cos ((4 * μ) * y)) := by
    rw [hcongr, hibp2, hibp4]
    ring
  have hμ_inv_le1 : μ⁻¹ ≤ 1 := by
    rw [← rpow_neg_half_eq_inv_sqrt hlam_pos]
    exact rpow_neg_half_le_one hlam_ge1
  have hμ_inv_sq : μ⁻¹ * μ⁻¹ = lam⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hlam_pos.le]
  dsimp only
  rw [hdiff]
  calc |-(I₁ B / (8 * μ)) * (Real.cos (2 * μ * B) - 1) +
          (I₁ B / (32 * μ)) * (Real.cos (4 * μ * B) - 1) +
          (1 / (8 * μ)) * (∫ y in (0 : ℝ)..B, Q y * Real.cos ((2 * μ) * y)) -
          (1 / (32 * μ)) * (∫ y in (0 : ℝ)..B, Q y * Real.cos ((4 * μ) * y))|
      ≤ |-(I₁ B / (8 * μ)) * (Real.cos (2 * μ * B) - 1)| +
          |(I₁ B / (32 * μ)) * (Real.cos (4 * μ * B) - 1)| +
          |(1 / (8 * μ)) * (∫ y in (0 : ℝ)..B, Q y * Real.cos ((2 * μ) * y))| +
          |(1 / (32 * μ)) * (∫ y in (0 : ℝ)..B, Q y * Real.cos ((4 * μ) * y))| := by
        calc _ ≤ |-(I₁ B / (8 * μ)) * (Real.cos (2 * μ * B) - 1) +
                  (I₁ B / (32 * μ)) * (Real.cos (4 * μ * B) - 1) +
                  (1 / (8 * μ)) * (∫ y in (0 : ℝ)..B, Q y * Real.cos ((2 * μ) * y))| +
                |(1 / (32 * μ)) * (∫ y in (0 : ℝ)..B, Q y * Real.cos ((4 * μ) * y))| :=
              abs_sub _ _
          _ ≤ _ := by
              gcongr
              calc _ ≤ |-(I₁ B / (8 * μ)) * (Real.cos (2 * μ * B) - 1) +
                        (I₁ B / (32 * μ)) * (Real.cos (4 * μ * B) - 1)| +
                      |(1 / (8 * μ)) * (∫ y in (0 : ℝ)..B, Q y * Real.cos ((2 * μ) * y))| :=
                    abs_add_le _ _
                _ ≤ _ := by gcongr; exact abs_add_le _ _
    _ = (|I₁ B| / 8) * μ⁻¹ * |Real.cos (2 * μ * B) - 1| +
          (|I₁ B| / 32) * μ⁻¹ * |Real.cos (4 * μ * B) - 1| +
          (1 / 8) * μ⁻¹ * |∫ y in (0 : ℝ)..B, Q y * Real.cos ((2 * μ) * y)| +
          (1 / 32) * μ⁻¹ * |∫ y in (0 : ℝ)..B, Q y * Real.cos ((4 * μ) * y)| := by
        rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_div, abs_div, abs_div, abs_div,
          abs_one, abs_of_pos (mul_pos (by norm_num) hμ_pos),
          abs_of_pos (mul_pos (by norm_num) hμ_pos)]
        ring
    _ ≤ (|I₁ B| / 8) * 1 * (Cb * lam⁻¹) + (|I₁ B| / 32) * 1 * (Cb * lam⁻¹) +
          (1 / 8) * μ⁻¹ * (K_Q * μ⁻¹) + (1 / 32) * μ⁻¹ * (K_Q * ((1 / 2) * μ⁻¹)) := by
        gcongr
    _ = ((|I₁ B| / 8) * Cb + (|I₁ B| / 32) * Cb + K_Q / 8 + K_Q / 64) * lam⁻¹ := by
        calc _ = ((|I₁ B| / 8) * Cb + (|I₁ B| / 32) * Cb) * lam⁻¹ +
              (K_Q / 8 + K_Q / 64) * (μ⁻¹ * μ⁻¹) := by ring
          _ = ((|I₁ B| / 8) * Cb + (|I₁ B| / 32) * Cb + K_Q / 8 + K_Q / 64) * lam⁻¹ := by
              rw [hμ_inv_sq]; ring
    _ ≤ C * lam⁻¹ := by
        gcongr
        dsimp only [C]
        linarith

end BoundaryAndOscillatoryIntegrals

/-! ### 4. Proportional `O(λ^{-1})` Norm Shifts and Theorem 2, Part 3 -/

section SmoothNormAndLocCoeffAsymptotics

/-- The `O(λ⁻¹)` shift constant `s` in the smooth asymptotic expansions of `λ² ‖v_λ‖₂⁴ / v'_λ(0)⁴`
and `λ² ‖v_λ‖₄⁴ / v'_λ(0)⁴` (`arXiv:2306.16137`, Section 4, line 400). -/
def smoothAsymptoticShift {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) : ℝ :=
  let B : ℝ := liouvilleLength op
  let Q : ℝ → ℝ := liouvillePotential op
  let I₁ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
  let I₂ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s * I₁ s
  (B / 4) * ((1 / 2) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2) +
    ∫ y in (0 : ℝ)..B, (-I₂ y + Q 0 + Q y))

theorem smoothAsymptoticShift_def {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    smoothAsymptoticShift op =
      let B : ℝ := liouvilleLength op
      let Q : ℝ → ℝ := liouvillePotential op
      let I₁ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
      let I₂ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s * I₁ s
      (B / 4) * ((1 / 2) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2) +
        ∫ y in (0 : ℝ)..B, (-I₂ y + Q 0 + Q y)) := by
  rfl

private lemma exists_liouvilleMode_sq_integral_raw {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQ4 : ContDiffOn ℝ 4 (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ},
      Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      let B : ℝ := liouvilleLength op
      let Q : ℝ → ℝ := liouvillePotential op
      let v : ℝ → ℝ := liouvilleMode op φ
      let v'₀ : ℝ := derivWithin v (Icc 0 B) 0
      let I₁ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
      let I₂ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s * I₁ s
      let J₂ : ℝ := (1 / 8) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2) +
        (1 / 4) * (∫ y in (0 : ℝ)..B, (-I₂ y + Q 0 + Q y))
      |(∫ y in (0 : ℝ)..B, (v y / v'₀) ^ 2) - (lam⁻¹ * (B / 2) + lam ^ (-2 : ℝ) * J₂)| ≤
        C * lam ^ (-(5 : ℝ) / 2) := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  set I₁ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
  set I₂ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s * I₁ s
  set H : ℝ → ℝ := fun y ↦ -I₂ y + Q 0 + Q y
  have hB : 0 < B := liouvilleLength_pos op
  have hQ_cont : ContinuousOn Q (Icc 0 B) := hQ4.continuousOn
  have hQ1 : ContDiffOn ℝ 1 Q (Icc 0 B) := hQ4.of_le (by norm_num)
  have hI₁1 : ContDiffOn ℝ 1 I₁ (Icc 0 B) := contDiffOn_one_primitive hB hQ_cont
  have hQI₁_cont : ContinuousOn (fun y ↦ Q y * I₁ y) (Icc 0 B) :=
    hQ_cont.mul hI₁1.continuousOn
  have hI₂1 : ContDiffOn ℝ 1 I₂ (Icc 0 B) := contDiffOn_one_primitive hB hQI₁_cont
  have hH1 : ContDiffOn ℝ 1 H (Icc 0 B) :=
    (hI₂1.neg.add contDiffOn_const).add hQ1
  have hI₁sq1 : ContDiffOn ℝ 1 (fun y ↦ I₁ y ^ 2) (Icc 0 B) := hI₁1.pow 2
  have hI₁sq_bv : BoundedVariationOn (fun y ↦ I₁ y ^ 2) (Icc 0 B) :=
    intervalIntegral.boundedVariationOn_of_contDiffOn_one hB.le hI₁sq1
  have hH_bv : BoundedVariationOn H (Icc 0 B) :=
    intervalIntegral.boundedVariationOn_of_contDiffOn_one hB.le hH1
  obtain ⟨C₃, hC₃, Λ₃, hΛ₃, hmode⟩ := exists_liouvilleMode_smooth_asymptotic op hp2 hw2 hQ4
  obtain ⟨Cb, hCb, Λb, hΛb, hbnd⟩ := exists_sin_liouvilleLength_asymptotic op hp2 hw2 hQ4
  obtain ⟨C₄, hC₄, Λ₄, hΛ₄, hosc_sc⟩ :=
    exists_integral_sin_cos_mul_primitive_asymptotic op hp2 hw2 hQ4
  let M₁ : ℝ := supNormOn 0 B I₁
  let MH : ℝ := supNormOn 0 B H
  have hM₁_nn : 0 ≤ M₁ := supNormOn_nonneg hB.le hI₁1.continuousOn
  have hMH_nn : 0 ≤ MH := supNormOn_nonneg hB.le hH1.continuousOn
  let M₂ : ℝ := (1 / 2) * M₁
  let M₃ : ℝ := (1 / 4) * MH
  let KA : ℝ := 1 + M₂ + M₃
  let Kw : ℝ := KA + C₃
  let K_rem2 : ℝ := B * (C₃ * (Kw + KA) + 2 * M₂ * M₃ + M₃ ^ 2)
  let K_I₁sq : ℝ := |I₁ 0 ^ 2| + (eVariationOn (fun y ↦ I₁ y ^ 2) (Icc 0 B)).toReal
  let K_H : ℝ := |H 0| + (eVariationOn H (Icc 0 B)).toReal
  have hKI₁sq_nn : 0 ≤ K_I₁sq := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hKH_nn : 0 ≤ K_H := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  let C : ℝ := (1 / 4) * Cb + C₄ + (1 / 8) * K_I₁sq + (1 / 4) * K_H + K_rem2 + 1
  let Λ₀ : ℝ := max (max Λ₃ Λb) (max Λ₄ 1)
  refine ⟨C, by positivity, Λ₀, by positivity, ?_⟩
  intro lam φ hlam hφ
  have hlam3 : Λ₃ ≤ lam := ((le_max_left _ _).trans (le_max_left _ _)).trans hlam
  have hlamB : Λb ≤ lam := ((le_max_right _ _).trans (le_max_left _ _)).trans hlam
  have hlam4 : Λ₄ ≤ lam := ((le_max_left _ _).trans (le_max_right _ _)).trans hlam
  have hlam_ge1 : 1 ≤ lam := ((le_max_right _ _).trans (le_max_right _ _)).trans hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  have hμ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have h2μ_ne : 2 * Real.sqrt lam ≠ 0 := (mul_pos two_pos hμ_pos).ne'
  set μ : ℝ := Real.sqrt lam
  set v : ℝ → ℝ := liouvilleMode op φ
  set v'₀ : ℝ := derivWithin v (Icc 0 B) 0
  have hv_cont : ContinuousOn v (Icc 0 B) := (hφ.liouvilleMode hp2 hw2).1.continuousOn
  set w : ℝ → ℝ := fun y ↦ v y / v'₀
  have hw_cont : ContinuousOn w (Icc 0 B) := hv_cont.div_const v'₀
  let u₁ : ℝ → ℝ := fun y ↦ lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y)
  let u₂ : ℝ → ℝ := fun y ↦ -(1 / (2 * lam)) * Real.cos (μ * y) * I₁ y
  let u₃ : ℝ → ℝ := fun y ↦ (1 / (4 * lam ^ ((3 : ℝ) / 2))) * Real.sin (μ * y) * H y
  let A : ℝ → ℝ := fun y ↦ u₁ y + u₂ y + u₃ y
  let R₃ : ℝ → ℝ := fun y ↦ w y - A y
  have hR₃_bd : ∀ y ∈ Icc 0 B, |R₃ y| ≤ C₃ * lam ^ (-2 : ℝ) := fun y hy ↦ by
    have hm := hmode hlam3 hφ y hy
    dsimp only [R₃, A, u₁, u₂, u₃, H, w, μ]
    convert hm using 2
    ring
  have hu₁_bd : ∀ y ∈ Icc 0 B, |u₁ y| ≤ lam ^ (-(1 : ℝ) / 2) := fun y _ ↦ by
    dsimp only [u₁]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hlam_pos.le _) (Real.abs_sin_le_one _)
  have hu₂_bd : ∀ y ∈ Icc 0 B, |u₂ y| ≤ M₂ * lam⁻¹ := fun y hy ↦ by
    dsimp only [u₂, M₂, M₁]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity)]
    calc 1 / (2 * lam) * |Real.cos (μ * y)| * |I₁ y|
        ≤ 1 / (2 * lam) * 1 * supNormOn 0 B I₁ := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact abs_le_supNormOn hI₁1.continuousOn hy
      _ = (1 / 2 * supNormOn 0 B I₁) * lam⁻¹ := by ring
  have hu₃_bd : ∀ y ∈ Icc 0 B, |u₃ y| ≤ M₃ * lam ^ (-(3 : ℝ) / 2) := fun y hy ↦ by
    have h_rpow : (lam ^ ((3 : ℝ) / 2))⁻¹ = lam ^ (-(3 : ℝ) / 2) := by
      rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) from by ring, Real.rpow_neg hlam_pos.le]
    dsimp only [u₃, M₃, MH]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
    calc 1 / (4 * lam ^ ((3 : ℝ) / 2)) * |Real.sin (μ * y)| * |H y|
        ≤ 1 / (4 * lam ^ ((3 : ℝ) / 2)) * 1 * supNormOn 0 B H := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact abs_le_supNormOn hH1.continuousOn hy
      _ = (1 / 4 * supNormOn 0 B H) * (lam ^ ((3 : ℝ) / 2))⁻¹ := by ring
      _ = (1 / 4 * supNormOn 0 B H) * lam ^ (-(3 : ℝ) / 2) := by rw [h_rpow]
  have hA_bd : ∀ y ∈ Icc 0 B, |A y| ≤ KA * lam ^ (-(1 : ℝ) / 2) := fun y hy ↦ by
    have h2 : M₂ * lam⁻¹ ≤ M₂ * lam ^ (-(1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (inv_le_rpow_neg_half hlam_ge1) (by positivity)
    have h3 : M₃ * lam ^ (-(3 : ℝ) / 2) ≤ M₃ * lam ^ (-(1 : ℝ) / 2) := by
      rw [rpow_neg_three_halves_eq hlam_pos]
      have h1 : lam⁻¹ * lam ^ (-(1 : ℝ) / 2) ≤ lam ^ (-(1 : ℝ) / 2) :=
        mul_le_of_le_one_left (Real.rpow_nonneg hlam_pos.le _) (inv_le_one_of_one_le₀ hlam_ge1)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    calc |A y| ≤ |u₁ y + u₂ y| + |u₃ y| := abs_add_le _ _
      _ ≤ |u₁ y| + |u₂ y| + |u₃ y| := by gcongr; exact abs_add_le _ _
      _ ≤ lam ^ (-(1 : ℝ) / 2) + M₂ * lam⁻¹ + M₃ * lam ^ (-(3 : ℝ) / 2) := by
          gcongr
          · exact hu₁_bd y hy
          · exact hu₂_bd y hy
          · exact hu₃_bd y hy
      _ ≤ lam ^ (-(1 : ℝ) / 2) + M₂ * lam ^ (-(1 : ℝ) / 2) + M₃ * lam ^ (-(1 : ℝ) / 2) := by
          linarith
      _ = KA * lam ^ (-(1 : ℝ) / 2) := by dsimp only [KA]; ring
  have hw_bd : ∀ y ∈ Icc 0 B, |w y| ≤ Kw * lam ^ (-(1 : ℝ) / 2) := fun y hy ↦ by
    have h1 : C₃ * lam ^ (-2 : ℝ) ≤ C₃ * lam ^ (-(1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left
        ((rpow_neg_two_le_rpow_neg_three_halves hlam_ge1).trans
          (by rw [rpow_neg_three_halves_eq hlam_pos]
              exact mul_le_of_le_one_left (Real.rpow_nonneg hlam_pos.le _)
                (inv_le_one_of_one_le₀ hlam_ge1))) hC₃.le
    calc |w y| = |A y + R₃ y| := by dsimp only [R₃]; ring_nf
      _ ≤ |A y| + |R₃ y| := abs_add_le _ _
      _ ≤ KA * lam ^ (-(1 : ℝ) / 2) + C₃ * lam ^ (-2 : ℝ) := add_le_add (hA_bd y hy) (hR₃_bd y hy)
      _ ≤ KA * lam ^ (-(1 : ℝ) / 2) + C₃ * lam ^ (-(1 : ℝ) / 2) := by linarith
      _ = Kw * lam ^ (-(1 : ℝ) / 2) := by dsimp only [Kw]; ring
  let P₂ : ℝ → ℝ := fun y ↦ u₁ y ^ 2 + 2 * u₁ y * u₂ y + u₂ y ^ 2 + 2 * u₁ y * u₃ y
  have hP₂_rem : ∀ y ∈ Icc 0 B,
      |w y ^ 2 - P₂ y| ≤ (C₃ * (Kw + KA) + 2 * M₂ * M₃ + M₃ ^ 2) * lam ^ (-(5 : ℝ) / 2) := by
    intro y hy
    have hsplit : w y ^ 2 - P₂ y = R₃ y * (w y + A y) + 2 * u₂ y * u₃ y + u₃ y ^ 2 := by
      dsimp only [R₃, A, P₂]; ring
    rw [hsplit]
    have h1 : |R₃ y * (w y + A y)| ≤ C₃ * (Kw + KA) * lam ^ (-(5 : ℝ) / 2) := by
      rw [abs_mul]
      calc |R₃ y| * |w y + A y|
          ≤ (C₃ * lam ^ (-2 : ℝ)) * (|w y| + |A y|) :=
            mul_le_mul (hR₃_bd y hy) (abs_add_le _ _) (abs_nonneg _) (by positivity)
        _ ≤ (C₃ * lam ^ (-2 : ℝ)) * (Kw * lam ^ (-(1 : ℝ) / 2) + KA * lam ^ (-(1 : ℝ) / 2)) := by
            gcongr
            · exact hw_bd y hy
            · exact hA_bd y hy
        _ = C₃ * (Kw + KA) * (lam ^ (-2 : ℝ) * lam ^ (-(1 : ℝ) / 2)) := by ring
        _ = C₃ * (Kw + KA) * lam ^ (-(5 : ℝ) / 2) := by rw [← rpow_neg_five_halves_eq hlam_pos]
    have h2 : |2 * u₂ y * u₃ y| ≤ 2 * M₂ * M₃ * lam ^ (-(5 : ℝ) / 2) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      calc 2 * |u₂ y| * |u₃ y|
          ≤ 2 * (M₂ * lam⁻¹) * (M₃ * lam ^ (-(3 : ℝ) / 2)) := by
            gcongr
            · exact hu₂_bd y hy
            · exact hu₃_bd y hy
        _ = 2 * M₂ * M₃ * (lam⁻¹ * lam ^ (-(3 : ℝ) / 2)) := by ring
        _ = 2 * M₂ * M₃ * lam ^ (-(5 : ℝ) / 2) := by
            rw [rpow_neg_three_halves_eq hlam_pos, rpow_neg_five_halves_eq hlam_pos,
              rpow_neg_two_eq hlam_pos]
            ring
    have h3 : |u₃ y ^ 2| ≤ M₃ ^ 2 * lam ^ (-(5 : ℝ) / 2) := by
      rw [abs_pow]
      calc |u₃ y| ^ 2 ≤ (M₃ * lam ^ (-(3 : ℝ) / 2)) ^ 2 := by gcongr; exact hu₃_bd y hy
        _ = M₃ ^ 2 * (lam ^ (-(3 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2)) := by ring
        _ = M₃ ^ 2 * lam ^ (-3 : ℝ) := by
            rw [rpow_neg_three_halves_eq hlam_pos, rpow_neg_three_eq hlam_pos,
              rpow_neg_two_eq hlam_pos]
            calc M₃ ^ 2 * (lam⁻¹ * lam ^ (-(1 : ℝ) / 2) * (lam⁻¹ * lam ^ (-(1 : ℝ) / 2)))
                = M₃ ^ 2 * (lam⁻¹ * lam⁻¹ * (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2))) := by
                  ring
              _ = M₃ ^ 2 * (lam⁻¹ * lam⁻¹ * lam⁻¹) := by rw [rpow_neg_half_sq hlam_pos]
        _ ≤ M₃ ^ 2 * lam ^ (-(5 : ℝ) / 2) := by
            gcongr
            norm_num
    calc |R₃ y * (w y + A y) + 2 * u₂ y * u₃ y + u₃ y ^ 2|
        ≤ |R₃ y * (w y + A y) + 2 * u₂ y * u₃ y| + |u₃ y ^ 2| := abs_add_le _ _
      _ ≤ |R₃ y * (w y + A y)| + |2 * u₂ y * u₃ y| + |u₃ y ^ 2| := by gcongr; exact abs_add_le _ _
      _ ≤ C₃ * (Kw + KA) * lam ^ (-(5 : ℝ) / 2) + 2 * M₂ * M₃ * lam ^ (-(5 : ℝ) / 2) +
            M₃ ^ 2 * lam ^ (-(5 : ℝ) / 2) := by linarith
      _ = (C₃ * (Kw + KA) + 2 * M₂ * M₃ + M₃ ^ 2) * lam ^ (-(5 : ℝ) / 2) := by ring
  have hu₁_cont : ContinuousOn u₁ (Icc 0 B) := continuousOn_const.mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hu₂_cont : ContinuousOn u₂ (Icc 0 B) := (continuousOn_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).mul
    hI₁1.continuousOn
  have hu₃_cont : ContinuousOn u₃ (Icc 0 B) := (continuousOn_const.mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mul
    hH1.continuousOn
  have hP₂_cont : ContinuousOn P₂ (Icc 0 B) :=
    (((hu₁_cont.pow 2).add ((continuousOn_const.mul hu₁_cont).mul hu₂_cont)).add
      (hu₂_cont.pow 2)).add ((continuousOn_const.mul hu₁_cont).mul hu₃_cont)
  have hint_P₂_rem : |∫ y in (0 : ℝ)..B, (w y ^ 2 - P₂ y)| ≤ K_rem2 * lam ^ (-(5 : ℝ) / 2) := by
    have h1 := abs_intervalIntegral_le_mul_of_le_const hB.le
      (((hw_cont.pow 2).sub hP₂_cont).intervalIntegrable_of_Icc hB.le) hP₂_rem
    rw [sub_zero] at h1
    calc |∫ y in (0 : ℝ)..B, (w y ^ 2 - P₂ y)|
        ≤ (C₃ * (Kw + KA) + 2 * M₂ * M₃ + M₃ ^ 2) * lam ^ (-(5 : ℝ) / 2) * B := h1
      _ = K_rem2 * lam ^ (-(5 : ℝ) / 2) := by dsimp only [K_rem2]; ring
  -- Integrate each term of P₂
  have hi_u₁sq : IntervalIntegrable (fun y ↦ u₁ y ^ 2) volume 0 B :=
    (hu₁_cont.pow 2).intervalIntegrable_of_Icc hB.le
  have hi_u₁u₂ : IntervalIntegrable (fun y ↦ 2 * u₁ y * u₂ y) volume 0 B :=
    ((continuousOn_const.mul hu₁_cont).mul hu₂_cont).intervalIntegrable_of_Icc hB.le
  have hi_u₂sq : IntervalIntegrable (fun y ↦ u₂ y ^ 2) volume 0 B :=
    (hu₂_cont.pow 2).intervalIntegrable_of_Icc hB.le
  have hi_u₁u₃ : IntervalIntegrable (fun y ↦ 2 * u₁ y * u₃ y) volume 0 B :=
    ((continuousOn_const.mul hu₁_cont).mul hu₃_cont).intervalIntegrable_of_Icc hB.le
  have h_int_u₁sq : ∫ y in (0 : ℝ)..B, u₁ y ^ 2 =
      lam⁻¹ * (B / 2) - lam ^ (-(3 : ℝ) / 2) * (Real.sin (2 * μ * B) / 4) := by
    have hcongr : ∫ y in (0 : ℝ)..B, u₁ y ^ 2 =
        lam⁻¹ * ∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [u₁]
      rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam_pos.le,
        show (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [hcongr, integral_sin_sq hμ_pos.ne', rpow_neg_three_halves_eq hlam_pos,
      rpow_neg_half_eq_inv_sqrt hlam_pos]
    ring
  have h_int_u₁u₂ : ∫ y in (0 : ℝ)..B, 2 * u₁ y * u₂ y =
      -lam ^ (-(3 : ℝ) / 2) * ∫ y in (0 : ℝ)..B, Real.sin (μ * y) * Real.cos (μ * y) * I₁ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [u₁, u₂]
    have h1 : lam ^ (-(1 : ℝ) / 2) * lam⁻¹ = lam ^ (-(3 : ℝ) / 2) := by
      rw [rpow_neg_three_halves_eq hlam_pos]; ring
    calc 2 * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y)) *
          (-(1 / (2 * lam)) * Real.cos (μ * y) * I₁ y)
        = -(lam ^ (-(1 : ℝ) / 2) * lam⁻¹) * (Real.sin (μ * y) * Real.cos (μ * y) * I₁ y) := by
          ring
      _ = -lam ^ (-(3 : ℝ) / 2) * (Real.sin (μ * y) * Real.cos (μ * y) * I₁ y) := by rw [h1]
  have h_int_u₂sq : ∫ y in (0 : ℝ)..B, u₂ y ^ 2 =
      (1 / 8) * lam ^ (-2 : ℝ) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2) +
        (1 / 8) * lam ^ (-2 : ℝ) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((2 * μ) * y)) := by
    have hi_a : IntervalIntegrable (fun y ↦ (1 / 2 : ℝ) * I₁ y ^ 2) volume 0 B :=
      ((hI₁1.continuousOn.pow 2).const_mul _).intervalIntegrable_of_Icc hB.le
    have hi_b : IntervalIntegrable (fun y ↦ (1 / 2 : ℝ) * (I₁ y ^ 2 * Real.cos ((2 * μ) * y)))
        volume 0 B :=
      (((hI₁1.continuousOn.pow 2).mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn).const_mul _).intervalIntegrable_of_Icc
        hB.le
    have hcongr : ∫ y in (0 : ℝ)..B, u₂ y ^ 2 =
        (1 / 4) * lam ^ (-2 : ℝ) *
          ∫ y in (0 : ℝ)..B,
            ((1 / 2 : ℝ) * I₁ y ^ 2 + (1 / 2 : ℝ) * (I₁ y ^ 2 * Real.cos ((2 * μ) * y))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [u₂]
      have hcs := cos_sq_eq (μ * y)
      rw [← mul_assoc] at hcs
      have hl : (1 / (2 * lam)) ^ 2 = (1 / 4) * lam ^ (-2 : ℝ) := by
        rw [rpow_neg_two_eq hlam_pos]; ring
      calc (-(1 / (2 * lam)) * Real.cos (μ * y) * I₁ y) ^ 2
          = (1 / (2 * lam)) ^ 2 * (Real.cos (μ * y) ^ 2 * I₁ y ^ 2) := by ring
        _ = (1 / 4) * lam ^ (-2 : ℝ) * ((1 / 2 + (1 / 2) * Real.cos ((2 * μ) * y)) * I₁ y ^ 2) := by
            rw [hl, hcs]
        _ = (1 / 4) * lam ^ (-2 : ℝ) *
              ((1 / 2 : ℝ) * I₁ y ^ 2 + (1 / 2 : ℝ) * (I₁ y ^ 2 * Real.cos ((2 * μ) * y))) := by
            ring
    rw [hcongr, intervalIntegral.integral_add hi_a hi_b, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have h_int_u₁u₃ : ∫ y in (0 : ℝ)..B, 2 * u₁ y * u₃ y =
      (1 / 4) * lam ^ (-2 : ℝ) * (∫ y in (0 : ℝ)..B, H y) -
        (1 / 4) * lam ^ (-2 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y)) := by
    have hi_a : IntervalIntegrable (fun y ↦ (1 / 2 : ℝ) * H y) volume 0 B :=
      (hH1.continuousOn.const_mul _).intervalIntegrable_of_Icc hB.le
    have hi_b : IntervalIntegrable (fun y ↦ (1 / 2 : ℝ) * (H y * Real.cos ((2 * μ) * y)))
        volume 0 B :=
      ((hH1.continuousOn.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn).const_mul _).intervalIntegrable_of_Icc
        hB.le
    have hcongr : ∫ y in (0 : ℝ)..B, 2 * u₁ y * u₃ y =
        (1 / 2) * lam ^ (-2 : ℝ) *
          ∫ y in (0 : ℝ)..B,
            ((1 / 2 : ℝ) * H y - (1 / 2 : ℝ) * (H y * Real.cos ((2 * μ) * y))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [u₁, u₃]
      have hss := sin_sq_eq (μ * y)
      rw [← mul_assoc] at hss
      have hl : lam ^ (-(1 : ℝ) / 2) * (1 / (4 * lam ^ ((3 : ℝ) / 2))) =
          (1 / 4) * lam ^ (-2 : ℝ) := by
        have h1 : lam ^ ((3 : ℝ) / 2) = lam * lam ^ ((1 : ℝ) / 2) := by
          rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 from by norm_num, Real.rpow_add hlam_pos,
            Real.rpow_one]
        have h2 : lam ^ (-(1 : ℝ) / 2) * (lam ^ ((1 : ℝ) / 2))⁻¹ = lam⁻¹ := by
          rw [← Real.rpow_neg hlam_pos.le, show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 from by ring,
            rpow_neg_half_sq hlam_pos]
        rw [h1, rpow_neg_two_eq hlam_pos]
        calc lam ^ (-(1 : ℝ) / 2) * (1 / (4 * (lam * lam ^ ((1 : ℝ) / 2))))
            = (1 / 4) * lam⁻¹ * (lam ^ (-(1 : ℝ) / 2) * (lam ^ ((1 : ℝ) / 2))⁻¹) := by ring
          _ = (1 / 4) * (lam⁻¹ * lam⁻¹) := by rw [h2]; ring
      calc 2 * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y)) *
            ((1 / (4 * lam ^ ((3 : ℝ) / 2))) * Real.sin (μ * y) * H y)
          = 2 * (lam ^ (-(1 : ℝ) / 2) * (1 / (4 * lam ^ ((3 : ℝ) / 2)))) *
              (Real.sin (μ * y) ^ 2 * H y) := by ring
        _ = (1 / 2) * lam ^ (-2 : ℝ) * ((1 / 2 - (1 / 2) * Real.cos ((2 * μ) * y)) * H y) := by
            rw [hl, hss]; ring
        _ = (1 / 2) * lam ^ (-2 : ℝ) *
              ((1 / 2 : ℝ) * H y - (1 / 2 : ℝ) * (H y * Real.cos ((2 * μ) * y))) := by ring
    rw [hcongr, intervalIntegral.integral_sub hi_a hi_b, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have hsin2_bd : |Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B| ≤ Cb * lam⁻¹ :=
    (hbnd hlamB hφ).2.1
  have hsc_bd : |(∫ y in (0 : ℝ)..B, Real.sin (μ * y) * Real.cos (μ * y) * I₁ y) -
      (-I₁ B / (4 * μ))| ≤ C₄ * lam⁻¹ :=
    hosc_sc hlam4 hφ
  have hosc_I₁sq : |∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((2 * μ) * y)| ≤ K_I₁sq * μ⁻¹ := by
    have hfrac : 2 / |2 * μ| = μ⁻¹ := by
      rw [abs_of_pos (mul_pos two_pos hμ_pos)]
      field_simp [hμ_pos.ne']
    simpa only [K_I₁sq, hfrac] using
      intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn hB.le h2μ_ne hI₁sq_bv
  have hosc_H : |∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y)| ≤ K_H * μ⁻¹ := by
    have hfrac : 2 / |2 * μ| = μ⁻¹ := by
      rw [abs_of_pos (mul_pos two_pos hμ_pos)]
      field_simp [hμ_pos.ne']
    simpa only [K_H, hfrac] using
      intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn hB.le h2μ_ne hH_bv
  have h_int_P₂ : ∫ y in (0 : ℝ)..B, P₂ y =
      (∫ y in (0 : ℝ)..B, u₁ y ^ 2) + (∫ y in (0 : ℝ)..B, 2 * u₁ y * u₂ y) +
        (∫ y in (0 : ℝ)..B, u₂ y ^ 2) + (∫ y in (0 : ℝ)..B, 2 * u₁ y * u₃ y) := by
    dsimp only [P₂]
    rw [intervalIntegral.integral_add ((hi_u₁sq.add hi_u₁u₂).add hi_u₂sq) hi_u₁u₃,
      intervalIntegral.integral_add (hi_u₁sq.add hi_u₁u₂) hi_u₂sq,
      intervalIntegral.integral_add hi_u₁sq hi_u₁u₂]
  have h_int_w : ∫ y in (0 : ℝ)..B, w y ^ 2 =
      (∫ y in (0 : ℝ)..B, P₂ y) + (∫ y in (0 : ℝ)..B, (w y ^ 2 - P₂ y)) := by
    have hsum : ∫ y in (0 : ℝ)..B, (P₂ y + (w y ^ 2 - P₂ y)) =
        (∫ y in (0 : ℝ)..B, P₂ y) + (∫ y in (0 : ℝ)..B, (w y ^ 2 - P₂ y)) :=
      intervalIntegral.integral_add (hP₂_cont.intervalIntegrable_of_Icc hB.le)
        (((hw_cont.pow 2).sub hP₂_cont).intervalIntegrable_of_Icc hB.le)
    rw [← hsum]
    refine intervalIntegral.integral_congr fun y _ ↦ by ring
  have h_inv_sqrt := rpow_neg_half_eq_inv_sqrt hlam_pos
  have h_rpow2 : lam ^ (-2 : ℝ) = lam ^ (-(3 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2) := by
    rw [rpow_neg_two_eq hlam_pos, rpow_neg_three_halves_eq hlam_pos, ← rpow_neg_half_sq hlam_pos]
    ring
  have h_rpow52 : lam ^ (-(5 : ℝ) / 2) = lam ^ (-(3 : ℝ) / 2) * lam⁻¹ := by
    rw [rpow_neg_five_halves_eq hlam_pos, rpow_neg_two_eq hlam_pos,
      rpow_neg_three_halves_eq hlam_pos, ← rpow_neg_half_sq hlam_pos]
    ring
  have h_rpow52' : lam ^ (-(5 : ℝ) / 2) = lam ^ (-2 : ℝ) * μ⁻¹ := by
    rw [rpow_neg_five_halves_eq hlam_pos, h_inv_sqrt]
  have hdiff : (∫ y in (0 : ℝ)..B, w y ^ 2) - (lam⁻¹ * (B / 2) + lam ^ (-2 : ℝ) *
        ((1 / 8) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2) + (1 / 4) * (∫ y in (0 : ℝ)..B, H y))) =
      -(1 / 4) * lam ^ (-(3 : ℝ) / 2) * (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B) -
        lam ^ (-(3 : ℝ) / 2) *
          ((∫ y in (0 : ℝ)..B, Real.sin (μ * y) * Real.cos (μ * y) * I₁ y) - (-I₁ B / (4 * μ))) +
        (1 / 8) * lam ^ (-2 : ℝ) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((2 * μ) * y)) -
        (1 / 4) * lam ^ (-2 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y)) +
        (∫ y in (0 : ℝ)..B, (w y ^ 2 - P₂ y)) := by
    rw [h_int_w, h_int_P₂, h_int_u₁sq, h_int_u₁u₂, h_int_u₂sq, h_int_u₁u₃, h_rpow2, h_inv_sqrt]
    ring
  have habs5 (a b c d e : ℝ) : |a - b + c - d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
    calc |a - b + c - d + e| ≤ |a - b + c - d| + |e| := abs_add_le _ _
      _ ≤ |a - b + c| + |d| + |e| := by gcongr; exact abs_sub _ _
      _ ≤ |a - b| + |c| + |d| + |e| := by gcongr; exact abs_add_le _ _
      _ ≤ |a| + |b| + |c| + |d| + |e| := by gcongr; exact abs_sub _ _
  dsimp only [w, H]
  rw [hdiff]
  calc |-(1 / 4) * lam ^ (-(3 : ℝ) / 2) * (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B) -
          lam ^ (-(3 : ℝ) / 2) *
            ((∫ y in (0 : ℝ)..B, Real.sin (μ * y) * Real.cos (μ * y) * I₁ y) - (-I₁ B / (4 * μ))) +
          (1 / 8) * lam ^ (-2 : ℝ) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((2 * μ) * y)) -
          (1 / 4) * lam ^ (-2 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y)) +
          (∫ y in (0 : ℝ)..B, (w y ^ 2 - P₂ y))|
      ≤ |(1 / 4) * lam ^ (-(3 : ℝ) / 2) * (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B)| +
          |lam ^ (-(3 : ℝ) / 2) *
            ((∫ y in (0 : ℝ)..B, Real.sin (μ * y) * Real.cos (μ * y) * I₁ y) -
              (-I₁ B / (4 * μ)))| +
          |(1 / 8) * lam ^ (-2 : ℝ) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((2 * μ) * y))| +
          |(1 / 4) * lam ^ (-2 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y))| +
          |∫ y in (0 : ℝ)..B, (w y ^ 2 - P₂ y)| := by
        refine (habs5 _ _ _ _ _).trans_eq ?_
        congr 1; congr 1; congr 1; congr 1
        calc |-(1 / 4) * lam ^ (-(3 : ℝ) / 2) *
                (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B)|
            = |-(1 / 4 * lam ^ (-(3 : ℝ) / 2) *
                (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B))| := by
              congr 1; ring
          _ = |(1 / 4) * lam ^ (-(3 : ℝ) / 2) *
                (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B)| :=
              abs_neg _
    _ = (1 / 4) * lam ^ (-(3 : ℝ) / 2) * |Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B| +
          lam ^ (-(3 : ℝ) / 2) *
            |(∫ y in (0 : ℝ)..B, Real.sin (μ * y) * Real.cos (μ * y) * I₁ y) -
              (-I₁ B / (4 * μ))| +
          (1 / 8) * lam ^ (-2 : ℝ) * |∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((2 * μ) * y)| +
          (1 / 4) * lam ^ (-2 : ℝ) * |∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y)| +
          |∫ y in (0 : ℝ)..B, (w y ^ 2 - P₂ y)| := by
        refine congrArg₂ (· + ·)
          (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) rfl
        · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4),
            abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
        · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 8),
            abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
        · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4),
            abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
    _ ≤ (1 / 4) * lam ^ (-(3 : ℝ) / 2) * (Cb * lam⁻¹) +
          lam ^ (-(3 : ℝ) / 2) * (C₄ * lam⁻¹) +
          (1 / 8) * lam ^ (-2 : ℝ) * (K_I₁sq * μ⁻¹) +
          (1 / 4) * lam ^ (-2 : ℝ) * (K_H * μ⁻¹) +
          K_rem2 * lam ^ (-(5 : ℝ) / 2) := by
        gcongr
    _ = ((1 / 4) * Cb + C₄ + (1 / 8) * K_I₁sq + (1 / 4) * K_H + K_rem2) *
          lam ^ (-(5 : ℝ) / 2) := by
        calc _ = ((1 / 4) * Cb + C₄) * (lam ^ (-(3 : ℝ) / 2) * lam⁻¹) +
              ((1 / 8) * K_I₁sq + (1 / 4) * K_H) * (lam ^ (-2 : ℝ) * μ⁻¹) +
              K_rem2 * lam ^ (-(5 : ℝ) / 2) := by ring
          _ = ((1 / 4) * Cb + C₄ + (1 / 8) * K_I₁sq + (1 / 4) * K_H + K_rem2) *
                lam ^ (-(5 : ℝ) / 2) := by
              rw [← h_rpow52, ← h_rpow52']; ring
    _ ≤ C * lam ^ (-(5 : ℝ) / 2) := by
        gcongr
        dsimp only [C]
        linarith

/-- Asymptotic expansion of `λ² (∫_0^B v_λ(y)² dy)² / v'_λ(0)⁴` up to `O(λ^{-3/2})` when
`Q ∈ C⁴([0, B])` (`arXiv:2306.16137`, Section 4, line 388). -/
theorem exists_liouvilleMode_sq_integral_smooth_asymptotic {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQ4 : ContDiffOn ℝ 4 (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ},
      Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      let B : ℝ := liouvilleLength op
      let v : ℝ → ℝ := liouvilleMode op φ
      let v'₀ : ℝ := derivWithin v (Icc 0 B) 0
      |lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 2) ^ 2 / v'₀ ^ 4 -
        (B ^ 2 / 4 + lam⁻¹ * smoothAsymptoticShift op)| ≤ C * lam ^ (-(3 : ℝ) / 2) := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  set I₁ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
  set I₂ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s * I₁ s
  let J₂ : ℝ := (1 / 8) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2) +
    (1 / 4) * (∫ y in (0 : ℝ)..B, (-I₂ y + Q 0 + Q y))
  have hB : 0 < B := liouvilleLength_pos op
  obtain ⟨Cr, hCr, Λr, hΛr, hraw⟩ := exists_liouvilleMode_sq_integral_raw op hp2 hw2 hQ4
  let C : ℝ := B * Cr + (|J₂| + Cr) ^ 2 + 1
  refine ⟨C, by positivity, max Λr 1, by positivity, ?_⟩
  intro lam φ hlam hφ
  have hlam_ge1 : 1 ≤ lam := (le_max_right _ _).trans hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  set v : ℝ → ℝ := liouvilleMode op φ
  set v'₀ : ℝ := derivWithin v (Icc 0 B) 0
  have hv'₀_ne : v'₀ ≠ 0 :=
    derivWithin_liouvilleMode_zero_ne_zero (hp2.of_le (by norm_num)) hφ
  have hraw_bd := hraw ((le_max_left _ _).trans hlam) hφ
  let M : ℝ := lam⁻¹ * (B / 2) + lam ^ (-2 : ℝ) * J₂
  let E : ℝ := (∫ y in (0 : ℝ)..B, (v y / v'₀) ^ 2) - M
  have hE_bd : |E| ≤ Cr * lam ^ (-(5 : ℝ) / 2) := by
    simp only [] at hraw_bd
    exact hraw_bd
  have hE_bd2 : |E| ≤ Cr * lam ^ (-2 : ℝ) :=
    hE_bd.trans (mul_le_mul_of_nonneg_left (rpow_neg_five_halves_le_rpow_neg_two hlam_ge1) hCr.le)
  have hdiv_eq : lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 2) ^ 2 / v'₀ ^ 4 =
      lam ^ 2 * (∫ y in (0 : ℝ)..B, (v y / v'₀) ^ 2) ^ 2 := by
    have hint : ∫ y in (0 : ℝ)..B, (v y / v'₀) ^ 2 =
        (∫ y in (0 : ℝ)..B, v y ^ 2) / v'₀ ^ 2 := by
      simp_rw [div_pow, div_eq_inv_mul, intervalIntegral.integral_const_mul]
    rw [hint, div_pow, ← pow_mul]
    ring
  have hshift_eq : B * J₂ = smoothAsymptoticShift op := by
    rw [smoothAsymptoticShift_def]
    dsimp only [J₂, B, Q, I₁, I₂]
    ring
  have h_rpow32 : lam ^ 2 * lam ^ (-(7 : ℝ) / 2) = lam ^ (-(3 : ℝ) / 2) := by
    rw [rpow_neg_seven_halves_eq hlam_pos, rpow_neg_three_halves_eq hlam_pos,
      rpow_neg_two_eq hlam_pos]
    field_simp [hlam_pos.ne']
  have hsq_expand : (M + E) ^ 2 - (lam ^ (-2 : ℝ) * (B ^ 2 / 4) + lam ^ (-3 : ℝ) * (B * J₂)) =
      lam ^ (-3 : ℝ) * (J₂ ^ 2 * lam⁻¹) + 2 * M * E + E ^ 2 := by
    dsimp only [M]
    rw [rpow_neg_two_eq hlam_pos, rpow_neg_three_eq hlam_pos, rpow_neg_two_eq hlam_pos]
    ring
  have h_lam2_M : lam ^ 2 * (lam ^ (-2 : ℝ) * (B ^ 2 / 4) + lam ^ (-3 : ℝ) * (B * J₂)) =
      B ^ 2 / 4 + lam⁻¹ * smoothAsymptoticShift op := by
    rw [← hshift_eq, rpow_neg_three_eq hlam_pos, rpow_neg_two_eq hlam_pos]
    field_simp [hlam_pos.ne']
  have h1 : |2 * M * E| ≤
      B * Cr * lam ^ (-(7 : ℝ) / 2) + 2 * |J₂| * Cr * lam ^ (-(9 : ℝ) / 2) := by
    dsimp only [M]
    have hsplit : 2 * (lam⁻¹ * (B / 2) + lam ^ (-2 : ℝ) * J₂) * E =
        B * (lam⁻¹ * E) + 2 * J₂ * (lam ^ (-2 : ℝ) * E) := by ring
    rw [hsplit]
    calc |B * (lam⁻¹ * E) + 2 * J₂ * (lam ^ (-2 : ℝ) * E)|
        ≤ |B * (lam⁻¹ * E)| + |2 * J₂ * (lam ^ (-2 : ℝ) * E)| := abs_add_le _ _
      _ = B * lam⁻¹ * |E| + 2 * |J₂| * lam ^ (-2 : ℝ) * |E| := by
          congr 1
          · rw [abs_mul, abs_mul, abs_of_pos hB, abs_of_pos (inv_pos.mpr hlam_pos)]
            ring
          · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
              abs_of_nonneg (Real.rpow_nonneg hlam_pos.le (-2 : ℝ))]
            ring
      _ ≤ B * lam⁻¹ * (Cr * lam ^ (-(5 : ℝ) / 2)) +
            2 * |J₂| * lam ^ (-2 : ℝ) * (Cr * lam ^ (-(5 : ℝ) / 2)) := by
          gcongr
      _ = B * Cr * lam ^ (-(7 : ℝ) / 2) + 2 * |J₂| * Cr * lam ^ (-(9 : ℝ) / 2) := by
          have h92 : lam ^ (-(9 : ℝ) / 2) = lam ^ (-2 : ℝ) * lam ^ (-(5 : ℝ) / 2) := by
            rw [show (-(9 : ℝ) / 2) = (-2 : ℝ) + (-(5 : ℝ) / 2) by ring, Real.rpow_add hlam_pos]
          rw [h92, rpow_neg_seven_halves_eq hlam_pos, rpow_neg_five_halves_eq hlam_pos,
            rpow_neg_three_halves_eq hlam_pos, rpow_neg_two_eq hlam_pos]
          ring
  have h2 : |E ^ 2| ≤ Cr ^ 2 * lam ^ (-4 : ℝ) := by
    rw [abs_pow]
    calc |E| ^ 2 ≤ (Cr * lam ^ (-2 : ℝ)) ^ 2 := by gcongr
      _ = Cr ^ 2 * (lam ^ (-2 : ℝ) * lam ^ (-2 : ℝ)) := by ring
      _ = Cr ^ 2 * lam ^ (-4 : ℝ) := by
          rw [show (-4 : ℝ) = (-2 : ℝ) + (-2 : ℝ) by ring, Real.rpow_add hlam_pos]
  have h3 : |lam ^ (-3 : ℝ) * (J₂ ^ 2 * lam⁻¹)| ≤ J₂ ^ 2 * lam ^ (-4 : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _),
      abs_of_nonneg (sq_nonneg _), abs_of_pos (inv_pos.mpr hlam_pos)]
    have h4 : lam ^ (-3 : ℝ) * lam⁻¹ = lam ^ (-4 : ℝ) := by
      rw [show (-4 : ℝ) = (-3 : ℝ) + (-1 : ℝ) by ring, Real.rpow_add hlam_pos, Real.rpow_neg_one]
    calc lam ^ (-3 : ℝ) * (J₂ ^ 2 * lam⁻¹) = J₂ ^ 2 * (lam ^ (-3 : ℝ) * lam⁻¹) := by ring
      _ = J₂ ^ 2 * lam ^ (-4 : ℝ) := by rw [h4]
      _ ≤ J₂ ^ 2 * lam ^ (-4 : ℝ) := le_rfl
  dsimp only
  rw [hdiv_eq, ← h_lam2_M, ← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hlam_pos),
    show ∫ y in (0 : ℝ)..B, (v y / v'₀) ^ 2 = M + E by dsimp only [E]; ring, hsq_expand]
  have h_tot : |lam ^ (-3 : ℝ) * (J₂ ^ 2 * lam⁻¹) + 2 * M * E + E ^ 2| ≤
      (B * Cr + (|J₂| + Cr) ^ 2) * lam ^ (-(7 : ℝ) / 2) := by
    calc |lam ^ (-3 : ℝ) * (J₂ ^ 2 * lam⁻¹) + 2 * M * E + E ^ 2|
        ≤ |lam ^ (-3 : ℝ) * (J₂ ^ 2 * lam⁻¹) + 2 * M * E| + |E ^ 2| := abs_add_le _ _
      _ ≤ |lam ^ (-3 : ℝ) * (J₂ ^ 2 * lam⁻¹)| + |2 * M * E| + |E ^ 2| := by
          gcongr; exact abs_add_le _ _
      _ ≤ J₂ ^ 2 * lam ^ (-4 : ℝ) +
            (B * Cr * lam ^ (-(7 : ℝ) / 2) + 2 * |J₂| * Cr * lam ^ (-(9 : ℝ) / 2)) +
            Cr ^ 2 * lam ^ (-4 : ℝ) := by linarith
      _ ≤ J₂ ^ 2 * lam ^ (-(7 : ℝ) / 2) +
            (B * Cr * lam ^ (-(7 : ℝ) / 2) + 2 * |J₂| * Cr * lam ^ (-(7 : ℝ) / 2)) +
            Cr ^ 2 * lam ^ (-(7 : ℝ) / 2) := by
          have h4_le : lam ^ (-4 : ℝ) ≤ lam ^ (-(7 : ℝ) / 2) := by
            rw [show (-4 : ℝ) = (-2 : ℝ) + (-2 : ℝ) by ring, Real.rpow_add hlam_pos]
            exact (mul_le_mul_of_nonneg_left (rpow_neg_two_le_rpow_neg_three_halves hlam_ge1)
              (Real.rpow_nonneg hlam_pos.le _)).trans_eq (rpow_neg_seven_halves_eq hlam_pos).symm
          have h92_le : lam ^ (-(9 : ℝ) / 2) ≤ lam ^ (-(7 : ℝ) / 2) := by
            rw [show (-(9 : ℝ) / 2) = (-(7 : ℝ) / 2) + (-1 : ℝ) by ring, Real.rpow_add hlam_pos,
              Real.rpow_neg_one]
            exact mul_le_of_le_one_right (Real.rpow_nonneg hlam_pos.le _)
              (inv_le_one_of_one_le₀ hlam_ge1)
          gcongr
      _ = (B * Cr + (|J₂| + Cr) ^ 2) * lam ^ (-(7 : ℝ) / 2) := by
          rw [← sq_abs J₂]
          ring
  calc lam ^ 2 * |lam ^ (-3 : ℝ) * (J₂ ^ 2 * lam⁻¹) + 2 * M * E + E ^ 2|
      ≤ lam ^ 2 * ((B * Cr + (|J₂| + Cr) ^ 2) * lam ^ (-(7 : ℝ) / 2)) := by gcongr
    _ = (B * Cr + (|J₂| + Cr) ^ 2) * (lam ^ 2 * lam ^ (-(7 : ℝ) / 2)) := by ring
    _ = (B * Cr + (|J₂| + Cr) ^ 2) * lam ^ (-(3 : ℝ) / 2) := by rw [h_rpow32]
    _ ≤ C * lam ^ (-(3 : ℝ) / 2) := by
        gcongr
        dsimp only [C]
        linarith

end SmoothNormAndLocCoeffAsymptotics

end Papers.arxiv_2306_16137

end
