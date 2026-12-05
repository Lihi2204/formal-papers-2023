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

public import Papers.arxiv_2306_16137.AsymptoticSmoothOscillatory

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp `O(λ^{-3/2})` Asymptotic Localization Bounds for Smooth Potentials

Formalizes the `L⁴` norm asymptotic expansion, cancellation of proportional `O(λ⁻¹)` norm shifts
in the ratio `2B / 3`, and Theorem 2, Part 3 (`O(λ^{-3/2})` localization bounds when
`Q ∈ C⁴([0, B])`) of `arXiv:2306.16137`.

## Main declarations

* `exists_liouvilleMode_pow_four_integral_smooth_asymptotic`: `O(λ^{-3/2})` asymptotic expansion of
  `λ² ‖v_λ‖₄⁴ / v'_λ(0)⁴`.
* `liouvilleMode_locCoeff_smooth_asymptotic`, `smooth_asymptotic_locCoeff_bounds`,
  `smooth_asymptotic_locCoeff_bounds_of_ac_bv_deriv`,
  `smooth_asymptotic_locCoeff_bounds_of_isWeakEigenpair`, `isBigO_locCoeff_excess_smooth`:
  Theorem 2, Part 3 (`thm:asymptotic` for smooth potentials) and `Asymptotics.IsBigO` corollaries.

## Source correspondence

Formalizes `main.tex` (`arXiv:2306.16137`), lines 130–134 and
348–402 (`thm:asymptotic`, Part 3).

## Formalization Notes

In `main.tex` lines 349, 392, and 400, the nested integral `I₂(y)` inside `s` is printed with a
`+` sign instead of `-I₂(y)`. Because `s` cancels identically in the ratio `2B / 3`, the
`O(λ^{-3/2})` bounds on `α(φ_λ)` are unaffected.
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

private lemma abs_sub_add7_le (a b c d e f g : ℝ) :
    |a - b - c - d - e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  calc |a - b - c - d - e + f + g|
      ≤ |a - b - c - d - e + f| + |g| := abs_add_le _ _
    _ ≤ |a - b - c - d - e| + |f| + |g| := by gcongr; exact abs_add_le _ _
    _ ≤ |a - b - c - d| + |e| + |f| + |g| := by gcongr; exact abs_sub _ _
    _ ≤ |a - b - c| + |d| + |e| + |f| + |g| := by gcongr; exact abs_sub _ _
    _ ≤ |a - b| + |c| + |d| + |e| + |f| + |g| := by gcongr; exact abs_sub _ _
    _ ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by gcongr; exact abs_sub _ _

private lemma p4_rem_pointwise_bound {lam C₃ KA Kw M₂ M₃ wy uy1 uy2 uy3 : ℝ}
    (hlam_ge1 : 1 ≤ lam) (hC₃ : 0 < C₃) (hM₂ : 0 ≤ M₂) (hKA : 0 ≤ KA) (hKw : 0 ≤ Kw)
    (hR3 : |wy - (uy1 + (uy2 + uy3))| ≤ C₃ * lam ^ (-2 : ℝ))
    (hu1 : |uy1| ≤ lam ^ (-(1 : ℝ) / 2))
    (hu2 : |uy2| ≤ M₂ * lam⁻¹)
    (hu3 : |uy3| ≤ M₃ * lam ^ (-(3 : ℝ) / 2))
    (hV : |uy2 + uy3| ≤ (M₂ + M₃) * lam⁻¹)
    (hA : |uy1 + (uy2 + uy3)| ≤ KA * lam ^ (-(1 : ℝ) / 2))
    (hw : |wy| ≤ Kw * lam ^ (-(1 : ℝ) / 2)) :
    |wy ^ 4 - (uy1 ^ 4 + 4 * uy1 ^ 3 * uy2 + 6 * uy1 ^ 2 * uy2 ^ 2 + 4 * uy1 ^ 3 * uy3)| ≤
      (C₃ * (Kw + KA) * (Kw ^ 2 + KA ^ 2) +
        6 * (2 * M₂ * M₃ + M₃ ^ 2) + 4 * (M₂ + M₃) ^ 3 + (M₂ + M₃) ^ 4) *
        lam ^ (-(7 : ℝ) / 2) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  let V : ℝ := uy2 + uy3
  let A : ℝ := uy1 + V
  let R₃ : ℝ := wy - A
  have hsplit : wy ^ 4 -
      (uy1 ^ 4 + 4 * uy1 ^ 3 * uy2 + 6 * uy1 ^ 2 * uy2 ^ 2 + 4 * uy1 ^ 3 * uy3) =
      R₃ * (wy + A) * (wy ^ 2 + A ^ 2) +
      6 * uy1 ^ 2 * (2 * uy2 * uy3 + uy3 ^ 2) +
      4 * uy1 * V ^ 3 + V ^ 4 := by
    dsimp only [R₃, A, V]; ring
  rw [hsplit]
  have h1 : |R₃ * (wy + A) * (wy ^ 2 + A ^ 2)| ≤
      C₃ * (Kw + KA) * (Kw ^ 2 + KA ^ 2) * lam ^ (-(7 : ℝ) / 2) := by
    rw [abs_mul, abs_mul]
    have hsq : |wy ^ 2 + A ^ 2| ≤ (Kw ^ 2 + KA ^ 2) * lam⁻¹ := by
      calc |wy ^ 2 + A ^ 2| ≤ |wy ^ 2| + |A ^ 2| := abs_add_le _ _
        _ = |wy| ^ 2 + |A| ^ 2 := by rw [abs_pow, abs_pow]
        _ ≤ (Kw * lam ^ (-(1 : ℝ) / 2)) ^ 2 + (KA * lam ^ (-(1 : ℝ) / 2)) ^ 2 := by gcongr
        _ = (Kw ^ 2 + KA ^ 2) * (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) := by ring
        _ = (Kw ^ 2 + KA ^ 2) * lam⁻¹ := by rw [rpow_neg_half_sq hlam_pos]
    calc |R₃| * |wy + A| * |wy ^ 2 + A ^ 2|
        ≤ (C₃ * lam ^ (-2 : ℝ)) * ((Kw + KA) * lam ^ (-(1 : ℝ) / 2)) *
            ((Kw ^ 2 + KA ^ 2) * lam⁻¹) := by
          gcongr
          calc |wy + A| ≤ |wy| + |A| := abs_add_le _ _
            _ ≤ Kw * lam ^ (-(1 : ℝ) / 2) + KA * lam ^ (-(1 : ℝ) / 2) := add_le_add hw hA
            _ = (Kw + KA) * lam ^ (-(1 : ℝ) / 2) := by ring
      _ = C₃ * (Kw + KA) * (Kw ^ 2 + KA ^ 2) *
            (lam ^ (-2 : ℝ) * (lam⁻¹ * lam ^ (-(1 : ℝ) / 2))) := by ring
      _ = C₃ * (Kw + KA) * (Kw ^ 2 + KA ^ 2) * lam ^ (-(7 : ℝ) / 2) := by
          rw [← rpow_neg_three_halves_eq hlam_pos, ← rpow_neg_seven_halves_eq hlam_pos]
  have h2 : |6 * uy1 ^ 2 * (2 * uy2 * uy3 + uy3 ^ 2)| ≤
      6 * (2 * M₂ * M₃ + M₃ ^ 2) * lam ^ (-(7 : ℝ) / 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_pow]
    have hmid : |2 * uy2 * uy3 + uy3 ^ 2| ≤ (2 * M₂ * M₃ + M₃ ^ 2) * lam ^ (-(5 : ℝ) / 2) := by
      calc |2 * uy2 * uy3 + uy3 ^ 2|
          ≤ |2 * uy2 * uy3| + |uy3 ^ 2| := abs_add_le _ _
        _ = 2 * |uy2| * |uy3| + |uy3| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
        _ ≤ 2 * (M₂ * lam⁻¹) * (M₃ * lam ^ (-(3 : ℝ) / 2)) +
              (M₃ * lam ^ (-(3 : ℝ) / 2)) ^ 2 := by gcongr
        _ = 2 * M₂ * M₃ * (lam⁻¹ * lam ^ (-(3 : ℝ) / 2)) +
              M₃ ^ 2 * (lam ^ (-(3 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2)) := by ring
        _ ≤ 2 * M₂ * M₃ * lam ^ (-(5 : ℝ) / 2) + M₃ ^ 2 * lam ^ (-(5 : ℝ) / 2) := by
            have ha : lam⁻¹ * lam ^ (-(3 : ℝ) / 2) = lam ^ (-(5 : ℝ) / 2) := by
              rw [rpow_neg_three_halves_eq hlam_pos, rpow_neg_five_halves_eq hlam_pos,
                rpow_neg_two_eq hlam_pos]; ring
            have hb : lam ^ (-(3 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2) ≤ lam ^ (-(5 : ℝ) / 2) := by
              rw [rpow_neg_three_halves_eq hlam_pos, rpow_neg_five_halves_eq hlam_pos,
                rpow_neg_two_eq hlam_pos]
              calc lam⁻¹ * lam ^ (-(1 : ℝ) / 2) * (lam⁻¹ * lam ^ (-(1 : ℝ) / 2))
                  = (lam⁻¹ * lam⁻¹) * (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) := by ring
                _ = lam⁻¹ * lam⁻¹ * lam⁻¹ := by rw [rpow_neg_half_sq hlam_pos]
                _ ≤ lam⁻¹ * lam⁻¹ * lam ^ (-(1 : ℝ) / 2) := by
                    gcongr; exact inv_le_rpow_neg_half hlam_ge1
            rw [ha]
            gcongr
        _ = (2 * M₂ * M₃ + M₃ ^ 2) * lam ^ (-(5 : ℝ) / 2) := by ring
    calc 6 * |uy1| ^ 2 * |2 * uy2 * uy3 + uy3 ^ 2|
        ≤ 6 * (lam ^ (-(1 : ℝ) / 2)) ^ 2 * ((2 * M₂ * M₃ + M₃ ^ 2) * lam ^ (-(5 : ℝ) / 2)) := by
          gcongr
      _ = 6 * (2 * M₂ * M₃ + M₃ ^ 2) *
            ((lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) * lam ^ (-(5 : ℝ) / 2)) := by ring
      _ = 6 * (2 * M₂ * M₃ + M₃ ^ 2) * lam ^ (-(7 : ℝ) / 2) := by
          rw [rpow_neg_half_sq hlam_pos, rpow_neg_five_halves_eq hlam_pos,
            rpow_neg_seven_halves_eq hlam_pos, rpow_neg_three_halves_eq hlam_pos,
            rpow_neg_two_eq hlam_pos]
          ring
  have h3 : |4 * uy1 * V ^ 3| ≤ 4 * (M₂ + M₃) ^ 3 * lam ^ (-(7 : ℝ) / 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_pow]
    calc 4 * |uy1| * |V| ^ 3
        ≤ 4 * lam ^ (-(1 : ℝ) / 2) * ((M₂ + M₃) * lam⁻¹) ^ 3 := by gcongr
      _ = 4 * (M₂ + M₃) ^ 3 * ((lam⁻¹ * lam⁻¹) * (lam⁻¹ * lam ^ (-(1 : ℝ) / 2))) := by ring
      _ = 4 * (M₂ + M₃) ^ 3 * lam ^ (-(7 : ℝ) / 2) := by
          rw [← rpow_neg_two_eq hlam_pos, ← rpow_neg_three_halves_eq hlam_pos,
            ← rpow_neg_seven_halves_eq hlam_pos]
  have h4 : |V ^ 4| ≤ (M₂ + M₃) ^ 4 * lam ^ (-(7 : ℝ) / 2) := by
    rw [abs_pow]
    calc |V| ^ 4 ≤ ((M₂ + M₃) * lam⁻¹) ^ 4 := by gcongr
      _ = (M₂ + M₃) ^ 4 * ((lam⁻¹ * lam⁻¹) * (lam⁻¹ * lam⁻¹)) := by ring
      _ ≤ (M₂ + M₃) ^ 4 * ((lam⁻¹ * lam⁻¹) * (lam⁻¹ * lam ^ (-(1 : ℝ) / 2))) := by
          gcongr; exact inv_le_rpow_neg_half hlam_ge1
      _ = (M₂ + M₃) ^ 4 * lam ^ (-(7 : ℝ) / 2) := by
          rw [← rpow_neg_two_eq hlam_pos, ← rpow_neg_three_halves_eq hlam_pos,
            ← rpow_neg_seven_halves_eq hlam_pos]
  calc |R₃ * (wy + A) * (wy ^ 2 + A ^ 2) +
          6 * uy1 ^ 2 * (2 * uy2 * uy3 + uy3 ^ 2) + 4 * uy1 * V ^ 3 + V ^ 4|
      ≤ |R₃ * (wy + A) * (wy ^ 2 + A ^ 2) +
          6 * uy1 ^ 2 * (2 * uy2 * uy3 + uy3 ^ 2) + 4 * uy1 * V ^ 3| + |V ^ 4| := abs_add_le _ _
    _ ≤ |R₃ * (wy + A) * (wy ^ 2 + A ^ 2) +
          6 * uy1 ^ 2 * (2 * uy2 * uy3 + uy3 ^ 2)| + |4 * uy1 * V ^ 3| + |V ^ 4| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |R₃ * (wy + A) * (wy ^ 2 + A ^ 2)| +
          |6 * uy1 ^ 2 * (2 * uy2 * uy3 + uy3 ^ 2)| + |4 * uy1 * V ^ 3| + |V ^ 4| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

end Helpers

section SmoothNormAndLocCoeffAsymptotics

/-- Asymptotic expansion of `λ² (∫_0^B v_λ(y)⁴ dy) / v'_λ(0)⁴` up to `O(λ^{-3/2})` when
`Q ∈ C⁴([0, B])` (`arXiv:2306.16137`, Section 4, line 392). -/
theorem exists_liouvilleMode_pow_four_integral_smooth_asymptotic {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQ4 : ContDiffOn ℝ 4 (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ},
      Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      let B : ℝ := liouvilleLength op
      let v : ℝ → ℝ := liouvilleMode op φ
      let v'₀ : ℝ := derivWithin v (Icc 0 B) 0
      |lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 4) / v'₀ ^ 4 -
        (3 * B / 8 + lam⁻¹ * ((3 / (2 * B)) * smoothAsymptoticShift op))| ≤
        C * lam ^ (-(3 : ℝ) / 2) := by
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
  obtain ⟨C₅, hC₅, Λ₅, hΛ₅, hosc_s3c⟩ :=
    exists_integral_sin_cubed_cos_mul_primitive_asymptotic op hp2 hw2 hQ4
  let M₁ : ℝ := supNormOn 0 B I₁
  let MH : ℝ := supNormOn 0 B H
  have hM₁_nn : 0 ≤ M₁ := supNormOn_nonneg hB.le hI₁1.continuousOn
  have hMH_nn : 0 ≤ MH := supNormOn_nonneg hB.le hH1.continuousOn
  let M₂ : ℝ := (1 / 2) * M₁
  let M₃ : ℝ := (1 / 4) * MH
  let KA : ℝ := 1 + M₂ + M₃
  let Kw : ℝ := KA + C₃
  let K_rem4 : ℝ := B * (C₃ * (Kw + KA) * (Kw ^ 2 + KA ^ 2) +
    6 * (2 * M₂ * M₃ + M₃ ^ 2) + 4 * (M₂ + M₃) ^ 3 + (M₂ + M₃) ^ 4)
  let K_I₁sq : ℝ := |I₁ 0 ^ 2| + (eVariationOn (fun y ↦ I₁ y ^ 2) (Icc 0 B)).toReal
  let K_H : ℝ := |H 0| + (eVariationOn H (Icc 0 B)).toReal
  have hKI₁sq_nn : 0 ≤ K_I₁sq := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hKH_nn : 0 ≤ K_H := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  let C : ℝ := (9 / 32) * Cb + 2 * C₅ + (3 / 32) * K_I₁sq + (9 / 16) * K_H + K_rem4 + 1
  let Λ₀ : ℝ := max (max Λ₃ Λb) (max Λ₅ 1)
  refine ⟨C, by positivity, Λ₀, by positivity, ?_⟩
  intro lam φ hlam hφ
  have hlam3 : Λ₃ ≤ lam := ((le_max_left _ _).trans (le_max_left _ _)).trans hlam
  have hlamB : Λb ≤ lam := ((le_max_right _ _).trans (le_max_left _ _)).trans hlam
  have hlam5 : Λ₅ ≤ lam := ((le_max_left _ _).trans (le_max_right _ _)).trans hlam
  have hlam_ge1 : 1 ≤ lam := ((le_max_right _ _).trans (le_max_right _ _)).trans hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  have hμ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have h2μ_ne : 2 * Real.sqrt lam ≠ 0 := (mul_pos two_pos hμ_pos).ne'
  have h4μ_ne : 4 * Real.sqrt lam ≠ 0 := (mul_pos (by norm_num) hμ_pos).ne'
  set μ : ℝ := Real.sqrt lam
  set v : ℝ → ℝ := liouvilleMode op φ
  set v'₀ : ℝ := derivWithin v (Icc 0 B) 0
  have hv_cont : ContinuousOn v (Icc 0 B) := (hφ.liouvilleMode hp2 hw2).1.continuousOn
  set w : ℝ → ℝ := fun y ↦ v y / v'₀
  have hw_cont : ContinuousOn w (Icc 0 B) := hv_cont.div_const v'₀
  let u₁ : ℝ → ℝ := fun y ↦ lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y)
  let u₂ : ℝ → ℝ := fun y ↦ -(1 / (2 * lam)) * Real.cos (μ * y) * I₁ y
  let u₃ : ℝ → ℝ := fun y ↦ (1 / (4 * lam ^ ((3 : ℝ) / 2))) * Real.sin (μ * y) * H y
  let V : ℝ → ℝ := fun y ↦ u₂ y + u₃ y
  let A : ℝ → ℝ := fun y ↦ u₁ y + V y
  let R₃ : ℝ → ℝ := fun y ↦ w y - A y
  have hR₃_bd : ∀ y ∈ Icc 0 B, |R₃ y| ≤ C₃ * lam ^ (-2 : ℝ) := fun y hy ↦ by
    have hm := hmode hlam3 hφ y hy
    dsimp only [R₃, A, V, u₁, u₂, u₃, H, w, μ]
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
  have hV_bd : ∀ y ∈ Icc 0 B, |V y| ≤ (M₂ + M₃) * lam⁻¹ := fun y hy ↦ by
    have h3 : lam ^ (-(3 : ℝ) / 2) ≤ lam⁻¹ := by
      rw [rpow_neg_three_halves_eq hlam_pos]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hlam_pos.le) (rpow_neg_half_le_one hlam_ge1)
    calc |V y| ≤ |u₂ y| + |u₃ y| := abs_add_le _ _
      _ ≤ M₂ * lam⁻¹ + M₃ * lam ^ (-(3 : ℝ) / 2) := add_le_add (hu₂_bd y hy) (hu₃_bd y hy)
      _ ≤ M₂ * lam⁻¹ + M₃ * lam⁻¹ := by gcongr
      _ = (M₂ + M₃) * lam⁻¹ := by ring
  have hA_bd : ∀ y ∈ Icc 0 B, |A y| ≤ KA * lam ^ (-(1 : ℝ) / 2) := fun y hy ↦ by
    calc |A y| ≤ |u₁ y| + |V y| := abs_add_le _ _
      _ ≤ lam ^ (-(1 : ℝ) / 2) + (M₂ + M₃) * lam⁻¹ := add_le_add (hu₁_bd y hy) (hV_bd y hy)
      _ ≤ lam ^ (-(1 : ℝ) / 2) + (M₂ + M₃) * lam ^ (-(1 : ℝ) / 2) := by
          gcongr; exact inv_le_rpow_neg_half hlam_ge1
      _ = KA * lam ^ (-(1 : ℝ) / 2) := by dsimp only [KA]; ring
  have hw_bd : ∀ y ∈ Icc 0 B, |w y| ≤ Kw * lam ^ (-(1 : ℝ) / 2) := fun y hy ↦ by
    have h1 : lam ^ (-2 : ℝ) ≤ lam ^ (-(1 : ℝ) / 2) :=
      (rpow_neg_two_le_rpow_neg_three_halves hlam_ge1).trans
        (by rw [rpow_neg_three_halves_eq hlam_pos]
            exact mul_le_of_le_one_left (Real.rpow_nonneg hlam_pos.le _)
              (inv_le_one_of_one_le₀ hlam_ge1))
    calc |w y| = |A y + R₃ y| := by dsimp only [R₃]; ring_nf
      _ ≤ |A y| + |R₃ y| := abs_add_le _ _
      _ ≤ KA * lam ^ (-(1 : ℝ) / 2) + C₃ * lam ^ (-2 : ℝ) := add_le_add (hA_bd y hy) (hR₃_bd y hy)
      _ ≤ KA * lam ^ (-(1 : ℝ) / 2) + C₃ * lam ^ (-(1 : ℝ) / 2) := by gcongr
      _ = Kw * lam ^ (-(1 : ℝ) / 2) := by dsimp only [Kw]; ring
  let P₄ : ℝ → ℝ := fun y ↦
    u₁ y ^ 4 + 4 * u₁ y ^ 3 * u₂ y + 6 * u₁ y ^ 2 * u₂ y ^ 2 + 4 * u₁ y ^ 3 * u₃ y
  have hP₄_rem : ∀ y ∈ Icc 0 B,
      |w y ^ 4 - P₄ y| ≤
        (C₃ * (Kw + KA) * (Kw ^ 2 + KA ^ 2) +
          6 * (2 * M₂ * M₃ + M₃ ^ 2) + 4 * (M₂ + M₃) ^ 3 + (M₂ + M₃) ^ 4) *
          lam ^ (-(7 : ℝ) / 2) := fun y hy ↦
    p4_rem_pointwise_bound hlam_ge1 hC₃ (by positivity) (by positivity) (by positivity)
      (hR₃_bd y hy) (hu₁_bd y hy) (hu₂_bd y hy) (hu₃_bd y hy) (hV_bd y hy) (hA_bd y hy)
      (hw_bd y hy)
  have hu₁_cont : ContinuousOn u₁ (Icc 0 B) := continuousOn_const.mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hu₂_cont : ContinuousOn u₂ (Icc 0 B) := (continuousOn_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).mul
    hI₁1.continuousOn
  have hu₃_cont : ContinuousOn u₃ (Icc 0 B) := (continuousOn_const.mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mul
    hH1.continuousOn
  have hP₄_cont : ContinuousOn P₄ (Icc 0 B) :=
    (((hu₁_cont.pow 4).add ((continuousOn_const.mul (hu₁_cont.pow 3)).mul hu₂_cont)).add
      ((continuousOn_const.mul (hu₁_cont.pow 2)).mul (hu₂_cont.pow 2))).add
      ((continuousOn_const.mul (hu₁_cont.pow 3)).mul hu₃_cont)
  have hint_P₄_rem : |∫ y in (0 : ℝ)..B, (w y ^ 4 - P₄ y)| ≤ K_rem4 * lam ^ (-(7 : ℝ) / 2) := by
    have h1 := abs_intervalIntegral_le_mul_of_le_const hB.le
      (((hw_cont.pow 4).sub hP₄_cont).intervalIntegrable_of_Icc hB.le) hP₄_rem
    rw [sub_zero] at h1
    calc |∫ y in (0 : ℝ)..B, (w y ^ 4 - P₄ y)|
        ≤ (C₃ * (Kw + KA) * (Kw ^ 2 + KA ^ 2) +
            6 * (2 * M₂ * M₃ + M₃ ^ 2) + 4 * (M₂ + M₃) ^ 3 + (M₂ + M₃) ^ 4) *
            lam ^ (-(7 : ℝ) / 2) * B := h1
      _ = K_rem4 * lam ^ (-(7 : ℝ) / 2) := by dsimp only [K_rem4]; ring
  -- Integrate each term of P₄
  have hi_u₁4 : IntervalIntegrable (fun y ↦ u₁ y ^ 4) volume 0 B :=
    (hu₁_cont.pow 4).intervalIntegrable_of_Icc hB.le
  have hi_u₁3u₂ : IntervalIntegrable (fun y ↦ 4 * u₁ y ^ 3 * u₂ y) volume 0 B :=
    ((continuousOn_const.mul (hu₁_cont.pow 3)).mul hu₂_cont).intervalIntegrable_of_Icc hB.le
  have hi_u₁2u₂2 : IntervalIntegrable (fun y ↦ 6 * u₁ y ^ 2 * u₂ y ^ 2) volume 0 B :=
    ((continuousOn_const.mul (hu₁_cont.pow 2)).mul (hu₂_cont.pow 2)).intervalIntegrable_of_Icc
      hB.le
  have hi_u₁3u₃ : IntervalIntegrable (fun y ↦ 4 * u₁ y ^ 3 * u₃ y) volume 0 B :=
    ((continuousOn_const.mul (hu₁_cont.pow 3)).mul hu₃_cont).intervalIntegrable_of_Icc hB.le
  have h_int_u₁4 : ∫ y in (0 : ℝ)..B, u₁ y ^ 4 =
      lam ^ (-2 : ℝ) * (3 * B / 8) +
        lam ^ (-(5 : ℝ) / 2) * ((Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / 32) := by
    have hcongr : ∫ y in (0 : ℝ)..B, u₁ y ^ 4 =
        lam ^ (-2 : ℝ) * ∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 4 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [u₁]
      rw [mul_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hlam_pos.le]
      norm_num
    rw [hcongr, integral_sin_pow_four hμ_pos.ne', rpow_neg_five_halves_eq hlam_pos,
      rpow_neg_half_eq_inv_sqrt hlam_pos]
    ring
  have h_int_u₁3u₂ : ∫ y in (0 : ℝ)..B, 4 * u₁ y ^ 3 * u₂ y =
      -2 * lam ^ (-(5 : ℝ) / 2) *
        ∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [u₁, u₂]
    have h1 : (lam ^ (-(1 : ℝ) / 2)) ^ 3 * lam⁻¹ = lam ^ (-(5 : ℝ) / 2) := by
      rw [rpow_neg_five_halves_eq hlam_pos, rpow_neg_two_eq hlam_pos, ← rpow_neg_half_sq hlam_pos]
      ring
    calc 4 * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y)) ^ 3 *
          (-(1 / (2 * lam)) * Real.cos (μ * y) * I₁ y)
        = -2 * ((lam ^ (-(1 : ℝ) / 2)) ^ 3 * lam⁻¹) *
            (Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y) := by
          field_simp [hlam_pos.ne']
          ring
      _ = -2 * lam ^ (-(5 : ℝ) / 2) *
            (Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y) := by rw [h1]
  have h_int_u₁2u₂2 : ∫ y in (0 : ℝ)..B, 6 * u₁ y ^ 2 * u₂ y ^ 2 =
      (3 / 16) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2) -
        (3 / 16) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((4 * μ) * y)) := by
    have hi_a : IntervalIntegrable (fun y ↦ (1 / 8 : ℝ) * I₁ y ^ 2) volume 0 B :=
      ((hI₁1.continuousOn.pow 2).const_mul _).intervalIntegrable_of_Icc hB.le
    have hi_b : IntervalIntegrable (fun y ↦ (1 / 8 : ℝ) * (I₁ y ^ 2 * Real.cos ((4 * μ) * y)))
        volume 0 B :=
      (((hI₁1.continuousOn.pow 2).mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn).const_mul _).intervalIntegrable_of_Icc
        hB.le
    have hcongr : ∫ y in (0 : ℝ)..B, 6 * u₁ y ^ 2 * u₂ y ^ 2 =
        (3 / 2) * lam ^ (-3 : ℝ) *
          ∫ y in (0 : ℝ)..B,
            ((1 / 8 : ℝ) * I₁ y ^ 2 - (1 / 8 : ℝ) * (I₁ y ^ 2 * Real.cos ((4 * μ) * y))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [u₁, u₂]
      have hsc := sin_sq_mul_cos_sq_eq (μ * y)
      rw [show 4 * (μ * y) = (4 * μ) * y by ring] at hsc
      have hl : 6 * (lam ^ (-(1 : ℝ) / 2)) ^ 2 * (1 / (2 * lam)) ^ 2 =
          (3 / 2) * lam ^ (-3 : ℝ) := by
        rw [rpow_neg_three_eq hlam_pos, rpow_neg_two_eq hlam_pos, sq, rpow_neg_half_sq hlam_pos]
        ring
      calc 6 * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y)) ^ 2 *
            (-(1 / (2 * lam)) * Real.cos (μ * y) * I₁ y) ^ 2
          = (6 * (lam ^ (-(1 : ℝ) / 2)) ^ 2 * (1 / (2 * lam)) ^ 2) *
              (Real.sin (μ * y) ^ 2 * Real.cos (μ * y) ^ 2 * I₁ y ^ 2) := by ring
        _ = (3 / 2) * lam ^ (-3 : ℝ) * ((1 / 8 - (1 / 8) * Real.cos ((4 * μ) * y)) * I₁ y ^ 2) := by
            rw [hl, hsc]
        _ = (3 / 2) * lam ^ (-3 : ℝ) *
              ((1 / 8 : ℝ) * I₁ y ^ 2 - (1 / 8 : ℝ) * (I₁ y ^ 2 * Real.cos ((4 * μ) * y))) := by
            ring
    rw [hcongr, intervalIntegral.integral_sub hi_a hi_b, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have h_int_u₁3u₃ : ∫ y in (0 : ℝ)..B, 4 * u₁ y ^ 3 * u₃ y =
      (3 / 8) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, H y) -
        (1 / 2) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y)) +
        (1 / 8) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((4 * μ) * y)) := by
    have hi_a : IntervalIntegrable (fun y ↦ (3 / 8 : ℝ) * H y) volume 0 B :=
      (hH1.continuousOn.const_mul _).intervalIntegrable_of_Icc hB.le
    have hi_b : IntervalIntegrable (fun y ↦ (1 / 2 : ℝ) * (H y * Real.cos ((2 * μ) * y)))
        volume 0 B :=
      ((hH1.continuousOn.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn).const_mul _).intervalIntegrable_of_Icc
        hB.le
    have hi_c : IntervalIntegrable (fun y ↦ (1 / 8 : ℝ) * (H y * Real.cos ((4 * μ) * y)))
        volume 0 B :=
      ((hH1.continuousOn.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn).const_mul _).intervalIntegrable_of_Icc
        hB.le
    have hcongr : ∫ y in (0 : ℝ)..B, 4 * u₁ y ^ 3 * u₃ y =
        lam ^ (-3 : ℝ) *
          ∫ y in (0 : ℝ)..B,
            ((3 / 8 : ℝ) * H y - (1 / 2 : ℝ) * (H y * Real.cos ((2 * μ) * y)) +
              (1 / 8 : ℝ) * (H y * Real.cos ((4 * μ) * y))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [u₁, u₃]
      have hs4 := sin_pow_four_eq (μ * y)
      rw [show 2 * (μ * y) = (2 * μ) * y by ring, show 4 * (μ * y) = (4 * μ) * y by ring] at hs4
      have hl : 4 * (lam ^ (-(1 : ℝ) / 2)) ^ 3 * (1 / (4 * lam ^ ((3 : ℝ) / 2))) =
          lam ^ (-3 : ℝ) := by
        have h32 : lam ^ ((3 : ℝ) / 2) = lam * lam ^ ((1 : ℝ) / 2) := by
          rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 from by norm_num, Real.rpow_add hlam_pos,
            Real.rpow_one]
        have h12 : (lam ^ ((1 : ℝ) / 2))⁻¹ = lam ^ (-(1 : ℝ) / 2) := by
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) from by ring, Real.rpow_neg hlam_pos.le]
        have hsq : lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2) = lam⁻¹ := rpow_neg_half_sq hlam_pos
        rw [h32, rpow_neg_three_eq hlam_pos, rpow_neg_two_eq hlam_pos]
        calc 4 * (lam ^ (-(1 : ℝ) / 2)) ^ 3 * (1 / (4 * (lam * lam ^ ((1 : ℝ) / 2))))
            = (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) *
                (lam ^ (-(1 : ℝ) / 2) * (lam ^ ((1 : ℝ) / 2))⁻¹) * lam⁻¹ := by ring
          _ = lam⁻¹ * lam⁻¹ * lam⁻¹ := by rw [h12, hsq]
      calc 4 * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y)) ^ 3 *
            ((1 / (4 * lam ^ ((3 : ℝ) / 2))) * Real.sin (μ * y) * H y)
          = (4 * (lam ^ (-(1 : ℝ) / 2)) ^ 3 * (1 / (4 * lam ^ ((3 : ℝ) / 2)))) *
              (Real.sin (μ * y) ^ 4 * H y) := by ring
        _ = lam ^ (-3 : ℝ) *
              ((3 / 8 - (1 / 2) * Real.cos ((2 * μ) * y) + (1 / 8) * Real.cos ((4 * μ) * y)) *
                H y) := by rw [hl, hs4]
        _ = lam ^ (-3 : ℝ) *
              ((3 / 8 : ℝ) * H y - (1 / 2 : ℝ) * (H y * Real.cos ((2 * μ) * y)) +
                (1 / 8 : ℝ) * (H y * Real.cos ((4 * μ) * y))) := by ring
    rw [hcongr, intervalIntegral.integral_add (hi_a.sub hi_b) hi_c,
      intervalIntegral.integral_sub hi_a hi_b, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hsin2_bd : |Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B| ≤ Cb * lam⁻¹ :=
    (hbnd hlamB hφ).2.1
  have hsin4_bd : |Real.sin (4 * μ * B) - 2 * lam ^ (-(1 : ℝ) / 2) * I₁ B| ≤ Cb * lam⁻¹ :=
    (hbnd hlamB hφ).2.2.1
  have hs3c_bd : |(∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y) -
      (-3 * I₁ B / (32 * μ))| ≤ C₅ * lam⁻¹ :=
    hosc_s3c hlam5 hφ
  have hosc_I₁sq4 : |∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((4 * μ) * y)| ≤
      K_I₁sq * ((1 / 2) * μ⁻¹) := by
    have hfrac : 2 / |4 * μ| = (1 / 2) * μ⁻¹ := by
      rw [abs_of_pos (mul_pos (by norm_num) hμ_pos)]
      field_simp [hμ_pos.ne']
      ring
    simpa only [K_I₁sq, hfrac] using
      intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn hB.le h4μ_ne hI₁sq_bv
  have hosc_H2 : |∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y)| ≤ K_H * μ⁻¹ := by
    have hfrac : 2 / |2 * μ| = μ⁻¹ := by
      rw [abs_of_pos (mul_pos two_pos hμ_pos)]
      field_simp [hμ_pos.ne']
    simpa only [K_H, hfrac] using
      intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn hB.le h2μ_ne hH_bv
  have hosc_H4 : |∫ y in (0 : ℝ)..B, H y * Real.cos ((4 * μ) * y)| ≤ K_H * ((1 / 2) * μ⁻¹) := by
    have hfrac : 2 / |4 * μ| = (1 / 2) * μ⁻¹ := by
      rw [abs_of_pos (mul_pos (by norm_num) hμ_pos)]
      field_simp [hμ_pos.ne']
      ring
    simpa only [K_H, hfrac] using
      intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn hB.le h4μ_ne hH_bv
  have h_int_P₄ : ∫ y in (0 : ℝ)..B, P₄ y =
      (∫ y in (0 : ℝ)..B, u₁ y ^ 4) + (∫ y in (0 : ℝ)..B, 4 * u₁ y ^ 3 * u₂ y) +
        (∫ y in (0 : ℝ)..B, 6 * u₁ y ^ 2 * u₂ y ^ 2) +
        (∫ y in (0 : ℝ)..B, 4 * u₁ y ^ 3 * u₃ y) := by
    dsimp only [P₄]
    rw [intervalIntegral.integral_add ((hi_u₁4.add hi_u₁3u₂).add hi_u₁2u₂2) hi_u₁3u₃,
      intervalIntegral.integral_add (hi_u₁4.add hi_u₁3u₂) hi_u₁2u₂2,
      intervalIntegral.integral_add hi_u₁4 hi_u₁3u₂]
  have h_int_w : ∫ y in (0 : ℝ)..B, w y ^ 4 =
      (∫ y in (0 : ℝ)..B, P₄ y) + (∫ y in (0 : ℝ)..B, (w y ^ 4 - P₄ y)) := by
    have hsum : ∫ y in (0 : ℝ)..B, (P₄ y + (w y ^ 4 - P₄ y)) =
        (∫ y in (0 : ℝ)..B, P₄ y) + (∫ y in (0 : ℝ)..B, (w y ^ 4 - P₄ y)) :=
      intervalIntegral.integral_add (hP₄_cont.intervalIntegrable_of_Icc hB.le)
        (((hw_cont.pow 4).sub hP₄_cont).intervalIntegrable_of_Icc hB.le)
    rw [← hsum]
    refine intervalIntegral.integral_congr fun y _ ↦ by ring
  have h_inv_sqrt := rpow_neg_half_eq_inv_sqrt hlam_pos
  have h_rpow3 : lam ^ (-3 : ℝ) = lam ^ (-(5 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2) := by
    rw [rpow_neg_three_eq hlam_pos, rpow_neg_five_halves_eq hlam_pos, rpow_neg_two_eq hlam_pos,
      ← rpow_neg_half_sq hlam_pos]
    ring
  have h_rpow72 : lam ^ (-(7 : ℝ) / 2) = lam ^ (-(5 : ℝ) / 2) * lam⁻¹ := by
    rw [rpow_neg_seven_halves_eq hlam_pos, rpow_neg_five_halves_eq hlam_pos,
      rpow_neg_three_halves_eq hlam_pos]
    ring
  have h_rpow72' : lam ^ (-(7 : ℝ) / 2) = lam ^ (-3 : ℝ) * μ⁻¹ := by
    rw [rpow_neg_seven_halves_eq hlam_pos, rpow_neg_three_halves_eq hlam_pos,
      rpow_neg_three_eq hlam_pos, h_inv_sqrt]
    ring
  have h_raw_diff : (∫ y in (0 : ℝ)..B, w y ^ 4) - (lam ^ (-2 : ℝ) * (3 * B / 8) +
        lam ^ (-3 : ℝ) * ((3 / 16) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2) +
          (3 / 8) * (∫ y in (0 : ℝ)..B, H y))) =
      (1 / 32) * lam ^ (-(5 : ℝ) / 2) * (Real.sin (4 * μ * B) - 2 * lam ^ (-(1 : ℝ) / 2) * I₁ B) -
        (1 / 4) * lam ^ (-(5 : ℝ) / 2) * (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B) -
        2 * lam ^ (-(5 : ℝ) / 2) *
          ((∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y) -
            (-3 * I₁ B / (32 * μ))) -
        (3 / 16) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((4 * μ) * y)) -
        (1 / 2) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y)) +
        (1 / 8) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((4 * μ) * y)) +
        (∫ y in (0 : ℝ)..B, (w y ^ 4 - P₄ y)) := by
    rw [h_int_w, h_int_P₄, h_int_u₁4, h_int_u₁3u₂, h_int_u₁2u₂2, h_int_u₁3u₃, h_rpow3, h_inv_sqrt]
    ring
  have h_raw_bd : |(∫ y in (0 : ℝ)..B, w y ^ 4) - (lam ^ (-2 : ℝ) * (3 * B / 8) +
        lam ^ (-3 : ℝ) * ((3 / 16) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2) +
          (3 / 8) * (∫ y in (0 : ℝ)..B, H y)))| ≤
      ((9 / 32) * Cb + 2 * C₅ + (3 / 32) * K_I₁sq + (9 / 16) * K_H + K_rem4) *
        lam ^ (-(7 : ℝ) / 2) := by
    rw [h_raw_diff]
    have htri := abs_sub_add7_le
      ((1 / 32) * lam ^ (-(5 : ℝ) / 2) *
        (Real.sin (4 * μ * B) - 2 * lam ^ (-(1 : ℝ) / 2) * I₁ B))
      ((1 / 4) * lam ^ (-(5 : ℝ) / 2) * (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B))
      (2 * lam ^ (-(5 : ℝ) / 2) *
        ((∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y) -
          (-3 * I₁ B / (32 * μ))))
      ((3 / 16) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((4 * μ) * y)))
      ((1 / 2) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y)))
      ((1 / 8) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((4 * μ) * y)))
      (∫ y in (0 : ℝ)..B, (w y ^ 4 - P₄ y))
    have h_abs_eq :
        |(1 / 32) * lam ^ (-(5 : ℝ) / 2) *
            (Real.sin (4 * μ * B) - 2 * lam ^ (-(1 : ℝ) / 2) * I₁ B)| +
          |(1 / 4) * lam ^ (-(5 : ℝ) / 2) * (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B)| +
          |2 * lam ^ (-(5 : ℝ) / 2) *
            ((∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y) -
              (-3 * I₁ B / (32 * μ)))| +
          |(3 / 16) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((4 * μ) * y))| +
          |(1 / 2) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y))| +
          |(1 / 8) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((4 * μ) * y))| +
          |∫ y in (0 : ℝ)..B, (w y ^ 4 - P₄ y)| =
        (1 / 32) * lam ^ (-(5 : ℝ) / 2) *
            |Real.sin (4 * μ * B) - 2 * lam ^ (-(1 : ℝ) / 2) * I₁ B| +
          (1 / 4) * lam ^ (-(5 : ℝ) / 2) * |Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B| +
          2 * lam ^ (-(5 : ℝ) / 2) *
            |(∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y) -
              (-3 * I₁ B / (32 * μ))| +
          (3 / 16) * lam ^ (-3 : ℝ) * |∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((4 * μ) * y)| +
          (1 / 2) * lam ^ (-3 : ℝ) * |∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y)| +
          (1 / 8) * lam ^ (-3 : ℝ) * |∫ y in (0 : ℝ)..B, H y * Real.cos ((4 * μ) * y)| +
          |∫ y in (0 : ℝ)..B, (w y ^ 4 - P₄ y)| := by
      simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 32),
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 4),
        abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < 3 / 16),
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 8),
        abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
    calc |(1 / 32) * lam ^ (-(5 : ℝ) / 2) *
            (Real.sin (4 * μ * B) - 2 * lam ^ (-(1 : ℝ) / 2) * I₁ B) -
          (1 / 4) * lam ^ (-(5 : ℝ) / 2) * (Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B) -
          2 * lam ^ (-(5 : ℝ) / 2) *
            ((∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y) -
              (-3 * I₁ B / (32 * μ))) -
          (3 / 16) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((4 * μ) * y)) -
          (1 / 2) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y)) +
          (1 / 8) * lam ^ (-3 : ℝ) * (∫ y in (0 : ℝ)..B, H y * Real.cos ((4 * μ) * y)) +
          (∫ y in (0 : ℝ)..B, (w y ^ 4 - P₄ y))|
        ≤ (1 / 32) * lam ^ (-(5 : ℝ) / 2) *
            |Real.sin (4 * μ * B) - 2 * lam ^ (-(1 : ℝ) / 2) * I₁ B| +
          (1 / 4) * lam ^ (-(5 : ℝ) / 2) * |Real.sin (2 * μ * B) - lam ^ (-(1 : ℝ) / 2) * I₁ B| +
          2 * lam ^ (-(5 : ℝ) / 2) *
            |(∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 3 * Real.cos (μ * y) * I₁ y) -
              (-3 * I₁ B / (32 * μ))| +
          (3 / 16) * lam ^ (-3 : ℝ) * |∫ y in (0 : ℝ)..B, I₁ y ^ 2 * Real.cos ((4 * μ) * y)| +
          (1 / 2) * lam ^ (-3 : ℝ) * |∫ y in (0 : ℝ)..B, H y * Real.cos ((2 * μ) * y)| +
          (1 / 8) * lam ^ (-3 : ℝ) * |∫ y in (0 : ℝ)..B, H y * Real.cos ((4 * μ) * y)| +
          |∫ y in (0 : ℝ)..B, (w y ^ 4 - P₄ y)| := htri.trans_eq h_abs_eq
      _ ≤ (1 / 32) * lam ^ (-(5 : ℝ) / 2) * (Cb * lam⁻¹) +
            (1 / 4) * lam ^ (-(5 : ℝ) / 2) * (Cb * lam⁻¹) +
            2 * lam ^ (-(5 : ℝ) / 2) * (C₅ * lam⁻¹) +
            (3 / 16) * lam ^ (-3 : ℝ) * (K_I₁sq * ((1 / 2) * μ⁻¹)) +
            (1 / 2) * lam ^ (-3 : ℝ) * (K_H * μ⁻¹) +
            (1 / 8) * lam ^ (-3 : ℝ) * (K_H * ((1 / 2) * μ⁻¹)) +
            K_rem4 * lam ^ (-(7 : ℝ) / 2) := by gcongr
      _ = ((9 / 32) * Cb + 2 * C₅ + (3 / 32) * K_I₁sq + (9 / 16) * K_H + K_rem4) *
            lam ^ (-(7 : ℝ) / 2) := by
          calc _ = ((9 / 32) * Cb + 2 * C₅) * (lam ^ (-(5 : ℝ) / 2) * lam⁻¹) +
                ((3 / 32) * K_I₁sq + (9 / 16) * K_H) * (lam ^ (-3 : ℝ) * μ⁻¹) +
                K_rem4 * lam ^ (-(7 : ℝ) / 2) := by ring
            _ = ((9 / 32) * Cb + 2 * C₅ + (3 / 32) * K_I₁sq + (9 / 16) * K_H + K_rem4) *
                  lam ^ (-(7 : ℝ) / 2) := by
                rw [← h_rpow72, ← h_rpow72']; ring
  have hdiv_eq : lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 4) / v'₀ ^ 4 =
      lam ^ 2 * (∫ y in (0 : ℝ)..B, w y ^ 4) := by
    have hint : ∫ y in (0 : ℝ)..B, w y ^ 4 = (∫ y in (0 : ℝ)..B, v y ^ 4) / v'₀ ^ 4 := by
      dsimp only [w]
      simp_rw [div_pow, div_eq_inv_mul, intervalIntegral.integral_const_mul]
    rw [hint]
    ring
  have hshift_eq : (3 / 16) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2) + (3 / 8) * (∫ y in (0 : ℝ)..B, H y) =
      (3 / (2 * B)) * smoothAsymptoticShift op := by
    rw [smoothAsymptoticShift_def]
    dsimp only [H, Q, I₁, I₂]
    field_simp [hB.ne']
    ring
  have h_lam2_main : lam ^ 2 * (lam ^ (-2 : ℝ) * (3 * B / 8) +
        lam ^ (-3 : ℝ) * ((3 / 16) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2) +
          (3 / 8) * (∫ y in (0 : ℝ)..B, H y))) =
      3 * B / 8 + lam⁻¹ * ((3 / (2 * B)) * smoothAsymptoticShift op) := by
    rw [hshift_eq, rpow_neg_three_eq hlam_pos, rpow_neg_two_eq hlam_pos]
    field_simp [hlam_pos.ne']
  have h_rpow32 : lam ^ 2 * lam ^ (-(7 : ℝ) / 2) = lam ^ (-(3 : ℝ) / 2) := by
    rw [rpow_neg_seven_halves_eq hlam_pos, rpow_neg_three_halves_eq hlam_pos,
      rpow_neg_two_eq hlam_pos]
    field_simp [hlam_pos.ne']
  dsimp only [B, v, v'₀]
  rw [hdiv_eq, ← h_lam2_main, ← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hlam_pos)]
  calc lam ^ 2 * |(∫ y in (0 : ℝ)..B, w y ^ 4) -
          (lam ^ (-2 : ℝ) * (3 * B / 8) +
            lam ^ (-3 : ℝ) * ((3 / 16) * (∫ y in (0 : ℝ)..B, I₁ y ^ 2) +
              (3 / 8) * (∫ y in (0 : ℝ)..B, H y)))|
      ≤ lam ^ 2 * (((9 / 32) * Cb + 2 * C₅ + (3 / 32) * K_I₁sq + (9 / 16) * K_H + K_rem4) *
          lam ^ (-(7 : ℝ) / 2)) := by gcongr
    _ = ((9 / 32) * Cb + 2 * C₅ + (3 / 32) * K_I₁sq + (9 / 16) * K_H + K_rem4) *
          (lam ^ 2 * lam ^ (-(7 : ℝ) / 2)) := mul_left_comm _ _ _
    _ = ((9 / 32) * Cb + 2 * C₅ + (3 / 32) * K_I₁sq + (9 / 16) * K_H + K_rem4) *
          lam ^ (-(3 : ℝ) / 2) := by rw [h_rpow32]
    _ ≤ C * lam ^ (-(3 : ℝ) / 2) := by
        gcongr
        dsimp only [C]
        linarith

/-- Sharp `O(λ^{-3/2})` high-frequency asymptotic limit of `locCoeff 0 B (liouvilleMode op φ)`
when `Q ∈ C⁴([0, B])` (`arXiv:2306.16137`, Section 4, line 396). -/
theorem liouvilleMode_locCoeff_smooth_asymptotic {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQ4 : ContDiffOn ℝ 4 (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ},
      Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      let B : ℝ := liouvilleLength op
      |locCoeff 0 B (liouvilleMode op φ) - 2 * B / 3| ≤ C * lam ^ (-(3 : ℝ) / 2) := by
  set B : ℝ := liouvilleLength op
  have hB : 0 < B := liouvilleLength_pos op
  obtain ⟨C₆, hC₆, Λ₆, hΛ₆, hN⟩ := exists_liouvilleMode_sq_integral_smooth_asymptotic op hp2 hw2 hQ4
  obtain ⟨C₇, hC₇, Λ₇, hΛ₇, hD⟩ :=
    exists_liouvilleMode_pow_four_integral_smooth_asymptotic op hp2 hw2 hQ4
  let s : ℝ := smoothAsymptoticShift op
  let Λ₁ : ℝ := max (max Λ₆ Λ₇) (max 1 (max (8 * |s| / B ^ 2 + 1) (32 * C₇ / (3 * B) + 1)))
  let C : ℝ := (C₆ + (2 * B / 3) * C₇) / (3 * B / 32) + 1
  refine ⟨C, by positivity, Λ₁, by positivity, ?_⟩
  intro lam φ hlam hφ
  have hlam6 : Λ₆ ≤ lam := ((le_max_left _ _).trans (le_max_left _ _)).trans hlam
  have hlam7 : Λ₇ ≤ lam := ((le_max_right _ _).trans (le_max_left _ _)).trans hlam
  have hlam_ge1 : 1 ≤ lam := ((le_max_left _ _).trans (le_max_right _ _)).trans hlam
  have hlam_s : 8 * |s| / B ^ 2 + 1 ≤ lam :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlam
  have hlam_D : 32 * C₇ / (3 * B) + 1 ≤ lam :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge1
  set v : ℝ → ℝ := liouvilleMode op φ
  set v'₀ : ℝ := derivWithin v (Icc 0 B) 0
  have hv'₀_ne : v'₀ ≠ 0 :=
    derivWithin_liouvilleMode_zero_ne_zero (hp2.of_le (by norm_num)) hφ
  set N : ℝ := lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 2) ^ 2 / v'₀ ^ 4
  set D : ℝ := lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 4) / v'₀ ^ 4
  set X : ℝ := B ^ 2 / 4 + lam⁻¹ * s
  have hN_bd : |N - X| ≤ C₆ * lam ^ (-(3 : ℝ) / 2) := hN hlam6 hφ
  have hD_bd : |D - (3 / (2 * B)) * X| ≤ C₇ * lam ^ (-(3 : ℝ) / 2) := by
    have hm := hD hlam7 hφ
    have hX : (3 / (2 * B)) * X = 3 * B / 8 + lam⁻¹ * ((3 / (2 * B)) * s) := by
      dsimp only [X]; field_simp [hB.ne']; ring
    rwa [hX]
  have hs_small : lam⁻¹ * |s| ≤ B ^ 2 / 8 := by
    have h1 : 8 * |s| ≤ B ^ 2 * lam := by
      have h2 : 8 * |s| / B ^ 2 ≤ lam := by linarith
      rw [div_le_iff₀ (sq_pos_of_pos hB)] at h2
      linarith
    rw [inv_mul_eq_div, div_le_iff₀ hlam_pos]
    linarith
  have hX_low : B ^ 2 / 8 ≤ X := by
    have h1 : -|s| ≤ s := neg_abs_le s
    have h2 : -(lam⁻¹ * |s|) ≤ lam⁻¹ * s := by
      have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam_pos.le)
      linarith
    dsimp only [X]
    linarith
  have h3X_low : 3 * B / 16 ≤ (3 / (2 * B)) * X := by
    calc 3 * B / 16 = (3 / (2 * B)) * (B ^ 2 / 8) := by field_simp [hB.ne']; ring
      _ ≤ (3 / (2 * B)) * X := by gcongr
  have hC7_small : C₇ * lam ^ (-(3 : ℝ) / 2) ≤ 3 * B / 32 := by
    have h1 : C₇ * lam⁻¹ ≤ 3 * B / 32 := by
      have h2 : 32 * C₇ / (3 * B) ≤ lam := by linarith
      rw [div_le_iff₀ (by positivity)] at h2
      rw [← div_eq_mul_inv, div_le_iff₀ hlam_pos]
      linarith
    calc C₇ * lam ^ (-(3 : ℝ) / 2) ≤ C₇ * lam⁻¹ := by
          gcongr
          rw [rpow_neg_three_halves_eq hlam_pos]
          exact mul_le_of_le_one_right (inv_nonneg.mpr hlam_pos.le) (rpow_neg_half_le_one hlam_ge1)
      _ ≤ 3 * B / 32 := h1
  have hD_low : 3 * B / 32 ≤ D := by
    have h1 := (abs_le.mp hD_bd).1
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_low
  have hloc_v : locCoeff 0 B v = N / D := by
    rw [locCoeff_eq_div hB.le]
    dsimp only [N, D]
    have hlam2_ne : lam ^ 2 ≠ 0 := (sq_pos_of_pos hlam_pos).ne'
    have hv4_ne : v'₀ ^ 4 ≠ 0 := pow_ne_zero 4 hv'₀_ne
    field_simp [hlam2_ne, hv4_ne]
  have hnum : N - D * (2 * B / 3) = (N - X) - (2 * B / 3) * (D - (3 / (2 * B)) * X) := by
    field_simp [hB.ne']
    ring
  dsimp only
  rw [hloc_v, div_sub' hD_pos.ne', abs_div, abs_of_pos hD_pos, hnum]
  have hnum_bd : |(N - X) - (2 * B / 3) * (D - (3 / (2 * B)) * X)| ≤
      (C₆ + (2 * B / 3) * C₇) * lam ^ (-(3 : ℝ) / 2) := by
    calc |(N - X) - (2 * B / 3) * (D - (3 / (2 * B)) * X)|
        ≤ |N - X| + |(2 * B / 3) * (D - (3 / (2 * B)) * X)| := abs_sub _ _
      _ = |N - X| + (2 * B / 3) * |D - (3 / (2 * B)) * X| := by
          rw [abs_mul, abs_of_pos (div_pos (mul_pos two_pos hB) (by norm_num))]
      _ ≤ C₆ * lam ^ (-(3 : ℝ) / 2) + (2 * B / 3) * (C₇ * lam ^ (-(3 : ℝ) / 2)) := by gcongr
      _ = (C₆ + (2 * B / 3) * C₇) * lam ^ (-(3 : ℝ) / 2) := by ring
  calc |(N - X) - (2 * B / 3) * (D - (3 / (2 * B)) * X)| / D
      ≤ ((C₆ + (2 * B / 3) * C₇) * lam ^ (-(3 : ℝ) / 2)) / (3 * B / 32) :=
        div_le_div₀ (by positivity) hnum_bd (by positivity) hD_low
    _ = ((C₆ + (2 * B / 3) * C₇) / (3 * B / 32)) * lam ^ (-(3 : ℝ) / 2) := by ring
    _ ≤ C * lam ^ (-(3 : ℝ) / 2) := by
        gcongr
        dsimp only [C]
        linarith

/-- **Theorem 2, Part 3** (`arXiv:2306.16137`, `thm:asymptotic`): when the Liouville potential
satisfies `Q ∈ C⁴([0, B])`, there exist `C > 0` and `Λ₀ > 0` such that for all `lam ≥ Λ₀` and
all classical eigenpairs `IsClassicalEigenpair op lam φ`,
`β(p, w) · (2B/3) - C λ^{-3/2} ≤ α(φ) ≤ γ(p, w) · (2B/3) + C λ^{-3/2}`. -/
theorem smooth_asymptotic_locCoeff_bounds {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQ4 : ContDiffOn ℝ 4 (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ},
      Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      let B : ℝ := liouvilleLength op
      betaCoeff op * (2 * B / 3) - C * lam ^ (-(3 : ℝ) / 2) ≤ locCoeff 0 L φ ∧
        locCoeff 0 L φ ≤ gammaCoeff op * (2 * B / 3) + C * lam ^ (-(3 : ℝ) / 2) := by
  set B : ℝ := liouvilleLength op
  obtain ⟨Cv, hCv, Λ₀, hΛ₀, hv_bd⟩ := liouvilleMode_locCoeff_smooth_asymptotic op hp2 hw2 hQ4
  have hβ_pos : 0 < betaCoeff op := betaCoeff_pos op
  have hγ_pos : 0 < gammaCoeff op := gammaCoeff_pos op
  let C : ℝ := max (betaCoeff op * Cv) (gammaCoeff op * Cv) + 1
  refine ⟨C, by positivity, Λ₀, hΛ₀, ?_⟩
  intro lam φ hlam hφ
  have hφ_cont : ContinuousOn φ (Icc 0 L) :=
    ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have h_abs := abs_le.mp (hv_bd hlam hφ)
  have hβ_le : betaCoeff op * Cv ≤ C := (le_max_left _ _).trans (by linarith)
  have hγ_le : gammaCoeff op * Cv ≤ C := (le_max_right _ _).trans (by linarith)
  have hlam_nn : 0 ≤ lam ^ (-(3 : ℝ) / 2) :=
    Real.rpow_nonneg (lt_of_lt_of_le hΛ₀ hlam).le _
  refine ⟨?_, ?_⟩
  · calc betaCoeff op * (2 * B / 3) - C * lam ^ (-(3 : ℝ) / 2)
        ≤ betaCoeff op * (2 * B / 3) - (betaCoeff op * Cv) * lam ^ (-(3 : ℝ) / 2) := by gcongr
      _ = betaCoeff op * (2 * B / 3 - Cv * lam ^ (-(3 : ℝ) / 2)) := by ring
      _ ≤ betaCoeff op * locCoeff 0 B (liouvilleMode op φ) :=
          mul_le_mul_of_nonneg_left (by linarith [h_abs.1]) hβ_pos.le
      _ ≤ locCoeff 0 L φ := betaCoeff_mul_locCoeff_le op hφ_cont
  · calc locCoeff 0 L φ
        ≤ gammaCoeff op * locCoeff 0 B (liouvilleMode op φ) := locCoeff_le_gammaCoeff_mul op hφ_cont
      _ ≤ gammaCoeff op * (2 * B / 3 + Cv * lam ^ (-(3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith [h_abs.2]) hγ_pos.le
      _ = gammaCoeff op * (2 * B / 3) + (gammaCoeff op * Cv) * lam ^ (-(3 : ℝ) / 2) := by ring
      _ ≤ gammaCoeff op * (2 * B / 3) + C * lam ^ (-(3 : ℝ) / 2) := by gcongr

/-- **Theorem 2, Part 3** stated with the explicit paper hypothesis conjunction
`Q ∈ C⁴([0, B]) ∧ Q ∈ AC([0, B]) ∧ Q' ∈ BV([0, B])` (`arXiv:2306.16137`, line 133). -/
theorem smooth_asymptotic_locCoeff_bounds_of_ac_bv_deriv {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQ4 : ContDiffOn ℝ 4 (liouvillePotential op) (Icc 0 (liouvilleLength op)) ∧
      AbsolutelyContinuousOnInterval (liouvillePotential op) 0 (liouvilleLength op) ∧
      BoundedVariationOn (deriv (liouvillePotential op)) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ},
      Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      let B : ℝ := liouvilleLength op
      betaCoeff op * (2 * B / 3) - C * lam ^ (-(3 : ℝ) / 2) ≤ locCoeff 0 L φ ∧
        locCoeff 0 L φ ≤ gammaCoeff op * (2 * B / 3) + C * lam ^ (-(3 : ℝ) / 2) :=
  smooth_asymptotic_locCoeff_bounds op hp2 hw2 hQ4.1

/-- **Theorem 2, Part 3** for weak eigenpairs `(lam, u)` via the continuous Sobolev
representative `repFn op.hab u`. -/
theorem smooth_asymptotic_locCoeff_bounds_of_isWeakEigenpair {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQ4 : ContDiffOn ℝ 4 (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {u : SturmLiouville.IntervalW120 0 L},
      Λ₀ ≤ lam → IsWeakEigenpair op lam u →
      let B : ℝ := liouvilleLength op
      betaCoeff op * (2 * B / 3) - C * lam ^ (-(3 : ℝ) / 2) ≤ locCoeff 0 L (repFn op.hab u) ∧
        locCoeff 0 L (repFn op.hab u) ≤ gammaCoeff op * (2 * B / 3) + C * lam ^ (-(3 : ℝ) / 2) := by
  obtain ⟨C, hC, Λ₀, hΛ₀, hmain⟩ := smooth_asymptotic_locCoeff_bounds op hp2 hw2 hQ4
  exact ⟨C, hC, Λ₀, hΛ₀, fun hlam hu ↦ hmain hlam (hu.toClassical (hp2.of_le (by norm_num)))⟩

/-- `Asymptotics.IsBigO` formulation of Theorem 2, Part 3 along any diverging sequence of
classical eigenpairs `(lam n, φ n)`. -/
theorem isBigO_locCoeff_excess_smooth {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQ4 : ContDiffOn ℝ 4 (liouvillePotential op) (Icc 0 (liouvilleLength op)))
    {lam : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (hlam : Tendsto lam atTop atTop) (heig : ∀ n, IsClassicalEigenpair op (lam n) (φ n)) :
    let B : ℝ := liouvilleLength op
    (fun n ↦ max 0 (max (betaCoeff op * (2 * B / 3) - locCoeff 0 L (φ n))
      (locCoeff 0 L (φ n) - gammaCoeff op * (2 * B / 3)))) =O[atTop]
      fun n ↦ lam n ^ (-(3 : ℝ) / 2) := by
  set B : ℝ := liouvilleLength op
  obtain ⟨C, hC, Λ₀, hΛ₀, hmain⟩ := smooth_asymptotic_locCoeff_bounds op hp2 hw2 hQ4
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hlam.eventually_ge_atTop Λ₀] with n hn
  obtain ⟨hlow, hhigh⟩ := hmain hn (heig n)
  have hnonneg : 0 ≤ max 0 (max (betaCoeff op * (2 * B / 3) - locCoeff 0 L (φ n))
      (locCoeff 0 L (φ n) - gammaCoeff op * (2 * B / 3))) := le_max_left _ _
  have hrpow_nn : 0 ≤ lam n ^ (-(3 : ℝ) / 2) :=
    Real.rpow_nonneg (lt_of_lt_of_le hΛ₀ hn).le _
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs, abs_of_nonneg hrpow_nn]
  refine max_le (mul_nonneg hC.le hrpow_nn) (max_le ?_ ?_) <;> linarith

end SmoothNormAndLocCoeffAsymptotics

end Papers.arxiv_2306_16137

end
