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

public import PaperLib.Analysis.BoundedVariation.OscillatoryIntegral
public import Papers.arxiv_2306_16137.Liouville

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Order-`O(λ^{-2})` Smooth Liouville Mode Asymptotic Expansion

Formalizes the three-step Volterra iteration and integration by parts yielding the uniform
`O(λ^{-2})` high-frequency asymptotic expansion of `v_λ(y) / v'_λ(0)` when `Q ∈ C⁴([0, B])`
(`arXiv:2306.16137`, Section 4, `eqn:vvv`).

## Main declarations

* `exists_smooth_mode_secondOrder`: uniform `O(λ^{-3/2})` second-order expansion on `[0, B]`.
* `exists_liouvilleMode_smooth_asymptotic`: uniform `O(λ^{-2})` third-order expansion on `[0, B]`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2306.16137`), lines 339–342
(`eqn:vvv`).

## Formalization Notes

In `main.tex` line 341, the nested integral `I₂(y) = ∫_0^y Q(s) (∫_0^s Q(τ) dτ) ds` in the
`λ^{-3/2}` coefficient of `v_λ(y) / v'_λ(0)` is printed with a `+` sign instead of `-I₂(y)`.
Direct differentiation of the ansatz and three-step Volterra iteration confirm the coefficient is
`-I₂(y) + Q(0) + Q(y)`.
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

end Helpers

/-! ### 2. Order-`O(λ^{-2})` Uniform Liouville Mode Asymptotic Expansion -/

section SmoothModeExpansion

private lemma normalized_volterra_eq {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ)
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    let B : ℝ := liouvilleLength op
    let Q : ℝ → ℝ := liouvillePotential op
    let v : ℝ → ℝ := liouvilleMode op φ
    let v'₀ : ℝ := derivWithin v (Icc 0 B) 0
    v y / v'₀ = lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) +
      lam ^ (-(1 : ℝ) / 2) *
        ∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀) := by
  intro B Q v v'₀
  have hlam : 0 < lam := hφ.pos (hp2.of_le (by norm_num))
  have hv'₀_ne : v'₀ ≠ 0 :=
    derivWithin_liouvilleMode_zero_ne_zero (hp2.of_le (by norm_num)) hφ
  have hv := hφ.volterra_eq hp2 hw2 hy
  rw [volterraApply_apply, modelMode_apply] at hv
  have h_inv_sqrt : (Real.sqrt lam)⁻¹ = lam ^ (-(1 : ℝ) / 2) :=
    (rpow_neg_half_eq_inv_sqrt hlam).symm
  have hdiv : (v y - lam ^ (-(1 : ℝ) / 2) *
      ∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * v z) / v'₀ =
      (v'₀ / Real.sqrt lam * Real.sin (Real.sqrt lam * y)) / v'₀ := by
    rw [hv]
  have hint_div : (∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * v z) / v'₀ =
      ∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀) := by
    rw [div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    ring
  rw [sub_div, mul_div_assoc, hint_div] at hdiv
  have hrhs : (v'₀ / Real.sqrt lam * Real.sin (Real.sqrt lam * y)) / v'₀ =
      lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) := by
    rw [← h_inv_sqrt]
    field_simp [hv'₀_ne]
  linarith

private lemma exists_smooth_mode_div_deriv_le {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    let B : ℝ := liouvilleLength op
    let Q : ℝ → ℝ := liouvillePotential op
    ∀ {lam : ℝ} {φ : ℝ → ℝ},
      (2 * B * supNormOn 0 B Q) ^ 2 + 1 ≤ lam →
      IsClassicalEigenpair op lam φ →
      ∀ y ∈ Icc 0 B,
        |liouvilleMode op φ y / derivWithin (liouvilleMode op φ) (Icc 0 B) 0| ≤
          2 * lam ^ (-(1 : ℝ) / 2) := by
  intro B Q lam φ hlam hφ
  have hB : 0 < B := liouvilleLength_pos op
  have hQ_cont : ContinuousOn Q (Icc 0 B) := continuousOn_liouvillePotential op hp2 hw2
  have hMQ_nn : 0 ≤ supNormOn 0 B Q := supNormOn_nonneg hB.le hQ_cont
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hμ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hμ_gt : 2 * B * supNormOn 0 B Q < Real.sqrt lam := by
    have hsq_lt : (2 * B * supNormOn 0 B Q) ^ 2 < lam := by linarith
    calc 2 * B * supNormOn 0 B Q
        = Real.sqrt ((2 * B * supNormOn 0 B Q) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt lam := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hhalf : B * supNormOn 0 B Q * (Real.sqrt lam)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hμ_pos]
    linarith
  set v : ℝ → ℝ := liouvilleMode op φ
  set v'₀ : ℝ := derivWithin v (Icc 0 B) 0
  have hv_cont : ContinuousOn v (Icc 0 B) := (hφ.liouvilleMode hp2 hw2).1.continuousOn
  have hw_cont : ContinuousOn (fun y ↦ v y / v'₀) (Icc 0 B) := hv_cont.div_const v'₀
  set S : ℝ := supNormOn 0 B (fun y ↦ v y / v'₀)
  have hS_nn : 0 ≤ S := supNormOn_nonneg hB.le hw_cont
  have hpt : ∀ y ∈ Icc 0 B, |v y / v'₀| ≤ lam ^ (-(1 : ℝ) / 2) + (1 / 2) * S := by
    intro y hy
    have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
    have hint : IntervalIntegrable
        (fun z ↦ Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀)) volume 0 y :=
      (((hQ_cont.mono hsub).mul (Real.continuous_sin.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn).mul
        (hw_cont.mono hsub)).intervalIntegrable_of_Icc hy.1
    have hbd : ∀ z ∈ Icc 0 y,
        |Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀)| ≤ supNormOn 0 B Q * S := by
      intro z hz
      rw [abs_mul, abs_mul]
      calc |Q z| * |Real.sin (Real.sqrt lam * (y - z))| * |v z / v'₀|
          ≤ supNormOn 0 B Q * 1 * S := by
            gcongr
            · exact abs_le_supNormOn hQ_cont (hsub hz)
            · exact Real.abs_sin_le_one _
            · exact abs_le_supNormOn hw_cont (hsub hz)
        _ = supNormOn 0 B Q * S := by ring
    have hint_le : |∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀)| ≤
        B * supNormOn 0 B Q * S := by
      have h1 := abs_intervalIntegral_le_mul_of_le_const hy.1 hint hbd
      rw [sub_zero] at h1
      calc |∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀)|
          ≤ supNormOn 0 B Q * S * y := h1
        _ ≤ supNormOn 0 B Q * S * B := by gcongr; exact hy.2
        _ = B * supNormOn 0 B Q * S := by ring
    rw [normalized_volterra_eq hp2 hw2 hφ hy]
    calc |lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) +
            lam ^ (-(1 : ℝ) / 2) *
              ∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀)|
        ≤ |lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y)| +
            |lam ^ (-(1 : ℝ) / 2) *
              ∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀)| :=
          abs_add_le _ _
      _ = lam ^ (-(1 : ℝ) / 2) * |Real.sin (Real.sqrt lam * y)| +
            lam ^ (-(1 : ℝ) / 2) *
              |∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
      _ ≤ lam ^ (-(1 : ℝ) / 2) * 1 + lam ^ (-(1 : ℝ) / 2) * (B * supNormOn 0 B Q * S) := by
          gcongr
          exact Real.abs_sin_le_one _
      _ = lam ^ (-(1 : ℝ) / 2) + (B * supNormOn 0 B Q * (Real.sqrt lam)⁻¹) * S := by
          rw [rpow_neg_half_eq_inv_sqrt hlam_pos]
          ring
      _ ≤ lam ^ (-(1 : ℝ) / 2) + (1 / 2) * S := by gcongr
  have hS_le : S ≤ 2 * lam ^ (-(1 : ℝ) / 2) := by
    have h1 : S ≤ lam ^ (-(1 : ℝ) / 2) + (1 / 2) * S := supNormOn_le hB.le hpt
    linarith
  exact fun y hy ↦ (abs_le_supNormOn hw_cont hy).trans hS_le

private lemma exists_smooth_mode_firstOrder {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    let B : ℝ := liouvilleLength op
    let Q : ℝ → ℝ := liouvillePotential op
    ∀ {lam : ℝ} {φ : ℝ → ℝ},
      (2 * B * supNormOn 0 B Q) ^ 2 + 1 ≤ lam →
      IsClassicalEigenpair op lam φ →
      ∀ y ∈ Icc 0 B,
        |liouvilleMode op φ y / derivWithin (liouvilleMode op φ) (Icc 0 B) 0 -
          lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y)| ≤
          (2 * B * supNormOn 0 B Q) * lam⁻¹ := by
  intro B Q lam φ hlam hφ y hy
  have hB : 0 < B := liouvilleLength_pos op
  have hQ_cont : ContinuousOn Q (Icc 0 B) := continuousOn_liouvillePotential op hp2 hw2
  have hMQ_nn : 0 ≤ supNormOn 0 B Q := supNormOn_nonneg hB.le hQ_cont
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  set v : ℝ → ℝ := liouvilleMode op φ
  set v'₀ : ℝ := derivWithin v (Icc 0 B) 0
  have hv_cont : ContinuousOn v (Icc 0 B) := (hφ.liouvilleMode hp2 hw2).1.continuousOn
  have hw_cont : ContinuousOn (fun z ↦ v z / v'₀) (Icc 0 B) := hv_cont.div_const v'₀
  have hw_bd := exists_smooth_mode_div_deriv_le op hp2 hw2 hlam hφ
  have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
  have hint : IntervalIntegrable
      (fun z ↦ Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀)) volume 0 y :=
    (((hQ_cont.mono hsub).mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn).mul
      (hw_cont.mono hsub)).intervalIntegrable_of_Icc hy.1
  have hbd : ∀ z ∈ Icc 0 y,
      |Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀)| ≤
        supNormOn 0 B Q * (2 * lam ^ (-(1 : ℝ) / 2)) := by
    intro z hz
    rw [abs_mul, abs_mul]
    calc |Q z| * |Real.sin (Real.sqrt lam * (y - z))| * |v z / v'₀|
        ≤ supNormOn 0 B Q * 1 * (2 * lam ^ (-(1 : ℝ) / 2)) := by
          gcongr
          · exact abs_le_supNormOn hQ_cont (hsub hz)
          · exact Real.abs_sin_le_one _
          · exact hw_bd z (hsub hz)
      _ = supNormOn 0 B Q * (2 * lam ^ (-(1 : ℝ) / 2)) := by ring
  have hint_le : |∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀)| ≤
      2 * B * supNormOn 0 B Q * lam ^ (-(1 : ℝ) / 2) := by
    have h1 := abs_intervalIntegral_le_mul_of_le_const hy.1 hint hbd
    rw [sub_zero] at h1
    calc |∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀)|
        ≤ supNormOn 0 B Q * (2 * lam ^ (-(1 : ℝ) / 2)) * y := h1
      _ ≤ supNormOn 0 B Q * (2 * lam ^ (-(1 : ℝ) / 2)) * B := by gcongr; exact hy.2
      _ = 2 * B * supNormOn 0 B Q * lam ^ (-(1 : ℝ) / 2) := by ring
  have hdiff : v y / v'₀ - lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) =
      lam ^ (-(1 : ℝ) / 2) *
        ∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀) := by
    linarith [normalized_volterra_eq hp2 hw2 hφ hy]
  rw [hdiff, abs_mul, abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
  calc lam ^ (-(1 : ℝ) / 2) *
          |∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * (v z / v'₀)|
      ≤ lam ^ (-(1 : ℝ) / 2) * (2 * B * supNormOn 0 B Q * lam ^ (-(1 : ℝ) / 2)) := by gcongr
    _ = (2 * B * supNormOn 0 B Q) * (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) := by ring
    _ = (2 * B * supNormOn 0 B Q) * lam⁻¹ := by rw [rpow_neg_half_sq hlam_pos]

/-- Uniform `O(λ^{-3/2})` second-order Liouville mode expansion on `[0, B]`. -/
theorem exists_smooth_mode_secondOrder {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQ4 : ContDiffOn ℝ 4 (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    let B : ℝ := liouvilleLength op
    let Q : ℝ → ℝ := liouvillePotential op
    let C₂ : ℝ := B * supNormOn 0 B Q * (2 * B * supNormOn 0 B Q) +
      (|Q 0| + (eVariationOn Q (Icc 0 B)).toReal)
    ∀ {lam : ℝ} {φ : ℝ → ℝ},
      (2 * B * supNormOn 0 B Q) ^ 2 + 1 ≤ lam →
      IsClassicalEigenpair op lam φ →
      ∀ y ∈ Icc 0 B,
        |liouvilleMode op φ y / derivWithin (liouvilleMode op φ) (Icc 0 B) 0 -
          (lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) -
            (1 / (2 * lam)) * Real.cos (Real.sqrt lam * y) * (∫ s in (0 : ℝ)..y, Q s))| ≤
          C₂ * lam ^ (-(3 : ℝ) / 2) := by
  intro B Q C₂ lam φ hlam hφ y hy
  have hB : 0 < B := liouvilleLength_pos op
  have hQ_cont : ContinuousOn Q (Icc 0 B) := hQ4.continuousOn
  have hQ_bv : BoundedVariationOn Q (Icc 0 B) :=
    intervalIntegral.boundedVariationOn_of_contDiffOn_one hB.le (hQ4.of_le (by norm_num))
  have hMQ_nn : 0 ≤ supNormOn 0 B Q := supNormOn_nonneg hB.le hQ_cont
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hμ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  set μ : ℝ := Real.sqrt lam
  set v : ℝ → ℝ := liouvilleMode op φ
  set v'₀ : ℝ := derivWithin v (Icc 0 B) 0
  set R₁ : ℝ → ℝ := fun z ↦ v z / v'₀ - lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z)
  have hR₁_bd := exists_smooth_mode_firstOrder op hp2 hw2 hlam hφ
  have hv_cont : ContinuousOn v (Icc 0 B) := (hφ.liouvilleMode hp2 hw2).1.continuousOn
  have hR₁_cont : ContinuousOn R₁ (Icc 0 B) :=
    (hv_cont.div_const v'₀).sub (continuousOn_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
  have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
  have hi_main : IntervalIntegrable
      (fun z ↦ Q z * Real.sin (μ * (y - z)) * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z)))
      volume 0 y :=
    (((hQ_cont.mono hsub).mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn).mul (continuousOn_const.mul
      (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn)).intervalIntegrable_of_Icc hy.1
  have hi_rem : IntervalIntegrable
      (fun z ↦ Q z * Real.sin (μ * (y - z)) * R₁ z) volume 0 y :=
    (((hQ_cont.mono hsub).mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn).mul
      (hR₁_cont.mono hsub)).intervalIntegrable_of_Icc hy.1
  have hsplit : ∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * (v z / v'₀) =
      (∫ z in (0 : ℝ)..y,
        Q z * Real.sin (μ * (y - z)) * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z))) +
      (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₁ z) := by
    rw [← intervalIntegral.integral_add hi_main hi_rem]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    dsimp only [R₁]
    ring
  have hi_cos_shift : IntervalIntegrable (fun z ↦ Q z * Real.cos (μ * (y - 2 * z))) volume 0 y :=
    ((hQ_cont.mono hsub).mul (Real.continuous_cos.comp (continuous_const.mul
      (continuous_const.sub
        (continuous_const.mul continuous_id)))).continuousOn).intervalIntegrable_of_Icc hy.1
  have hi_Q : IntervalIntegrable Q volume 0 y := (hQ_cont.mono hsub).intervalIntegrable_of_Icc hy.1
  have htrig_int :
      ∫ z in (0 : ℝ)..y,
        Q z * Real.sin (μ * (y - z)) * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z)) =
      lam ^ (-(1 : ℝ) / 2) * ((1 / 2) * (∫ z in (0 : ℝ)..y, Q z * Real.cos (μ * (y - 2 * z))) -
        (1 / 2) * Real.cos (μ * y) * (∫ z in (0 : ℝ)..y, Q z)) := by
    have hcongr :
        ∫ z in (0 : ℝ)..y,
          Q z * Real.sin (μ * (y - z)) * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z)) =
        lam ^ (-(1 : ℝ) / 2) *
          ∫ z in (0 : ℝ)..y,
            ((1 / 2) * (Q z * Real.cos (μ * (y - 2 * z))) -
              ((1 / 2) * Real.cos (μ * y)) * Q z) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      have hts := sin_mul_sin_eq_half_cos_sub (μ * (y - z)) (μ * z)
      have ha : μ * (y - z) - μ * z = μ * (y - 2 * z) := by ring
      have hb : μ * (y - z) + μ * z = μ * y := by ring
      rw [ha, hb] at hts
      calc Q z * Real.sin (μ * (y - z)) * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z))
          = lam ^ (-(1 : ℝ) / 2) * (Q z * (Real.sin (μ * (y - z)) * Real.sin (μ * z))) := by ring
        _ = lam ^ (-(1 : ℝ) / 2) *
              ((1 / 2) * (Q z * Real.cos (μ * (y - 2 * z))) -
                (1 / 2) * Real.cos (μ * y) * Q z) := by rw [hts]; ring
    rw [hcongr, intervalIntegral.integral_sub (hi_cos_shift.const_mul _) (hi_Q.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hvolt := normalized_volterra_eq hp2 hw2 hφ hy
  have hdiff : v y / v'₀ - (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y) -
        (1 / (2 * lam)) * Real.cos (μ * y) * (∫ s in (0 : ℝ)..y, Q s)) =
      (1 / (2 * lam)) * (∫ z in (0 : ℝ)..y, Q z * Real.cos (μ * (y - 2 * z))) +
        lam ^ (-(1 : ℝ) / 2) * (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₁ z) := by
    have hsq := rpow_neg_half_sq hlam_pos
    have h1 : lam ^ (-(1 : ℝ) / 2) * (lam ^ (-(1 : ℝ) / 2) * (1 / 2)) = 1 / (2 * lam) := by
      calc lam ^ (-(1 : ℝ) / 2) * (lam ^ (-(1 : ℝ) / 2) * (1 / 2))
          = (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) * (1 / 2) := by ring
        _ = lam⁻¹ * (1 / 2) := by rw [hsq]
        _ = 1 / (2 * lam) := by ring
    calc v y / v'₀ - (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y) -
            (1 / (2 * lam)) * Real.cos (μ * y) * (∫ s in (0 : ℝ)..y, Q s))
        = lam ^ (-(1 : ℝ) / 2) *
            ((∫ z in (0 : ℝ)..y,
                Q z * Real.sin (μ * (y - z)) * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z))) +
              (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₁ z)) +
            (1 / (2 * lam)) * Real.cos (μ * y) * (∫ s in (0 : ℝ)..y, Q s) := by
          rw [← hsplit]; linarith [hvolt]
      _ = (lam ^ (-(1 : ℝ) / 2) * (lam ^ (-(1 : ℝ) / 2) * (1 / 2))) *
            (∫ z in (0 : ℝ)..y, Q z * Real.cos (μ * (y - 2 * z))) -
            (lam ^ (-(1 : ℝ) / 2) * (lam ^ (-(1 : ℝ) / 2) * (1 / 2))) * Real.cos (μ * y) *
              (∫ z in (0 : ℝ)..y, Q z) +
            lam ^ (-(1 : ℝ) / 2) * (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₁ z) +
            (1 / (2 * lam)) * Real.cos (μ * y) * (∫ s in (0 : ℝ)..y, Q s) := by
          rw [htrig_int]; ring
      _ = (1 / (2 * lam)) * (∫ z in (0 : ℝ)..y, Q z * Real.cos (μ * (y - 2 * z))) +
            lam ^ (-(1 : ℝ) / 2) * (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₁ z) := by
          rw [h1]; ring
  have hcos_bd := abs_integral_mul_cos_sub_two_mul_le hμ_pos hQ_cont hQ_bv hy
  have hrem_bd : |∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₁ z| ≤
      B * supNormOn 0 B Q * (2 * B * supNormOn 0 B Q) * lam⁻¹ := by
    have hpt : ∀ z ∈ Icc 0 y,
        |Q z * Real.sin (μ * (y - z)) * R₁ z| ≤
          supNormOn 0 B Q * ((2 * B * supNormOn 0 B Q) * lam⁻¹) := by
      intro z hz
      rw [abs_mul, abs_mul]
      calc |Q z| * |Real.sin (μ * (y - z))| * |R₁ z|
          ≤ supNormOn 0 B Q * 1 * ((2 * B * supNormOn 0 B Q) * lam⁻¹) := by
            gcongr
            · exact abs_le_supNormOn hQ_cont (hsub hz)
            · exact Real.abs_sin_le_one _
            · exact hR₁_bd z (hsub hz)
        _ = supNormOn 0 B Q * ((2 * B * supNormOn 0 B Q) * lam⁻¹) := by ring
    have h1 := abs_intervalIntegral_le_mul_of_le_const hy.1 hi_rem hpt
    rw [sub_zero] at h1
    calc |∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₁ z|
        ≤ supNormOn 0 B Q * ((2 * B * supNormOn 0 B Q) * lam⁻¹) * y := h1
      _ ≤ supNormOn 0 B Q * ((2 * B * supNormOn 0 B Q) * lam⁻¹) * B := by gcongr; exact hy.2
      _ = B * supNormOn 0 B Q * (2 * B * supNormOn 0 B Q) * lam⁻¹ := by ring
  let K_Q : ℝ := |Q 0| + (eVariationOn Q (Icc 0 B)).toReal
  have hKQ_nn : 0 ≤ K_Q := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  rw [hdiff]
  calc |(1 / (2 * lam)) * (∫ z in (0 : ℝ)..y, Q z * Real.cos (μ * (y - 2 * z))) +
          lam ^ (-(1 : ℝ) / 2) * (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₁ z)|
      ≤ |(1 / (2 * lam)) * (∫ z in (0 : ℝ)..y, Q z * Real.cos (μ * (y - 2 * z)))| +
          |lam ^ (-(1 : ℝ) / 2) * (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₁ z)| :=
        abs_add_le _ _
    _ = (1 / (2 * lam)) * |∫ z in (0 : ℝ)..y, Q z * Real.cos (μ * (y - 2 * z))| +
          lam ^ (-(1 : ℝ) / 2) * |∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₁ z| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity),
          abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
    _ ≤ (1 / (2 * lam)) * (2 * K_Q * μ⁻¹) +
          lam ^ (-(1 : ℝ) / 2) * (B * supNormOn 0 B Q * (2 * B * supNormOn 0 B Q) * lam⁻¹) := by
        gcongr
    _ = (B * supNormOn 0 B Q * (2 * B * supNormOn 0 B Q) + K_Q) *
          (lam⁻¹ * lam ^ (-(1 : ℝ) / 2)) := by
        rw [← rpow_neg_half_eq_inv_sqrt hlam_pos]
        field_simp [hlam_pos.ne']
        ring
    _ = C₂ * lam ^ (-(3 : ℝ) / 2) := by
        rw [← rpow_neg_three_halves_eq hlam_pos]

private lemma integral_pot_mul_cos_sub_two_mul_ibp {B μ y : ℝ} (hB : 0 < B) (hμ : 0 < μ)
    {Q : ℝ → ℝ} (hQ4 : ContDiffOn ℝ 4 Q (Icc 0 B)) (hy : y ∈ Icc 0 B) :
    ∫ z in (0 : ℝ)..y, Q z * Real.cos (μ * (y - 2 * z)) =
      (Q 0 + Q y) * Real.sin (μ * y) / (2 * μ) +
        (1 / (2 * μ)) *
          ∫ z in (0 : ℝ)..y, derivWithin Q (Icc 0 B) z * Real.sin (μ * (y - 2 * z)) := by
  have h2μ : 2 * μ ≠ 0 := (mul_pos two_pos hμ).ne'
  have hQ_cont : ContinuousOn Q (Icc 0 B) := hQ4.continuousOn
  have hQ1 : ContDiffOn ℝ 1 Q (Icc 0 B) := hQ4.of_le (by norm_num)
  have hQ'1 : ContDiffOn ℝ 1 (derivWithin Q (Icc 0 B)) (Icc 0 B) :=
    contDiffOn_one_derivWithin_of_contDiffOn_four hB hQ4
  have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
  let F : ℝ → ℝ := fun z ↦ -Q z * Real.sin (μ * (y - 2 * z)) / (2 * μ)
  have hF_cont : ContinuousOn F (Icc 0 y) :=
    (((hQ_cont.mono hsub).neg.mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub (continuous_const.mul continuous_id)))).continuousOn).div_const _)
  have hF_deriv : ∀ z ∈ Ioo 0 y,
      HasDerivAt F (Q z * Real.cos (μ * (y - 2 * z)) -
        (1 / (2 * μ)) * (derivWithin Q (Icc 0 B) z * Real.sin (μ * (y - 2 * z)))) z := by
    intro z hz
    have hz_icc : z ∈ Icc 0 B := Ioo_subset_Icc_self ⟨hz.1, hz.2.trans_le hy.2⟩
    have hnhds : Icc 0 B ∈ 𝓝 z := Icc_mem_nhds hz.1 (hz.2.trans_le hy.2)
    have hQ_d : HasDerivAt Q (derivWithin Q (Icc 0 B) z) z :=
      ((hQ1.differentiableOn one_ne_zero z hz_icc).hasDerivWithinAt).hasDerivAt hnhds
    have hlin : HasDerivAt (fun s ↦ μ * (y - 2 * s)) (-2 * μ) z := by
      have h1 : HasDerivAt (fun s : ℝ ↦ y - 2 * s) (0 - 2 * 1) z :=
        (hasDerivAt_const z y).sub ((hasDerivAt_id z).const_mul 2)
      have h2 : HasDerivAt (fun s : ℝ ↦ y - 2 * s) (-2) z := h1.congr_deriv (by norm_num)
      simpa [mul_comm] using h2.const_mul μ
    have hsin : HasDerivAt (fun s ↦ Real.sin (μ * (y - 2 * s)))
        (Real.cos (μ * (y - 2 * z)) * (-2 * μ)) z := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (μ * (y - 2 * z))).comp z hlin
    have hF_d : HasDerivAt F
        (((-derivWithin Q (Icc 0 B) z) * Real.sin (μ * (y - 2 * z)) +
          (-Q z) * (Real.cos (μ * (y - 2 * z)) * (-2 * μ))) / (2 * μ)) z :=
      ((hQ_d.neg.mul hsin).div_const (2 * μ))
    refine hF_d.congr_deriv ?_
    field_simp [h2μ]
    ring
  have hi1 : IntervalIntegrable (fun z ↦ Q z * Real.cos (μ * (y - 2 * z))) volume 0 y :=
    ((hQ_cont.mono hsub).mul (Real.continuous_cos.comp (continuous_const.mul
      (continuous_const.sub
        (continuous_const.mul continuous_id)))).continuousOn).intervalIntegrable_of_Icc hy.1
  have hi2 : IntervalIntegrable
      (fun z ↦ (1 / (2 * μ)) * (derivWithin Q (Icc 0 B) z * Real.sin (μ * (y - 2 * z))))
      volume 0 y :=
    (((hQ'1.continuousOn.mono hsub).mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub (continuous_const.mul continuous_id)))).continuousOn).const_mul
      _).intervalIntegrable_of_Icc hy.1
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 hF_cont hF_deriv (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  have hFy : F y = Q y * Real.sin (μ * y) / (2 * μ) := by
    dsimp only [F]
    rw [show μ * (y - 2 * y) = -(μ * y) by ring, Real.sin_neg]
    ring
  have hF0 : F 0 = -Q 0 * Real.sin (μ * y) / (2 * μ) := by
    dsimp only [F]
    simp
  rw [hFy, hF0] at hftc
  have halg : Q y * Real.sin (μ * y) / (2 * μ) - -Q 0 * Real.sin (μ * y) / (2 * μ) =
      (Q 0 + Q y) * Real.sin (μ * y) / (2 * μ) := by ring
  linarith

/-- **Uniform `O(λ^{-2})` Liouville mode asymptotic expansion** (`arXiv:2306.16137`, Section 4,
`eqn:vvv`): when `Q ∈ C⁴([0, B])`, the normalized Liouville mode `v_λ(y) / v'_λ(0)` admits the
three-term asymptotic expansion up to a uniform `O(λ^{-2})` remainder on `[0, B]`. -/
theorem exists_liouvilleMode_smooth_asymptotic {L : ℝ}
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
      ∀ y ∈ Icc 0 B,
        |v y / v'₀ -
          (lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) -
            (1 / (2 * lam)) * Real.cos (Real.sqrt lam * y) * I₁ y +
            (1 / (4 * lam ^ ((3 : ℝ) / 2))) * Real.sin (Real.sqrt lam * y) *
              (-I₂ y + Q 0 + Q y))| ≤
          C * lam ^ (-2 : ℝ) := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  set Q' : ℝ → ℝ := derivWithin Q (Icc 0 B)
  set I₁ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
  set I₂ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s * I₁ s
  have hB : 0 < B := liouvilleLength_pos op
  have hQ_cont : ContinuousOn Q (Icc 0 B) := hQ4.continuousOn
  have hQ1 : ContDiffOn ℝ 1 Q (Icc 0 B) := hQ4.of_le (by norm_num)
  have hQ'1 : ContDiffOn ℝ 1 Q' (Icc 0 B) :=
    contDiffOn_one_derivWithin_of_contDiffOn_four hB hQ4
  have hQ'_bv : BoundedVariationOn Q' (Icc 0 B) :=
    intervalIntegral.boundedVariationOn_of_contDiffOn_one hB.le hQ'1
  have hI₁1 : ContDiffOn ℝ 1 I₁ (Icc 0 B) := contDiffOn_one_primitive hB hQ_cont
  have hQI₁1 : ContDiffOn ℝ 1 (fun z ↦ Q z * I₁ z) (Icc 0 B) := hQ1.mul hI₁1
  have hQI₁_bv : BoundedVariationOn (fun z ↦ Q z * I₁ z) (Icc 0 B) :=
    intervalIntegral.boundedVariationOn_of_contDiffOn_one hB.le hQI₁1
  have hMQ_nn : 0 ≤ supNormOn 0 B Q := supNormOn_nonneg hB.le hQ_cont
  let C₂ : ℝ := B * supNormOn 0 B Q * (2 * B * supNormOn 0 B Q) +
    (|Q 0| + (eVariationOn Q (Icc 0 B)).toReal)
  let K_Q' : ℝ := |Q' 0| + (eVariationOn Q' (Icc 0 B)).toReal
  let K_QI₁ : ℝ := |Q 0 * I₁ 0| + (eVariationOn (fun z ↦ Q z * I₁ z) (Icc 0 B)).toReal
  have hC₂_nn : 0 ≤ C₂ :=
    add_nonneg (by positivity) (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
  have hKQ'_nn : 0 ≤ K_Q' := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hKQI₁_nn : 0 ≤ K_QI₁ := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  let C : ℝ := (1 / 2) * K_Q' + (1 / 2) * K_QI₁ + B * supNormOn 0 B Q * C₂ + 1
  let Λ₀ : ℝ := max ((2 * B * supNormOn 0 B Q) ^ 2 + 1) 1
  refine ⟨C, by positivity, Λ₀, by positivity, ?_⟩
  intro lam φ hlam hφ
  dsimp only
  intro y hy
  have hlam1 : (2 * B * supNormOn 0 B Q) ^ 2 + 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hμ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  set μ : ℝ := Real.sqrt lam
  set v : ℝ → ℝ := liouvilleMode op φ
  set v'₀ : ℝ := derivWithin v (Icc 0 B) 0
  set R₂ : ℝ → ℝ := fun z ↦ v z / v'₀ -
    (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z) - (1 / (2 * lam)) * Real.cos (μ * z) * I₁ z)
  have hR₂_bd := exists_smooth_mode_secondOrder op hp2 hw2 hQ4 hlam1 hφ
  have hv_cont : ContinuousOn v (Icc 0 B) := (hφ.liouvilleMode hp2 hw2).1.continuousOn
  have hR₂_cont : ContinuousOn R₂ (Icc 0 B) :=
    (hv_cont.div_const v'₀).sub ((continuousOn_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).sub
      ((continuousOn_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn).mul hI₁1.continuousOn))
  have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
  have hi_p1 : IntervalIntegrable
      (fun z ↦ Q z * Real.sin (μ * (y - z)) * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z)))
      volume 0 y :=
    (((hQ_cont.mono hsub).mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn).mul (continuousOn_const.mul
      (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn)).intervalIntegrable_of_Icc hy.1
  have hi_p2 : IntervalIntegrable
      (fun z ↦ Q z * Real.sin (μ * (y - z)) * ((1 / (2 * lam)) * Real.cos (μ * z) * I₁ z))
      volume 0 y :=
    (((hQ_cont.mono hsub).mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn).mul ((continuousOn_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hI₁1.continuousOn.mono hsub))).intervalIntegrable_of_Icc hy.1
  have hi_p3 : IntervalIntegrable (fun z ↦ Q z * Real.sin (μ * (y - z)) * R₂ z) volume 0 y :=
    (((hQ_cont.mono hsub).mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn).mul
      (hR₂_cont.mono hsub)).intervalIntegrable_of_Icc hy.1
  have hsplit : ∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * (v z / v'₀) =
      (∫ z in (0 : ℝ)..y,
        Q z * Real.sin (μ * (y - z)) * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z))) -
      (∫ z in (0 : ℝ)..y,
        Q z * Real.sin (μ * (y - z)) * ((1 / (2 * lam)) * Real.cos (μ * z) * I₁ z)) +
      (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z) := by
    rw [← intervalIntegral.integral_sub hi_p1 hi_p2,
      ← intervalIntegral.integral_add (hi_p1.sub hi_p2) hi_p3]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    dsimp only [R₂]
    ring
  have hi_cos_shift : IntervalIntegrable (fun z ↦ Q z * Real.cos (μ * (y - 2 * z))) volume 0 y :=
    ((hQ_cont.mono hsub).mul (Real.continuous_cos.comp (continuous_const.mul
      (continuous_const.sub
        (continuous_const.mul continuous_id)))).continuousOn).intervalIntegrable_of_Icc hy.1
  have hi_Q : IntervalIntegrable Q volume 0 y := (hQ_cont.mono hsub).intervalIntegrable_of_Icc hy.1
  have ht1_eq :
      ∫ z in (0 : ℝ)..y,
        Q z * Real.sin (μ * (y - z)) * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z)) =
      lam ^ (-(1 : ℝ) / 2) * ((1 / 2) * (∫ z in (0 : ℝ)..y, Q z * Real.cos (μ * (y - 2 * z))) -
        (1 / 2) * Real.cos (μ * y) * I₁ y) := by
    have hcongr :
        ∫ z in (0 : ℝ)..y,
          Q z * Real.sin (μ * (y - z)) * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z)) =
        lam ^ (-(1 : ℝ) / 2) *
          ∫ z in (0 : ℝ)..y,
            ((1 / 2) * (Q z * Real.cos (μ * (y - 2 * z))) -
              ((1 / 2) * Real.cos (μ * y)) * Q z) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      have hts := sin_mul_sin_eq_half_cos_sub (μ * (y - z)) (μ * z)
      have ha : μ * (y - z) - μ * z = μ * (y - 2 * z) := by ring
      have hb : μ * (y - z) + μ * z = μ * y := by ring
      rw [ha, hb] at hts
      calc Q z * Real.sin (μ * (y - z)) * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z))
          = lam ^ (-(1 : ℝ) / 2) * (Q z * (Real.sin (μ * (y - z)) * Real.sin (μ * z))) := by ring
        _ = lam ^ (-(1 : ℝ) / 2) *
              ((1 / 2) * (Q z * Real.cos (μ * (y - 2 * z))) -
                (1 / 2) * Real.cos (μ * y) * Q z) := by rw [hts]; ring
    rw [hcongr, intervalIntegral.integral_sub (hi_cos_shift.const_mul _) (hi_Q.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hi_QI₁ : IntervalIntegrable (fun z ↦ Q z * I₁ z) volume 0 y :=
    (hQI₁1.continuousOn.mono hsub).intervalIntegrable_of_Icc hy.1
  have hi_QI₁_shift : IntervalIntegrable
      (fun z ↦ (Q z * I₁ z) * Real.sin (μ * (y - 2 * z))) volume 0 y :=
    ((hQI₁1.continuousOn.mono hsub).mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub
        (continuous_const.mul continuous_id)))).continuousOn).intervalIntegrable_of_Icc hy.1
  have ht2_eq :
      ∫ z in (0 : ℝ)..y,
        Q z * Real.sin (μ * (y - z)) * ((1 / (2 * lam)) * Real.cos (μ * z) * I₁ z) =
      (1 / (2 * lam)) * ((1 / 2) * Real.sin (μ * y) * I₂ y +
        (1 / 2) * ∫ z in (0 : ℝ)..y, (Q z * I₁ z) * Real.sin (μ * (y - 2 * z))) := by
    have hcongr :
        ∫ z in (0 : ℝ)..y,
          Q z * Real.sin (μ * (y - z)) * ((1 / (2 * lam)) * Real.cos (μ * z) * I₁ z) =
        (1 / (2 * lam)) *
          ∫ z in (0 : ℝ)..y,
            (((1 / 2) * Real.sin (μ * y)) * (Q z * I₁ z) +
              (1 / 2) * ((Q z * I₁ z) * Real.sin (μ * (y - 2 * z)))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      have hsc := sin_mul_cos_eq_half_sin_add (μ * (y - z)) (μ * z)
      have ha : μ * (y - z) + μ * z = μ * y := by ring
      have hb : μ * (y - z) - μ * z = μ * (y - 2 * z) := by ring
      rw [ha, hb] at hsc
      calc Q z * Real.sin (μ * (y - z)) * ((1 / (2 * lam)) * Real.cos (μ * z) * I₁ z)
          = (1 / (2 * lam)) *
              ((Q z * I₁ z) * (Real.sin (μ * (y - z)) * Real.cos (μ * z))) := by ring
        _ = (1 / (2 * lam)) *
              (((1 / 2) * Real.sin (μ * y)) * (Q z * I₁ z) +
                (1 / 2) * ((Q z * I₁ z) * Real.sin (μ * (y - 2 * z)))) := by rw [hsc]; ring
    rw [hcongr, intervalIntegral.integral_add (hi_QI₁.const_mul _) (hi_QI₁_shift.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hibp := integral_pot_mul_cos_sub_two_mul_ibp hB hμ_pos hQ4 hy
  have hvolt := normalized_volterra_eq hp2 hw2 hφ hy
  have h_inv_sqrt := rpow_neg_half_eq_inv_sqrt hlam_pos
  have h_rpow32 : lam ^ ((3 : ℝ) / 2) = lam * μ := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 from by norm_num, Real.rpow_add hlam_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h_rpow2 : lam ^ (-2 : ℝ) = (lam * μ)⁻¹ * μ⁻¹ := by
    have hμ2 : μ * μ = lam := Real.mul_self_sqrt hlam_pos.le
    calc lam ^ (-2 : ℝ) = lam⁻¹ * lam⁻¹ := rpow_neg_two_eq hlam_pos
      _ = lam⁻¹ * (μ * μ)⁻¹ := by rw [hμ2]
      _ = lam⁻¹ * (μ⁻¹ * μ⁻¹) := by rw [mul_inv]
      _ = (lam⁻¹ * μ⁻¹) * μ⁻¹ := by ring
      _ = (lam * μ)⁻¹ * μ⁻¹ := by rw [mul_inv]
  have hdiff : v y / v'₀ -
        (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y) -
          (1 / (2 * lam)) * Real.cos (μ * y) * I₁ y +
          (1 / (4 * lam ^ ((3 : ℝ) / 2))) * Real.sin (μ * y) * (-I₂ y + Q 0 + Q y)) =
      (1 / (4 * lam * μ)) *
        (∫ z in (0 : ℝ)..y, Q' z * Real.sin (μ * (y - 2 * z))) -
      (1 / (4 * lam * μ)) *
        (∫ z in (0 : ℝ)..y, (Q z * I₁ z) * Real.sin (μ * (y - 2 * z))) +
      lam ^ (-(1 : ℝ) / 2) *
        (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z) := by
    rw [hvolt, hsplit, ht1_eq, ht2_eq, hibp, h_inv_sqrt, h_rpow32]
    change μ⁻¹ * Real.sin (μ * y) +
        μ⁻¹ * (μ⁻¹ * ((1 / 2) * ((Q 0 + Q y) * Real.sin (μ * y) / (2 * μ) +
          (1 / (2 * μ)) * ∫ z in (0 : ℝ)..y, Q' z * Real.sin (μ * (y - 2 * z))) -
          (1 / 2) * Real.cos (μ * y) * I₁ y) -
        (1 / (2 * lam)) * ((1 / 2) * Real.sin (μ * y) * I₂ y +
          (1 / 2) * ∫ z in (0 : ℝ)..y, (Q z * I₁ z) * Real.sin (μ * (y - 2 * z))) +
        ∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z) -
      (μ⁻¹ * Real.sin (μ * y) -
        (1 / (2 * lam)) * Real.cos (μ * y) * I₁ y +
        (1 / (4 * (lam * μ))) * Real.sin (μ * y) * (-I₂ y + Q 0 + Q y)) = _
    have hμ_sq : μ * μ = lam := Real.mul_self_sqrt hlam_pos.le
    have h1 : μ⁻¹ * (μ⁻¹ * (1 / 2)) = 1 / (2 * lam) := by
      calc μ⁻¹ * (μ⁻¹ * (1 / 2)) = (μ * μ)⁻¹ * (1 / 2) := by ring
        _ = lam⁻¹ * (1 / 2) := by rw [hμ_sq]
        _ = 1 / (2 * lam) := by ring
    have h2 : μ⁻¹ * (μ⁻¹ * ((1 / 2) * (1 / (2 * μ)))) = 1 / (4 * (lam * μ)) := by
      calc μ⁻¹ * (μ⁻¹ * ((1 / 2) * (1 / (2 * μ))))
          = ((μ * μ) * μ)⁻¹ * (1 / 4) := by ring
        _ = (lam * μ)⁻¹ * (1 / 4) := by rw [hμ_sq]
        _ = 1 / (4 * (lam * μ)) := by ring
    have h3 : μ⁻¹ * (1 / (2 * lam)) = 1 / (2 * (lam * μ)) := by
      field_simp [hlam_pos.ne', hμ_pos.ne']
    calc μ⁻¹ * Real.sin (μ * y) +
          μ⁻¹ * (μ⁻¹ * ((1 / 2) * ((Q 0 + Q y) * Real.sin (μ * y) / (2 * μ) +
            (1 / (2 * μ)) * ∫ z in (0 : ℝ)..y, Q' z * Real.sin (μ * (y - 2 * z))) -
            (1 / 2) * Real.cos (μ * y) * I₁ y) -
          (1 / (2 * lam)) * ((1 / 2) * Real.sin (μ * y) * I₂ y +
            (1 / 2) * ∫ z in (0 : ℝ)..y, (Q z * I₁ z) * Real.sin (μ * (y - 2 * z))) +
          ∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z) -
        (μ⁻¹ * Real.sin (μ * y) -
          (1 / (2 * lam)) * Real.cos (μ * y) * I₁ y +
          (1 / (4 * (lam * μ))) * Real.sin (μ * y) * (-I₂ y + Q 0 + Q y))
        = (μ⁻¹ * (μ⁻¹ * ((1 / 2) * (1 / (2 * μ))))) *
            ((Q 0 + Q y) * Real.sin (μ * y) +
              ∫ z in (0 : ℝ)..y, Q' z * Real.sin (μ * (y - 2 * z))) -
          (μ⁻¹ * (μ⁻¹ * (1 / 2))) * Real.cos (μ * y) * I₁ y -
          (μ⁻¹ * (1 / (2 * lam))) * ((1 / 2) * Real.sin (μ * y) * I₂ y +
            (1 / 2) * ∫ z in (0 : ℝ)..y, (Q z * I₁ z) * Real.sin (μ * (y - 2 * z))) +
          μ⁻¹ * (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z) +
          (1 / (2 * lam)) * Real.cos (μ * y) * I₁ y -
          (1 / (4 * (lam * μ))) * Real.sin (μ * y) * (-I₂ y + Q 0 + Q y) := by ring
      _ = (1 / (4 * lam * μ)) *
            (∫ z in (0 : ℝ)..y, Q' z * Real.sin (μ * (y - 2 * z))) -
          (1 / (4 * lam * μ)) *
            (∫ z in (0 : ℝ)..y, (Q z * I₁ z) * Real.sin (μ * (y - 2 * z))) +
          μ⁻¹ * (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z) := by
          have h4 : 1 / (4 * (lam * μ)) = 1 / (4 * lam * μ) := by ring
          have h5 : (1 / (2 * (lam * μ))) * (1 / 2) = 1 / (4 * lam * μ) := by
            field_simp [hlam_pos.ne', hμ_pos.ne']
            ring
          rw [h1, h2, h3, h4]
          calc (1 / (4 * lam * μ)) *
                  ((Q 0 + Q y) * Real.sin (μ * y) +
                    ∫ z in (0 : ℝ)..y, Q' z * Real.sin (μ * (y - 2 * z))) -
                (1 / (2 * lam)) * Real.cos (μ * y) * I₁ y -
                (1 / (2 * (lam * μ))) * ((1 / 2) * Real.sin (μ * y) * I₂ y +
                  (1 / 2) * ∫ z in (0 : ℝ)..y, (Q z * I₁ z) * Real.sin (μ * (y - 2 * z))) +
                μ⁻¹ * (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z) +
                (1 / (2 * lam)) * Real.cos (μ * y) * I₁ y -
                (1 / (4 * lam * μ)) * Real.sin (μ * y) * (-I₂ y + Q 0 + Q y)
              = (1 / (4 * lam * μ)) *
                  ((Q 0 + Q y) * Real.sin (μ * y) +
                    ∫ z in (0 : ℝ)..y, Q' z * Real.sin (μ * (y - 2 * z))) -
                (1 / (2 * lam)) * Real.cos (μ * y) * I₁ y -
                ((1 / (2 * (lam * μ))) * (1 / 2)) * (Real.sin (μ * y) * I₂ y +
                  (∫ z in (0 : ℝ)..y, (Q z * I₁ z) * Real.sin (μ * (y - 2 * z)))) +
                μ⁻¹ * (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z) +
                (1 / (2 * lam)) * Real.cos (μ * y) * I₁ y -
                (1 / (4 * lam * μ)) * Real.sin (μ * y) * (-I₂ y + Q 0 + Q y) := by ring
            _ = _ := by rw [h5]; ring
  have hQ'_osc := abs_integral_mul_sin_sub_two_mul_le hμ_pos hQ'1.continuousOn hQ'_bv hy
  have hQI₁_osc := abs_integral_mul_sin_sub_two_mul_le hμ_pos hQI₁1.continuousOn hQI₁_bv hy
  have hrem_bd : |∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z| ≤
      B * supNormOn 0 B Q * C₂ * lam ^ (-(3 : ℝ) / 2) := by
    have hpt : ∀ z ∈ Icc 0 y,
        |Q z * Real.sin (μ * (y - z)) * R₂ z| ≤ supNormOn 0 B Q * (C₂ * lam ^ (-(3 : ℝ) / 2)) := by
      intro z hz
      rw [abs_mul, abs_mul]
      calc |Q z| * |Real.sin (μ * (y - z))| * |R₂ z|
          ≤ supNormOn 0 B Q * 1 * (C₂ * lam ^ (-(3 : ℝ) / 2)) := by
            gcongr
            · exact abs_le_supNormOn hQ_cont (hsub hz)
            · exact Real.abs_sin_le_one _
            · exact hR₂_bd z (hsub hz)
        _ = supNormOn 0 B Q * (C₂ * lam ^ (-(3 : ℝ) / 2)) := by ring
    have h1 := abs_intervalIntegral_le_mul_of_le_const hy.1 hi_p3 hpt
    rw [sub_zero] at h1
    calc |∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z|
        ≤ supNormOn 0 B Q * (C₂ * lam ^ (-(3 : ℝ) / 2)) * y := h1
      _ ≤ supNormOn 0 B Q * (C₂ * lam ^ (-(3 : ℝ) / 2)) * B := by gcongr; exact hy.2
      _ = B * supNormOn 0 B Q * C₂ * lam ^ (-(3 : ℝ) / 2) := by ring
  rw [hdiff]
  calc |(1 / (4 * lam * μ)) * (∫ z in (0 : ℝ)..y, Q' z * Real.sin (μ * (y - 2 * z))) -
          (1 / (4 * lam * μ)) *
            (∫ z in (0 : ℝ)..y, (Q z * I₁ z) * Real.sin (μ * (y - 2 * z))) +
          lam ^ (-(1 : ℝ) / 2) * (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z)|
      ≤ |(1 / (4 * lam * μ)) * (∫ z in (0 : ℝ)..y, Q' z * Real.sin (μ * (y - 2 * z)))| +
          |(1 / (4 * lam * μ)) *
            (∫ z in (0 : ℝ)..y, (Q z * I₁ z) * Real.sin (μ * (y - 2 * z)))| +
          |lam ^ (-(1 : ℝ) / 2) * (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z)| := by
        calc _ ≤ |(1 / (4 * lam * μ)) * (∫ z in (0 : ℝ)..y, Q' z * Real.sin (μ * (y - 2 * z))) -
                  (1 / (4 * lam * μ)) *
                    (∫ z in (0 : ℝ)..y, (Q z * I₁ z) * Real.sin (μ * (y - 2 * z)))| +
                  |lam ^ (-(1 : ℝ) / 2) *
                    (∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z)| := abs_add_le _ _
          _ ≤ _ := by gcongr; exact abs_sub _ _
    _ = (1 / (4 * lam * μ)) * |∫ z in (0 : ℝ)..y, Q' z * Real.sin (μ * (y - 2 * z))| +
          (1 / (4 * lam * μ)) *
            |∫ z in (0 : ℝ)..y, (Q z * I₁ z) * Real.sin (μ * (y - 2 * z))| +
          lam ^ (-(1 : ℝ) / 2) * |∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * R₂ z| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity),
          abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
    _ ≤ (1 / (4 * lam * μ)) * (2 * K_Q' * μ⁻¹) +
          (1 / (4 * lam * μ)) * (2 * K_QI₁ * μ⁻¹) +
          lam ^ (-(1 : ℝ) / 2) * (B * supNormOn 0 B Q * C₂ * lam ^ (-(3 : ℝ) / 2)) := by
        gcongr
    _ = ((1 / 2) * K_Q' + (1 / 2) * K_QI₁ + B * supNormOn 0 B Q * C₂) * lam ^ (-2 : ℝ) := by
        rw [rpow_neg_three_halves_eq hlam_pos, h_inv_sqrt, h_rpow2]
        field_simp [hlam_pos.ne', hμ_pos.ne']
        ring
    _ ≤ C * lam ^ (-2 : ℝ) := by
        gcongr
        dsimp only [C]
        linarith

end SmoothModeExpansion

end Papers.arxiv_2306_16137

end
