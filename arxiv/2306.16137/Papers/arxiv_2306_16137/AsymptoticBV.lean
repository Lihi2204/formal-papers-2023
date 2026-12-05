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
public import Papers.arxiv_2306_16137.AsymptoticContinuous

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Localization Bounds for Bounded-Variation Potentials

Formalizes the high-frequency (`λ → ∞`) asymptotic analysis of the localization coefficient
`α(φ_λ)` for regular Sturm–Liouville operators when `Q ∈ BV([0, B])` (`Theorem 2`, Part 2, in
`arXiv:2306.16137`).

## Main declarations

* `exists_liouvilleMode_bv_asymptotic`: uniform `O(λ^{-3/2})` asymptotic expansion of
  `v_λ(y) / v'_λ(0)` when `Q ∈ BV([0, B])`.
* `exists_liouvilleMode_sq_integral_bv_bounds`,
  `exists_liouvilleMode_pow_four_integral_bv_bounds`, `asymptotic_locCoeff_bounds_bv`,
  `asymptotic_locCoeff_bounds_bv_of_isWeakEigenpair`: norm asymptotics and Theorem 2, Part 2
  (`Q ∈ BV([0, B])`).

## Source correspondence

Formalizes `main.tex` (`arXiv:2306.16137`), lines 117–129 and
317–338 (`thm:asymptotic`, Part 2).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2306_16137

/-! ### 1. Elementary Integral, Trigonometric, and Power Helpers -/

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

private lemma rpow_neg_five_halves_eq {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-(5 : ℝ) / 2) = lam ^ (-2 : ℤ) * lam ^ (-(1 : ℝ) / 2) := by
  rw [show -(5 : ℝ) / 2 = ((-2 : ℤ) : ℝ) + -(1 : ℝ) / 2 from by norm_num,
    Real.rpow_add hlam, Real.rpow_intCast]

private lemma rpow_neg_half_sq {lam : ℝ} (hlam : 0 < lam) :
    lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2) = lam⁻¹ := by
  rw [rpow_neg_half_eq_inv_sqrt hlam, ← sq, inv_pow, Real.sq_sqrt hlam.le]

private lemma rpow_neg_half_pow_four {lam : ℝ} (hlam : 0 < lam) :
    (lam ^ (-(1 : ℝ) / 2)) ^ 4 = lam ^ (-2 : ℤ) := by
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hlam.le,
    show -(1 : ℝ) / 2 * (4 : ℕ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]

private lemma rpow_neg_three_halves_sq {lam : ℝ} (hlam : 0 < lam) :
    (lam ^ (-(3 : ℝ) / 2)) ^ 2 = lam ^ (-3 : ℤ) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam.le,
    show -(3 : ℝ) / 2 * (2 : ℕ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]

private lemma zpow_neg_two_eq_inv_sq (lam : ℝ) : lam ^ (-2 : ℤ) = (lam⁻¹) ^ 2 := by
  rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow]

private lemma zpow_neg_three_eq_inv_cube (lam : ℝ) : lam ^ (-3 : ℤ) = (lam⁻¹) ^ 3 := by
  rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow]

private lemma lam_sq_mul_zpow_neg_two {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 * lam ^ (-2 : ℤ) = 1 := by
  rw [zpow_neg_two_eq_inv_sq]; field_simp [hlam.ne']

private lemma lam_sq_mul_zpow_neg_three {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 * lam ^ (-3 : ℤ) = lam⁻¹ := by
  rw [zpow_neg_three_eq_inv_cube]; field_simp [hlam.ne']

private lemma rpow_neg_half_le_of_sq_add_one_le {c lam : ℝ} (hc : 0 ≤ c)
    (hlam : c ^ 2 + 1 ≤ lam) :
    c * lam ^ (-(1 : ℝ) / 2) ≤ 1 := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hc_lt : c < Real.sqrt lam := by
    rw [← Real.sqrt_sq hc]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
  rw [rpow_neg_half_eq_inv_sqrt hlam_pos, ← div_eq_mul_inv, div_le_one hsqrt_pos]
  exact hc_lt.le

private lemma rpow_neg_half_le_one {lam : ℝ} (hlam : 1 ≤ lam) :
    lam ^ (-(1 : ℝ) / 2) ≤ 1 := by
  have hpos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  rw [rpow_neg_half_eq_inv_sqrt hpos]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hlam)

private lemma inv_le_rpow_neg_half {lam : ℝ} (hlam : 1 ≤ lam) :
    lam⁻¹ ≤ lam ^ (-(1 : ℝ) / 2) := by
  have hpos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  calc lam⁻¹ = (Real.sqrt lam * Real.sqrt lam)⁻¹ := by rw [Real.mul_self_sqrt hpos.le]
    _ = (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ := mul_inv _ _
    _ ≤ (Real.sqrt lam)⁻¹ * 1 := by
        gcongr; exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hlam)
    _ = lam ^ (-(1 : ℝ) / 2) := by rw [mul_one, rpow_neg_half_eq_inv_sqrt hpos]

private lemma rpow_neg_half_mul_neg_three_halves_le {lam : ℝ} (hlam : 1 ≤ lam) :
    lam ^ (-(1 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2) ≤ lam ^ (-2 : ℤ) := by
  have hpos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  rw [rpow_neg_three_halves_eq hpos, zpow_neg_two_eq_inv_sq, sq]
  calc lam ^ (-(1 : ℝ) / 2) * (lam⁻¹ * lam ^ (-(1 : ℝ) / 2))
      = (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) * lam⁻¹ := by ring
    _ = lam⁻¹ * lam⁻¹ := by rw [rpow_neg_half_sq hpos]
    _ ≤ lam⁻¹ * lam⁻¹ := le_rfl

private lemma div_sub_div_shift_pos {a b c d : ℝ} (hb : b ≠ 0) (hbd : b + d ≠ 0) :
    a / b - (a - c) / (b + d) = (c * b + a * d) / (b * (b + d)) := by
  rw [div_sub_div a (a - c) hb hbd]; congr 1; ring

private lemma div_sub_div_shift_neg {a b c d : ℝ} (hb : b ≠ 0) (hbd : b - d ≠ 0) :
    (a + c) / (b - d) - a / b = (c * b + a * d) / (b * (b - d)) := by
  rw [div_sub_div (a + c) a hbd hb]; ring

private lemma integral_sin_mul_sq {μ B : ℝ} (hμ : 0 < μ) :
    ∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 2 = B / 2 - Real.sin (2 * μ * B) / (4 * μ) := by
  let F : ℝ → ℝ := fun y ↦ y / 2 - Real.sin (2 * μ * y) / (4 * μ)
  have hF_deriv : ∀ y ∈ uIcc (0 : ℝ) B, HasDerivAt F (Real.sin (μ * y) ^ 2) y := by
    intro y _
    have hlin : HasDerivAt (fun s ↦ 2 * μ * s) (2 * μ) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * μ)
    have hsin : HasDerivAt (fun s ↦ Real.sin (2 * μ * s) / (4 * μ))
        (Real.cos (2 * μ * y) * (2 * μ) / (4 * μ)) y :=
      ((Real.hasDerivAt_sin (2 * μ * y)).comp y hlin).div_const (4 * μ)
    refine (((hasDerivAt_id y).div_const 2).sub hsin).congr_deriv ?_
    have hcos : Real.cos (2 * μ * y) = 1 - 2 * Real.sin (μ * y) ^ 2 := by
      rw [show 2 * μ * y = 2 * (μ * y) from by ring, Real.cos_two_mul', Real.cos_sq']; ring
    rw [hcos]; field_simp [hμ.ne']; ring
  have hint : IntervalIntegrable (fun y ↦ Real.sin (μ * y) ^ 2) volume 0 B :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 B
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  have hF0 : F 0 = 0 := by simp [F]
  rw [hftc, hF0, sub_zero]

private lemma integral_sin_mul_pow_four {μ B : ℝ} (hμ : 0 < μ) :
    ∫ y in (0 : ℝ)..B, Real.sin (μ * y) ^ 4 =
      3 * B / 8 + (Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / (32 * μ) := by
  let F : ℝ → ℝ := fun y ↦
    3 * y / 8 + (Real.sin (4 * μ * y) - 8 * Real.sin (2 * μ * y)) / (32 * μ)
  have hF_deriv : ∀ y ∈ uIcc (0 : ℝ) B, HasDerivAt F (Real.sin (μ * y) ^ 4) y := by
    intro y _
    have hlin4 : HasDerivAt (fun s ↦ 4 * μ * s) (4 * μ) y := by
      simpa using (hasDerivAt_id y).const_mul (4 * μ)
    have hlin2 : HasDerivAt (fun s ↦ 2 * μ * s) (2 * μ) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * μ)
    have hsin4 : HasDerivAt (fun s ↦ Real.sin (4 * μ * s))
        (Real.cos (4 * μ * y) * (4 * μ)) y :=
      (Real.hasDerivAt_sin (4 * μ * y)).comp y hlin4
    have hsin2 : HasDerivAt (fun s ↦ Real.sin (2 * μ * s))
        (Real.cos (2 * μ * y) * (2 * μ)) y :=
      (Real.hasDerivAt_sin (2 * μ * y)).comp y hlin2
    have hd := (((hasDerivAt_id y).const_mul 3).div_const 8).add
      ((hsin4.sub (hsin2.const_mul 8)).div_const (32 * μ))
    refine hd.congr_deriv ?_
    have hcos2 : Real.cos (2 * μ * y) = 1 - 2 * Real.sin (μ * y) ^ 2 := by
      rw [show 2 * μ * y = 2 * (μ * y) from by ring, Real.cos_two_mul', Real.cos_sq']; ring
    have hcos4 : Real.cos (4 * μ * y) = 2 * Real.cos (2 * μ * y) ^ 2 - 1 := by
      rw [show 4 * μ * y = 2 * (2 * μ * y) from by ring, Real.cos_two_mul]
    rw [hcos4, hcos2]; field_simp [hμ.ne']; ring
  have hint : IntervalIntegrable (fun y ↦ Real.sin (μ * y) ^ 4) volume 0 B :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 4).intervalIntegrable 0 B
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  have hF0 : F 0 = 0 := by simp [F]
  rw [hftc, hF0, sub_zero]

private lemma abs_sin_four_sub_eight_sin_two_le (x : ℝ) :
    |Real.sin (4 * x) - 8 * Real.sin (2 * x)| ≤ 9 := by
  calc |Real.sin (4 * x) - 8 * Real.sin (2 * x)|
      ≤ |Real.sin (4 * x)| + |8 * Real.sin (2 * x)| := abs_sub _ _
    _ = |Real.sin (4 * x)| + 8 * |Real.sin (2 * x)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    _ ≤ 1 + 8 * 1 := by gcongr <;> exact Real.abs_sin_le_one _
    _ = 9 := by ring

private lemma sin_sub_mul_sin_eq (a b : ℝ) :
    Real.sin (a - b) * Real.sin b =
      -(1 / 2) * Real.cos a + (1 / 2) * Real.cos a * Real.cos (2 * b) +
        (1 / 2) * Real.sin a * Real.sin (2 * b) := by
  rw [Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul]
  have hpyth := Real.sin_sq_add_cos_sq b
  linear_combination (-Real.cos a) * hpyth

private lemma volterraApply_div_const {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (lam : ℝ) (u : ℝ → ℝ) (c y : ℝ) :
    volterraApply op lam (fun z ↦ u z / c) y = volterraApply op lam u y / c := by
  rw [volterraApply_apply, volterraApply_apply, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  ring

private lemma normalized_volterra_eq {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ)
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    let B : ℝ := liouvilleLength op
    let v : ℝ → ℝ := liouvilleMode op φ
    let v'₀ : ℝ := derivWithin v (Icc 0 B) 0
    v y / v'₀ = lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) +
      lam ^ (-(1 : ℝ) / 2) * volterraApply op lam (fun z ↦ v z / v'₀) y := by
  intro B v v'₀
  have hlam : 0 < lam := hφ.pos (hp2.of_le (by norm_num))
  have hv'₀_ne : v'₀ ≠ 0 :=
    derivWithin_liouvilleMode_zero_ne_zero (hp2.of_le (by norm_num)) hφ
  have hvolt := hφ.volterra_eq hp2 hw2 hy
  have h0 : derivWithin v (Icc 0 B) 0 / Real.sqrt lam * Real.sin (Real.sqrt lam * y) =
      derivWithin v (Icc 0 B) 0 * (lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y)) := by
    rw [rpow_neg_half_eq_inv_sqrt hlam]; ring
  rw [modelMode_apply, h0] at hvolt
  rw [volterraApply_div_const]
  calc v y / v'₀ = ((v y - lam ^ (-(1 : ℝ) / 2) * volterraApply op lam v y) +
        lam ^ (-(1 : ℝ) / 2) * volterraApply op lam v y) / v'₀ := by ring
    _ = ((v'₀ * (lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y))) +
        lam ^ (-(1 : ℝ) / 2) * volterraApply op lam v y) / v'₀ := by rw [hvolt]
    _ = lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) +
        lam ^ (-(1 : ℝ) / 2) * (volterraApply op lam v y / v'₀) := by field_simp [hv'₀_ne]

private lemma abs_volterraApply_le {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (lam : ℝ) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 (liouvilleLength op)))
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    |volterraApply op lam u y| ≤
      liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) *
        supNormOn 0 (liouvilleLength op) u := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  have hB : 0 < B := liouvilleLength_pos op
  have hQ_cont : ContinuousOn Q (Icc 0 B) := continuousOn_liouvillePotential op hp2 hw2
  have hMQ_nn : 0 ≤ supNormOn 0 B Q := supNormOn_nonneg hB.le hQ_cont
  have hMu_nn : 0 ≤ supNormOn 0 B u := supNormOn_nonneg hB.le hu
  have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
  have hint : IntervalIntegrable
      (fun z ↦ Q z * Real.sin (Real.sqrt lam * (y - z)) * u z) volume 0 y := by
    have hc : ContinuousOn (fun z ↦ Q z * Real.sin (Real.sqrt lam * (y - z)) * u z) (Icc 0 y) :=
      ((hQ_cont.mono hsub).mul (Real.continuous_sin.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn).mul (hu.mono hsub)
    exact hc.intervalIntegrable_of_Icc hy.1
  rw [volterraApply_apply]
  have hbd := abs_intervalIntegral_le_mul_of_le_const (C := supNormOn 0 B Q * supNormOn 0 B u)
    hy.1 hint fun z hz ↦ by
      rw [abs_mul, abs_mul]
      calc |Q z| * |Real.sin (Real.sqrt lam * (y - z))| * |u z|
          ≤ supNormOn 0 B Q * 1 * supNormOn 0 B u := by
            gcongr
            · exact abs_le_supNormOn hQ_cont (hsub hz)
            · exact Real.abs_sin_le_one _
            · exact abs_le_supNormOn hu (hsub hz)
        _ = supNormOn 0 B Q * supNormOn 0 B u := by ring
  calc |∫ z in (0 : ℝ)..y, Q z * Real.sin (Real.sqrt lam * (y - z)) * u z|
      ≤ supNormOn 0 B Q * supNormOn 0 B u * (y - 0) := hbd
    _ ≤ supNormOn 0 B Q * supNormOn 0 B u * B := by gcongr; linarith [hy.2]
    _ = B * supNormOn 0 B Q * supNormOn 0 B u := by ring

end Helpers

/-! ### 3. Uniform `O(λ^{-3/2})` Liouville Mode Expansion for `Q ∈ BV([0, B])` -/

section BVExpansion

/-- Uniform `O(λ^{-3/2})` asymptotic expansion of the normalized Liouville mode
`v_λ(y) / v'_λ(0)` on `[0, B]` when `liouvillePotential op` has bounded variation on
`[0, B]`. -/
theorem exists_liouvilleMode_bv_asymptotic {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQbv : BoundedVariationOn (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ}, Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      ∀ y ∈ Icc 0 (liouvilleLength op),
        |liouvilleMode op φ y /
            derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0 -
          (lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) -
            (1 / (2 * lam)) * (∫ s in (0 : ℝ)..y, liouvillePotential op s) *
              Real.cos (Real.sqrt lam * y))| ≤
          C * lam ^ (-(3 : ℝ) / 2) := by
  have hB : 0 < liouvilleLength op := liouvilleLength_pos op
  have hQ_cont := continuousOn_liouvillePotential op hp2 hw2
  have hMQ_nn : 0 ≤ supNormOn 0 (liouvilleLength op) (liouvillePotential op) :=
    supNormOn_nonneg hB.le hQ_cont
  obtain ⟨C₁, hC₁, Λ₀, hΛ₀, hfirst⟩ := exists_liouvilleMode_firstOrder_asymptotic op hp2 hw2
  let K_bv : ℝ := |liouvillePotential op 0| +
    (eVariationOn (liouvillePotential op) (Icc 0 (liouvilleLength op))).toReal
  have hK_bv_nn : 0 ≤ K_bv := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  let C_exp : ℝ :=
    K_bv + liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) * C₁ + 1
  refine ⟨C_exp, by positivity, Λ₀, hΛ₀, fun {lam φ} hlam hφ y hy ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛ₀ hlam
  set μ : ℝ := Real.sqrt lam
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hlam_pos
  have hrpow_nn : 0 ≤ lam ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hlam_pos.le _
  let w : ℝ → ℝ := fun z ↦
    liouvilleMode op φ z / derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0
  let r₁ : ℝ → ℝ := fun z ↦ w z - lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z)
  have hφ_cont : ContinuousOn φ (Icc 0 L) :=
    ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have hw_cont : ContinuousOn w (Icc 0 (liouvilleLength op)) :=
    (continuousOn_liouvilleMode op hφ_cont).div_const _
  have hr₁_cont : ContinuousOn r₁ (Icc 0 (liouvilleLength op)) :=
    hw_cont.sub (continuousOn_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
  have hsub_y : Icc 0 y ⊆ Icc 0 (liouvilleLength op) := Icc_subset_Icc_right hy.2
  have hint_Q : IntervalIntegrable (liouvillePotential op) volume 0 y :=
    (hQ_cont.mono hsub_y).intervalIntegrable_of_Icc hy.1
  have hint_Qcos : IntervalIntegrable
      (fun z ↦ liouvillePotential op z * Real.cos (2 * μ * z)) volume 0 y :=
    ((hQ_cont.mono hsub_y).mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hy.1
  have hint_Qsin : IntervalIntegrable
      (fun z ↦ liouvillePotential op z * Real.sin (2 * μ * z)) volume 0 y :=
    ((hQ_cont.mono hsub_y).mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hy.1
  have hint_rem : IntervalIntegrable
      (fun z ↦ liouvillePotential op z * Real.sin (μ * (y - z)) * r₁ z) volume 0 y :=
    (((hQ_cont.mono hsub_y).mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn).mul
        (hr₁_cont.mono hsub_y)).intervalIntegrable_of_Icc hy.1
  have hkernel_split : volterraApply op lam w y =
      lam ^ (-(1 : ℝ) / 2) *
        (-(1 / 2) * Real.cos (μ * y) * (∫ z in (0 : ℝ)..y, liouvillePotential op z) +
          (1 / 2) * Real.cos (μ * y) *
            (∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.cos (2 * μ * z)) +
          (1 / 2) * Real.sin (μ * y) *
            (∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (2 * μ * z))) +
        ∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (μ * (y - z)) * r₁ z := by
    rw [volterraApply_apply]
    have hpt : ∀ z : ℝ,
        liouvillePotential op z * Real.sin (μ * (y - z)) * w z =
          lam ^ (-(1 : ℝ) / 2) *
            ((-(1 / 2) * Real.cos (μ * y)) * liouvillePotential op z +
              ((1 / 2) * Real.cos (μ * y)) * (liouvillePotential op z * Real.cos (2 * μ * z)) +
              ((1 / 2) * Real.sin (μ * y)) * (liouvillePotential op z * Real.sin (2 * μ * z))) +
            liouvillePotential op z * Real.sin (μ * (y - z)) * r₁ z := by
      intro z
      have hwz : w z = lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z) + r₁ z := by dsimp only [r₁]; ring
      have htrig := sin_sub_mul_sin_eq (μ * y) (μ * z)
      rw [show μ * y - μ * z = μ * (y - z) from by ring,
        show 2 * (μ * z) = 2 * μ * z from by ring] at htrig
      rw [hwz]
      calc liouvillePotential op z * Real.sin (μ * (y - z)) *
              (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * z) + r₁ z)
          = lam ^ (-(1 : ℝ) / 2) *
              (liouvillePotential op z * (Real.sin (μ * (y - z)) * Real.sin (μ * z))) +
              liouvillePotential op z * Real.sin (μ * (y - z)) * r₁ z := by ring
        _ = lam ^ (-(1 : ℝ) / 2) *
              ((-(1 / 2) * Real.cos (μ * y)) * liouvillePotential op z +
                ((1 / 2) * Real.cos (μ * y)) *
                  (liouvillePotential op z * Real.cos (2 * μ * z)) +
                ((1 / 2) * Real.sin (μ * y)) *
                  (liouvillePotential op z * Real.sin (2 * μ * z))) +
              liouvillePotential op z * Real.sin (μ * (y - z)) * r₁ z := by rw [htrig]; ring
    rw [intervalIntegral.integral_congr fun z _ ↦ hpt z,
      intervalIntegral.integral_add
        (((hint_Q.const_mul _).add (hint_Qcos.const_mul _)).add (hint_Qsin.const_mul _)
          |>.const_mul _) hint_rem,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((hint_Q.const_mul _).add (hint_Qcos.const_mul _)) (hint_Qsin.const_mul _),
      intervalIntegral.integral_add (hint_Q.const_mul _) (hint_Qcos.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hvolt := normalized_volterra_eq hp2 hw2 hφ hy
  have hrem_eq : liouvilleMode op φ y /
      derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0 -
      (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y) -
        (1 / (2 * lam)) * (∫ s in (0 : ℝ)..y, liouvillePotential op s) * Real.cos (μ * y)) =
      (1 / (2 * lam)) * Real.cos (μ * y) *
          (∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.cos (2 * μ * z)) +
        (1 / (2 * lam)) * Real.sin (μ * y) *
          (∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (2 * μ * z)) +
        lam ^ (-(1 : ℝ) / 2) *
          (∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (μ * (y - z)) * r₁ z) := by
    rw [hvolt]; dsimp only [μ]; rw [hkernel_split]
    have hsq := rpow_neg_half_sq hlam_pos
    calc lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) +
          lam ^ (-(1 : ℝ) / 2) *
            (lam ^ (-(1 : ℝ) / 2) *
                (-(1 / 2) * Real.cos (Real.sqrt lam * y) *
                    (∫ z in (0 : ℝ)..y, liouvillePotential op z) +
                  (1 / 2) * Real.cos (Real.sqrt lam * y) *
                    (∫ z in (0 : ℝ)..y,
                      liouvillePotential op z * Real.cos (2 * Real.sqrt lam * z)) +
                  (1 / 2) * Real.sin (Real.sqrt lam * y) *
                    (∫ z in (0 : ℝ)..y,
                      liouvillePotential op z * Real.sin (2 * Real.sqrt lam * z))) +
              ∫ z in (0 : ℝ)..y,
                liouvillePotential op z * Real.sin (Real.sqrt lam * (y - z)) * r₁ z) -
          (lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) -
            1 / (2 * lam) * (∫ s in (0 : ℝ)..y, liouvillePotential op s) *
              Real.cos (Real.sqrt lam * y))
        = (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) *
            (-(1 / 2) * Real.cos (Real.sqrt lam * y) *
                (∫ z in (0 : ℝ)..y, liouvillePotential op z) +
              (1 / 2) * Real.cos (Real.sqrt lam * y) *
                (∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.cos (2 * Real.sqrt lam * z)) +
              (1 / 2) * Real.sin (Real.sqrt lam * y) *
                (∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (2 * Real.sqrt lam * z))) +
          1 / (2 * lam) * (∫ s in (0 : ℝ)..y, liouvillePotential op s) *
            Real.cos (Real.sqrt lam * y) +
          lam ^ (-(1 : ℝ) / 2) *
            ∫ z in (0 : ℝ)..y,
              liouvillePotential op z * Real.sin (Real.sqrt lam * (y - z)) * r₁ z := by
          ring
      _ = _ := by rw [hsq]; ring
  have h2μ_ne : 2 * μ ≠ 0 := by positivity
  have hfreq : 2 / |2 * μ| = lam ^ (-(1 : ℝ) / 2) := by
    rw [abs_of_pos (by positivity : 0 < 2 * μ), rpow_neg_half_eq_inv_sqrt hlam_pos]
    dsimp only [μ]; field_simp [hμ_pos.ne']
  have hcos_osc : |∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.cos (2 * μ * z)| ≤
      K_bv * lam ^ (-(1 : ℝ) / 2) := by
    have h :=
      intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn_of_mem_Icc h2μ_ne hQbv hy
    rwa [hfreq] at h
  have hsin_osc : |∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (2 * μ * z)| ≤
      K_bv * lam ^ (-(1 : ℝ) / 2) := by
    have h :=
      intervalIntegral.abs_integral_mul_sin_le_of_boundedVariationOn_of_mem_Icc h2μ_ne hQbv hy
    rwa [hfreq] at h
  have hrem_bd : |∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (μ * (y - z)) * r₁ z| ≤
      liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) *
        C₁ * lam⁻¹ := by
    have h1 := abs_intervalIntegral_le_mul_of_le_const
      (C := supNormOn 0 (liouvilleLength op) (liouvillePotential op) * C₁ * lam⁻¹)
      hy.1 hint_rem fun z hz ↦ by
        rw [abs_mul, abs_mul]
        calc |liouvillePotential op z| * |Real.sin (μ * (y - z))| * |r₁ z|
            ≤ supNormOn 0 (liouvilleLength op) (liouvillePotential op) * 1 * (C₁ * lam⁻¹) := by
              gcongr
              · exact abs_le_supNormOn hQ_cont (hsub_y hz)
              · exact Real.abs_sin_le_one _
              · exact hfirst hlam hφ z (hsub_y hz)
          _ = supNormOn 0 (liouvilleLength op) (liouvillePotential op) * C₁ * lam⁻¹ := by ring
    calc |∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (μ * (y - z)) * r₁ z|
        ≤ supNormOn 0 (liouvilleLength op) (liouvillePotential op) * C₁ * lam⁻¹ * (y - 0) := h1
      _ ≤ supNormOn 0 (liouvilleLength op) (liouvillePotential op) * C₁ * lam⁻¹ *
            liouvilleLength op := by gcongr; linarith [hy.2]
      _ = liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) *
            C₁ * lam⁻¹ := by ring
  dsimp only [μ] at hrem_eq hcos_osc hsin_osc hrem_bd
  rw [hrem_eq]
  have hterm1 : |(1 / (2 * lam)) * Real.cos (Real.sqrt lam * y) *
      (∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.cos (2 * Real.sqrt lam * z))| ≤
      (1 / 2) * K_bv * lam ^ (-(3 : ℝ) / 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * lam))]
    calc 1 / (2 * lam) * |Real.cos (Real.sqrt lam * y)| *
          |∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.cos (2 * Real.sqrt lam * z)|
        ≤ 1 / (2 * lam) * 1 * (K_bv * lam ^ (-(1 : ℝ) / 2)) := by
          gcongr; exact Real.abs_cos_le_one _
      _ = (1 / 2) * K_bv * lam ^ (-(3 : ℝ) / 2) := by rw [rpow_neg_three_halves_eq hlam_pos]; ring
  have hterm2 : |(1 / (2 * lam)) * Real.sin (Real.sqrt lam * y) *
      (∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (2 * Real.sqrt lam * z))| ≤
      (1 / 2) * K_bv * lam ^ (-(3 : ℝ) / 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * lam))]
    calc 1 / (2 * lam) * |Real.sin (Real.sqrt lam * y)| *
          |∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (2 * Real.sqrt lam * z)|
        ≤ 1 / (2 * lam) * 1 * (K_bv * lam ^ (-(1 : ℝ) / 2)) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = (1 / 2) * K_bv * lam ^ (-(3 : ℝ) / 2) := by rw [rpow_neg_three_halves_eq hlam_pos]; ring
  have hterm3 : |lam ^ (-(1 : ℝ) / 2) *
      ∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (Real.sqrt lam * (y - z)) * r₁ z| ≤
      liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) * C₁ *
        lam ^ (-(3 : ℝ) / 2) := by
    rw [abs_mul, abs_of_nonneg hrpow_nn]
    calc lam ^ (-(1 : ℝ) / 2) *
          |∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (Real.sqrt lam * (y - z)) * r₁ z|
        ≤ lam ^ (-(1 : ℝ) / 2) *
            (liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) *
              C₁ * lam⁻¹) := by gcongr
      _ = liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) * C₁ *
            lam ^ (-(3 : ℝ) / 2) := by rw [rpow_neg_three_halves_eq hlam_pos]; ring
  have h1 := abs_add_le
    ((1 / (2 * lam)) * Real.cos (Real.sqrt lam * y) *
        ∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.cos (2 * Real.sqrt lam * z))
    ((1 / (2 * lam)) * Real.sin (Real.sqrt lam * y) *
        ∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (2 * Real.sqrt lam * z))
  have h2 := abs_add_le
    (((1 / (2 * lam)) * Real.cos (Real.sqrt lam * y) *
        ∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.cos (2 * Real.sqrt lam * z)) +
      (1 / (2 * lam)) * Real.sin (Real.sqrt lam * y) *
        ∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (2 * Real.sqrt lam * z))
    (lam ^ (-(1 : ℝ) / 2) *
        ∫ z in (0 : ℝ)..y, liouvillePotential op z * Real.sin (Real.sqrt lam * (y - z)) * r₁ z)
  have htot : (1 / 2) * K_bv * lam ^ (-(3 : ℝ) / 2) + (1 / 2) * K_bv * lam ^ (-(3 : ℝ) / 2) +
      liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) * C₁ *
        lam ^ (-(3 : ℝ) / 2) ≤ C_exp * lam ^ (-(3 : ℝ) / 2) := by
    rw [show (1 / 2) * K_bv * lam ^ (-(3 : ℝ) / 2) + (1 / 2) * K_bv * lam ^ (-(3 : ℝ) / 2) +
        liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) * C₁ *
          lam ^ (-(3 : ℝ) / 2) =
      (K_bv + liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) * C₁) *
        lam ^ (-(3 : ℝ) / 2) by ring]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C_exp]; linarith)
      (Real.rpow_nonneg hlam_pos.le _)
  linarith

end BVExpansion

/-! ### 4. `L²`/`L⁴` BV Norm Bounds and Theorem 2, Part 2 (`Q ∈ BV([0, B])`) -/

section BVLocCoeff

private lemma abs_integral_potential_le_lpNormReal_one {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    |∫ s in (0 : ℝ)..y, liouvillePotential op s| ≤
      lpNormReal 1 0 (liouvilleLength op) (liouvillePotential op) := by
  have hB : 0 < liouvilleLength op := liouvilleLength_pos op
  have hint_B : IntervalIntegrable (fun s ↦ |liouvillePotential op s|) volume 0
      (liouvilleLength op) :=
    (continuousOn_liouvillePotential op hp2 hw2).abs.intervalIntegrable_of_Icc hB.le
  rw [lpNormReal_one]
  calc |∫ s in (0 : ℝ)..y, liouvillePotential op s|
      ≤ ∫ s in (0 : ℝ)..y, |liouvillePotential op s| :=
        intervalIntegral.abs_integral_le_integral_abs hy.1
    _ ≤ ∫ s in (0 : ℝ)..liouvilleLength op, |liouvillePotential op s| :=
        intervalIntegral.integral_mono_interval (le_rfl : (0 : ℝ) ≤ 0) hy.1 hy.2
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint_B

private lemma bv_mode_piece_bounds {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {C_exp lam : ℝ} (hC_exp : 0 ≤ C_exp) (hlam : 1 ≤ lam)
    {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ)
    (hexp : ∀ y ∈ Icc 0 (liouvilleLength op),
      |liouvilleMode op φ y / derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0 -
        (lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) -
          (1 / (2 * lam)) * (∫ s in (0 : ℝ)..y, liouvillePotential op s) *
            Real.cos (Real.sqrt lam * y))| ≤ C_exp * lam ^ (-(3 : ℝ) / 2)) :
    let B : ℝ := liouvilleLength op
    let Q : ℝ → ℝ := liouvillePotential op
    let w : ℝ → ℝ := fun y ↦ liouvilleMode op φ y / derivWithin (liouvilleMode op φ) (Icc 0 B) 0
    let I_Q : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
    let A : ℝ → ℝ := fun y ↦ lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y)
    let B₀ : ℝ → ℝ := fun y ↦ -(1 / (2 * lam)) * I_Q y * Real.cos (Real.sqrt lam * y)
    let R : ℝ → ℝ := fun y ↦ w y - (A y + B₀ y)
    let C_S : ℝ := (1 / 2) * lpNormReal 1 0 B Q + C_exp
    ContinuousOn w (Icc 0 B) ∧ ContinuousOn I_Q (Icc 0 B) ∧ ContinuousOn A (Icc 0 B) ∧
      ContinuousOn B₀ (Icc 0 B) ∧ ContinuousOn R (Icc 0 B) ∧
      (∀ y ∈ Icc 0 B, |A y| ≤ lam ^ (-(1 : ℝ) / 2)) ∧
      (∀ y ∈ Icc 0 B, |R y| ≤ C_exp * lam ^ (-(3 : ℝ) / 2)) ∧
      (∀ y ∈ Icc 0 B, |B₀ y + R y| ≤ C_S * lam⁻¹) := by
  intro B Q w I_Q A B₀ R C_S
  have hB : 0 < B := liouvilleLength_pos op
  have hQ1_nn : 0 ≤ lpNormReal 1 0 B Q := lpNormReal_nonneg hB.le Q
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hrpow_nn : 0 ≤ lam ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hlam_pos.le _
  have hrpow_le1 : lam ^ (-(1 : ℝ) / 2) ≤ 1 := rpow_neg_half_le_one hlam
  have hQ_cont : ContinuousOn Q (Icc 0 B) := continuousOn_liouvillePotential op hp2 hw2
  have hφ_cont : ContinuousOn φ (Icc 0 L) :=
    ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have hw_cont : ContinuousOn w (Icc 0 B) :=
    (continuousOn_liouvilleMode op hφ_cont).div_const _
  have hIQ_cont : ContinuousOn I_Q (Icc 0 B) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (hQ_cont.intervalIntegrable_of_Icc hB.le) left_mem_uIcc
    rwa [uIcc_of_le hB.le] at hprim
  have hA_cont : ContinuousOn A (Icc 0 B) :=
    continuousOn_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hB₀_cont : ContinuousOn B₀ (Icc 0 B) :=
    (continuousOn_const.mul hIQ_cont).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hR_cont : ContinuousOn R (Icc 0 B) := hw_cont.sub (hA_cont.add hB₀_cont)
  have hA_bd : ∀ y ∈ Icc 0 B, |A y| ≤ lam ^ (-(1 : ℝ) / 2) := fun y _ ↦ by
    dsimp only [A]; rw [abs_mul, abs_of_nonneg hrpow_nn]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (Real.sqrt lam * y)) hrpow_nn
  have hR_bd : ∀ y ∈ Icc 0 B, |R y| ≤ C_exp * lam ^ (-(3 : ℝ) / 2) := by
    intro y hy
    have he := hexp y hy
    convert he using 2
    dsimp only [R, w, A, B₀]; ring
  have hS_bd : ∀ y ∈ Icc 0 B, |B₀ y + R y| ≤ C_S * lam⁻¹ := by
    intro y hy
    have hIQ_y : |I_Q y| ≤ lpNormReal 1 0 B Q :=
      abs_integral_potential_le_lpNormReal_one op hp2 hw2 hy
    have hB₀_y : |B₀ y| ≤ (1 / 2) * lpNormReal 1 0 B Q * lam⁻¹ := by
      dsimp only [B₀]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * lam))]
      calc 1 / (2 * lam) * |I_Q y| * |Real.cos (Real.sqrt lam * y)|
          ≤ 1 / (2 * lam) * lpNormReal 1 0 B Q * 1 := by
            gcongr; exact Real.abs_cos_le_one _
        _ = (1 / 2) * lpNormReal 1 0 B Q * lam⁻¹ := by ring
    have hR_y : |R y| ≤ C_exp * lam⁻¹ := by
      calc |R y| ≤ C_exp * (lam⁻¹ * lam ^ (-(1 : ℝ) / 2)) := by
            rw [← rpow_neg_three_halves_eq hlam_pos]; exact hR_bd y hy
        _ ≤ C_exp * (lam⁻¹ * 1) := by gcongr
        _ = C_exp * lam⁻¹ := by ring
    calc |B₀ y + R y| ≤ |B₀ y| + |R y| := abs_add_le _ _
      _ ≤ (1 / 2) * lpNormReal 1 0 B Q * lam⁻¹ + C_exp * lam⁻¹ := add_le_add hB₀_y hR_y
      _ = C_S * lam⁻¹ := by dsimp only [C_S]; ring
  exact ⟨hw_cont, hIQ_cont, hA_cont, hB₀_cont, hR_cont, hA_bd, hR_bd, hS_bd⟩

/-- `L²` norm asymptotic bounds (`main.tex:323-325, 330-334`) for `v_λ / v'_λ(0)` when
`Q ∈ BV([0, B])`. -/
theorem exists_liouvilleMode_sq_integral_bv_bounds {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQbv : BoundedVariationOn (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C₂ > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ}, Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      let B : ℝ := liouvilleLength op
      let Q : ℝ → ℝ := liouvillePotential op
      let v : ℝ → ℝ := liouvilleMode op φ
      let v'₀ : ℝ := derivWithin v (Icc 0 B) 0
      B ^ 2 / 4 - B * (1 / 4 + lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2) - C₂ * lam⁻¹ ≤
          lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 2) ^ 2 / v'₀ ^ 4 ∧
        lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 2) ^ 2 / v'₀ ^ 4 ≤
          B ^ 2 / 4 + B * (1 / 4 + lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2) + C₂ * lam⁻¹ := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  have hB : 0 < B := liouvilleLength_pos op
  have hQ1_nn : 0 ≤ lpNormReal 1 0 B Q := lpNormReal_nonneg hB.le Q
  obtain ⟨C_exp, hC_exp, Λ₁, hΛ₁, hexp⟩ := exists_liouvilleMode_bv_asymptotic op hp2 hw2 hQbv
  let C_S : ℝ := (1 / 2) * lpNormReal 1 0 B Q + C_exp
  let C_E2 : ℝ := 2 * C_exp + C_S ^ 2
  let J_max : ℝ := 1 / 4 + lpNormReal 1 0 B Q * B
  let C₂ : ℝ := B ^ 2 * C_E2 + (J_max + B * C_E2) ^ 2 + 1
  refine ⟨C₂, by positivity, max Λ₁ 1, by positivity, fun {lam φ} hlam hφ ↦ ?_⟩
  dsimp only
  have hlam₁ : Λ₁ ≤ lam := (le_max_left _ _).trans hlam
  have hlam_ge1 : 1 ≤ lam := (le_max_right _ _).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  set μ : ℝ := Real.sqrt lam
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hlam_pos
  have hrpow_nn : 0 ≤ lam ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hlam_pos.le _
  have hinv_le : lam⁻¹ ≤ lam ^ (-(1 : ℝ) / 2) := inv_le_rpow_neg_half hlam_ge1
  set v : ℝ → ℝ := liouvilleMode op φ
  set v'₀ : ℝ := derivWithin v (Icc 0 B) 0
  let w : ℝ → ℝ := fun y ↦ v y / v'₀
  let I_Q : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
  let A : ℝ → ℝ := fun y ↦ lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y)
  let B₀ : ℝ → ℝ := fun y ↦ -(1 / (2 * lam)) * I_Q y * Real.cos (μ * y)
  let R : ℝ → ℝ := fun y ↦ w y - (A y + B₀ y)
  obtain ⟨hw_cont, hIQ_cont, hA_cont, hB₀_cont, _, hAy, hR_bd, hS_bd⟩ :=
    bv_mode_piece_bounds op hp2 hw2 hC_exp.le hlam_ge1 hφ (hexp hlam₁ hφ)
  let E₂ : ℝ → ℝ := fun y ↦ w y ^ 2 - (A y ^ 2 + 2 * A y * B₀ y)
  have hE₂_cont : ContinuousOn E₂ (Icc 0 B) :=
    (hw_cont.pow 2).sub ((hA_cont.pow 2).add ((continuousOn_const.mul hA_cont).mul hB₀_cont))
  have hE₂_bd : ∀ y ∈ Icc 0 B, |E₂ y| ≤ C_E2 * lam ^ (-2 : ℤ) := by
    intro y hy
    have hE₂_eq : E₂ y = 2 * A y * R y + (B₀ y + R y) ^ 2 := by
      have hw_eq : w y = A y + B₀ y + R y := by dsimp only [R]; ring
      dsimp only [E₂]; rw [hw_eq]; ring
    rw [hE₂_eq]
    calc |2 * A y * R y + (B₀ y + R y) ^ 2|
        ≤ |2 * A y * R y| + |(B₀ y + R y) ^ 2| := abs_add_le _ _
      _ = 2 * |A y| * |R y| + |B₀ y + R y| ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      _ ≤ 2 * lam ^ (-(1 : ℝ) / 2) * (C_exp * lam ^ (-(3 : ℝ) / 2)) + (C_S * lam⁻¹) ^ 2 := by
          gcongr
          · exact hAy y hy
          · exact hR_bd y hy
          · exact hS_bd y hy
      _ = 2 * C_exp * (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2)) + C_S ^ 2 * (lam⁻¹) ^ 2 := by
          ring
      _ ≤ 2 * C_exp * lam ^ (-2 : ℤ) + C_S ^ 2 * lam ^ (-2 : ℤ) := by
          have h1 : lam ^ (-(1 : ℝ) / 2) * lam ^ (-(3 : ℝ) / 2) ≤ lam ^ (-2 : ℤ) :=
            rpow_neg_half_mul_neg_three_halves_le hlam_ge1
          have h2 : (lam⁻¹) ^ 2 ≤ lam ^ (-2 : ℤ) := by rw [zpow_neg_two_eq_inv_sq]
          gcongr
      _ = C_E2 * lam ^ (-2 : ℤ) := by dsimp only [C_E2]; ring
  let J₂ : ℝ := (1 / 4) * Real.sin (2 * μ * B) +
    ∫ y in (0 : ℝ)..B, I_Q y * Real.sin (μ * y) * Real.cos (μ * y)
  have hJ₂_bd : |J₂| ≤ J_max := by
    have hint_J : IntervalIntegrable
        (fun y ↦ I_Q y * Real.sin (μ * y) * Real.cos (μ * y)) volume 0 B :=
      ((hIQ_cont.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn).mul
          (Real.continuous_cos.comp
            (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hB.le
    have hJ_int := abs_intervalIntegral_le_mul_of_le_const (C := lpNormReal 1 0 B Q)
      hB.le hint_J fun y hy ↦ by
        rw [abs_mul, abs_mul]
        calc |I_Q y| * |Real.sin (μ * y)| * |Real.cos (μ * y)|
            ≤ lpNormReal 1 0 B Q * 1 * 1 := by
              gcongr
              · exact abs_integral_potential_le_lpNormReal_one op hp2 hw2 hy
              · exact Real.abs_sin_le_one _
              · exact Real.abs_cos_le_one _
          _ = lpNormReal 1 0 B Q := by ring
    dsimp only [J₂, J_max]
    calc |(1 / 4) * Real.sin (2 * μ * B) +
            ∫ y in (0 : ℝ)..B, I_Q y * Real.sin (μ * y) * Real.cos (μ * y)|
        ≤ |(1 / 4) * Real.sin (2 * μ * B)| +
            |∫ y in (0 : ℝ)..B, I_Q y * Real.sin (μ * y) * Real.cos (μ * y)| := abs_add_le _ _
      _ ≤ (1 / 4) * 1 + lpNormReal 1 0 B Q * (B - 0) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          gcongr; exact Real.abs_sin_le_one _
      _ = 1 / 4 + lpNormReal 1 0 B Q * B := by ring
  let ℰ₂ : ℝ := ∫ y in (0 : ℝ)..B, E₂ y
  have hℰ₂_bd : |ℰ₂| ≤ B * C_E2 * lam ^ (-2 : ℤ) := by
    have h1 := abs_intervalIntegral_le_mul_of_le_const (C := C_E2 * lam ^ (-2 : ℤ))
      hB.le (hE₂_cont.intervalIntegrable_of_Icc hB.le) hE₂_bd
    calc |ℰ₂| ≤ C_E2 * lam ^ (-2 : ℤ) * (B - 0) := h1
      _ = B * C_E2 * lam ^ (-2 : ℤ) := by ring
  have hIw2_eq : ∫ y in (0 : ℝ)..B, w y ^ 2 =
      lam⁻¹ * (B / 2) - lam ^ (-(3 : ℝ) / 2) * J₂ + ℰ₂ := by
    have hw2_split : ∀ y : ℝ, w y ^ 2 = (A y ^ 2 + 2 * A y * B₀ y) + E₂ y := fun y ↦ by
      dsimp only [E₂]; ring
    have hi_A2 : IntervalIntegrable (fun y ↦ A y ^ 2) volume 0 B :=
      (hA_cont.pow 2).intervalIntegrable_of_Icc hB.le
    have hi_2AB : IntervalIntegrable (fun y ↦ 2 * A y * B₀ y) volume 0 B :=
      ((continuousOn_const.mul hA_cont).mul hB₀_cont).intervalIntegrable_of_Icc hB.le
    have hi_E2 : IntervalIntegrable E₂ volume 0 B := hE₂_cont.intervalIntegrable_of_Icc hB.le
    rw [intervalIntegral.integral_congr fun y _ ↦ hw2_split y,
      intervalIntegral.integral_add (hi_A2.add hi_2AB) hi_E2,
      intervalIntegral.integral_add hi_A2 hi_2AB]
    have hIA2 : ∫ y in (0 : ℝ)..B, A y ^ 2 =
        lam⁻¹ * (B / 2 - Real.sin (2 * μ * B) / (4 * μ)) := by
      have hpt : ∀ y : ℝ, A y ^ 2 = lam⁻¹ * Real.sin (μ * y) ^ 2 := fun y ↦ by
        dsimp only [A]; rw [mul_pow, sq, rpow_neg_half_sq hlam_pos]
      simp_rw [hpt, intervalIntegral.integral_const_mul, integral_sin_mul_sq hμ_pos]
    have hI2AB : ∫ y in (0 : ℝ)..B, 2 * A y * B₀ y =
        -lam ^ (-(3 : ℝ) / 2) *
          ∫ y in (0 : ℝ)..B, I_Q y * Real.sin (μ * y) * Real.cos (μ * y) := by
      have hpt : ∀ y : ℝ, 2 * A y * B₀ y =
          (-lam ^ (-(3 : ℝ) / 2)) * (I_Q y * Real.sin (μ * y) * Real.cos (μ * y)) := fun y ↦ by
        dsimp only [A, B₀]; rw [rpow_neg_three_halves_eq hlam_pos]; ring
      simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [hIA2, hI2AB]
    dsimp only [J₂, ℰ₂]
    have hsin_alg : lam⁻¹ * (Real.sin (2 * μ * B) / (4 * μ)) =
        lam ^ (-(3 : ℝ) / 2) * ((1 / 4) * Real.sin (2 * μ * B)) := by
      rw [rpow_neg_three_halves_eq hlam_pos, rpow_neg_half_eq_inv_sqrt hlam_pos]
      dsimp only [μ]; ring
    linarith
  have hmain_sq : |lam ^ 2 * (∫ y in (0 : ℝ)..B, w y ^ 2) ^ 2 -
      (B ^ 2 / 4 - B * J₂ * lam ^ (-(1 : ℝ) / 2))| ≤ C₂ * lam⁻¹ := by
    let δ : ℝ := -lam ^ (-(3 : ℝ) / 2) * J₂ + ℰ₂
    have hδ_bd : |δ| ≤ (J_max + B * C_E2) * lam ^ (-(3 : ℝ) / 2) := by
      have hℰ₂' : |ℰ₂| ≤ B * C_E2 * lam ^ (-(3 : ℝ) / 2) := by
        calc |ℰ₂| ≤ B * C_E2 * (lam⁻¹ * lam⁻¹) := by
              rw [zpow_neg_two_eq_inv_sq, sq] at hℰ₂_bd; exact hℰ₂_bd
          _ ≤ B * C_E2 * (lam⁻¹ * lam ^ (-(1 : ℝ) / 2)) := by gcongr
          _ = B * C_E2 * lam ^ (-(3 : ℝ) / 2) := by rw [rpow_neg_three_halves_eq hlam_pos]
      calc |-lam ^ (-(3 : ℝ) / 2) * J₂ + ℰ₂|
          ≤ |-lam ^ (-(3 : ℝ) / 2) * J₂| + |ℰ₂| := abs_add_le _ _
        _ ≤ lam ^ (-(3 : ℝ) / 2) * J_max + B * C_E2 * lam ^ (-(3 : ℝ) / 2) := by
            rw [abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]; gcongr
        _ = (J_max + B * C_E2) * lam ^ (-(3 : ℝ) / 2) := by ring
    have hsq_eq : lam ^ 2 * (∫ y in (0 : ℝ)..B, w y ^ 2) ^ 2 -
        (B ^ 2 / 4 - B * J₂ * lam ^ (-(1 : ℝ) / 2)) =
        lam ^ 2 * (lam⁻¹ * B * ℰ₂ + δ ^ 2) := by
      have hIw2' : ∫ y in (0 : ℝ)..B, w y ^ 2 = lam⁻¹ * (B / 2) + δ := by dsimp only [δ]; linarith
      rw [hIw2']
      have hlam_alg : lam ^ 2 * (lam⁻¹ * B * (-lam ^ (-(3 : ℝ) / 2) * J₂)) =
          -B * J₂ * lam ^ (-(1 : ℝ) / 2) := by
        rw [rpow_neg_three_halves_eq hlam_pos]; field_simp [hlam_pos.ne']
      calc lam ^ 2 * (lam⁻¹ * (B / 2) + δ) ^ 2 - (B ^ 2 / 4 - B * J₂ * lam ^ (-(1 : ℝ) / 2))
          = (lam ^ 2 * (lam⁻¹) ^ 2) * (B ^ 2 / 4) +
              lam ^ 2 * (lam⁻¹ * B * (-lam ^ (-(3 : ℝ) / 2) * J₂ + ℰ₂)) +
              lam ^ 2 * δ ^ 2 - B ^ 2 / 4 + B * J₂ * lam ^ (-(1 : ℝ) / 2) := by
              dsimp only [δ]; ring
        _ = B ^ 2 / 4 + lam ^ 2 * (lam⁻¹ * B * (-lam ^ (-(3 : ℝ) / 2) * J₂)) +
              lam ^ 2 * (lam⁻¹ * B * ℰ₂) + lam ^ 2 * δ ^ 2 - B ^ 2 / 4 +
              B * J₂ * lam ^ (-(1 : ℝ) / 2) := by
              have h1 : lam ^ 2 * (lam⁻¹) ^ 2 = 1 := by field_simp [hlam_pos.ne']
              rw [h1]; ring
        _ = lam ^ 2 * (lam⁻¹ * B * ℰ₂ + δ ^ 2) := by rw [hlam_alg]; ring
    have hδ_sq : |δ ^ 2| ≤ (J_max + B * C_E2) ^ 2 * lam ^ (-3 : ℤ) := by
      rw [abs_pow]
      calc |δ| ^ 2 ≤ ((J_max + B * C_E2) * lam ^ (-(3 : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg δ) hδ_bd 2
        _ = (J_max + B * C_E2) ^ 2 * lam ^ (-3 : ℤ) := by
            rw [mul_pow, rpow_neg_three_halves_sq hlam_pos]
    rw [hsq_eq, abs_mul, abs_of_pos (sq_pos_of_pos hlam_pos)]
    calc lam ^ 2 * |lam⁻¹ * B * ℰ₂ + δ ^ 2|
        ≤ lam ^ 2 * (|lam⁻¹ * B * ℰ₂| + |δ ^ 2|) := by gcongr; exact abs_add_le _ _
      _ ≤ lam ^ 2 * (lam⁻¹ * B * (B * C_E2 * lam ^ (-2 : ℤ)) +
            (J_max + B * C_E2) ^ 2 * lam ^ (-3 : ℤ)) := by
          gcongr
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hlam_pos), abs_of_pos hB]; gcongr
      _ = B ^ 2 * C_E2 * (lam ^ 2 * lam ^ (-2 : ℤ)) * lam⁻¹ +
            (J_max + B * C_E2) ^ 2 * (lam ^ 2 * lam ^ (-3 : ℤ)) := by ring
      _ = (B ^ 2 * C_E2 + (J_max + B * C_E2) ^ 2) * lam⁻¹ := by
          rw [lam_sq_mul_zpow_neg_two hlam_pos, lam_sq_mul_zpow_neg_three hlam_pos]; ring
      _ ≤ C₂ * lam⁻¹ := by
          have hC₂_ge : B ^ 2 * C_E2 + (J_max + B * C_E2) ^ 2 ≤ C₂ := by dsimp only [C₂]; linarith
          gcongr
  have hw_int : (∫ y in (0 : ℝ)..B, w y ^ 2) ^ 2 =
      (∫ y in (0 : ℝ)..B, v y ^ 2) ^ 2 / v'₀ ^ 4 := by
    have hpt : ∀ y : ℝ, w y ^ 2 = v y ^ 2 / v'₀ ^ 2 := fun y ↦ by dsimp only [w]; ring
    simp_rw [hpt, intervalIntegral.integral_div]; ring
  rw [mul_div_assoc, ← hw_int]
  have hJ_mul : |B * J₂ * lam ^ (-(1 : ℝ) / 2)| ≤
      B * J_max * lam ^ (-(1 : ℝ) / 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hB, abs_of_nonneg hrpow_nn]; gcongr
  have hmain_abs := abs_le.mp hmain_sq
  have hJ_abs := abs_le.mp hJ_mul
  refine ⟨by dsimp only [J_max] at hJ_abs; linarith [hmain_abs.1, hJ_abs.2],
    by dsimp only [J_max] at hJ_abs; linarith [hmain_abs.2, hJ_abs.1]⟩

/-- `L⁴` norm asymptotic bounds (`main.tex:327-329, 335-338`) for `v_λ / v'_λ(0)` when
`Q ∈ BV([0, B])`. -/
theorem exists_liouvilleMode_pow_four_integral_bv_bounds {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQbv : BoundedVariationOn (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C₄ > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ}, Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      let B : ℝ := liouvilleLength op
      let Q : ℝ → ℝ := liouvillePotential op
      let v : ℝ → ℝ := liouvilleMode op φ
      let v'₀ : ℝ := derivWithin v (Icc 0 B) 0
      3 * B / 8 - (9 / 32 + 2 * lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2) - C₄ * lam⁻¹ ≤
          lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 4) / v'₀ ^ 4 ∧
        lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 4) / v'₀ ^ 4 ≤
          3 * B / 8 + (9 / 32 + 2 * lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2) +
            C₄ * lam⁻¹ := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  have hB : 0 < B := liouvilleLength_pos op
  have hQ1_nn : 0 ≤ lpNormReal 1 0 B Q := lpNormReal_nonneg hB.le Q
  obtain ⟨C_exp, hC_exp, Λ₁, hΛ₁, hexp⟩ := exists_liouvilleMode_bv_asymptotic op hp2 hw2 hQbv
  let C_S : ℝ := (1 / 2) * lpNormReal 1 0 B Q + C_exp
  let C_E4 : ℝ := 4 * C_exp + 6 * C_S ^ 2 + 4 * C_S ^ 3 + C_S ^ 4
  let C₄ : ℝ := B * C_E4 + 1
  refine ⟨C₄, by positivity, max Λ₁ 1, by positivity, fun {lam φ} hlam hφ ↦ ?_⟩
  dsimp only
  have hlam₁ : Λ₁ ≤ lam := (le_max_left _ _).trans hlam
  have hlam_ge1 : 1 ≤ lam := (le_max_right _ _).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  set μ : ℝ := Real.sqrt lam
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hlam_pos
  have hrpow_nn : 0 ≤ lam ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hlam_pos.le _
  have hrpow_le1 : lam ^ (-(1 : ℝ) / 2) ≤ 1 := rpow_neg_half_le_one hlam_ge1
  have hinv_le1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam_ge1
  set v : ℝ → ℝ := liouvilleMode op φ
  set v'₀ : ℝ := derivWithin v (Icc 0 B) 0
  let w : ℝ → ℝ := fun y ↦ v y / v'₀
  let I_Q : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, Q s
  let A : ℝ → ℝ := fun y ↦ lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y)
  let B₀ : ℝ → ℝ := fun y ↦ -(1 / (2 * lam)) * I_Q y * Real.cos (μ * y)
  let R : ℝ → ℝ := fun y ↦ w y - (A y + B₀ y)
  obtain ⟨hw_cont, hIQ_cont, hA_cont, hB₀_cont, _, hAy, hR_bd, hS_bd⟩ :=
    bv_mode_piece_bounds op hp2 hw2 hC_exp.le hlam_ge1 hφ (hexp hlam₁ hφ)
  let E₄ : ℝ → ℝ := fun y ↦ w y ^ 4 - (A y ^ 4 + 4 * A y ^ 3 * B₀ y)
  have hE₄_cont : ContinuousOn E₄ (Icc 0 B) :=
    (hw_cont.pow 4).sub
      ((hA_cont.pow 4).add ((continuousOn_const.mul (hA_cont.pow 3)).mul hB₀_cont))
  have hE₄_bd : ∀ y ∈ Icc 0 B, |E₄ y| ≤ C_E4 * lam ^ (-3 : ℤ) := by
    intro y hy
    have hE₄_eq : E₄ y =
        4 * A y ^ 3 * R y + 6 * A y ^ 2 * (B₀ y + R y) ^ 2 +
          4 * A y * (B₀ y + R y) ^ 3 + (B₀ y + R y) ^ 4 := by
      have hw_eq : w y = A y + (B₀ y + R y) := by dsimp only [R]; ring
      dsimp only [E₄]; rw [hw_eq]; ring
    have hAy2 : |A y ^ 2| ≤ lam⁻¹ := by
      rw [abs_pow]
      calc |A y| ^ 2 ≤ (lam ^ (-(1 : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hAy y hy) 2
        _ = lam⁻¹ := by rw [sq, rpow_neg_half_sq hlam_pos]
    have hAy3 : |A y ^ 3| ≤ lam ^ (-(3 : ℝ) / 2) := by
      rw [abs_pow]
      calc |A y| ^ 3 ≤ (lam ^ (-(1 : ℝ) / 2)) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) (hAy y hy) 3
        _ = (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) * lam ^ (-(1 : ℝ) / 2) := by ring
        _ = lam ^ (-(3 : ℝ) / 2) := by
            rw [rpow_neg_half_sq hlam_pos, rpow_neg_three_halves_eq hlam_pos]
    have hlam3_c : lam ^ (-(1 : ℝ) / 2) * (lam⁻¹) ^ 3 ≤ lam ^ (-3 : ℤ) := by
      rw [zpow_neg_three_eq_inv_cube]
      simpa using mul_le_mul_of_nonneg_right hrpow_le1 (by positivity)
    have hlam3_d : (lam⁻¹) ^ 4 ≤ lam ^ (-3 : ℤ) := by
      rw [zpow_neg_three_eq_inv_cube]
      calc (lam⁻¹) ^ 4 = (lam⁻¹) ^ 3 * lam⁻¹ := by ring
        _ ≤ (lam⁻¹) ^ 3 * 1 := by gcongr
        _ = (lam⁻¹) ^ 3 := mul_one _
    rw [hE₄_eq]
    have htri : |4 * A y ^ 3 * R y + 6 * A y ^ 2 * (B₀ y + R y) ^ 2 +
        4 * A y * (B₀ y + R y) ^ 3 + (B₀ y + R y) ^ 4| ≤
        |4 * A y ^ 3 * R y| + |6 * A y ^ 2 * (B₀ y + R y) ^ 2| +
          |4 * A y * (B₀ y + R y) ^ 3| + |(B₀ y + R y) ^ 4| := by
      calc |4 * A y ^ 3 * R y + 6 * A y ^ 2 * (B₀ y + R y) ^ 2 +
              4 * A y * (B₀ y + R y) ^ 3 + (B₀ y + R y) ^ 4|
          ≤ |4 * A y ^ 3 * R y + 6 * A y ^ 2 * (B₀ y + R y) ^ 2 +
              4 * A y * (B₀ y + R y) ^ 3| + |(B₀ y + R y) ^ 4| := abs_add_le _ _
        _ ≤ |4 * A y ^ 3 * R y + 6 * A y ^ 2 * (B₀ y + R y) ^ 2| +
              |4 * A y * (B₀ y + R y) ^ 3| + |(B₀ y + R y) ^ 4| := by gcongr; exact abs_add_le _ _
        _ ≤ |4 * A y ^ 3 * R y| + |6 * A y ^ 2 * (B₀ y + R y) ^ 2| +
              |4 * A y * (B₀ y + R y) ^ 3| + |(B₀ y + R y) ^ 4| := by gcongr; exact abs_add_le _ _
    have ht1 : |4 * A y ^ 3 * R y| ≤ 4 * C_exp * lam ^ (-3 : ℤ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc 4 * |A y ^ 3| * |R y|
          ≤ 4 * lam ^ (-(3 : ℝ) / 2) * (C_exp * lam ^ (-(3 : ℝ) / 2)) := by
            gcongr; exact hR_bd y hy
        _ = 4 * C_exp * (lam ^ (-(3 : ℝ) / 2)) ^ 2 := by ring
        _ = 4 * C_exp * lam ^ (-3 : ℤ) := by rw [rpow_neg_three_halves_sq hlam_pos]
    have ht2 : |6 * A y ^ 2 * (B₀ y + R y) ^ 2| ≤ 6 * C_S ^ 2 * lam ^ (-3 : ℤ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow, abs_pow]
      calc 6 * |A y| ^ 2 * |B₀ y + R y| ^ 2
          ≤ 6 * lam⁻¹ * (C_S * lam⁻¹) ^ 2 := by
            have h2 := pow_le_pow_left₀ (abs_nonneg _) (hS_bd y hy) 2
            have hAy2' : |A y| ^ 2 ≤ lam⁻¹ := by simpa [abs_pow] using hAy2
            gcongr
        _ = 6 * C_S ^ 2 * (lam⁻¹) ^ 3 := by ring
        _ = 6 * C_S ^ 2 * lam ^ (-3 : ℤ) := by rw [zpow_neg_three_eq_inv_cube]
    have ht3 : |4 * A y * (B₀ y + R y) ^ 3| ≤ 4 * C_S ^ 3 * lam ^ (-3 : ℤ) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
      calc 4 * |A y| * |B₀ y + R y| ^ 3
          ≤ 4 * lam ^ (-(1 : ℝ) / 2) * (C_S * lam⁻¹) ^ 3 := by
            have h3 := pow_le_pow_left₀ (abs_nonneg _) (hS_bd y hy) 3
            have hA := hAy y hy; gcongr
        _ = 4 * C_S ^ 3 * (lam ^ (-(1 : ℝ) / 2) * (lam⁻¹) ^ 3) := by ring
        _ ≤ 4 * C_S ^ 3 * lam ^ (-3 : ℤ) := by gcongr
    have ht4 : |(B₀ y + R y) ^ 4| ≤ C_S ^ 4 * lam ^ (-3 : ℤ) := by
      rw [abs_pow]
      calc |B₀ y + R y| ^ 4 ≤ (C_S * lam⁻¹) ^ 4 :=
            pow_le_pow_left₀ (abs_nonneg _) (hS_bd y hy) 4
        _ = C_S ^ 4 * (lam⁻¹) ^ 4 := by ring
        _ ≤ C_S ^ 4 * lam ^ (-3 : ℤ) := by gcongr
    calc |4 * A y ^ 3 * R y + 6 * A y ^ 2 * (B₀ y + R y) ^ 2 +
            4 * A y * (B₀ y + R y) ^ 3 + (B₀ y + R y) ^ 4|
        ≤ 4 * C_exp * lam ^ (-3 : ℤ) + 6 * C_S ^ 2 * lam ^ (-3 : ℤ) +
            4 * C_S ^ 3 * lam ^ (-3 : ℤ) + C_S ^ 4 * lam ^ (-3 : ℤ) := by linarith
      _ = C_E4 * lam ^ (-3 : ℤ) := by dsimp only [C_E4]; ring
  let J₄ : ℝ := (Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / 32 -
    2 * ∫ y in (0 : ℝ)..B, I_Q y * Real.sin (μ * y) ^ 3 * Real.cos (μ * y)
  have hJ₄_bd : |J₄| ≤ 9 / 32 + 2 * lpNormReal 1 0 B Q * B := by
    have hint_J : IntervalIntegrable
        (fun y ↦ I_Q y * Real.sin (μ * y) ^ 3 * Real.cos (μ * y)) volume 0 B :=
      ((hIQ_cont.mul ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).pow 3).continuousOn).mul
          (Real.continuous_cos.comp
            (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hB.le
    have hJ_int := abs_intervalIntegral_le_mul_of_le_const (C := lpNormReal 1 0 B Q)
      hB.le hint_J fun y hy ↦ by
        rw [abs_mul, abs_mul, abs_pow]
        calc |I_Q y| * |Real.sin (μ * y)| ^ 3 * |Real.cos (μ * y)|
            ≤ lpNormReal 1 0 B Q * 1 ^ 3 * 1 := by
              gcongr
              · exact abs_integral_potential_le_lpNormReal_one op hp2 hw2 hy
              · exact Real.abs_sin_le_one _
              · exact Real.abs_cos_le_one _
          _ = lpNormReal 1 0 B Q := by ring
    dsimp only [J₄]
    calc |(Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / 32 -
            2 * ∫ y in (0 : ℝ)..B, I_Q y * Real.sin (μ * y) ^ 3 * Real.cos (μ * y)|
        ≤ |(Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / 32| +
            |2 * ∫ y in (0 : ℝ)..B, I_Q y * Real.sin (μ * y) ^ 3 * Real.cos (μ * y)| :=
          abs_sub _ _
      _ ≤ 9 / 32 + 2 * (lpNormReal 1 0 B Q * (B - 0)) := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32), abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          gcongr; simpa [mul_assoc] using abs_sin_four_sub_eight_sin_two_le (μ * B)
      _ = 9 / 32 + 2 * lpNormReal 1 0 B Q * B := by ring
  let ℰ₄ : ℝ := ∫ y in (0 : ℝ)..B, E₄ y
  have hℰ₄_bd : |ℰ₄| ≤ B * C_E4 * lam ^ (-3 : ℤ) := by
    have h1 := abs_intervalIntegral_le_mul_of_le_const (C := C_E4 * lam ^ (-3 : ℤ))
      hB.le (hE₄_cont.intervalIntegrable_of_Icc hB.le) hE₄_bd
    calc |ℰ₄| ≤ C_E4 * lam ^ (-3 : ℤ) * (B - 0) := h1
      _ = B * C_E4 * lam ^ (-3 : ℤ) := by ring
  have hIw4_eq : ∫ y in (0 : ℝ)..B, w y ^ 4 =
      lam ^ (-2 : ℤ) * (3 * B / 8) + lam ^ (-(5 : ℝ) / 2) * J₄ + ℰ₄ := by
    have hw4_split : ∀ y : ℝ, w y ^ 4 = (A y ^ 4 + 4 * A y ^ 3 * B₀ y) + E₄ y := fun y ↦ by
      dsimp only [E₄]; ring
    have hi_A4 : IntervalIntegrable (fun y ↦ A y ^ 4) volume 0 B :=
      (hA_cont.pow 4).intervalIntegrable_of_Icc hB.le
    have hi_4A3B : IntervalIntegrable (fun y ↦ 4 * A y ^ 3 * B₀ y) volume 0 B :=
      ((continuousOn_const.mul (hA_cont.pow 3)).mul hB₀_cont).intervalIntegrable_of_Icc hB.le
    have hi_E4 : IntervalIntegrable E₄ volume 0 B := hE₄_cont.intervalIntegrable_of_Icc hB.le
    rw [intervalIntegral.integral_congr fun y _ ↦ hw4_split y,
      intervalIntegral.integral_add (hi_A4.add hi_4A3B) hi_E4,
      intervalIntegral.integral_add hi_A4 hi_4A3B]
    have hIA4 : ∫ y in (0 : ℝ)..B, A y ^ 4 =
        lam ^ (-2 : ℤ) *
          (3 * B / 8 + (Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / (32 * μ)) := by
      have hpt : ∀ y : ℝ, A y ^ 4 = lam ^ (-2 : ℤ) * Real.sin (μ * y) ^ 4 := fun y ↦ by
        dsimp only [A]; rw [mul_pow, rpow_neg_half_pow_four hlam_pos]
      simp_rw [hpt, intervalIntegral.integral_const_mul, integral_sin_mul_pow_four hμ_pos]
    have hI4A3B : ∫ y in (0 : ℝ)..B, 4 * A y ^ 3 * B₀ y =
        lam ^ (-(5 : ℝ) / 2) *
          (-2 * ∫ y in (0 : ℝ)..B, I_Q y * Real.sin (μ * y) ^ 3 * Real.cos (μ * y)) := by
      have hpt : ∀ y : ℝ, 4 * A y ^ 3 * B₀ y =
          (lam ^ (-(5 : ℝ) / 2) * (-2)) * (I_Q y * Real.sin (μ * y) ^ 3 * Real.cos (μ * y)) := by
        intro y
        dsimp only [A, B₀]
        have h5 : (lam ^ (-(1 : ℝ) / 2)) ^ 3 * lam⁻¹ = lam ^ (-(5 : ℝ) / 2) := by
          rw [rpow_neg_five_halves_eq hlam_pos, zpow_neg_two_eq_inv_sq, sq]
          calc (lam ^ (-(1 : ℝ) / 2)) ^ 3 * lam⁻¹
              = (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) *
                  (lam⁻¹ * lam ^ (-(1 : ℝ) / 2)) := by ring
            _ = (lam⁻¹ * lam⁻¹) * lam ^ (-(1 : ℝ) / 2) := by rw [rpow_neg_half_sq hlam_pos]; ring
        calc 4 * (lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y)) ^ 3 *
              (-(1 / (2 * lam)) * I_Q y * Real.cos (μ * y))
            = -2 * ((lam ^ (-(1 : ℝ) / 2)) ^ 3 * lam⁻¹) *
                (I_Q y * Real.sin (μ * y) ^ 3 * Real.cos (μ * y)) := by ring
          _ = lam ^ (-(5 : ℝ) / 2) * (-2) *
                (I_Q y * Real.sin (μ * y) ^ 3 * Real.cos (μ * y)) := by rw [h5]; ring
      simp_rw [hpt, intervalIntegral.integral_const_mul]; ring
    rw [hIA4, hI4A3B]
    dsimp only [J₄, ℰ₄]
    have hsin_alg : lam ^ (-2 : ℤ) *
        ((Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / (32 * μ)) =
        lam ^ (-(5 : ℝ) / 2) * ((Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / 32) := by
      rw [rpow_neg_five_halves_eq hlam_pos, rpow_neg_half_eq_inv_sqrt hlam_pos]
      dsimp only [μ]; ring
    linarith
  have hmain_pow4 : |lam ^ 2 * (∫ y in (0 : ℝ)..B, w y ^ 4) -
      (3 * B / 8 + J₄ * lam ^ (-(1 : ℝ) / 2))| ≤ C₄ * lam⁻¹ := by
    have hsplit : lam ^ 2 * (∫ y in (0 : ℝ)..B, w y ^ 4) -
        (3 * B / 8 + J₄ * lam ^ (-(1 : ℝ) / 2)) = lam ^ 2 * ℰ₄ := by
      rw [hIw4_eq, rpow_neg_five_halves_eq hlam_pos]
      calc lam ^ 2 * (lam ^ (-2 : ℤ) * (3 * B / 8) +
              lam ^ (-2 : ℤ) * lam ^ (-(1 : ℝ) / 2) * J₄ + ℰ₄) -
            (3 * B / 8 + J₄ * lam ^ (-(1 : ℝ) / 2))
          = (lam ^ 2 * lam ^ (-2 : ℤ)) * (3 * B / 8 + J₄ * lam ^ (-(1 : ℝ) / 2)) +
              lam ^ 2 * ℰ₄ - (3 * B / 8 + J₄ * lam ^ (-(1 : ℝ) / 2)) := by ring
        _ = lam ^ 2 * ℰ₄ := by rw [lam_sq_mul_zpow_neg_two hlam_pos]; ring
    rw [hsplit, abs_mul, abs_of_pos (sq_pos_of_pos hlam_pos)]
    calc lam ^ 2 * |ℰ₄| ≤ lam ^ 2 * (B * C_E4 * lam ^ (-3 : ℤ)) := by gcongr
      _ = B * C_E4 * (lam ^ 2 * lam ^ (-3 : ℤ)) := by ring
      _ = B * C_E4 * lam⁻¹ := by rw [lam_sq_mul_zpow_neg_three hlam_pos]
      _ ≤ C₄ * lam⁻¹ := by dsimp only [C₄]; gcongr; linarith
  have hw_int : ∫ y in (0 : ℝ)..B, w y ^ 4 =
      (∫ y in (0 : ℝ)..B, v y ^ 4) / v'₀ ^ 4 := by
    have hpt : ∀ y : ℝ, w y ^ 4 = v y ^ 4 / v'₀ ^ 4 := fun y ↦ by dsimp only [w]; ring
    simp_rw [hpt, intervalIntegral.integral_div]
  have hgoal_eq : lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 4) / v'₀ ^ 4 =
      lam ^ 2 * ∫ y in (0 : ℝ)..B, w y ^ 4 := by
    rw [hw_int, mul_div_assoc]
  rw [hgoal_eq]
  have hJ_mul : |J₄ * lam ^ (-(1 : ℝ) / 2)| ≤
      (9 / 32 + 2 * lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2) := by
    rw [abs_mul, abs_of_nonneg hrpow_nn]; gcongr
  have hmain_abs := abs_le.mp hmain_pow4
  have hJ_abs := abs_le.mp hJ_mul
  refine ⟨by linarith [hmain_abs.1, hJ_abs.1], by linarith [hmain_abs.2, hJ_abs.2]⟩

/-- **Theorem 2, Part 2** (`thm:asymptotic` for `Q ∈ BV([0, B])`): sharpened `O(λ⁻¹)` high-frequency
lower and upper bounds on `locCoeff 0 L φ` when `liouvillePotential op` has bounded variation on
`[0, B]`. -/
theorem asymptotic_locCoeff_bounds_bv {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQbv : BoundedVariationOn (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ}, Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      let B : ℝ := liouvilleLength op
      let Q : ℝ → ℝ := liouvillePotential op
      betaCoeff op *
          ((B ^ 2 / 4 - B * (1 / 4 + lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2)) /
            (3 * B / 8 + (9 / 32 + 2 * lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2))) -
          C * lam⁻¹ ≤ locCoeff 0 L φ ∧
        locCoeff 0 L φ ≤ gammaCoeff op *
          ((B ^ 2 / 4 + B * (1 / 4 + lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2)) /
            (3 * B / 8 - (9 / 32 + 2 * lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2))) +
          C * lam⁻¹ := by
  set B : ℝ := liouvilleLength op
  set Q : ℝ → ℝ := liouvillePotential op
  have hB : 0 < B := liouvilleLength_pos op
  have hQ1_nn : 0 ≤ lpNormReal 1 0 B Q := lpNormReal_nonneg hB.le Q
  obtain ⟨C₂, hC₂, Λ₂, hΛ₂, hsq_bds⟩ := exists_liouvilleMode_sq_integral_bv_bounds op hp2 hw2 hQbv
  obtain ⟨C₄, hC₄, Λ₄, hΛ₄, hp4_bds⟩ :=
    exists_liouvilleMode_pow_four_integral_bv_bounds op hp2 hw2 hQbv
  let K_num : ℝ := B * (1 / 4 + lpNormReal 1 0 B Q * B)
  let K_den : ℝ := 9 / 32 + 2 * lpNormReal 1 0 B Q * B
  let C_lo : ℝ := (C₂ * (9 * B / 16) + C₄ * (B ^ 2 / 4)) / ((3 * B / 8) ^ 2)
  let C_hi : ℝ := (C₂ * (3 * B / 8) + C₄ * (3 * B ^ 2 / 8)) / ((3 * B / 16) ^ 2)
  let C : ℝ := max (betaCoeff op * C_lo) (gammaCoeff op * C_hi) + 1
  let Λ₀ : ℝ := max (max Λ₂ Λ₄)
    (max 1 (max (((8 * (K_num + C₂)) / (B ^ 2)) ^ 2 + 1) (((16 * (K_den + C₄)) / (3 * B)) ^ 2 + 1)))
  have hΛ₀_pos : 0 < Λ₀ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_right _ _))
  have hβ_pos : 0 < betaCoeff op := betaCoeff_pos op
  have hγ_pos : 0 < gammaCoeff op := gammaCoeff_pos op
  have hC_pos : 0 < C := by
    dsimp only [C]
    linarith [le_max_left (betaCoeff op * C_lo) (gammaCoeff op * C_hi),
      show 0 ≤ betaCoeff op * C_lo by positivity]
  refine ⟨C, hC_pos, Λ₀, hΛ₀_pos, fun {lam φ} hlam hφ ↦ ?_⟩
  dsimp only
  have hlam₂ : Λ₂ ≤ lam := (le_max_left _ _).trans ((le_max_left _ _).trans hlam)
  have hlam₄ : Λ₄ ≤ lam := (le_max_right _ _).trans ((le_max_left _ _).trans hlam)
  have hlam_ge1 : 1 ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hlam)
  have hlam_num : ((8 * (K_num + C₂)) / (B ^ 2)) ^ 2 + 1 ≤ lam :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlam))
  have hlam_den : ((16 * (K_den + C₄)) / (3 * B)) ^ 2 + 1 ≤ lam :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlam))
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hrpow_nn : 0 ≤ lam ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hlam_pos.le _
  have hinv_le : lam⁻¹ ≤ lam ^ (-(1 : ℝ) / 2) := inv_le_rpow_neg_half hlam_ge1
  have hC₂_nn : 0 ≤ C₂ * lam⁻¹ := mul_nonneg hC₂.le (inv_nonneg.mpr hlam_pos.le)
  have hC₄_nn : 0 ≤ C₄ * lam⁻¹ := mul_nonneg hC₄.le (inv_nonneg.mpr hlam_pos.le)
  have hnum_small : K_num * lam ^ (-(1 : ℝ) / 2) + C₂ * lam⁻¹ ≤ B ^ 2 / 8 := by
    have h1 := rpow_neg_half_le_of_sq_add_one_le (by positivity : 0 ≤ 8 * (K_num + C₂) / (B ^ 2))
      hlam_num
    have hmul : (8 * (K_num + C₂) / (B ^ 2) * lam ^ (-(1 : ℝ) / 2)) * (B ^ 2 / 8) ≤
        1 * (B ^ 2 / 8) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have heq : 8 * (K_num + C₂) / (B ^ 2) * lam ^ (-(1 : ℝ) / 2) * (B ^ 2 / 8) =
        (K_num + C₂) * lam ^ (-(1 : ℝ) / 2) := by field_simp [hB.ne']
    have h2 : K_num * lam ^ (-(1 : ℝ) / 2) + C₂ * lam⁻¹ ≤
        (K_num + C₂) * lam ^ (-(1 : ℝ) / 2) := by
      calc K_num * lam ^ (-(1 : ℝ) / 2) + C₂ * lam⁻¹
          ≤ K_num * lam ^ (-(1 : ℝ) / 2) + C₂ * lam ^ (-(1 : ℝ) / 2) := by gcongr
        _ = (K_num + C₂) * lam ^ (-(1 : ℝ) / 2) := by ring
    linarith
  have hden_small : K_den * lam ^ (-(1 : ℝ) / 2) + C₄ * lam⁻¹ ≤ 3 * B / 16 := by
    have h1 := rpow_neg_half_le_of_sq_add_one_le (by positivity : 0 ≤ 16 * (K_den + C₄) / (3 * B))
      hlam_den
    have hmul : (16 * (K_den + C₄) / (3 * B) * lam ^ (-(1 : ℝ) / 2)) * (3 * B / 16) ≤
        1 * (3 * B / 16) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have heq : 16 * (K_den + C₄) / (3 * B) * lam ^ (-(1 : ℝ) / 2) * (3 * B / 16) =
        (K_den + C₄) * lam ^ (-(1 : ℝ) / 2) := by field_simp [hB.ne']
    have h2 : K_den * lam ^ (-(1 : ℝ) / 2) + C₄ * lam⁻¹ ≤
        (K_den + C₄) * lam ^ (-(1 : ℝ) / 2) := by
      calc K_den * lam ^ (-(1 : ℝ) / 2) + C₄ * lam⁻¹
          ≤ K_den * lam ^ (-(1 : ℝ) / 2) + C₄ * lam ^ (-(1 : ℝ) / 2) := by gcongr
        _ = (K_den + C₄) * lam ^ (-(1 : ℝ) / 2) := by ring
    linarith
  set v : ℝ → ℝ := liouvilleMode op φ
  set v'₀ : ℝ := derivWithin v (Icc 0 B) 0
  have hv'₀_ne : v'₀ ≠ 0 :=
    derivWithin_liouvilleMode_zero_ne_zero (hp2.of_le (by norm_num)) hφ
  let N : ℝ := lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 2) ^ 2 / v'₀ ^ 4
  let D : ℝ := lam ^ 2 * (∫ y in (0 : ℝ)..B, v y ^ 4) / v'₀ ^ 4
  let A_lo : ℝ := B ^ 2 / 4 - K_num * lam ^ (-(1 : ℝ) / 2)
  let A_hi : ℝ := B ^ 2 / 4 + K_num * lam ^ (-(1 : ℝ) / 2)
  let B_lo : ℝ := 3 * B / 8 - K_den * lam ^ (-(1 : ℝ) / 2)
  let B_hi : ℝ := 3 * B / 8 + K_den * lam ^ (-(1 : ℝ) / 2)
  have hN_bds := hsq_bds hlam₂ hφ
  have hD_bds := hp4_bds hlam₄ hφ
  have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB
  have hAlo_pos : 0 < A_lo := by dsimp only [A_lo]; linarith
  have hAlo_le : A_lo ≤ B ^ 2 / 4 := by
    dsimp only [A_lo]; linarith [show 0 ≤ K_num * lam ^ (-(1 : ℝ) / 2) by positivity]
  have hAhi_le : A_hi ≤ 3 * B ^ 2 / 8 := by dsimp only [A_hi]; linarith
  have hD_lo_low : 3 * B / 16 ≤ B_lo - C₄ * lam⁻¹ := by dsimp only [B_lo]; linarith
  have hD_lo_pos : 0 < B_lo - C₄ * lam⁻¹ := lt_of_lt_of_le (by positivity) hD_lo_low
  have hBlo_pos : 0 < B_lo := by linarith
  have hBlo_le : B_lo ≤ 3 * B / 8 := by
    dsimp only [B_lo]; linarith [show 0 ≤ K_den * lam ^ (-(1 : ℝ) / 2) by positivity]
  have hBhi_low : 3 * B / 8 ≤ B_hi := by
    dsimp only [B_hi]; linarith [show 0 ≤ K_den * lam ^ (-(1 : ℝ) / 2) by positivity]
  have hBhi_pos : 0 < B_hi := lt_of_lt_of_le (by positivity) hBhi_low
  have hBhi_le : B_hi ≤ 9 * B / 16 := by dsimp only [B_hi]; linarith
  have hD_pos : 0 < D := lt_of_lt_of_le hD_lo_pos hD_bds.1
  have hloc_v : locCoeff 0 B v = N / D := by
    rw [locCoeff_eq_div hB.le]; dsimp only [N, D]; field_simp [hlam_pos.ne', hv'₀_ne]
  have h_v_low : A_lo / B_hi - C_lo * lam⁻¹ ≤ locCoeff 0 B v := by
    rw [hloc_v]
    have hN_nn : 0 ≤ N := by
      have h1 : 0 ≤ B ^ 2 / 4 - K_num * lam ^ (-(1 : ℝ) / 2) - C₂ * lam⁻¹ := by linarith
      have h2 := hN_bds.1
      dsimp only [K_num] at h1
      linarith
    have h1 : (A_lo - C₂ * lam⁻¹) / (B_hi + C₄ * lam⁻¹) ≤ N / D :=
      div_le_div₀ hN_nn hN_bds.1 hD_pos hD_bds.2
    have hdiff : A_lo / B_hi - (A_lo - C₂ * lam⁻¹) / (B_hi + C₄ * lam⁻¹) =
        ((C₂ * B_hi + C₄ * A_lo) / (B_hi * (B_hi + C₄ * lam⁻¹))) * lam⁻¹ := by
      rw [div_sub_div_shift_pos hBhi_pos.ne' (by positivity : B_hi + C₄ * lam⁻¹ ≠ 0)]; ring
    have hcoef : (C₂ * B_hi + C₄ * A_lo) / (B_hi * (B_hi + C₄ * lam⁻¹)) ≤ C_lo := by
      dsimp only [C_lo]
      refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
      calc (3 * B / 8) ^ 2 = (3 * B / 8) * (3 * B / 8) := sq _
        _ ≤ B_hi * (B_hi + C₄ * lam⁻¹) := by gcongr; linarith
    have hrem_le : ((C₂ * B_hi + C₄ * A_lo) / (B_hi * (B_hi + C₄ * lam⁻¹))) * lam⁻¹ ≤
        C_lo * lam⁻¹ := by gcongr
    linarith
  have h_v_high : locCoeff 0 B v ≤ A_hi / B_lo + C_hi * lam⁻¹ := by
    rw [hloc_v]
    have h1 : N / D ≤ (A_hi + C₂ * lam⁻¹) / (B_lo - C₄ * lam⁻¹) :=
      div_le_div₀ (by positivity) hN_bds.2 hD_lo_pos hD_bds.1
    have hdiff : (A_hi + C₂ * lam⁻¹) / (B_lo - C₄ * lam⁻¹) - A_hi / B_lo =
        ((C₂ * B_lo + C₄ * A_hi) / (B_lo * (B_lo - C₄ * lam⁻¹))) * lam⁻¹ := by
      rw [div_sub_div_shift_neg hBlo_pos.ne' hD_lo_pos.ne']; ring
    have hcoef : (C₂ * B_lo + C₄ * A_hi) / (B_lo * (B_lo - C₄ * lam⁻¹)) ≤ C_hi := by
      dsimp only [C_hi]
      refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
      calc (3 * B / 16) ^ 2 = (3 * B / 16) * (3 * B / 16) := sq _
        _ ≤ B_lo * (B_lo - C₄ * lam⁻¹) := by gcongr; linarith
    have hrem_le : ((C₂ * B_lo + C₄ * A_hi) / (B_lo * (B_lo - C₄ * lam⁻¹))) * lam⁻¹ ≤
        C_hi * lam⁻¹ := by gcongr
    linarith
  have hφ_cont : ContinuousOn φ (Icc 0 L) :=
    ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have hβ_pos : 0 < betaCoeff op := betaCoeff_pos op
  have hγ_pos : 0 < gammaCoeff op := gammaCoeff_pos op
  have hβ_le : betaCoeff op * C_lo ≤ C := (le_max_left _ _).trans (by linarith)
  have hγ_le : gammaCoeff op * C_hi ≤ C := (le_max_right _ _).trans (by linarith)
  refine ⟨?_, ?_⟩
  · calc betaCoeff op * (A_lo / B_hi) - C * lam⁻¹
        ≤ betaCoeff op * (A_lo / B_hi) - (betaCoeff op * C_lo) * lam⁻¹ := by gcongr
      _ = betaCoeff op * (A_lo / B_hi - C_lo * lam⁻¹) := by ring
      _ ≤ betaCoeff op * locCoeff 0 B v := mul_le_mul_of_nonneg_left h_v_low hβ_pos.le
      _ ≤ locCoeff 0 L φ := betaCoeff_mul_locCoeff_le op hφ_cont
  · calc locCoeff 0 L φ
        ≤ gammaCoeff op * locCoeff 0 B v := locCoeff_le_gammaCoeff_mul op hφ_cont
      _ ≤ gammaCoeff op * (A_hi / B_lo + C_hi * lam⁻¹) :=
          mul_le_mul_of_nonneg_left h_v_high hγ_pos.le
      _ = gammaCoeff op * (A_hi / B_lo) + (gammaCoeff op * C_hi) * lam⁻¹ := by ring
      _ ≤ gammaCoeff op * (A_hi / B_lo) + C * lam⁻¹ := by gcongr

/-- **Theorem 2, Part 2** for weak eigenpairs `(lam, u)` via the continuous Sobolev
representative `repFn op.hab u`. -/
theorem asymptotic_locCoeff_bounds_bv_of_isWeakEigenpair {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    (hQbv : BoundedVariationOn (liouvillePotential op) (Icc 0 (liouvilleLength op))) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {u : SturmLiouville.IntervalW120 0 L},
      Λ₀ ≤ lam → IsWeakEigenpair op lam u →
      let B : ℝ := liouvilleLength op
      let Q : ℝ → ℝ := liouvillePotential op
      betaCoeff op *
          ((B ^ 2 / 4 - B * (1 / 4 + lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2)) /
            (3 * B / 8 + (9 / 32 + 2 * lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2))) -
          C * lam⁻¹ ≤ locCoeff 0 L (repFn op.hab u) ∧
        locCoeff 0 L (repFn op.hab u) ≤ gammaCoeff op *
          ((B ^ 2 / 4 + B * (1 / 4 + lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2)) /
            (3 * B / 8 - (9 / 32 + 2 * lpNormReal 1 0 B Q * B) * lam ^ (-(1 : ℝ) / 2))) +
          C * lam⁻¹ := by
  obtain ⟨C, hC, Λ₀, hΛ₀, hmain⟩ := asymptotic_locCoeff_bounds_bv op hp2 hw2 hQbv
  exact ⟨C, hC, Λ₀, hΛ₀, fun hlam hu ↦ hmain hlam (hu.toClassical (hp2.of_le (by norm_num)))⟩

end BVLocCoeff

end Papers.arxiv_2306_16137

end
