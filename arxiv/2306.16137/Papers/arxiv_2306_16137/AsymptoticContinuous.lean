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

public import Papers.arxiv_2306_16137.Liouville

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Localization Bounds for Continuous Potentials

Formalizes the high-frequency (`λ → ∞`) asymptotic analysis of the localization coefficient
`α(φ_λ)` for regular Sturm–Liouville operators when the Liouville potential satisfies
`Q ∈ C([0, B])` (`Theorem 2`, Part 1, in `arXiv:2306.16137`).

## Main declarations

* `exists_liouvilleMode_div_deriv_le`, `exists_liouvilleMode_firstOrder_asymptotic`: uniform
  `O(λ^{-1/2})` amplitude bound and `O(λ⁻¹)` first-order sine asymptotic on `[0, B]`.
* `liouvilleMode_locCoeff_asymptotic_continuous`, `asymptotic_locCoeff_bounds_continuous`,
  `asymptotic_locCoeff_bounds_continuous_of_isWeakEigenpair`,
  `isBigO_liouvilleMode_locCoeff_sub_continuous`, `isBigO_locCoeff_excess_continuous`:
  Theorem 2, Part 1 (`Q ∈ C([0, B])`) and `Asymptotics.IsBigO` sequence corollaries.

## Source correspondence

Formalizes `main.tex` (`arXiv:2306.16137`), lines 121–125 and
310–316 (`thm:asymptotic`, Part 1).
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
  have h1 : lam ^ (-(1 : ℝ) / 2) * (lam⁻¹ * lam ^ (-(1 : ℝ) / 2)) = lam⁻¹ * lam⁻¹ := by
    calc lam ^ (-(1 : ℝ) / 2) * (lam⁻¹ * lam ^ (-(1 : ℝ) / 2))
        = (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) * lam⁻¹ := by ring
      _ = lam⁻¹ * lam⁻¹ := by rw [rpow_neg_half_sq hpos]
  exact h1.le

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

/-! ### 2. Uniform Bounds and `O(λ⁻¹)` Approximation for Continuous `Q` -/

section ContinuousAsymptotic

/-- Uniform `O(λ^{-1/2})` amplitude bound on the normalized Liouville mode
`v_λ(y) / v'_λ(0)` across `[0, B]` for sufficiently large eigenvalues `λ`. -/
theorem exists_liouvilleMode_div_deriv_le {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ}, Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      ∀ y ∈ Icc 0 (liouvilleLength op),
        |liouvilleMode op φ y /
            derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0| ≤
          2 * lam ^ (-(1 : ℝ) / 2) := by
  have hB : 0 < liouvilleLength op := liouvilleLength_pos op
  have hQ_cont := continuousOn_liouvillePotential op hp2 hw2
  have hMQ_nn : 0 ≤ supNormOn 0 (liouvilleLength op) (liouvillePotential op) :=
    supNormOn_nonneg hB.le hQ_cont
  refine ⟨(2 * liouvilleLength op *
      supNormOn 0 (liouvilleLength op) (liouvillePotential op)) ^ 2 + 1,
    by positivity, fun {lam φ} hlam hφ y hy ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hrpow_nn : 0 ≤ lam ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hlam_pos.le _
  let w : ℝ → ℝ := fun z ↦
    liouvilleMode op φ z / derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0
  have hφ_cont : ContinuousOn φ (Icc 0 L) :=
    ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have hw_cont : ContinuousOn w (Icc 0 (liouvilleLength op)) :=
    (continuousOn_liouvilleMode op hφ_cont).div_const _
  have hsmall : liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) *
      lam ^ (-(1 : ℝ) / 2) ≤ 1 / 2 := by
    have h1 := rpow_neg_half_le_of_sq_add_one_le
      (by positivity : 0 ≤ 2 * liouvilleLength op *
        supNormOn 0 (liouvilleLength op) (liouvillePotential op)) hlam
    linarith
  have hsup : supNormOn 0 (liouvilleLength op) w ≤ 2 * lam ^ (-(1 : ℝ) / 2) := by
    have hpt : ∀ z ∈ Icc 0 (liouvilleLength op),
        |w z| ≤ lam ^ (-(1 : ℝ) / 2) + (1 / 2) * supNormOn 0 (liouvilleLength op) w := by
      intro z hz
      have hvolt := normalized_volterra_eq hp2 hw2 hφ hz
      have hv_bd := abs_volterraApply_le hp2 hw2 lam hw_cont hz
      have hMw_nn : 0 ≤ supNormOn 0 (liouvilleLength op) w := supNormOn_nonneg hB.le hw_cont
      calc |w z|
          = |lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * z) +
              lam ^ (-(1 : ℝ) / 2) * volterraApply op lam w z| := by dsimp only [w]; rw [hvolt]
        _ ≤ |lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * z)| +
              |lam ^ (-(1 : ℝ) / 2) * volterraApply op lam w z| := abs_add_le _ _
        _ = lam ^ (-(1 : ℝ) / 2) * |Real.sin (Real.sqrt lam * z)| +
              lam ^ (-(1 : ℝ) / 2) * |volterraApply op lam w z| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hrpow_nn]
        _ ≤ lam ^ (-(1 : ℝ) / 2) * 1 +
              lam ^ (-(1 : ℝ) / 2) *
                (liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) *
                  supNormOn 0 (liouvilleLength op) w) := by
              gcongr; exact Real.abs_sin_le_one _
        _ = lam ^ (-(1 : ℝ) / 2) +
              (liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) *
                lam ^ (-(1 : ℝ) / 2)) * supNormOn 0 (liouvilleLength op) w := by ring
        _ ≤ lam ^ (-(1 : ℝ) / 2) + (1 / 2) * supNormOn 0 (liouvilleLength op) w := by gcongr
    have hle := supNormOn_le hB.le hpt
    linarith
  exact (abs_le_supNormOn hw_cont hy).trans hsup

/-- Uniform `O(λ⁻¹)` first-order sine approximation for the normalized Liouville mode
`v_λ(y) / v'_λ(0)` when `Q ∈ C([0, B])`. -/
theorem exists_liouvilleMode_firstOrder_asymptotic {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ}, Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      ∀ y ∈ Icc 0 (liouvilleLength op),
        |liouvilleMode op φ y /
            derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0 -
          lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y)| ≤ C * lam⁻¹ := by
  have hB : 0 < liouvilleLength op := liouvilleLength_pos op
  have hMQ_nn : 0 ≤ supNormOn 0 (liouvilleLength op) (liouvillePotential op) :=
    supNormOn_nonneg hB.le (continuousOn_liouvillePotential op hp2 hw2)
  obtain ⟨Λ₀, hΛ₀, hamp⟩ := exists_liouvilleMode_div_deriv_le op hp2 hw2
  refine ⟨2 * liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) + 1,
    by positivity, Λ₀, hΛ₀, fun {lam φ} hlam hφ y hy ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛ₀ hlam
  have hrpow_nn : 0 ≤ lam ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hlam_pos.le _
  let w : ℝ → ℝ := fun z ↦
    liouvilleMode op φ z / derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0
  have hφ_cont : ContinuousOn φ (Icc 0 L) :=
    ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have hw_cont : ContinuousOn w (Icc 0 (liouvilleLength op)) :=
    (continuousOn_liouvilleMode op hφ_cont).div_const _
  have hsup_w : supNormOn 0 (liouvilleLength op) w ≤ 2 * lam ^ (-(1 : ℝ) / 2) :=
    supNormOn_le hB.le fun z hz ↦ hamp hlam hφ z hz
  have hvolt := normalized_volterra_eq hp2 hw2 hφ hy
  have hsub : w y - lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y) =
      lam ^ (-(1 : ℝ) / 2) * volterraApply op lam w y := by dsimp only [w]; linarith
  change |w y - lam ^ (-(1 : ℝ) / 2) * Real.sin (Real.sqrt lam * y)| ≤ _
  rw [hsub, abs_mul, abs_of_nonneg hrpow_nn]
  calc lam ^ (-(1 : ℝ) / 2) * |volterraApply op lam w y|
      ≤ lam ^ (-(1 : ℝ) / 2) *
          (liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) *
            supNormOn 0 (liouvilleLength op) w) := by
        gcongr; exact abs_volterraApply_le hp2 hw2 lam hw_cont hy
    _ ≤ lam ^ (-(1 : ℝ) / 2) *
          (liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) *
            (2 * lam ^ (-(1 : ℝ) / 2))) := by gcongr
    _ = (2 * liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op)) *
          (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) := by ring
    _ = (2 * liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op)) *
          lam⁻¹ := by rw [rpow_neg_half_sq hlam_pos]
    _ ≤ (2 * liouvilleLength op * supNormOn 0 (liouvilleLength op) (liouvillePotential op) + 1) *
          lam⁻¹ := by gcongr; linarith

/-- High-frequency limit `α(v_λ) = 2B/3 + O(λ^{-1/2})` of the Liouville-transformed eigenmode
when `Q ∈ C([0, B])`. -/
theorem liouvilleMode_locCoeff_asymptotic_continuous {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ}, Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      |locCoeff 0 (liouvilleLength op) (liouvilleMode op φ) - 2 * liouvilleLength op / 3| ≤
        C * lam ^ (-(1 : ℝ) / 2) := by
  set B : ℝ := liouvilleLength op
  have hB : 0 < B := liouvilleLength_pos op
  obtain ⟨Λ₁, hΛ₁, hamp⟩ := exists_liouvilleMode_div_deriv_le op hp2 hw2
  obtain ⟨C₁, hC₁, Λ₂, hΛ₂, hexp⟩ := exists_liouvilleMode_firstOrder_asymptotic op hp2 hw2
  let K₂ : ℝ := 1 / 4 + 3 * B * C₁
  let Knum : ℝ := B * K₂ + K₂ ^ 2
  let Kden : ℝ := 9 / 32 + 15 * B * C₁
  have hKnum_pos : 0 < Knum := by positivity
  have hKden_pos : 0 < Kden := by positivity
  let C_v : ℝ := (Knum * (3 * B / 8) + (B ^ 2 / 4) * Kden) / ((3 * B / 16) * (3 * B / 8)) + 1
  let Λ₀ : ℝ := max (max Λ₁ Λ₂) (max 1 ((16 * Kden / (3 * B)) ^ 2 + 1))
  refine ⟨C_v, by positivity, Λ₀, by positivity, fun {lam φ} hlam hφ ↦ ?_⟩
  have hlam₁ : Λ₁ ≤ lam := (le_max_left _ _).trans ((le_max_left _ _).trans hlam)
  have hlam₂ : Λ₂ ≤ lam := (le_max_right _ _).trans ((le_max_left _ _).trans hlam)
  have hlam_ge1 : 1 ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hlam)
  have hlam_den : (16 * Kden / (3 * B)) ^ 2 + 1 ≤ lam :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlam)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  set μ : ℝ := Real.sqrt lam
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hlam_pos
  have hrpow_nn : 0 ≤ lam ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hlam_pos.le _
  have hinv_le : lam⁻¹ ≤ lam ^ (-(1 : ℝ) / 2) := inv_le_rpow_neg_half hlam_ge1
  set v : ℝ → ℝ := liouvilleMode op φ
  set v'₀ : ℝ := derivWithin v (Icc 0 B) 0
  have hv'₀_ne : v'₀ ≠ 0 :=
    derivWithin_liouvilleMode_zero_ne_zero (hp2.of_le (by norm_num)) hφ
  let w : ℝ → ℝ := fun y ↦ v y / v'₀
  let s : ℝ → ℝ := fun y ↦ lam ^ (-(1 : ℝ) / 2) * Real.sin (μ * y)
  have hφ_cont : ContinuousOn φ (Icc 0 L) :=
    ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have hw_cont : ContinuousOn w (Icc 0 B) :=
    (continuousOn_liouvilleMode op hφ_cont).div_const v'₀
  have hs_cont : ContinuousOn s (Icc 0 B) :=
    continuousOn_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hw_bd : ∀ y ∈ Icc 0 B, |w y| ≤ 2 * lam ^ (-(1 : ℝ) / 2) := fun y hy ↦ hamp hlam₁ hφ y hy
  have hs_bd : ∀ y ∈ Icc 0 B, |s y| ≤ lam ^ (-(1 : ℝ) / 2) := fun y _ ↦ by
    dsimp only [s]; rw [abs_mul, abs_of_nonneg hrpow_nn]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (μ * y)) hrpow_nn
  have hdiff_bd : ∀ y ∈ Icc 0 B, |w y - s y| ≤ C₁ * lam⁻¹ := fun y hy ↦ hexp hlam₂ hφ y hy
  have hsq_diff : |∫ y in (0 : ℝ)..B, (w y ^ 2 - s y ^ 2)| ≤
      3 * B * C₁ * lam ^ (-(3 : ℝ) / 2) := by
    have hbd := abs_intervalIntegral_le_mul_of_le_const (C := 3 * C₁ * lam ^ (-(3 : ℝ) / 2))
      hB.le ((hw_cont.pow 2).sub (hs_cont.pow 2) |>.intervalIntegrable_of_Icc hB.le)
      fun y hy ↦ by
        change |w y ^ 2 - s y ^ 2| ≤ _
        rw [show w y ^ 2 - s y ^ 2 = (w y - s y) * (w y + s y) from by ring, abs_mul]
        calc |w y - s y| * |w y + s y|
            ≤ (C₁ * lam⁻¹) * (|w y| + |s y|) :=
              mul_le_mul (hdiff_bd y hy) (abs_add_le _ _) (abs_nonneg _)
                (by positivity : 0 ≤ C₁ * lam⁻¹)
          _ ≤ (C₁ * lam⁻¹) * (2 * lam ^ (-(1 : ℝ) / 2) + lam ^ (-(1 : ℝ) / 2)) := by
              gcongr; exacts [hw_bd y hy, hs_bd y hy]
          _ = 3 * C₁ * lam ^ (-(3 : ℝ) / 2) := by
              rw [rpow_neg_three_halves_eq hlam_pos]; ring
    change |∫ y in (0 : ℝ)..B, (w y ^ 2 - s y ^ 2)| ≤
      3 * C₁ * lam ^ (-(3 : ℝ) / 2) * (B - 0) at hbd
    linarith [show 3 * C₁ * lam ^ (-(3 : ℝ) / 2) * (B - 0) =
      3 * B * C₁ * lam ^ (-(3 : ℝ) / 2) by ring]
  have hIs : ∫ y in (0 : ℝ)..B, s y ^ 2 = lam⁻¹ * (B / 2 - Real.sin (2 * μ * B) / (4 * μ)) := by
    have hpt : ∀ y : ℝ, s y ^ 2 = lam⁻¹ * Real.sin (μ * y) ^ 2 := fun y ↦ by
      dsimp only [s]; rw [mul_pow, sq, rpow_neg_half_sq hlam_pos]
    simp_rw [hpt, intervalIntegral.integral_const_mul, integral_sin_mul_sq hμ_pos]
  have hI2_err : |(∫ y in (0 : ℝ)..B, w y ^ 2) - lam⁻¹ * (B / 2)| ≤
      K₂ * lam ^ (-(3 : ℝ) / 2) := by
    have hw2i : IntervalIntegrable (fun y ↦ w y ^ 2) volume 0 B :=
      (hw_cont.pow 2).intervalIntegrable_of_Icc hB.le
    have hs2i : IntervalIntegrable (fun y ↦ s y ^ 2) volume 0 B :=
      (hs_cont.pow 2).intervalIntegrable_of_Icc hB.le
    rw [show (∫ y in (0 : ℝ)..B, w y ^ 2) - lam⁻¹ * (B / 2) =
        (∫ y in (0 : ℝ)..B, (w y ^ 2 - s y ^ 2)) -
          lam⁻¹ * (Real.sin (2 * μ * B) / (4 * μ)) by
      rw [intervalIntegral.integral_sub hw2i hs2i, hIs]; ring]
    calc |(∫ y in (0 : ℝ)..B, (w y ^ 2 - s y ^ 2)) -
            lam⁻¹ * (Real.sin (2 * μ * B) / (4 * μ))|
        ≤ |∫ y in (0 : ℝ)..B, (w y ^ 2 - s y ^ 2)| +
            |lam⁻¹ * (Real.sin (2 * μ * B) / (4 * μ))| := abs_sub _ _
      _ ≤ 3 * B * C₁ * lam ^ (-(3 : ℝ) / 2) + lam⁻¹ * (1 / (4 * μ)) := by
          gcongr
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlam_pos.le), abs_div,
            abs_of_pos (by positivity : 0 < 4 * μ)]
          gcongr; exact Real.abs_sin_le_one _
      _ = K₂ * lam ^ (-(3 : ℝ) / 2) := by
          rw [rpow_neg_three_halves_eq hlam_pos, rpow_neg_half_eq_inv_sqrt hlam_pos]
          dsimp only [K₂, μ]; ring
  let N : ℝ := lam ^ 2 * (∫ y in (0 : ℝ)..B, w y ^ 2) ^ 2
  have hN_err : |N - B ^ 2 / 4| ≤ Knum * lam ^ (-(1 : ℝ) / 2) := by
    let δ : ℝ := (∫ y in (0 : ℝ)..B, w y ^ 2) - lam⁻¹ * (B / 2)
    have hIw2 : ∫ y in (0 : ℝ)..B, w y ^ 2 = lam⁻¹ * (B / 2) + δ := by dsimp only [δ]; ring
    have hN_eq : N - B ^ 2 / 4 = lam ^ 2 * (lam⁻¹ * B * δ + δ ^ 2) := by
      dsimp only [N]; rw [hIw2]; field_simp [hlam_pos.ne']; ring
    rw [hN_eq, abs_mul, abs_of_pos (sq_pos_of_pos hlam_pos)]
    have hδ_sq : |δ ^ 2| ≤ K₂ ^ 2 * lam ^ (-3 : ℤ) := by
      rw [abs_pow]
      calc |δ| ^ 2 ≤ (K₂ * lam ^ (-(3 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg δ) hI2_err 2
        _ = K₂ ^ 2 * lam ^ (-3 : ℤ) := by rw [mul_pow, rpow_neg_three_halves_sq hlam_pos]
    have hlam_alg1 : lam ^ 2 * (lam⁻¹ * B * (K₂ * lam ^ (-(3 : ℝ) / 2))) =
        B * K₂ * lam ^ (-(1 : ℝ) / 2) := by
      rw [rpow_neg_three_halves_eq hlam_pos]; field_simp [hlam_pos.ne']
    have hlam_alg2 : lam ^ 2 * (K₂ ^ 2 * lam ^ (-3 : ℤ)) = K₂ ^ 2 * lam⁻¹ := by
      calc lam ^ 2 * (K₂ ^ 2 * lam ^ (-3 : ℤ)) = K₂ ^ 2 * (lam ^ 2 * lam ^ (-3 : ℤ)) := by ring
        _ = K₂ ^ 2 * lam⁻¹ := by rw [lam_sq_mul_zpow_neg_three hlam_pos]
    calc lam ^ 2 * |lam⁻¹ * B * δ + δ ^ 2|
        ≤ lam ^ 2 * (|lam⁻¹ * B * δ| + |δ ^ 2|) := by gcongr; exact abs_add_le _ _
      _ ≤ lam ^ 2 * (lam⁻¹ * B * (K₂ * lam ^ (-(3 : ℝ) / 2)) + K₂ ^ 2 * lam ^ (-3 : ℤ)) := by
          gcongr
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hlam_pos), abs_of_pos hB]
          gcongr
      _ = B * K₂ * lam ^ (-(1 : ℝ) / 2) + K₂ ^ 2 * lam⁻¹ := by
          rw [mul_add, hlam_alg1, hlam_alg2]
      _ ≤ B * K₂ * lam ^ (-(1 : ℝ) / 2) + K₂ ^ 2 * lam ^ (-(1 : ℝ) / 2) := by gcongr
      _ = Knum * lam ^ (-(1 : ℝ) / 2) := by dsimp only [Knum]; ring
  have hpow4_diff : |∫ y in (0 : ℝ)..B, (w y ^ 4 - s y ^ 4)| ≤
      15 * B * C₁ * lam ^ (-(5 : ℝ) / 2) := by
    have hbd := abs_intervalIntegral_le_mul_of_le_const (C := 15 * C₁ * lam ^ (-(5 : ℝ) / 2))
      hB.le ((hw_cont.pow 4).sub (hs_cont.pow 4) |>.intervalIntegrable_of_Icc hB.le)
      fun y hy ↦ by
        change |w y ^ 4 - s y ^ 4| ≤ _
        rw [show w y ^ 4 - s y ^ 4 = (w y - s y) * (w y + s y) * (w y ^ 2 + s y ^ 2) from by ring,
          abs_mul, abs_mul]
        have hsum1 : |w y + s y| ≤ 3 * lam ^ (-(1 : ℝ) / 2) :=
          (abs_add_le _ _).trans (by linarith [hw_bd y hy, hs_bd y hy])
        have hsum2 : |w y ^ 2 + s y ^ 2| ≤ 5 * lam⁻¹ := by
          have hw2_bd : |w y ^ 2| ≤ 4 * lam⁻¹ := by
            rw [abs_pow]
            calc |w y| ^ 2 ≤ (2 * lam ^ (-(1 : ℝ) / 2)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hw_bd y hy) 2
              _ = 4 * (lam ^ (-(1 : ℝ) / 2) * lam ^ (-(1 : ℝ) / 2)) := by ring
              _ = 4 * lam⁻¹ := by rw [rpow_neg_half_sq hlam_pos]
          have hs2_bd : |s y ^ 2| ≤ lam⁻¹ := by
            rw [abs_pow]
            calc |s y| ^ 2 ≤ (lam ^ (-(1 : ℝ) / 2)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hs_bd y hy) 2
              _ = lam⁻¹ := by rw [sq, rpow_neg_half_sq hlam_pos]
          exact (abs_add_le _ _).trans (by linarith)
        calc |w y - s y| * |w y + s y| * |w y ^ 2 + s y ^ 2|
            ≤ (C₁ * lam⁻¹) * (3 * lam ^ (-(1 : ℝ) / 2)) * (5 * lam⁻¹) := by
              gcongr; exact hdiff_bd y hy
          _ = 15 * C₁ * lam ^ (-(5 : ℝ) / 2) := by
              rw [rpow_neg_five_halves_eq hlam_pos, zpow_neg_two_eq_inv_sq]; ring
    change |∫ y in (0 : ℝ)..B, (w y ^ 4 - s y ^ 4)| ≤
      15 * C₁ * lam ^ (-(5 : ℝ) / 2) * (B - 0) at hbd
    linarith [show 15 * C₁ * lam ^ (-(5 : ℝ) / 2) * (B - 0) =
      15 * B * C₁ * lam ^ (-(5 : ℝ) / 2) by ring]
  have hIs4 : ∫ y in (0 : ℝ)..B, s y ^ 4 =
      lam ^ (-2 : ℤ) *
        (3 * B / 8 + (Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / (32 * μ)) := by
    have hpt : ∀ y : ℝ, s y ^ 4 = lam ^ (-2 : ℤ) * Real.sin (μ * y) ^ 4 := fun y ↦ by
      dsimp only [s]; rw [mul_pow, rpow_neg_half_pow_four hlam_pos]
    simp_rw [hpt, intervalIntegral.integral_const_mul, integral_sin_mul_pow_four hμ_pos]
  let D : ℝ := lam ^ 2 * ∫ y in (0 : ℝ)..B, w y ^ 4
  have hD_err : |D - 3 * B / 8| ≤ Kden * lam ^ (-(1 : ℝ) / 2) := by
    have hw4i : IntervalIntegrable (fun y ↦ w y ^ 4) volume 0 B :=
      (hw_cont.pow 4).intervalIntegrable_of_Icc hB.le
    have hs4i : IntervalIntegrable (fun y ↦ s y ^ 4) volume 0 B :=
      (hs_cont.pow 4).intervalIntegrable_of_Icc hB.le
    have hlam2_is4 : lam ^ 2 * ∫ y in (0 : ℝ)..B, s y ^ 4 =
        3 * B / 8 + (Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / (32 * μ) := by
      rw [hIs4, ← mul_assoc, lam_sq_mul_zpow_neg_two hlam_pos, one_mul]
    rw [show D - 3 * B / 8 =
        lam ^ 2 * (∫ y in (0 : ℝ)..B, (w y ^ 4 - s y ^ 4)) +
          (Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / (32 * μ) by
      dsimp only [D]
      rw [intervalIntegral.integral_sub hw4i hs4i, mul_sub, hlam2_is4]; ring]
    have htrig_bd : |(Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / (32 * μ)| ≤
        (9 / 32) * lam ^ (-(1 : ℝ) / 2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 32 * μ), rpow_neg_half_eq_inv_sqrt hlam_pos]
      calc |Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)| / (32 * μ)
          ≤ 9 / (32 * μ) := div_le_div_of_nonneg_right
              (by simpa only [mul_assoc] using abs_sin_four_sub_eight_sin_two_le (μ * B))
              (by positivity)
        _ = (9 / 32) * μ⁻¹ := by ring
    have hlam2_5 : lam ^ 2 * (15 * B * C₁ * lam ^ (-(5 : ℝ) / 2)) =
        15 * B * C₁ * lam ^ (-(1 : ℝ) / 2) := by
      rw [rpow_neg_five_halves_eq hlam_pos]
      calc lam ^ 2 * (15 * B * C₁ * (lam ^ (-2 : ℤ) * lam ^ (-(1 : ℝ) / 2)))
          = 15 * B * C₁ * (lam ^ 2 * lam ^ (-2 : ℤ)) * lam ^ (-(1 : ℝ) / 2) := by ring
        _ = 15 * B * C₁ * lam ^ (-(1 : ℝ) / 2) := by rw [lam_sq_mul_zpow_neg_two hlam_pos]; ring
    calc |lam ^ 2 * (∫ y in (0 : ℝ)..B, (w y ^ 4 - s y ^ 4)) +
            (Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / (32 * μ)|
        ≤ |lam ^ 2 * (∫ y in (0 : ℝ)..B, (w y ^ 4 - s y ^ 4))| +
            |(Real.sin (4 * μ * B) - 8 * Real.sin (2 * μ * B)) / (32 * μ)| := abs_add_le _ _
      _ ≤ lam ^ 2 * (15 * B * C₁ * lam ^ (-(5 : ℝ) / 2)) +
            (9 / 32) * lam ^ (-(1 : ℝ) / 2) := by
          rw [abs_mul, abs_of_pos (sq_pos_of_pos hlam_pos)]; gcongr
      _ = Kden * lam ^ (-(1 : ℝ) / 2) := by rw [hlam2_5]; dsimp only [Kden]; ring
  have hD_low : 3 * B / 16 ≤ D := by
    have h1 := rpow_neg_half_le_of_sq_add_one_le (by positivity : 0 ≤ 16 * Kden / (3 * B)) hlam_den
    have hmul : (16 * Kden / (3 * B) * lam ^ (-(1 : ℝ) / 2)) * (3 * B / 16) ≤ 1 * (3 * B / 16) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have heq : 16 * Kden / (3 * B) * lam ^ (-(1 : ℝ) / 2) * (3 * B / 16) =
        Kden * lam ^ (-(1 : ℝ) / 2) := by field_simp [hB.ne']
    linarith [(abs_le.mp hD_err).1]
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_low
  have hloc_eq : locCoeff 0 B v = N / D := by
    have hscale := locCoeff_const_mul hB.le (inv_ne_zero hv'₀_ne) v
    have hw_eq : (fun y ↦ v'₀⁻¹ * v y) = w := by ext y; dsimp only [w]; ring
    rw [hw_eq] at hscale
    rw [← hscale, locCoeff_eq_div hB.le]
    dsimp only [N, D]; field_simp [hlam_pos.ne']
  have hratio_eq : N / D - 2 * B / 3 =
      ((N - B ^ 2 / 4) * (3 * B / 8) + (B ^ 2 / 4) * (3 * B / 8 - D)) / (D * (3 * B / 8)) := by
    field_simp [hD_pos.ne', hB.ne']; ring
  rw [hloc_eq, hratio_eq, abs_div, abs_of_pos (mul_pos hD_pos (by positivity : 0 < 3 * B / 8))]
  have hnum_bd : |(N - B ^ 2 / 4) * (3 * B / 8) + (B ^ 2 / 4) * (3 * B / 8 - D)| ≤
      (Knum * (3 * B / 8) + (B ^ 2 / 4) * Kden) * lam ^ (-(1 : ℝ) / 2) := by
    calc |(N - B ^ 2 / 4) * (3 * B / 8) + (B ^ 2 / 4) * (3 * B / 8 - D)|
        ≤ |(N - B ^ 2 / 4) * (3 * B / 8)| + |(B ^ 2 / 4) * (3 * B / 8 - D)| := abs_add_le _ _
      _ = |N - B ^ 2 / 4| * (3 * B / 8) + (B ^ 2 / 4) * |D - 3 * B / 8| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 * B / 8),
            abs_of_pos (by positivity : 0 < B ^ 2 / 4), abs_sub_comm (3 * B / 8) D]
      _ ≤ (Knum * lam ^ (-(1 : ℝ) / 2)) * (3 * B / 8) +
            (B ^ 2 / 4) * (Kden * lam ^ (-(1 : ℝ) / 2)) := by gcongr
      _ = (Knum * (3 * B / 8) + (B ^ 2 / 4) * Kden) * lam ^ (-(1 : ℝ) / 2) := by ring
  calc |(N - B ^ 2 / 4) * (3 * B / 8) + (B ^ 2 / 4) * (3 * B / 8 - D)| / (D * (3 * B / 8))
      ≤ ((Knum * (3 * B / 8) + (B ^ 2 / 4) * Kden) * lam ^ (-(1 : ℝ) / 2)) /
          ((3 * B / 16) * (3 * B / 8)) :=
        div_le_div₀ (by positivity) hnum_bd (by positivity) (by gcongr)
    _ = ((Knum * (3 * B / 8) + (B ^ 2 / 4) * Kden) / ((3 * B / 16) * (3 * B / 8))) *
          lam ^ (-(1 : ℝ) / 2) := by ring
    _ ≤ C_v * lam ^ (-(1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_v]; linarith) hrpow_nn

/-- **Theorem 2, Part 1** (`thm:asymptotic` for `Q ∈ C([0, B])`): high-frequency `O(λ^{-1/2})`
asymptotic lower and upper bounds on `locCoeff 0 L φ` for classical eigenpairs of `op`. -/
theorem asymptotic_locCoeff_bounds_continuous {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {φ : ℝ → ℝ}, Λ₀ ≤ lam → IsClassicalEigenpair op lam φ →
      betaCoeff op * (2 * liouvilleLength op / 3) - C * lam ^ (-(1 : ℝ) / 2) ≤ locCoeff 0 L φ ∧
        locCoeff 0 L φ ≤
          gammaCoeff op * (2 * liouvilleLength op / 3) + C * lam ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C_v, hC_v, Λ₀, hΛ₀, hloc_v⟩ := liouvilleMode_locCoeff_asymptotic_continuous op hp2 hw2
  have hβ_pos : 0 < betaCoeff op := betaCoeff_pos op
  have hγ_pos : 0 < gammaCoeff op := gammaCoeff_pos op
  let C : ℝ := max (betaCoeff op * C_v) (gammaCoeff op * C_v) + 1
  refine ⟨C, by positivity, Λ₀, hΛ₀, fun {lam φ} hlam hφ ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛ₀ hlam
  have hrpow_nn : 0 ≤ lam ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hlam_pos.le _
  have hφ_cont : ContinuousOn φ (Icc 0 L) :=
    ((isClassicalEigenpair_iff op lam φ).mp hφ).1.continuousOn
  have hv_bd := abs_le.mp (hloc_v hlam hφ)
  have hlow_v : 2 * liouvilleLength op / 3 - C_v * lam ^ (-(1 : ℝ) / 2) ≤
      locCoeff 0 (liouvilleLength op) (liouvilleMode op φ) := by linarith [hv_bd.1]
  have hhigh_v : locCoeff 0 (liouvilleLength op) (liouvilleMode op φ) ≤
      2 * liouvilleLength op / 3 + C_v * lam ^ (-(1 : ℝ) / 2) := by linarith [hv_bd.2]
  have hβ_le : betaCoeff op * C_v ≤ C := (le_max_left _ _).trans (by linarith)
  have hγ_le : gammaCoeff op * C_v ≤ C := (le_max_right _ _).trans (by linarith)
  refine ⟨?_, ?_⟩
  · calc betaCoeff op * (2 * liouvilleLength op / 3) - C * lam ^ (-(1 : ℝ) / 2)
        ≤ betaCoeff op * (2 * liouvilleLength op / 3) -
            (betaCoeff op * C_v) * lam ^ (-(1 : ℝ) / 2) := by gcongr
      _ = betaCoeff op * (2 * liouvilleLength op / 3 - C_v * lam ^ (-(1 : ℝ) / 2)) := by ring
      _ ≤ betaCoeff op * locCoeff 0 (liouvilleLength op) (liouvilleMode op φ) :=
          mul_le_mul_of_nonneg_left hlow_v hβ_pos.le
      _ ≤ locCoeff 0 L φ := betaCoeff_mul_locCoeff_le op hφ_cont
  · calc locCoeff 0 L φ
        ≤ gammaCoeff op * locCoeff 0 (liouvilleLength op) (liouvilleMode op φ) :=
          locCoeff_le_gammaCoeff_mul op hφ_cont
      _ ≤ gammaCoeff op * (2 * liouvilleLength op / 3 + C_v * lam ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hhigh_v hγ_pos.le
      _ = gammaCoeff op * (2 * liouvilleLength op / 3) +
            (gammaCoeff op * C_v) * lam ^ (-(1 : ℝ) / 2) := by ring
      _ ≤ gammaCoeff op * (2 * liouvilleLength op / 3) + C * lam ^ (-(1 : ℝ) / 2) := by gcongr

/-- **Theorem 2, Part 1** for weak eigenpairs `(lam, u)` via the continuous Sobolev
representative `repFn op.hab u`. -/
theorem asymptotic_locCoeff_bounds_continuous_of_isWeakEigenpair {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    ∃ C > 0, ∃ Λ₀ > 0, ∀ {lam : ℝ} {u : SturmLiouville.IntervalW120 0 L},
      Λ₀ ≤ lam → IsWeakEigenpair op lam u →
      betaCoeff op * (2 * liouvilleLength op / 3) - C * lam ^ (-(1 : ℝ) / 2) ≤
          locCoeff 0 L (repFn op.hab u) ∧
        locCoeff 0 L (repFn op.hab u) ≤
          gammaCoeff op * (2 * liouvilleLength op / 3) + C * lam ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC, Λ₀, hΛ₀, hmain⟩ := asymptotic_locCoeff_bounds_continuous op hp2 hw2
  exact ⟨C, hC, Λ₀, hΛ₀, fun hlam hu ↦ hmain hlam (hu.toClassical (hp2.of_le (by norm_num)))⟩

/-- `Asymptotics.IsBigO` corollary for `locCoeff 0 B (liouvilleMode op (eigvec n)) - 2B/3` along
any sequence of classical eigenpairs with `eigval n → ∞`. -/
theorem isBigO_liouvilleMode_locCoeff_sub_continuous {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {eigval : ℕ → ℝ} {eigvec : ℕ → ℝ → ℝ}
    (heig : ∀ n, IsClassicalEigenpair op (eigval n) (eigvec n))
    (htend : Tendsto eigval atTop atTop) :
    (fun n ↦ locCoeff 0 (liouvilleLength op) (liouvilleMode op (eigvec n)) -
        2 * liouvilleLength op / 3) =O[atTop]
      fun n ↦ (eigval n) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC, Λ₀, hΛ₀, hbound⟩ := liouvilleMode_locCoeff_asymptotic_continuous op hp2 hw2
  rw [isBigO_iff]
  refine ⟨C, (tendsto_atTop.mp htend Λ₀).mono fun n hn ↦ ?_⟩
  have hpos : 0 < eigval n := lt_of_lt_of_le hΛ₀ hn
  have hrpow_nn : 0 ≤ (eigval n) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hpos.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrpow_nn]
  exact hbound hn (heig n)

/-- `Asymptotics.IsBigO` corollary for the lower and upper asymptotic excess of `locCoeff 0 L`
outside `[β(p, w) · (2B/3), γ(p, w) · (2B/3)]` along any sequence of classical eigenpairs with
`eigval n → ∞`. -/
theorem isBigO_locCoeff_excess_continuous {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {eigval : ℕ → ℝ} {eigvec : ℕ → ℝ → ℝ}
    (heig : ∀ n, IsClassicalEigenpair op (eigval n) (eigvec n))
    (htend : Tendsto eigval atTop atTop) :
    ((fun n ↦ max 0 (betaCoeff op * (2 * liouvilleLength op / 3) - locCoeff 0 L (eigvec n)))
        =O[atTop] fun n ↦ (eigval n) ^ (-(1 : ℝ) / 2)) ∧
      ((fun n ↦ max 0 (locCoeff 0 L (eigvec n) - gammaCoeff op * (2 * liouvilleLength op / 3)))
        =O[atTop] fun n ↦ (eigval n) ^ (-(1 : ℝ) / 2)) := by
  obtain ⟨C, hC, Λ₀, hΛ₀, hbound⟩ := asymptotic_locCoeff_bounds_continuous op hp2 hw2
  refine ⟨?_, ?_⟩
  · rw [isBigO_iff]
    refine ⟨C, (tendsto_atTop.mp htend Λ₀).mono fun n hn ↦ ?_⟩
    have hpos : 0 < eigval n := lt_of_lt_of_le hΛ₀ hn
    have hrpow_nn : 0 ≤ (eigval n) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hpos.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
      abs_of_nonneg hrpow_nn]
    exact max_le (by positivity) (by linarith [(hbound hn (heig n)).1])
  · rw [isBigO_iff]
    refine ⟨C, (tendsto_atTop.mp htend Λ₀).mono fun n hn ↦ ?_⟩
    have hpos : 0 < eigval n := lt_of_lt_of_le hΛ₀ hn
    have hrpow_nn : 0 ≤ (eigval n) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hpos.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
      abs_of_nonneg hrpow_nn]
    exact max_le (by positivity) (by linarith [(hbound hn (heig n)).2])

end ContinuousAsymptotic

end Papers.arxiv_2306_16137

end
