module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weslley da Silva Pereira, "An algorithm for
   scaling vectors by the reciprocal of a complex number", arXiv:2311.05736,
   https://arxiv.org/abs/2311.05736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.ComplexError
public import Papers.arxiv_2311_05736.Algorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Error Analysis and Operation Counts for Complex Reciprocal Scaling

Formalization of Section 3 (and the Section 5 operation-count comparison) of Weslley da Silva
Pereira, *"An algorithm for scaling vectors by the reciprocal of a complex number"*
(`arXiv:2311.05736`), proved in Lean with standard Lean axioms on top of
`PaperLib.NumericalAnalysis.FloatingPoint.ComplexError` and
`Papers.«arxiv-2311.05736».Algorithm`.

## Main declarations

- Case 1 (`a.im = 0`, `a.re ≠ 0`): `flCase1Entry`, `case1_componentwise_error_le`,
  `case1_ieee_safe_error_and_opCount_of_normal`, `case1_ieee_safe_error_and_opCount`,
  `case1_scaled_opCount`.
- Case 2 (`a.re = 0`, `a.im ≠ 0`): `flCase2Entry`, `case2_componentwise_error_le`,
  `flCase2UnoptEntry`, `case2_unopt_normwise_error_le`, `case2_unopt_inf_hasNaN`,
  `case2_opt_inf_not_hasNaN`, `case2UnoptOpCount`, `case2_opCount_le_unopt`,
  `case2_safe_opCount_lt_unopt`, `case2_safe_opCount`, `case2_scaled_opCount`, `case2_opCount`,
  `case2_ieee_safe_error_and_opCount`, and `erratum_sec3_2_zero_div_and_safeRange`.
- Case 3 (`a.re ≠ 0`, `a.im ≠ 0`) and comparisons: `flRecipUr`, `flRecipUi`, `flCase3Recip`,
  `flCase3Entry`, `flRecipUr_mul_enclosure`, `flRealDiv_flRecipUr_pert`, `flRealDiv_flRecipUi_pert`,
  `case3_normwise_error_le`, `case3_vec_normwise_error_le`, `case3a_ieee_normwise_error_le`,
  `case3a_ieee_witness_one_add_I`, `three_halves_mul_gammaConst_four_le_gammaConst_six`,
  `gammaConst_six_div_gammaConst_four_tendsto`, `case3_bound_vs_complexDiv_le`,
  `case3_bound_ratio_tendsto`, `case3_opCounts_and_vs_complexDiv`,
  `inSafeRange_one_and_invSmallestNormal_lt_recipUi_half_smallestNormal`,
  `erratum_sec3_3_ar_safe_insufficient`, and `erratum_sec3_3_ar_safe_not_necessary`.

## Source correspondence

- `main.tex` (Section 3 and Section 5 operation-count summary,
  `arXiv:2311.05736`).

## Formalization notes

- Section 3.2 and Section 3.3 safe-range / zero-divisor discrepancies formalized directly via
  `erratum_sec3_2_zero_div_and_safeRange`, `erratum_sec3_3_ar_safe_insufficient`, and
  `erratum_sec3_3_ar_safe_not_necessary`; see `## Formalization Notes` in
  `Papers/arxiv-2311.05736/README.md`.
-/

public section

namespace Papers.arxiv_2311_05736

section Helpers

open FloatingPoint Filter Topology

private lemma two_mul_unitRoundoff_lt_one {p : ℕ} (hp : 2 ≤ p) : 2 * unitRoundoff p < 1 := by
  have hle : unitRoundoff p ≤ 1 / 4 := by
    rw [unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 / 4 := by norm_num
  linarith

private lemma six_mul_unitRoundoff_lt_one {p : ℕ} (hp : 3 ≤ p) : 6 * unitRoundoff p < 1 := by
  have hle : unitRoundoff p ≤ 1 / 8 := by
    rw [unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-3 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 / 8 := by norm_num
  linarith

private lemma abs_le_gammaConst_one {u δ : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (hδ : |δ| ≤ u) :
    |δ| ≤ gammaConst 1 u :=
  le_trans hδ (le_gammaConst_one hu hu1)

private lemma isFloatRound_rnFormat_zero_or_normal (fmt : BinaryFormat) {x : ℝ}
    (hx : x = 0 ∨ (smallestNormal fmt ≤ |x| ∧ |x| < overflowThreshold fmt)) :
    ∃ x_hat : ℝ, rnFormat fmt x = .finite x_hat ∧
      IsFloatRound (unitRoundoff fmt.precision) x x_hat := by
  rcases hx with rfl | ⟨hlo, hhi⟩
  · exact ⟨0, rnFormat_zero fmt, isFloatRound_self (unitRoundoff_pos fmt.precision).le 0⟩
  · exact isFloatRound_rnFormat_normal fmt hlo hhi

private lemma normal_product_of_margin (fmt : BinaryFormat) (hp2 : 2 ≤ fmt.precision)
    {a r δ t : ℝ} (hr_val : r = 1 / a * (1 + δ)) (hδ : |δ| ≤ unitRoundoff fmt.precision)
    (ht : t = 0 ∨ (smallestNormal fmt ≤ (1 - unitRoundoff fmt.precision) * |a⁻¹ * t| ∧
      (1 + unitRoundoff fmt.precision) * |a⁻¹ * t| < overflowThreshold fmt)) :
    r * t = 0 ∨ (smallestNormal fmt ≤ |r * t| ∧ |r * t| < overflowThreshold fmt) := by
  rcases ht with rfl | ⟨hlo, hhi⟩
  · exact Or.inl (mul_zero r)
  · right
    have hu2 : 2 * unitRoundoff fmt.precision < 1 := two_mul_unitRoundoff_lt_one hp2
    have hnonneg : 0 ≤ 1 + δ := by linarith [(abs_le.mp hδ).1]
    have h1d_lo : 1 - unitRoundoff fmt.precision ≤ |1 + δ| := by
      rw [abs_of_nonneg hnonneg]; linarith [(abs_le.mp hδ).1]
    have h1d_hi : |1 + δ| ≤ 1 + unitRoundoff fmt.precision := by
      calc |1 + δ| ≤ |1| + |δ| := abs_add_le 1 δ
        _ = 1 + |δ| := by simp
        _ ≤ 1 + unitRoundoff fmt.precision := by linarith
    have hrt : |r * t| = |1 + δ| * |a⁻¹ * t| := by
      rw [hr_val, one_div, show a⁻¹ * (1 + δ) * t = (1 + δ) * (a⁻¹ * t) by ring, abs_mul]
    rw [hrt]
    exact ⟨le_trans hlo (mul_le_mul_of_nonneg_right h1d_lo (abs_nonneg _)),
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1d_hi (abs_nonneg _)) hhi⟩

private lemma extDiv_one_safe_isFloatRound (fmt : BinaryFormat) {u : ExtFloat}
    (hu : extInSafeRange fmt u) :
    ∃ r : ℝ, extDiv fmt (.finite 1) u = .finite r ∧
      IsFloatRound (unitRoundoff fmt.precision) (1 / u.toReal) r ∧ smallestNormal fmt ≤ |r| ∧
      r ≠ 0 := by
  rcases u with x | s | _
  · rw [extInSafeRange_finite] at hu
    have hsafe_inv : inSafeRange fmt (1 / x) := by
      simpa [one_div] using (inSafeRange_inv_iff fmt x).mpr hu
    rw [inSafeRange_iff] at hu hsafe_inv
    have hlo := hsafe_inv.1
    have hhi := lt_of_le_of_lt hsafe_inv.2 (invSmallestNormal_lt_overflowThreshold fmt)
    obtain ⟨r, hr_rn, hr_round⟩ := isFloatRound_rnFormat_normal fmt hlo hhi
    have hx_ne : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hu.1)
    have hr_eq : extDiv fmt (.finite 1) (.finite x) = .finite r := by
      rw [extDiv_finite_finite_of_ne_zero fmt 1 hx_ne, hr_rn]
    have hp1 : 1 ≤ fmt.precision := fmt.one_le_precision
    have hr_val : r = rnBinade fmt.precision (1 / x) := by
      rw [rnFormat_eq_finite_rnBinade fmt hlo hhi] at hr_rn
      injection hr_rn with h; exact h.symm
    have hfix : rnBinade fmt.precision (smallestNormal fmt) = smallestNormal fmt := by
      rw [smallestNormal_def]; exact rnBinade_zpow_two hp1 fmt.minNormalExponent
    have hsf_r : smallestNormal fmt ≤ |r| := by
      rw [hr_val]
      rcases le_total 0 (1 / x) with h0 | h0
      · have hnn : 0 ≤ rnBinade fmt.precision (1 / x) := by
          simpa [rnBinade_zero] using rnBinade_mono hp1 h0
        rw [abs_of_nonneg hnn]
        rw [abs_of_nonneg h0] at hlo
        exact hfix ▸ rnBinade_mono hp1 hlo
      · have hnp : rnBinade fmt.precision (1 / x) ≤ 0 := by
          simpa [rnBinade_zero] using rnBinade_mono hp1 h0
        rw [abs_of_nonpos hnp, ← rnBinade_neg]
        rw [abs_of_nonpos h0] at hlo
        exact hfix ▸ rnBinade_mono hp1 hlo
    exact ⟨r, hr_eq, by simpa [formatUnitRoundoff_def] using hr_round, hsf_r,
      abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) hsf_r)⟩
  · simp at hu
  · simp at hu

private lemma re_ne_zero_of_classifyBranch_case3a {fmt : BinaryFormat} {a : ℂ}
    (h : classifyBranch fmt (ExtComplex.ofComplex a) = .case3a) : a.re ≠ 0 := by
  intro h0
  by_cases him : a.im = 0
  · have hbr := classifyBranch_eq_case1Safe fmt (a := ExtComplex.ofComplex a)
      (by simp [him]) (Or.inr (Or.inl (by simp [h0])))
    rw [hbr] at h; cases h
  · by_cases hsafe : extInSafeRange fmt (ExtComplex.ofComplex a).im
    · have hbr := classifyBranch_eq_case2Safe fmt (a := ExtComplex.ofComplex a)
        (by simp [him]) (by simp [h0]) (Or.inl hsafe)
      rw [hbr] at h; cases h
    · have hbr := classifyBranch_eq_case2Scaled fmt (a := ExtComplex.ofComplex a)
        (by simp [him]) (by simp [h0]) (by simp) hsafe
      rw [hbr] at h; cases h

private lemma im_ne_zero_of_classifyBranch_case3a {fmt : BinaryFormat} {a : ℂ}
    (h : classifyBranch fmt (ExtComplex.ofComplex a) = .case3a) : a.im ≠ 0 := by
  intro h0
  by_cases hre : a.re = 0
  · have hbr := classifyBranch_eq_case1Safe fmt (a := ExtComplex.ofComplex a)
      (by simp [h0]) (Or.inr (Or.inl (by simp [hre])))
    rw [hbr] at h; cases h
  · by_cases hsafe : extInSafeRange fmt (ExtComplex.ofComplex a).re
    · have hbr := classifyBranch_eq_case1Safe fmt (a := ExtComplex.ofComplex a)
        (by simp [h0]) (Or.inl ⟨by simp, hsafe⟩)
      rw [hbr] at h; cases h
    · have hbr := classifyBranch_eq_case1Scaled fmt (a := ExtComplex.ofComplex a)
        (by simp [h0]) (by simp) (by simp [hre]) hsafe
      rw [hbr] at h; cases h

private lemma two_zpow_mul_eq (a b c : ℤ) (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by rw [← zpow_add₀ (by norm_num), h]

private lemma two_zpow_div_eq (a b c : ℤ) (h : a - b = c) :
    (2 : ℝ) ^ a / (2 : ℝ) ^ b = (2 : ℝ) ^ c := by rw [← zpow_sub₀ (by norm_num), h]

private lemma two_zpow_le (a b : ℤ) (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

private lemma two_zpow_lt (a b : ℤ) (h : a < b) : (2 : ℝ) ^ a < (2 : ℝ) ^ b :=
  zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) h

end Helpers

/-! ### Case 1: `a.im = 0`, `a.re ≠ 0` -/

section Case1

open FloatingPoint

/-- Floating-point entry computation for Case 1 (`a.im = 0`, `a.re ≠ 0`):
`fl((s / a.re) * ((1 / s) * x))` with scalar division perturbation `δ₁` and real-by-complex
multiplication perturbations `δ₂, δ₃`. -/
noncomputable def flCase1Entry (s : ℝ) (a x : ℂ) (δ₁ δ₂ δ₃ : ℝ) : ℂ :=
  flRealComplexMul (flRealDiv s a.re δ₁) (((s⁻¹ : ℝ) : ℂ) * x) δ₂ δ₃

/-- Definitional expansion of `flCase1Entry`. -/
theorem flCase1Entry_def (s : ℝ) (a x : ℂ) (δ₁ δ₂ δ₃ : ℝ) :
    flCase1Entry s a x δ₁ δ₂ δ₃ =
      flRealComplexMul (flRealDiv s a.re δ₁) (((s⁻¹ : ℝ) : ℂ) * x) δ₂ δ₃ := by rfl

/-- Real part of `flCase1Entry`. -/
@[simp, grind =] theorem flCase1Entry_re (s : ℝ) (a x : ℂ) (δ₁ δ₂ δ₃ : ℝ) :
    (flCase1Entry s a x δ₁ δ₂ δ₃).re = flMul (flRealDiv s a.re δ₁) (s⁻¹ * x.re) δ₂ := by
  simp [flCase1Entry_def]

/-- Imaginary part of `flCase1Entry`. -/
@[simp, grind =] theorem flCase1Entry_im (s : ℝ) (a x : ℂ) (δ₁ δ₂ δ₃ : ℝ) :
    (flCase1Entry s a x δ₁ δ₂ δ₃).im = flMul (flRealDiv s a.re δ₁) (s⁻¹ * x.im) δ₃ := by
  simp [flCase1Entry_def]

/-- Zero-perturbation evaluation of `flCase1Entry`. -/
@[simp, grind =] theorem flCase1Entry_zero_pert (s : ℝ) (a x : ℂ) :
    flCase1Entry s a x 0 0 0 = ((s / a.re : ℝ) : ℂ) * (((s⁻¹ : ℝ) : ℂ) * x) := by
  simp [flCase1Entry_def]

/-- Under `a.im = 0`, `a.re ≠ 0`, and `s ≠ 0`, `flCase1Entry s a x 0 0 0 = a⁻¹ * x`. -/
theorem flCase1Entry_zero_pert_eq_inv_mul {s : ℝ} {a : ℂ} (him : a.im = 0) (hre : a.re ≠ 0)
    (hs : s ≠ 0) (x : ℂ) : flCase1Entry s a x 0 0 0 = a⁻¹ * x := by
  rw [flCase1Entry_zero_pert, scaled_recip_case1_eq_inv_mul him hre hs x]

/-- Componentwise and normwise error bound for Case 1 (`a.im = 0`, `a.re ≠ 0`): relative error in
both real and imaginary parts and normwise relative error are bounded by `gammaConst 2 u`. -/
theorem case1_componentwise_error_le {s : ℝ} {a x : ℂ} {u δ₁ δ₂ δ₃ : ℝ}
    (him : a.im = 0) (hre : a.re ≠ 0) (hs : s ≠ 0) (hu : 0 ≤ u) (h2u : 2 * u < 1)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) (hδ₃ : |δ₃| ≤ u) :
    |(a⁻¹ * x - flCase1Entry s a x δ₁ δ₂ δ₃).re| ≤ gammaConst 2 u * |(a⁻¹ * x).re| ∧
      |(a⁻¹ * x - flCase1Entry s a x δ₁ δ₂ δ₃).im| ≤ gammaConst 2 u * |(a⁻¹ * x).im| ∧
      ‖a⁻¹ * x - flCase1Entry s a x δ₁ δ₂ δ₃‖ ≤ gammaConst 2 u * ‖a⁻¹ * x‖ := by
  set z : ℂ := ((s⁻¹ : ℝ) : ℂ) * x
  set c : ℝ := s / a.re
  set c_hat : ℝ := flRealDiv s a.re δ₁
  have hθ : |δ₁| ≤ gammaConst 1 u := abs_le_gammaConst_one hu (by linarith) hδ₁
  have hc_hat : c_hat = c * (1 + δ₁) := by simp [c_hat, c, flRealDiv_def]
  have hcz : (c : ℂ) * z = a⁻¹ * x := scaled_recip_case1_eq_inv_mul him hre hs x
  have hre_bnd := abs_re_sub_flRealComplexMul_le (k := 1) (δ₂ := δ₃) z hu
    (by norm_num; exact h2u) hc_hat hθ hδ₂
  have him_bnd := abs_im_sub_flRealComplexMul_le (k := 1) (δ₁ := δ₂) z hu
    (by norm_num; exact h2u) hc_hat hθ hδ₃
  have hnorm_bnd := norm_realComplexMul_sub_flRealComplexMul_le (k := 1) z hu
    (by norm_num; exact h2u) hc_hat hθ hδ₂ hδ₃
  have hcz_re : c * z.re = (a⁻¹ * x).re := by simpa using congrArg Complex.re hcz
  have hcz_im : c * z.im = (a⁻¹ * x).im := by simpa using congrArg Complex.im hcz
  rw [hcz, hcz_re] at hre_bnd; rw [hcz, hcz_im] at him_bnd; rw [hcz] at hnorm_bnd
  exact ⟨hre_bnd, him_bnd, hnorm_bnd⟩

/-- IEEE-754 Case 1 safe-range error and operation-count bridge when `1 ≤ fmt.fracBits` and the
rounded reciprocal products with `x.re` and `x.im` vanish or lie in
`[smallestNormal fmt, overflowThreshold fmt)`. -/
theorem case1_ieee_safe_error_and_opCount_of_normal (fmt : BinaryFormat) (hfrac : 1 ≤ fmt.fracBits)
    {a x : ℂ} (n : ℕ) (him : a.im = 0) (hsafe : inSafeRange fmt a.re)
    (hxre : x.re = 0 ∨
      (smallestNormal fmt ≤ |(extDiv fmt (.finite 1) (.finite a.re)).toReal * x.re| ∧
        |(extDiv fmt (.finite 1) (.finite a.re)).toReal * x.re| < overflowThreshold fmt))
    (hxim : x.im = 0 ∨
      (smallestNormal fmt ≤ |(extDiv fmt (.finite 1) (.finite a.re)).toReal * x.im| ∧
        |(extDiv fmt (.finite 1) (.finite a.re)).toReal * x.im| < overflowThreshold fmt)) :
    classifyBranch fmt (ExtComplex.ofComplex a) = .case1Safe ∧
      extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n = 2 * n ∧
      |(a⁻¹ * x -
          (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex).re| ≤
        gammaConst 2 (unitRoundoff fmt.precision) * |(a⁻¹ * x).re| ∧
      |(a⁻¹ * x -
          (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex).im| ≤
        gammaConst 2 (unitRoundoff fmt.precision) * |(a⁻¹ * x).im| ∧
      ‖a⁻¹ * x -
          (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex‖ ≤
        gammaConst 2 (unitRoundoff fmt.precision) * ‖a⁻¹ * x‖ := by
  have hp2 : 2 ≤ fmt.precision := by rw [BinaryFormat.precision_def]; omega
  have hre : a.re ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) ((inSafeRange_iff fmt a.re).mp hsafe).1)
  have hbr : classifyBranch fmt (ExtComplex.ofComplex a) = .case1Safe :=
    classifyBranch_eq_case1Safe fmt (a := ExtComplex.ofComplex a)
      (by simp [him]) (Or.inl ⟨by simp, by simpa using hsafe⟩)
  obtain ⟨r, hr_eq, hr_round, _, _⟩ :=
    extDiv_one_safe_isFloatRound fmt (u := .finite a.re) (by simpa using hsafe)
  obtain ⟨δ₁, hδ₁, hr_val⟩ := (isFloatRound_iff _ _ _).mp hr_round
  have hr_toReal : (extDiv fmt (.finite 1) (.finite a.re)).toReal = r := by simp [hr_eq]
  rw [hr_toReal] at hxre hxim
  obtain ⟨y_re, hy_re_rn, hy_re_round⟩ := isFloatRound_rnFormat_zero_or_normal fmt (x := r * x.re)
    (hxre.imp (fun h0 ↦ by simp [h0]) id)
  obtain ⟨y_im, hy_im_rn, hy_im_round⟩ := isFloatRound_rnFormat_zero_or_normal fmt (x := r * x.im)
    (hxim.imp (fun h0 ↦ by simp [h0]) id)
  obtain ⟨δ₂, hδ₂, hy_re_val⟩ := (isFloatRound_iff _ _ _).mp hy_re_round
  obtain ⟨δ₃, hδ₃, hy_im_val⟩ := (isFloatRound_iff _ _ _).mp hy_im_round
  have happly :
      (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex =
        flCase1Entry 1 a x δ₁ δ₂ δ₃ := by
    rw [extRecipApply_of_case1Safe hbr, extRealComplexMul_def]
    simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]
    rw [hr_eq, extMul_finite_finite, extMul_finite_finite, hy_re_rn, hy_im_rn]
    apply Complex.ext
    · simp only [ExtComplex.toComplex_re, ExtFloat.toReal_finite, flCase1Entry_re,
        flMul_def, flRealDiv_def, inv_one, one_mul]
      rw [hy_re_val, hr_val]; simp
    · simp only [ExtComplex.toComplex_im, ExtFloat.toReal_finite, flCase1Entry_im,
        flMul_def, flRealDiv_def, inv_one, one_mul]
      rw [hy_im_val, hr_val]; simp
  obtain ⟨h1, h2, h3⟩ := case1_componentwise_error_le him hre one_ne_zero
    (unitRoundoff_pos fmt.precision).le (two_mul_unitRoundoff_lt_one hp2) hδ₁ hδ₂ hδ₃
  rw [← happly] at h1 h2 h3
  exact ⟨hbr, extRecipScaleOpCount_case1Safe hbr n, h1, h2, h3⟩

/-- IEEE-754 Case 1 safe-range error and operation-count bridge from exact entry bounds. -/
theorem case1_ieee_safe_error_and_opCount (fmt : BinaryFormat) (hfrac : 1 ≤ fmt.fracBits)
    {a x : ℂ} (n : ℕ) (him : a.im = 0) (hsafe : inSafeRange fmt a.re)
    (hxre : x.re = 0 ∨
      (smallestNormal fmt ≤ (1 - unitRoundoff fmt.precision) * |a.re⁻¹ * x.re| ∧
        (1 + unitRoundoff fmt.precision) * |a.re⁻¹ * x.re| < overflowThreshold fmt))
    (hxim : x.im = 0 ∨
      (smallestNormal fmt ≤ (1 - unitRoundoff fmt.precision) * |a.re⁻¹ * x.im| ∧
        (1 + unitRoundoff fmt.precision) * |a.re⁻¹ * x.im| < overflowThreshold fmt)) :
    classifyBranch fmt (ExtComplex.ofComplex a) = .case1Safe ∧
      extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n = 2 * n ∧
      |(a⁻¹ * x -
          (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex).re| ≤
        gammaConst 2 (unitRoundoff fmt.precision) * |(a⁻¹ * x).re| ∧
      |(a⁻¹ * x -
          (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex).im| ≤
        gammaConst 2 (unitRoundoff fmt.precision) * |(a⁻¹ * x).im| ∧
      ‖a⁻¹ * x -
          (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex‖ ≤
        gammaConst 2 (unitRoundoff fmt.precision) * ‖a⁻¹ * x‖ := by
  have hp2 : 2 ≤ fmt.precision := by rw [BinaryFormat.precision_def]; omega
  obtain ⟨r, hr_eq, hr_round, _, hr_ne⟩ :=
    extDiv_one_safe_isFloatRound fmt (u := .finite a.re) (by simpa using hsafe)
  obtain ⟨δ₁, hδ₁, hr_val⟩ := (isFloatRound_iff _ _ _).mp hr_round
  have hr_val' : r = 1 / a.re * (1 + δ₁) := by simpa using hr_val
  have hmargin : ∀ t : ℝ,
      (t = 0 ∨ (smallestNormal fmt ≤ (1 - unitRoundoff fmt.precision) * |a.re⁻¹ * t| ∧
        (1 + unitRoundoff fmt.precision) * |a.re⁻¹ * t| < overflowThreshold fmt)) →
      t = 0 ∨ (smallestNormal fmt ≤ |r * t| ∧ |r * t| < overflowThreshold fmt) := by
    intro t ht
    rcases ht with rfl | hb
    · exact Or.inl rfl
    · rcases normal_product_of_margin fmt hp2 hr_val' hδ₁ (Or.inr hb) with h0 | hnorm
      · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hr_ne)
      · exact Or.inr hnorm
  have hxre' : x.re = 0 ∨
      (smallestNormal fmt ≤ |(extDiv fmt (.finite 1) (.finite a.re)).toReal * x.re| ∧
        |(extDiv fmt (.finite 1) (.finite a.re)).toReal * x.re| < overflowThreshold fmt) := by
    rw [hr_eq, ExtFloat.toReal_finite]; exact hmargin x.re hxre
  have hxim' : x.im = 0 ∨
      (smallestNormal fmt ≤ |(extDiv fmt (.finite 1) (.finite a.re)).toReal * x.im| ∧
        |(extDiv fmt (.finite 1) (.finite a.re)).toReal * x.im| < overflowThreshold fmt) := by
    rw [hr_eq, ExtFloat.toReal_finite]; exact hmargin x.im hxim
  exact case1_ieee_safe_error_and_opCount_of_normal fmt hfrac n him hsafe hxre' hxim'

/-- Operation count in Case 1 when `a.re ≠ 0` lies outside `inSafeRange fmt`:
`classifyBranch` selects `.case1Scaled` and `extRecipScaleOpCount` equals `4 * n`. -/
theorem case1_scaled_opCount (fmt : BinaryFormat) {a : ℂ} (him : a.im = 0) (hre : a.re ≠ 0)
    (hnsafe : ¬ inSafeRange fmt a.re) (n : ℕ) :
    classifyBranch fmt (ExtComplex.ofComplex a) = .case1Scaled ∧
      extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n = 4 * n := by
  have hbr : classifyBranch fmt (ExtComplex.ofComplex a) = .case1Scaled :=
    classifyBranch_eq_case1Scaled fmt (a := ExtComplex.ofComplex a)
      (by simp [him]) (by simp) (by simp [hre]) (by simpa using hnsafe)
  exact ⟨hbr, extRecipScaleOpCount_case1Scaled hbr n⟩

end Case1

/-! ### Case 2: `a.re = 0`, `a.im ≠ 0`, unoptimized variant, and zero-division counterexample -/

section Case2

open FloatingPoint

/-- Repaired floating-point entry computation for Case 2 (`a.re = 0`, `a.im ≠ 0`):
`fl((-(s / a.im) * i) * ((1 / s) * x))` dividing by `a.im` and avoiding zero multiplications. -/
noncomputable def flCase2Entry (s : ℝ) (a x : ℂ) (δ₁ δ₂ δ₃ : ℝ) : ℂ :=
  flImagComplexMul (-(flRealDiv s a.im δ₁)) (((s⁻¹ : ℝ) : ℂ) * x) δ₂ δ₃

/-- Definitional expansion of `flCase2Entry`. -/
theorem flCase2Entry_def (s : ℝ) (a x : ℂ) (δ₁ δ₂ δ₃ : ℝ) :
    flCase2Entry s a x δ₁ δ₂ δ₃ =
      flImagComplexMul (-(flRealDiv s a.im δ₁)) (((s⁻¹ : ℝ) : ℂ) * x) δ₂ δ₃ := by rfl

/-- Real part of `flCase2Entry`. -/
@[simp, grind =] theorem flCase2Entry_re (s : ℝ) (a x : ℂ) (δ₁ δ₂ δ₃ : ℝ) :
    (flCase2Entry s a x δ₁ δ₂ δ₃).re = flMul (flRealDiv s a.im δ₁) (s⁻¹ * x.im) δ₂ := by
  simp [flCase2Entry_def]

/-- Imaginary part of `flCase2Entry`. -/
@[simp, grind =] theorem flCase2Entry_im (s : ℝ) (a x : ℂ) (δ₁ δ₂ δ₃ : ℝ) :
    (flCase2Entry s a x δ₁ δ₂ δ₃).im = flMul (-(flRealDiv s a.im δ₁)) (s⁻¹ * x.re) δ₃ := by
  simp [flCase2Entry_def]

/-- Zero-perturbation evaluation of `flCase2Entry`. -/
@[simp, grind =] theorem flCase2Entry_zero_pert (s : ℝ) (a x : ℂ) :
    flCase2Entry s a x 0 0 0 =
      (-((s / a.im : ℝ) : ℂ) * Complex.I) * (((s⁻¹ : ℝ) : ℂ) * x) := by
  simp [flCase2Entry_def]

/-- Under `a.re = 0`, `a.im ≠ 0`, and `s ≠ 0`, `flCase2Entry s a x 0 0 0 = a⁻¹ * x`. -/
theorem flCase2Entry_zero_pert_eq_inv_mul {s : ℝ} {a : ℂ} (hre : a.re = 0) (him : a.im ≠ 0)
    (hs : s ≠ 0) (x : ℂ) : flCase2Entry s a x 0 0 0 = a⁻¹ * x := by
  rw [flCase2Entry_zero_pert, scaled_recip_case2_eq_inv_mul hre him hs x]

/-- Componentwise and normwise error bound for Case 2 (`a.re = 0`, `a.im ≠ 0`): relative error in
both real and imaginary parts and normwise relative error are bounded by `gammaConst 2 u`. -/
theorem case2_componentwise_error_le {s : ℝ} {a x : ℂ} {u δ₁ δ₂ δ₃ : ℝ}
    (hre : a.re = 0) (him : a.im ≠ 0) (hs : s ≠ 0) (hu : 0 ≤ u) (h2u : 2 * u < 1)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) (hδ₃ : |δ₃| ≤ u) :
    |(a⁻¹ * x - flCase2Entry s a x δ₁ δ₂ δ₃).re| ≤ gammaConst 2 u * |(a⁻¹ * x).re| ∧
      |(a⁻¹ * x - flCase2Entry s a x δ₁ δ₂ δ₃).im| ≤ gammaConst 2 u * |(a⁻¹ * x).im| ∧
      ‖a⁻¹ * x - flCase2Entry s a x δ₁ δ₂ δ₃‖ ≤ gammaConst 2 u * ‖a⁻¹ * x‖ := by
  set z : ℂ := ((s⁻¹ : ℝ) : ℂ) * x
  set c : ℝ := -(s / a.im)
  set c_hat : ℝ := -(flRealDiv s a.im δ₁)
  have hθ : |δ₁| ≤ gammaConst 1 u := abs_le_gammaConst_one hu (by linarith) hδ₁
  have hc_hat : c_hat = c * (1 + δ₁) := by simp [c_hat, c, flRealDiv_def]
  have hcz : (c : ℂ) * Complex.I * z = a⁻¹ * x := by
    simpa [c, z] using scaled_recip_case2_eq_inv_mul hre him hs x
  have hre_bnd := abs_re_sub_flImagComplexMul_le (k := 1) (δ₂ := δ₃) z hu
    (by norm_num; exact h2u) hc_hat hθ hδ₂
  have him_bnd := abs_im_sub_flImagComplexMul_le (k := 1) (δ₁ := δ₂) z hu
    (by norm_num; exact h2u) hc_hat hθ hδ₃
  have hnorm_bnd := norm_imagComplexMul_sub_flImagComplexMul_le (k := 1) z hu
    (by norm_num; exact h2u) hc_hat hθ hδ₂ hδ₃
  have hcz_re : |c * z.im| = |(a⁻¹ * x).re| := by
    rw [← hcz, Complex.mul_re, Complex.mul_im]; simp [abs_neg]
  have hcz_im : |c * z.re| = |(a⁻¹ * x).im| := by
    rw [← hcz, Complex.mul_im, Complex.mul_re]; simp
  rw [hcz, hcz_re] at hre_bnd; rw [hcz, hcz_im] at him_bnd; rw [hcz] at hnorm_bnd
  exact ⟨hre_bnd, him_bnd, hnorm_bnd⟩

/-- Unoptimized Case 2 floating-point entry via general complex multiplication `flComplexMul`
applied to `⟨0, -(flRealDiv s a.im δ₁)⟩` and `((1 / s) * x)`. -/
noncomputable def flCase2UnoptEntry (s : ℝ) (a x : ℂ) (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ : ℝ) : ℂ :=
  flComplexMul ⟨0, -(flRealDiv s a.im δ₁)⟩ (((s⁻¹ : ℝ) : ℂ) * x) δ₂ δ₃ δ₄ δ₅ δ₆ δ₇

/-- Definitional expansion of `flCase2UnoptEntry`. -/
theorem flCase2UnoptEntry_def (s : ℝ) (a x : ℂ) (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ : ℝ) :
    flCase2UnoptEntry s a x δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ =
      flComplexMul ⟨0, -(flRealDiv s a.im δ₁)⟩ (((s⁻¹ : ℝ) : ℂ) * x) δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ := by rfl

/-- Real part of `flCase2UnoptEntry`. -/
@[simp, grind =] theorem flCase2UnoptEntry_re (s : ℝ) (a x : ℂ)
    (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ : ℝ) :
    (flCase2UnoptEntry s a x δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇).re =
      flSub (flMul 0 (s⁻¹ * x.re) δ₂) (flMul (-(flRealDiv s a.im δ₁)) (s⁻¹ * x.im) δ₃) δ₆ := by
  simp [flCase2UnoptEntry_def]

/-- Imaginary part of `flCase2UnoptEntry`. -/
@[simp, grind =] theorem flCase2UnoptEntry_im (s : ℝ) (a x : ℂ)
    (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ : ℝ) :
    (flCase2UnoptEntry s a x δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇).im =
      flAdd (flMul 0 (s⁻¹ * x.im) δ₄) (flMul (-(flRealDiv s a.im δ₁)) (s⁻¹ * x.re) δ₅) δ₇ := by
  simp [flCase2UnoptEntry_def]

/-- Zero-perturbation evaluation of `flCase2UnoptEntry`. -/
@[simp, grind =] theorem flCase2UnoptEntry_zero_pert (s : ℝ) (a x : ℂ) :
    flCase2UnoptEntry s a x 0 0 0 0 0 0 0 =
      (⟨0, -(s / a.im)⟩ : ℂ) * (((s⁻¹ : ℝ) : ℂ) * x) := by
  simp [flCase2UnoptEntry_def]

/-- Under `a.re = 0`, `a.im ≠ 0`, and `s ≠ 0`, `flCase2UnoptEntry s a x 0 ... 0 = a⁻¹ * x`. -/
theorem flCase2UnoptEntry_zero_pert_eq_inv_mul {s : ℝ} {a : ℂ} (hre : a.re = 0) (him : a.im ≠ 0)
    (hs : s ≠ 0) (x : ℂ) : flCase2UnoptEntry s a x 0 0 0 0 0 0 0 = a⁻¹ * x := by
  rw [flCase2UnoptEntry_zero_pert]
  have hw : (⟨0, -(s / a.im)⟩ : ℂ) = -((s / a.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hw, scaled_recip_case2_eq_inv_mul hre him hs x]

/-- Normwise error bound `Real.sqrt 2 * gammaConst 3 u * ‖a⁻¹ * x‖` for unoptimized complex
multiplication in Case 2 when `3 * u < 1`. -/
theorem case2_unopt_normwise_error_le {s : ℝ} {a x : ℂ} {u δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ : ℝ}
    (hre : a.re = 0) (him : a.im ≠ 0) (hs : s ≠ 0) (hu : 0 ≤ u) (h3u : 3 * u < 1)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) (hδ₃ : |δ₃| ≤ u) (hδ₄ : |δ₄| ≤ u)
    (hδ₅ : |δ₅| ≤ u) (hδ₆ : |δ₆| ≤ u) (hδ₇ : |δ₇| ≤ u) :
    ‖a⁻¹ * x - flCase2UnoptEntry s a x δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇‖ ≤
      Real.sqrt 2 * gammaConst 3 u * ‖a⁻¹ * x‖ := by
  set w : ℂ := ⟨0, -(s / a.im)⟩
  set w_hat : ℂ := ⟨0, -(flRealDiv s a.im δ₁)⟩
  set z : ℂ := ((s⁻¹ : ℝ) : ℂ) * x
  have hu1 : u < 1 := by linarith
  have hwz : w * z = a⁻¹ * x := by
    have hw : w = -((s / a.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [w]
    rw [hw, scaled_recip_case2_eq_inv_mul hre him hs x]
  have hg1_nn : 0 ≤ gammaConst 1 u := gammaConst_nonneg 1 hu (by norm_num; exact hu1)
  have hθi : |δ₁| ≤ gammaConst 1 u := abs_le_gammaConst_one hu hu1 hδ₁
  have hre_hat : w_hat.re = w.re * (1 + 0) := by simp [w_hat, w]
  have him_hat : w_hat.im = w.im * (1 + δ₁) := by simp [w_hat, w, flRealDiv_def]
  have hbnd := norm_complexMul_sub_flComplexMul_perturbed_le (k := 1) (θ_r := 0) (θ_i := δ₁)
    w w_hat z δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ hu (by norm_num; exact h3u) hre_hat him_hat
    (by simpa using hg1_nn) hθi hδ₂ hδ₃ hδ₄ hδ₅ hδ₆ hδ₇
  rw [hwz] at hbnd; exact hbnd

/-- Unoptimized general complex multiplication generates `nan` (`0 * (+∞) = nan`) when scaling an
infinite component `⟨.inf false, .finite 0⟩` by `⟨.finite 0, .finite (-1)⟩`. -/
theorem case2_unopt_inf_hasNaN (fmt : BinaryFormat) :
    (extComplexMul fmt ⟨.finite 0, .finite (-1)⟩ ⟨.inf false, .finite 0⟩).hasNaN = true := by
  simp [extComplexMul_def]

/-- By contrast, the specialized purely imaginary scaling `extImagComplexMul` avoids multiplying
by `0` and produces no `nan` on `⟨.inf false, .finite 0⟩`. -/
theorem case2_opt_inf_not_hasNaN (fmt : BinaryFormat) :
    (extImagComplexMul fmt (.finite (-1)) ⟨.inf false, .finite 0⟩).hasNaN = false := by
  simp [extImagComplexMul_def]

/-- Unoptimized Case 2 operation count `6 * n` for an `n`-element vector using general complex
multiplication `flComplexMul` (`6` real operations per entry rather than `2`). -/
def case2UnoptOpCount (n : ℕ) : ℕ := 6 * n
/-- Definitional expansion of `case2UnoptOpCount`. -/
theorem case2UnoptOpCount_def (n : ℕ) : case2UnoptOpCount n = 6 * n := by rfl

/-- Operation count in Case 2 safe range (`a.re = 0`, `inSafeRange fmt a.im`). -/
theorem case2_safe_opCount (fmt : BinaryFormat) {a : ℂ} (hre : a.re = 0)
    (hsafe : inSafeRange fmt a.im) (n : ℕ) :
    classifyBranch fmt (ExtComplex.ofComplex a) = .case2Safe ∧
      extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n = 2 * n := by
  have him : a.im ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) ((inSafeRange_iff fmt a.im).mp hsafe).1)
  have hbr : classifyBranch fmt (ExtComplex.ofComplex a) = .case2Safe :=
    classifyBranch_eq_case2Safe fmt (a := ExtComplex.ofComplex a)
      (by simp [him]) (by simp [hre]) (Or.inl (by simpa using hsafe))
  exact ⟨hbr, extRecipScaleOpCount_case2Safe hbr n⟩

/-- Strict complexity saving `extRecipScaleOpCount fmt a n < case2UnoptOpCount n` (`2n < 6n`) in
Case 2 safe range for `0 < n`. -/
theorem case2_safe_opCount_lt_unopt (fmt : BinaryFormat) {a : ℂ} (hre : a.re = 0)
    (hsafe : inSafeRange fmt a.im) {n : ℕ} (hn : 0 < n) :
    extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n < case2UnoptOpCount n := by
  rw [(case2_safe_opCount fmt hre hsafe n).2, case2UnoptOpCount_def]; omega

/-- Both Case 2 branches (`2n` and `4n`) use at most `case2UnoptOpCount n` (`6n`) operations. -/
theorem case2_opCount_le_unopt (fmt : BinaryFormat) {a : ℂ} (hre : a.re = 0) (him : a.im ≠ 0)
    (n : ℕ) : extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n ≤ case2UnoptOpCount n := by
  rw [case2UnoptOpCount_def]
  by_cases hsafe : inSafeRange fmt a.im
  · rw [(case2_safe_opCount fmt hre hsafe n).2]; omega
  · have hbr := classifyBranch_eq_case2Scaled fmt (a := ExtComplex.ofComplex a)
      (by simp [him]) (by simp [hre]) (by simp) (by simpa using hsafe)
    rw [extRecipScaleOpCount_case2Scaled hbr n]; omega

/-- Operation count in Case 2 scaled branch (`a.re = 0`, `a.im ≠ 0`, `¬ inSafeRange fmt a.im`). -/
theorem case2_scaled_opCount (fmt : BinaryFormat) {a : ℂ} (hre : a.re = 0) (him : a.im ≠ 0)
    (hnsafe : ¬ inSafeRange fmt a.im) (n : ℕ) :
    classifyBranch fmt (ExtComplex.ofComplex a) = .case2Scaled ∧
      extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n = 4 * n := by
  have hbr : classifyBranch fmt (ExtComplex.ofComplex a) = .case2Scaled :=
    classifyBranch_eq_case2Scaled fmt (a := ExtComplex.ofComplex a)
      (by simp [him]) (by simp [hre]) (by simp) (by simpa using hnsafe)
  exact ⟨hbr, extRecipScaleOpCount_case2Scaled hbr n⟩

/-- Combined operation counts for Case 2 (`a.re = 0`, `a.im ≠ 0`): `2 * n` when
`inSafeRange fmt a.im` and `4 * n` when `¬ inSafeRange fmt a.im`. -/
theorem case2_opCount (fmt : BinaryFormat) {a : ℂ} (hre : a.re = 0) (him : a.im ≠ 0) (n : ℕ) :
    (inSafeRange fmt a.im → extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n = 2 * n) ∧
      (¬ inSafeRange fmt a.im → extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n = 4 * n) :=
  ⟨fun hs ↦ (case2_safe_opCount fmt hre hs n).2,
    fun hns ↦ (case2_scaled_opCount fmt hre him hns n).2⟩

/-- IEEE-754 Case 2 safe-range error and operation-count bridge when `1 ≤ fmt.fracBits` and the
rounded reciprocal products vanish or lie in `[smallestNormal fmt, overflowThreshold fmt)`. -/
theorem case2_ieee_safe_error_and_opCount (fmt : BinaryFormat) (hfrac : 1 ≤ fmt.fracBits)
    {a x : ℂ} (n : ℕ) (hre : a.re = 0) (hsafe : inSafeRange fmt a.im)
    (hxre : x.re = 0 ∨
      (smallestNormal fmt ≤ (1 - unitRoundoff fmt.precision) * |a.im⁻¹ * x.re| ∧
        (1 + unitRoundoff fmt.precision) * |a.im⁻¹ * x.re| < overflowThreshold fmt))
    (hxim : x.im = 0 ∨
      (smallestNormal fmt ≤ (1 - unitRoundoff fmt.precision) * |a.im⁻¹ * x.im| ∧
        (1 + unitRoundoff fmt.precision) * |a.im⁻¹ * x.im| < overflowThreshold fmt)) :
    classifyBranch fmt (ExtComplex.ofComplex a) = .case2Safe ∧
      extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n = 2 * n ∧
      |(a⁻¹ * x -
          (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex).re| ≤
        gammaConst 2 (unitRoundoff fmt.precision) * |(a⁻¹ * x).re| ∧
      |(a⁻¹ * x -
          (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex).im| ≤
        gammaConst 2 (unitRoundoff fmt.precision) * |(a⁻¹ * x).im| ∧
      ‖a⁻¹ * x -
          (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex‖ ≤
        gammaConst 2 (unitRoundoff fmt.precision) * ‖a⁻¹ * x‖ := by
  have hp2 : 2 ≤ fmt.precision := by rw [BinaryFormat.precision_def]; omega
  have him : a.im ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (smallestNormal_pos fmt) ((inSafeRange_iff fmt a.im).mp hsafe).1)
  obtain ⟨hbr, hop⟩ := case2_safe_opCount fmt hre hsafe n
  obtain ⟨r, hr_eq, hr_round, _, _⟩ :=
    extDiv_one_safe_isFloatRound fmt (u := .finite a.im) (by simpa using hsafe)
  obtain ⟨δ₁, hδ₁, hr_val⟩ := (isFloatRound_iff _ _ _).mp hr_round
  have hr_val' : r = 1 / a.im * (1 + δ₁) := by simpa using hr_val
  have hr_neg : extDiv fmt (.finite (-1)) (.finite a.im) = .finite (-r) := by
    have h1 : extDiv fmt (.finite (-1)) (.finite a.im) =
        (extDiv fmt (.finite 1) (.finite a.im)).extNeg := by
      rw [extDiv_finite_finite_of_ne_zero fmt (-1) him,
        extDiv_finite_finite_of_ne_zero fmt 1 him, neg_div, rnFormat_neg]
    rw [h1, hr_eq, ExtFloat.extNeg_finite]
  have hprod_im : r * x.im = 0 ∨
      (smallestNormal fmt ≤ |r * x.im| ∧ |r * x.im| < overflowThreshold fmt) :=
    normal_product_of_margin fmt hp2 hr_val' hδ₁ hxim
  have hprod_re : -r * x.re = 0 ∨
      (smallestNormal fmt ≤ |-r * x.re| ∧ |-r * x.re| < overflowThreshold fmt) := by
    simpa [neg_mul, abs_neg] using normal_product_of_margin fmt hp2 hr_val' hδ₁ hxre
  obtain ⟨y_re, hy_re_rn, hy_re_round⟩ := isFloatRound_rnFormat_zero_or_normal fmt hprod_im
  obtain ⟨y_im, hy_im_rn, hy_im_round⟩ := isFloatRound_rnFormat_zero_or_normal fmt hprod_re
  obtain ⟨δ₂, hδ₂, hy_re_val⟩ := (isFloatRound_iff _ _ _).mp hy_re_round
  obtain ⟨δ₃, hδ₃, hy_im_val⟩ := (isFloatRound_iff _ _ _).mp hy_im_round
  have happly :
      (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex =
        flCase2Entry 1 a x δ₁ δ₂ δ₃ := by
    rw [extRecipApply_of_case2Safe hbr, extImagComplexMul_def]
    simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]
    rw [hr_neg, ExtFloat.extNeg_finite, neg_neg, extMul_finite_finite, extMul_finite_finite,
      hy_re_rn, hy_im_rn]
    apply Complex.ext
    · simp only [ExtComplex.toComplex_re, ExtFloat.toReal_finite, flCase2Entry_re,
        flMul_def, flRealDiv_def, inv_one, one_mul]
      rw [hy_re_val, hr_val]; simp
    · simp only [ExtComplex.toComplex_im, ExtFloat.toReal_finite, flCase2Entry_im,
        flMul_def, flRealDiv_def, inv_one, one_mul]
      rw [hy_im_val, hr_val]; simp
  obtain ⟨h1, h2, h3⟩ := case2_componentwise_error_le hre him one_ne_zero
    (unitRoundoff_pos fmt.precision).le (two_mul_unitRoundoff_lt_one hp2) hδ₁ hδ₂ hδ₃
  rw [← happly] at h1 h2 h3
  exact ⟨hbr, hop, h1, h2, h3⟩

/-- Pure-imaginary Case 2 zero-division and safe-range counterexample on `binary32Format`: for
`a = Complex.I` and `x = 1`, dividing by `a.re` and testing safe range on `a.re` fails whereas
using `a.im` succeeds. Here `a.re = 0` yields
`((0 : ℂ) - ((s / a.re : ℝ) : ℂ) * Complex.I) * (((s⁻¹ : ℝ) : ℂ) * x) = 0 ≠ a⁻¹ * x`
with `a⁻¹ * x = -Complex.I` for every `s`, and `¬ inSafeRange binary32Format a.re`, whereas
`inSafeRange binary32Format a.im` holds, `classifyBranch` chooses `.case2Safe`, and
`extRecipScaleOpCount` equals `2 * n`. -/
theorem erratum_sec3_2_zero_div_and_safeRange :
    let a : ℂ := Complex.I; let x : ℂ := 1
    a.re = 0 ∧ a.im = 1 ∧ a.im ≠ 0 ∧
      (∀ s : ℝ,
        ((0 : ℂ) - ((s / a.re : ℝ) : ℂ) * Complex.I) * (((s⁻¹ : ℝ) : ℂ) * x) = 0 ∧
          (0 : ℂ) ≠ a⁻¹ * x ∧ a⁻¹ * x = -Complex.I) ∧
      ¬ inSafeRange binary32Format a.re ∧
      inSafeRange binary32Format a.im ∧
      classifyBranch binary32Format (ExtComplex.ofComplex a) = .case2Safe ∧
      (∀ n : ℕ, extRecipScaleOpCount binary32Format (ExtComplex.ofComplex a) n = 2 * n) := by
  intro a x
  have hre : a.re = 0 := by simp [a]
  have him : a.im = 1 := by simp [a]
  have him_ne : a.im ≠ 0 := by simp [him]
  have hinv_x : a⁻¹ * x = -Complex.I := by simp [a, x]
  have hzero_ne : (0 : ℂ) ≠ -Complex.I := by
    intro heq; have := congrArg Complex.im heq; simp at this
  have hnsafe_re : ¬ inSafeRange binary32Format a.re := by
    rw [inSafeRange_iff, hre, abs_zero]
    exact fun h ↦ by linarith [smallestNormal_pos binary32Format, h.1]
  have hsafe_im : inSafeRange binary32Format a.im := by
    rw [him]; exact inSafeRange_one (by simp [binary32Format_def])
  have hbr : classifyBranch binary32Format (ExtComplex.ofComplex a) = .case2Safe :=
    (case2_safe_opCount binary32Format hre hsafe_im 0).1
  refine ⟨hre, him, him_ne, ?_, hnsafe_re, hsafe_im, hbr, fun n ↦
    (case2_safe_opCount binary32Format hre hsafe_im n).2⟩
  intro s; refine ⟨by simp [hre], ?_, hinv_x⟩; rw [hinv_x]; exact hzero_ne

end Case2

/-! ### Case 3: `a.re ≠ 0`, `a.im ≠ 0`, error analysis, comparison, and Case 3 counterexamples -/

section Case3

open FloatingPoint Filter Topology

/-- Floating-point evaluation of `u_r = a_r + a_i (a_i / a_r)`. -/
noncomputable def flRecipUr (ar ai δ₁ δ₂ δ₃ : ℝ) : ℝ :=
  flAdd ar (flMul ai (flRealDiv ai ar δ₁) δ₂) δ₃

/-- Definitional expansion of `flRecipUr`. -/
theorem flRecipUr_def (ar ai δ₁ δ₂ δ₃ : ℝ) :
    flRecipUr ar ai δ₁ δ₂ δ₃ = flAdd ar (flMul ai (flRealDiv ai ar δ₁) δ₂) δ₃ := by rfl

/-- Zero-perturbation evaluation of `flRecipUr`. -/
@[simp, grind =] theorem flRecipUr_zero_pert (ar ai : ℝ) :
    flRecipUr ar ai 0 0 0 = recipUr ar ai := by
  simp [flRecipUr_def, recipUr_def]

/-- Floating-point evaluation of `u_i = a_i + a_r (a_r / a_i)`. -/
noncomputable def flRecipUi (ar ai δ₄ δ₅ δ₆ : ℝ) : ℝ :=
  flAdd ai (flMul ar (flRealDiv ar ai δ₄) δ₅) δ₆

/-- Definitional expansion of `flRecipUi`. -/
theorem flRecipUi_def (ar ai δ₄ δ₅ δ₆ : ℝ) :
    flRecipUi ar ai δ₄ δ₅ δ₆ = flAdd ai (flMul ar (flRealDiv ar ai δ₄) δ₅) δ₆ := by rfl

/-- Symmetry `flRecipUi ar ai δ₄ δ₅ δ₆ = flRecipUr ai ar δ₄ δ₅ δ₆`. -/
theorem flRecipUi_eq_flRecipUr_swap (ar ai δ₄ δ₅ δ₆ : ℝ) :
    flRecipUi ar ai δ₄ δ₅ δ₆ = flRecipUr ai ar δ₄ δ₅ δ₆ := by rfl

/-- Zero-perturbation evaluation of `flRecipUi`. -/
@[simp, grind =] theorem flRecipUi_zero_pert (ar ai : ℝ) :
    flRecipUi ar ai 0 0 0 = recipUi ar ai := by
  simp [flRecipUi_def, recipUi_def]

/-- Floating-point evaluation of the scaled reciprocal `b = ⟨s / u_r, -(s / u_i)⟩` in Case 3. -/
noncomputable def flCase3Recip (s ar ai δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ : ℝ) : ℂ :=
  ⟨flRealDiv s (flRecipUr ar ai δ₁ δ₂ δ₃) δ₇, -(flRealDiv s (flRecipUi ar ai δ₄ δ₅ δ₆) δ₈)⟩

/-- Definitional expansion of `flCase3Recip`. -/
theorem flCase3Recip_def (s ar ai δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ : ℝ) :
    flCase3Recip s ar ai δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ =
      ⟨flRealDiv s (flRecipUr ar ai δ₁ δ₂ δ₃) δ₇,
        -(flRealDiv s (flRecipUi ar ai δ₄ δ₅ δ₆) δ₈)⟩ := by
  rfl

/-- Real part of `flCase3Recip`. -/
@[simp, grind =] theorem flCase3Recip_re (s ar ai δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ : ℝ) :
    (flCase3Recip s ar ai δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈).re =
      flRealDiv s (flRecipUr ar ai δ₁ δ₂ δ₃) δ₇ := by rfl

/-- Imaginary part of `flCase3Recip`. -/
@[simp, grind =] theorem flCase3Recip_im (s ar ai δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ : ℝ) :
    (flCase3Recip s ar ai δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈).im =
      -(flRealDiv s (flRecipUi ar ai δ₄ δ₅ δ₆) δ₈) := by rfl

/-- Zero-perturbation evaluation of `flCase3Recip`. -/
@[simp, grind =] theorem flCase3Recip_zero_pert (s ar ai : ℝ) :
    flCase3Recip s ar ai 0 0 0 0 0 0 0 0 = ⟨s / recipUr ar ai, -(s / recipUi ar ai)⟩ := by
  simp [flCase3Recip_def]

/-- Full Case 3 floating-point entry evaluation `fl(b * ((1 / s) * x))` using 14 rounding
perturbations `δ₁..δ₈` and `η₁..η₆`. -/
noncomputable def flCase3Entry (s : ℝ) (a x : ℂ)
    (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ η₁ η₂ η₃ η₄ η₅ η₆ : ℝ) : ℂ :=
  flComplexMul (flCase3Recip s a.re a.im δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈) (((s⁻¹ : ℝ) : ℂ) * x)
    η₁ η₂ η₃ η₄ η₅ η₆

/-- Definitional expansion of `flCase3Entry`. -/
theorem flCase3Entry_def (s : ℝ) (a x : ℂ)
    (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ η₁ η₂ η₃ η₄ η₅ η₆ : ℝ) :
    flCase3Entry s a x δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ η₁ η₂ η₃ η₄ η₅ η₆ =
      flComplexMul (flCase3Recip s a.re a.im δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈) (((s⁻¹ : ℝ) : ℂ) * x)
        η₁ η₂ η₃ η₄ η₅ η₆ := by rfl

/-- Real part of `flCase3Entry`. -/
@[simp, grind =] theorem flCase3Entry_re (s : ℝ) (a x : ℂ)
    (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ η₁ η₂ η₃ η₄ η₅ η₆ : ℝ) :
    (flCase3Entry s a x δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ η₁ η₂ η₃ η₄ η₅ η₆).re =
      flSub
        (flMul (flRealDiv s (flRecipUr a.re a.im δ₁ δ₂ δ₃) δ₇) (s⁻¹ * x.re) η₁)
        (flMul (-(flRealDiv s (flRecipUi a.re a.im δ₄ δ₅ δ₆) δ₈)) (s⁻¹ * x.im) η₂) η₅ := by
  simp [flCase3Entry_def]

/-- Imaginary part of `flCase3Entry`. -/
@[simp, grind =] theorem flCase3Entry_im (s : ℝ) (a x : ℂ)
    (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ η₁ η₂ η₃ η₄ η₅ η₆ : ℝ) :
    (flCase3Entry s a x δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ η₁ η₂ η₃ η₄ η₅ η₆).im =
      flAdd
        (flMul (flRealDiv s (flRecipUr a.re a.im δ₁ δ₂ δ₃) δ₇) (s⁻¹ * x.im) η₃)
        (flMul (-(flRealDiv s (flRecipUi a.re a.im δ₄ δ₅ δ₆) δ₈)) (s⁻¹ * x.re) η₄) η₆ := by
  simp [flCase3Entry_def]

/-- Zero-perturbation evaluation of `flCase3Entry`. -/
@[simp, grind =] theorem flCase3Entry_zero_pert (s : ℝ) (a x : ℂ) :
    flCase3Entry s a x 0 0 0 0 0 0 0 0 0 0 0 0 0 0 =
      (⟨s / recipUr a.re a.im, -(s / recipUi a.re a.im)⟩ : ℂ) * (((s⁻¹ : ℝ) : ℂ) * x) := by
  simp [flCase3Entry_def]

/-- Under `a.re ≠ 0`, `a.im ≠ 0`, and `s ≠ 0`, zero-perturbation `flCase3Entry` equals `a⁻¹ * x`. -/
theorem flCase3Entry_zero_pert_eq_inv_mul {s : ℝ} {a : ℂ} (hre : a.re ≠ 0) (him : a.im ≠ 0)
    (hs : s ≠ 0) (x : ℂ) :
    flCase3Entry s a x 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = a⁻¹ * x := by
  rw [flCase3Entry_zero_pert, scaled_recip_case3_eq_inv_mul hre him hs x]

/-- Multiplicative enclosure for `flRecipUr`: whenever `ar ≠ 0`, `0 ≤ u`, `2 * u < 1`, and
`|δ₁|, |δ₂|, |δ₃| ≤ u`, there exists `α ∈ Set.Icc ((1 - u)^3) ((1 + u)^3)` such that
`flRecipUr ar ai δ₁ δ₂ δ₃ = recipUr ar ai * α`. -/
theorem flRecipUr_mul_enclosure {ar ai u δ₁ δ₂ δ₃ : ℝ} (har : ar ≠ 0) (hu : 0 ≤ u)
    (h2u : 2 * u < 1) (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) (hδ₃ : |δ₃| ≤ u) :
    ∃ α ∈ Set.Icc ((1 - u) ^ 3) ((1 + u) ^ 3), flRecipUr ar ai δ₁ δ₂ δ₃ = recipUr ar ai * α := by
  have hden_pos : 0 < ar ^ 2 + ai ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero har) (sq_nonneg ai)
  set w : ℝ := ar ^ 2 / (ar ^ 2 + ai ^ 2)
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := (div_le_one hden_pos).mpr (by linarith [sq_nonneg ai])
  have h1w : 1 - w = ai ^ 2 / (ar ^ 2 + ai ^ 2) := by
    dsimp [w]; field_simp [hden_pos.ne']; ring
  have h1mu_nn : 0 ≤ 1 - u := by linarith
  have hb₁ := abs_le.mp hδ₁
  have hb₂ := abs_le.mp hδ₂
  have hb₃ := abs_le.mp hδ₃
  set x₁ : ℝ := 1 + δ₃
  set x₂ : ℝ := (1 + δ₁) * (1 + δ₂) * (1 + δ₃)
  have hx₁ : x₁ ∈ Set.Icc ((1 - u) ^ 3) ((1 + u) ^ 3) := by
    have hpow_lo : (1 - u) ^ 3 ≤ 1 - u := by
      have hsq : (1 - u) ^ 2 ≤ 1 := pow_le_one₀ h1mu_nn (by linarith)
      nlinarith
    have hpow_hi : 1 + u ≤ (1 + u) ^ 3 := by
      have hsq : 1 ≤ (1 + u) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    exact ⟨le_trans hpow_lo (by linarith [hb₃.1]), le_trans (by linarith [hb₃.2]) hpow_hi⟩
  have hx₂ : x₂ ∈ Set.Icc ((1 - u) ^ 3) ((1 + u) ^ 3) := by
    have h12_lo : (1 - u) ^ 2 ≤ (1 + δ₁) * (1 + δ₂) := by
      rw [sq]; exact mul_le_mul (by linarith [hb₁.1]) (by linarith [hb₂.1]) h1mu_nn (by linarith)
    have h12_hi : (1 + δ₁) * (1 + δ₂) ≤ (1 + u) ^ 2 := by
      rw [sq]; exact mul_le_mul (by linarith [hb₁.2]) (by linarith [hb₂.2]) (by linarith)
        (by linarith)
    refine ⟨?_, ?_⟩
    · calc (1 - u) ^ 3 = (1 - u) ^ 2 * (1 - u) := by ring
        _ ≤ (1 + δ₁) * (1 + δ₂) * (1 + δ₃) := mul_le_mul h12_lo (by linarith [hb₃.1])
            h1mu_nn (le_trans (pow_nonneg h1mu_nn 2) h12_lo)
    · calc (1 + δ₁) * (1 + δ₂) * (1 + δ₃) ≤ (1 + u) ^ 2 * (1 + u) :=
            mul_le_mul h12_hi (by linarith [hb₃.2]) (by linarith) (by positivity)
        _ = (1 + u) ^ 3 := by ring
  refine ⟨w * x₁ + (1 - w) * x₂, convex_comb_mem_Icc_pow hw0 hw1 hx₁ hx₂, ?_⟩
  rw [flRecipUr_def, flAdd_def, flMul_def, flRealDiv_def, recipUr_eq_div har]
  dsimp [w, x₁, x₂]; rw [h1w]; field_simp [har, hden_pos.ne']

/-- Relative error perturbation bound for `flRealDiv s (flRecipUr ar ai δ₁ δ₂ δ₃) δ₇`: when
`ar ≠ 0`, `0 ≤ u`, `4 * u < 1`, and `|δ₁|, |δ₂|, |δ₃|, |δ₇| ≤ u`, there exists `θ_r` with
`|θ_r| ≤ gammaConst 4 u` such that
`flRealDiv s (flRecipUr ar ai δ₁ δ₂ δ₃) δ₇ = (s / recipUr ar ai) * (1 + θ_r)`. -/
theorem flRealDiv_flRecipUr_pert {s ar ai u δ₁ δ₂ δ₃ δ₇ : ℝ} (har : ar ≠ 0) (hu : 0 ≤ u)
    (h4u : 4 * u < 1) (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) (hδ₃ : |δ₃| ≤ u) (hδ₇ : |δ₇| ≤ u) :
    ∃ θ_r : ℝ, |θ_r| ≤ gammaConst 4 u ∧
      flRealDiv s (flRecipUr ar ai δ₁ δ₂ δ₃) δ₇ = (s / recipUr ar ai) * (1 + θ_r) := by
  obtain ⟨α, hα_mem, hα_eq⟩ := flRecipUr_mul_enclosure har hu (by linarith) hδ₁ hδ₂ hδ₃
  have hb₇ := abs_le.mp hδ₇
  have hdiv := abs_div_prod_bounds_sub_one_le_gammaConst (a := 1) (b := 3) (P := 1 + δ₇) hu
    (by norm_num; exact h4u) (by rw [pow_one]; linarith [hb₇.1])
    (by rw [pow_one]; linarith [hb₇.2]) hα_mem.1 hα_mem.2
  refine ⟨(1 + δ₇) / α - 1, by simpa using hdiv.2, ?_⟩
  rw [flRealDiv_def, hα_eq]; field_simp [hdiv.1.ne']; ring

/-- Symmetric relative error perturbation bound for
`flRealDiv s (flRecipUi ar ai δ₄ δ₅ δ₆) δ₈`. -/
theorem flRealDiv_flRecipUi_pert {s ar ai u δ₄ δ₅ δ₆ δ₈ : ℝ} (hai : ai ≠ 0) (hu : 0 ≤ u)
    (h4u : 4 * u < 1) (hδ₄ : |δ₄| ≤ u) (hδ₅ : |δ₅| ≤ u) (hδ₆ : |δ₆| ≤ u) (hδ₈ : |δ₈| ≤ u) :
    ∃ θ_i : ℝ, |θ_i| ≤ gammaConst 4 u ∧
      flRealDiv s (flRecipUi ar ai δ₄ δ₅ δ₆) δ₈ = (s / recipUi ar ai) * (1 + θ_i) := by
  rw [flRecipUi_eq_flRecipUr_swap, recipUi_eq_recipUr_swap]
  exact flRealDiv_flRecipUr_pert hai hu h4u hδ₄ hδ₅ hδ₆ hδ₈

/-- General Case 3 normwise forward error bound: for `a.re ≠ 0`, `a.im ≠ 0`, `s ≠ 0`, `0 ≤ u`, and
`6 * u < 1`, if all 14 scalar perturbations are bounded in magnitude by `u`, then
`‖a⁻¹ * x - flCase3Entry s a x δ₁..δ₈ η₁..η₆‖ ≤ Real.sqrt 2 * gammaConst 6 u * ‖a⁻¹ * x‖`. -/
theorem case3_normwise_error_le {s : ℝ} {a x : ℂ} {u : ℝ}
    {δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ η₁ η₂ η₃ η₄ η₅ η₆ : ℝ}
    (hre : a.re ≠ 0) (him : a.im ≠ 0) (hs : s ≠ 0) (hu : 0 ≤ u) (h6u : 6 * u < 1)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) (hδ₃ : |δ₃| ≤ u) (hδ₄ : |δ₄| ≤ u)
    (hδ₅ : |δ₅| ≤ u) (hδ₆ : |δ₆| ≤ u) (hδ₇ : |δ₇| ≤ u) (hδ₈ : |δ₈| ≤ u)
    (hη₁ : |η₁| ≤ u) (hη₂ : |η₂| ≤ u) (hη₃ : |η₃| ≤ u) (hη₄ : |η₄| ≤ u)
    (hη₅ : |η₅| ≤ u) (hη₆ : |η₆| ≤ u) :
    ‖a⁻¹ * x - flCase3Entry s a x δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ η₁ η₂ η₃ η₄ η₅ η₆‖ ≤
      Real.sqrt 2 * gammaConst 6 u * ‖a⁻¹ * x‖ := by
  have h4u : 4 * u < 1 := by linarith
  obtain ⟨θ_r, hθr, hr_eq⟩ := flRealDiv_flRecipUr_pert (s := s) hre hu h4u hδ₁ hδ₂ hδ₃ hδ₇
  obtain ⟨θ_i, hθi, hi_eq⟩ := flRealDiv_flRecipUi_pert (s := s) him hu h4u hδ₄ hδ₅ hδ₆ hδ₈
  set w : ℂ := ⟨s / recipUr a.re a.im, -(s / recipUi a.re a.im)⟩
  set w_hat : ℂ := flCase3Recip s a.re a.im δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈
  set z : ℂ := ((s⁻¹ : ℝ) : ℂ) * x
  have hw_re : w_hat.re = w.re * (1 + θ_r) := by simpa [w_hat, w] using hr_eq
  have hw_im : w_hat.im = w.im * (1 + θ_i) := by
    simp only [w_hat, w, flCase3Recip_im]; rw [hi_eq]; ring
  have hwz : w * z = a⁻¹ * x := scaled_recip_case3_eq_inv_mul hre him hs x
  have hbnd := norm_complexMul_sub_flComplexMul_perturbed_le (k := 4) w w_hat z
    η₁ η₂ η₃ η₄ η₅ η₆ hu (by norm_num; exact h6u) hw_re hw_im hθr hθi
    hη₁ hη₂ hη₃ hη₄ hη₅ hη₆
  rw [hwz] at hbnd; exact hbnd

/-- Vector Case 3 normwise forward error bound for `x : Fin n → ℂ`: both entrywise for every
coordinate `i : Fin n` and in the Euclidean `ℓ²` vector norm on `EuclideanSpace ℂ (Fin n)`. -/
theorem case3_vec_normwise_error_le {n : ℕ} {s : ℝ} {a : ℂ} (x : Fin n → ℂ) {u : ℝ}
    {δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ : ℝ} (η₁ η₂ η₃ η₄ η₅ η₆ : Fin n → ℝ)
    (hre : a.re ≠ 0) (him : a.im ≠ 0) (hs : s ≠ 0) (hu : 0 ≤ u) (h6u : 6 * u < 1)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) (hδ₃ : |δ₃| ≤ u) (hδ₄ : |δ₄| ≤ u)
    (hδ₅ : |δ₅| ≤ u) (hδ₆ : |δ₆| ≤ u) (hδ₇ : |δ₇| ≤ u) (hδ₈ : |δ₈| ≤ u)
    (hη₁ : ∀ i, |η₁ i| ≤ u) (hη₂ : ∀ i, |η₂ i| ≤ u) (hη₃ : ∀ i, |η₃ i| ≤ u)
    (hη₄ : ∀ i, |η₄ i| ≤ u) (hη₅ : ∀ i, |η₅ i| ≤ u) (hη₆ : ∀ i, |η₆ i| ≤ u) :
    (∀ i : Fin n,
      ‖a⁻¹ * x i -
          flCase3Entry s a (x i) δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈
            (η₁ i) (η₂ i) (η₃ i) (η₄ i) (η₅ i) (η₆ i)‖ ≤
        Real.sqrt 2 * gammaConst 6 u * ‖a⁻¹ * x i‖) ∧
      ‖WithLp.toLp 2 (fun i : Fin n ↦ a⁻¹ * x i) -
          WithLp.toLp 2 (fun i : Fin n ↦
            flCase3Entry s a (x i) δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈
              (η₁ i) (η₂ i) (η₃ i) (η₄ i) (η₅ i) (η₆ i))‖ ≤
        Real.sqrt 2 * gammaConst 6 u * ‖WithLp.toLp 2 (fun i : Fin n ↦ a⁻¹ * x i)‖ := by
  have hentry : ∀ i : Fin n,
      ‖a⁻¹ * x i -
          flCase3Entry s a (x i) δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈
            (η₁ i) (η₂ i) (η₃ i) (η₄ i) (η₅ i) (η₆ i)‖ ≤
        Real.sqrt 2 * gammaConst 6 u * ‖a⁻¹ * x i‖ := fun i ↦
    case3_normwise_error_le hre him hs hu h6u hδ₁ hδ₂ hδ₃ hδ₄ hδ₅ hδ₆ hδ₇ hδ₈
      (hη₁ i) (hη₂ i) (hη₃ i) (hη₄ i) (hη₅ i) (hη₆ i)
  refine ⟨hentry, ?_⟩
  set y : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ a⁻¹ * x i)
  set y_hat : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦
    flCase3Entry s a (x i) δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈
      (η₁ i) (η₂ i) (η₃ i) (η₄ i) (η₅ i) (η₆ i))
  have hg6_nn : 0 ≤ gammaConst 6 u := gammaConst_nonneg 6 hu h6u
  have hc_nn : 0 ≤ Real.sqrt 2 * gammaConst 6 u := mul_nonneg (Real.sqrt_nonneg _) hg6_nn
  have hsq : ‖y - y_hat‖ ^ 2 ≤ (Real.sqrt 2 * gammaConst 6 u * ‖y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin n, ‖(y - y_hat).ofLp i‖ ^ 2 ≤
        ∑ i : Fin n, (Real.sqrt 2 * gammaConst 6 u) ^ 2 * ‖y.ofLp i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_sq : ‖(y - y_hat).ofLp i‖ ^ 2 ≤
          (Real.sqrt 2 * gammaConst 6 u * ‖y.ofLp i‖) ^ 2 := by
        simpa [y, y_hat] using pow_le_pow_left₀ (norm_nonneg _) (hentry i) 2
      simpa [mul_pow] using hi_sq
    simpa [Finset.mul_sum] using hsum
  exact le_of_sq_le_sq hsq (mul_nonneg hc_nn (norm_nonneg _))

private lemma extUr_isFloatRound (fmt : BinaryFormat) {ar ai : ℝ} (har : ar ≠ 0)
    (hq : smallestNormal fmt ≤ |ai / ar| ∧ |ai / ar| < overflowThreshold fmt)
    (hr : smallestNormal fmt ≤ |ai * (extDiv fmt (.finite ai) (.finite ar)).toReal| ∧
      |ai * (extDiv fmt (.finite ai) (.finite ar)).toReal| < overflowThreshold fmt)
    (hs : smallestNormal fmt ≤
        |ar + (extMul fmt (.finite ai) (extDiv fmt (.finite ai) (.finite ar))).toReal| ∧
      |ar + (extMul fmt (.finite ai) (extDiv fmt (.finite ai) (.finite ar))).toReal| <
        overflowThreshold fmt) :
    ∃ (ur δ₁ δ₂ δ₃ : ℝ),
      |δ₁| ≤ unitRoundoff fmt.precision ∧ |δ₂| ≤ unitRoundoff fmt.precision ∧
      |δ₃| ≤ unitRoundoff fmt.precision ∧ extUr fmt (.finite ar) (.finite ai) = .finite ur ∧
      ur = flRecipUr ar ai δ₁ δ₂ δ₃ := by
  obtain ⟨q, hq_rn, hq_round⟩ := isFloatRound_rnFormat_normal fmt hq.1 hq.2
  have hq_eq : extDiv fmt (.finite ai) (.finite ar) = .finite q := by
    rw [extDiv_finite_finite_of_ne_zero fmt ai har, hq_rn]
  rw [hq_eq, ExtFloat.toReal_finite] at hr
  obtain ⟨r, hr_rn, hr_round⟩ := isFloatRound_rnFormat_normal fmt hr.1 hr.2
  have hr_eq : extMul fmt (.finite ai) (extDiv fmt (.finite ai) (.finite ar)) = .finite r := by
    rw [hq_eq, extMul_finite_finite, hr_rn]
  rw [hr_eq, ExtFloat.toReal_finite] at hs
  obtain ⟨ur, hur_rn, hur_round⟩ := isFloatRound_rnFormat_normal fmt hs.1 hs.2
  obtain ⟨δ₁, hδ₁, hq_val⟩ := (isFloatRound_iff _ _ _).mp hq_round
  obtain ⟨δ₂, hδ₂, hr_val⟩ := (isFloatRound_iff _ _ _).mp hr_round
  obtain ⟨δ₃, hδ₃, hur_val⟩ := (isFloatRound_iff _ _ _).mp hur_round
  refine ⟨ur, δ₁, δ₂, δ₃, hδ₁, hδ₂, hδ₃, ?_, ?_⟩
  · rw [extUr_def, hq_eq, extMul_finite_finite, hr_rn, extAdd_finite_finite, hur_rn]
  · rw [hur_val, hr_val, hq_val, flRecipUr_def, flAdd_def, flMul_def, flRealDiv_def]

private lemma extComplexMul_finite_isFloatRound (fmt : BinaryFormat) {wr wi : ℝ} (x : ℂ)
    (hm₁ : wr * x.re = 0 ∨
      (smallestNormal fmt ≤ |wr * x.re| ∧ |wr * x.re| < overflowThreshold fmt))
    (hm₂ : wi * x.im = 0 ∨
      (smallestNormal fmt ≤ |wi * x.im| ∧ |wi * x.im| < overflowThreshold fmt))
    (hm₃ : wr * x.im = 0 ∨
      (smallestNormal fmt ≤ |wr * x.im| ∧ |wr * x.im| < overflowThreshold fmt))
    (hm₄ : wi * x.re = 0 ∨
      (smallestNormal fmt ≤ |wi * x.re| ∧ |wi * x.re| < overflowThreshold fmt))
    (hsub : (extMul fmt (.finite wr) (.finite x.re)).toReal -
        (extMul fmt (.finite wi) (.finite x.im)).toReal = 0 ∨
      (smallestNormal fmt ≤ |(extMul fmt (.finite wr) (.finite x.re)).toReal -
          (extMul fmt (.finite wi) (.finite x.im)).toReal| ∧
        |(extMul fmt (.finite wr) (.finite x.re)).toReal -
          (extMul fmt (.finite wi) (.finite x.im)).toReal| < overflowThreshold fmt))
    (hadd : (extMul fmt (.finite wr) (.finite x.im)).toReal +
        (extMul fmt (.finite wi) (.finite x.re)).toReal = 0 ∨
      (smallestNormal fmt ≤ |(extMul fmt (.finite wr) (.finite x.im)).toReal +
          (extMul fmt (.finite wi) (.finite x.re)).toReal| ∧
        |(extMul fmt (.finite wr) (.finite x.im)).toReal +
          (extMul fmt (.finite wi) (.finite x.re)).toReal| < overflowThreshold fmt)) :
    ∃ η₁ η₂ η₃ η₄ η₅ η₆ : ℝ,
      |η₁| ≤ unitRoundoff fmt.precision ∧ |η₂| ≤ unitRoundoff fmt.precision ∧
      |η₃| ≤ unitRoundoff fmt.precision ∧ |η₄| ≤ unitRoundoff fmt.precision ∧
      |η₅| ≤ unitRoundoff fmt.precision ∧ |η₆| ≤ unitRoundoff fmt.precision ∧
      (extComplexMul fmt ⟨.finite wr, .finite wi⟩ (ExtComplex.ofComplex x)).toComplex =
        flComplexMul ⟨wr, wi⟩ x η₁ η₂ η₃ η₄ η₅ η₆ := by
  obtain ⟨m₁, hm₁_rn, hm₁_round⟩ := isFloatRound_rnFormat_zero_or_normal fmt hm₁
  obtain ⟨m₂, hm₂_rn, hm₂_round⟩ := isFloatRound_rnFormat_zero_or_normal fmt hm₂
  obtain ⟨m₃, hm₃_rn, hm₃_round⟩ := isFloatRound_rnFormat_zero_or_normal fmt hm₃
  obtain ⟨m₄, hm₄_rn, hm₄_round⟩ := isFloatRound_rnFormat_zero_or_normal fmt hm₄
  have heq₁ : extMul fmt (.finite wr) (.finite x.re) = .finite m₁ := by
    rw [extMul_finite_finite, hm₁_rn]
  have heq₂ : extMul fmt (.finite wi) (.finite x.im) = .finite m₂ := by
    rw [extMul_finite_finite, hm₂_rn]
  have heq₃ : extMul fmt (.finite wr) (.finite x.im) = .finite m₃ := by
    rw [extMul_finite_finite, hm₃_rn]
  have heq₄ : extMul fmt (.finite wi) (.finite x.re) = .finite m₄ := by
    rw [extMul_finite_finite, hm₄_rn]
  rw [heq₁, heq₂, ExtFloat.toReal_finite, ExtFloat.toReal_finite] at hsub
  rw [heq₃, heq₄, ExtFloat.toReal_finite, ExtFloat.toReal_finite] at hadd
  obtain ⟨y_re, hy_re_rn, hy_re_round⟩ := isFloatRound_rnFormat_zero_or_normal fmt hsub
  obtain ⟨y_im, hy_im_rn, hy_im_round⟩ := isFloatRound_rnFormat_zero_or_normal fmt hadd
  obtain ⟨η₁, hη₁, hm₁_val⟩ := (isFloatRound_iff _ _ _).mp hm₁_round
  obtain ⟨η₂, hη₂, hm₂_val⟩ := (isFloatRound_iff _ _ _).mp hm₂_round
  obtain ⟨η₃, hη₃, hm₃_val⟩ := (isFloatRound_iff _ _ _).mp hm₃_round
  obtain ⟨η₄, hη₄, hm₄_val⟩ := (isFloatRound_iff _ _ _).mp hm₄_round
  obtain ⟨η₅, hη₅, hy_re_val⟩ := (isFloatRound_iff _ _ _).mp hy_re_round
  obtain ⟨η₆, hη₆, hy_im_val⟩ := (isFloatRound_iff _ _ _).mp hy_im_round
  refine ⟨η₁, η₂, η₃, η₄, η₅, η₆, hη₁, hη₂, hη₃, hη₄, hη₅, hη₆, ?_⟩
  rw [extComplexMul_def]; simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]
  rw [heq₁, heq₂, heq₃, heq₄, extSub_finite_finite, extAdd_finite_finite, hy_re_rn, hy_im_rn]
  apply Complex.ext
  · simp only [ExtComplex.toComplex_re, ExtFloat.toReal_finite, flComplexMul_re,
      flSub_def, flMul_def]
    rw [hy_re_val, hm₁_val, hm₂_val]
  · simp only [ExtComplex.toComplex_im, ExtFloat.toReal_finite, flComplexMul_im,
      flAdd_def, flMul_def]
    rw [hy_im_val, hm₃_val, hm₄_val]

/-- IEEE-754 Case 3(a) bridge theorem: when `3 ≤ fmt.precision`, `classifyBranch` selects
`.case3a`, and the intermediate operations of `extUr`, `extUi`, and `extComplexMul` avoid underflow
and overflow, `(extRecipApply fmt (.ofComplex a) (.ofComplex x)).toComplex` satisfies the
`Real.sqrt 2 * gammaConst 6 (unitRoundoff fmt.precision) * ‖a⁻¹ * x‖` error bound and
`extRecipScaleOpCount fmt (.ofComplex a) n = 6 * n`. -/
theorem case3a_ieee_normwise_error_le (fmt : BinaryFormat) (hp3 : 3 ≤ fmt.precision) (a x : ℂ)
    (n : ℕ) (h3a : classifyBranch fmt (ExtComplex.ofComplex a) = .case3a)
    (hq₁ : smallestNormal fmt ≤ |a.im / a.re| ∧ |a.im / a.re| < overflowThreshold fmt)
    (hr₁ : smallestNormal fmt ≤ |a.im * (extDiv fmt (.finite a.im) (.finite a.re)).toReal| ∧
      |a.im * (extDiv fmt (.finite a.im) (.finite a.re)).toReal| < overflowThreshold fmt)
    (hs₁ : smallestNormal fmt ≤
        |a.re + (extMul fmt (.finite a.im) (extDiv fmt (.finite a.im) (.finite a.re))).toReal| ∧
      |a.re + (extMul fmt (.finite a.im) (extDiv fmt (.finite a.im) (.finite a.re))).toReal| <
        overflowThreshold fmt)
    (hq₂ : smallestNormal fmt ≤ |a.re / a.im| ∧ |a.re / a.im| < overflowThreshold fmt)
    (hr₂ : smallestNormal fmt ≤ |a.re * (extDiv fmt (.finite a.re) (.finite a.im)).toReal| ∧
      |a.re * (extDiv fmt (.finite a.re) (.finite a.im)).toReal| < overflowThreshold fmt)
    (hs₂ : smallestNormal fmt ≤
        |a.im + (extMul fmt (.finite a.re) (extDiv fmt (.finite a.re) (.finite a.im))).toReal| ∧
      |a.im + (extMul fmt (.finite a.re) (extDiv fmt (.finite a.re) (.finite a.im))).toReal| <
        overflowThreshold fmt)
    (hm₁ : (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im))).toReal * x.re = 0 ∨
      (smallestNormal fmt ≤
          |(extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im))).toReal * x.re| ∧
        |(extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im))).toReal * x.re| <
          overflowThreshold fmt))
    (hm₂ : (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg.toReal *
        x.im = 0 ∨
      (smallestNormal fmt ≤
          |(extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg.toReal *
            x.im| ∧
        |(extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg.toReal *
          x.im| < overflowThreshold fmt))
    (hm₃ : (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im))).toReal * x.im = 0 ∨
      (smallestNormal fmt ≤
          |(extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im))).toReal * x.im| ∧
        |(extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im))).toReal * x.im| <
          overflowThreshold fmt))
    (hm₄ : (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg.toReal *
        x.re = 0 ∨
      (smallestNormal fmt ≤
          |(extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg.toReal *
            x.re| ∧
        |(extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg.toReal *
          x.re| < overflowThreshold fmt))
    (hsub_re :
      (extMul fmt (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im)))
          (.finite x.re)).toReal -
        (extMul fmt (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg
          (.finite x.im)).toReal = 0 ∨
      (smallestNormal fmt ≤
          |(extMul fmt (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im)))
              (.finite x.re)).toReal -
            (extMul fmt (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg
              (.finite x.im)).toReal| ∧
        |(extMul fmt (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im)))
            (.finite x.re)).toReal -
          (extMul fmt (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg
            (.finite x.im)).toReal| < overflowThreshold fmt))
    (hadd_im :
      (extMul fmt (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im)))
          (.finite x.im)).toReal +
        (extMul fmt (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg
          (.finite x.re)).toReal = 0 ∨
      (smallestNormal fmt ≤
          |(extMul fmt (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im)))
              (.finite x.im)).toReal +
            (extMul fmt (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg
              (.finite x.re)).toReal| ∧
        |(extMul fmt (extDiv fmt (.finite 1) (extUr fmt (.finite a.re) (.finite a.im)))
            (.finite x.im)).toReal +
          (extMul fmt (extDiv fmt (.finite 1) (extUi fmt (.finite a.re) (.finite a.im))).extNeg
            (.finite x.re)).toReal| < overflowThreshold fmt)) :
    extRecipScaleOpCount fmt (ExtComplex.ofComplex a) n = 6 * n ∧
      ‖a⁻¹ * x -
          (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex‖ ≤
        Real.sqrt 2 * gammaConst 6 (unitRoundoff fmt.precision) * ‖a⁻¹ * x‖ := by
  have hre : a.re ≠ 0 := re_ne_zero_of_classifyBranch_case3a h3a
  have him : a.im ≠ 0 := im_ne_zero_of_classifyBranch_case3a h3a
  obtain ⟨hur_safe, hui_safe⟩ := extInSafeRange_of_classifyBranch_case3a h3a
  simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im] at hur_safe hui_safe
  obtain ⟨ur, δ₁, δ₂, δ₃, hδ₁, hδ₂, hδ₃, hur_eq, hur_fl⟩ :=
    extUr_isFloatRound fmt hre hq₁ hr₁ hs₁
  obtain ⟨ui, δ₄, δ₅, δ₆, hδ₄, hδ₅, hδ₆, hui_eq', hui_fl'⟩ :=
    extUr_isFloatRound fmt him hq₂ hr₂ hs₂
  have hui_eq : extUi fmt (.finite a.re) (.finite a.im) = .finite ui := by
    rw [extUi_eq_extUr_swap]; exact hui_eq'
  have hui_fl : ui = flRecipUi a.re a.im δ₄ δ₅ δ₆ := by
    rw [flRecipUi_eq_flRecipUr_swap]; exact hui_fl'
  obtain ⟨wr, hwr_eq, hwr_round, _, _⟩ := extDiv_one_safe_isFloatRound fmt hur_safe
  obtain ⟨wi_pos, hwi_eq, hwi_round, _, _⟩ := extDiv_one_safe_isFloatRound fmt hui_safe
  rw [hur_eq] at hwr_eq hwr_round hm₁ hm₃ hsub_re hadd_im
  rw [hui_eq] at hwi_eq hwi_round hm₂ hm₄ hsub_re hadd_im
  rw [hwr_eq, ExtFloat.toReal_finite] at hm₁ hm₃
  rw [hwi_eq, ExtFloat.extNeg_finite, ExtFloat.toReal_finite] at hm₂ hm₄
  rw [hwr_eq, hwi_eq, ExtFloat.extNeg_finite] at hsub_re hadd_im
  obtain ⟨η₁, η₂, η₃, η₄, η₅, η₆, hη₁, hη₂, hη₃, hη₄, hη₅, hη₆, hmul_eq⟩ :=
    extComplexMul_finite_isFloatRound fmt x hm₁ hm₂ hm₃ hm₄ hsub_re hadd_im
  obtain ⟨δ₇, hδ₇, hwr_val⟩ := (isFloatRound_iff _ _ _).mp hwr_round
  obtain ⟨δ₈, hδ₈, hwi_val⟩ := (isFloatRound_iff _ _ _).mp hwi_round
  have hwr_fl : wr = flRealDiv 1 (flRecipUr a.re a.im δ₁ δ₂ δ₃) δ₇ := by
    rw [hwr_val, hur_fl, flRealDiv_def, ExtFloat.toReal_finite]
  have hwi_fl : wi_pos = flRealDiv 1 (flRecipUi a.re a.im δ₄ δ₅ δ₆) δ₈ := by
    rw [hwi_val, hui_fl, flRealDiv_def, ExtFloat.toReal_finite]
  have happly :
      (extRecipApply fmt (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex =
        flCase3Entry 1 a x δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ δ₈ η₁ η₂ η₃ η₄ η₅ η₆ := by
    rw [extRecipApply_of_case3a h3a]; simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]
    rw [hur_eq, hui_eq, hwr_eq, hwi_eq, ExtFloat.extNeg_finite, hmul_eq]
    simp [flCase3Entry_def, flCase3Recip_def, hwr_fl, hwi_fl]
  refine ⟨extRecipScaleOpCount_case3a h3a n, ?_⟩
  rw [happly]
  exact case3_normwise_error_le hre him one_ne_zero (unitRoundoff_pos fmt.precision).le
    (six_mul_unitRoundoff_lt_one hp3) hδ₁ hδ₂ hδ₃ hδ₄ hδ₅ hδ₆ hδ₇ hδ₈ hη₁ hη₂ hη₃ hη₄ hη₅ hη₆

/-- Non-vacuity witness for `case3a_ieee_normwise_error_le` on `binary32Format` at
`a = ⟨1, 1⟩`, `x = ⟨1, 1⟩`. -/
theorem case3a_ieee_witness_one_add_I (n : ℕ) :
    let a : ℂ := ⟨1, 1⟩; let x : ℂ := ⟨1, 1⟩
    extRecipScaleOpCount binary32Format (ExtComplex.ofComplex a) n = 6 * n ∧
      ‖a⁻¹ * x -
          (extRecipApply binary32Format
            (ExtComplex.ofComplex a) (ExtComplex.ofComplex x)).toComplex‖ ≤
        Real.sqrt 2 * gammaConst 6 (unitRoundoff binary32Format.precision) * ‖a⁻¹ * x‖ := by
  intro a x
  have h1_fp : IsFiniteBinaryFloat binary32Format 1 :=
    isFiniteBinaryFloat_one (by simp [binary32Format_def])
  have hrn1 : rnFormat binary32Format 1 = .finite 1 :=
    (rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def]) 1).mpr h1_fp
  have hur : extUr binary32Format (.finite 1) (.finite 1) = .finite 2 := by
    rw [extUr_def, extDiv_finite_finite_of_ne_zero binary32Format 1 one_ne_zero, div_one, hrn1,
      extMul_finite_finite, mul_one, hrn1, extAdd_finite_finite,
      show (1 : ℝ) + 1 = (2 : ℝ) ^ (1 : ℤ) by norm_num,
      rnFormat_binary32_zpow 1 (by omega) (by omega)]
    simp
  have hui : extUi binary32Format (.finite 1) (.finite 1) = .finite 2 := by
    rw [extUi_eq_extUr_swap]; exact hur
  have hsafe2 : extInSafeRange binary32Format (.finite 2) := by
    rw [extInSafeRange_finite, inSafeRange_iff,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), smallestNormal_binary32, invSmallestNormal_binary32]
    exact ⟨by simpa using two_zpow_le (-126) 1 (by omega),
      by simpa using two_zpow_le 1 126 (by omega)⟩
  have hbr : classifyBranch binary32Format (ExtComplex.ofComplex a) = .case3a :=
    classifyBranch_eq_case3a binary32Format (a := ExtComplex.ofComplex a)
      (by simp [a]) (by simp [a]) (by simpa [a, hur] using hsafe2)
      (by simpa [a, hui] using hsafe2)
  have hdiv2 : extDiv binary32Format (.finite 1) (.finite 2) = .finite (1 / 2) := by
    rw [extDiv_finite_finite_of_ne_zero binary32Format 1 (by norm_num),
      show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
      rnFormat_binary32_zpow (-1) (by omega) (by omega)]
  have hm1 : extMul binary32Format (.finite (1 / 2)) (.finite 1) = .finite (1 / 2) := by
    rw [extMul_finite_finite, mul_one, show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
      rnFormat_binary32_zpow (-1) (by omega) (by omega)]
  have hm2 : extMul binary32Format (.finite (-(1 / 2))) (.finite 1) = .finite (-(1 / 2)) := by
    rw [extMul_finite_finite, mul_one, rnFormat_neg,
      show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
      rnFormat_binary32_zpow (-1) (by omega) (by omega), ExtFloat.extNeg_finite]
  have hdiv1 : extDiv binary32Format (.finite 1) (.finite 1) = .finite 1 := by
    rw [extDiv_finite_finite_of_ne_zero binary32Format 1 one_ne_zero, div_one, hrn1]
  have hmul1 : extMul binary32Format (.finite 1) (.finite 1) = .finite 1 := by
    rw [extMul_finite_finite, mul_one, hrn1]
  have hb1 : smallestNormal binary32Format ≤ (1 : ℝ) ∧
      (1 : ℝ) < overflowThreshold binary32Format := by
    rw [smallestNormal_binary32, overflowThreshold_binary32]; norm_num
  have hb2 : smallestNormal binary32Format ≤ (2 : ℝ) ∧
      (2 : ℝ) < overflowThreshold binary32Format := by
    rw [smallestNormal_binary32, overflowThreshold_binary32]; norm_num
  have hbh : smallestNormal binary32Format ≤ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) < overflowThreshold binary32Format := by
    rw [smallestNormal_binary32, overflowThreshold_binary32]; norm_num
  refine case3a_ieee_normwise_error_le binary32Format (by rw [binary32Format_precision]; norm_num)
    a x n hbr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [a]; norm_num; exact hb1
  · simp only [a, hdiv1]; norm_num; exact hb1
  · simp only [a, hdiv1, hmul1, ExtFloat.toReal_finite]; norm_num; exact hb2
  · simp only [a]; norm_num; exact hb1
  · simp only [a, hdiv1]; norm_num; exact hb1
  · simp only [a, hdiv1, hmul1, ExtFloat.toReal_finite]; norm_num; exact hb2
  · right; simp only [a, x, hur, hdiv2]; norm_num; exact hbh
  · right; simp only [a, x, hui, hdiv2]; norm_num; exact hbh
  · right; simp only [a, x, hur, hdiv2]; norm_num; exact hbh
  · right; simp only [a, x, hui, hdiv2]; norm_num; exact hbh
  · right
    simp only [a, x, hur, hui, hdiv2, ExtFloat.extNeg_finite, hm1, hm2, ExtFloat.toReal_finite]
    norm_num; exact hb1
  · left
    simp only [a, x, hur, hui, hdiv2, ExtFloat.extNeg_finite, hm1, hm2, ExtFloat.toReal_finite]
    ring

/-- Elementary Higham-constant comparison `(3 / 2) * gammaConst 4 u ≤ gammaConst 6 u` when
`0 ≤ u` and `6 * u < 1`. -/
theorem three_halves_mul_gammaConst_four_le_gammaConst_six {u : ℝ} (hu : 0 ≤ u)
    (h6u : 6 * u < 1) : (3 / 2 : ℝ) * gammaConst 4 u ≤ gammaConst 6 u := by
  rw [gammaConst_def, gammaConst_def]; push_cast
  have h1 : 0 < 1 - 4 * u := by linarith
  have h2 : 0 < 1 - 6 * u := by linarith
  have hu2 : 0 ≤ u * u := mul_nonneg hu hu
  rw [mul_div_assoc', div_le_div_iff₀ h1 h2]; nlinarith

/-- Asymptotic ratio `gammaConst 6 u / gammaConst 4 u → 3 / 2` as `u → 0⁺`. -/
theorem gammaConst_six_div_gammaConst_four_tendsto :
    Tendsto (fun u : ℝ ↦ gammaConst 6 u / gammaConst 4 u) (𝓝[>] (0 : ℝ)) (𝓝 (3 / 2 : ℝ)) := by
  have hlim : Tendsto (fun u : ℝ ↦ (3 / 2 : ℝ) * ((1 - 4 * u) / (1 - 6 * u)))
      (𝓝[>] (0 : ℝ)) (𝓝 (3 / 2 : ℝ)) := by
    have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun u : ℝ ↦ 1 - 4 * u) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (4 : ℝ))).mul hid)
    have hden : Tendsto (fun u : ℝ ↦ 1 - 6 * u) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (6 : ℝ))).mul hid)
    simpa using (tendsto_const_nhds (x := (3 / 2 : ℝ))).mul (hnum.div hden one_ne_zero)
  refine hlim.congr' ?_
  have hIoo : Set.Ioo (0 : ℝ) (1 / 6 : ℝ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hIoo] with u ⟨hu_pos, hu_lt⟩
  have h1 : (1 - 4 * u) ≠ 0 := by linarith
  have h2 : (1 - 6 * u) ≠ 0 := by linarith
  rw [gammaConst_def, gammaConst_def]; push_cast; field_simp [hu_pos.ne', h1, h2]; ring

/-- Comparison against straightforward complex division bound
`Real.sqrt 2 * gammaConst 4 u * ‖a⁻¹ * x‖`:
`(3 / 2 : ℝ) * (Real.sqrt 2 * gammaConst 4 u * ‖a⁻¹ * x‖) ≤
  Real.sqrt 2 * gammaConst 6 u * ‖a⁻¹ * x‖` for `0 ≤ u` and `6 * u < 1`. -/
theorem case3_bound_vs_complexDiv_le (a x : ℂ) {u : ℝ} (hu : 0 ≤ u) (h6u : 6 * u < 1) :
    (3 / 2 : ℝ) * (Real.sqrt 2 * gammaConst 4 u * ‖a⁻¹ * x‖) ≤
      Real.sqrt 2 * gammaConst 6 u * ‖a⁻¹ * x‖ := by
  have hgam := three_halves_mul_gammaConst_four_le_gammaConst_six hu h6u
  have hnn : 0 ≤ Real.sqrt 2 * ‖a⁻¹ * x‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  calc (3 / 2 : ℝ) * (Real.sqrt 2 * gammaConst 4 u * ‖a⁻¹ * x‖)
      = ((3 / 2 : ℝ) * gammaConst 4 u) * (Real.sqrt 2 * ‖a⁻¹ * x‖) := by ring
    _ ≤ gammaConst 6 u * (Real.sqrt 2 * ‖a⁻¹ * x‖) := mul_le_mul_of_nonneg_right hgam hnn
    _ = Real.sqrt 2 * gammaConst 6 u * ‖a⁻¹ * x‖ := by ring

/-- Small-roundoff asymptotic ratio
`(Real.sqrt 2 * gammaConst 6 u) / (Real.sqrt 2 * gammaConst 4 u) → 3 / 2` as `u → 0⁺`
(capturing the `~50%` error-bound overhead over direct complex division). -/
theorem case3_bound_ratio_tendsto :
    Tendsto (fun u : ℝ ↦ (Real.sqrt 2 * gammaConst 6 u) / (Real.sqrt 2 * gammaConst 4 u))
      (𝓝[>] (0 : ℝ)) (𝓝 (3 / 2 : ℝ)) := by
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq : (fun u : ℝ ↦ (Real.sqrt 2 * gammaConst 6 u) / (Real.sqrt 2 * gammaConst 4 u)) =
      fun u : ℝ ↦ gammaConst 6 u / gammaConst 4 u := funext fun u ↦ mul_div_mul_left _ _ hsqrt
  rw [heq]; exact gammaConst_six_div_gammaConst_four_tendsto

/-- Operation-count summary for Case 3 and comparison with naive elementwise complex
division (`13 * n` operations via `complexDivOpCount n`). -/
theorem case3_opCounts_and_vs_complexDiv (fmt : BinaryFormat) (a : ExtComplex) (n : ℕ) :
    (classifyBranch fmt a = .case3a → extRecipScaleOpCount fmt a n = 6 * n) ∧
      ((classifyBranch fmt a = .case3b ∨ classifyBranch fmt a = .case3cii ∨
          classifyBranch fmt a = .case3ciii) → extRecipScaleOpCount fmt a n = 8 * n) ∧
      6 * n ≤ 8 * n ∧
      extRecipScaleOpCount fmt a n ≤ complexDivOpCount n := by
  refine ⟨fun h ↦ extRecipScaleOpCount_case3a h n, fun h ↦ ?_,
    Nat.mul_le_mul_right n (by decide), extRecipScaleOpCount_le_complexDivOpCount fmt a n⟩
  rcases h with h | h | h
  · exact extRecipScaleOpCount_case3b h n
  · exact extRecipScaleOpCount_case3cii h n
  · exact extRecipScaleOpCount_case3ciii h n

/-- General `BinaryFormat` structural lemma: whenever `2 ≤ fmt.expBits`, `1` lies in
`inSafeRange fmt`, yet `invSmallestNormal fmt < |recipUi 1 (smallestNormal fmt / 2)|`. -/
theorem inSafeRange_one_and_invSmallestNormal_lt_recipUi_half_smallestNormal {fmt : BinaryFormat}
    (hExp : 2 ≤ fmt.expBits) :
    inSafeRange fmt 1 ∧ invSmallestNormal fmt < |recipUi 1 (smallestNormal fmt / 2)| := by
  refine ⟨inSafeRange_one hExp, ?_⟩
  have hsf_pos := smallestNormal_pos fmt
  have hinv_pos := invSmallestNormal_pos fmt
  have hdiv_half : 1 / (smallestNormal fmt / 2) = 2 * invSmallestNormal fmt := by
    calc 1 / (smallestNormal fmt / 2) = 2 / smallestNormal fmt := one_div_div _ 2
      _ = (2 * (smallestNormal fmt * invSmallestNormal fmt)) / smallestNormal fmt := by
          rw [smallestNormal_mul_invSmallestNormal, mul_one]
      _ = 2 * invSmallestNormal fmt := by field_simp [hsf_pos.ne']
  have hval : recipUi 1 (smallestNormal fmt / 2) =
      smallestNormal fmt / 2 + 2 * invSmallestNormal fmt := by
    rw [recipUi_def, one_mul, hdiv_half]
  rw [hval, abs_of_pos (by positivity)]; linarith

/-- Case 3 safe-range sufficiency counterexample (`a.re` in safe range is insufficient for `6 * n`
ops): for `a₁ = ⟨1, smallestNormal binary32Format / 2⟩`, `a₁.re ≠ 0`, `a₁.im ≠ 0`, and
`inSafeRange binary32Format a₁.re`, yet `invSmallestNormal binary32Format < |recipUi a₁.re a₁.im|`,
`classifyBranch binary32Format (ExtComplex.ofComplex a₁) = .case3ciii`, and for `0 < n`,
`extRecipScaleOpCount binary32Format (ExtComplex.ofComplex a₁) n = 8 * n ≠ 6 * n`. -/
theorem erratum_sec3_3_ar_safe_insufficient :
    let a₁ : ℂ := ⟨1, smallestNormal binary32Format / 2⟩
    a₁.re ≠ 0 ∧ a₁.im ≠ 0 ∧ inSafeRange binary32Format a₁.re ∧
      invSmallestNormal binary32Format < |recipUi a₁.re a₁.im| ∧
      classifyBranch binary32Format (ExtComplex.ofComplex a₁) = .case3ciii ∧
      (∀ n : ℕ, 0 < n →
        extRecipScaleOpCount binary32Format (ExtComplex.ofComplex a₁) n = 8 * n ∧
          extRecipScaleOpCount binary32Format (ExtComplex.ofComplex a₁) n ≠ 6 * n) := by
  intro a₁
  have him_val : a₁.im = (2 : ℝ) ^ (-127 : ℤ) := by
    change smallestNormal binary32Format / 2 = (2 : ℝ) ^ (-127 : ℤ)
    rw [smallestNormal_binary32, div_eq_mul_inv, ← zpow_neg_one,
      two_zpow_mul_eq (-126) (-1) (-127) (by omega)]
  have hre_ne : a₁.re ≠ 0 := by simp [a₁]
  have him_ne : a₁.im ≠ 0 := by rw [him_val]; positivity
  obtain ⟨hsafe_one, hbig_ui⟩ :=
    inSafeRange_one_and_invSmallestNormal_lt_recipUi_half_smallestNormal
      (fmt := binary32Format) (by simp [binary32Format_def])
  have hrn1 : rnFormat binary32Format 1 = .finite 1 :=
    (rnFormat_eq_finite_self_iff binary32Format (by simp [binary32Format_def]) 1).mpr
      (isFiniteBinaryFloat_one (by simp [binary32Format_def]))
  have hur_fp : extUr binary32Format (ExtComplex.ofComplex a₁).re
      (ExtComplex.ofComplex a₁).im = .finite 1 := by
    simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]
    change extUr binary32Format (.finite 1) (.finite a₁.im) = .finite 1
    rw [extUr_def, extDiv_finite_finite_of_ne_zero binary32Format a₁.im one_ne_zero, div_one,
      him_val, rnFormat_binary32_zpow (-127) (by omega) (by omega), extMul_finite_finite,
      two_zpow_mul_eq (-127) (-127) (-254) (by omega),
      rnFormat_binary32_flush_zpow (-254) (by omega), extAdd_finite_finite, add_zero, hrn1]
  have hdiv_ui : extDiv binary32Format (.finite 1) (.finite ((2 : ℝ) ^ (-127 : ℤ))) =
      .finite ((2 : ℝ) ^ (127 : ℤ)) := by
    rw [extDiv_finite_finite_of_ne_zero binary32Format 1 (by positivity),
      show (1 : ℝ) / (2 : ℝ) ^ (-127 : ℤ) = (2 : ℝ) ^ (127 : ℤ) by
        rw [one_div, ← zpow_neg]; norm_num]
    exact rnFormat_binary32_zpow 127 (by omega) (by omega)
  have hmul_ui : extMul binary32Format (.finite 1) (.finite ((2 : ℝ) ^ (127 : ℤ))) =
      .finite ((2 : ℝ) ^ (127 : ℤ)) := by
    rw [extMul_finite_finite, one_mul]; exact rnFormat_binary32_zpow 127 (by omega) (by omega)
  have hadd_lo : smallestNormal binary32Format ≤ |(2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (127 : ℤ)| := by
    rw [abs_of_pos (by positivity), smallestNormal_binary32]
    calc (2 : ℝ) ^ (-126 : ℤ) ≤ (2 : ℝ) ^ (127 : ℤ) := two_zpow_le (-126) 127 (by omega)
      _ ≤ (2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (127 : ℤ) := le_add_of_nonneg_left (by positivity)
  have hadd_hi :
      |(2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (127 : ℤ)| < overflowThreshold binary32Format := by
    rw [abs_of_pos (by positivity), overflowThreshold_binary32]; norm_num
  have hui_fp : extUi binary32Format (ExtComplex.ofComplex a₁).re (ExtComplex.ofComplex a₁).im =
      .finite (rnBinade 24 ((2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (127 : ℤ))) := by
    simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im]
    change extUi binary32Format (.finite 1) (.finite a₁.im) = _
    rw [extUi_def, him_val, hdiv_ui, hmul_ui, extAdd_finite_finite,
      rnFormat_eq_finite_rnBinade binary32Format hadd_lo hadd_hi, binary32Format_precision]
  have hui_ge : (2 : ℝ) ^ (127 : ℤ) ≤
      rnBinade 24 ((2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (127 : ℤ)) := by
    calc (2 : ℝ) ^ (127 : ℤ) = rnBinade 24 ((2 : ℝ) ^ (127 : ℤ)) :=
          (rnBinade_zpow_two (by norm_num) 127).symm
      _ ≤ rnBinade 24 ((2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (127 : ℤ)) :=
          rnBinade_mono (by norm_num) (le_add_of_nonneg_left (by positivity))
  have hui_nsafe :
      ¬ extInSafeRange binary32Format
          (extUi binary32Format (ExtComplex.ofComplex a₁).re (ExtComplex.ofComplex a₁).im) := by
    rw [hui_fp, extInSafeRange_finite, inSafeRange_iff,
      abs_of_pos (lt_of_lt_of_le (by positivity) hui_ge), invSmallestNormal_binary32]
    rintro ⟨_, hle⟩; linarith [two_zpow_lt 126 127 (by omega)]
  have hnsmall : ¬ ((extUr binary32Format (ExtComplex.ofComplex a₁).re
        (ExtComplex.ofComplex a₁).im).isFinite = true ∧
      |(extUr binary32Format (ExtComplex.ofComplex a₁).re
        (ExtComplex.ofComplex a₁).im).toReal| < smallestNormal binary32Format ∨
      (extUi binary32Format (ExtComplex.ofComplex a₁).re
        (ExtComplex.ofComplex a₁).im).isFinite = true ∧
      |(extUi binary32Format (ExtComplex.ofComplex a₁).re
        (ExtComplex.ofComplex a₁).im).toReal| < smallestNormal binary32Format) := by
    rw [hur_fp, hui_fp]
    simp only [ExtFloat.isFinite_finite, ExtFloat.toReal_finite, smallestNormal_binary32]
    rintro (⟨_, hlt⟩ | ⟨_, hlt⟩)
    · rw [abs_one] at hlt
      linarith [two_zpow_le (-126) 0 (by omega), show (2 : ℝ) ^ (0 : ℤ) = 1 by norm_num]
    · rw [abs_of_pos (lt_of_lt_of_le (by positivity) hui_ge)] at hlt
      linarith [two_zpow_lt (-126) 127 (by omega)]
  have hbr : classifyBranch binary32Format (ExtComplex.ofComplex a₁) = .case3ciii := by
    refine classifyBranch_eq_case3ciii binary32Format (by simp [him_ne]) (by simp [hre_ne])
      (fun ⟨_, h⟩ ↦ hui_nsafe h) hnsmall (by simp [a₁]) ?_
    rw [hur_fp, hui_fp]; simp
  refine ⟨hre_ne, him_ne, by simp [a₁, hsafe_one], by simpa [a₁] using hbig_ui, hbr, ?_⟩
  intro n hn; have hop := extRecipScaleOpCount_case3ciii hbr n; exact ⟨hop, by rw [hop]; omega⟩

private lemma extUr_binary32_zpow_safe (e₁ e₂ e : ℤ)
    (he_div : e₂ - e₁ = e) (he : -149 ≤ e) (he' : e ≤ 127)
    (he_mul : -149 ≤ e₂ + e) (he_mul' : e₂ + e ≤ 127)
    (hlo : smallestNormal binary32Format ≤ (2 : ℝ) ^ e₁ + (2 : ℝ) ^ (e₂ + e))
    (hhi : (2 : ℝ) ^ e₁ + (2 : ℝ) ^ (e₂ + e) ≤ invSmallestNormal binary32Format) :
    extInSafeRange binary32Format
      (extUr binary32Format (.finite ((2 : ℝ) ^ e₁)) (.finite ((2 : ℝ) ^ e₂))) := by
  have hdiv : extDiv binary32Format (.finite ((2 : ℝ) ^ e₂)) (.finite ((2 : ℝ) ^ e₁)) =
      .finite ((2 : ℝ) ^ e) := by
    rw [extDiv_finite_finite_of_ne_zero binary32Format _ (by positivity),
      two_zpow_div_eq e₂ e₁ e he_div]
    exact rnFormat_binary32_zpow e he he'
  have hmul : extMul binary32Format (.finite ((2 : ℝ) ^ e₂)) (.finite ((2 : ℝ) ^ e)) =
      .finite ((2 : ℝ) ^ (e₂ + e)) := by
    rw [extMul_finite_finite, two_zpow_mul_eq e₂ e (e₂ + e) rfl]
    exact rnFormat_binary32_zpow (e₂ + e) he_mul he_mul'
  have hpos : 0 < (2 : ℝ) ^ e₁ + (2 : ℝ) ^ (e₂ + e) := by positivity
  have hlo_abs : smallestNormal binary32Format ≤ |(2 : ℝ) ^ e₁ + (2 : ℝ) ^ (e₂ + e)| := by
    rwa [abs_of_pos hpos]
  have hhi_abs : |(2 : ℝ) ^ e₁ + (2 : ℝ) ^ (e₂ + e)| < overflowThreshold binary32Format := by
    rw [abs_of_pos hpos]
    exact lt_of_le_of_lt hhi (invSmallestNormal_lt_overflowThreshold binary32Format)
  have hur_fp : extUr binary32Format (.finite ((2 : ℝ) ^ e₁)) (.finite ((2 : ℝ) ^ e₂)) =
      .finite (rnBinade 24 ((2 : ℝ) ^ e₁ + (2 : ℝ) ^ (e₂ + e))) := by
    rw [extUr_def, hdiv, hmul, extAdd_finite_finite,
      rnFormat_eq_finite_rnBinade binary32Format hlo_abs hhi_abs, binary32Format_precision]
  have hrn_lo : (2 : ℝ) ^ (-126 : ℤ) ≤ rnBinade 24 ((2 : ℝ) ^ e₁ + (2 : ℝ) ^ (e₂ + e)) := by
    rw [← rnBinade_zpow_two (by norm_num : 1 ≤ 24) (-126)]
    exact rnBinade_mono (by norm_num) (smallestNormal_binary32 ▸ hlo)
  have hrn_hi : rnBinade 24 ((2 : ℝ) ^ e₁ + (2 : ℝ) ^ (e₂ + e)) ≤ (2 : ℝ) ^ (126 : ℤ) := by
    rw [← rnBinade_zpow_two (by norm_num : 1 ≤ 24) 126]
    exact rnBinade_mono (by norm_num) (invSmallestNormal_binary32 ▸ hhi)
  rw [hur_fp, extInSafeRange_finite, inSafeRange_iff,
    abs_of_pos (lt_of_lt_of_le (by positivity) hrn_lo), smallestNormal_binary32,
    invSmallestNormal_binary32]
  exact ⟨hrn_lo, hrn_hi⟩

/-- Case 3 safe-range necessity counterexample (`a.re` in safe range is not necessary for `6 * n`
ops): for `a₂ = ⟨smallestNormal binary32Format / 2, smallestNormal binary32Format⟩`, `a₂.re ≠ 0`,
`a₂.im ≠ 0`, and `¬ inSafeRange binary32Format a₂.re`, yet
`classifyBranch binary32Format (ExtComplex.ofComplex a₂) = .case3a` and
`extRecipScaleOpCount binary32Format (ExtComplex.ofComplex a₂) n = 6 * n`. -/
theorem erratum_sec3_3_ar_safe_not_necessary :
    let a₂ : ℂ := ⟨smallestNormal binary32Format / 2, smallestNormal binary32Format⟩
    a₂.re ≠ 0 ∧ a₂.im ≠ 0 ∧ ¬ inSafeRange binary32Format a₂.re ∧
      classifyBranch binary32Format (ExtComplex.ofComplex a₂) = .case3a ∧
      (∀ n : ℕ, extRecipScaleOpCount binary32Format (ExtComplex.ofComplex a₂) n = 6 * n) := by
  intro a₂
  have hre_val : a₂.re = (2 : ℝ) ^ (-127 : ℤ) := by
    change smallestNormal binary32Format / 2 = (2 : ℝ) ^ (-127 : ℤ)
    rw [smallestNormal_binary32, div_eq_mul_inv, ← zpow_neg_one,
      two_zpow_mul_eq (-126) (-1) (-127) (by omega)]
  have him_val : a₂.im = (2 : ℝ) ^ (-126 : ℤ) := smallestNormal_binary32
  have hre_ne : a₂.re ≠ 0 := by rw [hre_val]; positivity
  have him_ne : a₂.im ≠ 0 := by rw [him_val]; positivity
  have hnsafe_re : ¬ inSafeRange binary32Format a₂.re := by
    rw [inSafeRange_iff, hre_val, abs_of_pos (by positivity), smallestNormal_binary32]
    rintro ⟨hle, _⟩; linarith [two_zpow_lt (-127) (-126) (by omega)]
  have hur_safe : extInSafeRange binary32Format
      (extUr binary32Format (ExtComplex.ofComplex a₂).re (ExtComplex.ofComplex a₂).im) := by
    simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, hre_val, him_val]
    refine extUr_binary32_zpow_safe (-127) (-126) 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) ?_ ?_
    · rw [smallestNormal_binary32]
      calc (2 : ℝ) ^ (-126 : ℤ) ≤ (2 : ℝ) ^ (-125 : ℤ) := two_zpow_le (-126) (-125) (by omega)
        _ ≤ (2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-126 + 1 : ℤ) := le_add_of_nonneg_left (by positivity)
    · rw [invSmallestNormal_binary32]; norm_num
  have hui_safe : extInSafeRange binary32Format
      (extUi binary32Format (ExtComplex.ofComplex a₂).re (ExtComplex.ofComplex a₂).im) := by
    simp only [ExtComplex.ofComplex_re, ExtComplex.ofComplex_im, hre_val, him_val,
      extUi_eq_extUr_swap]
    refine extUr_binary32_zpow_safe (-126) (-127) (-1) (by omega) (by omega) (by omega)
      (by omega) (by omega) ?_ ?_
    · rw [smallestNormal_binary32]; exact le_add_of_nonneg_right (by positivity)
    · rw [invSmallestNormal_binary32]; norm_num
  have hbr : classifyBranch binary32Format (ExtComplex.ofComplex a₂) = .case3a :=
    classifyBranch_eq_case3a binary32Format (by simp [him_ne]) (by simp [hre_ne])
      hur_safe hui_safe
  exact ⟨hre_ne, him_ne, hnsafe_re, hbr, fun n ↦ extRecipScaleOpCount_case3a hbr n⟩

end Case3

end Papers.arxiv_2311_05736
