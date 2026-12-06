/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the distribution function of a strictly stable law at large X", arXiv:2303.12488,
   https://arxiv.org/abs/2303.12488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12488.CauchyExpansion
public import Papers.arxiv_2303_12488.ZolotarevKernel

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import TauCeti.MeasureTheory.Integral.Scheffe

/-!
# Integral Representation of Strictly Stable Laws in Form ``C''

This module formalizes Appendix A of `arXiv:2303.12488v1`, proving the
Fourier-inversion formulas for the probability density and Zolotarev's definite-integral
representation for the cumulative
distribution function (Appendix A, Corollary 2 Items 1 and 3, and the evaluation at `x = 0`),
complementing the `\alpha = 1` generalized
Cauchy closed form (`Papers.arxiv_2303_12488.stableFormCCDF_one_eq_arctan` in `CauchyExpansion`).

## Main declarations

* `Papers.arxiv_2303_12488.integrable_stableFormCCharFun`: integrability of the Form ``C''
  characteristic function away from the deterministic boundary `(\alpha, \theta) = (1, \pm 1)`.
* `Papers.arxiv_2303_12488.stableFormCPDF_eq_re_integral`,
  `Papers.arxiv_2303_12488.stableFormCPDF_eq_halfLine_re_integral`,
  `Papers.arxiv_2303_12488.stableFormCPDF_eq_halfLine_re_integral_neg_theta`: full-line and
  half-line Fourier-inversion formulas for `stableFormCPDF`.
* `Papers.arxiv_2303_12488.not_integrable_stableFormCCharFun_one_one`,
  `Papers.arxiv_2303_12488.not_integrable_stableFormCCharFun_one_neg_one`: non-integrability
  witnesses at `(\alpha, \theta) = (1, \pm 1)`.
* `Papers.arxiv_2303_12488.stableFormCCDF_one_one_zero`,
  `Papers.arxiv_2303_12488.stableFormCCDF_one_neg_one_zero`: Dirac boundary witnesses at
  `x = 0` for `(\alpha, \theta) = (1, \pm 1)`.
* `Papers.arxiv_2303_12488.stableFormCCDF_eq_zolotarevCDFPos`,
  `Papers.arxiv_2303_12488.stableFormCCDF_eq_zolotarevCDF`: Zolotarev's integral representation
  for `\alpha \ne 1` and `x > 0` / `x \ne 0` (Appendix A, Corollary 2 Item 1).
* `Papers.arxiv_2303_12488.stableFormCCDF_zero`: value `G(0, \alpha, \theta) = (1 - \theta) / 2`
  across the full admissible parameter region (Appendix A, Corollary 2 Item 3).

## Source correspondence

* `cdf_x2inf_eng.tex` (`arXiv:2303.12488v1`):
  * Appendix A, Lemma 1:
    `Papers.arxiv_2303_12488.integrable_stableFormCCharFun`,
    `Papers.arxiv_2303_12488.stableFormCPDF_eq_re_integral`,
    `Papers.arxiv_2303_12488.stableFormCPDF_eq_halfLine_re_integral`,
    `Papers.arxiv_2303_12488.stableFormCPDF_eq_halfLine_re_integral_neg_theta`.
  * Appendix A, Corollary 2 Item 1:
    `Papers.arxiv_2303_12488.stableFormCCDF_eq_zolotarevCDFPos`,
    `Papers.arxiv_2303_12488.stableFormCCDF_eq_zolotarevCDF`.
  * Appendix A, Corollary 2 Item 3:
    `Papers.arxiv_2303_12488.stableFormCCDF_zero`.

## Formalization Notes

* In Appendix A, Lemma 1 (`cdf_x2inf_eng.tex`, lines 493–502), the inversion lemma is stated for
  all admissible `(\alpha, \theta)`, whereas at the deterministic boundary
  `(\alpha, \theta) = (1, \pm 1)` the characteristic function has unit modulus everywhere and is not
  Lebesgue integrable (`not_integrable_stableFormCCharFun_one_one`,
  `not_integrable_stableFormCCharFun_one_neg_one`); the full-line and half-line inversion
  formulas therefore require `\alpha \ne 1 \lor |\theta| < 1`.
* In Appendix A, Corollary 2 Item 2 (`cdf_x2inf_eng.tex`, lines 521–524), the formula divides by
  `\cos(\pi\theta/2)`, which vanishes at the deterministic endpoints `\theta = \pm 1`; the law
  there is a Dirac point mass at `\pm 1` (`stableFormCCDF_one_one_zero`,
  `stableFormCCDF_one_neg_one_zero`), so the arctangent formula requires `|\theta| < 1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal Interval NNReal Topology

namespace Papers.arxiv_2303_12488

/-! ### Appendix Lemma 1: Fourier inversion for the Form ``C'' density -/

/-- The Form ``C'' characteristic function `stableFormCCharFun α θ lam` is integrable on `ℝ`
throughout the admissible domain except at the deterministic boundary `(α, θ) = (1, ±1)`. -/
theorem integrable_stableFormCCharFun {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (hreg : α ≠ 1 ∨ |θ| < 1) :
    Integrable (stableFormCCharFun α θ lam) := by
  have hcf : stableFormCCharFun α θ lam = charFun (stableFormCMeasure α θ lam) :=
    funext fun t ↦ (charFun_stableFormCMeasure hα hθ hlam t).symm
  rw [hcf, stableFormCMeasure_def hα hθ hlam]
  exact integrable_charFun_stableMeasure α (formCBeta α θ)
    ((formCScale_pos_iff hα hθ hlam).mpr hreg) (formCLocation α θ lam)

private lemma integrable_cexp_mul_stableFormCCharFun {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (hreg : α ≠ 1 ∨ |θ| < 1) (x : ℝ) :
    Integrable fun t : ℝ ↦
      Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) * stableFormCCharFun α θ lam t := by
  have _ := isProbabilityMeasure_stableFormCMeasure hα hθ hlam
  have hint : Integrable (charFun (stableFormCMeasure α θ lam)) := by
    rw [stableFormCMeasure_def hα hθ hlam]
    exact integrable_charFun_stableMeasure α (formCBeta α θ)
      ((formCScale_pos_iff hα hθ hlam).mpr hreg) (formCLocation α θ lam)
  have hint' := (Measure.integrable_cexp_mul_charFun_iff (μ := stableFormCMeasure α θ lam) x).mpr
    hint
  refine hint'.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [charFun_stableFormCMeasure hα hθ hlam]

/-- Full-line Fourier inversion formula for `stableFormCPDF` away from `(α, θ) = (1, ±1)`. -/
theorem stableFormCPDF_eq_re_integral {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (hreg : α ≠ 1 ∨ |θ| < 1) (x : ℝ) :
    stableFormCPDF α θ lam x = (2 * Real.pi)⁻¹ * (∫ t : ℝ,
      Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) * stableFormCCharFun α θ lam t).re := by
  have _ := (formCScale_pos_iff hα hθ hlam).mpr hreg
  rw [stableFormCPDF_def, Measure.charFunDensity_def]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [charFun_stableFormCMeasure hα hθ hlam]

/-- Half-line Fourier inversion formula (Appendix A, Lemma 1, second branch) for
`stableFormCPDF`. -/
theorem stableFormCPDF_eq_halfLine_re_integral {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (hreg : α ≠ 1 ∨ |θ| < 1) (x : ℝ) :
    stableFormCPDF α θ lam x = Real.pi⁻¹ * (∫ t in Ioi (0 : ℝ),
      Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) * stableFormCCharFun α θ lam t).re := by
  let f : ℝ → ℂ := fun t ↦
    Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) * stableFormCCharFun α θ lam t
  have hint : Integrable f := integrable_cexp_mul_stableFormCCharFun hα hθ hlam hreg x
  have hsplit : (∫ t : ℝ, f t) = (∫ t in Iic (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t :=
    (intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn).symm
  have hconj : ∀ t : ℝ, f (-t) = starRingEnd ℂ (f t) := by
    intro t
    dsimp only [f]
    rw [map_mul, ← Complex.exp_conj, stableFormCCharFun_neg_eq_conj]
    congr 2
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hleft : (∫ t in Iic (0 : ℝ), f t) = starRingEnd ℂ (∫ t in Ioi (0 : ℝ), f t) := by
    rw [integral_Iic_eq_integral_Iio]
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext t; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      measurableEmbedding_neg (fun t ↦ f (-t)) (Ioi (0 : ℝ))
    rw [hpre] at hmp
    have hneg_neg : (∫ t in Iio (0 : ℝ), f (-(-t))) = ∫ t in Iio (0 : ℝ), f t := by simp
    rw [hneg_neg] at hmp
    rw [hmp, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hconj t
  have hsum : (∫ t : ℝ, f t).re = 2 * (∫ t in Ioi (0 : ℝ), f t).re := by
    rw [hsplit, hleft, Complex.add_re, Complex.conj_re]; ring
  rw [stableFormCPDF_eq_re_integral hα hθ hlam hreg x]
  change (2 * Real.pi)⁻¹ * (∫ t : ℝ, f t).re = Real.pi⁻¹ * (∫ t in Ioi (0 : ℝ), f t).re
  rw [hsum]
  field_simp

/-- Conjugate half-line Fourier inversion formula (Appendix A, Lemma 1, first branch) for
`stableFormCPDF`. -/
theorem stableFormCPDF_eq_halfLine_re_integral_neg_theta {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (hreg : α ≠ 1 ∨ |θ| < 1) (x : ℝ) :
    stableFormCPDF α θ lam x = Real.pi⁻¹ * (∫ t in Ioi (0 : ℝ),
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) * stableFormCCharFun α (-θ) lam t).re := by
  have hθ_neg : |-θ| ≤ min 1 (2 / α - 1) := by simpa [abs_neg] using hθ
  have hreg_neg : α ≠ 1 ∨ |-θ| < 1 := by simpa [abs_neg] using hreg
  have hneg := stableFormCPDF_eq_halfLine_re_integral hα hθ_neg hlam hreg_neg (-x)
  rw [← stableFormCPDF_neg, neg_neg] at hneg
  rw [hneg]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  congr 2; push_cast; ring

/-- Boundary non-integrability witness for Appendix A, Lemma 1: at `(\alpha, \theta) = (1, 1)`,
`stableFormCCharFun` has unit modulus everywhere and is not integrable on `ℝ`. -/
theorem not_integrable_stableFormCCharFun_one_one (lam : ℝ) :
    ¬ Integrable (stableFormCCharFun 1 1 lam) := by
  intro hint
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) := hint.norm.congr (ae_of_all _ fun t ↦ by
    simp [norm_stableFormCCharFun one_ne_zero])
  rw [integrable_const_iff] at h1
  rcases h1 with hzero | _
  · exact one_ne_zero hzero
  · exact absurd (measure_lt_top (volume : Measure ℝ) univ) (by simp)

/-- Boundary non-integrability witness for Appendix A, Lemma 1: at `(\alpha, \theta) = (1, -1)`,
`stableFormCCharFun` has unit modulus everywhere and is not integrable on `ℝ`. -/
theorem not_integrable_stableFormCCharFun_one_neg_one (lam : ℝ) :
    ¬ Integrable (stableFormCCharFun 1 (-1) lam) := by
  intro hint
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) := hint.norm.congr (ae_of_all _ fun t ↦ by
    simp [norm_stableFormCCharFun one_ne_zero, neg_div, Real.cos_pi_div_two])
  rw [integrable_const_iff] at h1
  rcases h1 with hzero | _
  · exact one_ne_zero hzero
  · exact absurd (measure_lt_top (volume : Measure ℝ) univ) (by simp)

/-- Boundary witness for Appendix A, Corollary 2 Item 2 at `(\alpha, \theta) = (1, 1)`. -/
theorem stableFormCCDF_one_one_zero : stableFormCCDF 1 1 1 0 = 0 := by
  rw [stableFormCCDF_def, stableFormCMeasure_one_one one_pos, cdf_dirac]
  norm_num

/-- Boundary witness for Appendix A, Corollary 2 Item 2 at `(\alpha, \theta) = (1, -1)`. -/
theorem stableFormCCDF_one_neg_one_zero : stableFormCCDF 1 (-1) 1 0 = 1 := by
  rw [stableFormCCDF_def, stableFormCMeasure_one_neg_one one_pos, cdf_dirac]
  norm_num

/-! ### Interior Zolotarev contour proof (`0 < α < 2`, `α ≠ 1`, `|θ| < min 1 (2/α - 1)`) -/

private lemma cos_phi_pos {θ φ : ℝ} (hθ1 : |θ| ≤ 1)
    (hφ : φ ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2)) : 0 < Real.cos φ := by
  have hθ_le : θ ≤ 1 := (abs_le.mp hθ1).2
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hφ.1], hφ.2⟩

private lemma sin_alpha_pos {α θ φ : ℝ} (hα : 0 < α) (hθ2 : θ ≤ 2 / α - 1)
    (hφ : φ ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2)) :
    0 < Real.sin (α * (φ + Real.pi / 2 * θ)) := by
  have h1 : 0 < φ + Real.pi / 2 * θ := by linarith [hφ.1]
  have h2 : φ + Real.pi / 2 * θ < Real.pi / 2 * (1 + θ) := by linarith [hφ.2]
  have hαθ : α * (1 + θ) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + θ ≤ 2 / α) hα.le
    rwa [mul_div_cancel₀ _ hα.ne'] at this
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hα h1) ?_
  calc α * (φ + Real.pi / 2 * θ) < α * (Real.pi / 2 * (1 + θ)) := mul_lt_mul_of_pos_left h2 hα
    _ = Real.pi / 2 * (α * (1 + θ)) := by ring
    _ ≤ Real.pi / 2 * 2 := by nlinarith [Real.pi_pos]
    _ = Real.pi := by ring

private lemma continuousOn_zolotarevCurve_deriv {x α θ : ℝ} (hα : 0 < α)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) :
    ContinuousOn
      (fun φ ↦ cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ)
      (Ioo (-Real.pi * θ / 2) (Real.pi / 2)) := by
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  have hθ2 : θ ≤ 2 / α - 1 := (abs_le.mp (hθ.trans (min_le_right _ _))).2
  have hlog : ContinuousOn (fun φ ↦ zolotarevLogR x α θ φ)
      (Ioo (-Real.pi * θ / 2) (Real.pi / 2)) := by
    simp_rw [funext (zolotarevLogR_def x α θ)]
    refine continuousOn_const.mul ((ContinuousOn.sub ?_ ?_).sub continuousOn_const)
    · refine Real.continuousOn_log.comp (Real.continuous_sin.continuousOn.comp
        (ContinuousOn.mul continuousOn_const (continuousOn_id.add continuousOn_const))
        (mapsTo_univ _ _)) fun φ hφ ↦ (sin_alpha_pos hα hθ2 hφ).ne'
    · exact Real.continuousOn_log.comp Real.continuous_cos.continuousOn
        fun φ hφ ↦ (cos_phi_pos hθ1 hφ).ne'
  have hcurve : ContinuousOn (fun φ ↦ zolotarevCurve x α θ φ)
      (Ioo (-Real.pi * θ / 2) (Real.pi / 2)) := by
    simp_rw [funext (zolotarevCurve_def x α θ)]
    exact (Complex.continuous_ofReal.continuousOn.comp hlog (mapsTo_univ _ _)).sub
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  have hderiv : ContinuousOn (fun φ ↦ zolotarevCurveDeriv α θ φ)
      (Ioo (-Real.pi * θ / 2) (Real.pi / 2)) := by
    simp_rw [funext (zolotarevCurveDeriv_def α θ)]
    refine (Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_const.mul (ContinuousOn.add ?_ ?_)) (mapsTo_univ _ _)).sub continuousOn_const
    · refine ContinuousOn.div (continuousOn_const.mul (Real.continuous_cos.continuousOn.comp
        (continuousOn_const.mul (continuousOn_id.add continuousOn_const)) (mapsTo_univ _ _)))
        (Real.continuous_sin.continuousOn.comp
          (continuousOn_const.mul (continuousOn_id.add continuousOn_const)) (mapsTo_univ _ _))
        fun φ hφ ↦ (sin_alpha_pos hα hθ2 hφ).ne'
    · exact ContinuousOn.div Real.continuous_sin.continuousOn Real.continuous_cos.continuousOn
        fun φ hφ ↦ (cos_phi_pos hθ1 hφ).ne'
  exact ((differentiable_cauchyIntegrandF x α θ).continuous.continuousOn.comp
    hcurve (mapsTo_univ _ _)).mul hderiv

private lemma contour_integral_eq_horiz_add_vert {x₀ α θ a b : ℝ} (hα : 0 < α)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (ha : -Real.pi * θ / 2 < a) (hab : a ≤ b)
    (hb : b < Real.pi / 2) :
    (∫ φ in a..b, cauchyIntegrandF x₀ α θ (zolotarevCurve x₀ α θ φ) * zolotarevCurveDeriv α θ φ) =
      (∫ u in (zolotarevLogR x₀ α θ a)..(zolotarevLogR x₀ α θ b),
        cauchyIntegrandF x₀ α θ (u : ℂ)) +
      (∫ s in (0 : ℝ)..b,
        cauchyIntegrandF x₀ α θ ((zolotarevLogR x₀ α θ b : ℂ) - (s : ℂ) * Complex.I) *
          (-Complex.I)) -
      (∫ s in (0 : ℝ)..a,
        cauchyIntegrandF x₀ α θ ((zolotarevLogR x₀ α θ a : ℂ) - (s : ℂ) * Complex.I) *
          (-Complex.I)) := by
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  have hθ2 : θ ≤ 2 / α - 1 := (abs_le.mp (hθ.trans (min_le_right _ _))).2
  obtain ⟨Φ, hΦ⟩ := (differentiable_cauchyIntegrandF x₀ α θ).isExactOn_univ
  have hsub : uIcc a b ⊆ Ioo (-Real.pi * θ / 2) (Real.pi / 2) := by
    rw [uIcc_of_le hab]; exact fun φ hφ ↦ ⟨lt_of_lt_of_le ha hφ.1, lt_of_le_of_lt hφ.2 hb⟩
  have hγ :
      ∫ φ in a..b, cauchyIntegrandF x₀ α θ (zolotarevCurve x₀ α θ φ) * zolotarevCurveDeriv α θ φ =
        Φ (zolotarevCurve x₀ α θ b) - Φ (zolotarevCurve x₀ α θ a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun φ ↦ Φ (zolotarevCurve x₀ α θ φ)) (fun φ hφ ↦ ?_)
      (((continuousOn_zolotarevCurve_deriv hα hθ).mono hsub).intervalIntegrable)
    have hmem := hsub hφ
    exact ((hΦ _ trivial).scomp φ (hasDerivAt_zolotarevCurve_phi
      (sin_alpha_pos hα hθ2 hmem) (cos_phi_pos hθ1 hmem))).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  have hhoriz :
      ∫ u in (zolotarevLogR x₀ α θ a)..(zolotarevLogR x₀ α θ b),
        cauchyIntegrandF x₀ α θ (u : ℂ) =
        Φ (zolotarevLogR x₀ α θ b : ℂ) - Φ (zolotarevLogR x₀ α θ a : ℂ) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ Φ (u : ℂ))
      (fun u _ ↦ ((hΦ (u : ℂ) trivial).scomp u (hasDerivAt_id' u).ofReal_comp).congr_deriv
        (by simp [smul_eq_mul]))
      (((differentiable_cauchyIntegrandF x₀ α θ).continuous.comp
        Complex.continuous_ofReal).intervalIntegrable _ _)
  have hvert : ∀ u φ : ℝ,
      ∫ s in (0 : ℝ)..φ,
        cauchyIntegrandF x₀ α θ ((u : ℂ) - (s : ℂ) * Complex.I) * (-Complex.I) =
        Φ ((u : ℂ) - (φ : ℂ) * Complex.I) - Φ (u : ℂ) := fun u φ ↦ by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) φ,
        HasDerivAt (fun t : ℝ ↦ Φ ((u : ℂ) - (t : ℂ) * Complex.I))
          (cauchyIntegrandF x₀ α θ ((u : ℂ) - (s : ℂ) * Complex.I) * (-Complex.I)) s := by
      intro s _
      have hs : HasDerivAt (fun t : ℝ ↦ (u : ℂ) - (t : ℂ) * Complex.I) (-Complex.I) s := by
        simpa using (((hasDerivAt_id' s).ofReal_comp.mul_const Complex.I).const_sub (u : ℂ))
      exact ((hΦ ((u : ℂ) - (s : ℂ) * Complex.I) trivial).scomp s hs).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ cauchyIntegrandF x₀ α θ ((u : ℂ) - (s : ℂ) * Complex.I) * (-Complex.I))
        volume 0 φ :=
      (((differentiable_cauchyIntegrandF x₀ α θ).continuous.comp
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const))).mul
        continuous_const).intervalIntegrable _ _
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hγ, hhoriz, hvert _ b, hvert _ a, zolotarevCurve_def, zolotarevCurve_def]
  ring

private lemma horiz_integral_eq_exp_subst (x₀ α θ uₐ u_b : ℝ) :
    (∫ u in uₐ..u_b, cauchyIntegrandF x₀ α θ (u : ℂ)) =
      ∫ t in (Real.exp uₐ)..(Real.exp u_b),
        Complex.exp (-((t : ℂ) * (x₀ : ℂ) * Complex.I)) * stableFormCCharFun α θ 1 t := by
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (-((t : ℂ) * (x₀ : ℂ) * Complex.I)) * stableFormCCharFun α θ 1 t
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (a := uₐ) (b := u_b)
    (f := Real.exp) (f' := Real.exp) (g := g) Real.continuous_exp.continuousOn
    (fun u _ ↦ Real.hasDerivAt_exp u) (fun u _ ↦ (Real.exp_pos u).le)
  rw [← hsub]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u _ ↦ ?_)
  dsimp only [Function.comp_apply, g]
  rw [Complex.real_smul, cauchyIntegrandF_def, cauchyIntegrandG_def, stableFormCCharFun_def]
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hpow : (|Real.exp u| ^ α : ℝ) = Real.exp (α * u) := by
    rw [abs_of_pos hexp_pos, Real.rpow_def_of_pos hexp_pos, Real.log_exp, mul_comm]
  rw [Complex.ofReal_exp u, Real.sign_of_pos hexp_pos, Complex.ofReal_one, mul_one, hpow]
  have hcexp :
      Complex.exp (-Complex.I * (x₀ : ℂ) * Complex.exp (u : ℂ) -
        Complex.exp ((α : ℂ) * (u : ℂ) - ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((Complex.exp (u : ℂ)) * (x₀ : ℂ) * Complex.I)) *
        Complex.exp (-(1 : ℂ) * (Real.exp (α * u) : ℂ) *
          Complex.exp (-((Real.pi / 2 * α * θ : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    have hpowc : -(1 : ℂ) * (Real.exp (α * u) : ℂ) *
        Complex.exp (-((Real.pi / 2 * α * θ : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((α : ℂ) * (u : ℂ) - ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I) := by
      calc -(1 : ℂ) * (Real.exp (α * u) : ℂ) *
            Complex.exp (-((Real.pi / 2 * α * θ : ℝ) : ℂ) * Complex.I)
          = -(Complex.exp ((α * u : ℝ) : ℂ) *
              Complex.exp (-((Real.pi / 2 * α * θ : ℝ) : ℂ) * Complex.I)) := by
            rw [Complex.ofReal_exp]; ring
        _ = -Complex.exp ((α : ℂ) * (u : ℂ) - ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [hpowc]
    ring
  rw [hcexp]

private lemma norm_cauchyIntegrandF_sub_I (x₀ α θ u s : ℝ) :
    ‖cauchyIntegrandF x₀ α θ ((u : ℂ) - (s : ℂ) * Complex.I) * (-Complex.I)‖ =
      Real.exp u * Real.exp (-x₀ * Real.exp u * Real.sin s -
        Real.exp u ^ α * Real.cos (α * (s + Real.pi * θ / 2))) := by
  rw [norm_mul, norm_neg, Complex.norm_I, mul_one, cauchyIntegrandF_def, norm_mul,
    Complex.norm_exp, cauchyIntegrandG_def, Complex.norm_exp]
  have hre_u : ((u : ℂ) - (s : ℂ) * Complex.I).re = u := by simp
  rw [hre_u]
  congr 1
  have hexp1 : Complex.exp ((u : ℂ) - (s : ℂ) * Complex.I) =
      (Real.exp u : ℂ) * ((Real.cos s : ℂ) - (Real.sin s : ℂ) * Complex.I) := by
    rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp,
      show -((s : ℂ) * Complex.I) = ((-s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp2 : Complex.exp ((α : ℂ) * ((u : ℂ) - (s : ℂ) * Complex.I) -
      ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I) =
      ((Real.exp u ^ α : ℝ) : ℂ) * ((Real.cos (α * (s + Real.pi * θ / 2)) : ℂ) -
        (Real.sin (α * (s + Real.pi * θ / 2)) : ℂ) * Complex.I) := by
    have hsplit : (α : ℂ) * ((u : ℂ) - (s : ℂ) * Complex.I) -
        ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I =
        ((α * u : ℝ) : ℂ) + ((-(α * (s + Real.pi * θ / 2)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hrpow : Real.exp (α * u) = Real.exp u ^ α := by
      rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm]
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hrpow]
    push_cast; ring
  have hre1 : (-Complex.I * (x₀ : ℂ) * Complex.exp ((u : ℂ) - (s : ℂ) * Complex.I)).re =
      -x₀ * Real.exp u * Real.sin s := by
    rw [hexp1]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.mul_im]
    ring
  have hre2 : (Complex.exp ((α : ℂ) * ((u : ℂ) - (s : ℂ) * Complex.I) -
      ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I)).re =
      Real.exp u ^ α * Real.cos (α * (s + Real.pi * θ / 2)) := by
    rw [hexp2]
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.sub_im]
    ring
  have hre_total : (-Complex.I * (x₀ : ℂ) * Complex.exp ((u : ℂ) - (s : ℂ) * Complex.I) -
      Complex.exp ((α : ℂ) * ((u : ℂ) - (s : ℂ) * Complex.I) -
        ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I)).re =
      -x₀ * Real.exp u * Real.sin s - Real.exp u ^ α * Real.cos (α * (s + Real.pi * θ / 2)) := by
    rw [Complex.sub_re, hre1, hre2]
  rw [hre_total]

private lemma tendsto_vert_of_exp_tendsto_zero {x₀ α θ : ℝ} (hα : 0 < α) {φ u : ℕ → ℝ}
    (hφ : ∀ n, |φ n| ≤ Real.pi / 2) (hr : Tendsto (fun n ↦ Real.exp (u n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(φ n),
      cauchyIntegrandF x₀ α θ ((u n : ℂ) - (s : ℂ) * Complex.I) * (-Complex.I)) atTop (𝓝 0) := by
  have hnorm_le : ∀ n : ℕ,
      ‖∫ s in (0 : ℝ)..(φ n),
          cauchyIntegrandF x₀ α θ ((u n : ℂ) - (s : ℂ) * Complex.I) * (-Complex.I)‖ ≤
        (Real.pi / 2) *
          (Real.exp (u n) * Real.exp (|x₀| * Real.exp (u n) + Real.exp (u n) ^ α)) := by
    intro n
    have hbd : ∀ s ∈ uIoc (0 : ℝ) (φ n),
        ‖cauchyIntegrandF x₀ α θ ((u n : ℂ) - (s : ℂ) * Complex.I) * (-Complex.I)‖ ≤
          Real.exp (u n) * Real.exp (|x₀| * Real.exp (u n) + Real.exp (u n) ^ α) := fun s _ ↦ by
      rw [norm_cauchyIntegrandF_sub_I]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have h1 : -x₀ * Real.exp (u n) * Real.sin s ≤ |x₀| * Real.exp (u n) := by
        calc -x₀ * Real.exp (u n) * Real.sin s
            ≤ |-x₀ * Real.exp (u n) * Real.sin s| := le_abs_self _
          _ = |x₀| * Real.exp (u n) * |Real.sin s| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
          _ ≤ |x₀| * Real.exp (u n) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one s) (by positivity)
          _ = |x₀| * Real.exp (u n) := mul_one _
      have h2 :
          -(Real.exp (u n) ^ α * Real.cos (α * (s + Real.pi * θ / 2))) ≤ Real.exp (u n) ^ α := by
        calc -(Real.exp (u n) ^ α * Real.cos (α * (s + Real.pi * θ / 2)))
            ≤ |-(Real.exp (u n) ^ α * Real.cos (α * (s + Real.pi * θ / 2)))| := le_abs_self _
          _ = Real.exp (u n) ^ α * |Real.cos (α * (s + Real.pi * θ / 2))| := by
              rw [abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _)]
          _ ≤ Real.exp (u n) ^ α * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
          _ = Real.exp (u n) ^ α := mul_one _
      linarith
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hnn : 0 ≤ Real.exp (u n) * Real.exp (|x₀| * Real.exp (u n) + Real.exp (u n) ^ α) := by
      positivity
    calc ‖∫ s in (0 : ℝ)..(φ n),
          cauchyIntegrandF x₀ α θ ((u n : ℂ) - (s : ℂ) * Complex.I) * (-Complex.I)‖
        ≤ Real.exp (u n) * Real.exp (|x₀| * Real.exp (u n) + Real.exp (u n) ^ α) * |φ n - 0| :=
          hint
      _ ≤ Real.exp (u n) * Real.exp (|x₀| * Real.exp (u n) + Real.exp (u n) ^ α) *
          (Real.pi / 2) := by
          rw [sub_zero]; exact mul_le_mul_of_nonneg_left (hφ n) hnn
      _ = (Real.pi / 2) *
          (Real.exp (u n) * Real.exp (|x₀| * Real.exp (u n) + Real.exp (u n) ^ α)) := by ring
  have hlim_rhs : Tendsto (fun n ↦
      (Real.pi / 2) * (Real.exp (u n) * Real.exp (|x₀| * Real.exp (u n) + Real.exp (u n) ^ α)))
      atTop (𝓝 0) := by
    have hr_pow : Tendsto (fun n ↦ Real.exp (u n) ^ α) atTop (𝓝 0) := by
      have hcomp := ((Real.continuous_rpow_const hα.le).continuousAt.tendsto).comp hr
      simpa [Function.comp_def, Real.zero_rpow hα.ne'] using hcomp
    have hexp : Tendsto (fun n ↦ Real.exp (|x₀| * Real.exp (u n) + Real.exp (u n) ^ α))
        atTop (𝓝 1) := by
      have hcomp := Real.continuous_exp.continuousAt.tendsto.comp
        (((tendsto_const_nhds (x := |x₀|)).mul hr).add hr_pow)
      simpa [Function.comp_def] using hcomp
    simpa using tendsto_const_nhds.mul (hr.mul hexp)
  exact squeeze_zero_norm hnorm_le hlim_rhs

private lemma tendsto_vert_left_gt_one {x₀ α θ : ℝ} (hα : 1 < α) (hx₀ : 0 < x₀)
    (hθ2 : |θ| < 2 / α - 1) {a : ℕ → ℝ} (ha_lim : Tendsto a atTop (𝓝 (-Real.pi * θ / 2)))
    (ha_le : ∀ n, |a n| ≤ Real.pi / 2)
    (hr : Tendsto (fun n ↦ Real.exp (zolotarevLogR x₀ α θ (a n))) atTop atTop) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(a n),
      cauchyIntegrandF x₀ α θ ((zolotarevLogR x₀ α θ (a n) : ℂ) - (s : ℂ) * Complex.I) *
        (-Complex.I)) atTop (𝓝 0) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hαθ : α * (Real.pi / 2 * |θ|) < Real.pi / 2 := by
    have h1 : α * |θ| < 2 - α := by
      have := mul_lt_mul_of_pos_left hθ2 hα_pos
      rwa [mul_sub, mul_div_cancel₀ _ hα_pos.ne', mul_one] at this
    nlinarith [Real.pi_pos]
  let ε : ℝ := (Real.pi / 2 - α * (Real.pi / 2 * |θ|)) / (2 * α)
  have hε : 0 < ε := div_pos (sub_pos.mpr hαθ) (by positivity)
  let M₀ : ℝ := α * (Real.pi / 2 * |θ| + ε)
  have hM₀_lt : M₀ < Real.pi / 2 := by
    have hmul : 2 * α * ε = Real.pi / 2 - α * (Real.pi / 2 * |θ|) :=
      mul_div_cancel₀ _ (by positivity)
    dsimp [M₀]; linarith
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg hα_pos.le (add_nonneg (by positivity) hε.le)
  let c₀ : ℝ := Real.cos M₀
  have hc₀ : 0 < c₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hM₀_lt⟩
  have hev_a : ∀ᶠ n in atTop, |a n + Real.pi * θ / 2| ≤ ε := by
    filter_upwards [ha_lim.eventually (Metric.ball_mem_nhds _ hε)] with n hn
    rw [Real.dist_eq, show a n - -Real.pi * θ / 2 = a n + Real.pi * θ / 2 by ring] at hn
    exact hn.le
  have hev_r : ∀ᶠ n in atTop, (1 : ℝ) ≤ Real.exp (zolotarevLogR x₀ α θ (a n)) ∧
      x₀ ≤ (c₀ / 2) * Real.exp (zolotarevLogR x₀ α θ (a n)) ^ (α - 1) := by
    have hpow := (tendsto_rpow_atTop (sub_pos.mpr hα)).comp hr
    filter_upwards [hr.eventually (eventually_ge_atTop (1 : ℝ)),
      hpow.eventually (eventually_ge_atTop (x₀ / (c₀ / 2)))] with n hn1 hn2
    exact ⟨hn1, (div_le_iff₀' (half_pos hc₀)).mp hn2⟩
  have hev_bound : ∀ᶠ n in atTop,
      ‖∫ s in (0 : ℝ)..(a n),
          cauchyIntegrandF x₀ α θ ((zolotarevLogR x₀ α θ (a n) : ℂ) - (s : ℂ) * Complex.I) *
            (-Complex.I)‖ ≤
        (Real.pi / 2) * (Real.exp (zolotarevLogR x₀ α θ (a n)) *
          Real.exp (-(c₀ / 2) * Real.exp (zolotarevLogR x₀ α θ (a n)))) := by
    filter_upwards [hev_a, hev_r] with n ha_eps ⟨hr1, hrx⟩
    set r := Real.exp (zolotarevLogR x₀ α θ (a n)) with hr_def
    have hbd : ∀ s ∈ uIoc (0 : ℝ) (a n),
        ‖cauchyIntegrandF x₀ α θ ((zolotarevLogR x₀ α θ (a n) : ℂ) - (s : ℂ) * Complex.I) *
            (-Complex.I)‖ ≤ r * Real.exp (-(c₀ / 2) * r) := fun s hs ↦ by
      rw [norm_cauchyIntegrandF_sub_I, ← hr_def]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have hs_uIcc : s ∈ uIcc (0 : ℝ) (a n) := uIoc_subset_uIcc hs
      have hpiθ : |Real.pi * θ / 2| = Real.pi / 2 * |θ| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; ring
      have h0_abs : |0 + Real.pi * θ / 2| ≤ Real.pi / 2 * |θ| + ε := by
        rw [zero_add, hpiθ]; linarith
      have ha_abs' : |a n + Real.pi * θ / 2| ≤ Real.pi / 2 * |θ| + ε :=
        ha_eps.trans (by
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2) (abs_nonneg θ)])
      have hs_abs : |s + Real.pi * θ / 2| ≤ Real.pi / 2 * |θ| + ε := by
        rw [abs_le]
        have hmin : min (0 : ℝ) (a n) ≤ s := hs_uIcc.1
        have hmax : s ≤ max (0 : ℝ) (a n) := hs_uIcc.2
        constructor
        · rcases le_total 0 (a n) with h0a | ha0
          · rw [min_eq_left h0a] at hmin; linarith [(abs_le.mp h0_abs).1]
          · rw [min_eq_right ha0] at hmin; linarith [(abs_le.mp ha_abs').1]
        · rcases le_total 0 (a n) with h0a | ha0
          · rw [max_eq_right h0a] at hmax; linarith [(abs_le.mp ha_abs').2]
          · rw [max_eq_left ha0] at hmax; linarith [(abs_le.mp h0_abs).2]
      have hang_le : |α * (s + Real.pi * θ / 2)| ≤ M₀ := by
        rw [abs_mul, abs_of_pos hα_pos]; exact mul_le_mul_of_nonneg_left hs_abs hα_pos.le
      have hcos_ge : c₀ ≤ Real.cos (α * (s + Real.pi * θ / 2)) := by
        rw [← Real.cos_abs (α * (s + Real.pi * θ / 2))]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, hang_le.trans (hM₀_lt.le.trans (by linarith [Real.pi_pos]))⟩
          ⟨hM₀_nn, hM₀_lt.le.trans (by linarith [Real.pi_pos])⟩ hang_le
      have hr_pow_ge : r ≤ r ^ α := by
        calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
          _ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_le hr1 hα.le
      have hr_mul_pow : x₀ * r ≤ (c₀ / 2) * r ^ α := by
        calc x₀ * r ≤ ((c₀ / 2) * r ^ (α - 1)) * r := mul_le_mul_of_nonneg_right hrx (by positivity)
          _ = (c₀ / 2) * (r ^ (α - 1) * r ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = (c₀ / 2) * r ^ α := by
              rw [← Real.rpow_add (Real.exp_pos _), show α - 1 + 1 = α by ring]
      have hsin_term : -x₀ * r * Real.sin s ≤ x₀ * r := by
        calc -x₀ * r * Real.sin s ≤ |-x₀ * r * Real.sin s| := le_abs_self _
          _ = x₀ * r * |Real.sin s| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos hx₀, abs_of_pos (Real.exp_pos _)]
          _ ≤ x₀ * r * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one s) (by positivity)
          _ = x₀ * r := mul_one _
      have hcos_term : -(r ^ α * Real.cos (α * (s + Real.pi * θ / 2))) ≤ -(c₀ * r ^ α) := by
        nlinarith [Real.rpow_pos_of_pos (Real.exp_pos (zolotarevLogR x₀ α θ (a n))) α]
      have hc₀_pos : 0 < c₀ / 2 := half_pos hc₀
      nlinarith
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hnn : 0 ≤ r * Real.exp (-(c₀ / 2) * r) := by positivity
    calc ‖∫ s in (0 : ℝ)..(a n),
          cauchyIntegrandF x₀ α θ ((zolotarevLogR x₀ α θ (a n) : ℂ) - (s : ℂ) * Complex.I) *
            (-Complex.I)‖
        ≤ r * Real.exp (-(c₀ / 2) * r) * |a n - 0| := hint
      _ ≤ r * Real.exp (-(c₀ / 2) * r) * (Real.pi / 2) := by
          rw [sub_zero]; exact mul_le_mul_of_nonneg_left (ha_le n) hnn
      _ = (Real.pi / 2) * (r * Real.exp (-(c₀ / 2) * r)) := by ring
  have hlim_rhs : Tendsto (fun n ↦
      (Real.pi / 2) * (Real.exp (zolotarevLogR x₀ α θ (a n)) *
        Real.exp (-(c₀ / 2) * Real.exp (zolotarevLogR x₀ α θ (a n))))) atTop (𝓝 0) := by
    have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c₀ / 2) (half_pos hc₀)).comp hr
    simpa [Function.comp_def, Real.rpow_one] using tendsto_const_nhds.mul hbase
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_bound)

private lemma tendsto_vert_right_lt_one {x₀ α θ : ℝ} (hα : α ∈ Ioo 0 1) (hx₀ : 0 < x₀)
    (hθ1 : |θ| < 1) {b : ℕ → ℝ} (hb_lim : Tendsto b atTop (𝓝 (Real.pi / 2)))
    (hb_lt : ∀ n, b n < Real.pi / 2)
    (hr : Tendsto (fun n ↦ Real.exp (zolotarevLogR x₀ α θ (b n))) atTop atTop) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(b n),
      cauchyIntegrandF x₀ α θ ((zolotarevLogR x₀ α θ (b n) : ℂ) - (s : ℂ) * Complex.I) *
        (-Complex.I)) atTop (𝓝 0) := by
  have hαθ : α * (Real.pi / 2 * |θ|) < Real.pi / 2 := by
    calc α * (Real.pi / 2 * |θ|) ≤ 1 * (Real.pi / 2 * |θ|) :=
          mul_le_mul_of_nonneg_right hα.2.le (by positivity)
      _ = Real.pi / 2 * |θ| := one_mul _
      _ < Real.pi / 2 * 1 := mul_lt_mul_of_pos_left hθ1 (by positivity)
      _ = Real.pi / 2 := mul_one _
  let δ : ℝ := min (Real.pi / 4) ((Real.pi / 2 - α * (Real.pi / 2 * |θ|)) / (2 * α))
  have hδ_pos : 0 < δ := lt_min (by positivity)
    (div_pos (sub_pos.mpr hαθ) (mul_pos zero_lt_two hα.1))
  have hδ_lt : δ < Real.pi / 2 := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  let M₁ : ℝ := α * (δ + Real.pi / 2 * |θ|)
  have hM₁_lt : M₁ < Real.pi / 2 := by
    have hmul : 2 * α * δ ≤ Real.pi / 2 - α * (Real.pi / 2 * |θ|) := by
      have := mul_le_mul_of_nonneg_left (min_le_right _ _ : δ ≤ _) (mul_pos zero_lt_two hα.1).le
      rwa [mul_div_cancel₀ _ (mul_pos zero_lt_two hα.1).ne'] at this
    dsimp [M₁]; linarith [mul_pos hα.1 hδ_pos]
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg hα.1.le (add_nonneg hδ_pos.le
    (mul_nonneg (by positivity) (abs_nonneg θ)))
  let c₁ : ℝ := Real.cos M₁
  have hc₁ : 0 < c₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hM₁_lt⟩
  let c₂ : ℝ := x₀ * Real.sin δ
  have hc₂ : 0 < c₂ := mul_pos hx₀ (Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos]))
  have hev_b : ∀ᶠ n in atTop, δ ≤ b n := hb_lim.eventually (le_mem_nhds hδ_lt)
  have hev_r : ∀ᶠ n in atTop,
      Real.exp (zolotarevLogR x₀ α θ (b n)) ^ α ≤
        (c₂ / 2) * Real.exp (zolotarevLogR x₀ α θ (b n)) := by
    have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr hα.2)).comp hr
    filter_upwards [hpow.eventually (eventually_le_nhds (half_pos hc₂))] with n hn1
    calc Real.exp (zolotarevLogR x₀ α θ (b n)) ^ α
        = Real.exp (zolotarevLogR x₀ α θ (b n)) ^ (-(1 - α)) *
            Real.exp (zolotarevLogR x₀ α θ (b n)) := by
          nth_rw 3 [← Real.rpow_one (Real.exp (zolotarevLogR x₀ α θ (b n)))]
          rw [← Real.rpow_add (Real.exp_pos _)]
          congr 1; ring
      _ ≤ (c₂ / 2) * Real.exp (zolotarevLogR x₀ α θ (b n)) :=
          mul_le_mul_of_nonneg_right hn1 (Real.exp_pos _).le
  have hev_bound : ∀ᶠ n in atTop,
      ‖∫ s in (0 : ℝ)..(b n),
          cauchyIntegrandF x₀ α θ ((zolotarevLogR x₀ α θ (b n) : ℂ) - (s : ℂ) * Complex.I) *
            (-Complex.I)‖ ≤
        δ * (Real.exp (zolotarevLogR x₀ α θ (b n)) *
          Real.exp (-c₁ * Real.exp (zolotarevLogR x₀ α θ (b n)) ^ α)) +
        (Real.pi / 2) * (Real.exp (zolotarevLogR x₀ α θ (b n)) *
          Real.exp (-(c₂ / 2) * Real.exp (zolotarevLogR x₀ α θ (b n)))) := by
    filter_upwards [hev_b, hev_r] with n hdb hrx
    set u := zolotarevLogR x₀ α θ (b n)
    set r := Real.exp u
    let F : ℝ → ℂ := fun s ↦
      cauchyIntegrandF x₀ α θ ((u : ℂ) - (s : ℂ) * Complex.I) * (-Complex.I)
    have hcontF : Continuous F :=
      ((differentiable_cauchyIntegrandF x₀ α θ).continuous.comp
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const))).mul
        continuous_const
    have hsplit : (∫ s in (0 : ℝ)..(b n), F s) = (∫ s in (0 : ℝ)..δ, F s) + ∫ s in δ..(b n), F s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcontF.intervalIntegrable 0 δ) (hcontF.intervalIntegrable δ (b n))).symm
    have hbd1 : ∀ s ∈ uIoc (0 : ℝ) δ, ‖F s‖ ≤ r * Real.exp (-c₁ * r ^ α) := fun s hs ↦ by
      rw [uIoc_of_le hδ_pos.le] at hs
      dsimp only [F]
      rw [norm_cauchyIntegrandF_sub_I]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have hsin_nn : 0 ≤ Real.sin s :=
        Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.trans (by linarith [Real.pi_pos]))
      have hang_le : |α * (s + Real.pi * θ / 2)| ≤ M₁ := by
        rw [abs_mul, abs_of_pos hα.1]
        have h1 : |s + Real.pi * θ / 2| ≤ δ + Real.pi / 2 * |θ| := by
          calc |s + Real.pi * θ / 2| ≤ |s| + |Real.pi * θ / 2| := abs_add_le _ _
            _ ≤ δ + Real.pi / 2 * |θ| := by
                rw [abs_of_pos hs.1, abs_div, abs_mul, abs_of_pos Real.pi_pos,
                  abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
                linarith [hs.2]
        exact mul_le_mul_of_nonneg_left h1 hα.1.le
      have hcos_ge : c₁ ≤ Real.cos (α * (s + Real.pi * θ / 2)) := by
        rw [← Real.cos_abs (α * (s + Real.pi * θ / 2))]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, hang_le.trans (hM₁_lt.le.trans (by linarith [Real.pi_pos]))⟩
          ⟨hM₁_nn, hM₁_lt.le.trans (by linarith [Real.pi_pos])⟩ hang_le
      have hx_term : -x₀ * r * Real.sin s ≤ 0 := by
        rw [neg_mul, neg_mul, neg_nonpos]
        exact mul_nonneg (mul_nonneg hx₀.le (Real.exp_pos u).le) hsin_nn
      have hc_term : -(r ^ α * Real.cos (α * (s + Real.pi * θ / 2))) ≤ -c₁ * r ^ α := by
        nlinarith [Real.rpow_pos_of_pos (Real.exp_pos u) α]
      linarith
    have hbd2 : ∀ s ∈ uIoc δ (b n), ‖F s‖ ≤ r * Real.exp (-(c₂ / 2) * r) := fun s hs ↦ by
      rw [uIoc_of_le hdb] at hs
      dsimp only [F]
      rw [norm_cauchyIntegrandF_sub_I]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have hsin_ge : Real.sin δ ≤ Real.sin s :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos, hδ_pos], hδ_lt.le⟩
          ⟨by linarith [Real.pi_pos, hδ_pos, hs.1], (hs.2.trans (hb_lt n).le)⟩ hs.1.le
      have hx_term : -x₀ * r * Real.sin s ≤ -c₂ * r := by
        calc -x₀ * r * Real.sin s = -(x₀ * Real.sin s) * r := by ring
          _ ≤ -(x₀ * Real.sin δ) * r := by gcongr
          _ = -c₂ * r := rfl
      have hcos_term : -(r ^ α * Real.cos (α * (s + Real.pi * θ / 2))) ≤ r ^ α := by
        calc -(r ^ α * Real.cos (α * (s + Real.pi * θ / 2)))
            ≤ |-(r ^ α * Real.cos (α * (s + Real.pi * θ / 2)))| := le_abs_self _
          _ = r ^ α * |Real.cos (α * (s + Real.pi * θ / 2))| := by
              rw [abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _)]
          _ ≤ r ^ α * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
              (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
          _ = r ^ α := mul_one _
      linarith
    have hi1 : ‖∫ s in (0 : ℝ)..δ, F s‖ ≤ δ * (r * Real.exp (-c₁ * r ^ α)) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd1
      rw [sub_zero, abs_of_pos hδ_pos] at h
      linarith
    have hi2 : ‖∫ s in δ..(b n), F s‖ ≤ (Real.pi / 2) * (r * Real.exp (-(c₂ / 2) * r)) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd2
      have hnn : 0 ≤ r * Real.exp (-(c₂ / 2) * r) := by positivity
      have hlen : |b n - δ| ≤ Real.pi / 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hdb)]; linarith [hb_lt n]
      calc ‖∫ s in δ..(b n), F s‖ ≤ r * Real.exp (-(c₂ / 2) * r) * |b n - δ| := h
        _ ≤ r * Real.exp (-(c₂ / 2) * r) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hlen hnn
        _ = (Real.pi / 2) * (r * Real.exp (-(c₂ / 2) * r)) := by ring
    exact (by rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hi1 hi2))
  have hlim1 : Tendsto (fun n ↦
      δ * (Real.exp (zolotarevLogR x₀ α θ (b n)) *
        Real.exp (-c₁ * Real.exp (zolotarevLogR x₀ α θ (b n)) ^ α))) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α⁻¹ c₁ hc₁).comp
      ((tendsto_rpow_atTop hα.1).comp hr)
    have hcongr : (fun n ↦
        Real.exp (zolotarevLogR x₀ α θ (b n)) *
          Real.exp (-c₁ * Real.exp (zolotarevLogR x₀ α θ (b n)) ^ α)) =
        (fun y : ℝ ↦ y ^ α⁻¹ * Real.exp (-c₁ * y)) ∘
          (fun n ↦ Real.exp (zolotarevLogR x₀ α θ (b n)) ^ α) := by
      funext n
      dsimp [Function.comp_apply]
      rw [← Real.rpow_mul (Real.exp_pos _).le, mul_inv_cancel₀ hα.1.ne', Real.rpow_one]
    have hlim1' : Tendsto (fun n ↦
        Real.exp (zolotarevLogR x₀ α θ (b n)) *
          Real.exp (-c₁ * Real.exp (zolotarevLogR x₀ α θ (b n)) ^ α)) atTop (𝓝 0) := by
      rw [hcongr]; exact hpow
    simpa using (tendsto_const_nhds (x := δ)).mul hlim1'
  have hlim2 : Tendsto (fun n ↦
      (Real.pi / 2) * (Real.exp (zolotarevLogR x₀ α θ (b n)) *
        Real.exp (-(c₂ / 2) * Real.exp (zolotarevLogR x₀ α θ (b n))))) atTop (𝓝 0) := by
    have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c₂ / 2) (half_pos hc₂)).comp hr
    simpa [Function.comp_def, Real.rpow_one] using tendsto_const_nhds.mul hbase
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlim1.add hlim2) (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_bound)

private lemma hasDerivAt_zolotarevCDFPos_interior {α θ x₀ : ℝ} (hα : α ∈ Ioo 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| < min 1 (2 / α - 1)) (hx₀ : 0 < x₀) :
    HasDerivAt (fun x ↦ zolotarevCDFPos x α θ) (stableFormCPDF α θ 1 x₀) x₀ := by
  have hθle : |θ| ≤ min 1 (2 / α - 1) := hθ.le
  have hθ1 : |θ| < 1 := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθ2 : |θ| < 2 / α - 1 := lt_of_lt_of_le hθ (min_le_right _ _)
  let φ₀ : ℝ := -Real.pi * θ / 2
  let φ₁ : ℝ := Real.pi / 2
  have hφ_lt : φ₀ < φ₁ := by dsimp [φ₀, φ₁]; nlinarith [Real.pi_pos, (abs_lt.mp hθ1).1]
  have hφ₀_gt : -(Real.pi / 2) < φ₀ := by dsimp [φ₀]; nlinarith [Real.pi_pos, (abs_lt.mp hθ1).2]
  obtain ⟨M, hM⟩ :=
    uniform_bound_cauchyIntegrandF hα hα1 hθ (half_pos hx₀) (b := 2 * x₀) (by linarith)
  let a : ℕ → ℝ := fun n ↦ φ₀ + ((n : ℝ) + 3)⁻¹ * (φ₁ - φ₀)
  let b : ℕ → ℝ := fun n ↦ φ₁ - ((n : ℝ) + 3)⁻¹ * (φ₁ - φ₀)
  have hinv_lt1 : ∀ n : ℕ, ((n : ℝ) + 3)⁻¹ < 1 := fun n ↦ inv_lt_one_of_one_lt₀ (by linarith)
  have hinv_lt_half : ∀ n : ℕ, ((n : ℝ) + 3)⁻¹ < 1 / 2 := fun n ↦ by
    rw [inv_lt_comm₀ (by positivity) (by positivity)]; norm_num; linarith
  have ha_mem : ∀ n, a n ∈ Ioo φ₀ φ₁ := fun n ↦
    ⟨by dsimp [a]; nlinarith [show (0 : ℝ) < ((n : ℝ) + 3)⁻¹ by positivity, hφ_lt],
      by dsimp [a]; nlinarith [hinv_lt1 n, hφ_lt]⟩
  have hb_mem : ∀ n, b n ∈ Ioo φ₀ φ₁ := fun n ↦
    ⟨by dsimp [b]; nlinarith [hinv_lt1 n, hφ_lt],
      by dsimp [b]; nlinarith [show (0 : ℝ) < ((n : ℝ) + 3)⁻¹ by positivity, hφ_lt]⟩
  have hab : ∀ n, a n < b n := fun n ↦ by dsimp [a, b]; nlinarith [hinv_lt_half n, hφ_lt]
  have ha_lim : Tendsto a atTop (𝓝 φ₀) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [a] using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
  have hb_lim : Tendsto b atTop (𝓝 φ₁) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [b] using tendsto_const_nhds.sub (h0.mul tendsto_const_nhds)
  have ha_abs : ∀ n, |a n| ≤ Real.pi / 2 := fun n ↦
    abs_le.mpr ⟨by linarith [hφ₀_gt, (ha_mem n).1],
      by have hm := (ha_mem n).2; dsimp [φ₁] at hm; linarith⟩
  have hb_abs : ∀ n, |b n| ≤ Real.pi / 2 := fun n ↦
    abs_le.mpr ⟨by linarith [hφ₀_gt, (hb_mem n).1],
      by have hm := (hb_mem n).2; dsimp [φ₁] at hm; linarith⟩
  have hS_a : Tendsto (fun n ↦ Real.sin (α * (a n + Real.pi / 2 * θ)) /
      (x₀ * Real.cos (a n))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
      div_pos (sin_alpha_pos hα.1 (abs_le.mp hθ2.le).2 (ha_mem n))
        (mul_pos hx₀ (cos_phi_pos hθ1.le (ha_mem n)))⟩
    have hnum : Tendsto (fun n ↦ Real.sin (α * (a n + Real.pi / 2 * θ))) atTop (𝓝 0) := by
      have harg : Tendsto (fun n ↦ α * (a n + Real.pi / 2 * θ)) atTop (𝓝 0) := by
        have hm := (tendsto_const_nhds (x := α)).mul
          (ha_lim.add (tendsto_const_nhds (x := Real.pi / 2 * θ)))
        have h0 : α * (φ₀ + Real.pi / 2 * θ) = 0 := by dsimp [φ₀]; ring
        rwa [h0] at hm
      have hcomp := Real.continuous_sin.continuousAt.tendsto.comp harg
      simpa [Function.comp_def] using hcomp
    have hden : Tendsto (fun n ↦ x₀ * Real.cos (a n)) atTop (𝓝 (x₀ * Real.cos φ₀)) := by
      have hcomp := Real.continuous_cos.continuousAt.tendsto.comp ha_lim
      exact tendsto_const_nhds.mul hcomp
    have hcos0 : 0 < Real.cos φ₀ :=
      Real.cos_pos_of_mem_Ioo ⟨hφ₀_gt, by dsimp [φ₀]; nlinarith [Real.pi_pos, (abs_lt.mp hθ1).1]⟩
    simpa [Pi.div_def] using hnum.div hden (mul_pos hx₀ hcos0).ne'
  have hS_b : Tendsto (fun n ↦ Real.sin (α * (b n + Real.pi / 2 * θ)) /
      (x₀ * Real.cos (b n))) atTop atTop := by
    have hnum : Tendsto (fun n ↦ Real.sin (α * (b n + Real.pi / 2 * θ))) atTop
        (𝓝 (Real.sin (α * (φ₁ + Real.pi / 2 * θ)))) :=
      Real.continuous_sin.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (hb_lim.add tendsto_const_nhds))
    have hsin_lim : 0 < Real.sin (α * (φ₁ + Real.pi / 2 * θ)) := by
      have hαθ : α * (1 + θ) < 2 := by
        have := mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp hθ2).2] : 1 + θ < 2 / α) hα.1
        rwa [mul_div_cancel₀ _ hα.1.ne'] at this
      have hpos : 0 < α * (φ₁ + Real.pi / 2 * θ) :=
        mul_pos hα.1 (by dsimp [φ₁]; nlinarith [Real.pi_pos, (abs_lt.mp hθ1).1])
      have hlt : α * (φ₁ + Real.pi / 2 * θ) < Real.pi := by
        dsimp [φ₁]
        calc α * (Real.pi / 2 + Real.pi / 2 * θ) = Real.pi / 2 * (α * (1 + θ)) := by ring
          _ < Real.pi / 2 * 2 := by nlinarith [Real.pi_pos]
          _ = Real.pi := by ring
      exact Real.sin_pos_of_pos_of_lt_pi hpos hlt
    have hden : Tendsto (fun n ↦ x₀ * Real.cos (b n)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
        mul_pos hx₀ (cos_phi_pos hθ1.le (hb_mem n))⟩
      simpa [φ₁, Real.cos_pi_div_two] using
        tendsto_const_nhds.mul (Real.continuous_cos.continuousAt.tendsto.comp hb_lim)
    simp_rw [div_eq_mul_inv]
    exact Tendsto.pos_mul_atTop hsin_lim hnum (tendsto_inv_nhdsGT_zero.comp hden)
  have hr_eq_a : ∀ n, Real.exp (zolotarevLogR x₀ α θ (a n)) =
      (Real.sin (α * (a n + Real.pi / 2 * θ)) / (x₀ * Real.cos (a n))) ^ (1 - α)⁻¹ := fun n ↦
    exp_zolotarevLogR hx₀ (sin_alpha_pos hα.1 (abs_le.mp hθ2.le).2 (ha_mem n))
      (cos_phi_pos hθ1.le (ha_mem n))
  have hr_eq_b : ∀ n, Real.exp (zolotarevLogR x₀ α θ (b n)) =
      (Real.sin (α * (b n + Real.pi / 2 * θ)) / (x₀ * Real.cos (b n))) ^ (1 - α)⁻¹ := fun n ↦
    exp_zolotarevLogR hx₀ (sin_alpha_pos hα.1 (abs_le.mp hθ2.le).2 (hb_mem n))
      (cos_phi_pos hθ1.le (hb_mem n))
  let f_char : ℝ → ℂ := fun t ↦
    Complex.exp (-((t : ℂ) * (x₀ : ℂ) * Complex.I)) * stableFormCCharFun α θ 1 t
  have hf_int : Integrable f_char :=
    integrable_cexp_mul_stableFormCCharFun ⟨hα.1, hα.2.le⟩ hθle one_pos (Or.inl hα1) x₀
  have hf_norm_le : ∀ t : ℝ, ‖f_char t‖ ≤ 1 := fun t ↦ by
    dsimp [f_char]
    have hnorm1 : ‖Complex.exp (-((t : ℂ) * (x₀ : ℂ) * Complex.I))‖ = 1 := by
      rw [show -((t : ℂ) * (x₀ : ℂ) * Complex.I) = ((-(t * x₀) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnorm1, one_mul, norm_stableFormCCharFun hα.1.ne', Real.exp_le_one_iff]
    have hcos := cos_pi_mul_alpha_mul_theta_div_two_nonneg ⟨hα.1, hα.2.le⟩ hθle
    rw [neg_mul, neg_mul, neg_nonpos, one_mul]
    exact mul_nonneg hcos (Real.rpow_nonneg (abs_nonneg t) _)
  have hhoriz_lim : Tendsto (fun n ↦
      ∫ t in (Real.exp (zolotarevLogR x₀ α θ (a n)))..(Real.exp (zolotarevLogR x₀ α θ (b n))),
        f_char t) atTop (𝓝 ((Real.sign (1 - α) : ℂ) * ∫ t in Ioi (0 : ℝ), f_char t)) := by
    have h0_zero : ∀ {r : ℕ → ℝ}, Tendsto r atTop (𝓝 0) →
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..(r n), f_char t) atTop (𝓝 0) := fun {r} hr0 ↦ by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using hr0.abs : Tendsto (fun n ↦ |r n|) atTop (𝓝 0)))
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r n)
        (fun t _ ↦ hf_norm_le t)
      simpa [sub_zero, one_mul] using h
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have h1α : 0 < 1 - α := sub_pos.mpr hlt
      have hr_a : Tendsto (fun n ↦ Real.exp (zolotarevLogR x₀ α θ (a n))) atTop (𝓝 0) := by
        simp_rw [hr_eq_a]
        have hcomp := ((Real.continuous_rpow_const (inv_pos.mpr h1α).le).continuousAt.tendsto).comp
          (hS_a.mono_right nhdsWithin_le_nhds)
        simpa [Function.comp_def, Real.zero_rpow (inv_pos.mpr h1α).ne'] using hcomp
      have hr_b : Tendsto (fun n ↦ Real.exp (zolotarevLogR x₀ α θ (b n))) atTop atTop := by
        simp_rw [hr_eq_b]
        exact (tendsto_rpow_atTop (inv_pos.mpr h1α)).comp hS_b
      have hsub : ∀ n, (∫ t in (Real.exp (zolotarevLogR x₀ α θ (a n)))..
          (Real.exp (zolotarevLogR x₀ α θ (b n))), f_char t) =
          (∫ t in (0 : ℝ)..(Real.exp (zolotarevLogR x₀ α θ (b n))), f_char t) -
          ∫ t in (0 : ℝ)..(Real.exp (zolotarevLogR x₀ α θ (a n))), f_char t := fun n ↦
        (intervalIntegral.integral_interval_sub_left hf_int.intervalIntegrable
          hf_int.intervalIntegrable).symm
      simp_rw [hsub]
      rw [Real.sign_of_pos h1α, Complex.ofReal_one, one_mul]
      simpa using (intervalIntegral_tendsto_integral_Ioi 0 hf_int.integrableOn hr_b).sub
        (h0_zero hr_a)
    · have hα1' : 0 < α - 1 := sub_pos.mpr hgt
      have hneg_inv : (1 - α)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hgt)
      have hr_a : Tendsto (fun n ↦ Real.exp (zolotarevLogR x₀ α θ (a n))) atTop atTop := by
        simp_rw [hr_eq_a]; exact (tendsto_rpow_neg_nhdsGT_zero hneg_inv).comp hS_a
      have hr_b : Tendsto (fun n ↦ Real.exp (zolotarevLogR x₀ α θ (b n))) atTop (𝓝 0) := by
        simp_rw [hr_eq_b, show (1 - α)⁻¹ = -(α - 1)⁻¹ by rw [← inv_neg]; congr 1; ring]
        exact (tendsto_rpow_neg_atTop (inv_pos.mpr hα1')).comp hS_b
      have hsub : ∀ n, (∫ t in (Real.exp (zolotarevLogR x₀ α θ (a n)))..
          (Real.exp (zolotarevLogR x₀ α θ (b n))), f_char t) =
          -((∫ t in (0 : ℝ)..(Real.exp (zolotarevLogR x₀ α θ (a n))), f_char t) -
          ∫ t in (0 : ℝ)..(Real.exp (zolotarevLogR x₀ α θ (b n))), f_char t) := fun n ↦ by
        rw [intervalIntegral.integral_symm,
          intervalIntegral.integral_interval_sub_left hf_int.intervalIntegrable
            hf_int.intervalIntegrable]
      simp_rw [hsub]
      rw [Real.sign_of_neg (sub_neg.mpr hgt), Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
      simpa using ((intervalIntegral_tendsto_integral_Ioi 0 hf_int.integrableOn hr_a).sub
        (h0_zero hr_b)).neg
  have hvert_a : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(a n),
      cauchyIntegrandF x₀ α θ ((zolotarevLogR x₀ α θ (a n) : ℂ) - (s : ℂ) * Complex.I) *
        (-Complex.I)) atTop (𝓝 0) := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hr_a : Tendsto (fun n ↦ Real.exp (zolotarevLogR x₀ α θ (a n))) atTop (𝓝 0) := by
        simp_rw [hr_eq_a]
        have hcomp := ((Real.continuous_rpow_const
          (inv_pos.mpr (sub_pos.mpr hlt)).le).continuousAt.tendsto).comp
          (hS_a.mono_right nhdsWithin_le_nhds)
        simpa [Function.comp_def, Real.zero_rpow (inv_pos.mpr (sub_pos.mpr hlt)).ne'] using hcomp
      exact tendsto_vert_of_exp_tendsto_zero hα.1 ha_abs hr_a
    · have hr_a : Tendsto (fun n ↦ Real.exp (zolotarevLogR x₀ α θ (a n))) atTop atTop := by
        simp_rw [hr_eq_a]
        exact (tendsto_rpow_neg_nhdsGT_zero (inv_lt_zero.mpr (sub_neg.mpr hgt))).comp hS_a
      exact tendsto_vert_left_gt_one hgt hx₀ hθ2 ha_lim ha_abs hr_a
  have hvert_b : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(b n),
      cauchyIntegrandF x₀ α θ ((zolotarevLogR x₀ α θ (b n) : ℂ) - (s : ℂ) * Complex.I) *
        (-Complex.I)) atTop (𝓝 0) := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hr_b : Tendsto (fun n ↦ Real.exp (zolotarevLogR x₀ α θ (b n))) atTop atTop := by
        simp_rw [hr_eq_b]; exact (tendsto_rpow_atTop (inv_pos.mpr (sub_pos.mpr hlt))).comp hS_b
      exact tendsto_vert_right_lt_one ⟨hα.1, hlt⟩ hx₀ hθ1 hb_lim (fun n ↦ (hb_mem n).2) hr_b
    · have hr_b : Tendsto (fun n ↦ Real.exp (zolotarevLogR x₀ α θ (b n))) atTop (𝓝 0) := by
        simp_rw [hr_eq_b, show (1 - α)⁻¹ = -(α - 1)⁻¹ by rw [← inv_neg]; congr 1; ring]
        exact (tendsto_rpow_neg_atTop (inv_pos.mpr (sub_pos.mpr hgt))).comp hS_b
      exact tendsto_vert_of_exp_tendsto_zero hα.1 hb_abs hr_b
  let g_curve : ℝ → ℂ := fun φ ↦
    cauchyIntegrandF x₀ α θ (zolotarevCurve x₀ α θ φ) * zolotarevCurveDeriv α θ φ
  have hg_int : IntervalIntegrable g_curve volume φ₀ φ₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hφ_lt.le]
    have hae : AEStronglyMeasurable g_curve (volume.restrict (Ioc φ₀ φ₁)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (continuousOn_zolotarevCurve_deriv hα.1 hθle).aestronglyMeasurable measurableSet_Ioo
    refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hae ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
    exact hM x₀ ⟨by linarith, by linarith⟩ φ hφ
  have hcurve_lim : Tendsto (fun n ↦ ∫ φ in (a n)..(b n), g_curve φ) atTop
      (𝓝 (∫ φ in φ₀..φ₁, g_curve φ)) := by
    rw [intervalIntegral.integral_of_le hφ_lt.le]
    have hcongr : ∀ n, (∫ φ in (a n)..(b n), g_curve φ) =
        ∫ φ in Ioc φ₀ φ₁, (Ioc (a n) (b n)).indicator g_curve φ := fun n ↦ by
      rw [intervalIntegral.integral_of_le (hab n).le, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc (ha_mem n).1.le (hb_mem n).2.le)]
    simp_rw [hcongr]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) (fun n ↦ ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
    · exact hg_int.1.aestronglyMeasurable.indicator measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _
      by_cases hmem : φ ∈ Ioc (a n) (b n)
      · rw [indicator_of_mem hmem]
        exact hM x₀ ⟨by linarith, by linarith⟩ φ
          ⟨(ha_mem n).1.trans hmem.1, hmem.2.trans_lt (hb_mem n).2⟩
      · rw [indicator_of_notMem hmem, norm_zero]
        exact (norm_nonneg _).trans (hM x₀ ⟨by linarith, by linarith⟩ _ (ha_mem 0))
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
      have hev : ∀ᶠ n in atTop, φ ∈ Ioc (a n) (b n) := by
        filter_upwards [ha_lim.eventually (gt_mem_nhds hφ.1),
          hb_lim.eventually (lt_mem_nhds hφ.2)] with n hn1 hn2
        exact ⟨hn1, hn2.le⟩
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (indicator_of_mem hn g_curve).symm)
  have hcurve_eq_rhs : ∀ n, ∫ φ in (a n)..(b n), g_curve φ =
      (∫ t in (Real.exp (zolotarevLogR x₀ α θ (a n)))..(Real.exp (zolotarevLogR x₀ α θ (b n))),
        f_char t) +
      (∫ s in (0 : ℝ)..(b n),
        cauchyIntegrandF x₀ α θ ((zolotarevLogR x₀ α θ (b n) : ℂ) - (s : ℂ) * Complex.I) *
          (-Complex.I)) -
      (∫ s in (0 : ℝ)..(a n),
        cauchyIntegrandF x₀ α θ ((zolotarevLogR x₀ α θ (a n) : ℂ) - (s : ℂ) * Complex.I) *
          (-Complex.I)) := fun n ↦ by
    rw [contour_integral_eq_horiz_add_vert hα.1 hθle (ha_mem n).1 (hab n).le (hb_mem n).2,
      horiz_integral_eq_exp_subst]
  have hrhs_lim : Tendsto (fun n ↦ ∫ φ in (a n)..(b n), g_curve φ) atTop
      (𝓝 ((Real.sign (1 - α) : ℂ) * ∫ t in Ioi (0 : ℝ), f_char t)) := by
    simp_rw [hcurve_eq_rhs]
    simpa using (hhoriz_lim.add hvert_b).sub hvert_a
  have hint_eq : ∫ φ in φ₀..φ₁, g_curve φ =
      (Real.sign (1 - α) : ℂ) * ∫ t in Ioi (0 : ℝ), f_char t :=
    tendsto_nhds_unique hcurve_lim hrhs_lim
  have hre_eq : ∫ φ in φ₀..φ₁, (g_curve φ).re =
      Real.sign (1 - α) * (∫ t in Ioi (0 : ℝ), f_char t).re := by
    change ∫ φ in φ₀..φ₁, Complex.reCLM (g_curve φ) = _
    rw [Complex.reCLM.intervalIntegral_comp_comm hg_int, hint_eq]
    simp [Complex.mul_re]
  have hhs : Ioo (x₀ / 2) (2 * x₀) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun φ ↦ Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)))
        (volume.restrict (Ι φ₀ φ₁)) :=
    Eventually.mono hhs fun x _ ↦ by
      rw [uIoc_of_le hφ_lt.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (Real.continuous_exp.continuousOn.comp
        ((continuousOn_const.mul (continuousOn_zolotarevPhaseU ⟨hα.1, hα.2.le⟩ hθle)).neg)
        (mapsTo_univ _ _)).aestronglyMeasurable measurableSet_Ioo
  have hF'_meas : AEStronglyMeasurable (fun φ ↦ (g_curve φ).re) (volume.restrict (Ι φ₀ φ₁)) := by
    rw [uIoc_of_le hφ_lt.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (Complex.continuous_re.continuousOn.comp
      (continuousOn_zolotarevCurve_deriv hα.1 hθle) (mapsTo_univ _ _)).aestronglyMeasurable
      measurableSet_Ioo
  have hae_ne : ∀ᵐ φ ∂volume, φ ≠ φ₁ := ae_iff.mpr (by simp)
  have h_bound : ∀ᵐ φ ∂volume, φ ∈ Ι φ₀ φ₁ → ∀ x ∈ Ioo (x₀ / 2) (2 * x₀),
      ‖(cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ).re‖ ≤ M := by
    filter_upwards [hae_ne] with φ hne hmem x hx
    rw [uIoc_of_le hφ_lt.le] at hmem
    exact (Complex.abs_re_le_norm _).trans (hM x hx φ ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩)
  have h_diff : ∀ᵐ φ ∂volume, φ ∈ Ι φ₀ φ₁ → ∀ x ∈ Ioo (x₀ / 2) (2 * x₀),
      HasDerivAt (fun x ↦ Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)))
        ((cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ).re) x := by
    filter_upwards [hae_ne] with φ hne hmem x hx
    rw [uIoc_of_le hφ_lt.le] at hmem
    exact hasDerivAt_exp_neg_zolotarevPhaseU_x ⟨hα.1, hα.2.le⟩ hα1 hθle
      ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩ (by linarith [hx.1])
  have hderiv_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hhs
    hF_meas (intervalIntegrable_exp_neg_zolotarevPhaseU ⟨hα.1, hα.2.le⟩ hα1 hθle hx₀)
    hF'_meas h_bound intervalIntegrable_const h_diff).2
  simp_rw [funext (zolotarevCDFPos_def · α θ)]
  refine ((hderiv_int.const_mul (Real.sign (1 - α) / Real.pi)).const_add
    (1 - (1 + θ) / 4 * (1 + Real.sign (1 - α)))).congr_deriv ?_
  change Real.sign (1 - α) / Real.pi * ∫ φ in φ₀..φ₁, (g_curve φ).re = stableFormCPDF α θ 1 x₀
  rw [hre_eq, stableFormCPDF_eq_halfLine_re_integral ⟨hα.1, hα.2.le⟩ hθle one_pos (Or.inl hα1) x₀]
  have hsgn_sq : Real.sign (1 - α) * Real.sign (1 - α) = 1 := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · rw [Real.sign_of_pos (sub_pos.mpr hlt)]; norm_num
    · rw [Real.sign_of_neg (sub_neg.mpr hgt)]; norm_num
  calc Real.sign (1 - α) / Real.pi * (Real.sign (1 - α) * (∫ t in Ioi (0 : ℝ), f_char t).re)
      = (Real.sign (1 - α) * Real.sign (1 - α)) * Real.pi⁻¹ *
          (∫ t in Ioi (0 : ℝ), f_char t).re := by ring
    _ = Real.pi⁻¹ * (∫ t in Ioi (0 : ℝ), f_char t).re := by rw [hsgn_sq, one_mul]

/-! ### Shared filter limits for `zolotarevCDFPos` and Scheffé boundary extension -/

private lemma tendsto_zolotarevCDFPos_of_rpow_zero {α θ : ℝ} (hα : α ∈ Ioc 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl_pos : ∀ᶠ x in l, (0 : ℝ) < x)
    (hl_rpow : Tendsto (fun x : ℝ ↦ x ^ (α / (α - 1))) l (𝓝 0)) :
    Tendsto (fun x ↦ zolotarevCDFPos x α θ) l
      (𝓝 (1 - (1 + θ) / 4 * (1 + Real.sign (1 - α)) +
        Real.sign (1 - α) / Real.pi * (Real.pi * (1 + θ) / 2))) := by
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  have hφ_le : -Real.pi * θ / 2 ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos, (abs_le.mp hθ1).1]
  simp_rw [zolotarevCDFPos_def, intervalIntegral.integral_of_le hφ_le]
  have hint_lim : Tendsto (fun x : ℝ ↦
      ∫ φ in Ioc (-Real.pi * θ / 2) (Real.pi / 2),
        Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)))
      l (𝓝 (Real.pi * (1 + θ) / 2)) := by
    have hconst : ∫ _ in Ioc (-Real.pi * θ / 2) (Real.pi / 2), (1 : ℝ) =
        Real.pi * (1 + θ) / 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hφ_le]; ring
    rw [← hconst]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (hl_pos.mono fun x _ ↦ by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (Real.continuous_exp.continuousOn.comp
          ((continuousOn_const.mul (continuousOn_zolotarevPhaseU hα hθ)).neg)
          (mapsTo_univ _ _)).aestronglyMeasurable measurableSet_Ioo)
      (hl_pos.mono fun x hx ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact exp_neg_rpow_mul_zolotarevPhaseU_le_one hα hα1 hθ hx ⟨hφ.1.le, hφ.2⟩)
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _
    have hcomp := Real.continuous_exp.continuousAt.tendsto.comp
      ((hl_rpow.mul (tendsto_const_nhds (x := zolotarevPhaseU φ α θ))).neg)
    simpa [Function.comp_def] using hcomp
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul hint_lim)

private lemma tendsto_zolotarevCDFPos_of_rpow_atTop {α θ : ℝ} (hα : α ∈ Ioc 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl_pos : ∀ᶠ x in l, (0 : ℝ) < x)
    (hl_rpow : Tendsto (fun x : ℝ ↦ x ^ (α / (α - 1))) l atTop) :
    Tendsto (fun x ↦ zolotarevCDFPos x α θ) l
      (𝓝 (1 - (1 + θ) / 4 * (1 + Real.sign (1 - α)))) := by
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  have hφ_le : -Real.pi * θ / 2 ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos, (abs_le.mp hθ1).1]
  simp_rw [zolotarevCDFPos_def, intervalIntegral.integral_of_le hφ_le]
  have hint_lim : Tendsto (fun x : ℝ ↦
      ∫ φ in Ioc (-Real.pi * θ / 2) (Real.pi / 2),
        Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ))) l (𝓝 0) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioc (-Real.pi * θ / 2) (Real.pi / 2)))
      (F := fun x φ ↦ Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)))
      (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ (1 : ℝ)) (l := l)
      (hl_pos.mono fun x _ ↦ by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (Real.continuous_exp.continuousOn.comp
          ((continuousOn_const.mul (continuousOn_zolotarevPhaseU hα hθ)).neg)
          (mapsTo_univ _ _)).aestronglyMeasurable measurableSet_Ioo)
      (hl_pos.mono fun x hx ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact exp_neg_rpow_mul_zolotarevPhaseU_le_one hα hα1 hθ hx ⟨hφ.1.le, hφ.2⟩)
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)) (by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (hl_rpow.atTop_mul_const (zolotarevPhaseU_pos hα hα1 hθ hφ))))
    simpa using hdom
  simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hint_lim))

private lemma stableFormCCDF_eq_zolotarevCDFPos_interior {α θ x : ℝ} (hα : α ∈ Ioo 0 2)
    (hα1 : α ≠ 1) (hθ : |θ| < min 1 (2 / α - 1)) (hx : 0 < x) :
    stableFormCCDF α θ 1 x = zolotarevCDFPos x α θ := by
  have _ := isProbabilityMeasure_stableFormCMeasure ⟨hα.1, hα.2.le⟩ hθ.le one_pos
  have hlim_z : Tendsto (fun y ↦ zolotarevCDFPos y α θ) atTop (𝓝 1) := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hr : Tendsto (fun y : ℝ ↦ y ^ (α / (α - 1))) atTop (𝓝 0) := by
        have heq : α / (α - 1) = -(α / (1 - α)) := by
          have : α - 1 = -(1 - α) := by ring
          rw [this, div_neg]
        rw [heq]; exact tendsto_rpow_neg_atTop (div_pos hα.1 (sub_pos.mpr hlt))
      have h1 := tendsto_zolotarevCDFPos_of_rpow_zero ⟨hα.1, hα.2.le⟩ hα1 hθ.le
        (eventually_gt_atTop (0 : ℝ)) hr
      rw [Real.sign_of_pos (sub_pos.mpr hlt)] at h1
      refine h1.trans_eq (congrArg 𝓝 ?_); field_simp [Real.pi_ne_zero]; ring
    · have hr : Tendsto (fun y : ℝ ↦ y ^ (α / (α - 1))) atTop atTop :=
        tendsto_rpow_atTop (div_pos hα.1 (sub_pos.mpr hgt))
      have h1 := tendsto_zolotarevCDFPos_of_rpow_atTop ⟨hα.1, hα.2.le⟩ hα1 hθ.le
        (eventually_gt_atTop (0 : ℝ)) hr
      rw [Real.sign_of_neg (sub_neg.mpr hgt)] at h1
      exact h1.trans_eq (congrArg 𝓝 (by ring))
  let h : ℝ → ℝ := fun y ↦ stableFormCCDF α θ 1 y - zolotarevCDFPos y α θ
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt h 0 y := fun y hy ↦ by
    have h1 := hasDerivAt_stableFormCCDF ⟨hα.1, hα.2.le⟩ hθ.le one_pos (Or.inl hα1) y
    have h2 := hasDerivAt_zolotarevCDFPos_interior hα hα1 hθ hy
    simpa [h] using h1.fun_sub h2
  have hconst : ∀ y > x, h y = h x := fun y hy ↦ by
    have hcont : ContinuousOn h (Icc x y) := fun z hz ↦
      (hderiv z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt
    have hright : ∀ z ∈ Ico x y, HasDerivWithinAt h 0 (Ici z) z := fun z hz ↦
      (hderiv z (lt_of_lt_of_le hx hz.1)).hasDerivWithinAt
    exact constant_of_has_deriv_right_zero hcont hright y ⟨hy.le, le_rfl⟩
  have hlim_cdf : Tendsto (fun y ↦ stableFormCCDF α θ 1 y) atTop (𝓝 1) := by
    have hcdf : (fun y ↦ stableFormCCDF α θ 1 y) = ⇑(cdf (stableFormCMeasure α θ 1)) :=
      funext (stableFormCCDF_def α θ 1)
    rw [hcdf]; exact tendsto_cdf_atTop (stableFormCMeasure α θ 1)
  have hlim_const : Tendsto h atTop (𝓝 (h x)) :=
    tendsto_const_nhds.congr' (eventually_gt_atTop x |>.mono fun y hy ↦ (hconst y hy).symm)
  have hx0 : h x = 0 := tendsto_nhds_unique hlim_const (by simpa [h] using hlim_cdf.sub hlim_z)
  linarith [hx0]

private lemma radialSeq_props {α θ : ℝ} (hα : α ∈ Ioo 0 2) (hθ : |θ| ≤ min 1 (2 / α - 1)) :
    let θn : ℕ → ℝ := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) * θ
    Tendsto θn atTop (𝓝 θ) ∧ (∀ n, |θn n| ≤ |θ|) ∧ (∀ n, |θn n| < min 1 (2 / α - 1)) := by
  intro θn
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto θn atTop (𝓝 θ) := by
    simpa [θn] using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0).mul (tendsto_const_nhds (x := θ))
  have hpos : ∀ n : ℕ, 0 < 1 - ((n : ℝ) + 2)⁻¹ := fun n ↦ by
    have : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hlt1 : ∀ n : ℕ, 1 - ((n : ℝ) + 2)⁻¹ < 1 := fun n ↦ by
    linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
  have hle : ∀ n, |θn n| ≤ |θ| := fun n ↦ by
    dsimp [θn]; rw [abs_mul, abs_of_pos (hpos n)]
    exact mul_le_of_le_one_left (abs_nonneg θ) (hlt1 n).le
  have hlt : ∀ n, |θn n| < min 1 (2 / α - 1) := fun n ↦ by
    have hmin_pos : 0 < min 1 (2 / α - 1) :=
      lt_min zero_lt_one (sub_pos.mpr ((one_lt_div hα.1).mpr hα.2))
    dsimp [θn]; rw [abs_mul, abs_of_pos (hpos n)]
    rcases eq_or_ne θ 0 with rfl | hθ0
    · simpa using hmin_pos
    · exact (mul_lt_of_lt_one_left (abs_pos.mpr hθ0) (hlt1 n)).trans_le hθ
  exact ⟨hlim, hle, hlt⟩

private lemma integral_stableFormCPDF_eq_one {α θ : ℝ} (hα : α ∈ Ioc 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) :
    ∫ y : ℝ, stableFormCPDF α θ 1 y = 1 := by
  have _ := isProbabilityMeasure_stableFormCMeasure hα hθ one_pos
  have hint : Integrable (stableFormCPDF α θ 1) :=
    integrable_stableFormCPDF hα hθ one_pos (Or.inl hα1)
  have hcdf_lim : Tendsto (fun n : ℕ ↦ stableFormCCDF α θ 1 (n : ℝ)) atTop (𝓝 1) := by
    have hcdf : (fun n : ℕ ↦ stableFormCCDF α θ 1 (n : ℝ)) =
        fun n : ℕ ↦ cdf (stableFormCMeasure α θ 1) (n : ℝ) :=
      funext fun n ↦ stableFormCCDF_def α θ 1 n
    rw [hcdf]
    exact (tendsto_cdf_atTop (stableFormCMeasure α θ 1)).comp tendsto_natCast_atTop_atTop
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ y in Iic (n : ℝ), stableFormCPDF α θ 1 y) atTop
      (𝓝 (∫ y : ℝ, stableFormCPDF α θ 1 y)) := by
    simp_rw [← MeasureTheory.integral_indicator measurableSet_Iic]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖stableFormCPDF α θ 1 y‖)
      (fun n ↦ hint.aestronglyMeasurable.indicator measurableSet_Iic) hint.norm
      (fun n ↦ ae_of_all _ fun y ↦ norm_indicator_le_norm_self _ _) (ae_of_all _ fun y ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge y
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦
      (indicator_of_mem (hN.trans (Nat.cast_le.mpr hn)) _).symm)
  have heq : ∀ n : ℕ, stableFormCCDF α θ 1 (n : ℝ) =
      ∫ y in Iic (n : ℝ), stableFormCPDF α θ 1 y := fun n ↦
    stableFormCCDF_eq_integral hα hθ one_pos (Or.inl hα1) n
  simp_rw [heq] at hcdf_lim
  exact tendsto_nhds_unique hlim_int hcdf_lim

/-- Radial continuity of the standard Form ``C'' CDF in `\theta` for `\alpha \ne 1`. -/
theorem tendsto_stableFormCCDF_radial {α θ x : ℝ} (hα : α ∈ Ioo 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) :
    Tendsto (fun n : ℕ ↦ stableFormCCDF α ((1 - ((n : ℝ) + 2)⁻¹) * θ) 1 x)
      atTop (𝓝 (stableFormCCDF α θ 1 x)) := by
  let θn : ℕ → ℝ := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) * θ
  obtain ⟨hθn_lim, hθn_le, _⟩ := radialSeq_props hα hθ
  have hθn_adm : ∀ n, |θn n| ≤ min 1 (2 / α - 1) := fun n ↦ (hθn_le n).trans hθ
  have hα' : α ∈ Ioc 0 2 := ⟨hα.1, hα.2.le⟩
  let c : ℝ := Real.cos (Real.pi * α * θ / 2)
  have hc : 0 < c := cos_pi_mul_alpha_mul_theta_div_two_pos hα' hθ (Or.inl hα1)
  have hc_int : Integrable (fun t : ℝ ↦ Real.exp (-c * |t| ^ α)) := by
    have h0 : |(0 : ℝ)| ≤ min 1 (2 / α - 1) := by
      have h1 : (1 : ℝ) ≤ 2 / α := (one_le_div hα.1).mpr hα.2.le
      simp; linarith
    refine (integrable_stableFormCCharFun hα' h0 hc (Or.inl hα1)).norm.congr
      (ae_of_all _ fun t ↦ ?_)
    simp [norm_stableFormCCharFun hα.1.ne', c]
  have hpdf_lim : ∀ y : ℝ,
      Tendsto (fun n ↦ stableFormCPDF α (θn n) 1 y) atTop (𝓝 (stableFormCPDF α θ 1 y)) := by
    intro y
    simp_rw [stableFormCPDF_eq_re_integral hα' (hθn_adm _) one_pos (Or.inl hα1) y,
      stableFormCPDF_eq_re_integral hα' hθ one_pos (Or.inl hα1) y]
    refine tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp ?_)
    refine tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ Real.exp (-c * |t| ^ α))
      (fun n ↦ (integrable_cexp_mul_stableFormCCharFun hα' (hθn_adm n) one_pos (Or.inl hα1) y).1)
      hc_int (fun n ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun t ↦ ?_)
    · have hnorm1 : ‖Complex.exp (-((t : ℂ) * (y : ℂ) * Complex.I))‖ = 1 := by
        rw [show -((t : ℂ) * (y : ℂ) * Complex.I) = ((-(t * y) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm1, one_mul, norm_stableFormCCharFun hα.1.ne', Real.exp_le_exp]
      have hle_abs : |Real.pi * α * θn n / 2| ≤ |Real.pi * α * θ / 2| := by
        calc |Real.pi * α * θn n / 2|
            = |Real.pi * α / 2| * |θn n| := by
              rw [← abs_mul, show (Real.pi * α / 2) * θn n = Real.pi * α * θn n / 2 by ring]
          _ ≤ |Real.pi * α / 2| * |θ| := mul_le_mul_of_nonneg_left (hθn_le n) (abs_nonneg _)
          _ = |Real.pi * α * θ / 2| := by
              rw [← abs_mul, show (Real.pi * α / 2) * θ = Real.pi * α * θ / 2 by ring]
      have hhi : |Real.pi * α * θ / 2| ≤ Real.pi / 2 :=
        abs_pi_mul_alpha_mul_theta_div_two_le hα' hθ
      have hcos_le : c ≤ Real.cos (Real.pi * α * θn n / 2) := by
        dsimp [c]
        rw [← Real.cos_abs (Real.pi * α * θ / 2), ← Real.cos_abs (Real.pi * α * θn n / 2)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, (hle_abs.trans hhi).trans (by linarith [Real.pi_pos])⟩
          ⟨abs_nonneg _, hhi.trans (by linarith [Real.pi_pos])⟩ hle_abs
      have hpow_nn : 0 ≤ |t| ^ α := Real.rpow_nonneg (abs_nonneg t) α
      have hmul_le : c * |t| ^ α ≤ 1 * Real.cos (Real.pi * α * θn n / 2) * |t| ^ α := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right hcos_le hpow_nn
      linarith
    · simp_rw [stableFormCCharFun_def]
      refine tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp ?_)
      refine tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp ?_)
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_).neg.mul tendsto_const_nhds
      exact ((tendsto_const_nhds.mul hθn_lim).mul tendsto_const_nhds)
  have hscheffe : Tendsto (fun n ↦
      ∫ y : ℝ, ‖stableFormCPDF α (θn n) 1 y - stableFormCPDF α θ 1 y‖) atTop (𝓝 0) :=
    MeasureTheory.tendsto_integral_norm_sub_of_tendsto_integral
      (fun n ↦ integrable_stableFormCPDF hα' (hθn_adm n) one_pos (Or.inl hα1))
      (integrable_stableFormCPDF hα' hθ one_pos (Or.inl hα1))
      (fun n ↦ ae_of_all _ fun y ↦ stableFormCPDF_nonneg _ _ _ _) (ae_of_all _ hpdf_lim)
      (by
        simp_rw [integral_stableFormCPDF_eq_one hα' hα1 (hθn_adm _),
          integral_stableFormCPDF_eq_one hα' hα1 hθ]
        exact tendsto_const_nhds)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hscheffe)
  rw [stableFormCCDF_eq_integral hα' (hθn_adm n) one_pos (Or.inl hα1) x,
    stableFormCCDF_eq_integral hα' hθ one_pos (Or.inl hα1) x,
    ← integral_sub (integrable_stableFormCPDF hα' (hθn_adm n) one_pos (Or.inl hα1)).integrableOn
      (integrable_stableFormCPDF hα' hθ one_pos (Or.inl hα1)).integrableOn]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral
    ((integrable_stableFormCPDF hα' (hθn_adm n) one_pos (Or.inl hα1)).sub
      (integrable_stableFormCPDF hα' hθ one_pos (Or.inl hα1))).norm
    (ae_of_all _ fun _ ↦ norm_nonneg _))

private lemma tendsto_zolotarevCDFPos_radial {α θ x : ℝ} (hα : α ∈ Ioo 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ zolotarevCDFPos x α ((1 - ((n : ℝ) + 2)⁻¹) * θ))
      atTop (𝓝 (zolotarevCDFPos x α θ)) := by
  let θn : ℕ → ℝ := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) * θ
  obtain ⟨hθn_lim, hθn_le, _⟩ := radialSeq_props hα hθ
  have hθn_adm : ∀ n, |θn n| ≤ min 1 (2 / α - 1) := fun n ↦ (hθn_le n).trans hθ
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  have hθ2 : θ ≤ 2 / α - 1 := (abs_le.mp (hθ.trans (min_le_right _ _))).2
  have hα' : α ∈ Ioc 0 2 := ⟨hα.1, hα.2.le⟩
  have hle_dom : ∀ θ' : ℝ, |θ'| ≤ 1 → -Real.pi * θ' / 2 ≤ Real.pi / 2 := fun θ' hθ' ↦ by
    nlinarith [Real.pi_pos, (abs_le.mp hθ').1]
  have hsub_dom : ∀ θ' : ℝ, |θ'| ≤ 1 → Ioc (-Real.pi * θ' / 2) (Real.pi / 2) ⊆
      Ioc (-(Real.pi / 2)) (Real.pi / 2) := fun θ' hθ' φ hφ ↦
    ⟨by nlinarith [Real.pi_pos, (abs_le.mp hθ').2, hφ.1], hφ.2⟩
  let F : ℕ → ℝ → ℝ := fun n ↦ (Ioc (-Real.pi * θn n / 2) (Real.pi / 2)).indicator
    (fun φ ↦ Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α (θn n))))
  let G : ℝ → ℝ := (Ioc (-Real.pi * θ / 2) (Real.pi / 2)).indicator
    (fun φ ↦ Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)))
  have hI_eq : ∀ n, (∫ φ in (-Real.pi * θn n / 2)..(Real.pi / 2),
      Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α (θn n)))) =
      ∫ φ in Ioc (-(Real.pi / 2)) (Real.pi / 2), F n φ := fun n ↦ by
    rw [intervalIntegral.integral_of_le (hle_dom _ ((hθn_adm n).trans (min_le_left _ _))),
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (hsub_dom _ ((hθn_adm n).trans (min_le_left _ _)))]
  have hG_eq : (∫ φ in (-Real.pi * θ / 2)..(Real.pi / 2),
      Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ))) =
      ∫ φ in Ioc (-(Real.pi / 2)) (Real.pi / 2), G φ := by
    rw [intervalIntegral.integral_of_le (hle_dom _ hθ1), setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (hsub_dom _ hθ1)]
  have hint_lim : Tendsto (fun n ↦ ∫ φ in Ioc (-(Real.pi / 2)) (Real.pi / 2), F n φ)
      atTop (𝓝 (∫ φ in Ioc (-(Real.pi / 2)) (Real.pi / 2), G φ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
    · have hcont : ContinuousOn
          (fun φ ↦ Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α (θn n))))
          (Ioo (-Real.pi * θn n / 2) (Real.pi / 2)) :=
        Real.continuous_exp.continuousOn.comp
          ((continuousOn_const.mul (continuousOn_zolotarevPhaseU hα' (hθn_adm n))).neg)
          (mapsTo_univ _ _)
      have hae : AEStronglyMeasurable
          (fun φ ↦ Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α (θn n))))
          (volume.restrict (Ioc (-Real.pi * θn n / 2) (Real.pi / 2))) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact hcont.aestronglyMeasurable measurableSet_Ioo
      have hae_univ : AEStronglyMeasurable (F n) volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hae
      exact hae_univ.mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _
      by_cases hmem : φ ∈ Ioc (-Real.pi * θn n / 2) (Real.pi / 2)
      · dsimp [F]
        rw [indicator_of_mem hmem, abs_of_pos (Real.exp_pos _)]
        exact exp_neg_rpow_mul_zolotarevPhaseU_le_one hα' hα1 (hθn_adm n) hx ⟨hmem.1.le, hmem.2⟩
      · dsimp [F]; rw [indicator_of_notMem hmem]; norm_num
    · have hae_pt : ∀ᵐ φ ∂(volume.restrict (Ioc (-(Real.pi / 2)) (Real.pi / 2))),
          φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ φ ≠ -Real.pi * θ / 2 := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have hne : ∀ᵐ φ ∂(volume.restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))),
            φ ≠ -Real.pi * θ / 2 := ae_iff.mpr (by simp)
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with φ hφ hφ_ne
        exact ⟨hφ, hφ_ne⟩
      filter_upwards [hae_pt] with φ ⟨hφ_oo, hφ_ne⟩
      have hbd_lim : Tendsto (fun n ↦ -Real.pi * θn n / 2) atTop (𝓝 (-Real.pi * θ / 2)) :=
        ((tendsto_const_nhds (x := -Real.pi)).mul hθn_lim).div_const 2
      rcases lt_or_gt_of_ne hφ_ne with hlt | hgt
      · have hev : ∀ᶠ n in atTop, φ < -Real.pi * θn n / 2 := hbd_lim.eventually (lt_mem_nhds hlt)
        have hG0 : G φ = 0 :=
          indicator_of_notMem (fun (h : φ ∈ Ioc _ _) ↦ not_lt_of_ge h.1.le hlt) _
        rw [hG0]
        exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦
          (indicator_of_notMem (fun (h : φ ∈ Ioc _ _) ↦ not_lt_of_ge h.1.le hn) _).symm)
      · have hev : ∀ᶠ n in atTop, -Real.pi * θn n / 2 < φ := hbd_lim.eventually (gt_mem_nhds hgt)
        have hG_val : G φ = Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)) :=
          indicator_of_mem (s := Ioc (-Real.pi * θ / 2) (Real.pi / 2)) ⟨hgt, hφ_oo.2.le⟩ _
        rw [hG_val]
        have hsin_pos : 0 < Real.sin (α * (φ + Real.pi / 2 * θ)) :=
          sin_alpha_pos hα.1 hθ2 ⟨hgt, hφ_oo.2⟩
        have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ_oo
        have hU_lim : Tendsto (fun n ↦ zolotarevPhaseU φ α (θn n)) atTop
            (𝓝 (zolotarevPhaseU φ α θ)) := by
          simp_rw [zolotarevPhaseU_def]
          refine (((Tendsto.rpow_const ?_ (Or.inl (div_pos hsin_pos hcos_pos).ne')).mul
            ?_).div_const _)
          · exact (Real.continuous_sin.continuousAt.tendsto.comp
              (tendsto_const_nhds.mul (tendsto_const_nhds.add
                (tendsto_const_nhds.mul hθn_lim)))).div_const _
          · exact Real.continuous_cos.continuousAt.tendsto.comp
              (tendsto_const_nhds.sub (tendsto_const_nhds.mul hθn_lim))
        have hexp_lim : Tendsto
            (fun n ↦ Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α (θn n))))
            atTop (𝓝 (Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)))) :=
          Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds.mul hU_lim).neg)
        exact hexp_lim.congr' (hev.mono fun n hn ↦
          (indicator_of_mem (s := Ioc (-Real.pi * θn n / 2) (Real.pi / 2))
            ⟨hn, hφ_oo.2.le⟩ _).symm)
  have hI_eq' : ∀ n : ℕ,
      (∫ φ in (-Real.pi * ((1 - ((n : ℝ) + 2)⁻¹) * θ) / 2)..(Real.pi / 2),
        Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α ((1 - ((n : ℝ) + 2)⁻¹) * θ)))) =
      ∫ φ in Ioc (-(Real.pi / 2)) (Real.pi / 2), F n φ := hI_eq
  simp_rw [zolotarevCDFPos_def, hI_eq', hG_eq]
  refine (tendsto_const_nhds.sub
    (((tendsto_const_nhds.add hθn_lim).div_const 4).mul tendsto_const_nhds)).add
    (tendsto_const_nhds.mul hint_lim)

/-- **Corollary 2, Item 1**: for
`0 < \alpha \le 2`, `\alpha \ne 1`, `|\theta| \le \min(1, 2/\alpha - 1)`, and `x > 0`, the
standard Form ``C'' CDF equals Zolotarev's positive-argument integral representation
`zolotarevCDFPos x α θ`. -/
theorem stableFormCCDF_eq_zolotarevCDFPos {α θ x : ℝ} (hα : α ∈ Ioc 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hx : 0 < x) :
    stableFormCCDF α θ 1 x = zolotarevCDFPos x α θ := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα2
  · have hθ0 : θ = 0 := abs_nonpos_iff.mp (by simpa using hθ.trans (min_le_right _ _))
    subst hθ0
    exact stableFormCCDF_two_eq_zolotarevCDFPos hx
  · have hα_oo : α ∈ Ioo 0 2 := ⟨hα.1, hα2⟩
    obtain ⟨_, _, hθn_lt⟩ := radialSeq_props hα_oo hθ
    have heq : ∀ n : ℕ, stableFormCCDF α ((1 - ((n : ℝ) + 2)⁻¹) * θ) 1 x =
        zolotarevCDFPos x α ((1 - ((n : ℝ) + 2)⁻¹) * θ) := fun n ↦
      stableFormCCDF_eq_zolotarevCDFPos_interior hα_oo hα1 (hθn_lt n) hx
    have h1 := tendsto_stableFormCCDF_radial hα_oo hα1 hθ (x := x)
    have h2 := tendsto_zolotarevCDFPos_radial hα_oo hα1 hθ hx
    simp_rw [heq] at h1
    exact tendsto_nhds_unique h1 h2

/-- **Corollary 2, Item 1**: for
`0 < \alpha \le 2`, `\alpha \ne 1`, `|\theta| \le \min(1, 2/\alpha - 1)`, and `x \ne 0`, the
standard Form ``C'' CDF equals Zolotarev's two-sided integral representation
`zolotarevCDF x α θ`. -/
theorem stableFormCCDF_eq_zolotarevCDF {α θ x : ℝ} (hα : α ∈ Ioc 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hx : x ≠ 0) :
    stableFormCCDF α θ 1 x = zolotarevCDF x α θ := by
  rw [zolotarevCDF_def]
  rcases hx.lt_or_gt with hneg | hpos
  · have hθ_neg : |-θ| ≤ min 1 (2 / α - 1) := by simpa [abs_neg] using hθ
    have hinv := stableFormCCDF_neg_eq hα hθ one_pos (Or.inl hα1) (-x)
    rw [neg_neg] at hinv
    rw [hinv, stableFormCCDF_eq_zolotarevCDFPos hα hα1 hθ_neg (neg_pos.mpr hneg),
      Real.sign_of_neg hneg, abs_of_neg hneg, mul_neg_one]
    ring
  · rw [stableFormCCDF_eq_zolotarevCDFPos hα hα1 hθ hpos]
    simp [Real.sign_of_pos hpos, abs_of_pos hpos]

/-- **Corollary 2, Item 3**: throughout the full admissible parameter
domain `0 < \alpha \le 2`, `|\theta| \le \min(1, 2/\alpha - 1)`, the standard Form ``C'' CDF
at the origin equals `(1 - \theta) / 2`. -/
theorem stableFormCCDF_zero {α θ : ℝ} (hα : α ∈ Ioc 0 2) (hθ : |θ| ≤ min 1 (2 / α - 1)) :
    stableFormCCDF α θ 1 0 = (1 - θ) / 2 := by
  by_cases hα1 : α = 1
  · subst hα1
    have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
    rcases eq_or_lt_of_le hθ1 with h1 | hlt
    · rcases abs_eq zero_le_one |>.mp h1 with rfl | rfl
      · simpa using stableFormCCDF_one_one_zero
      · simpa using stableFormCCDF_one_neg_one_zero.trans (by norm_num)
    · rw [stableFormCCDF_one_eq_arctan hlt 0, zero_sub, neg_div]
      have htan : -(Real.sin (Real.pi * θ / 2) / Real.cos (Real.pi * θ / 2)) =
          Real.tan (-(Real.pi * θ / 2)) := by
        rw [Real.tan_neg, Real.tan_eq_sin_div_cos]
      have hmem : -(Real.pi * θ / 2) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        have hlt' := abs_lt.mp hlt
        constructor <;> nlinarith [Real.pi_pos]
      rw [htan, Real.arctan_tan hmem.1 hmem.2]
      field_simp [Real.pi_ne_zero]; ring
  · have hcont : Tendsto (fun x : ℝ ↦ stableFormCCDF α θ 1 x) (𝓝[>] 0)
        (𝓝 (stableFormCCDF α θ 1 0)) :=
      ((hasDerivAt_stableFormCCDF hα hθ one_pos (Or.inl hα1) 0).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hz_cont := hcont.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦
      stableFormCCDF_eq_zolotarevCDFPos hα hα1 hθ hx)
    have hz_lim : Tendsto (fun x : ℝ ↦ zolotarevCDFPos x α θ) (𝓝[>] 0) (𝓝 ((1 - θ) / 2)) := by
      rcases lt_or_gt_of_ne hα1 with hlt | hgt
      · have hr : Tendsto (fun x : ℝ ↦ x ^ (α / (α - 1))) (𝓝[>] 0) atTop :=
          tendsto_rpow_neg_nhdsGT_zero (div_neg_of_pos_of_neg hα.1 (sub_neg.mpr hlt))
        have h1 := tendsto_zolotarevCDFPos_of_rpow_atTop hα hα1 hθ self_mem_nhdsWithin hr
        rw [Real.sign_of_pos (sub_pos.mpr hlt)] at h1
        exact h1.trans_eq (congrArg 𝓝 (by ring))
      · have hr : Tendsto (fun x : ℝ ↦ x ^ (α / (α - 1))) (𝓝[>] 0) (𝓝 0) := by
          have hpos : 0 < α / (α - 1) := div_pos hα.1 (sub_pos.mpr hgt)
          have hcomp :=
            ((Real.continuous_rpow_const hpos.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa [Real.zero_rpow hpos.ne'] using hcomp
        have h1 := tendsto_zolotarevCDFPos_of_rpow_zero hα hα1 hθ self_mem_nhdsWithin hr
        rw [Real.sign_of_neg (sub_neg.mpr hgt)] at h1
        refine h1.trans_eq (congrArg 𝓝 ?_); field_simp [Real.pi_ne_zero]; ring
    exact tendsto_nhds_unique hz_cont hz_lim

end Papers.arxiv_2303_12488
