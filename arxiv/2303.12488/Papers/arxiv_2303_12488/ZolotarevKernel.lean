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

public import Papers.arxiv_2303_12488.FormC

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Zolotarev Phase Kernel and Contour Integrand for Strictly Stable Laws

This module defines Zolotarev's auxiliary phase function `U(\varphi, \alpha, \theta)`, the
positive-argument and two-sided integral-representation cumulative distribution functions
`G^{(+)}(x, \alpha, \theta)` and `G(x, \alpha, \theta)` from Appendix A (`\label{sec:IntRepr}`,
`\label{corol:SSL_cdf}` Item 1) of `arXiv:2303.12488`, and the stationary-phase steepest-descent
contour kernel `zolotarevCurve`, `cauchyIntegrandG`, and `cauchyIntegrandF`. It establishes
positivity, continuity, and interval integrability of the phase kernel, the Gaussian endpoint
`α = 2` via Craig's formula, and uniform bounds for differentiation under the integral sign.

## Main declarations

* `Papers.arxiv_2303_12488.zolotarevPhaseU`, `Papers.arxiv_2303_12488.zolotarevCDFPos`,
  `Papers.arxiv_2303_12488.zolotarevCDF`: Zolotarev's phase function `U(\varphi, \alpha, \theta)`
  and integral-representation cumulative distribution functions `G^{(+)}` and `G`.
* `Papers.arxiv_2303_12488.zolotarevPhaseU_pos`,
  `Papers.arxiv_2303_12488.zolotarevPhaseU_nonneg_of_mem_Icc`,
  `Papers.arxiv_2303_12488.exp_neg_rpow_mul_zolotarevPhaseU_le_one`,
  `Papers.arxiv_2303_12488.continuousOn_zolotarevPhaseU`,
  `Papers.arxiv_2303_12488.intervalIntegrable_exp_neg_zolotarevPhaseU`: regularity and bounds
  for the Zolotarev phase integrand.
* `Papers.arxiv_2303_12488.stableFormCCDF_two_eq_zolotarevCDFPos`: Gaussian boundary `α = 2` via
  Craig's formula.
* `Papers.arxiv_2303_12488.zolotarevLogR`, `Papers.arxiv_2303_12488.zolotarevCurve`,
  `Papers.arxiv_2303_12488.zolotarevCurveDeriv`, `Papers.arxiv_2303_12488.cauchyIntegrandG`,
  `Papers.arxiv_2303_12488.cauchyIntegrandF`: steepest-descent contour parameterization and entire
  Cauchy integrand.
* `Papers.arxiv_2303_12488.differentiable_cauchyIntegrandF`,
  `Papers.arxiv_2303_12488.exp_zolotarevLogR`,
  `Papers.arxiv_2303_12488.cauchyIntegrandG_zolotarevCurve`,
  `Papers.arxiv_2303_12488.hasDerivAt_zolotarevCurve_phi`,
  `Papers.arxiv_2303_12488.hasDerivAt_exp_neg_zolotarevPhaseU_x`,
  `Papers.arxiv_2303_12488.uniform_bound_cauchyIntegrandF`: analytic properties, derivative
  identities, and uniform bounds on compact `x`-intervals.

## Source correspondence

* `cdf_x2inf_eng.tex` (`arXiv:2303.12488v1`):
  * `\label{corol:SSL_cdf}` Item 1:
    `Papers.arxiv_2303_12488.zolotarevPhaseU`, `Papers.arxiv_2303_12488.zolotarevCDFPos`,
    `Papers.arxiv_2303_12488.zolotarevCDF`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal Interval NNReal Topology

namespace Papers.arxiv_2303_12488

/-! ### Zolotarev's integral representation definitions -/

/-- Auxiliary phase function `U(\varphi, \alpha, \theta)` in Zolotarev's integral representation. -/
def zolotarevPhaseU (φ α θ : ℝ) : ℝ :=
  (Real.sin (α * (φ + Real.pi / 2 * θ)) / Real.cos φ) ^ (α / (1 - α)) *
    Real.cos (φ * (1 - α) - Real.pi / 2 * α * θ) / Real.cos φ

/-- Definitional unfolding lemma for `zolotarevPhaseU`. -/
theorem zolotarevPhaseU_def (φ α θ : ℝ) :
    zolotarevPhaseU φ α θ =
      (Real.sin (α * (φ + Real.pi / 2 * θ)) / Real.cos φ) ^ (α / (1 - α)) *
        Real.cos (φ * (1 - α) - Real.pi / 2 * α * θ) / Real.cos φ := by
  rw [zolotarevPhaseU]

/-- Positive-argument Zolotarev integral representation `G^{(+)}(x, \alpha, \theta)`. -/
def zolotarevCDFPos (x α θ : ℝ) : ℝ :=
  1 - (1 + θ) / 4 * (1 + Real.sign (1 - α)) +
    Real.sign (1 - α) / Real.pi * ∫ φ in (-Real.pi * θ / 2)..(Real.pi / 2),
      Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ))

/-- Definitional unfolding lemma for `zolotarevCDFPos`. -/
theorem zolotarevCDFPos_def (x α θ : ℝ) :
    zolotarevCDFPos x α θ =
      1 - (1 + θ) / 4 * (1 + Real.sign (1 - α)) +
        Real.sign (1 - α) / Real.pi * ∫ φ in (-Real.pi * θ / 2)..(Real.pi / 2),
          Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)) := by
  rw [zolotarevCDFPos]

/-- Two-sided Zolotarev integral representation `G(x, \alpha, \theta)`. -/
def zolotarevCDF (x α θ : ℝ) : ℝ :=
  1 / 2 * (1 - Real.sign x) + Real.sign x * zolotarevCDFPos |x| α (θ * Real.sign x)

/-- Definitional unfolding lemma for `zolotarevCDF`. -/
theorem zolotarevCDF_def (x α θ : ℝ) :
    zolotarevCDF x α θ =
      1 / 2 * (1 - Real.sign x) + Real.sign x * zolotarevCDFPos |x| α (θ * Real.sign x) := by
  rw [zolotarevCDF]

/-! ### Phase function positivity, integrability, and the Gaussian boundary (`α = 2`) -/

private lemma phi_mem_Ioo_neg_pi_div_two_pi_div_two {θ φ : ℝ} (hθ1 : |θ| ≤ 1)
    (hφ : φ ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2)) :
    φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hθ_le : θ ≤ 1 := (abs_le.mp hθ1).2
  exact ⟨by nlinarith [Real.pi_pos, hφ.1], hφ.2⟩

private lemma cos_phi_pos_of_mem_Ioo {θ φ : ℝ} (hθ1 : |θ| ≤ 1)
    (hφ : φ ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2)) : 0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo (phi_mem_Ioo_neg_pi_div_two_pi_div_two hθ1 hφ)

private lemma sin_alpha_mul_add_mem_Ioo {α θ φ : ℝ} (hα : 0 < α)
    (hθ2 : θ ≤ 2 / α - 1) (hφ : φ ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2)) :
    α * (φ + Real.pi / 2 * θ) ∈ Ioo 0 Real.pi := by
  have h1 : 0 < φ + Real.pi / 2 * θ := by linarith [hφ.1]
  have h2 : φ + Real.pi / 2 * θ < Real.pi / 2 * (1 + θ) := by linarith [hφ.2]
  have hαθ : α * (1 + θ) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + θ ≤ 2 / α) hα.le
    rwa [mul_div_cancel₀ _ hα.ne'] at this
  refine ⟨mul_pos hα h1, ?_⟩
  calc
    α * (φ + Real.pi / 2 * θ) < α * (Real.pi / 2 * (1 + θ)) :=
      mul_lt_mul_of_pos_left h2 hα
    _ = Real.pi / 2 * (α * (1 + θ)) := by ring
    _ ≤ Real.pi / 2 * 2 := by nlinarith [Real.pi_pos]
    _ = Real.pi := by ring

private lemma sin_alpha_mul_add_pos {α θ φ : ℝ} (hα : 0 < α)
    (hθ2 : θ ≤ 2 / α - 1) (hφ : φ ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2)) :
    0 < Real.sin (α * (φ + Real.pi / 2 * θ)) := by
  have hm := sin_alpha_mul_add_mem_Ioo hα hθ2 hφ
  exact Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2

private lemma zolotarev_angle_mem_Ioo {α θ φ : ℝ} (hα : α ∈ Ioc 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hφ : φ ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2)) :
    φ * (1 - α) - Real.pi / 2 * α * θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  have hθ2 : θ ≤ 2 / α - 1 := (abs_le.mp (hθ.trans (min_le_right _ _))).2
  have hθ_ge : -1 ≤ θ := (abs_le.mp hθ1).1
  have hαθ_le : α * (1 + θ) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + θ ≤ 2 / α) hα.1.le
    rwa [mul_div_cancel₀ _ hα.1.ne'] at this
  have hαθ_nonneg : 0 ≤ α * (1 + θ) := mul_nonneg hα.1.le (by linarith)
  have hend0_lo : -(Real.pi / 2) ≤ -Real.pi * θ / 2 * (1 - α) - Real.pi / 2 * α * θ := by
    have : -Real.pi * θ / 2 * (1 - α) - Real.pi / 2 * α * θ = -(Real.pi / 2) * θ := by ring
    rw [this]
    nlinarith [Real.pi_pos, (abs_le.mp hθ1).2]
  have hend0_hi : -Real.pi * θ / 2 * (1 - α) - Real.pi / 2 * α * θ ≤ Real.pi / 2 := by
    have : -Real.pi * θ / 2 * (1 - α) - Real.pi / 2 * α * θ = -(Real.pi / 2) * θ := by ring
    rw [this]
    nlinarith [Real.pi_pos]
  have hend1_lo : -(Real.pi / 2) ≤ Real.pi / 2 * (1 - α) - Real.pi / 2 * α * θ := by
    have : Real.pi / 2 * (1 - α) - Real.pi / 2 * α * θ = Real.pi / 2 * (1 - α * (1 + θ)) := by
      ring
    rw [this]
    nlinarith [Real.pi_pos]
  have hend1_hi : Real.pi / 2 * (1 - α) - Real.pi / 2 * α * θ ≤ Real.pi / 2 := by
    have : Real.pi / 2 * (1 - α) - Real.pi / 2 * α * θ = Real.pi / 2 * (1 - α * (1 + θ)) := by
      ring
    rw [this]
    nlinarith [Real.pi_pos]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hslope : 0 < 1 - α := sub_pos.mpr hlt
    exact ⟨lt_of_le_of_lt hend0_lo (by nlinarith [hφ.1]),
      lt_of_lt_of_le (by nlinarith [hφ.2]) hend1_hi⟩
  · have hslope : 1 - α < 0 := sub_neg.mpr hgt
    exact ⟨lt_of_le_of_lt hend1_lo (by nlinarith [hφ.2]),
      lt_of_lt_of_le (by nlinarith [hφ.1]) hend0_hi⟩

/-- Positivity of Zolotarev's phase function `zolotarevPhaseU φ α θ` on the open integration
interval `(-π * θ / 2, π / 2)` for admissible parameters `α ≠ 1`. -/
theorem zolotarevPhaseU_pos {α θ φ : ℝ} (hα : α ∈ Ioc 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hφ : φ ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2)) :
    0 < zolotarevPhaseU φ α θ := by
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  have hθ2 : θ ≤ 2 / α - 1 := (abs_le.mp (hθ.trans (min_le_right _ _))).2
  have hcos : 0 < Real.cos φ := cos_phi_pos_of_mem_Ioo hθ1 hφ
  have hsin : 0 < Real.sin (α * (φ + Real.pi / 2 * θ)) := sin_alpha_mul_add_pos hα.1 hθ2 hφ
  have hcos_ang : 0 < Real.cos (φ * (1 - α) - Real.pi / 2 * α * θ) :=
    Real.cos_pos_of_mem_Ioo (zolotarev_angle_mem_Ioo hα hα1 hθ hφ)
  rw [zolotarevPhaseU_def]
  positivity

/-- Nonnegativity of `zolotarevPhaseU φ α θ` on the closed interval `[-π * θ / 2, π / 2]`. -/
theorem zolotarevPhaseU_nonneg_of_mem_Icc {α θ φ : ℝ} (hα : α ∈ Ioc 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hφ : φ ∈ Icc (-Real.pi * θ / 2) (Real.pi / 2)) :
    0 ≤ zolotarevPhaseU φ α θ := by
  rcases eq_or_lt_of_le hφ.1 with rfl | hlo
  · rw [zolotarevPhaseU_def]
    have hzero : Real.sin (α * (-Real.pi * θ / 2 + Real.pi / 2 * θ)) = 0 := by
      rw [show -Real.pi * θ / 2 + Real.pi / 2 * θ = 0 by ring, mul_zero, Real.sin_zero]
    rw [hzero, zero_div, Real.zero_rpow (div_ne_zero hα.1.ne' (sub_ne_zero.mpr hα1.symm)),
      zero_mul, zero_div]
  · rcases eq_or_lt_of_le hφ.2 with rfl | hhi
    · simp [zolotarevPhaseU_def, Real.cos_pi_div_two]
    · exact (zolotarevPhaseU_pos hα hα1 hθ ⟨hlo, hhi⟩).le

/-- Uniform upper bound `≤ 1` for the Zolotarev integrand on `[-π * θ / 2, π / 2]` when
`x > 0`. -/
theorem exp_neg_rpow_mul_zolotarevPhaseU_le_one {α θ x φ : ℝ} (hα : α ∈ Ioc 0 2)
    (hα1 : α ≠ 1) (hθ : |θ| ≤ min 1 (2 / α - 1)) (hx : 0 < x)
    (hφ : φ ∈ Icc (-Real.pi * θ / 2) (Real.pi / 2)) :
    Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (Real.rpow_pos_of_pos hx _).le
    (zolotarevPhaseU_nonneg_of_mem_Icc hα hα1 hθ hφ)

/-- Continuity of `φ ↦ zolotarevPhaseU φ α θ` on `(-π * θ / 2, π / 2)`. -/
theorem continuousOn_zolotarevPhaseU {α θ : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) :
    ContinuousOn (fun φ ↦ zolotarevPhaseU φ α θ) (Ioo (-Real.pi * θ / 2) (Real.pi / 2)) := by
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  have hθ2 : θ ≤ 2 / α - 1 := (abs_le.mp (hθ.trans (min_le_right _ _))).2
  simp_rw [funext (fun φ ↦ zolotarevPhaseU_def φ α θ)]
  refine (((ContinuousOn.rpow_const ?_ fun φ hφ ↦ Or.inl ?_).mul ?_).div ?_ ?_)
  · refine ContinuousOn.div ?_ ?_ fun φ hφ ↦ (cos_phi_pos_of_mem_Ioo hθ1 hφ).ne'
    · exact (Real.continuous_sin.comp (by fun_prop)).continuousOn
    · exact Real.continuous_cos.continuousOn
  · exact (div_pos (sin_alpha_mul_add_pos hα.1 hθ2 hφ) (cos_phi_pos_of_mem_Ioo hθ1 hφ)).ne'
  · exact (Real.continuous_cos.comp (by fun_prop)).continuousOn
  · exact Real.continuous_cos.continuousOn
  · exact fun φ hφ ↦ (cos_phi_pos_of_mem_Ioo hθ1 hφ).ne'

/-- Interval integrability of the Zolotarev integrand on `[-π * θ / 2, π / 2]` for `x > 0`
and admissible parameters `α ≠ 1`. -/
theorem intervalIntegrable_exp_neg_zolotarevPhaseU {α θ x : ℝ} (hα : α ∈ Ioc 0 2)
    (hα1 : α ≠ 1) (hθ : |θ| ≤ min 1 (2 / α - 1)) (hx : 0 < x) :
    IntervalIntegrable (fun φ ↦ Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)))
      volume (-Real.pi * θ / 2) (Real.pi / 2) := by
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  have hle : -Real.pi * θ / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, (abs_le.mp hθ1).1]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  let f : ℝ → ℝ := fun φ ↦ Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ))
  have hcont : ContinuousOn f (Ioo (-Real.pi * θ / 2) (Real.pi / 2)) :=
    Real.continuous_exp.continuousOn.comp
      ((continuousOn_const.mul (continuousOn_zolotarevPhaseU hα hθ)).neg)
      (mapsTo_univ _ _)
  have hae : AEStronglyMeasurable f (volume.restrict (Ioc (-Real.pi * θ / 2) (Real.pi / 2))) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_rpow_mul_zolotarevPhaseU_le_one hα hα1 hθ hx ⟨hφ.1.le, hφ.2⟩

private lemma zolotarevPhaseU_two_zero {φ : ℝ} (hφ : φ ∈ Ioo 0 (Real.pi / 2)) :
    zolotarevPhaseU φ 2 0 = (4 * Real.sin φ ^ 2)⁻¹ := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  rw [zolotarevPhaseU_def]
  simp only [mul_zero, add_zero, sub_zero, Real.sin_two_mul]
  have hdiv : 2 * Real.sin φ * Real.cos φ / Real.cos φ = 2 * Real.sin φ := by
    field_simp [hcos.ne']
  rw [hdiv, show (2 : ℝ) / (1 - 2) = (-2 : ℝ) by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ 2 * Real.sin φ), Real.rpow_two,
    show φ * (1 - 2) = -φ by ring, Real.cos_neg]
  field_simp [hcos.ne', hsin.ne']
  ring

private def craigIntegrand (x φ : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 / (4 * Real.sin φ ^ 2)))

private def craigDerivIntegrand (x φ : ℝ) : ℝ :=
  -(x / (2 * Real.sin φ ^ 2)) * Real.exp (-(x ^ 2 / (4 * Real.sin φ ^ 2)))

private lemma craigIntegrand_bound {a b : ℝ} (ha : 0 < a) {x φ : ℝ} (hx : x ∈ Ioo a b)
    (hφ : φ ∈ Ioo 0 (Real.pi / 2)) :
    ‖craigDerivIntegrand x φ‖ ≤ 2 * b / a ^ 2 := by
  have hsin_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  have hsin_sq : 0 < Real.sin φ ^ 2 := sq_pos_of_pos hsin_pos
  have hx_pos : 0 < x := ha.trans hx.1
  let u : ℝ := a ^ 2 / (4 * Real.sin φ ^ 2)
  have hu_pos : 0 < u := by positivity
  have hexp_u : u * Real.exp (-u) ≤ 1 := by
    have hle : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos u)).mpr hle
  have hexp_le : Real.exp (-(x ^ 2 / (4 * Real.sin φ ^ 2))) ≤ Real.exp (-u) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hx2 : a ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hx.1.le
    exact div_le_div_of_nonneg_right hx2 (by positivity)
  have hb_pos : 0 < b := hx_pos.trans hx.2
  rw [craigDerivIntegrand, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (div_nonneg hx_pos.le (by positivity)),
    abs_of_pos (Real.exp_pos _)]
  calc
    x / (2 * Real.sin φ ^ 2) * Real.exp (-(x ^ 2 / (4 * Real.sin φ ^ 2)))
      ≤ b / (2 * Real.sin φ ^ 2) * Real.exp (-u) :=
          mul_le_mul (div_le_div_of_nonneg_right hx.2.le (by positivity)) hexp_le
            (Real.exp_pos _).le (div_nonneg hb_pos.le (by positivity))
    _ = (2 * b / a ^ 2) * (u * Real.exp (-u)) := by
          dsimp [u]
          field_simp [ha.ne', hsin_sq.ne']
          ring
    _ ≤ (2 * b / a ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hexp_u (div_nonneg (by linarith) (sq_nonneg _))
    _ = 2 * b / a ^ 2 := mul_one _

private lemma integral_craigDerivIntegrand {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), craigDerivIntegrand x₀ φ =
      -(Real.sqrt Real.pi / 2) * Real.exp (-(x₀ ^ 2 / 4)) := by
  let c : ℝ := Real.sqrt Real.pi / 2 * Real.exp (-(x₀ ^ 2 / 4))
  let F : ℝ → ℝ := fun φ ↦ c * TauCeti.Real.erf (x₀ / 2 * (Real.cos φ / Real.sin φ))
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hderiv : ∀ φ ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt F (craigDerivIntegrand x₀ φ) φ := by
    intro φ hφ
    have hsin_pos : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have hsin_ne : Real.sin φ ≠ 0 := hsin_pos.ne'
    have hquot : HasDerivAt (fun φ ↦ Real.cos φ / Real.sin φ) (-(Real.sin φ ^ 2)⁻¹) φ := by
      have hdiv := (Real.hasDerivAt_cos φ).div (Real.hasDerivAt_sin φ) hsin_ne
      convert hdiv using 1
      have hpy := Real.sin_sq_add_cos_sq φ
      field_simp [hsin_ne]
      linarith
    have harg : HasDerivAt (fun φ ↦ x₀ / 2 * (Real.cos φ / Real.sin φ))
        (-(x₀ / (2 * Real.sin φ ^ 2))) φ := by
      convert hquot.const_mul (x₀ / 2) using 1
      ring
    have herf := (TauCeti.Real.hasDerivAt_erf (x₀ / 2 * (Real.cos φ / Real.sin φ))).comp φ harg
    have hF := herf.const_mul c
    dsimp only [F]
    refine hF.congr_deriv ?_
    have hexp : Real.exp (-(x₀ ^ 2 / 4)) *
        Real.exp (-(x₀ / 2 * (Real.cos φ / Real.sin φ)) ^ 2) =
        Real.exp (-(x₀ ^ 2 / (4 * Real.sin φ ^ 2))) := by
      rw [← Real.exp_add]
      congr 1
      have hpy := Real.sin_sq_add_cos_sq φ
      field_simp [hsin_ne]
      nlinarith
    dsimp only [c, craigDerivIntegrand]
    calc
      Real.sqrt Real.pi / 2 * Real.exp (-(x₀ ^ 2 / 4)) *
          (2 / Real.sqrt Real.pi * Real.exp (-(x₀ / 2 * (Real.cos φ / Real.sin φ)) ^ 2) *
            -(x₀ / (2 * Real.sin φ ^ 2)))
        = -(x₀ / (2 * Real.sin φ ^ 2)) *
            (Real.exp (-(x₀ ^ 2 / 4)) *
              Real.exp (-(x₀ / 2 * (Real.cos φ / Real.sin φ)) ^ 2)) := by
            field_simp [hpi.ne']
      _ = -(x₀ / (2 * Real.sin φ ^ 2)) * Real.exp (-(x₀ ^ 2 / (4 * Real.sin φ ^ 2))) := by
            rw [hexp]
  have hint : IntervalIntegrable (craigDerivIntegrand x₀) volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have hcont : ContinuousOn (craigDerivIntegrand x₀) (Ioc 0 (Real.pi / 2)) := by
      refine (ContinuousOn.neg (continuousOn_const.div ?_ ?_)).mul
        (Real.continuous_exp.continuousOn.comp (ContinuousOn.neg (continuousOn_const.div ?_ ?_))
          (mapsTo_univ _ _))
      · exact ((Real.continuous_sin.pow 2).const_mul 2).continuousOn
      · intro φ hφ
        have hs : 0 < Real.sin φ :=
          Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
        positivity
      · exact ((Real.continuous_sin.pow 2).const_mul 4).continuousOn
      · intro φ hφ
        have hs : 0 < Real.sin φ :=
          Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
        positivity
    have hae : AEStronglyMeasurable (craigDerivIntegrand x₀)
        (volume.restrict (Ioc 0 (Real.pi / 2))) :=
      hcont.aestronglyMeasurable measurableSet_Ioc
    refine (integrableOn_const (C := 2 * (2 * x₀) / (x₀ / 2) ^ 2)
      (hs := measure_Ioc_lt_top.ne)).mono' hae ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
    exact craigIntegrand_bound (half_pos hx₀) ⟨by linarith, by linarith⟩ hφ
  have hcos_zero : Tendsto (fun φ : ℝ ↦ Real.cos φ) (𝓝[>] 0) (𝓝 1) :=
    (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp)
  have hsin_zero : Tendsto (fun φ : ℝ ↦ Real.sin φ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Real.continuous_sin.tendsto 0).mono_left
      nhdsWithin_le_nhds |>.trans (by simp), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with φ hφ
    exact Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  have hcot_atTop : Tendsto (fun φ : ℝ ↦ x₀ / 2 * (Real.cos φ / Real.sin φ)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun φ : ℝ ↦ (Real.sin φ)⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsin_zero
    have hdiv : Tendsto (fun φ : ℝ ↦ Real.cos φ / Real.sin φ) (𝓝[>] 0) atTop := by
      simp_rw [div_eq_mul_inv]
      exact Tendsto.pos_mul_atTop zero_lt_one hcos_zero hinv
    exact Tendsto.const_mul_atTop (half_pos hx₀) hdiv
  have hFa : Tendsto F (𝓝[>] 0) (𝓝 c) := by
    simpa [F] using (TauCeti.Real.tendsto_erf_atTop.comp hcot_atTop).const_mul c
  have hFb : Tendsto F (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have hcont : ContinuousAt F (Real.pi / 2) := by
      have hsin_pi2 : Real.sin (Real.pi / 2) ≠ 0 := by simp
      refine ContinuousAt.const_mul ?_ c
      exact TauCeti.Real.continuous_erf.continuousAt.comp
        (continuousAt_const.mul (Real.continuous_cos.continuousAt.div
          Real.continuous_sin.continuousAt hsin_pi2))
    have hval : F (Real.pi / 2) = 0 := by simp [F, Real.cos_pi_div_two, TauCeti.Real.erf_zero]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by positivity) hderiv hint hFa hFb]
  simp [c]

private lemma zolotarevCDFPos_two_eq {x : ℝ} :
    zolotarevCDFPos x 2 0 =
      1 - Real.pi⁻¹ * ∫ φ in (0 : ℝ)..(Real.pi / 2), craigIntegrand x φ := by
  rw [zolotarevCDFPos_def]
  have hsgn : Real.sign (1 - (2 : ℝ)) = -1 := Real.sign_of_neg (by norm_num)
  simp only [mul_zero, zero_div, hsgn, add_neg_cancel, sub_zero,
    show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two, neg_div, one_div]
  have hint_eq : ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(x ^ 2 * zolotarevPhaseU φ 2 0)) =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), craigIntegrand x φ := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by positivity),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
    rw [zolotarevPhaseU_two_zero hφ, craigIntegrand, div_eq_mul_inv]
  rw [hint_eq]
  ring

private lemma continuousOn_craigIntegrand (x : ℝ) :
    ContinuousOn (craigIntegrand x) (Ioc 0 (Real.pi / 2)) := by
  refine Real.continuous_exp.continuousOn.comp
    (ContinuousOn.neg (continuousOn_const.div
      ((Real.continuous_sin.pow 2).const_mul 4).continuousOn ?_)) (mapsTo_univ _ _)
  intro φ hφ
  have hs : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  positivity

private lemma hasDerivAt_zolotarevCDFPos_two {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (fun x ↦ zolotarevCDFPos x 2 0) (gaussianPDFReal 0 2 x₀) x₀ := by
  simp_rw [funext (fun x ↦ zolotarevCDFPos_two_eq (x := x))]
  have hs : Ioo (x₀ / 2) (2 * x₀) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (craigIntegrand x) (volume.restrict (Ι 0 (Real.pi / 2))) :=
    Eventually.mono hs fun x _ ↦ by
      rw [uIoc_of_le (by positivity)]
      exact (continuousOn_craigIntegrand x).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (craigIntegrand x₀) volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have hmeas : AEStronglyMeasurable (craigIntegrand x₀)
        (volume.restrict (Ioc 0 (Real.pi / 2))) :=
      (continuousOn_craigIntegrand x₀).aestronglyMeasurable measurableSet_Ioc
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _
    rw [craigIntegrand, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hF'_meas :
      AEStronglyMeasurable (craigDerivIntegrand x₀) (volume.restrict (Ι 0 (Real.pi / 2))) := by
    rw [uIoc_of_le (by positivity)]
    have hcont : ContinuousOn (craigDerivIntegrand x₀) (Ioc 0 (Real.pi / 2)) := by
      refine (ContinuousOn.neg (continuousOn_const.div ?_ ?_)).mul
        (Real.continuous_exp.continuousOn.comp (ContinuousOn.neg (continuousOn_const.div ?_ ?_))
          (mapsTo_univ _ _))
      · exact ((Real.continuous_sin.pow 2).const_mul 2).continuousOn
      · intro φ hφ
        have hsin : 0 < Real.sin φ :=
          Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
        positivity
      · exact ((Real.continuous_sin.pow 2).const_mul 4).continuousOn
      · intro φ hφ
        have hsin : 0 < Real.sin φ :=
          Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
        positivity
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hae_ne : ∀ᵐ φ ∂volume, φ ≠ Real.pi / 2 := ae_iff.mpr (by simp)
  have h_bound : ∀ᵐ φ ∂volume, φ ∈ Ι 0 (Real.pi / 2) →
      ∀ x ∈ Ioo (x₀ / 2) (2 * x₀), ‖craigDerivIntegrand x φ‖ ≤ 2 * (2 * x₀) / (x₀ / 2) ^ 2 := by
    filter_upwards [hae_ne] with φ hne hmem x hx
    rw [uIoc_of_le (by positivity)] at hmem
    exact craigIntegrand_bound (half_pos hx₀) hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
  have h_diff : ∀ᵐ φ ∂volume, φ ∈ Ι 0 (Real.pi / 2) →
      ∀ x ∈ Ioo (x₀ / 2) (2 * x₀), HasDerivAt (fun x ↦ craigIntegrand x φ)
        (craigDerivIntegrand x φ) x := by
    filter_upwards [hae_ne] with φ _ _ x _
    have hpow : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / (4 * Real.sin φ ^ 2)))
        (-(x / (2 * Real.sin φ ^ 2))) x := by
      have hsq := ((hasDerivAt_id' x).pow 2).div_const (4 * Real.sin φ ^ 2) |>.neg
      convert hsq using 1
      ring
    exact hpow.exp.congr_deriv (mul_comm _ _)
  have hderiv_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  rw [integral_craigDerivIntegrand hx₀] at hderiv_int
  have h1 := ((hderiv_int.const_mul Real.pi⁻¹).const_sub 1)
  refine h1.congr_deriv ?_
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_ofNat, sub_zero, show (2 : ℝ) * Real.pi * 2 = 4 * Real.pi by ring,
    show -(x₀ ^ 2) / (2 * 2) = -(x₀ ^ 2 / 4) by ring]
  have hsqrt4 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hsqrt4]
  field_simp [Real.pi_ne_zero, hsqrt_pi_ne]
  exact Real.sq_sqrt Real.pi_pos.le

private lemma tendsto_zolotarevCDFPos_two_atTop :
    Tendsto (fun x ↦ zolotarevCDFPos x 2 0) atTop (𝓝 1) := by
  simp_rw [funext (fun x ↦ zolotarevCDFPos_two_eq (x := x)),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  have hlim : Tendsto (fun x : ℝ ↦ ∫ φ in Ioc (0 : ℝ) (Real.pi / 2), craigIntegrand x φ)
      atTop (𝓝 0) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioc (0 : ℝ) (Real.pi / 2)))
      (F := craigIntegrand) (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ (1 : ℝ))
      (l := atTop)
      (Eventually.of_forall fun x ↦
        (continuousOn_craigIntegrand x).aestronglyMeasurable measurableSet_Ioc)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun φ ↦ by
        rw [craigIntegrand, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
          neg_nonpos]
        positivity)
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
        have hsin : 0 < Real.sin φ :=
          Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
        have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
          tendsto_pow_atTop two_ne_zero
        have hneg : Tendsto (fun x : ℝ ↦ -(x ^ 2 / (4 * Real.sin φ ^ 2))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const (by positivity))
        exact Real.tendsto_exp_atBot.comp hneg)
    simpa using hdom
  simpa using tendsto_const_nhds.sub (hlim.const_mul Real.pi⁻¹)

private lemma eq_of_hasDerivAt_eq_of_tendsto_atTop {f g f' : ℝ → ℝ}
    (hf : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (f' x) x)
    (hlimf : Tendsto f atTop (𝓝 1)) (hlimg : Tendsto g atTop (𝓝 1))
    {x : ℝ} (hx : 0 < x) : f x = g x := by
  let h : ℝ → ℝ := fun y ↦ f y - g y
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt h 0 y := by
    intro y hy
    simpa [h] using (hf y hy).fun_sub (hg y hy)
  have hconst : ∀ y > x, h y = h x := by
    intro y hy
    have hcont : ContinuousOn h (Icc x y) := fun z hz ↦
      (hderiv z (lt_of_lt_of_le hx hz.1)).continuousAt.continuousWithinAt
    have hright : ∀ z ∈ Ico x y, HasDerivWithinAt h 0 (Ici z) z := fun z hz ↦
      (hderiv z (lt_of_lt_of_le hx hz.1)).hasDerivWithinAt
    exact constant_of_has_deriv_right_zero hcont hright y ⟨hy.le, le_rfl⟩
  have hlim : Tendsto h atTop (𝓝 0) := by
    simpa [h] using hlimf.sub hlimg
  have hlim_const : Tendsto h atTop (𝓝 (h x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop x] with y hy
    exact (hconst y hy).symm
  have hx0 : h x = 0 := tendsto_nhds_unique hlim_const hlim
  linarith [hx0]

/-- Gaussian boundary specialization (`α = 2`, `θ = 0`) of Zolotarev's integral representation
via Craig's formula, for `x > 0`. -/
theorem stableFormCCDF_two_eq_zolotarevCDFPos {x : ℝ} (hx : 0 < x) :
    stableFormCCDF 2 0 1 x = zolotarevCDFPos x 2 0 := by
  have hcdf_eq : ∀ y : ℝ, stableFormCCDF 2 0 1 y = cdf (gaussianReal 0 2) y := fun y ↦ by
    rw [stableFormCCDF_def, stableFormCMeasure_two one_pos]
    simp
  rw [hcdf_eq x]
  exact (eq_of_hasDerivAt_eq_of_tendsto_atTop
    (fun y hy ↦ hasDerivAt_zolotarevCDFPos_two hy)
    (fun y _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 (by norm_num : (2 : ℝ≥0) ≠ 0) y)
    tendsto_zolotarevCDFPos_two_atTop (tendsto_cdf_atTop (gaussianReal 0 2)) hx).symm

/-! ### Steepest-descent contour kernel and uniform bounds -/

/-- Logarithmic radius coordinate `log r(φ)` of the steepest-descent contour. -/
def zolotarevLogR (x α θ φ : ℝ) : ℝ :=
  (1 - α)⁻¹ * (Real.log (Real.sin (α * (φ + Real.pi / 2 * θ))) -
    Real.log (Real.cos φ) - Real.log x)

/-- Definitional unfolding lemma for `zolotarevLogR`. -/
theorem zolotarevLogR_def (x α θ φ : ℝ) :
    zolotarevLogR x α θ φ =
      (1 - α)⁻¹ * (Real.log (Real.sin (α * (φ + Real.pi / 2 * θ))) -
        Real.log (Real.cos φ) - Real.log x) := by
  rw [zolotarevLogR]

/-- Steepest-descent contour parameterization `w(φ) = zolotarevLogR x α θ φ - i φ`. -/
def zolotarevCurve (x α θ φ : ℝ) : ℂ :=
  (zolotarevLogR x α θ φ : ℂ) - (φ : ℂ) * Complex.I

/-- Definitional unfolding lemma for `zolotarevCurve`. -/
theorem zolotarevCurve_def (x α θ φ : ℝ) :
    zolotarevCurve x α θ φ = (zolotarevLogR x α θ φ : ℂ) - (φ : ℂ) * Complex.I := by
  rw [zolotarevCurve]

/-- Derivative of `zolotarevCurve x α θ` with respect to `φ`. -/
def zolotarevCurveDeriv (α θ φ : ℝ) : ℂ :=
  (((1 - α)⁻¹ * (α * Real.cos (α * (φ + Real.pi / 2 * θ)) /
    Real.sin (α * (φ + Real.pi / 2 * θ)) + Real.sin φ / Real.cos φ) : ℝ) : ℂ) - Complex.I

/-- Definitional unfolding lemma for `zolotarevCurveDeriv`. -/
theorem zolotarevCurveDeriv_def (α θ φ : ℝ) :
    zolotarevCurveDeriv α θ φ =
      (((1 - α)⁻¹ * (α * Real.cos (α * (φ + Real.pi / 2 * θ)) /
        Real.sin (α * (φ + Real.pi / 2 * θ)) + Real.sin φ / Real.cos φ) : ℝ) : ℂ) -
      Complex.I := by
  rw [zolotarevCurveDeriv]

/-- Entire kernel `G(w) = exp(-i x exp(w) - exp(α w - i π α θ / 2))` evaluated on the
steepest-descent contour. -/
def cauchyIntegrandG (x α θ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (x : ℂ) * Complex.exp w -
    Complex.exp ((α : ℂ) * w - ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I))

/-- Definitional unfolding lemma for `cauchyIntegrandG`. -/
theorem cauchyIntegrandG_def (x α θ : ℝ) (w : ℂ) :
    cauchyIntegrandG x α θ w =
      Complex.exp (-Complex.I * (x : ℂ) * Complex.exp w -
        Complex.exp ((α : ℂ) * w - ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I)) := by
  rw [cauchyIntegrandG]

/-- Entire integrand `F(w) = exp(w) * G(w)` used for Cauchy's theorem between the real axis
and `zolotarevCurve`. -/
def cauchyIntegrandF (x α θ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp w * cauchyIntegrandG x α θ w

/-- Definitional unfolding lemma for `cauchyIntegrandF`. -/
theorem cauchyIntegrandF_def (x α θ : ℝ) (w : ℂ) :
    cauchyIntegrandF x α θ w = Complex.exp w * cauchyIntegrandG x α θ w := by
  rw [cauchyIntegrandF]

private lemma differentiable_cauchyIntegrandG (x α θ : ℝ) :
    Differentiable ℂ (cauchyIntegrandG x α θ) := by
  unfold cauchyIntegrandG
  fun_prop

/-- Entire complex differentiability of `cauchyIntegrandF x α θ`. -/
theorem differentiable_cauchyIntegrandF (x α θ : ℝ) :
    Differentiable ℂ (cauchyIntegrandF x α θ) := by
  unfold cauchyIntegrandF cauchyIntegrandG
  fun_prop

/-- Exponential of the logarithmic radius coordinate `zolotarevLogR`. -/
theorem exp_zolotarevLogR {x α θ φ : ℝ} (hx : 0 < x)
    (hsin : 0 < Real.sin (α * (φ + Real.pi / 2 * θ))) (hcos : 0 < Real.cos φ) :
    Real.exp (zolotarevLogR x α θ φ) =
      (Real.sin (α * (φ + Real.pi / 2 * θ)) / (x * Real.cos φ)) ^ (1 - α)⁻¹ := by
  rw [zolotarevLogR, ← Real.log_div hsin.ne' hcos.ne',
    ← Real.log_div (div_pos hsin hcos).ne' hx.ne', div_div, mul_comm (Real.cos φ) x,
    mul_comm (1 - α)⁻¹, ← Real.rpow_def_of_pos (div_pos hsin (mul_pos hx hcos))]

/-- Derivative of `φ ↦ zolotarevCurve x α θ φ` when `sin(α(φ + π θ / 2)) > 0` and `cos φ > 0`. -/
theorem hasDerivAt_zolotarevCurve_phi {x α θ φ : ℝ}
    (hsin : 0 < Real.sin (α * (φ + Real.pi / 2 * θ))) (hcos : 0 < Real.cos φ) :
    HasDerivAt (fun t ↦ zolotarevCurve x α θ t) (zolotarevCurveDeriv α θ φ) φ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.sin (α * (t + Real.pi / 2 * θ))))
      (α * Real.cos (α * (φ + Real.pi / 2 * θ)) / Real.sin (α * (φ + Real.pi / 2 * θ))) φ := by
    have harg : HasDerivAt (fun t : ℝ ↦ α * (t + Real.pi / 2 * θ)) α φ := by
      simpa using ((hasDerivAt_id' φ).add_const (Real.pi / 2 * θ)).const_mul α
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.sin (α * (t + Real.pi / 2 * θ)))
        (Real.cos (α * (φ + Real.pi / 2 * θ)) * α) φ :=
      (Real.hasDerivAt_sin _).comp φ harg
    exact (hcomp.log hsin.ne').congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.cos t)) (-(Real.sin φ / Real.cos φ)) φ :=
    ((Real.hasDerivAt_cos φ).log hcos.ne').congr_deriv (by ring)
  have hlog : HasDerivAt (fun t : ℝ ↦ zolotarevLogR x α θ t)
      ((1 - α)⁻¹ * (α * Real.cos (α * (φ + Real.pi / 2 * θ)) /
        Real.sin (α * (φ + Real.pi / 2 * θ)) + Real.sin φ / Real.cos φ)) φ := by
    change HasDerivAt (fun t : ℝ ↦ (1 - α)⁻¹ *
      (Real.log (Real.sin (α * (t + Real.pi / 2 * θ))) - Real.log (Real.cos t) - Real.log x))
      _ φ
    exact (((h1.fun_sub h2).sub_const (Real.log x)).const_mul (1 - α)⁻¹).congr_deriv (by ring)
  have hc : HasDerivAt (fun t : ℝ ↦ (zolotarevLogR x α θ t : ℂ)) _ φ := hlog.ofReal_comp
  have him : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I φ := by
    simpa using (hasDerivAt_id' φ).ofReal_comp.mul_const Complex.I
  exact hc.fun_sub him

private lemma hasDerivAt_zolotarevCurve_x {x α θ φ : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ zolotarevCurve t α θ φ) (((α - 1)⁻¹ * x⁻¹ : ℝ) : ℂ) x := by
  have hlog : HasDerivAt (fun t : ℝ ↦ zolotarevLogR t α θ φ) ((α - 1)⁻¹ * x⁻¹) x := by
    change HasDerivAt (fun t : ℝ ↦ (1 - α)⁻¹ *
      (Real.log (Real.sin (α * (φ + Real.pi / 2 * θ))) - Real.log (Real.cos φ) - Real.log t))
      _ x
    have h := ((Real.hasDerivAt_log hx.ne').const_sub
      (Real.log (Real.sin (α * (φ + Real.pi / 2 * θ))) - Real.log (Real.cos φ))).const_mul
        (1 - α)⁻¹
    refine h.congr_deriv ?_
    have h1α : -(1 - α)⁻¹ = (α - 1)⁻¹ := by
      rw [← inv_neg]
      congr 1
      ring
    rw [← h1α]
    ring
  have hc := hlog.ofReal_comp.sub_const ((φ : ℂ) * Complex.I)
  simpa [zolotarevCurve] using hc

/-- Evaluation of `cauchyIntegrandG` along `zolotarevCurve`, canceling the imaginary part of the
exponent and yielding Zolotarev's real exponential kernel. -/
theorem cauchyIntegrandG_zolotarevCurve {α θ x φ : ℝ} (hα : α ∈ Ioc 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hx : 0 < x)
    (hφ : φ ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2)) :
    cauchyIntegrandG x α θ (zolotarevCurve x α θ φ) =
      ((Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)) : ℝ) : ℂ) := by
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  have hθ2 : θ ≤ 2 / α - 1 := (abs_le.mp (hθ.trans (min_le_right _ _))).2
  have hcos : 0 < Real.cos φ := cos_phi_pos_of_mem_Ioo hθ1 hφ
  have hsin : 0 < Real.sin (α * (φ + Real.pi / 2 * θ)) := sin_alpha_mul_add_pos hα.1 hθ2 hφ
  let r : ℝ := Real.exp (zolotarevLogR x α θ φ)
  have hr_pos : 0 < r := Real.exp_pos _
  let S : ℝ := Real.sin (α * (φ + Real.pi / 2 * θ)) / Real.cos φ
  have hS_pos : 0 < S := div_pos hsin hcos
  have hr_eq : r = (S / x) ^ (1 - α)⁻¹ := by
    dsimp [r, S]
    rw [exp_zolotarevLogR hx hsin hcos, div_div, mul_comm x (Real.cos φ)]
  have hr_pow : r ^ (1 - α) = S / x := by
    rw [hr_eq, Real.rpow_inv_rpow (div_pos hS_pos hx).le (sub_ne_zero.mpr hα1.symm)]
  have hxr_eq : x * r = r ^ α * S := by
    have hsub : r ^ (1 - α) = r / r ^ α := by
      simpa [Real.rpow_one] using Real.rpow_sub hr_pos 1 α
    rw [hr_pow] at hsub
    have hrα_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr_pos _
    field_simp [hx.ne', hrα_pos.ne'] at hsub ⊢
    linarith
  have hrα_eq : r ^ α = x ^ (α / (α - 1)) * S ^ (α / (1 - α)) := by
    rw [hr_eq, ← Real.rpow_mul (div_pos hS_pos hx).le, Real.div_rpow hS_pos.le hx.le,
      show (1 - α)⁻¹ * α = α / (1 - α) by ring, div_eq_mul_inv,
      ← Real.rpow_neg hx.le, show -(α / (1 - α)) = α / (α - 1) by
        have : 1 - α = -(α - 1) := by ring
        rw [this, div_neg, neg_neg], mul_comm]
  let psi : ℝ := α * (φ + Real.pi / 2 * θ)
  have hre : -x * r * Real.sin φ - r ^ α * Real.cos psi =
      -(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ) := by
    have hcos_sub : Real.sin psi * Real.sin φ + Real.cos psi * Real.cos φ =
        Real.cos (φ * (1 - α) - Real.pi / 2 * α * θ) := by
      have heq : φ - psi = φ * (1 - α) - Real.pi / 2 * α * θ := by dsimp [psi]; ring
      rw [← heq, Real.cos_sub]
      ring
    have hxr_cos : x * r = r ^ α * Real.sin psi / Real.cos φ := by
      rw [hxr_eq]
      dsimp [S, psi]
      ring
    rw [zolotarevPhaseU_def]
    calc
      -x * r * Real.sin φ - r ^ α * Real.cos psi
        = -(x * r * Real.sin φ + r ^ α * Real.cos psi) := by ring
      _ = -(r ^ α * Real.sin psi / Real.cos φ * Real.sin φ + r ^ α * Real.cos psi) := by
            rw [← hxr_cos]
      _ = -(r ^ α * (Real.sin psi * Real.sin φ + Real.cos psi * Real.cos φ) / Real.cos φ) := by
            field_simp [hcos.ne']
      _ = -(r ^ α * Real.cos (φ * (1 - α) - Real.pi / 2 * α * θ) / Real.cos φ) := by
            rw [hcos_sub]
      _ = -(x ^ (α / (α - 1)) * (S ^ (α / (1 - α)) *
            Real.cos (φ * (1 - α) - Real.pi / 2 * α * θ) / Real.cos φ)) := by
            rw [hrα_eq]
            ring
  have him : -x * r * Real.cos φ + r ^ α * Real.sin psi = 0 := by
    have : x * r * Real.cos φ = r ^ α * Real.sin psi := by
      rw [hxr_eq]
      dsimp [S, psi]
      field_simp [hcos.ne']
    linarith
  have hexp_w : Complex.exp (zolotarevCurve x α θ φ) =
      (r : ℂ) * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I) := by
    rw [zolotarevCurve, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp,
      show -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    simp only [r, Complex.ofReal_neg]
    ring
  have hexp_αw : Complex.exp ((α : ℂ) * zolotarevCurve x α θ φ -
      ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I) =
      ((r ^ α : ℝ) : ℂ) * ((Real.cos psi : ℂ) - (Real.sin psi : ℂ) * Complex.I) := by
    have hsplit : (α : ℂ) * zolotarevCurve x α θ φ -
        ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I =
        ((α * zolotarevLogR x α θ φ : ℝ) : ℂ) + ((-psi : ℝ) : ℂ) * Complex.I := by
      rw [zolotarevCurve]
      dsimp [psi]
      push_cast
      ring
    have hrα_exp : Real.exp (α * zolotarevLogR x α θ φ) = r ^ α := by
      dsimp [r]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hrα_exp]
    push_cast
    ring
  rw [cauchyIntegrandG, hexp_w, hexp_αw]
  conv_rhs => rw [Complex.ofReal_exp]
  congr 1
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.neg_im]
    linarith [hre]
  · simp only [Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.I_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.I_re, Complex.sub_re, Complex.mul_re, Complex.neg_re]
    linarith [him]

/-- Derivative with respect to `x > 0` of `t ↦ exp(-t^(α/(α-1)) * U(φ, α, θ))`, matching the
real part of `cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ`. -/
theorem hasDerivAt_exp_neg_zolotarevPhaseU_x {α θ φ : ℝ} (hα : α ∈ Ioc 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hφ : φ ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)))
      ((cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ).re) x := by
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  have hθ2 : θ ≤ 2 / α - 1 := (abs_le.mp (hθ.trans (min_le_right _ _))).2
  have hcos : 0 < Real.cos φ := cos_phi_pos_of_mem_Ioo hθ1 hφ
  have hsin : 0 < Real.sin (α * (φ + Real.pi / 2 * θ)) := sin_alpha_mul_add_pos hα.1 hθ2 hφ
  let Gw : ℂ → ℂ := fun w ↦
    (-Complex.I * (x : ℂ) * Complex.exp w -
      (α : ℂ) * Complex.exp ((α : ℂ) * w - ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I)) *
      cauchyIntegrandG x α θ w
  have hGw_deriv : ∀ w : ℂ, HasDerivAt (cauchyIntegrandG x α θ) (Gw w) w := by
    intro w
    have h1 : HasDerivAt (fun z : ℂ ↦ -Complex.I * (x : ℂ) * Complex.exp z)
        (-Complex.I * (x : ℂ) * Complex.exp w) w :=
      (Complex.hasDerivAt_exp w).const_mul (-Complex.I * (x : ℂ))
    have h2 : HasDerivAt (fun z : ℂ ↦
        Complex.exp ((α : ℂ) * z - ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I))
        ((α : ℂ) * Complex.exp ((α : ℂ) * w - ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I)) w := by
      have harg : HasDerivAt (fun z : ℂ ↦
          (α : ℂ) * z - ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I) (α : ℂ) w := by
        simpa using ((hasDerivAt_id' w).const_mul (α : ℂ)).sub_const
          (((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I)
      exact ((Complex.hasDerivAt_exp _).comp w harg).congr_deriv (mul_comm _ _)
    exact ((h1.fun_sub h2).cexp).congr_deriv (by dsimp [Gw, cauchyIntegrandG]; ring)
  have hphi_deriv : HasDerivAt (fun t : ℝ ↦ cauchyIntegrandG x α θ (zolotarevCurve x α θ t))
      (Gw (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ) φ :=
    ((hGw_deriv (zolotarevCurve x α θ φ)).scomp φ
      (hasDerivAt_zolotarevCurve_phi hsin hcos)).congr_deriv (mul_comm _ _)
  have him_zero : (Gw (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ).im = 0 := by
    have him_eq : ∀ t ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2),
        (cauchyIntegrandG x α θ (zolotarevCurve x α θ t)).im = 0 := by
      intro t ht
      rw [cauchyIntegrandG_zolotarevCurve hα hα1 hθ hx ht, Complex.ofReal_im]
    have h0 : HasDerivAt (fun t : ℝ ↦ (cauchyIntegrandG x α θ (zolotarevCurve x α θ t)).im)
        0 φ := by
      refine (hasDerivAt_const φ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with t ht
      exact him_eq t ht
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt φ hphi_deriv
    exact h1.unique h0
  have hx_deriv : HasDerivAt (fun t : ℝ ↦ cauchyIntegrandG t α θ (zolotarevCurve t α θ φ))
      (-Complex.I * cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) +
        Gw (zolotarevCurve x α θ φ) * (((α - 1)⁻¹ * x⁻¹ : ℝ) : ℂ)) x := by
    have hcw := hasDerivAt_zolotarevCurve_x (α := α) (θ := θ) (φ := φ) hx
    have hcexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (zolotarevCurve t α θ φ))
        (Complex.exp (zolotarevCurve x α θ φ) * (((α - 1)⁻¹ * x⁻¹ : ℝ) : ℂ)) x :=
      ((Complex.hasDerivAt_exp _).scomp x hcw).congr_deriv (mul_comm _ _)
    have ht_c : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
      simpa using (hasDerivAt_id' x).ofReal_comp
    have hterm1 :
        HasDerivAt (fun t : ℝ ↦ -Complex.I * (t : ℂ) * Complex.exp (zolotarevCurve t α θ φ))
        ((-Complex.I * 1) * Complex.exp (zolotarevCurve x α θ φ) +
          (-Complex.I * (x : ℂ)) * (Complex.exp (zolotarevCurve x α θ φ) *
            (((α - 1)⁻¹ * x⁻¹ : ℝ) : ℂ))) x :=
      (ht_c.const_mul (-Complex.I)).mul hcexp
    have harg2 : HasDerivAt (fun t : ℝ ↦ (α : ℂ) * zolotarevCurve t α θ φ -
        ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I)
        ((α : ℂ) * (((α - 1)⁻¹ * x⁻¹ : ℝ) : ℂ)) x :=
      (hcw.const_mul (α : ℂ)).sub_const _
    have hterm2 : HasDerivAt (fun t : ℝ ↦
        Complex.exp ((α : ℂ) * zolotarevCurve t α θ φ -
          ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I))
        (Complex.exp ((α : ℂ) * zolotarevCurve x α θ φ -
          ((Real.pi * α * θ / 2 : ℝ) : ℂ) * Complex.I) *
          ((α : ℂ) * (((α - 1)⁻¹ * x⁻¹ : ℝ) : ℂ))) x :=
      ((Complex.hasDerivAt_exp _).scomp x harg2).congr_deriv (mul_comm _ _)
    have hG := (hterm1.fun_sub hterm2).cexp
    refine hG.congr_deriv ?_
    dsimp only [Gw, cauchyIntegrandF, cauchyIntegrandG]
    ring
  have him_deriv : HasDerivAt
      (fun t : ℝ ↦ -(cauchyIntegrandG t α θ (zolotarevCurve t α θ φ) *
        zolotarevCurveDeriv α θ φ).im)
      ((cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ).re) x := by
    have hmul := hx_deriv.mul_const (zolotarevCurveDeriv α θ φ)
    have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hmul).neg
    refine him.congr_deriv ?_
    change -((-Complex.I * cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) +
      Gw (zolotarevCurve x α θ φ) * (((α - 1)⁻¹ * x⁻¹ : ℝ) : ℂ)) *
      zolotarevCurveDeriv α θ φ).im =
      (cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ).re
    have hsplit : (-Complex.I * cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) +
        Gw (zolotarevCurve x α θ φ) * (((α - 1)⁻¹ * x⁻¹ : ℝ) : ℂ)) *
        zolotarevCurveDeriv α θ φ =
        -Complex.I * (cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) *
          zolotarevCurveDeriv α θ φ) +
        (((α - 1)⁻¹ * x⁻¹ : ℝ) : ℂ) *
          (Gw (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ) := by
      ring
    rw [hsplit]
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, him_zero]
    ring
  refine him_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [cauchyIntegrandG_zolotarevCurve hα hα1 hθ ht hφ]
  dsimp only [zolotarevCurveDeriv]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.I_im,
    zero_mul, add_zero]
  ring

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos u)).mpr (by linarith [Real.add_one_le_exp u])

private lemma sq_mul_exp_neg_le_two {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * Real.exp (-u) ≤ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hu 3
  have hle : u ^ 2 / 2 ≤ Real.exp u := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos u)).mpr (by linarith)

private lemma exists_interior_trig_lower_bounds {α θ : ℝ} (hα : α ∈ Ioo 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| < min 1 (2 / α - 1)) :
    ∃ c_cos > 0, ∃ c_sin > 0, ∃ c_ang > 0,
      (∀ φ ∈ Icc (-Real.pi * θ / 2) ((-Real.pi * θ / 2 + Real.pi / 2) / 2), c_cos ≤ Real.cos φ) ∧
      (∀ φ ∈ Icc ((-Real.pi * θ / 2 + Real.pi / 2) / 2) (Real.pi / 2),
        c_sin ≤ Real.sin (α * (φ + Real.pi / 2 * θ))) ∧
      (∀ φ ∈ Icc (-Real.pi * θ / 2) (Real.pi / 2),
        c_ang ≤ Real.cos (φ * (1 - α) - Real.pi / 2 * α * θ)) := by
  have hθ1 : |θ| < 1 := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθ2 : |θ| < 2 / α - 1 := lt_of_lt_of_le hθ (min_le_right _ _)
  let φ₀ : ℝ := -Real.pi * θ / 2
  let φ₁ : ℝ := Real.pi / 2
  let φₘ : ℝ := (φ₀ + φ₁) / 2
  have hφ_lt : φ₀ < φ₁ := by dsimp [φ₀, φ₁]; nlinarith [Real.pi_pos, (abs_lt.mp hθ1).1]
  have hφ₀_gt : -(Real.pi / 2) < φ₀ := by dsimp [φ₀]; nlinarith [Real.pi_pos, (abs_lt.mp hθ1).2]
  have hφₘ_lt : φₘ < φ₁ := by dsimp [φₘ]; linarith
  have hφₘ_gt : φ₀ < φₘ := by dsimp [φₘ]; linarith
  obtain ⟨m₁, hm₁_mem, hm₁_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hφₘ_gt.le) Real.continuous_cos.continuousOn
  have hc_cos : 0 < Real.cos m₁ := Real.cos_pos_of_mem_Ioo
    ⟨lt_of_lt_of_le hφ₀_gt hm₁_mem.1, lt_of_le_of_lt hm₁_mem.2 hφₘ_lt⟩
  obtain ⟨m₂, hm₂_mem, hm₂_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hφₘ_lt.le)
    (Real.continuous_sin.comp ((continuous_id.add continuous_const).const_mul α)).continuousOn
  have hm₂_arg : α * (m₂ + Real.pi / 2 * θ) ∈ Ioo 0 Real.pi := by
    have h1 : 0 < m₂ + Real.pi / 2 * θ := by
      have : φ₀ < m₂ := lt_of_lt_of_le hφₘ_gt hm₂_mem.1; dsimp [φ₀] at this; linarith
    have h2 : m₂ + Real.pi / 2 * θ ≤ Real.pi / 2 * (1 + θ) := by
      have : m₂ ≤ φ₁ := hm₂_mem.2; dsimp [φ₁] at this; linarith
    have hαθ : α * (1 + θ) < 2 := by
      have hle := mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp hθ2).2] : 1 + θ < 2 / α) hα.1
      rwa [mul_div_cancel₀ _ hα.1.ne'] at hle
    refine ⟨mul_pos hα.1 h1, ?_⟩
    calc α * (m₂ + Real.pi / 2 * θ) ≤ α * (Real.pi / 2 * (1 + θ)) :=
          mul_le_mul_of_nonneg_left h2 hα.1.le
      _ = Real.pi / 2 * (α * (1 + θ)) := by ring
      _ < Real.pi / 2 * 2 := by nlinarith [Real.pi_pos]
      _ = Real.pi := by ring
  have hc_sin : 0 < Real.sin (α * (m₂ + Real.pi / 2 * θ)) :=
    Real.sin_pos_of_pos_of_lt_pi hm₂_arg.1 hm₂_arg.2
  obtain ⟨m₃, hm₃_mem, hm₃_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hφ_lt.le)
    (Real.continuous_cos.comp
      ((continuous_id.mul continuous_const).sub continuous_const)).continuousOn
  have hm₃_arg : m₃ * (1 - α) - Real.pi / 2 * α * θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hαθ_lt : α * (1 + θ) < 2 := by
      have hle := mul_lt_mul_of_pos_left (by linarith [(abs_lt.mp hθ2).2] : 1 + θ < 2 / α) hα.1
      rwa [mul_div_cancel₀ _ hα.1.ne'] at hle
    have hαθ_pos : 0 < α * (1 + θ) := mul_pos hα.1 (by linarith [(abs_lt.mp hθ1).1])
    have h0_lo : -(Real.pi / 2) < φ₀ * (1 - α) - Real.pi / 2 * α * θ := by
      have : φ₀ * (1 - α) - Real.pi / 2 * α * θ = -(Real.pi / 2) * θ := by dsimp [φ₀]; ring
      rw [this]; nlinarith [Real.pi_pos, (abs_lt.mp hθ1).2]
    have h0_hi : φ₀ * (1 - α) - Real.pi / 2 * α * θ < Real.pi / 2 := by
      have : φ₀ * (1 - α) - Real.pi / 2 * α * θ = -(Real.pi / 2) * θ := by dsimp [φ₀]; ring
      rw [this]; nlinarith [Real.pi_pos, (abs_lt.mp hθ1).1]
    have h1_lo : -(Real.pi / 2) < φ₁ * (1 - α) - Real.pi / 2 * α * θ := by
      have : φ₁ * (1 - α) - Real.pi / 2 * α * θ = Real.pi / 2 * (1 - α * (1 + θ)) := by
        dsimp [φ₁]; ring
      rw [this]; nlinarith [Real.pi_pos]
    have h1_hi : φ₁ * (1 - α) - Real.pi / 2 * α * θ < Real.pi / 2 := by
      have : φ₁ * (1 - α) - Real.pi / 2 * α * θ = Real.pi / 2 * (1 - α * (1 + θ)) := by
        dsimp [φ₁]; ring
      rw [this]; nlinarith [Real.pi_pos]
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have : 0 < 1 - α := sub_pos.mpr hlt
      exact ⟨lt_of_lt_of_le h0_lo (by nlinarith [hm₃_mem.1]),
        lt_of_le_of_lt (by nlinarith [hm₃_mem.2]) h1_hi⟩
    · have : 1 - α < 0 := sub_neg.mpr hgt
      exact ⟨lt_of_lt_of_le h1_lo (by nlinarith [hm₃_mem.2]),
        lt_of_le_of_lt (by nlinarith [hm₃_mem.1]) h0_hi⟩
  have hc_ang : 0 < Real.cos (m₃ * (1 - α) - Real.pi / 2 * α * θ) :=
    Real.cos_pos_of_mem_Ioo hm₃_arg
  exact ⟨Real.cos m₁, hc_cos, Real.sin (α * (m₂ + Real.pi / 2 * θ)), hc_sin,
    Real.cos (m₃ * (1 - α) - Real.pi / 2 * α * θ), hc_ang,
    fun φ hφ ↦ hm₁_min hφ, fun φ hφ ↦ hm₂_min hφ, fun φ hφ ↦ hm₃_min hφ⟩

/-- Uniform bound on `cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ`
for `x ∈ (a, b)` and `φ ∈ (-π * θ / 2, π / 2)` in the interior parameter regime. -/
theorem uniform_bound_cauchyIntegrandF {α θ a b : ℝ} (hα : α ∈ Ioo 0 2) (hα1 : α ≠ 1)
    (hθ : |θ| < min 1 (2 / α - 1)) (ha : 0 < a) (hab : a ≤ b) :
    ∃ M : ℝ, ∀ x ∈ Ioo a b, ∀ φ ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2),
      ‖cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ‖ ≤ M := by
  have hθle : |θ| ≤ min 1 (2 / α - 1) := hθ.le
  have hθ1 : |θ| ≤ 1 := hθle.trans (min_le_left _ _)
  have hθ2 : θ ≤ 2 / α - 1 := (abs_le.mp (hθle.trans (min_le_right _ _))).2
  obtain ⟨c_cos, hc_cos, c_sin, hc_sin, c_ang, hc_ang, hcos_ge, hsin_ge, hang_ge⟩ :=
    exists_interior_trig_lower_bounds hα hα1 hθ
  let φₘ : ℝ := (-Real.pi * θ / 2 + Real.pi / 2) / 2
  let C₁ : ℝ := |1 - α|⁻¹ * (α + c_cos⁻¹) + 1
  let C₂ : ℝ := |1 - α|⁻¹ * (α * c_sin⁻¹ + 1) + 1
  have hC₁ : 0 ≤ C₁ := add_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
    (add_nonneg hα.1.le (inv_nonneg.mpr hc_cos.le))) zero_le_one
  have hC₂ : 0 ≤ C₂ := add_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
    (add_nonneg (mul_nonneg hα.1.le (inv_nonneg.mpr hc_sin.le)) zero_le_one)) zero_le_one
  have hb_pos : 0 < b := ha.trans_le hab
  have hsetup : ∀ x ∈ Ioo a b, ∀ φ ∈ Ioo (-Real.pi * θ / 2) (Real.pi / 2),
      let s := Real.sin (α * (φ + Real.pi / 2 * θ))
      let c := Real.cos φ
      0 < s ∧ s ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧
        ‖cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ‖ ≤
          (s / (x * c)) ^ (1 - α)⁻¹ *
            Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)) *
            (|1 - α|⁻¹ * (α / s + 1 / c) + 1) := by
    intro x hx φ hφ
    have hx_pos : 0 < x := ha.trans hx.1
    have hc_pos : 0 < Real.cos φ := cos_phi_pos_of_mem_Ioo hθ1 hφ
    have hs_pos : 0 < Real.sin (α * (φ + Real.pi / 2 * θ)) := sin_alpha_mul_add_pos hα.1 hθ2 hφ
    refine ⟨hs_pos, Real.sin_le_one _, hc_pos, Real.cos_le_one _, ?_⟩
    have hnorm :
        ‖cauchyIntegrandF x α θ (zolotarevCurve x α θ φ) * zolotarevCurveDeriv α θ φ‖ =
          (Real.sin (α * (φ + Real.pi / 2 * θ)) / (x * Real.cos φ)) ^ (1 - α)⁻¹ *
            Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)) *
            ‖zolotarevCurveDeriv α θ φ‖ := by
      rw [cauchyIntegrandF, norm_mul, norm_mul, cauchyIntegrandG_zolotarevCurve
        ⟨hα.1, hα.2.le⟩ hα1 hθle hx_pos hφ, Complex.norm_exp, zolotarevCurve]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), exp_zolotarevLogR hx_pos hs_pos hc_pos]
    rw [hnorm]
    gcongr
    rw [zolotarevCurveDeriv]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv]
    gcongr
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_of_pos hα.1, abs_of_pos hs_pos]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hα.1.le (Real.abs_cos_le_one _)) hs_pos.le
    · rw [abs_div, abs_of_pos hc_pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hc_pos.le
  have hw'_left : ∀ {s c : ℝ}, 0 < s → s ≤ 1 → 0 < c → c_cos ≤ c →
      |1 - α|⁻¹ * (α / s + 1 / c) + 1 ≤ C₁ / s := fun {s c} hs_pos hs_le hc_pos hc_lb ↦ by
    have h1 : 1 / c ≤ c_cos⁻¹ / s := by
      rw [one_div, div_eq_mul_inv c_cos⁻¹ s, ← mul_one c⁻¹]
      exact mul_le_mul ((inv_le_inv₀ hc_pos hc_cos).mpr hc_lb) ((one_le_inv₀ hs_pos).mpr hs_le)
        zero_le_one (inv_nonneg.mpr hc_cos.le)
    have h2 : (1 : ℝ) ≤ 1 / s := (one_le_div hs_pos).mpr hs_le
    calc |1 - α|⁻¹ * (α / s + 1 / c) + 1
        ≤ |1 - α|⁻¹ * (α / s + c_cos⁻¹ / s) + 1 / s := by gcongr
      _ = C₁ / s := by dsimp [C₁]; ring
  have hw'_right : ∀ {s c : ℝ}, 0 < s → c_sin ≤ s → 0 < c → c ≤ 1 →
      |1 - α|⁻¹ * (α / s + 1 / c) + 1 ≤ C₂ / c := fun {s c} hs_pos hs_lb hc_pos hc_le ↦ by
    have h1 : α / s ≤ α * c_sin⁻¹ / c := by
      rw [div_eq_mul_inv α s, div_eq_mul_inv (α * c_sin⁻¹) c, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hα.1.le
      rw [← mul_one s⁻¹]
      exact mul_le_mul ((inv_le_inv₀ hs_pos hc_sin).mpr hs_lb) ((one_le_inv₀ hc_pos).mpr hc_le)
        zero_le_one (inv_nonneg.mpr hc_sin.le)
    have h2 : (1 : ℝ) ≤ 1 / c := (one_le_div hc_pos).mpr hc_le
    calc |1 - α|⁻¹ * (α / s + 1 / c) + 1
        ≤ |1 - α|⁻¹ * (α * c_sin⁻¹ / c + 1 / c) + 1 / c := by gcongr
      _ = C₂ / c := by dsimp [C₂]; ring
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have h1α : 0 < 1 - α := sub_pos.mpr hlt
    let d₂ : ℝ := b ^ (α / (α - 1)) * c_sin ^ (α / (1 - α)) * c_ang
    have hd₂ : 0 < d₂ := by positivity
    refine ⟨max ((a * c_cos) ^ (-(1 - α)⁻¹) * C₁)
        (2 * (a ^ (-(1 - α)⁻¹) * C₂) / d₂ ^ 2), fun x hx φ hφ ↦ ?_⟩
    obtain ⟨hs_pos, hs_le, hc_pos, hc_le, hmain⟩ := hsetup x hx φ hφ
    have hx_pos : 0 < x := ha.trans hx.1
    set s := Real.sin (α * (φ + Real.pi / 2 * θ))
    set c := Real.cos φ
    have hexp_U : Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)) ≤ 1 :=
      exp_neg_rpow_mul_zolotarevPhaseU_le_one ⟨hα.1, hα.2.le⟩ hα1 hθle hx_pos ⟨hφ.1.le, hφ.2.le⟩
    rcases le_total φ φₘ with hle | hge
    · refine hmain.trans (le_trans ?_ (le_max_left _ _))
      have hc_lb : c_cos ≤ c := hcos_ge φ ⟨hφ.1.le, hle⟩
      have hw' := hw'_left hs_pos hs_le hc_pos hc_lb
      have hr : (s / (x * c)) ^ (1 - α)⁻¹ ≤ (a * c_cos) ^ (-(1 - α)⁻¹) * s ^ (1 - α)⁻¹ := by
        have hf : s / (x * c) ≤ s / (a * c_cos) :=
          div_le_div_of_nonneg_left hs_pos.le (mul_pos ha hc_cos)
            (mul_le_mul hx.1.le hc_lb hc_cos.le hx_pos.le)
        refine (Real.rpow_le_rpow (div_pos hs_pos (mul_pos hx_pos hc_pos)).le hf
          (inv_pos.mpr h1α).le).trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow hs_pos.le (inv_pos.mpr (mul_pos ha hc_cos)).le,
          Real.inv_rpow (mul_pos ha hc_cos).le, ← Real.rpow_neg (mul_pos ha hc_cos).le, mul_comm]
      have hterm_nn : 0 ≤ |1 - α|⁻¹ * (α / s + 1 / c) + 1 :=
        add_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
          (add_nonneg (div_nonneg hα.1.le hs_pos.le) (div_nonneg zero_le_one hc_pos.le)))
          zero_le_one
      calc (s / (x * c)) ^ (1 - α)⁻¹ *
            Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)) *
            (|1 - α|⁻¹ * (α / s + 1 / c) + 1)
          ≤ ((a * c_cos) ^ (-(1 - α)⁻¹) * s ^ (1 - α)⁻¹) * 1 * (C₁ / s) :=
            mul_le_mul (mul_le_mul hr hexp_U (Real.exp_pos _).le (by positivity)) hw'
              hterm_nn (by positivity)
        _ = (a * c_cos) ^ (-(1 - α)⁻¹) * C₁ * (s ^ (1 - α)⁻¹ * s⁻¹) := by ring
        _ = (a * c_cos) ^ (-(1 - α)⁻¹) * C₁ * s ^ (α / (1 - α)) := by
            rw [← Real.rpow_neg_one s, ← Real.rpow_add hs_pos,
              show (1 - α)⁻¹ + (-1 : ℝ) = α / (1 - α) by field_simp [h1α.ne']; ring]
        _ ≤ (a * c_cos) ^ (-(1 - α)⁻¹) * C₁ * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_one hs_pos.le hs_le (div_nonneg hα.1.le h1α.le))
              (mul_nonneg (Real.rpow_nonneg (mul_pos ha hc_cos).le _) hC₁)
        _ = (a * c_cos) ^ (-(1 - α)⁻¹) * C₁ := mul_one _
    · refine hmain.trans (le_trans ?_ (le_max_right _ _))
      have hs_lb : c_sin ≤ s := hsin_ge φ ⟨hge, hφ.2.le⟩
      have hw' := hw'_right hs_pos hs_lb hc_pos hc_le
      have hr : (s / (x * c)) ^ (1 - α)⁻¹ ≤ a ^ (-(1 - α)⁻¹) * c ^ (-(1 - α)⁻¹) := by
        have hf : s / (x * c) ≤ 1 / (a * c) :=
          div_le_div₀ zero_le_one hs_le (mul_pos ha hc_pos)
            (mul_le_mul_of_nonneg_right hx.1.le hc_pos.le)
        refine (Real.rpow_le_rpow (div_pos hs_pos (mul_pos hx_pos hc_pos)).le hf
          (inv_pos.mpr h1α).le).trans_eq ?_
        rw [one_div, mul_inv, Real.mul_rpow (inv_pos.mpr ha).le (inv_pos.mpr hc_pos).le,
          Real.inv_rpow ha.le, Real.inv_rpow hc_pos.le, ← Real.rpow_neg ha.le,
          ← Real.rpow_neg hc_pos.le]
      have hc_sq : c ^ (-(1 - α)⁻¹ + -1) ≤ (c ^ (-(1 - α)⁻¹)) ^ 2 := by
        have heq : (c ^ (-(1 - α)⁻¹)) ^ 2 = c ^ (-(2 / (1 - α))) := by
          rw [← Real.rpow_natCast (c ^ (-(1 - α)⁻¹)) 2, ← Real.rpow_mul hc_pos.le]
          congr 1; push_cast; ring
        rw [heq]
        refine Real.rpow_le_rpow_of_exponent_ge hc_pos hc_le ?_
        have hdiff : -(1 - α)⁻¹ + -1 - -(2 / (1 - α)) = α / (1 - α) := by
          field_simp [h1α.ne']; ring
        linarith [div_nonneg hα.1.le h1α.le]
      let u := x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ
      have hu_nn : 0 ≤ u := mul_nonneg (Real.rpow_pos_of_pos hx_pos _).le
        (zolotarevPhaseU_pos ⟨hα.1, hα.2.le⟩ hα1 hθle hφ).le
      have hu_lb : d₂ * c ^ (-(1 - α)⁻¹) ≤ u := by
        have hU_lb : c_sin ^ (α / (1 - α)) * c_ang * c ^ (-(1 - α)⁻¹) ≤
            zolotarevPhaseU φ α θ := by
          change c_sin ^ (α / (1 - α)) * c_ang * c ^ (-(1 - α)⁻¹) ≤
            (s / c) ^ (α / (1 - α)) * Real.cos (φ * (1 - α) - Real.pi / 2 * α * θ) / c
          have hpow : (c_sin / c) ^ (α / (1 - α)) ≤ (s / c) ^ (α / (1 - α)) :=
            Real.rpow_le_rpow (div_pos hc_sin hc_pos).le
              (div_le_div_of_nonneg_right hs_lb hc_pos.le) (div_nonneg hα.1.le h1α.le)
          have h1 : c_sin ^ (α / (1 - α)) * c ^ (-(1 - α)⁻¹) =
              (c_sin / c) ^ (α / (1 - α)) / c := by
            rw [Real.div_rpow hc_sin.le hc_pos.le, div_div, mul_comm (c ^ (α / (1 - α))) c,
              div_eq_mul_inv (c_sin ^ (α / (1 - α))), mul_inv, ← Real.rpow_neg_one c,
              ← Real.rpow_neg hc_pos.le, ← Real.rpow_add hc_pos]
            congr 2; field_simp [h1α.ne']; ring
          calc c_sin ^ (α / (1 - α)) * c_ang * c ^ (-(1 - α)⁻¹)
              = (c_sin ^ (α / (1 - α)) * c ^ (-(1 - α)⁻¹)) * c_ang := by ring
            _ = (c_sin / c) ^ (α / (1 - α)) * c_ang / c := by rw [h1]; ring
            _ ≤ (s / c) ^ (α / (1 - α)) * Real.cos (φ * (1 - α) - Real.pi / 2 * α * θ) / c :=
                div_le_div_of_nonneg_right (mul_le_mul hpow (hang_ge φ ⟨hφ.1.le, hφ.2.le⟩)
                  hc_ang.le (Real.rpow_nonneg (div_pos hs_pos hc_pos).le _)) hc_pos.le
        have hx_lb : b ^ (α / (α - 1)) ≤ x ^ (α / (α - 1)) :=
          Real.rpow_le_rpow_of_nonpos hx_pos hx.2.le
            (div_nonpos_of_nonneg_of_nonpos hα.1.le (sub_neg.mpr hlt).le)
        calc d₂ * c ^ (-(1 - α)⁻¹)
            = b ^ (α / (α - 1)) * (c_sin ^ (α / (1 - α)) * c_ang * c ^ (-(1 - α)⁻¹)) := by
              dsimp [d₂]; ring
          _ ≤ x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ :=
              mul_le_mul hx_lb hU_lb (by positivity) (Real.rpow_nonneg hx_pos.le _)
      have hc_exp : (c ^ (-(1 - α)⁻¹)) ^ 2 * Real.exp (-u) ≤ 2 / d₂ ^ 2 := by
        have h2 : (c ^ (-(1 - α)⁻¹)) ^ 2 ≤ (u / d₂) ^ 2 :=
          (sq_le_sq₀ (Real.rpow_nonneg hc_pos.le _) (div_nonneg hu_nn hd₂.le)).mpr
            ((le_div_iff₀ hd₂).mpr (by linarith [hu_lb]))
        calc (c ^ (-(1 - α)⁻¹)) ^ 2 * Real.exp (-u)
            ≤ (u / d₂) ^ 2 * Real.exp (-u) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (d₂ ^ 2)⁻¹ * (u ^ 2 * Real.exp (-u)) := by ring
          _ ≤ (d₂ ^ 2)⁻¹ * 2 :=
              mul_le_mul_of_nonneg_left (sq_mul_exp_neg_le_two hu_nn) (by positivity)
          _ = 2 / d₂ ^ 2 := by ring
      have hterm_nn : 0 ≤ |1 - α|⁻¹ * (α / s + 1 / c) + 1 :=
        add_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
          (add_nonneg (div_nonneg hα.1.le hs_pos.le) (div_nonneg zero_le_one hc_pos.le)))
          zero_le_one
      have hbase_nn : 0 ≤ a ^ (-(1 - α)⁻¹) * c ^ (-(1 - α)⁻¹) * Real.exp (-u) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hc_pos.le _))
          (Real.exp_pos _).le
      calc (s / (x * c)) ^ (1 - α)⁻¹ * Real.exp (-u) * (|1 - α|⁻¹ * (α / s + 1 / c) + 1)
          ≤ (a ^ (-(1 - α)⁻¹) * c ^ (-(1 - α)⁻¹)) * Real.exp (-u) * (C₂ / c) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le) hw' hterm_nn hbase_nn
        _ = a ^ (-(1 - α)⁻¹) * C₂ * (c ^ (-(1 - α)⁻¹ + -1) * Real.exp (-u)) := by
            rw [div_eq_mul_inv C₂ c, ← Real.rpow_neg_one c,
              show a ^ (-(1 - α)⁻¹) * c ^ (-(1 - α)⁻¹) * Real.exp (-u) * (C₂ * c ^ (-1 : ℝ)) =
                a ^ (-(1 - α)⁻¹) * C₂ * (c ^ (-(1 - α)⁻¹) * c ^ (-1 : ℝ) * Real.exp (-u)) by
                ring, ← Real.rpow_add hc_pos]
        _ ≤ a ^ (-(1 - α)⁻¹) * C₂ * ((c ^ (-(1 - α)⁻¹)) ^ 2 * Real.exp (-u)) := by gcongr
        _ ≤ a ^ (-(1 - α)⁻¹) * C₂ * (2 / d₂ ^ 2) := by gcongr
        _ = 2 * (a ^ (-(1 - α)⁻¹) * C₂) / d₂ ^ 2 := by ring
  · have hα1' : 0 < α - 1 := sub_pos.mpr hgt
    let d₁ : ℝ := a ^ (α / (α - 1)) * c_cos ^ (α / (α - 1)) * c_ang
    have hd₁ : 0 < d₁ := by positivity
    refine ⟨max (b ^ (α - 1)⁻¹ * C₁ / d₁) ((b / c_sin) ^ (α - 1)⁻¹ * C₂), fun x hx φ hφ ↦ ?_⟩
    obtain ⟨hs_pos, hs_le, hc_pos, hc_le, hmain⟩ := hsetup x hx φ hφ
    have hx_pos : 0 < x := ha.trans hx.1
    set s := Real.sin (α * (φ + Real.pi / 2 * θ))
    set c := Real.cos φ
    have hr_eq : (s / (x * c)) ^ (1 - α)⁻¹ = (x * c / s) ^ (α - 1)⁻¹ := by
      rw [← inv_div (x * c) s, Real.inv_rpow (div_pos (mul_pos hx_pos hc_pos) hs_pos).le,
        ← Real.rpow_neg (div_pos (mul_pos hx_pos hc_pos) hs_pos).le]
      congr 1; rw [← inv_neg]; congr 1; ring
    have hexp_U : Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)) ≤ 1 :=
      exp_neg_rpow_mul_zolotarevPhaseU_le_one ⟨hα.1, hα.2.le⟩ hα1 hθle hx_pos ⟨hφ.1.le, hφ.2.le⟩
    rcases le_total φ φₘ with hle | hge
    · refine hmain.trans (le_trans ?_ (le_max_left _ _))
      have hc_lb : c_cos ≤ c := hcos_ge φ ⟨hφ.1.le, hle⟩
      have hw' := hw'_left hs_pos hs_le hc_pos hc_lb
      have hr : (s / (x * c)) ^ (1 - α)⁻¹ ≤ b ^ (α - 1)⁻¹ * s ^ (-(α - 1)⁻¹) := by
        rw [hr_eq]
        have hf : x * c / s ≤ b / s :=
          div_le_div_of_nonneg_right ((mul_le_of_le_one_right hx_pos.le hc_le).trans hx.2.le)
            hs_pos.le
        refine (Real.rpow_le_rpow (div_pos (mul_pos hx_pos hc_pos) hs_pos).le hf
          (inv_pos.mpr hα1').le).trans_eq ?_
        rw [div_eq_mul_inv, Real.mul_rpow hb_pos.le (inv_pos.mpr hs_pos).le,
          Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le]
      let u := x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ
      have hu_nn : 0 ≤ u := mul_nonneg (Real.rpow_pos_of_pos hx_pos _).le
        (zolotarevPhaseU_pos ⟨hα.1, hα.2.le⟩ hα1 hθle hφ).le
      have hu_lb : d₁ * s ^ (-(α / (α - 1))) ≤ u := by
        have hU_lb : c_cos ^ (α / (α - 1)) * c_ang * s ^ (-(α / (α - 1))) ≤
            zolotarevPhaseU φ α θ := by
          change c_cos ^ (α / (α - 1)) * c_ang * s ^ (-(α / (α - 1))) ≤
            (s / c) ^ (α / (1 - α)) * Real.cos (φ * (1 - α) - Real.pi / 2 * α * θ) / c
          have hexp_eq : α / (1 - α) = -(α / (α - 1)) := by
            have : 1 - α = -(α - 1) := by ring
            rw [this, div_neg]
          have hpow : (s / c_cos) ^ (-(α / (α - 1))) ≤ (s / c) ^ (α / (1 - α)) := by
            rw [hexp_eq]
            exact Real.rpow_le_rpow_of_nonpos (div_pos hs_pos hc_pos)
              (div_le_div_of_nonneg_left hs_pos.le hc_cos hc_lb)
              (neg_nonpos.mpr (div_nonneg hα.1.le hα1'.le))
          have h1 : (s / c_cos) ^ (-(α / (α - 1))) =
              c_cos ^ (α / (α - 1)) * s ^ (-(α / (α - 1))) := by
            rw [Real.div_rpow hs_pos.le hc_cos.le, div_eq_mul_inv,
              ← Real.rpow_neg hc_cos.le, neg_neg, mul_comm]
          rw [mul_right_comm _ c_ang, ← h1]
          calc (s / c_cos) ^ (-(α / (α - 1))) * c_ang
              ≤ (s / c) ^ (α / (1 - α)) * Real.cos (φ * (1 - α) - Real.pi / 2 * α * θ) :=
                mul_le_mul hpow (hang_ge φ ⟨hφ.1.le, hφ.2.le⟩) hc_ang.le
                  (Real.rpow_nonneg (div_pos hs_pos hc_pos).le _)
            _ ≤ (s / c) ^ (α / (1 - α)) * Real.cos (φ * (1 - α) - Real.pi / 2 * α * θ) / c :=
                (le_div_iff₀ hc_pos).mpr (mul_le_of_le_one_right
                  (mul_nonneg (Real.rpow_nonneg (div_pos hs_pos hc_pos).le _)
                    (hc_ang.le.trans (hang_ge φ ⟨hφ.1.le, hφ.2.le⟩))) hc_le)
        have hx_lb : a ^ (α / (α - 1)) ≤ x ^ (α / (α - 1)) :=
          Real.rpow_le_rpow ha.le hx.1.le (div_nonneg hα.1.le hα1'.le)
        calc d₁ * s ^ (-(α / (α - 1)))
            = a ^ (α / (α - 1)) * (c_cos ^ (α / (α - 1)) * c_ang * s ^ (-(α / (α - 1)))) := by
              dsimp [d₁]; ring
          _ ≤ x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ :=
              mul_le_mul hx_lb hU_lb (by positivity) (Real.rpow_nonneg hx_pos.le _)
      have hs_exp : s ^ (-(α / (α - 1))) * Real.exp (-u) ≤ d₁⁻¹ := by
        have h2 : s ^ (-(α / (α - 1))) ≤ u / d₁ := (le_div_iff₀ hd₁).mpr (by linarith)
        calc s ^ (-(α / (α - 1))) * Real.exp (-u) ≤ (u / d₁) * Real.exp (-u) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = d₁⁻¹ * (u * Real.exp (-u)) := by ring
          _ ≤ d₁⁻¹ * 1 := mul_le_mul_of_nonneg_left (mul_exp_neg_le_one u) (by positivity)
          _ = d₁⁻¹ := mul_one _
      have hterm_nn : 0 ≤ |1 - α|⁻¹ * (α / s + 1 / c) + 1 :=
        add_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
          (add_nonneg (div_nonneg hα.1.le hs_pos.le) (div_nonneg zero_le_one hc_pos.le)))
          zero_le_one
      have hbase_nn : 0 ≤ b ^ (α - 1)⁻¹ * s ^ (-(α - 1)⁻¹) * Real.exp (-u) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hb_pos.le _) (Real.rpow_nonneg hs_pos.le _))
          (Real.exp_pos _).le
      calc (s / (x * c)) ^ (1 - α)⁻¹ * Real.exp (-u) * (|1 - α|⁻¹ * (α / s + 1 / c) + 1)
          ≤ (b ^ (α - 1)⁻¹ * s ^ (-(α - 1)⁻¹)) * Real.exp (-u) * (C₁ / s) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le) hw' hterm_nn hbase_nn
        _ = b ^ (α - 1)⁻¹ * C₁ * (s ^ (-(α / (α - 1))) * Real.exp (-u)) := by
            rw [div_eq_mul_inv C₁ s, ← Real.rpow_neg_one s,
              show b ^ (α - 1)⁻¹ * s ^ (-(α - 1)⁻¹) * Real.exp (-u) * (C₁ * s ^ (-1 : ℝ)) =
                b ^ (α - 1)⁻¹ * C₁ * (s ^ (-(α - 1)⁻¹) * s ^ (-1 : ℝ) * Real.exp (-u)) by ring,
              ← Real.rpow_add hs_pos,
              show -(α - 1)⁻¹ + (-1 : ℝ) = -(α / (α - 1)) by field_simp [hα1'.ne']; ring]
        _ ≤ b ^ (α - 1)⁻¹ * C₁ * d₁⁻¹ := mul_le_mul_of_nonneg_left hs_exp
            (mul_nonneg (Real.rpow_nonneg hb_pos.le _) hC₁)
        _ = b ^ (α - 1)⁻¹ * C₁ / d₁ := (div_eq_mul_inv _ _).symm
    · refine hmain.trans (le_trans ?_ (le_max_right _ _))
      have hs_lb : c_sin ≤ s := hsin_ge φ ⟨hge, hφ.2.le⟩
      have hw' := hw'_right hs_pos hs_lb hc_pos hc_le
      have hr : (s / (x * c)) ^ (1 - α)⁻¹ ≤ (b / c_sin) ^ (α - 1)⁻¹ * c ^ (α - 1)⁻¹ := by
        rw [hr_eq]
        have hf : x * c / s ≤ b / c_sin * c := by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right (div_le_div₀ hb_pos.le hx.2.le hc_sin hs_lb) hc_pos.le
        refine (Real.rpow_le_rpow (div_pos (mul_pos hx_pos hc_pos) hs_pos).le hf
          (inv_pos.mpr hα1').le).trans_eq ?_
        rw [Real.mul_rpow (div_nonneg hb_pos.le hc_sin.le) hc_pos.le]
      have hexp_pos : 0 ≤ (α - 1)⁻¹ + -1 := by
        rw [show (α - 1)⁻¹ + -1 = (2 - α) / (α - 1) by field_simp [hα1'.ne']; ring]
        exact div_nonneg (sub_nonneg.mpr hα.2.le) hα1'.le
      have hterm_nn : 0 ≤ |1 - α|⁻¹ * (α / s + 1 / c) + 1 := by positivity
      calc (s / (x * c)) ^ (1 - α)⁻¹ *
            Real.exp (-(x ^ (α / (α - 1)) * zolotarevPhaseU φ α θ)) *
            (|1 - α|⁻¹ * (α / s + 1 / c) + 1)
          ≤ ((b / c_sin) ^ (α - 1)⁻¹ * c ^ (α - 1)⁻¹) * 1 * (C₂ / c) :=
            mul_le_mul (mul_le_mul hr hexp_U (Real.exp_pos _).le (by positivity)) hw'
              hterm_nn (by positivity)
        _ = (b / c_sin) ^ (α - 1)⁻¹ * C₂ * c ^ ((α - 1)⁻¹ + -1) := by
            rw [div_eq_mul_inv C₂ c, ← Real.rpow_neg_one c,
              show (b / c_sin) ^ (α - 1)⁻¹ * c ^ (α - 1)⁻¹ * 1 * (C₂ * c ^ (-1 : ℝ)) =
                (b / c_sin) ^ (α - 1)⁻¹ * C₂ * (c ^ (α - 1)⁻¹ * c ^ (-1 : ℝ)) by ring,
              ← Real.rpow_add hc_pos]
        _ ≤ (b / c_sin) ^ (α - 1)⁻¹ * C₂ * 1 :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_one hc_pos.le hc_le hexp_pos)
              (mul_nonneg (Real.rpow_nonneg (div_nonneg hb_pos.le hc_sin.le) _) hC₂)
        _ = (b / c_sin) ^ (α - 1)⁻¹ * C₂ := mul_one _

end Papers.arxiv_2303_12488
