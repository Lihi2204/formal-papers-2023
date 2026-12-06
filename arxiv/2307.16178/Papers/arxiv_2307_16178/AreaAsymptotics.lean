module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MirSaleh Bahavarnia, Ahmad F. Taha, "Quick
   Updates for the Perturbed Static Output Feedback Control Problem in Linear Systems with
   Applications to Power Systems", arXiv:2307.16178 (v5), https://arxiv.org/abs/2307.16178.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16178.AreaMetric

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Directional Derivatives and Asymptotic Limits of the Geometric Area Metric

This module formalizes the directional parameterizations `areaMetricRho` and `areaMetricBeta` of
the geometric area metric, the partial derivatives of `kappaRatio`, `areaMetricRho`, and
`areaMetricBeta` with respect to the perturbation upper bound `ρ` and minimum destabilizing real
perturbation `β`, strict monotonicity/antitonicity, and all eight boundary and asymptotic limits
from MirSaleh Bahavarnia and Ahmad F. Taha, *"Quick Updates for the Perturbed Static Output
Feedback Control Problem in Linear Systems with Applications to Power Systems"*
(`arXiv:2307.16178v5`), under standard Lean axioms.

## Main declarations

- `areaMetricRho`, `areaMetricBeta`, `areaMetricRho_eq`, `areaMetricBeta_eq`: directional
  parameterizations and explicit integral representations of the geometric area metric.
- `hasDerivAt_kappaRatio_rho`, `deriv_kappaRatio_rho_neg`, `hasDerivAt_kappaRatio_beta`,
  `deriv_kappaRatio_beta_pos`: partial derivatives and strict signs of `kappaRatio` in `ρ` and `β`.
- `hasDerivAt_areaMetricRho`, `strictAntiOn_areaMetricRho`, `hasDerivAt_areaMetricBeta`,
  `strictMonoOn_areaMetricBeta`: directional derivatives and strict monotonicity/antitonicity.
- `tendsto_deriv_areaMetricRho_nhdsWithin_right`, `tendsto_deriv_areaMetricRho_atTop`,
  `tendsto_areaMetricRho_nhdsWithin_right`, `tendsto_areaMetricRho_atTop`,
  `tendsto_deriv_areaMetricBeta_nhdsWithin_zero`, `tendsto_deriv_areaMetricBeta_nhdsWithin_left`,
  `tendsto_areaMetricBeta_nhdsWithin_zero`, `tendsto_areaMetricBeta_nhdsWithin_left`: all eight
  boundary and asymptotic limits of `areaMetricRho`, `areaMetricBeta`, and their derivatives.

## Source correspondence

- `root.tex` (`arXiv:2307.16178v5`), Section 4.2 (`root.tex:244-297`) and Appendix C
  (`root.tex:722-751`):
  - Proposition 2 (ii) monotonicity in `ρ` and `β` and Appendix C partial derivatives of `κ`
    (`root.tex:746-750`): `hasDerivAt_kappaRatio_rho`, `deriv_kappaRatio_rho_neg`,
    `hasDerivAt_kappaRatio_beta`, `deriv_kappaRatio_beta_pos`, `strictAntiOn_areaMetricRho`,
    `strictMonoOn_areaMetricBeta`.
  - Corollary 2, Equations `(21)` and `(22)` (`root.tex:272-297`): `areaMetricRho`,
    `areaMetricRho_eq`, `hasDerivAt_areaMetricRho`,
    `tendsto_deriv_areaMetricRho_nhdsWithin_right`, `tendsto_deriv_areaMetricRho_atTop`,
    `tendsto_areaMetricRho_nhdsWithin_right`, `tendsto_areaMetricRho_atTop`, `areaMetricBeta`,
    `areaMetricBeta_eq`, `hasDerivAt_areaMetricBeta`,
    `tendsto_deriv_areaMetricBeta_nhdsWithin_zero`, `tendsto_deriv_areaMetricBeta_nhdsWithin_left`,
    `tendsto_areaMetricBeta_nhdsWithin_zero`, `tendsto_areaMetricBeta_nhdsWithin_left`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_16178

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### 1. Directional Parameterizations and Partial Derivatives of `kappaRatio` -/

/-- Geometric area metric viewed as a function of the perturbation upper bound `ρ` for fixed
`β`. -/
@[expose, nolint defsWithUnderscore]
def areaMetricRho (β ρ : ℝ) : ℝ := areaMetric (kappaRatio β ρ)

/-- Definitional unfolding lemma for `areaMetricRho`. -/
theorem areaMetricRho_def (β ρ : ℝ) : areaMetricRho β ρ = areaMetric (kappaRatio β ρ) := rfl

/-- At `ρ = β ≠ 0`, `areaMetricRho ρ ρ = 1`. -/
@[simp]
theorem areaMetricRho_self {ρ : ℝ} (hρ : ρ ≠ 0) : areaMetricRho ρ ρ = 1 := by
  simp [areaMetricRho_def, hρ]

/-- Geometric area metric viewed as a function of `β` for fixed perturbation upper bound `ρ`. -/
@[expose, nolint defsWithUnderscore]
def areaMetricBeta (ρ β : ℝ) : ℝ := areaMetric (kappaRatio β ρ)

/-- Definitional unfolding lemma for `areaMetricBeta`. -/
theorem areaMetricBeta_def (ρ β : ℝ) : areaMetricBeta ρ β = areaMetric (kappaRatio β ρ) := rfl

/-- At `β = ρ ≠ 0`, `areaMetricBeta ρ ρ = 1`. -/
@[simp]
theorem areaMetricBeta_self {ρ : ℝ} (hρ : ρ ≠ 0) : areaMetricBeta ρ ρ = 1 := by
  simp [areaMetricBeta_def, hρ]

private lemma sin_pi_div_two_pos {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    0 < Real.sin (Real.pi * x / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · nlinarith [Real.pi_pos]

private lemma sin_pi_kappaRatio {β ρ : ℝ} (hβ : 0 ≤ β) (hβρ : β ≤ ρ) (hρ : 0 < ρ) :
    Real.sin (Real.pi * kappaRatio β ρ / 2) = β / ρ := by
  have hpi : Real.pi * ((2 / Real.pi) * Real.arcsin (β / ρ)) / 2 = Real.arcsin (β / ρ) := by
    field_simp [Real.pi_ne_zero]
  rw [kappaRatio_def, hpi, Real.sin_arcsin]
  · linarith [div_nonneg hβ hρ.le]
  · exact (div_le_one hρ).2 hβρ

/-- Explicit integral formula for `areaMetricRho` when `0 < β` and `β ≤ ρ`. -/
theorem areaMetricRho_eq {β ρ : ℝ} (hβ : 0 < β) (hβρ : β ≤ ρ) :
    areaMetricRho β ρ =
      (2 / Real.pi) * Real.arcsin (β / ρ) +
        (2 / Real.pi) *
          ∫ τ in (kappaRatio β ρ)..1, Real.arcsin (β / (ρ * Real.sin (Real.pi * τ / 2))) := by
  have hρ : 0 < ρ := lt_of_lt_of_le hβ hβρ
  have h_sin := sin_pi_kappaRatio hβ.le hβρ hρ
  rw [areaMetricRho_def, areaMetric_def, ← kappaRatio_def]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [regionAngleBound_def, h_sin, div_div]

/-- Explicit integral formula for `areaMetricBeta` when `0 < β` and `β ≤ ρ`. -/
theorem areaMetricBeta_eq {β ρ : ℝ} (hβ : 0 < β) (hβρ : β ≤ ρ) :
    areaMetricBeta ρ β =
      (2 / Real.pi) * Real.arcsin (β / ρ) +
        (2 / Real.pi) *
          ∫ τ in (kappaRatio β ρ)..1, Real.arcsin (β / (ρ * Real.sin (Real.pi * τ / 2))) :=
  areaMetricRho_eq hβ hβρ

private lemma inv_sqrt_one_sub_div_sq {a b : ℝ} (hb : 0 < b) :
    (Real.sqrt (1 - (a / b) ^ 2))⁻¹ = b / Real.sqrt (b ^ 2 - a ^ 2) := by
  have h1 : 1 - (a / b) ^ 2 = (b ^ 2 - a ^ 2) / b ^ 2 := by
    field_simp [hb.ne']
  rw [h1, Real.sqrt_div' _ (sq_nonneg b), Real.sqrt_sq hb.le, inv_div]

/-- Partial derivative of `kappaRatio β` with respect to `ρ` when `0 < β < ρ`:
`dκ / dρ = -2 * β / (π * ρ * √(ρ ^ 2 - β ^ 2))`. -/
theorem hasDerivAt_kappaRatio_rho {β ρ : ℝ} (hβ : 0 < β) (hβρ : β < ρ) :
    HasDerivAt (kappaRatio β) (-(2 * β / (Real.pi * ρ * Real.sqrt (ρ ^ 2 - β ^ 2)))) ρ := by
  have hρ : 0 < ρ := lt_trans hβ hβρ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < Real.sqrt (ρ ^ 2 - β ^ 2) :=
    Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq' (by linarith) hβρ))
  have hdiv : HasDerivAt (fun r : ℝ => β / r) (-β / ρ ^ 2) ρ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hρ.ne').const_mul β
  have harc := (Real.hasDerivAt_arcsin (by linarith [div_pos hβ hρ])
    ((div_lt_one hρ).2 hβρ).ne).comp ρ hdiv
  refine (harc.const_mul (2 / Real.pi)).congr_deriv ?_
  simp only [one_div]
  rw [inv_sqrt_one_sub_div_sq hρ]
  have hsq_ne : Real.sqrt (ρ ^ 2 - β ^ 2) ≠ 0 := hsq.ne'
  field_simp [hpi.ne', hρ.ne', hsq_ne]

/-- Strict negativity of `deriv (kappaRatio β) ρ` when `0 < β < ρ`. -/
theorem deriv_kappaRatio_rho_neg {β ρ : ℝ} (hβ : 0 < β) (hβρ : β < ρ) :
    deriv (kappaRatio β) ρ < 0 := by
  rw [(hasDerivAt_kappaRatio_rho hβ hβρ).deriv]
  have hρ : 0 < ρ := lt_trans hβ hβρ
  have hsq : 0 < Real.sqrt (ρ ^ 2 - β ^ 2) :=
    Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq' (by linarith) hβρ))
  have hpos : 0 < 2 * β / (Real.pi * ρ * Real.sqrt (ρ ^ 2 - β ^ 2)) := by positivity
  linarith

/-- Partial derivative of `b ↦ kappaRatio b ρ` with respect to `β` when `0 ≤ β < ρ`:
`dκ / dβ = 2 / (π * √(ρ ^ 2 - β ^ 2))`. -/
theorem hasDerivAt_kappaRatio_beta {β ρ : ℝ} (hβ : 0 ≤ β) (hβρ : β < ρ) (hρ : 0 < ρ) :
    HasDerivAt (fun b => kappaRatio b ρ)
      (2 / (Real.pi * Real.sqrt (ρ ^ 2 - β ^ 2))) β := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < Real.sqrt (ρ ^ 2 - β ^ 2) :=
    Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq' (by linarith) hβρ))
  have hdiv : HasDerivAt (fun b : ℝ => b / ρ) (1 / ρ) β :=
    (hasDerivAt_id β).div_const ρ
  have harc := (Real.hasDerivAt_arcsin (by linarith [div_nonneg hβ hρ.le])
    ((div_lt_one hρ).2 hβρ).ne).comp β hdiv
  refine (harc.const_mul (2 / Real.pi)).congr_deriv ?_
  simp only [one_div]
  rw [inv_sqrt_one_sub_div_sq hρ]
  have hsq_ne : Real.sqrt (ρ ^ 2 - β ^ 2) ≠ 0 := hsq.ne'
  field_simp [hpi.ne', hρ.ne', hsq_ne]

/-- Strict positivity of `deriv (fun b => kappaRatio b ρ) β` when `0 ≤ β < ρ`. -/
theorem deriv_kappaRatio_beta_pos {β ρ : ℝ} (hβ : 0 ≤ β) (hβρ : β < ρ) (hρ : 0 < ρ) :
    0 < deriv (fun b => kappaRatio b ρ) β := by
  rw [(hasDerivAt_kappaRatio_beta hβ hβρ hρ).deriv]
  have hsq : 0 < Real.sqrt (ρ ^ 2 - β ^ 2) :=
    Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq' (by linarith) hβρ))
  positivity

/-! ### 2. Derivatives and Monotonicity of `areaMetricRho` and `areaMetricBeta` -/

private noncomputable def kernelIntegrand (κ τ : ℝ) : ℝ :=
  (Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2))⁻¹

private lemma kappaRatio_mem_Ioo {β ρ : ℝ} (hβ : 0 < β) (hβρ : β < ρ) :
    kappaRatio β ρ ∈ Set.Ioo 0 1 := by
  have hρ : 0 < ρ := lt_trans hβ hβρ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < Real.arcsin (β / ρ) := Real.arcsin_pos.2 (div_pos hβ hρ)
  have hlt : Real.arcsin (β / ρ) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.2 ((div_lt_one hρ).2 hβρ)
  rw [kappaRatio_def]
  refine ⟨mul_pos (by positivity) hpos, ?_⟩
  calc
    (2 / Real.pi) * Real.arcsin (β / ρ) < (2 / Real.pi) * (Real.pi / 2) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    _ = 1 := by field_simp [hpi.ne']

private lemma kappaRatio_mem_Ioc {β ρ : ℝ} (hβ : 0 < β) (hβρ : β ≤ ρ) :
    kappaRatio β ρ ∈ Set.Ioc 0 1 := by
  rcases eq_or_lt_of_le hβρ with rfl | hlt
  · simp [hβ.ne']
  · exact Ioo_subset_Ioc_self (kappaRatio_mem_Ioo hβ hlt)

private lemma integral_kernelIntegrand_eq_beta_rho {β ρ : ℝ}
    (hβ : 0 ≤ β) (hβρ : β ≤ ρ) (hρ : 0 < ρ) :
    (∫ τ in (kappaRatio β ρ)..1,
        (Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - (β / ρ) ^ 2))⁻¹) =
      ∫ τ in (kappaRatio β ρ)..1, kernelIntegrand (kappaRatio β ρ) τ := by
  have hsin := sin_pi_kappaRatio hβ hβρ hρ
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [kernelIntegrand, hsin]

private lemma integral_div_sqrt_beta_rho {β ρ : ℝ}
    (hβ : 0 ≤ β) (hβρ : β ≤ ρ) (hρ : 0 < ρ) :
    (∫ τ in (kappaRatio β ρ)..1,
        (β / ρ) / Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - (β / ρ) ^ 2)) =
      (β / ρ) * ∫ τ in (kappaRatio β ρ)..1, kernelIntegrand (kappaRatio β ρ) τ := by
  simp_rw [div_eq_mul_inv _ (Real.sqrt _)]
  rw [intervalIntegral.integral_const_mul, integral_kernelIntegrand_eq_beta_rho hβ hβρ hρ]

/-- Derivative of `areaMetricRho β` with respect to `ρ` when `0 < β < ρ`. -/
theorem hasDerivAt_areaMetricRho {β ρ : ℝ} (hβ : 0 < β) (hβρ : β < ρ) :
    HasDerivAt (areaMetricRho β)
      (-(2 / (Real.pi * ρ)) *
        ∫ τ in (kappaRatio β ρ)..1,
          (β / ρ) / Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - (β / ρ) ^ 2))
      ρ := by
  have hρ : 0 < ρ := lt_trans hβ hβρ
  have hκ : kappaRatio β ρ ∈ Set.Ioo 0 1 := kappaRatio_mem_Ioo hβ hβρ
  have hsin := sin_pi_kappaRatio hβ.le hβρ.le hρ
  have hcos : Real.cos (Real.pi * kappaRatio β ρ / 2) =
      Real.sqrt (ρ ^ 2 - β ^ 2) / ρ := by
    have hpi : Real.pi * ((2 / Real.pi) * Real.arcsin (β / ρ)) / 2 = Real.arcsin (β / ρ) := by
      field_simp [Real.pi_ne_zero]
    have h1 : 1 - (β / ρ) ^ 2 = (ρ ^ 2 - β ^ 2) / ρ ^ 2 := by field_simp [hρ.ne']
    rw [kappaRatio_def, hpi, Real.cos_arcsin, h1, Real.sqrt_div' _ (sq_nonneg ρ),
      Real.sqrt_sq hρ.le]
  have hcomp := (hasDerivAt_areaMetric hκ).comp ρ (hasDerivAt_kappaRatio_rho hβ hβρ)
  refine hcomp.congr_deriv ?_
  have hsq : 0 < Real.sqrt (ρ ^ 2 - β ^ 2) :=
    Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq' (by linarith) hβρ))
  rw [integral_div_sqrt_beta_rho hβ.le hβρ.le hρ,
    ← integral_kernelIntegrand_eq_beta_rho hβ.le hβρ.le hρ, hsin, hcos]
  set I := ∫ τ in (kappaRatio β ρ)..1,
    (Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - (β / ρ) ^ 2))⁻¹
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq_ne : Real.sqrt (ρ ^ 2 - β ^ 2) ≠ 0 := hsq.ne'
  field_simp [hpi_ne, hρ.ne', hsq_ne]

/-- For fixed `β > 0`, `areaMetricRho β` is strictly decreasing on `[β, ∞)`. -/
theorem strictAntiOn_areaMetricRho {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (areaMetricRho β) (Set.Ici β) := by
  have hcont : ContinuousOn (areaMetricRho β) (Set.Ici β) := by
    refine continuousOn_areaMetric.comp ?_ fun ρ hρ => kappaRatio_mem_Ioc hβ hρ
    refine ContinuousOn.mul continuousOn_const
      (Real.continuous_arcsin.comp_continuousOn
        (ContinuousOn.div continuousOn_const continuousOn_id fun ρ hρ => ?_))
    exact (lt_of_lt_of_le hβ hρ).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ici β) hcont fun ρ hρ => ?_
  rw [interior_Ici] at hρ
  rw [(hasDerivAt_areaMetricRho hβ hρ).deriv]
  have hρ_pos : 0 < ρ := lt_trans hβ hρ
  have hκ : kappaRatio β ρ ∈ Set.Ioo 0 1 := kappaRatio_mem_Ioo hβ hρ
  have hint_pos : 0 < ∫ τ in (kappaRatio β ρ)..1,
      (β / ρ) / Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - (β / ρ) ^ 2) := by
    rw [integral_div_sqrt_beta_rho hβ.le hρ.le hρ_pos]
    exact mul_pos (div_pos hβ hρ_pos) (integral_inv_sqrt_sin_sq_sub_pos hκ)
  have hpref : 0 < 2 / (Real.pi * ρ) := by positivity
  nlinarith

/-- Derivative of `areaMetricBeta ρ` with respect to `β` when `0 < β < ρ`. -/
theorem hasDerivAt_areaMetricBeta {β ρ : ℝ} (hβ : 0 < β) (hβρ : β < ρ) :
    HasDerivAt (areaMetricBeta ρ)
      ((2 / (Real.pi * ρ)) *
        ∫ τ in (kappaRatio β ρ)..1,
          (Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - (β / ρ) ^ 2))⁻¹)
      β := by
  have hρ : 0 < ρ := lt_trans hβ hβρ
  have hκ : kappaRatio β ρ ∈ Set.Ioo 0 1 := kappaRatio_mem_Ioo hβ hβρ
  have hsin := sin_pi_kappaRatio hβ.le hβρ.le hρ
  have hcos : Real.cos (Real.pi * kappaRatio β ρ / 2) =
      Real.sqrt (ρ ^ 2 - β ^ 2) / ρ := by
    have hpi : Real.pi * ((2 / Real.pi) * Real.arcsin (β / ρ)) / 2 = Real.arcsin (β / ρ) := by
      field_simp [Real.pi_ne_zero]
    have h1 : 1 - (β / ρ) ^ 2 = (ρ ^ 2 - β ^ 2) / ρ ^ 2 := by field_simp [hρ.ne']
    rw [kappaRatio_def, hpi, Real.cos_arcsin, h1, Real.sqrt_div' _ (sq_nonneg ρ),
      Real.sqrt_sq hρ.le]
  have hcomp := (hasDerivAt_areaMetric hκ).comp β (hasDerivAt_kappaRatio_beta hβ.le hβρ hρ)
  refine hcomp.congr_deriv ?_
  have hsq : 0 < Real.sqrt (ρ ^ 2 - β ^ 2) :=
    Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq' (by linarith) hβρ))
  rw [hsin, hcos]
  set I := ∫ τ in (kappaRatio β ρ)..1,
    (Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - (β / ρ) ^ 2))⁻¹
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq_ne : Real.sqrt (ρ ^ 2 - β ^ 2) ≠ 0 := hsq.ne'
  field_simp [hpi_ne, hρ.ne', hsq_ne]

/-- For fixed `ρ > 0`, `areaMetricBeta ρ` is strictly increasing on `(0, ρ]`. -/
theorem strictMonoOn_areaMetricBeta {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (areaMetricBeta ρ) (Set.Ioc 0 ρ) := by
  have hcont : ContinuousOn (areaMetricBeta ρ) (Set.Ioc 0 ρ) := by
    refine continuousOn_areaMetric.comp ?_ fun β hβ => kappaRatio_mem_Ioc hβ.1 hβ.2
    exact (Continuous.mul continuous_const
      (Real.continuous_arcsin.comp (continuous_id.div_const ρ))).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ρ) hcont fun β hβ => ?_
  rw [interior_Ioc] at hβ
  rw [(hasDerivAt_areaMetricBeta hβ.1 hβ.2).deriv,
    integral_kernelIntegrand_eq_beta_rho hβ.1.le hβ.2.le hρ]
  exact mul_pos (by positivity)
    (integral_inv_sqrt_sin_sq_sub_pos (kappaRatio_mem_Ioo hβ.1 hβ.2))

/-! ### 3. Boundary and Asymptotic Limits -/

private lemma sqrt_sin_sq_sub_pos {κ τ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo κ 1) :
    0 < Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2) := by
  have hSκ : 0 < Real.sin (Real.pi * κ / 2) := sin_pi_div_two_pos hκ.1 hκ.2.le
  have hSτ : 0 < Real.sin (Real.pi * τ / 2) :=
    sin_pi_div_two_pos (lt_trans hκ.1 hτ.1) hτ.2.le
  have hlt : Real.sin (Real.pi * κ / 2) < Real.sin (Real.pi * τ / 2) := by
    apply Real.strictMonoOn_sin
    · exact ⟨by nlinarith [Real.pi_pos, hκ.1], by nlinarith [Real.pi_pos, hκ.2]⟩
    · exact ⟨by nlinarith [Real.pi_pos, lt_trans hκ.1 hτ.1], by nlinarith [Real.pi_pos, hτ.2]⟩
    · nlinarith [Real.pi_pos, hτ.1]
  exact Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq' (by linarith) hlt))

private lemma integral_sin_kernelIntegrand_eq_one {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    ∫ τ in κ..1, Real.sin (Real.pi * τ / 2) * kernelIntegrand κ τ = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hCκ : 0 < Real.cos (Real.pi * κ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hκ.1], by nlinarith [hκ.2]⟩
  set F : ℝ → ℝ := fun τ =>
    -(2 / Real.pi) * Real.arcsin (Real.cos (Real.pi * τ / 2) / Real.cos (Real.pi * κ / 2))
  have hcont : ContinuousOn F (Set.Icc κ 1) :=
    ContinuousOn.mul continuousOn_const
      (Real.continuous_arcsin.comp_continuousOn
        ((Real.continuous_cos.comp (by fun_prop)).continuousOn.div_const _))
  have hderiv : ∀ τ ∈ Set.Ioo κ 1,
      HasDerivAt F (Real.sin (Real.pi * τ / 2) * kernelIntegrand κ τ) τ := by
    intro τ hτ
    have hCτ : 0 < Real.cos (Real.pi * τ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [lt_trans hκ.1 hτ.1], by nlinarith [hτ.2]⟩
    have hcos_lt : Real.cos (Real.pi * τ / 2) < Real.cos (Real.pi * κ / 2) := by
      have h1 : Real.sin (Real.pi / 2 * (1 - τ)) < Real.sin (Real.pi / 2 * (1 - κ)) := by
        apply Real.strictMonoOn_sin
        · exact ⟨by nlinarith [hτ.2], by nlinarith [lt_trans hκ.1 hτ.1]⟩
        · exact ⟨by nlinarith [hκ.2], by nlinarith [hκ.1]⟩
        · nlinarith [hτ.1]
      have heq1 : Real.cos (Real.pi * τ / 2) = Real.sin (Real.pi / 2 * (1 - τ)) := by
        rw [← Real.sin_pi_div_two_sub]; congr 1; ring
      have heq2 : Real.cos (Real.pi * κ / 2) = Real.sin (Real.pi / 2 * (1 - κ)) := by
        rw [← Real.sin_pi_div_two_sub]; congr 1; ring
      linarith
    have hw_pos : 0 < Real.cos (Real.pi * τ / 2) / Real.cos (Real.pi * κ / 2) :=
      div_pos hCτ hCκ
    have hw_lt : Real.cos (Real.pi * τ / 2) / Real.cos (Real.pi * κ / 2) < 1 :=
      (div_lt_one hCκ).2 hcos_lt
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t / 2) (Real.pi / 2) τ := by
      have h1 := ((hasDerivAt_id τ).const_mul Real.pi).div_const 2
      exact h1.congr_deriv (by ring)
    have hcos_d : HasDerivAt
        (fun t : ℝ => Real.cos (Real.pi * t / 2) / Real.cos (Real.pi * κ / 2))
        ((-Real.sin (Real.pi * τ / 2) * (Real.pi / 2)) / Real.cos (Real.pi * κ / 2)) τ :=
      ((Real.hasDerivAt_cos (Real.pi * τ / 2)).comp τ hlin).div_const _
    have harc := (Real.hasDerivAt_arcsin (by linarith) hw_lt.ne).comp τ hcos_d
    refine (harc.const_mul (-(2 / Real.pi))).congr_deriv ?_
    have h1w : 1 - (Real.cos (Real.pi * τ / 2) / Real.cos (Real.pi * κ / 2)) ^ 2 =
        (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2) /
          Real.cos (Real.pi * κ / 2) ^ 2 := by
      have hs1 := Real.sin_sq_add_cos_sq (Real.pi * τ / 2)
      have hs2 := Real.sin_sq_add_cos_sq (Real.pi * κ / 2)
      set Cτ := Real.cos (Real.pi * τ / 2)
      set Cκ := Real.cos (Real.pi * κ / 2)
      have hCκ_ne : Cκ ≠ 0 := hCκ.ne'
      field_simp [hCκ_ne]
      linarith
    rw [h1w, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hCκ.le, kernelIntegrand]
    have hR_pos := sqrt_sin_sq_sub_pos hκ hτ
    set R := Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2)
    set Cκ := Real.cos (Real.pi * κ / 2)
    have hCκ_ne : Cκ ≠ 0 := hCκ.ne'
    have hR_ne : R ≠ 0 := hR_pos.ne'
    field_simp [hpi.ne', hCκ_ne, hR_ne]
  have hint : IntervalIntegrable
      (fun τ => Real.sin (Real.pi * τ / 2) * kernelIntegrand κ τ) volume κ 1 := by
    rw [← Set.uIcc_of_le hκ.2.le] at hcont
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont ?_ ?_
    · intro τ hτ
      rw [min_eq_left hκ.2.le, max_eq_right hκ.2.le] at hτ
      exact hderiv τ hτ
    · intro τ hτ
      rw [min_eq_left hκ.2.le, max_eq_right hκ.2.le] at hτ
      have hSτ := (sin_pi_div_two_pos (lt_trans hκ.1 hτ.1) hτ.2.le).le
      rw [kernelIntegrand]
      positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hκ.2.le hcont hderiv hint]
  have hF1 : F 1 = 0 := by simp [F]
  have hFκ : F κ = -1 := by
    simp only [F, div_self hCκ.ne', Real.arcsin_one]
    field_simp [hpi.ne']
  rw [hF1, hFκ]
  ring

private lemma kernelIntegrand_integral_bounds {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1) :
    1 ≤ ∫ τ in κ..1, kernelIntegrand κ τ ∧
      ∫ τ in κ..1, kernelIntegrand κ τ ≤ (Real.sin (Real.pi * κ / 2))⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hSκ : 0 < Real.sin (Real.pi * κ / 2) := sin_pi_div_two_pos hκ.1 hκ.2.le
  have hint_k : IntervalIntegrable (kernelIntegrand κ) volume κ 1 :=
    intervalIntegrable_inv_sqrt_sin_sq_sub hκ
  have hint1 : IntervalIntegrable
      (fun τ => Real.sin (Real.pi * τ / 2) * kernelIntegrand κ τ) volume κ 1 :=
    hint_k.continuousOn_mul (Real.continuous_sin.comp (by fun_prop)).continuousOn
  have hupper : ∫ τ in κ..1, Real.sin (Real.pi * τ / 2) * kernelIntegrand κ τ ≤
      ∫ τ in κ..1, kernelIntegrand κ τ := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hκ.2.le hint1 hint_k fun τ _ => ?_
    have hk_nn : 0 ≤ kernelIntegrand κ τ := by rw [kernelIntegrand]; positivity
    calc
      Real.sin (Real.pi * τ / 2) * kernelIntegrand κ τ ≤ 1 * kernelIntegrand κ τ :=
        mul_le_mul_of_nonneg_right (Real.sin_le_one _) hk_nn
      _ = kernelIntegrand κ τ := one_mul _
  have hlower : Real.sin (Real.pi * κ / 2) * ∫ τ in κ..1, kernelIntegrand κ τ ≤
      ∫ τ in κ..1, Real.sin (Real.pi * τ / 2) * kernelIntegrand κ τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hκ.2.le
      (hint_k.const_mul _) hint1 fun τ hτ => ?_
    have hk_nn : 0 ≤ kernelIntegrand κ τ := by rw [kernelIntegrand]; positivity
    have hle : Real.sin (Real.pi * κ / 2) ≤ Real.sin (Real.pi * τ / 2) := by
      apply Real.strictMonoOn_sin.monotoneOn
      · exact ⟨by nlinarith [hκ.1], by nlinarith [hκ.2]⟩
      · exact ⟨by nlinarith [lt_trans hκ.1 hτ.1], by nlinarith [hτ.2]⟩
      · nlinarith [hτ.1]
    exact mul_le_mul_of_nonneg_right hle hk_nn
  rw [integral_sin_kernelIntegrand_eq_one hκ] at hupper hlower
  refine ⟨hupper, ?_⟩
  rw [← one_div, le_div_iff₀ hSκ]
  linarith

private lemma kernelIntegrand_integral_ge_dyadic {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : κ ≤ (1 / 2 : ℝ) ^ n) :
    (n : ℝ) / Real.pi ≤ ∫ τ in κ..1, kernelIntegrand κ τ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint : IntervalIntegrable (kernelIntegrand κ) volume κ 1 :=
    intervalIntegrable_inv_sqrt_sin_sq_sub hκ
  have hint_sub : ∀ a b : ℝ, κ ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (kernelIntegrand κ) volume a b := by
    intro a b ha hab hb
    apply hint.mono_set
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hκ.2.le]
    exact Set.Icc_subset_Icc ha hb
  have h2n : (2 : ℝ) ^ n * κ ≤ 1 := by
    calc
      (2 : ℝ) ^ n * κ ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  have h_ind : ∀ m : ℕ, m ≤ n →
      (m : ℝ) / Real.pi ≤ ∫ τ in κ..((2 : ℝ) ^ m * κ), kernelIntegrand κ τ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hκ_le_m : κ ≤ (2 : ℝ) ^ m * κ :=
        le_mul_of_one_le_left hκ.1.le (one_le_pow₀ (by norm_num))
      have hm_le_succ : (2 : ℝ) ^ m * κ ≤ (2 : ℝ) ^ (m + 1) * κ := by
        have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by gcongr <;> norm_num
        nlinarith [hκ.1]
      have hsucc_le_one : (2 : ℝ) ^ (m + 1) * κ ≤ 1 := by
        have : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n := by gcongr; norm_num
        nlinarith [hκ.1]
      have hstep : (1 / Real.pi : ℝ) ≤
          ∫ τ in ((2 : ℝ) ^ m * κ)..((2 : ℝ) ^ (m + 1) * κ), kernelIntegrand κ τ := by
        have hconst : (1 / Real.pi : ℝ) =
            ∫ _ in ((2 : ℝ) ^ m * κ)..((2 : ℝ) ^ (m + 1) * κ),
              (Real.pi * ((2 : ℝ) ^ m * κ))⁻¹ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hlen : (2 : ℝ) ^ (m + 1) * κ - (2 : ℝ) ^ m * κ = (2 : ℝ) ^ m * κ := by ring
          rw [hlen]
          field_simp [hpi.ne', h2m, hκ.1.ne']
        rw [hconst]
        refine intervalIntegral.integral_mono_on_of_le_Ioo hm_le_succ intervalIntegrable_const
          (hint_sub _ _ hκ_le_m hm_le_succ hsucc_le_one) fun τ hτ => ?_
        have hκτ : κ < τ := lt_of_le_of_lt hκ_le_m hτ.1
        have hτ₁ : τ < 1 := lt_of_lt_of_le hτ.2 hsucc_le_one
        have hSτ : 0 < Real.sin (Real.pi * τ / 2) :=
          sin_pi_div_two_pos (lt_trans hκ.1 hκτ) hτ₁.le
        have hR_pos := sqrt_sin_sq_sub_pos hκ ⟨hκτ, hτ₁⟩
        have hR_le : Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2) ≤
            Real.pi * ((2 : ℝ) ^ m * κ) := by
          have h1 : Real.sqrt (Real.sin (Real.pi * τ / 2) ^ 2 - Real.sin (Real.pi * κ / 2) ^ 2) ≤
              Real.sin (Real.pi * τ / 2) :=
            (Real.sqrt_le_sqrt (sub_le_self (Real.sin (Real.pi * τ / 2) ^ 2)
              (sq_nonneg (Real.sin (Real.pi * κ / 2))))).trans_eq (Real.sqrt_sq hSτ.le)
          have h2 : Real.sin (Real.pi * τ / 2) ≤ Real.pi * τ / 2 :=
            Real.sin_le (by positivity [lt_trans hκ.1 hκτ])
          have h3 : Real.pi * τ / 2 ≤ Real.pi * ((2 : ℝ) ^ m * κ) := by
            have hτ_le : τ ≤ 2 * ((2 : ℝ) ^ m * κ) := by
              have : (2 : ℝ) ^ (m + 1) * κ = 2 * ((2 : ℝ) ^ m * κ) := by ring
              linarith [hτ.2]
            nlinarith
          exact h1.trans (h2.trans h3)
        exact inv_anti₀ hR_pos hR_le
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub _ _ le_rfl hκ_le_m (hm_le_succ.trans hsucc_le_one))
        (hint_sub _ _ hκ_le_m hm_le_succ hsucc_le_one)]
      have hih := ih (Nat.le_of_succ_le hm)
      have hcast : ((m + 1 : ℕ) : ℝ) / Real.pi = (m : ℝ) / Real.pi + 1 / Real.pi := by
        push_cast; ring
      linarith
  have hκ_le_n : κ ≤ (2 : ℝ) ^ n * κ :=
    le_mul_of_one_le_left hκ.1.le (one_le_pow₀ (by norm_num))
  have htail : 0 ≤ ∫ τ in ((2 : ℝ) ^ n * κ)..1, kernelIntegrand κ τ :=
    intervalIntegral.integral_nonneg h2n fun _ _ => by rw [kernelIntegrand]; positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_sub _ _ le_rfl hκ_le_n h2n) (hint_sub _ _ hκ_le_n h2n le_rfl)]
  linarith [h_ind n le_rfl]

private lemma deriv_areaMetricRho_bounds {β ρ : ℝ} (hβ : 0 < β) (hβρ : β < ρ) :
    -(2 / (Real.pi * ρ)) ≤ deriv (areaMetricRho β) ρ ∧
      deriv (areaMetricRho β) ρ ≤ -(2 * β / (Real.pi * ρ ^ 2)) := by
  have hρ_pos : 0 < ρ := lt_trans hβ hβρ
  rw [(hasDerivAt_areaMetricRho hβ hβρ).deriv, integral_div_sqrt_beta_rho hβ.le hβρ.le hρ_pos]
  have hκ : kappaRatio β ρ ∈ Set.Ioo 0 1 := kappaRatio_mem_Ioo hβ hβρ
  have hsin := sin_pi_kappaRatio hβ.le hβρ.le hρ_pos
  have hbounds := kernelIntegrand_integral_bounds hκ
  have hint_le : (β / ρ) * ∫ τ in (kappaRatio β ρ)..1, kernelIntegrand (kappaRatio β ρ) τ ≤ 1 := by
    have hupper := hbounds.2
    rw [hsin] at hupper
    exact (mul_le_mul_of_nonneg_left hupper (by positivity)).trans_eq
      (mul_inv_cancel₀ (div_pos hβ hρ_pos).ne')
  have hint_ge :
      β / ρ ≤ (β / ρ) * ∫ τ in (kappaRatio β ρ)..1, kernelIntegrand (kappaRatio β ρ) τ :=
    le_mul_of_one_le_right (by positivity) hbounds.1
  have hpref : 0 ≤ 2 / (Real.pi * ρ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hint_ge hpref
  have hrew : (2 / (Real.pi * ρ)) * (β / ρ) = 2 * β / (Real.pi * ρ ^ 2) := by ring
  exact ⟨by nlinarith, by linarith⟩

/-- Right-hand limit of `deriv (areaMetricRho β)` as `ρ → β⁺`. -/
theorem tendsto_deriv_areaMetricRho_nhdsWithin_right {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (deriv (areaMetricRho β)) (𝓝[>] β) (𝓝 (-(2 / (Real.pi * β)))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht1 : Filter.Tendsto (fun ρ : ℝ => -(2 / (Real.pi * ρ)))
      (𝓝[>] β) (𝓝 (-(2 / (Real.pi * β)))) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (ContinuousAt.neg (continuousAt_const.div
      (continuous_const.mul continuous_id).continuousAt
      (mul_ne_zero hpi.ne' hβ.ne'))).tendsto
  have ht2 : Filter.Tendsto (fun ρ : ℝ => -(2 * β / (Real.pi * ρ ^ 2)))
      (𝓝[>] β) (𝓝 (-(2 / (Real.pi * β)))) := by
    have heq : -(2 * β / (Real.pi * β ^ 2)) = -(2 / (Real.pi * β)) := by
      field_simp [hpi.ne', hβ.ne']
    rw [← heq]
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (ContinuousAt.neg (continuousAt_const.div
      (continuous_const.mul (continuous_pow 2)).continuousAt
      (mul_ne_zero hpi.ne' (pow_ne_zero 2 hβ.ne')))).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 ht2 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (deriv_areaMetricRho_bounds hβ hρ).1
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (deriv_areaMetricRho_bounds hβ hρ).2

/-- Asymptotic limit of `deriv (areaMetricRho β)` as `ρ → ∞`. -/
theorem tendsto_deriv_areaMetricRho_atTop {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (deriv (areaMetricRho β)) Filter.atTop (𝓝 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht1 : Filter.Tendsto (fun ρ : ℝ => -(2 / (Real.pi * ρ))) Filter.atTop (𝓝 0) := by
    have ht_mul : Filter.Tendsto (fun ρ : ℝ => Real.pi * ρ) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hpi tendsto_id
    simpa using (tendsto_const_nhds.div_atTop ht_mul).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioi_mem_atTop β] with ρ hρ
    exact (deriv_areaMetricRho_bounds hβ hρ).1
  · filter_upwards [Ioi_mem_atTop β] with ρ hρ
    have hρ_pos : 0 < ρ := lt_trans hβ hρ
    have hle := (deriv_areaMetricRho_bounds hβ hρ).2
    have hnonpos : -(2 * β / (Real.pi * ρ ^ 2)) ≤ 0 := by
      have : 0 ≤ 2 * β / (Real.pi * ρ ^ 2) := by positivity
      linarith
    exact hle.trans hnonpos

/-- Right-hand limit of `areaMetricRho β` as `ρ → β⁺`. -/
theorem tendsto_areaMetricRho_nhdsWithin_right {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (areaMetricRho β) (𝓝[>] β) (𝓝 1) := by
  have hcont_k : ContinuousAt (kappaRatio β) β :=
    ContinuousAt.mul continuousAt_const
      (Real.continuous_arcsin.continuousAt.comp
        (continuousAt_const.div continuousAt_id hβ.ne'))
  have hk_tend : Filter.Tendsto (kappaRatio β) (𝓝[>] β) (𝓝[Set.Ioc 0 1] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hk1 : kappaRatio β β = 1 := kappaRatio_self hβ.ne'
      rw [← hk1]
      exact hcont_k.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact kappaRatio_mem_Ioc hβ (le_of_lt hρ)
  have harea := (continuousOn_areaMetric 1 ⟨zero_lt_one, le_rfl⟩).tendsto
  rw [areaMetric_one] at harea
  exact harea.comp hk_tend

/-- Asymptotic limit of `areaMetricRho β` as `ρ → ∞`. -/
theorem tendsto_areaMetricRho_atTop {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto (areaMetricRho β) Filter.atTop (𝓝 0) := by
  have hk_tend : Filter.Tendsto (kappaRatio β) Filter.atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hdiv : Filter.Tendsto (fun ρ : ℝ => β / ρ) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have harc : Filter.Tendsto (fun ρ : ℝ => (2 / Real.pi) * Real.arcsin (β / ρ))
          Filter.atTop (𝓝 ((2 / Real.pi) * Real.arcsin 0)) :=
        tendsto_const_nhds.mul (Real.continuous_arcsin.continuousAt.tendsto.comp hdiv)
      change Filter.Tendsto (fun ρ => kappaRatio β ρ) Filter.atTop (𝓝 0)
      simp_rw [kappaRatio_def]
      simpa using harc
    · filter_upwards [Ioi_mem_atTop β] with ρ hρ
      exact (kappaRatio_mem_Ioo hβ hρ).1
  exact tendsto_areaMetric_nhdsWithin_zero.comp hk_tend

/-- Right-hand limit of `deriv (areaMetricBeta ρ)` at `0⁺` is `+∞`. -/
theorem tendsto_deriv_areaMetricBeta_nhdsWithin_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Filter.Tendsto (deriv (areaMetricBeta ρ)) (𝓝[>] 0) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (M * (Real.pi ^ 2 * ρ / 2))
  set δ := ρ * Real.sin (Real.pi * (1 / 2 : ℝ) ^ (n + 1) / 2)
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
    pow_le_of_le_one (by positivity) (by norm_num) (Nat.succ_ne_zero n)
  have hSδ : 0 < Real.sin (Real.pi * (1 / 2 : ℝ) ^ (n + 1) / 2) :=
    sin_pi_div_two_pos hpow_pos (by linarith)
  have hSδ_lt : Real.sin (Real.pi * (1 / 2 : ℝ) ^ (n + 1) / 2) < 1 := by
    have hlt : Real.sin (Real.pi * (1 / 2 : ℝ) ^ (n + 1) / 2) < Real.sin (Real.pi / 2) := by
      apply Real.strictMonoOn_sin
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith, le_rfl⟩
      · nlinarith
    simpa using hlt
  have hδ_pos : 0 < δ := mul_pos hρ hSδ
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with β hβ
  have hβδ : β < ρ * Real.sin (Real.pi * (1 / 2 : ℝ) ^ (n + 1) / 2) := hβ.2
  have hβρ : β < ρ := calc
    β < ρ * Real.sin (Real.pi * (1 / 2 : ℝ) ^ (n + 1) / 2) := hβδ
    _ < ρ * 1 := mul_lt_mul_of_pos_left hSδ_lt hρ
    _ = ρ := mul_one ρ
  rw [(hasDerivAt_areaMetricBeta hβ.1 hβρ).deriv,
    integral_kernelIntegrand_eq_beta_rho hβ.1.le hβρ.le hρ]
  have hκ : kappaRatio β ρ ∈ Set.Ioo 0 1 := kappaRatio_mem_Ioo hβ.1 hβρ
  have hκ_le : kappaRatio β ρ ≤ (1 / 2 : ℝ) ^ n := by
    have hdiv_lt : β / ρ < Real.sin (Real.pi * (1 / 2 : ℝ) ^ (n + 1) / 2) :=
      (div_lt_iff₀ hρ).2 (by linarith)
    have harc := Real.arcsin_le_arcsin hdiv_lt.le
    rw [Real.arcsin_sin (by nlinarith) (by nlinarith)] at harc
    have hmul := mul_le_mul_of_nonneg_left harc (by positivity : 0 ≤ 2 / Real.pi)
    have h2 : (2 / Real.pi) * (Real.pi * (1 / 2 : ℝ) ^ (n + 1) / 2) = (1 / 2 : ℝ) ^ (n + 1) := by
      field_simp [hpi.ne']
    rw [← kappaRatio_def, h2] at hmul
    exact hmul.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n))
  have hI_ge := kernelIntegrand_integral_ge_dyadic hκ hκ_le
  have h1 : (2 / (Real.pi * ρ)) * ((n : ℝ) / Real.pi) ≤
      (2 / (Real.pi * ρ)) * ∫ τ in (kappaRatio β ρ)..1, kernelIntegrand (kappaRatio β ρ) τ :=
    mul_le_mul_of_nonneg_left hI_ge (by positivity)
  have h2 : M ≤ (2 / (Real.pi * ρ)) * ((n : ℝ) / Real.pi) := by
    have hrew : (2 / (Real.pi * ρ)) * ((n : ℝ) / Real.pi) =
        (n : ℝ) / (Real.pi ^ 2 * ρ / 2) := by
      field_simp [hpi.ne', hρ.ne']
    rw [hrew, le_div_iff₀ (by positivity)]
    exact hn
  exact h2.trans h1

/-- Left-hand limit of `deriv (areaMetricBeta ρ)` as `β → ρ⁻`. -/
theorem tendsto_deriv_areaMetricBeta_nhdsWithin_left {ρ : ℝ} (hρ : 0 < ρ) :
    Filter.Tendsto (deriv (areaMetricBeta ρ)) (𝓝[<] ρ) (𝓝 (2 / (Real.pi * ρ))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlower : ∀ᶠ β in 𝓝[<] ρ, 2 / (Real.pi * ρ) ≤ deriv (areaMetricBeta ρ) β := by
    filter_upwards [Ioo_mem_nhdsLT hρ] with β hβ
    rw [(hasDerivAt_areaMetricBeta hβ.1 hβ.2).deriv,
      integral_kernelIntegrand_eq_beta_rho hβ.1.le hβ.2.le hρ]
    exact le_mul_of_one_le_right (by positivity)
      (kernelIntegrand_integral_bounds (kappaRatio_mem_Ioo hβ.1 hβ.2)).1
  have hupper : ∀ᶠ β in 𝓝[<] ρ, deriv (areaMetricBeta ρ) β ≤ 2 / (Real.pi * β) := by
    filter_upwards [Ioo_mem_nhdsLT hρ] with β hβ
    rw [(hasDerivAt_areaMetricBeta hβ.1 hβ.2).deriv,
      integral_kernelIntegrand_eq_beta_rho hβ.1.le hβ.2.le hρ]
    have hup := (kernelIntegrand_integral_bounds (kappaRatio_mem_Ioo hβ.1 hβ.2)).2
    rw [sin_pi_kappaRatio hβ.1.le hβ.2.le hρ] at hup
    have hmul : (2 / (Real.pi * ρ)) *
        ∫ τ in (kappaRatio β ρ)..1, kernelIntegrand (kappaRatio β ρ) τ ≤
        (2 / (Real.pi * ρ)) * (β / ρ)⁻¹ :=
      mul_le_mul_of_nonneg_left hup (by positivity)
    have hrew : (2 / (Real.pi * ρ)) * (β / ρ)⁻¹ = 2 / (Real.pi * β) := by
      field_simp [hpi.ne', hρ.ne', hβ.1.ne']
    linarith
  have ht2 : Filter.Tendsto (fun β : ℝ => 2 / (Real.pi * β))
      (𝓝[<] ρ) (𝓝 (2 / (Real.pi * ρ))) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (continuousAt_const.div (continuous_const.mul continuous_id).continuousAt
      (mul_ne_zero hpi.ne' hρ.ne')).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht2 hlower hupper

/-- Right-hand limit of `areaMetricBeta ρ` as `β → 0⁺`. -/
theorem tendsto_areaMetricBeta_nhdsWithin_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Filter.Tendsto (areaMetricBeta ρ) (𝓝[>] 0) (𝓝 0) := by
  have hk_tend : Filter.Tendsto (fun β => kappaRatio β ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun β => kappaRatio β ρ) 0 :=
        ContinuousAt.mul continuousAt_const
          (Real.continuous_arcsin.continuousAt.comp (continuousAt_id.div_const ρ))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hρ] with β hβ
      exact (kappaRatio_mem_Ioo hβ.1 hβ.2).1
  exact tendsto_areaMetric_nhdsWithin_zero.comp hk_tend

/-- Left-hand limit of `areaMetricBeta ρ` as `β → ρ⁻`. -/
theorem tendsto_areaMetricBeta_nhdsWithin_left {ρ : ℝ} (hρ : 0 < ρ) :
    Filter.Tendsto (areaMetricBeta ρ) (𝓝[<] ρ) (𝓝 1) := by
  have hk_tend : Filter.Tendsto (fun β => kappaRatio β ρ) (𝓝[<] ρ) (𝓝[Set.Ioc 0 1] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun β => kappaRatio β ρ) ρ :=
        ContinuousAt.mul continuousAt_const
          (Real.continuous_arcsin.continuousAt.comp (continuousAt_id.div_const ρ))
      have hk1 : kappaRatio ρ ρ = 1 := kappaRatio_self hρ.ne'
      rw [← hk1]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hρ] with β hβ
      exact kappaRatio_mem_Ioc hβ.1 hβ.2.le
  have harea := (continuousOn_areaMetric 1 ⟨zero_lt_one, le_rfl⟩).tendsto
  rw [areaMetric_one] at harea
  exact harea.comp hk_tend

end Papers.arxiv_2307_16178

end
