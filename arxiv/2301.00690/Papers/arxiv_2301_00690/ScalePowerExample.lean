module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Garg, Neeraj Misra, "Isotonic
   Regression Estimators For Simultaneous Estimation of Order Restricted Location/Scale
   Parameters of a Bivariate Distribution: A Unified Study", arXiv:2301.00690,
   https://arxiv.org/abs/2301.00690. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.00690/README.md.
-/

public import Papers.arxiv_2301_00690.Preliminaries
public import Papers.arxiv_2301_00690.GeneralInadmissibility
public import Papers.arxiv_2301_00690.LocationAdmissibility
public import Papers.arxiv_2301_00690.ScaleAdmissibility
public import Papers.arxiv_2301_00690.ScaleExampleBridges

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Example 5.1.2: Independent Power-Function Scale Family

Formalization of `Example 5.1.2` (`Paper5.tex:808-828`) of Garg and Misra (`arXiv:2301.00690v1`),
verifying the hypotheses of Lemma 5.1 (a), Theorem 5.1 (a), and Theorem 3.1 under standard Lean
axioms:

- Independent power-function densities `f_i(z) = α_i z^{α_i - 1} 1_{(0, 1)}(z)` (`α₁, α₂ > 0`)
  and best scale equivariant estimator (BSEE) constants
  `c₀ = ((α₁ + 2) / (α₁ + 1), (α₂ + 2) / (α₂ + 1))`.
- Marginal ratio density `f_Z(z) = (α₁ α₂ / (α₁ + α₂)) z^{α₂ - 1} (min {1, 1/z})^{α₁ + α₂}` for
  `Z = Z₂ / Z₁`, conditional moments `h₁(z) = ((α₁ + α₂) / (α₁ + α₂ + 1)) min {1, 1/z}` and
  `h₂(z) = ((α₁ + α₂) / (α₁ + α₂ + 2)) (min {1, 1/z})²`, and likelihood-ratio monotonicity of
  `z ↦ h₂(θ z) f_Z(θ z) / (h₂(z) f_Z(z))` for `0 < θ < 1`.
- Closed-form kernel
  `k(t, λ) = ((λ - 1)(α₁ + α₂ + 2) / ((1 - t)(α₁ + α₂ + 1))) max {1, c_{0,1} t / (c_{0,2} λ)}`,
  monotonicity in `t ∈ (0, 1)` and `λ ∈ [1, ∞)`, monotonicity of `α₁(λ)`, antitonicity of
  `α(λ)`, and divergence `lim_{λ → ∞} α(λ) = -∞`.
- Admissibility of `δ_α^M` within `𝒟` for `α ≤ p₁ / (p₁ + p₂)`, strict risk dominance
  `δ_{α₂}^M` over `δ_{α₁}^M` for `p₁ / (p₁ + p₂) ≤ α₂ < α₁`, and strict risk dominance of
  `δ_α^M` over the BSEE `δ₀` for `max {0, (p₁ - p₂) / p₁} ≤ α < 1`.

## Source correspondence

- `Example 5.1.2` (`Paper5.tex:808-828`): all definitions and theorems in this file.

## Formalization notes

None (note that `Paper5.tex:819` prints `\alpha_1 + \alpha_1 + 2` in the display for `k(z, \lambda)`
as a minor typographical slip for `\alpha_1 + \alpha_2 + 2`, matching `h_2(z)` on line 818; we
formalize the exact mathematical expression `(α₁ + α₂ + 2)`).
-/

public section

namespace Papers.arxiv_2301_00690

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

/-! ### Power-Function Densities, Moments, and BSEE (`Paper5.tex:808-811`) -/

section PowerScaleDensity

/-- Univariate power-function density `f_i(z) = α z^{α - 1} 1_{(0, 1)}(z)` (`Paper5.tex:809`). -/
noncomputable def powerPdf (α z : ℝ) : ℝ :=
  if 0 < z ∧ z < 1 then α * z ^ (α - 1) else 0

theorem powerPdf_def (α z : ℝ) :
    powerPdf α z = if 0 < z ∧ z < 1 then α * z ^ (α - 1) else 0 := by
  unfold powerPdf; rfl

/-- Bivariate independent power-function density `f(z₁, z₂) = f₁(z₁) f₂(z₂)`
(`Paper5.tex:808`). -/
noncomputable def powerProdPdf (α₁ α₂ : ℝ) (z : ℝ × ℝ) : ℝ :=
  powerPdf α₁ z.1 * powerPdf α₂ z.2

theorem powerProdPdf_def (α₁ α₂ : ℝ) (z : ℝ × ℝ) :
    powerProdPdf α₁ α₂ z = powerPdf α₁ z.1 * powerPdf α₂ z.2 := by
  unfold powerProdPdf; rfl

theorem powerPdf_nonneg {α : ℝ} (hα : 0 < α) (z : ℝ) : 0 ≤ powerPdf α z := by
  rw [powerPdf_def]; split_ifs with hz
  · exact mul_nonneg hα.le (Real.rpow_nonneg hz.1.le _)
  · exact le_rfl

theorem measurable_powerPdf (α : ℝ) : Measurable (powerPdf α) := by
  have h : powerPdf α = (Ioo (0 : ℝ) 1).indicator (fun z : ℝ ↦ α * z ^ (α - 1)) := by
    ext z; rw [powerPdf_def]
    by_cases hz : z ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hz]
      split_ifs with hz'
      · rfl
      · exact absurd hz hz'
    · rw [indicator_of_notMem hz]
      split_ifs with hz'
      · exact absurd hz' hz
      · rfl
  rw [h]
  exact (measurable_const.mul (measurable_id.pow_const (α - 1))).indicator measurableSet_Ioo

theorem powerProdPdf_nonneg {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (z : ℝ × ℝ) :
    0 ≤ powerProdPdf α₁ α₂ z :=
  mul_nonneg (powerPdf_nonneg hα₁ z.1) (powerPdf_nonneg hα₂ z.2)

theorem measurable_powerProdPdf (α₁ α₂ : ℝ) : Measurable (powerProdPdf α₁ α₂) :=
  (measurable_powerPdf α₁).comp measurable_fst |>.mul
    ((measurable_powerPdf α₂).comp measurable_snd)

private lemma integral_rpow_Ioo_zero_one {s : ℝ} (hs : -1 < s) :
    ∫ z in Ioo (0 : ℝ) 1, z ^ s = 1 / (s + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hs), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

private lemma powerPdf_rpow_eq_indicator (α q : ℝ) :
    (fun z : ℝ ↦ z ^ q * powerPdf α z) =
      (Ioo (0 : ℝ) 1).indicator (fun z : ℝ ↦ α * z ^ (α + q - 1)) := by
  ext z; by_cases hz : z ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hz, powerPdf_def]
    split_ifs with hz'
    · rw [mul_left_comm, ← Real.rpow_add hz.1]; ring_nf
    · exact absurd hz hz'
  · rw [indicator_of_notMem hz, powerPdf_def]
    split_ifs with hz'
    · exact absurd hz' hz
    · exact mul_zero _

private lemma integrable_powerPdf_rpow {α q : ℝ} (hq : -α < q) :
    Integrable (fun z : ℝ ↦ z ^ q * powerPdf α z) volume := by
  rw [powerPdf_rpow_eq_indicator, integrable_indicator_iff measurableSet_Ioo]
  exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)).const_mul α

private lemma integral_powerPdf_rpow {α q : ℝ} (hq : -α < q) :
    ∫ z : ℝ, z ^ q * powerPdf α z = α / (α + q) := by
  rw [powerPdf_rpow_eq_indicator, integral_indicator measurableSet_Ioo, integral_const_mul,
    integral_rpow_Ioo_zero_one (by linarith), show α + q - 1 + 1 = α + q by ring]
  ring

private lemma integrable_rpow_densityMeasure_powerPdf {α q : ℝ} (hα : 0 < α) (hq : -α < q) :
    Integrable (fun z : ℝ ↦ z ^ q) (densityMeasure volume (powerPdf α)) := by
  rw [densityMeasure_def, integrable_withDensity_iff (measurable_powerPdf α).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (powerPdf_nonneg hα _)] using integrable_powerPdf_rpow hq

private lemma integral_rpow_densityMeasure_powerPdf {α q : ℝ} (hα : 0 < α) (hq : -α < q) :
    ∫ z : ℝ, z ^ q ∂(densityMeasure volume (powerPdf α)) = α / (α + q) := by
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_powerPdf α).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (powerPdf_nonneg hα _), smul_eq_mul, mul_comm (powerPdf α _)]
  exact integral_powerPdf_rpow hq

theorem isProbabilityMeasure_densityMeasure_powerPdf {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (densityMeasure volume (powerPdf α)) := by
  refine ⟨?_⟩
  have hint : Integrable (powerPdf α) volume := by
    simpa only [Real.rpow_zero, one_mul] using
      integrable_powerPdf_rpow (α := α) (q := 0) (by linarith)
  have h1 : ∫ z : ℝ, powerPdf α z = 1 := by
    have h0 := integral_powerPdf_rpow (α := α) (q := 0) (by linarith)
    simp only [Real.rpow_zero, one_mul, add_zero] at h0
    rw [h0, div_self hα.ne']
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (powerPdf_nonneg hα)),
    h1, ENNReal.ofReal_one]

private lemma densityMeasure_powerProdPdf_eq {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    densityMeasure volume (powerProdPdf α₁ α₂) =
      (densityMeasure volume (powerPdf α₁)).prod (densityMeasure volume (powerPdf α₂)) :=
  densityMeasure_prod_of_nonneg (powerPdf_nonneg hα₁) (powerPdf_nonneg hα₂)
    (measurable_powerPdf α₁) (measurable_powerPdf α₂)

theorem isProbabilityMeasure_densityMeasure_powerProdPdf {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsProbabilityMeasure (densityMeasure volume (powerProdPdf α₁ α₂)) := by
  have : IsProbabilityMeasure (densityMeasure volume (powerPdf α₁)) :=
    isProbabilityMeasure_densityMeasure_powerPdf hα₁
  have : IsProbabilityMeasure (densityMeasure volume (powerPdf α₂)) :=
    isProbabilityMeasure_densityMeasure_powerPdf hα₂
  rw [densityMeasure_powerProdPdf_eq hα₁ hα₂]; infer_instance

theorem isProbabilityMeasure_scaleMeasure_powerProdPdf {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2) :
    IsProbabilityMeasure (scaleMeasure (powerProdPdf α₁ α₂) θ) := by
  have : IsProbabilityMeasure (densityMeasure volume (powerProdPdf α₁ α₂)) :=
    isProbabilityMeasure_densityMeasure_powerProdPdf hα₁ hα₂
  exact isProbabilityMeasure_scaleMeasure (measurable_powerProdPdf α₁ α₂) hθ₁ hθ₂

private lemma ae_pos_densityMeasure_powerProdPdf (α₁ α₂ : ℝ) :
    ∀ᵐ z ∂(densityMeasure volume (powerProdPdf α₁ α₂)), 0 < z.1 ∧ 0 < z.2 := by
  rw [densityMeasure_def, ae_withDensity_iff (measurable_powerProdPdf α₁ α₂).ennreal_ofReal]
  refine ae_of_all _ fun z hne ↦ ?_
  have hpos : 0 < powerProdPdf α₁ α₂ z := by
    by_contra hle; push Not at hle; exact hne (ENNReal.ofReal_of_nonpos hle)
  by_contra hnot
  have hzero : powerProdPdf α₁ α₂ z = 0 := by
    rw [powerProdPdf_def, powerPdf_def, powerPdf_def]
    by_cases hz1 : 0 < z.1 ∧ z.1 < 1
    · have hz2 : ¬ (0 < z.2 ∧ z.2 < 1) := fun h ↦ hnot ⟨hz1.1, h.1⟩; simp [hz2]
    · simp [hz1]
  linarith

private lemma integrable_fst_rpow_powerProd {α₁ α₂ q : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hq : -α₁ < q) :
    Integrable (fun z : ℝ × ℝ ↦ z.1 ^ q) (densityMeasure volume (powerProdPdf α₁ α₂)) := by
  have : IsProbabilityMeasure (densityMeasure volume (powerPdf α₂)) :=
    isProbabilityMeasure_densityMeasure_powerPdf hα₂
  rw [densityMeasure_powerProdPdf_eq hα₁ hα₂]
  exact (integrable_rpow_densityMeasure_powerPdf hα₁ hq).comp_fst
    (ν := densityMeasure volume (powerPdf α₂))

private lemma integrable_snd_rpow_powerProd {α₁ α₂ q : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hq : -α₂ < q) :
    Integrable (fun z : ℝ × ℝ ↦ z.2 ^ q) (densityMeasure volume (powerProdPdf α₁ α₂)) := by
  have : IsProbabilityMeasure (densityMeasure volume (powerPdf α₁)) :=
    isProbabilityMeasure_densityMeasure_powerPdf hα₁
  have : IsProbabilityMeasure (densityMeasure volume (powerPdf α₂)) :=
    isProbabilityMeasure_densityMeasure_powerPdf hα₂
  rw [densityMeasure_powerProdPdf_eq hα₁ hα₂]
  exact (integrable_rpow_densityMeasure_powerPdf hα₂ hq).comp_snd
    (μ := densityMeasure volume (powerPdf α₁))

private lemma integral_fst_rpow_powerProd {α₁ α₂ q : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hq : -α₁ < q) :
    ∫ z : ℝ × ℝ, z.1 ^ q ∂(densityMeasure volume (powerProdPdf α₁ α₂)) = α₁ / (α₁ + q) := by
  have : IsProbabilityMeasure (densityMeasure volume (powerPdf α₁)) :=
    isProbabilityMeasure_densityMeasure_powerPdf hα₁
  have : IsProbabilityMeasure (densityMeasure volume (powerPdf α₂)) :=
    isProbabilityMeasure_densityMeasure_powerPdf hα₂
  rw [densityMeasure_powerProdPdf_eq hα₁ hα₂,
    integral_prod _ ((integrable_rpow_densityMeasure_powerPdf hα₁ hq).comp_fst
      (ν := densityMeasure volume (powerPdf α₂)))]
  simp only [integral_const, probReal_univ, one_smul,
    integral_rpow_densityMeasure_powerPdf hα₁ hq]

private lemma integral_snd_rpow_powerProd {α₁ α₂ q : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hq : -α₂ < q) :
    ∫ z : ℝ × ℝ, z.2 ^ q ∂(densityMeasure volume (powerProdPdf α₁ α₂)) = α₂ / (α₂ + q) := by
  have : IsProbabilityMeasure (densityMeasure volume (powerPdf α₁)) :=
    isProbabilityMeasure_densityMeasure_powerPdf hα₁
  have : IsProbabilityMeasure (densityMeasure volume (powerPdf α₂)) :=
    isProbabilityMeasure_densityMeasure_powerPdf hα₂
  rw [densityMeasure_powerProdPdf_eq hα₁ hα₂,
    integral_prod _ ((integrable_rpow_densityMeasure_powerPdf hα₂ hq).comp_snd
      (μ := densityMeasure volume (powerPdf α₁)))]
  simp only [integral_const, probReal_univ, one_smul,
    integral_rpow_densityMeasure_powerPdf hα₂ hq]

private lemma integrable_one_powerProd {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (densityMeasure volume (powerProdPdf α₁ α₂)) := by
  have : IsProbabilityMeasure (densityMeasure volume (powerProdPdf α₁ α₂)) :=
    isProbabilityMeasure_densityMeasure_powerProdPdf hα₁ hα₂
  exact integrable_const (1 : ℝ)

private lemma integrable_fst_powerProd {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    Integrable (fun z : ℝ × ℝ ↦ z.1) (densityMeasure volume (powerProdPdf α₁ α₂)) := by
  simpa using integrable_fst_rpow_powerProd hα₁ hα₂ (q := 1) (by linarith)

private lemma integrable_snd_powerProd {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    Integrable (fun z : ℝ × ℝ ↦ z.2) (densityMeasure volume (powerProdPdf α₁ α₂)) := by
  simpa using integrable_snd_rpow_powerProd hα₁ hα₂ (q := 1) (by linarith)

private lemma integrable_fst_sq_powerProd {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (densityMeasure volume (powerProdPdf α₁ α₂)) := by
  simpa using integrable_fst_rpow_powerProd hα₁ hα₂ (q := 2) (by linarith)

private lemma integrable_snd_sq_powerProd {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (densityMeasure volume (powerProdPdf α₁ α₂)) := by
  simpa using integrable_snd_rpow_powerProd hα₁ hα₂ (q := 2) (by linarith)

private lemma integral_fst_powerProd {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∫ z : ℝ × ℝ, z.1 ∂(densityMeasure volume (powerProdPdf α₁ α₂)) = α₁ / (α₁ + 1) := by
  simpa using integral_fst_rpow_powerProd hα₁ hα₂ (q := 1) (by linarith)

private lemma integral_snd_powerProd {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∫ z : ℝ × ℝ, z.2 ∂(densityMeasure volume (powerProdPdf α₁ α₂)) = α₂ / (α₂ + 1) := by
  simpa using integral_snd_rpow_powerProd hα₁ hα₂ (q := 1) (by linarith)

private lemma integral_fst_sq_powerProd {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∫ z : ℝ × ℝ, z.1 ^ 2 ∂(densityMeasure volume (powerProdPdf α₁ α₂)) = α₁ / (α₁ + 2) := by
  simpa using integral_fst_rpow_powerProd hα₁ hα₂ (q := 2) (by linarith)

private lemma integral_snd_sq_powerProd {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∫ z : ℝ × ℝ, z.2 ^ 2 ∂(densityMeasure volume (powerProdPdf α₁ α₂)) = α₂ / (α₂ + 2) := by
  simpa using integral_snd_rpow_powerProd hα₁ hα₂ (q := 2) (by linarith)

/-- **Example 5.1.2 BSEE constants (`Paper5.tex:811`)**:
`c_{0,i} = E[Z_i] / E[Z_i²] = (α_i + 2) / (α_i + 1)` (`i = 1, 2`). -/
theorem power_bsee_constants {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    let c₀ : ℝ × ℝ := ((α₁ + 2) / (α₁ + 1), (α₂ + 2) / (α₂ + 1))
    c₀.1 = (∫ z : ℝ × ℝ, z.1 ∂(densityMeasure volume (powerProdPdf α₁ α₂))) /
      (∫ z : ℝ × ℝ, z.1 ^ 2 ∂(densityMeasure volume (powerProdPdf α₁ α₂))) ∧
    c₀.2 = (∫ z : ℝ × ℝ, z.2 ∂(densityMeasure volume (powerProdPdf α₁ α₂))) /
      (∫ z : ℝ × ℝ, z.2 ^ 2 ∂(densityMeasure volume (powerProdPdf α₁ α₂))) := by
  dsimp only
  rw [integral_fst_powerProd hα₁ hα₂, integral_fst_sq_powerProd hα₁ hα₂,
    integral_snd_powerProd hα₁ hα₂, integral_snd_sq_powerProd hα₁ hα₂]
  refine ⟨?_, ?_⟩
  · field_simp [hα₁.ne', (show α₁ + 1 ≠ 0 by linarith), (show α₁ + 2 ≠ 0 by linarith)]
  · field_simp [hα₂.ne', (show α₂ + 1 ≠ 0 by linarith), (show α₂ + 2 ≠ 0 by linarith)]

private lemma power_scaleIre_integrable {p₁ p₂ α₁ α₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (c₀ : ℝ × ℝ) (α : ℝ) {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2) :
    Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α x))
      (scaleMeasure (powerProdPdf α₁ α₂) θ) :=
  scaleIre_integrable_weightedSqLoss hp₁ hp₂ (powerProdPdf_nonneg hα₁ hα₂)
    (measurable_powerProdPdf α₁ α₂) c₀ α hθ₁ hθ₂
    (integrable_one_powerProd hα₁ hα₂) (integrable_fst_sq_powerProd hα₁ hα₂)
    (integrable_snd_sq_powerProd hα₁ hα₂)

/-- Optimality of the BSEE `scaleEquivEst ((α₁ + 2) / (α₁ + 1), (α₂ + 2) / (α₂ + 1))` among all
scale-equivariant estimators for the independent power-function scale family. -/
theorem power_bsee_minimizes_scale_risk {p₁ p₂ α₁ α₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2)
    {δ : ℝ × ℝ → ℝ × ℝ} (hδ : IsScaleEquivariant δ) :
    densityRisk (scaleMeasure (powerProdPdf α₁ α₂)) (weightedSqLoss p₁ p₂)
        (scaleEquivEst ((α₁ + 2) / (α₁ + 1), (α₂ + 2) / (α₂ + 1))) θ ≤
      densityRisk (scaleMeasure (powerProdPdf α₁ α₂)) (weightedSqLoss p₁ p₂) δ θ := by
  have hc := power_bsee_constants hα₁ hα₂
  have hmeas_scale : Measurable (scalePdf (powerProdPdf α₁ α₂) θ) := by
    have h_eq : scalePdf (powerProdPdf α₁ α₂) θ =
        fun x : ℝ × ℝ ↦ (1 / (θ.1 * θ.2)) * powerProdPdf α₁ α₂ (x.1 / θ.1, x.2 / θ.2) :=
      funext fun x ↦ scalePdf_def _ _ _
    rw [h_eq]
    exact measurable_const.mul ((measurable_powerProdPdf α₁ α₂).comp
      ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _)))
  have hsupp : ∀ᵐ x ∂(scaleMeasure (powerProdPdf α₁ α₂) θ), 0 < x.1 ∧ 0 < x.2 := by
    rw [scaleMeasure_def, densityMeasure_def, ae_withDensity_iff hmeas_scale.ennreal_ofReal]
    refine ae_of_all _ fun x hne ↦ ?_
    have hpos : 0 < scalePdf (powerProdPdf α₁ α₂) θ x := by
      by_contra hle; push Not at hle; exact hne (ENNReal.ofReal_of_nonpos hle)
    by_contra hnot
    have hzero : scalePdf (powerProdPdf α₁ α₂) θ x = 0 := by
      rw [scalePdf_def]
      by_cases hx1 : 0 < x.1 / θ.1 ∧ x.1 / θ.1 < 1
      · have hx2 : ¬ (0 < x.2 / θ.2 ∧ x.2 / θ.2 < 1) := fun h ↦
          hnot ⟨(div_pos_iff_of_pos_right hθ₁).1 hx1.1, (div_pos_iff_of_pos_right hθ₂).1 h.1⟩
        simp [powerProdPdf_def, powerPdf_def, hx2]
      · simp [powerProdPdf_def, powerPdf_def, hx1]
    linarith
  exact bsee_minimizes_scale_risk hp₁ hp₂ (measurable_powerProdPdf α₁ α₂) hθ₁ hθ₂ hc.1 hc.2
    (by rw [integral_fst_sq_powerProd hα₁ hα₂]; positivity)
    (by rw [integral_snd_sq_powerProd hα₁ hα₂]; positivity)
    (integrable_fst_powerProd hα₁ hα₂) (integrable_snd_powerProd hα₁ hα₂)
    (integrable_fst_sq_powerProd hα₁ hα₂) (integrable_snd_sq_powerProd hα₁ hα₂)
    (fun d ↦ by
      rw [show scaleEquivEst d = scaleIre p₁ p₂ d 1 by rw [scaleIre_def, mixedEstimator_one]]
      exact power_scaleIre_integrable hp₁ hp₂ hα₁ hα₂ d 1 hθ₁ hθ₂)
    hsupp hδ

end PowerScaleDensity

/-! ### Ratio Density `f_Z`, Conditional Moments `h₁, h₂`, and Likelihood Ratio (`Paper5.tex`) -/

section PowerConditionalMoments

/-- Marginal p.d.f. `f_Z(z) = (α₁ α₂ / (α₁ + α₂)) z^{α₂ - 1} (min {1, 1/z})^{α₁ + α₂}`
of `Z = Z₂ / Z₁` (`Paper5.tex:812`). -/
noncomputable def powerRatioPdf (α₁ α₂ z : ℝ) : ℝ :=
  if 0 < z then (α₁ * α₂ / (α₁ + α₂)) * z ^ (α₂ - 1) * (min 1 (1 / z)) ^ (α₁ + α₂) else 0

theorem powerRatioPdf_def (α₁ α₂ z : ℝ) :
    powerRatioPdf α₁ α₂ z =
      if 0 < z then (α₁ * α₂ / (α₁ + α₂)) * z ^ (α₂ - 1) * (min 1 (1 / z)) ^ (α₁ + α₂)
      else 0 := by
  unfold powerRatioPdf; rfl

/-- First conditional moment `h₁(z) = E[Z₁ | Z = z] = ((α₁ + α₂) / (α₁ + α₂ + 1)) min {1, 1/z}`
(`Paper5.tex:817`). -/
noncomputable def powerH1 (α₁ α₂ z : ℝ) : ℝ :=
  ((α₁ + α₂) / (α₁ + α₂ + 1)) * min 1 (1 / z)

theorem powerH1_def (α₁ α₂ z : ℝ) :
    powerH1 α₁ α₂ z = ((α₁ + α₂) / (α₁ + α₂ + 1)) * min 1 (1 / z) := by
  unfold powerH1; rfl

/-- Second conditional moment
`h₂(z) = E[Z₁² | Z = z] = ((α₁ + α₂) / (α₁ + α₂ + 2)) (min {1, 1/z})²` (`Paper5.tex:818`). -/
noncomputable def powerH2 (α₁ α₂ z : ℝ) : ℝ :=
  ((α₁ + α₂) / (α₁ + α₂ + 2)) * (min 1 (1 / z)) ^ 2

theorem powerH2_def (α₁ α₂ z : ℝ) :
    powerH2 α₁ α₂ z = ((α₁ + α₂) / (α₁ + α₂ + 2)) * (min 1 (1 / z)) ^ 2 := by
  unfold powerH2; rfl

theorem powerRatioPdf_pos_of_pos {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) :
    0 < powerRatioPdf α₁ α₂ z := by
  rw [powerRatioPdf_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn)]
  have hmin : 0 < min 1 (1 / z) := lt_min zero_lt_one (one_div_pos.2 hz)
  have h12 : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hz _))
    (Real.rpow_pos_of_pos hmin _)

theorem powerRatioPdf_nonneg {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (z : ℝ) :
    0 ≤ powerRatioPdf α₁ α₂ z := by
  by_cases hz : 0 < z
  · exact (powerRatioPdf_pos_of_pos hα₁ hα₂ hz).le
  · simp [powerRatioPdf_def, hz]

theorem measurable_powerRatioPdf (α₁ α₂ : ℝ) : Measurable (powerRatioPdf α₁ α₂) :=
  Measurable.ite measurableSet_Ioi
    ((measurable_const.mul (measurable_id.pow_const _)).mul
      ((measurable_const.min (measurable_const.div measurable_id)).pow_const _))
    measurable_const

theorem powerH1_pos_of_pos {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) :
    0 < powerH1 α₁ α₂ z := by
  rw [powerH1_def]
  have hmin : 0 < min 1 (1 / z) := lt_min zero_lt_one (one_div_pos.2 hz)
  have h12 : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  positivity

theorem powerH1_nonneg {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) :
    0 ≤ powerH1 α₁ α₂ z :=
  (powerH1_pos_of_pos hα₁ hα₂ hz).le

theorem measurable_powerH1 (α₁ α₂ : ℝ) : Measurable (powerH1 α₁ α₂) :=
  measurable_const.mul (measurable_const.min (measurable_const.div measurable_id))

theorem powerH2_pos_of_pos {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) :
    0 < powerH2 α₁ α₂ z := by
  rw [powerH2_def]
  have hmin : 0 < min 1 (1 / z) := lt_min zero_lt_one (one_div_pos.2 hz)
  have h12 : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  positivity

theorem powerH2_nonneg {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (z : ℝ) :
    0 ≤ powerH2 α₁ α₂ z := by
  rw [powerH2_def]
  have h12 : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  exact mul_nonneg (by positivity) (sq_nonneg _)

theorem measurable_powerH2 (α₁ α₂ : ℝ) : Measurable (powerH2 α₁ α₂) :=
  measurable_const.mul ((measurable_const.min (measurable_const.div measurable_id)).pow_const 2)

private lemma powerH1_mul_ratio_of_pos {α₁ α₂ z : ℝ} (hz : 0 < z) :
    powerH1 α₁ α₂ z * powerRatioPdf α₁ α₂ z =
      (((α₁ + α₂) / (α₁ + α₂ + 1)) * (α₁ * α₂ / (α₁ + α₂))) *
        (min 1 (1 / z)) ^ (α₁ + α₂ + (1 : ℕ)) * z ^ (α₂ - 1) := by
  rw [powerH1_def, powerRatioPdf_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn)]
  have hM : 0 < min 1 (1 / z) := lt_min zero_lt_one (one_div_pos.2 hz)
  have hpow : min 1 (1 / z) * (min 1 (1 / z)) ^ (α₁ + α₂) =
      (min 1 (1 / z)) ^ (α₁ + α₂ + (1 : ℕ)) := by
    rw [Nat.cast_one, Real.rpow_add hM, Real.rpow_add hM, Real.rpow_add hM, Real.rpow_one]; ring
  calc ((α₁ + α₂) / (α₁ + α₂ + 1)) * min 1 (1 / z) *
        ((α₁ * α₂ / (α₁ + α₂)) * z ^ (α₂ - 1) * (min 1 (1 / z)) ^ (α₁ + α₂))
      = (((α₁ + α₂) / (α₁ + α₂ + 1)) * (α₁ * α₂ / (α₁ + α₂))) *
          (min 1 (1 / z) * (min 1 (1 / z)) ^ (α₁ + α₂)) * z ^ (α₂ - 1) := by ring
    _ = _ := by rw [hpow]

private lemma powerH2_mul_ratio_of_pos {α₁ α₂ z : ℝ} (hz : 0 < z) :
    powerH2 α₁ α₂ z * powerRatioPdf α₁ α₂ z =
      (((α₁ + α₂) / (α₁ + α₂ + 2)) * (α₁ * α₂ / (α₁ + α₂))) *
        (min 1 (1 / z)) ^ (α₁ + α₂ + (2 : ℕ)) * z ^ (α₂ - 1) := by
  rw [powerH2_def, powerRatioPdf_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn)]
  have hpow : (min 1 (1 / z)) ^ 2 * (min 1 (1 / z)) ^ (α₁ + α₂) =
      (min 1 (1 / z)) ^ (α₁ + α₂ + (2 : ℕ)) := by
    rw [← Real.rpow_natCast (min 1 (1 / z)) 2,
      ← Real.rpow_add (lt_min zero_lt_one (one_div_pos.2 hz))]
    congr 1; push_cast; ring
  calc ((α₁ + α₂) / (α₁ + α₂ + 2)) * (min 1 (1 / z)) ^ 2 *
        ((α₁ * α₂ / (α₁ + α₂)) * z ^ (α₂ - 1) * (min 1 (1 / z)) ^ (α₁ + α₂))
      = (((α₁ + α₂) / (α₁ + α₂ + 2)) * (α₁ * α₂ / (α₁ + α₂))) *
          ((min 1 (1 / z)) ^ 2 * (min 1 (1 / z)) ^ (α₁ + α₂)) * z ^ (α₂ - 1) := by ring
    _ = _ := by rw [hpow]

private lemma integrableOn_and_integral_u_rpow_powerProdPdf {α₁ α₂ z : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (k + 1) * powerProdPdf α₁ α₂ (u, u * z)) (Ioi 0) volume ∧
      ∫ u in Ioi (0 : ℝ), u ^ (k + 1) * powerProdPdf α₁ α₂ (u, u * z) =
        α₁ * α₂ * z ^ (α₂ - 1) *
          ((min 1 (1 / z)) ^ (α₁ + α₂ + (k : ℝ)) / (α₁ + α₂ + (k : ℝ))) := by
  set M : ℝ := min 1 (1 / z)
  have hM_pos : 0 < M := lt_min zero_lt_one (one_div_pos.2 hz)
  have hs : -1 < α₁ + α₂ + (k : ℝ) - 1 := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have h_eq : ∀ u ∈ Ioi (0 : ℝ),
      u ^ (k + 1) * powerProdPdf α₁ α₂ (u, u * z) =
        (Ioo (0 : ℝ) M).indicator
          (fun u : ℝ ↦ α₁ * α₂ * z ^ (α₂ - 1) * u ^ (α₁ + α₂ + (k : ℝ) - 1)) u := by
    intro u hu
    have hu_pos : 0 < u := hu
    by_cases huM : u ∈ Ioo (0 : ℝ) M
    · have hu1 : u < 1 := huM.2.trans_le (min_le_left _ _)
      have huz1 : u * z < 1 := (lt_div_iff₀ hz).1 (huM.2.trans_le (min_le_right _ _))
      rw [indicator_of_mem huM, powerProdPdf_def, powerPdf_def, powerPdf_def,
        ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hu_pos, hu1⟩ hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨mul_pos hu_pos hz, huz1⟩ hn),
        Real.mul_rpow hu_pos.le hz.le, ← Real.rpow_natCast u (k + 1)]
      have hpow : u ^ ((k + 1 : ℕ) : ℝ) * u ^ (α₁ - 1) * u ^ (α₂ - 1) =
          u ^ (α₁ + α₂ + (k : ℝ) - 1) := by
        rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]; congr 1; push_cast; ring
      calc u ^ ((k + 1 : ℕ) : ℝ) * ((α₁ * u ^ (α₁ - 1)) * (α₂ * (u ^ (α₂ - 1) * z ^ (α₂ - 1))))
          = α₁ * α₂ * z ^ (α₂ - 1) * (u ^ ((k + 1 : ℕ) : ℝ) * u ^ (α₁ - 1) * u ^ (α₂ - 1)) := by
            ring
        _ = _ := by rw [hpow]
    · rw [indicator_of_notMem huM, powerProdPdf_def]
      have hnot : ¬ (u < 1 ∧ u * z < 1) := by
        rintro ⟨hu1, huz1⟩; exact huM ⟨hu_pos, lt_min hu1 ((lt_div_iff₀ hz).2 huz1)⟩
      by_cases hu1 : u < 1
      · have huz1 : ¬ (0 < u * z ∧ u * z < 1) := fun h ↦ hnot ⟨hu1, h.2⟩; simp [powerPdf_def, huz1]
      · have hu1' : ¬ (0 < u ∧ u < 1) := fun h ↦ hu1 h.2; simp [powerPdf_def, hu1']
  have hsub : Ioo (0 : ℝ) M ⊆ Ioi (0 : ℝ) := fun _ hx ↦ hx.1
  have hint_ind : IntegrableOn
      ((Ioo (0 : ℝ) M).indicator
        (fun u : ℝ ↦ α₁ * α₂ * z ^ (α₂ - 1) * u ^ (α₁ + α₂ + (k : ℝ) - 1))) (Ioi 0) volume := by
    rw [integrableOn_indicator_iff (s := Ioo (0 : ℝ) M) measurableSet_Ioo.nullMeasurableSet,
      inter_eq_left.2 hsub]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hM_pos).2 hs).const_mul _
  refine ⟨hint_ind.congr_fun (fun u hu ↦ (h_eq u hu).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq,
    setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.2 hsub, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hM_pos.le, integral_rpow (Or.inl hs),
    show α₁ + α₂ + (k : ℝ) - 1 + 1 = α₁ + α₂ + (k : ℝ) by ring,
    Real.zero_rpow (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith), sub_zero]

theorem integrableOn_powerH1_u {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) :
    IntegrableOn (fun u : ℝ ↦ u ^ 2 * powerProdPdf α₁ α₂ (u, u * z)) (Ioi 0) volume :=
  (integrableOn_and_integral_u_rpow_powerProdPdf hα₁ hα₂ hz 1).1

/-- Conditional expectation identity `∫₀^∞ u² f(u, u z) du = h₁(z) f_Z(z)` for `z > 0`
(`Paper5.tex:817`). -/
theorem integral_powerH1_u {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) :
    ∫ u in Ioi (0 : ℝ), u ^ 2 * powerProdPdf α₁ α₂ (u, u * z) =
      powerH1 α₁ α₂ z * powerRatioPdf α₁ α₂ z := by
  have h := (integrableOn_and_integral_u_rpow_powerProdPdf hα₁ hα₂ hz 1).2
  simp only [Nat.cast_one] at h
  rw [h, powerH1_mul_ratio_of_pos hz, Nat.cast_one]
  field_simp [(add_pos hα₁ hα₂).ne', (show α₁ + α₂ + 1 ≠ 0 by linarith)]

theorem integrableOn_powerH2_u {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) :
    IntegrableOn (fun u : ℝ ↦ u ^ 3 * powerProdPdf α₁ α₂ (u, u * z)) (Ioi 0) volume :=
  (integrableOn_and_integral_u_rpow_powerProdPdf hα₁ hα₂ hz 2).1

/-- Conditional expectation identity `∫₀^∞ u³ f(u, u z) du = h₂(z) f_Z(z)` for `z > 0`
(`Paper5.tex:818`). -/
theorem integral_powerH2_u {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) :
    ∫ u in Ioi (0 : ℝ), u ^ 3 * powerProdPdf α₁ α₂ (u, u * z) =
      powerH2 α₁ α₂ z * powerRatioPdf α₁ α₂ z := by
  have h := (integrableOn_and_integral_u_rpow_powerProdPdf hα₁ hα₂ hz 2).2
  simp only [Nat.cast_ofNat] at h
  rw [h, powerH2_mul_ratio_of_pos hz, Nat.cast_ofNat]
  field_simp [(add_pos hα₁ hα₂).ne', (show α₁ + α₂ + 2 ≠ 0 by linarith)]

private lemma min_one_inv_mul_div_min_one_inv_eq {θ z : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hz : 0 < z) :
    min 1 (1 / (θ * z)) / min 1 (1 / z) = max 1 (min z (1 / θ)) := by
  by_cases hz1 : z ≤ 1
  · rw [min_eq_left ((one_le_div (mul_pos hθ0 hz)).2 (by nlinarith)),
      min_eq_left ((one_le_div hz).2 hz1), div_one, max_eq_left ((min_le_left _ _).trans hz1)]
  · push Not at hz1
    rw [min_eq_right ((div_le_one hz).2 hz1.le)]
    by_cases hθz1 : θ * z ≤ 1
    · rw [min_eq_left ((one_le_div (mul_pos hθ0 hz)).2 hθz1), one_div_one_div,
        min_eq_left ((le_div_iff₀ hθ0).2 (by linarith [mul_comm θ z])), max_eq_right hz1.le]
    · push Not at hθz1
      rw [min_eq_right ((div_le_one (mul_pos hθ0 hz)).2 hθz1.le),
        min_eq_right ((div_le_iff₀ hθ0).2 (by linarith [mul_comm θ z])),
        max_eq_right ((one_le_div hθ0).2 hθ1.le)]
      field_simp [hθ0.ne', hz.ne']

/-- **Lemma 5.1 (a) likelihood-ratio monotonicity on `(0, ∞)` (`Paper5.tex:818`)**:
For `0 < θ < 1`, `z ↦ h₂(θ z) f_Z(θ z) / (h₂(z) f_Z(z))` is increasing on `(0, ∞)`. -/
theorem power_likelihoodRatio_monotoneOn_Ioi {α₁ α₂ θ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    MonotoneOn
      (fun z : ℝ ↦ (powerH2 α₁ α₂ (θ * z) * powerRatioPdf α₁ α₂ (θ * z)) /
        (powerH2 α₁ α₂ z * powerRatioPdf α₁ α₂ z))
      (Ioi 0) := by
  have h_eq : ∀ z ∈ Ioi (0 : ℝ),
      (powerH2 α₁ α₂ (θ * z) * powerRatioPdf α₁ α₂ (θ * z)) /
        (powerH2 α₁ α₂ z * powerRatioPdf α₁ α₂ z) =
      θ ^ (α₂ - 1) * (max 1 (min z (1 / θ))) ^ (α₁ + α₂ + 2) := by
    intro z hz
    have hz_pos : 0 < z := hz
    have hθz_pos : 0 < θ * z := mul_pos hθ0 hz_pos
    have hM1 : 0 < min 1 (1 / z) := lt_min zero_lt_one (one_div_pos.2 hz_pos)
    have hM2 : 0 < min 1 (1 / (θ * z)) := lt_min zero_lt_one (one_div_pos.2 hθz_pos)
    have hc_ne : ((α₁ + α₂) / (α₁ + α₂ + 2)) * (α₁ * α₂ / (α₁ + α₂)) ≠ 0 := by
      have h12 : 0 < α₁ + α₂ := add_pos hα₁ hα₂; positivity
    rw [powerH2_mul_ratio_of_pos hθz_pos, powerH2_mul_ratio_of_pos hz_pos, Nat.cast_ofNat]
    calc (((α₁ + α₂) / (α₁ + α₂ + 2)) * (α₁ * α₂ / (α₁ + α₂)) *
            (min 1 (1 / (θ * z))) ^ (α₁ + α₂ + 2) * (θ * z) ^ (α₂ - 1)) /
          (((α₁ + α₂) / (α₁ + α₂ + 2)) * (α₁ * α₂ / (α₁ + α₂)) *
            (min 1 (1 / z)) ^ (α₁ + α₂ + 2) * z ^ (α₂ - 1))
        = ((θ * z) ^ (α₂ - 1) / z ^ (α₂ - 1)) *
            ((min 1 (1 / (θ * z))) ^ (α₁ + α₂ + 2) / (min 1 (1 / z)) ^ (α₁ + α₂ + 2)) := by
          rw [show ∀ a b c : ℝ, a * b * c = a * (c * b) from fun _ _ _ ↦ by ring,
            mul_assoc (((α₁ + α₂) / (α₁ + α₂ + 2)) * (α₁ * α₂ / (α₁ + α₂))),
            mul_div_mul_left _ _ hc_ne]
          ring
      _ = θ ^ (α₂ - 1) * (max 1 (min z (1 / θ))) ^ (α₁ + α₂ + 2) := by
          rw [Real.mul_rpow hθ0.le hz_pos.le,
            mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hz_pos _).ne',
            ← Real.div_rpow hM2.le hM1.le, min_one_inv_mul_div_min_one_inv_eq hθ0 hθ1 hz_pos]
  intro z₁ hz₁ z₂ hz₂ hle
  dsimp only
  rw [h_eq z₁ hz₁, h_eq z₂ hz₂]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _))
      (max_le_max le_rfl (min_le_min hle le_rfl)) (by linarith))
    (Real.rpow_nonneg hθ0.le _)

/-- **Lemma 5.1 (a) likelihood-ratio monotonicity on `(0, c_{0,1} / c_{0,2}]`
(`Paper5.tex:818`)**. -/
theorem power_likelihoodRatio_monotoneOn_Ioc {α₁ α₂ θ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (c₀ : ℝ × ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    MonotoneOn
      (fun z : ℝ ↦ (powerH2 α₁ α₂ (θ * z) * powerRatioPdf α₁ α₂ (θ * z)) /
        (powerH2 α₁ α₂ z * powerRatioPdf α₁ α₂ z))
      (Ioc 0 (c₀.1 / c₀.2)) :=
  (power_likelihoodRatio_monotoneOn_Ioi hα₁ hα₂ hθ0 hθ1).mono fun _ hz ↦ hz.1

end PowerConditionalMoments

/-! ### Closed-Form Kernel `k(t, λ)`, Monotonicity, Continuity, and `α(λ) → -∞` (`Paper5.tex`) -/

section PowerKernelAndAlpha

/-- **Example 5.1.2 closed-form kernel (`Paper5.tex:819`)**:
`k(t, λ) = ((λ - 1)(α₁ + α₂ + 2) / ((1 - t)(α₁ + α₂ + 1))) max {1, c_{0,1} t / (c_{0,2} λ)}`
for `t ∈ (0, 1)` and `λ ≥ 1`. -/
theorem power_scaleKernel_eq {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {lam : ℝ} (hlam : 1 ≤ lam) :
    scaleKernel (powerH1 α₁ α₂) (powerH2 α₁ α₂) c₀ t lam =
      ((lam - 1) * (α₁ + α₂ + 2) / ((1 - t) * (α₁ + α₂ + 1))) *
        max 1 (c₀.1 * t / (c₀.2 * lam)) := by
  have ht0 : 0 < t := ht.1
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  set z : ℝ := c₀.1 * t / (c₀.2 * lam)
  have hz : 0 < z := by dsimp [z]; positivity
  set M : ℝ := min 1 (1 / z)
  have hM_pos : 0 < M := lt_min zero_lt_one (one_div_pos.2 hz)
  have hinvM : 1 / M = max 1 z := by
    by_cases hz1 : z ≤ 1
    · rw [show M = 1 from min_eq_left ((one_le_div hz).2 hz1), div_one, max_eq_left hz1]
    · push Not at hz1
      rw [show M = 1 / z from min_eq_right ((div_le_one hz).2 hz1.le),
        one_div_one_div, max_eq_right hz1.le]
  rw [scaleKernel_eq_def, powerH1_def, powerH2_def,
    show min 1 (1 / (c₀.1 * t / (c₀.2 * lam))) = M from rfl, ← hinvM]
  field_simp [(add_pos hα₁ hα₂).ne', (show α₁ + α₂ + 1 ≠ 0 by linarith),
    (show α₁ + α₂ + 2 ≠ 0 by linarith), (sub_pos.2 ht.2).ne', hM_pos.ne']

/-- Monotonicity of `k(t, λ)` in `t ∈ (0, 1)` for fixed `λ ≥ 1` (`Paper5.tex:820`). -/
theorem power_scaleKernel_monotoneOn_t {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    MonotoneOn (fun t : ℝ ↦ scaleKernel (powerH1 α₁ α₂) (powerH2 α₁ α₂) c₀ t lam)
      (Ioo 0 1) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [power_scaleKernel_eq hα₁ hα₂ hc₀₁ hc₀₂ ht₁ hlam,
    power_scaleKernel_eq hα₁ hα₂ hc₀₁ hc₀₂ ht₂ hlam]
  have hnum_nn : 0 ≤ (lam - 1) * (α₁ + α₂ + 2) := by
    have : 0 ≤ lam - 1 := sub_nonneg.2 hlam; positivity
  have hden₁ : 0 < (1 - t₁) * (α₁ + α₂ + 1) := by
    have : 0 < 1 - t₁ := sub_pos.2 ht₁.2; positivity
  have hden₂ : 0 < (1 - t₂) * (α₁ + α₂ + 1) := by
    have : 0 < 1 - t₂ := sub_pos.2 ht₂.2; positivity
  exact mul_le_mul
    (div_le_div_of_nonneg_left hnum_nn hden₂
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hle 1) (by linarith)))
    (max_le_max le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hc₀₁.le)
      (mul_pos hc₀₂ hlam_pos).le))
    (zero_le_one.trans (le_max_left _ _)) (div_nonneg hnum_nn hden₂.le)

/-- Monotonicity of `k(t, λ)` in `λ ∈ [1, ∞)` for fixed `t ∈ (0, 1)` (`Paper5.tex:820`). -/
theorem power_scaleKernel_monotoneOn_lam {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (fun lam : ℝ ↦ scaleKernel (powerH1 α₁ α₂) (powerH2 α₁ α₂) c₀ t lam)
      (Ici 1) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  dsimp only
  rw [power_scaleKernel_eq hα₁ hα₂ hc₀₁ hc₀₂ ht hlam₁,
    power_scaleKernel_eq hα₁ hα₂ hc₀₁ hc₀₂ ht hlam₂]
  have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans_le hlam₁
  have hc_pos : 0 < (α₁ + α₂ + 2) / ((1 - t) * (α₁ + α₂ + 1)) := by
    have : 0 < 1 - t := sub_pos.2 ht.2; positivity
  have h_rewrite : ∀ lam : ℝ, 1 ≤ lam →
      ((lam - 1) * (α₁ + α₂ + 2) / ((1 - t) * (α₁ + α₂ + 1))) *
        max 1 (c₀.1 * t / (c₀.2 * lam)) =
      ((α₁ + α₂ + 2) / ((1 - t) * (α₁ + α₂ + 1))) *
        max (lam - 1) ((c₀.1 * t / c₀.2) * (1 - 1 / lam)) := by
    intro lam hlam
    have hlam_p : 0 < lam := zero_lt_one.trans_le hlam
    rw [show ((lam - 1) * (α₁ + α₂ + 2) / ((1 - t) * (α₁ + α₂ + 1))) *
          max 1 (c₀.1 * t / (c₀.2 * lam)) =
        ((α₁ + α₂ + 2) / ((1 - t) * (α₁ + α₂ + 1))) *
          ((lam - 1) * max 1 (c₀.1 * t / (c₀.2 * lam))) by ring,
      mul_max_of_nonneg _ _ (sub_nonneg.2 hlam), mul_one]
    congr 2; field_simp [hc₀₂.ne', hlam_p.ne']
  rw [h_rewrite lam₁ hlam₁, h_rewrite lam₂ hlam₂]
  have hct_pos : 0 < c₀.1 * t / c₀.2 := by have : 0 < t := ht.1; positivity
  exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hle 1)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (one_div_le_one_div_of_le hlam₁_pos hle) 1)
      hct_pos.le)) hc_pos.le

private lemma powerH1_mul_ratio_le {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) :
    powerH1 α₁ α₂ z * powerRatioPdf α₁ α₂ z ≤
      ((α₁ + α₂) / (α₁ + α₂ + 1)) * (α₁ * α₂ / (α₁ + α₂)) * z ^ (α₂ - 1) := by
  rw [powerH1_mul_ratio_of_pos hz]
  have hM_pow : (min 1 (1 / z)) ^ (α₁ + α₂ + (1 : ℕ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow (le_min zero_le_one (one_div_nonneg.2 hz.le))
      (min_le_left _ _) (by positivity)
  have h12 : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_pow (by positivity))
    (Real.rpow_nonneg hz.le _)).trans_eq (by ring)

private lemma powerH2_mul_ratio_le {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) :
    powerH2 α₁ α₂ z * powerRatioPdf α₁ α₂ z ≤
      ((α₁ + α₂) / (α₁ + α₂ + 2)) * (α₁ * α₂ / (α₁ + α₂)) * z ^ (α₂ - 1) := by
  rw [powerH2_mul_ratio_of_pos hz]
  have hM_pow : (min 1 (1 / z)) ^ (α₁ + α₂ + (2 : ℕ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow (le_min zero_le_one (one_div_nonneg.2 hz.le))
      (min_le_left _ _) (by positivity)
  have h12 : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_pow (by positivity))
    (Real.rpow_nonneg hz.le _)).trans_eq (by ring)

private lemma power_tilt_den_integrableOn_and_pos {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun s : ℝ ↦
      (1 - s) ^ 2 * powerH2 α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) *
        powerRatioPdf α₁ α₂ (c₀.1 * s / (c₀.2 * lam))) (Ioo 0 1) volume ∧
      0 < ∫ s in Ioo (0 : ℝ) 1,
        (1 - s) ^ 2 * powerH2 α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) *
          powerRatioPdf α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) := by
  let C : ℝ := ((α₁ + α₂) / (α₁ + α₂ + 2)) * (α₁ * α₂ / (α₁ + α₂)) *
    (c₀.1 / (c₀.2 * lam)) ^ (α₂ - 1)
  have harg : Measurable (fun s : ℝ ↦ c₀.1 * s / (c₀.2 * lam)) :=
    (measurable_const.mul measurable_id).div_const _
  have hint_dom : IntegrableOn (fun s : ℝ ↦ C * s ^ (α₂ - 1)) (Ioo 0 1) volume :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)).const_mul C
  have hint : IntegrableOn (fun s : ℝ ↦
      (1 - s) ^ 2 * powerH2 α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) *
        powerRatioPdf α₁ α₂ (c₀.1 * s / (c₀.2 * lam))) (Ioo 0 1) volume := by
    refine hint_dom.mono'
      ((((measurable_const.sub measurable_id).pow_const 2).mul
        ((measurable_powerH2 α₁ α₂).comp harg)).mul
        ((measurable_powerRatioPdf α₁ α₂).comp harg)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_pos : 0 < s := hs.1
    set z : ℝ := c₀.1 * s / (c₀.2 * lam)
    have hz_pos : 0 < z := by dsimp [z]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (powerH2_nonneg hα₁ hα₂ z))
      (powerRatioPdf_nonneg hα₁ hα₂ z)), mul_assoc]
    have hmul := mul_le_mul (by nlinarith [hs.1, hs.2] : (1 - s) ^ 2 ≤ 1)
      (powerH2_mul_ratio_le hα₁ hα₂ hz_pos)
      (mul_nonneg (powerH2_nonneg hα₁ hα₂ z) (powerRatioPdf_nonneg hα₁ hα₂ z)) zero_le_one
    have hz_rpow : z ^ (α₂ - 1) = (c₀.1 / (c₀.2 * lam)) ^ (α₂ - 1) * s ^ (α₂ - 1) := by
      have : z = (c₀.1 / (c₀.2 * lam)) * s := by dsimp [z]; ring
      rw [this, Real.mul_rpow (by positivity) hs_pos.le]
    exact hmul.trans_eq (by dsimp [C]; rw [hz_rpow]; ring)
  refine ⟨hint, ?_⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun s ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (powerH2_nonneg hα₁ hα₂ _))
      (powerRatioPdf_nonneg hα₁ hα₂ _)) hint]
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun s : ℝ ↦
      (1 - s) ^ 2 * powerH2 α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) *
        powerRatioPdf α₁ α₂ (c₀.1 * s / (c₀.2 * lam))) := fun s hs ↦ by
    have hs_pos : 0 < s := hs.1
    have hz_pos : 0 < c₀.1 * s / (c₀.2 * lam) := by positivity
    exact Function.mem_support.2 (mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (sub_pos.2 hs.2).ne')
        (powerH2_pos_of_pos hα₁ hα₂ hz_pos).ne')
      (powerRatioPdf_pos_of_pos hα₁ hα₂ hz_pos).ne')
  refine lt_of_lt_of_le ?_ (measure_mono (subset_inter hsub Subset.rfl))
  rw [Real.volume_Ioo]; norm_num

/-- **Likelihood-ratio and stochastic dominance for Example 5.1.2 (`Paper5.tex:818`)**. -/
theorem power_scaleTiltMeasure_isLikelihoodRatioDominated {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    {lam₁ lam₂ : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₁₂ : lam₁ < lam₂) :
    IsLikelihoodRatioDominated
        (scaleTiltPdf (powerH2 α₁ α₂) (powerRatioPdf α₁ α₂) c₀ lam₁)
        (scaleTiltPdf (powerH2 α₁ α₂) (powerRatioPdf α₁ α₂) c₀ lam₂) ∧
      IsStochasticallyDominated
        (scaleTiltMeasure (powerH2 α₁ α₂) (powerRatioPdf α₁ α₂) c₀ lam₁)
        (scaleTiltMeasure (powerH2 α₁ α₂) (powerRatioPdf α₁ α₂) c₀ lam₂) := by
  have hd1 := power_tilt_den_integrableOn_and_pos hα₁ hα₂ hc₀₁ hc₀₂ (zero_lt_one.trans_le hlam₁)
  have hd2 := power_tilt_den_integrableOn_and_pos hα₁ hα₂ hc₀₁ hc₀₂
    ((zero_lt_one.trans_le hlam₁).trans hlam₁₂)
  exact scaleTiltMeasure_isLikelihoodRatioDominated_of_monotoneOn
    (powerH2_nonneg hα₁ hα₂) (powerRatioPdf_nonneg hα₁ hα₂)
    (measurable_powerH2 α₁ α₂) (measurable_powerRatioPdf α₁ α₂) hc₀₁ hc₀₂
    (fun z hz ↦ mul_pos (powerH2_pos_of_pos hα₁ hα₂ hz.1)
      (powerRatioPdf_pos_of_pos hα₁ hα₂ hz.1))
    (fun θ hθ ↦ (power_likelihoodRatio_monotoneOn_Ioi hα₁ hα₂ hθ.1 hθ.2).mono
      fun _ hz ↦ hz.1)
    hlam₁ hlam₁₂ hd1.2 hd2.2 hd1.1 hd2.1

private lemma power_integrableOn_Ioo_B {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {lam : ℝ} (hlam : 0 < lam)
    {h_m : ℝ → ℝ} (hh_meas : Measurable h_m) (hh_nn : ∀ z, 0 < z → 0 ≤ h_m z)
    {A : ℝ} (_hA_nn : 0 ≤ A)
    (hh_bound : ∀ z > 0, h_m z * powerRatioPdf α₁ α₂ z ≤ A * z ^ (α₂ - 1)) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ (c₀.1 - c₀.2 * lam * s) ^ k *
      (h_m s * powerRatioPdf α₁ α₂ s)) (Ioo 0 (c₀.1 / (c₀.2 * lam))) volume := by
  set B : ℝ := c₀.1 / (c₀.2 * lam)
  have hB : 0 < B := div_pos hc₀₁ (mul_pos hc₀₂ hlam)
  have hint_dom : IntegrableOn (fun s : ℝ ↦ (c₀.1 ^ k * A) * s ^ (α₂ - 1)) (Ioo 0 B) volume :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hB).2 (by linarith)).const_mul _
  refine hint_dom.mono'
    (((measurable_const.sub (measurable_const.mul measurable_id)).pow_const k).mul
      (hh_meas.mul (measurable_powerRatioPdf α₁ α₂))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_pos : 0 < s := hs.1
  have hlin_pos : 0 < c₀.1 - c₀.2 * lam * s := by
    have h1 : s * (c₀.2 * lam) < c₀.1 := (lt_div_iff₀ (mul_pos hc₀₂ hlam)).1 hs.2; linarith
  have hlin_le : (c₀.1 - c₀.2 * lam * s) ^ k ≤ c₀.1 ^ k :=
    pow_le_pow_left₀ hlin_pos.le (by nlinarith [mul_pos hc₀₂ hlam]) k
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlin_pos.le k)
    (mul_nonneg (hh_nn s hs_pos) (powerRatioPdf_nonneg hα₁ hα₂ s)))]
  exact (mul_le_mul hlin_le (hh_bound s hs_pos)
    (mul_nonneg (hh_nn s hs_pos) (powerRatioPdf_nonneg hα₁ hα₂ s))
    (pow_nonneg hc₀₁.le k)).trans_eq (by ring)

private lemma power_scaleAlpha1_num_den_eq {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {lam : ℝ} (hlam : 0 < lam) :
    scaleAlpha1Num (powerProdPdf α₁ α₂) c₀ lam =
      (lam - 1) * (c₀.1 ^ 2 / (c₀.2 * lam)) *
        ∫ t in Ioo (0 : ℝ) 1,
          powerH1 α₁ α₂ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) *
            powerRatioPdf α₁ α₂ (c₀.1 * t / (c₀.2 * lam)) ∧
    scaleAlpha1Den (powerProdPdf α₁ α₂) c₀ lam =
      c₀.1 * (c₀.1 ^ 2 / (c₀.2 * lam)) *
        ∫ t in Ioo (0 : ℝ) 1,
          powerH2 α₁ α₂ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) ^ 2 *
            powerRatioPdf α₁ α₂ (c₀.1 * t / (c₀.2 * lam)) := by
  have h12 : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  let h1pos : ℝ → ℝ := fun z ↦ if 0 < z then powerH1 α₁ α₂ z else 0
  have hint1 := power_integrableOn_Ioo_B hα₁ hα₂ hc₀₁ hc₀₂ hlam (measurable_powerH1 α₁ α₂)
    (fun _ hz ↦ powerH1_nonneg hα₁ hα₂ hz) (by positivity)
    (fun _ hz ↦ powerH1_mul_ratio_le hα₁ hα₂ hz) 1
  simp only [pow_one] at hint1
  have hint1' : IntegrableOn (fun s : ℝ ↦ (c₀.1 - c₀.2 * lam * s) *
      (h1pos s * powerRatioPdf α₁ α₂ s)) (Ioo 0 (c₀.1 / (c₀.2 * lam))) volume :=
    hint1.congr_fun (fun s hs ↦ by
      dsimp [h1pos]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hs.1 hn)]) measurableSet_Ioo
  have hint2 := power_integrableOn_Ioo_B hα₁ hα₂ hc₀₁ hc₀₂ hlam (measurable_powerH2 α₁ α₂)
    (fun z _ ↦ powerH2_nonneg hα₁ hα₂ z) (by positivity)
    (fun _ hz ↦ powerH2_mul_ratio_le hα₁ hα₂ hz) 2
  have hres := scaleAlpha1_num_den_eq_integral_Ioo
    (powerProdPdf_nonneg hα₁ hα₂) (measurable_powerProdPdf α₁ α₂)
    (fun z ↦ by
      dsimp [h1pos]
      split_ifs with hz
      · exact powerH1_nonneg hα₁ hα₂ hz
      · exact le_rfl)
    (powerH2_nonneg hα₁ hα₂) (powerRatioPdf_nonneg hα₁ hα₂)
    (fun z hz ↦ by
      dsimp [h1pos]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn)]
      exact integral_powerH1_u hα₁ hα₂ hz)
    (fun z hz ↦ integral_powerH2_u hα₁ hα₂ hz)
    (fun z hz ↦ integrableOn_powerH1_u hα₁ hα₂ hz)
    (fun z hz ↦ integrableOn_powerH2_u hα₁ hα₂ hz)
    hc₀₁ hc₀₂ hlam hint1' hint2
  refine ⟨?_, hres.2⟩
  rw [hres.1]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hz_pos : 0 < c₀.1 * t / (c₀.2 * lam) := by have := ht.1; positivity
  dsimp [h1pos]
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hz_pos hn)]

private lemma power_scaleKernel_integrable {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    {lam₁ lam₂ : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 1 ≤ lam₂) :
    Integrable (fun t : ℝ ↦ scaleKernel (powerH1 α₁ α₂) (powerH2 α₁ α₂) c₀ t lam₁)
      (scaleTiltMeasure (powerH2 α₁ α₂) (powerRatioPdf α₁ α₂) c₀ lam₂) := by
  have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans_le hlam₁
  have hlam₂_pos : 0 < lam₂ := zero_lt_one.trans_le hlam₂
  have hd2 := power_tilt_den_integrableOn_and_pos hα₁ hα₂ hc₀₁ hc₀₂ hlam₂_pos
  generalize hD_def : (∫ s in Ioo (0 : ℝ) 1,
    (1 - s) ^ 2 * powerH2 α₁ α₂ (c₀.1 * s / (c₀.2 * lam₂)) *
      powerRatioPdf α₁ α₂ (c₀.1 * s / (c₀.2 * lam₂))) = D at hd2 ⊢
  have hD_pos : 0 < D := hd2.2
  rw [scaleTiltMeasure_eq_def, densityMeasure_def,
    integrable_withDensity_iff
      (measurable_scaleTiltPdf (measurable_powerH2 α₁ α₂) (measurable_powerRatioPdf α₁ α₂)
        c₀ lam₂).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_meas : Measurable (fun t : ℝ ↦
      scaleKernel (powerH1 α₁ α₂) (powerH2 α₁ α₂) c₀ t lam₁ *
        (ENNReal.ofReal
          (scaleTiltPdf (powerH2 α₁ α₂) (powerRatioPdf α₁ α₂) c₀ lam₂ t)).toReal) := by
    have harg1 : Measurable (fun t : ℝ ↦ c₀.1 * t / (c₀.2 * lam₁)) :=
      (measurable_const.mul measurable_id).div_const _
    simp_rw [scaleKernel_eq_def]
    exact ((measurable_const.mul ((measurable_powerH1 α₁ α₂).comp harg1)).div
      ((measurable_const.sub measurable_id).mul ((measurable_powerH2 α₁ α₂).comp harg1))).mul
      (ENNReal.measurable_toReal.comp
        (measurable_scaleTiltPdf (measurable_powerH2 α₁ α₂) (measurable_powerRatioPdf α₁ α₂)
          c₀ lam₂).ennreal_ofReal)
  let K : ℝ := (((lam₁ - 1) * (α₁ + α₂ + 2) / (α₁ + α₂ + 1)) *
      max 1 (c₀.1 / (c₀.2 * lam₁))) *
    (((α₁ + α₂) / (α₁ + α₂ + 2)) * (α₁ * α₂ / (α₁ + α₂)) *
      (c₀.1 / (c₀.2 * lam₂)) ^ (α₂ - 1) / D)
  refine ((integrable_indicator_iff measurableSet_Ioo).2
    (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := α₂ - 1) zero_lt_one).2
      (by linarith)).const_mul K)).mono' h_meas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [ENNReal.toReal_ofReal (scaleTiltPdf_nonneg (powerH2_nonneg hα₁ hα₂)
    (powerRatioPdf_nonneg hα₁ hα₂) c₀ lam₂ t)]
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem ht, power_scaleKernel_eq hα₁ hα₂ hc₀₁ hc₀₂ ht hlam₁, scaleTiltPdf_eq_def]
    split_ifs with ht'
    · rw [hD_def]
      set z : ℝ := c₀.1 * t / (c₀.2 * lam₂)
      have ht0 : 0 < t := ht.1
      have hz_pos : 0 < z := by dsimp [z]; positivity
      have h121_pos : 0 < α₁ + α₂ + 1 := by linarith
      have h121 : α₁ + α₂ + 1 ≠ 0 := h121_pos.ne'
      have ht1_ne : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
      have hlam1_nn : 0 ≤ lam₁ - 1 := sub_nonneg.2 hlam₁
      have h1t_pos : 0 < 1 - t := sub_pos.2 ht.2
      have hmax_nn : 0 ≤ max 1 (c₀.1 * t / (c₀.2 * lam₁)) := zero_le_one.trans (le_max_left _ _)
      have h_ker_nn : 0 ≤ ((lam₁ - 1) * (α₁ + α₂ + 2) / ((1 - t) * (α₁ + α₂ + 1))) *
          max 1 (c₀.1 * t / (c₀.2 * lam₁)) :=
        mul_nonneg (div_nonneg (mul_nonneg hlam1_nn (by linarith))
          (mul_pos h1t_pos h121_pos).le) hmax_nn
      rw [Real.norm_of_nonneg (mul_nonneg h_ker_nn
        (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (powerH2_nonneg hα₁ hα₂ z))
          (powerRatioPdf_nonneg hα₁ hα₂ z)) hD_pos.le)),
        show (((lam₁ - 1) * (α₁ + α₂ + 2) / ((1 - t) * (α₁ + α₂ + 1))) *
            max 1 (c₀.1 * t / (c₀.2 * lam₁))) *
          ((1 - t) ^ 2 * powerH2 α₁ α₂ z * powerRatioPdf α₁ α₂ z / D) =
          (((lam₁ - 1) * (α₁ + α₂ + 2) / (α₁ + α₂ + 1)) * max 1 (c₀.1 * t / (c₀.2 * lam₁))) *
            ((1 - t) * (powerH2 α₁ α₂ z * powerRatioPdf α₁ α₂ z / D)) by
          field_simp [ht1_ne, h121, hD_pos.ne']]
      have hA_le : ((lam₁ - 1) * (α₁ + α₂ + 2) / (α₁ + α₂ + 1)) *
          max 1 (c₀.1 * t / (c₀.2 * lam₁)) ≤
          ((lam₁ - 1) * (α₁ + α₂ + 2) / (α₁ + α₂ + 1)) * max 1 (c₀.1 / (c₀.2 * lam₁)) :=
        mul_le_mul_of_nonneg_left (max_le_max le_rfl (div_le_div_of_nonneg_right
          (by simpa using mul_le_mul_of_nonneg_left ht.2.le hc₀₁.le)
          (mul_pos hc₀₂ hlam₁_pos).le)) (by positivity)
      have hB_le : (1 - t) * (powerH2 α₁ α₂ z * powerRatioPdf α₁ α₂ z / D) ≤
          1 * (((α₁ + α₂) / (α₁ + α₂ + 2)) * (α₁ * α₂ / (α₁ + α₂)) * z ^ (α₂ - 1) / D) :=
        mul_le_mul (by linarith [ht.1])
          (div_le_div_of_nonneg_right (powerH2_mul_ratio_le hα₁ hα₂ hz_pos) hD_pos.le)
          (div_nonneg (mul_nonneg (powerH2_nonneg hα₁ hα₂ z) (powerRatioPdf_nonneg hα₁ hα₂ z))
            hD_pos.le) zero_le_one
      have hz_rpow : z ^ (α₂ - 1) = (c₀.1 / (c₀.2 * lam₂)) ^ (α₂ - 1) * t ^ (α₂ - 1) := by
        have : z = (c₀.1 / (c₀.2 * lam₂)) * t := by dsimp [z]; ring
        rw [this, Real.mul_rpow (by positivity) ht.1.le]
      exact (mul_le_mul hA_le hB_le
        (mul_nonneg h1t_pos.le (div_nonneg (mul_nonneg (powerH2_nonneg hα₁ hα₂ z)
          (powerRatioPdf_nonneg hα₁ hα₂ z)) hD_pos.le))
        (by positivity)).trans_eq (by dsimp [K]; rw [hz_rpow]; ring)
    · exact absurd ht ht'
  · rw [indicator_of_notMem ht, scaleTiltPdf_eq_def]
    split_ifs with ht'
    · exact absurd ht' ht
    · rw [mul_zero, norm_zero]

private lemma power_scaleAlpha1_eq_expectation {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {lam : ℝ} (hlam : 0 < lam) :
    scaleAlpha1 (powerProdPdf α₁ α₂) c₀ lam =
      (1 / c₀.1) * ∫ t : ℝ, scaleKernel (powerH1 α₁ α₂) (powerH2 α₁ α₂) c₀ t lam
        ∂(scaleTiltMeasure (powerH2 α₁ α₂) (powerRatioPdf α₁ α₂) c₀ lam) := by
  have hnd := power_scaleAlpha1_num_den_eq hα₁ hα₂ hc₀₁ hc₀₂ hlam
  exact scaleAlpha1_eq_expectation_scaleKernel (powerH2_nonneg hα₁ hα₂)
    (powerRatioPdf_nonneg hα₁ hα₂) (measurable_powerH2 α₁ α₂) (measurable_powerRatioPdf α₁ α₂)
    hc₀₁ hc₀₂ hlam hnd.1 hnd.2 fun t ht ↦
      mul_ne_zero (sub_pos.2 ht.2).ne'
        (powerH2_pos_of_pos hα₁ hα₂ (by have := ht.1; positivity)).ne'

private lemma power_scaleAlpha1Den_pos {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {lam : ℝ} (hlam : 0 < lam) :
    0 < scaleAlpha1Den (powerProdPdf α₁ α₂) c₀ lam := by
  rw [(power_scaleAlpha1_num_den_eq hα₁ hα₂ hc₀₁ hc₀₂ hlam).2]
  have hd := (power_tilt_den_integrableOn_and_pos hα₁ hα₂ hc₀₁ hc₀₂ hlam).2
  rw [show (∫ t in Ioo (0 : ℝ) 1,
      powerH2 α₁ α₂ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) ^ 2 *
        powerRatioPdf α₁ α₂ (c₀.1 * t / (c₀.2 * lam))) =
      ∫ s in Ioo (0 : ℝ) 1,
        (1 - s) ^ 2 * powerH2 α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) *
          powerRatioPdf α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) by congr 1 with s; ring]
  positivity

private lemma power_hint_v1_v2 {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (c₀ : ℝ × ℝ) (lam : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)))
        (scaleViolSet c₀ lam) (densityMeasure volume (powerProdPdf α₁ α₂)) ∧
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ 2)
        (scaleViolSet c₀ lam) (densityMeasure volume (powerProdPdf α₁ α₂)) := by
  refine ⟨?_, ?_⟩
  · refine (((integrable_fst_powerProd hα₁ hα₂).const_mul (|c₀.1| + |c₀.2| * |lam|)).add
      ((integrable_snd_powerProd hα₁ hα₂).const_mul (|c₀.2| * |lam|))).integrableOn.mono'
      (measurable_fst.mul (measurable_const.sub (measurable_const.mul
        (measurable_snd.div measurable_fst)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_scaleViolSet c₀ lam)] with z hz
    have hz1 : 0 < z.1 := hz.1
    have hz2 : 0 < z.2 := hz.2.1
    calc ‖z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1))‖
        = ‖c₀.1 * z.1 - c₀.2 * lam * z.2‖ := by congr 1; field_simp [hz1.ne']
      _ ≤ ‖c₀.1 * z.1‖ + ‖c₀.2 * lam * z.2‖ := norm_sub_le _ _
      _ ≤ (|c₀.1| + |c₀.2| * |lam|) * z.1 + |c₀.2| * |lam| * z.2 := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_pos hz1, abs_of_pos hz2]
          have hnn : 0 ≤ |c₀.2| * |lam| * z.1 := by positivity
          linarith
  · refine (((integrable_fst_sq_powerProd hα₁ hα₂).const_mul (2 * c₀.1 ^ 2)).add
      ((integrable_snd_sq_powerProd hα₁ hα₂).const_mul
        (2 * (c₀.2 * lam) ^ 2))).integrableOn.mono'
      ((measurable_fst.pow_const 2).mul ((measurable_const.sub (measurable_const.mul
        (measurable_snd.div measurable_fst))).pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_scaleViolSet c₀ lam)] with z hz
    have hz1 : 0 < z.1 := hz.1
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      show z.1 ^ 2 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ 2 = (c₀.1 * z.1 - c₀.2 * lam * z.2) ^ 2
        by field_simp [hz1.ne']]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (c₀.1 * z.1 + c₀.2 * lam * z.2)]

/-- **Lemma 5.1 (a) monotonicity of `α₁(λ)` on `[1, ∞)` (`Paper5.tex:820`)**. -/
theorem power_scaleAlpha1_monotoneOn {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) :
    MonotoneOn (scaleAlpha1 (powerProdPdf α₁ α₂) c₀) (Ici 1) :=
  scaleAlpha1_monotoneOn (powerH2_nonneg hα₁ hα₂) (powerRatioPdf_nonneg hα₁ hα₂) hc₀₁
    (fun lam hlam ↦ power_scaleAlpha1_eq_expectation hα₁ hα₂ hc₀₁ hc₀₂ (zero_lt_one.trans_le hlam))
    (fun hlam₁ hlam₁₂ ↦
      (power_scaleTiltMeasure_isLikelihoodRatioDominated hα₁ hα₂ hc₀₁ hc₀₂ hlam₁ hlam₁₂).2)
    (fun _ ht ↦ power_scaleKernel_monotoneOn_lam hα₁ hα₂ hc₀₁ hc₀₂ ht)
    (fun _ hlam ↦ power_scaleKernel_monotoneOn_t hα₁ hα₂ hc₀₁ hc₀₂ hlam)
    (fun lam _ ↦ by
      have harg : Measurable (fun t : ℝ ↦ c₀.1 * t / (c₀.2 * lam)) :=
        (measurable_const.mul measurable_id).div_const _
      simp_rw [scaleKernel_eq_def]
      exact (measurable_const.mul ((measurable_powerH1 α₁ α₂).comp harg)).div
        ((measurable_const.sub measurable_id).mul ((measurable_powerH2 α₁ α₂).comp harg)))
    (fun lam hlam ↦
      (power_tilt_den_integrableOn_and_pos hα₁ hα₂ hc₀₁ hc₀₂ (zero_lt_one.trans_le hlam)).2)
    (fun lam hlam ↦
      (power_tilt_den_integrableOn_and_pos hα₁ hα₂ hc₀₁ hc₀₂ (zero_lt_one.trans_le hlam)).1)
    (fun lam₁ hlam₁ lam₂ hlam₂ ↦
      power_scaleKernel_integrable hα₁ hα₂ hc₀₁ hc₀₂ hlam₁ hlam₂)

/-- **Lemma 5.1 (a) antitonicity of `α(λ)` on `[1, ∞)` (`Paper5.tex:820`)**. -/
theorem power_scaleAlpha_antitoneOn {p₁ p₂ α₁ α₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) :
    AntitoneOn (scaleAlpha p₁ p₂ (powerProdPdf α₁ α₂) c₀) (Ici 1) :=
  scaleAlpha_antitoneOn hp₁ hp₂ (power_scaleAlpha1_monotoneOn hα₁ hα₂ hc₀₁ hc₀₂)

private lemma continuousOn_power_parametric_Ioo {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    ContinuousOn (fun lam : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1,
      C * (1 - t) ^ k * (min 1 (1 / (c₀.1 * t / (c₀.2 * lam)))) ^ (α₁ + α₂ + (k : ℝ)) *
        (c₀.1 * t / (c₀.2 * lam)) ^ (α₂ - 1)) (Ici 1) := by
  intro lam₀ hlam₀
  have hlam₀_ge : 1 ≤ lam₀ := hlam₀
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  let Bnd : ℝ := C * max ((c₀.1 / (c₀.2 * (1 / 2))) ^ (α₂ - 1))
    ((c₀.1 / (c₀.2 * (lam₀ + 1))) ^ (α₂ - 1))
  have hint_bnd : IntegrableOn (fun t : ℝ ↦ Bnd * t ^ (α₂ - 1)) (Ioo 0 1) volume :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)).const_mul Bnd
  refine (continuousAt_of_dominated
    (F := fun lam t ↦ C * (1 - t) ^ k *
      (min 1 (1 / (c₀.1 * t / (c₀.2 * lam)))) ^ (α₁ + α₂ + (k : ℝ)) *
      (c₀.1 * t / (c₀.2 * lam)) ^ (α₂ - 1))
    (bound := fun t : ℝ ↦ Bnd * t ^ (α₂ - 1))
    ?_ ?_ hint_bnd ?_).continuousWithinAt
  · refine Filter.Eventually.of_forall fun lam ↦ ?_
    have harg : Measurable (fun t : ℝ ↦ c₀.1 * t / (c₀.2 * lam)) :=
      (measurable_const.mul measurable_id).div_const _
    exact (((measurable_const.mul ((measurable_const.sub measurable_id).pow_const k)).mul
      ((measurable_const.min (measurable_const.div harg)).pow_const _)).mul
      (harg.pow_const _)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds lam₀ (by norm_num : (0 : ℝ) < 1 / 2)] with lam hlam
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hlam
    have hlam_lo : 1 / 2 < lam := by linarith
    have hlam_hi : lam < lam₀ + 1 := by linarith
    have hlam_pos : 0 < lam := by linarith
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_pos : 0 < t := ht.1
    set z : ℝ := c₀.1 * t / (c₀.2 * lam)
    have hz_pos : 0 < z := by dsimp [z]; positivity
    have hM_nn : 0 ≤ min 1 (1 / z) := le_min zero_le_one (one_div_nonneg.2 hz_pos.le)
    have hM_pow : (min 1 (1 / z)) ^ (α₁ + α₂ + (k : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow hM_nn (min_le_left _ _) (by linarith)
    have h1t_pow : (1 - t) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.2 ht.2.le) (by linarith [ht.1])
    rw [Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg hC (pow_nonneg (sub_nonneg.2 ht.2.le) k))
        (Real.rpow_nonneg hM_nn _)) (Real.rpow_nonneg hz_pos.le _))]
    have hbase_le : (c₀.1 / (c₀.2 * lam)) ^ (α₂ - 1) ≤
        max ((c₀.1 / (c₀.2 * (1 / 2))) ^ (α₂ - 1))
          ((c₀.1 / (c₀.2 * (lam₀ + 1))) ^ (α₂ - 1)) := by
      by_cases hα₂1 : 1 ≤ α₂
      · exact (Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hc₀₁.le (by positivity)
            (mul_le_mul_of_nonneg_left hlam_lo.le hc₀₂.le))
          (sub_nonneg.2 hα₂1)).trans (le_max_left _ _)
      · push Not at hα₂1
        exact (Real.rpow_le_rpow_of_nonpos (by positivity)
          (div_le_div_of_nonneg_left hc₀₁.le (by positivity)
            (mul_le_mul_of_nonneg_left hlam_hi.le hc₀₂.le))
          (sub_nonpos.2 hα₂1.le)).trans (le_max_right _ _)
    have hz_rpow : z ^ (α₂ - 1) = (c₀.1 / (c₀.2 * lam)) ^ (α₂ - 1) * t ^ (α₂ - 1) := by
      have : z = (c₀.1 / (c₀.2 * lam)) * t := by dsimp [z]; ring
      rw [this, Real.mul_rpow (by positivity) ht_pos.le]
    calc C * (1 - t) ^ k * (min 1 (1 / z)) ^ (α₁ + α₂ + (k : ℝ)) * z ^ (α₂ - 1)
        ≤ C * 1 * 1 * z ^ (α₂ - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1t_pow hC)
            hM_pow (Real.rpow_nonneg hM_nn _) (by positivity)) (Real.rpow_nonneg hz_pos.le _)
      _ = (C * (c₀.1 / (c₀.2 * lam)) ^ (α₂ - 1)) * t ^ (α₂ - 1) := by rw [hz_rpow]; ring
      _ ≤ Bnd * t ^ (α₂ - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase_le hC)
            (Real.rpow_nonneg ht_pos.le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hlam₀_pos : 0 < lam₀ := zero_lt_one.trans_le hlam₀_ge
    have harg_cont : ContinuousAt (fun lam : ℝ ↦ c₀.1 * t / (c₀.2 * lam)) lam₀ :=
      ContinuousAt.div continuousAt_const (continuousAt_const.mul continuousAt_id)
        (mul_pos hc₀₂ hlam₀_pos).ne'
    have hz₀ : 0 < c₀.1 * t / (c₀.2 * lam₀) := by have := ht.1; positivity
    have hinv_cont : ContinuousAt (fun lam : ℝ ↦ 1 / (c₀.1 * t / (c₀.2 * lam))) lam₀ :=
      continuousAt_const.div harg_cont hz₀.ne'
    have hmin_cont : ContinuousAt (fun lam : ℝ ↦ min 1 (1 / (c₀.1 * t / (c₀.2 * lam)))) lam₀ :=
      continuousAt_const.min hinv_cont
    exact ((continuousAt_const.mul (hmin_cont.rpow_const
      (Or.inl (lt_min zero_lt_one (one_div_pos.2 hz₀)).ne'))).mul
      (harg_cont.rpow_const (Or.inl hz₀.ne')))

/-- Continuity of `α₁(λ)` on `[1, ∞)` for the power-function scale family. -/
theorem power_scaleAlpha1_continuousOn {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) :
    ContinuousOn (scaleAlpha1 (powerProdPdf α₁ α₂) c₀) (Ici 1) := by
  let C₁ : ℝ := ((α₁ + α₂) / (α₁ + α₂ + 1)) * (α₁ * α₂ / (α₁ + α₂))
  let C₂ : ℝ := ((α₁ + α₂) / (α₁ + α₂ + 2)) * (α₁ * α₂ / (α₁ + α₂))
  let numInt : ℝ → ℝ := fun lam ↦ ∫ t in Ioo (0 : ℝ) 1,
    C₁ * (1 - t) ^ 1 * (min 1 (1 / (c₀.1 * t / (c₀.2 * lam)))) ^ (α₁ + α₂ + (1 : ℕ)) *
      (c₀.1 * t / (c₀.2 * lam)) ^ (α₂ - 1)
  let denInt : ℝ → ℝ := fun lam ↦ ∫ t in Ioo (0 : ℝ) 1,
    C₂ * (1 - t) ^ 2 * (min 1 (1 / (c₀.1 * t / (c₀.2 * lam)))) ^ (α₁ + α₂ + (2 : ℕ)) *
      (c₀.1 * t / (c₀.2 * lam)) ^ (α₂ - 1)
  have h_den_eq : ∀ lam ≥ 1, denInt lam = ∫ s in Ioo (0 : ℝ) 1,
      powerH2 α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) * (1 - s) ^ 2 *
        powerRatioPdf α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) := fun lam hlam ↦
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      have hz_pos : 0 < c₀.1 * s / (c₀.2 * lam) := by
        have := hs.1; have := zero_lt_one.trans_le hlam; positivity
      rw [mul_right_comm (powerH2 _ _ _), powerH2_mul_ratio_of_pos hz_pos]
      dsimp [C₂]; ring
  refine ContinuousOn.congr
    (f := fun lam ↦ ((lam - 1) * (c₀.1 ^ 2 / (c₀.2 * lam)) * numInt lam) /
      (c₀.1 * (c₀.1 ^ 2 / (c₀.2 * lam)) * denInt lam)) ?_ fun lam hlam ↦ by
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
    have hnd := power_scaleAlpha1_num_den_eq hα₁ hα₂ hc₀₁ hc₀₂ hlam_pos
    have h_num_eq : numInt lam = ∫ t in Ioo (0 : ℝ) 1,
        powerH1 α₁ α₂ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) *
          powerRatioPdf α₁ α₂ (c₀.1 * t / (c₀.2 * lam)) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        have hz_pos : 0 < c₀.1 * t / (c₀.2 * lam) := by have := ht.1; positivity
        rw [mul_right_comm (powerH1 _ _ _), powerH1_mul_ratio_of_pos hz_pos, pow_one]
        dsimp [C₁]; push_cast; ring
    dsimp only
    rw [scaleAlpha1_eq_def, hnd.1, hnd.2, h_num_eq, h_den_eq lam hlam]
  have h12 : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  have hscale_cont : ContinuousOn (fun lam : ℝ ↦ c₀.1 ^ 2 / (c₀.2 * lam)) (Ici 1) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun lam hlam ↦
      (mul_pos hc₀₂ (zero_lt_one.trans_le hlam)).ne'
  refine ContinuousOn.div
    (((continuousOn_id.sub continuousOn_const).mul hscale_cont).mul
      (continuousOn_power_parametric_Ioo hα₁ hα₂ hc₀₁ hc₀₂ C₁ (by dsimp [C₁]; positivity) 1))
    ((continuousOn_const.mul hscale_cont).mul
      (continuousOn_power_parametric_Ioo hα₁ hα₂ hc₀₁ hc₀₂ C₂ (by dsimp [C₂]; positivity) 2))
    fun lam hlam ↦ ?_
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hden_pos := (power_tilt_den_integrableOn_and_pos hα₁ hα₂ hc₀₁ hc₀₂ hlam_pos).2
  have hden_int_pos : 0 < denInt lam := by
    rw [h_den_eq lam hlam]
    convert hden_pos using 1
    congr 1 with s; ring
  positivity

/-- Continuity of `α(λ)` on `[1, ∞)` for the power-function scale family. -/
theorem power_scaleAlpha_continuousOn {p₁ p₂ α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) :
    ContinuousOn (scaleAlpha p₁ p₂ (powerProdPdf α₁ α₂) c₀) (Ici 1) :=
  (continuousOn_const.sub (continuousOn_const.mul
    (power_scaleAlpha1_continuousOn hα₁ hα₂ hc₀₁ hc₀₂))).congr fun lam _ ↦
    (scaleAlpha_eq_def p₁ p₂ _ c₀ lam).symm

/-- Divergence `lim_{λ → ∞} α₁(λ) = +∞` for the power-function scale family. -/
theorem power_tendsto_scaleAlpha1_atTop_atTop {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) :
    Tendsto (scaleAlpha1 (powerProdPdf α₁ α₂) c₀) atTop atTop := by
  let C : ℝ := (1 / c₀.1) * ((α₁ + α₂ + 2) / (α₁ + α₂ + 1))
  have hC : 0 < C := by dsimp [C]; positivity
  have h_low : ∀ᶠ lam : ℝ in atTop,
      C * (lam - 1) ≤ scaleAlpha1 (powerProdPdf α₁ α₂) c₀ lam := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
    have hd := power_tilt_den_integrableOn_and_pos hα₁ hα₂ hc₀₁ hc₀₂ hlam_pos
    let μ : Measure ℝ := scaleTiltMeasure (powerH2 α₁ α₂) (powerRatioPdf α₁ α₂) c₀ lam
    have : IsProbabilityMeasure μ :=
      isProbabilityMeasure_scaleTiltMeasure (powerH2_nonneg hα₁ hα₂)
        (powerRatioPdf_nonneg hα₁ hα₂) c₀ lam hd.2 hd.1
    have h_ae : ∀ᵐ t ∂μ,
        ((lam - 1) * ((α₁ + α₂ + 2) / (α₁ + α₂ + 1))) ≤
          scaleKernel (powerH1 α₁ α₂) (powerH2 α₁ α₂) c₀ t lam := by
      have hcompl : μ (Ioo (0 : ℝ) 1)ᶜ = 0 := by
        dsimp [μ]; rw [scaleTiltMeasure_eq_def, densityMeasure_def,
          withDensity_apply _ measurableSet_Ioo.compl]
        refine setLIntegral_eq_zero measurableSet_Ioo.compl fun t ht ↦ ?_
        rw [Set.mem_compl_iff, Set.mem_Ioo] at ht; simp [scaleTiltPdf_eq_def, ht]
      filter_upwards [ae_iff.2 hcompl] with t ht
      rw [power_scaleKernel_eq hα₁ hα₂ hc₀₁ hc₀₂ ht hlam]
      have h1t_le : (1 - t) * (α₁ + α₂ + 1) ≤ α₁ + α₂ + 1 := by
        have : 1 - t ≤ 1 := by linarith [ht.1]
        nlinarith [show 0 < α₁ + α₂ + 1 by linarith]
      have h1t_pos : 0 < (1 - t) * (α₁ + α₂ + 1) := by
        have : 0 < 1 - t := sub_pos.2 ht.2; positivity
      have hnum_nn : 0 ≤ (lam - 1) * (α₁ + α₂ + 2) := by
        have : 0 ≤ lam - 1 := sub_nonneg.2 hlam; positivity
      have hdiv : (lam - 1) * ((α₁ + α₂ + 2) / (α₁ + α₂ + 1)) ≤
          (lam - 1) * (α₁ + α₂ + 2) / ((1 - t) * (α₁ + α₂ + 1)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_left hnum_nn h1t_pos h1t_le
      calc (lam - 1) * ((α₁ + α₂ + 2) / (α₁ + α₂ + 1))
          = ((lam - 1) * ((α₁ + α₂ + 2) / (α₁ + α₂ + 1))) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul hdiv (le_max_left _ _) zero_le_one (by positivity)
    have hint_le : ((lam - 1) * ((α₁ + α₂ + 2) / (α₁ + α₂ + 1))) ≤
        ∫ t : ℝ, scaleKernel (powerH1 α₁ α₂) (powerH2 α₁ α₂) c₀ t lam ∂μ := by
      simpa using integral_mono_ae (integrable_const _)
        (power_scaleKernel_integrable hα₁ hα₂ hc₀₁ hc₀₂ hlam hlam) h_ae
    rw [power_scaleAlpha1_eq_expectation hα₁ hα₂ hc₀₁ hc₀₂ hlam_pos]
    dsimp [C]
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 1 / c₀.1)
    linarith [show (1 / c₀.1) * ((α₁ + α₂ + 2) / (α₁ + α₂ + 1)) * (lam - 1) =
      (1 / c₀.1) * ((lam - 1) * ((α₁ + α₂ + 2) / (α₁ + α₂ + 1))) by ring]
  exact tendsto_atTop_mono' atTop h_low
    ((tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).const_mul_atTop hC)

/-- **Example 5.1.2 asymptotic limit (`Paper5.tex:824`)**:
`inf_{λ ≥ 1} α(λ) = -∞`, i.e., `α(λ) → -∞` as `λ → ∞`. -/
theorem power_tendsto_scaleAlpha_atTop_atBot {p₁ p₂ α₁ α₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) :
    Tendsto (scaleAlpha p₁ p₂ (powerProdPdf α₁ α₂) c₀) atTop atBot := by
  have hp12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  have hmul := (power_tendsto_scaleAlpha1_atTop_atTop hα₁ hα₂ hc₀₁ hc₀₂).const_mul_atTop
    (div_pos hp₂ hp12)
  refine ((tendsto_const_nhds (x := p₁ / (p₁ + p₂))).add_atBot
    (tendsto_neg_atTop_atBot.comp hmul)).congr fun lam ↦ ?_
  rw [scaleAlpha_eq_def, Function.comp_apply, sub_eq_add_neg]

end PowerKernelAndAlpha

/-! ### Main Admissibility and Risk Dominance Theorems for Example 5.1.2 (`Paper5.tex:827`) -/

section PowerExampleMain

/-- **Example 5.1.2 (Admissibility within `𝒟`, `Paper5.tex:827`)**:
For independent power-function densities `f_i(z) = α_i z^{α_i - 1} 1_{(0, 1)}(z)` (`α₁, α₂ > 0`)
and BSEE constants `c₀ = ((α₁ + 2) / (α₁ + 1), (α₂ + 2) / (α₂ + 1))`, the isotonic regression
estimator `δ_α^M` is admissible within `𝒟 = {δ_α^M : α ∈ ℝ}` over `Θ₀⁺` whenever
`α ≤ p₁ / (p₁ + p₂)`. -/
theorem power_scaleIre_isAdmissibleInClass {p₁ p₂ α₁ α₂ α : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα_hi : α ≤ p₁ / (p₁ + p₂)) :
    let c₀ : ℝ × ℝ := ((α₁ + 2) / (α₁ + 1), (α₂ + 2) / (α₂ + 1))
    IsAdmissibleInClass posOrderedParamSpace (scaleIreClass p₁ p₂ c₀)
      (scaleMeasure (powerProdPdf α₁ α₂)) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α) := by
  dsimp only
  set c₀ : ℝ × ℝ := ((α₁ + 2) / (α₁ + 1), (α₂ + 2) / (α₂ + 1))
  have hc₀₁ : 0 < c₀.1 := by dsimp [c₀]; positivity
  have hc₀₂ : 0 < c₀.2 := by dsimp [c₀]; positivity
  exact scaleIre_isAdmissibleInClass_of_tendsto_atBot_a hp₁ hp₂
    (measurable_powerProdPdf α₁ α₂) hc₀₂ (ae_pos_densityMeasure_powerProdPdf α₁ α₂)
    (power_scaleAlpha_continuousOn hα₁ hα₂ hc₀₁ hc₀₂)
    (power_tendsto_scaleAlpha_atTop_atBot hp₁ hp₂ hα₁ hα₂ hc₀₁ hc₀₂)
    (fun lam hlam β ↦ power_scaleIre_integrable hp₁ hp₂ hα₁ hα₂ c₀ β
      zero_lt_one (zero_lt_one.trans_le hlam))
    (fun lam _ ↦ (power_hint_v1_v2 hα₁ hα₂ c₀ lam).1)
    (fun lam _ ↦ (power_hint_v1_v2 hα₁ hα₂ c₀ lam).2)
    (fun lam hlam ↦ power_scaleAlpha1Den_pos hα₁ hα₂ hc₀₁ hc₀₂ (zero_lt_one.trans_le hlam))
    hα_hi

/-- **Example 5.1.2 (Right-tail ordering of IREs, `Paper5.tex:827`)**:
For `p₁ / (p₁ + p₂) ≤ α₂ < α₁`, `δ_{α₂}^M` strictly risk-dominates `δ_{α₁}^M` on `Θ₀⁺`
(hence `δ_{α₁}^M` is inadmissible for every `α₁ > p₁ / (p₁ + p₂)`). -/
theorem power_scaleIre_strictlyDominatesOn_right {p₁ p₂ α₁ α₂ β₁ β₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hβ₂_lo : p₁ / (p₁ + p₂) ≤ β₂) (hβ₂₁ : β₂ < β₁) :
    let c₀ : ℝ × ℝ := ((α₁ + 2) / (α₁ + 1), (α₂ + 2) / (α₂ + 1))
    StrictlyDominatesOn posOrderedParamSpace
      (scaleMeasure (powerProdPdf α₁ α₂)) (weightedSqLoss p₁ p₂)
      (scaleIre p₁ p₂ c₀ β₂) (scaleIre p₁ p₂ c₀ β₁) := by
  dsimp only
  set c₀ : ℝ × ℝ := ((α₁ + 2) / (α₁ + 1), (α₂ + 2) / (α₂ + 1))
  have hc₀₁ : 0 < c₀.1 := by dsimp [c₀]; positivity
  have hc₀₂ : 0 < c₀.2 := by dsimp [c₀]; positivity
  have h_upper : ∀ lam ≥ 1, scaleAlpha p₁ p₂ (powerProdPdf α₁ α₂) c₀ lam ≤ p₁ / (p₁ + p₂) := by
    intro lam hlam
    have h1 := power_scaleAlpha_antitoneOn hp₁ hp₂ hα₁ hα₂ hc₀₁ hc₀₂
      (le_rfl : (1 : ℝ) ∈ Ici 1) hlam hlam
    rwa [scaleAlpha_one] at h1
  exact scaleIre_strictlyDominatesOn_right hp₁ hp₂
    (measurable_powerProdPdf α₁ α₂) hc₀₂ (ae_pos_densityMeasure_powerProdPdf α₁ α₂)
    h_upper hβ₂_lo hβ₂₁
    (fun θ hθ β ↦ power_scaleIre_integrable hp₁ hp₂ hα₁ hα₂ c₀ β hθ.1 (hθ.1.trans_le hθ.2))
    (fun θ _ ↦ (power_hint_v1_v2 hα₁ hα₂ c₀ (θ.2 / θ.1)).1)
    (fun θ _ ↦ (power_hint_v1_v2 hα₁ hα₂ c₀ (θ.2 / θ.1)).2)
    (fun θ hθ ↦ power_scaleAlpha1Den_pos hα₁ hα₂ hc₀₁ hc₀₂
      (div_pos (hθ.1.trans_le hθ.2) hθ.1))

private lemma power_isBowlLoss_sq : IsBowlLoss (fun t : ℝ ↦ t ^ 2) where
  nonneg := sq_nonneg
  strictConvex := by
    refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
    have hxy : x - y ≠ 0 := sub_ne_zero.2 hne
    have hpos : 0 < a * b * (x - y) ^ 2 := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero hxy)
    have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2 := by rw [hab]; ring
        _ = a * b * (x - y) ^ 2 := by ring
    simp only [smul_eq_mul]; linarith
  zero := by norm_num
  strictAnti_Iic := fun x hx y hy hxy ↦ by
    have hx0 : x ≤ 0 := hx; have hy0 : y ≤ 0 := hy; nlinarith
  strictMono_Ici := fun x hx y hy hxy ↦ by
    have hx0 : 0 ≤ x := hx; have hy0 : 0 ≤ y := hy; nlinarith

/-- **Example 5.1.2 (Strict dominance over the BSEE, `Paper5.tex:827`)**:
For `max {0, (p₁ - p₂) / p₁} ≤ α < 1`, the isotonic regression estimator `δ_α^M` strictly
risk-dominates the BSEE `δ₀(X) = (((α₁ + 2) / (α₁ + 1)) X₁, ((α₂ + 2) / (α₂ + 1)) X₂)` on
`Θ₀⁺`. -/
theorem power_scaleIre_strictlyDominatesOn_bsee {p₁ p₂ α₁ α₂ α : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα_lo : max 0 ((p₁ - p₂) / p₁) ≤ α) (hα_hi : α < 1) :
    let c₀ : ℝ × ℝ := ((α₁ + 2) / (α₁ + 1), (α₂ + 2) / (α₂ + 1))
    StrictlyDominatesOn posOrderedParamSpace
      (scaleMeasure (powerProdPdf α₁ α₂)) (weightedSqLoss p₁ p₂)
      (scaleIre p₁ p₂ c₀ α) (scaleEquivEst c₀) := by
  classical
  dsimp only
  set c₀ : ℝ × ℝ := ((α₁ + 2) / (α₁ + 1), (α₂ + 2) / (α₂ + 1))
  have hc₀₁_gt1 : 1 < c₀.1 := by dsimp [c₀]; rw [one_lt_div (by linarith)]; linarith
  have hc₀₂_gt1 : 1 < c₀.2 := by dsimp [c₀]; rw [one_lt_div (by linarith)]; linarith
  have hc₀₁ : 0 < c₀.1 := zero_lt_one.trans hc₀₁_gt1
  have hc₀₂ : 0 < c₀.2 := zero_lt_one.trans hc₀₂_gt1
  let P : ℝ × ℝ → Measure (ℝ × ℝ) := fun θ ↦
    if θ ∈ posOrderedParamSpace then scaleMeasure (powerProdPdf α₁ α₂) θ else 0
  have hP_mem : ∀ {θ : ℝ × ℝ}, θ ∈ posOrderedParamSpace →
      P θ = scaleMeasure (powerProdPdf α₁ α₂) θ := fun h ↦
    ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)
  have hδ_meas : Measurable (scaleEquivEst c₀) :=
    (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)
  have hprob : 0 < P (1, 2) {x : ℝ × ℝ | (scaleEquivEst c₀ x).2 < (scaleEquivEst c₀ x).1} := by
    have h12_mem : (1, (2 : ℝ)) ∈ posOrderedParamSpace := ⟨zero_lt_one, by norm_num⟩
    rw [hP_mem h12_mem, scaleMeasure_def, densityMeasure_def]
    let R : Set (ℝ × ℝ) := Ioo (1 / (2 * c₀.1)) (1 / c₀.1) ×ˢ Ioo 0 (1 / (2 * c₀.2))
    have hR_meas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
    have hR_sub : R ⊆ {x : ℝ × ℝ | (scaleEquivEst c₀ x).2 < (scaleEquivEst c₀ x).1} := by
      intro x hx
      rcases hx with ⟨⟨hx1_lo, _⟩, ⟨_, hx2_hi⟩⟩
      change (scaleEquivEst c₀ x).2 < (scaleEquivEst c₀ x).1
      rw [scaleEquivEst_def]
      have h1 : 1 / 2 < c₀.1 * x.1 := by
        have := (div_lt_iff₀ (mul_pos two_pos hc₀₁)).1 hx1_lo; linarith
      have h2 : c₀.2 * x.2 < 1 / 2 := by
        have := (lt_div_iff₀ (mul_pos two_pos hc₀₂)).1 hx2_hi; linarith
      linarith
    have hR_pos : ∀ x ∈ R, 0 < ENNReal.ofReal (scalePdf (powerProdPdf α₁ α₂) (1, 2) x) := by
      intro x hx
      rcases hx with ⟨⟨hx1_lo, hx1_hi⟩, ⟨hx2_lo, hx2_hi⟩⟩
      rw [ENNReal.ofReal_pos, scalePdf_def]
      have hx1_gt0 : 0 < x.1 := (by positivity : (0 : ℝ) < 1 / (2 * c₀.1)).trans hx1_lo
      have hx1_lt1 : x.1 < 1 := hx1_hi.trans ((div_lt_one hc₀₁).2 hc₀₁_gt1)
      have hx2_div_gt0 : 0 < x.2 / 2 := div_pos hx2_lo two_pos
      have hx2_div_lt1 : x.2 / 2 < 1 := by
        have h2 : 1 / (2 * c₀.2) < 1 := (div_lt_one (mul_pos two_pos hc₀₂)).2 (by linarith)
        linarith
      rw [div_one, powerProdPdf_def, powerPdf_def, powerPdf_def,
        ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hx1_gt0, hx1_lt1⟩ hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hx2_div_gt0, hx2_div_lt1⟩ hn)]
      exact mul_pos (by positivity) (mul_pos
        (mul_pos hα₁ (Real.rpow_pos_of_pos hx1_gt0 _))
        (mul_pos hα₂ (Real.rpow_pos_of_pos hx2_div_gt0 _)))
    have h_lt_inv : 1 / (2 * c₀.1) < 1 / c₀.1 :=
      div_lt_div_of_pos_left zero_lt_one hc₀₁ (by linarith)
    refine lt_of_lt_of_le ?_ (measure_mono hR_sub)
    rw [withDensity_apply _ hR_meas]
    let g : ℝ × ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (scalePdf (powerProdPdf α₁ α₂) (1, 2) x)
    have hg_meas : Measurable g :=
      (measurable_const.mul ((measurable_powerProdPdf α₁ α₂).comp
        ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _)))).ennreal_ofReal
    have hsupp_meas : MeasurableSet (Function.support g) :=
      (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage hg_meas
    change 0 < ∫⁻ x in R, g x
    rw [lintegral_pos_iff_support hg_meas, Measure.restrict_apply hsupp_meas]
    refine lt_of_lt_of_le ?_ (measure_mono fun x hx ↦ ⟨(hR_pos x hx).ne', hx⟩)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 h_lt_inv)).ne'
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hdom := strictlyDominatesOn_mixedEstimator hp₁ hp₂
    ((le_max_left _ _).trans hα_lo) ((le_max_right _ _).trans hα_lo) hα_hi
    power_isBowlLoss_sq (P := P) hδ_meas
    (fun θ _ ↦ by
      by_cases hθ : θ ∈ posOrderedParamSpace
      · rw [hP_mem hθ, ← weightedSqLoss_eq_weightedCompLoss]
        exact scaleEquivEst_integrable_weightedSqLoss hp₁ hp₂ (powerProdPdf_nonneg hα₁ hα₂)
          (measurable_powerProdPdf α₁ α₂) c₀ hθ.1 (hθ.1.trans_le hθ.2)
          (integrable_one_powerProd hα₁ hα₂) (integrable_fst_sq_powerProd hα₁ hα₂)
          (integrable_snd_sq_powerProd hα₁ hα₂)
      · dsimp [P]; rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hθ)]; exact integrable_zero_measure)
    (fun θ _ ↦ by
      by_cases hθ : θ ∈ posOrderedParamSpace
      · rw [hP_mem hθ, ← weightedSqLoss_eq_weightedCompLoss, ← scaleIre_def]
        exact power_scaleIre_integrable hp₁ hp₂ hα₁ hα₂ c₀ α hθ.1 (hθ.1.trans_le hθ.2)
      · dsimp [P]; rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hθ)]; exact integrable_zero_measure)
    (θ₀ := (1, 2)) (by norm_num) hprob
  rw [scaleIre_def, weightedSqLoss_eq_weightedCompLoss]
  obtain ⟨θ₁, _, hlt⟩ := hdom.2
  have hθ₁_pos : θ₁ ∈ posOrderedParamSpace := by
    by_contra hnot
    have hP0 : P θ₁ = 0 := by dsimp [P]; exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot)
    simp only [densityRisk_def, hP0, integral_zero_measure, lt_self_iff_false] at hlt
  simp only [densityRisk_def, hP_mem hθ₁_pos] at hlt
  refine ⟨fun θ hθ ↦ ?_, ⟨θ₁, hθ₁_pos, hlt⟩⟩
  have h := hdom.1 θ hθ.2
  simp only [densityRisk_def, hP_mem hθ] at h
  exact h

end PowerExampleMain

end Papers.arxiv_2301_00690
