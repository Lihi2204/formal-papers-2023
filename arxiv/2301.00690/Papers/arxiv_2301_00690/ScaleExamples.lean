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

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.BetaPrime.Basic
public import Papers.arxiv_2301_00690.Preliminaries
public import Papers.arxiv_2301_00690.GeneralInadmissibility
public import Papers.arxiv_2301_00690.LocationAdmissibility
public import Papers.arxiv_2301_00690.ScaleAdmissibility
public import Papers.arxiv_2301_00690.ScaleExampleBridges

/-!
# Example 5.1.1: Independent Gamma Scale Family

Formalization of `Example 5.1.1` (`Paper5.tex:780-803`) of Garg and Misra (`arXiv:2301.00690v1`),
verifying the hypotheses of Lemma 5.1 (a), Theorem 5.1 (a), and Theorem 3.1 under standard Lean
axioms (see `ScalePowerExample.lean` for `Example 5.1.2`):

- For `Z₁ ~ Gamma(α₁, 1)` and `Z₂ ~ Gamma(α₂, 1)` independent (`α₁, α₂ > 0`), the best scale
  equivariant estimator (BSEE) has constants `c₀ = (1 / (α₁ + 1), 1 / (α₂ + 1))`.
- The ratio `Z = Z₂ / Z₁` has Beta prime density `TauCeti.Probability.betaPrimePDFReal α₂ α₁`,
  and the conditional moments of `Z₁` given `Z = z` are
  `h₁(z) = (α₁ + α₂) / (1 + z)` and `h₂(z) = (α₁ + α₂ + 1)(α₁ + α₂) / (1 + z)²`.
- Likelihood-ratio monotonicity `S_{λ₁} ≤_{lr} S_{λ₂}` and kernel monotonicity `k(t, λ)` in
  `t ∈ (0, 1)` and `λ ∈ [1, ∞)` hold, giving `α₁(λ)` increasing and `α(λ)` decreasing on
  `[1, ∞)` (`Lemma 5.1 (a)`), with `lim_{λ → ∞} α(λ) = -∞`.
- Consequently (`Theorem 5.1 (a)` and `Theorem 3.1`), the isotonic regression estimators `δ_α^M`
  are admissible within the class `𝒟` for `α ≤ p₁ / (p₁ + p₂)`
  (`gamma_scaleIre_isAdmissibleInClass`), strictly ordered (`δ_{β₂}^M` dominates `δ_{β₁}^M`)
  for `p₁ / (p₁ + p₂) ≤ β₂ < β₁` (`gamma_scaleIre_strictlyDominatesOn_right`), and strictly
  dominate the BSEE `δ₀` for `max {0, (p₁ - p₂) / p₁} ≤ α < 1`
  (`gamma_scaleIre_strictlyDominatesOn_bsee`).

## Source correspondence

- `Example 5.1.1` (`Paper5.tex:780-803`): all definitions and theorems in this file, culminating
  in `gamma_scaleIre_isAdmissibleInClass`, `gamma_scaleIre_strictlyDominatesOn_right`, and
  `gamma_scaleIre_strictlyDominatesOn_bsee`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_00690

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

/-! ### Example 5.1.1: Independent Gamma Scale Family (`Paper5.tex:780-803`) -/

section GammaScaleExample

/-- Joint standardized density `f(z₁, z₂) = f₁(z₁) f₂(z₂)` for independent `Z₁ ~ Gamma(α₁, 1)`
and `Z₂ ~ Gamma(α₂, 1)` (`Example 5.1.1`, `Paper5.tex:780-782`). -/
noncomputable def gammaProdPdf (α₁ α₂ : ℝ) (z : ℝ × ℝ) : ℝ :=
  gammaPDFReal α₁ 1 z.1 * gammaPDFReal α₂ 1 z.2

@[simp]
theorem gammaProdPdf_def (α₁ α₂ : ℝ) (z : ℝ × ℝ) :
    gammaProdPdf α₁ α₂ z = gammaPDFReal α₁ 1 z.1 * gammaPDFReal α₂ 1 z.2 := by
  unfold gammaProdPdf; rfl

/-- Best scale equivariant estimator (BSEE) constants `c₀ = (1 / (α₁ + 1), 1 / (α₂ + 1))`
for independent `Gamma(α₁, 1)` and `Gamma(α₂, 1)` (`Example 5.1.1`, `Paper5.tex:783`). -/
noncomputable def gammaBseeConst (α₁ α₂ : ℝ) : ℝ × ℝ :=
  (1 / (α₁ + 1), 1 / (α₂ + 1))

@[simp]
theorem gammaBseeConst_def (α₁ α₂ : ℝ) :
    gammaBseeConst α₁ α₂ = (1 / (α₁ + 1), 1 / (α₂ + 1)) := by
  unfold gammaBseeConst; rfl

/-- Conditional first moment `h₁(z) = E[Z₁ | Z = z] = (α₁ + α₂) / (1 + z)` for `z > 0`
(`Example 5.1.1`, `Paper5.tex:791`). -/
noncomputable def gammaH1 (α₁ α₂ z : ℝ) : ℝ :=
  (α₁ + α₂) / (1 + z)

@[simp]
theorem gammaH1_def (α₁ α₂ z : ℝ) :
    gammaH1 α₁ α₂ z = (α₁ + α₂) / (1 + z) := by
  unfold gammaH1; rfl

/-- Conditional second moment
`h₂(z) = E[Z₁² | Z = z] = (α₁ + α₂ + 1)(α₁ + α₂) / (1 + z)²` for `z > 0`
(`Example 5.1.1`, `Paper5.tex:792`). -/
noncomputable def gammaH2 (α₁ α₂ z : ℝ) : ℝ :=
  (α₁ + α₂ + 1) * (α₁ + α₂) / (1 + z) ^ 2

@[simp]
theorem gammaH2_def (α₁ α₂ z : ℝ) :
    gammaH2 α₁ α₂ z = (α₁ + α₂ + 1) * (α₁ + α₂) / (1 + z) ^ 2 := by
  unfold gammaH2; rfl

theorem gammaProdPdf_nonneg {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (z : ℝ × ℝ) :
    0 ≤ gammaProdPdf α₁ α₂ z :=
  mul_nonneg (gammaPDFReal_nonneg hα₁ zero_lt_one z.1) (gammaPDFReal_nonneg hα₂ zero_lt_one z.2)

theorem gammaProdPdf_pos {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {z : ℝ × ℝ}
    (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) :
    0 < gammaProdPdf α₁ α₂ z :=
  mul_pos (gammaPDFReal_pos hα₁ zero_lt_one hz₁) (gammaPDFReal_pos hα₂ zero_lt_one hz₂)

theorem measurable_gammaProdPdf (α₁ α₂ : ℝ) : Measurable (gammaProdPdf α₁ α₂) :=
  ((measurable_gammaPDFReal α₁ 1).comp measurable_fst).mul
    ((measurable_gammaPDFReal α₂ 1).comp measurable_snd)

theorem measurable_gammaH1 (α₁ α₂ : ℝ) : Measurable (gammaH1 α₁ α₂) :=
  measurable_const.div (measurable_const.add measurable_id)

theorem measurable_gammaH2 (α₁ α₂ : ℝ) : Measurable (gammaH2 α₁ α₂) :=
  measurable_const.div ((measurable_const.add measurable_id).pow_const 2)

theorem gammaH1_nonneg {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 ≤ z) :
    0 ≤ gammaH1 α₁ α₂ z := by
  rw [gammaH1_def]
  positivity

theorem gammaH2_nonneg {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (z : ℝ) :
    0 ≤ gammaH2 α₁ α₂ z := by
  rw [gammaH2_def]
  exact div_nonneg (by positivity) (sq_nonneg _)

theorem gammaH2_pos {α₁ α₂ z : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 ≤ z) :
    0 < gammaH2 α₁ α₂ z := by
  rw [gammaH2_def]
  positivity

/-- The standardized joint measure induced by `gammaProdPdf α₁ α₂` equals the product measure
`(gammaMeasure α₁ 1).prod (gammaMeasure α₂ 1)`. -/
theorem densityMeasure_gammaProdPdf {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    densityMeasure volume (gammaProdPdf α₁ α₂) =
      (gammaMeasure α₁ 1).prod (gammaMeasure α₂ 1) := by
  have h_eq : gammaProdPdf α₁ α₂ =
      fun z : ℝ × ℝ ↦ gammaPDFReal α₁ 1 z.1 * gammaPDFReal α₂ 1 z.2 := rfl
  rw [h_eq,
    densityMeasure_prod_of_nonneg (gammaPDFReal_nonneg hα₁ zero_lt_one)
      (gammaPDFReal_nonneg hα₂ zero_lt_one)
      (measurable_gammaPDFReal α₁ 1) (measurable_gammaPDFReal α₂ 1),
    densityMeasure_def, densityMeasure_def,
    ← TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    ← TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]

/-- The standardized joint measure induced by `gammaProdPdf α₁ α₂` is a probability measure
when `α₁ > 0` and `α₂ > 0`. -/
theorem isProbabilityMeasure_gammaProdPdf {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsProbabilityMeasure (densityMeasure volume (gammaProdPdf α₁ α₂)) := by
  rw [densityMeasure_gammaProdPdf hα₁ hα₂]
  have := isProbabilityMeasure_gammaMeasure hα₁ zero_lt_one
  have := isProbabilityMeasure_gammaMeasure hα₂ zero_lt_one
  infer_instance

/-- Almost every sample `(Z₁, Z₂)` under `gammaProdPdf α₁ α₂` lies in `(0, ∞)²`. -/
theorem ae_pos_gammaProdPdf {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∀ᵐ z ∂(densityMeasure volume (gammaProdPdf α₁ α₂)), 0 < z.1 ∧ 0 < z.2 := by
  rw [densityMeasure_gammaProdPdf hα₁ hα₂]
  filter_upwards
    [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure (a := α₁) (r := 1) (b := α₂) (s := 1)]
    with z hz using ⟨hz.1, hz.2⟩

private lemma integrable_fst_pow_gammaProdPdf {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (n : ℕ) :
    Integrable (fun z : ℝ × ℝ ↦ z.1 ^ n) (densityMeasure volume (gammaProdPdf α₁ α₂)) := by
  rw [densityMeasure_gammaProdPdf hα₁ hα₂]
  have := isProbabilityMeasure_gammaMeasure hα₁ zero_lt_one
  have := isProbabilityMeasure_gammaMeasure hα₂ zero_lt_one
  exact (TauCeti.Probability.integrable_pow_gammaMeasure hα₁ zero_lt_one n).comp_fst
    (gammaMeasure α₂ 1)

private lemma integrable_snd_pow_gammaProdPdf {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (n : ℕ) :
    Integrable (fun z : ℝ × ℝ ↦ z.2 ^ n) (densityMeasure volume (gammaProdPdf α₁ α₂)) := by
  rw [densityMeasure_gammaProdPdf hα₁ hα₂]
  have := isProbabilityMeasure_gammaMeasure hα₁ zero_lt_one
  have := isProbabilityMeasure_gammaMeasure hα₂ zero_lt_one
  exact (TauCeti.Probability.integrable_pow_gammaMeasure hα₂ zero_lt_one n).comp_snd
    (gammaMeasure α₁ 1)

private lemma integral_fst_sq_gammaProdPdf {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∫ z : ℝ × ℝ, z.1 ^ 2 ∂(densityMeasure volume (gammaProdPdf α₁ α₂)) = α₁ * (α₁ + 1) := by
  rw [densityMeasure_gammaProdPdf hα₁ hα₂]
  have := isProbabilityMeasure_gammaMeasure hα₁ zero_lt_one
  have := isProbabilityMeasure_gammaMeasure hα₂ zero_lt_one
  rw [integral_prod _
    ((TauCeti.Probability.integrable_pow_gammaMeasure hα₁ zero_lt_one 2).comp_fst
      (gammaMeasure α₂ 1))]
  simp [TauCeti.Probability.integral_sq_gammaMeasure hα₁ zero_lt_one]

private lemma integral_snd_sq_gammaProdPdf {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∫ z : ℝ × ℝ, z.2 ^ 2 ∂(densityMeasure volume (gammaProdPdf α₁ α₂)) = α₂ * (α₂ + 1) := by
  rw [densityMeasure_gammaProdPdf hα₁ hα₂]
  have := isProbabilityMeasure_gammaMeasure hα₁ zero_lt_one
  have := isProbabilityMeasure_gammaMeasure hα₂ zero_lt_one
  rw [integral_prod _
    ((TauCeti.Probability.integrable_pow_gammaMeasure hα₂ zero_lt_one 2).comp_snd
      (gammaMeasure α₁ 1))]
  simp [TauCeti.Probability.integral_sq_gammaMeasure hα₂ zero_lt_one]

/-- Computation of the BSEE constants `c₀ = (1 / (α₁ + 1), 1 / (α₂ + 1))` from
`c_{0,i} = E[Z_i] / E[Z_i²]` (`Example 5.1.1`, `Paper5.tex:783`). -/
theorem gammaProdPdf_bsee_const {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    (∫ z : ℝ × ℝ, z.1 ∂(densityMeasure volume (gammaProdPdf α₁ α₂))) /
        (∫ z : ℝ × ℝ, z.1 ^ 2 ∂(densityMeasure volume (gammaProdPdf α₁ α₂))) =
      1 / (α₁ + 1) ∧
    (∫ z : ℝ × ℝ, z.2 ∂(densityMeasure volume (gammaProdPdf α₁ α₂))) /
        (∫ z : ℝ × ℝ, z.2 ^ 2 ∂(densityMeasure volume (gammaProdPdf α₁ α₂))) =
      1 / (α₂ + 1) := by
  have h1 : ∫ z : ℝ × ℝ, z.1 ∂(densityMeasure volume (gammaProdPdf α₁ α₂)) = α₁ := by
    rw [densityMeasure_gammaProdPdf hα₁ hα₂]
    have := isProbabilityMeasure_gammaMeasure hα₁ zero_lt_one
    have := isProbabilityMeasure_gammaMeasure hα₂ zero_lt_one
    have hi : Integrable (fun x : ℝ ↦ x) (gammaMeasure α₁ 1) := by
      simpa using TauCeti.Probability.integrable_pow_gammaMeasure hα₁ zero_lt_one 1
    rw [integral_prod _ (hi.comp_fst (gammaMeasure α₂ 1))]
    simp [TauCeti.Probability.integral_id_gammaMeasure hα₁ zero_lt_one]
  have h2 : ∫ z : ℝ × ℝ, z.2 ∂(densityMeasure volume (gammaProdPdf α₁ α₂)) = α₂ := by
    rw [densityMeasure_gammaProdPdf hα₁ hα₂]
    have := isProbabilityMeasure_gammaMeasure hα₁ zero_lt_one
    have := isProbabilityMeasure_gammaMeasure hα₂ zero_lt_one
    have hi : Integrable (fun x : ℝ ↦ x) (gammaMeasure α₂ 1) := by
      simpa using TauCeti.Probability.integrable_pow_gammaMeasure hα₂ zero_lt_one 1
    rw [integral_prod _ (hi.comp_snd (gammaMeasure α₁ 1))]
    simp [TauCeti.Probability.integral_id_gammaMeasure hα₂ zero_lt_one]
  rw [h1, h2, integral_fst_sq_gammaProdPdf hα₁ hα₂, integral_snd_sq_gammaProdPdf hα₁ hα₂]
  refine ⟨?_, ?_⟩
  · field_simp [hα₁.ne', (by linarith : α₁ + 1 ≠ 0)]
  · field_simp [hα₂.ne', (by linarith : α₂ + 1 ≠ 0)]

private lemma ae_pos_scaleMeasure_gammaProdPdf {α₁ α₂ : ℝ}
    {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2) :
    ∀ᵐ x ∂(scaleMeasure (gammaProdPdf α₁ α₂) θ), 0 < x.1 ∧ 0 < x.2 := by
  have hnull1 : volume {x : ℝ × ℝ | x.1 = 0} = 0 := by
    rw [Measure.volume_eq_prod,
      show {x : ℝ × ℝ | x.1 = 0} = ({0} : Set ℝ) ×ˢ univ by ext; simp,
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hnull2 : volume {x : ℝ × ℝ | x.2 = 0} = 0 := by
    rw [Measure.volume_eq_prod,
      show {x : ℝ × ℝ | x.2 = 0} = univ ×ˢ ({0} : Set ℝ) by ext; simp,
      Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hne1 : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hnull1
  have hne2 : ∀ᵐ x : ℝ × ℝ, x.2 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hnull2
  rw [scaleMeasure_def, densityMeasure_def]
  refine (ae_withDensity_iff ((measurable_const.mul ((measurable_gammaProdPdf α₁ α₂).comp
    ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _)))).ennreal_ofReal)).2 ?_
  filter_upwards [hne1, hne2] with x hx1_ne hx2_ne hx
  by_contra hnot; apply hx
  have hzero : scalePdf (gammaProdPdf α₁ α₂) θ x = 0 := by
    rw [scalePdf_def, gammaProdPdf_def]
    rcases not_and_or.1 hnot with hx1 | hx2
    · simp [gammaPDFReal, not_le.2 (div_neg_of_neg_of_pos
        (lt_of_le_of_ne (not_lt.1 hx1) hx1_ne) hθ₁)]
    · simp [gammaPDFReal, not_le.2 (div_neg_of_neg_of_pos
        (lt_of_le_of_ne (not_lt.1 hx2) hx2_ne) hθ₂)]
  change ENNReal.ofReal (scalePdf (gammaProdPdf α₁ α₂) θ x) = 0
  rw [hzero, ENNReal.ofReal_zero]

/-- Optimality of the BSEE `scaleEquivEst (1 / (α₁ + 1), 1 / (α₂ + 1))` among all
scale-equivariant estimators for independent Gamma scale parameters (`Example 5.1.1`). -/
theorem gammaBsee_minimizes_scale_risk {α₁ α₂ p₁ p₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2)
    {δ : ℝ × ℝ → ℝ × ℝ} (hδ : IsScaleEquivariant δ) :
    densityRisk (scaleMeasure (gammaProdPdf α₁ α₂)) (weightedSqLoss p₁ p₂)
        (scaleEquivEst (gammaBseeConst α₁ α₂)) θ ≤
      densityRisk (scaleMeasure (gammaProdPdf α₁ α₂)) (weightedSqLoss p₁ p₂) δ θ := by
  have := isProbabilityMeasure_gammaProdPdf hα₁ hα₂
  have hc := gammaProdPdf_bsee_const hα₁ hα₂
  have hint_one : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ))
      (densityMeasure volume (gammaProdPdf α₁ α₂)) := integrable_const (1 : ℝ)
  have hint₁ : Integrable (fun z : ℝ × ℝ ↦ z.1)
      (densityMeasure volume (gammaProdPdf α₁ α₂)) :=
    (integrable_fst_pow_gammaProdPdf hα₁ hα₂ 1).congr (ae_of_all _ fun z ↦ by simp)
  have hint₂ : Integrable (fun z : ℝ × ℝ ↦ z.2)
      (densityMeasure volume (gammaProdPdf α₁ α₂)) :=
    (integrable_snd_pow_gammaProdPdf hα₁ hα₂ 1).congr (ae_of_all _ fun z ↦ by simp)
  have hint₁_sq := integrable_fst_pow_gammaProdPdf hα₁ hα₂ 2
  have hint₂_sq := integrable_snd_pow_gammaProdPdf hα₁ hα₂ 2
  refine bsee_minimizes_scale_risk hp₁ hp₂ (measurable_gammaProdPdf α₁ α₂) hθ₁ hθ₂
    hc.1.symm hc.2.symm ?_ ?_ hint₁ hint₂ hint₁_sq hint₂_sq ?_
    (ae_pos_scaleMeasure_gammaProdPdf hθ₁ hθ₂) hδ
  · rw [integral_fst_sq_gammaProdPdf hα₁ hα₂]; positivity
  · rw [integral_snd_sq_gammaProdPdf hα₁ hα₂]; positivity
  · intro d
    exact scaleEquivEst_integrable_weightedSqLoss hp₁ hp₂ (gammaProdPdf_nonneg hα₁ hα₂)
      (measurable_gammaProdPdf α₁ α₂) d hθ₁ hθ₂ hint_one hint₁_sq hint₂_sq

private lemma mul_gammaProdPdf_eq_betaPrime_mul_gammaPDF {α₁ α₂ u z : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hu : 0 < u) (hz : 0 < z) :
    u * gammaProdPdf α₁ α₂ (u, u * z) =
      TauCeti.Probability.betaPrimePDFReal α₂ α₁ z *
        gammaPDFReal (α₁ + α₂) (1 + z) u := by
  have h1z : 0 < 1 + z := by linarith
  have hα12 : 0 < α₁ + α₂ := add_pos hα₁ hα₂
  rw [gammaProdPdf_def,
    TauCeti.Probability.gammaPDFReal_of_nonneg hu.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg (mul_pos hu hz).le,
    TauCeti.Probability.betaPrimePDFReal_of_pos hα₂ hα₁ hz,
    TauCeti.Probability.gammaPDFReal_of_nonneg hu.le,
    Real.one_rpow, Real.one_rpow, Real.mul_rpow hu.le hz.le,
    ProbabilityTheory.beta, add_comm α₂ α₁]
  have h_upow : u * (u ^ (α₁ - 1) * u ^ (α₂ - 1)) = u ^ (α₁ + α₂ - 1) := by
    calc u * (u ^ (α₁ - 1) * u ^ (α₂ - 1))
        = u ^ (1 : ℝ) * u ^ (α₁ - 1) * u ^ (α₂ - 1) := by rw [Real.rpow_one]; ring
      _ = u ^ (1 + (α₁ - 1) + (α₂ - 1)) := by rw [← Real.rpow_add hu, ← Real.rpow_add hu]
      _ = u ^ (α₁ + α₂ - 1) := by ring_nf
  have h_exp : Real.exp (-(1 * u)) * Real.exp (-(1 * (u * z))) =
      Real.exp (-((1 + z) * u)) := by rw [← Real.exp_add]; congr 1; ring
  have h_1zpow : (1 + z) ^ (-α₂ - α₁) * (1 + z) ^ (α₂ + α₁) = 1 := by
    rw [← Real.rpow_add h1z, show -α₂ - α₁ + (α₂ + α₁) = 0 by ring, Real.rpow_zero]
  have hz_eq : z ^ (α₂ - 1) = z ^ (α₂ - 1) * ((1 + z) ^ (-α₂ - α₁) * (1 + z) ^ (α₂ + α₁)) := by
    rw [h_1zpow, mul_one]
  have hG1 := (Real.Gamma_pos_of_pos hα₁).ne'
  have hG2 := (Real.Gamma_pos_of_pos hα₂).ne'
  have hG12 := (Real.Gamma_pos_of_pos hα12).ne'
  calc u * ((1 / Real.Gamma α₁ * u ^ (α₁ - 1) * Real.exp (-(1 * u))) *
          (1 / Real.Gamma α₂ * (u ^ (α₂ - 1) * z ^ (α₂ - 1)) * Real.exp (-(1 * (u * z)))))
      = (u * (u ^ (α₁ - 1) * u ^ (α₂ - 1))) *
          (Real.exp (-(1 * u)) * Real.exp (-(1 * (u * z)))) *
          z ^ (α₂ - 1) / (Real.Gamma α₁ * Real.Gamma α₂) := by ring
    _ = (z ^ (α₂ - 1) * (1 + z) ^ (-α₂ - α₁) /
          (Real.Gamma α₂ * Real.Gamma α₁ / Real.Gamma (α₁ + α₂))) *
          ((1 + z) ^ (α₁ + α₂) / Real.Gamma (α₁ + α₂) * u ^ (α₁ + α₂ - 1) *
            Real.exp (-((1 + z) * u))) := by
        rw [h_upow, h_exp, hz_eq]
        field_simp [hG1, hG2, hG12]
        rw [add_comm α₁ α₂, h_1zpow]

private lemma gammaProdPdf_slice_pow_integrableOn {α₁ α₂ z : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (n + 1) * gammaProdPdf α₁ α₂ (u, u * z)) (Ioi 0) volume := by
  have hint_g := (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi
    (add_pos hα₁ hα₂) (by linarith : 0 < 1 + z) (fun u : ℝ ↦ u ^ n)).1
    (TauCeti.Probability.integrable_pow_gammaMeasure (add_pos hα₁ hα₂) (by linarith) n)
  refine IntegrableOn.congr_fun
    (hint_g.const_mul (TauCeti.Probability.betaPrimePDFReal α₂ α₁ z))
    (fun u hu ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, ← TauCeti.Probability.gammaPDFReal_of_nonneg hu.le,
    ← mul_assoc, ← mul_gammaProdPdf_eq_betaPrime_mul_gammaPDF hα₁ hα₂ hu hz, pow_succ']
  ring

private lemma integral_pow_gammaProdPdf_slice {α₁ α₂ z : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ (n + 1) * gammaProdPdf α₁ α₂ (u, u * z) =
      TauCeti.Probability.betaPrimePDFReal α₂ α₁ z *
        ∫ u : ℝ, u ^ n ∂(gammaMeasure (α₁ + α₂) (1 + z)) := by
  have h_congr : EqOn (fun u : ℝ ↦ u ^ (n + 1) * gammaProdPdf α₁ α₂ (u, u * z))
      (fun u : ℝ ↦ TauCeti.Probability.betaPrimePDFReal α₂ α₁ z *
        (((1 + z) ^ (α₁ + α₂) / Real.Gamma (α₁ + α₂) * u ^ (α₁ + α₂ - 1) *
          Real.exp (-((1 + z) * u))) • u ^ n)) (Ioi 0) := by
    intro u hu
    dsimp only
    rw [smul_eq_mul, ← TauCeti.Probability.gammaPDFReal_of_nonneg hu.le,
      ← mul_assoc, ← mul_gammaProdPdf_eq_betaPrime_mul_gammaPDF hα₁ hα₂ hu hz, pow_succ']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h_congr, integral_const_mul,
    ← TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi
      (add_pos hα₁ hα₂) (by linarith) (fun u : ℝ ↦ u ^ n)]

/-- Conditional first-moment slice integral
`∫_{u > 0} u² f(u, u z) du = h₁(z) f_Z(z)` (`Example 5.1.1`, `Paper5.tex:791`). -/
theorem integral_sq_gammaProdPdf_slice {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {z : ℝ} (hz : 0 < z) :
    ∫ u in Ioi (0 : ℝ), u ^ 2 * gammaProdPdf α₁ α₂ (u, u * z) =
      gammaH1 α₁ α₂ z * TauCeti.Probability.betaPrimePDFReal α₂ α₁ z := by
  have h1 := integral_pow_gammaProdPdf_slice hα₁ hα₂ hz 1
  simp only [pow_one] at h1
  rw [h1, TauCeti.Probability.integral_id_gammaMeasure (add_pos hα₁ hα₂) (by linarith),
    gammaH1_def, mul_comm]

/-- Conditional second-moment slice integral
`∫_{u > 0} u³ f(u, u z) du = h₂(z) f_Z(z)` (`Example 5.1.1`, `Paper5.tex:792`). -/
theorem integral_cube_gammaProdPdf_slice {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {z : ℝ} (hz : 0 < z) :
    ∫ u in Ioi (0 : ℝ), u ^ 3 * gammaProdPdf α₁ α₂ (u, u * z) =
      gammaH2 α₁ α₂ z * TauCeti.Probability.betaPrimePDFReal α₂ α₁ z := by
  rw [integral_pow_gammaProdPdf_slice hα₁ hα₂ hz 2,
    TauCeti.Probability.integral_sq_gammaMeasure (add_pos hα₁ hα₂) (by linarith), gammaH2_def]
  ring

/-- **Lemma 5.1 (a) likelihood-ratio monotonicity**: for `0 < θ < 1`,
`z ↦ h₂(θ z) f_Z(θ z) / (h₂(z) f_Z(z))` is increasing on `(0, ∞)` (and hence on
`(0, c_{0,1} / c_{0,2}]`) (`Example 5.1.1`, `Paper5.tex:792`). -/
theorem gammaH2_mul_betaPrime_ratio_monotoneOn {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    MonotoneOn
      (fun z : ℝ ↦
        (gammaH2 α₁ α₂ (θ * z) * TauCeti.Probability.betaPrimePDFReal α₂ α₁ (θ * z)) /
          (gammaH2 α₁ α₂ z * TauCeti.Probability.betaPrimePDFReal α₂ α₁ z))
      (Ioi 0) := by
  have hpow : ∀ x : ℝ, 0 < x → (x ^ 2)⁻¹ * x ^ (-α₂ - α₁) = (x ^ (α₁ + α₂ + 2))⁻¹ := fun x hx ↦ by
    rw [show x ^ 2 = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_neg hx.le, ← Real.rpow_add hx,
      ← Real.rpow_neg hx.le]
    congr 1; ring
  have h_formula : ∀ z : ℝ, 0 < z →
      (gammaH2 α₁ α₂ (θ * z) * TauCeti.Probability.betaPrimePDFReal α₂ α₁ (θ * z)) /
        (gammaH2 α₁ α₂ z * TauCeti.Probability.betaPrimePDFReal α₂ α₁ z) =
      θ ^ (α₂ - 1) * ((1 + z) / (1 + θ * z)) ^ (α₁ + α₂ + 2) := by
    intro z hz
    have hθz : 0 < θ * z := mul_pos hθ₀ hz
    have h1z : 0 < 1 + z := by linarith
    have h1θz : 0 < 1 + θ * z := by linarith
    have hbeta_ne := (beta_pos hα₂ hα₁).ne'
    have hc_ne : (α₁ + α₂ + 1) * (α₁ + α₂) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    have hz_ne := (Real.rpow_pos_of_pos hz (α₂ - 1)).ne'
    have hp1_ne := (Real.rpow_pos_of_pos h1z (α₁ + α₂ + 2)).ne'
    have hp2_ne := (Real.rpow_pos_of_pos h1θz (α₁ + α₂ + 2)).ne'
    rw [gammaH2_def, gammaH2_def,
      TauCeti.Probability.betaPrimePDFReal_of_pos hα₂ hα₁ hθz,
      TauCeti.Probability.betaPrimePDFReal_of_pos hα₂ hα₁ hz,
      Real.mul_rpow hθ₀.le hz.le, Real.div_rpow h1z.le h1θz.le]
    calc (((α₁ + α₂ + 1) * (α₁ + α₂) / (1 + θ * z) ^ 2) *
            (θ ^ (α₂ - 1) * z ^ (α₂ - 1) * (1 + θ * z) ^ (-α₂ - α₁) / beta α₂ α₁)) /
          (((α₁ + α₂ + 1) * (α₁ + α₂) / (1 + z) ^ 2) *
            (z ^ (α₂ - 1) * (1 + z) ^ (-α₂ - α₁) / beta α₂ α₁))
        = (((α₁ + α₂ + 1) * (α₁ + α₂) / beta α₂ α₁) * (θ ^ (α₂ - 1) * z ^ (α₂ - 1)) *
            (((1 + θ * z) ^ 2)⁻¹ * (1 + θ * z) ^ (-α₂ - α₁))) /
          (((α₁ + α₂ + 1) * (α₁ + α₂) / beta α₂ α₁) * z ^ (α₂ - 1) *
            (((1 + z) ^ 2)⁻¹ * (1 + z) ^ (-α₂ - α₁))) := by ring
      _ = θ ^ (α₂ - 1) * ((1 + z) ^ (α₁ + α₂ + 2) / (1 + θ * z) ^ (α₁ + α₂ + 2)) := by
          rw [hpow _ h1θz, hpow _ h1z]; field_simp [hbeta_ne, hc_ne, hz_ne, hp1_ne, hp2_ne]
  intro z₁ hz₁ z₂ hz₂ hle
  dsimp only
  rw [h_formula z₁ hz₁, h_formula z₂ hz₂]
  have hz₁' : 0 < z₁ := hz₁
  have h1θz₁ : 0 < 1 + θ * z₁ := by have : 0 < θ * z₁ := mul_pos hθ₀ hz₁'; linarith
  have h1θz₂ : 0 < 1 + θ * z₂ := by have : 0 < θ * z₂ := mul_pos hθ₀ hz₂; linarith
  have hfrac_le : (1 + z₁) / (1 + θ * z₁) ≤ (1 + z₂) / (1 + θ * z₂) := by
    rw [div_le_div_iff₀ h1θz₁ h1θz₂]; nlinarith [sub_pos.2 hθ₁]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hfrac_le (by linarith)) (Real.rpow_nonneg hθ₀.le _)

/-- Restriction of `gammaH2_mul_betaPrime_ratio_monotoneOn` to `(0, c_{0,1} / c_{0,2}]`. -/
theorem gammaH2_mul_betaPrime_ratio_monotoneOn_Ioc {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (c₀ : ℝ × ℝ) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    MonotoneOn
      (fun z : ℝ ↦
        (gammaH2 α₁ α₂ (θ * z) * TauCeti.Probability.betaPrimePDFReal α₂ α₁ (θ * z)) /
          (gammaH2 α₁ α₂ z * TauCeti.Probability.betaPrimePDFReal α₂ α₁ z))
      (Ioc 0 (c₀.1 / c₀.2)) :=
  (gammaH2_mul_betaPrime_ratio_monotoneOn hα₁ hα₂ hθ₀ hθ₁).mono Ioc_subset_Ioi_self

private lemma betaPrimePDFReal_le_rpow {α₁ α₂ z : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) :
    TauCeti.Probability.betaPrimePDFReal α₂ α₁ z ≤ z ^ (α₂ - 1) / beta α₂ α₁ := by
  rw [TauCeti.Probability.betaPrimePDFReal_of_pos hα₂ hα₁ hz]
  refine div_le_div_of_nonneg_right ?_ (beta_pos hα₂ hα₁).le
  have h1 : (1 + z) ^ (-α₂ - α₁) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  nlinarith [Real.rpow_nonneg hz.le (α₂ - 1)]

private lemma gammaH2_mul_betaPrime_le_rpow {α₁ α₂ z : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : 0 < z) :
    gammaH2 α₁ α₂ z * TauCeti.Probability.betaPrimePDFReal α₂ α₁ z ≤
      ((α₁ + α₂ + 1) * (α₁ + α₂) / beta α₂ α₁) * z ^ (α₂ - 1) := by
  have hh2_le : gammaH2 α₁ α₂ z ≤ (α₁ + α₂ + 1) * (α₁ + α₂) := by
    rw [gammaH2_def]; exact div_le_self (by positivity) (by nlinarith [show 1 ≤ 1 + z by linarith])
  calc gammaH2 α₁ α₂ z * TauCeti.Probability.betaPrimePDFReal α₂ α₁ z
      ≤ ((α₁ + α₂ + 1) * (α₁ + α₂)) * (z ^ (α₂ - 1) / beta α₂ α₁) :=
        mul_le_mul hh2_le (betaPrimePDFReal_le_rpow hα₁ hα₂ hz)
          (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _) (by positivity)
    _ = ((α₁ + α₂ + 1) * (α₁ + α₂) / beta α₂ α₁) * z ^ (α₂ - 1) := by ring

private lemma gamma_tilt_integrableOn_Ioo {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn
      (fun s : ℝ ↦
        (1 - s) ^ 2 * gammaH2 α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) *
          TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * s / (c₀.2 * lam)))
      (Ioo 0 1) volume := by
  let B : ℝ := c₀.1 / (c₀.2 * lam)
  have hB : 0 < B := div_pos hc₀₁ (mul_pos hc₀₂ hlam)
  let C : ℝ := ((α₁ + α₂ + 1) * (α₁ + α₂) / beta α₂ α₁) * B ^ (α₂ - 1)
  have harg : Measurable (fun s : ℝ ↦ c₀.1 * s / (c₀.2 * lam)) :=
    (measurable_const.mul measurable_id).div_const _
  have h_meas : Measurable (fun s : ℝ ↦
      (1 - s) ^ 2 * gammaH2 α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) *
        TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * s / (c₀.2 * lam))) :=
    (((measurable_const.sub measurable_id).pow_const 2).mul
      ((measurable_gammaH2 α₁ α₂).comp harg)).mul
      ((TauCeti.Probability.measurable_betaPrimePDFReal α₂ α₁).comp harg)
  refine (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2
    (show (-1 : ℝ) < α₂ - 1 by linarith)).const_mul C).mono' h_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have harg_eq : c₀.1 * s / (c₀.2 * lam) = B * s := by dsimp [B]; ring
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (gammaH2_nonneg hα₁ hα₂ _))
    (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _)), harg_eq]
  have h1s_sq : (1 - s) ^ 2 ≤ 1 := pow_le_one₀ (sub_nonneg.2 hs.2.le) (by linarith [hs.1])
  calc (1 - s) ^ 2 * gammaH2 α₁ α₂ (B * s) * TauCeti.Probability.betaPrimePDFReal α₂ α₁ (B * s)
      ≤ 1 * (((α₁ + α₂ + 1) * (α₁ + α₂) / beta α₂ α₁) * (B * s) ^ (α₂ - 1)) := by
        rw [mul_assoc]
        exact mul_le_mul h1s_sq
          (gammaH2_mul_betaPrime_le_rpow hα₁ hα₂ (mul_pos hB hs.1))
          (mul_nonneg (gammaH2_nonneg hα₁ hα₂ _)
            (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _)) zero_le_one
    _ = C * s ^ (α₂ - 1) := by
        rw [Real.mul_rpow hB.le hs.1.le]
        dsimp [C]
        ring

private lemma gamma_tilt_den_pos {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {lam : ℝ} (hlam : 0 < lam) :
    0 < ∫ s in Ioo (0 : ℝ) 1,
      (1 - s) ^ 2 * gammaH2 α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) *
        TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * s / (c₀.2 * lam)) := by
  rw [integral_pos_iff_support_of_nonneg
    (fun s ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (gammaH2_nonneg hα₁ hα₂ _))
      (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _))
    (gamma_tilt_integrableOn_Ioo hα₁ hα₂ hc₀₁ hc₀₂ hlam)]
  have hvol : 0 < (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) := by
    rw [Measure.restrict_apply' measurableSet_Ioo, inter_self, Real.volume_Ioo]; simp
  refine lt_of_lt_of_le hvol (measure_mono fun s hs ↦ ?_)
  have hz : 0 < c₀.1 * s / (c₀.2 * lam) := by have := hs.1; positivity
  refine Function.mem_support.2 (mul_ne_zero
    (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 hs.2.ne'))
      (gammaH2_pos hα₁ hα₂ hz.le).ne') ?_)
  rw [TauCeti.Probability.betaPrimePDFReal_of_pos hα₂ hα₁ hz]
  have hbeta := (beta_pos hα₂ hα₁).ne'
  positivity

/-- Likelihood-ratio and stochastic dominance `S_{λ₁} ≤_{lr} S_{λ₂}` (and `S_{λ₁} ≤_{st} S_{λ₂}`)
for `1 ≤ λ₁ < λ₂` in the independent Gamma scale family (`Example 5.1.1`, `Paper5.tex:792`). -/
theorem gamma_scaleTiltMeasure_isLikelihoodRatioDominated {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    {lam₁ lam₂ : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₁₂ : lam₁ < lam₂) :
    IsLikelihoodRatioDominated
        (scaleTiltPdf (gammaH2 α₁ α₂) (TauCeti.Probability.betaPrimePDFReal α₂ α₁) c₀ lam₁)
        (scaleTiltPdf (gammaH2 α₁ α₂) (TauCeti.Probability.betaPrimePDFReal α₂ α₁) c₀ lam₂) ∧
      IsStochasticallyDominated
        (scaleTiltMeasure (gammaH2 α₁ α₂) (TauCeti.Probability.betaPrimePDFReal α₂ α₁) c₀ lam₁)
        (scaleTiltMeasure (gammaH2 α₁ α₂)
          (TauCeti.Probability.betaPrimePDFReal α₂ α₁) c₀ lam₂) := by
  have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans_le hlam₁
  have hlam₂_pos : 0 < lam₂ := hlam₁_pos.trans hlam₁₂
  refine scaleTiltMeasure_isLikelihoodRatioDominated_of_monotoneOn
    (gammaH2_nonneg hα₁ hα₂) (TauCeti.Probability.betaPrimePDFReal_nonneg α₂ α₁)
    (measurable_gammaH2 α₁ α₂) (TauCeti.Probability.measurable_betaPrimePDFReal α₂ α₁)
    hc₀₁ hc₀₂ ?_ (fun θ hθ ↦
      (gammaH2_mul_betaPrime_ratio_monotoneOn hα₁ hα₂ hθ.1 hθ.2).mono Ioo_subset_Ioi_self)
    hlam₁ hlam₁₂ (gamma_tilt_den_pos hα₁ hα₂ hc₀₁ hc₀₂ hlam₁_pos)
    (gamma_tilt_den_pos hα₁ hα₂ hc₀₁ hc₀₂ hlam₂_pos)
    (gamma_tilt_integrableOn_Ioo hα₁ hα₂ hc₀₁ hc₀₂ hlam₁_pos)
    (gamma_tilt_integrableOn_Ioo hα₁ hα₂ hc₀₁ hc₀₂ hlam₂_pos)
  intro z hz
  have hz0 : 0 < z := hz.1
  refine mul_pos (gammaH2_pos hα₁ hα₂ hz0.le) ?_
  rw [TauCeti.Probability.betaPrimePDFReal_of_pos hα₂ hα₁ hz0]
  have hbeta := beta_pos hα₂ hα₁
  positivity

/-- Closed-form kernel
`k(t, λ) = ((λ - 1) / ((1 - t) (α₁ + α₂ + 1))) (1 + c_{0,1} t / (c_{0,2} λ))`
for `t ∈ (0, 1)` and `λ ≥ 1` (`Example 5.1.1`, `Paper5.tex:793`). -/
theorem gamma_scaleKernel_eq {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {lam : ℝ} (hlam : 1 ≤ lam) :
    scaleKernel (gammaH1 α₁ α₂) (gammaH2 α₁ α₂) c₀ t lam =
      ((lam - 1) / ((1 - t) * (α₁ + α₂ + 1))) * (1 + c₀.1 * t / (c₀.2 * lam)) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hz_pos : 0 < c₀.1 * t / (c₀.2 * lam) := by have := ht.1; positivity
  rw [scaleKernel_eq_def, gammaH1_def, gammaH2_def]
  field_simp [(by linarith : 1 + c₀.1 * t / (c₀.2 * lam) ≠ 0),
    sub_ne_zero.2 ht.2.ne', (add_pos hα₁ hα₂).ne', (by linarith : α₁ + α₂ + 1 ≠ 0)]

/-- For fixed `λ ≥ 1`, `t ↦ k(t, λ)` is increasing on `(0, 1)` (`Example 5.1.1`,
`Paper5.tex:793-794`). -/
theorem gamma_scaleKernel_monotoneOn_t {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {lam : ℝ} (hlam : 1 ≤ lam) :
    MonotoneOn (fun t : ℝ ↦ scaleKernel (gammaH1 α₁ α₂) (gammaH2 α₁ α₂) c₀ t lam) (Ioo 0 1) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [gamma_scaleKernel_eq hα₁ hα₂ hc₀₁ hc₀₂ ht₁ hlam,
    gamma_scaleKernel_eq hα₁ hα₂ hc₀₁ hc₀₂ ht₂ hlam]
  have h1t₂ : 0 < 1 - t₂ := sub_pos.2 ht₂.2
  have hα121 : 0 < α₁ + α₂ + 1 := by linarith
  exact mul_le_mul
    (div_le_div_of_nonneg_left (sub_nonneg.2 hlam) (mul_pos h1t₂ hα121)
      (mul_le_mul_of_nonneg_right (by linarith) hα121.le))
    (by gcongr) (by have := ht₁.1; positivity) (by positivity)

/-- For fixed `t ∈ (0, 1)`, `λ ↦ k(t, λ)` is increasing on `[1, ∞)` (`Example 5.1.1`,
`Paper5.tex:794`). -/
theorem gamma_scaleKernel_monotoneOn_lam {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (fun lam : ℝ ↦ scaleKernel (gammaH1 α₁ α₂) (gammaH2 α₁ α₂) c₀ t lam) (Ici 1) := by
  have hid : ∀ x : ℝ, 0 < x →
      ((x - 1) / ((1 - t) * (α₁ + α₂ + 1))) * (1 + c₀.1 * t / (c₀.2 * x)) =
      (x - 1 + c₀.1 * t / c₀.2 - (c₀.1 * t / c₀.2) / x) / ((1 - t) * (α₁ + α₂ + 1)) := fun x hx ↦ by
    field_simp [hc₀₂.ne', hx.ne']; ring
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  dsimp only
  rw [gamma_scaleKernel_eq hα₁ hα₂ hc₀₁ hc₀₂ ht hlam₁,
    gamma_scaleKernel_eq hα₁ hα₂ hc₀₁ hc₀₂ ht hlam₂,
    hid lam₁ (zero_lt_one.trans_le hlam₁), hid lam₂ (zero_lt_one.trans_le hlam₂)]
  refine div_le_div_of_nonneg_right ?_ (mul_pos (sub_pos.2 ht.2) (by linarith)).le
  have h_inv_le : (c₀.1 * t / c₀.2) / lam₂ ≤ (c₀.1 * t / c₀.2) / lam₁ :=
    div_le_div_of_nonneg_left (by have := ht.1; positivity) (zero_lt_one.trans_le hlam₁) hle
  linarith

private lemma gamma_scaleAlpha1_num_den {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {lam : ℝ} (hlam : 0 < lam) :
    scaleAlpha1Num (gammaProdPdf α₁ α₂) c₀ lam =
      (lam - 1) * (c₀.1 ^ 2 / (c₀.2 * lam)) *
        ∫ t in Ioo (0 : ℝ) 1,
          gammaH1 α₁ α₂ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) *
            TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * t / (c₀.2 * lam)) ∧
    scaleAlpha1Den (gammaProdPdf α₁ α₂) c₀ lam =
      c₀.1 * (c₀.1 ^ 2 / (c₀.2 * lam)) *
        ∫ t in Ioo (0 : ℝ) 1,
          gammaH2 α₁ α₂ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) ^ 2 *
            TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * t / (c₀.2 * lam)) := by
  let B : ℝ := c₀.1 / (c₀.2 * lam)
  have hB : 0 < B := div_pos hc₀₁ (mul_pos hc₀₂ hlam)
  let h₁' : ℝ → ℝ := fun z ↦ if 0 < z then gammaH1 α₁ α₂ z else 0
  have hh₁'_nn : ∀ z, 0 ≤ h₁' z := fun z ↦ by
    dsimp [h₁']; split_ifs with hz
    · exact gammaH1_nonneg hα₁ hα₂ hz.le
    · exact le_rfl
  have hbase_int := (intervalIntegral.integrableOn_Ioo_rpow_iff hB).2
    (show (-1 : ℝ) < α₂ - 1 by linarith)
  have h1d1 : IntegrableOn (fun s : ℝ ↦ (c₀.1 - c₀.2 * lam * s) *
      (h₁' s * TauCeti.Probability.betaPrimePDFReal α₂ α₁ s)) (Ioo 0 B) volume := by
    have hmeas : Measurable (fun s : ℝ ↦ (c₀.1 - c₀.2 * lam * s) *
        (h₁' s * TauCeti.Probability.betaPrimePDFReal α₂ α₁ s)) :=
      (measurable_const.sub (measurable_const.mul measurable_id)).mul
        ((Measurable.ite (measurableSet_lt measurable_const measurable_id)
          (measurable_gammaH1 α₁ α₂) measurable_const).mul
          (TauCeti.Probability.measurable_betaPrimePDFReal α₂ α₁))
    refine (hbase_int.const_mul (c₀.1 * ((α₁ + α₂) / beta α₂ α₁))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hlin_nn : 0 ≤ c₀.1 - c₀.2 * lam * s := by
      have h1 : s * (c₀.2 * lam) < c₀.1 := (lt_div_iff₀ (mul_pos hc₀₂ hlam)).1 hs.2
      linarith
    have hlin_le : c₀.1 - c₀.2 * lam * s ≤ c₀.1 := by
      have : 0 ≤ c₀.2 * lam * s := mul_nonneg (mul_nonneg hc₀₂.le hlam.le) hs.1.le
      linarith
    have hh1_eq : h₁' s = gammaH1 α₁ α₂ s :=
      ite_eq_left_iff.mpr fun hn ↦ absurd hs.1 hn
    have hh1_le : gammaH1 α₁ α₂ s ≤ α₁ + α₂ := by
      rw [gammaH1_def]; exact div_le_self (by positivity) (by linarith [hs.1])
    rw [Real.norm_of_nonneg (mul_nonneg hlin_nn (mul_nonneg (hh₁'_nn s)
      (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _))), hh1_eq]
    calc (c₀.1 - c₀.2 * lam * s) *
            (gammaH1 α₁ α₂ s * TauCeti.Probability.betaPrimePDFReal α₂ α₁ s)
        ≤ c₀.1 * ((α₁ + α₂) * (s ^ (α₂ - 1) / beta α₂ α₁)) :=
          mul_le_mul hlin_le (mul_le_mul hh1_le (betaPrimePDFReal_le_rpow hα₁ hα₂ hs.1)
            (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _) (by positivity))
            (mul_nonneg (gammaH1_nonneg hα₁ hα₂ hs.1.le)
              (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _)) hc₀₁.le
      _ = (c₀.1 * ((α₁ + α₂) / beta α₂ α₁)) * s ^ (α₂ - 1) := by ring
  have h1d2 : IntegrableOn (fun s : ℝ ↦ (c₀.1 - c₀.2 * lam * s) ^ 2 *
      (gammaH2 α₁ α₂ s * TauCeti.Probability.betaPrimePDFReal α₂ α₁ s)) (Ioo 0 B) volume := by
    have hmeas : Measurable (fun s : ℝ ↦ (c₀.1 - c₀.2 * lam * s) ^ 2 *
        (gammaH2 α₁ α₂ s * TauCeti.Probability.betaPrimePDFReal α₂ α₁ s)) :=
      ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const 2).mul
        ((measurable_gammaH2 α₁ α₂).mul (TauCeti.Probability.measurable_betaPrimePDFReal α₂ α₁))
    refine (hbase_int.const_mul
      (c₀.1 ^ 2 * ((α₁ + α₂ + 1) * (α₁ + α₂) / beta α₂ α₁))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hlin_nn : 0 ≤ c₀.1 - c₀.2 * lam * s := by
      have h1 : s * (c₀.2 * lam) < c₀.1 := (lt_div_iff₀ (mul_pos hc₀₂ hlam)).1 hs.2
      linarith
    have hlin_sq : (c₀.1 - c₀.2 * lam * s) ^ 2 ≤ c₀.1 ^ 2 := by
      have : 0 ≤ c₀.2 * lam * s := mul_nonneg (mul_nonneg hc₀₂.le hlam.le) hs.1.le
      nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (gammaH2_nonneg hα₁ hα₂ _)
      (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _)))]
    calc (c₀.1 - c₀.2 * lam * s) ^ 2 *
            (gammaH2 α₁ α₂ s * TauCeti.Probability.betaPrimePDFReal α₂ α₁ s)
        ≤ c₀.1 ^ 2 * (((α₁ + α₂ + 1) * (α₁ + α₂) / beta α₂ α₁) * s ^ (α₂ - 1)) :=
          mul_le_mul hlin_sq (gammaH2_mul_betaPrime_le_rpow hα₁ hα₂ hs.1)
            (mul_nonneg (gammaH2_nonneg hα₁ hα₂ _)
              (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _)) (sq_nonneg _)
      _ = (c₀.1 ^ 2 * ((α₁ + α₂ + 1) * (α₁ + α₂) / beta α₂ α₁)) * s ^ (α₂ - 1) := by ring
  have hres := scaleAlpha1_num_den_eq_integral_Ioo (gammaProdPdf_nonneg hα₁ hα₂)
    (measurable_gammaProdPdf α₁ α₂) hh₁'_nn (gammaH2_nonneg hα₁ hα₂)
    (TauCeti.Probability.betaPrimePDFReal_nonneg α₂ α₁)
    (fun z hz ↦ by
      rw [integral_sq_gammaProdPdf_slice hα₁ hα₂ hz]
      dsimp [h₁']
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hz hn])
    (fun z hz ↦ integral_cube_gammaProdPdf_slice hα₁ hα₂ hz)
    (fun z hz ↦ by simpa using gammaProdPdf_slice_pow_integrableOn hα₁ hα₂ hz 1)
    (fun z hz ↦ by simpa using gammaProdPdf_slice_pow_integrableOn hα₁ hα₂ hz 2)
    hc₀₁ hc₀₂ hlam h1d1 h1d2
  refine ⟨?_, hres.2⟩
  rw [hres.1]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hz : 0 < c₀.1 * t / (c₀.2 * lam) := by have := ht.1; positivity
  dsimp [h₁']
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hz hn]

private lemma gamma_scaleAlpha1_eq_expectation {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {lam : ℝ} (hlam : 1 ≤ lam) :
    scaleAlpha1 (gammaProdPdf α₁ α₂) c₀ lam =
      (1 / c₀.1) * ∫ t : ℝ, scaleKernel (gammaH1 α₁ α₂) (gammaH2 α₁ α₂) c₀ t lam
        ∂(scaleTiltMeasure (gammaH2 α₁ α₂)
          (TauCeti.Probability.betaPrimePDFReal α₂ α₁) c₀ lam) := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hnd := gamma_scaleAlpha1_num_den hα₁ hα₂ hc₀₁ hc₀₂ hlam_pos
  refine scaleAlpha1_eq_expectation_scaleKernel (gammaH2_nonneg hα₁ hα₂)
    (TauCeti.Probability.betaPrimePDFReal_nonneg α₂ α₁)
    (measurable_gammaH2 α₁ α₂) (TauCeti.Probability.measurable_betaPrimePDFReal α₂ α₁)
    hc₀₁ hc₀₂ hlam_pos hnd.1 hnd.2 fun t ht ↦ ?_
  have hz : 0 < c₀.1 * t / (c₀.2 * lam) := by have := ht.1; positivity
  exact mul_ne_zero (sub_ne_zero.2 ht.2.ne') (gammaH2_pos hα₁ hα₂ hz.le).ne'

private lemma gamma_scaleKernel_integrable_tilt {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    {lam₁ lam₂ : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₂ : 1 ≤ lam₂) :
    Integrable (fun t : ℝ ↦ scaleKernel (gammaH1 α₁ α₂) (gammaH2 α₁ α₂) c₀ t lam₁)
      (scaleTiltMeasure (gammaH2 α₁ α₂) (TauCeti.Probability.betaPrimePDFReal α₂ α₁) c₀ lam₂) := by
  have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans_le hlam₁
  have hlam₂_pos : 0 < lam₂ := zero_lt_one.trans_le hlam₂
  let h₂ := gammaH2 α₁ α₂
  let f_Z := TauCeti.Probability.betaPrimePDFReal α₂ α₁
  have hmtilt := measurable_scaleTiltPdf (measurable_gammaH2 α₁ α₂)
    (TauCeti.Probability.measurable_betaPrimePDFReal α₂ α₁) c₀ lam₂
  rw [scaleTiltMeasure_eq_def, densityMeasure_def,
    integrable_withDensity_iff hmtilt.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let D : ℝ := ∫ s in Ioo (0 : ℝ) 1,
    (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂))
  have hD : 0 < D := gamma_tilt_den_pos hα₁ hα₂ hc₀₁ hc₀₂ hlam₂_pos
  let B₂ : ℝ := c₀.1 / (c₀.2 * lam₂)
  have hB₂ : 0 < B₂ := div_pos hc₀₁ (mul_pos hc₀₂ hlam₂_pos)
  let C : ℝ := ((lam₁ - 1) / (D * (α₁ + α₂ + 1))) * (1 + c₀.1 / (c₀.2 * lam₁)) *
    ((α₁ + α₂ + 1) * (α₁ + α₂) / beta α₂ α₁) * B₂ ^ (α₂ - 1)
  have hbase_int : Integrable (fun t : ℝ ↦ (Ioo (0 : ℝ) 1).indicator (fun t ↦ C * t ^ (α₂ - 1)) t)
      volume :=
    (integrable_indicator_iff measurableSet_Ioo).2
      (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2
        (show (-1 : ℝ) < α₂ - 1 by linarith)).const_mul C)
  have hmeas_prod : Measurable (fun t : ℝ ↦
      scaleKernel (gammaH1 α₁ α₂) h₂ c₀ t lam₁ *
        (ENNReal.ofReal (scaleTiltPdf h₂ f_Z c₀ lam₂ t)).toReal) := by
    have harg1 : Measurable (fun t : ℝ ↦ c₀.1 * t / (c₀.2 * lam₁)) :=
      (measurable_const.mul measurable_id).div_const _
    have hk_meas : Measurable (fun t : ℝ ↦ scaleKernel (gammaH1 α₁ α₂) h₂ c₀ t lam₁) := by
      simp_rw [scaleKernel_eq_def]
      exact (measurable_const.mul ((measurable_gammaH1 α₁ α₂).comp harg1)).div
        ((measurable_const.sub measurable_id).mul ((measurable_gammaH2 α₁ α₂).comp harg1))
    exact hk_meas.mul (ENNReal.measurable_toReal.comp hmtilt.ennreal_ofReal)
  refine hbase_int.mono' hmeas_prod.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [ENNReal.toReal_ofReal (scaleTiltPdf_nonneg (gammaH2_nonneg hα₁ hα₂)
    (TauCeti.Probability.betaPrimePDFReal_nonneg α₂ α₁) c₀ lam₂ t)]
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem ht]
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
    have hfac_le : 1 + c₀.1 * t / (c₀.2 * lam₁) ≤ 1 + c₀.1 / (c₀.2 * lam₁) := by
      have hnum : c₀.1 * t ≤ c₀.1 := by simpa using mul_le_mul_of_nonneg_left ht.2.le hc₀₁.le
      gcongr
    have harg₂ : c₀.1 * t / (c₀.2 * lam₂) = B₂ * t := by dsimp [B₂]; ring
    have hprod_eq : scaleKernel (gammaH1 α₁ α₂) h₂ c₀ t lam₁ * scaleTiltPdf h₂ f_Z c₀ lam₂ t =
        ((lam₁ - 1) / (D * (α₁ + α₂ + 1))) * (1 + c₀.1 * t / (c₀.2 * lam₁)) * (1 - t) *
          (h₂ (B₂ * t) * f_Z (B₂ * t)) := by
      rw [gamma_scaleKernel_eq hα₁ hα₂ hc₀₁ hc₀₂ ht hlam₁]
      have hst : scaleTiltPdf h₂ f_Z c₀ lam₂ t =
          (1 - t) ^ 2 * h₂ (B₂ * t) * f_Z (B₂ * t) / D := by
        rw [scaleTiltPdf_eq_def, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨ht.1, ht.2⟩ hn, harg₂]
      rw [hst]
      have hα121 : α₁ + α₂ + 1 ≠ 0 := by linarith
      field_simp [h1t.ne', hD.ne', hα121]
    have hlam₁_sub : 0 ≤ lam₁ - 1 := sub_nonneg.2 hlam₁
    rw [hprod_eq, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg hlam₁_sub (by positivity)) (by have := ht.1; positivity)) h1t.le)
      (mul_nonneg (gammaH2_nonneg hα₁ hα₂ _) (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _)))]
    calc ((lam₁ - 1) / (D * (α₁ + α₂ + 1))) * (1 + c₀.1 * t / (c₀.2 * lam₁)) * (1 - t) *
            (h₂ (B₂ * t) * f_Z (B₂ * t))
        ≤ ((lam₁ - 1) / (D * (α₁ + α₂ + 1))) * (1 + c₀.1 / (c₀.2 * lam₁)) * 1 *
            (((α₁ + α₂ + 1) * (α₁ + α₂) / beta α₂ α₁) * (B₂ * t) ^ (α₂ - 1)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hfac_le
            (div_nonneg hlam₁_sub (by positivity))) h1t_le h1t.le (by positivity))
            (gammaH2_mul_betaPrime_le_rpow hα₁ hα₂ (mul_pos hB₂ ht.1))
            (mul_nonneg (gammaH2_nonneg hα₁ hα₂ _)
              (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _)) (by positivity)
      _ = C * t ^ (α₂ - 1) := by
          rw [Real.mul_rpow hB₂.le ht.1.le]
          dsimp [C]
          ring
  · rw [indicator_of_notMem ht]
    have hst0 : scaleTiltPdf h₂ f_Z c₀ lam₂ t = 0 :=
      (scaleTiltPdf_eq_def _ _ _ _ _).trans
        (ite_eq_right_iff.mpr fun hp ↦ absurd ⟨hp.1, hp.2⟩ ht)
    dsimp [h₂, f_Z] at hst0
    rw [hst0]
    simp

/-- **Lemma 5.1 (a) for Gamma scale**: `α₁(λ)` is increasing on `[1, ∞)` (`Example 5.1.1`,
`Paper5.tex:794`). -/
theorem gamma_scaleAlpha1_monotoneOn {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) :
    MonotoneOn (scaleAlpha1 (gammaProdPdf α₁ α₂) c₀) (Ici 1) :=
  scaleAlpha1_monotoneOn (gammaH2_nonneg hα₁ hα₂)
    (TauCeti.Probability.betaPrimePDFReal_nonneg α₂ α₁) hc₀₁
    (fun _ hlam ↦ gamma_scaleAlpha1_eq_expectation hα₁ hα₂ hc₀₁ hc₀₂ hlam)
    (fun ha hab ↦ (gamma_scaleTiltMeasure_isLikelihoodRatioDominated hα₁ hα₂ hc₀₁ hc₀₂ ha hab).2)
    (fun _ ht ↦ gamma_scaleKernel_monotoneOn_lam hα₁ hα₂ hc₀₁ hc₀₂ ht)
    (fun _ hlam ↦ gamma_scaleKernel_monotoneOn_t hα₁ hα₂ hc₀₁ hc₀₂ hlam)
    (fun lam _ ↦ by
      have harg : Measurable (fun t : ℝ ↦ c₀.1 * t / (c₀.2 * lam)) :=
        (measurable_const.mul measurable_id).div_const _
      simp_rw [scaleKernel_eq_def]
      exact (measurable_const.mul ((measurable_gammaH1 α₁ α₂).comp harg)).div
        ((measurable_const.sub measurable_id).mul ((measurable_gammaH2 α₁ α₂).comp harg)))
    (fun _ hlam ↦ gamma_tilt_den_pos hα₁ hα₂ hc₀₁ hc₀₂ (zero_lt_one.trans_le hlam))
    (fun _ hlam ↦ gamma_tilt_integrableOn_Ioo hα₁ hα₂ hc₀₁ hc₀₂ (zero_lt_one.trans_le hlam))
    (fun _ hlam₁ _ hlam₂ ↦ gamma_scaleKernel_integrable_tilt hα₁ hα₂ hc₀₁ hc₀₂ hlam₁ hlam₂)

/-- **Lemma 5.1 (a) for Gamma scale**: `α(λ)` is decreasing on `[1, ∞)` (`Example 5.1.1`,
`Paper5.tex:794`). -/
theorem gamma_scaleAlpha_antitoneOn {α₁ α₂ p₁ p₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) :
    AntitoneOn (scaleAlpha p₁ p₂ (gammaProdPdf α₁ α₂) c₀) (Ici 1) :=
  scaleAlpha_antitoneOn hp₁ hp₂ (gamma_scaleAlpha1_monotoneOn hα₁ hα₂ hc₀₁ hc₀₂)

/-- Lower bound `α₁(λ) ≥ (λ - 1) / (c_{0,1} (α₁ + α₂ + 1))` for `λ ≥ 1`, implying
`α(λ) → -∞` as `λ → ∞` (`Example 5.1.1`, `Paper5.tex:795-797`). -/
theorem gamma_scaleAlpha1_ge {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {lam : ℝ} (hlam : 1 ≤ lam) :
    (lam - 1) / (c₀.1 * (α₁ + α₂ + 1)) ≤ scaleAlpha1 (gammaProdPdf α₁ α₂) c₀ lam := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  let μ := scaleTiltMeasure (gammaH2 α₁ α₂) (TauCeti.Probability.betaPrimePDFReal α₂ α₁) c₀ lam
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_scaleTiltMeasure (gammaH2_nonneg hα₁ hα₂)
      (TauCeti.Probability.betaPrimePDFReal_nonneg α₂ α₁) c₀ lam
      (gamma_tilt_den_pos hα₁ hα₂ hc₀₁ hc₀₂ hlam_pos)
      (gamma_tilt_integrableOn_Ioo hα₁ hα₂ hc₀₁ hc₀₂ hlam_pos)
  have hcompl : μ (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    dsimp [μ]
    rw [scaleTiltMeasure_eq_def, densityMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
    refine setLIntegral_eq_zero measurableSet_Ioo.compl fun t ht ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_Ioo] at ht
    simp [scaleTiltPdf_eq_def, ht]
  have hae : ∀ᵐ t ∂μ, (lam - 1) / (α₁ + α₂ + 1) ≤
      scaleKernel (gammaH1 α₁ α₂) (gammaH2 α₁ α₂) c₀ t lam := by
    filter_upwards [compl_mem_ae_iff.2 hcompl] with t ht
    rw [compl_compl] at ht
    rw [gamma_scaleKernel_eq hα₁ hα₂ hc₀₁ hc₀₂ ht hlam]
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
    have hα121 : 0 < α₁ + α₂ + 1 := by linarith
    have h1 : (lam - 1) / (α₁ + α₂ + 1) ≤ (lam - 1) / ((1 - t) * (α₁ + α₂ + 1)) := by
      rw [div_le_div_iff₀ hα121 (mul_pos h1t hα121)]
      nlinarith [sub_nonneg.2 hlam, mul_pos ht.1 hα121]
    have h2 : 1 ≤ 1 + c₀.1 * t / (c₀.2 * lam) := by
      have := ht.1
      linarith [show 0 ≤ c₀.1 * t / (c₀.2 * lam) by positivity]
    calc (lam - 1) / (α₁ + α₂ + 1)
        ≤ ((lam - 1) / ((1 - t) * (α₁ + α₂ + 1))) * 1 := by linarith
      _ ≤ ((lam - 1) / ((1 - t) * (α₁ + α₂ + 1))) * (1 + c₀.1 * t / (c₀.2 * lam)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hint_le : (lam - 1) / (α₁ + α₂ + 1) ≤
      ∫ t : ℝ, scaleKernel (gammaH1 α₁ α₂) (gammaH2 α₁ α₂) c₀ t lam ∂μ := by
    have h1 := integral_mono_ae (integrable_const _)
      (gamma_scaleKernel_integrable_tilt hα₁ hα₂ hc₀₁ hc₀₂ hlam hlam) hae
    simpa [integral_const, Measure.real, measure_univ] using h1
  rw [gamma_scaleAlpha1_eq_expectation hα₁ hα₂ hc₀₁ hc₀₂ hlam]
  have hα121 : α₁ + α₂ + 1 ≠ 0 := by linarith
  calc (lam - 1) / (c₀.1 * (α₁ + α₂ + 1))
      = (1 / c₀.1) * ((lam - 1) / (α₁ + α₂ + 1)) := by field_simp [hc₀₁.ne', hα121]
    _ ≤ (1 / c₀.1) * ∫ t : ℝ, scaleKernel (gammaH1 α₁ α₂) (gammaH2 α₁ α₂) c₀ t lam ∂μ :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)

/-- `inf_{λ ≥ 1} α(λ) = -∞` (`α(λ) → -∞` as `λ → ∞`) in the independent Gamma scale family
(`Example 5.1.1`, `Paper5.tex:797`). -/
theorem gamma_scaleAlpha_tendsto_atBot {α₁ α₂ p₁ p₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) :
    Tendsto (scaleAlpha p₁ p₂ (gammaProdPdf α₁ α₂) c₀) atTop atBot := by
  have h1 : Tendsto (fun lam : ℝ ↦ (lam - 1) / (c₀.1 * (α₁ + α₂ + 1))) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_div_const (by positivity)
  have h2 : Tendsto (scaleAlpha1 (gammaProdPdf α₁ α₂) c₀) atTop atTop :=
    tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (1 : ℝ)).mono fun lam hlam ↦
        gamma_scaleAlpha1_ge hα₁ hα₂ hc₀₁ hc₀₂ hlam) h1
  have hp12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  have hmul := h2.const_mul_atTop (div_pos hp₂ hp12)
  refine ((tendsto_const_nhds (x := p₁ / (p₁ + p₂))).add_atBot
    (tendsto_neg_atTop_atBot.comp hmul)).congr fun lam ↦ ?_
  rw [scaleAlpha_eq_def, Function.comp_apply, sub_eq_add_neg]

private lemma gamma_scaleIre_integrable {p₁ p₂ α₁ α₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (c₀ : ℝ × ℝ) (α : ℝ) {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2) :
    Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α x))
      (scaleMeasure (gammaProdPdf α₁ α₂) θ) := by
  have := isProbabilityMeasure_gammaProdPdf hα₁ hα₂
  exact scaleIre_integrable_weightedSqLoss hp₁ hp₂ (gammaProdPdf_nonneg hα₁ hα₂)
    (measurable_gammaProdPdf α₁ α₂) c₀ α hθ₁ hθ₂
    (integrable_const (1 : ℝ)) (integrable_fst_pow_gammaProdPdf hα₁ hα₂ 2)
    (integrable_snd_pow_gammaProdPdf hα₁ hα₂ 2)

private lemma gamma_scaleAlpha1Den_pos {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) {lam : ℝ} (hlam : 0 < lam) :
    0 < scaleAlpha1Den (gammaProdPdf α₁ α₂) c₀ lam := by
  rw [(gamma_scaleAlpha1_num_den hα₁ hα₂ hc₀₁ hc₀₂ hlam).2]
  have hd := gamma_tilt_den_pos hα₁ hα₂ hc₀₁ hc₀₂ hlam
  rw [show (∫ t in Ioo (0 : ℝ) 1,
      gammaH2 α₁ α₂ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) ^ 2 *
        TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * t / (c₀.2 * lam))) =
      ∫ s in Ioo (0 : ℝ) 1,
        (1 - s) ^ 2 * gammaH2 α₁ α₂ (c₀.1 * s / (c₀.2 * lam)) *
          TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * s / (c₀.2 * lam)) by
    congr 1 with s; ring]
  positivity

private lemma gamma_hint_v1_v2 {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (c₀ : ℝ × ℝ) (lam : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)))
        (scaleViolSet c₀ lam) (densityMeasure volume (gammaProdPdf α₁ α₂)) ∧
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ 2)
        (scaleViolSet c₀ lam) (densityMeasure volume (gammaProdPdf α₁ α₂)) := by
  have hint₁ : Integrable (fun z : ℝ × ℝ ↦ z.1)
      (densityMeasure volume (gammaProdPdf α₁ α₂)) :=
    (integrable_fst_pow_gammaProdPdf hα₁ hα₂ 1).congr (ae_of_all _ fun z ↦ by simp)
  have hint₂ : Integrable (fun z : ℝ × ℝ ↦ z.2)
      (densityMeasure volume (gammaProdPdf α₁ α₂)) :=
    (integrable_snd_pow_gammaProdPdf hα₁ hα₂ 1).congr (ae_of_all _ fun z ↦ by simp)
  refine ⟨?_, ?_⟩
  · refine ((hint₁.const_mul (|c₀.1| + |c₀.2| * |lam|)).add
      (hint₂.const_mul (|c₀.2| * |lam|))).integrableOn.mono'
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
  · refine (((integrable_fst_pow_gammaProdPdf hα₁ hα₂ 2).const_mul (2 * c₀.1 ^ 2)).add
      ((integrable_snd_pow_gammaProdPdf hα₁ hα₂ 2).const_mul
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

private lemma continuousOn_gamma_parametric_Ioo {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    {h_m : ℝ → ℝ} (hh_meas : Measurable h_m) (hh_nn : ∀ z, 0 < z → 0 ≤ h_m z)
    {M : ℝ} (hM : 0 ≤ M) (hh_le : ∀ z, 0 < z → h_m z ≤ M)
    (hh_cont : ∀ z, 0 < z → ContinuousAt h_m z) (k : ℕ) :
    ContinuousOn (fun lam : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1,
      h_m (c₀.1 * t / (c₀.2 * lam)) * (1 - t) ^ k *
        TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * t / (c₀.2 * lam))) (Ici 1) := by
  intro lam₀ hlam₀
  have hlam₀_ge : 1 ≤ lam₀ := hlam₀
  let Bnd : ℝ := (M / beta α₂ α₁) * max ((c₀.1 / (c₀.2 * (1 / 2))) ^ (α₂ - 1))
    ((c₀.1 / (c₀.2 * (lam₀ + 1))) ^ (α₂ - 1))
  have hint_bnd : IntegrableOn (fun t : ℝ ↦ Bnd * t ^ (α₂ - 1)) (Ioo 0 1) volume :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)).const_mul Bnd
  refine (continuousAt_of_dominated
    (F := fun lam t ↦ h_m (c₀.1 * t / (c₀.2 * lam)) * (1 - t) ^ k *
      TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * t / (c₀.2 * lam)))
    (bound := fun t : ℝ ↦ Bnd * t ^ (α₂ - 1))
    ?_ ?_ hint_bnd ?_).continuousWithinAt
  · refine Filter.Eventually.of_forall fun lam ↦ ?_
    have harg : Measurable (fun t : ℝ ↦ c₀.1 * t / (c₀.2 * lam)) :=
      (measurable_const.mul measurable_id).div_const _
    exact (((hh_meas.comp harg).mul ((measurable_const.sub measurable_id).pow_const k)).mul
      ((TauCeti.Probability.measurable_betaPrimePDFReal α₂ α₁).comp harg)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds lam₀ (by norm_num : (0 : ℝ) < 1 / 2)] with lam hlam
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hlam
    have hlam_lo : 1 / 2 < lam := by linarith
    have hlam_hi : lam < lam₀ + 1 := by linarith
    have hlam_pos : 0 < lam := by linarith
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_pos : 0 < t := ht.1
    set z : ℝ := c₀.1 * t / (c₀.2 * lam)
    have hz_pos : 0 < z := by dsimp [z]; positivity
    have h1t_pow : (1 - t) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.2 ht.2.le) (by linarith [ht.1])
    rw [Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (hh_nn z hz_pos) (pow_nonneg (sub_nonneg.2 ht.2.le) k))
      (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _))]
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
    calc h_m z * (1 - t) ^ k * TauCeti.Probability.betaPrimePDFReal α₂ α₁ z
        ≤ M * 1 * (z ^ (α₂ - 1) / beta α₂ α₁) :=
          mul_le_mul (mul_le_mul (hh_le z hz_pos) h1t_pow
            (pow_nonneg (sub_nonneg.2 ht.2.le) k) hM)
            (betaPrimePDFReal_le_rpow hα₁ hα₂ hz_pos)
            (TauCeti.Probability.betaPrimePDFReal_nonneg _ _ _) (by positivity)
      _ = ((M / beta α₂ α₁) * (c₀.1 / (c₀.2 * lam)) ^ (α₂ - 1)) * t ^ (α₂ - 1) := by
          rw [hz_rpow]; ring
      _ ≤ Bnd * t ^ (α₂ - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hbase_le (div_nonneg hM (beta_pos hα₂ hα₁).le))
            (Real.rpow_nonneg ht_pos.le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hlam₀_pos : 0 < lam₀ := zero_lt_one.trans_le hlam₀_ge
    have harg_cont : ContinuousAt (fun lam : ℝ ↦ c₀.1 * t / (c₀.2 * lam)) lam₀ :=
      ContinuousAt.div continuousAt_const (continuousAt_const.mul continuousAt_id)
        (mul_pos hc₀₂ hlam₀_pos).ne'
    have hz₀ : 0 < c₀.1 * t / (c₀.2 * lam₀) := by have := ht.1; positivity
    have hbp_ev : (fun lam : ℝ ↦
        TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * t / (c₀.2 * lam))) =ᶠ[nhds lam₀]
        fun lam : ℝ ↦ (c₀.1 * t / (c₀.2 * lam)) ^ (α₂ - 1) *
          (1 + c₀.1 * t / (c₀.2 * lam)) ^ (-α₂ - α₁) / beta α₂ α₁ := by
      filter_upwards [Metric.ball_mem_nhds lam₀ (by norm_num : (0 : ℝ) < 1 / 2)] with lam hlam
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hlam
      have hlam_pos : 0 < lam := by linarith
      have hz_pos : 0 < c₀.1 * t / (c₀.2 * lam) := by have := ht.1; positivity
      exact TauCeti.Probability.betaPrimePDFReal_of_pos hα₂ hα₁ hz_pos
    have hbp_cont : ContinuousAt (fun lam : ℝ ↦
        TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * t / (c₀.2 * lam))) lam₀ := by
      rw [continuousAt_congr hbp_ev]
      have hpos_den : 0 < 1 + c₀.1 * t / (c₀.2 * lam₀) := by linarith
      exact ((harg_cont.rpow_const (Or.inl hz₀.ne')).mul
        ((continuousAt_const.add harg_cont).rpow_const (Or.inl hpos_den.ne'))).div_const _
    exact ((ContinuousAt.comp (f := fun lam : ℝ ↦ c₀.1 * t / (c₀.2 * lam))
      (hh_cont _ hz₀) harg_cont).mul continuousAt_const).mul hbp_cont

/-- Continuity of `α₁(λ)` on `[1, ∞)` for the independent Gamma scale family. -/
theorem gamma_scaleAlpha1_continuousOn {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) :
    ContinuousOn (scaleAlpha1 (gammaProdPdf α₁ α₂) c₀) (Ici 1) := by
  let numInt : ℝ → ℝ := fun lam ↦ ∫ t in Ioo (0 : ℝ) 1,
    gammaH1 α₁ α₂ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) ^ 1 *
      TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * t / (c₀.2 * lam))
  let denInt : ℝ → ℝ := fun lam ↦ ∫ t in Ioo (0 : ℝ) 1,
    gammaH2 α₁ α₂ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) ^ 2 *
      TauCeti.Probability.betaPrimePDFReal α₂ α₁ (c₀.1 * t / (c₀.2 * lam))
  refine ContinuousOn.congr
    (f := fun lam ↦ ((lam - 1) * (c₀.1 ^ 2 / (c₀.2 * lam)) * numInt lam) /
      (c₀.1 * (c₀.1 ^ 2 / (c₀.2 * lam)) * denInt lam)) ?_ fun lam hlam ↦ by
    have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
    have hnd := gamma_scaleAlpha1_num_den hα₁ hα₂ hc₀₁ hc₀₂ hlam_pos
    dsimp only [numInt, denInt]
    simp only [pow_one]
    rw [scaleAlpha1_eq_def, hnd.1, hnd.2]
  have hscale_cont : ContinuousOn (fun lam : ℝ ↦ c₀.1 ^ 2 / (c₀.2 * lam)) (Ici 1) :=
    continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun lam hlam ↦
      (mul_pos hc₀₂ (zero_lt_one.trans_le hlam)).ne'
  have hnum_cont : ContinuousOn numInt (Ici 1) :=
    continuousOn_gamma_parametric_Ioo (M := α₁ + α₂) hα₁ hα₂ hc₀₁ hc₀₂
      (measurable_gammaH1 α₁ α₂) (fun z hz ↦ gammaH1_nonneg hα₁ hα₂ hz.le)
      (by positivity) (fun z hz ↦ by
        rw [gammaH1_def]; exact div_le_self (by positivity) (by linarith))
      (fun z hz ↦ continuousAt_const.div
        (continuousAt_const.add continuousAt_id) (by linarith)) 1
  have hden_cont : ContinuousOn denInt (Ici 1) :=
    continuousOn_gamma_parametric_Ioo (M := (α₁ + α₂ + 1) * (α₁ + α₂)) hα₁ hα₂ hc₀₁ hc₀₂
      (measurable_gammaH2 α₁ α₂) (fun z _ ↦ gammaH2_nonneg hα₁ hα₂ z)
      (by positivity) (fun z hz ↦ by
        rw [gammaH2_def]; exact div_le_self (by positivity) (by nlinarith))
      (fun z hz ↦ continuousAt_const.div
        ((continuousAt_const.add continuousAt_id).pow 2) (by positivity)) 2
  refine ContinuousOn.div
    (((continuousOn_id.sub continuousOn_const).mul hscale_cont).mul hnum_cont)
    ((continuousOn_const.mul hscale_cont).mul hden_cont) fun lam hlam ↦ ?_
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hden_pos := gamma_tilt_den_pos hα₁ hα₂ hc₀₁ hc₀₂ hlam_pos
  have hden_int_pos : 0 < denInt lam := by
    dsimp [denInt]
    convert hden_pos using 1
    congr 1 with s; ring
  positivity

/-- Continuity of `α(λ)` on `[1, ∞)` for the independent Gamma scale family. -/
theorem gamma_scaleAlpha_continuousOn {p₁ p₂ α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2) :
    ContinuousOn (scaleAlpha p₁ p₂ (gammaProdPdf α₁ α₂) c₀) (Ici 1) :=
  (continuousOn_const.sub (continuousOn_const.mul
    (gamma_scaleAlpha1_continuousOn hα₁ hα₂ hc₀₁ hc₀₂))).congr fun lam _ ↦
    (scaleAlpha_eq_def p₁ p₂ _ c₀ lam).symm

private lemma gamma_isBowlLoss_sq : IsBowlLoss (fun t : ℝ ↦ t ^ 2) where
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

/-- **Example 5.1.1 (Admissibility within `𝒟`, `Paper5.tex:802`)**:
For independent `Z_i ~ Gamma(α_i, 1)` (`α₁, α₂ > 0`) and BSEE constants
`c₀ = (1 / (α₁ + 1), 1 / (α₂ + 1))`, the isotonic regression estimator `δ_α^M` is admissible within
`𝒟 = {δ_α^M : α ∈ ℝ}` over `Θ₀⁺` whenever `α ≤ p₁ / (p₁ + p₂)`. -/
theorem gamma_scaleIre_isAdmissibleInClass {p₁ p₂ α₁ α₂ α : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα_hi : α ≤ p₁ / (p₁ + p₂)) :
    let c₀ : ℝ × ℝ := (1 / (α₁ + 1), 1 / (α₂ + 1))
    IsAdmissibleInClass posOrderedParamSpace (scaleIreClass p₁ p₂ c₀)
      (scaleMeasure (gammaProdPdf α₁ α₂)) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α) := by
  dsimp only
  set c₀ : ℝ × ℝ := (1 / (α₁ + 1), 1 / (α₂ + 1))
  have hc₀₁ : 0 < c₀.1 := by dsimp [c₀]; positivity
  have hc₀₂ : 0 < c₀.2 := by dsimp [c₀]; positivity
  exact scaleIre_isAdmissibleInClass_of_tendsto_atBot_a hp₁ hp₂
    (measurable_gammaProdPdf α₁ α₂) hc₀₂ (ae_pos_gammaProdPdf hα₁ hα₂)
    (gamma_scaleAlpha_continuousOn hα₁ hα₂ hc₀₁ hc₀₂)
    (gamma_scaleAlpha_tendsto_atBot hα₁ hα₂ hp₁ hp₂ hc₀₁ hc₀₂)
    (fun lam hlam β ↦ gamma_scaleIre_integrable hp₁ hp₂ hα₁ hα₂ c₀ β
      zero_lt_one (zero_lt_one.trans_le hlam))
    (fun lam _ ↦ (gamma_hint_v1_v2 hα₁ hα₂ c₀ lam).1)
    (fun lam _ ↦ (gamma_hint_v1_v2 hα₁ hα₂ c₀ lam).2)
    (fun lam hlam ↦ gamma_scaleAlpha1Den_pos hα₁ hα₂ hc₀₁ hc₀₂ (zero_lt_one.trans_le hlam))
    hα_hi

/-- **Example 5.1.1 (Right-tail ordering of IREs, `Paper5.tex:802`)**:
For `p₁ / (p₁ + p₂) ≤ β₂ < β₁`, `δ_{β₂}^M` strictly risk-dominates `δ_{β₁}^M` on `Θ₀⁺`
(hence `δ_{β₁}^M` is inadmissible for every `β₁ > p₁ / (p₁ + p₂)`). -/
theorem gamma_scaleIre_strictlyDominatesOn_right {p₁ p₂ α₁ α₂ β₁ β₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hβ₂_lo : p₁ / (p₁ + p₂) ≤ β₂) (hβ₂₁ : β₂ < β₁) :
    let c₀ : ℝ × ℝ := (1 / (α₁ + 1), 1 / (α₂ + 1))
    StrictlyDominatesOn posOrderedParamSpace
      (scaleMeasure (gammaProdPdf α₁ α₂)) (weightedSqLoss p₁ p₂)
      (scaleIre p₁ p₂ c₀ β₂) (scaleIre p₁ p₂ c₀ β₁) := by
  dsimp only
  set c₀ : ℝ × ℝ := (1 / (α₁ + 1), 1 / (α₂ + 1))
  have hc₀₁ : 0 < c₀.1 := by dsimp [c₀]; positivity
  have hc₀₂ : 0 < c₀.2 := by dsimp [c₀]; positivity
  have h_upper : ∀ lam ≥ 1, scaleAlpha p₁ p₂ (gammaProdPdf α₁ α₂) c₀ lam ≤ p₁ / (p₁ + p₂) := by
    intro lam hlam
    have h1 := gamma_scaleAlpha_antitoneOn hα₁ hα₂ hp₁ hp₂ hc₀₁ hc₀₂
      (le_rfl : (1 : ℝ) ∈ Ici 1) hlam hlam
    rwa [scaleAlpha_one] at h1
  exact scaleIre_strictlyDominatesOn_right hp₁ hp₂
    (measurable_gammaProdPdf α₁ α₂) hc₀₂ (ae_pos_gammaProdPdf hα₁ hα₂)
    h_upper hβ₂_lo hβ₂₁
    (fun θ hθ β ↦ gamma_scaleIre_integrable hp₁ hp₂ hα₁ hα₂ c₀ β hθ.1 (hθ.1.trans_le hθ.2))
    (fun θ _ ↦ (gamma_hint_v1_v2 hα₁ hα₂ c₀ (θ.2 / θ.1)).1)
    (fun θ _ ↦ (gamma_hint_v1_v2 hα₁ hα₂ c₀ (θ.2 / θ.1)).2)
    (fun θ hθ ↦ gamma_scaleAlpha1Den_pos hα₁ hα₂ hc₀₁ hc₀₂
      (div_pos (hθ.1.trans_le hθ.2) hθ.1))

/-- **Example 5.1.1 (Strict dominance over the BSEE, `Paper5.tex:802-803`)**:
For `max {0, (p₁ - p₂) / p₁} ≤ α < 1`, the isotonic regression estimator `δ_α^M` strictly
risk-dominates the BSEE `δ₀(X) = ((1 / (α₁ + 1)) X₁, (1 / (α₂ + 1)) X₂)` on `Θ₀⁺`. -/
theorem gamma_scaleIre_strictlyDominatesOn_bsee {p₁ p₂ α₁ α₂ α : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hα_lo : max 0 ((p₁ - p₂) / p₁) ≤ α) (hα_hi : α < 1) :
    let c₀ : ℝ × ℝ := (1 / (α₁ + 1), 1 / (α₂ + 1))
    StrictlyDominatesOn posOrderedParamSpace
      (scaleMeasure (gammaProdPdf α₁ α₂)) (weightedSqLoss p₁ p₂)
      (scaleIre p₁ p₂ c₀ α) (scaleEquivEst c₀) := by
  classical
  dsimp only
  set c₀ : ℝ × ℝ := (1 / (α₁ + 1), 1 / (α₂ + 1))
  have hc₀₁ : 0 < c₀.1 := by dsimp [c₀]; positivity
  have hc₀₂ : 0 < c₀.2 := by dsimp [c₀]; positivity
  have := isProbabilityMeasure_gammaProdPdf hα₁ hα₂
  let P : ℝ × ℝ → Measure (ℝ × ℝ) := fun θ ↦
    if θ ∈ posOrderedParamSpace then scaleMeasure (gammaProdPdf α₁ α₂) θ else 0
  have hP_mem : ∀ {θ : ℝ × ℝ}, θ ∈ posOrderedParamSpace →
      P θ = scaleMeasure (gammaProdPdf α₁ α₂) θ := fun h ↦
    ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)
  have hδ_meas : Measurable (scaleEquivEst c₀) :=
    (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)
  have hprob : 0 < P (1, 2) {x : ℝ × ℝ | (scaleEquivEst c₀ x).2 < (scaleEquivEst c₀ x).1} := by
    have h12_mem : (1, (2 : ℝ)) ∈ posOrderedParamSpace := ⟨zero_lt_one, by norm_num⟩
    rw [hP_mem h12_mem, scaleMeasure_def, densityMeasure_def]
    let R : Set (ℝ × ℝ) := Ioo (1 / c₀.1) (2 / c₀.1) ×ˢ Ioo 0 (1 / c₀.2)
    have hR_meas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
    have hR_sub : R ⊆ {x : ℝ × ℝ | (scaleEquivEst c₀ x).2 < (scaleEquivEst c₀ x).1} := by
      intro x hx
      rcases hx with ⟨⟨hx1_lo, _⟩, ⟨_, hx2_hi⟩⟩
      change (scaleEquivEst c₀ x).2 < (scaleEquivEst c₀ x).1
      rw [scaleEquivEst_def]
      have h1 : 1 < c₀.1 * x.1 := by
        have := (div_lt_iff₀ hc₀₁).1 hx1_lo; linarith
      have h2 : c₀.2 * x.2 < 1 := by
        have := (lt_div_iff₀ hc₀₂).1 hx2_hi; linarith
      linarith
    have hR_pos : ∀ x ∈ R, 0 < ENNReal.ofReal (scalePdf (gammaProdPdf α₁ α₂) (1, 2) x) := by
      intro x hx
      rcases hx with ⟨⟨hx1_lo, _⟩, ⟨hx2_lo, _⟩⟩
      rw [ENNReal.ofReal_pos, scalePdf_def]
      have hx1_gt0 : 0 < x.1 := (by positivity : (0 : ℝ) < 1 / c₀.1).trans hx1_lo
      have hx2_div_gt0 : 0 < x.2 / 2 := div_pos hx2_lo two_pos
      rw [div_one]
      exact mul_pos (by positivity) (gammaProdPdf_pos hα₁ hα₂ hx1_gt0 hx2_div_gt0)
    have h_lt_inv : 1 / c₀.1 < 2 / c₀.1 :=
      div_lt_div_of_pos_right (by norm_num) hc₀₁
    refine lt_of_lt_of_le ?_ (measure_mono hR_sub)
    rw [withDensity_apply _ hR_meas]
    let g : ℝ × ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (scalePdf (gammaProdPdf α₁ α₂) (1, 2) x)
    have hg_meas : Measurable g :=
      (measurable_const.mul ((measurable_gammaProdPdf α₁ α₂).comp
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
    gamma_isBowlLoss_sq (P := P) hδ_meas
    (fun θ _ ↦ by
      by_cases hθ : θ ∈ posOrderedParamSpace
      · rw [hP_mem hθ, ← weightedSqLoss_eq_weightedCompLoss]
        exact scaleEquivEst_integrable_weightedSqLoss hp₁ hp₂ (gammaProdPdf_nonneg hα₁ hα₂)
          (measurable_gammaProdPdf α₁ α₂) c₀ hθ.1 (hθ.1.trans_le hθ.2)
          (integrable_const (1 : ℝ)) (integrable_fst_pow_gammaProdPdf hα₁ hα₂ 2)
          (integrable_snd_pow_gammaProdPdf hα₁ hα₂ 2)
      · dsimp [P]; rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hθ)]; exact integrable_zero_measure)
    (fun θ _ ↦ by
      by_cases hθ : θ ∈ posOrderedParamSpace
      · rw [hP_mem hθ, ← weightedSqLoss_eq_weightedCompLoss, ← scaleIre_def]
        exact gamma_scaleIre_integrable hp₁ hp₂ hα₁ hα₂ c₀ α hθ.1 (hθ.1.trans_le hθ.2)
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

/-- Unconditional non-degenerate joint-hypothesis witness for `IsScaleEquivariant` and
`gammaBsee_minimizes_scale_risk` with `p₁ = 2`, `p₂ = 1`, `α₁ = 2`, `α₂ = 3`, `θ = (3, 5)`, and
`δ = scaleEquivEst (1 / 2, 1 / 3)`. -/
theorem gammaBsee_minimizes_scale_risk_witness :
    IsScaleEquivariant (scaleEquivEst (1 / 2, 1 / 3)) ∧
      densityRisk (scaleMeasure (gammaProdPdf 2 3)) (weightedSqLoss 2 1)
        (scaleEquivEst (gammaBseeConst 2 3)) (3, 5) ≤
      densityRisk (scaleMeasure (gammaProdPdf 2 3)) (weightedSqLoss 2 1)
        (scaleEquivEst (1 / 2, 1 / 3)) (3, 5) :=
  ⟨isScaleEquivariant_scaleEquivEst (1 / 2, 1 / 3),
    gammaBsee_minimizes_scale_risk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (isScaleEquivariant_scaleEquivEst (1 / 2, 1 / 3))⟩

/-- Standing-hypothesis non-vacuity witness for the formal refutations of `Lemma 5.1 (b)` and
`Theorem 5.1 (b)` on the independent Gamma scale family (`p₁ = 2`, `p₂ = 1`, `α₁ = 2`, `α₂ = 3`,
`c₀ = (1 / 3, 1 / 4)`). -/
theorem gamma_scale_refutation_nonvacuity :
    let c₀ : ℝ × ℝ := (1 / ((2 : ℝ) + 1), 1 / ((3 : ℝ) + 1))
    ¬ AntitoneOn (scaleAlpha1 (gammaProdPdf 2 3) c₀) (Ici 1) ∧
    ¬ MonotoneOn (scaleAlpha 2 1 (gammaProdPdf 2 3) c₀) (Ici 1) ∧
    ¬ Tendsto (scaleAlpha 2 1 (gammaProdPdf 2 3) c₀) atTop atTop ∧
    ¬ IsAdmissibleInClass posOrderedParamSpace (scaleIreClass 2 1 c₀)
        (scaleMeasure (gammaProdPdf 2 3)) (weightedSqLoss 2 1) (scaleIre 2 1 c₀ 1) := by
  dsimp only
  set c₀ : ℝ × ℝ := (1 / ((2 : ℝ) + 1), 1 / ((3 : ℝ) + 1))
  have hc₀₁ : 0 < c₀.1 := by dsimp [c₀]; positivity
  have hc₀₂ : 0 < c₀.2 := by dsimp [c₀]; positivity
  have hp₁ : (0 : ℝ) < 2 := by norm_num
  have hp₂ : (0 : ℝ) < 1 := by norm_num
  have hα₁ : (0 : ℝ) < 2 := by norm_num
  have hα₂ : (0 : ℝ) < 3 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_antitoneOn_scaleAlpha1 hc₀₂ (by norm_num : (1 : ℝ) < 2)
      (gamma_hint_v1_v2 hα₁ hα₂ c₀ 2).1
      (gamma_scaleAlpha1Den_pos hα₁ hα₂ hc₀₁ hc₀₂ (by norm_num))
  · exact not_monotoneOn_scaleAlpha hp₁ hp₂ hc₀₂ (by norm_num : (1 : ℝ) < 2)
      (gamma_hint_v1_v2 hα₁ hα₂ c₀ 2).1
      (gamma_scaleAlpha1Den_pos hα₁ hα₂ hc₀₁ hc₀₂ (by norm_num))
  · exact not_tendsto_scaleAlpha_atTop hp₁ hp₂ hc₀₂
      (fun lam hlam ↦ (gamma_hint_v1_v2 hα₁ hα₂ c₀ lam).1)
      (fun lam hlam ↦ gamma_scaleAlpha1Den_pos hα₁ hα₂ hc₀₁ hc₀₂ (zero_lt_one.trans hlam))
  · exact scaleIre_not_isAdmissibleInClass_of_gt_split hp₁ hp₂ (measurable_gammaProdPdf 2 3)
      hc₀₂ (ae_pos_gammaProdPdf hα₁ hα₂)
      (fun θ hθ β ↦ gamma_scaleIre_integrable hp₁ hp₂ hα₁ hα₂ c₀ β hθ.1 (hθ.1.trans_le hθ.2))
      (fun θ _ ↦ (gamma_hint_v1_v2 hα₁ hα₂ c₀ (θ.2 / θ.1)).1)
      (fun θ _ ↦ (gamma_hint_v1_v2 hα₁ hα₂ c₀ (θ.2 / θ.1)).2)
      (fun θ hθ ↦ gamma_scaleAlpha1Den_pos hα₁ hα₂ hc₀₁ hc₀₂
        (div_pos (hθ.1.trans_le hθ.2) hθ.1))
      (by norm_num : (2 : ℝ) / (2 + 1) < 1)

end GammaScaleExample

end Papers.arxiv_2301_00690
