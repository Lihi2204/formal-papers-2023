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

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Exponential.Basic
public import Papers.arxiv_2301_00690.Preliminaries
public import Papers.arxiv_2301_00690.GeneralInadmissibility
public import Papers.arxiv_2301_00690.LocationAdmissibility
public import Papers.arxiv_2301_00690.LocationExampleBridges

/-!
# Example 4.1.2: Bivariate Exponential Location Model

Formalization of `Example 4.1.2` (`Paper5.tex:403-410`) of Garg and Misra (2023), *Isotonic
Regression Estimators For Simultaneous Estimation of Order Restricted Location/Scale Parameters of
a Bivariate Distribution: A Unified Study* (`arXiv:2301.00690v1`):

* **Example 4.1.2 (`Paper5.tex:403-410`)**: Independent shifted exponential location model
  `X_i ~ Exp(θ_i, σ_i)` (`i = 1, 2`) with `θ₁ ≤ θ₂`, known `σ₁, σ₂ > 0`, and weighted squared
  error loss `L(θ, a) = p₁ (a₁ - θ₁)² + p₂ (a₂ - θ₂)²`:
  - Standardized densities `f_i(z) = (1 / σ_i) exp(-z / σ_i)` on `(0, ∞)` and joint product
    density `f(z₁, z₂) = f₁(z₁) f₂(z₂)`, bridged to `TauCeti.Probability.expMeasure`.
  - First moments `c₀ = (σ₁, σ₂)`, finite second moments, and optimality of the BLEE
    `δ₀(X) = (X₁ - σ₁, X₂ - σ₂)` among location-equivariant estimators.
  - Double-exponential marginal density `f_Z(z)` of `Z = Z₂ - Z₁`, log-concavity of `f_Z` on `ℝ`,
    monotonicity of `α₁(λ)` on `[0, ∞)` (`Lemma 4.1`), and exact tail identity
    `α₁^*(λ) = -λ / (2 σ₁)` for `λ ≥ σ₂ - σ₁` giving `α_∞ = -∞`.
  - Admissibility of `δ_α^M` within `𝒟` for `α ≤ p₁ / (p₁ + p₂)`, strict risk dominance for
    `p₁ / (p₁ + p₂) ≤ α₂ < α₁`, and strict dominance over the BLEE `(X₁ - σ₁, X₂ - σ₂)` for
    `max {0, (p₁ - p₂) / p₁} ≤ α < 1` (and in particular for `p₁ / (p₁ + p₂) ≤ α < 1`).

## Main declarations

- `Papers.«arxiv-2301.00690».expLocPdf`, `Papers.«arxiv-2301.00690».expProdPdf`,
  `Papers.«arxiv-2301.00690».expDiffPdf`
- `Papers.«arxiv-2301.00690».densityMeasure_expLocPdf`,
  `Papers.«arxiv-2301.00690».densityMeasure_expProdPdf`,
  `Papers.«arxiv-2301.00690».isProbabilityMeasure_expProdPdf`
- `Papers.«arxiv-2301.00690».expProdMeasure_moments`,
  `Papers.«arxiv-2301.00690».expProd_blee_minimizes_location_risk`
- `Papers.«arxiv-2301.00690».expProd_marginal_eq`,
  `Papers.«arxiv-2301.00690».isLogConcaveOn_expDiffPdf`
- `Papers.«arxiv-2301.00690».expProd_locAlpha1_antitoneOn`,
  `Papers.«arxiv-2301.00690».expProd_locAlpha1_tendsto_atBot`
- `Papers.«arxiv-2301.00690».expProd_locIre_isAdmissibleInClass`,
  `Papers.«arxiv-2301.00690».expProd_locIre_strictlyDominatesOn_right`,
  `Papers.«arxiv-2301.00690».expProd_locIre_strictlyDominatesOn_blee`,
  `Papers.«arxiv-2301.00690».expProd_locIre_strictlyDominatesOn_blee_of_ge`

## Source correspondence

- `Example 4.1.2` (`Paper5.tex:403-410`): all definitions and theorems in this module.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_00690

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

section Example412

/-- Exponential location-family standardized p.d.f. `f_i(z) = (1 / σ) exp(-z / σ)` for `z > 0`,
`0` otherwise (`Example 4.1.2`, `Paper5.tex:405`). -/
noncomputable def expLocPdf (σ z : ℝ) : ℝ :=
  if 0 < z then (1 / σ) * Real.exp (-z / σ) else 0

@[simp]
theorem expLocPdf_def (σ z : ℝ) :
    expLocPdf σ z = if 0 < z then (1 / σ) * Real.exp (-z / σ) else 0 := by
  unfold expLocPdf; rfl

theorem expLocPdf_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (z : ℝ) : 0 ≤ expLocPdf σ z := by
  rw [expLocPdf_def]
  split_ifs
  · positivity
  · exact le_rfl

theorem expLocPdf_pos {σ z : ℝ} (hσ : 0 < σ) (hz : 0 < z) : 0 < expLocPdf σ z := by
  rw [expLocPdf_def, ite_eq_left_iff.2 fun h ↦ absurd hz h]
  positivity

theorem measurable_expLocPdf (σ : ℝ) : Measurable (expLocPdf σ) := by
  unfold expLocPdf
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_id'.neg.div_const σ))

/-- Bridge between `densityMeasure volume (expLocPdf σ)` and `TauCeti.Probability.expMeasure σ⁻¹`
for `σ > 0`. -/
theorem densityMeasure_expLocPdf {σ : ℝ} (hσ : 0 < σ) :
    densityMeasure volume (expLocPdf σ) = expMeasure σ⁻¹ := by
  rw [densityMeasure_def, TauCeti.Probability.expMeasure_eq_withDensity σ⁻¹]
  refine withDensity_congr_ae ?_
  have hne : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using Real.volume_singleton
  filter_upwards [hne] with z hz
  rw [expLocPdf_def, exponentialPDF_eq]
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · have h1 : ¬ 0 < z := not_lt.2 hlt.le
    have h2 : ¬ 0 ≤ z := not_le.2 hlt
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h h1), ite_eq_right_iff.2 (fun h ↦ absurd h h2),
      ENNReal.ofReal_zero]
  · exact absurd rfl hz
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hgt h), ite_eq_left_iff.2 (fun h ↦ absurd hgt.le h)]
    congr 1
    field_simp [hσ.ne']

/-- Joint standardized p.d.f. `f(z₁, z₂) = f₁(z₁) f₂(z₂)` for independent exponential location
variables with scales `σ₁, σ₂ > 0` (`Example 4.1.2`, `Paper5.tex:403-405`). -/
noncomputable def expProdPdf (σ₁ σ₂ : ℝ) (z : ℝ × ℝ) : ℝ :=
  expLocPdf σ₁ z.1 * expLocPdf σ₂ z.2

@[simp]
theorem expProdPdf_def (σ₁ σ₂ : ℝ) (z : ℝ × ℝ) :
    expProdPdf σ₁ σ₂ z = expLocPdf σ₁ z.1 * expLocPdf σ₂ z.2 := by
  unfold expProdPdf; rfl

theorem expProdPdf_nonneg {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (z : ℝ × ℝ) :
    0 ≤ expProdPdf σ₁ σ₂ z :=
  mul_nonneg (expLocPdf_nonneg hσ₁ z.1) (expLocPdf_nonneg hσ₂ z.2)

theorem expProdPdf_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) {z : ℝ × ℝ}
    (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) :
    0 < expProdPdf σ₁ σ₂ z :=
  mul_pos (expLocPdf_pos hσ₁ hz₁) (expLocPdf_pos hσ₂ hz₂)

theorem measurable_expProdPdf (σ₁ σ₂ : ℝ) : Measurable (expProdPdf σ₁ σ₂) :=
  ((measurable_expLocPdf σ₁).comp measurable_fst).mul
    ((measurable_expLocPdf σ₂).comp measurable_snd)

/-- Product-measure representation of `densityMeasure volume (expProdPdf σ₁ σ₂)` for
`σ₁, σ₂ > 0`. -/
theorem densityMeasure_expProdPdf {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    densityMeasure volume (expProdPdf σ₁ σ₂) = (expMeasure σ₁⁻¹).prod (expMeasure σ₂⁻¹) := by
  have h_eq : expProdPdf σ₁ σ₂ = fun z : ℝ × ℝ ↦ expLocPdf σ₁ z.1 * expLocPdf σ₂ z.2 := rfl
  rw [h_eq,
    densityMeasure_prod_of_nonneg (expLocPdf_nonneg hσ₁.le) (expLocPdf_nonneg hσ₂.le)
      (measurable_expLocPdf σ₁) (measurable_expLocPdf σ₂),
    densityMeasure_expLocPdf hσ₁, densityMeasure_expLocPdf hσ₂]

/-- `densityMeasure volume (expProdPdf σ₁ σ₂)` is a probability measure for `σ₁, σ₂ > 0`. -/
theorem isProbabilityMeasure_expProdPdf {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    IsProbabilityMeasure (densityMeasure volume (expProdPdf σ₁ σ₂)) := by
  rw [densityMeasure_expProdPdf hσ₁ hσ₂]
  have := isProbabilityMeasure_expMeasure (inv_pos.2 hσ₁)
  have := isProbabilityMeasure_expMeasure (inv_pos.2 hσ₂)
  infer_instance

/-- First moments `c₀ = (σ₁, σ₂)` and finite second moments of
`densityMeasure volume (expProdPdf σ₁ σ₂)` (`Example 4.1.2`, `Paper5.tex:406`). -/
theorem expProdMeasure_moments {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    Integrable (fun z : ℝ × ℝ ↦ z.1) (densityMeasure volume (expProdPdf σ₁ σ₂)) ∧
    Integrable (fun z : ℝ × ℝ ↦ z.2) (densityMeasure volume (expProdPdf σ₁ σ₂)) ∧
    (∫ z : ℝ × ℝ, z.1 ∂(densityMeasure volume (expProdPdf σ₁ σ₂)) = σ₁) ∧
    (∫ z : ℝ × ℝ, z.2 ∂(densityMeasure volume (expProdPdf σ₁ σ₂)) = σ₂) ∧
    Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (densityMeasure volume (expProdPdf σ₁ σ₂)) ∧
    Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (densityMeasure volume (expProdPdf σ₁ σ₂)) := by
  rw [densityMeasure_expProdPdf hσ₁ hσ₂]
  have := isProbabilityMeasure_expMeasure (inv_pos.2 hσ₁)
  have := isProbabilityMeasure_expMeasure (inv_pos.2 hσ₂)
  have hi1 : Integrable (fun x : ℝ ↦ x) (expMeasure σ₁⁻¹) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure (inv_pos.2 hσ₁) 1
  have hi2 : Integrable (fun x : ℝ ↦ x) (expMeasure σ₂⁻¹) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure (inv_pos.2 hσ₂) 1
  have hval1 : ∫ z : ℝ × ℝ, z.1 ∂((expMeasure σ₁⁻¹).prod (expMeasure σ₂⁻¹)) = σ₁ := by
    rw [integral_prod _ (hi1.comp_fst (expMeasure σ₂⁻¹))]
    simp [TauCeti.Probability.integral_id_expMeasure (inv_pos.2 hσ₁)]
  have hval2 : ∫ z : ℝ × ℝ, z.2 ∂((expMeasure σ₁⁻¹).prod (expMeasure σ₂⁻¹)) = σ₂ := by
    rw [integral_prod _ (hi2.comp_snd (expMeasure σ₁⁻¹))]
    simp [TauCeti.Probability.integral_id_expMeasure (inv_pos.2 hσ₂)]
  exact ⟨hi1.comp_fst (expMeasure σ₂⁻¹), hi2.comp_snd (expMeasure σ₁⁻¹), hval1, hval2,
    (TauCeti.Probability.integrable_pow_expMeasure (inv_pos.2 hσ₁) 2).comp_fst (expMeasure σ₂⁻¹),
    (TauCeti.Probability.integrable_pow_expMeasure (inv_pos.2 hσ₂) 2).comp_snd (expMeasure σ₁⁻¹)⟩

/-- BLEE optimality of `(X₁ - σ₁, X₂ - σ₂)` (`c₀ = (σ₁, σ₂)`) for the bivariate exponential
location model (`Example 4.1.2`, `Paper5.tex:406`). -/
theorem expProd_blee_minimizes_location_risk {p₁ p₂ σ₁ σ₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {δ : ℝ × ℝ → ℝ × ℝ} (hδ : IsLocationEquivariant δ) (θ : ℝ × ℝ) :
    densityRisk (locationMeasure (expProdPdf σ₁ σ₂)) (weightedSqLoss p₁ p₂)
        (locEquivEst (σ₁, σ₂)) θ ≤
      densityRisk (locationMeasure (expProdPdf σ₁ σ₂)) (weightedSqLoss p₁ p₂) δ θ := by
  have : IsProbabilityMeasure (densityMeasure volume (expProdPdf σ₁ σ₂)) :=
    isProbabilityMeasure_expProdPdf hσ₁ hσ₂
  obtain ⟨hint₁, hint₂, hval₁, hval₂, hint₁_sq, hint₂_sq⟩ :=
    expProdMeasure_moments hσ₁ hσ₂
  have hmass : ∫ _z : ℝ × ℝ, (1 : ℝ) ∂(densityMeasure volume (expProdPdf σ₁ σ₂)) = 1 := by
    rw [integral_const, Measure.real, measure_univ]; simp
  have hcent₁ : Integrable (fun z : ℝ × ℝ ↦ (z.1 - σ₁) ^ 2)
      (densityMeasure volume (expProdPdf σ₁ σ₂)) := by
    have heq : (fun z : ℝ × ℝ ↦ (z.1 - σ₁) ^ 2) =
        fun z : ℝ × ℝ ↦ z.1 ^ 2 - (2 * σ₁) * z.1 + σ₁ ^ 2 := funext fun z ↦ by ring
    rw [heq]
    exact (hint₁_sq.sub (hint₁.const_mul (2 * σ₁))).add (integrable_const (σ₁ ^ 2))
  have hcent₂ : Integrable (fun z : ℝ × ℝ ↦ (z.2 - σ₂) ^ 2)
      (densityMeasure volume (expProdPdf σ₁ σ₂)) := by
    have heq : (fun z : ℝ × ℝ ↦ (z.2 - σ₂) ^ 2) =
        fun z : ℝ × ℝ ↦ z.2 ^ 2 - (2 * σ₂) * z.2 + σ₂ ^ 2 := funext fun z ↦ by ring
    rw [heq]
    exact (hint₂_sq.sub (hint₂.const_mul (2 * σ₂))).add (integrable_const (σ₂ ^ 2))
  exact @blee_minimizes_location_risk p₁ p₂ hp₁ hp₂ (expProdPdf σ₁ σ₂)
    (measurable_expProdPdf σ₁ σ₂) (σ₁, σ₂) hmass hval₁.symm hval₂.symm hint₁ hint₂
    hcent₁ hcent₂ (integrable_const (1 : ℝ)) δ hδ θ

/-- Marginal p.d.f. `f_Z(z)` of `Z = Z₂ - Z₁` for independent exponential location variables
(`Example 4.1.2`, `Paper5.tex:407-408`). -/
noncomputable def expDiffPdf (σ₁ σ₂ z : ℝ) : ℝ :=
  if z < 0 then (1 / (σ₁ + σ₂)) * Real.exp (z / σ₁)
  else (1 / (σ₁ + σ₂)) * Real.exp (-z / σ₂)

@[simp]
theorem expDiffPdf_def (σ₁ σ₂ z : ℝ) :
    expDiffPdf σ₁ σ₂ z =
      if z < 0 then (1 / (σ₁ + σ₂)) * Real.exp (z / σ₁)
      else (1 / (σ₁ + σ₂)) * Real.exp (-z / σ₂) := by
  unfold expDiffPdf; rfl

theorem expDiffPdf_nonneg {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (z : ℝ) :
    0 ≤ expDiffPdf σ₁ σ₂ z := by
  rw [expDiffPdf_def]
  split_ifs <;> positivity

theorem expDiffPdf_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (z : ℝ) :
    0 < expDiffPdf σ₁ σ₂ z := by
  rw [expDiffPdf_def]
  split_ifs <;> positivity

theorem continuous_expDiffPdf (σ₁ σ₂ : ℝ) : Continuous (expDiffPdf σ₁ σ₂) := by
  unfold expDiffPdf
  refine Continuous.if ?_
    (continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const σ₁)))
    (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const σ₂)))
  intro z hz
  change z ∈ frontier (Iio (0 : ℝ)) at hz
  rw [frontier_Iio] at hz
  rw [mem_singleton_iff.1 hz]
  simp

theorem measurable_expDiffPdf (σ₁ σ₂ : ℝ) : Measurable (expDiffPdf σ₁ σ₂) :=
  (continuous_expDiffPdf σ₁ σ₂).measurable

/-- Exponential tail integral `∫ s in Ioi a, exp (-c * s) = c⁻¹ * exp (-c * a)` for `c > 0` and
`a ≥ 0`. -/
private lemma integral_Ioi_exp_neg_mul {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    ∫ s in Ioi a, Real.exp (-c * s) = c⁻¹ * Real.exp (-c * a) := by
  have hm := TauCeti.Probability.measureReal_Ioi_expMeasure hc a
  rw [ite_eq_left_iff.2 (fun h ↦ absurd ha h)] at hm
  change (expMeasure c).real (Ioi a) = Real.exp (-(c * a)) at hm
  rw [← integral_indicator_one measurableSet_Ioi,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hc] at hm
  have h_eq : ∫ s in Ioi (0 : ℝ), (c * Real.exp (-(c * s))) • (Ioi a).indicator (1 : ℝ → ℝ) s =
      c * ∫ s in Ioi a, Real.exp (-c * s) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_const_mul]
    congr 1 with s
    by_cases hs_a : s ∈ Ioi a
    · have hs_0 : s ∈ Ioi (0 : ℝ) := Ioi_subset_Ioi ha hs_a
      rw [indicator_of_mem hs_0, indicator_of_mem hs_a, indicator_of_mem hs_a,
        Pi.one_apply, smul_eq_mul, mul_one]
      ring_nf
    · rw [indicator_of_notMem hs_a, mul_zero]
      exact indicator_apply_eq_zero.2 fun _ ↦ by rw [indicator_of_notMem hs_a, smul_zero]
  rw [h_eq, ← neg_mul] at hm
  exact (eq_inv_mul_iff_mul_eq₀ hc.ne').2 hm

/-- Marginal p.d.f. of `Z = Z₂ - Z₁` under `expProdPdf σ₁ σ₂` is the asymmetric double-exponential
density `expDiffPdf σ₁ σ₂` (`Example 4.1.2`, `Paper5.tex:407-408`). -/
theorem expProd_marginal_eq {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (z : ℝ) :
    expDiffPdf σ₁ σ₂ z = ∫ s : ℝ, expProdPdf σ₁ σ₂ (s, s + z) := by
  let a : ℝ := max 0 (-z)
  have ha : 0 ≤ a := le_max_left 0 (-z)
  let c : ℝ := σ₁⁻¹ + σ₂⁻¹
  have hc : 0 < c := by positivity
  have h_ind : (fun s : ℝ ↦ expProdPdf σ₁ σ₂ (s, s + z)) =
      (Ioi a).indicator
        (fun s : ℝ ↦ ((1 / (σ₁ * σ₂)) * Real.exp (-z / σ₂)) * Real.exp (-c * s)) := by
    ext s
    rw [expProdPdf_def, expLocPdf_def, expLocPdf_def]
    by_cases hs : s ∈ Ioi a
    · rw [indicator_of_mem hs]
      have hs1 : 0 < s := lt_of_le_of_lt (le_max_left 0 (-z)) (mem_Ioi.1 hs)
      have hs2 : 0 < s + z := by
        have : -z < s := lt_of_le_of_lt (le_max_right 0 (-z)) (mem_Ioi.1 hs)
        linarith
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hs1 h), ite_eq_left_iff.2 (fun h ↦ absurd hs2 h)]
      have hexp : -s / σ₁ + -(s + z) / σ₂ = -z / σ₂ + -c * s := by dsimp [c]; ring
      calc (1 / σ₁) * Real.exp (-s / σ₁) * ((1 / σ₂) * Real.exp (-(s + z) / σ₂))
          = (1 / (σ₁ * σ₂)) * (Real.exp (-s / σ₁) * Real.exp (-(s + z) / σ₂)) := by ring
        _ = (1 / (σ₁ * σ₂)) * Real.exp (-s / σ₁ + -(s + z) / σ₂) := by rw [← Real.exp_add]
        _ = ((1 / (σ₁ * σ₂)) * Real.exp (-z / σ₂)) * Real.exp (-c * s) := by
            rw [hexp, Real.exp_add]; ring
    · rw [indicator_of_notMem hs]
      have hle : s ≤ max 0 (-z) := not_lt.1 (mem_Ioi.not.1 hs)
      rcases le_max_iff.1 hle with hs0 | hsz
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h (not_lt.2 hs0)), zero_mul]
      · have hsz' : ¬ 0 < s + z := not_lt.2 (by linarith)
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hsz'), mul_zero]
  rw [h_ind, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_Ioi_exp_neg_mul hc ha, expDiffPdf_def]
  have h_pref : (1 / (σ₁ * σ₂)) * c⁻¹ = 1 / (σ₁ + σ₂) := by
    dsimp [c]; field_simp [hσ₁.ne', hσ₂.ne', (add_pos hσ₁ hσ₂).ne']; ring
  split_ifs with hz
  · have ha_eq : a = -z := max_eq_right (by linarith)
    rw [ha_eq]
    have hexp : -z / σ₂ + -c * (-z) = z / σ₁ := by dsimp [c]; field_simp [hσ₁.ne', hσ₂.ne']; ring
    symm
    calc ((1 / (σ₁ * σ₂)) * Real.exp (-z / σ₂)) * (c⁻¹ * Real.exp (-c * (-z)))
        = ((1 / (σ₁ * σ₂)) * c⁻¹) * (Real.exp (-z / σ₂) * Real.exp (-c * (-z))) := by ring
      _ = (1 / (σ₁ + σ₂)) * Real.exp (-z / σ₂ + -c * (-z)) := by rw [h_pref, ← Real.exp_add]
      _ = (1 / (σ₁ + σ₂)) * Real.exp (z / σ₁) := by rw [hexp]
  · have ha_eq : a = 0 := max_eq_left (by linarith [not_lt.1 hz])
    rw [ha_eq, mul_zero, Real.exp_zero, mul_one]
    symm
    calc ((1 / (σ₁ * σ₂)) * Real.exp (-z / σ₂)) * c⁻¹
        = ((1 / (σ₁ * σ₂)) * c⁻¹) * Real.exp (-z / σ₂) := by ring
      _ = (1 / (σ₁ + σ₂)) * Real.exp (-z / σ₂) := by rw [h_pref]

/-- Log-concavity of the double-exponential marginal density `expDiffPdf σ₁ σ₂` on `ℝ`
(`Example 4.1.2`, `Paper5.tex:407-409`). -/
theorem isLogConcaveOn_expDiffPdf {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    IsLogConcaveOn univ (expDiffPdf σ₁ σ₂) := by
  have hpos : ∀ z ∈ (univ : Set ℝ), 0 < expDiffPdf σ₁ σ₂ z :=
    fun z _ ↦ expDiffPdf_pos hσ₁ hσ₂ z
  rw [isLogConcaveOn_iff_concaveOn_log hpos]
  have h12 : 0 < σ₁ + σ₂ := add_pos hσ₁ hσ₂
  have hlog_eq : ∀ z : ℝ,
      Real.log (expDiffPdf σ₁ σ₂ z) = -Real.log (σ₁ + σ₂) + min (z / σ₁) (-z / σ₂) := by
    intro z
    rw [expDiffPdf_def]
    split_ifs with hz
    · have hmin : min (z / σ₁) (-z / σ₂) = z / σ₁ := by
        refine min_eq_left ?_
        have h1 : z / σ₁ < 0 := div_neg_of_neg_of_pos hz hσ₁
        have h2 : 0 < -z / σ₂ := div_pos (neg_pos.2 hz) hσ₂
        linarith
      rw [hmin, Real.log_mul (one_div_ne_zero h12.ne') (Real.exp_ne_zero _),
        one_div, Real.log_inv, Real.log_exp]
    · have hz0 : 0 ≤ z := not_lt.1 hz
      have hmin : min (z / σ₁) (-z / σ₂) = -z / σ₂ := by
        refine min_eq_right ?_
        have h1 : -z / σ₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hz0) hσ₂.le
        have h2 : 0 ≤ z / σ₁ := div_nonneg hz0 hσ₁.le
        linarith
      rw [hmin, Real.log_mul (one_div_ne_zero h12.ne') (Real.exp_ne_zero _),
        one_div, Real.log_inv, Real.log_exp]
  refine ⟨convex_univ, convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Function.comp_apply, smul_eq_mul, hlog_eq]
  have hmin_le : a * min (x / σ₁) (-x / σ₂) + b * min (y / σ₁) (-y / σ₂) ≤
      min ((a * x + b * y) / σ₁) (-(a * x + b * y) / σ₂) := by
    refine le_min ?_ ?_
    · have hx : min (x / σ₁) (-x / σ₂) ≤ x / σ₁ := min_le_left _ _
      have hy : min (y / σ₁) (-y / σ₂) ≤ y / σ₁ := min_le_left _ _
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      linarith [show a * (x / σ₁) + b * (y / σ₁) = (a * x + b * y) / σ₁ by ring]
    · have hx : min (x / σ₁) (-x / σ₂) ≤ -x / σ₂ := min_le_right _ _
      have hy : min (y / σ₁) (-y / σ₂) ≤ -y / σ₂ := min_le_right _ _
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      linarith [show a * (-x / σ₂) + b * (-y / σ₂) = -(a * x + b * y) / σ₂ by ring]
  calc a * (-Real.log (σ₁ + σ₂) + min (x / σ₁) (-x / σ₂)) +
        b * (-Real.log (σ₁ + σ₂) + min (y / σ₁) (-y / σ₂))
      = -(a + b) * Real.log (σ₁ + σ₂) +
          (a * min (x / σ₁) (-x / σ₂) + b * min (y / σ₁) (-y / σ₂)) := by ring
    _ = -Real.log (σ₁ + σ₂) +
          (a * min (x / σ₁) (-x / σ₂) + b * min (y / σ₁) (-y / σ₂)) := by rw [hab, neg_one_mul]
    _ ≤ -Real.log (σ₁ + σ₂) + min ((a * x + b * y) / σ₁) (-(a * x + b * y) / σ₂) := by linarith

/-- Shared analytic package (moment bounds, marginal positivity, `locTiltMeasure` integrability,
and continuity of `locAlpha1`) for Example 4.1.2. -/
private lemma expProd_analytic_package {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    (∀ lam ≥ 0, Integrable (fun z : ℝ × ℝ ↦ (locViolSet (σ₁, σ₂) lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + σ₁ - σ₂) * expProdPdf σ₁ σ₂ z) z) volume) ∧
    (∀ lam ≥ 0, Integrable (fun z : ℝ × ℝ ↦ (locViolSet (σ₁, σ₂) lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + σ₁ - σ₂) ^ 2 * expProdPdf σ₁ σ₂ z) z) volume) ∧
    (∀ lam ≥ 0, IntegrableOn (fun z : ℝ × ℝ ↦ z.2 - z.1 + lam + σ₁ - σ₂)
      (locViolSet (σ₁, σ₂) lam) (densityMeasure volume (expProdPdf σ₁ σ₂))) ∧
    (∀ lam ≥ 0, IntegrableOn (fun z : ℝ × ℝ ↦ (z.2 - z.1 + lam + σ₁ - σ₂) ^ 2)
      (locViolSet (σ₁, σ₂) lam) (densityMeasure volume (expProdPdf σ₁ σ₂))) ∧
    (∀ lam ≥ 0, 0 < ∫ s in Iio (0 : ℝ), s ^ 2 * expDiffPdf σ₁ σ₂ (s + σ₂ - σ₁ - lam)) ∧
    (∀ lam ≥ 0, 0 < locStarDen (expProdPdf σ₁ σ₂) (σ₁, σ₂) lam) ∧
    (∀ lam ≥ 0, IntegrableOn (fun s : ℝ ↦ s ^ 2 * expDiffPdf σ₁ σ₂ (s + σ₂ - σ₁ - lam))
      (Iio 0) volume) ∧
    (∀ lam₁ ≥ 0, ∀ lam₂ ≥ 0,
      Integrable (fun z : ℝ ↦ lam₁ / z) (locTiltMeasure (expDiffPdf σ₁ σ₂) (σ₁, σ₂) lam₂)) ∧
    (∀ p₁ p₂ : ℝ, ContinuousOn (locAlpha1 p₁ p₂ (expProdPdf σ₁ σ₂) (σ₁, σ₂)) (Ici 0)) := by
  have : IsProbabilityMeasure (densityMeasure volume (expProdPdf σ₁ σ₂)) :=
    isProbabilityMeasure_expProdPdf hσ₁ hσ₂
  obtain ⟨_, _, _, _, hint_sq1, hint_sq2⟩ := expProdMeasure_moments hσ₁ hσ₂
  have hm := fun lam ↦ integrable_viol_moments (expProdPdf_nonneg hσ₁.le hσ₂.le)
    (measurable_expProdPdf σ₁ σ₂) (integrable_const (1 : ℝ)) hint_sq1 hint_sq2 (σ₁, σ₂) lam
  have h12 : 0 < σ₁ + σ₂ := add_pos hσ₁ hσ₂
  let B : ℝ := (1 / (σ₁ + σ₂)) * Real.exp ((σ₂ - σ₁) / σ₁)
  have hB : 0 < B := by dsimp [B]; positivity
  let a : ℝ := 1 / σ₁
  have ha : 0 < a := by dsimp [a]; positivity
  have hbound : ∀ lam ≥ 0, ∀ s < 0,
      expDiffPdf σ₁ σ₂ (s + σ₂ - σ₁ - lam) ≤ B * Real.exp (a * s) := by
    intro lam hlam s _
    rw [expDiffPdf_def]
    dsimp [B, a]
    split_ifs with hneg
    · rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have hdiff : (σ₂ - σ₁) / σ₁ + (1 / σ₁) * s - (s + σ₂ - σ₁ - lam) / σ₁ = lam / σ₁ := by
        field_simp [hσ₁.ne']; ring
      linarith [show 0 ≤ lam / σ₁ by positivity]
    · rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have hge : 0 ≤ s + σ₂ - σ₁ - lam := not_lt.1 hneg
      have h1 : -(s + σ₂ - σ₁ - lam) / σ₂ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hge) hσ₂.le
      have h2 : 0 ≤ (σ₂ - σ₁) / σ₁ + (1 / σ₁) * s := by
        have hsum : (σ₂ - σ₁) / σ₁ + (1 / σ₁) * s = (s + σ₂ - σ₁) / σ₁ := by
          field_simp [hσ₁.ne']; ring
        rw [hsum]
        exact div_nonneg (by linarith) hσ₁.le
      linarith
  have hpos_pair : ∀ lam ≥ 0,
      IntegrableOn (fun s : ℝ ↦ s ^ 2 * expDiffPdf σ₁ σ₂ (s + σ₂ - σ₁ - lam))
        (Iio 0) volume →
      0 < ∫ s in Iio (0 : ℝ), s ^ 2 * expDiffPdf σ₁ σ₂ (s + σ₂ - σ₁ - lam) ∧
        0 < locStarDen (expProdPdf σ₁ σ₂) (σ₁, σ₂) lam := by
    intro lam hlam hden_int
    refine locStarDen_pos_of_open_pos (expProdPdf_nonneg hσ₁.le hσ₂.le)
      (measurable_expProdPdf σ₁ σ₂) (expDiffPdf_nonneg hσ₁.le hσ₂.le) (σ₁, σ₂) lam
      (fun z _ ↦ expDiffPdf_pos hσ₁ hσ₂ z) (hm lam).2.2.2 hden_int
      (isOpen_Ioi.prod isOpen_Ioi)
      (fun z hz ↦ expProdPdf_pos hσ₁ hσ₂ (mem_Ioi.1 hz.1) (mem_Ioi.1 hz.2))
      ⟨(σ₁ + lam + 1, 1), ?_, ⟨mem_Ioi.2 (by linarith), mem_Ioi.2 zero_lt_one⟩⟩ hlam
    rw [locViolSet_eq_def]
    change (1 : ℝ) - (σ₁ + lam + 1) < σ₂ - σ₁ - lam
    linarith
  obtain ⟨hint_den, hint_k, hcont⟩ := locTilt_integrable_and_continuousOn_of_exp_bound
    (expProdPdf_nonneg hσ₁.le hσ₂.le) (measurable_expProdPdf σ₁ σ₂)
    (expDiffPdf_nonneg hσ₁.le hσ₂.le) (continuous_expDiffPdf σ₁ σ₂)
    (fun z ↦ expProd_marginal_eq hσ₁ hσ₂ z) (σ₁, σ₂) hB ha hbound
    (fun lam _ ↦ (hm lam).1) (fun lam _ ↦ (hm lam).2.1)
    (fun lam hlam ↦ (hpos_pair lam hlam
      (((integrableOn_abs_pow_mul_exp_Iio ha 2).const_mul B).mono'
        (((measurable_id'.pow_const 2).mul ((measurable_expDiffPdf σ₁ σ₂).comp
          (((measurable_id'.add_const _).sub_const _).sub_const _))).aestronglyMeasurable)
        (by
          rw [ae_restrict_iff' measurableSet_Iio]
          refine ae_of_all _ fun s hs ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_pow,
            abs_of_nonneg (expDiffPdf_nonneg hσ₁.le hσ₂.le _)]
          have h1 := mul_le_mul_of_nonneg_left (hbound lam hlam s (mem_Iio.1 hs))
            (pow_nonneg (abs_nonneg s) 2)
          linarith [show B * (|s| ^ 2 * Real.exp (a * s)) =
            |s| ^ 2 * (B * Real.exp (a * s)) by ring]))).1)
  have hden := fun lam hlam ↦ hpos_pair lam hlam (hint_den lam hlam)
  exact ⟨fun lam _ ↦ (hm lam).1, fun lam _ ↦ (hm lam).2.1, fun lam _ ↦ (hm lam).2.2.1,
    fun lam _ ↦ (hm lam).2.2.2, fun lam hlam ↦ (hden lam hlam).1,
    fun lam hlam ↦ (hden lam hlam).2, hint_den, hint_k, hcont⟩

/-- **Lemma 4.1 for Example 4.1.2 (monotonicity of `α₁`)**: `α₁(λ)` is antitone on `[0, ∞)`
(`Paper5.tex:407-409`). -/
theorem expProd_locAlpha1_antitoneOn {p₁ p₂ σ₁ σ₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    AntitoneOn (locAlpha1 p₁ p₂ (expProdPdf σ₁ σ₂) (σ₁, σ₂)) (Ici 0) := by
  obtain ⟨hint₁, hint₂, _, _, hden_pos, _, hint_den, hint_k, _⟩ :=
    expProd_analytic_package hσ₁ hσ₂
  have hlc := isLogConcaveOn_expDiffPdf hσ₁ hσ₂
  have hlc_Iio : IsLogConcaveOn (Iio ((σ₁, σ₂).2 - (σ₁, σ₂).1)) (expDiffPdf σ₁ σ₂) :=
    ⟨convex_Iio _, fun z _ ↦ hlc.2.1 z (mem_univ z),
      fun z w _ _ α hα0 hα1 ↦ hlc.2.2 (mem_univ z) (mem_univ w) hα0 hα1⟩
  refine locAlpha1_antitoneOn hp₁ hp₂ (locAlphaStar_antitoneOn
    (expProdPdf_nonneg hσ₁.le hσ₂.le) (measurable_expProdPdf σ₁ σ₂)
    (expDiffPdf_nonneg hσ₁.le hσ₂.le) (measurable_expDiffPdf σ₁ σ₂)
    (fun z ↦ expProd_marginal_eq hσ₁ hσ₂ z) (σ₁, σ₂)
    (fun z _ ↦ expDiffPdf_pos hσ₁ hσ₂ z)
    (continuous_expDiffPdf σ₁ σ₂).continuousOn
    hlc_Iio hint₁ hint₂ hden_pos hint_den hint_k)

/-- Exact formula `α₁^*(λ) = -λ / (2 σ₁)` for `λ ≥ σ₂ - σ₁` in Example 4.1.2 (`Paper5.tex:409`). -/
private lemma expProd_locAlphaStar_eq_of_ge {σ₁ σ₂ lam : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hlam : σ₂ - σ₁ ≤ lam) :
    locAlphaStar (expProdPdf σ₁ σ₂) (σ₁, σ₂) lam = -lam / (2 * σ₁) := by
  have : IsProbabilityMeasure (densityMeasure volume (expProdPdf σ₁ σ₂)) :=
    isProbabilityMeasure_expProdPdf hσ₁ hσ₂
  obtain ⟨_, _, _, _, hint_sq1, hint_sq2⟩ := expProdMeasure_moments hσ₁ hσ₂
  have hm := integrable_viol_moments (expProdPdf_nonneg hσ₁.le hσ₂.le)
    (measurable_expProdPdf σ₁ σ₂) (integrable_const (1 : ℝ)) hint_sq1 hint_sq2 (σ₁, σ₂) lam
  rw [locAlphaStar_eq_marginal_integral (expProdPdf_nonneg hσ₁.le hσ₂.le)
    (measurable_expProdPdf σ₁ σ₂) (fun z ↦ expProd_marginal_eq hσ₁ hσ₂ z) (σ₁, σ₂) lam
    hm.1 hm.2.1]
  have h12 : 0 < σ₁ + σ₂ := add_pos hσ₁ hσ₂
  let K : ℝ := (1 / (σ₁ + σ₂)) * Real.exp ((σ₂ - σ₁ - lam) / σ₁)
  have hK : 0 < K := by dsimp [K]; positivity
  have h_shift : ∀ s ∈ Iio (0 : ℝ),
      expDiffPdf σ₁ σ₂ (s + (σ₁, σ₂).2 - (σ₁, σ₂).1 - lam) = K * Real.exp (s / σ₁) := by
    intro s hs
    have hneg : s + σ₂ - σ₁ - lam < 0 := by linarith [mem_Iio.1 hs]
    rw [expDiffPdf_def, ite_eq_left_iff.2 (fun h ↦ absurd hneg h)]
    have hexp : (s + σ₂ - σ₁ - lam) / σ₁ = (σ₂ - σ₁ - lam) / σ₁ + s / σ₁ := by ring
    dsimp [K]
    rw [hexp, Real.exp_add]
    ring
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_preimage, MeasurableEquiv.neg_apply, mem_Iio, mem_Ioi, neg_lt_zero]
  have h_neg_int : ∀ k : ℕ,
      ∫ s in Iio (0 : ℝ), s ^ k * expDiffPdf σ₁ σ₂ (s + (σ₁, σ₂).2 - (σ₁, σ₂).1 - lam) =
        ((-1 : ℝ) ^ k * K * σ₁) * ∫ u : ℝ, u ^ k ∂(expMeasure σ₁⁻¹) := by
    intro k
    have h_step1 :
        ∫ s in Iio (0 : ℝ), s ^ k * expDiffPdf σ₁ σ₂ (s + (σ₁, σ₂).2 - (σ₁, σ₂).1 - lam) =
        K * ∫ s in Iio (0 : ℝ), s ^ k * Real.exp (s / σ₁) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iio fun s hs ↦ ?_
      rw [h_shift s hs]; ring
    rw [h_step1, show ((-1 : ℝ) ^ k * K * σ₁) * ∫ u : ℝ, u ^ k ∂(expMeasure σ₁⁻¹) =
      K * (((-1 : ℝ) ^ k * σ₁) * ∫ u : ℝ, u ^ k ∂(expMeasure σ₁⁻¹)) by ring]
    refine mul_eq_mul_left_iff.2 (Or.inl ?_)
    conv_lhs => rw [← hmp.map_eq]
    change ∫ s in Iio (0 : ℝ), s ^ k * Real.exp (s / σ₁)
      ∂Measure.map (MeasurableEquiv.neg ℝ) volume = _
    rw [(MeasurableEquiv.neg ℝ).measurableEmbedding.setIntegral_map, hpre]
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi (inv_pos.2 hσ₁),
      ← integral_const_mul ((-1 : ℝ) ^ k * σ₁)]
    congr 1
    ext u
    simp only [MeasurableEquiv.neg_apply, smul_eq_mul]
    have hneg_u : -u / σ₁ = -(σ₁⁻¹ * u) := by ring
    rw [hneg_u]
    field_simp [hσ₁.ne']
    ring
  have hnum_eq :
      ∫ s in Iio (0 : ℝ), s * expDiffPdf σ₁ σ₂ (s + (σ₁, σ₂).2 - (σ₁, σ₂).1 - lam) =
        -K * σ₁ ^ 2 := by
    have h1 := h_neg_int 1
    simp only [pow_one, TauCeti.Probability.integral_id_expMeasure (inv_pos.2 hσ₁), inv_inv] at h1
    linarith [show ((-1 : ℝ) * K * σ₁) * σ₁ = -K * σ₁ ^ 2 by ring]
  have hden_eq :
      ∫ s in Iio (0 : ℝ), s ^ 2 * expDiffPdf σ₁ σ₂ (s + (σ₁, σ₂).2 - (σ₁, σ₂).1 - lam) =
        K * (2 * σ₁ ^ 3) := by
    have h2 := h_neg_int 2
    simp only [neg_one_sq, one_mul, TauCeti.Probability.integral_sq_expMeasure (inv_pos.2 hσ₁),
      inv_pow, div_inv_eq_mul] at h2
    linarith [show K * σ₁ * (2 * σ₁ ^ 2) = K * (2 * σ₁ ^ 3) by ring]
  rw [hnum_eq, hden_eq]
  field_simp [hK.ne', hσ₁.ne']

/-- **Divergence `α_∞ = -∞` for Example 4.1.2**: `lim_{λ → ∞} α₁(λ) = -∞` (`Paper5.tex:409`). -/
theorem expProd_locAlpha1_tendsto_atBot {p₁ p₂ σ₁ σ₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    Tendsto (locAlpha1 p₁ p₂ (expProdPdf σ₁ σ₂) (σ₁, σ₂)) atTop atBot := by
  have hlin : Tendsto (fun lam : ℝ ↦ p₁ / (p₁ + p₂) + (p₂ / (p₁ + p₂)) * (-lam / (2 * σ₁)))
      atTop atBot := by
    have hdiv : Tendsto (fun lam : ℝ ↦ lam / (2 * σ₁)) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    have hneg : Tendsto (fun lam : ℝ ↦ -lam / (2 * σ₁)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hdiv).congr fun lam ↦ by simp [neg_div]
    exact tendsto_const_nhds.add_atBot (hneg.const_mul_atBot (div_pos hp₂ (add_pos hp₁ hp₂)))
  refine tendsto_atBot_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (σ₂ - σ₁)] with lam hlam
  rw [locAlpha1_eq_def, expProd_locAlphaStar_eq_of_ge hσ₁ hσ₂ hlam]

private lemma expProd_integrable_weightedSqLoss_locIre {p₁ p₂ σ₁ σ₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (θ : ℝ × ℝ) (α : ℝ) :
    Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ (σ₁, σ₂) α x))
      (locationMeasure (expProdPdf σ₁ σ₂) θ) := by
  have : IsProbabilityMeasure (densityMeasure volume (expProdPdf σ₁ σ₂)) :=
    isProbabilityMeasure_expProdPdf hσ₁ hσ₂
  obtain ⟨_, _, _, _, hint_sq1, hint_sq2⟩ := expProdMeasure_moments hσ₁ hσ₂
  exact integrable_weightedSqLoss_locIre hp₁ hp₂
    (expProdPdf_nonneg hσ₁.le hσ₂.le) (measurable_expProdPdf σ₁ σ₂)
    (integrable_const (1 : ℝ)) hint_sq1 hint_sq2 (σ₁, σ₂) θ α

/-- **Theorem 4.1 for Example 4.1.2 (admissibility)**: For `α ≤ p₁ / (p₁ + p₂)`, `δ_α^M` is
admissible within `𝒟` under the bivariate exponential location model (`Paper5.tex:410`). -/
theorem expProd_locIre_isAdmissibleInClass {p₁ p₂ σ₁ σ₂ α : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hα : α ≤ p₁ / (p₁ + p₂)) :
    IsAdmissibleInClass orderedParamSpace (locIreClass p₁ p₂ (σ₁, σ₂))
      (locationMeasure (expProdPdf σ₁ σ₂)) (weightedSqLoss p₁ p₂)
      (locIre p₁ p₂ (σ₁, σ₂) α) := by
  obtain ⟨_, _, hint_u1, hint_u2, _, hden_pos, _, _, hcont⟩ :=
    expProd_analytic_package hσ₁ hσ₂
  exact locIre_isAdmissibleInClass_of_tendsto_atBot hp₁ hp₂ (measurable_expProdPdf σ₁ σ₂)
    (σ₁, σ₂) (hcont p₁ p₂) (expProd_locAlpha1_tendsto_atBot hp₁ hp₂ hσ₁ hσ₂)
    (fun lam _ α' ↦ expProd_integrable_weightedSqLoss_locIre hp₁.le hp₂.le hσ₁ hσ₂ (0, lam) α')
    hint_u1 hint_u2 hden_pos hα

/-- **Theorem 4.1 for Example 4.1.2 (right-tail dominance)**: For `p₁ / (p₁ + p₂) ≤ α₂ < α₁`,
`δ_{α₂}^M` strictly risk-dominates `δ_{α₁}^M` on `Θ₀` (`Paper5.tex:410`). -/
theorem expProd_locIre_strictlyDominatesOn_right {p₁ p₂ σ₁ σ₂ α₁ α₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hα₂ : p₁ / (p₁ + p₂) ≤ α₂) (hα₂₁ : α₂ < α₁) :
    StrictlyDominatesOn orderedParamSpace (locationMeasure (expProdPdf σ₁ σ₂))
      (weightedSqLoss p₁ p₂) (locIre p₁ p₂ (σ₁, σ₂) α₂) (locIre p₁ p₂ (σ₁, σ₂) α₁) := by
  obtain ⟨_, _, hint_u1, hint_u2, _, hden_pos, _, _, _⟩ :=
    expProd_analytic_package hσ₁ hσ₂
  have hanti := expProd_locAlpha1_antitoneOn hp₁ hp₂ hσ₁ hσ₂
  refine locIre_strictlyDominatesOn_right hp₁ hp₂ (measurable_expProdPdf σ₁ σ₂) (σ₁, σ₂)
    (fun lam hlam ↦ (hanti self_mem_Ici hlam hlam).trans_eq (locAlpha1_zero _ _ _ _))
    hα₂ hα₂₁
    (fun θ _ α' ↦ expProd_integrable_weightedSqLoss_locIre hp₁.le hp₂.le hσ₁ hσ₂ θ α')
    (fun θ hθ ↦ hint_u1 (θ.2 - θ.1) (sub_nonneg.2 hθ))
    (fun θ hθ ↦ hint_u2 (θ.2 - θ.1) (sub_nonneg.2 hθ))
    (fun θ hθ ↦ hden_pos (θ.2 - θ.1) (sub_nonneg.2 hθ))

/-- **Theorem 3.1 / Remark 4.1 for Example 4.1.2 (dominance over BLEE)**: For
`max {0, (p₁ - p₂) / p₁} ≤ α < 1`, `δ_α^M` strictly dominates the BLEE `(X₁ - σ₁, X₂ - σ₂)` on
`Θ₀` (`Paper5.tex:410`). -/
theorem expProd_locIre_strictlyDominatesOn_blee {p₁ p₂ σ₁ σ₂ α : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hα0 : 0 ≤ α) (hαp : (p₁ - p₂) / p₁ ≤ α) (hα1 : α < 1) :
    StrictlyDominatesOn orderedParamSpace (locationMeasure (expProdPdf σ₁ σ₂))
      (weightedSqLoss p₁ p₂) (locIre p₁ p₂ (σ₁, σ₂) α) (locEquivEst (σ₁, σ₂)) := by
  have : IsProbabilityMeasure (densityMeasure volume (expProdPdf σ₁ σ₂)) :=
    isProbabilityMeasure_expProdPdf hσ₁ hσ₂
  obtain ⟨_, _, _, _, hint_sq1, hint_sq2⟩ := expProdMeasure_moments hσ₁ hσ₂
  obtain ⟨_, _, _, _, _, hden_pos, _, _, _⟩ := expProd_analytic_package hσ₁ hσ₂
  exact locIre_strictlyDominatesOn_blee hp₁ hp₂ hα0 hαp hα1 (σ₁, σ₂)
    (fun θ _ ↦ integrable_weightedSqLoss_locEquivEst hp₁.le hp₂.le
      (expProdPdf_nonneg hσ₁.le hσ₂.le) (measurable_expProdPdf σ₁ σ₂)
      (integrable_const (1 : ℝ)) hint_sq1 hint_sq2 (σ₁, σ₂) θ)
    (fun θ _ ↦ expProd_integrable_weightedSqLoss_locIre hp₁.le hp₂.le hσ₁ hσ₂ θ α)
    (show (0 : ℝ) < 1 by norm_num)
    (locationMeasure_viol_pos_of_locStarDen_pos (expProdPdf_nonneg hσ₁.le hσ₂.le)
      (measurable_expProdPdf σ₁ σ₂) (σ₁, σ₂) 1 (hden_pos 1 zero_le_one))

/-- **Example 4.1.2 (dominance over BLEE for `p₁ / (p₁ + p₂) ≤ α < 1`)**: Since
`max {0, (p₁ - p₂) / p₁} ≤ p₁ / (p₁ + p₂)` for `p₁, p₂ > 0`, every `δ_α^M` with
`p₁ / (p₁ + p₂) ≤ α < 1` strictly dominates the BLEE `(X₁ - σ₁, X₂ - σ₂)` on `Θ₀`
(`Paper5.tex:410`). -/
theorem expProd_locIre_strictlyDominatesOn_blee_of_ge {p₁ p₂ σ₁ σ₂ α : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hα_lo : p₁ / (p₁ + p₂) ≤ α) (hα1 : α < 1) :
    StrictlyDominatesOn orderedParamSpace (locationMeasure (expProdPdf σ₁ σ₂))
      (weightedSqLoss p₁ p₂) (locIre p₁ p₂ (σ₁, σ₂) α) (locEquivEst (σ₁, σ₂)) := by
  have hp12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  have hα0 : 0 ≤ α := le_trans (by positivity) hα_lo
  have hαp : (p₁ - p₂) / p₁ ≤ α := by
    have hdiff : p₁ / (p₁ + p₂) - (p₁ - p₂) / p₁ = p₂ ^ 2 / (p₁ * (p₁ + p₂)) := by
      field_simp [hp₁.ne', hp12.ne']; ring
    linarith [show 0 ≤ p₂ ^ 2 / (p₁ * (p₁ + p₂)) by positivity]
  exact expProd_locIre_strictlyDominatesOn_blee hp₁ hp₂ hσ₁ hσ₂ hα0 hαp hα1

end Example412

end Papers.arxiv_2301_00690
