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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2301_00690.Preliminaries
public import Papers.arxiv_2301_00690.GeneralInadmissibility
public import Papers.arxiv_2301_00690.LocationAdmissibility
public import Papers.arxiv_2301_00690.LocationExampleBridges

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Example 4.1.1: Bivariate Normal Location Model

Formalization of `Example 4.1.1` (`Paper5.tex:371-395`, `\eqref{eq:4.11}`–`\eqref{eq:4.13}`) of Garg
and Misra (2023), *Isotonic Regression Estimators For Simultaneous Estimation of Order Restricted
Location/Scale Parameters of a Bivariate Distribution: A Unified Study* (`arXiv:2301.00690v1`;
shared analytic bridges live in `Papers/arxiv-2301.00690/LocationExampleBridges.lean` and
`Example 4.1.2` lives in `Papers/arxiv-2301.00690/LocationExpExample.lean`):

* **Example 4.1.1 (`Paper5.tex:371-395`)**: Bivariate normal location model
  `X ~ N₂(θ₁, θ₂, σ₁², σ₂², ρ)` with `θ₁ ≤ θ₂`, known `σ₁, σ₂ > 0`, `ρ ∈ (-1, 1)`, and
  weighted squared error loss `L(θ, a) = p₁ (a₁ - θ₁)² + p₂ (a₂ - θ₂)²`:
  - Marginal Gaussian density of `Z = Z₂ - Z₁` with variance `τ² = σ₁² + σ₂² - 2 ρ σ₁ σ₂`,
    zero mean `c₀ = (0, 0)` of the BLEE `(X₁, X₂)`, log-concavity of `N(0, τ²)`, and
    asymptotic divergence `lim_{λ → ∞} α₁^*(λ) = -∞` (`α_∞ = -∞`).
  - Admissibility of `δ_α^M` within `𝒟` for `α ≤ p₁ / (p₁ + p₂)`, strict risk dominance for
    `p₁ / (p₁ + p₂) ≤ α₂ < α₁`, and dominance over the BLEE `(X₁, X₂)` for
    `max {0, (p₁ - p₂) / p₁} ≤ α < 1`.
  - Exact coincidence and admissibility of the restricted MLE `δ_R` (`\eqref{eq:4.11}`) when
    `ρ < min {σ₁ / σ₂, σ₂ / σ₁}`, `p₁ = α₀`, and `p₂ = 1 - α₀` (and in the equal-variance
    case `σ₁ = σ₂`, `p₁ = p₂ = 1`, `α₀ = 1/2`), characterization of membership in `𝒟` outside
    that parameter regime, and explicit counterexample showing that `\eqref{eq:4.12}`–
    `\eqref{eq:4.13}` (`δ_{HP}` and `δ_{PDT}`) differ from `δ_R` at `(1, 0)` when `0 < α₀ < 1`.

## Source correspondence

* `Example 4.1.1` (`Paper5.tex:371-395`, `\eqref{eq:4.11}`–`\eqref{eq:4.13}`):
  `bivNormalPdf`, `isProbabilityMeasure_bivNormalMeasure`,
  `bivNormal_blee_minimizes_location_risk`, `bivNormal_marginal_eq`,
  `isLogConcaveOn_gaussianPDFReal`, `bivNormal_locAlpha1_antitoneOn`,
  `bivNormal_locAlpha1_tendsto_atBot`, `bivNormal_locIre_isAdmissibleInClass`,
  `bivNormal_locIre_strictlyDominatesOn_right`, `bivNormal_locIre_strictlyDominatesOn_blee`,
  `bivNormalRestrictedMle`, `bivNormalHwangPeddada`, `bivNormalTanPeddada`,
  `bivNormalRestrictedMle_eq_locIre`, `bivNormalRestrictedMle_isAdmissibleInClass`,
  `bivNormalRestrictedMle_isAdmissibleInClass_of_eq_var`,
  `bivNormalRestrictedMle_mem_locIreClass_iff`, `bivNormalHwangPeddada_mem_locIreClass_iff`,
  `bivNormalTanPeddada_mem_locIreClass_iff`, `bivNormal_estimators_not_mem_locIreClass`,
  `bivNormalHwangPeddada_ne_bivNormalRestrictedMle_at_unit`.

## Formalization notes

* `Example 4.1.1`, `\eqref{eq:4.12}`–`\eqref{eq:4.13}` (`Paper5.tex:388, 392`): the second
  coordinate in `\eqref{eq:4.12}` and `\eqref{eq:4.13}` is written as
  `\max\{X_1, \alpha_0 X_1 + (1-\alpha_0) X_2\}` rather than
  `\max\{X_2, \alpha_0 X_1 + (1-\alpha_0) X_2\}`. Consequently, for `0 < \alpha_0 < 1` at
  `x = (1, 0)`, `\delta_{HP}(1, 0) = (\alpha_0, 1) \neq (\alpha_0, \alpha_0) = \delta_R(1, 0)`
  (`bivNormalHwangPeddada_ne_bivNormalRestrictedMle_at_unit`), and neither `\delta_{HP}` nor
  `\delta_{PDT}` coincides with `\delta_R` in `\mathcal{D}` when `0 < \alpha_0 < 1`.
-/

public section

namespace Papers.arxiv_2301_00690

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

section Example411

/-- Bivariate normal probability density `N₂(0, 0, σ₁², σ₂², ρ)` (`Paper5.tex:371`). -/
noncomputable def bivNormalPdf (σ₁ σ₂ ρ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * σ₁ * σ₂ * √(1 - ρ ^ 2))⁻¹ *
    Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
      (z.1 ^ 2 / σ₁ ^ 2 - 2 * ρ * z.1 * z.2 / (σ₁ * σ₂) + z.2 ^ 2 / σ₂ ^ 2))

theorem bivNormalPdf_def (σ₁ σ₂ ρ : ℝ) (z : ℝ × ℝ) :
    bivNormalPdf σ₁ σ₂ ρ z =
      (2 * Real.pi * σ₁ * σ₂ * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
          (z.1 ^ 2 / σ₁ ^ 2 - 2 * ρ * z.1 * z.2 / (σ₁ * σ₂) + z.2 ^ 2 / σ₂ ^ 2)) := by
  unfold bivNormalPdf; rfl

theorem bivNormalPdf_nonneg {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (ρ : ℝ) (z : ℝ × ℝ) :
    0 ≤ bivNormalPdf σ₁ σ₂ ρ z := by
  rw [bivNormalPdf_def]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hsq : 0 ≤ √(1 - ρ ^ 2) := Real.sqrt_nonneg _
  positivity

theorem bivNormalPdf_pos {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (z : ℝ × ℝ) :
    0 < bivNormalPdf σ₁ σ₂ ρ z := by
  rw [bivNormalPdf_def]
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 h1ρ
  positivity

theorem continuous_bivNormalPdf (σ₁ σ₂ ρ : ℝ) : Continuous (bivNormalPdf σ₁ σ₂ ρ) := by
  unfold bivNormalPdf
  refine continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ?_))
  exact (((continuous_fst.pow 2).div_const _).sub
    (((continuous_const.mul continuous_fst).mul continuous_snd).div_const _)).add
    ((continuous_snd.pow 2).div_const _)

theorem measurable_bivNormalPdf (σ₁ σ₂ ρ : ℝ) : Measurable (bivNormalPdf σ₁ σ₂ ρ) :=
  (continuous_bivNormalPdf σ₁ σ₂ ρ).measurable

/-- Variance parameter `τ² = σ₁² + σ₂² - 2 ρ σ₁ σ₂` of `Z = Z₂ - Z₁` is strictly positive for
`σ₁, σ₂ > 0` and `ρ ∈ (-1, 1)`. -/
private lemma bivNormal_diff_var_pos {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (_hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    0 < σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂ := by
  have h1 : 0 ≤ (σ₁ - σ₂) ^ 2 := sq_nonneg (σ₁ - σ₂)
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ2
  have h2 : 0 < 2 * (1 - ρ) * σ₁ * σ₂ := by positivity
  linarith [show σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂ =
    (σ₁ - σ₂) ^ 2 + 2 * (1 - ρ) * σ₁ * σ₂ by ring]

/-- First and second moments of `gaussianPDFReal 0 v` (`v ≠ 0`) with respect to Lebesgue measure. -/
private lemma gaussianPDFReal_zero_moments {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 v x) volume ∧
    (∫ x : ℝ, x * gaussianPDFReal 0 v x = 0) ∧
    Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 v x) volume := by
  have hg1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1 (μ := 0) (v := v)).integrable le_rfl
  have hg2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by
    have h := (memLp_id_gaussianReal 2 (μ := 0) (v := v)).integrable_norm_pow (by norm_num)
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [gaussianReal_of_var_ne_zero 0 hv,
    integrable_withDensity_iff (measurable_gaussianPDF 0 v)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hg1 hg2
  simp only [toReal_gaussianPDF] at hg1 hg2
  have hmean : ∫ x : ℝ, x * gaussianPDFReal 0 v x = 0 := by
    have h := integral_id_gaussianReal (μ := 0) (v := v)
    rw [integral_gaussianReal_eq_integral_smul hv] at h
    simpa [smul_eq_mul, mul_comm] using h
  exact ⟨hg1, hmean, hg2⟩

/-- Conditional-marginal Gaussian factorization of `bivNormalPdf σ₁ σ₂ ρ (z₁, z₂)` as
`N(ρ (σ₁/σ₂) z₂, σ₁² (1 - ρ²)) * N(0, σ₂²)`. -/
private lemma bivNormalPdf_eq_cond_mul {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (z : ℝ × ℝ) :
    bivNormalPdf σ₁ σ₂ ρ z =
      gaussianPDFReal (ρ * (σ₁ / σ₂) * z.2) ((σ₁ ^ 2 * (1 - ρ ^ 2)).toNNReal) z.1 *
        gaussianPDFReal 0 ((σ₂ ^ 2).toNNReal) z.2 := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hv1_pos : 0 < σ₁ ^ 2 * (1 - ρ ^ 2) := by positivity
  have hv2_pos : 0 < σ₂ ^ 2 := by positivity
  rw [bivNormalPdf_def, gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [Real.coe_toNNReal _ hv1_pos.le, Real.coe_toNNReal _ hv2_pos.le, sub_zero]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt1 : √(2 * Real.pi * (σ₁ ^ 2 * (1 - ρ ^ 2))) =
      σ₁ * √(2 * Real.pi) * √(1 - ρ ^ 2) := by
    rw [show 2 * Real.pi * (σ₁ ^ 2 * (1 - ρ ^ 2)) =
      σ₁ ^ 2 * ((2 * Real.pi) * (1 - ρ ^ 2)) by ring,
      Real.sqrt_mul (sq_nonneg σ₁), Real.sqrt_sq hσ₁.le,
      Real.sqrt_mul (by positivity), mul_assoc]
  have hsqrt2 : √(2 * Real.pi * σ₂ ^ 2) = σ₂ * √(2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi) (σ₂ ^ 2), Real.sqrt_mul (sq_nonneg σ₂), Real.sqrt_sq hσ₂.le]
  have hpref : (2 * Real.pi * σ₁ * σ₂ * √(1 - ρ ^ 2))⁻¹ =
      (√(2 * Real.pi * (σ₁ ^ 2 * (1 - ρ ^ 2))))⁻¹ * (√(2 * Real.pi * σ₂ ^ 2))⁻¹ := by
    rw [hsqrt1, hsqrt2, ← mul_inv]
    congr 1
    calc 2 * Real.pi * σ₁ * σ₂ * √(1 - ρ ^ 2)
        = σ₁ * (√(2 * Real.pi) * √(2 * Real.pi)) * σ₂ * √(1 - ρ ^ 2) := by
          rw [Real.mul_self_sqrt (by positivity)]; ring
      _ = σ₁ * √(2 * Real.pi) * √(1 - ρ ^ 2) * (σ₂ * √(2 * Real.pi)) := by ring
  have hexp : -(1 / (2 * (1 - ρ ^ 2))) *
      (z.1 ^ 2 / σ₁ ^ 2 - 2 * ρ * z.1 * z.2 / (σ₁ * σ₂) + z.2 ^ 2 / σ₂ ^ 2) =
      -(z.1 - ρ * (σ₁ / σ₂) * z.2) ^ 2 / (2 * (σ₁ ^ 2 * (1 - ρ ^ 2))) +
        -z.2 ^ 2 / (2 * σ₂ ^ 2) := by
    field_simp [hσ₁.ne', hσ₂.ne', h1ρ.ne']
    ring
  rw [hpref, hexp, Real.exp_add]
  ring

/-- Symmetry of `bivNormalPdf` under swapping `(σ₁, z₁)` and `(σ₂, z₂)`. -/
private lemma bivNormalPdf_swap (σ₁ σ₂ ρ : ℝ) (z : ℝ × ℝ) :
    bivNormalPdf σ₁ σ₂ ρ (z.2, z.1) = bivNormalPdf σ₂ σ₁ ρ z := by
  rw [bivNormalPdf_def, bivNormalPdf_def]
  congr 1
  · ring
  · congr 1
    ring

/-- Integrability and value of `z.2 ^ k * bivNormalPdf σ₁ σ₂ ρ z` (`k = 0, 1, 2`). -/
private lemma bivNormalPdf_snd_pow_integral {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun z : ℝ × ℝ ↦ z.2 ^ k * bivNormalPdf σ₁ σ₂ ρ z) (volume.prod volume) ∧
    (∫ z : ℝ × ℝ, z.2 ^ k * bivNormalPdf σ₁ σ₂ ρ z ∂(volume.prod volume) =
      ∫ z₂ : ℝ, z₂ ^ k * gaussianPDFReal 0 ((σ₂ ^ 2).toNNReal) z₂) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  let v₁ : ℝ≥0 := (σ₁ ^ 2 * (1 - ρ ^ 2)).toNNReal
  let v₂ : ℝ≥0 := (σ₂ ^ 2).toNNReal
  have hv1_ne : v₁ ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    linarith [show 0 < σ₁ ^ 2 * (1 - ρ ^ 2) by positivity]
  have hv2_ne : v₂ ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    linarith [show 0 < σ₂ ^ 2 by positivity]
  obtain ⟨hm2_1, _, hm2_2⟩ := gaussianPDFReal_zero_moments hv2_ne
  have hm2_k : Integrable (fun z₂ : ℝ ↦ z₂ ^ k * gaussianPDFReal 0 (σ₂ ^ 2).toNNReal z₂) := by
    interval_cases k
    · simpa only [pow_zero, one_mul] using integrable_gaussianPDFReal 0 (σ₂ ^ 2).toNNReal
    · simpa only [pow_one] using hm2_1
    · exact hm2_2
  have h_eq : (fun z : ℝ × ℝ ↦ z.2 ^ k * bivNormalPdf σ₁ σ₂ ρ z) =
      fun z : ℝ × ℝ ↦ gaussianPDFReal (ρ * (σ₁ / σ₂) * z.2) (σ₁ ^ 2 * (1 - ρ ^ 2)).toNNReal z.1 *
        (z.2 ^ k * gaussianPDFReal 0 (σ₂ ^ 2).toNNReal z.2) := by
    ext z; rw [bivNormalPdf_eq_cond_mul hσ₁ hσ₂ hρ1 hρ2]; ring
  generalize hv₁ : (σ₁ ^ 2 * (1 - ρ ^ 2)).toNNReal = v₁ at hv1_ne h_eq
  generalize hv₂ : (σ₂ ^ 2).toNNReal = v₂ at hv2_ne hm2_k h_eq
  generalize hc : ρ * (σ₁ / σ₂) = c at h_eq
  have hm1 : Measurable (fun z : ℝ × ℝ ↦ gaussianPDFReal (c * z.2) v₁ z.1) := by
    have hshift : (fun z : ℝ × ℝ ↦ gaussianPDFReal (c * z.2) v₁ z.1) =
        fun z : ℝ × ℝ ↦ gaussianPDFReal 0 v₁ (z.1 - c * z.2) := by
      ext z; simp [gaussianPDFReal_def]
    rw [hshift]
    exact (measurable_gaussianPDFReal 0 v₁).comp
      (measurable_fst.sub (measurable_const.mul measurable_snd))
  have hm2 : Measurable (fun z : ℝ × ℝ ↦ z.2 ^ k * gaussianPDFReal 0 v₂ z.2) :=
    (measurable_snd.pow_const k).mul ((measurable_gaussianPDFReal 0 v₂).comp measurable_snd)
  have hint : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ k * bivNormalPdf σ₁ σ₂ ρ z)
      (volume.prod volume) := by
    rw [h_eq]
    have hae : AEStronglyMeasurable
        (fun z : ℝ × ℝ ↦ gaussianPDFReal (c * z.2) v₁ z.1 * (z.2 ^ k * gaussianPDFReal 0 v₂ z.2))
        (volume.prod volume) := (hm1.mul hm2).aestronglyMeasurable
    refine (integrable_prod_iff' hae).2 ⟨ae_of_all _ fun z₂ ↦ ?_, ?_⟩
    · exact (integrable_gaussianPDFReal (c * z₂) v₁).mul_const (z₂ ^ k * gaussianPDFReal 0 v₂ z₂)
    · have hnorm : (fun z₂ : ℝ ↦ ∫ z₁ : ℝ,
          ‖gaussianPDFReal (c * z₂) v₁ z₁ * (z₂ ^ k * gaussianPDFReal 0 v₂ z₂)‖) =
          fun z₂ : ℝ ↦ ‖z₂ ^ k * gaussianPDFReal 0 v₂ z₂‖ := by
        ext z₂
        have h_pt : ∀ z₁ : ℝ,
            ‖gaussianPDFReal (c * z₂) v₁ z₁ * (z₂ ^ k * gaussianPDFReal 0 v₂ z₂)‖ =
              gaussianPDFReal (c * z₂) v₁ z₁ * ‖z₂ ^ k * gaussianPDFReal 0 v₂ z₂‖ := fun z₁ ↦ by
          rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        simp_rw [h_pt]
        rw [integral_mul_const, integral_gaussianPDFReal_eq_one (c * z₂) (hv₁ ▸ hv1_ne), one_mul]
      rw [hnorm]; exact hm2_k.norm
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm _ hint]
  congr 1; ext z₂
  rw [show (fun z₁ ↦ z₂ ^ k * bivNormalPdf σ₁ σ₂ ρ (z₁, z₂)) =
      fun z₁ ↦ gaussianPDFReal (c * z₂) v₁ z₁ * (z₂ ^ k * gaussianPDFReal 0 v₂ z₂) from
    funext fun z₁ ↦ congr_fun h_eq (z₁, z₂),
    integral_mul_const, integral_gaussianPDFReal_eq_one _ (hv₁ ▸ hv1_ne), one_mul]

/-- `densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)` is a probability measure. -/
theorem isProbabilityMeasure_bivNormalMeasure {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    IsProbabilityMeasure (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) := by
  have hv2_ne : (σ₂ ^ 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; linarith [show 0 < σ₂ ^ 2 by positivity]
  obtain ⟨hint0, hval0⟩ := bivNormalPdf_snd_pow_integral hσ₁ hσ₂ hρ1 hρ2 0 (by norm_num)
  simp only [pow_zero, one_mul, integral_gaussianPDFReal_eq_one 0 hv2_ne] at hint0 hval0
  rw [← Measure.volume_eq_prod] at hint0 hval0
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint0 (ae_of_all _ fun z ↦
      bivNormalPdf_nonneg hσ₁.le hσ₂.le ρ z), hval0, ENNReal.ofReal_one]

/-- Finite first and second moments of `densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)` with
zero mean `c₀ = (0, 0)`. -/
theorem bivNormalMeasure_moments {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    Integrable (fun z : ℝ × ℝ ↦ z.1) (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) ∧
    Integrable (fun z : ℝ × ℝ ↦ z.2) (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) ∧
    (∫ z : ℝ × ℝ, z.1 ∂(densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) = 0) ∧
    (∫ z : ℝ × ℝ, z.2 ∂(densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) = 0) ∧
    Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) ∧
    Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) := by
  have hv1_ne : (σ₁ ^ 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; linarith [show 0 < σ₁ ^ 2 by positivity]
  have hv2_ne : (σ₂ ^ 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; linarith [show 0 < σ₂ ^ 2 by positivity]
  have hmp_swap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  have hint2_k : ∀ (k : ℕ) (hk : k ≤ 2),
      Integrable (fun z : ℝ × ℝ ↦ z.2 ^ k) (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) := by
    intro k hk
    rw [densityMeasure_def, integrable_withDensity_iff
      (measurable_bivNormalPdf σ₁ σ₂ ρ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      Measure.volume_eq_prod]
    refine (bivNormalPdf_snd_pow_integral hσ₁ hσ₂ hρ1 hρ2 k hk).1.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (bivNormalPdf_nonneg hσ₁.le hσ₂.le ρ z)]
  have hint1_k : ∀ (k : ℕ) (hk : k ≤ 2),
      Integrable (fun z : ℝ × ℝ ↦ z.1 ^ k) (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) := by
    intro k hk
    rw [densityMeasure_def, integrable_withDensity_iff
      (measurable_bivNormalPdf σ₁ σ₂ ρ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      Measure.volume_eq_prod]
    have hsw := (hmp_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).2
      (bivNormalPdf_snd_pow_integral hσ₂ hσ₁ hρ1 hρ2 k hk).1
    refine hsw.congr (ae_of_all _ fun z ↦ ?_)
    have hsw_pdf : bivNormalPdf σ₂ σ₁ ρ z.swap = bivNormalPdf σ₁ σ₂ ρ z :=
      bivNormalPdf_swap σ₂ σ₁ ρ z
    change z.swap.2 ^ k * bivNormalPdf σ₂ σ₁ ρ z.swap =
      z.1 ^ k * (ENNReal.ofReal (bivNormalPdf σ₁ σ₂ ρ z)).toReal
    rw [Prod.snd_swap, hsw_pdf, ENNReal.toReal_ofReal (bivNormalPdf_nonneg hσ₁.le hσ₂.le ρ z)]
  have hval2 : ∫ z : ℝ × ℝ, z.2 ∂(densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) = 0 := by
    rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_bivNormalPdf σ₁ σ₂ ρ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), Measure.volume_eq_prod,
      show (fun z : ℝ × ℝ ↦ (ENNReal.ofReal (bivNormalPdf σ₁ σ₂ ρ z)).toReal • z.2) =
        fun z : ℝ × ℝ ↦ z.2 ^ 1 * bivNormalPdf σ₁ σ₂ ρ z from funext fun z ↦ by
          rw [ENNReal.toReal_ofReal (bivNormalPdf_nonneg hσ₁.le hσ₂.le ρ z),
            smul_eq_mul, pow_one, mul_comm],
      (bivNormalPdf_snd_pow_integral hσ₁ hσ₂ hρ1 hρ2 1 (by norm_num)).2]
    simp only [pow_one, (gaussianPDFReal_zero_moments hv2_ne).2.1]
  have hval1 : ∫ z : ℝ × ℝ, z.1 ∂(densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) = 0 := by
    rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul
      (measurable_bivNormalPdf σ₁ σ₂ ρ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), Measure.volume_eq_prod, ← hmp_swap.map_eq]
    change ∫ x : ℝ × ℝ, (ENNReal.ofReal (bivNormalPdf σ₁ σ₂ ρ x)).toReal • x.1
      ∂Measure.map (MeasurableEquiv.prodComm) (volume.prod volume) = 0
    rw [MeasurableEquiv.prodComm.measurableEmbedding.integral_map,
      show (fun z : ℝ × ℝ ↦
        (ENNReal.ofReal (bivNormalPdf σ₁ σ₂ ρ (MeasurableEquiv.prodComm z))).toReal •
          (MeasurableEquiv.prodComm z).1) =
        fun z : ℝ × ℝ ↦ z.2 ^ 1 * bivNormalPdf σ₂ σ₁ ρ z from funext fun z ↦ by
          change (ENNReal.ofReal (bivNormalPdf σ₁ σ₂ ρ (z.2, z.1))).toReal • z.2 = _
          rw [bivNormalPdf_swap σ₁ σ₂ ρ z,
            ENNReal.toReal_ofReal (bivNormalPdf_nonneg hσ₂.le hσ₁.le ρ z),
            smul_eq_mul, pow_one, mul_comm],
      (bivNormalPdf_snd_pow_integral hσ₂ hσ₁ hρ1 hρ2 1 (by norm_num)).2]
    simp only [pow_one, (gaussianPDFReal_zero_moments hv1_ne).2.1]
  exact ⟨by simpa only [pow_one] using hint1_k 1 (by norm_num),
    by simpa only [pow_one] using hint2_k 1 (by norm_num),
    hval1, hval2, hint1_k 2 (by norm_num), hint2_k 2 (by norm_num)⟩

/-- BLEE optimality at `c₀ = (0, 0)` for the bivariate normal location model (`Paper5.tex:371`). -/
theorem bivNormal_blee_minimizes_location_risk {p₁ p₂ σ₁ σ₂ ρ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    {δ : ℝ × ℝ → ℝ × ℝ} (hδ : IsLocationEquivariant δ) (θ : ℝ × ℝ) :
    densityRisk (locationMeasure (bivNormalPdf σ₁ σ₂ ρ)) (weightedSqLoss p₁ p₂)
        (locEquivEst (0, 0)) θ ≤
      densityRisk (locationMeasure (bivNormalPdf σ₁ σ₂ ρ)) (weightedSqLoss p₁ p₂) δ θ := by
  have : IsProbabilityMeasure (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) :=
    isProbabilityMeasure_bivNormalMeasure hσ₁ hσ₂ hρ1 hρ2
  obtain ⟨hint₁, hint₂, hval₁, hval₂, hint₁_sq, hint₂_sq⟩ :=
    bivNormalMeasure_moments hσ₁ hσ₂ hρ1 hρ2
  have hmass : ∫ _z : ℝ × ℝ, (1 : ℝ) ∂(densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) = 1 := by
    rw [integral_const, Measure.real, measure_univ]; simp
  exact blee_minimizes_location_risk hp₁ hp₂ (measurable_bivNormalPdf σ₁ σ₂ ρ)
    hmass hval₁.symm hval₂.symm hint₁ hint₂
    (by simpa only [sub_zero] using hint₁_sq) (by simpa only [sub_zero] using hint₂_sq)
    (integrable_const (1 : ℝ)) hδ θ

/-- Marginal density of `Z = Z₂ - Z₁` under `bivNormalPdf σ₁ σ₂ ρ` is `N(0, τ²)` with
`τ² = σ₁² + σ₂² - 2 ρ σ₁ σ₂` (`Paper5.tex:371`). -/
theorem bivNormal_marginal_eq {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (z : ℝ) :
    ∫ s : ℝ, bivNormalPdf σ₁ σ₂ ρ (s, s + z) =
      gaussianPDFReal 0 (σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂).toNNReal z := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  let τ2 : ℝ := σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂
  have hτ2 : 0 < τ2 := bivNormal_diff_var_pos hσ₁ hσ₂ hρ1 hρ2
  let vs : ℝ≥0 := (σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2) / τ2).toNNReal
  let vτ : ℝ≥0 := τ2.toNNReal
  have hvs_pos : 0 < σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2) / τ2 := by positivity
  have hvs_ne : vs ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  let μs : ℝ := -(σ₁ * (σ₁ - ρ * σ₂) / τ2) * z
  have hfac : ∀ s : ℝ, bivNormalPdf σ₁ σ₂ ρ (s, s + z) =
      gaussianPDFReal μs vs s * gaussianPDFReal 0 vτ z := by
    intro s
    rw [bivNormalPdf_def, gaussianPDFReal_def, gaussianPDFReal_def]
    dsimp [vs, vτ]
    rw [max_eq_left hvs_pos.le, max_eq_left hτ2.le, sub_zero]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt1 : √(2 * Real.pi * (σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2) / τ2)) =
        σ₁ * σ₂ * √(1 - ρ ^ 2) * √(2 * Real.pi) / √τ2 := by
      rw [show 2 * Real.pi * (σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2) / τ2) =
        ((σ₁ * σ₂) ^ 2 * ((1 - ρ ^ 2) * (2 * Real.pi))) / τ2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity), Real.sqrt_mul h1ρ.le]
      ring
    have hsqrt2 : √(2 * Real.pi * τ2) = √(2 * Real.pi) * √τ2 := Real.sqrt_mul (by positivity) _
    have hpref : (2 * Real.pi * σ₁ * σ₂ * √(1 - ρ ^ 2))⁻¹ =
        (√(2 * Real.pi * (σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2) / τ2)))⁻¹ * (√(2 * Real.pi * τ2))⁻¹ := by
      rw [hsqrt1, hsqrt2]
      have hτ_ne : √τ2 ≠ 0 := (Real.sqrt_pos.2 hτ2).ne'
      field_simp [hτ_ne]
      rw [Real.sq_sqrt (by positivity)]
    have hexp : -(1 / (2 * (1 - ρ ^ 2))) *
        (s ^ 2 / σ₁ ^ 2 - 2 * ρ * s * (s + z) / (σ₁ * σ₂) + (s + z) ^ 2 / σ₂ ^ 2) =
        -(s - μs) ^ 2 / (2 * (σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2) / τ2)) + -z ^ 2 / (2 * τ2) := by
      dsimp [μs]; field_simp [hσ₁.ne', hσ₂.ne', h1ρ.ne', hτ2.ne']; dsimp [τ2]; ring
    rw [hpref, hexp, Real.exp_add]; ring
  simp_rw [hfac, integral_mul_const, integral_gaussianPDFReal_eq_one μs hvs_ne, one_mul]
  dsimp [vτ, τ2]

/-- A centered 1D Gaussian density `gaussianPDFReal 0 v` (`v > 0`) is log-concave on `ℝ`
(`Paper5.tex:371`). -/
theorem isLogConcaveOn_gaussianPDFReal {v : ℝ≥0} (hv : 0 < v) :
    IsLogConcaveOn univ (gaussianPDFReal 0 v) := by
  have hpos : ∀ x ∈ (univ : Set ℝ), 0 < gaussianPDFReal 0 v x :=
    fun x _ ↦ gaussianPDFReal_pos 0 v x hv.ne'
  rw [isLogConcaveOn_iff_concaveOn_log hpos]
  refine ⟨convex_univ, convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Function.comp_apply, gaussianPDFReal_def, sub_zero, smul_eq_mul]
  have hv_pos : (0 : ℝ) < v := hv
  have hsqrt_pos : 0 < √(2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
  have hlog_eq : ∀ t : ℝ,
      Real.log ((√(2 * Real.pi * v))⁻¹ * Real.exp (-t ^ 2 / (2 * v))) =
        Real.log ((√(2 * Real.pi * v))⁻¹) - t ^ 2 / (2 * v) := fun t ↦ by
    rw [Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_ne_zero _), Real.log_exp]; ring
  rw [hlog_eq, hlog_eq, hlog_eq]
  have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have h_id : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    linarith [show 0 ≤ a * b * (x - y) ^ 2 by positivity]
  have hdiv : (a * x + b * y) ^ 2 / (2 * v) ≤ a * (x ^ 2 / (2 * v)) + b * (y ^ 2 / (2 * v)) := by
    have h1 := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 * v)
    linarith [show (a * x ^ 2 + b * y ^ 2) / (2 * v) =
      a * (x ^ 2 / (2 * v)) + b * (y ^ 2 / (2 * v)) by ring]
  calc a * (Real.log ((√(2 * Real.pi * v))⁻¹) - x ^ 2 / (2 * v)) +
        b * (Real.log ((√(2 * Real.pi * v))⁻¹) - y ^ 2 / (2 * v))
      = (a + b) * Real.log ((√(2 * Real.pi * v))⁻¹) -
          (a * (x ^ 2 / (2 * v)) + b * (y ^ 2 / (2 * v))) := by ring
    _ = Real.log ((√(2 * Real.pi * v))⁻¹) -
          (a * (x ^ 2 / (2 * v)) + b * (y ^ 2 / (2 * v))) := by rw [hab, one_mul]
    _ ≤ Real.log ((√(2 * Real.pi * v))⁻¹) - (a * x + b * y) ^ 2 / (2 * v) := by linarith

/-- Shared analytic package (moment bounds, marginal positivity, `locTiltMeasure` integrability,
and continuity of `locAlpha1`) for Example 4.1.1. -/
private lemma bivNormal_analytic_package {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    let v := (σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂).toNNReal
    (∀ lam ≥ 0, Integrable (fun z : ℝ × ℝ ↦ (locViolSet (0, 0) lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + 0 - 0) * bivNormalPdf σ₁ σ₂ ρ z) z) volume) ∧
    (∀ lam ≥ 0, Integrable (fun z : ℝ × ℝ ↦ (locViolSet (0, 0) lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + 0 - 0) ^ 2 * bivNormalPdf σ₁ σ₂ ρ z) z) volume) ∧
    (∀ lam ≥ 0, IntegrableOn (fun z : ℝ × ℝ ↦ z.2 - z.1 + lam + 0 - 0)
      (locViolSet (0, 0) lam) (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ))) ∧
    (∀ lam ≥ 0, IntegrableOn (fun z : ℝ × ℝ ↦ (z.2 - z.1 + lam + 0 - 0) ^ 2)
      (locViolSet (0, 0) lam) (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ))) ∧
    (∀ lam ≥ 0, 0 < ∫ s in Iio (0 : ℝ), s ^ 2 * gaussianPDFReal 0 v (s + 0 - 0 - lam)) ∧
    (∀ lam ≥ 0, 0 < locStarDen (bivNormalPdf σ₁ σ₂ ρ) (0, 0) lam) ∧
    (∀ lam ≥ 0, IntegrableOn (fun s : ℝ ↦ s ^ 2 * gaussianPDFReal 0 v (s + 0 - 0 - lam))
      (Iio 0) volume) ∧
    (∀ lam₁ ≥ 0, ∀ lam₂ ≥ 0,
      Integrable (fun z : ℝ ↦ lam₁ / z) (locTiltMeasure (gaussianPDFReal 0 v) (0, 0) lam₂)) ∧
    (∀ p₁ p₂ : ℝ, ContinuousOn (locAlpha1 p₁ p₂ (bivNormalPdf σ₁ σ₂ ρ) (0, 0)) (Ici 0)) := by
  intro v
  have : IsProbabilityMeasure (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) :=
    isProbabilityMeasure_bivNormalMeasure hσ₁ hσ₂ hρ1 hρ2
  obtain ⟨_, _, _, _, hint_sq1, hint_sq2⟩ := bivNormalMeasure_moments hσ₁ hσ₂ hρ1 hρ2
  have hm := fun lam ↦ integrable_viol_moments (bivNormalPdf_nonneg hσ₁.le hσ₂.le ρ)
    (measurable_bivNormalPdf σ₁ σ₂ ρ) (integrable_const (1 : ℝ)) hint_sq1 hint_sq2 (0, 0) lam
  have hv_pos : 0 < v := Real.toNNReal_pos.2 (bivNormal_diff_var_pos hσ₁ hσ₂ hρ1 hρ2)
  let B : ℝ := (√(2 * Real.pi * v))⁻¹ * Real.exp ((v : ℝ) / 2)
  have hbound : ∀ lam ≥ 0, ∀ s < 0,
      gaussianPDFReal 0 v (s + (0 : ℝ) - 0 - lam) ≤ B * Real.exp (1 * s) := by
    intro lam hlam s hs
    dsimp only [B]; rw [gaussianPDFReal_def]; dsimp only
    rw [sub_zero, one_mul, mul_assoc _ (Real.exp _) (Real.exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have hv_r : (0 : ℝ) < v := hv_pos
    have hdiff : (v : ℝ) / 2 + s - -(s + 0 - 0 - lam) ^ 2 / (2 * (v : ℝ)) =
        ((s - lam + v) ^ 2 + 2 * (v : ℝ) * lam) / (2 * (v : ℝ)) := by
      field_simp [hv_r.ne']; ring
    linarith [show 0 ≤ ((s - lam + v) ^ 2 + 2 * (v : ℝ) * lam) / (2 * (v : ℝ)) by positivity]
  have hsqrt_pos : 0 < √(2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
  have hB : 0 < B := by dsimp [B]; positivity
  have hgauss_cont : Continuous (gaussianPDFReal 0 v) := by
    unfold gaussianPDFReal
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).neg.div_const _))
  have hpos_pair : ∀ lam ≥ 0,
      IntegrableOn (fun s : ℝ ↦ s ^ 2 * gaussianPDFReal 0 v (s + (0 : ℝ) - 0 - lam))
        (Iio 0) volume →
      0 < ∫ s in Iio (0 : ℝ), s ^ 2 * gaussianPDFReal 0 v (s + (0 : ℝ) - 0 - lam) ∧
        0 < locStarDen (bivNormalPdf σ₁ σ₂ ρ) (0, 0) lam := by
    intro lam hlam hden_int
    refine locStarDen_pos_of_open_pos (bivNormalPdf_nonneg hσ₁.le hσ₂.le ρ)
      (measurable_bivNormalPdf σ₁ σ₂ ρ) (gaussianPDFReal_nonneg 0 v) (0, 0) lam
      (fun z _ ↦ gaussianPDFReal_pos 0 v z hv_pos.ne') (hm lam).2.2.2 hden_int
      isOpen_univ (fun z _ ↦ bivNormalPdf_pos hσ₁ hσ₂ hρ1 hρ2 z)
      ⟨(lam + 1, 0), ?_, mem_univ _⟩ hlam
    rw [locViolSet_eq_def]; change (0 : ℝ) - (lam + 1) < (0 : ℝ) - 0 - lam; linarith
  obtain ⟨hint_den, hint_k, hcont⟩ := locTilt_integrable_and_continuousOn_of_exp_bound
    (bivNormalPdf_nonneg hσ₁.le hσ₂.le ρ) (measurable_bivNormalPdf σ₁ σ₂ ρ)
    (gaussianPDFReal_nonneg 0 v) hgauss_cont
    (fun z ↦ (bivNormal_marginal_eq hσ₁ hσ₂ hρ1 hρ2 z).symm) (0, 0) hB zero_lt_one hbound
    (fun lam _ ↦ (hm lam).1) (fun lam _ ↦ (hm lam).2.1)
    (fun lam hlam ↦ (hpos_pair lam hlam
      (((integrableOn_abs_pow_mul_exp_Iio zero_lt_one 2).const_mul B).mono'
        (((measurable_id'.pow_const 2).mul (hgauss_cont.measurable.comp
          (((measurable_id'.add_const _).sub_const _).sub_const _))).aestronglyMeasurable)
        (by
          rw [ae_restrict_iff' measurableSet_Iio]
          refine ae_of_all _ fun s hs ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
          have h1 := mul_le_mul_of_nonneg_left (hbound lam hlam s (mem_Iio.1 hs))
            (pow_nonneg (abs_nonneg s) 2)
          linarith [show B * (|s| ^ 2 * Real.exp (1 * s)) =
            |s| ^ 2 * (B * Real.exp (1 * s)) by ring]))).1)
  have hden := fun lam hlam ↦ hpos_pair lam hlam (hint_den lam hlam)
  exact ⟨fun lam _ ↦ (hm lam).1, fun lam _ ↦ (hm lam).2.1, fun lam _ ↦ (hm lam).2.2.1,
    fun lam _ ↦ (hm lam).2.2.2, fun lam hlam ↦ (hden lam hlam).1,
    fun lam hlam ↦ (hden lam hlam).2, hint_den, hint_k, hcont⟩

/-- Monotonicity of `α₁(λ)` on `[0, ∞)` in Example 4.1.1 (`Paper5.tex:371-379`). -/
theorem bivNormal_locAlpha1_antitoneOn {p₁ p₂ σ₁ σ₂ ρ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    AntitoneOn (locAlpha1 p₁ p₂ (bivNormalPdf σ₁ σ₂ ρ) (0, 0)) (Ici 0) := by
  let v := (σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂).toNNReal
  have hv_pos : 0 < v := Real.toNNReal_pos.2 (bivNormal_diff_var_pos hσ₁ hσ₂ hρ1 hρ2)
  obtain ⟨hint₁, hint₂, _, _, hden_pos, _, hint_den, hint_k, _⟩ :=
    bivNormal_analytic_package hσ₁ hσ₂ hρ1 hρ2
  have hlc := isLogConcaveOn_gaussianPDFReal hv_pos
  have hlc_Iio : IsLogConcaveOn (Iio ((0 : ℝ) - 0)) (gaussianPDFReal 0 v) :=
    ⟨convex_Iio _, fun z _ ↦ hlc.2.1 z (mem_univ z),
      fun z w _ _ α hα0 hα1 ↦ hlc.2.2 (mem_univ z) (mem_univ w) hα0 hα1⟩
  refine locAlpha1_antitoneOn hp₁ hp₂ (locAlphaStar_antitoneOn
    (bivNormalPdf_nonneg hσ₁.le hσ₂.le ρ) (measurable_bivNormalPdf σ₁ σ₂ ρ)
    (gaussianPDFReal_nonneg 0 v) (measurable_gaussianPDFReal 0 v)
    (fun z ↦ (bivNormal_marginal_eq hσ₁ hσ₂ hρ1 hρ2 z).symm) (0, 0)
    (fun z _ ↦ gaussianPDFReal_pos 0 v z hv_pos.ne')
    (by
      unfold gaussianPDFReal
      exact (continuous_const.mul (Real.continuous_exp.comp
        (((continuous_id.sub continuous_const).pow 2).neg.div_const _))).continuousOn)
    hlc_Iio hint₁ hint₂ hden_pos hint_den hint_k)

/-- Upper bound `I₂(c) ≤ (2 / c) I₁(c) + 16 / c³` and lower bound
`I₁(c) ≥ (1 / (2 c²)) exp(-1 - 1 / (2 τ² c²))` for the Gaussian tail ratio (`Paper5.tex:375`). -/
private lemma gaussian_tail_ratio_bound {τ2 c : ℝ} (hτ2 : 0 < τ2) (hc : 0 < c) :
    let g : ℝ → ℝ := fun u ↦ Real.exp (-c * u - u ^ 2 / (2 * τ2))
    let I₁ : ℝ := ∫ u in Ioi (0 : ℝ), u * g u
    let I₂ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 2 * g u
    0 < I₁ ∧ 0 < I₂ ∧
      I₂ ≤ (2 / c) * I₁ + 16 / c ^ 3 ∧
      (1 / (2 * c ^ 2)) * Real.exp (-1 - 1 / (2 * τ2 * c ^ 2)) ≤ I₁ := by
  intro g I₁ I₂
  have hg_nn : ∀ u, 0 ≤ g u := fun _ ↦ Real.exp_nonneg _
  have hg_cont : Continuous g := Real.continuous_exp.comp
    ((continuous_const.mul continuous_id).sub ((continuous_id.pow 2).div_const _))
  have hg_le_exp : ∀ u : ℝ, g u ≤ Real.exp (-c * u) := fun u ↦
    Real.exp_le_exp.2 (by linarith [show 0 ≤ u ^ 2 / (2 * τ2) by positivity])
  have hint_exp_pow : ∀ n : ℕ,
      IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-c * u)) (Ioi 0) volume := fun n ↦
    IntegrableOn.congr_fun (((TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hc
      (fun u : ℝ ↦ u ^ n)).1 (TauCeti.Probability.integrable_pow_expMeasure hc n)).const_mul c⁻¹)
      (fun u _ ↦ by simp only [smul_eq_mul]; field_simp [hc.ne']) measurableSet_Ioi
  have hint_g : ∀ n : ℕ, IntegrableOn (fun u : ℝ ↦ u ^ n * g u) (Ioi 0) volume := fun n ↦
    (hint_exp_pow n).mono'
      (((measurable_id'.pow_const n).mul hg_cont.measurable).aestronglyMeasurable)
      (by rw [ae_restrict_iff' measurableSet_Ioi]; refine ae_of_all _ fun u hu ↦ ?_
          have hu0 := (mem_Ioi.1 hu).le
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu0 n) (hg_nn u))]
          exact mul_le_mul_of_nonneg_left (hg_le_exp u) (pow_nonneg hu0 n))
  have hint_g1 : IntegrableOn (fun u : ℝ ↦ u * g u) (Ioi 0) volume := by
    simpa only [pow_one] using hint_g 1
  have hnonneg_g1 : 0 ≤ᵐ[Measure.restrict volume (Ioi (0 : ℝ))] fun u ↦ u * g u := by
    change ∀ᵐ u ∂(Measure.restrict volume (Ioi (0 : ℝ))), 0 ≤ u * g u
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun u hu ↦ mul_nonneg (mem_Ioi.1 hu).le (hg_nn u)
  have hIk_pos : ∀ k : ℕ, 0 < ∫ u in Ioi (0 : ℝ), u ^ k * g u := by
    intro k
    have hnn : 0 ≤ᵐ[Measure.restrict volume (Ioi (0 : ℝ))] fun u ↦ u ^ k * g u := by
      change ∀ᵐ u ∂(Measure.restrict volume (Ioi (0 : ℝ))), 0 ≤ u ^ k * g u
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun u hu ↦ mul_nonneg (pow_nonneg (mem_Ioi.1 hu).le k) (hg_nn u)
    rw [integral_pos_iff_support_of_nonneg_ae hnn (hint_g k)]
    have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun u : ℝ ↦ u ^ k * g u) := fun u hu ↦
      Function.mem_support.2 (mul_ne_zero (pow_ne_zero k (mem_Ioi.1 hu).ne') (Real.exp_ne_zero _))
    calc (0 : ℝ≥0∞) < volume (Ioi (0 : ℝ)) := by simp
      _ = Measure.restrict volume (Ioi (0 : ℝ)) (Ioi (0 : ℝ)) := by
          rw [Measure.restrict_apply measurableSet_Ioi, inter_self]
      _ ≤ Measure.restrict volume (Ioi (0 : ℝ)) (Function.support (fun u : ℝ ↦ u ^ k * g u)) :=
          measure_mono hsub
  have hI2_split : I₂ =
      (∫ u in Ioc (0 : ℝ) (2 / c), u ^ 2 * g u) + ∫ u in Ioi (2 / c), u ^ 2 * g u := by
    dsimp only [I₂]
    rw [(Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 2 / c by positivity)).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((hint_g 2).mono_set Ioc_subset_Ioi_self)
        ((hint_g 2).mono_set (Ioi_subset_Ioi (by positivity)))]
  have h_part1 : ∫ u in Ioc (0 : ℝ) (2 / c), u ^ 2 * g u ≤ (2 / c) * I₁ := by
    have hle_on : ∫ u in Ioc (0 : ℝ) (2 / c), u ^ 2 * g u ≤
        ∫ u in Ioc (0 : ℝ) (2 / c), (2 / c) * (u * g u) :=
      setIntegral_mono_on ((hint_g 2).mono_set Ioc_subset_Ioi_self)
        ((hint_g1.mono_set Ioc_subset_Ioi_self).const_mul (2 / c)) measurableSet_Ioc fun u hu ↦ by
          have := hu.1.le; have := hu.2
          calc u ^ 2 * g u ≤ ((2 / c) * u) * g u :=
                mul_le_mul_of_nonneg_right (by nlinarith) (hg_nn u)
            _ = (2 / c) * (u * g u) := by ring
    rw [integral_const_mul] at hle_on
    exact hle_on.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hint_g1 hnonneg_g1 (Eventually.of_forall Ioc_subset_Ioi_self))
      (by positivity))
  have h_part2 : ∫ u in Ioi (2 / c), u ^ 2 * g u ≤ 16 / c ^ 3 := by
    have hle_exp : ∫ u in Ioi (2 / c), u ^ 2 * g u ≤
        ∫ u in Ioi (2 / c), u ^ 2 * Real.exp (-c * u) :=
      setIntegral_mono_on ((hint_g 2).mono_set (Ioi_subset_Ioi (by positivity)))
        ((hint_exp_pow 2).mono_set (Ioi_subset_Ioi (by positivity))) measurableSet_Ioi
        fun u _ ↦ mul_le_mul_of_nonneg_left (hg_le_exp u) (sq_nonneg u)
    let F : ℝ → ℝ := fun u ↦ -(u ^ 2 / c + 2 * u / c ^ 2 + 2 / c ^ 3) * Real.exp (-c * u)
    have hderiv : ∀ u ∈ Ici (2 / c), HasDerivAt F (u ^ 2 * Real.exp (-c * u)) u := by
      intro u _
      have hp : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / c + 2 * x / c ^ 2 + 2 / c ^ 3))
          (-(2 * u / c + 2 / c ^ 2)) u := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / c) (2 * u / c) u := by
          simpa [pow_one] using (hasDerivAt_pow 2 u).div_const c
        have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x / c ^ 2) (2 / c ^ 2) u := by
          simpa using ((hasDerivAt_id u).const_mul 2).div_const (c ^ 2)
        have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / c + 2 * x / c ^ 2 + 2 / c ^ 3)
            (2 * u / c + 2 / c ^ 2 + 0) u := (h1.add h2).add (hasDerivAt_const u _)
        convert h3.neg using 1; ring
      have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x)) (-c * Real.exp (-c * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-c)).exp
      convert hp.mul he using 1; field_simp [hc.ne']; ring
    have htend : Tendsto F atTop (nhds 0) := by
      have hterm : ∀ n : ℕ, Tendsto (fun u : ℝ ↦ u ^ n * Real.exp (-c * u)) atTop (nhds 0) := by
        intro n
        have h1 : Tendsto (fun u : ℝ ↦ (c ^ n)⁻¹ * ((c * u) ^ n * Real.exp (-(c * u)))) atTop
            (nhds ((c ^ n)⁻¹ * 0)) :=
          ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
            (tendsto_id.const_mul_atTop hc)).const_mul _
        rw [mul_zero] at h1
        exact h1.congr fun u ↦ by simp only [mul_pow, neg_mul]; field_simp [hc.ne']
      have hcomb := (((hterm 2).const_mul c⁻¹).add ((hterm 1).const_mul (2 * c⁻¹ ^ 2))).add
        ((hterm 0).const_mul (2 * c⁻¹ ^ 3)) |>.neg
      simp only [mul_zero, add_zero, neg_zero] at hcomb
      exact hcomb.congr fun u ↦ by dsimp [F]; ring
    have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      ((hint_exp_pow 2).mono_set (Ioi_subset_Ioi (by positivity))) htend
    have hF2 : 0 - F (2 / c) = (10 / c ^ 3) * Real.exp (-2) := by
      dsimp [F]; field_simp [hc.ne']; ring
    have h10_le : (10 / c ^ 3) * Real.exp (-2) ≤ 16 / c ^ 3 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by norm_num)) (by positivity)).trans
        (by rw [mul_one]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
    linarith
  let κ : ℝ := Real.exp (-1 - 1 / (2 * τ2 * c ^ 2))
  have h_lower : (1 / (2 * c ^ 2)) * κ ≤ I₁ := by
    have hsub_le : ∫ u in Ioc (0 : ℝ) (1 / c), u * g u ≤ I₁ :=
      setIntegral_mono_set hint_g1 hnonneg_g1 (Eventually.of_forall Ioc_subset_Ioi_self)
    have hid_ioc : IntegrableOn id (Ioc (0 : ℝ) (1 / c)) volume := continuous_id.integrableOn_Ioc
    have hpt : ∫ u in Ioc (0 : ℝ) (1 / c), u * κ ≤ ∫ u in Ioc (0 : ℝ) (1 / c), u * g u := by
      refine setIntegral_mono_on (hid_ioc.mul_const κ) (hint_g1.mono_set Ioc_subset_Ioi_self)
        measurableSet_Ioc fun u hu ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hu.1.le
      have hcu : c * u ≤ 1 := by have := (le_div_iff₀' hc).1 hu.2; linarith
      have hsq : u ^ 2 ≤ (1 / c) ^ 2 := sq_le_sq.2 (by
        rw [abs_of_pos hu.1, abs_of_pos (by positivity : 0 < 1 / c)]; exact hu.2)
      have h1 : u ^ 2 / (2 * τ2) ≤ (1 / c) ^ 2 / (2 * τ2) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      have h2 : (1 / c) ^ 2 / (2 * τ2) = 1 / (2 * τ2 * c ^ 2) := by field_simp [hc.ne', hτ2.ne']
      linarith
    have hint_u : ∫ u in Ioc (0 : ℝ) (1 / c), u * κ = (1 / (2 * c ^ 2)) * κ := by
      rw [integral_mul_const, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / c),
        integral_id]
      congr 1; field_simp [hc.ne']; ring
    linarith
  exact ⟨by simpa only [I₁, pow_one] using hIk_pos 1, hIk_pos 2, by linarith, h_lower⟩

/-- Divergence `lim_{λ → ∞} α₁(λ) = -∞` (`α_∞ = -∞`) in Example 4.1.1 (`Paper5.tex:375-376`). -/
theorem bivNormal_locAlpha1_tendsto_atBot {p₁ p₂ σ₁ σ₂ ρ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    Tendsto (locAlpha1 p₁ p₂ (bivNormalPdf σ₁ σ₂ ρ) (0, 0)) atTop atBot := by
  let τ2 : ℝ := σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂
  have hτ2 : 0 < τ2 := bivNormal_diff_var_pos hσ₁ hσ₂ hρ1 hρ2
  let v : ℝ≥0 := τ2.toNNReal
  have hv_pos : 0 < v := Real.toNNReal_pos.2 hτ2
  obtain ⟨hint₁, hint₂, _, _, _, _, _, _, _⟩ := bivNormal_analytic_package hσ₁ hσ₂ hρ1 hρ2
  let κ₀ : ℝ := Real.exp (-1 - 1 / (2 * τ2))
  have hκ₀ : 0 < κ₀ := Real.exp_pos _
  let C : ℝ := τ2 * (2 + 32 / κ₀)
  have hC : 0 < C := by positivity
  have hstar_le : ∀ lam ≥ τ2, locAlphaStar (bivNormalPdf σ₁ σ₂ ρ) (0, 0) lam ≤ -lam ^ 2 / C := by
    intro lam hlam
    have hlam_pos : 0 < lam := hτ2.trans_le hlam
    let c : ℝ := lam / τ2
    have hc1 : 1 ≤ c := (one_le_div hτ2).2 hlam
    have hc : 0 < c := zero_lt_one.trans_le hc1
    rw [locAlphaStar_eq_marginal_integral (bivNormalPdf_nonneg hσ₁.le hσ₂.le ρ)
      (measurable_bivNormalPdf σ₁ σ₂ ρ)
      (fun z ↦ (bivNormal_marginal_eq hσ₁ hσ₂ hρ1 hρ2 z).symm) (0, 0) lam
      (hint₁ lam hlam_pos.le) (hint₂ lam hlam_pos.le)]
    let g : ℝ → ℝ := fun u ↦ Real.exp (-c * u - u ^ 2 / (2 * τ2))
    let I₁ : ℝ := ∫ u in Ioi (0 : ℝ), u * g u
    let I₂ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 2 * g u
    let K : ℝ := (√(2 * Real.pi * v))⁻¹ * Real.exp (-lam ^ 2 / (2 * τ2))
    have hK : 0 < K := by
      have := Real.sqrt_pos.2 (show 0 < 2 * Real.pi * v by positivity); positivity
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext u; simp
    have hgauss_neg_eq : ∀ u : ℝ, gaussianPDFReal 0 v (-u + 0 - 0 - lam) = K * g u := by
      intro u; rw [gaussianPDFReal_def]; dsimp [v, K, g, c]
      rw [max_eq_left hτ2.le, sub_zero]
      have hexp : -(-u + 0 - 0 - lam) ^ 2 / (2 * τ2) =
          -lam ^ 2 / (2 * τ2) + (-(lam / τ2) * u - u ^ 2 / (2 * τ2)) := by
        field_simp [hτ2.ne']; ring
      rw [hexp, Real.exp_add]; ring
    have h_neg_int : ∀ k : ℕ,
        ∫ z in Iio (0 : ℝ), z ^ k * gaussianPDFReal 0 v (z + 0 - 0 - lam) =
          (-1 : ℝ) ^ k * K * ∫ u in Ioi (0 : ℝ), u ^ k * g u := by
      intro k
      conv_lhs => rw [← hmp.map_eq]
      change ∫ z in Iio (0 : ℝ), z ^ k * gaussianPDFReal 0 v (z + 0 - 0 - lam)
        ∂Measure.map (MeasurableEquiv.neg ℝ) volume = _
      rw [(MeasurableEquiv.neg ℝ).measurableEmbedding.setIntegral_map, hpre]
      have h_in : ∫ u in Ioi (0 : ℝ),
          ((MeasurableEquiv.neg ℝ) u) ^ k *
            gaussianPDFReal 0 v ((MeasurableEquiv.neg ℝ) u + 0 - 0 - lam) =
          ∫ u in Ioi (0 : ℝ), ((-1 : ℝ) ^ k * K) * (u ^ k * g u) :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
          simp only [MeasurableEquiv.neg_apply]; rw [hgauss_neg_eq u]; ring
      rw [h_in, integral_const_mul]
    have hnum_eq : ∫ z in Iio (0 : ℝ), z * gaussianPDFReal 0 v (z + 0 - 0 - lam) = -K * I₁ := by
      simpa only [pow_one, neg_one_mul] using h_neg_int 1
    have hden_eq : ∫ z in Iio (0 : ℝ), z ^ 2 * gaussianPDFReal 0 v (z + 0 - 0 - lam) = K * I₂ := by
      simpa only [neg_one_sq, one_mul] using h_neg_int 2
    obtain ⟨hI1_pos, hI2_pos, hI2_le, hI1_ge⟩ := gaussian_tail_ratio_bound hτ2 hc
    have hκ_le : κ₀ ≤ Real.exp (-1 - 1 / (2 * τ2 * c ^ 2)) := by
      refine Real.exp_le_exp.2 ?_
      have h1 : 1 / (2 * τ2 * c ^ 2) ≤ 1 / (2 * τ2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [sq_nonneg (c - 1)])
      linarith
    have hI1_κ : κ₀ / (2 * c ^ 2) ≤ I₁ := by
      have h1 := mul_le_mul_of_nonneg_left hκ_le (by positivity : 0 ≤ 1 / (2 * c ^ 2))
      linarith [show (1 / (2 * c ^ 2)) * κ₀ = κ₀ / (2 * c ^ 2) by ring]
    have h16_le : 16 / c ^ 3 ≤ (32 / (κ₀ * c)) * I₁ := by
      have h1 := mul_le_mul_of_nonneg_left hI1_κ (by positivity : 0 ≤ 32 / (κ₀ * c))
      have h2 : (32 / (κ₀ * c)) * (κ₀ / (2 * c ^ 2)) = 16 / c ^ 3 := by
        field_simp [hκ₀.ne', hc.ne']; ring
      linarith
    have hI2_I1 : I₂ ≤ ((2 + 32 / κ₀) / c) * I₁ := by
      have h1 : (2 / c) * I₁ + (32 / (κ₀ * c)) * I₁ = ((2 + 32 / κ₀) / c) * I₁ := by
        field_simp [hκ₀.ne', hc.ne']
      linarith
    rw [hnum_eq, hden_eq,
      show (lam * (-K * I₁)) / (K * I₂) = -((lam * I₁) / I₂) by field_simp [hK.ne', hI2_pos.ne']]
    have hquot : lam ^ 2 / C ≤ (lam * I₁) / I₂ := by
      rw [div_le_div_iff₀ hC hI2_pos]
      have hmul := mul_le_mul_of_nonneg_left hI2_I1 (sq_nonneg lam)
      have h_id : lam ^ 2 * (((2 + 32 / κ₀) / c) * I₁) = (lam * I₁) * C := by
        dsimp [C, c]; field_simp [hτ2.ne', hκ₀.ne', hlam_pos.ne']
      linarith
    have hneg_div : -lam ^ 2 / C = -(lam ^ 2 / C) := by ring
    linarith
  have htend_quad : Tendsto (fun lam : ℝ ↦ p₁ / (p₁ + p₂) + (p₂ / (p₁ + p₂)) * (-lam ^ 2 / C))
      atTop atBot := by
    have hdiv_top : Tendsto (fun lam : ℝ ↦ lam ^ 2 / C) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).atTop_div_const hC
    have hneg_bot : Tendsto (fun lam : ℝ ↦ -lam ^ 2 / C) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hdiv_top).congr fun lam ↦ by simp [neg_div]
    exact tendsto_const_nhds.add_atBot (hneg_bot.const_mul_atBot (div_pos hp₂ (add_pos hp₁ hp₂)))
  refine tendsto_atBot_mono' atTop ?_ htend_quad
  filter_upwards [eventually_ge_atTop τ2] with lam hlam
  rw [locAlpha1_eq_def]
  linarith [mul_le_mul_of_nonneg_left (hstar_le lam hlam)
    (div_nonneg hp₂.le (add_pos hp₁ hp₂).le)]

private lemma bivNormal_integrable_weightedSqLoss_locIre {p₁ p₂ σ₁ σ₂ ρ : ℝ}
    (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (θ : ℝ × ℝ) (α : ℝ) :
    Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ (0, 0) α x))
      (locationMeasure (bivNormalPdf σ₁ σ₂ ρ) θ) := by
  have : IsProbabilityMeasure (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) :=
    isProbabilityMeasure_bivNormalMeasure hσ₁ hσ₂ hρ1 hρ2
  obtain ⟨_, _, _, _, hint_sq1, hint_sq2⟩ := bivNormalMeasure_moments hσ₁ hσ₂ hρ1 hρ2
  exact integrable_weightedSqLoss_locIre hp₁ hp₂
    (bivNormalPdf_nonneg hσ₁.le hσ₂.le ρ) (measurable_bivNormalPdf σ₁ σ₂ ρ)
    (integrable_const (1 : ℝ)) hint_sq1 hint_sq2 (0, 0) θ α

/-- **Theorem 4.1 for Example 4.1.1 (admissibility)**: For `α ≤ p₁ / (p₁ + p₂)`, `δ_α^M` is
admissible within `𝒟` under the bivariate normal location model (`Paper5.tex:379`). -/
theorem bivNormal_locIre_isAdmissibleInClass {p₁ p₂ σ₁ σ₂ ρ α : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (hα : α ≤ p₁ / (p₁ + p₂)) :
    IsAdmissibleInClass orderedParamSpace (locIreClass p₁ p₂ (0, 0))
      (locationMeasure (bivNormalPdf σ₁ σ₂ ρ)) (weightedSqLoss p₁ p₂)
      (locIre p₁ p₂ (0, 0) α) := by
  obtain ⟨_, _, hint_u1, hint_u2, _, hden_pos, _, _, hcont⟩ :=
    bivNormal_analytic_package hσ₁ hσ₂ hρ1 hρ2
  exact locIre_isAdmissibleInClass_of_tendsto_atBot hp₁ hp₂ (measurable_bivNormalPdf σ₁ σ₂ ρ)
    (0, 0) (hcont p₁ p₂) (bivNormal_locAlpha1_tendsto_atBot hp₁ hp₂ hσ₁ hσ₂ hρ1 hρ2)
    (fun lam _ α' ↦ bivNormal_integrable_weightedSqLoss_locIre hp₁.le hp₂.le hσ₁ hσ₂ hρ1 hρ2
      (0, lam) α')
    hint_u1 hint_u2 hden_pos hα

/-- **Theorem 4.1 for Example 4.1.1 (right-tail dominance)**: For `p₁ / (p₁ + p₂) ≤ α₂ < α₁`,
`δ_{α₂}^M` strictly risk-dominates `δ_{α₁}^M` on `Θ₀` (`Paper5.tex:379`). -/
theorem bivNormal_locIre_strictlyDominatesOn_right {p₁ p₂ σ₁ σ₂ ρ α₁ α₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) (hα₂ : p₁ / (p₁ + p₂) ≤ α₂) (hα₂₁ : α₂ < α₁) :
    StrictlyDominatesOn orderedParamSpace (locationMeasure (bivNormalPdf σ₁ σ₂ ρ))
      (weightedSqLoss p₁ p₂) (locIre p₁ p₂ (0, 0) α₂) (locIre p₁ p₂ (0, 0) α₁) := by
  obtain ⟨_, _, hint_u1, hint_u2, _, hden_pos, _, _, _⟩ :=
    bivNormal_analytic_package hσ₁ hσ₂ hρ1 hρ2
  have hanti := bivNormal_locAlpha1_antitoneOn hp₁ hp₂ hσ₁ hσ₂ hρ1 hρ2
  refine locIre_strictlyDominatesOn_right hp₁ hp₂ (measurable_bivNormalPdf σ₁ σ₂ ρ) (0, 0)
    (fun lam hlam ↦ (hanti self_mem_Ici hlam hlam).trans_eq (locAlpha1_zero _ _ _ _))
    hα₂ hα₂₁
    (fun θ _ α' ↦ bivNormal_integrable_weightedSqLoss_locIre hp₁.le hp₂.le hσ₁ hσ₂ hρ1 hρ2 θ α')
    (fun θ hθ ↦ hint_u1 (θ.2 - θ.1) (sub_nonneg.2 hθ))
    (fun θ hθ ↦ hint_u2 (θ.2 - θ.1) (sub_nonneg.2 hθ))
    (fun θ hθ ↦ hden_pos (θ.2 - θ.1) (sub_nonneg.2 hθ))

/-- **Theorem 3.1 / Remark 4.1 for Example 4.1.1 (dominance over BLEE)**: For
`max {0, (p₁ - p₂) / p₁} ≤ α < 1`, `δ_α^M` strictly dominates the BLEE `(X₁, X₂)` on `Θ₀`
(`Paper5.tex:379`). -/
theorem bivNormal_locIre_strictlyDominatesOn_blee {p₁ p₂ σ₁ σ₂ ρ α : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    (hα0 : 0 ≤ α) (hαp : (p₁ - p₂) / p₁ ≤ α) (hα1 : α < 1) :
    StrictlyDominatesOn orderedParamSpace (locationMeasure (bivNormalPdf σ₁ σ₂ ρ))
      (weightedSqLoss p₁ p₂) (locIre p₁ p₂ (0, 0) α) (locEquivEst (0, 0)) := by
  have : IsProbabilityMeasure (densityMeasure volume (bivNormalPdf σ₁ σ₂ ρ)) :=
    isProbabilityMeasure_bivNormalMeasure hσ₁ hσ₂ hρ1 hρ2
  obtain ⟨_, _, _, _, hint_sq1, hint_sq2⟩ := bivNormalMeasure_moments hσ₁ hσ₂ hρ1 hρ2
  obtain ⟨_, _, _, _, _, hden_pos, _, _, _⟩ := bivNormal_analytic_package hσ₁ hσ₂ hρ1 hρ2
  exact locIre_strictlyDominatesOn_blee hp₁ hp₂ hα0 hαp hα1 (0, 0)
    (fun θ _ ↦ integrable_weightedSqLoss_locEquivEst hp₁.le hp₂.le
      (bivNormalPdf_nonneg hσ₁.le hσ₂.le ρ) (measurable_bivNormalPdf σ₁ σ₂ ρ)
      (integrable_const (1 : ℝ)) hint_sq1 hint_sq2 (0, 0) θ)
    (fun θ _ ↦ bivNormal_integrable_weightedSqLoss_locIre hp₁.le hp₂.le hσ₁ hσ₂ hρ1 hρ2 θ α)
    (show (0 : ℝ) < 1 by norm_num)
    (locationMeasure_viol_pos_of_locStarDen_pos (bivNormalPdf_nonneg hσ₁.le hσ₂.le ρ)
      (measurable_bivNormalPdf σ₁ σ₂ ρ) (0, 0) 1 (hden_pos 1 zero_le_one))

/-! #### Restricted MLE, Hwang–Peddada, and Tan–Peddada (`\eqref{eq:4.11}`–`\eqref{eq:4.13}`) -/

/-- Pooling weight `α₀ = σ₂ (σ₂ - ρ σ₁) / (σ₁² + σ₂² - 2 ρ σ₁ σ₂)` (`Paper5.tex:379, 394`). -/
noncomputable def bivNormalAlpha0 (σ₁ σ₂ ρ : ℝ) : ℝ :=
  σ₂ * (σ₂ - ρ * σ₁) / (σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂)

theorem bivNormalAlpha0_def (σ₁ σ₂ ρ : ℝ) :
    bivNormalAlpha0 σ₁ σ₂ ρ = σ₂ * (σ₂ - ρ * σ₁) / (σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂) := by
  unfold bivNormalAlpha0; rfl

/-- Restricted maximum likelihood estimator `δ_R(X)` (`\eqref{eq:4.11}`, `Paper5.tex:380-385`). -/
noncomputable def bivNormalRestrictedMle (σ₁ σ₂ ρ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let α₀ := bivNormalAlpha0 σ₁ σ₂ ρ
  if x.1 ≤ x.2 then x else (α₀ * x.1 + (1 - α₀) * x.2, α₀ * x.1 + (1 - α₀) * x.2)

theorem bivNormalRestrictedMle_def (σ₁ σ₂ ρ : ℝ) (x : ℝ × ℝ) :
    bivNormalRestrictedMle σ₁ σ₂ ρ x =
      let α₀ := bivNormalAlpha0 σ₁ σ₂ ρ
      if x.1 ≤ x.2 then x else (α₀ * x.1 + (1 - α₀) * x.2, α₀ * x.1 + (1 - α₀) * x.2) := by
  unfold bivNormalRestrictedMle; rfl

/-- Hwang–Peddada estimator `δ_{HP}(X)` (`\eqref{eq:4.12}`, `Paper5.tex:387-389`). -/
noncomputable def bivNormalHwangPeddada (σ₁ σ₂ ρ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let α₀ := bivNormalAlpha0 σ₁ σ₂ ρ
  (min x.1 (α₀ * x.1 + (1 - α₀) * x.2), max x.1 (α₀ * x.1 + (1 - α₀) * x.2))

theorem bivNormalHwangPeddada_def (σ₁ σ₂ ρ : ℝ) (x : ℝ × ℝ) :
    bivNormalHwangPeddada σ₁ σ₂ ρ x =
      let α₀ := bivNormalAlpha0 σ₁ σ₂ ρ
      (min x.1 (α₀ * x.1 + (1 - α₀) * x.2), max x.1 (α₀ * x.1 + (1 - α₀) * x.2)) := by
  unfold bivNormalHwangPeddada; rfl

/-- Tan–Peddada estimator `δ_{PDT}(X)` (`\eqref{eq:4.13}`, `Paper5.tex:391-393`). -/
noncomputable def bivNormalTanPeddada (σ₁ σ₂ ρ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let α₀p := max 0 (bivNormalAlpha0 σ₁ σ₂ ρ)
  (min x.1 (α₀p * x.1 + (1 - α₀p) * x.2), max x.1 (α₀p * x.1 + (1 - α₀p) * x.2))

theorem bivNormalTanPeddada_def (σ₁ σ₂ ρ : ℝ) (x : ℝ × ℝ) :
    bivNormalTanPeddada σ₁ σ₂ ρ x =
      let α₀p := max 0 (bivNormalAlpha0 σ₁ σ₂ ρ)
      (min x.1 (α₀p * x.1 + (1 - α₀p) * x.2), max x.1 (α₀p * x.1 + (1 - α₀p) * x.2)) := by
  unfold bivNormalTanPeddada; rfl

private lemma bivNormalAlpha0_mem_Ioo_iff {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    (0 < bivNormalAlpha0 σ₁ σ₂ ρ ∧ bivNormalAlpha0 σ₁ σ₂ ρ < 1) ↔
      ρ < min (σ₁ / σ₂) (σ₂ / σ₁) := by
  have hτ2 : 0 < σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂ := bivNormal_diff_var_pos hσ₁ hσ₂ hρ1 hρ2
  have h1m : 1 - bivNormalAlpha0 σ₁ σ₂ ρ =
      σ₁ * (σ₁ - ρ * σ₂) / (σ₁ ^ 2 + σ₂ ^ 2 - 2 * ρ * σ₁ * σ₂) := by
    rw [bivNormalAlpha0_def, one_sub_div hτ2.ne']; congr 1; ring
  rw [lt_min_iff]
  constructor
  · rintro ⟨h0, h1⟩
    have hnum1 : 0 < σ₂ * (σ₂ - ρ * σ₁) := by
      rw [bivNormalAlpha0_def] at h0; exact (div_pos_iff_of_pos_right hτ2).1 h0
    have hnum2 : 0 < σ₁ * (σ₁ - ρ * σ₂) := by
      have h1' : 0 < 1 - bivNormalAlpha0 σ₁ σ₂ ρ := sub_pos.2 h1
      rw [h1m] at h1'; exact (div_pos_iff_of_pos_right hτ2).1 h1'
    exact ⟨(lt_div_iff₀ hσ₂).2 (by linarith [pos_of_mul_pos_right hnum2 hσ₁.le]),
      (lt_div_iff₀ hσ₁).2 (by linarith [pos_of_mul_pos_right hnum1 hσ₂.le])⟩
  · rintro ⟨hr1, hr2⟩
    have hsub1 : 0 < σ₂ - ρ * σ₁ := by have := (lt_div_iff₀ hσ₁).1 hr2; linarith
    have hsub2 : 0 < σ₁ - ρ * σ₂ := by have := (lt_div_iff₀ hσ₂).1 hr1; linarith
    refine ⟨?_, sub_pos.1 ?_⟩
    · rw [bivNormalAlpha0_def]; exact div_pos (mul_pos hσ₂ hsub1) hτ2
    · rw [h1m]; exact div_pos (mul_pos hσ₁ hsub2) hτ2

/-- **Example 4.1.1 (a), exact coincidence**: When `ρ < min {σ₁ / σ₂, σ₂ / σ₁}`, `p₁ = α₀`, and
`p₂ = 1 - α₀`, the restricted MLE `δ_R` equals `δ_{α₀}^M` (`Paper5.tex:379`). -/
theorem bivNormalRestrictedMle_eq_locIre {σ₁ σ₂ ρ p₁ p₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    (hρ_min : ρ < min (σ₁ / σ₂) (σ₂ / σ₁))
    (hp₁ : p₁ = bivNormalAlpha0 σ₁ σ₂ ρ) (hp₂ : p₂ = 1 - bivNormalAlpha0 σ₁ σ₂ ρ) :
    bivNormalRestrictedMle σ₁ σ₂ ρ = locIre p₁ p₂ (0, 0) (bivNormalAlpha0 σ₁ σ₂ ρ) := by
  obtain ⟨hα0, hα1⟩ := (bivNormalAlpha0_mem_Ioo_iff hσ₁ hσ₂ hρ1 hρ2).2 hρ_min
  have hp₂_ne : p₂ ≠ 0 := by linarith
  funext x
  by_cases hx : x.1 ≤ x.2
  · rw [bivNormalRestrictedMle_def, ite_eq_left_iff.2 (fun h ↦ absurd hx h),
      locIre_apply_of_le p₁ p₂ (0, 0) _ (by simpa only [sub_zero] using hx)]
    simp only [sub_zero]
  · rw [bivNormalRestrictedMle_def, ite_eq_right_iff.2 (fun h ↦ absurd h hx),
      locIre_apply_of_gt p₁ p₂ (0, 0) _ (by simpa only [sub_zero] using not_le.1 hx)]
    simp only [sub_zero]; refine Prod.ext rfl ?_; dsimp only; rw [hp₁, hp₂]; field_simp [hp₂_ne]

/-- **Example 4.1.1 (a), admissibility of restricted MLE**: Under `ρ < min {σ₁ / σ₂, σ₂ / σ₁}`,
`p₁ = α₀`, and `p₂ = 1 - α₀`, `δ_R` is admissible within `𝒟` (`Paper5.tex:379`). -/
theorem bivNormalRestrictedMle_isAdmissibleInClass {σ₁ σ₂ ρ p₁ p₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    (hρ_min : ρ < min (σ₁ / σ₂) (σ₂ / σ₁))
    (hp₁ : p₁ = bivNormalAlpha0 σ₁ σ₂ ρ) (hp₂ : p₂ = 1 - bivNormalAlpha0 σ₁ σ₂ ρ) :
    IsAdmissibleInClass orderedParamSpace (locIreClass p₁ p₂ (0, 0))
      (locationMeasure (bivNormalPdf σ₁ σ₂ ρ)) (weightedSqLoss p₁ p₂)
      (bivNormalRestrictedMle σ₁ σ₂ ρ) := by
  obtain ⟨hα0, hα1⟩ := (bivNormalAlpha0_mem_Ioo_iff hσ₁ hσ₂ hρ1 hρ2).2 hρ_min
  rw [bivNormalRestrictedMle_eq_locIre hσ₁ hσ₂ hρ1 hρ2 hρ_min hp₁ hp₂]
  refine bivNormal_locIre_isAdmissibleInClass (by linarith) (by linarith) hσ₁ hσ₂ hρ1 hρ2 ?_
  rw [hp₁, hp₂, add_sub_cancel, div_one]

/-- **Example 4.1.1 (a), equal-variance specialization**: When `σ₁ = σ₂` and `p₁ = p₂ = 1`,
`α₀ = 1 / 2`, `δ_R = δ_{1/2}^M`, and `δ_R` is admissible within `𝒟` (`Paper5.tex:379`). -/
theorem bivNormalRestrictedMle_isAdmissibleInClass_of_eq_var {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    bivNormalAlpha0 σ σ ρ = 1 / 2 ∧
    bivNormalRestrictedMle σ σ ρ = locIre 1 1 (0, 0) (1 / 2) ∧
    IsAdmissibleInClass orderedParamSpace (locIreClass 1 1 (0, 0))
      (locationMeasure (bivNormalPdf σ σ ρ)) (weightedSqLoss 1 1)
      (bivNormalRestrictedMle σ σ ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ2
  have hα : bivNormalAlpha0 σ σ ρ = 1 / 2 := by
    rw [bivNormalAlpha0_def, show σ * (σ - ρ * σ) = (1 - ρ) * σ ^ 2 by ring,
      show σ ^ 2 + σ ^ 2 - 2 * ρ * σ * σ = 2 * ((1 - ρ) * σ ^ 2) by ring]
    have hne : (1 - ρ) * σ ^ 2 ≠ 0 := by positivity
    field_simp [hne]
  have heq : bivNormalRestrictedMle σ σ ρ = locIre 1 1 (0, 0) (1 / 2) := funext fun x ↦ by
    by_cases hx : x.1 ≤ x.2
    · rw [bivNormalRestrictedMle_def, hα, ite_eq_left_iff.2 (fun h ↦ absurd hx h),
        locIre_apply_of_le 1 1 (0, 0) (1 / 2) (by simpa only [sub_zero] using hx)]
      simp only [sub_zero]
    · rw [bivNormalRestrictedMle_def, hα, ite_eq_right_iff.2 (fun h ↦ absurd h hx),
        locIre_apply_of_gt 1 1 (0, 0) (1 / 2) (by simpa only [sub_zero] using not_le.1 hx)]
      simp only [sub_zero]; refine Prod.ext rfl ?_; dsimp only; ring
  exact ⟨hα, heq, heq ▸
    bivNormal_locIre_isAdmissibleInClass zero_lt_one zero_lt_one hσ hσ hρ1 hρ2 (by norm_num)⟩

/-- Exact membership characterization of `bivNormalRestrictedMle` in `locIreClass p₁ p₂ (0, 0)`. -/
theorem bivNormalRestrictedMle_mem_locIreClass_iff {p₁ p₂ σ₁ σ₂ ρ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    bivNormalRestrictedMle σ₁ σ₂ ρ ∈ locIreClass p₁ p₂ (0, 0) ↔
      ρ < min (σ₁ / σ₂) (σ₂ / σ₁) ∧ p₁ / (p₁ + p₂) = bivNormalAlpha0 σ₁ σ₂ ρ := by
  let α₀ := bivNormalAlpha0 σ₁ σ₂ ρ
  have hp12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  constructor
  · rintro ⟨α, hα_eq⟩
    have h10 := congr_fun hα_eq (1, 0)
    rw [bivNormalRestrictedMle_def,
      locIre_apply_of_gt p₁ p₂ (0, 0) α (by norm_num : (0 : ℝ) - 0 < 1 - 0)] at h10
    dsimp only at h10
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by norm_num : ¬ (1 : ℝ) ≤ 0))] at h10
    simp only [sub_zero, mul_one, mul_zero, add_zero] at h10
    have hα : α = α₀ := (Prod.mk.inj h10).1
    have hα_rel : (p₁ / p₂) * (1 - α₀) = α₀ := by
      calc (p₁ / p₂) * (1 - α₀) = (p₁ / p₂) * (1 - α) := by rw [hα]
        _ = α₀ := (Prod.mk.inj h10).2
    have h0 : 0 < α₀ := by
      by_contra hle
      have : 0 < (p₁ / p₂) * (1 - α₀) :=
        mul_pos (div_pos hp₁ hp₂) (by linarith [not_lt.1 hle])
      linarith [not_lt.1 hle]
    have h1 : α₀ < 1 := by
      by_contra hge
      have : (p₁ / p₂) * (1 - α₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hp₁.le hp₂.le) (by linarith [not_lt.1 hge])
      linarith [not_lt.1 hge]
    refine ⟨(bivNormalAlpha0_mem_Ioo_iff hσ₁ hσ₂ hρ1 hρ2).1 ⟨h0, h1⟩, ?_⟩
    have h_p : p₁ * (1 - α₀) = α₀ * p₂ :=
      (div_eq_iff hp₂.ne').1 ((div_mul_eq_mul_div p₁ p₂ (1 - α₀)).symm.trans hα_rel)
    rw [div_eq_iff hp12.ne']; linarith
  · rintro ⟨_, hp_eq⟩
    have h_p : p₁ * (1 - α₀) = α₀ * p₂ := by
      have := (div_eq_iff hp12.ne').1 hp_eq; linarith
    have h_div : p₁ * (1 - α₀) / p₂ = α₀ := (div_eq_iff hp₂.ne').2 h_p
    refine ⟨α₀, funext fun x ↦ ?_⟩
    by_cases hx : x.1 ≤ x.2
    · rw [locIre_apply_of_le p₁ p₂ (0, 0) α₀ (by simpa only [sub_zero] using hx),
        bivNormalRestrictedMle_def, ite_eq_left_iff.2 (fun h ↦ absurd hx h)]
      simp only [sub_zero]
    · rw [locIre_apply_of_gt p₁ p₂ (0, 0) α₀ (by simpa only [sub_zero] using not_le.1 hx),
        bivNormalRestrictedMle_def, ite_eq_right_iff.2 (fun h ↦ absurd h hx)]
      simp only [sub_zero]; refine Prod.ext rfl ?_; dsimp only; rw [div_mul_eq_mul_div, h_div]

/-- Exact membership characterization of `bivNormalHwangPeddada` in `locIreClass p₁ p₂ (0, 0)`. -/
theorem bivNormalHwangPeddada_mem_locIreClass_iff {p₁ p₂ σ₁ σ₂ ρ : ℝ}
    (_hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    bivNormalHwangPeddada σ₁ σ₂ ρ ∈ locIreClass p₁ p₂ (0, 0) ↔
      bivNormalAlpha0 σ₁ σ₂ ρ = 0 ∧ p₁ = p₂ := by
  let α₀ := bivNormalAlpha0 σ₁ σ₂ ρ
  constructor
  · rintro ⟨α, hα_eq⟩
    have h01 := congr_fun hα_eq (0, 1)
    rw [bivNormalHwangPeddada_def,
      locIre_apply_of_le p₁ p₂ (0, 0) α (by norm_num : (0 : ℝ) - 0 ≤ 1 - 0)] at h01
    simp only [sub_zero, mul_zero, zero_add, mul_one] at h01
    have hmax01 : max (0 : ℝ) (1 - α₀) = 1 := (Prod.mk.inj h01).2.symm
    rw [max_eq_right (min_eq_left_iff.1 (Prod.mk.inj h01).1.symm)] at hmax01
    have hα₀_zero : α₀ = 0 := by linarith
    have h10 := congr_fun hα_eq (1, 0)
    rw [bivNormalHwangPeddada_def,
      locIre_apply_of_gt p₁ p₂ (0, 0) α (by norm_num : (0 : ℝ) - 0 < 1 - 0)] at h10
    simp only [sub_zero, α₀, hα₀_zero, mul_one, mul_zero, add_zero, min_eq_right zero_le_one,
      max_eq_left zero_le_one] at h10
    have hα : α = 0 := (Prod.mk.inj h10).1
    have h2 := (Prod.mk.inj h10).2
    rw [hα, sub_zero, mul_one] at h2
    exact ⟨hα₀_zero, (div_eq_one_iff_eq hp₂.ne').1 h2⟩
  · rintro ⟨hα₀, hp12⟩
    refine ⟨0, funext fun x ↦ ?_⟩
    by_cases hx : x.1 ≤ x.2
    · rw [locIre_apply_of_le p₁ p₂ (0, 0) 0 (by simpa only [sub_zero] using hx),
        bivNormalHwangPeddada_def]; dsimp only; rw [hα₀]
      simp only [sub_zero, zero_mul, one_mul, zero_add, min_eq_left hx, max_eq_right hx]
    · have hgt : x.2 < x.1 := not_le.1 hx
      rw [locIre_apply_of_gt p₁ p₂ (0, 0) 0 (by simpa only [sub_zero] using hgt),
        bivNormalHwangPeddada_def]; dsimp only; rw [hα₀, hp12, div_self hp₂.ne']
      simp only [sub_zero, zero_mul, one_mul, zero_add, min_eq_right hgt.le,
        max_eq_left hgt.le, sub_self, add_zero]

/-- Exact membership characterization of `bivNormalTanPeddada` in `locIreClass p₁ p₂ (0, 0)`. -/
theorem bivNormalTanPeddada_mem_locIreClass_iff {p₁ p₂ σ₁ σ₂ ρ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    bivNormalTanPeddada σ₁ σ₂ ρ ∈ locIreClass p₁ p₂ (0, 0) ↔
      bivNormalAlpha0 σ₁ σ₂ ρ ≤ 0 ∧ p₁ = p₂ := by
  by_cases hle : bivNormalAlpha0 σ₁ σ₂ ρ ≤ 0
  · have ha0 : bivNormalAlpha0 1 0 0 = 0 := by rw [bivNormalAlpha0_def]; simp
    have heq : bivNormalTanPeddada σ₁ σ₂ ρ = bivNormalHwangPeddada 1 0 0 := funext fun x ↦ by
      simp only [bivNormalTanPeddada_def, bivNormalHwangPeddada_def, max_eq_left hle, ha0]
    rw [heq, bivNormalHwangPeddada_mem_locIreClass_iff hp₁ hp₂, ha0]; simp [hle]
  · have hpos : 0 < bivNormalAlpha0 σ₁ σ₂ ρ := not_le.1 hle
    have heq : bivNormalTanPeddada σ₁ σ₂ ρ = bivNormalHwangPeddada σ₁ σ₂ ρ := funext fun x ↦ by
      simp only [bivNormalTanPeddada_def, bivNormalHwangPeddada_def, max_eq_right hpos.le]
    rw [heq, bivNormalHwangPeddada_mem_locIreClass_iff hp₁ hp₂]; simp [hle, hpos.ne']

/-- **Example 4.1.1 (b), outside-regime non-membership**: Under normalized weights `p₁ + p₂ = 1`
with `p₁ ≠ p₂`, outside the regime `ρ < min {σ₁ / σ₂, σ₂ / σ₁}`, `p₁ = α₀`, `p₂ = 1 - α₀`, none
of `δ_R`, `δ_{HP}`, `δ_{PDT}` belongs to `𝒟` (`Paper5.tex:394`). -/
theorem bivNormal_estimators_not_mem_locIreClass {p₁ p₂ σ₁ σ₂ ρ : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp_sum : p₁ + p₂ = 1) (hp_ne : p₁ ≠ p₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ1 : -1 < ρ) (hρ2 : ρ < 1)
    (hout : ¬ (ρ < min (σ₁ / σ₂) (σ₂ / σ₁) ∧
      p₁ = bivNormalAlpha0 σ₁ σ₂ ρ ∧ p₂ = 1 - bivNormalAlpha0 σ₁ σ₂ ρ)) :
    bivNormalRestrictedMle σ₁ σ₂ ρ ∉ locIreClass p₁ p₂ (0, 0) ∧
    bivNormalHwangPeddada σ₁ σ₂ ρ ∉ locIreClass p₁ p₂ (0, 0) ∧
    bivNormalTanPeddada σ₁ σ₂ ρ ∉ locIreClass p₁ p₂ (0, 0) := by
  refine ⟨?_, fun h ↦ hp_ne ((bivNormalHwangPeddada_mem_locIreClass_iff hp₁ hp₂).1 h).2,
    fun h ↦ hp_ne ((bivNormalTanPeddada_mem_locIreClass_iff hp₁ hp₂).1 h).2⟩
  rw [bivNormalRestrictedMle_mem_locIreClass_iff hp₁ hp₂ hσ₁ hσ₂ hρ1 hρ2]
  rintro ⟨hρ_min, hp_eq⟩
  rw [hp_sum, div_one] at hp_eq
  exact hout ⟨hρ_min, hp_eq, by linarith⟩

/-- **Example 4.1.1 (c), counterexample to `\eqref{eq:4.12}`–`\eqref{eq:4.13}`**: When
`0 < α₀ < 1`, at `x = (1, 0)` both `\eqref{eq:4.12}` (`δ_{HP}`) and `\eqref{eq:4.13}` (`δ_{PDT}`)
evaluate to `(α₀, 1) ≠ (α₀, α₀) = δ_R(1, 0)` because `\eqref{eq:4.12}`–`\eqref{eq:4.13}` write
`max {X₁, α₀ X₁ + (1 - α₀) X₂}` instead of `max {X₂, α₀ X₁ + (1 - α₀) X₂}`
(`Paper5.tex:388, 392`). -/
theorem bivNormalHwangPeddada_ne_bivNormalRestrictedMle_at_unit {σ₁ σ₂ ρ : ℝ}
    (h0 : 0 < bivNormalAlpha0 σ₁ σ₂ ρ) (h1 : bivNormalAlpha0 σ₁ σ₂ ρ < 1) :
    bivNormalHwangPeddada σ₁ σ₂ ρ (1, 0) ≠ bivNormalRestrictedMle σ₁ σ₂ ρ (1, 0) ∧
    bivNormalTanPeddada σ₁ σ₂ ρ (1, 0) ≠ bivNormalRestrictedMle σ₁ σ₂ ρ (1, 0) := by
  have hhp : bivNormalHwangPeddada σ₁ σ₂ ρ (1, 0) = (bivNormalAlpha0 σ₁ σ₂ ρ, 1) := by
    rw [bivNormalHwangPeddada_def]
    simp only [mul_one, mul_zero, add_zero, min_eq_right h1.le, max_eq_left h1.le]
  have hpdt : bivNormalTanPeddada σ₁ σ₂ ρ (1, 0) = (bivNormalAlpha0 σ₁ σ₂ ρ, 1) := by
    rw [bivNormalTanPeddada_def]
    simp only [max_eq_right h0.le, mul_one, mul_zero, add_zero,
      min_eq_right h1.le, max_eq_left h1.le]
  have hr : bivNormalRestrictedMle σ₁ σ₂ ρ (1, 0) =
      (bivNormalAlpha0 σ₁ σ₂ ρ, bivNormalAlpha0 σ₁ σ₂ ρ) := by
    rw [bivNormalRestrictedMle_def]; dsimp only
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by norm_num : ¬ (1 : ℝ) ≤ 0))]
    simp only [mul_one, mul_zero, add_zero]
  rw [hhp, hpdt, hr]
  exact ⟨fun h ↦ h1.ne (Prod.mk.inj h).2.symm, fun h ↦ h1.ne (Prod.mk.inj h).2.symm⟩

/-- Corrected Hwang–Peddada estimator using `max {X₂, α₀ X₁ + (1 - α₀) X₂}` in the second
coordinate (`Paper5.tex:388`). -/
noncomputable def bivNormalHwangPeddadaCorrected (σ₁ σ₂ ρ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let α₀ := bivNormalAlpha0 σ₁ σ₂ ρ
  (min x.1 (α₀ * x.1 + (1 - α₀) * x.2), max x.2 (α₀ * x.1 + (1 - α₀) * x.2))

theorem bivNormalHwangPeddadaCorrected_def (σ₁ σ₂ ρ : ℝ) (x : ℝ × ℝ) :
    bivNormalHwangPeddadaCorrected σ₁ σ₂ ρ x =
      let α₀ := bivNormalAlpha0 σ₁ σ₂ ρ
      (min x.1 (α₀ * x.1 + (1 - α₀) * x.2), max x.2 (α₀ * x.1 + (1 - α₀) * x.2)) := by
  unfold bivNormalHwangPeddadaCorrected; rfl

/-- When `0 ≤ α₀ ≤ 1` (in particular, when `ρ < min {σ₁ / σ₂, σ₂ / σ₁}`), the corrected
Hwang–Peddada estimator coincides pointwise with the restricted MLE `bivNormalRestrictedMle`. -/
theorem bivNormalHwangPeddadaCorrected_eq_restrictedMle {σ₁ σ₂ ρ : ℝ}
    (h0 : 0 ≤ bivNormalAlpha0 σ₁ σ₂ ρ) (h1 : bivNormalAlpha0 σ₁ σ₂ ρ ≤ 1) :
    bivNormalHwangPeddadaCorrected σ₁ σ₂ ρ = bivNormalRestrictedMle σ₁ σ₂ ρ := by
  funext x
  rw [bivNormalHwangPeddadaCorrected_def, bivNormalRestrictedMle_def]
  dsimp only
  have h1m : 0 ≤ 1 - bivNormalAlpha0 σ₁ σ₂ ρ := sub_nonneg.2 h1
  by_cases hx : x.1 ≤ x.2
  · have hle1 : x.1 ≤ bivNormalAlpha0 σ₁ σ₂ ρ * x.1 + (1 - bivNormalAlpha0 σ₁ σ₂ ρ) * x.2 := by
      nlinarith
    have hle2 : bivNormalAlpha0 σ₁ σ₂ ρ * x.1 + (1 - bivNormalAlpha0 σ₁ σ₂ ρ) * x.2 ≤ x.2 := by
      nlinarith
    rw [min_eq_left hle1, max_eq_left hle2, ite_eq_left_iff.2 (fun h ↦ absurd hx h)]
  · have hgt : x.2 < x.1 := not_le.1 hx
    have hge1 : bivNormalAlpha0 σ₁ σ₂ ρ * x.1 + (1 - bivNormalAlpha0 σ₁ σ₂ ρ) * x.2 ≤ x.1 := by
      nlinarith
    have hge2 : x.2 ≤ bivNormalAlpha0 σ₁ σ₂ ρ * x.1 + (1 - bivNormalAlpha0 σ₁ σ₂ ρ) * x.2 := by
      nlinarith
    rw [min_eq_right hge1, max_eq_right hge2, ite_eq_right_iff.2 (fun h ↦ absurd h hx)]

end Example411

end Papers.arxiv_2301_00690
