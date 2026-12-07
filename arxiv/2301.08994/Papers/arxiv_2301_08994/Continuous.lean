module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luai Al-Labadi, Ayman Alzaatreh, Michael
   Evans, "How to Measure Evidence and Its Strength: Bayes Factors or Relative Belief Ratios?",
   arXiv:2301.08994, https://arxiv.org/abs/2301.08994v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import TauCeti.MeasureTheory.Function.Coarea.Integral

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Continuous Evidence Measures, Disintegration, and Savage-Dickey Representations

This module formalizes under standard Lean axioms the first half of Section 2.2 of
`arXiv:2301.08994`: measure differentiation and shrinking-ball density limits, Radon-Nikodym and
density relative belief ratios, atomic agreement, standard Borel conditional prior disintegration,
Savage-Dickey predictive density ratios, and the coarea conditional prior density formula on
smooth level fibers.

The limiting Bayes factor (`Proposition 4`) and point-null mixture priors (`Proposition 5`) are
formalized in `Papers/arxiv_2301_08994/MixturePriors.lean`, which imports this module.

## Main declarations

* `Papers.arxiv_2301_08994.ae_tendsto_measure_div_rnDeriv`,
  `Papers.arxiv_2301_08994.ae_tendsto_closedBall_div_rnDeriv`,
  `Papers.arxiv_2301_08994.tendsto_ball_withDensity_div`: Vitali/Besicovitch measure
  differentiation and shrinking-ball recovery of continuous densities.
* `Papers.arxiv_2301_08994.setRelativeBelief`,
  `Papers.arxiv_2301_08994.pointRelativeBeliefRN`,
  `Papers.arxiv_2301_08994.densityRelativeBelief`,
  `Papers.arxiv_2301_08994.tendsto_ball_relativeBelief_density`,
  `Papers.arxiv_2301_08994.pointRelativeBeliefRN_ae_eq_densityRelativeBelief`,
  `Papers.arxiv_2301_08994.pointRelativeBeliefRN_eq_singleton_ratio`: Radon-Nikodym and density
  relative belief ratios, shrinking-ball limits, a.e. agreement, and atomic agreement.
* `Papers.arxiv_2301_08994.marginalRelativeBeliefRN`,
  `Papers.arxiv_2301_08994.condPriorKernel`,
  `Papers.arxiv_2301_08994.marginalRelativeBeliefRN_ae_eq_condPriorKernel`,
  `Papers.arxiv_2301_08994.densityRelativeBelief_marginal_eq_integral_productCondDensity`,
  `Papers.arxiv_2301_08994.marginalRelativeBeliefRN_eq_cond_fiber`: marginal relative belief
  ratios as conditional prior expectations over nuisance fibers in standard Borel kernel
  disintegration, product-space density, and positive-prior-fiber settings.
* `Papers.arxiv_2301_08994.priorPredictive`,
  `Papers.arxiv_2301_08994.condPriorPredictive`,
  `Papers.arxiv_2301_08994.posteriorMeasure`,
  `Papers.arxiv_2301_08994.savageDickey_ae_condPriorKernel`,
  `Papers.arxiv_2301_08994.savageDickey_cond_fiber`,
  `Papers.arxiv_2301_08994.savageDickey_product_density`: Savage-Dickey representations.
* `Papers.arxiv_2301_08994.coareaJacobianFactor`,
  `Papers.arxiv_2301_08994.coareaMarginalDensity`,
  `Papers.arxiv_2301_08994.coareaCondDensity`,
  `Papers.arxiv_2301_08994.map_withDensity_eq_withDensity_coareaMarginalDensity`,
  `Papers.arxiv_2301_08994.densityRelativeBelief_coareaMarginal_eq_fiber_integral`: coarea
  Jacobian factor $(\det(d\Psi\,d\Psi^*))^{-1/2}$ and Hausdorff fiber integration for
  differentiable submersions between finite-dimensional Euclidean spaces.

## Source correspondence

* Section 2.2 (`main.tex`, lines 270–318, equations `(2)`–`(3)`): shrinking-neighborhood density
  limits, Radon-Nikodym and density relative belief ratios, and atomic agreement.
* Section 2.2 (`main.tex`, lines 320–365, equations `(4)`–`(5)` and Proposition 3): marginal
  relative belief ratios, conditional prior expectations, Savage-Dickey ratio, and coarea
  conditional prior density formula $\pi(\theta \mid \psi) = \pi(\theta) J_\Psi(\theta) /
  \pi_\Psi(\psi)$.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Measure Filter Metric Set ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2301_08994

/-! ### 1. Shrinking-neighborhood density and relative belief ratio limits -/

section ShrinkingNeighborhoods

/-- Along any Vitali family for a locally finite measure $\mu$, the ratio $P_\theta(N) / \mu(N)$
for $P_\theta \ll \mu$ converges $\mu$-a.e. to $\frac{dP_\theta}{d\mu}(x)$. -/
theorem ae_tendsto_measure_div_rnDeriv {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]
    [BorelSpace 𝒳] [SecondCountableTopology 𝒳] {μ P_θ : Measure 𝒳}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure P_θ]
    (v : VitaliFamily μ) (hP : P_θ ≪ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N ↦ P_θ N / μ N) (v.filterAt x) (𝓝 (P_θ.rnDeriv μ x)) :=
  v.ae_tendsto_rnDeriv_of_absolutelyContinuous hP

/-- Real-valued Vitali neighborhood differentiation limit for $P_\theta \ll \mu$. -/
theorem ae_tendsto_measureReal_div_rnDeriv {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]
    [BorelSpace 𝒳] [SecondCountableTopology 𝒳] {μ P_θ : Measure 𝒳}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure P_θ]
    (v : VitaliFamily μ) (hP : P_θ ≪ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N ↦ P_θ.real N / μ.real N) (v.filterAt x)
      (𝓝 (P_θ.rnDeriv μ x).toReal) := by
  filter_upwards [v.ae_tendsto_rnDeriv_of_absolutelyContinuous hP,
    P_θ.rnDeriv_lt_top μ, v.ae_eventually_measure_pos] with x hx hlt hpos
  refine ((ENNReal.tendsto_toReal hlt.ne).comp hx).congr' ?_
  filter_upwards [hpos, v.eventually_measure_lt_top x,
    (P_θ.finiteAt_nhds x).eventually.filter_mono inf_le_left] with N _ _ _
  simp [Function.comp_apply, ENNReal.toReal_div, measureReal_def]

/-- Besicovitch closed-ball differentiation limit on finite-dimensional real normed spaces. -/
theorem ae_tendsto_closedBall_div_rnDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ P_θ : Measure E}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure P_θ] (hP : P_θ ≪ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun δ ↦ P_θ (closedBall x δ) / μ (closedBall x δ))
      (𝓝[>] 0) (𝓝 (P_θ.rnDeriv μ x)) := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_rnDeriv_of_absolutelyContinuous hP]
    with x hx
  exact hx.comp (Besicovitch.tendsto_filterAt μ x)

/-- Small open balls around `x` under a locally finite open-positive measure have strictly
positive finite measure. -/
theorem eventually_ball_measureReal_pos {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    [IsOpenPosMeasure μ] [IsLocallyFiniteMeasure μ] (x : 𝒳) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < μ (ball x δ) ∧ μ (ball x δ) < ∞ := by
  obtain ⟨U, hxU, hU_open, hμU⟩ := Measure.exists_isOpen_measure_lt_top μ x
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
  filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with δ ⟨hδ_pos, hδ_lt⟩
  exact ⟨(isOpen_ball.measure_ne_zero μ (nonempty_ball.mpr hδ_pos)).bot_lt,
    (measure_mono ((ball_subset_ball hδ_lt.le).trans hr₀_sub)).trans_lt hμU⟩

/-- If $P_\theta = \mu.\mathrm{withDensity}(f_\theta)$ has a nonnegative density $f_\theta$
continuous at $x$, then $P_\theta(B(x, \delta)) / \mu(B(x, \delta)) \to f_\theta(x)$ as
$\delta \to 0^+$. -/
theorem tendsto_ball_withDensity_div {𝒳 : Type*} [PseudoMetricSpace 𝒳] [MeasurableSpace 𝒳]
    [OpensMeasurableSpace 𝒳] (μ : Measure 𝒳) [IsOpenPosMeasure μ] [IsLocallyFiniteMeasure μ]
    {f_θ : 𝒳 → ℝ} {x : 𝒳} (hf_nonneg : ∀ y, 0 ≤ f_θ y) (hf_cont : ContinuousAt f_θ x) :
    Tendsto
      (fun δ ↦ (μ.withDensity (fun y ↦ ENNReal.ofReal (f_θ y))).real (ball x δ) /
        μ.real (ball x δ))
      (𝓝[>] 0) (𝓝 (f_θ x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hf_cont (ε / 2) (half_pos hε)
  filter_upwards [eventually_ball_measureReal_pos μ x, Ioo_mem_nhdsGT hr₁_pos]
    with δ ⟨hμ_pos, hμ_lt⟩ ⟨_, hδ_lt⟩
  set B := ball x δ
  set P := μ.withDensity (fun y ↦ ENNReal.ofReal (f_θ y))
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hμB_real_pos : 0 < μ.real B := ENNReal.toReal_pos hμ_pos.ne' hμ_lt.ne
  have h_upper : P B ≤ ENNReal.ofReal (f_θ x + ε / 2) * μ B := by
    rw [withDensity_apply _ hB_meas]
    calc ∫⁻ y in B, ENNReal.ofReal (f_θ y) ∂μ
      _ ≤ ∫⁻ _ in B, ENNReal.ofReal (f_θ x + ε / 2) ∂μ := by
          refine setLIntegral_mono' hB_meas fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
          have hy' := hr₁ ((ball_subset_ball hδ_lt.le) hy)
          rw [Real.dist_eq, abs_lt] at hy'; linarith
      _ = ENNReal.ofReal (f_θ x + ε / 2) * μ B := by rw [setLIntegral_const]
  have h_lower : ENNReal.ofReal (f_θ x - ε / 2) * μ B ≤ P B := by
    rw [withDensity_apply _ hB_meas, ← setLIntegral_const]
    refine setLIntegral_mono' hB_meas fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    have hy' := hr₁ ((ball_subset_ball hδ_lt.le) hy)
    rw [Real.dist_eq, abs_lt] at hy'; linarith
  have h_rhs_lt_top : ENNReal.ofReal (f_θ x + ε / 2) * μ B < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_lt
  have h_PB_lt_top : P B < ∞ := h_upper.trans_lt h_rhs_lt_top
  have h_real_upper : P.real B ≤ (f_θ x + ε / 2) * μ.real B := by
    have h := ENNReal.toReal_mono h_rhs_lt_top.ne h_upper
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hf_nonneg x]),
      ← measureReal_def, ← measureReal_def] at h
  have h_real_lower : (f_θ x - ε / 2) * μ.real B ≤ P.real B := by
    have h := ENNReal.toReal_mono h_PB_lt_top.ne h_lower
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def] at h
    have hmax : f_θ x - ε / 2 ≤ (ENNReal.ofReal (f_θ x - ε / 2)).toReal := by
      rcases le_total 0 (f_θ x - ε / 2) with h0 | h0
      · rw [ENNReal.toReal_ofReal h0]
      · simp [ENNReal.ofReal_of_nonpos h0, h0]
    exact (mul_le_mul_of_nonneg_right hmax hμB_real_pos.le).trans h
  have h_div_upper : P.real B / μ.real B ≤ f_θ x + ε / 2 :=
    (div_le_iff₀ hμB_real_pos).mpr h_real_upper
  have h_div_lower : f_θ x - ε / 2 ≤ P.real B / μ.real B :=
    (le_div_iff₀ hμB_real_pos).mpr h_real_lower
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Event-level relative belief ratio $\Pi(A \mid x) / \Pi(A)$. -/
noncomputable def setRelativeBelief {Θ : Type*} [MeasurableSpace Θ]
    (prior post : Measure Θ) (A : Set Θ) : ℝ :=
  post.real A / prior.real A

theorem setRelativeBelief_def {Θ : Type*} [MeasurableSpace Θ] (prior post : Measure Θ) :
    setRelativeBelief prior post = fun A ↦ post.real A / prior.real A := rfl

@[simp, grind =]
theorem setRelativeBelief_apply {Θ : Type*} [MeasurableSpace Θ]
    (prior post : Measure Θ) (A : Set Θ) :
    setRelativeBelief prior post A = post.real A / prior.real A := rfl

/-- Pointwise Radon-Nikodym relative belief ratio
$\frac{d\,\mathrm{post}}{d\,\mathrm{prior}}(\theta)$. -/
noncomputable def pointRelativeBeliefRN {Θ : Type*} [MeasurableSpace Θ]
    (prior post : Measure Θ) (θ : Θ) : ℝ :=
  (post.rnDeriv prior θ).toReal

theorem pointRelativeBeliefRN_def {Θ : Type*} [MeasurableSpace Θ] (prior post : Measure Θ) :
    pointRelativeBeliefRN prior post = fun θ ↦ (post.rnDeriv prior θ).toReal := rfl

@[simp, grind =]
theorem pointRelativeBeliefRN_apply {Θ : Type*} [MeasurableSpace Θ]
    (prior post : Measure Θ) (θ : Θ) :
    pointRelativeBeliefRN prior post θ = (post.rnDeriv prior θ).toReal := rfl

/-- Density-ratio relative belief ratio $\pi(\theta \mid x) / \pi(\theta)$. -/
noncomputable def densityRelativeBelief {Θ : Type*} (πPrior πPost : Θ → ℝ) (θ : Θ) : ℝ :=
  πPost θ / πPrior θ

theorem densityRelativeBelief_def {Θ : Type*} (πPrior πPost : Θ → ℝ) :
    densityRelativeBelief πPrior πPost = fun θ ↦ πPost θ / πPrior θ := rfl

@[simp, grind =]
theorem densityRelativeBelief_apply {Θ : Type*} (πPrior πPost : Θ → ℝ) (θ : Θ) :
    densityRelativeBelief πPrior πPost θ = πPost θ / πPrior θ := rfl

/-- Vitali-family neighborhood convergence of the relative belief ratio for $\mathrm{post} \ll
\mathrm{prior}$. -/
theorem ae_tendsto_relativeBelief_vitali {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [SecondCountableTopology Θ] {prior post : Measure Θ}
    [IsLocallyFiniteMeasure prior] [IsLocallyFiniteMeasure post]
    (v : VitaliFamily prior) (hpost : post ≪ prior) :
    (∀ᵐ θ ∂prior, Tendsto (fun N ↦ post N / prior N) (v.filterAt θ)
      (𝓝 (post.rnDeriv prior θ))) ∧
    (∀ᵐ θ ∂prior, Tendsto (fun N ↦ post.real N / prior.real N) (v.filterAt θ)
      (𝓝 (pointRelativeBeliefRN prior post θ))) :=
  ⟨ae_tendsto_measure_div_rnDeriv v hpost, ae_tendsto_measureReal_div_rnDeriv v hpost⟩

/-- Shrinking-ball convergence of the relative belief ratio to the density ratio at any point where
both densities are continuous and $\pi_{\mathrm{prior}}(\theta) > 0$. -/
theorem tendsto_ball_relativeBelief_density {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] (υ : Measure Θ) [IsOpenPosMeasure υ] [IsLocallyFiniteMeasure υ]
    {πPrior πPost : Θ → ℝ} {θ : Θ}
    (hPrior_nonneg : ∀ θ', 0 ≤ πPrior θ') (hPost_nonneg : ∀ θ', 0 ≤ πPost θ')
    (hPrior_cont : ContinuousAt πPrior θ) (hPost_cont : ContinuousAt πPost θ)
    (hPrior_pos : 0 < πPrior θ) :
    Tendsto
      (fun δ ↦ (υ.withDensity (fun θ' ↦ ENNReal.ofReal (πPost θ'))).real (ball θ δ) /
        (υ.withDensity (fun θ' ↦ ENNReal.ofReal (πPrior θ'))).real (ball θ δ))
      (𝓝[>] 0) (𝓝 (densityRelativeBelief πPrior πPost θ)) := by
  have h1 := tendsto_ball_withDensity_div υ hPost_nonneg hPost_cont
  have h2 := tendsto_ball_withDensity_div υ hPrior_nonneg hPrior_cont
  refine (h1.div h2 hPrior_pos.ne').congr' ?_
  filter_upwards [eventually_ball_measureReal_pos υ θ] with δ ⟨hυ_pos, hυ_lt⟩
  exact div_div_div_cancel_right₀ (ENNReal.toReal_pos hυ_pos.ne' hυ_lt.ne).ne' _ _

/-- Almost-everywhere agreement of `pointRelativeBeliefRN` and `densityRelativeBelief` when prior
and posterior have measurable nonnegative densities with respect to $\upsilon$. -/
theorem pointRelativeBeliefRN_ae_eq_densityRelativeBelief {Θ : Type*} [MeasurableSpace Θ]
    (υ : Measure Θ) [SigmaFinite υ] {πPrior πPost : Θ → ℝ}
    (hPrior_meas : Measurable πPrior) (hPost_meas : Measurable πPost)
    (hPrior_nonneg : ∀ θ, 0 ≤ πPrior θ) (hPost_nonneg : ∀ θ, 0 ≤ πPost θ) :
    pointRelativeBeliefRN
        (υ.withDensity (fun θ ↦ ENNReal.ofReal (πPrior θ)))
        (υ.withDensity (fun θ ↦ ENNReal.ofReal (πPost θ)))
      =ᵐ[υ.withDensity (fun θ ↦ ENNReal.ofReal (πPrior θ))]
        densityRelativeBelief πPrior πPost := by
  set prior := υ.withDensity (fun θ ↦ ENNReal.ofReal (πPrior θ))
  set post := υ.withDensity (fun θ ↦ ENNReal.ofReal (πPost θ))
  have hpr_ac : prior ≪ υ := withDensity_absolutelyContinuous υ _
  have hpo_ac : post ≪ υ := withDensity_absolutelyContinuous υ _
  have h_div := Measure.rnDeriv_eq_div (μ := post) (ν := prior) (ξ := υ) hpo_ac hpr_ac
  have h_rn_prior : prior.rnDeriv υ =ᵐ[prior] fun θ ↦ ENNReal.ofReal (πPrior θ) :=
    hpr_ac.ae_le (Measure.rnDeriv_withDensity υ (ENNReal.measurable_ofReal.comp hPrior_meas))
  have h_rn_post : post.rnDeriv υ =ᵐ[prior] fun θ ↦ ENNReal.ofReal (πPost θ) :=
    hpr_ac.ae_le (Measure.rnDeriv_withDensity υ (ENNReal.measurable_ofReal.comp hPost_meas))
  filter_upwards [h_div, h_rn_prior, h_rn_post] with θ hθ_div hθ_pr hθ_po
  simp only [pointRelativeBeliefRN_apply, densityRelativeBelief_apply]
  rw [hθ_div, hθ_po, hθ_pr, ENNReal.toReal_div, ENNReal.toReal_ofReal (hPost_nonneg θ),
    ENNReal.toReal_ofReal (hPrior_nonneg θ)]

/-- Atomic agreement: when $\mathrm{prior}(\{\theta\}) > 0$, `pointRelativeBeliefRN prior post θ`
equals $\mathrm{post}(\{\theta\}) / \mathrm{prior}(\{\theta\})$. -/
theorem pointRelativeBeliefRN_eq_singleton_ratio {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (prior post : Measure Θ)
    [SigmaFinite prior] [IsFiniteMeasure post] {θ : Θ} (hpr_pos : 0 < prior.real {θ}) :
    pointRelativeBeliefRN prior post θ = post.real {θ} / prior.real {θ} := by
  have hpr_ne_zero : prior {θ} ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpr_pos
  have h_sing : post.singularPart prior {θ} = 0 := by
    obtain ⟨E, _, h_sing_E, hpr_Ec⟩ := post.mutuallySingular_singularPart prior
    by_cases hθE : θ ∈ E
    · exact measure_mono_null (singleton_subset_iff.mpr hθE) h_sing_E
    · exact False.elim (hpr_ne_zero (measure_mono_null (singleton_subset_iff.mpr hθE) hpr_Ec))
  have h_decomp := congrArg (fun μ : Measure Θ ↦ μ {θ}) (post.haveLebesgueDecomposition_add prior)
  simp only [FunLike.coe_add, Pi.add_apply, h_sing, zero_add,
    withDensity_apply _ (measurableSet_singleton θ), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul] at h_decomp
  have h_real := congrArg ENNReal.toReal h_decomp
  rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def] at h_real
  rw [pointRelativeBeliefRN_apply, eq_div_iff hpr_pos.ne', mul_comm]
  exact h_real.symm

/-- Locally finite measure of shrinking open balls around `x` converges to the singleton measure
`μ {x}` as `δ → 0⁺`. -/
theorem tendsto_measure_ball_singleton {α : Type*} [MetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsLocallyFiniteMeasure μ] (x : α) :
    Tendsto (fun δ ↦ μ (ball x δ)) (𝓝[>] 0) (𝓝 (μ {x})) := by
  obtain ⟨U, hxU, hU_open, hμU⟩ := Measure.exists_isOpen_measure_lt_top μ x
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open x hxU
  have h_inter : (⋂ r > (0 : ℝ), ball x r) = {x} := by
    ext y; simp only [mem_iInter, mem_ball, mem_singleton_iff]
    exact ⟨fun h ↦ dist_le_zero.mp (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ (h r hr).le),
      fun hy r hr ↦ by simpa [hy] using hr⟩
  rw [← h_inter]
  exact tendsto_measure_biInter_gt (fun _ _ ↦ measurableSet_ball.nullMeasurableSet)
    (fun _ _ _ hij ↦ ball_subset_ball hij)
    ⟨r₀, hr₀_pos, ((measure_mono hr₀_sub).trans_lt hμU).ne⟩

/-- Atomic agreement for shrinking balls whenever $\mathrm{prior}(\{\theta\}) > 0$. -/
theorem tendsto_ball_relativeBelief_of_singleton_pos {Θ : Type*} [MetricSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (prior post : Measure Θ)
    [IsFiniteMeasure prior] [IsFiniteMeasure post] {θ : Θ} (hpr_pos : 0 < prior.real {θ}) :
    Tendsto (fun δ ↦ post.real (ball θ δ) / prior.real (ball θ δ))
      (𝓝[>] 0) (𝓝 (post.real {θ} / prior.real {θ})) := by
  have h_post : Tendsto (fun δ ↦ post.real (ball θ δ)) (𝓝[>] 0) (𝓝 (post.real {θ})) :=
    (ENNReal.tendsto_toReal (measure_ne_top post {θ})).comp (tendsto_measure_ball_singleton post θ)
  have h_prior : Tendsto (fun δ ↦ prior.real (ball θ δ)) (𝓝[>] 0) (𝓝 (prior.real {θ})) :=
    (ENNReal.tendsto_toReal (measure_ne_top prior {θ})).comp
      (tendsto_measure_ball_singleton prior θ)
  exact h_post.div h_prior hpr_pos.ne'

/-- Counting-measure density atomic agreement. -/
theorem densityRelativeBelief_count_eq_singleton_ratio {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {πPrior πPost : Θ → ℝ} {θ : Θ}
    (hPrior_pos : 0 < πPrior θ) (hPost_nonneg : 0 ≤ πPost θ) :
    densityRelativeBelief πPrior πPost θ =
      (Measure.count.withDensity (fun z ↦ ENNReal.ofReal (πPost z))).real {θ} /
        (Measure.count.withDensity (fun z ↦ ENNReal.ofReal (πPrior z))).real {θ} := by
  simp [densityRelativeBelief_apply, measureReal_def,
    withDensity_apply _ (measurableSet_singleton θ), Measure.restrict_singleton,
    Measure.count_singleton', ENNReal.toReal_ofReal hPrior_pos.le,
    ENNReal.toReal_ofReal hPost_nonneg]

end ShrinkingNeighborhoods

/-! ### 2. Marginal relative belief ratio, conditional expectation, and Savage-Dickey -/

section MarginalAndSavageDickey

/-- Measure-theoretic marginal relative belief ratio for
$\Psi : \Theta \to \Psi_{\mathrm{Space}}$. -/
noncomputable def marginalRelativeBeliefRN {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [MeasurableSpace ΨSpace]
    (prior post : Measure Θ) (Ψ : Θ → ΨSpace) (ψ : ΨSpace) : ℝ :=
  pointRelativeBeliefRN (prior.map Ψ) (post.map Ψ) ψ

theorem marginalRelativeBeliefRN_def {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [MeasurableSpace ΨSpace] (prior post : Measure Θ) (Ψ : Θ → ΨSpace) :
    marginalRelativeBeliefRN prior post Ψ = pointRelativeBeliefRN (prior.map Ψ) (post.map Ψ) :=
  rfl

@[simp, grind =]
theorem marginalRelativeBeliefRN_apply {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [MeasurableSpace ΨSpace]
    (prior post : Measure Θ) (Ψ : Θ → ΨSpace) (ψ : ΨSpace) :
    marginalRelativeBeliefRN prior post Ψ ψ = ((post.map Ψ).rnDeriv (prior.map Ψ) ψ).toReal :=
  rfl

/-- Conditional prior kernel $\Pi(\cdot \mid \psi)$ disintegrating the graph measure
$\mathrm{prior} \circ (\theta \mapsto (\Psi(\theta), \theta))^{-1}$ on a standard Borel space. -/
noncomputable def condPriorKernel {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace ΨSpace]
    (prior : Measure Θ) [IsFiniteMeasure prior] (Ψ : Θ → ΨSpace) : Kernel ΨSpace Θ :=
  (prior.map (fun θ ↦ (Ψ θ, θ))).condKernel

theorem condPriorKernel_def {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace ΨSpace]
    (prior : Measure Θ) [IsFiniteMeasure prior] (Ψ : Θ → ΨSpace) :
    condPriorKernel prior Ψ = (prior.map (fun θ ↦ (Ψ θ, θ))).condKernel := rfl

instance instIsMarkovKernelCondPriorKernel {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace ΨSpace]
    (prior : Measure Θ) [IsFiniteMeasure prior] (Ψ : Θ → ΨSpace) :
    IsMarkovKernel (condPriorKernel prior Ψ) := by
  rw [condPriorKernel_def]; infer_instance

/-- The first marginal of the graph pushforward of `prior` is `prior.map Ψ`. -/
theorem fst_map_graph {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [MeasurableSpace ΨSpace]
    (prior : Measure Θ) {Ψ : Θ → ΨSpace} (hΨ : Measurable Ψ) :
    (prior.map (fun θ ↦ (Ψ θ, θ))).fst = prior.map Ψ := by
  have hm : Measurable fun θ ↦ (Ψ θ, θ) := hΨ.prodMk measurable_id
  rw [Measure.fst, Measure.map_map measurable_fst hm]
  rfl

/-- Disintegration identity for `condPriorKernel`. -/
theorem compProd_map_condPriorKernel {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace ΨSpace]
    (prior : Measure Θ) [IsFiniteMeasure prior] {Ψ : Θ → ΨSpace} (hΨ : Measurable Ψ) :
    (prior.map Ψ) ⊗ₘ condPriorKernel prior Ψ = prior.map (fun θ ↦ (Ψ θ, θ)) := by
  rw [← fst_map_graph prior hΨ, condPriorKernel_def]
  exact (prior.map (fun θ ↦ (Ψ θ, θ))).disintegrate _

/-- Any `prior`-a.e. property holds a.e. under `(prior.map Ψ)`-a.e. conditional prior fibers. -/
theorem ae_condPriorKernel_of_ae {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace ΨSpace]
    (prior : Measure Θ) [IsFiniteMeasure prior] {Ψ : Θ → ΨSpace} (hΨ : Measurable Ψ)
    {p : Θ → Prop} (hp : ∀ᵐ θ ∂prior, p θ) :
    ∀ᵐ ψ ∂(prior.map Ψ), ∀ᵐ θ ∂(condPriorKernel prior Ψ ψ), p θ := by
  have hm : Measurable fun θ ↦ (Ψ θ, θ) := hΨ.prodMk measurable_id
  have _ : IsFiniteMeasure (prior.map Ψ) := Measure.isFiniteMeasure_map prior Ψ
  let E_bad : Set Θ := toMeasurable prior {θ | ¬ p θ}
  have hE_meas : MeasurableSet E_bad := measurableSet_toMeasurable _ _
  have hρ_ae : ∀ᵐ q : ΨSpace × Θ ∂(prior.map Ψ ⊗ₘ condPriorKernel prior Ψ), q.2 ∉ E_bad := by
    rw [compProd_map_condPriorKernel prior hΨ, ae_iff]
    have hpre_eq : {a : ΨSpace × Θ | ¬ a.2 ∉ E_bad} = Set.univ ×ˢ E_bad := by
      ext ⟨_, _⟩; simp
    rw [hpre_eq, Measure.map_apply hm (MeasurableSet.univ.prod hE_meas)]
    have hpre : (fun θ ↦ (Ψ θ, θ)) ⁻¹' (Set.univ ×ˢ E_bad) = E_bad := by ext θ; simp
    rw [hpre, measure_toMeasurable]
    exact ae_iff.mp hp
  filter_upwards [Measure.ae_ae_of_ae_compProd hρ_ae] with ψ hψ
  filter_upwards [hψ] with θ hθ
  by_contra hnp
  exact hθ (subset_toMeasurable prior {θ | ¬ p θ} hnp)

/-- For $\Psi_{\mathrm{Space}}$ with a measurable diagonal, `condPriorKernel prior Ψ ψ` concentrates
mass $1$ on $\Psi^{-1}(\{\psi\})$ for $(\mathrm{prior} \circ \Psi^{-1})$-a.e. $\psi$. -/
theorem ae_condPriorKernel_fiber_eq_one {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace ΨSpace] [MeasurableEq ΨSpace]
    (prior : Measure Θ) [IsFiniteMeasure prior] {Ψ : Θ → ΨSpace} (hΨ : Measurable Ψ) :
    ∀ᵐ ψ ∂(prior.map Ψ), condPriorKernel prior Ψ ψ (Ψ ⁻¹' {ψ}) = 1 := by
  have hm : Measurable fun θ ↦ (Ψ θ, θ) := hΨ.prodMk measurable_id
  have _ : IsFiniteMeasure (prior.map Ψ) := Measure.isFiniteMeasure_map prior Ψ
  have hdiag : MeasurableSet {q : ΨSpace × Θ | q.1 ≠ Ψ q.2} :=
    (measurable_fst.prodMk (hΨ.comp measurable_snd)) measurableSet_diagonal.compl
  have hρ_ae : ∀ᵐ q : ΨSpace × Θ ∂(prior.map Ψ ⊗ₘ condPriorKernel prior Ψ), q.1 = Ψ q.2 := by
    rw [compProd_map_condPriorKernel prior hΨ, ae_iff]
    have hpre_eq : {a : ΨSpace × Θ | ¬ a.1 = Ψ a.2} = {q : ΨSpace × Θ | q.1 ≠ Ψ q.2} := rfl
    rw [hpre_eq, Measure.map_apply hm hdiag]
    have hempty : (fun θ ↦ (Ψ θ, θ)) ⁻¹' {q : ΨSpace × Θ | q.1 ≠ Ψ q.2} = ∅ := by ext θ; simp
    simp [hempty]
  filter_upwards [Measure.ae_ae_of_ae_compProd hρ_ae] with ψ hψ
  have hsing : MeasurableSet ({ψ} : Set ΨSpace) := by
    have : ({ψ} : Set ΨSpace) = (fun y ↦ (y, ψ)) ⁻¹' diagonal ΨSpace := by ext y; simp
    rw [this]; exact (measurable_id.prodMk measurable_const) measurableSet_diagonal
  refine (prob_compl_eq_zero_iff (hsing.preimage hΨ)).mp ?_
  have h_compl : ((condPriorKernel prior Ψ) ψ) {θ | ¬ ψ = Ψ θ} = 0 := ae_iff.mp hψ
  convert h_compl using 2
  ext θ; simp [eq_comm]

/-- Conditional expectation representation of the marginal relative belief ratio for a posterior
with integrable nonnegative density `rb` with respect to `prior`. -/
theorem marginalRelativeBeliefRN_withDensity_ae_eq_condPriorKernel {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace ΨSpace]
    (prior : Measure Θ) [IsFiniteMeasure prior] {Ψ : Θ → ΨSpace} (hΨ : Measurable Ψ)
    {rb : Θ → ℝ} (hrb_nonneg : 0 ≤ᵐ[prior] rb) (hrb_int : Integrable rb prior) :
    ∀ᵐ ψ ∂(prior.map Ψ),
      marginalRelativeBeliefRN prior
        (prior.withDensity (fun θ ↦ ENNReal.ofReal (rb θ))) Ψ ψ =
        ∫ θ, rb θ ∂(condPriorKernel prior Ψ ψ) := by
  have hm : Measurable fun θ ↦ (Ψ θ, θ) := hΨ.prodMk measurable_id
  let rb₀ : Θ → ℝ := hrb_int.aemeasurable.mk rb
  have hrb₀_meas : Measurable rb₀ := hrb_int.aemeasurable.measurable_mk
  have hrb_eq : rb =ᵐ[prior] rb₀ := hrb_int.aemeasurable.ae_eq_mk
  have hwd_eq :
      prior.withDensity (fun θ ↦ ENNReal.ofReal (rb θ)) =
        prior.withDensity (fun θ ↦ ENNReal.ofReal (rb₀ θ)) :=
    withDensity_congr_ae (hrb_eq.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  let ρ : Measure (ΨSpace × Θ) := prior.map (fun θ ↦ (Ψ θ, θ))
  have hρ_fst : ρ.fst = prior.map Ψ := fst_map_graph prior hΨ
  let G : ΨSpace × Θ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (rb₀ p.2)
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp (hrb₀_meas.comp measurable_snd)
  let H : ΨSpace → ℝ≥0∞ := fun ψ ↦ ∫⁻ θ, ENNReal.ofReal (rb₀ θ) ∂(condPriorKernel prior Ψ ψ)
  have hH_meas : Measurable H := hG_meas.lintegral_kernel_prod_right
  have hmap_eq :
      (prior.withDensity (fun θ ↦ ENNReal.ofReal (rb₀ θ))).map Ψ =
        (prior.map Ψ).withDensity H := by
    ext S hS
    rw [Measure.map_apply hΨ hS, withDensity_apply _ (hS.preimage hΨ), withDensity_apply _ hS]
    have h1 : ∫⁻ θ in Ψ ⁻¹' S, ENNReal.ofReal (rb₀ θ) ∂prior = ∫⁻ p in S ×ˢ Set.univ, G p ∂ρ := by
      have hmap := setLIntegral_map (μ := prior) (s := S ×ˢ (Set.univ : Set Θ))
        (hS.prod MeasurableSet.univ) hG_meas hm
      have hpre : (fun θ ↦ (Ψ θ, θ)) ⁻¹' (S ×ˢ (Set.univ : Set Θ)) = Ψ ⁻¹' S := by ext θ; simp
      simpa [ρ, G, hpre] using hmap.symm
    rw [h1, ← Measure.setLIntegral_condKernel_univ_right hG_meas hS, hρ_fst]
    rfl
  have hrn :
      ((prior.withDensity (fun θ ↦ ENNReal.ofReal (rb₀ θ))).map Ψ).rnDeriv (prior.map Ψ)
        =ᵐ[prior.map Ψ] H := by
    rw [hmap_eq]; exact Measure.rnDeriv_withDensity (prior.map Ψ) hH_meas
  have hg₀_int : Integrable (rb₀ ∘ Prod.snd) ρ := by
    refine (integrable_map_measure (hrb₀_meas.comp measurable_snd).aestronglyMeasurable
      hm.aemeasurable).mpr ?_
    simpa [Function.comp_def] using hrb_int.congr hrb_eq
  have hae_int₀ : ∀ᵐ ψ ∂(prior.map Ψ), Integrable rb₀ (condPriorKernel prior Ψ ψ) := by
    rw [← hρ_fst]; exact hg₀_int.condKernel_ae
  have hrb₀_nn : 0 ≤ᵐ[prior] rb₀ := by
    filter_upwards [hrb_nonneg, hrb_eq] with θ h0 heq; rwa [← heq]
  filter_upwards [hrn, hae_int₀, ae_condPriorKernel_of_ae prior hΨ hrb_eq,
    ae_condPriorKernel_of_ae prior hΨ hrb₀_nn] with ψ hψ_rn hψ_int₀ hψ_eq hψ_nn₀
  rw [marginalRelativeBeliefRN_apply, hwd_eq, hψ_rn, integral_congr_ae hψ_eq,
    integral_eq_lintegral_of_nonneg_ae hψ_nn₀ hψ_int₀.1]

/-- Conditional expectation representation of the marginal relative belief ratio for any finite
prior and absolutely continuous finite posterior $\mathrm{post} \ll \mathrm{prior}$. -/
theorem marginalRelativeBeliefRN_ae_eq_condPriorKernel {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace ΨSpace]
    (prior post : Measure Θ) [IsFiniteMeasure prior] [IsFiniteMeasure post]
    (hpost : post ≪ prior) {Ψ : Θ → ΨSpace} (hΨ : Measurable Ψ) :
    ∀ᵐ ψ ∂(prior.map Ψ),
      marginalRelativeBeliefRN prior post Ψ ψ =
        ∫ θ, pointRelativeBeliefRN prior post θ ∂(condPriorKernel prior Ψ ψ) := by
  have h_int : Integrable (pointRelativeBeliefRN prior post) prior := by
    rw [← integrableOn_univ]
    exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top post Set.univ)
  have h_nn : 0 ≤ᵐ[prior] pointRelativeBeliefRN prior post :=
    Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have h_wd :
      prior.withDensity (fun θ ↦ ENNReal.ofReal (pointRelativeBeliefRN prior post θ)) = post := by
    have h_ae : (fun θ ↦ ENNReal.ofReal (pointRelativeBeliefRN prior post θ)) =ᵐ[prior]
        post.rnDeriv prior := by
      filter_upwards [post.rnDeriv_lt_top prior] with θ hlt
      exact ENNReal.ofReal_toReal hlt.ne
    rw [withDensity_congr_ae h_ae]
    exact Measure.withDensity_rnDeriv_eq post prior hpost
  have h := marginalRelativeBeliefRN_withDensity_ae_eq_condPriorKernel prior hΨ h_nn h_int
  rwa [h_wd] at h

/-- Marginal density $\pi_\Psi(\psi) = \int \pi(\psi, \eta)\, d\upsilon_H(\eta)$ on
$\Psi_{\mathrm{Space}} \times H$. -/
noncomputable def marginalDensity {ΨSpace Η : Type*} [MeasurableSpace Η]
    (υ_Η : Measure Η) (π : ΨSpace × Η → ℝ) (ψ : ΨSpace) : ℝ :=
  ∫ η, π (ψ, η) ∂υ_Η

theorem marginalDensity_def {ΨSpace Η : Type*} [MeasurableSpace Η]
    (υ_Η : Measure Η) (π : ΨSpace × Η → ℝ) :
    marginalDensity υ_Η π = fun ψ ↦ ∫ η, π (ψ, η) ∂υ_Η := rfl

@[simp, grind =]
theorem marginalDensity_apply {ΨSpace Η : Type*} [MeasurableSpace Η]
    (υ_Η : Measure Η) (π : ΨSpace × Η → ℝ) (ψ : ΨSpace) :
    marginalDensity υ_Η π ψ = ∫ η, π (ψ, η) ∂υ_Η := rfl

/-- Conditional nuisance density $\pi(\eta \mid \psi) = \pi(\psi, \eta) / \pi_\Psi(\psi)$. -/
noncomputable def productCondDensity {ΨSpace Η : Type*} [MeasurableSpace Η]
    (υ_Η : Measure Η) (π : ΨSpace × Η → ℝ) (ψ : ΨSpace) (η : Η) : ℝ :=
  π (ψ, η) / marginalDensity υ_Η π ψ

theorem productCondDensity_def {ΨSpace Η : Type*} [MeasurableSpace Η]
    (υ_Η : Measure Η) (π : ΨSpace × Η → ℝ) :
    productCondDensity υ_Η π = fun ψ η ↦ π (ψ, η) / marginalDensity υ_Η π ψ := rfl

@[simp, grind =]
theorem productCondDensity_apply {ΨSpace Η : Type*} [MeasurableSpace Η]
    (υ_Η : Measure Η) (π : ΨSpace × Η → ℝ) (ψ : ΨSpace) (η : Η) :
    productCondDensity υ_Η π ψ η = π (ψ, η) / marginalDensity υ_Η π ψ := rfl

/-- Whenever $\pi_\Psi(\psi) > 0$, `productCondDensity υ_Η π ψ` integrates to $1$. -/
theorem integral_productCondDensity_eq_one {ΨSpace Η : Type*} [MeasurableSpace Η]
    (υ_Η : Measure Η) {π : ΨSpace × Η → ℝ} {ψ : ΨSpace}
    (h_pos : 0 < marginalDensity υ_Η π ψ) :
    ∫ η, productCondDensity υ_Η π ψ η ∂υ_Η = 1 := by
  simp only [productCondDensity_apply]
  rw [integral_div, ← marginalDensity_apply, div_self h_pos.ne']

/-- Pushing forward a joint integrable nonnegative density on $\Psi_{\mathrm{Space}} \times H$ along
first coordinate projection yields the measure with density `marginalDensity`. -/
theorem map_fst_withDensity_eq_withDensity_marginalDensity {ΨSpace Η : Type*}
    [MeasurableSpace ΨSpace] [MeasurableSpace Η]
    (υ_Ψ : Measure ΨSpace) (υ_Η : Measure Η) [SigmaFinite υ_Ψ] [SigmaFinite υ_Η]
    {π : ΨSpace × Η → ℝ} (hπ_nonneg : ∀ p, 0 ≤ π p) (hπ_int : Integrable π (υ_Ψ.prod υ_Η)) :
    ((υ_Ψ.prod υ_Η).withDensity (fun p ↦ ENNReal.ofReal (π p))).map Prod.fst =
      υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (marginalDensity υ_Η π ψ)) := by
  let π₀ := hπ_int.aemeasurable.mk π
  have hπ₀_meas : Measurable π₀ := hπ_int.aemeasurable.measurable_mk
  have hπ_eq : π =ᵐ[υ_Ψ.prod υ_Η] π₀ := hπ_int.aemeasurable.ae_eq_mk
  have hπ₀_int : Integrable π₀ (υ_Ψ.prod υ_Η) := hπ_int.congr hπ_eq
  ext S hS
  rw [Measure.map_apply measurable_fst hS,
    withDensity_congr_ae (hπ_eq.mono fun _ h ↦ congrArg ENNReal.ofReal h),
    withDensity_apply _ (hS.preimage measurable_fst), withDensity_apply _ hS]
  have hpre : Prod.fst ⁻¹' S = S ×ˢ (Set.univ : Set Η) := by ext p; simp
  have hprod := setLIntegral_prod (μ := υ_Ψ) (ν := υ_Η) (s := S) (t := Set.univ)
    (fun p ↦ ENNReal.ofReal (π₀ p)) (ENNReal.measurable_ofReal.comp hπ₀_meas).aemeasurable
  rw [hpre, hprod]
  simp only [Measure.restrict_univ]
  refine setLIntegral_congr_fun_ae hS ?_
  filter_upwards [Measure.ae_ae_eq_curry_of_prod hπ_eq, hπ₀_int.prod_right_ae]
    with ψ hψ_eq hψ_int _
  have hψ_nn : 0 ≤ᵐ[υ_Η] fun η ↦ π₀ (ψ, η) := by
    filter_upwards [hψ_eq] with η hη
    have hη' : π (ψ, η) = π₀ (ψ, η) := hη
    rw [← hη']; exact hπ_nonneg (ψ, η)
  have h_int_eq : ∫ η, π (ψ, η) ∂υ_Η = ∫ η, π₀ (ψ, η) ∂υ_Η := integral_congr_ae hψ_eq
  rw [marginalDensity_apply, h_int_eq, integral_eq_lintegral_of_nonneg_ae hψ_nn hψ_int.1,
    ENNReal.ofReal_toReal hψ_int.lintegral_lt_top.ne]

/-- Product-space conditional expectation representation of the marginal relative belief ratio. -/
theorem densityRelativeBelief_marginal_eq_integral_productCondDensity {ΨSpace Η : Type*}
    [MeasurableSpace Η] (υ_Η : Measure Η) {πPrior πPost : ΨSpace × Η → ℝ} {ψ : ΨSpace}
    (h_marg_pos : 0 < marginalDensity υ_Η πPrior ψ)
    (h_ac_fiber : ∀ η, πPrior (ψ, η) = 0 → πPost (ψ, η) = 0) :
    ∫ η, productCondDensity υ_Η πPrior ψ η ∂υ_Η = 1 ∧
      densityRelativeBelief (marginalDensity υ_Η πPrior) (marginalDensity υ_Η πPost) ψ =
        ∫ η, densityRelativeBelief πPrior πPost (ψ, η) *
          productCondDensity υ_Η πPrior ψ η ∂υ_Η := by
  refine ⟨integral_productCondDensity_eq_one υ_Η h_marg_pos, ?_⟩
  have h_point : ∀ η,
      densityRelativeBelief πPrior πPost (ψ, η) * productCondDensity υ_Η πPrior ψ η =
        πPost (ψ, η) / marginalDensity υ_Η πPrior ψ := by
    intro η
    simp only [densityRelativeBelief_apply, productCondDensity_apply]
    by_cases h0 : πPrior (ψ, η) = 0
    · simp [h0, h_ac_fiber η h0]
    · exact div_mul_div_cancel₀ h0
  simp_rw [h_point]; rw [integral_div]; rfl

/-- Positive-prior-fiber conditional expectation formula for `marginalRelativeBeliefRN`. -/
theorem marginalRelativeBeliefRN_eq_cond_fiber {Θ ΨSpace : Type*}
    [MeasurableSpace Θ] [MeasurableSpace ΨSpace] [MeasurableSingletonClass ΨSpace]
    (prior post : Measure Θ) [IsFiniteMeasure prior] [IsFiniteMeasure post]
    (hpost : post ≪ prior) {Ψ : Θ → ΨSpace} (hΨ : Measurable Ψ)
    {ψ : ΨSpace} (hpr_fiber : 0 < prior.real (Ψ ⁻¹' {ψ})) :
    marginalRelativeBeliefRN prior post Ψ ψ =
      ∫ θ, pointRelativeBeliefRN prior post θ ∂(prior[|Ψ ⁻¹' {ψ}]) := by
  have hmap_pos : 0 < (prior.map Ψ).real {ψ} := by
    rwa [map_measureReal_apply hΨ (measurableSet_singleton ψ)]
  rw [marginalRelativeBeliefRN_def,
    pointRelativeBeliefRN_eq_singleton_ratio (prior.map Ψ) (post.map Ψ) hmap_pos,
    map_measureReal_apply hΨ (measurableSet_singleton ψ),
    map_measureReal_apply hΨ (measurableSet_singleton ψ),
    ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, pointRelativeBeliefRN_def,
    Measure.setIntegral_toReal_rnDeriv hpost (Ψ ⁻¹' {ψ}), ENNReal.toReal_inv, ← measureReal_def,
    inv_mul_eq_div]

/-- Unconditional prior predictive density $m(x) = \int_\Theta f_\theta(x)\, d\Pi(\theta)$. -/
noncomputable def priorPredictive {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  ∫ θ, f θ x ∂prior

theorem priorPredictive_def {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (f : Θ → 𝒳 → ℝ) :
    priorPredictive prior f = fun x ↦ ∫ θ, f θ x ∂prior := rfl

@[simp, grind =]
theorem priorPredictive_apply {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    priorPredictive prior f x = ∫ θ, f θ x ∂prior := rfl

/-- Conditional prior predictive density $m(x \mid \psi) = \int_\Theta f_\theta(x)\,
d\Pi_\psi(\theta)$. -/
noncomputable def condPriorPredictive {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    (priorCond : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  ∫ θ, f θ x ∂priorCond

theorem condPriorPredictive_def {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    (priorCond : Measure Θ) (f : Θ → 𝒳 → ℝ) :
    condPriorPredictive priorCond f = fun x ↦ ∫ θ, f θ x ∂priorCond := rfl

@[simp, grind =]
theorem condPriorPredictive_apply {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    (priorCond : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    condPriorPredictive priorCond f x = ∫ θ, f θ x ∂priorCond := rfl

/-- Bayesian posterior measure $\Pi(\cdot \mid x)$ with density $f_\theta(x) / m(x)$ with respect
to `prior`. -/
noncomputable def posteriorMeasure {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) : Measure Θ :=
  prior.withDensity (fun θ ↦ ENNReal.ofReal (f θ x / priorPredictive prior f x))

theorem posteriorMeasure_def {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    posteriorMeasure prior f x =
      prior.withDensity (fun θ ↦ ENNReal.ofReal (f θ x / priorPredictive prior f x)) := rfl

theorem posteriorMeasure_absolutelyContinuous {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    posteriorMeasure prior f x ≪ prior :=
  withDensity_absolutelyContinuous prior _

theorem isProbabilityMeasure_posteriorMeasure {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) {f : Θ → 𝒳 → ℝ} {x : 𝒳}
    (hf_nonneg : 0 ≤ᵐ[prior] fun θ ↦ f θ x) (hf_int : Integrable (fun θ ↦ f θ x) prior)
    (hm_pos : 0 < priorPredictive prior f x) :
    IsProbabilityMeasure (posteriorMeasure prior f x) where
  measure_univ := by
    rw [posteriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h_div_nn : 0 ≤ᵐ[prior] fun θ ↦ f θ x / priorPredictive prior f x :=
      hf_nonneg.mono fun θ hθ ↦ div_nonneg hθ hm_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int.div_const _) h_div_nn,
      integral_div, ← priorPredictive_apply, div_self hm_pos.ne', ENNReal.ofReal_one]

/-- Savage-Dickey ratio via standard Borel kernel disintegration. -/
theorem savageDickey_ae_condPriorKernel {Θ ΨSpace 𝒳 : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace ΨSpace]
    (prior : Measure Θ) [IsFiniteMeasure prior] {Ψ : Θ → ΨSpace} (hΨ : Measurable Ψ)
    {f : Θ → 𝒳 → ℝ} {x : 𝒳}
    (hf_nonneg : 0 ≤ᵐ[prior] fun θ ↦ f θ x) (hf_int : Integrable (fun θ ↦ f θ x) prior) :
    ∀ᵐ ψ ∂(prior.map Ψ),
      marginalRelativeBeliefRN prior (posteriorMeasure prior f x) Ψ ψ =
        condPriorPredictive (condPriorKernel prior Ψ ψ) f x / priorPredictive prior f x := by
  have hrb_nn : 0 ≤ᵐ[prior] fun θ ↦ f θ x / priorPredictive prior f x :=
    hf_nonneg.mono fun θ hθ ↦ div_nonneg hθ (integral_nonneg_of_ae hf_nonneg)
  filter_upwards [marginalRelativeBeliefRN_withDensity_ae_eq_condPriorKernel prior hΨ hrb_nn
    (hf_int.div_const _)] with ψ hψ
  rw [posteriorMeasure_def, hψ, integral_div, condPriorPredictive_apply]

/-- Savage-Dickey ratio on a fiber of positive prior probability. -/
theorem savageDickey_cond_fiber {Θ ΨSpace 𝒳 : Type*}
    [MeasurableSpace Θ] [MeasurableSpace ΨSpace] [MeasurableSingletonClass ΨSpace]
    (prior : Measure Θ) [IsFiniteMeasure prior] {Ψ : Θ → ΨSpace} (hΨ : Measurable Ψ)
    {f : Θ → 𝒳 → ℝ} {x : 𝒳}
    (hf_nonneg : 0 ≤ᵐ[prior] fun θ ↦ f θ x) (hf_int : Integrable (fun θ ↦ f θ x) prior)
    (hm_pos : 0 < priorPredictive prior f x) {ψ : ΨSpace}
    (hpr_fiber : 0 < prior.real (Ψ ⁻¹' {ψ})) :
    marginalRelativeBeliefRN prior (posteriorMeasure prior f x) Ψ ψ =
      condPriorPredictive (prior[|Ψ ⁻¹' {ψ}]) f x / priorPredictive prior f x := by
  have _ := isProbabilityMeasure_posteriorMeasure prior hf_nonneg hf_int hm_pos
  have h_rn :
      pointRelativeBeliefRN prior (posteriorMeasure prior f x) =ᵐ[prior]
        fun θ ↦ f θ x / priorPredictive prior f x := by
    let f₀ := hf_int.aemeasurable.mk (fun θ ↦ f θ x)
    have hf₀_meas : Measurable f₀ := hf_int.aemeasurable.measurable_mk
    have hf_eq : (fun θ ↦ f θ x) =ᵐ[prior] f₀ := hf_int.aemeasurable.ae_eq_mk
    have hwd : posteriorMeasure prior f x =
        prior.withDensity (fun θ ↦ ENNReal.ofReal (f₀ θ / priorPredictive prior f x)) := by
      rw [posteriorMeasure_def]
      exact withDensity_congr_ae (hf_eq.mono fun θ hθ ↦ by simp [hθ])
    have hrn := Measure.rnDeriv_withDensity prior
      (ENNReal.measurable_ofReal.comp (hf₀_meas.div_const (priorPredictive prior f x)))
    filter_upwards [hrn, hf_eq, hf_nonneg] with θ hθ_rn hθ_eq hθ_nn
    have hθ_rn' :
        (prior.withDensity fun θ ↦ ENNReal.ofReal (f₀ θ / priorPredictive prior f x)).rnDeriv
          prior θ = ENNReal.ofReal (f₀ θ / priorPredictive prior f x) := hθ_rn
    rw [pointRelativeBeliefRN_apply, hwd, hθ_rn', ← hθ_eq,
      ENNReal.toReal_ofReal (div_nonneg hθ_nn hm_pos.le)]
  rw [marginalRelativeBeliefRN_eq_cond_fiber prior (posteriorMeasure prior f x)
      (posteriorMeasure_absolutelyContinuous prior f x) hΨ hpr_fiber,
    integral_congr_ae (ProbabilityTheory.cond_absolutelyContinuous.ae_le h_rn),
    integral_div, condPriorPredictive_apply]

/-- Savage-Dickey ratio in the product nuisance density setting $\Theta = \Psi_{\mathrm{Space}}
\times H$. -/
theorem savageDickey_product_density {ΨSpace Η 𝒳 : Type*} [MeasurableSpace Η]
    (υ_Η : Measure Η) {πPrior : ΨSpace × Η → ℝ} {f : (ΨSpace × Η) → 𝒳 → ℝ}
    {x : 𝒳} {m_x : ℝ} {ψ : ΨSpace}
    (hm_pos : 0 < m_x) (h_marg_pos : 0 < marginalDensity υ_Η πPrior ψ) :
    densityRelativeBelief (marginalDensity υ_Η πPrior)
        (marginalDensity υ_Η (fun p ↦ πPrior p * f p x / m_x)) ψ =
      (∫ η, f (ψ, η) x * productCondDensity υ_Η πPrior ψ η ∂υ_Η) / m_x := by
  rw [(densityRelativeBelief_marginal_eq_integral_productCondDensity υ_Η h_marg_pos
      (fun η h0 ↦ by simp [h0])).2, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  simp only [densityRelativeBelief_apply, productCondDensity_apply]
  by_cases h0 : πPrior (ψ, η) = 0
  · simp [h0]
  · field_simp [h0, hm_pos.ne', h_marg_pos.ne']

end MarginalAndSavageDickey

/-! ### 3. Coarea Jacobian factor and conditional prior density on level fibers -/

section CoareaConditionalPrior

/-- Coarea Jacobian factor $J_\Psi(\theta) = (\det(d\Psi(\theta) \circ d\Psi(\theta)^*))^{-1/2}$.
-/
noncomputable def coareaJacobianFactor {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (dΨ : E →L[ℝ] F) : ℝ :=
  (LinearMap.det (dΨ.toLinearMap ∘ₗ dΨ.toLinearMap.adjoint)) ^ (-(1 / 2 : ℝ))

theorem coareaJacobianFactor_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (dΨ : E →L[ℝ] F) :
    coareaJacobianFactor dΨ =
      (LinearMap.det (dΨ.toLinearMap ∘ₗ dΨ.toLinearMap.adjoint)) ^ (-(1 / 2 : ℝ)) := rfl

/-- Matrix determinant formula for `coareaJacobianFactor` in orthonormal bases. -/
theorem coareaJacobianFactor_eq_matrix_det {E F ιE ιF : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Fintype ιE] [DecidableEq ιE] [Fintype ιF] [DecidableEq ιF]
    (bE : OrthonormalBasis ιE ℝ E) (bF : OrthonormalBasis ιF ℝ F) (dΨ : E →L[ℝ] F) :
    coareaJacobianFactor dΨ =
      ((dΨ.toLinearMap.toMatrix bE.toBasis bF.toBasis) *
        (dΨ.toLinearMap.toMatrix bE.toBasis bF.toBasis).transpose).det ^ (-(1 / 2 : ℝ)) := by
  have h_det := LinearMap.det_toMatrix bF.toBasis (dΨ.toLinearMap ∘ₗ dΨ.toLinearMap.adjoint)
  have h_comp := LinearMap.toMatrix_comp bF.toBasis bE.toBasis bF.toBasis
    dΨ.toLinearMap dΨ.toLinearMap.adjoint
  have h_adj : dΨ.toLinearMap.adjoint.toMatrix bF.toBasis bE.toBasis =
      (dΨ.toLinearMap.toMatrix bE.toBasis bF.toBasis).transpose := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      LinearMap.toMatrix_adjoint bE bF dΨ.toLinearMap
  rw [coareaJacobianFactor_def, ← h_det, h_comp, h_adj]

/-- `coareaJacobianFactor dΨ` equals $(d\Psi^*.\mathrm{normDet})^{-1}$. -/
theorem coareaJacobianFactor_eq_inv_normDet_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (dΨ : E →L[ℝ] F) :
    coareaJacobianFactor dΨ = (dΨ.toLinearMap.adjoint.normDet)⁻¹ := by
  have hsq : dΨ.toLinearMap.adjoint.normDet ^ 2 =
      LinearMap.det (dΨ.toLinearMap ∘ₗ dΨ.toLinearMap.adjoint) := by
    simpa [LinearMap.adjoint_adjoint] using dΨ.toLinearMap.adjoint.normDet_sq
  rw [coareaJacobianFactor_def, ← hsq,
    show (dΨ.toLinearMap.adjoint.normDet ^ 2 : ℝ) =
      dΨ.toLinearMap.adjoint.normDet ^ (2 : ℝ) by norm_cast,
    ← Real.rpow_mul dΨ.toLinearMap.adjoint.normDet_nonneg]
  norm_num
  exact Real.rpow_neg_one dΨ.toLinearMap.adjoint.normDet

/-- For surjective $d\Psi$, `coareaJacobianFactor dΨ > 0` and cancels `(dΨ.adjoint).normDet`. -/
theorem coareaJacobianFactor_pos_of_surjective {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {dΨ : E →L[ℝ] F} (h_surj : Function.Surjective dΨ) :
    0 < coareaJacobianFactor dΨ ∧
      dΨ.toLinearMap.adjoint.normDet * coareaJacobianFactor dΨ = 1 := by
  have hpos : 0 < dΨ.toLinearMap.adjoint.normDet := LinearMap.normDet_adjoint_pos_iff.mpr h_surj
  rw [coareaJacobianFactor_eq_inv_normDet_adjoint]
  exact ⟨inv_pos.mpr hpos, mul_inv_cancel₀ hpos.ne'⟩

@[simp]
theorem coareaJacobianFactor_of_subsingleton {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Subsingleton F]
    (dΨ : E →L[ℝ] F) :
    coareaJacobianFactor dΨ = 1 := by
  rw [coareaJacobianFactor_eq_inv_normDet_adjoint, LinearMap.normDet_of_subsingleton, inv_one]

theorem coareaJacobianFactor_orthogonalProjection {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Submodule ℝ E) :
    coareaJacobianFactor K.orthogonalProjectionOnto = 1 := by
  rw [coareaJacobianFactor_eq_inv_normDet_adjoint]
  have hadj : K.orthogonalProjectionOnto.toLinearMap.adjoint = K.subtype :=
    congrArg ContinuousLinearMap.toLinearMap K.adjoint_orthogonalProjectionOnto
  rw [hadj, LinearMap.normDet_subtype, inv_one]

theorem coareaJacobianFactor_fst {F K : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K] :
    coareaJacobianFactor (WithLp.fstL 2 ℝ F K) = 1 := by
  let P := (WithLp.fstL 2 ℝ F K).toLinearMap
  have hadj_u : ∀ u : F, P.adjoint u = WithLp.toLp 2 (u, (0 : K)) := by
    intro u; apply ext_inner_right ℝ; intro w
    rw [LinearMap.adjoint_inner_left, WithLp.prod_inner_apply]; simp [P]
  have hcomp : P ∘ₗ P.adjoint = LinearMap.id := by
    ext u; change P (P.adjoint u) = u; rw [hadj_u u]; rfl
  rw [coareaJacobianFactor_def, hcomp, LinearMap.det_id, Real.one_rpow]

theorem coareaJacobianFactor_comp_fst {F K : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (A : F ≃L[ℝ] F) :
    coareaJacobianFactor (A.toContinuousLinearMap.comp (WithLp.fstL 2 ℝ F K)) =
      |LinearMap.det A.toLinearMap|⁻¹ := by
  let P := (WithLp.fstL 2 ℝ F K).toLinearMap
  have hadj_u : ∀ u : F, P.adjoint u = WithLp.toLp 2 (u, (0 : K)) := by
    intro u; apply ext_inner_right ℝ; intro w
    rw [LinearMap.adjoint_inner_left, WithLp.prod_inner_apply]; simp [P]
  rw [coareaJacobianFactor_eq_inv_normDet_adjoint]
  have hadj : (A.toContinuousLinearMap.comp (WithLp.fstL 2 ℝ F K)).toLinearMap.adjoint =
      P.adjoint ∘ₗ A.toLinearMap.adjoint :=
    LinearMap.adjoint_comp A.toLinearMap P
  let P_li : F →ₗᵢ[ℝ] WithLp 2 (F × K) :=
    { toLinearMap := P.adjoint
      norm_map' := fun u ↦ by
        rw [hadj_u u, WithLp.prod_norm_eq_of_L2]; simp [Real.sqrt_sq (norm_nonneg u)] }
  rw [hadj, LinearMap.normDet_comp_of_finrank_eq _ _ rfl,
    show P.adjoint.normDet = P_li.toLinearMap.normDet from rfl,
    P_li.normDet_eq_one, one_mul, LinearMap.normDet_adjoint _ rfl,
    LinearMap.normDet_eq_norm_det, Real.norm_eq_abs]

/-- Coarea marginal density $\pi_\Psi(\psi) = \int_{\Psi^{-1}(\{\psi\})} \pi(\theta)
J_\Psi(\theta)\, d\mathcal{H}^{\dim E - \dim F}(\theta)$. -/
noncomputable def coareaMarginalDensity {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (π : E → ℝ) (Ψ : E → F) (ψ : F) : ℝ :=
  ∫ θ in Ψ ⁻¹' {ψ}, π θ * coareaJacobianFactor (fderiv ℝ Ψ θ)
    ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F]

theorem coareaMarginalDensity_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (π : E → ℝ) (Ψ : E → F) :
    coareaMarginalDensity π Ψ = fun ψ ↦
      ∫ θ in Ψ ⁻¹' {ψ}, π θ * coareaJacobianFactor (fderiv ℝ Ψ θ)
        ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] := rfl

@[simp, grind =]
theorem coareaMarginalDensity_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (π : E → ℝ) (Ψ : E → F) (ψ : F) :
    coareaMarginalDensity π Ψ ψ =
      ∫ θ in Ψ ⁻¹' {ψ}, π θ * coareaJacobianFactor (fderiv ℝ Ψ θ)
        ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] := rfl

/-- Coarea conditional prior density $\pi(\theta \mid \psi) = \pi(\theta) J_\Psi(\theta) /
\pi_\Psi(\psi)$. -/
noncomputable def coareaCondDensity {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (π : E → ℝ) (Ψ : E → F) (ψ : F) (θ : E) : ℝ :=
  π θ * coareaJacobianFactor (fderiv ℝ Ψ θ) / coareaMarginalDensity π Ψ ψ

theorem coareaCondDensity_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (π : E → ℝ) (Ψ : E → F) :
    coareaCondDensity π Ψ = fun ψ θ ↦
      π θ * coareaJacobianFactor (fderiv ℝ Ψ θ) / coareaMarginalDensity π Ψ ψ := rfl

@[simp, grind =]
theorem coareaCondDensity_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (π : E → ℝ) (Ψ : E → F) (ψ : F) (θ : E) :
    coareaCondDensity π Ψ ψ θ =
      π θ * coareaJacobianFactor (fderiv ℝ Ψ θ) / coareaMarginalDensity π Ψ ψ := rfl

/-- Coarea pushforward marginal density theorem for everywhere differentiable submersions. -/
theorem map_withDensity_eq_withDensity_coareaMarginalDensity {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {π : E → ℝ} {Ψ : E → F}
    (hπ_meas : Measurable π) (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hπ_int : Integrable π volume)
    (hΨ_diff : Differentiable ℝ Ψ) (hΨ_surj : ∀ θ, Function.Surjective (fderiv ℝ Ψ θ)) :
    (∀ᵐ ψ : F ∂volume,
      IntegrableOn (fun θ ↦ π θ * coareaJacobianFactor (fderiv ℝ Ψ θ))
        (Ψ ⁻¹' {ψ}) μHE[Module.finrank ℝ E - Module.finrank ℝ F]) ∧
    (volume.withDensity (fun θ ↦ ENNReal.ofReal (π θ))).map Ψ =
      volume.withDensity (fun ψ ↦ ENNReal.ofReal (coareaMarginalDensity π Ψ ψ)) := by
  have hΨ_meas : Measurable Ψ := hΨ_diff.continuous.measurable
  let w : E → ℝ := fun θ ↦ π θ * coareaJacobianFactor (fderiv ℝ Ψ θ)
  have hw_meas : Measurable w := by
    refine hπ_meas.mul ?_
    have h_eq : (fun θ ↦ coareaJacobianFactor (fderiv ℝ Ψ θ)) =
        fun θ ↦ ((fderiv ℝ Ψ θ).adjoint.normDet)⁻¹ := by
      ext θ
      rw [coareaJacobianFactor_eq_inv_normDet_adjoint, ContinuousLinearMap.adjoint_toLinearMap]
    rw [h_eq]
    exact (ContinuousLinearMap.continuous_normDet.measurable.comp
      (ContinuousLinearMap.adjoint.continuous.measurable.comp (measurable_fderiv ℝ Ψ))).inv
  have hw_nn : ∀ θ, 0 ≤ w θ := fun θ ↦
    mul_nonneg (hπ_nonneg θ) (coareaJacobianFactor_pos_of_surjective (hΨ_surj θ)).1.le
  let g : E → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (w θ)
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp hw_meas
  have h_cancel : ∀ θ,
      ENNReal.ofReal (fderiv ℝ Ψ θ).adjoint.normDet * g θ = ENNReal.ofReal (π θ) := by
    intro θ
    have ⟨_, hJ_mul⟩ := coareaJacobianFactor_pos_of_surjective (hΨ_surj θ)
    have hdet_nn : 0 ≤ (fderiv ℝ Ψ θ).adjoint.normDet :=
      LinearMap.normDet_nonneg (fderiv ℝ Ψ θ).adjoint.toLinearMap
    dsimp [g, w]
    rw [← ENNReal.ofReal_mul hdet_nn]
    congr 1
    have hdet_eq : (fderiv ℝ Ψ θ).adjoint.normDet = (fderiv ℝ Ψ θ).toLinearMap.adjoint.normDet :=
      congrArg LinearMap.normDet (ContinuousLinearMap.adjoint_toLinearMap (fderiv ℝ Ψ θ))
    rw [hdet_eq]
    calc (fderiv ℝ Ψ θ).toLinearMap.adjoint.normDet *
          (π θ * coareaJacobianFactor (fderiv ℝ Ψ θ)) =
        π θ * ((fderiv ℝ Ψ θ).toLinearMap.adjoint.normDet *
          coareaJacobianFactor (fderiv ℝ Ψ θ)) := by ring
      _ = π θ := by rw [hJ_mul, mul_one]
  have hco_univ := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    MeasurableSet.univ.nullMeasurableSet (fun θ _ ↦ hΨ_diff θ) (fun θ _ ↦ hΨ_surj θ) hg_meas
  simp only [Measure.restrict_univ, univ_inter] at hco_univ
  simp_rw [h_cancel] at hco_univ
  have h_total_lt_top :
      (∫⁻ ψ, ∫⁻ θ in Ψ ⁻¹' {ψ}, g θ ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] ∂volume) < ∞ := by
    rw [← hco_univ]; exact hπ_int.lintegral_lt_top
  have h_fib_meas_fn :
      AEMeasurable (fun ψ ↦
        ∫⁻ θ in Ψ ⁻¹' {ψ}, g θ ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F]) volume := by
    have h := aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt
      (s := (Set.univ : Set E)) (f := Ψ) volume MeasurableSet.univ.nullMeasurableSet
      (fun θ _ ↦ (hΨ_diff θ).hasFDerivAt.hasFDerivWithinAt) hg_meas
    simpa only [univ_inter] using h
  have h_ae_lt_top :
      ∀ᵐ ψ : F ∂volume,
        (∫⁻ θ in Ψ ⁻¹' {ψ}, g θ ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F]) < ∞ :=
    ae_lt_top' h_fib_meas_fn h_total_lt_top.ne
  have h_ae_int :
      ∀ᵐ ψ : F ∂volume,
        IntegrableOn w (Ψ ⁻¹' {ψ}) μHE[Module.finrank ℝ E - Module.finrank ℝ F] := by
    filter_upwards [h_ae_lt_top] with ψ hψ
    refine ⟨hw_meas.aestronglyMeasurable, ?_⟩
    simpa only [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hw_nn)] using hψ
  refine ⟨h_ae_int, ?_⟩
  ext B hB
  rw [Measure.map_apply hΨ_meas hB, withDensity_apply _ (hB.preimage hΨ_meas),
    withDensity_apply _ hB]
  let gB : E → ℝ≥0∞ := (Ψ ⁻¹' B).indicator g
  have hcoB := lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    MeasurableSet.univ.nullMeasurableSet (fun θ _ ↦ hΨ_diff θ) (fun θ _ ↦ hΨ_surj θ)
    (hg_meas.indicator (hB.preimage hΨ_meas))
  simp only [Measure.restrict_univ, univ_inter] at hcoB
  have hlhs :
      (∫⁻ θ, ENNReal.ofReal (fderiv ℝ Ψ θ).adjoint.normDet * gB θ ∂volume) =
        ∫⁻ θ in Ψ ⁻¹' B, ENNReal.ofReal (π θ) ∂volume := by
    have h_ind : (fun θ ↦ ENNReal.ofReal (fderiv ℝ Ψ θ).adjoint.normDet * gB θ) =
        (Ψ ⁻¹' B).indicator (fun θ ↦ ENNReal.ofReal (π θ)) := by
      ext θ; by_cases hθ : θ ∈ Ψ ⁻¹' B <;> simp [gB, hθ, h_cancel θ]
    rw [h_ind, lintegral_indicator (hB.preimage hΨ_meas)]
  have hrhs_ind : ∀ ψ : F,
      (∫⁻ θ in Ψ ⁻¹' {ψ}, gB θ ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F]) =
        B.indicator (fun ψ' ↦
          ∫⁻ θ in Ψ ⁻¹' {ψ'}, g θ ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F]) ψ := by
    intro ψ
    have hfib_m : MeasurableSet (Ψ ⁻¹' {ψ}) := (measurableSet_singleton ψ).preimage hΨ_meas
    by_cases hψB : ψ ∈ B
    · rw [indicator_of_mem hψB]
      refine setLIntegral_congr_fun hfib_m fun θ hθ ↦ ?_
      have hθB : θ ∈ Ψ ⁻¹' B := by simpa [mem_preimage, mem_singleton_iff.mp hθ] using hψB
      exact indicator_of_mem hθB g
    · rw [indicator_of_notMem hψB]
      refine (setLIntegral_congr_fun hfib_m fun θ hθ ↦ ?_).trans lintegral_zero
      have hθB : θ ∉ Ψ ⁻¹' B := by simpa [mem_preimage, mem_singleton_iff.mp hθ] using hψB
      exact indicator_of_notMem hθB g
  rw [← hlhs, hcoB, lintegral_congr hrhs_ind, lintegral_indicator hB]
  refine setLIntegral_congr_fun_ae hB ?_
  filter_upwards [h_ae_int, h_ae_lt_top] with ψ hψ_int hψ_lt _
  rw [coareaMarginalDensity_apply]
  change (∫⁻ θ in Ψ ⁻¹' {ψ}, g θ ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F]) =
    ENNReal.ofReal (∫ θ in Ψ ⁻¹' {ψ}, w θ ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F])
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hw_nn) hψ_int.1,
    ENNReal.ofReal_toReal hψ_lt.ne]

/-- Fiber normalization for `coareaCondDensity`. -/
theorem setIntegral_coareaCondDensity_eq_one {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {π : E → ℝ} {Ψ : E → F} {ψ : F}
    (h_pos : 0 < coareaMarginalDensity π Ψ ψ) :
    ∫ θ in Ψ ⁻¹' {ψ}, coareaCondDensity π Ψ ψ θ
      ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] = 1 := by
  simp only [coareaCondDensity_apply]
  rw [integral_div, ← coareaMarginalDensity_apply, div_self h_pos.ne']

/-- Coarea conditional expectation representation of the marginal relative belief ratio. -/
theorem densityRelativeBelief_coareaMarginal_eq_fiber_integral {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {πPrior πPost : E → ℝ} {Ψ : E → F} {ψ : F}
    (hΨ_meas : Measurable Ψ)
    (h_marg_pos : 0 < coareaMarginalDensity πPrior Ψ ψ)
    (h_ac_fiber : ∀ θ ∈ Ψ ⁻¹' {ψ}, πPrior θ = 0 → πPost θ = 0) :
    densityRelativeBelief (coareaMarginalDensity πPrior Ψ) (coareaMarginalDensity πPost Ψ) ψ =
      ∫ θ in Ψ ⁻¹' {ψ}, densityRelativeBelief πPrior πPost θ *
        coareaCondDensity πPrior Ψ ψ θ ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] := by
  have hfib_m : MeasurableSet (Ψ ⁻¹' {ψ}) := (measurableSet_singleton ψ).preimage hΨ_meas
  have h_congr :
      ∫ θ in Ψ ⁻¹' {ψ}, densityRelativeBelief πPrior πPost θ *
        coareaCondDensity πPrior Ψ ψ θ ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] =
      ∫ θ in Ψ ⁻¹' {ψ},
        (πPost θ * coareaJacobianFactor (fderiv ℝ Ψ θ)) / coareaMarginalDensity πPrior Ψ ψ
        ∂μHE[Module.finrank ℝ E - Module.finrank ℝ F] := by
    refine setIntegral_congr_fun hfib_m fun θ hθ ↦ ?_
    simp only [densityRelativeBelief_apply, coareaCondDensity_apply]
    by_cases h0 : πPrior θ = 0
    · simp [h0, h_ac_fiber θ hθ h0]
    · field_simp [h0, h_marg_pos.ne']
  rw [h_congr, integral_div]
  rfl

end CoareaConditionalPrior

end Papers.arxiv_2301_08994
