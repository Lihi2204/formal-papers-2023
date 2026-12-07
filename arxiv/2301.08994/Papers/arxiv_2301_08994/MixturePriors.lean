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

public import Papers.arxiv_2301_08994.Continuous

/-!
# Limiting Bayes Factors and Point-Null Mixture Priors

This module formalizes under standard Lean axioms the second half of Section 2.2 of
`arXiv:2301.08994` (`Proposition 4`, `Proposition 5`, and surrounding equations):

1. **Shrinking-neighborhood limiting Bayes factor (`Proposition 4`)**: factorization of the
   event-level Bayes factor into the relative belief ratio times the complement-probability ratio,
   convergence to `densityRelativeBelief` in the atomless continuous setting when the prior and
   posterior densities are continuous at $\psi_0$ with $\pi_\Psi(\psi_0) > 0$, the atomic
   singleton limit, and an explicit $(\mathbb{R}, \mathrm{volume})$ specialization.
2. **Point-null mixture priors (`Proposition 5`)**: the mixture prior $\Pi_{\psi_0, p} =
   p \Pi_0 + (1 - p) \Pi$ on events of prior content zero, linearity of the mixture prior
   predictive, the mixture posterior decomposition, invariance of the mixture Bayes factor
   $BF_{\psi_0, \Psi}(\psi_0 \mid x) = m_{\psi_0}(x) / m(x)$ with respect to $p \in (0, 1)$,
   strict $p$-dependence of the mixture relative belief ratio, equality with the uncontaminated
   Savage-Dickey relative belief ratio when $\Pi_0 = \Pi(\cdot \mid \psi_0)$ (both via kernel
   disintegration and for the full parameter $\Psi = \mathrm{id}$), and prior-conditioning
   consistency $\Pi_{\psi_0, p}(\cdot \mid \Psi(\theta) = \psi_0) = \Pi_0$.

## Main declarations

* `Papers.arxiv_2301_08994.setBayesFactor`,
  `Papers.arxiv_2301_08994.setBayesFactor_eq_relativeBelief_mul_compl_ratio`,
  `Papers.arxiv_2301_08994.setBayesFactor_singleton_and_tendsto`,
  `Papers.arxiv_2301_08994.tendsto_ball_compl_ratio_one`,
  `Papers.arxiv_2301_08994.tendsto_ball_setBayesFactor_eq_densityRelativeBelief`,
  `Papers.arxiv_2301_08994.tendsto_ball_setBayesFactor_of_nullSingleton`, and
  `Papers.arxiv_2301_08994.tendsto_ball_setBayesFactor_real_volume_example`.
* `Papers.arxiv_2301_08994.mixturePrior`,
  `Papers.arxiv_2301_08994.mixturePrior_real_fiber`,
  `Papers.arxiv_2301_08994.mixturePredictive`,
  `Papers.arxiv_2301_08994.priorPredictive_mixturePrior`,
  `Papers.arxiv_2301_08994.posteriorMeasure_mixturePrior_real`,
  `Papers.arxiv_2301_08994.mixture_bayesFactor_eq_predictive_ratio`,
  `Papers.arxiv_2301_08994.mixture_relativeBelief_eq`,
  `Papers.arxiv_2301_08994.mixture_relativeBelief_strict_p_dependence`,
  `Papers.arxiv_2301_08994.mixture_bayesFactor_eq_uncontaminated_savageDickey`,
  `Papers.arxiv_2301_08994.ae_mixture_bayesFactor_condPriorKernel_eq_marginalRelativeBeliefRN`,
  `Papers.arxiv_2301_08994.eq_dirac_of_singleton_eq_one`,
  `Papers.arxiv_2301_08994.mixture_bayesFactor_id_eq_uncontaminated_relativeBelief`,
  `Papers.arxiv_2301_08994.cond_mixturePrior_fiber`, and
  `Papers.arxiv_2301_08994.cond_mixturePrior_fiber_eq_iff`.

## Source correspondence

* Section 2.2 (`main.tex`, lines 367–388, Proposition 4): shrinking-neighborhood Bayes factor
  factorization and agreement with the relative belief ratio in the atomless continuous setting.
* Section 2.2 (`main.tex`, lines 389–450, Proposition 5): point-null mixture priors $\Pi_{\psi_0,p}
  = p \Pi_{\psi_0} + (1 - p) \Pi$, posterior mixture decomposition, mixture Bayes factor and
  relative belief formulas, Proposition 5, and conditional prior consistency.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Measure Filter Metric Set ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2301_08994

/-! ### 1. Limiting Bayes factor and agreement with the relative belief ratio -/

section LimitingBayesFactor

/-- Event-level Bayes factor
$\mathrm{BF}(N \mid x) = \frac{\mathrm{post}(N) / \mathrm{post}(N^c)}{\mathrm{prior}(N) /
\mathrm{prior}(N^c)}$. -/
noncomputable def setBayesFactor {ΨSpace : Type*} [MeasurableSpace ΨSpace]
    (prior post : Measure ΨSpace) (N : Set ΨSpace) : ℝ :=
  (post.real N / post.real Nᶜ) / (prior.real N / prior.real Nᶜ)

theorem setBayesFactor_def {ΨSpace : Type*} [MeasurableSpace ΨSpace]
    (prior post : Measure ΨSpace) :
    setBayesFactor prior post =
      fun N ↦ (post.real N / post.real Nᶜ) / (prior.real N / prior.real Nᶜ) := rfl

@[simp, grind =]
theorem setBayesFactor_apply {ΨSpace : Type*} [MeasurableSpace ΨSpace]
    (prior post : Measure ΨSpace) (N : Set ΨSpace) :
    setBayesFactor prior post N = (post.real N / post.real Nᶜ) / (prior.real N / prior.real Nᶜ) :=
  rfl

/-- Algebraic factorization of the neighborhood Bayes factor for probability measures. -/
theorem setBayesFactor_eq_relativeBelief_mul_compl_ratio {ΨSpace : Type*} [MeasurableSpace ΨSpace]
    (prior post : Measure ΨSpace) [IsProbabilityMeasure prior]
    {N : Set ΨSpace} (hN_meas : MeasurableSet N)
    (hpr_pos : 0 < prior.real N) (hpr_lt_one : prior.real N < 1)
    (hpost_compl_pos : 0 < post.real Nᶜ) :
    0 < prior.real Nᶜ ∧
      ((post.real N / post.real Nᶜ) / (prior.real N / prior.real Nᶜ)) =
        (post.real N / prior.real N) * (prior.real Nᶜ / post.real Nᶜ) := by
  have hpr_compl : prior.real Nᶜ = 1 - prior.real N := probReal_compl_eq_one_sub hN_meas
  have hpr_compl_pos : 0 < prior.real Nᶜ := by linarith
  refine ⟨hpr_compl_pos, ?_⟩
  field_simp [hpr_pos.ne', hpr_compl_pos.ne', hpost_compl_pos.ne']

/-- Atomic neighborhood Bayes factor identity and shrinking-ball limit. -/
theorem setBayesFactor_singleton_and_tendsto {ΨSpace : Type*} [MetricSpace ΨSpace]
    [MeasurableSpace ΨSpace] [BorelSpace ΨSpace]
    (prior post : Measure ΨSpace) [IsProbabilityMeasure prior] [IsProbabilityMeasure post]
    {ψ₀ : ΨSpace} (hpr_pos : 0 < prior.real {ψ₀}) (hpr_lt : prior.real {ψ₀} < 1)
    (hpost_compl : 0 < post.real {ψ₀}ᶜ) :
    setBayesFactor prior post {ψ₀} =
        (post.real {ψ₀} / prior.real {ψ₀}) / (post.real {ψ₀}ᶜ / prior.real {ψ₀}ᶜ) ∧
      Tendsto (fun δ ↦ setBayesFactor prior post (ball ψ₀ δ)) (𝓝[>] 0)
        (𝓝 ((post.real {ψ₀} / prior.real {ψ₀}) /
          (post.real {ψ₀}ᶜ / prior.real {ψ₀}ᶜ))) := by
  have hpr_compl_pos : 0 < prior.real {ψ₀}ᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton ψ₀)]; linarith
  have h_alg :
      setBayesFactor prior post {ψ₀} =
        (post.real {ψ₀} / prior.real {ψ₀}) / (post.real {ψ₀}ᶜ / prior.real {ψ₀}ᶜ) := by
    rw [setBayesFactor_apply]
    field_simp [hpr_pos.ne', hpr_compl_pos.ne', hpost_compl.ne']
  refine ⟨h_alg, ?_⟩
  have h_post_ball : Tendsto (fun δ ↦ post.real (ball ψ₀ δ)) (𝓝[>] 0) (𝓝 (post.real {ψ₀})) :=
    (ENNReal.tendsto_toReal (measure_ne_top post {ψ₀})).comp
      (tendsto_measure_ball_singleton post ψ₀)
  have h_prior_ball : Tendsto (fun δ ↦ prior.real (ball ψ₀ δ)) (𝓝[>] 0) (𝓝 (prior.real {ψ₀})) :=
    (ENNReal.tendsto_toReal (measure_ne_top prior {ψ₀})).comp
      (tendsto_measure_ball_singleton prior ψ₀)
  have h_post_compl_ball :
      Tendsto (fun δ ↦ post.real (ball ψ₀ δ)ᶜ) (𝓝[>] 0) (𝓝 (post.real {ψ₀}ᶜ)) := by
    have h1 : (fun δ ↦ post.real (ball ψ₀ δ)ᶜ) = fun δ ↦ 1 - post.real (ball ψ₀ δ) :=
      funext fun _ ↦ probReal_compl_eq_one_sub measurableSet_ball
    rw [h1, probReal_compl_eq_one_sub (measurableSet_singleton ψ₀)]
    exact tendsto_const_nhds.sub h_post_ball
  have h_prior_compl_ball :
      Tendsto (fun δ ↦ prior.real (ball ψ₀ δ)ᶜ) (𝓝[>] 0) (𝓝 (prior.real {ψ₀}ᶜ)) := by
    have h1 : (fun δ ↦ prior.real (ball ψ₀ δ)ᶜ) = fun δ ↦ 1 - prior.real (ball ψ₀ δ) :=
      funext fun _ ↦ probReal_compl_eq_one_sub measurableSet_ball
    rw [h1, probReal_compl_eq_one_sub (measurableSet_singleton ψ₀)]
    exact tendsto_const_nhds.sub h_prior_ball
  rw [← h_alg, setBayesFactor_apply]
  exact (h_post_ball.div h_post_compl_ball hpost_compl.ne').div
    (h_prior_ball.div h_prior_compl_ball hpr_compl_pos.ne')
    (div_ne_zero hpr_pos.ne' hpr_compl_pos.ne')

/-- For probability measures absolutely continuous with respect to $\upsilon_\Psi$ with
$\upsilon_\Psi(\{\psi_0\}) = 0$, complement probabilities on $B(\psi_0, \delta)^c$ and their ratio
converge to $1$. -/
theorem tendsto_ball_compl_ratio_one {ΨSpace : Type*} [MetricSpace ΨSpace]
    [MeasurableSpace ΨSpace] [BorelSpace ΨSpace]
    (υ_Ψ : Measure ΨSpace) {π_Ψ π_Ψ_post : ΨSpace → ℝ} {ψ₀ : ΨSpace}
    (h_atom : υ_Ψ {ψ₀} = 0)
    [IsProbabilityMeasure (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ ψ)))]
    [IsProbabilityMeasure (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ_post ψ)))] :
    Tendsto
      (fun δ ↦ (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ ψ))).real (ball ψ₀ δ)ᶜ)
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto
      (fun δ ↦ (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ_post ψ))).real (ball ψ₀ δ)ᶜ)
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto
      (fun δ ↦ (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ ψ))).real (ball ψ₀ δ)ᶜ /
        (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ_post ψ))).real (ball ψ₀ δ)ᶜ)
      (𝓝[>] 0) (𝓝 1) := by
  set prior := υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ ψ))
  set post := υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ_post ψ))
  have hpr_zero : prior {ψ₀} = 0 := withDensity_absolutelyContinuous υ_Ψ _ h_atom
  have hpost_zero : post {ψ₀} = 0 := withDensity_absolutelyContinuous υ_Ψ _ h_atom
  have hpr_ball : Tendsto (fun δ ↦ prior.real (ball ψ₀ δ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp
      (hpr_zero ▸ tendsto_measure_ball_singleton prior ψ₀)
    simpa only [Function.comp_def, ← measureReal_def, ENNReal.toReal_zero] using h
  have hpost_ball : Tendsto (fun δ ↦ post.real (ball ψ₀ δ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp
      (hpost_zero ▸ tendsto_measure_ball_singleton post ψ₀)
    simpa only [Function.comp_def, ← measureReal_def, ENNReal.toReal_zero] using h
  have hpr_compl : Tendsto (fun δ ↦ prior.real (ball ψ₀ δ)ᶜ) (𝓝[>] 0) (𝓝 1) := by
    have heq : (fun δ ↦ prior.real (ball ψ₀ δ)ᶜ) = fun δ ↦ 1 - prior.real (ball ψ₀ δ) :=
      funext fun _ ↦ probReal_compl_eq_one_sub measurableSet_ball
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpr_ball
  have hpost_compl : Tendsto (fun δ ↦ post.real (ball ψ₀ δ)ᶜ) (𝓝[>] 0) (𝓝 1) := by
    have heq : (fun δ ↦ post.real (ball ψ₀ δ)ᶜ) = fun δ ↦ 1 - post.real (ball ψ₀ δ) :=
      funext fun _ ↦ probReal_compl_eq_one_sub measurableSet_ball
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpost_ball
  refine ⟨hpr_compl, hpost_compl, ?_⟩
  have hdiv : Tendsto (fun δ ↦ prior.real (ball ψ₀ δ)ᶜ / post.real (ball ψ₀ δ)ᶜ)
      (𝓝[>] 0) (𝓝 (1 / 1)) := hpr_compl.div hpost_compl one_ne_zero
  simpa using hdiv

/-- Limiting Bayes factor equals the relative belief ratio in the continuous atomless setting. -/
theorem tendsto_ball_setBayesFactor_eq_densityRelativeBelief {ΨSpace : Type*}
    [MetricSpace ΨSpace] [MeasurableSpace ΨSpace] [BorelSpace ΨSpace]
    (υ_Ψ : Measure ΨSpace) [IsOpenPosMeasure υ_Ψ] [IsLocallyFiniteMeasure υ_Ψ]
    {π_Ψ π_Ψ_post : ΨSpace → ℝ} {ψ₀ : ΨSpace}
    (h_atom : υ_Ψ {ψ₀} = 0)
    [IsProbabilityMeasure (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ ψ)))]
    [IsProbabilityMeasure (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ_post ψ)))]
    (hPrior_nonneg : ∀ ψ, 0 ≤ π_Ψ ψ) (hPost_nonneg : ∀ ψ, 0 ≤ π_Ψ_post ψ)
    (hPrior_cont : ContinuousAt π_Ψ ψ₀) (hPost_cont : ContinuousAt π_Ψ_post ψ₀)
    (hPrior_pos : 0 < π_Ψ ψ₀) :
    Tendsto
      (fun δ ↦
        ((υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ_post ψ))).real (ball ψ₀ δ) /
          (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ_post ψ))).real (ball ψ₀ δ)ᶜ) /
        ((υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ ψ))).real (ball ψ₀ δ) /
          (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ ψ))).real (ball ψ₀ δ)ᶜ))
      (𝓝[>] 0) (𝓝 (densityRelativeBelief π_Ψ π_Ψ_post ψ₀)) := by
  set prior := υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ ψ))
  set post := υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ_post ψ))
  have h_rb := tendsto_ball_relativeBelief_density υ_Ψ hPrior_nonneg hPost_nonneg
    hPrior_cont hPost_cont hPrior_pos
  obtain ⟨hpr_c, hpost_c, h_ratio_c⟩ :=
    tendsto_ball_compl_ratio_one (π_Ψ := π_Ψ) (π_Ψ_post := π_Ψ_post) υ_Ψ h_atom
  have h_prod := h_rb.mul h_ratio_c
  rw [mul_one] at h_prod
  have h_pr_ball_div := tendsto_ball_withDensity_div υ_Ψ hPrior_nonneg hPrior_cont
  have hev_pr_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < prior.real (ball ψ₀ δ) := by
    filter_upwards [(tendsto_order.mp h_pr_ball_div).1 (π_Ψ ψ₀ / 2) (half_lt_self hPrior_pos),
      eventually_ball_measureReal_pos υ_Ψ ψ₀] with δ hδ_div ⟨hυ_pos, hυ_lt⟩
    exact (div_pos_iff_of_pos_right (ENNReal.toReal_pos hυ_pos.ne' hυ_lt.ne)).mp
      ((half_pos hPrior_pos).trans hδ_div)
  have hev_prc_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), prior.real (ball ψ₀ δ) < 1 := by
    filter_upwards [(tendsto_order.mp hpr_c).1 (1 / 2 : ℝ) (by norm_num)] with δ hδ
    rw [probReal_compl_eq_one_sub measurableSet_ball] at hδ; linarith
  have hev_postc_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < post.real (ball ψ₀ δ)ᶜ := by
    filter_upwards [(tendsto_order.mp hpost_c).1 (1 / 2 : ℝ) (by norm_num)] with δ hδ
    linarith
  refine h_prod.congr' ?_
  filter_upwards [hev_pr_pos, hev_prc_pos, hev_postc_pos] with δ hpr_pos hpr_lt hpostc_pos
  exact (setBayesFactor_eq_relativeBelief_mul_compl_ratio prior post measurableSet_ball
    hpr_pos hpr_lt hpostc_pos).2.symm

/-- Atomless-measure corollary (`[NullSingletonClass υ_Ψ]`) of the limiting Bayes factor agreement
theorem. -/
theorem tendsto_ball_setBayesFactor_of_nullSingleton {ΨSpace : Type*}
    [MetricSpace ΨSpace] [MeasurableSpace ΨSpace] [BorelSpace ΨSpace]
    (υ_Ψ : Measure ΨSpace) [IsOpenPosMeasure υ_Ψ] [IsLocallyFiniteMeasure υ_Ψ]
    [NullSingletonClass υ_Ψ] {π_Ψ π_Ψ_post : ΨSpace → ℝ} {ψ₀ : ΨSpace}
    [IsProbabilityMeasure (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ ψ)))]
    [IsProbabilityMeasure (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ_post ψ)))]
    (hPrior_nonneg : ∀ ψ, 0 ≤ π_Ψ ψ) (hPost_nonneg : ∀ ψ, 0 ≤ π_Ψ_post ψ)
    (hPrior_cont : ContinuousAt π_Ψ ψ₀) (hPost_cont : ContinuousAt π_Ψ_post ψ₀)
    (hPrior_pos : 0 < π_Ψ ψ₀) :
    Tendsto
      (fun δ ↦ setBayesFactor
        (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ ψ)))
        (υ_Ψ.withDensity (fun ψ ↦ ENNReal.ofReal (π_Ψ_post ψ))) (ball ψ₀ δ))
      (𝓝[>] 0) (𝓝 (densityRelativeBelief π_Ψ π_Ψ_post ψ₀)) :=
  tendsto_ball_setBayesFactor_eq_densityRelativeBelief υ_Ψ (measure_singleton ψ₀)
    hPrior_nonneg hPost_nonneg hPrior_cont hPost_cont hPrior_pos

/-- Concrete non-vacuous specialization on $(\mathbb{R}, \mathrm{volume})$ with uniform
probability densities $\frac{1}{2}\,\mathbf{1}_{(-1, 1)}$ and $\mathbf{1}_{(-1/2, 1/2)}$. -/
theorem tendsto_ball_setBayesFactor_real_volume_example :
    let πPrior : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator fun _ ↦ (1 / 2 : ℝ)
    let πPost : ℝ → ℝ := (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator fun _ ↦ (1 : ℝ)
    let prior : Measure ℝ := volume.withDensity (fun ψ ↦ ENNReal.ofReal (πPrior ψ))
    let post : Measure ℝ := volume.withDensity (fun ψ ↦ ENNReal.ofReal (πPost ψ))
    IsProbabilityMeasure prior ∧ IsProbabilityMeasure post ∧
      Tendsto (fun δ ↦ setBayesFactor prior post (ball (0 : ℝ) δ)) (𝓝[>] 0) (𝓝 2) := by
  intro πPrior πPost prior post
  have hprob_prior : IsProbabilityMeasure prior := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h_ind : (fun ψ : ℝ ↦ ENNReal.ofReal (πPrior ψ)) =
        (Ioo (-1 : ℝ) 1).indicator fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ) := by
      ext ψ; by_cases hψ : ψ ∈ Ioo (-1 : ℝ) 1
      · simp only [πPrior, indicator_of_mem hψ]
      · simp only [πPrior, indicator_of_notMem hψ, ENNReal.ofReal_zero]
    rw [h_ind, lintegral_indicator measurableSet_Ioo]
    simp only [lintegral_const, Measure.restrict_apply, MeasurableSet.univ, univ_inter,
      Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hprob_post : IsProbabilityMeasure post := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h_ind : (fun ψ : ℝ ↦ ENNReal.ofReal (πPost ψ)) =
        (Ioo (-1 / 2 : ℝ) (1 / 2)).indicator fun _ ↦ ENNReal.ofReal (1 : ℝ) := by
      ext ψ; by_cases hψ : ψ ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
      · simp only [πPost, indicator_of_mem hψ]
      · simp only [πPost, indicator_of_notMem hψ, ENNReal.ofReal_zero]
    rw [h_ind, lintegral_indicator measurableSet_Ioo]
    simp only [lintegral_const, Measure.restrict_apply, MeasurableSet.univ, univ_inter,
      Real.volume_Ioo]
    norm_num
  have h_nn_prior : ∀ ψ, 0 ≤ πPrior ψ := Set.indicator_nonneg fun _ _ ↦ by norm_num
  have h_nn_post : ∀ ψ, 0 ≤ πPost ψ := Set.indicator_nonneg fun _ _ ↦ by norm_num
  have h_cont_prior : ContinuousAt πPrior 0 := by
    refine ContinuousAt.congr (f := fun _ ↦ (1 / 2 : ℝ)) continuousAt_const ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with ψ hψ
    exact (indicator_of_mem hψ (fun _ ↦ (1 / 2 : ℝ))).symm
  have h_cont_post : ContinuousAt πPost 0 := by
    refine ContinuousAt.congr (f := fun _ ↦ (1 : ℝ)) continuousAt_const ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2)] with ψ hψ
    exact (indicator_of_mem hψ (fun _ ↦ (1 : ℝ))).symm
  have h0a : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have h0b : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have h_pos_prior : 0 < πPrior 0 := by
    rw [show πPrior 0 = 1 / 2 from indicator_of_mem h0a _]; norm_num
  refine ⟨hprob_prior, hprob_post, ?_⟩
  have hlim := @tendsto_ball_setBayesFactor_of_nullSingleton ℝ _ _ _ volume _ _ _
    πPrior πPost 0 hprob_prior hprob_post h_nn_prior h_nn_post h_cont_prior h_cont_post h_pos_prior
  have hval : densityRelativeBelief πPrior πPost 0 = 2 := by
    rw [densityRelativeBelief_apply, show πPrior 0 = 1 / 2 from indicator_of_mem h0a _,
      show πPost 0 = 1 from indicator_of_mem h0b _]
    norm_num
  rwa [hval] at hlim

end LimitingBayesFactor

/-! ### 2. Point-null mixture priors, posterior decomposition, and consistency -/

section MixturePriors

/-- Point-null mixture prior $\Pi_{\psi_0, p} = p \Pi_0 + (1 - p) \Pi$. -/
noncomputable def mixturePrior {Θ : Type*} [MeasurableSpace Θ]
    (p : ℝ) (prior₀ prior : Measure Θ) : Measure Θ :=
  ENNReal.ofReal p • prior₀ + ENNReal.ofReal (1 - p) • prior

theorem mixturePrior_def {Θ : Type*} [MeasurableSpace Θ] (p : ℝ) (prior₀ prior : Measure Θ) :
    mixturePrior p prior₀ prior = ENNReal.ofReal p • prior₀ + ENNReal.ofReal (1 - p) • prior :=
  rfl

@[simp, grind =]
theorem mixturePrior_apply {Θ : Type*} [MeasurableSpace Θ]
    (p : ℝ) (prior₀ prior : Measure Θ) (A : Set Θ) :
    mixturePrior p prior₀ prior A =
      ENNReal.ofReal p * prior₀ A + ENNReal.ofReal (1 - p) * prior A := by
  simp [mixturePrior_def]

theorem mixturePrior_real_apply {Θ : Type*} [MeasurableSpace Θ]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (prior₀ prior : Measure Θ) [IsFiniteMeasure prior₀] [IsFiniteMeasure prior] (A : Set Θ) :
    (mixturePrior p prior₀ prior).real A = p * prior₀.real A + (1 - p) * prior.real A := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hlt₀ : ENNReal.ofReal p * prior₀ A ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top prior₀ A)).ne
  have hlt₁ : ENNReal.ofReal (1 - p) * prior A ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top prior A)).ne
  simp only [measureReal_def, mixturePrior_apply, ENNReal.toReal_add hlt₀ hlt₁,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal h1p]

theorem isProbabilityMeasure_mixturePrior {Θ : Type*} [MeasurableSpace Θ]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (prior₀ prior : Measure Θ) [IsProbabilityMeasure prior₀] [IsProbabilityMeasure prior] :
    IsProbabilityMeasure (mixturePrior p prior₀ prior) where
  measure_univ := by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
    simp only [mixturePrior_apply, measure_univ, mul_one, ← ENNReal.ofReal_add hp₀ h1p]; simp

theorem mixturePrior_real_fiber {Θ ΨSpace : Type*} [MeasurableSpace Θ]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (prior₀ prior : Measure Θ) [IsProbabilityMeasure prior₀] [IsProbabilityMeasure prior]
    {Ψ : Θ → ΨSpace} {ψ₀ : ΨSpace}
    (hF_meas : MeasurableSet (Ψ ⁻¹' {ψ₀}))
    (hpr_zero : prior (Ψ ⁻¹' {ψ₀}) = 0) (hpr₀_one : prior₀ (Ψ ⁻¹' {ψ₀}) = 1) :
    (mixturePrior p prior₀ prior).real (Ψ ⁻¹' {ψ₀}) = p ∧
      (mixturePrior p prior₀ prior).real (Ψ ⁻¹' {ψ₀})ᶜ = 1 - p := by
  have _ := isProbabilityMeasure_mixturePrior hp₀ hp₁ prior₀ prior
  have h1 : (mixturePrior p prior₀ prior).real (Ψ ⁻¹' {ψ₀}) = p := by
    rw [mixturePrior_real_apply hp₀ hp₁]
    simp [measureReal_def, hpr_zero, hpr₀_one]
  exact ⟨h1, by rw [probReal_compl_eq_one_sub hF_meas, h1]⟩

/-- Mixture prior predictive formula $m_{\psi_0, p}(x) = p m_{\psi_0}(x) + (1 - p) m(x)$. -/
def mixturePredictive (p m₀ m : ℝ) : ℝ := p * m₀ + (1 - p) * m

theorem mixturePredictive_def (p m₀ m : ℝ) :
    mixturePredictive p m₀ m = p * m₀ + (1 - p) * m := rfl

@[simp, grind =]
theorem mixturePredictive_apply (p m₀ m : ℝ) :
    mixturePredictive p m₀ m = p * m₀ + (1 - p) * m := rfl

theorem priorPredictive_mixturePrior {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (prior₀ prior : Measure Θ) {f : Θ → 𝒳 → ℝ} {x : 𝒳}
    (hf₀ : Integrable (fun θ ↦ f θ x) prior₀) (hf : Integrable (fun θ ↦ f θ x) prior) :
    ∫ θ, f θ x ∂(mixturePrior p prior₀ prior) =
      mixturePredictive p (∫ θ, f θ x ∂prior₀) (∫ θ, f θ x ∂prior) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  rw [mixturePrior_def,
    integral_add_measure (hf₀.smul_measure ENNReal.ofReal_ne_top)
      (hf.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal h1p, mixturePredictive_apply]

/-- Posterior mixture decomposition for `mixturePrior`. -/
theorem posteriorMeasure_mixturePrior_real {Θ 𝒳 : Type*} [MeasurableSpace Θ]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (prior₀ prior : Measure Θ) {f : Θ → 𝒳 → ℝ} {x : 𝒳} {A : Set Θ} (hA : MeasurableSet A)
    (hf₀_nn : 0 ≤ᵐ[prior₀] fun θ ↦ f θ x) (hf_nn : 0 ≤ᵐ[prior] fun θ ↦ f θ x)
    (hf₀_int : Integrable (fun θ ↦ f θ x) prior₀) (hf_int : Integrable (fun θ ↦ f θ x) prior)
    (hm₀ : 0 < priorPredictive prior₀ f x) (hm : 0 < priorPredictive prior f x)
    (hmp : 0 < mixturePredictive p (priorPredictive prior₀ f x) (priorPredictive prior f x)) :
    (posteriorMeasure (mixturePrior p prior₀ prior) f x).real A =
      (p * priorPredictive prior₀ f x /
          mixturePredictive p (priorPredictive prior₀ f x) (priorPredictive prior f x)) *
        (posteriorMeasure prior₀ f x).real A +
      ((1 - p) * priorPredictive prior f x /
          mixturePredictive p (priorPredictive prior₀ f x) (priorPredictive prior f x)) *
        (posteriorMeasure prior f x).real A := by
  set m₀ := priorPredictive prior₀ f x
  set m := priorPredictive prior f x
  set mp := mixturePredictive p m₀ m
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have h_pred : priorPredictive (mixturePrior p prior₀ prior) f x = mp :=
    priorPredictive_mixturePrior hp₀ hp₁ prior₀ prior hf₀_int hf_int
  have _ := isProbabilityMeasure_posteriorMeasure prior₀ hf₀_nn hf₀_int hm₀
  have _ := isProbabilityMeasure_posteriorMeasure prior hf_nn hf_int hm
  have h_eq₀ : ∀ᵐ θ ∂(prior₀.restrict A),
      ENNReal.ofReal (f θ x / mp) =
        ENNReal.ofReal (m₀ / mp) * ENNReal.ofReal (f θ x / m₀) := by
    filter_upwards [ae_restrict_of_ae hf₀_nn] with θ _
    rw [← ENNReal.ofReal_mul (div_nonneg hm₀.le hmp.le)]; congr 1; field_simp [hm₀.ne', hmp.ne']
  have h_eq₁ : ∀ᵐ θ ∂(prior.restrict A),
      ENNReal.ofReal (f θ x / mp) =
        ENNReal.ofReal (m / mp) * ENNReal.ofReal (f θ x / m) := by
    filter_upwards [ae_restrict_of_ae hf_nn] with θ _
    rw [← ENNReal.ofReal_mul (div_nonneg hm.le hmp.le)]; congr 1; field_simp [hm.ne', hmp.ne']
  have h_int_0 :
      ENNReal.ofReal p * (ENNReal.ofReal (m₀ / mp) * posteriorMeasure prior₀ f x A) =
        ENNReal.ofReal (p * m₀ / mp) * posteriorMeasure prior₀ f x A := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hp₀, mul_div_assoc]
  have h_int_1 :
      ENNReal.ofReal (1 - p) * (ENNReal.ofReal (m / mp) * posteriorMeasure prior f x A) =
        ENNReal.ofReal ((1 - p) * m / mp) * posteriorMeasure prior f x A := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul h1p, mul_div_assoc]
  have h_meas_eq :
      posteriorMeasure (mixturePrior p prior₀ prior) f x A =
        ENNReal.ofReal (p * m₀ / mp) * posteriorMeasure prior₀ f x A +
          ENNReal.ofReal ((1 - p) * m / mp) * posteriorMeasure prior f x A := by
    rw [posteriorMeasure_def, h_pred, withDensity_apply _ hA, mixturePrior_def,
      Measure.restrict_add, lintegral_add_measure, Measure.restrict_smul, Measure.restrict_smul,
      lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
      lintegral_congr_ae h_eq₀, lintegral_congr_ae h_eq₁,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← withDensity_apply _ hA, ← withDensity_apply _ hA,
      ← posteriorMeasure_def, ← posteriorMeasure_def, h_int_0, h_int_1]
  have hlt₀ : ENNReal.ofReal (p * m₀ / mp) * posteriorMeasure prior₀ f x A ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ A)).ne
  have hlt₁ : ENNReal.ofReal ((1 - p) * m / mp) * posteriorMeasure prior f x A ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ A)).ne
  simp only [measureReal_def, h_meas_eq, ENNReal.toReal_add hlt₀ hlt₁, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hp₀ hm₀.le) hmp.le),
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg h1p hm.le) hmp.le)]

private theorem posteriorMeasure_mixturePrior_fiber_and_compl {Θ ΨSpace 𝒳 : Type*}
    [MeasurableSpace Θ] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (prior₀ prior : Measure Θ) [IsProbabilityMeasure prior₀]
    {Ψ : Θ → ΨSpace} {ψ₀ : ΨSpace} (hF : MeasurableSet (Ψ ⁻¹' {ψ₀}))
    (hpr_zero : prior (Ψ ⁻¹' {ψ₀}) = 0) (hpr₀_one : prior₀ (Ψ ⁻¹' {ψ₀}) = 1)
    {f : Θ → 𝒳 → ℝ} {x : 𝒳}
    (hf₀_nn : 0 ≤ᵐ[prior₀] fun θ ↦ f θ x) (hf_nn : 0 ≤ᵐ[prior] fun θ ↦ f θ x)
    (hf₀_int : Integrable (fun θ ↦ f θ x) prior₀) (hf_int : Integrable (fun θ ↦ f θ x) prior)
    (hm : 0 < priorPredictive prior f x) :
    let m₀ := priorPredictive prior₀ f x
    let m := priorPredictive prior f x
    let mp := mixturePredictive p m₀ m
    0 < mp ∧
      (posteriorMeasure (mixturePrior p prior₀ prior) f x).real (Ψ ⁻¹' {ψ₀}) = p * m₀ / mp ∧
      (posteriorMeasure (mixturePrior p prior₀ prior) f x).real (Ψ ⁻¹' {ψ₀})ᶜ =
        (1 - p) * m / mp := by
  intro m₀ m mp
  have hm₀_nn : 0 ≤ m₀ := integral_nonneg_of_ae hf₀_nn
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hmp_pos : 0 < mp := by dsimp [mp, mixturePredictive]; nlinarith
  have h_pred : priorPredictive (mixturePrior p prior₀ prior) f x = mp :=
    priorPredictive_mixturePrior hp₀.le hp₁.le prior₀ prior hf₀_int hf_int
  have hpr₀_compl : prior₀ (Ψ ⁻¹' {ψ₀})ᶜ = 0 := (prob_compl_eq_zero_iff hF).mpr hpr₀_one
  have hpr₀_rest : prior₀.restrict (Ψ ⁻¹' {ψ₀}) = prior₀ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hpr₀_compl)
  have hpr_rest_compl : prior.restrict (Ψ ⁻¹' {ψ₀})ᶜ = prior := by
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
    have heq : {a : Θ | a ∉ (Ψ ⁻¹' {ψ₀})ᶜ} = Ψ ⁻¹' {ψ₀} := by ext θ; simp
    rwa [heq]
  have h_fiber :
      posteriorMeasure (mixturePrior p prior₀ prior) f x (Ψ ⁻¹' {ψ₀}) =
        ENNReal.ofReal (p * m₀ / mp) := by
    rw [posteriorMeasure_def, h_pred, withDensity_apply _ hF, mixturePrior_def,
      Measure.restrict_add, lintegral_add_measure, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_eq_zero.mpr hpr_zero, smul_zero, lintegral_zero_measure, add_zero,
      hpr₀_rest, lintegral_smul_measure, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal (hf₀_int.div_const _)
        (hf₀_nn.mono fun θ hθ ↦ div_nonneg hθ hmp_pos.le),
      integral_div, ← ENNReal.ofReal_mul hp₀.le, mul_div_assoc]
    rfl
  have h_compl :
      posteriorMeasure (mixturePrior p prior₀ prior) f x (Ψ ⁻¹' {ψ₀})ᶜ =
        ENNReal.ofReal ((1 - p) * m / mp) := by
    rw [posteriorMeasure_def, h_pred, withDensity_apply _ hF.compl, mixturePrior_def,
      Measure.restrict_add, lintegral_add_measure, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_eq_zero.mpr hpr₀_compl, smul_zero, lintegral_zero_measure, zero_add,
      hpr_rest_compl, lintegral_smul_measure, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal (hf_int.div_const _)
        (hf_nn.mono fun θ hθ ↦ div_nonneg hθ hmp_pos.le),
      integral_div, ← ENNReal.ofReal_mul h1p.le, mul_div_assoc]
    rfl
  exact ⟨hmp_pos,
    by rw [measureReal_def, h_fiber,
        ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hp₀.le hm₀_nn) hmp_pos.le)],
    by rw [measureReal_def, h_compl,
        ENNReal.toReal_ofReal (div_nonneg (mul_nonneg h1p.le hm.le) hmp_pos.le)]⟩

/-- Mixture Bayes factor formula: independent of the mixing weight $p \in (0, 1)$. -/
theorem mixture_bayesFactor_eq_predictive_ratio {Θ ΨSpace 𝒳 : Type*} [MeasurableSpace Θ]
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (prior₀ prior : Measure Θ) [IsProbabilityMeasure prior₀] [IsProbabilityMeasure prior]
    {Ψ : Θ → ΨSpace} {ψ₀ : ΨSpace} (hF : MeasurableSet (Ψ ⁻¹' {ψ₀}))
    (hpr_zero : prior (Ψ ⁻¹' {ψ₀}) = 0) (hpr₀_one : prior₀ (Ψ ⁻¹' {ψ₀}) = 1)
    {f : Θ → 𝒳 → ℝ} {x : 𝒳}
    (hf₀_nn : 0 ≤ᵐ[prior₀] fun θ ↦ f θ x) (hf_nn : 0 ≤ᵐ[prior] fun θ ↦ f θ x)
    (hf₀_int : Integrable (fun θ ↦ f θ x) prior₀) (hf_int : Integrable (fun θ ↦ f θ x) prior)
    (hm : 0 < priorPredictive prior f x) :
    let post_p := posteriorMeasure (mixturePrior p prior₀ prior) f x
    ((post_p.real (Ψ ⁻¹' {ψ₀}) / post_p.real (Ψ ⁻¹' {ψ₀})ᶜ) / (p / (1 - p))) =
        priorPredictive prior₀ f x / priorPredictive prior f x ∧
      setBayesFactor (mixturePrior p prior₀ prior) post_p (Ψ ⁻¹' {ψ₀}) =
        priorPredictive prior₀ f x / priorPredictive prior f x := by
  intro post_p
  obtain ⟨hmp_pos, h_fib, h_compl⟩ := posteriorMeasure_mixturePrior_fiber_and_compl hp₀ hp₁
    prior₀ prior hF hpr_zero hpr₀_one hf₀_nn hf_nn hf₀_int hf_int hm
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp₁).ne'
  have h_odds :
      ((post_p.real (Ψ ⁻¹' {ψ₀}) / post_p.real (Ψ ⁻¹' {ψ₀})ᶜ) / (p / (1 - p))) =
        priorPredictive prior₀ f x / priorPredictive prior f x := by
    rw [h_fib, h_compl]; field_simp [hp₀.ne', h1p, hm.ne', hmp_pos.ne']
  obtain ⟨hpr_fib, hpr_compl⟩ :=
    mixturePrior_real_fiber hp₀.le hp₁.le prior₀ prior hF hpr_zero hpr₀_one
  exact ⟨h_odds, by rw [setBayesFactor_apply, hpr_fib, hpr_compl, h_odds]⟩

/-- Mixture relative belief ratio formula under `mixturePrior p prior₀ prior`. -/
theorem mixture_relativeBelief_eq {Θ ΨSpace 𝒳 : Type*} [MeasurableSpace Θ]
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (prior₀ prior : Measure Θ) [IsProbabilityMeasure prior₀] [IsProbabilityMeasure prior]
    {Ψ : Θ → ΨSpace} {ψ₀ : ΨSpace} (hF : MeasurableSet (Ψ ⁻¹' {ψ₀}))
    (hpr_zero : prior (Ψ ⁻¹' {ψ₀}) = 0) (hpr₀_one : prior₀ (Ψ ⁻¹' {ψ₀}) = 1)
    {f : Θ → 𝒳 → ℝ} {x : 𝒳}
    (hf₀_nn : 0 ≤ᵐ[prior₀] fun θ ↦ f θ x) (hf_nn : 0 ≤ᵐ[prior] fun θ ↦ f θ x)
    (hf₀_int : Integrable (fun θ ↦ f θ x) prior₀) (hf_int : Integrable (fun θ ↦ f θ x) prior)
    (hm : 0 < priorPredictive prior f x) :
    let post_p := posteriorMeasure (mixturePrior p prior₀ prior) f x
    post_p.real (Ψ ⁻¹' {ψ₀}) / p =
        priorPredictive prior₀ f x /
          (p * priorPredictive prior₀ f x + (1 - p) * priorPredictive prior f x) ∧
      setRelativeBelief (mixturePrior p prior₀ prior) post_p (Ψ ⁻¹' {ψ₀}) =
        priorPredictive prior₀ f x /
          mixturePredictive p (priorPredictive prior₀ f x) (priorPredictive prior f x) := by
  intro post_p
  obtain ⟨hmp_pos, h_fib, _⟩ := posteriorMeasure_mixturePrior_fiber_and_compl hp₀ hp₁
    prior₀ prior hF hpr_zero hpr₀_one hf₀_nn hf_nn hf₀_int hf_int hm
  have h1 :
      post_p.real (Ψ ⁻¹' {ψ₀}) / p =
        priorPredictive prior₀ f x /
          mixturePredictive p (priorPredictive prior₀ f x) (priorPredictive prior f x) := by
    rw [h_fib]; field_simp [hp₀.ne', hmp_pos.ne']
  obtain ⟨hpr_fib, _⟩ := mixturePrior_real_fiber hp₀.le hp₁.le prior₀ prior hF hpr_zero hpr₀_one
  exact ⟨by simpa [mixturePredictive_apply] using h1,
    by rw [setRelativeBelief_apply, hpr_fib, h1]⟩

/-- Strict dependence of the mixture relative belief ratio on $p \in (0, 1)$. -/
theorem mixture_relativeBelief_strict_p_dependence {m₀ m : ℝ}
    (hm₀ : 0 < m₀) (hm : 0 < m) (hne : m₀ ≠ m) :
    (∀ p ∈ Ioo (0 : ℝ) 1, m₀ / mixturePredictive p m₀ m ≠ m₀ / m) ∧
      InjOn (fun p ↦ m₀ / mixturePredictive p m₀ m) (Ioo 0 1) := by
  refine ⟨?_, ?_⟩
  · intro p ⟨hp₀, hp₁⟩ heq
    have hmp_pos : 0 < mixturePredictive p m₀ m := by dsimp [mixturePredictive]; nlinarith
    field_simp [hm₀.ne', hm.ne', hmp_pos.ne'] at heq
    dsimp [mixturePredictive] at heq
    have hp_mul : p * (m₀ - m) = 0 := by linarith
    rcases mul_eq_zero.mp hp_mul with hpz | hmz
    · linarith
    · exact hne (sub_eq_zero.mp hmz)
  · intro p₁ ⟨hp₁_0, hp₁_1⟩ p₂ ⟨hp₂_0, hp₂_1⟩ heq
    have hmp₁ : 0 < mixturePredictive p₁ m₀ m := by dsimp [mixturePredictive]; nlinarith
    have hmp₂ : 0 < mixturePredictive p₂ m₀ m := by dsimp [mixturePredictive]; nlinarith
    field_simp [hm₀.ne', hmp₁.ne', hmp₂.ne'] at heq
    dsimp [mixturePredictive] at heq
    have hdiff : (p₁ - p₂) * (m₀ - m) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hp_eq | hm_eq
    · exact sub_eq_zero.mp hp_eq
    · exact False.elim (hne (sub_eq_zero.mp hm_eq))

/-- Equality of the mixture Bayes factor and the uncontaminated Savage-Dickey relative belief ratio
whenever the fiber prior `priorCond` matches the conditional prior $\Pi(\cdot \mid \psi_0)$. -/
theorem mixture_bayesFactor_eq_uncontaminated_savageDickey {Θ ΨSpace 𝒳 : Type*}
    [MeasurableSpace Θ] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (priorCond prior : Measure Θ) [IsProbabilityMeasure priorCond] [IsProbabilityMeasure prior]
    {Ψ : Θ → ΨSpace} {ψ₀ : ΨSpace} (hF : MeasurableSet (Ψ ⁻¹' {ψ₀}))
    (hpr_zero : prior (Ψ ⁻¹' {ψ₀}) = 0) (hpr_cond_one : priorCond (Ψ ⁻¹' {ψ₀}) = 1)
    {f : Θ → 𝒳 → ℝ} {x : 𝒳}
    (hf₀_nn : 0 ≤ᵐ[priorCond] fun θ ↦ f θ x) (hf_nn : 0 ≤ᵐ[prior] fun θ ↦ f θ x)
    (hf₀_int : Integrable (fun θ ↦ f θ x) priorCond) (hf_int : Integrable (fun θ ↦ f θ x) prior)
    (hm : 0 < priorPredictive prior f x) :
    setBayesFactor (mixturePrior p priorCond prior)
      (posteriorMeasure (mixturePrior p priorCond prior) f x) (Ψ ⁻¹' {ψ₀}) =
        condPriorPredictive priorCond f x / priorPredictive prior f x :=
  (mixture_bayesFactor_eq_predictive_ratio hp₀ hp₁ priorCond prior hF hpr_zero hpr_cond_one
    hf₀_nn hf_nn hf₀_int hf_int hm).2

/-- Kernel disintegration form of mixture Bayes factor agreement on standard Borel spaces. -/
theorem ae_mixture_bayesFactor_condPriorKernel_eq_marginalRelativeBeliefRN {Θ ΨSpace 𝒳 : Type*}
    [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ]
    [MeasurableSpace ΨSpace] [StandardBorelSpace ΨSpace]
    (prior : Measure Θ) [IsProbabilityMeasure prior] {Ψ : Θ → ΨSpace} (hΨ : Measurable Ψ)
    [NullSingletonClass (prior.map Ψ)] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {f : Θ → 𝒳 → ℝ} {x : 𝒳}
    (hf_nn : 0 ≤ᵐ[prior] fun θ ↦ f θ x) (hf_int : Integrable (fun θ ↦ f θ x) prior)
    (hm : 0 < priorPredictive prior f x) :
    ∀ᵐ ψ₀ ∂(prior.map Ψ),
      setBayesFactor (mixturePrior p (condPriorKernel prior Ψ ψ₀) prior)
        (posteriorMeasure (mixturePrior p (condPriorKernel prior Ψ ψ₀) prior) f x)
        (Ψ ⁻¹' {ψ₀}) =
          marginalRelativeBeliefRN prior (posteriorMeasure prior f x) Ψ ψ₀ := by
  have hm_graph : Measurable fun θ ↦ (Ψ θ, θ) := hΨ.prodMk measurable_id
  let f₀ := hf_int.aemeasurable.mk (fun θ ↦ f θ x)
  have hf₀_meas : Measurable f₀ := hf_int.aemeasurable.measurable_mk
  have hf_eq : (fun θ ↦ f θ x) =ᵐ[prior] f₀ := hf_int.aemeasurable.ae_eq_mk
  let ρ := prior.map (fun θ ↦ (Ψ θ, θ))
  have hρ_fst : ρ.fst = prior.map Ψ := fst_map_graph prior hΨ
  have hg₀_int : Integrable (f₀ ∘ Prod.snd) ρ := by
    refine (integrable_map_measure (hf₀_meas.comp measurable_snd).aestronglyMeasurable
      hm_graph.aemeasurable).mpr ?_
    simpa [Function.comp_def] using hf_int.congr hf_eq
  have hae_int₀ : ∀ᵐ ψ₀ ∂(prior.map Ψ), Integrable f₀ (condPriorKernel prior Ψ ψ₀) := by
    rw [← hρ_fst]; exact hg₀_int.condKernel_ae
  filter_upwards [ae_condPriorKernel_fiber_eq_one prior hΨ,
    savageDickey_ae_condPriorKernel prior hΨ hf_nn hf_int, hae_int₀,
    ae_condPriorKernel_of_ae prior hΨ hf_eq,
    ae_condPriorKernel_of_ae prior hΨ hf_nn] with ψ₀ h_fib_one h_sd h_int₀ h_eq h_nn
  have hF_meas : MeasurableSet (Ψ ⁻¹' {ψ₀}) := (measurableSet_singleton ψ₀).preimage hΨ
  have hpr_zero : prior (Ψ ⁻¹' {ψ₀}) = 0 := by
    rw [← Measure.map_apply hΨ (measurableSet_singleton ψ₀)]
    exact measure_singleton ψ₀
  have h_eq' : f₀ =ᵐ[condPriorKernel prior Ψ ψ₀] fun θ ↦ f θ x := by
    filter_upwards [h_eq] with θ hθ; exact hθ.symm
  rw [mixture_bayesFactor_eq_uncontaminated_savageDickey hp₀ hp₁
      (condPriorKernel prior Ψ ψ₀) prior hF_meas hpr_zero h_fib_one h_nn hf_nn
      (h_int₀.congr h_eq') hf_int hm,
    h_sd]

/-- Any probability measure assigning mass $1$ to $\{\theta_0\}$ equals `Measure.dirac θ₀`. -/
theorem eq_dirac_of_singleton_eq_one {Θ : Type*} [MeasurableSpace Θ]
    (prior₀ : Measure Θ) [IsProbabilityMeasure prior₀] {θ₀ : Θ} (h_one : prior₀ {θ₀} = 1) :
    prior₀ = Measure.dirac θ₀ := by
  ext A hA
  by_cases hθA : θ₀ ∈ A
  · rw [le_antisymm prob_le_one (h_one ▸ measure_mono (singleton_subset_iff.mpr hθA)),
      Measure.dirac_apply' θ₀ hA, indicator_of_mem hθA, Pi.one_apply]
  · have h_compl : prior₀ Aᶜ = 1 :=
      le_antisymm prob_le_one (h_one ▸ measure_mono (singleton_subset_iff.mpr hθA))
    have h_sum := measure_add_measure_compl hA (μ := prior₀)
    rw [measure_univ, h_compl] at h_sum
    have h_zero : prior₀ A = 0 :=
      ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using h_sum)
    rw [h_zero, Measure.dirac_apply' θ₀ hA, indicator_of_notMem hθA]

/-- Full-parameter specialization ($\Psi = \mathrm{id}$) of mixture Bayes factor agreement. -/
theorem mixture_bayesFactor_id_eq_uncontaminated_relativeBelief {Θ 𝒳 : Type*}
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (prior₀ prior : Measure Θ) [IsProbabilityMeasure prior₀] [IsProbabilityMeasure prior]
    {θ₀ : Θ} (hpr_zero : prior {θ₀} = 0) (hpr_θ₀_one : prior₀ {θ₀} = 1)
    {f : Θ → 𝒳 → ℝ} {x : 𝒳} (hf_θ₀_nn : 0 ≤ f θ₀ x)
    (hf_nn : 0 ≤ᵐ[prior] fun θ ↦ f θ x) (hf_int : Integrable (fun θ ↦ f θ x) prior)
    (hm : 0 < priorPredictive prior f x) {πPrior : Θ → ℝ} (hπ_pos : 0 < πPrior θ₀) :
    setBayesFactor (mixturePrior p prior₀ prior)
        (posteriorMeasure (mixturePrior p prior₀ prior) f x) {θ₀} =
      f θ₀ x / priorPredictive prior f x ∧
    f θ₀ x / priorPredictive prior f x =
      densityRelativeBelief πPrior
        (fun θ ↦ πPrior θ * f θ x / priorPredictive prior f x) θ₀ := by
  have hdirac : prior₀ = Measure.dirac θ₀ := eq_dirac_of_singleton_eq_one prior₀ hpr_θ₀_one
  subst hdirac
  have hf₀_nn : 0 ≤ᵐ[Measure.dirac θ₀] fun θ ↦ f θ x := by
    rw [ae_dirac_eq]; exact hf_θ₀_nn
  have hf₀_int : Integrable (fun θ ↦ f θ x) (Measure.dirac θ₀) := integrable_dirac (by simp)
  have hbf := (mixture_bayesFactor_eq_predictive_ratio hp₀ hp₁ (Measure.dirac θ₀) prior
    (Ψ := id) (ψ₀ := θ₀) (measurableSet_singleton θ₀) hpr_zero
    (by simp) hf₀_nn hf_nn hf₀_int hf_int hm).2
  simp only [Set.preimage_id, priorPredictive_apply, integral_dirac] at hbf
  refine ⟨hbf, ?_⟩
  simp only [densityRelativeBelief_apply]
  field_simp [hπ_pos.ne', hm.ne']

/-- Conditioning `mixturePrior p prior₀ prior` on $\Psi^{-1}(\{\psi_0\})$ for $p > 0$ recovers
`prior₀`. -/
theorem cond_mixturePrior_fiber {Θ ΨSpace : Type*} [MeasurableSpace Θ]
    {p : ℝ} (hp₀ : 0 < p)
    (prior₀ prior : Measure Θ) [IsProbabilityMeasure prior₀]
    {Ψ : Θ → ΨSpace} {ψ₀ : ΨSpace} (hF : MeasurableSet (Ψ ⁻¹' {ψ₀}))
    (hpr_zero : prior (Ψ ⁻¹' {ψ₀}) = 0) (hpr₀_one : prior₀ (Ψ ⁻¹' {ψ₀}) = 1) :
    (mixturePrior p prior₀ prior)[|Ψ ⁻¹' {ψ₀}] = prior₀ := by
  have hpr₀_compl : prior₀ (Ψ ⁻¹' {ψ₀})ᶜ = 0 := (prob_compl_eq_zero_iff hF).mpr hpr₀_one
  have hpr₀_rest : prior₀.restrict (Ψ ⁻¹' {ψ₀}) = prior₀ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hpr₀_compl)
  have h_mix_F : mixturePrior p prior₀ prior (Ψ ⁻¹' {ψ₀}) = ENNReal.ofReal p := by
    simp [mixturePrior_apply, hpr_zero, hpr₀_one]
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  rw [ProbabilityTheory.cond, h_mix_F, mixturePrior_def, Measure.restrict_add,
    Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_eq_zero.mpr hpr_zero,
    smul_zero, add_zero, hpr₀_rest, smul_smul,
    ENNReal.inv_mul_cancel hp_ne_zero ENNReal.ofReal_ne_top, one_smul]

/-- Conditional distribution of `mixturePrior p prior₀ prior` given $\Psi(\theta) = \psi_0$ agrees
with `priorCond` iff `prior₀ = priorCond`. -/
theorem cond_mixturePrior_fiber_eq_iff {Θ ΨSpace : Type*} [MeasurableSpace Θ]
    {p : ℝ} (hp₀ : 0 < p)
    (prior₀ prior priorCond : Measure Θ) [IsProbabilityMeasure prior₀]
    {Ψ : Θ → ΨSpace} {ψ₀ : ΨSpace} (hF : MeasurableSet (Ψ ⁻¹' {ψ₀}))
    (hpr_zero : prior (Ψ ⁻¹' {ψ₀}) = 0) (hpr₀_one : prior₀ (Ψ ⁻¹' {ψ₀}) = 1) :
    (mixturePrior p prior₀ prior)[|Ψ ⁻¹' {ψ₀}] = priorCond ↔ prior₀ = priorCond := by
  rw [cond_mixturePrior_fiber hp₀ prior₀ prior hF hpr_zero hpr₀_one]

end MixturePriors

end Papers.arxiv_2301_08994
