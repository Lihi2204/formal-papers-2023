module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Baur, Benedikt Fesl, Wolfgang
   Utschick, "Leveraging Variational Autoencoders for Parameterized MMSE Estimation",
   arXiv:2307.05352 (v3), https://arxiv.org/abs/2307.05352, DOI:
   https://doi.org/10.1109/TSP.2024.3439097. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05352.Defs
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Statistics.Bayesian.MeanSquareError
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Section II Preliminaries: Bayesian MSE, Bayes' Rule, and Conditionally Gaussian VAEs

Formalizes Section II (`content/system.tex`) and the variational encoder MAP mode
(`content/model.tex:58-66`) of `arXiv:2307.05352v3` (*Leveraging Variational Autoencoders for
Parameterized MMSE Estimation* by Michael Baur, Benedikt Fesl, and Wolfgang Utschick).

## Main declarations

- `Papers.arxiv_2307_05352.isProbabilityMeasure_complexGaussianEuclidean`,
  `Papers.arxiv_2307_05352.isGaussian_complexGaussianEuclidean`,
  `Papers.arxiv_2307_05352.integral_id_complexGaussianEuclidean`,
  `Papers.arxiv_2307_05352.hasLaw_complexGaussianEuclidean_iff_ofLp`: Gaussian law, mean, and
  coordinate-pushforward API for `complexGaussianEuclidean`.
- `Papers.arxiv_2307_05352.bayesianMse_eq_integral_condExp`,
  `Papers.arxiv_2307_05352.bayesianMse_eq_integral_condDistrib`,
  `Papers.arxiv_2307_05352.bayesianMse_eq_cme_add`,
  `Papers.arxiv_2307_05352.bayesianMse_condExp_le`,
  `Papers.arxiv_2307_05352.bayesianMse_eq_condExp_iff`: disintegration, Pythagorean
  decomposition, and unique $L^2$ optimality of the conditional mean estimator (`eq:bmse`,
  `eq:cme-mse`).
- `Papers.arxiv_2307_05352.map_obs_eq_withDensity_marginalObsDensity`,
  `Papers.arxiv_2307_05352.integral_smul_signal_eq_bayes_integral`,
  `Papers.arxiv_2307_05352.setIntegral_preimage_eq_bayesPosteriorMean`,
  `Papers.arxiv_2307_05352.condExp_signal_ae_eq_bayesPosteriorMean`: observation Lebesgue density
  and Bayes' rule integral formula for `E[h | y]` under `y = A h + n` (`eq:cme-bayes`).
- `Papers.arxiv_2307_05352.cgMarginalDensity_pos`,
  `Papers.arxiv_2307_05352.isProbabilityMeasure_cgPosteriorMeasure`,
  `Papers.arxiv_2307_05352.klDiv_cgPosteriorMeasure_ne_top`,
  `Papers.arxiv_2307_05352.log_cgMarginalDensity_eq_vaeElbo_add_klDiv`,
  `Papers.arxiv_2307_05352.vaeElbo_le_log_cgMarginalDensity`,
  `Papers.arxiv_2307_05352.vaeElbo_eq_log_cgMarginalDensity_iff`: conditionally Gaussian marginal
  positivity, posterior normalization, exact ELBO + KL decomposition, and Gibbs tightness
  (`eq:p_h`, `eq:posterior`, `eq:log-like`, `eq:vae`, `eq:elbo-gap`).
- `Papers.arxiv_2307_05352.map_reparameterizeLatent_latentPriorMeasure`,
  `Papers.arxiv_2307_05352.isMaxOn_multivariateGaussianPDFReal_variationalEncoder`,
  `Papers.arxiv_2307_05352.isMaxOn_multivariateGaussianPDFReal_variationalEncoder_iff`,
  `Papers.arxiv_2307_05352.neg_log_properComplexGaussianPDFReal`,
  `Papers.arxiv_2307_05352.toReal_klDiv_variationalEncoder_latentPrior`: latent
  reparameterization pushforward, unique global MAP mode `μ_φ(y)`, and closed-form Gaussian
  negative log-likelihood and KL divergence (`eq:q_phi`, `eq:prior`, `eq:vae-dec-like`,
  `eq:vae-kl`).

## Source correspondence

- `content/system.tex` (`\label{eq:system-inv_prob}`–`\label{eq:vae-kl}`), `arXiv:2307.05352v3`.
- `content/model.tex` (lines 58–66), `arXiv:2307.05352v3`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05352

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix

/-! ### 1. Basic API for `complexGaussianEuclidean` -/

section ComplexGaussianEuclidean

private def toLpRealCLE (ι : Type*) : (ι → ℂ) ≃L[ℝ] EuclideanSpace ℂ ι :=
  { (WithLp.linearEquiv 2 ℝ (ι → ℂ)).symm with
    continuous_toFun := (EuclideanSpace.equiv ι ℂ).symm.continuous
    continuous_invFun := (EuclideanSpace.equiv ι ℂ).continuous }

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `complexGaussianEuclidean m C` is a probability measure (`subsec:signal-problem`). -/
theorem isProbabilityMeasure_complexGaussianEuclidean
    (m : EuclideanSpace ℂ ι) (C : Matrix ι ι ℂ) :
    IsProbabilityMeasure (complexGaussianEuclidean m C) :=
  inferInstance

/-- `complexGaussianEuclidean m C` is a Gaussian measure on `EuclideanSpace ℂ ι`. -/
instance instIsGaussianComplexGaussianEuclidean
    (m : EuclideanSpace ℂ ι) (C : Matrix ι ι ℂ) :
    IsGaussian (complexGaussianEuclidean m C) := by
  have he : (toLpRealCLE ι : (ι → ℂ) → EuclideanSpace ℂ ι) = WithLp.toLp 2 := rfl
  rw [complexGaussianEuclidean_def, ← he, isGaussian_map_equiv_iff]
  infer_instance

/-- `complexGaussianEuclidean m C` satisfies `IsGaussian`. -/
theorem isGaussian_complexGaussianEuclidean (m : EuclideanSpace ℂ ι) (C : Matrix ι ι ℂ) :
    IsGaussian (complexGaussianEuclidean m C) :=
  inferInstance

/-- The Bochner mean of `complexGaussianEuclidean m C` equals `m`. -/
theorem integral_id_complexGaussianEuclidean (m : EuclideanSpace ℂ ι) (C : Matrix ι ι ℂ) :
    ∫ x, x ∂complexGaussianEuclidean m C = m := by
  let e := toLpRealCLE ι
  have he : (e : (ι → ℂ) → EuclideanSpace ℂ ι) = WithLp.toLp 2 := rfl
  rw [complexGaussianEuclidean_def, ← he]
  change ∫ x, id x ∂(properComplexGaussianMeasure m.ofLp C).map e = m
  rw [integral_map e.continuous.measurable.aemeasurable stronglyMeasurable_id.aestronglyMeasurable]
  change ∫ x, e x ∂properComplexGaussianMeasure m.ofLp C = m
  have hid_int : Integrable (id : (ι → ℂ) → (ι → ℂ)) (properComplexGaussianMeasure m.ofLp C) :=
    integrable_pi_iff.mpr fun i ↦
      (memLp_apply_properComplexGaussianMeasure m.ofLp C i 1 ENNReal.one_ne_top).integrable le_rfl
  change ∫ x, e.toContinuousLinearMap x ∂properComplexGaussianMeasure m.ofLp C = m
  rw [e.toContinuousLinearMap.integral_comp_id_comm hid_int,
    integral_id_properComplexGaussianMeasure]
  rfl

/-- `X` has law `complexGaussianEuclidean m C` if and only if `fun ω ↦ (X ω).ofLp` has law
`properComplexGaussianMeasure m.ofLp C`. -/
theorem hasLaw_complexGaussianEuclidean_iff_ofLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℂ ι} (m : EuclideanSpace ℂ ι) (C : Matrix ι ι ℂ) :
    HasLaw X (complexGaussianEuclidean m C) P ↔
      HasLaw (fun ω ↦ (X ω).ofLp) (properComplexGaussianMeasure m.ofLp C) P := by
  have hmeas_to : Measurable (WithLp.toLp 2 : (ι → ℂ) → EuclideanSpace ℂ ι) :=
    (EuclideanSpace.equiv ι ℂ).symm.continuous.measurable
  have hmeas_of : Measurable (WithLp.ofLp : EuclideanSpace ℂ ι → (ι → ℂ)) :=
    (EuclideanSpace.equiv ι ℂ).continuous.measurable
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · have hcomp := (hasLaw_map (P := complexGaussianEuclidean m C) hmeas_of.aemeasurable).comp hX
    have hmap : (complexGaussianEuclidean m C).map WithLp.ofLp =
        properComplexGaussianMeasure m.ofLp C := by
      rw [complexGaussianEuclidean_def, Measure.map_map hmeas_of hmeas_to]
      exact Measure.map_id
    rwa [hmap] at hcomp
  · rw [complexGaussianEuclidean_def]
    exact (hasLaw_map (P := properComplexGaussianMeasure m.ofLp C) hmeas_to.aemeasurable).comp hX

end ComplexGaussianEuclidean

/-! ### 2. Signal Model, Bayesian MSE, and Optimality of the Conditional Mean Estimator -/

section BayesianMse

variable {Ω ι : Type*} {mY m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsFiniteMeasure P]
  [Fintype ι]

/-- Tower representation of the Bayesian MSE via conditional expectation (`eq:bmse`). -/
theorem bayesianMse_eq_integral_condExp (hmY : mY ≤ m₀) (h hHat : Ω → EuclideanSpace ℂ ι) :
    bayesianMse P h hHat = ∫ ω, (P[fun ω' ↦ ‖h ω' - hHat ω'‖ ^ 2 | mY]) ω ∂P := by
  have : SigmaFinite (P.trim hmY) := inferInstance
  rw [bayesianMse_def, integral_condExp hmY]

/-- Pythagorean bias-variance decomposition of the Bayesian MSE around the conditional mean
estimator `P[h | mY]` (`eq:cme-mse`). -/
theorem bayesianMse_eq_cme_add (hmY : mY ≤ m₀) {h hHat : Ω → EuclideanSpace ℂ ι}
    (hh : MemLp h 2 P) (hhHat_meas : AEStronglyMeasurable[mY] hHat P) (hhHat : MemLp hHat 2 P) :
    bayesianMse P h hHat =
      bayesianMse P h (P[h | mY]) + ∫ ω, ‖P[h | mY] ω - hHat ω‖ ^ 2 ∂P := by
  simp only [bayesianMse_def]
  exact ProbabilityTheory.integral_norm_sub_sq_eq_add_norm_condExp_sub_sq hmY hh hhHat_meas hhHat

/-- MMSE optimality of the conditional mean estimator `P[h | mY]` among all `mY`-measurable
$L^2(P)$ estimators (`eq:cme-mse`). -/
theorem bayesianMse_condExp_le (hmY : mY ≤ m₀) {h hHat : Ω → EuclideanSpace ℂ ι}
    (hh : MemLp h 2 P) (hhHat_meas : AEStronglyMeasurable[mY] hHat P) (hhHat : MemLp hHat 2 P) :
    bayesianMse P h (P[h | mY]) ≤ bayesianMse P h hHat := by
  simp only [bayesianMse_def]
  exact ProbabilityTheory.integral_norm_sub_condExp_sq_le hmY hh hhHat_meas hhHat

/-- Almost-everywhere uniqueness of the conditional mean estimator: an `mY`-measurable $L^2(P)$
estimator attains the minimum Bayesian MSE if and only if it agrees with `P[h | mY]` `P`-a.e.
(`eq:cme-mse`). -/
theorem bayesianMse_eq_condExp_iff (hmY : mY ≤ m₀) {h hHat : Ω → EuclideanSpace ℂ ι}
    (hh : MemLp h 2 P) (hhHat_meas : AEStronglyMeasurable[mY] hHat P) (hhHat : MemLp hHat 2 P) :
    bayesianMse P h hHat = bayesianMse P h (P[h | mY]) ↔ hHat =ᵐ[P] P[h | mY] := by
  simp only [bayesianMse_def]
  exact ProbabilityTheory.integral_norm_sub_sq_eq_condExp_iff hmY hh hhHat_meas hhHat

end BayesianMse

/-- Disintegration of the Bayesian MSE via the regular conditional distribution `condDistrib`
against the pushforward observation law `P.map y` (`eq:bmse`). -/
theorem bayesianMse_eq_integral_condDistrib {Ω β ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    {h : Ω → EuclideanSpace ℂ ι} {y : Ω → β} {g : β → EuclideanSpace ℂ ι}
    (hh : AEMeasurable h P) (hy : Measurable y) (hg : Measurable g)
    (hint : Integrable (fun ω ↦ ‖h ω - g (y ω)‖ ^ 2) P) :
    bayesianMse P h (fun ω ↦ g (y ω)) =
      ∫ y₀, (∫ h₀, ‖h₀ - g y₀‖ ^ 2 ∂condDistrib h y P y₀) ∂(P.map y) := by
  let F : β × EuclideanSpace ℂ ι → ℝ := fun p ↦ ‖p.2 - g p.1‖ ^ 2
  have hF_meas : StronglyMeasurable F :=
    ((continuous_norm.pow 2).measurable.comp
      (measurable_snd.sub (hg.comp measurable_fst))).stronglyMeasurable
  have hF_int_map : Integrable F (P.map fun ω ↦ (y ω, h ω)) := by
    rwa [integrable_map_measure hF_meas.aestronglyMeasurable (hy.aemeasurable.prodMk hh)]
  have hcond := condExp_prod_ae_eq_integral_condDistrib hy hh hF_meas hint
  rw [bayesianMse_eq_integral_condExp hy.comap_le, integral_congr_ae hcond]
  have h_inner_meas :
      AEStronglyMeasurable (fun y₀ ↦ ∫ h₀, F (y₀, h₀) ∂condDistrib h y P y₀) (P.map y) :=
    (hF_int_map.integral_condDistrib_map hy.aemeasurable hh).aestronglyMeasurable
  exact (integral_map hy.aemeasurable h_inner_meas).symm

section BayesRule

private lemma measurable_obs_of_eq {Ω ν ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {h : Ω → ι → ℂ} {n y : Ω → ν → ℂ} {A : Matrix ν ι ℂ}
    (hh_meas : Measurable h) (hn_meas : Measurable n)
    (hy : ∀ ω, y ω = A *ᵥ h ω + n ω) : Measurable y := by
  rw [funext hy]
  exact Measurable.of_eval fun k ↦
    (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp hh_meas)).add
      ((measurable_pi_apply k).comp hn_meas)

private lemma measurable_sub_mulVec {ν ι : Type*} [Fintype ι] (A : Matrix ν ι ℂ) :
    Measurable (fun q : (ν → ℂ) × (ι → ℂ) ↦ q.1 - A *ᵥ q.2) :=
  Measurable.of_eval fun k ↦
    ((measurable_pi_apply k).comp measurable_fst).sub
      (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))

private lemma measurable_obsSignalKernel {ν ι : Type*} [Fintype ι] (A : Matrix ν ι ℂ)
    {p_h : (ι → ℂ) → ℝ} {p_n : (ν → ℂ) → ℝ}
    (hp_h_meas : Measurable p_h) (hp_n_meas : Measurable p_n) :
    Measurable (fun q : (ν → ℂ) × (ι → ℂ) ↦ p_n (q.1 - A *ᵥ q.2) * p_h q.2) :=
  (hp_n_meas.comp (measurable_sub_mulVec A)).mul (hp_h_meas.comp measurable_snd)

/-- Measurability of `marginalObsDensity A p_h p_n` for measurable `p_h` and `p_n`. -/
theorem measurable_marginalObsDensity {ν ι : Type*} [Fintype ι] (A : Matrix ν ι ℂ)
    {p_h : (ι → ℂ) → ℝ} {p_n : (ν → ℂ) → ℝ}
    (hp_h_meas : Measurable p_h) (hp_n_meas : Measurable p_n) :
    Measurable (marginalObsDensity A p_h p_n) := by
  rw [show marginalObsDensity A p_h p_n = fun y₀ ↦ ∫ h₀, p_n (y₀ - A *ᵥ h₀) * p_h h₀ from
    funext (marginalObsDensity_def A p_h p_n)]
  exact (measurable_obsSignalKernel A hp_h_meas hp_n_meas).stronglyMeasurable
    |>.integral_prod_right' (ν := (volume : Measure (ι → ℂ))) |>.measurable

/-- Nonnegativity of `marginalObsDensity A p_h p_n` for nonnegative prior and noise PDFs. -/
theorem marginalObsDensity_nonneg {ν ι : Type*} [Fintype ι] (A : Matrix ν ι ℂ)
    {p_h : (ι → ℂ) → ℝ} {p_n : (ν → ℂ) → ℝ}
    (hp_h : ∀ h₀, 0 ≤ p_h h₀) (hp_n : ∀ u, 0 ≤ p_n u) (y₀ : ν → ℂ) :
    0 ≤ marginalObsDensity A p_h p_n y₀ := by
  rw [marginalObsDensity_def]
  exact integral_nonneg fun h₀ ↦ mul_nonneg (hp_n _) (hp_h _)

private lemma measurable_bayesPosteriorMean {ν ι : Type*} [Fintype ι] (A : Matrix ν ι ℂ)
    {p_h : (ι → ℂ) → ℝ} {p_n : (ν → ℂ) → ℝ}
    (hp_h_meas : Measurable p_h) (hp_n_meas : Measurable p_n) :
    Measurable (bayesPosteriorMean A p_h p_n) := by
  have hm_meas := measurable_marginalObsDensity A hp_h_meas hp_n_meas
  have hnum_meas : Measurable (fun q : (ν → ℂ) × (ι → ℂ) ↦
      ((p_n (q.1 - A *ᵥ q.2) * p_h q.2 / marginalObsDensity A p_h p_n q.1 : ℝ) : ℂ) • q.2) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_obsSignalKernel A hp_h_meas hp_n_meas).div
        (hm_meas.comp measurable_fst))).smul measurable_snd
  rw [show bayesPosteriorMean A p_h p_n =
      fun y₀ ↦ ∫ h₀, ((p_n (y₀ - A *ᵥ h₀) * p_h h₀ / marginalObsDensity A p_h p_n y₀ : ℝ) : ℂ) • h₀
      from funext (bayesPosteriorMean_def A p_h p_n)]
  exact (hnum_meas.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (ι → ℂ)))).measurable

variable {Ω ν ι : Type*} [MeasurableSpace Ω] [Fintype ν] [Fintype ι]
  {P : Measure Ω} [IsFiniteMeasure P] {h : Ω → ι → ℂ} {n y : Ω → ν → ℂ}
  {A : Matrix ν ι ℂ} {p_h : (ι → ℂ) → ℝ} {p_n : (ν → ℂ) → ℝ}

/-- Joint `(y, h)` Lebesgue density `(y₀, h₀) ↦ p_n (y₀ - A *ᵥ h₀) * p_h h₀` for independent
signal `h` and additive noise `n` under `y = A h + n` (`subsec:signal-problem`). -/
theorem map_obs_signal_eq_withDensity (hh_meas : Measurable h) (hn_meas : Measurable n)
    (hindep : IndepFun h n P) (hp_h_meas : Measurable p_h)
    (hh_pdf : P.map h = volume.withDensity (fun x ↦ ENNReal.ofReal (p_h x)))
    (hp_n_meas : Measurable p_n) (hp_n_nonneg : ∀ u, 0 ≤ p_n u)
    (hn_pdf : P.map n = volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u)))
    (hy : ∀ ω, y ω = A *ᵥ h ω + n ω) :
    P.map (fun ω ↦ (y ω, h ω)) =
      (volume.prod volume).withDensity
        (fun q : (ν → ℂ) × (ι → ℂ) ↦ ENNReal.ofReal (p_n (q.1 - A *ᵥ q.2) * p_h q.2)) := by
  let T : (ι → ℂ) × (ν → ℂ) → (ν → ℂ) × (ι → ℂ) := fun q ↦ (A *ᵥ q.1 + q.2, q.1)
  have hT_meas : Measurable T :=
    (((Continuous.matrix_mulVec continuous_const continuous_fst).add continuous_snd).measurable)
      |>.prodMk measurable_fst
  have h_comp : (fun ω ↦ (y ω, h ω)) = T ∘ (fun ω ↦ (h ω, n ω)) := by ext ω <;> simp [T, hy ω]
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hh_meas.aemeasurable
    hn_meas.aemeasurable).mp hindep
  rw [h_comp, ← Measure.map_map hT_meas (hh_meas.prodMk hn_meas), hprod, hh_pdf, hn_pdf]
  have hjoint_meas := (measurable_obsSignalKernel A hp_h_meas hp_n_meas).ennreal_ofReal
  ext E hE
  rw [Measure.map_apply hT_meas hE, withDensity_apply _ hE, ← lintegral_indicator hE _,
    Measure.prod_apply (hT_meas hE)]
  have h_lhs : ∀ h₀ : ι → ℂ,
      (volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u))) (Prod.mk h₀ ⁻¹' (T ⁻¹' E)) =
        ∫⁻ y₀, E.indicator (fun q ↦ ENNReal.ofReal (p_n (q.1 - A *ᵥ q.2))) (y₀, h₀) := by
    intro h₀
    have hs_h : MeasurableSet (Prod.mk h₀ ⁻¹' (T ⁻¹' E)) := measurable_prodMk_left (hT_meas hE)
    have hshift := lintegral_add_left_eq_self (μ := (volume : Measure (ν → ℂ)))
      (fun y₀ ↦ E.indicator (fun q ↦ ENNReal.ofReal (p_n (q.1 - A *ᵥ q.2))) (y₀, h₀)) (A *ᵥ h₀)
    rw [withDensity_apply _ hs_h, ← lintegral_indicator hs_h _, ← hshift]
    congr with u
    have hmem_iff : u ∈ Prod.mk h₀ ⁻¹' (T ⁻¹' E) ↔ (A *ᵥ h₀ + u, h₀) ∈ E := Iff.rfl
    by_cases hmem : (A *ᵥ h₀ + u, h₀) ∈ E
    · rw [Set.indicator_of_mem (hmem_iff.mpr hmem), Set.indicator_of_mem hmem]
      simp [add_sub_cancel_left]
    · rw [Set.indicator_of_notMem ( mt hmem_iff.mp hmem), Set.indicator_of_notMem hmem]
  simp_rw [h_lhs]
  have h_ind_meas : Measurable (fun q : (ν → ℂ) × (ι → ℂ) ↦
      E.indicator (fun q' ↦ ENNReal.ofReal (p_n (q'.1 - A *ᵥ q'.2))) q) :=
    ((hp_n_meas.comp (measurable_sub_mulVec A)).ennreal_ofReal).indicator hE
  rw [lintegral_withDensity_eq_lintegral_mul _ hp_h_meas.ennreal_ofReal
      h_ind_meas.lintegral_prod_left,
    lintegral_prod_symm _ (hjoint_meas.indicator hE).aemeasurable]
  congr with h₀
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul' (ENNReal.ofReal (p_h h₀)) _ ENNReal.ofReal_ne_top]
  congr with y₀
  by_cases hmem : (y₀, h₀) ∈ E
  · simp only [Set.indicator_of_mem hmem]
    rw [← ENNReal.ofReal_mul' (hp_n_nonneg _), mul_comm]
  · simp only [Set.indicator_of_notMem hmem, mul_zero]

private lemma integrable_obsSignalKernel (hh_meas : Measurable h) (hn_meas : Measurable n)
    (hindep : IndepFun h n P) (hp_h_meas : Measurable p_h) (hp_h_nonneg : ∀ x, 0 ≤ p_h x)
    (hh_pdf : P.map h = volume.withDensity (fun x ↦ ENNReal.ofReal (p_h x)))
    (hp_n_meas : Measurable p_n) (hp_n_nonneg : ∀ u, 0 ≤ p_n u)
    (hn_pdf : P.map n = volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u)))
    (hy : ∀ ω, y ω = A *ᵥ h ω + n ω) :
    Integrable (fun q : (ν → ℂ) × (ι → ℂ) ↦ p_n (q.1 - A *ᵥ q.2) * p_h q.2)
      (volume.prod volume) := by
  have hjoint := map_obs_signal_eq_withDensity hh_meas hn_meas hindep hp_h_meas hh_pdf
    hp_n_meas hp_n_nonneg hn_pdf hy
  have hy_meas := measurable_obs_of_eq hh_meas hn_meas hy
  refine ⟨(measurable_obsSignalKernel A hp_h_meas hp_n_meas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q ↦ mul_nonneg (hp_n_nonneg _)
    (hp_h_nonneg _)), ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hjoint,
    Measure.map_apply (hy_meas.prodMk hh_meas) MeasurableSet.univ]
  exact measure_lt_top P _

/-- Marginal Lebesgue density of the noisy linear observation `y = A h + n` equals
`marginalObsDensity A p_h p_n` (`subsec:signal-problem`). -/
theorem map_obs_eq_withDensity_marginalObsDensity (hh_meas : Measurable h)
    (hn_meas : Measurable n) (hindep : IndepFun h n P)
    (hp_h_meas : Measurable p_h) (hp_h_nonneg : ∀ x, 0 ≤ p_h x)
    (hh_pdf : P.map h = volume.withDensity (fun x ↦ ENNReal.ofReal (p_h x)))
    (hp_n_meas : Measurable p_n) (hp_n_nonneg : ∀ u, 0 ≤ p_n u)
    (hn_pdf : P.map n = volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u)))
    (hy : ∀ ω, y ω = A *ᵥ h ω + n ω) :
    P.map y =
      volume.withDensity (fun y₀ ↦ ENNReal.ofReal (marginalObsDensity A p_h p_n y₀)) := by
  have hjoint := map_obs_signal_eq_withDensity hh_meas hn_meas hindep hp_h_meas hh_pdf
    hp_n_meas hp_n_nonneg hn_pdf hy
  have hF_int := integrable_obsSignalKernel hh_meas hn_meas hindep hp_h_meas hp_h_nonneg hh_pdf
    hp_n_meas hp_n_nonneg hn_pdf hy
  have hy_meas := measurable_obs_of_eq hh_meas hn_meas hy
  have hF_meas := measurable_obsSignalKernel A hp_h_meas hp_n_meas
  have hy_fst : y = Prod.fst ∘ (fun ω ↦ (y ω, h ω)) := rfl
  rw [hy_fst, ← Measure.map_map measurable_fst (hy_meas.prodMk hh_meas), hjoint]
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs) _,
    lintegral_prod _ (hF_meas.ennreal_ofReal.indicator (measurable_fst hs)).aemeasurable,
    ← lintegral_indicator hs _]
  refine lintegral_congr_ae ?_
  filter_upwards [hF_int.prod_right_ae] with y₀ hy₀
  by_cases hmem : y₀ ∈ s
  · have h_ind : (fun h₀ : ι → ℂ ↦
        (Prod.fst ⁻¹' s).indicator (fun q ↦ ENNReal.ofReal (p_n (q.1 - A *ᵥ q.2) * p_h q.2))
          (y₀, h₀)) = fun h₀ ↦ ENNReal.ofReal (p_n (y₀ - A *ᵥ h₀) * p_h h₀) := by
      ext h₀; simp [hmem]
    rw [h_ind, Set.indicator_of_mem hmem, marginalObsDensity_def,
      ofReal_integral_eq_lintegral_ofReal hy₀
        (ae_of_all _ fun h₀ ↦ mul_nonneg (hp_n_nonneg _) (hp_h_nonneg _))]
  · simp [hmem]

/-- Under `y = A h + n` with Lebesgue densities `p_h` and `p_n`, the marginal observation density
`marginalObsDensity A p_h p_n (y ω)` is strictly positive `P`-almost everywhere. -/
theorem ae_marginalObsDensity_pos (hh_meas : Measurable h) (hn_meas : Measurable n)
    (hindep : IndepFun h n P) (hp_h_meas : Measurable p_h) (hp_h_nonneg : ∀ x, 0 ≤ p_h x)
    (hh_pdf : P.map h = volume.withDensity (fun x ↦ ENNReal.ofReal (p_h x)))
    (hp_n_meas : Measurable p_n) (hp_n_nonneg : ∀ u, 0 ≤ p_n u)
    (hn_pdf : P.map n = volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u)))
    (hy : ∀ ω, y ω = A *ᵥ h ω + n ω) :
    ∀ᵐ ω ∂P, 0 < marginalObsDensity A p_h p_n (y ω) := by
  have hy_meas := measurable_obs_of_eq hh_meas hn_meas hy
  have hmap := map_obs_eq_withDensity_marginalObsDensity hh_meas hn_meas hindep hp_h_meas
    hp_h_nonneg hh_pdf hp_n_meas hp_n_nonneg hn_pdf hy
  have hm_meas := measurable_marginalObsDensity A hp_h_meas hp_n_meas
  have hZ_meas : MeasurableSet {y₀ : ν → ℂ | ¬ 0 < marginalObsDensity A p_h p_n y₀} :=
    (hm_meas measurableSet_Ioi).compl
  rw [ae_iff]
  change P (y ⁻¹' {y₀ : ν → ℂ | ¬ 0 < marginalObsDensity A p_h p_n y₀}) = 0
  rw [← Measure.map_apply hy_meas hZ_meas, hmap, withDensity_apply _ hZ_meas]
  exact (lintegral_eq_zero_iff hm_meas.ennreal_ofReal).mpr
    (ae_restrict_of_forall_mem hZ_meas fun y₀ hy₀ ↦ ENNReal.ofReal_eq_zero.mpr (not_lt.mp hy₀))

/-- Unnormalized Bayes cross-moment identity against an observation test function `g`
(`eq:cme-bayes`). -/
theorem integral_smul_signal_eq_bayes_integral {g : (ν → ℂ) → ℂ}
    (hh_meas : Measurable h) (hn_meas : Measurable n) (hindep : IndepFun h n P)
    (hp_h_meas : Measurable p_h) (hp_h_nonneg : ∀ x, 0 ≤ p_h x)
    (hh_pdf : P.map h = volume.withDensity (fun x ↦ ENNReal.ofReal (p_h x)))
    (hp_n_meas : Measurable p_n) (hp_n_nonneg : ∀ u, 0 ≤ p_n u)
    (hn_pdf : P.map n = volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u)))
    (hy : ∀ ω, y ω = A *ᵥ h ω + n ω) (hg_meas : Measurable g)
    (hint : Integrable (fun ω ↦ g (y ω) • h ω) P) :
    ∫ ω, g (y ω) • h ω ∂P =
      ∫ y₀, g y₀ • ∫ h₀, ((p_n (y₀ - A *ᵥ h₀) * p_h h₀ : ℝ) : ℂ) • h₀ := by
  have hy_meas := measurable_obs_of_eq hh_meas hn_meas hy
  have hjoint := map_obs_signal_eq_withDensity hh_meas hn_meas hindep hp_h_meas hh_pdf
    hp_n_meas hp_n_nonneg hn_pdf hy
  have hF_meas := measurable_obsSignalKernel A hp_h_meas hp_n_meas
  let G : (ν → ℂ) × (ι → ℂ) → (ι → ℂ) := fun q ↦ g q.1 • q.2
  have hG_meas : Measurable G := (hg_meas.comp measurable_fst).smul measurable_snd
  have hG_int_map : Integrable G (P.map fun ω ↦ (y ω, h ω)) := by
    rwa [integrable_map_measure hG_meas.aestronglyMeasurable
      (hy_meas.aemeasurable.prodMk hh_meas.aemeasurable)]
  rw [hjoint] at hG_int_map
  have hFG_int : Integrable
      (fun q : (ν → ℂ) × (ι → ℂ) ↦
        (ENNReal.ofReal (p_n (q.1 - A *ᵥ q.2) * p_h q.2)).toReal • G q)
      (volume.prod volume) := by
    rwa [integrable_withDensity_iff_integrable_smul₀' hF_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hG_int_map
  have h_eq_integrand :
      (fun q : (ν → ℂ) × (ι → ℂ) ↦
        (ENNReal.ofReal (p_n (q.1 - A *ᵥ q.2) * p_h q.2)).toReal • G q) =
      fun q ↦ g q.1 • (((p_n (q.1 - A *ᵥ q.2) * p_h q.2 : ℝ) : ℂ) • q.2) := by
    ext q i
    rw [ENNReal.toReal_ofReal (mul_nonneg (hp_n_nonneg _) (hp_h_nonneg _))]
    simp [G, Complex.real_smul, mul_left_comm]
  rw [h_eq_integrand] at hFG_int
  calc
    ∫ ω, g (y ω) • h ω ∂P
      = ∫ q, G q ∂(P.map fun ω ↦ (y ω, h ω)) :=
        (integral_map (hy_meas.aemeasurable.prodMk hh_meas.aemeasurable)
          hG_meas.aestronglyMeasurable).symm
    _ = ∫ q, (ENNReal.ofReal (p_n (q.1 - A *ᵥ q.2) * p_h q.2)).toReal • G q
          ∂(volume.prod volume) := by
        rw [hjoint]
        exact integral_withDensity_eq_integral_toReal_smul hF_meas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) G
    _ = ∫ y₀, ∫ h₀, g y₀ • (((p_n (y₀ - A *ᵥ h₀) * p_h h₀ : ℝ) : ℂ) • h₀) := by
        rw [h_eq_integrand, integral_prod _ hFG_int]
    _ = ∫ y₀, g y₀ • ∫ h₀, ((p_n (y₀ - A *ᵥ h₀) * p_h h₀ : ℝ) : ℂ) • h₀ := by
        refine congrArg (integral volume) (funext fun y₀ ↦ ?_)
        exact integral_smul (𝕜 := ℂ) (g y₀)
          (fun h₀ ↦ ((p_n (y₀ - A *ᵥ h₀) * p_h h₀ : ℝ) : ℂ) • h₀)

private lemma marginalObsDensity_smul_bayesPosteriorMean_ae (hh_meas : Measurable h)
    (hn_meas : Measurable n) (hindep : IndepFun h n P)
    (hp_h_meas : Measurable p_h) (hp_h_nonneg : ∀ x, 0 ≤ p_h x)
    (hh_pdf : P.map h = volume.withDensity (fun x ↦ ENNReal.ofReal (p_h x)))
    (hp_n_meas : Measurable p_n) (hp_n_nonneg : ∀ u, 0 ≤ p_n u)
    (hn_pdf : P.map n = volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u)))
    (hy : ∀ ω, y ω = A *ᵥ h ω + n ω) :
    ∀ᵐ y₀ ∂(volume : Measure (ν → ℂ)),
      marginalObsDensity A p_h p_n y₀ • bayesPosteriorMean A p_h p_n y₀ =
        ∫ h₀, ((p_n (y₀ - A *ᵥ h₀) * p_h h₀ : ℝ) : ℂ) • h₀ := by
  have hF_int := integrable_obsSignalKernel hh_meas hn_meas hindep hp_h_meas hp_h_nonneg hh_pdf
    hp_n_meas hp_n_nonneg hn_pdf hy
  filter_upwards [hF_int.prod_right_ae] with y₀ hy₀_int
  by_cases hm0 : marginalObsDensity A p_h p_n y₀ = 0
  · rw [hm0, zero_smul]
    have hm0_int : ∫ h₀, p_n (y₀ - A *ᵥ h₀) * p_h h₀ = 0 := by
      rwa [← marginalObsDensity_def]
    have hzero_ae : (fun h₀ ↦ p_n (y₀ - A *ᵥ h₀) * p_h h₀) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun h₀ ↦ mul_nonneg (hp_n_nonneg _) (hp_h_nonneg _)) hy₀_int).mp hm0_int
    symm
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hzero_ae] with h₀ hh₀ using by simp [hh₀]
  · rw [bayesPosteriorMean_def]
    have hpull :
        (fun h₀ : ι → ℂ ↦
          ((p_n (y₀ - A *ᵥ h₀) * p_h h₀ / marginalObsDensity A p_h p_n y₀ : ℝ) : ℂ) • h₀) =
        fun h₀ ↦ (marginalObsDensity A p_h p_n y₀)⁻¹ •
          (((p_n (y₀ - A *ᵥ h₀) * p_h h₀ : ℝ) : ℂ) • h₀) := by
      ext h₀ i; simp [div_eq_inv_mul, Complex.real_smul, mul_assoc]
    rw [hpull, integral_smul, smul_smul, mul_inv_cancel₀ hm0, one_smul]

private lemma integrable_bayesPosteriorMean_comp (hh_meas : Measurable h)
    (hn_meas : Measurable n) (hindep : IndepFun h n P)
    (hp_h_meas : Measurable p_h) (hp_h_nonneg : ∀ x, 0 ≤ p_h x)
    (hh_pdf : P.map h = volume.withDensity (fun x ↦ ENNReal.ofReal (p_h x)))
    (hp_n_meas : Measurable p_n) (hp_n_nonneg : ∀ u, 0 ≤ p_n u)
    (hn_pdf : P.map n = volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u)))
    (hy : ∀ ω, y ω = A *ᵥ h ω + n ω) (hh_int : Integrable h P) :
    Integrable (fun ω ↦ bayesPosteriorMean A p_h p_n (y ω)) P := by
  have hy_meas := measurable_obs_of_eq hh_meas hn_meas hy
  have hmap_y := map_obs_eq_withDensity_marginalObsDensity hh_meas hn_meas hindep hp_h_meas
    hp_h_nonneg hh_pdf hp_n_meas hp_n_nonneg hn_pdf hy
  have hjoint := map_obs_signal_eq_withDensity hh_meas hn_meas hindep hp_h_meas hh_pdf
    hp_n_meas hp_n_nonneg hn_pdf hy
  have hF_meas := measurable_obsSignalKernel A hp_h_meas hp_n_meas
  have hbpm_meas := measurable_bayesPosteriorMean A hp_h_meas hp_n_meas
  have hm_meas := measurable_marginalObsDensity A hp_h_meas hp_n_meas
  have hsnd_int : Integrable (Prod.snd : (ν → ℂ) × (ι → ℂ) → ι → ℂ)
      (P.map fun ω ↦ (y ω, h ω)) := by
    rwa [integrable_map_measure measurable_snd.aestronglyMeasurable
      (hy_meas.aemeasurable.prodMk hh_meas.aemeasurable)]
  rw [hjoint, integrable_withDensity_iff_integrable_smul₀' hF_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsnd_int
  have hprod_int : Integrable
      (fun q : (ν → ℂ) × (ι → ℂ) ↦ ((p_n (q.1 - A *ᵥ q.2) * p_h q.2 : ℝ) : ℂ) • q.2)
      (volume.prod volume) := by
    refine hsnd_int.congr (ae_of_all _ fun q ↦ ?_)
    ext i
    dsimp only
    rw [Pi.smul_apply, Pi.smul_apply, ENNReal.toReal_ofReal (mul_nonneg (hp_n_nonneg _)
      (hp_h_nonneg _))]
    simp [Complex.real_smul]
  have h_smul_int : Integrable
      (fun y₀ : ν → ℂ ↦
        (ENNReal.ofReal (marginalObsDensity A p_h p_n y₀)).toReal •
          bayesPosteriorMean A p_h p_n y₀) volume := by
    refine hprod_int.integral_prod_left.congr ?_
    filter_upwards [marginalObsDensity_smul_bayesPosteriorMean_ae hh_meas hn_meas hindep
      hp_h_meas hp_h_nonneg hh_pdf hp_n_meas hp_n_nonneg hn_pdf hy] with y₀ hy₀
    rw [ENNReal.toReal_ofReal (marginalObsDensity_nonneg A hp_h_nonneg hp_n_nonneg y₀), hy₀]
  have h_on_map : Integrable (bayesPosteriorMean A p_h p_n) (P.map y) := by
    rwa [hmap_y, integrable_withDensity_iff_integrable_smul₀' hm_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact (integrable_map_measure hbpm_meas.aestronglyMeasurable hy_meas.aemeasurable).mp h_on_map

/-- Set-integral identity showing that `bayesPosteriorMean A p_h p_n (y ω)` integrates to `h ω`
over every observation preimage `y ⁻¹' s` (`eq:cme-bayes`). -/
theorem setIntegral_preimage_eq_bayesPosteriorMean (hh_meas : Measurable h)
    (hn_meas : Measurable n) (hindep : IndepFun h n P)
    (hp_h_meas : Measurable p_h) (hp_h_nonneg : ∀ x, 0 ≤ p_h x)
    (hh_pdf : P.map h = volume.withDensity (fun x ↦ ENNReal.ofReal (p_h x)))
    (hp_n_meas : Measurable p_n) (hp_n_nonneg : ∀ u, 0 ≤ p_n u)
    (hn_pdf : P.map n = volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u)))
    (hy : ∀ ω, y ω = A *ᵥ h ω + n ω) (hh_int : Integrable h P)
    {s : Set (ν → ℂ)} (hs : MeasurableSet s) :
    ∫ ω in y ⁻¹' s, h ω ∂P = ∫ ω in y ⁻¹' s, bayesPosteriorMean A p_h p_n (y ω) ∂P := by
  have hy_meas := measurable_obs_of_eq hh_meas hn_meas hy
  have hmap_y := map_obs_eq_withDensity_marginalObsDensity hh_meas hn_meas hindep hp_h_meas
    hp_h_nonneg hh_pdf hp_n_meas hp_n_nonneg hn_pdf hy
  have hm_meas := measurable_marginalObsDensity A hp_h_meas hp_n_meas
  have hbpm_meas := measurable_bayesPosteriorMean A hp_h_meas hp_n_meas
  let g : (ν → ℂ) → ℂ := s.indicator fun _ ↦ 1
  have h_ind_eq : (y ⁻¹' s).indicator h = fun ω ↦ g (y ω) • h ω := by
    ext ω; by_cases hω : y ω ∈ s <;> simp [g, hω]
  have hg_int : Integrable (fun ω ↦ g (y ω) • h ω) P :=
    h_ind_eq ▸ hh_int.indicator (hy_meas hs)
  have hlhs : ∫ ω in y ⁻¹' s, h ω ∂P =
      ∫ y₀ in s, (∫ h₀, ((p_n (y₀ - A *ᵥ h₀) * p_h h₀ : ℝ) : ℂ) • h₀) := by
    rw [← integral_indicator (hy_meas hs), h_ind_eq,
      integral_smul_signal_eq_bayes_integral hh_meas hn_meas hindep hp_h_meas hp_h_nonneg
        hh_pdf hp_n_meas hp_n_nonneg hn_pdf hy (measurable_const.indicator hs) hg_int,
      ← integral_indicator hs]
    congr 1; ext y₀; by_cases hy₀ : y₀ ∈ s <;> simp [hy₀]
  have hrhs : ∫ ω in y ⁻¹' s, bayesPosteriorMean A p_h p_n (y ω) ∂P =
      ∫ y₀ in s, marginalObsDensity A p_h p_n y₀ • bayesPosteriorMean A p_h p_n y₀ := by
    rw [← setIntegral_map hs hbpm_meas.aestronglyMeasurable hy_meas.aemeasurable, hmap_y,
      setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        hm_meas.ennreal_ofReal.aemeasurable.restrict
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hs]
    exact setIntegral_congr_ae hs (ae_of_all _ fun y₀ _ ↦ by
      rw [ENNReal.toReal_ofReal (marginalObsDensity_nonneg A hp_h_nonneg hp_n_nonneg y₀)])
  rw [hlhs, hrhs]
  refine setIntegral_congr_ae hs ?_
  filter_upwards [marginalObsDensity_smul_bayesPosteriorMean_ae hh_meas hn_meas hindep
    hp_h_meas hp_h_nonneg hh_pdf hp_n_meas hp_n_nonneg hn_pdf hy] with y₀ hy₀ _
  exact hy₀.symm

/-- Bayes' rule conditional expectation theorem (`eq:cme-bayes`): for independent `h` and `n` with
Lebesgue densities `p_h` and `p_n` and `y = A h + n`, the conditional expectation `P[h | y]` equals
`bayesPosteriorMean A p_h p_n (y ·)` `P`-almost everywhere. -/
theorem condExp_signal_ae_eq_bayesPosteriorMean (hh_meas : Measurable h)
    (hn_meas : Measurable n) (hindep : IndepFun h n P)
    (hp_h_meas : Measurable p_h) (hp_h_nonneg : ∀ x, 0 ≤ p_h x)
    (hh_pdf : P.map h = volume.withDensity (fun x ↦ ENNReal.ofReal (p_h x)))
    (hp_n_meas : Measurable p_n) (hp_n_nonneg : ∀ u, 0 ≤ p_n u)
    (hn_pdf : P.map n = volume.withDensity (fun u ↦ ENNReal.ofReal (p_n u)))
    (hy : ∀ ω, y ω = A *ᵥ h ω + n ω) (hh_int : Integrable h P) :
    P[h | MeasurableSpace.comap y inferInstance] =ᵐ[P]
      fun ω ↦ bayesPosteriorMean A p_h p_n (y ω) := by
  have hy_meas := measurable_obs_of_eq hh_meas hn_meas hy
  have hbpm_int := integrable_bayesPosteriorMean_comp hh_meas hn_meas hindep hp_h_meas hp_h_nonneg
    hh_pdf hp_n_meas hp_n_nonneg hn_pdf hy hh_int
  have hbpm_meas : StronglyMeasurable[MeasurableSpace.comap y inferInstance]
      (fun ω ↦ bayesPosteriorMean A p_h p_n (y ω)) :=
    ((measurable_bayesPosteriorMean A hp_h_meas hp_n_meas).stronglyMeasurable).comp_measurable
      (comap_measurable y)
  have : SigmaFinite (P.trim hy_meas.comap_le) := inferInstance
  refine (ae_eq_condExp_of_forall_setIntegral_eq hy_meas.comap_le hh_int
    (fun _ _ _ ↦ hbpm_int.integrableOn) ?_ hbpm_meas.aestronglyMeasurable).symm
  rintro t ⟨s, hs, rfl⟩ _
  exact (setIntegral_preimage_eq_bayesPosteriorMean hh_meas hn_meas hindep hp_h_meas hp_h_nonneg
    hh_pdf hp_n_meas hp_n_nonneg hn_pdf hy hh_int hs).symm

end BayesRule

/-! ### 3. Conditionally Gaussian VAE Likelihood Decomposition and ELBO -/

section VaeElbo

variable {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]

private lemma measurable_matrix_inv {C_θ : κ → Matrix ι ι ℂ} (hC : Measurable C_θ) :
    Measurable fun z ↦ (C_θ z)⁻¹ := by
  have hdet_mat : Measurable (Matrix.det : Matrix ι ι ℂ → ℂ) :=
    (continuous_id.matrix_det).measurable
  have hdet : Measurable fun z ↦ ((C_θ z).det)⁻¹ := measurable_inv.comp (hdet_mat.comp hC)
  have hadj : Measurable fun z ↦ (C_θ z).adjugate :=
    continuous_id.matrix_adjugate.measurable.comp hC
  have heq : (fun z ↦ (C_θ z)⁻¹) = fun z ↦ ((C_θ z).det)⁻¹ • (C_θ z).adjugate := by
    ext z i j; simp [Matrix.inv_def]
  rw [heq]
  exact continuous_smul.measurable.comp (hdet.prodMk hadj)

/-- Measurability of `z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h` under measurable
positive-definite decoder maps. -/
theorem measurable_properComplexGaussianPDFReal_of_posDef
    {μ_θ : κ → ι → ℂ} {C_θ : κ → Matrix ι ι ℂ}
    (hμ : Measurable μ_θ) (hC_meas : Measurable C_θ) (hC : ∀ z, (C_θ z).PosDef) (h : ι → ℂ) :
    Measurable fun z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h := by
  have heq : (fun z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h) = fun z ↦
      Real.exp (-(star (h - μ_θ z) ⬝ᵥ ((C_θ z)⁻¹ *ᵥ (h - μ_θ z))).re) /
        (Real.pi ^ Fintype.card ι * (C_θ z).det.re) :=
    funext fun z ↦ properComplexGaussianPDFReal_of_posDef (μ_θ z) h (hC z)
  rw [heq]
  have hinv := measurable_matrix_inv hC_meas
  have hquad : Measurable fun z ↦ (star (h - μ_θ z) ⬝ᵥ ((C_θ z)⁻¹ *ᵥ (h - μ_θ z))).re := by
    refine Complex.continuous_re.measurable.comp ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.sub_apply]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    refine (continuous_star.measurable.comp
      (measurable_const.sub ((measurable_pi_apply i).comp hμ))).mul ?_
    exact Finset.measurable_sum _ fun j _ ↦
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hinv)).mul
        (measurable_const.sub ((measurable_pi_apply j).comp hμ)))
  have hden : Measurable fun z ↦ Real.pi ^ Fintype.card ι * (C_θ z).det.re :=
    measurable_const.mul (Complex.continuous_re.measurable.comp
      ((continuous_id.matrix_det).measurable.comp hC_meas))
  exact (Real.continuous_exp.measurable.comp hquad.neg).div hden

/-- Uniform upper bound and integrability of `z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h`
on any finite measure `p_z` whenever `(C_θ z).det.re` is uniformly bounded away from zero. -/
theorem integrable_properComplexGaussianPDFReal_of_det_ge {p_z : Measure κ} [IsFiniteMeasure p_z]
    {μ_θ : κ → ι → ℂ} {C_θ : κ → Matrix ι ι ℂ}
    (hμ : Measurable μ_θ) (hC_meas : Measurable C_θ) (hC : ∀ z, (C_θ z).PosDef)
    {δ : ℝ} (hδ : 0 < δ) (hdet : ∀ z, δ ≤ (C_θ z).det.re) (h : ι → ℂ) :
    Integrable (fun z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h) p_z := by
  have hmeas := measurable_properComplexGaussianPDFReal_of_posDef hμ hC_meas hC h
  refine Integrable.mono' (integrable_const (1 / (Real.pi ^ Fintype.card ι * δ)))
    hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (properComplexGaussianPDFReal_nonneg (μ_θ z) (C_θ z) h),
    properComplexGaussianPDFReal_of_posDef (μ_θ z) h (hC z)]
  have hinv_pos : ((C_θ z)⁻¹).PosDef := (hC z).inv
  have hquad_nonneg : 0 ≤ (star (h - μ_θ z) ⬝ᵥ ((C_θ z)⁻¹ *ᵥ (h - μ_θ z))).re :=
    (Complex.nonneg_iff.mp (hinv_pos.posSemidef.dotProduct_mulVec_nonneg (h - μ_θ z))).1
  have hexp_le : Real.exp (-(star (h - μ_θ z) ⬝ᵥ ((C_θ z)⁻¹ *ᵥ (h - μ_θ z))).re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hquad_nonneg)
  have hpi_pos : 0 < Real.pi ^ Fintype.card ι := pow_pos Real.pi_pos _
  exact div_le_div₀ zero_le_one hexp_le (mul_pos hpi_pos hδ)
    (mul_le_mul_of_nonneg_left (hdet z) hpi_pos.le)

/-- Strict positivity of the conditionally Gaussian marginal density `cgMarginalDensity` (`eq:p_h`)
under positive-definite decoder covariances. -/
theorem cgMarginalDensity_pos {p_z : Measure κ} [IsProbabilityMeasure p_z]
    {μ_θ : κ → ι → ℂ} {C_θ : κ → Matrix ι ι ℂ} {h : ι → ℂ} (hC : ∀ z, (C_θ z).PosDef)
    (h_int : Integrable (fun z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h) p_z) :
    0 < cgMarginalDensity p_z μ_θ C_θ h := by
  rw [cgMarginalDensity_def, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun z ↦ properComplexGaussianPDFReal_nonneg (μ_θ z) (C_θ z) h) h_int]
  have hsupp : Function.support (fun z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h) =
      Set.univ :=
    Set.eq_univ_of_forall fun z ↦ (properComplexGaussianPDFReal_pos (μ_θ z) h (hC z)).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Representation of `cgPosteriorMeasure` (`eq:posterior`) as Mathlib's exponentially tilted
measure `p_z.tilted (fun z ↦ Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h))`. -/
theorem cgPosteriorMeasure_eq_tilted (p_z : Measure κ) {μ_θ : κ → ι → ℂ}
    {C_θ : κ → Matrix ι ι ℂ} {h : ι → ℂ} (hC : ∀ z, (C_θ z).PosDef) :
    cgPosteriorMeasure p_z μ_θ C_θ h =
      p_z.tilted (fun z ↦ Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h)) := by
  have hexp : ∀ z, Real.exp (Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h)) =
      properComplexGaussianPDFReal (μ_θ z) (C_θ z) h :=
    fun z ↦ Real.exp_log (properComplexGaussianPDFReal_pos (μ_θ z) h (hC z))
  rw [cgPosteriorMeasure_def, Measure.tilted]
  congr with z
  rw [cgPosteriorDensity_def, cgMarginalDensity_def]
  simp_rw [hexp]

/-- Under positive-definite decoder covariances and integrable likelihood, `cgPosteriorMeasure` is
a probability measure (`eq:posterior`). -/
theorem isProbabilityMeasure_cgPosteriorMeasure {p_z : Measure κ} [IsProbabilityMeasure p_z]
    {μ_θ : κ → ι → ℂ} {C_θ : κ → Matrix ι ι ℂ} {h : ι → ℂ} (hC : ∀ z, (C_θ z).PosDef)
    (h_int : Integrable (fun z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h) p_z) :
    IsProbabilityMeasure (cgPosteriorMeasure p_z μ_θ C_θ h) := by
  rw [cgPosteriorMeasure_eq_tilted p_z hC]
  exact isProbabilityMeasure_tilted (h_int.congr (ae_of_all _ fun z ↦
    (Real.exp_log (properComplexGaussianPDFReal_pos (μ_θ z) h (hC z))).symm))

/-- Finiteness of the posterior KL divergence `klDiv q (cgPosteriorMeasure p_z μ_θ C_θ h)` whenever
`klDiv q p_z ≠ ⊤`, `p_θ(h | z)` is `p_z`-integrable, and `log p_θ(h | z)` is `q`-integrable
(`eq:elbo-gap`). -/
theorem klDiv_cgPosteriorMeasure_ne_top {q p_z : Measure κ} [IsProbabilityMeasure q]
    [IsProbabilityMeasure p_z] {μ_θ : κ → ι → ℂ} {C_θ : κ → Matrix ι ι ℂ} {h : ι → ℂ}
    (hkl : klDiv q p_z ≠ ⊤) (hC : ∀ z, (C_θ z).PosDef)
    (h_int_marg : Integrable (fun z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h) p_z)
    (h_int_log : Integrable (fun z ↦ Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h)) q) :
    klDiv q (cgPosteriorMeasure p_z μ_θ C_θ h) ≠ ⊤ := by
  obtain ⟨hq_ac, hllr_int⟩ := klDiv_ne_top_iff.mp hkl
  have hf_exp_int : Integrable
      (fun z ↦ Real.exp (Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h))) p_z :=
    h_int_marg.congr (ae_of_all _ fun z ↦
      (Real.exp_log (properComplexGaussianPDFReal_pos (μ_θ z) h (hC z))).symm)
  rw [cgPosteriorMeasure_eq_tilted p_z hC]
  exact klDiv_ne_top (hq_ac.trans (absolutelyContinuous_tilted hf_exp_int))
    (integrable_llr_tilted_right hq_ac h_int_log hllr_int hf_exp_int)

/-- Expectation formula for the posterior KL divergence (`eq:elbo-gap`):
`D_KL(q ‖ p_θ(· | h)) = E_q[log (dq / dp_θ(· | h))]`. -/
theorem toReal_klDiv_cgPosteriorMeasure {q p_z : Measure κ} [IsProbabilityMeasure q]
    [IsProbabilityMeasure p_z] {μ_θ : κ → ι → ℂ} {C_θ : κ → Matrix ι ι ℂ} {h : ι → ℂ}
    (hkl : klDiv q p_z ≠ ⊤) (hC : ∀ z, (C_θ z).PosDef)
    (h_int_marg : Integrable (fun z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h) p_z) :
    (klDiv q (cgPosteriorMeasure p_z μ_θ C_θ h)).toReal =
      ∫ z, llr q (cgPosteriorMeasure p_z μ_θ C_θ h) z ∂q := by
  have : IsProbabilityMeasure (cgPosteriorMeasure p_z μ_θ C_θ h) :=
    isProbabilityMeasure_cgPosteriorMeasure hC h_int_marg
  obtain ⟨hq_ac, _⟩ := klDiv_ne_top_iff.mp hkl
  have hf_exp_int : Integrable
      (fun z ↦ Real.exp (Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h))) p_z :=
    h_int_marg.congr (ae_of_all _ fun z ↦
      (Real.exp_log (properComplexGaussianPDFReal_pos (μ_θ z) h (hC z))).symm)
  have hac_post : q ≪ cgPosteriorMeasure p_z μ_θ C_θ h := by
    rw [cgPosteriorMeasure_eq_tilted p_z hC]
    exact hq_ac.trans (absolutelyContinuous_tilted hf_exp_int)
  exact toReal_klDiv_of_measure_eq hac_post (measure_univ.trans measure_univ.symm)

/-- Exact VAE log-likelihood decomposition (`eq:log-like`):
`log p_θ(h) = L_{θ,φ}(h) + D_KL(q ‖ p_θ(· | h))`. -/
theorem log_cgMarginalDensity_eq_vaeElbo_add_klDiv {q p_z : Measure κ} [IsProbabilityMeasure q]
    [IsProbabilityMeasure p_z] {μ_θ : κ → ι → ℂ} {C_θ : κ → Matrix ι ι ℂ} {h : ι → ℂ}
    (hkl : klDiv q p_z ≠ ⊤) (hC : ∀ z, (C_θ z).PosDef)
    (h_int_marg : Integrable (fun z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h) p_z)
    (h_int_log : Integrable (fun z ↦ Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h)) q) :
    Real.log (cgMarginalDensity p_z μ_θ C_θ h) =
      vaeElbo q p_z μ_θ C_θ h + (klDiv q (cgPosteriorMeasure p_z μ_θ C_θ h)).toReal := by
  obtain ⟨hq_ac, hllr_int⟩ := klDiv_ne_top_iff.mp hkl
  let f : κ → ℝ := fun z ↦ Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h)
  have hexp : ∀ z, Real.exp (f z) = properComplexGaussianPDFReal (μ_θ z) (C_θ z) h :=
    fun z ↦ Real.exp_log (properComplexGaussianPDFReal_pos (μ_θ z) h (hC z))
  have hf_exp_int : Integrable (fun z ↦ Real.exp (f z)) p_z :=
    h_int_marg.congr (ae_of_all _ fun z ↦ (hexp z).symm)
  rw [toReal_klDiv_cgPosteriorMeasure hkl hC h_int_marg, cgPosteriorMeasure_eq_tilted p_z hC,
    integral_llr_tilted_right hq_ac h_int_log hf_exp_int hllr_int, vaeElbo_def,
    toReal_klDiv_of_measure_eq hq_ac (measure_univ.trans measure_univ.symm), cgMarginalDensity_def]
  have h_eq_int : (∫ z, Real.exp (f z) ∂p_z) =
      ∫ z, properComplexGaussianPDFReal (μ_θ z) (C_θ z) h ∂p_z :=
    integral_congr_ae (ae_of_all _ fun z ↦ hexp z)
  rw [h_eq_int]
  ring

/-- Evidence lower bound (`eq:log-like`, `eq:elbo-gap`): `vaeElbo q p_z μ_θ C_θ h ≤ log p_θ(h)`. -/
theorem vaeElbo_le_log_cgMarginalDensity {q p_z : Measure κ} [IsProbabilityMeasure q]
    [IsProbabilityMeasure p_z] {μ_θ : κ → ι → ℂ} {C_θ : κ → Matrix ι ι ℂ} {h : ι → ℂ}
    (hkl : klDiv q p_z ≠ ⊤) (hC : ∀ z, (C_θ z).PosDef)
    (h_int_marg : Integrable (fun z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h) p_z)
    (h_int_log : Integrable (fun z ↦ Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h)) q) :
    vaeElbo q p_z μ_θ C_θ h ≤ Real.log (cgMarginalDensity p_z μ_θ C_θ h) := by
  rw [log_cgMarginalDensity_eq_vaeElbo_add_klDiv hkl hC h_int_marg h_int_log]
  linarith [ENNReal.toReal_nonneg (a := klDiv q (cgPosteriorMeasure p_z μ_θ C_θ h))]

/-- Tightness of the evidence lower bound (`eq:log-like`, `eq:elbo-gap`): equality
`vaeElbo q p_z μ_θ C_θ h = log p_θ(h)` holds if and only if `q = cgPosteriorMeasure p_z μ_θ C_θ h`.
-/
theorem vaeElbo_eq_log_cgMarginalDensity_iff {q p_z : Measure κ} [IsProbabilityMeasure q]
    [IsProbabilityMeasure p_z] {μ_θ : κ → ι → ℂ} {C_θ : κ → Matrix ι ι ℂ} {h : ι → ℂ}
    (hkl : klDiv q p_z ≠ ⊤) (hC : ∀ z, (C_θ z).PosDef)
    (h_int_marg : Integrable (fun z ↦ properComplexGaussianPDFReal (μ_θ z) (C_θ z) h) p_z)
    (h_int_log : Integrable (fun z ↦ Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h)) q) :
    vaeElbo q p_z μ_θ C_θ h = Real.log (cgMarginalDensity p_z μ_θ C_θ h) ↔
      q = cgPosteriorMeasure p_z μ_θ C_θ h := by
  have : IsProbabilityMeasure (cgPosteriorMeasure p_z μ_θ C_θ h) :=
    isProbabilityMeasure_cgPosteriorMeasure hC h_int_marg
  have hne_top := klDiv_cgPosteriorMeasure_ne_top hkl hC h_int_marg h_int_log
  rw [log_cgMarginalDensity_eq_vaeElbo_add_klDiv hkl hC h_int_marg h_int_log]
  have h_zero : vaeElbo q p_z μ_θ C_θ h =
      vaeElbo q p_z μ_θ C_θ h + (klDiv q (cgPosteriorMeasure p_z μ_θ C_θ h)).toReal ↔
      (klDiv q (cgPosteriorMeasure p_z μ_θ C_θ h)).toReal = 0 :=
    ⟨fun h_eq ↦ by linarith, fun h0 ↦ by linarith⟩
  rw [h_zero, ENNReal.toReal_eq_zero_iff, or_iff_left hne_top, klDiv_eq_zero_iff]

end VaeElbo

/-! ### 4. Reparameterization, MAP Mode, and Closed-Form Gaussian ELBO Terms -/

section GaussianVaeTerms

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Pushforward of the standard Gaussian prior `p(z) = N(0, I)` under `reparameterizeLatent μ_φ σ_φ`
equals the diagonal-covariance Gaussian encoder `variationalEncoderMeasure μ_φ σ_φ`
(`eq:q_phi`, `eq:prior`, `content/system.tex:134`). -/
theorem map_reparameterizeLatent_latentPriorMeasure
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) :
    (latentPriorMeasure κ).map (reparameterizeLatent μ_φ σ_φ) =
      variationalEncoderMeasure μ_φ σ_φ := by
  let L : Matrix κ κ ℝ := Matrix.diagonal σ_φ
  have hfun : reparameterizeLatent μ_φ σ_φ = fun ε ↦ L.toEuclideanLin ε + μ_φ := by
    ext ε i
    simp [reparameterizeLatent_ofLp_apply, L, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      add_comm]
  have hcov : L * (1 : Matrix κ κ ℝ) * L.transpose = Matrix.diagonal fun i ↦ σ_φ i ^ 2 := by
    simp [L, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, sq]
  rw [latentPriorMeasure_def, variationalEncoderMeasure_def, hfun,
    map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L μ_φ, map_zero, zero_add, hcov]

/-- Random-variable version of the latent reparameterization identity: if `ε ~ N(0, I)`, then
`μ_φ + σ_φ ⊙ ε ~ N(μ_φ, diag(σ_φ²))` (`content/system.tex:134`, `content/model.tex:47`). -/
theorem hasLaw_reparameterizeLatent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → EuclideanSpace ℝ κ} (hε : HasLaw ε (latentPriorMeasure κ) P)
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) :
    HasLaw (fun ω ↦ reparameterizeLatent μ_φ σ_φ (ε ω)) (variationalEncoderMeasure μ_φ σ_φ) P := by
  let L : Matrix κ κ ℝ := Matrix.diagonal σ_φ
  have hfun : reparameterizeLatent μ_φ σ_φ =
      fun z ↦ L.toEuclideanLin.toContinuousLinearMap z + μ_φ := by
    ext z i
    simp [reparameterizeLatent_ofLp_apply, L, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      add_comm]
  have hmeas : Measurable (reparameterizeLatent μ_φ σ_φ) := by
    rw [hfun]
    exact (L.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  rw [← map_reparameterizeLatent_latentPriorMeasure μ_φ σ_φ]
  exact (hasLaw_map (P := latentPriorMeasure κ) hmeas.aemeasurable).comp hε

/-- Strict unimodality of the Gaussian encoder PDF at `μ_φ`: for positive `σ_φ` and any `z ≠ μ_φ`,
`multivariateGaussianPDFReal μ_φ (diag(σ_φ²)) z < multivariateGaussianPDFReal μ_φ (diag(σ_φ²)) μ_φ`
(`content/model.tex:59`). -/
theorem multivariateGaussianPDFReal_variationalEncoder_lt_of_ne
    (μ_φ : EuclideanSpace ℝ κ) {σ_φ : κ → ℝ} (hσ : ∀ i, 0 < σ_φ i)
    {z : EuclideanSpace ℝ κ} (hz : z ≠ μ_φ) :
    multivariateGaussianPDFReal μ_φ (Matrix.diagonal fun i ↦ σ_φ i ^ 2) z <
      multivariateGaussianPDFReal μ_φ (Matrix.diagonal fun i ↦ σ_φ i ^ 2) μ_φ := by
  let S : Matrix κ κ ℝ := Matrix.diagonal fun i ↦ σ_φ i ^ 2
  have hdet : 0 < S.det := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ ↦ sq_pos_of_pos (hσ i)
  have hc_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _) (Real.rpow_pos_of_pos hdet _)
  obtain ⟨i₀, hi₀⟩ : ∃ i, z.ofLp i ≠ μ_φ.ofLp i := by
    by_contra! hall
    exact hz (by ext i; exact hall i)
  have hSinv : S⁻¹ = Matrix.diagonal fun i ↦ (σ_φ i ^ 2)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (sq_pos_of_pos (hσ i)).ne']
    · simp [hij]
  have hquad_eq : ⟪z - μ_φ, S⁻¹.toEuclideanLin (z - μ_φ)⟫_ℝ =
      ∑ i : κ, (z.ofLp i - μ_φ.ofLp i) ^ 2 / σ_φ i ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, hSinv]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, dotProduct,
      star_trivial, WithLp.ofLp_sub, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hquad_pos : 0 < ⟪z - μ_φ, S⁻¹.toEuclideanLin (z - μ_φ)⟫_ℝ := by
    rw [hquad_eq]
    exact Finset.sum_pos' (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀,
        div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)) (sq_pos_of_pos (hσ i₀))⟩
  have hexp_lt : Real.exp (-⟪z - μ_φ, S⁻¹.toEuclideanLin (z - μ_φ)⟫_ℝ / 2) <
      Real.exp (-⟪μ_φ - μ_φ, S⁻¹.toEuclideanLin (μ_φ - μ_φ)⟫_ℝ / 2) := by
    rw [sub_self, map_zero, inner_zero_right]
    exact Real.exp_lt_exp.mpr (by linarith)
  change (multivariateGaussianPDFReal μ_φ S) z < (multivariateGaussianPDFReal μ_φ S) μ_φ
  simp only [multivariateGaussianPDFReal_def]
  exact mul_lt_mul_of_pos_left hexp_lt hc_pos

/-- Global maximum property of the MAP estimate `μ_φ` for the Gaussian encoder density
(`content/model.tex:59`). -/
theorem isMaxOn_multivariateGaussianPDFReal_variationalEncoder
    (μ_φ : EuclideanSpace ℝ κ) {σ_φ : κ → ℝ} (hσ : ∀ i, 0 < σ_φ i) :
    IsMaxOn (multivariateGaussianPDFReal μ_φ (Matrix.diagonal fun i ↦ σ_φ i ^ 2)) Set.univ μ_φ := by
  intro z _
  rcases eq_or_ne z μ_φ with rfl | hne
  · exact le_rfl
  · exact (multivariateGaussianPDFReal_variationalEncoder_lt_of_ne μ_φ hσ hne).le

/-- Uniqueness of the global MAP mode: `z` maximizes the Gaussian encoder density on `Set.univ`
if and only if `z = μ_φ` (`content/model.tex:59`). -/
theorem isMaxOn_multivariateGaussianPDFReal_variationalEncoder_iff
    (μ_φ : EuclideanSpace ℝ κ) {σ_φ : κ → ℝ} (hσ : ∀ i, 0 < σ_φ i) (z : EuclideanSpace ℝ κ) :
    IsMaxOn (multivariateGaussianPDFReal μ_φ (Matrix.diagonal fun i ↦ σ_φ i ^ 2)) Set.univ z ↔
      z = μ_φ := by
  refine ⟨fun hmax ↦ ?_,
    fun hz ↦ hz ▸ isMaxOn_multivariateGaussianPDFReal_variationalEncoder μ_φ hσ⟩
  by_contra hne
  exact not_lt_of_ge (hmax (Set.mem_univ μ_φ))
    (multivariateGaussianPDFReal_variationalEncoder_lt_of_ne μ_φ hσ hne)

/-- Exact closed-form negative log-likelihood of the proper complex Gaussian decoder
(`eq:vae-dec-like`). -/
theorem neg_log_properComplexGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosDef) (h : ι → ℂ) :
    -Real.log (properComplexGaussianPDFReal μ C h) = negDecoderLogLikelihood μ C h := by
  have hd_pos : 0 < C.det.re := (Complex.pos_iff.mp hC.det_pos).1
  have hpi_pos : 0 < Real.pi ^ Fintype.card ι := pow_pos Real.pi_pos _
  have hdet_smul : (((Real.pi : ℂ) • C).det).re = Real.pi ^ Fintype.card ι * C.det.re := by
    rw [Matrix.det_smul]
    have hpow : (Real.pi : ℂ) ^ Fintype.card ι = ((Real.pi ^ Fintype.card ι : ℝ) : ℂ) := by
      norm_cast
    rw [hpow, Complex.re_ofReal_mul]
  rw [properComplexGaussianPDFReal_of_posDef μ h hC, negDecoderLogLikelihood_def, hdet_smul,
    Real.log_div (Real.exp_pos _).ne' (mul_pos hpi_pos hd_pos).ne', Real.log_exp]
  ring

/-- Finiteness of `klDiv (variationalEncoderMeasure μ_φ σ_φ) (latentPriorMeasure κ)` for positive
encoder standard deviations `σ_φ` (`eq:vae-kl`). -/
theorem klDiv_variationalEncoder_latentPrior_ne_top
    (μ_φ : EuclideanSpace ℝ κ) {σ_φ : κ → ℝ} (hσ : ∀ i, 0 < σ_φ i) :
    klDiv (variationalEncoderMeasure μ_φ σ_φ) (latentPriorMeasure κ) ≠ ⊤ := by
  rw [variationalEncoderMeasure_def, latentPriorMeasure_def]
  exact klDiv_multivariateGaussian_ne_top
    (Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hσ i)) Matrix.PosDef.one

/-- Exact closed-form KL divergence between the diagonal Gaussian encoder `N(μ_φ, diag(σ_φ²))` and
the isotropic standard Gaussian prior `N(0, I)` (`eq:vae-kl`). -/
theorem toReal_klDiv_variationalEncoder_latentPrior
    (μ_φ : EuclideanSpace ℝ κ) {σ_φ : κ → ℝ} (hσ : ∀ i, 0 < σ_φ i) :
    (klDiv (variationalEncoderMeasure μ_φ σ_φ) (latentPriorMeasure κ)).toReal =
      analyticEncoderKL μ_φ σ_φ := by
  have hS₁ : (Matrix.diagonal fun i ↦ σ_φ i ^ 2).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hσ i)
  rw [variationalEncoderMeasure_def, latentPriorMeasure_def,
    toReal_klDiv_multivariateGaussian μ_φ 0 hS₁ Matrix.PosDef.one, analyticEncoderKL_def]
  have hdet : Real.log ((1 : Matrix κ κ ℝ).det / (Matrix.diagonal fun i ↦ σ_φ i ^ 2).det) =
      ∑ i : κ, -Real.log (σ_φ i ^ 2) := by
    rw [Matrix.det_one, Matrix.det_diagonal, one_div, Real.log_inv,
      Real.log_prod fun i _ ↦ (sq_pos_of_pos (hσ i)).ne', ← Finset.sum_neg_distrib]
  have htr : ((1 : Matrix κ κ ℝ)⁻¹ * Matrix.diagonal fun i ↦ σ_φ i ^ 2).trace =
      ∑ i : κ, σ_φ i ^ 2 := by
    simp [Matrix.trace_diagonal]
  have hquad : ⟪(0 : EuclideanSpace ℝ κ) - μ_φ,
      (1 : Matrix κ κ ℝ)⁻¹.toEuclideanLin (0 - μ_φ)⟫_ℝ = ∑ i : κ, μ_φ.ofLp i ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, sq]
  rw [hdet, htr, hquad]
  congr 1
  simp only [Finset.sum_add_distrib]
  ring

/-- Combined analytic negative-ELBO identity for the Gaussian encoder `q_φ(· | y)` and proper
complex Gaussian decoder `p_θ(h | ·)` (`eq:vae`, `eq:vae-dec-like`, `eq:vae-kl`). -/
theorem neg_vaeElbo_variationalEncoder_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ_φ : EuclideanSpace ℝ κ) {σ_φ : κ → ℝ} (hσ : ∀ i, 0 < σ_φ i)
    {μ_θ : EuclideanSpace ℝ κ → ι → ℂ} {C_θ : EuclideanSpace ℝ κ → Matrix ι ι ℂ}
    (hC : ∀ z, (C_θ z).PosDef) (h : ι → ℂ) :
    -vaeElbo (variationalEncoderMeasure μ_φ σ_φ) (latentPriorMeasure κ) μ_θ C_θ h =
      (∫ z, negDecoderLogLikelihood (μ_θ z) (C_θ z) h ∂variationalEncoderMeasure μ_φ σ_φ) +
        analyticEncoderKL μ_φ σ_φ := by
  have h_pt : (fun z ↦ -Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h)) =
      fun z ↦ negDecoderLogLikelihood (μ_θ z) (C_θ z) h :=
    funext fun z ↦ neg_log_properComplexGaussianPDFReal (μ_θ z) (hC z) h
  rw [vaeElbo_def, toReal_klDiv_variationalEncoder_latentPrior μ_φ hσ, neg_sub, sub_eq_add_neg,
    ← integral_neg, h_pt, add_comm]

end GaussianVaeTerms

end Papers.arxiv_2307_05352
