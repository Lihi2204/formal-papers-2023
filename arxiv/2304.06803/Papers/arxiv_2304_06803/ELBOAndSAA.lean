module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Burroni, Justin Domke, Daniel
   Sheldon, "Sample Average Approximation for Black-Box VI", arXiv:2304.06803 (v2),
   https://arxiv.org/abs/2304.06803v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.VariationalEntropy
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import PaperLib.Statistics.Bayesian.MisspecifiedLikelihood
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2304_06803.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Variance

/-!
# ELBO Identities, Strong Wolfe Ascent, and Mak–Morton–Wood SAA Bounds

Formalizes the stochastic optimization and variational inference results from Sections 2–3 of
*Sample Average Approximation for Black-Box VI* (`arXiv:2304.06803v2`):

1. **ELBO–KL identity and reparameterization**: exact bridge between `elbo` and Mathlib's
   `InformationTheory.klDiv` against the exact posterior, Gibbs upper bound `elbo ≤ log Z_x` with
   equality iff `q θ = post`, entropy-joint expectation decomposition, and reparameterization
   change-of-variables.
2. **SAA unbiasedness and variance reduction**: expectation and variance of `saaElbo` via
   `ProbabilityTheory.integral_saaIndexedObjective_eq` and
   `ProbabilityTheory.variance_saaIndexedObjective_eq`.
3. **Strong Wolfe line-search conditions for maximization**: exact equivalence between
   `SatisfiesStrongWolfeAscent` and `Optimization.SatisfiesStrongWolfe` on the negated directional
   slice, together with step-length existence from boundedness above along an ascent ray.
4. **Mak–Morton–Wood SAA bounding theorems**: continuous-domain sandwich inequality
   $\mathbb{E}[\mathcal{L}(\theta^*_n)] \le \mathcal{L}(\theta^*) \le
   \mathbb{E}[\hat{\mathcal{L}}_n(\theta^*_n)]$ and monotonic decrease in sample size
   $\mathbb{E}[\hat{\mathcal{L}}_{n+1}(\theta^*_{n+1})] \le
   \mathbb{E}[\hat{\mathcal{L}}_n(\theta^*_n)]$ via leave-one-out averaging and `iIndepFun`,
   illustrated by an explicit 1D Gaussian location variational inference witness where all bounds
   hold strictly.

## Main declarations

* `Papers.arxiv_2304_06803.elbo_eq_log_marginal_sub_klDiv`,
  `Papers.arxiv_2304_06803.elbo_le_log_marginal`,
  `Papers.arxiv_2304_06803.elbo_eq_log_marginal_iff`,
  `Papers.arxiv_2304_06803.elbo_le_elbo_iff_klDiv_le`,
  `Papers.arxiv_2304_06803.elbo_eq_integral_logWeight_reparam`,
  `Papers.arxiv_2304_06803.elbo_eq_integral_log_joint_add_entropy`,
  `Papers.arxiv_2304_06803.elbo_eq_integral_log_joint_add_entropy_reparam`,
  `Papers.arxiv_2304_06803.elbo_eq_variationalELBO`.
* `Papers.arxiv_2304_06803.integral_saaElbo_eq_elbo`,
  `Papers.arxiv_2304_06803.variance_saaElbo_eq`,
  `Papers.arxiv_2304_06803.variance_saaElbo_le`.
* `Papers.arxiv_2304_06803.satisfiesStrongWolfeAscent_iff_satisfiesStrongWolfe_neg`,
  `Papers.arxiv_2304_06803.exists_satisfiesStrongWolfeAscent_of_bddAbove`.
* `Papers.arxiv_2304_06803.mak_morton_wood_sandwich`,
  `Papers.arxiv_2304_06803.saaElbo_succ_eq_average_leaveOneOut`,
  `Papers.arxiv_2304_06803.mak_morton_wood_mono`,
  `Papers.arxiv_2304_06803.mak_morton_wood_mono_pi`,
  `Papers.arxiv_2304_06803.gaussianLocation_mak_morton_wood_strict_witness`.

## Source correspondence

* `background.tex`: ELBO–KL decomposition, entropy
  decomposition, and reparameterization identity.
* `methods.tex` (, items `i)`–`ii)`):
  unbiasedness and variance of `saaElbo`, strong Wolfe ascent conditions, and the two
  Mak–Morton–Wood SAA bounds.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_06803

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

section ELBOAndKL

variable {Θ Z E : Type*}

private lemma integral_pos_of_pos_of_neZero [MeasurableSpace Z] {ν : Measure Z} [NeZero ν]
    {p : Z → ℝ} (hp_pos : ∀ z, 0 < p z) (hp_int : Integrable p ν) :
    0 < ∫ z, p z ∂ν := by
  have hnonneg : 0 ≤ ∫ z, p z ∂ν := integral_nonneg fun z ↦ (hp_pos z).le
  refine lt_of_le_of_ne hnonneg ?_
  intro h0
  have hae : p =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν fun z ↦ (hp_pos z).le) hp_int).mp h0.symm
  have hpos_ae : ∀ᵐ z ∂ν, 0 < p z := ae_of_all ν hp_pos
  have hfalse : ∀ᵐ z ∂ν, False := by
    filter_upwards [hae, hpos_ae] with z hz1 hz2
    exact hz2.ne' hz1
  exact NeZero.ne ν (Measure.measure_univ_eq_zero.mp (by
    simpa only [ae_iff, not_false_eq_true, Set.ofPred_true] using hfalse))

private lemma isProbabilityMeasure_posterior [MeasurableSpace Z] {ν : Measure Z}
    {p : Z → ℝ} (hp_pos : ∀ z, 0 < p z) (hp_int : Integrable p ν)
    (hZx : 0 < ∫ z, p z ∂ν) :
    IsProbabilityMeasure (ν.withDensity fun z ↦ ENNReal.ofReal (p z / ∫ w, p w ∂ν)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hnonneg : 0 ≤ᵐ[ν] fun z ↦ p z / ∫ w, p w ∂ν :=
    ae_of_all ν fun z ↦ (div_pos (hp_pos z) hZx).le
  rw [← ofReal_integral_eq_lintegral_ofReal (hp_int.div_const _) hnonneg,
    integral_div, div_self hZx.ne', ENNReal.ofReal_one]

/-- **ELBO–KL identity**: for a $\sigma$-finite nonzero reference measure `ν`, positive integrable
joint density `p`, and approximating probability measure `q θ` with positive density `qDens θ`,
the ELBO equals the log marginal likelihood minus the KL divergence from `q θ` to the exact
posterior `p(· | x)`. -/
theorem elbo_eq_log_marginal_sub_klDiv [MeasurableSpace Z] {ν : Measure Z} [SigmaFinite ν]
    [NeZero ν] {q : Θ → Measure Z} {p : Z → ℝ} {qDens : Θ → Z → ℝ} {θ : Θ}
    (hp_meas : Measurable p) (hp_pos : ∀ z, 0 < p z) (hp_int : Integrable p ν)
    (hq_meas : Measurable (qDens θ)) (hq_pos : ∀ z, 0 < qDens θ z)
    (hq_eq : q θ = ν.withDensity fun z ↦ ENNReal.ofReal (qDens θ z))
    [IsProbabilityMeasure (q θ)]
    (h_int : Integrable (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) (q θ)) :
    let Zx := ∫ z, p z ∂ν
    let post := ν.withDensity fun z ↦ ENNReal.ofReal (p z / Zx)
    elbo q p qDens θ = Real.log Zx - (klDiv (q θ) post).toReal := by
  intro Zx post
  have hZx : 0 < Zx := integral_pos_of_pos_of_neZero hp_pos hp_int
  have hpost_prob : IsProbabilityMeasure post :=
    isProbabilityMeasure_posterior hp_pos hp_int hZx
  have hq_prob : IsProbabilityMeasure (ν.withDensity fun z ↦ ENNReal.ofReal (qDens θ z)) := by
    rwa [← hq_eq]
  have hpγ_meas : Measurable (fun z ↦ p z / Zx) := hp_meas.div_const Zx
  have hpos_pair : ∀ z, 0 < p z / Zx ∧ 0 < qDens θ z := fun z ↦
    ⟨div_pos (hp_pos z) hZx, hq_pos z⟩
  have hllr_eq : ∀ z, logLikelihoodRatio (fun w ↦ p w / Zx) (qDens θ) z =
      (Real.log (p z) - Real.log (qDens θ z)) - Real.log Zx := fun z ↦ by
    simp only [logLikelihoodRatio_apply]
    rw [div_div, Real.log_div (hp_pos z).ne' (mul_pos hZx (hq_pos z)).ne',
      Real.log_mul hZx.ne' (hq_pos z).ne']
    ring
  have h_int_llr : Integrable (logLikelihoodRatio (fun w ↦ p w / Zx) (qDens θ))
      (ν.withDensity fun z ↦ ENNReal.ofReal (qDens θ z)) := by
    have hfun : logLikelihoodRatio (fun w ↦ p w / Zx) (qDens θ) =
        fun z ↦ (Real.log (p z) - Real.log (qDens θ z)) - Real.log Zx :=
      funext hllr_eq
    rw [hfun, ← hq_eq]
    exact h_int.sub (integrable_const _)
  have hkl := klDiv_withDensity_eq_ofReal_neg_integral ν hpγ_meas hq_meas hpos_pair h_int_llr
  rw [← hq_eq] at hkl
  have hint_neg : -∫ z, logLikelihoodRatio (fun w ↦ p w / Zx) (qDens θ) z ∂(q θ) =
      Real.log Zx - elbo q p qDens θ := by
    have hfun : (fun z ↦ logLikelihoodRatio (fun w ↦ p w / Zx) (qDens θ) z) =
        fun z ↦ (Real.log (p z) - Real.log (qDens θ z)) - Real.log Zx :=
      funext hllr_eq
    rw [hfun, integral_sub h_int (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, elbo_apply]
    ring
  rw [hint_neg] at hkl
  have h_ac_ν : q θ ≪ ν := hq_eq ▸ withDensity_absolutelyContinuous ν _
  have h_ac : q θ ≪ post := h_ac_ν.trans
    (withDensity_absolutelyContinuous' hpγ_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z ↦ (ENNReal.ofReal_pos.mpr (hpos_pair z).1).ne'))
  have h_llr_ν := llr_withDensity_ae_eq ν hq_meas hpγ_meas
    (ae_of_all _ fun z ↦ ⟨hq_pos z, (hpos_pair z).1⟩)
  have h_llr_q : MeasureTheory.llr (q θ) post =ᵐ[q θ]
      fun z ↦ -logLikelihoodRatio (fun w ↦ p w / Zx) (qDens θ) z := by
    filter_upwards [h_ac_ν.ae_eq h_llr_ν] with z hz
    rw [hq_eq]
    rw [hz]
    simp only [logLikelihoodRatio_apply, ← Real.log_inv, inv_div]
  have h_llr_int : Integrable (MeasureTheory.llr (q θ) post) (q θ) := by
    have h_int_q : Integrable (logLikelihoodRatio (fun w ↦ p w / Zx) (qDens θ)) (q θ) := by
      rwa [hq_eq]
    exact h_int_q.neg.congr h_llr_q.symm
  have hnonneg : 0 ≤ Real.log Zx - elbo q p qDens θ := by
    have hg := integral_llr_add_sub_measure_univ_nonneg h_ac h_llr_int
    rw [probReal_univ, probReal_univ, add_sub_cancel_right, integral_congr_ae h_llr_q,
      integral_neg, hint_neg] at hg
    exact hg
  rw [hkl, ENNReal.toReal_ofReal hnonneg]
  ring

/-- **ELBO upper bound (evidence lower bound)**: under the hypotheses of
`elbo_eq_log_marginal_sub_klDiv`, `elbo q p qDens θ ≤ Real.log (∫ z, p z ∂ν)`. -/
theorem elbo_le_log_marginal [MeasurableSpace Z] {ν : Measure Z} [SigmaFinite ν] [NeZero ν]
    {q : Θ → Measure Z} {p : Z → ℝ} {qDens : Θ → Z → ℝ} {θ : Θ}
    (hp_meas : Measurable p) (hp_pos : ∀ z, 0 < p z) (hp_int : Integrable p ν)
    (hq_meas : Measurable (qDens θ)) (hq_pos : ∀ z, 0 < qDens θ z)
    (hq_eq : q θ = ν.withDensity fun z ↦ ENNReal.ofReal (qDens θ z))
    [IsProbabilityMeasure (q θ)]
    (h_int : Integrable (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) (q θ)) :
    elbo q p qDens θ ≤ Real.log (∫ z, p z ∂ν) := by
  have hid := elbo_eq_log_marginal_sub_klDiv hp_meas hp_pos hp_int hq_meas hq_pos hq_eq h_int
  dsimp only at hid
  linarith [ENNReal.toReal_nonneg (a := klDiv (q θ)
    (ν.withDensity fun z ↦ ENNReal.ofReal (p z / ∫ w, p w ∂ν)))]

/-- **Exact-posterior attainment**: the ELBO equals the log marginal likelihood if and only if
`q θ` equals the exact Bayesian posterior. -/
theorem elbo_eq_log_marginal_iff [MeasurableSpace Z] {ν : Measure Z} [SigmaFinite ν] [NeZero ν]
    {q : Θ → Measure Z} {p : Z → ℝ} {qDens : Θ → Z → ℝ} {θ : Θ}
    (hp_meas : Measurable p) (hp_pos : ∀ z, 0 < p z) (hp_int : Integrable p ν)
    (hq_meas : Measurable (qDens θ)) (hq_pos : ∀ z, 0 < qDens θ z)
    (hq_eq : q θ = ν.withDensity fun z ↦ ENNReal.ofReal (qDens θ z))
    [IsProbabilityMeasure (q θ)]
    (h_int : Integrable (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) (q θ)) :
    let Zx := ∫ z, p z ∂ν
    let post := ν.withDensity fun z ↦ ENNReal.ofReal (p z / Zx)
    elbo q p qDens θ = Real.log Zx ↔ q θ = post := by
  intro Zx post
  have hZx : 0 < Zx := integral_pos_of_pos_of_neZero hp_pos hp_int
  have hpost_prob : IsProbabilityMeasure post :=
    isProbabilityMeasure_posterior hp_pos hp_int hZx
  have h_ac_ν : q θ ≪ ν := hq_eq ▸ withDensity_absolutelyContinuous ν _
  have hpγ_meas : Measurable (fun z ↦ p z / Zx) := hp_meas.div_const Zx
  have h_ac : q θ ≪ post := h_ac_ν.trans
    (withDensity_absolutelyContinuous' hpγ_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z ↦ (ENNReal.ofReal_pos.mpr (div_pos (hp_pos z) hZx)).ne'))
  have h_llr_ν := llr_withDensity_ae_eq ν hq_meas hpγ_meas
    (ae_of_all _ fun z ↦ ⟨hq_pos z, div_pos (hp_pos z) hZx⟩)
  have hllr_eq : ∀ z, logLikelihoodRatio (fun w ↦ p w / Zx) (qDens θ) z =
      (Real.log (p z) - Real.log (qDens θ z)) - Real.log Zx := fun z ↦ by
    simp only [logLikelihoodRatio_apply]
    rw [div_div, Real.log_div (hp_pos z).ne' (mul_pos hZx (hq_pos z)).ne',
      Real.log_mul hZx.ne' (hq_pos z).ne']
    ring
  have h_llr_q : MeasureTheory.llr (q θ) post =ᵐ[q θ]
      fun z ↦ -logLikelihoodRatio (fun w ↦ p w / Zx) (qDens θ) z := by
    filter_upwards [h_ac_ν.ae_eq h_llr_ν] with z hz
    rw [hq_eq]
    rw [hz]
    simp only [logLikelihoodRatio_apply, ← Real.log_inv, inv_div]
  have h_llr_int : Integrable (MeasureTheory.llr (q θ) post) (q θ) := by
    have hfun : logLikelihoodRatio (fun w ↦ p w / Zx) (qDens θ) =
        fun z ↦ (Real.log (p z) - Real.log (qDens θ z)) - Real.log Zx :=
      funext hllr_eq
    have h_int_q : Integrable (logLikelihoodRatio (fun w ↦ p w / Zx) (qDens θ)) (q θ) := by
      rw [hfun]
      exact h_int.sub (integrable_const _)
    exact h_int_q.neg.congr h_llr_q.symm
  have hne : klDiv (q θ) post ≠ ∞ := klDiv_ne_top h_ac h_llr_int
  have hid := elbo_eq_log_marginal_sub_klDiv hp_meas hp_pos hp_int hq_meas hq_pos hq_eq h_int
  dsimp only at hid
  rw [← klDiv_eq_zero_iff (μ := q θ) (ν := post)]
  constructor
  · intro heq
    have h0 : (klDiv (q θ) post).toReal = 0 := by linarith
    rw [← ENNReal.ofReal_toReal hne, h0, ENNReal.ofReal_zero]
  · intro h0
    rw [h0, ENNReal.toReal_zero, sub_zero] at hid
    exact hid

/-- **KL minimization via ELBO maximization**: under the hypotheses of
`elbo_eq_log_marginal_sub_klDiv` at `θ₁` and `θ₂`, maximizing the ELBO is equivalent to minimizing
the KL divergence to the exact posterior. -/
theorem elbo_le_elbo_iff_klDiv_le [MeasurableSpace Z] {ν : Measure Z} [SigmaFinite ν] [NeZero ν]
    {q : Θ → Measure Z} {p : Z → ℝ} {qDens : Θ → Z → ℝ} {θ₁ θ₂ : Θ}
    (hp_meas : Measurable p) (hp_pos : ∀ z, 0 < p z) (hp_int : Integrable p ν)
    (hq_meas₁ : Measurable (qDens θ₁)) (hq_pos₁ : ∀ z, 0 < qDens θ₁ z)
    (hq_eq₁ : q θ₁ = ν.withDensity fun z ↦ ENNReal.ofReal (qDens θ₁ z))
    [IsProbabilityMeasure (q θ₁)]
    (h_int₁ : Integrable (fun z ↦ Real.log (p z) - Real.log (qDens θ₁ z)) (q θ₁))
    (hq_meas₂ : Measurable (qDens θ₂)) (hq_pos₂ : ∀ z, 0 < qDens θ₂ z)
    (hq_eq₂ : q θ₂ = ν.withDensity fun z ↦ ENNReal.ofReal (qDens θ₂ z))
    [IsProbabilityMeasure (q θ₂)]
    (h_int₂ : Integrable (fun z ↦ Real.log (p z) - Real.log (qDens θ₂ z)) (q θ₂)) :
    let Zx := ∫ z, p z ∂ν
    let post := ν.withDensity fun z ↦ ENNReal.ofReal (p z / Zx)
    elbo q p qDens θ₁ ≤ elbo q p qDens θ₂ ↔
      (klDiv (q θ₂) post).toReal ≤ (klDiv (q θ₁) post).toReal := by
  have h₁ := elbo_eq_log_marginal_sub_klDiv hp_meas hp_pos hp_int hq_meas₁ hq_pos₁ hq_eq₁ h_int₁
  have h₂ := elbo_eq_log_marginal_sub_klDiv hp_meas hp_pos hp_int hq_meas₂ hq_pos₂ hq_eq₂ h_int₂
  dsimp only at h₁ h₂ ⊢
  constructor <;> intro h <;> linarith

/-- **Entropy decomposition**: when $\ln p(Z, x)$ and $\ln q_\theta(Z)$ are integrable under
$q_\theta$, the ELBO decomposes as $\mathbb{E}_{q_\theta}[\ln p(Z, x)] + \mathbb{H}(q_\theta)$. -/
theorem elbo_eq_integral_log_joint_add_entropy [MeasurableSpace Z] {q : Θ → Measure Z}
    {p : Z → ℝ} {qDens : Θ → Z → ℝ} {θ : Θ}
    (hp_int : Integrable (fun z ↦ Real.log (p z)) (q θ))
    (hq_int : Integrable (fun z ↦ Real.log (qDens θ z)) (q θ)) :
    elbo q p qDens θ =
      (∫ z, Real.log (p z) ∂(q θ)) + (-∫ z, Real.log (qDens θ z) ∂(q θ)) := by
  rw [elbo_apply, integral_sub hp_int hq_int, sub_eq_add_neg]

/-- **Reparameterization trick**: if $q_\theta$ is the pushforward of `qBase` along `reparam θ`,
then $\mathcal{L}(\theta) = \mathbb{E}_{\epsilon \sim q_{\mathrm{base}}}[v_\theta(\epsilon)]$. -/
theorem elbo_eq_integral_logWeight_reparam [MeasurableSpace Z] [MeasurableSpace E]
    {q : Θ → Measure Z} {qBase : Measure E} {p : Z → ℝ} {qDens : Θ → Z → ℝ}
    {reparam : Θ → E → Z} {θ : Θ}
    (hq : q θ = qBase.map (reparam θ)) (hrep : AEMeasurable (reparam θ) qBase)
    (hsm : AEStronglyMeasurable (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) (q θ)) :
    elbo q p qDens θ = ∫ ε, logWeight p qDens reparam θ ε ∂qBase := by
  rw [elbo_apply, hq, integral_map hrep (by rwa [← hq])]
  simp only [logWeight_apply]

/-- **Reparameterized entropy decomposition**: when $q_\theta$ is the pushforward of `qBase` along
`reparam θ` and both reparameterized log-densities are integrable under `qBase`,
$\mathcal{L}(\theta) = \mathbb{E}_{\epsilon \sim q_{\mathrm{base}}}[\ln p(z_\theta(\epsilon))] +
(-\mathbb{E}_{\epsilon \sim q_{\mathrm{base}}}[\ln q_\theta(z_\theta(\epsilon))])$. -/
theorem elbo_eq_integral_log_joint_add_entropy_reparam [MeasurableSpace Z] [MeasurableSpace E]
    {q : Θ → Measure Z} {qBase : Measure E} {p : Z → ℝ} {qDens : Θ → Z → ℝ}
    {reparam : Θ → E → Z} {θ : Θ}
    (hq : q θ = qBase.map (reparam θ)) (hrep : AEMeasurable (reparam θ) qBase)
    (hp_int : Integrable (fun ε ↦ Real.log (p (reparam θ ε))) qBase)
    (hq_int : Integrable (fun ε ↦ Real.log (qDens θ (reparam θ ε))) qBase)
    (hsm : AEStronglyMeasurable (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) (q θ)) :
    elbo q p qDens θ =
      (∫ ε, Real.log (p (reparam θ ε)) ∂qBase) +
        (-∫ ε, Real.log (qDens θ (reparam θ ε)) ∂qBase) := by
  rw [elbo_eq_integral_logWeight_reparam hq hrep hsm]
  simp only [logWeight_apply]
  rw [integral_sub hp_int hq_int, sub_eq_add_neg]

/-- **Bridge to canonical `InformationTheory.variationalELBO`**: when $q_\theta$ has
everywhere-positive density `qDens θ` against reference measure `ν` and positive target density `p`,
`elbo q p qDens θ` coincides with `InformationTheory.variationalELBO ν p (qDens θ)`. -/
theorem elbo_eq_variationalELBO [MeasurableSpace Z] {ν : Measure Z} {q : Θ → Measure Z}
    {p : Z → ℝ} {qDens : Θ → Z → ℝ} {θ : Θ}
    (hp_pos : ∀ z, 0 < p z) (hq_pos : ∀ z, 0 < qDens θ z)
    (hq_meas : Measurable (qDens θ))
    (hq_eq : q θ = ν.withDensity fun z ↦ ENNReal.ofReal (qDens θ z)) :
    elbo q p qDens θ = InformationTheory.variationalELBO ν p (qDens θ) := by
  rw [elbo_apply, hq_eq, InformationTheory.variationalELBO_def,
    integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hq_pos z).le]
  rw [Real.log_div (hp_pos z).ne' (hq_pos z).ne']

end ELBOAndKL

section SAAUnbiasednessAndVariance

variable {Θ Z E Ω ι : Type*}

/-- **Unbiasedness of the SAA training objective**: for a nonempty finite sample index `ι` of
random draws `ε i` from `qBase`, $\mathbb{E}[\hat{\mathcal{L}}_{\boldsymbol{\epsilon}}(\theta)]
= \mathcal{L}(\theta)$. -/
theorem integral_saaElbo_eq_elbo [MeasurableSpace Z] [MeasurableSpace E] [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} {q : Θ → Measure Z} {qBase : Measure E}
    {p : Z → ℝ} {qDens : Θ → Z → ℝ} {reparam : Θ → E → Z} {ε : ι → Ω → E} {θ : Θ}
    (hrep : AEMeasurable (reparam θ) qBase) (hq : q θ = qBase.map (reparam θ))
    (hsm : AEStronglyMeasurable (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) (q θ))
    (hε_meas : ∀ i : ι, AEMeasurable (ε i) P) (hε_law : ∀ i : ι, P.map (ε i) = qBase)
    (hint_base : Integrable (logWeight p qDens reparam θ) qBase) :
    ∫ ω, saaElbo p qDens reparam (fun i ↦ ε i ω) θ ∂P = elbo q p qDens θ := by
  have hint : ∀ i : ι, Integrable (fun ω ↦ logWeight p qDens reparam θ (ε i ω)) P := fun i ↦ by
    have hi : Integrable (logWeight p qDens reparam θ) (P.map (ε i)) := by rwa [hε_law i]
    exact hi.comp_aemeasurable (hε_meas i)
  have hmean : ∀ i : ι, ∫ ω, logWeight p qDens reparam θ (ε i ω) ∂P = elbo q p qDens θ :=
    fun i ↦ by
      rw [← integral_map (hε_meas i) (by rw [hε_law i]; exact hint_base.aestronglyMeasurable),
        hε_law i, ← elbo_eq_integral_logWeight_reparam hq hrep hsm]
  simp only [saaElbo_def]
  exact integral_saaIndexedObjective_eq hint hmean

/-- **Variance of the SAA training objective**: for pairwise independent $L^2$ draws with common
log-weight variance $\sigma^2$, $\mathrm{Var}(\hat{\mathcal{L}}_{\boldsymbol{\epsilon}}(\theta))
= \sigma^2 / |\iota|$. -/
theorem variance_saaElbo_eq [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {p : Z → ℝ} {qDens : Θ → Z → ℝ} {reparam : Θ → E → Z} {ε : ι → Ω → E} {θ : Θ} {σSq : ℝ}
    (hL2 : ∀ i : ι, MemLp (fun ω ↦ logWeight p qDens reparam θ (ε i ω)) 2 P)
    (hindep : Pairwise fun i j ↦
      (fun ω ↦ logWeight p qDens reparam θ (ε i ω)) ⟂ᵢ[P]
        (fun ω ↦ logWeight p qDens reparam θ (ε j ω)))
    (hvar : ∀ i : ι, variance (fun ω ↦ logWeight p qDens reparam θ (ε i ω)) P = σSq) :
    variance (fun ω ↦ saaElbo p qDens reparam (fun i ↦ ε i ω) θ) P = σSq / Fintype.card ι := by
  simp only [saaElbo_def]
  exact variance_saaIndexedObjective_eq hL2 hindep hvar

/-- **Variance upper bound for the SAA training objective**: if each sample log-weight has variance
at most $\sigma^2$, then $\mathrm{Var}(\hat{\mathcal{L}}_{\boldsymbol{\epsilon}}(\theta)) \le
\sigma^2 / |\iota|$. -/
theorem variance_saaElbo_le [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {p : Z → ℝ} {qDens : Θ → Z → ℝ} {reparam : Θ → E → Z} {ε : ι → Ω → E} {θ : Θ} {σSq : ℝ}
    (hL2 : ∀ i : ι, MemLp (fun ω ↦ logWeight p qDens reparam θ (ε i ω)) 2 P)
    (hindep : Pairwise fun i j ↦
      (fun ω ↦ logWeight p qDens reparam θ (ε i ω)) ⟂ᵢ[P]
        (fun ω ↦ logWeight p qDens reparam θ (ε j ω)))
    (hvar : ∀ i : ι, variance (fun ω ↦ logWeight p qDens reparam θ (ε i ω)) P ≤ σSq) :
    variance (fun ω ↦ saaElbo p qDens reparam (fun i ↦ ε i ω) θ) P ≤ σSq / Fintype.card ι := by
  simp only [saaElbo_def]
  exact variance_saaIndexedObjective_le hL2 hindep hvar

end SAAUnbiasednessAndVariance

section StrongWolfe

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivAt_neg_ray {f : H → ℝ} (hf : Differentiable ℝ f) (θ r : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -f (θ + s • r)) (-⟪∇ f (θ + t • r), r⟫_ℝ) t := by
  have hray : HasDerivAt (fun s : ℝ ↦ θ + s • r) r t := by
    simpa using ((hasDerivAt_id t).smul_const r).const_add θ
  have hfgrad : HasFDerivAt f (InnerProductSpace.toDual ℝ H (∇ f (θ + t • r))) (θ + t • r) :=
    (hf (θ + t • r)).hasGradientAt.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (θ + s • r)) ⟪∇ f (θ + t • r), r⟫_ℝ t := by
    change HasDerivAt (f ∘ fun s : ℝ ↦ θ + s • r) ⟪∇ f (θ + t • r), r⟫_ℝ t
    simpa using hfgrad.comp_hasDerivAt t hray
  exact hcomp.neg

/-- **Strong Wolfe ascent-minimization bridge**: for a differentiable objective `f : H → ℝ`, the
strong Wolfe maximization conditions `SatisfiesStrongWolfeAscent` along `θ + γ • r` are
equivalent to `Optimization.SatisfiesStrongWolfe` for the negated line-search slice `t ↦ -f (θ +
t • r)`. -/
theorem satisfiesStrongWolfeAscent_iff_satisfiesStrongWolfe_neg {f : H → ℝ}
    (hf : Differentiable ℝ f) (θ r : H) (c₁ c₂ γ : ℝ) :
    SatisfiesStrongWolfeAscent f θ r c₁ c₂ γ ↔
      Optimization.SatisfiesStrongWolfe (fun t : ℝ ↦ -f (θ + t • r)) c₁ c₂ γ := by
  have h0 : HasDerivAt (fun s : ℝ ↦ -f (θ + s • r)) (-⟪∇ f θ, r⟫_ℝ) 0 := by
    simpa using hasDerivAt_neg_ray hf θ r 0
  have hγ : HasDerivAt (fun s : ℝ ↦ -f (θ + s • r)) (-⟪∇ f (θ + γ • r), r⟫_ℝ) γ :=
    hasDerivAt_neg_ray hf θ r γ
  rw [satisfiesStrongWolfeAscent_iff, Optimization.satisfiesStrongWolfe_iff_of_hasDerivAt h0 hγ]
  simp only [zero_smul, add_zero, abs_neg, mul_neg]
  constructor
  · rintro ⟨hpos, harm, hcurv⟩
    exact ⟨hpos, by linarith, hcurv⟩
  · rintro ⟨hpos, harm, hcurv⟩
    exact ⟨hpos, by linarith, hcurv⟩

/-- **Existence of a strong Wolfe ascent step**: if `f : H → ℝ` is differentiable, bounded above
along the ray `{θ + t • r | t ≥ 0}`, and `r` is an ascent direction at `θ` (`0 < ⟪∇ f θ, r⟫`),
then for `0 < c₁ < 1` and `c₁ ≤ c₂` there exists `γ > 0` satisfying
`SatisfiesStrongWolfeAscent`. -/
theorem exists_satisfiesStrongWolfeAscent_of_bddAbove {f : H → ℝ} (hf : Differentiable ℝ f)
    {θ r : H} (hbdd : BddAbove ((fun t : ℝ ↦ f (θ + t • r)) '' Set.Ici 0))
    (hasc : 0 < ⟪∇ f θ, r⟫_ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) :
    ∃ γ > 0, SatisfiesStrongWolfeAscent f θ r c₁ c₂ γ := by
  have hbdd_neg : BddBelow ((fun t : ℝ ↦ -f (θ + t • r)) '' Set.Ici 0) := by
    rcases hbdd with ⟨M, hM⟩
    refine ⟨-M, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact neg_le_neg (hM ⟨t, ht, rfl⟩)
  have hdesc : fderiv ℝ (fun x ↦ -f x) θ r < 0 := by
    have hfgrad : HasFDerivAt (fun x ↦ -f x)
        (-InnerProductSpace.toDual ℝ H (∇ f θ)) θ :=
      (hf θ).hasGradientAt.hasFDerivAt.neg
    rw [hfgrad.fderiv]
    simpa using hasc
  obtain ⟨γ, hγ_pos, hsw⟩ := Optimization.exists_satisfiesStrongWolfe_line_of_bddBelow
    hf.neg hbdd_neg hdesc hc₁ hc₁_lt hc₁₂
  exact ⟨γ, hγ_pos, (satisfiesStrongWolfeAscent_iff_satisfiesStrongWolfe_neg hf θ r c₁ c₂ γ).mpr
    hsw⟩

end StrongWolfe

section MakMortonWood

variable {Θ Z E Ω Ω' ι : Type*}

/-- **Mak–Morton–Wood (1999) sandwich inequality**: under global optimization of both the true
ELBO `θStar` and the random SAA objective `θHat ω`, together with unbiasedness at `θStar`,
$\mathbb{E}[\mathcal{L}(\theta^*_n)] \le \mathcal{L}(\theta^*) \le
\mathbb{E}[\hat{\mathcal{L}}_n(\theta^*_n)]$. -/
theorem mak_morton_wood_sandwich [MeasurableSpace Z] [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : Θ → Measure Z} {p : Z → ℝ}
    {qDens : Θ → Z → ℝ} {reparam : Θ → E → Z} {ε : ι → Ω → E} {θStar : Θ} {θHat : Ω → Θ}
    (hθStar : ∀ θ, elbo q p qDens θ ≤ elbo q p qDens θStar)
    (hθHat : ∀ ω θ, saaElbo p qDens reparam (fun i ↦ ε i ω) θ ≤
      saaElbo p qDens reparam (fun i ↦ ε i ω) (θHat ω))
    (hint_star : ∀ i : ι, Integrable (fun ω ↦ logWeight p qDens reparam θStar (ε i ω)) P)
    (hmean_star : ∀ i : ι, ∫ ω, logWeight p qDens reparam θStar (ε i ω) ∂P = elbo q p qDens θStar)
    (hint_elbo : Integrable (fun ω ↦ elbo q p qDens (θHat ω)) P)
    (hint_saa : Integrable (fun ω ↦ saaElbo p qDens reparam (fun i ↦ ε i ω) (θHat ω)) P) :
    (∫ ω, elbo q p qDens (θHat ω) ∂P) ≤ elbo q p qDens θStar ∧
      elbo q p qDens θStar ≤ ∫ ω, saaElbo p qDens reparam (fun i ↦ ε i ω) (θHat ω) ∂P := by
  constructor
  · calc ∫ ω, elbo q p qDens (θHat ω) ∂P
      _ ≤ ∫ _ω, elbo q p qDens θStar ∂P :=
          integral_mono hint_elbo (integrable_const _) fun ω ↦ hθStar (θHat ω)
      _ = elbo q p qDens θStar := by simp
  · have h_unbiased :
        ∫ ω, saaElbo p qDens reparam (fun i ↦ ε i ω) θStar ∂P = elbo q p qDens θStar := by
      simp only [saaElbo_def]
      exact integral_saaIndexedObjective_eq hint_star hmean_star
    have hint_saa_star : Integrable (fun ω ↦ saaElbo p qDens reparam (fun i ↦ ε i ω) θStar) P := by
      simp only [saaElbo_def]
      exact integrable_saaIndexedObjective hint_star
    calc elbo q p qDens θStar
      _ = ∫ ω, saaElbo p qDens reparam (fun i ↦ ε i ω) θStar ∂P := h_unbiased.symm
      _ ≤ ∫ ω, saaElbo p qDens reparam (fun i ↦ ε i ω) (θHat ω) ∂P :=
          integral_mono hint_saa_star hint_saa fun ω ↦ hθHat ω θStar

/-- **Leave-one-out decomposition of the $(n+1)$-sample SAA ELBO**: for $n \ge 1$, the SAA ELBO on
$n+1$ samples equals the average of the $n+1$ leave-one-out $n$-sample SAA ELBOs. -/
theorem saaElbo_succ_eq_average_leaveOneOut {n : ℕ} (hn : 0 < n) (p : Z → ℝ) (qDens : Θ → Z → ℝ)
    (reparam : Θ → E → Z) (η : Fin (n + 1) → E) (θ : Θ) :
    saaElbo p qDens reparam η θ =
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (n + 1), saaElbo p qDens reparam (fun i ↦ η (j.succAbove i)) θ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [saaElbo_apply, Fintype.card_fin]
  have hsum : ∑ j : Fin (n + 1), ∑ i : Fin n, logWeight p qDens reparam θ (η (j.succAbove i)) =
      (n : ℝ) * ∑ k : Fin (n + 1), logWeight p qDens reparam θ (η k) := by
    have hsplit : ∀ j : Fin (n + 1),
        ∑ i : Fin n, logWeight p qDens reparam θ (η (j.succAbove i)) =
          (∑ k : Fin (n + 1), logWeight p qDens reparam θ (η k)) -
            logWeight p qDens reparam θ (η j) := fun j ↦ by
      have h := Fin.sum_univ_succAbove
        (fun k : Fin (n + 1) ↦ logWeight p qDens reparam θ (η k)) j
      linarith
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hlog : ∀ k : Fin (n + 1),
      Real.log (p (reparam θ (η k))) - Real.log (qDens θ (reparam θ (η k))) =
        logWeight p qDens reparam θ (η k) := fun k ↦
    (logWeight_apply p qDens reparam θ (η k)).symm
  simp_rw [hlog, ← Finset.mul_sum, hsum]
  field_simp [hn0, hn1]

/-- **Mak–Morton–Wood (1999) sample-size monotonicity**: for $n \ge 1$ and i.i.d. samples of
sizes $n+1$ and $n$ from `qBase`, the expected maximized SAA ELBO decreases monotonically with
sample size: $\mathbb{E}[\hat{\mathcal{L}}_{n+1}(\theta^*_{n+1})] \le
\mathbb{E}[\hat{\mathcal{L}}_n(\theta^*_n)]$. -/
theorem mak_morton_wood_mono [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {n : ℕ} (hn : 0 < n) {P : Measure Ω} {P' : Measure Ω'} {qBase : Measure E}
    {p : Z → ℝ} {qDens : Θ → Z → ℝ} {reparam : Θ → E → Z}
    {εHat : Fin (n + 1) → Ω → E} {ε : Fin n → Ω' → E}
    {θOptN : (Fin n → E) → Θ} {θOptSucc : (Fin (n + 1) → E) → Θ}
    (hθN : ∀ η θ, saaElbo p qDens reparam η θ ≤ saaElbo p qDens reparam η (θOptN η))
    (hIndepHat : iIndepFun εHat P) (hMeasHat : ∀ j, AEMeasurable (εHat j) P)
    (hLawHat : ∀ j, P.map (εHat j) = qBase)
    (hIndepN : iIndepFun ε P') (hMeasN : ∀ i, AEMeasurable (ε i) P')
    (hLawN : ∀ i, P'.map (ε i) = qBase)
    (hASM_n : AEStronglyMeasurable
      (fun η : Fin n → E ↦ saaElbo p qDens reparam η (θOptN η))
      (Measure.pi fun _ : Fin n ↦ qBase))
    (hint_succ : Integrable
      (fun ω ↦ saaElbo p qDens reparam (fun j ↦ εHat j ω) (θOptSucc (fun j ↦ εHat j ω))) P)
    (hint_n : Integrable
      (fun ω' ↦ saaElbo p qDens reparam (fun i ↦ ε i ω') (θOptN (fun i ↦ ε i ω'))) P') :
    (∫ ω, saaElbo p qDens reparam (fun j ↦ εHat j ω) (θOptSucc (fun j ↦ εHat j ω)) ∂P) ≤
      ∫ ω', saaElbo p qDens reparam (fun i ↦ ε i ω') (θOptN (fun i ↦ ε i ω')) ∂P' := by
  let Φ : (Fin n → E) → ℝ := fun η ↦ saaElbo p qDens reparam η (θOptN η)
  have hmap_n : P'.map (fun ω' i ↦ ε i ω') = Measure.pi fun _ : Fin n ↦ qBase := by
    rw [hIndepN.map_fun_eq_pi_map hMeasN]
    congr 1; funext i; exact hLawN i
  have hmeas_n : AEMeasurable (fun ω' i ↦ ε i ω') P' := AEMeasurable.of_eval hMeasN
  have hInt_pi : Integrable Φ (Measure.pi fun _ : Fin n ↦ qBase) := by
    rw [← hmap_n]
    exact (integrable_map_measure (by rw [hmap_n]; exact hASM_n) hmeas_n).mpr hint_n
  have hE_n : (∫ ω', Φ (fun i ↦ ε i ω') ∂P') = ∫ η, Φ η ∂(Measure.pi fun _ : Fin n ↦ qBase) := by
    rw [← integral_map hmeas_n (hmap_n ▸ hASM_n), hmap_n]
  have hLOO_eq : ∀ j : Fin (n + 1),
      (∫ ω, Φ (fun i ↦ εHat (j.succAbove i) ω) ∂P) =
        ∫ ω', Φ (fun i ↦ ε i ω') ∂P' := fun j ↦ by
    have hIndep_j : iIndepFun (fun i : Fin n ↦ εHat (j.succAbove i)) P :=
      hIndepHat.precomp j.succAbove_right_injective
    have hMeas_j : ∀ i : Fin n, AEMeasurable (εHat (j.succAbove i)) P :=
      fun i ↦ hMeasHat (j.succAbove i)
    have hmap_j : P.map (fun ω i ↦ εHat (j.succAbove i) ω) =
        Measure.pi fun _ : Fin n ↦ qBase := by
      rw [hIndep_j.map_fun_eq_pi_map hMeas_j]
      congr 1; funext i; exact hLawHat (j.succAbove i)
    have hmeas_j : AEMeasurable (fun ω i ↦ εHat (j.succAbove i) ω) P :=
      AEMeasurable.of_eval hMeas_j
    rw [← integral_map hmeas_j (hmap_j ▸ hASM_n), hmap_j, ← hE_n]
  have hLOO_int : ∀ j : Fin (n + 1),
      Integrable (fun ω ↦ Φ (fun i ↦ εHat (j.succAbove i) ω)) P := fun j ↦ by
    have hIndep_j : iIndepFun (fun i : Fin n ↦ εHat (j.succAbove i)) P :=
      hIndepHat.precomp j.succAbove_right_injective
    have hMeas_j : ∀ i : Fin n, AEMeasurable (εHat (j.succAbove i)) P :=
      fun i ↦ hMeasHat (j.succAbove i)
    have hmap_j : P.map (fun ω i ↦ εHat (j.succAbove i) ω) =
        Measure.pi fun _ : Fin n ↦ qBase := by
      rw [hIndep_j.map_fun_eq_pi_map hMeas_j]
      congr 1; funext i; exact hLawHat (j.succAbove i)
    have hmeas_j : AEMeasurable (fun ω i ↦ εHat (j.succAbove i) ω) P :=
      AEMeasurable.of_eval hMeas_j
    exact (integrable_map_measure (by rw [hmap_j]; exact hInt_pi.aestronglyMeasurable)
      hmeas_j).mp (by rwa [hmap_j])
  have hpw : ∀ ω,
      saaElbo p qDens reparam (fun j ↦ εHat j ω) (θOptSucc (fun j ↦ εHat j ω)) ≤
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), Φ (fun i ↦ εHat (j.succAbove i) ω) := fun ω ↦ by
    rw [saaElbo_succ_eq_average_leaveOneOut hn]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    exact hθN (fun i ↦ εHat (j.succAbove i) ω) (θOptSucc (fun j ↦ εHat j ω))
  have hint_avg : Integrable
      (fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), Φ (fun i ↦ εHat (j.succAbove i) ω))
      P := (integrable_finsetSum Finset.univ fun j _ ↦ hLOO_int j).const_mul _
  calc ∫ ω, saaElbo p qDens reparam (fun j ↦ εHat j ω) (θOptSucc (fun j ↦ εHat j ω)) ∂P
    _ ≤ ∫ ω, ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n + 1), Φ (fun i ↦ εHat (j.succAbove i) ω) ∂P :=
        integral_mono hint_succ hint_avg hpw
    _ = ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin (n + 1), ∫ ω, Φ (fun i ↦ εHat (j.succAbove i) ω) ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hLOO_int j]
    _ = ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ _j : Fin (n + 1), ∫ ω', Φ (fun i ↦ ε i ω') ∂P' := by
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ hLOO_eq j
    _ = ∫ ω', Φ (fun i ↦ ε i ω') ∂P' := by
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn1, one_mul]

/-- **Product-space Mak–Morton–Wood sample-size monotonicity**: direct i.i.d. product measure
instantiation on `Measure.pi fun _ : Fin (n + 1) ↦ qBase` and `Measure.pi fun _ : Fin n ↦ qBase`. -/
theorem mak_morton_wood_mono_pi [MeasurableSpace E] {n : ℕ} (hn : 0 < n) (qBase : Measure E)
    [IsProbabilityMeasure qBase] (p : Z → ℝ) (qDens : Θ → Z → ℝ) (reparam : Θ → E → Z)
    (θOptN : (Fin n → E) → Θ) (θOptSucc : (Fin (n + 1) → E) → Θ)
    (hθN : ∀ η θ, saaElbo p qDens reparam η θ ≤ saaElbo p qDens reparam η (θOptN η))
    (hint_succ : Integrable (fun η : Fin (n + 1) → E ↦
      saaElbo p qDens reparam η (θOptSucc η)) (Measure.pi fun _ ↦ qBase))
    (hint_n : Integrable (fun η : Fin n → E ↦
      saaElbo p qDens reparam η (θOptN η)) (Measure.pi fun _ ↦ qBase)) :
    (∫ η : Fin (n + 1) → E, saaElbo p qDens reparam η (θOptSucc η)
      ∂(Measure.pi fun _ ↦ qBase)) ≤
      ∫ η : Fin n → E, saaElbo p qDens reparam η (θOptN η)
        ∂(Measure.pi fun _ ↦ qBase) :=
  mak_morton_wood_mono hn hθN
    (iIndepFun_pi (X := fun _ (x : E) ↦ x) (fun _ ↦ aemeasurable_id))
    (fun j ↦ (measurable_pi_apply j).aemeasurable)
    (fun j ↦ (measurePreserving_eval (fun _ : Fin (n + 1) ↦ qBase) j).map_eq)
    (iIndepFun_pi (X := fun _ (x : E) ↦ x) (fun _ ↦ aemeasurable_id))
    (fun i ↦ (measurable_pi_apply i).aemeasurable)
    (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ qBase) i).map_eq)
    hint_n.aestronglyMeasurable hint_succ hint_n

/-- **Gaussian location VI non-vacuity witness for Mak–Morton–Wood**: for 1D Gaussian location
variational inference $q_\mu = \mathcal{N}(\mu, 1)$ targeting $p = \mathcal{N}(0, 1)$ under i.i.d.
standard normal noise $\epsilon_1, \dots, \epsilon_n \sim \mathcal{N}(0, 1)$, the true ELBO is
$\mathcal{L}(\mu) = -\mu^2 / 2$ (maximized at $\mu^* = 0$ with $\mathcal{L}(0) = 0$), the SAA
maximizer is $\hat{\mu}_n = -n^{-1} \sum_i \epsilon_i$, and for every $n \ge 1$ the sandwich and
sample-size monotonicity inequalities hold strictly:
$-(2n)^{-1} < 0 < (2n)^{-1}$ and $(2(n + 1))^{-1} < (2n)^{-1}$. -/
theorem gaussianLocation_mak_morton_wood_strict_witness {n : ℕ} (hn : 0 < n) :
    let qBase : Measure ℝ := gaussianReal 0 1
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ qBase
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let qDens : ℝ → ℝ → ℝ := fun μ z ↦ gaussianPDFReal μ 1 z
    let reparam : ℝ → ℝ → ℝ := fun μ ε ↦ μ + ε
    let μHat : (Fin n → ℝ) → ℝ := fun η ↦ -((n : ℝ)⁻¹ * ∑ i : Fin n, η i)
    (∀ μ ε : ℝ, logWeight p qDens reparam μ ε = -(μ + ε) ^ 2 / 2 + ε ^ 2 / 2) ∧
    (∀ μ : ℝ, elbo (fun m ↦ gaussianReal m 1) p qDens μ = -μ ^ 2 / 2) ∧
    (∀ (η : Fin n → ℝ) (μ : ℝ),
      saaElbo p qDens reparam η μ ≤ saaElbo p qDens reparam η (μHat η)) ∧
    (∫ η, elbo (fun m ↦ gaussianReal m 1) p qDens (μHat η) ∂P) = -(2 * (n : ℝ))⁻¹ ∧
    (∫ η, saaElbo p qDens reparam η (μHat η) ∂P) = (2 * (n : ℝ))⁻¹ ∧
    (∫ η, elbo (fun m ↦ gaussianReal m 1) p qDens (μHat η) ∂P) <
      elbo (fun m ↦ gaussianReal m 1) p qDens 0 ∧
    elbo (fun m ↦ gaussianReal m 1) p qDens 0 <
      (∫ η, saaElbo p qDens reparam η (μHat η) ∂P) ∧
    ((2 * ((n + 1 : ℕ) : ℝ))⁻¹ < (2 * (n : ℝ))⁻¹) := by
  intro qBase P p qDens reparam μHat
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hlogW : ∀ μ ε : ℝ, logWeight p qDens reparam μ ε = -(μ + ε) ^ 2 / 2 + ε ^ 2 / 2 := by
    intro μ ε
    simp only [logWeight_apply, p, qDens, reparam, gaussianPDFReal_def, NNReal.coe_one, mul_one,
      sub_zero]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  have helbo : ∀ μ : ℝ, elbo (fun m ↦ gaussianReal m 1) p qDens μ = -μ ^ 2 / 2 := by
    intro μ
    have hmap : gaussianReal μ 1 = qBase.map (fun ε ↦ μ + ε) := by
      rw [gaussianReal_map_const_add, zero_add]
    have h_memLp : MemLp (fun ε : ℝ ↦ ε) 2 qBase := memLp_id_gaussianReal 2
    have h_int_ε : Integrable (fun ε : ℝ ↦ ε) qBase := h_memLp.integrable one_le_two
    have h_mean_ε : ∫ ε : ℝ, ε ∂qBase = 0 := integral_id_gaussianReal
    have h_eq : elbo (fun m ↦ gaussianReal m 1) p qDens μ =
        ∫ ε, logWeight p qDens reparam μ ε ∂qBase := by
      refine elbo_eq_integral_logWeight_reparam hmap (measurable_const_add μ).aemeasurable ?_
      have hfun : (fun z ↦ Real.log (p z) - Real.log (qDens μ z)) =
          fun z ↦ -z ^ 2 / 2 + (z - μ) ^ 2 / 2 := by
        ext z
        simp only [p, qDens, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
        ring
      rw [hfun]
      exact Measurable.aestronglyMeasurable (by fun_prop)
    rw [h_eq]
    simp_rw [hlogW]
    have h_expand : ∀ ε : ℝ, -(μ + ε) ^ 2 / 2 + ε ^ 2 / 2 = (-μ ^ 2 / 2) + (-μ) * ε :=
      fun ε ↦ by ring
    simp_rw [h_expand]
    rw [integral_add (integrable_const _) (h_int_ε.const_mul (-μ)), integral_const,
      integral_const_mul, h_mean_ε, mul_zero, add_zero, probReal_univ, smul_eq_mul, one_mul]
  have h_saa_sq : ∀ (η : Fin n → ℝ) (μ : ℝ),
      saaElbo p qDens reparam η μ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (-(μ + η i) ^ 2 / 2 + (η i) ^ 2 / 2) := by
    intro η μ
    simp only [saaElbo_apply, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [logWeight_apply] using hlogW μ (η i)
  have h_saa_id : ∀ (η : Fin n → ℝ) (μ : ℝ),
      saaElbo p qDens reparam η μ =
        (μHat η) ^ 2 / 2 - (μ - μHat η) ^ 2 / 2 := by
    intro η μ
    rw [h_saa_sq]
    have hsum_id : ∑ i : Fin n, (-(μ + η i) ^ 2 / 2 + (η i) ^ 2 / 2) =
        -(n : ℝ) / 2 * μ ^ 2 - μ * (∑ i : Fin n, η i) := by
      have hterm : ∀ i : Fin n, -(μ + η i) ^ 2 / 2 + (η i) ^ 2 / 2 = -μ ^ 2 / 2 - μ * η i :=
        fun i ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hsum_id]
    dsimp only [μHat]
    field_simp [hn_ne]
    ring
  have h_saa_max : ∀ (η : Fin n → ℝ) (μ : ℝ),
      saaElbo p qDens reparam η μ ≤ saaElbo p qDens reparam η (μHat η) := by
    intro η μ
    rw [h_saa_id, h_saa_id, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
    linarith [sq_nonneg (μ - μHat η)]
  have h_eval_elbo : ∀ η, elbo (fun m ↦ gaussianReal m 1) p qDens (μHat η) = -(μHat η) ^ 2 / 2 :=
    fun η ↦ helbo (μHat η)
  have h_eval_saa : ∀ η, saaElbo p qDens reparam η (μHat η) = (μHat η) ^ 2 / 2 := fun η ↦ by
    rw [h_saa_id, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
  have h_coord_L2 : ∀ i : Fin n, MemLp (fun η : Fin n → ℝ ↦ η i) 2 P := fun i ↦ by
    have hmp : MeasurePreserving (Function.eval i) P qBase :=
      measurePreserving_eval (fun _ : Fin n ↦ qBase) i
    exact (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).comp_measurePreserving hmp
  have h_indep : iIndepFun (fun i (η : Fin n → ℝ) ↦ η i) P :=
    iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
  have h_var_μHat : ∫ η, (μHat η) ^ 2 ∂P = (n : ℝ)⁻¹ := by
    have h_saa_eq : (fun η : Fin n → ℝ ↦ -(μHat η)) =
        fun η ↦ saaIndexedObjective (fun (_ : Unit) (x : ℝ) ↦ x) η () := by
      ext η; simp [μHat, saaIndexedObjective_apply]
    have h_mean_eval : ∀ i : Fin n, ∫ η : Fin n → ℝ, η i ∂P = 0 := fun i ↦ by
      have hmp : MeasurePreserving (Function.eval i) P qBase :=
        measurePreserving_eval (fun _ : Fin n ↦ qBase) i
      have hint : (∫ y : ℝ, y ∂(P.map (Function.eval i))) = ∫ η : Fin n → ℝ, η i ∂P :=
        integral_map (measurable_pi_apply i).aemeasurable
          (measurable_id (α := ℝ)).aestronglyMeasurable
      rw [← hint, hmp.map_eq]
      exact integral_id_gaussianReal
    have h_var_eval : ∀ i : Fin n, variance (fun η : Fin n → ℝ ↦ η i) P = 1 := fun i ↦ by
      have hmp : MeasurePreserving (Function.eval i) P qBase :=
        measurePreserving_eval (fun _ : Fin n ↦ qBase) i
      have hv : variance (fun x : ℝ ↦ x) (P.map (fun η : Fin n → ℝ ↦ η i)) =
          variance (fun η : Fin n → ℝ ↦ η i) P :=
        variance_map aemeasurable_id (measurable_pi_apply i).aemeasurable
      rw [← hv, hmp.map_eq, variance_fun_id_gaussianReal]
      simp
    have h_pair : Pairwise fun i j : Fin n ↦
        (fun η : Fin n → ℝ ↦ η i) ⟂ᵢ[P] (fun η : Fin n → ℝ ↦ η j) :=
      fun _ _ hij ↦ h_indep.indepFun hij
    have h_var_obj :
        variance (fun η : Fin n → ℝ ↦
          saaIndexedObjective (fun (_ : Unit) (x : ℝ) ↦ x) η ()) P = 1 / Fintype.card (Fin n) :=
      variance_saaIndexedObjective_eq h_coord_L2 h_pair h_var_eval
    rw [← h_saa_eq] at h_var_obj
    have h_memLp_neg : MemLp (fun η : Fin n → ℝ ↦ -(μHat η)) 2 P := by
      simpa [μHat] using (memLp_finsetSum' Finset.univ fun i _ ↦ h_coord_L2 i).const_mul (n : ℝ)⁻¹
    have h_int_neg : ∫ η : Fin n → ℝ, -(μHat η) ∂P = 0 := by
      have heq : (fun η : Fin n → ℝ ↦ -(μHat η)) = fun η ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, η i := by
        ext η; simp [μHat]
      rw [heq, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ ↦ (h_coord_L2 i).integrable one_le_two]
      simp [h_mean_eval]
    rw [variance_eq_sub h_memLp_neg, h_int_neg, zero_pow two_ne_zero, sub_zero] at h_var_obj
    simpa [Fintype.card_fin] using h_var_obj
  have h_int_elbo_val : (∫ η, elbo (fun m ↦ gaussianReal m 1) p qDens (μHat η) ∂P) =
      -(2 * (n : ℝ))⁻¹ := by
    simp_rw [h_eval_elbo, neg_div, integral_neg, integral_div, h_var_μHat]
    field_simp [hn_ne]
  have h_int_saa_val : (∫ η, saaElbo p qDens reparam η (μHat η) ∂P) = (2 * (n : ℝ))⁻¹ := by
    simp_rw [h_eval_saa, integral_div, h_var_μHat]
    field_simp [hn_ne]
  have h_elbo_0 : elbo (fun m ↦ gaussianReal m 1) p qDens 0 = 0 := by
    rw [helbo]; norm_num
  refine ⟨hlogW, helbo, h_saa_max, h_int_elbo_val, h_int_saa_val, ?_, ?_, ?_⟩
  · rw [h_int_elbo_val, h_elbo_0]
    exact neg_lt_zero.mpr (inv_pos.mpr (by positivity))
  · rw [h_int_saa_val, h_elbo_0]
    exact inv_pos.mpr (by positivity)
  · rw [inv_lt_inv₀ (by positivity) (by positivity)]
    push_cast
    linarith

end MakMortonWood

end Papers.arxiv_2304_06803
