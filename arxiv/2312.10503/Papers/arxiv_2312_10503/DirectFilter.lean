module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Bao, Zezhong Zhang, Guannan Zhang, "A
   Unified Filter Method for Jointly Estimating State and Parameters of Stochastic Dynamical
   Systems via the Ensemble Score Filter", arXiv:2312.10503 (v1),
   https://arxiv.org/abs/2312.10503v1. Original paper copyright (c) 2023 the author(s) (including
   UT-Battelle, LLC under US DOE contract DE-AC05-00OR22725), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2312_10503.EnsembleScoreFilter

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Direct Filter for Online Parameter Estimation

This module formalizes the particle-based Direct Filter for online parameter estimation from
estimated state trajectories under standard Lean axioms:
1. **Continuous Bayesian parameter update**: `paramBayesPosteriorDensity`, normalizing denominator
   positivity `paramBayesNormalizer_pos`, probability-density preservation
   `isProbDensity_paramBayesPosteriorDensity`, and likelihood scale invariance
   `paramBayesPosteriorDensity_const_mul`.
2. **Particle exploration, state prediction, and Gaussian state-discrepancy likelihood**:
   `perturbParamParticles`, `paramPredictedState`, `directFilterLikelihood` (symmetry, strict
   positivity, sharp upper bound $1$, strict global maximum iff exact state match, and exact
   proportionality to `TauCeti.Probability.multivariateGaussianPDFReal` and
   `stateTransitionDensity`).
3. **Importance weights, weighted and empirical measures, and resampling unbiasedness**:
   `directFilterWeights`, `isProbDist_directFilterWeights`, `effectiveSampleSize` bounds,
   `directFilterWeightedMeasure`, `resampledParticles`, `directFilterEstimate`,
   `directFilterEmpiricalMeasure`, convex-hull containment `directFilterEstimate_mem_convexHull`,
   and exact multinomial resampling unbiasedness on general probability spaces
   (`integral_directFilterEstimate_resampled`) and on the canonical product resampling measure
   `multinomialResampleMeasure` (`integral_directFilterEstimate_multinomialResampleMeasure`).

## Main declarations

* `Papers.arxiv_2312_10503.paramBayesPosteriorDensity`,
  `Papers.arxiv_2312_10503.isProbDensity_paramBayesPosteriorDensity`,
  `Papers.arxiv_2312_10503.perturbParamParticles`,
  `Papers.arxiv_2312_10503.paramPredictedState`.
* `Papers.arxiv_2312_10503.directFilterLikelihood`,
  `Papers.arxiv_2312_10503.directFilterLikelihood_pos`,
  `Papers.arxiv_2312_10503.directFilterLikelihood_le_one`,
  `Papers.arxiv_2312_10503.directFilterLikelihood_eq_one_iff`,
  `Papers.arxiv_2312_10503.multivariateGaussianPDFReal_eq_mul_directFilterLikelihood`.
* `Papers.arxiv_2312_10503.directFilterWeights`,
  `Papers.arxiv_2312_10503.isProbDist_directFilterWeights`,
  `Papers.arxiv_2312_10503.sum_directFilterWeights_eq_one`,
  `Papers.arxiv_2312_10503.directFilterWeightedMeasure`,
  `Papers.arxiv_2312_10503.isProbabilityMeasure_directFilterWeightedMeasure`,
  `Papers.arxiv_2312_10503.integral_id_directFilterWeightedMeasure`,
  `Papers.arxiv_2312_10503.resampledParticles`,
  `Papers.arxiv_2312_10503.directFilterEstimate`,
  `Papers.arxiv_2312_10503.directFilterEstimate_mem_convexHull`,
  `Papers.arxiv_2312_10503.integral_directFilterEstimate_resampled`,
  `Papers.arxiv_2312_10503.multinomialResampleMeasure`.

## Source correspondence

Source file: `United_Filter_arXiv.tex` (`arXiv:2312.10503v1`,
Section 3.2 , lines 335--377):
*  (lines 346--350): `paramBayesPosteriorDensity`,
  `isProbDensity_paramBayesPosteriorDensity`.
* Particle exploration and state discrepancy  (lines 353--371):
  `perturbParamParticles`, `paramPredictedState`, `directFilterLikelihood`,
  `directFilterWeights`, `directFilterWeightedMeasure`.
* Resampling and  (lines 373--376): `resampledParticles`,
  `directFilterEstimate`, `directFilterEmpiricalMeasure`,
  `integral_directFilterEstimate_resampled`, `multinomialResampleMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real
open scoped ENNReal Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2312_10503

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_fun {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {E : Type*} [NormedAddCommGroup E]
    {P : Measure Ω₀} (s : Finset ι) {f : ι → Ω₀ → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω₀} (s : Finset ι) {f : ι → Ω₀ → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Continuous Bayesian Parameter Update -/

/-- Continuous parameter Bayesian posterior density
$p(\gamma \mid \bar{X}_{1:n+1}) = \frac{p_{\mathrm{prior}}(\gamma)\,L(\bar{X}_{n+1} \mid \gamma)}
{\int_{\mathbb{R}^l} p_{\mathrm{prior}}(u)\,L(\bar{X}_{n+1} \mid u)\,\mathrm{d}u}$. -/
def paramBayesPosteriorDensity {l : ℕ}
    (pParamPrior paramLik : EuclideanSpace ℝ (Fin l) → ℝ)
    (γ : EuclideanSpace ℝ (Fin l)) : ℝ :=
  (pParamPrior γ * paramLik γ) / ∫ u, pParamPrior u * paramLik u

/-- Definitional unfolding of `paramBayesPosteriorDensity`. -/
lemma paramBayesPosteriorDensity_def {l : ℕ}
    (pParamPrior paramLik : EuclideanSpace ℝ (Fin l) → ℝ) :
    paramBayesPosteriorDensity pParamPrior paramLik =
      fun γ ↦ (pParamPrior γ * paramLik γ) / ∫ u, pParamPrior u * paramLik u := rfl

/-- Pointwise evaluation of `paramBayesPosteriorDensity pParamPrior paramLik γ`. -/
@[simp, grind =] lemma paramBayesPosteriorDensity_apply {l : ℕ}
    (pParamPrior paramLik : EuclideanSpace ℝ (Fin l) → ℝ)
    (γ : EuclideanSpace ℝ (Fin l)) :
    paramBayesPosteriorDensity pParamPrior paramLik γ =
      (pParamPrior γ * paramLik γ) / ∫ u, pParamPrior u * paramLik u := rfl

private lemma integrable_and_pos_paramBayes {l : ℕ}
    {pParamPrior paramLik : EuclideanSpace ℝ (Fin l) → ℝ}
    (hp : IsProbDensity pParamPrior) (hlik_meas : Measurable paramLik)
    (hlik_pos : ∀ γ, 0 < paramLik γ) (hlik_bdd : ∃ B, ∀ γ, paramLik γ ≤ B) :
    Integrable (fun u ↦ pParamPrior u * paramLik u) ∧
      0 < ∫ u, pParamPrior u * paramLik u := by
  obtain ⟨hp_nn, hp_int, hp_one⟩ := (isProbDensity_iff pParamPrior).mp hp
  obtain ⟨B, hB⟩ := hlik_bdd
  have hint : Integrable (fun u ↦ pParamPrior u * paramLik u) := by
    refine (hp_int.mul_const B).mono'
      (hp_int.aestronglyMeasurable.mul hlik_meas.aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp_nn u) (hlik_pos u).le)]
    exact mul_le_mul_of_nonneg_left (hB u) (hp_nn u)
  have hsupp : Function.support (fun u ↦ pParamPrior u * paramLik u) =
      Function.support pParamPrior := by
    ext u; simp [(hlik_pos u).ne']
  have hpos_supp : 0 < volume (Function.support pParamPrior) :=
    (integral_pos_iff_support_of_nonneg hp_nn hp_int).mp (hp_one ▸ zero_lt_one)
  refine ⟨hint, ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun u ↦ mul_nonneg (hp_nn u) (hlik_pos u).le) hint,
    hsupp]
  exact hpos_supp

/-- Strict positivity of the normalizing denominator in `paramBayesPosteriorDensity`. -/
theorem paramBayesNormalizer_pos {l : ℕ}
    {pParamPrior paramLik : EuclideanSpace ℝ (Fin l) → ℝ}
    (hp : IsProbDensity pParamPrior) (hlik_meas : Measurable paramLik)
    (hlik_pos : ∀ γ, 0 < paramLik γ) (hlik_bdd : ∃ B, ∀ γ, paramLik γ ≤ B) :
    0 < ∫ u, pParamPrior u * paramLik u :=
  (integrable_and_pos_paramBayes hp hlik_meas hlik_pos hlik_bdd).2

/-- `paramBayesPosteriorDensity pParamPrior paramLik` is a valid probability density on
$\mathbb{R}^l$ whenever `pParamPrior` is a probability density and `paramLik` is measurable,
strictly positive, and bounded above. -/
theorem isProbDensity_paramBayesPosteriorDensity {l : ℕ}
    {pParamPrior paramLik : EuclideanSpace ℝ (Fin l) → ℝ}
    (hp : IsProbDensity pParamPrior) (hlik_meas : Measurable paramLik)
    (hlik_pos : ∀ γ, 0 < paramLik γ) (hlik_bdd : ∃ B, ∀ γ, paramLik γ ≤ B) :
    IsProbDensity (paramBayesPosteriorDensity pParamPrior paramLik) := by
  obtain ⟨hp_nn, _, _⟩ := (isProbDensity_iff pParamPrior).mp hp
  obtain ⟨hint, hZ⟩ := integrable_and_pos_paramBayes hp hlik_meas hlik_pos hlik_bdd
  rw [isProbDensity_iff]
  refine ⟨fun γ ↦ div_nonneg (mul_nonneg (hp_nn γ) (hlik_pos γ).le) hZ.le,
    hint.div_const _, ?_⟩
  simp only [paramBayesPosteriorDensity_apply]
  rw [integral_div, div_self hZ.ne']

/-- Scale invariance of `paramBayesPosteriorDensity` under nonzero rescaling of the parameter
likelihood. -/
theorem paramBayesPosteriorDensity_const_mul {l : ℕ}
    (pParamPrior paramLik : EuclideanSpace ℝ (Fin l) → ℝ) {c : ℝ} (hc : c ≠ 0)
    (γ : EuclideanSpace ℝ (Fin l)) :
    paramBayesPosteriorDensity pParamPrior (fun u ↦ c * paramLik u) γ =
      paramBayesPosteriorDensity pParamPrior paramLik γ := by
  simp only [paramBayesPosteriorDensity_apply]
  have hrew : (fun u ↦ pParamPrior u * (c * paramLik u)) =
      fun u ↦ c * (pParamPrior u * paramLik u) := funext fun _ ↦ by ring
  rw [show pParamPrior γ * (c * paramLik γ) = c * (pParamPrior γ * paramLik γ) by ring,
    hrew, integral_const_mul, mul_div_mul_left _ _ hc]

/-! ### 2. Particle Exploration, State Discrepancy Likelihood, and Importance Weights -/

/-- Particle exploration step $\tilde{\gamma}_{n+1}^k = \gamma_n^k + \xi_n^k$ perturbing a cloud of
$K$ parameter particles by exploration increments $\xi$. -/
def perturbParamParticles {l K : ℕ}
    (γPart ξ : Fin K → EuclideanSpace ℝ (Fin l)) (k : Fin K) :
    EuclideanSpace ℝ (Fin l) :=
  paramWalkStep (γPart k) (ξ k)

/-- Definitional unfolding of `perturbParamParticles`. -/
lemma perturbParamParticles_def {l K : ℕ}
    (γPart ξ : Fin K → EuclideanSpace ℝ (Fin l)) :
    perturbParamParticles γPart ξ = fun k ↦ paramWalkStep (γPart k) (ξ k) := rfl

/-- Pointwise evaluation of `perturbParamParticles γPart ξ k`. -/
@[simp, grind =] lemma perturbParamParticles_apply {l K : ℕ}
    (γPart ξ : Fin K → EuclideanSpace ℝ (Fin l)) (k : Fin K) :
    perturbParamParticles γPart ξ k = paramWalkStep (γPart k) (ξ k) := rfl

/-- Parameter-dependent predicted state ensemble
$\bar{X}_{n+1}^{\tilde{\gamma}^k} = f(\bar{X}_n, \tilde{\gamma}^k) + \omega_n^k$. -/
def paramPredictedState {d l K : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (xCurr : EuclideanSpace ℝ (Fin d))
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l))
    (ω : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) : EuclideanSpace ℝ (Fin d) :=
  stateStep f xCurr (γTilde k) (ω k)

/-- Definitional unfolding of `paramPredictedState`. -/
lemma paramPredictedState_def {d l K : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (xCurr : EuclideanSpace ℝ (Fin d))
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l))
    (ω : Fin K → EuclideanSpace ℝ (Fin d)) :
    paramPredictedState f xCurr γTilde ω = fun k ↦ stateStep f xCurr (γTilde k) (ω k) := rfl

/-- Pointwise evaluation of `paramPredictedState f xCurr γTilde ω k`. -/
@[simp, grind =] lemma paramPredictedState_apply {d l K : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (xCurr : EuclideanSpace ℝ (Fin d))
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l))
    (ω : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    paramPredictedState f xCurr γTilde ω k = stateStep f xCurr (γTilde k) (ω k) := rfl

/-- Unnormalized Direct Filter Gaussian state-discrepancy likelihood
$\exp\bigl(-\frac{1}{2}\langle x_{\mathrm{pred}} - x_{\mathrm{est}},\,
\Omega^{-1}(x_{\mathrm{pred}} - x_{\mathrm{est}})\rangle\bigr)$. -/
def directFilterLikelihood {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (xEst xPred : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ⟪xPred - xEst, Ω⁻¹.toEuclideanLin (xPred - xEst)⟫)

/-- Definitional unfolding of `directFilterLikelihood`. -/
lemma directFilterLikelihood_def {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) :
    directFilterLikelihood Ω = fun xEst xPred ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪xPred - xEst, Ω⁻¹.toEuclideanLin (xPred - xEst)⟫) := rfl

/-- Pointwise evaluation of `directFilterLikelihood Ω xEst xPred`. -/
@[simp, grind =] lemma directFilterLikelihood_apply {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (xEst xPred : EuclideanSpace ℝ (Fin d)) :
    directFilterLikelihood Ω xEst xPred =
      Real.exp (-(1 / 2 : ℝ) * ⟪xPred - xEst, Ω⁻¹.toEuclideanLin (xPred - xEst)⟫) := rfl

private lemma inner_toEuclideanLin_eq_dot {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = dotProduct u.ofLp (A.mulVec v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, mul_comm]

/-- Symmetry of `directFilterLikelihood Ω` in `xEst` and `xPred`. -/
theorem directFilterLikelihood_comm {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (xEst xPred : EuclideanSpace ℝ (Fin d)) :
    directFilterLikelihood Ω xEst xPred = directFilterLikelihood Ω xPred xEst := by
  rw [directFilterLikelihood_apply, directFilterLikelihood_apply,
    show xEst - xPred = -(xPred - xEst) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Strict positivity of `directFilterLikelihood` for all states and covariance parameters. -/
theorem directFilterLikelihood_pos {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (xEst xPred : EuclideanSpace ℝ (Fin d)) :
    0 < directFilterLikelihood Ω xEst xPred := Real.exp_pos _

/-- Sharp upper bound `directFilterLikelihood Ω xEst xPred ≤ 1` when $\Omega$ is positive
definite. -/
theorem directFilterLikelihood_le_one {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosDef)
    (xEst xPred : EuclideanSpace ℝ (Fin d)) :
    directFilterLikelihood Ω xEst xPred ≤ 1 := by
  rw [directFilterLikelihood_apply, Real.exp_le_one_iff]
  have hquad : 0 ≤ ⟪xPred - xEst, Ω⁻¹.toEuclideanLin (xPred - xEst)⟫ := by
    rw [inner_toEuclideanLin_eq_dot]
    exact hΩ.inv.posSemidef.dotProduct_mulVec_nonneg (xPred - xEst).ofLp
  linarith

/-- Strict global maximum characterization: when $\Omega$ is positive definite,
`directFilterLikelihood Ω xEst xPred = 1` if and only if `xPred = xEst`. -/
theorem directFilterLikelihood_eq_one_iff {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosDef)
    (xEst xPred : EuclideanSpace ℝ (Fin d)) :
    directFilterLikelihood Ω xEst xPred = 1 ↔ xPred = xEst := by
  rw [directFilterLikelihood_apply, Real.exp_eq_one_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hquad : ⟪xPred - xEst, Ω⁻¹.toEuclideanLin (xPred - xEst)⟫ = 0 := by linarith
  by_contra hne
  have hofLp : (xPred - xEst).ofLp ≠ 0 := fun h0 ↦ hne <| sub_eq_zero.mp <| by
    ext i; exact congrFun h0 i
  have hpos := hΩ.inv.dotProduct_mulVec_pos hofLp
  simp only [star_trivial] at hpos
  rw [← inner_toEuclideanLin_eq_dot, hquad] at hpos
  exact lt_irrefl 0 hpos

/-- Exact proportionality between `TauCeti.Probability.multivariateGaussianPDFReal xPred Ω xEst`
and `directFilterLikelihood Ω xEst xPred` with normalizing factor
$(2\pi)^{-d/2}(\det \Omega)^{-1/2}$. -/
theorem multivariateGaussianPDFReal_eq_mul_directFilterLikelihood {d : ℕ}
    (Ω : Matrix (Fin d) (Fin d) ℝ) (xEst xPred : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal xPred Ω xEst =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Ω.det ^ (-(1 : ℝ) / 2) *
        directFilterLikelihood Ω xEst xPred := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin,
    directFilterLikelihood_apply]
  dsimp only
  rw [show xEst - xPred = -(xPred - xEst) by abel, map_neg, inner_neg_left, inner_neg_right,
    neg_neg]
  congr 2; ring

/-- Exact proportionality between `stateTransitionDensity f γ Ω xCurr xEst` and
`directFilterLikelihood Ω xEst (f xCurr γ)`. -/
theorem stateTransitionDensity_eq_mul_directFilterLikelihood {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (Ω : Matrix (Fin d) (Fin d) ℝ)
    (xCurr xEst : EuclideanSpace ℝ (Fin d)) :
    stateTransitionDensity f γ Ω xCurr xEst =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Ω.det ^ (-(1 : ℝ) / 2) *
        directFilterLikelihood Ω xEst (f xCurr γ) := by
  rw [stateTransitionDensity_apply, multivariateGaussianPDFReal_eq_mul_directFilterLikelihood]

/-- Measurability of $\gamma \mapsto \mathrm{directFilterLikelihood}\,\Omega\,x_{\mathrm{est}}\,
(\psi(\gamma))$ for any measurable parameter-to-state map $\psi$. -/
theorem measurable_directFilterLikelihood_comp {d l : ℕ}
    (Ω : Matrix (Fin d) (Fin d) ℝ) (xEst : EuclideanSpace ℝ (Fin d))
    {ψ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)} (hψ : Measurable ψ) :
    Measurable (fun γ ↦ directFilterLikelihood Ω xEst (ψ γ)) := by
  simp only [directFilterLikelihood_apply]
  have hsub : Measurable (fun γ ↦ ψ γ - xEst) := hψ.sub measurable_const
  have hlin : Measurable (fun γ ↦ Ω⁻¹.toEuclideanLin (ψ γ - xEst)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) Ω⁻¹).continuous.measurable.comp hsub
  exact Real.measurable_exp.comp
    (measurable_const.mul (continuous_inner.measurable.comp (hsub.prodMk hlin)))

/-- When $\Omega$ is positive definite and $\psi : \mathbb{R}^l \to \mathbb{R}^d$ is measurable,
updating any parameter probability density `pParamPrior` by `directFilterLikelihood Ω xEst ∘ ψ`
yields a valid probability density on $\mathbb{R}^l$. -/
theorem isProbDensity_paramBayesPosteriorDensity_directFilterLikelihood {d l : ℕ}
    {pParamPrior : EuclideanSpace ℝ (Fin l) → ℝ} (hp : IsProbDensity pParamPrior)
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosDef) (xEst : EuclideanSpace ℝ (Fin d))
    {ψ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)} (hψ : Measurable ψ) :
    IsProbDensity
      (paramBayesPosteriorDensity pParamPrior (fun γ ↦ directFilterLikelihood Ω xEst (ψ γ))) :=
  isProbDensity_paramBayesPosteriorDensity hp
    (measurable_directFilterLikelihood_comp Ω xEst hψ)
    (fun γ ↦ directFilterLikelihood_pos Ω xEst (ψ γ))
    ⟨1, fun γ ↦ directFilterLikelihood_le_one hΩ xEst (ψ γ)⟩

/-- Normalized Direct Filter importance weights
$w_k = \frac{L_\Omega(\bar{X}_{n+1} \mid \bar{X}_{n+1}^{\tilde{\gamma}^k})}
{\sum_{i=1}^K L_\Omega(\bar{X}_{n+1} \mid \bar{X}_{n+1}^{\tilde{\gamma}^i})}$. -/
def directFilterWeights {d K : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (xEst : EuclideanSpace ℝ (Fin d))
    (xPred : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) : ℝ :=
  ProbabilityTheory.normalizeWeights (fun i ↦ directFilterLikelihood Ω xEst (xPred i)) k

/-- Definitional unfolding of `directFilterWeights`. -/
lemma directFilterWeights_def {d K : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (xEst : EuclideanSpace ℝ (Fin d)) (xPred : Fin K → EuclideanSpace ℝ (Fin d)) :
    directFilterWeights Ω xEst xPred =
      ProbabilityTheory.normalizeWeights (fun i ↦ directFilterLikelihood Ω xEst (xPred i)) := rfl

/-- Pointwise evaluation of `directFilterWeights Ω xEst xPred k`. -/
@[simp, grind =] lemma directFilterWeights_apply {d K : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (xEst : EuclideanSpace ℝ (Fin d)) (xPred : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    directFilterWeights Ω xEst xPred k =
      ProbabilityTheory.normalizeWeights (fun i ↦ directFilterLikelihood Ω xEst (xPred i)) k := rfl

/-- Strict positivity of every particle weight `directFilterWeights Ω xEst xPred k`. -/
theorem directFilterWeights_pos {d K : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (xEst : EuclideanSpace ℝ (Fin d)) (xPred : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    0 < directFilterWeights Ω xEst xPred k :=
  ProbabilityTheory.normalizeWeights_pos
    (fun i ↦ directFilterLikelihood_pos Ω xEst (xPred i)) k

/-- For $K \ge 1$, `directFilterWeights Ω xEst xPred` forms a finite probability distribution
`ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_directFilterWeights {d K : ℕ} [NeZero K] (Ω : Matrix (Fin d) (Fin d) ℝ)
    (xEst : EuclideanSpace ℝ (Fin d)) (xPred : Fin K → EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.IsProbDist (directFilterWeights Ω xEst xPred) :=
  ProbabilityTheory.isProbDist_normalizeWeights
    (fun i ↦ (directFilterLikelihood_pos Ω xEst (xPred i)).le)
    ⟨⟨0, NeZero.pos K⟩, directFilterLikelihood_pos Ω xEst (xPred ⟨0, NeZero.pos K⟩)⟩

/-- Unit normalization $\sum_{k=1}^K w_k = 1$ of `directFilterWeights` for $K \ge 1$. -/
theorem sum_directFilterWeights_eq_one {d K : ℕ} [NeZero K] (Ω : Matrix (Fin d) (Fin d) ℝ)
    (xEst : EuclideanSpace ℝ (Fin d)) (xPred : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin K, directFilterWeights Ω xEst xPred k = 1 :=
  (isProbDist_directFilterWeights Ω xEst xPred).sum_eq_one

/-- Sharp Effective Sample Size bounds $1 \le \mathrm{ESS}(w) \le K$ for `directFilterWeights`. -/
theorem effectiveSampleSize_directFilterWeights_mem_Icc {d K : ℕ} [NeZero K]
    (Ω : Matrix (Fin d) (Fin d) ℝ) (xEst : EuclideanSpace ℝ (Fin d))
    (xPred : Fin K → EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.effectiveSampleSize (directFilterWeights Ω xEst xPred) ∈
      Set.Icc 1 (K : ℝ) := by
  have hw := isProbDist_directFilterWeights Ω xEst xPred
  exact ⟨hw.one_le_effectiveSampleSize, by simpa using hw.effectiveSampleSize_le_card⟩

/-! ### 3. Weighted Empirical Measures, Resampling, and Multinomial Unbiasedness -/

/-- Weighted empirical parameter measure $\sum_{k=1}^K w_k\,\delta_{\tilde{\gamma}^k}$ on
$\mathbb{R}^l$. -/
def directFilterWeightedMeasure {l K : ℕ} (w : Fin K → ℝ)
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l)) : Measure (EuclideanSpace ℝ (Fin l)) :=
  ∑ k : Fin K, ENNReal.ofReal (w k) • Measure.dirac (γTilde k)

/-- Definitional unfolding of `directFilterWeightedMeasure`. -/
lemma directFilterWeightedMeasure_def {l K : ℕ} (w : Fin K → ℝ)
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l)) :
    directFilterWeightedMeasure w γTilde =
      ∑ k : Fin K, ENNReal.ofReal (w k) • Measure.dirac (γTilde k) := rfl

/-- When $w$ is a finite probability distribution (`ProbabilityTheory.IsProbDist w`),
`directFilterWeightedMeasure w γTilde` is a probability measure on $\mathbb{R}^l$. -/
theorem isProbabilityMeasure_directFilterWeightedMeasure {l K : ℕ} {w : Fin K → ℝ}
    (hw : ProbabilityTheory.IsProbDist w) (γTilde : Fin K → EuclideanSpace ℝ (Fin l)) :
    IsProbabilityMeasure (directFilterWeightedMeasure w γTilde) := by
  refine ⟨?_⟩
  rw [directFilterWeightedMeasure_def, measure_finset_sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact hw.sum_ofReal

/-- Bochner expectation of any Banach-space-valued observable $\varphi$ against
`directFilterWeightedMeasure w γTilde` when $w \ge 0$. -/
theorem integral_directFilterWeightedMeasure {l K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l))
    (φ : EuclideanSpace ℝ (Fin l) → E) :
    ∫ γ, φ γ ∂(directFilterWeightedMeasure w γTilde) = ∑ k : Fin K, w k • φ (γTilde k) := by
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      Integrable φ (ENNReal.ofReal (w k) • Measure.dirac (γTilde k)) := fun k _ ↦
    ((integrable_const (φ (γTilde k))).congr (ae_eq_dirac φ).symm).smul_measure
      ENNReal.ofReal_ne_top
  rw [directFilterWeightedMeasure_def, integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k)]

/-- Exact first-moment identity for the weighted empirical parameter measure:
$\int_{\mathbb{R}^l} \gamma\,\mathrm{d}(\sum_{k=1}^K w_k\,\delta_{\tilde{\gamma}^k})(\gamma)
= \sum_{k=1}^K w_k \tilde{\gamma}^k$. -/
theorem integral_id_directFilterWeightedMeasure {l K : ℕ}
    {w : Fin K → ℝ} (hw : ProbabilityTheory.IsProbDist w)
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l)) :
    ∫ γ, γ ∂(directFilterWeightedMeasure w γTilde) = ∑ k : Fin K, w k • γTilde k :=
  integral_directFilterWeightedMeasure hw.nonneg γTilde id

/-- Resampled parameter particle cloud $\gamma_{n+1}^k = \tilde{\gamma}_{n+1}^{a_k}$ indexed by an
ancestor map `resampleIdx : Fin K → Fin K`. -/
def resampledParticles {l K : ℕ}
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l))
    (resampleIdx : Fin K → Fin K) (k : Fin K) : EuclideanSpace ℝ (Fin l) :=
  γTilde (resampleIdx k)

/-- Definitional unfolding of `resampledParticles`. -/
lemma resampledParticles_def {l K : ℕ}
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l)) (resampleIdx : Fin K → Fin K) :
    resampledParticles γTilde resampleIdx = fun k ↦ γTilde (resampleIdx k) := rfl

/-- Pointwise evaluation of `resampledParticles γTilde resampleIdx k`. -/
@[simp, grind =] lemma resampledParticles_apply {l K : ℕ}
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l))
    (resampleIdx : Fin K → Fin K) (k : Fin K) :
    resampledParticles γTilde resampleIdx k = γTilde (resampleIdx k) := rfl

/-- Equal-weight Direct Filter parameter estimator
$\bar{\gamma}_{n+1} = \frac{1}{K}\sum_{k=1}^K \gamma_{n+1}^k$. -/
def directFilterEstimate {l K : ℕ}
    (γResampled : Fin K → EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, γResampled k

/-- Definitional unfolding of `directFilterEstimate`. -/
lemma directFilterEstimate_def {l K : ℕ} :
    directFilterEstimate (l := l) (K := K) =
      fun γResampled ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, γResampled k := rfl

/-- Evaluation of `directFilterEstimate γResampled`. -/
@[simp, grind =] lemma directFilterEstimate_apply {l K : ℕ}
    (γResampled : Fin K → EuclideanSpace ℝ (Fin l)) :
    directFilterEstimate γResampled = (K : ℝ)⁻¹ • ∑ k : Fin K, γResampled k := rfl

/-- Coordinatewise agreement between `directFilterEstimate` and `ProbabilityTheory.ensembleMean`. -/
theorem directFilterEstimate_coord_eq_ensembleMean {l K : ℕ}
    (γResampled : Fin K → EuclideanSpace ℝ (Fin l)) (i : Fin l) :
    (directFilterEstimate γResampled) i =
      ProbabilityTheory.ensembleMean (fun k j ↦ (γResampled k) j) i :=
  ensfStateEstimate_coord_eq_ensembleMean γResampled i

/-- Constant particle cloud reproduction: for $K \ge 1$, `directFilterEstimate` of a constant
particle cloud equals that constant vector. -/
theorem directFilterEstimate_const {l K : ℕ} [NeZero K] (γ : EuclideanSpace ℝ (Fin l)) :
    directFilterEstimate (fun _ : Fin K ↦ γ) = γ :=
  ensfStateEstimate_const γ

/-- Uniform empirical parameter measure $\frac{1}{K} \sum_{k=1}^K \delta_{\gamma^k}$ on
$\mathbb{R}^l$. -/
def directFilterEmpiricalMeasure {l K : ℕ}
    (γResampled : Fin K → EuclideanSpace ℝ (Fin l)) : Measure (EuclideanSpace ℝ (Fin l)) :=
  (K : ℝ≥0∞)⁻¹ • ∑ k : Fin K, Measure.dirac (γResampled k)

/-- Definitional unfolding of `directFilterEmpiricalMeasure`. -/
lemma directFilterEmpiricalMeasure_def {l K : ℕ}
    (γResampled : Fin K → EuclideanSpace ℝ (Fin l)) :
    directFilterEmpiricalMeasure γResampled =
      (K : ℝ≥0∞)⁻¹ • ∑ k : Fin K, Measure.dirac (γResampled k) := rfl

/-- For $K \ge 1$, `directFilterEmpiricalMeasure γResampled` is a probability measure. -/
theorem isProbabilityMeasure_directFilterEmpiricalMeasure {l K : ℕ} [NeZero K]
    (γResampled : Fin K → EuclideanSpace ℝ (Fin l)) :
    IsProbabilityMeasure (directFilterEmpiricalMeasure γResampled) := by
  refine ⟨?_⟩
  rw [directFilterEmpiricalMeasure_def, smul_apply, measure_finset_sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne K)) (ENNReal.natCast_ne_top K)

/-- Expectation of the identity against the uniform empirical measure
`(K : ℝ≥0∞)⁻¹ • ∑ k : Fin K, Measure.dirac (γResampled k)` equals
`directFilterEstimate γResampled`. -/
theorem integral_id_directFilterEmpiricalMeasure {l K : ℕ}
    (γResampled : Fin K → EuclideanSpace ℝ (Fin l)) :
    ∫ γ, γ ∂((K : ℝ≥0∞)⁻¹ • ∑ k : Fin K, Measure.dirac (γResampled k)) =
      directFilterEstimate γResampled := by
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun x : EuclideanSpace ℝ (Fin l) ↦ x)
        (Measure.dirac (γResampled k)) := fun k _ ↦
    (integrable_const (γResampled k)).congr (ae_eq_dirac id).symm
  rw [integral_smul_measure, integral_finsetSum_measure hint]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, integral_dirac, directFilterEstimate_apply]

/-- Convex-hull containment: for $K \ge 1$ and any ancestor map `resampleIdx`, the resampled
estimator `directFilterEstimate (resampledParticles γTilde resampleIdx)` lies in the convex hull
of `Set.range γTilde`. -/
theorem directFilterEstimate_mem_convexHull {l K : ℕ} [NeZero K]
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l)) (resampleIdx : Fin K → Fin K) :
    directFilterEstimate (resampledParticles γTilde resampleIdx) ∈
      convexHull ℝ (Set.range γTilde) := by
  have hK_pos : (0 : ℝ) < ∑ _k ∈ (Finset.univ : Finset (Fin K)), (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr (NeZero.pos K)
  have hmem := Finset.univ.centerMass_mem_convexHull (R := ℝ)
    (w := fun _ : Fin K ↦ (1 : ℝ)) (z := resampledParticles γTilde resampleIdx)
    (s := Set.range γTilde) (fun _ _ ↦ zero_le_one) hK_pos
    (fun k _ ↦ ⟨resampleIdx k, rfl⟩)
  simpa [Finset.centerMass, directFilterEstimate_apply] using hmem

/-! #### Multinomial Resampling Unbiasedness -/

private lemma resampled_eq_sum_indicator {Ω₀ : Type*} {l K : ℕ}
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l)) (idx : Ω₀ → Fin K) :
    (fun ω ↦ γTilde (idx ω)) =
      fun ω ↦ ∑ i : Fin K, {ω' | idx ω' = i}.indicator (fun _ ↦ γTilde i) ω := by
  funext ω
  symm
  rw [Finset.sum_eq_single (idx ω)]
  · simp
  · intro i _ hne
    exact Set.indicator_of_notMem hne.symm _
  · intro hmem
    exact absurd (Finset.mem_univ (idx ω)) hmem

private lemma integrable_resampled_single {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsFiniteMeasure P] {l K : ℕ}
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l))
    {idx : Ω₀ → Fin K} (hidx : Measurable idx) :
    Integrable (fun ω ↦ γTilde (idx ω)) P := by
  rw [resampled_eq_sum_indicator γTilde idx]
  exact integrable_finset_sum_fun Finset.univ fun i _ ↦
    (integrable_const (γTilde i)).indicator (hidx (measurableSet_singleton i))

/-- Expectation of a single categorically resampled particle equals the weighted particle sum
$\sum_{i=1}^K w_i \tilde{\gamma}^i$. -/
theorem integral_resampledParticles_single {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {l K : ℕ}
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l)) {w : Fin K → ℝ}
    {idx : Fin K → Ω₀ → Fin K} (hidx_meas : ∀ k, Measurable (idx k))
    (hidx_law : ∀ k i, P.real {ω | idx k ω = i} = w i) (k : Fin K) :
    ∫ ω, resampledParticles γTilde (fun j ↦ idx j ω) k ∂P = ∑ i : Fin K, w i • γTilde i := by
  simp only [resampledParticles_apply]
  rw [resampled_eq_sum_indicator γTilde (idx k),
    integral_finset_sum_fun (f := fun i ↦ {ω' | idx k ω' = i}.indicator (fun _ ↦ γTilde i))
      Finset.univ fun i _ ↦
        (integrable_const (γTilde i)).indicator (hidx_meas k (measurableSet_singleton i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmeas : MeasurableSet {ω' | idx k ω' = i} := hidx_meas k (measurableSet_singleton i)
  rw [integral_indicator_const (γTilde i) hmeas, hidx_law k i]

/-- **Multinomial Resampling Unbiasedness**: on a probability space $(\Omega_0, P)$, if
`w : Fin K → ℝ` satisfies `ProbabilityTheory.IsProbDist w` and each ancestor draw `idx k` is
measurable with categorical marginal probabilities $P(\{\omega \mid \mathrm{idx}_k(\omega) = i\})
= w_i$, then the expected resampled Direct Filter parameter estimator equals the exact weighted
posterior mean $\sum_{i=1}^K w_i \tilde{\gamma}^i$ (requiring no independence across $k$). -/
theorem integral_directFilterEstimate_resampled {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {l K : ℕ} [NeZero K]
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l))
    {w : Fin K → ℝ} (hw : ProbabilityTheory.IsProbDist w)
    {idx : Fin K → Ω₀ → Fin K} (hidx_meas : ∀ k, Measurable (idx k))
    (hidx_law : ∀ k i, P {ω | idx k ω = i} = ENNReal.ofReal (w i)) :
    ∫ ω, directFilterEstimate (resampledParticles γTilde (fun k ↦ idx k ω)) ∂P =
      ∑ i : Fin K, w i • γTilde i := by
  have hreal : ∀ k i, P.real {ω | idx k ω = i} = w i := fun k i ↦ by
    rw [measureReal_def, hidx_law k i, ENNReal.toReal_ofReal (hw.nonneg i)]
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simp only [directFilterEstimate_apply]
  rw [integral_smul,
    integral_finset_sum_fun (f := fun k ω ↦ resampledParticles γTilde (fun j ↦ idx j ω) k)
      Finset.univ fun k _ ↦ integrable_resampled_single γTilde (hidx_meas k)]
  simp_rw [integral_resampledParticles_single γTilde hidx_meas hreal]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ K (∑ i : Fin K, w i • γTilde i), smul_smul,
    inv_mul_cancel₀ hK_ne, one_smul]

/-- Variant of `integral_directFilterEstimate_resampled` phrased directly in terms of real
marginal probabilities `P.real {ω | idx k ω = i} = w i`. -/
theorem integral_directFilterEstimate_resampled_real {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {l K : ℕ} [NeZero K]
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l)) {w : Fin K → ℝ}
    {idx : Fin K → Ω₀ → Fin K} (hidx_meas : ∀ k, Measurable (idx k))
    (hidx_law : ∀ k i, P.real {ω | idx k ω = i} = w i) :
    ∫ ω, directFilterEstimate (resampledParticles γTilde (fun k ↦ idx k ω)) ∂P =
      ∑ i : Fin K, w i • γTilde i := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simp only [directFilterEstimate_apply]
  rw [integral_smul,
    integral_finset_sum_fun (f := fun k ω ↦ resampledParticles γTilde (fun j ↦ idx j ω) k)
      Finset.univ fun k _ ↦ integrable_resampled_single γTilde (hidx_meas k)]
  simp_rw [integral_resampledParticles_single γTilde hidx_meas hidx_law]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ K (∑ i : Fin K, w i • γTilde i), smul_smul,
    inv_mul_cancel₀ hK_ne, one_smul]

/-- Unbiasedness of resampled `directFilterEstimate` relative to the Bochner mean of
`directFilterWeightedMeasure w γTilde`. -/
theorem integral_directFilterEstimate_resampled_eq_weightedMeasure {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] {l K : ℕ} [NeZero K]
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l))
    {w : Fin K → ℝ} (hw : ProbabilityTheory.IsProbDist w)
    {idx : Fin K → Ω₀ → Fin K} (hidx_meas : ∀ k, Measurable (idx k))
    (hidx_law : ∀ k i, P {ω | idx k ω = i} = ENNReal.ofReal (w i)) :
    ∫ ω, directFilterEstimate (resampledParticles γTilde (fun k ↦ idx k ω)) ∂P =
      ∫ γ, γ ∂(directFilterWeightedMeasure w γTilde) := by
  rw [integral_directFilterEstimate_resampled γTilde hw hidx_meas hidx_law,
    integral_id_directFilterWeightedMeasure hw γTilde]

/-- Canonical multinomial resampling product probability measure on `Fin K → Fin K` induced by a
finite probability distribution `hw : ProbabilityTheory.IsProbDist w`. -/
def multinomialResampleMeasure {K : ℕ} {w : Fin K → ℝ}
    (hw : ProbabilityTheory.IsProbDist w) : Measure (Fin K → Fin K) :=
  Measure.pi fun _ : Fin K ↦ hw.toPMF.toMeasure

/-- Definitional unfolding of `multinomialResampleMeasure`. -/
lemma multinomialResampleMeasure_def {K : ℕ} {w : Fin K → ℝ}
    (hw : ProbabilityTheory.IsProbDist w) :
    multinomialResampleMeasure hw = Measure.pi fun _ : Fin K ↦ hw.toPMF.toMeasure := rfl

/-- `multinomialResampleMeasure hw` is a probability measure on `Fin K → Fin K`. -/
instance isProbabilityMeasure_multinomialResampleMeasure {K : ℕ} {w : Fin K → ℝ}
    (hw : ProbabilityTheory.IsProbDist w) :
    IsProbabilityMeasure (multinomialResampleMeasure hw) := by
  rw [multinomialResampleMeasure_def]
  infer_instance

/-- Marginal categorical law of coordinate $k$ under `multinomialResampleMeasure hw`. -/
theorem multinomialResampleMeasure_apply_eval {K : ℕ} {w : Fin K → ℝ}
    (hw : ProbabilityTheory.IsProbDist w) (k i : Fin K) :
    multinomialResampleMeasure hw {ω | ω k = i} = ENNReal.ofReal (w i) := by
  have hpre : ({ω : Fin K → Fin K | ω k = i} : Set (Fin K → Fin K)) =
      Function.eval k ⁻¹' ({i} : Set (Fin K)) := rfl
  have hmap := Measure.pi_map_eval (μ := fun _ : Fin K ↦ hw.toPMF.toMeasure) k
  simp only [measure_univ, Finset.prod_const_one, one_smul] at hmap
  rw [multinomialResampleMeasure_def, hpre,
    ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton i), hmap,
    PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i),
    ProbabilityTheory.IsProbDist.toPMF_apply]

/-- Concrete instantiation of multinomial resampling unbiasedness on `multinomialResampleMeasure`:
for any $K \ge 1$ and `hw : ProbabilityTheory.IsProbDist w`, the expectation of
`directFilterEstimate (resampledParticles γTilde ω)` over `ω ~ multinomialResampleMeasure hw`
equals $\sum_{i=1}^K w_i \tilde{\gamma}^i$. -/
theorem integral_directFilterEstimate_multinomialResampleMeasure {l K : ℕ} [NeZero K]
    (γTilde : Fin K → EuclideanSpace ℝ (Fin l))
    {w : Fin K → ℝ} (hw : ProbabilityTheory.IsProbDist w) :
    ∫ ω, directFilterEstimate (resampledParticles γTilde ω) ∂(multinomialResampleMeasure hw) =
      ∑ i : Fin K, w i • γTilde i :=
  integral_directFilterEstimate_resampled γTilde hw
    (fun k ↦ measurable_pi_apply k) (multinomialResampleMeasure_apply_eval hw)

end Papers.arxiv_2312_10503
