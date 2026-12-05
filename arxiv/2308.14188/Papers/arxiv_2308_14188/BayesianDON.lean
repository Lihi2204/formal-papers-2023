module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Zhang, Christian Moya, Wing Tat
   Leung, Guang Lin, Hayden Schaeffer, "Bayesian deep operator learning for homogenized to
   fine-scale maps for multiscale PDE", arXiv:2308.14188 (v1), https://arxiv.org/abs/2308.14188.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.Statistics.Bayesian.NaiveBayes
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.Probability.Moments.Mixture

/-!
# Bayesian Multiscale Deep Operator Learning and $M$-Ensemble Uncertainty Quantification

This module formalizes the Bayesian multiscale Deep Operator Network (B-DON) framework, posterior
predictive uncertainty quantification, $M$-ensemble empirical estimators, and replica-exchange
Metropolis swap detailed balance under standard Lean axioms:

1. **Factorized Gaussian likelihood & empirical MSE equivalence**: single-datum density
   `bdonDatumLikelihood` and $N$-observation product likelihood `bdonDatasetLikelihood` on
   `ProbabilityTheory.gaussianPDFReal`, strict positivity, Gaussian peak bounds, integrability
   under any finite prior, closed-form log-likelihood expansion, equivalence between MLE and
   minimizing `bdonEmpiricalMSE`, and Lebesgue normalization over $\mathbb{R}^N$.
2. **Bayesian parameter posterior via Bayes' rule**: marginal evidence `bdonMarginalEvidence`,
   normalized Radon–Nikodym density `bdonPosteriorRN`, posterior measure `bdonPosteriorMeasure`
   via `withDensity`, probability normalization, Radon–Nikodym and density-level Bayes
   proportionality, change-of-expectation formulas, and $L^1$/$L^2$ moment preservation.
3. **Posterior predictive distribution & aleatoric–epistemic decomposition**: predictive density
   `bdonPredictiveDensity` and Giry-monad Gaussian mixture `bdonPredictiveMeasure`, exact
   coincidence with `volume.withDensity`, Tonelli/Fubini Lebesgue normalization, and laws of total
   expectation and total variance separating noise variance $\sigma^2$ from posterior epistemic
   parameter variance `bdonPosteriorEpistemicVar`.
4. **$M$-ensemble estimators, Jensen MSE reduction & replica exchange**: empirical estimators
   `bdonEnsembleMean`, `bdonEnsembleEpistemicVar`, `bdonEnsembleEpistemicStd`, mesh counterparts,
   fitted Gaussian measures `bdonFittedGaussian` and `bdonMeshFittedGaussian`, bridges to
   `sampleMean`/`sampleVariance`/`sampleStdDev`, König–Huygens identity, exact bias–variance MSE
   and discrete $\ell^2$ / relative $\ell^2$ ensemble error reduction, and two-temperature
   replica-exchange Boltzmann swap detailed balance.
5. **Non-vacuity witness**: concrete multiscale operator family `witnessBdonOp` on coarse
   functions `ℝ → ℝ` under a Gaussian parameter prior `gaussianReal 0 1`
   (`bdon_gaussian_prior_witness`).

## Main declarations

* **Likelihood & MLE–MSE**: `bdonDatumLikelihood`, `bdonDatasetLikelihood`, `bdonEmpiricalMSE`,
  `bdonDatasetLikelihood_pos`, `bdonDatasetLikelihood_le`, `integrable_bdonDatasetLikelihood`,
  `log_bdonDatasetLikelihood`, `log_bdonDatasetLikelihood_eq_sub_mse`,
  `isMaxOn_bdonDatasetLikelihood_iff_isMinOn_mse`, `integral_bdonDatasetLikelihood_eq_one`.
* **Bayesian posterior**: `bdonMarginalEvidence`, `bdonPosteriorRN`, `bdonPosteriorMeasure`,
  `bdonMarginalEvidence_pos`, `isProbabilityMeasure_bdonPosteriorMeasure`,
  `rnDeriv_bdonPosteriorMeasure`, `bdonPosteriorRN_div_bdonPosteriorRN`,
  `bdonPosteriorMeasure_withDensity_prior`, `integral_bdonPosteriorMeasure_real`,
  `memLp_two_bdonPosteriorMeasure_of_memLp_prior`.
* **Posterior predictive**: `bdonPredictiveDensity`, `bdonPredictiveMeasure`,
  `bdonPosteriorPredMean`, `bdonPosteriorEpistemicVar`,
  `isProbabilityMeasure_bdonPredictiveMeasure`, `bdonPredictiveMeasure_eq_withDensity`,
  `integral_bdonPredictiveDensity_eq_one`, `integral_id_bdonPredictiveMeasure`,
  `integral_mul_bdonPredictiveDensity`, `variance_id_bdonPredictiveMeasure`,
  `integral_sub_sq_mul_bdonPredictiveDensity`.
* **$M$-ensemble & replica exchange**: `bdonEnsembleMean`, `bdonEnsembleEpistemicVar`,
  `bdonEnsembleEpistemicStd`, `bdonMeshEnsembleMean`, `bdonMeshEnsembleEpistemicVar`,
  `bdonFittedGaussian`, `bdonMeshFittedGaussian`, `sq_sub_bdonEnsembleMean_eq`,
  `sq_sub_bdonEnsembleMean_lt_iff`, `relativeL2Error_bdonMeshEnsembleMean_le`, `bdonPotential`,
  `replicaGibbsWeight`, `replicaSwapRatio`, `replicaSwapAcceptProb`,
  `replicaExchange_detailed_balance`, `bdon_gaussian_prior_witness`.

## Source correspondence

From `main.tex`, Section 5 (`\label{sec:Bayesian-DON}`, lines
293–323):
* Lines 296–301, `\eqref{eq:gaussian-likelihood}`, `\eqref{eqn_loss}`: `bdonDatumLikelihood`,
  `bdonDatasetLikelihood`, `bdonEmpiricalMSE`, `log_bdonDatasetLikelihood`,
  `isMaxOn_bdonDatasetLikelihood_iff_isMinOn_mse`, `integral_bdonDatasetLikelihood_eq_one`.
* Lines 306–308 ($p(\theta \mid \mathcal{D}) \propto p(\mathcal{D} \mid \theta) p(\theta)$):
  `bdonMarginalEvidence`, `bdonPosteriorRN`, `bdonPosteriorMeasure`,
  `isProbabilityMeasure_bdonPosteriorMeasure`, `bdonPosteriorRN_div_bdonPosteriorRN`,
  `bdonPosteriorMeasure_withDensity_prior`, `integral_bdonPosteriorMeasure_real`.
* Lines 302–305 ($p(G \mid (u_o, x), \mathcal{D})$ and epistemic uncertainty):
  `bdonPredictiveDensity`, `bdonPredictiveMeasure`, `bdonPredictiveMeasure_eq_withDensity`,
  `integral_bdonPredictiveDensity_eq_one`, `integral_id_bdonPredictiveMeasure`,
  `variance_id_bdonPredictiveMeasure`, `integral_sub_sq_mul_bdonPredictiveDensity`.
* Subsection 5.1 (`\label{subsec:sampling-M-ensemble}`, lines 312–322, `\eqref{eq:mean}`,
  `\eqref{eq:std}`): `bdonEnsembleMean`, `bdonEnsembleEpistemicVar`, `bdonMeshEnsembleMean`,
  `bdonMeshEnsembleEpistemicVar`, `bdonFittedGaussian`, `sq_sub_bdonEnsembleMean_eq`,
  `relativeL2Error_bdonMeshEnsembleMean_le`, `bdonPotential`, `replicaGibbsWeight`,
  `replicaSwapRatio`, `replicaSwapAcceptProb`, `replicaExchange_detailed_balance`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2308_14188

private lemma instProbGaussian (μ : ℝ) (v : ℝ≥0) : IsProbabilityMeasure (gaussianReal μ v) :=
  inferInstance

private lemma integral_id_gaussianReal' (μ : ℝ) (v : ℝ≥0) : ∫ y, y ∂gaussianReal μ v = μ :=
  integral_id_gaussianReal

private lemma variance_id_gaussianReal' (μ : ℝ) (v : ℝ≥0) : Var[id; gaussianReal μ v] = v :=
  variance_id_gaussianReal

/-! ### 1. Factorized Gaussian Data Likelihood and Empirical MSE Equivalence -/

section GaussianLikelihood

variable {Θ U X : Type*}

/-- Single-observation Gaussian likelihood density
$\mathcal{N}(g_{\mathrm{obs}} \mid G_\theta(u_0)(x), \sigma^2)$ for parameterized operator `G_θ`
at homogenized input `u₀`, spatial query `x`, target `gObs`, and noise scale `σ`. -/
noncomputable def bdonDatumLikelihood
    (G_θ : Θ → U → X → ℝ) (u₀ : U) (x : X) (gObs σ : ℝ) (θ : Θ) : ℝ :=
  gaussianPDFReal (G_θ θ u₀ x) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) gObs
/-- Definitional unfolding of `bdonDatumLikelihood`. -/
theorem bdonDatumLikelihood_def (G_θ : Θ → U → X → ℝ) (u₀ : U) (x : X) (gObs σ : ℝ) :
    bdonDatumLikelihood G_θ u₀ x gObs σ =
      fun θ ↦ gaussianPDFReal (G_θ θ u₀ x) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) gObs := rfl
/-- Pointwise evaluation of `bdonDatumLikelihood`. -/
@[simp, grind =]
theorem bdonDatumLikelihood_apply (G_θ : Θ → U → X → ℝ) (u₀ : U) (x : X) (gObs σ : ℝ) (θ : Θ) :
    bdonDatumLikelihood G_θ u₀ x gObs σ θ =
      gaussianPDFReal (G_θ θ u₀ x) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) gObs := rfl

/-- Factorized $N$-observation Gaussian dataset likelihood
$p(\mathcal{D} \mid \theta) = \prod_{j=1}^N \mathcal{N}(g_{\mathrm{obs}, j} \mid
G_\theta(u_{0, j})(x_j), \sigma^2)$. -/
noncomputable def bdonDatasetLikelihood {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (θ : Θ) : ℝ :=
  ∏ j : Fin N, bdonDatumLikelihood G_θ (u₀ j) (x j) (gObs j) σ θ
/-- Definitional unfolding of `bdonDatasetLikelihood`. -/
theorem bdonDatasetLikelihood_def {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) :
    bdonDatasetLikelihood G_θ u₀ x gObs σ =
      fun θ ↦ ∏ j : Fin N, bdonDatumLikelihood G_θ (u₀ j) (x j) (gObs j) σ θ := rfl
/-- Pointwise evaluation of `bdonDatasetLikelihood`. -/
@[simp, grind =]
theorem bdonDatasetLikelihood_apply {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (θ : Θ) :
    bdonDatasetLikelihood G_θ u₀ x gObs σ θ =
      ∏ j : Fin N, bdonDatumLikelihood G_θ (u₀ j) (x j) (gObs j) σ θ := rfl

/-- Empirical mean-squared-error (MSE) loss
$N^{-1} \sum_{j=1}^N (G_\theta(u_{0, j})(x_j) - g_{\mathrm{obs}, j})^2$. -/
noncomputable def bdonEmpiricalMSE {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (θ : Θ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, (G_θ θ (u₀ j) (x j) - gObs j) ^ 2
/-- Definitional unfolding of `bdonEmpiricalMSE`. -/
theorem bdonEmpiricalMSE_def {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) :
    bdonEmpiricalMSE G_θ u₀ x gObs =
      fun θ ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, (G_θ θ (u₀ j) (x j) - gObs j) ^ 2 := rfl
/-- Pointwise evaluation of `bdonEmpiricalMSE`. -/
@[simp, grind =]
theorem bdonEmpiricalMSE_apply {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (θ : Θ) :
    bdonEmpiricalMSE G_θ u₀ x gObs θ =
      (N : ℝ)⁻¹ * ∑ j : Fin N, (G_θ θ (u₀ j) (x j) - gObs j) ^ 2 := rfl

/-- Bridge identifying `bdonEmpiricalMSE` with squared `NumericalAnalysis.rootMeanSquareError`. -/
theorem bdonEmpiricalMSE_eq_rootMeanSquareError_sq {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (θ : Θ) :
    bdonEmpiricalMSE G_θ u₀ x gObs θ =
      (NumericalAnalysis.rootMeanSquareError (fun j ↦ G_θ θ (u₀ j) (x j)) gObs) ^ 2 := by
  rw [NumericalAnalysis.rootMeanSquareError_sq, bdonEmpiricalMSE_apply, Fintype.card_fin,
    div_eq_inv_mul]

/-- Bridge identifying `bdonDatasetLikelihood` with `ProbabilityTheory.diagonalGaussianPDFReal`. -/
theorem bdonDatasetLikelihood_eq_diagonalGaussianPDFReal {N : ℕ} (G_θ : Θ → U → X → ℝ)
    (u₀ : Fin N → U) (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (θ : Θ) :
    bdonDatasetLikelihood G_θ u₀ x gObs σ θ =
      diagonalGaussianPDFReal (fun j ↦ G_θ θ (u₀ j) (x j))
        (fun _ ↦ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) gObs := rfl

/-- On an empty dataset (`N = 0`), `bdonDatasetLikelihood` evaluates to `1`. -/
@[grind =]
theorem bdonDatasetLikelihood_zero (G_θ : Θ → U → X → ℝ) (u₀ : Fin 0 → U) (x : Fin 0 → X)
    (gObs : Fin 0 → ℝ) (σ : ℝ) (θ : Θ) :
    bdonDatasetLikelihood G_θ u₀ x gObs σ θ = 1 := by simp [bdonDatasetLikelihood_apply]

/-- At degenerate zero noise (`σ = 0`), `bdonDatumLikelihood` evaluates to `0`. -/
@[grind =]
theorem bdonDatumLikelihood_zero_noise (G_θ : Θ → U → X → ℝ) (u₀ : U) (x : X) (gObs : ℝ) (θ : Θ) :
    bdonDatumLikelihood G_θ u₀ x gObs 0 θ = 0 := by
  unfold bdonDatumLikelihood gaussianPDFReal
  change (√(2 * Real.pi * 0 ^ 2))⁻¹ * Real.exp (-(gObs - G_θ θ u₀ x) ^ 2 / (2 * 0 ^ 2)) = 0
  simp

private lemma noiseVar_ne_zero {σ : ℝ} (hσ : 0 < σ) : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
  intro h; exact pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h)

/-- Nonnegativity of `bdonDatumLikelihood`. -/
theorem bdonDatumLikelihood_nonneg (G_θ : Θ → U → X → ℝ) (u₀ : U) (x : X) (gObs σ : ℝ) (θ : Θ) :
    0 ≤ bdonDatumLikelihood G_θ u₀ x gObs σ θ := gaussianPDFReal_nonneg _ _ _

/-- Nonnegativity of `bdonDatasetLikelihood`. -/
theorem bdonDatasetLikelihood_nonneg {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (θ : Θ) :
    0 ≤ bdonDatasetLikelihood G_θ u₀ x gObs σ θ :=
  Finset.prod_nonneg fun _ _ ↦ bdonDatumLikelihood_nonneg _ _ _ _ _ _

/-- Strict positivity of `bdonDatumLikelihood` for positive noise scale `0 < σ`. -/
theorem bdonDatumLikelihood_pos (G_θ : Θ → U → X → ℝ) (u₀ : U) (x : X) (gObs : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (θ : Θ) : 0 < bdonDatumLikelihood G_θ u₀ x gObs σ θ :=
  gaussianPDFReal_pos _ _ _ (noiseVar_ne_zero hσ)

/-- Strict positivity of `bdonDatasetLikelihood` for positive noise scale `0 < σ`. -/
theorem bdonDatasetLikelihood_pos {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (θ : Θ) :
    0 < bdonDatasetLikelihood G_θ u₀ x gObs σ θ :=
  Finset.prod_pos fun _ _ ↦ bdonDatumLikelihood_pos _ _ _ _ hσ _

/-- Closed-form exponential expression for `bdonDatumLikelihood` when `0 < σ`. -/
theorem bdonDatumLikelihood_eq_exp (G_θ : Θ → U → X → ℝ) (u₀ : U) (x : X) (gObs : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (θ : Θ) :
    bdonDatumLikelihood G_θ u₀ x gObs σ θ =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(gObs - G_θ θ u₀ x) ^ 2 / (2 * σ ^ 2)) := by
  unfold bdonDatumLikelihood gaussianPDFReal
  change (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(gObs - G_θ θ u₀ x) ^ 2 / (2 * σ ^ 2)) = _
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]

/-- Uniform Gaussian peak bound on `bdonDatumLikelihood` for `0 < σ`. -/
theorem bdonDatumLikelihood_le (G_θ : Θ → U → X → ℝ) (u₀ : U) (x : X) (gObs : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (θ : Θ) :
    bdonDatumLikelihood G_θ u₀ x gObs σ θ ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by
  rw [bdonDatumLikelihood_eq_exp G_θ u₀ x gObs hσ θ]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Closed-form product-exponential formula for `bdonDatasetLikelihood` when `0 < σ`. -/
theorem bdonDatasetLikelihood_eq_exp {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (θ : Θ) :
    bdonDatasetLikelihood G_θ u₀ x gObs σ θ =
      ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ N *
        Real.exp (-(1 / (2 * σ ^ 2)) * ∑ j : Fin N, (gObs j - G_θ θ (u₀ j) (x j)) ^ 2) := by
  rw [bdonDatasetLikelihood_eq_diagonalGaussianPDFReal,
    diagonalGaussianPDFReal_eq_prod_exp (fun j ↦ G_θ θ (u₀ j) (x j))
      (fun _ : Fin N ↦ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) gObs,
    Finset.prod_const, Finset.card_fin]
  change (√(2 * Real.pi * σ ^ 2))⁻¹ ^ N *
    Real.exp (-∑ j : Fin N, (gObs j - G_θ θ (u₀ j) (x j)) ^ 2 / (2 * σ ^ 2)) = _
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  congr 2; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Uniform Gaussian peak bound on `bdonDatasetLikelihood` for `0 < σ`. -/
theorem bdonDatasetLikelihood_le {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (θ : Θ) :
    bdonDatasetLikelihood G_θ u₀ x gObs σ θ ≤ ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ N := by
  rw [bdonDatasetLikelihood_eq_exp G_θ u₀ x gObs hσ θ]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact log-likelihood formula for `bdonDatasetLikelihood` when `0 < σ`:
$\log p(\mathcal{D} \mid \theta) = -\frac{N}{2}\log(2\pi\sigma^2) -
\frac{1}{2\sigma^2} \sum_{j=1}^N (g_{\mathrm{obs}, j} - G_\theta(u_{0, j})(x_j))^2$. -/
theorem log_bdonDatasetLikelihood {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (θ : Θ) :
    Real.log (bdonDatasetLikelihood G_θ u₀ x gObs σ θ) =
      -((N : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) -
        (1 / (2 * σ ^ 2)) * ∑ j : Fin N, (gObs j - G_θ θ (u₀ j) (x j)) ^ 2 := by
  have hbase : 0 < (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by positivity
  have hsq : (Real.sqrt (2 * Real.pi) * σ) ^ 2 = 2 * Real.pi * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [bdonDatasetLikelihood_eq_exp G_θ u₀ x gObs hσ θ,
    Real.log_mul (pow_pos hbase N).ne' (Real.exp_pos _).ne',
    Real.log_pow, Real.log_inv, Real.log_exp, ← hsq, Real.log_pow, Nat.cast_ofNat]
  ring

/-- Exact affine relation between the Gaussian dataset log-likelihood and `bdonEmpiricalMSE`. -/
theorem log_bdonDatasetLikelihood_eq_sub_mse {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (θ : Θ) :
    Real.log (bdonDatasetLikelihood G_θ u₀ x gObs σ θ) =
      -((N : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) -
        ((N : ℝ) / (2 * σ ^ 2)) * bdonEmpiricalMSE G_θ u₀ x gObs θ := by
  rw [log_bdonDatasetLikelihood G_θ u₀ x gObs hσ θ, bdonEmpiricalMSE_apply]
  by_cases hN : N = 0
  · subst hN; simp
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hsum : ∑ j : Fin N, (gObs j - G_θ θ (u₀ j) (x j)) ^ 2 =
        ∑ j : Fin N, (G_θ θ (u₀ j) (x j) - gObs j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; field_simp [hN_ne, hσ.ne']

/-- Order-reversing equivalence between `bdonDatasetLikelihood` and summed squared residuals. -/
theorem bdonDatasetLikelihood_le_iff_sum_sq_le {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (θ₁ θ₂ : Θ) :
    bdonDatasetLikelihood G_θ u₀ x gObs σ θ₁ ≤ bdonDatasetLikelihood G_θ u₀ x gObs σ θ₂ ↔
      ∑ j : Fin N, (gObs j - G_θ θ₂ (u₀ j) (x j)) ^ 2 ≤
        ∑ j : Fin N, (gObs j - G_θ θ₁ (u₀ j) (x j)) ^ 2 := by
  have hc : 0 < ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ N := by positivity
  have h2σ : 0 < 1 / (2 * σ ^ 2) := by positivity
  rw [bdonDatasetLikelihood_eq_exp G_θ u₀ x gObs hσ θ₁,
    bdonDatasetLikelihood_eq_exp G_θ u₀ x gObs hσ θ₂, mul_le_mul_iff_right₀ hc,
    Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff, mul_le_mul_iff_right₀ h2σ]

/-- Order-reversing equivalence between `bdonDatasetLikelihood` and `bdonEmpiricalMSE` on any
nonempty dataset (`[NeZero N]`) with `0 < σ`. -/
theorem bdonDatasetLikelihood_le_iff_mse_le {N : ℕ} [NeZero N] (G_θ : Θ → U → X → ℝ)
    (u₀ : Fin N → U) (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (θ₁ θ₂ : Θ) :
    bdonDatasetLikelihood G_θ u₀ x gObs σ θ₁ ≤ bdonDatasetLikelihood G_θ u₀ x gObs σ θ₂ ↔
      bdonEmpiricalMSE G_θ u₀ x gObs θ₂ ≤ bdonEmpiricalMSE G_θ u₀ x gObs θ₁ := by
  have hN_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  rw [bdonDatasetLikelihood_le_iff_sum_sq_le G_θ u₀ x gObs hσ θ₁ θ₂,
    bdonEmpiricalMSE_apply, bdonEmpiricalMSE_apply, mul_le_mul_iff_right₀ hN_pos]
  have hswap : ∀ θ : Θ, ∑ j : Fin N, (G_θ θ (u₀ j) (x j) - gObs j) ^ 2 =
      ∑ j : Fin N, (gObs j - G_θ θ (u₀ j) (x j)) ^ 2 :=
    fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap θ₁, hswap θ₂]

/-- Maximum-likelihood estimation of `bdonDatasetLikelihood` over `S` is equivalent to minimizing
`bdonEmpiricalMSE` over `S`. -/
theorem isMaxOn_bdonDatasetLikelihood_iff_isMinOn_mse {N : ℕ} [NeZero N] (G_θ : Θ → U → X → ℝ)
    (u₀ : Fin N → U) (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (S : Set Θ) (θ_star : Θ) :
    IsMaxOn (bdonDatasetLikelihood G_θ u₀ x gObs σ) S θ_star ↔
      IsMinOn (bdonEmpiricalMSE G_θ u₀ x gObs) S θ_star := by
  simp only [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter, Filter.eventually_principal]
  exact forall₂_congr fun θ _ ↦ bdonDatasetLikelihood_le_iff_mse_le G_θ u₀ x gObs hσ θ θ_star

/-- Lebesgue normalization of `bdonDatumLikelihood` over `ℝ` when `0 < σ`. -/
theorem integral_bdonDatumLikelihood_eq_one (G_θ : Θ → U → X → ℝ) (u₀ : U) (x : X)
    {σ : ℝ} (hσ : 0 < σ) (θ : Θ) : ∫ g : ℝ, bdonDatumLikelihood G_θ u₀ x g σ θ = 1 :=
  integral_gaussianPDFReal_eq_one (G_θ θ u₀ x) (noiseVar_ne_zero hσ)

/-- Lebesgue normalization of `bdonDatasetLikelihood` over `Fin N → ℝ` when `0 < σ`. -/
theorem integral_bdonDatasetLikelihood_eq_one {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) {σ : ℝ} (hσ : 0 < σ) (θ : Θ) :
    ∫ g : Fin N → ℝ, bdonDatasetLikelihood G_θ u₀ x g σ θ = 1 := by
  have heq : (fun g : Fin N → ℝ ↦ bdonDatasetLikelihood G_θ u₀ x g σ θ) =
      diagonalGaussianPDFReal (fun j ↦ G_θ θ (u₀ j) (x j))
        (fun _ ↦ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) :=
    funext fun g ↦ bdonDatasetLikelihood_eq_diagonalGaussianPDFReal G_θ u₀ x g σ θ
  rw [heq]; exact integral_diagonalGaussianPDFReal_fin_eq_one _ (fun _ ↦ noiseVar_ne_zero hσ)

section Measurability

variable [MeasurableSpace Θ]

/-- Parameter measurability of `bdonDatumLikelihood` when `θ ↦ G_θ θ u₀ x` is measurable. -/
@[fun_prop]
theorem measurable_bdonDatumLikelihood {G_θ : Θ → U → X → ℝ} {u₀ : U} {x : X} (gObs σ : ℝ)
    (hmeas : Measurable (fun θ ↦ G_θ θ u₀ x)) :
    Measurable (bdonDatumLikelihood G_θ u₀ x gObs σ) := by
  have h : bdonDatumLikelihood G_θ u₀ x gObs σ =
      fun θ ↦ (fun p : ℝ × ℝ≥0 × ℝ ↦ gaussianPDFReal p.1 p.2.1 p.2.2)
        (G_θ θ u₀ x, (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0), gObs) := rfl
  rw [h]; exact measurable_uncurry_gaussianPDFReal.comp (hmeas.prodMk measurable_const)

/-- Joint measurability of `(θ, y) ↦ bdonDatumLikelihood G_θ u₀ x y σ θ` on `Θ × ℝ`. -/
theorem measurable_uncurry_bdonDatumLikelihood {G_θ : Θ → U → X → ℝ} {u₀ : U} {x : X} (σ : ℝ)
    (hmeas : Measurable (fun θ ↦ G_θ θ u₀ x)) :
    Measurable (fun p : Θ × ℝ ↦ bdonDatumLikelihood G_θ u₀ x p.2 σ p.1) := by
  have h : (fun p : Θ × ℝ ↦ bdonDatumLikelihood G_θ u₀ x p.2 σ p.1) =
      fun p : Θ × ℝ ↦ (fun q : ℝ × ℝ≥0 × ℝ ↦ gaussianPDFReal q.1 q.2.1 q.2.2)
        (G_θ p.1 u₀ x, (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0), p.2) := rfl
  rw [h]; exact measurable_uncurry_gaussianPDFReal.comp
    ((hmeas.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))

/-- Parameter measurability of `bdonDatasetLikelihood` when `G_θ` is sensorwise measurable. -/
@[fun_prop]
theorem measurable_bdonDatasetLikelihood {N : ℕ} {G_θ : Θ → U → X → ℝ} {u₀ : Fin N → U}
    {x : Fin N → X} (gObs : Fin N → ℝ) (σ : ℝ)
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j))) :
    Measurable (bdonDatasetLikelihood G_θ u₀ x gObs σ) := by
  rw [bdonDatasetLikelihood_def]
  exact Finset.measurable_prod Finset.univ
    (fun j _ ↦ measurable_bdonDatumLikelihood (gObs j) σ (hmeas j))

/-- Integrability of `bdonDatumLikelihood` against any finite measure `μ` on `Θ` when `0 < σ`. -/
theorem integrable_bdonDatumLikelihood {G_θ : Θ → U → X → ℝ} {u₀ : U} {x : X} (gObs : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (μ : Measure Θ) [IsFiniteMeasure μ]
    (hmeas : Measurable (fun θ ↦ G_θ θ u₀ x)) :
    Integrable (bdonDatumLikelihood G_θ u₀ x gObs σ) μ := by
  refine (integrable_const ((Real.sqrt (2 * Real.pi) * σ)⁻¹)).mono'
    (measurable_bdonDatumLikelihood gObs σ hmeas).aestronglyMeasurable ?_
  filter_upwards with θ
  rw [Real.norm_of_nonneg (bdonDatumLikelihood_nonneg G_θ u₀ x gObs σ θ)]
  exact bdonDatumLikelihood_le G_θ u₀ x gObs hσ θ

/-- Integrability of `bdonDatasetLikelihood` against any finite `prior` on `Θ` when `0 < σ`. -/
theorem integrable_bdonDatasetLikelihood {N : ℕ} {G_θ : Θ → U → X → ℝ} {u₀ : Fin N → U}
    {x : Fin N → X} (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsFiniteMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j))) :
    Integrable (bdonDatasetLikelihood G_θ u₀ x gObs σ) prior := by
  refine (integrable_const (((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ N)).mono'
    (measurable_bdonDatasetLikelihood gObs σ hmeas).aestronglyMeasurable ?_
  filter_upwards with θ
  rw [Real.norm_of_nonneg (bdonDatasetLikelihood_nonneg G_θ u₀ x gObs σ θ)]
  exact bdonDatasetLikelihood_le G_θ u₀ x gObs hσ θ

end Measurability
end GaussianLikelihood

/-! ### 2. Bayesian Parameter Posterior via Bayes' Rule -/

section BayesianPosterior

variable {Θ U X : Type*} [MeasurableSpace Θ]

/-- Marginal data evidence $Z(\mathcal{D}) = \int_\Theta p(\mathcal{D} \mid \theta)\, d\pi(\theta)$
with respect to `prior`. -/
noncomputable def bdonMarginalEvidence {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) : ℝ :=
  ∫ θ, bdonDatasetLikelihood G_θ u₀ x gObs σ θ ∂prior
/-- Definitional unfolding of `bdonMarginalEvidence`. -/
theorem bdonMarginalEvidence_def {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) :
    bdonMarginalEvidence G_θ u₀ x gObs σ prior =
      ∫ θ, bdonDatasetLikelihood G_θ u₀ x gObs σ θ ∂prior := rfl

/-- Normalized Radon–Nikodym posterior density $Z(\mathcal{D})^{-1} p(\mathcal{D} \mid \theta)$
with respect to `prior`. -/
noncomputable def bdonPosteriorRN {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (θ : Θ) : ℝ :=
  (bdonMarginalEvidence G_θ u₀ x gObs σ prior)⁻¹ * bdonDatasetLikelihood G_θ u₀ x gObs σ θ
/-- Definitional unfolding of `bdonPosteriorRN`. -/
theorem bdonPosteriorRN_def {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) :
    bdonPosteriorRN G_θ u₀ x gObs σ prior = fun θ ↦
      (bdonMarginalEvidence G_θ u₀ x gObs σ prior)⁻¹ * bdonDatasetLikelihood G_θ u₀ x gObs σ θ :=
  rfl
/-- Pointwise evaluation of `bdonPosteriorRN`. -/
@[simp, grind =]
theorem bdonPosteriorRN_apply {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (θ : Θ) :
    bdonPosteriorRN G_θ u₀ x gObs σ prior θ =
      (bdonMarginalEvidence G_θ u₀ x gObs σ prior)⁻¹ * bdonDatasetLikelihood G_θ u₀ x gObs σ θ :=
  rfl

/-- Bayesian parameter posterior measure constructed via `MeasureTheory.Measure.withDensity` with
density `bdonPosteriorRN` relative to `prior`. -/
noncomputable def bdonPosteriorMeasure {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) : Measure Θ :=
  prior.withDensity (fun θ ↦ ENNReal.ofReal (bdonPosteriorRN G_θ u₀ x gObs σ prior θ))
/-- Definitional unfolding of `bdonPosteriorMeasure`. -/
theorem bdonPosteriorMeasure_def {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) :
    bdonPosteriorMeasure G_θ u₀ x gObs σ prior =
      prior.withDensity (fun θ ↦ ENNReal.ofReal (bdonPosteriorRN G_θ u₀ x gObs σ prior θ)) := rfl

/-- Evaluation of `bdonPosteriorMeasure` on a measurable parameter event `s`. -/
theorem bdonPosteriorMeasure_apply {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) {s : Set Θ} (hs : MeasurableSet s) :
    bdonPosteriorMeasure G_θ u₀ x gObs σ prior s =
      ∫⁻ θ in s, ENNReal.ofReal (bdonPosteriorRN G_θ u₀ x gObs σ prior θ) ∂prior :=
  withDensity_apply _ hs

/-- Nonnegativity of `bdonMarginalEvidence`. -/
theorem bdonMarginalEvidence_nonneg {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) :
    0 ≤ bdonMarginalEvidence G_θ u₀ x gObs σ prior :=
  integral_nonneg fun _ ↦ bdonDatasetLikelihood_nonneg _ _ _ _ _ _

/-- Upper bound on `bdonMarginalEvidence` under a probability prior when `0 < σ`. -/
theorem bdonMarginalEvidence_le {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ) [IsProbabilityMeasure prior]
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j))) :
    bdonMarginalEvidence G_θ u₀ x gObs σ prior ≤ ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ N := by
  calc bdonMarginalEvidence G_θ u₀ x gObs σ prior
      ≤ ∫ _, ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ N ∂prior :=
        integral_mono (integrable_bdonDatasetLikelihood gObs hσ prior hmeas)
          (integrable_const _) (bdonDatasetLikelihood_le G_θ u₀ x gObs hσ)
    _ = ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ N := by simp

/-- Strict positivity of `bdonMarginalEvidence` under any probability prior when `0 < σ` and `G_θ`
is sensorwise measurable. -/
theorem bdonMarginalEvidence_pos {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ) [IsProbabilityMeasure prior]
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j))) :
    0 < bdonMarginalEvidence G_θ u₀ x gObs σ prior := by
  rw [bdonMarginalEvidence_def]
  have hnn : 0 ≤ᵐ[prior] bdonDatasetLikelihood G_θ u₀ x gObs σ :=
    ae_of_all _ (bdonDatasetLikelihood_nonneg G_θ u₀ x gObs σ)
  refine (integral_pos_iff_support_of_nonneg_ae hnn
    (integrable_bdonDatasetLikelihood gObs hσ prior hmeas)).mpr ?_
  have hsupp : Function.support (bdonDatasetLikelihood G_θ u₀ x gObs σ) = Set.univ := by
    ext θ; simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (bdonDatasetLikelihood_pos G_θ u₀ x gObs hσ θ).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- Nonnegativity of `bdonPosteriorRN`. -/
theorem bdonPosteriorRN_nonneg {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (θ : Θ) :
    0 ≤ bdonPosteriorRN G_θ u₀ x gObs σ prior θ :=
  mul_nonneg (inv_nonneg.mpr (bdonMarginalEvidence_nonneg _ _ _ _ _ _))
    (bdonDatasetLikelihood_nonneg _ _ _ _ _ _)

/-- Strict positivity of `bdonPosteriorRN` under a probability prior when `0 < σ`. -/
theorem bdonPosteriorRN_pos {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ) [IsProbabilityMeasure prior]
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j))) (θ : Θ) :
    0 < bdonPosteriorRN G_θ u₀ x gObs σ prior θ :=
  mul_pos (inv_pos.mpr (bdonMarginalEvidence_pos G_θ u₀ x gObs hσ prior hmeas))
    (bdonDatasetLikelihood_pos G_θ u₀ x gObs hσ θ)

/-- Uniform upper bound on `bdonPosteriorRN` when `0 < σ`. -/
theorem bdonPosteriorRN_le {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ) (θ : Θ) :
    bdonPosteriorRN G_θ u₀ x gObs σ prior θ ≤
      (bdonMarginalEvidence G_θ u₀ x gObs σ prior)⁻¹ * ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ N :=
  mul_le_mul_of_nonneg_left (bdonDatasetLikelihood_le G_θ u₀ x gObs hσ θ)
    (inv_nonneg.mpr (bdonMarginalEvidence_nonneg _ _ _ _ _ _))

/-- Measurability of `bdonPosteriorRN` when `G_θ` is sensorwise measurable. -/
@[fun_prop]
theorem measurable_bdonPosteriorRN {N : ℕ} {G_θ : Θ → U → X → ℝ} {u₀ : Fin N → U} {x : Fin N → X}
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ)
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j))) :
    Measurable (bdonPosteriorRN G_θ u₀ x gObs σ prior) :=
  measurable_const.mul (measurable_bdonDatasetLikelihood gObs σ hmeas)

/-- Unit prior-integral normalization of `bdonPosteriorRN` when `0 < σ`. -/
theorem integral_bdonPosteriorRN_eq_one {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j))) :
    ∫ θ, bdonPosteriorRN G_θ u₀ x gObs σ prior θ ∂prior = 1 := by
  have hZ := bdonMarginalEvidence_pos G_θ u₀ x gObs hσ prior hmeas
  rw [bdonPosteriorRN_def, integral_const_mul, ← bdonMarginalEvidence_def,
    inv_mul_cancel₀ hZ.ne']

/-- `bdonPosteriorMeasure` is a genuine probability measure whenever `prior` is a probability
measure, `0 < σ`, and `G_θ` is sensorwise measurable. -/
theorem isProbabilityMeasure_bdonPosteriorMeasure {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j))) :
    IsProbabilityMeasure (bdonPosteriorMeasure G_θ u₀ x gObs σ prior) := by
  have hint : Integrable (bdonPosteriorRN G_θ u₀ x gObs σ prior) prior :=
    (integrable_bdonDatasetLikelihood gObs hσ prior hmeas).const_mul _
  have hnn : 0 ≤ᵐ[prior] bdonPosteriorRN G_θ u₀ x gObs σ prior :=
    ae_of_all _ (bdonPosteriorRN_nonneg G_θ u₀ x gObs σ prior)
  refine ⟨?_⟩
  rw [bdonPosteriorMeasure_apply G_θ u₀ x gObs σ prior MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_bdonPosteriorRN_eq_one G_θ u₀ x gObs hσ prior hmeas, ENNReal.ofReal_one]

/-- Absolute continuity of `bdonPosteriorMeasure` with respect to `prior`. -/
theorem bdonPosteriorMeasure_absolutelyContinuous {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) :
    bdonPosteriorMeasure G_θ u₀ x gObs σ prior ≪ prior :=
  withDensity_absolutelyContinuous _ _

/-- Radon–Nikodym Bayes' rule identity: `(bdonPosteriorMeasure ...).rnDeriv prior` agrees
`prior`-almost everywhere with `ENNReal.ofReal ∘ bdonPosteriorRN`. -/
theorem rnDeriv_bdonPosteriorMeasure {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) [SigmaFinite prior]
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j))) :
    (bdonPosteriorMeasure G_θ u₀ x gObs σ prior).rnDeriv prior =ᵐ[prior]
      fun θ ↦ ENNReal.ofReal (bdonPosteriorRN G_θ u₀ x gObs σ prior θ) :=
  Measure.rnDeriv_withDensity prior
    (Measurable.ennreal_ofReal (measurable_bdonPosteriorRN gObs σ prior hmeas))

/-- Bayes' rule unnormalized recovery: `bdonPosteriorRN * bdonMarginalEvidence` recovers
`bdonDatasetLikelihood`. -/
theorem bdonPosteriorRN_mul_marginalEvidence {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    (θ : Θ) :
    bdonPosteriorRN G_θ u₀ x gObs σ prior θ * bdonMarginalEvidence G_θ u₀ x gObs σ prior =
      bdonDatasetLikelihood G_θ u₀ x gObs σ θ := by
  have hZ := bdonMarginalEvidence_pos G_θ u₀ x gObs hσ prior hmeas
  rw [bdonPosteriorRN_apply, mul_right_comm, inv_mul_cancel₀ hZ.ne', one_mul]

/-- Bayes' rule likelihood-ratio proportionality: the ratio of normalized posterior densities
at `θ₁, θ₂` equals the data likelihood ratio. -/
theorem bdonPosteriorRN_div_bdonPosteriorRN {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    (θ₁ θ₂ : Θ) :
    bdonPosteriorRN G_θ u₀ x gObs σ prior θ₁ / bdonPosteriorRN G_θ u₀ x gObs σ prior θ₂ =
      bdonDatasetLikelihood G_θ u₀ x gObs σ θ₁ / bdonDatasetLikelihood G_θ u₀ x gObs σ θ₂ := by
  have hZ := bdonMarginalEvidence_pos G_θ u₀ x gObs hσ prior hmeas
  rw [bdonPosteriorRN_apply, bdonPosteriorRN_apply, mul_div_mul_left _ _ (inv_ne_zero hZ.ne')]

/-- Density-level Bayes' rule: when `prior` has nonnegative measurable density `π₀` with respect to
a reference measure `ν`, `bdonPosteriorMeasure` has density `Z⁻¹ * (p(D | θ) * π₀ θ)` wrt `ν`. -/
theorem bdonPosteriorMeasure_withDensity_prior {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (ν : Measure Θ) {π₀ : Θ → ℝ}
    (hπ_meas : Measurable π₀) (hπ_nn : ∀ θ, 0 ≤ π₀ θ)
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j))) :
    let prior := ν.withDensity (fun θ ↦ ENNReal.ofReal (π₀ θ))
    bdonPosteriorMeasure G_θ u₀ x gObs σ prior =
      ν.withDensity (fun θ ↦ ENNReal.ofReal ((bdonMarginalEvidence G_θ u₀ x gObs σ prior)⁻¹ *
        (bdonDatasetLikelihood G_θ u₀ x gObs σ θ * π₀ θ))) := by
  intro prior
  rw [bdonPosteriorMeasure_def,
    ← withDensity_mul ν (Measurable.ennreal_ofReal hπ_meas)
      (Measurable.ennreal_ofReal (measurable_bdonPosteriorRN gObs σ prior hmeas))]
  refine withDensity_congr_ae (ae_of_all _ fun θ ↦ ?_)
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hπ_nn θ), bdonPosteriorRN_apply]
  congr 1; ring

/-- Vector-valued change-of-expectation formula under `bdonPosteriorMeasure`. -/
theorem integral_bdonPosteriorMeasure {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ)
    (prior : Measure Θ) (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j))) (h : Θ → E) :
    ∫ θ, h θ ∂(bdonPosteriorMeasure G_θ u₀ x gObs σ prior) =
      (bdonMarginalEvidence G_θ u₀ x gObs σ prior)⁻¹ •
        ∫ θ, bdonDatasetLikelihood G_θ u₀ x gObs σ θ • h θ ∂prior := by
  have hf_meas : Measurable (fun θ ↦ ENNReal.ofReal (bdonPosteriorRN G_θ u₀ x gObs σ prior θ)) :=
    Measurable.ennreal_ofReal (measurable_bdonPosteriorRN gObs σ prior hmeas)
  rw [bdonPosteriorMeasure_def, integral_withDensity_eq_integral_toReal_smul hf_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (bdonPosteriorRN_nonneg G_θ u₀ x gObs σ prior _),
    bdonPosteriorRN_apply, mul_smul]
  rw [integral_smul]

/-- Scalar change-of-expectation formula under `bdonPosteriorMeasure`:
$\int_\Theta h(\theta)\, dp(\theta \mid \mathcal{D}) = Z(\mathcal{D})^{-1} \int_\Theta h(\theta)
p(\mathcal{D} \mid \theta)\, d\pi(\theta)$. -/
theorem integral_bdonPosteriorMeasure_real {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ)
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j))) (h : Θ → ℝ) :
    ∫ θ, h θ ∂(bdonPosteriorMeasure G_θ u₀ x gObs σ prior) =
      (bdonMarginalEvidence G_θ u₀ x gObs σ prior)⁻¹ *
        ∫ θ, h θ * bdonDatasetLikelihood G_θ u₀ x gObs σ θ ∂prior := by
  rw [integral_bdonPosteriorMeasure G_θ u₀ x gObs σ prior hmeas h, smul_eq_mul]
  congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- Every real observable integrable under `prior` remains integrable under `bdonPosteriorMeasure`
when `0 < σ`. -/
theorem integrable_bdonPosteriorMeasure_of_integrable_prior {N : ℕ} {G_θ : Θ → U → X → ℝ}
    {u₀ : Fin N → U} {x : Fin N → X} {gObs : Fin N → ℝ} {σ : ℝ} (hσ : 0 < σ) {prior : Measure Θ}
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {g : Θ → ℝ} (hg : Integrable g prior) :
    Integrable g (bdonPosteriorMeasure G_θ u₀ x gObs σ prior) := by
  have hf_meas : Measurable (fun θ ↦ ENNReal.ofReal (bdonPosteriorRN G_θ u₀ x gObs σ prior θ)) :=
    Measurable.ennreal_ofReal (measurable_bdonPosteriorRN gObs σ prior hmeas)
  rw [bdonPosteriorMeasure_def,
    integrable_withDensity_iff hf_meas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let C : ℝ := (bdonMarginalEvidence G_θ u₀ x gObs σ prior)⁻¹ *
    ((Real.sqrt (2 * Real.pi) * σ)⁻¹) ^ N
  refine (hg.norm.const_mul C).mono'
    (hg.aestronglyMeasurable.mul hf_meas.ennreal_toReal.aestronglyMeasurable) ?_
  filter_upwards with θ
  rw [ENNReal.toReal_ofReal (bdonPosteriorRN_nonneg G_θ u₀ x gObs σ prior θ), norm_mul,
    Real.norm_of_nonneg (bdonPosteriorRN_nonneg G_θ u₀ x gObs σ prior θ), mul_comm]
  exact mul_le_mul_of_nonneg_right (bdonPosteriorRN_le G_θ u₀ x gObs hσ prior θ) (norm_nonneg _)

/-- Every measurable square-integrable real observable under `prior` remains square-integrable
under `bdonPosteriorMeasure` when `0 < σ`. -/
theorem memLp_two_bdonPosteriorMeasure_of_memLp_prior {N : ℕ} {G_θ : Θ → U → X → ℝ}
    {u₀ : Fin N → U} {x : Fin N → X} {gObs : Fin N → ℝ} {σ : ℝ} (hσ : 0 < σ) {prior : Measure Θ}
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {g : Θ → ℝ} (hg_meas : Measurable g) (hg : MemLp g 2 prior) :
    MemLp g 2 (bdonPosteriorMeasure G_θ u₀ x gObs σ prior) :=
  (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr
    (integrable_bdonPosteriorMeasure_of_integrable_prior hσ hmeas
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg))

end BayesianPosterior

/-! ### 3. Posterior Predictive Distribution and Aleatoric–Epistemic Variance Decomposition -/

section PosteriorPredictive

variable {Θ U X : Type*} [MeasurableSpace Θ]

/-- Posterior predictive density
$p(y \mid (u_{\mathrm{new}}, x_{\mathrm{new}}), \mathcal{D}) = \int_\Theta
\mathcal{N}(y \mid G_\theta(u_{\mathrm{new}})(x_{\mathrm{new}}), \sigma^2)\,
dp(\theta \mid \mathcal{D})$. -/
noncomputable def bdonPredictiveDensity {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (u_new : U) (x_new : X)
    (y : ℝ) : ℝ :=
  ∫ θ, bdonDatumLikelihood G_θ u_new x_new y σ θ ∂(bdonPosteriorMeasure G_θ u₀ x gObs σ prior)
/-- Definitional unfolding of `bdonPredictiveDensity`. -/
theorem bdonPredictiveDensity_def {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (u_new : U) (x_new : X) :
    bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new =
      fun y ↦ ∫ θ, bdonDatumLikelihood G_θ u_new x_new y σ θ
        ∂(bdonPosteriorMeasure G_θ u₀ x gObs σ prior) := rfl
/-- Pointwise evaluation of `bdonPredictiveDensity`. -/
@[simp, grind =]
theorem bdonPredictiveDensity_apply {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (u_new : U) (x_new : X) (y : ℝ) :
    bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new y =
      ∫ θ, bdonDatumLikelihood G_θ u_new x_new y σ θ
        ∂(bdonPosteriorMeasure G_θ u₀ x gObs σ prior) := rfl

/-- Posterior predictive probability measure on `ℝ` at query `(u_new, x_new)`, defined as the
Giry-monad Gaussian mixture over `bdonPosteriorMeasure`. -/
noncomputable def bdonPredictiveMeasure {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (u_new : U) (x_new : X) :
    Measure ℝ :=
  (bdonPosteriorMeasure G_θ u₀ x gObs σ prior).bind
    (fun θ ↦ gaussianReal (G_θ θ u_new x_new) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0))
/-- Definitional unfolding of `bdonPredictiveMeasure`. -/
theorem bdonPredictiveMeasure_def {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (u_new : U) (x_new : X) :
    bdonPredictiveMeasure G_θ u₀ x gObs σ prior u_new x_new =
      (bdonPosteriorMeasure G_θ u₀ x gObs σ prior).bind
        (fun θ ↦ gaussianReal (G_θ θ u_new x_new) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) := rfl

/-- Posterior predictive mean $\mu_{\mathrm{pred}} = \int_\Theta G_\theta(u_{\mathrm{new}})
(x_{\mathrm{new}})\, dp(\theta \mid \mathcal{D})$. -/
noncomputable def bdonPosteriorPredMean {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (u_new : U) (x_new : X) : ℝ :=
  ∫ θ, G_θ θ u_new x_new ∂(bdonPosteriorMeasure G_θ u₀ x gObs σ prior)
/-- Definitional unfolding of `bdonPosteriorPredMean`. -/
theorem bdonPosteriorPredMean_def {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (u_new : U) (x_new : X) :
    bdonPosteriorPredMean G_θ u₀ x gObs σ prior u_new x_new =
      ∫ θ, G_θ θ u_new x_new ∂(bdonPosteriorMeasure G_θ u₀ x gObs σ prior) := rfl

/-- Posterior epistemic parameter variance
$\int_\Theta (G_\theta(u_{\mathrm{new}})(x_{\mathrm{new}}) - \mu_{\mathrm{pred}})^2\,
dp(\theta \mid \mathcal{D})$. -/
noncomputable def bdonPosteriorEpistemicVar {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (u_new : U) (x_new : X) : ℝ :=
  ∫ θ, (G_θ θ u_new x_new - bdonPosteriorPredMean G_θ u₀ x gObs σ prior u_new x_new) ^ 2
    ∂(bdonPosteriorMeasure G_θ u₀ x gObs σ prior)
/-- Definitional unfolding of `bdonPosteriorEpistemicVar`. -/
theorem bdonPosteriorEpistemicVar_def {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (u_new : U) (x_new : X) :
    bdonPosteriorEpistemicVar G_θ u₀ x gObs σ prior u_new x_new =
      ∫ θ, (G_θ θ u_new x_new - bdonPosteriorPredMean G_θ u₀ x gObs σ prior u_new x_new) ^ 2
        ∂(bdonPosteriorMeasure G_θ u₀ x gObs σ prior) := rfl

/-- Nonnegativity of `bdonPosteriorEpistemicVar`. -/
theorem bdonPosteriorEpistemicVar_nonneg {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (u_new : U) (x_new : X) :
    0 ≤ bdonPosteriorEpistemicVar G_θ u₀ x gObs σ prior u_new x_new :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Bridge identifying `bdonPosteriorEpistemicVar` with `ProbabilityTheory.variance` under
`bdonPosteriorMeasure`. -/
theorem bdonPosteriorEpistemicVar_eq_variance {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) {u_new : U} {x_new : X}
    (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new)) :
    bdonPosteriorEpistemicVar G_θ u₀ x gObs σ prior u_new x_new =
      Var[fun θ ↦ G_θ θ u_new x_new; bdonPosteriorMeasure G_θ u₀ x gObs σ prior] := by
  rw [variance_eq_integral hmeas_new.aemeasurable, bdonPosteriorEpistemicVar_def,
    bdonPosteriorPredMean_def]

/-- Nonnegativity of `bdonPredictiveDensity`. -/
theorem bdonPredictiveDensity_nonneg {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (prior : Measure Θ) (u_new : U) (x_new : X) (y : ℝ) :
    0 ≤ bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new y :=
  integral_nonneg fun _ ↦ bdonDatumLikelihood_nonneg _ _ _ _ _ _

/-- Uniform peak bound on `bdonPredictiveDensity` when `0 < σ` and `prior` is a probability
measure. -/
theorem bdonPredictiveDensity_le {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ) [IsProbabilityMeasure prior]
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new)) (y : ℝ) :
    bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new y ≤
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by
  let post := bdonPosteriorMeasure G_θ u₀ x gObs σ prior
  have hpost : IsProbabilityMeasure post :=
    isProbabilityMeasure_bdonPosteriorMeasure G_θ u₀ x gObs hσ prior hmeas
  calc bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new y
      ≤ ∫ _, (Real.sqrt (2 * Real.pi) * σ)⁻¹ ∂post :=
        integral_mono (integrable_bdonDatumLikelihood y hσ post hmeas_new)
          (integrable_const _) (bdonDatumLikelihood_le G_θ u_new x_new y hσ)
    _ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by simp

/-- Strict positivity of `bdonPredictiveDensity` everywhere on `ℝ` when `0 < σ`. -/
theorem bdonPredictiveDensity_pos {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ) [IsProbabilityMeasure prior]
    (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new)) (y : ℝ) :
    0 < bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new y := by
  let post := bdonPosteriorMeasure G_θ u₀ x gObs σ prior
  have hpost : IsProbabilityMeasure post :=
    isProbabilityMeasure_bdonPosteriorMeasure G_θ u₀ x gObs hσ prior hmeas
  rw [bdonPredictiveDensity_apply]
  have hnn : 0 ≤ᵐ[post] bdonDatumLikelihood G_θ u_new x_new y σ :=
    ae_of_all _ (bdonDatumLikelihood_nonneg G_θ u_new x_new y σ)
  refine (integral_pos_iff_support_of_nonneg_ae hnn
    (integrable_bdonDatumLikelihood y hσ post hmeas_new)).mpr ?_
  have hsupp : Function.support (bdonDatumLikelihood G_θ u_new x_new y σ) = Set.univ := by
    ext θ; simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (bdonDatumLikelihood_pos G_θ u_new x_new y hσ θ).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

private lemma measurable_predictiveKernel {G_θ : Θ → U → X → ℝ} {u_new : U} {x_new : X} (σ : ℝ)
    (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new)) :
    Measurable (fun θ ↦ gaussianReal (G_θ θ u_new x_new) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) := by
  have h : (fun θ ↦ gaussianReal (G_θ θ u_new x_new) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) =
      fun θ ↦ gaussianReal.uncurry (G_θ θ u_new x_new, (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) := rfl
  rw [h]; exact measurable_gaussianReal.comp (hmeas_new.prodMk measurable_const)

/-- `bdonPredictiveMeasure` is a genuine probability measure on `ℝ` when `0 < σ`. -/
theorem isProbabilityMeasure_bdonPredictiveMeasure {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new)) :
    IsProbabilityMeasure (bdonPredictiveMeasure G_θ u₀ x gObs σ prior u_new x_new) := by
  have hpost : IsProbabilityMeasure (bdonPosteriorMeasure G_θ u₀ x gObs σ prior) :=
    isProbabilityMeasure_bdonPosteriorMeasure G_θ u₀ x gObs hσ prior hmeas
  exact isProbabilityMeasure_bind (measurable_predictiveKernel σ hmeas_new).aemeasurable
    (ae_of_all _ fun θ ↦ instProbGaussian (G_θ θ u_new x_new) ⟨σ ^ 2, sq_nonneg σ⟩)

/-- Exact coincidence of the Giry-monad Gaussian mixture `bdonPredictiveMeasure` and the Lebesgue
measure weighted by `bdonPredictiveDensity` (`volume.withDensity ...`) when `0 < σ`. -/
theorem bdonPredictiveMeasure_eq_withDensity {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new)) :
    bdonPredictiveMeasure G_θ u₀ x gObs σ prior u_new x_new =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal (bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new y)) := by
  let post := bdonPosteriorMeasure G_θ u₀ x gObs σ prior
  have hpost : IsProbabilityMeasure post :=
    isProbabilityMeasure_bdonPosteriorMeasure G_θ u₀ x gObs hσ prior hmeas
  let f : Θ → ℝ → ℝ≥0∞ := fun θ y ↦ ENNReal.ofReal (bdonDatumLikelihood G_θ u_new x_new y σ θ)
  have hf_meas : Measurable f.uncurry :=
    Measurable.ennreal_ofReal (measurable_uncurry_bdonDatumLikelihood σ hmeas_new)
  have hker : (fun θ ↦ gaussianReal (G_θ θ u_new x_new) (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) =
      fun θ ↦ volume.withDensity (f θ) := by
    ext θ : 1; exact gaussianReal_of_var_ne_zero (G_θ θ u_new x_new) (noiseVar_ne_zero hσ)
  rw [bdonPredictiveMeasure_def, hker, Measure.bind_withDensity post volume hf_meas]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [f]
  rw [bdonPredictiveDensity_apply,
    ofReal_integral_eq_lintegral_ofReal (integrable_bdonDatumLikelihood y hσ post hmeas_new)
      (ae_of_all _ (bdonDatumLikelihood_nonneg G_θ u_new x_new y σ))]

/-- Borelian measurability of `y ↦ bdonPredictiveDensity ... y` when `0 < σ`. -/
theorem measurable_bdonPredictiveDensity {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new)) :
    Measurable (bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new) := by
  let post := bdonPosteriorMeasure G_θ u₀ x gObs σ prior
  have hpost : IsProbabilityMeasure post :=
    isProbabilityMeasure_bdonPosteriorMeasure G_θ u₀ x gObs hσ prior hmeas
  let f : Θ → ℝ → ℝ≥0∞ := fun θ y ↦ ENNReal.ofReal (bdonDatumLikelihood G_θ u_new x_new y σ θ)
  have hf_meas : Measurable f.uncurry :=
    Measurable.ennreal_ofReal (measurable_uncurry_bdonDatumLikelihood σ hmeas_new)
  have heq : bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new =
      fun y ↦ (∫⁻ θ, f θ y ∂post).toReal := by
    ext y
    have hl := ofReal_integral_eq_lintegral_ofReal
      (integrable_bdonDatumLikelihood y hσ post hmeas_new)
      (ae_of_all post (bdonDatumLikelihood_nonneg G_θ u_new x_new y σ))
    dsimp only [f]; rw [← hl, bdonPredictiveDensity_apply]
    exact (ENNReal.toReal_ofReal
      (bdonPredictiveDensity_nonneg G_θ u₀ x gObs σ prior u_new x_new y)).symm
  rw [heq]; exact hf_meas.lintegral_prod_left.ennreal_toReal

/-- Lebesgue integrability of `bdonPredictiveDensity` over `ℝ` when `0 < σ`. -/
theorem integrable_bdonPredictiveDensity {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new)) :
    Integrable (bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new) volume := by
  have hprob := isProbabilityMeasure_bdonPredictiveMeasure G_θ u₀ x gObs hσ prior hmeas hmeas_new
  refine ⟨(measurable_bdonPredictiveDensity G_θ u₀ x gObs hσ prior hmeas
    hmeas_new).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [Real.eNorm_eq_ofReal (bdonPredictiveDensity_nonneg G_θ u₀ x gObs σ prior u_new x_new _)]
  have huniv := hprob.measure_univ
  rw [bdonPredictiveMeasure_eq_withDensity G_θ u₀ x gObs hσ prior hmeas hmeas_new,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  rw [huniv]; exact ENNReal.one_lt_top

/-- Tonelli/Fubini Lebesgue normalization of `bdonPredictiveDensity` over `ℝ`:
$\int_{\mathbb{R}} p(y \mid (u_{\mathrm{new}}, x_{\mathrm{new}}), \mathcal{D})\, dy = 1$. -/
theorem integral_bdonPredictiveDensity_eq_one {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new)) :
    ∫ y : ℝ, bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new y = 1 := by
  have hprob := isProbabilityMeasure_bdonPredictiveMeasure G_θ u₀ x gObs hσ prior hmeas hmeas_new
  have hint := integrable_bdonPredictiveDensity G_θ u₀ x gObs hσ prior hmeas hmeas_new
  have hnn : 0 ≤ᵐ[volume] bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new :=
    ae_of_all _ (bdonPredictiveDensity_nonneg G_θ u₀ x gObs σ prior u_new x_new)
  have huniv := hprob.measure_univ
  rw [bdonPredictiveMeasure_eq_withDensity G_θ u₀ x gObs hσ prior hmeas hmeas_new,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← ENNReal.ofReal_one] at huniv
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg
    (bdonPredictiveDensity_nonneg G_θ u₀ x gObs σ prior u_new x_new)) zero_le_one).mp huniv

/-- Square-integrability of `id` under `bdonPredictiveMeasure` when `θ ↦ G_θ θ u_new x_new`
belongs to $L^2(\mathrm{bdonPosteriorMeasure})$. -/
theorem memLp_two_id_bdonPredictiveMeasure {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new))
    (hL2 : MemLp (fun θ ↦ G_θ θ u_new x_new) 2 (bdonPosteriorMeasure G_θ u₀ x gObs σ prior)) :
    MemLp (id : ℝ → ℝ) 2 (bdonPredictiveMeasure G_θ u₀ x gObs σ prior u_new x_new) := by
  let post := bdonPosteriorMeasure G_θ u₀ x gObs σ prior
  have hpost : IsProbabilityMeasure post :=
    isProbabilityMeasure_bdonPosteriorMeasure G_θ u₀ x gObs hσ prior hmeas
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let K : Θ → Measure ℝ := fun θ ↦ gaussianReal (G_θ θ u_new x_new) v
  have hK : Measurable K := measurable_predictiveKernel σ hmeas_new
  rw [bdonPredictiveMeasure_def, Measure.memLp_two_bind_iff hK measurable_id.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun θ ↦ memLp_id_gaussianReal (μ := G_θ θ u_new x_new) (v := v) 2, ?_⟩
  have hsecond : (fun θ : Θ ↦ ∫ y : ℝ, ‖(id : ℝ → ℝ) y‖ ^ 2 ∂K θ) =
      fun θ ↦ σ ^ 2 + (G_θ θ u_new x_new) ^ 2 := by
    ext θ
    have hprobK : IsProbabilityMeasure (K θ) := instProbGaussian (G_θ θ u_new x_new) v
    have hvar := variance_eq_sub (μ := K θ) (X := (id : ℝ → ℝ))
      (memLp_id_gaussianReal (μ := G_θ θ u_new x_new) (v := v) 2)
    rw [variance_id_gaussianReal' (G_θ θ u_new x_new) v] at hvar
    simp only [Pi.pow_apply, id_eq] at hvar
    rw [integral_id_gaussianReal' (G_θ θ u_new x_new) v] at hvar
    simp only [id_eq, Real.norm_eq_abs, sq_abs]
    change ∫ y : ℝ, y ^ 2 ∂K θ = (v : ℝ) + G_θ θ u_new x_new ^ 2; linarith
  rw [hsecond]
  exact (integrable_const (σ ^ 2)).add
    ((memLp_two_iff_integrable_sq hL2.aestronglyMeasurable).mp hL2)

/-- **Law of total expectation** (measure form): the expectation of `bdonPredictiveMeasure` equals
`bdonPosteriorPredMean`. -/
theorem integral_id_bdonPredictiveMeasure {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new))
    (hL2 : MemLp (fun θ ↦ G_θ θ u_new x_new) 2 (bdonPosteriorMeasure G_θ u₀ x gObs σ prior)) :
    ∫ y, y ∂(bdonPredictiveMeasure G_θ u₀ x gObs σ prior u_new x_new) =
      bdonPosteriorPredMean G_θ u₀ x gObs σ prior u_new x_new := by
  have hprob := isProbabilityMeasure_bdonPredictiveMeasure G_θ u₀ x gObs hσ prior hmeas hmeas_new
  have hid := (memLp_two_id_bdonPredictiveMeasure G_θ u₀ x gObs hσ prior hmeas hmeas_new
    hL2).integrable one_le_two
  rw [bdonPredictiveMeasure_def] at hid ⊢
  change ∫ y, id y ∂_ = _
  rw [Measure.integral_bind (measurable_predictiveKernel σ hmeas_new).aemeasurable hid,
    bdonPosteriorPredMean_def]
  exact integral_congr_ae (ae_of_all _ fun θ ↦
    integral_id_gaussianReal' (G_θ θ u_new x_new) ⟨σ ^ 2, sq_nonneg σ⟩)

/-- **Law of total expectation** (Lebesgue density form):
$\int_{\mathbb{R}} y\, p(y \mid (u_{\mathrm{new}}, x_{\mathrm{new}}), \mathcal{D})\, dy =
\int_\Theta G_\theta(u_{\mathrm{new}})(x_{\mathrm{new}})\, dp(\theta \mid \mathcal{D})$. -/
theorem integral_mul_bdonPredictiveDensity {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new))
    (hL2 : MemLp (fun θ ↦ G_θ θ u_new x_new) 2 (bdonPosteriorMeasure G_θ u₀ x gObs σ prior)) :
    ∫ y : ℝ, y * bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new y =
      bdonPosteriorPredMean G_θ u₀ x gObs σ prior u_new x_new := by
  rw [← integral_id_bdonPredictiveMeasure G_θ u₀ x gObs hσ prior hmeas hmeas_new hL2,
    bdonPredictiveMeasure_eq_withDensity G_θ u₀ x gObs hσ prior hmeas hmeas_new,
    integral_withDensity_eq_integral_toReal_smul (Measurable.ennreal_ofReal
      (measurable_bdonPredictiveDensity G_θ u₀ x gObs hσ prior hmeas hmeas_new))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (bdonPredictiveDensity_nonneg G_θ u₀ x gObs σ prior u_new x_new y),
    smul_eq_mul, mul_comm]

/-- **Law of total variance / aleatoric–epistemic decomposition** (measure form):
$\mathrm{Var}[Y \mid (u_{\mathrm{new}}, x_{\mathrm{new}}), \mathcal{D}] = \sigma^2 +
\mathrm{bdonPosteriorEpistemicVar}$. -/
theorem variance_id_bdonPredictiveMeasure {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new))
    (hL2 : MemLp (fun θ ↦ G_θ θ u_new x_new) 2 (bdonPosteriorMeasure G_θ u₀ x gObs σ prior)) :
    Var[id; bdonPredictiveMeasure G_θ u₀ x gObs σ prior u_new x_new] =
      σ ^ 2 + bdonPosteriorEpistemicVar G_θ u₀ x gObs σ prior u_new x_new := by
  let post := bdonPosteriorMeasure G_θ u₀ x gObs σ prior
  have hpost : IsProbabilityMeasure post :=
    isProbabilityMeasure_bdonPosteriorMeasure G_θ u₀ x gObs hσ prior hmeas
  have hid := memLp_two_id_bdonPredictiveMeasure G_θ u₀ x gObs hσ prior hmeas hmeas_new hL2
  rw [bdonPredictiveMeasure_def] at hid ⊢
  rw [TauCeti.Probability.variance_bind (measurable_predictiveKernel σ hmeas_new)
    (ae_of_all _ fun θ ↦ instProbGaussian (G_θ θ u_new x_new) ⟨σ ^ 2, sq_nonneg σ⟩) hid]
  have h1 : (∫ θ, Var[id; gaussianReal (G_θ θ u_new x_new) ⟨σ ^ 2, sq_nonneg σ⟩] ∂post) =
      σ ^ 2 := by
    have heq : (fun θ ↦ Var[id; gaussianReal (G_θ θ u_new x_new) ⟨σ ^ 2, sq_nonneg σ⟩]) =
        fun _ ↦ σ ^ 2 :=
      funext fun θ ↦ variance_id_gaussianReal' (G_θ θ u_new x_new) ⟨σ ^ 2, sq_nonneg σ⟩
    rw [heq, integral_const, probReal_univ, one_smul]
  have h2 : (fun θ ↦ ∫ y, id y ∂gaussianReal (G_θ θ u_new x_new) ⟨σ ^ 2, sq_nonneg σ⟩) =
      fun θ ↦ G_θ θ u_new x_new :=
    funext fun θ ↦ integral_id_gaussianReal' (G_θ θ u_new x_new) ⟨σ ^ 2, sq_nonneg σ⟩
  rw [h1, h2, bdonPosteriorEpistemicVar_eq_variance G_θ u₀ x gObs σ prior hmeas_new]

/-- **Law of total variance / aleatoric–epistemic decomposition** (Lebesgue density second central
moment form):
$\int_{\mathbb{R}} (y - \mu_{\mathrm{pred}})^2
p(y \mid (u_{\mathrm{new}}, x_{\mathrm{new}}), \mathcal{D})\, dy =
\sigma^2 + \int_\Theta (G_\theta(u_{\mathrm{new}})(x_{\mathrm{new}}) - \mu_{\mathrm{pred}})^2\,
dp(\theta \mid \mathcal{D})$. -/
theorem integral_sub_sq_mul_bdonPredictiveDensity {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new))
    (hL2 : MemLp (fun θ ↦ G_θ θ u_new x_new) 2 (bdonPosteriorMeasure G_θ u₀ x gObs σ prior)) :
    ∫ y : ℝ, (y - bdonPosteriorPredMean G_θ u₀ x gObs σ prior u_new x_new) ^ 2 *
        bdonPredictiveDensity G_θ u₀ x gObs σ prior u_new x_new y =
      σ ^ 2 + bdonPosteriorEpistemicVar G_θ u₀ x gObs σ prior u_new x_new := by
  rw [← variance_id_bdonPredictiveMeasure G_θ u₀ x gObs hσ prior hmeas hmeas_new hL2]
  have hvar : Var[id; bdonPredictiveMeasure G_θ u₀ x gObs σ prior u_new x_new] =
      ∫ y, (y - bdonPosteriorPredMean G_θ u₀ x gObs σ prior u_new x_new) ^ 2
        ∂(bdonPredictiveMeasure G_θ u₀ x gObs σ prior u_new x_new) := by
    rw [variance_eq_integral (X := id) measurable_id.aemeasurable]
    simp only [id_eq, integral_id_bdonPredictiveMeasure G_θ u₀ x gObs hσ prior hmeas hmeas_new hL2]
  rw [hvar, bdonPredictiveMeasure_eq_withDensity G_θ u₀ x gObs hσ prior hmeas hmeas_new,
    integral_withDensity_eq_integral_toReal_smul (Measurable.ennreal_ofReal
      (measurable_bdonPredictiveDensity G_θ u₀ x gObs hσ prior hmeas hmeas_new))
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (bdonPredictiveDensity_nonneg G_θ u₀ x gObs σ prior u_new x_new y),
    smul_eq_mul, mul_comm]

/-- Posterior predictive variance always dominates the observation noise variance $\sigma^2$. -/
theorem noise_sq_le_variance_bdonPredictiveMeasure {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U)
    (x : Fin N → X) (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) (prior : Measure Θ)
    [IsProbabilityMeasure prior] (hmeas : ∀ j : Fin N, Measurable (fun θ ↦ G_θ θ (u₀ j) (x j)))
    {u_new : U} {x_new : X} (hmeas_new : Measurable (fun θ ↦ G_θ θ u_new x_new))
    (hL2 : MemLp (fun θ ↦ G_θ θ u_new x_new) 2 (bdonPosteriorMeasure G_θ u₀ x gObs σ prior)) :
    σ ^ 2 ≤ Var[id; bdonPredictiveMeasure G_θ u₀ x gObs σ prior u_new x_new] := by
  rw [variance_id_bdonPredictiveMeasure G_θ u₀ x gObs hσ prior hmeas hmeas_new hL2]
  linarith [bdonPosteriorEpistemicVar_nonneg G_θ u₀ x gObs σ prior u_new x_new]

end PosteriorPredictive

/-! ### 4. $M$-Ensemble Empirical Estimators, Jensen MSE Reduction, and Replica Exchange -/

section EnsembleAndReplicaExchange

variable {Θ U X : Type*}

/-- Pointwise $M$-ensemble empirical mean prediction
$\bar{\mu}(u_0)(x) = M^{-1} \sum_{k=1}^M G_{\theta_k}(u_0)(x)$. -/
noncomputable def bdonEnsembleMean {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) : ℝ := (M : ℝ)⁻¹ * ∑ k : Fin M, G_θ (θEns k) u₀ x
/-- Definitional unfolding of `bdonEnsembleMean`. -/
theorem bdonEnsembleMean_def {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ) (u₀ : U) (x : X) :
    bdonEnsembleMean G_θ θEns u₀ x = (M : ℝ)⁻¹ * ∑ k : Fin M, G_θ (θEns k) u₀ x := rfl

/-- Pointwise $M$-ensemble empirical epistemic variance
$\bar{\sigma}_e^2(u_0)(x) = M^{-1} \sum_{k=1}^M (G_{\theta_k}(u_0)(x) - \bar{\mu}(u_0)(x))^2$. -/
noncomputable def bdonEnsembleEpistemicVar {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) : ℝ :=
  (M : ℝ)⁻¹ * ∑ k : Fin M, (G_θ (θEns k) u₀ x - bdonEnsembleMean G_θ θEns u₀ x) ^ 2
/-- Definitional unfolding of `bdonEnsembleEpistemicVar`. -/
theorem bdonEnsembleEpistemicVar_def {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) : bdonEnsembleEpistemicVar G_θ θEns u₀ x =
      (M : ℝ)⁻¹ * ∑ k : Fin M, (G_θ (θEns k) u₀ x - bdonEnsembleMean G_θ θEns u₀ x) ^ 2 := rfl

/-- Pointwise $M$-ensemble empirical epistemic standard deviation
$\bar{\sigma}_e(u_0)(x) = \sqrt{\bar{\sigma}_e^2(u_0)(x)}$. -/
noncomputable def bdonEnsembleEpistemicStd {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) : ℝ := Real.sqrt (bdonEnsembleEpistemicVar G_θ θEns u₀ x)
/-- Definitional unfolding of `bdonEnsembleEpistemicStd`. -/
theorem bdonEnsembleEpistemicStd_def {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) :
    bdonEnsembleEpistemicStd G_θ θEns u₀ x = Real.sqrt (bdonEnsembleEpistemicVar G_θ θEns u₀ x) :=
  rfl

/-- Test-mesh $M$-ensemble empirical mean profile `i ↦ bdonEnsembleMean G_θ θEns u₀ (X_test i)`. -/
noncomputable def bdonMeshEnsembleMean {M : ℕ} {ι : Type*} (G_θ : Θ → U → X → ℝ)
    (θEns : Fin M → Θ) (u₀ : U) (X_test : ι → X) : ι → ℝ :=
  fun i ↦ bdonEnsembleMean G_θ θEns u₀ (X_test i)
/-- Definitional unfolding of `bdonMeshEnsembleMean`. -/
theorem bdonMeshEnsembleMean_def {M : ℕ} {ι : Type*} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (X_test : ι → X) :
    bdonMeshEnsembleMean G_θ θEns u₀ X_test = fun i ↦ bdonEnsembleMean G_θ θEns u₀ (X_test i) := rfl
/-- Pointwise evaluation of `bdonMeshEnsembleMean`. -/
@[simp, grind =]
theorem bdonMeshEnsembleMean_apply {M : ℕ} {ι : Type*} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (X_test : ι → X) (i : ι) :
    bdonMeshEnsembleMean G_θ θEns u₀ X_test i = bdonEnsembleMean G_θ θEns u₀ (X_test i) := rfl

/-- Vector-space average representation of `bdonMeshEnsembleMean`. -/
theorem bdonMeshEnsembleMean_eq_smul_sum {M : ℕ} {ι : Type*} (G_θ : Θ → U → X → ℝ)
    (θEns : Fin M → Θ) (u₀ : U) (X_test : ι → X) :
    bdonMeshEnsembleMean G_θ θEns u₀ X_test =
      (M : ℝ)⁻¹ • ∑ k : Fin M, (fun i ↦ G_θ (θEns k) u₀ (X_test i)) := by
  ext i; simp [bdonMeshEnsembleMean_apply, bdonEnsembleMean_def]

/-- Test-mesh $M$-ensemble empirical epistemic variance profile. -/
noncomputable def bdonMeshEnsembleEpistemicVar {M : ℕ} {ι : Type*} (G_θ : Θ → U → X → ℝ)
    (θEns : Fin M → Θ) (u₀ : U) (X_test : ι → X) : ι → ℝ :=
  fun i ↦ bdonEnsembleEpistemicVar G_θ θEns u₀ (X_test i)
/-- Definitional unfolding of `bdonMeshEnsembleEpistemicVar`. -/
theorem bdonMeshEnsembleEpistemicVar_def {M : ℕ} {ι : Type*} (G_θ : Θ → U → X → ℝ)
    (θEns : Fin M → Θ) (u₀ : U) (X_test : ι → X) :
    bdonMeshEnsembleEpistemicVar G_θ θEns u₀ X_test =
      fun i ↦ bdonEnsembleEpistemicVar G_θ θEns u₀ (X_test i) := rfl
/-- Pointwise evaluation of `bdonMeshEnsembleEpistemicVar`. -/
@[simp, grind =]
theorem bdonMeshEnsembleEpistemicVar_apply {M : ℕ} {ι : Type*} (G_θ : Θ → U → X → ℝ)
    (θEns : Fin M → Θ) (u₀ : U) (X_test : ι → X) (i : ι) :
    bdonMeshEnsembleEpistemicVar G_θ θEns u₀ X_test i =
      bdonEnsembleEpistemicVar G_θ θEns u₀ (X_test i) := rfl

/-- Nonnegativity of `bdonEnsembleEpistemicVar`. -/
theorem bdonEnsembleEpistemicVar_nonneg {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) : 0 ≤ bdonEnsembleEpistemicVar G_θ θEns u₀ x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Fitted parametric scalar Gaussian distribution
$\mathcal{N}(\bar{\mu}(u_0)(x), \bar{\sigma}_e^2(u_0)(x))$ constructed from the $M$-ensemble. -/
noncomputable def bdonFittedGaussian {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) : Measure ℝ :=
  gaussianReal (bdonEnsembleMean G_θ θEns u₀ x)
    (⟨bdonEnsembleEpistemicVar G_θ θEns u₀ x, bdonEnsembleEpistemicVar_nonneg G_θ θEns u₀ x⟩ : ℝ≥0)
/-- Definitional unfolding of `bdonFittedGaussian`. -/
theorem bdonFittedGaussian_def {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ) (u₀ : U) (x : X) :
    bdonFittedGaussian G_θ θEns u₀ x = gaussianReal (bdonEnsembleMean G_θ θEns u₀ x)
      (⟨bdonEnsembleEpistemicVar G_θ θEns u₀ x,
        bdonEnsembleEpistemicVar_nonneg G_θ θEns u₀ x⟩ : ℝ≥0) := rfl

/-- Fitted product Gaussian distribution over a finite test mesh `X_test : ι → X`. -/
noncomputable def bdonMeshFittedGaussian {M : ℕ} {ι : Type*} [Fintype ι] (G_θ : Θ → U → X → ℝ)
    (θEns : Fin M → Θ) (u₀ : U) (X_test : ι → X) : Measure (ι → ℝ) :=
  Measure.pi (fun i : ι ↦ bdonFittedGaussian G_θ θEns u₀ (X_test i))
/-- Definitional unfolding of `bdonMeshFittedGaussian`. -/
theorem bdonMeshFittedGaussian_def {M : ℕ} {ι : Type*} [Fintype ι] (G_θ : Θ → U → X → ℝ)
    (θEns : Fin M → Θ) (u₀ : U) (X_test : ι → X) :
    bdonMeshFittedGaussian G_θ θEns u₀ X_test =
      Measure.pi (fun i : ι ↦ bdonFittedGaussian G_θ θEns u₀ (X_test i)) := rfl

/-- `bdonFittedGaussian` is always a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureBdonFittedGaussian {M : ℕ} (G_θ : Θ → U → X → ℝ)
    (θEns : Fin M → Θ) (u₀ : U) (x : X) :
    IsProbabilityMeasure (bdonFittedGaussian G_θ θEns u₀ x) :=
  instProbGaussian (bdonEnsembleMean G_θ θEns u₀ x)
    ⟨bdonEnsembleEpistemicVar G_θ θEns u₀ x, bdonEnsembleEpistemicVar_nonneg G_θ θEns u₀ x⟩

/-- `bdonMeshFittedGaussian` is always a probability measure on `ι → ℝ`. -/
instance instIsProbabilityMeasureBdonMeshFittedGaussian {M : ℕ} {ι : Type*} [Fintype ι]
    (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ) (u₀ : U) (X_test : ι → X) :
    IsProbabilityMeasure (bdonMeshFittedGaussian G_θ θEns u₀ X_test) := by
  rw [bdonMeshFittedGaussian_def]; infer_instance

/-- Mean recovery of `bdonFittedGaussian`. -/
@[simp, grind =]
theorem integral_id_bdonFittedGaussian {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) :
    ∫ y, y ∂(bdonFittedGaussian G_θ θEns u₀ x) = bdonEnsembleMean G_θ θEns u₀ x :=
  integral_id_gaussianReal' (bdonEnsembleMean G_θ θEns u₀ x)
    ⟨bdonEnsembleEpistemicVar G_θ θEns u₀ x, bdonEnsembleEpistemicVar_nonneg G_θ θEns u₀ x⟩

/-- Variance recovery of `bdonFittedGaussian`. -/
@[simp, grind =]
theorem variance_id_bdonFittedGaussian {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) :
    Var[id; bdonFittedGaussian G_θ θEns u₀ x] = bdonEnsembleEpistemicVar G_θ θEns u₀ x :=
  variance_id_gaussianReal' (bdonEnsembleMean G_θ θEns u₀ x)
    ⟨bdonEnsembleEpistemicVar G_θ θEns u₀ x, bdonEnsembleEpistemicVar_nonneg G_θ θEns u₀ x⟩

/-- Bridge identifying `bdonEnsembleMean` with `ProbabilityTheory.sampleMean`. -/
theorem bdonEnsembleMean_eq_sampleMean {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) :
    bdonEnsembleMean G_θ θEns u₀ x = sampleMean (fun k : Fin M ↦ G_θ (θEns k) u₀ x) := by
  rw [bdonEnsembleMean_def, sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]

/-- Bridge identifying `bdonEnsembleEpistemicVar` with `ProbabilityTheory.sampleVariance`. -/
theorem bdonEnsembleEpistemicVar_eq_sampleVariance {M : ℕ} (G_θ : Θ → U → X → ℝ)
    (θEns : Fin M → Θ) (u₀ : U) (x : X) :
    bdonEnsembleEpistemicVar G_θ θEns u₀ x =
      sampleVariance (fun k : Fin M ↦ G_θ (θEns k) u₀ x) := by
  rw [bdonEnsembleEpistemicVar_def, sampleVariance_def, sampleCentralMoment_def,
    Fintype.card_fin, ← bdonEnsembleMean_eq_sampleMean, div_eq_inv_mul]

/-- Bridge identifying `bdonEnsembleEpistemicStd` with `ProbabilityTheory.sampleStdDev`. -/
theorem bdonEnsembleEpistemicStd_eq_sampleStdDev {M : ℕ} (G_θ : Θ → U → X → ℝ)
    (θEns : Fin M → Θ) (u₀ : U) (x : X) :
    bdonEnsembleEpistemicStd G_θ θEns u₀ x =
      sampleStdDev (fun k : Fin M ↦ G_θ (θEns k) u₀ x) := by
  rw [bdonEnsembleEpistemicStd_def, sampleStdDev_def, bdonEnsembleEpistemicVar_eq_sampleVariance]

/-- Constant preservation of `bdonEnsembleMean` on a nonempty ensemble (`[NeZero M]`). -/
theorem bdonEnsembleMean_const {M : ℕ} [NeZero M] (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) {c : ℝ} (hc : ∀ k : Fin M, G_θ (θEns k) u₀ x = c) :
    bdonEnsembleMean G_θ θEns u₀ x = c := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (NeZero.pos M)
  rw [bdonEnsembleMean_eq_sampleMean,
    show (fun k : Fin M ↦ G_θ (θEns k) u₀ x) = fun _ ↦ c from funext hc, sampleMean_const]

/-- `bdonEnsembleEpistemicVar` vanishes iff all ensemble predictions at `(u₀, x)` agree. -/
theorem bdonEnsembleEpistemicVar_eq_zero_iff {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) :
    bdonEnsembleEpistemicVar G_θ θEns u₀ x = 0 ↔
      ∀ k₁ k₂ : Fin M, G_θ (θEns k₁) u₀ x = G_θ (θEns k₂) u₀ x := by
  rw [bdonEnsembleEpistemicVar_eq_sampleVariance, sampleVariance_eq_zero_iff]

/-- `bdonEnsembleEpistemicVar` is strictly positive iff two ensemble members disagree at `(u₀, x)`.
-/
theorem bdonEnsembleEpistemicVar_pos_iff {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) :
    0 < bdonEnsembleEpistemicVar G_θ θEns u₀ x ↔
      ∃ k₁ k₂ : Fin M, G_θ (θEns k₁) u₀ x ≠ G_θ (θEns k₂) u₀ x := by
  rw [bdonEnsembleEpistemicVar_eq_sampleVariance, sampleVariance_pos_iff]

/-- **König–Huygens identity** for `bdonEnsembleEpistemicVar`. -/
theorem bdonEnsembleEpistemicVar_eq_mean_sq_sub_sq {M : ℕ} (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) :
    bdonEnsembleEpistemicVar G_θ θEns u₀ x =
      ((M : ℝ)⁻¹ * ∑ k : Fin M, (G_θ (θEns k) u₀ x) ^ 2) -
        (bdonEnsembleMean G_θ θEns u₀ x) ^ 2 := by
  rw [bdonEnsembleEpistemicVar_eq_sampleVariance,
    NumericalAnalysis.sampleVariance_eq_meanGridValue_sq_sub_sq,
    NumericalAnalysis.meanGridValue_eq_sampleMean (fun k : Fin M ↦ G_θ (θEns k) u₀ x),
    ← bdonEnsembleMean_eq_sampleMean, NumericalAnalysis.meanGridValue_def, Fintype.card_fin,
    div_eq_inv_mul]

/-- **Exact $M$-ensemble squared-error variance-reduction identity** on any nonempty ensemble
(`[NeZero M]`). -/
theorem sq_sub_bdonEnsembleMean_eq {M : ℕ} [NeZero M] (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) (u_true : ℝ) :
    (u_true - bdonEnsembleMean G_θ θEns u₀ x) ^ 2 =
      ((M : ℝ)⁻¹ * ∑ k : Fin M, (u_true - G_θ (θEns k) u₀ x) ^ 2) -
        bdonEnsembleEpistemicVar G_θ θEns u₀ x := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  let μ := bdonEnsembleMean G_θ θEns u₀ x
  have hsum_g : ∑ k : Fin M, G_θ (θEns k) u₀ x = (M : ℝ) * μ := by
    dsimp [μ]; rw [bdonEnsembleMean_def, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
  have hexpand : ∑ k : Fin M, (u_true - G_θ (θEns k) u₀ x) ^ 2 =
      (M : ℝ) * (u_true - μ) ^ 2 + ∑ k : Fin M, (G_θ (θEns k) u₀ x - μ) ^ 2 := by
    have hpt : ∀ k : Fin M, (u_true - G_θ (θEns k) u₀ x) ^ 2 =
        (u_true - μ) ^ 2 + 2 * (u_true - μ) * (μ - G_θ (θEns k) u₀ x) +
          (G_θ (θEns k) u₀ x - μ) ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_g, sub_self, mul_zero, add_zero]
  change (u_true - μ) ^ 2 = _
  rw [bdonEnsembleEpistemicVar_def]
  change (u_true - μ) ^ 2 = (M : ℝ)⁻¹ * ∑ k : Fin M, (u_true - G_θ (θEns k) u₀ x) ^ 2 -
    (M : ℝ)⁻¹ * ∑ k : Fin M, (G_θ (θEns k) u₀ x - μ) ^ 2
  rw [hexpand, mul_add, ← mul_assoc, inv_mul_cancel₀ hM, one_mul, add_sub_cancel_right]

/-- **Jensen ensemble MSE reduction**: for `[NeZero M]`, the squared error of `bdonEnsembleMean`
never exceeds the average squared error across the ensemble. -/
theorem sq_sub_bdonEnsembleMean_le {M : ℕ} [NeZero M] (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) (u_true : ℝ) :
    (u_true - bdonEnsembleMean G_θ θEns u₀ x) ^ 2 ≤
      (M : ℝ)⁻¹ * ∑ k : Fin M, (u_true - G_θ (θEns k) u₀ x) ^ 2 := by
  rw [sq_sub_bdonEnsembleMean_eq G_θ θEns u₀ x u_true]
  linarith [bdonEnsembleEpistemicVar_nonneg G_θ θEns u₀ x]

/-- Strict Jensen ensemble MSE reduction: strict inequality holds iff
`0 < bdonEnsembleEpistemicVar`. -/
theorem sq_sub_bdonEnsembleMean_lt_iff {M : ℕ} [NeZero M] (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ)
    (u₀ : U) (x : X) (u_true : ℝ) :
    (u_true - bdonEnsembleMean G_θ θEns u₀ x) ^ 2 <
        (M : ℝ)⁻¹ * ∑ k : Fin M, (u_true - G_θ (θEns k) u₀ x) ^ 2 ↔
      0 < bdonEnsembleEpistemicVar G_θ θEns u₀ x := by
  rw [sq_sub_bdonEnsembleMean_eq G_θ θEns u₀ x u_true]
  constructor <;> intro h <;> linarith

/-- Exact mesh-level discrete $\ell^2$ squared-error reduction on `X_test : ι → X`. -/
theorem l2GridNorm_sq_sub_bdonMeshEnsembleMean_eq {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
    (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ) (u₀ : U) (X_test : ι → X) (u_ref : ι → ℝ) :
    (NumericalAnalysis.l2GridNorm (u_ref - bdonMeshEnsembleMean G_θ θEns u₀ X_test)) ^ 2 =
      ((M : ℝ)⁻¹ * ∑ k : Fin M,
        (NumericalAnalysis.l2GridNorm (u_ref - fun i ↦ G_θ (θEns k) u₀ (X_test i))) ^ 2) -
        ∑ i : ι, bdonMeshEnsembleEpistemicVar G_θ θEns u₀ X_test i := by
  simp only [NumericalAnalysis.l2GridNorm_sq, Pi.sub_apply, bdonMeshEnsembleMean_apply,
    bdonMeshEnsembleEpistemicVar_apply]
  simp_rw [sq_sub_bdonEnsembleMean_eq G_θ θEns u₀ _ _]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]

/-- Convex ensemble reduction for `NumericalAnalysis.relativeL2Error` on any finite test mesh. -/
theorem relativeL2Error_bdonMeshEnsembleMean_le {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
    (G_θ : Θ → U → X → ℝ) (θEns : Fin M → Θ) (u₀ : U) (X_test : ι → X) (u_ref : ι → ℝ) :
    NumericalAnalysis.relativeL2Error u_ref (bdonMeshEnsembleMean G_θ θEns u₀ X_test) ≤
      (M : ℝ)⁻¹ * ∑ k : Fin M,
        NumericalAnalysis.relativeL2Error u_ref (fun i ↦ G_θ (θEns k) u₀ (X_test i)) := by
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hdiff : u_ref - bdonMeshEnsembleMean G_θ θEns u₀ X_test =
      (M : ℝ)⁻¹ • ∑ k : Fin M, (u_ref - fun i ↦ G_θ (θEns k) u₀ (X_test i)) := by
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      bdonMeshEnsembleMean_apply, bdonEnsembleMean_def]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hM_pos.ne']
  have hnorm_sum : ∀ s : Finset (Fin M),
      NumericalAnalysis.l2GridNorm (∑ k ∈ s, (u_ref - fun i ↦ G_θ (θEns k) u₀ (X_test i))) ≤
        ∑ k ∈ s, NumericalAnalysis.l2GridNorm (u_ref - fun i ↦ G_θ (θEns k) u₀ (X_test i)) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (NumericalAnalysis.l2GridNorm_add_le _ _).trans (by linarith)
  simp only [NumericalAnalysis.relativeL2Error_def]
  rw [← Finset.sum_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (NumericalAnalysis.l2GridNorm_nonneg u_ref)
  rw [hdiff, NumericalAnalysis.l2GridNorm_smul, abs_of_pos (inv_pos.mpr hM_pos)]
  exact mul_le_mul_of_nonneg_left (hnorm_sum Finset.univ) (inv_nonneg.mpr hM_pos.le)

/-- Negative log-posterior potential $U(\theta) = -\log(p(\mathcal{D} \mid \theta) \pi_0(\theta))$
associated with a prior density `π₀ : Θ → ℝ`. -/
noncomputable def bdonPotential {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (π₀ : Θ → ℝ) (θ : Θ) : ℝ :=
  -Real.log (bdonDatasetLikelihood G_θ u₀ x gObs σ θ * π₀ θ)
/-- Definitional unfolding of `bdonPotential`. -/
theorem bdonPotential_def {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) (σ : ℝ) (π₀ : Θ → ℝ) :
    bdonPotential G_θ u₀ x gObs σ π₀ =
      fun θ ↦ -Real.log (bdonDatasetLikelihood G_θ u₀ x gObs σ θ * π₀ θ) := rfl

/-- Unit-temperature Boltzmann recovery: `exp (-bdonPotential ... θ) = p(D | θ) * π₀(θ)` when
`0 < σ` and `0 < π₀ θ`. -/
theorem exp_neg_bdonPotential {N : ℕ} (G_θ : Θ → U → X → ℝ) (u₀ : Fin N → U) (x : Fin N → X)
    (gObs : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) {π₀ : Θ → ℝ} {θ : Θ} (hπ : 0 < π₀ θ) :
    Real.exp (-bdonPotential G_θ u₀ x gObs σ π₀ θ) =
      bdonDatasetLikelihood G_θ u₀ x gObs σ θ * π₀ θ := by
  rw [bdonPotential, neg_neg,
    Real.exp_log (mul_pos (bdonDatasetLikelihood_pos G_θ u₀ x gObs hσ θ) hπ)]

/-- Unnormalized two-temperature product Boltzmann–Gibbs weight
$\exp(-U(\theta^{(1)}) / \tau_1 - U(\theta^{(2)}) / \tau_2)$. -/
noncomputable def replicaGibbsWeight (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) (θ₁ θ₂ : Θ) : ℝ :=
  Real.exp (-pot θ₁ / τ₁ - pot θ₂ / τ₂)
/-- Definitional unfolding of `replicaGibbsWeight`. -/
theorem replicaGibbsWeight_def (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) :
    replicaGibbsWeight pot τ₁ τ₂ = fun θ₁ θ₂ ↦ Real.exp (-pot θ₁ / τ₁ - pot θ₂ / τ₂) := rfl
/-- Pointwise evaluation of `replicaGibbsWeight`. -/
@[simp, grind =]
theorem replicaGibbsWeight_apply (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) (θ₁ θ₂ : Θ) :
    replicaGibbsWeight pot τ₁ τ₂ θ₁ θ₂ = Real.exp (-pot θ₁ / τ₁ - pot θ₂ / τ₂) := rfl

/-- Replica-exchange Metropolis swap ratio
$S(\theta^{(1)}, \theta^{(2)}) = \exp((\tau_1^{-1} - \tau_2^{-1})(U(\theta^{(1)}) -
U(\theta^{(2)})))$. -/
noncomputable def replicaSwapRatio (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) (θ₁ θ₂ : Θ) : ℝ :=
  Real.exp ((τ₁⁻¹ - τ₂⁻¹) * (pot θ₁ - pot θ₂))
/-- Definitional unfolding of `replicaSwapRatio`. -/
theorem replicaSwapRatio_def (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) :
    replicaSwapRatio pot τ₁ τ₂ = fun θ₁ θ₂ ↦ Real.exp ((τ₁⁻¹ - τ₂⁻¹) * (pot θ₁ - pot θ₂)) := rfl
/-- Pointwise evaluation of `replicaSwapRatio`. -/
@[simp, grind =]
theorem replicaSwapRatio_apply (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) (θ₁ θ₂ : Θ) :
    replicaSwapRatio pot τ₁ τ₂ θ₁ θ₂ = Real.exp ((τ₁⁻¹ - τ₂⁻¹) * (pot θ₁ - pot θ₂)) := rfl

/-- Replica-exchange Metropolis swap acceptance probability
$\min(1, S(\theta^{(1)}, \theta^{(2)}))$. -/
noncomputable def replicaSwapAcceptProb (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) (θ₁ θ₂ : Θ) : ℝ :=
  min 1 (replicaSwapRatio pot τ₁ τ₂ θ₁ θ₂)
/-- Definitional unfolding of `replicaSwapAcceptProb`. -/
theorem replicaSwapAcceptProb_def (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) :
    replicaSwapAcceptProb pot τ₁ τ₂ = fun θ₁ θ₂ ↦ min 1 (replicaSwapRatio pot τ₁ τ₂ θ₁ θ₂) := rfl
/-- Pointwise evaluation of `replicaSwapAcceptProb`. -/
@[simp, grind =]
theorem replicaSwapAcceptProb_apply (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) (θ₁ θ₂ : Θ) :
    replicaSwapAcceptProb pot τ₁ τ₂ θ₁ θ₂ = min 1 (replicaSwapRatio pot τ₁ τ₂ θ₁ θ₂) := rfl

/-- The replica-exchange swap acceptance probability lies strictly in `(0, 1]`. -/
theorem replicaSwapAcceptProb_pos_and_le_one (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) (θ₁ θ₂ : Θ) :
    0 < replicaSwapAcceptProb pot τ₁ τ₂ θ₁ θ₂ ∧ replicaSwapAcceptProb pot τ₁ τ₂ θ₁ θ₂ ≤ 1 :=
  ⟨lt_min zero_lt_one (Real.exp_pos _), min_le_left _ _⟩

/-- Exact ratio identity $\pi(\theta^{(1)}, \theta^{(2)})\, S(\theta^{(1)}, \theta^{(2)}) =
\pi(\theta^{(2)}, \theta^{(1)})$ between swapped two-temperature Boltzmann weights. -/
theorem replicaGibbsWeight_mul_swapRatio (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) (θ₁ θ₂ : Θ) :
    replicaGibbsWeight pot τ₁ τ₂ θ₁ θ₂ * replicaSwapRatio pot τ₁ τ₂ θ₁ θ₂ =
      replicaGibbsWeight pot τ₁ τ₂ θ₂ θ₁ := by
  rw [replicaGibbsWeight_apply, replicaSwapRatio_apply, replicaGibbsWeight_apply, ← Real.exp_add]
  congr 1; simp only [div_eq_mul_inv]; ring

/-- Reciprocity of `replicaSwapRatio` under exchanging `θ₁` and `θ₂`. -/
theorem replicaSwapRatio_symm (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) (θ₁ θ₂ : Θ) :
    replicaSwapRatio pot τ₁ τ₂ θ₂ θ₁ = (replicaSwapRatio pot τ₁ τ₂ θ₁ θ₂)⁻¹ := by
  rw [replicaSwapRatio_apply, replicaSwapRatio_apply, ← Real.exp_neg]; congr 1; ring

/-- **Replica-exchange Metropolis-swap detailed balance**:
$\pi(\theta^{(1)}, \theta^{(2)}) \min(1, S(\theta^{(1)}, \theta^{(2)})) =
\pi(\theta^{(2)}, \theta^{(1)}) \min(1, S(\theta^{(2)}, \theta^{(1)}))$. -/
theorem replicaExchange_detailed_balance (pot : Θ → ℝ) (τ₁ τ₂ : ℝ) (θ₁ θ₂ : Θ) :
    replicaGibbsWeight pot τ₁ τ₂ θ₁ θ₂ * replicaSwapAcceptProb pot τ₁ τ₂ θ₁ θ₂ =
      replicaGibbsWeight pot τ₁ τ₂ θ₂ θ₁ * replicaSwapAcceptProb pot τ₁ τ₂ θ₂ θ₁ := by
  let S := replicaSwapRatio pot τ₁ τ₂ θ₁ θ₂
  have hS_pos : 0 < S := Real.exp_pos _
  have hw := replicaGibbsWeight_mul_swapRatio pot τ₁ τ₂ θ₁ θ₂
  rw [replicaSwapAcceptProb_apply, replicaSwapAcceptProb_apply,
    replicaSwapRatio_symm pot τ₁ τ₂ θ₁ θ₂]
  change replicaGibbsWeight pot τ₁ τ₂ θ₁ θ₂ * min 1 S =
    replicaGibbsWeight pot τ₁ τ₂ θ₂ θ₁ * min 1 S⁻¹
  rcases le_total S 1 with hle | hge
  · rw [min_eq_right hle, min_eq_left ((one_le_inv₀ hS_pos).mpr hle), mul_one]; exact hw
  · rw [min_eq_left hge, min_eq_right (inv_le_one_of_one_le₀ hge), mul_one, ← hw,
      mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]

/-- Normalized product-density form of replica-exchange detailed balance. -/
theorem replicaExchange_normalized_detailed_balance
    (pot : Θ → ℝ) (τ₁ τ₂ Z₁ Z₂ : ℝ) (θ₁ θ₂ : Θ) :
    ((Z₁ * Z₂)⁻¹ * replicaGibbsWeight pot τ₁ τ₂ θ₁ θ₂) * replicaSwapAcceptProb pot τ₁ τ₂ θ₁ θ₂ =
      ((Z₁ * Z₂)⁻¹ * replicaGibbsWeight pot τ₁ τ₂ θ₂ θ₁) *
        replicaSwapAcceptProb pot τ₁ τ₂ θ₂ θ₁ := by
  rw [mul_assoc, replicaExchange_detailed_balance pot τ₁ τ₂ θ₁ θ₂, ← mul_assoc]

/-- Downhill swap certainty: when `0 < τ₁ < τ₂` and `pot θ₂ ≤ pot θ₁`, the swap is accepted with
probability `1`. -/
theorem replicaSwapAcceptProb_eq_one_of_pot_le (pot : Θ → ℝ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁)
    (hτ : τ₁ < τ₂) {θ₁ θ₂ : Θ} (hpot : pot θ₂ ≤ pot θ₁) :
    replicaSwapAcceptProb pot τ₁ τ₂ θ₁ θ₂ = 1 := by
  refine min_eq_left ?_
  rw [replicaSwapRatio_apply, Real.one_le_exp_iff]
  exact mul_nonneg (sub_nonneg.mpr (inv_anti₀ hτ₁ hτ.le)) (sub_nonneg.mpr hpot)

end EnsembleAndReplicaExchange

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete parameterized coarse-to-fine oscillatory corrector operator family
$G_\theta(u_0)(x) = u_0(x) + \theta \sin(2\pi x)$ on coarse-scale functions `u₀ : ℝ → ℝ`. -/
noncomputable def witnessBdonOp (θ : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  u₀ x + θ * Real.sin (2 * Real.pi * x)

/-- Definitional unfolding of `witnessBdonOp`. -/
theorem witnessBdonOp_def (θ : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    witnessBdonOp θ u₀ x = u₀ x + θ * Real.sin (2 * Real.pi * x) := rfl

/-- Joint non-vacuity witness on `Θ = ℝ` with standard Gaussian parameter prior `gaussianReal 0 1`
and operator family `witnessBdonOp`, instantiating `bdonMarginalEvidence > 0`, probability
normalization of `bdonPosteriorMeasure` and `bdonPredictiveMeasure`, posterior $L^2$ integrability,
exact total predictive variance decomposition, `bdonEnsembleEpistemicVar = 1 > 0`, and strict
$M$-ensemble MSE reduction. -/
theorem bdon_gaussian_prior_witness :
    let prior : Measure ℝ := gaussianReal 0 1
    let u₀ : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let xObs : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let gObs : Fin 1 → ℝ := fun _ ↦ 1
    let u_new : ℝ → ℝ := fun x ↦ x
    let x_new : ℝ := 1 / 4
    let θEns : Fin 2 → ℝ := ![0, 2]
    0 < bdonMarginalEvidence witnessBdonOp u₀ xObs gObs 1 prior ∧
      IsProbabilityMeasure (bdonPosteriorMeasure witnessBdonOp u₀ xObs gObs 1 prior) ∧
      IsProbabilityMeasure
        (bdonPredictiveMeasure witnessBdonOp u₀ xObs gObs 1 prior u_new x_new) ∧
      MemLp (fun θ ↦ witnessBdonOp θ u_new x_new) 2
        (bdonPosteriorMeasure witnessBdonOp u₀ xObs gObs 1 prior) ∧
      Var[id; bdonPredictiveMeasure witnessBdonOp u₀ xObs gObs 1 prior u_new x_new] =
        1 + bdonPosteriorEpistemicVar witnessBdonOp u₀ xObs gObs 1 prior u_new x_new ∧
      bdonEnsembleEpistemicVar witnessBdonOp θEns u_new x_new = 1 ∧
      0 < bdonEnsembleEpistemicVar witnessBdonOp θEns u_new x_new ∧
      ((5 / 4 : ℝ) - bdonEnsembleMean witnessBdonOp θEns u_new x_new) ^ 2 <
        (2 : ℝ)⁻¹ * ∑ k : Fin 2, ((5 / 4 : ℝ) - witnessBdonOp (θEns k) u_new x_new) ^ 2 := by
  intro prior u₀ xObs gObs u_new x_new θEns
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have hmeas : ∀ j : Fin 1, Measurable (fun θ : ℝ ↦ witnessBdonOp θ (u₀ j) (xObs j)) := by
    intro _; unfold witnessBdonOp; fun_prop
  have hmeas_new : Measurable (fun θ : ℝ ↦ witnessBdonOp θ u_new x_new) := by
    unfold witnessBdonOp; fun_prop
  have hprior_L2 : MemLp (fun θ : ℝ ↦ witnessBdonOp θ u_new x_new) 2 prior :=
    (memLp_const (u_new x_new)).add
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).mul_const (Real.sin (2 * Real.pi * x_new)))
  have hpost_L2 : MemLp (fun θ : ℝ ↦ witnessBdonOp θ u_new x_new) 2
      (bdonPosteriorMeasure witnessBdonOp u₀ xObs gObs 1 prior) :=
    memLp_two_bdonPosteriorMeasure_of_memLp_prior hσ hmeas hmeas_new hprior_L2
  have hsin : Real.sin (2 * Real.pi * x_new) = 1 := by
    have harg : 2 * Real.pi * x_new = Real.pi / 2 := by dsimp [x_new]; ring
    rw [harg, Real.sin_pi_div_two]
  have hmean_ens : bdonEnsembleMean witnessBdonOp θEns u_new x_new = 5 / 4 := by
    rw [bdonEnsembleMean_def, Fin.sum_univ_two]
    simp only [witnessBdonOp_def, hsin, θEns, u_new, x_new, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hvar_ens : bdonEnsembleEpistemicVar witnessBdonOp θEns u_new x_new = 1 := by
    rw [bdonEnsembleEpistemicVar_def, hmean_ens, Fin.sum_univ_two]
    simp only [witnessBdonOp_def, hsin, θEns, u_new, x_new, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  refine ⟨bdonMarginalEvidence_pos witnessBdonOp u₀ xObs gObs hσ prior hmeas,
    isProbabilityMeasure_bdonPosteriorMeasure witnessBdonOp u₀ xObs gObs hσ prior hmeas,
    isProbabilityMeasure_bdonPredictiveMeasure witnessBdonOp u₀ xObs gObs hσ prior hmeas hmeas_new,
    hpost_L2, ?_, hvar_ens, ?_, ?_⟩
  · simpa using variance_id_bdonPredictiveMeasure witnessBdonOp u₀ xObs gObs hσ prior hmeas
      hmeas_new hpost_L2
  · rw [hvar_ens]; exact zero_lt_one
  · have hlt := (sq_sub_bdonEnsembleMean_lt_iff witnessBdonOp θEns u_new x_new (5 / 4)).mpr
      (by rw [hvar_ens]; exact zero_lt_one)
    norm_num at hlt ⊢; exact hlt

end NonVacuityWitness

end Papers.arxiv_2308_14188
