module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Nathan Stromberg, Richard
   Nock, Visar Berisha, Lalitha Sankar, "Smoothly Giving up: Robustness for Simple Models",
   arXiv:2302.09114 (v1), https://arxiv.org/abs/2302.09114v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.ConfusionMetrics
public import PaperLib.Statistics.Classification.RocAuc
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Experimental Gaussian Mixture Model Bayes Classifier and Evaluation Metrics

This module formalizes, under standard Lean axioms, the two-class isotropic Gaussian mixture
model (GMM) log-likelihood ratio and Bayes-optimal linear decision boundary, parameter mean
squared error (MSE), and binary classification sensitivity from Section 5.2 and Appendix B.2
(`\label{sec:logisticexperiments}`, `Figure \ref{fig:synth_MSE}`,
`Figure \ref{fig:GMM}`, `Figure \ref{fig:covid_MSE}`, `Figure \ref{fig:covid_sensitivity}`) of
Tyler Sypherd, Nathan Stromberg, Richard Nock, Visar Berisha, and Lalitha Sankar, *Smoothly
Giving up: Robustness for Simple Models* (`arXiv:2302.09114v1`).

## Main declarations

- `Papers.arxiv_2302_09114.isotropicGaussianDensity`,
  `Papers.arxiv_2302_09114.isotropicGaussianDensity_def`,
  `Papers.arxiv_2302_09114.isotropicGaussianDensity_apply`,
  `Papers.arxiv_2302_09114.isotropicGaussianDensity_eq_exp`,
  `Papers.arxiv_2302_09114.isotropicGaussianDensity_pos`,
  `Papers.arxiv_2302_09114.log_gmm_likelihood_ratio`,
  `Papers.arxiv_2302_09114.gmm_bayes_linear_of_symmetric_means`,
  `Papers.arxiv_2302_09114.gmm_bayes_decision_of_symmetric_means`,
  `Papers.arxiv_2302_09114.gmm_bayes_linear_half_prior`,
  `Papers.arxiv_2302_09114.gmm_bayes_2d_experiment_example`: isotropic Gaussian mixture density
  on `TauCeti.Probability.multivariateGaussianPDFReal` and Bayes-optimal linear classification
  boundary.
- `Papers.arxiv_2302_09114.paramMSE`, `Papers.arxiv_2302_09114.paramMSE_def`,
  `Papers.arxiv_2302_09114.paramMSE_apply`,
  `Papers.arxiv_2302_09114.paramMSE_eq_norm_sq_div`,
  `Papers.arxiv_2302_09114.paramMSE_nonneg`, `Papers.arxiv_2302_09114.paramMSE_symm`,
  `Papers.arxiv_2302_09114.paramMSE_eq_zero_iff`: Euclidean parameter mean squared error on
  `Statistics.sampleMSE`.
- `Papers.arxiv_2302_09114.binarySensitivity`,
  `Papers.arxiv_2302_09114.binarySensitivity_def`,
  `Papers.arxiv_2302_09114.binarySensitivity_apply`,
  `Papers.arxiv_2302_09114.binarySensitivity_nonneg`,
  `Papers.arxiv_2302_09114.binarySensitivity_le_one`,
  `Papers.arxiv_2302_09114.binarySensitivity_eq_one_iff`,
  `Papers.arxiv_2302_09114.binarySensitivity_eq_zero_iff`,
  `Papers.arxiv_2302_09114.binarySensitivity_eq_empiricalTpr`: binary classification
  sensitivity via `Statistics.binaryRecall` and its bridge to `ProbabilityTheory.empiricalTpr`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09114v1`):

- Section 5.2 (`\label{sec:logisticexperiments}`, `Figure \ref{fig:synth_MSE}`,
  `Figure \ref{fig:covid_MSE}`) & Appendix B.2.1 (`\label{sec:synth_setup}`,
  `Figure \ref{fig:GMM}`): `isotropicGaussianDensity`, `isotropicGaussianDensity_eq_exp`,
  `log_gmm_likelihood_ratio`, `gmm_bayes_linear_of_symmetric_means`,
  `gmm_bayes_decision_of_symmetric_means`, `gmm_bayes_linear_half_prior`,
  `gmm_bayes_2d_experiment_example`, `paramMSE`, `paramMSE_eq_norm_sq_div`.
- Section 5.2 & Appendix B.2.2 (`Figure \ref{fig:covid_sensitivity}`): `binarySensitivity`,
  `binarySensitivity_eq_empiricalTpr`.

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped InnerProductSpace

namespace Papers.arxiv_2302_09114

/-! ### Isotropic GMM linear Bayes classifier, parameter MSE, and binary sensitivity -/

section GMMAndMetrics

/-- Probability density function of the $d$-dimensional isotropic Gaussian distribution
$\mathcal{N}(\mu, \sigma^2 \mathbb{I}_d)$ at $x \in \mathbb{R}^d$, defined as the canonical
multivariate Gaussian density with covariance $\sigma^2 \mathbb{I}_d$. -/
noncomputable def isotropicGaussianDensity {d : ℕ} (σ : ℝ)
    (μ_vec x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal μ_vec
    ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x

/-- Definitional expansion of `isotropicGaussianDensity`. -/
theorem isotropicGaussianDensity_def {d : ℕ} (σ : ℝ) (μ_vec x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianDensity σ μ_vec x =
      TauCeti.Probability.multivariateGaussianPDFReal μ_vec
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  rfl

/-- Evaluation formula for `isotropicGaussianDensity`. -/
@[simp, grind =]
theorem isotropicGaussianDensity_apply {d : ℕ} (σ : ℝ) (μ_vec x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianDensity σ μ_vec x =
      TauCeti.Probability.multivariateGaussianPDFReal μ_vec
        ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
  rfl

/-- Explicit closed-form exponential identity for `isotropicGaussianDensity` whenever
$\sigma \neq 0$:
$(2\pi\sigma^2)^{-d/2} \exp(-\|x - \mu\|_2^2 / (2\sigma^2))$. -/
theorem isotropicGaussianDensity_eq_exp {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (μ_vec x : EuclideanSpace ℝ (Fin d)) :
    isotropicGaussianDensity σ μ_vec x =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - μ_vec‖ ^ 2 / (2 * σ ^ 2)) := by
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hinv : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ hσ2_pos.ne',
      one_smul]
  have hdet_rpow :
      (((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ^ (-(1 : ℝ) / 2) =
        (σ ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, ← Real.rpow_natCast,
      ← Real.rpow_mul hσ2_pos.le]
    congr 1
    ring
  have hpref :
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (σ ^ 2) ^ (-(d : ℝ) / 2) =
        (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) hσ2_pos.le]
  have hquad :
      inner ℝ (x - μ_vec)
          ((((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin (x - μ_vec)) =
        (σ ^ 2)⁻¹ * ‖x - μ_vec‖ ^ 2 := by
    rw [hinv, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_coe, id_eq,
      inner_smul_right, real_inner_self_eq_norm_sq]
  rw [isotropicGaussianDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, hdet_rpow, hpref, hquad]
  congr 2
  ring

/-- Strict positivity of `isotropicGaussianDensity` whenever $\sigma \neq 0$. -/
theorem isotropicGaussianDensity_pos {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (μ_vec x : EuclideanSpace ℝ (Fin d)) :
    0 < isotropicGaussianDensity σ μ_vec x := by
  have hvar : 0 < 2 * Real.pi * σ ^ 2 :=
    mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero hσ)
  rw [isotropicGaussianDensity_eq_exp hσ]
  exact mul_pos (Real.rpow_pos_of_pos hvar _) (Real.exp_pos _)

/-- Exact log-likelihood ratio for a two-class isotropic Gaussian mixture with shared variance
$\sigma^2 \mathbb{I}_d$, class means $\mu_1, \mu_2$, and positive-class prior $\pi_1 \in (0, 1)$:
$\log\frac{\pi_1 f_1(x)}{(1 - \pi_1) f_2(x)} =
\frac{1}{\sigma^2}\langle \mu_1 - \mu_2, x \rangle +
\frac{\|\mu_2\|_2^2 - \|\mu_1\|_2^2}{2\sigma^2} + \log\frac{\pi_1}{1 - \pi_1}$. -/
theorem log_gmm_likelihood_ratio {d : ℕ} {σ π₁ : ℝ} (hσ : σ ≠ 0)
    (hπ₀ : 0 < π₁) (hπ₁ : π₁ < 1) (μ₁ μ₂ x : EuclideanSpace ℝ (Fin d)) :
    Real.log ((π₁ * isotropicGaussianDensity σ μ₁ x) /
      ((1 - π₁) * isotropicGaussianDensity σ μ₂ x)) =
      (1 / σ ^ 2) * inner ℝ (μ₁ - μ₂) x + (‖μ₂‖ ^ 2 - ‖μ₁‖ ^ 2) / (2 * σ ^ 2) +
        Real.log (π₁ / (1 - π₁)) := by
  have hvar : 0 < 2 * Real.pi * σ ^ 2 :=
    mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero hσ)
  have hnorm_pos : 0 < (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hvar _
  have h1mπ : 0 < 1 - π₁ := sub_pos.mpr hπ₁
  have hratio_eq :
      (π₁ * isotropicGaussianDensity σ μ₁ x) / ((1 - π₁) * isotropicGaussianDensity σ μ₂ x) =
        (π₁ / (1 - π₁)) * Real.exp ((‖x - μ₂‖ ^ 2 - ‖x - μ₁‖ ^ 2) / (2 * σ ^ 2)) := by
    have hexp_div : Real.exp (-‖x - μ₁‖ ^ 2 / (2 * σ ^ 2)) /
        Real.exp (-‖x - μ₂‖ ^ 2 / (2 * σ ^ 2)) =
        Real.exp ((‖x - μ₂‖ ^ 2 - ‖x - μ₁‖ ^ 2) / (2 * σ ^ 2)) := by
      rw [← Real.exp_sub]; congr 1; ring
    simp only [isotropicGaussianDensity_eq_exp hσ]
    rw [← hexp_div]
    field_simp [hnorm_pos.ne', h1mπ.ne', (Real.exp_pos (-‖x - μ₂‖ ^ 2 / (2 * σ ^ 2))).ne']
  have hnorm_diff : ‖x - μ₂‖ ^ 2 - ‖x - μ₁‖ ^ 2 =
      2 * inner ℝ (μ₁ - μ₂) x + (‖μ₂‖ ^ 2 - ‖μ₁‖ ^ 2) := by
    rw [norm_sub_sq_real x μ₂, norm_sub_sq_real x μ₁, inner_sub_left, real_inner_comm μ₁ x,
      real_inner_comm μ₂ x]
    ring
  rw [hratio_eq, Real.log_mul (div_pos hπ₀ h1mπ).ne' (Real.exp_pos _).ne', Real.log_exp,
    hnorm_diff]
  field_simp [pow_ne_zero 2 hσ]
  ring

/-- Linear log-likelihood ratio for symmetric class means $\mu_2 = -\mu_1$:
$\log\frac{\pi_1 f_{\mu_1}(x)}{(1 - \pi_1) f_{-\mu_1}(x)} =
\langle (2/\sigma^2)\mu_1, x \rangle + \log\frac{\pi_1}{1 - \pi_1}$. -/
theorem gmm_bayes_linear_of_symmetric_means {d : ℕ} {σ π₁ : ℝ} (hσ : σ ≠ 0)
    (hπ₀ : 0 < π₁) (hπ₁ : π₁ < 1) (μ₁ x : EuclideanSpace ℝ (Fin d)) :
    Real.log ((π₁ * isotropicGaussianDensity σ μ₁ x) /
      ((1 - π₁) * isotropicGaussianDensity σ (-μ₁) x)) =
      inner ℝ ((2 / σ ^ 2) • μ₁) x + Real.log (π₁ / (1 - π₁)) := by
  rw [log_gmm_likelihood_ratio hσ hπ₀ hπ₁ μ₁ (-μ₁) x, sub_neg_eq_add, norm_neg, sub_self,
    zero_div, add_zero, ← two_smul ℝ μ₁, inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]; ring

/-- Bayes-optimal linear classification threshold for a symmetric isotropic Gaussian mixture:
$\pi_1 f_{\mu_1}(x) \ge (1 - \pi_1) f_{-\mu_1}(x)$ holds if and only if
$\langle (2/\sigma^2)\mu_1, x \rangle + \log(\pi_1 / (1 - \pi_1)) \ge 0$. -/
theorem gmm_bayes_decision_of_symmetric_means {d : ℕ} {σ π₁ : ℝ} (hσ : σ ≠ 0)
    (hπ₀ : 0 < π₁) (hπ₁ : π₁ < 1) (μ₁ x : EuclideanSpace ℝ (Fin d)) :
    (1 - π₁) * isotropicGaussianDensity σ (-μ₁) x ≤ π₁ * isotropicGaussianDensity σ μ₁ x ↔
      0 ≤ inner ℝ ((2 / σ ^ 2) • μ₁) x + Real.log (π₁ / (1 - π₁)) := by
  have hden_pos := mul_pos (sub_pos.mpr hπ₁) (isotropicGaussianDensity_pos hσ (-μ₁) x)
  have hnum_pos := mul_pos hπ₀ (isotropicGaussianDensity_pos hσ μ₁ x)
  rw [← gmm_bayes_linear_of_symmetric_means hσ hπ₀ hπ₁ μ₁ x,
    Real.log_nonneg_iff (div_pos hnum_pos hden_pos), one_le_div hden_pos]

/-- Balanced-prior ($\pi_1 = 1/2$) specialization of `gmm_bayes_linear_of_symmetric_means`: the
Bayes log-likelihood ratio reduces to the homogeneous linear functional
$\langle (2/\sigma^2)\mu_1, x \rangle$. -/
theorem gmm_bayes_linear_half_prior {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (μ₁ x : EuclideanSpace ℝ (Fin d)) :
    Real.log (((1 / 2 : ℝ) * isotropicGaussianDensity σ μ₁ x) /
      ((1 - (1 / 2 : ℝ)) * isotropicGaussianDensity σ (-μ₁) x)) =
      inner ℝ ((2 / σ ^ 2) • μ₁) x := by
  rw [gmm_bayes_linear_of_symmetric_means hσ (by norm_num) (by norm_num) μ₁ x]; norm_num

/-- Benchmark specialization matching the 2D GMM experimental setup ($\mu_1 = (1, 1) = -\mu_2$,
$\sigma = 1$, $\pi_1 = 7/50$): the Bayes-optimal decision boundary is linear with score
$2(x_0 + x_1) + \log(7/43)$. -/
theorem gmm_bayes_2d_experiment_example (x : EuclideanSpace ℝ (Fin 2)) :
    Real.log (((7 / 50 : ℝ) * isotropicGaussianDensity 1 (WithLp.toLp 2 ![1, 1]) x) /
      ((1 - (7 / 50 : ℝ)) * isotropicGaussianDensity 1 (-WithLp.toLp 2 ![1, 1]) x)) =
      2 * (x 0 + x 1) + Real.log (7 / 43) := by
  rw [gmm_bayes_linear_of_symmetric_means one_ne_zero (by norm_num) (by norm_num)]
  norm_num [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Mean squared error between a learned parameter vector $\theta \in \mathbb{R}^d$ and a baseline
parameter vector $\theta_{\mathrm{base}} \in \mathbb{R}^d$, defined via `Statistics.sampleMSE`
across the $d$ coordinates. -/
noncomputable def paramMSE {d : ℕ} (θ θ_base : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Statistics.sampleMSE Finset.univ θ.ofLp θ_base.ofLp

/-- Definitional expansion of `paramMSE`. -/
theorem paramMSE_def {d : ℕ} (θ θ_base : EuclideanSpace ℝ (Fin d)) :
    paramMSE θ θ_base = Statistics.sampleMSE Finset.univ θ.ofLp θ_base.ofLp := by
  rfl

/-- Evaluation formula for `paramMSE`. -/
@[simp, grind =]
theorem paramMSE_apply {d : ℕ} (θ θ_base : EuclideanSpace ℝ (Fin d)) :
    paramMSE θ θ_base = Statistics.sampleMSE Finset.univ θ.ofLp θ_base.ofLp := by
  rfl

/-- Euclidean norm-squared representation of `paramMSE`:
`paramMSE θ θ_base = ‖θ - θ_base‖ ^ 2 / d`. -/
theorem paramMSE_eq_norm_sq_div {d : ℕ} (θ θ_base : EuclideanSpace ℝ (Fin d)) :
    paramMSE θ θ_base = ‖θ - θ_base‖ ^ 2 / d := by
  rw [paramMSE_def, Statistics.sampleMSE_def, EuclideanSpace.real_norm_sq_eq, Finset.card_univ,
    Fintype.card_fin]
  rfl

/-- `paramMSE` is always nonnegative. -/
theorem paramMSE_nonneg {d : ℕ} (θ θ_base : EuclideanSpace ℝ (Fin d)) :
    0 ≤ paramMSE θ θ_base := by
  rw [paramMSE_def]
  exact Statistics.sampleMSE_nonneg Finset.univ θ.ofLp θ_base.ofLp

/-- Symmetry of `paramMSE`: `paramMSE θ θ_base = paramMSE θ_base θ`. -/
theorem paramMSE_symm {d : ℕ} (θ θ_base : EuclideanSpace ℝ (Fin d)) :
    paramMSE θ θ_base = paramMSE θ_base θ := by
  rw [paramMSE_def, paramMSE_def]
  exact Statistics.sampleMSE_symm Finset.univ θ.ofLp θ_base.ofLp

/-- In positive dimension `0 < d`, `paramMSE θ θ_base = 0` holds if and only if
$\theta = \theta_{\mathrm{base}}$. -/
theorem paramMSE_eq_zero_iff {d : ℕ} (hd : 0 < d) (θ θ_base : EuclideanSpace ℝ (Fin d)) :
    paramMSE θ θ_base = 0 ↔ θ = θ_base := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [paramMSE_eq_norm_sq_div, div_eq_zero_iff, or_iff_left hd_pos.ne', sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero]

/-- Binary classification sensitivity (true positive rate) $\mathrm{TP} / (\mathrm{TP} +
\mathrm{FN})$ from true-positive and false-negative counts, defined via
`Statistics.binaryRecall`. -/
noncomputable def binarySensitivity (tp fn : ℕ) : ℝ :=
  Statistics.binaryRecall (tp : ℝ) (fn : ℝ)

/-- Definitional expansion of `binarySensitivity`. -/
theorem binarySensitivity_def (tp fn : ℕ) :
    binarySensitivity tp fn = Statistics.binaryRecall (tp : ℝ) (fn : ℝ) := by
  rfl

/-- Evaluation formula for `binarySensitivity`. -/
@[simp, grind =]
theorem binarySensitivity_apply (tp fn : ℕ) :
    binarySensitivity tp fn = (tp : ℝ) / ((tp : ℝ) + (fn : ℝ)) := by
  rw [binarySensitivity_def, Statistics.binaryRecall_def]

/-- `binarySensitivity` is always nonnegative. -/
theorem binarySensitivity_nonneg (tp fn : ℕ) : 0 ≤ binarySensitivity tp fn := by
  rw [binarySensitivity_apply]
  exact div_nonneg (Nat.cast_nonneg tp)
    (add_nonneg (Nat.cast_nonneg tp) (Nat.cast_nonneg fn))

/-- `binarySensitivity tp fn` is always bounded above by `1`. -/
theorem binarySensitivity_le_one (tp fn : ℕ) : binarySensitivity tp fn ≤ 1 := by
  rw [binarySensitivity_apply]
  by_cases hpos : 0 < tp + fn
  · have hpos_real : (0 : ℝ) < (tp : ℝ) + (fn : ℝ) := by exact_mod_cast hpos
    have hfn : (0 : ℝ) ≤ fn := Nat.cast_nonneg fn
    calc
      (tp : ℝ) / ((tp : ℝ) + (fn : ℝ))
        = (tp : ℝ) * ((tp : ℝ) + (fn : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((tp : ℝ) + (fn : ℝ)) * ((tp : ℝ) + (fn : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos_real.le)
      _ = 1 := mul_inv_cancel₀ hpos_real.ne'
  · have hzero : tp = 0 ∧ fn = 0 := by omega
    rcases hzero with ⟨rfl, rfl⟩
    simp

/-- `binarySensitivity tp fn = 1` holds if and only if `0 < tp` and `fn = 0`. -/
theorem binarySensitivity_eq_one_iff (tp fn : ℕ) :
    binarySensitivity tp fn = 1 ↔ 0 < tp ∧ fn = 0 := by
  by_cases hpos : 0 < tp + fn
  · have hpos_real : (0 : ℝ) < (tp : ℝ) + (fn : ℝ) := by exact_mod_cast hpos
    rw [binarySensitivity_apply, div_eq_one_iff_eq hpos_real.ne']
    constructor
    · intro h
      have hfn_real : (fn : ℝ) = 0 := by linarith
      have hfn_nat : fn = 0 := by exact_mod_cast hfn_real
      subst hfn_nat
      exact ⟨by omega, rfl⟩
    · rintro ⟨_, rfl⟩
      simp
  · have hzero : tp = 0 ∧ fn = 0 := by omega
    rcases hzero with ⟨rfl, rfl⟩
    rw [binarySensitivity_def, Nat.cast_zero, Statistics.binaryRecall_zero_left]
    norm_num

/-- When `0 < tp + fn`, `binarySensitivity tp fn = 0` holds if and only if `tp = 0`. -/
theorem binarySensitivity_eq_zero_iff {tp fn : ℕ} (hpos : 0 < tp + fn) :
    binarySensitivity tp fn = 0 ↔ tp = 0 := by
  have hden_pos : (0 : ℝ) < (tp : ℝ) + (fn : ℝ) := by exact_mod_cast hpos
  rw [binarySensitivity_apply, div_eq_zero_iff, or_iff_left hden_pos.ne', Nat.cast_eq_zero]

/-- On a nonempty finite positive-class sample, `binarySensitivity` evaluated at the threshold
exceedance and non-exceedance counts equals `ProbabilityTheory.empiricalTpr`. -/
theorem binarySensitivity_eq_empiricalTpr {ι₁ : Type*} [Fintype ι₁] [Nonempty ι₁]
    (pos : ι₁ → ℝ) (t : ℝ) :
    binarySensitivity (Finset.univ.filter fun i ↦ t < pos i).card
      (Finset.univ.filter fun i ↦ pos i ≤ t).card =
      ProbabilityTheory.empiricalTpr pos t := by
  have hfn_eq :
      (Finset.univ.filter fun i ↦ pos i ≤ t) =
        Finset.univ.filter fun i ↦ ¬ t < pos i :=
    Finset.filter_congr fun _ _ ↦ not_lt.symm
  have hcard :
      (Finset.univ.filter fun i ↦ t < pos i).card +
        (Finset.univ.filter fun i ↦ pos i ≤ t).card = Fintype.card ι₁ := by
    rw [hfn_eq, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hcard_pos : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_pos :
      (0 : ℝ) < ((Finset.univ.filter fun i ↦ t < pos i).card : ℝ) +
        ((Finset.univ.filter fun i ↦ pos i ≤ t).card : ℝ) := by
    exact_mod_cast hcard.symm ▸ Fintype.card_pos (α := ι₁)
  rw [binarySensitivity_apply, ProbabilityTheory.empiricalTpr_def,
    div_eq_div_iff hsum_pos.ne' hcard_pos.ne']
  exact_mod_cast congrArg ((Finset.univ.filter fun i ↦ t < pos i).card * ·) hcard.symm

end GMMAndMetrics

end Papers.arxiv_2302_09114
