module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Bünger, Roland Herzog, Andreas
   Naumann, and Martin Stoll, "Uncertainty Propagation of Initial Conditions in Thermal Models",
   arXiv:2306.12736 (v1), https://arxiv.org/abs/2306.12736. Original paper copyright (c) 2023
   Alexandra Bünger, Roland Herzog, Andreas Naumann, and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2306_12736.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bayesian Posterior Covariance, Low-Rank Spectral Approximation, and Laplacian Prior

This module formalizes the Gaussian Bayesian inverse-problem framework, low-rank preconditioned
misfit Hessian spectral approximation, $M$-weighted square-root prior reformulation, and discrete
Laplacian-like prior covariance construction from `arXiv:2306.12736v1` (*Uncertainty Propagation of
Initial Conditions in Thermal Models* by Alexandra Bünger, Roland Herzog, Andreas Naumann, and
Martin Stoll):

1. Unnormalized and normalized multivariate Gaussian densities, additive-noise Bayes proportionality
   factorization, exact completion of the square around `mapEstimator`, unique global MAP
   minimizer/maximizer optimality, exact first and second Fréchet derivatives identifying `postCov`
   as the inverse Hessian of `negLogPostPotential`, and Loewner/nodal variance reduction.
2. Prior-preconditioned misfit Hessian factorization, the precision-weighted Hilbert-space adjoint
   `priorAdjoint`, existence of a full $\Gamma_{\mathrm{prior}}^{-1}$-orthonormal generalized
   eigenbasis, the Woodbury-spectral inverse formula, low-rank posterior covariance and nodal
   variance evaluation, and sharp spectral truncation error bounds.
3. Equivalence with the $M$-weighted square-root prior endomorphism formulation, three-way
   posterior covariance factorization, generalized eigenpair bijection, $M$-orthonormality and
   spectral decomposition equivalence, and exact equality of the resulting low-rank covariance and
   nodal variance approximations.
4. Scaling laws for the discrete Laplacian-like prior operator, unique calibration of the positive
   elliptic scale parameter from prescribed average nodal variance, multi-component block-diagonal
   Laplacian priors on `ThermalGalerkin`, and $M$-self-adjointness and $M$-positive-definiteness of
   the explicit square-root operator `laplacianPriorSqrt`.

## Main declarations

* `Papers.«arxiv-2306.12736».unnormGaussianPdf`, `Papers.«arxiv-2306.12736».gaussianPdf`,
  `Papers.«arxiv-2306.12736».negLogPostPotential`: unnormalized and normalized multivariate Gaussian
  densities and the negative log-posterior quadratic potential.
* `Papers.«arxiv-2306.12736».unnormGaussianPdf_mul_noise_eq_exp_negLogPostPotential`,
  `Papers.«arxiv-2306.12736».negLogPostPotential_eq_add_quad`,
  `Papers.«arxiv-2306.12736».unnormGaussianPdf_posterior_eq_div`,
  `Papers.«arxiv-2306.12736».negLogPostPotential_mapEstimator_le`,
  `Papers.«arxiv-2306.12736».negLogPostPotential_eq_at_mapEstimator_iff`,
  `Papers.«arxiv-2306.12736».unnormPostDensity_le_at_mapEstimator`,
  `Papers.«arxiv-2306.12736».unnormPostDensity_eq_at_mapEstimator_iff`: Bayes factorization,
  completion of the square, Gaussian posterior normalization, and unique global MAP optimality.
* `Papers.«arxiv-2306.12736».dotProductCLM`, `Papers.«arxiv-2306.12736».matrixBilinCLM`,
  `Papers.«arxiv-2306.12736».hasFDerivAt_negLogPostPotential`,
  `Papers.«arxiv-2306.12736».hasFDerivAt_fderiv_negLogPostPotential`,
  `Papers.«arxiv-2306.12736».hessianMatrix_negLogPostPotential_eq_and_inv`,
  `Papers.«arxiv-2306.12736».posSemidef_sub_postCov`,
  `Papers.«arxiv-2306.12736».nodalVariance_postCov_le`: Fréchet gradient, constant Hessian bilinear
  form, inverse-Hessian identity for `postCov`, and Loewner/nodal posterior variance reduction.
* `Papers.«arxiv-2306.12736».priorAdjoint`,
  `Papers.«arxiv-2306.12736».postCov_eq_inv_precondMisfit_mul`,
  `Papers.«arxiv-2306.12736».precondMisfit_mulVec_eq_smul_iff`,
  `Papers.«arxiv-2306.12736».genEigenvalue_nonneg_and_add_one_pos`,
  `Papers.«arxiv-2306.12736».exists_genEigenbasis_precondMisfit`,
  `Papers.«arxiv-2306.12736».inv_lowRank_add_one`,
  `Papers.«arxiv-2306.12736».inv_precondMisfit_add_one_eq`,
  `Papers.«arxiv-2306.12736».one_sub_lowRank_mul_prior_eq`,
  `Papers.«arxiv-2306.12736».nodalVariance_lowRankPostApprox`,
  `Papers.«arxiv-2306.12736».postCov_eq_full_spectral`,
  `Papers.«arxiv-2306.12736».nodalVariance_lowRankPostApprox_sub_postCov_bounds`: low-rank spectral
  approximation of `postCov` and sharp truncation bounds.
* `Papers.«arxiv-2306.12736».isSymm_prior_mul_inv_iff`,
  `Papers.«arxiv-2306.12736».inv_mul_transpose_eq_mul_inv_iff_mInner`,
  `Papers.«arxiv-2306.12736».postCov_squareRoot_three_forms`,
  `Papers.«arxiv-2306.12736».genEigenpair_iff_squareRoot`,
  `Papers.«arxiv-2306.12736».orthonormality_and_decomp_squareRoot`,
  `Papers.«arxiv-2306.12736».lowRankPostApprox_eq_squareRoot`: $M$-weighted square-root prior
  reformulation and exact low-rank variance equivalence.
* `Papers.«arxiv-2306.12736».laplacianEllipticOp_eq_smul`,
  `Papers.«arxiv-2306.12736».laplacianPriorCov_scale`,
  `Papers.«arxiv-2306.12736».existsUnique_pos_average_nodalVariance_laplacianPriorCov`,
  `Papers.«arxiv-2306.12736».ThermalGalerkin.componentLaplacianPrior`,
  `Papers.«arxiv-2306.12736».ThermalGalerkin.posDef_componentLaplacianPrior`,
  `Papers.«arxiv-2306.12736».laplacianPriorSqrt_properties`: Laplacian-like prior calibration,
  multi-component assembly, and explicit square-root operator properties.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.12736v1`):
* `\label{sec:posterior_covariance_matrix}`, `\label{eq:parameter_to_observable}`,
  `\label{eq:post_density}`, `\label{eq:prior_Gaussian}`, `\label{eq:noise_Gaussian}`:
  `unnormGaussianPdf`, `gaussianPdf`, `negLogPostPotential`,
  `unnormGaussianPdf_mul_noise_eq_exp_negLogPostPotential`,
  `unnormGaussianPdf_posterior_eq_div`.
* `\label{eq:map}`, `\label{eq:post_covar}`, `\label{eq:post_variance}`:
  `postPrecision_mulVec_mapEstimator`, `negLogPostPotential_eq_add_quad`,
  `negLogPostPotential_mapEstimator_le`, `negLogPostPotential_eq_at_mapEstimator_iff`,
  `unnormPostDensity_le_at_mapEstimator`, `unnormPostDensity_eq_at_mapEstimator_iff`,
  `dotProductCLM`, `matrixBilinCLM`, `hasFDerivAt_negLogPostPotential`,
  `fderiv_negLogPostPotential`, `hasFDerivAt_fderiv_negLogPostPotential`,
  `fderiv_fderiv_negLogPostPotential`, `hessianMatrix_negLogPostPotential_eq_and_inv`,
  `posSemidef_sub_postCov`, `nodalVariance_postCov_le`.
* `\label{subsection:Low-rank_approximation}`, `\label{eq:HmisApprox}`, `\label{eq:hMis:genEig}`,
  `\label{eq:gammaPostInverse}`,
  `\label{eq:evaluation_of_diagonal_entries_of_posterior_covariance}`:
  `postCov_eq_inv_precondMisfit_mul`, `priorAdjoint`, `mInner_prior_inv_mulVec_eq_dotProduct`,
  `precondMisfit_mulVec_eq_smul_iff`, `genEigenvalue_nonneg_and_add_one_pos`,
  `exists_genEigenbasis_precondMisfit`, `inv_lowRank_add_one`, `inv_precondMisfit_add_one_eq`,
  `one_sub_lowRank_mul_prior_eq`, `nodalVariance_lowRankPostApprox`, `postCov_eq_full_spectral`,
  `prior_eq_mul_transpose_of_orth`, `nodalVariance_lowRankPostApprox_sub_postCov_bounds`.
* `\label{eq:rootO}`, `\label{eq:hMis:genEigO}`, `\label{eq:hMis:genEigO:decomposition}`,
  `\label{eq:evaluation_of_diagonal_entries_of_posterior_covarianceO}`:
  `isSymm_prior_mul_inv_iff`, `inv_mul_transpose_eq_mul_inv_iff_mInner`,
  `postCov_squareRoot_three_forms`, `genEigenpair_iff_squareRoot`,
  `orthonormality_and_decomp_squareRoot`, `lowRankPostApprox_eq_squareRoot`.
* `\label{sec:prior_selection}`, `\label{eq:prior:discretePDE}`:
  `laplacianEllipticOp_eq_smul`, `laplacianPriorCov_scale`,
  `existsUnique_pos_average_nodalVariance_laplacianPriorCov`,
  `ThermalGalerkin.componentLaplacianPrior`, `ThermalGalerkin.posDef_componentLaplacianPrior`,
  `laplacianPriorSqrt_properties`.
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2306_12736

/-! ### 1. Gaussian Densities, Bayes Factorization, MAP Optimality, and Fréchet Hessian -/

section GaussianDensities

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Unnormalized Gaussian density $\exp(-\frac{1}{2} \|p - \mu\|_{\Gamma^{-1}}^2)$ with covariance
matrix `Γ` and mean vector `mu`. -/
noncomputable def unnormGaussianPdf (Γ : Matrix n n ℝ) (mu p : n → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * mInner Γ⁻¹ (p - mu) (p - mu))

/-- Definitional unfolding of `unnormGaussianPdf`. -/
theorem unnormGaussianPdf_def (Γ : Matrix n n ℝ) (mu p : n → ℝ) :
    unnormGaussianPdf Γ mu p =
      Real.exp (-(1 / 2 : ℝ) * mInner Γ⁻¹ (p - mu) (p - mu)) := by rfl

@[simp, grind =]
theorem unnormGaussianPdf_self (Γ : Matrix n n ℝ) (mu : n → ℝ) :
    unnormGaussianPdf Γ mu mu = 1 := by simp [unnormGaussianPdf_def]

/-- Strict positivity of `unnormGaussianPdf Γ mu p`. -/
theorem unnormGaussianPdf_pos (Γ : Matrix n n ℝ) (mu p : n → ℝ) :
    0 < unnormGaussianPdf Γ mu p := by
  rw [unnormGaussianPdf_def]; exact Real.exp_pos _

/-- Normalized multivariate Gaussian probability density function
$((2\pi)^{|n|})^{-1/2} (\det \Gamma)^{-1/2} \exp(-\frac{1}{2} \|p - \mu\|_{\Gamma^{-1}}^2)$. -/
noncomputable def gaussianPdf (Γ : Matrix n n ℝ) (mu p : n → ℝ) : ℝ :=
  ((2 * Real.pi) ^ (Fintype.card n : ℝ))⁻¹.sqrt * (Real.sqrt Γ.det)⁻¹ *
    unnormGaussianPdf Γ mu p

/-- Definitional unfolding of `gaussianPdf`. -/
theorem gaussianPdf_def (Γ : Matrix n n ℝ) (mu p : n → ℝ) :
    gaussianPdf Γ mu p =
      ((2 * Real.pi) ^ (Fintype.card n : ℝ))⁻¹.sqrt * (Real.sqrt Γ.det)⁻¹ *
        unnormGaussianPdf Γ mu p := by rfl

/-- Strict positivity of the normalized Gaussian density `gaussianPdf Γ mu p` when `Γ` is positive
definite. -/
theorem gaussianPdf_pos {Γ : Matrix n n ℝ} (hΓ : Γ.PosDef) (mu p : n → ℝ) :
    0 < gaussianPdf Γ mu p := by
  rw [gaussianPdf_def]
  have hpi : 0 < (2 * Real.pi) ^ (Fintype.card n : ℝ) :=
    Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (inv_pos.mpr hpi))
    (inv_pos.mpr (Real.sqrt_pos.mpr hΓ.det_pos))) (unnormGaussianPdf_pos Γ mu p)

end GaussianDensities

section PosteriorMAPAndHessian

variable {mo np : Type*} [Fintype mo] [DecidableEq mo] [Fintype np] [DecidableEq np]

/-- Negative log-posterior quadratic potential
$J(p) = \frac{1}{2}(\|p - \bar{p}_{\mathrm{prior}}\|_{\Gamma_{\mathrm{prior}}^{-1}}^2 +
\|y - F p - f_0 - \bar{e}\|_{\Gamma_{\mathrm{noise}}^{-1}}^2)$ for an affine parameter-to-observable
map $f(p) = F p + f_0$. -/
noncomputable def negLogPostPotential (Γprior : Matrix np np ℝ) (F : Matrix mo np ℝ)
    (Γnoise : Matrix mo mo ℝ) (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (mInner Γprior⁻¹ (p - pBar) (p - pBar) +
    mInner Γnoise⁻¹ (y - F *ᵥ p - f0 - eBar) (y - F *ᵥ p - f0 - eBar))

/-- Definitional unfolding of `negLogPostPotential`. -/
theorem negLogPostPotential_def (Γprior : Matrix np np ℝ) (F : Matrix mo np ℝ)
    (Γnoise : Matrix mo mo ℝ) (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    negLogPostPotential Γprior F Γnoise pBar y f0 eBar p =
      (1 / 2 : ℝ) * (mInner Γprior⁻¹ (p - pBar) (p - pBar) +
        mInner Γnoise⁻¹ (y - F *ᵥ p - f0 - eBar) (y - F *ᵥ p - f0 - eBar)) := by rfl

/-- Additive-noise Bayes proportionality factorization: the product of the unnormalized Gaussian
prior density at `p` and the unnormalized Gaussian noise density evaluated at the residual
`y - (F *ᵥ p + f0)` equals `Real.exp (- negLogPostPotential Γprior F Γnoise pBar y f0 eBar p)`. -/
theorem unnormGaussianPdf_mul_noise_eq_exp_negLogPostPotential
    (Γprior : Matrix np np ℝ) (F : Matrix mo np ℝ) (Γnoise : Matrix mo mo ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    unnormGaussianPdf Γprior pBar p * unnormGaussianPdf Γnoise eBar (y - (F *ᵥ p + f0)) =
      Real.exp (-negLogPostPotential Γprior F Γnoise pBar y f0 eBar p) := by
  rw [unnormGaussianPdf_def, unnormGaussianPdf_def, ← Real.exp_add, negLogPostPotential_def]
  congr 1
  rw [show y - (F *ᵥ p + f0) - eBar = y - F *ᵥ p - f0 - eBar by abel]; ring

private lemma mInner_sub_left {n : Type*} [Fintype n] (M : Matrix n n ℝ) (u₁ u₂ v : n → ℝ) :
    mInner M (u₁ - u₂) v = mInner M u₁ v - mInner M u₂ v := by
  rw [sub_eq_add_neg, mInner_add_left, ← neg_one_smul ℝ u₂, mInner_smul_left]; ring

private lemma mInner_sub_right {n : Type*} [Fintype n] (M : Matrix n n ℝ) (u v₁ v₂ : n → ℝ) :
    mInner M u (v₁ - v₂) = mInner M u v₁ - mInner M u v₂ := by
  rw [sub_eq_add_neg, mInner_add_right, ← neg_one_smul ℝ v₂, mInner_smul_right]; ring

private lemma mInner_add_self_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (u v : n → ℝ) :
    mInner M (u + v) (u + v) = mInner M u u + 2 * mInner M u v + mInner M v v := by
  rw [mInner_add_left, mInner_add_right, mInner_add_right, mInner_symm hM v u]; ring

private lemma mInner_sub_self_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (u v : n → ℝ) :
    mInner M (u - v) (u - v) = mInner M u u - 2 * mInner M u v + mInner M v v := by
  rw [mInner_sub_left, mInner_sub_right, mInner_sub_right, mInner_symm hM v u]; ring

omit [DecidableEq np] in
private lemma mInner_misfitHessian (F : Matrix mo np ℝ) (Γnoise : Matrix mo mo ℝ)
    (u v : np → ℝ) :
    mInner (misfitHessian F Γnoise) u v = mInner Γnoise⁻¹ (F *ᵥ u) (F *ᵥ v) := by
  rw [mInner_def, mInner_def, misfitHessian_def, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Normal-equation characterization of the MAP estimator:
$\Gamma_{\mathrm{post}}^{-1} \bar{p}_{\mathrm{post}} =
\Gamma_{\mathrm{prior}}^{-1}\bar{p}_{\mathrm{prior}} +
F^{\mathsf{T}}\Gamma_{\mathrm{noise}}^{-1}(y - f_0 - \bar{e})$. -/
theorem postPrecision_mulVec_mapEstimator {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosSemidef) (F : Matrix mo np ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) :
    postPrecision Γprior F Γnoise *ᵥ mapEstimator Γprior F Γnoise pBar y f0 eBar =
      Γprior⁻¹ *ᵥ pBar + Fᵀ *ᵥ (Γnoise⁻¹ *ᵥ (y - f0 - eBar)) := by
  have hdet : IsUnit (postPrecision Γprior F Γnoise).det :=
    isUnit_iff_ne_zero.mpr (posDef_postPrecision hprior hnoise F).det_pos.ne'
  rw [mapEstimator_def, postCov_def, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- Exact completion of the square for the negative log-posterior potential around the MAP
estimator: $J(p) = J(\bar{p}_{\mathrm{post}}) +
\frac{1}{2}\|p - \bar{p}_{\mathrm{post}}\|_{\Gamma_{\mathrm{post}}^{-1}}^2$. -/
theorem negLogPostPotential_eq_add_quad {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    negLogPostPotential Γprior F Γnoise pBar y f0 eBar p =
      negLogPostPotential Γprior F Γnoise pBar y f0 eBar
        (mapEstimator Γprior F Γnoise pBar y f0 eBar) +
        (1 / 2 : ℝ) * mInner (postPrecision Γprior F Γnoise)
          (p - mapEstimator Γprior F Γnoise pBar y f0 eBar)
          (p - mapEstimator Γprior F Γnoise pBar y f0 eBar) := by
  set pMap := mapEstimator Γprior F Γnoise pBar y f0 eBar
  set δ := p - pMap
  set rMap := y - F *ᵥ pMap - f0 - eBar
  have hp_split : p - pBar = (pMap - pBar) + δ := by simp [δ]
  have hr_split : y - F *ᵥ p - f0 - eBar = rMap - F *ᵥ δ := by
    have hFp : F *ᵥ p = F *ᵥ pMap + F *ᵥ δ := by rw [← mulVec_add]; congr 1; simp [δ]
    rw [hFp]; simp only [rMap]; abel
  have hprior_inv_symm : Γprior⁻¹.IsSymm := hprior.inv.isHermitian.isSymm
  have hnoise_inv_symm : Γnoise⁻¹.IsSymm := hnoise.inv.isHermitian.isSymm
  have h1 := mInner_add_self_symm hprior_inv_symm (pMap - pBar) δ
  have h2 := mInner_sub_self_symm hnoise_inv_symm rMap (F *ᵥ δ)
  have hquad : mInner (postPrecision Γprior F Γnoise) δ δ =
      mInner Γprior⁻¹ δ δ + mInner Γnoise⁻¹ (F *ᵥ δ) (F *ᵥ δ) := by
    rw [postPrecision_def, mInner_def, add_mulVec, dotProduct_add, ← mInner_def,
      ← mInner_def, mInner_misfitHessian, add_comm]
  have hlin : mInner Γprior⁻¹ (pMap - pBar) δ - mInner Γnoise⁻¹ rMap (F *ᵥ δ) = 0 := by
    rw [mInner_symm hprior_inv_symm (pMap - pBar) δ, mInner_symm hnoise_inv_symm rMap (F *ᵥ δ)]
    have hFadj : mInner Γnoise⁻¹ (F *ᵥ δ) rMap = δ ⬝ᵥ (Fᵀ *ᵥ (Γnoise⁻¹ *ᵥ rMap)) := by
      rw [mInner_def, dotProduct_comm, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
    rw [hFadj, mInner_def, mulVec_sub]
    have hnorm := postPrecision_mulVec_mapEstimator hprior hnoise.posSemidef F pBar y f0 eBar
    have hr_expand : Fᵀ *ᵥ (Γnoise⁻¹ *ᵥ rMap) =
        Fᵀ *ᵥ (Γnoise⁻¹ *ᵥ (y - f0 - eBar)) - misfitHessian F Γnoise *ᵥ pMap := by
      rw [show rMap = (y - f0 - eBar) - F *ᵥ pMap by simp only [rMap]; abel,
        mulVec_sub, mulVec_sub, misfitHessian_def, ← mulVec_mulVec, ← mulVec_mulVec]
    have hzero_vec : (Γprior⁻¹ *ᵥ pMap - Γprior⁻¹ *ᵥ pBar) - Fᵀ *ᵥ (Γnoise⁻¹ *ᵥ rMap) = 0 := by
      rw [hr_expand]
      rw [show postPrecision Γprior F Γnoise *ᵥ pMap =
        misfitHessian F Γnoise *ᵥ pMap + Γprior⁻¹ *ᵥ pMap by rw [postPrecision_def, add_mulVec]]
        at hnorm
      ext i; have hi := congrFun hnorm i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith
    rw [← dotProduct_sub, hzero_vec, dotProduct_zero]
  rw [negLogPostPotential_def, negLogPostPotential_def, hp_split, hr_split, h1, h2, hquad]
  linarith

/-- Normalized posterior Gaussian identity: dividing the unnormalized joint likelihood-prior
product at `p` by its value at `mapEstimator` yields the unnormalized posterior Gaussian density
`unnormGaussianPdf (postCov Γprior F Γnoise) (mapEstimator ...) p`. -/
theorem unnormGaussianPdf_posterior_eq_div {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    (unnormGaussianPdf Γprior pBar p * unnormGaussianPdf Γnoise eBar (y - (F *ᵥ p + f0))) /
      Real.exp (-negLogPostPotential Γprior F Γnoise pBar y f0 eBar
        (mapEstimator Γprior F Γnoise pBar y f0 eBar)) =
      unnormGaussianPdf (postCov Γprior F Γnoise)
        (mapEstimator Γprior F Γnoise pBar y f0 eBar) p := by
  have hdet : IsUnit (postPrecision Γprior F Γnoise).det :=
    isUnit_iff_ne_zero.mpr (posDef_postPrecision hprior hnoise.posSemidef F).det_pos.ne'
  rw [unnormGaussianPdf_mul_noise_eq_exp_negLogPostPotential,
    negLogPostPotential_eq_add_quad hprior hnoise F pBar y f0 eBar p,
    ← Real.exp_sub, unnormGaussianPdf_def, postCov_def, nonsing_inv_nonsing_inv _ hdet]
  congr 1; ring

/-- Global optimality of `mapEstimator` as a minimizer of `negLogPostPotential`. -/
theorem negLogPostPotential_mapEstimator_le {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    negLogPostPotential Γprior F Γnoise pBar y f0 eBar
        (mapEstimator Γprior F Γnoise pBar y f0 eBar) ≤
      negLogPostPotential Γprior F Γnoise pBar y f0 eBar p := by
  rw [negLogPostPotential_eq_add_quad hprior hnoise F pBar y f0 eBar p]
  have hnn := mInner_self_nonneg (posDef_postPrecision hprior hnoise.posSemidef F).posSemidef
    (p - mapEstimator Γprior F Γnoise pBar y f0 eBar)
  linarith

/-- Unique global minimizer characterization of `mapEstimator` for `negLogPostPotential`. -/
theorem negLogPostPotential_eq_at_mapEstimator_iff
    {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    negLogPostPotential Γprior F Γnoise pBar y f0 eBar p =
      negLogPostPotential Γprior F Γnoise pBar y f0 eBar
        (mapEstimator Γprior F Γnoise pBar y f0 eBar) ↔
      p = mapEstimator Γprior F Γnoise pBar y f0 eBar := by
  refine ⟨fun heq ↦ ?_, fun hp ↦ hp ▸ rfl⟩
  rw [negLogPostPotential_eq_add_quad hprior hnoise F pBar y f0 eBar p] at heq
  by_contra hne
  have hpos := mInner_self_pos (posDef_postPrecision hprior hnoise.posSemidef F)
    (sub_ne_zero.mpr hne)
  linarith

/-- Global optimality of `mapEstimator` as a maximizer of the unnormalized posterior density. -/
theorem unnormPostDensity_le_at_mapEstimator {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    unnormGaussianPdf Γprior pBar p * unnormGaussianPdf Γnoise eBar (y - (F *ᵥ p + f0)) ≤
      unnormGaussianPdf Γprior pBar (mapEstimator Γprior F Γnoise pBar y f0 eBar) *
        unnormGaussianPdf Γnoise eBar
          (y - (F *ᵥ mapEstimator Γprior F Γnoise pBar y f0 eBar + f0)) := by
  rw [unnormGaussianPdf_mul_noise_eq_exp_negLogPostPotential,
    unnormGaussianPdf_mul_noise_eq_exp_negLogPostPotential]
  exact Real.exp_le_exp.mpr
    (neg_le_neg (negLogPostPotential_mapEstimator_le hprior hnoise F pBar y f0 eBar p))

/-- Unique global maximizer characterization of `mapEstimator` for the unnormalized posterior
density. -/
theorem unnormPostDensity_eq_at_mapEstimator_iff
    {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    unnormGaussianPdf Γprior pBar p * unnormGaussianPdf Γnoise eBar (y - (F *ᵥ p + f0)) =
      unnormGaussianPdf Γprior pBar (mapEstimator Γprior F Γnoise pBar y f0 eBar) *
        unnormGaussianPdf Γnoise eBar
          (y - (F *ᵥ mapEstimator Γprior F Γnoise pBar y f0 eBar + f0)) ↔
      p = mapEstimator Γprior F Γnoise pBar y f0 eBar := by
  rw [unnormGaussianPdf_mul_noise_eq_exp_negLogPostPotential,
    unnormGaussianPdf_mul_noise_eq_exp_negLogPostPotential, Real.exp_eq_exp, neg_inj]
  exact negLogPostPotential_eq_at_mapEstimator_iff hprior hnoise F pBar y f0 eBar p

omit [Fintype mo] [DecidableEq mo] [DecidableEq np] in
/-- Continuous linear functional `h ↦ h ⬝ᵥ v` on `np → ℝ` represented by inner product with `v`. -/
noncomputable def dotProductCLM (v : np → ℝ) : (np → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ h ⬝ᵥ v
      map_add' := fun h₁ h₂ ↦ add_dotProduct h₁ h₂ v
      map_smul' := fun r h ↦ by simp [smul_dotProduct] }

omit [Fintype mo] [DecidableEq mo] [DecidableEq np] in
/-- Definitional unfolding of `dotProductCLM`. -/
theorem dotProductCLM_def (v : np → ℝ) :
    dotProductCLM v =
      LinearMap.toContinuousLinearMap
        { toFun := fun h ↦ h ⬝ᵥ v
          map_add' := fun h₁ h₂ ↦ add_dotProduct h₁ h₂ v
          map_smul' := fun r h ↦ by simp [smul_dotProduct] } := by rfl

omit [Fintype mo] [DecidableEq mo] [DecidableEq np] in
@[simp, grind =]
theorem dotProductCLM_apply (v h : np → ℝ) : dotProductCLM v h = h ⬝ᵥ v := by rfl

omit [Fintype mo] [DecidableEq mo] [DecidableEq np] in
/-- Continuous bilinear form `(h₁, h₂) ↦ h₁ ⬝ᵥ (H *ᵥ h₂)` induced by a matrix `H`. -/
noncomputable def matrixBilinCLM (H : Matrix np np ℝ) :
    (np → ℝ) →L[ℝ] (np → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h₂ ↦ dotProductCLM (H *ᵥ h₂)
      map_add' := fun u v ↦ by ext h₁; simp [mulVec_add, dotProduct_add]
      map_smul' := fun r u ↦ by ext h₁; simp [mulVec_smul, dotProduct_smul] }

omit [Fintype mo] [DecidableEq mo] [DecidableEq np] in
/-- Definitional unfolding of `matrixBilinCLM`. -/
theorem matrixBilinCLM_def (H : Matrix np np ℝ) :
    matrixBilinCLM H =
      LinearMap.toContinuousLinearMap
        { toFun := fun h₂ ↦ dotProductCLM (H *ᵥ h₂)
          map_add' := fun u v ↦ by ext h₁; simp [mulVec_add, dotProduct_add]
          map_smul' := fun r u ↦ by ext h₁; simp [mulVec_smul, dotProduct_smul] } := by rfl

omit [Fintype mo] [DecidableEq mo] [DecidableEq np] in
@[simp, grind =]
theorem matrixBilinCLM_apply (H : Matrix np np ℝ) (h₂ h₁ : np → ℝ) :
    matrixBilinCLM H h₂ h₁ = h₁ ⬝ᵥ (H *ᵥ h₂) := by rfl

omit [Fintype mo] [DecidableEq mo] [DecidableEq np] in
private lemma hasFDerivAt_half_mInner_sub {H : Matrix np np ℝ} (hH : H.IsSymm)
    (c p : np → ℝ) :
    HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * mInner H (x - c) (x - c))
      (dotProductCLM (H *ᵥ (p - c))) p := by
  let B : (np → ℝ) →L[ℝ] (np → ℝ) →L[ℝ] ℝ := matrixBilinCLM H
  have hsub : HasFDerivAt (fun x : np → ℝ ↦ x - c) (ContinuousLinearMap.id ℝ (np → ℝ)) p :=
    (hasFDerivAt_id p).sub_const c
  have hbil := (B.hasFDerivAt_of_bilinear hsub hsub).const_smul (1 / 2 : ℝ)
  have hfun : ((1 / 2 : ℝ) • fun y : np → ℝ ↦ B (y - c) (y - c)) =
      (fun x ↦ (1 / 2 : ℝ) * mInner H (x - c) (x - c)) := by
    ext x; simp only [Pi.smul_apply, B, matrixBilinCLM_apply, mInner_def, smul_eq_mul]
  rw [hfun] at hbil
  refine hbil.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, B, matrixBilinCLM_apply, dotProductCLM_apply, smul_eq_mul]
  have hsym : (p - c) ⬝ᵥ (H *ᵥ h) = h ⬝ᵥ (H *ᵥ (p - c)) := by
    rw [← mInner_def, ← mInner_def, mInner_symm hH]
  linarith

/-- Exact Fréchet derivative of `negLogPostPotential` at `p`: its Riesz gradient vector is
`postPrecision Γprior F Γnoise *ᵥ (p - mapEstimator Γprior F Γnoise pBar y f0 eBar)`. -/
theorem hasFDerivAt_negLogPostPotential {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    HasFDerivAt (negLogPostPotential Γprior F Γnoise pBar y f0 eBar)
      (dotProductCLM
        (postPrecision Γprior F Γnoise *ᵥ
          (p - mapEstimator Γprior F Γnoise pBar y f0 eBar))) p := by
  have hfun : negLogPostPotential Γprior F Γnoise pBar y f0 eBar =
      fun x ↦ negLogPostPotential Γprior F Γnoise pBar y f0 eBar
        (mapEstimator Γprior F Γnoise pBar y f0 eBar) +
        (1 / 2 : ℝ) * mInner (postPrecision Γprior F Γnoise)
          (x - mapEstimator Γprior F Γnoise pBar y f0 eBar)
          (x - mapEstimator Γprior F Γnoise pBar y f0 eBar) :=
    funext (negLogPostPotential_eq_add_quad hprior hnoise F pBar y f0 eBar)
  rw [hfun]
  exact (hasFDerivAt_half_mInner_sub
    (isSymm_postPrecision hprior.isHermitian.isSymm hnoise.isHermitian.isSymm F)
    (mapEstimator Γprior F Γnoise pBar y f0 eBar) p).const_add _

/-- First Fréchet derivative `fderiv ℝ (negLogPostPotential ...)` evaluated at `p`. -/
theorem fderiv_negLogPostPotential {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    fderiv ℝ (negLogPostPotential Γprior F Γnoise pBar y f0 eBar) p =
      dotProductCLM
        (postPrecision Γprior F Γnoise *ᵥ
          (p - mapEstimator Γprior F Γnoise pBar y f0 eBar)) :=
  (hasFDerivAt_negLogPostPotential hprior hnoise F pBar y f0 eBar p).fderiv

/-- Exact second Fréchet derivative (Hessian bilinear form) of `negLogPostPotential`: the map
`p ↦ fderiv ℝ (negLogPostPotential ...) p` has constant Fréchet derivative
`matrixBilinCLM (postPrecision Γprior F Γnoise)`, i.e., `(h₂, h₁) ↦ h₁ ⬝ᵥ (Γpost⁻¹ *ᵥ h₂)`. -/
theorem hasFDerivAt_fderiv_negLogPostPotential
    {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    HasFDerivAt (fderiv ℝ (negLogPostPotential Γprior F Γnoise pBar y f0 eBar))
      (matrixBilinCLM (postPrecision Γprior F Γnoise)) p := by
  have hfun : fderiv ℝ (negLogPostPotential Γprior F Γnoise pBar y f0 eBar) =
      fun x ↦ matrixBilinCLM (postPrecision Γprior F Γnoise)
        (x - mapEstimator Γprior F Γnoise pBar y f0 eBar) := by
    ext x h; rw [fderiv_negLogPostPotential hprior hnoise F pBar y f0 eBar x]; rfl
  rw [hfun]
  have hclm := (matrixBilinCLM (postPrecision Γprior F Γnoise)).hasFDerivAt (x :=
    p - mapEstimator Γprior F Γnoise pBar y f0 eBar)
  have hsub : HasFDerivAt (fun x : np → ℝ ↦ x - mapEstimator Γprior F Γnoise pBar y f0 eBar)
      (ContinuousLinearMap.id ℝ (np → ℝ)) p :=
    (hasFDerivAt_id p).sub_const _
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hclm.comp p hsub

/-- Second Fréchet derivative `fderiv ℝ (fderiv ℝ (negLogPostPotential ...)) p` equals the constant
bilinear form `matrixBilinCLM (postPrecision Γprior F Γnoise)`. -/
theorem fderiv_fderiv_negLogPostPotential
    {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    fderiv ℝ (fderiv ℝ (negLogPostPotential Γprior F Γnoise pBar y f0 eBar)) p =
      matrixBilinCLM (postPrecision Γprior F Γnoise) :=
  (hasFDerivAt_fderiv_negLogPostPotential hprior hnoise F pBar y f0 eBar p).fderiv

/-- Coordinate Hessian matrix of `negLogPostPotential` extracted from its second Fréchet derivative
on standard basis vectors `Pi.single i 1`, `Pi.single j 1`, and its inverse equals `postCov`. -/
theorem hessianMatrix_negLogPostPotential_eq_and_inv
    {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ)
    (pBar : np → ℝ) (y f0 eBar : mo → ℝ) (p : np → ℝ) :
    (Matrix.of fun i j : np ↦
        fderiv ℝ (fderiv ℝ (negLogPostPotential Γprior F Γnoise pBar y f0 eBar)) p
          (Pi.single j 1) (Pi.single i 1)) =
      postPrecision Γprior F Γnoise ∧
    (Matrix.of fun i j : np ↦
        fderiv ℝ (fderiv ℝ (negLogPostPotential Γprior F Γnoise pBar y f0 eBar)) p
          (Pi.single j 1) (Pi.single i 1))⁻¹ =
      postCov Γprior F Γnoise := by
  have hH : (Matrix.of fun i j : np ↦
      fderiv ℝ (fderiv ℝ (negLogPostPotential Γprior F Γnoise pBar y f0 eBar)) p
        (Pi.single j 1) (Pi.single i 1)) = postPrecision Γprior F Γnoise := by
    ext i j
    rw [of_apply, fderiv_fderiv_negLogPostPotential hprior hnoise F pBar y f0 eBar p,
      matrixBilinCLM_apply, mulVec_single_one, single_dotProduct, one_mul, col_apply]
  exact ⟨hH, by rw [hH, ← postCov_def]⟩

/-- Loewner order variance reduction: `Γprior - postCov Γprior F Γnoise` is positive semidefinite
whenever `Γprior` and `Γnoise` are positive definite. -/
theorem posSemidef_sub_postCov {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ) :
    (Γprior - postCov Γprior F Γnoise).PosSemidef := by
  set P := postPrecision Γprior F Γnoise
  have hprior_unit : IsUnit Γprior.det := isUnit_iff_ne_zero.mpr hprior.det_pos.ne'
  have hP_pd : P.PosDef := posDef_postPrecision hprior hnoise.posSemidef F
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_pd.det_pos.ne'
  have hPinv_symm : P⁻¹.IsSymm := hP_pd.inv.isHermitian.isSymm
  have hH_psd : (misfitHessian F Γnoise).PosSemidef := posSemidef_misfitHessian F hnoise.posSemidef
  have h1 : Γprior - P⁻¹ = Γprior * misfitHessian F Γnoise * P⁻¹ := by
    have hPM : P - Γprior⁻¹ = misfitHessian F Γnoise := by
      rw [show P = postPrecision Γprior F Γnoise from rfl, postPrecision_def, add_sub_cancel_right]
    rw [← hPM, Matrix.mul_sub, mul_nonsing_inv _ hprior_unit, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ hP_unit, Matrix.mul_one]
  have hfac : Γprior - postCov Γprior F Γnoise =
      P⁻¹ * misfitHessian F Γnoise * P⁻¹ +
        P⁻¹ * (misfitHessian F Γnoise * Γprior * misfitHessian F Γnoise) * P⁻¹ := by
    rw [postCov_def, show (postPrecision Γprior F Γnoise)⁻¹ = P⁻¹ from rfl, h1]
    conv_lhs =>
      rw [show Γprior = P⁻¹ * P * Γprior by rw [nonsing_inv_mul _ hP_unit, Matrix.one_mul]]
    have hPdef : P = misfitHessian F Γnoise + Γprior⁻¹ := postPrecision_def Γprior F Γnoise
    calc (P⁻¹ * P * Γprior) * misfitHessian F Γnoise * P⁻¹
        = P⁻¹ * ((misfitHessian F Γnoise + Γprior⁻¹) * Γprior * misfitHessian F Γnoise) * P⁻¹ := by
            rw [← hPdef]; simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (misfitHessian F Γnoise * Γprior * misfitHessian F Γnoise +
            misfitHessian F Γnoise) * P⁻¹ := by
            rw [Matrix.add_mul, nonsing_inv_mul _ hprior_unit, Matrix.add_mul, Matrix.one_mul]
      _ = P⁻¹ * misfitHessian F Γnoise * P⁻¹ +
            P⁻¹ * (misfitHessian F Γnoise * Γprior * misfitHessian F Γnoise) * P⁻¹ := by
            rw [Matrix.mul_add, Matrix.add_mul, add_comm]
  rw [hfac]
  have hterm1 : (P⁻¹ * misfitHessian F Γnoise * P⁻¹).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial, hPinv_symm.eq] using
      hH_psd.conjTranspose_mul_mul_same P⁻¹
  have hmid : (misfitHessian F Γnoise * Γprior * misfitHessian F Γnoise).PosSemidef := by
    have hH_symm := isSymm_misfitHessian F hnoise.isHermitian.isSymm
    simpa [conjTranspose_eq_transpose_of_trivial, hH_symm.eq] using
      hprior.posSemidef.conjTranspose_mul_mul_same (misfitHessian F Γnoise)
  have hterm2 :
      (P⁻¹ * (misfitHessian F Γnoise * Γprior * misfitHessian F Γnoise) * P⁻¹).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial, hPinv_symm.eq] using
      hmid.conjTranspose_mul_mul_same P⁻¹
  exact hterm1.add hterm2

/-- Nodal posterior variance bound: at every spatial node `k`, the posterior nodal variance does not
exceed the prior nodal variance. -/
theorem nodalVariance_postCov_le {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (hnoise : Γnoise.PosDef) (F : Matrix mo np ℝ) (k : np) :
    nodalVariance (postCov Γprior F Γnoise) k ≤ nodalVariance Γprior k := by
  have hnn := nodalVariance_nonneg (posSemidef_sub_postCov hprior hnoise F) k
  rw [nodalVariance_apply] at hnn ⊢
  rw [nodalVariance_apply]; rw [Matrix.sub_apply] at hnn; linarith

end PosteriorMAPAndHessian

/-! ### 2. Low-Rank Spectral Approximation of the Posterior Covariance -/

section LowRankApproximation

section PreconditionedMisfit

variable {mo np idx : Type*} [Fintype np] [DecidableEq np]

/-- Prior-preconditioned factorization of the posterior covariance matrix:
$\Gamma_{\mathrm{post}} = (\Gamma_{\mathrm{prior}} \mathcal{H}_{\mathrm{misfit}} + I)^{-1}
\Gamma_{\mathrm{prior}}$ when $\det \Gamma_{\mathrm{prior}}$ is a unit. -/
theorem postCov_eq_inv_precondMisfit_mul [Fintype mo] [DecidableEq mo]
    {Γprior : Matrix np np ℝ} (hprior : IsUnit Γprior.det)
    (F : Matrix mo np ℝ) (Γnoise : Matrix mo mo ℝ) :
    postCov Γprior F Γnoise = (Γprior * misfitHessian F Γnoise + 1)⁻¹ * Γprior := by
  have hfac : Γprior * postPrecision Γprior F Γnoise = Γprior * misfitHessian F Γnoise + 1 := by
    rw [postPrecision_def, Matrix.mul_add, mul_nonsing_inv _ hprior]
  rw [← hfac, Matrix.mul_inv_rev, postCov_def, Matrix.mul_assoc, nonsing_inv_mul _ hprior,
    Matrix.mul_one]

/-- Hilbert-space adjoint $V^{\dagger} = V^{\mathsf{T}} \Gamma_{\mathrm{prior}}^{-1}$ with respect
to the precision inner product $\langle \cdot, \cdot \rangle_{\Gamma_{\mathrm{prior}}^{-1}}$ and
the standard Euclidean inner product on the reduced mode space `idx → ℝ`. -/
noncomputable def priorAdjoint (Γprior : Matrix np np ℝ) (Vr : Matrix np idx ℝ) :
    Matrix idx np ℝ :=
  Vrᵀ * Γprior⁻¹

/-- Definitional unfolding of `priorAdjoint`. -/
theorem priorAdjoint_def (Γprior : Matrix np np ℝ) (Vr : Matrix np idx ℝ) :
    priorAdjoint Γprior Vr = Vrᵀ * Γprior⁻¹ := by rfl

@[simp, grind =]
theorem priorAdjoint_apply (Γprior : Matrix np np ℝ) (Vr : Matrix np idx ℝ) (j : idx) (i : np) :
    priorAdjoint Γprior Vr j i = (Vrᵀ * Γprior⁻¹) j i := by rfl

/-- Adjointness property of `priorAdjoint`: for any `Γprior`,
$\langle V_r c, u \rangle_{\Gamma_{\mathrm{prior}}^{-1}} = c \cdot (V_r^{\dagger} u)$. -/
theorem mInner_prior_inv_mulVec_eq_dotProduct [Fintype idx]
    (Γprior : Matrix np np ℝ) (Vr : Matrix np idx ℝ)
    (c : idx → ℝ) (u : np → ℝ) :
    mInner Γprior⁻¹ (Vr *ᵥ c) u = c ⬝ᵥ (priorAdjoint Γprior Vr *ᵥ u) := by
  rw [mInner_def, priorAdjoint_def, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec,
    mulVec_transpose, dotProduct_comm]

/-- Equivalence between the preconditioned misfit eigenvalue problem
$\Gamma_{\mathrm{prior}} \mathcal{H}_{\mathrm{misfit}} v = \lambda v$ and the symmetric generalized
eigenvalue problem $\mathcal{H}_{\mathrm{misfit}} v = \lambda \Gamma_{\mathrm{prior}}^{-1} v$. -/
theorem precondMisfit_mulVec_eq_smul_iff {Γprior Hmis : Matrix np np ℝ}
    (hprior : IsUnit Γprior.det) (v : np → ℝ) (lam : ℝ) :
    (Γprior * Hmis) *ᵥ v = lam • v ↔ Hmis *ᵥ v = lam • (Γprior⁻¹ *ᵥ v) := by
  constructor <;> intro h
  · calc Hmis *ᵥ v = (Γprior⁻¹ * (Γprior * Hmis)) *ᵥ v := by
            rw [← Matrix.mul_assoc, nonsing_inv_mul _ hprior, Matrix.one_mul]
      _ = Γprior⁻¹ *ᵥ ((Γprior * Hmis) *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = lam • (Γprior⁻¹ *ᵥ v) := by rw [h, mulVec_smul]
  · calc (Γprior * Hmis) *ᵥ v = Γprior *ᵥ (Hmis *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = Γprior *ᵥ (lam • (Γprior⁻¹ *ᵥ v)) := by rw [h]
      _ = lam • v := by rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hprior, one_mulVec]

/-- Nonnegativity of generalized eigenvalues (`0 ≤ lam`) and strict positivity of shifted
denominators (`0 < lam + 1`) for any nonzero eigenvector when `Γprior` is positive definite and
`Hmis` is positive semidefinite. -/
theorem genEigenvalue_nonneg_and_add_one_pos {Γprior Hmis : Matrix np np ℝ}
    (hprior : Γprior.PosDef) (hH : Hmis.PosSemidef) {v : np → ℝ} (hv : v ≠ 0) {lam : ℝ}
    (heig : Hmis *ᵥ v = lam • (Γprior⁻¹ *ᵥ v)) :
    0 ≤ lam ∧ 0 < lam + 1 := by
  have hpos : 0 < mInner Γprior⁻¹ v v := mInner_self_pos hprior.inv hv
  have hnn : 0 ≤ mInner Hmis v v := mInner_self_nonneg hH v
  rw [mInner_def, heig, dotProduct_smul, smul_eq_mul, ← mInner_def] at hnn
  have hlam : 0 ≤ lam := nonneg_of_mul_nonneg_left hnn hpos
  exact ⟨hlam, by linarith⟩

/-- Existence of a full $\Gamma_{\mathrm{prior}}^{-1}$-orthonormal generalized eigenbasis `(V, lam)`
diagonalizing the preconditioned misfit Hessian
$\Gamma_{\mathrm{prior}} \mathcal{H}_{\mathrm{misfit}} = V \mathrm{diag}(\lambda) V^{\dagger}$. -/
theorem exists_genEigenbasis_precondMisfit {Γprior Hmis : Matrix np np ℝ}
    (hprior : Γprior.PosDef) (hH : Hmis.PosSemidef) :
    ∃ (V : Matrix np np ℝ) (lam : np → ℝ),
      (∀ i, 0 ≤ lam i) ∧
      Vᵀ * Γprior⁻¹ * V = 1 ∧
      V * priorAdjoint Γprior V = 1 ∧
      Hmis * V = Γprior⁻¹ * V * diagonal lam ∧
      Γprior * Hmis = V * diagonal lam * priorAdjoint Γprior V := by
  set S := CFC.sqrt Γprior
  have hS_psd : S.PosSemidef := (CFC.sqrt_nonneg Γprior).posSemidef
  have hS_symm : S.IsSymm := hS_psd.isHermitian.isSymm
  have hS_sq : S * S = Γprior := CFC.sqrt_mul_sqrt_self Γprior hprior.posSemidef.nonneg
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hp := hprior.det_pos; rw [← hS_sq, det_mul, h0, mul_zero] at hp; exact lt_irrefl 0 hp
  have hSinv_sq : S⁻¹ * S⁻¹ = Γprior⁻¹ := by rw [← Matrix.mul_inv_rev, hS_sq]
  let B := S * Hmis * S
  have hB_psd : B.PosSemidef := by
    simpa [B, conjTranspose_eq_transpose_of_trivial, hS_symm.eq] using
      hH.conjTranspose_mul_mul_same S
  have hB_herm : B.IsHermitian := hB_psd.isHermitian
  let U : Matrix np np ℝ := (hB_herm.eigenvectorUnitary : Matrix np np ℝ)
  have hU_orth_l : Uᵀ * U = 1 := by
    have hst := Unitary.coe_star_mul_self hB_herm.eigenvectorUnitary
    simpa only [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hst
  let lam : np → ℝ := hB_herm.eigenvalues
  have hB_spec : B = U * diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hB_herm.spectral_theorem
  let V : Matrix np np ℝ := S * U
  have hVT : Vᵀ = Uᵀ * S := by rw [transpose_mul, hS_symm.eq]
  have h_orth : Vᵀ * Γprior⁻¹ * V = 1 := by
    calc Vᵀ * Γprior⁻¹ * V
        = Uᵀ * ((S * S⁻¹) * (S⁻¹ * S)) * U := by
            rw [hVT, ← hSinv_sq]; simp only [V, Matrix.mul_assoc]
      _ = 1 := by
            rw [mul_nonsing_inv _ hS_unit, nonsing_inv_mul _ hS_unit, Matrix.mul_one,
              Matrix.mul_one, hU_orth_l]
  have h_proj : V * priorAdjoint Γprior V = 1 := by
    rw [priorAdjoint_def]; exact mul_eq_one_comm.mp (by simpa only [Matrix.mul_assoc] using h_orth)
  have h_gen : Hmis * V = Γprior⁻¹ * V * diagonal lam := by
    have hSHV : S * (Hmis * V) = U * diagonal lam := by
      have hBU : B * U = U * diagonal lam := by
        rw [hB_spec, Matrix.mul_assoc (U * diagonal lam), hU_orth_l, Matrix.mul_one]
      simpa only [B, V, Matrix.mul_assoc] using hBU
    calc Hmis * V
        = (S⁻¹ * S) * (Hmis * V) := by rw [nonsing_inv_mul _ hS_unit, Matrix.one_mul]
      _ = S⁻¹ * U * diagonal lam := by rw [Matrix.mul_assoc, hSHV, Matrix.mul_assoc]
      _ = Γprior⁻¹ * V * diagonal lam := by
            have hSU : Γprior⁻¹ * V = S⁻¹ * U := by
              calc Γprior⁻¹ * (S * U) = S⁻¹ * (S⁻¹ * S) * U := by
                    rw [← hSinv_sq]; simp only [Matrix.mul_assoc]
                _ = S⁻¹ * U := by rw [nonsing_inv_mul _ hS_unit, Matrix.mul_one]
            rw [hSU]
  have h_decomp : Γprior * Hmis = V * diagonal lam * priorAdjoint Γprior V := by
    have hprior_unit : IsUnit Γprior.det := isUnit_iff_ne_zero.mpr hprior.det_pos.ne'
    have hGHV : (Γprior * Hmis) * V = V * diagonal lam := by
      calc (Γprior * Hmis) * V = (Γprior * Γprior⁻¹) * V * diagonal lam := by
            rw [Matrix.mul_assoc, h_gen]; simp only [Matrix.mul_assoc]
        _ = V * diagonal lam := by rw [mul_nonsing_inv _ hprior_unit, Matrix.one_mul]
    calc Γprior * Hmis = ((Γprior * Hmis) * V) * priorAdjoint Γprior V := by
          rw [Matrix.mul_assoc, h_proj, Matrix.mul_one]
      _ = V * diagonal lam * priorAdjoint Γprior V := by rw [hGHV]
  exact ⟨V, lam, hB_psd.eigenvalues_nonneg, h_orth, h_proj, h_gen, h_decomp⟩

/-- Woodbury-spectral inverse identity: for any finite mode index type `idx`, any
$\Gamma_{\mathrm{prior}}^{-1}$-orthonormal matrix `Vr : Matrix np idx ℝ`
(`Vrᵀ * Γprior⁻¹ * Vr = 1`), and any spectrum `lam` with `lam j + 1 ≠ 0`, the matrix
`Vr * diagonal lam * priorAdjoint Γprior Vr + 1` is nonsingular with explicit inverse
`1 - Vr * diagonal (fun j ↦ lam j / (lam j + 1)) * priorAdjoint Γprior Vr`. -/
theorem inv_lowRank_add_one [Fintype idx] [DecidableEq idx]
    {Γprior : Matrix np np ℝ} {Vr : Matrix np idx ℝ} (horth : Vrᵀ * Γprior⁻¹ * Vr = 1)
    {lam : idx → ℝ} (hlam : ∀ j, lam j + 1 ≠ 0) :
    IsUnit (Vr * diagonal lam * priorAdjoint Γprior Vr + 1).det ∧
    (Vr * diagonal lam * priorAdjoint Γprior Vr + 1)⁻¹ =
      1 - Vr * diagonal (fun j ↦ lam j / (lam j + 1)) * priorAdjoint Γprior Vr := by
  let lamTilde : idx → ℝ := fun j ↦ lam j / (lam j + 1)
  have hcross : priorAdjoint Γprior Vr * Vr = 1 := by rw [priorAdjoint_def]; exact horth
  have hdiag_rel : diagonal lam - diagonal lamTilde - diagonal lam * diagonal lamTilde = 0 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, diagonal_apply_eq, Matrix.zero_apply, lamTilde]
      have hne := hlam i; field_simp [hne]; ring
    · simp [diagonal_apply_ne _ hij]
  have hprod : (Vr * diagonal lam * priorAdjoint Γprior Vr + 1) *
      (1 - Vr * diagonal lamTilde * priorAdjoint Γprior Vr) = 1 := by
    have hmul : (Vr * diagonal lam * priorAdjoint Γprior Vr) *
        (Vr * diagonal lamTilde * priorAdjoint Γprior Vr) =
        Vr * (diagonal lam * diagonal lamTilde) * priorAdjoint Γprior Vr := by
      calc (Vr * diagonal lam * priorAdjoint Γprior Vr) *
            (Vr * diagonal lamTilde * priorAdjoint Γprior Vr)
          = Vr * diagonal lam * (priorAdjoint Γprior Vr * Vr) *
              diagonal lamTilde * priorAdjoint Γprior Vr := by simp only [Matrix.mul_assoc]
        _ = Vr * (diagonal lam * diagonal lamTilde) * priorAdjoint Γprior Vr := by
              rw [hcross, Matrix.mul_one, Matrix.mul_assoc Vr]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, hmul]
    calc Vr * diagonal lam * priorAdjoint Γprior Vr -
          Vr * (diagonal lam * diagonal lamTilde) * priorAdjoint Γprior Vr +
          (1 - Vr * diagonal lamTilde * priorAdjoint Γprior Vr)
        = 1 + Vr * (diagonal lam - diagonal lamTilde - diagonal lam * diagonal lamTilde) *
            priorAdjoint Γprior Vr := by simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = 1 := by rw [hdiag_rel, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hdet_one : ((Vr * diagonal lam * priorAdjoint Γprior Vr + 1) *
      (1 - Vr * diagonal lamTilde * priorAdjoint Γprior Vr)).det = 1 := by rw [hprod, det_one]
  rw [det_mul] at hdet_one
  have hunit : IsUnit (Vr * diagonal lam * priorAdjoint Γprior Vr + 1).det :=
    isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, zero_mul] at hdet_one; exact zero_ne_one hdet_one
  exact ⟨hunit, inv_eq_right_inv hprod⟩

/-- Exact Woodbury-spectral inverse formula for `(Γprior * misfitHessian F Γnoise + 1)⁻¹` whenever
`Γprior * misfitHessian F Γnoise = Vr * diagonal lam * priorAdjoint Γprior Vr`. -/
theorem inv_precondMisfit_add_one_eq [Fintype mo] [DecidableEq mo] [Fintype idx] [DecidableEq idx]
    {Γprior : Matrix np np ℝ} {F : Matrix mo np ℝ} {Γnoise : Matrix mo mo ℝ}
    {Vr : Matrix np idx ℝ} (horth : Vrᵀ * Γprior⁻¹ * Vr = 1)
    {lam : idx → ℝ} (hlam : ∀ j, lam j + 1 ≠ 0)
    (hdecomp : Γprior * misfitHessian F Γnoise = Vr * diagonal lam * priorAdjoint Γprior Vr) :
    (Γprior * misfitHessian F Γnoise + 1)⁻¹ =
      1 - Vr * diagonal (fun j ↦ lam j / (lam j + 1)) * priorAdjoint Γprior Vr := by
  rw [hdecomp]; exact (inv_lowRank_add_one horth hlam).2

/-- Right-multiplying the rank-`r` approximate inverse factor by nonsingular `Γprior` recovers
`lowRankPostApprox Γprior Vr lam`. -/
theorem one_sub_lowRank_mul_prior_eq {r : ℕ} {Γprior : Matrix np np ℝ}
    (hunit : IsUnit Γprior.det) (Vr : Matrix np (Fin r) ℝ) (lam : Fin r → ℝ) :
    (1 - Vr * diagonal (fun j ↦ lam j / (lam j + 1)) * priorAdjoint Γprior Vr) * Γprior =
      lowRankPostApprox Γprior Vr lam := by
  rw [Matrix.sub_mul, Matrix.one_mul, priorAdjoint_def, lowRankPostApprox_def]
  congr 1
  calc Vr * diagonal (fun j ↦ lam j / (lam j + 1)) * (Vrᵀ * Γprior⁻¹) * Γprior
      = Vr * diagonal (fun j ↦ lam j / (lam j + 1)) * Vrᵀ * (Γprior⁻¹ * Γprior) := by
          simp only [Matrix.mul_assoc]
    _ = Vr * diagonal (fun j ↦ lam j / (lam j + 1)) * Vrᵀ := by
          rw [nonsing_inv_mul _ hunit, Matrix.mul_one]

omit [Fintype np] [DecidableEq np] in
/-- Diagonal evaluation of the low-rank posterior covariance approximation:
$\mathrm{var}_k(\Gamma_{\mathrm{post}, r}) = \mathrm{var}_k(\Gamma_{\mathrm{prior}}) -
\sum_{j=1}^r \frac{\lambda_j}{\lambda_j + 1} (V_r)_{kj}^2$. -/
theorem nodalVariance_lowRankPostApprox {r : ℕ} (Γprior : Matrix np np ℝ)
    (Vr : Matrix np (Fin r) ℝ) (lam : Fin r → ℝ) (k : np) :
    nodalVariance (lowRankPostApprox Γprior Vr lam) k =
      nodalVariance Γprior k - ∑ j : Fin r, (lam j / (lam j + 1)) * (Vr k j) ^ 2 := by
  rw [nodalVariance_apply, nodalVariance_apply, lowRankPostApprox_def, Matrix.sub_apply]
  congr 1; rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_diagonal, transpose_apply, sq]; ring

end PreconditionedMisfit

section TruncationErrorBound

variable {mo np : Type*} [Fintype mo] [DecidableEq mo] [Fintype np] [DecidableEq np]

/-- When all modes of a full $\Gamma_{\mathrm{prior}}^{-1}$-orthonormal eigenbasis are retained,
the spectral formula reproduces `postCov Γprior F Γnoise` identically. -/
theorem postCov_eq_full_spectral {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (F : Matrix mo np ℝ)
    {V : Matrix np np ℝ} {lamFull : np → ℝ}
    (hlam : ∀ i, 0 ≤ lamFull i) (horth : Vᵀ * Γprior⁻¹ * V = 1)
    (hdecomp : Γprior * misfitHessian F Γnoise = V * diagonal lamFull * priorAdjoint Γprior V) :
    postCov Γprior F Γnoise =
      Γprior - V * diagonal (fun i ↦ lamFull i / (lamFull i + 1)) * Vᵀ := by
  have hunit : IsUnit Γprior.det := isUnit_iff_ne_zero.mpr hprior.det_pos.ne'
  have hne : ∀ i, lamFull i + 1 ≠ 0 := fun i ↦ by have := hlam i; linarith
  rw [postCov_eq_inv_precondMisfit_mul hunit F Γnoise,
    inv_precondMisfit_add_one_eq horth hne hdecomp, Matrix.sub_mul, Matrix.one_mul,
    priorAdjoint_def]
  congr 1
  calc V * diagonal (fun i ↦ lamFull i / (lamFull i + 1)) * (Vᵀ * Γprior⁻¹) * Γprior
      = V * diagonal (fun i ↦ lamFull i / (lamFull i + 1)) * Vᵀ * (Γprior⁻¹ * Γprior) := by
          simp only [Matrix.mul_assoc]
    _ = V * diagonal (fun i ↦ lamFull i / (lamFull i + 1)) * Vᵀ := by
          rw [nonsing_inv_mul _ hunit, Matrix.mul_one]

/-- Prior covariance factorized as `V * Vᵀ` for any square
$\Gamma_{\mathrm{prior}}^{-1}$-orthonormal matrix `V`. -/
theorem prior_eq_mul_transpose_of_orth {Γprior V : Matrix np np ℝ}
    (hprior : IsUnit Γprior.det) (horth : Vᵀ * Γprior⁻¹ * V = 1) :
    Γprior = V * Vᵀ := by
  have hproj : V * (Vᵀ * Γprior⁻¹) = 1 :=
    mul_eq_one_comm.mp (by simpa only [Matrix.mul_assoc] using horth)
  calc Γprior = (V * (Vᵀ * Γprior⁻¹)) * Γprior := by rw [hproj, Matrix.one_mul]
    _ = V * Vᵀ * (Γprior⁻¹ * Γprior) := by simp only [Matrix.mul_assoc]
    _ = V * Vᵀ := by rw [nonsing_inv_mul _ hprior, Matrix.mul_one]

/-- Sharp spectral truncation error bounds for `lowRankPostApprox`: if `(V, lamFull)` is a full
$\Gamma_{\mathrm{prior}}^{-1}$-orthonormal generalized eigenbasis of
`Γprior * misfitHessian F Γnoise` with nonnegative eigenvalues and `ι : Fin r ↪ np` selects `r`
modes (`Vr = V.submatrix id ι`, `lam = lamFull ∘ ι`), then `lowRankPostApprox` overestimates
`nodalVariance (postCov ...)` everywhere, and if every omitted mode satisfies `lamFull i ≤ ε`
(`0 ≤ ε`), the nodal variance approximation error at `k` is at most
`(ε / (ε + 1)) * nodalVariance Γprior k`. -/
theorem nodalVariance_lowRankPostApprox_sub_postCov_bounds {r : ℕ}
    {Γprior : Matrix np np ℝ} {Γnoise : Matrix mo mo ℝ}
    (hprior : Γprior.PosDef) (F : Matrix mo np ℝ)
    {V : Matrix np np ℝ} {lamFull : np → ℝ}
    (hlam : ∀ i, 0 ≤ lamFull i) (horth : Vᵀ * Γprior⁻¹ * V = 1)
    (hdecomp : Γprior * misfitHessian F Γnoise = V * diagonal lamFull * priorAdjoint Γprior V)
    (ι : Fin r ↪ np) :
    let Vr := V.submatrix id ι
    let lam := lamFull ∘ ι
    (∀ k : np,
      0 ≤ nodalVariance (lowRankPostApprox Γprior Vr lam) k -
        nodalVariance (postCov Γprior F Γnoise) k) ∧
    (∀ {ε : ℝ}, 0 ≤ ε → (∀ i, i ∉ Set.range ι → lamFull i ≤ ε) → ∀ k : np,
      nodalVariance (lowRankPostApprox Γprior Vr lam) k -
        nodalVariance (postCov Γprior F Γnoise) k ≤
          (ε / (ε + 1)) * nodalVariance Γprior k) := by
  intro Vr lam
  have hfull := postCov_eq_full_spectral hprior F hlam horth hdecomp
  have hVV : Γprior = V * Vᵀ :=
    prior_eq_mul_transpose_of_orth (isUnit_iff_ne_zero.mpr hprior.det_pos.ne') horth
  have hpost_var : ∀ k : np, nodalVariance (postCov Γprior F Γnoise) k =
      nodalVariance Γprior k -
        ∑ i : np, (lamFull i / (lamFull i + 1)) * (V k i) ^ 2 := fun k ↦ by
    rw [nodalVariance_apply, nodalVariance_apply, hfull, Matrix.sub_apply]
    congr 1; rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_diagonal, transpose_apply, sq]; ring
  have hdiff : ∀ k : np,
      nodalVariance (lowRankPostApprox Γprior Vr lam) k -
        nodalVariance (postCov Γprior F Γnoise) k =
        ∑ i ∈ Finset.univ \ Finset.univ.map ι,
          (lamFull i / (lamFull i + 1)) * (V k i) ^ 2 := fun k ↦ by
    rw [nodalVariance_lowRankPostApprox, hpost_var]
    have hmap : ∑ j : Fin r, (lam j / (lam j + 1)) * (Vr k j) ^ 2 =
        ∑ i ∈ Finset.univ.map ι, (lamFull i / (lamFull i + 1)) * (V k i) ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    have hsplit := Finset.sum_sdiff (s₁ := Finset.univ.map ι) (s₂ := Finset.univ)
      (Finset.subset_univ _) (f := fun i ↦ (lamFull i / (lamFull i + 1)) * (V k i) ^ 2)
    linarith
  refine ⟨fun k ↦ ?_, fun {ε} hε htail k ↦ ?_⟩
  · rw [hdiff k]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (hlam i) (by have := hlam i; linarith))
      (sq_nonneg _)
  · rw [hdiff k]
    have hprior_var : nodalVariance Γprior k = ∑ i : np, (V k i) ^ 2 := by
      rw [nodalVariance_apply, hVV, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_apply, sq]
    have hle1 : ∑ i ∈ Finset.univ \ Finset.univ.map ι,
          (lamFull i / (lamFull i + 1)) * (V k i) ^ 2 ≤
        ∑ i ∈ Finset.univ \ Finset.univ.map ι, (ε / (ε + 1)) * (V k i) ^ 2 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hnot : i ∉ Set.range ι := by
        rw [Finset.mem_sdiff, Finset.mem_map] at hi
        rintro ⟨j, rfl⟩; exact hi.2 ⟨j, Finset.mem_univ j, rfl⟩
      have hi_le : lamFull i ≤ ε := htail i hnot
      have hi_nn : 0 ≤ lamFull i := hlam i
      have hfrac : lamFull i / (lamFull i + 1) ≤ ε / (ε + 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
    have hle2 : ∑ i ∈ Finset.univ \ Finset.univ.map ι, (ε / (ε + 1)) * (V k i) ^ 2 ≤
        ∑ i : np, (ε / (ε + 1)) * (V k i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
        mul_nonneg (div_nonneg hε (by linarith)) (sq_nonneg _)
    rw [hprior_var, Finset.mul_sum]; exact hle1.trans hle2

end TruncationErrorBound

end LowRankApproximation

/-! ### 3. Alternative Square-Root Prior Formulation in the $M$-Weighted Parameter Space -/

section SquareRootPriorFormulation

variable {mo np idx : Type*} [Fintype np] [DecidableEq np]

/-- Equivalence between Euclidean symmetry of $\Gamma_{\mathrm{prior}} =
\hat{\Gamma}_{\mathrm{prior}} M^{-1}$ and $M$-Hilbert-space self-adjointness of the parameter-space
endomorphism $\hat{\Gamma}_{\mathrm{prior}}$. -/
theorem isSymm_prior_mul_inv_iff {M ΓpriorO : Matrix np np ℝ} (hMsym : M.IsSymm) :
    (ΓpriorO * M⁻¹).IsSymm ↔ M⁻¹ * ΓpriorOᵀ = ΓpriorO * M⁻¹ := by
  have hMinv_sym : M⁻¹.IsSymm := by rw [Matrix.IsSymm, transpose_nonsing_inv, hMsym.eq]
  rw [Matrix.IsSymm, transpose_mul, hMinv_sym.eq]

/-- Characterization of $M$-Hilbert-space self-adjointness $M^{-1} A^{\mathsf{T}} = A M^{-1}$ via
symmetry of the $M$-weighted inner product $\langle A u, v \rangle_M = \langle u, A v \rangle_M$. -/
theorem inv_mul_transpose_eq_mul_inv_iff_mInner {M A : Matrix np np ℝ}
    (hMunit : IsUnit M.det) :
    M⁻¹ * Aᵀ = A * M⁻¹ ↔ ∀ u v : np → ℝ, mInner M (A *ᵥ u) v = mInner M u (A *ᵥ v) := by
  have hMA : M⁻¹ * Aᵀ = A * M⁻¹ ↔ Aᵀ * M = M * A := by
    constructor <;> intro h
    · calc Aᵀ * M = (M * M⁻¹) * Aᵀ * M := by rw [mul_nonsing_inv _ hMunit, Matrix.one_mul]
        _ = M * (M⁻¹ * Aᵀ) * M := by simp only [Matrix.mul_assoc]
        _ = M * A * (M⁻¹ * M) := by rw [h]; simp only [Matrix.mul_assoc]
        _ = M * A := by rw [nonsing_inv_mul _ hMunit, Matrix.mul_one]
    · calc M⁻¹ * Aᵀ = M⁻¹ * (Aᵀ * M) * M⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hMunit, Matrix.mul_one]
        _ = (M⁻¹ * M) * A * M⁻¹ := by rw [h]; simp only [Matrix.mul_assoc]
        _ = A * M⁻¹ := by rw [nonsing_inv_mul _ hMunit, Matrix.one_mul]
  rw [hMA]
  have hlhs_eq : ∀ u v : np → ℝ, mInner M (A *ᵥ u) v = u ⬝ᵥ ((Aᵀ * M) *ᵥ v) := fun u v ↦ by
    rw [mInner_def, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec,
      dotProduct_comm]
  constructor
  · intro h u v; rw [hlhs_eq, h, mInner_def, mulVec_mulVec]
  · intro h; ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    rwa [hlhs_eq, mInner_def, mulVec_mulVec, mulVec_single_one, mulVec_single_one,
      single_dotProduct, single_dotProduct, one_mul, one_mul, col_apply, col_apply] at hij

/-- Three-way posterior covariance factorization under the square-root prior representation
$\Gamma_{\mathrm{prior}} = R^2 M^{-1}$ with $M^{-1} R^{\mathsf{T}} = R M^{-1}$. -/
theorem postCov_squareRoot_three_forms [Fintype mo] [DecidableEq mo]
    {M R Γprior : Matrix np np ℝ}
    (hMunit : IsUnit M.det) (hRunit : IsUnit R.det)
    (hRsa : M⁻¹ * Rᵀ = R * M⁻¹) (hprior : Γprior = R * R * M⁻¹)
    (F : Matrix mo np ℝ) (Γnoise : Matrix mo mo ℝ) :
    postCov Γprior F Γnoise = (M⁻¹ * misfitHessian F Γnoise + (R * R)⁻¹)⁻¹ * M⁻¹ ∧
    postCov Γprior F Γnoise = R * (R * M⁻¹ * misfitHessian F Γnoise * R + 1)⁻¹ * R * M⁻¹ ∧
    postCov Γprior F Γnoise = R * (M⁻¹ * Rᵀ * misfitHessian F Γnoise * R + 1)⁻¹ * R * M⁻¹ := by
  have hprior_inv : Γprior⁻¹ = M * (R * R)⁻¹ := by
    rw [hprior, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hMunit]
  have h1 : postCov Γprior F Γnoise = (M⁻¹ * misfitHessian F Γnoise + (R * R)⁻¹)⁻¹ * M⁻¹ := by
    have hfac : M⁻¹ * postPrecision Γprior F Γnoise =
        M⁻¹ * misfitHessian F Γnoise + (R * R)⁻¹ := by
      rw [postPrecision_def, hprior_inv, Matrix.mul_add, ← Matrix.mul_assoc,
        nonsing_inv_mul _ hMunit, Matrix.one_mul]
    rw [← hfac, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hMunit, postCov_def,
      Matrix.mul_assoc, mul_nonsing_inv _ hMunit, Matrix.mul_one]
  have h2 : postCov Γprior F Γnoise =
      R * (R * M⁻¹ * misfitHessian F Γnoise * R + 1)⁻¹ * R * M⁻¹ := by
    have hmid : M⁻¹ * misfitHessian F Γnoise + (R * R)⁻¹ =
        R⁻¹ * (R * M⁻¹ * misfitHessian F Γnoise * R + 1) * R⁻¹ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_inv_rev R R]
      congr 1
      calc M⁻¹ * misfitHessian F Γnoise
          = (R⁻¹ * R) * (M⁻¹ * misfitHessian F Γnoise) * (R * R⁻¹) := by
              rw [nonsing_inv_mul _ hRunit, mul_nonsing_inv _ hRunit, Matrix.one_mul,
                Matrix.mul_one]
        _ = R⁻¹ * (R * M⁻¹ * misfitHessian F Γnoise * R) * R⁻¹ := by simp only [Matrix.mul_assoc]
    rw [h1, hmid, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hRunit]
    simp only [Matrix.mul_assoc]
  exact ⟨h1, h2, by rw [h2, hRsa]⟩

/-- Bijection between the dual-space generalized eigenvalue problem
$\mathcal{H}_{\mathrm{misfit}} v = \lambda \Gamma_{\mathrm{prior}}^{-1} v$ and the $M$-weighted
square-root generalized eigenvalue problem
$(R^{\mathsf{T}} \mathcal{H}_{\mathrm{misfit}} R) \hat{v} = \lambda M \hat{v}$ via
$\hat{v} = R^{-1} v$. -/
theorem genEigenpair_iff_squareRoot {M R Γprior Hmis : Matrix np np ℝ}
    (hMunit : IsUnit M.det) (hRunit : IsUnit R.det)
    (hRsa : M⁻¹ * Rᵀ = R * M⁻¹) (hprior : Γprior = R * R * M⁻¹)
    (v : np → ℝ) (lam : ℝ) :
    Hmis *ᵥ v = lam • (Γprior⁻¹ *ᵥ v) ↔
      (Rᵀ * Hmis * R) *ᵥ (R⁻¹ *ᵥ v) = lam • (M *ᵥ (R⁻¹ *ᵥ v)) := by
  have hRT_unit : IsUnit Rᵀ.det := by rwa [det_transpose]
  have hRT_M : Rᵀ * (M * R⁻¹) = M := by
    calc Rᵀ * (M * R⁻¹) = (M * M⁻¹) * Rᵀ * (M * R⁻¹) := by
          rw [mul_nonsing_inv _ hMunit, Matrix.one_mul]
      _ = M * (M⁻¹ * Rᵀ) * M * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M * R * (M⁻¹ * M) * R⁻¹ := by rw [hRsa]; simp only [Matrix.mul_assoc]
      _ = M := by rw [nonsing_inv_mul _ hMunit, Matrix.mul_one, Matrix.mul_assoc,
                    mul_nonsing_inv _ hRunit, Matrix.mul_one]
  have hprior_inv : Γprior⁻¹ = M * R⁻¹ * R⁻¹ := by
    rw [hprior, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hMunit,
      Matrix.mul_assoc]
  have hRv : R *ᵥ (R⁻¹ *ᵥ v) = v := by rw [mulVec_mulVec, mul_nonsing_inv _ hRunit, one_mulVec]
  constructor <;> intro h
  · calc (Rᵀ * Hmis * R) *ᵥ (R⁻¹ *ᵥ v)
        = Rᵀ *ᵥ (Hmis *ᵥ (R *ᵥ (R⁻¹ *ᵥ v))) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = Rᵀ *ᵥ (lam • ((M * R⁻¹ * R⁻¹) *ᵥ v)) := by rw [hRv, h, hprior_inv]
      _ = lam • ((Rᵀ * (M * R⁻¹)) *ᵥ (R⁻¹ *ᵥ v)) := by
            rw [mulVec_smul]; simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = lam • (M *ᵥ (R⁻¹ *ᵥ v)) := by rw [hRT_M]
  · have h1 : (Rᵀ * Hmis) *ᵥ v = lam • (M *ᵥ (R⁻¹ *ᵥ v)) := by
      calc (Rᵀ * Hmis) *ᵥ v = (Rᵀ * Hmis) *ᵥ (R *ᵥ (R⁻¹ *ᵥ v)) := by rw [hRv]
        _ = lam • (M *ᵥ (R⁻¹ *ᵥ v)) := by rwa [mulVec_mulVec]
    calc Hmis *ᵥ v = ((Rᵀ)⁻¹ * (Rᵀ * Hmis)) *ᵥ v := by
            rw [← Matrix.mul_assoc, nonsing_inv_mul _ hRT_unit, Matrix.one_mul]
      _ = lam • (((Rᵀ)⁻¹ * M) *ᵥ (R⁻¹ *ᵥ v)) := by
            rw [← mulVec_mulVec, h1, mulVec_smul, mulVec_mulVec]
      _ = lam • (Γprior⁻¹ *ᵥ v) := by
            have hRTM : (Rᵀ)⁻¹ * M = M * R⁻¹ := by
              conv_lhs => rw [← hRT_M]
              rw [← Matrix.mul_assoc, nonsing_inv_mul _ hRT_unit, Matrix.one_mul]
            rw [hRTM, mulVec_mulVec, ← hprior_inv]

/-- Equivalence of $M$-orthonormality of $\hat{V}_r = R^{-1} V_r$ and
$\Gamma_{\mathrm{prior}}^{-1}$-orthonormality of $V_r$, together with the square-root spectral
decomposition $M^{-1} R^{\mathsf{T}} \mathcal{H}_{\mathrm{misfit}} R = \hat{V} \Lambda
(\hat{V}^{\mathsf{T}} M)$. -/
theorem orthonormality_and_decomp_squareRoot
    {M R Γprior : Matrix np np ℝ}
    (hMunit : IsUnit M.det) (hRunit : IsUnit R.det)
    (hRsa : M⁻¹ * Rᵀ = R * M⁻¹) (hprior : Γprior = R * R * M⁻¹) :
    (∀ Vr : Matrix np idx ℝ, (R⁻¹ * Vr)ᵀ * M * (R⁻¹ * Vr) = Vrᵀ * Γprior⁻¹ * Vr) ∧
    (∀ (Hmis V : Matrix np np ℝ) (lam : np → ℝ),
      Γprior * Hmis = V * diagonal lam * priorAdjoint Γprior V →
      M⁻¹ * Rᵀ * Hmis * R = (R⁻¹ * V) * diagonal lam * ((R⁻¹ * V)ᵀ * M)) := by
  have hRinvT_M : (R⁻¹)ᵀ * M * R⁻¹ = Γprior⁻¹ := by
    have hinv_eq : (R * M⁻¹ * Rᵀ)⁻¹ = (R⁻¹)ᵀ * M * R⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hMunit,
        transpose_nonsing_inv, Matrix.mul_assoc]
    rw [← hinv_eq, Matrix.mul_assoc, hRsa, ← Matrix.mul_assoc, hprior]
  refine ⟨fun Vr ↦ ?_, fun Hmis V lam hdecomp ↦ ?_⟩
  · rw [transpose_mul]
    calc (Vrᵀ * (R⁻¹)ᵀ) * M * (R⁻¹ * Vr)
        = Vrᵀ * ((R⁻¹)ᵀ * M * R⁻¹) * Vr := by simp only [Matrix.mul_assoc]
      _ = Vrᵀ * Γprior⁻¹ * Vr := by rw [hRinvT_M]
  · have hLHS : M⁻¹ * Rᵀ * Hmis * R = R⁻¹ * (Γprior * Hmis) * R := by
      rw [hRsa, hprior]
      calc R * M⁻¹ * Hmis * R
          = (R⁻¹ * R) * (R * M⁻¹ * Hmis) * R := by rw [nonsing_inv_mul _ hRunit, Matrix.one_mul]
        _ = R⁻¹ * (R * R * M⁻¹ * Hmis) * R := by simp only [Matrix.mul_assoc]
    rw [hLHS, hdecomp, priorAdjoint_def]
    have hRHS : (R⁻¹ * V)ᵀ * M = Vᵀ * Γprior⁻¹ * R := by
      rw [transpose_mul]
      calc (Vᵀ * (R⁻¹)ᵀ) * M
          = Vᵀ * ((R⁻¹)ᵀ * M * (R⁻¹ * R)) := by
              rw [nonsing_inv_mul _ hRunit, Matrix.mul_one, Matrix.mul_assoc]
        _ = Vᵀ * ((R⁻¹)ᵀ * M * R⁻¹) * R := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * Γprior⁻¹ * R := by rw [hRinvT_M]
    rw [hRHS]; simp only [Matrix.mul_assoc]

/-- Exact equality of the two low-rank posterior covariance and nodal variance approximations:
replacing `Vr` by `Vhat = R⁻¹ * Vr` in the square-root representation yields `lowRankPostApprox`
and identical nodal variances at every node `k`. -/
theorem lowRankPostApprox_eq_squareRoot {r : ℕ}
    {R Γprior : Matrix np np ℝ} (hRunit : IsUnit R.det)
    (Vr : Matrix np (Fin r) ℝ) (lam : Fin r → ℝ) :
    let Vhat := R⁻¹ * Vr
    Γprior - R * Vhat * diagonal (fun j ↦ lam j / (lam j + 1)) * Vhatᵀ * Rᵀ =
      lowRankPostApprox Γprior Vr lam ∧
    ∀ k : np,
      nodalVariance (Γprior - R * Vhat * diagonal (fun j ↦ lam j / (lam j + 1)) * Vhatᵀ * Rᵀ) k =
        nodalVariance (lowRankPostApprox Γprior Vr lam) k := by
  intro Vhat
  have hRV : R * Vhat = Vr := by
    change R * (R⁻¹ * Vr) = Vr; rw [← Matrix.mul_assoc, mul_nonsing_inv _ hRunit, Matrix.one_mul]
  have heq : Γprior - R * Vhat * diagonal (fun j ↦ lam j / (lam j + 1)) * Vhatᵀ * Rᵀ =
      lowRankPostApprox Γprior Vr lam := by
    rw [hRV, Matrix.mul_assoc (Vr * _), ← transpose_mul, hRV, ← lowRankPostApprox_def]
  exact ⟨heq, fun k ↦ by rw [heq]⟩

end SquareRootPriorFormulation

/-! ### 4. Laplacian-Like Prior Covariance, Variance Calibration, and Explicit Square Root -/

section LaplacianPriorConstruction

section SingleComponent

variable {np : Type*} [Fintype np] [DecidableEq np]

omit [Fintype np] [DecidableEq np] in
/-- Factorization $A_h = a (K + \beta M)$ of the discrete elliptic operator when $b = \beta a$. -/
theorem laplacianEllipticOp_eq_smul (K M : Matrix np np ℝ) (a β : ℝ) :
    laplacianEllipticOp K M a (β * a) = a • (K + β • M) := by
  rw [laplacianEllipticOp_def, smul_add, smul_smul, mul_comm a β]

private lemma inv_smul_real_matrix {a : ℝ} (ha : a ≠ 0) (B : Matrix np np ℝ) :
    (a • B)⁻¹ = a⁻¹ • B⁻¹ := by
  by_cases hdet : IsUnit B.det
  · refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul,
      nonsing_inv_mul _ hdet]
  · have hdet0 : B.det = 0 := by by_contra h0; exact hdet (isUnit_iff_ne_zero.mpr h0)
    have hdet_smul : ¬ IsUnit (a • B).det := by
      rw [det_smul, hdet0, mul_zero]; exact not_isUnit_zero
    rw [nonsing_inv_apply_not_isUnit _ hdet, nonsing_inv_apply_not_isUnit _ hdet_smul, smul_zero]

/-- Inverse-square scaling law for `laplacianPriorCov`: for any `a ≠ 0`,
$\Gamma_{\mathrm{prior}}(a, \beta a) = a^{-2} \Gamma_{\mathrm{prior}}(1, \beta)$. -/
theorem laplacianPriorCov_scale (K M : Matrix np np ℝ) {a : ℝ} (ha : a ≠ 0) (β : ℝ) :
    laplacianPriorCov K M a (β * a) = (a ^ 2)⁻¹ • laplacianPriorCov K M 1 β := by
  have h1 : laplacianEllipticOp K M 1 β = K + β • M := by rw [laplacianEllipticOp_def, one_smul]
  rw [laplacianPriorCov_def, laplacianPriorCov_def, laplacianEllipticOp_eq_smul, h1,
    inv_smul_real_matrix ha, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1; rw [sq, _root_.mul_inv_rev]

/-- Unique calibration of the positive elliptic scale parameter `a > 0` so that the average nodal
prior variance over all mesh nodes equals a prescribed target `σ2Avg > 0`. -/
theorem existsUnique_pos_average_nodalVariance_laplacianPriorCov [Nonempty np]
    {K M : Matrix np np ℝ} (hK : K.PosSemidef) (hM : M.PosDef)
    {β σ2Avg : ℝ} (hβ : 0 < β) (hσ : 0 < σ2Avg) :
    ∃! a : ℝ, 0 < a ∧
      (∑ k : np, nodalVariance (laplacianPriorCov K M a (β * a)) k) / (Fintype.card np : ℝ) =
        σ2Avg := by
  have hbase_pd : (laplacianPriorCov K M 1 β).PosDef :=
    posDef_laplacianPriorCov hK hM zero_le_one hβ
  set c0 : ℝ :=
    (∑ k : np, nodalVariance (laplacianPriorCov K M 1 β) k) / (Fintype.card np : ℝ)
  have hc0_pos : 0 < c0 :=
    div_pos (Finset.sum_pos (fun k _ ↦ nodalVariance_pos hbase_pd k) Finset.univ_nonempty)
      (Nat.cast_pos.mpr Fintype.card_pos)
  have havg_eq : ∀ {a : ℝ}, 0 < a →
      (∑ k : np, nodalVariance (laplacianPriorCov K M a (β * a)) k) / (Fintype.card np : ℝ) =
        (a ^ 2)⁻¹ * c0 := fun {a} ha ↦ by
    rw [laplacianPriorCov_scale K M ha.ne' β]
    have hsum_smul : ∑ k : np, nodalVariance ((a ^ 2)⁻¹ • laplacianPriorCov K M 1 β) k =
        (a ^ 2)⁻¹ * ∑ k : np, nodalVariance (laplacianPriorCov K M 1 β) k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [nodalVariance_apply, Matrix.smul_apply, nodalVariance_apply, smul_eq_mul]
    rw [hsum_smul, mul_div_assoc]
  refine ⟨Real.sqrt (c0 / σ2Avg), ⟨Real.sqrt_pos.mpr (div_pos hc0_pos hσ), ?_⟩, ?_⟩
  · rw [havg_eq (Real.sqrt_pos.mpr (div_pos hc0_pos hσ)),
      Real.sq_sqrt (div_nonneg hc0_pos.le hσ.le), inv_div]
    exact div_mul_cancel₀ σ2Avg hc0_pos.ne'
  · rintro a ⟨ha_pos, ha_eq⟩
    rw [havg_eq ha_pos] at ha_eq
    have ha2 : a ^ 2 = c0 / σ2Avg := by
      have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
      field_simp [ha2_pos.ne', hσ.ne'] at ha_eq ⊢; linarith
    rw [← Real.sqrt_sq ha_pos.le, ha2]

/-- Properties of the explicit square-root operator `R = laplacianPriorSqrt K M a b = A_h⁻¹ * M`:
(1) `R * R = laplacianPriorCov K M a b * M`,
(2) `IsUnit R.det` and `laplacianPriorCov K M a b = R * R * M⁻¹`,
(3) `R` is self-adjoint in the $M$-weighted inner product (`M⁻¹ * Rᵀ = R * M⁻¹`), and
(4) `R` is strictly positive definite in the $M$-weighted inner product. -/
theorem laplacianPriorSqrt_properties {K M : Matrix np np ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    let R := laplacianPriorSqrt K M a b
    R * R = laplacianPriorCov K M a b * M ∧
    IsUnit R.det ∧
    laplacianPriorCov K M a b = R * R * M⁻¹ ∧
    M⁻¹ * Rᵀ = R * M⁻¹ ∧
    (∀ u v : np → ℝ, mInner M (R *ᵥ u) v = mInner M u (R *ᵥ v)) ∧
    (∀ {u : np → ℝ}, u ≠ 0 → 0 < mInner M u (R *ᵥ u)) := by
  intro R
  have hA_pd : (laplacianEllipticOp K M a b).PosDef := posDef_laplacianEllipticOp hK hM ha hb
  have hA_unit : IsUnit (laplacianEllipticOp K M a b).det :=
    isUnit_iff_ne_zero.mpr hA_pd.det_pos.ne'
  have hAinv_pd : (laplacianEllipticOp K M a b)⁻¹.PosDef := hA_pd.inv
  have hM_symm : M.IsSymm := hM.isHermitian.isSymm
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hsq : R * R = laplacianPriorCov K M a b * M := by
    change laplacianPriorSqrt K M a b * laplacianPriorSqrt K M a b = _
    rw [laplacianPriorSqrt_def, laplacianPriorCov_def]; simp only [Matrix.mul_assoc]
  have hR_unit : IsUnit R.det := by
    change IsUnit (laplacianPriorSqrt K M a b).det
    rw [laplacianPriorSqrt_def, det_mul]
    exact (isUnit_nonsing_inv_det_iff.mpr hA_unit).mul hM_unit
  have hcov : laplacianPriorCov K M a b = R * R * M⁻¹ := by
    rw [hsq, Matrix.mul_assoc, mul_nonsing_inv _ hM_unit, Matrix.mul_one]
  have hRsa : M⁻¹ * Rᵀ = R * M⁻¹ := by
    change M⁻¹ * (laplacianPriorSqrt K M a b)ᵀ = laplacianPriorSqrt K M a b * M⁻¹
    rw [laplacianPriorSqrt_def, transpose_mul, hM_symm.eq, hAinv_pd.isHermitian.isSymm.eq,
      ← Matrix.mul_assoc, nonsing_inv_mul _ hM_unit, Matrix.one_mul, Matrix.mul_assoc,
      mul_nonsing_inv _ hM_unit, Matrix.mul_one]
  refine ⟨hsq, hR_unit, hcov, hRsa, (inv_mul_transpose_eq_mul_inv_iff_mInner hM_unit).mp hRsa,
    fun {u} hu ↦ ?_⟩
  have hMu_ne : M *ᵥ u ≠ 0 := fun h0 ↦ hu (hM.mulVec_injective (by simp [h0]))
  have hquad : mInner M u (R *ᵥ u) =
      mInner (laplacianEllipticOp K M a b)⁻¹ (M *ᵥ u) (M *ᵥ u) := by
    change mInner M u (laplacianPriorSqrt K M a b *ᵥ u) = _
    rw [laplacianPriorSqrt_def, mInner_def, mInner_def, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, hM_symm.eq]
  rw [hquad]; exact mInner_self_pos hAinv_pd hMu_ne

end SingleComponent

namespace ThermalGalerkin

/-- Multi-component block-diagonal Laplacian-like prior covariance matrix
$\Gamma_{\mathrm{prior}} = \mathrm{blockDiag}(\Gamma_{\mathrm{prior}}^{(i)})$ assembled from
per-component unit-coefficient stiffness matrices `Kunit i`, component $L^2$ mass matrices
`(g.comp i).massMatrix`, and per-component parameters `a i` and `b i`. -/
noncomputable def componentLaplacianPrior (g : ThermalGalerkin)
    (Kunit : ∀ i : Fin g.nComp, Matrix (Fin (g.comp i).dof) (Fin (g.comp i).dof) ℝ)
    (a b : Fin g.nComp → ℝ) : Matrix g.Dof g.Dof ℝ :=
  Matrix.blockDiagonal' fun i ↦ laplacianPriorCov (Kunit i) (g.comp i).massMatrix (a i) (b i)

/-- Definitional unfolding of `ThermalGalerkin.componentLaplacianPrior`. -/
theorem componentLaplacianPrior_def (g : ThermalGalerkin)
    (Kunit : ∀ i : Fin g.nComp, Matrix (Fin (g.comp i).dof) (Fin (g.comp i).dof) ℝ)
    (a b : Fin g.nComp → ℝ) :
    g.componentLaplacianPrior Kunit a b =
      Matrix.blockDiagonal' fun i ↦
        laplacianPriorCov (Kunit i) (g.comp i).massMatrix (a i) (b i) := by rfl

@[simp, grind =]
theorem componentLaplacianPrior_apply_same (g : ThermalGalerkin)
    (Kunit : ∀ i : Fin g.nComp, Matrix (Fin (g.comp i).dof) (Fin (g.comp i).dof) ℝ)
    (a b : Fin g.nComp → ℝ) (i : Fin g.nComp) (k l : Fin (g.comp i).dof) :
    g.componentLaplacianPrior Kunit a b ⟨i, k⟩ ⟨i, l⟩ =
      laplacianPriorCov (Kunit i) (g.comp i).massMatrix (a i) (b i) k l := by
  rw [componentLaplacianPrior_def, Matrix.blockDiagonal'_apply_eq]

@[simp, grind =]
theorem componentLaplacianPrior_apply_ne (g : ThermalGalerkin)
    (Kunit : ∀ i : Fin g.nComp, Matrix (Fin (g.comp i).dof) (Fin (g.comp i).dof) ℝ)
    (a b : Fin g.nComp → ℝ) {i j : Fin g.nComp} (hij : i ≠ j)
    (k : Fin (g.comp i).dof) (l : Fin (g.comp j).dof) :
    g.componentLaplacianPrior Kunit a b ⟨i, k⟩ ⟨j, l⟩ = 0 := by
  rw [componentLaplacianPrior_def, Matrix.blockDiagonal'_apply_ne _ _ _ hij]

private lemma posDef_blockDiagonal'_prior {ι : Type*} [Finite ι] [DecidableEq ι]
    {n : ι → Type*} [∀ i, Finite (n i)]
    {A : ∀ i, Matrix (n i) (n i) ℝ} (hA : ∀ i, (A i).PosDef) :
    (Matrix.blockDiagonal' A).PosDef := by
  cases nonempty_fintype ι
  have _ : ∀ i, Fintype (n i) := fun i ↦ Fintype.ofFinite (n i)
  have hsym : (Matrix.blockDiagonal' A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
    congr 1; funext i; exact (hA i).isHermitian.isSymm.eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun v hv ↦ ?_
  rw [star_trivial]
  have hquad : v ⬝ᵥ (Matrix.blockDiagonal' A *ᵥ v) =
      ∑ i : ι, (fun k ↦ v ⟨i, k⟩) ⬝ᵥ (A i *ᵥ fun k ↦ v ⟨i, k⟩) := by
    simp only [dotProduct, mulVec, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; rw [Finset.sum_eq_single i]
    · simp [Matrix.blockDiagonal'_apply_eq]
    · exact fun j _ hji ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hji.symm, zero_mul]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [hquad]
  have hex : ∃ i : ι, (fun k ↦ v ⟨i, k⟩) ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext fun ⟨i, k⟩ ↦ congrFun (h i) k)
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa [star_trivial] using (hA i).posSemidef.dotProduct_mulVec_nonneg (fun k ↦ v ⟨i, k⟩)
  · simpa [star_trivial] using (hA i₀).dotProduct_mulVec_pos hi₀

/-- Symmetry of `ThermalGalerkin.componentLaplacianPrior` when each `Kunit i` is symmetric. -/
theorem isSymm_componentLaplacianPrior (g : ThermalGalerkin)
    {Kunit : ∀ i : Fin g.nComp, Matrix (Fin (g.comp i).dof) (Fin (g.comp i).dof) ℝ}
    (hK : ∀ i, (Kunit i).IsSymm) (a b : Fin g.nComp → ℝ) :
    (g.componentLaplacianPrior Kunit a b).IsSymm := by
  rw [componentLaplacianPrior_def, Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
  congr 1; funext i
  exact (isSymm_laplacianPriorCov (hK i) (g.comp i).isSymm_massMatrix (a i) (b i)).eq

/-- Symmetric positive definiteness of `ThermalGalerkin.componentLaplacianPrior` whenever each
component unit stiffness matrix `Kunit i` is positive semidefinite, `0 ≤ a i`, and `0 < b i`. -/
theorem posDef_componentLaplacianPrior (g : ThermalGalerkin)
    {Kunit : ∀ i : Fin g.nComp, Matrix (Fin (g.comp i).dof) (Fin (g.comp i).dof) ℝ}
    (hK : ∀ i, (Kunit i).PosSemidef) {a b : Fin g.nComp → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) :
    (g.componentLaplacianPrior Kunit a b).PosDef := by
  rw [componentLaplacianPrior_def]
  exact posDef_blockDiagonal'_prior fun i ↦
    posDef_laplacianPriorCov (hK i) (g.comp i).posDef_massMatrix (ha i) (hb i)

end ThermalGalerkin

end LaplacianPriorConstruction

end Papers.arxiv_2306_12736
