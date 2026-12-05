module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Helin, N Hyvönen, J Maaninen, J-P Puska,
   "Bayesian design of measurements for magnetorelaxometry imaging *", arXiv:2305.19940,
   https://arxiv.org/abs/2305.19940, DOI: https://doi.org/10.1088/1361-6420/ad07fd. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.OptimalDesign.BayesianLinear
public import TauCeti.Analysis.Sobolev.Poincare.W1p0
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Bayesian Prior Models, Smoothed TV Prior, and Lagged Diffusivity Matrix for MRXI

Formalization under standard Lean axioms of Sections 3, 3.1, and 3.2 (`\label{sec:priors}`,
lines 238–306) of `mrxi_opt.tex` (Helin,
Hyvönen, Maaninen, and Puska) for sequential Bayesian magnetorelaxometry imaging (MRXI).

Finite element basis functions $\{\phi_j\}_{j=1}^{N_c} \subset H^1_0(\Omega)$ are modeled directly
on `TauCeti.W1p0 volume Omega 2`, reusing the multi-stage Bayesian linear-Gaussian infrastructure of
`PaperLib.Statistics.OptimalDesign.BayesianLinear` and the Sobolev Poincaré inequality of
`TauCeti.Analysis.Sobolev.Poincare.W1p0`.

## Main declarations

* **Bayesian measurement model & Gibbs posterior**:
  `priorDensity`,
  `negLogPosterior`,
  `unnormPosteriorDensity`,
  `unnormPosteriorDensity_eq_mul_priorDensity`,
  `negLogPosterior_stacked_eq_sum`,
  `unnormPosteriorDensity_stacked_eq_prod_mul_priorDensity`.
* **Section 3.1 — Gaussian prior & Erratum #1 disproof (`\label{eq:Gaussian_posterior}`, lines
  263–283)**:
  `gaussianPriorPotential`,
  `multivariateGaussianPDFReal_eq_const_mul_priorDensity`,
  `mrxi_gaussianPostCov_batch_eq_seq`,
  `mrxi_gaussianPostMean_batch_eq_seq`,
  `mrxi_gaussianPosterior_measure_eq`,
  `mrxi_covMatrix_gaussianPosterior_data_indep`,
  `erratum_gaussian_posterior_mean_transpose_disproof`.
* **Section 3.2 — Smoothed TV integrand & FEM lagged diffusivity matrix (`\label{sec:TV}`, lines
  284–306)**:
  `smoothedTVIntegrand`,
  `smoothedTVIntegrand_pos`,
  `abs_le_smoothedTVIntegrand`,
  `smoothedTVIntegrand_sub_abs_le`,
  `contDiff_smoothedTVIntegrand`,
  `sqrt_add_sq_le_tangent`,
  `sqrt_add_sq_lt_tangent_iff`,
  `femInterpolant`,
  `femInterpolant_mem_w1p0Submodule`,
  `smoothedTVPrior`,
  `smoothedTVPrior_eq_integral_femInterpolant`,
  `mul_toReal_volume_pos`,
  `mul_toReal_volume_le_smoothedTVPrior`,
  `smoothedTVPrior_pos`,
  `laggedDiffMatrix`,
  `hasFDerivAt_smoothedTVPrior`,
  `fderiv_smoothedTVPrior_apply`,
  `isSymm_laggedDiffMatrix`,
  `posDef_laggedDiffMatrix`,
  `isUnit_laggedDiffMatrix`,
  `continuous_laggedDiffMatrix`,
  `exists_pos_quad_lower_bound_on_isCompact`,
  `smoothedTVPrior_le_quad_majorant`,
  `strictConvexOn_smoothedTVPrior`,
  `exists_norm_mul_le_smoothedTVPrior`.

## Source correspondence

* `mrxi_opt.tex`:
  * `\label{sec:priors}`, `\label{eq:post_u}`
    (lines 238–262): Gibbs prior/posterior potentials and multi-activation product factorization.
  * `\label{eq:Gaussian_posterior}`, `\label{eq:Gaussian_posterior_one_step}` (lines 263–283):
    Gaussian prior normalization, batch-versus-recursive equivalence, data-independent posterior
    covariance, and Erratum #1 disproof.
  * `\label{sec:TV}`, `\label{eq:H}` (lines 284–306): smoothed TV
    integrand, `W1p0` FEM interpolant, exact Fréchet derivative, Poincaré positive definiteness,
    half-quadratic majorization, strict convexity, and coercivity.

## Formalization Notes

* **Erratum #1 (`mrxi_opt.tex`, line 277)**:
  In Section 3.1, the batch Gaussian posterior mean formula on line 277 writes
  $\widehat{c}_k = \widehat{c}_0 + \Gamma_0 \mathbf{K}(\mathbf{p}_k)^\top`
  `(\mathbf{K}(\mathbf{p}_k) \Gamma_0 \mathbf{K}(\mathbf{p}_k)^\top +`
  `\bm{\Gamma}_{\mathrm{noise},k})^{-1} (\mathbf{y}_k - \mathbf{K}(\mathbf{p}_k)^\top`
  `\widehat{c}_0)$ with a spurious transpose $\mathbf{K}(\mathbf{p}_k)^\top \widehat{c}_0$
  instead of $\mathbf{K}(\mathbf{p}_k) \widehat{c}_0$. For $k N_s \neq N_c$ the product is
  ill-formed; even when $k = 1$ and $N_s = N_c = 2$,
  `erratum_gaussian_posterior_mean_transpose_disproof` refutes equality with `bayesLinearPostMean`
  (and hence line 278), while `mrxi_gaussianPostMean_batch_eq_seq` proves the repaired identity.
-/

@[expose] public section

namespace Papers.arxiv_2305_19940

open Filter MeasureTheory Matrix ProbabilityTheory Real Set TopologicalSpace TauCeti
  TauCeti.Probability
open scoped BigOperators ContDiff Distributions ENNReal InnerProductSpace MatrixOrder NNReal
  RealInnerProductSpace Topology

/-! ### 1. Bayesian Measurement Potential and Gibbs Posterior -/

section BayesianGibbsPosterior

section PriorOnly
variable {n : Type*}

/-- Unnormalized Gibbs prior density $\pi_{\mathrm{pr}}(c) = \exp(-\gamma \Phi(c))$ for scalar
strength $\gamma$ and prior potential $\Phi$. -/
noncomputable def priorDensity (γ : ℝ) (Φ : (n → ℝ) → ℝ) (c : n → ℝ) : ℝ :=
  Real.exp (-γ * Φ c)

/-- Definitional unfolding of `priorDensity`. -/
lemma priorDensity_def (γ : ℝ) (Φ : (n → ℝ) → ℝ) (c : n → ℝ) :
    priorDensity γ Φ c = Real.exp (-γ * Φ c) := rfl

/-- Strict positivity of `priorDensity γ Φ c` at every state `c`. -/
theorem priorDensity_pos (γ : ℝ) (Φ : (n → ℝ) → ℝ) (c : n → ℝ) :
    0 < priorDensity γ Φ c :=
  Real.exp_pos _

end PriorOnly

section StackedPosterior
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- Negative log-posterior potential
$\frac{1}{2}(y - K c)^\top \Gamma_{\mathrm{noise}}^{-1} (y - K c) + \gamma \Phi(c)$ combining a
Gaussian additive-noise likelihood with the prior potential $\gamma \Phi(c)$. -/
noncomputable def negLogPosterior (γ : ℝ) (Φ : (n → ℝ) → ℝ) (K_stack : Matrix m n ℝ)
    (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ) (c : n → ℝ) : ℝ :=
  2⁻¹ * ((y_stack - K_stack *ᵥ c) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c))) + γ * Φ c

/-- Definitional unfolding of `negLogPosterior`. -/
lemma negLogPosterior_def (γ : ℝ) (Φ : (n → ℝ) → ℝ) (K_stack : Matrix m n ℝ)
    (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ) (c : n → ℝ) :
    negLogPosterior γ Φ K_stack Γ_noise_stack y_stack c =
      2⁻¹ * ((y_stack - K_stack *ᵥ c) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c))) +
        γ * Φ c := rfl

/-- Unnormalized posterior density $\exp(-\text{negLogPosterior}(c))$. -/
noncomputable def unnormPosteriorDensity (γ : ℝ) (Φ : (n → ℝ) → ℝ) (K_stack : Matrix m n ℝ)
    (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ) (c : n → ℝ) : ℝ :=
  Real.exp (-negLogPosterior γ Φ K_stack Γ_noise_stack y_stack c)

/-- Definitional unfolding of `unnormPosteriorDensity`. -/
lemma unnormPosteriorDensity_def (γ : ℝ) (Φ : (n → ℝ) → ℝ) (K_stack : Matrix m n ℝ)
    (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ) (c : n → ℝ) :
    unnormPosteriorDensity γ Φ K_stack Γ_noise_stack y_stack c =
      Real.exp (-negLogPosterior γ Φ K_stack Γ_noise_stack y_stack c) := rfl

/-- Strict positivity of `unnormPosteriorDensity` at every state `c`. -/
theorem unnormPosteriorDensity_pos (γ : ℝ) (Φ : (n → ℝ) → ℝ) (K_stack : Matrix m n ℝ)
    (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ) (c : n → ℝ) :
    0 < unnormPosteriorDensity γ Φ K_stack Γ_noise_stack y_stack c :=
  Real.exp_pos _

/-- Exact Bayes likelihood-times-prior factorization of `unnormPosteriorDensity`:
$\exp(-\text{negLogPosterior}(c)) = \exp(-\frac{1}{2} \|y - K
c\|_{\Gamma_{\mathrm{noise}}^{-1}}^2) \cdot \pi_{\mathrm{pr}}(c)$. -/
theorem unnormPosteriorDensity_eq_mul_priorDensity (γ : ℝ) (Φ : (n → ℝ) → ℝ)
    (K_stack : Matrix m n ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ) (c : n → ℝ) :
    unnormPosteriorDensity γ Φ K_stack Γ_noise_stack y_stack c =
      Real.exp (-2⁻¹ * ((y_stack - K_stack *ᵥ c) ⬝ᵥ
        (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c)))) * priorDensity γ Φ c := by
  rw [unnormPosteriorDensity_def, negLogPosterior_def, priorDensity_def, ← Real.exp_add]
  congr 1
  ring

end StackedPosterior

section MultiActivationDecomposition

private lemma stacked_residual_apply {ny nx : Type*} [Fintype nx] {k : ℕ}
    (K : Fin k → Matrix ny nx ℝ) (y : Fin k → ny → ℝ) (c : nx → ℝ) (p : Fin k × ny) :
    (stackedObsVec y - stackedObsMatrix K *ᵥ c) p = (y p.1 - K p.1 *ᵥ c) p.2 := by
  simp only [Pi.sub_apply, stackedObsVec_apply, Matrix.mulVec, dotProduct, stackedObsMatrix_apply]

private lemma blockDiagNoiseCov_mulVec_apply {ny : Type*} [Fintype ny] {k : ℕ}
    (M : Fin k → Matrix ny ny ℝ) (v : Fin k × ny → ℝ) (p : Fin k × ny) :
    (blockDiagNoiseCov M *ᵥ v) p = (M p.1 *ᵥ fun i ↦ v (p.1, i)) p.2 := by
  classical
  simp only [Matrix.mulVec, dotProduct, blockDiagNoiseCov_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simp
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun i₂ _ ↦ by simp [Ne.symm hj']
  · intro hj
    exact absurd (Finset.mem_univ p.1) hj

variable {ny nx : Type*} [Fintype ny] [DecidableEq ny] [Fintype nx]

/-- Multi-activation data-misfit decomposition: when each activation noise covariance `Γ_noise
j` is positive definite, `negLogPosterior` for `stackedObsMatrix K`, `blockDiagNoiseCov
Γ_noise`, and `stackedObsVec y` decomposes into the sum of single-activation weighted squared
residuals plus `γ * Φ c`. -/
theorem negLogPosterior_stacked_eq_sum {k : ℕ} (γ : ℝ) (Φ : (nx → ℝ) → ℝ)
    (K : Fin k → Matrix ny nx ℝ) {Γ_noise : Fin k → Matrix ny ny ℝ}
    (hΓ_noise : ∀ j : Fin k, (Γ_noise j).PosDef) (y : Fin k → ny → ℝ) (c : nx → ℝ) :
    negLogPosterior γ Φ (stackedObsMatrix K) (blockDiagNoiseCov Γ_noise) (stackedObsVec y) c =
      (∑ j : Fin k, 2⁻¹ * ((y j - K j *ᵥ c) ⬝ᵥ ((Γ_noise j)⁻¹ *ᵥ (y j - K j *ᵥ c)))) +
        γ * Φ c := by
  rw [negLogPosterior_def, inv_blockDiagNoiseCov hΓ_noise]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  simp only [dotProduct]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [blockDiagNoiseCov_mulVec_apply, stacked_residual_apply]
  have hfun : (fun i' ↦ (stackedObsVec y - stackedObsMatrix K *ᵥ c) (j, i')) = y j - K j *ᵥ c :=
    funext fun i' ↦ stacked_residual_apply K y c (j, i')
  rw [hfun]

/-- Multi-activation Bayes product factorization: under mutually independent Gaussian activation
noises (`∀ j, (Γ_noise j).PosDef`), `unnormPosteriorDensity` for stacked MRXI data equals the
product of the $k$ single-activation Gaussian likelihood factors times `priorDensity γ Φ c`. -/
theorem unnormPosteriorDensity_stacked_eq_prod_mul_priorDensity {k : ℕ} (γ : ℝ)
    (Φ : (nx → ℝ) → ℝ) (K : Fin k → Matrix ny nx ℝ) {Γ_noise : Fin k → Matrix ny ny ℝ}
    (hΓ_noise : ∀ j : Fin k, (Γ_noise j).PosDef) (y : Fin k → ny → ℝ) (c : nx → ℝ) :
    unnormPosteriorDensity γ Φ (stackedObsMatrix K) (blockDiagNoiseCov Γ_noise)
        (stackedObsVec y) c =
      (∏ j : Fin k, Real.exp (-2⁻¹ * ((y j - K j *ᵥ c) ⬝ᵥ
        ((Γ_noise j)⁻¹ *ᵥ (y j - K j *ᵥ c))))) * priorDensity γ Φ c := by
  rw [unnormPosteriorDensity_def, negLogPosterior_stacked_eq_sum γ Φ K hΓ_noise y c,
    priorDensity_def, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [neg_add, neg_mul]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end MultiActivationDecomposition

end BayesianGibbsPosterior

/-! ### 2. Section 3.1: Gaussian Prior, Multi-Stage Posterior, and Source Erratum #1 Disproof -/

section GaussianPriorAndErratum

section GaussianPotential
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Quadratic Gaussian prior potential $\Phi(c) = (c - c_0)^\top \Gamma_0^{-1} (c - c_0)$, which
yields the $\mathcal{N}(c_0, \Gamma_0)$ unnormalized prior density at $\gamma = 1 / 2$. -/
noncomputable def gaussianPriorPotential (c₀ : n → ℝ) (Γ₀ : Matrix n n ℝ) (c : n → ℝ) : ℝ :=
  (c - c₀) ⬝ᵥ (Γ₀⁻¹ *ᵥ (c - c₀))

/-- Definitional unfolding of `gaussianPriorPotential`. -/
lemma gaussianPriorPotential_def (c₀ : n → ℝ) (Γ₀ : Matrix n n ℝ) (c : n → ℝ) :
    gaussianPriorPotential c₀ Γ₀ c = (c - c₀) ⬝ᵥ (Γ₀⁻¹ *ᵥ (c - c₀)) := rfl

@[simp, grind =]
lemma gaussianPriorPotential_self (c₀ : n → ℝ) (Γ₀ : Matrix n n ℝ) :
    gaussianPriorPotential c₀ Γ₀ c₀ = 0 := by
  simp [gaussianPriorPotential_def]

/-- Nonnegativity of `gaussianPriorPotential c₀ Γ₀ c` when `Γ₀.PosDef`. -/
theorem gaussianPriorPotential_nonneg (c₀ : n → ℝ) {Γ₀ : Matrix n n ℝ} (hΓ₀ : Γ₀.PosDef)
    (c : n → ℝ) : 0 ≤ gaussianPriorPotential c₀ Γ₀ c := by
  rw [gaussianPriorPotential_def]
  simpa only [star_trivial] using hΓ₀.inv.posSemidef.dotProduct_mulVec_nonneg (c - c₀)

/-- Exact normalization bridge between `multivariateGaussianPDFReal c₀ Γ₀` and
`priorDensity (1 / 2) (gaussianPriorPotential c₀.ofLp Γ₀)`. -/
theorem multivariateGaussianPDFReal_eq_const_mul_priorDensity (c₀ : EuclideanSpace ℝ n)
    (Γ₀ : Matrix n n ℝ) (c : EuclideanSpace ℝ n) :
    multivariateGaussianPDFReal c₀ Γ₀ c =
      (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) * Γ₀.det ^ (-(1 : ℝ) / 2) *
        priorDensity (1 / 2) (gaussianPriorPotential c₀.ofLp Γ₀) c.ofLp := by
  rw [multivariateGaussianPDFReal_def, priorDensity_def, gaussianPriorPotential_def]
  dsimp only
  have hinner : ⟪c - c₀, Γ₀⁻¹.toEuclideanLin (c - c₀)⟫ =
      (c.ofLp - c₀.ofLp) ⬝ᵥ (Γ₀⁻¹ *ᵥ (c.ofLp - c₀.ofLp)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  rw [hinner]
  have hexp : -((c.ofLp - c₀.ofLp) ⬝ᵥ (Γ₀⁻¹ *ᵥ (c.ofLp - c₀.ofLp))) / 2 =
      -(1 / 2) * ((c.ofLp - c₀.ofLp) ⬝ᵥ (Γ₀⁻¹ *ᵥ (c.ofLp - c₀.ofLp))) := by ring
  rw [hexp, mul_assoc]

end GaussianPotential

section MRXIGaussianPosterior
variable {k Ns Nc : ℕ}

/-- Batch-versus-recursive equivalence for the $k$-activation MRXI Gaussian posterior covariance:
the single-batch posterior covariance with `stackedObsMatrix K` and `blockDiagNoiseCov Γ_noise`
equals the $k$-step sequential recursion `seqBayesLinearPostCov Γ₀ K Γ_noise` and is symmetric
positive definite. -/
theorem mrxi_gaussianPostCov_batch_eq_seq {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ}
    (K : Fin k → Matrix (Fin Ns) (Fin Nc) ℝ) {Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ}
    (hΓ₀ : Γ₀.PosDef) (hΓ_noise : ∀ j : Fin k, (Γ_noise j).PosDef) :
    bayesLinearPostCov Γ₀ (stackedObsMatrix K) (blockDiagNoiseCov Γ_noise) =
        seqBayesLinearPostCov Γ₀ K Γ_noise ∧
      (bayesLinearPostCov Γ₀ (stackedObsMatrix K) (blockDiagNoiseCov Γ_noise)).PosDef :=
  ⟨(seqBayesLinearPostCov_eq_stacked K hΓ₀ hΓ_noise).symm,
    posDef_bayesLinearPostCov (stackedObsMatrix K) hΓ₀ (posDef_blockDiagNoiseCov hΓ_noise)⟩

/-- Batch-versus-recursive equivalence for the $k$-activation MRXI Gaussian posterior mean
with residual `stackedObsVec y - stackedObsMatrix K *ᵥ c₀`. -/
theorem mrxi_gaussianPostMean_batch_eq_seq (c₀ : Fin Nc → ℝ) {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ}
    (K : Fin k → Matrix (Fin Ns) (Fin Nc) ℝ) {Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ}
    (hΓ₀ : Γ₀.PosDef) (hΓ_noise : ∀ j : Fin k, (Γ_noise j).PosDef)
    (y : Fin k → Fin Ns → ℝ) :
    c₀ + (Γ₀ * (stackedObsMatrix K)ᵀ *
          (stackedObsMatrix K * Γ₀ * (stackedObsMatrix K)ᵀ + blockDiagNoiseCov Γ_noise)⁻¹) *ᵥ
        (stackedObsVec y - stackedObsMatrix K *ᵥ c₀) =
      seqBayesLinearPostMean c₀ Γ₀ K Γ_noise y := by
  rw [← bayesLinearPostMean_def, seqBayesLinearPostMean_eq_stacked c₀ K hΓ₀ hΓ_noise y]

/-- Measure-theoretic MRXI Gaussian posterior law after $k$ activations: normalizing the
likelihood-tilted prior measure `(multivariateGaussian c₀ Γ₀).withDensity ...` yields the exact
multivariate Gaussian law with mean `seqBayesLinearPostMean c₀.ofLp Γ₀ K Γ_noise y` and covariance
`seqBayesLinearPostCov Γ₀ K Γ_noise`. -/
theorem mrxi_gaussianPosterior_measure_eq (c₀ : EuclideanSpace ℝ (Fin Nc))
    {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ} (K : Fin k → Matrix (Fin Ns) (Fin Nc) ℝ)
    {Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓ_noise : ∀ j : Fin k, (Γ_noise j).PosDef) (y : Fin k → Fin Ns → ℝ) :
    let y_euclid : EuclideanSpace ℝ (Fin k × Fin Ns) := WithLp.toLp 2 (stackedObsVec y)
    let ν := (multivariateGaussian c₀ Γ₀).withDensity (fun c ↦ ENNReal.ofReal
      (Real.exp (-2⁻¹ * ⟪y_euclid - (stackedObsMatrix K).toEuclideanLin c,
        (blockDiagNoiseCov Γ_noise)⁻¹.toEuclideanLin
          (y_euclid - (stackedObsMatrix K).toEuclideanLin c)⟫)))
    (ν Set.univ)⁻¹ • ν =
      multivariateGaussian (WithLp.toLp 2 (seqBayesLinearPostMean c₀.ofLp Γ₀ K Γ_noise y))
        (seqBayesLinearPostCov Γ₀ K Γ_noise) := by
  intro y_euclid ν
  have hlaw := inv_univ_smul_withDensity_multivariateGaussian_bayesLinear c₀ (stackedObsMatrix K)
    hΓ₀ (posDef_blockDiagNoiseCov hΓ_noise) y_euclid
  dsimp only at hlaw
  rw [hlaw, seqBayesLinearPostCov_eq_stacked K hΓ₀ hΓ_noise,
    seqBayesLinearPostMean_eq_stacked c₀.ofLp K hΓ₀ hΓ_noise y, bayesLinearPostMeanEuclid_def]

/-- **Data-independence of the MRXI Gaussian posterior covariance**: for any two measurement
records `y₁, y₂ : Fin k → Fin Ns → ℝ`, the measure-theoretic covariance matrix `covMatrix` of the
normalized posterior Gaussian probability measure is identically equal to
`seqBayesLinearPostCov Γ₀ K Γ_noise`, independent of `y₁` and `y₂` (enabling offline joint design
optimization across all $N_a$ activations). -/
theorem mrxi_covMatrix_gaussianPosterior_data_indep (c₀ : EuclideanSpace ℝ (Fin Nc))
    {Γ₀ : Matrix (Fin Nc) (Fin Nc) ℝ} (K : Fin k → Matrix (Fin Ns) (Fin Nc) ℝ)
    {Γ_noise : Fin k → Matrix (Fin Ns) (Fin Ns) ℝ} (hΓ₀ : Γ₀.PosDef)
    (hΓ_noise : ∀ j : Fin k, (Γ_noise j).PosDef) (y₁ y₂ : Fin k → Fin Ns → ℝ) :
    let postLaw := fun y : Fin k → Fin Ns → ℝ ↦
      let y_euclid : EuclideanSpace ℝ (Fin k × Fin Ns) := WithLp.toLp 2 (stackedObsVec y)
      let ν := (multivariateGaussian c₀ Γ₀).withDensity (fun c ↦ ENNReal.ofReal
        (Real.exp (-2⁻¹ * ⟪y_euclid - (stackedObsMatrix K).toEuclideanLin c,
          (blockDiagNoiseCov Γ_noise)⁻¹.toEuclideanLin
            (y_euclid - (stackedObsMatrix K).toEuclideanLin c)⟫)))
      (ν Set.univ)⁻¹ • ν
    covMatrix (postLaw y₁) = seqBayesLinearPostCov Γ₀ K Γ_noise ∧
      covMatrix (postLaw y₁) = covMatrix (postLaw y₂) := by
  intro postLaw
  have hpsd := (posDef_seqBayesLinearPostCov K hΓ₀ hΓ_noise).posSemidef
  have h₁ : covMatrix (postLaw y₁) = seqBayesLinearPostCov Γ₀ K Γ_noise := by
    dsimp only [postLaw]
    rw [mrxi_gaussianPosterior_measure_eq c₀ K hΓ₀ hΓ_noise y₁,
      covMatrix_multivariateGaussian _ hpsd]
  have h₂ : covMatrix (postLaw y₂) = seqBayesLinearPostCov Γ₀ K Γ_noise := by
    dsimp only [postLaw]
    rw [mrxi_gaussianPosterior_measure_eq c₀ K hΓ₀ hΓ_noise y₂,
      covMatrix_multivariateGaussian _ hpsd]
  exact ⟨h₁, h₁.trans h₂.symm⟩

/-- **Counterexample to the Transposed-Prior Batch Mean Formula**:
even when $k = 1$ and $N_s = N_c = 2$ so that $K^\top \widehat{c}_0$ is dimensionally well-typed,
there exist symmetric positive-definite matrices $\Gamma_0, \Gamma_{\mathrm{noise}} \in
\mathbb{R}^{2 \times 2}$, $K \in \mathbb{R}^{2 \times 2}$, and $\widehat{c}_0, y \in \mathbb{R}^2$
for which $\widehat{c}_0 + \Gamma_0 K^\top (K \Gamma_0 K^\top + \Gamma_{\mathrm{noise}})^{-1}
(y - K^\top \widehat{c}_0)$ disagrees with `bayesLinearPostMean c₀ Γ₀ K Γ_noise y`. -/
theorem erratum_gaussian_posterior_mean_transpose_disproof :
    ∃ (Γ₀ Γ_noise K : Matrix (Fin 2) (Fin 2) ℝ) (c₀ y : Fin 2 → ℝ),
      Γ₀.PosDef ∧ Γ_noise.PosDef ∧
      c₀ + (Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γ_noise)⁻¹) *ᵥ (y - Kᵀ *ᵥ c₀) ≠
        bayesLinearPostMean c₀ Γ₀ K Γ_noise y := by
  let Γ₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Γ_noise : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) ≤ j then 1 else 0
  let c₀ : Fin 2 → ℝ := ![1, 0]
  let y : Fin 2 → ℝ := K *ᵥ c₀
  refine ⟨Γ₀, Γ_noise, K, c₀, y, Matrix.PosDef.one, Matrix.PosDef.one, ?_⟩
  rw [bayesLinearPostMean_self]
  intro hEq
  have hzero : (Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γ_noise)⁻¹) *ᵥ (y - Kᵀ *ᵥ c₀) = 0 := by
    have hsub := congr_arg (· - c₀) hEq
    simpa [add_sub_cancel_left] using hsub
  have hS : (K * Γ₀ * Kᵀ + Γ_noise).PosDef :=
    posDef_kalmanInnovCov K Matrix.PosDef.one.posSemidef Matrix.PosDef.one
  have hS_inv_unit : IsUnit (K * Γ₀ * Kᵀ + Γ_noise)⁻¹.det :=
    (Matrix.isUnit_nonsing_inv_det_iff).mpr (Matrix.isUnit_iff_isUnit_det _ |>.mp hS.isUnit)
  have hK_det : K.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [K]
  have hKT_unit : IsUnit Kᵀ.det := by
    rw [Matrix.det_transpose, hK_det]
    exact isUnit_one
  have hM_unit : IsUnit (Γ₀ * Kᵀ * (K * Γ₀ * Kᵀ + Γ_noise)⁻¹) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul]
    have h1 : Γ₀.det = 1 := Matrix.det_one
    rw [h1, one_mul]
    exact hKT_unit.mul hS_inv_unit
  have hdiff_zero : y - Kᵀ *ᵥ c₀ = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hM_unit) (by rw [hzero, Matrix.mulVec_zero])
  have hcoord := congr_fun hdiff_zero 1
  have hy1 : y 1 = 0 := by
    rw [show y = K *ᵥ c₀ from rfl, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [K, c₀]
  have hkt1 : (Kᵀ *ᵥ c₀) 1 = 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [K, c₀]
  have hsub1 : (y - Kᵀ *ᵥ c₀) 1 = y 1 - (Kᵀ *ᵥ c₀) 1 := rfl
  rw [hcoord, hy1, hkt1] at hsub1
  norm_num at hsub1

end MRXIGaussianPosterior

end GaussianPriorAndErratum

/-! ### 3. Section 3.2: Smoothed Total Variation Integrand and Half-Quadratic Majorizer -/

section SmoothedTVIntegrand

/-- Smoothed total variation integrand $\varphi_T(t) = \sqrt{t^2 + T^2}$. -/
noncomputable def smoothedTVIntegrand (T t : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 + T ^ 2)

/-- Definitional unfolding of `smoothedTVIntegrand`. -/
lemma smoothedTVIntegrand_def (T t : ℝ) :
    smoothedTVIntegrand T t = Real.sqrt (t ^ 2 + T ^ 2) := rfl

@[simp, grind =]
lemma smoothedTVIntegrand_neg (T t : ℝ) :
    smoothedTVIntegrand T (-t) = smoothedTVIntegrand T t := by
  simp [smoothedTVIntegrand_def]

/-- Lower bound `T ≤ smoothedTVIntegrand T t` for `0 ≤ T`. -/
theorem le_smoothedTVIntegrand_of_nonneg {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    T ≤ smoothedTVIntegrand T t := by
  rw [smoothedTVIntegrand_def, ← Real.sqrt_sq hT]
  refine Real.sqrt_le_sqrt ?_
  rw [Real.sq_sqrt (sq_nonneg T)]
  nlinarith [sq_nonneg t]

/-- Strict positivity `0 < smoothedTVIntegrand T t` for `0 < T`. -/
theorem smoothedTVIntegrand_pos {T : ℝ} (hT : 0 < T) (t : ℝ) :
    0 < smoothedTVIntegrand T t :=
  lt_of_lt_of_le hT (le_smoothedTVIntegrand_of_nonneg hT.le t)

/-- Absolute-value lower bound `|t| ≤ smoothedTVIntegrand T t`. -/
theorem abs_le_smoothedTVIntegrand (T t : ℝ) :
    |t| ≤ smoothedTVIntegrand T t := by
  rw [smoothedTVIntegrand_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg T])

/-- Uniform approximation bound `smoothedTVIntegrand T t - |t| ≤ T` for `0 < T`. -/
theorem smoothedTVIntegrand_sub_abs_le {T : ℝ} (hT : 0 < T) (t : ℝ) :
    smoothedTVIntegrand T t - |t| ≤ T := by
  rw [sub_le_iff_le_add, smoothedTVIntegrand_def, ← Real.sqrt_sq (by positivity : 0 ≤ T + |t|)]
  exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg t, sq_abs t])

/-- Smoothness (`C^∞`, and hence every `n : WithTop ℕ∞`) of `smoothedTVIntegrand T` when `0 <
T`. -/
theorem contDiff_smoothedTVIntegrand {T : ℝ} (hT : 0 < T) {n : WithTop ℕ∞} :
    ContDiff ℝ n (smoothedTVIntegrand T) := by
  have hinner : ContDiff ℝ n (fun t : ℝ ↦ t ^ 2 + T ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  exact hinner.sqrt fun t ↦ (by nlinarith [sq_nonneg t, sq_pos_of_pos hT] : t ^ 2 + T ^ 2 ≠ 0)

/-- Exact derivative `HasDerivAt (smoothedTVIntegrand T) (t / smoothedTVIntegrand T t) t` when
`0 < T`. -/
theorem hasDerivAt_smoothedTVIntegrand {T : ℝ} (hT : 0 < T) (t : ℝ) :
    HasDerivAt (smoothedTVIntegrand T) (t / smoothedTVIntegrand T t) t := by
  have hpos : 0 < t ^ 2 + T ^ 2 := by nlinarith [sq_nonneg t, sq_pos_of_pos hT]
  have hd := (((hasDerivAt_id t).pow 2).add_const (T ^ 2)).sqrt hpos.ne'
  have hsqrt_ne : Real.sqrt (t ^ 2 + T ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hder : (↑2 * id t ^ (2 - 1) * 1 / (2 * Real.sqrt ((id ^ 2) t + T ^ 2))) =
      t / smoothedTVIntegrand T t := by
    rw [smoothedTVIntegrand_def]
    simp only [id_eq, Pi.pow_apply, Nat.add_one_sub_one, pow_one, mul_one]
    field_simp [hsqrt_ne]
  rw [← hder]
  exact hd

private lemma sqrt_tangent_gap_eq {T a b : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + T ^ 2) + (b - a) / (2 * Real.sqrt (a + T ^ 2)) - Real.sqrt (b + T ^ 2) =
      (Real.sqrt (b + T ^ 2) - Real.sqrt (a + T ^ 2)) ^ 2 / (2 * Real.sqrt (a + T ^ 2)) := by
  set u := Real.sqrt (a + T ^ 2)
  set v := Real.sqrt (b + T ^ 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hT])
  have hu_sq : u ^ 2 = a + T ^ 2 := Real.sq_sqrt (by nlinarith)
  have hv_sq : v ^ 2 = b + T ^ 2 := Real.sq_sqrt (by nlinarith)
  have hba : b - a = v ^ 2 - u ^ 2 := by linarith
  rw [hba]
  field_simp [hu_pos.ne']
  ring

/-- **Concave tangent majorizer for `s ↦ √(s + T²)`**: for `0 < T` and `0 ≤ a`, `0 ≤ b`,
$\sqrt{b + T^2} \le \sqrt{a + T^2} + \frac{b - a}{2 \sqrt{a + T^2}}$. -/
theorem sqrt_add_sq_le_tangent {T a b : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (b + T ^ 2) ≤
      Real.sqrt (a + T ^ 2) + (b - a) / (2 * Real.sqrt (a + T ^ 2)) := by
  have hu_pos : 0 < Real.sqrt (a + T ^ 2) := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hT])
  have hgap := sqrt_tangent_gap_eq hT ha hb
  have hnonneg : 0 ≤ (Real.sqrt (b + T ^ 2) - Real.sqrt (a + T ^ 2)) ^ 2 /
      (2 * Real.sqrt (a + T ^ 2)) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- **Strict tangent majorization iff `b ≠ a`**: for `0 < T` and `0 ≤ a`, `0 ≤ b`,
$\sqrt{b + T^2} < \sqrt{a + T^2} + \frac{b - a}{2 \sqrt{a + T^2}}$ holds if and only if
$b \neq a$. -/
theorem sqrt_add_sq_lt_tangent_iff {T a b : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (b + T ^ 2) <
        Real.sqrt (a + T ^ 2) + (b - a) / (2 * Real.sqrt (a + T ^ 2)) ↔ b ≠ a := by
  have hu_pos : 0 < Real.sqrt (a + T ^ 2) := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hT])
  have hgap := sqrt_tangent_gap_eq hT ha hb
  constructor
  · intro hlt hba
    subst hba
    simp at hlt
  · intro hne
    have hsqrt_ne : Real.sqrt (b + T ^ 2) ≠ Real.sqrt (a + T ^ 2) := by
      intro hsq
      have h1 : (Real.sqrt (b + T ^ 2)) ^ 2 = (Real.sqrt (a + T ^ 2)) ^ 2 :=
        congr_arg (· ^ 2) hsq
      rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)] at h1
      exact hne (by linarith)
    have hpos : 0 < (Real.sqrt (b + T ^ 2) - Real.sqrt (a + T ^ 2)) ^ 2 /
        (2 * Real.sqrt (a + T ^ 2)) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hsqrt_ne)) (by positivity)
    linarith

private lemma sqrt_norm_sq_add_sq_convex_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℝ} (hT : 0 < T) (w₁ w₂ : E) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    Real.sqrt (‖t₁ • w₁ + t₂ • w₂‖ ^ 2 + T ^ 2) ≤
      t₁ * Real.sqrt (‖w₁‖ ^ 2 + T ^ 2) + t₂ * Real.sqrt (‖w₂‖ ^ 2 + T ^ 2) := by
  have hrhs_nonneg : 0 ≤ t₁ * Real.sqrt (‖w₁‖ ^ 2 + T ^ 2) +
      t₂ * Real.sqrt (‖w₂‖ ^ 2 + T ^ 2) := by positivity
  rw [← Real.sqrt_sq hrhs_nonneg]
  refine Real.sqrt_le_sqrt ?_
  have h1sq : (Real.sqrt (‖w₁‖ ^ 2 + T ^ 2)) ^ 2 = ‖w₁‖ ^ 2 + T ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h2sq : (Real.sqrt (‖w₂‖ ^ 2 + T ^ 2)) ^ 2 = ‖w₂‖ ^ 2 + T ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hprod : ⟪w₁, w₂⟫ + T ^ 2 ≤
      Real.sqrt (‖w₁‖ ^ 2 + T ^ 2) * Real.sqrt (‖w₂‖ ^ 2 + T ^ 2) := by
    rcases le_or_gt (⟪w₁, w₂⟫ + T ^ 2) 0 with hnp | hp
    · exact hnp.trans (by positivity)
    · rw [← Real.sqrt_sq hp.le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hcs_sq : ⟪w₁, w₂⟫ ^ 2 ≤ ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 := by
        have habs := abs_real_inner_le_norm w₁ w₂
        have hmul := mul_self_le_mul_self (abs_nonneg _) habs
        rw [← sq_abs ⟪w₁, w₂⟫, sq, sq, sq]
        nlinarith [abs_nonneg ⟪w₁, w₂⟫]
      have hnorm_sub : 0 ≤ ‖w₁ - w₂‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hnorm_sub
      nlinarith [sq_pos_of_pos hT]
  have hexp : ‖t₁ • w₁ + t₂ • w₂‖ ^ 2 + T ^ 2 =
      t₁ ^ 2 * (‖w₁‖ ^ 2 + T ^ 2) + t₂ ^ 2 * (‖w₂‖ ^ 2 + T ^ 2) +
        2 * t₁ * t₂ * (⟪w₁, w₂⟫ + T ^ 2) := by
    have ht_sq : T ^ 2 = (t₁ + t₂) ^ 2 * T ^ 2 := by rw [ht, one_pow, one_mul]
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [sq_abs t₁, sq_abs t₂, abs_of_nonneg ht₁, abs_of_nonneg ht₂, ht_sq]
  nlinarith [mul_nonneg ht₁ ht₂, h1sq, h2sq, hprod]

private lemma sqrt_norm_sq_add_sq_strict_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℝ} (hT : 0 < T) {w₁ w₂ : E} (hw : w₁ ≠ w₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht : t₁ + t₂ = 1) :
    Real.sqrt (‖t₁ • w₁ + t₂ • w₂‖ ^ 2 + T ^ 2) <
      t₁ * Real.sqrt (‖w₁‖ ^ 2 + T ^ 2) + t₂ * Real.sqrt (‖w₂‖ ^ 2 + T ^ 2) := by
  have hrhs_pos : 0 < t₁ * Real.sqrt (‖w₁‖ ^ 2 + T ^ 2) +
      t₂ * Real.sqrt (‖w₂‖ ^ 2 + T ^ 2) := by
    have : 0 < Real.sqrt (‖w₁‖ ^ 2 + T ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  rw [← Real.sqrt_sq hrhs_pos.le]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have h1sq : (Real.sqrt (‖w₁‖ ^ 2 + T ^ 2)) ^ 2 = ‖w₁‖ ^ 2 + T ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h2sq : (Real.sqrt (‖w₂‖ ^ 2 + T ^ 2)) ^ 2 = ‖w₂‖ ^ 2 + T ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hprod_lt : ⟪w₁, w₂⟫ + T ^ 2 <
      Real.sqrt (‖w₁‖ ^ 2 + T ^ 2) * Real.sqrt (‖w₂‖ ^ 2 + T ^ 2) := by
    rcases le_or_gt (⟪w₁, w₂⟫ + T ^ 2) 0 with hnp | hp
    · exact lt_of_le_of_lt hnp (mul_pos (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_pos.mpr (by positivity)))
    · rw [← Real.sqrt_sq hp.le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      have hdiff_pos : 0 < ‖w₁ - w₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
      rw [norm_sub_sq_real] at hdiff_pos
      have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT
      have hcs_sq : ⟪w₁, w₂⟫ ^ 2 ≤ ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 := by
        have habs := abs_real_inner_le_norm w₁ w₂
        have hmul := mul_self_le_mul_self (abs_nonneg _) habs
        rw [← sq_abs ⟪w₁, w₂⟫, sq, sq, sq]
        nlinarith [abs_nonneg ⟪w₁, w₂⟫]
      nlinarith
  have hexp : ‖t₁ • w₁ + t₂ • w₂‖ ^ 2 + T ^ 2 =
      t₁ ^ 2 * (‖w₁‖ ^ 2 + T ^ 2) + t₂ ^ 2 * (‖w₂‖ ^ 2 + T ^ 2) +
        2 * t₁ * t₂ * (⟪w₁, w₂⟫ + T ^ 2) := by
    have ht_sq : T ^ 2 = (t₁ + t₂) ^ 2 * T ^ 2 := by rw [ht, one_pow, one_mul]
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [sq_abs t₁, sq_abs t₂, abs_of_pos ht₁, abs_of_pos ht₂, ht_sq]
  have htt : 0 < 2 * t₁ * t₂ := by positivity
  nlinarith [h1sq, h2sq, mul_lt_mul_of_pos_left hprod_lt htt]

end SmoothedTVIntegrand

/-! ### 4. FEM Basis in `W1p0`, Smoothed TV Prior, and Lagged Diffusivity Matrix -/

section FEMAndLaggedDiffMatrix

variable {d Nc : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}

/-- Finite element interpolant $\sum_{j=1}^{N_c} c_j \phi_j \in W^{1,2}(\Omega)$ associated with
a basis family `φ : Fin Nc → TauCeti.W1p0 volume Omega 2` and coefficient vector `c : Fin Nc →
ℝ`. -/
noncomputable def femInterpolant (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (c : Fin Nc → ℝ) : TauCeti.W1p volume Omega 2 :=
  ∑ j : Fin Nc, c j • (φ j).1

/-- Definitional unfolding of `femInterpolant`. -/
lemma femInterpolant_def (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c : Fin Nc → ℝ) :
    femInterpolant φ c = ∑ j : Fin Nc, c j • (φ j).1 := rfl

@[simp, grind =]
lemma femInterpolant_zero (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) :
    femInterpolant φ 0 = 0 := by
  simp [femInterpolant_def]

/-- Every finite element interpolant `femInterpolant φ c` belongs to the zero-trace Sobolev
subspace `TauCeti.w1p0Submodule volume Omega 2` ($H^1_0(\Omega)$). -/
theorem femInterpolant_mem_w1p0Submodule (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (c : Fin Nc → ℝ) :
    femInterpolant φ c ∈ TauCeti.w1p0Submodule volume Omega 2 := by
  rw [femInterpolant_def]
  exact Submodule.sum_mem (TauCeti.w1p0Submodule volume Omega 2).toSubmodule
    fun j _ ↦ Submodule.smul_mem _ (c j) (φ j).2

private lemma gradient_femInterpolant_eq_sum (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (c : Fin Nc → ℝ) :
    TauCeti.W1p.gradient (femInterpolant φ c) =
      ∑ j : Fin Nc, c j • TauCeti.W1p.gradient (φ j).1 := by
  rw [femInterpolant_def, ← TauCeti.W1p.gradientL_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, TauCeti.W1p.gradientL_apply]

private lemma gradient_femInterpolant_ae_eq (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (c : Fin Nc → ℝ) :
    ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))),
      TauCeti.W1p.gradient (femInterpolant φ c) x =
        ∑ j : Fin Nc, c j • TauCeti.W1p.gradient (φ j).1 x := by
  have hsum := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin Nc))
    fun j ↦ c j • TauCeti.W1p.gradient (φ j).1
  have hsmul : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))),
      ∀ j : Fin Nc, (c j • TauCeti.W1p.gradient (φ j).1) x =
        c j • TauCeti.W1p.gradient (φ j).1 x :=
    Filter.eventually_all.mpr fun j ↦ Lp.coeFn_smul (c j) (TauCeti.W1p.gradient (φ j).1)
  filter_upwards [hsum, hsmul] with x hx_sum hx_smul
  rw [gradient_femInterpolant_eq_sum, hx_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hx_smul j

/-- Smoothed total variation prior potential
$\Phi(c) = \int_\Omega \sqrt{\|\sum_{j=1}^{N_c} c_j \nabla \phi_j(x)\|^2 + T^2}\,\mathrm{d}x$. -/
noncomputable def smoothedTVPrior (T : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (c : Fin Nc → ℝ) : ℝ :=
  ∫ x, Real.sqrt (‖∑ j : Fin Nc, c j • TauCeti.W1p.gradient (φ j).1 x‖ ^ 2 + T ^ 2)
    ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))

/-- Definitional unfolding of `smoothedTVPrior`. -/
lemma smoothedTVPrior_def (T : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c : Fin Nc → ℝ) :
    smoothedTVPrior T φ c =
      ∫ x, Real.sqrt (‖∑ j : Fin Nc, c j • TauCeti.W1p.gradient (φ j).1 x‖ ^ 2 + T ^ 2)
        ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := rfl

/-- Identification of `smoothedTVPrior T φ c` with the Sobolev weak-gradient integral of
`femInterpolant φ c` over $\Omega$. -/
theorem smoothedTVPrior_eq_integral_femInterpolant (T : ℝ)
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c : Fin Nc → ℝ) :
    smoothedTVPrior T φ c =
      ∫ x, Real.sqrt (‖TauCeti.W1p.gradient (femInterpolant φ c) x‖ ^ 2 + T ^ 2)
        ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  rw [smoothedTVPrior_def]
  refine integral_congr_ae ?_
  filter_upwards [gradient_femInterpolant_ae_eq φ c] with x hx
  rw [hx]

/-- Lagged diffusivity elliptic stiffness matrix $\Theta(c) \in \mathbb{R}^{N_c \times N_c}$:
$\Theta_{i,j}(c) = \int_\Omega (\sqrt{\|\nabla c(x)\|^2 + T^2})^{-1}
\langle \nabla \phi_i(x), \nabla \phi_j(x) \rangle\,\mathrm{d}x$. -/
noncomputable def laggedDiffMatrix (T : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (c : Fin Nc → ℝ) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  Matrix.of fun i j ↦
    ∫ x, (Real.sqrt (‖∑ l : Fin Nc, c l • TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
      ⟪TauCeti.W1p.gradient (φ i).1 x, TauCeti.W1p.gradient (φ j).1 x⟫
      ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))

/-- Definitional unfolding of `laggedDiffMatrix`. -/
lemma laggedDiffMatrix_def (T : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c : Fin Nc → ℝ) :
    laggedDiffMatrix T φ c = Matrix.of fun i j ↦
      ∫ x, (Real.sqrt (‖∑ l : Fin Nc, c l • TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
        ⟪TauCeti.W1p.gradient (φ i).1 x, TauCeti.W1p.gradient (φ j).1 x⟫
        ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := rfl

@[simp, grind =]
lemma laggedDiffMatrix_apply (T : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c : Fin Nc → ℝ)
    (i j : Fin Nc) :
    laggedDiffMatrix T φ c i j =
      ∫ x, (Real.sqrt (‖∑ l : Fin Nc, c l • TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
        ⟪TauCeti.W1p.gradient (φ i).1 x, TauCeti.W1p.gradient (φ j).1 x⟫
        ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := rfl

section AnalyticHelpers

private lemma aestronglyMeasurable_gradComb (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (c : Fin Nc → ℝ) :
    AEStronglyMeasurable
      (fun x ↦ ∑ j : Fin Nc, c j • TauCeti.W1p.gradient (φ j).1 x)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (φ j).1)).const_smul (c j)

private lemma aestronglyMeasurable_tvIntegrand (T : ℝ)
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c : Fin Nc → ℝ) :
    AEStronglyMeasurable
      (fun x ↦ Real.sqrt (‖∑ j : Fin Nc, c j • TauCeti.W1p.gradient (φ j).1 x‖ ^ 2 + T ^ 2))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦
      Real.sqrt (‖w‖ ^ 2 + T ^ 2)) := by fun_prop
  exact hcont.comp_aestronglyMeasurable (aestronglyMeasurable_gradComb φ c)

private lemma aestronglyMeasurable_inv_tvIntegrand (T : ℝ)
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c : Fin Nc → ℝ) :
    AEStronglyMeasurable
      (fun x ↦ (Real.sqrt (‖∑ j : Fin Nc, c j •
        TauCeti.W1p.gradient (φ j).1 x‖ ^ 2 + T ^ 2))⁻¹)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  MeasureTheory.AEStronglyMeasurable.inv₀ (aestronglyMeasurable_tvIntegrand T φ c)

private lemma integrable_norm_grad_of_isBounded
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (j : Fin Nc) :
    Integrable (fun x ↦ ‖TauCeti.W1p.gradient (φ j).1 x‖)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  let _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hOmega.measure_lt_top⟩
  exact ((Lp.memLp (TauCeti.W1p.gradient (φ j).1)).integrable one_le_two).norm

private lemma integrable_sum_norm_grad_of_isBounded
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) :
    Integrable (fun x ↦ ∑ j : Fin Nc, ‖TauCeti.W1p.gradient (φ j).1 x‖)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  integrable_finsetSum Finset.univ fun j _ ↦ integrable_norm_grad_of_isBounded hOmega φ j

private lemma integrable_tvIntegrand_of_isBounded (T : ℝ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c : Fin Nc → ℝ) :
    Integrable
      (fun x ↦ Real.sqrt (‖∑ j : Fin Nc, c j • TauCeti.W1p.gradient (φ j).1 x‖ ^ 2 + T ^ 2))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let _ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hOmega.measure_lt_top⟩
  have hdom : Integrable (fun x ↦ (∑ j : Fin Nc, |c j| *
      ‖TauCeti.W1p.gradient (φ j).1 x‖) + |T|) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_norm_grad_of_isBounded hOmega φ j).const_mul |c j|).add (integrable_const |T|)
  refine hdom.mono' (aestronglyMeasurable_tvIntegrand T φ c) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : Real.sqrt (‖∑ j : Fin Nc, c j • TauCeti.W1p.gradient (φ j).1 x‖ ^ 2 + T ^ 2) ≤
      ‖∑ j : Fin Nc, c j • TauCeti.W1p.gradient (φ j).1 x‖ + |T| := by
    set u := ‖∑ j : Fin Nc, c j • TauCeti.W1p.gradient (φ j).1 x‖
    have hu : 0 ≤ u := norm_nonneg _
    rw [← Real.sqrt_sq (by positivity : 0 ≤ u + |T|)]
    exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg T, sq_abs T])
  have h2 : ‖∑ j : Fin Nc, c j • TauCeti.W1p.gradient (φ j).1 x‖ ≤
      ∑ j : Fin Nc, |c j| * ‖TauCeti.W1p.gradient (φ j).1 x‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
  linarith

private lemma integrable_norm_mul_grad (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (i j : Fin Nc) :
    Integrable
      (fun x ↦ ‖TauCeti.W1p.gradient (φ i).1 x‖ * ‖TauCeti.W1p.gradient (φ j).1 x‖)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  (Lp.memLp (TauCeti.W1p.gradient (φ i).1)).norm.integrable_mul
    (Lp.memLp (TauCeti.W1p.gradient (φ j).1)).norm

private lemma integrable_laggedDiffEntry {T : ℝ} (hT : 0 < T)
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c : Fin Nc → ℝ) (i j : Fin Nc) :
    Integrable
      (fun x ↦ (Real.sqrt (‖∑ l : Fin Nc, c l • TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
        ⟪TauCeti.W1p.gradient (φ i).1 x, TauCeti.W1p.gradient (φ j).1 x⟫)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  have hdom : Integrable (fun x ↦ T⁻¹ *
      (‖TauCeti.W1p.gradient (φ i).1 x‖ * ‖TauCeti.W1p.gradient (φ j).1 x‖)) μ :=
    (integrable_norm_mul_grad φ i j).const_mul T⁻¹
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (Real.sqrt (‖∑ l : Fin Nc, c l • TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
        ⟪TauCeti.W1p.gradient (φ i).1 x, TauCeti.W1p.gradient (φ j).1 x⟫) μ :=
    (aestronglyMeasurable_inv_tvIntegrand T φ c).mul
      ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient (φ i).1)).inner
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (φ j).1)))
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hsqrt_ge : T ≤ Real.sqrt (‖∑ l : Fin Nc, c l •
      TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2) :=
    le_smoothedTVIntegrand_of_nonneg hT.le _
  have hinv_le : (Real.sqrt (‖∑ l : Fin Nc, c l •
      TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ ≤ T⁻¹ :=
    inv_anti₀ hT hsqrt_ge
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hT hsqrt_ge))]
  exact mul_le_mul hinv_le (abs_real_inner_le_norm _ _) (abs_nonneg _) (inv_pos.mpr hT).le

private lemma inv_sqrt_norm_sum_sq_eq_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Nc : ℕ} (a : ℝ) (w : Fin Nc → ℝ) (g : Fin Nc → E) :
    a * ‖∑ j : Fin Nc, w j • g j‖ ^ 2 =
      ∑ i : Fin Nc, ∑ j : Fin Nc, w i * w j * (a * ⟪g i, g j⟫) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have h_inner : (∑ i : Fin Nc, ⟪w i • g i, ∑ j : Fin Nc, w j • g j⟫) =
      ∑ i : Fin Nc, ∑ j : Fin Nc, w i * w j * ⟪g i, g j⟫ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [h_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma inv_sqrt_norm_sum_sq_eq (T : ℝ)
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c w : Fin Nc → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (Real.sqrt (‖∑ l : Fin Nc, c l • TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
        ‖∑ j : Fin Nc, w j • TauCeti.W1p.gradient (φ j).1 x‖ ^ 2 =
      ∑ i : Fin Nc, ∑ j : Fin Nc, w i * w j *
        ((Real.sqrt (‖∑ l : Fin Nc, c l • TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
          ⟪TauCeti.W1p.gradient (φ i).1 x, TauCeti.W1p.gradient (φ j).1 x⟫) :=
  inv_sqrt_norm_sum_sq_eq_aux _ w (fun j ↦ TauCeti.W1p.gradient (φ j).1 x)

end AnalyticHelpers

/-- On a nonempty bounded open domain $\Omega \subset \mathbb{R}^{d+1}$ with $T > 0$, the lower
bound $T \cdot \mathrm{vol}(\Omega)$ is strictly positive. -/
theorem mul_toReal_volume_pos {T : ℝ} (hT : 0 < T)
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    0 < T * (volume (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))).toReal := by
  have hpos_vol : 0 < volume (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    Omega.isOpen.measure_pos volume hOmega_ne
  have hvol_real : 0 < (volume (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))).toReal :=
    ENNReal.toReal_pos hpos_vol.ne' hOmega_bdd.measure_lt_top.ne
  exact mul_pos hT hvol_real

/-- Uniform positive lower bound `T * (volume Omega).toReal ≤ smoothedTVPrior T φ c` on any
bounded open domain $\Omega$ when $T > 0$. -/
theorem mul_toReal_volume_le_smoothedTVPrior {T : ℝ} (hT : 0 < T)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c : Fin Nc → ℝ) :
    T * (volume (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))).toReal ≤
      smoothedTVPrior T φ c := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let _ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hOmega_bdd.measure_lt_top⟩
  have hconst : ∫ _ : EuclideanSpace ℝ (Fin (d + 1)), T ∂μ =
      T * (volume (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))).toReal := by
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
  rw [← hconst, smoothedTVPrior_def]
  exact integral_mono (integrable_const T) (integrable_tvIntegrand_of_isBounded T hOmega_bdd φ c)
    fun x ↦ le_smoothedTVIntegrand_of_nonneg hT.le _

/-- Strict positivity `0 < smoothedTVPrior T φ c` when `0 < T` and $\Omega$ is nonempty and
bounded (guaranteeing a strictly positive denominator in edge-promoting sequential design's
relative stopping ratio $\Delta\Phi$). -/
theorem smoothedTVPrior_pos {T : ℝ} (hT : 0 < T)
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c : Fin Nc → ℝ) :
    0 < smoothedTVPrior T φ c :=
  lt_of_lt_of_le (mul_toReal_volume_pos hT hOmega_ne hOmega_bdd)
    (mul_toReal_volume_le_smoothedTVPrior hT hOmega_bdd φ c)

/-- Symmetry of `laggedDiffMatrix T φ c` for every `T` and `c`. -/
theorem isSymm_laggedDiffMatrix (T : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (c : Fin Nc → ℝ) : (laggedDiffMatrix T φ c).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, laggedDiffMatrix_apply]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm]

/-- **Exact Fréchet derivative of `smoothedTVPrior`** (`∇_c Φ(c) = Θ(c) c`):
when `0 < T` and $\Omega$ is bounded, `smoothedTVPrior T φ` is Fréchet-differentiable at every
`c : Fin Nc → ℝ` with derivative `v ↦ (laggedDiffMatrix T φ c *ᵥ c) ⬝ᵥ v`. -/
theorem hasFDerivAt_smoothedTVPrior {T : ℝ} (hT : 0 < T)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c : Fin Nc → ℝ) :
    HasFDerivAt (smoothedTVPrior T φ)
      (∑ j : Fin Nc, (laggedDiffMatrix T φ c *ᵥ c) j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nc ↦ ℝ) j) c := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let μ := volume.restrict (Omega : Set E)
  let g : Fin Nc → E → E := fun j x ↦ TauCeti.W1p.gradient (φ j).1 x
  let G : (Fin Nc → ℝ) → E → E := fun w x ↦ ∑ j : Fin Nc, w j • g j x
  let F : (Fin Nc → ℝ) → E → ℝ := fun w x ↦ Real.sqrt (‖G w x‖ ^ 2 + T ^ 2)
  let F' : (Fin Nc → ℝ) → E → ((Fin Nc → ℝ) →L[ℝ] ℝ) := fun w x ↦
    ∑ j : Fin Nc, ((Real.sqrt (‖G w x‖ ^ 2 + T ^ 2))⁻¹ * ⟪G w x, g j x⟫) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nc ↦ ℝ) j
  let bound : E → ℝ := fun x ↦ ∑ j : Fin Nc, ‖g j x‖
  have hpt_deriv : ∀ x : E, ∀ w : Fin Nc → ℝ, HasFDerivAt (F · x) (F' w x) w := fun x w ↦ by
    let Lx : (Fin Nc → ℝ) →L[ℝ] E :=
      ∑ j : Fin Nc, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nc ↦ ℝ) j).smulRight
        (g j x)
    have hLx_apply : (fun u : Fin Nc → ℝ ↦ G u x) = Lx := by
      ext u
      simp [G, Lx, sum_apply]
    have hL : HasFDerivAt (G · x) Lx w := by
      rw [hLx_apply]
      exact Lx.hasFDerivAt (x := w)
    have hpos : 0 < ‖G w x‖ ^ 2 + T ^ 2 := by positivity
    have hsq := ((hL.norm_sq).add_const (T ^ 2)).sqrt hpos.ne'
    convert hsq using 1
    ext v
    have hsqrt_ne : (Real.sqrt (‖G w x‖ ^ 2 + T ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [F', Lx, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sum, real_inner_smul_right, smul_eq_mul]
    rw [nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hsqrt_ne]
  have h_bound : ∀ x : E, ∀ w ∈ (Set.univ : Set (Fin Nc → ℝ)), ‖F' w x‖ ≤ bound x := by
    intro x w _
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun j _ ↦ norm_nonneg (g j x)) fun v ↦ ?_
    have hpos : 0 < Real.sqrt (‖G w x‖ ^ 2 + T ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hle_sqrt : ‖G w x‖ ≤ Real.sqrt (‖G w x‖ ^ 2 + T ^ 2) := by
      have hsq : ‖G w x‖ ^ 2 ≤ ‖G w x‖ ^ 2 + T ^ 2 := le_add_of_nonneg_right (sq_nonneg T)
      exact (Real.sqrt_sq (norm_nonneg (G w x))).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hratio : (Real.sqrt (‖G w x‖ ^ 2 + T ^ 2))⁻¹ * ‖G w x‖ ≤ 1 :=
      (inv_mul_le_iff₀ hpos).mpr (by linarith)
    have hval : F' w x v = (Real.sqrt (‖G w x‖ ^ 2 + T ^ 2))⁻¹ * ⟪G w x, G v x⟫ := by
      simp only [F', G, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        inner_sum, real_inner_smul_right]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hval, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    calc (Real.sqrt (‖G w x‖ ^ 2 + T ^ 2))⁻¹ * |⟪G w x, G v x⟫|
        ≤ (Real.sqrt (‖G w x‖ ^ 2 + T ^ 2))⁻¹ * (‖G w x‖ * ‖G v x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_pos.mpr hpos).le
      _ = ((Real.sqrt (‖G w x‖ ^ 2 + T ^ 2))⁻¹ * ‖G w x‖) * ‖G v x‖ := by ring
      _ ≤ 1 * ‖G v x‖ := mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
      _ = ‖∑ j : Fin Nc, v j • g j x‖ := one_mul _
      _ ≤ ∑ j : Fin Nc, ‖v j • g j x‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin Nc, ‖v‖ * ‖g j x‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (norm_nonneg _)
      _ = bound x * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
  have hF'_meas : AEStronglyMeasurable (F' c) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((aestronglyMeasurable_inv_tvIntegrand T φ c).mul
        ((aestronglyMeasurable_gradComb φ c).inner
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (φ j).1)))).smul_const _
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ)
    (F := F) (F' := F') (x₀ := c) (s := Set.univ) (bound := bound) Filter.univ_mem
    (Eventually.of_forall fun w ↦ aestronglyMeasurable_tvIntegrand T φ w)
    (integrable_tvIntegrand_of_isBounded T hOmega φ c) hF'_meas
    (Eventually.of_forall h_bound)
    (integrable_sum_norm_grad_of_isBounded hOmega φ)
    (Eventually.of_forall fun x w _ ↦ hpt_deriv x w)
  have hint_F' : ∫ x, F' c x ∂μ = ∑ j : Fin Nc, (laggedDiffMatrix T φ c *ᵥ c) j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nc ↦ ℝ) j := by
    have hint_term : ∀ j : Fin Nc, Integrable (fun x ↦
        (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ⟪G c x, g j x⟫) μ := fun j ↦ by
      have hrew : (fun x ↦ (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ⟪G c x, g j x⟫) =
          fun x ↦ ∑ i : Fin Nc, c i *
            ((Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ⟪g i x, g j x⟫) := by
        ext x
        simp only [G, sum_inner, real_inner_smul_left, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hrew]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_laggedDiffEntry hT φ c i j).const_mul (c i)
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint_term j).smul_const _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_const]
    congr 1
    have hrew : (fun x ↦ (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ⟪G c x, g j x⟫) =
        fun x ↦ ∑ i : Fin Nc, c i *
          ((Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ⟪g j x, g i x⟫) := by
      ext x
      simp only [G, sum_inner, real_inner_smul_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]; ring
    rw [hrew, integral_finsetSum Finset.univ fun i _ ↦
      (integrable_laggedDiffEntry hT φ c j i).const_mul (c i)]
    simp only [Matrix.mulVec, dotProduct, laggedDiffMatrix_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, mul_comm]
  rw [hint_F'] at hmain
  exact hmain

/-- Directional evaluation `fderiv ℝ (smoothedTVPrior T φ) c v = (laggedDiffMatrix T φ c *ᵥ c)
⬝ᵥ v` when `0 < T` and $\Omega$ is bounded. -/
theorem fderiv_smoothedTVPrior_apply {T : ℝ} (hT : 0 < T)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c v : Fin Nc → ℝ) :
    fderiv ℝ (smoothedTVPrior T φ) c v = (laggedDiffMatrix T φ c *ᵥ c) ⬝ᵥ v := by
  rw [(hasFDerivAt_smoothedTVPrior hT hOmega φ c).fderiv]
  simp [dotProduct, sum_apply, smul_apply]

private lemma quad_laggedDiffMatrix_eq_integral {T : ℝ} (hT : 0 < T)
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c v : Fin Nc → ℝ) :
    v ⬝ᵥ (laggedDiffMatrix T φ c *ᵥ v) =
      ∫ x, (Real.sqrt (‖∑ l : Fin Nc, c l • TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
        ‖∑ j : Fin Nc, v j • TauCeti.W1p.gradient (φ j).1 x‖ ^ 2
        ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  have h_row : ∀ i : Fin Nc, v i * (laggedDiffMatrix T φ c *ᵥ v) i =
      ∫ x, ∑ j : Fin Nc, v i * v j *
        ((Real.sqrt (‖∑ l : Fin Nc, c l • TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
          ⟪TauCeti.W1p.gradient (φ i).1 x, TauCeti.W1p.gradient (φ j).1 x⟫) ∂μ := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, laggedDiffMatrix_apply, Finset.mul_sum]
    have hterm : ∑ j : Fin Nc, v i * ((∫ x, (Real.sqrt (‖∑ l : Fin Nc, c l •
        TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
        ⟪TauCeti.W1p.gradient (φ i).1 x, TauCeti.W1p.gradient (φ j).1 x⟫ ∂μ) * v j) =
        ∑ j : Fin Nc, ∫ x, v i * v j * ((Real.sqrt (‖∑ l : Fin Nc, c l •
          TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
          ⟪TauCeti.W1p.gradient (φ i).1 x, TauCeti.W1p.gradient (φ j).1 x⟫) ∂μ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      let fij : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦
        (Real.sqrt (‖∑ l : Fin Nc, c l • TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
          ⟪TauCeti.W1p.gradient (φ i).1 x, TauCeti.W1p.gradient (φ j).1 x⟫
      have hmul := (integral_const_mul (v i * v j) fij (μ := μ)).symm
      change v i * ((∫ x, fij x ∂μ) * v j) = ∫ x, v i * v j * fij x ∂μ
      rw [← hmul]
      ring
    rw [hterm, ← integral_finsetSum Finset.univ fun j _ ↦
      (integrable_laggedDiffEntry hT φ c i j).const_mul (v i * v j)]
  change ∑ i : Fin Nc, v i * (laggedDiffMatrix T φ c *ᵥ v) i = _
  simp_rw [h_row]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_laggedDiffEntry hT φ c i j).const_mul (v i * v j)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (inv_sqrt_norm_sum_sq_eq T φ c v x).symm)

private lemma eq_zero_of_grad_femInterpolant_ae_zero
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    {v : Fin Nc → ℝ}
    (hgrad_ae : ∀ᵐ x ∂(volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))),
      ∑ j : Fin Nc, v j • TauCeti.W1p.gradient (φ j).1 x = 0) :
    v = 0 := by
  have hgrad_lp : TauCeti.W1p.gradient (femInterpolant φ v) = 0 := by
    apply Lp.ext
    filter_upwards [gradient_femInterpolant_ae_eq φ v, hgrad_ae,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin (d + 1))) 2
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))] with x hx1 hx2 hx0
    rw [hx1, hx2, hx0, Pi.zero_apply]
  obtain ⟨R, hR⟩ := hOmega.subset_ball (0 : EuclideanSpace ℝ (Fin (d + 1)))
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR
    (femInterpolant_mem_w1p0Submodule φ v)
  rw [hgrad_lp, norm_zero, mul_zero] at hpoinc
  have hval_lp : TauCeti.W1p.value (femInterpolant φ v) = 0 := norm_le_zero_iff.mp hpoinc
  have hfem_zero : femInterpolant φ v = 0 :=
    TauCeti.W1p.ext
      (by rw [hval_lp, ← TauCeti.W1p.valueL_apply, map_zero])
      (by rw [hgrad_lp, ← TauCeti.W1p.gradientL_apply, map_zero])
  have hsum_w1p0 : ∑ j : Fin Nc, v j • φ j = 0 := Subtype.ext (by simpa [femInterpolant_def]
    using hfem_zero)
  exact funext (Fintype.linearIndependent_iff.mp hli v hsum_w1p0)

/-- **Strict positive definiteness of `laggedDiffMatrix T φ c`**: when `0 < T`,
$\Omega \subset \mathbb{R}^{d+1}$ is bounded, and `φ` is linearly independent in
`TauCeti.W1p0 volume Omega 2`, `laggedDiffMatrix T φ c` is symmetric positive definite at every
`c : Fin Nc → ℝ` (proved via Poincaré's inequality on $H^1_0(\Omega)$). -/
theorem posDef_laggedDiffMatrix {T : ℝ} (hT : 0 < T)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (c : Fin Nc → ℝ) :
    (laggedDiffMatrix T φ c).PosDef := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_laggedDiffMatrix T φ c)) fun v hv ↦ ?_
  rw [star_trivial, quad_laggedDiffMatrix_eq_integral hT φ c v]
  have hint : Integrable
      (fun x ↦ (Real.sqrt (‖∑ l : Fin Nc, c l • TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
        ‖∑ j : Fin Nc, v j • TauCeti.W1p.gradient (φ j).1 x‖ ^ 2) μ := by
    have hrew : (fun x ↦ (Real.sqrt (‖∑ l : Fin Nc, c l •
        TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
        ‖∑ j : Fin Nc, v j • TauCeti.W1p.gradient (φ j).1 x‖ ^ 2) =
        fun x ↦ ∑ i : Fin Nc, ∑ j : Fin Nc, v i * v j *
          ((Real.sqrt (‖∑ l : Fin Nc, c l • TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
            ⟪TauCeti.W1p.gradient (φ i).1 x, TauCeti.W1p.gradient (φ j).1 x⟫) :=
      funext fun x ↦ inv_sqrt_norm_sum_sq_eq T φ c v x
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_laggedDiffEntry hT φ c i j).const_mul (v i * v j)
  have hnonneg : ∀ x, 0 ≤ (Real.sqrt (‖∑ l : Fin Nc, c l •
      TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
      ‖∑ j : Fin Nc, v j • TauCeti.W1p.gradient (φ j).1 x‖ ^ 2 :=
    fun x ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hge : 0 ≤ ∫ x, (Real.sqrt (‖∑ l : Fin Nc, c l •
      TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ *
      ‖∑ j : Fin Nc, v j • TauCeti.W1p.gradient (φ j).1 x‖ ^ 2 ∂μ :=
    integral_nonneg hnonneg
  refine lt_of_le_of_ne hge fun hzero ↦ hv ?_
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hzero.symm
  refine eq_zero_of_grad_femInterpolant_ae_zero hOmega hli ?_
  filter_upwards [hae] with x hx
  have hpos_inv : 0 < (Real.sqrt (‖∑ l : Fin Nc, c l •
      TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2))⁻¹ :=
    inv_pos.mpr (lt_of_lt_of_le hT (le_smoothedTVIntegrand_of_nonneg hT.le _))
  have hsq_zero : ‖∑ j : Fin Nc, v j • TauCeti.W1p.gradient (φ j).1 x‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hx).resolve_left hpos_inv.ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- Nonsingularity (`IsUnit`) of `laggedDiffMatrix T φ c` at every `c : Fin Nc → ℝ` when `0 < T`,
$\Omega$ is bounded, and `LinearIndependent ℝ φ`. -/
theorem isUnit_laggedDiffMatrix {T : ℝ} (hT : 0 < T)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (c : Fin Nc → ℝ) :
    IsUnit (laggedDiffMatrix T φ c) :=
  (posDef_laggedDiffMatrix hT hOmega hli c).isUnit

section ContinuityConvexityCoercivity

/-- Continuity of `c ↦ laggedDiffMatrix T φ c` on `Fin Nc → ℝ` when `0 < T`. -/
theorem continuous_laggedDiffMatrix {T : ℝ} (hT : 0 < T)
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) :
    Continuous (laggedDiffMatrix T φ) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [laggedDiffMatrix_apply]
  refine MeasureTheory.continuous_of_dominated
    (bound := fun x ↦ T⁻¹ * (‖TauCeti.W1p.gradient (φ i).1 x‖ *
      ‖TauCeti.W1p.gradient (φ j).1 x‖))
    (fun c ↦ (aestronglyMeasurable_inv_tvIntegrand T φ c).mul
      ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient (φ i).1)).inner
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (φ j).1))))
    (fun c ↦ Eventually.of_forall fun x ↦ by
      have hsqrt_ge : T ≤ Real.sqrt (‖∑ l : Fin Nc, c l •
          TauCeti.W1p.gradient (φ l).1 x‖ ^ 2 + T ^ 2) :=
        le_smoothedTVIntegrand_of_nonneg hT.le _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hT hsqrt_ge))]
      exact mul_le_mul (inv_anti₀ hT hsqrt_ge) (abs_real_inner_le_norm _ _)
        (abs_nonneg _) (inv_pos.mpr hT).le)
    ((integrable_norm_mul_grad φ i j).const_mul T⁻¹)
    (Eventually.of_forall fun x ↦ ?_)
  refine Continuous.mul (Continuous.inv₀ ?_ fun c ↦
    (lt_of_lt_of_le hT (le_smoothedTVIntegrand_of_nonneg hT.le _)).ne') continuous_const
  fun_prop

/-- Uniform positive quadratic lower bound for `laggedDiffMatrix T φ c` on any nonempty compact
set `Kset : Set (Fin Nc → ℝ)`. -/
theorem exists_pos_quad_lower_bound_on_isCompact {T : ℝ} (hT : 0 < T)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    {Kset : Set (Fin Nc → ℝ)} (hK_comp : IsCompact Kset) (hK_ne : Kset.Nonempty) :
    ∃ α > 0, ∀ c ∈ Kset, ∀ v : Fin Nc → ℝ,
      α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (laggedDiffMatrix T φ c *ᵥ v) := by
  rcases Nat.eq_zero_or_pos Nc with rfl | hNc
  · refine ⟨1, one_pos, fun c _ v ↦ ?_⟩
    simp [Subsingleton.elim v 0]
  · let _ : Nonempty (Fin Nc) := ⟨⟨0, hNc⟩⟩
    let S : Set (EuclideanSpace ℝ (Fin Nc)) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    let q : (Fin Nc → ℝ) × EuclideanSpace ℝ (Fin Nc) → ℝ :=
      fun p ↦ p.2.ofLp ⬝ᵥ (laggedDiffMatrix T φ p.1 *ᵥ p.2.ofLp)
    have hq_cont : Continuous q := by
      have hθ := continuous_laggedDiffMatrix hT φ
      have hofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin Nc) → Fin Nc → ℝ) :=
        PiLp.continuous_ofLp 2 _
      refine Continuous.dotProduct (hofLp.comp continuous_snd) ?_
      exact Continuous.matrix_mulVec (hθ.comp continuous_fst) (hofLp.comp continuous_snd)
    obtain ⟨⟨c₀, u₀⟩, ⟨hc₀, hu₀⟩, hmin⟩ :=
      (hK_comp.prod hS_comp).exists_isMinOn (hK_ne.prod hS_ne) hq_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀
    have hu₀_ne : u₀.ofLp ≠ 0 := by
      intro h0
      have : u₀ = 0 := by ext i; exact congr_fun h0 i
      simp [this] at hu₀_norm
    have hα_pos : 0 < q (c₀, u₀) := by
      simpa [q, star_trivial] using
        (posDef_laggedDiffMatrix hT hOmega hli c₀).dotProduct_mulVec_pos hu₀_ne
    refine ⟨q (c₀, u₀), hα_pos, fun c hc v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · let ve : EuclideanSpace ℝ (Fin Nc) := WithLp.toLp 2 v
      have hve_pos : 0 < ‖ve‖ := norm_pos_iff.mpr fun h0 ↦ hv (funext fun i ↦ congr_fun
        (congr_arg WithLp.ofLp h0) i)
      let u : EuclideanSpace ℝ (Fin Nc) := ‖ve‖⁻¹ • ve
      have hu_mem : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hve_pos.ne']
      have hle : q (c₀, u₀) ≤ q (c, u) := hmin ⟨hc, hu_mem⟩
      have hnorm_sq : ‖ve‖ ^ 2 = v ⬝ᵥ v := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [ve, dotProduct, sq]
      have hscale : q (c, u) = (‖ve‖ ^ 2)⁻¹ * (v ⬝ᵥ (laggedDiffMatrix T φ c *ᵥ v)) := by
        have hu_ofLp : u.ofLp = ‖ve‖⁻¹ • v := rfl
        simp only [q, hu_ofLp, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [hscale, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hve_pos), hnorm_sq] at hle
      exact hle

/-- Half-quadratic majorization of `smoothedTVPrior`: for `0 < T` and bounded $\Omega$,
$\Phi(c') \le \Phi(c) + \frac{1}{2}\big(c' \cdot (\Theta(c) c') - c \cdot (\Theta(c) c)\big)$. -/
theorem smoothedTVPrior_le_quad_majorant {T : ℝ} (hT : 0 < T)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (c c' : Fin Nc → ℝ) :
    smoothedTVPrior T φ c' ≤
      smoothedTVPrior T φ c +
        2⁻¹ * (c' ⬝ᵥ (laggedDiffMatrix T φ c *ᵥ c') - c ⬝ᵥ (laggedDiffMatrix T φ c *ᵥ c)) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let G : (Fin Nc → ℝ) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun w x ↦ ∑ l : Fin Nc, w l • TauCeti.W1p.gradient (φ l).1 x
  have hpt : ∀ x, Real.sqrt (‖G c' x‖ ^ 2 + T ^ 2) ≤
      Real.sqrt (‖G c x‖ ^ 2 + T ^ 2) +
        2⁻¹ * ((Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c' x‖ ^ 2 -
          (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c x‖ ^ 2) := fun x ↦ by
    have htan := sqrt_add_sq_le_tangent hT (sq_nonneg ‖G c x‖) (sq_nonneg ‖G c' x‖)
    have hpos : (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2)) ≠ 0 :=
      (lt_of_lt_of_le hT (le_smoothedTVIntegrand_of_nonneg hT.le _)).ne'
    have hrew : (‖G c' x‖ ^ 2 - ‖G c x‖ ^ 2) / (2 * Real.sqrt (‖G c x‖ ^ 2 + T ^ 2)) =
        2⁻¹ * ((Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c' x‖ ^ 2 -
          (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c x‖ ^ 2) := by
      field_simp [hpos]
    linarith
  have hint_quad : ∀ w : Fin Nc → ℝ, Integrable (fun x ↦
      (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G w x‖ ^ 2) μ := fun w ↦ by
    have hrew : (fun x ↦ (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G w x‖ ^ 2) =
        fun x ↦ ∑ i : Fin Nc, ∑ j : Fin Nc, w i * w j *
          ((Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ *
            ⟪TauCeti.W1p.gradient (φ i).1 x, TauCeti.W1p.gradient (φ j).1 x⟫) :=
      funext fun x ↦ inv_sqrt_norm_sum_sq_eq T φ c w x
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_laggedDiffEntry hT φ c i j).const_mul (w i * w j)
  have hint_rhs : Integrable (fun x ↦ Real.sqrt (‖G c x‖ ^ 2 + T ^ 2) +
      2⁻¹ * ((Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c' x‖ ^ 2 -
        (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c x‖ ^ 2)) μ :=
    (integrable_tvIntegrand_of_isBounded T hOmega φ c).add
      (((hint_quad c').sub (hint_quad c)).const_mul 2⁻¹)
  have hmono := integral_mono (integrable_tvIntegrand_of_isBounded T hOmega φ c') hint_rhs hpt
  have hadd_eq : ∫ x, (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2) +
      2⁻¹ * ((Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c' x‖ ^ 2 -
        (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c x‖ ^ 2)) ∂μ =
      ∫ x, Real.sqrt (‖G c x‖ ^ 2 + T ^ 2) ∂μ +
        ∫ x, 2⁻¹ * ((Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c' x‖ ^ 2 -
          (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c x‖ ^ 2) ∂μ :=
    integral_add (integrable_tvIntegrand_of_isBounded T hOmega φ c)
      (((hint_quad c').sub (hint_quad c)).const_mul 2⁻¹)
  have hmul_eq : ∫ x, 2⁻¹ * ((Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c' x‖ ^ 2 -
      (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c x‖ ^ 2) ∂μ =
      2⁻¹ * ∫ x, ((Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c' x‖ ^ 2 -
        (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c x‖ ^ 2) ∂μ :=
    integral_const_mul _ _
  have hsub_eq : ∫ x, ((Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c' x‖ ^ 2 -
      (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c x‖ ^ 2) ∂μ =
      ∫ x, (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c' x‖ ^ 2 ∂μ -
        ∫ x, (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c x‖ ^ 2 ∂μ :=
    integral_sub (hint_quad c') (hint_quad c)
  have hq1 : ∫ x, (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c' x‖ ^ 2 ∂μ =
      c' ⬝ᵥ (laggedDiffMatrix T φ c *ᵥ c') :=
    (quad_laggedDiffMatrix_eq_integral hT φ c c').symm
  have hq0 : ∫ x, (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c x‖ ^ 2 ∂μ =
      c ⬝ᵥ (laggedDiffMatrix T φ c *ᵥ c) :=
    (quad_laggedDiffMatrix_eq_integral hT φ c c).symm
  have hrhs_eq : ∫ x, (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2) +
      2⁻¹ * ((Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c' x‖ ^ 2 -
        (Real.sqrt (‖G c x‖ ^ 2 + T ^ 2))⁻¹ * ‖G c x‖ ^ 2)) ∂μ =
      smoothedTVPrior T φ c +
        2⁻¹ * (c' ⬝ᵥ (laggedDiffMatrix T φ c *ᵥ c') - c ⬝ᵥ (laggedDiffMatrix T φ c *ᵥ c)) := by
    rw [hadd_eq, hmul_eq, hsub_eq, hq1, hq0]
    rfl
  exact hmono.trans_eq hrhs_eq

/-- Strict convexity of `smoothedTVPrior T φ` on `Set.univ` when `0 < T`, $\Omega$ is bounded, and
`LinearIndependent ℝ φ`. -/
theorem strictConvexOn_smoothedTVPrior {T : ℝ} (hT : 0 < T)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ) :
    StrictConvexOn ℝ Set.univ (smoothedTVPrior T φ) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let G : (Fin Nc → ℝ) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun w x ↦ ∑ j : Fin Nc, w j • TauCeti.W1p.gradient (φ j).1 x
  refine ⟨convex_univ, fun c₁ _ c₂ _ hc t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  have hcomb : ∀ x, G (t₁ • c₁ + t₂ • c₂) x = t₁ • G c₁ x + t₂ • G c₂ x := fun x ↦ by
    simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.smul_sum]
  let Δ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦
    t₁ * Real.sqrt (‖G c₁ x‖ ^ 2 + T ^ 2) + t₂ * Real.sqrt (‖G c₂ x‖ ^ 2 + T ^ 2) -
      Real.sqrt (‖G (t₁ • c₁ + t₂ • c₂) x‖ ^ 2 + T ^ 2)
  have hΔ_nonneg : ∀ x, 0 ≤ Δ x := fun x ↦ by
    dsimp only [Δ]
    rw [hcomb x, sub_nonneg]
    exact sqrt_norm_sq_add_sq_convex_le hT (G c₁ x) (G c₂ x) ht₁.le ht₂.le ht
  have hΔ_int : Integrable Δ μ :=
    (((integrable_tvIntegrand_of_isBounded T hOmega φ c₁).const_mul t₁).add
      ((integrable_tvIntegrand_of_isBounded T hOmega φ c₂).const_mul t₂)).sub
      (integrable_tvIntegrand_of_isBounded T hOmega φ (t₁ • c₁ + t₂ • c₂))
  have hint_eq : ∫ x, Δ x ∂μ =
      t₁ * smoothedTVPrior T φ c₁ + t₂ * smoothedTVPrior T φ c₂ -
        smoothedTVPrior T φ (t₁ • c₁ + t₂ • c₂) := by
    have hsub := integral_sub
      (((integrable_tvIntegrand_of_isBounded T hOmega φ c₁).const_mul t₁).add
        ((integrable_tvIntegrand_of_isBounded T hOmega φ c₂).const_mul t₂))
      (integrable_tvIntegrand_of_isBounded T hOmega φ (t₁ • c₁ + t₂ • c₂))
    have hadd := integral_add ((integrable_tvIntegrand_of_isBounded T hOmega φ c₁).const_mul t₁)
      ((integrable_tvIntegrand_of_isBounded T hOmega φ c₂).const_mul t₂)
    have hm1 := integral_const_mul t₁ (fun x ↦ Real.sqrt (‖G c₁ x‖ ^ 2 + T ^ 2)) (μ := μ)
    have hm2 := integral_const_mul t₂ (fun x ↦ Real.sqrt (‖G c₂ x‖ ^ 2 + T ^ 2)) (μ := μ)
    have h1 : (∫ x, (t₁ * Real.sqrt (‖G c₁ x‖ ^ 2 + T ^ 2) +
          t₂ * Real.sqrt (‖G c₂ x‖ ^ 2 + T ^ 2) -
        Real.sqrt (‖G (t₁ • c₁ + t₂ • c₂) x‖ ^ 2 + T ^ 2)) ∂μ) =
        (∫ x, (t₁ * Real.sqrt (‖G c₁ x‖ ^ 2 + T ^ 2) +
          t₂ * Real.sqrt (‖G c₂ x‖ ^ 2 + T ^ 2)) ∂μ) -
        (∫ x, Real.sqrt (‖G (t₁ • c₁ + t₂ • c₂) x‖ ^ 2 + T ^ 2) ∂μ) := hsub
    have h2 : (∫ x, (t₁ * Real.sqrt (‖G c₁ x‖ ^ 2 + T ^ 2) +
          t₂ * Real.sqrt (‖G c₂ x‖ ^ 2 + T ^ 2)) ∂μ) =
        (∫ x, t₁ * Real.sqrt (‖G c₁ x‖ ^ 2 + T ^ 2) ∂μ) +
          (∫ x, t₂ * Real.sqrt (‖G c₂ x‖ ^ 2 + T ^ 2) ∂μ) := hadd
    calc ∫ x, Δ x ∂μ
        = (∫ x, (t₁ * Real.sqrt (‖G c₁ x‖ ^ 2 + T ^ 2) +
            t₂ * Real.sqrt (‖G c₂ x‖ ^ 2 + T ^ 2) -
          Real.sqrt (‖G (t₁ • c₁ + t₂ • c₂) x‖ ^ 2 + T ^ 2)) ∂μ) := rfl
      _ = t₁ * smoothedTVPrior T φ c₁ + t₂ * smoothedTVPrior T φ c₂ -
          smoothedTVPrior T φ (t₁ • c₁ + t₂ • c₂) := by
          rw [h1, h2, hm1, hm2]
          rfl
  have hge : 0 ≤ ∫ x, Δ x ∂μ := integral_nonneg hΔ_nonneg
  have hpos : 0 < ∫ x, Δ x ∂μ := by
    refine lt_of_le_of_ne hge fun hzero ↦ hc ?_
    have hae := (integral_eq_zero_iff_of_nonneg hΔ_nonneg hΔ_int).mp hzero.symm
    have hdiff_zero : c₁ - c₂ = 0 := by
      refine eq_zero_of_grad_femInterpolant_ae_zero hOmega hli ?_
      filter_upwards [hae] with x hx
      have hGx_eq : G c₁ x = G c₂ x := by
        by_contra hne
        have hlt := sqrt_norm_sq_add_sq_strict_lt hT hne ht₁ ht₂ ht
        have hx0 : t₁ * Real.sqrt (‖G c₁ x‖ ^ 2 + T ^ 2) +
            t₂ * Real.sqrt (‖G c₂ x‖ ^ 2 + T ^ 2) -
            Real.sqrt (‖t₁ • G c₁ x + t₂ • G c₂ x‖ ^ 2 + T ^ 2) = 0 := by
          simpa [Δ, hcomb x] using hx
        linarith
      have hsub : (∑ j : Fin Nc, (c₁ - c₂) j • TauCeti.W1p.gradient (φ j).1 x) =
          G c₁ x - G c₂ x := by
        simp only [G, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [hsub, hGx_eq, sub_self]
    exact sub_eq_zero.mp hdiff_zero
  change t₁ • smoothedTVPrior T φ c₁ + t₂ • smoothedTVPrior T φ c₂ >
    smoothedTVPrior T φ (t₁ • c₁ + t₂ • c₂)
  simp only [smul_eq_mul]
  linarith [hint_eq]

/-- Linear coercivity lower bound `β * ‖c‖ ≤ smoothedTVPrior T φ c` (`β > 0`) when
`Nonempty (Fin Nc)`, $\Omega$ is bounded, and `LinearIndependent ℝ φ`. -/
theorem exists_norm_mul_le_smoothedTVPrior [Nonempty (Fin Nc)] {T : ℝ}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ) :
    ∃ β > 0, ∀ c : Fin Nc → ℝ, β * ‖c‖ ≤ smoothedTVPrior T φ c := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))
  let G : (Fin Nc → ℝ) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun w x ↦ ∑ j : Fin Nc, w j • TauCeti.W1p.gradient (φ j).1 x
  let N : (Fin Nc → ℝ) → ℝ := fun w ↦ ∫ x, ‖G w x‖ ∂μ
  have hG_bound : ∀ w : Fin Nc → ℝ, ∀ x,
      ‖G w x‖ ≤ ‖w‖ * ∑ j : Fin Nc, ‖TauCeti.W1p.gradient (φ j).1 x‖ := fun w x ↦ by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm w j) (norm_nonneg _)
  have hN_int : ∀ w : Fin Nc → ℝ, Integrable (fun x ↦ ‖G w x‖) μ := fun w ↦
    ((integrable_sum_norm_grad_of_isBounded hOmega φ).const_mul ‖w‖).mono'
      (aestronglyMeasurable_gradComb φ w).norm (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hG_bound w x)
  let C : ℝ := ∫ x, ∑ j : Fin Nc, ‖TauCeti.W1p.gradient (φ j).1 x‖ ∂μ
  have hC_nonneg : 0 ≤ C :=
    integral_nonneg fun x ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  have hN_lip : LipschitzWith (Real.toNNReal C) N := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [Real.coe_toNNReal C hC_nonneg, Real.dist_eq, dist_eq_norm]
    have hsub_int : |N w₁ - N w₂| = |∫ x, (‖G w₁ x‖ - ‖G w₂ x‖) ∂μ| := by
      dsimp only [N]
      rw [← integral_sub (hN_int w₁) (hN_int w₂)]
    have hnorm_bd : |∫ x, (‖G w₁ x‖ - ‖G w₂ x‖) ∂μ| ≤
        ∫ x, ‖‖G w₁ x‖ - ‖G w₂ x‖‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x ↦ ‖G w₁ x‖ - ‖G w₂ x‖)
    have hmon_bd : ∫ x, ‖‖G w₁ x‖ - ‖G w₂ x‖‖ ∂μ ≤
        ∫ x, ‖w₁ - w₂‖ * ∑ j : Fin Nc, ‖TauCeti.W1p.gradient (φ j).1 x‖ ∂μ := by
      refine integral_mono ((hN_int w₁).sub (hN_int w₂)).norm
        ((integrable_sum_norm_grad_of_isBounded hOmega φ).const_mul ‖w₁ - w₂‖) fun x ↦ ?_
      rw [Real.norm_eq_abs]
      have hsub : G w₁ x - G w₂ x = G (w₁ - w₂) x := by
        simp only [G, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact (abs_norm_sub_norm_le _ _).trans (hsub ▸ hG_bound (w₁ - w₂) x)
    have hrhs_eq : ∫ x, ‖w₁ - w₂‖ * ∑ j : Fin Nc, ‖TauCeti.W1p.gradient (φ j).1 x‖ ∂μ =
        C * ‖w₁ - w₂‖ := by
      rw [integral_const_mul, mul_comm]
    exact hsub_int ▸ (hnorm_bd.trans (hmon_bd.trans hrhs_eq.le))
  let S : Set (Fin Nc → ℝ) := Metric.sphere 0 1
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : Fin Nc → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hN_lip.continuous.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
  have hβ_pos : 0 < N u₀ := by
    refine lt_of_le_of_ne (integral_nonneg fun x ↦ norm_nonneg _) fun hzero ↦ hu₀_ne ?_
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ norm_nonneg _) (hN_int u₀)).mp hzero.symm
    exact eq_zero_of_grad_femInterpolant_ae_zero hOmega hli
      (hae.mono fun x hx ↦ norm_eq_zero.mp hx)
  have hN_le_prior : ∀ w : Fin Nc → ℝ, N w ≤ smoothedTVPrior T φ w := fun w ↦
    integral_mono (hN_int w) (integrable_tvIntegrand_of_isBounded T hOmega φ w) fun x ↦ by
      have habs : ‖G w x‖ ≤ smoothedTVIntegrand T ‖G w x‖ := by
        simpa only [abs_norm] using abs_le_smoothedTVIntegrand T ‖G w x‖
      exact habs
  refine ⟨N u₀, hβ_pos, fun c ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc
    rw [norm_zero, mul_zero, smoothedTVPrior_def]
    exact integral_nonneg fun x ↦ Real.sqrt_nonneg _
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let u : Fin Nc → ℝ := ‖c‖⁻¹ • c
    have hu_mem : u ∈ S := by
      simp [S, u, norm_smul, inv_mul_cancel₀ hc_pos.ne']
    have hle : N u₀ ≤ N u := hmin hu_mem
    have hscale : N u = ‖c‖⁻¹ * N c := by
      dsimp only [N, u]
      have hGu : ∀ x, ‖G (‖c‖⁻¹ • c) x‖ = ‖c‖⁻¹ * ‖G c x‖ := fun x ↦ by
        have : G (‖c‖⁻¹ • c) x = ‖c‖⁻¹ • G c x := by
          simp only [G, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
        rw [this, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hc_pos).le]
      simp_rw [hGu]
      exact integral_const_mul _ _
    rw [hscale, ← div_eq_inv_mul, le_div_iff₀ hc_pos] at hle
    exact hle.trans (hN_le_prior c)

end ContinuityConvexityCoercivity

end FEMAndLaggedDiffMatrix

end Papers.arxiv_2305_19940
