module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Bethge, Maik Pfefferkorn, Alexander
   Rose, Jan Peters, Rolf Findeisen, "Model Predictive Control with Gaussian-Process-Supported
   Dynamical Constraints for Autonomous Vehicles", arXiv:2303.04725 (v1),
   https://arxiv.org/abs/2303.04725v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.Calibration
public import PaperLib.Statistics.GaussianProcess.Posterior
public import PaperLib.Statistics.GaussianProcess.SquaredExponential
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Section 3.1–3.2: Gaussian Process Regression, Conditioning, and Marginal Likelihood

Formalization of Sections 3.1 and 3.2 (`GPModelling.tex`, )
of Johanna Bethge, Maik Pfefferkorn, Alexander Rose, Jan Peters, and Rolf Findeisen, *Model
Predictive Control with Gaussian-Process-Supported Dynamical Constraints for Autonomous Vehicles*,
`arXiv:2303.04725v1`, under standard Lean axioms, built directly on canonical `PaperLib`
Gaussian process carriers (`ProbabilityTheory.IsMeanCovGaussianProcess`, `gpGramMatrix`,
`gpCrossCov`, `nuggetMatrix`, `gpPosteriorMean`, `gpPosteriorCov`, `gpPosteriorVar`,
`simpleKrigingPredMean`, `simpleKrigingPredCov`, `mvnNegLogLik`) and `TauCeti` multivariate
Gaussian conditioning (`TauCeti.Probability.condDistrib_multivariateGaussian`):

1. **Section 3.1 — Basics of Gaussian Process Regression (Equations (5a)–(5b))**:
   multi-test cross-covariance `gpCrossCovMatrix`, noisy training covariance `gpNoisyTrainCov`,
   multi-test posterior mean `gpPosteriorMeanVec` (Eq. (5a)), latent and noisy posterior
   covariances `gpPosteriorLatentCov` and `gpPosteriorNoisyCov` (Eq. (5b)), single-test bridges to
   canonical `ProbabilityTheory.gpPosteriorMean` and `ProbabilityTheory.gpPosteriorVar`, and
   exact measure-theoretic conditioning derivations (`condDistrib_gpLatentTest_eq` and
   `condDistrib_gpNoisyTest_eq`) proving that conditioning the joint prior distribution of a
   Gaussian process on noisy training observations yields $\mathcal{N}(m^+(Z_*), \kappa^+(Z_*))$.
2. **Section 3.2 — Hyperparameter Learning**:
   logarithmic marginal likelihood `gpLogMarginalLikelihood`, exact identities with
   `-ProbabilityTheory.mvnNegLogLik` and
   `Real.log (TauCeti.Probability.multivariateGaussianPDFReal)`, zero-residual upper bound, and
   hyperparameter MLE optimality equivalences (`IsMaxOn`/`IsMinOn`).

## Main declarations

- `Papers.arxiv_2303_04725.gpCrossCovMatrix`, `Papers.arxiv_2303_04725.gpNoisyTrainCov`,
  `Papers.arxiv_2303_04725.posDef_gpNoisyTrainCov`,
  `Papers.arxiv_2303_04725.gpPosteriorMeanVec`, `Papers.arxiv_2303_04725.gpPosteriorLatentCov`,
  `Papers.arxiv_2303_04725.gpPosteriorNoisyCov`, `Papers.arxiv_2303_04725.gpPosteriorNoisyVar`
- `Papers.arxiv_2303_04725.condDistrib_gpLatentTest_eq`,
  `Papers.arxiv_2303_04725.condDistrib_gpNoisyTest_eq`
- `Papers.arxiv_2303_04725.gpLogMarginalLikelihood`,
  `Papers.arxiv_2303_04725.gpLogMarginalLikelihood_eq_neg_mvnNegLogLik`,
  `Papers.arxiv_2303_04725.gpLogMarginalLikelihood_eq_log_multivariateGaussianPDFReal`,
  `isMaxOn_gpLogMarginalLikelihood_iff_isMinOn_mvnNegLogLik`,
  `isMaxOn_gpLogMarginalLikelihood_iff_isMaxOn_multivariateGaussianPDFReal`

## Source correspondence

- `GPModelling.tex`:
  - Section 3.1:
    `gpCrossCovMatrix` through `condDistrib_gpNoisyTest_eq`.
  - Section 3.2 (`GPModelling.tex:32-48`):
    `gpLogMarginalLikelihood` through
    `isMaxOn_gpLogMarginalLikelihood_iff_isMaxOn_multivariateGaussianPDFReal`.

## Formalization Notes

None for Sections 3.1–3.2. See `README.md#formalization-notes`.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal ProbabilityTheory

namespace Papers.arxiv_2303_04725

/-! ## Section 3.1: Basics of Gaussian Process Regression -/

section GPRBasics

variable {E ι ι₁ ι₂ ι_star : Type*}

/-- Finite-sample cross-covariance matrix $\kappa(Z_1, Z_2)$ with entries
$(\kappa(Z_1(i), Z_2(j)))_{i \in \iota_1, j \in \iota_2}$. When $Z_1 = Z_2$, this coincides with
`ProbabilityTheory.gpGramMatrix`. -/
def gpCrossCovMatrix (κ : E → E → ℝ) (Z₁ : ι₁ → E) (Z₂ : ι₂ → E) : Matrix ι₁ ι₂ ℝ :=
  Matrix.of fun i j ↦ κ (Z₁ i) (Z₂ j)

/-- Unfolding equation for `gpCrossCovMatrix`. -/
theorem gpCrossCovMatrix_def (κ : E → E → ℝ) (Z₁ : ι₁ → E) (Z₂ : ι₂ → E) :
    gpCrossCovMatrix κ Z₁ Z₂ = Matrix.of fun i j ↦ κ (Z₁ i) (Z₂ j) := rfl

/-- Entrywise evaluation of `gpCrossCovMatrix`. -/
@[simp, grind =] theorem gpCrossCovMatrix_apply (κ : E → E → ℝ) (Z₁ : ι₁ → E) (Z₂ : ι₂ → E)
    (i : ι₁) (j : ι₂) : gpCrossCovMatrix κ Z₁ Z₂ i j = κ (Z₁ i) (Z₂ j) := rfl

/-- On identical input collections $Z$, `gpCrossCovMatrix κ Z Z` coincides with canonical
`ProbabilityTheory.gpGramMatrix κ Z`. -/
@[simp, grind =] theorem gpCrossCovMatrix_self (κ : E → E → ℝ) (Z : ι → E) :
    gpCrossCovMatrix κ Z Z = ProbabilityTheory.gpGramMatrix κ Z := by
  rw [gpCrossCovMatrix_def, ProbabilityTheory.gpGramMatrix_def]

/-- For a symmetric covariance kernel $\kappa$, transposing $\kappa(Z_1, Z_2)$ yields
$\kappa(Z_2, Z_1)$. -/
theorem gpCrossCovMatrix_transpose {κ : E → E → ℝ} (hκ : ∀ x y, κ x y = κ y x)
    (Z₁ : ι₁ → E) (Z₂ : ι₂ → E) : (gpCrossCovMatrix κ Z₁ Z₂)ᵀ = gpCrossCovMatrix κ Z₂ Z₁ := by
  ext i j; exact hκ (Z₁ j) (Z₂ i)

/-- Noisy training covariance matrix $\kappa_\gamma = \kappa(Z, Z) + \sigma_{\mathrm{n}}^2 I$
expressed directly via `ProbabilityTheory.nuggetMatrix` and `ProbabilityTheory.gpGramMatrix`. -/
def gpNoisyTrainCov [DecidableEq ι] (κ : E → E → ℝ) (Z : ι → E) (σ_n : ℝ) : Matrix ι ι ℝ :=
  ProbabilityTheory.nuggetMatrix (ProbabilityTheory.gpGramMatrix κ Z) (σ_n ^ 2)

/-- Unfolding equation for `gpNoisyTrainCov`. -/
theorem gpNoisyTrainCov_def [DecidableEq ι] (κ : E → E → ℝ) (Z : ι → E) (σ_n : ℝ) :
    gpNoisyTrainCov κ Z σ_n =
      ProbabilityTheory.nuggetMatrix (ProbabilityTheory.gpGramMatrix κ Z) (σ_n ^ 2) := rfl

/-- Entrywise evaluation of `gpNoisyTrainCov`. -/
@[simp, grind =] theorem gpNoisyTrainCov_apply [DecidableEq ι] (κ : E → E → ℝ) (Z : ι → E)
    (σ_n : ℝ) (i j : ι) :
    gpNoisyTrainCov κ Z σ_n i j = κ (Z i) (Z j) + σ_n ^ 2 * (1 : Matrix ι ι ℝ) i j := by
  simp [gpNoisyTrainCov_def]

/-- When $\kappa$ is a covariance kernel and $\sigma_{\mathrm{n}} \ne 0$, `gpNoisyTrainCov` is
strictly positive definite. -/
theorem posDef_gpNoisyTrainCov [DecidableEq ι] {κ : E → E → ℝ}
    (hκ : ProbabilityTheory.IsCovarianceKernel κ) (Z : ι → E) {σ_n : ℝ} (hσ : σ_n ≠ 0) :
    (gpNoisyTrainCov κ Z σ_n).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_gpGramMatrix hκ Z hσ

/-- When $\kappa$ is a covariance kernel and $\sigma_{\mathrm{n}} \ne 0$, `gpNoisyTrainCov` is
invertible. -/
theorem isUnit_gpNoisyTrainCov [Fintype ι] [DecidableEq ι] {κ : E → E → ℝ}
    (hκ : ProbabilityTheory.IsCovarianceKernel κ) (Z : ι → E) {σ_n : ℝ} (hσ : σ_n ≠ 0) :
    IsUnit (gpNoisyTrainCov κ Z σ_n) :=
  ProbabilityTheory.isUnit_nuggetMatrix_gpGramMatrix hκ Z hσ

/-- Multi-test Gaussian process posterior predictive mean vector (Equation (5a)):
$m^+(Z_*) = m(Z_*) + \kappa(Z_*, Z) \kappa_\gamma^{-1} (\gamma - m(Z))$. -/
noncomputable def gpPosteriorMeanVec [Fintype ι] [DecidableEq ι]
    (m : E → ℝ) (κ : E → E → ℝ) (Z : ι → E) (Z_star : ι_star → E) (σ_n : ℝ) (γ : ι → ℝ) :
    ι_star → ℝ :=
  ProbabilityTheory.simpleKrigingPredMean
    (gpNoisyTrainCov κ Z σ_n) (gpCrossCovMatrix κ Z_star Z) γ (m ∘ Z) (m ∘ Z_star)

/-- Explicit matrix-vector formula for `gpPosteriorMeanVec` (Equation (5a)). -/
theorem gpPosteriorMeanVec_eq [Fintype ι] [DecidableEq ι]
    (m : E → ℝ) (κ : E → E → ℝ) (Z : ι → E) (Z_star : ι_star → E) (σ_n : ℝ) (γ : ι → ℝ) :
    gpPosteriorMeanVec m κ Z Z_star σ_n γ =
      (m ∘ Z_star) +
        gpCrossCovMatrix κ Z_star Z *ᵥ ((gpNoisyTrainCov κ Z σ_n)⁻¹ *ᵥ (γ - (m ∘ Z))) := rfl

/-- Coordinatewise evaluation of `gpPosteriorMeanVec`. -/
@[simp, grind =] theorem gpPosteriorMeanVec_apply [Fintype ι] [DecidableEq ι]
    (m : E → ℝ) (κ : E → E → ℝ) (Z : ι → E) (Z_star : ι_star → E) (σ_n : ℝ) (γ : ι → ℝ)
    (i : ι_star) :
    gpPosteriorMeanVec m κ Z Z_star σ_n γ i =
      m (Z_star i) +
        (gpCrossCovMatrix κ Z_star Z *ᵥ ((gpNoisyTrainCov κ Z σ_n)⁻¹ *ᵥ (γ - (m ∘ Z)))) i := rfl

/-- Bridge from multi-test `gpPosteriorMeanVec` to canonical `ProbabilityTheory.gpPosteriorMean`
when the kernel $\kappa$ is symmetric. -/
theorem gpPosteriorMeanVec_eq_gpPosteriorMean [Fintype ι] [DecidableEq ι]
    (m : E → ℝ) {κ : E → E → ℝ} (hκ : ∀ x y, κ x y = κ y x) (Z : ι → E) (Z_star : ι_star → E)
    (σ_n : ℝ) (γ : ι → ℝ) (i : ι_star) :
    gpPosteriorMeanVec m κ Z Z_star σ_n γ i =
      ProbabilityTheory.gpPosteriorMean m κ Z σ_n γ (Z_star i) := by
  simp only [gpPosteriorMeanVec_apply, ProbabilityTheory.gpPosteriorMean_apply,
    ProbabilityTheory.gpCrossCov_def, gpNoisyTrainCov_def, Matrix.mulVec, dotProduct,
    gpCrossCovMatrix_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hκ (Z_star i) (Z j)]; rfl

/-- Multi-test latent (noise-free) Gaussian process posterior covariance matrix:
$\kappa(Z_*, Z_*) - \kappa(Z_*, Z) \kappa_\gamma^{-1} \kappa(Z_*, Z)^\top$. -/
noncomputable def gpPosteriorLatentCov [Fintype ι] [DecidableEq ι]
    (κ : E → E → ℝ) (Z : ι → E) (Z_star : ι_star → E) (σ_n : ℝ) : Matrix ι_star ι_star ℝ :=
  ProbabilityTheory.simpleKrigingPredCov
    (ProbabilityTheory.gpGramMatrix κ Z_star) (gpCrossCovMatrix κ Z_star Z)
    (gpNoisyTrainCov κ Z σ_n)

/-- For a symmetric kernel $\kappa$, `gpPosteriorLatentCov` equals
$\kappa(Z_*, Z_*) - \kappa(Z_*, Z) \kappa_\gamma^{-1} \kappa(Z, Z_*)$. -/
theorem gpPosteriorLatentCov_eq_of_symm [Fintype ι] [DecidableEq ι]
    {κ : E → E → ℝ} (hκ : ∀ x y, κ x y = κ y x) (Z : ι → E) (Z_star : ι_star → E) (σ_n : ℝ) :
    gpPosteriorLatentCov κ Z Z_star σ_n =
      ProbabilityTheory.gpGramMatrix κ Z_star -
        gpCrossCovMatrix κ Z_star Z * (gpNoisyTrainCov κ Z σ_n)⁻¹ *
          gpCrossCovMatrix κ Z Z_star := by
  rw [gpPosteriorLatentCov, ProbabilityTheory.simpleKrigingPredCov_def,
    gpCrossCovMatrix_transpose hκ Z_star Z]

/-- Bridge from multi-test `gpPosteriorLatentCov` to canonical `ProbabilityTheory.gpPosteriorCov`
for any symmetric kernel $\kappa$. -/
theorem gpPosteriorLatentCov_eq_gpGramMatrix_gpPosteriorCov [Fintype ι] [DecidableEq ι]
    {κ : E → E → ℝ} (hκ : ∀ x y, κ x y = κ y x) (Z : ι → E) (Z_star : ι_star → E) (σ_n : ℝ) :
    gpPosteriorLatentCov κ Z Z_star σ_n =
      ProbabilityTheory.gpGramMatrix (ProbabilityTheory.gpPosteriorCov κ Z σ_n) Z_star := by
  rw [ProbabilityTheory.gpPosteriorCov_eq_simpleKrigingPredCov]
  have hcross : gpCrossCovMatrix κ Z_star Z =
      Matrix.of fun a i ↦ ProbabilityTheory.gpCrossCov κ Z (Z_star a) i := by
    ext a i; simp [hκ]
  rw [gpPosteriorLatentCov, gpNoisyTrainCov_def, hcross]

/-- Multi-test noisy posterior predictive covariance matrix (Equation (5b)):
$\kappa^+(Z_*) = \kappa(Z_*, Z_*) + \sigma_{\mathrm{n}}^2 I -
\kappa(Z_*, Z) \kappa_\gamma^{-1} \kappa(Z_*, Z)^\top$. -/
noncomputable def gpPosteriorNoisyCov [Fintype ι] [DecidableEq ι] [DecidableEq ι_star]
    (κ : E → E → ℝ) (Z : ι → E) (Z_star : ι_star → E) (σ_n : ℝ) : Matrix ι_star ι_star ℝ :=
  gpPosteriorLatentCov κ Z Z_star σ_n + σ_n ^ 2 • (1 : Matrix ι_star ι_star ℝ)

/-- Exact posterior predictive covariance formula (Equation (5b)) for a symmetric kernel $\kappa$:
$\kappa^+(Z_*) = \kappa(Z_*, Z_*) + \sigma_{\mathrm{n}}^2 I -
\kappa(Z_*, Z) \kappa_\gamma^{-1} \kappa(Z, Z_*)$. -/
theorem gpPosteriorNoisyCov_eq_of_symm [Fintype ι] [DecidableEq ι] [DecidableEq ι_star]
    {κ : E → E → ℝ} (hκ : ∀ x y, κ x y = κ y x) (Z : ι → E) (Z_star : ι_star → E) (σ_n : ℝ) :
    gpPosteriorNoisyCov κ Z Z_star σ_n =
      ProbabilityTheory.gpGramMatrix κ Z_star + σ_n ^ 2 • (1 : Matrix ι_star ι_star ℝ) -
        gpCrossCovMatrix κ Z_star Z * (gpNoisyTrainCov κ Z σ_n)⁻¹ *
          gpCrossCovMatrix κ Z Z_star := by
  rw [gpPosteriorNoisyCov, gpPosteriorLatentCov_eq_of_symm hκ, sub_add_eq_add_sub]

/-- Single-test-point scalar noisy posterior predictive variance $\kappa^+(\zeta_*) =
\mathrm{gpPosteriorVar}(\kappa, Z, \sigma_{\mathrm{n}}, \zeta_*) + \sigma_{\mathrm{n}}^2$. -/
noncomputable def gpPosteriorNoisyVar [Fintype ι] [DecidableEq ι]
    (κ : E → E → ℝ) (Z : ι → E) (σ_n : ℝ) (ζ_star : E) : ℝ :=
  ProbabilityTheory.gpPosteriorVar κ Z σ_n ζ_star + σ_n ^ 2

/-- Unfolding equation for `gpPosteriorNoisyVar`. -/
@[simp, grind =] theorem gpPosteriorNoisyVar_apply [Fintype ι] [DecidableEq ι]
    (κ : E → E → ℝ) (Z : ι → E) (σ_n : ℝ) (ζ_star : E) :
    gpPosteriorNoisyVar κ Z σ_n ζ_star =
      ProbabilityTheory.gpPosteriorVar κ Z σ_n ζ_star + σ_n ^ 2 := rfl

/-- Strict positivity of `gpPosteriorNoisyVar` whenever $\kappa$ is a covariance kernel and
$\sigma_{\mathrm{n}} \ne 0$. -/
theorem gpPosteriorNoisyVar_pos [Fintype ι] [DecidableEq ι]
    {κ : E → E → ℝ} (hκ : ProbabilityTheory.IsCovarianceKernel κ)
    (Z : ι → E) {σ_n : ℝ} (hσ : σ_n ≠ 0) (ζ_star : E) :
    0 < gpPosteriorNoisyVar κ Z σ_n ζ_star :=
  add_pos_of_nonneg_of_pos (ProbabilityTheory.gpPosteriorVar_nonneg hκ Z hσ ζ_star)
    (sq_pos_of_ne_zero hσ)

/-- Schur-complement positive semidefiniteness of `gpPosteriorLatentCov`. -/
theorem posSemidef_gpPosteriorLatentCov [Fintype ι] [DecidableEq ι]
    {κ : E → E → ℝ} (hκ : ProbabilityTheory.IsCovarianceKernel κ)
    (Z : ι → E) (Z_star : ι_star → E) {σ_n : ℝ} (hσ : σ_n ≠ 0) :
    (gpPosteriorLatentCov κ Z Z_star σ_n).PosSemidef := by
  rw [gpPosteriorLatentCov_eq_gpGramMatrix_gpPosteriorCov hκ.symm]
  exact ProbabilityTheory.posSemidef_gpGramMatrix
    (ProbabilityTheory.isCovarianceKernel_gpPosteriorCov hκ Z hσ) Z_star

/-- Strict positive definiteness of `gpPosteriorNoisyCov` for $\sigma_{\mathrm{n}} \ne 0$. -/
theorem posDef_gpPosteriorNoisyCov [Fintype ι] [DecidableEq ι] [DecidableEq ι_star]
    {κ : E → E → ℝ} (hκ : ProbabilityTheory.IsCovarianceKernel κ)
    (Z : ι → E) (Z_star : ι_star → E) {σ_n : ℝ} (hσ : σ_n ≠ 0) :
    (gpPosteriorNoisyCov κ Z Z_star σ_n).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef
    (posSemidef_gpPosteriorLatentCov hκ Z Z_star hσ) (sq_pos_of_ne_zero hσ)

/-- Loewner posterior variance reduction: conditioning on training observations reduces the latent
covariance in Loewner order ($\kappa_{\mathrm{latent}}^+(Z_*) \le \kappa(Z_*, Z_*)$). -/
theorem gpPosteriorLatentCov_le [Fintype ι] [DecidableEq ι] [Finite ι_star]
    {κ : E → E → ℝ} (hκ : ProbabilityTheory.IsCovarianceKernel κ)
    (Z : ι → E) (Z_star : ι_star → E) (σ_n : ℝ) :
    gpPosteriorLatentCov κ Z Z_star σ_n ≤ ProbabilityTheory.gpGramMatrix κ Z_star :=
  ProbabilityTheory.simpleKrigingPredCov_le _ _
    ((ProbabilityTheory.posSemidef_gpGramMatrix hκ Z).add
      (Matrix.PosSemidef.one.smul (sq_nonneg σ_n)))

/-! ### Gaussian Conditioning Derivation of Equations (5a)–(5b) -/

private lemma posSemidef_padNoiseBlock [DecidableEq ι] [DecidableEq ι_star]
    (σ_test σ_train : ℝ) :
    (Matrix.fromBlocks (σ_test ^ 2 • (1 : Matrix ι_star ι_star ℝ))
      (0 : Matrix ι_star ι ℝ) (0 : Matrix ι ι_star ℝ)
      (σ_train ^ 2 • (1 : Matrix ι ι ℝ))).PosSemidef := by
  have heq : Matrix.fromBlocks (σ_test ^ 2 • (1 : Matrix ι_star ι_star ℝ))
        (0 : Matrix ι_star ι ℝ) (0 : Matrix ι ι_star ℝ)
        (σ_train ^ 2 • (1 : Matrix ι ι ℝ)) =
      Matrix.diagonal (Sum.elim (fun _ : ι_star ↦ σ_test ^ 2) (fun _ : ι ↦ σ_train ^ 2)) := by
    ext (a | i) (b | j)
    · by_cases h : a = b <;> simp [h]
    · simp
    · simp
    · by_cases h : i = j <;> simp [h]
  rw [heq, Matrix.posSemidef_diagonal_iff]
  rintro (_ | _) <;> exact sq_nonneg _

/-- **Gaussian process posterior conditioning (latent test targets, Equations (5a)–(5b) without test
noise)**: Conditioning the joint prior distribution of a Gaussian process $\rho \sim
\mathcal{GP}(m, \kappa)$ at test inputs $Z_*$ on noisy training observations $\gamma = \rho(Z) +
\varepsilon$ ($\varepsilon \sim \mathcal{N}(0, \sigma_{\mathrm{n}}^2 I)$ independent of
$(\rho(Z_*), \rho(Z))$, $\sigma_{\mathrm{n}} \ne 0$) yields the regular conditional distribution
$\mathcal{N}(m^+(Z_*), \kappa_{\mathrm{latent}}^+(Z_*))$ almost everywhere. -/
theorem condDistrib_gpLatentTest_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] [Fintype ι_star] [DecidableEq ι_star]
    {ρ : E → Ω → ℝ} {m : E → ℝ} {κ : E → E → ℝ} (Z : ι → E) (Z_star : ι_star → E)
    {ε : ι → Ω → ℝ} {σ_n : ℝ} (hσ : σ_n ≠ 0)
    (hGP : ProbabilityTheory.IsMeanCovGaussianProcess ρ m κ P)
    (hε : HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ ε i ω)
      (multivariateGaussian 0 (σ_n ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ ρ (Z_star a) ω) (fun i ↦ ρ (Z i) ω)))
      (fun ω ↦ WithLp.toLp 2 fun i ↦ ε i ω) P) :
    condDistrib (fun ω ↦ WithLp.toLp 2 fun a ↦ ρ (Z_star a) ω)
        (fun ω ↦ WithLp.toLp 2 fun i ↦ ρ (Z i) ω + ε i ω) P =ᵐ[
      P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ ρ (Z i) ω + ε i ω)]
      fun γ ↦ multivariateGaussian
        (WithLp.toLp 2 (gpPosteriorMeanVec m κ Z Z_star σ_n γ.ofLp))
        (gpPosteriorLatentCov κ Z Z_star σ_n) := by
  let Z' : ι_star ⊕ ι → E := Sum.elim Z_star Z
  have hρ_law := hGP.hasLaw_toLp Z'
  rw [← ProbabilityTheory.gpGramMatrix_def] at hρ_law
  have hρ_eq : (fun ω ↦ WithLp.toLp 2 fun k ↦ ρ (Z' k) ω) =
      fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ ρ (Z_star a) ω) (fun i ↦ ρ (Z i) ω)) := by
    ext ω (a | i) <;> rfl
  rw [hρ_eq] at hρ_law
  let L : Matrix (ι_star ⊕ ι) ι ℝ := Matrix.of fun k j ↦ match k with
    | Sum.inl _ => 0
    | Sum.inr i => (1 : Matrix ι ι ℝ) i j
  have hSε : (σ_n ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ_n)
  have hpad_law : HasLaw (L.toEuclideanLin ∘ fun ω ↦ WithLp.toLp 2 fun i ↦ ε i ω)
      (multivariateGaussian 0 (Matrix.fromBlocks (0 : Matrix ι_star ι_star ℝ) 0 0
        (σ_n ^ 2 • (1 : Matrix ι ι ℝ)))) P := by
    have hmeas : Measurable L.toEuclideanLin := L.toEuclideanLin.toContinuousLinearMap.measurable
    refine ⟨hmeas.comp_aemeasurable hε.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hε.aemeasurable, hε.map_eq]
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) hSε L 0
    have hLcov : L * (σ_n ^ 2 • (1 : Matrix ι ι ℝ)) * Lᵀ =
        Matrix.fromBlocks (0 : Matrix ι_star ι_star ℝ) 0 0 (σ_n ^ 2 • (1 : Matrix ι ι ℝ)) := by
      ext (a | i) (b | j) <;> simp [L, Matrix.mul_apply, Matrix.one_apply]
    rw [hLcov] at hmap; simpa using hmap
  have hpad_psd : (Matrix.fromBlocks (0 : Matrix ι_star ι_star ℝ) 0 0
      (σ_n ^ 2 • (1 : Matrix ι ι ℝ))).PosSemidef := by
    simpa [zero_pow (by norm_num : 2 ≠ 0)] using
      posSemidef_padNoiseBlock (ι_star := ι_star) (ι := ι) 0 σ_n
  have hindep' : IndepFun
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ ρ (Z_star a) ω) (fun i ↦ ρ (Z i) ω)))
      (L.toEuclideanLin ∘ fun ω ↦ WithLp.toLp 2 fun i ↦ ε i ω) P :=
    hindep.comp measurable_id L.toEuclideanLin.toContinuousLinearMap.measurable
  have hjoint := hindep'.hasLaw_add_multivariateGaussian hρ_law hpad_law
    (ProbabilityTheory.posSemidef_gpGramMatrix hGP.isCovarianceKernel Z') hpad_psd
  set mJoint : EuclideanSpace ℝ (ι_star ⊕ ι) :=
    WithLp.toLp 2 (Sum.elim (fun a ↦ m (Z_star a)) (fun i ↦ m (Z i)))
  set SJoint : Matrix (ι_star ⊕ ι) (ι_star ⊕ ι) ℝ :=
    Matrix.fromBlocks (ProbabilityTheory.gpGramMatrix κ Z_star) (gpCrossCovMatrix κ Z_star Z)
      (gpCrossCovMatrix κ Z Z_star) (gpNoisyTrainCov κ Z σ_n)
  have hvec : ((fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ ρ (Z_star a) ω) (fun i ↦ ρ (Z i) ω))) +
      (L.toEuclideanLin ∘ fun ω ↦ WithLp.toLp 2 fun i ↦ ε i ω)) =
      fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ ρ (Z_star a) ω) (fun i ↦ ρ (Z i) ω + ε i ω)) := by
    ext ω (a | i) <;> simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.one_apply]
  have hmean : (WithLp.toLp 2 fun k ↦ m (Z' k)) + 0 = mJoint := by
    ext (a | i) <;> simp [mJoint, Z']
  have hcov : ProbabilityTheory.gpGramMatrix κ Z' +
      Matrix.fromBlocks (0 : Matrix ι_star ι_star ℝ) 0 0 (σ_n ^ 2 • (1 : Matrix ι ι ℝ)) =
      SJoint := by
    ext (a | i) (b | j) <;> simp [SJoint, Z', gpNoisyTrainCov_apply]
  have hSJoint_psd : SJoint.PosSemidef := by
    rw [← hcov]
    exact (ProbabilityTheory.posSemidef_gpGramMatrix hGP.isCovarianceKernel Z').add hpad_psd
  rw [hvec, hmean, hcov] at hjoint
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian _ mJoint hjoint hSJoint_psd
  have hS22_pd : (SJoint.submatrix Sum.inr Sum.inr).PosDef :=
    posDef_gpNoisyTrainCov hGP.isCovarianceKernel Z hσ
  filter_upwards [hcond] with γ hγ
  have hmean_eq : mJoint.gaussianCondMean SJoint γ =
      WithLp.toLp 2 (gpPosteriorMeanVec m κ Z Z_star σ_n γ.ofLp) := by
    rw [EuclideanSpace.gaussianCondMean_of_posDef mJoint hS22_pd γ]
    ext a
    simp only [mJoint, SJoint, EuclideanSpace.sumEquivProd, gpPosteriorMeanVec_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_add, Pi.add_apply,
      Matrix.mulVec_mulVec]
    rfl
  have hcov_eq : SJoint.gaussianCondCov = gpPosteriorLatentCov κ Z Z_star σ_n := by
    rw [Matrix.gaussianCondCov_of_posDef hS22_pd,
      gpPosteriorLatentCov_eq_of_symm hGP.isCovarianceKernel.symm]
    rfl
  simpa [EuclideanSpace.gaussianCondKernel_apply, hmean_eq, hcov_eq] using hγ

/-- **Gaussian process posterior conditioning (noisy test targets, Equations (5a)–(5b) verbatim)**:
Conditioning the joint distribution of noisy test targets $\gamma_* = \rho(Z_*) + \varepsilon_*$
and noisy training targets $\gamma = \rho(Z) + \varepsilon$ (with independent white Gaussian noise
$(\varepsilon_*, \varepsilon) \sim \mathcal{N}(0, \sigma_{\mathrm{n}}^2 I)$ independent of
$(\rho(Z_*), \rho(Z))$ and $\sigma_{\mathrm{n}} \ne 0$) yields the regular conditional
distribution $\mathcal{N}(m^+(Z_*), \kappa^+(Z_*))$ with `gpPosteriorMeanVec` and
`gpPosteriorNoisyCov` almost everywhere. -/
theorem condDistrib_gpNoisyTest_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] [Fintype ι_star] [DecidableEq ι_star]
    {ρ : E → Ω → ℝ} {m : E → ℝ} {κ : E → E → ℝ} (Z : ι → E) (Z_star : ι_star → E)
    {ε_star : ι_star → Ω → ℝ} {ε : ι → Ω → ℝ} {σ_n : ℝ} (hσ : σ_n ≠ 0)
    (hGP : ProbabilityTheory.IsMeanCovGaussianProcess ρ m κ P)
    (hε : HasLaw (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ ε_star a ω) (fun i ↦ ε i ω)))
      (multivariateGaussian 0 (σ_n ^ 2 • (1 : Matrix (ι_star ⊕ ι) (ι_star ⊕ ι) ℝ))) P)
    (hindep : IndepFun
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ ρ (Z_star a) ω) (fun i ↦ ρ (Z i) ω)))
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ ε_star a ω) (fun i ↦ ε i ω))) P) :
    condDistrib (fun ω ↦ WithLp.toLp 2 fun a ↦ ρ (Z_star a) ω + ε_star a ω)
        (fun ω ↦ WithLp.toLp 2 fun i ↦ ρ (Z i) ω + ε i ω) P =ᵐ[
      P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ ρ (Z i) ω + ε i ω)]
      fun γ ↦ multivariateGaussian
        (WithLp.toLp 2 (gpPosteriorMeanVec m κ Z Z_star σ_n γ.ofLp))
        (gpPosteriorNoisyCov κ Z Z_star σ_n) := by
  let Z' : ι_star ⊕ ι → E := Sum.elim Z_star Z
  have hρ_law := hGP.hasLaw_toLp Z'
  rw [← ProbabilityTheory.gpGramMatrix_def] at hρ_law
  have hρ_eq : (fun ω ↦ WithLp.toLp 2 fun k ↦ ρ (Z' k) ω) =
      fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ ρ (Z_star a) ω) (fun i ↦ ρ (Z i) ω)) := by
    ext ω (a | i) <;> rfl
  rw [hρ_eq] at hρ_law
  have hSε : (σ_n ^ 2 • (1 : Matrix (ι_star ⊕ ι) (ι_star ⊕ ι) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ_n)
  have hjoint := hindep.hasLaw_add_multivariateGaussian hρ_law hε
    (ProbabilityTheory.posSemidef_gpGramMatrix hGP.isCovarianceKernel Z') hSε
  set mJoint : EuclideanSpace ℝ (ι_star ⊕ ι) :=
    WithLp.toLp 2 (Sum.elim (fun a ↦ m (Z_star a)) (fun i ↦ m (Z i)))
  set SJoint : Matrix (ι_star ⊕ ι) (ι_star ⊕ ι) ℝ :=
    Matrix.fromBlocks
      (ProbabilityTheory.gpGramMatrix κ Z_star + σ_n ^ 2 • (1 : Matrix ι_star ι_star ℝ))
      (gpCrossCovMatrix κ Z_star Z)
      (gpCrossCovMatrix κ Z Z_star)
      (gpNoisyTrainCov κ Z σ_n)
  have hvec : ((fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ ρ (Z_star a) ω) (fun i ↦ ρ (Z i) ω))) +
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (fun a ↦ ε_star a ω) (fun i ↦ ε i ω)))) =
      fun ω ↦ WithLp.toLp 2
        (Sum.elim (fun a ↦ ρ (Z_star a) ω + ε_star a ω) (fun i ↦ ρ (Z i) ω + ε i ω)) := by
    ext ω (a | i) <;> rfl
  have hmean : (WithLp.toLp 2 fun k ↦ m (Z' k)) + 0 = mJoint := by
    ext (a | i) <;> simp [mJoint, Z']
  have hcov : ProbabilityTheory.gpGramMatrix κ Z' +
      σ_n ^ 2 • (1 : Matrix (ι_star ⊕ ι) (ι_star ⊕ ι) ℝ) = SJoint := by
    ext (a | i) (b | j) <;> simp [SJoint, Z', gpNoisyTrainCov_apply, Matrix.one_apply]
  have hSJoint_psd : SJoint.PosSemidef := by
    rw [← hcov]
    exact (ProbabilityTheory.posSemidef_gpGramMatrix hGP.isCovarianceKernel Z').add hSε
  rw [hvec, hmean, hcov] at hjoint
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian _ mJoint hjoint hSJoint_psd
  have hS22_pd : (SJoint.submatrix Sum.inr Sum.inr).PosDef :=
    posDef_gpNoisyTrainCov hGP.isCovarianceKernel Z hσ
  filter_upwards [hcond] with γ hγ
  have hmean_eq : mJoint.gaussianCondMean SJoint γ =
      WithLp.toLp 2 (gpPosteriorMeanVec m κ Z Z_star σ_n γ.ofLp) := by
    rw [EuclideanSpace.gaussianCondMean_of_posDef mJoint hS22_pd γ]
    ext a
    simp only [mJoint, SJoint, EuclideanSpace.sumEquivProd, gpPosteriorMeanVec_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_add, Pi.add_apply,
      Matrix.mulVec_mulVec]
    rfl
  have hcov_eq : SJoint.gaussianCondCov = gpPosteriorNoisyCov κ Z Z_star σ_n := by
    rw [Matrix.gaussianCondCov_of_posDef hS22_pd,
      gpPosteriorNoisyCov_eq_of_symm hGP.isCovarianceKernel.symm]
    rfl
  simpa [EuclideanSpace.gaussianCondKernel_apply, hmean_eq, hcov_eq] using hγ

end GPRBasics

/-! ## Section 3.2: Hyperparameter Learning and Logarithmic Marginal Likelihood -/

section HyperparameterLearning

variable {E ι Θ : Type*} [Fintype ι] [DecidableEq ι]

/-- Gaussian process logarithmic marginal likelihood (`GPModelling.tex:40`):
$\log p(\gamma \mid Z, \theta) = -\frac{1}{2} \gamma_0^\top \kappa_\gamma^{-1} \gamma_0 -
\frac{1}{2} \log |\kappa_\gamma| - \frac{n}{2} \log(2\pi)$ where $\gamma_0 = \gamma - m(Z)$ and
$\kappa_\gamma = \kappa(Z, Z) + \sigma_{\mathrm{n}}^2 I$. -/
noncomputable def gpLogMarginalLikelihood
    (m : E → ℝ) (κ : E → E → ℝ) (Z : ι → E) (σ_n : ℝ) (γ : ι → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ((γ - (m ∘ Z)) ⬝ᵥ ((gpNoisyTrainCov κ Z σ_n)⁻¹ *ᵥ (γ - (m ∘ Z)))) -
    (1 / 2 : ℝ) * Real.log (gpNoisyTrainCov κ Z σ_n).det -
    ((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi)

/-- Unfolding equation for `gpLogMarginalLikelihood`. -/
theorem gpLogMarginalLikelihood_def
    (m : E → ℝ) (κ : E → E → ℝ) (Z : ι → E) (σ_n : ℝ) (γ : ι → ℝ) :
    gpLogMarginalLikelihood m κ Z σ_n γ =
      -(1 / 2 : ℝ) * ((γ - (m ∘ Z)) ⬝ᵥ ((gpNoisyTrainCov κ Z σ_n)⁻¹ *ᵥ (γ - (m ∘ Z)))) -
        (1 / 2 : ℝ) * Real.log (gpNoisyTrainCov κ Z σ_n).det -
        ((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) := rfl

/-- Evaluation of `gpLogMarginalLikelihood` at zero residual $\gamma = m \circ Z$. -/
@[simp, grind =] theorem gpLogMarginalLikelihood_self_prior
    (m : E → ℝ) (κ : E → E → ℝ) (Z : ι → E) (σ_n : ℝ) :
    gpLogMarginalLikelihood m κ Z σ_n (m ∘ Z) =
      -(1 / 2 : ℝ) * Real.log (gpNoisyTrainCov κ Z σ_n).det -
        ((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) := by
  simp [gpLogMarginalLikelihood_def]

/-- Exact bridge from `gpLogMarginalLikelihood` to `-ProbabilityTheory.mvnNegLogLik`. -/
theorem gpLogMarginalLikelihood_eq_neg_mvnNegLogLik
    (m : E → ℝ) (κ : E → E → ℝ) (Z : ι → E) (σ_n : ℝ) (γ : ι → ℝ) :
    gpLogMarginalLikelihood m κ Z σ_n γ =
      -ProbabilityTheory.mvnNegLogLik (WithLp.toLp 2 (m ∘ Z)) (gpNoisyTrainCov κ Z σ_n)
        (WithLp.toLp 2 γ) := by
  rw [gpLogMarginalLikelihood_def, ProbabilityTheory.mvnNegLogLik_def]
  have hquad : ⟪WithLp.toLp 2 γ - WithLp.toLp 2 (m ∘ Z),
      (gpNoisyTrainCov κ Z σ_n)⁻¹.toEuclideanLin
        (WithLp.toLp 2 γ - WithLp.toLp 2 (m ∘ Z))⟫_ℝ =
      (γ - (m ∘ Z)) ⬝ᵥ ((gpNoisyTrainCov κ Z σ_n)⁻¹ *ᵥ (γ - (m ∘ Z))) := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]
  rw [hquad]; ring

/-- When the noisy training covariance $\kappa_\gamma$ is positive definite,
`gpLogMarginalLikelihood` equals the logarithm of
`TauCeti.Probability.multivariateGaussianPDFReal`. -/
theorem gpLogMarginalLikelihood_eq_log_multivariateGaussianPDFReal
    (m : E → ℝ) {κ : E → E → ℝ} {Z : ι → E} {σ_n : ℝ}
    (hpos : (gpNoisyTrainCov κ Z σ_n).PosDef) (γ : ι → ℝ) :
    gpLogMarginalLikelihood m κ Z σ_n γ =
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (m ∘ Z))
        (gpNoisyTrainCov κ Z σ_n) (WithLp.toLp 2 γ)) := by
  rw [ProbabilityTheory.log_multivariateGaussianPDFReal_eq_neg_mvnNegLogLik _ hpos _,
    gpLogMarginalLikelihood_eq_neg_mvnNegLogLik]

/-- When $\kappa_\gamma$ is positive definite, exponentiating `gpLogMarginalLikelihood` recovers
`TauCeti.Probability.multivariateGaussianPDFReal`. -/
theorem exp_gpLogMarginalLikelihood_eq_multivariateGaussianPDFReal
    (m : E → ℝ) {κ : E → E → ℝ} {Z : ι → E} {σ_n : ℝ}
    (hpos : (gpNoisyTrainCov κ Z σ_n).PosDef) (γ : ι → ℝ) :
    Real.exp (gpLogMarginalLikelihood m κ Z σ_n γ) =
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (m ∘ Z))
        (gpNoisyTrainCov κ Z σ_n) (WithLp.toLp 2 γ) := by
  rw [gpLogMarginalLikelihood_eq_neg_mvnNegLogLik,
    ← ProbabilityTheory.multivariateGaussianPDFReal_eq_exp_neg_mvnNegLogLik _ hpos _]

/-- When $\kappa_\gamma$ is positive semidefinite, `gpLogMarginalLikelihood` is maximized over
observations $\gamma$ at zero residual $\gamma = m \circ Z$. -/
theorem gpLogMarginalLikelihood_le_zero_residual
    (m : E → ℝ) {κ : E → E → ℝ} {Z : ι → E} {σ_n : ℝ}
    (hpsd : (gpNoisyTrainCov κ Z σ_n).PosSemidef) (γ : ι → ℝ) :
    gpLogMarginalLikelihood m κ Z σ_n γ ≤ gpLogMarginalLikelihood m κ Z σ_n (m ∘ Z) := by
  rw [gpLogMarginalLikelihood_eq_neg_mvnNegLogLik, gpLogMarginalLikelihood_eq_neg_mvnNegLogLik,
    neg_le_neg_iff, ProbabilityTheory.mvnNegLogLik_self]
  exact ProbabilityTheory.mvnNegLogLik_ge_half_log_det _ hpsd _

/-- **Hyperparameter maximum-likelihood equivalence (negative log-likelihood form)**: maximizing
`gpLogMarginalLikelihood` over $S \subseteq \Theta$ is equivalent to minimizing
`ProbabilityTheory.mvnNegLogLik` over $S$. -/
theorem isMaxOn_gpLogMarginalLikelihood_iff_isMinOn_mvnNegLogLik
    (m : Θ → E → ℝ) (κ : Θ → E → E → ℝ) (Z : ι → E) (σ_n : Θ → ℝ) (γ : ι → ℝ)
    (S : Set Θ) (θ_star : Θ) :
    IsMaxOn (fun θ ↦ gpLogMarginalLikelihood (m θ) (κ θ) Z (σ_n θ) γ) S θ_star ↔
      IsMinOn (fun θ ↦ ProbabilityTheory.mvnNegLogLik (WithLp.toLp 2 (m θ ∘ Z))
        (gpNoisyTrainCov (κ θ) Z (σ_n θ)) (WithLp.toLp 2 γ)) S θ_star := by
  simp only [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter, Filter.eventually_principal,
    gpLogMarginalLikelihood_eq_neg_mvnNegLogLik, neg_le_neg_iff]

/-- **Hyperparameter maximum-likelihood equivalence (density form)**: when $\kappa_\gamma(\theta)$
is positive definite on $S$, maximizing `gpLogMarginalLikelihood` over $S$ is equivalent to
maximizing `TauCeti.Probability.multivariateGaussianPDFReal` over $S$. -/
theorem isMaxOn_gpLogMarginalLikelihood_iff_isMaxOn_multivariateGaussianPDFReal
    (m : Θ → E → ℝ) (κ : Θ → E → E → ℝ) (Z : ι → E) (σ_n : Θ → ℝ) (γ : ι → ℝ)
    {S : Set Θ} {θ_star : Θ} (hθ_star : θ_star ∈ S)
    (hpos : ∀ θ ∈ S, (gpNoisyTrainCov (κ θ) Z (σ_n θ)).PosDef) :
    IsMaxOn (fun θ ↦ gpLogMarginalLikelihood (m θ) (κ θ) Z (σ_n θ) γ) S θ_star ↔
      IsMaxOn (fun θ ↦ TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 (m θ ∘ Z)) (gpNoisyTrainCov (κ θ) Z (σ_n θ)) (WithLp.toLp 2 γ))
        S θ_star := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  refine ⟨fun h θ hθ ↦ ?_, fun h θ hθ ↦ ?_⟩
  · rw [← exp_gpLogMarginalLikelihood_eq_multivariateGaussianPDFReal (m θ) (hpos θ hθ) γ,
      ← exp_gpLogMarginalLikelihood_eq_multivariateGaussianPDFReal (m θ_star)
        (hpos θ_star hθ_star) γ, Real.exp_le_exp]
    exact h θ hθ
  · have hexp := h θ hθ
    rwa [← exp_gpLogMarginalLikelihood_eq_multivariateGaussianPDFReal (m θ) (hpos θ hθ) γ,
      ← exp_gpLogMarginalLikelihood_eq_multivariateGaussianPDFReal (m θ_star)
        (hpos θ_star hθ_star) γ, Real.exp_le_exp] at hexp

end HyperparameterLearning

end Papers.arxiv_2303_04725
