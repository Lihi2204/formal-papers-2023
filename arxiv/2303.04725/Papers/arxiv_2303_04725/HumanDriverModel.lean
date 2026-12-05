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

public import PaperLib.Probability.Distributions.GaussianSum
public import Papers.arxiv_2303_04725.Defs
public import Papers.arxiv_2303_04725.GPUncertainInputs
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Human-Driver Velocity GP Models, Forward Euler Propagation, and Chebyshev Bounds

Formalization of Subsection 3.4 (`GPModelling.tex:83-119`, ) of
Johanna Bethge, Maik Pfefferkorn, Alexander Rose, Jan Peters, and Rolf Findeisen, *Model
Predictive Control with Gaussian-Process-Supported Dynamical Constraints for Autonomous Vehicles*,
`arXiv:2303.04725v1`, under standard Lean axioms:

1. **Squared-Exponential Human-Driver Velocity GPs**:
   canonical constructor `humanDriverSquaredExpVelocityGP` (no detached gradient fields), global
   `C^∞` smoothness (`contDiff_squaredExp_gpPosteriorMean`), and explicit closed-form Fréchet
   gradient (`gradient_squaredExp_zeroMean_gpPosteriorMean`).
2. **Iterative Forward Euler Position Propagation (Steps (i)–(iii))**:
   one-step velocity predictions (`humanDriverVelMeanVec`, `humanDriverVelVarX`,
   `humanDriverVelVarY`, `humanDriverVelCovDiag`), Euler mean/covariance steps and rollouts
   (`humanDriverEulerMeanStep`, `humanDriverEulerCovStep`, `humanDriverMeanRollout`,
   `humanDriverCovRollout`), exact Step (ii) multivariate Gaussian law
   (`hasLaw_humanDriverEulerStep`), diagonal structure, positive semidefiniteness, cumulative
   variance sums, and horizon monotonicity.
3. **Chebyshev Confidence Bounds (Eq. (8))**:
   scaling factor `chebyshevFactor`, 1D (`chebyshev_confidence_bound`), planar coordinate Eq. (8)
   (`chebyshev_planar_coord_confidence_bounds`), and 2D Euclidean
   (`chebyshev_euclidean_confidence_bound`, `chebyshev_euclidean_humanDriverPosTotalStd`) bounds.

## Main declarations

- `Papers.arxiv_2303_04725.humanDriverSquaredExpVelocityGP`,
  `Papers.arxiv_2303_04725.contDiff_squaredExp_gpPosteriorMean`,
  `Papers.arxiv_2303_04725.gradient_squaredExp_zeroMean_gpPosteriorMean`
- `Papers.arxiv_2303_04725.humanDriverVelMeanVec`,
  `Papers.arxiv_2303_04725.humanDriverVelCovDiag`,
  `Papers.arxiv_2303_04725.humanDriverEulerMeanStep`,
  `Papers.arxiv_2303_04725.humanDriverEulerCovStep`,
  `Papers.arxiv_2303_04725.hasLaw_humanDriverEulerStep`,
  `Papers.arxiv_2303_04725.humanDriverMeanRollout`,
  `Papers.arxiv_2303_04725.humanDriverCovRollout`,
  `Papers.arxiv_2303_04725.posSemidef_humanDriverCovRollout_squaredExp`,
  `Papers.arxiv_2303_04725.humanDriverPosTotalStd_mono`
- `Papers.arxiv_2303_04725.chebyshevFactor`,
  `Papers.arxiv_2303_04725.chebyshev_confidence_bound`,
  `Papers.arxiv_2303_04725.chebyshev_planar_coord_confidence_bounds`,
  `Papers.arxiv_2303_04725.chebyshev_euclidean_confidence_bound`,
  `Papers.arxiv_2303_04725.chebyshev_euclidean_humanDriverPosTotalStd`

## Source correspondence

In `GPModelling.tex`:
- Subsection 3.4 (`GPModelling.tex:83-105`, ), Steps (i)–(iii):
  `humanDriverSquaredExpVelocityGP` through `humanDriverPosTotalStd_mono`.
- Subsection 3.4 (`GPModelling.tex:107-119`), Equation (8):
  `chebyshevFactor` through `chebyshev_euclidean_humanDriverPosTotalStd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04725

open Matrix MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory BigOperators
open scoped RealInnerProductSpace

/-! ## Squared-Exponential Human-Driver Velocity GPs and Smoothness -/

section HumanDriverModel

/-- Canonical `HumanDriverVelocityGP` constructed from two independent squared-exponential GP
posteriors trained on planar positions $Z : \iota \to \mathrm{EuclideanSpace}\; \mathbb{R}\;
(\mathrm{Fin}\; 2)$ and directed velocities $\gamma_x, \gamma_y : \iota \to \mathbb{R}$. -/
noncomputable def humanDriverSquaredExpVelocityGP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mX mY : EuclideanSpace ℝ (Fin 2) → ℝ) (lamX betaX σX lamY betaY σY : ℝ)
    (Z : ι → EuclideanSpace ℝ (Fin 2)) (γX γY : ι → ℝ) : HumanDriverVelocityGP where
  meanX := gpPosteriorMean mX (squaredExpKernel lamX betaX) Z σX γX
  meanY := gpPosteriorMean mY (squaredExpKernel lamY betaY) Z σY γY
  varX := gpPosteriorNoisyVar (squaredExpKernel lamX betaX) Z σX
  varY := gpPosteriorNoisyVar (squaredExpKernel lamY betaY) Z σY

/-- Unfolding equation for the $v_x$ posterior mean of `humanDriverSquaredExpVelocityGP`. -/
@[simp, grind =]
theorem humanDriverSquaredExpVelocityGP_meanX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mX mY : EuclideanSpace ℝ (Fin 2) → ℝ) (lamX betaX σX lamY betaY σY : ℝ)
    (Z : ι → EuclideanSpace ℝ (Fin 2)) (γX γY : ι → ℝ) :
    (humanDriverSquaredExpVelocityGP mX mY lamX betaX σX lamY betaY σY Z γX γY).meanX =
      gpPosteriorMean mX (squaredExpKernel lamX betaX) Z σX γX := rfl

/-- Unfolding equation for the $v_y$ posterior mean of `humanDriverSquaredExpVelocityGP`. -/
@[simp, grind =]
theorem humanDriverSquaredExpVelocityGP_meanY {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mX mY : EuclideanSpace ℝ (Fin 2) → ℝ) (lamX betaX σX lamY betaY σY : ℝ)
    (Z : ι → EuclideanSpace ℝ (Fin 2)) (γX γY : ι → ℝ) :
    (humanDriverSquaredExpVelocityGP mX mY lamX betaX σX lamY betaY σY Z γX γY).meanY =
      gpPosteriorMean mY (squaredExpKernel lamY betaY) Z σY γY := rfl

/-- Unfolding equation for the $v_x$ noisy posterior variance of
`humanDriverSquaredExpVelocityGP`. -/
@[simp, grind =]
theorem humanDriverSquaredExpVelocityGP_varX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mX mY : EuclideanSpace ℝ (Fin 2) → ℝ) (lamX betaX σX lamY betaY σY : ℝ)
    (Z : ι → EuclideanSpace ℝ (Fin 2)) (γX γY : ι → ℝ) :
    (humanDriverSquaredExpVelocityGP mX mY lamX betaX σX lamY betaY σY Z γX γY).varX =
      gpPosteriorNoisyVar (squaredExpKernel lamX betaX) Z σX := rfl

/-- Unfolding equation for the $v_y$ noisy posterior variance of
`humanDriverSquaredExpVelocityGP`. -/
@[simp, grind =]
theorem humanDriverSquaredExpVelocityGP_varY {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mX mY : EuclideanSpace ℝ (Fin 2) → ℝ) (lamX betaX σX lamY betaY σY : ℝ)
    (Z : ι → EuclideanSpace ℝ (Fin 2)) (γX γY : ι → ℝ) :
    (humanDriverSquaredExpVelocityGP mX mY lamX betaX σX lamY betaY σY Z γX γY).varY =
      gpPosteriorNoisyVar (squaredExpKernel lamY betaY) Z σY := rfl

/-- Global `C^∞` smoothness of the squared-exponential GP posterior mean on any finite-dimensional
Euclidean space when the prior mean is `C^∞`. -/
theorem contDiff_squaredExp_gpPosteriorMean {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    (lam beta σ : ℝ) (Z : ι → EuclideanSpace ℝ (Fin d)) (γ : ι → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gpPosteriorMean m (squaredExpKernel lam beta) Z σ γ) :=
  contDiff_gpPosteriorMean_of_uncurry σ γ hm (contDiff_squaredExpKernel lam beta _)

/-- Explicit closed-form Fréchet gradient of a zero-mean squared-exponential GP posterior mean:
$$\nabla m^+(x) = \sum_{i \in \iota} \alpha_i \cdot
\left(-\frac{k_{\lambda,\beta}(Z_i, x)}{\beta^2}\right) (x - Z_i),$$
where $\alpha = (K(Z, Z) + \sigma^2 I)^{-1} \gamma$. -/
theorem gradient_squaredExp_zeroMean_gpPosteriorMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (lam beta σ : ℝ) (Z : ι → EuclideanSpace ℝ (Fin d)) (γ : ι → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (gpPosteriorMean 0 (squaredExpKernel lam beta) Z σ γ) x =
      ∑ i : ι, (((nuggetMatrix (gpGramMatrix (squaredExpKernel lam beta) Z) (σ ^ 2))⁻¹ *ᵥ γ) i *
        (-squaredExpKernel lam beta (Z i) x / beta ^ 2)) • (x - Z i) := by
  have hgrad_k (i : ι) :
      HasFDerivAt (fun y ↦ squaredExpKernel lam beta (Z i) y)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          ((-squaredExpKernel lam beta (Z i) x / beta ^ 2) • (x - Z i))) x := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - Z i)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const (Z i)
    have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - Z i‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (x - Z i)) x := by
      have hinner := hsub.inner ℝ hsub
      have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - Z i‖ ^ 2) =
          fun y ↦ ⟪y - Z i, y - Z i⟫ := by
        ext y; exact (real_inner_self_eq_norm_sq _).symm
      rw [hfn]
      convert hinner using 1
      ext v
      simp [two_smul, inner_sub_right, real_inner_comm]
    have hdiv : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖y - Z i‖ ^ 2 / (2 * beta ^ 2))
        ((-1 / beta ^ 2) • innerSL ℝ (x - Z i)) x := by
      have h1 := (hnorm.neg).mul_const (2 * beta ^ 2)⁻¹
      have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ -‖y - Z i‖ ^ 2 / (2 * beta ^ 2)) =
          fun y ↦ -(‖y - Z i‖ ^ 2) * (2 * beta ^ 2)⁻¹ := by
        ext y; rw [div_eq_mul_inv]
      rw [hfn]
      convert h1 using 1
      ext v
      by_cases hb : beta = 0
      · simp [hb]
      · simp only [smul_apply, neg_apply, smul_eq_mul]
        field_simp
    have hexp : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ lam * Real.exp (-‖y - Z i‖ ^ 2 / (2 * beta ^ 2)))
        ((-squaredExpKernel lam beta (Z i) x / beta ^ 2) • innerSL ℝ (x - Z i)) x := by
      have h1 : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin d) ↦ lam * Real.exp (-‖y - Z i‖ ^ 2 / (2 * beta ^ 2)))
          (lam • Real.exp (-‖x - Z i‖ ^ 2 / (2 * beta ^ 2)) •
            ((-1 / beta ^ 2) • innerSL ℝ (x - Z i))) x :=
        ((Real.hasDerivAt_exp _).comp_hasFDerivAt x hdiv).const_mul lam
      convert h1 using 1
      ext v
      rw [squaredExpKernel_apply, norm_sub_rev]
      simp only [smul_apply, smul_eq_mul]
      ring
    have heq : (fun y ↦ squaredExpKernel lam beta (Z i) y) =
        fun y ↦ lam * Real.exp (-‖y - Z i‖ ^ 2 / (2 * beta ^ 2)) := by
      ext y; rw [squaredExpKernel_apply, norm_sub_rev]
    rw [heq]
    convert hexp using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  let α := (nuggetMatrix (gpGramMatrix (squaredExpKernel lam beta) Z) (σ ^ 2))⁻¹ *ᵥ γ
  have hγ0 : (γ - fun _ : ι ↦ (0 : ℝ)) = γ := by ext i; simp
  have hfun : gpPosteriorMean 0 (squaredExpKernel lam beta) Z σ γ =
      fun y ↦ ∑ i : ι, α i * squaredExpKernel lam beta (Z i) y := by
    ext y
    simp only [gpPosteriorMean_apply, Pi.zero_apply, zero_add, hγ0, gpCrossCov_apply,
      dotProduct, α]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hsum : HasFDerivAt (fun y ↦ ∑ i : ι, α i * squaredExpKernel lam beta (Z i) y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (∑ i : ι, (α i * (-squaredExpKernel lam beta (Z i) x / beta ^ 2)) • (x - Z i))) x := by
    have hterms : ∀ i ∈ (Finset.univ : Finset ι),
        HasFDerivAt (fun y ↦ α i * squaredExpKernel lam beta (Z i) y)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            ((α i * (-squaredExpKernel lam beta (Z i) x / beta ^ 2)) • (x - Z i))) x :=
      fun i _ ↦ by
        convert (hgrad_k i).const_mul (α i) using 1
        rw [map_smul, map_smul, smul_smul]
    convert HasFDerivAt.fun_sum hterms using 1
    rw [map_sum]
  rw [hfun]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient

/-! ## Forward Euler Position Propagation (Steps (i)–(iii)) -/

/-- Step (i) predicted planar velocity mean vector at
$\mu \in \mathrm{EuclideanSpace}\; \mathbb{R}\; (\mathrm{Fin}\; 2)$. -/
def humanDriverVelMeanVec (gp : HumanDriverVelocityGP) (μ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![gpLinearizedPredMean gp.meanX μ, gpLinearizedPredMean gp.meanY μ]

/-- Unfolding equation for `humanDriverVelMeanVec`. -/
theorem humanDriverVelMeanVec_def (gp : HumanDriverVelocityGP) (μ : EuclideanSpace ℝ (Fin 2)) :
    humanDriverVelMeanVec gp μ =
      WithLp.toLp 2 ![gpLinearizedPredMean gp.meanX μ, gpLinearizedPredMean gp.meanY μ] := rfl

/-- First coordinate ($v_x$) of `humanDriverVelMeanVec`. -/
@[simp, grind =]
theorem humanDriverVelMeanVec_zero (gp : HumanDriverVelocityGP) (μ : EuclideanSpace ℝ (Fin 2)) :
    humanDriverVelMeanVec gp μ 0 = gp.meanX μ := rfl

/-- Second coordinate ($v_y$) of `humanDriverVelMeanVec`. -/
@[simp, grind =]
theorem humanDriverVelMeanVec_one (gp : HumanDriverVelocityGP) (μ : EuclideanSpace ℝ (Fin 2)) :
    humanDriverVelMeanVec gp μ 1 = gp.meanY μ := rfl

/-- Step (i) linearized longitudinal velocity variance prediction $\tilde{\sigma}_{x,i}^2$. -/
noncomputable def humanDriverVelVarX (gp : HumanDriverVelocityGP) (μ : EuclideanSpace ℝ (Fin 2))
    (S_star : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  gpLinearizedPredVar gp.meanX gp.varX μ S_star

/-- Unfolding equation for `humanDriverVelVarX`. -/
theorem humanDriverVelVarX_def (gp : HumanDriverVelocityGP) (μ : EuclideanSpace ℝ (Fin 2))
    (S_star : Matrix (Fin 2) (Fin 2) ℝ) :
    humanDriverVelVarX gp μ S_star = gpLinearizedPredVar gp.meanX gp.varX μ S_star := rfl

/-- Step (i) linearized lateral velocity variance prediction $\tilde{\sigma}_{y,i}^2$. -/
noncomputable def humanDriverVelVarY (gp : HumanDriverVelocityGP) (μ : EuclideanSpace ℝ (Fin 2))
    (S_star : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  gpLinearizedPredVar gp.meanY gp.varY μ S_star

/-- Unfolding equation for `humanDriverVelVarY`. -/
theorem humanDriverVelVarY_def (gp : HumanDriverVelocityGP) (μ : EuclideanSpace ℝ (Fin 2))
    (S_star : Matrix (Fin 2) (Fin 2) ℝ) :
    humanDriverVelVarY gp μ S_star = gpLinearizedPredVar gp.meanY gp.varY μ S_star := rfl

/-- Step (i) diagonal predicted velocity covariance matrix
$\mathrm{diag}(\begin{bmatrix} \tilde{\sigma}_{x,i}^2 & \tilde{\sigma}_{y,i}^2 \end{bmatrix})$. -/
noncomputable def humanDriverVelCovDiag (gp : HumanDriverVelocityGP)
    (μ : EuclideanSpace ℝ (Fin 2)) (S_star : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![humanDriverVelVarX gp μ S_star, humanDriverVelVarY gp μ S_star]

/-- Unfolding equation for `humanDriverVelCovDiag`. -/
theorem humanDriverVelCovDiag_def (gp : HumanDriverVelocityGP) (μ : EuclideanSpace ℝ (Fin 2))
    (S_star : Matrix (Fin 2) (Fin 2) ℝ) :
    humanDriverVelCovDiag gp μ S_star =
      Matrix.diagonal ![humanDriverVelVarX gp μ S_star, humanDriverVelVarY gp μ S_star] := rfl

/-- Longitudinal entry `(0, 0)` of `humanDriverVelCovDiag`. -/
@[simp, grind =]
theorem humanDriverVelCovDiag_zero_zero (gp : HumanDriverVelocityGP)
    (μ : EuclideanSpace ℝ (Fin 2)) (S_star : Matrix (Fin 2) (Fin 2) ℝ) :
    humanDriverVelCovDiag gp μ S_star 0 0 = humanDriverVelVarX gp μ S_star := rfl

/-- Lateral entry `(1, 1)` of `humanDriverVelCovDiag`. -/
@[simp, grind =]
theorem humanDriverVelCovDiag_one_one (gp : HumanDriverVelocityGP)
    (μ : EuclideanSpace ℝ (Fin 2)) (S_star : Matrix (Fin 2) (Fin 2) ℝ) :
    humanDriverVelCovDiag gp μ S_star 1 1 = humanDriverVelVarY gp μ S_star := rfl

/-- Off-diagonal entries of `humanDriverVelCovDiag` vanish. -/
theorem humanDriverVelCovDiag_offDiag (gp : HumanDriverVelocityGP) (μ : EuclideanSpace ℝ (Fin 2))
    (S_star : Matrix (Fin 2) (Fin 2) ℝ) {i j : Fin 2} (hij : i ≠ j) :
    humanDriverVelCovDiag gp μ S_star i j = 0 := Matrix.diagonal_apply_ne _ hij

/-- Step (ii) forward Euler one-step position mean update (`GPModelling.tex:101`):
$\mu_{*,i+1} = \mu_{*,i} + T_{\mathrm{s}} \begin{bmatrix} \tilde{\mu}_{x,i} &
\tilde{\mu}_{y,i} \end{bmatrix}^\top$. -/
def humanDriverEulerMeanStep (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  μ + Ts • humanDriverVelMeanVec gp μ

/-- Unfolding equation for `humanDriverEulerMeanStep`. -/
theorem humanDriverEulerMeanStep_def (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    humanDriverEulerMeanStep gp Ts μ = μ + Ts • humanDriverVelMeanVec gp μ := rfl

/-- Coordinatewise evaluation of `humanDriverEulerMeanStep`. -/
@[simp, grind =]
theorem humanDriverEulerMeanStep_apply (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    humanDriverEulerMeanStep gp Ts μ c = μ c + Ts * humanDriverVelMeanVec gp μ c := rfl

/-- Step (ii) forward Euler one-step position covariance update (`GPModelling.tex:101`):
$\Sigma_{*,i+1} = \Sigma_{*,i} + T_{\mathrm{s}}^2 \mathrm{diag}(\begin{bmatrix}
\tilde{\sigma}_{x,i}^2 & \tilde{\sigma}_{y,i}^2 \end{bmatrix})$. -/
noncomputable def humanDriverEulerCovStep (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) (S_star : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  S_star + Ts ^ 2 • humanDriverVelCovDiag gp μ S_star

/-- Unfolding equation for `humanDriverEulerCovStep`. -/
theorem humanDriverEulerCovStep_def (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) (S_star : Matrix (Fin 2) (Fin 2) ℝ) :
    humanDriverEulerCovStep gp Ts μ S_star =
      S_star + Ts ^ 2 • humanDriverVelCovDiag gp μ S_star := rfl

/-- Entrywise evaluation of `humanDriverEulerCovStep`. -/
@[simp, grind =]
theorem humanDriverEulerCovStep_apply (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) (S_star : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    humanDriverEulerCovStep gp Ts μ S_star i j =
      S_star i j + Ts ^ 2 * humanDriverVelCovDiag gp μ S_star i j := rfl

/-- **Exact Step (ii) forward Euler Gaussian propagation law (`GPModelling.tex:101`)**:
Given $p_i \sim \mathcal{N}(\mu_{*,i}, \Sigma_{*,i})$ and an independent velocity prediction
$v_i \sim \mathcal{N}(\begin{bmatrix} \tilde{\mu}_{x,i} & \tilde{\mu}_{y,i} \end{bmatrix}^\top,
\mathrm{diag}(\tilde{\sigma}_{x,i}^2, \tilde{\sigma}_{y,i}^2))$ (neglecting position-velocity
correlation per Footnote 4 of `GPModelling.tex:101`), the successor position $p_{i+1} = p_i +
T_{\mathrm{s}} v_i$ has multivariate Gaussian law $\mathcal{N}(\mu_{*,i+1}, \Sigma_{*,i+1})$. -/
theorem hasLaw_humanDriverEulerStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {gp : HumanDriverVelocityGP} (hvarX : ∀ x, 0 ≤ gp.varX x) (hvarY : ∀ x, 0 ≤ gp.varY x)
    (Ts : ℝ) (μ_i : EuclideanSpace ℝ (Fin 2)) {S_i : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S_i.PosSemidef) {p_i v_i : Ω → EuclideanSpace ℝ (Fin 2)}
    (hp : HasLaw p_i (multivariateGaussian μ_i S_i) P)
    (hv : HasLaw v_i (multivariateGaussian (humanDriverVelMeanVec gp μ_i)
      (humanDriverVelCovDiag gp μ_i S_i)) P)
    (hindep : IndepFun p_i v_i P) :
    HasLaw (fun ω ↦ p_i ω + Ts • v_i ω)
      (multivariateGaussian (humanDriverEulerMeanStep gp Ts μ_i)
        (humanDriverEulerCovStep gp Ts μ_i S_i)) P := by
  have hVpsd : (humanDriverVelCovDiag gp μ_i S_i).PosSemidef := by
    rw [humanDriverVelCovDiag_def, Matrix.posSemidef_diagonal_iff]
    intro c; fin_cases c
    · exact gpLinearizedPredVar_nonneg (hvarX _) hS
    · exact gpLinearizedPredVar_nonneg (hvarY _) hS
  have hTsV : HasLaw (fun ω ↦ Ts • v_i ω)
      (multivariateGaussian (Ts • humanDriverVelMeanVec gp μ_i)
        (Ts ^ 2 • humanDriverVelCovDiag gp μ_i S_i)) P := by
    have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
      (humanDriverVelMeanVec gp μ_i) hVpsd 0 Ts
    simp only [zero_add] at hmap
    refine ⟨(continuous_const_smul Ts).measurable.comp_aemeasurable hv.aemeasurable, ?_⟩
    change P.map ((fun z : EuclideanSpace ℝ (Fin 2) ↦ Ts • z) ∘ v_i) = _
    rw [← AEMeasurable.map_map_of_aemeasurable
      (continuous_const_smul Ts).measurable.aemeasurable hv.aemeasurable, hv.map_eq, hmap]
  have hindep' : IndepFun p_i (fun ω ↦ Ts • v_i ω) P :=
    hindep.comp measurable_id (continuous_const_smul Ts).measurable
  change HasLaw (p_i + fun ω ↦ Ts • v_i ω) _ P
  exact hindep'.hasLaw_add_multivariateGaussian hp hTsV hS (hVpsd.smul (sq_nonneg Ts))

/-- Multi-step forward Euler position mean trajectory $\mu_{*,i}$ starting from $\mu_{*,0} = p_0$.
-/
def humanDriverMeanRollout (gp : HumanDriverVelocityGP) (Ts : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => p₀
  | i + 1 => humanDriverEulerMeanStep gp Ts (humanDriverMeanRollout gp Ts p₀ i)

/-- At horizon step $i = 0$, `humanDriverMeanRollout` equals $p_0$. -/
@[simp, grind =]
theorem humanDriverMeanRollout_zero (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) : humanDriverMeanRollout gp Ts p₀ 0 = p₀ := rfl

/-- One-step recursion for `humanDriverMeanRollout`. -/
@[simp, grind =]
theorem humanDriverMeanRollout_succ (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    humanDriverMeanRollout gp Ts p₀ (i + 1) =
      humanDriverEulerMeanStep gp Ts (humanDriverMeanRollout gp Ts p₀ i) := rfl

/-- Bridge from `humanDriverMeanRollout` to `Dynamics.stateRollout`. -/
theorem humanDriverMeanRollout_eq_stateRollout (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    humanDriverMeanRollout gp Ts p₀ =
      Dynamics.stateRollout (fun _ μ (_ : Unit) ↦ humanDriverEulerMeanStep gp Ts μ) p₀
        (fun _ ↦ ()) := by
  funext i; induction i with | zero => rfl | succ i ih => simp [ih]

/-- Multi-step forward Euler position covariance trajectory $\Sigma_{*,i}$ starting from
$\Sigma_{*,0} = 0$. -/
noncomputable def humanDriverCovRollout (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 0
  | i + 1 =>
      humanDriverEulerCovStep gp Ts (humanDriverMeanRollout gp Ts p₀ i)
        (humanDriverCovRollout gp Ts p₀ i)

/-- At horizon step $i = 0$, `humanDriverCovRollout` equals $0$. -/
@[simp, grind =]
theorem humanDriverCovRollout_zero (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) : humanDriverCovRollout gp Ts p₀ 0 = 0 := rfl

/-- One-step recursion for `humanDriverCovRollout`. -/
@[simp, grind =]
theorem humanDriverCovRollout_succ (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    humanDriverCovRollout gp Ts p₀ (i + 1) =
      humanDriverEulerCovStep gp Ts (humanDriverMeanRollout gp Ts p₀ i)
        (humanDriverCovRollout gp Ts p₀ i) := rfl

/-- Predicted longitudinal position variance $\sigma_{x,*,i}^2 = (\Sigma_{*,i})_{0,0}$. -/
noncomputable def humanDriverPosVarX (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) : ℝ :=
  humanDriverCovRollout gp Ts p₀ i 0 0

/-- Unfolding equation for `humanDriverPosVarX`. -/
theorem humanDriverPosVarX_def (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    humanDriverPosVarX gp Ts p₀ i = humanDriverCovRollout gp Ts p₀ i 0 0 := rfl

/-- Predicted lateral position variance $\sigma_{y,*,i}^2 = (\Sigma_{*,i})_{1,1}$. -/
noncomputable def humanDriverPosVarY (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) : ℝ :=
  humanDriverCovRollout gp Ts p₀ i 1 1

/-- Unfolding equation for `humanDriverPosVarY`. -/
theorem humanDriverPosVarY_def (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    humanDriverPosVarY gp Ts p₀ i = humanDriverCovRollout gp Ts p₀ i 1 1 := rfl

/-- Predicted longitudinal position standard deviation $\sigma_{x,*,i} = \sqrt{\sigma_{x,*,i}^2}$.
-/
noncomputable def humanDriverPosStdX (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) : ℝ :=
  Real.sqrt (humanDriverPosVarX gp Ts p₀ i)

/-- Unfolding equation for `humanDriverPosStdX`. -/
theorem humanDriverPosStdX_def (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    humanDriverPosStdX gp Ts p₀ i = Real.sqrt (humanDriverPosVarX gp Ts p₀ i) := rfl

/-- Predicted lateral position standard deviation $\sigma_{y,*,i} = \sqrt{\sigma_{y,*,i}^2}$. -/
noncomputable def humanDriverPosStdY (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) : ℝ :=
  Real.sqrt (humanDriverPosVarY gp Ts p₀ i)

/-- Unfolding equation for `humanDriverPosStdY`. -/
theorem humanDriverPosStdY_def (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    humanDriverPosStdY gp Ts p₀ i = Real.sqrt (humanDriverPosVarY gp Ts p₀ i) := rfl

/-- Total Euclidean position standard deviation
$\sigma_i = \sqrt{\sigma_{x,*,i}^2 + \sigma_{y,*,i}^2}$ at horizon step $i$. -/
noncomputable def humanDriverPosTotalStd (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) : ℝ :=
  Real.sqrt (humanDriverPosVarX gp Ts p₀ i + humanDriverPosVarY gp Ts p₀ i)

/-- Unfolding equation for `humanDriverPosTotalStd`. -/
theorem humanDriverPosTotalStd_def (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    humanDriverPosTotalStd gp Ts p₀ i =
      Real.sqrt (humanDriverPosVarX gp Ts p₀ i + humanDriverPosVarY gp Ts p₀ i) := rfl

/-- At horizon step $i = 0$, the longitudinal position variance vanishes. -/
@[simp, grind =]
theorem humanDriverPosVarX_zero (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) : humanDriverPosVarX gp Ts p₀ 0 = 0 := rfl

/-- At horizon step $i = 0$, the lateral position variance vanishes. -/
@[simp, grind =]
theorem humanDriverPosVarY_zero (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) : humanDriverPosVarY gp Ts p₀ 0 = 0 := rfl

/-- Off-diagonal entries of `humanDriverCovRollout` vanish at every step $k$. -/
theorem humanDriverCovRollout_offDiag_eq_zero (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) {i j : Fin 2} (hij : i ≠ j) :
    humanDriverCovRollout gp Ts p₀ k i j = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [humanDriverCovRollout_succ, humanDriverEulerCovStep_apply, ih,
      humanDriverVelCovDiag_offDiag _ _ _ hij, mul_zero, add_zero]

/-- At every step $k$, `humanDriverCovRollout` is diagonal with entries `humanDriverPosVarX` and
`humanDriverPosVarY`. -/
theorem humanDriverCovRollout_eq_diagonal (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    humanDriverCovRollout gp Ts p₀ k =
      Matrix.diagonal ![humanDriverPosVarX gp Ts p₀ k, humanDriverPosVarY gp Ts p₀ k] := by
  ext i j; fin_cases i <;> fin_cases j
  · rfl
  · exact humanDriverCovRollout_offDiag_eq_zero gp Ts p₀ k (by decide)
  · exact humanDriverCovRollout_offDiag_eq_zero gp Ts p₀ k (by decide)
  · rfl

/-- At every step $k$, `humanDriverCovRollout` is symmetric. -/
theorem isSymm_humanDriverCovRollout (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : (humanDriverCovRollout gp Ts p₀ k).IsSymm := by
  rw [humanDriverCovRollout_eq_diagonal]; exact Matrix.isSymm_diagonal _

/-- Positive semidefiniteness of `humanDriverCovRollout` when `gp.varX` and `gp.varY` are
nonnegative. -/
theorem posSemidef_humanDriverCovRollout {gp : HumanDriverVelocityGP}
    (hvarX : ∀ x, 0 ≤ gp.varX x) (hvarY : ∀ x, 0 ≤ gp.varY x)
    (Ts : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (humanDriverCovRollout gp Ts p₀ k).PosSemidef := by
  induction k with
  | zero => rw [humanDriverCovRollout_zero]; exact Matrix.PosSemidef.zero
  | succ k ih =>
    rw [humanDriverCovRollout_succ, humanDriverEulerCovStep_def]
    have hX : 0 ≤ humanDriverVelVarX gp (humanDriverMeanRollout gp Ts p₀ k)
        (humanDriverCovRollout gp Ts p₀ k) := gpLinearizedPredVar_nonneg (hvarX _) ih
    have hY : 0 ≤ humanDriverVelVarY gp (humanDriverMeanRollout gp Ts p₀ k)
        (humanDriverCovRollout gp Ts p₀ k) := gpLinearizedPredVar_nonneg (hvarY _) ih
    have hdiag : (humanDriverVelCovDiag gp (humanDriverMeanRollout gp Ts p₀ k)
        (humanDriverCovRollout gp Ts p₀ k)).PosSemidef := by
      rw [humanDriverVelCovDiag_def, Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i
      · exact hX
      · exact hY
    exact ih.add (hdiag.smul (sq_nonneg Ts))

/-- Positive semidefiniteness of `humanDriverCovRollout` for the canonical squared-exponential
human-driver velocity GP model `humanDriverSquaredExpVelocityGP`. -/
theorem posSemidef_humanDriverCovRollout_squaredExp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mX mY : EuclideanSpace ℝ (Fin 2) → ℝ) {lamX betaX σX lamY betaY σY : ℝ}
    (hlamX : 0 ≤ lamX) (hbetaX : betaX ≠ 0) (hσX : σX ≠ 0)
    (hlamY : 0 ≤ lamY) (hbetaY : betaY ≠ 0) (hσY : σY ≠ 0)
    (Z : ι → EuclideanSpace ℝ (Fin 2)) (γX γY : ι → ℝ)
    (Ts : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (humanDriverCovRollout
      (humanDriverSquaredExpVelocityGP mX mY lamX betaX σX lamY betaY σY Z γX γY)
      Ts p₀ k).PosSemidef :=
  posSemidef_humanDriverCovRollout
    (fun x ↦ (gpPosteriorNoisyVar_pos
      (isCovarianceKernel_squaredExpKernel hlamX hbetaX) Z hσX x).le)
    (fun x ↦ (gpPosteriorNoisyVar_pos
      (isCovarianceKernel_squaredExpKernel hlamY hbetaY) Z hσY x).le) Ts p₀ k

/-- Nonnegativity of `humanDriverPosVarX`. -/
theorem humanDriverPosVarX_nonneg {gp : HumanDriverVelocityGP}
    (hvarX : ∀ x, 0 ≤ gp.varX x) (hvarY : ∀ x, 0 ≤ gp.varY x)
    (Ts : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : 0 ≤ humanDriverPosVarX gp Ts p₀ k :=
  (posSemidef_humanDriverCovRollout hvarX hvarY Ts p₀ k).diag_nonneg

/-- Nonnegativity of `humanDriverPosVarY`. -/
theorem humanDriverPosVarY_nonneg {gp : HumanDriverVelocityGP}
    (hvarX : ∀ x, 0 ≤ gp.varX x) (hvarY : ∀ x, 0 ≤ gp.varY x)
    (Ts : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : 0 ≤ humanDriverPosVarY gp Ts p₀ k :=
  (posSemidef_humanDriverCovRollout hvarX hvarY Ts p₀ k).diag_nonneg

/-- Closed-form cumulative sum for longitudinal position variance $\sigma_{x,*,k}^2$. -/
theorem humanDriverPosVarX_eq_sum (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    humanDriverPosVarX gp Ts p₀ k =
      ∑ j ∈ Finset.range k,
        Ts ^ 2 * humanDriverVelVarX gp (humanDriverMeanRollout gp Ts p₀ j)
          (humanDriverCovRollout gp Ts p₀ j) := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- Closed-form cumulative sum for lateral position variance $\sigma_{y,*,k}^2$. -/
theorem humanDriverPosVarY_eq_sum (gp : HumanDriverVelocityGP) (Ts : ℝ)
    (p₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    humanDriverPosVarY gp Ts p₀ k =
      ∑ j ∈ Finset.range k,
        Ts ^ 2 * humanDriverVelVarY gp (humanDriverMeanRollout gp Ts p₀ j)
          (humanDriverCovRollout gp Ts p₀ j) := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- Monotonicity of longitudinal position variance along the horizon. -/
theorem humanDriverPosVarX_mono {gp : HumanDriverVelocityGP}
    (hvarX : ∀ x, 0 ≤ gp.varX x) (hvarY : ∀ x, 0 ≤ gp.varY x)
    (Ts : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) : Monotone (humanDriverPosVarX gp Ts p₀) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hpsd := posSemidef_humanDriverCovRollout hvarX hvarY Ts p₀ k
  have hstep : 0 ≤ Ts ^ 2 * humanDriverVelVarX gp (humanDriverMeanRollout gp Ts p₀ k)
      (humanDriverCovRollout gp Ts p₀ k) :=
    mul_nonneg (sq_nonneg Ts) (gpLinearizedPredVar_nonneg (hvarX _) hpsd)
  change humanDriverPosVarX gp Ts p₀ k ≤
    humanDriverPosVarX gp Ts p₀ k +
      Ts ^ 2 * humanDriverVelVarX gp (humanDriverMeanRollout gp Ts p₀ k)
        (humanDriverCovRollout gp Ts p₀ k)
  linarith

/-- Monotonicity of lateral position variance along the horizon. -/
theorem humanDriverPosVarY_mono {gp : HumanDriverVelocityGP}
    (hvarX : ∀ x, 0 ≤ gp.varX x) (hvarY : ∀ x, 0 ≤ gp.varY x)
    (Ts : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) : Monotone (humanDriverPosVarY gp Ts p₀) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hpsd := posSemidef_humanDriverCovRollout hvarX hvarY Ts p₀ k
  have hstep : 0 ≤ Ts ^ 2 * humanDriverVelVarY gp (humanDriverMeanRollout gp Ts p₀ k)
      (humanDriverCovRollout gp Ts p₀ k) :=
    mul_nonneg (sq_nonneg Ts) (gpLinearizedPredVar_nonneg (hvarY _) hpsd)
  change humanDriverPosVarY gp Ts p₀ k ≤
    humanDriverPosVarY gp Ts p₀ k +
      Ts ^ 2 * humanDriverVelVarY gp (humanDriverMeanRollout gp Ts p₀ k)
        (humanDriverCovRollout gp Ts p₀ k)
  linarith

/-- Monotonicity of longitudinal position standard deviation along the horizon. -/
theorem humanDriverPosStdX_mono {gp : HumanDriverVelocityGP}
    (hvarX : ∀ x, 0 ≤ gp.varX x) (hvarY : ∀ x, 0 ≤ gp.varY x)
    (Ts : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) : Monotone (humanDriverPosStdX gp Ts p₀) :=
  fun _ _ hij ↦ Real.sqrt_le_sqrt (humanDriverPosVarX_mono hvarX hvarY Ts p₀ hij)

/-- Monotonicity of lateral position standard deviation along the horizon. -/
theorem humanDriverPosStdY_mono {gp : HumanDriverVelocityGP}
    (hvarX : ∀ x, 0 ≤ gp.varX x) (hvarY : ∀ x, 0 ≤ gp.varY x)
    (Ts : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) : Monotone (humanDriverPosStdY gp Ts p₀) :=
  fun _ _ hij ↦ Real.sqrt_le_sqrt (humanDriverPosVarY_mono hvarX hvarY Ts p₀ hij)

/-- Monotonicity of total Euclidean position standard deviation along the horizon. -/
theorem humanDriverPosTotalStd_mono {gp : HumanDriverVelocityGP}
    (hvarX : ∀ x, 0 ≤ gp.varX x) (hvarY : ∀ x, 0 ≤ gp.varY x)
    (Ts : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) : Monotone (humanDriverPosTotalStd gp Ts p₀) :=
  fun _ _ hij ↦ Real.sqrt_le_sqrt
    (add_le_add (humanDriverPosVarX_mono hvarX hvarY Ts p₀ hij)
      (humanDriverPosVarY_mono hvarX hvarY Ts p₀ hij))

end HumanDriverModel

/-! ## Chebyshev Confidence Bounds for Predicted Positions (Eq. (8)) -/

section ChebyshevBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Chebyshev confidence scaling factor $\nu(\omega) = \sqrt{\omega^{-1}}$ (`GPModelling.tex:115`).
-/
noncomputable def chebyshevFactor (ω : ℝ) : ℝ := Real.sqrt (ω⁻¹)

/-- Unfolding equation for `chebyshevFactor`. -/
theorem chebyshevFactor_def (ω : ℝ) : chebyshevFactor ω = Real.sqrt (ω⁻¹) := rfl

/-- Strict positivity of `chebyshevFactor ω` for $\omega > 0$. -/
theorem chebyshevFactor_pos {ω : ℝ} (hω : 0 < ω) : 0 < chebyshevFactor ω :=
  Real.sqrt_pos.mpr (inv_pos.mpr hω)

/-- Squaring `chebyshevFactor ω` recovers $\omega^{-1}$ for $\omega \ge 0$. -/
@[simp, grind =]
theorem sq_chebyshevFactor {ω : ℝ} (hω : 0 ≤ ω) :
    (chebyshevFactor ω) ^ 2 = ω⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hω)

/-- For $\omega \in (0, 1)$, $1 < \nu(\omega)$. -/
theorem one_lt_chebyshevFactor {ω : ℝ} (hω₀ : 0 < ω) (hω₁ : ω < 1) :
    1 < chebyshevFactor ω := by
  rw [chebyshevFactor_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (one_lt_inv₀ hω₀ |>.mpr hω₁)

private theorem markov_sq_confidence_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_int : Integrable (fun x ↦ Y x ^ 2) P)
    {V : ℝ} (hV_nn : 0 ≤ V) (hV : ∫ x, Y x ^ 2 ∂P ≤ V) {ω : ℝ} (hω₀ : 0 < ω) :
    1 - ω ≤ P.real {x | Y x ≤ chebyshevFactor ω * Real.sqrt V} := by
  let c : ℝ := chebyshevFactor ω * Real.sqrt V
  have hc_nn : 0 ≤ c := mul_nonneg (chebyshevFactor_pos hω₀).le (Real.sqrt_nonneg V)
  rcases eq_or_lt_of_le hV_nn with rfl | hV_pos
  · have hint0 : ∫ x, Y x ^ 2 ∂P = 0 :=
      le_antisymm hV (integral_nonneg fun x ↦ sq_nonneg (Y x))
    have hae0 : ∀ᵐ x ∂P, Y x ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (Y x)) hY_int).mp hint0
    have hPreal0 : P.real {x | Y x ^ 2 ≠ 0} = 0 := by
      rw [Measure.real, ae_iff.mp hae0, ENNReal.toReal_zero]
    have huniv : (Set.univ : Set Ω) ⊆ {x | Y x ≤ c} ∪ {x | Y x ^ 2 ≠ 0} := fun x _ ↦ by
      by_cases hx : Y x ^ 2 = 0
      · exact Or.inl (by simpa [sq_eq_zero_iff.mp hx] using hc_nn)
      · exact Or.inr hx
    have hsum : 1 ≤ P.real {x | Y x ≤ c} + P.real {x | Y x ^ 2 ≠ 0} :=
      calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
        _ ≤ P.real ({x | Y x ≤ c} ∪ {x | Y x ^ 2 ≠ 0}) := measureReal_mono huniv
        _ ≤ P.real {x | Y x ≤ c} + P.real {x | Y x ^ 2 ≠ 0} := measureReal_union_le _ _
    linarith
  · have hc_pos : 0 < c := mul_pos (chebyshevFactor_pos hω₀) (Real.sqrt_pos.mpr hV_pos)
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    have hc2_eq : c ^ 2 = ω⁻¹ * V := by
      dsimp [c]; rw [mul_pow, sq_chebyshevFactor hω₀.le, Real.sq_sqrt hV_pos.le]
    have hmarkov : c ^ 2 * P.real {x | c ^ 2 ≤ Y x ^ 2} ≤ c ^ 2 * ω :=
      calc c ^ 2 * P.real {x | c ^ 2 ≤ Y x ^ 2}
        _ ≤ ∫ x, Y x ^ 2 ∂P :=
          mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun x ↦ sq_nonneg (Y x)) hY_int (c ^ 2)
        _ ≤ V := hV
        _ = c ^ 2 * ω := by rw [hc2_eq, mul_comm (ω⁻¹) V, inv_mul_cancel_right₀ hω₀.ne']
    have htail : P.real {x | c ^ 2 ≤ Y x ^ 2} ≤ ω := le_of_mul_le_mul_left hmarkov hc2_pos
    have huniv : (Set.univ : Set Ω) ⊆ {x | Y x ≤ c} ∪ {x | c ^ 2 ≤ Y x ^ 2} := fun x _ ↦
      (le_total (Y x) c).elim Or.inl fun hge ↦ Or.inr (pow_le_pow_left₀ hc_nn hge 2)
    have hsum : 1 ≤ P.real {x | Y x ≤ c} + P.real {x | c ^ 2 ≤ Y x ^ 2} :=
      calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
        _ ≤ P.real ({x | Y x ≤ c} ∪ {x | c ^ 2 ≤ Y x ^ 2}) := measureReal_mono huniv
        _ ≤ P.real {x | Y x ≤ c} + P.real {x | c ^ 2 ≤ Y x ^ 2} := measureReal_union_le _ _
    linarith

/-- **One-dimensional Chebyshev confidence bound**: for any square-integrable $X : \Omega \to
\mathbb{R}$ with mean $\mu = \int X\, dP$, standard deviation $\sigma = \sqrt{\mathrm{Var}[X; P]}$,
and $\omega > 0$, $P(|X - \mu| \le \nu(\omega)\sigma) \ge 1 - \omega$. -/
theorem chebyshev_confidence_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) {μ σ ω : ℝ}
    (hμ : μ = ∫ x, X x ∂P) (hσ : σ = Real.sqrt (Var[X; P])) (hω₀ : 0 < ω) :
    1 - ω ≤ P.real {x | |X x - μ| ≤ chebyshevFactor ω * σ} := by
  subst hμ hσ
  have hY_int : Integrable (fun x ↦ |X x - ∫ y, X y ∂P| ^ 2) P := by
    simp only [sq_abs]; exact (hX.sub (memLp_const _)).integrable_sq
  have hV : (∫ x, |X x - ∫ y, X y ∂P| ^ 2 ∂P) ≤ Var[X; P] := by
    simp only [sq_abs]; exact (variance_eq_integral hX.aemeasurable).symm.le
  exact markov_sq_confidence_bound hY_int (variance_nonneg X P) hV hω₀

/-- **Planar coordinate Chebyshev confidence bounds (Eq. (8), )**:
$P(|p_{x,i} - \mu_{x,*,i}| \le \nu \sigma_{x,*,i}) \ge 1 - \omega$ and
$P(|p_{y,i} - \mu_{y,*,i}| \le \nu \sigma_{y,*,i}) \ge 1 - \omega$. -/
theorem chebyshev_planar_coord_confidence_bounds {P : Measure Ω} [IsProbabilityMeasure P]
    {pX pY : Ω → ℝ} (hpX : MemLp pX 2 P) (hpY : MemLp pY 2 P) {μX μY σX σY ω : ℝ}
    (hμX : μX = ∫ x, pX x ∂P) (hμY : μY = ∫ x, pY x ∂P)
    (hσX : σX = Real.sqrt (Var[pX; P])) (hσY : σY = Real.sqrt (Var[pY; P]))
    (hω₀ : 0 < ω) (hω₁ : ω < 1) :
    0 < 1 - ω ∧
      1 - ω ≤ P.real {x | |pX x - μX| ≤ chebyshevFactor ω * σX} ∧
      1 - ω ≤ P.real {x | |pY x - μY| ≤ chebyshevFactor ω * σY} :=
  ⟨sub_pos.mpr hω₁, chebyshev_confidence_bound hpX hμX hσX hω₀,
    chebyshev_confidence_bound hpY hμY hσY hω₀⟩

/-- **Two-dimensional Euclidean Chebyshev confidence bound**:
$P(\|p_i - \mu_{*,i}\|_2 \le \nu(\omega)\sqrt{\sigma_{x,*,i}^2 + \sigma_{y,*,i}^2}) \ge 1 -
\omega$. -/
theorem chebyshev_euclidean_confidence_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {p : Ω → EuclideanSpace ℝ (Fin 2)}
    (hp₀ : MemLp (fun x ↦ p x 0) 2 P) (hp₁ : MemLp (fun x ↦ p x 1) 2 P)
    {μ : EuclideanSpace ℝ (Fin 2)} {σX σY ω : ℝ}
    (hμ₀ : μ 0 = ∫ x, p x 0 ∂P) (hμ₁ : μ 1 = ∫ x, p x 1 ∂P)
    (hσX : σX = Real.sqrt (Var[fun x ↦ p x 0; P]))
    (hσY : σY = Real.sqrt (Var[fun x ↦ p x 1; P])) (hω₀ : 0 < ω) :
    1 - ω ≤ P.real {x | ‖p x - μ‖ ≤ chebyshevFactor ω * Real.sqrt (σX ^ 2 + σY ^ 2)} := by
  subst hσX hσY
  have hnorm_sq : (fun x ↦ ‖p x - μ‖ ^ 2) =
      fun x ↦ (p x 0 - μ 0) ^ 2 + (p x 1 - μ 1) ^ 2 := by
    ext x; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
  have hint₀ : Integrable (fun x ↦ (p x 0 - μ 0) ^ 2) P :=
    (hp₀.sub (memLp_const _)).integrable_sq
  have hint₁ : Integrable (fun x ↦ (p x 1 - μ 1) ^ 2) P :=
    (hp₁.sub (memLp_const _)).integrable_sq
  have hY_int : Integrable (fun x ↦ ‖p x - μ‖ ^ 2) P := hnorm_sq ▸ hint₀.add hint₁
  have hV_eq : Real.sqrt (Var[fun x ↦ p x 0; P]) ^ 2 + Real.sqrt (Var[fun x ↦ p x 1; P]) ^ 2 =
      Var[fun x ↦ p x 0; P] + Var[fun x ↦ p x 1; P] := by
    rw [Real.sq_sqrt (variance_nonneg _ P), Real.sq_sqrt (variance_nonneg _ P)]
  have hV_int : (∫ x, ‖p x - μ‖ ^ 2 ∂P) ≤
      Real.sqrt (Var[fun x ↦ p x 0; P]) ^ 2 + Real.sqrt (Var[fun x ↦ p x 1; P]) ^ 2 := by
    rw [hnorm_sq, integral_add hint₀ hint₁, hV_eq, hμ₀, hμ₁,
      variance_eq_integral hp₀.aemeasurable, variance_eq_integral hp₁.aemeasurable]
  exact markov_sq_confidence_bound hY_int
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) hV_int hω₀

/-- Specialization of `chebyshev_euclidean_confidence_bound` to the rolled-out human-driver
position mean `humanDriverMeanRollout` and total standard deviation `humanDriverPosTotalStd`. -/
theorem chebyshev_euclidean_humanDriverPosTotalStd {P : Measure Ω} [IsProbabilityMeasure P]
    (gp : HumanDriverVelocityGP) (Ts : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (i : ℕ)
    {p : Ω → EuclideanSpace ℝ (Fin 2)}
    (hp₀ : MemLp (fun x ↦ p x 0) 2 P) (hp₁ : MemLp (fun x ↦ p x 1) 2 P)
    (hμ₀ : humanDriverMeanRollout gp Ts p₀ i 0 = ∫ x, p x 0 ∂P)
    (hμ₁ : humanDriverMeanRollout gp Ts p₀ i 1 = ∫ x, p x 1 ∂P)
    (hvar₀ : humanDriverPosVarX gp Ts p₀ i = Var[fun x ↦ p x 0; P])
    (hvar₁ : humanDriverPosVarY gp Ts p₀ i = Var[fun x ↦ p x 1; P])
    {ω : ℝ} (hω₀ : 0 < ω) :
    1 - ω ≤ P.real {x |
      ‖p x - humanDriverMeanRollout gp Ts p₀ i‖ ≤
        chebyshevFactor ω * humanDriverPosTotalStd gp Ts p₀ i} := by
  have hstd : humanDriverPosTotalStd gp Ts p₀ i =
      Real.sqrt (Real.sqrt (Var[fun x ↦ p x 0; P]) ^ 2 +
        Real.sqrt (Var[fun x ↦ p x 1; P]) ^ 2) := by
    rw [humanDriverPosTotalStd_def, hvar₀, hvar₁,
      Real.sq_sqrt (variance_nonneg _ P), Real.sq_sqrt (variance_nonneg _ P)]
  rw [hstd]
  exact chebyshev_euclidean_confidence_bound hp₀ hp₁ hμ₀ hμ₁ rfl rfl hω₀

end ChebyshevBounds

end Papers.arxiv_2303_04725
