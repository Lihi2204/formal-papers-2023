module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binxu Wang, John J. Vastola, "The Hidden
   Linear Structure in Score-Based Models and its Application", arXiv:2311.10892 (v1),
   https://arxiv.org/abs/2311.10892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2311_10892.Defs

import PaperLib.Probability.SteinMethod.MultivariateNormal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gaussian Score Function and EDM Probability Flow ODE

This module formalizes the exact linear theory of the Gaussian score function and the closed-form
solution to the Elucidating Diffusion Models (EDM) probability flow ODE studied in Binxu Wang and
John J. Vastola, *The Hidden Linear Structure in Score-Based Models and its Application*
(`arXiv:2311.10892v1`):

* Woodbury matrix inversion identity for $\sigma^2 I + S$ under a compact eigendecomposition
  $S = U \Lambda U^\top$, yielding the Woodbury-factored Gaussian score and its decomposition
  into the isotropic score minus an on-manifold spectral correction.
* Identification of `gaussianScore μ S σ x` with
  $\nabla_x \log \mathcal{N}(x; \mu, \sigma^2 I + S)$.
* Orthogonal decomposition of $x - \mu$ into the off-manifold component $(I - U U^\top)(x - \mu)$
  and the principal-axis modes $\sum_k c_k u_k$.
* Verification that `edmGaussianTrajectory` satisfies the initial condition at $t = T$ and solves
  the EDM probability flow ODE
  $\dot{x}_t = -\dot{\sigma}_t \sigma_t \nabla_x \log p(x_t, \sigma_t)$, uniqueness of
  solutions on compact intervals, and the closed-form ideal denoiser trajectory.

## Main declarations

* `Papers.arxiv_2311_10892.woodbury_cov_mul_inv`, `woodbury_inv_mul_cov`, and `woodbury_cov_inv`:
  Woodbury inverse identities for $(\sigma^2 I + S)$.
* `Papers.arxiv_2311_10892.gaussianScore_eq_woodburyGaussianScore` and
  `gaussianScore_eq_isotropic_sub`: Woodbury factorization and isotropic-plus-correction split.
* `Papers.arxiv_2311_10892.gradient_log_multivariateGaussianPDFReal_cov_add_smul`: score as
  gradient of log Gaussian density.
* `Papers.arxiv_2311_10892.orthogonal_decomp_of_isSemiOrthogonal`: off-manifold plus
  principal-axis orthogonal decomposition.
* `Papers.arxiv_2311_10892.edmGaussianTrajectory_self`, `hasDerivAt_edmGaussianTrajectory`, and
  `edmGaussianTrajectory_unique`: exact closed-form trajectory and uniqueness for the EDM ODE.
* `Papers.arxiv_2311_10892.idealDenoiser_gaussianScore_eq` and
  `idealDenoiser_edmGaussianTrajectory_eq`: closed-form ideal denoiser along the EDM ODE.

## Source correspondence

* Compiled source: `neurips_2023.tex` (`arXiv:2311.10892v1`).
* Section 2 (Eqs. 1–2), Section 3 (Eqs. 3–5), Section 6.2 (Eqs. 308–314), and Section 7.1
  (Appendix A.1, lines 564–614).
-/

public section

namespace Papers.arxiv_2311_10892

open scoped Matrix RealInnerProductSpace

section WoodburyScore

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma toEuclideanLin_one_sub_mul (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ((1 : Matrix ι ι ℝ) - A).toEuclideanLin v = v - A.toEuclideanLin v := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma mul_diagonal_mul_transpose_toEuclideanLin
    (U : Matrix ι κ ℝ) (w : κ → ℝ) (v : EuclideanSpace ℝ ι) :
    (U * Matrix.diagonal w * Uᵀ).toEuclideanLin v =
      ∑ k : κ, (w k * (Uᵀ.mulVec v.ofLp) k) • eigenColumn U k := by
  ext i
  change ((U * Matrix.diagonal w * Uᵀ).mulVec v.ofLp) i =
    (∑ k : κ, (w k * (Uᵀ.mulVec v.ofLp) k) • eigenColumn U k) i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, eigenColumn_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma diagonal_sub_diagonal_mul_woodburyEigenFilter
    (lam : κ → ℝ) {σ : ℝ} (hlam : ∀ k, lam k + σ ^ 2 ≠ 0) :
    Matrix.diagonal lam - Matrix.diagonal lam * Matrix.diagonal (woodburyEigenFilter lam σ) =
      (σ ^ 2) • Matrix.diagonal (woodburyEigenFilter lam σ) := by
  ext j k
  simp only [Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.smul_apply, woodburyEigenFilter_apply, smul_eq_mul]
  split_ifs with hjk
  · subst hjk
    have hk := hlam j
    field_simp [hk]
    ring
  · simp

/-- Right Woodbury inverse identity for `(σ ^ 2) • 1 + S` when `S = U * diagonal lam * Uᵀ`
with semi-orthogonal `U`. -/
theorem woodbury_cov_mul_inv {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) {σ : ℝ} (hσ : σ ≠ 0)
    (hlam : ∀ k, lam k + σ ^ 2 ≠ 0) :
    ((σ ^ 2) • (1 : Matrix ι ι ℝ) + S) *
      ((1 / σ ^ 2) • ((1 : Matrix ι ι ℝ) -
        U * Matrix.diagonal (woodburyEigenFilter lam σ) * Uᵀ)) = 1 := by
  obtain ⟨hU, hSU⟩ := isCompactEigendecomp_iff.mp hS
  have hUU : Uᵀ * U = 1 := isSemiOrthogonal_iff.mp hU
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  let D : Matrix κ κ ℝ := Matrix.diagonal lam
  let Dt : Matrix κ κ ℝ := Matrix.diagonal (woodburyEigenFilter lam σ)
  have hS_prod : (U * D * Uᵀ) * ((1 : Matrix ι ι ℝ) - U * Dt * Uᵀ) =
      (σ ^ 2) • (U * Dt * Uᵀ) := by
    calc (U * D * Uᵀ) * ((1 : Matrix ι ι ℝ) - U * Dt * Uᵀ)
        = U * D * Uᵀ - U * D * (Uᵀ * U) * Dt * Uᵀ := by
            rw [Matrix.mul_sub, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * (D - D * Dt) * Uᵀ := by
            rw [hUU, Matrix.mul_one]
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = U * ((σ ^ 2) • Dt) * Uᵀ := by
            rw [diagonal_sub_diagonal_mul_woodburyEigenFilter lam hlam]
      _ = (σ ^ 2) • (U * Dt * Uᵀ) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hSU, mul_smul_comm, add_mul, smul_mul_assoc, Matrix.one_mul, hS_prod, ← smul_add,
    sub_add_cancel, smul_smul, one_div_mul_cancel hσ2, one_smul]

/-- Explicit Woodbury matrix inverse formula
`((σ ^ 2) • 1 + S)⁻¹ = (1 / σ ^ 2) • (1 - U * diagonal (woodburyEigenFilter lam σ) * Uᵀ)`. -/
theorem woodbury_cov_inv {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) {σ : ℝ} (hσ : σ ≠ 0)
    (hlam : ∀ k, lam k + σ ^ 2 ≠ 0) :
    ((σ ^ 2) • (1 : Matrix ι ι ℝ) + S)⁻¹ =
      (1 / σ ^ 2) • ((1 : Matrix ι ι ℝ) -
        U * Matrix.diagonal (woodburyEigenFilter lam σ) * Uᵀ) :=
  Matrix.inv_eq_right_inv (woodbury_cov_mul_inv hS hσ hlam)

/-- Left Woodbury inverse identity for `(σ ^ 2) • 1 + S` when `S = U * diagonal lam * Uᵀ`
with semi-orthogonal `U`. -/
theorem woodbury_inv_mul_cov {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) {σ : ℝ} (hσ : σ ≠ 0)
    (hlam : ∀ k, lam k + σ ^ 2 ≠ 0) :
    ((1 / σ ^ 2) • ((1 : Matrix ι ι ℝ) -
        U * Matrix.diagonal (woodburyEigenFilter lam σ) * Uᵀ)) *
      ((σ ^ 2) • (1 : Matrix ι ι ℝ) + S) = 1 := by
  rw [← woodbury_cov_inv hS hσ hlam]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (Matrix.det_ne_zero_of_right_inverse (woodbury_cov_mul_inv hS hσ hlam)))

/-- Equivalence of the exact Gaussian score `((σ ^ 2) • I + S)⁻¹ (μ - x)` and the
Woodbury-factored Gaussian score (Eq. 3 / Eq. 311). -/
theorem gaussianScore_eq_woodburyGaussianScore
    {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) {σ : ℝ} (hσ : σ ≠ 0)
    (hlam : ∀ k, lam k + σ ^ 2 ≠ 0) (μ x : EuclideanSpace ℝ ι) :
    gaussianScore μ S σ x = woodburyGaussianScore μ U lam σ x := by
  rw [gaussianScore_apply, woodburyGaussianScore_apply, woodbury_cov_inv hS hσ hlam]

/-- Decomposition of the Gaussian score into the isotropic score `(μ - x) / σ ^ 2` minus
the principal-subspace covariance correction (Eq. 312). -/
theorem gaussianScore_eq_isotropic_sub
    {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) {σ : ℝ} (hσ : σ ≠ 0)
    (hlam : ∀ k, lam k + σ ^ 2 ≠ 0) (μ x : EuclideanSpace ℝ ι) :
    gaussianScore μ S σ x = isotropicScore μ σ x -
      (1 / σ ^ 2) • (U * Matrix.diagonal (woodburyEigenFilter lam σ) * Uᵀ).toEuclideanLin
        (μ - x) := by
  rw [gaussianScore_eq_woodburyGaussianScore hS hσ hlam, woodburyGaussianScore_apply,
    isotropicScore_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one_sub_mul, smul_sub]

end WoodburyScore

section LogDensityGradient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The gradient with respect to `x` of `log N(x; μ, σ ^ 2 I + S)` equals
`gaussianScore μ S σ x = (σ ^ 2 I + S)⁻¹ (μ - x)`. -/
theorem gradient_log_multivariateGaussianPDFReal_cov_add_smul
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} {σ : ℝ}
    (hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ) + S).PosDef) (x : EuclideanSpace ℝ ι) :
    gradient (fun y ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
      μ ((σ ^ 2) • (1 : Matrix ι ι ℝ) + S) y)) x = gaussianScore μ S σ x := by
  set covMat : Matrix ι ι ℝ :=
    (σ ^ 2) • (1 : Matrix ι ι ℝ) + S
  set c : ℝ :=
    (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * covMat.det ^ (-(1 : ℝ) / 2)
  have hdet : 0 < covMat.det := hS.det_pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hfun : (fun y ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ covMat y)) =
      fun y ↦ Real.log c +
        (-((1 / 2 : ℝ) * ⟪y - μ, covMat⁻¹.toEuclideanLin (y - μ)⟫)) := by
    funext y
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  rw [hfun]
  have hdiff : DifferentiableAt ℝ
      (fun y ↦ (1 / 2 : ℝ) * ⟪y - μ, covMat⁻¹.toEuclideanLin (y - μ)⟫) x := by
    let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) covMat⁻¹
    have hq : (fun y ↦ (1 / 2 : ℝ) * ⟪y - μ, covMat⁻¹.toEuclideanLin (y - μ)⟫) =
        fun y ↦ (1 / 2 : ℝ) * ⟪y - μ, T y - T μ⟫ := by
      funext y; rw [← map_sub T y μ]; simp [T]
    rw [hq]
    exact (((differentiableAt_id.sub (differentiableAt_const μ)).inner ℝ
      (T.differentiableAt.sub (differentiableAt_const (T μ)))).const_mul (1 / 2 : ℝ))
  have hgrad_quad :
      gradient (fun y ↦ (1 / 2 : ℝ) * ⟪y - μ, covMat⁻¹.toEuclideanLin (y - μ)⟫) x =
        covMat⁻¹.toEuclideanLin (x - μ) := by
    rw [ProbabilityTheory.gradient_half_inner_sub_toEuclideanLin]
    have hinv_symm : covMat⁻¹ᵀ = covMat⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, (Matrix.isHermitian_iff_isSymm.mp hS.1).eq]
    rw [hinv_symm, ← two_smul ℝ covMat⁻¹, smul_smul]
    norm_num
  have hgrad_fderiv : HasFDerivAt
      (fun y ↦ Real.log c + (-((1 / 2 : ℝ) * ⟪y - μ, covMat⁻¹.toEuclideanLin (y - μ)⟫)))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (-(covMat⁻¹.toEuclideanLin (x - μ)))) x := by
    have hg : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ⟪y - μ, covMat⁻¹.toEuclideanLin (y - μ)⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (covMat⁻¹.toEuclideanLin (x - μ))) x :=
      hgrad_quad ▸ hdiff.hasGradientAt
    simpa [map_neg] using (hg.neg.const_add (Real.log c))
  rw [hgrad_fderiv.hasGradientAt.gradient, gaussianScore_apply, ← map_neg, neg_sub]
  simp [covMat]

end LogDensityGradient

section OrthogonalDecomp

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Orthogonal decomposition of `x - μ` into its off-manifold projection `(I - U Uᵀ)(x - μ)`
and its principal-axis expansion `∑ k, c_k u_k`, with `Uᵀ (x - μ)⊥ = 0`. -/
theorem orthogonal_decomp_of_isSemiOrthogonal
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (μ x : EuclideanSpace ℝ ι) :
    x - μ = offManifoldProj U μ x +
      ∑ k : κ, eigenModeCoeff U μ x k • eigenColumn U k ∧
    Uᵀ.mulVec (offManifoldProj U μ x).ofLp = 0 := by
  refine ⟨?_, ?_⟩
  · have h_eq : (U * Uᵀ).toEuclideanLin (x - μ) =
        ∑ k : κ, eigenModeCoeff U μ x k • eigenColumn U k := by
      ext i
      change ((U * Uᵀ).mulVec (x - μ).ofLp) i =
        (∑ k : κ, eigenModeCoeff U μ x k • eigenColumn U k) i
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        eigenModeCoeff_apply, eigenColumn_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [offManifoldProj_def, toEuclideanLin_one_sub_mul, h_eq, sub_add_cancel]
  · ext k
    rw [offManifoldProj_def, toEuclideanLin_one_sub_mul]
    have hUU : Uᵀ * U = 1 := isSemiOrthogonal_iff.mp hU
    have h_ofLp : ((x - μ) - (U * Uᵀ).toEuclideanLin (x - μ)).ofLp =
        ((1 : Matrix ι ι ℝ) - U * Uᵀ).mulVec (x - μ).ofLp := by
      ext i
      change (x - μ).ofLp i - ((U * Uᵀ).mulVec (x - μ).ofLp) i =
        (((1 : Matrix ι ι ℝ) - U * Uᵀ).mulVec (x - μ).ofLp) i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rw [h_ofLp, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUU,
      Matrix.one_mul, sub_self, Matrix.zero_mulVec, Pi.zero_apply]

private lemma eigenModeCoeff_offManifoldProj
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (μ x : EuclideanSpace ℝ ι) (k : κ) :
    (Uᵀ.mulVec (offManifoldProj U μ x).ofLp) k = 0 := by
  rw [(orthogonal_decomp_of_isSemiOrthogonal hU μ x).2, Pi.zero_apply]

omit [DecidableEq ι] [Fintype κ] in
private lemma transpose_mulVec_eigenColumn
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (j k : κ) :
    (Uᵀ.mulVec (eigenColumn U j).ofLp) k = if k = j then 1 else 0 := by
  have hUU : Uᵀ * U = 1 := isSemiOrthogonal_iff.mp hU
  have h_entry : (Uᵀ * U) k j = (1 : Matrix κ κ ℝ) k j := congrFun (congrFun hUU k) j
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    eigenColumn_apply, Matrix.one_apply] using h_entry

private lemma gaussianScore_eq_decomp
    {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) {σ : ℝ} (hσ : σ ≠ 0)
    (hlam : ∀ k, lam k + σ ^ 2 ≠ 0) (μ x : EuclideanSpace ℝ ι) :
    gaussianScore μ S σ x =
      -(1 / σ ^ 2) • offManifoldProj U μ x -
        ∑ k : κ, (eigenModeCoeff U μ x k / (lam k + σ ^ 2)) • eigenColumn U k := by
  have hU : IsSemiOrthogonal U := (isCompactEigendecomp_iff.mp hS).1
  rw [gaussianScore_eq_isotropic_sub hS hσ hlam, isotropicScore_apply,
    mul_diagonal_mul_transpose_toEuclideanLin]
  have h_coeff : ∀ k : κ, (Uᵀ.mulVec (μ - x).ofLp) k = -eigenModeCoeff U μ x k := fun k ↦ by
    rw [eigenModeCoeff_apply, show (μ - x).ofLp = -(x - μ).ofLp from by ext i; simp,
      Matrix.mulVec_neg, Pi.neg_apply]
  simp_rw [h_coeff]
  have h_decomp : μ - x = -(offManifoldProj U μ x +
      ∑ k : κ, eigenModeCoeff U μ x k • eigenColumn U k) := by
    rw [← (orthogonal_decomp_of_isSemiOrthogonal hU μ x).1, neg_sub]
  rw [h_decomp, smul_neg, smul_add, neg_add, neg_smul, sub_eq_add_neg, add_assoc]
  have h1 : -(∑ x_1 : κ, (1 / σ ^ 2) • (eigenModeCoeff U μ x x_1 • eigenColumn U x_1)) =
      ∑ x_1 : κ, -((1 / σ ^ 2) • (eigenModeCoeff U μ x x_1 • eigenColumn U x_1)) :=
    (@Finset.sum_neg_distrib _ _ _ _ _).symm
  have h2 : -(∑ x_1 : κ,
        (1 / σ ^ 2) • ((woodburyEigenFilter lam σ x_1 * -eigenModeCoeff U μ x x_1) •
          eigenColumn U x_1)) =
      ∑ x_1 : κ, -((1 / σ ^ 2) •
        ((woodburyEigenFilter lam σ x_1 * -eigenModeCoeff U μ x x_1) • eigenColumn U x_1)) :=
    (@Finset.sum_neg_distrib _ _ _ _ _).symm
  have h3 : -(∑ k : κ, (eigenModeCoeff U μ x k / (lam k + σ ^ 2)) • eigenColumn U k) =
      ∑ k : κ, -((eigenModeCoeff U μ x k / (lam k + σ ^ 2)) • eigenColumn U k) :=
    (@Finset.sum_neg_distrib _ _ _ _ _).symm
  rw [sub_eq_add_neg, Finset.smul_sum, Finset.smul_sum, h1, h2, h3, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul, ← neg_smul, ← neg_smul, ← add_smul, ← neg_smul]
  congr 1
  have hk := hlam k
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  simp only [woodburyEigenFilter_apply]
  field_simp [hk, hσ2]
  ring

end OrthogonalDecomp

section EDMTrajectory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- At `t = T`, the closed-form EDM trajectory evaluates to the initial state `xT`. -/
theorem edmGaussianTrajectory_self
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) {lam : κ → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    {σ : ℝ → ℝ} {T : ℝ} (hσT : 0 < σ T)
    (μ xT : EuclideanSpace ℝ ι) :
    edmGaussianTrajectory μ U lam σ T xT T = xT := by
  rw [edmGaussianTrajectory_apply, div_self hσT.ne', one_smul]
  have hpsi : ∀ k : κ, edmPsi (σ T) (σ T) (lam k) = 1 := fun k ↦ by
    have hpos : 0 < σ T ^ 2 + lam k := add_pos_of_pos_of_nonneg (sq_pos_of_pos hσT) (hlam k)
    rw [edmPsi_def, div_self hpos.ne', Real.sqrt_one]
  simp_rw [hpsi, one_mul]
  rw [add_assoc, ← (orthogonal_decomp_of_isSemiOrthogonal hU μ xT).1, add_sub_cancel]

private lemma hasDerivAt_edmPsi_comp
    {σ : ℝ → ℝ} {σ' t T lam : ℝ}
    (hσ : HasDerivAt σ σ' t) (hσt : 0 < σ t) (hσT : 0 < σ T) (hlam : 0 ≤ lam) :
    HasDerivAt (fun s ↦ edmPsi (σ s) (σ T) lam)
      (((σ' * σ t) / (lam + σ t ^ 2)) * edmPsi (σ t) (σ T) lam) t := by
  have hnum_pos : 0 < σ t ^ 2 + lam := add_pos_of_pos_of_nonneg (sq_pos_of_pos hσt) hlam
  have hden_pos : 0 < σ T ^ 2 + lam := add_pos_of_pos_of_nonneg (sq_pos_of_pos hσT) hlam
  have hu_pos : 0 < (σ t ^ 2 + lam) / (σ T ^ 2 + lam) := div_pos hnum_pos hden_pos
  have hu_deriv : HasDerivAt (fun s ↦ (σ s * σ s + lam) / (σ T ^ 2 + lam))
      ((σ' * σ t + σ t * σ') / (σ T ^ 2 + lam)) t :=
    ((hσ.mul hσ).add_const lam).div_const (σ T ^ 2 + lam)
  have hsqrt := hu_deriv.sqrt (by simpa [sq] using hu_pos.ne')
  have hfn : (fun s ↦ edmPsi (σ s) (σ T) lam) =
      fun s ↦ Real.sqrt ((σ s * σ s + lam) / (σ T ^ 2 + lam)) := by
    funext s; rw [edmPsi_def, sq]
  rw [hfn]
  refine hsqrt.congr_deriv ?_
  simp only [← sq]
  rw [edmPsi_def, Real.sqrt_div hnum_pos.le]
  have hsq2 : Real.sqrt (σ t ^ 2 + lam) ^ 2 = σ t ^ 2 + lam := Real.sq_sqrt hnum_pos.le
  have hsqT : Real.sqrt (σ T ^ 2 + lam) ^ 2 = σ T ^ 2 + lam := Real.sq_sqrt hden_pos.le
  have hsqrt_ne : Real.sqrt (σ t ^ 2 + lam) ≠ 0 := (Real.sqrt_pos.mpr hnum_pos).ne'
  have hsqrtT_ne : Real.sqrt (σ T ^ 2 + lam) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
  have hlamt_ne : lam + σ t ^ 2 ≠ 0 := by linarith
  field_simp [hden_pos.ne', hsqrt_ne, hsqrtT_ne, hlamt_ne]
  rw [hsq2, hsqT]
  ring

private lemma eigenModeCoeff_edmGaussianTrajectory
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (lam : κ → ℝ)
    (σ : ℝ → ℝ) (T : ℝ) (μ xT : EuclideanSpace ℝ ι) (t : ℝ) (k : κ) :
    eigenModeCoeff U μ (edmGaussianTrajectory μ U lam σ T xT t) k =
      edmPsi (σ t) (σ T) (lam k) * eigenModeCoeff U μ xT k := by
  rw [eigenModeCoeff_apply, edmGaussianTrajectory_apply, add_assoc, add_sub_cancel_left]
  have h_ofLp : ((σ t / σ T) • offManifoldProj U μ xT +
      ∑ j : κ, (edmPsi (σ t) (σ T) (lam j) * eigenModeCoeff U μ xT j) • eigenColumn U j).ofLp =
      (σ t / σ T) • (offManifoldProj U μ xT).ofLp +
        ∑ j : κ, (edmPsi (σ t) (σ T) (lam j) * eigenModeCoeff U μ xT j) •
          (eigenColumn U j).ofLp := by
    ext i; simp
  rw [h_ofLp, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply,
    eigenModeCoeff_offManifoldProj hU, smul_eq_mul, mul_zero, zero_add]
  have h_sum : (Uᵀ.mulVec (∑ j : κ,
      (edmPsi (σ t) (σ T) (lam j) * eigenModeCoeff U μ xT j) • (eigenColumn U j).ofLp)) k =
      ∑ j : κ, (edmPsi (σ t) (σ T) (lam j) * eigenModeCoeff U μ xT j) *
        (Uᵀ.mulVec (eigenColumn U j).ofLp) k := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h_sum]
  simp_rw [transpose_mulVec_eigenColumn hU, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  simp

private lemma offManifoldProj_edmGaussianTrajectory
    {U : Matrix ι κ ℝ} (hU : IsSemiOrthogonal U) (lam : κ → ℝ)
    (σ : ℝ → ℝ) (T : ℝ) (μ xT : EuclideanSpace ℝ ι) (t : ℝ) :
    offManifoldProj U μ (edmGaussianTrajectory μ U lam σ T xT t) =
      (σ t / σ T) • offManifoldProj U μ xT := by
  have h1 := (orthogonal_decomp_of_isSemiOrthogonal hU μ
    (edmGaussianTrajectory μ U lam σ T xT t)).1
  simp_rw [eigenModeCoeff_edmGaussianTrajectory hU] at h1
  conv_lhs at h1 => rw [edmGaussianTrajectory_apply, add_assoc, add_sub_cancel_left]
  exact add_right_cancel h1.symm

/-- `edmGaussianTrajectory` solves the EDM probability flow ODE
`dx/dt = -(σ'(t) * σ(t)) • gaussianScore μ S (σ(t)) x(t)` (Eq. 1 & Eq. 4, Appendix A.1). -/
theorem hasDerivAt_edmGaussianTrajectory
    {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) (hlam : ∀ k, 0 ≤ lam k)
    {σ : ℝ → ℝ} {σ' t T : ℝ}
    (hσ : HasDerivAt σ σ' t) (hσt : 0 < σ t) (hσT : 0 < σ T)
    (μ xT : EuclideanSpace ℝ ι) :
    HasDerivAt (edmGaussianTrajectory μ U lam σ T xT)
      (-(σ' * σ t) • gaussianScore μ S (σ t) (edmGaussianTrajectory μ U lam σ T xT t)) t := by
  have hU : IsSemiOrthogonal U := (isCompactEigendecomp_iff.mp hS).1
  have hlamt : ∀ k, lam k + σ t ^ 2 ≠ 0 := fun k ↦
    (add_pos_of_nonneg_of_pos (hlam k) (sq_pos_of_pos hσt)).ne'
  have h_off : HasDerivAt (fun s ↦ μ + (σ s / σ T) • offManifoldProj U μ xT)
      ((σ' / σ T) • offManifoldProj U μ xT) t :=
    ((hσ.div_const (σ T)).smul_const (offManifoldProj U μ xT)).const_add μ
  have h_mode : ∀ k : κ, HasDerivAt
      (fun s ↦ (edmPsi (σ s) (σ T) (lam k) * eigenModeCoeff U μ xT k) • eigenColumn U k)
      ((((σ' * σ t) / (lam k + σ t ^ 2)) *
        (edmPsi (σ t) (σ T) (lam k) * eigenModeCoeff U μ xT k)) • eigenColumn U k) t := fun k ↦ by
    have hm := ((hasDerivAt_edmPsi_comp hσ hσt hσT (hlam k)).mul_const
      (eigenModeCoeff U μ xT k)).smul_const (eigenColumn U k)
    refine hm.congr_deriv ?_
    congr 1; ring
  have h_sum : HasDerivAt
      (fun s ↦ ∑ k : κ, (edmPsi (σ s) (σ T) (lam k) * eigenModeCoeff U μ xT k) •
        eigenColumn U k)
      (∑ k : κ, (((σ' * σ t) / (lam k + σ t ^ 2)) *
        (edmPsi (σ t) (σ T) (lam k) * eigenModeCoeff U μ xT k)) • eigenColumn U k) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ h_mode k
  rw [gaussianScore_eq_decomp hS hσt.ne' hlamt, offManifoldProj_edmGaussianTrajectory hU]
  simp_rw [eigenModeCoeff_edmGaussianTrajectory hU]
  have h_traj : (edmGaussianTrajectory μ U lam σ T xT) =
      fun s ↦ (μ + (σ s / σ T) • offManifoldProj U μ xT) +
        ∑ k : κ, (edmPsi (σ s) (σ T) (lam k) * eigenModeCoeff U μ xT k) • eigenColumn U k := by
    funext s; rw [edmGaussianTrajectory_apply]
  rw [h_traj]
  refine (h_off.add h_sum).congr_deriv ?_
  have h_off_rhs :
      -(σ' * σ t) • (-(1 / σ t ^ 2) • ((σ t / σ T) • offManifoldProj U μ xT)) =
        (σ' / σ T) • offManifoldProj U μ xT := by
    rw [neg_smul, neg_smul, smul_neg, neg_neg, smul_smul, smul_smul]
    congr 1
    field_simp [hσt.ne', hσT.ne']
  rw [smul_sub, h_off_rhs, neg_smul, sub_neg_eq_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]
  congr 1
  ring

private lemma eq_of_hasDerivAt_zero_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b T t : ℝ} (hT : T ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f 0 s) : f t = f T := by
  by_cases hab : a = b
  · subst hab
    have h1 : t = a := le_antisymm ht.2 ht.1
    have h2 : T = a := le_antisymm hT.2 hT.1
    rw [h1, h2]
  · have hlt : a < b := lt_of_le_of_ne (hT.1.trans hT.2) hab
    have huniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hlt
    refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht hT
    rw [(hf s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin (huniq s hs)]
    simp

/-- Uniqueness of solutions to the EDM probability flow ODE on a compact interval `[a, b]`
containing `T`: any trajectory `x` with `x T = xT` solving
`HasDerivAt x (-(deriv σ t * σ t) • gaussianScore μ S (σ t) (x t)) t` on `[a, b]` coincides
with `edmGaussianTrajectory μ U lam σ T xT` on `[a, b]`. -/
theorem edmGaussianTrajectory_unique
    {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) (hlam : ∀ k, 0 ≤ lam k)
    {σ : ℝ → ℝ} {a b T : ℝ} (hT : T ∈ Set.Icc a b)
    (hσ_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ σ t)
    (hσ_pos : ∀ t ∈ Set.Icc a b, 0 < σ t)
    {μ xT : EuclideanSpace ℝ ι} {x : ℝ → EuclideanSpace ℝ ι}
    (hxT : x T = xT)
    (hx_ode : ∀ t ∈ Set.Icc a b,
      HasDerivAt x (-(deriv σ t * σ t) • gaussianScore μ S (σ t) (x t)) t) :
    ∀ t ∈ Set.Icc a b, x t = edmGaussianTrajectory μ U lam σ T xT t := by
  have hU : IsSemiOrthogonal U := (isCompactEigendecomp_iff.mp hS).1
  let y : ℝ → EuclideanSpace ℝ ι := edmGaussianTrajectory μ U lam σ T xT
  let z : ℝ → EuclideanSpace ℝ ι := fun t ↦ x t - y t
  have hzT : z T = 0 := by
    dsimp [z, y]
    rw [hxT, edmGaussianTrajectory_self hU hlam (hσ_pos T hT) μ xT, sub_self]
  have hz_ode : ∀ t ∈ Set.Icc a b,
      HasDerivAt z ((deriv σ t * σ t) •
        (((σ t ^ 2) • (1 : Matrix ι ι ℝ) + S)⁻¹.toEuclideanLin (z t))) t := fun t ht ↦ by
    have hy_ode := hasDerivAt_edmGaussianTrajectory hS hlam (hσ_diff t ht).hasDerivAt
      (hσ_pos t ht) (hσ_pos T hT) μ xT
    refine ((hx_ode t ht).sub hy_ode).congr_deriv ?_
    rw [gaussianScore_apply, gaussianScore_apply, ← smul_sub, ← map_sub,
      sub_sub_sub_cancel_left, ← neg_sub (x t) (y t), map_neg, smul_neg, neg_smul, neg_neg]
  -- Off-manifold projection `z_perp t = offManifoldProj U 0 (z t)` vanishes on `[a, b]`
  let Pperp : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 : Matrix ι ι ℝ) - U * Uᵀ)
  have hz_perp_ode : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ Pperp (z s)) ((deriv σ t / σ t) • Pperp (z t)) t := fun t ht ↦ by
    have hcomp := Pperp.hasFDerivAt.comp_hasDerivAt t (hz_ode t ht)
    refine hcomp.congr_deriv ?_
    have hσt : σ t ≠ 0 := (hσ_pos t ht).ne'
    have hlamt : ∀ k, lam k + σ t ^ 2 ≠ 0 := fun k ↦
      (add_pos_of_nonneg_of_pos (hlam k) (sq_pos_of_pos (hσ_pos t ht))).ne'
    have hUU : Uᵀ * U = 1 := isSemiOrthogonal_iff.mp hU
    have hmat : ((1 : Matrix ι ι ℝ) - U * Uᵀ) *
        ((1 / σ t ^ 2) • ((1 : Matrix ι ι ℝ) -
          U * Matrix.diagonal (woodburyEigenFilter lam (σ t)) * Uᵀ)) =
        (1 / σ t ^ 2) • ((1 : Matrix ι ι ℝ) - U * Uᵀ) := by
      have hzero : ((1 : Matrix ι ι ℝ) - U * Uᵀ) * U = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one, sub_self]
      calc ((1 : Matrix ι ι ℝ) - U * Uᵀ) *
            ((1 / σ t ^ 2) • ((1 : Matrix ι ι ℝ) -
              U * Matrix.diagonal (woodburyEigenFilter lam (σ t)) * Uᵀ))
          = (1 / σ t ^ 2) • (((1 : Matrix ι ι ℝ) - U * Uᵀ) *
              ((1 : Matrix ι ι ℝ) -
                U * Matrix.diagonal (woodburyEigenFilter lam (σ t)) * Uᵀ)) :=
              Matrix.mul_smul _ _ _
        _ = (1 / σ t ^ 2) • (((1 : Matrix ι ι ℝ) - U * Uᵀ) -
              (((1 : Matrix ι ι ℝ) - U * Uᵀ) * U) *
                Matrix.diagonal (woodburyEigenFilter lam (σ t)) * Uᵀ) := by
              rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = (1 / σ t ^ 2) • ((1 : Matrix ι ι ℝ) - U * Uᵀ) := by
              rw [hzero, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    simp only [map_smul, Pperp, Matrix.toEuclideanCLM_apply]
    rw [woodbury_cov_inv hS hσt hlamt]
    have h_assoc : ((1 : Matrix ι ι ℝ) - U * Uᵀ).toEuclideanLin
        (((1 / σ t ^ 2) • ((1 : Matrix ι ι ℝ) -
          U * Matrix.diagonal (woodburyEigenFilter lam (σ t)) * Uᵀ)).toEuclideanLin (z t)) =
        (((1 : Matrix ι ι ℝ) - U * Uᵀ) *
          ((1 / σ t ^ 2) • ((1 : Matrix ι ι ℝ) -
            U * Matrix.diagonal (woodburyEigenFilter lam (σ t)) * Uᵀ))).toEuclideanLin (z t) := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
    rw [h_assoc, hmat, map_smul, LinearMap.smul_apply, smul_smul]
    congr 1
    field_simp [hσt]
  have hw_perp : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ (1 / σ s) • Pperp (z s)) 0 t := fun t ht ↦ by
    have hσt : σ t ≠ 0 := (hσ_pos t ht).ne'
    have hinv : HasDerivAt (fun s ↦ (σ s)⁻¹) (-deriv σ t / (σ t) ^ 2) t :=
      (hσ_diff t ht).hasDerivAt.inv hσt
    have h1 : (fun s ↦ (1 / σ s) • Pperp (z s)) = fun s ↦ (σ s)⁻¹ • Pperp (z s) := by
      funext s; rw [one_div]
    rw [h1]
    refine (hinv.smul (hz_perp_ode t ht)).congr_deriv ?_
    rw [smul_smul, ← add_smul]
    convert zero_smul ℝ (Pperp (z t))
    field_simp [hσt]
    ring
  have hz_perp_zero : ∀ t ∈ Set.Icc a b, Pperp (z t) = 0 := fun t ht ↦ by
    have heq := eq_of_hasDerivAt_zero_on_Icc hT ht hw_perp
    rw [hzT, map_zero, smul_zero] at heq
    have hσt : (1 / σ t) ≠ 0 := one_div_ne_zero (hσ_pos t ht).ne'
    exact (smul_eq_zero.mp heq).resolve_left hσt
  -- Each principal-axis coordinate `c_k t = eigenModeCoeff U 0 (z t) k` vanishes on `[a, b]`
  have hz_mode_zero : ∀ (k : κ) (t : ℝ), t ∈ Set.Icc a b → eigenModeCoeff U 0 (z t) k = 0 := by
    intro k
    let ψk : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
      ({ toFun := fun v : EuclideanSpace ℝ ι ↦ (Uᵀ.mulVec v.ofLp) k
         map_add' := fun u v ↦ by simp [Matrix.mulVec_add]
         map_smul' := fun r v ↦ by simp [Matrix.mulVec_smul] } :
        EuclideanSpace ℝ ι →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hψk_apply : ∀ v : EuclideanSpace ℝ ι, ψk v = eigenModeCoeff U 0 v k := fun v ↦ by
      simp [ψk, eigenModeCoeff_apply, sub_zero]
    have hck_ode : ∀ t ∈ Set.Icc a b,
        HasDerivAt (fun s ↦ eigenModeCoeff U 0 (z s) k)
          ((deriv σ t * σ t / (lam k + σ t ^ 2)) * eigenModeCoeff U 0 (z t) k) t := fun t ht ↦ by
      have hfn : (fun s ↦ eigenModeCoeff U 0 (z s) k) = ψk ∘ z := by
        ext s; exact (hψk_apply (z s)).symm
      rw [hfn]
      refine (ψk.hasFDerivAt.comp_hasDerivAt t (hz_ode t ht)).congr_deriv ?_
      have hσt : σ t ≠ 0 := (hσ_pos t ht).ne'
      have hlamt : ∀ j, lam j + σ t ^ 2 ≠ 0 := fun j ↦
        (add_pos_of_nonneg_of_pos (hlam j) (sq_pos_of_pos (hσ_pos t ht))).ne'
      have hUU : Uᵀ * U = 1 := isSemiOrthogonal_iff.mp hU
      rw [map_smul ψk, smul_eq_mul, hψk_apply, eigenModeCoeff_apply, sub_zero,
        woodbury_cov_inv hS hσt hlamt]
      have h_row : (Uᵀ.mulVec
          (((1 / σ t ^ 2) • ((1 : Matrix ι ι ℝ) -
            U * Matrix.diagonal (woodburyEigenFilter lam (σ t)) * Uᵀ)).toEuclideanLin
            (z t)).ofLp) k =
          (1 / (lam k + σ t ^ 2)) * (Uᵀ.mulVec (z t).ofLp) k := by
        have h_ofLp :
            (((1 / σ t ^ 2) • ((1 : Matrix ι ι ℝ) -
              U * Matrix.diagonal (woodburyEigenFilter lam (σ t)) * Uᵀ)).toEuclideanLin
              (z t)).ofLp =
            ((1 / σ t ^ 2) • ((1 : Matrix ι ι ℝ) -
              U * Matrix.diagonal (woodburyEigenFilter lam (σ t)) * Uᵀ)).mulVec (z t).ofLp := by
          ext i
          simp [Matrix.toEuclideanLin, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.mul_assoc]
        rw [h_ofLp, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.smul_mulVec, Pi.smul_apply,
          smul_eq_mul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hUU, Matrix.one_mul, Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_diagonal]
        simp only [woodburyEigenFilter_apply]
        have hk := hlamt k
        field_simp [hk, hσt]
        ring
      rw [h_row]
      simp only [eigenModeCoeff_apply, sub_zero]
      ring
    have hwk : ∀ t ∈ Set.Icc a b,
        HasDerivAt (fun s ↦ eigenModeCoeff U 0 (z s) k / Real.sqrt (lam k + σ s ^ 2)) 0 t :=
      fun t ht ↦ by
        have hpos : 0 < lam k + σ t ^ 2 :=
          add_pos_of_nonneg_of_pos (hlam k) (sq_pos_of_pos (hσ_pos t ht))
        have hden : HasDerivAt (fun s ↦ Real.sqrt (lam k + σ s * σ s))
            ((deriv σ t * σ t + σ t * deriv σ t) /
              (2 * Real.sqrt (lam k + σ t * σ t))) t :=
          ((((hσ_diff t ht).hasDerivAt.mul (hσ_diff t ht).hasDerivAt).const_add (lam k)).sqrt
            (by simpa [sq] using hpos.ne'))
        have hden' : HasDerivAt (fun s ↦ Real.sqrt (lam k + σ s ^ 2))
            ((deriv σ t * σ t + σ t * deriv σ t) /
              (2 * Real.sqrt (lam k + σ t ^ 2))) t := by
          simpa [sq] using hden
        refine ((hck_ode t ht).div hden' (Real.sqrt_pos.mpr hpos).ne').congr_deriv ?_
        have hsq2 : Real.sqrt (lam k + σ t ^ 2) ^ 2 = lam k + σ t ^ 2 :=
          Real.sq_sqrt hpos.le
        have hsqrt_ne : Real.sqrt (lam k + σ t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hk : lam k + σ t ^ 2 ≠ 0 := hpos.ne'
        field_simp [hsqrt_ne, hk]
        rw [hsq2]
        ring
    intro t ht
    have heq := eq_of_hasDerivAt_zero_on_Icc hT ht hwk
    have h0 : eigenModeCoeff U 0 0 k = 0 := by simp [eigenModeCoeff_apply]
    rw [hzT, h0, zero_div] at heq
    have hpos : 0 < lam k + σ t ^ 2 :=
      add_pos_of_nonneg_of_pos (hlam k) (sq_pos_of_pos (hσ_pos t ht))
    exact (div_eq_zero_iff.mp heq).resolve_right (Real.sqrt_pos.mpr hpos).ne'
  intro t ht
  have hz_decomp := (orthogonal_decomp_of_isSemiOrthogonal hU 0 (z t)).1
  rw [sub_zero, offManifoldProj_def, sub_zero] at hz_decomp
  have hp : ((1 : Matrix ι ι ℝ) - U * Uᵀ).toEuclideanLin (z t) = Pperp (z t) := rfl
  rw [hp, hz_perp_zero t ht, zero_add] at hz_decomp
  simp_rw [hz_mode_zero _ t ht, zero_smul, Finset.sum_const_zero] at hz_decomp
  exact sub_eq_zero.mp hz_decomp

/-- Ideal EDM denoiser `D(x, σ) = x + σ ^ 2 • gaussianScore μ S σ x` equals
`μ + ∑ k, (λ_k / (λ_k + σ ^ 2)) c_k u_k` (Eq. 600). -/
theorem idealDenoiser_gaussianScore_eq
    {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) {σ : ℝ} (hσ : σ ≠ 0)
    (hlam : ∀ k, lam k + σ ^ 2 ≠ 0) (μ x : EuclideanSpace ℝ ι) :
    idealDenoiser (fun y r ↦ gaussianScore μ S r y) σ x =
      μ + ∑ k : κ, (woodburyEigenFilter lam σ k * eigenModeCoeff U μ x k) •
        eigenColumn U k := by
  have hU : IsSemiOrthogonal U := (isCompactEigendecomp_iff.mp hS).1
  rw [idealDenoiser_apply, gaussianScore_eq_decomp hS hσ hlam]
  have hx : x = μ + (offManifoldProj U μ x +
      ∑ k : κ, eigenModeCoeff U μ x k • eigenColumn U k) := by
    rw [← (orthogonal_decomp_of_isSemiOrthogonal hU μ x).1, add_sub_cancel]
  conv_lhs => arg 1; rw [hx]
  have h_off : σ ^ 2 • (-(1 / σ ^ 2) • offManifoldProj U μ x) = -(offManifoldProj U μ x) := by
    rw [neg_smul, smul_neg, smul_smul, mul_one_div_cancel (pow_ne_zero 2 hσ), one_smul]
  rw [add_assoc, smul_sub, h_off, Finset.smul_sum, sub_eq_add_neg, add_add_add_comm,
    add_neg_cancel, zero_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, ← sub_eq_add_neg, ← sub_smul]
  congr 1
  have hk := hlam k
  simp only [woodburyEigenFilter_apply]
  field_simp [hk]
  ring

/-- Closed-form ideal denoiser trajectory `D(x_t, σ_t)` along the EDM probability flow ODE
(Eq. 5 / Eq. 612). -/
theorem idealDenoiser_edmGaussianTrajectory_eq
    {S : Matrix ι ι ℝ} {U : Matrix ι κ ℝ} {lam : κ → ℝ}
    (hS : IsCompactEigendecomp S U lam) (hlam : ∀ k, 0 ≤ lam k)
    {σ : ℝ → ℝ} {t T : ℝ} (hσt : 0 < σ t) (hσT : 0 < σ T)
    (μ xT : EuclideanSpace ℝ ι) :
    idealDenoiser (fun y r ↦ gaussianScore μ S r y) (σ t)
        (edmGaussianTrajectory μ U lam σ T xT t) =
      edmGaussianDenoiserTrajectory μ U lam σ T xT t := by
  have hU : IsSemiOrthogonal U := (isCompactEigendecomp_iff.mp hS).1
  have hlamt : ∀ k, lam k + σ t ^ 2 ≠ 0 := fun k ↦
    (add_pos_of_nonneg_of_pos (hlam k) (sq_pos_of_pos hσt)).ne'
  rw [idealDenoiser_gaussianScore_eq hS hσt.ne' hlamt, edmGaussianDenoiserTrajectory_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eigenModeCoeff_edmGaussianTrajectory hU, ← mul_assoc]
  congr 1
  have hat_pos : 0 < lam k + σ t ^ 2 :=
    add_pos_of_nonneg_of_pos (hlam k) (sq_pos_of_pos hσt)
  have haT_pos : 0 < lam k + σ T ^ 2 :=
    add_pos_of_nonneg_of_pos (hlam k) (sq_pos_of_pos hσT)
  rw [woodburyEigenFilter_apply, edmPsi_def, edmXi_def,
    show σ t ^ 2 + lam k = lam k + σ t ^ 2 from add_comm _ _,
    show σ T ^ 2 + lam k = lam k + σ T ^ 2 from add_comm _ _,
    Real.sqrt_div hat_pos.le, Real.sqrt_mul hat_pos.le]
  have hsq2 : Real.sqrt (lam k + σ t ^ 2) ^ 2 = lam k + σ t ^ 2 := Real.sq_sqrt hat_pos.le
  have hsqrt_t : Real.sqrt (lam k + σ t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hat_pos).ne'
  have hsqrt_T : Real.sqrt (lam k + σ T ^ 2) ≠ 0 := (Real.sqrt_pos.mpr haT_pos).ne'
  field_simp [hat_pos.ne', hsqrt_t, hsqrt_T]
  rw [hsq2]

end EDMTrajectory

end Papers.arxiv_2311_10892

end
