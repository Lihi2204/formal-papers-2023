module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Victor Galvão da Mata, Anders Hansson,
   Martin S. Andersen, "Direct System Identification of Dynamical Networks with Partial
   Measurements: a Maximum Likelihood Approach", arXiv:2311.00369 (v1),
   https://arxiv.org/abs/2311.00369, DOI: https://doi.org/10.23919/ECC64448.2024.10590797.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Nonsingular Gaussian Model and Maximum Likelihood Estimation

Formalization of the nonsingular linear-Gaussian observation model $\Phi x + \Gamma = e$,
its joint and observed-marginal Gaussian laws, the orthogonal complement projector
$\Pi = I - \Phi_m (\Phi_m^T \Phi_m)^{-1} \Phi_m^T$, Schur-complement determinant and covariance
factorizations, the additive discrepancy between the paper's negative log-likelihood objective and
the exact marginal negative log-likelihood, and the closed-form variable-projection minimization
over the noise variance parameter $\lambda^\star$, under standard Lean axioms.
-/

namespace Papers.arxiv_2311_00369

open scoped Real InnerProductSpace
open Matrix ProbabilityTheory TauCeti.Probability

noncomputable section

public section

/-! ### Joint Linear-Gaussian Model -/

/-- Joint mean $\mu = -\Phi^{-1}\Gamma$ of the latent-and-observed state vector $x$ solving
$\Phi x + \Gamma = e$ when $e$ has zero-mean Gaussian distribution. -/
@[expose] def jointMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℝ) (Γ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  -(Φ⁻¹.toEuclideanLin Γ)

/-- Definitional unfolding of `jointMean`. -/
theorem jointMean_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℝ) (Γ : EuclideanSpace ℝ ι) :
    jointMean Φ Γ = -(Φ⁻¹.toEuclideanLin Γ) := rfl

/-- Joint covariance $\Psi = \lambda (\Phi^T \Phi)^{-1}$ of $x$ solving $\Phi x + \Gamma = e$
when $e \sim \mathcal{N}(0, \lambda I)$. -/
@[expose] def jointCov {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix ι κ ℝ) (lam : ℝ) : Matrix κ κ ℝ :=
  lam • (Φᵀ * Φ)⁻¹

/-- Definitional unfolding of `jointCov`. -/
theorem jointCov_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix ι κ ℝ) (lam : ℝ) :
    jointCov Φ lam = lam • (Φᵀ * Φ)⁻¹ := rfl

/-- When $\Phi$ is invertible, the joint mean $\mu = -\Phi^{-1}\Gamma$ solves the noiseless
linear equation $\Phi \mu + \Gamma = 0$. -/
theorem toEuclideanLin_jointMean_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ} (hΦ : IsUnit Φ) (Γ : EuclideanSpace ℝ ι) :
    Φ.toEuclideanLin (jointMean Φ Γ) + Γ = 0 := by
  have hdet : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det Φ).mp hΦ
  rw [jointMean_def, map_neg, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
    Matrix.mul_nonsing_inv Φ hdet, Matrix.toLpLin_one, LinearMap.id_apply, neg_add_cancel]

/-- For invertible $\Phi$, the affine relation $\Phi x + \Gamma = e$ holds if and only if
$x = \Phi^{-1} e - \Phi^{-1} \Gamma$. -/
theorem toEuclideanLin_add_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ} (hΦ : IsUnit Φ) (Γ x e : EuclideanSpace ℝ ι) :
    Φ.toEuclideanLin x + Γ = e ↔ x = Φ⁻¹.toEuclideanLin e - Φ⁻¹.toEuclideanLin Γ := by
  have hdet : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det Φ).mp hΦ
  constructor
  · intro h
    have h1 := congrArg Φ⁻¹.toEuclideanLin h
    simp only [map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
      Matrix.nonsing_inv_mul Φ hdet, Matrix.toLpLin_one, LinearMap.id_apply] at h1
    exact eq_sub_of_add_eq h1
  · rintro rfl
    simp only [map_sub, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
      Matrix.mul_nonsing_inv Φ hdet, Matrix.toLpLin_one, LinearMap.id_apply, sub_add_cancel]

private lemma inv_mul_transpose_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ} (hΦ : IsUnit Φ) : Φ⁻¹ * Φ⁻¹ᵀ = (Φᵀ * Φ)⁻¹ := by
  have hdet : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det Φ).mp hΦ
  have hdetT : IsUnit Φᵀ.det := Matrix.isUnit_det_transpose Φ hdet
  have hgram : IsUnit (Φᵀ * Φ).det := by rw [Matrix.det_mul]; exact hdetT.mul hdet
  have hprod : (Φᵀ * Φ) * (Φ⁻¹ * Φ⁻¹ᵀ) = 1 := by
    calc (Φᵀ * Φ) * (Φ⁻¹ * Φ⁻¹ᵀ) = Φᵀ * (Φ * Φ⁻¹) * Φᵀ⁻¹ := by
          rw [Matrix.transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv Φ hdet, Matrix.mul_one, Matrix.mul_nonsing_inv Φᵀ hdetT]
  calc Φ⁻¹ * Φ⁻¹ᵀ = (Φᵀ * Φ)⁻¹ * (Φᵀ * Φ) * (Φ⁻¹ * Φ⁻¹ᵀ) := by
        rw [Matrix.nonsing_inv_mul (Φᵀ * Φ) hgram, Matrix.one_mul]
    _ = (Φᵀ * Φ)⁻¹ := by rw [Matrix.mul_assoc, hprod, Matrix.mul_one]

/-- Pushing forward the isotropic noise law $e \sim \mathcal{N}(0, \lambda I)$ along the inverse
affine map $e \mapsto \Phi^{-1} e - \Phi^{-1}\Gamma$ yields the joint Gaussian distribution
$\mathcal{N}(\mu, \Psi)$ with $\mu = -\Phi^{-1}\Gamma$ and $\Psi = \lambda(\Phi^T\Phi)^{-1}$. -/
theorem linear_gaussian_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ} (hΦ : IsUnit Φ) (Γ : EuclideanSpace ℝ ι) {lam : ℝ} (hlam : 0 ≤ lam) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) (lam • (1 : Matrix ι ι ℝ))).map
        (fun e => Φ⁻¹.toEuclideanLin e - Φ⁻¹.toEuclideanLin Γ) =
      multivariateGaussian (jointMean Φ Γ) (jointCov Φ lam) := by
  have hS : (lam • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hlam
  have hmap : (fun e : EuclideanSpace ℝ ι => Φ⁻¹.toEuclideanLin e - Φ⁻¹.toEuclideanLin Γ) =
      fun e => Φ⁻¹.toEuclideanLin e + jointMean Φ Γ := by
    funext e; rw [jointMean_def, sub_eq_add_neg]
  rw [hmap, map_affine_multivariateGaussian 0 hS Φ⁻¹ (jointMean Φ Γ)]
  have hmean : Φ⁻¹.toEuclideanLin 0 + jointMean Φ Γ = jointMean Φ Γ := by simp
  have hcov : Φ⁻¹ * (lam • (1 : Matrix ι ι ℝ)) * Φ⁻¹ᵀ = jointCov Φ lam := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, inv_mul_transpose_inv_of_isUnit hΦ,
      jointCov_def]
  rw [hmean, hcov]

private lemma gram_posDef_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ} (hΦ : IsUnit Φ) : (Φᵀ * Φ).PosDef := by
  simpa using Matrix.PosDef.conjTranspose_mul_self Φ (Matrix.mulVec_injective_iff_isUnit.mpr hΦ)

/-- When $\Phi$ is invertible and $\lambda > 0$, the Gram determinant $\det(\Phi^T\Phi)$ is
strictly positive and the joint covariance $\Psi = \lambda(\Phi^T\Phi)^{-1}$ is positive
definite. -/
theorem jointCov_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ} (hΦ : IsUnit Φ) {lam : ℝ} (hlam : 0 < lam) :
    0 < (Φᵀ * Φ).det ∧ (jointCov Φ lam).PosDef := by
  have hgram : (Φᵀ * Φ).PosDef := gram_posDef_of_isUnit hΦ
  exact ⟨hgram.det_pos, by rw [jointCov_def]; exact hgram.inv.smul hlam⟩

private lemma inner_transpose_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℝ) (u : EuclideanSpace ℝ κ)
    (v : EuclideanSpace ℝ ι) : ⟪u, Mᵀ.toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma inv_jointCov_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ} (hΦ : IsUnit Φ) {lam : ℝ} (hlam : 0 < lam) :
    (jointCov Φ lam)⁻¹ = lam⁻¹ • (Φᵀ * Φ) := by
  have hgram_det : IsUnit (Φᵀ * Φ).det :=
    (Matrix.isUnit_iff_isUnit_det (Φᵀ * Φ)).mp (gram_posDef_of_isUnit hΦ).isUnit
  have hcov_det : IsUnit (jointCov Φ lam).det :=
    (Matrix.isUnit_iff_isUnit_det (jointCov Φ lam)).mp (jointCov_posDef hΦ hlam).2.isUnit
  have hprod : (jointCov Φ lam) * (lam⁻¹ • (Φᵀ * Φ)) = 1 := by
    rw [jointCov_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hlam.ne', one_smul, Matrix.nonsing_inv_mul (Φᵀ * Φ) hgram_det]
  calc (jointCov Φ lam)⁻¹ = (jointCov Φ lam)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (jointCov Φ lam)⁻¹ * ((jointCov Φ lam) * (lam⁻¹ • (Φᵀ * Φ))) := by rw [hprod]
    _ = ((jointCov Φ lam)⁻¹ * (jointCov Φ lam)) * (lam⁻¹ • (Φᵀ * Φ)) :=
          (Matrix.mul_assoc _ _ _).symm
    _ = lam⁻¹ • (Φᵀ * Φ) := by rw [Matrix.nonsing_inv_mul (jointCov Φ lam) hcov_det, Matrix.one_mul]

/-- Explicit joint Gaussian probability density formula
$p(x; \lambda, \theta) = (2\pi)^{-m/2} (\det\Psi)^{-1/2}
\exp(-\|\Phi x + \Gamma\|_2^2 / (2\lambda))$ for invertible $\Phi$ and $\lambda > 0$. -/
theorem joint_pdf_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Matrix ι ι ℝ} (hΦ : IsUnit Φ) (Γ : EuclideanSpace ℝ ι)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal (jointMean Φ Γ) (jointCov Φ lam) x =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (jointCov Φ lam).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-‖Φ.toEuclideanLin x + Γ‖ ^ 2 / (2 * lam)) := by
  have hdet : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det Φ).mp hΦ
  have hres : Φ.toEuclideanLin (x - jointMean Φ Γ) = Φ.toEuclideanLin x + Γ := by
    rw [jointMean_def, sub_neg_eq_add, map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
      Matrix.mul_nonsing_inv Φ hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  have hquad : ⟪x - jointMean Φ Γ, (jointCov Φ lam)⁻¹.toEuclideanLin (x - jointMean Φ Γ)⟫_ℝ =
      ‖Φ.toEuclideanLin x + Γ‖ ^ 2 / lam := by
    rw [inv_jointCov_eq hΦ hlam, map_smul, LinearMap.smul_apply, inner_smul_right,
      Matrix.toLpLin_mul, LinearMap.comp_apply, inner_transpose_toEuclideanLin, hres,
      real_inner_self_eq_norm_sq, div_eq_inv_mul]
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  rw [hquad]
  congr 2
  ring

/-! ### Orthogonal Complement Projector and Schur-Complement Identities -/

/-- Orthogonal projector $\Pi = I - \Phi_m (\Phi_m^T \Phi_m)^{-1} \Phi_m^T$ onto the orthogonal
complement of the column space of $\Phi_m$. -/
@[expose] def orthProjComplement {ι ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₘ] [DecidableEq ιₘ] (Φₘ : Matrix ι ιₘ ℝ) : Matrix ι ι ℝ :=
  1 - Φₘ * (Φₘᵀ * Φₘ)⁻¹ * Φₘᵀ

/-- Definitional unfolding of `orthProjComplement`. -/
theorem orthProjComplement_def {ι ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₘ] [DecidableEq ιₘ] (Φₘ : Matrix ι ιₘ ℝ) :
    orthProjComplement Φₘ = 1 - Φₘ * (Φₘᵀ * Φₘ)⁻¹ * Φₘᵀ := rfl

/-- When $[\Phi_o\ \Phi_m]$ is invertible, the missing-variable Gram matrix $Z = \Phi_m^T\Phi_m$
is positive definite. -/
theorem missing_gram_posDef {ιₒ ιₘ : Type*} [Fintype ιₒ] [DecidableEq ιₒ]
    [Fintype ιₘ] [DecidableEq ιₘ] {Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ} {Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ}
    (hΦ : IsUnit (fromCols Φₒ Φₘ)) : (Φₘᵀ * Φₘ).PosDef := by
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hΦ
  have hinjₘ : Function.Injective Φₘ.mulVec := by
    intro u v huv
    have hsum : (fromCols Φₒ Φₘ) *ᵥ (Sum.elim 0 u) = (fromCols Φₒ Φₘ) *ᵥ (Sum.elim 0 v) := by
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, huv]
    ext i; exact congrFun (hinj hsum) (Sum.inr i)
  simpa using Matrix.PosDef.conjTranspose_mul_self Φₘ hinjₘ

/-- Symmetry of the orthogonal complement projector
$\Pi = I - \Phi_m(\Phi_m^T\Phi_m)^{-1}\Phi_m^T$. -/
theorem orthProjComplement_isSymm {ι ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₘ] [DecidableEq ιₘ] (Φₘ : Matrix ι ιₘ ℝ) :
    (orthProjComplement Φₘ).IsSymm := by
  have hgram_symm : (Φₘᵀ * Φₘ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.IsSymm, orthProjComplement_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hgram_symm.inv,
    Matrix.mul_assoc]

/-- Annihilation of $\Phi_m$ on the right: $\Pi \Phi_m = 0$ when $\Phi_m^T\Phi_m$ is positive
definite. -/
theorem orthProjComplement_mul_right_of_posDef {ι ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₘ] [DecidableEq ιₘ] {Φₘ : Matrix ι ιₘ ℝ} (hZ : (Φₘᵀ * Φₘ).PosDef) :
    orthProjComplement Φₘ * Φₘ = 0 := by
  have hZ_det : IsUnit (Φₘᵀ * Φₘ).det := (Matrix.isUnit_iff_isUnit_det (Φₘᵀ * Φₘ)).mp hZ.isUnit
  rw [orthProjComplement_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZ_det, Matrix.mul_one, sub_self]

/-- Annihilation of $\Phi_m^T$ on the left: $\Phi_m^T \Pi = 0$ when $\Phi_m^T\Phi_m$ is positive
definite. -/
theorem transpose_mul_orthProjComplement_of_posDef {ι ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₘ] [DecidableEq ιₘ] {Φₘ : Matrix ι ιₘ ℝ} (hZ : (Φₘᵀ * Φₘ).PosDef) :
    Φₘᵀ * orthProjComplement Φₘ = 0 := by
  have h := congrArg Matrix.transpose (orthProjComplement_mul_right_of_posDef hZ)
  rwa [Matrix.transpose_mul, (orthProjComplement_isSymm Φₘ).eq, Matrix.transpose_zero] at h

/-- Idempotence $\Pi^2 = \Pi$ when $\Phi_m^T\Phi_m$ is positive definite. -/
theorem orthProjComplement_idem_of_posDef {ι ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₘ] [DecidableEq ιₘ] {Φₘ : Matrix ι ιₘ ℝ} (hZ : (Φₘᵀ * Φₘ).PosDef) :
    orthProjComplement Φₘ * orthProjComplement Φₘ = orthProjComplement Φₘ := by
  nth_rw 2 [orthProjComplement_def]
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    orthProjComplement_mul_right_of_posDef hZ, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

/-- Algebraic properties of $\Pi = \mathrm{orthProjComplement}\ \Phi_m$ when
$[\Phi_o\ \Phi_m]$ is invertible: positive definiteness of $\Phi_m^T\Phi_m$, symmetry,
idempotence, $\Pi\Phi_m = 0$, and $\Phi_m^T\Pi = 0$. -/
theorem orthProjComplement_properties {ιₒ ιₘ : Type*} [Fintype ιₒ] [DecidableEq ιₒ]
    [Fintype ιₘ] [DecidableEq ιₘ] {Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ} {Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ}
    (hΦ : IsUnit (fromCols Φₒ Φₘ)) :
    (Φₘᵀ * Φₘ).PosDef ∧ (orthProjComplement Φₘ).IsSymm ∧
      orthProjComplement Φₘ * orthProjComplement Φₘ = orthProjComplement Φₘ ∧
      orthProjComplement Φₘ * Φₘ = 0 ∧ Φₘᵀ * orthProjComplement Φₘ = 0 := by
  have hZ := missing_gram_posDef hΦ
  exact ⟨hZ, orthProjComplement_isSymm Φₘ, orthProjComplement_idem_of_posDef hZ,
    orthProjComplement_mul_right_of_posDef hZ, transpose_mul_orthProjComplement_of_posDef hZ⟩

private lemma transpose_fromCols_mul_fromCols {ι ιₒ ιₘ : Type*} [Fintype ι]
    (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ) :
    (fromCols Φₒ Φₘ)ᵀ * fromCols Φₒ Φₘ =
      fromBlocks (Φₒᵀ * Φₒ) (Φₒᵀ * Φₘ) (Φₘᵀ * Φₒ) (Φₘᵀ * Φₘ) := by
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]

private lemma schur_complement_eq_proj_gram {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₘ] [DecidableEq ιₘ] (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ) :
    Φₒᵀ * Φₒ - (Φₒᵀ * Φₘ) * (Φₘᵀ * Φₘ)⁻¹ * (Φₘᵀ * Φₒ) = Φₒᵀ * orthProjComplement Φₘ * Φₒ := by
  rw [orthProjComplement_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- Schur-complement determinant factorization
$\det(\Phi^T \Phi) = \det(\Phi_m^T \Phi_m) \det(\Phi_o^T \Pi \Phi_o)$ for
$\Phi = [\Phi_o\ \Phi_m]$ whenever $\Phi_m^T \Phi_m$ is positive definite. -/
theorem det_gram_fromCols_eq_mul_schur {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    (Φₒ : Matrix ι ιₒ ℝ) {Φₘ : Matrix ι ιₘ ℝ} (hZ : (Φₘᵀ * Φₘ).PosDef) :
    ((fromCols Φₒ Φₘ)ᵀ * fromCols Φₒ Φₘ).det =
      (Φₘᵀ * Φₘ).det * (Φₒᵀ * orthProjComplement Φₘ * Φₒ).det := by
  let _ : Invertible (Φₘᵀ * Φₘ) := hZ.isUnit.invertible
  rw [transpose_fromCols_mul_fromCols, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv,
    schur_complement_eq_proj_gram]

/-- When $\Phi = [\Phi_o\ \Phi_m]$ is invertible, the Schur-complement Gram matrix
$\Phi_o^T \Pi \Phi_o$ is positive definite. -/
theorem schur_gram_posDef {ιₒ ιₘ : Type*} [Fintype ιₒ] [DecidableEq ιₒ]
    [Fintype ιₘ] [DecidableEq ιₘ] {Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ} {Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ}
    (hΦ : IsUnit (fromCols Φₒ Φₘ)) : (Φₒᵀ * orthProjComplement Φₘ * Φₒ).PosDef := by
  have hZ := missing_gram_posDef hΦ
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hΦ
  have hfactor : Φₒᵀ * orthProjComplement Φₘ * Φₒ =
      (orthProjComplement Φₘ * Φₒ)ᵀ * (orthProjComplement Φₘ * Φₒ) := by
    calc Φₒᵀ * orthProjComplement Φₘ * Φₒ
          = Φₒᵀ * (orthProjComplement Φₘ * orthProjComplement Φₘ) * Φₒ := by
            rw [orthProjComplement_idem_of_posDef hZ]
      _ = (orthProjComplement Φₘ * Φₒ)ᵀ * (orthProjComplement Φₘ * Φₒ) := by
            rw [Matrix.transpose_mul, (orthProjComplement_isSymm Φₘ).eq]
            simp only [Matrix.mul_assoc]
  have hinj_proj : Function.Injective (orthProjComplement Φₘ * Φₒ).mulVec := by
    intro u₁ u₂ hu
    let u := u₁ - u₂
    have hu0 : (orthProjComplement Φₘ * Φₒ) *ᵥ u = 0 := by
      simp only [u, Matrix.mulVec_sub, hu, sub_self]
    let v : ιₘ → ℝ := -(((Φₘᵀ * Φₘ)⁻¹ * Φₘᵀ) *ᵥ (Φₒ *ᵥ u))
    have hcomb : (fromCols Φₒ Φₘ) *ᵥ (Sum.elim u v) = 0 := by
      have hneg : Φₘ *ᵥ v = -((Φₘ * ((Φₘᵀ * Φₘ)⁻¹ * Φₘᵀ * Φₒ)) *ᵥ u) := by
        simp only [v, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      have hproj_apply : (orthProjComplement Φₘ * Φₒ) *ᵥ u =
          Φₒ *ᵥ u - (Φₘ * ((Φₘᵀ * Φₘ)⁻¹ * Φₘᵀ * Φₒ)) *ᵥ u := by
        rw [orthProjComplement_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec]
        simp only [Matrix.mul_assoc]
      rw [Matrix.fromCols_mulVec_sumElim, hneg, ← sub_eq_add_neg, ← hproj_apply]
      exact hu0
    have hzero : Sum.elim u v = Sum.elim (0 : ιₒ → ℝ) (0 : ιₘ → ℝ) := by
      apply hinj; simpa using hcomb
    have hu_eq : u = 0 := by ext i; exact congrFun (congrArg (fun w => w ∘ Sum.inl) hzero) i
    exact sub_eq_zero.mp hu_eq
  rw [hfactor]
  simpa using Matrix.PosDef.conjTranspose_mul_self (orthProjComplement Φₘ * Φₒ) hinj_proj

/-- The top-left observed block of the joint covariance $\Psi = \lambda (\Phi^T\Phi)^{-1}$ equals
$\lambda (\Phi_o^T \Pi \Phi_o)^{-1}$. -/
theorem marginalCov_eq_inv_schur {ιₒ ιₘ : Type*} [Fintype ιₒ] [DecidableEq ιₒ]
    [Fintype ιₘ] [DecidableEq ιₘ] {Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ} {Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ}
    (hΦ : IsUnit (fromCols Φₒ Φₘ)) (lam : ℝ) :
    (jointCov (fromCols Φₒ Φₘ) lam).submatrix Sum.inl Sum.inl =
      lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹ := by
  let _ : Invertible (Φₘᵀ * Φₘ) := (missing_gram_posDef hΦ).isUnit.invertible
  let _ : Invertible (Φₒᵀ * orthProjComplement Φₘ * Φₒ) := (schur_gram_posDef hΦ).isUnit.invertible
  have hschur_inv : Invertible (Φₒᵀ * Φₒ - (Φₒᵀ * Φₘ) * ⅟(Φₘᵀ * Φₘ) * (Φₘᵀ * Φₒ)) := by
    rw [Matrix.invOf_eq_nonsing_inv, schur_complement_eq_proj_gram]; infer_instance
  let _ : Invertible (fromBlocks (Φₒᵀ * Φₒ) (Φₒᵀ * Φₘ) (Φₘᵀ * Φₒ) (Φₘᵀ * Φₘ)) :=
    Matrix.fromBlocks₂₂Invertible (Φₒᵀ * Φₒ) (Φₒᵀ * Φₘ) (Φₘᵀ * Φₒ) (Φₘᵀ * Φₘ)
  rw [jointCov_def, Matrix.submatrix_smul, transpose_fromCols_mul_fromCols,
    ← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq]
  ext i j
  simp only [Matrix.invOf_eq_nonsing_inv, schur_complement_eq_proj_gram]
  rfl

/-! ### Marginal Law and Quadratic Form of Observed Variables -/

/-- Marginal mean $\mu_o = (\mu_{o,i})_{i \in \iota_o}$ of the observed variables extracted from
$\mu = -\Phi^{-1}\Gamma$. -/
@[expose] def marginalMeanObs {ιₒ ιₘ : Type*} [Fintype ιₒ] [DecidableEq ιₒ]
    [Fintype ιₘ] [DecidableEq ιₘ] (Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ) (Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ)
    (Γ : EuclideanSpace ℝ (ιₒ ⊕ ιₘ)) : EuclideanSpace ℝ ιₒ :=
  WithLp.toLp 2 fun i => jointMean (fromCols Φₒ Φₘ) Γ (Sum.inl i)

/-- Definitional unfolding of `marginalMeanObs`. -/
theorem marginalMeanObs_def {ιₒ ιₘ : Type*} [Fintype ιₒ] [DecidableEq ιₒ]
    [Fintype ιₘ] [DecidableEq ιₘ] (Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ) (Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ)
    (Γ : EuclideanSpace ℝ (ιₒ ⊕ ιₘ)) :
    marginalMeanObs Φₒ Φₘ Γ = WithLp.toLp 2 fun i => jointMean (fromCols Φₒ Φₘ) Γ (Sum.inl i) :=
  rfl

/-- Marginal distribution of the observed subvector $x_o = (x_i)_{i \in \iota_o}$ under the joint
Gaussian law $\mathcal{N}(\mu, \Psi)$ is
$\mathcal{N}(\mu_o, \lambda (\Phi_o^T \Pi \Phi_o)^{-1})$. -/
theorem marginal_law_obs {ιₒ ιₘ : Type*} [Fintype ιₒ] [DecidableEq ιₒ]
    [Fintype ιₘ] [DecidableEq ιₘ] {Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ} {Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ}
    (hΦ : IsUnit (fromCols Φₒ Φₘ)) (Γ : EuclideanSpace ℝ (ιₒ ⊕ ιₘ)) {lam : ℝ} (hlam : 0 ≤ lam) :
    (multivariateGaussian (jointMean (fromCols Φₒ Φₘ) Γ)
        (jointCov (fromCols Φₒ Φₘ) lam)).map
        (fun x => WithLp.toLp 2 fun i => x (Sum.inl i)) =
      multivariateGaussian (marginalMeanObs Φₒ Φₘ Γ)
        (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹) := by
  have hS : (jointCov (fromCols Φₒ Φₘ) lam).PosSemidef := by
    rw [jointCov_def]
    exact (Matrix.posSemidef_conjTranspose_mul_self (fromCols Φₒ Φₘ)).inv.smul hlam
  rw [map_comp_multivariateGaussian (jointMean (fromCols Φₒ Φₘ) Γ) hS (Sum.inl : ιₒ → ιₒ ⊕ ιₘ),
    ← marginalMeanObs_def, marginalCov_eq_inv_schur hΦ lam]

private lemma inv_marginalCov_eq {ιₒ ιₘ : Type*} [Fintype ιₒ] [DecidableEq ιₒ]
    [Fintype ιₘ] [DecidableEq ιₘ] {Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ} {Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ}
    (hΦ : IsUnit (fromCols Φₒ Φₘ)) {lam : ℝ} (hlam : 0 < lam) :
    (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹)⁻¹ =
      lam⁻¹ • (Φₒᵀ * orthProjComplement Φₘ * Φₒ) := by
  have hS := schur_gram_posDef hΦ
  have hS_det : IsUnit (Φₒᵀ * orthProjComplement Φₘ * Φₒ).det :=
    (Matrix.isUnit_iff_isUnit_det (Φₒᵀ * orthProjComplement Φₘ * Φₒ)).mp hS.isUnit
  have hcov_det : IsUnit (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹)).mp
      (hS.inv.smul hlam).isUnit
  have hprod : (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹) *
      (lam⁻¹ • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul,
      Matrix.nonsing_inv_mul (Φₒᵀ * orthProjComplement Φₘ * Φₒ) hS_det]
  calc (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹)⁻¹ =
          (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹)⁻¹ *
          ((lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹) *
            (lam⁻¹ • (Φₒᵀ * orthProjComplement Φₘ * Φₒ))) := by rw [hprod]
    _ = ((lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹)⁻¹ *
          (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹)) *
          (lam⁻¹ • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)) := (Matrix.mul_assoc _ _ _).symm
    _ = lam⁻¹ • (Φₒᵀ * orthProjComplement Φₘ * Φₒ) := by
          rw [Matrix.nonsing_inv_mul (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹) hcov_det,
            Matrix.one_mul]

private lemma fromCols_toEuclideanLin_split {ιₒ ιₘ : Type*} [Fintype ιₒ] [DecidableEq ιₒ]
    [Fintype ιₘ] [DecidableEq ιₘ] (Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ) (Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ)
    (x : EuclideanSpace ℝ (ιₒ ⊕ ιₘ)) :
    (fromCols Φₒ Φₘ).toEuclideanLin x =
      Φₒ.toEuclideanLin (WithLp.toLp 2 fun i => x (Sum.inl i)) +
        Φₘ.toEuclideanLin (WithLp.toLp 2 fun j => x (Sum.inr j)) := by
  ext k
  simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.toLpLin_apply, Matrix.fromCols_mulVec]
  rfl

/-- Equivalence between the marginal Gaussian quadratic form in $x_o - \mu_o$ and the projected
data residual quadratic form $\lambda^{-1} (\Phi_o x_o + \Gamma)^T \Pi (\Phi_o x_o + \Gamma)$. -/
theorem marginal_quadForm_eq {ιₒ ιₘ : Type*} [Fintype ιₒ] [DecidableEq ιₒ]
    [Fintype ιₘ] [DecidableEq ιₘ] {Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ} {Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ}
    (hΦ : IsUnit (fromCols Φₒ Φₘ)) (Γ : EuclideanSpace ℝ (ιₒ ⊕ ιₘ))
    {lam : ℝ} (hlam : 0 < lam) (xₒ : EuclideanSpace ℝ ιₒ) :
    ⟪xₒ - marginalMeanObs Φₒ Φₘ Γ,
        (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹)⁻¹.toEuclideanLin
          (xₒ - marginalMeanObs Φₒ Φₘ Γ)⟫_ℝ =
      (1 / lam) * ⟪Φₒ.toEuclideanLin xₒ + Γ,
        (orthProjComplement Φₘ).toEuclideanLin (Φₒ.toEuclideanLin xₒ + Γ)⟫_ℝ := by
  have hZ := missing_gram_posDef hΦ
  let μ := jointMean (fromCols Φₒ Φₘ) Γ
  let μₘ : EuclideanSpace ℝ ιₘ := WithLp.toLp 2 fun j => μ (Sum.inr j)
  have hμ_eq : Φₒ.toEuclideanLin (marginalMeanObs Φₒ Φₘ Γ) + Φₘ.toEuclideanLin μₘ + Γ = 0 := by
    have h0 := toEuclideanLin_jointMean_add hΦ Γ
    rw [fromCols_toEuclideanLin_split Φₒ Φₘ μ] at h0
    simpa [μ, μₘ, marginalMeanObs_def] using h0
  have hres : Φₒ.toEuclideanLin xₒ + Γ =
      Φₒ.toEuclideanLin (xₒ - marginalMeanObs Φₒ Φₘ Γ) - Φₘ.toEuclideanLin μₘ := by
    have hΓ : Γ = -(Φₒ.toEuclideanLin (marginalMeanObs Φₒ Φₘ Γ) + Φₘ.toEuclideanLin μₘ) :=
      eq_neg_of_add_eq_zero_right hμ_eq
    nth_rw 1 [hΓ]; rw [map_sub]; abel
  have hPi_right : (orthProjComplement Φₘ).toEuclideanLin (Φₒ.toEuclideanLin xₒ + Γ) =
      (orthProjComplement Φₘ).toEuclideanLin
        (Φₒ.toEuclideanLin (xₒ - marginalMeanObs Φₒ Φₘ Γ)) := by
    rw [hres, map_sub]
    have hzero : (orthProjComplement Φₘ).toEuclideanLin (Φₘ.toEuclideanLin μₘ) = 0 := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
        orthProjComplement_mul_right_of_posDef hZ, map_zero, LinearMap.zero_apply]
    rw [hzero, sub_zero]
  have hPi_left :
      ⟪Φₒ.toEuclideanLin xₒ + Γ,
          (orthProjComplement Φₘ).toEuclideanLin (Φₒ.toEuclideanLin xₒ + Γ)⟫_ℝ =
        ⟪xₒ - marginalMeanObs Φₒ Φₘ Γ,
          (Φₒᵀ * orthProjComplement Φₘ * Φₒ).toEuclideanLin (xₒ - marginalMeanObs Φₒ Φₘ Γ)⟫_ℝ := by
    rw [hPi_right, hres, inner_sub_left]
    have horth : ⟪Φₘ.toEuclideanLin μₘ,
        (orthProjComplement Φₘ).toEuclideanLin
          (Φₒ.toEuclideanLin (xₒ - marginalMeanObs Φₒ Φₘ Γ))⟫_ℝ = 0 := by
      rw [← inner_transpose_toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul,
        transpose_mul_orthProjComplement_of_posDef hZ, map_zero, LinearMap.zero_apply,
        inner_zero_right]
    rw [horth, sub_zero, ← inner_transpose_toEuclideanLin, Matrix.toLpLin_mul,
      Matrix.toLpLin_mul, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [inv_marginalCov_eq hΦ hlam, map_smul, LinearMap.smul_apply, inner_smul_right,
    hPi_left, one_div]

/-! ### Negative Log-Likelihood Comparison and Variable Projection -/

/-- Quadratic residual $(\Phi_o x_o + \Gamma)^T \Pi (\Phi_o x_o + \Gamma)$ of the observed
data under the orthogonal complement projector $\Pi$. -/
@[expose] def quadResidual {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ) : ℝ :=
  ⟪Φₒ.toEuclideanLin xₒ + Γ,
    (orthProjComplement Φₘ).toEuclideanLin (Φₒ.toEuclideanLin xₒ + Γ)⟫_ℝ

/-- Definitional unfolding of `quadResidual`. -/
theorem quadResidual_def {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ) :
    quadResidual Φₒ Φₘ Γ xₒ =
      ⟪Φₒ.toEuclideanLin xₒ + Γ,
        (orthProjComplement Φₘ).toEuclideanLin (Φₒ.toEuclideanLin xₒ + Γ)⟫_ℝ := rfl

/-- Nonnegativity of `quadResidual` whenever $\Phi_m^T \Phi_m$ is positive definite. -/
theorem quadResidual_nonneg {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    (Φₒ : Matrix ι ιₒ ℝ) {Φₘ : Matrix ι ιₘ ℝ} (hZ : (Φₘᵀ * Φₘ).PosDef)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ) :
    0 ≤ quadResidual Φₒ Φₘ Γ xₒ := by
  let r := Φₒ.toEuclideanLin xₒ + Γ
  have hidem : (orthProjComplement Φₘ)ᵀ * orthProjComplement Φₘ = orthProjComplement Φₘ := by
    rw [(orthProjComplement_isSymm Φₘ).eq, orthProjComplement_idem_of_posDef hZ]
  rw [quadResidual_def]
  change ⟪r, (orthProjComplement Φₘ).toEuclideanLin r⟫_ℝ ≥ 0
  rw [← hidem, Matrix.toLpLin_mul, LinearMap.comp_apply, inner_transpose_toEuclideanLin,
    real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Negative log-likelihood cost function $L(\lambda, \theta)$ stated in the paper, with
$\frac{m}{2}\ln\lambda$, $-\frac{1}{2}\ln\det(\Phi^T\Phi)$, and $+\frac{1}{2}\ln\det Z$. -/
@[expose] def paperNegLogLik {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    (m : ℕ) (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ) (lam : ℝ) : ℝ :=
  (1 / (2 * lam)) * quadResidual Φₒ Φₘ Γ xₒ + ((m : ℝ) / 2) * Real.log lam -
    (1 / 2) * Real.log ((fromCols Φₒ Φₘ)ᵀ * fromCols Φₒ Φₘ).det +
    (1 / 2) * Real.log (Φₘᵀ * Φₘ).det

/-- Definitional unfolding of `paperNegLogLik`. -/
theorem paperNegLogLik_def {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    (m : ℕ) (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ) (lam : ℝ) :
    paperNegLogLik m Φₒ Φₘ Γ xₒ lam =
      (1 / (2 * lam)) * quadResidual Φₒ Φₘ Γ xₒ + ((m : ℝ) / 2) * Real.log lam -
        (1 / 2) * Real.log ((fromCols Φₒ Φₘ)ᵀ * fromCols Φₒ Φₘ).det +
        (1 / 2) * Real.log (Φₘᵀ * Φₘ).det := rfl

/-- Exact marginal negative log-likelihood $-\ln p(x_o; \lambda, \theta)$ of the observed
marginal Gaussian density $\mathcal{N}(\mu_o, \lambda (\Phi_o^T \Pi \Phi_o)^{-1})$. -/
@[expose] def exactMarginalNegLogLik {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ) (lam : ℝ) : ℝ :=
  (1 / (2 * lam)) * quadResidual Φₒ Φₘ Γ xₒ + ((Fintype.card ιₒ : ℝ) / 2) * Real.log lam -
    (1 / 2) * Real.log (Φₒᵀ * orthProjComplement Φₘ * Φₒ).det +
    ((Fintype.card ιₒ : ℝ) / 2) * Real.log (2 * Real.pi)

/-- Definitional unfolding of `exactMarginalNegLogLik`. -/
theorem exactMarginalNegLogLik_def {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ) (lam : ℝ) :
    exactMarginalNegLogLik Φₒ Φₘ Γ xₒ lam =
      (1 / (2 * lam)) * quadResidual Φₒ Φₘ Γ xₒ + ((Fintype.card ιₒ : ℝ) / 2) * Real.log lam -
        (1 / 2) * Real.log (Φₒᵀ * orthProjComplement Φₘ * Φₒ).det +
        ((Fintype.card ιₒ : ℝ) / 2) * Real.log (2 * Real.pi) := rfl

/-- When $[\Phi_o\ \Phi_m]$ is invertible and $\lambda > 0$, `exactMarginalNegLogLik` equals
$-\ln p(x_o; \lambda, \theta)$ computed from `multivariateGaussianPDFReal`. -/
theorem exactMarginalNegLogLik_eq_neg_log_pdf {ιₒ ιₘ : Type*} [Fintype ιₒ] [DecidableEq ιₒ]
    [Fintype ιₘ] [DecidableEq ιₘ] {Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ} {Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ}
    (hΦ : IsUnit (fromCols Φₒ Φₘ)) (Γ : EuclideanSpace ℝ (ιₒ ⊕ ιₘ))
    {lam : ℝ} (hlam : 0 < lam) (xₒ : EuclideanSpace ℝ ιₒ) :
    exactMarginalNegLogLik Φₒ Φₘ Γ xₒ lam =
      -Real.log (multivariateGaussianPDFReal (marginalMeanObs Φₒ Φₘ Γ)
        (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹) xₒ) := by
  have hS := schur_gram_posDef hΦ
  have hcov_pos : 0 < (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹).det :=
    (hS.inv.smul hlam).det_pos
  have hdet_eq : (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹).det =
      lam ^ Fintype.card ιₒ * (Φₒᵀ * orthProjComplement Φₘ * Φₒ).det⁻¹ := by
    rw [Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hlog_det : Real.log (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹).det =
      (Fintype.card ιₒ : ℝ) * Real.log lam - Real.log (Φₒᵀ * orthProjComplement Φₘ * Φₒ).det := by
    rw [hdet_eq, Real.log_mul (pow_ne_zero _ hlam.ne') (inv_ne_zero hS.det_pos.ne'),
      Real.log_pow, Real.log_inv, sub_eq_add_neg]
  have hpi_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card ιₒ : ℝ) / 2) := by positivity
  have hcov_rpow_pos :
      0 < (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹).det ^ (-(1 : ℝ) / 2) := by positivity
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  rw [marginal_quadForm_eq hΦ Γ hlam xₒ,
    Real.log_mul (mul_ne_zero hpi_pos.ne' hcov_rpow_pos.ne') (Real.exp_ne_zero _),
    Real.log_mul hpi_pos.ne' hcov_rpow_pos.ne', Real.log_rpow (by positivity),
    Real.log_rpow hcov_pos, Real.log_exp, hlog_det, exactMarginalNegLogLik_def, quadResidual_def]
  ring

/-- Exact difference between the paper's cost function $L(\lambda, \theta)$ (using $m\ln\lambda$)
and the exact marginal negative log-likelihood: the discrepancy is
$\frac{n_m}{2}\ln\lambda - \frac{n_o}{2}\ln(2\pi)$, which varies non-trivially with $\lambda$
whenever $n_m > 0$. -/
theorem paperNegLogLik_sub_exactMarginalNegLogLik {ιₒ ιₘ : Type*}
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    {Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ} {Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ}
    (hΦ : IsUnit (fromCols Φₒ Φₘ)) (Γ : EuclideanSpace ℝ (ιₒ ⊕ ιₘ))
    (xₒ : EuclideanSpace ℝ ιₒ) (lam : ℝ) :
    paperNegLogLik (Fintype.card (ιₒ ⊕ ιₘ)) Φₒ Φₘ Γ xₒ lam -
        exactMarginalNegLogLik Φₒ Φₘ Γ xₒ lam =
      ((Fintype.card ιₘ : ℝ) / 2) * Real.log lam -
        ((Fintype.card ιₒ : ℝ) / 2) * Real.log (2 * Real.pi) := by
  have hZ := missing_gram_posDef hΦ
  have hS := schur_gram_posDef hΦ
  have hlog_det : Real.log ((fromCols Φₒ Φₘ)ᵀ * fromCols Φₒ Φₘ).det =
      Real.log (Φₘᵀ * Φₘ).det + Real.log (Φₒᵀ * orthProjComplement Φₘ * Φₒ).det := by
    rw [det_gram_fromCols_eq_mul_schur Φₒ hZ, Real.log_mul hZ.det_pos.ne' hS.det_pos.ne']
  rw [paperNegLogLik_def, exactMarginalNegLogLik_def, hlog_det]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

/-- Difference between the paper's cost function $L(\lambda, \theta)$ and the true marginal
negative log-likelihood $-\ln p(x_o; \lambda, \theta)$ for $\lambda > 0$. -/
theorem paperNegLogLik_sub_neg_log_marginal_pdf {ιₒ ιₘ : Type*}
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    {Φₒ : Matrix (ιₒ ⊕ ιₘ) ιₒ ℝ} {Φₘ : Matrix (ιₒ ⊕ ιₘ) ιₘ ℝ}
    (hΦ : IsUnit (fromCols Φₒ Φₘ)) (Γ : EuclideanSpace ℝ (ιₒ ⊕ ιₘ))
    {lam : ℝ} (hlam : 0 < lam) (xₒ : EuclideanSpace ℝ ιₒ) :
    paperNegLogLik (Fintype.card (ιₒ ⊕ ιₘ)) Φₒ Φₘ Γ xₒ lam -
        (-Real.log (multivariateGaussianPDFReal (marginalMeanObs Φₒ Φₘ Γ)
          (lam • (Φₒᵀ * orthProjComplement Φₘ * Φₒ)⁻¹) xₒ)) =
      ((Fintype.card ιₘ : ℝ) / 2) * Real.log lam -
        ((Fintype.card ιₒ : ℝ) / 2) * Real.log (2 * Real.pi) := by
  rw [← exactMarginalNegLogLik_eq_neg_log_pdf hΦ Γ hlam xₒ]
  exact paperNegLogLik_sub_exactMarginalNegLogLik hΦ Γ xₒ lam

/-- Closed-form variance minimizer $\lambda^\star = \frac{1}{m}(\Phi_o x_o + \Gamma)^T \Pi
(\Phi_o x_o + \Gamma)$ eliminating the variance parameter $\lambda$ in variable projection. -/
@[expose] def optimalLambdaStar {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    (m : ℕ) (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ) : ℝ :=
  (1 / (m : ℝ)) * quadResidual Φₒ Φₘ Γ xₒ

/-- Definitional unfolding of `optimalLambdaStar`. -/
theorem optimalLambdaStar_def {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    (m : ℕ) (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ) :
    optimalLambdaStar m Φₒ Φₘ Γ xₒ = (1 / (m : ℝ)) * quadResidual Φₒ Φₘ Γ xₒ := rfl

/-- Concentrated negative log-likelihood objective $L(\theta)$ obtained by evaluating
$L(\lambda, \theta)$ at $\lambda = \lambda^\star$. -/
@[expose] def concentratedNegLogLik {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    (m : ℕ) (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ) : ℝ :=
  ((m : ℝ) / 2) * Real.log (optimalLambdaStar m Φₒ Φₘ Γ xₒ) -
    (1 / 2) * Real.log ((fromCols Φₒ Φₘ)ᵀ * fromCols Φₒ Φₘ).det +
    (1 / 2) * Real.log (Φₘᵀ * Φₘ).det + ((m : ℝ) / 2)

/-- Definitional unfolding of `concentratedNegLogLik`. -/
theorem concentratedNegLogLik_def {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    (m : ℕ) (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ) :
    concentratedNegLogLik m Φₒ Φₘ Γ xₒ =
      ((m : ℝ) / 2) * Real.log (optimalLambdaStar m Φₒ Φₘ Γ xₒ) -
        (1 / 2) * Real.log ((fromCols Φₒ Φₘ)ᵀ * fromCols Φₒ Φₘ).det +
        (1 / 2) * Real.log (Φₘᵀ * Φₘ).det + ((m : ℝ) / 2) := rfl

/-- Evaluating `paperNegLogLik` at $\lambda = \lambda^\star$ yields `concentratedNegLogLik`
whenever $m > 0$ and the projected residual quadratic form is strictly positive. -/
theorem paperNegLogLik_at_optimalLambdaStar {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    {m : ℕ} (hm : 0 < m) (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ)
    (hq : 0 < quadResidual Φₒ Φₘ Γ xₒ) :
    paperNegLogLik m Φₒ Φₘ Γ xₒ (optimalLambdaStar m Φₒ Φₘ Γ xₒ) =
      concentratedNegLogLik m Φₒ Φₘ Γ xₒ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [paperNegLogLik_def, concentratedNegLogLik_def, optimalLambdaStar_def]
  have hfirst : (1 / (2 * ((1 / (m : ℝ)) * quadResidual Φₒ Φₘ Γ xₒ))) *
      quadResidual Φₒ Φₘ Γ xₒ = (m : ℝ) / 2 := by field_simp [hm_pos.ne', hq.ne']
  rw [hfirst]
  ring

/-- Global optimality of $\lambda^\star$: for every $\lambda > 0$, the concentrated objective
satisfies $L(\theta) \le L(\lambda, \theta)$ whenever $m > 0$ and the projected residual
quadratic form is strictly positive. -/
theorem concentratedNegLogLik_le_paperNegLogLik {ι ιₒ ιₘ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιₒ] [DecidableEq ιₒ] [Fintype ιₘ] [DecidableEq ιₘ]
    {m : ℕ} (hm : 0 < m) (Φₒ : Matrix ι ιₒ ℝ) (Φₘ : Matrix ι ιₘ ℝ)
    (Γ : EuclideanSpace ℝ ι) (xₒ : EuclideanSpace ℝ ιₒ)
    (hq : 0 < quadResidual Φₒ Φₘ Γ xₒ) {lam : ℝ} (hlam : 0 < lam) :
    concentratedNegLogLik m Φₒ Φₘ Γ xₒ ≤ paperNegLogLik m Φₒ Φₘ Γ xₒ lam := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let lamStar := optimalLambdaStar m Φₒ Φₘ Γ xₒ
  have hlamStar_pos : 0 < lamStar := by dsimp only [lamStar]; rw [optimalLambdaStar_def]; positivity
  have hlog : Real.log (lamStar / lam) ≤ lamStar / lam - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hlamStar_pos hlam)
  have hdiff : paperNegLogLik m Φₒ Φₘ Γ xₒ lam - concentratedNegLogLik m Φₒ Φₘ Γ xₒ =
      ((m : ℝ) / 2) * ((lamStar / lam - 1) - Real.log (lamStar / lam)) := by
    rw [paperNegLogLik_def, concentratedNegLogLik_def, Real.log_div hlamStar_pos.ne' hlam.ne']
    have hq_eq : quadResidual Φₒ Φₘ Γ xₒ = (m : ℝ) * lamStar := by
      dsimp only [lamStar]; rw [optimalLambdaStar_def]; field_simp [hm_pos.ne']
    rw [hq_eq]
    field_simp [hlam.ne']
    ring
  have hnonneg : 0 ≤ ((m : ℝ) / 2) * ((lamStar / lam - 1) - Real.log (lamStar / lam)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hlog)
  linarith

end

end

end Papers.arxiv_2311_00369
