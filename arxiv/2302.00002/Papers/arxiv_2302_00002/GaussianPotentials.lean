module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Rayas, Rajasekhar Anguluri, Jiajun
   Cheng, and Gautam Dasarathy, "Differential Analysis for Networks Obeying Conservation Laws",
   arXiv:2302.00002 (v1), https://arxiv.org/abs/2302.00002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Whitening.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import Papers.arxiv_2302_00002.ConservationLaws

/-!
# Gaussian Potential Laws and Square-Root Differential Network Equations

This module formalizes Section 2.1 (`\label{sec: dna}`) of Anirudh Rayas, Rajasekhar Anguluri,
Jiajun Cheng, and Gautam Dasarathy, *"Differential Analysis for Networks Obeying Conservation
Laws"* (`arXiv:2302.00002v1`), deriving the Gaussian potential distributions, the exact
congruence square-root identity for network differences, loss of sparsity under squaring, and the
structured-covariance support identities of Remark 1.

## Main declarations

- `Papers.«arxiv-2302.00002».potentialPrecision`,
  `Papers.«arxiv-2302.00002».potentialLaw`, and
  `Papers.«arxiv-2302.00002».potentialLaw_eq_multivariateGaussian`: precision matrix
  `Θ* = B* SigmaX⁻¹ B*` and Gaussian law `Y ~ 𝓝(0, (Θ*)⁻¹)` of node potentials `Y = (B*)⁻¹ X`.
- `Papers.«arxiv-2302.00002».whitenedPotentialLaw`,
  `Papers.«arxiv-2302.00002».whitenedPotentialLaw_eq_multivariateGaussian`, and
  `Papers.«arxiv-2302.00002».whitenedPrecision`: transformed potential law `Ỹ = M_X Y` and
  inverse covariance `Θ̃* = (Cov[Ỹ])⁻¹`.
- `Papers.«arxiv-2302.00002».covSqrt_whitenedPrecision_eq` and
  `Papers.«arxiv-2302.00002».diffLaplacian_eq_exact_delta`: exact square-root identity
  `(Θ̃*)^{1/2} = M_X⁻¹ B* M_X⁻¹` and network difference formula
  `B₂ - B₁ = M_{X₂} (Θ̃₂^*)^{1/2} M_{X₂} - M_{X₁} (Θ̃₁^*)^{1/2} M_{X₁}`.
- `Papers.«arxiv-2302.00002».eq_of_potentialLaw_eq`: statistical identifiability of a positive
  definite reduced Laplacian `B` from `potentialLaw B SigmaX`.
- `Papers.«arxiv-2302.00002».exists_sparse_reducedLaplacian_nonsparse_potentialPrecision`: concrete
  connected network where `B*` has off-diagonal zeros while `Θ* = B* SigmaX⁻¹ B*` is dense.
- `Papers.«arxiv-2302.00002».covSqrt_whitenedPrecision_eq_zero_iff_of_diagonal`,
  `Papers.«arxiv-2302.00002».covSqrt_potentialPrecision_eq_of_scalar`, and
  `Papers.«arxiv-2302.00002».sub_covSqrt_potentialPrecision_eq_of_scalar`: support-preservation
  identities for diagonal and isotropic injection covariances.

## Source correspondence

- `Template.tex` (`arXiv:2302.00002v1`):
  - Section 2 (line 251, statistical identifiability of `B*` from `Y`): `eq_of_potentialLaw_eq`.
  - Section 2.1 (`\label{sec: dna}`, lines 263–276, Eq. `\eqref{eq: exact_delta}` at line 272):
    `potentialPrecision`, `potentialLaw_eq_multivariateGaussian`,
    `whitenedPotentialLaw_eq_multivariateGaussian`, `whitenedPrecision`,
    `covSqrt_whitenedPrecision_eq`, `diffLaplacian_eq_exact_delta`.
  - Section 2.1 (line 300, `Θ_i^*` need not be sparse when `B_i^*` is sparse):
    `exists_sparse_reducedLaplacian_nonsparse_potentialPrecision`.
  - Remark 1 (`\label{rmk: unknown covariance}`, lines 308–309):
    `covSqrt_whitenedPrecision_eq_zero_iff_of_diagonal`,
    `covSqrt_potentialPrecision_eq_of_scalar`, `sub_covSqrt_potentialPrecision_eq_of_scalar`.
-/

public section

namespace Papers.arxiv_2302_00002

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder

/-! ### 1. Gaussian Potential Laws and Exact Square-Root Difference Formula -/

section DifferentialModel

/-- Congruence of a positive definite matrix `S` by a symmetric positive definite matrix `M` is
positive definite (`M * S * M ≻ 0`). -/
theorem posDef_conj_of_posDef {p : ℕ} {M S : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosDef) (hS : S.PosDef) : (M * S * M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have hM_sym : ∀ r s, M r s = M s r := fun r s ↦ by simpa using hM.isHermitian.apply s r
    have hS_sym : ∀ r s, S r s = S s r := fun r s ↦ by simpa using hS.isHermitian.apply s r
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hM_sym j k, hS_sym k l, hM_sym l i]; ring
  · have hMdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
    have hMT : Mᵀ = M :=
      (Matrix.conjTranspose_eq_transpose_of_trivial M).symm.trans hM.isHermitian.eq
    have hMx : M *ᵥ x ≠ 0 := fun h ↦ hx <| by
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMdet] using congrArg (M⁻¹ *ᵥ ·) h
    have hpos : 0 < (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by simpa using hS.dotProduct_mulVec_pos hMx
    have hquad : star x ⬝ᵥ ((M * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
      calc star x ⬝ᵥ ((M * S * M) *ᵥ x)
        _ = x ⬝ᵥ (M *ᵥ (S *ᵥ (M *ᵥ x))) := by
          simp only [star_trivial, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (x ᵥ* M) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := Matrix.dotProduct_mulVec _ _ _
        _ = (x ᵥ* Mᵀ) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by rw [hMT]
        _ = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by rw [Matrix.vecMul_transpose]
    rwa [hquad]

/-- The node-potential precision matrix `Θ* = B* * SigmaX⁻¹ * B*` induced by reduced Laplacian `B`
and injection covariance `SigmaX`. -/
noncomputable def potentialPrecision {p : ℕ}
    (B SigmaX : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  B * SigmaX⁻¹ * B

/-- Definitional formula for `potentialPrecision`. -/
theorem potentialPrecision_def {p : ℕ} (B SigmaX : Matrix (Fin p) (Fin p) ℝ) :
    potentialPrecision B SigmaX = B * SigmaX⁻¹ * B := by rfl

/-- When `B` and `SigmaX` are positive definite, `potentialPrecision B SigmaX` is positive
definite. -/
theorem posDef_potentialPrecision {p : ℕ} {B SigmaX : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosDef) (hSigma : SigmaX.PosDef) :
    (potentialPrecision B SigmaX).PosDef :=
  posDef_conj_of_posDef hB hSigma.inv

/-- Inverse of `potentialPrecision B SigmaX`: `(B * SigmaX⁻¹ * B)⁻¹ = B⁻¹ * SigmaX * B⁻¹` for
positive definite `B` and `SigmaX`. -/
theorem inv_potentialPrecision {p : ℕ} {B SigmaX : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosDef) (hSigma : SigmaX.PosDef) :
    (potentialPrecision B SigmaX)⁻¹ = B⁻¹ * SigmaX * B⁻¹ := by
  have hBdet : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hSdet : IsUnit SigmaX.det := isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'
  refine Matrix.inv_eq_right_inv ?_
  calc (B * SigmaX⁻¹ * B) * (B⁻¹ * SigmaX * B⁻¹)
    _ = B * SigmaX⁻¹ * (B * B⁻¹) * SigmaX * B⁻¹ := by simp only [Matrix.mul_assoc]
    _ = B * (SigmaX⁻¹ * SigmaX) * B⁻¹ := by
      rw [Matrix.mul_nonsing_inv _ hBdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.nonsing_inv_mul _ hSdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hBdet]

/-- Distribution of the node potentials `Y = B⁻¹ X` when `X ~ 𝓝(0, SigmaX)`. -/
noncomputable def potentialLaw {p : ℕ}
    (B SigmaX : Matrix (Fin p) (Fin p) ℝ) : Measure (EuclideanSpace ℝ (Fin p)) :=
  (ProbabilityTheory.multivariateGaussian 0 SigmaX).map (fun x ↦ B⁻¹.toEuclideanLin x)

/-- Definitional formula for `potentialLaw`. -/
theorem potentialLaw_def {p : ℕ} (B SigmaX : Matrix (Fin p) (Fin p) ℝ) :
    potentialLaw B SigmaX =
      (ProbabilityTheory.multivariateGaussian 0 SigmaX).map (fun x ↦ B⁻¹.toEuclideanLin x) := by
  rfl

/-- For positive definite `B` and `SigmaX`, `Y = B⁻¹ X` has law `𝓝(0, (Θ*)⁻¹)` where
`Θ* = B * SigmaX⁻¹ * B`. -/
theorem potentialLaw_eq_multivariateGaussian {p : ℕ} {B SigmaX : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosDef) (hSigma : SigmaX.PosDef) :
    potentialLaw B SigmaX =
      ProbabilityTheory.multivariateGaussian 0 (potentialPrecision B SigmaX)⁻¹ := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin p)) hSigma.posSemidef B⁻¹ 0
  have hBinvT : (B⁻¹)ᵀ = B⁻¹ :=
    (Matrix.conjTranspose_eq_transpose_of_trivial (B⁻¹)).symm.trans hB.inv.isHermitian.eq
  have hcov : B⁻¹ * SigmaX * (B⁻¹)ᵀ = (potentialPrecision B SigmaX)⁻¹ := by
    rw [hBinvT, inv_potentialPrecision hB hSigma]
  simpa [potentialLaw_def, hcov] using hmap

/-- The covariance matrix of `potentialLaw B SigmaX` equals `(potentialPrecision B SigmaX)⁻¹`. -/
theorem covMatrix_potentialLaw {p : ℕ} {B SigmaX : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosDef) (hSigma : SigmaX.PosDef) :
    TauCeti.covMatrix (potentialLaw B SigmaX) =
      (potentialPrecision B SigmaX)⁻¹ := by
  rw [potentialLaw_eq_multivariateGaussian hB hSigma,
    TauCeti.Probability.covMatrix_multivariateGaussian 0
      (posDef_potentialPrecision hB hSigma).inv.posSemidef]

/-- Distribution of the transformed node potentials `Ỹ = M_X Y` where `M_X = SigmaX^{1/2}`. -/
noncomputable def whitenedPotentialLaw {p : ℕ}
    (B SigmaX : Matrix (Fin p) (Fin p) ℝ) : Measure (EuclideanSpace ℝ (Fin p)) :=
  (potentialLaw B SigmaX).map (fun y ↦ (Matrix.covSqrt SigmaX).toEuclideanLin y)

/-- Definitional formula for `whitenedPotentialLaw`. -/
theorem whitenedPotentialLaw_def {p : ℕ} (B SigmaX : Matrix (Fin p) (Fin p) ℝ) :
    whitenedPotentialLaw B SigmaX =
      (potentialLaw B SigmaX).map (fun y ↦ (Matrix.covSqrt SigmaX).toEuclideanLin y) := by
  rfl

/-- Law of `Ỹ = M_X Y`: a centered Gaussian with covariance `(M_X B⁻¹ M_X)^2`. -/
theorem whitenedPotentialLaw_eq_multivariateGaussian {p : ℕ} {B SigmaX : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosDef) (hSigma : SigmaX.PosDef) :
    whitenedPotentialLaw B SigmaX =
      ProbabilityTheory.multivariateGaussian 0
        ((Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX) *
          (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX)) := by
  rw [whitenedPotentialLaw_def, potentialLaw_eq_multivariateGaussian hB hSigma]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin p)) (posDef_potentialPrecision hB hSigma).inv.posSemidef
    (Matrix.covSqrt SigmaX) 0
  have hcov : Matrix.covSqrt SigmaX * (potentialPrecision B SigmaX)⁻¹ *
      (Matrix.covSqrt SigmaX)ᵀ =
      (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX) *
        (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX) := by
    rw [(Matrix.isSymm_covSqrt SigmaX).eq, inv_potentialPrecision hB hSigma]
    calc Matrix.covSqrt SigmaX * (B⁻¹ * SigmaX * B⁻¹) * Matrix.covSqrt SigmaX
      _ = Matrix.covSqrt SigmaX * (B⁻¹ * (Matrix.covSqrt SigmaX * Matrix.covSqrt SigmaX) * B⁻¹) *
            Matrix.covSqrt SigmaX := by rw [hSigma.posSemidef.covSqrt_mul_self]
      _ = (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX) *
            (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX) := by simp only [Matrix.mul_assoc]
  simpa [hcov] using hmap

/-- The covariance matrix of `Ỹ = M_X Y` satisfies
`Cov[Ỹ] = (M_X B⁻¹ M_X) * (M_X B⁻¹ M_X) ≻ 0`. -/
theorem covMatrix_whitenedPotentialLaw {p : ℕ} {B SigmaX : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosDef) (hSigma : SigmaX.PosDef) :
    TauCeti.covMatrix (whitenedPotentialLaw B SigmaX) =
      (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX) *
        (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX) := by
  have hR : (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX).PosDef :=
    posDef_conj_of_posDef hSigma.posDef_covSqrt hB.inv
  have hRR : (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX *
      (Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX)).PosDef := by
    simpa [Matrix.mul_one] using posDef_conj_of_posDef hR Matrix.PosDef.one
  rw [whitenedPotentialLaw_eq_multivariateGaussian hB hSigma,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 hRR.posSemidef]

/-- The inverse covariance (precision) matrix `Θ̃* = (Cov[Ỹ])⁻¹` of the transformed potential
vector `Ỹ = M_X Y`. -/
noncomputable def whitenedPrecision {p : ℕ}
    (B SigmaX : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (TauCeti.covMatrix (whitenedPotentialLaw B SigmaX))⁻¹

/-- Definitional formula for `whitenedPrecision`. -/
theorem whitenedPrecision_def {p : ℕ} (B SigmaX : Matrix (Fin p) (Fin p) ℝ) :
    whitenedPrecision B SigmaX =
      (TauCeti.covMatrix (whitenedPotentialLaw B SigmaX))⁻¹ := by
  rfl

/-- Explicit square factorization `Θ̃* = (M_X⁻¹ B M_X⁻¹)^2`. -/
theorem whitenedPrecision_eq_sq {p : ℕ} {B SigmaX : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosDef) (hSigma : SigmaX.PosDef) :
    whitenedPrecision B SigmaX =
      (Matrix.posDefInvSqrt SigmaX * B * Matrix.posDefInvSqrt SigmaX) *
        (Matrix.posDefInvSqrt SigmaX * B * Matrix.posDefInvSqrt SigmaX) := by
  have hBdet : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  rw [whitenedPrecision_def, covMatrix_whitenedPotentialLaw hB hSigma]
  set Q := Matrix.posDefInvSqrt SigmaX * B * Matrix.posDefInvSqrt SigmaX
  set R := Matrix.covSqrt SigmaX * B⁻¹ * Matrix.covSqrt SigmaX
  have hRQ : R * Q = 1 := by
    calc R * Q
      _ = Matrix.covSqrt SigmaX * B⁻¹ * (Matrix.covSqrt SigmaX * Matrix.posDefInvSqrt SigmaX) *
            B * Matrix.posDefInvSqrt SigmaX := by simp only [R, Q, Matrix.mul_assoc]
      _ = Matrix.covSqrt SigmaX * (B⁻¹ * B) * Matrix.posDefInvSqrt SigmaX := by
        rw [hSigma.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ hBdet, Matrix.mul_one, hSigma.covSqrt_mul_posDefInvSqrt]
  refine Matrix.inv_eq_right_inv ?_
  calc (R * R) * (Q * Q)
    _ = R * (R * Q) * Q := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hRQ, Matrix.mul_one, hRQ]

/-- For positive definite `B` and `SigmaX`, `whitenedPrecision B SigmaX` is positive definite. -/
theorem posDef_whitenedPrecision {p : ℕ} {B SigmaX : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosDef) (hSigma : SigmaX.PosDef) :
    (whitenedPrecision B SigmaX).PosDef := by
  rw [whitenedPrecision_eq_sq hB hSigma]
  have hQ : (Matrix.posDefInvSqrt SigmaX * B * Matrix.posDefInvSqrt SigmaX).PosDef :=
    posDef_conj_of_posDef hSigma.posDef_posDefInvSqrt hB
  simpa [Matrix.mul_one] using posDef_conj_of_posDef hQ Matrix.PosDef.one

/-- Uniqueness of the positive-definite square root gives `(Θ̃*)^{1/2} = M_X⁻¹ B* M_X⁻¹ ≻ 0`
for positive definite `B` and `SigmaX`. -/
theorem covSqrt_whitenedPrecision_eq {p : ℕ} {B SigmaX : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosDef) (hSigma : SigmaX.PosDef) :
    Matrix.covSqrt (whitenedPrecision B SigmaX) =
      Matrix.posDefInvSqrt SigmaX * B * Matrix.posDefInvSqrt SigmaX := by
  have hTheta := posDef_whitenedPrecision hB hSigma
  have hQ : (Matrix.posDefInvSqrt SigmaX * B * Matrix.posDefInvSqrt SigmaX).PosDef :=
    posDef_conj_of_posDef hSigma.posDef_posDefInvSqrt hB
  exact ((hTheta.posSemidef.eq_covSqrt_iff hQ.posSemidef).mpr
    (whitenedPrecision_eq_sq hB hSigma).symm).symm

/-- Exact recovery of `B` from `whitenedPrecision B SigmaX` and `M_X = Matrix.covSqrt SigmaX`:
`M_X * (Θ̃*)^{1/2} * M_X = B`. -/
theorem mul_covSqrt_whitenedPrecision_mul {p : ℕ} {B SigmaX : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosDef) (hSigma : SigmaX.PosDef) :
    Matrix.covSqrt SigmaX * Matrix.covSqrt (whitenedPrecision B SigmaX) *
        Matrix.covSqrt SigmaX = B := by
  rw [covSqrt_whitenedPrecision_eq hB hSigma]
  calc Matrix.covSqrt SigmaX * (Matrix.posDefInvSqrt SigmaX * B * Matrix.posDefInvSqrt SigmaX) *
        Matrix.covSqrt SigmaX
    _ = (Matrix.covSqrt SigmaX * Matrix.posDefInvSqrt SigmaX) * B *
          (Matrix.posDefInvSqrt SigmaX * Matrix.covSqrt SigmaX) := by simp only [Matrix.mul_assoc]
    _ = B := by
      rw [hSigma.covSqrt_mul_posDefInvSqrt, hSigma.posDefInvSqrt_mul_covSqrt,
        Matrix.one_mul, Matrix.mul_one]

/-- Statistical identifiability of a positive definite reduced Laplacian `B` from the node
potential law `potentialLaw B SigmaX` under known positive definite injection covariance `SigmaX`:
if `potentialLaw B₁ SigmaX = potentialLaw B₂ SigmaX`, then `B₁ = B₂`. -/
theorem eq_of_potentialLaw_eq {p : ℕ} {B₁ B₂ SigmaX : Matrix (Fin p) (Fin p) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) (hSigma : SigmaX.PosDef)
    (hlaw : potentialLaw B₁ SigmaX = potentialLaw B₂ SigmaX) :
    B₁ = B₂ := by
  have hw : whitenedPrecision B₁ SigmaX = whitenedPrecision B₂ SigmaX := by
    simp only [whitenedPrecision_def, whitenedPotentialLaw_def, hlaw]
  rw [← mul_covSqrt_whitenedPrecision_mul hB₁ hSigma,
    ← mul_covSqrt_whitenedPrecision_mul hB₂ hSigma, hw]

/-- Exact square-root difference identity for two networks with positive definite reduced
Laplacians `B₁, B₂` and known positive definite injection covariances `SigmaX₁, SigmaX₂`:
`B₂ - B₁ = M_{X₂} (Θ̃₂^*)^{1/2} M_{X₂} - M_{X₁} (Θ̃₁^*)^{1/2} M_{X₁}` where
`M_{Xᵢ} = Matrix.covSqrt SigmaXᵢ`. -/
theorem diffLaplacian_eq_exact_delta {p : ℕ}
    {B₁ B₂ SigmaX₁ SigmaX₂ : Matrix (Fin p) (Fin p) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) (hSigma₁ : SigmaX₁.PosDef) (hSigma₂ : SigmaX₂.PosDef) :
    B₂ - B₁ =
      Matrix.covSqrt SigmaX₂ * Matrix.covSqrt (whitenedPrecision B₂ SigmaX₂) *
          Matrix.covSqrt SigmaX₂ -
        Matrix.covSqrt SigmaX₁ * Matrix.covSqrt (whitenedPrecision B₁ SigmaX₁) *
          Matrix.covSqrt SigmaX₁ := by
  rw [mul_covSqrt_whitenedPrecision_mul hB₂ hSigma₂,
    mul_covSqrt_whitenedPrecision_mul hB₁ hSigma₁]

/-- Loss of sparsity under squaring: on the connected 4-node path graph `0 — 1 — 2 — 3` (`p = 3`)
with unit edge weights and identity injection covariance `SigmaX = 1`, the reduced Laplacian `B`
has `B 0 2 = 0` (nodes `1` and `3` are non-adjacent), whereas the potential precision matrix
`potentialPrecision B 1 = B ^ 2` has `potentialPrecision B 1 0 2 = 1 ≠ 0`. -/
theorem exists_sparse_reducedLaplacian_nonsparse_potentialPrecision :
    ∃ (G : SimpleGraph (Fin 4)) (a : Matrix (Fin 4) (Fin 4) ℝ),
      G.Connected ∧ a.IsSymm ∧ (∀ u v, 0 ≤ a u v) ∧ (∀ u v, G.Adj u v → 0 < a u v) ∧
        (∀ u v, u ≠ v → (G.Adj u v ↔ a u v ≠ 0)) ∧
        reducedLaplacian a 0 2 = 0 ∧
        potentialPrecision (reducedLaplacian a) 1 0 2 ≠ 0 := by
  let a : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun u v ↦ if u.val + 1 = v.val ∨ v.val + 1 = u.val then 1 else 0
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun u v ↦ u.val + 1 = v.val
  have ha_sym : a.IsSymm := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [a]
  have ha_nonneg : ∀ u v, 0 ≤ a u v := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> simp [a]
  have hadj_iff : ∀ u v : Fin 4, G.Adj u v ↔ (u.val + 1 = v.val ∨ v.val + 1 = u.val) := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [G, SimpleGraph.fromRel_adj]
  have ha_pos : ∀ u v, G.Adj u v → 0 < a u v := fun u v huv ↦ by
    rw [hadj_iff] at huv
    simp [a, huv]
  have ha_supp : ∀ u v, u ≠ v → (G.Adj u v ↔ a u v ≠ 0) := fun u v _ ↦ by
    fin_cases u <;> fin_cases v <;> simp [a, G, SimpleGraph.fromRel_adj]
  have h01 : G.Adj 0 1 := by rw [hadj_iff]; simp
  have h12 : G.Adj 1 2 := by rw [hadj_iff]; simp
  have h23 : G.Adj 2 3 := by rw [hadj_iff]; simp
  have hr0 : ∀ v : Fin 4, G.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  have hconn : G.Connected := SimpleGraph.Connected.mk fun u v ↦ (hr0 u).symm.trans (hr0 v)
  have hB02 : reducedLaplacian a 0 2 = 0 := by
    rw [reducedLaplacian_apply_of_ne a (by decide)]
    simp [a]
  have hTheta02 : potentialPrecision (reducedLaplacian a) 1 0 2 ≠ 0 := by
    have hinv1 : (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.one_mul 1)
    rw [potentialPrecision_def, hinv1, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_three]
    have h01' : reducedLaplacian a 0 1 = -1 := by
      rw [reducedLaplacian_apply_of_ne a (by decide)]; simp [a]
    have h12' : reducedLaplacian a 1 2 = -1 := by
      rw [reducedLaplacian_apply_of_ne a (by decide)]; simp [a]
    rw [hB02, h01', h12']
    norm_num
  exact ⟨G, a, hconn, ha_sym, ha_nonneg, ha_pos, ha_supp, hB02, hTheta02⟩

/-! ### 2. Unknown and Structured Injection Covariances -/

private lemma covSqrt_diagonal_pos {p : ℕ} {d : Fin p → ℝ} (hd : ∀ i, 0 < d i) :
    Matrix.covSqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  have hS : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  have hD : (Matrix.diagonal (fun i ↦ Real.sqrt (d i))).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ Real.sqrt_pos.mpr (hd i)
  refine ((hS.posSemidef.eq_covSqrt_iff hD.posSemidef).mpr ?_).symm
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Real.mul_self_sqrt (hd i).le]
  · simp [hij]

private lemma posDefInvSqrt_diagonal_pos {p : ℕ} {d : Fin p → ℝ} (hd : ∀ i, 0 < d i) :
    Matrix.posDefInvSqrt (Matrix.diagonal d) =
      Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
  rw [Matrix.posDefInvSqrt_def, covSqrt_diagonal_pos hd]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  by_cases hij : i = j
  · subst hij; simp [(Real.sqrt_pos.mpr (hd i)).ne']
  · simp [hij]

/-- When `SigmaX = Matrix.diagonal d` with `∀ i, 0 < d i` and `B` is positive definite,
`(Θ̃*)^{1/2}` has the exact same entrywise zero/nonzero support as `B`. -/
theorem covSqrt_whitenedPrecision_eq_zero_iff_of_diagonal {p : ℕ}
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosDef) {d : Fin p → ℝ} (hd : ∀ i, 0 < d i)
    (j k : Fin p) :
    Matrix.covSqrt (whitenedPrecision B (Matrix.diagonal d)) j k = 0 ↔ B j k = 0 := by
  have hSigma : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
  rw [covSqrt_whitenedPrecision_eq hB hSigma, posDefInvSqrt_diagonal_pos hd]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hj : (Real.sqrt (d j))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hd j)).ne'
  have hk : (Real.sqrt (d k))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hd k)).ne'
  rw [mul_assoc, mul_eq_zero, mul_eq_zero]; simp [hj, hk]

/-- When `SigmaX = (σ ^ 2) • 1` with `0 < σ` and `B` is positive definite, the untransformed
precision square root satisfies `(Θ*)^{1/2} = σ⁻¹ • B` and preserves the exact entrywise support
of `B`. -/
theorem covSqrt_potentialPrecision_eq_of_scalar {p : ℕ}
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosDef) {σ : ℝ} (hσ : 0 < σ) :
    Matrix.covSqrt (potentialPrecision B ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))) =
      σ⁻¹ • B := by
  have hdiag : (σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal (fun _ ↦ σ ^ 2) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hSigma : ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
    rw [hdiag]; exact Matrix.PosDef.diagonal fun _ ↦ sq_pos_of_pos hσ
  have hTheta := posDef_potentialPrecision hB hSigma
  have hscaled : (σ⁻¹ • B).PosDef := hB.smul (inv_pos.mpr hσ)
  refine ((hTheta.posSemidef.eq_covSqrt_iff hscaled.posSemidef).mpr ?_).symm
  have hinv : ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      (σ⁻¹ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hσ.ne']
    · simp [hij]
  rw [potentialPrecision_def, hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  congr 1; ring

/-- Under equal isotropic injection covariances `SigmaX₁ = SigmaX₂ = σ^2 • 1` (`0 < σ`), the
direct difference `(Θ₂^*)^{1/2} - (Θ₁^*)^{1/2}` equals `σ⁻¹ • (B₂ - B₁)` and has the exact same
zero/nonzero sparsity pattern as `B₂ - B₁`. -/
theorem sub_covSqrt_potentialPrecision_eq_of_scalar {p : ℕ}
    {B₁ B₂ : Matrix (Fin p) (Fin p) ℝ} (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {σ : ℝ} (hσ : 0 < σ) :
    Matrix.covSqrt (potentialPrecision B₂ ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))) -
        Matrix.covSqrt (potentialPrecision B₁ ((σ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))) =
      σ⁻¹ • (B₂ - B₁) := by
  rw [covSqrt_potentialPrecision_eq_of_scalar hB₂ hσ,
    covSqrt_potentialPrecision_eq_of_scalar hB₁ hσ, smul_sub]

end DifferentialModel

end Papers.arxiv_2302_00002
