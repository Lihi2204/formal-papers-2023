module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth D. Axen, "Efficiently generating
   inverse-Wishart matrices and their Cholesky factors", arXiv:2310.15884 (v1),
   https://arxiv.org/abs/2310.15884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Coordinates
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Jacobian
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Topology
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Cholesky
public import TauCeti.Probability.Distributions.Wishart.Inverse.Basic
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Cholesky Parameterizations of the Wishart and Inverse-Wishart Distributions

This module formalizes the upper-triangular Cholesky factorization, its coordinate system and
Jacobian determinant, and the Cholesky-Wishart and Cholesky-inverse-Wishart distributions and
densities from Seth D. Axen, *Efficiently generating inverse-Wishart matrices and their Cholesky
factors* (`arXiv:2310.15884v1`).

While `TauCeti` develops Cholesky factorization in lower-triangular form ($A = L L^\top$), the
paper works with the upper-triangular Cholesky factor $U$ satisfying $A = U^\top U$ and
$u_{ii} > 0$. Matrix transposition provides an equivalence between lower-triangular and
upper-triangular positive-diagonal matrices and a measure-preserving continuous linear equivalence
between the lower-triangular coordinate space `TauCeti.lowerTriangle m → ℝ` and the
upper-triangular coordinate space `TauCeti.upperTriangle m → ℝ`.

## Main declarations

* `Papers.arxiv_2310_15884.PosDiagUpperTriangular`: upper-triangular real $m \times m$ matrices
  with positive diagonal entries.
* `Papers.arxiv_2310_15884.posDiagLowerEquivUpper`: the transposition equivalence between
  `TauCeti.PosDiagLowerTriangular m` and `PosDiagUpperTriangular m`.
* `Papers.arxiv_2310_15884.upperCholesky`, `upperCholeskyReconstruction`, `upperCholeskyEquiv`:
  the upper-triangular Cholesky factorization $A = U^\top U$ and its equivalence with the
  positive-definite cone `TauCeti.PosDefMatrix m`.
* `Papers.arxiv_2310_15884.upperLowerCoordinatesEquiv`: the measure-preserving coordinate
  equivalence `(TauCeti.upperTriangle m → ℝ) ≃L[ℝ] (TauCeti.lowerTriangle m → ℝ)`.
* `Papers.arxiv_2310_15884.upperTriangleMatrix`, `upperTriangleGram`, `posDiagUpperRegion`,
  `choleskyUpperCoordinates`: upper-triangular matrix construction, Gram reconstruction
  $U \mapsto U^\top U$, the positive-diagonal region, and upper Cholesky coordinate extraction.
* `Papers.arxiv_2310_15884.det_fderiv_upperCholeskyReconstructionCoordinates`,
  `abs_det_fderiv_upperCholeskyReconstructionCoordinates`, `map_upperCholesky_symmetricLebesgue`:
  the Jacobian determinant $2^m \prod_{j=1}^m t_{jj}^{m+1-j}$ of upper Cholesky reconstruction
  $T \mapsto T^\top T$ and the induced change of variables on `TauCeti.symmetricLebesgue m`.
* `Papers.arxiv_2310_15884.wishartPDFReal_eq_const_mul_kernel`,
  `inverseWishartPDFReal_eq_const_mul_kernel`: explicit factorization of the Wishart and
  inverse-Wishart densities into their normalizing constants and unnormalized kernels.
* `Papers.arxiv_2310_15884.trace_inv_cholesky_mul_cholesky_eq_frobenius_norm_sq`,
  `trace_cholesky_mul_inv_cholesky_eq_frobenius_norm_sq`: the cyclic-trace Frobenius-norm identities
  $\mathrm{tr}((U_\Sigma^\top U_\Sigma)^{-1} U_A^\top U_A) = \lVert U_A U_\Sigma^{-1} \rVert^2$ and
  $\mathrm{tr}(U_\Omega^\top U_\Omega (U_B^\top U_B)^{-1}) = \lVert U_\Omega U_B^{-1} \rVert^2$.
* `Papers.arxiv_2310_15884.cholWishartMeasure`, `cholWishartPDFReal`, `cholWishartPDF`,
  `cholWishartMeasure_eq_withDensity`: the Cholesky-Wishart distribution
  $\mathrm{chol}\mathcal{W}_m(n, U_\Sigma)$ and its density theorem.
* `Papers.arxiv_2310_15884.cholInvWishartMeasure`, `cholInvWishartPDFReal`, `cholInvWishartPDF`,
  `cholInvWishartMeasure_eq_withDensity`: the Cholesky-inverse-Wishart distribution
  $\mathrm{chol}\mathcal{W}^{-1}_m(n, U_\Omega)$ and its density theorem.

## Source correspondence

* Section 1, Key definitions and notation: `PosDiagUpperTriangular`, `upperCholesky`,
  `transpose_upperCholesky_mul_self`, `eq_upperCholesky_of_transpose_mul_self_eq`,
  `frobenius_norm_sq_eq_trace_transpose_mul`, `frobenius_norm_sq_eq_trace_mul_transpose`,
  `frobenius_norm_eq_sqrt_trace_transpose_mul`.
* Section 1, Change of variables: `map_choleskyUpperCoordinates_comap_withDensity`.
* Section 1, Equation `\label{wishartdensity}`: `wishartPDFReal_eq_const_mul_kernel`.
* Section 1, Equation `\label{invwishartdensity}`: `inverseWishartPDFReal_eq_const_mul_kernel`.
* Section 2, Theorem `\label{thm:choleskydetjac}` and Equation `\label{eq:choleskydetjac}`:
  `det_fderiv_upperCholeskyReconstructionCoordinates`,
  `abs_det_fderiv_upperCholeskyReconstructionCoordinates`,
  `map_upperCholesky_symmetricLebesgue`,
  `setLIntegral_posDef_upperCholesky_symmetricLebesgue`.
* Section 2, Theorem `\label{thm:cholwishartdensity}` and Equation `\label{eq:cholwishartdensity}`:
  `cholWishartMeasure`, `cholWishartPDFReal`, `cholWishartPDF`,
  `upperCholeskyJacobian_mul_wishartPDFReal_eq_cholWishartPDFReal`,
  `cholWishartMeasure_eq_withDensity`.
* Section 2, Equation `\label{cholinvwishartdensity}`:
  `cholInvWishartMeasure`, `cholInvWishartPDFReal`, `cholInvWishartPDF`,
  `upperCholeskyJacobian_mul_inverseWishartPDFReal_eq_cholInvWishartPDFReal`,
  `cholInvWishartMeasure_eq_withDensity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2310_15884

/-! ### Frobenius norm and trace identities -/

/-- The squared Frobenius norm of a real matrix is the trace of `Mᵀ * M`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [← real_inner_self_eq_norm_sq M, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The squared Frobenius norm of a real matrix is the trace of `M * Mᵀ`. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = (M * Mᵀ).trace := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.trace_mul_comm]

/-- The Frobenius norm of a real matrix is the square root of the trace of `Mᵀ * M`. -/
theorem frobenius_norm_eq_sqrt_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖M‖ = Real.sqrt (Mᵀ * M).trace := by
  rw [← frobenius_norm_sq_eq_trace_transpose_mul, Real.sqrt_sq (norm_nonneg M)]

/-- The cyclic-trace Frobenius-norm identity used to simplify the Wishart exponential kernel in
Cholesky parameters:
$\mathrm{tr}((U_S^\top U_S)^{-1} (U_A^\top U_A)) = \lVert U_A U_S^{-1} \rVert^2$. -/
theorem trace_inv_cholesky_mul_cholesky_eq_frobenius_norm_sq {m : ℕ}
    (U_S U_A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.trace ((U_Sᵀ * U_S)⁻¹ * (U_Aᵀ * U_A)) = ‖U_A * U_S⁻¹‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.mul_inv_rev,
    ← Matrix.transpose_nonsing_inv]
  calc
    Matrix.trace ((U_S⁻¹ * (U_S⁻¹)ᵀ) * (U_Aᵀ * U_A))
      = Matrix.trace (U_S⁻¹ * ((U_S⁻¹)ᵀ * U_Aᵀ * U_A)) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (((U_S⁻¹)ᵀ * U_Aᵀ * U_A) * U_S⁻¹) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((U_S⁻¹)ᵀ * U_Aᵀ * (U_A * U_S⁻¹)) := by
          simp only [Matrix.mul_assoc]

/-- The cyclic-trace Frobenius-norm identity used to simplify the inverse-Wishart exponential kernel
in Cholesky parameters:
$\mathrm{tr}((U_\Omega^\top U_\Omega) (U_B^\top U_B)^{-1}) = \lVert U_\Omega U_B^{-1} \rVert^2$. -/
theorem trace_cholesky_mul_inv_cholesky_eq_frobenius_norm_sq {m : ℕ}
    (U_Ω U_B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.trace ((U_Ωᵀ * U_Ω) * (U_Bᵀ * U_B)⁻¹) = ‖U_Ω * U_B⁻¹‖ ^ 2 := by
  rw [Matrix.trace_mul_comm, trace_inv_cholesky_mul_cholesky_eq_frobenius_norm_sq U_B U_Ω]

/-! ### Upper-triangular Cholesky factors -/

/-- Upper-triangular real $m \times m$ matrices whose diagonal entries are positive. -/
abbrev PosDiagUpperTriangular (m : ℕ) :=
  {U : Matrix (Fin m) (Fin m) ℝ // U.IsUpperTriangular ∧ ∀ i, 0 < U i i}

namespace PosDiagUpperTriangular

variable {m : ℕ} (U : PosDiagUpperTriangular m)

/-- The determinant of a positive-diagonal upper-triangular matrix is the product of its diagonal
entries. -/
theorem det_eq_prod_diag : U.1.det = ∏ i : Fin m, U.1 i i :=
  Matrix.det_of_isUpperTriangular U.2.1

/-- The determinant of a positive-diagonal upper-triangular matrix is strictly positive. -/
theorem det_pos : 0 < U.1.det := by
  rw [U.det_eq_prod_diag]
  exact Finset.prod_pos fun i _ ↦ U.2.2 i

/-- The determinant of a positive-diagonal upper-triangular matrix is a unit. -/
theorem isUnit_det : IsUnit U.1.det :=
  isUnit_iff_ne_zero.2 U.det_pos.ne'

/-- A positive-diagonal upper-triangular matrix has linearly independent columns (`mulVec` is
injective). -/
theorem mulVec_injective : Function.Injective U.1.mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det U.1).2 U.isUnit_det)

/-- The Gram matrix $U^\top U$ of a positive-diagonal upper-triangular matrix is symmetric. -/
theorem isSelfAdjoint_transpose_mul_self : IsSelfAdjoint (U.1ᵀ * U.1) := by
  have h := Matrix.isHermitian_conjTranspose_mul_self U.1
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact Matrix.isHermitian_iff_isSelfAdjoint.1 h

/-- The Gram matrix $U^\top U$ of a positive-diagonal upper-triangular matrix is positive
definite. -/
theorem posDef_transpose_mul_self : (U.1ᵀ * U.1).PosDef := by
  have h := Matrix.PosDef.conjTranspose_mul_self U.1 U.mulVec_injective
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- The determinant of the Gram matrix $U^\top U$ is the square of the determinant of $U$. -/
theorem det_transpose_mul_self : (U.1ᵀ * U.1).det = U.1.det ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_transpose, sq]

end PosDiagUpperTriangular

/-- Matrix transposition identifies positive-diagonal lower-triangular matrices with
positive-diagonal upper-triangular matrices. -/
def posDiagLowerEquivUpper (m : ℕ) :
    TauCeti.PosDiagLowerTriangular m ≃ PosDiagUpperTriangular m where
  toFun L := ⟨L.1ᵀ, L.2.1.transpose, fun i ↦ L.2.2 i⟩
  invFun U := ⟨U.1ᵀ, U.2.1.transpose, fun i ↦ U.2.2 i⟩
  left_inv L := Subtype.ext (Matrix.transpose_transpose L.1)
  right_inv U := Subtype.ext (Matrix.transpose_transpose U.1)

@[simp]
theorem coe_posDiagLowerEquivUpper {m : ℕ} (L : TauCeti.PosDiagLowerTriangular m) :
    (posDiagLowerEquivUpper m L).1 = L.1ᵀ :=
  (rfl)

@[simp]
theorem coe_posDiagLowerEquivUpper_symm {m : ℕ} (U : PosDiagUpperTriangular m) :
    ((posDiagLowerEquivUpper m).symm U).1 = U.1ᵀ :=
  (rfl)

/-- The upper-triangular Cholesky factor of a positive-definite real symmetric matrix $A$, defined
as the transpose of its lower-triangular Cholesky factor. -/
def upperCholesky {m : ℕ} (A : TauCeti.PosDefMatrix m) : PosDiagUpperTriangular m :=
  posDiagLowerEquivUpper m (TauCeti.cholesky A)

/-- The underlying matrix of `upperCholesky A` is the transpose of `(TauCeti.cholesky A).1`. -/
theorem coe_upperCholesky {m : ℕ} (A : TauCeti.PosDefMatrix m) :
    (upperCholesky A).1 = (TauCeti.cholesky A).1ᵀ :=
  (rfl)

/-- A positive-definite matrix $A$ factors as $U^\top U$, where $U$ is its upper Cholesky
factor. -/
@[simp]
theorem transpose_upperCholesky_mul_self {m : ℕ} (A : TauCeti.PosDefMatrix m) :
    ((upperCholesky A).1)ᵀ * (upperCholesky A).1 = (A.1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [coe_upperCholesky, Matrix.transpose_transpose, TauCeti.cholesky_mul_transpose]

/-- Uniqueness of the upper Cholesky factor: any positive-diagonal upper-triangular matrix $U$
satisfying $U^\top U = A$ is equal to `upperCholesky A`. -/
theorem eq_upperCholesky_of_transpose_mul_self_eq {m : ℕ} (A : TauCeti.PosDefMatrix m)
    (U : PosDiagUpperTriangular m)
    (hU : U.1ᵀ * U.1 = (A.1 : Matrix (Fin m) (Fin m) ℝ)) : U = upperCholesky A := by
  apply (posDiagLowerEquivUpper m).symm.injective
  rw [upperCholesky, Equiv.symm_apply_apply]
  exact TauCeti.eq_cholesky_of_mul_transpose_self_eq A ((posDiagLowerEquivUpper m).symm U)
    (by simpa using hU)

/-- Reconstruct a positive-definite symmetric matrix $U^\top U$ from a positive-diagonal
upper-triangular factor $U$. -/
def upperCholeskyReconstruction {m : ℕ} (U : PosDiagUpperTriangular m) :
    TauCeti.PosDefMatrix m :=
  TauCeti.choleskyReconstruction ((posDiagLowerEquivUpper m).symm U)

/-- The matrix underlying `upperCholeskyReconstruction U` is $U^\top U$. -/
@[simp]
theorem upperCholeskyReconstruction_coe {m : ℕ} (U : PosDiagUpperTriangular m) :
    ((upperCholeskyReconstruction U).1 : Matrix (Fin m) (Fin m) ℝ) = U.1ᵀ * U.1 := by
  simp [upperCholeskyReconstruction]

/-- Reconstructing a positive-definite matrix from its upper Cholesky factor recovers the original
matrix. -/
@[simp]
theorem upperCholeskyReconstruction_upperCholesky {m : ℕ} (A : TauCeti.PosDefMatrix m) :
    upperCholeskyReconstruction (upperCholesky A) = A := by
  simp [upperCholeskyReconstruction, upperCholesky]

/-- Taking the upper Cholesky factor of $U^\top U$ recovers the positive-diagonal upper-triangular
factor $U$. -/
@[simp]
theorem upperCholesky_upperCholeskyReconstruction {m : ℕ} (U : PosDiagUpperTriangular m) :
    upperCholesky (upperCholeskyReconstruction U) = U := by
  simp [upperCholeskyReconstruction, upperCholesky]

/-- Upper Cholesky factorization as an equivalence between positive-definite symmetric matrices and
positive-diagonal upper-triangular matrices. -/
def upperCholeskyEquiv {m : ℕ} : TauCeti.PosDefMatrix m ≃ PosDiagUpperTriangular m where
  toFun := upperCholesky
  invFun := upperCholeskyReconstruction
  left_inv := upperCholeskyReconstruction_upperCholesky
  right_inv := upperCholesky_upperCholeskyReconstruction

@[simp]
theorem upperCholeskyEquiv_apply {m : ℕ} (A : TauCeti.PosDefMatrix m) :
    upperCholeskyEquiv A = upperCholesky A :=
  (rfl)

@[simp]
theorem upperCholeskyEquiv_symm_apply {m : ℕ} (U : PosDiagUpperTriangular m) :
    upperCholeskyEquiv.symm U = upperCholeskyReconstruction U :=
  (rfl)

/-! ### Upper-triangular coordinates and Gram map -/

variable (m : ℕ)

/-- The continuous linear equivalence between upper-triangular and lower-triangular coordinate
vectors induced by transposing matrix indices `(i, j) ↔ (j, i)`. -/
def upperLowerCoordinatesEquiv :
    (TauCeti.upperTriangle m → ℝ) ≃L[ℝ] (TauCeti.lowerTriangle m → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.funCongrLeft ℝ ℝ (TauCeti.lowerTriangleEquivUpperTriangle m))

variable {m}

@[simp]
theorem upperLowerCoordinatesEquiv_apply (x : TauCeti.upperTriangle m → ℝ)
    (ij : TauCeti.lowerTriangle m) :
    upperLowerCoordinatesEquiv m x ij = x ⟨(ij.1.2, ij.1.1), ij.2⟩ := by
  change x (TauCeti.lowerTriangleEquivUpperTriangle m ij) = _
  congr 1
  exact Subtype.ext (TauCeti.lowerTriangleEquivUpperTriangle_apply_coe m ij)

@[simp]
theorem upperLowerCoordinatesEquiv_symm_apply (y : TauCeti.lowerTriangle m → ℝ)
    (ij : TauCeti.upperTriangle m) :
    (upperLowerCoordinatesEquiv m).symm y ij = y ⟨(ij.1.2, ij.1.1), ij.2⟩ := by
  change y ((TauCeti.lowerTriangleEquivUpperTriangle m).symm ij) = _
  congr 1
  rw [Equiv.symm_apply_eq]
  exact (Subtype.ext
    (TauCeti.lowerTriangleEquivUpperTriangle_apply_coe m ⟨(ij.1.2, ij.1.1), ij.2⟩)).symm

/-- On diagonal positions, `upperLowerCoordinatesEquiv` leaves coordinates unchanged. -/
theorem upperLowerCoordinatesEquiv_diag (x : TauCeti.upperTriangle m → ℝ) (i : Fin m) :
    upperLowerCoordinatesEquiv m x ⟨(i, i), le_rfl⟩ = x ⟨(i, i), le_rfl⟩ :=
  upperLowerCoordinatesEquiv_apply x ⟨(i, i), le_rfl⟩

/-- On diagonal positions, `(upperLowerCoordinatesEquiv m).symm` leaves coordinates unchanged. -/
theorem upperLowerCoordinatesEquiv_symm_diag (y : TauCeti.lowerTriangle m → ℝ) (i : Fin m) :
    (upperLowerCoordinatesEquiv m).symm y ⟨(i, i), le_rfl⟩ = y ⟨(i, i), le_rfl⟩ :=
  upperLowerCoordinatesEquiv_symm_apply y ⟨(i, i), le_rfl⟩

/-- The measurable equivalence induced by `upperLowerCoordinatesEquiv`. -/
def upperLowerCoordinatesMeasurableEquiv (m : ℕ) :
    (TauCeti.upperTriangle m → ℝ) ≃ᵐ (TauCeti.lowerTriangle m → ℝ) :=
  (upperLowerCoordinatesEquiv m).toHomeomorph.toMeasurableEquiv

@[simp]
theorem upperLowerCoordinatesMeasurableEquiv_coe (m : ℕ) :
    (upperLowerCoordinatesMeasurableEquiv m :
        (TauCeti.upperTriangle m → ℝ) → (TauCeti.lowerTriangle m → ℝ)) =
      upperLowerCoordinatesEquiv m :=
  (rfl)

@[simp]
theorem upperLowerCoordinatesMeasurableEquiv_symm_coe (m : ℕ) :
    ((upperLowerCoordinatesMeasurableEquiv m).symm :
        (TauCeti.lowerTriangle m → ℝ) → (TauCeti.upperTriangle m → ℝ)) =
      (upperLowerCoordinatesEquiv m).symm :=
  (rfl)

/-- Relabelling upper-triangular coordinates to lower-triangular coordinates preserves product
Lebesgue measure. -/
theorem measurePreserving_upperLowerCoordinatesEquiv (m : ℕ) :
    MeasurePreserving (upperLowerCoordinatesEquiv m) volume volume := by
  have hfun : (upperLowerCoordinatesEquiv m :
        (TauCeti.upperTriangle m → ℝ) → (TauCeti.lowerTriangle m → ℝ)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : TauCeti.upperTriangle m ↦ ℝ)
        (TauCeti.lowerTriangleEquivUpperTriangle m)).symm := by
    funext y ij
    exact (Equiv.piCongrLeft_symm_apply (P := fun _ : TauCeti.upperTriangle m ↦ ℝ)
      (e := TauCeti.lowerTriangleEquivUpperTriangle m) y ij).symm
  rw [hfun]
  exact (volume_measurePreserving_piCongrLeft (fun _ : TauCeti.upperTriangle m ↦ ℝ)
    (TauCeti.lowerTriangleEquivUpperTriangle m)).symm _

/-- Relabelling lower-triangular coordinates to upper-triangular coordinates preserves product
Lebesgue measure. -/
theorem measurePreserving_upperLowerCoordinatesEquiv_symm (m : ℕ) :
    MeasurePreserving (upperLowerCoordinatesEquiv m).symm volume volume :=
  (measurePreserving_upperLowerCoordinatesEquiv m).symm
    (upperLowerCoordinatesMeasurableEquiv m)

/-- The upper-triangular matrix whose on-or-above-diagonal entries are prescribed by `x` and whose
entries below the diagonal vanish. -/
def upperTriangleMatrix (m : ℕ) :
    (TauCeti.upperTriangle m → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun x := Matrix.of fun i j ↦ if h : i ≤ j then x ⟨(i, j), h⟩ else 0
  map_add' x y := by ext i j; by_cases h : i ≤ j <;> simp [h]
  map_smul' c x := by ext i j; by_cases h : i ≤ j <;> simp [h]

@[simp]
theorem upperTriangleMatrix_apply_of_le (x : TauCeti.upperTriangle m → ℝ) {i j : Fin m}
    (h : i ≤ j) :
    upperTriangleMatrix m x i j = x ⟨(i, j), h⟩ :=
  dite_eq_left h

@[simp]
theorem upperTriangleMatrix_apply_of_lt (x : TauCeti.upperTriangle m → ℝ) {i j : Fin m}
    (h : j < i) :
    upperTriangleMatrix m x i j = 0 :=
  dite_eq_right (not_le.2 h)

/-- Every matrix in the range of `upperTriangleMatrix m` is upper triangular. -/
theorem isUpperTriangular_upperTriangleMatrix (x : TauCeti.upperTriangle m → ℝ) :
    (upperTriangleMatrix m x).IsUpperTriangular :=
  fun _ _ h ↦ upperTriangleMatrix_apply_of_lt x h

/-- An upper-triangular matrix is reconstructed from its on-or-above-diagonal entries. -/
@[simp]
theorem upperTriangleMatrix_entries {U : Matrix (Fin m) (Fin m) ℝ} (hU : U.IsUpperTriangular) :
    upperTriangleMatrix m (fun ij ↦ U ij.1.1 ij.1.2) = U := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases h : i ≤ j
  · exact upperTriangleMatrix_apply_of_le _ h
  · rw [upperTriangleMatrix_apply_of_lt _ (not_le.1 h)]
    exact (hU (not_le.1 h)).symm

/-- The transpose of `upperTriangleMatrix m x` is the lower-triangular matrix of the transposed
coordinates `upperLowerCoordinatesEquiv m x`. -/
theorem transpose_upperTriangleMatrix (x : TauCeti.upperTriangle m → ℝ) :
    (upperTriangleMatrix m x)ᵀ =
      TauCeti.lowerTriangleMatrix m (upperLowerCoordinatesEquiv m x) := by
  ext i j
  by_cases h : j ≤ i
  · rw [Matrix.transpose_apply, upperTriangleMatrix_apply_of_le x h,
      TauCeti.lowerTriangleMatrix_apply_of_le _ h, upperLowerCoordinatesEquiv_apply]
  · have hlt : i < j := not_le.1 h
    rw [Matrix.transpose_apply, upperTriangleMatrix_apply_of_lt x hlt,
      TauCeti.lowerTriangleMatrix_apply_of_lt _ hlt]

/-- `upperTriangleMatrix m x` is the transpose of the lower-triangular matrix of
`upperLowerCoordinatesEquiv m x`. -/
theorem upperTriangleMatrix_eq_transpose_lowerTriangleMatrix (x : TauCeti.upperTriangle m → ℝ) :
    upperTriangleMatrix m x =
      (TauCeti.lowerTriangleMatrix m (upperLowerCoordinatesEquiv m x))ᵀ := by
  rw [← transpose_upperTriangleMatrix, Matrix.transpose_transpose]

/-- The determinant of `upperTriangleMatrix m x` is the product of its diagonal coordinates. -/
@[simp]
theorem det_upperTriangleMatrix (x : TauCeti.upperTriangle m → ℝ) :
    (upperTriangleMatrix m x).det = ∏ i : Fin m, x ⟨(i, i), le_rfl⟩ := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_upperTriangleMatrix x)]
  exact Finset.prod_congr rfl fun i _ ↦ upperTriangleMatrix_apply_of_le x le_rfl

/-- The squared Frobenius norm of `upperTriangleMatrix m x` is the sum of the squares of its
upper-triangular coordinates. -/
theorem frobenius_norm_sq_upperTriangleMatrix (x : TauCeti.upperTriangle m → ℝ) :
    ‖upperTriangleMatrix m x‖ ^ 2 = ∑ ij : TauCeti.upperTriangle m, x ij ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul,
    upperTriangleMatrix_eq_transpose_lowerTriangleMatrix, Matrix.transpose_transpose,
    TauCeti.trace_lowerTriangleMatrix_mul_transpose]
  exact Fintype.sum_equiv (TauCeti.lowerTriangleEquivUpperTriangle m) _ _ fun _ ↦ rfl

theorem continuous_upperTriangleMatrix :
    Continuous fun x : TauCeti.upperTriangle m → ℝ ↦ upperTriangleMatrix m x :=
  (upperTriangleMatrix m).continuous_of_finiteDimensional

/-- The open region of upper-triangular coordinate vectors whose diagonal entries are strictly
positive. -/
def posDiagUpperRegion (m : ℕ) : Set (TauCeti.upperTriangle m → ℝ) :=
  {x | ∀ i : Fin m, 0 < x ⟨(i, i), le_rfl⟩}

theorem posDiagUpperRegion_def (m : ℕ) :
    posDiagUpperRegion m =
      {x : TauCeti.upperTriangle m → ℝ | ∀ i : Fin m, 0 < x ⟨(i, i), le_rfl⟩} :=
  (rfl)

@[simp]
theorem mem_posDiagUpperRegion {x : TauCeti.upperTriangle m → ℝ} :
    x ∈ posDiagUpperRegion m ↔ ∀ i : Fin m, 0 < x ⟨(i, i), le_rfl⟩ :=
  Iff.rfl

/-- `upperLowerCoordinatesEquiv` maps `posDiagUpperRegion` onto `TauCeti.posDiagLowerRegion`. -/
theorem upperLowerCoordinatesEquiv_mem_posDiagLowerRegion {x : TauCeti.upperTriangle m → ℝ} :
    upperLowerCoordinatesEquiv m x ∈ TauCeti.posDiagLowerRegion m ↔
      x ∈ posDiagUpperRegion m := by
  simp [TauCeti.mem_posDiagLowerRegion, mem_posDiagUpperRegion]

/-- `(upperLowerCoordinatesEquiv m).symm` maps `TauCeti.posDiagLowerRegion` onto
`posDiagUpperRegion`. -/
theorem upperLowerCoordinatesEquiv_symm_mem_posDiagUpperRegion {y : TauCeti.lowerTriangle m → ℝ} :
    (upperLowerCoordinatesEquiv m).symm y ∈ posDiagUpperRegion m ↔
      y ∈ TauCeti.posDiagLowerRegion m := by
  simp [TauCeti.mem_posDiagLowerRegion, mem_posDiagUpperRegion]

@[simp]
theorem preimage_upperLowerCoordinatesEquiv_posDiagLowerRegion (m : ℕ) :
    upperLowerCoordinatesEquiv m ⁻¹' TauCeti.posDiagLowerRegion m = posDiagUpperRegion m := by
  ext x
  exact upperLowerCoordinatesEquiv_mem_posDiagLowerRegion

@[simp]
theorem preimage_upperLowerCoordinatesEquiv_symm_posDiagUpperRegion (m : ℕ) :
    (upperLowerCoordinatesEquiv m).symm ⁻¹' posDiagUpperRegion m =
      TauCeti.posDiagLowerRegion m := by
  ext y
  exact upperLowerCoordinatesEquiv_symm_mem_posDiagUpperRegion

theorem isOpen_posDiagUpperRegion (m : ℕ) : IsOpen (posDiagUpperRegion m) := by
  rw [← preimage_upperLowerCoordinatesEquiv_posDiagLowerRegion]
  exact (TauCeti.isOpen_posDiagLowerRegion m).preimage (upperLowerCoordinatesEquiv m).continuous

theorem measurableSet_posDiagUpperRegion (m : ℕ) : MeasurableSet (posDiagUpperRegion m) :=
  (isOpen_posDiagUpperRegion m).measurableSet

/-- On the positive-diagonal region, the determinant of `upperTriangleMatrix m x` is positive. -/
theorem det_upperTriangleMatrix_pos {x : TauCeti.upperTriangle m → ℝ}
    (hx : x ∈ posDiagUpperRegion m) :
    0 < (upperTriangleMatrix m x).det := by
  rw [det_upperTriangleMatrix]
  exact Finset.prod_pos fun i _ ↦ hx i

/-- On the positive-diagonal region, the determinant of `upperTriangleMatrix m x` is a unit. -/
theorem isUnit_det_upperTriangleMatrix {x : TauCeti.upperTriangle m → ℝ}
    (hx : x ∈ posDiagUpperRegion m) :
    IsUnit (upperTriangleMatrix m x).det :=
  isUnit_iff_ne_zero.2 (det_upperTriangleMatrix_pos hx).ne'

/-- The symmetric Gram matrix $U^\top U$ built from upper-triangular coordinates $x$ for $U$. -/
def upperTriangleGram (m : ℕ) (x : TauCeti.upperTriangle m → ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  ⟨(upperTriangleMatrix m x)ᵀ * upperTriangleMatrix m x, by
    have h := Matrix.isHermitian_conjTranspose_mul_self (upperTriangleMatrix m x)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact Matrix.isHermitian_iff_isSelfAdjoint.1 h⟩

@[simp]
theorem coe_upperTriangleGram (x : TauCeti.upperTriangle m → ℝ) :
    (upperTriangleGram m x : Matrix (Fin m) (Fin m) ℝ) =
      (upperTriangleMatrix m x)ᵀ * upperTriangleMatrix m x :=
  (rfl)

/-- The upper-triangular Gram matrix $U^\top U$ agrees with the lower-triangular Gram matrix
$L L^\top$ of the transposed coordinates $L = U^\top$. -/
theorem upperTriangleGram_eq_lowerTriangleGram (x : TauCeti.upperTriangle m → ℝ) :
    upperTriangleGram m x = TauCeti.lowerTriangleGram m (upperLowerCoordinatesEquiv m x) := by
  refine Subtype.ext ?_
  rw [coe_upperTriangleGram, TauCeti.coe_lowerTriangleGram,
    upperTriangleMatrix_eq_transpose_lowerTriangleMatrix, Matrix.transpose_transpose]

theorem continuous_upperTriangleGram (m : ℕ) : Continuous (upperTriangleGram m) := by
  have h : upperTriangleGram m = TauCeti.lowerTriangleGram m ∘ upperLowerCoordinatesEquiv m :=
    funext upperTriangleGram_eq_lowerTriangleGram
  rw [h]
  exact (TauCeti.continuous_lowerTriangleGram m).comp (upperLowerCoordinatesEquiv m).continuous

@[fun_prop]
theorem measurable_upperTriangleGram (m : ℕ) : Measurable (upperTriangleGram m) :=
  (continuous_upperTriangleGram m).measurable

/-- On the positive-diagonal region, the Gram matrix $U^\top U$ is positive definite. -/
theorem posDef_upperTriangleGram {x : TauCeti.upperTriangle m → ℝ}
    (hx : x ∈ posDiagUpperRegion m) :
    (upperTriangleGram m x : Matrix (Fin m) (Fin m) ℝ).PosDef := by
  rw [upperTriangleGram_eq_lowerTriangleGram]
  exact TauCeti.posDef_lowerTriangleGram m
    (upperLowerCoordinatesEquiv_mem_posDiagLowerRegion.2 hx)

/-- The Gram map $U \mapsto U^\top U$ maps the positive-diagonal upper-triangular coordinate region
onto the positive-definite cone. -/
theorem upperTriangleGram_image_posDiagUpperRegion (m : ℕ) :
    upperTriangleGram m '' posDiagUpperRegion m =
      {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef} := by
  have h : upperTriangleGram m = TauCeti.lowerTriangleGram m ∘ upperLowerCoordinatesEquiv m :=
    funext upperTriangleGram_eq_lowerTriangleGram
  have himg : upperLowerCoordinatesEquiv m '' posDiagUpperRegion m =
      TauCeti.posDiagLowerRegion m := by
    rw [← preimage_upperLowerCoordinatesEquiv_posDiagLowerRegion,
      Set.image_preimage_eq _ (upperLowerCoordinatesEquiv m).surjective]
  rw [h, Set.image_comp, himg, TauCeti.lowerTriangleGram_image_posDiagLowerRegion]

/-- The Gram map $U \mapsto U^\top U$ is injective on the positive-diagonal region. -/
theorem injOn_upperTriangleGram (m : ℕ) :
    Set.InjOn (upperTriangleGram m) (posDiagUpperRegion m) := by
  intro x hx y hy h
  rw [upperTriangleGram_eq_lowerTriangleGram, upperTriangleGram_eq_lowerTriangleGram] at h
  exact (upperLowerCoordinatesEquiv m).injective
    (TauCeti.injOn_lowerTriangleGram m
      (upperLowerCoordinatesEquiv_mem_posDiagLowerRegion.2 hx)
      (upperLowerCoordinatesEquiv_mem_posDiagLowerRegion.2 hy) h)

/-- The on-or-above-diagonal entries of the upper Cholesky factor of a positive-definite symmetric
matrix $A$. -/
def choleskyUpperCoordinates (m : ℕ) (A : TauCeti.PosDefMatrix m) :
    TauCeti.upperTriangle m → ℝ :=
  (upperLowerCoordinatesEquiv m).symm (TauCeti.choleskyLowerCoordinates m A)

@[simp]
theorem choleskyUpperCoordinates_apply (A : TauCeti.PosDefMatrix m)
    (ij : TauCeti.upperTriangle m) :
    choleskyUpperCoordinates m A ij = (upperCholesky A).1 ij.1.1 ij.1.2 := by
  simp [choleskyUpperCoordinates, upperCholesky, Matrix.transpose_apply]

@[simp]
theorem upperLowerCoordinatesEquiv_choleskyUpperCoordinates (A : TauCeti.PosDefMatrix m) :
    upperLowerCoordinatesEquiv m (choleskyUpperCoordinates m A) =
      TauCeti.choleskyLowerCoordinates m A :=
  ContinuousLinearEquiv.apply_symm_apply _ _

theorem continuous_choleskyUpperCoordinates (m : ℕ) :
    Continuous (choleskyUpperCoordinates m) :=
  (upperLowerCoordinatesEquiv m).symm.continuous.comp
    (TauCeti.continuous_choleskyLowerCoordinates m)

@[fun_prop]
theorem measurable_choleskyUpperCoordinates (m : ℕ) :
    Measurable (choleskyUpperCoordinates m) :=
  (continuous_choleskyUpperCoordinates m).measurable

/-- The upper Cholesky coordinates of a positive-definite matrix lie in the positive-diagonal
region. -/
theorem choleskyUpperCoordinates_mem_posDiagUpperRegion (A : TauCeti.PosDefMatrix m) :
    choleskyUpperCoordinates m A ∈ posDiagUpperRegion m := by
  rw [choleskyUpperCoordinates, upperLowerCoordinatesEquiv_symm_mem_posDiagUpperRegion]
  exact TauCeti.choleskyLowerCoordinates_mem_posDiagLowerRegion m A

/-- Rebuilding an upper-triangular matrix from `choleskyUpperCoordinates m A` recovers the upper
Cholesky factor `(upperCholesky A).1`. -/
@[simp]
theorem upperTriangleMatrix_choleskyUpperCoordinates (A : TauCeti.PosDefMatrix m) :
    upperTriangleMatrix m (choleskyUpperCoordinates m A) = (upperCholesky A).1 := by
  rw [funext (choleskyUpperCoordinates_apply A)]
  exact upperTriangleMatrix_entries (upperCholesky A).2.1

/-- The Gram map $U \mapsto U^\top U$ inverts `choleskyUpperCoordinates`. -/
@[simp]
theorem upperTriangleGram_choleskyUpperCoordinates (A : TauCeti.PosDefMatrix m) :
    upperTriangleGram m (choleskyUpperCoordinates m A) = A.1 := by
  rw [upperTriangleGram_eq_lowerTriangleGram, upperLowerCoordinatesEquiv_choleskyUpperCoordinates,
    TauCeti.lowerTriangleGram_choleskyLowerCoordinates]

/-- `choleskyUpperCoordinates` inverts the Gram map $U \mapsto U^\top U$ on the positive-diagonal
region. -/
@[simp]
theorem choleskyUpperCoordinates_upperTriangleGram {x : TauCeti.upperTriangle m → ℝ}
    (hx : x ∈ posDiagUpperRegion m) :
    choleskyUpperCoordinates m ⟨upperTriangleGram m x, posDef_upperTriangleGram hx⟩ = x := by
  have hx' : upperLowerCoordinatesEquiv m x ∈ TauCeti.posDiagLowerRegion m :=
    upperLowerCoordinatesEquiv_mem_posDiagLowerRegion.2 hx
  apply (upperLowerCoordinatesEquiv m).injective
  rw [upperLowerCoordinatesEquiv_choleskyUpperCoordinates]
  have hA : (⟨upperTriangleGram m x, posDef_upperTriangleGram hx⟩ : TauCeti.PosDefMatrix m) =
      ⟨TauCeti.lowerTriangleGram m (upperLowerCoordinatesEquiv m x),
        TauCeti.posDef_lowerTriangleGram m hx'⟩ :=
    Subtype.ext (upperTriangleGram_eq_lowerTriangleGram x)
  rw [hA, TauCeti.choleskyLowerCoordinates_lowerTriangleGram m hx']

/-! ### Jacobian determinant of upper Cholesky reconstruction -/

/-- Upper Cholesky reconstruction $T \mapsto T^\top T$ read in upper-triangular coordinates on both
sides. -/
def upperCholeskyReconstructionCoordinates (m : ℕ) (x : TauCeti.upperTriangle m → ℝ) :
    TauCeti.upperTriangle m → ℝ :=
  fun ij ↦ ((upperTriangleMatrix m x)ᵀ * upperTriangleMatrix m x) ij.1.1 ij.1.2

@[simp]
theorem upperCholeskyReconstructionCoordinates_apply (x : TauCeti.upperTriangle m → ℝ)
    (ij : TauCeti.upperTriangle m) :
    upperCholeskyReconstructionCoordinates m x ij =
      ((upperTriangleMatrix m x)ᵀ * upperTriangleMatrix m x) ij.1.1 ij.1.2 :=
  (rfl)

/-- Upper Cholesky reconstruction in coordinates is conjugate to lower Cholesky reconstruction in
coordinates via `upperLowerCoordinatesEquiv m`. -/
theorem upperCholeskyReconstructionCoordinates_eq_conj (x : TauCeti.upperTriangle m → ℝ) :
    upperCholeskyReconstructionCoordinates m x =
      (upperLowerCoordinatesEquiv m).symm
        (TauCeti.choleskyReconstructionCoordinates m (upperLowerCoordinatesEquiv m x)) := by
  funext ij
  rw [upperCholeskyReconstructionCoordinates_apply, upperLowerCoordinatesEquiv_symm_apply,
    TauCeti.choleskyReconstructionCoordinates_apply, ← transpose_upperTriangleMatrix,
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Matrix.transpose_apply, mul_comm]

/-- Reading the upper-triangular coordinates of `upperTriangleGram m x` gives
`upperCholeskyReconstructionCoordinates m x`. -/
@[simp]
theorem symmetricCoordinates_upperTriangleGram (x : TauCeti.upperTriangle m → ℝ) :
    TauCeti.symmetricCoordinates m (upperTriangleGram m x) =
      upperCholeskyReconstructionCoordinates m x := by
  funext ij
  rw [TauCeti.symmetricCoordinates_apply, coe_upperTriangleGram,
    upperCholeskyReconstructionCoordinates_apply]

/-- The Fréchet derivative of `upperCholeskyReconstructionCoordinates m` at `x`: writing $T$ for
`upperTriangleMatrix m x`, it sends an increment $H$ to the upper-triangular entries of
$T^\top H + H^\top T$. -/
def fderivUpperCholeskyReconstructionCoordinates (m : ℕ) (x : TauCeti.upperTriangle m → ℝ) :
    (TauCeti.upperTriangle m → ℝ) →L[ℝ] (TauCeti.upperTriangle m → ℝ) :=
  (upperLowerCoordinatesEquiv m).symm.toContinuousLinearMap.comp
    ((TauCeti.fderivCholeskyReconstructionCoordinates m (upperLowerCoordinatesEquiv m x)).comp
      (upperLowerCoordinatesEquiv m).toContinuousLinearMap)

@[simp]
theorem fderivUpperCholeskyReconstructionCoordinates_apply (x h : TauCeti.upperTriangle m → ℝ)
    (ij : TauCeti.upperTriangle m) :
    fderivUpperCholeskyReconstructionCoordinates m x h ij =
      ((upperTriangleMatrix m x)ᵀ * upperTriangleMatrix m h +
        (upperTriangleMatrix m h)ᵀ * upperTriangleMatrix m x) ij.1.1 ij.1.2 := by
  change (upperLowerCoordinatesEquiv m).symm
      (TauCeti.fderivCholeskyReconstructionCoordinates m (upperLowerCoordinatesEquiv m x)
        (upperLowerCoordinatesEquiv m h)) ij = _
  rw [upperLowerCoordinatesEquiv_symm_apply,
    TauCeti.fderivCholeskyReconstructionCoordinates_apply, ← transpose_upperTriangleMatrix,
    ← transpose_upperTriangleMatrix, Matrix.transpose_transpose, Matrix.transpose_transpose]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [add_comm]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
    (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)

/-- `upperCholeskyReconstructionCoordinates m` is differentiable at every coordinate vector `x`,
with derivative `fderivUpperCholeskyReconstructionCoordinates m x`. -/
theorem hasFDerivAt_upperCholeskyReconstructionCoordinates (x : TauCeti.upperTriangle m → ℝ) :
    HasFDerivAt (upperCholeskyReconstructionCoordinates m)
      (fderivUpperCholeskyReconstructionCoordinates m x) x := by
  have hfun : upperCholeskyReconstructionCoordinates m =
      (fun y ↦ (upperLowerCoordinatesEquiv m).symm y) ∘
        TauCeti.choleskyReconstructionCoordinates m ∘
          (fun z ↦ upperLowerCoordinatesEquiv m z) :=
    funext upperCholeskyReconstructionCoordinates_eq_conj
  rw [hfun, fderivUpperCholeskyReconstructionCoordinates]
  exact (upperLowerCoordinatesEquiv m).symm.toContinuousLinearMap.hasFDerivAt.comp x
    ((TauCeti.hasFDerivAt_choleskyReconstructionCoordinates
      (upperLowerCoordinatesEquiv m x)).comp x
      (upperLowerCoordinatesEquiv m).toContinuousLinearMap.hasFDerivAt)

@[fun_prop]
theorem differentiable_upperCholeskyReconstructionCoordinates (m : ℕ) :
    Differentiable ℝ (upperCholeskyReconstructionCoordinates m) :=
  fun x ↦ (hasFDerivAt_upperCholeskyReconstructionCoordinates x).differentiableAt

@[simp]
theorem fderiv_upperCholeskyReconstructionCoordinates (x : TauCeti.upperTriangle m → ℝ) :
    fderiv ℝ (upperCholeskyReconstructionCoordinates m) x =
      fderivUpperCholeskyReconstructionCoordinates m x :=
  (hasFDerivAt_upperCholeskyReconstructionCoordinates x).fderiv

/-- The Jacobian determinant of upper Cholesky reconstruction $T \mapsto T^\top T$ in
upper-triangular coordinates is $2^m \prod_{j=0}^{m-1} t_{jj}^{m - j}$ (corresponding in 1-based
indexing $j_{\mathrm{paper}} = j + 1 \in \{1, \dots, m\}$ to
$2^m \prod_{j=1}^m t_{jj}^{m + 1 - j}$). -/
theorem det_fderiv_upperCholeskyReconstructionCoordinates (x : TauCeti.upperTriangle m → ℝ) :
    (fderiv ℝ (upperCholeskyReconstructionCoordinates m) x).det =
      2 ^ m * ∏ j : Fin m, x ⟨(j, j), le_rfl⟩ ^ (m - j.1) := by
  rw [fderiv_upperCholeskyReconstructionCoordinates, ContinuousLinearMap.det]
  let e := (upperLowerCoordinatesEquiv m).symm.toLinearEquiv
  have hconj : (fderivUpperCholeskyReconstructionCoordinates m x :
        (TauCeti.upperTriangle m → ℝ) →ₗ[ℝ] (TauCeti.upperTriangle m → ℝ)) =
      (e : (TauCeti.lowerTriangle m → ℝ) →ₗ[ℝ] (TauCeti.upperTriangle m → ℝ)) ∘ₗ
        (TauCeti.fderivCholeskyReconstructionCoordinates m (upperLowerCoordinatesEquiv m x) :
          (TauCeti.lowerTriangle m → ℝ) →ₗ[ℝ] (TauCeti.lowerTriangle m → ℝ)) ∘ₗ
        (e.symm : (TauCeti.upperTriangle m → ℝ) →ₗ[ℝ] (TauCeti.lowerTriangle m → ℝ)) := by
    ext h ij
    rfl
  rw [hconj, LinearMap.det_conj, ← ContinuousLinearMap.det,
    ← TauCeti.fderiv_choleskyReconstructionCoordinates,
    TauCeti.det_fderiv_choleskyReconstructionCoordinates]
  simp only [upperLowerCoordinatesEquiv_diag]

/-- On the positive-diagonal region, the absolute Jacobian determinant of upper Cholesky
reconstruction $T \mapsto T^\top T$ is $2^m \prod_{j=0}^{m-1} t_{jj}^{m - j}$. -/
theorem abs_det_fderiv_upperCholeskyReconstructionCoordinates (x : TauCeti.upperTriangle m → ℝ)
    (hx : ∀ j : Fin m, 0 < x ⟨(j, j), le_rfl⟩) :
    |(fderiv ℝ (upperCholeskyReconstructionCoordinates m) x).det| =
      2 ^ m * ∏ j : Fin m, x ⟨(j, j), le_rfl⟩ ^ (m - j.1) := by
  rw [det_fderiv_upperCholeskyReconstructionCoordinates, abs_of_pos]
  exact mul_pos (by positivity) (Finset.prod_pos fun j _ ↦ pow_pos (hx j) _)

/-- The Jacobian density weight `(dX) / (dT) = 2^m ∏ j, t_{jj}^{m - j}` of the upper Cholesky
change of variables $X = T^\top T$. -/
def upperCholeskyJacobianDensity (m : ℕ) (x : TauCeti.upperTriangle m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ m * ∏ j : Fin m, x ⟨(j, j), le_rfl⟩ ^ (m - j.1))

theorem upperCholeskyJacobianDensity_def (x : TauCeti.upperTriangle m → ℝ) :
    upperCholeskyJacobianDensity m x =
      ENNReal.ofReal (2 ^ m * ∏ j : Fin m, x ⟨(j, j), le_rfl⟩ ^ (m - j.1)) :=
  (rfl)

@[simp]
theorem upperCholeskyJacobianDensity_eq_choleskyJacobianDensity (x : TauCeti.upperTriangle m → ℝ) :
    upperCholeskyJacobianDensity m x =
      TauCeti.choleskyJacobianDensity m (upperLowerCoordinatesEquiv m x) := by
  rw [upperCholeskyJacobianDensity_def, TauCeti.choleskyJacobianDensity_def]
  simp only [upperLowerCoordinatesEquiv_diag]

@[fun_prop]
theorem measurable_upperCholeskyJacobianDensity (m : ℕ) :
    Measurable (upperCholeskyJacobianDensity m) := by
  have h : upperCholeskyJacobianDensity m =
      TauCeti.choleskyJacobianDensity m ∘ upperLowerCoordinatesEquiv m :=
    funext upperCholeskyJacobianDensity_eq_choleskyJacobianDensity
  rw [h]
  exact (TauCeti.measurable_choleskyJacobianDensity m).comp
    (upperLowerCoordinatesEquiv m).continuous.measurable

/-- Measure-theoretic form of the upper Cholesky Jacobian theorem: pushing forward Lebesgue measure
on the positive-diagonal upper-triangular coordinate region, weighted by
`upperCholeskyJacobianDensity m`, along the Gram map $T \mapsto T^\top T$ yields
`TauCeti.symmetricLebesgue m` restricted to the positive-definite cone. -/
theorem map_upperCholesky_symmetricLebesgue (m : ℕ) :
    ((volume.restrict (posDiagUpperRegion m)).withDensity
          (upperCholeskyJacobianDensity m)).map (upperTriangleGram m) =
      (TauCeti.symmetricLebesgue m).restrict
        {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
          (A : Matrix (Fin m) (Fin m) ℝ).PosDef} := by
  have hpres : ((volume.restrict (posDiagUpperRegion m)).withDensity
        (upperCholeskyJacobianDensity m)).map (upperLowerCoordinatesEquiv m) =
      (volume.restrict (TauCeti.posDiagLowerRegion m)).withDensity
        (TauCeti.choleskyJacobianDensity m) := by
    ext s hs
    rw [Measure.map_apply (upperLowerCoordinatesEquiv m).continuous.measurable hs,
      withDensity_apply _ ((upperLowerCoordinatesEquiv m).continuous.measurable hs),
      withDensity_apply _ hs, Measure.restrict_restrict
        ((upperLowerCoordinatesEquiv m).continuous.measurable hs),
      Measure.restrict_restrict hs,
      ← preimage_upperLowerCoordinatesEquiv_posDiagLowerRegion, ← Set.preimage_inter,
      ← (measurePreserving_upperLowerCoordinatesEquiv m).setLIntegral_comp_preimage_emb
        (upperLowerCoordinatesMeasurableEquiv m).measurableEmbedding
        (TauCeti.choleskyJacobianDensity m)
        (s ∩ TauCeti.posDiagLowerRegion m)]
    simp only [upperCholeskyJacobianDensity_eq_choleskyJacobianDensity]
  have hcomp : upperTriangleGram m =
      TauCeti.lowerTriangleGram m ∘ upperLowerCoordinatesEquiv m :=
    funext upperTriangleGram_eq_lowerTriangleGram
  rw [hcomp, ← Measure.map_map (TauCeti.measurable_lowerTriangleGram m)
      (upperLowerCoordinatesEquiv m).continuous.measurable,
    hpres, TauCeti.map_cholesky_symmetricLebesgue]

/-- Integral form of the upper Cholesky change of variables on the positive-definite cone. -/
theorem setLIntegral_posDef_upperCholesky_symmetricLebesgue {m : ℕ}
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ A in {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef}, f A ∂TauCeti.symmetricLebesgue m =
      ∫⁻ x in posDiagUpperRegion m,
        upperCholeskyJacobianDensity m x * f (upperTriangleGram m x) := by
  have hg : Measurable fun x ↦ f (upperTriangleGram m x) :=
    hf.comp (measurable_upperTriangleGram m)
  rw [← map_upperCholesky_symmetricLebesgue, lintegral_map hf (measurable_upperTriangleGram m),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_upperCholeskyJacobianDensity m) hg]
  rfl

/-- Change-of-variables formula for the upper Cholesky coordinate pushforward of any measure on the
positive-definite cone given by a density `f` with respect to `TauCeti.symmetricLebesgue m`:
the induced density on `posDiagUpperRegion m` with respect to Lebesgue measure `volume` is
`u ↦ upperCholeskyJacobianDensity m u * f (upperTriangleGram m u)`. -/
theorem map_choleskyUpperCoordinates_comap_withDensity {m : ℕ}
    {f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ((((TauCeti.symmetricLebesgue m).withDensity f).comap
        (Subtype.val : TauCeti.PosDefMatrix m →
          selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))).map
      (choleskyUpperCoordinates m)) =
      (volume.restrict (posDiagUpperRegion m)).withDensity
        (fun u ↦ upperCholeskyJacobianDensity m u * f (upperTriangleGram m u)) := by
  have hemb : MeasurableEmbedding
      (Subtype.val : TauCeti.PosDefMatrix m →
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
    MeasurableEmbedding.subtype_coe (TauCeti.measurableSet_posDefMatrix m)
  ext s hs
  have hE : MeasurableSet (Subtype.val '' (choleskyUpperCoordinates m ⁻¹' s)) :=
    hemb.measurableSet_image.2 (measurable_choleskyUpperCoordinates m hs)
  have hsub : Subtype.val '' (choleskyUpperCoordinates m ⁻¹' s) ⊆
      {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
        (A : Matrix (Fin m) (Fin m) ℝ).PosDef} := by
    rintro _ ⟨A, _, rfl⟩
    exact A.2
  rw [Measure.map_apply (measurable_choleskyUpperCoordinates m) hs, hemb.comap_apply,
    withDensity_apply _ hE, ← Set.inter_eq_left.2 hsub, ← Measure.restrict_restrict hE,
    ← lintegral_indicator hE,
    setLIntegral_posDef_upperCholesky_symmetricLebesgue (hf.indicator hE),
    ← lintegral_indicator (measurableSet_posDiagUpperRegion m),
    withDensity_apply _ hs, Measure.restrict_restrict hs,
    ← lintegral_indicator (hs.inter (measurableSet_posDiagUpperRegion m))]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ posDiagUpperRegion m
  · have hmem : upperTriangleGram m u ∈ Subtype.val '' (choleskyUpperCoordinates m ⁻¹' s) ↔
        u ∈ s := by
      constructor
      · rintro ⟨A, hAs, hA⟩
        have hAeq : A = ⟨upperTriangleGram m u, posDef_upperTriangleGram hu⟩ := Subtype.ext hA
        rw [hAeq, Set.mem_preimage, choleskyUpperCoordinates_upperTriangleGram hu] at hAs
        exact hAs
      · intro hus
        refine ⟨⟨upperTriangleGram m u, posDef_upperTriangleGram hu⟩, ?_, rfl⟩
        rw [Set.mem_preimage, choleskyUpperCoordinates_upperTriangleGram hu]
        exact hus
    rw [Set.indicator_of_mem hu]
    by_cases hus : u ∈ s
    · rw [Set.indicator_of_mem (hmem.2 hus),
        Set.indicator_of_mem (⟨hus, hu⟩ : u ∈ s ∩ posDiagUpperRegion m)]
    · rw [Set.indicator_of_notMem (mt hmem.1 hus),
        Set.indicator_of_notMem (fun h : u ∈ s ∩ posDiagUpperRegion m ↦ hus h.1), mul_zero]
  · rw [Set.indicator_of_notMem hu,
      Set.indicator_of_notMem (fun h : u ∈ s ∩ posDiagUpperRegion m ↦ hu h.2)]

/-! ### Section 1 Wishart and inverse-Wishart density kernels -/

/-- The nonsingular Wishart density on the positive-definite cone factors into the normalizing
constant `(2 ^ (n * m / 2) * S.det ^ (n / 2) * Γ_m(n / 2))⁻¹` times the unnormalized kernel
`exp(-tr(S⁻¹ A) / 2) * (det A) ^ ((n - m - 1) / 2)`. -/
theorem wishartPDFReal_eq_const_mul_kernel {m : ℕ} (n : ℝ) (S : Matrix (Fin m) (Fin m) ℝ)
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    TauCeti.Probability.nonsingularWishartPDFReal n S A =
      ((2 : ℝ) ^ (n * (m : ℝ) / 2) * S.det ^ (n / 2) * TauCeti.multivariateGamma m (n / 2))⁻¹ *
        (Real.exp (-Matrix.trace (S⁻¹ * (A : Matrix (Fin m) (Fin m) ℝ)) / 2) *
          (A : Matrix (Fin m) (Fin m) ℝ).det ^ ((n - (m : ℝ) - 1) / 2)) := by
  rw [TauCeti.Probability.nonsingularWishartPDFReal_of_posDef n S hA]
  ring

/-- The inverse-Wishart density on the positive-definite cone factors into the normalizing constant
`Ω.det ^ (n / 2) / (2 ^ (n * m / 2) * Γ_m(n / 2))` times the unnormalized kernel
`exp(-tr(Ω B⁻¹) / 2) * (det B) ^ (-(n + m + 1) / 2)`. -/
theorem inverseWishartPDFReal_eq_const_mul_kernel {m : ℕ} (n : ℝ) (Ω : Matrix (Fin m) (Fin m) ℝ)
    {B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)}
    (hB : (B : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    TauCeti.Probability.inverseWishartPDFReal n Ω B =
      (Ω.det ^ (n / 2) / ((2 : ℝ) ^ (n * (m : ℝ) / 2) * TauCeti.multivariateGamma m (n / 2))) *
        (Real.exp (-Matrix.trace (Ω * (B : Matrix (Fin m) (Fin m) ℝ)⁻¹) / 2) *
          (B : Matrix (Fin m) (Fin m) ℝ).det ^ (-((n + (m : ℝ) + 1) / 2))) := by
  rw [TauCeti.Probability.inverseWishartPDFReal_of_posDef n Ω hB]
  ring

/-! ### The Cholesky-Wishart distribution and density -/

/-- The **Cholesky-Wishart distribution** $\mathrm{chol}\mathcal{W}_m(n, U_\Sigma)$ on
upper-triangular coordinates: the distribution of the upper Cholesky factor $U_A$ of a random
positive-definite matrix $A \sim \mathcal{W}_m(n, U_\Sigma^\top U_\Sigma)$. -/
def cholWishartMeasure {m : ℕ} (n : ℝ) (U_S : PosDiagUpperTriangular m) :
    Measure (TauCeti.upperTriangle m → ℝ) :=
  ((TauCeti.Probability.nonsingularWishartMeasure n (U_S.1ᵀ * U_S.1)).comap
    (Subtype.val : TauCeti.PosDefMatrix m →
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))).map
    (choleskyUpperCoordinates m)

/-- Pushing forward the Cholesky-Wishart distribution along the Gram map $U_A \mapsto U_A^\top U_A$
recovers the Wishart distribution $\mathcal{W}_m(n, U_\Sigma^\top U_\Sigma)$. -/
@[simp]
theorem map_upperTriangleGram_cholWishartMeasure {m : ℕ} (n : ℝ)
    (U_S : PosDiagUpperTriangular m) :
    (cholWishartMeasure n U_S).map (upperTriangleGram m) =
      TauCeti.Probability.nonsingularWishartMeasure n (U_S.1ᵀ * U_S.1) := by
  rw [cholWishartMeasure,
    Measure.map_map (measurable_upperTriangleGram m) (measurable_choleskyUpperCoordinates m)]
  have hcomp : upperTriangleGram m ∘ choleskyUpperCoordinates m = Subtype.val :=
    funext upperTriangleGram_choleskyUpperCoordinates
  rw [hcomp, TauCeti.Probability.map_subtype_val_comap_nonsingularWishartMeasure]

/-- The real-valued **Cholesky-Wishart density** of $\mathrm{chol}\mathcal{W}_m(n, U_\Sigma)$ with
respect to Lebesgue measure on upper-triangular coordinates: on the positive-diagonal region it is
$2^m / (2^{nm/2} |U_\Sigma|^n \Gamma_m(n/2)) \cdot
\exp(-\lVert U_A U_\Sigma^{-1} \rVert^2 / 2) \prod_{j=1}^m (u_A)_{jj}^{n - j}$,
and it vanishes outside the positive-diagonal region. -/
def cholWishartPDFReal {m : ℕ} (n : ℝ) (U_S : PosDiagUpperTriangular m)
    (u : TauCeti.upperTriangle m → ℝ) : ℝ :=
  @ite ℝ (u ∈ posDiagUpperRegion m) (Classical.propDecidable _)
    ((2 : ℝ) ^ m /
        ((2 : ℝ) ^ (n * (m : ℝ) / 2) * U_S.1.det ^ n * TauCeti.multivariateGamma m (n / 2)) *
      Real.exp (-‖upperTriangleMatrix m u * U_S.1⁻¹‖ ^ 2 / 2) *
      ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (n - (j.1 : ℝ) - 1))
    0

@[simp]
theorem cholWishartPDFReal_of_mem {m : ℕ} (n : ℝ) (U_S : PosDiagUpperTriangular m)
    {u : TauCeti.upperTriangle m → ℝ} (hu : u ∈ posDiagUpperRegion m) :
    cholWishartPDFReal n U_S u =
      (2 : ℝ) ^ m /
          ((2 : ℝ) ^ (n * (m : ℝ) / 2) * U_S.1.det ^ n * TauCeti.multivariateGamma m (n / 2)) *
        Real.exp (-‖upperTriangleMatrix m u * U_S.1⁻¹‖ ^ 2 / 2) *
        ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (n - (j.1 : ℝ) - 1) := by
  classical
  rw [cholWishartPDFReal, ite_eq_left hu]

@[simp]
theorem cholWishartPDFReal_of_notMem {m : ℕ} (n : ℝ) (U_S : PosDiagUpperTriangular m)
    {u : TauCeti.upperTriangle m → ℝ} (hu : u ∉ posDiagUpperRegion m) :
    cholWishartPDFReal n U_S u = 0 := by
  classical
  rw [cholWishartPDFReal, ite_eq_right hu]

/-- At a valid degree of freedom $n > m - 1$, the Cholesky-Wishart density is nonnegative. -/
theorem cholWishartPDFReal_nonneg {m : ℕ} {n : ℝ} (hn : (m : ℝ) - 1 < n)
    (U_S : PosDiagUpperTriangular m) (u : TauCeti.upperTriangle m → ℝ) :
    0 ≤ cholWishartPDFReal n U_S u := by
  by_cases hu : u ∈ posDiagUpperRegion m
  · rw [cholWishartPDFReal_of_mem n U_S hu]
    have hdet : 0 < U_S.1.det := U_S.det_pos
    have hΓ : 0 < TauCeti.multivariateGamma m (n / 2) :=
      TauCeti.multivariateGamma_pos (by linarith)
    refine mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by positivity)) (Real.exp_nonneg _))
      (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hu j).le _)
  · simp [hu]

/-- The `ℝ≥0∞`-valued Cholesky-Wishart density. -/
def cholWishartPDF {m : ℕ} (n : ℝ) (U_S : PosDiagUpperTriangular m)
    (u : TauCeti.upperTriangle m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cholWishartPDFReal n U_S u)

theorem cholWishartPDF_def {m : ℕ} (n : ℝ) (U_S : PosDiagUpperTriangular m)
    (u : TauCeti.upperTriangle m → ℝ) :
    cholWishartPDF n U_S u = ENNReal.ofReal (cholWishartPDFReal n U_S u) :=
  (rfl)

@[simp]
theorem cholWishartPDF_of_notMem {m : ℕ} (n : ℝ) (U_S : PosDiagUpperTriangular m)
    {u : TauCeti.upperTriangle m → ℝ} (hu : u ∉ posDiagUpperRegion m) :
    cholWishartPDF n U_S u = 0 := by
  simp [cholWishartPDF_def, hu]

/-- Pointwise change-of-variables identity for the Cholesky-Wishart density: on the
positive-diagonal region, the upper Cholesky Jacobian determinant times the Wishart density of
$U_A^\top U_A$ with scale $\Sigma = U_\Sigma^\top U_\Sigma$ equals the Cholesky-Wishart density at
$U_A$. -/
theorem upperCholeskyJacobian_mul_wishartPDFReal_eq_cholWishartPDFReal {m : ℕ} (n : ℝ)
    (U_S : PosDiagUpperTriangular m) {u : TauCeti.upperTriangle m → ℝ}
    (hu : u ∈ posDiagUpperRegion m) :
    ((2 : ℝ) ^ m * ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (m - j.1)) *
        TauCeti.Probability.nonsingularWishartPDFReal n (U_S.1ᵀ * U_S.1) (upperTriangleGram m u) =
      cholWishartPDFReal n U_S u := by
  have hA : (upperTriangleGram m u : Matrix (Fin m) (Fin m) ℝ).PosDef :=
    posDef_upperTriangleGram hu
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ u ⟨(j, j), le_rfl⟩ :=
    fun j _ ↦ (hu j).le
  have hdetA : ((upperTriangleGram m u : Matrix (Fin m) (Fin m) ℝ).det) ^
        ((n - (m : ℝ) - 1) / 2) =
      ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (n - (m : ℝ) - 1) := by
    rw [coe_upperTriangleGram, Matrix.det_mul, Matrix.det_transpose, det_upperTriangleMatrix,
      ← pow_two, ← Real.rpow_natCast (∏ j : Fin m, u ⟨(j, j), le_rfl⟩) 2,
      ← Real.rpow_mul (Finset.prod_nonneg hnn), ← Real.finsetProd_rpow _ _ hnn]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  have hprod : (∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (n - (m : ℝ) - 1)) *
        (∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (m - j.1)) =
      ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (n - (j.1 : ℝ) - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast (u ⟨(j, j), le_rfl⟩) (m - j.1), ← Real.rpow_add (hu j),
      Nat.cast_sub j.2.le]
    congr 1
    ring
  have hdetS : (U_S.1ᵀ * U_S.1).det ^ (n / 2) = U_S.1.det ^ n := by
    rw [U_S.det_transpose_mul_self, ← Real.rpow_natCast U_S.1.det 2,
      ← Real.rpow_mul U_S.det_pos.le]
    congr 1
    ring
  have htrace : Matrix.trace ((U_S.1ᵀ * U_S.1)⁻¹ *
        (upperTriangleGram m u : Matrix (Fin m) (Fin m) ℝ)) =
      ‖upperTriangleMatrix m u * U_S.1⁻¹‖ ^ 2 := by
    rw [coe_upperTriangleGram]
    exact trace_inv_cholesky_mul_cholesky_eq_frobenius_norm_sq U_S.1 (upperTriangleMatrix m u)
  rw [TauCeti.Probability.nonsingularWishartPDFReal_of_posDef n _ hA,
    cholWishartPDFReal_of_mem n U_S hu, hdetA, hdetS, htrace]
  calc
    ((2 : ℝ) ^ m * ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (m - j.1)) *
        ((∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (n - (m : ℝ) - 1)) *
          Real.exp (-‖upperTriangleMatrix m u * U_S.1⁻¹‖ ^ 2 / 2) /
          ((2 : ℝ) ^ (n * (m : ℝ) / 2) * U_S.1.det ^ n * TauCeti.multivariateGamma m (n / 2)))
      = (2 : ℝ) ^ m /
          ((2 : ℝ) ^ (n * (m : ℝ) / 2) * U_S.1.det ^ n * TauCeti.multivariateGamma m (n / 2)) *
        Real.exp (-‖upperTriangleMatrix m u * U_S.1⁻¹‖ ^ 2 / 2) *
        ((∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (n - (m : ℝ) - 1)) *
          ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (m - j.1)) := by ring
    _ = _ := by rw [hprod]

@[fun_prop]
theorem measurable_cholWishartPDFReal {m : ℕ} (n : ℝ) (U_S : PosDiagUpperTriangular m) :
    Measurable (cholWishartPDFReal n U_S) := by
  have heq : cholWishartPDFReal n U_S =
      (posDiagUpperRegion m).indicator fun u ↦
        ((2 : ℝ) ^ m * ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (m - j.1)) *
          TauCeti.Probability.nonsingularWishartPDFReal n (U_S.1ᵀ * U_S.1)
            (upperTriangleGram m u) := by
    funext u
    by_cases hu : u ∈ posDiagUpperRegion m
    · rw [Set.indicator_of_mem hu,
        upperCholeskyJacobian_mul_wishartPDFReal_eq_cholWishartPDFReal n U_S hu]
    · rw [Set.indicator_of_notMem hu, cholWishartPDFReal_of_notMem n U_S hu]
  rw [heq]
  refine Measurable.indicator ?_ (measurableSet_posDiagUpperRegion m)
  refine (measurable_const.mul (Finset.measurable_prod _ fun j _ ↦
    (measurable_pi_apply (⟨(j, j), le_rfl⟩ : TauCeti.upperTriangle m)).pow_const (m - j.1))).mul ?_
  exact (TauCeti.Probability.measurable_nonsingularWishartPDFReal n _).comp
    (measurable_upperTriangleGram m)

@[fun_prop]
theorem measurable_cholWishartPDF {m : ℕ} (n : ℝ) (U_S : PosDiagUpperTriangular m) :
    Measurable (cholWishartPDF n U_S) :=
  (measurable_cholWishartPDFReal n U_S).ennreal_ofReal

/-- **Cholesky-Wishart density theorem**: for $n > m - 1$, the Cholesky-Wishart distribution
$\mathrm{chol}\mathcal{W}_m(n, U_\Sigma)$ has density `cholWishartPDF n U_S` with respect to
Lebesgue measure `volume` on the upper-triangular coordinate space. -/
theorem cholWishartMeasure_eq_withDensity {m : ℕ} {n : ℝ} (hn : (m : ℝ) - 1 < n)
    (U_S : PosDiagUpperTriangular m) :
    cholWishartMeasure n U_S =
      (volume : Measure (TauCeti.upperTriangle m → ℝ)).withDensity (cholWishartPDF n U_S) := by
  have hS : (U_S.1ᵀ * U_S.1).PosDef := U_S.posDef_transpose_mul_self
  rw [cholWishartMeasure, TauCeti.Probability.nonsingularWishartMeasure_of_posDef hS hn,
    map_choleskyUpperCoordinates_comap_withDensity
      (TauCeti.Probability.measurable_nonsingularWishartPDF n (U_S.1ᵀ * U_S.1)),
    ← withDensity_indicator (measurableSet_posDiagUpperRegion m)]
  congr 1
  funext u
  by_cases hu : u ∈ posDiagUpperRegion m
  · rw [Set.indicator_of_mem hu, upperCholeskyJacobianDensity_def,
      TauCeti.Probability.nonsingularWishartPDF_def, cholWishartPDF_def,
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hu j).le _)),
      upperCholeskyJacobian_mul_wishartPDFReal_eq_cholWishartPDFReal n U_S hu]
  · rw [Set.indicator_of_notMem hu, cholWishartPDF_of_notMem n U_S hu]

/-- Restricting Lebesgue measure to the positive-diagonal region gives the same Cholesky-Wishart
measure, since the density vanishes outside `posDiagUpperRegion m`. -/
theorem cholWishartMeasure_eq_restrict_withDensity {m : ℕ} {n : ℝ} (hn : (m : ℝ) - 1 < n)
    (U_S : PosDiagUpperTriangular m) :
    cholWishartMeasure n U_S =
      (volume.restrict (posDiagUpperRegion m)).withDensity (cholWishartPDF n U_S) := by
  rw [cholWishartMeasure_eq_withDensity hn U_S,
    ← withDensity_indicator (measurableSet_posDiagUpperRegion m)]
  congr 1
  funext u
  by_cases hu : u ∈ posDiagUpperRegion m <;> simp [hu]

/-- For $n > m - 1$, the Cholesky-Wishart distribution is a probability measure. -/
theorem isProbabilityMeasure_cholWishartMeasure {m : ℕ} {n : ℝ} (hn : (m : ℝ) - 1 < n)
    (U_S : PosDiagUpperTriangular m) :
    IsProbabilityMeasure (cholWishartMeasure n U_S) := by
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.nonsingularWishartMeasure n (U_S.1ᵀ * U_S.1)) :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure
      U_S.posDef_transpose_mul_self hn
  constructor
  have h := congrArg (fun μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) ↦
    μ Set.univ) (map_upperTriangleGram_cholWishartMeasure n U_S)
  change ((cholWishartMeasure n U_S).map (upperTriangleGram m)) Set.univ =
    (TauCeti.Probability.nonsingularWishartMeasure n (U_S.1ᵀ * U_S.1)) Set.univ at h
  rw [Measure.map_apply (measurable_upperTriangleGram m) MeasurableSet.univ,
    Set.preimage_univ] at h
  exact h.trans measure_univ

/-! ### The Cholesky-inverse-Wishart distribution and density -/

/-- The **Cholesky-inverse-Wishart distribution** $\mathrm{chol}\mathcal{W}^{-1}_m(n, U_\Omega)$ on
upper-triangular coordinates: the distribution of the upper Cholesky factor $U_B$ of a random
positive-definite matrix $B \sim \mathcal{W}^{-1}_m(n, U_\Omega^\top U_\Omega)$. -/
def cholInvWishartMeasure {m : ℕ} (n : ℝ) (U_Ω : PosDiagUpperTriangular m) :
    Measure (TauCeti.upperTriangle m → ℝ) :=
  ((TauCeti.Probability.inverseWishartMeasure n (U_Ω.1ᵀ * U_Ω.1)).comap
    (Subtype.val : TauCeti.PosDefMatrix m →
      selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ))).map
    (choleskyUpperCoordinates m)

/-- Pushing forward the Cholesky-inverse-Wishart distribution along the Gram map
$U_B \mapsto U_B^\top U_B$ recovers the inverse-Wishart distribution
$\mathcal{W}^{-1}_m(n, U_\Omega^\top U_\Omega)$. -/
@[simp]
theorem map_upperTriangleGram_cholInvWishartMeasure {m : ℕ} (n : ℝ)
    (U_Ω : PosDiagUpperTriangular m) :
    (cholInvWishartMeasure n U_Ω).map (upperTriangleGram m) =
      TauCeti.Probability.inverseWishartMeasure n (U_Ω.1ᵀ * U_Ω.1) := by
  rw [cholInvWishartMeasure,
    Measure.map_map (measurable_upperTriangleGram m) (measurable_choleskyUpperCoordinates m)]
  have hcomp : upperTriangleGram m ∘ choleskyUpperCoordinates m = Subtype.val :=
    funext upperTriangleGram_choleskyUpperCoordinates
  rw [hcomp]
  exact (map_comap_subtype_coe (TauCeti.measurableSet_posDefMatrix m) _).trans
    (Measure.restrict_eq_self_of_ae_mem
      (TauCeti.Probability.ae_posDef_inverseWishartMeasure n (U_Ω.1ᵀ * U_Ω.1)))

/-- The real-valued **Cholesky-inverse-Wishart density** of
$\mathrm{chol}\mathcal{W}^{-1}_m(n, U_\Omega)$ with respect to Lebesgue measure on
upper-triangular coordinates: on the positive-diagonal region it is
$2^m |U_\Omega|^n / (2^{nm/2} \Gamma_m(n/2)) \cdot
\exp(-\lVert U_\Omega U_B^{-1} \rVert^2 / 2) \prod_{j=1}^m (u_B)_{jj}^{-(n + j)}$,
and it vanishes outside the positive-diagonal region. -/
def cholInvWishartPDFReal {m : ℕ} (n : ℝ) (U_Ω : PosDiagUpperTriangular m)
    (u : TauCeti.upperTriangle m → ℝ) : ℝ :=
  @ite ℝ (u ∈ posDiagUpperRegion m) (Classical.propDecidable _)
    ((2 : ℝ) ^ m * U_Ω.1.det ^ n /
        ((2 : ℝ) ^ (n * (m : ℝ) / 2) * TauCeti.multivariateGamma m (n / 2)) *
      Real.exp (-‖U_Ω.1 * (upperTriangleMatrix m u)⁻¹‖ ^ 2 / 2) *
      ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (-(n + (j.1 : ℝ) + 1)))
    0

@[simp]
theorem cholInvWishartPDFReal_of_mem {m : ℕ} (n : ℝ) (U_Ω : PosDiagUpperTriangular m)
    {u : TauCeti.upperTriangle m → ℝ} (hu : u ∈ posDiagUpperRegion m) :
    cholInvWishartPDFReal n U_Ω u =
      (2 : ℝ) ^ m * U_Ω.1.det ^ n /
          ((2 : ℝ) ^ (n * (m : ℝ) / 2) * TauCeti.multivariateGamma m (n / 2)) *
        Real.exp (-‖U_Ω.1 * (upperTriangleMatrix m u)⁻¹‖ ^ 2 / 2) *
        ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (-(n + (j.1 : ℝ) + 1)) := by
  classical
  rw [cholInvWishartPDFReal, ite_eq_left hu]

@[simp]
theorem cholInvWishartPDFReal_of_notMem {m : ℕ} (n : ℝ) (U_Ω : PosDiagUpperTriangular m)
    {u : TauCeti.upperTriangle m → ℝ} (hu : u ∉ posDiagUpperRegion m) :
    cholInvWishartPDFReal n U_Ω u = 0 := by
  classical
  rw [cholInvWishartPDFReal, ite_eq_right hu]

/-- At a valid degree of freedom $n > m - 1$, the Cholesky-inverse-Wishart density is
nonnegative. -/
theorem cholInvWishartPDFReal_nonneg {m : ℕ} {n : ℝ} (hn : (m : ℝ) - 1 < n)
    (U_Ω : PosDiagUpperTriangular m) (u : TauCeti.upperTriangle m → ℝ) :
    0 ≤ cholInvWishartPDFReal n U_Ω u := by
  by_cases hu : u ∈ posDiagUpperRegion m
  · rw [cholInvWishartPDFReal_of_mem n U_Ω hu]
    have hdet : 0 < U_Ω.1.det := U_Ω.det_pos
    have hΓ : 0 < TauCeti.multivariateGamma m (n / 2) :=
      TauCeti.multivariateGamma_pos (by linarith)
    refine mul_nonneg (mul_nonneg (div_nonneg (by positivity) (by positivity)) (Real.exp_nonneg _))
      (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hu j).le _)
  · simp [hu]

/-- The `ℝ≥0∞`-valued Cholesky-inverse-Wishart density. -/
def cholInvWishartPDF {m : ℕ} (n : ℝ) (U_Ω : PosDiagUpperTriangular m)
    (u : TauCeti.upperTriangle m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cholInvWishartPDFReal n U_Ω u)

theorem cholInvWishartPDF_def {m : ℕ} (n : ℝ) (U_Ω : PosDiagUpperTriangular m)
    (u : TauCeti.upperTriangle m → ℝ) :
    cholInvWishartPDF n U_Ω u = ENNReal.ofReal (cholInvWishartPDFReal n U_Ω u) :=
  (rfl)

@[simp]
theorem cholInvWishartPDF_of_notMem {m : ℕ} (n : ℝ) (U_Ω : PosDiagUpperTriangular m)
    {u : TauCeti.upperTriangle m → ℝ} (hu : u ∉ posDiagUpperRegion m) :
    cholInvWishartPDF n U_Ω u = 0 := by
  simp [cholInvWishartPDF_def, hu]

/-- Pointwise change-of-variables identity for the Cholesky-inverse-Wishart density: on the
positive-diagonal region, the upper Cholesky Jacobian determinant times the inverse-Wishart density
of $U_B^\top U_B$ with scale $\Omega = U_\Omega^\top U_\Omega$ equals the
Cholesky-inverse-Wishart density at $U_B$. -/
theorem upperCholeskyJacobian_mul_inverseWishartPDFReal_eq_cholInvWishartPDFReal {m : ℕ} (n : ℝ)
    (U_Ω : PosDiagUpperTriangular m) {u : TauCeti.upperTriangle m → ℝ}
    (hu : u ∈ posDiagUpperRegion m) :
    ((2 : ℝ) ^ m * ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (m - j.1)) *
        TauCeti.Probability.inverseWishartPDFReal n (U_Ω.1ᵀ * U_Ω.1) (upperTriangleGram m u) =
      cholInvWishartPDFReal n U_Ω u := by
  have hB : (upperTriangleGram m u : Matrix (Fin m) (Fin m) ℝ).PosDef :=
    posDef_upperTriangleGram hu
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ u ⟨(j, j), le_rfl⟩ :=
    fun j _ ↦ (hu j).le
  have hdetB : ((upperTriangleGram m u : Matrix (Fin m) (Fin m) ℝ).det) ^
        (-((n + (m : ℝ) + 1) / 2)) =
      ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (-(n + (m : ℝ) + 1)) := by
    rw [coe_upperTriangleGram, Matrix.det_mul, Matrix.det_transpose, det_upperTriangleMatrix,
      ← pow_two, ← Real.rpow_natCast (∏ j : Fin m, u ⟨(j, j), le_rfl⟩) 2,
      ← Real.rpow_mul (Finset.prod_nonneg hnn), ← Real.finsetProd_rpow _ _ hnn]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  have hprod : (∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (-(n + (m : ℝ) + 1))) *
        (∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (m - j.1)) =
      ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (-(n + (j.1 : ℝ) + 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast (u ⟨(j, j), le_rfl⟩) (m - j.1), ← Real.rpow_add (hu j),
      Nat.cast_sub j.2.le]
    congr 1
    ring
  have hdetΩ : (U_Ω.1ᵀ * U_Ω.1).det ^ (n / 2) = U_Ω.1.det ^ n := by
    rw [U_Ω.det_transpose_mul_self, ← Real.rpow_natCast U_Ω.1.det 2,
      ← Real.rpow_mul U_Ω.det_pos.le]
    congr 1
    ring
  have htrace : Matrix.trace ((U_Ω.1ᵀ * U_Ω.1) *
        (upperTriangleGram m u : Matrix (Fin m) (Fin m) ℝ)⁻¹) =
      ‖U_Ω.1 * (upperTriangleMatrix m u)⁻¹‖ ^ 2 := by
    rw [coe_upperTriangleGram]
    exact trace_cholesky_mul_inv_cholesky_eq_frobenius_norm_sq U_Ω.1 (upperTriangleMatrix m u)
  rw [TauCeti.Probability.inverseWishartPDFReal_of_posDef n _ hB,
    cholInvWishartPDFReal_of_mem n U_Ω hu, hdetB, hdetΩ, htrace]
  calc
    ((2 : ℝ) ^ m * ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (m - j.1)) *
        (U_Ω.1.det ^ n * (∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (-(n + (m : ℝ) + 1))) *
          Real.exp (-‖U_Ω.1 * (upperTriangleMatrix m u)⁻¹‖ ^ 2 / 2) /
          ((2 : ℝ) ^ (n * (m : ℝ) / 2) * TauCeti.multivariateGamma m (n / 2)))
      = (2 : ℝ) ^ m * U_Ω.1.det ^ n /
          ((2 : ℝ) ^ (n * (m : ℝ) / 2) * TauCeti.multivariateGamma m (n / 2)) *
        Real.exp (-‖U_Ω.1 * (upperTriangleMatrix m u)⁻¹‖ ^ 2 / 2) *
        ((∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (-(n + (m : ℝ) + 1))) *
          ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (m - j.1)) := by ring
    _ = _ := by rw [hprod]

@[fun_prop]
theorem measurable_cholInvWishartPDFReal {m : ℕ} (n : ℝ) (U_Ω : PosDiagUpperTriangular m) :
    Measurable (cholInvWishartPDFReal n U_Ω) := by
  have heq : cholInvWishartPDFReal n U_Ω =
      (posDiagUpperRegion m).indicator fun u ↦
        ((2 : ℝ) ^ m * ∏ j : Fin m, u ⟨(j, j), le_rfl⟩ ^ (m - j.1)) *
          TauCeti.Probability.inverseWishartPDFReal n (U_Ω.1ᵀ * U_Ω.1)
            (upperTriangleGram m u) := by
    funext u
    by_cases hu : u ∈ posDiagUpperRegion m
    · rw [Set.indicator_of_mem hu,
        upperCholeskyJacobian_mul_inverseWishartPDFReal_eq_cholInvWishartPDFReal n U_Ω hu]
    · rw [Set.indicator_of_notMem hu, cholInvWishartPDFReal_of_notMem n U_Ω hu]
  rw [heq]
  refine Measurable.indicator ?_ (measurableSet_posDiagUpperRegion m)
  refine (measurable_const.mul (Finset.measurable_prod _ fun j _ ↦
    (measurable_pi_apply (⟨(j, j), le_rfl⟩ : TauCeti.upperTriangle m)).pow_const (m - j.1))).mul ?_
  exact (TauCeti.Probability.measurable_inverseWishartPDFReal n _).comp
    (measurable_upperTriangleGram m)

@[fun_prop]
theorem measurable_cholInvWishartPDF {m : ℕ} (n : ℝ) (U_Ω : PosDiagUpperTriangular m) :
    Measurable (cholInvWishartPDF n U_Ω) :=
  (measurable_cholInvWishartPDFReal n U_Ω).ennreal_ofReal

/-- **Cholesky-inverse-Wishart density theorem**: for $n > m - 1$, the Cholesky-inverse-Wishart
distribution $\mathrm{chol}\mathcal{W}^{-1}_m(n, U_\Omega)$ has density `cholInvWishartPDF n U_Ω`
with respect to Lebesgue measure `volume` on the upper-triangular coordinate space. -/
theorem cholInvWishartMeasure_eq_withDensity {m : ℕ} {n : ℝ} (hn : (m : ℝ) - 1 < n)
    (U_Ω : PosDiagUpperTriangular m) :
    cholInvWishartMeasure n U_Ω =
      (volume : Measure (TauCeti.upperTriangle m → ℝ)).withDensity (cholInvWishartPDF n U_Ω) := by
  have hΩ : (U_Ω.1ᵀ * U_Ω.1).PosDef := U_Ω.posDef_transpose_mul_self
  rw [cholInvWishartMeasure, TauCeti.Probability.inverseWishartMeasure_of_posDef hΩ hn,
    map_choleskyUpperCoordinates_comap_withDensity
      (TauCeti.Probability.measurable_inverseWishartPDF n (U_Ω.1ᵀ * U_Ω.1)),
    ← withDensity_indicator (measurableSet_posDiagUpperRegion m)]
  congr 1
  funext u
  by_cases hu : u ∈ posDiagUpperRegion m
  · rw [Set.indicator_of_mem hu, upperCholeskyJacobianDensity_def,
      TauCeti.Probability.inverseWishartPDF_def, cholInvWishartPDF_def,
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hu j).le _)),
      upperCholeskyJacobian_mul_inverseWishartPDFReal_eq_cholInvWishartPDFReal n U_Ω hu]
  · rw [Set.indicator_of_notMem hu, cholInvWishartPDF_of_notMem n U_Ω hu]

/-- Restricting Lebesgue measure to the positive-diagonal region gives the same
Cholesky-inverse-Wishart measure, since the density vanishes outside `posDiagUpperRegion m`. -/
theorem cholInvWishartMeasure_eq_restrict_withDensity {m : ℕ} {n : ℝ} (hn : (m : ℝ) - 1 < n)
    (U_Ω : PosDiagUpperTriangular m) :
    cholInvWishartMeasure n U_Ω =
      (volume.restrict (posDiagUpperRegion m)).withDensity (cholInvWishartPDF n U_Ω) := by
  rw [cholInvWishartMeasure_eq_withDensity hn U_Ω,
    ← withDensity_indicator (measurableSet_posDiagUpperRegion m)]
  congr 1
  funext u
  by_cases hu : u ∈ posDiagUpperRegion m <;> simp [hu]

/-- For $n > m - 1$, the Cholesky-inverse-Wishart distribution is a probability measure. -/
theorem isProbabilityMeasure_cholInvWishartMeasure {m : ℕ} {n : ℝ} (hn : (m : ℝ) - 1 < n)
    (U_Ω : PosDiagUpperTriangular m) :
    IsProbabilityMeasure (cholInvWishartMeasure n U_Ω) := by
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.inverseWishartMeasure n (U_Ω.1ᵀ * U_Ω.1)) :=
    TauCeti.Probability.isProbabilityMeasure_inverseWishartMeasure
      U_Ω.posDef_transpose_mul_self hn
  constructor
  have h := congrArg (fun μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) ↦
    μ Set.univ) (map_upperTriangleGram_cholInvWishartMeasure n U_Ω)
  change ((cholInvWishartMeasure n U_Ω).map (upperTriangleGram m)) Set.univ =
    (TauCeti.Probability.inverseWishartMeasure n (U_Ω.1ᵀ * U_Ω.1)) Set.univ at h
  rw [Measure.map_apply (measurable_upperTriangleGram m) MeasurableSet.univ,
    Set.preimage_univ] at h
  exact h.trans measure_univ

end Papers.arxiv_2310_15884
