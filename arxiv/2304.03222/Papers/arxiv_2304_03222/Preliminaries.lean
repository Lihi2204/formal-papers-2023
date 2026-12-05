module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Warren Hare, Gabriel Jarry-Bolduc, and Chayne Planiden, "A matrix algebra approach to approximate
Hessians", arXiv:2304.03222, https://arxiv.org/abs/2304.03222 (DOI: 10.1093/imanum/drad056, IMA
Journal of Numerical Analysis, 2023). Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_03222/README.md. -/

public import PaperLib.Analysis.Calculus.DomainTaylor
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries: Simplex Gradients, Generalized Simplex Hessians, and Subspace Projections

This module formalizes the foundational definitions, Moore–Penrose pseudoinverse identities over
`ℝ`, generalized simplex gradients, generalized simplex Hessians (GSH), generalized centered
simplex Hessians (GCSH), determinacy classifications, subspace projections, simplex gradient error
bounds, coordinate Hessian matrices, and order-`N` accuracy for Hare, Jarry-Bolduc, and Planiden,
*A matrix algebra approach to approximate Hessians* (`arXiv:2304.03222`).

## Main declarations

- **Direction matrices, sample sets, and normalization**:
  `colVec`, `sampleDirSet`, `matrixRadius`,
  `normalizedMatrix`, together with scaling, rank-positivity, and normalization
  identities.
- **Real Moore–Penrose pseudoinverse bridges**:
  `pinv_transpose`, `isSymm_mul_pinv`, `isSymm_pinv_mul`,
  `pinv_neg`, `pinv_smul_real`,
  `pinv_eq_inv_matrixRadius_smul`,
  `transpose_pinv_eq_inv_matrixRadius_smul`,
  `pinv_mul_eq_one_of_rank_eq_card`,
  `pinv_eq_inv_transpose_mul_self_of_rank_eq_card`,
  `mul_pinv_eq_one_of_rank_eq_card`,
  `pinv_eq_transpose_mul_inv_of_rank_eq_card`, and
  `pinv_diagonal_real`.
- **Generalized simplex gradient, GSH, and GCSH**:
  `simplexDiff`, `simplexGrad`, `simplexHessianDiff`,
  `simplexHessian`, `simplexHessianUnif`,
  `centeredSimplexHessian`, `centeredSimplexHessianUnif`, closed-form
  uniform factorization `simplexHessianUnif_eq_pinv_mul_pinv`, and forward and
  centered finite-difference recovery on diagonal direction matrices.
- **Determinacy classification**:
  `IsSUnderdetermined`, `IsSDetermined`,
  `IsSOverdetermined`, `IsSNondetermined`,
  `IsTUnderdetermined`, `IsTDetermined`,
  `IsTOverdetermined`, `IsTNondetermined`, pairwise disjointness,
  exhaustiveness, and column-space non-surjectivity in the underdetermined regime.
- **Subspace projections, simplex gradient error bound, coordinate Hessian, and order-`N`
  accuracy**:
  `projVec`, `norm_projVec_simplexGrad_sub_eq`,
  `norm_simplexGrad_sub_projVec_gradient_le`, `projSubspacePair`,
  `projSubspacePairUnif`, `hessianMatrix`, and
  `ProvidesOrderNAccuracy`.

## Source correspondence

From `main.tex`, Section `\label{sec:prelim}`:
- GSH notation and eq. `\eqref{eq:hat}` (lines 323–343): `colVec`,
  `sampleDirSet`, `matrixRadius`, `normalizedMatrix`,
  `simplexDiff`.
- Definition `\label{def:mpinverse}` and eq. `\eqref{eq:fullrowrank}` (lines 348–365):
  `pinv_transpose`–`pinv_diagonal_real`.
- Generalized simplex gradient (lines 369–373): `simplexGrad`,
  `simplexGrad_of_isUnit`, `simplexGrad_diagonal_apply`.
- Definition `\label{def:gsh}` and eq. `\eqref{eq:formulaGSH}` (lines 380–388):
  `simplexHessianDiff`, `simplexHessian`,
  `simplexHessianUnif`, `simplexHessianUnif_eq_pinv_mul_pinv`.
- Definition `\label{def:gcsh}` and eq. `\eqref{eq:centered2simplexHessian}` (lines 392–402):
  `centeredSimplexHessian`, `centeredSimplexHessianUnif`,
  `simplexHessianUnif_diagonal_apply`,
  `centeredSimplexHessianUnif_diagonal_apply`.
- Definition `\label{def:cases}` (lines 408–423): `IsSUnderdetermined`–
  `IsTNondetermined`, `mul_pinv_eq_one_iff_range_toEuclideanLin_eq_top`,
  `IsSUnderdetermined.mul_pinv_ne_one`,
  `IsTUnderdetermined.exists_mul_pinv_ne_one`.
- Proposition `\label{prop:GSGerror}` (lines 436–444): `projVec`,
  `norm_projVec_simplexGrad_sub_eq`,
  `norm_simplexGrad_sub_projVec_gradient_le`.
- Subspace pair projections (lines 448–458, 467): `projSubspacePair`,
  `projSubspacePairUnif`, `projSubspacePair_const`,
  `projSubspacePair_eq_self_of_rank_eq`.
- Definition `\label{df:orderNaccuracy}` (lines 462–468): `hessianMatrix`,
  `ProvidesOrderNAccuracy`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped Matrix RealInnerProductSpace ContDiff

namespace Papers.arxiv_2304_03222

/-! ### 1. Direction columns, sample sets, matrix radius, and normalization -/

section ColumnsAndRadius

/-- The `j`-th column of `A : Matrix (Fin n) (Fin m) ℝ` viewed as a vector in
`EuclideanSpace ℝ (Fin n)`. -/
def colVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ A i j)

/-- Definitional unfolding of `colVec`. -/
theorem colVec_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    colVec A j = WithLp.toLp 2 (fun i ↦ A i j) := rfl

@[simp, grind =]
theorem colVec_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) (i : Fin n) :
    colVec A j i = A i j := rfl

@[simp]
theorem ofLp_colVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    (colVec A j).ofLp = fun i ↦ A i j := rfl

@[simp]
theorem colVec_zero {n m : ℕ} (j : Fin m) :
    colVec (0 : Matrix (Fin n) (Fin m) ℝ) j = 0 := by
  ext i
  simp

@[simp]
theorem colVec_neg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    colVec (-A) j = -colVec A j := by
  ext i
  simp

@[simp]
theorem colVec_smul {n m : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    colVec (c • A) j = c • colVec A j := by
  ext i
  simp

@[simp]
theorem colVec_one {n : ℕ} (j : Fin n) :
    colVec (1 : Matrix (Fin n) (Fin n) ℝ) j = EuclideanSpace.single j 1 := by
  ext i
  simp [Matrix.one_apply, eq_comm]

/-- The `j`-th column of `Matrix.diagonal d` is `d j • EuclideanSpace.single j 1`. -/
theorem colVec_diagonal {n : ℕ} (d : Fin n → ℝ) (j : Fin n) :
    colVec (Matrix.diagonal d) j = d j • EuclideanSpace.single j 1 := by
  ext i
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- Reindexing columns on the right pulls back `colVec`. -/
theorem colVec_submatrix_right {n m p : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (e : Fin p → Fin m) (j : Fin p) :
    colVec (A.submatrix id e) j = colVec A (e j) := by
  ext i
  simp

/-- The `j`-th column of a matrix product `N * S` with square left factor `N` equals
`Matrix.toEuclideanCLM N (colVec S j)`. -/
theorem colVec_mul_eq_toEuclideanCLM {n m : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    colVec (N * S) j = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) N (colVec S j) := by
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- The `j`-th column of a general rectangular matrix product `N * S` equals
`N.toEuclideanLin (colVec S j)`. -/
theorem colVec_mul_eq_toEuclideanLin {p n m : ℕ} (N : Matrix (Fin p) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    colVec (N * S) j = N.toEuclideanLin (colVec S j) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Euclidean inner product of the `j`-th column of `S` with `v` as the `j`-th entry of
`Sᵀ *ᵥ v.ofLp`. -/
theorem inner_colVec_left {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) (j : Fin m)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪colVec S j, v⟫_ℝ = (Sᵀ *ᵥ v.ofLp) j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colVec_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Euclidean inner product of `v` with the `j`-th column of `S` as the `j`-th entry of
`Sᵀ *ᵥ v.ofLp`. -/
theorem inner_colVec_right {n m : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    ⟪v, colVec S j⟫_ℝ = (Sᵀ *ᵥ v.ofLp) j := by
  rw [real_inner_comm, inner_colVec_left]

/-- Finite set `x₀ ⊕ A` of shifted sample points `{x₀ + aʲ : j ∈ Fin m}` generated by the columns
of `A`. -/
noncomputable def sampleDirSet {n m : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  Finset.univ.image (fun j : Fin m ↦ x₀ + colVec A j)

/-- Definitional unfolding of `sampleDirSet`. -/
theorem sampleDirSet_def {n m : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ) :
    sampleDirSet x₀ A = Finset.univ.image (fun j : Fin m ↦ x₀ + colVec A j) := rfl

@[simp, grind =]
theorem mem_sampleDirSet_iff {n m : ℕ} {x₀ y : EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin m) ℝ} :
    y ∈ sampleDirSet x₀ A ↔ ∃ j : Fin m, x₀ + colVec A j = y := by
  simp [sampleDirSet_def]

/-- Radius `Δ_A = max_j ‖colVec A j‖` of a direction matrix `A : Matrix (Fin n) (Fin m) ℝ`
(equal to `0` when `m = 0`). -/
noncomputable def matrixRadius {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  @dite ℝ (Nonempty (Fin m)) (Classical.propDecidable _)
    (fun hm ↦ Finset.univ.sup' (@Finset.univ_nonempty (Fin m) _ hm) (fun j ↦ ‖colVec A j‖))
    (fun _ ↦ 0)

/-- Definitional unfolding of `matrixRadius`. -/
theorem matrixRadius_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    matrixRadius A =
      @dite ℝ (Nonempty (Fin m)) (Classical.propDecidable _)
        (fun hm ↦ Finset.univ.sup' (@Finset.univ_nonempty (Fin m) _ hm) (fun j ↦ ‖colVec A j‖))
        (fun _ ↦ 0) := rfl

/-- The radius of any direction matrix is nonnegative. -/
theorem matrixRadius_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ matrixRadius A := by
  rw [matrixRadius_def]
  split_ifs with hm
  · obtain ⟨j₀⟩ := hm
    exact (norm_nonneg _).trans
      (Finset.le_sup' (fun j ↦ ‖colVec A j‖) (Finset.mem_univ j₀))
  · exact le_rfl

/-- Every column of `A` has Euclidean norm bounded above by `matrixRadius A`. -/
theorem norm_colVec_le_matrixRadius {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    ‖colVec A j‖ ≤ matrixRadius A := by
  have hm : Nonempty (Fin m) := ⟨j⟩
  rw [matrixRadius_def, dite_eq_left_of_eq_true (eq_true hm)]
  exact Finset.le_sup' (fun k ↦ ‖colVec A k‖) (Finset.mem_univ j)

/-- For `0 ≤ c`, `matrixRadius A ≤ c` holds if and only if every column of `A` has norm at most
`c`. -/
theorem matrixRadius_le_iff {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    matrixRadius A ≤ c ↔ ∀ j : Fin m, ‖colVec A j‖ ≤ c := by
  rw [matrixRadius_def]
  split_ifs with hm
  · simp [Finset.sup'_le_iff]
  · have : IsEmpty (Fin m) := not_nonempty_iff.mp hm
    simp [hc]

/-- When `Fin m` is nonempty, `matrixRadius A` is attained by the Euclidean norm of some column of
`A`. -/
theorem exists_norm_colVec_eq_matrixRadius {n m : ℕ} [hm : Nonempty (Fin m)]
    (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ j : Fin m, ‖colVec A j‖ = matrixRadius A := by
  rw [matrixRadius_def, dite_eq_left_of_eq_true (eq_true hm)]
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup' (@Finset.univ_nonempty (Fin m) _ hm) (fun k ↦ ‖colVec A k‖)
  exact ⟨j, hj.symm⟩

/-- `matrixRadius A` vanishes if and only if `A = 0`. -/
theorem matrixRadius_eq_zero_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    matrixRadius A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    have hj : ‖colVec A j‖ ≤ 0 := h ▸ norm_colVec_le_matrixRadius A j
    have hcz : colVec A j = 0 := norm_le_zero_iff.mp hj
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hcz
  · subst h
    exact le_antisymm ((matrixRadius_le_iff le_rfl).mpr fun j ↦ by simp) (matrixRadius_nonneg 0)

@[simp]
theorem matrixRadius_zero {n m : ℕ} : matrixRadius (0 : Matrix (Fin n) (Fin m) ℝ) = 0 :=
  (matrixRadius_eq_zero_iff 0).mpr rfl

/-- `matrixRadius A` is strictly positive if and only if `A ≠ 0`. -/
theorem matrixRadius_pos_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    0 < matrixRadius A ↔ A ≠ 0 := by
  rw [(matrixRadius_nonneg A).lt_iff_ne', ne_eq, matrixRadius_eq_zero_iff]

/-- `matrixRadius A` is strictly positive if and only if `A` has nonzero rank. -/
theorem matrixRadius_pos_iff_rank_ne_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    0 < matrixRadius A ↔ A.rank ≠ 0 := by
  rw [matrixRadius_pos_iff, ne_eq, ne_eq, not_iff_not]
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  exact ⟨fun h ↦ by subst h; ext v i; simp,
    fun h ↦ Matrix.ext fun i j ↦ by
      have hv := congrArg (fun u : Fin n → ℝ ↦ u i) (LinearMap.congr_fun h (Pi.single j 1))
      simpa [Matrix.mulVec_single_one] using hv⟩

@[simp]
theorem matrixRadius_neg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    matrixRadius (-A) = matrixRadius A := by
  refine le_antisymm ?_ ?_
  · rw [matrixRadius_le_iff (matrixRadius_nonneg A)]
    intro j
    simpa using norm_colVec_le_matrixRadius A j
  · rw [matrixRadius_le_iff (matrixRadius_nonneg (-A))]
    intro j
    simpa using norm_colVec_le_matrixRadius (-A) j

/-- Positive homogeneity of `matrixRadius` under real scalar multiplication. -/
theorem matrixRadius_smul {n m : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    matrixRadius (c • A) = |c| * matrixRadius A := by
  refine le_antisymm ?_ ?_
  · rw [matrixRadius_le_iff (mul_nonneg (abs_nonneg c) (matrixRadius_nonneg A))]
    intro j
    rw [colVec_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_colVec_le_matrixRadius A j) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_inv_mul_iff₀ hpos]
      rw [matrixRadius_le_iff (mul_nonneg (inv_nonneg.mpr hpos.le) (matrixRadius_nonneg (c • A)))]
      intro j
      have hj := norm_colVec_le_matrixRadius (c • A) j
      rw [colVec_smul, norm_smul, Real.norm_eq_abs] at hj
      exact (le_inv_mul_iff₀ hpos).mpr hj

/-- Normalized direction matrix `\widehat{A} = (matrixRadius A)⁻¹ • A`. -/
noncomputable def normalizedMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  (matrixRadius A)⁻¹ • A

/-- Definitional unfolding of `normalizedMatrix`. -/
theorem normalizedMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    normalizedMatrix A = (matrixRadius A)⁻¹ • A := rfl

/-- Scaling `normalizedMatrix A` by `matrixRadius A` recovers `A` whenever `A ≠ 0`. -/
theorem smul_normalizedMatrix {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} (hA : A ≠ 0) :
    matrixRadius A • normalizedMatrix A = A := by
  have hr : matrixRadius A ≠ 0 := ((matrixRadius_pos_iff A).mpr hA).ne'
  rw [normalizedMatrix_def, smul_inv_smul₀ hr]

/-- Any nonzero matrix has unit radius after normalization. -/
theorem matrixRadius_normalizedMatrix {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} (hA : A ≠ 0) :
    matrixRadius (normalizedMatrix A) = 1 := by
  have hr : 0 < matrixRadius A := (matrixRadius_pos_iff A).mpr hA
  rw [normalizedMatrix_def, matrixRadius_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']

end ColumnsAndRadius

/-! ### 2. Real Moore–Penrose pseudoinverse bridges -/

section RealPinv

/-- The Moore–Penrose pseudoinverse of the transpose of a real matrix equals the transpose of its
Moore–Penrose pseudoinverse. -/
theorem pinv_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Aᵀ.pinv = A.pinvᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose A

/-- Over `ℝ`, the left range projector `A * A.pinv` is symmetric. -/
theorem isSymm_mul_pinv {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    (A * A.pinv).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.isHermitian_mul_pinv A).eq

/-- Over `ℝ`, the right row-space projector `A.pinv * A` is symmetric. -/
theorem isSymm_pinv_mul {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    (A.pinv * A).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.isHermitian_pinv_mul A).eq

/-- Scalar-inversion law `(c • A).pinv = c⁻¹ • A.pinv` for the real Moore–Penrose pseudoinverse. -/
theorem pinv_smul_real {n m : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    (c • A).pinv = c⁻¹ • A.pinv := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    have hmul₁ : (c • A) * (c⁻¹ • A.pinv) = A * A.pinv := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hmul₂ : (c⁻¹ • A.pinv) * (c • A) = A.pinv * A := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [Matrix.isMoorePenroseInverse_iff, hmul₁, hmul₂]
    refine ⟨?_, ?_, Matrix.isHermitian_mul_pinv A, Matrix.isHermitian_pinv_mul A⟩
    · rw [Matrix.mul_smul, Matrix.mul_pinv_mul_self]
    · rw [Matrix.mul_smul, Matrix.pinv_mul_self_mul_pinv]

/-- Negation commutes with the real Moore–Penrose pseudoinverse: `(-A).pinv = -A.pinv`. -/
theorem pinv_neg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    (-A).pinv = -A.pinv := by
  simpa using pinv_smul_real (-1 : ℝ) A

/-- Rescaling identity `A.pinv = (matrixRadius A)⁻¹ • (normalizedMatrix A).pinv`. -/
theorem pinv_eq_inv_matrixRadius_smul {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    A.pinv = (matrixRadius A)⁻¹ • (normalizedMatrix A).pinv := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hr : matrixRadius A ≠ 0 := ((matrixRadius_pos_iff A).mpr hA).ne'
    rw [normalizedMatrix_def, pinv_smul_real, inv_inv, inv_smul_smul₀ hr]

/-- Transposed rescaling identity `Aᵀ.pinv = (matrixRadius A)⁻¹ • (normalizedMatrix A)ᵀ.pinv`. -/
theorem transpose_pinv_eq_inv_matrixRadius_smul {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Aᵀ.pinv = (matrixRadius A)⁻¹ • (normalizedMatrix A)ᵀ.pinv := by
  rw [pinv_transpose, pinv_transpose, pinv_eq_inv_matrixRadius_smul A, Matrix.transpose_smul]

/-- Closed-form Moore–Penrose pseudoinverse `A.pinv = (Aᵀ * A)⁻¹ * Aᵀ` for a full-column-rank
real matrix `A` (`A.rank = m`). -/
theorem pinv_eq_inv_transpose_mul_self_of_rank_eq_card {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A.rank = m) :
    A.pinv = (Aᵀ * A)⁻¹ * Aᵀ := by
  have hinj : Function.Injective A.mulVec :=
    A.rank_eq_card_iff_mulVec_injective.mp (by simpa using hA)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_mulVec_injective hinj

/-- Left-inverse property `A.pinv * A = 1` for a full-column-rank real matrix (`A.rank = m`). -/
theorem pinv_mul_eq_one_of_rank_eq_card {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A.rank = m) :
    A.pinv * A = 1 := by
  have hunit : IsUnit (Aᵀ * A) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mpr (by simpa using hA)
  have hdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [pinv_eq_inv_transpose_mul_self_of_rank_eq_card hA, Matrix.mul_assoc,
    (Aᵀ * A).nonsing_inv_mul hdet]

/-- Closed-form Moore–Penrose pseudoinverse `A.pinv = Aᵀ * (A * Aᵀ)⁻¹` for a full-row-rank
real matrix `A` (`A.rank = n`). -/
theorem pinv_eq_transpose_mul_inv_of_rank_eq_card {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A.rank = n) :
    A.pinv = Aᵀ * (A * Aᵀ)⁻¹ := by
  have hinj : Function.Injective A.vecMul :=
    A.rank_eq_card_iff_vecMul_injective.mp (by simpa using hA)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_vecMul_injective hinj

/-- Right-inverse property `A * A.pinv = 1` for a full-row-rank real matrix (`A.rank = n`). -/
theorem mul_pinv_eq_one_of_rank_eq_card {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A.rank = n) :
    A * A.pinv = 1 := by
  have hAT : Aᵀ.rank = n := by rwa [Matrix.rank_transpose]
  have h := congrArg Matrix.transpose (pinv_mul_eq_one_of_rank_eq_card hAT)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, pinv_transpose,
    Matrix.transpose_one] using h

/-- Moore–Penrose pseudoinverse of a real diagonal matrix. -/
theorem pinv_diagonal_real {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).pinv = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rcases eq_or_ne (d i) 0 with h | h <;> simp [h]
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    rcases eq_or_ne (d i) 0 with h | h <;> simp [h]
  · rw [Matrix.diagonal_mul_diagonal, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  · rw [Matrix.diagonal_mul_diagonal, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]

end RealPinv

/-! ### 3. Generalized simplex gradient, GSH, and GCSH -/

section SimplexOperators

/-- Vector `\delta_s(x₀; T)` of forward function differences `f (x₀ + tʲ) - f x₀` along the columns
of `T : Matrix (Fin n) (Fin k) ℝ`. -/
def simplexDiff {n k : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : Matrix (Fin n) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ f (x₀ + colVec T j) - f x₀)

/-- Definitional unfolding of `simplexDiff`. -/
theorem simplexDiff_def {n k : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : Matrix (Fin n) (Fin k) ℝ) :
    simplexDiff f x₀ T = WithLp.toLp 2 (fun j ↦ f (x₀ + colVec T j) - f x₀) := rfl

@[simp, grind =]
theorem simplexDiff_apply {n k : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    simplexDiff f x₀ T j = f (x₀ + colVec T j) - f x₀ := rfl

/-- Generalized simplex gradient `\nabla_s f(x₀; S) = (Sᵀ)† \delta_s(x₀; S)` of `f` at `x₀` over
direction matrix `S : Matrix (Fin n) (Fin m) ℝ`. -/
noncomputable def simplexGrad {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Sᵀ.pinv.toEuclideanLin (simplexDiff f x₀ S)

/-- Definitional unfolding of `simplexGrad`. -/
theorem simplexGrad_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin m) ℝ) :
    simplexGrad f x₀ S = Sᵀ.pinv.toEuclideanLin (simplexDiff f x₀ S) := rfl

/-- Underlying coordinate array `(Sᵀ)† *ᵥ \delta_s(x₀; S)` of `simplexGrad f x₀ S`. -/
theorem ofLp_simplexGrad {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin m) ℝ) :
    (simplexGrad f x₀ S).ofLp = Sᵀ.pinv *ᵥ (simplexDiff f x₀ S).ofLp := rfl

/-- For a square invertible direction matrix `S`, `simplexGrad f x₀ S` reduces to the classical
simplex gradient `(Sᵀ)⁻¹ \delta_s(x₀; S)`. -/
theorem simplexGrad_of_isUnit {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S) :
    simplexGrad f x₀ S =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Sᵀ)⁻¹ (simplexDiff f x₀ S) := by
  have hST : IsUnit Sᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hS
  rw [simplexGrad_def, Matrix.IsUnit.pinv_eq_inv hST, Matrix.toEuclideanCLM_apply]

/-- When `S = Matrix.diagonal h` and `h i ≠ 0`, the `i`-th coordinate of `simplexGrad f x₀ S`
equals the forward finite difference `(f (x₀ + h i • eᵢ) - f x₀) / h i`. -/
theorem simplexGrad_diagonal_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (h : Fin n → ℝ) {i : Fin n} (hi : h i ≠ 0) :
    simplexGrad f x₀ (Matrix.diagonal h) i =
      (f (x₀ + h i • EuclideanSpace.single i 1) - f x₀) / h i := by
  refine (eq_div_iff hi).mpr ?_
  change ((Matrix.diagonal h)ᵀ.pinv *ᵥ (simplexDiff f x₀ (Matrix.diagonal h)).ofLp) i * h i = _
  rw [Matrix.diagonal_transpose, pinv_diagonal_real, Matrix.mulVec_diagonal, simplexDiff_apply,
    colVec_diagonal, mul_right_comm, inv_mul_cancel₀ hi, one_mul]

/-- Second-order simplex gradient difference matrix `\delta_s^2(x₀; S, T_{1:m})` of size `m × n`,
whose `i`-th row is `(\nabla_s f(x₀ + sⁱ; Tᵢ) - \nabla_s f(x₀; Tᵢ))ᵀ`. -/
noncomputable def simplexHessianDiff {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i p ↦ (simplexGrad f (x₀ + colVec S i) (T i) - simplexGrad f x₀ (T i)) p

/-- Definitional unfolding of `simplexHessianDiff`. -/
theorem simplexHessianDiff_def {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    simplexHessianDiff f x₀ S T =
      Matrix.of fun i p ↦ (simplexGrad f (x₀ + colVec S i) (T i) - simplexGrad f x₀ (T i)) p := rfl

@[simp, grind =]
theorem simplexHessianDiff_apply {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ)
    (i : Fin m) (p : Fin n) :
    simplexHessianDiff f x₀ S T i p =
      (simplexGrad f (x₀ + colVec S i) (T i) - simplexGrad f x₀ (T i)) p := rfl

/-- Row representation of `simplexHessianDiff` via vector-matrix multiplication by `(T i).pinv`. -/
theorem simplexHessianDiff_apply_eq_vecMul_pinv {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ)
    (i : Fin m) (p : Fin n) :
    simplexHessianDiff f x₀ S T i p =
      (((simplexDiff f (x₀ + colVec S i) (T i) - simplexDiff f x₀ (T i)).ofLp) ᵥ*
        (T i).pinv) p := by
  rw [simplexHessianDiff_apply]
  change (WithLp.ofLp (simplexGrad f (x₀ + colVec S i) (T i)) p -
    WithLp.ofLp (simplexGrad f x₀ (T i)) p) = _
  rw [ofLp_simplexGrad, ofLp_simplexGrad, ← Pi.sub_apply, ← Matrix.mulVec_sub,
    pinv_transpose, Matrix.mulVec_transpose]
  rfl

/-- Generalized simplex Hessian (GSH) `\nabla_s^2 f(x₀; S, T_{1:m}) = (Sᵀ)† \delta_s^2(x₀; S, T)`.
-/
noncomputable def simplexHessian {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Sᵀ.pinv * simplexHessianDiff f x₀ S T

/-- Definitional unfolding of `simplexHessian`. -/
theorem simplexHessian_def {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    simplexHessian f x₀ S T = Sᵀ.pinv * simplexHessianDiff f x₀ S T := rfl

/-- Generalized simplex Hessian `\nabla_s^2 f(x₀; S, \overline{T})` with uniform second-stage
direction matrix `Tbar`. -/
noncomputable def simplexHessianUnif {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  simplexHessian f x₀ S (fun _ ↦ Tbar)

/-- Definitional unfolding of `simplexHessianUnif`. -/
theorem simplexHessianUnif_def {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    simplexHessianUnif f x₀ S Tbar = simplexHessian f x₀ S (fun _ ↦ Tbar) := rfl

@[simp]
theorem simplexHessian_const {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    simplexHessian f x₀ S (fun _ ↦ Tbar) = simplexHessianUnif f x₀ S Tbar := rfl

/-- Closed-form two-sided pseudoinverse factorization of `simplexHessianUnif`. -/
theorem simplexHessianUnif_eq_pinv_mul_pinv {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    simplexHessianUnif f x₀ S Tbar =
      Sᵀ.pinv *
        Matrix.of (fun i j ↦
          f (x₀ + colVec S i + colVec Tbar j) - f (x₀ + colVec S i) -
            f (x₀ + colVec Tbar j) + f x₀) *
        Tbar.pinv := by
  rw [simplexHessianUnif_def, simplexHessian_def, Matrix.mul_assoc]
  congr 1
  ext i p
  rw [simplexHessianDiff_apply_eq_vecMul_pinv, Matrix.vecMul, dotProduct, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (simplexDiff f (x₀ + colVec S i) Tbar j - simplexDiff f x₀ Tbar j) * Tbar.pinv j p = _
  rw [simplexDiff_apply, simplexDiff_apply, Matrix.of_apply]
  ring

/-- Generalized centered simplex Hessian (GCSH)
`\nabla_c^2 f(x₀; S, T_{1:m}) = (1 / 2) • (\nabla_s^2 f(x₀; S, T) + \nabla_s^2 f(x₀; -S, -T))`. -/
noncomputable def centeredSimplexHessian {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (simplexHessian f x₀ S T + simplexHessian f x₀ (-S) (fun i ↦ -T i))

/-- Definitional unfolding of `centeredSimplexHessian`. -/
theorem centeredSimplexHessian_def {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    centeredSimplexHessian f x₀ S T =
      (1 / 2 : ℝ) • (simplexHessian f x₀ S T + simplexHessian f x₀ (-S) (fun i ↦ -T i)) := rfl

/-- Generalized centered simplex Hessian `\nabla_c^2 f(x₀; S, \overline{T})` with uniform
second-stage direction matrix `Tbar`. -/
noncomputable def centeredSimplexHessianUnif {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  centeredSimplexHessian f x₀ S (fun _ ↦ Tbar)

/-- Definitional unfolding of `centeredSimplexHessianUnif`. -/
theorem centeredSimplexHessianUnif_def {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    centeredSimplexHessianUnif f x₀ S Tbar = centeredSimplexHessian f x₀ S (fun _ ↦ Tbar) := rfl

@[simp]
theorem centeredSimplexHessian_const {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    centeredSimplexHessian f x₀ S (fun _ ↦ Tbar) = centeredSimplexHessianUnif f x₀ S Tbar := rfl

/-- Decomposition of `centeredSimplexHessianUnif` as the average of forward and reflected uniform
generalized simplex Hessians. -/
theorem centeredSimplexHessianUnif_eq {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    centeredSimplexHessianUnif f x₀ S Tbar =
      (1 / 2 : ℝ) • (simplexHessianUnif f x₀ S Tbar + simplexHessianUnif f x₀ (-S) (-Tbar)) := by
  rw [centeredSimplexHessianUnif_def, centeredSimplexHessian_def, simplexHessian_const,
    simplexHessian_const]

/-- When `S = Tbar = Matrix.diagonal h` with `h i ≠ 0` and `h j ≠ 0`, the `(i, j)`-entry of
`simplexHessianUnif` recovers the forward finite-difference second partial derivative quotient. -/
theorem simplexHessianUnif_diagonal_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (h : Fin n → ℝ) {i j : Fin n} (hi : h i ≠ 0) (hj : h j ≠ 0) :
    simplexHessianUnif f x₀ (Matrix.diagonal h) (Matrix.diagonal h) i j =
      (f (x₀ + h i • EuclideanSpace.single i 1 + h j • EuclideanSpace.single j 1) -
        f (x₀ + h i • EuclideanSpace.single i 1) -
        f (x₀ + h j • EuclideanSpace.single j 1) + f x₀) / (h i * h j) := by
  refine (eq_div_iff (mul_ne_zero hi hj)).mpr ?_
  rw [simplexHessianUnif_eq_pinv_mul_pinv, Matrix.diagonal_transpose, pinv_diagonal_real,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, colVec_diagonal, colVec_diagonal]
  have hcancel :
      (h i)⁻¹ *
          (f (x₀ + h i • EuclideanSpace.single i 1 + h j • EuclideanSpace.single j 1) -
            f (x₀ + h i • EuclideanSpace.single i 1) -
            f (x₀ + h j • EuclideanSpace.single j 1) + f x₀) *
          (h j)⁻¹ * (h i * h j) =
        ((h i)⁻¹ * h i) * ((h j)⁻¹ * h j) *
          (f (x₀ + h i • EuclideanSpace.single i 1 + h j • EuclideanSpace.single j 1) -
            f (x₀ + h i • EuclideanSpace.single i 1) -
            f (x₀ + h j • EuclideanSpace.single j 1) + f x₀) := by ring
  rw [hcancel, inv_mul_cancel₀ hi, inv_mul_cancel₀ hj, one_mul, one_mul]

/-- When `S = Tbar = Matrix.diagonal h` with `h i ≠ 0` and `h j ≠ 0`, the `(i, j)`-entry of
`centeredSimplexHessianUnif` recovers the centered finite-difference second partial derivative
quotient. -/
theorem centeredSimplexHessianUnif_diagonal_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (h : Fin n → ℝ) {i j : Fin n} (hi : h i ≠ 0) (hj : h j ≠ 0) :
    centeredSimplexHessianUnif f x₀ (Matrix.diagonal h) (Matrix.diagonal h) i j =
      (f (x₀ + h i • EuclideanSpace.single i 1 + h j • EuclideanSpace.single j 1) +
        f (x₀ - h i • EuclideanSpace.single i 1 - h j • EuclideanSpace.single j 1) -
        f (x₀ + h i • EuclideanSpace.single i 1) -
        f (x₀ - h i • EuclideanSpace.single i 1) -
        f (x₀ + h j • EuclideanSpace.single j 1) -
        f (x₀ - h j • EuclideanSpace.single j 1) + 2 * f x₀) / (2 * h i * h j) := by
  have hneg_diag : -Matrix.diagonal h = Matrix.diagonal (-h) := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · simp
    · simp [hab]
  have hni : (-h) i ≠ 0 := neg_ne_zero.mpr hi
  have hnj : (-h) j ≠ 0 := neg_ne_zero.mpr hj
  rw [centeredSimplexHessianUnif_eq, Matrix.smul_apply, Matrix.add_apply, hneg_diag,
    simplexHessianUnif_diagonal_apply f x₀ h hi hj,
    simplexHessianUnif_diagonal_apply f x₀ (-h) hni hnj]
  simp only [Pi.neg_apply, neg_smul, neg_mul_neg, ← sub_eq_add_neg, smul_eq_mul, ← add_div]
  have h2 : (2 : ℝ) * h i * h j ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hi) hj
  refine (eq_div_iff h2).mpr ?_
  have hprod : h i * h j ≠ 0 := mul_ne_zero hi hj
  calc (1 / 2 : ℝ) *
        ((f (x₀ + h i • EuclideanSpace.single i 1 + h j • EuclideanSpace.single j 1) -
            f (x₀ + h i • EuclideanSpace.single i 1) -
            f (x₀ + h j • EuclideanSpace.single j 1) + f x₀ +
          (f (x₀ - h i • EuclideanSpace.single i 1 - h j • EuclideanSpace.single j 1) -
            f (x₀ - h i • EuclideanSpace.single i 1) -
            f (x₀ - h j • EuclideanSpace.single j 1) + f x₀)) / (h i * h j)) *
        (2 * h i * h j)
      = ((f (x₀ + h i • EuclideanSpace.single i 1 + h j • EuclideanSpace.single j 1) -
            f (x₀ + h i • EuclideanSpace.single i 1) -
            f (x₀ + h j • EuclideanSpace.single j 1) + f x₀ +
          (f (x₀ - h i • EuclideanSpace.single i 1 - h j • EuclideanSpace.single j 1) -
            f (x₀ - h i • EuclideanSpace.single i 1) -
            f (x₀ - h j • EuclideanSpace.single j 1) + f x₀)) / (h i * h j)) *
          (h i * h j) := by ring
    _ = f (x₀ + h i • EuclideanSpace.single i 1 + h j • EuclideanSpace.single j 1) +
        f (x₀ - h i • EuclideanSpace.single i 1 - h j • EuclideanSpace.single j 1) -
        f (x₀ + h i • EuclideanSpace.single i 1) -
        f (x₀ - h i • EuclideanSpace.single i 1) -
        f (x₀ + h j • EuclideanSpace.single j 1) -
        f (x₀ - h j • EuclideanSpace.single j 1) + 2 * f x₀ := by
        rw [div_mul_cancel₀ _ hprod]
        ring

end SimplexOperators

/-! ### 4. Determinacy classification -/

section Determinacy

/-- `S : Matrix (Fin n) (Fin m) ℝ` is `S`-underdetermined if it is non-square and has full column
rank `m`. -/
def IsSUnderdetermined {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  n ≠ m ∧ S.rank = m

/-- Definitional equivalence for `IsSUnderdetermined`. -/
theorem isSUnderdetermined_def {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    IsSUnderdetermined S ↔ n ≠ m ∧ S.rank = m := Iff.rfl

@[simp, grind =]
theorem isSUnderdetermined_iff {n m : ℕ} {S : Matrix (Fin n) (Fin m) ℝ} :
    IsSUnderdetermined S ↔ n ≠ m ∧ S.rank = m := Iff.rfl

/-- `S : Matrix (Fin n) (Fin m) ℝ` is `S`-determined if it is square and has full rank `n`. -/
def IsSDetermined {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  n = m ∧ S.rank = n

/-- Definitional equivalence for `IsSDetermined`. -/
theorem isSDetermined_def {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    IsSDetermined S ↔ n = m ∧ S.rank = n := Iff.rfl

@[simp, grind =]
theorem isSDetermined_iff {n m : ℕ} {S : Matrix (Fin n) (Fin m) ℝ} :
    IsSDetermined S ↔ n = m ∧ S.rank = n := Iff.rfl

/-- `S : Matrix (Fin n) (Fin m) ℝ` is `S`-overdetermined if it is non-square and has full row rank
`n`. -/
def IsSOverdetermined {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  n ≠ m ∧ S.rank = n

/-- Definitional equivalence for `IsSOverdetermined`. -/
theorem isSOverdetermined_def {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    IsSOverdetermined S ↔ n ≠ m ∧ S.rank = n := Iff.rfl

@[simp, grind =]
theorem isSOverdetermined_iff {n m : ℕ} {S : Matrix (Fin n) (Fin m) ℝ} :
    IsSOverdetermined S ↔ n ≠ m ∧ S.rank = n := Iff.rfl

/-- `S : Matrix (Fin n) (Fin m) ℝ` is `S`-nondetermined if it is neither underdetermined,
determined, nor overdetermined. -/
def IsSNondetermined {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ¬ IsSUnderdetermined S ∧ ¬ IsSDetermined S ∧ ¬ IsSOverdetermined S

/-- Definitional equivalence for `IsSNondetermined`. -/
theorem isSNondetermined_def {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    IsSNondetermined S ↔
      ¬ IsSUnderdetermined S ∧ ¬ IsSDetermined S ∧ ¬ IsSOverdetermined S := Iff.rfl

@[simp, grind =]
theorem isSNondetermined_iff {n m : ℕ} {S : Matrix (Fin n) (Fin m) ℝ} :
    IsSNondetermined S ↔
      ¬ IsSUnderdetermined S ∧ ¬ IsSDetermined S ∧ ¬ IsSOverdetermined S := Iff.rfl

/-- Pairwise disjointness of the four `S`-determinacy classes. -/
theorem isS_cases_disjoint {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    (¬ (IsSUnderdetermined S ∧ IsSDetermined S)) ∧
    (¬ (IsSUnderdetermined S ∧ IsSOverdetermined S)) ∧
    (¬ (IsSDetermined S ∧ IsSOverdetermined S)) ∧
    (¬ (IsSUnderdetermined S ∧ IsSNondetermined S)) ∧
    (¬ (IsSDetermined S ∧ IsSNondetermined S)) ∧
    (¬ (IsSOverdetermined S ∧ IsSNondetermined S)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega

/-- Exhaustiveness of the four `S`-determinacy classes. -/
theorem isS_cases_exhaustive {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    IsSUnderdetermined S ∨ IsSDetermined S ∨ IsSOverdetermined S ∨ IsSNondetermined S := by
  rw [isSNondetermined_iff]
  tauto

/-- A family `T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ` is `T_{1:m}`-underdetermined if every
`T i` has full column rank `k i` and at least one `T i` is non-square. -/
def IsTUnderdetermined {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) : Prop :=
  (∀ i, (T i).rank = k i) ∧ ∃ i, k i ≠ n

/-- Definitional equivalence for `IsTUnderdetermined`. -/
theorem isTUnderdetermined_def {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    IsTUnderdetermined T ↔ (∀ i, (T i).rank = k i) ∧ ∃ i, k i ≠ n := Iff.rfl

@[simp, grind =]
theorem isTUnderdetermined_iff {n m : ℕ} {k : Fin m → ℕ}
    {T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ} :
    IsTUnderdetermined T ↔ (∀ i, (T i).rank = k i) ∧ ∃ i, k i ≠ n := Iff.rfl

/-- A family `T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ` is `T_{1:m}`-determined if every
`T i` is square (`k i = n`) and has full rank `n`. -/
def IsTDetermined {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) : Prop :=
  ∀ i, k i = n ∧ (T i).rank = n

/-- Definitional equivalence for `IsTDetermined`. -/
theorem isTDetermined_def {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    IsTDetermined T ↔ ∀ i, k i = n ∧ (T i).rank = n := Iff.rfl

@[simp, grind =]
theorem isTDetermined_iff {n m : ℕ} {k : Fin m → ℕ}
    {T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ} :
    IsTDetermined T ↔ ∀ i, k i = n ∧ (T i).rank = n := Iff.rfl

/-- A family `T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ` is `T_{1:m}`-overdetermined if every
`T i` has full row rank `n` and at least one `T i` is non-square. -/
def IsTOverdetermined {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) : Prop :=
  (∀ i, (T i).rank = n) ∧ ∃ i, k i ≠ n

/-- Definitional equivalence for `IsTOverdetermined`. -/
theorem isTOverdetermined_def {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    IsTOverdetermined T ↔ (∀ i, (T i).rank = n) ∧ ∃ i, k i ≠ n := Iff.rfl

@[simp, grind =]
theorem isTOverdetermined_iff {n m : ℕ} {k : Fin m → ℕ}
    {T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ} :
    IsTOverdetermined T ↔ (∀ i, (T i).rank = n) ∧ ∃ i, k i ≠ n := Iff.rfl

/-- A family `T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ` is `T_{1:m}`-nondetermined if it is
neither underdetermined, determined, nor overdetermined. -/
def IsTNondetermined {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) : Prop :=
  ¬ IsTUnderdetermined T ∧ ¬ IsTDetermined T ∧ ¬ IsTOverdetermined T

/-- Definitional equivalence for `IsTNondetermined`. -/
theorem isTNondetermined_def {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    IsTNondetermined T ↔
      ¬ IsTUnderdetermined T ∧ ¬ IsTDetermined T ∧ ¬ IsTOverdetermined T := Iff.rfl

@[simp, grind =]
theorem isTNondetermined_iff {n m : ℕ} {k : Fin m → ℕ}
    {T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ} :
    IsTNondetermined T ↔
      ¬ IsTUnderdetermined T ∧ ¬ IsTDetermined T ∧ ¬ IsTOverdetermined T := Iff.rfl

/-- Pairwise disjointness of the four `T_{1:m}`-determinacy classes. -/
theorem isT_cases_disjoint {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    (¬ (IsTUnderdetermined T ∧ IsTDetermined T)) ∧
    (¬ (IsTUnderdetermined T ∧ IsTOverdetermined T)) ∧
    (¬ (IsTDetermined T ∧ IsTOverdetermined T)) ∧
    (¬ (IsTUnderdetermined T ∧ IsTNondetermined T)) ∧
    (¬ (IsTDetermined T ∧ IsTNondetermined T)) ∧
    (¬ (IsTOverdetermined T ∧ IsTNondetermined T)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_, i, hi⟩, hD⟩; exact hi (hD i).1
  · rintro ⟨⟨hU, i, hi⟩, ⟨hO, _⟩⟩; exact hi ((hU i).symm.trans (hO i))
  · rintro ⟨hD, ⟨_, i, hi⟩⟩; exact hi (hD i).1
  · rintro ⟨hU, hN⟩; exact hN.1 hU
  · rintro ⟨hD, hN⟩; exact hN.2.1 hD
  · rintro ⟨hO, hN⟩; exact hN.2.2 hO

/-- Exhaustiveness of the four `T_{1:m}`-determinacy classes. -/
theorem isT_cases_exhaustive {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    IsTUnderdetermined T ∨ IsTDetermined T ∨ IsTOverdetermined T ∨ IsTNondetermined T := by
  rw [isTNondetermined_iff]
  tauto

/-- `S * S.pinv = 1` holds if and only if the column space `LinearMap.range S.toEuclideanLin`
spans all of `EuclideanSpace ℝ (Fin n)`. -/
theorem mul_pinv_eq_one_iff_range_toEuclideanLin_eq_top {n m : ℕ}
    (S : Matrix (Fin n) (Fin m) ℝ) :
    S * S.pinv = 1 ↔ LinearMap.range S.toEuclideanLin = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Submodule.eq_top_iff']
    intro y
    refine ⟨S.pinv.toEuclideanLin y, ?_⟩
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, h]
  · refine Matrix.toEuclideanLin.injective (LinearMap.ext fun y ↦ ?_)
    have hy : y ∈ LinearMap.range S.toEuclideanLin := h ▸ Submodule.mem_top
    obtain ⟨x, rfl⟩ := hy
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]

/-- `S * S.pinv ≠ 1` holds if and only if `LinearMap.range S.toEuclideanLin ≠ ⊤`. -/
theorem mul_pinv_ne_one_iff_range_toEuclideanLin_ne_top {n m : ℕ}
    (S : Matrix (Fin n) (Fin m) ℝ) :
    S * S.pinv ≠ 1 ↔ LinearMap.range S.toEuclideanLin ≠ ⊤ :=
  not_congr (mul_pinv_eq_one_iff_range_toEuclideanLin_eq_top S)

/-- Every `S`-underdetermined matrix has proper column space in `EuclideanSpace ℝ (Fin n)`. -/
theorem IsSUnderdetermined.range_toEuclideanLin_ne_top {n m : ℕ}
    {S : Matrix (Fin n) (Fin m) ℝ} (hS : IsSUnderdetermined S) :
    LinearMap.range S.toEuclideanLin ≠ ⊤ := by
  obtain ⟨hne, hcol⟩ := hS
  intro htop
  have hle : S.rank ≤ n := by simpa using S.rank_le_card_height
  have hlt : S.rank < n := by omega
  have hrank : S.rank = n := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, htop, finrank_top, finrank_euclideanSpace_fin]
  omega

/-- Every `S`-underdetermined matrix satisfies `S * S.pinv ≠ 1`. -/
theorem IsSUnderdetermined.mul_pinv_ne_one {n m : ℕ}
    {S : Matrix (Fin n) (Fin m) ℝ} (hS : IsSUnderdetermined S) :
    S * S.pinv ≠ 1 :=
  (mul_pinv_ne_one_iff_range_toEuclideanLin_ne_top S).mpr hS.range_toEuclideanLin_ne_top

/-- Every `T_{1:m}`-underdetermined family contains an index `i` with proper column space. -/
theorem IsTUnderdetermined.exists_range_toEuclideanLin_ne_top {n m : ℕ} {k : Fin m → ℕ}
    {T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ} (hT : IsTUnderdetermined T) :
    ∃ i : Fin m, LinearMap.range (T i).toEuclideanLin ≠ ⊤ := by
  obtain ⟨hcol, i, hi⟩ := hT
  exact ⟨i, (IsSUnderdetermined.range_toEuclideanLin_ne_top ⟨hi.symm, hcol i⟩)⟩

/-- Every `T_{1:m}`-underdetermined family contains an index `i` with `T i * (T i).pinv ≠ 1`. -/
theorem IsTUnderdetermined.exists_mul_pinv_ne_one {n m : ℕ} {k : Fin m → ℕ}
    {T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ} (hT : IsTUnderdetermined T) :
    ∃ i : Fin m, T i * (T i).pinv ≠ 1 := by
  obtain ⟨i, hi⟩ := hT.exists_range_toEuclideanLin_ne_top
  exact ⟨i, (mul_pinv_ne_one_iff_range_toEuclideanLin_ne_top (T i)).mpr hi⟩

end Determinacy

/-! ### 5. Subspace projections, simplex gradient error bound, coordinate Hessian, and order-`N`
accuracy -/

section ProjectionsAndAccuracy

/-- Orthogonal projection `\mathrm{Proj}_S v = (Sᵀ)† Sᵀ v` onto the column space of `S`. -/
noncomputable def projVec {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Sᵀ.pinv * Sᵀ) v

/-- Definitional unfolding of `projVec`. -/
theorem projVec_def {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    projVec S v = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Sᵀ.pinv * Sᵀ) v := rfl

@[simp]
theorem projVec_simplexGrad {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin m) ℝ) :
    projVec S (simplexGrad f x₀ S) = simplexGrad f x₀ S := by
  ext i
  change ((Sᵀ.pinv * Sᵀ) *ᵥ (simplexGrad f x₀ S).ofLp) i = (simplexGrad f x₀ S).ofLp i
  rw [ofLp_simplexGrad, Matrix.mulVec_mulVec, Matrix.pinv_mul_self_mul_pinv]

/-- When `S` has full row rank `n`, `projVec S` is the identity on `EuclideanSpace ℝ (Fin n)`. -/
theorem projVec_eq_self_of_rank_eq_card {n m : ℕ} {S : Matrix (Fin n) (Fin m) ℝ}
    (hS : S.rank = n) (v : EuclideanSpace ℝ (Fin n)) :
    projVec S v = v := by
  have hST : Sᵀ.rank = n := by rwa [Matrix.rank_transpose]
  rw [projVec_def, pinv_mul_eq_one_of_rank_eq_card hST, map_one, one_apply_eq_self]

/-- Projecting the generalized simplex gradient onto `S` leaves its distance to
`projVec S (gradient f x₀)` unchanged. -/
theorem norm_projVec_simplexGrad_sub_eq {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin m) ℝ) :
    ‖projVec S (simplexGrad f x₀ S) - projVec S (gradient f x₀)‖ =
      ‖simplexGrad f x₀ S - projVec S (gradient f x₀)‖ := by
  rw [projVec_simplexGrad]

private lemma abs_sub_sub_inner_gradient_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ d : EuclideanSpace ℝ (Fin n)} {R Δbar L : ℝ}
    (hd : ‖d‖ ≤ R) (hΔ : R < Δbar)
    (hf : ContDiffOn ℝ 2 f (Metric.ball x₀ Δbar))
    (hL : ∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.closedBall x₀ R,
      ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    |f (x₀ + d) - f x₀ - ⟪gradient f x₀, d⟫_ℝ| ≤ (L / 2) * ‖d‖ ^ 2 := by
  have hR₀ : 0 ≤ R := (norm_nonneg d).trans hd
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • d
  have hγ_cb : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall x₀ R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp [γ]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖d‖ ≤ 1 * R := mul_le_mul ht.2 hd (norm_nonneg d) zero_le_one
      _ = R := one_mul R
  have hx₀_cb : x₀ ∈ Metric.closedBall x₀ R := Metric.mem_closedBall_self hR₀
  have hsub : Metric.closedBall x₀ R ⊆ Metric.ball x₀ Δbar := Metric.closedBall_subset_ball hΔ
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (γ s)) ⟪gradient f (γ t), d⟫_ℝ t := fun t ht ↦ by
    have hz : γ t ∈ Metric.ball x₀ Δbar := hsub (hγ_cb t ht)
    have hf_at : ContDiffAt ℝ 2 f (γ t) := hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have hfd : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      (hf_at.differentiableAt (by norm_num)).hasFDerivAt
    have hseg : HasDerivAt γ d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x₀
    rw [inner_gradient_left]
    exact hfd.comp_hasDerivAt t hseg
  have hcont_g : ContinuousOn (fun t : ℝ ↦ ⟪gradient f (γ t), d⟫_ℝ) (Set.Icc (0 : ℝ) 1) := by
    have hgrad_cont : ContinuousOn (gradient f) (Metric.ball x₀ Δbar) := fun z hz ↦
      ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).gradient_right
        (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    exact (hgrad_cont.comp (by fun_prop) (fun t ht ↦ hsub (hγ_cb t ht))).inner continuousOn_const
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient f (γ t), d⟫_ℝ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hcont_g.integrableOn_Icc
  have hftc : ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t), d⟫_ℝ = f (x₀ + d) - f x₀ := by
    simpa [γ] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (by simpa [Set.uIcc_of_le zero_le_one] using ht)) hint_g
  have hrem : f (x₀ + d) - f x₀ - ⟪gradient f x₀, d⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f x₀, d⟫_ℝ := by
    rw [← hftc]
    conv_lhs => rw [show ⟪gradient f x₀, d⟫_ℝ = ∫ _t in (0 : ℝ)..1, ⟪gradient f x₀, d⟫_ℝ by simp]
    rw [← intervalIntegral.integral_sub hint_g intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun t _ ↦ (inner_sub_left _ _ _).symm
  rw [hrem, ← Real.norm_eq_abs]
  have hle : ‖∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f x₀, d⟫_ℝ‖ ≤
      ∫ t in (0 : ℝ)..1, L * t * ‖d‖ ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous fun t : ℝ ↦ L * t * ‖d‖ ^ 2).intervalIntegrable 0 1)
    filter_upwards with t ht
    rw [Real.norm_eq_abs]
    calc |⟪gradient f (γ t) - gradient f x₀, d⟫_ℝ|
        ≤ ‖gradient f (γ t) - gradient f x₀‖ * ‖d‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * ‖γ t - x₀‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (hL (γ t) (hγ_cb t ⟨ht.1.le, ht.2⟩) x₀ hx₀_cb)
            (norm_nonneg d)
      _ = L * t * ‖d‖ ^ 2 := by
          dsimp [γ]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
          ring
  refine hle.trans_eq ?_
  rw [show (fun t : ℝ ↦ L * t * ‖d‖ ^ 2) = fun t ↦ (L * ‖d‖ ^ 2) * t from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, integral_id]
  ring

open scoped Matrix.Norms.L2Operator in
/-- **Error bound for the generalized simplex gradient**: if `S` has positive radius
`matrixRadius S < Δbar`, `f` is `C²` on `Metric.ball x₀ Δbar`, and `gradient f` is `L`-Lipschitz
(`0 ≤ L`) on `Metric.closedBall x₀ (matrixRadius S)`, then
`‖simplexGrad f x₀ S - projVec S (gradient f x₀)‖` is bounded by
`(Real.sqrt m / 2) * L * ‖(normalizedMatrix S)ᵀ.pinv‖ * matrixRadius S`. -/
theorem norm_simplexGrad_sub_projVec_gradient_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin m) ℝ} {Δbar L : ℝ}
    (hS : 0 < matrixRadius S)
    (hΔ : matrixRadius S < Δbar)
    (hf : ContDiffOn ℝ 2 f (Metric.ball x₀ Δbar))
    (hL₀ : 0 ≤ L)
    (hL : ∀ x ∈ Metric.closedBall x₀ (matrixRadius S),
      ∀ y ∈ Metric.closedBall x₀ (matrixRadius S),
      ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    ‖simplexGrad f x₀ S - projVec S (gradient f x₀)‖ ≤
      (Real.sqrt m / 2) * L * ‖(normalizedMatrix S)ᵀ.pinv‖ * matrixRadius S := by
  let r : EuclideanSpace ℝ (Fin m) :=
    simplexDiff f x₀ S - WithLp.toLp 2 (Sᵀ *ᵥ (gradient f x₀).ofLp)
  have hdiff_eq : simplexGrad f x₀ S - projVec S (gradient f x₀) =
      (matrixRadius S)⁻¹ • ((normalizedMatrix S)ᵀ.pinv.toEuclideanLin r) := by
    ext i
    change (simplexGrad f x₀ S).ofLp i - ((Sᵀ.pinv * Sᵀ) *ᵥ (gradient f x₀).ofLp) i =
      (matrixRadius S)⁻¹ * (((normalizedMatrix S)ᵀ.pinv *ᵥ r.ofLp) i)
    rw [ofLp_simplexGrad, ← Matrix.mulVec_mulVec, ← Pi.sub_apply, ← Matrix.mulVec_sub,
      transpose_pinv_eq_inv_matrixRadius_smul S, Matrix.smul_mulVec]
    rfl
  have hr_entry : ∀ j : Fin m, |r j| ≤ (L / 2) * (matrixRadius S) ^ 2 := fun j ↦ by
    have hj : r j = f (x₀ + colVec S j) - f x₀ - ⟪gradient f x₀, colVec S j⟫_ℝ := by
      change simplexDiff f x₀ S j - (Sᵀ *ᵥ (gradient f x₀).ofLp) j = _
      rw [simplexDiff_apply, inner_colVec_right]
    rw [hj]
    exact (abs_sub_sub_inner_gradient_le (norm_colVec_le_matrixRadius S j) hΔ hf hL).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_colVec_le_matrixRadius S j) 2)
        (div_nonneg hL₀ zero_le_two))
  have hB_nn : 0 ≤ (L / 2) * (matrixRadius S) ^ 2 :=
    mul_nonneg (div_nonneg hL₀ zero_le_two) (sq_nonneg _)
  have hr_norm : ‖r‖ ≤ Real.sqrt m * ((L / 2) * (matrixRadius S) ^ 2) := by
    have hsq : ‖r‖ ^ 2 ≤ (m : ℝ) * ((L / 2) * (matrixRadius S) ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin m, ‖r j‖ ^ 2
          ≤ ∑ _j : Fin m, ((L / 2) * (matrixRadius S) ^ 2) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hr_entry j) 2
        _ = (m : ℝ) * ((L / 2) * (matrixRadius S) ^ 2) ^ 2 := by simp
    calc ‖r‖ = Real.sqrt (‖r‖ ^ 2) := (Real.sqrt_sq (norm_nonneg r)).symm
      _ ≤ Real.sqrt ((m : ℝ) * ((L / 2) * (matrixRadius S) ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt m * ((L / 2) * (matrixRadius S) ^ 2) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hB_nn]
  have hop : ‖(normalizedMatrix S)ᵀ.pinv.toEuclideanLin r‖ ≤
      ‖(normalizedMatrix S)ᵀ.pinv‖ * ‖r‖ :=
    (normalizedMatrix S)ᵀ.pinv.l2_opNorm_mulVec r
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
  calc (matrixRadius S)⁻¹ * ‖(normalizedMatrix S)ᵀ.pinv.toEuclideanLin r‖
      ≤ (matrixRadius S)⁻¹ * (‖(normalizedMatrix S)ᵀ.pinv‖ * ‖r‖) :=
        mul_le_mul_of_nonneg_left hop (inv_nonneg.mpr hS.le)
    _ ≤ (matrixRadius S)⁻¹ *
          (‖(normalizedMatrix S)ᵀ.pinv‖ * (Real.sqrt m * ((L / 2) * (matrixRadius S) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr_norm (norm_nonneg _)) (inv_nonneg.mpr hS.le)
    _ = ((matrixRadius S)⁻¹ * matrixRadius S) *
          ((Real.sqrt m / 2) * L * ‖(normalizedMatrix S)ᵀ.pinv‖ * matrixRadius S) := by ring
    _ = (Real.sqrt m / 2) * L * ‖(normalizedMatrix S)ᵀ.pinv‖ * matrixRadius S := by
        rw [inv_mul_cancel₀ hS.ne', one_mul]

/-- Projection `\mathrm{Proj}_{S, T_{1:m}} H = ∑ᵢ (Sᵀ)† Eᵢᵢ Sᵀ H Tᵢ Tᵢ†` of an `n × n` matrix `H`
onto `S` and the family `T_{1:m}`. -/
noncomputable def projSubspacePair {n m : ℕ} {k : Fin m → ℕ}
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin m, Sᵀ.pinv * Matrix.single i i (1 : ℝ) * Sᵀ * H * T i * (T i).pinv

/-- Definitional unfolding of `projSubspacePair`. -/
theorem projSubspacePair_def {n m : ℕ} {k : Fin m → ℕ}
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    projSubspacePair S T H =
      ∑ i : Fin m, Sᵀ.pinv * Matrix.single i i (1 : ℝ) * Sᵀ * H * T i * (T i).pinv := rfl

/-- Uniform subspace pair projection `\mathrm{Proj}_{S, \overline{T}} H = (Sᵀ)† Sᵀ H \overline{T}
\overline{T}†`. -/
noncomputable def projSubspacePairUnif {n m k : ℕ}
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Sᵀ.pinv * Sᵀ * H * Tbar * Tbar.pinv

/-- Definitional unfolding of `projSubspacePairUnif`. -/
theorem projSubspacePairUnif_def {n m k : ℕ}
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    projSubspacePairUnif S Tbar H = Sᵀ.pinv * Sᵀ * H * Tbar * Tbar.pinv := rfl

private lemma sum_mul_single_one_mul {n m p : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) :
    ∑ i : Fin m, A * Matrix.single i i (1 : ℝ) * B = A * B := by
  have hsum_left : ∀ M : Fin m → Matrix (Fin n) (Fin m) ℝ,
      (∑ i : Fin m, M i) * B = ∑ i : Fin m, M i * B := fun M ↦ by
    ext r c
    simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hsum_right : ∀ M : Fin m → Matrix (Fin m) (Fin m) ℝ,
      A * ∑ i : Fin m, M i = ∑ i : Fin m, A * M i := fun M ↦ by
    ext r c
    simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [← hsum_left, ← hsum_right, Matrix.sum_single_one, Matrix.mul_one]

@[simp]
theorem projSubspacePair_const {n m k : ℕ}
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    projSubspacePair S (fun _ ↦ Tbar) H = projSubspacePairUnif S Tbar H := by
  rw [projSubspacePair_def, projSubspacePairUnif_def]
  have hcongr : (∑ i : Fin m, Sᵀ.pinv * Matrix.single i i (1 : ℝ) * Sᵀ * H * Tbar * Tbar.pinv) =
      ∑ i : Fin m, Sᵀ.pinv * Matrix.single i i (1 : ℝ) * (Sᵀ * H * Tbar * Tbar.pinv) :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.mul_assoc]
  rw [hcongr, sum_mul_single_one_mul]
  simp only [Matrix.mul_assoc]

/-- When `S` has full row rank `n` and every `T i` has full row rank `n`, `projSubspacePair S T H`
equals `H`. -/
theorem projSubspacePair_eq_self_of_rank_eq {n m : ℕ} {k : Fin m → ℕ}
    {S : Matrix (Fin n) (Fin m) ℝ} {T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ}
    (hS : S.rank = n) (hT : ∀ i : Fin m, (T i).rank = n) (H : Matrix (Fin n) (Fin n) ℝ) :
    projSubspacePair S T H = H := by
  have hST : Sᵀ.rank = n := by rwa [Matrix.rank_transpose]
  rw [projSubspacePair_def]
  have hsum : (∑ i : Fin m, Sᵀ.pinv * Matrix.single i i (1 : ℝ) * Sᵀ * H * T i * (T i).pinv) =
      ∑ i : Fin m, Sᵀ.pinv * Matrix.single i i (1 : ℝ) * (Sᵀ * H) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_assoc _ (T i) (T i).pinv, mul_pinv_eq_one_of_rank_eq_card (hT i),
      Matrix.mul_one, Matrix.mul_assoc]
  rw [hsum, sum_mul_single_one_mul, ← Matrix.mul_assoc, pinv_mul_eq_one_of_rank_eq_card hST,
    Matrix.one_mul]

/-- When `S` and `Tbar` both have full row rank `n`, `projSubspacePairUnif S Tbar H` equals `H`. -/
theorem projSubspacePairUnif_eq_self_of_rank_eq {n m k : ℕ}
    {S : Matrix (Fin n) (Fin m) ℝ} {Tbar : Matrix (Fin n) (Fin k) ℝ}
    (hS : S.rank = n) (hTbar : Tbar.rank = n) (H : Matrix (Fin n) (Fin n) ℝ) :
    projSubspacePairUnif S Tbar H = H := by
  have hST : Sᵀ.rank = n := by rwa [Matrix.rank_transpose]
  rw [projSubspacePairUnif_def, pinv_mul_eq_one_of_rank_eq_card hST, Matrix.one_mul,
    Matrix.mul_assoc, mul_pinv_eq_one_of_rank_eq_card hTbar, Matrix.mul_one]

/-- Coordinate Hessian matrix `\nabla^2 f(x₀)` of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x₀`. -/
noncomputable def hessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.hessianMatrixWithin f Set.univ x₀

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x₀ = TauCeti.hessianMatrixWithin f Set.univ x₀ := rfl

@[simp, grind =]
theorem hessianMatrix_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix f x₀ i j =
      ⟪TauCeti.hessianOperator f x₀ (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := by
  rw [hessianMatrix_def, TauCeti.hessianMatrixWithin_apply, TauCeti.hessianOperatorWithin_univ]

/-- On any neighborhood `s ∈ 𝓝 x₀`, `TauCeti.hessianMatrixWithin f s x₀` agrees with
`hessianMatrix f x₀`. -/
theorem hessianMatrixWithin_eq_hessianMatrix_of_mem_nhds {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hs : s ∈ 𝓝 x₀) :
    TauCeti.hessianMatrixWithin f s x₀ = hessianMatrix f x₀ := by
  ext i j
  rw [TauCeti.hessianMatrixWithin_apply, hessianMatrix_apply,
    TauCeti.hessianOperatorWithin_eq_hessianOperator_of_mem_nhds hs]

/-- `Matrix.toEuclideanCLM (hessianMatrix f x₀)` coincides with `TauCeti.hessianOperator f x₀`. -/
theorem toEuclideanCLM_hessianMatrix_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x₀) =
      TauCeti.hessianOperator f x₀ := by
  rw [hessianMatrix_def, TauCeti.toEuclideanCLM_hessianMatrixWithin_eq,
    TauCeti.hessianOperatorWithin_univ]

/-- If `f` is `C²` at `x₀`, then `hessianMatrix f x₀` is symmetric. -/
theorem isSymm_hessianMatrix_of_contDiffAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x₀) :
    (hessianMatrix f x₀).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_apply, hessianMatrix_apply,
    TauCeti.inner_hessianOperator_left, TauCeti.inner_hessianOperator_left]
  exact (hf.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Bilinear evaluation identity relating `Matrix.toEuclideanCLM (hessianMatrix f x₀)` to dot
product with `hessianMatrix f x₀ *ᵥ v.ofLp`. -/
theorem inner_hessianMatrix_mulVec {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ u v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x₀) v, u⟫_ℝ =
      u.ofLp ⬝ᵥ (hessianMatrix f x₀ *ᵥ v.ofLp) := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]

/-- A parameterized family of model functions `fModel` provides **order-`N` accuracy** of a target
matrix `P` at `x₀` up to radius `Δbar` if there exists `κ : ℝ` such that
`‖P - hessianMatrix (fModel Δ) x₀‖ ≤ κ * Δ ^ N` for all `Δ ∈ Set.Ioc 0 Δbar`. -/
def ProvidesOrderNAccuracy {n : ℕ} (N : ℕ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δbar : ℝ)
    (fModel : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  open scoped Matrix.Norms.L2Operator in
  ∃ κ : ℝ, ∀ Δ ∈ Set.Ioc 0 Δbar, ‖P - hessianMatrix (fModel Δ) x₀‖ ≤ κ * Δ ^ N

/-- Definitional equivalence for `ProvidesOrderNAccuracy`. -/
theorem providesOrderNAccuracy_def {n : ℕ} (N : ℕ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δbar : ℝ)
    (fModel : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    ProvidesOrderNAccuracy N P x₀ Δbar fModel ↔
      open scoped Matrix.Norms.L2Operator in
      ∃ κ : ℝ, ∀ Δ ∈ Set.Ioc 0 Δbar, ‖P - hessianMatrix (fModel Δ) x₀‖ ≤ κ * Δ ^ N := Iff.rfl

@[simp, grind =]
theorem providesOrderNAccuracy_iff {n : ℕ} {N : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {Δbar : ℝ}
    {fModel : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} :
    ProvidesOrderNAccuracy N P x₀ Δbar fModel ↔
      open scoped Matrix.Norms.L2Operator in
      ∃ κ : ℝ, ∀ Δ ∈ Set.Ioc 0 Δbar, ‖P - hessianMatrix (fModel Δ) x₀‖ ≤ κ * Δ ^ N := Iff.rfl

end ProjectionsAndAccuracy

end Papers.arxiv_2304_03222
