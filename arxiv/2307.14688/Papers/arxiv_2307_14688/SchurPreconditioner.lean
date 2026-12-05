module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christian Helanow and Josefin Ahlkrona,
"Theoretical results on a block preconditioner used in ice-sheet modeling: eigenvalue bounds for
singular power-law fluids", arXiv:2307.14688 (v1), https://arxiv.org/abs/2307.14688. Original
paper copyright (c) 2023 Christian Helanow and Josefin Ahlkrona, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.SaddlePoint.Malkus
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Block Preconditioners, Schur Complement Supremum, and Saddle-Point Eigenvalue Theory

This module formalizes in Lean with standard axioms the algebraic block-preconditioning,
Schur-complement Rayleigh-supremum, generalized eigenvalue enclosure, and Qin–Malkus variational
inf–sup eigenproblem foundations from `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`,
Sections 2.3, 3, 4, 4.1, and 5):

1. **Discrete saddle-point systems, Schur complements, and triangular block preconditioners**
   (Sections 2.3 and 3, `\label{eq:linearsystem}` and `\label{eq:blockpreconditioner}`):
   the `2 × 2` saddle-point matrix `[[A, Bᵀ], [B, 0]]`, pressure Schur complement
   `S = B A⁻¹ Bᵀ`, lower-triangular left block preconditioner `[[Ã, 0], [B, -S̃]]`,
   upper-triangular right block preconditioner `[[Ã, Bᵀ], [0, -S̃]]`, unique solvability,
   explicit block inverses, and ideal preconditioned spectral decomposition into `{1}` and
   `spectrum ℝ (S̃⁻¹ * S)`.
2. **Variational supremum identity for the Schur complement**
   (Section 4, `\label{eq:schur_limit}`):
   `q ⬝ᵥ (S *ᵥ q) = (Bᵀ *ᵥ q) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) = sup_{v ≠ 0} (v ⬝ᵥ (Bᵀ *ᵥ q))² / (v ⬝ᵥ A v)`,
   upper and lower bounding criteria, anti-monotonicity in the primal operator `A`, algebraic
   inf–sup lower bounds, and basis transfer identities to finite-dimensional Galerkin spaces.
3. **Preconditioned Schur eigenvalue equivalences, spectrum reality, and Rayleigh enclosures**
   (Section 4 and Section 5, `\label{eq:schur_eigen}`):
   equivalence between `(S̃⁻¹ * S) *ᵥ x = λ • x`, the generalized eigenproblem
   `S *ᵥ x = λ • (S̃ *ᵥ x)`, the symmetric conjugate eigenproblem
   `(S̃^{-1/2} S S̃^{-1/2}) *ᵥ z = λ • z`, and membership in `spectrum ℝ (S̃⁻¹ * S)`, reality of
   the complex spectrum of `S̃⁻¹ * S`, extremal eigenvalues `precondSchurMinEig` and
   `precondSchurMaxEig`, and the two-sided quadratic-form eigenvalue and condition-ratio enclosure
   `precondSchur_eigenvalue_bounds_of_quadForm`.
4. **Qin–Malkus variational generalized saddle-point inf–sup eigenproblem**
   (Section 4.1, `\label{sec:infsupbounds}`):
   sign invariance `algInfSup (-C) T W = algInfSup C T W`, the variational eigenpair relation
   `innerV u v + b v p + b u q = -λ * innerQ p q`, equivalence with the Schur generalized
   eigenproblem on finite Galerkin bases, positivity and attainment of the minimum variational
   eigenvalue, and `√λ_min = algInfSup B_b A_V M_Q`.

## Main declarations

* `Papers.«arxiv-2307.14688».saddleBlockMatrix`, `Papers.«arxiv-2307.14688».schurMatrix`,
  `Papers.«arxiv-2307.14688».leftBlockPreconditioner`,
  `Papers.«arxiv-2307.14688».rightBlockPreconditioner`
* `Papers.«arxiv-2307.14688».isUnit_saddleBlockMatrix_iff`,
  `Papers.«arxiv-2307.14688».existsUnique_saddleBlockMatrix_mulVec`,
  `Papers.«arxiv-2307.14688».inv_leftBlockPreconditioner`,
  `Papers.«arxiv-2307.14688».inv_leftBlockPreconditioner_mul_saddleBlockMatrix`,
  `Papers.«arxiv-2307.14688».mem_spectrum_inv_leftBlockPreconditioner_mul_saddleBlockMatrix`
* `Papers.«arxiv-2307.14688».dotProduct_schurMatrix_mulVec`,
  `Papers.«arxiv-2307.14688».dotProduct_schurMatrix_eq_sSup`,
  `Papers.«arxiv-2307.14688».dotProduct_schurMatrix_le_of_forall`,
  `Papers.«arxiv-2307.14688».le_dotProduct_schurMatrix_of_exists`,
  `Papers.«arxiv-2307.14688».algInfSup_sq_mul_dotProduct_le_schurMatrix`,
  `Papers.«arxiv-2307.14688».algInfSup_sq_div_mul_dotProduct_le_schurMatrix`,
  `Papers.«arxiv-2307.14688».dotProduct_schurMatrix_galerkin_eq_sSup`,
  `Papers.«arxiv-2307.14688».dotProduct_schurMatrix_galerkin_le_mul_of_bilin`
* `Papers.«arxiv-2307.14688».IsPrecondSchurEigenvalue`,
  `Papers.«arxiv-2307.14688».isPrecondSchurEigenvalue_iff_genEigen`,
  `Papers.«arxiv-2307.14688».isPrecondSchurEigenvalue_iff_symmConj`,
  `Papers.«arxiv-2307.14688».isPrecondSchurEigenvalue_iff_mem_spectrum`,
  `Papers.«arxiv-2307.14688».mem_spectrum_complex_inv_mul_im_eq_zero_and_re`,
  `Papers.«arxiv-2307.14688».precondSchurMinEig`, `Papers.«arxiv-2307.14688».precondSchurMaxEig`,
  `Papers.«arxiv-2307.14688».precondSchur_eigenvalue_bounds_of_quadForm`
* `Papers.«arxiv-2307.14688».algInfSup_neg_left`,
  `Papers.«arxiv-2307.14688».IsVariationalInfSupEigenpair`,
  `Papers.«arxiv-2307.14688».isVariationalInfSupEigenpair_iff_coords`,
  `Papers.«arxiv-2307.14688».exists_isVariationalInfSupEigenpair_iff`,
  `Papers.«arxiv-2307.14688».isLeast_variationalInfSupEigenvalue`,
  `Papers.«arxiv-2307.14688».sqrt_precondSchurMinEig_eq_algInfSup`,
  `Papers.«arxiv-2307.14688».exists_schurPreconditioner_qinMalkus_witness`

## Source correspondence

* `HelanowAhlkrona2023.tex` (`arXiv:2307.14688v1`):
  * Section 2.3, `\label{eq:discretization}`, `\label{eq:linearsystem}`, `\label{eq:Amatrix}`:
    `Papers.«arxiv-2307.14688».saddleBlockMatrix`,
    `Papers.«arxiv-2307.14688».isUnit_saddleBlockMatrix_iff`,
    `Papers.«arxiv-2307.14688».existsUnique_saddleBlockMatrix_mulVec`.
  * Section 3, `\label{sec:previous}`, `\label{eq:blockpreconditioner}`:
    `Papers.«arxiv-2307.14688».schurMatrix`,
    `Papers.«arxiv-2307.14688».leftBlockPreconditioner`,
    `Papers.«arxiv-2307.14688».rightBlockPreconditioner`,
    `Papers.«arxiv-2307.14688».inv_leftBlockPreconditioner`,
    `Papers.«arxiv-2307.14688».inv_leftBlockPreconditioner_mul_saddleBlockMatrix`,
    `Papers.«arxiv-2307.14688».mem_spectrum_inv_leftBlockPreconditioner_mul_saddleBlockMatrix`,
    `Papers.«arxiv-2307.14688».mem_spectrum_saddleBlockMatrix_mul_inv_rightBlockPreconditioner`.
  * Section 4, `\label{sec:theoryresults}`, `\label{eq:schur_limit}`:
    `Papers.«arxiv-2307.14688».dotProduct_schurMatrix_mulVec`,
    `Papers.«arxiv-2307.14688».dotProduct_schurMatrix_eq_sSup`,
    `Papers.«arxiv-2307.14688».algInfSup_sq_div_mul_dotProduct_le_schurMatrix`,
    `Papers.«arxiv-2307.14688».dotProduct_schurMatrix_galerkin_eq_sSup`,
    `Papers.«arxiv-2307.14688».dotProduct_schurMatrix_galerkin_le_mul_of_bilin`,
    `Papers.«arxiv-2307.14688».precondSchur_eigenvalue_bounds_of_quadForm`.
  * Section 4.1, `\label{sec:infsupbounds}`:
    `Papers.«arxiv-2307.14688».algInfSup_neg_left`,
    `Papers.«arxiv-2307.14688».IsVariationalInfSupEigenpair`,
    `Papers.«arxiv-2307.14688».isVariationalInfSupEigenpair_iff_coords`,
    `Papers.«arxiv-2307.14688».exists_isVariationalInfSupEigenpair_iff`,
    `Papers.«arxiv-2307.14688».isLeast_variationalInfSupEigenvalue`,
    `Papers.«arxiv-2307.14688».sqrt_precondSchurMinEig_eq_algInfSup`.
  * Section 5, `\label{sec:experiments}`, `\label{eq:schur_eigen}`:
    `Papers.«arxiv-2307.14688».IsPrecondSchurEigenvalue`,
    `Papers.«arxiv-2307.14688».isPrecondSchurEigenvalue_iff_genEigen`,
    `Papers.«arxiv-2307.14688».isPrecondSchurEigenvalue_iff_symmConj`,
    `Papers.«arxiv-2307.14688».isPrecondSchurEigenvalue_iff_mem_spectrum`,
    `Papers.«arxiv-2307.14688».mem_spectrum_complex_inv_mul_im_eq_zero_and_re`.
-/

public section

noncomputable section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2307_14688

/-! ### 1. Saddle-Point Matrices, Schur Complements, and Triangular Block Preconditioners -/

section SaddleAndBlockPreconditioners

variable {ι κ : Type*}

/-- The discrete `2 × 2` saddle-point block matrix `[[A, Bᵀ], [B, 0]]` governing each linearized
velocity-pressure iteration. -/
def saddleBlockMatrix (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks A Bᵀ B 0

/-- Definitional unfolding of `Papers.«arxiv-2307.14688».saddleBlockMatrix`. -/
theorem saddleBlockMatrix_def (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) :
    saddleBlockMatrix A B = Matrix.fromBlocks A Bᵀ B 0 := by rfl

/-- `saddleBlockMatrix A B` agrees with `Matrix.stabilizedSaddleMatrix A B 0` at zero pressure
stabilization. -/
theorem saddleBlockMatrix_eq_stabilizedSaddleMatrix (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) :
    saddleBlockMatrix A B = Matrix.stabilizedSaddleMatrix A B 0 := by
  rw [saddleBlockMatrix_def, Matrix.stabilizedSaddleMatrix_def, neg_zero]

@[simp, grind =] theorem saddleBlockMatrix_apply₁₁ (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (i j : ι) : saddleBlockMatrix A B (Sum.inl i) (Sum.inl j) = A i j := by rfl
@[simp, grind =] theorem saddleBlockMatrix_apply₁₂ (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (i : ι) (j : κ) : saddleBlockMatrix A B (Sum.inl i) (Sum.inr j) = B j i := by rfl
@[simp, grind =] theorem saddleBlockMatrix_apply₂₁ (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (i : κ) (j : ι) : saddleBlockMatrix A B (Sum.inr i) (Sum.inl j) = B i j := by rfl
@[simp, grind =] theorem saddleBlockMatrix_apply₂₂ (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (i j : κ) : saddleBlockMatrix A B (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Transpose formula `(saddleBlockMatrix A B)ᵀ = saddleBlockMatrix Aᵀ B`. -/
theorem saddleBlockMatrix_transpose (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) :
    (saddleBlockMatrix A B)ᵀ = saddleBlockMatrix Aᵀ B := by
  ext (i | i) (j | j) <;> rfl

/-- If the primal velocity block `A` is symmetric, then `saddleBlockMatrix A B` is symmetric. -/
theorem isSymm_saddleBlockMatrix {A : Matrix ι ι ℝ} (hA : A.IsSymm) (B : Matrix κ ι ℝ) :
    (saddleBlockMatrix A B).IsSymm := by
  rw [Matrix.IsSymm, saddleBlockMatrix_transpose, hA.eq]

/-- Block matrix-vector evaluation for `saddleBlockMatrix A B` on `Sum.elim u p`. -/
@[simp, grind =]
theorem saddleBlockMatrix_mulVec_sumElim [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (u : ι → ℝ) (p : κ → ℝ) :
    saddleBlockMatrix A B *ᵥ Sum.elim u p = Sum.elim (A *ᵥ u + Bᵀ *ᵥ p) (B *ᵥ u) := by
  rw [saddleBlockMatrix_eq_stabilizedSaddleMatrix,
    Matrix.stabilizedSaddleMatrix_mulVec_sumElim, Matrix.zero_mulVec, sub_zero]

/-- The pressure Schur complement `S = B * A⁻¹ * Bᵀ` associated with `saddleBlockMatrix A B`. -/
def schurMatrix [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) :
    Matrix κ κ ℝ :=
  B * A⁻¹ * Bᵀ

/-- Definitional unfolding of `Papers.«arxiv-2307.14688».schurMatrix`. -/
theorem schurMatrix_def [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) :
    schurMatrix A B = B * A⁻¹ * Bᵀ := by rfl

/-- `schurMatrix A B` coincides with `Matrix.schurComplement1 A B`. -/
theorem schurMatrix_eq_schurComplement1 [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) :
    schurMatrix A B = Matrix.schurComplement1 A B := by
  rw [schurMatrix_def, Matrix.schurComplement1_def]

/-- `schurMatrix A B` coincides with `Matrix.stabilizedSchur A B 0`. -/
theorem schurMatrix_eq_stabilizedSchur_zero [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) :
    schurMatrix A B = Matrix.stabilizedSchur A B 0 := by
  rw [Matrix.stabilizedSchur_zero_right, schurMatrix_eq_schurComplement1]

/-- If `A` is symmetric, then the pressure Schur complement `schurMatrix A B` is symmetric. -/
theorem isSymm_schurMatrix [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (B : Matrix κ ι ℝ) :
    (schurMatrix A B).IsSymm := by
  rw [schurMatrix_eq_stabilizedSchur_zero]
  exact Matrix.isSymm_stabilizedSchur hA (Matrix.IsSymm.ext fun _ _ ↦ rfl) B

/-- If `A` is symmetric positive definite, then `schurMatrix A B` is positive semidefinite. -/
theorem posSemidef_schurMatrix [Fintype ι] [DecidableEq ι] [Finite κ]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : Matrix κ ι ℝ) :
    (schurMatrix A B).PosSemidef := by
  rw [schurMatrix_eq_stabilizedSchur_zero]
  exact hA.posSemidef_stabilizedSchur Matrix.PosSemidef.zero

/-- If `A` is symmetric positive definite and `B` has full row rank, then `schurMatrix A B` is
symmetric positive definite. -/
theorem posDef_schurMatrix [Fintype ι] [DecidableEq ι] [Finite κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank) :
    (schurMatrix A B).PosDef := by
  rw [schurMatrix_def]
  exact hB.posDef_mul_inv_mul_transpose hA

/-- When `A` is positive definite, `schurMatrix A B` is positive definite if and only if `B` has
full row rank. -/
theorem posDef_schurMatrix_iff [Fintype ι] [DecidableEq ι] [Finite κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ} (hA : A.PosDef) :
    (schurMatrix A B).PosDef ↔ B.HasFullRowRank := by
  rw [schurMatrix_eq_stabilizedSchur_zero]
  exact hA.posDef_stabilizedSchur_zero_iff

/-- When `A` is invertible, `saddleBlockMatrix A B` is invertible if and only if `schurMatrix A B`
is invertible. -/
theorem isUnit_saddleBlockMatrix_iff_isUnit_schurMatrix
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (B : Matrix κ ι ℝ) (hA : IsUnit A) :
    IsUnit (saddleBlockMatrix A B) ↔ IsUnit (schurMatrix A B) := by
  rw [saddleBlockMatrix_eq_stabilizedSaddleMatrix, schurMatrix_eq_stabilizedSchur_zero]
  exact Matrix.isUnit_stabilizedSaddleMatrix_iff B 0 hA

/-- When `A` is symmetric positive definite, `saddleBlockMatrix A B` is invertible if and only if
`B` has full row rank. -/
theorem isUnit_saddleBlockMatrix_iff [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ} (hA : A.PosDef) :
    IsUnit (saddleBlockMatrix A B) ↔ B.HasFullRowRank := by
  rw [saddleBlockMatrix_eq_stabilizedSaddleMatrix]
  exact Matrix.isUnit_stabilizedSaddleMatrix_zero_iff hA

/-- Unique solvability of the discrete saddle-point linear system `saddleBlockMatrix A B *ᵥ x =
Sum.elim f g` whenever `A` is positive definite and `B` has full row rank. -/
theorem existsUnique_saddleBlockMatrix_mulVec [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ ι ℝ} (hA : A.PosDef) (hB : B.HasFullRowRank)
    (f : ι → ℝ) (g : κ → ℝ) :
    ∃! x : ι ⊕ κ → ℝ, saddleBlockMatrix A B *ᵥ x = Sum.elim f g := by
  rw [saddleBlockMatrix_eq_stabilizedSaddleMatrix]
  exact Matrix.existsUnique_stabilizedSaddleMatrix_mulVec_of_posDef hA Matrix.PosSemidef.zero
    (fun _ hBq _ ↦ hB.transpose_mulVec_eq_zero_iff.mp hBq) f g

/-- The lower-triangular left block preconditioner `P = [[Ã, 0], [B, -S̃]]`. -/
def leftBlockPreconditioner (A_tilde : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (S_tilde : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks A_tilde 0 B (-S_tilde)

/-- Definitional unfolding of `Papers.«arxiv-2307.14688».leftBlockPreconditioner`. -/
theorem leftBlockPreconditioner_def (A_tilde : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (S_tilde : Matrix κ κ ℝ) :
    leftBlockPreconditioner A_tilde B S_tilde = Matrix.fromBlocks A_tilde 0 B (-S_tilde) := by rfl

@[simp, grind =] theorem leftBlockPreconditioner_apply₁₁ (A_tilde : Matrix ι ι ℝ)
    (B : Matrix κ ι ℝ) (S_tilde : Matrix κ κ ℝ) (i j : ι) :
    leftBlockPreconditioner A_tilde B S_tilde (Sum.inl i) (Sum.inl j) = A_tilde i j := by rfl
@[simp, grind =] theorem leftBlockPreconditioner_apply₁₂ (A_tilde : Matrix ι ι ℝ)
    (B : Matrix κ ι ℝ) (S_tilde : Matrix κ κ ℝ) (i : ι) (j : κ) :
    leftBlockPreconditioner A_tilde B S_tilde (Sum.inl i) (Sum.inr j) = 0 := by rfl
@[simp, grind =] theorem leftBlockPreconditioner_apply₂₁ (A_tilde : Matrix ι ι ℝ)
    (B : Matrix κ ι ℝ) (S_tilde : Matrix κ κ ℝ) (i : κ) (j : ι) :
    leftBlockPreconditioner A_tilde B S_tilde (Sum.inr i) (Sum.inl j) = B i j := by rfl
@[simp, grind =] theorem leftBlockPreconditioner_apply₂₂ (A_tilde : Matrix ι ι ℝ)
    (B : Matrix κ ι ℝ) (S_tilde : Matrix κ κ ℝ) (i j : κ) :
    leftBlockPreconditioner A_tilde B S_tilde (Sum.inr i) (Sum.inr j) = -S_tilde i j := by rfl

/-- Block matrix-vector evaluation for `leftBlockPreconditioner A_tilde B S_tilde`. -/
@[simp, grind =]
theorem leftBlockPreconditioner_mulVec_sumElim [Fintype ι] [Fintype κ]
    (A_tilde : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (S_tilde : Matrix κ κ ℝ)
    (u : ι → ℝ) (p : κ → ℝ) :
    leftBlockPreconditioner A_tilde B S_tilde *ᵥ Sum.elim u p =
      Sum.elim (A_tilde *ᵥ u) (B *ᵥ u - S_tilde *ᵥ p) := by
  rw [leftBlockPreconditioner_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    Matrix.neg_mulVec, sub_eq_add_neg]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- The upper-triangular right block preconditioner `[[Ã, Bᵀ], [0, -S̃]]` used in Elmer/Ice. -/
def rightBlockPreconditioner (A_tilde : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (S_tilde : Matrix κ κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks A_tilde Bᵀ 0 (-S_tilde)

/-- Definitional unfolding of `Papers.«arxiv-2307.14688».rightBlockPreconditioner`. -/
theorem rightBlockPreconditioner_def (A_tilde : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (S_tilde : Matrix κ κ ℝ) :
    rightBlockPreconditioner A_tilde B S_tilde = Matrix.fromBlocks A_tilde Bᵀ 0 (-S_tilde) := by
  rfl

@[simp, grind =] theorem rightBlockPreconditioner_apply₁₁ (A_tilde : Matrix ι ι ℝ)
    (B : Matrix κ ι ℝ) (S_tilde : Matrix κ κ ℝ) (i j : ι) :
    rightBlockPreconditioner A_tilde B S_tilde (Sum.inl i) (Sum.inl j) = A_tilde i j := by rfl
@[simp, grind =] theorem rightBlockPreconditioner_apply₁₂ (A_tilde : Matrix ι ι ℝ)
    (B : Matrix κ ι ℝ) (S_tilde : Matrix κ κ ℝ) (i : ι) (j : κ) :
    rightBlockPreconditioner A_tilde B S_tilde (Sum.inl i) (Sum.inr j) = B j i := by rfl
@[simp, grind =] theorem rightBlockPreconditioner_apply₂₁ (A_tilde : Matrix ι ι ℝ)
    (B : Matrix κ ι ℝ) (S_tilde : Matrix κ κ ℝ) (i : κ) (j : ι) :
    rightBlockPreconditioner A_tilde B S_tilde (Sum.inr i) (Sum.inl j) = 0 := by rfl
@[simp, grind =] theorem rightBlockPreconditioner_apply₂₂ (A_tilde : Matrix ι ι ℝ)
    (B : Matrix κ ι ℝ) (S_tilde : Matrix κ κ ℝ) (i j : κ) :
    rightBlockPreconditioner A_tilde B S_tilde (Sum.inr i) (Sum.inr j) = -S_tilde i j := by rfl

/-- Transpose duality `(leftBlockPreconditioner A_tilde B S_tilde)ᵀ =
rightBlockPreconditioner A_tildeᵀ B S_tildeᵀ`. -/
theorem leftBlockPreconditioner_transpose (A_tilde : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (S_tilde : Matrix κ κ ℝ) :
    (leftBlockPreconditioner A_tilde B S_tilde)ᵀ =
      rightBlockPreconditioner A_tildeᵀ B S_tildeᵀ := by
  ext (i | i) (j | j) <;> rfl

/-- Block matrix-vector evaluation for `rightBlockPreconditioner A_tilde B S_tilde`. -/
@[simp, grind =]
theorem rightBlockPreconditioner_mulVec_sumElim [Fintype ι] [Fintype κ]
    (A_tilde : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (S_tilde : Matrix κ κ ℝ)
    (u : ι → ℝ) (p : κ → ℝ) :
    rightBlockPreconditioner A_tilde B S_tilde *ᵥ Sum.elim u p =
      Sum.elim (A_tilde *ᵥ u + Bᵀ *ᵥ p) (-(S_tilde *ᵥ p)) := by
  rw [rightBlockPreconditioner_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add,
    Matrix.neg_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

section PreconditionerSpectrum

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma isUnit_neg_matrix_iff {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} :
    IsUnit (-M) ↔ IsUnit M :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsUnit.neg⟩

/-- `leftBlockPreconditioner A_tilde B S_tilde` is invertible if and only if both diagonal blocks
`A_tilde` and `S_tilde` are invertible. -/
@[simp]
theorem isUnit_leftBlockPreconditioner_iff {A_tilde : Matrix ι ι ℝ} {B : Matrix κ ι ℝ}
    {S_tilde : Matrix κ κ ℝ} :
    IsUnit (leftBlockPreconditioner A_tilde B S_tilde) ↔ IsUnit A_tilde ∧ IsUnit S_tilde := by
  rw [leftBlockPreconditioner_def, Matrix.isUnit_fromBlocks_zero₁₂, isUnit_neg_matrix_iff]

/-- `rightBlockPreconditioner A_tilde B S_tilde` is invertible if and only if both diagonal blocks
`A_tilde` and `S_tilde` are invertible. -/
@[simp]
theorem isUnit_rightBlockPreconditioner_iff {A_tilde : Matrix ι ι ℝ} {B : Matrix κ ι ℝ}
    {S_tilde : Matrix κ κ ℝ} :
    IsUnit (rightBlockPreconditioner A_tilde B S_tilde) ↔ IsUnit A_tilde ∧ IsUnit S_tilde := by
  rw [rightBlockPreconditioner_def, Matrix.isUnit_fromBlocks_zero₂₁, isUnit_neg_matrix_iff]

/-- Explicit block inverse of `leftBlockPreconditioner A_tilde B S_tilde` when `A_tilde` and
`S_tilde` are invertible. -/
theorem inv_leftBlockPreconditioner {A_tilde : Matrix ι ι ℝ} (B : Matrix κ ι ℝ)
    {S_tilde : Matrix κ κ ℝ} (hA : IsUnit A_tilde) (hS : IsUnit S_tilde) :
    (leftBlockPreconditioner A_tilde B S_tilde)⁻¹ =
      Matrix.fromBlocks A_tilde⁻¹ 0 (S_tilde⁻¹ * B * A_tilde⁻¹) (-S_tilde⁻¹) := by
  have hA_inv : A_tilde⁻¹ * A_tilde = 1 :=
    Matrix.nonsing_inv_mul A_tilde (A_tilde.isUnit_iff_isUnit_det.mp hA)
  have hS_inv : S_tilde⁻¹ * S_tilde = 1 :=
    Matrix.nonsing_inv_mul S_tilde (S_tilde.isUnit_iff_isUnit_det.mp hS)
  apply Matrix.inv_eq_left_inv
  rw [leftBlockPreconditioner_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Matrix.mul_assoc, hA_inv, hS_inv, Matrix.mul_one, add_neg_cancel,
    Matrix.fromBlocks_one]

/-- Explicit block inverse of `rightBlockPreconditioner A_tilde B S_tilde` when `A_tilde` and
`S_tilde` are invertible. -/
theorem inv_rightBlockPreconditioner {A_tilde : Matrix ι ι ℝ} (B : Matrix κ ι ℝ)
    {S_tilde : Matrix κ κ ℝ} (hA : IsUnit A_tilde) (hS : IsUnit S_tilde) :
    (rightBlockPreconditioner A_tilde B S_tilde)⁻¹ =
      Matrix.fromBlocks A_tilde⁻¹ (A_tilde⁻¹ * Bᵀ * S_tilde⁻¹) 0 (-S_tilde⁻¹) := by
  have hA_inv : A_tilde⁻¹ * A_tilde = 1 :=
    Matrix.nonsing_inv_mul A_tilde (A_tilde.isUnit_iff_isUnit_det.mp hA)
  have hS_inv : S_tilde⁻¹ * S_tilde = 1 :=
    Matrix.nonsing_inv_mul S_tilde (S_tilde.isUnit_iff_isUnit_det.mp hS)
  apply Matrix.inv_eq_left_inv
  rw [rightBlockPreconditioner_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Matrix.mul_assoc, hA_inv, hS_inv, Matrix.mul_one, add_neg_cancel,
    Matrix.fromBlocks_one]

/-- **Ideal left-preconditioned saddle-point operator**: when the velocity block preconditioner is
exact (`A_tilde = A`) and both `A` and `S_tilde` are invertible,
`(leftBlockPreconditioner A B S_tilde)⁻¹ * saddleBlockMatrix A B` is block upper-triangular with
diagonal blocks `1` and `S_tilde⁻¹ * schurMatrix A B`. -/
theorem inv_leftBlockPreconditioner_mul_saddleBlockMatrix {A : Matrix ι ι ℝ} (B : Matrix κ ι ℝ)
    {S_tilde : Matrix κ κ ℝ} (hA : IsUnit A) (hS : IsUnit S_tilde) :
    (leftBlockPreconditioner A B S_tilde)⁻¹ * saddleBlockMatrix A B =
      Matrix.fromBlocks 1 (A⁻¹ * Bᵀ) 0 (S_tilde⁻¹ * schurMatrix A B) := by
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)
  rw [inv_leftBlockPreconditioner B hA hS, saddleBlockMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_assoc, hA_inv,
    Matrix.mul_one, add_neg_cancel, schurMatrix_def]

/-- **Ideal right-preconditioned saddle-point operator**: when `A` and `S_tilde` are invertible,
`saddleBlockMatrix A B * (rightBlockPreconditioner A B S_tilde)⁻¹` is block lower-triangular with
diagonal blocks `1` and `schurMatrix A B * S_tilde⁻¹`. -/
theorem saddleBlockMatrix_mul_inv_rightBlockPreconditioner {A : Matrix ι ι ℝ} (B : Matrix κ ι ℝ)
    {S_tilde : Matrix κ κ ℝ} (hA : IsUnit A) (hS : IsUnit S_tilde) :
    saddleBlockMatrix A B * (rightBlockPreconditioner A B S_tilde)⁻¹ =
      Matrix.fromBlocks 1 0 (B * A⁻¹) (schurMatrix A B * S_tilde⁻¹) := by
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)
  rw [inv_rightBlockPreconditioner B hA hS, saddleBlockMatrix_def, Matrix.fromBlocks_multiply]
  have h12 : A * (A⁻¹ * Bᵀ * S_tilde⁻¹) + Bᵀ * -S_tilde⁻¹ = 0 := by
    calc A * (A⁻¹ * Bᵀ * S_tilde⁻¹) + Bᵀ * -S_tilde⁻¹
        = (A * A⁻¹) * (Bᵀ * S_tilde⁻¹) - Bᵀ * S_tilde⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_neg, sub_eq_add_neg]
      _ = 0 := by rw [hA_mul, Matrix.one_mul, sub_self]
  rw [h12]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hA_mul, schurMatrix_def, Matrix.mul_assoc]

private lemma isRoot_charpoly_one_iff (μ : ℝ) :
    Polynomial.IsRoot (1 : Matrix ι ι ℝ).charpoly μ ↔ Nonempty ι ∧ μ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.charpoly_diagonal, Polynomial.IsRoot.def,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_const,
    Finset.card_univ, pow_eq_zero_iff', sub_eq_zero, Ne, Fintype.card_eq_zero_iff, not_isEmpty_iff,
    and_comm]

/-- **Ideal left-preconditioned saddle-point spectrum**: when `A` and `S_tilde` are invertible,
the real eigenvalues of `(leftBlockPreconditioner A B S_tilde)⁻¹ * saddleBlockMatrix A B` consist
precisely of `1` (when `ι` is nonempty) together with `spectrum ℝ (S_tilde⁻¹ * schurMatrix A B)`. -/
theorem mem_spectrum_inv_leftBlockPreconditioner_mul_saddleBlockMatrix
    {A : Matrix ι ι ℝ} (B : Matrix κ ι ℝ) {S_tilde : Matrix κ κ ℝ}
    (hA : IsUnit A) (hS : IsUnit S_tilde) {μ : ℝ} :
    μ ∈ spectrum ℝ ((leftBlockPreconditioner A B S_tilde)⁻¹ * saddleBlockMatrix A B) ↔
      (Nonempty ι ∧ μ = 1) ∨ μ ∈ spectrum ℝ (S_tilde⁻¹ * schurMatrix A B) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    inv_leftBlockPreconditioner_mul_saddleBlockMatrix B hA hS,
    Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero,
    ← Polynomial.IsRoot.def, ← Polynomial.IsRoot.def, isRoot_charpoly_one_iff,
    Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- **Ideal right-preconditioned saddle-point spectrum**: when `A` and `S_tilde` are invertible,
the real spectrum of `saddleBlockMatrix A B * (rightBlockPreconditioner A B S_tilde)⁻¹` coincides
with that of the ideal left-preconditioned operator. -/
theorem mem_spectrum_saddleBlockMatrix_mul_inv_rightBlockPreconditioner
    {A : Matrix ι ι ℝ} (B : Matrix κ ι ℝ) {S_tilde : Matrix κ κ ℝ}
    (hA : IsUnit A) (hS : IsUnit S_tilde) {μ : ℝ} :
    μ ∈ spectrum ℝ (saddleBlockMatrix A B * (rightBlockPreconditioner A B S_tilde)⁻¹) ↔
      (Nonempty ι ∧ μ = 1) ∨ μ ∈ spectrum ℝ (S_tilde⁻¹ * schurMatrix A B) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    saddleBlockMatrix_mul_inv_rightBlockPreconditioner B hA hS,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_mul_comm (schurMatrix A B) S_tilde⁻¹,
    Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero, ← Polynomial.IsRoot.def,
    ← Polynomial.IsRoot.def, isRoot_charpoly_one_iff, Matrix.mem_spectrum_iff_isRoot_charpoly]

end PreconditionerSpectrum

end SaddleAndBlockPreconditioners

/-! ### 2. Variational Supremum Identity for the Schur Complement -/

/-- Transfer of a supremum over nonzero coordinate vectors `v : ι → ℝ` across any linear
equivalence `e : V ≃ₗ[ℝ] (ι → ℝ)` (such as `φ.equivFun` for a basis `φ : Module.Basis ι ℝ V`). -/
theorem sSup_nonzero_range_equiv {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : V ≃ₗ[ℝ] (ι → ℝ)) (f : (ι → ℝ) → ℝ) :
    sSup (Set.range fun v : {v : ι → ℝ // v ≠ 0} ↦ f v.1) =
      sSup (Set.range fun w : {w : V // w ≠ 0} ↦ f (e w.1)) := by
  refine congrArg sSup (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨⟨v, hv⟩, rfl⟩
    refine ⟨⟨e.symm v, fun h0 ↦ hv ?_⟩, by simp⟩
    simpa [h0] using (e.apply_symm_apply v).symm
  · rintro ⟨⟨w, hw⟩, rfl⟩
    exact ⟨⟨e w, fun h0 ↦ hw (e.injective (by simpa using h0))⟩, rfl⟩

private lemma posDef_cauchy_schwarz {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v u : ι → ℝ) :
    (v ⬝ᵥ (A *ᵥ u)) ^ 2 ≤ (v ⬝ᵥ (A *ᵥ v)) * (u ⬝ᵥ (A *ᵥ u)) := by
  by_cases hv : v = 0
  · simp [hv]
  have ha : 0 < v ⬝ᵥ (A *ᵥ v) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
  set b := v ⬝ᵥ (A *ᵥ u)
  set c := u ⬝ᵥ (A *ᵥ u)
  have hsym : u ⬝ᵥ (A *ᵥ v) = b := hA.isHermitian.isSymm.dotProduct_mulVec_comm
  have hnonneg : 0 ≤ (u + (-(b / (v ⬝ᵥ (A *ᵥ v)))) • v) ⬝ᵥ
      (A *ᵥ (u + (-(b / (v ⬝ᵥ (A *ᵥ v)))) • v)) := by
    simpa only [star_trivial] using
      hA.posSemidef.dotProduct_mulVec_nonneg (u + (-(b / (v ⬝ᵥ (A *ᵥ v)))) • v)
  have hexpand :
      (u + (-(b / (v ⬝ᵥ (A *ᵥ v)))) • v) ⬝ᵥ (A *ᵥ (u + (-(b / (v ⬝ᵥ (A *ᵥ v)))) • v)) =
        c + 2 * (-(b / (v ⬝ᵥ (A *ᵥ v)))) * b +
          (-(b / (v ⬝ᵥ (A *ᵥ v)))) ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
    ring
  rw [hexpand] at hnonneg
  have hmul : 0 ≤ (v ⬝ᵥ (A *ᵥ v)) *
      (c + 2 * (-(b / (v ⬝ᵥ (A *ᵥ v)))) * b +
        (-(b / (v ⬝ᵥ (A *ᵥ v)))) ^ 2 * (v ⬝ᵥ (A *ᵥ v))) :=
    mul_nonneg ha.le hnonneg
  have hring : (v ⬝ᵥ (A *ᵥ v)) *
      (c + 2 * (-(b / (v ⬝ᵥ (A *ᵥ v)))) * b +
        (-(b / (v ⬝ᵥ (A *ᵥ v)))) ^ 2 * (v ⬝ᵥ (A *ᵥ v))) =
      (v ⬝ᵥ (A *ᵥ v)) * c - b ^ 2 := by
    have hane : v ⬝ᵥ (A *ᵥ v) ≠ 0 := ha.ne'
    field_simp [hane]
    ring
  linarith

section SchurSupremum

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Quadratic-form identity `q ⬝ᵥ (schurMatrix A B *ᵥ q) = (Bᵀ *ᵥ q) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q))`. -/
theorem dotProduct_schurMatrix_mulVec (A : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (q : κ → ℝ) :
    q ⬝ᵥ (schurMatrix A B *ᵥ q) = (Bᵀ *ᵥ q) ⬝ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ q)) := by
  rw [schurMatrix_eq_stabilizedSchur_zero, Matrix.dotProduct_stabilizedSchur_mulVec,
    Matrix.zero_mulVec, dotProduct_zero, add_zero]


/-- Pointwise Rayleigh upper bound: for every nonzero `v : ι → ℝ` and positive-definite `A`,
`(v ⬝ᵥ (Bᵀ *ᵥ q)) ^ 2 / (v ⬝ᵥ (A *ᵥ v)) ≤ q ⬝ᵥ (schurMatrix A B *ᵥ q)`. -/
theorem div_le_dotProduct_schurMatrix {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (B : Matrix κ ι ℝ) (q : κ → ℝ) {v : ι → ℝ} (hv : v ≠ 0) :
    (v ⬝ᵥ (Bᵀ *ᵥ q)) ^ 2 / (v ⬝ᵥ (A *ᵥ v)) ≤ q ⬝ᵥ (schurMatrix A B *ᵥ q) := by
  have hvA : 0 < v ⬝ᵥ (A *ᵥ v) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  set w := Bᵀ *ᵥ q
  set u := A⁻¹ *ᵥ w
  have hAu : A *ᵥ u = w := by rw [Matrix.mulVec_mulVec, hA_mul, Matrix.one_mulVec]
  have huAu : u ⬝ᵥ (A *ᵥ u) = q ⬝ᵥ (schurMatrix A B *ᵥ q) := by
    rw [hAu, dotProduct_comm, dotProduct_schurMatrix_mulVec]
  rw [div_le_iff₀ hvA, ← huAu, ← hAu, mul_comm]
  exact posDef_cauchy_schwarz hA v u

/-- **Variational supremum representation of the Schur complement quadratic form**: when `A` is
positive definite on a nonempty finite index type `ι`,
`q ⬝ᵥ (schurMatrix A B *ᵥ q) = sup_{v ≠ 0} (v ⬝ᵥ (Bᵀ *ᵥ q)) ^ 2 / (v ⬝ᵥ (A *ᵥ v))`. -/
theorem dotProduct_schurMatrix_eq_sSup [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (B : Matrix κ ι ℝ) (q : κ → ℝ) :
    q ⬝ᵥ (schurMatrix A B *ᵥ q) =
      sSup (Set.range fun v : {v : ι → ℝ // v ≠ 0} ↦
        (v.1 ⬝ᵥ (Bᵀ *ᵥ q)) ^ 2 / (v.1 ⬝ᵥ (A *ᵥ v.1))) := by
  let f : {v : ι → ℝ // v ≠ 0} → ℝ := fun v ↦
    (v.1 ⬝ᵥ (Bᵀ *ᵥ q)) ^ 2 / (v.1 ⬝ᵥ (A *ᵥ v.1))
  have hbdd : BddAbove (Set.range f) :=
    ⟨q ⬝ᵥ (schurMatrix A B *ᵥ q), by
      rintro _ ⟨v, rfl⟩
      exact div_le_dotProduct_schurMatrix hA B q v.2⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hv₀_ne : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 i₀
    norm_num at this
  refine le_antisymm ?_ (csSup_le ⟨_, ⟨⟨_, hv₀_ne⟩, rfl⟩⟩ ?_)
  · by_cases hw : Bᵀ *ᵥ q = 0
    · have hq0 : q ⬝ᵥ (schurMatrix A B *ᵥ q) = 0 := by
        rw [dotProduct_schurMatrix_mulVec, hw, zero_dotProduct]
      have hf0 : f ⟨fun _ ↦ 1, hv₀_ne⟩ = 0 := by
        dsimp only [f]
        rw [hw, dotProduct_zero, zero_pow two_ne_zero, zero_div]
      rw [hq0, ← hf0]
      exact le_csSup hbdd ⟨⟨fun _ ↦ 1, hv₀_ne⟩, rfl⟩
    · have hA_mul : A * A⁻¹ = 1 :=
        Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
      set u := A⁻¹ *ᵥ (Bᵀ *ᵥ q)
      have hAu : A *ᵥ u = Bᵀ *ᵥ q := by rw [Matrix.mulVec_mulVec, hA_mul, Matrix.one_mulVec]
      have hu_ne : u ≠ 0 := fun h0 ↦ hw (by rw [← hAu, h0, Matrix.mulVec_zero])
      have huAu_pos : 0 < u ⬝ᵥ (A *ᵥ u) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hu_ne
      have hfu : f ⟨u, hu_ne⟩ = q ⬝ᵥ (schurMatrix A B *ᵥ q) := by
        dsimp only [f]
        rw [← hAu, sq, mul_div_cancel_right₀ _ huAu_pos.ne', hAu, dotProduct_comm,
          dotProduct_schurMatrix_mulVec]
      rw [← hfu]
      exact le_csSup hbdd ⟨⟨u, hu_ne⟩, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact div_le_dotProduct_schurMatrix hA B q v.2

/-- Upper-bound criterion for `q ⬝ᵥ (schurMatrix A B *ᵥ q)`: if
`(v ⬝ᵥ (Bᵀ *ᵥ q)) ^ 2 ≤ C * (v ⬝ᵥ (A *ᵥ v))` for every nonzero `v : ι → ℝ`, then
`q ⬝ᵥ (schurMatrix A B *ᵥ q) ≤ C`. -/
theorem dotProduct_schurMatrix_le_of_forall [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {B : Matrix κ ι ℝ} {q : κ → ℝ} {C : ℝ}
    (hC : ∀ v : ι → ℝ, v ≠ 0 → (v ⬝ᵥ (Bᵀ *ᵥ q)) ^ 2 ≤ C * (v ⬝ᵥ (A *ᵥ v))) :
    q ⬝ᵥ (schurMatrix A B *ᵥ q) ≤ C := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hv₀_ne : (fun _ : ι ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 i₀
    norm_num at this
  rw [dotProduct_schurMatrix_eq_sSup hA B q]
  refine csSup_le ⟨_, ⟨⟨_, hv₀_ne⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨v, hv⟩, rfl⟩
  have hvA : 0 < v ⬝ᵥ (A *ᵥ v) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
  exact (div_le_iff₀ hvA).mpr (hC v hv)

/-- Lower-bound criterion for `q ⬝ᵥ (schurMatrix A B *ᵥ q)`: if there exists a nonzero `v : ι → ℝ`
satisfying `c * (v ⬝ᵥ (A *ᵥ v)) ≤ (v ⬝ᵥ (Bᵀ *ᵥ q)) ^ 2`, then `c ≤ q ⬝ᵥ (schurMatrix A B *ᵥ q)`. -/
theorem le_dotProduct_schurMatrix_of_exists {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {B : Matrix κ ι ℝ} {q : κ → ℝ} {c : ℝ}
    (hc : ∃ v : ι → ℝ, v ≠ 0 ∧ c * (v ⬝ᵥ (A *ᵥ v)) ≤ (v ⬝ᵥ (Bᵀ *ᵥ q)) ^ 2) :
    c ≤ q ⬝ᵥ (schurMatrix A B *ᵥ q) := by
  obtain ⟨v, hv, hle⟩ := hc
  have hvA : 0 < v ⬝ᵥ (A *ᵥ v) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
  exact ((le_div_iff₀ hvA).mpr hle).trans (div_le_dotProduct_schurMatrix hA B q hv)

/-- Anti-monotonicity of the Schur complement quadratic form in the primal operator `A`: if
`A` and `T` are positive definite and `v ⬝ᵥ (A *ᵥ v) ≤ γ * (v ⬝ᵥ (T *ᵥ v))` for all `v` with
`0 < γ`, then `(1 / γ) * (q ⬝ᵥ (schurMatrix T B *ᵥ q)) ≤ q ⬝ᵥ (schurMatrix A B *ᵥ q)`. -/
theorem one_div_mul_dotProduct_schurMatrix_le {A T : Matrix ι ι ℝ}
    (hA : A.PosDef) (hT : T.PosDef) {B : Matrix κ ι ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hAT : ∀ v : ι → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ γ * (v ⬝ᵥ (T *ᵥ v))) (q : κ → ℝ) :
    (1 / γ) * (q ⬝ᵥ (schurMatrix T B *ᵥ q)) ≤ q ⬝ᵥ (schurMatrix A B *ᵥ q) := by
  by_cases hne : Nonempty ι
  · rw [one_div_mul_eq_div, div_le_iff₀' hγ]
    refine dotProduct_schurMatrix_le_of_forall hT fun v hv ↦ ?_
    have hvA : 0 < v ⬝ᵥ (A *ᵥ v) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
    have hSA_nonneg : 0 ≤ q ⬝ᵥ (schurMatrix A B *ᵥ q) := by
      simpa only [star_trivial] using (posSemidef_schurMatrix hA B).dotProduct_mulVec_nonneg q
    have h1 : (v ⬝ᵥ (Bᵀ *ᵥ q)) ^ 2 ≤ (q ⬝ᵥ (schurMatrix A B *ᵥ q)) * (v ⬝ᵥ (A *ᵥ v)) :=
      (div_le_iff₀ hvA).mp (div_le_dotProduct_schurMatrix hA B q hv)
    have h2 : (q ⬝ᵥ (schurMatrix A B *ᵥ q)) * (v ⬝ᵥ (A *ᵥ v)) ≤
        (γ * (q ⬝ᵥ (schurMatrix A B *ᵥ q))) * (v ⬝ᵥ (T *ᵥ v)) := by
      calc (q ⬝ᵥ (schurMatrix A B *ᵥ q)) * (v ⬝ᵥ (A *ᵥ v))
          ≤ (q ⬝ᵥ (schurMatrix A B *ᵥ q)) * (γ * (v ⬝ᵥ (T *ᵥ v))) :=
            mul_le_mul_of_nonneg_left (hAT v) hSA_nonneg
        _ = (γ * (q ⬝ᵥ (schurMatrix A B *ᵥ q))) * (v ⬝ᵥ (T *ᵥ v)) := by ring
    exact h1.trans h2
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have h0 : Bᵀ *ᵥ q = 0 := Subsingleton.elim _ _
    simp only [dotProduct_schurMatrix_mulVec, h0, zero_dotProduct, mul_zero, le_rfl]

/-- **Algebraic inf–sup quadratic-form lower bound for `schurMatrix`**: when `B` has full row rank
and `T`, `W` are positive definite on a nonempty pressure index type `κ`,
`(Matrix.algInfSup B T W) ^ 2 * (q ⬝ᵥ (W *ᵥ q)) ≤ q ⬝ᵥ (schurMatrix T B *ᵥ q)` for every `q`. -/
theorem algInfSup_sq_mul_dotProduct_le_schurMatrix [Nonempty κ]
    {B : Matrix κ ι ℝ} {T : Matrix ι ι ℝ} {W : Matrix κ κ ℝ}
    (hB : B.HasFullRowRank) (hT : T.PosDef) (hW : W.PosDef) (q : κ → ℝ) :
    (Matrix.algInfSup B T W) ^ 2 * (q ⬝ᵥ (W *ᵥ q)) ≤ q ⬝ᵥ (schurMatrix T B *ᵥ q) := by
  classical
  have hsym_sqrt : (CFC.sqrt W)ᵀ = CFC.sqrt W := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq
  let hNormPos := hW.posDef_invSqrt_mul_mul_invSqrt (hB.posDef_mul_inv_mul_transpose hT)
  have hray := hNormPos.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (CFC.sqrt W *ᵥ q)
  have hW_eq : (CFC.sqrt W *ᵥ q) ⬝ᵥ (CFC.sqrt W *ᵥ q) = q ⬝ᵥ (W *ᵥ q) := by
    calc (CFC.sqrt W *ᵥ q) ⬝ᵥ (CFC.sqrt W *ᵥ q)
        = ((CFC.sqrt W)ᵀ *ᵥ (CFC.sqrt W *ᵥ q)) ⬝ᵥ q := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            dotProduct_comm]
      _ = q ⬝ᵥ ((CFC.sqrt W * CFC.sqrt W) *ᵥ q) := by
          rw [hsym_sqrt, Matrix.mulVec_mulVec, dotProduct_comm]
      _ = q ⬝ᵥ (W *ᵥ q) := by rw [CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg]
  have hS_eq :
      (CFC.sqrt W *ᵥ q) ⬝ᵥ ((hW.invSqrt * (B * T⁻¹ * Bᵀ) * hW.invSqrt) *ᵥ (CFC.sqrt W *ᵥ q)) =
        q ⬝ᵥ (schurMatrix T B *ᵥ q) := by
    have h1 : (hW.invSqrt * (B * T⁻¹ * Bᵀ) * hW.invSqrt) * CFC.sqrt W =
        hW.invSqrt * (B * T⁻¹ * Bᵀ) := by
      rw [Matrix.mul_assoc, hW.invSqrt_mul_sqrt, Matrix.mul_one]
    have h2 : CFC.sqrt W * (hW.invSqrt * (B * T⁻¹ * Bᵀ)) = schurMatrix T B := by
      rw [← Matrix.mul_assoc, hW.sqrt_mul_invSqrt, Matrix.one_mul, schurMatrix_def]
    calc (CFC.sqrt W *ᵥ q) ⬝ᵥ ((hW.invSqrt * (B * T⁻¹ * Bᵀ) * hW.invSqrt) *ᵥ (CFC.sqrt W *ᵥ q))
        = q ⬝ᵥ ((CFC.sqrt W)ᵀ *ᵥ
            (((hW.invSqrt * (B * T⁻¹ * Bᵀ) * hW.invSqrt) * CFC.sqrt W) *ᵥ q)) := by
          rw [Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = q ⬝ᵥ (schurMatrix T B *ᵥ q) := by rw [hsym_sqrt, h1, Matrix.mulVec_mulVec, h2]
  rw [Matrix.algInfSup_sq_eq_minEigenvalue hB hT hW]
  rwa [hW_eq, hS_eq] at hray

/-- **Galerkin variational supremum representation of the Schur complement**:
for finite bases `φ : Module.Basis ι ℝ V` and `ψ : Module.Basis κ ℝ Q`, a positive-definite Galerkin
stiffness matrix `A = Matrix.galerkinStiffness a φ`, and coupling matrix
`B i j = b (φ j) (ψ i)`, every discrete pressure `q_h : Q` satisfies
`(ψ.repr q_h) ⬝ᵥ (schurMatrix A B *ᵥ ψ.repr q_h) = sup_{v_h ≠ 0} (b v_h q_h) ^ 2 / a v_h v_h`. -/
theorem dotProduct_schurMatrix_galerkin_eq_sSup {V Q : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Q] [Module ℝ Q] [Nonempty ι]
    (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
    (φ : Module.Basis ι ℝ V) (ψ : Module.Basis κ ℝ Q)
    (hA : (Matrix.galerkinStiffness a φ).PosDef) (q_h : Q) :
    let A := Matrix.galerkinStiffness a φ
    let B : Matrix κ ι ℝ := Matrix.of fun i j ↦ b (φ j) (ψ i)
    (ψ.repr q_h) ⬝ᵥ (schurMatrix A B *ᵥ ψ.repr q_h) =
      sSup (Set.range fun v_h : {v : V // v ≠ 0} ↦ (b v_h.1 q_h) ^ 2 / a v_h.1 v_h.1) := by
  intro A B
  rw [dotProduct_schurMatrix_eq_sSup hA B (ψ.repr q_h),
    sSup_nonzero_range_equiv φ.equivFun
      (fun v ↦ (v ⬝ᵥ (Bᵀ *ᵥ ⇑(ψ.repr q_h))) ^ 2 / (v ⬝ᵥ (A *ᵥ v)))]
  refine congrArg sSup (congrArg Set.range (funext fun ⟨v_h, _⟩ ↦ ?_))
  have hrepr : φ.equivFun v_h = ⇑(φ.repr v_h) := rfl
  have ha_eq : (φ.equivFun v_h) ⬝ᵥ (A *ᵥ φ.equivFun v_h) = a v_h v_h := by
    rw [hrepr, Matrix.dotProduct_mulVec_galerkinStiffness, φ.sum_repr]
  have hb_eq : (φ.equivFun v_h) ⬝ᵥ (Bᵀ *ᵥ ψ.repr q_h) = b v_h q_h := by
    rw [hrepr]
    calc (⇑(φ.repr v_h)) ⬝ᵥ (Bᵀ *ᵥ ψ.repr q_h)
        = ∑ j, φ.repr v_h j * ∑ i, B i j * ψ.repr q_h i := by
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      _ = ∑ j, φ.repr v_h j * b (φ j) q_h := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (φ.repr v_h j * ·) ?_
          conv_rhs => rw [← ψ.sum_repr q_h]
          simp only [B, Matrix.of_apply, map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = b (∑ j, φ.repr v_h j • φ j) q_h := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = b v_h q_h := by rw [φ.sum_repr]
  dsimp only
  rw [hb_eq, ha_eq]

end SchurSupremum

/-! ### 3. Preconditioned Schur Eigenvalues, Reality, and Two-Sided Enclosures -/

section PrecondSchurEigenvalues

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `lam` is a real eigenvalue of the preconditioned Schur operator `S_tilde⁻¹ * S`, meaning there
exists a nonzero vector `x : κ → ℝ` such that `(S_tilde⁻¹ * S) *ᵥ x = lam • x`. -/
def IsPrecondSchurEigenvalue (S_tilde S : Matrix κ κ ℝ) (lam : ℝ) : Prop :=
  ∃ x : κ → ℝ, x ≠ 0 ∧ (S_tilde⁻¹ * S) *ᵥ x = lam • x

/-- Definitional unfolding of `Papers.«arxiv-2307.14688».IsPrecondSchurEigenvalue`. -/
theorem isPrecondSchurEigenvalue_def (S_tilde S : Matrix κ κ ℝ) (lam : ℝ) :
    IsPrecondSchurEigenvalue S_tilde S lam =
      (∃ x : κ → ℝ, x ≠ 0 ∧ (S_tilde⁻¹ * S) *ᵥ x = lam • x) := by rfl

@[simp, grind =]
theorem isPrecondSchurEigenvalue_iff {S_tilde S : Matrix κ κ ℝ} {lam : ℝ} :
    IsPrecondSchurEigenvalue S_tilde S lam ↔
      ∃ x : κ → ℝ, x ≠ 0 ∧ (S_tilde⁻¹ * S) *ᵥ x = lam • x := by rfl

private lemma isUnit_mulVec_eq_zero_iff_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) {x : n → ℝ} :
    M *ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, Matrix.mulVec_zero]⟩
  obtain ⟨u, rfl⟩ := hM
  calc x = ((↑u⁻¹ : Matrix n n ℝ) * (↑u : Matrix n n ℝ)) *ᵥ x := by
        rw [Units.inv_mul, Matrix.one_mulVec]
    _ = (↑u⁻¹ : Matrix n n ℝ) *ᵥ ((↑u : Matrix n n ℝ) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hx, Matrix.mulVec_zero]

/-- Equivalence between `IsPrecondSchurEigenvalue S_tilde S lam` and the generalized eigenvalue
problem `S *ᵥ x = lam • (S_tilde *ᵥ x)` when `S_tilde` is positive definite. -/
theorem isPrecondSchurEigenvalue_iff_genEigen {S_tilde S : Matrix κ κ ℝ}
    (hSt : S_tilde.PosDef) {lam : ℝ} :
    IsPrecondSchurEigenvalue S_tilde S lam ↔
      ∃ x : κ → ℝ, x ≠ 0 ∧ S *ᵥ x = lam • (S_tilde *ᵥ x) := by
  have hdet : IsUnit S_tilde.det := S_tilde.isUnit_iff_isUnit_det.mp hSt.isUnit
  have hmul_inv : S_tilde * S_tilde⁻¹ = 1 := Matrix.mul_nonsing_inv S_tilde hdet
  have hinv_mul : S_tilde⁻¹ * S_tilde = 1 := Matrix.nonsing_inv_mul S_tilde hdet
  rw [isPrecondSchurEigenvalue_iff]
  refine ⟨fun ⟨x, hx, heig⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, heig⟩ ↦ ⟨x, hx, ?_⟩⟩
  · have h := congrArg (S_tilde *ᵥ ·) heig
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul,
      Matrix.mulVec_smul] at h
  · rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinv_mul,
      Matrix.one_mulVec]

/-- Equivalence between `IsPrecondSchurEigenvalue S_tilde S lam` and the symmetrically
preconditioned eigenproblem `(hSt.invSqrt * S * hSt.invSqrt) *ᵥ z = lam • z`. -/
theorem isPrecondSchurEigenvalue_iff_symmConj {S_tilde S : Matrix κ κ ℝ}
    (hSt : S_tilde.PosDef) {lam : ℝ} :
    IsPrecondSchurEigenvalue S_tilde S lam ↔
      ∃ z : κ → ℝ, z ≠ 0 ∧ (hSt.invSqrt * S * hSt.invSqrt) *ᵥ z = lam • z := by
  rw [isPrecondSchurEigenvalue_iff]
  constructor
  · rintro ⟨x, hx, heig⟩
    set z := CFC.sqrt S_tilde *ᵥ x
    have hxz : hSt.invSqrt *ᵥ z = x := by
      rw [Matrix.mulVec_mulVec, hSt.invSqrt_mul_sqrt, Matrix.one_mulVec]
    have hz_ne : z ≠ 0 := fun h0 ↦ hx (by rw [← hxz, h0, Matrix.mulVec_zero])
    refine ⟨z, hz_ne, ?_⟩
    have hmul := congrArg (CFC.sqrt S_tilde *ᵥ ·) heig
    rw [← hSt.invSqrt_mul_invSqrt, Matrix.mulVec_mulVec, Matrix.mulVec_smul] at hmul
    calc (hSt.invSqrt * S * hSt.invSqrt) *ᵥ z
        = (hSt.invSqrt * S * (hSt.invSqrt * CFC.sqrt S_tilde)) *ᵥ x := by
          simp only [z, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (hSt.invSqrt * S) *ᵥ x := by
          rw [hSt.invSqrt_mul_sqrt, Matrix.mul_one]
      _ = (CFC.sqrt S_tilde * (hSt.invSqrt * hSt.invSqrt * S)) *ᵥ x := by
          rw [← Matrix.mul_assoc (CFC.sqrt S_tilde),
            ← Matrix.mul_assoc (CFC.sqrt S_tilde), hSt.sqrt_mul_invSqrt, Matrix.one_mul]
      _ = lam • z := hmul
  · rintro ⟨z, hz, heig⟩
    set x := hSt.invSqrt *ᵥ z
    have hx_ne : x ≠ 0 := mt (isUnit_mulVec_eq_zero_iff_eq_zero hSt.isUnit_invSqrt).mp hz
    refine ⟨x, hx_ne, ?_⟩
    calc (S_tilde⁻¹ * S) *ᵥ x
        = (hSt.invSqrt * hSt.invSqrt * S) *ᵥ (hSt.invSqrt *ᵥ z) := by
          rw [hSt.invSqrt_mul_invSqrt]
      _ = hSt.invSqrt *ᵥ ((hSt.invSqrt * S * hSt.invSqrt) *ᵥ z) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = lam • x := by rw [heig, Matrix.mulVec_smul]

/-- `IsPrecondSchurEigenvalue S_tilde S lam` holds if and only if `lam` lies in
`spectrum ℝ (S_tilde⁻¹ * S)`. -/
theorem isPrecondSchurEigenvalue_iff_mem_spectrum {S_tilde S : Matrix κ κ ℝ} {lam : ℝ} :
    IsPrecondSchurEigenvalue S_tilde S lam ↔ lam ∈ spectrum ℝ (S_tilde⁻¹ * S) := by
  rw [isPrecondSchurEigenvalue_iff, spectrum.mem_iff, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · rintro ⟨x, hx, heig⟩ hinj
    apply hx
    apply hinj
    rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, heig, sub_self]
  · intro hnotinj
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨x₁, x₂, heq, hne⟩ := hnotinj
    refine ⟨x₁ - x₂, sub_ne_zero.mpr hne, ?_⟩
    have hsub : (algebraMap ℝ (Matrix κ κ ℝ) lam - S_tilde⁻¹ * S) *ᵥ (x₁ - x₂) = 0 := by
      rw [Matrix.mulVec_sub, heq, sub_self]
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm

/-- Characteristic polynomial equality `(S_tilde⁻¹ * S).charpoly =
(hSt.invSqrt * S * hSt.invSqrt).charpoly` via symmetric similarity. -/
theorem charpoly_inv_mul_eq_symmConj {S_tilde S : Matrix κ κ ℝ} (hSt : S_tilde.PosDef) :
    (S_tilde⁻¹ * S).charpoly = (hSt.invSqrt * S * hSt.invSqrt).charpoly := by
  rw [← hSt.invSqrt_mul_invSqrt, Matrix.mul_assoc hSt.invSqrt hSt.invSqrt S,
    Matrix.charpoly_mul_comm hSt.invSqrt (hSt.invSqrt * S), Matrix.mul_assoc]

/-- **Complex spectrum reality of `S_tilde⁻¹ * S`**: when `S_tilde` is positive definite and `S` is
symmetric, every complex eigenvalue `μ ∈ spectrum ℂ ((S_tilde⁻¹ * S).map Complex.ofReal)` has zero
imaginary part (`μ.im = 0`) and real part satisfying `IsPrecondSchurEigenvalue S_tilde S μ.re`. -/
theorem mem_spectrum_complex_inv_mul_im_eq_zero_and_re {S_tilde S : Matrix κ κ ℝ}
    (hSt : S_tilde.PosDef) (hS : S.IsSymm)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((S_tilde⁻¹ * S).map Complex.ofReal)) :
    μ.im = 0 ∧ IsPrecondSchurEigenvalue S_tilde S μ.re := by
  let hN_symm := hSt.isSymm_invSqrt_mul_mul_invSqrt hS
  let hN_herm := Matrix.isHermitian_iff_isSymm.mpr hN_symm
  have hmap : (S_tilde⁻¹ * S).map Complex.ofReal = (S_tilde⁻¹ * S).map Complex.ofRealHom := rfl
  rw [hmap, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
    charpoly_inv_mul_eq_symmConj hSt, hN_herm.charpoly_eq, Polynomial.map_prod] at hμ
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero,
    Complex.ofRealHom_eq_coe] at hμ
  obtain ⟨i, rfl⟩ := hμ
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re, isPrecondSchurEigenvalue_iff_mem_spectrum,
    Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_inv_mul_eq_symmConj hSt,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact hN_herm.eigenvalues_mem_spectrum_real i

/-- The smallest eigenvalue of `S_tilde⁻¹ * S`, defined as the minimum eigenvalue of the
symmetrically preconditioned matrix `hSt.invSqrt * S * hSt.invSqrt`. -/
def precondSchurMinEig {S_tilde S : Matrix κ κ ℝ} (hSt : S_tilde.PosDef) (hS : S.IsSymm) : ℝ :=
  (hSt.isSymm_invSqrt_mul_mul_invSqrt hS).minEigenvalue

/-- Definitional unfolding of `Papers.«arxiv-2307.14688».precondSchurMinEig`. -/
theorem precondSchurMinEig_def {S_tilde S : Matrix κ κ ℝ} (hSt : S_tilde.PosDef) (hS : S.IsSymm) :
    precondSchurMinEig hSt hS = (hSt.isSymm_invSqrt_mul_mul_invSqrt hS).minEigenvalue := by rfl

/-- The largest eigenvalue of `S_tilde⁻¹ * S`, defined as the maximum eigenvalue of the
symmetrically preconditioned matrix `hSt.invSqrt * S * hSt.invSqrt`. -/
def precondSchurMaxEig {S_tilde S : Matrix κ κ ℝ} (hSt : S_tilde.PosDef) (hS : S.IsSymm) : ℝ :=
  (hSt.isSymm_invSqrt_mul_mul_invSqrt hS).maxEigenvalue

/-- Definitional unfolding of `Papers.«arxiv-2307.14688».precondSchurMaxEig`. -/
theorem precondSchurMaxEig_def {S_tilde S : Matrix κ κ ℝ} (hSt : S_tilde.PosDef) (hS : S.IsSymm) :
    precondSchurMaxEig hSt hS = (hSt.isSymm_invSqrt_mul_mul_invSqrt hS).maxEigenvalue := by rfl

/-- Every eigenvalue `lam` of `S_tilde⁻¹ * S` lies in the interval
`[precondSchurMinEig hSt hS, precondSchurMaxEig hSt hS]`. -/
theorem precondSchurMinEig_le_and_le_precondSchurMaxEig {S_tilde S : Matrix κ κ ℝ}
    (hSt : S_tilde.PosDef) (hS : S.IsSymm) {lam : ℝ}
    (hlam : IsPrecondSchurEigenvalue S_tilde S lam) :
    precondSchurMinEig hSt hS ≤ lam ∧ lam ≤ precondSchurMaxEig hSt hS := by
  obtain ⟨z, hz, heig⟩ := (isPrecondSchurEigenvalue_iff_symmConj hSt).mp hlam
  rw [precondSchurMinEig_def, precondSchurMaxEig_def]
  exact (hSt.isSymm_invSqrt_mul_mul_invSqrt hS).eigenvalue_mem_Icc_of_mulVec_eq_smul hz heig

/-- Any two-sided quadratic-form bound `α * (q ⬝ᵥ (S_tilde *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q) ≤
β * (q ⬝ᵥ (S_tilde *ᵥ q))` encloses every preconditioned Schur eigenvalue `lam` in `[α, β]`. -/
theorem isPrecondSchurEigenvalue_bounds_of_quadForm {S_tilde S : Matrix κ κ ℝ}
    (hSt : S_tilde.PosDef) {α β : ℝ}
    (hlo : ∀ q : κ → ℝ, α * (q ⬝ᵥ (S_tilde *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q))
    (hhi : ∀ q : κ → ℝ, q ⬝ᵥ (S *ᵥ q) ≤ β * (q ⬝ᵥ (S_tilde *ᵥ q)))
    {lam : ℝ} (hlam : IsPrecondSchurEigenvalue S_tilde S lam) :
    α ≤ lam ∧ lam ≤ β := by
  obtain ⟨q, hq, heig⟩ := (isPrecondSchurEigenvalue_iff_genEigen hSt).mp hlam
  have hqSt : 0 < q ⬝ᵥ (S_tilde *ᵥ q) := by
    simpa only [star_trivial] using hSt.dotProduct_mulVec_pos hq
  have hlo_q := hlo q
  have hhi_q := hhi q
  rw [heig, dotProduct_smul, smul_eq_mul] at hlo_q hhi_q
  exact ⟨le_of_mul_le_mul_right hlo_q hqSt, le_of_mul_le_mul_right hhi_q hqSt⟩

section Nonempty

variable [Nonempty κ]

/-- Attainment of `precondSchurMinEig hSt hS` as an eigenvalue of `S_tilde⁻¹ * S`. -/
theorem isPrecondSchurEigenvalue_precondSchurMinEig {S_tilde S : Matrix κ κ ℝ}
    (hSt : S_tilde.PosDef) (hS : S.IsSymm) :
    IsPrecondSchurEigenvalue S_tilde S (precondSchurMinEig hSt hS) := by
  rw [isPrecondSchurEigenvalue_iff_symmConj hSt, precondSchurMinEig_def]
  obtain ⟨z, hz1, heig⟩ :=
    (hSt.isSymm_invSqrt_mul_mul_invSqrt hS).exists_unit_eigenvector_minEigenvalue
  exact ⟨z, fun h0 ↦ by simp [h0] at hz1, heig⟩

/-- Attainment of `precondSchurMaxEig hSt hS` as an eigenvalue of `S_tilde⁻¹ * S`. -/
theorem isPrecondSchurEigenvalue_precondSchurMaxEig {S_tilde S : Matrix κ κ ℝ}
    (hSt : S_tilde.PosDef) (hS : S.IsSymm) :
    IsPrecondSchurEigenvalue S_tilde S (precondSchurMaxEig hSt hS) := by
  rw [isPrecondSchurEigenvalue_iff_symmConj hSt, precondSchurMaxEig_def]
  obtain ⟨z, hz1, heig⟩ :=
    (hSt.isSymm_invSqrt_mul_mul_invSqrt hS).exists_unit_eigenvector_maxEigenvalue
  exact ⟨z, fun h0 ↦ by simp [h0] at hz1, heig⟩

/-- On a nonempty finite pressure index type `κ`, `S_tilde⁻¹ * S` admits at least one real
eigenvalue whenever `S_tilde` is positive definite and `S` is symmetric. -/
theorem exists_isPrecondSchurEigenvalue {S_tilde S : Matrix κ κ ℝ}
    (hSt : S_tilde.PosDef) (hS : S.IsSymm) :
    ∃ lam : ℝ, IsPrecondSchurEigenvalue S_tilde S lam :=
  ⟨precondSchurMinEig hSt hS, isPrecondSchurEigenvalue_precondSchurMinEig hSt hS⟩

/-- Ordering `precondSchurMinEig hSt hS ≤ precondSchurMaxEig hSt hS` on a nonempty index type. -/
theorem precondSchurMinEig_le_precondSchurMaxEig {S_tilde S : Matrix κ κ ℝ}
    (hSt : S_tilde.PosDef) (hS : S.IsSymm) :
    precondSchurMinEig hSt hS ≤ precondSchurMaxEig hSt hS := by
  rw [precondSchurMinEig_def, precondSchurMaxEig_def]
  exact (hSt.isSymm_invSqrt_mul_mul_invSqrt hS).minEigenvalue_le_maxEigenvalue

/-- **Master Rayleigh-to-eigenvalue and spectral condition-ratio enclosure**: if `S_tilde` is
symmetric positive definite, `S` is symmetric on a nonempty finite index type `κ`, `0 < α`,
`α * (q ⬝ᵥ (S_tilde *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q)`, and `q ⬝ᵥ (S *ᵥ q) ≤ β * (q ⬝ᵥ (S_tilde *ᵥ q))`
for all `q : κ → ℝ`, then:
1. every eigenvalue `lam` of `S_tilde⁻¹ * S` satisfies `α ≤ lam ∧ lam ≤ β`;
2. `α ≤ precondSchurMinEig hSt hS` and `precondSchurMaxEig hSt hS ≤ β`;
3. `0 < precondSchurMinEig hSt hS` and
   `precondSchurMaxEig hSt hS / precondSchurMinEig hSt hS ≤ β / α`. -/
theorem precondSchur_eigenvalue_bounds_of_quadForm {S_tilde S : Matrix κ κ ℝ}
    (hSt : S_tilde.PosDef) (hS : S.IsSymm) {α β : ℝ} (hα : 0 < α)
    (hlo : ∀ q : κ → ℝ, α * (q ⬝ᵥ (S_tilde *ᵥ q)) ≤ q ⬝ᵥ (S *ᵥ q))
    (hhi : ∀ q : κ → ℝ, q ⬝ᵥ (S *ᵥ q) ≤ β * (q ⬝ᵥ (S_tilde *ᵥ q))) :
    (∀ lam : ℝ, IsPrecondSchurEigenvalue S_tilde S lam → α ≤ lam ∧ lam ≤ β) ∧
      α ≤ precondSchurMinEig hSt hS ∧
      precondSchurMaxEig hSt hS ≤ β ∧
      0 < precondSchurMinEig hSt hS ∧
      precondSchurMaxEig hSt hS / precondSchurMinEig hSt hS ≤ β / α := by
  have hall : ∀ lam : ℝ, IsPrecondSchurEigenvalue S_tilde S lam → α ≤ lam ∧ lam ≤ β :=
    fun _ hlam ↦ isPrecondSchurEigenvalue_bounds_of_quadForm hSt hlo hhi hlam
  have hmin : α ≤ precondSchurMinEig hSt hS :=
    (hall _ (isPrecondSchurEigenvalue_precondSchurMinEig hSt hS)).1
  have hmax : precondSchurMaxEig hSt hS ≤ β :=
    (hall _ (isPrecondSchurEigenvalue_precondSchurMaxEig hSt hS)).2
  have hmin_pos : 0 < precondSchurMinEig hSt hS := lt_of_lt_of_le hα hmin
  have hβ_nonneg : 0 ≤ β :=
    (hmin_pos.le.trans (precondSchurMinEig_le_precondSchurMaxEig hSt hS)).trans hmax
  exact ⟨hall, hmin, hmax, hmin_pos, div_le_div₀ hβ_nonneg hmax hα hmin⟩

end Nonempty

end PrecondSchurEigenvalues

/-! ### 4. Qin–Malkus Variational Generalized Saddle-Point Inf–Sup Eigenproblem -/

section QinMalkusEigenproblem

/-- Sign invariance of `Matrix.algInfSup` in the constraint matrix `C`: negating `C` sends `v` to
`-v` on `{v : ι → ℝ // v ≠ 0}` and leaves the discrete inf–sup constant unchanged. -/
@[simp]
theorem algInfSup_neg_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix κ ι ℝ) (T : Matrix ι ι ℝ) (W : Matrix κ κ ℝ) :
    Matrix.algInfSup (-C) T W = Matrix.algInfSup C T W := by
  rw [Matrix.algInfSup_def, Matrix.algInfSup_def]
  refine congrArg sInf
    (congrArg Set.range (funext fun μ ↦ congrArg sSup (Set.ext fun r ↦ ⟨?_, ?_⟩)))
  · rintro ⟨⟨v, hv⟩, rfl⟩
    refine ⟨⟨-v, neg_ne_zero.mpr hv⟩, ?_⟩
    simp only [Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg,
      neg_dotProduct, neg_neg]
  · rintro ⟨⟨v, hv⟩, rfl⟩
    refine ⟨⟨-v, neg_ne_zero.mpr hv⟩, ?_⟩
    simp only [Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg,
      neg_dotProduct, neg_neg]

section VariationalSpaces

variable {V Q : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Q] [Module ℝ Q]

/-- `(u, p)` is a generalized eigenpair with eigenvalue `lam` for the Qin–Malkus variational
saddle-point inf–sup eigenproblem if `(u, p) ≠ (0, 0)` and
`innerV u v + b v p + b u q = -lam * innerQ p q` for all `(v, q) ∈ V × Q`. -/
def IsVariationalInfSupEigenpair
    (innerV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (innerQ : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
    (lam : ℝ) (u : V) (p : Q) : Prop :=
  (u ≠ 0 ∨ p ≠ 0) ∧ ∀ (v : V) (q : Q), innerV u v + b v p + b u q = -lam * innerQ p q

/-- Definitional unfolding of `Papers.«arxiv-2307.14688».IsVariationalInfSupEigenpair`. -/
theorem isVariationalInfSupEigenpair_def
    (innerV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (innerQ : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
    (lam : ℝ) (u : V) (p : Q) :
    IsVariationalInfSupEigenpair innerV innerQ b lam u p =
      ((u ≠ 0 ∨ p ≠ 0) ∧
        ∀ (v : V) (q : Q), innerV u v + b v p + b u q = -lam * innerQ p q) := by rfl

@[simp, grind =]
theorem isVariationalInfSupEigenpair_iff
    {innerV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {innerQ : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ}
    {lam : ℝ} {u : V} {p : Q} :
    IsVariationalInfSupEigenpair innerV innerQ b lam u p ↔
      (u ≠ 0 ∨ p ≠ 0) ∧ ∀ (v : V) (q : Q), innerV u v + b v p + b u q = -lam * innerQ p q := by
  rfl

/-- Positive definiteness of `Matrix.galerkinStiffness a Φ` for any linearly independent finite
family `Φ : ι → V` and any symmetric, strictly positive bilinear form `a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ`. -/
theorem posDef_galerkinStiffness_of_pos {ι : Type*} [Finite ι] {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    {Φ : ι → V} (hli : LinearIndependent ℝ Φ)
    (hsym : ∀ u v : V, a u v = a v u)
    (hpos : ∀ v : V, v ≠ 0 → 0 < a v v) :
    (Matrix.galerkinStiffness a Φ).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_galerkinStiffness Φ hsym)) fun c hc ↦ ?_
  rw [star_trivial, Matrix.dotProduct_mulVec_galerkinStiffness]
  refine hpos _ fun hsum ↦ hc ?_
  ext i
  exact Fintype.linearIndependent_iff.mp hli c hsum i

/-- Positive definiteness of `Matrix.galerkinStiffness a φ` for a finite basis
`φ : Module.Basis ι ℝ V` and a symmetric, strictly positive bilinear form `a`. -/
theorem posDef_galerkinStiffness_basis {ι : Type*} [Finite ι] {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (φ : Module.Basis ι ℝ V)
    (hsym : ∀ u v : V, a u v = a v u)
    (hpos : ∀ v : V, v ≠ 0 → 0 < a v v) :
    (Matrix.galerkinStiffness a φ).PosDef :=
  posDef_galerkinStiffness_of_pos φ.linearIndependent hsym hpos

private lemma variational_eq_iff_block_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (innerV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (innerQ : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
    (φ : Module.Basis ι ℝ V) (ψ : Module.Basis κ ℝ Q) (lam : ℝ) (u : V) (p : Q) :
    (∀ (v : V) (q : Q), innerV u v + b v p + b u q = -lam * innerQ p q) ↔
      Matrix.galerkinStiffness innerV φ *ᵥ ⇑(φ.repr u) +
          (Matrix.of fun i j ↦ b (φ j) (ψ i))ᵀ *ᵥ ⇑(ψ.repr p) = 0 ∧
        (Matrix.of fun i j ↦ b (φ j) (ψ i)) *ᵥ ⇑(φ.repr u) =
          -(lam • (Matrix.galerkinStiffness innerQ ψ *ᵥ ⇑(ψ.repr p))) := by
  set A_V := Matrix.galerkinStiffness innerV φ
  set M_Q := Matrix.galerkinStiffness innerQ ψ
  set B_b : Matrix κ ι ℝ := Matrix.of fun i j ↦ b (φ j) (ψ i)
  have hB_T : ∀ i : ι, (B_bᵀ *ᵥ ⇑(ψ.repr p)) i = b (φ i) p := fun i ↦ by
    calc (B_bᵀ *ᵥ ⇑(ψ.repr p)) i
        = ∑ k, B_b k i * ψ.repr p k := by simp [Matrix.mulVec, dotProduct]
      _ = b (φ i) (∑ k, ψ.repr p k • ψ k) := by
          simp only [B_b, Matrix.of_apply, map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = b (φ i) p := by rw [ψ.sum_repr]
  have hB_u : ∀ k : κ, (B_b *ᵥ ⇑(φ.repr u)) k = b u (ψ k) := fun k ↦ by
    calc (B_b *ᵥ ⇑(φ.repr u)) k
        = ∑ j, B_b k j * φ.repr u j := by simp [Matrix.mulVec, dotProduct]
      _ = b (∑ j, φ.repr u j • φ j) (ψ k) := by
          simp only [B_b, Matrix.of_apply, map_sum, map_smul, LinearMap.sum_apply,
            LinearMap.smul_apply, smul_eq_mul, mul_comm]
      _ = b u (ψ k) := by rw [φ.sum_repr]
  have hA_u : ∀ i : ι, (A_V *ᵥ ⇑(φ.repr u)) i = innerV u (φ i) := fun i ↦ by
    rw [Matrix.mulVec_galerkinStiffness_apply, φ.sum_repr]
  have hM_p : ∀ k : κ, (M_Q *ᵥ ⇑(ψ.repr p)) k = innerQ p (ψ k) := fun k ↦ by
    rw [Matrix.mulVec_galerkinStiffness_apply, ψ.sum_repr]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      have hi := h (φ i) 0
      simp only [map_zero, mul_zero, add_zero] at hi
      simpa only [Pi.add_apply, Pi.zero_apply, hA_u i, hB_T i] using hi
    · ext k
      have hk := h 0 (ψ k)
      simp only [map_zero, LinearMap.zero_apply, zero_add] at hk
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hB_u k, hM_p k]
      linarith
  · rintro ⟨hv_eq, hq_eq⟩ v q
    have hv_i : ∀ i : ι, innerV u (φ i) + b (φ i) p = 0 := fun i ↦ by
      have hi := congrFun hv_eq i
      simpa only [Pi.add_apply, Pi.zero_apply, hA_u i, hB_T i] using hi
    have hq_k : ∀ k : κ, b u (ψ k) = -lam * innerQ p (ψ k) := fun k ↦ by
      have hk := congrFun hq_eq k
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hB_u k, hM_p k] at hk
      linarith
    have hv_all : innerV u v + b v p = 0 := by
      conv_lhs => rw [← φ.sum_repr v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        ← Finset.sum_add_distrib, ← mul_add, hv_i, mul_zero, Finset.sum_const_zero]
    have hq_all : b u q = -lam * innerQ p q := by
      conv_lhs => rw [← ψ.sum_repr q]
      conv_rhs => rw [← ψ.sum_repr q]
      simp only [map_sum, map_smul, smul_eq_mul, hq_k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith

section GalerkinReduction

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- **Coordinate characterization of `IsVariationalInfSupEigenpair`**: on finite bases `φ` of `V`
and `ψ` of `Q` with symmetric positive-definite `innerV`, `(u, p)` is a variational inf–sup
eigenpair with eigenvalue `lam` if and only if `p ≠ 0`,
`⇑(φ.repr u) = -(A_V⁻¹ *ᵥ (B_bᵀ *ᵥ ⇑(ψ.repr p)))`, and
`schurMatrix A_V B_b *ᵥ ⇑(ψ.repr p) = lam • (M_Q *ᵥ ⇑(ψ.repr p))`. -/
theorem isVariationalInfSupEigenpair_iff_coords
    {innerV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (innerQ : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
    (φ : Module.Basis ι ℝ V) (ψ : Module.Basis κ ℝ Q)
    (hV_symm : ∀ u v : V, innerV u v = innerV v u)
    (hV_pos : ∀ v : V, v ≠ 0 → 0 < innerV v v)
    (lam : ℝ) (u : V) (p : Q) :
    let A_V := Matrix.galerkinStiffness innerV φ
    let M_Q := Matrix.galerkinStiffness innerQ ψ
    let B_b : Matrix κ ι ℝ := Matrix.of fun i j ↦ b (φ j) (ψ i)
    IsVariationalInfSupEigenpair innerV innerQ b lam u p ↔
      p ≠ 0 ∧ ⇑(φ.repr u) = -(A_V⁻¹ *ᵥ (B_bᵀ *ᵥ ⇑(ψ.repr p))) ∧
        schurMatrix A_V B_b *ᵥ ⇑(ψ.repr p) = lam • (M_Q *ᵥ ⇑(ψ.repr p)) := by
  intro A_V M_Q B_b
  have hAV : A_V.PosDef := posDef_galerkinStiffness_basis φ hV_symm hV_pos
  have hAV_det : IsUnit A_V.det := A_V.isUnit_iff_isUnit_det.mp hAV.isUnit
  have hAV_inv_mul : A_V⁻¹ * A_V = 1 := Matrix.nonsing_inv_mul A_V hAV_det
  have hAV_mul_inv : A_V * A_V⁻¹ = 1 := Matrix.mul_nonsing_inv A_V hAV_det
  rw [isVariationalInfSupEigenpair_iff,
    variational_eq_iff_block_mulVec innerV innerQ b φ ψ lam u p]
  constructor
  · rintro ⟨hne, hv_eq, hq_eq⟩
    have hu_eq : ⇑(φ.repr u) = -(A_V⁻¹ *ᵥ (B_bᵀ *ᵥ ⇑(ψ.repr p))) := by
      have h1 : A_V *ᵥ ⇑(φ.repr u) = -(B_bᵀ *ᵥ ⇑(ψ.repr p)) := eq_neg_of_add_eq_zero_left hv_eq
      have h2 := congrArg (A_V⁻¹ *ᵥ ·) h1
      rwa [Matrix.mulVec_mulVec, hAV_inv_mul, Matrix.one_mulVec, Matrix.mulVec_neg] at h2
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hrepr_p : ⇑(ψ.repr p) = 0 := by simp [hp0]
      have hrepr_u : φ.repr u = 0 := by
        ext i
        have hi := congrFun hu_eq i
        rw [hrepr_p, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero] at hi
        simpa using hi
      have hu0 : u = 0 := φ.repr.injective (by simpa only [map_zero] using hrepr_u)
      rcases hne with hu | hp
      · exact hu hu0
      · exact hp hp0
    have hschur : schurMatrix A_V B_b *ᵥ ⇑(ψ.repr p) = lam • (M_Q *ᵥ ⇑(ψ.repr p)) := by
      rw [hu_eq, Matrix.mulVec_neg, neg_inj] at hq_eq
      simpa only [schurMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hq_eq
    exact ⟨hp_ne, hu_eq, hschur⟩
  · rintro ⟨hp_ne, hu_eq, hschur⟩
    refine ⟨Or.inr hp_ne, ?_, ?_⟩
    · rw [hu_eq, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hAV_mul_inv, Matrix.one_mulVec,
        neg_add_cancel]
    · rw [hu_eq, Matrix.mulVec_neg, neg_inj]
      simpa only [schurMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hschur

variable [DecidableEq κ]

/-- **Equivalence between the Qin–Malkus variational eigenproblem and `IsPrecondSchurEigenvalue`**:
on finite bases `φ` of `V` and `ψ` of `Q` with symmetric positive-definite forms `innerV` and
`innerQ`, `lam` admits a variational inf–sup eigenpair `(u, p)` if and only if
`IsPrecondSchurEigenvalue M_Q (schurMatrix A_V B_b) lam`. -/
theorem exists_isVariationalInfSupEigenpair_iff
    {innerV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {innerQ : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ} (b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ)
    (φ : Module.Basis ι ℝ V) (ψ : Module.Basis κ ℝ Q)
    (hV_symm : ∀ u v : V, innerV u v = innerV v u)
    (hV_pos : ∀ v : V, v ≠ 0 → 0 < innerV v v)
    (hQ_symm : ∀ p q : Q, innerQ p q = innerQ q p)
    (hQ_pos : ∀ q : Q, q ≠ 0 → 0 < innerQ q q)
    (lam : ℝ) :
    let A_V := Matrix.galerkinStiffness innerV φ
    let M_Q := Matrix.galerkinStiffness innerQ ψ
    let B_b : Matrix κ ι ℝ := Matrix.of fun i j ↦ b (φ j) (ψ i)
    (∃ (u : V) (p : Q), IsVariationalInfSupEigenpair innerV innerQ b lam u p) ↔
      IsPrecondSchurEigenvalue M_Q (schurMatrix A_V B_b) lam := by
  intro A_V M_Q B_b
  have hMQ : M_Q.PosDef := posDef_galerkinStiffness_basis ψ hQ_symm hQ_pos
  rw [isPrecondSchurEigenvalue_iff_genEigen hMQ]
  constructor
  · rintro ⟨u, p, hpair⟩
    obtain ⟨hp_ne, _, hschur⟩ :=
      (isVariationalInfSupEigenpair_iff_coords innerQ b φ ψ hV_symm hV_pos lam u p).mp hpair
    refine ⟨⇑(ψ.repr p), fun h0 ↦ hp_ne ?_, hschur⟩
    have h0' : ψ.repr p = 0 := by ext k; simpa using congrFun h0 k
    exact ψ.repr.injective (by simpa only [map_zero] using h0')
  · rintro ⟨x, hx_ne, hschur⟩
    let p : Q := ψ.equivFun.symm x
    let u : V := φ.equivFun.symm (-(A_V⁻¹ *ᵥ (B_bᵀ *ᵥ x)))
    have hp_repr : ⇑(ψ.repr p) = x := ψ.equivFun.apply_symm_apply x
    have hu_repr : ⇑(φ.repr u) = -(A_V⁻¹ *ᵥ (B_bᵀ *ᵥ ⇑(ψ.repr p))) := by
      rw [hp_repr]
      exact φ.equivFun.apply_symm_apply _
    have hp_ne : p ≠ 0 := fun hp0 ↦ hx_ne (by simpa [hp0] using hp_repr.symm)
    refine ⟨u, p,
      (isVariationalInfSupEigenpair_iff_coords innerQ b φ ψ hV_symm hV_pos lam u p).mpr
        ⟨hp_ne, hu_repr, ?_⟩⟩
    rwa [hp_repr]

/-- **Attainment and positivity of the least Qin–Malkus variational eigenvalue**: when `κ` is
nonempty and `B_b` has full row rank, `precondSchurMinEig` is the strictly positive least element of
`{lam : ℝ | ∃ u p, IsVariationalInfSupEigenpair innerV innerQ b lam u p}`. -/
theorem isLeast_variationalInfSupEigenvalue [Nonempty κ]
    {innerV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {innerQ : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ}
    (φ : Module.Basis ι ℝ V) (ψ : Module.Basis κ ℝ Q)
    (hV_symm : ∀ u v : V, innerV u v = innerV v u)
    (hV_pos : ∀ v : V, v ≠ 0 → 0 < innerV v v)
    (hQ_symm : ∀ p q : Q, innerQ p q = innerQ q p)
    (hQ_pos : ∀ q : Q, q ≠ 0 → 0 < innerQ q q)
    (hB : (Matrix.of fun i j ↦ b (φ j) (ψ i)).HasFullRowRank) :
    let B_b : Matrix κ ι ℝ := Matrix.of fun i j ↦ b (φ j) (ψ i)
    let hAV := posDef_galerkinStiffness_basis φ hV_symm hV_pos
    let hMQ := posDef_galerkinStiffness_basis ψ hQ_symm hQ_pos
    let hS := isSymm_schurMatrix hAV.isHermitian.isSymm B_b
    IsLeast {lam : ℝ | ∃ (u : V) (p : Q), IsVariationalInfSupEigenpair innerV innerQ b lam u p}
        (precondSchurMinEig hMQ hS) ∧
      0 < precondSchurMinEig hMQ hS := by
  intro B_b hAV hMQ hS
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (exists_isVariationalInfSupEigenpair_iff b φ ψ hV_symm hV_pos hQ_symm hQ_pos _).mpr
      (isPrecondSchurEigenvalue_precondSchurMinEig hMQ hS)
  · intro lam hlam
    have hpre :=
      (exists_isVariationalInfSupEigenpair_iff b φ ψ hV_symm hV_pos hQ_symm hQ_pos lam).mp hlam
    exact (precondSchurMinEig_le_and_le_precondSchurMaxEig hMQ hS hpre).1
  · have hsq :
        (Matrix.algInfSup B_b (Matrix.galerkinStiffness innerV φ)
            (Matrix.galerkinStiffness innerQ ψ)) ^ 2 =
          precondSchurMinEig hMQ hS := by
      rw [Matrix.algInfSup_sq_eq_minEigenvalue hB hAV hMQ, precondSchurMinEig_def]
      simp only [schurMatrix_def]
    rw [← hsq]
    exact sq_pos_of_pos (Matrix.algInfSup_pos hB hAV hMQ)

/-- **Qin–Malkus square-root identity**: when `κ` is nonempty and `B_b` has full row rank, the
square root of the least variational inf–sup eigenvalue equals the discrete Babuška–Brezzi inf–sup
constant `Matrix.algInfSup B_b A_V M_Q` (and equally `Matrix.algInfSup (-B_b) A_V M_Q`). -/
theorem sqrt_precondSchurMinEig_eq_algInfSup [Nonempty κ]
    {innerV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {innerQ : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ}
    (φ : Module.Basis ι ℝ V) (ψ : Module.Basis κ ℝ Q)
    (hV_symm : ∀ u v : V, innerV u v = innerV v u)
    (hV_pos : ∀ v : V, v ≠ 0 → 0 < innerV v v)
    (hQ_symm : ∀ p q : Q, innerQ p q = innerQ q p)
    (hQ_pos : ∀ q : Q, q ≠ 0 → 0 < innerQ q q)
    (hB : (Matrix.of fun i j ↦ b (φ j) (ψ i)).HasFullRowRank) :
    let A_V := Matrix.galerkinStiffness innerV φ
    let M_Q := Matrix.galerkinStiffness innerQ ψ
    let B_b : Matrix κ ι ℝ := Matrix.of fun i j ↦ b (φ j) (ψ i)
    let hAV := posDef_galerkinStiffness_basis φ hV_symm hV_pos
    let hMQ := posDef_galerkinStiffness_basis ψ hQ_symm hQ_pos
    let hS := isSymm_schurMatrix hAV.isHermitian.isSymm B_b
    Real.sqrt (precondSchurMinEig hMQ hS) = Matrix.algInfSup B_b A_V M_Q := by
  intro A_V M_Q B_b hAV hMQ hS
  have hsq : (Matrix.algInfSup B_b A_V M_Q) ^ 2 = precondSchurMinEig hMQ hS := by
    rw [Matrix.algInfSup_sq_eq_minEigenvalue hB hAV hMQ, precondSchurMinEig_def]
    simp only [schurMatrix_def]
  rw [← hsq, Real.sqrt_sq (Matrix.algInfSup_pos hB hAV hMQ).le]

end GalerkinReduction

end VariationalSpaces

end QinMalkusEigenproblem

/-! ### 5. Galerkin Eigenvalue-Bound Bridges and Non-Vacuity Witness -/

section GalerkinEigenvalueBridges

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Combined anti-monotonicity and Babuška–Brezzi quadratic-form lower bound for `schurMatrix`:
if `B` has full row rank, `A`, `T`, `W` are positive definite on a nonempty `κ`, `0 < γ`, and
`v ⬝ᵥ (A *ᵥ v) ≤ γ * (v ⬝ᵥ (T *ᵥ v))` for all `v : ι → ℝ`, then
`((Matrix.algInfSup B T W) ^ 2 / γ) * (q ⬝ᵥ (W *ᵥ q)) ≤ q ⬝ᵥ (schurMatrix A B *ᵥ q)`. -/
theorem algInfSup_sq_div_mul_dotProduct_le_schurMatrix [Nonempty κ]
    {B : Matrix κ ι ℝ} {A T : Matrix ι ι ℝ} {W : Matrix κ κ ℝ}
    (hB : B.HasFullRowRank) (hA : A.PosDef) (hT : T.PosDef) (hW : W.PosDef)
    {γ : ℝ} (hγ : 0 < γ) (hAT : ∀ v : ι → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ γ * (v ⬝ᵥ (T *ᵥ v)))
    (q : κ → ℝ) :
    ((Matrix.algInfSup B T W) ^ 2 / γ) * (q ⬝ᵥ (W *ᵥ q)) ≤ q ⬝ᵥ (schurMatrix A B *ᵥ q) := by
  have h1 := algInfSup_sq_mul_dotProduct_le_schurMatrix hB hT hW q
  have h2 := one_div_mul_dotProduct_schurMatrix_le (B := B) hA hT hγ hAT q
  calc ((Matrix.algInfSup B T W) ^ 2 / γ) * (q ⬝ᵥ (W *ᵥ q))
      = (1 / γ) * ((Matrix.algInfSup B T W) ^ 2 * (q ⬝ᵥ (W *ᵥ q))) := by ring
    _ ≤ (1 / γ) * (q ⬝ᵥ (schurMatrix T B *ᵥ q)) :=
        mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hγ.le)
    _ ≤ q ⬝ᵥ (schurMatrix A B *ᵥ q) := h2

/-- Galerkin quadratic-form upper bound for `schurMatrix`: if `A = Matrix.galerkinStiffness a φ` is
positive definite on a nonempty finite basis `φ`, `B i j = b (φ j) (ψ i)`, and
`(b v_h q_h) ^ 2 ≤ β * a v_h v_h * m q_h q_h` for all `v_h : V` and `q_h : Q`, then
`q ⬝ᵥ (schurMatrix A B *ᵥ q) ≤ β * (q ⬝ᵥ (Matrix.galerkinStiffness m ψ *ᵥ q))` for all `q`. -/
theorem dotProduct_schurMatrix_galerkin_le_mul_of_bilin {V Q : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Q] [Module ℝ Q] [Nonempty ι]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {m : Q →ₗ[ℝ] Q →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] Q →ₗ[ℝ] ℝ}
    (φ : Module.Basis ι ℝ V) (ψ : Module.Basis κ ℝ Q)
    (hA : (Matrix.galerkinStiffness a φ).PosDef) {β : ℝ}
    (hβ : ∀ (v_h : V) (q_h : Q), (b v_h q_h) ^ 2 ≤ β * a v_h v_h * m q_h q_h)
    (q : κ → ℝ) :
    let A := Matrix.galerkinStiffness a φ
    let B : Matrix κ ι ℝ := Matrix.of fun i j ↦ b (φ j) (ψ i)
    let M := Matrix.galerkinStiffness m ψ
    q ⬝ᵥ (schurMatrix A B *ᵥ q) ≤ β * (q ⬝ᵥ (M *ᵥ q)) := by
  intro A B M
  let q_h : Q := ψ.equivFun.symm q
  have hq_repr : ⇑(ψ.repr q_h) = q := ψ.equivFun.apply_symm_apply q
  have hM_eq : q ⬝ᵥ (M *ᵥ q) = m q_h q_h := by
    rw [← hq_repr, Matrix.dotProduct_mulVec_galerkinStiffness, ψ.sum_repr]
  rw [← hq_repr, dotProduct_schurMatrix_galerkin_eq_sSup a b φ ψ hA q_h, hq_repr, hM_eq]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hv₀_ne : φ i₀ ≠ 0 := φ.ne_zero i₀
  refine csSup_le ⟨_, ⟨⟨φ i₀, hv₀_ne⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨v_h, hv⟩, rfl⟩
  have hv_repr_ne : ⇑(φ.repr v_h) ≠ 0 := fun h0 ↦ hv (by
    have h0' : φ.repr v_h = 0 := by ext i; simpa using congrFun h0 i
    exact φ.repr.injective (by simpa only [map_zero] using h0'))
  have ha_pos : 0 < a v_h v_h := by
    have hpos : 0 < ⇑(φ.repr v_h) ⬝ᵥ (A *ᵥ ⇑(φ.repr v_h)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv_repr_ne
    rwa [Matrix.dotProduct_mulVec_galerkinStiffness, φ.sum_repr] at hpos
  rw [div_le_iff₀ ha_pos]
  linarith [hβ v_h q_h]

end GalerkinEigenvalueBridges

section NonVacuityWitness

/-- Non-degenerate anisotropic witness on `Fin 2 → ℝ` and `Fin 1 → ℝ` jointly instantiating
`saddleBlockMatrix`, `leftBlockPreconditioner`, `schurMatrix`, `IsPrecondSchurEigenvalue`,
`precondSchurMinEig`, `IsVariationalInfSupEigenpair`, and `Matrix.algInfSup`: with
`innerV(u, v) = u₀ v₀ + 4 u₁ v₁`, `innerQ(p, q) = p₀ q₀`, and `b(v, q) = (v₀ + 2 v₁) q₀`,
the Schur complement entry is `2`, the preconditioned eigenvalue is `2`, and the discrete inf–sup
constant is `√2`. -/
theorem exists_schurPreconditioner_qinMalkus_witness :
    ∃ (innerV : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (innerQ : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) →ₗ[ℝ] ℝ)
      (b : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) →ₗ[ℝ] ℝ)
      (φ : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ))
      (ψ : Module.Basis (Fin 1) ℝ (Fin 1 → ℝ)),
      let A_V := Matrix.galerkinStiffness innerV φ
      let M_Q := Matrix.galerkinStiffness innerQ ψ
      let B_b : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun i j ↦ b (φ j) (ψ i)
      IsUnit (saddleBlockMatrix A_V B_b) ∧
      IsUnit (leftBlockPreconditioner A_V B_b M_Q) ∧
      schurMatrix A_V B_b 0 0 = 2 ∧
      IsPrecondSchurEigenvalue M_Q (schurMatrix A_V B_b) 2 ∧
      (∃ u p, IsVariationalInfSupEigenpair innerV innerQ b 2 u p) ∧
      Matrix.algInfSup B_b A_V M_Q = Real.sqrt 2 := by
  let innerV : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ u 0 * v 0 + 4 * (u 1 * v 1))
      (fun u₁ u₂ v ↦ by simp only [Pi.add_apply]; ring)
      (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun u v₁ v₂ ↦ by simp only [Pi.add_apply]; ring)
      (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  let innerQ : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun p q ↦ p 0 * q 0)
      (fun p₁ p₂ q ↦ by simp only [Pi.add_apply]; ring)
      (fun c p q ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun p q₁ q₂ ↦ by simp only [Pi.add_apply]; ring)
      (fun c p q ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  let b : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v q ↦ (v 0 + 2 * v 1) * q 0)
      (fun v₁ v₂ q ↦ by simp only [Pi.add_apply]; ring)
      (fun c v q ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun v q₁ q₂ ↦ by simp only [Pi.add_apply]; ring)
      (fun c v q ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  let φ : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let ψ : Module.Basis (Fin 1) ℝ (Fin 1 → ℝ) := Pi.basisFun ℝ (Fin 1)
  have hV_symm : ∀ u v : Fin 2 → ℝ, innerV u v = innerV v u := fun u v ↦ by
    change u 0 * v 0 + 4 * (u 1 * v 1) = v 0 * u 0 + 4 * (v 1 * u 1); ring
  have hV_pos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < innerV v v := fun v hv ↦ by
    change 0 < v 0 * v 0 + 4 * (v 1 * v 1)
    by_contra hle
    apply hv
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hQ_symm : ∀ p q : Fin 1 → ℝ, innerQ p q = innerQ q p := fun p q ↦ by
    change p 0 * q 0 = q 0 * p 0; ring
  have hQ_pos : ∀ q : Fin 1 → ℝ, q ≠ 0 → 0 < innerQ q q := fun q hq ↦ by
    change 0 < q 0 * q 0
    have hq0 : q 0 ≠ 0 := fun h0 ↦ hq (by ext i; fin_cases i; exact h0)
    exact mul_self_pos.mpr hq0
  set A_V := Matrix.galerkinStiffness innerV φ
  set M_Q := Matrix.galerkinStiffness innerQ ψ
  set B_b : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun i j ↦ b (φ j) (ψ i)
  have hAV : A_V.PosDef := posDef_galerkinStiffness_basis φ hV_symm hV_pos
  have hMQ : M_Q.PosDef := posDef_galerkinStiffness_basis ψ hQ_symm hQ_pos
  have hB : B_b.HasFullRowRank := Matrix.hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦
    ⟨![y 0, 0], by
      ext i; fin_cases i
      simp [B_b, b, φ, ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hAV_eq : A_V = Matrix.diagonal ![1, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A_V, innerV, φ]
  have hMQ_eq : M_Q = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [M_Q, innerQ, ψ]
  have hAV_inv : A_V⁻¹ = Matrix.diagonal ![1, (1 / 4 : ℝ)] := by
    apply Matrix.inv_eq_left_inv
    rw [hAV_eq, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]
  have hB_00 : B_b 0 0 = 1 := by
    simp [B_b, b, φ, ψ]
  have hB_01 : B_b 0 1 = 2 := by
    simp [B_b, b, φ, ψ]
  have hS_entry : schurMatrix A_V B_b 0 0 = 2 := by
    rw [schurMatrix_def, hAV_inv]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hB_00, hB_01]; norm_num
  have hpre : IsPrecondSchurEigenvalue M_Q (schurMatrix A_V B_b) 2 := by
    rw [isPrecondSchurEigenvalue_iff_genEigen hMQ]
    refine ⟨![1], fun h0 ↦ by have := congrFun h0 0; norm_num at this, ?_⟩
    ext i; fin_cases i
    simp [Matrix.mulVec, dotProduct, hS_entry, hMQ_eq]
  have hS_symm := isSymm_schurMatrix hAV.isHermitian.isSymm B_b
  have hquad : ∀ q : Fin 1 → ℝ,
      q ⬝ᵥ (schurMatrix A_V B_b *ᵥ q) = 2 * (q ⬝ᵥ (M_Q *ᵥ q)) := fun q ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hS_entry, hMQ_eq, Matrix.one_apply_eq]
    ring
  have hmin_eq : precondSchurMinEig hMQ hS_symm = 2 := by
    have henc := precondSchur_eigenvalue_bounds_of_quadForm hMQ hS_symm (α := 2) (β := 2) two_pos
      (fun q ↦ (hquad q).ge) (fun q ↦ (hquad q).le)
    exact le_antisymm ((precondSchurMinEig_le_precondSchurMaxEig hMQ hS_symm).trans henc.2.2.1)
      henc.2.1
  have halg : Matrix.algInfSup B_b A_V M_Q = Real.sqrt 2 := by
    rw [← sqrt_precondSchurMinEig_eq_algInfSup φ ψ hV_symm hV_pos hQ_symm hQ_pos hB, hmin_eq]
  exact ⟨innerV, innerQ, b, φ, ψ, (isUnit_saddleBlockMatrix_iff hAV).mpr hB,
    isUnit_leftBlockPreconditioner_iff.mpr ⟨hAV.isUnit, hMQ.isUnit⟩, hS_entry, hpre,
    (exists_isVariationalInfSupEigenpair_iff b φ ψ hV_symm hV_pos hQ_symm hQ_pos 2).mpr hpre,
    halg⟩

end NonVacuityWitness

end Papers.arxiv_2307_14688
