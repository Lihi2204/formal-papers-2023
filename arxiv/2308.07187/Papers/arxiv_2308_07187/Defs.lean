module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, Quoc Tung Le, Hoang Ta, "On
   the Asymptotic Nonnegative Rank of Matrices and its Applications in Information Theory",
   arXiv:2308.07187 (v3), https://arxiv.org/abs/2308.07187v3. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.InducedMatchingNumber
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Lattice.Nat

/-!
# Foundations for Asymptotic Nonnegative Rank and Matrix Congruence

This module introduces the core definitions and structural API for the formalization of
Chee–Le–Ta (`arXiv:2308.07187v3`):

1. **Nonnegative matrices and operations**: `NonnegMatrix`, `toNonnegMatrix`, `zeroMat`, `idMat`,
   block direct sum (`directSumMat`, `NonnegMatrix.directSum`, `⊕ₘ`), Kronecker product
   (`kronMat`, `NonnegMatrix.kron`, `⊗ₘ`), and iterated Kronecker powers (`NonnegMatrix.kronPow`).
2. **Positive invertible matrices and equivalences**: the subgroup `glPlus` of invertible matrices
   with nonnegative entries and nonnegative inverses, congruence `MatrixCong` and
   `NonnegMatrixCong`, and stable congruence `NonnegMatrixEquiv`.
3. **Restriction preorder, nonnegative rank, subrank, and asymptotic limits**: `nonnegMatrixLe`
   (`≤₊`), `nonnegRank`, `nonnegSubrank`, `asympNonnegRank`, and `asympNonnegSubrank`, together
   with Fekete submultiplicativity for `nonnegRank`.
4. **Support and bipartite induced matching number**: `matrixSupport`, `supportGraph`,
   `IsMatrixInducedMatching`, and `matrixInducedMatchingNumber`, together with the equivalence
   between matrix induced matchings and graph induced matchings in `supportGraph`.

## Main declarations

- `NonnegMatrix`, `toNonnegMatrix`, `zeroMat`, `idMat`, `directSumMat`, `NonnegMatrix.directSum`,
  `kronMat`, `NonnegMatrix.kron`, `NonnegMatrix.kronPow`.
- `glPlus`, `MatrixCong`, `NonnegMatrixCong`, `NonnegMatrixEquiv`.
- `nonnegMatrixLe`, `nonnegRank`, `nonnegSubrank`, `asympNonnegRank`, `asympNonnegSubrank`.
- `matrixSupport`, `supportGraph`, `IsMatrixInducedMatching`, `matrixInducedMatchingNumber`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.07187v3`):
- Subsection `\label{subsec:nation}` and `\label{eq:define_asymptotic_nrank}`: `NonnegMatrix`,
  `directSumMat`, `kronMat`, `glPlus`, `matrixSupport`, `nonnegRank`, `asympNonnegRank`.
- Section `\label{sec3:spectrum_nonnegative_matrices}`: `MatrixCong`, `NonnegMatrixCong`,
  `NonnegMatrixEquiv`, `nonnegMatrixLe`, `nonnegSubrank`, `asympNonnegSubrank`,
  `supportGraph`, `IsMatrixInducedMatching`, `matrixInducedMatchingNumber`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped Kronecker Topology

namespace Papers.arxiv_2308_07187

/-! ### 1. Nonnegative Matrices, Direct Sum, and Kronecker Product -/

section MatrixOps

private lemma reindex_mul {l m n l' m' n' : Type*} [Fintype m] [Fintype m']
    (el : l ≃ l') (em : m ≃ m') (en : n ≃ n') (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    Matrix.reindex el em A * Matrix.reindex em en B = Matrix.reindex el en (A * B) :=
  Matrix.reindexLinearEquiv_mul ℝ ℝ el em en A B

private lemma reindex_one {m m' : Type*} [DecidableEq m] [DecidableEq m'] (e : m ≃ m') :
    Matrix.reindex e e (1 : Matrix m m ℝ) = 1 :=
  Matrix.reindexLinearEquiv_one ℝ ℝ e

private lemma reindex_finCongr_rfl {m n : ℕ} (hm : m = m) (hn : n = n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.reindex (finCongr hm) (finCongr hn) A = A := by
  ext i j; simp [Matrix.reindex_apply]

/-- Reindexing preserves entrywise nonnegativity. -/
theorem isEntrywiseNonneg_reindex_iff {m n m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    {A : Matrix m n ℝ} :
    (Matrix.reindex e₁ e₂ A).IsEntrywiseNonneg ↔ A.IsEntrywiseNonneg :=
  ⟨fun h i j ↦ by simpa [Matrix.reindex_apply] using h (e₁ i) (e₂ j),
    fun h i j ↦ by simpa [Matrix.reindex_apply] using h (e₁.symm i) (e₂.symm j)⟩

/-- A finite-dimensional real matrix with entrywise nonnegative entries. -/
@[ext]
structure NonnegMatrix where
  /-- Number of rows of the matrix. -/
  rows : ℕ
  /-- Number of columns of the matrix. -/
  cols : ℕ
  /-- Underlying `rows × cols` real matrix. -/
  val : Matrix (Fin rows) (Fin cols) ℝ
  /-- Proof that every entry of `val` is nonnegative. -/
  nonneg : val.IsEntrywiseNonneg

/-- Extensionality for `NonnegMatrix` from dimension equalities and reindexed equality. -/
theorem NonnegMatrix.ext_val {A B : NonnegMatrix} (hr : A.rows = B.rows) (hc : A.cols = B.cols)
    (hv : A.val = Matrix.reindex (finCongr hr.symm) (finCongr hc.symm) B.val) : A = B := by
  rcases A with ⟨r₁, c₁, v₁, h₁⟩; rcases B with ⟨r₂, c₂, v₂, h₂⟩
  dsimp only at hr hc hv; subst hr hc
  rw [reindex_finCongr_rfl] at hv; subst hv; rfl

/-- Package a matrix `A : Matrix (Fin m) (Fin n) ℝ` and its nonnegativity proof as a
`NonnegMatrix`. -/
@[expose] def toNonnegMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.IsEntrywiseNonneg) : NonnegMatrix := ⟨m, n, A, hA⟩

@[simp] theorem toNonnegMatrix_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.IsEntrywiseNonneg) : (toNonnegMatrix A hA).rows = m := rfl
@[simp] theorem toNonnegMatrix_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.IsEntrywiseNonneg) : (toNonnegMatrix A hA).cols = n := rfl
@[simp] theorem toNonnegMatrix_val {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.IsEntrywiseNonneg) : (toNonnegMatrix A hA).val = A := rfl

/-- The `m × n` zero matrix as a `NonnegMatrix`. -/
@[expose] def zeroMat (m n : ℕ) : NonnegMatrix := ⟨m, n, 0, Matrix.isEntrywiseNonneg_zero⟩

@[simp] theorem zeroMat_rows (m n : ℕ) : (zeroMat m n).rows = m := rfl
@[simp] theorem zeroMat_cols (m n : ℕ) : (zeroMat m n).cols = n := rfl
@[simp] theorem zeroMat_val (m n : ℕ) : (zeroMat m n).val = (0 : Matrix (Fin m) (Fin n) ℝ) := rfl

/-- The `n × n` identity matrix as a `NonnegMatrix`. -/
@[expose] def idMat (n : ℕ) : NonnegMatrix := ⟨n, n, 1, Matrix.isEntrywiseNonneg_one⟩

@[simp] theorem idMat_rows (n : ℕ) : (idMat n).rows = n := rfl
@[simp] theorem idMat_cols (n : ℕ) : (idMat n).cols = n := rfl
@[simp] theorem idMat_val (n : ℕ) : (idMat n).val = (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- Block direct sum `A ⊕ B` of two real matrices indexed by `Fin`. -/
def directSumMat {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

theorem directSumMat_def {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) :
    directSumMat A B =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B) := by rfl

theorem directSumMat_apply {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin (m₁ + m₂)) (j : Fin (n₁ + n₂)) :
    directSumMat A B i j =
      Matrix.fromBlocks A 0 0 B (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by rfl

@[simp] theorem directSumMat_castAdd_castAdd {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin m₁) (j : Fin n₁) :
    directSumMat A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = A i j := by
  simp [directSumMat_apply]

@[simp] theorem directSumMat_castAdd_natAdd {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin m₁) (j : Fin n₂) :
    directSumMat A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [directSumMat_apply]

@[simp] theorem directSumMat_natAdd_castAdd {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin m₂) (j : Fin n₁) :
    directSumMat A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [directSumMat_apply]

@[simp] theorem directSumMat_natAdd_natAdd {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin m₂) (j : Fin n₂) :
    directSumMat A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = B i j := by
  simp [directSumMat_apply]

/-- `directSumMat A B` is entrywise nonnegative if and only if both `A` and `B` are. -/
theorem isEntrywiseNonneg_directSumMat_iff {m₁ n₁ m₂ n₂ : ℕ} {A : Matrix (Fin m₁) (Fin n₁) ℝ}
    {B : Matrix (Fin m₂) (Fin n₂) ℝ} :
    (directSumMat A B).IsEntrywiseNonneg ↔ A.IsEntrywiseNonneg ∧ B.IsEntrywiseNonneg := by
  rw [directSumMat_def, isEntrywiseNonneg_reindex_iff]
  refine ⟨fun h ↦ ⟨fun i j ↦ h (.inl i) (.inl j), fun i j ↦ h (.inr i) (.inr j)⟩, ?_⟩
  rintro ⟨hA, hB⟩ (i | i) (j | j)
  · exact hA i j
  · simp
  · simp
  · exact hB i j

/-- Direct sum preserves entrywise nonnegativity. -/
theorem directSumMat_nonneg {m₁ n₁ m₂ n₂ : ℕ} {A : Matrix (Fin m₁) (Fin n₁) ℝ}
    {B : Matrix (Fin m₂) (Fin n₂) ℝ} (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg) :
    (directSumMat A B).IsEntrywiseNonneg :=
  isEntrywiseNonneg_directSumMat_iff.mpr ⟨hA, hB⟩

@[simp] theorem directSumMat_transpose {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) : (directSumMat A B)ᵀ = directSumMat Aᵀ Bᵀ := by
  ext i j; simp only [Matrix.transpose_apply, directSumMat_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

@[simp] theorem directSumMat_one_one (m₁ m₂ : ℕ) :
    directSumMat (1 : Matrix (Fin m₁) (Fin m₁) ℝ) (1 : Matrix (Fin m₂) (Fin m₂) ℝ) = 1 := by
  have hblk : Matrix.fromBlocks (1 : Matrix (Fin m₁) (Fin m₁) ℝ) 0 0
      (1 : Matrix (Fin m₂) (Fin m₂) ℝ) = 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [directSumMat_def, hblk, reindex_one]

/-- Multiplication of compatible block direct sums is the block direct sum of products. -/
theorem directSumMat_mul_directSumMat {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℝ) (B : Matrix (Fin m₂) (Fin k₂) ℝ)
    (C : Matrix (Fin k₁) (Fin n₁) ℝ) (D : Matrix (Fin k₂) (Fin n₂) ℝ) :
    directSumMat A B * directSumMat C D = directSumMat (A * C) (B * D) := by
  rw [directSumMat_def, directSumMat_def, directSumMat_def, reindex_mul,
    Matrix.fromBlocks_multiply]; simp

/-- Block direct sum on `NonnegMatrix`. -/
@[expose] def NonnegMatrix.directSum (A B : NonnegMatrix) : NonnegMatrix :=
  ⟨A.rows + B.rows, A.cols + B.cols, directSumMat A.val B.val,
    directSumMat_nonneg A.nonneg B.nonneg⟩

/-- Scoped direct sum notation `A ⊕ₘ B` on `NonnegMatrix`. -/
scoped infixl:65 " ⊕ₘ " => NonnegMatrix.directSum

@[simp] theorem NonnegMatrix.directSum_rows (A B : NonnegMatrix) :
    (A.directSum B).rows = A.rows + B.rows := rfl
@[simp] theorem NonnegMatrix.directSum_cols (A B : NonnegMatrix) :
    (A.directSum B).cols = A.cols + B.cols := rfl
@[simp] theorem NonnegMatrix.directSum_val (A B : NonnegMatrix) :
    (A.directSum B).val = directSumMat A.val B.val := rfl

/-- Kronecker product `A ⊗ B` of two real matrices indexed by `Fin`, ordered via
`finProdFinEquiv`. -/
def kronMat {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) : Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

theorem kronMat_def {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) :
    kronMat A B = Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) := by rfl

theorem kronMat_apply {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i : Fin (m₁ * m₂)) (j : Fin (n₁ * n₂)) :
    kronMat A B i j =
      A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by rfl

@[simp] theorem kronMat_finProdFinEquiv {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (i₁ : Fin m₁) (i₂ : Fin m₂) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    kronMat A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) = A i₁ j₁ * B i₂ j₂ := by
  simp [kronMat_apply]

/-- Kronecker product preserves entrywise nonnegativity. -/
theorem kronMat_nonneg {m₁ n₁ m₂ n₂ : ℕ} {A : Matrix (Fin m₁) (Fin n₁) ℝ}
    {B : Matrix (Fin m₂) (Fin n₂) ℝ} (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg) :
    (kronMat A B).IsEntrywiseNonneg := by
  rw [kronMat_def, isEntrywiseNonneg_reindex_iff]
  rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; exact mul_nonneg (hA i₁ j₁) (hB i₂ j₂)

@[simp] theorem kronMat_transpose {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) : (kronMat A B)ᵀ = kronMat Aᵀ Bᵀ := by
  ext i j; simp [kronMat_apply]

@[simp] theorem kronMat_one_one (m n : ℕ) :
    kronMat (1 : Matrix (Fin m) (Fin m) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [kronMat_def, Matrix.one_kronecker_one, reindex_one]

/-- Mixed-product property for `kronMat`. -/
theorem kronMat_mul_kronMat {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℝ) (B : Matrix (Fin m₂) (Fin k₂) ℝ)
    (C : Matrix (Fin k₁) (Fin n₁) ℝ) (D : Matrix (Fin k₂) (Fin n₂) ℝ) :
    kronMat A B * kronMat C D = kronMat (A * C) (B * D) := by
  rw [kronMat_def, kronMat_def, kronMat_def, reindex_mul, Matrix.mul_kronecker_mul]

/-- Kronecker product on `NonnegMatrix`. -/
@[expose] def NonnegMatrix.kron (A B : NonnegMatrix) : NonnegMatrix :=
  ⟨A.rows * B.rows, A.cols * B.cols, kronMat A.val B.val, kronMat_nonneg A.nonneg B.nonneg⟩

/-- Scoped Kronecker product notation `A ⊗ₘ B` on `NonnegMatrix`. -/
scoped infixl:70 " ⊗ₘ " => NonnegMatrix.kron

@[simp] theorem NonnegMatrix.kron_rows (A B : NonnegMatrix) : (A.kron B).rows = A.rows * B.rows :=
  rfl
@[simp] theorem NonnegMatrix.kron_cols (A B : NonnegMatrix) : (A.kron B).cols = A.cols * B.cols :=
  rfl
@[simp] theorem NonnegMatrix.kron_val (A B : NonnegMatrix) :
    (A.kron B).val = kronMat A.val B.val := rfl

/-- Iterated Kronecker power `A^{\otimes k}` of a `NonnegMatrix`, with `kronPow A 0 = idMat 1`. -/
@[expose] def NonnegMatrix.kronPow (A : NonnegMatrix) : ℕ → NonnegMatrix
  | 0 => idMat 1
  | k + 1 => (A.kronPow k).kron A

@[simp] theorem NonnegMatrix.kronPow_zero (A : NonnegMatrix) : A.kronPow 0 = idMat 1 := rfl
@[simp] theorem NonnegMatrix.kronPow_succ (A : NonnegMatrix) (k : ℕ) :
    A.kronPow (k + 1) = (A.kronPow k).kron A := rfl
@[simp] theorem NonnegMatrix.kronPow_rows (A : NonnegMatrix) (k : ℕ) :
    (A.kronPow k).rows = A.rows ^ k := by
  induction k with | zero => simp | succ k ih => simp [ih, pow_succ]
@[simp] theorem NonnegMatrix.kronPow_cols (A : NonnegMatrix) (k : ℕ) :
    (A.kronPow k).cols = A.cols ^ k := by
  induction k with | zero => simp | succ k ih => simp [ih, pow_succ]

end MatrixOps

/-! ### 2. The Group `GL^+(n)`, Congruence `≅`, and Equivalence `∼` -/

section CongruenceAndEquiv

/-- Subgroup `GL^+(n)` of `GL (Fin n) ℝ` consisting of matrices whose entries and inverse entries
are all nonnegative. -/
def glPlus (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) where
  carrier := { X | X.1.IsEntrywiseNonneg ∧ (X⁻¹).1.IsEntrywiseNonneg }
  one_mem' := ⟨Matrix.isEntrywiseNonneg_one, by simpa using Matrix.isEntrywiseNonneg_one⟩
  mul_mem' {X Y} hX hY :=
    ⟨hX.1.mul hY.1, by simpa [_root_.mul_inv_rev] using hY.2.mul hX.2⟩
  inv_mem' {X} hX := ⟨hX.2, by simpa using hX.1⟩

@[simp, grind =]
theorem mem_glPlus_iff {n : ℕ} {X : Matrix.GeneralLinearGroup (Fin n) ℝ} :
    X ∈ glPlus n ↔ X.1.IsEntrywiseNonneg ∧ (X⁻¹).1.IsEntrywiseNonneg := Iff.rfl

theorem glPlus_val_nonneg {n : ℕ} (X : glPlus n) : X.1.1.IsEntrywiseNonneg := X.2.1
theorem glPlus_inv_nonneg {n : ℕ} (X : glPlus n) : (X.1⁻¹).1.IsEntrywiseNonneg := X.2.2

private lemma reindex_refl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.reindex (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) A = A := by
  ext i j; simp [Matrix.reindex_apply]

private lemma reindex_one_refl {n : ℕ} (e : Fin n ≃ Fin n) :
    Matrix.reindex e (Equiv.refl (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.reindex (Equiv.refl (Fin n)) e.symm (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply, e.symm_apply_eq]

/-- Permutation matrix in `glPlus n` corresponding to `e : Fin n ≃ Fin n`. -/
def glPlusPerm {n : ℕ} (e : Fin n ≃ Fin n) : glPlus n :=
  ⟨⟨Matrix.reindex e (Equiv.refl (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ),
      Matrix.reindex e.symm (Equiv.refl (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ),
      by rw [reindex_one_refl, reindex_mul, Matrix.mul_one, reindex_one],
      by
        rw [reindex_one_refl e.symm, Equiv.symm_symm, reindex_mul, Matrix.mul_one, reindex_one]⟩,
    ⟨(isEntrywiseNonneg_reindex_iff e (Equiv.refl (Fin n))).mpr Matrix.isEntrywiseNonneg_one,
      (isEntrywiseNonneg_reindex_iff e.symm (Equiv.refl (Fin n))).mpr
        Matrix.isEntrywiseNonneg_one⟩⟩

private lemma glPlusPerm_val {n : ℕ} (e : Fin n ≃ Fin n) :
    (glPlusPerm e).1.1 =
      Matrix.reindex e (Equiv.refl (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

private lemma glPlusPerm_mul_reindex_transpose {m n : ℕ} (e₁ : Fin m ≃ Fin m)
    (e₂ : Fin n ≃ Fin n) (A : Matrix (Fin m) (Fin n) ℝ) :
    (glPlusPerm e₁).1.1 * A * (glPlusPerm e₂).1.1ᵀ = Matrix.reindex e₁ e₂ A := by
  rw [glPlusPerm_val, glPlusPerm_val, Matrix.transpose_reindex, Matrix.transpose_one]
  conv_lhs =>
    arg 1; arg 2
    rw [← reindex_refl A]
  rw [reindex_mul, Matrix.one_mul, reindex_mul, Matrix.mul_one]

/-- Same-size matrix congruence `A ≅ B`: there exist `X ∈ GL^+(m)` and `Y ∈ GL^+(n)` such that
`A = X B Yᵀ`. -/
def MatrixCong {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (X : glPlus m) (Y : glPlus n), A = X.1.1 * B * Y.1.1ᵀ

theorem matrixCong_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    MatrixCong A B = ∃ (X : glPlus m) (Y : glPlus n), A = X.1.1 * B * Y.1.1ᵀ := by rfl

theorem matrixCong_iff {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ} :
    MatrixCong A B ↔ ∃ (X : glPlus m) (Y : glPlus n), A = X.1.1 * B * Y.1.1ᵀ := Iff.rfl

/-- Reflexivity of `MatrixCong`. -/
theorem matrixCong_refl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : MatrixCong A A :=
  ⟨1, 1, by simp⟩

/-- Symmetry of `MatrixCong`. -/
theorem matrixCong_symm {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ} (h : MatrixCong A B) :
    MatrixCong B A := by
  rcases h with ⟨X, Y, rfl⟩
  refine ⟨X⁻¹, Y⁻¹, ?_⟩
  have hX : (X⁻¹ : glPlus m).1.1 * X.1.1 = 1 := X.1.inv_mul
  have hY : Y.1.1ᵀ * (Y⁻¹ : glPlus n).1.1ᵀ = 1 := by
    rw [← Matrix.transpose_mul]
    have hmul : (Y⁻¹ : glPlus n).1.1 * Y.1.1 = 1 := Y.1.inv_mul
    rw [hmul, Matrix.transpose_one]
  calc
    B = (1 : Matrix (Fin m) (Fin m) ℝ) * B * (1 : Matrix (Fin n) (Fin n) ℝ) := by simp
    _ = ((X⁻¹ : glPlus m).1.1 * X.1.1) * B * (Y.1.1ᵀ * (Y⁻¹ : glPlus n).1.1ᵀ) := by
      rw [hX, hY]
    _ = (X⁻¹ : glPlus m).1.1 * (X.1.1 * B * Y.1.1ᵀ) * (Y⁻¹ : glPlus n).1.1ᵀ := by
      simp only [Matrix.mul_assoc]

/-- Transitivity of `MatrixCong`. -/
theorem matrixCong_trans {m n : ℕ} {A B C : Matrix (Fin m) (Fin n) ℝ}
    (hAB : MatrixCong A B) (hBC : MatrixCong B C) : MatrixCong A C := by
  rcases hAB with ⟨X₁, Y₁, rfl⟩; rcases hBC with ⟨X₂, Y₂, rfl⟩
  exact ⟨X₁ * X₂, Y₁ * Y₂, by
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]⟩

/-- `MatrixCong` is an equivalence relation on `Matrix (Fin m) (Fin n) ℝ`. -/
theorem equivalence_matrixCong (m n : ℕ) :
    Equivalence (MatrixCong (m := m) (n := n)) :=
  ⟨matrixCong_refl, fun h ↦ matrixCong_symm h, fun h₁ h₂ ↦ matrixCong_trans h₁ h₂⟩

/-- Permuting rows and columns of a matrix yields a congruent matrix. -/
theorem matrixCong_reindex {m n : ℕ} (e₁ : Fin m ≃ Fin m) (e₂ : Fin n ≃ Fin n)
    (A : Matrix (Fin m) (Fin n) ℝ) : MatrixCong (Matrix.reindex e₁ e₂ A) A :=
  ⟨glPlusPerm e₁, glPlusPerm e₂, (glPlusPerm_mul_reindex_transpose e₁ e₂ A).symm⟩

/-- Heterogeneous congruence `A ≅ B` on `NonnegMatrix`. -/
def NonnegMatrixCong (A B : NonnegMatrix) : Prop :=
  ∃ (hm : A.rows = B.rows) (hn : A.cols = B.cols) (X : glPlus B.rows) (Y : glPlus B.cols),
    A.val = Matrix.reindex (finCongr hm.symm) (finCongr hn.symm) (X.1.1 * B.val * Y.1.1ᵀ)

theorem nonnegMatrixCong_def (A B : NonnegMatrix) :
    NonnegMatrixCong A B =
      (∃ (hm : A.rows = B.rows) (hn : A.cols = B.cols) (X : glPlus B.rows) (Y : glPlus B.cols),
        A.val =
          Matrix.reindex (finCongr hm.symm) (finCongr hn.symm) (X.1.1 * B.val * Y.1.1ᵀ)) := by
  rfl

theorem nonnegMatrixCong_iff {A B : NonnegMatrix} :
    NonnegMatrixCong A B ↔
      ∃ (hm : A.rows = B.rows) (hn : A.cols = B.cols) (X : glPlus B.rows) (Y : glPlus B.cols),
        A.val = Matrix.reindex (finCongr hm.symm) (finCongr hn.symm) (X.1.1 * B.val * Y.1.1ᵀ) :=
  Iff.rfl

theorem nonnegMatrixCong_toNonnegMatrix_iff {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg) :
    NonnegMatrixCong (toNonnegMatrix A hA) (toNonnegMatrix B hB) ↔ MatrixCong A B := by
  rw [nonnegMatrixCong_iff]
  change (∃ (hm : m = m) (hn : n = n) (X : glPlus m) (Y : glPlus n),
      A = Matrix.reindex (finCongr hm.symm) (finCongr hn.symm) (X.1.1 * B * Y.1.1ᵀ)) ↔ _
  constructor
  · rintro ⟨hm, hn, X, Y, h⟩
    rw [reindex_finCongr_rfl] at h
    exact ⟨X, Y, h⟩
  · rintro ⟨X, Y, h⟩
    exact ⟨rfl, rfl, X, Y, by rw [reindex_finCongr_rfl, h]⟩

/-- Reflexivity of `NonnegMatrixCong`. -/
theorem nonnegMatrixCong_refl (A : NonnegMatrix) : NonnegMatrixCong A A :=
  ⟨rfl, rfl, 1, 1, by rw [reindex_finCongr_rfl]; simp⟩

/-- Symmetry of `NonnegMatrixCong`. -/
theorem nonnegMatrixCong_symm {A B : NonnegMatrix} (h : NonnegMatrixCong A B) :
    NonnegMatrixCong B A := by
  rcases A with ⟨m₁, n₁, A, hA⟩; rcases B with ⟨m₂, n₂, B, hB⟩
  rcases h with ⟨hm, hn, X, Y, hval⟩
  dsimp only at hm hn hval; subst hm hn
  rw [reindex_finCongr_rfl] at hval
  rcases matrixCong_symm ⟨X, Y, hval⟩ with ⟨X', Y', hB'⟩
  exact ⟨rfl, rfl, X', Y', by rw [reindex_finCongr_rfl]; exact hB'⟩

/-- Transitivity of `NonnegMatrixCong`. -/
theorem nonnegMatrixCong_trans {A B C : NonnegMatrix}
    (hAB : NonnegMatrixCong A B) (hBC : NonnegMatrixCong B C) : NonnegMatrixCong A C := by
  rcases A with ⟨m₁, n₁, A, hA⟩; rcases B with ⟨m₂, n₂, B, hB⟩
  rcases C with ⟨m₃, n₃, C, hC⟩
  rcases hAB with ⟨hm₁, hn₁, X₁, Y₁, hval₁⟩; rcases hBC with ⟨hm₂, hn₂, X₂, Y₂, hval₂⟩
  dsimp only at hm₁ hn₁ hval₁ hm₂ hn₂ hval₂; subst hm₁ hn₁ hm₂ hn₂
  rw [reindex_finCongr_rfl] at hval₁ hval₂
  rcases matrixCong_trans ⟨X₁, Y₁, hval₁⟩ ⟨X₂, Y₂, hval₂⟩ with ⟨X, Y, hAC⟩
  exact ⟨rfl, rfl, X, Y, by rw [reindex_finCongr_rfl]; exact hAC⟩

/-- `NonnegMatrixCong` is an equivalence relation on `NonnegMatrix`. -/
theorem equivalence_nonnegMatrixCong : Equivalence NonnegMatrixCong :=
  ⟨nonnegMatrixCong_refl, fun h ↦ nonnegMatrixCong_symm h,
    fun h₁ h₂ ↦ nonnegMatrixCong_trans h₁ h₂⟩

/-- Reindexing rows and columns of a `NonnegMatrix` by equivalences yields a congruent
`NonnegMatrix`. -/
theorem nonnegMatrixCong_reindex {m n : ℕ} (A : NonnegMatrix) (e₁ : Fin A.rows ≃ Fin m)
    (e₂ : Fin A.cols ≃ Fin n) :
    NonnegMatrixCong (toNonnegMatrix (Matrix.reindex e₁ e₂ A.val)
      ((isEntrywiseNonneg_reindex_iff e₁ e₂).mpr A.nonneg)) A := by
  have hm : m = A.rows := by simpa using Fintype.card_congr e₁.symm
  have hn : n = A.cols := by simpa using Fintype.card_congr e₂.symm
  let e₁' : Fin A.rows ≃ Fin A.rows := e₁.trans (finCongr hm)
  let e₂' : Fin A.cols ≃ Fin A.cols := e₂.trans (finCongr hn)
  refine ⟨hm, hn, glPlusPerm e₁', glPlusPerm e₂', ?_⟩
  change Matrix.reindex e₁ e₂ A.val =
    Matrix.reindex (finCongr hm.symm) (finCongr hn.symm)
      ((glPlusPerm e₁').1.1 * A.val * (glPlusPerm e₂').1.1ᵀ)
  rw [glPlusPerm_mul_reindex_transpose]
  ext i j
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
  simp [e₁', e₂', finCongr_symm]

private lemma finProdFinEquiv_assoc {m₁ m₂ m₃ : ℕ} (x₁ : Fin m₁) (x₂ : Fin m₂) (x₃ : Fin m₃) :
    finProdFinEquiv (finProdFinEquiv (x₁, x₂), x₃) =
      finCongr (Nat.mul_assoc m₁ m₂ m₃).symm
        (finProdFinEquiv (x₁, finProdFinEquiv (x₂, x₃))) := by
  ext; simp [finProdFinEquiv]; ring

/-- Left unit congruence `(idMat 1).kron A ≅ A`. -/
theorem nonnegMatrixCong_idMat_one_kron (A : NonnegMatrix) :
    NonnegMatrixCong ((idMat 1).kron A) A := by
  refine ⟨Nat.one_mul A.rows, Nat.one_mul A.cols, 1, 1, ?_⟩
  change kronMat (1 : Matrix (Fin 1) (Fin 1) ℝ) A.val =
    Matrix.reindex (finCongr (Nat.one_mul A.rows).symm) (finCongr (Nat.one_mul A.cols).symm)
      ((1 : glPlus A.rows).1.1 * A.val * (1 : glPlus A.cols).1.1ᵀ)
  ext i j
  rw [kronMat_apply]
  simp only [Subgroup.coe_one, Units.val_one, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one, Matrix.reindex_apply, finCongr_symm]
  have hi1 : (finProdFinEquiv.symm i).1 = 0 := Subsingleton.elim _ _
  have hj1 : (finProdFinEquiv.symm j).1 = 0 := Subsingleton.elim _ _
  have hi2 : (finProdFinEquiv.symm i).2 = (finCongr (Nat.one_mul A.rows)) i := by
    ext; simp [finProdFinEquiv, Nat.mod_eq_of_lt (by simpa [Nat.one_mul] using i.isLt)]
  have hj2 : (finProdFinEquiv.symm j).2 = (finCongr (Nat.one_mul A.cols)) j := by
    ext; simp [finProdFinEquiv, Nat.mod_eq_of_lt (by simpa [Nat.one_mul] using j.isLt)]
  rw [hi1, hj1, hi2, hj2]; simp

/-- Right unit congruence `A.kron (idMat 1) ≅ A`. -/
theorem nonnegMatrixCong_kron_idMat_one (A : NonnegMatrix) :
    NonnegMatrixCong (A.kron (idMat 1)) A := by
  refine ⟨Nat.mul_one A.rows, Nat.mul_one A.cols, 1, 1, ?_⟩
  change kronMat A.val (1 : Matrix (Fin 1) (Fin 1) ℝ) =
    Matrix.reindex (finCongr (Nat.mul_one A.rows).symm) (finCongr (Nat.mul_one A.cols).symm)
      ((1 : glPlus A.rows).1.1 * A.val * (1 : glPlus A.cols).1.1ᵀ)
  ext i j
  rw [kronMat_apply]
  simp only [Subgroup.coe_one, Units.val_one, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one, Matrix.reindex_apply, finCongr_symm]
  have hi2 : (finProdFinEquiv.symm i).2 = 0 := Subsingleton.elim _ _
  have hj2 : (finProdFinEquiv.symm j).2 = 0 := Subsingleton.elim _ _
  have hi1 : (finProdFinEquiv.symm i).1 = (finCongr (Nat.mul_one A.rows)) i := by
    ext; simp [finProdFinEquiv]
  have hj1 : (finProdFinEquiv.symm j).1 = (finCongr (Nat.mul_one A.cols)) j := by
    ext; simp [finProdFinEquiv]
  rw [hi1, hj1, hi2, hj2]; simp

/-- Kronecker product of elements of `glPlus`. -/
def glPlusKron {m₁ m₂ : ℕ} (X₁ : glPlus m₁) (X₂ : glPlus m₂) : glPlus (m₁ * m₂) :=
  ⟨⟨kronMat X₁.1.1 X₂.1.1, kronMat (X₁⁻¹ : glPlus m₁).1.1 (X₂⁻¹ : glPlus m₂).1.1,
      by
        have h₁ : X₁.1.1 * (X₁⁻¹ : glPlus m₁).1.1 = 1 := X₁.1.mul_inv
        have h₂ : X₂.1.1 * (X₂⁻¹ : glPlus m₂).1.1 = 1 := X₂.1.mul_inv
        rw [kronMat_mul_kronMat, h₁, h₂, kronMat_one_one],
      by
        have h₁ : (X₁⁻¹ : glPlus m₁).1.1 * X₁.1.1 = 1 := X₁.1.inv_mul
        have h₂ : (X₂⁻¹ : glPlus m₂).1.1 * X₂.1.1 = 1 := X₂.1.inv_mul
        rw [kronMat_mul_kronMat, h₁, h₂, kronMat_one_one]⟩,
    ⟨kronMat_nonneg (glPlus_val_nonneg X₁) (glPlus_val_nonneg X₂), by
      change (kronMat (X₁⁻¹ : glPlus m₁).1.1 (X₂⁻¹ : glPlus m₂).1.1).IsEntrywiseNonneg
      exact kronMat_nonneg (glPlus_val_nonneg X₁⁻¹) (glPlus_val_nonneg X₂⁻¹)⟩⟩

private lemma glPlusKron_val {m₁ m₂ : ℕ} (X₁ : glPlus m₁) (X₂ : glPlus m₂) :
    (glPlusKron X₁ X₂).1.1 = kronMat X₁.1.1 X₂.1.1 := by rfl

/-- Kronecker product preserves same-size matrix congruence `MatrixCong`. -/
theorem MatrixCong.kron {m₁ n₁ m₂ n₂ : ℕ} {A B : Matrix (Fin m₁) (Fin n₁) ℝ}
    {C D : Matrix (Fin m₂) (Fin n₂) ℝ} (hAB : MatrixCong A B) (hCD : MatrixCong C D) :
    MatrixCong (kronMat A C) (kronMat B D) := by
  rcases hAB with ⟨X₁, Y₁, rfl⟩; rcases hCD with ⟨X₂, Y₂, rfl⟩
  refine ⟨glPlusKron X₁ X₂, glPlusKron Y₁ Y₂, ?_⟩
  rw [glPlusKron_val, glPlusKron_val, kronMat_transpose, kronMat_mul_kronMat, kronMat_mul_kronMat]

/-- Kronecker product preserves `NonnegMatrixCong`. -/
theorem NonnegMatrixCong.kron {A B C D : NonnegMatrix} (hAB : NonnegMatrixCong A B)
    (hCD : NonnegMatrixCong C D) : NonnegMatrixCong (A.kron C) (B.kron D) := by
  rcases A with ⟨ma, na, A, hA⟩; rcases B with ⟨mb, nb, B, hB⟩
  rcases C with ⟨mc, nc, C, hC⟩; rcases D with ⟨md, nd, D, hD⟩
  rcases hAB with ⟨hm₁, hn₁, X₁, Y₁, hval₁⟩; rcases hCD with ⟨hm₂, hn₂, X₂, Y₂, hval₂⟩
  dsimp only at hm₁ hn₁ hval₁ hm₂ hn₂ hval₂; subst hm₁ hn₁ hm₂ hn₂
  rw [reindex_finCongr_rfl] at hval₁ hval₂
  rcases MatrixCong.kron ⟨X₁, Y₁, hval₁⟩ ⟨X₂, Y₂, hval₂⟩ with ⟨X, Y, h⟩
  refine ⟨rfl, rfl, X, Y, ?_⟩
  change kronMat A C =
    Matrix.reindex (finCongr (rfl : ma * mc = ma * mc).symm)
      (finCongr (rfl : na * nc = na * nc).symm) (X.1.1 * kronMat B D * Y.1.1ᵀ)
  rw [reindex_finCongr_rfl]; exact h

/-- Associativity congruence `(A.kron B).kron C ≅ A.kron (B.kron C)`. -/
theorem nonnegMatrixCong_kron_assoc (A B C : NonnegMatrix) :
    NonnegMatrixCong ((A.kron B).kron C) (A.kron (B.kron C)) := by
  refine ⟨Nat.mul_assoc A.rows B.rows C.rows, Nat.mul_assoc A.cols B.cols C.cols, 1, 1, ?_⟩
  change kronMat (kronMat A.val B.val) C.val =
    Matrix.reindex (finCongr (Nat.mul_assoc A.rows B.rows C.rows).symm)
      (finCongr (Nat.mul_assoc A.cols B.cols C.cols).symm)
      ((1 : glPlus (A.rows * (B.rows * C.rows))).1.1 * kronMat A.val (kronMat B.val C.val) *
        (1 : glPlus (A.cols * (B.cols * C.cols))).1.1ᵀ)
  ext i j
  simp only [Subgroup.coe_one, Units.val_one, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm]
  rcases hpi : finProdFinEquiv.symm i with ⟨p₁, x₃⟩
  rcases hp₁ : finProdFinEquiv.symm p₁ with ⟨x₁, x₂⟩
  have hi : i = finProdFinEquiv (finProdFinEquiv (x₁, x₂), x₃) := by
    rw [← hp₁, finProdFinEquiv.apply_symm_apply, ← hpi, finProdFinEquiv.apply_symm_apply]
  rcases hqj : finProdFinEquiv.symm j with ⟨q₁, y₃⟩
  rcases hq₁ : finProdFinEquiv.symm q₁ with ⟨y₁, y₂⟩
  have hj : j = finProdFinEquiv (finProdFinEquiv (y₁, y₂), y₃) := by
    rw [← hq₁, finProdFinEquiv.apply_symm_apply, ← hqj, finProdFinEquiv.apply_symm_apply]
  rw [hi, hj, kronMat_finProdFinEquiv, kronMat_finProdFinEquiv]
  have hfi : ∀ hr : A.rows * B.rows * C.rows = A.rows * (B.rows * C.rows),
      finCongr hr (finProdFinEquiv (finProdFinEquiv (x₁, x₂), x₃)) =
        finProdFinEquiv (x₁, finProdFinEquiv (x₂, x₃)) := fun hr ↦ by
    rw [finProdFinEquiv_assoc]; ext; simp
  have hfj : ∀ hr : A.cols * B.cols * C.cols = A.cols * (B.cols * C.cols),
      finCongr hr (finProdFinEquiv (finProdFinEquiv (y₁, y₂), y₃)) =
        finProdFinEquiv (y₁, finProdFinEquiv (y₂, y₃)) := fun hr ↦ by
    rw [finProdFinEquiv_assoc]; ext; simp
  rw [hfi _, hfj _, kronMat_finProdFinEquiv, kronMat_finProdFinEquiv, mul_assoc]

/-- First Kronecker power `A.kronPow 1` is congruent to `A`. -/
theorem nonnegMatrixCong_kronPow_one (A : NonnegMatrix) : NonnegMatrixCong (A.kronPow 1) A :=
  nonnegMatrixCong_idMat_one_kron A

/-- Multiplicativity of `kronPow` up to congruence:
`A.kronPow (k₁ + k₂) ≅ (A.kronPow k₁).kron (A.kronPow k₂)`. -/
theorem nonnegMatrixCong_kronPow_add (A : NonnegMatrix) (k₁ k₂ : ℕ) :
    NonnegMatrixCong (A.kronPow (k₁ + k₂)) ((A.kronPow k₁).kron (A.kronPow k₂)) := by
  induction k₂ with
  | zero =>
    simpa using nonnegMatrixCong_symm (nonnegMatrixCong_kron_idMat_one (A.kronPow k₁))
  | succ k₂ ih =>
    rw [Nat.add_succ, NonnegMatrix.kronPow_succ, NonnegMatrix.kronPow_succ]
    exact nonnegMatrixCong_trans (ih.kron (nonnegMatrixCong_refl A))
      (nonnegMatrixCong_kron_assoc (A.kronPow k₁) (A.kronPow k₂) A)

/-- Stable congruence equivalence `A ∼ B` on `NonnegMatrix`: there exist zero matrices
`zeroMat a₁ a₂` and `zeroMat b₁ b₂` such that `A ⊕ zeroMat a₁ a₂ ≅ B ⊕ zeroMat b₁ b₂`. -/
def NonnegMatrixEquiv (A B : NonnegMatrix) : Prop :=
  ∃ a₁ a₂ b₁ b₂ : ℕ,
    NonnegMatrixCong (A.directSum (zeroMat a₁ a₂)) (B.directSum (zeroMat b₁ b₂))

theorem nonnegMatrixEquiv_def (A B : NonnegMatrix) :
    NonnegMatrixEquiv A B =
      (∃ a₁ a₂ b₁ b₂ : ℕ,
        NonnegMatrixCong (A.directSum (zeroMat a₁ a₂)) (B.directSum (zeroMat b₁ b₂))) := by rfl

theorem nonnegMatrixEquiv_iff {A B : NonnegMatrix} :
    NonnegMatrixEquiv A B ↔
      ∃ a₁ a₂ b₁ b₂ : ℕ,
        NonnegMatrixCong (A.directSum (zeroMat a₁ a₂)) (B.directSum (zeroMat b₁ b₂)) := Iff.rfl

end CongruenceAndEquiv

/-! ### 3. Restriction Preorder, Nonnegative Rank, Subrank, and Asymptotic Limits -/

section RankAndSubrank

/-- The nonnegative restriction preorder `A ≤₊ B` on `NonnegMatrix`: there exist entrywise
nonnegative matrices `X` and `Y` such that `A = X B Yᵀ`. -/
def nonnegMatrixLe (A B : NonnegMatrix) : Prop :=
  ∃ (X : Matrix (Fin A.rows) (Fin B.rows) ℝ) (Y : Matrix (Fin A.cols) (Fin B.cols) ℝ),
    X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧ A.val = X * B.val * Yᵀ

/-- Scoped restriction preorder notation `A ≤₊ B` on `NonnegMatrix`. -/
scoped infix:50 " ≤₊ " => nonnegMatrixLe

theorem nonnegMatrixLe_def (A B : NonnegMatrix) :
    (A ≤₊ B) =
      (∃ (X : Matrix (Fin A.rows) (Fin B.rows) ℝ) (Y : Matrix (Fin A.cols) (Fin B.cols) ℝ),
        X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧ A.val = X * B.val * Yᵀ) := by rfl

theorem nonnegMatrixLe_iff {A B : NonnegMatrix} :
    (A ≤₊ B) ↔
      ∃ (X : Matrix (Fin A.rows) (Fin B.rows) ℝ) (Y : Matrix (Fin A.cols) (Fin B.cols) ℝ),
        X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧ A.val = X * B.val * Yᵀ := Iff.rfl

/-- Reflexivity of `≤₊`. -/
theorem nonnegMatrixLe_refl (A : NonnegMatrix) : A ≤₊ A :=
  ⟨1, 1, Matrix.isEntrywiseNonneg_one, Matrix.isEntrywiseNonneg_one, by simp⟩

/-- Transitivity of `≤₊`. -/
theorem nonnegMatrixLe_trans {A B C : NonnegMatrix} (hAB : A ≤₊ B) (hBC : B ≤₊ C) : A ≤₊ C := by
  rcases hAB with ⟨X₁, Y₁, hX₁, hY₁, hA⟩; rcases hBC with ⟨X₂, Y₂, hX₂, hY₂, hB⟩
  exact ⟨X₁ * X₂, Y₁ * Y₂, hX₁.mul hX₂, hY₁.mul hY₂, by
    rw [hA, hB, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]⟩

/-- Congruent matrices satisfy `A ≤₊ B`. -/
theorem NonnegMatrixCong.nonnegMatrixLe {A B : NonnegMatrix} (h : NonnegMatrixCong A B) :
    A ≤₊ B := by
  rcases A with ⟨ma, na, A, hA⟩; rcases B with ⟨mb, nb, B, hB⟩
  rcases h with ⟨hm, hn, X, Y, hval⟩
  dsimp only at hm hn hval; subst hm hn
  rw [reindex_finCongr_rfl] at hval
  exact ⟨X.1.1, Y.1.1, glPlus_val_nonneg X, glPlus_val_nonneg Y, hval⟩

/-- Nonnegative rank `R_+(A)` of an `m × n` real matrix: the smallest `r : ℕ` for which
`A = B * C` with entrywise nonnegative `B : Matrix (Fin m) (Fin r) ℝ` and
`C : Matrix (Fin r) (Fin n) ℝ`. -/
noncomputable def nonnegRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  sInf { r : ℕ | ∃ (B : Matrix (Fin m) (Fin r) ℝ) (C : Matrix (Fin r) (Fin n) ℝ),
    B.IsEntrywiseNonneg ∧ C.IsEntrywiseNonneg ∧ A = B * C }

theorem nonnegRank_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    nonnegRank A =
      sInf { r : ℕ | ∃ (B : Matrix (Fin m) (Fin r) ℝ) (C : Matrix (Fin r) (Fin n) ℝ),
        B.IsEntrywiseNonneg ∧ C.IsEntrywiseNonneg ∧ A = B * C } := by rfl

private lemma nonnegMatrixLe_idMat_iff {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) :
    toNonnegMatrix A hA ≤₊ idMat r ↔
      ∃ (B : Matrix (Fin m) (Fin r) ℝ) (C : Matrix (Fin r) (Fin n) ℝ),
        B.IsEntrywiseNonneg ∧ C.IsEntrywiseNonneg ∧ A = B * C := by
  rw [nonnegMatrixLe_iff]
  change (∃ (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin r) ℝ),
      X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
        A = X * (1 : Matrix (Fin r) (Fin r) ℝ) * Yᵀ) ↔ _
  constructor
  · rintro ⟨X, Y, hX, hY, hEq⟩
    exact ⟨X, Yᵀ, hX, hY.transpose, by rwa [Matrix.mul_one] at hEq⟩
  · rintro ⟨B, C, hB, hC, hEq⟩
    exact ⟨B, Cᵀ, hB, hC.transpose, by rw [Matrix.mul_one, Matrix.transpose_transpose, hEq]⟩

/-- Characterization of `nonnegRank` via the restriction preorder `A ≤₊ I_r`. -/
theorem nonnegRank_eq_sInf_nonnegMatrixLe {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) :
    nonnegRank A = sInf { r : ℕ | toNonnegMatrix A hA ≤₊ idMat r } := by
  rw [nonnegRank_def]; congr 1; ext r; exact (nonnegMatrixLe_idMat_iff hA).symm

/-- An entrywise nonnegative matrix admits a nonnegative factorization of size `nonnegRank A`. -/
theorem exists_factorization_nonnegRank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) :
    ∃ (B : Matrix (Fin m) (Fin (nonnegRank A)) ℝ)
      (C : Matrix (Fin (nonnegRank A)) (Fin n) ℝ),
      B.IsEntrywiseNonneg ∧ C.IsEntrywiseNonneg ∧ A = B * C := by
  have hne : { r : ℕ | ∃ (B : Matrix (Fin m) (Fin r) ℝ) (C : Matrix (Fin r) (Fin n) ℝ),
      B.IsEntrywiseNonneg ∧ C.IsEntrywiseNonneg ∧ A = B * C }.Nonempty :=
    ⟨n, A, 1, hA, Matrix.isEntrywiseNonneg_one, (Matrix.mul_one A).symm⟩
  rw [nonnegRank_def]; exact Nat.sInf_mem hne

/-- `nonnegRank A ≤ r` if and only if `A` admits a nonnegative factorization of inner dimension
`r`. -/
theorem nonnegRank_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) {r : ℕ} :
    nonnegRank A ≤ r ↔
      ∃ (B : Matrix (Fin m) (Fin r) ℝ) (C : Matrix (Fin r) (Fin n) ℝ),
        B.IsEntrywiseNonneg ∧ C.IsEntrywiseNonneg ∧ A = B * C := by
  constructor
  · intro hr
    obtain ⟨B₀, C₀, hB₀, hC₀, hEq⟩ := exists_factorization_nonnegRank hA
    let s := nonnegRank A
    let B : Matrix (Fin m) (Fin r) ℝ :=
      Matrix.of fun i k ↦ if h : (k : ℕ) < s then B₀ i ⟨k, h⟩ else 0
    let C : Matrix (Fin r) (Fin n) ℝ :=
      Matrix.of fun k j ↦ if h : (k : ℕ) < s then C₀ ⟨k, h⟩ j else 0
    refine ⟨B, C, ?_, ?_, ?_⟩
    · intro i k; dsimp only [B, Matrix.of_apply]; split_ifs with h
      · exact hB₀ _ _
      · exact le_rfl
    · intro k j; dsimp only [C, Matrix.of_apply]; split_ifs with h
      · exact hC₀ _ _
      · exact le_rfl
    ext i j
    conv_lhs => rw [hEq]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hterm : ∀ k : Fin r,
        B i k * C k j = if h : (k : ℕ) < s then B₀ i ⟨k, h⟩ * C₀ ⟨k, h⟩ j else 0 := fun k ↦ by
      dsimp only [B, C, Matrix.of_apply]; split_ifs <;> simp
    simp_rw [hterm]
    rw [← Finset.sum_filter_of_ne (p := fun k : Fin r ↦ (k : ℕ) < s)
      (fun k _ hk ↦ by by_contra h'; simp [h'] at hk)]
    refine Finset.sum_bij (fun k _ ↦ Fin.castLE hr k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
      (fun b hb ↦ ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ (dite_eq_left_iff.mpr fun h ↦ absurd k.isLt h).symm)
  · intro h; rw [nonnegRank_def]; exact Nat.sInf_le h

/-- Nonnegative rank is at most `r` if and only if `A ≤₊ idMat r`. -/
theorem nonnegRank_le_iff_nonnegMatrixLe {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) {r : ℕ} :
    nonnegRank A ≤ r ↔ toNonnegMatrix A hA ≤₊ idMat r := by
  rw [nonnegRank_le_iff hA, nonnegMatrixLe_idMat_iff hA]

/-- Nonnegative rank of an `m × n` nonnegative matrix is at most `m`. -/
theorem nonnegRank_le_rows {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) : nonnegRank A ≤ m :=
  (nonnegRank_le_iff hA).mpr ⟨1, A, Matrix.isEntrywiseNonneg_one, hA, (Matrix.one_mul A).symm⟩

/-- Nonnegative rank of an `m × n` nonnegative matrix is at most `n`. -/
theorem nonnegRank_le_cols {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) : nonnegRank A ≤ n :=
  (nonnegRank_le_iff hA).mpr ⟨A, 1, hA, Matrix.isEntrywiseNonneg_one, (Matrix.mul_one A).symm⟩

@[simp] theorem nonnegRank_zero (m n : ℕ) : nonnegRank (0 : Matrix (Fin m) (Fin n) ℝ) = 0 :=
  Nat.eq_zero_of_le_zero <| (nonnegRank_le_iff Matrix.isEntrywiseNonneg_zero).mpr
    ⟨0, 0, Matrix.isEntrywiseNonneg_zero, Matrix.isEntrywiseNonneg_zero, by ext i j; simp⟩

@[simp] theorem nonnegRank_one (n : ℕ) : nonnegRank (1 : Matrix (Fin n) (Fin n) ℝ) = n := by
  apply le_antisymm (nonnegRank_le_rows Matrix.isEntrywiseNonneg_one)
  obtain ⟨B, C, hB, hC, hEq⟩ := exists_factorization_nonnegRank
    (Matrix.isEntrywiseNonneg_one (n := Fin n) (R := ℝ))
  have hpos : ∀ i : Fin n, ∃ k : Fin (nonnegRank (1 : Matrix (Fin n) (Fin n) ℝ)),
      0 < B i k * C k i := fun i ↦ by
    by_contra! hle
    have h1 : (1 : ℝ) = (B * C) i i := by
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i) hEq
    have hzero : ∀ k, B i k * C k i = 0 := fun k ↦
      le_antisymm (hle k) (mul_nonneg (hB i k) (hC k i))
    simp [Matrix.mul_apply, hzero] at h1
  choose f hf using hpos
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have h0 : (B * C) i j = 0 := by
      simpa [hne] using (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hEq).symm
    have hle : B i (f i) * C (f j) j ≤ (B * C) i j := by
      rw [Matrix.mul_apply, ← hij]
      exact Finset.single_le_sum (fun k _ ↦ mul_nonneg (hB i k) (hC k j)) (Finset.mem_univ _)
    have hBi : 0 < B i (f i) := lt_of_le_of_ne (hB i (f i)) fun h ↦ by
      have := hf i; simp [← h] at this
    have hCj : 0 < C (f j) j := lt_of_le_of_ne (hC (f j) j) fun h ↦ by
      have := hf j; simp [← h] at this
    linarith [mul_pos hBi hCj]
  simpa using Fintype.card_le_of_injective f hinj

/-- Nonnegative rank is invariant under row and column reindexing. -/
theorem nonnegRank_reindex {m n m' n' : ℕ} (e₁ : Fin m ≃ Fin m') (e₂ : Fin n ≃ Fin n')
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsEntrywiseNonneg) :
    nonnegRank (Matrix.reindex e₁ e₂ A) = nonnegRank A := by
  have hle : ∀ {a b a' b' : ℕ} (f₁ : Fin a ≃ Fin a') (f₂ : Fin b ≃ Fin b')
      {M : Matrix (Fin a) (Fin b) ℝ} (hM : M.IsEntrywiseNonneg),
      nonnegRank (Matrix.reindex f₁ f₂ M) ≤ nonnegRank M := by
    intro a b a' b' f₁ f₂ M hM
    rw [nonnegRank_le_iff ((isEntrywiseNonneg_reindex_iff f₁ f₂).mpr hM)]
    obtain ⟨B, C, hB, hC, hEq⟩ := exists_factorization_nonnegRank hM
    refine ⟨Matrix.reindex f₁ (Equiv.refl _) B, Matrix.reindex (Equiv.refl _) f₂ C,
      (isEntrywiseNonneg_reindex_iff _ _).mpr hB, (isEntrywiseNonneg_reindex_iff _ _).mpr hC, ?_⟩
    conv_lhs => rw [hEq]
    rw [reindex_mul]
  refine le_antisymm (hle e₁ e₂ hA) ?_
  simpa [Matrix.reindex_apply] using
    hle e₁.symm e₂.symm ((isEntrywiseNonneg_reindex_iff e₁ e₂).mpr hA)

/-- Same-size congruence preserves nonnegative rank. -/
theorem MatrixCong.nonnegRank_eq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hAB : MatrixCong A B) (hB : B.IsEntrywiseNonneg) : nonnegRank A = nonnegRank B := by
  have hle : ∀ {P Q : Matrix (Fin m) (Fin n) ℝ},
      MatrixCong P Q → P.IsEntrywiseNonneg → Q.IsEntrywiseNonneg →
      nonnegRank P ≤ nonnegRank Q := by
    rintro P Q ⟨X, Y, rfl⟩ hP hQ
    rw [nonnegRank_le_iff hP]
    obtain ⟨B₁, B₂, hB₁, hB₂, hEq⟩ := exists_factorization_nonnegRank hQ
    refine ⟨X.1.1 * B₁, B₂ * Y.1.1ᵀ,
      (glPlus_val_nonneg X).mul hB₁, hB₂.mul (glPlus_val_nonneg Y).transpose, ?_⟩
    conv_lhs => rw [hEq]
    simp only [Matrix.mul_assoc]
  rcases hAB with ⟨X, Y, rfl⟩
  have hA : (X.1.1 * B * Y.1.1ᵀ).IsEntrywiseNonneg :=
    ((glPlus_val_nonneg X).mul hB).mul (glPlus_val_nonneg Y).transpose
  exact le_antisymm (hle ⟨X, Y, rfl⟩ hA hB) (hle (matrixCong_symm ⟨X, Y, rfl⟩) hB hA)

/-- Heterogeneous congruence `NonnegMatrixCong` preserves nonnegative rank. -/
theorem NonnegMatrixCong.nonnegRank_eq {A B : NonnegMatrix} (h : NonnegMatrixCong A B) :
    nonnegRank A.val = nonnegRank B.val := by
  rcases A with ⟨ma, na, A, hA⟩; rcases B with ⟨mb, nb, B, hB⟩
  rcases h with ⟨hm, hn, X, Y, hval⟩
  dsimp only at hm hn hval; subst hm hn
  rw [reindex_finCongr_rfl] at hval
  exact MatrixCong.nonnegRank_eq ⟨X, Y, hval⟩ hB

/-- Submultiplicativity of nonnegative rank under Kronecker product. -/
theorem nonnegRank_kronMat_le {m₁ n₁ m₂ n₂ : ℕ} {A : Matrix (Fin m₁) (Fin n₁) ℝ}
    {B : Matrix (Fin m₂) (Fin n₂) ℝ} (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg) :
    nonnegRank (kronMat A B) ≤ nonnegRank A * nonnegRank B := by
  rw [nonnegRank_le_iff (kronMat_nonneg hA hB)]
  obtain ⟨A₁, A₂, hA₁, hA₂, hEqA⟩ := exists_factorization_nonnegRank hA
  obtain ⟨B₁, B₂, hB₁, hB₂, hEqB⟩ := exists_factorization_nonnegRank hB
  refine ⟨kronMat A₁ B₁, kronMat A₂ B₂, kronMat_nonneg hA₁ hB₁, kronMat_nonneg hA₂ hB₂, ?_⟩
  rw [kronMat_mul_kronMat]
  conv_lhs => rw [hEqA, hEqB]

/-- Nonnegative subrank `Q_+(A)` of an `m × n` real matrix: the largest `q : ℕ` for which
`I_q = X * A * Yᵀ` with entrywise nonnegative `X` and `Y`. -/
noncomputable def nonnegSubrank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  sSup { q : ℕ | ∃ (X : Matrix (Fin q) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin n) ℝ),
    X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
      (1 : Matrix (Fin q) (Fin q) ℝ) = X * A * Yᵀ }

theorem nonnegSubrank_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    nonnegSubrank A =
      sSup { q : ℕ | ∃ (X : Matrix (Fin q) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin n) ℝ),
        X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
          (1 : Matrix (Fin q) (Fin q) ℝ) = X * A * Yᵀ } := by rfl

theorem nonnegSubrank_eq_sSup_nonnegMatrixLe {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) :
    nonnegSubrank A = sSup { q : ℕ | idMat q ≤₊ toNonnegMatrix A hA } := by rfl

private lemma le_min_of_one_eq_mul_mul_transpose {q m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) {X : Matrix (Fin q) (Fin m) ℝ} {Y : Matrix (Fin q) (Fin n) ℝ}
    (hX : X.IsEntrywiseNonneg) (hY : Y.IsEntrywiseNonneg)
    (hEq : (1 : Matrix (Fin q) (Fin q) ℝ) = X * A * Yᵀ) :
    q ≤ m ∧ q ≤ n := by
  have hwitness : ∀ i : Fin q, ∃ kl : Fin m × Fin n,
      0 < X i kl.1 ∧ 0 < A kl.1 kl.2 ∧ 0 < Y i kl.2 := fun i ↦ by
    by_contra! hnot
    have hzero : ∀ k l, X i k * A k l * Y i l = 0 := fun k l ↦ by
      by_contra hne
      have hpos : 0 < X i k * A k l * Y i l :=
        lt_of_le_of_ne (mul_nonneg (mul_nonneg (hX i k) (hA k l)) (hY i l)) (Ne.symm hne)
      have hXk : 0 < X i k := lt_of_le_of_ne (hX i k) fun h ↦ by simp [← h] at hpos
      have hAkl : 0 < A k l := lt_of_le_of_ne (hA k l) fun h ↦ by simp [← h] at hpos
      have hYl : 0 < Y i l := lt_of_le_of_ne (hY i l) fun h ↦ by simp [← h] at hpos
      exact (not_lt_of_ge (hnot (k, l) hXk hAkl)) hYl
    have h1 : (1 : ℝ) = (X * A * Yᵀ) i i := by
      simpa using congrArg (fun M : Matrix (Fin q) (Fin q) ℝ ↦ M i i) hEq
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, hzero,
      Finset.sum_const_zero] at h1
    linarith
  choose kl hkl using hwitness
  have hcross : ∀ ⦃i j : Fin q⦄, i ≠ j → A (kl i).1 (kl j).2 = 0 := fun i j hij ↦ by
    have h0 : (X * A * Yᵀ) i j = 0 := by
      simpa [hij] using (congrArg (fun M : Matrix (Fin q) (Fin q) ℝ ↦ M i j) hEq).symm
    have hle : X i (kl i).1 * A (kl i).1 (kl j).2 * Y j (kl j).2 ≤ (X * A * Yᵀ) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine (Finset.single_le_sum (fun k _ ↦ mul_nonneg (mul_nonneg (hX i k) (hA k _)) (hY j _))
        (Finset.mem_univ (kl i).1)).trans (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg
          fun k _ ↦ mul_nonneg (mul_nonneg (hX i k) (hA k l)) (hY j l))
        (Finset.mem_univ (kl j).2))
    have hprod0 : X i (kl i).1 * A (kl i).1 (kl j).2 * Y j (kl j).2 = 0 :=
      le_antisymm (h0 ▸ hle) (mul_nonneg (mul_nonneg (hX i _) (hA _ _)) (hY j _))
    rcases mul_eq_zero.mp hprod0 with h1 | hY0
    · rcases mul_eq_zero.mp h1 with hX0 | hA0
      · exact absurd hX0 (hkl i).1.ne'
      · exact hA0
    · exact absurd hY0 (hkl j).2.2.ne'
  have hinjR : Function.Injective (fun i ↦ (kl i).1) := fun i j hij ↦ by
    by_contra hne; have h0 := hcross hne
    rw [show (kl i).1 = (kl j).1 from hij] at h0; exact (hkl j).2.1.ne' h0
  have hinjC : Function.Injective (fun i ↦ (kl i).2) := fun i j hij ↦ by
    by_contra hne; have h0 := hcross hne
    rw [show (kl j).2 = (kl i).2 from hij.symm] at h0; exact (hkl i).2.1.ne' h0
  exact ⟨by simpa using Fintype.card_le_of_injective _ hinjR,
    by simpa using Fintype.card_le_of_injective _ hinjC⟩

private lemma nonnegSubrank_nonempty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    { q : ℕ | ∃ (X : Matrix (Fin q) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin n) ℝ),
      X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
        (1 : Matrix (Fin q) (Fin q) ℝ) = X * A * Yᵀ }.Nonempty :=
  ⟨0, 0, 0, Matrix.isEntrywiseNonneg_zero, Matrix.isEntrywiseNonneg_zero, Subsingleton.elim _ _⟩

private lemma nonnegSubrank_bddAbove {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) :
    BddAbove { q : ℕ | ∃ (X : Matrix (Fin q) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin n) ℝ),
      X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
        (1 : Matrix (Fin q) (Fin q) ℝ) = X * A * Yᵀ } :=
  ⟨min m n, fun _ ⟨_, _, hX, hY, hEq⟩ ↦
    le_min (le_min_of_one_eq_mul_mul_transpose hA hX hY hEq).1
      (le_min_of_one_eq_mul_mul_transpose hA hX hY hEq).2⟩

/-- `q ≤ nonnegSubrank A` if and only if `I_q` restricts to `A`. -/
theorem le_nonnegSubrank_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) {q : ℕ} :
    q ≤ nonnegSubrank A ↔
      ∃ (X : Matrix (Fin q) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin n) ℝ),
        X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
          (1 : Matrix (Fin q) (Fin q) ℝ) = X * A * Yᵀ := by
  constructor
  · intro hq
    have hmem : nonnegSubrank A ∈
        { q : ℕ | ∃ (X : Matrix (Fin q) (Fin m) ℝ) (Y : Matrix (Fin q) (Fin n) ℝ),
          X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
            (1 : Matrix (Fin q) (Fin q) ℝ) = X * A * Yᵀ } := by
      rw [nonnegSubrank_def]
      exact Nat.sSup_mem (nonnegSubrank_nonempty A) (nonnegSubrank_bddAbove hA)
    rcases hmem with ⟨X₀, Y₀, hX₀, hY₀, hEq⟩
    let X : Matrix (Fin q) (Fin m) ℝ := X₀.submatrix (Fin.castLE hq) id
    let Y : Matrix (Fin q) (Fin n) ℝ := Y₀.submatrix (Fin.castLE hq) id
    refine ⟨X, Y, fun i k ↦ hX₀ _ _, fun i l ↦ hY₀ _ _, ?_⟩
    ext i j
    have hsub := congrArg (fun M : Matrix (Fin (nonnegSubrank A)) (Fin (nonnegSubrank A)) ℝ ↦
      M (Fin.castLE hq i) (Fin.castLE hq j)) hEq
    simpa [X, Y, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hsub
  · intro h; rw [nonnegSubrank_def]; exact le_csSup (nonnegSubrank_bddAbove hA) h

/-- `q ≤ nonnegSubrank A` if and only if `idMat q ≤₊ A`. -/
theorem le_nonnegSubrank_iff_nonnegMatrixLe {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) {q : ℕ} :
    q ≤ nonnegSubrank A ↔ idMat q ≤₊ toNonnegMatrix A hA :=
  le_nonnegSubrank_iff hA

/-- Nonnegative subrank of an `m × n` nonnegative matrix is at most `m`. -/
theorem nonnegSubrank_le_rows {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) : nonnegSubrank A ≤ m := by
  obtain ⟨X, Y, hX, hY, hEq⟩ := (le_nonnegSubrank_iff hA).mp le_rfl
  exact (le_min_of_one_eq_mul_mul_transpose hA hX hY hEq).1

/-- Nonnegative subrank of an `m × n` nonnegative matrix is at most `n`. -/
theorem nonnegSubrank_le_cols {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) : nonnegSubrank A ≤ n := by
  obtain ⟨X, Y, hX, hY, hEq⟩ := (le_nonnegSubrank_iff hA).mp le_rfl
  exact (le_min_of_one_eq_mul_mul_transpose hA hX hY hEq).2

/-- Nonnegative subrank is bounded above by nonnegative rank. -/
theorem nonnegSubrank_le_nonnegRank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) : nonnegSubrank A ≤ nonnegRank A := by
  have hle : idMat (nonnegSubrank A) ≤₊ idMat (nonnegRank A) :=
    nonnegMatrixLe_trans ((le_nonnegSubrank_iff_nonnegMatrixLe hA).mp le_rfl)
      ((nonnegRank_le_iff_nonnegMatrixLe hA).mp le_rfl)
  rw [nonnegMatrixLe_iff] at hle
  change ∃ (X : Matrix (Fin (nonnegSubrank A)) (Fin (nonnegRank A)) ℝ)
      (Y : Matrix (Fin (nonnegSubrank A)) (Fin (nonnegRank A)) ℝ),
      X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
        (1 : Matrix (Fin (nonnegSubrank A)) (Fin (nonnegSubrank A)) ℝ) =
          X * (1 : Matrix (Fin (nonnegRank A)) (Fin (nonnegRank A)) ℝ) * Yᵀ at hle
  rcases hle with ⟨X, Y, hX, hY, hEq⟩
  have h1 : nonnegRank (1 : Matrix (Fin (nonnegSubrank A)) (Fin (nonnegSubrank A)) ℝ) ≤
      nonnegRank A :=
    (nonnegRank_le_iff Matrix.isEntrywiseNonneg_one).mpr
      ⟨X, Yᵀ, hX, hY.transpose, by rwa [Matrix.mul_one] at hEq⟩
  simpa using h1

@[simp] theorem nonnegSubrank_zero (m n : ℕ) : nonnegSubrank (0 : Matrix (Fin m) (Fin n) ℝ) = 0 :=
  Nat.eq_zero_of_le_zero <| by
    simpa using nonnegSubrank_le_nonnegRank
      (Matrix.isEntrywiseNonneg_zero (m := Fin m) (n := Fin n) (R := ℝ))

@[simp] theorem nonnegSubrank_one (n : ℕ) : nonnegSubrank (1 : Matrix (Fin n) (Fin n) ℝ) = n :=
  le_antisymm (nonnegSubrank_le_rows Matrix.isEntrywiseNonneg_one) <|
    (le_nonnegSubrank_iff Matrix.isEntrywiseNonneg_one).mpr
      ⟨1, 1, Matrix.isEntrywiseNonneg_one, Matrix.isEntrywiseNonneg_one, by simp⟩

/-- Heterogeneous congruence `NonnegMatrixCong` preserves nonnegative subrank. -/
theorem NonnegMatrixCong.nonnegSubrank_eq {A B : NonnegMatrix} (h : NonnegMatrixCong A B) :
    nonnegSubrank A.val = nonnegSubrank B.val := by
  apply le_antisymm
  · rw [le_nonnegSubrank_iff_nonnegMatrixLe B.nonneg]
    exact nonnegMatrixLe_trans ((le_nonnegSubrank_iff_nonnegMatrixLe A.nonneg).mp le_rfl)
      h.nonnegMatrixLe
  · rw [le_nonnegSubrank_iff_nonnegMatrixLe A.nonneg]
    exact nonnegMatrixLe_trans ((le_nonnegSubrank_iff_nonnegMatrixLe B.nonneg).mp le_rfl)
      (nonnegMatrixCong_symm h).nonnegMatrixLe

/-- Asymptotic nonnegative rank `R̃_+(A) = inf_{k ≥ 1} R_+(A^{\otimes k})^{1/k}`. -/
noncomputable def asympNonnegRank (A : NonnegMatrix) : ℝ :=
  sInf ((fun k : ℕ ↦ ((nonnegRank (A.kronPow k).val : ℝ) ^ (k : ℝ)⁻¹)) '' Set.Ici 1)

theorem asympNonnegRank_def (A : NonnegMatrix) :
    asympNonnegRank A =
      sInf ((fun k : ℕ ↦ ((nonnegRank (A.kronPow k).val : ℝ) ^ (k : ℝ)⁻¹)) '' Set.Ici 1) := by
  rfl

/-- Asymptotic nonnegative subrank `Q̃_+(A) = sup_{k ≥ 1} Q_+(A^{\otimes k})^{1/k}`. -/
noncomputable def asympNonnegSubrank (A : NonnegMatrix) : ℝ :=
  sSup ((fun k : ℕ ↦ ((nonnegSubrank (A.kronPow k).val : ℝ) ^ (k : ℝ)⁻¹)) '' Set.Ici 1)

theorem asympNonnegSubrank_def (A : NonnegMatrix) :
    asympNonnegSubrank A =
      sSup ((fun k : ℕ ↦ ((nonnegSubrank (A.kronPow k).val : ℝ) ^ (k : ℝ)⁻¹)) '' Set.Ici 1) := by
  rfl

/-- Nonnegativity of `asympNonnegRank A`. -/
theorem asympNonnegRank_nonneg (A : NonnegMatrix) : 0 ≤ asympNonnegRank A := by
  rw [asympNonnegRank_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨k, -, rfl⟩; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Submultiplicativity of `nonnegRank` along Kronecker powers:
`R_+(A^{\otimes (k₁ + k₂)}) ≤ R_+(A^{\otimes k₁}) · R_+(A^{\otimes k₂})`. -/
theorem nonnegRank_kronPow_add_le (A : NonnegMatrix) (k₁ k₂ : ℕ) :
    nonnegRank (A.kronPow (k₁ + k₂)).val ≤
      nonnegRank (A.kronPow k₁).val * nonnegRank (A.kronPow k₂).val := by
  rw [(nonnegMatrixCong_kronPow_add A k₁ k₂).nonnegRank_eq]
  exact nonnegRank_kronMat_le (A.kronPow k₁).nonneg (A.kronPow k₂).nonneg

/-- The sequence `k ↦ (nonnegRank (A.kronPow k).val : ℝ)` is submultiplicative. -/
theorem submultiplicative_nonnegRank_kronPow (A : NonnegMatrix) :
    Submultiplicative (fun k : ℕ ↦ (nonnegRank (A.kronPow k).val : ℝ)) := fun k₁ k₂ ↦
  calc
    (nonnegRank (A.kronPow (k₁ + k₂)).val : ℝ)
        ≤ ((nonnegRank (A.kronPow k₁).val * nonnegRank (A.kronPow k₂).val : ℕ) : ℝ) :=
      Nat.cast_le.mpr (nonnegRank_kronPow_add_le A k₁ k₂)
    _ = (nonnegRank (A.kronPow k₁).val : ℝ) * (nonnegRank (A.kronPow k₂).val : ℝ) := by
      push_cast; rfl

/-- `asympNonnegRank A` coincides with `Submultiplicative.lim`. -/
theorem asympNonnegRank_eq_lim (A : NonnegMatrix) :
    asympNonnegRank A = (submultiplicative_nonnegRank_kronPow A).lim := by
  rw [asympNonnegRank_def]; rfl

/-- Fekete convergence: `R_+(A^{\otimes k})^{1/k} → R̃_+(A)` as `k → ∞`. -/
theorem tendsto_nonnegRank_kronPow_rpow (A : NonnegMatrix) :
    Tendsto (fun k : ℕ ↦ (nonnegRank (A.kronPow k).val : ℝ) ^ (k : ℝ)⁻¹)
      atTop (𝓝 (asympNonnegRank A)) := by
  rw [asympNonnegRank_eq_lim]
  exact (submultiplicative_nonnegRank_kronPow A).tendsto_lim fun _ ↦ Nat.cast_nonneg _

/-- For every `k ≠ 0`, `R̃_+(A) ≤ R_+(A^{\otimes k})^{1/k}`. -/
theorem asympNonnegRank_le_rpow (A : NonnegMatrix) {k : ℕ} (hk : k ≠ 0) :
    asympNonnegRank A ≤ (nonnegRank (A.kronPow k).val : ℝ) ^ (k : ℝ)⁻¹ := by
  rw [asympNonnegRank_eq_lim]
  exact (submultiplicative_nonnegRank_kronPow A).lim_le_rpow (fun _ ↦ Nat.cast_nonneg _) hk

/-- Asymptotic nonnegative rank is bounded above by single-copy nonnegative rank:
`R̃_+(A) ≤ R_+(A)`. -/
theorem asympNonnegRank_le_nonnegRank (A : NonnegMatrix) :
    asympNonnegRank A ≤ (nonnegRank A.val : ℝ) := by
  have h1 : nonnegRank (A.kronPow 1).val = nonnegRank A.val :=
    (nonnegMatrixCong_kronPow_one A).nonnegRank_eq
  simpa [h1] using asympNonnegRank_le_rpow A one_ne_zero

end RankAndSubrank

/-! ### 4. Support, Bipartite Support Graph, and Induced Matching Number -/

section SupportGraph

/-- The support `supp(A) = {(i, j) | 0 < A i j}` of a matrix `A : Matrix (Fin m) (Fin n) ℝ`. -/
def matrixSupport {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Set (Fin m × Fin n) :=
  { p | 0 < A p.1 p.2 }

theorem matrixSupport_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixSupport A = { p | 0 < A p.1 p.2 } := by rfl

@[simp, grind =]
theorem mem_matrixSupport_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {p : Fin m × Fin n} :
    p ∈ matrixSupport A ↔ 0 < A p.1 p.2 := Iff.rfl

/-- The bipartite support graph of `A : Matrix (Fin m) (Fin n) ℝ` on `Fin m ⊕ Fin n`, where
`.inl i` and `.inr j` are adjacent if and only if `0 < A i j`. -/
def supportGraph {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj u v := match u, v with
    | .inl i, .inr j => 0 < A i j
    | .inr j, .inl i => 0 < A i j
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with i | j <;> rcases v with i' | j' <;> exact h⟩
  loopless := ⟨fun u h ↦ by rcases u with i | j <;> exact h⟩

@[simp] theorem supportGraph_adj_inl_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : (supportGraph A).Adj (.inl i) (.inr j) ↔ 0 < A i j := Iff.rfl

@[simp] theorem supportGraph_adj_inr_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) (i : Fin m) : (supportGraph A).Adj (.inr j) (.inl i) ↔ 0 < A i j := Iff.rfl

@[simp] theorem supportGraph_adj_inl_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i i' : Fin m) : ¬ (supportGraph A).Adj (.inl i) (.inl i') := not_false

@[simp] theorem supportGraph_adj_inr_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (j j' : Fin n) : ¬ (supportGraph A).Adj (.inr j) (.inr j') := not_false

theorem supportGraph_adj_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u v : Fin m ⊕ Fin n) :
    (supportGraph A).Adj u v ↔
      (∃ i j, u = .inl i ∧ v = .inr j ∧ 0 < A i j) ∨
        (∃ i j, u = .inr j ∧ v = .inl i ∧ 0 < A i j) := by
  rcases u with i | j <;> rcases v with i' | j' <;> simp

/-- A subset `Φ ⊆ Fin m × Fin n` is a **matrix induced matching** of `A` if every `(i, j) ∈ Φ`
has `0 < A i j` and any two distinct `(i₁, j₁), (i₂, j₂) ∈ Φ` satisfy `A i₁ j₂ = 0` and
`A i₂ j₁ = 0`. -/
def IsMatrixInducedMatching {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Φ : Set (Fin m × Fin n)) : Prop :=
  (∀ p ∈ Φ, 0 < A p.1 p.2) ∧
    ∀ ⦃p q : Fin m × Fin n⦄, p ∈ Φ → q ∈ Φ → p ≠ q → A p.1 q.2 = 0 ∧ A q.1 p.2 = 0

theorem isMatrixInducedMatching_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Φ : Set (Fin m × Fin n)) :
    IsMatrixInducedMatching A Φ =
      ((∀ p ∈ Φ, 0 < A p.1 p.2) ∧
        ∀ ⦃p q : Fin m × Fin n⦄, p ∈ Φ → q ∈ Φ → p ≠ q → A p.1 q.2 = 0 ∧ A q.1 p.2 = 0) := by rfl

@[grind =]
theorem isMatrixInducedMatching_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Φ : Set (Fin m × Fin n)} :
    IsMatrixInducedMatching A Φ ↔
      (∀ p ∈ Φ, 0 < A p.1 p.2) ∧
        ∀ ⦃p q : Fin m × Fin n⦄, p ∈ Φ → q ∈ Φ → p ≠ q → A p.1 q.2 = 0 ∧ A q.1 p.2 = 0 := Iff.rfl

@[simp] theorem isMatrixInducedMatching_empty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsMatrixInducedMatching A ∅ :=
  ⟨fun _ h ↦ False.elim h, fun _ _ h ↦ False.elim h⟩

theorem IsMatrixInducedMatching.mono_subset {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Φ₁ Φ₂ : Set (Fin m × Fin n)} (h : IsMatrixInducedMatching A Φ₂) (hsub : Φ₁ ⊆ Φ₂) :
    IsMatrixInducedMatching A Φ₁ :=
  ⟨fun p hp ↦ h.1 p (hsub hp), fun _ _ hp hq hne ↦ h.2 (hsub hp) (hsub hq) hne⟩

private lemma edgeOfPair_injective (m n : ℕ) :
    Function.Injective
      (fun p : Fin m × Fin n ↦ s((Sum.inl p.1 : Fin m ⊕ Fin n), Sum.inr p.2)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  rcases Sym2.eq_iff.mp h with ⟨hi, hj⟩ | ⟨hi, _⟩
  · exact Prod.ext (Sum.inl_injective hi) (Sum.inr_injective hj)
  · exact absurd hi Sum.inl_ne_inr

/-- For an entrywise nonnegative matrix `A`, `Φ` is a matrix induced matching of `A` if and
only if its image in `Sym2 (Fin m ⊕ Fin n)` is an induced matching of `supportGraph A`. -/
theorem isMatrixInducedMatching_iff_isInducedMatching_image {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsEntrywiseNonneg) (Φ : Set (Fin m × Fin n)) :
    IsMatrixInducedMatching A Φ ↔
      (supportGraph A).IsInducedMatching
        (Φ.image fun p ↦ s((Sum.inl p.1 : Fin m ⊕ Fin n), Sum.inr p.2)) := by
  rw [isMatrixInducedMatching_iff, SimpleGraph.isInducedMatching_iff]
  constructor
  · rintro ⟨hpos, hcross⟩
    refine ⟨by rintro _ ⟨p, hp, rfl⟩; exact hpos p hp, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne u hu v hv
    have hpq : p ≠ q := fun h ↦
      hne (congrArg (fun x : Fin m × Fin n ↦ s((Sum.inl x.1 : Fin m ⊕ Fin n), Sum.inr x.2)) h)
    have h0 := hcross hp hq hpq
    have hrow : p.1 ≠ q.1 := fun h ↦ by linarith [h0.1, h ▸ hpos q hq]
    have hcol : p.2 ≠ q.2 := fun h ↦ by linarith [h0.2, h ▸ hpos q hq]
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨fun h ↦ hrow (Sum.inl_injective h), by simp⟩
    · exact ⟨Sum.inl_ne_inr, by simp [h0.1]⟩
    · exact ⟨Sum.inr_ne_inl, by simp [h0.2]⟩
    · exact ⟨fun h ↦ hcol (Sum.inr_injective h), by simp⟩
  · rintro ⟨hedge, hind⟩
    refine ⟨fun p hp ↦ hedge _ ⟨p, hp, rfl⟩, fun p q hp hq hpq ↦ ?_⟩
    have hne : s((Sum.inl p.1 : Fin m ⊕ Fin n), Sum.inr p.2) ≠ s(.inl q.1, .inr q.2) :=
      (edgeOfPair_injective m n).ne hpq
    have h1 := (hind ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ hne (Sym2.mem_mk_left _ _)
      (Sym2.mem_mk_right _ _)).2
    have h2 := (hind ⟨q, hq, rfl⟩ ⟨p, hp, rfl⟩ hne.symm (Sym2.mem_mk_left _ _)
      (Sym2.mem_mk_right _ _)).2
    simp only [supportGraph_adj_inl_inr, not_lt] at h1 h2
    exact ⟨le_antisymm h1 (hA p.1 q.2), le_antisymm h2 (hA q.1 p.2)⟩

/-- Induced matching number `γ(A)` of a matrix `A`, defined as the induced matching number of its
bipartite support graph `supportGraph A`. -/
noncomputable def matrixInducedMatchingNumber {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  (supportGraph A).inducedMatchingNumber

theorem matrixInducedMatchingNumber_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixInducedMatchingNumber A = (supportGraph A).inducedMatchingNumber := by rfl

/-- For an entrywise nonnegative matrix `A`, `t ≤ γ(A)` if and only if `A` admits a matrix induced
matching of cardinality `t`. -/
theorem le_matrixInducedMatchingNumber_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) {t : ℕ} :
    t ≤ matrixInducedMatchingNumber A ↔
      ∃ Φ : Finset (Fin m × Fin n),
        Φ.card = t ∧ IsMatrixInducedMatching A (Φ : Set (Fin m × Fin n)) := by
  rw [matrixInducedMatchingNumber_def, SimpleGraph.le_inducedMatchingNumber_iff]
  constructor
  · rintro ⟨M, rfl, hM⟩
    let Φ₀ : Set (Fin m × Fin n) := { p | s((Sum.inl p.1 : Fin m ⊕ Fin n), Sum.inr p.2) ∈ M }
    let Φ : Finset (Fin m × Fin n) := Φ₀.toFinite.toFinset
    have hcoe : (Φ : Set (Fin m × Fin n)) = Φ₀ := Set.Finite.coe_toFinset _
    have himg : (Φ : Set (Fin m × Fin n)).image
        (fun p ↦ s((Sum.inl p.1 : Fin m ⊕ Fin n), Sum.inr p.2)) = M := by
      ext e
      simp only [Set.mem_image, hcoe, Set.mem_ofPred_eq, Φ₀]
      refine ⟨fun ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hp, fun heM ↦ ?_⟩
      have hedge : e ∈ (supportGraph A).edgeSet := hM.subset_edgeSet heM
      induction e using Sym2.ind with
      | _ u v =>
        rcases u with i | j <;> rcases v with i' | j'
        · simp at hedge
        · exact ⟨(i, j'), heM, rfl⟩
        · exact ⟨(i', j), by rwa [Sym2.eq_swap], Sym2.eq_swap⟩
        · simp at hedge
    refine ⟨Φ, ?_, ?_⟩
    · rw [← himg, Set.ncard_image_of_injective _ (edgeOfPair_injective m n), Set.ncard_coe_finset]
    · rw [isMatrixInducedMatching_iff_isInducedMatching_image hA, himg]; exact hM
  · rintro ⟨Φ, rfl, hΦ⟩
    refine ⟨(Φ : Set (Fin m × Fin n)).image
        (fun p ↦ s((Sum.inl p.1 : Fin m ⊕ Fin n), Sum.inr p.2)), ?_, ?_⟩
    · rw [Set.ncard_image_of_injective _ (edgeOfPair_injective m n), Set.ncard_coe_finset]
    · exact (isMatrixInducedMatching_iff_isInducedMatching_image hA _).mp hΦ

theorem IsMatrixInducedMatching.card_le_matrixInducedMatchingNumber {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsEntrywiseNonneg) {Φ : Finset (Fin m × Fin n)}
    (hΦ : IsMatrixInducedMatching A (Φ : Set (Fin m × Fin n))) :
    Φ.card ≤ matrixInducedMatchingNumber A :=
  (le_matrixInducedMatchingNumber_iff hA).mpr ⟨Φ, rfl, hΦ⟩

/-- Every entrywise nonnegative matrix admits a matrix induced matching of cardinality
`matrixInducedMatchingNumber A`. -/
theorem exists_finset_isMatrixInducedMatching_card_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsEntrywiseNonneg) :
    ∃ Φ : Finset (Fin m × Fin n),
      Φ.card = matrixInducedMatchingNumber A ∧
        IsMatrixInducedMatching A (Φ : Set (Fin m × Fin n)) :=
  (le_matrixInducedMatchingNumber_iff hA).mp le_rfl

theorem matrixInducedMatchingNumber_le_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) {t : ℕ} :
    matrixInducedMatchingNumber A ≤ t ↔
      ∀ Φ : Finset (Fin m × Fin n),
        IsMatrixInducedMatching A (Φ : Set (Fin m × Fin n)) → Φ.card ≤ t :=
  ⟨fun ht _ hΦ ↦ (hΦ.card_le_matrixInducedMatchingNumber hA).trans ht, fun hall ↦ by
    obtain ⟨Φ, hcard, hΦ⟩ := exists_finset_isMatrixInducedMatching_card_eq hA
    rw [← hcard]; exact hall Φ hΦ⟩

end SupportGraph

end Papers.arxiv_2308_07187
