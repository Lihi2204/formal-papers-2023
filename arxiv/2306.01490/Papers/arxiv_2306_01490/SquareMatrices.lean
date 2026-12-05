module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Unifying Linear Algebra",
   arXiv:2306.01490, https://arxiv.org/abs/2306.01490. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ElementaryOps
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Papers.arxiv_2306_01490.CreatingDeterminants

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Prod

/-!
# Determinants of Square Matrices

This module formalizes the core matrix-determinant theory of Section 4 of Jerzy Dydak,
*"Unifying Linear Algebra"* (`arXiv:2306.01490v1`), proved under standard Lean axioms.

By iterating the product cofactor extension `extendDet` on the coordinate spaces $\mathbb{F}^n$, we
construct the recursive determinant `paperDet` on square matrices $A \in M_n(\mathbb{F})$ (viewed as
$n$-tuples of row vectors in $\mathbb{F}^n$), establish its equivalence with `Matrix.det`, and prove
from the axiomatic theory of $n$-determinants that `paperDet` is the unique normalized
$n$-determinant on $\mathbb{F}^n$ (yielding $\dim_{\mathbb{F}}(\mathbb{F}^n) = n$). From this
characterization we derive the diagonal product formula, the scaling identity
$D(A \cdot T) = \det(A) \cdot D(T)$ for matrix action on $n$-tuples, multiplicativity
$\det(A \cdot B) = \det(A) \cdot \det(B)$, and elementary row-operation matrices bridged to
`Matrix.swapRows`, `Matrix.scaleRow`, `Matrix.addRow`, and `Matrix.transvection`.

Elementary matrix factorizations, sharp determinant formulas with counterexamples, and transpose
invariance are formalized in `Papers.«arxiv-2306.01490».ElementaryFactorizations`; row and column
cofactor expansions and $3 \times 3$ rational benchmark witnesses are formalized in
`Papers.«arxiv-2306.01490».CofactorExpansion`.

## Main declarations

* `Papers.«arxiv-2306.01490».paperDet`, `paperDet_eq_det`, `isNDeterminant_paperDet`,
  `eq_paperDet_of_isNDeterminant`, `existsUnique_isNDeterminant_fin_pi`, and `finrank_fin_pi`:
  inductive determinant on square matrices, agreement with `Matrix.det`, and unique normalized
  $n$-determinant structure on $\mathbb{F}^n$.
* `Papers.«arxiv-2306.01490».paperDet_diagonal` and `paperDet_of_isDiag`: determinant of diagonal
  matrices as the product of diagonal entries.
* `Papers.«arxiv-2306.01490».matrixTupleMul`, `matrixTupleMul_eq_mulVec`,
  `IsNDeterminant.apply_matrixTupleMul`, `matrixTupleMul_mul`, and `paperDet_mul`: left action of
  $n \times n$ matrices on $n$-tuples of vectors, determinant scaling $D(A \cdot T) = \det(A) \cdot
  D(T)$, associativity, and multiplicativity $\det(A \cdot B) = \det(A) \cdot \det(B)$.
* `Papers.«arxiv-2306.01490».ElementaryMatrix`, `ElementaryMatrix.toMatrix`,
  `ElementaryMatrix.inv`, `matrixTupleMul_interchange`, `matrixTupleMul_scale`,
  `matrixTupleMul_replace`, `toMatrix_interchange_mul`, `toMatrix_scale_mul`,
  `toMatrix_replace_mul`, and `paperDet_transpose_toMatrix`: elementary row-operation matrices,
  correspondence with elementary tuple operations and `Matrix.swapRows`/`scaleRow`/`addRow`,
  inverses of the same type, and determinants.

## Source correspondence

* Section 4 opening (`\section{Determinants of square matrices}`, lines 331–336):
  `paperDet`, `paperDet_eq_det`, `isNDeterminant_paperDet`, `paperDet_one`,
  `eq_paperDet_of_isNDeterminant`, `existsUnique_isNDeterminant_fin_pi`, `finrank_fin_pi`.
* Observation 4.1 (`\label{DiagonalObservation}`, lines 338–340): `paperDet_diagonal`,
  `paperDet_of_isDiag`.
* Matrix-tuple product & Observation 4.2 (`\label{DOfATObservation}`, lines 343–349):
  `matrixTupleMul`, `matrixTupleMul_eq_mulVec`, `IsNDeterminant.apply_matrixTupleMul`.
* Exercise 4.3 & Corollary 4.4 (lines 352–364): `matrixTupleMul_mul`, `paperDet_mul`.
* Elementary matrices & Exercise 4.5 (lines 366–375): `ElementaryMatrix`,
  `ElementaryMatrix.toMatrix`, `toMatrix_replace_eq_transvection`,
  `toMatrix_interchange_eq_swapRows`, `toMatrix_scale_eq_scaleRow`, `toMatrix_replace_eq_addRow`,
  `toMatrix_interchange_mul`, `toMatrix_scale_mul`, `toMatrix_replace_mul`,
  `matrixTupleMul_interchange`, `matrixTupleMul_scale`, `matrixTupleMul_replace`,
  `ElementaryMatrix.inv`, `toMatrix_mul_inv`, `inv_mul_toMatrix`, `paperDet_toMatrix_interchange`,
  `paperDet_toMatrix_scale`, `paperDet_toMatrix_replace`, `paperDet_transpose_toMatrix`.
-/

public section

namespace Papers.arxiv_2306_01490

open scoped Matrix

/-! ### Recursive determinant on square matrices and normalized uniqueness on $\mathbb{F}^n$ -/

section PaperDet

/-- Recursive determinant of an `n × n` matrix over a ring `F`, defined as `1` for `n = 0` and by
iterating `extendDet` along the first column of row vectors for `n + 1`. -/
def paperDet {F : Type*} [Ring F] : {n : ℕ} → Matrix (Fin n) (Fin n) F → F
  | 0, _ => 1
  | _ + 1, A => extendDet paperDet (fun i ↦ (A i 0, fun j ↦ A i j.succ))

@[simp]
theorem paperDet_zero {F : Type*} [Ring F] (A : Matrix (Fin 0) (Fin 0) F) :
    paperDet A = 1 := by
  rfl

/-- Unfolding equation for `paperDet` on `(n + 1) × (n + 1)` matrices in terms of `extendDet`. -/
theorem paperDet_succ {F : Type*} [Ring F] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) :
    paperDet A = extendDet (fun M : Fin n → Fin n → F ↦ paperDet (Matrix.of M))
      (fun i ↦ (A i 0, fun j ↦ A i j.succ)) := by
  rfl

/-- Over any commutative ring `F`, the recursive determinant `paperDet` coincides with Mathlib's
Leibniz determinant `Matrix.det`. -/
theorem paperDet_eq_det {F : Type*} [CommRing F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    paperDet A = A.det := by
  induction n with
  | zero => rw [paperDet_zero, Matrix.det_fin_zero]
  | succ n ih =>
    rw [paperDet_succ, extendDet_def, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (-1 : F) ^ (i : ℕ) * A i 0 * paperDet (A.submatrix i.succAbove Fin.succ) =
      (-1 : F) ^ (i : ℕ) * A i 0 * (A.submatrix i.succAbove Fin.succ).det
    rw [ih (A.submatrix i.succAbove Fin.succ)]

private def finSuccPiLinearEquiv {F : Type*} [Semiring F] (n : ℕ) :
    (Fin (n + 1) → F) ≃ₗ[F] F × (Fin n → F) where
  toFun x := (x 0, fun j ↦ x j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

/-- Over any field `F`, `paperDet` is an `n`-determinant on the coordinate space `Fin n → F`. -/
theorem isNDeterminant_paperDet {F : Type*} [Field F] (n : ℕ) :
    IsNDeterminant (paperDet (F := F) (n := n)) := by
  induction n with
  | zero =>
    change IsNDeterminant (fun A : Fin 0 → Fin 0 → F ↦ paperDet (Matrix.of A))
    rw [isNDeterminant_zero_iff]
    exact ⟨inferInstance, one_ne_zero⟩
  | succ n ih =>
    have ih' : IsNDeterminant (fun A : Fin n → Fin n → F ↦ paperDet (Matrix.of A)) := ih
    change IsNDeterminant (fun A : Fin (n + 1) → Fin (n + 1) → F ↦ paperDet (Matrix.of A))
    have heq : (fun A : Fin (n + 1) → Fin (n + 1) → F ↦ paperDet (Matrix.of A)) =
        compLinearEquivDet
          (extendDet (fun A : Fin n → Fin n → F ↦ paperDet (Matrix.of A)))
          (finSuccPiLinearEquiv n) := by
      ext A
      rw [compLinearEquivDet_apply]
      rfl
    rw [heq]
    exact ih'.extendDet.compLinearEquiv (finSuccPiLinearEquiv n)

/-- The recursive determinant of the `n × n` identity matrix is `1`. -/
@[simp]
theorem paperDet_one {F : Type*} [CommRing F] (n : ℕ) :
    paperDet (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  induction n with
  | zero => rw [paperDet_zero]
  | succ n ih =>
    rw [paperDet_succ]
    let v : Fin n → Fin n → F := fun k j ↦ (1 : Matrix (Fin n) (Fin n) F) k j
    have hcons :
        (fun i : Fin (n + 1) ↦
          ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i 0,
            fun j : Fin n ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i j.succ)) =
          Fin.cons (1, 0) (fun k : Fin n ↦ (0, v k)) := by
      ext i
      · refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
      · refine Fin.cases ?_ (fun k ↦ ?_) i
        · simp [(Fin.succ_ne_zero _).symm]
        · simp [v, Matrix.one_apply, Fin.succ_inj]
    rw [hcons, extendDet_cons_one_zero]
    exact ih

/-- Every `n`-determinant `D` on `Fin n → F` taking the value `1` on the identity matrix equals
`paperDet`. -/
theorem eq_paperDet_of_isNDeterminant {F : Type*} [Field F] {n : ℕ}
    {D : Matrix (Fin n) (Fin n) F → F} (hD : IsNDeterminant D)
    (hstd : D (1 : Matrix (Fin n) (Fin n) F) = 1) :
    D = paperDet (F := F) (n := n) := by
  obtain ⟨c, _, hc⟩ := exists_ne_zero_smul_of_isNDeterminant (isNDeterminant_paperDet n) hD
  have hc1 : c = 1 := by
    have hval := hc (1 : Matrix (Fin n) (Fin n) F)
    rw [hstd, paperDet_one, mul_one] at hval
    exact hval.symm
  ext A
  rw [hc A, hc1, one_mul]

/-- For every `n : ℕ`, `Fin n → F` has a unique `n`-determinant taking value `1` on the standard
ordered basis (represented as the rows of `1 : Matrix (Fin n) (Fin n) F`). -/
theorem existsUnique_isNDeterminant_fin_pi {F : Type*} [Field F] (n : ℕ) :
    ∃! D : Matrix (Fin n) (Fin n) F → F, IsNDeterminant D ∧ D 1 = 1 :=
  ⟨paperDet, ⟨isNDeterminant_paperDet n, paperDet_one n⟩,
    fun _ ⟨hD, hstd⟩ ↦ eq_paperDet_of_isNDeterminant hD hstd⟩

/-- The dimension of `Fin n → F` over `F` is `n`, derived directly from the existence of the
`n`-determinant `paperDet`. -/
theorem finrank_fin_pi {F : Type*} [Field F] (n : ℕ) :
    Module.finrank F (Fin n → F) = n :=
  (isNDeterminant_paperDet (F := F) n).finrank_eq

end PaperDet

/-! ### Determinants of diagonal matrices -/

section DiagonalMatrices

/-- The determinant of `Matrix.diagonal d` is the product of the diagonal entries `∏ i, d i`. -/
@[simp]
theorem paperDet_diagonal {F : Type*} [CommRing F] {n : ℕ} (d : Fin n → F) :
    paperDet (Matrix.diagonal d) = ∏ i : Fin n, d i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [paperDet_succ]
    let v : Fin n → Fin n → F :=
      fun k l ↦ Matrix.diagonal (fun j : Fin n ↦ d j.succ) k l
    have hcons :
        (fun i : Fin (n + 1) ↦
          (Matrix.diagonal d i 0, fun j : Fin n ↦ Matrix.diagonal d i j.succ)) =
          Fin.cons (d 0, 0) (fun k : Fin n ↦ (0, v k)) := by
      ext i
      · refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [Matrix.diagonal]
      · refine Fin.cases ?_ (fun k ↦ ?_) i
        · simp [Matrix.diagonal, (Fin.succ_ne_zero _).symm]
        · simp [v, Matrix.diagonal, Fin.succ_inj]
    rw [hcons, extendDet_cons_zero]
    change d 0 * paperDet (Matrix.diagonal fun j : Fin n ↦ d j.succ) = ∏ i : Fin (n + 1), d i
    rw [ih, Fin.prod_univ_succ]

/-- If `A` is a diagonal square matrix (`A.IsDiag`), then `paperDet A` equals the product of its
diagonal entries `∏ i, A i i`. -/
theorem paperDet_of_isDiag {F : Type*} [CommRing F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : A.IsDiag) : paperDet A = ∏ i : Fin n, A i i := by
  conv_lhs => rw [← hA.diagonal_diag]
  rw [paperDet_diagonal]
  rfl

end DiagonalMatrices

/-! ### Matrix action on $n$-tuples and multiplicativity of determinants -/

section MatrixTupleAction

/-- Left action of an `n × n` matrix `A` over `F` on an `n`-tuple `T : Fin n → V` of vectors in an
`F`-module `V`, sending index `i` to `∑ j, A i j • T j`. -/
def matrixTupleMul {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (T : Fin n → V) : Fin n → V :=
  fun i ↦ ∑ j : Fin n, A i j • T j

theorem matrixTupleMul_def {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (T : Fin n → V) :
    matrixTupleMul A T = fun i ↦ ∑ j : Fin n, A i j • T j := by
  rfl

@[simp, grind =]
theorem matrixTupleMul_apply {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (T : Fin n → V) (i : Fin n) :
    matrixTupleMul A T i = ∑ j : Fin n, A i j • T j := by
  rfl

/-- Acting by the identity matrix leaves every `n`-tuple `T` unchanged. -/
@[simp]
theorem matrixTupleMul_one {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] {n : ℕ}
    (T : Fin n → V) : matrixTupleMul (1 : Matrix (Fin n) (Fin n) F) T = T := by
  ext i
  simp [Matrix.one_apply]

/-- When `V = Fin n → F` so `B : Matrix (Fin n) (Fin n) F` is a tuple of row vectors,
`matrixTupleMul A B` coincides with matrix multiplication `A * B`. -/
theorem matrixTupleMul_eq_mul {F : Type*} [Semiring F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    Matrix.of (matrixTupleMul A (fun i j ↦ B i j)) = A * B := by
  ext i k
  rw [Matrix.of_apply, matrixTupleMul_apply, Matrix.mul_apply, Finset.sum_apply]
  rfl

/-- When `V = F`, the matrix-tuple action `matrixTupleMul A v` coincides with Mathlib's
matrix-vector product `A *ᵥ v`. -/
theorem matrixTupleMul_eq_mulVec {F : Type*} [CommSemiring F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F) :
    matrixTupleMul A v = A *ᵥ v := by
  ext i
  simp [matrixTupleMul_apply, Matrix.mulVec, dotProduct]

private def tupleLinearCombination {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {n : ℕ} (T : Fin n → V) : (Fin n → F) →ₗ[F] V where
  toFun r := ∑ j : Fin n, r j • T j
  map_add' r s := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c r := by simp [Finset.smul_sum, mul_smul]

/-- For any `n`-determinant `D` on `V`, `n × n` matrix `A`, and `n`-tuple `T : Fin n → V`,
`D (matrixTupleMul A T) = paperDet A * D T`. -/
theorem IsNDeterminant.apply_matrixTupleMul {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} {D : (Fin n → V) → F} (hD : IsNDeterminant D) (A : Matrix (Fin n) (Fin n) F)
    (T : Fin n → V) :
    D (matrixTupleMul A T) = paperDet A * D T := by
  let L : (Fin n → F) [⋀^Fin n]→ₗ[F] F :=
    hD.toAlternatingMap.compLinearMap (tupleLinearCombination T)
  have hL : ∀ M : Fin n → Fin n → F, L M = D (matrixTupleMul (Matrix.of M) T) := fun M ↦ by
    rw [AlternatingMap.compLinearMap_apply, hD.coe_toAlternatingMap]
    rfl
  have hpdet : IsNDeterminant (fun M : Fin n → Fin n → F ↦ paperDet (Matrix.of M)) :=
    isNDeterminant_paperDet n
  obtain ⟨c, hc⟩ := exists_smul_of_isNDeterminant_of_alternatingMap hpdet L
  have hc_eq : c = D T := by
    let I : Fin n → Fin n → F := fun i j ↦ (1 : Matrix (Fin n) (Fin n) F) i j
    have h1 := hc I
    have hI : Matrix.of I = (1 : Matrix (Fin n) (Fin n) F) := rfl
    rw [hL I, hI, matrixTupleMul_one, paperDet_one, mul_one] at h1
    exact h1.symm
  let A₀ : Fin n → Fin n → F := fun i j ↦ A i j
  have hA₀ : Matrix.of A₀ = A := rfl
  have hres := hc A₀
  rw [hL A₀, hA₀, hc_eq, mul_comm] at hres
  exact hres

/-- Associativity of matrix multiplication with the left action on `n`-tuples:
`(A * B) · T = A · (B · T)`. -/
@[simp]
theorem matrixTupleMul_mul {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) (T : Fin n → V) :
    matrixTupleMul (A * B) T = matrixTupleMul A (matrixTupleMul B T) := by
  ext i
  simp only [matrixTupleMul_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- Multiplicativity of determinants of square matrices over a field:
`paperDet (A * B) = paperDet A * paperDet B`. -/
theorem paperDet_mul {F : Type*} [Field F] {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    paperDet (A * B) = paperDet A * paperDet B := by
  let I : Fin n → Fin n → F := fun i j ↦ (1 : Matrix (Fin n) (Fin n) F) i j
  have hmulI : ∀ M : Matrix (Fin n) (Fin n) F, Matrix.of (matrixTupleMul M I) = M := fun M ↦ by
    rw [matrixTupleMul_eq_mul M (1 : Matrix (Fin n) (Fin n) F), Matrix.mul_one]
  calc
    paperDet (A * B)
      = paperDet (Matrix.of (matrixTupleMul (A * B) I)) := by rw [hmulI (A * B)]
    _ = paperDet (Matrix.of (matrixTupleMul A (matrixTupleMul B I))) := by
          rw [matrixTupleMul_mul]
    _ = paperDet A * paperDet (Matrix.of (matrixTupleMul B I)) :=
          (isNDeterminant_paperDet n).apply_matrixTupleMul A (matrixTupleMul B I)
    _ = paperDet A * paperDet B := by rw [hmulI B]

end MatrixTupleAction

/-! ### Elementary matrices, tuple operations, inverses, and determinants -/

section ElementaryMatrices

/-- Formal syntax for the three types of `n × n` elementary row-operation matrices over `F`:
interchanging two distinct rows, scaling a row by a nonzero scalar, and adding a scalar multiple of
one row to another distinct row. -/
inductive ElementaryMatrix (n : ℕ) (F : Type*) [Zero F] : Type _
  | interchange (i j : Fin n) (hij : i ≠ j)
  | scale (i : Fin n) (c : F) (hc : c ≠ 0)
  | replace (i j : Fin n) (hij : i ≠ j) (c : F)

/-- Realizes an `ElementaryMatrix n F` as an `n × n` matrix by applying the corresponding
elementary row operation to the `n × n` identity matrix. -/
def ElementaryMatrix.toMatrix {n : ℕ} {F : Type*} [Semiring F] :
    ElementaryMatrix n F → Matrix (Fin n) (Fin n) F
  | .interchange i j _ => (1 : Matrix (Fin n) (Fin n) F).submatrix (Equiv.swap i j) id
  | .scale i c _ =>
      Matrix.updateRow (1 : Matrix (Fin n) (Fin n) F) i (c • (1 : Matrix (Fin n) (Fin n) F) i)
  | .replace i j _ c =>
      Matrix.updateRow (1 : Matrix (Fin n) (Fin n) F) i
        ((1 : Matrix (Fin n) (Fin n) F) i + c • (1 : Matrix (Fin n) (Fin n) F) j)

theorem ElementaryMatrix.toMatrix_interchange {n : ℕ} {F : Type*} [Semiring F]
    (i j : Fin n) (hij : i ≠ j) :
    (ElementaryMatrix.interchange i j hij (F := F)).toMatrix =
      (1 : Matrix (Fin n) (Fin n) F).submatrix (Equiv.swap i j) id := by
  rfl

theorem ElementaryMatrix.toMatrix_scale {n : ℕ} {F : Type*} [Semiring F]
    (i : Fin n) (c : F) (hc : c ≠ 0) :
    (ElementaryMatrix.scale i c hc).toMatrix =
      Matrix.updateRow (1 : Matrix (Fin n) (Fin n) F) i (c • (1 : Matrix (Fin n) (Fin n) F) i) := by
  rfl

theorem ElementaryMatrix.toMatrix_replace {n : ℕ} {F : Type*} [Semiring F]
    (i j : Fin n) (hij : i ≠ j) (c : F) :
    (ElementaryMatrix.replace i j hij c).toMatrix =
      Matrix.updateRow (1 : Matrix (Fin n) (Fin n) F) i
        ((1 : Matrix (Fin n) (Fin n) F) i + c • (1 : Matrix (Fin n) (Fin n) F) j) := by
  rfl

/-- An elementary row-replacement matrix coincides with Mathlib's transvection matrix
`Matrix.transvection i j c`. -/
theorem toMatrix_replace_eq_transvection {n : ℕ} {F : Type*} [CommRing F]
    (i j : Fin n) (hij : i ≠ j) (c : F) :
    (ElementaryMatrix.replace i j hij c).toMatrix = Matrix.transvection i j c := by
  rw [ElementaryMatrix.toMatrix_replace, Matrix.updateRow_eq_transvection]

/-- An elementary row-interchange matrix equals `(1 : Matrix (Fin n) (Fin n) F).swapRows i j`. -/
theorem toMatrix_interchange_eq_swapRows {n : ℕ} {F : Type*} [Semiring F]
    (i j : Fin n) (hij : i ≠ j) :
    (ElementaryMatrix.interchange i j hij (F := F)).toMatrix =
      (1 : Matrix (Fin n) (Fin n) F).swapRows i j := by
  rw [ElementaryMatrix.toMatrix_interchange, Matrix.swapRows_def]

/-- Over a field, an elementary row-scaling matrix equals
`(1 : Matrix (Fin n) (Fin n) F).scaleRow (Units.mk0 c hc) i`. -/
theorem toMatrix_scale_eq_scaleRow {n : ℕ} {F : Type*} [Field F]
    (i : Fin n) (c : F) (hc : c ≠ 0) :
    (ElementaryMatrix.scale i c hc).toMatrix =
      (1 : Matrix (Fin n) (Fin n) F).scaleRow (Units.mk0 c hc) i := by
  rw [ElementaryMatrix.toMatrix_scale, Matrix.scaleRow_def]
  rfl

/-- An elementary row-replacement matrix equals `(1 : Matrix (Fin n) (Fin n) F).addRow c j i`. -/
theorem toMatrix_replace_eq_addRow {n : ℕ} {F : Type*} [Semiring F]
    (i j : Fin n) (hij : i ≠ j) (c : F) :
    (ElementaryMatrix.replace i j hij c).toMatrix =
      (1 : Matrix (Fin n) (Fin n) F).addRow c j i := by
  rw [ElementaryMatrix.toMatrix_replace, Matrix.addRow_def]

/-- Left-multiplying `A` by an elementary row-interchange matrix computes `A.swapRows i j`. -/
theorem toMatrix_interchange_mul {n : ℕ} {F : Type*} [Semiring F]
    (i j : Fin n) (hij : i ≠ j) (A : Matrix (Fin n) (Fin n) F) :
    (ElementaryMatrix.interchange i j hij (F := F)).toMatrix * A = A.swapRows i j := by
  ext a b
  rw [ElementaryMatrix.toMatrix_interchange, Matrix.mul_apply, Matrix.swapRows_apply]
  simp [Matrix.one_apply]

/-- Left-multiplying `A` by an elementary row-scaling matrix computes
`A.scaleRow (Units.mk0 c hc) i`. -/
theorem toMatrix_scale_mul {n : ℕ} {F : Type*} [Field F]
    (i : Fin n) (c : F) (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) F) :
    (ElementaryMatrix.scale i c hc).toMatrix * A = A.scaleRow (Units.mk0 c hc) i := by
  ext a b
  rw [ElementaryMatrix.toMatrix_scale, Matrix.mul_apply, Matrix.scaleRow_def]
  rcases eq_or_ne a i with rfl | hai
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply, hai]

/-- Left-multiplying `A` by an elementary row-replacement matrix computes `A.addRow c j i`. -/
theorem toMatrix_replace_mul {n : ℕ} {F : Type*} [Semiring F]
    (i j : Fin n) (hij : i ≠ j) (c : F) (A : Matrix (Fin n) (Fin n) F) :
    (ElementaryMatrix.replace i j hij c).toMatrix * A = A.addRow c j i := by
  ext a b
  rw [ElementaryMatrix.toMatrix_replace, Matrix.mul_apply, Matrix.addRow_def]
  rcases eq_or_ne a i with rfl | hai
  · simp [Matrix.one_apply, add_mul, Finset.sum_add_distrib]
  · simp [Matrix.one_apply, hai]

/-- Multiplying an `n`-tuple `T` on the left by an elementary row-interchange matrix performs
`tupleInterchange i j T`. -/
@[simp]
theorem matrixTupleMul_interchange {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {n : ℕ} (i j : Fin n) (hij : i ≠ j) (T : Fin n → V) :
    matrixTupleMul (ElementaryMatrix.interchange i j hij (F := F)).toMatrix T =
      tupleInterchange i j T := by
  ext k
  rw [ElementaryMatrix.toMatrix_interchange, matrixTupleMul_apply, tupleInterchange_apply]
  simp [Matrix.one_apply]

/-- Multiplying an `n`-tuple `T` on the left by an elementary row-scaling matrix performs
`tupleScale i c T`. -/
@[simp]
theorem matrixTupleMul_scale {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] {n : ℕ}
    (i : Fin n) (c : F) (hc : c ≠ 0) (T : Fin n → V) :
    matrixTupleMul (ElementaryMatrix.scale i c hc).toMatrix T = tupleScale i c T := by
  ext k
  rw [ElementaryMatrix.toMatrix_scale, matrixTupleMul_apply, tupleScale_apply]
  rcases eq_or_ne k i with rfl | hki
  · simp [Matrix.one_apply]
  · simp [hki, Matrix.one_apply]

/-- Multiplying an `n`-tuple `T` on the left by an elementary row-replacement matrix performs
`tupleReplace i j c T`. -/
@[simp]
theorem matrixTupleMul_replace {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : F) (T : Fin n → V) :
    matrixTupleMul (ElementaryMatrix.replace i j hij c).toMatrix T = tupleReplace i j c T := by
  ext k
  rw [ElementaryMatrix.toMatrix_replace, matrixTupleMul_apply, tupleReplace_apply]
  rcases eq_or_ne k i with rfl | hki
  · simp [Matrix.one_apply, add_smul, Finset.sum_add_distrib]
  · simp [hki, Matrix.one_apply]

/-- Formal inverse of an elementary matrix over a field `F`, belonging to the same elementary-matrix
family (`interchange`, `scale`, or `replace`). -/
def ElementaryMatrix.inv {n : ℕ} {F : Type*} [Field F] :
    ElementaryMatrix n F → ElementaryMatrix n F
  | .interchange i j hij => .interchange i j hij
  | .scale i c hc => .scale i c⁻¹ (inv_ne_zero hc)
  | .replace i j hij c => .replace i j hij (-c)

theorem ElementaryMatrix.inv_interchange {n : ℕ} {F : Type*} [Field F]
    (i j : Fin n) (hij : i ≠ j) :
    (ElementaryMatrix.interchange i j hij (F := F)).inv = .interchange i j hij := by
  rfl

theorem ElementaryMatrix.inv_scale {n : ℕ} {F : Type*} [Field F]
    (i : Fin n) (c : F) (hc : c ≠ 0) :
    (ElementaryMatrix.scale i c hc).inv = .scale i c⁻¹ (inv_ne_zero hc) := by
  rfl

theorem ElementaryMatrix.inv_replace {n : ℕ} {F : Type*} [Field F]
    (i j : Fin n) (hij : i ≠ j) (c : F) :
    (ElementaryMatrix.replace i j hij c).inv = .replace i j hij (-c) := by
  rfl

@[simp]
theorem ElementaryMatrix.inv_inv {n : ℕ} {F : Type*} [Field F] (E : ElementaryMatrix n F) :
    E.inv.inv = E := by
  cases E with
  | interchange i j hij => rfl
  | scale i c hc => simp [ElementaryMatrix.inv_scale]
  | replace i j hij c => simp [ElementaryMatrix.inv_replace]

/-- Right-multiplying an elementary matrix by its elementary inverse yields the identity matrix. -/
@[simp]
theorem toMatrix_mul_inv {n : ℕ} {F : Type*} [Field F] (E : ElementaryMatrix n F) :
    E.toMatrix * E.inv.toMatrix = 1 := by
  let I : Fin n → Fin n → F := fun a b ↦ (1 : Matrix (Fin n) (Fin n) F) a b
  have hI : ∀ M : ElementaryMatrix n F, M.toMatrix = Matrix.of (matrixTupleMul M.toMatrix I) :=
    fun M ↦ by
      rw [matrixTupleMul_eq_mul M.toMatrix (1 : Matrix (Fin n) (Fin n) F), Matrix.mul_one]
  rw [← matrixTupleMul_eq_mul]
  have hinv : (fun a b ↦ E.inv.toMatrix a b) = matrixTupleMul E.inv.toMatrix I := by
    ext a b
    exact congr_fun (congr_fun (hI E.inv) a) b
  rw [hinv]
  cases E with
  | interchange i j hij =>
    rw [ElementaryMatrix.inv_interchange, matrixTupleMul_interchange, matrixTupleMul_interchange]
    ext a b
    rw [Matrix.of_apply, tupleInterchange_apply, tupleInterchange_apply, Equiv.swap_apply_self]
  | scale i c hc =>
    rw [ElementaryMatrix.inv_scale, matrixTupleMul_scale, matrixTupleMul_scale]
    ext a b
    rcases eq_or_ne a i with rfl | hai
    · simp [tupleScale_apply, smul_smul, mul_inv_cancel₀ hc, I]
    · simp [tupleScale_apply, hai, I]
  | replace i j hij c =>
    rw [ElementaryMatrix.inv_replace, matrixTupleMul_replace, matrixTupleMul_replace]
    ext a b
    rcases eq_or_ne a i with rfl | hai
    · simp [tupleReplace_apply, hij.symm, I]
    · simp [tupleReplace_apply, hai, I]

/-- Left-multiplying an elementary matrix by its elementary inverse yields the identity matrix. -/
@[simp]
theorem inv_mul_toMatrix {n : ℕ} {F : Type*} [Field F] (E : ElementaryMatrix n F) :
    E.inv.toMatrix * E.toMatrix = 1 := by
  simpa using toMatrix_mul_inv E.inv

/-- An elementary row-interchange matrix has determinant `-1`. -/
@[simp]
theorem paperDet_toMatrix_interchange {n : ℕ} {F : Type*} [Field F]
    (i j : Fin n) (hij : i ≠ j) :
    paperDet (ElementaryMatrix.interchange i j hij (F := F)).toMatrix = -1 := by
  let I : Fin n → Fin n → F := fun a b ↦ (1 : Matrix (Fin n) (Fin n) F) a b
  have h1 : (ElementaryMatrix.interchange i j hij (F := F)).toMatrix =
      Matrix.of (tupleInterchange i j I) := by
    rw [← matrixTupleMul_interchange (F := F) i j hij I,
      matrixTupleMul_eq_mul _ (1 : Matrix (Fin n) (Fin n) F), Matrix.mul_one]
  have hpdet : IsNDeterminant (fun M : Fin n → Fin n → F ↦ paperDet (Matrix.of M)) :=
    isNDeterminant_paperDet n
  rw [h1]
  exact (hpdet.apply_tupleInterchange hij I).trans (congr_arg Neg.neg (paperDet_one n))

/-- An elementary row-scaling matrix with scalar `c` has determinant `c`. -/
@[simp]
theorem paperDet_toMatrix_scale {n : ℕ} {F : Type*} [Field F]
    (i : Fin n) (c : F) (hc : c ≠ 0) :
    paperDet (ElementaryMatrix.scale i c hc).toMatrix = c := by
  let I : Fin n → Fin n → F := fun a b ↦ (1 : Matrix (Fin n) (Fin n) F) a b
  have h1 : (ElementaryMatrix.scale i c hc).toMatrix =
      Matrix.of (tupleScale (F := F) i c I) := by
    rw [← matrixTupleMul_scale (F := F) i c hc I,
      matrixTupleMul_eq_mul _ (1 : Matrix (Fin n) (Fin n) F), Matrix.mul_one]
  have hpdet : IsNDeterminant (fun M : Fin n → Fin n → F ↦ paperDet (Matrix.of M)) :=
    isNDeterminant_paperDet n
  rw [h1]
  exact (hpdet.apply_tupleScale i c I).trans
    (by change c * paperDet (1 : Matrix (Fin n) (Fin n) F) = c; rw [paperDet_one, mul_one])

/-- An elementary row-replacement matrix has determinant `1`. -/
@[simp]
theorem paperDet_toMatrix_replace {n : ℕ} {F : Type*} [Field F]
    (i j : Fin n) (hij : i ≠ j) (c : F) :
    paperDet (ElementaryMatrix.replace i j hij c).toMatrix = 1 := by
  let I : Fin n → Fin n → F := fun a b ↦ (1 : Matrix (Fin n) (Fin n) F) a b
  have h1 : (ElementaryMatrix.replace i j hij c).toMatrix =
      Matrix.of (tupleReplace (F := F) i j c I) := by
    rw [← matrixTupleMul_replace (F := F) i j hij c I,
      matrixTupleMul_eq_mul _ (1 : Matrix (Fin n) (Fin n) F), Matrix.mul_one]
  have hpdet : IsNDeterminant (fun M : Fin n → Fin n → F ↦ paperDet (Matrix.of M)) :=
    isNDeterminant_paperDet n
  rw [h1]
  exact (hpdet.apply_tupleReplace hij c I).trans (paperDet_one n)

/-- Every elementary matrix has the same determinant as its transpose. -/
theorem paperDet_transpose_toMatrix {n : ℕ} {F : Type*} [Field F] (E : ElementaryMatrix n F) :
    paperDet E.toMatrixᵀ = paperDet E.toMatrix := by
  cases E with
  | interchange i j hij =>
    have hsymm : (ElementaryMatrix.interchange i j hij (F := F)).toMatrixᵀ =
        (ElementaryMatrix.interchange i j hij (F := F)).toMatrix := by
      ext a b
      rw [Matrix.transpose_apply, ElementaryMatrix.toMatrix_interchange]
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      have hiff : Equiv.swap i j b = a ↔ Equiv.swap i j a = b :=
        ⟨fun h ↦ by rw [← h, Equiv.swap_apply_self], fun h ↦ by rw [← h, Equiv.swap_apply_self]⟩
      simp [hiff]
    rw [hsymm]
  | scale i c hc =>
    have hsymm : (ElementaryMatrix.scale i c hc).toMatrixᵀ =
        (ElementaryMatrix.scale i c hc).toMatrix := by
      ext a b
      rw [Matrix.transpose_apply, ElementaryMatrix.toMatrix_scale]
      rcases eq_or_ne a b with rfl | hab
      · simp
      · rcases eq_or_ne b i with rfl | hbi
        · simp [hab, hab.symm]
        · rcases eq_or_ne a i with rfl | hai
          · simp [hab, hab.symm]
          · simp [hai, hbi, hab, hab.symm]
    rw [hsymm]
  | replace i j hij c =>
    have htr : (ElementaryMatrix.replace i j hij c).toMatrixᵀ =
        (ElementaryMatrix.replace j i hij.symm c).toMatrix := by
      rw [toMatrix_replace_eq_transvection, toMatrix_replace_eq_transvection]
      ext a b
      rw [Matrix.transpose_apply]
      change (1 : Matrix (Fin n) (Fin n) F) b a + Matrix.single i j c b a =
        (1 : Matrix (Fin n) (Fin n) F) a b + Matrix.single j i c a b
      simp [Matrix.one_apply, Matrix.single, eq_comm, and_comm]
    rw [htr, paperDet_toMatrix_replace, paperDet_toMatrix_replace]

end ElementaryMatrices

end Papers.arxiv_2306_01490
