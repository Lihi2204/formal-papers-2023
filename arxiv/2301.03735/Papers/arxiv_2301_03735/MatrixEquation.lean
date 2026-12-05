module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Yuji
Kobayashi and Sin-Ei Takahasi, "Multipliers and weak multipliers of algebras", arXiv:2301.03735
(v1), https://arxiv.org/abs/2301.03735v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_03735/README.md. -/

public import Papers.arxiv_2301_03735.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Data.Fintype.BigOperators

/-!
# Linear Multipliers and the Multiplication-Table Matrix Equation

This module formalizes Section 4 of Yuji Kobayashi and Sin-Ei Takahasi,
*Multipliers and weak multipliers of algebras* (`arXiv:2301.03735v1`):

- **Lemma 4.1 (`isWeakMultiplier_iff_basis`, `isMultiplier_iff_basis`)**: for an algebra $A$ with
  basis $E = \{e_i\}$, a linear map $T$ is a weak multiplier iff $e_i T(e_j) = T(e_i) e_j$ for
  all $i, j$, and a multiplier iff $T(e_i e_j) = e_i T(e_j) = T(e_i) e_j$ for all $i, j$.
- **Multiplication table & broadcasting**: $\mathbf{A} = (e_i e_j)_{i,j}$ (`mulTable`),
  matrix-algebra actions $\mathbf{A} T$ (`mulTableRightAct`) and $T^t \mathbf{A}$
  (`mulTableLeftAct`), and componentwise broadcasting $T(\mathbf{A}) = (T(e_i e_j))_{i,j}$
  (`mulTableMap`).
- **Theorem 4.2 (`isWeakMultiplier_iff_matrix_eq`, `isMultiplier_iff_matrix_eq`)**:
  $T \in LM'(A) \iff \mathbf{A} T = T^t \mathbf{A}$, and
  $T \in LM(A) \iff T(\mathbf{A}) = \mathbf{A} T = T^t \mathbf{A}$.

## Main declarations

- `Papers.arxiv_2301_03735.mulTable`, `Papers.arxiv_2301_03735.mulTableMap`,
  `Papers.arxiv_2301_03735.mulTableRightAct`, `Papers.arxiv_2301_03735.mulTableLeftAct`
- `Papers.arxiv_2301_03735.isWeakMultiplier_iff_basis`,
  `Papers.arxiv_2301_03735.isMultiplier_iff_basis`,
  `Papers.arxiv_2301_03735.isWeakMultiplier_iff_matrix_eq`,
  `Papers.arxiv_2301_03735.isMultiplier_iff_matrix_eq`

## Source correspondence

- `main.tex` (`arXiv:2301.03735v1`):
  - Section 4, Lemma 4.1: `isWeakMultiplier_iff_basis`, `isMultiplier_iff_basis`
  - Section 4, Equations (16)–(21): `mulTable`, `mulTableMap`, `mulTableRightAct`,
    `mulTableLeftAct`, `mulTableRightAct_toMatrix_apply`,
    `mulTableLeftAct_transpose_toMatrix_apply`
  - Section 4, Theorem 4.2: `isWeakMultiplier_iff_matrix_eq`, `isMultiplier_iff_matrix_eq`

## Formalization Notes

None for Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2301_03735

section BasisChar

variable {K A ι : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Lemma 4.1 (weak multipliers): A $K$-linear map $T$ on an algebra $A$ with basis $E$ is a weak
multiplier iff $e_i T(e_j) = T(e_i) e_j$ for all basis elements $e_i, e_j$. -/
theorem isWeakMultiplier_iff_basis (E : Module.Basis ι K A) (T : Module.End K A) :
    IsWeakMultiplier T ↔ ∀ i j : ι, E i * T (E j) = T (E i) * E j := by
  constructor
  · intro hT i j
    exact hT (E i) (E j)
  · intro hE x y
    have hx : x = (E.repr x).sum fun i c ↦ c • E i := by
      simpa [Finsupp.linearCombination_apply] using (E.linearCombination_repr x).symm
    have hy : y = (E.repr y).sum fun j d ↦ d • E j := by
      simpa [Finsupp.linearCombination_apply] using (E.linearCombination_repr y).symm
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    simp only [Finsupp.sum, map_sum, map_smul]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, hE i j,
      smul_comm ((E.repr x) i)]

/-- Lemma 4.1 (multipliers): A $K$-linear map $T$ on an algebra $A$ with basis $E$ is a multiplier
iff $T(e_i e_j) = e_i T(e_j) = T(e_i) e_j$ for all basis elements $e_i, e_j$. -/
theorem isMultiplier_iff_basis (E : Module.Basis ι K A) (T : Module.End K A) :
    IsMultiplier T ↔ ∀ i j : ι, E i * T (E j) = T (E i * E j) ∧ T (E i * E j) = T (E i) * E j := by
  constructor
  · intro hT i j
    exact hT (E i) (E j)
  · intro hE x y
    have hx : x = ∑ i ∈ (E.repr x).support, (E.repr x) i • E i := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (E.linearCombination_repr x).symm
    have hy : y = ∑ j ∈ (E.repr y).support, (E.repr y) j • E j := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (E.linearCombination_repr y).symm
    constructor
    · calc
        x * T y =
            ∑ i ∈ (E.repr x).support, ∑ j ∈ (E.repr y).support,
              (E.repr x) i • (E.repr y) j • (E i * T (E j)) := by
          conv_lhs => rw [hx, hy]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_mul_assoc, mul_smul_comm]
        _ = ∑ i ∈ (E.repr x).support, ∑ j ∈ (E.repr y).support,
              (E.repr x) i • (E.repr y) j • T (E i * E j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(hE i j).1]
        _ = T (x * y) := by
          conv_rhs => rw [hx, hy]
          rw [Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
    · calc
        T (x * y) =
            ∑ i ∈ (E.repr x).support, ∑ j ∈ (E.repr y).support,
              (E.repr x) i • (E.repr y) j • T (E i * E j) := by
          conv_lhs => rw [hx, hy]
          rw [Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
        _ = ∑ i ∈ (E.repr x).support, ∑ j ∈ (E.repr y).support,
              (E.repr x) i • (E.repr y) j • (T (E i) * E j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(hE i j).2]
        _ = T x * y := by
          conv_rhs => rw [hx, hy]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_mul_assoc, mul_smul_comm]

end BasisChar

section TableOps

/-- The multiplication table $\mathbf{A} = (e_i e_j)_{i,j}$ of $A$ with respect to basis $E$. -/
noncomputable def mulTable {K A ι : Type*} [Semiring K] [AddCommMonoid A] [Mul A] [Module K A]
    (E : Module.Basis ι K A) : Matrix ι ι A :=
  Matrix.of fun i j ↦ E i * E j

theorem mulTable_def {K A ι : Type*} [Semiring K] [AddCommMonoid A] [Mul A] [Module K A]
    (E : Module.Basis ι K A) : mulTable E = Matrix.of fun i j ↦ E i * E j := rfl

@[simp, grind =]
theorem mulTable_apply {K A ι : Type*} [Semiring K] [AddCommMonoid A] [Mul A] [Module K A]
    (E : Module.Basis ι K A) (i j : ι) : mulTable E i j = E i * E j := rfl

/-- Componentwise application (broadcasting) $T(\mathbf{B}) = (T(b_{ij}))_{i,j}$ of a map $T$ to an
$A$-valued matrix $\mathbf{B}$. -/
def mulTableMap {A ι : Type*} (T : A → A) (B : Matrix ι ι A) : Matrix ι ι A :=
  Matrix.of fun i j ↦ T (B i j)

theorem mulTableMap_def {A ι : Type*} (T : A → A) (B : Matrix ι ι A) :
    mulTableMap T B = Matrix.of fun i j ↦ T (B i j) := rfl

@[simp, grind =]
theorem mulTableMap_apply {A ι : Type*} (T : A → A) (B : Matrix ι ι A) (i j : ι) :
    mulTableMap T B i j = T (B i j) := rfl

/-- Right action $\mathbf{B} M$ of a scalar matrix $M \in M_n(K)$ on an $A$-valued matrix
$\mathbf{B} \in M_n(A)$, with $(i,j)$-entry $\sum_k M_{kj} \cdot B_{ik}$. -/
def mulTableRightAct {K A ι : Type*} [AddCommMonoid A] [SMul K A] [Fintype ι]
    (B : Matrix ι ι A) (M : Matrix ι ι K) : Matrix ι ι A :=
  Matrix.of fun i j ↦ ∑ k : ι, M k j • B i k

theorem mulTableRightAct_def {K A ι : Type*} [AddCommMonoid A] [SMul K A] [Fintype ι]
    (B : Matrix ι ι A) (M : Matrix ι ι K) :
    mulTableRightAct B M = Matrix.of fun i j ↦ ∑ k : ι, M k j • B i k := rfl

@[simp, grind =]
theorem mulTableRightAct_apply {K A ι : Type*} [AddCommMonoid A] [SMul K A] [Fintype ι]
    (B : Matrix ι ι A) (M : Matrix ι ι K) (i j : ι) :
    mulTableRightAct B M i j = ∑ k : ι, M k j • B i k := rfl

/-- Left action $M \mathbf{B}$ of a scalar matrix $M \in M_n(K)$ on an $A$-valued matrix
$\mathbf{B} \in M_n(A)$, with $(i,j)$-entry $\sum_k M_{ik} \cdot B_{kj}$. -/
def mulTableLeftAct {K A ι : Type*} [AddCommMonoid A] [SMul K A] [Fintype ι]
    (M : Matrix ι ι K) (B : Matrix ι ι A) : Matrix ι ι A :=
  Matrix.of fun i j ↦ ∑ k : ι, M i k • B k j

theorem mulTableLeftAct_def {K A ι : Type*} [AddCommMonoid A] [SMul K A] [Fintype ι]
    (M : Matrix ι ι K) (B : Matrix ι ι A) :
    mulTableLeftAct M B = Matrix.of fun i j ↦ ∑ k : ι, M i k • B k j := rfl

@[simp, grind =]
theorem mulTableLeftAct_apply {K A ι : Type*} [AddCommMonoid A] [SMul K A] [Fintype ι]
    (M : Matrix ι ι K) (B : Matrix ι ι A) (i j : ι) :
    mulTableLeftAct M B i j = ∑ k : ι, M i k • B k j := rfl

end TableOps

section MatrixEqThms

variable {K A ι : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [Fintype ι] [DecidableEq ι]

/-- Entrywise identity $(\mathbf{A} T)_{ij} = e_i T(e_j)$ (equation (20) of Section 4). -/
theorem mulTableRightAct_toMatrix_apply [SMulCommClass K A A]
    (E : Module.Basis ι K A) (T : Module.End K A) (i j : ι) :
    mulTableRightAct (mulTable E) (LinearMap.toMatrix E E T) i j = E i * T (E j) := by
  simp only [mulTableRightAct_apply, mulTable_apply, LinearMap.toMatrix_apply]
  have hTj : T (E j) = ∑ k : ι, E.repr (T (E j)) k • E k := (E.sum_repr (T (E j))).symm
  conv_rhs => rw [hTj]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm]

/-- Entrywise identity $(T^t \mathbf{A})_{ij} = T(e_i) e_j$ (equation (21) of Section 4). -/
theorem mulTableLeftAct_transpose_toMatrix_apply [IsScalarTower K A A]
    (E : Module.Basis ι K A) (T : Module.End K A) (i j : ι) :
    mulTableLeftAct (LinearMap.toMatrix E E T).transpose (mulTable E) i j =
      T (E i) * E j := by
  simp only [mulTableLeftAct_apply, Matrix.transpose_apply, mulTable_apply,
    LinearMap.toMatrix_apply]
  have hTi : T (E i) = ∑ k : ι, E.repr (T (E i)) k • E k := (E.sum_repr (T (E i))).symm
  conv_rhs => rw [hTi]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_assoc]

variable [IsScalarTower K A A] [SMulCommClass K A A]

/-- Theorem 4.2 (weak multipliers): A linear map $T$ is a weak multiplier iff its matrix in basis
$E$ satisfies $\mathbf{A} T = T^t \mathbf{A}$. -/
theorem isWeakMultiplier_iff_matrix_eq (E : Module.Basis ι K A) (T : Module.End K A) :
    IsWeakMultiplier T ↔
      mulTableRightAct (mulTable E) (LinearMap.toMatrix E E T) =
        mulTableLeftAct (LinearMap.toMatrix E E T).transpose (mulTable E) := by
  rw [isWeakMultiplier_iff_basis E T]
  constructor
  · intro h
    ext i j
    rw [mulTableRightAct_toMatrix_apply, mulTableLeftAct_transpose_toMatrix_apply]
    exact h i j
  · intro h i j
    have hij := congrFun (congrFun h i) j
    rwa [mulTableRightAct_toMatrix_apply, mulTableLeftAct_transpose_toMatrix_apply] at hij

/-- Theorem 4.2 (multipliers): A linear map $T$ is a multiplier iff its matrix in basis $E$
satisfies $T(\mathbf{A}) = \mathbf{A} T = T^t \mathbf{A}$. -/
theorem isMultiplier_iff_matrix_eq (E : Module.Basis ι K A) (T : Module.End K A) :
    IsMultiplier T ↔
      mulTableMap T (mulTable E) = mulTableRightAct (mulTable E) (LinearMap.toMatrix E E T) ∧
        mulTableRightAct (mulTable E) (LinearMap.toMatrix E E T) =
          mulTableLeftAct (LinearMap.toMatrix E E T).transpose (mulTable E) := by
  rw [isMultiplier_iff_basis E T]
  constructor
  · intro h
    constructor
    · ext i j
      rw [mulTableMap_apply, mulTable_apply, mulTableRightAct_toMatrix_apply]
      exact (h i j).1.symm
    · ext i j
      rw [mulTableRightAct_toMatrix_apply, mulTableLeftAct_transpose_toMatrix_apply]
      exact (h i j).1.trans (h i j).2
  · rintro ⟨h1, h2⟩ i j
    have h1ij := congrFun (congrFun h1 i) j
    have h2ij := congrFun (congrFun h2 i) j
    rw [mulTableMap_apply, mulTable_apply, mulTableRightAct_toMatrix_apply] at h1ij
    rw [mulTableRightAct_toMatrix_apply, mulTableLeftAct_transpose_toMatrix_apply] at h2ij
    exact ⟨h1ij.symm, h1ij.trans h2ij⟩

end MatrixEqThms

end Papers.arxiv_2301_03735
