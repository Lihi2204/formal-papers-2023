module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiuzhao Hua, "Canonical forms for pairs of
commuting nilpotent 4x4 matrices under simultaneous similarity", arXiv:2303.15862 (v1),
https://arxiv.org/abs/2303.15862v1. Original paper copyright (c) 2023 Jiuzhao Hua, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_15862/README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2303_15862.CanonicalForms
public import Papers.arxiv_2303_15862.Defs

import Papers.arxiv_2303_15862.Decomposability
import Papers.arxiv_2303_15862.JordanNormalForm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MkOfDetNeZero

/-!
# Case 3: Commuting Nilpotent 4×4 Matrix Pairs with `[2, 2]` Jordan First Component

This module formalizes the complete classification, soundness, indecomposability, and uniqueness
analysis for pairs `(A, B)` of commuting nilpotent `4 × 4` matrices whose first component is
`Papers.arxiv_2303_15862.jordanFourThree` (partition `[2, 2]`), corresponding to Case 3 of
Jiuzhao Hua, *Canonical forms for pairs of commuting nilpotent $4 \times 4$ matrices under
simultaneous similarity* (`arXiv:2303.15862v1`).

Conjugating `jordanFourThree` by the transposition permutation matrix `swapTwoThreeGL` (swapping
indices `1` and `2` in `Fin 4`) transforms it into `jordanFourThreePrime = single 0 2 1 +
single 1 3 1`, whose centralizer consists strictly of block upper-triangular `4 × 4` matrices
`caseThreeBlockUpper P Q` with repeated `2 × 2` diagonal blocks `P`. This block structure reduces
the simultaneous similarity problem for `jordanFourThree` to `2 × 2` Jordan normal form reductions
on `P` (with `P ^ 2 = 0`) and on `Q` (when `P = 0`), yielding the two canonical families
`canonicalPair31 l m` and `canonicalPair32 l`.

## Main declarations

* **Permutation transform and block upper-triangular structure**:
  * `Papers.arxiv_2303_15862.swapTwoThreeMatrix`, `Papers.arxiv_2303_15862.swapTwoThreeGL`,
    `Papers.arxiv_2303_15862.jordanFourThreePrime`,
    `Papers.arxiv_2303_15862.swapTwoThreeGL_conj_jordanFourThree`.
  * `Papers.arxiv_2303_15862.caseThreeBlockUpper`,
    `Papers.arxiv_2303_15862.caseThreeBlockUpper_mul`,
    `Papers.arxiv_2303_15862.caseThreeBlockUpperGL`,
    `Papers.arxiv_2303_15862.caseThreeBlockUpperGL_conj`.
  * `Papers.arxiv_2303_15862.mem_matrixStab_jordanFourThreePrime_iff`,
    `Papers.arxiv_2303_15862.mem_nilC_jordanFourThreePrime_iff`,
    `Papers.arxiv_2303_15862.mem_nilC_jordanFourThreePrime_iff_conj`.
  * `Papers.arxiv_2303_15862.not_isUnit_caseThreeBlockUpper_zero`,
    `Papers.arxiv_2303_15862.caseThreeBlockUpper_one_zero_notMem_nilC_jordanFourThreePrime`.
* **Soundness (commuting nilpotency and indecomposability over any field)**:
  * `Papers.arxiv_2303_15862.isCommNilpotentPair_canonicalPair31`,
    `Papers.arxiv_2303_15862.isCommNilpotentPair_canonicalPair32`.
  * `Papers.arxiv_2303_15862.isIndecomposablePair_canonicalPair31`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_canonicalPair32`.
* **Existence reduction over algebraically closed fields**:
  * `Papers.arxiv_2303_15862.isSimSimilarPair_jordanFourThreePrime_single_zero_one`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_swapTwoThreeGL_conj_single_zero_one`.
  * `Papers.arxiv_2303_15862.isDecomposablePair_jordanFourThree_diagonal`,
    `Papers.arxiv_2303_15862.exists_canonicalPair32_of_caseThreeBlockUpper_zero`.
  * `Papers.arxiv_2303_15862.exists_canonicalPair_of_jordanFourThree`.
* **Uniqueness within Case 3 (over any field)**:
  * `Papers.arxiv_2303_15862.not_isSimSimilarPair_canonicalPair31_canonicalPair32`.
  * `Papers.arxiv_2303_15862.isSimSimilarPair_canonicalPair31_iff`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_canonicalPair32_iff`.

## Source correspondence

* **Section 2, Case 3** (`arXiv:2303.15862v1`, lines 500–895):
  * Permutation transform $T$, $A' = T^{-1} A T$, $\mathrm{Stab}(A')$, $\mathrm{NilC}(A')$, and
    the equivalence $B \in \mathrm{NilC}(A') \iff T B T^{-1} \in \mathrm{NilC}(A)$
    (lines 514–596).
  * Block conjugation on $\mathrm{NilC}(A')$ by $\mathrm{Stab}(A')$ and $2 \times 2$ nilpotent
    Jordan split (lines 597–684).
  * Subcase $P = E_{12}$ reducing to `(3.1)` and indecomposability of `(3.1)` (lines 685–779).
  * Subcase $P = 0$ splitting into the decomposable diagonal subcase and `(3.2)`, together with
    indecomposability of `(3.2)` (lines 780–895).

## Formalization Notes

* In `arXiv:2303.15862v1`, Section 2, Case 3 (lines 597–619), the displayed membership symbols
  write $B \in \mathrm{Stab}(A')$ (line 607) and $X \in \mathrm{NilC}(A')$ (line 618) before
  forming the conjugate $X^{-1} B X$ on line 623; the two set labels are transposed ($B$ lies in
  $\mathrm{NilC}(A')$ and need not be invertible, as witnessed by
  `Papers.arxiv_2303_15862.not_isUnit_caseThreeBlockUpper_zero`, whereas $X$ lies in
  $\mathrm{Stab}(A')$ and need not be nilpotent, as witnessed by
  `Papers.arxiv_2303_15862.caseThreeBlockUpper_one_zero_notMem_nilC_jordanFourThreePrime`).
  Both roles are repaired in `Papers.arxiv_2303_15862.caseThreeBlockUpperGL_conj` and
  `Papers.arxiv_2303_15862.exists_canonicalPair_of_jordanFourThree`.
-/

public section

namespace Papers.arxiv_2303_15862

open Matrix

/-! ### 1. Permutation transform `T`, `A'`, and `2 × 2` block upper-triangular structure -/

section PermAndBlocksSemiring

variable {R : Type*} [Semiring R]

/-- The `4 × 4` permutation matrix swapping indices `1` and `2` in `Fin 4`. -/
def swapTwoThreeMatrix : Matrix (Fin 4) (Fin 4) R :=
  single 0 0 1 + single 1 2 1 + single 2 1 1 + single 3 3 1

/-- Definitional unfolding of `swapTwoThreeMatrix`. -/
theorem swapTwoThreeMatrix_def :
    swapTwoThreeMatrix (R := R) =
      single 0 0 1 + single 1 2 1 + single 2 1 1 + single 3 3 1 := by rfl

@[simp, grind =]
theorem swapTwoThreeMatrix_apply (i j : Fin 4) :
    swapTwoThreeMatrix (R := R) i j =
      if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 2) ∨
        (i.1 = 2 ∧ j.1 = 1) ∨ (i.1 = 3 ∧ j.1 = 3) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [swapTwoThreeMatrix]

/-- The permutation matrix `swapTwoThreeMatrix` is an involution under multiplication. -/
@[simp, grind =]
theorem swapTwoThreeMatrix_mul_self :
    swapTwoThreeMatrix (R := R) * swapTwoThreeMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- The transformed `4 × 4` nilpotent matrix `single 0 2 1 + single 1 3 1`, obtained by
conjugating `jordanFourThree` by `swapTwoThreeMatrix`. -/
def jordanFourThreePrime : Matrix (Fin 4) (Fin 4) R :=
  single 0 2 1 + single 1 3 1

/-- Definitional unfolding of `jordanFourThreePrime`. -/
theorem jordanFourThreePrime_def :
    jordanFourThreePrime (R := R) = single 0 2 1 + single 1 3 1 := by rfl

@[simp, grind =]
theorem jordanFourThreePrime_apply (i j : Fin 4) :
    jordanFourThreePrime (R := R) i j =
      if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 3) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [jordanFourThreePrime]

/-- Block upper-triangular `4 × 4` matrix placing the `2 × 2` matrix `P` in both `(0..1, 0..1)`
and `(2..3, 2..3)`, `Q` in `(0..1, 2..3)`, and `0` in `(2..3, 0..1)`. -/
def caseThreeBlockUpper (P Q : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P Q 0 P)

/-- Definitional unfolding of `caseThreeBlockUpper`. -/
theorem caseThreeBlockUpper_def (P Q : Matrix (Fin 2) (Fin 2) R) :
    caseThreeBlockUpper P Q =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P Q 0 P) := by rfl

@[simp, grind =]
theorem caseThreeBlockUpper_apply (P Q : Matrix (Fin 2) (Fin 2) R) (i j : Fin 4) :
    caseThreeBlockUpper P Q i j =
      if hi : i.1 < 2 then
        if hj : j.1 < 2 then P ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else Q ⟨i.1, hi⟩ ⟨j.1 - 2, by omega⟩
      else
        if j.1 < 2 then 0
        else P ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩ := by
  have h0 : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 :=
    (finSumFinEquiv (m := 2) (n := 2)).symm_apply_apply (Sum.inl 0)
  have h1 : (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 :=
    (finSumFinEquiv (m := 2) (n := 2)).symm_apply_apply (Sum.inl 1)
  have h2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 :=
    (finSumFinEquiv (m := 2) (n := 2)).symm_apply_apply (Sum.inr 0)
  have h3 : (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 :=
    (finSumFinEquiv (m := 2) (n := 2)).symm_apply_apply (Sum.inr 1)
  fin_cases i <;> fin_cases j <;> simp [caseThreeBlockUpper, h0, h1, h2, h3]

@[simp, grind =]
theorem caseThreeBlockUpper_zero :
    caseThreeBlockUpper (0 : Matrix (Fin 2) (Fin 2) R) 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem caseThreeBlockUpper_one :
    caseThreeBlockUpper (1 : Matrix (Fin 2) (Fin 2) R) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Expression of `jordanFourThreePrime` as `caseThreeBlockUpper 0 1`. -/
theorem jordanFourThreePrime_eq_caseThreeBlockUpper :
    jordanFourThreePrime (R := R) = caseThreeBlockUpper 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

/-- Addition of `caseThreeBlockUpper` matrices adds both `2 × 2` blocks componentwise. -/
theorem caseThreeBlockUpper_add (P₁ Q₁ P₂ Q₂ : Matrix (Fin 2) (Fin 2) R) :
    caseThreeBlockUpper (P₁ + P₂) (Q₁ + Q₂) =
      caseThreeBlockUpper P₁ Q₁ + caseThreeBlockUpper P₂ Q₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Multiplication formula for `caseThreeBlockUpper` matrices. -/
theorem caseThreeBlockUpper_mul (P₁ Q₁ P₂ Q₂ : Matrix (Fin 2) (Fin 2) R) :
    caseThreeBlockUpper P₁ Q₁ * caseThreeBlockUpper P₂ Q₂ =
      caseThreeBlockUpper (P₁ * P₂) (P₁ * Q₂ + Q₁ * P₂) := by
  rw [caseThreeBlockUpper_def, caseThreeBlockUpper_def, caseThreeBlockUpper_def,
    reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp

@[simp, grind =]
theorem caseThreeBlockUpper_eq_iff {P₁ Q₁ P₂ Q₂ : Matrix (Fin 2) (Fin 2) R} :
    caseThreeBlockUpper P₁ Q₁ = caseThreeBlockUpper P₂ Q₂ ↔ P₁ = P₂ ∧ Q₁ = Q₂ := by
  rw [caseThreeBlockUpper_def, caseThreeBlockUpper_def,
    (reindex finSumFinEquiv finSumFinEquiv).injective.eq_iff, fromBlocks_inj]
  tauto

private lemma pow_four_eq_sq_sq {S : Type*} [Monoid S] (x : S) : x ^ 4 = (x ^ 2) ^ 2 := by
  rw [← pow_mul]

private lemma swapTwoThreeMatrix_conj_invol (M : Matrix (Fin 4) (Fin 4) R) :
    swapTwoThreeMatrix * (swapTwoThreeMatrix * M * swapTwoThreeMatrix) * swapTwoThreeMatrix =
      M := by
  calc
    swapTwoThreeMatrix * (swapTwoThreeMatrix * M * swapTwoThreeMatrix) * swapTwoThreeMatrix =
        (swapTwoThreeMatrix * swapTwoThreeMatrix) * M *
          (swapTwoThreeMatrix * swapTwoThreeMatrix) := by simp only [Matrix.mul_assoc]
    _ = M := by simp

/-- Fourth-power nilpotency of `caseThreeBlockUpper P Q` whenever `P ^ 2 = 0`. -/
theorem caseThreeBlockUpper_pow_four_eq_zero {P Q : Matrix (Fin 2) (Fin 2) R} (hP : P ^ 2 = 0) :
    caseThreeBlockUpper P Q ^ 4 = 0 := by
  have hsq : caseThreeBlockUpper P Q ^ 2 = caseThreeBlockUpper 0 (P * Q + Q * P) := by
    rw [sq, caseThreeBlockUpper_mul, ← sq, hP]
  rw [pow_four_eq_sq_sq, hsq, sq, caseThreeBlockUpper_mul]
  simp

/-- Exact characterization of `4 × 4` matrices commuting with `jordanFourThreePrime`. -/
theorem commute_jordanFourThreePrime_iff {M : Matrix (Fin 4) (Fin 4) R} :
    jordanFourThreePrime * M = M * jordanFourThreePrime ↔
      ∃ P Q : Matrix (Fin 2) (Fin 2) R, M = caseThreeBlockUpper P Q := by
  constructor
  · intro h
    let P : Matrix (Fin 2) (Fin 2) R := of fun i j ↦ M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    let Q : Matrix (Fin 2) (Fin 2) R := of fun i j ↦ M ⟨i.1, by omega⟩ ⟨j.1 + 2, by omega⟩
    refine ⟨P, Q, ?_⟩
    have h20 : M 2 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 0) 0
    have h21 : M 2 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 0) 1
    have h30 : M 3 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 1) 0
    have h31 : M 3 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 1) 1
    have h22 : M 2 2 = M 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 0) 2
    have h23 : M 2 3 = M 0 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 0) 3
    have h32 : M 3 2 = M 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 1) 2
    have h33 : M 3 3 = M 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 1) 3
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Q, h20, h21, h30, h31, h22, h23, h32, h33]
  · rintro ⟨P, Q, rfl⟩
    rw [jordanFourThreePrime_eq_caseThreeBlockUpper, caseThreeBlockUpper_mul,
      caseThreeBlockUpper_mul]
    simp

end PermAndBlocksSemiring

section PermAndBlocksCommRing

variable {R : Type*} [CommRing R]

/-- The permutation matrix `swapTwoThreeMatrix` packaged as an element of `GL (Fin 4) R`. -/
def swapTwoThreeGL : GL (Fin 4) R where
  val := swapTwoThreeMatrix
  inv := swapTwoThreeMatrix
  val_inv := swapTwoThreeMatrix_mul_self
  inv_val := swapTwoThreeMatrix_mul_self

/-- Definitional unfolding of `swapTwoThreeGL`. -/
theorem swapTwoThreeGL_def :
    swapTwoThreeGL (R := R) =
      ⟨swapTwoThreeMatrix, swapTwoThreeMatrix,
        swapTwoThreeMatrix_mul_self, swapTwoThreeMatrix_mul_self⟩ := by rfl

@[simp, grind =]
theorem coe_swapTwoThreeGL :
    ((swapTwoThreeGL (R := R)) : Matrix (Fin 4) (Fin 4) R) = swapTwoThreeMatrix := by rfl

@[simp, grind =]
theorem swapTwoThreeGL_inv : (swapTwoThreeGL (R := R))⁻¹ = swapTwoThreeGL := by
  ext i j
  rfl

/-- Conjugating `jordanFourThree` by `swapTwoThreeGL` produces `jordanFourThreePrime`. -/
theorem swapTwoThreeGL_conj_jordanFourThree :
    (((swapTwoThreeGL (R := R))⁻¹ : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) *
      jordanFourThree * (swapTwoThreeGL (R := R) : Matrix (Fin 4) (Fin 4) R) =
      jordanFourThreePrime := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Conjugating `jordanFourThreePrime` by `swapTwoThreeGL` recovers `jordanFourThree`. -/
theorem swapTwoThreeGL_conj_jordanFourThreePrime :
    (((swapTwoThreeGL (R := R))⁻¹ : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) *
      jordanFourThreePrime * (swapTwoThreeGL (R := R) : Matrix (Fin 4) (Fin 4) R) =
      jordanFourThree := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Determinant of `caseThreeBlockUpper P Q` as `P.det * P.det`. -/
theorem det_caseThreeBlockUpper (P Q : Matrix (Fin 2) (Fin 2) R) :
    (caseThreeBlockUpper P Q).det = P.det * P.det := by
  rw [caseThreeBlockUpper_def, det_reindex_self, det_fromBlocks_zero₂₁]

/-- Lifting of `G : GL (Fin 2) R` and `H : Matrix (Fin 2) (Fin 2) R` to an invertible `4 × 4`
block upper-triangular matrix in `GL (Fin 4) R`. -/
def caseThreeBlockUpperGL (G : GL (Fin 2) R) (H : Matrix (Fin 2) (Fin 2) R) : GL (Fin 4) R where
  val := caseThreeBlockUpper (G : Matrix (Fin 2) (Fin 2) R) H
  inv := caseThreeBlockUpper ((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
    (-(((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * H *
      ((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)))
  val_inv := by
    rw [caseThreeBlockUpper_mul, Units.mul_inv]
    have hcancel :
        (G : Matrix (Fin 2) (Fin 2) R) *
          (-(((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * H *
            ((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R))) +
          H * ((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
        neg_add_cancel]
    rw [hcancel, caseThreeBlockUpper_one]
  inv_val := by
    rw [caseThreeBlockUpper_mul, Units.inv_mul]
    have hcancel :
        ((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * H +
          (-(((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * H *
            ((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R))) *
            (G : Matrix (Fin 2) (Fin 2) R) = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, add_neg_cancel]
    rw [hcancel, caseThreeBlockUpper_one]

/-- Definitional unfolding of `(caseThreeBlockUpperGL G H : Matrix (Fin 4) (Fin 4) R)`. -/
theorem caseThreeBlockUpperGL_def (G : GL (Fin 2) R) (H : Matrix (Fin 2) (Fin 2) R) :
    (caseThreeBlockUpperGL G H).val = caseThreeBlockUpper (G : Matrix (Fin 2) (Fin 2) R) H := by rfl

@[simp, grind =]
theorem coe_caseThreeBlockUpperGL (G : GL (Fin 2) R) (H : Matrix (Fin 2) (Fin 2) R) :
    ((caseThreeBlockUpperGL G H : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) =
      caseThreeBlockUpper (G : Matrix (Fin 2) (Fin 2) R) H := by rfl

/-- Explicit inverse formula for `caseThreeBlockUpperGL G H`. -/
theorem caseThreeBlockUpperGL_inv (G : GL (Fin 2) R) (H : Matrix (Fin 2) (Fin 2) R) :
    (caseThreeBlockUpperGL G H)⁻¹ =
      caseThreeBlockUpperGL G⁻¹
        (-(((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * H *
          ((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R))) := by
  ext i j
  rfl

/-- Every `caseThreeBlockUpperGL G H` belongs to the stabilizer of `jordanFourThreePrime`. -/
theorem caseThreeBlockUpperGL_mem_matrixStab (G : GL (Fin 2) R) (H : Matrix (Fin 2) (Fin 2) R) :
    caseThreeBlockUpperGL G H ∈ matrixStab (jordanFourThreePrime (R := R)) := by
  rw [mem_matrixStab_iff_mul_eq, coe_caseThreeBlockUpperGL, commute_jordanFourThreePrime_iff]
  exact ⟨G, H, rfl⟩

/-- Explicit block formula for conjugating `caseThreeBlockUpper P Q` by
`caseThreeBlockUpperGL G H`. -/
theorem caseThreeBlockUpperGL_conj (G : GL (Fin 2) R) (H P Q : Matrix (Fin 2) (Fin 2) R) :
    (((caseThreeBlockUpperGL G H)⁻¹ : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) *
        caseThreeBlockUpper P Q *
        ((caseThreeBlockUpperGL G H : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) =
      caseThreeBlockUpper
        (((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * P * (G : Matrix (Fin 2) (Fin 2) R))
        (((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * P * H +
          ((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * Q * (G : Matrix (Fin 2) (Fin 2) R) -
          ((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * H *
            ((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * P *
              (G : Matrix (Fin 2) (Fin 2) R)) := by
  rw [caseThreeBlockUpperGL_inv, coe_caseThreeBlockUpperGL, coe_caseThreeBlockUpperGL,
    caseThreeBlockUpper_mul, caseThreeBlockUpper_mul]
  congr 1
  simp only [Matrix.neg_mul, add_mul, Matrix.mul_assoc, sub_eq_add_neg]
  abel

/-- Conjugation by `swapTwoThreeGL` identifies `nilC jordanFourThreePrime` with
`nilC jordanFourThree`. -/
theorem mem_nilC_jordanFourThreePrime_iff_conj {B : Matrix (Fin 4) (Fin 4) R} :
    B ∈ nilC (jordanFourThreePrime (R := R)) ↔
      (swapTwoThreeGL (R := R) : Matrix (Fin 4) (Fin 4) R) * B *
        (((swapTwoThreeGL (R := R))⁻¹ : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) ∈
          nilC (jordanFourThree (R := R)) := by
  simp only [mem_nilC_iff, swapTwoThreeGL_inv, coe_swapTwoThreeGL]
  have hmul (M N : Matrix (Fin 4) (Fin 4) R) :
      (swapTwoThreeMatrix * M * swapTwoThreeMatrix) *
        (swapTwoThreeMatrix * N * swapTwoThreeMatrix) =
        swapTwoThreeMatrix * (M * N) * swapTwoThreeMatrix := by
    calc
      (swapTwoThreeMatrix * M * swapTwoThreeMatrix) *
          (swapTwoThreeMatrix * N * swapTwoThreeMatrix) =
          swapTwoThreeMatrix * M * (swapTwoThreeMatrix * swapTwoThreeMatrix) * N *
            swapTwoThreeMatrix := by simp only [Matrix.mul_assoc]
      _ = swapTwoThreeMatrix * (M * N) * swapTwoThreeMatrix := by
        rw [swapTwoThreeMatrix_mul_self, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  have hpow : (swapTwoThreeMatrix * B * swapTwoThreeMatrix) ^ 4 =
      swapTwoThreeMatrix * B ^ 4 * swapTwoThreeMatrix := by
    rw [pow_four_eq_sq_sq, sq, sq, hmul, hmul, ← sq, ← sq, ← pow_four_eq_sq_sq]
  have hA : jordanFourThree (R := R) =
      swapTwoThreeMatrix * jordanFourThreePrime * swapTwoThreeMatrix := by
    simpa using (swapTwoThreeGL_conj_jordanFourThreePrime (R := R)).symm
  constructor
  · rintro ⟨hB4, hcomm⟩
    refine ⟨by rw [hpow, hB4, Matrix.mul_zero, Matrix.zero_mul], ?_⟩
    rw [hA, hmul, hcomm, ← hmul]
  · rintro ⟨hTB4, hTcomm⟩
    refine ⟨?_, ?_⟩
    · rw [hpow] at hTB4
      rw [← swapTwoThreeMatrix_conj_invol (B ^ 4), hTB4, Matrix.mul_zero, Matrix.zero_mul]
    · have hA' : jordanFourThreePrime (R := R) =
          swapTwoThreeMatrix * jordanFourThree * swapTwoThreeMatrix := by
        simpa using (swapTwoThreeGL_conj_jordanFourThree (R := R)).symm
      rw [hA', ← swapTwoThreeMatrix_conj_invol B, hmul, hTcomm, ← hmul]

end PermAndBlocksCommRing

section StabAndNilCField

variable {F : Type*} [Field F]

/-- Over a field, the stabilizer `matrixStab jordanFourThreePrime` consists precisely of all
invertible matrices of the form `caseThreeBlockUpper G H` with `G : GL (Fin 2) F` and
`H : Matrix (Fin 2) (Fin 2) F`. -/
theorem mem_matrixStab_jordanFourThreePrime_iff {X : GL (Fin 4) F} :
    X ∈ matrixStab (jordanFourThreePrime (R := F)) ↔
      ∃ (G : GL (Fin 2) F) (H : Matrix (Fin 2) (Fin 2) F),
        (X : Matrix (Fin 4) (Fin 4) F) = caseThreeBlockUpper (G : Matrix (Fin 2) (Fin 2) F) H := by
  rw [mem_matrixStab_iff_mul_eq, commute_jordanFourThreePrime_iff]
  constructor
  · rintro ⟨P, H, hX⟩
    have hdetX : (X : Matrix (Fin 4) (Fin 4) F).det ≠ 0 :=
      IsUnit.ne_zero (Matrix.isUnit_iff_isUnit_det _ |>.mp X.isUnit)
    rw [hX, det_caseThreeBlockUpper] at hdetX
    have hP : P.det ≠ 0 := left_ne_zero_of_mul hdetX
    exact ⟨GeneralLinearGroup.mkOfDetNeZero P hP, H, hX⟩
  · rintro ⟨G, H, hX⟩
    exact ⟨G, H, hX⟩

/-- Over a field, the nilpotent centralizer `nilC jordanFourThreePrime` consists precisely of all
matrices `caseThreeBlockUpper P Q` with `P ^ 2 = 0`. -/
theorem mem_nilC_jordanFourThreePrime_iff {B : Matrix (Fin 4) (Fin 4) F} :
    B ∈ nilC (jordanFourThreePrime (R := F)) ↔
      ∃ P Q : Matrix (Fin 2) (Fin 2) F, P ^ 2 = 0 ∧ B = caseThreeBlockUpper P Q := by
  rw [mem_nilC_iff, commute_jordanFourThreePrime_iff]
  constructor
  · rintro ⟨hB4, P, Q, rfl⟩
    have hB2 : caseThreeBlockUpper P Q ^ 2 = caseThreeBlockUpper (P ^ 2) (P * Q + Q * P) := by
      rw [sq, caseThreeBlockUpper_mul, ← sq]
    have hP4 : P ^ 4 = 0 := by
      have h4 : caseThreeBlockUpper P Q ^ 4 =
          caseThreeBlockUpper (P ^ 4)
            (P ^ 2 * (P * Q + Q * P) + (P * Q + Q * P) * P ^ 2) := by
        rw [pow_four_eq_sq_sq, hB2, sq, caseThreeBlockUpper_mul, ← sq, ← pow_four_eq_sq_sq]
      rw [h4, ← caseThreeBlockUpper_zero, caseThreeBlockUpper_eq_iff] at hB4
      exact hB4.1
    exact ⟨P, Q, isNilpotent_matrix_fin_two_iff_sq_eq_zero.mp ⟨4, hP4⟩, rfl⟩
  · rintro ⟨P, Q, hP, rfl⟩
    exact ⟨caseThreeBlockUpper_pow_four_eq_zero hP, P, Q, rfl⟩

/-- Counterexample to the transposed membership label for `B` (`P = 0`, `Q = 0`): the zero block
matrix `caseThreeBlockUpper 0 0` lies in `nilC jordanFourThreePrime` (`0 ^ 2 = 0`) but is not a
unit in `Matrix (Fin 4) (Fin 4) F`. -/
theorem not_isUnit_caseThreeBlockUpper_zero :
    ¬ IsUnit (caseThreeBlockUpper (0 : Matrix (Fin 2) (Fin 2) F) 0) := by
  rw [caseThreeBlockUpper_zero]
  exact not_isUnit_zero

/-- Counterexample to the transposed membership label for `X` (`G = 1`, `H = 0`): the identity
block matrix `caseThreeBlockUpper 1 0` comes from `matrixStab jordanFourThreePrime` (`1 ∈ GL₂(F)`)
but does not belong to `nilC jordanFourThreePrime`. -/
theorem caseThreeBlockUpper_one_zero_notMem_nilC_jordanFourThreePrime :
    caseThreeBlockUpper (1 : Matrix (Fin 2) (Fin 2) F) 0 ∉
      nilC (jordanFourThreePrime (R := F)) := by
  rw [caseThreeBlockUpper_one, mem_nilC_iff]
  rintro ⟨h1, -⟩
  rw [one_pow] at h1
  exact one_ne_zero (congr_fun (congr_fun h1 0) 0)

end StabAndNilCField

/-! ### 2. Conjugation bridges between `jordanFourThreePrime` and `(3.1)`, `(3.2)` -/

section CanonicalBridges

variable {R : Type*} [CommRing R]

private lemma swapTwoThreeGL_conj_caseThreeBlockUpper_pair31 (l m : R) :
    (((swapTwoThreeGL (R := R))⁻¹ : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) *
      caseThreeBlockUpper (single 0 1 1) (single 1 0 l + single 1 1 m) *
      (swapTwoThreeGL (R := R) : Matrix (Fin 4) (Fin 4) R) = canonicalB31 l m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma swapTwoThreeGL_conj_caseThreeBlockUpper_pair32 (l : R) :
    (((swapTwoThreeGL (R := R))⁻¹ : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) *
      caseThreeBlockUpper 0 (l • (1 : Matrix (Fin 2) (Fin 2) R) + single 0 1 1) *
      (swapTwoThreeGL (R := R) : Matrix (Fin 4) (Fin 4) R) = canonicalB32 l := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

/-- Simultaneous similarity via `swapTwoThreeGL` between `(jordanFourThreePrime, ...)` and
`canonicalPair31 l m`. -/
theorem isSimSimilarPair_jordanFourThreePrime_canonicalPair31 (l m : R) :
    IsSimSimilarPair
      (jordanFourThreePrime,
        caseThreeBlockUpper (single 0 1 1) (single 1 0 l + single 1 1 m))
      (canonicalPair31 l m) := by
  rw [isSimSimilarPair_def, canonicalPair31_fst, canonicalPair31_snd]
  exact ⟨swapTwoThreeGL, swapTwoThreeGL_conj_jordanFourThreePrime,
    swapTwoThreeGL_conj_caseThreeBlockUpper_pair31 l m⟩

/-- Simultaneous similarity via `swapTwoThreeGL` between `(jordanFourThreePrime, ...)` and
`canonicalPair32 l`. -/
theorem isSimSimilarPair_jordanFourThreePrime_canonicalPair32 (l : R) :
    IsSimSimilarPair
      (jordanFourThreePrime,
        caseThreeBlockUpper 0 (l • (1 : Matrix (Fin 2) (Fin 2) R) + single 0 1 1))
      (canonicalPair32 l) := by
  rw [isSimSimilarPair_def, canonicalPair32_fst, canonicalPair32_snd]
  exact ⟨swapTwoThreeGL, swapTwoThreeGL_conj_jordanFourThreePrime,
    swapTwoThreeGL_conj_caseThreeBlockUpper_pair32 l⟩

private lemma isSimSimilarPair_jordanFourThree_swapConj (B' : Matrix (Fin 4) (Fin 4) R) :
    IsSimSimilarPair
      (jordanFourThree,
        (swapTwoThreeGL (R := R) : Matrix (Fin 4) (Fin 4) R) * B' *
          (((swapTwoThreeGL (R := R))⁻¹ : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R))
      (jordanFourThreePrime, B') := by
  rw [isSimSimilarPair_def]
  refine ⟨swapTwoThreeGL, swapTwoThreeGL_conj_jordanFourThree, ?_⟩
  simp only [swapTwoThreeGL_inv, coe_swapTwoThreeGL]
  exact swapTwoThreeMatrix_conj_invol B'

private lemma isSimSimilarPair_caseThreeBlockUpper_conj_zero
    (G : GL (Fin 2) R) (P Q : Matrix (Fin 2) (Fin 2) R) :
    IsSimSimilarPair
      (jordanFourThreePrime, caseThreeBlockUpper P Q)
      (jordanFourThreePrime,
        caseThreeBlockUpper
          (((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * P * (G : Matrix (Fin 2) (Fin 2) R))
          (((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * Q *
            (G : Matrix (Fin 2) (Fin 2) R))) := by
  rw [isSimSimilarPair_same_fst_iff]
  refine ⟨caseThreeBlockUpperGL G 0, caseThreeBlockUpperGL_mem_matrixStab G 0, ?_⟩
  rw [caseThreeBlockUpperGL_conj]
  simp

private lemma isSimSimilarPair_caseThreeBlockUpper_zero_conj
    (G : GL (Fin 2) R) (Q : Matrix (Fin 2) (Fin 2) R) :
    IsSimSimilarPair
      (jordanFourThreePrime, caseThreeBlockUpper 0 Q)
      (jordanFourThreePrime,
        caseThreeBlockUpper 0
          (((G⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * Q *
            (G : Matrix (Fin 2) (Fin 2) R))) := by
  have h := isSimSimilarPair_caseThreeBlockUpper_conj_zero G 0 Q
  rwa [Matrix.mul_zero, Matrix.zero_mul] at h

end CanonicalBridges

/-! ### 3. Soundness: commuting nilpotency and indecomposability of `(3.1)` and `(3.2)` -/

section Soundness

variable {F : Type*} [Field F]

/-- Over any field, `canonicalPair31 l m` is a commuting nilpotent pair. -/
theorem isCommNilpotentPair_canonicalPair31 (l m : F) :
    IsCommNilpotentPair (canonicalPair31 l m) := by
  rw [← (isSimSimilarPair_jordanFourThreePrime_canonicalPair31 l m).isCommNilpotentPair_iff,
    isCommNilpotentPair_iff_mem_nilC]
  refine ⟨?_, ?_⟩
  · rw [jordanFourThreePrime_eq_caseThreeBlockUpper]
    exact caseThreeBlockUpper_pow_four_eq_zero (by simp)
  · rw [mem_nilC_jordanFourThreePrime_iff]
    refine ⟨single 0 1 1, single 1 0 l + single 1 1 m, ?_, rfl⟩
    rw [sq]
    simp

/-- Over any field, `canonicalPair32 l` is a commuting nilpotent pair. -/
theorem isCommNilpotentPair_canonicalPair32 (l : F) :
    IsCommNilpotentPair (canonicalPair32 l) := by
  rw [← (isSimSimilarPair_jordanFourThreePrime_canonicalPair32 l).isCommNilpotentPair_iff,
    isCommNilpotentPair_iff_mem_nilC]
  refine ⟨?_, ?_⟩
  · rw [jordanFourThreePrime_eq_caseThreeBlockUpper]
    exact caseThreeBlockUpper_pow_four_eq_zero (by simp)
  · rw [mem_nilC_jordanFourThreePrime_iff]
    exact ⟨0, l • 1 + single 0 1 1, by simp, rfl⟩

private lemma jordanFourThreePrime_mulVec (v : Fin 4 → F) :
    jordanFourThreePrime *ᵥ v = v 2 • Pi.single 0 1 + v 3 • Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

private lemma jordanFourThreePrime_mulVec_mulVec (v : Fin 4 → F) :
    jordanFourThreePrime *ᵥ (jordanFourThreePrime *ᵥ v) = 0 := by
  rw [jordanFourThreePrime_mulVec, jordanFourThreePrime_mulVec]
  simp

private lemma eq_zero_of_jordanFourThreePrime_mulVec_eq_zero {v : Fin 4 → F}
    (hv : jordanFourThreePrime *ᵥ v = 0) : v 2 = 0 ∧ v 3 = 0 :=
  ⟨by simpa [mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hv 0,
   by simpa [mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hv 1⟩

private lemma vec_eq_span_e0_e1_of_coords_zero {v : Fin 4 → F}
    (hv2 : v 2 = 0) (hv3 : v 3 = 0) :
    v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp [hv2, hv3]

private lemma e0_mem_of_invariant_single_zero_one (Q : Matrix (Fin 2) (Fin 2) F)
    {V : Submodule F (Fin 4 → F)} (hV : V ≠ ⊥)
    (hInv : ∀ v ∈ V, jordanFourThreePrime *ᵥ v ∈ V ∧
      caseThreeBlockUpper (single 0 1 1) Q *ᵥ v ∈ V) :
    (Pi.single 0 1 : Fin 4 → F) ∈ V := by
  classical
  obtain ⟨v₀, hv₀V, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  let u : Fin 4 → F := if jordanFourThreePrime *ᵥ v₀ = 0 then v₀ else jordanFourThreePrime *ᵥ v₀
  have huV : u ∈ V := by
    dsimp only [u]
    split_ifs
    · exact hv₀V
    · exact (hInv v₀ hv₀V).1
  have hu0 : u ≠ 0 := by
    dsimp only [u]
    split_ifs with h
    · exact hv₀0
    · exact h
  have huA : jordanFourThreePrime *ᵥ u = 0 := by
    dsimp only [u]
    split_ifs with h
    · exact h
    · exact jordanFourThreePrime_mulVec_mulVec v₀
  obtain ⟨hu2, hu3⟩ := eq_zero_of_jordanFourThreePrime_mulVec_eq_zero huA
  have hBu : caseThreeBlockUpper (single 0 1 1) Q *ᵥ u = u 1 • Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, hu2, hu3]
  by_cases hu1 : u 1 = 0
  · have hu_eq : u = u 0 • Pi.single 0 1 := by
      simpa [hu1] using vec_eq_span_e0_e1_of_coords_zero hu2 hu3
    have hu0_ne : u 0 ≠ 0 := by
      intro h0
      apply hu0
      simpa [h0] using hu_eq
    have hmem : u 0 • Pi.single 0 1 ∈ V := hu_eq ▸ huV
    have hsmul : (u 0)⁻¹ • (u 0 • Pi.single 0 1) ∈ V := V.smul_mem (u 0)⁻¹ hmem
    rwa [inv_smul_smul₀ hu0_ne] at hsmul
  · have hBuV : u 1 • Pi.single 0 1 ∈ V := hBu ▸ (hInv u huV).2
    have hsmul : (u 1)⁻¹ • (u 1 • Pi.single 0 1) ∈ V := V.smul_mem (u 1)⁻¹ hBuV
    rwa [inv_smul_smul₀ hu1] at hsmul

/-- Over any field, `canonicalPair31 l m` is indecomposable. -/
theorem isIndecomposablePair_canonicalPair31 (l m : F) :
    IsIndecomposablePair (canonicalPair31 l m) := by
  rw [← (isSimSimilarPair_jordanFourThreePrime_canonicalPair31 l m).isIndecomposablePair_iff,
    isIndecomposablePair_iff, isDecomposablePair_iff_exists_isCompl_invariant]
  rintro ⟨V₁, V₂, hV₁, hV₂, hCompl, hInv₁, hInv₂⟩
  let Q : Matrix (Fin 2) (Fin 2) F := single 1 0 l + single 1 1 m
  have he₁ : (Pi.single 0 1 : Fin 4 → F) ∈ V₁ :=
    e0_mem_of_invariant_single_zero_one Q hV₁ hInv₁
  have he₂ : (Pi.single 0 1 : Fin 4 → F) ∈ V₂ :=
    e0_mem_of_invariant_single_zero_one Q hV₂ hInv₂
  have hbot : (Pi.single 0 1 : Fin 4 → F) ∈ V₁ ⊓ V₂ := ⟨he₁, he₂⟩
  rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hbot
  exact (one_ne_zero (α := F)) (by simpa using congr_fun hbot 0)

private lemma false_of_compl_invariant_pair32 (l : F)
    {W₁ W₂ : Submodule F (Fin 4 → F)} (hW₂ : W₂ ≠ ⊥) (hCompl : IsCompl W₁ W₂)
    (hInv₁ : ∀ v ∈ W₁, jordanFourThreePrime *ᵥ v ∈ W₁ ∧
      caseThreeBlockUpper 0 (l • 1 + single 0 1 1) *ᵥ v ∈ W₁)
    (hInv₂ : ∀ v ∈ W₂, jordanFourThreePrime *ᵥ v ∈ W₂ ∧
      caseThreeBlockUpper 0 (l • 1 + single 0 1 1) *ᵥ v ∈ W₂)
    {u : Fin 4 → F} (huW₁ : u ∈ W₁) (hu3 : u 3 ≠ 0) : False := by
  let B' : Matrix (Fin 4) (Fin 4) F := caseThreeBlockUpper 0 (l • 1 + single 0 1 1)
  have hC_apply (v : Fin 4 → F) :
      B' *ᵥ v - l • (jordanFourThreePrime *ᵥ v) = v 3 • Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [B', mulVec, dotProduct, Fin.sum_univ_four, Matrix.one_apply]
  have he₀W₁ : (Pi.single 0 1 : Fin 4 → F) ∈ W₁ := by
    have hmem : B' *ᵥ u - l • (jordanFourThreePrime *ᵥ u) ∈ W₁ :=
      W₁.sub_mem (hInv₁ u huW₁).2 (W₁.smul_mem l (hInv₁ u huW₁).1)
    rw [hC_apply] at hmem
    have hsmul := W₁.smul_mem (u 3)⁻¹ hmem
    rwa [inv_smul_smul₀ hu3] at hsmul
  have hv3_zero : ∀ v ∈ W₂, v 3 = 0 := by
    intro v hv
    have hmem₂ : v 3 • Pi.single 0 1 ∈ W₂ := by
      rw [← hC_apply]
      exact W₂.sub_mem (hInv₂ v hv).2 (W₂.smul_mem l (hInv₂ v hv).1)
    have hbot : v 3 • Pi.single 0 1 ∈ W₁ ⊓ W₂ := ⟨W₁.smul_mem (v 3) he₀W₁, hmem₂⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hbot
    simpa using congr_fun hbot 0
  have hv2_zero : ∀ v ∈ W₂, v 2 = 0 := by
    intro v hv
    have hAv : jordanFourThreePrime *ᵥ v = v 2 • Pi.single 0 1 := by
      rw [jordanFourThreePrime_mulVec, hv3_zero v hv, zero_smul, add_zero]
    have hbot : v 2 • Pi.single 0 1 ∈ W₁ ⊓ W₂ :=
      ⟨W₁.smul_mem (v 2) he₀W₁, hAv ▸ (hInv₂ v hv).1⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hbot
    simpa using congr_fun hbot 0
  have he₃_sup : (Pi.single 3 1 : Fin 4 → F) ∈ W₁ ⊔ W₂ := by
    rw [hCompl.sup_eq_top]; trivial
  obtain ⟨x₁, hx₁, x₂, hx₂, hx_eq⟩ := Submodule.mem_sup.mp he₃_sup
  have hx₁2 : x₁ 2 = 0 := by
    simpa [hv2_zero x₂ hx₂] using congr_fun hx_eq 2
  have hx₁3 : x₁ 3 = 1 := by
    simpa [hv3_zero x₂ hx₂] using congr_fun hx_eq 3
  have he₁W₁ : (Pi.single 1 1 : Fin 4 → F) ∈ W₁ := by
    have hAx₁ : jordanFourThreePrime *ᵥ x₁ = Pi.single 1 1 := by
      rw [jordanFourThreePrime_mulVec, hx₁2, hx₁3, zero_smul, one_smul, zero_add]
    exact hAx₁ ▸ (hInv₁ x₁ hx₁).1
  obtain ⟨w, hwW₂, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₂
  have hwW₁ : w ∈ W₁ := by
    rw [vec_eq_span_e0_e1_of_coords_zero (hv2_zero w hwW₂) (hv3_zero w hwW₂)]
    exact W₁.add_mem (W₁.smul_mem (w 0) he₀W₁) (W₁.smul_mem (w 1) he₁W₁)
  have hbot : w ∈ W₁ ⊓ W₂ := ⟨hwW₁, hwW₂⟩
  rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hbot
  exact hw0 hbot

/-- Over any field, `canonicalPair32 l` is indecomposable. -/
theorem isIndecomposablePair_canonicalPair32 (l : F) :
    IsIndecomposablePair (canonicalPair32 l) := by
  rw [← (isSimSimilarPair_jordanFourThreePrime_canonicalPair32 l).isIndecomposablePair_iff,
    isIndecomposablePair_iff, isDecomposablePair_iff_exists_isCompl_invariant]
  rintro ⟨V₁, V₂, hV₁, hV₂, hCompl, hInv₁, hInv₂⟩
  have he₃_sup : (Pi.single 3 1 : Fin 4 → F) ∈ V₁ ⊔ V₂ := by
    rw [hCompl.sup_eq_top]; trivial
  obtain ⟨x₁, hx₁, x₂, hx₂, hx_eq⟩ := Submodule.mem_sup.mp he₃_sup
  by_cases hx₁3 : x₁ 3 = 0
  · have hx₂3 : x₂ 3 ≠ 0 := by
      intro hx₂0
      have h3 := congr_fun hx_eq 3
      simp [hx₁3, hx₂0] at h3
    exact false_of_compl_invariant_pair32 l hV₁ hCompl.symm hInv₂ hInv₁ hx₂ hx₂3
  · exact false_of_compl_invariant_pair32 l hV₂ hCompl hInv₁ hInv₂ hx₁ hx₁3

end Soundness

/-! ### 4. Existence reduction for Case 3 -/

section ExistenceReduction

/-- Subcase 3a reduction on `jordanFourThreePrime`: over any field, every matrix
`caseThreeBlockUpper (single 0 1 1) Q` can be normalized under `matrixStab jordanFourThreePrime`
so that its upper-right `2 × 2` block is `single 1 0 (Q 1 0) + single 1 1 (Q 0 0 + Q 1 1)`. -/
theorem isSimSimilarPair_jordanFourThreePrime_single_zero_one {F : Type*} [Field F]
    (Q : Matrix (Fin 2) (Fin 2) F) :
    IsSimSimilarPair
      (jordanFourThreePrime, caseThreeBlockUpper (single 0 1 1) Q)
      (jordanFourThreePrime,
        caseThreeBlockUpper (single 0 1 1)
          (single 1 0 (Q 1 0) + single 1 1 (Q 0 0 + Q 1 1))) := by
  rw [isSimSimilarPair_same_fst_iff]
  let H : Matrix (Fin 2) (Fin 2) F := single 0 0 (Q 0 1) - single 1 0 (Q 0 0)
  refine ⟨caseThreeBlockUpperGL 1 H, caseThreeBlockUpperGL_mem_matrixStab 1 H, ?_⟩
  rw [caseThreeBlockUpperGL_conj, caseThreeBlockUpper_eq_iff]
  refine ⟨by simp, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Subcase 3a reduction for `jordanFourThree`: over any field, conjugating
`caseThreeBlockUpper (single 0 1 1) Q` back by `swapTwoThreeGL` yields a pair simultaneously
similar to `canonicalPair31 (Q 1 0) (Q 0 0 + Q 1 1)`. -/
theorem isSimSimilarPair_swapTwoThreeGL_conj_single_zero_one {F : Type*} [Field F]
    (Q : Matrix (Fin 2) (Fin 2) F) :
    IsSimSimilarPair
      (jordanFourThree,
        (swapTwoThreeGL (R := F) : Matrix (Fin 4) (Fin 4) F) *
          caseThreeBlockUpper (single 0 1 1) Q *
          (((swapTwoThreeGL (R := F))⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F))
      (canonicalPair31 (Q 1 0) (Q 0 0 + Q 1 1)) :=
  (isSimSimilarPair_jordanFourThree_swapConj _).trans <|
    (isSimSimilarPair_jordanFourThreePrime_single_zero_one Q).trans
      (isSimSimilarPair_jordanFourThreePrime_canonicalPair31 _ _)

/-- In Subcase 3b (`P = 0`), when the upper-right `2 × 2` block `Q` is diagonal, conjugating back
by `swapTwoThreeGL` produces a decomposable pair `(jordanFourThree, ...)`. -/
theorem isDecomposablePair_jordanFourThree_diagonal {F : Type*} [Field F] (l a : F) :
    IsDecomposablePair
      (jordanFourThree,
        (swapTwoThreeGL (R := F) : Matrix (Fin 4) (Fin 4) F) *
          caseThreeBlockUpper 0 (diagonal ![l, a]) *
          (((swapTwoThreeGL (R := F))⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F)) := by
  have hconj :
      (swapTwoThreeGL (R := F) : Matrix (Fin 4) (Fin 4) F) *
          caseThreeBlockUpper 0 (diagonal ![l, a]) *
          (((swapTwoThreeGL (R := F))⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) =
        single 0 1 l + single 2 3 a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  rw [hconj]
  refine isDecomposablePair_of_finset_partition ({0, 1} : Finset (Fin 4))
    ⟨0, by simp⟩ ⟨2, by simp⟩ fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp_all

/-- Subcase 3b reduction over an algebraically closed field: if `(jordanFourThree, T B' T⁻¹)` is
indecomposable with `B' = caseThreeBlockUpper 0 Q`, then it is simultaneously similar to
`canonicalPair32 l` for some `l : F`. -/
theorem exists_canonicalPair32_of_caseThreeBlockUpper_zero {F : Type*} [Field F] [IsAlgClosed F]
    (Q : Matrix (Fin 2) (Fin 2) F)
    (hindec : IsIndecomposablePair
      (jordanFourThree,
        (swapTwoThreeGL (R := F) : Matrix (Fin 4) (Fin 4) F) *
          caseThreeBlockUpper 0 Q *
          (((swapTwoThreeGL (R := F))⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F))) :
    ∃ l : F,
      IsSimSimilarPair
        (jordanFourThree,
          (swapTwoThreeGL (R := F) : Matrix (Fin 4) (Fin 4) F) *
            caseThreeBlockUpper 0 Q *
            (((swapTwoThreeGL (R := F))⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F))
        (canonicalPair32 l) := by
  obtain ⟨G, ⟨l, a, hG⟩ | ⟨l, hG⟩⟩ := exists_conj_fin_two_isAlgClosed Q
  · exfalso
    have hsim₁ := hG ▸ isSimSimilarPair_caseThreeBlockUpper_zero_conj G Q
    have hsim := (isSimSimilarPair_jordanFourThree_swapConj _).trans <|
      hsim₁.trans (isSimSimilarPair_jordanFourThree_swapConj _).symm
    exact (isIndecomposablePair_iff.mp (hsim.isIndecomposablePair_iff.mp hindec))
      (isDecomposablePair_jordanFourThree_diagonal l a)
  · refine ⟨l, (isSimSimilarPair_jordanFourThree_swapConj _).trans <|
      (hG ▸ isSimSimilarPair_caseThreeBlockUpper_zero_conj G Q).trans
        (isSimSimilarPair_jordanFourThreePrime_canonicalPair32 l)⟩

/-- Over an algebraically closed field, every indecomposable commuting nilpotent pair of `4 × 4`
matrices with first component `jordanFourThree` is simultaneously similar to `canonicalPair31 l m`
or `canonicalPair32 l`. -/
theorem exists_canonicalPair_of_jordanFourThree {F : Type*} [Field F] [IsAlgClosed F]
    {B : Matrix (Fin 4) (Fin 4) F}
    (hcomm : IsCommNilpotentPair (jordanFourThree, B))
    (hindec : IsIndecomposablePair (jordanFourThree, B)) :
    (∃ l m : F, IsSimSimilarPair (jordanFourThree, B) (canonicalPair31 l m)) ∨
      (∃ l : F, IsSimSimilarPair (jordanFourThree, B) (canonicalPair32 l)) := by
  let B' : Matrix (Fin 4) (Fin 4) F :=
    (((swapTwoThreeGL (R := F))⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * B *
      (swapTwoThreeGL (R := F) : Matrix (Fin 4) (Fin 4) F)
  have hB_eq :
      (swapTwoThreeGL (R := F) : Matrix (Fin 4) (Fin 4) F) * B' *
        (((swapTwoThreeGL (R := F))⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) = B := by
    simp only [B', swapTwoThreeGL_inv, coe_swapTwoThreeGL]
    exact swapTwoThreeMatrix_conj_invol B
  have hB'_nilC : B' ∈ nilC (jordanFourThreePrime (R := F)) := by
    rw [mem_nilC_jordanFourThreePrime_iff_conj, hB_eq]
    exact (isCommNilpotentPair_iff_mem_nilC.mp hcomm).2
  obtain ⟨P, Q, hP, hB'_block⟩ := mem_nilC_jordanFourThreePrime_iff.mp hB'_nilC
  obtain ⟨G, hG | hG⟩ := exists_conj_fin_two_of_sq_eq_zero hP
  · let Q₁ : Matrix (Fin 2) (Fin 2) F :=
      ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * Q * (G : Matrix (Fin 2) (Fin 2) F)
    have hsim_block :
        IsSimSimilarPair
          (jordanFourThreePrime, caseThreeBlockUpper P Q)
          (jordanFourThreePrime, caseThreeBlockUpper (single 0 1 1) Q₁) := by
      rw [← hG]
      exact isSimSimilarPair_caseThreeBlockUpper_conj_zero G P Q
    have hsim : IsSimSimilarPair (jordanFourThree, B)
        (canonicalPair31 (Q₁ 1 0) (Q₁ 0 0 + Q₁ 1 1)) := by
      rw [← hB_eq, hB'_block]
      exact (isSimSimilarPair_jordanFourThree_swapConj _).trans <|
        hsim_block.trans <|
          (isSimSimilarPair_jordanFourThree_swapConj _).symm.trans
            (isSimSimilarPair_swapTwoThreeGL_conj_single_zero_one Q₁)
    exact Or.inl ⟨Q₁ 1 0, Q₁ 0 0 + Q₁ 1 1, hsim⟩
  · let Q₁ : Matrix (Fin 2) (Fin 2) F :=
      ((G⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * Q * (G : Matrix (Fin 2) (Fin 2) F)
    have hsim_block :
        IsSimSimilarPair
          (jordanFourThreePrime, caseThreeBlockUpper P Q)
          (jordanFourThreePrime, caseThreeBlockUpper 0 Q₁) := by
      rw [← hG]
      exact isSimSimilarPair_caseThreeBlockUpper_conj_zero G P Q
    have hsimB :
        IsSimSimilarPair (jordanFourThree, B)
          (jordanFourThree,
            (swapTwoThreeGL (R := F) : Matrix (Fin 4) (Fin 4) F) *
              caseThreeBlockUpper 0 Q₁ *
              (((swapTwoThreeGL (R := F))⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F)) := by
      rw [← hB_eq, hB'_block]
      exact (isSimSimilarPair_jordanFourThree_swapConj _).trans <|
        hsim_block.trans (isSimSimilarPair_jordanFourThree_swapConj _).symm
    obtain ⟨l, hl⟩ := exists_canonicalPair32_of_caseThreeBlockUpper_zero Q₁
      (hsimB.isIndecomposablePair_iff.mp hindec)
    exact Or.inr ⟨l, hsimB.trans hl⟩

end ExistenceReduction

/-! ### 5. Uniqueness within Case 3 (over any field) -/

section Uniqueness

variable {F : Type*} [Field F]

/-- Over any field, no pair in family `canonicalPair31` is simultaneously similar to any pair in
family `canonicalPair32`. -/
theorem not_isSimSimilarPair_canonicalPair31_canonicalPair32 (l m l' : F) :
    ¬ IsSimSimilarPair (canonicalPair31 l m) (canonicalPair32 l') := by
  intro h
  have h' :
      IsSimSimilarPair
        (jordanFourThreePrime,
          caseThreeBlockUpper (single 0 1 1) (single 1 0 l + single 1 1 m))
        (jordanFourThreePrime,
          caseThreeBlockUpper 0 (l' • (1 : Matrix (Fin 2) (Fin 2) F) + single 0 1 1)) :=
    (isSimSimilarPair_jordanFourThreePrime_canonicalPair31 l m).trans <|
      h.trans (isSimSimilarPair_jordanFourThreePrime_canonicalPair32 l').symm
  rw [isSimSimilarPair_same_fst_iff] at h'
  obtain ⟨X, hX, hconj⟩ := h'
  obtain ⟨G, H, hX_eq⟩ := mem_matrixStab_jordanFourThreePrime_iff.mp hX
  have hX_gl : X = caseThreeBlockUpperGL G H := by
    ext i j
    exact congr_fun (congr_fun hX_eq i) j
  rw [hX_gl, caseThreeBlockUpperGL_conj, caseThreeBlockUpper_eq_iff] at hconj
  exact not_exists_conj_single_zero_fin_two ⟨G, hconj.1⟩

/-- Over any field, two pairs `canonicalPair31 l m` and `canonicalPair31 l' m'` are simultaneously
similar if and only if `(l, m) = (l', m')`. -/
theorem isSimSimilarPair_canonicalPair31_iff {l m l' m' : F} :
    IsSimSimilarPair (canonicalPair31 l m) (canonicalPair31 l' m') ↔ l = l' ∧ m = m' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' :
        IsSimSimilarPair
          (jordanFourThreePrime,
            caseThreeBlockUpper (single 0 1 1) (single 1 0 l + single 1 1 m))
          (jordanFourThreePrime,
            caseThreeBlockUpper (single 0 1 1) (single 1 0 l' + single 1 1 m')) :=
      (isSimSimilarPair_jordanFourThreePrime_canonicalPair31 l m).trans <|
        h.trans (isSimSimilarPair_jordanFourThreePrime_canonicalPair31 l' m').symm
    obtain ⟨X, hXA, hXB⟩ := isSimSimilarPair_iff_exists_mul_eq.mp h'
    have hXstab : X ∈ matrixStab (jordanFourThreePrime (R := F)) :=
      mem_matrixStab_iff_mul_eq.mpr hXA
    obtain ⟨G, H, hX_eq⟩ := mem_matrixStab_jordanFourThreePrime_iff.mp hXstab
    rw [hX_eq, caseThreeBlockUpper_mul, caseThreeBlockUpper_mul,
      caseThreeBlockUpper_eq_iff] at hXB
    obtain ⟨hPG, hQH⟩ := hXB
    obtain ⟨hG10, hG00⟩ := commute_single_zero_one_fin_two_iff.mp hPG.symm
    have hdetG : (G : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
      IsUnit.ne_zero (Matrix.isUnit_iff_isUnit_det _ |>.mp G.isUnit)
    rw [det_fin_two, hG10, mul_zero, sub_zero, ← hG00] at hdetG
    have hx : (G : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := left_ne_zero_of_mul hdetG
    have h00 : H 1 0 = (G : Matrix (Fin 2) (Fin 2) F) 0 1 * l' := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hG10] using congr_fun (congr_fun hQH 0) 0
    have h10 : l * (G : Matrix (Fin 2) (Fin 2) F) 0 0 =
        (G : Matrix (Fin 2) (Fin 2) F) 0 0 * l' := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hG10, ← hG00] using
        congr_fun (congr_fun hQH 1) 0
    have h11 : l * (G : Matrix (Fin 2) (Fin 2) F) 0 1 +
        m * (G : Matrix (Fin 2) (Fin 2) F) 0 0 =
        (G : Matrix (Fin 2) (Fin 2) F) 0 0 * m' + H 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hG10, ← hG00] using
        congr_fun (congr_fun hQH 1) 1
    have hl : l = l' := mul_left_cancel₀ hx (by linear_combination h10)
    have hm : m = m' := mul_left_cancel₀ hx (by
      linear_combination h11 + h00 - (G : Matrix (Fin 2) (Fin 2) F) 0 1 * hl)
    exact ⟨hl, hm⟩
  · rintro ⟨rfl, rfl⟩
    exact isSimSimilarPair_refl _

/-- Over any field, two pairs `canonicalPair32 l` and `canonicalPair32 l'` are simultaneously
similar if and only if `l = l'`. -/
theorem isSimSimilarPair_canonicalPair32_iff {l l' : F} :
    IsSimSimilarPair (canonicalPair32 l) (canonicalPair32 l') ↔ l = l' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' :
        IsSimSimilarPair
          (jordanFourThreePrime,
            caseThreeBlockUpper 0 (l • (1 : Matrix (Fin 2) (Fin 2) F) + single 0 1 1))
          (jordanFourThreePrime,
            caseThreeBlockUpper 0 (l' • (1 : Matrix (Fin 2) (Fin 2) F) + single 0 1 1)) :=
      (isSimSimilarPair_jordanFourThreePrime_canonicalPair32 l).trans <|
        h.trans (isSimSimilarPair_jordanFourThreePrime_canonicalPair32 l').symm
    rw [isSimSimilarPair_same_fst_iff] at h'
    obtain ⟨X, hX, hconj⟩ := h'
    obtain ⟨G, H, hX_eq⟩ := mem_matrixStab_jordanFourThreePrime_iff.mp hX
    have hX_gl : X = caseThreeBlockUpperGL G H := by
      ext i j
      exact congr_fun (congr_fun hX_eq i) j
    rw [hX_gl, caseThreeBlockUpperGL_conj] at hconj
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, sub_zero,
      caseThreeBlockUpper_eq_iff, true_and] at hconj
    exact eq_of_conj_smul_one_add_single_fin_two hconj
  · rintro rfl
    exact isSimSimilarPair_refl _

end Uniqueness

end Papers.arxiv_2303_15862
