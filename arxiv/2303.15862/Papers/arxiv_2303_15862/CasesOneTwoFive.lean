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

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2303_15862.CanonicalForms
public import Papers.arxiv_2303_15862.Defs

import Papers.arxiv_2303_15862.Decomposability
import Papers.arxiv_2303_15862.JordanNormalForm

/-!
# Commuting Nilpotent 4×4 Pairs for Jordan Partitions `[4]`, `[3, 1]`, and `[1, 1, 1, 1]`

This module formalizes Cases 1, 2, and 5 of the simultaneous similarity classification of
indecomposable pairs of commuting nilpotent $4 \times 4$ matrices from Jiuzhao Hua,
*Canonical forms for pairs of commuting nilpotent $4 \times 4$ matrices under simultaneous
similarity* (`arXiv:2303.15862v1`). Because all Jordan reductions and stabilizer orbit
normalizations in these three cases are rational, every classification, indecomposability, and
uniqueness theorem in this module holds over an arbitrary field `F`.

## Main declarations

- **Regular nilpotent Jordan block (`jordanFourOne`, partition `[4]`)**:
  - `Papers.arxiv_2303_15862.caseOneStabMatrix`,
    `Papers.arxiv_2303_15862.caseOneStabMatrix_def`,
    `Papers.arxiv_2303_15862.caseOneStabMatrix_apply`: upper-Toeplitz centralizer matrices
    `x • 1 + y • J + z • J ^ 2 + w • J ^ 3`.
  - `Papers.arxiv_2303_15862.mem_matrixStab_jordanFourOne_iff`,
    `Papers.arxiv_2303_15862.mem_nilC_jordanFourOne_iff`: explicit stabilizer and nilpotent
    centralizer descriptions over a field.
  - `Papers.arxiv_2303_15862.stab_conj_eq_self_of_mem_nilC_jordanFourOne`: triviality of the
    conjugation action of `matrixStab jordanFourOne` on `nilC jordanFourOne`.
  - `Papers.arxiv_2303_15862.isCommNilpotentPair_canonicalPair11`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_canonicalPair11`,
    `Papers.arxiv_2303_15862.exists_canonicalPair_of_jordanFourOne`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_canonicalPair11_iff`: commuting nilpotency,
    indecomposability, orbit reduction, and parameter uniqueness for `canonicalPair11`.
- **Subregular nilpotent Jordan matrix (`jordanFourTwo`, partition `[3, 1]`)**:
  - `Papers.arxiv_2303_15862.caseTwoStabMatrix`,
    `Papers.arxiv_2303_15862.caseTwoStabMatrix_def`,
    `Papers.arxiv_2303_15862.caseTwoStabMatrix_apply`,
    `Papers.arxiv_2303_15862.caseTwoNilCMatrix`,
    `Papers.arxiv_2303_15862.caseTwoNilCMatrix_def`,
    `Papers.arxiv_2303_15862.caseTwoNilCMatrix_apply`: explicit six-parameter centralizer matrices
    and four-parameter nilpotent centralizer matrices.
  - `Papers.arxiv_2303_15862.mem_matrixStab_jordanFourTwo_iff`,
    `Papers.arxiv_2303_15862.mem_nilC_jordanFourTwo_iff`: stabilizer and nilpotent centralizer
    characterizations over a field.
  - `Papers.arxiv_2303_15862.conj_caseTwoNilCMatrix_of_eq_caseTwoStabMatrix`: explicit conjugation
    formula for `matrixStab jordanFourTwo` acting on `nilC jordanFourTwo`.
  - `Papers.arxiv_2303_15862.isDecomposablePair_caseTwoNilCMatrix_zero_zero`: decomposability when
    both off-block coupling parameters vanish.
  - `Papers.arxiv_2303_15862.isCommNilpotentPair_canonicalPair21`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_canonicalPair21`,
    `Papers.arxiv_2303_15862.isCommNilpotentPair_canonicalPair22`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_canonicalPair22`,
    `Papers.arxiv_2303_15862.exists_canonicalPair_of_jordanFourTwo`: commuting nilpotency,
    indecomposability, and orbit reduction to `canonicalPair21` or `canonicalPair22`.
  - `Papers.arxiv_2303_15862.not_isSimSimilarPair_canonicalPair21_canonicalPair22`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_canonicalPair21_iff`,
    `Papers.arxiv_2303_15862.isSimSimilarPair_canonicalPair22_iff`: disjointness and parameter
    uniqueness of the two canonical families with first matrix `jordanFourTwo`.
- **Zero Jordan representative (`jordanFourFive`, partition `[1, 1, 1, 1]`)**:
  - `Papers.arxiv_2303_15862.matrixStab_jordanFourFive_eq_top`,
    `Papers.arxiv_2303_15862.mem_nilC_jordanFourFive_iff`: full general linear stabilizer and
    fourth-power nilpotent cone characterization of `nilC jordanFourFive`.
  - `Papers.arxiv_2303_15862.one_notMem_nilC_jordanFourFive`,
    `Papers.arxiv_2303_15862.nilC_jordanFourFive_ne_univ`,
    `Papers.arxiv_2303_15862.one_notMem_nilC_jordanFourFive_complex`,
    `Papers.arxiv_2303_15862.nilC_jordanFourFive_complex_ne_univ`: non-degenerate counterexamples
    witnessing that `nilC jordanFourFive` is a proper subset of `Matrix (Fin 4) (Fin 4) R`.
  - `Papers.arxiv_2303_15862.isCommNilpotentPair_canonicalPair51`,
    `Papers.arxiv_2303_15862.isIndecomposablePair_canonicalPair51`,
    `Papers.arxiv_2303_15862.exists_canonicalPair_of_jordanFourFive`: commuting nilpotency,
    indecomposability, and reduction of every indecomposable pair `(0, B)` to `canonicalPair51`.

## Source correspondence

- **Section 2, Case 1** (`arXiv:2303.15862v1`, `main.tex` lines 334–374): stabilizer, nilpotent
  centralizer, trivial conjugation action, indecomposability, and uniqueness for `(1.1)`.
- **Section 2, Case 2** (`arXiv:2303.15862v1`, `main.tex` lines 375–499): stabilizer, nilpotent
  centralizer, conjugation formula, decomposable locus $\sigma = \tau = 0$, orbit reduction to
  `(2.1)` and `(2.2)`, indecomposability, and within-case uniqueness.
- **Section 2, Case 5** (`arXiv:2303.15862v1`, `main.tex` lines 1545–1570): stabilizer, nilpotent
  centralizer, and Jordan reduction of indecomposable `(0, B)` pairs to `(5.1)`.

## Formalization Notes

- In Section 2, Case 5 (`arXiv:2303.15862v1`, `main.tex` line 1557), for $A = 0$ the text writes
  $\mathrm{NilC}(A) = \mathrm{Mat}(4, \mathbb{F})$ in place of the nilpotent cone
  $\{B \in \mathrm{Mat}(4, \mathbb{F}) : B^4 = 0\}$
  (`Papers.arxiv_2303_15862.mem_nilC_jordanFourFive_iff`). Over any nontrivial semiring, and in
  particular over the algebraically closed field $\mathbb{C}$, the identity matrix $I_4$ commutes
  with $0$ but satisfies $I_4^4 = I_4 \neq 0$, so $I_4 \notin \mathrm{NilC}(0)$ and
  $\mathrm{NilC}(0) \neq \mathrm{Mat}(4, \mathbb{F})$
  (`Papers.arxiv_2303_15862.one_notMem_nilC_jordanFourFive`,
  `Papers.arxiv_2303_15862.nilC_jordanFourFive_ne_univ`,
  `Papers.arxiv_2303_15862.one_notMem_nilC_jordanFourFive_complex`,
  `Papers.arxiv_2303_15862.nilC_jordanFourFive_complex_ne_univ`). The subsequent Jordan normal
  form reduction on lines 1557–1569 implicitly uses the nilpotency of $B$ from the standing pair
  hypothesis and remains valid (`Papers.arxiv_2303_15862.exists_canonicalPair_of_jordanFourFive`).
-/

public section

namespace Papers.arxiv_2303_15862

open Matrix

/-! ### Shared helpers on powers of Jordan blocks and `GL (Fin 4)` conjugation -/

section Helpers

private lemma gl_conj_eq_of_mul_eq {R : Type*} [CommRing R] (X : GL (Fin 4) R)
    {M N : Matrix (Fin 4) (Fin 4) R}
    (h : M * (X : Matrix (Fin 4) (Fin 4) R) = (X : Matrix (Fin 4) (Fin 4) R) * N) :
    ((X⁻¹ : GL (Fin 4) R) : Matrix (Fin 4) (Fin 4) R) * M * (X : Matrix (Fin 4) (Fin 4) R) = N := by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

private lemma jordanFourOne_pow_three {R : Type*} [Semiring R] :
    (jordanFourOne (R := R)) ^ 3 = single 0 3 1 := by
  rw [jordanFourOne_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_three, Matrix.mul_apply, Fin.sum_univ_four]

private lemma jordanFourOne_pow_four {R : Type*} [Semiring R] :
    (jordanFourOne (R := R)) ^ 4 = 0 := by
  rw [pow_succ, jordanFourOne_pow_three, jordanFourOne_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma jordanFourOne_pow_three_ne_zero {R : Type*} [Semiring R] [Nontrivial R] :
    (jordanFourOne (R := R)) ^ 3 ≠ 0 := by
  intro h
  have h03 := congr_fun (congr_fun h 0) 3
  rw [jordanFourOne_pow_three] at h03
  simp at h03

private lemma jordanFourTwo_sq {R : Type*} [Semiring R] :
    (jordanFourTwo (R := R)) ^ 2 = single 0 2 1 := by
  rw [jordanFourTwo_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_four]

private lemma jordanFourTwo_pow_three {R : Type*} [Semiring R] :
    (jordanFourTwo (R := R)) ^ 3 = 0 := by
  rw [pow_succ, jordanFourTwo_sq, jordanFourTwo_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma jordanFourTwo_pow_four {R : Type*} [Semiring R] :
    (jordanFourTwo (R := R)) ^ 4 = 0 := by
  rw [pow_succ, jordanFourTwo_pow_three, Matrix.zero_mul]

private lemma jordanFourTwo_sq_ne_zero {R : Type*} [Semiring R] [Nontrivial R] :
    (jordanFourTwo (R := R)) ^ 2 ≠ 0 := by
  intro h
  have h02 := congr_fun (congr_fun h 0) 2
  rw [jordanFourTwo_sq] at h02
  simp at h02

end Helpers

/-! ### 1. Classification for `jordanFourOne` (partition `[4]`) -/

section CaseOneDefs

variable {R : Type*} [Semiring R]

/-- Upper-Toeplitz `4 × 4` matrix `x • 1 + y • J + z • J ^ 2 + w • J ^ 3` parametrizing the
centralizer of the single-block nilpotent Jordan matrix `J = jordanFourOne`. -/
def caseOneStabMatrix (x y z w : R) : Matrix (Fin 4) (Fin 4) R :=
  x • 1 + y • jordanFourOne + z • jordanFourOne ^ 2 + w • jordanFourOne ^ 3

/-- Definitional unfolding of `caseOneStabMatrix`. -/
theorem caseOneStabMatrix_def (x y z w : R) :
    caseOneStabMatrix x y z w =
      x • 1 + y • jordanFourOne + z • jordanFourOne ^ 2 + w • jordanFourOne ^ 3 := by
  rfl

@[simp, grind =]
theorem caseOneStabMatrix_apply (x y z w : R) (i j : Fin 4) :
    caseOneStabMatrix x y z w i j =
      if i = j then x
      else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 3) then y
      else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 3) then z
      else if i.1 = 0 ∧ j.1 = 3 then w else 0 := by
  rw [caseOneStabMatrix_def, jordanFourOne_def]
  fin_cases i <;> fin_cases j <;> simp [sq, pow_three, Matrix.mul_apply, Fin.sum_univ_four]

private lemma mul_jordanFourOne_eq_iff {M : Matrix (Fin 4) (Fin 4) R} :
    jordanFourOne * M = M * jordanFourOne ↔
      ∃ x y z w : R, M = caseOneStabMatrix x y z w := by
  constructor
  · intro h
    have e30 : M 3 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using (congr_fun (congr_fun h 3) 1).symm
    have e31 : M 3 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using (congr_fun (congr_fun h 3) 2).symm
    have e32 : M 3 2 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using (congr_fun (congr_fun h 3) 3).symm
    have e20 : M 2 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four, e31] using (congr_fun (congr_fun h 2) 1).symm
    have e21 : M 2 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four, e32] using (congr_fun (congr_fun h 2) 2).symm
    have e22 : M 3 3 = M 2 2 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 2) 3
    have e10 : M 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four, e21] using (congr_fun (congr_fun h 1) 1).symm
    have e11 : M 2 2 = M 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 1) 2
    have e12 : M 2 3 = M 1 2 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 1) 3
    have e00 : M 1 1 = M 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 0) 1
    have e01 : M 1 2 = M 0 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 0) 2
    have e02 : M 1 3 = M 0 2 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 0) 3
    refine ⟨M 0 0, M 0 1, M 0 2, M 0 3, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e30, e31, e32, e20, e21, e22, e10, e11, e12, e00, e01, e02]
  · rintro ⟨x, y, z, w, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma canonicalB11_eq_caseOneStabMatrix_zero (l m n : R) :
    canonicalB11 l m n = caseOneStabMatrix 0 l m n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma caseOneStabMatrix_pow_four_zero_zero (x y z w : R) :
    (caseOneStabMatrix x y z w ^ 4) 0 0 = x ^ 4 := by
  have h00_2 : (caseOneStabMatrix x y z w ^ 2) 0 0 = x ^ 2 := by
    simp [sq, Matrix.mul_apply]
  have h00_3 : (caseOneStabMatrix x y z w ^ 3) 0 0 = x ^ 3 := by
    rw [pow_succ _ 2, pow_succ x 2, Matrix.mul_apply, Fin.sum_univ_four]
    simp [h00_2]
  rw [pow_succ _ 3, pow_succ x 3, Matrix.mul_apply, Fin.sum_univ_four]
  simp [h00_3]

private lemma canonicalB11_pow_four (l m n : R) :
    (canonicalB11 l m n) ^ 4 = 0 := by
  have h2 : ∀ i j : Fin 4, (canonicalB11 l m n ^ 2) i j =
      if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 3) then l ^ 2
      else if i.1 = 0 ∧ j.1 = 3 then l * m + m * l else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_four]
  have h4 : canonicalB11 l m n ^ 4 = canonicalB11 l m n ^ 2 * canonicalB11 l m n ^ 2 := by
    rw [pow_succ, pow_succ, Matrix.mul_assoc, ← sq]
  rw [h4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, h2]

end CaseOneDefs

section CaseOneField

variable {F : Type*} [Field F]

/-- Over a field, an invertible `4 × 4` matrix `X` lies in the stabilizer of `jordanFourOne` if and
only if its underlying matrix is an upper-Toeplitz matrix `caseOneStabMatrix x y z w` with nonzero
diagonal entry `x`. -/
theorem mem_matrixStab_jordanFourOne_iff {X : GL (Fin 4) F} :
    X ∈ matrixStab (jordanFourOne (R := F)) ↔
      ∃ x y z w : F, x ≠ 0 ∧ (X : Matrix (Fin 4) (Fin 4) F) = caseOneStabMatrix x y z w := by
  rw [mem_matrixStab_iff_mul_eq]
  constructor
  · intro h
    obtain ⟨x, y, z, w, hX⟩ := mul_jordanFourOne_eq_iff.mp h
    refine ⟨x, y, z, w, ?_, hX⟩
    intro hx
    have hinv := congr_fun (congr_fun (Units.mul_inv X) 3) 3
    change ((X : Matrix (Fin 4) (Fin 4) F) * ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F))
        3 3 = (1 : Matrix (Fin 4) (Fin 4) F) 3 3 at hinv
    rw [hX, hx] at hinv
    simp [Matrix.mul_apply] at hinv
  · rintro ⟨x, y, z, w, -, hX⟩
    exact mul_jordanFourOne_eq_iff.mpr ⟨x, y, z, w, hX⟩

/-- Over a field, a `4 × 4` matrix `B` lies in the nilpotent centralizer of `jordanFourOne` if and
only if `B` has the strictly upper-Toeplitz form `canonicalB11 l m n`. -/
theorem mem_nilC_jordanFourOne_iff {B : Matrix (Fin 4) (Fin 4) F} :
    B ∈ nilC (jordanFourOne (R := F)) ↔ ∃ l m n : F, B = canonicalB11 l m n := by
  rw [mem_nilC_iff]
  constructor
  · rintro ⟨hB4, hcomm⟩
    obtain ⟨x, l, m, n, rfl⟩ := mul_jordanFourOne_eq_iff.mp hcomm
    have hx4 : x ^ 4 = 0 := by
      have h00 := congr_fun (congr_fun hB4 0) 0
      rw [caseOneStabMatrix_pow_four_zero_zero] at h00
      exact h00
    have hx : x = 0 := eq_zero_of_pow_eq_zero hx4
    exact ⟨l, m, n, by rw [hx, canonicalB11_eq_caseOneStabMatrix_zero]⟩
  · rintro ⟨l, m, n, rfl⟩
    exact ⟨canonicalB11_pow_four l m n,
      mul_jordanFourOne_eq_iff.mpr ⟨0, l, m, n, canonicalB11_eq_caseOneStabMatrix_zero l m n⟩⟩

/-- Every element of `matrixStab jordanFourOne` acts trivially by conjugation on every matrix in
`nilC jordanFourOne`. -/
theorem stab_conj_eq_self_of_mem_nilC_jordanFourOne {X : GL (Fin 4) F}
    (hX : X ∈ matrixStab (jordanFourOne (R := F))) {B : Matrix (Fin 4) (Fin 4) F}
    (hB : B ∈ nilC (jordanFourOne (R := F))) :
    ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * B * (X : Matrix (Fin 4) (Fin 4) F) = B := by
  obtain ⟨x, y, z, w, -, hXeq⟩ := mem_matrixStab_jordanFourOne_iff.mp hX
  obtain ⟨l, m, n, rfl⟩ := mem_nilC_jordanFourOne_iff.mp hB
  apply gl_conj_eq_of_mul_eq
  rw [hXeq]
  have h1 : l * x = x * l := by ring
  have h2 : l * y + m * x = x * m + y * l := by ring
  have h3 : l * z + m * y + n * x = x * n + y * m + z * l := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, h1, h2, h3]

/-- Every canonical pair `canonicalPair11 l m n` is a commuting nilpotent pair. -/
theorem isCommNilpotentPair_canonicalPair11 (l m n : F) :
    IsCommNilpotentPair (canonicalPair11 l m n) := by
  rw [canonicalPair11_def, isCommNilpotentPair_iff_mem_nilC]
  exact ⟨jordanFourOne_pow_four, mem_nilC_jordanFourOne_iff.mpr ⟨l, m, n, rfl⟩⟩

/-- Every canonical pair `canonicalPair11 l m n` over a field is indecomposable. -/
theorem isIndecomposablePair_canonicalPair11 (l m n : F) :
    IsIndecomposablePair (canonicalPair11 l m n) := by
  rw [canonicalPair11_def]
  exact isIndecomposablePair_of_pow_three_ne_zero_left
    jordanFourOne_pow_four jordanFourOne_pow_three_ne_zero

/-- Every commuting nilpotent pair over a field whose first matrix is `jordanFourOne` is equal
(and hence simultaneously similar) to `canonicalPair11 l m n` for some `l, m, n : F`. -/
theorem exists_canonicalPair_of_jordanFourOne {B : Matrix (Fin 4) (Fin 4) F}
    (hcomm : IsCommNilpotentPair (jordanFourOne, B)) :
    ∃ l m n : F, (jordanFourOne, B) = canonicalPair11 l m n ∧
      IsSimSimilarPair (jordanFourOne, B) (canonicalPair11 l m n) := by
  obtain ⟨-, hB⟩ := isCommNilpotentPair_iff_mem_nilC.mp hcomm
  obtain ⟨l, m, n, rfl⟩ := mem_nilC_jordanFourOne_iff.mp hB
  refine ⟨l, m, n, (canonicalPair11_def l m n).symm, ?_⟩
  rw [← canonicalPair11_def]

/-- Two canonical pairs `canonicalPair11 l m n` and `canonicalPair11 l' m' n'` over a field are
simultaneously similar if and only if their parameters coincide. -/
theorem isSimSimilarPair_canonicalPair11_iff {l m n l' m' n' : F} :
    IsSimSimilarPair (canonicalPair11 l m n) (canonicalPair11 l' m' n') ↔
      l = l' ∧ m = m' ∧ n = n' := by
  constructor
  · intro h
    rw [canonicalPair11_def, canonicalPair11_def, isSimSimilarPair_same_fst_iff] at h
    obtain ⟨X, hX, hconj⟩ := h
    rw [stab_conj_eq_self_of_mem_nilC_jordanFourOne hX
      (mem_nilC_jordanFourOne_iff.mpr ⟨l, m, n, rfl⟩)] at hconj
    exact ⟨by simpa using congr_fun (congr_fun hconj 0) 1,
      by simpa using congr_fun (congr_fun hconj 0) 2,
      by simpa using congr_fun (congr_fun hconj 0) 3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact isSimSimilarPair_refl _

end CaseOneField

/-! ### 2. Classification for `jordanFourTwo` (partition `[3, 1]`) -/

section CaseTwoDefs

variable {R : Type*} [Semiring R]

/-- Six-parameter `4 × 4` matrix parametrizing the centralizer of `jordanFourTwo`. -/
def caseTwoStabMatrix (x y z w s t : R) : Matrix (Fin 4) (Fin 4) R :=
  single 0 0 x + single 1 1 x + single 2 2 x +
    single 0 1 y + single 1 2 y + single 0 2 z +
    single 3 3 w + single 0 3 s + single 3 2 t

/-- Definitional unfolding of `caseTwoStabMatrix`. -/
theorem caseTwoStabMatrix_def (x y z w s t : R) :
    caseTwoStabMatrix x y z w s t =
      single 0 0 x + single 1 1 x + single 2 2 x +
        single 0 1 y + single 1 2 y + single 0 2 z +
        single 3 3 w + single 0 3 s + single 3 2 t := by
  rfl

@[simp, grind =]
theorem caseTwoStabMatrix_apply (x y z w s t : R) (i j : Fin 4) :
    caseTwoStabMatrix x y z w s t i j =
      if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) ∨ (i.1 = 2 ∧ j.1 = 2) then x
      else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) then y
      else if i.1 = 0 ∧ j.1 = 2 then z
      else if i.1 = 3 ∧ j.1 = 3 then w
      else if i.1 = 0 ∧ j.1 = 3 then s
      else if i.1 = 3 ∧ j.1 = 2 then t else 0 := by
  fin_cases i <;> fin_cases j <;> simp [caseTwoStabMatrix]

/-- Four-parameter `4 × 4` matrix parametrizing the nilpotent centralizer of `jordanFourTwo`. -/
def caseTwoNilCMatrix (a b s t : R) : Matrix (Fin 4) (Fin 4) R :=
  single 0 1 a + single 1 2 a + single 0 2 b + single 0 3 s + single 3 2 t

/-- Definitional unfolding of `caseTwoNilCMatrix`. -/
theorem caseTwoNilCMatrix_def (a b s t : R) :
    caseTwoNilCMatrix a b s t =
      single 0 1 a + single 1 2 a + single 0 2 b + single 0 3 s + single 3 2 t := by
  rfl

@[simp, grind =]
theorem caseTwoNilCMatrix_apply (a b s t : R) (i j : Fin 4) :
    caseTwoNilCMatrix a b s t i j =
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) then a
      else if i.1 = 0 ∧ j.1 = 2 then b
      else if i.1 = 0 ∧ j.1 = 3 then s
      else if i.1 = 3 ∧ j.1 = 2 then t else 0 := by
  fin_cases i <;> fin_cases j <;> simp [caseTwoNilCMatrix]

private lemma mul_jordanFourTwo_eq_iff {M : Matrix (Fin 4) (Fin 4) R} :
    jordanFourTwo * M = M * jordanFourTwo ↔
      ∃ x y z w s t : R, M = caseTwoStabMatrix x y z w s t := by
  constructor
  · intro h
    have e20 : M 2 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using (congr_fun (congr_fun h 2) 1).symm
    have e21 : M 2 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using (congr_fun (congr_fun h 2) 2).symm
    have e30 : M 3 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using (congr_fun (congr_fun h 3) 1).symm
    have e31 : M 3 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using (congr_fun (congr_fun h 3) 2).symm
    have e10 : M 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four, e21] using (congr_fun (congr_fun h 1) 1).symm
    have e11 : M 2 2 = M 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 1) 2
    have e23 : M 2 3 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 1) 3
    have e00 : M 1 1 = M 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 0) 1
    have e01 : M 1 2 = M 0 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 0) 2
    have e13 : M 1 3 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_four] using congr_fun (congr_fun h 0) 3
    refine ⟨M 0 0, M 0 1, M 0 2, M 3 3, M 0 3, M 3 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e20, e21, e30, e31, e10, e11, e23, e00, e01, e13]
  · rintro ⟨x, y, z, w, s, t, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma caseTwoNilCMatrix_eq_caseTwoStabMatrix_zero (a b s t : R) :
    caseTwoNilCMatrix a b s t = caseTwoStabMatrix 0 a b 0 s t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma canonicalB21_eq_caseTwoNilCMatrix (l m : R) :
    canonicalB21 l m = caseTwoNilCMatrix l 0 m 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma canonicalB22_eq_caseTwoNilCMatrix (l : R) :
    canonicalB22 l = caseTwoNilCMatrix l 0 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma caseTwoStabMatrix_pow_four_zero_zero (x y z w s t : R) :
    (caseTwoStabMatrix x y z w s t ^ 4) 0 0 = x ^ 4 := by
  have h00_2 : (caseTwoStabMatrix x y z w s t ^ 2) 0 0 = x ^ 2 := by
    simp [sq, Matrix.mul_apply]
  have h00_3 : (caseTwoStabMatrix x y z w s t ^ 3) 0 0 = x ^ 3 := by
    rw [pow_succ _ 2, pow_succ x 2, Matrix.mul_apply, Fin.sum_univ_four]
    simp [h00_2]
  rw [pow_succ _ 3, pow_succ x 3, Matrix.mul_apply, Fin.sum_univ_four]
  simp [h00_3]

private lemma caseTwoStabMatrix_zero_pow_four_three_three (y z w s t : R) :
    (caseTwoStabMatrix 0 y z w s t ^ 4) 3 3 = w ^ 4 := by
  have h23_2 : (caseTwoStabMatrix 0 y z w s t ^ 2) 2 3 = 0 := by
    simp [sq, Matrix.mul_apply]
  have h33_2 : (caseTwoStabMatrix 0 y z w s t ^ 2) 3 3 = w ^ 2 := by
    simp [sq, Matrix.mul_apply, Fin.sum_univ_four]
  have h23_3 : (caseTwoStabMatrix 0 y z w s t ^ 3) 2 3 = 0 := by
    rw [pow_succ', Matrix.mul_apply]
    simp
  have h33_3 : (caseTwoStabMatrix 0 y z w s t ^ 3) 3 3 = w ^ 3 := by
    rw [pow_succ' _ 2, pow_succ' w 2, Matrix.mul_apply, Fin.sum_univ_four]
    simp [h23_2, h33_2]
  rw [pow_succ' _ 3, pow_succ' w 3, Matrix.mul_apply, Fin.sum_univ_four]
  simp [h23_3, h33_3]

private lemma caseTwoNilCMatrix_pow_three (a b s t : R) :
    (caseTwoNilCMatrix a b s t) ^ 3 = 0 := by
  have h2 : ∀ i j : Fin 4, (caseTwoNilCMatrix a b s t ^ 2) i j =
      if i.1 = 0 ∧ j.1 = 2 then a ^ 2 + s * t else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_four]
  rw [pow_succ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, h2]

private lemma caseTwoNilCMatrix_pow_four (a b s t : R) :
    (caseTwoNilCMatrix a b s t) ^ 4 = 0 := by
  rw [pow_succ, caseTwoNilCMatrix_pow_three, Matrix.zero_mul]

end CaseTwoDefs

section CaseTwoField

variable {F : Type*} [Field F]

/-- Over a field, an invertible `4 × 4` matrix `X` lies in `matrixStab jordanFourTwo` if and only
if its underlying matrix has the form `caseTwoStabMatrix x y z w s t` with `x ≠ 0` and `w ≠ 0`. -/
theorem mem_matrixStab_jordanFourTwo_iff {X : GL (Fin 4) F} :
    X ∈ matrixStab (jordanFourTwo (R := F)) ↔
      ∃ x y z w s t : F,
        x ≠ 0 ∧ w ≠ 0 ∧ (X : Matrix (Fin 4) (Fin 4) F) = caseTwoStabMatrix x y z w s t := by
  rw [mem_matrixStab_iff_mul_eq]
  constructor
  · intro h
    obtain ⟨x, y, z, w, s, t, hX⟩ := mul_jordanFourTwo_eq_iff.mp h
    have hx : x ≠ 0 := by
      intro hx0
      have h22 := congr_fun (congr_fun (Units.mul_inv X) 2) 2
      change ((X : Matrix (Fin 4) (Fin 4) F) * ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F))
          2 2 = (1 : Matrix (Fin 4) (Fin 4) F) 2 2 at h22
      rw [hX, hx0] at h22
      simp [Matrix.mul_apply] at h22
    have hw : w ≠ 0 := by
      intro hw0
      have h30_raw := congr_fun (congr_fun (Units.inv_mul X) 3) 0
      have h33_raw := congr_fun (congr_fun (Units.inv_mul X) 3) 3
      change (((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * (X : Matrix (Fin 4) (Fin 4) F))
          3 0 = (1 : Matrix (Fin 4) (Fin 4) F) 3 0 at h30_raw
      change (((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * (X : Matrix (Fin 4) (Fin 4) F))
          3 3 = (1 : Matrix (Fin 4) (Fin 4) F) 3 3 at h33_raw
      have h30 : ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) 3 0 * x = 0 := by
        simpa [hX, Matrix.mul_apply, Fin.sum_univ_four] using h30_raw
      have h33 : ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) 3 0 * s = 1 := by
        simpa [hX, hw0, Matrix.mul_apply, Fin.sum_univ_four] using h33_raw
      have hinv30 : ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) 3 0 = 0 :=
        (mul_eq_zero.mp h30).resolve_right hx
      rw [hinv30, zero_mul] at h33
      exact zero_ne_one h33
    exact ⟨x, y, z, w, s, t, hx, hw, hX⟩
  · rintro ⟨x, y, z, w, s, t, -, -, hX⟩
    exact mul_jordanFourTwo_eq_iff.mpr ⟨x, y, z, w, s, t, hX⟩

/-- Over a field, a `4 × 4` matrix `B` lies in `nilC jordanFourTwo` if and only if `B` has the
four-parameter form `caseTwoNilCMatrix a b s t`. -/
theorem mem_nilC_jordanFourTwo_iff {B : Matrix (Fin 4) (Fin 4) F} :
    B ∈ nilC (jordanFourTwo (R := F)) ↔
      ∃ a b s t : F, B = caseTwoNilCMatrix a b s t := by
  rw [mem_nilC_iff]
  constructor
  · rintro ⟨hB4, hcomm⟩
    obtain ⟨x, a, b, w, s, t, rfl⟩ := mul_jordanFourTwo_eq_iff.mp hcomm
    have hx : x = 0 := by
      have h00 := congr_fun (congr_fun hB4 0) 0
      rw [caseTwoStabMatrix_pow_four_zero_zero] at h00
      exact eq_zero_of_pow_eq_zero h00
    subst hx
    have hw : w = 0 := by
      have h33 := congr_fun (congr_fun hB4 3) 3
      rw [caseTwoStabMatrix_zero_pow_four_three_three] at h33
      exact eq_zero_of_pow_eq_zero h33
    subst hw
    exact ⟨a, b, s, t, (caseTwoNilCMatrix_eq_caseTwoStabMatrix_zero a b s t).symm⟩
  · rintro ⟨a, b, s, t, rfl⟩
    exact ⟨caseTwoNilCMatrix_pow_four a b s t,
      mul_jordanFourTwo_eq_iff.mpr ⟨0, a, b, 0, s, t,
        caseTwoNilCMatrix_eq_caseTwoStabMatrix_zero a b s t⟩⟩

/-- Conjugation law for an invertible centralizer matrix `X` with underlying matrix
`caseTwoStabMatrix x y z w s t` (`x ≠ 0`, `w ≠ 0`) acting on `caseTwoNilCMatrix a b sig tau`. -/
theorem conj_caseTwoNilCMatrix_of_eq_caseTwoStabMatrix
    {X : GL (Fin 4) F} {x y z w s t a b sig tau : F} (hx : x ≠ 0) (hw : w ≠ 0)
    (hX : (X : Matrix (Fin 4) (Fin 4) F) = caseTwoStabMatrix x y z w s t) :
    ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * caseTwoNilCMatrix a b sig tau *
      (X : Matrix (Fin 4) (Fin 4) F) =
      caseTwoNilCMatrix a (b - w⁻¹ * s * tau + x⁻¹ * t * sig)
        (x⁻¹ * w * sig) (x * w⁻¹ * tau) := by
  apply gl_conj_eq_of_mul_eq
  rw [hX]
  have h01 : a * x = x * a := mul_comm a x
  have h02 : a * y + b * x + sig * t =
      x * (b - w⁻¹ * s * tau + x⁻¹ * t * sig) + y * a + s * (x * w⁻¹ * tau) := by
    linear_combination -(t * sig) * mul_inv_cancel₀ hx
  have h03 : sig * w = x * (x⁻¹ * w * sig) := by
    linear_combination -(w * sig) * mul_inv_cancel₀ hx
  have h32 : tau * x = w * (x * w⁻¹ * tau) := by
    linear_combination -(x * tau) * mul_inv_cancel₀ hw
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, h01, h02, h03, h32]

/-- When both off-block parameters of `caseTwoNilCMatrix` vanish, the pair
`(jordanFourTwo, caseTwoNilCMatrix a b 0 0)` splits along `{0, 1, 2}` and `{3}` and is therefore
decomposable. -/
theorem isDecomposablePair_caseTwoNilCMatrix_zero_zero (a b : F) :
    IsDecomposablePair (jordanFourTwo, caseTwoNilCMatrix a b 0 0) := by
  refine isDecomposablePair_of_finset_partition ({0, 1, 2} : Finset (Fin 4))
    ⟨0, by decide⟩ ⟨3, by decide⟩ ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private def caseTwoStabInvMatrix (x w s t : F) : Matrix (Fin 4) (Fin 4) F :=
  single 0 0 x⁻¹ + single 1 1 x⁻¹ + single 2 2 x⁻¹ + single 3 3 w⁻¹ +
    single 0 2 (x⁻¹ * x⁻¹ * w⁻¹ * s * t) + single 0 3 (-(x⁻¹ * w⁻¹ * s)) +
    single 3 2 (-(x⁻¹ * w⁻¹ * t))

private noncomputable def caseTwoStabGL {x w : F} (hx : x ≠ 0) (hw : w ≠ 0) (s t : F) :
    GL (Fin 4) F where
  val := caseTwoStabMatrix x 0 0 w s t
  inv := caseTwoStabInvMatrix x w s t
  val_inv := by
    have hr02 : x * (x⁻¹ * x⁻¹ * w⁻¹ * s * t) + -(s * (x⁻¹ * w⁻¹ * t)) = 0 := by
      linear_combination (x⁻¹ * w⁻¹ * s * t) * mul_inv_cancel₀ hx
    have hr03 : -(x * (x⁻¹ * w⁻¹ * s)) + s * w⁻¹ = 0 := by
      linear_combination -(w⁻¹ * s) * mul_inv_cancel₀ hx
    have hr32 : t * x⁻¹ + -(w * (x⁻¹ * w⁻¹ * t)) = 0 := by
      linear_combination -(x⁻¹ * t) * mul_inv_cancel₀ hw
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caseTwoStabInvMatrix, Matrix.mul_apply, Fin.sum_univ_four,
        mul_inv_cancel₀ hx, mul_inv_cancel₀ hw, hr02, hr03, hr32]
  inv_val := by
    have hl02 : x⁻¹ * x⁻¹ * w⁻¹ * s * t * x + -(x⁻¹ * w⁻¹ * s * t) = 0 := by
      linear_combination (x⁻¹ * w⁻¹ * s * t) * inv_mul_cancel₀ hx
    have hl03 : x⁻¹ * s + -(x⁻¹ * w⁻¹ * s * w) = 0 := by
      linear_combination -(x⁻¹ * s) * inv_mul_cancel₀ hw
    have hl32 : -(x⁻¹ * w⁻¹ * t * x) + w⁻¹ * t = 0 := by
      linear_combination -(w⁻¹ * t) * inv_mul_cancel₀ hx
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [caseTwoStabInvMatrix, Matrix.mul_apply, Fin.sum_univ_four,
        inv_mul_cancel₀ hx, inv_mul_cancel₀ hw, hl02, hl03, hl32]

/-- Every canonical pair `canonicalPair21 l m` is a commuting nilpotent pair. -/
theorem isCommNilpotentPair_canonicalPair21 (l m : F) :
    IsCommNilpotentPair (canonicalPair21 l m) := by
  rw [canonicalPair21_def, isCommNilpotentPair_iff_mem_nilC]
  refine ⟨jordanFourTwo_pow_four, mem_nilC_jordanFourTwo_iff.mpr ⟨l, 0, m, 1, ?_⟩⟩
  exact canonicalB21_eq_caseTwoNilCMatrix l m

/-- Every canonical pair `canonicalPair22 l` is a commuting nilpotent pair. -/
theorem isCommNilpotentPair_canonicalPair22 (l : F) :
    IsCommNilpotentPair (canonicalPair22 l) := by
  rw [canonicalPair22_def, isCommNilpotentPair_iff_mem_nilC]
  refine ⟨jordanFourTwo_pow_four, mem_nilC_jordanFourTwo_iff.mpr ⟨l, 0, 1, 0, ?_⟩⟩
  exact canonicalB22_eq_caseTwoNilCMatrix l

private lemma jordanFourTwo_mulVec_single_one :
    (jordanFourTwo (R := F)) *ᵥ Pi.single 1 1 = Pi.single 0 1 := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

private lemma jordanFourTwo_mulVec_single_two :
    (jordanFourTwo (R := F)) *ᵥ Pi.single 2 1 = Pi.single 1 1 := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

private lemma eq_zero_of_jordanFourTwo_mulVec_eq_zero {w : Fin 4 → F}
    (hw : (jordanFourTwo (R := F)) *ᵥ w = 0) : w 1 = 0 ∧ w 2 = 0 :=
  ⟨by simpa [mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hw 0,
   by simpa [mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hw 1⟩

private lemma vec_fin_four_eq_smul_zero_add_three {w : Fin 4 → F}
    (hw1 : w 1 = 0) (hw2 : w 2 = 0) :
    w = w 0 • Pi.single 0 1 + w 3 • Pi.single 3 1 := by
  ext i
  fin_cases i <;> simp [hw1, hw2]

/-- Every canonical pair `canonicalPair21 l m` over a field is indecomposable. -/
theorem isIndecomposablePair_canonicalPair21 (l m : F) :
    IsIndecomposablePair (canonicalPair21 l m) := by
  rw [canonicalPair21_def, isIndecomposablePair_iff]
  intro hdec
  have hB4 : (canonicalB21 l m : Matrix (Fin 4) (Fin 4) F) ^ 4 = 0 := by
    rw [canonicalB21_eq_caseTwoNilCMatrix]
    exact caseTwoNilCMatrix_pow_four l 0 m 1
  obtain ⟨V₁, w, -, -, hRangeA, hRangeB, -, hAw, -, hwV₁⟩ :=
    exists_compl_three_one_of_isDecomposablePair_of_sq_ne_zero
      jordanFourTwo_pow_four hB4 (Or.inl rfl) jordanFourTwo_pow_three jordanFourTwo_sq_ne_zero hdec
  have he0 : (Pi.single 0 1 : Fin 4 → F) ∈ V₁ :=
    hRangeA ⟨Pi.single 1 1, jordanFourTwo_mulVec_single_one⟩
  have he1 : (Pi.single 1 1 : Fin 4 → F) ∈ V₁ :=
    hRangeA ⟨Pi.single 2 1, jordanFourTwo_mulVec_single_two⟩
  have hBe2 : (canonicalB21 l m : Matrix (Fin 4) (Fin 4) F) *ᵥ Pi.single 2 1 =
      l • Pi.single 1 1 + Pi.single 3 1 := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]
  have he3 : (Pi.single 3 1 : Fin 4 → F) ∈ V₁ := by
    have hmem : l • (Pi.single 1 1 : Fin 4 → F) + Pi.single 3 1 ∈ V₁ :=
      hRangeB ⟨Pi.single 2 1, hBe2⟩
    have hsub := V₁.sub_mem hmem (V₁.smul_mem l he1)
    simpa using hsub
  obtain ⟨hw1, hw2⟩ := eq_zero_of_jordanFourTwo_mulVec_eq_zero hAw
  exact hwV₁ (vec_fin_four_eq_smul_zero_add_three hw1 hw2 ▸
    V₁.add_mem (V₁.smul_mem (w 0) he0) (V₁.smul_mem (w 3) he3))

/-- Every canonical pair `canonicalPair22 l` over a field is indecomposable. -/
theorem isIndecomposablePair_canonicalPair22 (l : F) :
    IsIndecomposablePair (canonicalPair22 l) := by
  rw [canonicalPair22_def, isIndecomposablePair_iff]
  intro hdec
  have hB4 : (canonicalB22 l : Matrix (Fin 4) (Fin 4) F) ^ 4 = 0 := by
    rw [canonicalB22_eq_caseTwoNilCMatrix]
    exact caseTwoNilCMatrix_pow_four l 0 1 0
  obtain ⟨V₁, w, -, -, hRangeA, -, -, hAw, hBw, hwV₁⟩ :=
    exists_compl_three_one_of_isDecomposablePair_of_sq_ne_zero
      jordanFourTwo_pow_four hB4 (Or.inl rfl) jordanFourTwo_pow_three jordanFourTwo_sq_ne_zero hdec
  have he0 : (Pi.single 0 1 : Fin 4 → F) ∈ V₁ :=
    hRangeA ⟨Pi.single 1 1, jordanFourTwo_mulVec_single_one⟩
  obtain ⟨hw1, hw2⟩ := eq_zero_of_jordanFourTwo_mulVec_eq_zero hAw
  have hw3 : w 3 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four, hw1] using congr_fun hBw 0
  have hw_eq : w = w 0 • Pi.single 0 1 := by
    calc
      w = w 0 • Pi.single 0 1 + w 3 • Pi.single 3 1 :=
        vec_fin_four_eq_smul_zero_add_three hw1 hw2
      _ = w 0 • Pi.single 0 1 := by rw [hw3, zero_smul, add_zero]
  exact hwV₁ (hw_eq ▸ V₁.smul_mem (w 0) he0)

/-- Every indecomposable commuting nilpotent pair over a field whose first matrix is
`jordanFourTwo` is simultaneously similar to either `canonicalPair21 l m` or `canonicalPair22 l`. -/
theorem exists_canonicalPair_of_jordanFourTwo {B : Matrix (Fin 4) (Fin 4) F}
    (hcomm : IsCommNilpotentPair (jordanFourTwo, B))
    (hindec : IsIndecomposablePair (jordanFourTwo, B)) :
    (∃ l m : F, IsSimSimilarPair (jordanFourTwo, B) (canonicalPair21 l m)) ∨
      (∃ l : F, IsSimSimilarPair (jordanFourTwo, B) (canonicalPair22 l)) := by
  obtain ⟨-, hB⟩ := isCommNilpotentPair_iff_mem_nilC.mp hcomm
  obtain ⟨a, b, sig, tau, rfl⟩ := mem_nilC_jordanFourTwo_iff.mp hB
  by_cases htau : tau ≠ 0
  · left
    refine ⟨a, tau * sig, ?_⟩
    rw [canonicalPair21_def, isSimSimilarPair_same_fst_iff]
    let X := caseTwoStabGL (one_ne_zero (α := F)) htau b 0
    have hX : X ∈ matrixStab (jordanFourTwo (R := F)) :=
      mem_matrixStab_jordanFourTwo_iff.mpr ⟨1, 0, 0, tau, b, 0, one_ne_zero, htau, rfl⟩
    refine ⟨X, hX, ?_⟩
    rw [conj_caseTwoNilCMatrix_of_eq_caseTwoStabMatrix one_ne_zero htau rfl,
      canonicalB21_eq_caseTwoNilCMatrix]
    have hb : b - tau⁻¹ * b * tau + (1 : F)⁻¹ * 0 * sig = 0 := by
      linear_combination -b * inv_mul_cancel₀ htau
    have hsig : (1 : F)⁻¹ * tau * sig = tau * sig := by ring
    have htau' : (1 : F) * tau⁻¹ * tau = 1 := by rw [one_mul, inv_mul_cancel₀ htau]
    rw [hb, hsig, htau']
  · push Not at htau
    subst htau
    have hsig : sig ≠ 0 := by
      intro hsig0
      subst hsig0
      exact isIndecomposablePair_iff.mp hindec (isDecomposablePair_caseTwoNilCMatrix_zero_zero a b)
    right
    refine ⟨a, ?_⟩
    rw [canonicalPair22_def, isSimSimilarPair_same_fst_iff]
    let X := caseTwoStabGL hsig (one_ne_zero (α := F)) 0 (-b)
    have hX : X ∈ matrixStab (jordanFourTwo (R := F)) :=
      mem_matrixStab_jordanFourTwo_iff.mpr ⟨sig, 0, 0, 1, 0, -b, hsig, one_ne_zero, rfl⟩
    refine ⟨X, hX, ?_⟩
    rw [conj_caseTwoNilCMatrix_of_eq_caseTwoStabMatrix hsig one_ne_zero rfl,
      canonicalB22_eq_caseTwoNilCMatrix]
    have hb : b - (1 : F)⁻¹ * 0 * 0 + sig⁻¹ * (-b) * sig = 0 := by
      linear_combination -b * inv_mul_cancel₀ hsig
    have hsig' : sig⁻¹ * (1 : F) * sig = 1 := by rw [mul_one, inv_mul_cancel₀ hsig]
    have htau' : sig * (1 : F)⁻¹ * 0 = 0 := by ring
    rw [hb, hsig', htau']

/-- No canonical pair of the form `canonicalPair21 l m` is simultaneously similar over a field to
any canonical pair of the form `canonicalPair22 l'`. -/
theorem not_isSimSimilarPair_canonicalPair21_canonicalPair22 (l m l' : F) :
    ¬ IsSimSimilarPair (canonicalPair21 l m) (canonicalPair22 l') := by
  rw [canonicalPair21_def, canonicalPair22_def, isSimSimilarPair_same_fst_iff]
  rintro ⟨X, hX, hconj⟩
  obtain ⟨x, y, z, w, s, t, hx, hw, hXeq⟩ := mem_matrixStab_jordanFourTwo_iff.mp hX
  rw [canonicalB21_eq_caseTwoNilCMatrix, canonicalB22_eq_caseTwoNilCMatrix,
    conj_caseTwoNilCMatrix_of_eq_caseTwoStabMatrix hx hw hXeq] at hconj
  have h32 : x * w⁻¹ = 0 := by simpa using congr_fun (congr_fun hconj 3) 2
  exact mul_ne_zero hx (inv_ne_zero hw) h32

/-- Two canonical pairs `canonicalPair21 l m` and `canonicalPair21 l' m'` over a field are
simultaneously similar if and only if `l = l'` and `m = m'`. -/
theorem isSimSimilarPair_canonicalPair21_iff {l m l' m' : F} :
    IsSimSimilarPair (canonicalPair21 l m) (canonicalPair21 l' m') ↔ l = l' ∧ m = m' := by
  constructor
  · rw [canonicalPair21_def, canonicalPair21_def, isSimSimilarPair_same_fst_iff]
    rintro ⟨X, hX, hconj⟩
    obtain ⟨x, y, z, w, s, t, hx, hw, hXeq⟩ := mem_matrixStab_jordanFourTwo_iff.mp hX
    rw [canonicalB21_eq_caseTwoNilCMatrix, canonicalB21_eq_caseTwoNilCMatrix l' m',
      conj_caseTwoNilCMatrix_of_eq_caseTwoStabMatrix hx hw hXeq] at hconj
    have hl : l = l' := by simpa using congr_fun (congr_fun hconj 0) 1
    have hxw : x * w⁻¹ = 1 := by simpa using congr_fun (congr_fun hconj 3) 2
    have hm_raw : x⁻¹ * w * m = m' := by simpa using congr_fun (congr_fun hconj 0) 3
    have hwx : x⁻¹ * w = 1 := by
      have hxw_eq : x = w := by
        linear_combination w * hxw - x * inv_mul_cancel₀ hw
      rw [hxw_eq, inv_mul_cancel₀ hw]
    rw [hwx, one_mul] at hm_raw
    exact ⟨hl, hm_raw⟩
  · rintro ⟨rfl, rfl⟩
    exact isSimSimilarPair_refl _

/-- Two canonical pairs `canonicalPair22 l` and `canonicalPair22 l'` over a field are
simultaneously similar if and only if `l = l'`. -/
theorem isSimSimilarPair_canonicalPair22_iff {l l' : F} :
    IsSimSimilarPair (canonicalPair22 l) (canonicalPair22 l') ↔ l = l' := by
  constructor
  · rw [canonicalPair22_def, canonicalPair22_def, isSimSimilarPair_same_fst_iff]
    rintro ⟨X, hX, hconj⟩
    obtain ⟨x, y, z, w, s, t, hx, hw, hXeq⟩ := mem_matrixStab_jordanFourTwo_iff.mp hX
    rw [canonicalB22_eq_caseTwoNilCMatrix, canonicalB22_eq_caseTwoNilCMatrix l',
      conj_caseTwoNilCMatrix_of_eq_caseTwoStabMatrix hx hw hXeq] at hconj
    simpa using congr_fun (congr_fun hconj 0) 1
  · rintro rfl
    exact isSimSimilarPair_refl _

end CaseTwoField

/-! ### 3. Classification for `jordanFourFive = 0` (partition `[1, 1, 1, 1]`) -/

section CaseFiveGeneral

/-- Over any commutative ring, the conjugation stabilizer of the zero `4 × 4` matrix
`jordanFourFive` is the entire general linear group `GL (Fin 4) R`. -/
@[simp]
theorem matrixStab_jordanFourFive_eq_top {R : Type*} [CommRing R] :
    matrixStab (jordanFourFive (R := R)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro X
  rw [mem_matrixStab_iff, jordanFourFive_def, Matrix.mul_zero, Matrix.zero_mul]

/-- Over any semiring, a `4 × 4` matrix `B` lies in the nilpotent centralizer of
`jordanFourFive = 0` if and only if `B ^ 4 = 0`. -/
theorem mem_nilC_jordanFourFive_iff {R : Type*} [Semiring R] {B : Matrix (Fin 4) (Fin 4) R} :
    B ∈ nilC (jordanFourFive (R := R)) ↔ B ^ 4 = 0 := by
  rw [mem_nilC_iff, jordanFourFive_def, Matrix.zero_mul, Matrix.mul_zero, and_iff_left rfl]

/-- Over any nontrivial semiring, the `4 × 4` identity matrix does not belong to
`nilC jordanFourFive`. -/
theorem one_notMem_nilC_jordanFourFive {R : Type*} [Semiring R] [Nontrivial R] :
    (1 : Matrix (Fin 4) (Fin 4) R) ∉ nilC (jordanFourFive (R := R)) := by
  rw [mem_nilC_jordanFourFive_iff, one_pow]
  intro h
  exact one_ne_zero (congr_fun (congr_fun h 0) 0)

/-- Over any nontrivial semiring, the nilpotent centralizer `nilC jordanFourFive` is a proper
subset of `Matrix (Fin 4) (Fin 4) R`. -/
theorem nilC_jordanFourFive_ne_univ {R : Type*} [Semiring R] [Nontrivial R] :
    nilC (jordanFourFive (R := R)) ≠ Set.univ := by
  intro h
  exact one_notMem_nilC_jordanFourFive (h ▸ Set.mem_univ (1 : Matrix (Fin 4) (Fin 4) R))

/-- Over `ℂ`, the `4 × 4` identity matrix does not belong to `nilC jordanFourFive`. -/
theorem one_notMem_nilC_jordanFourFive_complex :
    (1 : Matrix (Fin 4) (Fin 4) ℂ) ∉ nilC (jordanFourFive (R := ℂ)) :=
  one_notMem_nilC_jordanFourFive

/-- Over `ℂ`, the nilpotent centralizer `nilC jordanFourFive` is not equal to the full matrix
space `Set.univ`. -/
theorem nilC_jordanFourFive_complex_ne_univ :
    nilC (jordanFourFive (R := ℂ)) ≠ Set.univ :=
  nilC_jordanFourFive_ne_univ

end CaseFiveGeneral

section CaseFiveField

variable {F : Type*} [Field F]

/-- Over a field, `canonicalPair51` is a commuting nilpotent pair. -/
theorem isCommNilpotentPair_canonicalPair51 :
    IsCommNilpotentPair (canonicalPair51 (R := F)) := by
  rw [canonicalPair51_def, isCommNilpotentPair_mk_iff, jordanFourFive_def]
  exact ⟨zero_pow (by decide), jordanFourOne_pow_four,
    by rw [Matrix.zero_mul, Matrix.mul_zero]⟩

/-- Over a field, `canonicalPair51` is indecomposable. -/
theorem isIndecomposablePair_canonicalPair51 :
    IsIndecomposablePair (canonicalPair51 (R := F)) := by
  rw [canonicalPair51_def]
  exact isIndecomposablePair_of_pow_three_ne_zero_right
    jordanFourOne_pow_four jordanFourOne_pow_three_ne_zero

private lemma isDecomposablePair_jordanFourFive_of_partition_two {B : Matrix (Fin 4) (Fin 4) F}
    (hB : ∀ i j : Fin 4,
      (i ∈ ({0, 1} : Finset (Fin 4)) ↔ j ∉ ({0, 1} : Finset (Fin 4))) → B i j = 0) :
    IsDecomposablePair (jordanFourFive, B) :=
  isDecomposablePair_of_finset_partition ({0, 1} : Finset (Fin 4))
    ⟨0, by decide⟩ ⟨2, by decide⟩ fun i j hij ↦ ⟨by simp, hB i j hij⟩

/-- Every indecomposable commuting nilpotent pair over a field whose first matrix is
`jordanFourFive = 0` is simultaneously similar to `canonicalPair51`. -/
theorem exists_canonicalPair_of_jordanFourFive {B : Matrix (Fin 4) (Fin 4) F}
    (hcomm : IsCommNilpotentPair (jordanFourFive, B))
    (hindec : IsIndecomposablePair (jordanFourFive, B)) :
    IsSimSimilarPair (jordanFourFive, B) canonicalPair51 := by
  obtain ⟨-, hB4, -⟩ := isCommNilpotentPair_mk_iff.mp hcomm
  obtain ⟨X, hX⟩ := exists_conj_fin_four_of_pow_four_eq_zero B hB4
  have hsim :
      IsSimSimilarPair (jordanFourFive, B)
        (jordanFourFive,
          ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * B * (X : Matrix (Fin 4) (Fin 4) F)) :=
    isSimSimilarPair_def _ _ |>.mpr
      ⟨X, by rw [jordanFourFive_def, Matrix.mul_zero, Matrix.zero_mul], rfl⟩
  have hindec' :
      IsIndecomposablePair
        (jordanFourFive,
          ((X⁻¹ : GL (Fin 4) F) : Matrix (Fin 4) (Fin 4) F) * B * (X : Matrix (Fin 4) (Fin 4) F)) :=
    hsim.isIndecomposablePair_iff.mp hindec
  rcases hX with h1 | h2 | h3 | h4 | h5
  · rw [h1, ← jordanFourOne_def, ← canonicalPair51_def] at hsim
    exact hsim
  · exfalso
    apply isIndecomposablePair_iff.mp hindec'
    rw [h2, ← jordanFourTwo_def]
    refine isDecomposablePair_of_finset_partition ({0, 1, 2} : Finset (Fin 4))
      ⟨0, by decide⟩ ⟨3, by decide⟩ ?_
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · exfalso
    apply isIndecomposablePair_iff.mp hindec'
    rw [h3]
    exact isDecomposablePair_jordanFourFive_of_partition_two fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
  · exfalso
    apply isIndecomposablePair_iff.mp hindec'
    rw [h4]
    exact isDecomposablePair_jordanFourFive_of_partition_two fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
  · exfalso
    apply isIndecomposablePair_iff.mp hindec'
    rw [h5]
    exact isDecomposablePair_jordanFourFive_of_partition_two fun _ _ _ ↦ rfl

end CaseFiveField

end Papers.arxiv_2303_15862
