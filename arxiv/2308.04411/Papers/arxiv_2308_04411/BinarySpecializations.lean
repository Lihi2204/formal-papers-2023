module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Khurana, T. Y. Lam, "A New
   Determinantal Formula for Three Matrices", arXiv:2308.04411,
   https://arxiv.org/abs/2308.04411. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Papers.arxiv_2308_04411.TernaryDeterminant

/-!
# Binary Specializations and Matrix Examples

Formalization of Section 3 of Dinesh Khurana and T. Y. Lam, *A New Determinantal Formula for
Three Matrices* (`arXiv:2308.04411`), covering:

1. A $2 \times 2$ counterexample over any nontrivial (possibly noncommutative) ring showing that
   $I - AXB \in \mathrm{GL}_2(S)$ does not imply $I - BXA \in \mathrm{GL}_2(S)$, while
   $\det(A + B - AXB) = \det(A + B - BXA) = 0$ over any commutative ring.
2. Binary specializations of the ternary determinantal identity: for any $A, X \in M_n(S)$ over a
   commutative ring $S$, the four matrices
   $$M_1 = I - AX + AXA, \quad M_2 = I - XA + AXA, \quad M_3 = I - AX + A^2 X, \quad
     M_4 = I - XA + X A^2$$
   have equal determinants and equal traces; consequently, for $n \le 2$, all four matrices share
   the same characteristic polynomial.
3. An explicit $2 \times 2$ parametric family over any commutative ring verifying the matrix
   forms, common determinant $1 + sr$, and common trace $2 + sr$ of $M_1, M_2, M_3, M_4$.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2308_04411`.

- Counterexample matrices and unit/determinant properties:
  - `nonSylvesterTernaryA`, `nonSylvesterTernaryX`, `nonSylvesterTernaryB`
  - `one_sub_nonSylvesterTernaryA_mul_X_mul_B`,
    `isUnit_one_sub_nonSylvesterTernaryA_mul_X_mul_B`,
    `det_one_sub_nonSylvesterTernaryA_mul_X_mul_B`
  - `one_sub_nonSylvesterTernaryB_mul_X_mul_A`,
    `not_isUnit_one_sub_nonSylvesterTernaryB_mul_X_mul_A`,
    `det_one_sub_nonSylvesterTernaryB_mul_X_mul_A`
  - `exists_isUnit_one_sub_mul_mul_not_comm`
  - `nonSylvesterTernary_add_sub_mul_mul`,
    `nonSylvesterTernary_add_sub_comm_mul_mul`,
    `det_nonSylvesterTernary_add_sub_mul_mul`,
    `det_nonSylvesterTernary_add_sub_comm_mul_mul`
- Binary specializations of determinant, trace, and characteristic polynomial:
  - `det_one_sub_mul_add_mul_mul_eq_comm`,
    `det_one_sub_mul_add_mul_mul_eq_mul_sq`,
    `det_one_sub_comm_add_mul_mul_eq_sq_mul`,
    `det_binary_specializations_eq`
  - `trace_one_sub_mul_add_mul_mul_eq_comm`,
    `trace_one_sub_mul_add_mul_mul_eq_sq_mul`,
    `trace_one_sub_mul_add_mul_mul_eq_mul_sq`,
    `trace_binary_specializations_eq`
  - `charpoly_eq_of_trace_eq_of_det_eq_of_card_le_two`,
    `charpoly_binary_specializations_eq_of_card_le_two`,
    `charpoly_binary_specializations_eq_of_le_two`
- Parametric $2 \times 2$ verification family:
  - `binarySpecCheckA`, `binarySpecCheckX`
  - `binarySpecCheck_one_sub_mul_add_mul_mul`,
    `binarySpecCheck_one_sub_comm_add_mul_mul`,
    `binarySpecCheck_one_sub_mul_add_sq_mul`,
    `binarySpecCheck_one_sub_comm_add_mul_sq`,
    `binarySpecCheck_sq_mul_eq_mul_sq`
  - `det_binarySpecCheck_eq`, `trace_binarySpecCheck_eq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.04411`), Section 3:
- Example 3.1: `nonSylvesterTernaryA`, `nonSylvesterTernaryX`,
  `nonSylvesterTernaryB`, `one_sub_nonSylvesterTernaryA_mul_X_mul_B`,
  `isUnit_one_sub_nonSylvesterTernaryA_mul_X_mul_B`,
  `det_one_sub_nonSylvesterTernaryA_mul_X_mul_B`,
  `one_sub_nonSylvesterTernaryB_mul_X_mul_A`,
  `not_isUnit_one_sub_nonSylvesterTernaryB_mul_X_mul_A`,
  `det_one_sub_nonSylvesterTernaryB_mul_X_mul_A`,
  `exists_isUnit_one_sub_mul_mul_not_comm`,
  `nonSylvesterTernary_add_sub_mul_mul`,
  `nonSylvesterTernary_add_sub_comm_mul_mul`,
  `det_nonSylvesterTernary_add_sub_mul_mul`,
  `det_nonSylvesterTernary_add_sub_comm_mul_mul`.
- Theorem 3.2: `det_one_sub_mul_add_mul_mul_eq_comm`,
  `det_one_sub_mul_add_mul_mul_eq_mul_sq`,
  `det_one_sub_comm_add_mul_mul_eq_sq_mul`, `det_binary_specializations_eq`,
  `trace_one_sub_mul_add_mul_mul_eq_comm`,
  `trace_one_sub_mul_add_mul_mul_eq_sq_mul`,
  `trace_one_sub_mul_add_mul_mul_eq_mul_sq`, `trace_binary_specializations_eq`,
  `charpoly_eq_of_trace_eq_of_det_eq_of_card_le_two`,
  `charpoly_binary_specializations_eq_of_card_le_two`,
  `charpoly_binary_specializations_eq_of_le_two`.
- Example 3.3: `binarySpecCheckA`, `binarySpecCheckX`,
  `binarySpecCheck_one_sub_mul_add_mul_mul`,
  `binarySpecCheck_one_sub_comm_add_mul_mul`,
  `binarySpecCheck_one_sub_mul_add_sq_mul`,
  `binarySpecCheck_one_sub_comm_add_mul_sq`,
  `binarySpecCheck_sq_mul_eq_mul_sq`,
  `det_binarySpecCheck_eq`, `trace_binarySpecCheck_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2308_04411

open Matrix

/-! ### Non-commutativity of invertibility for $I - AXB$ -/

section NonSylvesterTernary

/-- The matrix $\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ over a ring `S`, used to witness
that invertibility of $I - AXB$ does not imply invertibility of $I - BXA$. -/
def nonSylvesterTernaryA (S : Type*) [Ring S] : Matrix (Fin 2) (Fin 2) S :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 0

/-- The matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ over a ring `S`, used to witness
that invertibility of $I - AXB$ does not imply invertibility of $I - BXA$. -/
def nonSylvesterTernaryX (S : Type*) [Ring S] : Matrix (Fin 2) (Fin 2) S :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

/-- The matrix $\begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ over a ring `S`, used to witness
that invertibility of $I - AXB$ does not imply invertibility of $I - BXA$. -/
def nonSylvesterTernaryB (S : Type*) [Ring S] : Matrix (Fin 2) (Fin 2) S :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => 0

section RingAPI

variable {S : Type*} [Ring S]

lemma nonSylvesterTernaryA_def :
    nonSylvesterTernaryA S = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 0 := rfl

@[simp, grind =]
lemma nonSylvesterTernaryA_apply (i j : Fin 2) :
    nonSylvesterTernaryA S i j = match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 0 := rfl

lemma nonSylvesterTernaryX_def :
    nonSylvesterTernaryX S = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 0 := rfl

@[simp, grind =]
lemma nonSylvesterTernaryX_apply (i j : Fin 2) :
    nonSylvesterTernaryX S i j = match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 0 := rfl

lemma nonSylvesterTernaryB_def :
    nonSylvesterTernaryB S = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 0 := rfl

@[simp, grind =]
lemma nonSylvesterTernaryB_apply (i j : Fin 2) :
    nonSylvesterTernaryB S i j = match i, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 0 := rfl

/-- For the $2 \times 2$ counterexample matrices over any ring `S`, we have $I - AXB = I$. -/
theorem one_sub_nonSylvesterTernaryA_mul_X_mul_B :
    1 - nonSylvesterTernaryA S * nonSylvesterTernaryX S * nonSylvesterTernaryB S = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- For the $2 \times 2$ counterexample matrices over any ring `S`, the matrix $I - AXB$ is a
unit. -/
theorem isUnit_one_sub_nonSylvesterTernaryA_mul_X_mul_B :
    IsUnit (1 - nonSylvesterTernaryA S * nonSylvesterTernaryX S * nonSylvesterTernaryB S) := by
  rw [one_sub_nonSylvesterTernaryA_mul_X_mul_B]
  exact isUnit_one

/-- For the $2 \times 2$ counterexample matrices over any ring `S`, we have
$I - BXA = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$. -/
theorem one_sub_nonSylvesterTernaryB_mul_X_mul_A :
    1 - nonSylvesterTernaryB S * nonSylvesterTernaryX S * nonSylvesterTernaryA S =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (0 : S)
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Over any nontrivial ring `S`, the matrix $I - BXA$ for the $2 \times 2$ counterexample triple
is not a unit. -/
theorem not_isUnit_one_sub_nonSylvesterTernaryB_mul_X_mul_A [Nontrivial S] :
    ¬ IsUnit (1 - nonSylvesterTernaryB S * nonSylvesterTernaryX S * nonSylvesterTernaryA S) := by
  rw [one_sub_nonSylvesterTernaryB_mul_X_mul_A]
  rintro ⟨u, hu⟩
  have hmul : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) S) * (u : Matrix (Fin 2) (Fin 2) S) = 1 := u.inv_mul
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) S ↦ M 0 0) hmul
  rw [hu] at h00
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Over any nontrivial (possibly noncommutative) ring `S`, there exist $2 \times 2$ matrices
$A, B, X$ such that $I - AXB$ is invertible while $I - BXA$ is not. -/
theorem exists_isUnit_one_sub_mul_mul_not_comm [Nontrivial S] :
    ∃ A B X : Matrix (Fin 2) (Fin 2) S,
      IsUnit (1 - A * X * B) ∧ ¬ IsUnit (1 - B * X * A) :=
  ⟨nonSylvesterTernaryA S, nonSylvesterTernaryB S, nonSylvesterTernaryX S,
    isUnit_one_sub_nonSylvesterTernaryA_mul_X_mul_B,
    not_isUnit_one_sub_nonSylvesterTernaryB_mul_X_mul_A⟩

/-- For the $2 \times 2$ counterexample matrices over any ring `S`, we have
$A + B - AXB = \begin{pmatrix} 2 & 1 \\ 0 & 0 \end{pmatrix}$. -/
theorem nonSylvesterTernary_add_sub_mul_mul :
    nonSylvesterTernaryA S + nonSylvesterTernaryB S -
      nonSylvesterTernaryA S * nonSylvesterTernaryX S * nonSylvesterTernaryB S =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 2
        | 0, 1 => 1
        | 1, 0 => 0
        | 1, 1 => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

/-- For the $2 \times 2$ counterexample matrices over any ring `S`, we have
$A + B - BXA = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$. -/
theorem nonSylvesterTernary_add_sub_comm_mul_mul :
    nonSylvesterTernaryA S + nonSylvesterTernaryB S -
      nonSylvesterTernaryB S * nonSylvesterTernaryX S * nonSylvesterTernaryA S =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 1
        | 0, 1 => 1
        | 1, 0 => 0
        | 1, 1 => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end RingAPI

section CommRingDet

variable {S : Type*} [CommRing S]

/-- Over any commutative ring `S`, the matrix $I - AXB$ from the $2 \times 2$ counterexample has
determinant $1$. -/
theorem det_one_sub_nonSylvesterTernaryA_mul_X_mul_B :
    (1 - nonSylvesterTernaryA S * nonSylvesterTernaryX S * nonSylvesterTernaryB S).det = 1 := by
  rw [one_sub_nonSylvesterTernaryA_mul_X_mul_B, Matrix.det_one]

/-- Over any commutative ring `S`, the matrix $I - BXA$ from the $2 \times 2$ counterexample has
determinant $0$. -/
theorem det_one_sub_nonSylvesterTernaryB_mul_X_mul_A :
    (1 - nonSylvesterTernaryB S * nonSylvesterTernaryX S * nonSylvesterTernaryA S).det = 0 := by
  rw [one_sub_nonSylvesterTernaryB_mul_X_mul_A, Matrix.det_fin_two]
  simp

/-- Over any commutative ring `S`, the matrix $A + B - AXB$ from the $2 \times 2$ counterexample
has determinant $0$. -/
theorem det_nonSylvesterTernary_add_sub_mul_mul :
    (nonSylvesterTernaryA S + nonSylvesterTernaryB S -
      nonSylvesterTernaryA S * nonSylvesterTernaryX S * nonSylvesterTernaryB S).det = 0 := by
  rw [nonSylvesterTernary_add_sub_mul_mul, Matrix.det_fin_two]
  simp

/-- Over any commutative ring `S`, the matrix $A + B - BXA$ from the $2 \times 2$ counterexample
has determinant $0$. -/
theorem det_nonSylvesterTernary_add_sub_comm_mul_mul :
    (nonSylvesterTernaryA S + nonSylvesterTernaryB S -
      nonSylvesterTernaryB S * nonSylvesterTernaryX S * nonSylvesterTernaryA S).det = 0 := by
  rw [nonSylvesterTernary_add_sub_comm_mul_mul, Matrix.det_fin_two]
  simp

end CommRingDet

end NonSylvesterTernary

/-! ### Binary specializations for determinants, traces, and characteristic polynomials -/

section BinarySpecializations

section GeneralSize

variable {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S]

/-- For any square matrices $A, X$ over a commutative ring `S`,
$\det(I - AX + AXA) = \det(I - XA + AXA)$. -/
theorem det_one_sub_mul_add_mul_mul_eq_comm (A X : Matrix n n S) :
    (1 - A * X + A * X * A).det = (1 - X * A + A * X * A).det := by
  have h := det_add_sub_mul_mul_comm A (1 - A) X
  convert h using 2
  · rw [mul_sub, Matrix.mul_one]
    abel
  · rw [sub_mul, Matrix.one_mul, sub_mul]
    abel

/-- For any square matrices $A, X$ over a commutative ring `S`,
$\det(I - AX + AXA) = \det(I - XA + X A^2)$. -/
theorem det_one_sub_mul_add_mul_mul_eq_mul_sq (A X : Matrix n n S) :
    (1 - A * X + A * X * A).det = (1 - X * A + X * A ^ 2).det := by
  have h := Matrix.det_one_sub_mul_comm A (X - X * A)
  convert h using 2
  · rw [mul_sub, Matrix.mul_assoc]
    abel
  · rw [sub_mul, Matrix.mul_assoc, ← pow_two]
    abel

/-- For any square matrices $A, X$ over a commutative ring `S`,
$\det(I - XA + AXA) = \det(I - AX + A^2 X)$. -/
theorem det_one_sub_comm_add_mul_mul_eq_sq_mul (A X : Matrix n n S) :
    (1 - X * A + A * X * A).det = (1 - A * X + A ^ 2 * X).det := by
  have h := Matrix.det_one_sub_mul_comm (X - A * X) A
  convert h using 2
  · rw [sub_mul]
    abel
  · rw [mul_sub, ← Matrix.mul_assoc, ← pow_two]
    abel

/-- For any square matrices $A, X$ over a commutative ring `S`, the four matrices
$I - AX + AXA$, $I - XA + AXA$, $I - AX + A^2 X$, and $I - XA + X A^2$ have the same
determinant. -/
theorem det_binary_specializations_eq (A X : Matrix n n S) :
    (1 - A * X + A * X * A).det = (1 - X * A + A * X * A).det ∧
      (1 - X * A + A * X * A).det = (1 - A * X + A ^ 2 * X).det ∧
      (1 - A * X + A ^ 2 * X).det = (1 - X * A + X * A ^ 2).det := by
  have h12 := det_one_sub_mul_add_mul_mul_eq_comm A X
  have h23 := det_one_sub_comm_add_mul_mul_eq_sq_mul A X
  have h14 := det_one_sub_mul_add_mul_mul_eq_mul_sq A X
  exact ⟨h12, h23, h23.symm.trans (h12.symm.trans h14)⟩

/-- For any square matrices $A, X$ over a commutative ring `S`,
$\mathrm{tr}(I - AX + AXA) = \mathrm{tr}(I - XA + AXA)$. -/
theorem trace_one_sub_mul_add_mul_mul_eq_comm (A X : Matrix n n S) :
    (1 - A * X + A * X * A).trace = (1 - X * A + A * X * A).trace := by
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm A X]

/-- For any square matrices $A, X$ over a commutative ring `S`,
$\mathrm{tr}(I - AX + AXA) = \mathrm{tr}(I - AX + A^2 X)$. -/
theorem trace_one_sub_mul_add_mul_mul_eq_sq_mul (A X : Matrix n n S) :
    (1 - A * X + A * X * A).trace = (1 - A * X + A ^ 2 * X).trace := by
  simp only [Matrix.trace_add, Matrix.trace_sub, pow_two]
  rw [Matrix.trace_mul_comm (A * X) A, Matrix.mul_assoc]

/-- For any square matrices $A, X$ over a commutative ring `S`,
$\mathrm{tr}(I - AX + AXA) = \mathrm{tr}(I - XA + X A^2)$. -/
theorem trace_one_sub_mul_add_mul_mul_eq_mul_sq (A X : Matrix n n S) :
    (1 - A * X + A * X * A).trace = (1 - X * A + X * A ^ 2).trace := by
  simp only [Matrix.trace_add, Matrix.trace_sub, pow_two]
  rw [Matrix.trace_mul_comm A X, Matrix.mul_assoc A X A, Matrix.trace_mul_comm A (X * A),
    Matrix.mul_assoc]

/-- For any square matrices $A, X$ over a commutative ring `S`, the four matrices
$I - AX + AXA$, $I - XA + AXA$, $I - AX + A^2 X$, and $I - XA + X A^2$ have the same trace. -/
theorem trace_binary_specializations_eq (A X : Matrix n n S) :
    (1 - A * X + A * X * A).trace = (1 - X * A + A * X * A).trace ∧
      (1 - X * A + A * X * A).trace = (1 - A * X + A ^ 2 * X).trace ∧
      (1 - A * X + A ^ 2 * X).trace = (1 - X * A + X * A ^ 2).trace := by
  have h12 := trace_one_sub_mul_add_mul_mul_eq_comm A X
  have h13 := trace_one_sub_mul_add_mul_mul_eq_sq_mul A X
  have h14 := trace_one_sub_mul_add_mul_mul_eq_mul_sq A X
  exact ⟨h12, h12.symm.trans h13, h13.symm.trans h14⟩

end GeneralSize

/-- Over any commutative ring `S`, two square matrices indexed by a type of cardinality at most `2`
with the same trace and determinant have the same characteristic polynomial. -/
theorem charpoly_eq_of_trace_eq_of_det_eq_of_card_le_two
    {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]
    (hι : Fintype.card ι ≤ 2) {M N : Matrix ι ι S}
    (htr : M.trace = N.trace) (hdet : M.det = N.det) :
    M.charpoly = N.charpoly := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  · have hcases : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
      rw [Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]
    · obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp h1
      let _ : Unique ι := ⟨⟨a⟩, ha⟩
      have hchar : ∀ P : Matrix ι ι S, P.charpoly = Polynomial.X - Polynomial.C P.trace := by
        intro P
        rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, Matrix.trace,
          Fintype.sum_unique, Matrix.diag_apply]
      rw [hchar M, hchar N, htr]
    · rw [M.charpoly_of_card_eq_two h2, N.charpoly_of_card_eq_two h2, htr, hdet]

/-- For any commutative ring `S` and index type `ι` of cardinality at most `2`, the four binary
specialization matrices of $A, X \in M_\iota(S)$ have the same characteristic polynomial. -/
theorem charpoly_binary_specializations_eq_of_card_le_two
    {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]
    (hι : Fintype.card ι ≤ 2) (A X : Matrix ι ι S) :
    (1 - A * X + A * X * A).charpoly = (1 - X * A + A * X * A).charpoly ∧
      (1 - X * A + A * X * A).charpoly = (1 - A * X + A ^ 2 * X).charpoly ∧
      (1 - A * X + A ^ 2 * X).charpoly = (1 - X * A + X * A ^ 2).charpoly := by
  obtain ⟨hd12, hd23, hd34⟩ := det_binary_specializations_eq A X
  obtain ⟨ht12, ht23, ht34⟩ := trace_binary_specializations_eq A X
  exact ⟨charpoly_eq_of_trace_eq_of_det_eq_of_card_le_two hι ht12 hd12,
    charpoly_eq_of_trace_eq_of_det_eq_of_card_le_two hι ht23 hd23,
    charpoly_eq_of_trace_eq_of_det_eq_of_card_le_two hι ht34 hd34⟩

/-- For any commutative ring `S` and $n \le 2$, the four binary specialization matrices of
$A, X \in M_n(S)$ have the same characteristic polynomial. -/
theorem charpoly_binary_specializations_eq_of_le_two
    {S : Type*} [CommRing S] {n : ℕ} (hn : n ≤ 2) (A X : Matrix (Fin n) (Fin n) S) :
    (1 - A * X + A * X * A).charpoly = (1 - X * A + A * X * A).charpoly ∧
      (1 - X * A + A * X * A).charpoly = (1 - A * X + A ^ 2 * X).charpoly ∧
      (1 - A * X + A ^ 2 * X).charpoly = (1 - X * A + X * A ^ 2).charpoly :=
  charpoly_binary_specializations_eq_of_card_le_two (by simpa using hn) A X

end BinarySpecializations

/-! ### Parametric $2 \times 2$ verification family -/

section ParametricCheck

variable {S : Type*} [CommRing S]

/-- The parametric $2 \times 2$ matrix $\begin{pmatrix} 1 & r \\ 1 & 0 \end{pmatrix}$ over a
commutative ring `S`. -/
def binarySpecCheckA (r : S) : Matrix (Fin 2) (Fin 2) S :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => r
    | 1, 0 => 1
    | 1, 1 => 0

/-- The parametric $2 \times 2$ matrix $\begin{pmatrix} s & t \\ 0 & 0 \end{pmatrix}$ over a
commutative ring `S`. -/
def binarySpecCheckX (s t : S) : Matrix (Fin 2) (Fin 2) S :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => s
    | 0, 1 => t
    | 1, 0 => 0
    | 1, 1 => 0

lemma binarySpecCheckA_def (r : S) :
    binarySpecCheckA r = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => r
      | 1, 0 => 1
      | 1, 1 => 0 := rfl

@[simp, grind =]
lemma binarySpecCheckA_apply (r : S) (i j : Fin 2) :
    binarySpecCheckA r i j = match i, j with
      | 0, 0 => 1
      | 0, 1 => r
      | 1, 0 => 1
      | 1, 1 => 0 := rfl

lemma binarySpecCheckX_def (s t : S) :
    binarySpecCheckX s t = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => s
      | 0, 1 => t
      | 1, 0 => 0
      | 1, 1 => 0 := rfl

@[simp, grind =]
lemma binarySpecCheckX_apply (s t : S) (i j : Fin 2) :
    binarySpecCheckX s t i j = match i, j with
      | 0, 0 => s
      | 0, 1 => t
      | 1, 0 => 0
      | 1, 1 => 0 := rfl

/-- Explicit form of $I - AX + AXA$ for the parametric $2 \times 2$ matrices
$A = \begin{pmatrix} 1 & r \\ 1 & 0 \end{pmatrix}$ and
$X = \begin{pmatrix} s & t \\ 0 & 0 \end{pmatrix}$. -/
theorem binarySpecCheck_one_sub_mul_add_mul_mul (r s t : S) :
    1 - binarySpecCheckA r * binarySpecCheckX s t +
      binarySpecCheckA r * binarySpecCheckX s t * binarySpecCheckA r =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 1 + t
        | 0, 1 => s * r - t
        | 1, 0 => t
        | 1, 1 => 1 + s * r - t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, binarySpecCheckA_apply, binarySpecCheckX_apply,
      Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
     ring)

/-- Explicit form of $I - XA + AXA$ for the parametric $2 \times 2$ matrices
$A = \begin{pmatrix} 1 & r \\ 1 & 0 \end{pmatrix}$ and
$X = \begin{pmatrix} s & t \\ 0 & 0 \end{pmatrix}$. -/
theorem binarySpecCheck_one_sub_comm_add_mul_mul (r s t : S) :
    1 - binarySpecCheckX s t * binarySpecCheckA r +
      binarySpecCheckA r * binarySpecCheckX s t * binarySpecCheckA r =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => s + t
        | 1, 1 => 1 + s * r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit form of $I - AX + A^2 X$ for the parametric $2 \times 2$ matrices
$A = \begin{pmatrix} 1 & r \\ 1 & 0 \end{pmatrix}$ and
$X = \begin{pmatrix} s & t \\ 0 & 0 \end{pmatrix}$. -/
theorem binarySpecCheck_one_sub_mul_add_sq_mul (r s t : S) :
    1 - binarySpecCheckA r * binarySpecCheckX s t +
      binarySpecCheckA r ^ 2 * binarySpecCheckX s t =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 1 + s * r
        | 0, 1 => r * t
        | 1, 0 => 0
        | 1, 1 => 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [pow_two, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, binarySpecCheckA_apply, binarySpecCheckX_apply,
      Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
     ring)

/-- Explicit form of $I - XA + X A^2$ for the parametric $2 \times 2$ matrices
$A = \begin{pmatrix} 1 & r \\ 1 & 0 \end{pmatrix}$ and
$X = \begin{pmatrix} s & t \\ 0 & 0 \end{pmatrix}$. -/
theorem binarySpecCheck_one_sub_comm_add_mul_sq (r s t : S) :
    1 - binarySpecCheckX s t * binarySpecCheckA r +
      binarySpecCheckX s t * binarySpecCheckA r ^ 2 =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 1 + s * r
        | 0, 1 => r * t
        | 1, 0 => 0
        | 1, 1 => 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [pow_two, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, binarySpecCheckA_apply, binarySpecCheckX_apply,
      Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
     ring)

/-- For the parametric $2 \times 2$ matrices $A = \begin{pmatrix} 1 & r \\ 1 & 0 \end{pmatrix}$
and $X = \begin{pmatrix} s & t \\ 0 & 0 \end{pmatrix}$, the matrices $I - AX + A^2 X$ and
$I - XA + X A^2$ coincide. -/
theorem binarySpecCheck_sq_mul_eq_mul_sq (r s t : S) :
    1 - binarySpecCheckA r * binarySpecCheckX s t +
      binarySpecCheckA r ^ 2 * binarySpecCheckX s t =
      1 - binarySpecCheckX s t * binarySpecCheckA r +
        binarySpecCheckX s t * binarySpecCheckA r ^ 2 := by
  rw [binarySpecCheck_one_sub_mul_add_sq_mul, binarySpecCheck_one_sub_comm_add_mul_sq]

/-- All four binary specialization matrices for the parametric $2 \times 2$ family have
determinant $1 + sr$ (independent of $t$). -/
theorem det_binarySpecCheck_eq (r s t : S) :
    (1 - binarySpecCheckA r * binarySpecCheckX s t +
      binarySpecCheckA r * binarySpecCheckX s t * binarySpecCheckA r).det = 1 + s * r ∧
    (1 - binarySpecCheckX s t * binarySpecCheckA r +
      binarySpecCheckA r * binarySpecCheckX s t * binarySpecCheckA r).det = 1 + s * r ∧
    (1 - binarySpecCheckA r * binarySpecCheckX s t +
      binarySpecCheckA r ^ 2 * binarySpecCheckX s t).det = 1 + s * r ∧
    (1 - binarySpecCheckX s t * binarySpecCheckA r +
      binarySpecCheckX s t * binarySpecCheckA r ^ 2).det = 1 + s * r := by
  rw [binarySpecCheck_one_sub_mul_add_mul_mul, binarySpecCheck_one_sub_comm_add_mul_mul,
    binarySpecCheck_one_sub_mul_add_sq_mul, binarySpecCheck_one_sub_comm_add_mul_sq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [Matrix.det_fin_two]; dsimp only [Matrix.of_apply]; ring)

/-- All four binary specialization matrices for the parametric $2 \times 2$ family have trace
$2 + sr$ (independent of $t$). -/
theorem trace_binarySpecCheck_eq (r s t : S) :
    (1 - binarySpecCheckA r * binarySpecCheckX s t +
      binarySpecCheckA r * binarySpecCheckX s t * binarySpecCheckA r).trace = 2 + s * r ∧
    (1 - binarySpecCheckX s t * binarySpecCheckA r +
      binarySpecCheckA r * binarySpecCheckX s t * binarySpecCheckA r).trace = 2 + s * r ∧
    (1 - binarySpecCheckA r * binarySpecCheckX s t +
      binarySpecCheckA r ^ 2 * binarySpecCheckX s t).trace = 2 + s * r ∧
    (1 - binarySpecCheckX s t * binarySpecCheckA r +
      binarySpecCheckX s t * binarySpecCheckA r ^ 2).trace = 2 + s * r := by
  rw [binarySpecCheck_one_sub_mul_add_mul_mul, binarySpecCheck_one_sub_comm_add_mul_mul,
    binarySpecCheck_one_sub_mul_add_sq_mul, binarySpecCheck_one_sub_comm_add_mul_sq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply]; ring)

end ParametricCheck

end Papers.arxiv_2308_04411
