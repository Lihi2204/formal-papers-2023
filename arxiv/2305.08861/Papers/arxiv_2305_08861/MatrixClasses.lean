module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laureano González-Vega, J. Rafael Sendra,
   Juana Sendra, "Eigenvalues of Real Matrices with Prescribed Principal Minors Sign and
   Descartes Law of Signs", arXiv:2305.08861 (v1), https://arxiv.org/abs/2305.08861v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import PaperLib.LinearAlgebra.Matrix.NMatrix
public import PaperLib.LinearAlgebra.Matrix.PMatrix
public import PaperLib.LinearAlgebra.Matrix.PZeroMatrix

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix Classes Defined by Principal Minor Signs and Sums

This module formalizes Section 1.2 of González-Vega, Sendra, and Sendra (`arXiv:2305.08861v1`),
defining the `P`, `N`, `PN`, `Q`, `R`, and `QR` matrix classes together with their *almost*,
*weak*, and *sub-zero* variants over ordered commutative rings, connecting `IsPMatrix`,
`IsP0Matrix`, and `IsNMatrix` to `Matrix.IsPMatrix`, `Matrix.IsP0Matrix`, and `Matrix.IsNMatrix`,
providing explicit `SignType.sign` characterizations for the `PN` and `QR` families, and proving
Remark `\label{obs1}` (inverse duality between almost `P`-matrices and `N`-matrices via Jacobi's
complementary minor identity, and inclusions `P ⊆ Q`, `N ⊆ R`, and `PN ⊆ QR` across all four
variants).

## Main declarations

- `IsPMatrix`, `isPMatrix_iff_matrix_isPMatrix`, `IsAlmostPMatrix`, `IsWeakPMatrix`, `IsP0Matrix`,
  `isP0Matrix_iff_matrix_isP0Matrix`: Definition (Case `P`-matrix).
- `IsNMatrix`, `isNMatrix_iff_matrix_isNMatrix`, `IsAlmostNMatrix`, `IsWeakNMatrix`, `IsN0Matrix`:
  Definition (Case `N`-matrix).
- `IsPNMatrix`, `IsAlmostPNMatrix`, `IsWeakPNMatrix`, `IsPN0Matrix`:
  Definition (Case `PN`-matrix).
- `IsQMatrix`, `IsAlmostQMatrix`, `IsWeakQMatrix`, `IsQ0Matrix`: Definition (Case `Q`-matrix).
- `IsRMatrix`, `IsAlmostRMatrix`, `IsWeakRMatrix`, `IsR0Matrix`: Definition (Case `R`-matrix).
- `IsQRMatrix`, `IsAlmostQRMatrix`, `IsWeakQRMatrix`, `IsQR0Matrix`:
  Definition (Case `QR`-matrix).
- `isPNMatrix_iff_sign`, `isAlmostPNMatrix_iff_sign`, `isWeakPNMatrix_iff_sign`,
  `isPN0Matrix_iff_sign`, `isQRMatrix_iff_sign`, `isAlmostQRMatrix_iff_sign`,
  `isWeakQRMatrix_iff_sign`, `isQR0Matrix_iff_sign`:
  Explicit `SignType.sign` characterizations for the `PN` and `QR` families.
- `det_mul_inv_principalMinor_eq_compl`, `isAlmostPMatrix_iff_isNMatrix_of_mul_eq_one`,
  `isAlmostPMatrix_iff_inv_isNMatrix`: Remark `\label{obs1}` (1).
- `IsPMatrix.isQMatrix`, `IsNMatrix.isRMatrix`, `IsPNMatrix.isQRMatrix` (and almost/weak/sub-zero
  counterparts): Remark `\label{obs1}` (2)–(4).

## Source correspondence

- `main.tex`, Section 1.2:
  - Definition (Case `P`-matrix, lines 129–137): `IsPMatrix`, `IsAlmostPMatrix`, `IsWeakPMatrix`,
    `IsP0Matrix`.
  - Definition (Case `N`-matrix, lines 139–146): `IsNMatrix`, `IsAlmostNMatrix`, `IsWeakNMatrix`,
    `IsN0Matrix`.
  - Definition (Case `PN`-matrix, lines 150–159): `IsPNMatrix`, `IsAlmostPNMatrix`,
    `IsWeakPNMatrix`, `IsPN0Matrix`.
  - Definition (Case `Q`-matrix, lines 161–168): `IsQMatrix`, `IsAlmostQMatrix`, `IsWeakQMatrix`,
    `IsQ0Matrix`.
  - Definition (Case `R`-matrix, lines 172–179): `IsRMatrix`, `IsAlmostRMatrix`, `IsWeakRMatrix`,
    `IsR0Matrix`.
  - Definition (Case `QR`-matrix, lines 181–190): `IsQRMatrix`, `IsAlmostQRMatrix`,
    `IsWeakQRMatrix`, `IsQR0Matrix`.
  - Remark `\label{obs1}` (lines 193–200): `isAlmostPMatrix_iff_inv_isNMatrix` (item 1) and the
    `P → Q`, `N → R`, `PN → QR` inclusion theorems (items 2–4).

## Source notes

- The formalization adopts the intended sharp definitions matching Section 2 and the literature
  (`Case P-matrix (4)` and `Case N-matrix (4)` apply to all nonempty principal minors rather than
  "all other" proper minors; `Case QR-matrix (1)` and `(2)` constrain the sign of the sum
  `E_k(A)` of `k × k` principal minors as used in `main.tex` lines 352 and 359–362; and
  `Remark \label{obs1} (4)` includes `(PN)₀ ⊆ (QR)₀`). See `Witnesses.lean` for explicit
  counterexamples to the literal wording of lines 134, 144, and 183.
-/

namespace Papers.arxiv_2305_08861

open Matrix

public section

section MinorPredicates

variable {ι R : Type*} [DecidableEq ι] [CommRing R] [LinearOrder R]

/-! ### 1. Individual principal-minor predicates (`P`, `P₀`, `N`, `N₀`, `PN`, `(PN)₀`) -/

/-- `A` is a **`P`-matrix** if all its nonempty principal minors are positive. -/
def IsPMatrix (A : Matrix ι ι R) : Prop :=
  Matrix.IsPMatrix A

/-- `IsPMatrix` coincides with the canonical `Matrix.IsPMatrix` predicate. -/
theorem isPMatrix_iff_matrix_isPMatrix {A : Matrix ι ι R} :
    IsPMatrix A ↔ A.IsPMatrix :=
  Iff.rfl

/-- `IsPMatrix` unfolds to `Matrix.IsPMatrix` (all nonempty principal minors strictly positive). -/
@[simp]
theorem isPMatrix_iff {A : Matrix ι ι R} :
    IsPMatrix A ↔ ∀ s : Finset ι, s.Nonempty → 0 < A.principalMinor s :=
  Matrix.isPMatrix_iff

/-- `A` is a **`P₀`-matrix** if all principal minors are nonnegative (note: item (4) of
`Case P-matrix` in the source paper has the minor typographical slip "all other principal
minors" instead of "all principal minors"). -/
def IsP0Matrix (A : Matrix ι ι R) : Prop :=
  Matrix.IsP0Matrix A

/-- `IsP0Matrix` coincides with the canonical `Matrix.IsP0Matrix` predicate. -/
theorem isP0Matrix_iff_matrix_isP0Matrix {A : Matrix ι ι R} :
    IsP0Matrix A ↔ A.IsP0Matrix :=
  Iff.rfl

/-- `IsP0Matrix` unfolds to `Matrix.IsP0Matrix` (all principal minors nonnegative). -/
@[simp]
theorem isP0Matrix_iff {A : Matrix ι ι R} :
    IsP0Matrix A ↔ ∀ s : Finset ι, 0 ≤ A.principalMinor s :=
  Matrix.isP0Matrix_iff

/-- `A` is an **`N`-matrix** if all its nonempty principal minors are negative. -/
def IsNMatrix (A : Matrix ι ι R) : Prop :=
  Matrix.IsNMatrix A

/-- `IsNMatrix` coincides with the canonical `Matrix.IsNMatrix` predicate. -/
theorem isNMatrix_iff_matrix_isNMatrix {A : Matrix ι ι R} :
    IsNMatrix A ↔ A.IsNMatrix :=
  Iff.rfl

/-- `IsNMatrix` unfolds to `Matrix.IsNMatrix` (all nonempty principal minors strictly
negative). -/
@[simp]
theorem isNMatrix_iff {A : Matrix ι ι R} :
    IsNMatrix A ↔ ∀ s : Finset ι, s.Nonempty → A.principalMinor s < 0 :=
  Matrix.isNMatrix_iff

/-- `A` is an **`N₀`-matrix** if all nonempty principal minors are nonpositive (note: item (4) of
`Case N-matrix` in the source paper has the minor typographical slip "all other principal
minors" instead of "all principal minors"). -/
def IsN0Matrix (A : Matrix ι ι R) : Prop :=
  ∀ s : Finset ι, s.Nonempty → A.principalMinor s ≤ 0

/-- Unfolding lemma for `IsN0Matrix`. -/
@[simp]
theorem isN0Matrix_iff {A : Matrix ι ι R} :
    IsN0Matrix A ↔ ∀ s : Finset ι, s.Nonempty → A.principalMinor s ≤ 0 :=
  Iff.rfl

/-- `A` is a **`PN`-matrix** if each `k × k` principal minor (`1 ≤ k ≤ n`) has sign `(-1)^{k-1}`,
expressed as `0 < (-1)^(k - 1) * A.principalMinor s`. -/
def IsPNMatrix (A : Matrix ι ι R) : Prop :=
  ∀ s : Finset ι, s.Nonempty → 0 < (-1 : R) ^ (s.card - 1) * A.principalMinor s

/-- Unfolding lemma for `IsPNMatrix`. -/
@[simp]
theorem isPNMatrix_iff {A : Matrix ι ι R} :
    IsPNMatrix A ↔ ∀ s : Finset ι, s.Nonempty → 0 < (-1 : R) ^ (s.card - 1) * A.principalMinor s :=
  Iff.rfl

/-- `A` is a **`(PN)₀`-matrix** if each `k × k` principal minor (`1 ≤ k ≤ n`) has sign `(-1)^{k-1}`
or `0`. -/
def IsPN0Matrix (A : Matrix ι ι R) : Prop :=
  ∀ s : Finset ι, s.Nonempty → 0 ≤ (-1 : R) ^ (s.card - 1) * A.principalMinor s

/-- Unfolding lemma for `IsPN0Matrix`. -/
@[simp]
theorem isPN0Matrix_iff {A : Matrix ι ι R} :
    IsPN0Matrix A ↔ ∀ s : Finset ι, s.Nonempty → 0 ≤ (-1 : R) ^ (s.card - 1) * A.principalMinor s :=
  Iff.rfl

end MinorPredicates

section FiniteDefinitions

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [LinearOrder R]

/-! ### 2. Almost and weak `P`, `N`, `PN` predicates -/

/-- `A` is an **almost `P`-matrix** if `\det(A) < 0` and all proper nonempty principal minors are
positive. -/
def IsAlmostPMatrix (A : Matrix ι ι R) : Prop :=
  A.det < 0 ∧ ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s

/-- Unfolding lemma for `IsAlmostPMatrix`. -/
@[simp]
theorem isAlmostPMatrix_iff {A : Matrix ι ι R} :
    IsAlmostPMatrix A ↔ A.det < 0 ∧
      ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → 0 < A.principalMinor s :=
  Iff.rfl

/-- `A` is a **weak `P`-matrix** if `\det(A) > 0` and all proper nonempty principal minors are
nonnegative. -/
def IsWeakPMatrix (A : Matrix ι ι R) : Prop :=
  0 < A.det ∧ ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → 0 ≤ A.principalMinor s

/-- Unfolding lemma for `IsWeakPMatrix`. -/
@[simp]
theorem isWeakPMatrix_iff {A : Matrix ι ι R} :
    IsWeakPMatrix A ↔ 0 < A.det ∧
      ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → 0 ≤ A.principalMinor s :=
  Iff.rfl

/-- `A` is an **almost `N`-matrix** if `\det(A) > 0` and all proper nonempty principal minors are
negative. -/
def IsAlmostNMatrix (A : Matrix ι ι R) : Prop :=
  0 < A.det ∧ ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → A.principalMinor s < 0

/-- Unfolding lemma for `IsAlmostNMatrix`. -/
@[simp]
theorem isAlmostNMatrix_iff {A : Matrix ι ι R} :
    IsAlmostNMatrix A ↔ 0 < A.det ∧
      ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → A.principalMinor s < 0 :=
  Iff.rfl

/-- `A` is a **weak `N`-matrix** if `\det(A) < 0` and all proper nonempty principal minors are
nonpositive. -/
def IsWeakNMatrix (A : Matrix ι ι R) : Prop :=
  A.det < 0 ∧ ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → A.principalMinor s ≤ 0

/-- Unfolding lemma for `IsWeakNMatrix`. -/
@[simp]
theorem isWeakNMatrix_iff {A : Matrix ι ι R} :
    IsWeakNMatrix A ↔ A.det < 0 ∧
      ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → A.principalMinor s ≤ 0 :=
  Iff.rfl

/-- `A` is an **almost `PN`-matrix** if `\det(A)` has sign `(-1)^n` and each proper `k × k`
principal minor (`1 ≤ k ≤ n - 1`) has sign `(-1)^{k-1}`. -/
def IsAlmostPNMatrix (A : Matrix ι ι R) : Prop :=
  0 < (-1 : R) ^ Fintype.card ι * A.det ∧
    ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → 0 < (-1 : R) ^ (s.card - 1) * A.principalMinor s

/-- Unfolding lemma for `IsAlmostPNMatrix`. -/
@[simp]
theorem isAlmostPNMatrix_iff {A : Matrix ι ι R} :
    IsAlmostPNMatrix A ↔ 0 < (-1 : R) ^ Fintype.card ι * A.det ∧
      ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
        0 < (-1 : R) ^ (s.card - 1) * A.principalMinor s :=
  Iff.rfl

/-- `A` is a **weak `PN`-matrix** (`n ≥ 1`) if `\det(A)` has sign `(-1)^{n-1}` and each proper
`k × k` principal minor (`1 ≤ k ≤ n - 1`) has sign `(-1)^{k-1}` or `0`. -/
def IsWeakPNMatrix (A : Matrix ι ι R) : Prop :=
  0 < Fintype.card ι ∧ 0 < (-1 : R) ^ (Fintype.card ι - 1) * A.det ∧
    ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
      0 ≤ (-1 : R) ^ (s.card - 1) * A.principalMinor s

/-- Unfolding lemma for `IsWeakPNMatrix`. -/
@[simp]
theorem isWeakPNMatrix_iff {A : Matrix ι ι R} :
    IsWeakPNMatrix A ↔ 0 < Fintype.card ι ∧
      0 < (-1 : R) ^ (Fintype.card ι - 1) * A.det ∧
      ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
        0 ≤ (-1 : R) ^ (s.card - 1) * A.principalMinor s :=
  Iff.rfl

/-! ### 3. Case `Q`-matrix -/

/-- `A` is a **`Q`-matrix** if for each `k ∈ {1, ..., n}`, the sum `E_k(A)` of all `k × k`
principal minors is positive. -/
def IsQMatrix (A : Matrix ι ι R) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → 0 < A.principalMinorSum k

/-- Unfolding lemma for `IsQMatrix`. -/
@[simp]
theorem isQMatrix_iff {A : Matrix ι ι R} :
    IsQMatrix A ↔ ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → 0 < A.principalMinorSum k :=
  Iff.rfl

/-- `A` is an **almost `Q`-matrix** if `\det(A) < 0` and for each `k ∈ {1, ..., n - 1}`,
`E_k(A) > 0`. -/
def IsAlmostQMatrix (A : Matrix ι ι R) : Prop :=
  A.det < 0 ∧ ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι → 0 < A.principalMinorSum k

/-- Unfolding lemma for `IsAlmostQMatrix`. -/
@[simp]
theorem isAlmostQMatrix_iff {A : Matrix ι ι R} :
    IsAlmostQMatrix A ↔ A.det < 0 ∧
      ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι → 0 < A.principalMinorSum k :=
  Iff.rfl

/-- `A` is a **weak `Q`-matrix** if `\det(A) > 0` and for each `k ∈ {1, ..., n - 1}`,
`E_k(A) ≥ 0`. -/
def IsWeakQMatrix (A : Matrix ι ι R) : Prop :=
  0 < A.det ∧ ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι → 0 ≤ A.principalMinorSum k

/-- Unfolding lemma for `IsWeakQMatrix`. -/
@[simp]
theorem isWeakQMatrix_iff {A : Matrix ι ι R} :
    IsWeakQMatrix A ↔ 0 < A.det ∧
      ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι → 0 ≤ A.principalMinorSum k :=
  Iff.rfl

/-- `A` is a **`Q₀`-matrix** if for each `k ∈ {1, ..., n}`, `E_k(A) ≥ 0`. -/
def IsQ0Matrix (A : Matrix ι ι R) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → 0 ≤ A.principalMinorSum k

/-- Unfolding lemma for `IsQ0Matrix`. -/
@[simp]
theorem isQ0Matrix_iff {A : Matrix ι ι R} :
    IsQ0Matrix A ↔ ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → 0 ≤ A.principalMinorSum k :=
  Iff.rfl

/-! ### 4. Case `R`-matrix -/

/-- `A` is an **`R`-matrix** if for each `k ∈ {1, ..., n}`, `E_k(A) < 0`. -/
def IsRMatrix (A : Matrix ι ι R) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → A.principalMinorSum k < 0

/-- Unfolding lemma for `IsRMatrix`. -/
@[simp]
theorem isRMatrix_iff {A : Matrix ι ι R} :
    IsRMatrix A ↔ ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → A.principalMinorSum k < 0 :=
  Iff.rfl

/-- `A` is an **almost `R`-matrix** if `\det(A) > 0` and for each `k ∈ {1, ..., n - 1}`,
`E_k(A) < 0`. -/
def IsAlmostRMatrix (A : Matrix ι ι R) : Prop :=
  0 < A.det ∧ ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι → A.principalMinorSum k < 0

/-- Unfolding lemma for `IsAlmostRMatrix`. -/
@[simp]
theorem isAlmostRMatrix_iff {A : Matrix ι ι R} :
    IsAlmostRMatrix A ↔ 0 < A.det ∧
      ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι → A.principalMinorSum k < 0 :=
  Iff.rfl

/-- `A` is a **weak `R`-matrix** if `\det(A) < 0` and for each `k ∈ {1, ..., n - 1}`,
`E_k(A) ≤ 0`. -/
def IsWeakRMatrix (A : Matrix ι ι R) : Prop :=
  A.det < 0 ∧ ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι → A.principalMinorSum k ≤ 0

/-- Unfolding lemma for `IsWeakRMatrix`. -/
@[simp]
theorem isWeakRMatrix_iff {A : Matrix ι ι R} :
    IsWeakRMatrix A ↔ A.det < 0 ∧
      ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι → A.principalMinorSum k ≤ 0 :=
  Iff.rfl

/-- `A` is an **`R₀`-matrix** if for each `k ∈ {1, ..., n}`, `E_k(A) ≤ 0`. -/
def IsR0Matrix (A : Matrix ι ι R) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → A.principalMinorSum k ≤ 0

/-- Unfolding lemma for `IsR0Matrix`. -/
@[simp]
theorem isR0Matrix_iff {A : Matrix ι ι R} :
    IsR0Matrix A ↔ ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → A.principalMinorSum k ≤ 0 :=
  Iff.rfl

/-! ### 5. Case `QR`-matrix -/

/-- `A` is a **`QR`-matrix** if for each `k ∈ {1, ..., n}`, the sign of the sum `E_k(A)` of
all `k × k` principal minors is `(-1)^{k-1}` (note: item (1) of `Case QR-matrix` in the source
paper has the minor typographical slip "the sum of all `k × k` principal minors is
`(-1)^{k-1}`", omitting "the sign of"). -/
def IsQRMatrix (A : Matrix ι ι R) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → 0 < (-1 : R) ^ (k - 1) * A.principalMinorSum k

/-- Unfolding lemma for `IsQRMatrix`. -/
@[simp]
theorem isQRMatrix_iff {A : Matrix ι ι R} :
    IsQRMatrix A ↔ ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      0 < (-1 : R) ^ (k - 1) * A.principalMinorSum k :=
  Iff.rfl

/-- `A` is an **almost `QR`-matrix** if `\det(A)` has sign `(-1)^n` and for each
`k ∈ {1, ..., n - 1}`, the sign of the sum `E_k(A)` of all `k × k` principal minors is
`(-1)^{k-1}` (note: item (2) of `Case QR-matrix` in the source paper has the minor typographical
slip "the sign of each `k × k` principal minor", omitting "the sum of all"). -/
def IsAlmostQRMatrix (A : Matrix ι ι R) : Prop :=
  0 < (-1 : R) ^ Fintype.card ι * A.det ∧
    ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι → 0 < (-1 : R) ^ (k - 1) * A.principalMinorSum k

/-- Unfolding lemma for `IsAlmostQRMatrix`. -/
@[simp]
theorem isAlmostQRMatrix_iff {A : Matrix ι ι R} :
    IsAlmostQRMatrix A ↔ 0 < (-1 : R) ^ Fintype.card ι * A.det ∧
      ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι → 0 < (-1 : R) ^ (k - 1) * A.principalMinorSum k :=
  Iff.rfl

/-- `A` is a **weak `QR`-matrix** (`n ≥ 1`) if `\det(A)` has sign `(-1)^{n-1}` and for each
`k ∈ {1, ..., n - 1}`, `E_k(A)` has sign `(-1)^{k-1}` or `0`. -/
def IsWeakQRMatrix (A : Matrix ι ι R) : Prop :=
  0 < Fintype.card ι ∧ 0 < (-1 : R) ^ (Fintype.card ι - 1) * A.det ∧
    ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι →
      0 ≤ (-1 : R) ^ (k - 1) * A.principalMinorSum k

/-- Unfolding lemma for `IsWeakQRMatrix`. -/
@[simp]
theorem isWeakQRMatrix_iff {A : Matrix ι ι R} :
    IsWeakQRMatrix A ↔ 0 < Fintype.card ι ∧
      0 < (-1 : R) ^ (Fintype.card ι - 1) * A.det ∧
      ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι →
        0 ≤ (-1 : R) ^ (k - 1) * A.principalMinorSum k :=
  Iff.rfl

/-- `A` is a **`(QR)₀`-matrix** if for each `k ∈ {1, ..., n}`, `E_k(A)` has sign `(-1)^{k-1}` or
`0`. -/
def IsQR0Matrix (A : Matrix ι ι R) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → 0 ≤ (-1 : R) ^ (k - 1) * A.principalMinorSum k

/-- Unfolding lemma for `IsQR0Matrix`. -/
@[simp]
theorem isQR0Matrix_iff {A : Matrix ι ι R} :
    IsQR0Matrix A ↔ ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      0 ≤ (-1 : R) ^ (k - 1) * A.principalMinorSum k :=
  Iff.rfl

end FiniteDefinitions

/-! ### 6. Explicit `SignType.sign` characterizations (`PN` and `QR` families) -/

section SignCharacterizations

private lemma sign_eq_neg_one_pow_iff {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (m : ℕ) (x : R) :
    0 < (-1 : R) ^ m * x ↔ SignType.sign x = (-1 : SignType) ^ m := by
  have hs2 : (-1 : SignType) ^ 2 = 1 := rfl
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (-1 : R) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have h2 : (-1 : SignType) ^ (k + k) = 1 := by rw [← two_mul, pow_mul, hs2, one_pow]
    rw [h1, one_mul, h2, sign_eq_one_iff]
  · have h1 : (-1 : R) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have h2 : (-1 : SignType) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, hs2, one_pow, one_mul, pow_one]
    rw [h1, neg_one_mul, neg_pos, h2, sign_eq_neg_one_iff]

private lemma sign_eq_neg_one_pow_or_zero_iff {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (m : ℕ) (x : R) :
    0 ≤ (-1 : R) ^ m * x ↔ SignType.sign x = (-1 : SignType) ^ m ∨ SignType.sign x = 0 := by
  rw [le_iff_lt_or_eq, sign_eq_neg_one_pow_iff, sign_eq_zero_iff]
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hm : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [← one_mul x, ← hm, mul_assoc, ← h, mul_zero]

/-- `SignType.sign` formulation of `IsPNMatrix`. -/
theorem isPNMatrix_iff_sign {ι R : Type*} [DecidableEq ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Matrix ι ι R} :
    IsPNMatrix A ↔ ∀ s : Finset ι, s.Nonempty →
      SignType.sign (A.principalMinor s) = (-1 : SignType) ^ (s.card - 1) := by
  simp only [isPNMatrix_iff, sign_eq_neg_one_pow_iff]

/-- `SignType.sign` formulation of `IsAlmostPNMatrix`. -/
theorem isAlmostPNMatrix_iff_sign {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R} :
    IsAlmostPNMatrix A ↔ SignType.sign A.det = (-1 : SignType) ^ Fintype.card ι ∧
      ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
        SignType.sign (A.principalMinor s) = (-1 : SignType) ^ (s.card - 1) := by
  simp only [isAlmostPNMatrix_iff, sign_eq_neg_one_pow_iff]

/-- `SignType.sign` formulation of `IsWeakPNMatrix`. -/
theorem isWeakPNMatrix_iff_sign {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R} :
    IsWeakPNMatrix A ↔ 0 < Fintype.card ι ∧
      SignType.sign A.det = (-1 : SignType) ^ (Fintype.card ι - 1) ∧
      ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
        SignType.sign (A.principalMinor s) = (-1 : SignType) ^ (s.card - 1) ∨
          SignType.sign (A.principalMinor s) = 0 := by
  simp only [isWeakPNMatrix_iff, sign_eq_neg_one_pow_iff, sign_eq_neg_one_pow_or_zero_iff]

/-- `SignType.sign` formulation of `IsPN0Matrix`. -/
theorem isPN0Matrix_iff_sign {ι R : Type*} [DecidableEq ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {A : Matrix ι ι R} :
    IsPN0Matrix A ↔ ∀ s : Finset ι, s.Nonempty →
      SignType.sign (A.principalMinor s) = (-1 : SignType) ^ (s.card - 1) ∨
        SignType.sign (A.principalMinor s) = 0 := by
  simp only [isPN0Matrix_iff, sign_eq_neg_one_pow_or_zero_iff]

/-- `SignType.sign` formulation of `IsQRMatrix` (item (1) of `Case QR-matrix`, where the source
paper omits "the sign of" before "the sum of all `k × k` principal minors"). -/
theorem isQRMatrix_iff_sign {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R} :
    IsQRMatrix A ↔ ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      SignType.sign (A.principalMinorSum k) = (-1 : SignType) ^ (k - 1) := by
  simp only [isQRMatrix_iff, sign_eq_neg_one_pow_iff]

/-- `SignType.sign` formulation of `IsAlmostQRMatrix` (item (2) of `Case QR-matrix`, where the
source paper omits "the sum of all" before "`k × k` principal minor"). -/
theorem isAlmostQRMatrix_iff_sign {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R} :
    IsAlmostQRMatrix A ↔ SignType.sign A.det = (-1 : SignType) ^ Fintype.card ι ∧
      ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι →
        SignType.sign (A.principalMinorSum k) = (-1 : SignType) ^ (k - 1) := by
  simp only [isAlmostQRMatrix_iff, sign_eq_neg_one_pow_iff]

/-- `SignType.sign` formulation of `IsWeakQRMatrix`. -/
theorem isWeakQRMatrix_iff_sign {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R} :
    IsWeakQRMatrix A ↔ 0 < Fintype.card ι ∧
      SignType.sign A.det = (-1 : SignType) ^ (Fintype.card ι - 1) ∧
      ∀ k : ℕ, 1 ≤ k → k < Fintype.card ι →
        SignType.sign (A.principalMinorSum k) = (-1 : SignType) ^ (k - 1) ∨
          SignType.sign (A.principalMinorSum k) = 0 := by
  simp only [isWeakQRMatrix_iff, sign_eq_neg_one_pow_iff, sign_eq_neg_one_pow_or_zero_iff]

/-- `SignType.sign` formulation of `IsQR0Matrix`. -/
theorem isQR0Matrix_iff_sign {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι ι R} :
    IsQR0Matrix A ↔ ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      SignType.sign (A.principalMinorSum k) = (-1 : SignType) ^ (k - 1) ∨
        SignType.sign (A.principalMinorSum k) = 0 := by
  simp only [isQR0Matrix_iff, sign_eq_neg_one_pow_or_zero_iff]

end SignCharacterizations

/-! ### 7. Remark `\label{obs1}` (1): Jacobi complementary minor duality -/

section InverseDuality

private lemma compl_nonempty_of_ne_univ {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset ι}
    (hs : s ≠ Finset.univ) : sᶜ.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
  exact hs h

private lemma sum_compl_mul_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (s : Finset ι) (A B : Matrix ι ι R) (i j : ι) :
    (∑ x : {x // x ∈ s}, A i x.val * B x.val j) +
      ∑ x : {x // x ∉ s}, A i x.val * B x.val j = (A * B) i j := by
  rw [Matrix.mul_apply]
  simpa using (Fintype.sum_equiv (Equiv.sumCompl (· ∈ s))
    (fun z ↦ A i (Equiv.sumCompl (· ∈ s) z) * B (Equiv.sumCompl (· ∈ s) z) j)
    (fun x ↦ A i x * B x j) (fun _ ↦ rfl))

private lemma det_mul_principalMinor_eq_compl {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {A B : Matrix ι ι R} (hAB : A * B = 1) (s : Finset ι) :
    A.det * B.principalMinor s = A.principalMinor sᶜ := by
  let e : {i // i ∈ s} ⊕ {i // i ∉ s} ≃ ι := Equiv.sumCompl (· ∈ s)
  let A' := reindex e.symm e.symm A
  let A₁₁ : Matrix {i // i ∈ s} {i // i ∈ s} R := A.submatrix Subtype.val Subtype.val
  let A₁₂ : Matrix {i // i ∈ s} {i // i ∉ s} R := A.submatrix Subtype.val Subtype.val
  let A₂₁ : Matrix {i // i ∉ s} {i // i ∈ s} R := A.submatrix Subtype.val Subtype.val
  let A₂₂ : Matrix {i // i ∉ s} {i // i ∉ s} R := A.submatrix Subtype.val Subtype.val
  let B₁₁ : Matrix {i // i ∈ s} {i // i ∈ s} R := B.submatrix Subtype.val Subtype.val
  let B₂₁ : Matrix {i // i ∉ s} {i // i ∈ s} R := B.submatrix Subtype.val Subtype.val
  have hA'_blocks : A' = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  let M := fromBlocks B₁₁ 0 B₂₁ (1 : Matrix {i // i ∉ s} {i // i ∉ s} R)
  have hM_det : M.det = B.principalMinor s := by
    rw [det_fromBlocks_zero₁₂, det_one, mul_one, Matrix.principalMinor_def]
  have hA'_det : A'.det = A.det := det_reindex_self e.symm A
  have h11 : A₁₁ * B₁₁ + A₁₂ * B₂₁ = 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    change (∑ x : {x // x ∈ s}, A i.val x.val * B x.val j.val) +
        ∑ x : {x // x ∉ s}, A i.val x.val * B x.val j.val = (1 : Matrix _ _ R) i j
    rw [sum_compl_mul_eq, hAB, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  have h21 : A₂₁ * B₁₁ + A₂₂ * B₂₁ = 0 := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    change (∑ x : {x // x ∈ s}, A i.val x.val * B x.val j.val) +
        ∑ x : {x // x ∉ s}, A i.val x.val * B x.val j.val = 0
    rw [sum_compl_mul_eq, hAB, Matrix.one_apply]
    have hne : i.val ≠ j.val := fun h ↦ i.property (h ▸ j.property)
    simp [hne]
  have hprod : A' * M = fromBlocks 1 A₁₂ 0 A₂₂ := by
    rw [hA'_blocks]; dsimp [M]; rw [fromBlocks_multiply]; simp [h11, h21]
  have hdet_eq := congr_arg det hprod
  rw [det_mul, hA'_det, hM_det, det_fromBlocks_zero₂₁, det_one, one_mul] at hdet_eq
  have hcompl : A₂₂.det = A.principalMinor sᶜ := by
    rw [Matrix.principalMinor_def]
    let ec : {i // i ∈ sᶜ} ≃ {i // i ∉ s} :=
      Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl
    exact (det_reindex_self ec.symm A₂₂).symm
  rw [hdet_eq, hcompl]

/-- **Jacobi complementary principal minor identity**: for an invertible matrix `A` over a
commutative ring and any subset `s` of indices,
`A.det * A⁻¹.principalMinor s = A.principalMinor sᶜ`. -/
theorem det_mul_inv_principalMinor_eq_compl {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : Matrix ι ι R} (hA : IsUnit A) (s : Finset ι) :
    A.det * A⁻¹.principalMinor s = A.principalMinor sᶜ :=
  det_mul_principalMinor_eq_compl
    (Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)) s

private lemma neg_of_mul_pos_of_neg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b : R} (hab : 0 < a * b) (ha : a < 0) : b < 0 := by
  by_contra hb
  rw [not_lt] at hb
  exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ha.le hb) hab

/-- **Remark `\label{obs1}` (1) for right inverses**: over a strictly ordered commutative ring, if
`A * B = 1` (`n ≥ 1`), then `A` is an almost `P`-matrix if and only if `B` is an `N`-matrix. -/
theorem isAlmostPMatrix_iff_isNMatrix_of_mul_eq_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A B : Matrix ι ι R} (hAB : A * B = 1) :
    IsAlmostPMatrix A ↔ IsNMatrix B := by
  have hdet_mul : A.det * B.det = 1 := by rw [← det_mul, hAB, det_one]
  constructor
  · rintro ⟨hdet, hmin⟩
    rw [isNMatrix_iff]
    intro s hs
    by_cases hsuniv : s = Finset.univ
    · subst hsuniv
      rw [Matrix.principalMinor_univ]
      exact neg_of_mul_pos_of_neg (hdet_mul ▸ zero_lt_one) hdet
    · have hsc_pos : 0 < A.principalMinor sᶜ := hmin sᶜ (compl_nonempty_of_ne_univ hsuniv)
        (fun hsc_univ ↦ hs.ne_empty (by simpa using congr_arg compl hsc_univ))
      exact neg_of_mul_pos_of_neg
        (by rw [det_mul_principalMinor_eq_compl hAB s]; exact hsc_pos) hdet
  · intro hN
    have hB_det : B.det < 0 := (isNMatrix_iff_matrix_isNMatrix.mp hN).det_neg
    have hdet : A.det < 0 :=
      neg_of_mul_pos_of_neg (by rw [mul_comm, hdet_mul]; exact zero_lt_one) hB_det
    refine ⟨hdet, fun s hs hsuniv ↦ ?_⟩
    have hjac := det_mul_principalMinor_eq_compl hAB sᶜ
    rw [compl_compl] at hjac
    exact hjac ▸ mul_pos_of_neg_of_neg hdet
      ((isNMatrix_iff.mp hN) sᶜ (compl_nonempty_of_ne_univ hsuniv))

/-- **Remark `\label{obs1}` (1)**: over a linearly ordered field (`ℝ`), a matrix `A` of size
`n ≥ 1` is an almost `P`-matrix if and only if `A⁻¹` is an `N`-matrix. -/
theorem isAlmostPMatrix_iff_inv_isNMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (A : Matrix ι ι R) :
    IsAlmostPMatrix A ↔ IsNMatrix A⁻¹ := by
  refine ⟨fun hA ↦ (isAlmostPMatrix_iff_isNMatrix_of_mul_eq_one
    (Matrix.mul_nonsing_inv A (Ne.isUnit (ne_of_lt hA.1)))).mp hA, fun hN ↦ ?_⟩
  have hdet_inv : A⁻¹.det < 0 := (isNMatrix_iff_matrix_isNMatrix.mp hN).det_neg
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    simp [Matrix.nonsing_inv_apply_not_isUnit A (by simp [h0])] at hdet_inv
  exact (isAlmostPMatrix_iff_isNMatrix_of_mul_eq_one
    (Matrix.mul_nonsing_inv A (Ne.isUnit hA_det_ne))).mpr hN

end InverseDuality

/-! ### 8. Remark `\label{obs1}` (2)–(4): Inclusions between matrix families -/

section Inclusions

private lemma nonempty_powersetCard_of_le {ι : Type*} [Fintype ι] {k : ℕ}
    (hkn : k ≤ Fintype.card ι) :
    (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty :=
  Finset.powersetCard_nonempty.mpr (by simpa using hkn)

private lemma mem_powersetCard_pos_ne_univ {ι : Type*} [Fintype ι] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι) {s : Finset ι}
    (hs : s ∈ Finset.univ.powersetCard k) : s.Nonempty ∧ s ≠ Finset.univ := by
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  exact ⟨Finset.card_pos.mp (by omega), fun huniv ↦ by subst huniv; simp at hcard; omega⟩

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- **Remark `\label{obs1}` (2a)**: every `P`-matrix is a `Q`-matrix. -/
theorem IsPMatrix.isQMatrix {A : Matrix ι ι R} (hA : IsPMatrix A) : IsQMatrix A := by
  intro k hk1 hkn
  rw [Matrix.principalMinorSum_def]
  refine Finset.sum_pos (fun s hs ↦ ?_) (nonempty_powersetCard_of_le hkn)
  exact hA s (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hs).2]; omega))

/-- **Remark `\label{obs1}` (2b)**: every almost `P`-matrix is an almost `Q`-matrix. -/
theorem IsAlmostPMatrix.isAlmostQMatrix {A : Matrix ι ι R} (hA : IsAlmostPMatrix A) :
    IsAlmostQMatrix A := by
  refine ⟨hA.1, fun k hk1 hkn ↦ ?_⟩
  rw [Matrix.principalMinorSum_def]
  refine Finset.sum_pos (fun s hs ↦ ?_) (nonempty_powersetCard_of_le (le_of_lt hkn))
  obtain ⟨hne, huniv⟩ := mem_powersetCard_pos_ne_univ hk1 hkn hs
  exact hA.2 s hne huniv

/-- **Remark `\label{obs1}` (2c)**: every weak `P`-matrix is a weak `Q`-matrix. -/
theorem IsWeakPMatrix.isWeakQMatrix {A : Matrix ι ι R} (hA : IsWeakPMatrix A) :
    IsWeakQMatrix A := by
  refine ⟨hA.1, fun k hk1 hkn ↦ ?_⟩
  rw [Matrix.principalMinorSum_def]
  refine Finset.sum_nonneg fun s hs ↦ ?_
  obtain ⟨hne, huniv⟩ := mem_powersetCard_pos_ne_univ hk1 hkn hs
  exact hA.2 s hne huniv

/-- **Remark `\label{obs1}` (2d)**: every `P₀`-matrix is a `Q₀`-matrix. -/
theorem IsP0Matrix.isQ0Matrix {A : Matrix ι ι R} (hA : IsP0Matrix A) : IsQ0Matrix A := by
  intro k _ _
  rw [Matrix.principalMinorSum_def]
  exact Finset.sum_nonneg fun s _ ↦ hA s

/-- **Remark `\label{obs1}` (3a)**: every `N`-matrix is an `R`-matrix. -/
theorem IsNMatrix.isRMatrix {A : Matrix ι ι R} (hA : IsNMatrix A) : IsRMatrix A := by
  intro k hk1 hkn
  rw [Matrix.principalMinorSum_def]
  refine Finset.sum_neg (fun s hs ↦ ?_) (nonempty_powersetCard_of_le hkn)
  exact (isNMatrix_iff.mp hA) s
    (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hs).2]; omega))

/-- **Remark `\label{obs1}` (3b)**: every almost `N`-matrix is an almost `R`-matrix. -/
theorem IsAlmostNMatrix.isAlmostRMatrix {A : Matrix ι ι R} (hA : IsAlmostNMatrix A) :
    IsAlmostRMatrix A := by
  refine ⟨hA.1, fun k hk1 hkn ↦ ?_⟩
  rw [Matrix.principalMinorSum_def]
  refine Finset.sum_neg (fun s hs ↦ ?_) (nonempty_powersetCard_of_le (le_of_lt hkn))
  obtain ⟨hne, huniv⟩ := mem_powersetCard_pos_ne_univ hk1 hkn hs
  exact hA.2 s hne huniv

/-- **Remark `\label{obs1}` (3c)**: every weak `N`-matrix is a weak `R`-matrix. -/
theorem IsWeakNMatrix.isWeakRMatrix {A : Matrix ι ι R} (hA : IsWeakNMatrix A) :
    IsWeakRMatrix A := by
  refine ⟨hA.1, fun k hk1 hkn ↦ ?_⟩
  rw [Matrix.principalMinorSum_def]
  refine Finset.sum_nonpos fun s hs ↦ ?_
  obtain ⟨hne, huniv⟩ := mem_powersetCard_pos_ne_univ hk1 hkn hs
  exact hA.2 s hne huniv

/-- **Remark `\label{obs1}` (3d)**: every `N₀`-matrix is an `R₀`-matrix. -/
theorem IsN0Matrix.isR0Matrix {A : Matrix ι ι R} (hA : IsN0Matrix A) : IsR0Matrix A := by
  intro k hk1 _
  rw [Matrix.principalMinorSum_def]
  refine Finset.sum_nonpos fun s hs ↦ ?_
  exact hA s (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hs).2]; omega))

/-- **Remark `\label{obs1}` (4a)**: every `PN`-matrix is a `QR`-matrix. -/
theorem IsPNMatrix.isQRMatrix {A : Matrix ι ι R} (hA : IsPNMatrix A) : IsQRMatrix A := by
  intro k hk1 hkn
  rw [Matrix.principalMinorSum_def, Finset.mul_sum]
  refine Finset.sum_pos (fun s hs ↦ ?_) (nonempty_powersetCard_of_le hkn)
  rw [← (Finset.mem_powersetCard.mp hs).2]
  exact hA s (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hs).2]; omega))

/-- **Remark `\label{obs1}` (4b)**: every almost `PN`-matrix is an almost `QR`-matrix. -/
theorem IsAlmostPNMatrix.isAlmostQRMatrix {A : Matrix ι ι R} (hA : IsAlmostPNMatrix A) :
    IsAlmostQRMatrix A := by
  refine ⟨hA.1, fun k hk1 hkn ↦ ?_⟩
  rw [Matrix.principalMinorSum_def, Finset.mul_sum]
  refine Finset.sum_pos (fun s hs ↦ ?_) (nonempty_powersetCard_of_le (le_of_lt hkn))
  obtain ⟨hne, huniv⟩ := mem_powersetCard_pos_ne_univ hk1 hkn hs
  rw [← (Finset.mem_powersetCard.mp hs).2]
  exact hA.2 s hne huniv

/-- **Remark `\label{obs1}` (4c)**: every weak `PN`-matrix is a weak `QR`-matrix. -/
theorem IsWeakPNMatrix.isWeakQRMatrix {A : Matrix ι ι R} (hA : IsWeakPNMatrix A) :
    IsWeakQRMatrix A := by
  refine ⟨hA.1, hA.2.1, fun k hk1 hkn ↦ ?_⟩
  rw [Matrix.principalMinorSum_def, Finset.mul_sum]
  refine Finset.sum_nonneg fun s hs ↦ ?_
  obtain ⟨hne, huniv⟩ := mem_powersetCard_pos_ne_univ hk1 hkn hs
  rw [← (Finset.mem_powersetCard.mp hs).2]
  exact hA.2.2 s hne huniv

/-- **Remark `\label{obs1}` (4d)** (`Remark 7(4)`): every `(PN)₀`-matrix is a `(QR)₀`-matrix
(note: the source paper's `Remark 7(4)` omits `, (PN)₀-matrix` in the first parenthetical list
before `is a QR-matrix (resp. almost QR-matrix, weak QR-matrix, (QR)₀-matrix)`). -/
theorem IsPN0Matrix.isQR0Matrix {A : Matrix ι ι R} (hA : IsPN0Matrix A) : IsQR0Matrix A := by
  intro k hk1 _
  rw [Matrix.principalMinorSum_def, Finset.mul_sum]
  refine Finset.sum_nonneg fun s hs ↦ ?_
  rw [← (Finset.mem_powersetCard.mp hs).2]
  exact hA s (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hs).2]; omega))

end Inclusions

end

end Papers.arxiv_2305_08861
