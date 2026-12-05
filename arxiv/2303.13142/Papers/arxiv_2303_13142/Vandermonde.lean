module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Chernyavskij, A. V. Lebedev, Yu. V.
   Trubnikov, "Hadamard and Vandermonde determinants and
   Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials",
   arXiv:2303.13142, https://arxiv.org/abs/2303.13142v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. M. Chernyavskij, A. V. Lebedev, and
Yu. V. Trubnikov, "Hadamard and Vandermonde determinants and
Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials",
arXiv:2303.13142 (v1), https://arxiv.org/abs/2303.13142v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2303_13142/README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Column and Reversed Vandermonde Determinants and Hankel Expansions

This module develops the column-oriented and row-reversed Vandermonde matrices and determinants over
commutative rings `R`, fields `K`, and `ℂ`, together with the general Cauchy–Binet / Sylvester
Hankel determinant expansion for weighted power sums `b n = ∑ j, w j * ξ j ^ n`.

## Main declarations

In `Papers.arxiv_2303_13142`:

* **Column Vandermonde matrix and determinant**:
  - `Papers.arxiv_2303_13142.colVandermonde`,
    `Papers.arxiv_2303_13142.colVandermonde_def`,
    `Papers.arxiv_2303_13142.colVandermonde_apply`,
    `Papers.arxiv_2303_13142.colVandermonde_eq_vandermonde_transpose`
  - `Papers.arxiv_2303_13142.vandermondeDet`,
    `Papers.arxiv_2303_13142.vandermondeDet_def`,
    `Papers.arxiv_2303_13142.vandermondeDet_eq_det_vandermonde`,
    `Papers.arxiv_2303_13142.vandermondeDet_eq_prod`,
    `Papers.arxiv_2303_13142.vandermondeDet_zero`,
    `Papers.arxiv_2303_13142.vandermondeDet_one`,
    `Papers.arxiv_2303_13142.vandermondeDet_two`,
    `Papers.arxiv_2303_13142.vandermondeDet_ne_zero_iff`
* **Reversed Vandermonde matrix and determinant**:
  - `Papers.arxiv_2303_13142.revVandermonde`,
    `Papers.arxiv_2303_13142.revVandermonde_def`,
    `Papers.arxiv_2303_13142.revVandermonde_apply`
  - `Papers.arxiv_2303_13142.revVandermondeDet`,
    `Papers.arxiv_2303_13142.revVandermondeDet_def`,
    `Papers.arxiv_2303_13142.revVandermondeDet_zero`,
    `Papers.arxiv_2303_13142.revVandermondeDet_one`
* **Sign and reciprocal identities**:
  - `Papers.arxiv_2303_13142.vandermondeDet_eq_sign_mul_revVandermondeDet`,
    `Papers.arxiv_2303_13142.revVandermondeDet_eq_sign_mul_vandermondeDet`,
    `Papers.arxiv_2303_13142.vandermondeDet_comp_revPerm`,
    `Papers.arxiv_2303_13142.vandermondeDet_comp_revPerm_sq`
  - `Papers.arxiv_2303_13142.vandermondeDet_eq_prod_pow_mul_revVandermondeDet_inv`,
    `Papers.arxiv_2303_13142.vandermondeDet_eq_prod_pow_mul_sign_mul_vandermondeDet_inv`,
    `Papers.arxiv_2303_13142.vandermondeDet_inv_sq`,
    `Papers.arxiv_2303_13142.sum_perm_sign_div_pow_eq_vandermondeDet_inv`
* **Circle Vandermonde square phase identity**:
  - `Papers.arxiv_2303_13142.vandermondeDet_sq_eq_sign_mul_prod_pow_mul_pos_of_norm_eq`
* **Hankel determinant expansions for power sums**:
  - `Papers.arxiv_2303_13142.hankelDet_sum_mul_pow`,
    `Papers.arxiv_2303_13142.hankelDet_sum_mul_pow_self`,
    `Papers.arxiv_2303_13142.hankelDet_sum_mul_pow_eq_zero_of_lt`

## Source correspondence

From Chernyavskij–Lebedev–Trubnikov, *Hadamard and Vandermonde determinants and
Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials*,
`arXiv:2303.13142v1` (`main.tex`):

* `\eqref{e-4}` (`main.tex:168-181`):
  `Papers.arxiv_2303_13142.colVandermonde`,
  `Papers.arxiv_2303_13142.vandermondeDet`,
  `Papers.arxiv_2303_13142.vandermondeDet_one`,
  `Papers.arxiv_2303_13142.vandermondeDet_ne_zero_iff`
* `\eqref{e-4-0}` (`main.tex:183-195`):
  `Papers.arxiv_2303_13142.revVandermonde`,
  `Papers.arxiv_2303_13142.revVandermondeDet`,
  `Papers.arxiv_2303_13142.revVandermondeDet_one`
* `\eqref{e-4-1}` (`main.tex:196-199`):
  `Papers.arxiv_2303_13142.vandermondeDet_eq_sign_mul_revVandermondeDet`,
  `Papers.arxiv_2303_13142.revVandermondeDet_eq_sign_mul_vandermondeDet`
* `\eqref{e-4-2}` (`main.tex:200-203`):
  `Papers.arxiv_2303_13142.vandermondeDet_eq_prod_pow_mul_revVandermondeDet_inv`,
  `Papers.arxiv_2303_13142.vandermondeDet_eq_prod_pow_mul_sign_mul_vandermondeDet_inv`,
  `Papers.arxiv_2303_13142.vandermondeDet_inv_sq`
* `\eqref{e-0-4}` (`main.tex:282-289`):
  `Papers.arxiv_2303_13142.sum_perm_sign_div_pow_eq_vandermondeDet_inv`
* Theorems `\ref{t-1}` and `\ref{t-4}` (`\eqref{e-8}`, `\eqref{e-9}`, `\eqref{e-8'}`,
  `\eqref{e-10}`, `main.tex:209-338, 641-689`, Hankel expansion core):
  `Papers.arxiv_2303_13142.hankelDet_sum_mul_pow`,
  `Papers.arxiv_2303_13142.hankelDet_sum_mul_pow_self`,
  `Papers.arxiv_2303_13142.hankelDet_sum_mul_pow_eq_zero_of_lt`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_13142

namespace NumberWall

/-- The `r × r` Hankel matrix of a sequence `a : ℕ → R` starting at index `k`. -/
def hankelMatrix {R : Type*} (a : ℕ → R) (r k : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j : Fin r ↦ a (k + i + j)

/-- Definitional equation for `hankelMatrix`. -/
theorem hankelMatrix_def {R : Type*} (a : ℕ → R) (r k : ℕ) :
    hankelMatrix a r k = Matrix.of fun i j : Fin r ↦ a (k + i + j) := by rfl

/-- Entrywise evaluation of `hankelMatrix`. -/
@[simp, grind =]
theorem hankelMatrix_apply {R : Type*} (a : ℕ → R) (r k : ℕ) (i j : Fin r) :
    hankelMatrix a r k i j = a (k + i + j) := by rfl

/-- The `r × r` Hankel determinant of a sequence `a : ℕ → R` starting at index `k`. -/
def hankelDet {R : Type*} [CommRing R] (a : ℕ → R) (r k : ℕ) : R :=
  (hankelMatrix a r k).det

/-- Definitional equation for `hankelDet`. -/
theorem hankelDet_def {R : Type*} [CommRing R] (a : ℕ → R) (r k : ℕ) :
    hankelDet a r k = (hankelMatrix a r k).det := by rfl

/-- Order-`0` Hankel determinant equals `1`. -/
@[simp, grind =]
theorem hankelDet_zero {R : Type*} [CommRing R] (a : ℕ → R) (k : ℕ) :
    hankelDet a 0 k = 1 := by
  simp [hankelDet_def]

end NumberWall

/-! ### 1. Column Vandermonde matrix and determinant -/

section ColumnVandermonde

variable {R : Type*} [CommRing R]

/-- The `s × s` column Vandermonde matrix over `R`, whose `(i, j)`-entry is `α j ^ (i : ℕ)`. -/
def colVandermonde {s : ℕ} (α : Fin s → R) : Matrix (Fin s) (Fin s) R :=
  Matrix.of fun i j : Fin s ↦ α j ^ (i : ℕ)

/-- Definitional equation for `colVandermonde`. -/
theorem colVandermonde_def {s : ℕ} (α : Fin s → R) :
    colVandermonde α = Matrix.of fun i j : Fin s ↦ α j ^ (i : ℕ) := by rfl

/-- Entrywise evaluation of `colVandermonde`. -/
@[simp, grind =]
theorem colVandermonde_apply {s : ℕ} (α : Fin s → R) (i j : Fin s) :
    colVandermonde α i j = α j ^ (i : ℕ) := by rfl

/-- `colVandermonde α` equals the transpose of `Matrix.vandermonde α`. -/
theorem colVandermonde_eq_vandermonde_transpose {s : ℕ} (α : Fin s → R) :
    colVandermonde α = (Matrix.vandermonde α).transpose := by
  ext i j
  rfl

/-- The Vandermonde determinant `det (colVandermonde α)` of `α : Fin s → R`. -/
def vandermondeDet {s : ℕ} (α : Fin s → R) : R := (colVandermonde α).det

/-- Definitional equation for `vandermondeDet`. -/
theorem vandermondeDet_def {s : ℕ} (α : Fin s → R) :
    vandermondeDet α = (colVandermonde α).det := by rfl

/-- `vandermondeDet α` equals `(Matrix.vandermonde α).det`. -/
theorem vandermondeDet_eq_det_vandermonde {s : ℕ} (α : Fin s → R) :
    vandermondeDet α = (Matrix.vandermonde α).det := by
  rw [vandermondeDet_def, colVandermonde_eq_vandermonde_transpose, Matrix.det_transpose]

/-- Product formula for the Vandermonde determinant:
`vandermondeDet α = ∏ i : Fin s, ∏ j ∈ Finset.Ioi i, (α j - α i)`. -/
theorem vandermondeDet_eq_prod {s : ℕ} (α : Fin s → R) :
    vandermondeDet α = ∏ i : Fin s, ∏ j ∈ Finset.Ioi i, (α j - α i) := by
  rw [vandermondeDet_eq_det_vandermonde, Matrix.det_vandermonde]

/-- The `0 × 0` Vandermonde determinant equals `1`. -/
@[simp, grind =]
theorem vandermondeDet_zero (α : Fin 0 → R) : vandermondeDet α = 1 := by
  rw [vandermondeDet_def, Matrix.det_isEmpty]

/-- The `1 × 1` Vandermonde determinant equals `1`. -/
@[simp, grind =]
theorem vandermondeDet_one (α : Fin 1 → R) : vandermondeDet α = 1 := by
  rw [vandermondeDet_eq_prod]
  simp

/-- The `2 × 2` Vandermonde determinant `vandermondeDet α` equals `α 1 - α 0`. -/
theorem vandermondeDet_two (α : Fin 2 → R) : vandermondeDet α = α 1 - α 0 := by
  rw [vandermondeDet_eq_det_vandermonde, Matrix.det_fin_two]
  simp

/-- Over an integral domain `R`, `vandermondeDet α ≠ 0` if and only if `α` is injective. -/
theorem vandermondeDet_ne_zero_iff [IsDomain R] {s : ℕ} {α : Fin s → R} :
    vandermondeDet α ≠ 0 ↔ Function.Injective α := by
  rw [vandermondeDet_eq_det_vandermonde, Matrix.det_vandermonde_ne_zero_iff]

end ColumnVandermonde

/-! ### 2. Reversed Vandermonde matrix and determinant -/

section ReversedVandermonde

variable {R : Type*} [CommRing R]

/-- The `s × s` reversed Vandermonde matrix over `R` with `(i, j)`-entry `α j ^ (s - 1 - i)`. -/
def revVandermonde {s : ℕ} (α : Fin s → R) : Matrix (Fin s) (Fin s) R :=
  Matrix.of fun i j : Fin s ↦ α j ^ (s - 1 - (i : ℕ))

/-- Definitional equation for `revVandermonde`. -/
theorem revVandermonde_def {s : ℕ} (α : Fin s → R) :
    revVandermonde α = Matrix.of fun i j : Fin s ↦ α j ^ (s - 1 - (i : ℕ)) := by rfl

/-- Entrywise evaluation of `revVandermonde`. -/
@[simp, grind =]
theorem revVandermonde_apply {s : ℕ} (α : Fin s → R) (i j : Fin s) :
    revVandermonde α i j = α j ^ (s - 1 - (i : ℕ)) := by rfl

/-- The reversed Vandermonde determinant `det (revVandermonde α)` of `α : Fin s → R`. -/
def revVandermondeDet {s : ℕ} (α : Fin s → R) : R := (revVandermonde α).det

/-- Definitional equation for `revVandermondeDet`. -/
theorem revVandermondeDet_def {s : ℕ} (α : Fin s → R) :
    revVandermondeDet α = (revVandermonde α).det := by rfl

/-- The `0 × 0` reversed Vandermonde determinant equals `1`. -/
@[simp, grind =]
theorem revVandermondeDet_zero (α : Fin 0 → R) : revVandermondeDet α = 1 := by
  rw [revVandermondeDet_def, Matrix.det_isEmpty]

/-- The `1 × 1` reversed Vandermonde determinant equals `1`. -/
@[simp, grind =]
theorem revVandermondeDet_one (α : Fin 1 → R) : revVandermondeDet α = 1 := by
  rw [revVandermondeDet_def, Matrix.det_unique]
  simp

end ReversedVandermonde

/-! ### 3. Sign and reciprocal Vandermonde identities -/

section SignAndReciprocal

private theorem neg_one_pow_eq_of_mod_two_eq {R : Type*} [CommRing R] {a b : ℕ}
    (h : a % 2 = b % 2) : (-1 : R) ^ a = (-1 : R) ^ b := by
  have ha : (-1 : R) ^ a = (-1 : R) ^ (a % 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2]
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hb : (-1 : R) ^ b = (-1 : R) ^ (b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2]
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [ha, hb, h]

private theorem choose_two_mod_two (s : ℕ) : s.choose 2 % 2 = (s / 2) % 2 := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd' s with ⟨q, rfl | rfl⟩
  · cases q with
    | zero => simp
    | succ q =>
      have hsub : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
      have hmul : 2 * (q + 1) * (2 * (q + 1) - 1) = 2 * ((q + 1) * (2 * q + 1)) := by
        rw [hsub]
        ring
      rw [hmul, Nat.mul_div_right _ (by norm_num), Nat.mul_div_right _ (by norm_num)]
      have hexp : (q + 1) * (2 * q + 1) = 2 * (q * (q + 1)) + (q + 1) := by ring
      rw [hexp]
      omega
  · have hmul : (2 * q + 1) * (2 * q + 1 - 1) = 2 * ((2 * q + 1) * q) := by
      rw [Nat.add_sub_cancel]
      ring
    rw [hmul, Nat.mul_div_right _ (by norm_num), show (2 * q + 1) / 2 = q by omega]
    have hexp : (2 * q + 1) * q = 2 * (q * q) + q := by ring
    rw [hexp]
    omega

private theorem neg_one_pow_choose_two {R : Type*} [CommRing R] (s : ℕ) :
    (-1 : R) ^ s.choose 2 = (-1 : R) ^ (s / 2) :=
  neg_one_pow_eq_of_mod_two_eq (choose_two_mod_two s)

section RingSign

variable {R : Type*} [CommRing R]

/-- Relating `revVandermondeDet` to `vandermondeDet` via row reversal:
`revVandermondeDet α = (-1 : R) ^ (s / 2) * vandermondeDet α`. -/
theorem revVandermondeDet_eq_sign_mul_vandermondeDet {s : ℕ} (α : Fin s → R) :
    revVandermondeDet α = (-1 : R) ^ (s / 2) * vandermondeDet α := by
  have hsub : revVandermonde α = (colVandermonde α).submatrix Fin.revPerm id := by
    ext i j
    simp only [revVandermonde_apply, Matrix.submatrix_apply, id_eq, colVandermonde_apply,
      Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  rw [revVandermondeDet_def, hsub, Matrix.det_permute, Fin.sign_revPerm, ← vandermondeDet_def]
  push_cast
  rw [neg_one_pow_choose_two]

/-- Relating `vandermondeDet` to `revVandermondeDet` via row reversal:
`vandermondeDet α = (-1 : R) ^ (s / 2) * revVandermondeDet α`. -/
theorem vandermondeDet_eq_sign_mul_revVandermondeDet {s : ℕ} (α : Fin s → R) :
    vandermondeDet α = (-1 : R) ^ (s / 2) * revVandermondeDet α := by
  rw [revVandermondeDet_eq_sign_mul_vandermondeDet, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- Reversing the node order multiplies the Vandermonde determinant by `(-1 : R) ^ (s / 2)`. -/
theorem vandermondeDet_comp_revPerm {s : ℕ} (α : Fin s → R) :
    vandermondeDet (α ∘ Fin.revPerm) = (-1 : R) ^ (s / 2) * vandermondeDet α := by
  have hsub :
      Matrix.vandermonde (α ∘ Fin.revPerm) = (Matrix.vandermonde α).submatrix Fin.revPerm id := by
    ext i j
    rfl
  rw [vandermondeDet_eq_det_vandermonde, hsub, Matrix.det_permute, Fin.sign_revPerm,
    ← vandermondeDet_eq_det_vandermonde]
  push_cast
  rw [neg_one_pow_choose_two]

/-- Reversing the node order preserves the square of the Vandermonde determinant. -/
theorem vandermondeDet_comp_revPerm_sq {s : ℕ} (α : Fin s → R) :
    vandermondeDet (α ∘ Fin.revPerm) ^ 2 = vandermondeDet α ^ 2 := by
  rw [vandermondeDet_comp_revPerm, mul_pow, ← pow_mul, mul_comm (s / 2) 2, pow_mul, neg_one_sq,
    one_pow, one_mul]

end RingSign

section Reciprocal

variable {K : Type*} [Field K]

/-- Reciprocal relation expressing `vandermondeDet α` in terms of `revVandermondeDet` at
`fun i ↦ (α i)⁻¹`, for a nonvanishing node tuple `α : Fin s → K`. -/
theorem vandermondeDet_eq_prod_pow_mul_revVandermondeDet_inv {s : ℕ} (α : Fin s → K)
    (hα : ∀ i : Fin s, α i ≠ 0) :
    vandermondeDet α =
      (∏ i : Fin s, α i) ^ (s - 1) * revVandermondeDet (fun i ↦ (α i)⁻¹) := by
  have hmat :
      colVandermonde α =
        Matrix.of fun i j : Fin s ↦ α j ^ (s - 1) * revVandermonde (fun k ↦ (α k)⁻¹) i j := by
    ext i j
    simp only [colVandermonde_apply, Matrix.of_apply, revVandermonde_apply]
    have hi : (i : ℕ) < s := i.isLt
    calc
      α j ^ (i : ℕ)
          = α j ^ (i : ℕ) * ((α j) ^ (s - 1 - (i : ℕ)) * ((α j)⁻¹) ^ (s - 1 - (i : ℕ))) := by
            rw [← mul_pow, mul_inv_cancel₀ (hα j), one_pow, mul_one]
      _ = α j ^ ((i : ℕ) + (s - 1 - (i : ℕ))) * ((α j)⁻¹) ^ (s - 1 - (i : ℕ)) := by
            rw [pow_add, mul_assoc]
      _ = α j ^ (s - 1) * ((α j)⁻¹) ^ (s - 1 - (i : ℕ)) := by
            congr 2
            omega
  rw [vandermondeDet_def, hmat, Matrix.det_mul_row, Finset.prod_pow, revVandermondeDet_def]

/-- Reciprocal relation expressing `vandermondeDet α` in terms of `vandermondeDet` at
`fun i ↦ (α i)⁻¹`, for a nonvanishing node tuple `α : Fin s → K`. -/
theorem vandermondeDet_eq_prod_pow_mul_sign_mul_vandermondeDet_inv {s : ℕ} (α : Fin s → K)
    (hα : ∀ i : Fin s, α i ≠ 0) :
    vandermondeDet α =
      (∏ i : Fin s, α i) ^ (s - 1) * (-1 : K) ^ (s / 2) * vandermondeDet (fun i ↦ (α i)⁻¹) := by
  rw [vandermondeDet_eq_prod_pow_mul_revVandermondeDet_inv α hα,
    revVandermondeDet_eq_sign_mul_vandermondeDet, mul_assoc]

/-- Square of the reciprocal Vandermonde determinant `vandermondeDet (fun i ↦ (α i)⁻¹) ^ 2`
in terms of `vandermondeDet α ^ 2`, for a nonvanishing node tuple `α : Fin s → K`. -/
theorem vandermondeDet_inv_sq {s : ℕ} (α : Fin s → K) (hα : ∀ i : Fin s, α i ≠ 0) :
    vandermondeDet (fun i ↦ (α i)⁻¹) ^ 2 =
      ((∏ i : Fin s, α i) ^ (2 * (s - 1)))⁻¹ * vandermondeDet α ^ 2 := by
  have hprod_ne : (∏ i : Fin s, α i) ^ (2 * (s - 1)) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hα i)
  have hsq :
      vandermondeDet α ^ 2 =
        (∏ i : Fin s, α i) ^ (2 * (s - 1)) * vandermondeDet (fun i ↦ (α i)⁻¹) ^ 2 := by
    rw [vandermondeDet_eq_prod_pow_mul_sign_mul_vandermondeDet_inv α hα]
    have hsign : ((-1 : K) ^ (s / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      ((∏ i : Fin s, α i) ^ (s - 1) * (-1 : K) ^ (s / 2) *
          vandermondeDet (fun i ↦ (α i)⁻¹)) ^ 2
          = ((∏ i : Fin s, α i) ^ (s - 1)) ^ 2 * ((-1 : K) ^ (s / 2)) ^ 2 *
              vandermondeDet (fun i ↦ (α i)⁻¹) ^ 2 := by ring
      _ = (∏ i : Fin s, α i) ^ (2 * (s - 1)) * vandermondeDet (fun i ↦ (α i)⁻¹) ^ 2 := by
            rw [hsign, mul_one, ← pow_mul, mul_comm (s - 1) 2]
  rw [hsq, ← mul_assoc, inv_mul_cancel₀ hprod_ne, one_mul]

/-- Leibniz expansion of the reciprocal Vandermonde determinant `vandermondeDet (fun i ↦ (α i)⁻¹)`
over permutations of `Fin s`. -/
theorem sum_perm_sign_div_pow_eq_vandermondeDet_inv {s : ℕ} (α : Fin s → K) :
    ∑ σ : Equiv.Perm (Fin s),
        (Equiv.Perm.sign σ : K) * (∏ i : Fin s, α (σ i) ^ (i : ℕ))⁻¹ =
      vandermondeDet (fun i ↦ (α i)⁻¹) := by
  rw [vandermondeDet_eq_det_vandermonde, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  simp only [Matrix.vandermonde_apply, inv_pow, Finset.prod_inv_distrib]

end Reciprocal

end SignAndReciprocal

/-! ### 4. Circle Vandermonde square phase identity -/

section CircleVandermonde

private theorem prod_Ioi_mul_eq_prod_pow {R : Type*} [CommRing R] {s : ℕ} (ζ : Fin s → R) :
    (∏ i : Fin s, ∏ j ∈ Finset.Ioi i, (ζ i * ζ j)) = (∏ u : Fin s, ζ u) ^ (s - 1) := by
  have hIoi (i : Fin s) : Finset.Ioi i = Finset.univ.filter (fun j : Fin s ↦ i < j) := by
    ext j
    simp
  have hIio (j : Fin s) : Finset.Iio j = Finset.univ.filter (fun i : Fin s ↦ i < j) := by
    ext i
    simp
  have hsplit :
      (∏ i : Fin s, ∏ j ∈ Finset.Ioi i, (ζ i * ζ j)) =
        (∏ i : Fin s, ∏ _j ∈ Finset.Ioi i, ζ i) *
          (∏ i : Fin s, ∏ j ∈ Finset.Ioi i, ζ j) := by
    simp only [Finset.prod_mul_distrib]
  have hleft :
      (∏ i : Fin s, ∏ _j ∈ Finset.Ioi i, ζ i) = ∏ i : Fin s, ζ i ^ (Finset.Ioi i).card := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_const]
  have hright :
      (∏ i : Fin s, ∏ j ∈ Finset.Ioi i, ζ j) = ∏ j : Fin s, ζ j ^ (Finset.Iio j).card := by
    calc
      (∏ i : Fin s, ∏ j ∈ Finset.Ioi i, ζ j)
          = ∏ i : Fin s, ∏ j : Fin s, if i < j then ζ j else 1 := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [hIoi, Finset.prod_filter]
      _ = ∏ j : Fin s, ∏ i : Fin s, if i < j then ζ j else 1 := Finset.prod_comm
      _ = ∏ j : Fin s, ζ j ^ (Finset.Iio j).card := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← Finset.prod_filter, ← hIio, Finset.prod_const]
  have hcard : ∀ u : Fin s, (Finset.Ioi u).card + (Finset.Iio u).card = s - 1 := by
    intro u
    have hdisj : Disjoint (Finset.Ioi u) (Finset.Iio u) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        lt_asymm (Finset.mem_Ioi.mp hx1) (Finset.mem_Iio.mp hx2)
    have hunion : Finset.Ioi u ∪ Finset.Iio u = ({u} : Finset (Fin s))ᶜ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_compl,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_compl, Finset.card_singleton,
      Fintype.card_fin]
  rw [hsplit, hleft, hright, ← Finset.prod_mul_distrib]
  simp_rw [← pow_add, hcard, Finset.prod_pow]

private theorem prod_Ioi_neg_one {R : Type*} [CommRing R] (s : ℕ) :
    (∏ i : Fin s, ∏ _j ∈ Finset.Ioi i, (-1 : R)) = (-1 : R) ^ (s / 2) := by
  have hIoi (i : Fin s) : Finset.Ioi i = Finset.univ.filter (fun j : Fin s ↦ i < j) := by
    ext j
    simp
  have hsum : (∑ i : Fin s, (Finset.Ioi i).card) = s.choose 2 := by
    calc
      (∑ i : Fin s, (Finset.Ioi i).card)
          = ∑ i : Fin s, ∑ j : Fin s, if i < j then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hIoi, Finset.card_filter]
      _ = (Finset.univ.filter fun p : Fin s × Fin s ↦ p.1 < p.2).card := by
            rw [Finset.card_filter, Fintype.sum_prod_type]
      _ = s.choose 2 := by
            rw [Fintype.card_product_filter_lt, Fintype.card_fin]
  simp_rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum, hsum, neg_one_pow_choose_two]

/-- For distinct complex nodes `ζ : Fin s → ℂ` lying on a circle of radius `ρ > 0`, the square of
`vandermondeDet ζ` equals `(-1 : ℂ) ^ (s / 2) * (∏ i, ζ i) ^ (s - 1) * P_pos` for some
strictly positive real number `P_pos > 0`. -/
theorem vandermondeDet_sq_eq_sign_mul_prod_pow_mul_pos_of_norm_eq
    {s : ℕ} (ζ : Fin s → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hnorm : ∀ i : Fin s, ‖ζ i‖ = ρ) (hinj : Function.Injective ζ) :
    ∃ P_pos : ℝ, 0 < P_pos ∧
      vandermondeDet ζ ^ 2 = (-1 : ℂ) ^ (s / 2) * (∏ i : Fin s, ζ i) ^ (s - 1) * (P_pos : ℂ) := by
  let P_pos : ℝ := ∏ i : Fin s, ∏ j ∈ Finset.Ioi i, (‖ζ j - ζ i‖ ^ 2 / ρ ^ 2)
  refine ⟨P_pos, ?_, ?_⟩
  · refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.mem_Ioi.mp hj).ne
    have hsub_ne : ζ j - ζ i ≠ 0 := sub_ne_zero.mpr fun heq ↦ hne (hinj heq).symm
    have hnorm_pos : 0 < ‖ζ j - ζ i‖ := norm_pos_iff.mpr hsub_ne
    positivity
  · have hζ_ne : ∀ u : Fin s, ζ u ≠ 0 := fun u hu ↦ by
      have := hnorm u
      rw [hu, norm_zero] at this
      linarith
    have hconj : ∀ u : Fin s, starRingEnd ℂ (ζ u) = (ρ : ℂ) ^ 2 / ζ u := fun u ↦ by
      have hmul : ζ u * starRingEnd ℂ (ζ u) = (ρ : ℂ) ^ 2 := by
        calc
          ζ u * starRingEnd ℂ (ζ u) = (‖ζ u‖ : ℂ) ^ 2 := Complex.mul_conj' (ζ u)
          _ = (ρ : ℂ) ^ 2 := by rw [hnorm u]
      exact eq_div_of_mul_eq (hζ_ne u) (by rw [mul_comm, hmul])
    have hpair : ∀ i j : Fin s,
        (ζ j - ζ i) ^ 2 =
          (-1 : ℂ) * (ζ i * ζ j) * ((‖ζ j - ζ i‖ ^ 2 / ρ ^ 2 : ℝ) : ℂ) := fun i j ↦ by
      have hsq_norm : (ζ j - ζ i) * starRingEnd ℂ (ζ j - ζ i) = (‖ζ j - ζ i‖ : ℂ) ^ 2 :=
        Complex.mul_conj' (ζ j - ζ i)
      have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
      have hi : ζ i ≠ 0 := hζ_ne i
      have hj : ζ j ≠ 0 := hζ_ne j
      push_cast
      rw [← hsq_norm, map_sub, hconj j, hconj i]
      field_simp
      ring
    calc
      vandermondeDet ζ ^ 2
          = (∏ i : Fin s, ∏ j ∈ Finset.Ioi i, (ζ j - ζ i)) ^ 2 := by
            rw [vandermondeDet_eq_prod]
      _ = ∏ i : Fin s, ∏ j ∈ Finset.Ioi i, (ζ j - ζ i) ^ 2 := by
            simp only [Finset.prod_pow]
      _ = ∏ i : Fin s, ∏ j ∈ Finset.Ioi i,
            ((-1 : ℂ) * (ζ i * ζ j) * ((‖ζ j - ζ i‖ ^ 2 / ρ ^ 2 : ℝ) : ℂ)) := by
            refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hpair i j
      _ = (∏ i : Fin s, ∏ _j ∈ Finset.Ioi i, (-1 : ℂ)) *
            (∏ i : Fin s, ∏ j ∈ Finset.Ioi i, (ζ i * ζ j)) *
            (∏ i : Fin s, ∏ j ∈ Finset.Ioi i, ((‖ζ j - ζ i‖ ^ 2 / ρ ^ 2 : ℝ) : ℂ)) := by
            simp only [Finset.prod_mul_distrib]
      _ = (-1 : ℂ) ^ (s / 2) * (∏ i : Fin s, ζ i) ^ (s - 1) * (P_pos : ℂ) := by
            rw [prod_Ioi_neg_one s, prod_Ioi_mul_eq_prod_pow ζ]
            congr 1
            dsimp [P_pos]
            push_cast
            rfl

end CircleVandermonde

/-! ### 5. Sylvester–Hadamard–Vandermonde Hankel determinant expansion -/

section HankelExpansion

private theorem cauchyBinet_fin {R : Type*} [CommRing R] {r p : ℕ}
    (A : Matrix (Fin r) (Fin p) R) (B : Matrix (Fin p) (Fin r) R) :
    (A * B).det =
      ∑ J : Fin r ↪o Fin p, (A.submatrix id J).det * (B.submatrix J id).det := by
  classical
  have h1 :
      (A * B).det =
        ∑ f : Fin r → Fin p, (∏ i : Fin r, A i (f i)) * (B.submatrix f id).det := by
    rw [Matrix.det_apply']
    have hprod : ∀ σ : Equiv.Perm (Fin r),
        (∏ i : Fin r, (A * B) (σ i) i) =
          ∑ f : Fin r → Fin p, ∏ i : Fin r, A (σ i) (f i) * B (f i) i := fun σ ↦ by
      simp_rw [Matrix.mul_apply, Fintype.prod_sum]
    simp_rw [hprod, Finset.mul_sum]
    have hreidx : ∀ σ : Equiv.Perm (Fin r),
        ∑ f : Fin r → Fin p,
            (Equiv.Perm.sign σ : R) * ∏ i : Fin r, A (σ i) (f i) * B (f i) i =
          ∑ f : Fin r → Fin p,
            (Equiv.Perm.sign σ : R) *
              ((∏ i : Fin r, A i (f i)) * ∏ i : Fin r, B (f (σ i)) i) := by
      intro σ
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin p))) _ _ fun f ↦ ?_
      congr 1
      rw [Finset.prod_mul_distrib]
      congr 1
      · refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
        simp
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.submatrix_apply, id_eq]
    ring
  rw [h1]
  have hzero : ∀ f : Fin r → Fin p, ¬Function.Injective f →
      (∏ i : Fin r, A i (f i)) * (B.submatrix f id).det = 0 := by
    intro f hf
    rw [Function.Injective] at hf
    push Not at hf
    obtain ⟨i₁, i₂, hfi, hne⟩ := hf
    have hdet : (B.submatrix f id).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext j; simp [hfi])
    rw [hdet, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun f ↦ Function.Injective f)
    (fun f _ hne ↦ by by_contra hni; exact hne (hzero f hni))]
  let pairToFun : (Fin r ↪o Fin p) × Equiv.Perm (Fin r) → Fin r → Fin p :=
    fun q i ↦ q.1 (q.2 i)
  have hpair_inj : Function.Injective pairToFun := by
    rintro ⟨J₁, τ₁⟩ ⟨J₂, τ₂⟩ h
    have hfun : ∀ i, J₁ (τ₁ i) = J₂ (τ₂ i) := congrFun h
    have himg :
        Finset.univ.image (J₁ : Fin r → Fin p) = Finset.univ.image (J₂ : Fin r → Fin p) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨τ₂ (τ₁.symm x), by simpa using (hfun (τ₁.symm x)).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨τ₁ (τ₂.symm x), by simpa using hfun (τ₂.symm x)⟩
    have hcard : (Finset.univ.image (J₂ : Fin r → Fin p)).card = r := by
      rw [Finset.card_image_of_injective _ J₂.injective, Finset.card_fin]
    have hJ₁ : J₁ = (Finset.univ.image (J₂ : Fin r → Fin p)).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique' hcard fun x ↦ by
        rw [← himg]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hJ₂ : J₂ = (Finset.univ.image (J₂ : Fin r → Fin p)).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique' hcard fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hJ : J₁ = J₂ := hJ₁.trans hJ₂.symm
    subst hJ
    have hτ : τ₁ = τ₂ := by
      ext i
      exact congrArg Fin.val (J₁.injective (hfun i))
    simp [hτ]
  have hmem : ∀ q : (Fin r ↪o Fin p) × Equiv.Perm (Fin r),
      pairToFun q ∈ Finset.univ.filter (fun f : Fin r → Fin p ↦ Function.Injective f) := fun q ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact q.1.injective.comp q.2.injective
  have hsurj : ∀ f ∈ Finset.univ.filter (fun f : Fin r → Fin p ↦ Function.Injective f),
      ∃ q : (Fin r ↪o Fin p) × Equiv.Perm (Fin r), pairToFun q = f := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let S : Finset (Fin p) := Finset.univ.image f
    have hcard : S.card = r := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    let J : Fin r ↪o Fin p := S.orderEmbOfFin hcard
    have hmemJ : ∀ i : Fin r, f i ∈ Set.range J := fun i ↦ by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    let τfun : Fin r → Fin r := fun i ↦ Classical.choose (hmemJ i)
    have hτspec : ∀ i, J (τfun i) = f i := fun i ↦ Classical.choose_spec (hmemJ i)
    have hτinj : Function.Injective τfun := fun a b hab ↦
      hf (by rw [← hτspec a, ← hτspec b, hab])
    let τ : Equiv.Perm (Fin r) :=
      Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτinj)
    exact ⟨(J, τ), funext hτspec⟩
  have hbij :=
    Finset.sum_bij (s := (Finset.univ : Finset ((Fin r ↪o Fin p) × Equiv.Perm (Fin r))))
      (t := Finset.univ.filter (fun f : Fin r → Fin p ↦ Function.Injective f))
      (f := fun q ↦ (∏ i : Fin r, A i (pairToFun q i)) * (B.submatrix (pairToFun q) id).det)
      (g := fun f ↦ (∏ i : Fin r, A i (f i)) * (B.submatrix f id).det)
      (fun q _ ↦ pairToFun q) (fun q _ ↦ hmem q) (fun _ _ _ _ h ↦ hpair_inj h)
      (fun f hf ↦ by obtain ⟨q, hq⟩ := hsurj f hf; exact ⟨q, Finset.mem_univ _, hq⟩)
      (fun _ _ ↦ rfl)
  rw [← hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← Matrix.det_transpose (A.submatrix id J), Matrix.det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hsub : B.submatrix (pairToFun (J, τ)) id = (B.submatrix J id).submatrix τ id := rfl
  rw [hsub, Matrix.det_permute]
  simp only [pairToFun, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  ring

variable {R : Type*} [CommRing R]

/-- General Sylvester–Hadamard–Vandermonde Hankel determinant expansion over any commutative ring
`R`: the `r × r` Hankel determinant at offset `k` of the weighted power sum
`n ↦ ∑ j : Fin p, w j * ξ j ^ n` expands over strictly increasing `r`-tuples `J : Fin r ↪o Fin p`
as `∑ J, (∏ i, w (J i)) * (∏ i, ξ (J i)) ^ k * vandermondeDet (ξ ∘ J) ^ 2`. -/
theorem hankelDet_sum_mul_pow {p : ℕ} (w ξ : Fin p → R) (r k : ℕ) :
    NumberWall.hankelDet (fun n ↦ ∑ j : Fin p, w j * ξ j ^ n) r k =
      ∑ J : Fin r ↪o Fin p,
        (∏ i : Fin r, w (J i)) * (∏ i : Fin r, ξ (J i)) ^ k * vandermondeDet (ξ ∘ J) ^ 2 := by
  let A : Matrix (Fin r) (Fin p) R := Matrix.of fun i m ↦ ξ m ^ (i : ℕ)
  let B : Matrix (Fin p) (Fin r) R := Matrix.of fun m j ↦ w m * ξ m ^ k * ξ m ^ (j : ℕ)
  have hmat :
      NumberWall.hankelMatrix (fun n ↦ ∑ j : Fin p, w j * ξ j ^ n) r k = A * B := by
    ext i j
    simp only [NumberWall.hankelMatrix_apply, Matrix.mul_apply, Matrix.of_apply, A, B]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show k + (i : ℕ) + (j : ℕ) = (i : ℕ) + (k + (j : ℕ)) by omega, pow_add, pow_add]
    ring
  rw [NumberWall.hankelDet_def, hmat, cauchyBinet_fin]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hA : A.submatrix id J = colVandermonde (ξ ∘ J) := by
    ext i j
    rfl
  have hB :
      B.submatrix J id =
        Matrix.of fun i j : Fin r ↦
          (w (J i) * ξ (J i) ^ k) * Matrix.vandermonde (ξ ∘ J) i j := by
    ext i j
    simp [B, Matrix.vandermonde_apply]
  rw [hA, hB, Matrix.det_mul_column, ← vandermondeDet_def, ← vandermondeDet_eq_det_vandermonde]
  simp only [Finset.prod_mul_distrib, Finset.prod_pow]
  ring

/-- Top-order (`r = p`) Hankel determinant formula for weighted power sums:
`hankelDet (fun n ↦ ∑ j, w j * ξ j ^ n) p k` equals
`(∏ j, w j) * (∏ j, ξ j) ^ k * vandermondeDet ξ ^ 2`. -/
theorem hankelDet_sum_mul_pow_self {p : ℕ} (w ξ : Fin p → R) (k : ℕ) :
    NumberWall.hankelDet (fun n ↦ ∑ j : Fin p, w j * ξ j ^ n) p k =
      (∏ j : Fin p, w j) * (∏ j : Fin p, ξ j) ^ k * vandermondeDet ξ ^ 2 := by
  rw [hankelDet_sum_mul_pow]
  let idEmb : Fin p ↪o Fin p := RelEmbedding.refl (· ≤ ·)
  have hcard : (Finset.univ : Finset (Fin p)).card = p := Finset.card_fin p
  have huniq : ∀ J : Fin p ↪o Fin p, J = idEmb := fun J ↦ by
    have h1 := Finset.orderEmbOfFin_unique' (f := J) hcard fun x ↦ Finset.mem_univ _
    have h2 := Finset.orderEmbOfFin_unique' (f := idEmb) hcard fun x ↦ Finset.mem_univ _
    exact h1.trans h2.symm
  have huniv : (Finset.univ : Finset (Fin p ↪o Fin p)) = {idEmb} := by
    ext J
    simp [huniq J]
  rw [huniv, Finset.sum_singleton]
  rfl

/-- Vanishing of the `r × r` Hankel determinant of a `p`-term power sum whenever `p < r`. -/
theorem hankelDet_sum_mul_pow_eq_zero_of_lt {p : ℕ} (w ξ : Fin p → R) {r : ℕ} (k : ℕ)
    (hr : p < r) :
    NumberWall.hankelDet (fun n ↦ ∑ j : Fin p, w j * ξ j ^ n) r k = 0 := by
  rw [hankelDet_sum_mul_pow]
  have hempty : IsEmpty (Fin r ↪o Fin p) := ⟨fun J ↦ by
    have hle := Fintype.card_le_of_injective J J.injective
    simp only [Fintype.card_fin] at hle
    omega⟩
  exact Finset.sum_eq_zero fun J _ ↦ (hempty.false J).elim

end HankelExpansion

end Papers.arxiv_2303_13142
