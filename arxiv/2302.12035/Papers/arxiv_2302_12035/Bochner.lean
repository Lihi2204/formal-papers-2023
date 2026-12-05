module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misael E. Marriaga, Guillermo Vera de Salas, Marta Latorre, Rubén Muñoz Alcázar, "On classical
orthogonal polynomials and the Cholesky factorization of a class of Hankel matrices",
arXiv:2302.12035 (v1), https://arxiv.org/abs/2302.12035. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_12035.Basic
public import Papers.arxiv_2302_12035.Cholesky

/-!
# Bochner-Type Characterization of Classical Moment Sequences

This module formalizes the Bochner-type matrix and differential-operator characterization of
classical moment sequences: the banded matrices `R_n`, `N_n`, and `D_n = R_nᵀ N_n`, the
second-order Bochner differential operator `D[p] = φ p'' + ψ p'`, automatic nondegeneracy of
quasi-definite distributional Pearson equations, self-adjointness of `D_n` with respect to the
Hankel bilinear form `B_n`, and the eigenvector characterization of classical sequences in terms of
the columns of the Cholesky factor `S_nᵀ`.

## Main declarations

* `OrthogonalPolynomial.momentVec`, `OrthogonalPolynomial.matrixR`,
  `OrthogonalPolynomial.matrixR_one`, `OrthogonalPolynomial.matrixR_succ`,
  `OrthogonalPolynomial.matrixR_mulVec_momentVec_eq_zero_iff`,
  `OrthogonalPolynomial.vecToPoly_matrixR_transpose_mulVec`:
  moment vectors, the recurrence matrix `R_n`, its recursive block structure, moment-recurrence
  characterization, and representation of the first-order differential operator `φ p' + ψ p`.
* `OrthogonalPolynomial.matrixN`, `OrthogonalPolynomial.matrixN_zero`,
  `OrthogonalPolynomial.matrixN_one`, `OrthogonalPolynomial.vecToPoly_matrixN_mulVec`:
  the monomial differentiation matrix `N_n` and its action under `vecToPoly`.
* `OrthogonalPolynomial.matrixD`, `OrthogonalPolynomial.matrixD_zero`,
  `OrthogonalPolynomial.matrixD_succ`, `OrthogonalPolynomial.bochnerOp`,
  `OrthogonalPolynomial.bochnerOp_X_pow`, `OrthogonalPolynomial.vecToPoly_matrixD_mulVec`:
  the upper-triangular Bochner matrix `D_n = R_nᵀ N_n` and differential operator
  `bochnerOp φ ψ p = φ p'' + ψ p'`.
* `OrthogonalPolynomial.momentFunctional_bochnerOp_mul_comm`,
  `OrthogonalPolynomial.IsPearsonEquation.nondeg_of_isQuasiDefinite`,
  `OrthogonalPolynomial.IsPearsonEquation.scalar_nondeg_of_isQuasiDefinite`,
  `OrthogonalPolynomial.isClassicalSeq_iff_isClassicalFunctional`:
  formal self-adjointness of `bochnerOp`, automatic nondegeneracy of quasi-definite Pearson
  equations, and equivalence of classical sequences and classical moment functionals.
* `OrthogonalPolynomial.hankelForm_matrixD_comm`,
  `OrthogonalPolynomial.transpose_matrixD_mul_hankelMat`:
  self-adjointness of `D_n` with respect to `hankelForm μ n` and symmetry relation
  `D_nᵀ G_n = G_n D_n`.
* `OrthogonalPolynomial.bochnerOp_choleskyPoly_of_isClassicalSeq`,
  `OrthogonalPolynomial.matrixD_mulVec_sCol_of_isClassicalSeq`,
  `OrthogonalPolynomial.satisfiesMomentRecurrence_of_matrixD_mulVec_sCol`,
  `OrthogonalPolynomial.isClassicalSeq_of_matrixD_mulVec_sCol`,
  `OrthogonalPolynomial.isClassicalSeq_iff_matrixD_eigenvectors`,
  `OrthogonalPolynomial.matrixD_mulVec_sCol_chebyshevUSeq`:
  Bochner eigenvector characterization of classical sequences and Chebyshev `U` non-vacuity
  witness.

## Source correspondence

Corresponds to the beginning of Section 5 and Subsection *Bochner-type characterization* of
`main.tex` (lines 510–935):
* Definition `\label{def:matrixR}` and operator `\mathcal{R}` (lines 512–564):
  `matrixR`, `matrixR_one`, `matrixR_succ`, `momentVec`,
  `matrixR_mulVec_momentVec_eq_zero_iff`, `vecToPoly_matrixR_transpose_mulVec`,
  `matrixN`, `matrixN_zero`, `matrixN_one`, `vecToPoly_matrixN_mulVec`.
* Matrix `D_n` and operator `\label{def:operatorD}` (lines 568–590):
  `matrixD`, `matrixD_zero`, `matrixD_succ`, `bochnerOp`, `vecToPoly_matrixD_mulVec`.
* Theorem `\label{th:selfadjoint}` and `\label{eq:selfadjoint}` (lines 593–774):
  `hankelForm_matrixD_comm`, `transpose_matrixD_mul_hankelMat`.
* Theorem `\label{th:eighenvectors}` and polynomial eigenfunction reformulation (lines 786–935):
  `bochnerOp_choleskyPoly_of_isClassicalSeq`, `matrixD_mulVec_sCol_of_isClassicalSeq`,
  `satisfiesMomentRecurrence_of_matrixD_mulVec_sCol`,
  `isClassicalSeq_of_matrixD_mulVec_sCol`, `isClassicalSeq_iff_matrixD_eigenvectors`,
  `matrixD_mulVec_sCol_chebyshevUSeq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_12035

open PaperLib Polynomial
open scoped Matrix

namespace OrthogonalPolynomial

/-! ### 1. Moment Vectors and the Matrices `R_n`, `N_n`, `D_n`, and `bochnerOp` -/

/-- The column vector of moments `(μ 0, μ 1, ..., μ n)` of length `n + 1`. -/
def momentVec (μ : ℕ → ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i ↦ μ i

theorem momentVec_def (μ : ℕ → ℝ) (n : ℕ) :
    momentVec μ n = fun i : Fin (n + 1) ↦ μ i := rfl

@[simp, grind =]
theorem momentVec_apply (μ : ℕ → ℝ) (n : ℕ) (i : Fin (n + 1)) :
    momentVec μ n i = μ i := rfl

/-- The `n × (n + 1)` banded matrix `R_n` associated with real parameters `a, b, c, d, e`, whose
row `i` has entries `i * c`, `i * b + e`, and `i * a + d` in columns `i - 1`, `i`, and `i + 1`. -/
def matrixR (a b c d e : ℝ) (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if (j : ℕ) = (i : ℕ) + 1 then (i : ℝ) * a + d
    else if (j : ℕ) = (i : ℕ) then (i : ℝ) * b + e
    else if (j : ℕ) + 1 = (i : ℕ) then (i : ℝ) * c
    else 0

theorem matrixR_def (a b c d e : ℝ) (n : ℕ) :
    matrixR a b c d e n = Matrix.of (fun (i : Fin n) (j : Fin (n + 1)) ↦
      if (j : ℕ) = (i : ℕ) + 1 then (i : ℝ) * a + d
      else if (j : ℕ) = (i : ℕ) then (i : ℝ) * b + e
      else if (j : ℕ) + 1 = (i : ℕ) then (i : ℝ) * c
      else 0) := rfl

@[simp, grind =]
theorem matrixR_apply (a b c d e : ℝ) (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    matrixR a b c d e n i j =
      if (j : ℕ) = (i : ℕ) + 1 then (i : ℝ) * a + d
      else if (j : ℕ) = (i : ℕ) then (i : ℝ) * b + e
      else if (j : ℕ) + 1 = (i : ℕ) then (i : ℝ) * c
      else 0 := rfl

/-- Base case `R_1 = [e  d]`. -/
theorem matrixR_one (a b c d e : ℝ) :
    matrixR a b c d e 1 = Matrix.of ![![e, d]] := by
  ext i j
  fin_cases i; fin_cases j <;> simp

/-- Block recursive formula for `matrixR a b c d e (n + 1)` bordered from `matrixR a b c d e n`
by a zero last column in the first `n` rows and the recurrence row at index `n`. -/
theorem matrixR_succ (a b c d e : ℝ) (n : ℕ) :
    matrixR a b c d e (n + 1) = Matrix.of (fun (i : Fin (n + 1)) (j : Fin (n + 2)) ↦
      Fin.lastCases
        (if (j : ℕ) = n + 1 then (n : ℝ) * a + d
          else if (j : ℕ) = n then (n : ℝ) * b + e
          else if (j : ℕ) + 1 = n then (n : ℝ) * c
          else 0)
        (fun i' ↦ Fin.lastCases 0 (fun j' ↦ matrixR a b c d e n i' j') j)
        i) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simp [matrixR_apply]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, matrixR_apply,
        Fin.val_castSucc, Fin.val_last]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp [matrixR_apply]

private theorem sum_fin_ite_eq {M : Type*} [AddCommMonoid M] {m : ℕ} (k : ℕ) (hk : k < m)
    (f : ℕ → M) :
    (∑ j : Fin m, if (j : ℕ) = k then f j else 0) = f k := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hne
    exact ite_eq_right fun h ↦ hne (Fin.ext h)
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sum_fin_ite_succ_eq {M : Type*} [AddCommMonoid M] {m : ℕ} (k : ℕ) (hk : k ≤ m)
    (f : ℕ → M) (hf0 : k = 0 → f 0 = 0) :
    (∑ j : Fin m, if (j : ℕ) + 1 = k then f j else 0) = f (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [Nat.zero_sub, hf0 rfl]
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  · rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · simp [Nat.sub_add_cancel hkpos]
    · intro j _ hne
      exact ite_eq_right fun h ↦ hne (Fin.ext (show (j : ℕ) = k - 1 by omega))
    · intro h; exact (h (Finset.mem_univ _)).elim

private theorem matrixR_entry_split (a b c d e : ℝ) (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    matrixR a b c d e n i j =
      (if (j : ℕ) = (i : ℕ) + 1 then (i : ℝ) * a + d else 0) +
        (if (j : ℕ) = (i : ℕ) then (i : ℝ) * b + e else 0) +
        (if (j : ℕ) + 1 = (i : ℕ) then (i : ℝ) * c else 0) := by
  rw [matrixR_apply]
  by_cases h1 : (j : ℕ) = (i : ℕ) + 1
  · simp only [ite_eq_left h1, ite_eq_right (show (j : ℕ) ≠ (i : ℕ) by omega),
      ite_eq_right (show (j : ℕ) + 1 ≠ (i : ℕ) by omega), add_zero]
  · by_cases h2 : (j : ℕ) = (i : ℕ)
    · simp only [ite_eq_right h1, ite_eq_left h2,
        ite_eq_right (show (j : ℕ) + 1 ≠ (i : ℕ) by omega), zero_add, add_zero]
    · by_cases h3 : (j : ℕ) + 1 = (i : ℕ)
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, zero_add]
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero]

/-- Coordinate `i` of `(matrixR a b c d e n).mulVec (momentVec μ n)` equals the `i`-th second-order
moment recurrence expression. -/
theorem matrixR_mulVec_momentVec_apply (μ : ℕ → ℝ) (a b c d e : ℝ) (n : ℕ) (i : Fin n) :
    (matrixR a b c d e n).mulVec (momentVec μ n) i =
      ((i : ℝ) * a + d) * μ ((i : ℕ) + 1) + ((i : ℝ) * b + e) * μ i +
        (i : ℝ) * c * μ ((i : ℕ) - 1) := by
  have hmul : ∀ j : Fin (n + 1),
      matrixR a b c d e n i j * μ j =
        (if (j : ℕ) = (i : ℕ) + 1 then ((i : ℝ) * a + d) * μ j else 0) +
          (if (j : ℕ) = (i : ℕ) then ((i : ℝ) * b + e) * μ j else 0) +
          (if (j : ℕ) + 1 = (i : ℕ) then (i : ℝ) * c * μ j else 0) := fun j ↦ by
    rw [matrixR_entry_split]
    simp only [add_mul, ite_mul, zero_mul]
  simp only [Matrix.mulVec, dotProduct, momentVec_apply, hmul, Finset.sum_add_distrib]
  rw [sum_fin_ite_eq ((i : ℕ) + 1) (by omega) (fun k ↦ ((i : ℝ) * a + d) * μ k),
    sum_fin_ite_eq (i : ℕ) (by omega) (fun k ↦ ((i : ℝ) * b + e) * μ k),
    sum_fin_ite_succ_eq (i : ℕ) (by omega) (fun k ↦ (i : ℝ) * c * μ k) (fun h ↦ by simp [h])]

/-- Matrix formulation of the moment recurrence: `R_n *ᵥ M_n = 0` holds if and only if the
second-order moment recurrence holds for all `k < n`. -/
theorem matrixR_mulVec_momentVec_eq_zero_iff (μ : ℕ → ℝ) (a b c d e : ℝ) (n : ℕ) :
    (matrixR a b c d e n).mulVec (momentVec μ n) = 0 ↔
      ∀ k < n, ((k : ℝ) * a + d) * μ (k + 1) + ((k : ℝ) * b + e) * μ k +
        (k : ℝ) * c * μ (k - 1) = 0 := by
  constructor
  · intro h k hk
    have hi := congrFun h ⟨k, hk⟩
    simpa [matrixR_mulVec_momentVec_apply] using hi
  · intro h
    ext i
    rw [matrixR_mulVec_momentVec_apply, Pi.zero_apply]
    exact h i i.isLt

/-- Left multiplication by `(matrixR a b c d e (n + 1))ᵀ` represents the first-order differential
operator `p ↦ (a X^2 + b X + c) p' + (d X + e) p` on polynomials of degree at most `n`. -/
theorem vecToPoly_matrixR_transpose_mulVec (a b c d e : ℝ) {n : ℕ} (v : Fin (n + 1) → ℝ) :
    vecToPoly ((matrixR a b c d e (n + 1))ᵀ.mulVec v) =
      (C a * X ^ 2 + C b * X + C c) * (vecToPoly v).derivative +
        (C d * X + C e) * vecToPoly v := by
  rw [vecToPoly_def, vecToPoly_def, map_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ i : Fin (n + 2),
      C (matrixR a b c d e (n + 1) j i * v j) * X ^ (i : ℕ) =
        (if (i : ℕ) = (j : ℕ) + 1 then C (((j : ℝ) * a + d) * v j) * X ^ (i : ℕ) else 0) +
          (if (i : ℕ) = (j : ℕ) then C (((j : ℝ) * b + e) * v j) * X ^ (i : ℕ) else 0) +
          (if (i : ℕ) + 1 = (j : ℕ) then C ((j : ℝ) * c * v j) * X ^ (i : ℕ) else 0) := by
    intro i
    rw [matrixR_entry_split]
    simp only [add_mul, map_add, ite_mul, zero_mul, apply_ite C, map_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_fin_ite_eq ((j : ℕ) + 1) (by omega) (fun k ↦ C (((j : ℝ) * a + d) * v j) * X ^ k),
    sum_fin_ite_eq (j : ℕ) (by omega) (fun k ↦ C (((j : ℝ) * b + e) * v j) * X ^ k),
    sum_fin_ite_succ_eq (j : ℕ) (by omega) (fun k ↦ C ((j : ℝ) * c * v j) * X ^ k)
      (fun h ↦ by simp [h]),
    Polynomial.derivative_C_mul]
  cases hj : (j : ℕ) with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, Polynomial.derivative_one, mul_zero,
      C_0, add_zero, mul_one, pow_one, map_mul]
    ring
  | succ k =>
    rw [Polynomial.derivative_X_pow_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one]
    ring

/-- The `n × (n + 1)` differentiation matrix `N_n` with `(i, i + 1)` entry equal to `i + 1` and
all other entries zero. -/
def matrixN (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) = (i : ℕ) + 1 then (j : ℝ) else 0

theorem matrixN_def (n : ℕ) :
    matrixN n = Matrix.of (fun (i : Fin n) (j : Fin (n + 1)) ↦
      if (j : ℕ) = (i : ℕ) + 1 then (j : ℝ) else 0) := rfl

@[simp, grind =]
theorem matrixN_apply (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    matrixN n i j = if (j : ℕ) = (i : ℕ) + 1 then (j : ℝ) else 0 := rfl

/-- Base case `N_0 = 0`. -/
@[simp, grind =]
theorem matrixN_zero : matrixN 0 = 0 := by
  ext i
  exact i.elim0

/-- Base case `N_1 = [0  1]`. -/
theorem matrixN_one : matrixN 1 = Matrix.of ![![0, 1]] := by
  ext i j
  fin_cases i; fin_cases j <;> simp

/-- Left multiplication by `matrixN (n + 1)` corresponds under `vecToPoly` to polynomial
differentiation on polynomials of degree at most `n + 1`. -/
theorem vecToPoly_matrixN_mulVec {n : ℕ} (v : Fin (n + 2) → ℝ) :
    vecToPoly ((matrixN (n + 1)).mulVec v) = (vecToPoly v).derivative := by
  ext k
  rw [vecToPoly_coeff, Polynomial.coeff_derivative, vecToPoly_coeff]
  split_ifs with hk1 hk2
  · simp only [Matrix.mulVec, dotProduct, matrixN_apply]
    rw [Finset.sum_eq_single ⟨k + 1, hk2⟩]
    · simp [mul_comm]
    · intro j _ hne
      have hval : (j : ℕ) ≠ k + 1 := fun h ↦ hne (Fin.ext h)
      simp [hval]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · omega
  · omega
  · simp

/-- The `(n + 1) × (n + 1)` Bochner operator matrix `D_n = R_nᵀ * N_n`. -/
def matrixD (a b c d e : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (matrixR a b c d e n)ᵀ * matrixN n

theorem matrixD_def (a b c d e : ℝ) (n : ℕ) :
    matrixD a b c d e n = (matrixR a b c d e n)ᵀ * matrixN n := rfl

/-- Closed-form entrywise formula for the upper-triangular tridiagonal matrix `matrixD`. -/
@[simp, grind =]
theorem matrixD_apply (a b c d e : ℝ) (n : ℕ) (i j : Fin (n + 1)) :
    matrixD a b c d e n i j =
      if (i : ℕ) = (j : ℕ) then (j : ℝ) * (((j : ℝ) - 1) * a + d)
      else if (i : ℕ) + 1 = (j : ℕ) then (j : ℝ) * (((j : ℝ) - 1) * b + e)
      else if (i : ℕ) + 2 = (j : ℕ) then (j : ℝ) * (((j : ℝ) - 1) * c)
      else 0 := by
  rw [matrixD_def, Matrix.mul_apply]
  cases hj : (j : ℕ) with
  | zero =>
    have hsum : (∑ k : Fin n, (matrixR a b c d e n)ᵀ i k * matrixN n k j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [matrixN_apply, hj]
    rw [hsum, Nat.cast_zero]
    split_ifs <;> simp_all
  | succ m =>
    have hmn : m < n := by omega
    rw [Finset.sum_eq_single ⟨m, hmn⟩]
    · simp only [Matrix.transpose_apply, matrixN_apply, matrixR_apply, hj, ite_true]
      have hcast : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
      rw [hcast]
      by_cases h1 : (i : ℕ) = m + 1
      · simp only [ite_eq_left h1]; ring
      · by_cases h2 : (i : ℕ) + 1 = m + 1
        · have h2' : (i : ℕ) = m := by omega
          simp only [ite_eq_right h1, ite_eq_left h2', ite_eq_left h2]; ring
        · have h2' : (i : ℕ) ≠ m := by omega
          by_cases h3 : (i : ℕ) + 2 = m + 1
          · have h3' : (i : ℕ) + 1 = m := by omega
            simp only [ite_eq_right h1, ite_eq_right h2', ite_eq_left h3', ite_eq_right h2,
              ite_eq_left h3]; ring
          · have h3' : (i : ℕ) + 1 ≠ m := by omega
            simp only [ite_eq_right h1, ite_eq_right h2', ite_eq_right h3', ite_eq_right h2,
              ite_eq_right h3, zero_mul]
    · intro k _ hne
      have hval : (j : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hne (Fin.ext (show (k : ℕ) = m by omega))
      simp [matrixN_apply, hval]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Base case `D_0 = 0`. -/
@[simp, grind =]
theorem matrixD_zero (a b c d e : ℝ) : matrixD a b c d e 0 = 0 := by
  rw [matrixD_def, matrixN_zero, Matrix.mul_zero]

/-- Block recursive formula for `matrixD a b c d e (n + 1)` bordered from `matrixD a b c d e n`. -/
theorem matrixD_succ (a b c d e : ℝ) (n : ℕ) :
    matrixD a b c d e (n + 1) = Matrix.of (fun (i j : Fin (n + 2)) ↦
      Fin.lastCases
        (Fin.lastCases (((n + 1 : ℕ) : ℝ) * ((n : ℝ) * a + d)) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases
          (if (i' : ℕ) = n then ((n + 1 : ℕ) : ℝ) * ((n : ℝ) * b + e)
            else if (i' : ℕ) + 1 = n then ((n + 1 : ℕ) : ℝ) * ((n : ℝ) * c)
            else 0)
          (fun j' ↦ matrixD a b c d e n i' j')
          j)
        i) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [matrixD_apply]
  · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, matrixD_apply,
      Fin.val_last, Fin.val_castSucc]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · have hsub : (((n + 1 : ℕ) : ℝ) - 1) = (n : ℝ) := by push_cast; ring
    simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, matrixD_apply,
      Fin.val_castSucc, Fin.val_last, hsub]
    rw [ite_eq_right (by omega)]
    by_cases h1 : (i' : ℕ) = n
    · simp [h1]
    · have h1' : (i' : ℕ) + 1 ≠ n + 1 := by omega
      rw [ite_eq_right h1', ite_eq_right h1]
      by_cases h2 : (i' : ℕ) + 1 = n
      · have h2' : (i' : ℕ) + 2 = n + 1 := by omega
        simp [h2, h2']
      · have h2' : (i' : ℕ) + 2 ≠ n + 1 := by omega
        simp [h2, h2']
  · simp [matrixD_apply]

/-- The second-order Bochner differential operator `bochnerOp φ ψ p = φ * p'' + ψ * p'` on
`ℝ[X]`. -/
def bochnerOp (φ ψ p : ℝ[X]) : ℝ[X] :=
  φ * p.derivative.derivative + ψ * p.derivative

theorem bochnerOp_def (φ ψ p : ℝ[X]) :
    bochnerOp φ ψ p = φ * p.derivative.derivative + ψ * p.derivative := rfl

@[simp, grind =]
theorem bochnerOp_zero (φ ψ : ℝ[X]) : bochnerOp φ ψ 0 = 0 := by
  simp [bochnerOp_def]

@[simp, grind =]
theorem bochnerOp_add (φ ψ p q : ℝ[X]) :
    bochnerOp φ ψ (p + q) = bochnerOp φ ψ p + bochnerOp φ ψ q := by
  simp only [bochnerOp_def, Polynomial.derivative_add]
  ring

@[simp, grind =]
theorem bochnerOp_smul (φ ψ : ℝ[X]) (r : ℝ) (p : ℝ[X]) :
    bochnerOp φ ψ (r • p) = r • bochnerOp φ ψ p := by
  simp only [bochnerOp_def, Polynomial.derivative_smul, mul_smul_comm, smul_add]

@[simp, grind =]
theorem bochnerOp_C (φ ψ : ℝ[X]) (r : ℝ) : bochnerOp φ ψ (C r) = 0 := by
  simp [bochnerOp_def]

@[simp, grind =]
theorem bochnerOp_X (φ ψ : ℝ[X]) : bochnerOp φ ψ X = ψ := by
  simp [bochnerOp_def]

/-- Action of `bochnerOp φ ψ` on monomials `X ^ k`. -/
theorem bochnerOp_X_pow (φ ψ : ℝ[X]) (k : ℕ) :
    bochnerOp φ ψ (X ^ k) =
      φ * (C ((k : ℝ) * ((k : ℝ) - 1)) * X ^ (k - 2)) + ψ * (C (k : ℝ) * X ^ (k - 1)) := by
  match k with
  | 0 => simp [bochnerOp_def]
  | 1 => simp [bochnerOp_def]
  | m + 2 =>
    have h21 : m + 2 - 1 = m + 1 := by omega
    have h22 : m + 2 - 2 = m := by omega
    rw [bochnerOp_def, Polynomial.derivative_X_pow_succ, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow_succ, h21, h22]
    have h1 : (((m + 2 : ℕ) : ℝ) - 1) = (m : ℝ) + 1 := by push_cast; ring
    rw [h1]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_mul, map_add, map_one, map_ofNat]
    ring

/-- Matrix representation identity: left multiplication by `matrixD a b c d e n` corresponds under
`vecToPoly` to `bochnerOp (C a * X ^ 2 + C b * X + C c) (C d * X + C e)` on polynomials of degree
at most `n`. -/
theorem vecToPoly_matrixD_mulVec (a b c d e : ℝ) {n : ℕ} (v : Fin (n + 1) → ℝ) :
    vecToPoly ((matrixD a b c d e n).mulVec v) =
      bochnerOp (C a * X ^ 2 + C b * X + C c) (C d * X + C e) (vecToPoly v) := by
  cases n with
  | zero =>
    rw [matrixD_zero, Matrix.zero_mulVec, vecToPoly_zero, vecToPoly_def]
    simp
  | succ m =>
    rw [matrixD_def, ← Matrix.mulVec_mulVec, vecToPoly_matrixR_transpose_mulVec,
      vecToPoly_matrixN_mulVec, bochnerOp_def]

/-! ### 2. Self-Adjointness of `bochnerOp` and Automatic Nondegeneracy -/

private theorem quadratic_ne_zero_of_abs_pos {a b c : ℝ} (hpos : |a| + |b| + |c| > 0) :
    (C a * X ^ 2 + C b * X + C c : ℝ[X]) ≠ 0 := by
  intro h0
  have h2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h0
  have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
  have h0' := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h2 h1 h0'
  norm_num at h2 h1 h0'
  rw [h2, h1, h0'] at hpos
  norm_num at hpos

private theorem natDegree_quadratic_le_two (a b c : ℝ) :
    (C a * X ^ 2 + C b * X + C c : ℝ[X]).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_add_le _ _).trans
    (max_le (Polynomial.natDegree_C_mul_X_pow_le a 2) ?_)
  have h1 : (C b * X : ℝ[X]).natDegree ≤ 1 := by
    simpa [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1
  exact h1.trans (by omega)

private theorem derivative_derivative_quadratic (a b c : ℝ) :
    (C a * X ^ 2 + C b * X + C c : ℝ[X]).derivative.derivative = C (2 * a) := by
  have h1 : (C a * X ^ 2 + C b * X + C c : ℝ[X]).derivative = C (2 * a) * X + C b := by
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_C_mul_X_sq,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero, mul_comm a 2]
  rw [h1, Polynomial.derivative_add, Polynomial.derivative_C_mul_X, Polynomial.derivative_C,
    add_zero]

private theorem derivative_linear (d e : ℝ) : (C d * X + C e : ℝ[X]).derivative = C d := by
  rw [Polynomial.derivative_add, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]

private theorem apply_bochnerOp_mul_of_distDeriv_eq {u : ℝ[X] →ₗ[ℝ] ℝ} {φ ψ : ℝ[X]}
    (hpear : distDeriv (mulLeft φ u) = mulLeft ψ u) (p q : ℝ[X]) :
    u (bochnerOp φ ψ p * q) = -u (φ * p.derivative * q.derivative) := by
  have heval := DFunLike.congr_fun hpear (p.derivative * q)
  simp only [distDeriv_apply, mulLeft_apply, Polynomial.derivative_mul] at heval
  have hmul : φ * (p.derivative.derivative * q + p.derivative * q.derivative) =
      φ * p.derivative.derivative * q + φ * p.derivative * q.derivative := by ring
  rw [hmul, map_add] at heval
  rw [bochnerOp_def, add_mul, map_add]
  have hψ : ψ * (p.derivative * q) = ψ * p.derivative * q := by ring
  rw [hψ] at heval
  linarith

/-- **Formal self-adjointness of `bochnerOp`**: if `u` satisfies the distributional Pearson
equation `IsPearsonEquation u φ ψ`, then `u (bochnerOp φ ψ p * q) = u (p * bochnerOp φ ψ q)` for
all polynomials `p, q ∈ ℝ[X]`. -/
theorem momentFunctional_bochnerOp_mul_comm {u : ℝ[X] →ₗ[ℝ] ℝ} {φ ψ : ℝ[X]}
    (h : IsPearsonEquation u φ ψ) (p q : ℝ[X]) :
    u (bochnerOp φ ψ p * q) = u (p * bochnerOp φ ψ q) := by
  rw [apply_bochnerOp_mul_of_distDeriv_eq h.2.2.2 p q, mul_comm p,
    apply_bochnerOp_mul_of_distDeriv_eq h.2.2.2 q p]
  exact congrArg (fun r ↦ -u r) (by ring)

private def polyAntideriv (r : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ r.support, Polynomial.monomial (i + 1) (r.coeff i / ((i : ℝ) + 1))

private theorem derivative_polyAntideriv (r : ℝ[X]) : (polyAntideriv r).derivative = r := by
  rw [polyAntideriv, map_sum]
  conv_rhs => rw [r.as_sum_support]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.derivative_monomial]
  have hne : ((i : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, div_mul_cancel₀ _ hne]

private theorem natDegree_derivative_add_one_le {p : ℝ[X]} (hp : p.derivative ≠ 0) :
    p.derivative.natDegree + 1 ≤ p.natDegree :=
  Polynomial.natDegree_derivative_lt fun h0 ↦
    hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C])

private theorem bochnerOp_natDegree_le {φ ψ : ℝ[X]} (hφ : φ.natDegree ≤ 2) (hψ : ψ.natDegree ≤ 1)
    (p : ℝ[X]) : (bochnerOp φ ψ p).natDegree ≤ p.natDegree := by
  rw [bochnerOp_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · by_cases hpp : p.derivative.derivative = 0
    · simp [hpp]
    · have hp' : p.derivative ≠ 0 := fun h0 ↦ hpp (by simp [h0])
      have h1 := natDegree_derivative_add_one_le hpp
      have h2 := natDegree_derivative_add_one_le hp'
      exact (Polynomial.natDegree_mul_le).trans (by omega)
  · by_cases hp' : p.derivative = 0
    · simp [hp']
    · have h1 := natDegree_derivative_add_one_le hp'
      exact (Polynomial.natDegree_mul_le).trans (by omega)

private theorem eq_zero_of_degree_lt_of_forall_orthogonal {u : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]}
    (hP : Polynomial.IsOrthogonalFamily u P) {n : ℕ} {w : ℝ[X]} (hdeg : w.degree < n)
    (horth : ∀ j < n, u (P j * w) = 0) : w = 0 := by
  by_contra hw0
  have hk_lt : w.natDegree < n := (Polynomial.natDegree_lt_iff_degree_lt hw0).mpr hdeg
  let k := w.natDegree
  have hc_ne : w.leadingCoeff / (P k).leadingCoeff ≠ 0 :=
    div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hw0) (hP.leadingCoeff_ne_zero k)
  let r := w - C (w.leadingCoeff / (P k).leadingCoeff) * P k
  have hr_deg : r.degree < k := by
    have hdeg1 : (C (w.leadingCoeff / (P k).leadingCoeff) * P k).degree = k := by
      rw [Polynomial.degree_C_mul hc_ne, hP.degree_eq k]
    have hdeg_w : w.degree = k := Polynomial.degree_eq_natDegree hw0
    have hlead : w.leadingCoeff =
        (C (w.leadingCoeff / (P k).leadingCoeff) * P k).leadingCoeff := by
      symm
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        div_mul_cancel₀ _ (hP.leadingCoeff_ne_zero k)]
    have hlt := Polynomial.degree_sub_lt_left (hdeg_w.trans hdeg1.symm) hw0 hlead
    rwa [hdeg_w] at hlt
  have hPk_w : u (P k * w) = 0 := horth k hk_lt
  have hw_eq : w = C (w.leadingCoeff / (P k).leadingCoeff) * P k + r := by dsimp [r]; ring
  rw [hw_eq, mul_add, map_add, hP.apply_mul_eq_zero_of_degree_lt hr_deg, add_zero,
    show P k * (C (w.leadingCoeff / (P k).leadingCoeff) * P k) =
      (w.leadingCoeff / (P k).leadingCoeff) • (P k ^ 2) by
      rw [smul_eq_C_mul, sq]; ring,
    map_smul, smul_eq_mul] at hPk_w
  exact mul_ne_zero hc_ne (hP.apply_sq_ne_zero k) hPk_w

private theorem choleskyPoly_sub_X_pow_natDegree_le (μ : ℕ → ℝ) (m : ℕ) :
    (choleskyPoly μ (m + 1) - X ^ (m + 1)).natDegree ≤ m := by
  by_cases ht0 : choleskyPoly μ (m + 1) - X ^ (m + 1) = 0
  · simp [ht0]
  · have hdegP : (choleskyPoly μ (m + 1)).degree = (m + 1 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree (choleskyPoly_monic μ (m + 1)).ne_zero,
        choleskyPoly_natDegree]
    have hlead : (choleskyPoly μ (m + 1)).leadingCoeff = (X ^ (m + 1) : ℝ[X]).leadingCoeff := by
      rw [(choleskyPoly_monic μ (m + 1)).leadingCoeff,
        (Polynomial.monic_X_pow (m + 1)).leadingCoeff]
    have hlt := Polynomial.degree_sub_lt_left (hdegP.trans (Polynomial.degree_X_pow _).symm)
      (choleskyPoly_monic μ (m + 1)).ne_zero hlead
    rw [hdegP] at hlt
    exact Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt ht0).mpr hlt)

private theorem bochnerOp_quadratic_X_pow_succ (a b c d e : ℝ) (m : ℕ) :
    bochnerOp (C a * X ^ 2 + C b * X + C c) (C d * X + C e) (X ^ (m + 1)) =
      C (((m : ℝ) + 1) * ((m : ℝ) * a + d)) * X ^ (m + 1) +
        C (((m : ℝ) + 1) * ((m : ℝ) * b + e)) * X ^ m +
        C (((m : ℝ) + 1) * ((m : ℝ) * c)) * X ^ (m - 1) := by
  cases m with
  | zero => simp [bochnerOp_def]
  | succ k =>
    rw [bochnerOp_X_pow]
    have hsub : k + 1 + 1 - 2 = k := by omega
    have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
    have hsub0 : k + 1 - 1 = k := by omega
    rw [hsub, hsub1, hsub0]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, map_mul, map_add, map_one]
    ring

private theorem nondeg_of_isQuasiDefinite_of_distDeriv_eq {u : ℝ[X] →ₗ[ℝ] ℝ} {a b c d e : ℝ}
    (hu : Polynomial.IsQuasiDefinite u)
    (hφ0 : (C a * X ^ 2 + C b * X + C c : ℝ[X]) ≠ 0)
    (hpear : distDeriv (mulLeft (C a * X ^ 2 + C b * X + C c) u) =
      mulLeft (C d * X + C e) u) (m : ℕ) :
    (m : ℝ) * a + d ≠ 0 := by
  let φ : ℝ[X] := C a * X ^ 2 + C b * X + C c
  let ψ : ℝ[X] := C d * X + C e
  have hφdeg : φ.natDegree ≤ 2 := natDegree_quadratic_le_two a b c
  have hψdeg : ψ.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    simpa [pow_one] using Polynomial.natDegree_C_mul_X_pow_le d 1
  let μ : ℕ → ℝ := fun k ↦ u (X ^ k)
  have hu_eq : u = Polynomial.momentFunctional μ := Polynomial.eq_momentFunctional u
  have hQ : Polynomial.IsQuasiDefinite (Polynomial.momentFunctional μ) := hu_eq ▸ hu
  let P : ℕ → ℝ[X] := choleskyPoly μ
  have hP : Polynomial.IsOrthogonalFamily u P :=
    hu_eq.symm ▸ (isOrthogonalFamily_choleskyPoly μ hQ).1
  intro hmad
  have hdeg_lt : (bochnerOp φ ψ (P (m + 1))).degree < (m + 1 : ℕ) := by
    let t : ℝ[X] := P (m + 1) - X ^ (m + 1)
    have ht_deg : t.natDegree ≤ m := choleskyPoly_sub_X_pow_natDegree_le μ m
    have hPeq : P (m + 1) = X ^ (m + 1) + t := by dsimp [t]; ring
    rw [hPeq, bochnerOp_add]
    have h1 : (bochnerOp φ ψ (X ^ (m + 1))).natDegree ≤ m := by
      rw [bochnerOp_quadratic_X_pow_succ, hmad, mul_zero, C_0, zero_mul, zero_add]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_C_mul_X_pow_le _ m)
        ((Polynomial.natDegree_C_mul_X_pow_le _ (m - 1)).trans (Nat.sub_le m 1)))
    have h2 : (bochnerOp φ ψ t).natDegree ≤ m := (bochnerOp_natDegree_le hφdeg hψdeg t).trans ht_deg
    have hnat : (bochnerOp φ ψ (X ^ (m + 1)) + bochnerOp φ ψ t).natDegree ≤ m :=
      (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
    exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le hnat))
  have horth : ∀ j < m + 1, u (P j * bochnerOp φ ψ (P (m + 1))) = 0 := by
    intro j hj
    have hcomm : u (P j * bochnerOp φ ψ (P (m + 1))) = u (P (m + 1) * bochnerOp φ ψ (P j)) := by
      rw [mul_comm (P j), apply_bochnerOp_mul_of_distDeriv_eq hpear (P (m + 1)) (P j),
        mul_comm (P (m + 1)), apply_bochnerOp_mul_of_distDeriv_eq hpear (P j) (P (m + 1))]
      exact congrArg (fun r ↦ -u r) (by ring)
    rw [hcomm]
    have hdegj : (bochnerOp φ ψ (P j)).degree < (m + 1 : ℕ) := by
      have hnat : (bochnerOp φ ψ (P j)).natDegree ≤ j := by
        simpa [P, choleskyPoly_natDegree] using bochnerOp_natDegree_le hφdeg hψdeg (P j)
      exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (hnat.trans_lt hj))
    exact hP.apply_mul_eq_zero_of_degree_lt hdegj
  have hboch0 : bochnerOp φ ψ (P (m + 1)) = 0 :=
    eq_zero_of_degree_lt_of_forall_orthogonal hP hdeg_lt horth
  let s : ℝ[X] := (P (m + 1)).derivative
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff m) hs0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hc
    have hlead : (P (m + 1)).coeff (m + 1) = 1 := by
      simpa [P, Polynomial.leadingCoeff, choleskyPoly_natDegree] using
        (choleskyPoly_monic μ (m + 1)).leadingCoeff
    rw [hlead, one_mul] at hc
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    linarith
  have hφs_ne : φ * s ≠ 0 := mul_ne_zero hφ0 hs_ne
  have hann : ∀ r : ℝ[X], u ((φ * s) * r) = 0 := by
    intro r
    let q : ℝ[X] := polyAntideriv r
    have hq : q.derivative = r := derivative_polyAntideriv r
    have heval := DFunLike.congr_fun hpear (s * q)
    simp only [distDeriv_apply, mulLeft_apply, Polynomial.derivative_mul, hq] at heval
    have hsplit : φ * (s.derivative * q + s * r) = φ * s.derivative * q + (φ * s) * r := by ring
    rw [hsplit, map_add] at heval
    have hsum : u (φ * s.derivative * q) + u (ψ * (s * q)) = 0 := by
      rw [← map_add, show φ * s.derivative * q + ψ * (s * q) = bochnerOp φ ψ (P (m + 1)) * q by
        rw [bochnerOp_def]; dsimp [s]; ring, hboch0, zero_mul, map_zero]
    linarith
  have hg_deg : (φ * s).degree < ((φ * s).natDegree + 1 : ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  exact hφs_ne (eq_zero_of_degree_lt_of_forall_orthogonal hP hg_deg fun j _ ↦ by
    rw [mul_comm]; exact hann (P j))

/-- **Automatic nondegeneracy of classical Pearson equations**: if `u : ℝ[X] →ₗ[ℝ] ℝ` is
quasi-definite and satisfies `IsPearsonEquation u φ ψ`, then `(n / 2) • φ'' + ψ' ≠ 0` for all
`n : ℕ`. -/
theorem IsPearsonEquation.nondeg_of_isQuasiDefinite {u : ℝ[X] →ₗ[ℝ] ℝ} {φ ψ : ℝ[X]}
    (hu : Polynomial.IsQuasiDefinite u) (h : IsPearsonEquation u φ ψ) (n : ℕ) :
    ((n : ℝ) / 2) • φ.derivative.derivative + ψ.derivative ≠ 0 := by
  have hφeq : φ = C (φ.coeff 2) * X ^ 2 + C (φ.coeff 1) * X + C (φ.coeff 0) := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow' φ (Nat.lt_succ_of_le h.2.1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    simp only [pow_zero, mul_one, pow_one] at hsum
    linear_combination hsum
  obtain ⟨d, _, e, hψeq⟩ := Polynomial.natDegree_eq_one.mp h.2.2.1
  have hnd : (n : ℝ) * φ.coeff 2 + d ≠ 0 :=
    nondeg_of_isQuasiDefinite_of_distDeriv_eq hu (hφeq ▸ h.1) (hφeq ▸ hψeq ▸ h.2.2.2) n
  have hφ'' : φ.derivative.derivative = C (2 * φ.coeff 2) := by
    conv_lhs => rw [hφeq]
    exact derivative_derivative_quadratic (φ.coeff 2) (φ.coeff 1) (φ.coeff 0)
  have hψ' : ψ.derivative = C d := by
    rw [← hψeq]
    exact derivative_linear d e
  rw [hφ'', hψ', smul_eq_C_mul, ← C_mul, ← C_add]
  refine C_ne_zero.mpr ?_
  rwa [show (n : ℝ) / 2 * (2 * φ.coeff 2) + d = (n : ℝ) * φ.coeff 2 + d by ring]

/-- Scalar form of automatic nondegeneracy: if `u : ℝ[X] →ₗ[ℝ] ℝ` is quasi-definite and satisfies
`IsPearsonEquation u (C a * X ^ 2 + C b * X + C c) (C d * X + C e)`, then `n * a + d ≠ 0` for all
`n : ℕ`. -/
theorem IsPearsonEquation.scalar_nondeg_of_isQuasiDefinite {u : ℝ[X] →ₗ[ℝ] ℝ} {a b c d e : ℝ}
    (hu : Polynomial.IsQuasiDefinite u)
    (h : IsPearsonEquation u (C a * X ^ 2 + C b * X + C c) (C d * X + C e)) (n : ℕ) :
    (n : ℝ) * a + d ≠ 0 := by
  have hnd := h.nondeg_of_isQuasiDefinite hu n
  rw [derivative_derivative_quadratic, derivative_linear, smul_eq_C_mul, ← C_mul, ← C_add] at hnd
  have hne := C_ne_zero.mp hnd
  rwa [show (n : ℝ) / 2 * (2 * a) + d = (n : ℝ) * a + d by ring] at hne

/-- A real moment sequence `μ : ℕ → ℝ` is classical if and only if its associated moment functional
`Polynomial.momentFunctional μ` is a classical moment functional. -/
theorem isClassicalSeq_iff_isClassicalFunctional (μ : ℕ → ℝ) :
    IsClassicalSeq μ ↔ IsClassicalFunctional (Polynomial.momentFunctional μ) := by
  rw [isClassicalSeq_iff_isClassicalFunctional_and_nondeg, isClassicalFunctional_iff]
  constructor
  · rintro ⟨hQ, φ, ψ, hpear, _⟩
    exact ⟨hQ, φ, ψ, hpear⟩
  · rintro ⟨hQ, φ, ψ, hpear⟩
    exact ⟨hQ, φ, ψ, hpear, hpear.nondeg_of_isQuasiDefinite hQ⟩

/-! ### 3. Self-Adjointness of `D_n` with Respect to the Hankel Bilinear Form -/

private theorem distDeriv_eq_of_momentRecurrence {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hrec : ∀ n : ℕ, ((n : ℝ) * a + d) * μ (n + 1) + ((n : ℝ) * b + e) * μ n +
      (n : ℝ) * c * μ (n - 1) = 0) :
    distDeriv (mulLeft (C a * X ^ 2 + C b * X + C c) (Polynomial.momentFunctional μ)) =
      mulLeft (C d * X + C e) (Polynomial.momentFunctional μ) := by
  rw [Polynomial.linearMap_ext_X_pow]
  intro n
  simp only [distDeriv_apply, mulLeft_apply]
  have hmul : (C a * X ^ 2 + C b * X + C c) * (X ^ n).derivative + (C d * X + C e) * X ^ n =
      C ((n : ℝ) * a + d) * X ^ (n + 1) + C ((n : ℝ) * b + e) * X ^ n +
        C ((n : ℝ) * c) * X ^ (n - 1) := by
    cases n with
    | zero =>
      simp only [pow_zero, Polynomial.derivative_one, mul_zero, zero_add, mul_one,
        Nat.cast_zero, zero_mul, Nat.zero_sub, C_0]
      ring
    | succ k =>
      rw [Polynomial.derivative_X_pow_succ]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_mul]
      ring
  have hlin : Polynomial.momentFunctional μ ((C a * X ^ 2 + C b * X + C c) * (X ^ n).derivative) +
      Polynomial.momentFunctional μ ((C d * X + C e) * X ^ n) = 0 := by
    rw [← map_add, hmul, map_add, map_add]
    simp only [← smul_eq_C_mul, map_smul, Polynomial.momentFunctional_X_pow, smul_eq_mul]
    exact hrec n
  linarith

private theorem isPearsonEquation_of_satisfiesMomentRecurrence {μ : ℕ → ℝ} {a b c d e : ℝ}
    (h : SatisfiesMomentRecurrence μ a b c d e) :
    IsPearsonEquation (Polynomial.momentFunctional μ)
      (C a * X ^ 2 + C b * X + C c) (C d * X + C e) :=
  ⟨quadratic_ne_zero_of_abs_pos h.1, natDegree_quadratic_le_two a b c,
    Polynomial.natDegree_eq_one.mpr ⟨d, h.d_ne_zero, e, rfl⟩,
    distDeriv_eq_of_momentRecurrence h.2.2⟩

/-- **Self-adjointness of `matrixD` with respect to `hankelForm`**: if `μ` satisfies the
second-order moment recurrence with parameters `(a, b, c, d, e)`, then
`B_n(D_n u, v) = B_n(u, D_n v)` for all `u, v : Fin (n + 1) → ℝ`. -/
theorem hankelForm_matrixD_comm {μ : ℕ → ℝ} {a b c d e : ℝ}
    (h : SatisfiesMomentRecurrence μ a b c d e) (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    hankelForm μ n ((matrixD a b c d e n).mulVec u) v =
      hankelForm μ n u ((matrixD a b c d e n).mulVec v) := by
  have hpear := isPearsonEquation_of_satisfiesMomentRecurrence h
  rw [hankelForm_def, hankelForm_def, hankelMat_def, ← momentFunctional_vecToPoly_mul,
    ← momentFunctional_vecToPoly_mul, vecToPoly_matrixD_mulVec, vecToPoly_matrixD_mulVec]
  exact momentFunctional_bochnerOp_mul_comm hpear (vecToPoly u) (vecToPoly v)

/-- **Matrix self-adjointness relation**: if `μ` satisfies the second-order moment recurrence with
parameters `(a, b, c, d, e)`, then `D_nᵀ * G_n = G_n * D_n` for all `n : ℕ`. -/
theorem transpose_matrixD_mul_hankelMat {μ : ℕ → ℝ} {a b c d e : ℝ}
    (h : SatisfiesMomentRecurrence μ a b c d e) (n : ℕ) :
    (matrixD a b c d e n)ᵀ * hankelMat μ n = hankelMat μ n * matrixD a b c d e n := by
  ext i j
  let ei : Fin (n + 1) → ℝ := Pi.single i 1
  let ej : Fin (n + 1) → ℝ := Pi.single j 1
  have hcomm := hankelForm_matrixD_comm h n ei ej
  have hL : hankelForm μ n ((matrixD a b c d e n).mulVec ei) ej =
      ((matrixD a b c d e n)ᵀ * hankelMat μ n) i j := by
    rw [hankelForm_def, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
    simp [ei, ej, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hR : hankelForm μ n ei ((matrixD a b c d e n).mulVec ej) =
      (hankelMat μ n * matrixD a b c d e n) i j := by
    rw [hankelForm_def, Matrix.mulVec_mulVec]
    simp [ei, ej, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hL, ← hR, hcomm]

/-! ### 4. Eigenvector Characterization of Classical Sequences -/

/-- **Bochner differential equation for classical Cholesky orthogonal polynomials**: whenever
`det G_k ≠ 0` for all `k` and `μ` satisfies the moment recurrence with `(a, b, c, d, e)`, the
`n`-th monic Cholesky polynomial `choleskyPoly μ n` is an eigenfunction of `bochnerOp` with
eigenvalue `n * ((n - 1) * a + d)`. -/
theorem bochnerOp_choleskyPoly_of_isClassicalSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ k : ℕ, (hankelMat μ k).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (n : ℕ) :
    bochnerOp (C a * X ^ 2 + C b * X + C c) (C d * X + C e) (choleskyPoly μ n) =
      ((n : ℝ) * (((n : ℝ) - 1) * a + d)) • choleskyPoly μ n := by
  let φ : ℝ[X] := C a * X ^ 2 + C b * X + C c
  let ψ : ℝ[X] := C d * X + C e
  let lam : ℝ := (n : ℝ) * (((n : ℝ) - 1) * a + d)
  have hpear := isPearsonEquation_of_satisfiesMomentRecurrence hrec
  have hQ : Polynomial.IsQuasiDefinite (Polynomial.momentFunctional μ) :=
    (isQuasiDefinite_momentFunctional_iff μ).mpr hdet
  have hP : Polynomial.IsOrthogonalFamily (Polynomial.momentFunctional μ) (choleskyPoly μ) :=
    (isOrthogonalFamily_choleskyPoly μ hQ).1
  cases n with
  | zero =>
    simp [bochnerOp_def]
  | succ m =>
    apply sub_eq_zero.mp
    have hdeg_lt : (bochnerOp φ ψ (choleskyPoly μ (m + 1)) -
        lam • choleskyPoly μ (m + 1)).degree < (m + 1 : ℕ) := by
      let t : ℝ[X] := choleskyPoly μ (m + 1) - X ^ (m + 1)
      have ht_deg : t.natDegree ≤ m := choleskyPoly_sub_X_pow_natDegree_le μ m
      have hPeq : choleskyPoly μ (m + 1) = X ^ (m + 1) + t := by dsimp [t]; ring
      have hlam_eq : lam = ((m : ℝ) + 1) * ((m : ℝ) * a + d) := by
        dsimp [lam]; push_cast; ring
      have hsub_eq : bochnerOp φ ψ (choleskyPoly μ (m + 1)) - lam • choleskyPoly μ (m + 1) =
          (C (((m : ℝ) + 1) * ((m : ℝ) * b + e)) * X ^ m +
            C (((m : ℝ) + 1) * ((m : ℝ) * c)) * X ^ (m - 1)) +
            (bochnerOp φ ψ t - lam • t) := by
        rw [hPeq, bochnerOp_add, bochnerOp_quadratic_X_pow_succ, smul_add, smul_eq_C_mul,
          hlam_eq]
        ring
      rw [hsub_eq]
      have h1 : (C (((m : ℝ) + 1) * ((m : ℝ) * b + e)) * X ^ m +
          C (((m : ℝ) + 1) * ((m : ℝ) * c)) * X ^ (m - 1)).natDegree ≤ m :=
        (Polynomial.natDegree_add_le _ _).trans (max_le
          (Polynomial.natDegree_C_mul_X_pow_le _ m)
          ((Polynomial.natDegree_C_mul_X_pow_le _ (m - 1)).trans (Nat.sub_le m 1)))
      have h2 : (bochnerOp φ ψ t - lam • t).natDegree ≤ m :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le
          ((bochnerOp_natDegree_le hpear.2.1 hpear.2.2.1.le t).trans ht_deg)
          ((Polynomial.natDegree_smul_le lam t).trans ht_deg))
      have hnat : ((C (((m : ℝ) + 1) * ((m : ℝ) * b + e)) * X ^ m +
          C (((m : ℝ) + 1) * ((m : ℝ) * c)) * X ^ (m - 1)) +
          (bochnerOp φ ψ t - lam • t)).natDegree ≤ m :=
        (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
      exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le hnat))
    refine eq_zero_of_degree_lt_of_forall_orthogonal hP hdeg_lt fun j hj ↦ ?_
    rw [mul_sub, map_sub, mul_smul_comm, map_smul, hP.apply_mul_eq_zero hj.ne, smul_zero, sub_zero,
      ← momentFunctional_bochnerOp_mul_comm hpear (choleskyPoly μ j) (choleskyPoly μ (m + 1)),
      mul_comm]
    have hdegj : (bochnerOp φ ψ (choleskyPoly μ j)).degree < (m + 1 : ℕ) := by
      have hnat : (bochnerOp φ ψ (choleskyPoly μ j)).natDegree ≤ j := by
        simpa [choleskyPoly_natDegree] using
          bochnerOp_natDegree_le hpear.2.1 hpear.2.2.1.le (choleskyPoly μ j)
      exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (hnat.trans_lt hj))
    exact hP.apply_mul_eq_zero_of_degree_lt hdegj

/-- **Forward direction of the eigenvector characterization**: if `det G_k ≠ 0` for all `k` and
`μ` satisfies the second-order moment recurrence with `(a, b, c, d, e)`, then every column
`sCol μ n j` of `(choleskyS μ n)ᵀ` is an eigenvector of `matrixD a b c d e n` with eigenvalue
`j * ((j - 1) * a + d)`. -/
theorem matrixD_mulVec_sCol_of_isClassicalSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ k : ℕ, (hankelMat μ k).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (n : ℕ) (j : Fin (n + 1)) :
    (matrixD a b c d e n).mulVec (sCol μ n j) =
      ((j : ℝ) * (((j : ℝ) - 1) * a + d)) • sCol μ n j := by
  apply vecToPoly_injective n
  rw [vecToPoly_matrixD_mulVec, vecToPoly_sCol, vecToPoly_smul, vecToPoly_sCol,
    bochnerOp_choleskyPoly_of_isClassicalSeq hdet hrec j, smul_eq_C_mul]

private theorem mul_mul_transpose_apply {m : ℕ} (S A : Matrix (Fin m) (Fin m) ℝ) (j k : Fin m) :
    (S * A * Sᵀ) j k = dotProduct (S j) (A.mulVec (S k)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Converse recovery of the moment recurrence**: if every Hankel matrix `hankelMat μ n` has
nonzero determinant, `|a| + |b| + |c| > 0`, and every column `sCol μ n j` of `(choleskyS μ n)ᵀ`
is an eigenvector of `matrixD a b c d e n` with eigenvalue `j * ((j - 1) * a + d)`, then `μ`
satisfies `SatisfiesMomentRecurrence μ a b c d e` (including automatic nondegeneracy
`∀ n, n * a + d ≠ 0`). -/
theorem satisfiesMomentRecurrence_of_matrixD_mulVec_sCol {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0) (hpos : |a| + |b| + |c| > 0)
    (heig : ∀ (n : ℕ) (j : Fin (n + 1)),
      (matrixD a b c d e n).mulVec (sCol μ n j) =
        ((j : ℝ) * (((j : ℝ) - 1) * a + d)) • sCol μ n j) :
    SatisfiesMomentRecurrence μ a b c d e := by
  have hsymm : ∀ n : ℕ,
      (matrixD a b c d e n)ᵀ * hankelMat μ n = hankelMat μ n * matrixD a b c d e n := by
    intro n
    let D := matrixD a b c d e n
    let G := hankelMat μ n
    let S := choleskyS μ n
    have hC : IsCholeskyFactorization G S (fun i : Fin (n + 1) ↦ choleskyDiag μ i) := by
      simpa [G, hankelMat_def] using
        isCholeskyFactorization_choleskyS μ n (fun k _ ↦ by
          simpa [hankelMat_def] using hdet k)
    have hconj : S * (Dᵀ * G) * Sᵀ = S * (G * D) * Sᵀ := by
      ext j k
      have hL : (S * (Dᵀ * G) * Sᵀ) j k =
          dotProduct (D.mulVec (sCol μ n j)) (G.mulVec (sCol μ n k)) := by
        rw [mul_mul_transpose_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, sCol_eq_row, sCol_eq_row]
      have hR : (S * (G * D) * Sᵀ) j k =
          dotProduct (sCol μ n j) (G.mulVec (D.mulVec (sCol μ n k))) := by
        rw [mul_mul_transpose_apply, ← Matrix.mulVec_mulVec, sCol_eq_row, sCol_eq_row]
      rw [hL, hR, heig n j, heig n k, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, sCol_eq_row, sCol_eq_row, hC.columns_orthogonal.2 j k]
      by_cases hjk : j = k
      · subst hjk; rfl
      · simp [hjk]
    have hinvL : S⁻¹ * S = 1 := hC.isUnitLowerTriangular.inv_mul
    have hinvR : Sᵀ * (S⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hC.isUnitLowerTriangular.inv_mul, Matrix.transpose_one]
    calc
      Dᵀ * G = (S⁻¹ * S) * (Dᵀ * G) * (Sᵀ * (S⁻¹)ᵀ) := by
        rw [hinvL, hinvR, Matrix.one_mul, Matrix.mul_one]
      _ = S⁻¹ * (S * (Dᵀ * G) * Sᵀ) * (S⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * (G * D) * Sᵀ) * (S⁻¹)ᵀ := by rw [hconj]
      _ = (S⁻¹ * S) * (G * D) * (Sᵀ * (S⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = G * D := by rw [hinvL, hinvR, Matrix.one_mul, Matrix.mul_one]
  have hrec : ∀ k : ℕ, ((k : ℝ) * a + d) * μ (k + 1) + ((k : ℝ) * b + e) * μ k +
      (k : ℝ) * c * μ (k - 1) = 0 := by
    intro k
    have hcol := congrFun (congrFun (hsymm (k + 1)) (Fin.last (k + 1))) 0
    have hR0 : (hankelMat μ (k + 1) * matrixD a b c d e (k + 1)) (Fin.last (k + 1)) 0 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hd0 : matrixD a b c d e (k + 1) i 0 = 0 := by rw [matrixD_apply]; simp
      rw [hd0, mul_zero]
    rw [hR0] at hcol
    have hL0 : ((matrixD a b c d e (k + 1))ᵀ * hankelMat μ (k + 1)) (Fin.last (k + 1)) 0 =
        ((k + 1 : ℕ) : ℝ) * (((k : ℝ) * a + d) * μ (k + 1) + ((k : ℝ) * b + e) * μ k +
          (k : ℝ) * c * μ (k - 1)) := by
      have hmul : ((matrixD a b c d e (k + 1))ᵀ * hankelMat μ (k + 1)) (Fin.last (k + 1)) 0 =
          ((matrixN (k + 1))ᵀ.mulVec
            ((matrixR a b c d e (k + 1)).mulVec (momentVec μ (k + 1)))) (Fin.last (k + 1)) := by
        rw [matrixD_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, momentVec_apply, hankelMat_apply,
          Fin.val_zero, add_zero]
      rw [hmul, Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.last k)]
      · simp only [Matrix.transpose_apply, matrixN_apply, Fin.val_last, ite_true,
          matrixR_mulVec_momentVec_apply]
      · intro i _ hne
        have hval : k + 1 ≠ (i : ℕ) + 1 := fun h ↦ hne (Fin.ext (show (i : ℕ) = k by omega))
        simp only [Matrix.transpose_apply, matrixN_apply, Fin.val_last, ite_eq_right hval, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hL0] at hcol
    have hk1 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hcol).resolve_left hk1
  have hQ : Polynomial.IsQuasiDefinite (Polynomial.momentFunctional μ) :=
    (isQuasiDefinite_momentFunctional_iff μ).mpr hdet
  have hnd : ∀ n : ℕ, (n : ℝ) * a + d ≠ 0 :=
    nondeg_of_isQuasiDefinite_of_distDeriv_eq hQ (quadratic_ne_zero_of_abs_pos hpos)
      (distDeriv_eq_of_momentRecurrence hrec)
  exact ⟨hpos, hnd, hrec⟩

/-- **Converse direction of the eigenvector characterization**: without pre-assuming
`∀ n, n * a + d ≠ 0`, quasi-definiteness (`∀ n, (hankelMat μ n).det ≠ 0`), `|a| + |b| + |c| > 0`,
and the Bochner eigenvector equations for all `sCol μ n j` imply both `∀ n, n * a + d ≠ 0` and
`IsClassicalSeq μ`. -/
theorem isClassicalSeq_of_matrixD_mulVec_sCol {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0) (hpos : |a| + |b| + |c| > 0)
    (heig : ∀ (n : ℕ) (j : Fin (n + 1)),
      (matrixD a b c d e n).mulVec (sCol μ n j) =
        ((j : ℝ) * (((j : ℝ) - 1) * a + d)) • sCol μ n j) :
    (∀ n : ℕ, (n : ℝ) * a + d ≠ 0) ∧ IsClassicalSeq μ := by
  have hrec := satisfiesMomentRecurrence_of_matrixD_mulVec_sCol hdet hpos heig
  have hμ0 : μ 0 ≠ 0 := by
    have h0 := hdet 0
    simpa [Matrix.det_unique] using h0
  exact ⟨hrec.2.1, ⟨⟨hμ0, a, b, c, d, e, hrec⟩, hdet⟩⟩

/-- **Bochner-type eigenvector characterization of classical sequences**: assuming every Hankel
matrix `hankelMat μ n` has nonzero determinant, `μ` is classical if and only if there exist real
parameters `a, b, c, d, e` with `|a| + |b| + |c| > 0` and `∀ n, n * a + d ≠ 0` such that the
columns `sCol μ n j` of `(choleskyS μ n)ᵀ` are eigenvectors of `matrixD a b c d e n` with
eigenvalues `j * ((j - 1) * a + d)`. -/
theorem isClassicalSeq_iff_matrixD_eigenvectors {μ : ℕ → ℝ}
    (hdet : ∀ n : ℕ, (hankelMat μ n).det ≠ 0) :
    IsClassicalSeq μ ↔
      ∃ a b c d e : ℝ, |a| + |b| + |c| > 0 ∧ (∀ n : ℕ, (n : ℝ) * a + d ≠ 0) ∧
        ∀ (n : ℕ) (j : Fin (n + 1)),
          (matrixD a b c d e n).mulVec (sCol μ n j) =
            ((j : ℝ) * (((j : ℝ) - 1) * a + d)) • sCol μ n j := by
  constructor
  · intro hcls
    rcases hcls.1.2 with ⟨a, b, c, d, e, hrec⟩
    exact ⟨a, b, c, d, e, hrec.1, hrec.2.1,
      matrixD_mulVec_sCol_of_isClassicalSeq hdet hrec⟩
  · rintro ⟨a, b, c, d, e, hpos, _, heig⟩
    exact (isClassicalSeq_of_matrixD_mulVec_sCol hdet hpos heig).2

/-- Concrete intended-domain non-vacuity witness: the Cholesky columns `sCol chebyshevUSeq n j`
of the Chebyshev `U` sequence are eigenvectors of `matrixD (-1) 0 1 (-3) 0 n` with eigenvalues
`-j * (j + 2)`. -/
theorem matrixD_mulVec_sCol_chebyshevUSeq (n : ℕ) (j : Fin (n + 1)) :
    (matrixD (-1) 0 1 (-3) 0 n).mulVec (sCol chebyshevUSeq n j) =
      -((j : ℝ) * ((j : ℝ) + 2)) • sCol chebyshevUSeq n j := by
  rw [matrixD_mulVec_sCol_of_isClassicalSeq isClassicalSeq_chebyshevUSeq.2
    satisfiesMomentRecurrence_chebyshevUSeq n j]
  congr 1
  ring

end OrthogonalPolynomial

end Papers.arxiv_2302_12035

end
