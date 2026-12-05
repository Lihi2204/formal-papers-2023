module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misael E. Marriaga, Guillermo Vera de Salas, Marta Latorre, Rubén Muñoz Alcázar, "On classical
orthogonal polynomials and the Cholesky factorization of a class of Hankel matrices",
arXiv:2302.12035 (v1), https://arxiv.org/abs/2302.12035. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_12035.Hahn

/-!
# Rodrigues-Type Matrix Characterization and Distributional Rodrigues Formula

This module formalizes the Rodrigues-type matrix characterization of classical moment sequences and
the distributional polynomial Rodrigues formula for classical moment functionals and their monic
orthogonal polynomial sequences (MOPS).

## Main declarations

* `OrthogonalPolynomial.iterMatrixNTransposeMul`, `OrthogonalPolynomial.iterMatrixNMul`,
  `OrthogonalPolynomial.dotProduct_iterMatrixNTransposeMul`,
  `OrthogonalPolynomial.vecToPoly_iterMatrixNMul`,
  `OrthogonalPolynomial.iterMatrixNTransposeMul_single_zero`:
  iterated differentiation operators `N_{n+k}ᵀ ⋯ N_{n+1}ᵀ` and `N_{n+1} ⋯ N_{n+k}`, their
  dot-product adjointness, polynomial differentiation correspondence, and action on `e_0`.
* `OrthogonalPolynomial.matrixN_mul_iterCholeskySShift_transpose`,
  `OrthogonalPolynomial.iterCholeskySShift_mul_matrixN_transpose`,
  `OrthogonalPolynomial.iterCholeskySShift_mulVec_iterMatrixNTransposeMul`:
  intertwining identities between the differentiation matrix `N_{n+1}` and the iterated shifted
  Cholesky factors `S_{n,k}`.
* `OrthogonalPolynomial.rodrigues_matrix_of_isClassicalSeq`,
  `OrthogonalPolynomial.satisfiesMomentRecurrence_of_rodrigues_matrix`,
  `OrthogonalPolynomial.isClassicalSeq_of_rodrigues_matrix`,
  `OrthogonalPolynomial.isClassicalSeq_iff_rodrigues_matrix`:
  matrix Rodrigues characterization of classical moment sequences with explicit constants
  `ϖ_k = k! * h_0^{(k)} / h_k`.
* `OrthogonalPolynomial.distDeriv_iterate_mulLeft_pow_of_momentRecurrence`,
  `OrthogonalPolynomial.distDeriv_iterate_mulLeft_pow_of_isClassicalFunctional`,
  `OrthogonalPolynomial.isClassicalFunctional_iff_rodrigues_poly`:
  distributional Rodrigues formula `D^[n] (φ^n u) = k_n • P_n u` and its equivalence with
  classicality for quasi-definite moment functionals.
* `OrthogonalPolynomial.rodrigues_matrix_chebyshevUSeq`,
  `OrthogonalPolynomial.rodrigues_poly_chebyshevUSeq`,
  `OrthogonalPolynomial.distDeriv_chebyshevUSeq_one_ne_pos_three`:
  intended-domain non-vacuity witnesses on `chebyshevUSeq` and explicit sign verification at
  `k = 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.12035v1`):
* Section 2, `\label{th:classical-char}` item 6 (lines 193–196):
  `distDeriv_iterate_mulLeft_pow_of_isClassicalFunctional`,
  `isClassicalFunctional_iff_rodrigues_poly`.
* Section 5, Subsection *Rodrigues-type formula*,
  `\label{eq:e}` (lines 1732–1812): `iterMatrixNTransposeMul`, `iterMatrixNMul`,
  `dotProduct_iterMatrixNTransposeMul`, `vecToPoly_iterMatrixNMul`,
  `matrixN_mul_iterCholeskySShift_transpose`, `rodrigues_matrix_of_isClassicalSeq`,
  `satisfiesMomentRecurrence_of_rodrigues_matrix`, `isClassicalSeq_of_rodrigues_matrix`,
  `isClassicalSeq_iff_rodrigues_matrix`,
  `distDeriv_iterate_mulLeft_pow_of_momentRecurrence`.

## Formalization Notes

* In the remark after `\label{th:rodrigues}` (lines 1808–1812 of `arXiv:2302.12035v1`),
  rewriting `\label{eq:rodrigues}` in distributional form omits the sign factor `(-1)^k` arising
  from `⟨D^k v, p⟩ = (-1)^k ⟨v, p^{(k)}⟩`: the exact identity is
  `D^k (φ^k u) = ((-1)^k * ϖ_k) • P_k u` (`distDeriv_iterate_mulLeft_pow_of_momentRecurrence`).
  In particular, for `chebyshevUSeq` at `k = 1`, `ϖ_1 = 3`, whereas
  `D (φ u) = (-3) • P_1 u ≠ 3 • P_1 u` (`distDeriv_chebyshevUSeq_one_ne_pos_three`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_12035

open PaperLib Polynomial
open scoped Matrix

namespace OrthogonalPolynomial

/-! ### Private Helpers -/

private theorem vecToPoly_single {n : ℕ} (i : Fin (n + 1)) :
    vecToPoly (Pi.single i (1 : ℝ)) = X ^ (i : ℕ) := by
  rw [vecToPoly_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ i)).elim

private theorem matrixN_mulVec_apply {n : ℕ} (v : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    (matrixN (n + 1)).mulVec v i = ((i : ℝ) + 1) * v i.succ := by
  simp only [Matrix.mulVec, dotProduct, matrixN_apply]
  rw [Finset.sum_eq_single i.succ]
  · simp
  · intro k _ hne
    simp [show (k : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hne (Fin.ext (by simpa using h))]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem matrixN_transpose_mulVec_single (n : ℕ) (j : Fin (n + 1)) :
    (matrixN (n + 1))ᵀ.mulVec (Pi.single j (1 : ℝ)) =
      ((j : ℝ) + 1) • Pi.single j.succ (1 : ℝ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, mul_one, matrixN_apply]
    by_cases hi : i = j.succ
    · subst hi
      simp [Fin.val_succ]
    · have hne : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hi (Fin.ext (by simpa using h))
      simp [hi, hne]
  · intro k _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro h
    exact (h (Finset.mem_univ j)).elim

private theorem iterSColShift_col_zero (μ : ℕ → ℝ) (k n : ℕ) :
    iterSColShift μ k n 0 = Pi.single 0 1 := by
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [Pi.single_eq_of_ne hi]
    exact iterSColShift_apply_of_lt μ k n (Fin.pos_of_ne_zero hi)

private theorem choleskyDiag_ne_zero_of_det {μ : ℕ → ℝ}
    (hdet : ∀ m : ℕ, (hankelMat μ m).det ≠ 0) (k : ℕ) : choleskyDiag μ k ≠ 0 := by
  cases k with
  | zero =>
    have h0 := hdet 0
    simpa [choleskyDiag_zero, Matrix.det_unique] using h0
  | succ m =>
    rw [choleskyDiag_succ]
    exact div_ne_zero (by simpa [hankelMat_def] using hdet (m + 1))
      (by simpa [hankelMat_def] using hdet m)

private theorem choleskyPoly_one_eq_X_add_sCol (μ : ℕ → ℝ) :
    choleskyPoly μ 1 = X + C (sCol μ 1 1 0) := by
  rw [choleskyPoly_def, vecToPoly_def, Fin.sum_univ_two]
  have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
  rw [h1, sCol_apply_diag μ 1 1]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, C_1, pow_one, one_mul, add_comm]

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

private theorem abs_pos_of_quadratic_ne_zero {a b c : ℝ}
    (hφ : (C a * X ^ 2 + C b * X + C c : ℝ[X]) ≠ 0) : |a| + |b| + |c| > 0 := by
  by_contra hle
  push Not at hle
  have ha : a = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  have hb : b = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  have hc : c = 0 := abs_eq_zero.mp (by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c])
  subst ha; subst hb; subst hc
  exact hφ (by simp)

private theorem natDegree_quadratic_le_two (a b c : ℝ) :
    (C a * X ^ 2 + C b * X + C c : ℝ[X]).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_C_mul_X_pow_le a 2)
    ((by simpa [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1 :
      (C b * X : ℝ[X]).natDegree ≤ 1).trans (by omega)))

private theorem eq_quadratic_of_natDegree_le_two {φ : ℝ[X]} (hdeg : φ.natDegree ≤ 2) :
    φ = C (φ.coeff 2) * X ^ 2 + C (φ.coeff 1) * X + C (φ.coeff 0) := by
  have h := Polynomial.as_sum_range_C_mul_X_pow' φ (Nat.lt_succ_of_le hdeg)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, mul_one, pow_one] at h
  linear_combination h

private theorem pearson_X_pow_poly (a b c d e : ℝ) (n : ℕ) :
    (C a * X ^ 2 + C b * X + C c) * (X ^ n).derivative + (C d * X + C e) * X ^ n =
      C ((n : ℝ) * a + d) * X ^ (n + 1) + C ((n : ℝ) * b + e) * X ^ n +
        C ((n : ℝ) * c) * X ^ (n - 1) := by
  cases n with
  | zero =>
    simp only [pow_zero, Polynomial.derivative_one, mul_zero, zero_add, mul_one, Nat.cast_zero,
      zero_mul, Nat.zero_sub, C_0]
    ring
  | succ k =>
    rw [Polynomial.derivative_X_pow_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_mul]
    ring

private theorem momentRecurrence_of_distDeriv_eq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hpear : distDeriv (mulLeft (C a * X ^ 2 + C b * X + C c) (Polynomial.momentFunctional μ)) =
      mulLeft (C d * X + C e) (Polynomial.momentFunctional μ)) (n : ℕ) :
    ((n : ℝ) * a + d) * μ (n + 1) + ((n : ℝ) * b + e) * μ n + (n : ℝ) * c * μ (n - 1) = 0 := by
  have heval := DFunLike.congr_fun hpear (X ^ n)
  simp only [distDeriv_apply, mulLeft_apply] at heval
  have hlin : Polynomial.momentFunctional μ ((C a * X ^ 2 + C b * X + C c) * (X ^ n).derivative) +
      Polynomial.momentFunctional μ ((C d * X + C e) * X ^ n) = 0 := by linarith
  rw [← map_add, pearson_X_pow_poly, map_add, map_add] at hlin
  simpa only [← smul_eq_C_mul, map_smul, Polynomial.momentFunctional_X_pow, smul_eq_mul] using hlin

/-! ### 1. Iterated Differentiation Matrix Operators `N_{n+k}ᵀ ⋯ N_{n+1}ᵀ` -/

/-- The iterated transpose differentiation operator `N_{n+k}ᵀ ⋯ N_{n+1}ᵀ` mapping `ℝ^{n+1}` into
`ℝ^{n+k+1}`, defined recursively by `0, v ↦ v` and
`k + 1, v ↦ (matrixN (n + k + 1))ᵀ *ᵥ iterMatrixNTransposeMul n k v`. -/
def iterMatrixNTransposeMul (n : ℕ) : (k : ℕ) → (Fin (n + 1) → ℝ) → (Fin (n + k + 1) → ℝ)
  | 0, v => v
  | k + 1, v => (matrixN (n + k + 1))ᵀ.mulVec (iterMatrixNTransposeMul n k v)

theorem iterMatrixNTransposeMul_def (n k : ℕ) (v : Fin (n + 1) → ℝ) :
    iterMatrixNTransposeMul n k v =
      (match k with
        | 0 => v
        | m + 1 => (matrixN (n + m + 1))ᵀ.mulVec (iterMatrixNTransposeMul n m v)) := by
  cases k <;> rfl

@[simp, grind =]
theorem iterMatrixNTransposeMul_zero (n : ℕ) (v : Fin (n + 1) → ℝ) :
    iterMatrixNTransposeMul n 0 v = v := rfl

@[simp, grind =]
theorem iterMatrixNTransposeMul_succ (n k : ℕ) (v : Fin (n + 1) → ℝ) :
    iterMatrixNTransposeMul n (k + 1) v =
      (matrixN (n + k + 1))ᵀ.mulVec (iterMatrixNTransposeMul n k v) := rfl

/-- One step of `iterMatrixNTransposeMul` equals left multiplication by `(matrixN (n + 1))ᵀ`. -/
theorem iterMatrixNTransposeMul_one (n : ℕ) (v : Fin (n + 1) → ℝ) :
    iterMatrixNTransposeMul n 1 v = (matrixN (n + 1))ᵀ.mulVec v := rfl

@[simp, grind =]
theorem iterMatrixNTransposeMul_smul (n k : ℕ) (c : ℝ) (v : Fin (n + 1) → ℝ) :
    iterMatrixNTransposeMul n k (c • v) = c • iterMatrixNTransposeMul n k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterMatrixNTransposeMul_succ, ih, Matrix.mulVec_smul, iterMatrixNTransposeMul_succ]

/-- Action of `N_{n+k}ᵀ ⋯ N_{n+1}ᵀ` on the first canonical basis vector `e_0`:
`iterMatrixNTransposeMul n k (Pi.single 0 1) = k! • Pi.single ⟨k, _⟩ 1`. -/
theorem iterMatrixNTransposeMul_single_zero (n k : ℕ) :
    iterMatrixNTransposeMul n k (Pi.single 0 (1 : ℝ)) =
      (k.factorial : ℝ) • Pi.single ⟨k, by omega⟩ (1 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterMatrixNTransposeMul_succ, ih, Matrix.mulVec_smul, matrixN_transpose_mulVec_single,
      smul_smul, Nat.factorial_succ]
    have hsucc : (⟨k, by omega⟩ : Fin (n + k + 1)).succ = ⟨k + 1, by omega⟩ := rfl
    rw [hsucc]; congr 1; push_cast; ring

/-- The iterated differentiation operator `N_{n+1} ⋯ N_{n+k}` mapping `ℝ^{n+k+1}` into `ℝ^{n+1}`,
adjoint to `iterMatrixNTransposeMul`. -/
def iterMatrixNMul (n : ℕ) : (k : ℕ) → (Fin (n + k + 1) → ℝ) → (Fin (n + 1) → ℝ)
  | 0, u => u
  | k + 1, u => iterMatrixNMul n k ((matrixN (n + k + 1)).mulVec u)

theorem iterMatrixNMul_def (n k : ℕ) (u : Fin (n + k + 1) → ℝ) :
    iterMatrixNMul n k u =
      (match k, u with
        | 0, u => u
        | m + 1, u => iterMatrixNMul n m ((matrixN (n + m + 1)).mulVec u)) := by
  cases k <;> rfl

@[simp, grind =]
theorem iterMatrixNMul_zero (n : ℕ) (u : Fin (n + 1) → ℝ) :
    iterMatrixNMul n 0 u = u := rfl

@[simp, grind =]
theorem iterMatrixNMul_succ (n k : ℕ) (u : Fin (n + k + 2) → ℝ) :
    iterMatrixNMul n (k + 1) u = iterMatrixNMul n k ((matrixN (n + k + 1)).mulVec u) := rfl

/-- One step of `iterMatrixNMul` equals left multiplication by `matrixN (n + 1)`. -/
theorem iterMatrixNMul_one (n : ℕ) (u : Fin (n + 2) → ℝ) :
    iterMatrixNMul n 1 u = (matrixN (n + 1)).mulVec u := rfl

/-- Adjointness of `iterMatrixNTransposeMul` and `iterMatrixNMul` under the standard dot product:
`u ⬝ᵥ iterMatrixNTransposeMul n k v = iterMatrixNMul n k u ⬝ᵥ v`. -/
theorem dotProduct_iterMatrixNTransposeMul (n k : ℕ)
    (u : Fin (n + k + 1) → ℝ) (v : Fin (n + 1) → ℝ) :
    u ⬝ᵥ iterMatrixNTransposeMul n k v = iterMatrixNMul n k u ⬝ᵥ v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterMatrixNTransposeMul_succ, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ih ((matrixN (n + k + 1)).mulVec u), iterMatrixNMul_succ]

/-- Under `vecToPoly`, `iterMatrixNMul n k` corresponds to `k`-fold polynomial differentiation. -/
@[simp, grind =]
theorem vecToPoly_iterMatrixNMul (n k : ℕ) (u : Fin (n + k + 1) → ℝ) :
    vecToPoly (iterMatrixNMul n k u) = Polynomial.derivative^[k] (vecToPoly u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterMatrixNMul_succ, ih, vecToPoly_matrixN_mulVec, Function.iterate_succ_apply]

/-! ### 2. Intertwining Identities and the Matrix Rodrigues Characterization -/

/-- Intertwining identity between `N_{n+1}` and the transposed iterated shifted Cholesky factors:
`matrixN (n + 1) * (iterCholeskySShift μ k (n + 1))ᵀ =
  (iterCholeskySShift μ (k + 1) n)ᵀ * matrixN (n + 1)`. -/
theorem matrixN_mul_iterCholeskySShift_transpose (μ : ℕ → ℝ) (k n : ℕ) :
    matrixN (n + 1) * (iterCholeskySShift μ k (n + 1))ᵀ =
      (iterCholeskySShift μ (k + 1) n)ᵀ * matrixN (n + 1) := by
  ext i j
  have hL : (matrixN (n + 1) * (iterCholeskySShift μ k (n + 1))ᵀ) i j =
      ((i : ℝ) + 1) * iterSColShift μ k (n + 1) j i.succ := by
    have hmul : (matrixN (n + 1) * (iterCholeskySShift μ k (n + 1))ᵀ) i j =
        (matrixN (n + 1)).mulVec (iterSColShift μ k (n + 1) j) i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, iterCholeskySShift_apply, Matrix.mulVec,
        dotProduct]
    rw [hmul, matrixN_mulVec_apply]
  rw [hL]
  refine Fin.cases ?_ (fun j' ↦ ?_) j
  · have hR : ((iterCholeskySShift μ (k + 1) n)ᵀ * matrixN (n + 1)) i 0 = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun m _ ↦ by
        have hN : matrixN (n + 1) m 0 = 0 := by simp [matrixN_apply]
        rw [hN, mul_zero]
    rw [hR, iterSColShift_apply_of_lt μ k (n + 1) (Fin.succ_pos i), mul_zero]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, iterCholeskySShift_apply, matrixN_apply,
      Fin.val_succ]
    rw [Finset.sum_eq_single j']
    · simp only [ite_true, iterSColShift_succ, Pi.smul_apply, smul_eq_mul, matrixN_mulVec_apply]
      have hj' : ((j' : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
    · intro m _ hne
      have hm : (j' : ℕ) + 1 ≠ (m : ℕ) + 1 := fun h ↦ hne (Fin.ext (Nat.succ.inj h).symm)
      rw [ite_eq_right hm, mul_zero]
    · intro h
      exact (h (Finset.mem_univ j')).elim

/-- Transposed intertwining identity:
`iterCholeskySShift μ k (n + 1) * (matrixN (n + 1))ᵀ =
  (matrixN (n + 1))ᵀ * iterCholeskySShift μ (k + 1) n`. -/
theorem iterCholeskySShift_mul_matrixN_transpose (μ : ℕ → ℝ) (k n : ℕ) :
    iterCholeskySShift μ k (n + 1) * (matrixN (n + 1))ᵀ =
      (matrixN (n + 1))ᵀ * iterCholeskySShift μ (k + 1) n := by
  have h := congrArg Matrix.transpose (matrixN_mul_iterCholeskySShift_transpose μ k n)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h

/-- Iterated intertwining identity pulling `S_{n+k, m}` across `N_{n+k}ᵀ ⋯ N_{n+1}ᵀ`:
`(iterCholeskySShift μ m (n + k)) *ᵥ (iterMatrixNTransposeMul n k v) =
  iterMatrixNTransposeMul n k ((iterCholeskySShift μ (m + k) n) *ᵥ v)`. -/
theorem iterCholeskySShift_mulVec_iterMatrixNTransposeMul (μ : ℕ → ℝ) (m n k : ℕ)
    (v : Fin (n + 1) → ℝ) :
    (iterCholeskySShift μ m (n + k)).mulVec (iterMatrixNTransposeMul n k v) =
      iterMatrixNTransposeMul n k ((iterCholeskySShift μ (m + k) n).mulVec v) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [iterMatrixNTransposeMul_succ, Matrix.mulVec_mulVec]
    have hstep := iterCholeskySShift_mul_matrixN_transpose μ m (n + k)
    change (iterCholeskySShift μ m (n + k + 1) * (matrixN (n + k + 1))ᵀ).mulVec
        (iterMatrixNTransposeMul n k v) = _
    rw [hstep, ← Matrix.mulVec_mulVec, ih (m + 1), iterMatrixNTransposeMul_succ,
      show m + 1 + k = m + (k + 1) by omega]

/-- **Forward direction of the matrix Rodrigues characterization**: whenever every Hankel matrix
`hankelMat μ m` has nonzero determinant and `μ` satisfies the second-order moment recurrence with
parameters `(a, b, c, d, e)`, the constants `ϖ_k = k! * h_0^{(k)} / h_k` are all nonzero and
`N_{n+k}ᵀ ⋯ N_{n+1}ᵀ G_n^{(k)} s_{n,0} = ϖ_k • G_{n+k} s_{n+k, k}` for all `n, k : ℕ`. -/
theorem rodrigues_matrix_of_isClassicalSeq {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ m : ℕ, (hankelMat μ m).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) :
    let ϖ : ℕ → ℝ := fun k ↦
      (k.factorial : ℝ) * (iterCholeskyDiagShift a d μ k 0 / choleskyDiag μ k)
    (∀ k : ℕ, ϖ k ≠ 0) ∧
      ∀ n k : ℕ,
        iterMatrixNTransposeMul n k
            ((hankelMat (iterShiftSeq a b c k μ) n).mulVec (sCol μ n 0)) =
          ϖ k • ((hankelMat μ (n + k)).mulVec (sCol μ (n + k) ⟨k, by omega⟩)) := by
  intro ϖ
  refine ⟨fun k ↦ mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    (div_ne_zero (iterCholeskyDiagShift_ne_zero hrec.2.1 (by
      simpa using choleskyDiag_ne_zero_of_det hdet k))
      (choleskyDiag_ne_zero_of_det hdet k)), fun n k ↦ ?_⟩
  have hS_inv : (choleskyS μ (n + k))⁻¹ * choleskyS μ (n + k) = 1 :=
    (isUnitLowerTriangular_choleskyS μ (n + k)).inv_mul
  have hS_inj : Function.Injective (choleskyS μ (n + k)).mulVec := fun x y hxy ↦ by
    have h := congrArg (choleskyS μ (n + k))⁻¹.mulVec hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hS_inv, Matrix.one_mulVec,
      Matrix.one_mulVec] at h
  apply hS_inj
  have hL_inner :
      (iterCholeskySShift μ k n).mulVec
          ((hankelMat (iterShiftSeq a b c k μ) n).mulVec (sCol μ n 0)) =
        iterCholeskyDiagShift a d μ k 0 • Pi.single 0 (1 : ℝ) := by
    ext j
    rw [show sCol μ n 0 = iterSColShift μ k n 0 by rw [sCol_zero, iterSColShift_col_zero]]
    have hdot :
        ((iterCholeskySShift μ k n).mulVec
            ((hankelMat (iterShiftSeq a b c k μ) n).mulVec (iterSColShift μ k n 0))) j =
          hankelForm (iterShiftSeq a b c k μ) n
            (iterSColShift μ k n j) (iterSColShift μ k n 0) := by
      simp only [Matrix.mulVec, hankelForm_def, iterCholeskySShift_apply]
    rw [hdot, hankelForm_iterShiftSeq_iterSColShift hdet hrec k n j 0, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    split_ifs with hj <;> simp [hj]
  have hL :
      (choleskyS μ (n + k)).mulVec
          (iterMatrixNTransposeMul n k
            ((hankelMat (iterShiftSeq a b c k μ) n).mulVec (sCol μ n 0))) =
        ((k.factorial : ℝ) * iterCholeskyDiagShift a d μ k 0) •
          Pi.single ⟨k, by omega⟩ (1 : ℝ) := by
    rw [← iterCholeskySShift_zero μ (n + k), iterCholeskySShift_mulVec_iterMatrixNTransposeMul,
      zero_add, hL_inner, iterMatrixNTransposeMul_smul, iterMatrixNTransposeMul_single_zero,
      smul_smul, mul_comm]
  have hC := isCholeskyFactorization_choleskyS μ (n + k)
    (fun m _ ↦ by simpa [hankelMat_def] using hdet m)
  have hR_inner :
      (choleskyS μ (n + k)).mulVec
          ((hankelMat μ (n + k)).mulVec (sCol μ (n + k) ⟨k, by omega⟩)) =
        choleskyDiag μ k • Pi.single ⟨k, by omega⟩ (1 : ℝ) := by
    ext j
    have horth := hC.columns_orthogonal.2 j ⟨k, by omega⟩
    have hdot :
        ((choleskyS μ (n + k)).mulVec
            ((hankelMat μ (n + k)).mulVec (sCol μ (n + k) ⟨k, by omega⟩))) j =
          dotProduct (choleskyS μ (n + k) j)
            ((Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + k + 1)).mulVec
              (choleskyS μ (n + k) ⟨k, by omega⟩)) := by
      simp only [Matrix.mulVec, hankelMat_def, sCol_eq_row]
    rw [hdot, horth, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hj <;> simp [hj]
  have hR :
      (choleskyS μ (n + k)).mulVec
          (ϖ k • ((hankelMat μ (n + k)).mulVec (sCol μ (n + k) ⟨k, by omega⟩))) =
        ((k.factorial : ℝ) * iterCholeskyDiagShift a d μ k 0) •
          Pi.single ⟨k, by omega⟩ (1 : ℝ) := by
    rw [Matrix.mulVec_smul, hR_inner, smul_smul]
    congr 1
    dsimp [ϖ]
    rw [mul_assoc, div_mul_cancel₀ _ (choleskyDiag_ne_zero_of_det hdet k)]
  rw [hL, hR]

private theorem dotProduct_rodrigues_lhs (μ : ℕ → ℝ) (a b c : ℝ) (n k : ℕ)
    (u : Fin (n + k + 1) → ℝ) :
    u ⬝ᵥ iterMatrixNTransposeMul n k
        ((hankelMat (iterShiftSeq a b c k μ) n).mulVec (sCol μ n 0)) =
      (-1 : ℝ) ^ k *
        (distDeriv^[k]
          (mulLeft ((C a * X ^ 2 + C b * X + C c) ^ k) (Polynomial.momentFunctional μ)))
          (vecToPoly u) := by
  rw [dotProduct_iterMatrixNTransposeMul, hankelMat_def, ← momentFunctional_vecToPoly_mul,
    vecToPoly_iterMatrixNMul, vecToPoly_sCol, Fin.val_zero, choleskyPoly_zero, mul_one,
    momentFunctional_iterShiftSeq, distDeriv_iterate_apply, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul]
  norm_num

private theorem dotProduct_rodrigues_rhs (μ : ℕ → ℝ) (n k : ℕ) (u : Fin (n + k + 1) → ℝ) :
    u ⬝ᵥ ((hankelMat μ (n + k)).mulVec (sCol μ (n + k) ⟨k, by omega⟩)) =
      (mulLeft (choleskyPoly μ k) (Polynomial.momentFunctional μ)) (vecToPoly u) := by
  rw [hankelMat_def, ← momentFunctional_vecToPoly_mul, vecToPoly_sCol, mulLeft_apply, mul_comm]

/-- **Moment recurrence extraction from the matrix Rodrigues identity**: under nonvanishing Hankel
determinants, `|a| + |b| + |c| > 0`, and the matrix Rodrigues relation for `n ≥ 1`, `1 ≤ k ≤ n`
with nonzero `ϖ_k`, the sequence `μ` satisfies the second-order moment recurrence with explicit
parameters `d = -ϖ 1` and `e = -ϖ 1 * sCol μ 1 1 0`. -/
theorem satisfiesMomentRecurrence_of_rodrigues_matrix {μ : ℕ → ℝ} {a b c : ℝ} {ϖ : ℕ → ℝ}
    (hdet : ∀ m : ℕ, (hankelMat μ m).det ≠ 0)
    (hpos : |a| + |b| + |c| > 0)
    (hϖ : ∀ k : ℕ, 1 ≤ k → ϖ k ≠ 0)
    (hrod : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ n →
      iterMatrixNTransposeMul n k
          ((hankelMat (iterShiftSeq a b c k μ) n).mulVec (sCol μ n 0)) =
        ϖ k • ((hankelMat μ (n + k)).mulVec (sCol μ (n + k) ⟨k, by omega⟩))) :
    SatisfiesMomentRecurrence μ a b c (-ϖ 1) (-ϖ 1 * sCol μ 1 1 0) := by
  let u : ℝ[X] →ₗ[ℝ] ℝ := Polynomial.momentFunctional μ
  let φ : ℝ[X] := C a * X ^ 2 + C b * X + C c
  let ψ : ℝ[X] := C (-ϖ 1) * X + C (-ϖ 1 * sCol μ 1 1 0)
  have hQ : Polynomial.IsQuasiDefinite u := (isQuasiDefinite_momentFunctional_iff μ).mpr hdet
  have hψ_eq : ψ = (-ϖ 1) • choleskyPoly μ 1 := by
    rw [choleskyPoly_one_eq_X_add_sCol, smul_add, smul_eq_C_mul, smul_eq_C_mul, ← C_mul]
  have hdist : distDeriv (mulLeft φ u) = mulLeft ψ u := by
    rw [Polynomial.linearMap_ext_X_pow]
    intro m
    let n : ℕ := max m 1
    have hn1 : 1 ≤ n := le_max_right m 1
    have hmn : m < n + 1 + 1 := by omega
    let em : Fin (n + 1 + 1) → ℝ := Pi.single ⟨m, hmn⟩ 1
    have h1 := congrArg (fun w ↦ em ⬝ᵥ w) (hrod n hn1 1 le_rfl hn1)
    rw [dotProduct_rodrigues_lhs, dotProduct_smul, smul_eq_mul, dotProduct_rodrigues_rhs,
      vecToPoly_single, Function.iterate_one, pow_one, pow_one] at h1
    simp only [neg_one_mul] at h1
    rw [hψ_eq, mulLeft_smul, LinearMap.smul_apply, smul_eq_mul]
    linarith
  have hd_ne : -ϖ 1 ≠ 0 := neg_ne_zero.mpr (hϖ 1 le_rfl)
  have hpear : IsPearsonEquation u φ ψ :=
    ⟨quadratic_ne_zero_of_abs_pos hpos, natDegree_quadratic_le_two a b c,
      Polynomial.natDegree_eq_one.mpr ⟨-ϖ 1, hd_ne, -ϖ 1 * sCol μ 1 1 0, rfl⟩, hdist⟩
  exact ⟨hpos, hpear.scalar_nondeg_of_isQuasiDefinite hQ, momentRecurrence_of_distDeriv_eq hdist⟩

/-- **Converse direction of the matrix Rodrigues characterization**: if every Hankel matrix
`hankelMat μ m` has nonzero determinant, `|a| + |b| + |c| > 0`, and the matrix Rodrigues identity
holds for all `n ≥ 1` and `1 ≤ k ≤ n` with nonzero scalars `ϖ_k`, then `μ` is classical. -/
theorem isClassicalSeq_of_rodrigues_matrix {μ : ℕ → ℝ} {a b c : ℝ} {ϖ : ℕ → ℝ}
    (hdet : ∀ m : ℕ, (hankelMat μ m).det ≠ 0)
    (hpos : |a| + |b| + |c| > 0)
    (hϖ : ∀ k : ℕ, 1 ≤ k → ϖ k ≠ 0)
    (hrod : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ n →
      iterMatrixNTransposeMul n k
          ((hankelMat (iterShiftSeq a b c k μ) n).mulVec (sCol μ n 0)) =
        ϖ k • ((hankelMat μ (n + k)).mulVec (sCol μ (n + k) ⟨k, by omega⟩))) :
    IsClassicalSeq μ := by
  have hμ0 : μ 0 ≠ 0 := by
    have h0 := hdet 0
    simpa [Matrix.det_unique] using h0
  exact ⟨⟨hμ0, a, b, c, -ϖ 1, -ϖ 1 * sCol μ 1 1 0,
    satisfiesMomentRecurrence_of_rodrigues_matrix hdet hpos hϖ hrod⟩, hdet⟩

/-- **Rodrigues-type matrix characterization of classical sequences**: assuming every Hankel matrix
`hankelMat μ m` has nonzero determinant, `μ` is classical if and only if there exist real
parameters `a, b, c` with `|a| + |b| + |c| > 0` and nonzero real constants `ϖ_k` (`k ≥ 1`) such
that `N_{n+k}ᵀ ⋯ N_{n+1}ᵀ G_n^{(k)} s_{n,0} = ϖ_k • G_{n+k} s_{n+k, k}` for all `n ≥ 1` and
`1 ≤ k ≤ n`. -/
theorem isClassicalSeq_iff_rodrigues_matrix {μ : ℕ → ℝ}
    (hdet : ∀ m : ℕ, (hankelMat μ m).det ≠ 0) :
    IsClassicalSeq μ ↔
      ∃ a b c : ℝ, |a| + |b| + |c| > 0 ∧
        ∃ ϖ : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → ϖ k ≠ 0) ∧
          ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → k ≤ n →
            iterMatrixNTransposeMul n k
                ((hankelMat (iterShiftSeq a b c k μ) n).mulVec (sCol μ n 0)) =
              ϖ k • ((hankelMat μ (n + k)).mulVec (sCol μ (n + k) ⟨k, by omega⟩)) := by
  constructor
  · intro hcls
    rcases hcls.1.2 with ⟨a, b, c, d, e, hrec⟩
    obtain ⟨hϖ_ne, hrod⟩ := rodrigues_matrix_of_isClassicalSeq hdet hrec
    exact ⟨a, b, c, hrec.1, _, fun k _ ↦ hϖ_ne k, fun n _ k _ _ ↦ hrod n k⟩
  · rintro ⟨a, b, c, hpos, ϖ, hϖ, hrod⟩
    exact isClassicalSeq_of_rodrigues_matrix hdet hpos hϖ hrod

/-! ### 3. Distributional Polynomial Rodrigues Formula -/

/-- Explicit distributional Rodrigues formula for a moment sequence satisfying a second-order
recurrence with nonvanishing Hankel determinants:
`D^[k] (φ^k u) = ((-1)^k * k! * h_0^{(k)} / h_k) • (choleskyPoly μ k) u` for all `k : ℕ`. -/
theorem distDeriv_iterate_mulLeft_pow_of_momentRecurrence {μ : ℕ → ℝ} {a b c d e : ℝ}
    (hdet : ∀ m : ℕ, (hankelMat μ m).det ≠ 0)
    (hrec : SatisfiesMomentRecurrence μ a b c d e) (k : ℕ) :
    distDeriv^[k]
        (mulLeft ((C a * X ^ 2 + C b * X + C c) ^ k) (Polynomial.momentFunctional μ)) =
      ((-1 : ℝ) ^ k *
          ((k.factorial : ℝ) * (iterCholeskyDiagShift a d μ k 0 / choleskyDiag μ k))) •
        mulLeft (choleskyPoly μ k) (Polynomial.momentFunctional μ) := by
  have hrod := (rodrigues_matrix_of_isClassicalSeq hdet hrec).2
  rw [Polynomial.linearMap_ext_X_pow]
  intro j
  let ej : Fin (j + k + 1) → ℝ := Pi.single ⟨j, by omega⟩ 1
  have hdot := congrArg (fun w ↦ ej ⬝ᵥ w) (hrod j k)
  rw [dotProduct_rodrigues_lhs, dotProduct_smul, smul_eq_mul, dotProduct_rodrigues_rhs,
    vecToPoly_single] at hdot
  simp only [LinearMap.smul_apply, smul_eq_mul] at hdot ⊢
  have hmul := congrArg (fun t ↦ (-1 : ℝ) ^ k * t) hdot
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [← mul_assoc, hsign, one_mul, ← mul_assoc] at hmul
  exact hmul

/-- **Distributional Rodrigues formula for classical moment functionals**: for any quasi-definite
moment functional `u` satisfying `IsPearsonEquation u φ ψ` with MOPS `P`, there exists a sequence
of nonzero real constants `k : ℕ → ℝ` such that `D^[n] (φ^n u) = k n • P n u` for all `n : ℕ`. -/
theorem distDeriv_iterate_mulLeft_pow_of_isClassicalFunctional
    {u : ℝ[X] →ₗ[ℝ] ℝ} {φ ψ : ℝ[X]} {P : ℕ → ℝ[X]}
    (hu : Polynomial.IsQuasiDefinite u) (hpear : IsPearsonEquation u φ ψ)
    (hP : IsMonicOrthogonalFamily u P) :
    ∃ k : ℕ → ℝ, (∀ n : ℕ, k n ≠ 0) ∧
      ∀ n : ℕ, distDeriv^[n] (mulLeft (φ ^ n) u) = k n • mulLeft (P n) u := by
  let μ : ℕ → ℝ := fun n ↦ u (X ^ n)
  have hu_eq : u = Polynomial.momentFunctional μ := Polynomial.eq_momentFunctional u
  have hQ : Polynomial.IsQuasiDefinite (Polynomial.momentFunctional μ) := hu_eq ▸ hu
  have hdet : ∀ m : ℕ, (hankelMat μ m).det ≠ 0 := (isQuasiDefinite_momentFunctional_iff μ).mp hQ
  have hP_eq : P = choleskyPoly μ :=
    hP.unique (hu_eq.symm ▸ ⟨(isOrthogonalFamily_choleskyPoly μ hQ).1, choleskyPoly_monic μ⟩)
  let a := φ.coeff 2
  let b := φ.coeff 1
  let c := φ.coeff 0
  have hφeq : φ = C a * X ^ 2 + C b * X + C c := eq_quadratic_of_natDegree_le_two hpear.2.1
  obtain ⟨d, _, e, hψeq⟩ := Polynomial.natDegree_eq_one.mp hpear.2.2.1
  have hpear' : IsPearsonEquation (Polynomial.momentFunctional μ)
      (C a * X ^ 2 + C b * X + C c) (C d * X + C e) := by
    simpa [hu_eq, hφeq, hψeq] using hpear
  have hrec : SatisfiesMomentRecurrence μ a b c d e :=
    ⟨abs_pos_of_quadratic_ne_zero hpear'.1, hpear'.scalar_nondeg_of_isQuasiDefinite hQ,
      momentRecurrence_of_distDeriv_eq hpear'.2.2.2⟩
  have hϖ_ne := (rodrigues_matrix_of_isClassicalSeq hdet hrec).1
  refine ⟨fun n ↦ (-1 : ℝ) ^ n *
      ((n.factorial : ℝ) * (iterCholeskyDiagShift a d μ n 0 / choleskyDiag μ n)),
    fun n ↦ mul_ne_zero (pow_ne_zero n (by norm_num)) (hϖ_ne n), fun n ↦ ?_⟩
  rw [hu_eq, hφeq, hP_eq]
  exact distDeriv_iterate_mulLeft_pow_of_momentRecurrence hdet hrec n

/-- **Rodrigues characterization of classical moment functionals**: for any quasi-definite moment
functional `u` with MOPS `P`, `u` is classical if and only if there exist a nonzero polynomial
`φ` with `deg φ ≤ 2` and nonzero real scalars `k n` such that
`D^[n] (φ^n u) = k n • (P n) u` for all `n : ℕ`. -/
theorem isClassicalFunctional_iff_rodrigues_poly {u : ℝ[X] →ₗ[ℝ] ℝ} {P : ℕ → ℝ[X]}
    (hu : Polynomial.IsQuasiDefinite u) (hP : IsMonicOrthogonalFamily u P) :
    IsClassicalFunctional u ↔
      ∃ φ : ℝ[X], φ ≠ 0 ∧ φ.natDegree ≤ 2 ∧
        ∃ k : ℕ → ℝ, (∀ n : ℕ, k n ≠ 0) ∧
          ∀ n : ℕ, distDeriv^[n] (mulLeft (φ ^ n) u) = k n • mulLeft (P n) u := by
  constructor
  · rintro ⟨_, φ, ψ, hpear⟩
    exact ⟨φ, hpear.1, hpear.2.1,
      distDeriv_iterate_mulLeft_pow_of_isClassicalFunctional hu hpear hP⟩
  · rintro ⟨φ, hφ0, hφdeg, k, hk, hrod⟩
    refine ⟨hu, φ, k 1 • P 1, hφ0, hφdeg, ?_, ?_⟩
    · rw [smul_eq_C_mul, Polynomial.natDegree_C_mul (hk 1)]
      exact Polynomial.natDegree_eq_of_degree_eq_some (hP.1.degree_eq 1)
    · rw [mulLeft_smul]
      simpa [Function.iterate_one, pow_one] using hrod 1

/-! ### 4. Concrete Non-Vacuity Witnesses on `chebyshevUSeq` -/

/-- Concrete intended-domain non-vacuity witness for the matrix Rodrigues characterization on
`chebyshevUSeq` (`a = -1, b = 0, c = 1, d = -3, e = 0`). -/
theorem rodrigues_matrix_chebyshevUSeq :
    let ϖ : ℕ → ℝ := fun k ↦
      (k.factorial : ℝ) * (iterCholeskyDiagShift (-1) (-3) chebyshevUSeq k 0 /
        choleskyDiag chebyshevUSeq k)
    (∀ k : ℕ, ϖ k ≠ 0) ∧
      ∀ n k : ℕ,
        iterMatrixNTransposeMul n k
            ((hankelMat (iterShiftSeq (-1) 0 1 k chebyshevUSeq) n).mulVec
              (sCol chebyshevUSeq n 0)) =
          ϖ k • ((hankelMat chebyshevUSeq (n + k)).mulVec
            (sCol chebyshevUSeq (n + k) ⟨k, by omega⟩)) :=
  rodrigues_matrix_of_isClassicalSeq isClassicalSeq_chebyshevUSeq.2
    satisfiesMomentRecurrence_chebyshevUSeq

/-- Concrete intended-domain non-vacuity witness for the distributional Rodrigues formula on the
second-kind Chebyshev moment functional with `φ = -X^2 + 1`. -/
theorem rodrigues_poly_chebyshevUSeq (k : ℕ) :
    distDeriv^[k]
        (mulLeft ((C (-1) * X ^ 2 + C 0 * X + C 1) ^ k)
          (Polynomial.momentFunctional chebyshevUSeq)) =
      ((-1 : ℝ) ^ k *
          ((k.factorial : ℝ) *
            (iterCholeskyDiagShift (-1) (-3) chebyshevUSeq k 0 /
              choleskyDiag chebyshevUSeq k))) •
        mulLeft (choleskyPoly chebyshevUSeq k) (Polynomial.momentFunctional chebyshevUSeq) :=
  distDeriv_iterate_mulLeft_pow_of_momentRecurrence isClassicalSeq_chebyshevUSeq.2
    satisfiesMomentRecurrence_chebyshevUSeq k

/-- Explicit `k = 1` sign check on `chebyshevUSeq`: the matrix Rodrigues constant is `ϖ_1 = 3`,
while the distributional Rodrigues formula carries the sign `(-1)^1`, yielding
`D ((1 - X^2) u) = (-3) • P_1 u ≠ 3 • P_1 u`. -/
theorem distDeriv_chebyshevUSeq_one_ne_pos_three :
    let u := Polynomial.momentFunctional chebyshevUSeq
    let φ : ℝ[X] := C (-1) * X ^ 2 + C 0 * X + C 1
    let ϖ₁ : ℝ := (Nat.factorial 1 : ℝ) *
      (iterCholeskyDiagShift (-1) (-3) chebyshevUSeq 1 0 / choleskyDiag chebyshevUSeq 1)
    ϖ₁ = 3 ∧
      distDeriv (mulLeft φ u) = (-ϖ₁) • mulLeft (choleskyPoly chebyshevUSeq 1) u ∧
      distDeriv (mulLeft φ u) ≠ ϖ₁ • mulLeft (choleskyPoly chebyshevUSeq 1) u := by
  intro u φ ϖ₁
  have hh1 : choleskyDiag chebyshevUSeq 1 ≠ 0 :=
    choleskyDiag_ne_zero_of_det isClassicalSeq_chebyshevUSeq.2 1
  have hϖ1 : ϖ₁ = 3 := by
    change (Nat.factorial 1 : ℝ) *
      (iterCholeskyDiagShift (-1) (-3) chebyshevUSeq 1 0 / choleskyDiag chebyshevUSeq 1) = 3
    rw [Nat.factorial_one, Nat.cast_one, one_mul, iterCholeskyDiagShift_one, choleskyDiagShift_eq]
    field_simp
    ring
  have hrod1 : distDeriv (mulLeft φ u) = (-ϖ₁) • mulLeft (choleskyPoly chebyshevUSeq 1) u := by
    simpa [u, φ, ϖ₁, Function.iterate_one, pow_one] using rodrigues_poly_chebyshevUSeq 1
  refine ⟨hϖ1, hrod1, fun heq ↦ ?_⟩
  rw [hrod1, hϖ1] at heq
  have hQ : Polynomial.IsQuasiDefinite u :=
    (isQuasiDefinite_momentFunctional_iff chebyshevUSeq).mpr isClassicalSeq_chebyshevUSeq.2
  have heval := DFunLike.congr_fun heq (choleskyPoly chebyshevUSeq 1)
  simp only [LinearMap.smul_apply, mulLeft_apply, smul_eq_mul] at heval
  have hsq : u (choleskyPoly chebyshevUSeq 1 * choleskyPoly chebyshevUSeq 1) =
      choleskyDiag chebyshevUSeq 1 := by
    simpa [u] using momentFunctional_choleskyPoly_mul chebyshevUSeq hQ 1 1
  rw [hsq] at heval
  exact hh1 (by linarith)

end OrthogonalPolynomial

end Papers.arxiv_2302_12035

end
