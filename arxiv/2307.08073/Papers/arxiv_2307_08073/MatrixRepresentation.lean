module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalika Prasad, Munesh Kumari, Rabiranjan
   Mohanta, Hrishikesh Mahato, "The sequence of higher order Mersenne numbers and associated
   binomial transforms", arXiv:2307.08073, https://arxiv.org/abs/2307.08073. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08073.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

import Papers.arxiv_2307_08073.MersenneIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Representations and Tridiagonal Spectral Properties for Higher-Order Mersenne Numbers

This module formalizes Section 3 (`Matrix representation`) of
*The sequence of higher order Mersenne numbers and associated binomial transforms*
(`arXiv:2307.08073v1`): powers, determinant, trace, nonsingularity, and eigenvalues of the
`2 × 2` generator matrix `U` (Theorems 3.1–3.2), and determinant, nonsingularity, eigenvalue
sum/product formulas, eigenvalue positivity, and positive definiteness of the `n × n`
tridiagonal matrix `V_n` and its symmetrizations (Theorem 3.3 and Equation (3.2)).

## Main declarations

- `Papers.arxiv_2307_08073.mersenneGenMatrix_pow`: matrix power identity for `U^n`
  in terms of `M_{n-1}^{(k)}`, `M_n^{(k)}`, and `M_{n+1}^{(k)}`.
- `Papers.arxiv_2307_08073.det_mersenneGenMatrix_pow`,
  `Papers.arxiv_2307_08073.trace_mersenneGenMatrix_pow`,
  `Papers.arxiv_2307_08073.isUnit_mersenneGenMatrix_pow`,
  `Papers.arxiv_2307_08073.charpoly_mersenneGenMatrix_pow`,
  `Papers.arxiv_2307_08073.hasEigenvalue_mersenneGenMatrix_pow_iff`: determinant `2^{kn}`,
  trace `1 + 2^{kn}`, nonsingularity, characteristic polynomial, and eigenvalues `{2^{kn}, 1}`
  of `U^n`.
- `Papers.arxiv_2307_08073.det_mersenneTridiagMatrix`,
  `Papers.arxiv_2307_08073.trace_mersenneTridiagMatrix`,
  `Papers.arxiv_2307_08073.isUnit_mersenneTridiagMatrix`: tridiagonal determinant identity
  `det V_n = M_{n+1}^{(k)}`, trace `n (2^k + 1)`, and nonsingularity of `V_n`.
- `Papers.arxiv_2307_08073.splits_charpoly_mersenneTridiagMatrix`,
  `Papers.arxiv_2307_08073.prod_roots_charpoly_mersenneTridiagMatrix`,
  `Papers.arxiv_2307_08073.sum_roots_charpoly_mersenneTridiagMatrix`,
  `Papers.arxiv_2307_08073.pos_of_mem_roots_charpoly_mersenneTridiagMatrix`,
  `Papers.arxiv_2307_08073.pos_of_hasEigenvalue_mersenneTridiagMatrix`: real splitting of
  the characteristic polynomial of `V_n`, eigenvalue product `M_{n+1}^{(k)}` and sum
  `n (2^k + 1)`, and strict positivity of all eigenvalues of `V_n`.
- `Papers.arxiv_2307_08073.dotProduct_mersenneTridiagMatrix_pos`,
  `Papers.arxiv_2307_08073.posDef_symmPart_mersenneTridiagMatrix`,
  `Papers.arxiv_2307_08073.posDef_mersenneSymTridiagMatrix`: strict positivity of the
  quadratic form `x^T V_n x > 0` for `x ≠ 0` and `Matrix.PosDef` of both the symmetric part
  `(V_n + V_n^T) / 2` and the diagonally similar symmetric tridiagonal matrix `D V_n D⁻¹`.

## Source correspondence

- `main.tex` (`arXiv:2307.08073v1`):
  - Generator matrix `U` (L614–618): `mersenneGenMatrix`, `det_mersenneGenMatrix` (in `Defs.lean`).
  - Theorem 3.1 (`\label{nthmatrix}`, L620–664): `mersenneGenMatrix_pow`.
  - Theorem 3.2 (L665–681) and nonsingularity/eigenvalues remark (L683):
    `det_mersenneGenMatrix_pow`, `trace_mersenneGenMatrix_pow`, `isUnit_mersenneGenMatrix_pow`,
    `charpoly_mersenneGenMatrix_pow`, `hasEigenvalue_mersenneGenMatrix_pow_iff`.
  - Tridiagonal matrix `V_n` (L685–706) and Theorem 3.3 (L708–711):
    `det_mersenneTridiagMatrix_one`, `det_mersenneTridiagMatrix_two`,
    `det_mersenneTridiagMatrix_add_two`, `det_mersenneTridiagMatrix`.
  - Nonsingularity, Equation `\eqref{eignevalue}`, eigenvalue positivity, and positive
    definiteness of `V_n` (L712–718): `isUnit_mersenneTridiagMatrix`,
    `splits_charpoly_mersenneTridiagMatrix`, `prod_roots_charpoly_mersenneTridiagMatrix`,
    `sum_roots_charpoly_mersenneTridiagMatrix`,
    `pos_of_mem_roots_charpoly_mersenneTridiagMatrix`,
    `pos_of_hasEigenvalue_mersenneTridiagMatrix`, `dotProduct_mersenneTridiagMatrix_pos`,
    `posDef_symmPart_mersenneTridiagMatrix`, `posDef_mersenneSymTridiagMatrix`.

## Formalization Notes

None in the claims formalized here (Theorems 3.1 and 3.2 take `1 ≤ n` per the paper's convention
`n ∈ ℕ = {1, 2, ...}`; Theorem 3.2 and Theorem 3.3 in fact extend to `n = 0`).
-/

public section

namespace Papers.arxiv_2307_08073

section GeneratorMatrix

/-- Explicit entry formula for `U^n` (`n ≥ 1`, `k ≥ 1`) over any commutative ring `R`:
`U^n = [[-2^k M_{n-1}^{(k)}, M_n^{(k)}], [-2^k M_n^{(k)}, M_{n+1}^{(k)}]]`. -/
theorem mersenneGenMatrix_pow {R : Type*} [CommRing R] {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    mersenneGenMatrix R k ^ n =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -((2 : R) ^ k) * (higherOrderMersenne k (n - 1) : R)
        | 0, 1 => (higherOrderMersenne k n : R)
        | 1, 0 => -((2 : R) ^ k) * (higherOrderMersenne k n : R)
        | 1, 1 => (higherOrderMersenne k (n + 1) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    rw [pow_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [higherOrderMersenne_zero, higherOrderMersenne_one hk, higherOrderMersenne_two hk]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [pow_succ, ih hm1]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · simp only [Nat.succ_eq_add_one, add_tsub_cancel_right, neg_mul, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
        mersenneGenMatrix_zero_one, mul_one, mersenneGenMatrix_one_one]
      rw [cast_higherOrderMersenne_add_two hk m]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · simp only [Nat.succ_eq_add_one, add_tsub_cancel_right, neg_mul, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
        mersenneGenMatrix_zero_one, mul_one, mersenneGenMatrix_one_one]
      have hrec := cast_higherOrderMersenne_add_two (R := R) hk (m + 1)
      rw [show m + 1 + 2 = m + 1 + 1 + 1 by ring, show m + 1 + 1 = m + 2 by ring] at hrec
      rw [show m + 1 + 1 + 1 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at hrec ⊢
      linear_combination -hrec

/-- Determinant of `U^n` equals `2^{kn}` over any commutative ring `R` (and for `n ≥ 1`, `k ≥ 1`,
also follows from `mersenneGenMatrix_pow` and Cassini's identity). -/
theorem det_mersenneGenMatrix_pow {R : Type*} [CommRing R] (k n : ℕ) :
    (mersenneGenMatrix R k ^ n).det = (2 : R) ^ (k * n) := by
  rw [Matrix.det_pow, det_mersenneGenMatrix, ← pow_mul]

/-- Cassini derivation of `det (U^n) = 2^{kn}` for `k ≥ 1` and `n ≥ 1`. -/
theorem det_mersenneGenMatrix_pow_via_cassini {R : Type*} [CommRing R] {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    -((2 : R) ^ k) *
        ((higherOrderMersenne k (n - 1) : R) * (higherOrderMersenne k (n + 1) : R) -
          (higherOrderMersenne k n : R) ^ 2) =
      (2 : R) ^ (k * n) := by
  rw [cassini_identity hk hn]
  have hexp : k * n = k + k * (n - 1) := by
    have : 1 + (n - 1) = n := Nat.add_sub_cancel' hn
    calc
      k * n = k * (1 + (n - 1)) := by rw [this]
      _ = k + k * (n - 1) := by ring
  rw [hexp, pow_add, pow_mul]
  ring

private lemma trace_mersenneGenMatrix_pow_int {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (mersenneGenMatrix ℤ k ^ n).trace = 1 + (2 : ℤ) ^ (k * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mersenneGenMatrix_pow hk hn, Matrix.trace_fin_two]
    simp only [Fin.isValue, Matrix.of_apply]
    have hc : (2 : ℤ) ^ k - 1 ≠ 0 := two_pow_sub_one_ne_zero hk
    refine mul_left_cancel₀ hc ?_
    have hm1 := mul_cast_higherOrderMersenne_eq (R := ℤ) k (n - 1)
    have hm2 := mul_cast_higherOrderMersenne_eq (R := ℤ) k (n + 1)
    have hexp1 : (2 : ℤ) ^ k * ((2 : ℤ) ^ k) ^ (n - 1) = (2 : ℤ) ^ (k * n) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have : 1 + (n - 1) = n := Nat.add_sub_cancel' hn
      calc
        k + k * (n - 1) = k * (1 + (n - 1)) := by ring
        _ = k * n := by rw [this]
    have hexp2 : ((2 : ℤ) ^ k) ^ (n + 1) = (2 : ℤ) ^ k * (2 : ℤ) ^ (k * n) := by
      rw [pow_succ', pow_mul]
    linear_combination -(2 : ℤ) ^ k * hm1 + hm2 - hexp1 + hexp2

/-- Trace of `U^n` equals `1 + 2^{kn}` over any commutative ring `R` for `k ≥ 1` and `n : ℕ`. -/
theorem trace_mersenneGenMatrix_pow {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (mersenneGenMatrix R k ^ n).trace = 1 + (2 : R) ^ (k * n) := by
  have hmap : (Int.castRingHom R).mapMatrix (mersenneGenMatrix ℤ k) = mersenneGenMatrix R k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hpow : (Int.castRingHom R).mapMatrix (mersenneGenMatrix ℤ k ^ n) =
      mersenneGenMatrix R k ^ n := by
    rw [map_pow, hmap]
  have htr : ((mersenneGenMatrix ℤ k ^ n).trace : R) = (mersenneGenMatrix R k ^ n).trace := by
    rw [← hpow]
    simp [Matrix.trace]
  rw [← htr, trace_mersenneGenMatrix_pow_int hk n]
  push_cast
  rfl

/-- Nonsingularity (`IsUnit`) of `U^n` over any characteristic-zero field `K` for all `k, n : ℕ`. -/
theorem isUnit_mersenneGenMatrix_pow {K : Type*} [Field K] [CharZero K] (k n : ℕ) :
    IsUnit (mersenneGenMatrix K k ^ n) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_mersenneGenMatrix_pow]
  exact IsUnit.mk0 _ (pow_ne_zero _ two_ne_zero)

/-- Characteristic polynomial of `U^n` factors as `(X - 2^{kn})(X - 1)` over any nontrivial
commutative ring `R` for `k ≥ 1`. -/
theorem charpoly_mersenneGenMatrix_pow {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    (mersenneGenMatrix R k ^ n).charpoly =
      (Polynomial.X - Polynomial.C ((2 : R) ^ (k * n))) * (Polynomial.X - 1) := by
  rw [Matrix.charpoly_fin_two, trace_mersenneGenMatrix_pow hk n, det_mersenneGenMatrix_pow]
  simp only [map_add, map_one]
  ring

/-- Eigenvalues of `U^n` over any field `K` (`k ≥ 1`) are `2^{kn}` and `1`. -/
theorem hasEigenvalue_mersenneGenMatrix_pow_iff {K : Type*} [Field K] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) (μ : K) :
    Module.End.HasEigenvalue (Matrix.toLin' (mersenneGenMatrix K k ^ n)) μ ↔
      μ = (2 : K) ^ (k * n) ∨ μ = 1 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    charpoly_mersenneGenMatrix_pow hk n, Polynomial.IsRoot.def, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end GeneratorMatrix

section TridiagonalMatrix

/-- Determinant of `V_1` equals `M_2^{(k)}` for `k ≥ 1`. -/
theorem det_mersenneTridiagMatrix_one {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (mersenneTridiagMatrix R k 1).det = (higherOrderMersenne k 2 : R) := by
  rw [mersenneTridiagMatrix_def, Matrix.det_tridiagonalMatrix_one, higherOrderMersenne_two hk]
  push_cast
  rfl

/-- Determinant of `V_2` equals `M_3^{(k)}` for `k ≥ 1`. -/
theorem det_mersenneTridiagMatrix_two {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (mersenneTridiagMatrix R k 2).det = (higherOrderMersenne k 3 : R) := by
  rw [mersenneTridiagMatrix_def, Matrix.det_tridiagonalMatrix_add_two,
    Matrix.det_tridiagonalMatrix_one, Matrix.det_tridiagonalMatrix_zero,
    cast_higherOrderMersenne_add_two hk 1, higherOrderMersenne_two hk, higherOrderMersenne_one hk]
  push_cast
  ring

/-- Three-term determinant recurrence `det V_{n+2} = (2^k + 1) det V_{n+1} - 2^k det V_n`. -/
theorem det_mersenneTridiagMatrix_add_two {R : Type*} [CommRing R] (k n : ℕ) :
    (mersenneTridiagMatrix R k (n + 2)).det =
      ((2 : R) ^ k + 1) * (mersenneTridiagMatrix R k (n + 1)).det -
        (2 : R) ^ k * (mersenneTridiagMatrix R k n).det := by
  simp only [mersenneTridiagMatrix_def]
  rw [Matrix.det_tridiagonalMatrix_add_two]
  ring

/-- **Tridiagonal determinant formula**: for `k ≥ 1` and all `n : ℕ` (in particular `n ≥ 1`),
`det V_n = M_{n+1}^{(k)}` over any commutative ring `R`. -/
theorem det_mersenneTridiagMatrix {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (mersenneTridiagMatrix R k n).det = (higherOrderMersenne k (n + 1) : R) := by
  rw [mersenneTridiagMatrix_def]
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm
    (u := fun m ↦ (higherOrderMersenne k (m + 1) : R)) ?_ ?_ ?_
  · simp [higherOrderMersenne_one hk]
  · intro _
    rw [higherOrderMersenne_two hk]
    push_cast
    rfl
  · intro m _
    rw [show m + 2 + 1 = (m + 1) + 2 by ring, cast_higherOrderMersenne_add_two hk (m + 1)]
    ring

/-- Trace of `V_n` equals `n * (2^k + 1)` over any ring `R`. -/
theorem trace_mersenneTridiagMatrix {R : Type*} [Ring R] (k n : ℕ) :
    (mersenneTridiagMatrix R k n).trace = (n : R) * ((2 : R) ^ k + 1) := by
  simp [Matrix.trace, mersenneTridiagMatrix_apply, mul_add]

/-- Nonsingularity (`IsUnit`) of `V_n` over any characteristic-zero field `K` for `k ≥ 1` and
`n : ℕ`. -/
theorem isUnit_mersenneTridiagMatrix {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    IsUnit (mersenneTridiagMatrix K k n) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_mersenneTridiagMatrix hk n]
  have hpos : 0 < higherOrderMersenne k (n + 1) :=
    higherOrderMersenne_pos hk (Nat.le_add_left 1 n)
  exact IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hpos.ne')

private lemma dotProduct_tridiagonalMatrix_succ_succ (a b c : ℝ) (m : ℕ)
    (x : Fin (m + 2) → ℝ) :
    dotProduct x
        ((Matrix.tridiagonalMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (m + 2)).mulVec x) =
      dotProduct (fun i : Fin (m + 1) ↦ x i.castSucc)
          ((Matrix.tridiagonalMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (m + 1)).mulVec
            (fun i : Fin (m + 1) ↦ x i.castSucc)) +
        b * (x (Fin.last (m + 1))) ^ 2 +
        (a + c) * x (Fin.last m).castSucc * x (Fin.last (m + 1)) := by
  let T2 := Matrix.tridiagonalMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (m + 2)
  let T1 := Matrix.tridiagonalMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (m + 1)
  change (∑ i : Fin (m + 2), x i * ∑ j : Fin (m + 2), T2 i j * x j) =
    (∑ i : Fin (m + 1), x i.castSucc * ∑ j : Fin (m + 1), T1 i j * x j.castSucc) +
      b * (x (Fin.last (m + 1))) ^ 2 +
      (a + c) * x (Fin.last m).castSucc * x (Fin.last (m + 1))
  rw [Fin.sum_univ_castSucc]
  have houter :
      (∑ i : Fin (m + 1), x i.castSucc * ∑ j : Fin (m + 2), T2 i.castSucc j * x j) =
        (∑ i : Fin (m + 1), x i.castSucc * ∑ j : Fin (m + 1), T1 i j * x j.castSucc) +
          ∑ i : Fin (m + 1), x i.castSucc * (T2 i.castSucc (Fin.last (m + 1)) *
            x (Fin.last (m + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc, mul_add]
    congr 2
  rw [houter, Fin.sum_univ_castSucc (f := fun j : Fin (m + 2) ↦
    T2 (Fin.last (m + 1)) j * x j), mul_add, Finset.mul_sum]
  have hcol :
      (∑ i : Fin (m + 1),
          x i.castSucc * (T2 i.castSucc (Fin.last (m + 1)) * x (Fin.last (m + 1)))) =
        x (Fin.last m).castSucc * (c * x (Fin.last (m + 1))) := by
    refine (Finset.sum_eq_single (Fin.last m) ?_ ?_).trans ?_
    · intro i _ hne
      have hval_ne : (i : ℕ) ≠ m := fun h ↦ hne (Fin.ext h)
      have hlt : (i : ℕ) < m + 1 := i.isLt
      have h1 : (i : ℕ) ≠ m + 1 := by omega
      have h2 : (i : ℕ) + 1 ≠ m + 1 := by omega
      have h3 : (i : ℕ) ≠ (m + 1) + 1 := by omega
      simp only [T2, Matrix.tridiagonalMatrix_apply, Fin.val_castSucc, Fin.val_last,
        h1, h2, h3, ↓reduceIte, zero_mul, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
    · have h1 : m ≠ m + 1 := by omega
      simp only [T2, Matrix.tridiagonalMatrix_apply, Fin.val_castSucc, Fin.val_last,
        h1, ↓reduceIte]
  have hrow :
      (∑ j : Fin (m + 1),
          x (Fin.last (m + 1)) * (T2 (Fin.last (m + 1)) j.castSucc * x j.castSucc)) =
        x (Fin.last (m + 1)) * (a * x (Fin.last m).castSucc) := by
    refine (Finset.sum_eq_single (Fin.last m) ?_ ?_).trans ?_
    · intro j _ hne
      have hval_ne : (j : ℕ) ≠ m := fun h ↦ hne (Fin.ext h)
      have hlt : (j : ℕ) < m + 1 := j.isLt
      have h1 : m + 1 ≠ (j : ℕ) := by omega
      have h2 : (m + 1) + 1 ≠ (j : ℕ) := by omega
      have h3 : m + 1 ≠ (j : ℕ) + 1 := by omega
      simp only [T2, Matrix.tridiagonalMatrix_apply, Fin.val_castSucc, Fin.val_last,
        h1, h2, h3, ↓reduceIte, zero_mul, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
    · have h1 : m + 1 ≠ m := by omega
      have h2 : (m + 1) + 1 ≠ m := by omega
      simp only [T2, Matrix.tridiagonalMatrix_apply, Fin.val_castSucc, Fin.val_last,
        h1, h2, ↓reduceIte]
  have hdiag : T2 (Fin.last (m + 1)) (Fin.last (m + 1)) = b := by
    simp [T2, Matrix.tridiagonalMatrix_apply]
  rw [hcol, hrow, hdiag]
  ring

private lemma dotProduct_tridiagonalMatrix_bound_and_pos {a b c d : ℝ} (hd : 0 < d) (hdb : d ≤ b)
    (hac : a + c = d) :
    ∀ (m : ℕ) (x : Fin (m + 1) → ℝ),
      d * (x (Fin.last m)) ^ 2 ≤
        2 * dotProduct x
          ((Matrix.tridiagonalMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (m + 1)).mulVec x) ∧
      (x ≠ 0 → 0 < dotProduct x
          ((Matrix.tridiagonalMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (m + 1)).mulVec x)) := by
  intro m
  induction m with
  | zero =>
    intro x
    have heval :
        dotProduct x
            ((Matrix.tridiagonalMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) 1).mulVec x) =
          b * (x 0) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Matrix.tridiagonalMatrix_apply]
      ring
    rw [heval]
    refine ⟨?_, fun hx ↦ ?_⟩
    · have h0 : Fin.last 0 = (0 : Fin 1) := rfl
      rw [h0]
      have hsq : 0 ≤ (x 0) ^ 2 := sq_nonneg _
      nlinarith
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i
        exact h0
      have hsq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
      nlinarith
  | succ m ih =>
    intro x
    rw [dotProduct_tridiagonalMatrix_succ_succ a b c m x, hac]
    let x' : Fin (m + 1) → ℝ := fun i ↦ x i.castSucc
    have ⟨hbound, hpos⟩ := ih x'
    have hsq1 : 0 ≤ (x' (Fin.last m) + x (Fin.last (m + 1))) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (x (Fin.last (m + 1))) ^ 2 := sq_nonneg _
    refine ⟨?_, fun hx ↦ ?_⟩
    · dsimp [x'] at hbound hsq1
      nlinarith
    · by_cases ht : x (Fin.last (m + 1)) = 0
      · have hx' : x' ≠ 0 := by
          intro hx0
          apply hx
          ext i
          refine Fin.lastCases ?_ ?_ i
          · exact ht
          · intro j
            exact congrFun hx0 j
        have hp := hpos hx'
        dsimp [x'] at hp
        rw [ht]
        linarith
      · have ht_pos : 0 < (x (Fin.last (m + 1))) ^ 2 := sq_pos_of_ne_zero ht
        dsimp [x'] at hbound hsq1
        nlinarith

private lemma dotProduct_tridiagonalMatrix_pos {a b c d : ℝ} (hd : 0 < d) (hdb : d ≤ b)
    (hac : a + c = d) (n : ℕ) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x
      ((Matrix.tridiagonalMatrix (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) n).mulVec x) := by
  rcases n with _ | m
  · exact absurd (Subsingleton.elim x 0) hx
  · exact (dotProduct_tridiagonalMatrix_bound_and_pos hd hdb hac m x).2 hx

/-- For any `k, n : ℕ` and any nonzero vector `x : Fin n → ℝ`, the quadratic form of `V_n`
is strictly positive: `0 < x ⬝ᵥ (V_n *ᵥ x)`. -/
theorem dotProduct_mersenneTridiagMatrix_pos (k n : ℕ) {x : Fin n → ℝ}
    (hx : x ≠ 0) :
    0 < dotProduct x ((mersenneTridiagMatrix ℝ k n).mulVec x) := by
  rw [mersenneTridiagMatrix_def]
  refine dotProduct_tridiagonalMatrix_pos (d := (2 : ℝ) ^ k + 1) (by positivity) le_rfl ?_ n hx
  ring

/-- The symmetric part `(1 / 2) • (V_n + V_n.transpose)` of the tridiagonal matrix `V_n` is
positive definite (`Matrix.PosDef`) over `ℝ` for every `k, n : ℕ`. -/
theorem posDef_symmPart_mersenneTridiagMatrix (k n : ℕ) :
    Matrix.PosDef
      ((2⁻¹ : ℝ) • (mersenneTridiagMatrix ℝ k n + (mersenneTridiagMatrix ℝ k n).transpose)) := by
  let M := mersenneTridiagMatrix ℝ k n
  change Matrix.PosDef ((2⁻¹ : ℝ) • (M + M.transpose))
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, star_trivial, smul_eq_mul]
    ring
  · have htr : dotProduct x (M.transpose.mulVec x) = dotProduct x (M.mulVec x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hquad :
        dotProduct (star x) (((2⁻¹ : ℝ) • (M + M.transpose)).mulVec x) =
          dotProduct x (M.mulVec x) := by
      rw [star_trivial, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
        dotProduct_add, htr, smul_eq_mul]
      ring
    rw [hquad]
    exact dotProduct_mersenneTridiagMatrix_pos k n hx

/-- Diagonally symmetrized tridiagonal matrix `B_n` with main diagonal `2^k + 1` and off-diagonal
`√(2^k)`, similar to `V_n` via `D = diag((√(2^k))^{-i})`. -/
noncomputable def mersenneSymTridiagMatrix (k n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.tridiagonalMatrix (fun _ ↦ Real.sqrt ((2 : ℝ) ^ k))
    (fun _ ↦ (2 : ℝ) ^ k + 1) (fun _ ↦ Real.sqrt ((2 : ℝ) ^ k)) n

/-- Definitional equation for `mersenneSymTridiagMatrix`. -/
theorem mersenneSymTridiagMatrix_def (k n : ℕ) :
    mersenneSymTridiagMatrix k n =
      Matrix.tridiagonalMatrix (fun _ ↦ Real.sqrt ((2 : ℝ) ^ k))
        (fun _ ↦ (2 : ℝ) ^ k + 1) (fun _ ↦ Real.sqrt ((2 : ℝ) ^ k)) n := by
  rfl

/-- `mersenneSymTridiagMatrix k n` is Hermitian (real symmetric). -/
theorem isHermitian_mersenneSymTridiagMatrix (k n : ℕ) :
    (mersenneSymTridiagMatrix k n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    mersenneSymTridiagMatrix_def, Matrix.tridiagonalMatrix_transpose]

/-- `mersenneSymTridiagMatrix k n` is positive definite (`Matrix.PosDef`) for all `k, n : ℕ`. -/
theorem posDef_mersenneSymTridiagMatrix (k n : ℕ) :
    (mersenneSymTridiagMatrix k n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_mersenneSymTridiagMatrix k n, fun x hx ↦ ?_⟩
  rw [star_trivial, mersenneSymTridiagMatrix_def]
  have hr_pos : 0 < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.mpr (by positivity)
  have hd_pos : 0 < 2 * Real.sqrt ((2 : ℝ) ^ k) := by positivity
  have hsq : Real.sqrt ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ k :=
    Real.sq_sqrt (by positivity)
  have hdb : 2 * Real.sqrt ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k + 1 := by
    have hnonneg : 0 ≤ (Real.sqrt ((2 : ℝ) ^ k) - 1) ^ 2 := sq_nonneg _
    nlinarith
  exact dotProduct_tridiagonalMatrix_pos hd_pos hdb (by ring) n hx

/-- Diagonal similarity identity `D * V_n * D⁻¹ = mersenneSymTridiagMatrix k n`. -/
theorem diagonal_mul_mersenneTridiagMatrix_mul_diagonal (k n : ℕ) :
    Matrix.diagonal (fun i : Fin n ↦ (Real.sqrt ((2 : ℝ) ^ k))⁻¹ ^ (i : ℕ)) *
        mersenneTridiagMatrix ℝ k n *
        Matrix.diagonal (fun i : Fin n ↦ (Real.sqrt ((2 : ℝ) ^ k)) ^ (i : ℕ)) =
      mersenneSymTridiagMatrix k n := by
  let r : ℝ := Real.sqrt ((2 : ℝ) ^ k)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = (2 : ℝ) ^ k := Real.sq_sqrt (by positivity)
  have hrinv : r⁻¹ * r = 1 := inv_mul_cancel₀ hr_ne
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mersenneTridiagMatrix_apply,
    mersenneSymTridiagMatrix_def, Matrix.tridiagonalMatrix_apply]
  change r⁻¹ ^ (i : ℕ) * _ * r ^ (j : ℕ) = _
  by_cases hij : (i : ℕ) = j
  · simp only [hij, ↓reduceIte]
    have hpow : r⁻¹ ^ (j : ℕ) * r ^ (j : ℕ) = 1 := by rw [← mul_pow, hrinv, one_pow]
    linear_combination ((2 : ℝ) ^ k + 1) * hpow
  · by_cases hsup : (i : ℕ) + 1 = j
    · simp only [hij, hsup, ↓reduceIte, mul_one]
      rw [← hsup, pow_succ]
      have hpow : r⁻¹ ^ (i : ℕ) * r ^ (i : ℕ) = 1 := by rw [← mul_pow, hrinv, one_pow]
      linear_combination r * hpow
    · by_cases hsub : (i : ℕ) = (j : ℕ) + 1
      · have h1 : (j : ℕ) + 1 ≠ j := by omega
        have h2 : (j : ℕ) + 1 + 1 ≠ j := by omega
        simp only [hsub, h1, h2, ↓reduceIte]
        change r⁻¹ ^ ((j : ℕ) + 1) * (2 : ℝ) ^ k * r ^ (j : ℕ) = r
        rw [pow_succ, ← hr_sq]
        have hpow : r⁻¹ ^ (j : ℕ) * r ^ (j : ℕ) = 1 := by rw [← mul_pow, hrinv, one_pow]
        calc
          (r⁻¹ ^ (j : ℕ) * r⁻¹) * r ^ 2 * r ^ (j : ℕ)
            = (r⁻¹ ^ (j : ℕ) * r ^ (j : ℕ)) * (r⁻¹ * r) * r := by ring
          _ = r := by rw [hpow, hrinv]; ring
      · simp [hij, hsup, hsub]

/-- Characteristic polynomial equality `(mersenneTridiagMatrix ℝ k n).charpoly =`
`(mersenneSymTridiagMatrix k n).charpoly`. -/
theorem charpoly_mersenneTridiagMatrix_eq_sym (k n : ℕ) :
    (mersenneTridiagMatrix ℝ k n).charpoly = (mersenneSymTridiagMatrix k n).charpoly := by
  let r : ℝ := Real.sqrt ((2 : ℝ) ^ k)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ r⁻¹ ^ (i : ℕ)
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ r ^ (i : ℕ)
  have hmul : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin n) (α := ℝ) using 2
    ext i
    rw [← mul_pow, mul_inv_cancel₀ hr_ne, one_pow]
  rw [← diagonal_mul_mersenneTridiagMatrix_mul_diagonal k n]
  change (mersenneTridiagMatrix ℝ k n).charpoly = (D * mersenneTridiagMatrix ℝ k n * Dinv).charpoly
  rw [mul_assoc, Matrix.charpoly_mul_comm D, mul_assoc, hmul, mul_one]

/-- The characteristic polynomial of `V_n` splits completely into linear factors over `ℝ`. -/
theorem splits_charpoly_mersenneTridiagMatrix (k n : ℕ) :
    (mersenneTridiagMatrix ℝ k n).charpoly.Splits := by
  rw [charpoly_mersenneTridiagMatrix_eq_sym]
  exact (isHermitian_mersenneSymTridiagMatrix k n).splits_charpoly

/-- `V_n` has `n` real eigenvalues counted with algebraic multiplicity. -/
theorem card_roots_charpoly_mersenneTridiagMatrix (k n : ℕ) :
    (mersenneTridiagMatrix ℝ k n).charpoly.roots.card = n := by
  rw [(splits_charpoly_mersenneTridiagMatrix k n).natDegree_eq_card_roots.symm,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Product of the `n` eigenvalues of `V_n` equals `M_{n+1}^{(k)}` for `k ≥ 1`. -/
theorem prod_roots_charpoly_mersenneTridiagMatrix {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (mersenneTridiagMatrix ℝ k n).charpoly.roots.prod =
      (higherOrderMersenne k (n + 1) : ℝ) := by
  rw [← Matrix.det_eq_prod_roots_charpoly_of_splits (splits_charpoly_mersenneTridiagMatrix k n),
    det_mersenneTridiagMatrix hk n]

/-- Sum of the `n` eigenvalues of `V_n` equals `n * (2^k + 1)`. -/
theorem sum_roots_charpoly_mersenneTridiagMatrix (k n : ℕ) :
    (mersenneTridiagMatrix ℝ k n).charpoly.roots.sum =
      (n : ℝ) * ((2 : ℝ) ^ k + 1) := by
  rw [← Matrix.trace_eq_sum_roots_charpoly_of_splits (splits_charpoly_mersenneTridiagMatrix k n),
    trace_mersenneTridiagMatrix]

/-- Every root of the characteristic polynomial of `V_n` is strictly positive (`0 < μ`). -/
theorem pos_of_mem_roots_charpoly_mersenneTridiagMatrix {k n : ℕ} {μ : ℝ}
    (hμ : μ ∈ (mersenneTridiagMatrix ℝ k n).charpoly.roots) :
    0 < μ := by
  rw [charpoly_mersenneTridiagMatrix_eq_sym] at hμ
  have hposDef := posDef_mersenneSymTridiagMatrix k n
  rw [hposDef.1.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hμ
  obtain ⟨i, _, rfl⟩ := hμ
  simpa using hposDef.eigenvalues_pos i

/-- Every real eigenvalue `μ` of `V_n` is strictly positive (`0 < μ`). -/
theorem pos_of_hasEigenvalue_mersenneTridiagMatrix {k n : ℕ} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (mersenneTridiagMatrix ℝ k n)) μ) :
    0 < μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin'] at hμ
  have hmem : μ ∈ (mersenneTridiagMatrix ℝ k n).charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hμ
  exact pos_of_mem_roots_charpoly_mersenneTridiagMatrix hmem

end TridiagonalMatrix

end Papers.arxiv_2307_08073
