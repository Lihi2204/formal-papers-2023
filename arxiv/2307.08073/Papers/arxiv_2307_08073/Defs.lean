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

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Combinatorics.Enumerative.BinomialTransform.Basic
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.NumberTheory.LucasLehmer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Higher-Order Mersenne Numbers and Binomial Transforms

This module defines the canonical mathematical objects studied in
*The sequence of higher order Mersenne numbers and associated binomial transforms*
(`arXiv:2307.08073`) using shared carriers from `Mathlib` and `PaperLib`:
classical Mersenne numbers (`mersenne` from `Mathlib.NumberTheory.LucasLehmer`),
Mersenne–Lucas numbers, higher-order Mersenne numbers `higherOrderMersenne`,
higher-order Jacobsthal and Jacobsthal–Lucas numbers, the discrete binomial transform
`higherOrderMersenneBinomial` (bridged to `Combinatorics.binomialTransform`), and the
generator and tridiagonal matrices `mersenneGenMatrix` and `mersenneTridiagMatrix`
(bridged to `Matrix.tridiagonalMatrix`).

## Main declarations

- `Papers.arxiv_2307_08073.mersenneLucas`: the Mersenne–Lucas sequence `m_n = 2 ^ n + 1`.
- `Papers.arxiv_2307_08073.higherOrderMersenne`: higher-order Mersenne numbers
  `M_n^{(k)} = M_{k * n} / M_k`.
- `Papers.arxiv_2307_08073.higherOrderJacobsthal`: higher-order Jacobsthal numbers `J_n^{(k)}`.
- `Papers.arxiv_2307_08073.higherOrderJacobsthalLucas`: higher-order Jacobsthal–Lucas
  numbers `j_n^{(k)}`.
- `Papers.arxiv_2307_08073.higherOrderMersenneBinomial`: binomial transform `b_{k, n}` of
  `M_n^{(k)}`.
- `Papers.arxiv_2307_08073.mersenneGenMatrix`: generator matrix `U` for `M_n^{(k)}`.
- `Papers.arxiv_2307_08073.mersenneTridiagMatrix`: tridiagonal matrix `V_n` for `M_{n+1}^{(k)}`.

## Source correspondence

- `main.tex` (`arXiv:2307.08073`):
  - Equations (1.1)–(1.2) (L71–82): `mersenne`, `mersenneLucas`, and their
    `LinearRecurrence.lucasU`/`lucasV` bridges.
  - Theorem 2.5 (L146–148): `mersenne_dvd_mersenne_mul`.
  - Definition 2.1 (Eq. (2.2), L165–170): `higherOrderMersenne` and basic API.
  - Equations (2.6), (2.9), and (2.10) (L221–223, L366–378): `higherOrderMersenne_binet`,
    `higherOrderJacobsthal`, `higherOrderJacobsthalLucas`.
  - Equation (2.11) (L499–501): `higherOrderMersenneBinomial`.
  - Section 3 matrices `U` (L614–618) and `V_n` (L687–695): `mersenneGenMatrix` and
    `mersenneTridiagMatrix`.

## Formalization notes

See `README.md#formalization-notes` for statement notes on downstream identities.
-/

public section

namespace Papers.arxiv_2307_08073

section ClassicalMersenne

/-- Cast of the classical Mersenne number `mersenne n = 2 ^ n - 1` into any ring `R`. -/
theorem cast_mersenne_eq {R : Type*} [Ring R] (n : ℕ) :
    (mersenne n : R) = (2 : R) ^ n - 1 := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [mersenne]
  have hcast := congrArg (Nat.cast (R := R)) (Nat.sub_add_cancel h1)
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hcast
  exact eq_sub_of_add_eq hcast

/-- Every classical Mersenne number `mersenne n` satisfies the two-step recurrence
`M_{n+2} = 3 * M_{n+1} - 2 * M_n` in any commutative ring `R`. -/
theorem cast_mersenne_add_two {R : Type*} [CommRing R] (n : ℕ) :
    (mersenne (n + 2) : R) = 3 * (mersenne (n + 1) : R) - 2 * (mersenne n : R) := by
  simp only [cast_mersenne_eq]
  ring

/-- Over any commutative ring `R`, `(mersenne n : R)` coincides with the Lucas sequence
`LinearRecurrence.lucasU 3 2 n`. -/
theorem cast_mersenne_eq_lucasU {R : Type*} [CommRing R] (n : ℕ) :
    (mersenne n : R) = LinearRecurrence.lucasU 3 2 n := by
  have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (2 : R) (1 : R) n
  rw [show (2 : R) - 1 = 1 by ring, one_mul, show (2 : R) + 1 = 3 by ring,
    show (2 : R) * 1 = 2 by ring, one_pow] at h
  rw [cast_mersenne_eq, h]

/-- Over any commutative ring `R`, `(mersenne n : R)` is a solution of
`LinearRecurrence.orderTwo 3 2`. -/
theorem isSolution_mersenne {R : Type*} [CommRing R] :
    (LinearRecurrence.orderTwo (3 : R) 2).IsSolution (fun n ↦ (mersenne n : R)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  exact cast_mersenne_add_two

/-- The Mersenne–Lucas sequence `m_n = 2 ^ n + 1` on `ℕ`. -/
def mersenneLucas (n : ℕ) : ℕ := 2 ^ n + 1

/-- Definitional equation for `mersenneLucas`. -/
theorem mersenneLucas_def : mersenneLucas = fun n ↦ 2 ^ n + 1 := by
  rfl

/-- Application equation for `mersenneLucas`. -/
@[simp, grind =]
theorem mersenneLucas_apply (n : ℕ) : mersenneLucas n = 2 ^ n + 1 := by
  rfl

/-- Base value `mersenneLucas 0 = 2`. -/
theorem mersenneLucas_zero : mersenneLucas 0 = 2 := by
  rfl

/-- Base value `mersenneLucas 1 = 3`. -/
theorem mersenneLucas_one : mersenneLucas 1 = 3 := by
  rfl

/-- Positivity of `mersenneLucas n`. -/
theorem mersenneLucas_pos (n : ℕ) : 0 < mersenneLucas n := by
  simp [mersenneLucas_apply]

/-- Cast of `mersenneLucas n` into any semiring `R`. -/
theorem cast_mersenneLucas_eq {R : Type*} [Semiring R] (n : ℕ) :
    (mersenneLucas n : R) = (2 : R) ^ n + 1 := by
  simp [mersenneLucas_apply]

/-- Every Mersenne–Lucas number satisfies `m_{n+2} = 3 * m_{n+1} - 2 * m_n` in any
commutative ring `R`. -/
theorem cast_mersenneLucas_add_two {R : Type*} [CommRing R] (n : ℕ) :
    (mersenneLucas (n + 2) : R) =
      3 * (mersenneLucas (n + 1) : R) - 2 * (mersenneLucas n : R) := by
  simp only [cast_mersenneLucas_eq]
  ring

/-- Over any commutative ring `R`, `(mersenneLucas n : R)` coincides with the companion Lucas
sequence `LinearRecurrence.lucasV 3 2 n`. -/
theorem cast_mersenneLucas_eq_lucasV {R : Type*} [CommRing R] (n : ℕ) :
    (mersenneLucas n : R) = LinearRecurrence.lucasV 3 2 n := by
  have h := LinearRecurrence.lucasV_eq_add_pow (2 : R) (1 : R) n
  rw [show (2 : R) + 1 = 3 by ring, show (2 : R) * 1 = 2 by ring, one_pow] at h
  rw [cast_mersenneLucas_eq, h]

/-- Over any commutative ring `R`, `(mersenneLucas n : R)` is a solution of
`LinearRecurrence.orderTwo 3 2`. -/
theorem isSolution_mersenneLucas {R : Type*} [CommRing R] :
    (LinearRecurrence.orderTwo (3 : R) 2).IsSolution (fun n ↦ (mersenneLucas n : R)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  exact cast_mersenneLucas_add_two

end ClassicalMersenne

section HigherOrderMersenne

/-- For all `k, n : ℕ`, `mersenne k` divides `mersenne (k * n)`. -/
theorem mersenne_dvd_mersenne_mul (k n : ℕ) : mersenne k ∣ mersenne (k * n) := by
  have hdvd_int : (mersenne k : ℤ) ∣ (mersenne (k * n) : ℤ) := by
    rw [cast_mersenne_eq, cast_mersenne_eq, pow_mul]
    simpa [one_pow] using sub_dvd_pow_sub_pow ((2 : ℤ) ^ k) (1 : ℤ) n
  exact Int.ofNat_dvd.mp hdvd_int

/-- The `n`-th higher-order Mersenne number of order `k`, defined as `M_n^{(k)} = M_{kn} / M_k`.
For `k ≥ 1`, this is an exact integer quotient since `M_k ∣ M_{kn}`. -/
def higherOrderMersenne (k n : ℕ) : ℕ :=
  mersenne (k * n) / mersenne k

/-- Definitional equation for `higherOrderMersenne`. -/
theorem higherOrderMersenne_def (k n : ℕ) :
    higherOrderMersenne k n = mersenne (k * n) / mersenne k := by
  rfl

/-- Exact product relation `M_n^{(k)} * M_k = M_{kn}` for all `k, n`. -/
theorem higherOrderMersenne_mul_mersenne (k n : ℕ) :
    higherOrderMersenne k n * mersenne k = mersenne (k * n) := by
  rw [higherOrderMersenne_def]
  exact Nat.div_mul_cancel (mersenne_dvd_mersenne_mul k n)

/-- Initial value `M_0^{(k)} = 0` for all `k`. -/
@[simp]
theorem higherOrderMersenne_zero (k : ℕ) : higherOrderMersenne k 0 = 0 := by
  simp [higherOrderMersenne_def, mersenne_zero]

/-- Initial value `M_1^{(k)} = 1` for all `k ≥ 1`. -/
@[simp]
theorem higherOrderMersenne_one {k : ℕ} (hk : 1 ≤ k) : higherOrderMersenne k 1 = 1 := by
  have hpos : 0 < mersenne k := mersenne_pos.mpr hk
  rw [higherOrderMersenne_def, mul_one, Nat.div_self hpos]

/-- Value at `n = 2`: `M_2^{(k)} = 2 ^ k + 1` for all `k ≥ 1`. -/
theorem higherOrderMersenne_two {k : ℕ} (hk : 1 ≤ k) : higherOrderMersenne k 2 = 2 ^ k + 1 := by
  have hpos : 0 < mersenne k := mersenne_pos.mpr hk
  have hmul : (2 ^ k + 1) * mersenne k = mersenne (k * 2) := by
    zify
    simp only [cast_mersenne_eq]
    rw [pow_mul]
    ring
  exact Nat.div_eq_of_eq_mul_left hpos hmul.symm

/-- First-order inhomogeneous recurrence `M_{n+1}^{(k)} = 2 ^ k * M_n^{(k)} + 1` for `k ≥ 1`. -/
theorem higherOrderMersenne_succ {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    higherOrderMersenne k (n + 1) = 2 ^ k * higherOrderMersenne k n + 1 := by
  have hpos : 0 < mersenne k := mersenne_pos.mpr hk
  have hmul : (2 ^ k * higherOrderMersenne k n + 1) * mersenne k = mersenne (k * (n + 1)) := by
    zify
    have hmz : (higherOrderMersenne k n : ℤ) * (mersenne k : ℤ) = (mersenne (k * n) : ℤ) := by
      exact_mod_cast higherOrderMersenne_mul_mersenne k n
    calc
      ((2 : ℤ) ^ k * (higherOrderMersenne k n : ℤ) + 1) * (mersenne k : ℤ)
        = (2 : ℤ) ^ k * ((higherOrderMersenne k n : ℤ) * (mersenne k : ℤ)) +
            (mersenne k : ℤ) := by ring
      _ = (2 : ℤ) ^ k * (mersenne (k * n) : ℤ) + (mersenne k : ℤ) := by rw [hmz]
      _ = (2 : ℤ) ^ k * ((2 : ℤ) ^ (k * n) - 1) + ((2 : ℤ) ^ k - 1) := by
            simp only [cast_mersenne_eq]
      _ = (2 : ℤ) ^ (k * (n + 1)) - 1 := by
            rw [mul_add, mul_one, pow_add]
            ring
      _ = (mersenne (k * (n + 1)) : ℤ) := by simp only [cast_mersenne_eq]
  exact Nat.div_eq_of_eq_mul_left hpos hmul.symm

/-- Closed geometric-sum expression `M_n^{(k)} = ∑ i < n, (2^k)^i` in any semiring `R`
for `k ≥ 1`. -/
theorem cast_higherOrderMersenne_eq_sum_range {R : Type*} [Semiring R] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (higherOrderMersenne k n : R) = ∑ i ∈ Finset.range n, ((2 : R) ^ k) ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [higherOrderMersenne_succ hk n, Finset.sum_range_succ', pow_zero, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ih, Finset.mul_sum]
    simp_rw [← pow_succ']

/-- Positivity `0 < M_n^{(k)}` for `k ≥ 1` and `n ≥ 1`. -/
theorem higherOrderMersenne_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    0 < higherOrderMersenne k n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [higherOrderMersenne_succ hk m]
  exact Nat.succ_pos _

/-- Homogeneous order-two recurrence on `ℕ` (written without truncated subtraction):
`M_{n+2}^{(k)} + 2^k * M_n^{(k)} = (2^k + 1) * M_{n+1}^{(k)}`. -/
theorem higherOrderMersenne_add_two_nat {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    higherOrderMersenne k (n + 2) + 2 ^ k * higherOrderMersenne k n =
      (2 ^ k + 1) * higherOrderMersenne k (n + 1) := by
  rw [higherOrderMersenne_succ hk (n + 1), higherOrderMersenne_succ hk n]
  ring

/-- Order-two linear recurrence `M_{n+2}^{(k)} = (2^k + 1) * M_{n+1}^{(k)} - 2^k * M_n^{(k)}`
in any commutative ring `R` for `k ≥ 1`. -/
theorem cast_higherOrderMersenne_add_two {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (higherOrderMersenne k (n + 2) : R) =
      ((2 : R) ^ k + 1) * (higherOrderMersenne k (n + 1) : R) -
        (2 : R) ^ k * (higherOrderMersenne k n : R) := by
  have h := congrArg (Nat.cast (R := R)) (higherOrderMersenne_add_two_nat hk n)
  push_cast at h
  exact eq_sub_of_add_eq h

/-- Over any commutative ring `R` and `k ≥ 1`, `(higherOrderMersenne k n : R)` coincides with the
Lucas sequence `LinearRecurrence.lucasU ((2 : R) ^ k + 1) ((2 : R) ^ k) n`. -/
theorem cast_higherOrderMersenne_eq_lucasU {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (higherOrderMersenne k n : R) = LinearRecurrence.lucasU ((2 : R) ^ k + 1) ((2 : R) ^ k) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [higherOrderMersenne_one hk]
  | more n ih0 ih1 =>
    rw [cast_higherOrderMersenne_add_two hk n, LinearRecurrence.lucasU_add_two, ih0, ih1]

/-- Over any commutative ring `R` and `k ≥ 1`, `(higherOrderMersenne k · : ℕ → R)` solves
`LinearRecurrence.orderTwo ((2 : R) ^ k + 1) ((2 : R) ^ k)`. -/
theorem isSolution_higherOrderMersenne {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (LinearRecurrence.orderTwo ((2 : R) ^ k + 1) ((2 : R) ^ k)).IsSolution
      (fun n ↦ (higherOrderMersenne k n : R)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  exact cast_higherOrderMersenne_add_two hk

/-- Cleared-denominator Binet identity `((2 : R)^k - 1) * M_n^{(k)} = ((2 : R)^k)^n - 1`
in any ring `R`. -/
theorem mul_cast_higherOrderMersenne_eq {R : Type*} [Ring R] (k n : ℕ) :
    ((2 : R) ^ k - 1) * (higherOrderMersenne k n : R) = ((2 : R) ^ k) ^ n - 1 := by
  have hm := higherOrderMersenne_mul_mersenne k n
  have hcast := congrArg (Nat.cast (R := R)) (mul_comm (mersenne k) (higherOrderMersenne k n) ▸ hm)
  rw [Nat.cast_mul] at hcast
  rw [cast_mersenne_eq, cast_mersenne_eq, pow_mul] at hcast
  exact hcast

/-- In any characteristic-zero ring `R` with `1 ≤ k`, `(2 : R) ^ k - 1 ≠ 0`. -/
theorem two_pow_sub_one_ne_zero {R : Type*} [Ring R] [CharZero R] {k : ℕ} (hk : 1 ≤ k) :
    (2 : R) ^ k - 1 ≠ 0 := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ k - 1 := by
    have hle : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
      calc
        (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℤ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hne : ((2 : ℤ) ^ k - 1 : ℤ) ≠ 0 := ne_of_gt hpos
  have hcast : (((2 : ℤ) ^ k - 1 : ℤ) : R) = (2 : R) ^ k - 1 := by push_cast; ring
  rw [← hcast]
  exact Int.cast_ne_zero.mpr hne

/-- Binet's formula for higher-order Mersenne numbers over any characteristic-zero field `K`:
`M_n^{(k)} = ((2^k)^n - 1) / (2^k - 1)` for `k ≥ 1`. -/
theorem higherOrderMersenne_binet {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (higherOrderMersenne k n : K) = (((2 : K) ^ k) ^ n - 1) / ((2 : K) ^ k - 1) := by
  rw [eq_div_iff (two_pow_sub_one_ne_zero hk), mul_comm]
  exact mul_cast_higherOrderMersenne_eq k n

/-- Over any characteristic-zero field `K` and `k ≥ 1`, `(higherOrderMersenne k n : K)` equals
the exact field quotient `(mersenne (k * n) : K) / (mersenne k : K)`. -/
theorem cast_higherOrderMersenne_eq_div {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (higherOrderMersenne k n : K) = (mersenne (k * n) : K) / (mersenne k : K) := by
  have hm_ne : (mersenne k : K) ≠ 0 := by
    rw [cast_mersenne_eq]
    exact two_pow_sub_one_ne_zero hk
  rw [eq_div_iff hm_ne]
  exact_mod_cast higherOrderMersenne_mul_mersenne k n

/-- Multiplication-by-order reduction `M_{m}^{(k)} = M_{k * m} / M_k` relation:
`(2^k + 1) * M_n^{(2k)} = M_{2n}^{(k)}` in any semiring `R`. -/
theorem mersenneLucas_mul_higherOrderMersenne_two_mul {R : Type*} [Semiring R] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (mersenneLucas k : R) * (higherOrderMersenne (2 * k) n : R) =
      (higherOrderMersenne k (2 * n) : R) := by
  have hpos : 0 < mersenne k := mersenne_pos.mpr hk
  have hnat : mersenneLucas k * higherOrderMersenne (2 * k) n = higherOrderMersenne k (2 * n) := by
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    have hm1 := higherOrderMersenne_mul_mersenne (2 * k) n
    have hm2 := higherOrderMersenne_mul_mersenne k (2 * n)
    have hm3 : mersenneLucas k * mersenne k = mersenne (2 * k) := by
      zify
      simp only [cast_mersenne_eq, cast_mersenneLucas_eq]
      rw [mul_comm 2 k, pow_mul]
      ring
    calc
      mersenneLucas k * higherOrderMersenne (2 * k) n * mersenne k
        = higherOrderMersenne (2 * k) n * (mersenneLucas k * mersenne k) := by ring
      _ = higherOrderMersenne (2 * k) n * mersenne (2 * k) := by rw [hm3]
      _ = mersenne (2 * k * n) := hm1
      _ = mersenne (k * (2 * n)) := congrArg mersenne (by ring)
      _ = higherOrderMersenne k (2 * n) * mersenne k := hm2.symm
  have hcast := congrArg (Nat.cast (R := R)) hnat
  rw [Nat.cast_mul] at hcast
  exact hcast

end HigherOrderMersenne

section HigherOrderJacobsthal

/-- Higher-order Jacobsthal number `J_n^{(k)} = ((2^k)^n - ((-1)^k)^n) / (2^k - (-1)^k)`
over a field `K`. -/
def higherOrderJacobsthal (K : Type*) [Field K] (k n : ℕ) : K :=
  (((2 : K) ^ k) ^ n - ((-1 : K) ^ k) ^ n) / ((2 : K) ^ k - (-1 : K) ^ k)

/-- Definitional equation for `higherOrderJacobsthal`. -/
theorem higherOrderJacobsthal_def (K : Type*) [Field K] (k n : ℕ) :
    higherOrderJacobsthal K k n =
      (((2 : K) ^ k) ^ n - ((-1 : K) ^ k) ^ n) / ((2 : K) ^ k - (-1 : K) ^ k) := by
  rfl

/-- Application equation for `higherOrderJacobsthal`. -/
@[simp, grind =]
theorem higherOrderJacobsthal_apply (K : Type*) [Field K] (k n : ℕ) :
    higherOrderJacobsthal K k n =
      (((2 : K) ^ k) ^ n - ((-1 : K) ^ k) ^ n) / ((2 : K) ^ k - (-1 : K) ^ k) := by
  rfl

/-- Higher-order Jacobsthal–Lucas number `j_n^{(k)} = ((2^k)^n + ((-1)^k)^n) / (2^k + (-1)^k)`
over a field `K`. -/
def higherOrderJacobsthalLucas (K : Type*) [Field K] (k n : ℕ) : K :=
  (((2 : K) ^ k) ^ n + ((-1 : K) ^ k) ^ n) / ((2 : K) ^ k + (-1 : K) ^ k)

/-- Definitional equation for `higherOrderJacobsthalLucas`. -/
theorem higherOrderJacobsthalLucas_def (K : Type*) [Field K] (k n : ℕ) :
    higherOrderJacobsthalLucas K k n =
      (((2 : K) ^ k) ^ n + ((-1 : K) ^ k) ^ n) / ((2 : K) ^ k + (-1 : K) ^ k) := by
  rfl

/-- Application equation for `higherOrderJacobsthalLucas`. -/
@[simp, grind =]
theorem higherOrderJacobsthalLucas_apply (K : Type*) [Field K] (k n : ℕ) :
    higherOrderJacobsthalLucas K k n =
      (((2 : K) ^ k) ^ n + ((-1 : K) ^ k) ^ n) / ((2 : K) ^ k + (-1 : K) ^ k) := by
  rfl

/-- In any characteristic-zero ring `R` with `1 ≤ k`, `(2 : R) ^ k - (-1 : R) ^ k ≠ 0`. -/
theorem two_pow_sub_neg_one_pow_ne_zero {R : Type*} [Ring R] [CharZero R] {k : ℕ} (hk : 1 ≤ k) :
    (2 : R) ^ k - (-1 : R) ^ k ≠ 0 := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ k - (-1 : ℤ) ^ k := by
    have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
      calc
        (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℤ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h1 : (-1 : ℤ) ^ k ≤ 1 := by
      rcases neg_one_pow_eq_or (R := ℤ) k with h | h <;> simp [h]
    linarith
  have hne : ((2 : ℤ) ^ k - (-1 : ℤ) ^ k : ℤ) ≠ 0 := ne_of_gt hpos
  have hcast : (((2 : ℤ) ^ k - (-1 : ℤ) ^ k : ℤ) : R) = (2 : R) ^ k - (-1 : R) ^ k := by
    push_cast; ring
  rw [← hcast]
  exact Int.cast_ne_zero.mpr hne

/-- In any characteristic-zero ring `R` with `1 ≤ k`, `(2 : R) ^ k + (-1 : R) ^ k ≠ 0`. -/
theorem two_pow_add_neg_one_pow_ne_zero {R : Type*} [Ring R] [CharZero R] {k : ℕ} (hk : 1 ≤ k) :
    (2 : R) ^ k + (-1 : R) ^ k ≠ 0 := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ k + (-1 : ℤ) ^ k := by
    have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
      calc
        (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℤ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h1 : (-1 : ℤ) ≤ (-1 : ℤ) ^ k := by
      rcases neg_one_pow_eq_or (R := ℤ) k with h | h <;> simp [h]
    linarith
  have hne : ((2 : ℤ) ^ k + (-1 : ℤ) ^ k : ℤ) ≠ 0 := ne_of_gt hpos
  have hcast : (((2 : ℤ) ^ k + (-1 : ℤ) ^ k : ℤ) : R) = (2 : R) ^ k + (-1 : R) ^ k := by
    push_cast; ring
  rw [← hcast]
  exact Int.cast_ne_zero.mpr hne

/-- Over any characteristic-zero field `K` and `k ≥ 1`, `higherOrderJacobsthal K k n` coincides
with `LinearRecurrence.lucasU ((2 : K)^k + (-1 : K)^k) ((2 : K)^k * (-1 : K)^k) n`. -/
theorem higherOrderJacobsthal_eq_lucasU {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    higherOrderJacobsthal K k n =
      LinearRecurrence.lucasU ((2 : K) ^ k + (-1 : K) ^ k) ((2 : K) ^ k * (-1 : K) ^ k) n := by
  rw [higherOrderJacobsthal_apply, div_eq_iff (two_pow_sub_neg_one_pow_ne_zero hk), mul_comm]
  exact (LinearRecurrence.sub_mul_lucasU_eq_sub_pow ((2 : K) ^ k) ((-1 : K) ^ k) n).symm

/-- Cleared-denominator Lucas-sequence expression for `higherOrderJacobsthalLucas`:
`((2 : K)^k + (-1 : K)^k) * j_n^{(k)} = lucasV ((2 : K)^k + (-1 : K)^k) ((2 : K)^k * (-1 : K)^k) n`.
-/
theorem mul_higherOrderJacobsthalLucas_eq_lucasV {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    ((2 : K) ^ k + (-1 : K) ^ k) * higherOrderJacobsthalLucas K k n =
      LinearRecurrence.lucasV ((2 : K) ^ k + (-1 : K) ^ k) ((2 : K) ^ k * (-1 : K) ^ k) n := by
  rw [higherOrderJacobsthalLucas_apply, mul_div_cancel₀ _ (two_pow_add_neg_one_pow_ne_zero hk),
    LinearRecurrence.lucasV_eq_add_pow]

end HigherOrderJacobsthal

section BinomialTransform

open PaperLib

/-- The binomial transform `b_{k, n} = ∑ i=0..n, C(n, i) * M_i^{(k)}` of the higher-order
Mersenne sequence. -/
def higherOrderMersenneBinomial (k n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), n.choose i * higherOrderMersenne k i

/-- Definitional equation for `higherOrderMersenneBinomial`. -/
theorem higherOrderMersenneBinomial_def (k : ℕ) :
    higherOrderMersenneBinomial k =
      fun n ↦ ∑ i ∈ Finset.range (n + 1), n.choose i * higherOrderMersenne k i := by
  rfl

/-- Application equation for `higherOrderMersenneBinomial`. -/
@[simp, grind =]
theorem higherOrderMersenneBinomial_apply (k n : ℕ) :
    higherOrderMersenneBinomial k n =
      ∑ i ∈ Finset.range (n + 1), n.choose i * higherOrderMersenne k i := by
  rfl

/-- Over any commutative ring `R`, `(higherOrderMersenneBinomial k n : R)` coincides with the
shared `Combinatorics.binomialTransform` applied to `i ↦ (higherOrderMersenne k i : R)`. -/
theorem cast_higherOrderMersenneBinomial_eq_binomialTransform {R : Type*} [CommRing R] (k n : ℕ) :
    (higherOrderMersenneBinomial k n : R) =
      Combinatorics.binomialTransform (fun i ↦ (higherOrderMersenne k i : R)) n := by
  simp [higherOrderMersenneBinomial_apply, Combinatorics.binomialTransform_apply]

/-- Initial condition `b_{k, 0} = 0`. -/
theorem higherOrderMersenneBinomial_zero (k : ℕ) : higherOrderMersenneBinomial k 0 = 0 := by
  simp [higherOrderMersenneBinomial_apply]

/-- Initial condition `b_{k, 1} = 1` for `k ≥ 1`. -/
theorem higherOrderMersenneBinomial_one {k : ℕ} (hk : 1 ≤ k) :
    higherOrderMersenneBinomial k 1 = 1 := by
  simp [higherOrderMersenneBinomial_apply, Finset.sum_range_succ, higherOrderMersenne_one hk]

end BinomialTransform

section Matrices

/-- Generator `2 × 2` matrix `U = [[0, 1], [-2^k, 2^k + 1]]` for the higher-order Mersenne
sequence over a ring `R`. -/
def mersenneGenMatrix (R : Type*) [Ring R] (k : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -((2 : R) ^ k)
    | 1, 1 => (2 : R) ^ k + 1

/-- Definitional equation for `mersenneGenMatrix`. -/
theorem mersenneGenMatrix_def (R : Type*) [Ring R] (k : ℕ) :
    mersenneGenMatrix R k =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -((2 : R) ^ k)
        | 1, 1 => (2 : R) ^ k + 1 := by
  rfl

/-- Entry `(0, 0)` of `mersenneGenMatrix R k` is `0`. -/
@[simp]
theorem mersenneGenMatrix_zero_zero (R : Type*) [Ring R] (k : ℕ) :
    mersenneGenMatrix R k 0 0 = 0 := by
  rfl

/-- Entry `(0, 1)` of `mersenneGenMatrix R k` is `1`. -/
@[simp]
theorem mersenneGenMatrix_zero_one (R : Type*) [Ring R] (k : ℕ) :
    mersenneGenMatrix R k 0 1 = 1 := by
  rfl

/-- Entry `(1, 0)` of `mersenneGenMatrix R k` is `-(2 ^ k)`. -/
@[simp]
theorem mersenneGenMatrix_one_zero (R : Type*) [Ring R] (k : ℕ) :
    mersenneGenMatrix R k 1 0 = -((2 : R) ^ k) := by
  rfl

/-- Entry `(1, 1)` of `mersenneGenMatrix R k` is `2 ^ k + 1`. -/
@[simp]
theorem mersenneGenMatrix_one_one (R : Type*) [Ring R] (k : ℕ) :
    mersenneGenMatrix R k 1 1 = (2 : R) ^ k + 1 := by
  rfl

/-- Determinant of the generator matrix `mersenneGenMatrix R k` equals `2 ^ k`. -/
theorem det_mersenneGenMatrix {R : Type*} [CommRing R] (k : ℕ) :
    (mersenneGenMatrix R k).det = (2 : R) ^ k := by
  rw [Matrix.det_fin_two]
  simp

/-- Trace of the generator matrix `mersenneGenMatrix R k` equals `2 ^ k + 1`. -/
theorem trace_mersenneGenMatrix {R : Type*} [Ring R] (k : ℕ) :
    (mersenneGenMatrix R k).trace = (2 : R) ^ k + 1 := by
  rw [Matrix.trace_fin_two]
  simp

/-- The `n × n` tridiagonal matrix `V_n` associated with the higher-order Mersenne sequence
`M_n^{(k)}`, with main diagonal `2 ^ k + 1`, superdiagonal `1`, and subdiagonal `2 ^ k`, built
on `Matrix.tridiagonalMatrix`. -/
def mersenneTridiagMatrix (R : Type*) [Ring R] (k n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.tridiagonalMatrix (fun _ ↦ (2 : R) ^ k) (fun _ ↦ (2 : R) ^ k + 1) (fun _ ↦ 1) n

/-- Definitional equation for `mersenneTridiagMatrix`. -/
theorem mersenneTridiagMatrix_def (R : Type*) [Ring R] (k n : ℕ) :
    mersenneTridiagMatrix R k n =
      Matrix.tridiagonalMatrix (fun _ ↦ (2 : R) ^ k) (fun _ ↦ (2 : R) ^ k + 1) (fun _ ↦ 1) n := by
  rfl

/-- Entry evaluation lemma for `mersenneTridiagMatrix`. -/
@[simp, grind =]
theorem mersenneTridiagMatrix_apply (R : Type*) [Ring R] (k : ℕ) {n : ℕ} (i j : Fin n) :
    mersenneTridiagMatrix R k n i j =
      if (i : ℕ) = j then (2 : R) ^ k + 1
      else if (i : ℕ) + 1 = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then (2 : R) ^ k
      else 0 := by
  rw [mersenneTridiagMatrix_def, Matrix.tridiagonalMatrix_apply]

/-- For `k ≥ 1` and `n ≥ 1`, the `(0, 0)` entry of `V_n` equals `M_2^{(k)} = 2^k + 1`. -/
theorem mersenneTridiagMatrix_zero_zero (R : Type*) [Ring R] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    mersenneTridiagMatrix R k n ⟨0, hn⟩ ⟨0, hn⟩ = (higherOrderMersenne k 2 : R) := by
  rw [mersenneTridiagMatrix_apply, higherOrderMersenne_two hk]
  simp

/-- For `k ≥ 1` and `n ≥ 2`, the `(0, 1)` entry of `V_n` equals `M_1^{(k)} = 1`. -/
theorem mersenneTridiagMatrix_zero_one (R : Type*) [Ring R] {k n : ℕ} (hk : 1 ≤ k)
    (hn : 2 ≤ n) :
    mersenneTridiagMatrix R k n ⟨0, by omega⟩ ⟨1, hn⟩ = (higherOrderMersenne k 1 : R) := by
  rw [mersenneTridiagMatrix_apply, higherOrderMersenne_one hk]
  simp

/-- For `k ≥ 1`, `mersenneTridiagMatrix R k n` coincides with the tridiagonal matrix whose first
row has diagonal entry `M_2^{(k)}` and superdiagonal entry `M_1^{(k)}` and whose subsequent rows
have `(2^k, 2^k + 1, 1)`. -/
theorem mersenneTridiagMatrix_eq_firstRow_mersenne (R : Type*) [Ring R] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    mersenneTridiagMatrix R k n =
      Matrix.tridiagonalMatrix
        (fun _ ↦ (2 : R) ^ k)
        (fun i ↦ if i = 0 then (higherOrderMersenne k 2 : R) else (2 : R) ^ k + 1)
        (fun i ↦ if i = 0 then (higherOrderMersenne k 1 : R) else 1) n := by
  ext i j
  simp [mersenneTridiagMatrix_apply, Matrix.tridiagonalMatrix_apply,
    higherOrderMersenne_two hk, higherOrderMersenne_one hk]

end Matrices

end Papers.arxiv_2307_08073
