module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuuho Tanaka, "On the average hitting times
   of Cay($Z_N,\{+1,+2\}$)", arXiv:2304.02526v2, https://arxiv.org/abs/2304.02526v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.TwoSidedLucas
public import PaperLib.NumberTheory.FibonacciPolynomial.JacobsthalIdentities
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Jacobsthal Sequence and Preliminary Identities (`arXiv:2304.02526`, Section 2)

Paper-level recall of the Jacobsthal sequence $(J_n)_{n \ge 0}$ via the canonical shared carrier
`Nat.jacobsthal` (`PaperLib.NumberTheory.FibonacciPolynomial.Lucas`) and its identities from
`PaperLib.NumberTheory.FibonacciPolynomial.JacobsthalIdentities`, together with the two-sided
integer-indexed extension via `LinearRecurrence.lucasUZ 1 (-2)` and the Fibonacci four-neighbor
recurrence needed for the undirected walk of Doi et al. (2022).

## Main declarations

* `Papers.«arxiv-2304.02526».jacobsthal`: transparent abbreviation for `Nat.jacobsthal`.
* `Papers.«arxiv-2304.02526».jacobsthalZ`: two-sided integer-indexed Jacobsthal sequence
  `LinearRecurrence.lucasUZ 1 (-2)`.
* `Papers.«arxiv-2304.02526».lucasU_one_neg_two_eq_jacobsthal`: identification with
  `LinearRecurrence.lucasU 1 (-2)`.
* `Papers.«arxiv-2304.02526».jacobsthal_eq_binet`, `jacobsthal_add_one_add`,
  `jacobsthal_add_one_sub_two_mul`, `jacobsthal_add_identity`, `jacobsthalZ_add_identity`:
  classical Jacobsthal equations.
* `Papers.«arxiv-2304.02526».jacobsthal_split`, `sum_two_pow_mul_jacobsthal`,
  `sum_neg_one_pow_mul_jacobsthal`: preliminary lemma (with corrected alternating sum identity).
* `Papers.«arxiv-2304.02526».fib_four_neighbor_identity`, `fib_boundary_identity`: four-step and
  boundary recurrence identities for Fibonacci numbers.

## Source correspondence

* `main.tex` (`arXiv:2304.02526`, Section 2):
  * Line 157: `jacobsthal`.
  * Eq. `\label{j0}` (line 164): `jacobsthal_eq_binet`.
  * Eq. `\label{j1}` (line 165): `jacobsthal_add_one_add`.
  * Eq. `\label{j2}` (line 166): `jacobsthal_add_one_sub_two_mul`.
  * Eq. `\label{j4}` (line 168): `jacobsthal_add_identity`, `jacobsthalZ_add_identity`.
  * Lemma 2.1, eq. `\label{lj1}` (line 174): `jacobsthal_split`.
  * Lemma 2.1, eq. `\label{lj2}` (line 175): `sum_two_pow_mul_jacobsthal`.
  * Lemma 2.1, eq. `\label{lj3}` (line 176): `sum_neg_one_pow_mul_jacobsthal` (corrected).

## Formalization Notes

* In `main.tex` line 176 (`\label{lj3}`), the paper states
  $\sum_{j=1}^n (-1)^{n+j} J_j = \frac{1}{3}(n J_{n-1} - (n - 2) J_n)$, which fails for all
  $n \ge 1$ due to sign and recurrence discrepancies in lines 201–203; the true identity is
  $\frac{1}{3}((n + 2) J_n - 2 n J_{n-1})$, recalled here as `sum_neg_one_pow_mul_jacobsthal`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_02526

open Finset
open scoped BigOperators

/-! ### Definition, basic evaluations, and Lucas-sequence identification -/

/-- The $n$-th Jacobsthal number $J_n$, defined as `Nat.jacobsthal`, with $J_0 = 0$, $J_1 = 1$,
and $J_{n+2} = J_{n+1} + 2 J_n$. -/
abbrev jacobsthal : ℕ → ℕ := Nat.jacobsthal

/-- Recursive unfolding equation for `jacobsthal`. -/
lemma jacobsthal_def (n : ℕ) :
    jacobsthal n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => jacobsthal (n + 1) + 2 * jacobsthal n :=
  Nat.jacobsthal_def n

/-- Initial value $J_0 = 0$. -/
theorem jacobsthal_zero : jacobsthal 0 = 0 := Nat.jacobsthal_zero

/-- Initial value $J_1 = 1$. -/
theorem jacobsthal_one : jacobsthal 1 = 1 := Nat.jacobsthal_one

/-- Two-step recurrence $J_{n+2} = J_{n+1} + 2 J_n$. -/
theorem jacobsthal_add_two (n : ℕ) :
    jacobsthal (n + 2) = jacobsthal (n + 1) + 2 * jacobsthal n :=
  Nat.jacobsthal_add_two n

/-- Evaluation $J_2 = 1$. -/
theorem jacobsthal_two : jacobsthal 2 = 1 := Nat.jacobsthal_two

/-- Evaluation $J_3 = 3$. -/
theorem jacobsthal_three : jacobsthal 3 = 3 := Nat.jacobsthal_three

/-- Positivity $0 < J_n$ for all $n \ge 1$. -/
theorem jacobsthal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < jacobsthal n :=
  Nat.zero_lt_jacobsthal hn

/-- Over any commutative ring $R$, `LinearRecurrence.lucasU (1 : R) (-2) n` equals the cast of
`jacobsthal n`. -/
@[scoped simp]
theorem lucasU_one_neg_two_eq_jacobsthal {R : Type*} [CommRing R] (n : ℕ) :
    LinearRecurrence.lucasU (1 : R) (-2) n = (jacobsthal n : R) :=
  (Nat.cast_jacobsthal_eq_lucasU R n).symm

/-- Two-sided integer-indexed Jacobsthal sequence over a field $K$, realized as the two-sided
Lucas sequence `LinearRecurrence.lucasUZ (1 : K) (-2)`. -/
abbrev jacobsthalZ {K : Type*} [Field K] : ℤ → K :=
  LinearRecurrence.lucasUZ (1 : K) (-2)

/-- For nonnegative indices $n \in \mathbb{N}$, `jacobsthalZ (n : ℤ)` agrees with the cast of
`jacobsthal n`. -/
theorem jacobsthalZ_natCast {K : Type*} [Field K] (n : ℕ) :
    jacobsthalZ (K := K) (n : ℤ) = (jacobsthal n : K) := by
  rw [jacobsthalZ, LinearRecurrence.lucasUZ_natCast, lucasU_one_neg_two_eq_jacobsthal]

/-! ### Classical Jacobsthal equations -/

/-- Ring-level Binet identity $3 J_n = 2^n - (-1)^n$ over any commutative ring $R$. -/
theorem three_mul_jacobsthal_eq {R : Type*} [CommRing R] (n : ℕ) :
    3 * (jacobsthal n : R) = (2 : R) ^ n - (-1 : R) ^ n :=
  Nat.three_mul_cast_jacobsthal_eq R n

/-- Explicit Binet closed form $J_n = \frac{1}{3}(2^n - (-1)^n)$ over any characteristic-zero
field. -/
theorem jacobsthal_eq_binet {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (jacobsthal n : K) = ((2 : K) ^ n - (-1 : K) ^ n) / 3 :=
  Nat.jacobsthal_eq_binet n

/-- Consecutive sum identity $J_{n+1} + J_n = 2^n$ over $\mathbb{N}$. -/
theorem jacobsthal_add_one_add (n : ℕ) : jacobsthal (n + 1) + jacobsthal n = 2 ^ n :=
  Nat.jacobsthal_add_one_add n

/-- Consecutive sum identity $J_{n+1} + J_n = 2^n$ over any commutative ring $R$. -/
theorem jacobsthal_add_one_add_ring {R : Type*} [CommRing R] (n : ℕ) :
    (jacobsthal (n + 1) : R) + (jacobsthal n : R) = (2 : R) ^ n :=
  Nat.jacobsthal_add_one_add_ring R n

/-- Alternating difference identity $J_{n+1} - 2 J_n = (-1)^n$ over any commutative ring $R$. -/
theorem jacobsthal_add_one_sub_two_mul {R : Type*} [CommRing R] (n : ℕ) :
    (jacobsthal (n + 1) : R) - 2 * (jacobsthal n : R) = (-1 : R) ^ n :=
  Nat.jacobsthal_add_one_sub_two_mul R n

/-- Symmetrized addition identity
$J_m (J_{n+1} + 2 J_{n-1}) + J_n (J_{m+1} + 2 J_{m-1}) = 2 J_{m+n}$ for $1 \le m$ and $1 \le n$
over any commutative ring $R$. -/
theorem jacobsthal_add_identity {R : Type*} [CommRing R] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (jacobsthal m : R) *
          ((jacobsthal (n + 1) : R) + 2 * (jacobsthal (n - 1) : R)) +
        (jacobsthal n : R) *
          ((jacobsthal (m + 1) : R) + 2 * (jacobsthal (m - 1) : R)) =
      2 * (jacobsthal (m + n) : R) :=
  Nat.jacobsthal_add_identity R hm hn

/-- Any two-sided sequence $f : \mathbb{Z} \to K$ satisfying $f(k + 2) = p f(k + 1) - q f(k)$
with $q \ne 0$ and $f(0) = f(1) = 0$ vanishes identically. -/
private lemma eq_zero_of_two_step_rec {K : Type*} [Field K] {p q : K} (hq : q ≠ 0) {f : ℤ → K}
    (h0 : f 0 = 0) (h1 : f 1 = 0) (hrec : ∀ k : ℤ, f (k + 2) = p * f (k + 1) - q * f k)
    (n : ℤ) : f n = 0 := by
  have hnat : ∀ k : ℕ, f (k : ℤ) = 0 := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simpa using h0
    | one => simpa using h1
    | more k ih0 ih1 =>
      have hk := hrec (k : ℤ)
      push_cast at hk ih1 ⊢
      rw [hk, ih0, ih1]
      ring
  have hneg : ∀ k : ℕ, f (-(k : ℤ)) = 0 := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simpa using h0
    | one =>
      have hk := hrec (-1)
      rw [show (-1 : ℤ) + 2 = 1 by ring, show (-1 : ℤ) + 1 = 0 by ring, h0, h1] at hk
      have hmul : q * f (-1) = 0 := by linear_combination hk
      simpa using (mul_eq_zero.mp hmul).resolve_left hq
    | more k ih0 ih1 =>
      have hk := hrec (-((k + 2 : ℕ) : ℤ))
      rw [show -((k + 2 : ℕ) : ℤ) + 2 = -(k : ℤ) by push_cast; ring,
        show -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
        ih0, ih1] at hk
      have hmul : q * f (-((k + 2 : ℕ) : ℤ)) = 0 := by linear_combination hk
      exact (mul_eq_zero.mp hmul).resolve_left hq
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    rw [Int.negSucc_eq]
    simpa [Nat.cast_add, Nat.cast_one, neg_add] using hneg (k + 1)

/-- Integer-indexed symmetrized addition identity via `jacobsthalZ`
(`LinearRecurrence.lucasUZ 1 (-2)`) for all $m, n \in \mathbb{Z}$ over a field $K$ with
$2 \ne 0$. -/
theorem jacobsthalZ_add_identity {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (m n : ℤ) :
    jacobsthalZ (K := K) m *
          (jacobsthalZ (K := K) (n + 1) + 2 * jacobsthalZ (K := K) (n - 1)) +
        jacobsthalZ (K := K) n *
          (jacobsthalZ (K := K) (m + 1) + 2 * jacobsthalZ (K := K) (m - 1)) =
      2 * jacobsthalZ (K := K) (m + n) := by
  have hQ : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2
  have hV : ∀ k : ℤ, jacobsthalZ (K := K) (k + 1) + 2 * jacobsthalZ (K := K) (k - 1) =
      LinearRecurrence.lucasVZ (1 : K) (-2) k := fun k ↦ by
    rw [LinearRecurrence.lucasVZ_eq_sub hQ k]
    dsimp [jacobsthalZ]
    ring
  rw [hV m, hV n]
  let f : ℤ → K := fun k ↦
    LinearRecurrence.lucasUZ (1 : K) (-2) m * LinearRecurrence.lucasVZ (1 : K) (-2) k +
      LinearRecurrence.lucasUZ (1 : K) (-2) k * LinearRecurrence.lucasVZ (1 : K) (-2) m -
      2 * LinearRecurrence.lucasUZ (1 : K) (-2) (m + k)
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [add_zero]
    ring
  have hf1 : f 1 = 0 := by
    dsimp [f]
    have h := LinearRecurrence.two_mul_lucasUZ_add_one (p := (1 : K)) hQ m
    linear_combination -h
  have hfrec : ∀ k : ℤ, f (k + 2) = 1 * f (k + 1) - (-2 : K) * f k := fun k ↦ by
    dsimp [f]
    rw [LinearRecurrence.lucasVZ_add_two hQ k, LinearRecurrence.lucasUZ_add_two hQ k,
      show m + (k + 2) = (m + k) + 2 by ring, LinearRecurrence.lucasUZ_add_two hQ (m + k),
      show m + k + 1 = m + (k + 1) by ring]
    ring
  have hfn := eq_zero_of_two_step_rec hQ hf0 hf1 hfrec n
  dsimp [f] at hfn
  dsimp [jacobsthalZ]
  linear_combination hfn

/-! ### Preliminary lemma (Lemma 2.1) -/

/-- Splitting identity $J_{n-1} = J_j J_{n-j} + 2 J_{j-1} J_{n-j-1}$ for $1 \le j < n$ over
$\mathbb{N}$. -/
theorem jacobsthal_split {j n : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    jacobsthal (n - 1) =
      jacobsthal j * jacobsthal (n - j) + 2 * jacobsthal (j - 1) * jacobsthal (n - j - 1) :=
  Nat.jacobsthal_split hj hjn

/-- Ring-level splitting identity over any commutative ring $R$. -/
theorem jacobsthal_split_ring {R : Type*} [CommRing R] {j n : ℕ} (hj : 1 ≤ j) (hjn : j < n) :
    (jacobsthal (n - 1) : R) =
      (jacobsthal j : R) * (jacobsthal (n - j) : R) +
        2 * (jacobsthal (j - 1) : R) * (jacobsthal (n - j - 1) : R) :=
  Nat.jacobsthal_split_ring R hj hjn

/-- Ring-level identity $3 \sum_{j=1}^n 2^j J_{n-j} = 2(n J_{n-1} + (n - 1) J_n)$ over any
commutative ring $R$ (valid for all $n \in \mathbb{N}$). -/
theorem three_mul_sum_two_pow_mul_jacobsthal {R : Type*} [CommRing R] (n : ℕ) :
    3 * (∑ j ∈ Finset.Icc 1 n, (2 : R) ^ j * (jacobsthal (n - j) : R)) =
      2 * ((n : R) * (jacobsthal (n - 1) : R) + ((n : R) - 1) * (jacobsthal n : R)) :=
  Nat.three_mul_sum_two_pow_mul_jacobsthal R n

/-- Weighted sum identity $\sum_{j=1}^n 2^j J_{n-j} = \frac{2}{3}(n J_{n-1} + (n - 1) J_n)$
over any characteristic-zero field $K$ (and in particular over $\mathbb{R}$). -/
theorem sum_two_pow_mul_jacobsthal {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (2 : K) ^ j * (jacobsthal (n - j) : K) =
      (2 / 3 : K) * ((n : K) * (jacobsthal (n - 1) : K) + ((n : K) - 1) * (jacobsthal n : K)) :=
  Nat.sum_two_pow_mul_jacobsthal K n

/-- Ring-level alternating sum identity for Jacobsthal numbers:
$3 \sum_{j=1}^n (-1)^{n+j} J_j = (n + 2) J_n - 2 n J_{n-1}$ over any commutative ring $R$. -/
theorem three_mul_sum_neg_one_pow_mul_jacobsthal {R : Type*} [CommRing R] (n : ℕ) :
    3 * (∑ j ∈ Finset.Icc 1 n, (-1 : R) ^ (n + j) * (jacobsthal j : R)) =
      ((n : R) + 2) * (jacobsthal n : R) - 2 * (n : R) * (jacobsthal (n - 1) : R) :=
  Nat.three_mul_sum_neg_one_pow_mul_jacobsthal R n

/-- Corrected alternating Jacobsthal sum identity
$\sum_{j=1}^n (-1)^{n+j} J_j = \frac{1}{3}((n + 2) J_n - 2 n J_{n-1})$ over any
characteristic-zero field $K$. -/
theorem sum_neg_one_pow_mul_jacobsthal {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (-1 : K) ^ (n + j) * (jacobsthal j : K) =
      (((n : K) + 2) * (jacobsthal n : K) - 2 * (n : K) * (jacobsthal (n - 1) : K)) / 3 :=
  Nat.sum_neg_one_pow_mul_jacobsthal K n

/-! ### Fibonacci identities for Theorem 1.1 (Doi et al., 2022) -/

/-- Four-neighbor linear relation for Fibonacci products:
$F_{a-1} F_{b+1} + F_{a+1} F_{b-1} + F_{a-2} F_{b+2} + F_{a+2} F_{b-2} = 4 F_a F_b$
for all $a \ge 2$ and $b \ge 2$ over any commutative ring $R$. -/
theorem fib_four_neighbor_identity {R : Type*} [CommRing R] {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (Nat.fib (a - 1) : R) * (Nat.fib (b + 1) : R) +
        (Nat.fib (a + 1) : R) * (Nat.fib (b - 1) : R) +
        (Nat.fib (a - 2) : R) * (Nat.fib (b + 2) : R) +
        (Nat.fib (a + 2) : R) * (Nat.fib (b - 2) : R) =
      4 * (Nat.fib a : R) * (Nat.fib b : R) :=
  Nat.fib_four_neighbor_identity R ha hb

/-- Boundary Fibonacci identity $3 F_{N-1} - F_{N-2} - 2 F_{N-3} = F_N$ for $N \ge 3$ over any
commutative ring $R$. -/
theorem fib_boundary_identity {R : Type*} [CommRing R] {N : ℕ} (hN : 3 ≤ N) :
    3 * (Nat.fib (N - 1) : R) - (Nat.fib (N - 2) : R) - 2 * (Nat.fib (N - 3) : R) =
      (Nat.fib N : R) :=
  Nat.fib_boundary_identity R hN

end Papers.arxiv_2304_02526
