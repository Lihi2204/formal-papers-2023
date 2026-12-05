module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiha Saba, Ali Boussayoud, "Gaussian
   Mersenne Lucas numbers and polynomials", arXiv:2303.03802, https://arxiv.org/abs/2303.03802v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import PaperLib.Algebra.LinearRecurrence.TwoSidedLucas
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2303_03802.SymmetricFunctions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mersenne Lucas Numbers and Gaussian Mersenne Lucas Numbers

This module formalizes the background theory of Mersenne Lucas numbers `m_n` from Section 1 and
the full theory of Gaussian Mersenne Lucas numbers `Gm_n` from Section 2 of Saba and Boussayoud,
including their recurrence relation, relation to `m_n`, Binet's formula, negative-index
extension, explicit Girard--Waring formula, rational generating functions (total, even, and odd),
and symmetric-function representations (with a counterexample and repaired forms for the
symmetric-function identity).

## Main declarations

* `Papers.arxiv_2303_03802.mersenneLucas`, `Papers.arxiv_2303_03802.mersenneLucasZ`:
  Mersenne Lucas numbers on `ℕ` and their integer-indexed extension on `ℤ`.
* `Papers.arxiv_2303_03802.mersenneLucas_binet`,
  `Papers.arxiv_2303_03802.mersenneLucasZ_neg`,
  `Papers.arxiv_2303_03802.mersenneLucas_eq_sum_div`: Binet's formula, negative-index
  extension, and explicit formula for `m_n`.
* `Papers.arxiv_2303_03802.gaussianMersenneLucas`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasZ`: Gaussian Mersenne Lucas numbers on `ℕ`
  and their two-sided extension on `ℤ`.
* `Papers.arxiv_2303_03802.gaussianMersenneLucas_eq_add_I_mul`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucas_table_one`: relation `Gm_n = m_n + i m_{n - 1}`
  and tabulated values for `0 ≤ n ≤ 5`.
* `Papers.arxiv_2303_03802.gaussianMersenneLucas_binet`: Binet's formula for `Gm_n`.
* `Papers.arxiv_2303_03802.gaussianMersenneLucasZ_neg`: negative-index extension `Gm_{-n}`.
* `Papers.arxiv_2303_03802.gaussianMersenneLucas_eq_sum_div`: explicit Girard--Waring formula
  for `Gm_n`.
* `Papers.arxiv_2303_03802.denomPoly_orderTwo`,
  `Papers.arxiv_2303_03802.mk_gaussianMersenneLucas_eq`: reciprocal characteristic polynomial
  for order-two recurrences and rational generating function of `Gm_n`.
* `Papers.arxiv_2303_03802.gaussianMersenneLucas_eq_symmSumTwo`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucas_eq_symmSumTwo_neg`,
  `Papers.arxiv_2303_03802.not_thm5_literal_at_one`: repaired symmetric-function formulas
  for `Gm_n` and counterexample to the literal `S_n(2 + [-1])` expression.
* `Papers.arxiv_2303_03802.mk_gaussianMersenneLucas_even_eq`,
  `Papers.arxiv_2303_03802.mk_gaussianMersenneLucas_odd_eq`: rational generating functions for
  even and odd Gaussian Mersenne Lucas numbers.

## Source correspondence

* `main.tex` (`arXiv:2303.03802v1`):
  * Section 1 background (`m_n`, `Equations 1.1, 1.2`, explicit formula):
    `Papers.arxiv_2303_03802.mersenneLucas`,
    `Papers.arxiv_2303_03802.mersenneLucas_binet`,
    `Papers.arxiv_2303_03802.mersenneLucasZ`,
    `Papers.arxiv_2303_03802.mersenneLucasZ_neg`,
    `Papers.arxiv_2303_03802.mersenneLucas_eq_sum_waringCoeff`,
    `Papers.arxiv_2303_03802.mersenneLucas_eq_sum_div`.
  * Section 2, `Definition 3` (`Equation 2.1`): `Papers.arxiv_2303_03802.gaussianMersenneLucas`.
  * `Equation 2.2` and `Table 1`: `Papers.arxiv_2303_03802.gaussianMersenneLucas_eq_add_I_mul`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucas_table_one`.
  * `Theorem 1` (`Equation 2.3`): `Papers.arxiv_2303_03802.gaussianMersenneLucas_binet`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucas_binet_of_pos`.
  * `Theorem 2` (`Equation 2.4`): `Papers.arxiv_2303_03802.gaussianMersenneLucasZ`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasZ_neg`.
  * `Theorem 3` (`Equation 2.5`):
    `Papers.arxiv_2303_03802.gaussianMersenneLucas_eq_sum_waringCoeff`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucas_eq_sum_div`.
  * `Theorem 4` (`Equation 2.6`): `Papers.arxiv_2303_03802.denom_mul_mk_gaussianMersenneLucas_eq`,
    `Papers.arxiv_2303_03802.mk_gaussianMersenneLucas_eq`.
  * `Theorem 5` (`Equation 2.7`): `Papers.arxiv_2303_03802.not_thm5_literal_at_one`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucas_eq_symmSumTwo_neg`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucas_eq_symmSumTwo`.
  * `Theorem 6` (`Equations 2.13, 2.14`):
    `Papers.arxiv_2303_03802.denom_mul_mk_gaussianMersenneLucas_even_eq`,
    `Papers.arxiv_2303_03802.mk_gaussianMersenneLucas_even_eq`,
    `Papers.arxiv_2303_03802.denom_mul_mk_gaussianMersenneLucas_odd_eq`,
    `Papers.arxiv_2303_03802.mk_gaussianMersenneLucas_odd_eq`.

## Formalization Notes

* `Theorem 5` (`Equation 2.7`, `main.tex` lines 415–471) states
  `Gm_n = (2 + 3i/2) S_n(λ₁ + [-λ₂]) - (5i/2 + 3) S_{n - 1}(λ₁ + [-λ₂])` with `λ₁ = 2, λ₂ = 1`,
  whereas the proof substitutes `λ₁ - λ₂ = 3` and `λ₁ λ₂ = -2`. At `n = 1` the literal
  right-hand side equals `-1 - i ≠ 3 + 2i = Gm_1` (`not_thm5_literal_at_one`); see
  `README.md#formalization-notes` and repaired theorems
  `gaussianMersenneLucas_eq_symmSumTwo_neg` / `gaussianMersenneLucas_eq_symmSumTwo`.
-/

public section

section GirardWaring

/-- The Girard--Waring coefficient `(n / (n - j)) * (n - j).choose j` for `1 ≤ n` and `2 * j ≤ n`,
expressed division-free on `ℕ` (and `0` for `2 * j > n`). -/
@[expose]
def _root_.Nat.waringCoeff (n j : ℕ) : ℕ :=
  if j = 0 then 1
  else if 2 * j ≤ n then (n - j).choose j + (n - j - 1).choose (j - 1)
  else 0

private lemma waringCoeff_mul_sub {n j : ℕ} (hj : 2 * j ≤ n) :
    Nat.waringCoeff n j * (n - j) = n * (n - j).choose j := by
  cases j with
  | zero => simp [Nat.waringCoeff]
  | succ k =>
    set m := n - (k + 1) - 1
    have hm : n - (k + 1) = m + 1 := by omega
    have h1 : m.choose k * (m + 1) = (m + 1).choose (k + 1) * (k + 1) := by
      rw [mul_comm, Nat.add_one_mul_choose_eq]
    simp only [Nat.waringCoeff, Nat.succ_ne_zero, ↓reduceIte, hj, Nat.add_sub_cancel]
    calc
      ((n - (k + 1)).choose (k + 1) + (n - (k + 1) - 1).choose k) * (n - (k + 1))
        = (n - (k + 1)).choose (k + 1) * (n - (k + 1)) +
            m.choose k * (m + 1) := by rw [Nat.add_mul, hm, Nat.add_sub_cancel]
      _ = (n - (k + 1)).choose (k + 1) * (n - (k + 1)) +
            (n - (k + 1)).choose (k + 1) * (k + 1) := by rw [h1, ← hm]
      _ = (n - (k + 1)).choose (k + 1) * ((n - (k + 1)) + (k + 1)) := (Nat.mul_add _ _ _).symm
      _ = n * (n - (k + 1)).choose (k + 1) := by rw [Nat.sub_add_cancel (by omega), mul_comm]

/-- Over a characteristic-zero field `K`, for `1 ≤ n` and `2 * j ≤ n`,
`(Nat.waringCoeff n j : K) = (n : K) / ((n : K) - j) * ((n - j).choose j : K)`. -/
theorem _root_.Nat.waringCoeff_cast_eq_div {K : Type*} [Field K] [CharZero K] {n j : ℕ}
    (hn : 1 ≤ n) (hj : 2 * j ≤ n) :
    (Nat.waringCoeff n j : K) = (n : K) / ((n : K) - j) * ((n - j).choose j : K) := by
  have hj_lt : j < n := by omega
  have hsub_ne : (n : K) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj_lt.ne')
  have hcast : (Nat.waringCoeff n j : K) * ((n : K) - j) =
      (n : K) * ((n - j).choose j : K) := by
    have h := congrArg (Nat.cast (R := K)) (waringCoeff_mul_sub hj)
    push_cast [Nat.cast_sub hj_lt.le] at h
    exact h
  rw [div_mul_eq_mul_div, eq_div_iff hsub_ne]
  exact hcast

private lemma waringCoeff_recurrence {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    Nat.waringCoeff (n + 2) j =
      Nat.waringCoeff (n + 1) j + Nat.waringCoeff n (j - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.add_sub_cancel]
  cases k with
  | zero =>
    simp only [Nat.waringCoeff, Nat.zero_add, Nat.succ_ne_zero, ↓reduceIte,
      show 2 * 1 ≤ n + 2 by omega, show 2 * 1 ≤ n + 1 by omega,
      Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right]
    omega
  | succ m =>
    by_cases h1 : 2 * (m + 2) ≤ n + 1
    · have h2 : 2 * (m + 2) ≤ n + 2 := by omega
      have h0 : 2 * (m + 1) ≤ n := by omega
      simp only [Nat.waringCoeff, Nat.succ_ne_zero, ↓reduceIte, h1, h2, h0, Nat.add_sub_cancel]
      have ha : n + 2 - (m + 2) = (n + 1 - (m + 2)) + 1 := by omega
      have hb : n + 2 - (m + 2) - 1 = (n + 1 - (m + 2) - 1) + 1 := by omega
      have hc : n + 1 - (m + 2) = n - (m + 1) := by omega
      have hd : n + 1 - (m + 2) - 1 = n - (m + 1) - 1 := by omega
      rw [hb, ha, Nat.choose_succ_succ, Nat.choose_succ_succ, hd, hc,
        Nat.succ_eq_add_one, Nat.succ_eq_add_one]
      omega
    · by_cases h2 : 2 * (m + 2) ≤ n + 2
      · have heq : n = 2 * m + 2 := by omega
        subst heq
        simp only [Nat.waringCoeff, Nat.succ_ne_zero, ↓reduceIte, h1, h2,
          show 2 * (m + 1) ≤ 2 * m + 2 by omega, Nat.add_sub_cancel, zero_add]
        have ha : 2 * m + 2 + 2 - (m + 2) = m + 2 := by omega
        have hb : 2 * m + 2 + 2 - (m + 2) - 1 = m + 1 := by omega
        have hc : 2 * m + 2 - (m + 1) = m + 1 := by omega
        have hd : 2 * m + 2 - (m + 1) - 1 = m := by omega
        rw [hb, ha, hd, hc, Nat.choose_self, Nat.choose_self, Nat.choose_self]
      · have h0 : ¬ 2 * (m + 1) ≤ n := by omega
        simp only [Nat.waringCoeff, Nat.succ_ne_zero, ↓reduceIte, h1, h2, h0, add_zero]

/-- Division-free Girard--Waring formula for `LinearRecurrence.lucasV p q n` (`1 ≤ n`) over any
commutative ring `R`. -/
theorem _root_.LinearRecurrence.lucasV_eq_sum_waringCoeff {R : Type*} [CommRing R] (p q : R)
    {n : ℕ} (hn : 1 ≤ n) :
    LinearRecurrence.lucasV p q n =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : R) ^ j * (Nat.waringCoeff n j : R) * p ^ (n - 2 * j) * q ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [Nat.waringCoeff]
  | one =>
    rw [show 1 + 1 = 2 by rfl, LinearRecurrence.lucasV_add_two, LinearRecurrence.lucasV_one,
      LinearRecurrence.lucasV_zero, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.waringCoeff, ↓reduceIte, Nat.succ_ne_zero, show 2 * 1 ≤ 2 by decide,
      Nat.sub_self, Nat.choose_self, pow_zero, pow_one, mul_zero,
      Nat.sub_zero, one_mul, mul_one, Nat.cast_one, Nat.cast_add]
    ring
  | more k ih0 ih1 =>
    let N : ℕ := k + 1
    have hN : 1 ≤ N := Nat.succ_pos k
    have hstep : LinearRecurrence.lucasV p q (N + 2) =
        p * LinearRecurrence.lucasV p q (N + 1) - q * LinearRecurrence.lucasV p q N :=
      LinearRecurrence.lucasV_add_two p q N
    change LinearRecurrence.lucasV p q (N + 2) = _
    rw [hstep, ih1, ih0]
    let term : ℕ → ℕ → R := fun d j ↦
      (-1 : R) ^ j * (Nat.waringCoeff d j : R) * p ^ (d - 2 * j) * q ^ j
    change p * (∑ j ∈ Finset.range ((N + 1) / 2 + 1), term (N + 1) j) -
        q * (∑ j ∈ Finset.range (N / 2 + 1), term N j) =
      ∑ j ∈ Finset.range ((N + 2) / 2 + 1), term (N + 2) j
    have hdiv : (N + 2) / 2 + 1 = N / 2 + 2 := by omega
    rw [hdiv]
    have hp_extend : ∑ j ∈ Finset.range ((N + 1) / 2 + 1), term (N + 1) j =
        ∑ j ∈ Finset.range (N / 2 + 2), term (N + 1) j := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj_not ↦ ?_
      have hj_gt : ¬ 2 * j ≤ N + 1 := by
        rw [Finset.mem_range] at hj_not
        omega
      have hj_ne : j ≠ 0 := by omega
      simp [term, Nat.waringCoeff, hj_ne, hj_gt]
    rw [hp_extend, Finset.sum_range_succ' (fun j ↦ term (N + 1) j),
      Finset.sum_range_succ' (fun j ↦ term (N + 2) j), mul_add, Finset.mul_sum, Finset.mul_sum,
      add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : 2 * j ≤ N := by
        have := Finset.mem_range.mp hj
        omega
      have hrec := waringCoeff_recurrence hN (by omega : 1 ≤ j + 1)
      rw [Nat.add_sub_cancel] at hrec
      by_cases h1 : 2 * (j + 1) ≤ N + 1
      · have hexp1 : N + 2 - 2 * (j + 1) = (N + 1 - 2 * (j + 1)) + 1 := by omega
        have hexp2 : N + 2 - 2 * (j + 1) = N - 2 * j := by omega
        simp only [term]
        rw [hrec, Nat.cast_add, pow_succ (-1 : R), pow_succ q]
        have hp1 : p ^ (N + 2 - 2 * (j + 1)) = p * p ^ (N + 1 - 2 * (j + 1)) := by
          rw [hexp1, pow_succ']
        rw [← hexp2, hp1]
        ring
      · have hw0 : Nat.waringCoeff (N + 1) (j + 1) = 0 := by
          simp [Nat.waringCoeff, h1]
        have hexp2 : N + 2 - 2 * (j + 1) = N - 2 * j := by omega
        simp only [term]
        rw [hrec, hw0, zero_add, hexp2, pow_succ (-1 : R), pow_succ q]
        ring
    · simp only [term, Nat.waringCoeff, ↓reduceIte, pow_zero, Nat.cast_one, mul_zero,
        Nat.sub_zero, one_mul, mul_one, pow_succ']

end GirardWaring

namespace Papers.arxiv_2303_03802

open Finset

section MersenneLucasNumbers

variable {R : Type*} [CommRing R]

/-- The Mersenne Lucas sequence `{m_n}_{n ≥ 0}` over a commutative ring `R`, defined by
`m_0 = 2`, `m_1 = 3`, and `m_n = 3 m_{n - 1} - 2 m_{n - 2}` for `n ≥ 2`. -/
def mersenneLucas : ℕ → R
  | 0 => 2
  | 1 => 3
  | n + 2 => 3 * mersenneLucas (n + 1) - 2 * mersenneLucas n

/-- Recursive unfolding equation for `mersenneLucas`. -/
theorem mersenneLucas_def (n : ℕ) :
    (mersenneLucas n : R) = match n with
      | 0 => 2
      | 1 => 3
      | n + 2 => 3 * mersenneLucas (n + 1) - 2 * mersenneLucas n := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
theorem mersenneLucas_zero : (mersenneLucas 0 : R) = 2 := by
  rfl

@[simp, grind =]
theorem mersenneLucas_one : (mersenneLucas 1 : R) = 3 := by
  rfl

@[simp, grind =]
theorem mersenneLucas_add_two (n : ℕ) :
    (mersenneLucas (n + 2) : R) = 3 * mersenneLucas (n + 1) - 2 * mersenneLucas n := by
  rfl

/-- `mersenneLucas` coincides with `LinearRecurrence.lucasV 3 2`. -/
theorem mersenneLucas_eq_lucasV (n : ℕ) :
    (mersenneLucas n : R) = LinearRecurrence.lucasV 3 2 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [mersenneLucas_add_two, LinearRecurrence.lucasV_add_two, ih0, ih1]

/-- Ring homomorphisms preserve `mersenneLucas`. -/
@[simp]
theorem map_mersenneLucas {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    f (mersenneLucas n) = mersenneLucas n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [mersenneLucas_zero, mersenneLucas_zero, map_ofNat]
  | one => rw [mersenneLucas_one, mersenneLucas_one, map_ofNat]
  | more k ih0 ih1 =>
    rw [mersenneLucas_add_two, mersenneLucas_add_two, map_sub, map_mul, map_mul,
      map_ofNat, map_ofNat, ih0, ih1]

/-- Binet's formula `m_n = 2 ^ n + 1` for all `n : ℕ` over any commutative ring `R`. -/
theorem mersenneLucas_binet (n : ℕ) : (mersenneLucas n : R) = (2 : R) ^ n + 1 := by
  have h := LinearRecurrence.lucasV_eq_add_pow (2 : R) (1 : R) n
  norm_num at h
  rw [mersenneLucas_eq_lucasV, h]

/-- Division-free explicit Girard--Waring formula for `mersenneLucas n` (`1 ≤ n`). -/
theorem mersenneLucas_eq_sum_waringCoeff {n : ℕ} (hn : 1 ≤ n) :
    (mersenneLucas n : R) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : R) ^ j * (Nat.waringCoeff n j : R) * (3 : R) ^ (n - 2 * j) * (2 : R) ^ j := by
  rw [mersenneLucas_eq_lucasV, LinearRecurrence.lucasV_eq_sum_waringCoeff _ _ hn]

/-- Explicit formula for `mersenneLucas n` (`1 ≤ n`) over a characteristic-zero field `K`:
`m_n = ∑_{j = 0}^{⌊n/2⌋} (-1)^j (n / (n - j)) \binom{n - j}{j} 3^{n - 2j} 2^j`. -/
theorem mersenneLucas_eq_sum_div {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (mersenneLucas n : K) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : K) ^ j * ((n : K) / ((n : K) - j) * ((n - j).choose j : K)) *
          (3 : K) ^ (n - 2 * j) * (2 : K) ^ j := by
  rw [mersenneLucas_eq_sum_waringCoeff hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : 2 * j ≤ n := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    omega
  rw [Nat.waringCoeff_cast_eq_div hn hj_le]

/-- Two-sided Mersenne Lucas sequence `{m_k}_{k ∈ ℤ}` over a field `K`, coinciding with
`LinearRecurrence.lucasVZ 3 2`. -/
def mersenneLucasZ {K : Type*} [Field K] (k : ℤ) : K :=
  LinearRecurrence.lucasVZ 3 2 k

/-- Unfolding equation for `mersenneLucasZ`. -/
theorem mersenneLucasZ_def {K : Type*} [Field K] (k : ℤ) :
    (mersenneLucasZ k : K) = LinearRecurrence.lucasVZ 3 2 k := by
  rfl

@[simp, grind =]
theorem mersenneLucasZ_natCast {K : Type*} [Field K] (n : ℕ) :
    (mersenneLucasZ (n : ℤ) : K) = mersenneLucas n := by
  rw [mersenneLucasZ_def, LinearRecurrence.lucasVZ_natCast, mersenneLucas_eq_lucasV]

/-- Negative-index extension `m_{-n} = m_n / 2 ^ n` for all `n : ℕ` over any field `K`. -/
theorem mersenneLucasZ_neg {K : Type*} [Field K] (n : ℕ) :
    (mersenneLucasZ (-(n : ℤ)) : K) = mersenneLucas n / (2 : K) ^ n := by
  rw [mersenneLucasZ_def, LinearRecurrence.lucasVZ_neg_natCast, mersenneLucas_eq_lucasV]

/-- Two-sided Binet formula `m_k = 2 ^ k + 1` for all `k : ℤ` when `(2 : K) ≠ 0`. -/
theorem mersenneLucasZ_binet {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : ℤ) :
    (mersenneLucasZ k : K) = (2 : K) ^ k + 1 := by
  have h := LinearRecurrence.lucasVZ_eq_add_zpow (K := K) h2 one_ne_zero k
  norm_num at h
  simpa [mersenneLucasZ_def] using h

/-- Value `m_{-1} = 3 / 2` over any field `K` (yielding `0` in characteristic `2` by field
division totalization). -/
@[simp]
theorem mersenneLucasZ_neg_one {K : Type*} [Field K] :
    (mersenneLucasZ (-1) : K) = 3 / 2 := by
  simpa using mersenneLucasZ_neg (K := K) 1

/-- Two-sided recurrence `m_{k + 2} = 3 m_{k + 1} - 2 m_k` for all `k : ℤ` when `2 ≠ 0`. -/
theorem mersenneLucasZ_add_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : ℤ) :
    (mersenneLucasZ (k + 2) : K) = 3 * mersenneLucasZ (k + 1) - 2 * mersenneLucasZ k :=
  LinearRecurrence.lucasVZ_add_two h2 k

end MersenneLucasNumbers

section GaussianMersenneLucasNumbers

/-- The Gaussian Mersenne Lucas numbers `{Gm_n}_{n ≥ 0}` in `ℂ`, defined by
`Gm_0 = 2 + 3i/2`, `Gm_1 = 3 + 2i`, and `Gm_n = 3 Gm_{n - 1} - 2 Gm_{n - 2}` for `n ≥ 2`. -/
noncomputable def gaussianMersenneLucas : ℕ → ℂ
  | 0 => 2 + 3 * Complex.I / 2
  | 1 => 3 + 2 * Complex.I
  | n + 2 => 3 * gaussianMersenneLucas (n + 1) - 2 * gaussianMersenneLucas n

/-- Recursive unfolding equation for `gaussianMersenneLucas`. -/
theorem gaussianMersenneLucas_def (n : ℕ) :
    gaussianMersenneLucas n = match n with
      | 0 => 2 + 3 * Complex.I / 2
      | 1 => 3 + 2 * Complex.I
      | n + 2 => 3 * gaussianMersenneLucas (n + 1) - 2 * gaussianMersenneLucas n := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
theorem gaussianMersenneLucas_zero : gaussianMersenneLucas 0 = 2 + 3 * Complex.I / 2 := by
  rfl

@[simp, grind =]
theorem gaussianMersenneLucas_one : gaussianMersenneLucas 1 = 3 + 2 * Complex.I := by
  rfl

@[simp, grind =]
theorem gaussianMersenneLucas_add_two (n : ℕ) :
    gaussianMersenneLucas (n + 2) =
      3 * gaussianMersenneLucas (n + 1) - 2 * gaussianMersenneLucas n := by
  rfl

/-- `gaussianMersenneLucas` solves `LinearRecurrence.orderTwo (3 : ℂ) 2`. -/
theorem isSolution_orderTwo_gaussianMersenneLucas :
    (LinearRecurrence.orderTwo (3 : ℂ) 2).IsSolution gaussianMersenneLucas :=
  (LinearRecurrence.isSolution_orderTwo_iff (3 : ℂ) 2).mpr gaussianMersenneLucas_add_two

/-- Relation `Gm_n = m_n + i m_{n - 1}` for all `n ≥ 1`. -/
theorem gaussianMersenneLucas_eq_add_I_mul {n : ℕ} (hn : 1 ≤ n) :
    gaussianMersenneLucas n = mersenneLucas n + Complex.I * mersenneLucas (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  clear hn
  rw [Nat.add_sub_cancel]
  induction m using Nat.twoStepInduction with
  | zero =>
    simp
    ring
  | one =>
    rw [show 1 + 1 = 2 by rfl, gaussianMersenneLucas_add_two, gaussianMersenneLucas_one,
      gaussianMersenneLucas_zero, mersenneLucas_add_two, mersenneLucas_one, mersenneLucas_zero]
    ring
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 = (k + 1) + 2 by omega, gaussianMersenneLucas_add_two, ih1, ih0,
      mersenneLucas_add_two (k + 1), mersenneLucas_add_two k]
    ring

/-- Explicit tabulated values of `Gm_n` for `0 ≤ n ≤ 5`. -/
theorem gaussianMersenneLucas_table_one :
    gaussianMersenneLucas 0 = 2 + 3 * Complex.I / 2 ∧
      gaussianMersenneLucas 1 = 3 + 2 * Complex.I ∧
      gaussianMersenneLucas 2 = 5 + 3 * Complex.I ∧
      gaussianMersenneLucas 3 = 9 + 5 * Complex.I ∧
      gaussianMersenneLucas 4 = 17 + 9 * Complex.I ∧
      gaussianMersenneLucas 5 = 33 + 17 * Complex.I := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [gaussianMersenneLucas_add_two, gaussianMersenneLucas_one, gaussianMersenneLucas_zero]
    ring
  · rw [gaussianMersenneLucas_add_two, gaussianMersenneLucas_add_two, gaussianMersenneLucas_one,
      gaussianMersenneLucas_zero]
    ring
  · rw [gaussianMersenneLucas_add_two, gaussianMersenneLucas_add_two, gaussianMersenneLucas_add_two,
      gaussianMersenneLucas_one, gaussianMersenneLucas_zero]
    ring
  · rw [gaussianMersenneLucas_add_two, gaussianMersenneLucas_add_two, gaussianMersenneLucas_add_two,
      gaussianMersenneLucas_add_two, gaussianMersenneLucas_one, gaussianMersenneLucas_zero]
    ring

/-- Binet's formula `Gm_n = 2^n + 1 + i (2^{n - 1} + 1)` for all `n : ℕ` (with integer exponent
`(n : ℤ) - 1`). -/
theorem gaussianMersenneLucas_binet (n : ℕ) :
    gaussianMersenneLucas n = (2 : ℂ) ^ n + 1 + Complex.I * ((2 : ℂ) ^ ((n : ℤ) - 1) + 1) := by
  cases n with
  | zero =>
    simp only [gaussianMersenneLucas_zero, pow_zero, Nat.cast_zero, zero_sub, zpow_neg, zpow_one]
    ring
  | succ m =>
    rw [gaussianMersenneLucas_eq_add_I_mul (Nat.succ_pos m), Nat.succ_sub_one,
      mersenneLucas_binet, mersenneLucas_binet]
    simp only [Nat.cast_succ, add_sub_cancel_right, zpow_natCast]

/-- Natural-exponent Binet's formula `Gm_n = 2^n + 1 + i (2^{n - 1} + 1)` for `1 ≤ n`. -/
theorem gaussianMersenneLucas_binet_of_pos {n : ℕ} (hn : 1 ≤ n) :
    gaussianMersenneLucas n = (2 : ℂ) ^ n + 1 + Complex.I * ((2 : ℂ) ^ (n - 1) + 1) := by
  rw [gaussianMersenneLucas_binet, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]

/-- Two-sided integer-indexed extension `Gm_k` (`k : ℤ`) of the Gaussian Mersenne Lucas numbers,
defined by `Gm_k = m_k + i m_{k - 1}`. -/
noncomputable def gaussianMersenneLucasZ (k : ℤ) : ℂ :=
  mersenneLucasZ k + Complex.I * mersenneLucasZ (k - 1)

/-- Unfolding equation for `gaussianMersenneLucasZ`. -/
theorem gaussianMersenneLucasZ_def (k : ℤ) :
    gaussianMersenneLucasZ k = mersenneLucasZ k + Complex.I * mersenneLucasZ (k - 1) := by
  rfl

/-- `gaussianMersenneLucasZ` agrees with `gaussianMersenneLucas` on all `n : ℕ`. -/
@[simp, grind =]
theorem gaussianMersenneLucasZ_natCast (n : ℕ) :
    gaussianMersenneLucasZ n = gaussianMersenneLucas n := by
  cases n with
  | zero =>
    rw [gaussianMersenneLucasZ_def, mersenneLucasZ_natCast, mersenneLucas_zero,
      Nat.cast_zero, zero_sub, mersenneLucasZ_neg_one, gaussianMersenneLucas_zero]
    ring
  | succ m =>
    rw [gaussianMersenneLucasZ_def, mersenneLucasZ_natCast, Nat.cast_succ, add_sub_cancel_right,
      mersenneLucasZ_natCast, gaussianMersenneLucas_eq_add_I_mul (Nat.succ_pos m),
      Nat.succ_sub_one]

/-- Two-sided recurrence `Gm_{k + 2} = 3 Gm_{k + 1} - 2 Gm_k` for all `k : ℤ`. -/
theorem gaussianMersenneLucasZ_add_two (k : ℤ) :
    gaussianMersenneLucasZ (k + 2) =
      3 * gaussianMersenneLucasZ (k + 1) - 2 * gaussianMersenneLucasZ k := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [gaussianMersenneLucasZ_def, gaussianMersenneLucasZ_def, gaussianMersenneLucasZ_def,
    mersenneLucasZ_add_two h2 k,
    show k + 2 - 1 = (k - 1) + 2 by ring,
    show k + 1 - 1 = (k - 1) + 1 by ring,
    mersenneLucasZ_add_two h2 (k - 1)]
  ring

/-- Two-sided Binet formula `Gm_k = 2^k + 1 + i (2^{k - 1} + 1)` for all `k : ℤ`. -/
theorem gaussianMersenneLucasZ_binet (k : ℤ) :
    gaussianMersenneLucasZ k = (2 : ℂ) ^ k + 1 + Complex.I * ((2 : ℂ) ^ (k - 1) + 1) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [gaussianMersenneLucasZ_def, mersenneLucasZ_binet h2 k, mersenneLucasZ_binet h2 (k - 1)]

/-- Negative-index extension of Gaussian Mersenne Lucas numbers:
`Gm_{-n} = (1 / 2^n) * (m_n + (i / 2) * m_{n + 1})` for all `n : ℕ`. -/
theorem gaussianMersenneLucasZ_neg (n : ℕ) :
    gaussianMersenneLucasZ (-(n : ℤ)) =
      (1 / (2 : ℂ) ^ n) * (mersenneLucas n + (Complex.I / 2) * mersenneLucas (n + 1)) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [gaussianMersenneLucasZ_def, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
    mersenneLucasZ_neg n, mersenneLucasZ_neg (n + 1)]
  have hpow : (2 : ℂ) ^ (n + 1) = (2 : ℂ) ^ n * 2 := pow_succ (2 : ℂ) n
  rw [hpow]
  field_simp [pow_ne_zero n h2, h2]

/-- Division-free explicit Girard--Waring formula for `gaussianMersenneLucas n` (`2 ≤ n`). -/
theorem gaussianMersenneLucas_eq_sum_waringCoeff {n : ℕ} (hn : 2 ≤ n) :
    gaussianMersenneLucas n =
      (∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℂ) ^ j * (Nat.waringCoeff n j : ℂ) * (3 : ℂ) ^ (n - 2 * j) * (2 : ℂ) ^ j) +
      Complex.I * (∑ j ∈ Finset.range ((n - 1) / 2 + 1),
        (-1 : ℂ) ^ j * (Nat.waringCoeff (n - 1) j : ℂ) *
          (3 : ℂ) ^ (n - 1 - 2 * j) * (2 : ℂ) ^ j) := by
  rw [gaussianMersenneLucas_eq_add_I_mul (by omega),
    mersenneLucas_eq_sum_waringCoeff (by omega : 1 ≤ n),
    mersenneLucas_eq_sum_waringCoeff (by omega : 1 ≤ n - 1)]

/-- Explicit Girard--Waring formula for Gaussian Mersenne Lucas numbers for `2 ≤ n`. -/
theorem gaussianMersenneLucas_eq_sum_div {n : ℕ} (hn : 2 ≤ n) :
    gaussianMersenneLucas n =
      (∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℂ) ^ j * ((n : ℂ) / ((n : ℂ) - j) * ((n - j).choose j : ℂ)) *
          (3 : ℂ) ^ (n - 2 * j) * (2 : ℂ) ^ j) +
      Complex.I * (∑ j ∈ Finset.range ((n - 1) / 2 + 1),
        (-1 : ℂ) ^ j * ((((n - 1 : ℕ) : ℂ) / (((n - 1 : ℕ) : ℂ) - j)) *
          ((n - 1 - j).choose j : ℂ)) * (3 : ℂ) ^ (n - 1 - 2 * j) * (2 : ℂ) ^ j) := by
  rw [gaussianMersenneLucas_eq_add_I_mul (by omega),
    mersenneLucas_eq_sum_div (by omega : 1 ≤ n),
    mersenneLucas_eq_sum_div (by omega : 1 ≤ n - 1)]

/-- Explicit formula for the reciprocal characteristic polynomial of `LinearRecurrence.orderTwo p q`
over any commutative ring `R`:
`(LinearRecurrence.orderTwo p q).denomPoly = 1 - C p * X + C q * X ^ 2`. -/
theorem denomPoly_orderTwo {R : Type*} [CommRing R] (p q : R) :
    (LinearRecurrence.orderTwo p q).denomPoly =
      1 - Polynomial.C p * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 := by
  ext k
  rcases k with _ | _ | _ | k
  · simp
  · rw [LinearRecurrence.denomPoly_coeff_of_pos _ (by omega)
      (by simp [LinearRecurrence.orderTwo_order])]
    have hc1 : (LinearRecurrence.orderTwo p q).coeffs
        ⟨(LinearRecurrence.orderTwo p q).order - 1, by
          rw [LinearRecurrence.orderTwo_order]; decide⟩ = p :=
      LinearRecurrence.orderTwo_coeffs_one p q
    rw [hc1]
    simp [Polynomial.coeff_one]
  · rw [LinearRecurrence.denomPoly_coeff_of_pos _ (by omega)
      (by simp [LinearRecurrence.orderTwo_order])]
    have hc0 : (LinearRecurrence.orderTwo p q).coeffs
        ⟨(LinearRecurrence.orderTwo p q).order - 2, by
          rw [LinearRecurrence.orderTwo_order]; decide⟩ = -q :=
      LinearRecurrence.orderTwo_coeffs_zero p q
    rw [hc0]
    simp [Polynomial.coeff_one]
  · rw [LinearRecurrence.denomPoly_coeff_of_gt _
      (by rw [LinearRecurrence.orderTwo_order]; omega)]
    have h1 : (if (1 : ℕ) = k + 1 + 1 + 1 then (1 : R) else 0) = 0 :=
      ite_eq_right (by omega)
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      ite_eq_right (by omega : k + 3 ≠ 0), zero_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, h1, mul_zero, neg_zero, Polynomial.coeff_X_pow,
      ite_eq_right (by omega : k + 3 ≠ 2), add_zero]

/-- Denominator-cleared generating identity for Gaussian Mersenne Lucas numbers:
`(2 - 6z + 4z^2) * ∑_{n ≥ 0} Gm_n z^n = 4 + 3i - (6 + 5i) z` in `PowerSeries ℂ`. -/
theorem denom_mul_mk_gaussianMersenneLucas_eq :
    (2 - 6 * PowerSeries.X + 4 * PowerSeries.X ^ 2) *
        PowerSeries.mk gaussianMersenneLucas =
      PowerSeries.C (4 + 3 * Complex.I) -
        PowerSeries.C (6 + 5 * Complex.I) * PowerSeries.X := by
  have hsol := (LinearRecurrence.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly
    (LinearRecurrence.orderTwo (3 : ℂ) 2) gaussianMersenneLucas).mp
    isSolution_orderTwo_gaussianMersenneLucas
  have hdenom : ((LinearRecurrence.orderTwo (3 : ℂ) 2).denomPoly : PowerSeries ℂ) =
      1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 := by
    rw [denomPoly_orderTwo]
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    rw [map_ofNat PowerSeries.C 3, map_ofNat PowerSeries.C 2]
  have hnum : ((LinearRecurrence.orderTwo (3 : ℂ) 2).numeratorPoly gaussianMersenneLucas :
      PowerSeries ℂ) =
        PowerSeries.C (2 + 3 * Complex.I / 2) -
          PowerSeries.C (3 + 5 * Complex.I / 2) * PowerSeries.X := by
    have hcoeff0 : ((LinearRecurrence.orderTwo (3 : ℂ) 2).numeratorPoly
        gaussianMersenneLucas).coeff 0 = 2 + 3 * Complex.I / 2 := by
      rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ _ (by simp), hdenom]
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    have hcoeff1 : ((LinearRecurrence.orderTwo (3 : ℂ) 2).numeratorPoly
        gaussianMersenneLucas).coeff 1 = -(3 + 5 * Complex.I / 2) := by
      rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ _ (by simp), hdenom]
      rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk,
        mul_assoc, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul 0,
        PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_ofNat_mul]
      have hX2' : PowerSeries.coeff 1 (PowerSeries.X ^ 2 *
          PowerSeries.mk gaussianMersenneLucas) = 0 := by
        rw [PowerSeries.coeff_X_pow_mul']
        simp
      rw [hX2', mul_zero, add_zero, gaussianMersenneLucas_one, gaussianMersenneLucas_zero]
      ring
    ext m
    rcases m with _ | _ | m
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hcoeff0
    · rw [Polynomial.coeff_coe, hcoeff1, map_sub, PowerSeries.coeff_C,
        ite_eq_right (by omega : 1 ≠ 0), PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X,
        mul_one, zero_sub]
    · rw [Polynomial.coeff_coe,
        LinearRecurrence.coeff_numeratorPoly_of_le _ _ (by simp)]
      rw [map_sub, PowerSeries.coeff_C, ite_eq_right (by omega : m + 2 ≠ 0),
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega : m + 2 ≠ 1),
        mul_zero, sub_zero]
  rw [hdenom, hnum] at hsol
  have hC1 : (2 : PowerSeries ℂ) * PowerSeries.C (2 + 3 * Complex.I / 2) =
      PowerSeries.C (4 + 3 * Complex.I) := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]
    congr 1
    ring
  have hC2 : (2 : PowerSeries ℂ) * PowerSeries.C (3 + 5 * Complex.I / 2) =
      PowerSeries.C (6 + 5 * Complex.I) := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]
    congr 1
    ring
  calc
    (2 - 6 * PowerSeries.X + 4 * PowerSeries.X ^ 2) * PowerSeries.mk gaussianMersenneLucas
      = 2 * ((1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) *
          PowerSeries.mk gaussianMersenneLucas) := by ring
    _ = 2 * (PowerSeries.C (2 + 3 * Complex.I / 2) -
          PowerSeries.C (3 + 5 * Complex.I / 2) * PowerSeries.X) := by rw [hsol]
    _ = 2 * PowerSeries.C (2 + 3 * Complex.I / 2) -
          (2 * PowerSeries.C (3 + 5 * Complex.I / 2)) * PowerSeries.X := by ring
    _ = PowerSeries.C (4 + 3 * Complex.I) -
          PowerSeries.C (6 + 5 * Complex.I) * PowerSeries.X := by rw [hC1, hC2]

/-- Explicit rational generating function of Gaussian Mersenne Lucas numbers:
`∑_{n ≥ 0} Gm_n z^n = (4 + 3i - (6 + 5i) z) * (2 - 6z + 4z^2)⁻¹` in `PowerSeries ℂ`. -/
theorem mk_gaussianMersenneLucas_eq :
    PowerSeries.mk gaussianMersenneLucas =
      (PowerSeries.C (4 + 3 * Complex.I) - PowerSeries.C (6 + 5 * Complex.I) * PowerSeries.X) *
        (2 - 6 * PowerSeries.X + 4 * PowerSeries.X ^ 2)⁻¹ := by
  have hconst : PowerSeries.constantCoeff
      (2 - 6 * PowerSeries.X + 4 * PowerSeries.X ^ 2 : PowerSeries ℂ) ≠ 0 := by
    have hc : PowerSeries.constantCoeff
        (2 - 6 * PowerSeries.X + 4 * PowerSeries.X ^ 2 : PowerSeries ℂ) = 2 := by
      simp [map_ofNat]
    rw [hc]
    norm_num
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact denom_mul_mk_gaussianMersenneLucas_eq

/-- Counterexample showing that at `λ₁ = 2, λ₂ = 1` the unadjusted symmetric-function expression
`(2 + 3i/2) S_n(λ₁ + [-λ₂]) - (5i/2 + 3) S_{n - 1}(λ₁ + [-λ₂])` fails to match `Gm_n` at
`n = 1` (`-1 - i ≠ 3 + 2i`; see `README.md#formalization-notes` for `arXiv:2303.03802v1`). -/
theorem not_thm5_literal_at_one :
    gaussianMersenneLucas 1 ≠
      (2 + 3 * Complex.I / 2) * symmSumTwo (2 : ℂ) (-(1 : ℂ)) 1 -
        (5 * Complex.I / 2 + 3) * symmSumTwo (2 : ℂ) (-(1 : ℂ)) ((1 : ℤ) - 1) := by
  have hs1 : symmSumTwo (2 : ℂ) (-(1 : ℂ)) 1 = 1 := by
    rw [symmSumTwo_one]
    norm_num
  have hs0 : symmSumTwo (2 : ℂ) (-(1 : ℂ)) ((1 : ℤ) - 1) = 1 := by
    rw [sub_self, symmSumTwo_zero]
  rw [gaussianMersenneLucas_one, hs1, hs0]
  intro heq
  have hre := congrArg Complex.re heq
  norm_num at hre

/-- Symmetric-function representation of `Gm_n` using negated second root `λ₁ = 2, λ₂ = -1`
(so `λ₁ - λ₂ = 3` and `λ₁ λ₂ = -2`):
`Gm_n = (2 + 3i/2) S_n(2 + [-(-1)]) - (5i/2 + 3) S_{n - 1}(2 + [-(-1)])`. -/
theorem gaussianMersenneLucas_eq_symmSumTwo_neg (n : ℕ) :
    gaussianMersenneLucas n =
      (2 + 3 * Complex.I / 2) * symmSumTwo (2 : ℂ) (-(-(1 : ℂ))) n -
        (5 * Complex.I / 2 + 3) * symmSumTwo (2 : ℂ) (-(-(1 : ℂ))) ((n : ℤ) - 1) := by
  have hps :
      PowerSeries.mk (fun k : ℕ ↦
          (2 + 3 * Complex.I / 2) * symmSumTwo (2 : ℂ) (-(-(1 : ℂ))) k -
            (5 * Complex.I / 2 + 3) * symmSumTwo (2 : ℂ) (-(-(1 : ℂ))) ((k : ℤ) - 1)) =
        PowerSeries.mk gaussianMersenneLucas := by
    have h1 := mk_symmSumTwo_neg_eq_inv (2 : ℂ) (-(1 : ℂ))
    have h2 := mk_symmSumTwo_neg_sub_one_eq_X_mul_inv (2 : ℂ) (-(1 : ℂ))
    have hdecomp :
        PowerSeries.mk (fun k : ℕ ↦
            (2 + 3 * Complex.I / 2) * symmSumTwo (2 : ℂ) (-(-(1 : ℂ))) k -
              (5 * Complex.I / 2 + 3) * symmSumTwo (2 : ℂ) (-(-(1 : ℂ))) ((k : ℤ) - 1)) =
          PowerSeries.C (2 + 3 * Complex.I / 2) *
              PowerSeries.mk (fun k : ℕ ↦ symmSumTwo (2 : ℂ) (-(-(1 : ℂ))) k) -
            PowerSeries.C (5 * Complex.I / 2 + 3) *
              PowerSeries.mk (fun k : ℕ ↦ symmSumTwo (2 : ℂ) (-(-(1 : ℂ))) ((k : ℤ) - 1)) := by
      ext k
      simp only [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C_mul]
    rw [hdecomp, h1, h2, mk_gaussianMersenneLucas_eq]
    have hconst1 : PowerSeries.constantCoeff
        (1 - PowerSeries.C (2 - -(1 : ℂ)) * PowerSeries.X -
          PowerSeries.C (2 * -(1 : ℂ)) * PowerSeries.X ^ 2 : PowerSeries ℂ) ≠ 0 := by
      simp
    have hconst2 : PowerSeries.constantCoeff
        (2 - 6 * PowerSeries.X + 4 * PowerSeries.X ^ 2 : PowerSeries ℂ) ≠ 0 := by
      have hc : PowerSeries.constantCoeff
          (2 - 6 * PowerSeries.X + 4 * PowerSeries.X ^ 2 : PowerSeries ℂ) = 2 := by
        simp [map_ofNat]
      rw [hc]
      norm_num
    have hden_eq : (2 - 6 * PowerSeries.X + 4 * PowerSeries.X ^ 2 : PowerSeries ℂ) =
        2 * (1 - PowerSeries.C (2 - -(1 : ℂ)) * PowerSeries.X -
          PowerSeries.C (2 * -(1 : ℂ)) * PowerSeries.X ^ 2) := by
      have h3 : (2 - -(1 : ℂ) : ℂ) = 3 := by norm_num
      have hneg2 : (2 * -(1 : ℂ) : ℂ) = -2 := by norm_num
      rw [h3, hneg2]
      have hc3 : PowerSeries.C (3 : ℂ) = 3 := map_ofNat PowerSeries.C 3
      have hc2 : PowerSeries.C (-2 : ℂ) = -2 := by rw [map_neg, map_ofNat]
      rw [hc3, hc2]
      ring
    have hnum_eq :
        2 * (PowerSeries.C (2 + 3 * Complex.I / 2) -
            PowerSeries.C (5 * Complex.I / 2 + 3) * PowerSeries.X) =
          PowerSeries.C (4 + 3 * Complex.I) -
            PowerSeries.C (6 + 5 * Complex.I) * PowerSeries.X := by
      have hc1 : (2 : PowerSeries ℂ) * PowerSeries.C (2 + 3 * Complex.I / 2) =
          PowerSeries.C (4 + 3 * Complex.I) := by
        rw [← map_ofNat PowerSeries.C 2, ← map_mul]
        congr 1
        ring
      have hc2 : (2 : PowerSeries ℂ) * PowerSeries.C (5 * Complex.I / 2 + 3) =
          PowerSeries.C (6 + 5 * Complex.I) := by
        rw [← map_ofNat PowerSeries.C 2, ← map_mul]
        congr 1
        ring
      calc
        2 * (PowerSeries.C (2 + 3 * Complex.I / 2) -
            PowerSeries.C (5 * Complex.I / 2 + 3) * PowerSeries.X)
          = 2 * PowerSeries.C (2 + 3 * Complex.I / 2) -
              (2 * PowerSeries.C (5 * Complex.I / 2 + 3)) * PowerSeries.X := by ring
        _ = PowerSeries.C (4 + 3 * Complex.I) -
              PowerSeries.C (6 + 5 * Complex.I) * PowerSeries.X := by rw [hc1, hc2]
    rw [← mul_assoc (PowerSeries.C (5 * Complex.I / 2 + 3)) PowerSeries.X, ← sub_mul]
    symm
    rw [eq_comm]
    refine (PowerSeries.eq_mul_inv_iff_mul_eq hconst2).mpr ?_
    set D₁ : PowerSeries ℂ :=
      1 - PowerSeries.C (2 - -(1 : ℂ)) * PowerSeries.X -
        PowerSeries.C (2 * -(1 : ℂ)) * PowerSeries.X ^ 2
    calc
      ((PowerSeries.C (2 + 3 * Complex.I / 2) -
          PowerSeries.C (5 * Complex.I / 2 + 3) * PowerSeries.X) * D₁⁻¹) *
            (2 - 6 * PowerSeries.X + 4 * PowerSeries.X ^ 2)
        = (2 * (PowerSeries.C (2 + 3 * Complex.I / 2) -
            PowerSeries.C (5 * Complex.I / 2 + 3) * PowerSeries.X)) * (D₁⁻¹ * D₁) := by
            rw [hden_eq]; ring
      _ = PowerSeries.C (4 + 3 * Complex.I) -
            PowerSeries.C (6 + 5 * Complex.I) * PowerSeries.X := by
            rw [PowerSeries.inv_mul_cancel D₁ hconst1, mul_one, hnum_eq]
  simpa [PowerSeries.coeff_mk] using (congrArg (PowerSeries.coeff n) hps).symm

/-- Symmetric-function representation of `Gm_n` via `S_n(λ₁ + λ₂)` with `λ₁ = 2, λ₂ = 1`:
`Gm_n = (2 + 3i/2) S_n(2 + 1) - (5i/2 + 3) S_{n - 1}(2 + 1)`. -/
theorem gaussianMersenneLucas_eq_symmSumTwo (n : ℕ) :
    gaussianMersenneLucas n =
      (2 + 3 * Complex.I / 2) * symmSumTwo (2 : ℂ) 1 n -
        (5 * Complex.I / 2 + 3) * symmSumTwo (2 : ℂ) 1 ((n : ℤ) - 1) := by
  simpa only [neg_neg] using gaussianMersenneLucas_eq_symmSumTwo_neg n

/-- Denominator-cleared generating identity for even Gaussian Mersenne Lucas numbers:
`(2 - 10z + 8z^2) * ∑_{n ≥ 0} Gm_{2n} z^n = 4 + 3i - (10 + 9i) z`. -/
theorem denom_mul_mk_gaussianMersenneLucas_even_eq :
    (2 - 10 * PowerSeries.X + 8 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ gaussianMersenneLucas (2 * n)) =
      PowerSeries.C (4 + 3 * Complex.I) -
        PowerSeries.C (10 + 9 * Complex.I) * PowerSeries.X := by
  have h1 := mk_symmSumTwo_neg_two_mul_eq_inv (2 : ℂ) (-(1 : ℂ))
  have h2 := mk_symmSumTwo_neg_two_mul_sub_one_eq_inv (2 : ℂ) (-(1 : ℂ))
  have hmk : PowerSeries.mk (fun n : ℕ ↦ gaussianMersenneLucas (2 * n)) =
      PowerSeries.C (2 + 3 * Complex.I / 2) *
          PowerSeries.mk (fun n : ℕ ↦ symmSumTwo (2 : ℂ) (-(-(1 : ℂ))) (2 * (n : ℤ))) -
        PowerSeries.C (5 * Complex.I / 2 + 3) *
          PowerSeries.mk (fun n : ℕ ↦ symmSumTwo (2 : ℂ) (-(-(1 : ℂ))) (2 * (n : ℤ) - 1)) := by
    ext n
    rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using gaussianMersenneLucas_eq_symmSumTwo_neg (2 * n)
  rw [hmk, h1, h2]
  set D : PowerSeries ℂ :=
    1 - PowerSeries.C ((2 - -(1 : ℂ)) ^ 2 + 2 * 2 * -(1 : ℂ)) * PowerSeries.X +
      PowerSeries.C ((2 : ℂ) ^ 2 * (-(1 : ℂ)) ^ 2) * PowerSeries.X ^ 2
  have hD_eq : 2 - 10 * PowerSeries.X + 8 * PowerSeries.X ^ 2 = 2 * D := by
    dsimp only [D]
    have ha : (2 - -(1 : ℂ)) ^ 2 + 2 * 2 * -(1 : ℂ) = (5 : ℂ) := by norm_num
    have hb : (2 : ℂ) ^ 2 * (-(1 : ℂ)) ^ 2 = 4 := by norm_num
    rw [ha, hb, map_ofNat, map_ofNat]
    ring
  have hD_const : PowerSeries.constantCoeff D ≠ 0 := by
    simp [D]
  have hC1 : (2 : PowerSeries ℂ) * PowerSeries.C (2 + 3 * Complex.I / 2) =
      PowerSeries.C (4 + 3 * Complex.I) := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]
    congr 1
    ring
  have hC2 : (2 : PowerSeries ℂ) * PowerSeries.C (5 * Complex.I / 2 + 3) =
      PowerSeries.C (6 + 5 * Complex.I) := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]
    congr 1
    ring
  have hcoeff1 : (2 - -(1 : ℂ) : ℂ) = 3 := by norm_num
  have hcoeff2 : (2 : ℂ) * -(1 : ℂ) = -2 := by norm_num
  have hcancel : (2 * D) * ((PowerSeries.C (2 + 3 * Complex.I / 2) * (1 + 2 * PowerSeries.X) -
      PowerSeries.C (5 * Complex.I / 2 + 3) * (3 * PowerSeries.X)) * D⁻¹) =
      2 * (PowerSeries.C (2 + 3 * Complex.I / 2) * (1 + 2 * PowerSeries.X) -
        PowerSeries.C (5 * Complex.I / 2 + 3) * (3 * PowerSeries.X)) := by
    calc
      (2 * D) * ((PowerSeries.C (2 + 3 * Complex.I / 2) * (1 + 2 * PowerSeries.X) -
          PowerSeries.C (5 * Complex.I / 2 + 3) * (3 * PowerSeries.X)) * D⁻¹)
        = 2 * ((PowerSeries.C (2 + 3 * Complex.I / 2) * (1 + 2 * PowerSeries.X) -
            PowerSeries.C (5 * Complex.I / 2 + 3) * (3 * PowerSeries.X)) * (D * D⁻¹)) := by ring
      _ = 2 * (PowerSeries.C (2 + 3 * Complex.I / 2) * (1 + 2 * PowerSeries.X) -
            PowerSeries.C (5 * Complex.I / 2 + 3) * (3 * PowerSeries.X)) := by
          rw [PowerSeries.mul_inv_cancel _ hD_const, mul_one]
  have hlin : PowerSeries.C (4 + 3 * Complex.I) * (1 + 2 * PowerSeries.X) -
      PowerSeries.C (6 + 5 * Complex.I) * (3 * PowerSeries.X) =
      PowerSeries.C (4 + 3 * Complex.I) -
        PowerSeries.C (10 + 9 * Complex.I) * PowerSeries.X := by
    have hnum : (2 : PowerSeries ℂ) * PowerSeries.C (4 + 3 * Complex.I) -
        3 * PowerSeries.C (6 + 5 * Complex.I) =
        -PowerSeries.C (10 + 9 * Complex.I) := by
      rw [← map_ofNat PowerSeries.C 2, ← map_ofNat PowerSeries.C 3, ← map_mul, ← map_mul,
        ← map_sub, ← map_neg]
      congr 1
      ring
    calc
      PowerSeries.C (4 + 3 * Complex.I) * (1 + 2 * PowerSeries.X) -
          PowerSeries.C (6 + 5 * Complex.I) * (3 * PowerSeries.X)
        = PowerSeries.C (4 + 3 * Complex.I) +
            (2 * PowerSeries.C (4 + 3 * Complex.I) - 3 * PowerSeries.C (6 + 5 * Complex.I)) *
              PowerSeries.X := by ring
      _ = PowerSeries.C (4 + 3 * Complex.I) -
            PowerSeries.C (10 + 9 * Complex.I) * PowerSeries.X := by
          rw [hnum]
          ring
  calc
    (2 - 10 * PowerSeries.X + 8 * PowerSeries.X ^ 2) * _
      = (2 * D) * ((PowerSeries.C (2 + 3 * Complex.I / 2) * (1 + 2 * PowerSeries.X) -
          PowerSeries.C (5 * Complex.I / 2 + 3) * (3 * PowerSeries.X)) * D⁻¹) := by
          rw [hD_eq]
          congr 1
          simp only [D, hcoeff1, hcoeff2]
          have hc3 : PowerSeries.C (3 : ℂ) = 3 := map_ofNat PowerSeries.C 3
          have hcm2 : PowerSeries.C (-2 : ℂ) = -2 := by rw [map_neg, map_ofNat]
          rw [hc3, hcm2]
          ring
    _ = 2 * (PowerSeries.C (2 + 3 * Complex.I / 2) * (1 + 2 * PowerSeries.X) -
          PowerSeries.C (5 * Complex.I / 2 + 3) * (3 * PowerSeries.X)) := hcancel
    _ = PowerSeries.C (4 + 3 * Complex.I) * (1 + 2 * PowerSeries.X) -
          PowerSeries.C (6 + 5 * Complex.I) * (3 * PowerSeries.X) := by
          calc
            2 * (PowerSeries.C (2 + 3 * Complex.I / 2) * (1 + 2 * PowerSeries.X) -
                PowerSeries.C (5 * Complex.I / 2 + 3) * (3 * PowerSeries.X))
              = (2 * PowerSeries.C (2 + 3 * Complex.I / 2)) * (1 + 2 * PowerSeries.X) -
                  (2 * PowerSeries.C (5 * Complex.I / 2 + 3)) * (3 * PowerSeries.X) := by ring
            _ = _ := by rw [hC1, hC2]
    _ = PowerSeries.C (4 + 3 * Complex.I) -
          PowerSeries.C (10 + 9 * Complex.I) * PowerSeries.X := hlin

/-- Rational generating function of even Gaussian Mersenne Lucas numbers:
`∑_{n ≥ 0} Gm_{2n} z^n = (4 + 3i - (10 + 9i) z) * (2 - 10z + 8z^2)⁻¹`. -/
theorem mk_gaussianMersenneLucas_even_eq :
    PowerSeries.mk (fun n : ℕ ↦ gaussianMersenneLucas (2 * n)) =
      (PowerSeries.C (4 + 3 * Complex.I) - PowerSeries.C (10 + 9 * Complex.I) * PowerSeries.X) *
        (2 - 10 * PowerSeries.X + 8 * PowerSeries.X ^ 2)⁻¹ := by
  have hconst : PowerSeries.constantCoeff
      (2 - 10 * PowerSeries.X + 8 * PowerSeries.X ^ 2 : PowerSeries ℂ) ≠ 0 := by
    have hc : PowerSeries.constantCoeff
        (2 - 10 * PowerSeries.X + 8 * PowerSeries.X ^ 2 : PowerSeries ℂ) = 2 := by
      simp [map_ofNat]
    rw [hc]
    norm_num
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact denom_mul_mk_gaussianMersenneLucas_even_eq

/-- Denominator-cleared generating identity for odd Gaussian Mersenne Lucas numbers:
`(2 - 10z + 8z^2) * ∑_{n ≥ 0} Gm_{2n + 1} z^n = 6 + 4i - (12 + 10i) z`. -/
theorem denom_mul_mk_gaussianMersenneLucas_odd_eq :
    (2 - 10 * PowerSeries.X + 8 * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ gaussianMersenneLucas (2 * n + 1)) =
      PowerSeries.C (6 + 4 * Complex.I) -
        PowerSeries.C (12 + 10 * Complex.I) * PowerSeries.X := by
  have h1 := mk_symmSumTwo_neg_two_mul_add_one_eq_inv (2 : ℂ) (-(1 : ℂ))
  have h2 := mk_symmSumTwo_neg_two_mul_eq_inv (2 : ℂ) (-(1 : ℂ))
  have hmk : PowerSeries.mk (fun n : ℕ ↦ gaussianMersenneLucas (2 * n + 1)) =
      PowerSeries.C (2 + 3 * Complex.I / 2) *
          PowerSeries.mk (fun n : ℕ ↦ symmSumTwo (2 : ℂ) (-(-(1 : ℂ))) (2 * (n : ℤ) + 1)) -
        PowerSeries.C (5 * Complex.I / 2 + 3) *
          PowerSeries.mk (fun n : ℕ ↦ symmSumTwo (2 : ℂ) (-(-(1 : ℂ))) (2 * (n : ℤ))) := by
    ext n
    rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      gaussianMersenneLucas_eq_symmSumTwo_neg (2 * n + 1)
  rw [hmk, h1, h2]
  set D : PowerSeries ℂ :=
    1 - PowerSeries.C ((2 - -(1 : ℂ)) ^ 2 + 2 * 2 * -(1 : ℂ)) * PowerSeries.X +
      PowerSeries.C ((2 : ℂ) ^ 2 * (-(1 : ℂ)) ^ 2) * PowerSeries.X ^ 2
  have hD_eq : 2 - 10 * PowerSeries.X + 8 * PowerSeries.X ^ 2 = 2 * D := by
    dsimp only [D]
    have ha : (2 - -(1 : ℂ)) ^ 2 + 2 * 2 * -(1 : ℂ) = (5 : ℂ) := by norm_num
    have hb : (2 : ℂ) ^ 2 * (-(1 : ℂ)) ^ 2 = 4 := by norm_num
    rw [ha, hb, map_ofNat, map_ofNat]
    ring
  have hD_const : PowerSeries.constantCoeff D ≠ 0 := by
    simp [D]
  have hC1 : (2 : PowerSeries ℂ) * PowerSeries.C (2 + 3 * Complex.I / 2) =
      PowerSeries.C (4 + 3 * Complex.I) := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]
    congr 1
    ring
  have hC2 : (2 : PowerSeries ℂ) * PowerSeries.C (5 * Complex.I / 2 + 3) =
      PowerSeries.C (6 + 5 * Complex.I) := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]
    congr 1
    ring
  have hcoeff1 : (2 - -(1 : ℂ) : ℂ) = 3 := by norm_num
  have hcoeff2 : (2 : ℂ) * -(1 : ℂ) = -2 := by norm_num
  have hcancel : (2 * D) * ((PowerSeries.C (2 + 3 * Complex.I / 2) * 3 -
      PowerSeries.C (5 * Complex.I / 2 + 3) * (1 + 2 * PowerSeries.X)) * D⁻¹) =
      2 * (PowerSeries.C (2 + 3 * Complex.I / 2) * 3 -
        PowerSeries.C (5 * Complex.I / 2 + 3) * (1 + 2 * PowerSeries.X)) := by
    calc
      (2 * D) * ((PowerSeries.C (2 + 3 * Complex.I / 2) * 3 -
          PowerSeries.C (5 * Complex.I / 2 + 3) * (1 + 2 * PowerSeries.X)) * D⁻¹)
        = 2 * ((PowerSeries.C (2 + 3 * Complex.I / 2) * 3 -
            PowerSeries.C (5 * Complex.I / 2 + 3) * (1 + 2 * PowerSeries.X)) * (D * D⁻¹)) := by
            ring
      _ = 2 * (PowerSeries.C (2 + 3 * Complex.I / 2) * 3 -
            PowerSeries.C (5 * Complex.I / 2 + 3) * (1 + 2 * PowerSeries.X)) := by
          rw [PowerSeries.mul_inv_cancel _ hD_const, mul_one]
  have hlin : PowerSeries.C (4 + 3 * Complex.I) * 3 -
      PowerSeries.C (6 + 5 * Complex.I) * (1 + 2 * PowerSeries.X) =
      PowerSeries.C (6 + 4 * Complex.I) -
        PowerSeries.C (12 + 10 * Complex.I) * PowerSeries.X := by
    have h0 : 3 * PowerSeries.C (4 + 3 * Complex.I) - PowerSeries.C (6 + 5 * Complex.I) =
        PowerSeries.C (6 + 4 * Complex.I) := by
      rw [← map_ofNat PowerSeries.C 3, ← map_mul, ← map_sub]
      congr 1
      ring
    have h1' : 2 * PowerSeries.C (6 + 5 * Complex.I) = PowerSeries.C (12 + 10 * Complex.I) := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]
      congr 1
      ring
    calc
      PowerSeries.C (4 + 3 * Complex.I) * 3 -
          PowerSeries.C (6 + 5 * Complex.I) * (1 + 2 * PowerSeries.X)
        = (3 * PowerSeries.C (4 + 3 * Complex.I) - PowerSeries.C (6 + 5 * Complex.I)) -
            (2 * PowerSeries.C (6 + 5 * Complex.I)) * PowerSeries.X := by ring
      _ = PowerSeries.C (6 + 4 * Complex.I) -
            PowerSeries.C (12 + 10 * Complex.I) * PowerSeries.X := by rw [h0, h1']
  calc
    (2 - 10 * PowerSeries.X + 8 * PowerSeries.X ^ 2) * _
      = (2 * D) * ((PowerSeries.C (2 + 3 * Complex.I / 2) * 3 -
          PowerSeries.C (5 * Complex.I / 2 + 3) * (1 + 2 * PowerSeries.X)) * D⁻¹) := by
          rw [hD_eq]
          congr 1
          simp only [D, hcoeff1, hcoeff2]
          have hc3 : PowerSeries.C (3 : ℂ) = 3 := map_ofNat PowerSeries.C 3
          have hcm2 : PowerSeries.C (-2 : ℂ) = -2 := by rw [map_neg, map_ofNat]
          rw [hc3, hcm2]
          ring
    _ = 2 * (PowerSeries.C (2 + 3 * Complex.I / 2) * 3 -
          PowerSeries.C (5 * Complex.I / 2 + 3) * (1 + 2 * PowerSeries.X)) := hcancel
    _ = PowerSeries.C (4 + 3 * Complex.I) * 3 -
          PowerSeries.C (6 + 5 * Complex.I) * (1 + 2 * PowerSeries.X) := by
          calc
            2 * (PowerSeries.C (2 + 3 * Complex.I / 2) * 3 -
                PowerSeries.C (5 * Complex.I / 2 + 3) * (1 + 2 * PowerSeries.X))
              = (2 * PowerSeries.C (2 + 3 * Complex.I / 2)) * 3 -
                  (2 * PowerSeries.C (5 * Complex.I / 2 + 3)) * (1 + 2 * PowerSeries.X) := by ring
            _ = _ := by rw [hC1, hC2]
    _ = PowerSeries.C (6 + 4 * Complex.I) -
          PowerSeries.C (12 + 10 * Complex.I) * PowerSeries.X := hlin

/-- Rational generating function of odd Gaussian Mersenne Lucas numbers:
`∑_{n ≥ 0} Gm_{2n + 1} z^n = (6 + 4i - (12 + 10i) z) * (2 - 10z + 8z^2)⁻¹`. -/
theorem mk_gaussianMersenneLucas_odd_eq :
    PowerSeries.mk (fun n : ℕ ↦ gaussianMersenneLucas (2 * n + 1)) =
      (PowerSeries.C (6 + 4 * Complex.I) - PowerSeries.C (12 + 10 * Complex.I) * PowerSeries.X) *
        (2 - 10 * PowerSeries.X + 8 * PowerSeries.X ^ 2)⁻¹ := by
  have hconst : PowerSeries.constantCoeff
      (2 - 10 * PowerSeries.X + 8 * PowerSeries.X ^ 2 : PowerSeries ℂ) ≠ 0 := by
    have hc : PowerSeries.constantCoeff
        (2 - 10 * PowerSeries.X + 8 * PowerSeries.X ^ 2 : PowerSeries ℂ) = 2 := by
      simp [map_ofNat]
    rw [hc]
    norm_num
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact denom_mul_mk_gaussianMersenneLucas_odd_eq

end GaussianMersenneLucasNumbers

end Papers.arxiv_2303_03802
