module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad-Titus Spătaru, "Runs of Consecutive
   Integers Having the Same Number of Divisors", arXiv:2301.04464,
   https://arxiv.org/abs/2301.04464, DOI: https://doi.org/10.46787/pump.v6i0.3621. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Basic Definitions and Divisor-Factor Helpers for Consecutive Equal-Divisor Runs

This module introduces `longestEqualDivisorsRun`, formalizing $\ell_N$, the length of the longest
run of consecutive positive integers strictly smaller than $N$ having the same number of divisors,
together with its order-theoretic API, small concrete witnesses, and shared divisor/prime-factor
estimates used in the proofs of the elementary and sieve bounds.

## Main declarations

- `longestEqualDivisorsRun`, `longestEqualDivisorsRun_def`, `longestEqualDivisorsRun_lt`,
  `longestEqualDivisorsRun_le_pred`, `le_longestEqualDivisorsRun`,
  `exists_consecutive_eq_divisors_card`, `longestEqualDivisorsRun_mono`
- `two_le_longestEqualDivisorsRun`, `longestEqualDivisorsRun_four`,
  `three_le_longestEqualDivisorsRun`
- `two_pow_cardDistinctFactors_le_divisors_card`, `divisors_card_le_two_pow_cardFactors`,
  `cardFactors_eq_sum_primeFactors_padicValNat`, `cardDistinctFactors_prod_Icc_ge`

## Source correspondence

`main.tex` (Section 1 and Section 2):
- `\ell_N`: `longestEqualDivisorsRun`
- `2^{\omega(n)} \le d(n) \le 2^{\Omega(n)}`: `two_pow_cardDistinctFactors_le_divisors_card`,
  `divisors_card_le_two_pow_cardFactors`
- `\omega((n+1)\cdots(n+k)) \ge \sum_{i=1}^k \omega(n+i) - \sum_{p \le k} k/p`:
  `cardDistinctFactors_prod_Icc_ge`

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace Papers.arxiv_2301_04464

/-! ### Longest Run of Consecutive Integers with Equal Divisor Counts -/

/-- The length `\ell_N` of the longest run of consecutive positive integers strictly smaller than
`N` having the same number of positive divisors. -/
noncomputable def longestEqualDivisorsRun (N : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ n : ℕ, (∀ i ∈ Finset.Icc 1 k, n + i < N) ∧
    ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k,
      (n + i).divisors.card = (n + j).divisors.card }

/-- Defining equation for `longestEqualDivisorsRun`. -/
lemma longestEqualDivisorsRun_def (N : ℕ) :
    longestEqualDivisorsRun N =
      sSup { k : ℕ | ∃ n : ℕ, (∀ i ∈ Finset.Icc 1 k, n + i < N) ∧
        ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k,
          (n + i).divisors.card = (n + j).divisors.card } := rfl

private lemma mem_longestEqualDivisorsRunSet_zero (N : ℕ) :
    (0 : ℕ) ∈ { k : ℕ | ∃ n : ℕ, (∀ i ∈ Finset.Icc 1 k, n + i < N) ∧
      ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k,
        (n + i).divisors.card = (n + j).divisors.card } :=
  ⟨0, fun i hi ↦ by simp at hi, fun i hi ↦ by simp at hi⟩

private lemma bddAbove_longestEqualDivisorsRunSet (N : ℕ) :
    BddAbove { k : ℕ | ∃ n : ℕ, (∀ i ∈ Finset.Icc 1 k, n + i < N) ∧
      ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k,
        (n + i).divisors.card = (n + j).divisors.card } := by
  refine ⟨N, fun k hk ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Nat.zero_le N
  · rcases hk with ⟨n, hlt, _⟩
    have hmem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hkpos, le_rfl⟩
    have hnk := hlt k hmem
    omega

/-- For `1 ≤ N`, any run of positive integers strictly below `N` has length strictly less than
`N`. -/
theorem longestEqualDivisorsRun_lt {N : ℕ} (hN : 1 ≤ N) : longestEqualDivisorsRun N < N := by
  rw [longestEqualDivisorsRun_def]
  have hle : sSup { k : ℕ | ∃ n : ℕ, (∀ i ∈ Finset.Icc 1 k, n + i < N) ∧
      ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k,
        (n + i).divisors.card = (n + j).divisors.card } ≤ N - 1 := by
    refine csSup_le ⟨0, mem_longestEqualDivisorsRunSet_zero N⟩ fun k hk ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact Nat.zero_le _
    · rcases hk with ⟨n, hlt, _⟩
      have hnk := hlt k (Finset.mem_Icc.mpr ⟨hkpos, le_rfl⟩)
      omega
  omega

/-- For `1 ≤ N`, `longestEqualDivisorsRun N ≤ N - 1`. -/
theorem longestEqualDivisorsRun_le_pred {N : ℕ} (hN : 1 ≤ N) :
    longestEqualDivisorsRun N ≤ N - 1 :=
  Nat.le_sub_one_of_lt (longestEqualDivisorsRun_lt hN)

/-- Any witnessed run of `k` consecutive integers strictly below `N` with equal divisor counts
gives a lower bound `k ≤ longestEqualDivisorsRun N`. -/
theorem le_longestEqualDivisorsRun {N k n : ℕ}
    (hlt : ∀ i ∈ Finset.Icc 1 k, n + i < N)
    (heq : ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 k,
      (n + i).divisors.card = (n + j).divisors.card) :
    k ≤ longestEqualDivisorsRun N :=
  le_csSup (bddAbove_longestEqualDivisorsRunSet N) ⟨n, hlt, heq⟩

/-- There exists a starting offset `n` witnessing a run of length `longestEqualDivisorsRun N`
strictly below `N` with constant number of divisors. -/
theorem exists_consecutive_eq_divisors_card {N : ℕ} :
    ∃ n : ℕ, (∀ i ∈ Finset.Icc 1 (longestEqualDivisorsRun N), n + i < N) ∧
      ∀ i ∈ Finset.Icc 1 (longestEqualDivisorsRun N),
        ∀ j ∈ Finset.Icc 1 (longestEqualDivisorsRun N),
          (n + i).divisors.card = (n + j).divisors.card :=
  Nat.sSup_mem ⟨0, mem_longestEqualDivisorsRunSet_zero N⟩
    (bddAbove_longestEqualDivisorsRunSet N)

/-- `longestEqualDivisorsRun` is monotone in `N`. -/
theorem longestEqualDivisorsRun_mono : Monotone longestEqualDivisorsRun := by
  intro M N hMN
  obtain ⟨n, hlt, heq⟩ := exists_consecutive_eq_divisors_card (N := M)
  exact le_longestEqualDivisorsRun (fun i hi ↦ (hlt i hi).trans_le hMN) heq

/-- Non-vacuity witness: `d(2) = d(3) = 2` yields `2 ≤ longestEqualDivisorsRun N` for `4 ≤ N`. -/
theorem two_le_longestEqualDivisorsRun {N : ℕ} (hN : 4 ≤ N) :
    2 ≤ longestEqualDivisorsRun N := by
  refine le_longestEqualDivisorsRun (n := 1) (fun i hi ↦ ?_) (fun i hi j hj ↦ ?_)
  · rw [Finset.mem_Icc] at hi; omega
  · exact (by decide : ∀ a ∈ Finset.Icc 1 2, ∀ b ∈ Finset.Icc 1 2,
      (1 + a).divisors.card = (1 + b).divisors.card) i hi j hj

/-- Exact value at `N = 4`: `longestEqualDivisorsRun 4 = 2`. -/
theorem longestEqualDivisorsRun_four : longestEqualDivisorsRun 4 = 2 := by
  refine le_antisymm ?_ (two_le_longestEqualDivisorsRun le_rfl)
  by_contra! hgt
  have hle : longestEqualDivisorsRun 4 ≤ 3 := longestEqualDivisorsRun_le_pred (by omega)
  have h3 : longestEqualDivisorsRun 4 = 3 := by omega
  obtain ⟨n, hlt, heq⟩ := exists_consecutive_eq_divisors_card (N := 4)
  rw [h3] at hlt heq
  have hn3 : n + 3 < 4 := hlt 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hn0 : n = 0 := by omega
  have h12 := heq 1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [hn0] at h12
  exact absurd h12 (by decide)

/-- Non-vacuity witness: `d(33) = d(34) = d(35) = 4` yields `3 ≤ longestEqualDivisorsRun N` for
`36 ≤ N`. -/
theorem three_le_longestEqualDivisorsRun {N : ℕ} (hN : 36 ≤ N) :
    3 ≤ longestEqualDivisorsRun N := by
  refine le_longestEqualDivisorsRun (n := 32) (fun i hi ↦ ?_) (fun i hi j hj ↦ ?_)
  · rw [Finset.mem_Icc] at hi; omega
  · exact (by decide : ∀ a ∈ Finset.Icc 1 3, ∀ b ∈ Finset.Icc 1 3,
      (32 + a).divisors.card = (32 + b).divisors.card) i hi j hj

/-! ### Divisor Counting and Prime Factor Helpers -/

/-- For every positive integer `n`, `2 ^ ω(n) ≤ d(n)`. -/
theorem two_pow_cardDistinctFactors_le_divisors_card {n : ℕ} (hn : 1 ≤ n) :
    2 ^ ω n ≤ n.divisors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    Nat.card_divisors (by omega : n ≠ 0)]
  calc 2 ^ n.primeFactors.card
      = ∏ _ ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
        refine Finset.prod_le_prod fun p hp ↦ ?_
        have hpos : 0 < n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
            (by omega) (Nat.dvd_of_mem_primeFactors hp)
        omega

/-- For every positive integer `n`, `d(n) ≤ 2 ^ Ω(n)`. -/
theorem divisors_card_le_two_pow_cardFactors {n : ℕ} (hn : 1 ≤ n) :
    n.divisors.card ≤ 2 ^ Ω n := by
  rw [Nat.card_divisors (by omega : n ≠ 0), ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization]
  calc ∏ p ∈ n.primeFactors, (n.factorization p + 1)
      ≤ ∏ p ∈ n.primeFactors, 2 ^ (n.factorization p) :=
        Finset.prod_le_prod fun _ _ ↦ Nat.lt_two_pow_self
    _ = 2 ^ ∑ p ∈ n.primeFactors, n.factorization p := by rw [Finset.prod_pow_eq_pow_sum]

/-- For every positive integer `n`, `Ω(n) = ∑ p ∈ n.primeFactors, padicValNat p n`. -/
theorem cardFactors_eq_sum_primeFactors_padicValNat {n : ℕ} (hn : 1 ≤ n) :
    Ω n = ∑ p ∈ n.primeFactors, padicValNat p n := by
  have hn0 : n ≠ 0 := by omega
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  refine le_antisymm ?_ ?_
  · rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp_prime.ne_one hn0]
    exact (hp_prime.pow_dvd_iff_le_factorization hn0).mpr le_rfl
  · rw [← hp_prime.pow_dvd_iff_le_factorization hn0, Nat.padicValNat_def]
    exact pow_multiplicity_dvd p n

private lemma card_filter_dvd_add_le {n k p : ℕ} (hp : 1 ≤ p) :
    (((Finset.Icc 1 k).filter (fun i ↦ p ∣ n + i)).card : ℝ) ≤
      (k : ℝ) / (p : ℝ) + 1 := by
  set s := (Finset.Icc 1 k).filter (fun i ↦ p ∣ n + i)
  by_cases hs : s.Nonempty
  · set i₀ := s.min' hs
    have hi₀_mem : i₀ ∈ s := s.min'_mem hs
    have hi₀_Icc : i₀ ∈ Finset.Icc 1 k := (Finset.mem_filter.mp hi₀_mem).1
    have hi₀_dvd : p ∣ n + i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_ge : 1 ≤ i₀ := (Finset.mem_Icc.mp hi₀_Icc).1
    have hcard_le : s.card ≤ (k - 1) / p + 1 := by
      have himg : s.image (fun i ↦ (i - i₀) / p) ⊆ Finset.range ((k - 1) / p + 1) := by
        intro q hq
        rw [Finset.mem_image] at hq
        rcases hq with ⟨i, hi, rfl⟩
        have hi_Icc : i ∈ Finset.Icc 1 k := (Finset.mem_filter.mp hi).1
        have hi_le : i ≤ k := (Finset.mem_Icc.mp hi_Icc).2
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.div_le_div_right (by omega)
      have hinj : Set.InjOn (fun i ↦ (i - i₀) / p) s := by
        intro a ha b hb hab
        dsimp only at hab
        have ha_le : i₀ ≤ a := s.min'_le a ha
        have hb_le : i₀ ≤ b := s.min'_le b hb
        have ha_dvd : p ∣ a - i₀ := by
          have ha_d : p ∣ n + a := (Finset.mem_filter.mp ha).2
          have hsub : p ∣ (n + a) - (n + i₀) := Nat.dvd_sub ha_d hi₀_dvd
          rwa [show n + a - (n + i₀) = a - i₀ by omega] at hsub
        have hb_dvd : p ∣ b - i₀ := by
          have hb_d : p ∣ n + b := (Finset.mem_filter.mp hb).2
          have hsub : p ∣ (n + b) - (n + i₀) := Nat.dvd_sub hb_d hi₀_dvd
          rwa [show n + b - (n + i₀) = b - i₀ by omega] at hsub
        have hmul : a - i₀ = b - i₀ := by
          calc a - i₀ = p * ((a - i₀) / p) := (Nat.mul_div_cancel' ha_dvd).symm
            _ = p * ((b - i₀) / p) := by rw [hab]
            _ = b - i₀ := Nat.mul_div_cancel' hb_dvd
        omega
      calc s.card = (s.image (fun i ↦ (i - i₀) / p)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range ((k - 1) / p + 1)).card := Finset.card_le_card himg
        _ = (k - 1) / p + 1 := Finset.card_range _
    have hnat_div : (k - 1) / p ≤ k / p := Nat.div_le_div_right (Nat.sub_le k 1)
    have hreal_div : ((k / p : ℕ) : ℝ) ≤ (k : ℝ) / (p : ℝ) := by
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      rw [le_div_iff₀ hp0]
      exact_mod_cast Nat.div_mul_le_self k p
    have h1 : (s.card : ℝ) ≤ ((k / p : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le.trans (by omega)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    simp only [hs, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma card_filter_dvd_le_one_of_gt {n k p : ℕ} (hp : k < p) :
    ((Finset.Icc 1 k).filter (fun i ↦ p ∣ n + i)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
  wlog hab : a ≤ b generalizing a b
  · exact (this b hb a ha (le_of_not_ge hab)).symm
  have hdvd : p ∣ b - a := by
    have hsub : p ∣ (n + b) - (n + a) := Nat.dvd_sub hb.2 ha.2
    rwa [show n + b - (n + a) = b - a by omega] at hsub
  have hlt : b - a < p := by omega
  have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  omega

/-- Lower bound on the number of distinct prime factors of a product of `k` consecutive positive
integers: `ω ((n + 1)⋯(n + k)) ≥ ∑_{i=1}^k ω(n + i) - ∑_{p ≤ k} k / p`. -/
theorem cardDistinctFactors_prod_Icc_ge (n k : ℕ) :
    ((∑ i ∈ Finset.Icc 1 k, ω (n + i) : ℕ) : ℝ) -
        ∑ p ∈ Nat.primesLE k, (k : ℝ) / (p : ℝ) ≤
      (ω (∏ i ∈ Finset.Icc 1 k, (n + i)) : ℝ) := by
  set P := ∏ i ∈ Finset.Icc 1 k, (n + i)
  have hP_ne : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega
  have hsum_eq : ∑ i ∈ Finset.Icc 1 k, ω (n + i) =
      ∑ p ∈ P.primeFactors, ((Finset.Icc 1 k).filter (fun i ↦ p ∣ n + i)).card := by
    have hsub : ∀ i ∈ Finset.Icc 1 k, (n + i).primeFactors ⊆ P.primeFactors := fun i hi ↦
      Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun j ↦ n + j) hi) hP_ne
    calc ∑ i ∈ Finset.Icc 1 k, ω (n + i)
        = ∑ i ∈ Finset.Icc 1 k, ∑ p ∈ (n + i).primeFactors, 1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, Finset.card_eq_sum_ones]
      _ = ∑ i ∈ Finset.Icc 1 k,
            ∑ p ∈ P.primeFactors, if p ∈ (n + i).primeFactors then 1 else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext p
          simp only [Finset.mem_filter]
          exact ⟨fun hp ↦ ⟨hsub i hi hp, hp⟩, fun ⟨_, hp⟩ ↦ hp⟩
      _ = ∑ p ∈ P.primeFactors,
            ∑ i ∈ Finset.Icc 1 k, if p ∈ (n + i).primeFactors then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ P.primeFactors, ((Finset.Icc 1 k).filter (fun i ↦ p ∣ n + i)).card := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi1 : i ≠ 0 := by rw [Finset.mem_Icc] at hi; omega
          simp [Nat.mem_primeFactors, hp_prime, hi1]
  have hterm : ∀ p ∈ P.primeFactors,
      (((Finset.Icc 1 k).filter (fun i ↦ p ∣ n + i)).card : ℝ) ≤
        1 + if p ∈ Nat.primesLE k then (k : ℝ) / (p : ℝ) else 0 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hpk : p ≤ k
    · have hp_mem : p ∈ Nat.primesLE k := Nat.mem_primesLE.mpr ⟨hpk, hp_prime⟩
      rw [ite_eq_left hp_mem]
      linarith [card_filter_dvd_add_le (n := n) (k := k) hp_prime.one_le]
    · have hp_not : p ∉ Nat.primesLE k := fun h ↦ hpk (Nat.le_of_mem_primesLE h)
      rw [ite_eq_right hp_not, add_zero]
      exact_mod_cast card_filter_dvd_le_one_of_gt (n := n) (Nat.lt_of_not_ge hpk)
  have hsum_le : ((∑ i ∈ Finset.Icc 1 k, ω (n + i) : ℕ) : ℝ) ≤
      (ω P : ℝ) + ∑ p ∈ Nat.primesLE k, (k : ℝ) / (p : ℝ) := by
    rw [hsum_eq, Nat.cast_sum]
    calc ∑ p ∈ P.primeFactors, (((Finset.Icc 1 k).filter (fun i ↦ p ∣ n + i)).card : ℝ)
        ≤ ∑ p ∈ P.primeFactors, (1 + if p ∈ Nat.primesLE k then (k : ℝ) / (p : ℝ) else 0) :=
          Finset.sum_le_sum hterm
      _ = (P.primeFactors.card : ℝ) +
            ∑ p ∈ P.primeFactors, if p ∈ Nat.primesLE k then (k : ℝ) / (p : ℝ) else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (ω P : ℝ) + ∑ p ∈ P.primeFactors ∩ Nat.primesLE k, (k : ℝ) / (p : ℝ) := by
          rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter]
      _ ≤ (ω P : ℝ) + ∑ p ∈ Nat.primesLE k, (k : ℝ) / (p : ℝ) :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ ↦ by positivity)
  linarith

end Papers.arxiv_2301_04464
