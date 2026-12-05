module

/- Source paper attribution (adapted work):
Title: A Formula for the Number of $k$-almost Primes
Authors: Steven Creech
Source: arXiv:2310.14989 (v1), https://arxiv.org/abs/2310.14989v1
Copyright: Copyright (c) 2023 Steven Creech
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.NumberTheory.CongruentPrimes.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.AlmostPrime
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Nat.Squarefree
import TauCeti.NumberTheory.PrimeCounting

/-!
# Counting Functions and Recursive Sums for $k$-Almost Primes

Formalizes the $k$-almost prime counting function $\pi_k(x)$ (`Nat.almostPrimeCount`), the
square-free $k$-almost prime counting function $\pi_k^*(x)$ (`Nat.sqfreeAlmostPrimeCount`),
smallest-prime-factor filtered counts (`Nat.semiprimeCountWithMinFac`,
`Nat.sqfreeSemiprimeCountWithMinFac`, `Nat.almostPrimeCountMinFacGe`,
`Nat.sqfreeAlmostPrimeCountMinFacGe`), prime-index bridges for `Nat.nthPrimeOne`, and the
recursive and explicit $(k - 1)$-tuple iterated prime-counting sums (`Nat.almostPrimeSum`,
`Nat.sqfreeAlmostPrimeSum`, `Nat.almostPrimeTupleSet`, `Nat.sqfreeAlmostPrimeTupleSet`)
from Steven Creech, *A Formula for the Number of $k$-almost Primes* (`arXiv:2310.14989v1`).

## Main declarations

- `Papers.arxiv_2310_14989.almostPrimeCount`, `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount`:
  counting functions $\pi_k(x)$ and $\pi_k^*(x)$ for integers $1 \le n \le x$ with $\Omega(n) = k$.
- `Papers.arxiv_2310_14989.semiprimeCountWithMinFac`,
  `Papers.arxiv_2310_14989.sqfreeSemiprimeCountWithMinFac`,
  `Papers.arxiv_2310_14989.almostPrimeCountMinFacGe`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCountMinFacGe`: semiprime and $k$-almost prime counts
  restricted by exact or lower-bounded smallest prime factor.
- `Papers.arxiv_2310_14989.nthPrimeOne_le_iff_le_primeCounting`,
  `Papers.arxiv_2310_14989.nthPrimeOne_le_real_iff_le_primeCounting`,
  `Papers.arxiv_2310_14989.primeCounting_nthPrimeOne`,
  `Papers.arxiv_2310_14989.primeCounting_nthPrimeOne_sub_one`,
  `Papers.arxiv_2310_14989.pow_cardFactors_minFac_le`,
  `Papers.arxiv_2310_14989.IsAlmostPrime.minFac_le_rpow`,
  `Papers.arxiv_2310_14989.nat_le_floor_div_iff`: prime-index, smallest-prime-factor root, and
  division-floor bridges.
- `Papers.arxiv_2310_14989.almostPrimeSum`, `Papers.arxiv_2310_14989.sqfreeAlmostPrimeSum`,
  `Papers.arxiv_2310_14989.almostPrimeTupleSet`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeTupleSet`,
  `Papers.arxiv_2310_14989.almostPrimeSum_eq_sum_tuple`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeSum_eq_sum_tuple`: inductive and explicit
  $(k - 1)$-tuple forms of the nested prime-counting formulas.

## Source correspondence

- `main.tex` (`arXiv:2310.14989v1`), Section 1:
  - Definition of $\pi_k(x)$ (lines 57–59): `Papers.arxiv_2310_14989.almostPrimeCount`.
  - Definition of $\pi_k^*(x)$ (lines 61–63): `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount`.
  - Theorem 1.1 RHS sums (Equations `(3)` and `(4)`, lines 80–86) and Lemma 3.1 RHS sums
    (Equations `(5)` and `(6)`, lines 137–145): `Papers.arxiv_2310_14989.almostPrimeSum`,
    `Papers.arxiv_2310_14989.sqfreeAlmostPrimeSum`,
    `Papers.arxiv_2310_14989.almostPrimeTupleSet`,
    `Papers.arxiv_2310_14989.sqfreeAlmostPrimeTupleSet`.

## Formalization notes

See `README.md#formalization-notes` for the subscript correction replacing the literal
$p_1 p_2 \cdots p_{k-1}$ in Equations `(3)`–`(6)` with $p_{i_1} p_{i_2} \cdots p_{i_{k-1}}$.
-/

@[expose] public section

open Finset
open scoped ArithmeticFunction.Omega
open Nat (nthPrimeOne nthPrimeOne_def nthPrimeOne_pos nthPrimeOne_prime two_le_nthPrimeOne
  nthPrimeOne_one nthPrimeOne_two nthPrimeOne_three nthPrimeOne_four nthPrimeOne_five
  nthPrimeOne_count_add_one nthPrimeOne_lt_nthPrimeOne nthPrimeOne_le_nthPrimeOne
  strictMonoOn_nthPrimeOne exists_nthPrimeOne_eq isAlmostPrime_zero_iff isAlmostPrime_one_iff)

namespace Papers.arxiv_2310_14989

/-! ### Counting functions for $k$-almost primes and square-free $k$-almost primes -/

/-- The $k$-almost prime counting function $\pi_k(x) = \#\{1 \le n \le x : \Omega(n) = k\}$. -/
noncomputable def almostPrimeCount (k : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (Nat.IsAlmostPrime k)).card

/-- Definitional unfolding of `Nat.almostPrimeCount`. -/
theorem almostPrimeCount_def (k : ℕ) (x : ℝ) :
    almostPrimeCount k x = ((Finset.Icc 1 ⌊x⌋₊).filter (Nat.IsAlmostPrime k)).card := rfl

/-- The square-free $k$-almost prime counting function
$\pi_k^*(x) = \#\{1 \le n \le x : \Omega(n) = k,\ n \text{ square-free}\}$. -/
noncomputable def sqfreeAlmostPrimeCount (k : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ Nat.IsAlmostPrime k n ∧ Squarefree n).card

/-- Definitional unfolding of `Nat.sqfreeAlmostPrimeCount`. -/
theorem sqfreeAlmostPrimeCount_def (k : ℕ) (x : ℝ) :
    sqfreeAlmostPrimeCount k x =
      ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ Nat.IsAlmostPrime k n ∧ Squarefree n).card := rfl

/-- Number of semiprimes $1 \le n \le x$ whose smallest prime factor equals $p$. -/
noncomputable def semiprimeCountWithMinFac (x : ℝ) (p : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ Nat.IsAlmostPrime 2 n ∧ n.minFac = p).card

/-- Definitional unfolding of `Nat.semiprimeCountWithMinFac`. -/
theorem semiprimeCountWithMinFac_def (x : ℝ) (p : ℕ) :
    semiprimeCountWithMinFac x p =
      ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ Nat.IsAlmostPrime 2 n ∧ n.minFac = p).card := rfl

/-- Number of square-free semiprimes $1 \le n \le x$ whose smallest prime factor equals $p$. -/
noncomputable def sqfreeSemiprimeCountWithMinFac (x : ℝ) (p : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
    Nat.IsAlmostPrime 2 n ∧ Squarefree n ∧ n.minFac = p).card

/-- Definitional unfolding of `Nat.sqfreeSemiprimeCountWithMinFac`. -/
theorem sqfreeSemiprimeCountWithMinFac_def (x : ℝ) (p : ℕ) :
    sqfreeSemiprimeCountWithMinFac x p =
      ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
        Nat.IsAlmostPrime 2 n ∧ Squarefree n ∧ n.minFac = p).card := rfl

/-- Number of $k$-almost primes $1 \le n \le x$ whose smallest prime factor is at least $p$. -/
noncomputable def almostPrimeCountMinFacGe (k : ℕ) (x : ℝ) (p : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ Nat.IsAlmostPrime k n ∧ p ≤ n.minFac).card

/-- Definitional unfolding of `Nat.almostPrimeCountMinFacGe`. -/
theorem almostPrimeCountMinFacGe_def (k : ℕ) (x : ℝ) (p : ℕ) :
    almostPrimeCountMinFacGe k x p =
      ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦ Nat.IsAlmostPrime k n ∧ p ≤ n.minFac).card := rfl

/-- Number of square-free $k$-almost primes $1 \le n \le x$ whose smallest prime factor is at
least $p$. -/
noncomputable def sqfreeAlmostPrimeCountMinFacGe (k : ℕ) (x : ℝ) (p : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
    Nat.IsAlmostPrime k n ∧ Squarefree n ∧ p ≤ n.minFac).card

/-- Definitional unfolding of `Nat.sqfreeAlmostPrimeCountMinFacGe`. -/
theorem sqfreeAlmostPrimeCountMinFacGe_def (k : ℕ) (x : ℝ) (p : ℕ) :
    sqfreeAlmostPrimeCountMinFacGe k x p =
      ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
        Nat.IsAlmostPrime k n ∧ Squarefree n ∧ p ≤ n.minFac).card := rfl

@[simp]
theorem almostPrimeCount_of_lt_one (k : ℕ) {x : ℝ} (hx : x < 1) :
    almostPrimeCount k x = 0 := by
  rw [almostPrimeCount_def, Nat.floor_eq_zero.mpr hx]
  simp

@[simp]
theorem sqfreeAlmostPrimeCount_of_lt_one (k : ℕ) {x : ℝ} (hx : x < 1) :
    sqfreeAlmostPrimeCount k x = 0 := by
  rw [sqfreeAlmostPrimeCount_def, Nat.floor_eq_zero.mpr hx]
  simp

@[simp]
theorem almostPrimeCountMinFacGe_of_lt_one (k : ℕ) {x : ℝ} (hx : x < 1) (p : ℕ) :
    almostPrimeCountMinFacGe k x p = 0 := by
  rw [almostPrimeCountMinFacGe_def, Nat.floor_eq_zero.mpr hx]
  simp

@[simp]
theorem sqfreeAlmostPrimeCountMinFacGe_of_lt_one (k : ℕ) {x : ℝ} (hx : x < 1) (p : ℕ) :
    sqfreeAlmostPrimeCountMinFacGe k x p = 0 := by
  rw [sqfreeAlmostPrimeCountMinFacGe_def, Nat.floor_eq_zero.mpr hx]
  simp

@[simp]
theorem almostPrimeCount_zero {x : ℝ} (hx : 1 ≤ x) : almostPrimeCount 0 x = 1 := by
  have hfl : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hset : (Finset.Icc 1 ⌊x⌋₊).filter (Nat.IsAlmostPrime 0) = {1} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, isAlmostPrime_zero_iff]
    omega
  rw [almostPrimeCount_def, hset, Finset.card_singleton]

@[simp]
theorem sqfreeAlmostPrimeCount_zero {x : ℝ} (hx : 1 ≤ x) : sqfreeAlmostPrimeCount 0 x = 1 := by
  have hfl : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hset :
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.IsAlmostPrime 0 n ∧ Squarefree n) = {1} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, isAlmostPrime_zero_iff]
    constructor
    · rintro ⟨_, h1, _⟩; exact h1
    · rintro rfl; exact ⟨⟨le_rfl, hfl⟩, rfl, squarefree_one⟩
  rw [sqfreeAlmostPrimeCount_def, hset, Finset.card_singleton]

/-- Every $1$-almost prime is a prime number, so $\pi_1(x) = \pi(\lfloor x \rfloor_+)$. -/
@[simp]
theorem almostPrimeCount_one_eq_primeCounting (x : ℝ) :
    almostPrimeCount 1 x = Nat.primeCounting ⌊x⌋₊ := by
  have hset : (Finset.Icc 1 ⌊x⌋₊).filter (Nat.IsAlmostPrime 1) = Nat.primesLE ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, isAlmostPrime_one_iff, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨⟨hp.one_le, hle⟩, hp⟩⟩
  rw [almostPrimeCount_def, hset, Nat.primesLE_card_eq_primeCounting]

/-- Every prime is square-free, so $\pi_1^*(x) = \pi(\lfloor x \rfloor_+)$. -/
@[simp]
theorem sqfreeAlmostPrimeCount_one_eq_primeCounting (x : ℝ) :
    sqfreeAlmostPrimeCount 1 x = Nat.primeCounting ⌊x⌋₊ := by
  have hset :
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Nat.IsAlmostPrime 1 n ∧ Squarefree n) =
        Nat.primesLE ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, isAlmostPrime_one_iff, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hle⟩, hp, _⟩ ↦ ⟨hle, hp⟩,
      fun ⟨hle, hp⟩ ↦ ⟨⟨hp.one_le, hle⟩, hp, hp.squarefree⟩⟩
  rw [sqfreeAlmostPrimeCount_def, hset, Nat.primesLE_card_eq_primeCounting]

/-- Every square-free $k$-almost prime is a $k$-almost prime, so $\pi_k^*(x) \le \pi_k(x)$. -/
theorem sqfreeAlmostPrimeCount_le_almostPrimeCount (k : ℕ) (x : ℝ) :
    sqfreeAlmostPrimeCount k x ≤ almostPrimeCount k x :=
  Finset.card_le_card fun _ hn ↦ by
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩

/-- Monotonicity of `Nat.almostPrimeCount` in the real cutoff $x$. -/
theorem almostPrimeCount_mono (k : ℕ) : Monotone (almostPrimeCount k) :=
  fun _ _ hxy ↦ Finset.card_le_card <| Finset.filter_subset_filter _ <|
    Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)

/-- Monotonicity of `Nat.sqfreeAlmostPrimeCount` in the real cutoff $x$. -/
theorem sqfreeAlmostPrimeCount_mono (k : ℕ) : Monotone (sqfreeAlmostPrimeCount k) :=
  fun _ _ hxy ↦ Finset.card_le_card <| Finset.filter_subset_filter _ <|
    Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)

/-- Any $k$-almost prime with $k \ge 1$ is at least $2$. -/
theorem IsAlmostPrime.two_le {k m : ℕ} (hm : Nat.IsAlmostPrime k m) (hk : 1 ≤ k) : 2 ≤ m := by
  rcases hm with ⟨hm0, hΩ⟩
  have hm1 : m ≠ 1 := by
    intro h1
    rw [h1, ArithmeticFunction.cardFactors_one] at hΩ
    omega
  omega

/-- Requiring smallest prime factor $\ge p$ with $p \le 2$ imposes no extra restriction for
$k \ge 1$, recovering `Nat.almostPrimeCount`. -/
theorem almostPrimeCountMinFacGe_eq_of_le_two {k p : ℕ} (hk : 1 ≤ k) (hp : p ≤ 2) (x : ℝ) :
    almostPrimeCountMinFacGe k x p = almostPrimeCount k x := by
  rw [almostPrimeCountMinFacGe_def, almostPrimeCount_def]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
  have hn2 : 2 ≤ n := IsAlmostPrime.two_le h2 hk
  exact hp.trans (Nat.minFac_prime (by omega)).two_le

/-- Requiring smallest prime factor $\ge p$ with $p \le 2$ imposes no extra restriction on
square-free $k$-almost primes for $k \ge 1$, recovering `Nat.sqfreeAlmostPrimeCount`. -/
theorem sqfreeAlmostPrimeCountMinFacGe_eq_of_le_two {k p : ℕ} (hk : 1 ≤ k) (hp : p ≤ 2)
    (x : ℝ) : sqfreeAlmostPrimeCountMinFacGe k x p = sqfreeAlmostPrimeCount k x := by
  rw [sqfreeAlmostPrimeCountMinFacGe_def, sqfreeAlmostPrimeCount_def]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, ?_⟩⟩
  have hn2 : 2 ≤ n := IsAlmostPrime.two_le h2 hk
  exact hp.trans (Nat.minFac_prime (by omega)).two_le

/-! ### Prime-index and smallest-prime-factor bridges -/

/-- For $i \ge 1$, the $i$-th prime satisfies $p_i \le N$ if and only if $i \le \pi(N)$. -/
theorem nthPrimeOne_le_iff_le_primeCounting {i N : ℕ} (hi : 1 ≤ i) :
    nthPrimeOne i ≤ N ↔ i ≤ Nat.primeCounting N := by
  rw [nthPrimeOne_def, Nat.primeCounting, Nat.primeCounting']
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hcnt := Nat.count_monotone Nat.Prime (Nat.add_le_add_right hle 1)
    rw [Nat.count_succ, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hcnt
    simp only [Nat.prime_nth_prime (i - 1), ↓reduceIte] at hcnt
    omega
  · have hlt : i - 1 < Nat.count Nat.Prime (N + 1) := by omega
    exact Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hlt)

/-- For $i \ge 1$ and $x \in \mathbb{R}$, $(p_i : \mathbb{R}) \le x$ if and only if
$i \le \pi(\lfloor x \rfloor_+)$. -/
theorem nthPrimeOne_le_real_iff_le_primeCounting {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    (nthPrimeOne i : ℝ) ≤ x ↔ i ≤ Nat.primeCounting ⌊x⌋₊ := by
  rw [← nthPrimeOne_le_iff_le_primeCounting hi]
  by_cases hx : 0 ≤ x
  · exact Nat.le_floor_iff hx |>.symm
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [Nat.floor_of_nonpos hx'.le]
    have h2 : 2 ≤ nthPrimeOne i := two_le_nthPrimeOne i
    have h2r : (2 : ℝ) ≤ (nthPrimeOne i : ℝ) := by exact_mod_cast h2
    exact iff_of_false (by linarith) (by omega)

/-- For $i \ge 1$, $\pi(p_i) = i$. -/
@[simp]
theorem primeCounting_nthPrimeOne {i : ℕ} (hi : 1 ≤ i) :
    Nat.primeCounting (nthPrimeOne i) = i := by
  rw [nthPrimeOne_def, Nat.primeCounting_nth_prime]
  omega

/-- For $i \in \mathbb{N}$, $\pi'(p_i) = i - 1$. -/
@[simp]
theorem primeCounting'_nthPrimeOne (i : ℕ) :
    Nat.primeCounting' (nthPrimeOne i) = i - 1 := by
  rw [nthPrimeOne_def, Nat.primeCounting'_nth_eq]

/-- For $i \in \mathbb{N}$, $\pi(p_i - 1) = i - 1$ (including $i = 0$ where $p_0 = 2$ and
$\pi(1) = 0$). -/
theorem primeCounting_nthPrimeOne_sub_one (i : ℕ) :
    Nat.primeCounting (nthPrimeOne i - 1) = i - 1 := by
  rw [Nat.primeCounting_sub_one, primeCounting'_nthPrimeOne]

/-- For $i \ge 1$ and any prime $p$, $p_{i+1} \le p$ if and only if $p_i < p$. -/
theorem nthPrimeOne_succ_le_iff_lt {i p : ℕ} (hi : 1 ≤ i) (hp : p.Prime) :
    nthPrimeOne (i + 1) ≤ p ↔ nthPrimeOne i < p := by
  obtain ⟨j, hj1, rfl⟩ := exists_nthPrimeOne_eq hp
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · have hij : i + 1 ≤ j := by
      by_contra hlt
      have h1 : j < i + 1 := Nat.lt_of_not_ge hlt
      have h2 := nthPrimeOne_lt_nthPrimeOne hj1 h1
      omega
    exact nthPrimeOne_lt_nthPrimeOne hi (by omega)
  · have hij : i < j := by
      by_contra hle
      have h1 : j ≤ i := Nat.le_of_not_lt hle
      have h2 := nthPrimeOne_le_nthPrimeOne h1
      omega
    exact nthPrimeOne_le_nthPrimeOne (by omega)

/-- For every $2 \le m$, the $\Omega(m)$-th power of its smallest prime factor is at most $m$. -/
theorem pow_cardFactors_minFac_le {m : ℕ} (hm : 2 ≤ m) :
    m.minFac ^ (Ω m) ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    set q := m / p
    have hmul : p * q = m := Nat.mul_div_cancel' hpdvd
    have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
    have hΩ : Ω m = 1 + Ω q := by
      rw [← hmul, ArithmeticFunction.cardFactors_mul hp.ne_zero hq0,
        ArithmeticFunction.cardFactors_apply_prime hp]
    rw [hΩ, pow_add, pow_one, ← hmul]
    refine Nat.mul_le_mul_left p ?_
    rcases eq_or_ne q 1 with hq1 | hq1
    · rw [hq1, ArithmeticFunction.cardFactors_one, pow_zero]
    · have hq2 : 2 ≤ q := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hq0) hq1.symm)
      have hqm : q < m := Nat.div_lt_self (by omega) hp.one_lt
      have hle_min : p ≤ q.minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le
          (dvd_trans (Nat.minFac_dvd q) ⟨p, by rw [← hmul, mul_comm]⟩)
      exact (Nat.pow_le_pow_left hle_min _).trans (ih q hqm hq2)

/-- Every $k$-almost prime $m \le x$ ($k \ge 1$) satisfies
$(m.\mathrm{minFac} : \mathbb{R}) \le x^{1/k}$. -/
theorem IsAlmostPrime.minFac_le_rpow {k m : ℕ} {x : ℝ} (hk : 1 ≤ k) (hm : Nat.IsAlmostPrime k m)
    (hmx : (m : ℝ) ≤ x) : (m.minFac : ℝ) ≤ x ^ (1 / (k : ℝ)) := by
  have hm2 : 2 ≤ m := IsAlmostPrime.two_le hm hk
  have hpow : m.minFac ^ k ≤ m := by
    have h := pow_cardFactors_minFac_le hm2
    rwa [hm.2] at h
  have hpow_r : (m.minFac : ℝ) ^ (k : ℝ) ≤ x := by
    have h1 : (m.minFac : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast hpow
    rw [← Real.rpow_natCast] at h1
    exact h1.trans hmx
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx_nonneg : 0 ≤ x := (Nat.cast_nonneg m).trans hmx
  rw [one_div]
  exact (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) hx_nonneg hk_pos).mpr hpow_r

/-- Every semiprime $m \le x$ satisfies $(m.\mathrm{minFac} : \mathbb{R}) \le \sqrt{x}$. -/
theorem IsAlmostPrime.minFac_le_sqrt {m : ℕ} {x : ℝ} (hm : Nat.IsAlmostPrime 2 m)
    (hmx : (m : ℝ) ≤ x) : (m.minFac : ℝ) ≤ Real.sqrt x := by
  have h := IsAlmostPrime.minFac_le_rpow (by decide : 1 ≤ 2) hm hmx
  simpa [Real.sqrt_eq_rpow] using h

/-- Division-floor equivalence for positive integers $p, q$ and $0 \le x$:
$(p : \mathbb{R}) \cdot (q : \mathbb{R}) \le x \iff
q \le \lfloor x / (p : \mathbb{R}) \rfloor_+$. -/
theorem nat_le_floor_div_iff {p q : ℕ} {x : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) :
    (p : ℝ) * (q : ℝ) ≤ x ↔ q ≤ ⌊x / (p : ℝ)⌋₊ := by
  have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [Nat.le_floor_iff (div_nonneg hx hpr.le), le_div_iff₀ hpr, mul_comm]

/-! ### Recursive prime-counting sums for $k$-almost primes -/

/-- Recursive nested prime-counting sum giving the number of $k$-almost primes $\le x$ whose
smallest prime factor is at least $p_n$ (for $k \ge 2$ and $n \ge 1$). -/
noncomputable def almostPrimeSum : ℕ → ℝ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | 2, x, n =>
    ∑ i ∈ Finset.Icc n (Nat.primeCounting ⌊Real.sqrt x⌋₊),
      (Nat.primeCounting ⌊x / (nthPrimeOne i : ℝ)⌋₊ - i + 1)
  | k + 3, x, n =>
    ∑ i ∈ Finset.Icc n (Nat.primeCounting ⌊x ^ (1 / ((k + 3 : ℕ) : ℝ))⌋₊),
      almostPrimeSum (k + 2) (x / (nthPrimeOne i : ℝ)) i

/-- Recursive nested prime-counting sum giving the number of square-free $k$-almost primes $\le x$
whose smallest prime factor is at least $p_n$ (for $k \ge 2$ and $n \ge 1$). -/
noncomputable def sqfreeAlmostPrimeSum : ℕ → ℝ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | 2, x, n =>
    ∑ i ∈ Finset.Icc n (Nat.primeCounting ⌊Real.sqrt x⌋₊),
      (Nat.primeCounting ⌊x / (nthPrimeOne i : ℝ)⌋₊ - i)
  | k + 3, x, n =>
    ∑ i ∈ Finset.Icc n (Nat.primeCounting ⌊x ^ (1 / ((k + 3 : ℕ) : ℝ))⌋₊),
      sqfreeAlmostPrimeSum (k + 2) (x / (nthPrimeOne i : ℝ)) (i + 1)

@[simp]
theorem almostPrimeSum_zero (x : ℝ) (n : ℕ) : almostPrimeSum 0 x n = 0 := rfl

@[simp]
theorem almostPrimeSum_one (x : ℝ) (n : ℕ) : almostPrimeSum 1 x n = 0 := rfl

/-- Base $k = 2$ formula for `Nat.almostPrimeSum`. -/
theorem almostPrimeSum_two (x : ℝ) (n : ℕ) :
    almostPrimeSum 2 x n =
      ∑ i ∈ Finset.Icc n (Nat.primeCounting ⌊Real.sqrt x⌋₊),
        (Nat.primeCounting ⌊x / (nthPrimeOne i : ℝ)⌋₊ - i + 1) := rfl

/-- Inductive step $k + 1$ ($k \ge 2$) for `Nat.almostPrimeSum`. -/
theorem almostPrimeSum_succ {k : ℕ} (hk : 2 ≤ k) (x : ℝ) (n : ℕ) :
    almostPrimeSum (k + 1) x n =
      ∑ i ∈ Finset.Icc n (Nat.primeCounting ⌊x ^ (1 / ((k + 1 : ℕ) : ℝ))⌋₊),
        almostPrimeSum k (x / (nthPrimeOne i : ℝ)) i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

@[simp]
theorem sqfreeAlmostPrimeSum_zero (x : ℝ) (n : ℕ) : sqfreeAlmostPrimeSum 0 x n = 0 := rfl

@[simp]
theorem sqfreeAlmostPrimeSum_one (x : ℝ) (n : ℕ) : sqfreeAlmostPrimeSum 1 x n = 0 := rfl

/-- Base $k = 2$ formula for `Nat.sqfreeAlmostPrimeSum`. -/
theorem sqfreeAlmostPrimeSum_two (x : ℝ) (n : ℕ) :
    sqfreeAlmostPrimeSum 2 x n =
      ∑ i ∈ Finset.Icc n (Nat.primeCounting ⌊Real.sqrt x⌋₊),
        (Nat.primeCounting ⌊x / (nthPrimeOne i : ℝ)⌋₊ - i) := rfl

/-- Inductive step $k + 1$ ($k \ge 2$) for `Nat.sqfreeAlmostPrimeSum`. -/
theorem sqfreeAlmostPrimeSum_succ {k : ℕ} (hk : 2 ≤ k) (x : ℝ) (n : ℕ) :
    sqfreeAlmostPrimeSum (k + 1) x n =
      ∑ i ∈ Finset.Icc n (Nat.primeCounting ⌊x ^ (1 / ((k + 1 : ℕ) : ℝ))⌋₊),
        sqfreeAlmostPrimeSum k (x / (nthPrimeOne i : ℝ)) (i + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- For $x \le 0$ and $1 \le n$, `Nat.almostPrimeSum k x n = 0`. -/
theorem almostPrimeSum_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    almostPrimeSum k x n = 0 := by
  induction k generalizing x n with
  | zero => rfl
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rfl
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [almostPrimeSum_two, Real.sqrt_eq_zero_of_nonpos hx, Nat.floor_zero,
        Nat.primeCounting_zero]
      have hIcc : Finset.Icc n 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hIcc, Finset.sum_empty]
    · have hk2 : 2 ≤ k := by omega
      rw [almostPrimeSum_succ hk2]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hxi : x / (nthPrimeOne i : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg _)
      exact ih hxi (hn.trans hi.1)

/-- For $x \le 0$ and $1 \le n$, `Nat.sqfreeAlmostPrimeSum k x n = 0`. -/
theorem sqfreeAlmostPrimeSum_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) {n : ℕ} (hn : 1 ≤ n) :
    sqfreeAlmostPrimeSum k x n = 0 := by
  induction k generalizing x n with
  | zero => rfl
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rfl
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [sqfreeAlmostPrimeSum_two, Real.sqrt_eq_zero_of_nonpos hx, Nat.floor_zero,
        Nat.primeCounting_zero]
      have hIcc : Finset.Icc n 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hIcc, Finset.sum_empty]
    · have hk2 : 2 ≤ k := by omega
      rw [sqfreeAlmostPrimeSum_succ hk2]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hxi : x / (nthPrimeOne i : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hx (Nat.cast_nonneg _)
      exact ih hxi (by omega)

/-! ### Explicit $(k - 1)$-tuple representation of the nested sums -/

/-- Prefix product of primes $\prod_{s < j} p_{\iota(s)}$ in $\mathbb{R}$ for a tuple of prime
indices $\iota : \mathrm{Fin}\,r \to \mathbb{N}$. -/
noncomputable def prefixPrimeProd {r : ℕ} (ι : Fin r → ℕ) (j : ℕ) : ℝ :=
  ∏ s : Fin r, if (s : ℕ) < j then (nthPrimeOne (ι s) : ℝ) else 1

/-- Definitional unfolding of `Nat.prefixPrimeProd`. -/
theorem prefixPrimeProd_def {r : ℕ} (ι : Fin r → ℕ) (j : ℕ) :
    prefixPrimeProd ι j = ∏ s : Fin r, if (s : ℕ) < j then (nthPrimeOne (ι s) : ℝ) else 1 := rfl

@[simp]
theorem prefixPrimeProd_zero {r : ℕ} (ι : Fin r → ℕ) : prefixPrimeProd ι 0 = 1 := by
  simp [prefixPrimeProd_def]

@[simp]
theorem prefixPrimeProd_cons_succ {r : ℕ} (i : ℕ) (ι : Fin r → ℕ) (j : ℕ) :
    prefixPrimeProd (Fin.cons i ι) (j + 1) =
      (nthPrimeOne i : ℝ) * prefixPrimeProd ι j := by
  rw [prefixPrimeProd_def, Fin.prod_univ_succ]
  simp [prefixPrimeProd_def]

/-- The finite set of valid non-decreasing $(m + 1)$-tuples of prime indices $\iota =
(i_{m+1}, \dots, i_1)$ corresponding to the $m + 2$-almost prime nested sum starting at $n$. -/
noncomputable def almostPrimeTupleSet : (m : ℕ) → ℝ → ℕ → Finset (Fin (m + 1) → ℕ)
  | 0, x, n =>
    (Finset.Icc n (Nat.primeCounting ⌊Real.sqrt x⌋₊)).image (fun i _ ↦ i)
  | m + 1, x, n =>
    (Finset.Icc n (Nat.primeCounting ⌊x ^ (1 / ((m + 3 : ℕ) : ℝ))⌋₊)).biUnion fun i ↦
      (almostPrimeTupleSet m (x / (nthPrimeOne i : ℝ)) i).image
        (Fin.cons (α := fun _ ↦ ℕ) i)

/-- The finite set of valid strictly increasing $(m + 1)$-tuples of prime indices $\iota =
(i_{m+1}, \dots, i_1)$ corresponding to the square-free $m + 2$-almost prime nested sum starting
at $n$. -/
noncomputable def sqfreeAlmostPrimeTupleSet : (m : ℕ) → ℝ → ℕ → Finset (Fin (m + 1) → ℕ)
  | 0, x, n =>
    (Finset.Icc n (Nat.primeCounting ⌊Real.sqrt x⌋₊)).image (fun i _ ↦ i)
  | m + 1, x, n =>
    (Finset.Icc n (Nat.primeCounting ⌊x ^ (1 / ((m + 3 : ℕ) : ℝ))⌋₊)).biUnion fun i ↦
      (sqfreeAlmostPrimeTupleSet m (x / (nthPrimeOne i : ℝ)) (i + 1)).image
        (Fin.cons (α := fun _ ↦ ℕ) i)

private lemma cons_nat_injective {r : ℕ} (i : ℕ) :
    Function.Injective (Fin.cons (n := r) (α := fun _ ↦ ℕ) i) := by
  intro f g hfg
  ext j
  have := congrFun hfg j.succ
  simpa using this

private lemma mem_almostPrimeTupleSet_iff_aux {m : ℕ} {x : ℝ} {n : ℕ}
    {ι : Fin (m + 1) → ℕ} :
    ι ∈ almostPrimeTupleSet m x n ↔
      n ≤ ι 0 ∧
      (∀ j : Fin m, ι j.castSucc ≤ ι j.succ) ∧
      (∀ j : Fin (m + 1),
        ι j ≤ Nat.primeCounting ⌊(x / prefixPrimeProd ι j) ^
          (1 / ((m + 2 - (j : ℕ) : ℕ) : ℝ))⌋₊) := by
  induction m generalizing x n with
  | zero =>
    rw [almostPrimeTupleSet, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc] at hi
      refine ⟨hi.1, fun j ↦ Fin.elim0 j, fun j ↦ ?_⟩
      fin_cases j
      simpa [Real.sqrt_eq_rpow] using hi.2
    · rintro ⟨h0, _, hbound⟩
      refine ⟨ι 0, Finset.mem_Icc.mpr ⟨h0, ?_⟩, ?_⟩
      · simpa [Real.sqrt_eq_rpow] using hbound 0
      · ext j; fin_cases j; rfl
  | succ m ih =>
    rw [almostPrimeTupleSet, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hmem⟩
      rw [Finset.mem_image] at hmem
      obtain ⟨ι', hι', rfl⟩ := hmem
      rw [Finset.mem_Icc] at hi
      obtain ⟨h0', hmono', hbound'⟩ := ih.mp hι'
      refine ⟨by simpa using hi.1, fun j ↦ ?_, fun j ↦ ?_⟩
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · simpa using h0'
        · simpa using hmono' k
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · simpa [show m + 1 + 2 = m + 3 by omega] using hi.2
        · have hk := hbound' k
          simp only [Fin.cons_succ, Fin.val_succ, prefixPrimeProd_cons_succ]
          rw [div_div] at hk
          have hsub : m + 1 + 2 - (k.val + 1) = m + 2 - k.val := by omega
          simpa [hsub] using hk
    · rintro ⟨h0, hmono, hbound⟩
      refine ⟨ι 0, Finset.mem_Icc.mpr ⟨h0, ?_⟩, ?_⟩
      · have hb0 := hbound 0
        simpa [show m + 1 + 2 = m + 3 by omega] using hb0
      · rw [Finset.mem_image]
        refine ⟨fun j ↦ ι j.succ, ih.mpr ⟨?_, fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩
        · simpa using hmono 0
        · simpa using hmono k.succ
        · have hk := hbound k.succ
          have hcons : Fin.cons (α := fun _ ↦ ℕ) (ι 0) (fun j ↦ ι j.succ) = ι := by
            ext s; refine Fin.cases rfl (fun _ ↦ rfl) s
          simp only [Fin.val_succ] at hk
          rw [← hcons, prefixPrimeProd_cons_succ, ← div_div] at hk
          have hsub : m + 1 + 2 - (k.val + 1) = m + 2 - k.val := by omega
          simpa [hsub] using hk
        · ext s; refine Fin.cases rfl (fun _ ↦ rfl) s

/-- Explicit tuple-membership characterization for `Nat.almostPrimeTupleSet`. -/
theorem mem_almostPrimeTupleSet_iff {m : ℕ} {x : ℝ} {n : ℕ} {ι : Fin (m + 1) → ℕ} :
    ι ∈ almostPrimeTupleSet m x n ↔
      n ≤ ι 0 ∧
      (∀ j : Fin m, ι j.castSucc ≤ ι j.succ) ∧
      (∀ j : Fin (m + 1),
        ι j ≤ Nat.primeCounting ⌊(x / prefixPrimeProd ι j) ^
          (1 / ((m + 2 - (j : ℕ) : ℕ) : ℝ))⌋₊) :=
  mem_almostPrimeTupleSet_iff_aux

/-- Explicit tuple-membership characterization for `Nat.sqfreeAlmostPrimeTupleSet`. -/
theorem mem_sqfreeAlmostPrimeTupleSet_iff {m : ℕ} {x : ℝ} {n : ℕ} {ι : Fin (m + 1) → ℕ} :
    ι ∈ sqfreeAlmostPrimeTupleSet m x n ↔
      n ≤ ι 0 ∧
      (∀ j : Fin m, ι j.castSucc < ι j.succ) ∧
      (∀ j : Fin (m + 1),
        ι j ≤ Nat.primeCounting ⌊(x / prefixPrimeProd ι j) ^
          (1 / ((m + 2 - (j : ℕ) : ℕ) : ℝ))⌋₊) := by
  induction m generalizing x n with
  | zero =>
    rw [sqfreeAlmostPrimeTupleSet, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc] at hi
      refine ⟨hi.1, fun j ↦ Fin.elim0 j, fun j ↦ ?_⟩
      fin_cases j
      simpa [Real.sqrt_eq_rpow] using hi.2
    · rintro ⟨h0, _, hbound⟩
      refine ⟨ι 0, Finset.mem_Icc.mpr ⟨h0, ?_⟩, ?_⟩
      · simpa [Real.sqrt_eq_rpow] using hbound 0
      · ext j; fin_cases j; rfl
  | succ m ih =>
    rw [sqfreeAlmostPrimeTupleSet, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hmem⟩
      rw [Finset.mem_image] at hmem
      obtain ⟨ι', hι', rfl⟩ := hmem
      rw [Finset.mem_Icc] at hi
      obtain ⟨h0', hmono', hbound'⟩ := ih.mp hι'
      refine ⟨by simpa using hi.1, fun j ↦ ?_, fun j ↦ ?_⟩
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · simpa [Nat.succ_le_iff] using h0'
        · simpa using hmono' k
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · simpa [show m + 1 + 2 = m + 3 by omega] using hi.2
        · have hk := hbound' k
          simp only [Fin.cons_succ, Fin.val_succ, prefixPrimeProd_cons_succ]
          rw [div_div] at hk
          have hsub : m + 1 + 2 - (k.val + 1) = m + 2 - k.val := by omega
          simpa [hsub] using hk
    · rintro ⟨h0, hmono, hbound⟩
      refine ⟨ι 0, Finset.mem_Icc.mpr ⟨h0, ?_⟩, ?_⟩
      · have hb0 := hbound 0
        simpa [show m + 1 + 2 = m + 3 by omega] using hb0
      · rw [Finset.mem_image]
        refine ⟨fun j ↦ ι j.succ, ih.mpr ⟨?_, fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩
        · simpa [Nat.succ_le_iff] using hmono 0
        · simpa using hmono k.succ
        · have hk := hbound k.succ
          have hcons : Fin.cons (α := fun _ ↦ ℕ) (ι 0) (fun j ↦ ι j.succ) = ι := by
            ext s; refine Fin.cases rfl (fun _ ↦ rfl) s
          simp only [Fin.val_succ] at hk
          rw [← hcons, prefixPrimeProd_cons_succ, ← div_div] at hk
          have hsub : m + 1 + 2 - (k.val + 1) = m + 2 - k.val := by omega
          simpa [hsub] using hk
        · ext s; refine Fin.cases rfl (fun _ ↦ rfl) s

/-- Equivalence between `Nat.almostPrimeSum (m + 2) x n` and the explicit $(m + 1)$-tuple
prime-counting sum over `Nat.almostPrimeTupleSet m x n`. -/
theorem almostPrimeSum_eq_sum_tuple (m : ℕ) (x : ℝ) (n : ℕ) :
    almostPrimeSum (m + 2) x n =
      ∑ ι ∈ almostPrimeTupleSet m x n,
        (Nat.primeCounting ⌊x / ∏ j : Fin (m + 1), (nthPrimeOne (ι j) : ℝ)⌋₊ -
          ι (Fin.last m) + 1) := by
  induction m generalizing x n with
  | zero =>
    rw [almostPrimeSum_two, almostPrimeTupleSet, Finset.sum_image]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp
    · intro i _ j _ hij
      exact congrFun hij 0
  | succ m ih =>
    rw [almostPrimeSum_succ (by omega : 2 ≤ m + 2), almostPrimeTupleSet, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih (x / (nthPrimeOne i : ℝ)) i, Finset.sum_image]
      · refine Finset.sum_congr rfl fun ι _ ↦ ?_
        have hprod : (∏ j : Fin (m + 2), (nthPrimeOne (Fin.cons (α := fun _ ↦ ℕ) i ι j) : ℝ)) =
            (nthPrimeOne i : ℝ) * ∏ j : Fin (m + 1), (nthPrimeOne (ι j) : ℝ) := by
          rw [Fin.prod_univ_succ]; simp
        rw [hprod, ← div_div]
        simp
      · intro a _ b _ hab
        exact cons_nat_injective i hab
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ι hmemi hmemj
      rw [Finset.mem_image] at hmemi hmemj
      obtain ⟨a, _, rfl⟩ := hmemi
      obtain ⟨b, _, hab⟩ := hmemj
      have h0 : i = j := (by simpa using congrFun hab 0 : j = i).symm
      exact hij h0

/-- Equivalence between `Nat.sqfreeAlmostPrimeSum (m + 2) x n` and the explicit $(m + 1)$-tuple
prime-counting sum over `Nat.sqfreeAlmostPrimeTupleSet m x n`. -/
theorem sqfreeAlmostPrimeSum_eq_sum_tuple (m : ℕ) (x : ℝ) (n : ℕ) :
    sqfreeAlmostPrimeSum (m + 2) x n =
      ∑ ι ∈ sqfreeAlmostPrimeTupleSet m x n,
        (Nat.primeCounting ⌊x / ∏ j : Fin (m + 1), (nthPrimeOne (ι j) : ℝ)⌋₊ -
          ι (Fin.last m)) := by
  induction m generalizing x n with
  | zero =>
    rw [sqfreeAlmostPrimeSum_two, sqfreeAlmostPrimeTupleSet, Finset.sum_image]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp
    · intro i _ j _ hij
      exact congrFun hij 0
  | succ m ih =>
    rw [sqfreeAlmostPrimeSum_succ (by omega : 2 ≤ m + 2), sqfreeAlmostPrimeTupleSet,
      Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih (x / (nthPrimeOne i : ℝ)) (i + 1), Finset.sum_image]
      · refine Finset.sum_congr rfl fun ι _ ↦ ?_
        have hprod : (∏ j : Fin (m + 2), (nthPrimeOne (Fin.cons (α := fun _ ↦ ℕ) i ι j) : ℝ)) =
            (nthPrimeOne i : ℝ) * ∏ j : Fin (m + 1), (nthPrimeOne (ι j) : ℝ) := by
          rw [Fin.prod_univ_succ]; simp
        rw [hprod, ← div_div]
        simp
      · intro a _ b _ hab
        exact cons_nat_injective i hab
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ι hmemi hmemj
      rw [Finset.mem_image] at hmemi hmemj
      obtain ⟨a, _, rfl⟩ := hmemi
      obtain ⟨b, _, hab⟩ := hmemj
      have h0 : i = j := (by simpa using congrFun hab 0 : j = i).symm
      exact hij h0

end Papers.arxiv_2310_14989
