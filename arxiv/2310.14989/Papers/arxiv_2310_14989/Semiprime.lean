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

public import Papers.arxiv_2310_14989.Defs

import Mathlib.Data.Nat.Squarefree

/-!
# The Semiprime Case ($\pi_2(x)$ and $\pi_2^*(x)$)

Formalizes Section 2 of Steven Creech, *A Formula for the Number of $k$-almost Primes*
(`arXiv:2310.14989v1`), proving exact counting formulas for semiprimes and square-free semiprimes
with prescribed or lower-bounded smallest prime factor, together with the Noel–Panos–Wilson
semiprime counting formulas $\pi_2(x)$ and $\pi_2^*(x)$, a formal counterexample for the
unguarded smallest-prime-factor lemma when $p_i > \sqrt{x}$, and concrete numerical witnesses.

## Main declarations

- `Papers.arxiv_2310_14989.semiprimeCountWithMinFac_eq`,
  `Papers.arxiv_2310_14989.int_semiprimeCountWithMinFac_eq`,
  `Papers.arxiv_2310_14989.sqfreeSemiprimeCountWithMinFac_eq`,
  `Papers.arxiv_2310_14989.int_sqfreeSemiprimeCountWithMinFac_eq`:
  counts of semiprimes and square-free semiprimes $\le x$ with smallest prime factor $p_i$
  ($1 \le i$ and $p_i \le \sqrt{x}$).
- `Papers.arxiv_2310_14989.semiprimeCountWithMinFac_ten_five_eq_zero`,
  `Papers.arxiv_2310_14989.sqfreeSemiprimeCountWithMinFac_ten_five_eq_zero`,
  `Papers.arxiv_2310_14989.lem_semiprimelemma_unguarded_counterexample`: counterexample at
  $x = 10$, $i = 3$ ($p_3 = 5 > \sqrt{10}$) showing why $p_i \le \sqrt{x}$ is required.
- `Papers.arxiv_2310_14989.almostPrimeCountMinFacGe_two_eq`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCountMinFacGe_two_eq`:
  semiprime counts with smallest prime factor at least $p_n$ ($1 \le n$).
- `Papers.arxiv_2310_14989.almostPrimeCount_two_eq`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_two_eq`:
  Noel–Panos–Wilson formula for $\pi_2(x)$ and its square-free analogue $\pi_2^*(x)$.
- `Papers.arxiv_2310_14989.almostPrimeCount_two_ten`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_two_ten`,
  `Papers.arxiv_2310_14989.almostPrimeCount_two_four`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_two_four`: concrete witnesses.

## Source correspondence

- `main.tex` (`arXiv:2310.14989v1`), Section 2:
  - Lemma 2.1 (lines 98–107): `Papers.arxiv_2310_14989.semiprimeCountWithMinFac_eq`,
    `Papers.arxiv_2310_14989.sqfreeSemiprimeCountWithMinFac_eq` (with explicit $p_i \le \sqrt{x}$
    hypothesis).
  - Corollary 2.1 (lines 119–129): `Papers.arxiv_2310_14989.almostPrimeCountMinFacGe_two_eq`,
    `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCountMinFacGe_two_eq`.
  - Equations `(1)` and `(2)` (lines 66–73, 115): `Papers.arxiv_2310_14989.almostPrimeCount_two_eq`,
    `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_two_eq`.

## Formalization notes

See `README.md#formalization-notes` for the missing upper bound $p_i \le \sqrt{x}$ in
Lemma 2.1, witnessed by `Papers.arxiv_2310_14989.lem_semiprimelemma_unguarded_counterexample`.
-/

@[expose] public section

open Finset
open scoped ArithmeticFunction.Omega
open Nat (nthPrimeOne nthPrimeOne_pos nthPrimeOne_prime nthPrimeOne_one nthPrimeOne_two
  nthPrimeOne_three nthPrimeOne_count_add_one nthPrimeOne_lt_nthPrimeOne
  nthPrimeOne_le_nthPrimeOne strictMonoOn_nthPrimeOne)

namespace Papers.arxiv_2310_14989

/-! ### Smallest-prime-factor bounds and semiprime decomposition -/

/-- If $1 \le i$ and $(p_i : \mathbb{R}) \le \sqrt{x}$, then $0 \le x$ and
$p_i \le \lfloor x / (p_i : \mathbb{R}) \rfloor_+$, hence
$i \le \pi(\lfloor x / (p_i : \mathbb{R}) \rfloor_+)$. -/
theorem le_primeCounting_div_of_le_sqrt {i : ℕ} {x : ℝ} (hi : 1 ≤ i)
    (hsqrt : (nthPrimeOne i : ℝ) ≤ Real.sqrt x) :
    0 ≤ x ∧ i ≤ Nat.primeCounting ⌊x / (nthPrimeOne i : ℝ)⌋₊ := by
  have hp_pos : (0 : ℝ) < (nthPrimeOne i : ℝ) := by exact_mod_cast nthPrimeOne_pos i
  have hx_nonneg : 0 ≤ x := by
    by_contra hneg
    have hlt : x < 0 := lt_of_not_ge hneg
    rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hsqrt
    linarith
  refine ⟨hx_nonneg, (nthPrimeOne_le_real_iff_le_primeCounting hi _).mp ?_⟩
  rw [le_div_iff₀ hp_pos, ← sq]
  nlinarith [Real.mul_self_sqrt hx_nonneg]

private lemma minFac_mul_prime_eq_left {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p * q).minFac = p := by
  refine Nat.le_antisymm (Nat.minFac_le_of_dvd hp.two_le ⟨q, rfl⟩) ?_
  have hmin_p : (p * q).minFac.Prime := Nat.minFac_prime (by nlinarith [hp.two_le, hq.two_le])
  rcases hmin_p.dvd_mul.mp (Nat.minFac_dvd (p * q)) with hdvd | hdvd
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hmin_p hp).mp hdvd).symm
  · exact hpq.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hmin_p hq).mp hdvd).symm)

private lemma semiprime_decompose_minFac {n p : ℕ} (hn : Nat.IsAlmostPrime 2 n)
    (hmin : n.minFac = p) : (n / p).Prime ∧ p ≤ n / p ∧ p * (n / p) = n := by
  have hn2 : 2 ≤ n := IsAlmostPrime.two_le hn (by decide)
  have hp : p.Prime := hmin ▸ Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := hmin ▸ Nat.minFac_dvd n
  set q := n / p
  have hmul : p * q = n := Nat.mul_div_cancel' hpdvd
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hΩq : Ω q = 1 := by
    have hfac := ArithmeticFunction.cardFactors_mul hp.ne_zero hq0
    rw [hmul, hn.2, ArithmeticFunction.cardFactors_apply_prime hp] at hfac
    omega
  have hq : q.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hΩq
  have hpq : p ≤ q := hmin ▸ Nat.minFac_le_of_dvd hq.two_le ⟨p, by rw [← hmul, mul_comm]⟩
  exact ⟨hq, hpq, hmul⟩

private lemma squarefree_mul_primes_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Squarefree (p * q) ↔ p ≠ q := by
  rw [Nat.squarefree_mul_iff]
  refine ⟨fun ⟨hcop, _, _⟩ heq ↦ ?_, fun hne ↦ ?_⟩
  · subst heq
    have h2 := Nat.coprime_self p |>.mp hcop
    exact hp.ne_one h2
  · exact ⟨(Nat.coprime_primes hp hq).mpr hne, hp.squarefree, hq.squarefree⟩

/-! ### Exact count of semiprimes with a fixed smallest prime factor (`lem:semiprimelemma`) -/

/-- For $1 \le i$ and $(p_i : \mathbb{R}) \le \sqrt{x}$, the number of semiprimes $\le x$ whose
smallest prime factor is $p_i$ equals $\pi(\lfloor x / p_i \rfloor_+) - i + 1$. -/
theorem semiprimeCountWithMinFac_eq {i : ℕ} {x : ℝ} (hi : 1 ≤ i)
    (hsqrt : (nthPrimeOne i : ℝ) ≤ Real.sqrt x) :
    semiprimeCountWithMinFac x (nthPrimeOne i) =
      Nat.primeCounting ⌊x / (nthPrimeOne i : ℝ)⌋₊ - i + 1 := by
  obtain ⟨hx0, hi_le⟩ := le_primeCounting_div_of_le_sqrt hi hsqrt
  set p := nthPrimeOne i
  have hp : p.Prime := nthPrimeOne_prime i
  set N := ⌊x / (p : ℝ)⌋₊
  have hpN : p ≤ N := (nthPrimeOne_le_iff_le_primeCounting hi).mpr hi_le
  let S : Finset ℕ := (Nat.primesLE N).filter (fun q ↦ p ≤ q)
  have hbij :
      semiprimeCountWithMinFac x p = S.card := by
    rw [semiprimeCountWithMinFac_def]
    refine (Finset.card_bij (fun q _ ↦ p * q) ?_ ?_ ?_).symm
    · intro q hq
      simp only [S, Finset.mem_filter, Nat.mem_primesLE] at hq
      rcases hq with ⟨⟨hqN, hq_prime⟩, hpq⟩
      have hmul_le : p * q ≤ ⌊x⌋₊ := by
        refine Nat.le_floor ?_
        rw [Nat.cast_mul]
        exact (nat_le_floor_div_iff hx0 hp.one_le).mpr hqN
      have hmul1 : 1 ≤ p * q := Nat.mul_pos hp.pos hq_prime.pos
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hmul1, hmul_le⟩, hp.mul_isAlmostPrime_two hq_prime,
          minFac_mul_prime_eq_left hp hq_prime hpq⟩
    · intro q₁ _ q₂ _ hmul
      exact mul_left_cancel₀ hp.ne_zero hmul
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨_, hnx⟩, hn2, hmin⟩
      obtain ⟨hq_prime, hpq, hmul⟩ := semiprime_decompose_minFac hn2 hmin
      set q := n / p
      have hqN : q ≤ N := by
        refine (nat_le_floor_div_iff hx0 hp.one_le).mp ?_
        have hcast : ((p * q : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr (hmul.symm ▸ hnx)).trans (Nat.floor_le hx0)
        simpa [Nat.cast_mul] using hcast
      refine ⟨q, ?_, hmul⟩
      simp only [S, Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨⟨hqN, hq_prime⟩, hpq⟩
  have hS_eq : S = Nat.primesLE N \ Nat.primesLE (p - 1) := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
    have hp1 : 1 ≤ p := hp.one_le
    refine ⟨fun ⟨⟨hqN, hqp⟩, hpq⟩ ↦ ⟨⟨hqN, hqp⟩, fun ⟨hle, _⟩ ↦ by omega⟩,
      fun ⟨⟨hqN, hqp⟩, hnot⟩ ↦ ⟨⟨hqN, hqp⟩, ?_⟩⟩
    by_contra! hlt
    exact hnot ⟨by omega, hqp⟩
  have hsub : Nat.primesLE (p - 1) ⊆ Nat.primesLE N :=
    Nat.primesLE_mono (by omega)
  rw [hbij, hS_eq, Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, primeCounting_nthPrimeOne_sub_one i]
  omega

/-- Integer-valued form of `Nat.semiprimeCountWithMinFac_eq` showing no subtraction truncation
occurs under $1 \le i$ and $(p_i : \mathbb{R}) \le \sqrt{x}$. -/
theorem int_semiprimeCountWithMinFac_eq {i : ℕ} {x : ℝ} (hi : 1 ≤ i)
    (hsqrt : (nthPrimeOne i : ℝ) ≤ Real.sqrt x) :
    (semiprimeCountWithMinFac x (nthPrimeOne i) : ℤ) =
      (Nat.primeCounting ⌊x / (nthPrimeOne i : ℝ)⌋₊ : ℤ) - i + 1 := by
  obtain ⟨_, hi_le⟩ := le_primeCounting_div_of_le_sqrt hi hsqrt
  rw [semiprimeCountWithMinFac_eq hi hsqrt]
  omega

/-- For $1 \le i$ and $(p_i : \mathbb{R}) \le \sqrt{x}$, the number of square-free semiprimes
$\le x$ whose smallest prime factor is $p_i$ equals $\pi(\lfloor x / p_i \rfloor_+) - i$. -/
theorem sqfreeSemiprimeCountWithMinFac_eq {i : ℕ} {x : ℝ} (hi : 1 ≤ i)
    (hsqrt : (nthPrimeOne i : ℝ) ≤ Real.sqrt x) :
    sqfreeSemiprimeCountWithMinFac x (nthPrimeOne i) =
      Nat.primeCounting ⌊x / (nthPrimeOne i : ℝ)⌋₊ - i := by
  obtain ⟨hx0, hi_le⟩ := le_primeCounting_div_of_le_sqrt hi hsqrt
  set p := nthPrimeOne i
  have hp : p.Prime := nthPrimeOne_prime i
  set N := ⌊x / (p : ℝ)⌋₊
  have hpN : p ≤ N := (nthPrimeOne_le_iff_le_primeCounting hi).mpr hi_le
  let S : Finset ℕ := (Nat.primesLE N).filter (fun q ↦ p < q)
  have hbij :
      sqfreeSemiprimeCountWithMinFac x p = S.card := by
    rw [sqfreeSemiprimeCountWithMinFac_def]
    refine (Finset.card_bij (fun q _ ↦ p * q) ?_ ?_ ?_).symm
    · intro q hq
      simp only [S, Finset.mem_filter, Nat.mem_primesLE] at hq
      rcases hq with ⟨⟨hqN, hq_prime⟩, hpq⟩
      have hmul_le : p * q ≤ ⌊x⌋₊ := by
        refine Nat.le_floor ?_
        rw [Nat.cast_mul]
        exact (nat_le_floor_div_iff hx0 hp.one_le).mpr hqN
      have hmul1 : 1 ≤ p * q := Nat.mul_pos hp.pos hq_prime.pos
      have hsqf : Squarefree (p * q) := (squarefree_mul_primes_iff hp hq_prime).mpr hpq.ne
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hmul1, hmul_le⟩, hp.mul_isAlmostPrime_two hq_prime,
          hsqf, minFac_mul_prime_eq_left hp hq_prime hpq.le⟩
    · intro q₁ _ q₂ _ hmul
      exact mul_left_cancel₀ hp.ne_zero hmul
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨_, hnx⟩, hn2, hsqf, hmin⟩
      obtain ⟨hq_prime, hpq, hmul⟩ := semiprime_decompose_minFac hn2 hmin
      have hne : p ≠ n / p := (squarefree_mul_primes_iff hp hq_prime).mp (hmul.symm ▸ hsqf)
      have hpq_lt : p < n / p := lt_of_le_of_ne hpq hne
      have hqN : n / p ≤ N := by
        refine (nat_le_floor_div_iff hx0 hp.one_le).mp ?_
        have hcast : ((p * (n / p) : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr (hmul.symm ▸ hnx)).trans (Nat.floor_le hx0)
        simpa [Nat.cast_mul] using hcast
      refine ⟨n / p, ?_, hmul⟩
      simp only [S, Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨⟨hqN, hq_prime⟩, hpq_lt⟩
  have hS_eq : S = Nat.primesLE N \ Nat.primesLE p := by
    ext q
    simp only [S, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
    refine ⟨fun ⟨⟨hqN, hqp⟩, hpq⟩ ↦ ⟨⟨hqN, hqp⟩, fun ⟨hle, _⟩ ↦ by omega⟩,
      fun ⟨⟨hqN, hqp⟩, hnot⟩ ↦ ⟨⟨hqN, hqp⟩, ?_⟩⟩
    by_contra! hle
    exact hnot ⟨hle, hqp⟩
  have hsub : Nat.primesLE p ⊆ Nat.primesLE N := Nat.primesLE_mono hpN
  rw [hbij, hS_eq, Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, primeCounting_nthPrimeOne hi]

/-- Integer-valued form of `Nat.sqfreeSemiprimeCountWithMinFac_eq`. -/
theorem int_sqfreeSemiprimeCountWithMinFac_eq {i : ℕ} {x : ℝ} (hi : 1 ≤ i)
    (hsqrt : (nthPrimeOne i : ℝ) ≤ Real.sqrt x) :
    (sqfreeSemiprimeCountWithMinFac x (nthPrimeOne i) : ℤ) =
      (Nat.primeCounting ⌊x / (nthPrimeOne i : ℝ)⌋₊ : ℤ) - i := by
  obtain ⟨_, hi_le⟩ := le_primeCounting_div_of_le_sqrt hi hsqrt
  rw [sqfreeSemiprimeCountWithMinFac_eq hi hsqrt]
  omega

/-! ### Erratum counterexample for unguarded `lem:semiprimelemma` ($p_i > \sqrt{x}$) -/

/-- At $x = 10$ and $p_3 = 5$, there are $0$ semiprimes $\le 10$ with smallest prime factor $5$. -/
theorem semiprimeCountWithMinFac_ten_five_eq_zero :
    semiprimeCountWithMinFac 10 (nthPrimeOne 3) = 0 := by
  rw [semiprimeCountWithMinFac_def, show (⌊(10 : ℝ)⌋₊ : ℕ) = 10 by norm_num, nthPrimeOne_three]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  rw [Finset.mem_Icc] at hn
  rintro ⟨hn2, hmin⟩
  obtain ⟨hq_prime, hpq, hmul⟩ := semiprime_decompose_minFac hn2 hmin
  have h25 : 25 ≤ n := by
    calc 25 = 5 * 5 := by norm_num
      _ ≤ 5 * (n / 5) := Nat.mul_le_mul_left 5 hpq
      _ = n := hmul
  omega

/-- At $x = 10$ and $p_3 = 5$, there are $0$ square-free semiprimes $\le 10$ with smallest prime
factor $5$. -/
theorem sqfreeSemiprimeCountWithMinFac_ten_five_eq_zero :
    sqfreeSemiprimeCountWithMinFac 10 (nthPrimeOne 3) = 0 := by
  rw [sqfreeSemiprimeCountWithMinFac_def, show (⌊(10 : ℝ)⌋₊ : ℕ) = 10 by norm_num,
    nthPrimeOne_three]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  rw [Finset.mem_Icc] at hn
  rintro ⟨hn2, _, hmin⟩
  obtain ⟨hq_prime, hpq, hmul⟩ := semiprime_decompose_minFac hn2 hmin
  have h25 : 25 ≤ n := by
    calc 25 = 5 * 5 := by norm_num
      _ ≤ 5 * (n / 5) := Nat.mul_le_mul_left 5 hpq
      _ = n := hmul
  omega

/-- Counterexample showing that without the hypothesis $p_i \le \sqrt{x}$, the formulas
$\pi(x/p_i) - i + 1$ and $\pi(x/p_i) - i$ fail at $x = 10$, $i = 3$ ($p_3 = 5 > \sqrt{10}$):
both actual counts are $0$, while $\pi(10/5) - 3 + 1 = -1$ and $\pi(10/5) - 3 = -2$ in
$\mathbb{Z}$ (and $\pi(10/5) - 3 + 1 = 1$ in truncated $\mathbb{N}$ arithmetic). -/
theorem lem_semiprimelemma_unguarded_counterexample :
    semiprimeCountWithMinFac 10 (nthPrimeOne 3) = 0 ∧
    sqfreeSemiprimeCountWithMinFac 10 (nthPrimeOne 3) = 0 ∧
    (Nat.primeCounting ⌊(10 : ℝ) / (nthPrimeOne 3 : ℝ)⌋₊ : ℤ) - 3 + 1 = -1 ∧
    (Nat.primeCounting ⌊(10 : ℝ) / (nthPrimeOne 3 : ℝ)⌋₊ : ℤ) - 3 = -2 ∧
    Nat.primeCounting ⌊(10 : ℝ) / (nthPrimeOne 3 : ℝ)⌋₊ - 3 + 1 = 1 := by
  have hpi2 : Nat.primeCounting ⌊(10 : ℝ) / (nthPrimeOne 3 : ℝ)⌋₊ = 1 := by
    rw [nthPrimeOne_three]
    have hfl : ⌊(10 : ℝ) / ((5 : ℕ) : ℝ)⌋₊ = 2 := by norm_num
    rw [hfl, ← nthPrimeOne_one, primeCounting_nthPrimeOne le_rfl]
  refine ⟨semiprimeCountWithMinFac_ten_five_eq_zero,
    sqfreeSemiprimeCountWithMinFac_ten_five_eq_zero, ?_, ?_, ?_⟩
  · rw [hpi2]; norm_num
  · rw [hpi2]; norm_num
  · rw [hpi2]

/-! ### Semiprimes with smallest prime factor at least $p_n$ (`cor:semiprimecor`, `eq:semiprime`) -/

private lemma semiprime_minFac_index_mem {n : ℕ} {x : ℝ} {m : ℕ}
    (hm_icc : m ∈ Finset.Icc 1 ⌊x⌋₊) (hm2 : Nat.IsAlmostPrime 2 m)
    (hm_min : nthPrimeOne n ≤ m.minFac) :
    Nat.count Nat.Prime m.minFac + 1 ∈ Finset.Icc n (Nat.primeCounting ⌊Real.sqrt x⌋₊) := by
  rw [Finset.mem_Icc] at hm_icc ⊢
  have hx0 : 0 ≤ x := by
    by_contra hneg
    rw [Nat.floor_of_nonpos (le_of_not_ge hneg)] at hm_icc
    omega
  have hm_real : (m : ℝ) ≤ x := (Nat.cast_le.mpr hm_icc.2).trans (Nat.floor_le hx0)
  have hm2_ge : 2 ≤ m := IsAlmostPrime.two_le hm2 (by decide)
  have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
  set i := Nat.count Nat.Prime m.minFac + 1
  have hi1 : 1 ≤ i := Nat.le_add_left 1 _
  have hip : nthPrimeOne i = m.minFac := nthPrimeOne_count_add_one hmin_p
  have hni : n ≤ i := by
    by_contra hlt
    have h1 : i < n := Nat.lt_of_not_ge hlt
    have h2 := nthPrimeOne_lt_nthPrimeOne hi1 h1
    omega
  have hisqrt : i ≤ Nat.primeCounting ⌊Real.sqrt x⌋₊ := by
    rw [← nthPrimeOne_le_real_iff_le_primeCounting hi1, hip]
    exact IsAlmostPrime.minFac_le_sqrt hm2 hm_real
  exact ⟨hni, hisqrt⟩

/-- For $1 \le n$, the number of semiprimes $\le x$ whose smallest prime factor is at least $p_n$
equals $\sum_{i=n}^{\pi(\sqrt{x})} (\pi(x / p_i) - i + 1)$. -/
theorem almostPrimeCountMinFacGe_two_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    almostPrimeCountMinFacGe 2 x (nthPrimeOne n) = almostPrimeSum 2 x n := by
  rw [almostPrimeCountMinFacGe_def, almostPrimeSum_two]
  set U : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter fun m ↦
    Nat.IsAlmostPrime 2 m ∧ nthPrimeOne n ≤ m.minFac
  set I : Finset ℕ := Finset.Icc n (Nat.primeCounting ⌊Real.sqrt x⌋₊)
  have hpart :
      U = I.biUnion fun i ↦
        (Finset.Icc 1 ⌊x⌋₊).filter fun m ↦ Nat.IsAlmostPrime 2 m ∧ m.minFac = nthPrimeOne i := by
    ext m
    simp only [U, I, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hm_icc, hm2, hm_min⟩
      have hi_mem := semiprime_minFac_index_mem (Finset.mem_Icc.mpr hm_icc) hm2 hm_min
      have hm2_ge : 2 ≤ m := IsAlmostPrime.two_le hm2 (by decide)
      have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
      refine ⟨Nat.count Nat.Prime m.minFac + 1, Finset.mem_Icc.mp hi_mem, hm_icc, hm2, ?_⟩
      exact (nthPrimeOne_count_add_one hmin_p).symm
    · rintro ⟨i, hi, hm_icc, hm2, hmin_eq⟩
      refine ⟨hm_icc, hm2, ?_⟩
      rw [hmin_eq]
      exact nthPrimeOne_le_nthPrimeOne hi.1
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi1 : 1 ≤ i := hn.trans hi.1
    have hsqrt : (nthPrimeOne i : ℝ) ≤ Real.sqrt x :=
      (nthPrimeOne_le_real_iff_le_primeCounting hi1 (Real.sqrt x)).mpr hi.2
    rw [← semiprimeCountWithMinFac_def, semiprimeCountWithMinFac_eq hi1 hsqrt]
  · intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hmi hmj
    simp only [Finset.mem_filter] at hmi hmj
    have hpeq : nthPrimeOne i = nthPrimeOne j := hmi.2.2.symm.trans hmj.2.2
    have hi1 : 1 ≤ i := hn.trans (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := hn.trans (Finset.mem_Icc.mp hj).1
    exact hij (strictMonoOn_nthPrimeOne.injOn hi1 hj1 hpeq)

/-- For $1 \le n$, the number of square-free semiprimes $\le x$ whose smallest prime factor is at
least $p_n$ equals $\sum_{i=n}^{\pi(\sqrt{x})} (\pi(x / p_i) - i)$. -/
theorem sqfreeAlmostPrimeCountMinFacGe_two_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    sqfreeAlmostPrimeCountMinFacGe 2 x (nthPrimeOne n) = sqfreeAlmostPrimeSum 2 x n := by
  rw [sqfreeAlmostPrimeCountMinFacGe_def, sqfreeAlmostPrimeSum_two]
  set U : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter fun m ↦
    Nat.IsAlmostPrime 2 m ∧ Squarefree m ∧ nthPrimeOne n ≤ m.minFac
  set I : Finset ℕ := Finset.Icc n (Nat.primeCounting ⌊Real.sqrt x⌋₊)
  have hpart :
      U = I.biUnion fun i ↦
        (Finset.Icc 1 ⌊x⌋₊).filter fun m ↦
          Nat.IsAlmostPrime 2 m ∧ Squarefree m ∧ m.minFac = nthPrimeOne i := by
    ext m
    simp only [U, I, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hm_icc, hm2, hsqf, hm_min⟩
      have hi_mem := semiprime_minFac_index_mem (Finset.mem_Icc.mpr hm_icc) hm2 hm_min
      have hm2_ge : 2 ≤ m := IsAlmostPrime.two_le hm2 (by decide)
      have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
      refine ⟨Nat.count Nat.Prime m.minFac + 1, Finset.mem_Icc.mp hi_mem, hm_icc, hm2, hsqf, ?_⟩
      exact (nthPrimeOne_count_add_one hmin_p).symm
    · rintro ⟨i, hi, hm_icc, hm2, hsqf, hmin_eq⟩
      refine ⟨hm_icc, hm2, hsqf, ?_⟩
      rw [hmin_eq]
      exact nthPrimeOne_le_nthPrimeOne hi.1
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi1 : 1 ≤ i := hn.trans hi.1
    have hsqrt : (nthPrimeOne i : ℝ) ≤ Real.sqrt x :=
      (nthPrimeOne_le_real_iff_le_primeCounting hi1 (Real.sqrt x)).mpr hi.2
    rw [← sqfreeSemiprimeCountWithMinFac_def, sqfreeSemiprimeCountWithMinFac_eq hi1 hsqrt]
  · intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hmi hmj
    simp only [Finset.mem_filter] at hmi hmj
    have hpeq : nthPrimeOne i = nthPrimeOne j := hmi.2.2.2.symm.trans hmj.2.2.2
    have hi1 : 1 ≤ i := hn.trans (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := hn.trans (Finset.mem_Icc.mp hj).1
    exact hij (strictMonoOn_nthPrimeOne.injOn hi1 hj1 hpeq)

/-- Noel–Panos–Wilson semiprime counting formula:
$\pi_2(x) = \sum_{i=1}^{\pi(\sqrt{x})} (\pi(x / p_i) - i + 1)$. -/
theorem almostPrimeCount_two_eq (x : ℝ) :
    almostPrimeCount 2 x = almostPrimeSum 2 x 1 := by
  rw [← almostPrimeCountMinFacGe_eq_of_le_two (by decide : 1 ≤ 2)
    (by simp : nthPrimeOne 1 ≤ 2) x, almostPrimeCountMinFacGe_two_eq le_rfl x]

/-- Square-free semiprime counting formula:
$\pi_2^*(x) = \sum_{i=1}^{\pi(\sqrt{x})} (\pi(x / p_i) - i)$. -/
theorem sqfreeAlmostPrimeCount_two_eq (x : ℝ) :
    sqfreeAlmostPrimeCount 2 x = sqfreeAlmostPrimeSum 2 x 1 := by
  rw [← sqfreeAlmostPrimeCountMinFacGe_eq_of_le_two (by decide : 1 ≤ 2)
    (by simp : nthPrimeOne 1 ≤ 2) x, sqfreeAlmostPrimeCountMinFacGe_two_eq le_rfl x]

/-! ### Concrete semiprime non-vacuity witnesses -/

private lemma primeCounting_two_eq_one : Nat.primeCounting 2 = 1 := by
  rw [← nthPrimeOne_one, primeCounting_nthPrimeOne le_rfl]

private lemma primeCounting_three_eq_two : Nat.primeCounting 3 = 2 := by
  rw [← nthPrimeOne_two, primeCounting_nthPrimeOne (by decide)]

private lemma primeCounting_five_eq_three : Nat.primeCounting 5 = 3 := by
  rw [← nthPrimeOne_three, primeCounting_nthPrimeOne (by decide)]

private lemma floor_sqrt_ten_eq_three : ⌊Real.sqrt 10⌋₊ = 3 := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg 10)]
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (3 : ℕ))]
    exact Real.sqrt_le_sqrt (by norm_num)
  · exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Witness: $\pi_2(10) = 4$ (counting $4, 6, 9, 10$). -/
theorem almostPrimeCount_two_ten : almostPrimeCount 2 10 = 4 := by
  have h10_3 : ⌊(10 : ℝ) / ((3 : ℕ) : ℝ)⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [almostPrimeCount_two_eq, almostPrimeSum_two, floor_sqrt_ten_eq_three,
    primeCounting_three_eq_two, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  rw [nthPrimeOne_one, nthPrimeOne_two,
    show ⌊(10 : ℝ) / ((2 : ℕ) : ℝ)⌋₊ = 5 by norm_num, h10_3,
    primeCounting_five_eq_three, primeCounting_three_eq_two]

/-- Witness: $\pi_2^*(10) = 2$ (counting $6, 10$). -/
theorem sqfreeAlmostPrimeCount_two_ten : sqfreeAlmostPrimeCount 2 10 = 2 := by
  have h10_3 : ⌊(10 : ℝ) / ((3 : ℕ) : ℝ)⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [sqfreeAlmostPrimeCount_two_eq, sqfreeAlmostPrimeSum_two, floor_sqrt_ten_eq_three,
    primeCounting_three_eq_two, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  rw [nthPrimeOne_one, nthPrimeOne_two,
    show ⌊(10 : ℝ) / ((2 : ℕ) : ℝ)⌋₊ = 5 by norm_num, h10_3,
    primeCounting_five_eq_three, primeCounting_three_eq_two]

/-- Witness: $\pi_2(4) = 1$ (counting $4 = 2^2$). -/
theorem almostPrimeCount_two_four : almostPrimeCount 2 4 = 1 := by
  have hsq : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [almostPrimeCount_two_eq, almostPrimeSum_two, hsq,
    show ⌊(2 : ℝ)⌋₊ = 2 by norm_num, primeCounting_two_eq_one, Finset.Icc_self,
    Finset.sum_singleton, nthPrimeOne_one, show ⌊(4 : ℝ) / ((2 : ℕ) : ℝ)⌋₊ = 2 by norm_num,
    primeCounting_two_eq_one]

/-- Witness: $\pi_2^*(4) = 0$. -/
theorem sqfreeAlmostPrimeCount_two_four : sqfreeAlmostPrimeCount 2 4 = 0 := by
  have hsq : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [sqfreeAlmostPrimeCount_two_eq, sqfreeAlmostPrimeSum_two, hsq,
    show ⌊(2 : ℝ)⌋₊ = 2 by norm_num, primeCounting_two_eq_one, Finset.Icc_self,
    Finset.sum_singleton, nthPrimeOne_one, show ⌊(4 : ℝ) / ((2 : ℕ) : ℝ)⌋₊ = 2 by norm_num,
    primeCounting_two_eq_one, Nat.sub_self]

end Papers.arxiv_2310_14989
