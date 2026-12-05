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

public import Papers.arxiv_2310_14989.Semiprime

import Mathlib.Data.Nat.Squarefree

/-!
# General $k$-Almost Prime and Square-Free $k$-Almost Prime Counting Formulas

Formalizes Section 3 and Theorem 1.1 of Steven Creech,
*A Formula for the Number of $k$-almost Primes* (`arXiv:2310.14989v1`), proving the general
inductive counting formulas for $k$-almost primes $\pi_k(x)$ and square-free $k$-almost primes
$\pi_k^*(x)$ ($k \ge 2$), their explicit $(k - 1)$-tuple iterated-sum forms, the $k = 3$ sphenic
specialization, formal counterexamples to the literal unindexed denominator $p_1 \cdots p_{k-1}$,
and concrete $k = 3, 4$ non-vacuity checks.

## Main declarations

- `Papers.arxiv_2310_14989.almostPrimeCountMinFacGe_eq`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCountMinFacGe_eq`:
  inductive counting formulas for $k$-almost primes and square-free $k$-almost primes $\le x$
  whose smallest prime factor is at least $p_n$ ($k \ge 2$, $n \ge 1$).
- `Papers.arxiv_2310_14989.almostPrimeCount_eq`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_eq`:
  main formulas for $\pi_k(x)$ and $\pi_k^*(x)$ ($k \ge 2$).
- `Papers.arxiv_2310_14989.almostPrimeCountMinFacGe_eq_sum_tuple`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCountMinFacGe_eq_sum_tuple`,
  `Papers.arxiv_2310_14989.almostPrimeCount_eq_sum_tuple`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_eq_sum_tuple`: explicit $(k - 1)$-tuple
  iterated-sum forms.
- `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_three_eq`: explicit $k = 3$ sphenic number
  formula.
- `Papers.arxiv_2310_14989.literalPrintedAlmostPrimeSum3`,
  `Papers.arxiv_2310_14989.literalPrintedSqfreeAlmostPrimeSum3`,
  `Papers.arxiv_2310_14989.literalPrintedAlmostPrimeSum3_27_ne`,
  `Papers.arxiv_2310_14989.literalPrintedSqfreeAlmostPrimeSum3_66_ne`: formal counterexamples
  showing why the denominator product must use $p_{i_1} \cdots p_{i_{k-1}}$ rather than
  $p_1 \cdots p_{k-1}$.
- `Papers.arxiv_2310_14989.almostPrimeCount_three_27_eq_five`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_three_30_eq_one`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_three_66_eq_three`,
  `Papers.arxiv_2310_14989.almostPrimeCount_four_24_eq_two`,
  `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_four_210_eq_one`: concrete $k = 3, 4$
  evaluations.

## Source correspondence

- `main.tex` (`arXiv:2310.14989v1`):
  - Lemma 3.1 (lines 135–146, Equations `(5)` and `(6)`):
    `Papers.arxiv_2310_14989.almostPrimeCountMinFacGe_eq`,
    `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCountMinFacGe_eq`,
    `Papers.arxiv_2310_14989.almostPrimeCountMinFacGe_eq_sum_tuple`,
    `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCountMinFacGe_eq_sum_tuple`.
  - Theorem 1.1 (lines 78–87, Equations `(3)` and `(4)`):
    `Papers.arxiv_2310_14989.almostPrimeCount_eq`,
    `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_eq`,
    `Papers.arxiv_2310_14989.almostPrimeCount_eq_sum_tuple`,
    `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_eq_sum_tuple`.
  - Remark (lines 89–91, sphenic numbers $\pi_3^*(x)$):
    `Papers.arxiv_2310_14989.sqfreeAlmostPrimeCount_three_eq`.

## Formalization notes

See `README.md#formalization-notes` for the subscript typo $p_1 p_2 \cdots p_{k-1}$ in
Theorem 1.1 and Lemma 3.1, witnessed by
`Papers.arxiv_2310_14989.literalPrintedAlmostPrimeSum3_27_ne` and
`Papers.arxiv_2310_14989.literalPrintedSqfreeAlmostPrimeSum3_66_ne`.
-/

@[expose] public section

open Finset
open scoped ArithmeticFunction.Omega
open Nat (nthPrimeOne nthPrimeOne_prime nthPrimeOne_one nthPrimeOne_two nthPrimeOne_three
  nthPrimeOne_four nthPrimeOne_five nthPrimeOne_count_add_one nthPrimeOne_lt_nthPrimeOne
  nthPrimeOne_le_nthPrimeOne strictMonoOn_nthPrimeOne)

namespace Papers.arxiv_2310_14989

/-! ### Inductive decomposition by smallest prime factor (`Lem:kalmostlemma`) -/

private lemma minFac_mul_eq_of_le_minFac {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q)
    (hpq : p ≤ q.minFac) : (p * q).minFac = p := by
  refine Nat.le_antisymm (Nat.minFac_le_of_dvd hp.two_le ⟨q, rfl⟩) ?_
  have hmin_p : (p * q).minFac.Prime := Nat.minFac_prime (by nlinarith [hp.two_le])
  rcases hmin_p.dvd_mul.mp (Nat.minFac_dvd (p * q)) with hdvd | hdvd
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hmin_p hp).mp hdvd).symm
  · exact hpq.trans (Nat.minFac_le_of_dvd hmin_p.two_le hdvd)

private lemma almostPrime_minFac_index_mem {k n m : ℕ} {x : ℝ} (hk : 1 ≤ k)
    (hm_icc : m ∈ Finset.Icc 1 ⌊x⌋₊) (hmk : Nat.IsAlmostPrime k m)
    (hm_min : nthPrimeOne n ≤ m.minFac) :
    Nat.count Nat.Prime m.minFac + 1 ∈
      Finset.Icc n (Nat.primeCounting ⌊x ^ (1 / (k : ℝ))⌋₊) := by
  rw [Finset.mem_Icc] at hm_icc ⊢
  have hx0 : 0 ≤ x := by
    by_contra hneg
    rw [Nat.floor_of_nonpos (le_of_not_ge hneg)] at hm_icc
    omega
  have hm_real : (m : ℝ) ≤ x := (Nat.cast_le.mpr hm_icc.2).trans (Nat.floor_le hx0)
  have hm2 : 2 ≤ m := IsAlmostPrime.two_le hmk hk
  have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
  set i := Nat.count Nat.Prime m.minFac + 1
  have hi1 : 1 ≤ i := Nat.le_add_left 1 _
  have hip : nthPrimeOne i = m.minFac := nthPrimeOne_count_add_one hmin_p
  have hni : n ≤ i := by
    by_contra hlt
    have h1 : i < n := Nat.lt_of_not_ge hlt
    have h2 := nthPrimeOne_lt_nthPrimeOne hi1 h1
    omega
  have hirpow : i ≤ Nat.primeCounting ⌊x ^ (1 / (k : ℝ))⌋₊ := by
    rw [← nthPrimeOne_le_real_iff_le_primeCounting hi1, hip]
    exact IsAlmostPrime.minFac_le_rpow hk hmk hm_real
  exact ⟨hni, hirpow⟩

private lemma almostPrime_succ_decompose {k m p : ℕ} (hk : 2 ≤ k)
    (hm : Nat.IsAlmostPrime (k + 1) m) (hmin : m.minFac = p) :
    Nat.IsAlmostPrime k (m / p) ∧ p ≤ (m / p).minFac ∧ p * (m / p) = m := by
  have hm2 : 2 ≤ m := IsAlmostPrime.two_le hm (by omega)
  have hp : p.Prime := hmin ▸ Nat.minFac_prime (by omega)
  have hpdvd : p ∣ m := hmin ▸ Nat.minFac_dvd m
  set q := m / p
  have hmul : p * q = m := Nat.mul_div_cancel' hpdvd
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hΩq : Ω q = k := by
    have hfac := ArithmeticFunction.cardFactors_mul hp.ne_zero hq0
    rw [hmul, hm.2, ArithmeticFunction.cardFactors_apply_prime hp] at hfac
    omega
  have hqk : Nat.IsAlmostPrime k q := ⟨hq0, hΩq⟩
  have hq2 : 2 ≤ q := IsAlmostPrime.two_le hqk (by omega)
  have hq_min_p : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hpq : p ≤ q.minFac :=
    hmin ▸ Nat.minFac_le_of_dvd hq_min_p.two_le
      (dvd_trans (Nat.minFac_dvd q) ⟨p, by rw [← hmul, mul_comm]⟩)
  exact ⟨hqk, hpq, hmul⟩

private lemma almostPrimeCountMinFacGe_eq_sum_minFac {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (x : ℝ) :
    almostPrimeCountMinFacGe (k + 1) x (nthPrimeOne n) =
      ∑ i ∈ Finset.Icc n (Nat.primeCounting ⌊x ^ (1 / ((k + 1 : ℕ) : ℝ))⌋₊),
        almostPrimeCountMinFacGe k (x / (nthPrimeOne i : ℝ)) (nthPrimeOne i) := by
  rw [almostPrimeCountMinFacGe_def]
  set U : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter fun m ↦
    Nat.IsAlmostPrime (k + 1) m ∧ nthPrimeOne n ≤ m.minFac
  set I : Finset ℕ := Finset.Icc n (Nat.primeCounting ⌊x ^ (1 / ((k + 1 : ℕ) : ℝ))⌋₊)
  have hpart :
      U = I.biUnion fun i ↦
        (Finset.Icc 1 ⌊x⌋₊).filter fun m ↦
          Nat.IsAlmostPrime (k + 1) m ∧ m.minFac = nthPrimeOne i := by
    ext m
    simp only [U, I, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hm_icc, hmk, hm_min⟩
      have hi_mem := almostPrime_minFac_index_mem (by omega : 1 ≤ k + 1)
        (Finset.mem_Icc.mpr hm_icc) hmk hm_min
      have hm2 : 2 ≤ m := IsAlmostPrime.two_le hmk (by omega)
      have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
      refine ⟨Nat.count Nat.Prime m.minFac + 1, Finset.mem_Icc.mp hi_mem, hm_icc, hmk, ?_⟩
      exact (nthPrimeOne_count_add_one hmin_p).symm
    · rintro ⟨i, hi, hm_icc, hmk, hmin_eq⟩
      refine ⟨hm_icc, hmk, ?_⟩
      rw [hmin_eq]
      exact nthPrimeOne_le_nthPrimeOne hi.1
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    set p := nthPrimeOne i
    have hp : p.Prime := nthPrimeOne_prime i
    rw [almostPrimeCountMinFacGe_def]
    refine (Finset.card_bij (fun q _ ↦ p * q) ?_ ?_ ?_).symm
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      rcases hq with ⟨⟨hq1, hqx⟩, hqk, hpq⟩
      have hx0 : 0 ≤ x := by
        by_contra hneg
        have hlt : x < 0 := lt_of_not_ge hneg
        have hxi : x / (p : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlt.le (Nat.cast_nonneg _)
        rw [Nat.floor_of_nonpos hxi] at hqx
        omega
      have hmul_le : p * q ≤ ⌊x⌋₊ := by
        refine Nat.le_floor ?_
        rw [Nat.cast_mul]
        exact (nat_le_floor_div_iff hx0 hp.one_le).mpr hqx
      have hq2 : 2 ≤ q := IsAlmostPrime.two_le hqk (by omega)
      have hmul_ap : Nat.IsAlmostPrime (k + 1) (p * q) := by
        simpa [Nat.add_comm 1 k] using hp.isAlmostPrime_one.mul hqk
      exact ⟨⟨Nat.mul_pos hp.pos hq1, hmul_le⟩, hmul_ap,
        minFac_mul_eq_of_le_minFac hp hq2 hpq⟩
    · intro q₁ _ q₂ _ hmul
      exact mul_left_cancel₀ hp.ne_zero hmul
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      rcases hm with ⟨⟨_, hmx⟩, hmk1, hmin⟩
      obtain ⟨hqk, hpq, hmul⟩ := almostPrime_succ_decompose hk hmk1 hmin
      set q := m / p
      have hx0 : 0 ≤ x := by
        by_contra hneg
        rw [Nat.floor_of_nonpos (le_of_not_ge hneg)] at hmx
        omega
      have hqx : q ≤ ⌊x / (p : ℝ)⌋₊ := by
        refine (nat_le_floor_div_iff hx0 hp.one_le).mp ?_
        have hcast : ((p * q : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr (hmul.symm ▸ hmx)).trans (Nat.floor_le hx0)
        simpa [Nat.cast_mul] using hcast
      have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hqk.1
      exact ⟨q, ⟨⟨hq1, hqx⟩, hqk, hpq⟩, hmul⟩
  · intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hmi hmj
    simp only [Finset.mem_filter] at hmi hmj
    have hpeq : nthPrimeOne i = nthPrimeOne j := hmi.2.2.symm.trans hmj.2.2
    have hi1 : 1 ≤ i := hn.trans (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := hn.trans (Finset.mem_Icc.mp hj).1
    exact hij (strictMonoOn_nthPrimeOne.injOn hi1 hj1 hpeq)

private lemma sqfree_mul_iff_succ_minFac {i q : ℕ} (hi : 1 ≤ i) (hq : 2 ≤ q) :
    (nthPrimeOne i).Coprime q ∧ nthPrimeOne i ≤ q.minFac ↔
      nthPrimeOne (i + 1) ≤ q.minFac := by
  have hp : (nthPrimeOne i).Prime := nthPrimeOne_prime i
  have hq_min_p : q.minFac.Prime := Nat.minFac_prime (by omega)
  rw [nthPrimeOne_succ_le_iff_lt hi hq_min_p]
  refine ⟨fun ⟨hcop, hle⟩ ↦ lt_of_le_of_ne hle ?_, fun hlt ↦ ⟨?_, hlt.le⟩⟩
  · intro heq
    have hdvd : nthPrimeOne i ∣ q := heq ▸ Nat.minFac_dvd q
    have h1 : nthPrimeOne i ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hdvd
    exact hp.not_dvd_one h1
  · refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hle := Nat.minFac_le_of_dvd hp.two_le hdvd
    omega

private lemma sqfreeAlmostPrimeCountMinFacGe_eq_sum_minFac {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (x : ℝ) :
    sqfreeAlmostPrimeCountMinFacGe (k + 1) x (nthPrimeOne n) =
      ∑ i ∈ Finset.Icc n (Nat.primeCounting ⌊x ^ (1 / ((k + 1 : ℕ) : ℝ))⌋₊),
        sqfreeAlmostPrimeCountMinFacGe k (x / (nthPrimeOne i : ℝ)) (nthPrimeOne (i + 1)) := by
  rw [sqfreeAlmostPrimeCountMinFacGe_def]
  set U : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter fun m ↦
    Nat.IsAlmostPrime (k + 1) m ∧ Squarefree m ∧ nthPrimeOne n ≤ m.minFac
  set I : Finset ℕ := Finset.Icc n (Nat.primeCounting ⌊x ^ (1 / ((k + 1 : ℕ) : ℝ))⌋₊)
  have hpart :
      U = I.biUnion fun i ↦
        (Finset.Icc 1 ⌊x⌋₊).filter fun m ↦
          Nat.IsAlmostPrime (k + 1) m ∧ Squarefree m ∧ m.minFac = nthPrimeOne i := by
    ext m
    simp only [U, I, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hm_icc, hmk, hsqf, hm_min⟩
      have hi_mem := almostPrime_minFac_index_mem (by omega : 1 ≤ k + 1)
        (Finset.mem_Icc.mpr hm_icc) hmk hm_min
      have hm2 : 2 ≤ m := IsAlmostPrime.two_le hmk (by omega)
      have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
      refine ⟨Nat.count Nat.Prime m.minFac + 1, Finset.mem_Icc.mp hi_mem, hm_icc, hmk, hsqf, ?_⟩
      exact (nthPrimeOne_count_add_one hmin_p).symm
    · rintro ⟨i, hi, hm_icc, hmk, hsqf, hmin_eq⟩
      refine ⟨hm_icc, hmk, hsqf, ?_⟩
      rw [hmin_eq]
      exact nthPrimeOne_le_nthPrimeOne hi.1
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi1 : 1 ≤ i := hn.trans hi.1
    set p := nthPrimeOne i
    have hp : p.Prime := nthPrimeOne_prime i
    rw [sqfreeAlmostPrimeCountMinFacGe_def]
    refine (Finset.card_bij (fun q _ ↦ p * q) ?_ ?_ ?_).symm
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      rcases hq with ⟨⟨hq1, hqx⟩, hqk, hsqf_q, hp1_q⟩
      have hx0 : 0 ≤ x := by
        by_contra hneg
        have hlt : x < 0 := lt_of_not_ge hneg
        have hxi : x / (p : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlt.le (Nat.cast_nonneg _)
        rw [Nat.floor_of_nonpos hxi] at hqx
        omega
      have hmul_le : p * q ≤ ⌊x⌋₊ := by
        refine Nat.le_floor ?_
        rw [Nat.cast_mul]
        exact (nat_le_floor_div_iff hx0 hp.one_le).mpr hqx
      have hq2 : 2 ≤ q := IsAlmostPrime.two_le hqk (by omega)
      obtain ⟨hcop, hpq⟩ := (sqfree_mul_iff_succ_minFac hi1 hq2).mpr hp1_q
      have hsqf_pq : Squarefree (p * q) :=
        Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, hsqf_q⟩
      have hmul_ap : Nat.IsAlmostPrime (k + 1) (p * q) := by
        simpa [Nat.add_comm 1 k] using hp.isAlmostPrime_one.mul hqk
      exact ⟨⟨Nat.mul_pos hp.pos hq1, hmul_le⟩, hmul_ap,
        hsqf_pq, minFac_mul_eq_of_le_minFac hp hq2 hpq⟩
    · intro q₁ _ q₂ _ hmul
      exact mul_left_cancel₀ hp.ne_zero hmul
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      rcases hm with ⟨⟨_, hmx⟩, hmk1, hsqf_m, hmin⟩
      obtain ⟨hqk, hpq, hmul⟩ := almostPrime_succ_decompose hk hmk1 hmin
      set q := m / p
      have hx0 : 0 ≤ x := by
        by_contra hneg
        rw [Nat.floor_of_nonpos (le_of_not_ge hneg)] at hmx
        omega
      have hqx : q ≤ ⌊x / (p : ℝ)⌋₊ := by
        refine (nat_le_floor_div_iff hx0 hp.one_le).mp ?_
        have hcast : ((p * q : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr (hmul.symm ▸ hmx)).trans (Nat.floor_le hx0)
        simpa [Nat.cast_mul] using hcast
      have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hqk.1
      have hq2 : 2 ≤ q := IsAlmostPrime.two_le hqk (by omega)
      obtain ⟨hcop, _, hsqf_q⟩ := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsqf_m)
      have hp1_q : nthPrimeOne (i + 1) ≤ q.minFac :=
        (sqfree_mul_iff_succ_minFac hi1 hq2).mp ⟨hcop, hpq⟩
      exact ⟨q, ⟨⟨hq1, hqx⟩, hqk, hsqf_q, hp1_q⟩, hmul⟩
  · intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hmi hmj
    simp only [Finset.mem_filter] at hmi hmj
    have hpeq : nthPrimeOne i = nthPrimeOne j := hmi.2.2.2.symm.trans hmj.2.2.2
    have hi1 : 1 ≤ i := hn.trans (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := hn.trans (Finset.mem_Icc.mp hj).1
    exact hij (strictMonoOn_nthPrimeOne.injOn hi1 hj1 hpeq)

/-! ### General $k$-almost prime and square-free counting formulas -/

/-- For $k \ge 2$ and $n \ge 1$, the number of $k$-almost primes $\le x$ whose smallest prime factor
is at least $p_n$ equals `Nat.almostPrimeSum k x n`. -/
theorem almostPrimeCountMinFacGe_eq {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (x : ℝ) :
    almostPrimeCountMinFacGe k x (nthPrimeOne n) = almostPrimeSum k x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m generalizing n x with
  | zero => exact almostPrimeCountMinFacGe_two_eq hn x
  | succ m ih =>
    have hm2 : 2 ≤ m + 2 := by omega
    rw [almostPrimeCountMinFacGe_eq_sum_minFac hm2 hn x, almostPrimeSum_succ hm2]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact ih (hn.trans hi.1) (x / (nthPrimeOne i : ℝ))

/-- For $k \ge 2$ and $n \ge 1$, the number of square-free $k$-almost primes $\le x$ whose smallest
prime factor is at least $p_n$ equals `Nat.sqfreeAlmostPrimeSum k x n`. -/
theorem sqfreeAlmostPrimeCountMinFacGe_eq {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (x : ℝ) :
    sqfreeAlmostPrimeCountMinFacGe k x (nthPrimeOne n) = sqfreeAlmostPrimeSum k x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m generalizing n x with
  | zero => exact sqfreeAlmostPrimeCountMinFacGe_two_eq hn x
  | succ m ih =>
    have hm2 : 2 ≤ m + 2 := by omega
    rw [sqfreeAlmostPrimeCountMinFacGe_eq_sum_minFac hm2 hn x, sqfreeAlmostPrimeSum_succ hm2]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact ih (by omega) (x / (nthPrimeOne i : ℝ))

/-- For $k \ge 2$, $\pi_k(x)$ equals the nested prime-counting formula
`Nat.almostPrimeSum k x 1`. -/
theorem almostPrimeCount_eq {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    almostPrimeCount k x = almostPrimeSum k x 1 := by
  rw [← almostPrimeCountMinFacGe_eq_of_le_two (by omega : 1 ≤ k)
    (by simp : nthPrimeOne 1 ≤ 2) x, almostPrimeCountMinFacGe_eq hk le_rfl x]

/-- For $k \ge 2$, $\pi_k^*(x)$ equals the nested prime-counting formula
`Nat.sqfreeAlmostPrimeSum k x 1`. -/
theorem sqfreeAlmostPrimeCount_eq {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    sqfreeAlmostPrimeCount k x = sqfreeAlmostPrimeSum k x 1 := by
  rw [← sqfreeAlmostPrimeCountMinFacGe_eq_of_le_two (by omega : 1 ≤ k)
    (by simp : nthPrimeOne 1 ≤ 2) x, sqfreeAlmostPrimeCountMinFacGe_eq hk le_rfl x]

/-- Explicit $(m + 1)$-tuple iterated-sum formula for $(m + 2)$-almost primes $\le x$ whose
smallest prime factor is at least $p_n$ ($n \ge 1$). -/
theorem almostPrimeCountMinFacGe_eq_sum_tuple (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    almostPrimeCountMinFacGe (m + 2) x (nthPrimeOne n) =
      ∑ ι ∈ almostPrimeTupleSet m x n,
        (Nat.primeCounting ⌊x / ∏ j : Fin (m + 1), (nthPrimeOne (ι j) : ℝ)⌋₊ -
          ι (Fin.last m) + 1) := by
  rw [almostPrimeCountMinFacGe_eq (by omega) hn x, almostPrimeSum_eq_sum_tuple]

/-- Explicit $(m + 1)$-tuple iterated-sum formula for square-free $(m + 2)$-almost primes $\le x$
whose smallest prime factor is at least $p_n$ ($n \ge 1$). -/
theorem sqfreeAlmostPrimeCountMinFacGe_eq_sum_tuple (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    sqfreeAlmostPrimeCountMinFacGe (m + 2) x (nthPrimeOne n) =
      ∑ ι ∈ sqfreeAlmostPrimeTupleSet m x n,
        (Nat.primeCounting ⌊x / ∏ j : Fin (m + 1), (nthPrimeOne (ι j) : ℝ)⌋₊ -
          ι (Fin.last m)) := by
  rw [sqfreeAlmostPrimeCountMinFacGe_eq (by omega) hn x, sqfreeAlmostPrimeSum_eq_sum_tuple]

/-- Explicit $(m + 1)$-tuple iterated-sum formula for $\pi_{m+2}(x)$. -/
theorem almostPrimeCount_eq_sum_tuple (m : ℕ) (x : ℝ) :
    almostPrimeCount (m + 2) x =
      ∑ ι ∈ almostPrimeTupleSet m x 1,
        (Nat.primeCounting ⌊x / ∏ j : Fin (m + 1), (nthPrimeOne (ι j) : ℝ)⌋₊ -
          ι (Fin.last m) + 1) := by
  rw [almostPrimeCount_eq (by omega) x, almostPrimeSum_eq_sum_tuple]

/-- Explicit $(m + 1)$-tuple iterated-sum formula for $\pi_{m+2}^*(x)$. -/
theorem sqfreeAlmostPrimeCount_eq_sum_tuple (m : ℕ) (x : ℝ) :
    sqfreeAlmostPrimeCount (m + 2) x =
      ∑ ι ∈ sqfreeAlmostPrimeTupleSet m x 1,
        (Nat.primeCounting ⌊x / ∏ j : Fin (m + 1), (nthPrimeOne (ι j) : ℝ)⌋₊ -
          ι (Fin.last m)) := by
  rw [sqfreeAlmostPrimeCount_eq (by omega) x, sqfreeAlmostPrimeSum_eq_sum_tuple]

/-- Explicit double-sum formula for sphenic numbers $\pi_3^*(x)$. -/
theorem sqfreeAlmostPrimeCount_three_eq (x : ℝ) :
    sqfreeAlmostPrimeCount 3 x =
      ∑ i₂ ∈ Finset.Icc 1 (Nat.primeCounting ⌊x ^ (1 / (3 : ℝ))⌋₊),
        ∑ i₁ ∈ Finset.Icc (i₂ + 1) (Nat.primeCounting ⌊Real.sqrt (x / (nthPrimeOne i₂ : ℝ))⌋₊),
          (Nat.primeCounting ⌊x / ((nthPrimeOne i₁ : ℝ) * (nthPrimeOne i₂ : ℝ))⌋₊ - i₁) := by
  rw [sqfreeAlmostPrimeCount_eq (by decide) x, sqfreeAlmostPrimeSum_succ (by decide)]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [sqfreeAlmostPrimeSum_two]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [div_div, mul_comm (nthPrimeOne i₂ : ℝ)]

/-! ### Erratum counterexamples for the unindexed denominator $p_1 p_2 \cdots p_{k-1}$ -/

/-- Unindexed $k = 3$ sum using the fixed product $p_1 p_2$ in the denominator instead of
$p_{i_1} p_{i_2}$. -/
noncomputable def literalPrintedAlmostPrimeSum3 (x : ℝ) : ℕ :=
  ∑ i₂ ∈ Finset.Icc 1 (Nat.primeCounting ⌊x ^ (1 / (3 : ℝ))⌋₊),
    ∑ i₁ ∈ Finset.Icc i₂ (Nat.primeCounting ⌊Real.sqrt (x / (nthPrimeOne i₂ : ℝ))⌋₊),
      (Nat.primeCounting ⌊x / ((nthPrimeOne 1 : ℝ) * (nthPrimeOne 2 : ℝ))⌋₊ - i₁ + 1)

/-- Unindexed square-free $k = 3$ sum using the fixed product $p_1 p_2$ in the denominator instead
of $p_{i_1} p_{i_2}$. -/
noncomputable def literalPrintedSqfreeAlmostPrimeSum3 (x : ℝ) : ℕ :=
  ∑ i₂ ∈ Finset.Icc 1 (Nat.primeCounting ⌊x ^ (1 / (3 : ℝ))⌋₊),
    ∑ i₁ ∈ Finset.Icc (i₂ + 1) (Nat.primeCounting ⌊Real.sqrt (x / (nthPrimeOne i₂ : ℝ))⌋₊),
      (Nat.primeCounting ⌊x / ((nthPrimeOne 1 : ℝ) * (nthPrimeOne 2 : ℝ))⌋₊ - i₁)

private lemma primeCounting_two_eq_one : Nat.primeCounting 2 = 1 := by
  rw [← nthPrimeOne_one, primeCounting_nthPrimeOne le_rfl]

private lemma primeCounting_three_eq_two : Nat.primeCounting 3 = 2 := by
  rw [← nthPrimeOne_two, primeCounting_nthPrimeOne (by decide)]

private lemma primeCounting_four_eq_two : Nat.primeCounting 4 = 2 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ]
  simp only [show ¬ Nat.Prime 4 by decide, ↓reduceIte, add_zero]
  simpa [Nat.primeCounting, Nat.primeCounting'] using primeCounting_three_eq_two

private lemma primeCounting_five_eq_three : Nat.primeCounting 5 = 3 := by
  rw [← nthPrimeOne_three, primeCounting_nthPrimeOne (by decide)]

private lemma primeCounting_six_eq_three : Nat.primeCounting 6 = 3 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ]
  simp only [show ¬ Nat.Prime 6 by decide, ↓reduceIte, add_zero]
  simpa [Nat.primeCounting, Nat.primeCounting'] using primeCounting_five_eq_three

private lemma primeCounting_seven_eq_four : Nat.primeCounting 7 = 4 := by
  rw [← nthPrimeOne_four, primeCounting_nthPrimeOne (by decide)]

private lemma primeCounting_eleven_eq_five : Nat.primeCounting 11 = 5 := by
  rw [← nthPrimeOne_five, primeCounting_nthPrimeOne (by decide)]

private lemma floor_rpow_eq_of_pow_le_lt {x : ℝ} {k n : ℕ} (hx : 0 ≤ x) (hk : 1 ≤ k)
    (hle : ((n : ℕ) : ℝ) ^ k ≤ x) (hlt : x < ((n + 1 : ℕ) : ℝ) ^ k) :
    ⌊x ^ (1 / (k : ℝ))⌋₊ = n := by
  rw [Nat.floor_eq_iff (Real.rpow_nonneg hx _)]
  have hpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  constructor
  · rw [one_div, Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg n) hx hpos]
    simpa [Real.rpow_natCast] using hle
  · rw [one_div, ← Nat.cast_add_one,
      Real.rpow_inv_lt_iff_of_pos hx (Nat.cast_nonneg (n + 1)) hpos]
    simpa [Real.rpow_natCast] using hlt

private lemma floor_sqrt_eq_of_sq_le_lt {x : ℝ} {n : ℕ} (hle : ((n : ℕ) : ℝ) ^ 2 ≤ x)
    (hlt : x < ((n + 1 : ℕ) : ℝ) ^ 2) :
    ⌊Real.sqrt x⌋₊ = n := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg x)]
  constructor
  · rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
    exact Real.sqrt_le_sqrt hle
  · rw [← Nat.cast_add_one]
    exact Real.sqrt_lt' (Nat.cast_pos.mpr (Nat.succ_pos n)) |>.mpr hlt

/-- Concrete $k = 3$ evaluation: $\pi_3(27) = 5$ (counting $8, 12, 18, 20, 27$). -/
theorem almostPrimeCount_three_27_eq_five : almostPrimeCount 3 27 = 5 := by
  have h27_3 : ⌊(27 : ℝ) ^ (1 / ((3 : ℕ) : ℝ))⌋₊ = 3 :=
    floor_rpow_eq_of_pow_le_lt (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h27_2 : ⌊Real.sqrt ((27 : ℝ) / ((2 : ℕ) : ℝ))⌋₊ = 3 :=
    floor_sqrt_eq_of_sq_le_lt (by norm_num) (by norm_num)
  have h27_3s : ⌊Real.sqrt ((27 : ℝ) / ((3 : ℕ) : ℝ))⌋₊ = 3 :=
    floor_sqrt_eq_of_sq_le_lt (by norm_num) (by norm_num)
  have h1 : ⌊(27 : ℝ) / ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌋₊ = 6 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have h2 : ⌊(27 : ℝ) / ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)⌋₊ = 4 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have h3 : ⌊(27 : ℝ) / ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [almostPrimeCount_eq (by decide) 27, almostPrimeSum_succ (by decide), h27_3,
    primeCounting_three_eq_two, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
    Finset.sum_pair (by decide), almostPrimeSum_two, almostPrimeSum_two,
    nthPrimeOne_one, nthPrimeOne_two, h27_2, h27_3s, primeCounting_three_eq_two,
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide),
    Finset.Icc_self, Finset.sum_singleton, nthPrimeOne_one, nthPrimeOne_two,
    h1, h2, h3, primeCounting_six_eq_three, primeCounting_four_eq_two, primeCounting_three_eq_two]

/-- Counterexample: the literal unindexed $p_1 p_2$ formula evaluates to $4$ at $k = 3$, $x = 27$,
whereas $\pi_3(27) = 5$. -/
theorem literalPrintedAlmostPrimeSum3_27_eq_four : literalPrintedAlmostPrimeSum3 27 = 4 := by
  have h27_3 : ⌊(27 : ℝ) ^ (1 / (3 : ℝ))⌋₊ = 3 :=
    floor_rpow_eq_of_pow_le_lt (k := 3) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h27_2 : ⌊Real.sqrt ((27 : ℝ) / ((2 : ℕ) : ℝ))⌋₊ = 3 :=
    floor_sqrt_eq_of_sq_le_lt (by norm_num) (by norm_num)
  have h27_3s : ⌊Real.sqrt ((27 : ℝ) / ((3 : ℕ) : ℝ))⌋₊ = 3 :=
    floor_sqrt_eq_of_sq_le_lt (by norm_num) (by norm_num)
  have h27_6 : ⌊(27 : ℝ) / (((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ))⌋₊ = 4 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [literalPrintedAlmostPrimeSum3, h27_3, primeCounting_three_eq_two,
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide),
    nthPrimeOne_one, nthPrimeOne_two, h27_2, h27_3s, primeCounting_three_eq_two,
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide),
    Finset.Icc_self, Finset.sum_singleton, h27_6, primeCounting_four_eq_two]

/-- Formal discrepancy witness: the literal unindexed $p_1 p_2$ formula disagrees with $\pi_3(27)$.
-/
theorem literalPrintedAlmostPrimeSum3_27_ne :
    literalPrintedAlmostPrimeSum3 27 ≠ almostPrimeCount 3 27 := by
  rw [literalPrintedAlmostPrimeSum3_27_eq_four, almostPrimeCount_three_27_eq_five]
  decide

/-- Concrete $k = 3$ square-free evaluation: $\pi_3^*(66) = 3$ (counting $30, 42, 66$). -/
theorem sqfreeAlmostPrimeCount_three_66_eq_three : sqfreeAlmostPrimeCount 3 66 = 3 := by
  have h66_3 : ⌊(66 : ℝ) ^ (1 / (3 : ℝ))⌋₊ = 4 :=
    floor_rpow_eq_of_pow_le_lt (k := 3) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h33 : ⌊Real.sqrt ((66 : ℝ) / ((2 : ℕ) : ℝ))⌋₊ = 5 :=
    floor_sqrt_eq_of_sq_le_lt (by norm_num) (by norm_num)
  have h22 : ⌊Real.sqrt ((66 : ℝ) / ((3 : ℕ) : ℝ))⌋₊ = 4 :=
    floor_sqrt_eq_of_sq_le_lt (by norm_num) (by norm_num)
  have h6 : ⌊(66 : ℝ) / (((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))⌋₊ = 11 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have h10 : ⌊(66 : ℝ) / (((5 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))⌋₊ = 6 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [sqfreeAlmostPrimeCount_three_eq, h66_3, primeCounting_four_eq_two,
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide),
    nthPrimeOne_one, nthPrimeOne_two, h33, h22,
    primeCounting_five_eq_three, primeCounting_four_eq_two,
    show Finset.Icc (2 + 1) 2 = ∅ from Finset.Icc_eq_empty_of_lt (by decide),
    Finset.sum_empty, Nat.add_zero,
    show (Finset.Icc (1 + 1) 3 : Finset ℕ) = {2, 3} by decide,
    Finset.sum_pair (by decide), nthPrimeOne_two, nthPrimeOne_three,
    h6, h10, primeCounting_eleven_eq_five, primeCounting_six_eq_three]

/-- Counterexample: the literal unindexed square-free $p_1 p_2$ formula evaluates to $5$ at
$k = 3$, $x = 66$, whereas $\pi_3^*(66) = 3$. -/
theorem literalPrintedSqfreeAlmostPrimeSum3_66_eq_five :
    literalPrintedSqfreeAlmostPrimeSum3 66 = 5 := by
  have h66_3 : ⌊(66 : ℝ) ^ (1 / (3 : ℝ))⌋₊ = 4 :=
    floor_rpow_eq_of_pow_le_lt (k := 3) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h33 : ⌊Real.sqrt ((66 : ℝ) / ((2 : ℕ) : ℝ))⌋₊ = 5 :=
    floor_sqrt_eq_of_sq_le_lt (by norm_num) (by norm_num)
  have h22 : ⌊Real.sqrt ((66 : ℝ) / ((3 : ℕ) : ℝ))⌋₊ = 4 :=
    floor_sqrt_eq_of_sq_le_lt (by norm_num) (by norm_num)
  have h6 : ⌊(66 : ℝ) / (((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ))⌋₊ = 11 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [literalPrintedSqfreeAlmostPrimeSum3, h66_3, primeCounting_four_eq_two,
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide),
    nthPrimeOne_one, nthPrimeOne_two, h33, h22,
    primeCounting_five_eq_three, primeCounting_four_eq_two,
    show Finset.Icc (2 + 1) 2 = ∅ from Finset.Icc_eq_empty_of_lt (by decide),
    Finset.sum_empty, Nat.add_zero,
    show (Finset.Icc (1 + 1) 3 : Finset ℕ) = {2, 3} by decide,
    Finset.sum_pair (by decide), h6, primeCounting_eleven_eq_five]

/-- Formal discrepancy witness: the literal unindexed $p_1 p_2$ square-free formula disagrees
with $\pi_3^*(66)$. -/
theorem literalPrintedSqfreeAlmostPrimeSum3_66_ne :
    literalPrintedSqfreeAlmostPrimeSum3 66 ≠ sqfreeAlmostPrimeCount 3 66 := by
  rw [literalPrintedSqfreeAlmostPrimeSum3_66_eq_five, sqfreeAlmostPrimeCount_three_66_eq_three]
  decide

/-! ### Additional concrete $k = 3$ and $k = 4$ evaluations -/

/-- Witness: $\pi_3^*(30) = 1$ (the smallest sphenic number $30 = 2 \cdot 3 \cdot 5$). -/
theorem sqfreeAlmostPrimeCount_three_30_eq_one : sqfreeAlmostPrimeCount 3 30 = 1 := by
  have h30_3 : ⌊(30 : ℝ) ^ (1 / (3 : ℝ))⌋₊ = 3 :=
    floor_rpow_eq_of_pow_le_lt (k := 3) (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h15 : ⌊Real.sqrt ((30 : ℝ) / ((2 : ℕ) : ℝ))⌋₊ = 3 :=
    floor_sqrt_eq_of_sq_le_lt (by norm_num) (by norm_num)
  have h10 : ⌊Real.sqrt ((30 : ℝ) / ((3 : ℕ) : ℝ))⌋₊ = 3 :=
    floor_sqrt_eq_of_sq_le_lt (by norm_num) (by norm_num)
  have h30_6 : ⌊(30 : ℝ) / (((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))⌋₊ = 5 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [sqfreeAlmostPrimeCount_three_eq, h30_3, primeCounting_three_eq_two,
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide),
    nthPrimeOne_one, nthPrimeOne_two, h15, h10, primeCounting_three_eq_two,
    show Finset.Icc (2 + 1) 2 = ∅ from Finset.Icc_eq_empty_of_lt (by decide),
    Finset.sum_empty, Nat.add_zero, Finset.Icc_self, Finset.sum_singleton,
    nthPrimeOne_two, h30_6, primeCounting_five_eq_three]

/-- Witness: $\pi_4(24) = 2$ (counting $16 = 2^4$ and $24 = 2^3 \cdot 3$). -/
theorem almostPrimeCount_four_24_eq_two : almostPrimeCount 4 24 = 2 := by
  have h24_4 : ⌊(24 : ℝ) ^ (1 / ((4 : ℕ) : ℝ))⌋₊ = 2 :=
    floor_rpow_eq_of_pow_le_lt (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h12_3 : ⌊((24 : ℝ) / ((2 : ℕ) : ℝ)) ^ (1 / ((3 : ℕ) : ℝ))⌋₊ = 2 :=
    floor_rpow_eq_of_pow_le_lt (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h6_2 : ⌊Real.sqrt (((24 : ℝ) / ((2 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ))⌋₊ = 2 :=
    floor_sqrt_eq_of_sq_le_lt (by norm_num) (by norm_num)
  have h3 : ⌊((24 : ℝ) / ((2 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [almostPrimeCount_eq (by decide) 24, almostPrimeSum_succ (by decide),
    h24_4, primeCounting_two_eq_one, Finset.Icc_self, Finset.sum_singleton, nthPrimeOne_one,
    almostPrimeSum_succ (by decide), h12_3, primeCounting_two_eq_one,
    Finset.Icc_self, Finset.sum_singleton, nthPrimeOne_one, almostPrimeSum_two,
    h6_2, primeCounting_two_eq_one, Finset.Icc_self, Finset.sum_singleton,
    nthPrimeOne_one, h3, primeCounting_three_eq_two]

/-- Witness: $\pi_4^*(210) = 1$ (the smallest square-free $4$-almost prime
$210 = 2 \cdot 3 \cdot 5 \cdot 7$). -/
theorem sqfreeAlmostPrimeCount_four_210_eq_one : sqfreeAlmostPrimeCount 4 210 = 1 := by
  have h210_4 : ⌊(210 : ℝ) ^ (1 / ((4 : ℕ) : ℝ))⌋₊ = 3 :=
    floor_rpow_eq_of_pow_le_lt (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h105_3 : ⌊((210 : ℝ) / ((2 : ℕ) : ℝ)) ^ (1 / ((3 : ℕ) : ℝ))⌋₊ = 4 :=
    floor_rpow_eq_of_pow_le_lt (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h70_3 : ⌊((210 : ℝ) / ((3 : ℕ) : ℝ)) ^ (1 / ((3 : ℕ) : ℝ))⌋₊ = 4 :=
    floor_rpow_eq_of_pow_le_lt (by norm_num) (by decide) (by norm_num) (by norm_num)
  have h35_2 : ⌊Real.sqrt (((210 : ℝ) / ((2 : ℕ) : ℝ)) / ((3 : ℕ) : ℝ))⌋₊ = 5 :=
    floor_sqrt_eq_of_sq_le_lt (by norm_num) (by norm_num)
  have h7 : ⌊((210 : ℝ) / ((2 : ℕ) : ℝ)) / ((3 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)⌋₊ = 7 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [sqfreeAlmostPrimeCount_eq (by decide) 210, sqfreeAlmostPrimeSum_succ (by decide),
    h210_4, primeCounting_three_eq_two,
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide),
    nthPrimeOne_one, nthPrimeOne_two,
    sqfreeAlmostPrimeSum_succ (by decide), sqfreeAlmostPrimeSum_succ (by decide),
    h105_3, h70_3, primeCounting_four_eq_two,
    show Finset.Icc (2 + 1) 2 = ∅ from Finset.Icc_eq_empty_of_lt (by decide),
    Finset.sum_empty, Nat.add_zero, Finset.Icc_self, Finset.sum_singleton,
    nthPrimeOne_two, sqfreeAlmostPrimeSum_two, h35_2, primeCounting_five_eq_three,
    Finset.Icc_self, Finset.sum_singleton, nthPrimeOne_three, h7, primeCounting_seven_eq_four]

end Papers.arxiv_2310_14989
