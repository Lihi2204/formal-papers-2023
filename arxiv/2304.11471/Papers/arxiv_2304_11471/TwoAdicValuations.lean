module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, Thomas W. Müller,
   "The congruence properties of Romik's sequence of Taylor coefficients of Jacobi's theta
   function $\theta_3$", arXiv:2304.11471, https://arxiv.org/abs/2304.11471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2304_11471.PartitionsAndMatrices

/-!
# $2$-Adic Valuations of Even-Partition Factorial Quotients and Set-Partition Enumeration

This module formalizes the $2$-adic valuation formulas, interval-maximum bounds, partition-tuple
reductions, and set-partition enumeration formula from Section 8 of Krattenthaler and Müller
(`arXiv:2304.11471`) under standard Lean axioms.

## Main declarations

* `two_factorial_pow_mul_four_factorial_pow_dvd`, `padicValNat_two_mul_factorial_div_c2`: exact
  integrality and $2$-adic carry formula for $(2n)! / (2!^{n - 2c_2} (n - 2c_2)! \, 4!^{c_2} c_2!)$.
* `padicValNat_two_mul_factorial_div_c2_one`,
  `padicValNat_two_mul_factorial_div_c2_one_eq_sub_mod`,
  `padicValNat_two_mul_factorial_div_c2_two`,
  `padicValNat_two_mul_factorial_div_c2_two_eq_sub_mod`: closed-form specializations at $c_2 = 1$
  and $c_2 = 2$.
* `max_padicValNat_le_add_c2`, `two_four_six_factorial_pow_dvd`, `max_padicValNat_le_add_c2_three`:
  interval-maximum bounds for $2$-adic valuations when $c$ is supported on $\{1, 2\}$ ($c_2 \ge 3$)
  or $\{1, 2, 3\}$ ($c_3 = 1$).
* `max_padicValNat_le_evenPartition_quotient`, `pow_max_padicValNat_dvd_evenPartition_quotient`:
  general interval-maximum $2$-adic valuation bound and power-of-$2$ divisibility over
  $\mathcal{P}_{n, k}$ away from the three boundary tuples.
* `partitionsWithBlockCounts`, `card_partitionsWithBlockCounts_of_sum`,
  `card_partitionsWithBlockCounts`: finite set of partitions of $\{1, \dots, N\}$ with prescribed
  block-size multiplicities and its exact factorial-quotient cardinality.

## Source correspondence

* `main.tex` (`arXiv:2304.11471`, Section 8 `\label{sec:6}`):
  * Lemma `\ref{lem:6}`, `\eqref{eq:c_2}`: `two_factorial_pow_mul_four_factorial_pow_dvd`,
    `padicValNat_two_mul_factorial_div_c2`.
  * Corollary `\ref{lem:7}`: `padicValNat_two_mul_factorial_div_c2_one`,
    `padicValNat_two_mul_factorial_div_c2_one_eq_sub_mod`.
  * Corollary `\ref{lem:8}`: `padicValNat_two_mul_factorial_div_c2_two`,
    `padicValNat_two_mul_factorial_div_c2_two_eq_sub_mod`.
  * Lemma `\ref{lem:9}`, `\eqref{eq:max2}`: `max_padicValNat_le_add_c2`.
  * Lemma `\ref{lem:10}`, `\eqref{eq:max3}`: `two_four_six_factorial_pow_dvd`,
    `max_padicValNat_le_add_c2_three`.
  * Lemma `\ref{lem:11}`, `\eqref{eq:max4}`: `max_padicValNat_le_evenPartition_quotient`,
    `pow_max_padicValNat_dvd_evenPartition_quotient`.
  * Lemma `\ref{lem:3}` (Andrews Theorem 13.2): `partitionsWithBlockCounts`,
    `card_partitionsWithBlockCounts_of_sum`, `card_partitionsWithBlockCounts`.

## Formalization Notes

None.
-/

public section

open scoped Finset Nat

namespace Papers.arxiv_2304_11471

section TwoAdicHelpers

private lemma padicValNat_two_eq_factorization (n : ℕ) :
    padicValNat 2 n = n.factorization 2 := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]

private lemma padicValNat_two_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b := by
  rw [padicValNat_two_eq_factorization, padicValNat_two_eq_factorization,
    padicValNat_two_eq_factorization, Nat.factorization_mul ha hb, Finsupp.add_apply]

private lemma padicValNat_two_pow (k a : ℕ) :
    padicValNat 2 (a ^ k) = k * padicValNat 2 a := by
  simp [padicValNat_two_eq_factorization, Nat.factorization_pow]

private lemma padicValNat_two_prime_pow (k : ℕ) : padicValNat 2 (2 ^ k) = k := by
  rw [padicValNat_two_pow, padicValNat_two_eq_factorization,
    Nat.Prime.factorization_self Nat.prime_two, mul_one]

private lemma pow_padicValNat_two_dvd (n : ℕ) : 2 ^ padicValNat 2 n ∣ n := by
  rw [padicValNat_two_eq_factorization]
  exact Nat.ordProj_dvd n 2

private lemma le_padicValNat_two_of_pow_dvd {k n : ℕ} (hn : n ≠ 0) (hdvd : 2 ^ k ∣ n) :
    k ≤ padicValNat 2 n := by
  rw [padicValNat_two_eq_factorization]
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hdvd

private lemma padicValNat_two_factorial (N : ℕ) :
    padicValNat 2 (N !) = N - (Nat.digits 2 N).sum := by
  have h := legendre_formula Nat.prime_two N
  omega

private lemma padicValNat_two_prod {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 2 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [padicValNat_two_eq_factorization]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat_two_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma digits_two_sum_two_mul (m : ℕ) :
    (Nat.digits 2 (2 * m)).sum = (Nat.digits 2 m).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * m),
      Nat.mul_mod_right, Nat.mul_div_right m (by omega : 0 < 2), List.sum_cons, zero_add]

private lemma digits_two_sum_two_mul_add_one (m : ℕ) :
    (Nat.digits 2 (2 * m + 1)).sum = (Nat.digits 2 m).sum + 1 := by
  rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * m + 1),
    show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega, List.sum_cons]
  omega

private lemma digits_two_sum_pow_mul_add :
    ∀ {k : ℕ} (a : ℕ) {r : ℕ}, r < 2 ^ k →
      (Nat.digits 2 (2 ^ k * a + r)).sum = (Nat.digits 2 a).sum + (Nat.digits 2 r).sum
  | 0, a, r, hr => by obtain rfl : r = 0 := (by omega); simp
  | k + 1, a, r, hr => by
    have hr_lt : r / 2 < 2 ^ k := by rw [pow_succ'] at hr; omega
    have hsplit : 2 ^ (k + 1) * a + r = 2 * (2 ^ k * a + r / 2) + r % 2 := by
      have h1 : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by ring
      rw [h1]; omega
    rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with h0 | h1
    · rw [hsplit, h0, add_zero, digits_two_sum_two_mul, digits_two_sum_pow_mul_add a hr_lt]
      conv_rhs => rw [show r = 2 * (r / 2) by omega, digits_two_sum_two_mul]
    · rw [hsplit, h1, digits_two_sum_two_mul_add_one, digits_two_sum_pow_mul_add a hr_lt]
      conv_rhs => rw [show r = 2 * (r / 2) + 1 by omega, digits_two_sum_two_mul_add_one]
      omega

private lemma padicValNat_two_eq_digits_sum_sub {m : ℕ} (hm : 1 ≤ m) :
    padicValNat 2 m = (Nat.digits 2 (m - 1)).sum + 1 - (Nat.digits 2 m).sum := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
  have hfac : padicValNat 2 ((k + 1)!) = padicValNat 2 (k + 1) + padicValNat 2 (k !) := by
    rw [Nat.factorial_succ, padicValNat_two_mul (by omega) (Nat.factorial_ne_zero k)]
  rw [padicValNat_two_factorial, padicValNat_two_factorial] at hfac
  have hs1 := Nat.digits_sum_le Nat.prime_two (k + 1)
  have hs2 := Nat.digits_sum_le Nat.prime_two k
  rw [Nat.add_sub_cancel]; omega

private lemma padicCarries_two_sub_pow {k n : ℕ} (hn : 2 ^ k ≤ n) :
    Nat.padicCarries 2 (n - 2 ^ k) (2 ^ k) = padicValNat 2 (n - n % 2 ^ k) - k := by
  let m := n / 2 ^ k
  let r := n % 2 ^ k
  have hr : r < 2 ^ k := Nat.mod_lt n (pow_pos (by omega : 0 < 2) k)
  have hm_eq : 2 ^ k * m + r = n := Nat.div_add_mod n (2 ^ k)
  have hm1 : 1 ≤ m := Nat.div_pos hn (pow_pos (by omega : 0 < 2) k)
  have hsub_eq : n - 2 ^ k = 2 ^ k * (m - 1) + r := by
    have : 2 ^ k * m = 2 ^ k * (m - 1) + 2 ^ k := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, mul_add, mul_one]
    omega
  have hpow_sum : (Nat.digits 2 (2 ^ k)).sum = 1 := by
    simpa using digits_two_sum_pow_mul_add (k := k) 1 (r := 0) (pow_pos (by omega : 0 < 2) k)
  have hcar := mul_carries_eq_digits_sum Nat.prime_two (n - 2 ^ k) (2 ^ k)
  rw [show 2 - 1 = 1 by rfl, one_mul, Nat.sub_add_cancel hn, hsub_eq,
    digits_two_sum_pow_mul_add (m - 1) hr, ← hm_eq, digits_two_sum_pow_mul_add m hr,
    hpow_sum] at hcar
  have hv_sub : n - n % 2 ^ k = 2 ^ k * m := by change n - r = 2 ^ k * m; omega
  have hv_mul : padicValNat 2 (2 ^ k * m) = k + padicValNat 2 m := by
    rw [padicValNat_two_mul (pow_ne_zero k (by omega)) (by omega), padicValNat_two_prime_pow]
  rw [hv_sub, hv_mul, Nat.add_sub_cancel_left, padicValNat_two_eq_digits_sum_sub hm1, hsub_eq, hcar]
  omega

private lemma digits_two_sum_mul_le (a b : ℕ) :
    (Nat.digits 2 (a * b)).sum ≤ a * (Nat.digits 2 b).sum := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc
      (Nat.digits 2 ((a + 1) * b)).sum = (Nat.digits 2 (a * b + b)).sum := by
        rw [add_mul, one_mul]
      _ ≤ (Nat.digits 2 (a * b)).sum + (Nat.digits 2 b).sum :=
        Nat.digits_sum_add_le Nat.prime_two (a * b) b
      _ ≤ a * (Nat.digits 2 b).sum + (Nat.digits 2 b).sum := Nat.add_le_add_right ih _
      _ = (a + 1) * (Nat.digits 2 b).sum := by ring

private lemma digits_two_sum_finset_sum_le {s : Finset ℕ} (f : ℕ → ℕ) :
    (Nat.digits 2 (∑ i ∈ s, f i)).sum ≤ ∑ i ∈ s, (Nat.digits 2 (f i)).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Nat.digits_sum_add_le Nat.prime_two _ _).trans (Nat.add_le_add_left ih _)

end TwoAdicHelpers

section FactorialRatios

private def partitionG (n : ℕ) (c : ℕ → ℕ) : ℤ :=
  (n : ℤ) - (Nat.digits 2 n).sum +
    ∑ i ∈ Finset.Icc 1 n, ((c i : ℤ) * (((Nat.digits 2 i).sum : ℤ) - 2) + (Nat.digits 2 (c i)).sum)

private lemma partitionG_eq_valuation {n : ℕ} {c : ℕ → ℕ}
    (hN : ∑ i ∈ Finset.Icc 1 n, i * c i = n) :
    ((n - ∑ i ∈ Finset.Icc 1 n, c i : ℕ) : ℤ) +
      (padicValNat 2 ((2 * n)! / ∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!)) : ℤ) =
      partitionG n c := by
  have hk_le : ∑ i ∈ Finset.Icc 1 n, c i ≤ n := by
    conv_rhs => rw [← hN]
    exact Finset.sum_le_sum fun i hi ↦ Nat.le_mul_of_pos_left (c i) (Finset.mem_Icc.mp hi).1
  set D := ∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!)
  have hdvd : D ∣ (2 * n)! := evenPartitionProdFactorial_dvd hN
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦
    mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.factorial_pos _)
  have hq_pos : 0 < (2 * n)! / D := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdvd) hD_pos
  have hv_tot : padicValNat 2 ((2 * n)! / D) + padicValNat 2 D = 2 * n - (Nat.digits 2 n).sum := by
    rw [← padicValNat_two_mul hq_pos.ne' hD_pos.ne', Nat.div_mul_cancel hdvd,
      padicValNat_two_factorial, digits_two_sum_two_mul]
  have hvD : (padicValNat 2 D : ℤ) =
      2 * (n : ℤ) + (∑ i ∈ Finset.Icc 1 n, (c i : ℤ)) - ∑ i ∈ Finset.Icc 1 n,
        ((c i : ℤ) * (Nat.digits 2 i).sum + (Nat.digits 2 (c i)).sum) := by
    rw [padicValNat_two_prod (fun i _ ↦ mul_ne_zero
      (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)), Nat.cast_sum]
    have hterms : ∑ i ∈ Finset.Icc 1 n, (padicValNat 2 ((2 * i)! ^ c i * (c i)!) : ℤ) =
        ∑ i ∈ Finset.Icc 1 n,
          ((c i : ℤ) * (2 * (i : ℤ) - (Nat.digits 2 i).sum) +
            ((c i : ℤ) - (Nat.digits 2 (c i)).sum)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [padicValNat_two_mul (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
        padicValNat_two_pow, padicValNat_two_factorial, digits_two_sum_two_mul,
        padicValNat_two_factorial]
      have hsi := Nat.digits_sum_le Nat.prime_two i
      have hsc := Nat.digits_sum_le Nat.prime_two (c i)
      zify [show (Nat.digits 2 i).sum ≤ 2 * i by omega, hsc]
    have hN_cast : ∑ i ∈ Finset.Icc 1 n, 2 * (i : ℤ) * (c i : ℤ) = 2 * (n : ℤ) := by
      have h1 := congrArg (Nat.cast (R := ℤ)) hN
      push_cast at h1
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hterms, ← hN_cast]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hs_n : (Nat.digits 2 n).sum ≤ 2 * n :=
    (Nat.digits_sum_le Nat.prime_two n).trans (by omega)
  have hv_cast : (padicValNat 2 ((2 * n)! / D) : ℤ) + (padicValNat 2 D : ℤ) =
      2 * (n : ℤ) - (Nat.digits 2 n).sum := by
    have h := congrArg (Nat.cast (R := ℤ)) hv_tot
    rwa [Nat.cast_add, Nat.cast_sub hs_n, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [Nat.cast_sub hk_le, Nat.cast_sum, partitionG]
  have hsum_eq : ∑ i ∈ Finset.Icc 1 n,
      ((c i : ℤ) * (((Nat.digits 2 i).sum : ℤ) - 2) + (Nat.digits 2 (c i)).sum) =
      (∑ i ∈ Finset.Icc 1 n, ((c i : ℤ) * (Nat.digits 2 i).sum + (Nat.digits 2 (c i)).sum)) -
        2 * ∑ i ∈ Finset.Icc 1 n, (c i : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_eq]
  linarith

private lemma prod_le_two_eq {n a b : ℕ} (hn : 2 ≤ n) {c : ℕ → ℕ}
    (hc1 : c 1 = a) (hc2 : c 2 = b) (hc3 : ∀ i ∈ Finset.Icc 1 n, 3 ≤ i → c i = 0) :
    (∑ i ∈ Finset.Icc 1 n, i * c i = a + 2 * b) ∧ (∑ i ∈ Finset.Icc 1 n, c i = a + b) ∧
      ∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!) = 2 ! ^ a * a ! * (4 ! ^ b * b !) := by
  have h12 : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 n := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hi ⊢; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_subset h12 (fun i hi_icc hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have := (Finset.mem_Icc.mp hi_icc).1
      simp [hc3 i hi_icc (by omega)]), Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), hc1, hc2, one_mul]
  · rw [← Finset.sum_subset h12 (fun i hi_icc hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have := (Finset.mem_Icc.mp hi_icc).1
      exact hc3 i hi_icc (by omega)), Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), hc1, hc2]
  · rw [← Finset.prod_subset h12 (fun i hi_icc hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have := (Finset.mem_Icc.mp hi_icc).1
      simp [hc3 i hi_icc (by omega)]), Finset.prod_pair (by omega : (1 : ℕ) ≠ 2), hc1, hc2]

private lemma prod_three_one_eq {n a b : ℕ} (hn : 3 ≤ n) {c : ℕ → ℕ}
    (hc1 : c 1 = a) (hc2 : c 2 = b) (hc3 : c 3 = 1)
    (hc4 : ∀ i ∈ Finset.Icc 1 n, 4 ≤ i → c i = 0) :
    (∑ i ∈ Finset.Icc 1 n, i * c i = a + 2 * b + 3) ∧ (∑ i ∈ Finset.Icc 1 n, c i = a + b + 1) ∧
      ∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!) =
        2 ! ^ a * a ! * (4 ! ^ b * b !) * 6 ! := by
  have h123 : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 n := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hi ⊢; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.sum_subset h123 (fun i hi_icc hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have := (Finset.mem_Icc.mp hi_icc).1
      simp [hc4 i hi_icc (by omega)]),
      Finset.sum_insert (by simp), Finset.sum_pair (by omega : (2 : ℕ) ≠ 3), hc1, hc2, hc3]
    omega
  · rw [← Finset.sum_subset h123 (fun i hi_icc hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have := (Finset.mem_Icc.mp hi_icc).1
      exact hc4 i hi_icc (by omega)),
      Finset.sum_insert (by simp), Finset.sum_pair (by omega : (2 : ℕ) ≠ 3), hc1, hc2, hc3]
    omega
  · rw [← Finset.prod_subset h123 (fun i hi_icc hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have := (Finset.mem_Icc.mp hi_icc).1
      simp [hc4 i hi_icc (by omega)]),
      Finset.prod_insert (by simp), Finset.prod_pair (by omega : (2 : ℕ) ≠ 3), hc1, hc2, hc3]
    simp [mul_assoc]

/-- For $2 c_2 \le n$, the product $2!^{n - 2c_2} (n - 2c_2)! \, 4!^{c_2} c_2!$ divides
$(2n)!$. -/
theorem two_factorial_pow_mul_four_factorial_pow_dvd {n c₂ : ℕ} (h : 2 * c₂ ≤ n) :
    2 ! ^ (n - 2 * c₂) * (n - 2 * c₂)! * (4 ! ^ c₂ * c₂ !) ∣ (2 * n)! := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : c₂ = 0 := by omega
    rcases n with _ | _ | n
    · norm_num
    · norm_num
    · omega
  · obtain ⟨hsum, _, hprod⟩ := prod_le_two_eq hn2
      (c := fun i ↦ if i = 1 then n - 2 * c₂ else if i = 2 then c₂ else 0)
      (a := n - 2 * c₂) (b := c₂) (by simp) (by simp)
      (fun i _ hi ↦ by simp [show i ≠ 1 by omega, show i ≠ 2 by omega])
    exact hprod ▸ evenPartitionProdFactorial_dvd (by omega)

/-- For $2 c_2 \le n$, the $2$-adic valuation of
$(2n)! / (2!^{n - 2c_2} (n - 2c_2)! \, 4!^{c_2} c_2!)$ equals the number of base-$2$ carries when
adding $n - 2c_2$ and $2c_2$. -/
theorem padicValNat_two_mul_factorial_div_c2 {n c₂ : ℕ} (h : 2 * c₂ ≤ n) :
    padicValNat 2 ((2 * n)! / (2 ! ^ (n - 2 * c₂) * (n - 2 * c₂)! * (4 ! ^ c₂ * c₂ !))) =
      Nat.padicCarries 2 (n - 2 * c₂) (2 * c₂) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : c₂ = 0 := by omega
    rcases n with _ | _ | n
    · simp [padicValNat_two_eq_factorization]
    · simp [padicValNat_two_eq_factorization]
    · omega
  · let c : ℕ → ℕ := fun i ↦ if i = 1 then n - 2 * c₂ else if i = 2 then c₂ else 0
    obtain ⟨hN, hK, hP⟩ := prod_le_two_eq hn2 (c := c) (a := n - 2 * c₂) (b := c₂)
      (by simp [c]) (by simp [c]) (fun i _ hi ↦ by simp [c, show i ≠ 1 by omega,
        show i ≠ 2 by omega])
    have hval := partitionG_eq_valuation (n := n) (c := c) (by omega)
    have h12 : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 n := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hi ⊢; omega
    have hG : partitionG n c =
        (c₂ : ℤ) + (Nat.digits 2 (n - 2 * c₂)).sum + (Nat.digits 2 c₂).sum -
          (Nat.digits 2 n).sum := by
      rw [partitionG, ← Finset.sum_subset h12 (fun i hi_icc hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [c, hi.1, hi.2]), Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
      have hs1 : (Nat.digits 2 1).sum = 1 := by decide
      have hs2 : (Nat.digits 2 2).sum = 1 := by decide
      simp only [c, ↓reduceIte, show ¬ (2 : ℕ) = 1 by omega, hs1, hs2]
      push_cast [Nat.cast_sub h]
      ring
    have hcar := Nat.digits_sum_add_add_mul_padicCarries Nat.prime_two (n - 2 * c₂) (2 * c₂)
    rw [Nat.sub_add_cancel h, show 2 - 1 = 1 by rfl, one_mul, digits_two_sum_two_mul] at hcar
    rw [hK, hP, show n - (n - 2 * c₂ + c₂) = c₂ by omega, hG] at hval
    have hcar_z : (Nat.digits 2 n).sum + (Nat.padicCarries 2 (n - 2 * c₂) (2 * c₂) : ℤ) =
        (Nat.digits 2 (n - 2 * c₂)).sum + (Nat.digits 2 c₂).sum := by exact_mod_cast hcar
    omega

/-- Modulo-$2$ form of the $c_2 = 1$ valuation formula: for $2 \le n$,
$v_2((2n)! / (2!^{n - 2} (n - 2)! \, 4!)) = v_2(n - (n \bmod 2)) - 1$. -/
theorem padicValNat_two_mul_factorial_div_c2_one_eq_sub_mod {n : ℕ} (hn : 2 ≤ n) :
    padicValNat 2 ((2 * n)! / (2 ! ^ (n - 2) * (n - 2)! * 4 !)) =
      padicValNat 2 (n - n % 2) - 1 := by
  have h := padicValNat_two_mul_factorial_div_c2 (n := n) (c₂ := 1) (by omega)
  simpa using h.trans (padicCarries_two_sub_pow (k := 1) (by omega))

/-- For $2 \le n$, $v_2((2n)! / (2!^{n - 2} (n - 2)! \, 4!))$ equals $v_2(n) - 1$ when $n$ is
even and $v_2(n - 1) - 1$ when $n$ is odd. -/
theorem padicValNat_two_mul_factorial_div_c2_one {n : ℕ} (hn : 2 ≤ n) :
    padicValNat 2 ((2 * n)! / (2 ! ^ (n - 2) * (n - 2)! * 4 !)) =
      if Even n then padicValNat 2 n - 1 else padicValNat 2 (n - 1) - 1 := by
  rw [padicValNat_two_mul_factorial_div_c2_one_eq_sub_mod hn]
  split_ifs with heven
  · rw [Nat.even_iff.mp heven, Nat.sub_zero]
  · rw [show n % 2 = 1 by rw [Nat.even_iff] at heven; omega]

/-- Modulo-$4$ form of the $c_2 = 2$ valuation formula: for $4 \le n$,
$v_2((2n)! / (2!^{n - 4} (n - 4)! \, 4!^2 \, 2!)) = v_2(n - (n \bmod 4)) - 2$. -/
theorem padicValNat_two_mul_factorial_div_c2_two_eq_sub_mod {n : ℕ} (hn : 4 ≤ n) :
    padicValNat 2 ((2 * n)! / (2 ! ^ (n - 4) * (n - 4)! * (4 ! ^ 2 * 2 !))) =
      padicValNat 2 (n - n % 4) - 2 := by
  have h := padicValNat_two_mul_factorial_div_c2 (n := n) (c₂ := 2) (by omega)
  simpa using h.trans (padicCarries_two_sub_pow (k := 2) (by omega))

/-- For $4 \le n$, $v_2((2n)! / (2!^{n - 4} (n - 4)! \, 4!^2 \, 2!))$ equals $v_2(n - r) - 2$
where $r \in \{0, 1, 2, 3\}$ is the remainder of $n$ modulo $4$. -/
theorem padicValNat_two_mul_factorial_div_c2_two {n : ℕ} (hn : 4 ≤ n) :
    padicValNat 2 ((2 * n)! / (2 ! ^ (n - 4) * (n - 4)! * (4 ! ^ 2 * 2 !))) =
      if n % 4 = 0 then padicValNat 2 n - 2
      else if n % 4 = 1 then padicValNat 2 (n - 1) - 2
      else if n % 4 = 2 then padicValNat 2 (n - 2) - 2
      else padicValNat 2 (n - 3) - 2 := by
  rw [padicValNat_two_mul_factorial_div_c2_two_eq_sub_mod hn]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
  · simp [h0]
  · simp [h1]
  · simp [h2]
  · simp [h3]

private lemma sup_padicValNat_le_log_add_carries {n m : ℕ} (hm : m ≤ n) :
    (Finset.Ioc (n - m) n).sup (padicValNat 2) ≤
      Nat.log 2 m + Nat.padicCarries 2 (n - m) m := by
  refine Finset.sup_le fun i hi ↦ ?_
  rw [Finset.mem_Ioc] at hi
  set α := padicValNat 2 i
  rcases le_or_gt α (Nat.log 2 m) with hle | hgt
  · omega
  · obtain ⟨q, hq⟩ : 2 ^ α ∣ i := pow_padicValNat_two_dvd i
    have hab : m + (n - m) = q * 2 ^ α + (n - i) := by
      have : i = q * 2 ^ α := by linarith
      omega
    have hcar := Nat.sub_le_padicCarries_of_zero_block (by omega : 1 < 2) hgt hab (by omega)
      (Nat.lt_pow_succ_log_self (by omega : 1 < 2) m)
    rw [Nat.padicCarries_comm] at hcar
    omega

private lemma two_mul_lt_pow_two {c₂ : ℕ} (hc₂ : 3 ≤ c₂) : 2 * c₂ < 2 ^ c₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc₂
  induction d with
  | zero => norm_num
  | succ d ih => rw [show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ]; omega

private lemma two_mul_add_three_lt_pow_two (c₂ : ℕ) : 2 * c₂ + 3 < 2 ^ (c₂ + 2) := by
  induction c₂ with
  | zero => norm_num
  | succ c₂ ih => rw [show c₂ + 1 + 2 = (c₂ + 2) + 1 by omega, pow_succ]; omega

/-- For $3 \le c_2$ and $2 c_2 \le n$,
$1 + \max_{n - 2c_2 < i \le n} v_2(i) \le c_2 +
v_2((2n)! / (2!^{n - 2c_2} (n - 2c_2)! \, 4!^{c_2} c_2!))$. -/
theorem max_padicValNat_le_add_c2 {n c₂ : ℕ} (hc₂ : 3 ≤ c₂) (hn : 2 * c₂ ≤ n) :
    1 + (Finset.Ioc (n - 2 * c₂) n).sup (padicValNat 2) ≤
      c₂ + padicValNat 2 ((2 * n)! / (2 ! ^ (n - 2 * c₂) * (n - 2 * c₂)! * (4 ! ^ c₂ * c₂ !))) := by
  rw [padicValNat_two_mul_factorial_div_c2 hn]
  have hsup := sup_padicValNat_le_log_add_carries hn
  have hlog : Nat.log 2 (2 * c₂) < c₂ :=
    (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) (by omega : 2 * c₂ ≠ 0)).mpr (two_mul_lt_pow_two hc₂)
  omega

/-- For $2 c_2 + 3 \le n$, the product
$2!^{n - 2c_2 - 3} (n - 2c_2 - 3)! \, (4!^{c_2} c_2!) \, 6!$ divides $(2n)!$. -/
theorem two_four_six_factorial_pow_dvd {n c₂ : ℕ} (hn : 2 * c₂ + 3 ≤ n) :
    2 ! ^ (n - 2 * c₂ - 3) * (n - 2 * c₂ - 3)! * (4 ! ^ c₂ * c₂ !) * 6 ! ∣ (2 * n)! := by
  obtain ⟨hsum, _, hprod⟩ := prod_three_one_eq (n := n) (by omega)
    (c := fun i ↦ if i = 1 then n - 2 * c₂ - 3 else if i = 2 then c₂ else if i = 3 then 1 else 0)
    (a := n - 2 * c₂ - 3) (b := c₂) (by simp) (by simp) (by simp)
    (fun i _ hi ↦ by simp [show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega])
  exact hprod ▸ evenPartitionProdFactorial_dvd (by omega)

/-- For $2 c_2 + 3 \le n$,
$1 + \max_{n - 2c_2 - 3 < i \le n} v_2(i) \le c_2 + 2 +
v_2((2n)! / (2!^{n - 2c_2 - 3} (n - 2c_2 - 3)! \, 4!^{c_2} c_2! \, 6!))$. -/
theorem max_padicValNat_le_add_c2_three {n c₂ : ℕ} (hn : 2 * c₂ + 3 ≤ n) :
    1 + (Finset.Ioc (n - 2 * c₂ - 3) n).sup (padicValNat 2) ≤
      c₂ + 2 + padicValNat 2
        ((2 * n)! / (2 ! ^ (n - 2 * c₂ - 3) * (n - 2 * c₂ - 3)! * (4 ! ^ c₂ * c₂ !) * 6 !)) := by
  set m := 2 * c₂ + 3
  have hm_sub : n - 2 * c₂ - 3 = n - m := by omega
  let c : ℕ → ℕ := fun i ↦ if i = 1 then n - m else if i = 2 then c₂ else if i = 3 then 1 else 0
  obtain ⟨hN, hK, hP⟩ := prod_three_one_eq (n := n) (by omega) (c := c) (a := n - m) (b := c₂)
    (by simp [c]) (by simp [c]) (by simp [c])
    (fun i _ hi ↦ by simp [c, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega])
  have hval := partitionG_eq_valuation (n := n) (c := c) (by omega)
  have h123 : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 n := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hi ⊢; omega
  have hG : partitionG n c =
      (c₂ : ℤ) + 4 + (Nat.digits 2 (n - m)).sum + (Nat.digits 2 c₂).sum -
        (Nat.digits 2 n).sum := by
    rw [partitionG, ← Finset.sum_subset h123 (fun i hi_icc hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [c, hi.1, hi.2.1, hi.2.2]),
      Finset.sum_insert (by simp), Finset.sum_pair (by omega : (2 : ℕ) ≠ 3)]
    have hs1 : (Nat.digits 2 1).sum = 1 := by decide
    have hs2 : (Nat.digits 2 2).sum = 1 := by decide
    have hs3 : (Nat.digits 2 3).sum = 2 := by decide
    simp only [c, ↓reduceIte, show ¬ (2 : ℕ) = 1 by omega, show ¬ (3 : ℕ) = 1 by omega,
      show ¬ (3 : ℕ) = 2 by omega, hs1, hs2, hs3]
    have hm_le : m ≤ n := hn
    push_cast [Nat.cast_sub hm_le]
    dsimp only [m]
    push_cast
    ring
  have hcar := Nat.digits_sum_add_add_mul_padicCarries Nat.prime_two (n - m) m
  rw [Nat.sub_add_cancel hn, show 2 - 1 = 1 by rfl, one_mul] at hcar
  have hsub_add : (Nat.digits 2 m).sum ≤ (Nat.digits 2 c₂).sum + 2 := by
    have h1 := Nat.digits_sum_add_le Nat.prime_two (2 * c₂) 3
    have h3 : (Nat.digits 2 3).sum = 2 := by decide
    rwa [digits_two_sum_two_mul, h3] at h1
  have hsup := sup_padicValNat_le_log_add_carries (m := m) hn
  have hlog : Nat.log 2 m < c₂ + 2 :=
    (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) (by omega : m ≠ 0)).mpr
      (two_mul_add_three_lt_pow_two c₂)
  rw [hK, hP, show n - (n - m + c₂ + 1) = c₂ + 2 by omega, hG] at hval
  rw [hm_sub]
  have hcar_z : (Nat.digits 2 n).sum + (Nat.padicCarries 2 (n - m) m : ℤ) =
      (Nat.digits 2 (n - m)).sum + (Nat.digits 2 m).sum := by exact_mod_cast hcar
  have hsub_z : ((Nat.digits 2 m).sum : ℤ) ≤ (Nat.digits 2 c₂).sum + 2 := by exact_mod_cast hsub_add
  omega

end FactorialRatios

section EvenPartitionReduction

private lemma sum_Icc_split_three {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 4 ≤ n)
    (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 n, f i = f 1 + f 2 + f 3 + ∑ i ∈ Finset.Icc 4 n, f i := by
  have hunion : Finset.Icc 1 n = ({1, 2, 3} : Finset ℕ) ∪ Finset.Icc 4 n := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 n) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hi1 hi2
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_insert (by simp),
    Finset.sum_pair (by omega : (2 : ℕ) ≠ 3)]
  simp only [add_assoc]

private lemma partitionG_reduce_ge_four {n : ℕ} (hn : 4 ≤ n) {c : ℕ → ℕ}
    (hN : ∑ i ∈ Finset.Icc 1 n, i * c i = n) :
    ∃ A B : ℕ,
      c 1 + 2 * A + 3 * B = n ∧
        partitionG n (fun i ↦ if i = 1 then c 1 else if i = 2 then A else if i = 3 then B else 0) +
          (Nat.digits 2 (c 4)).sum ≤ partitionG n c := by
  let a : ℕ → ℕ := fun i ↦ (i - 3 * (i % 2)) / 2
  let b : ℕ → ℕ := fun i ↦ i % 2
  set A := c 2 + ∑ i ∈ Finset.Icc 4 n, a i * c i
  set B := c 3 + ∑ i ∈ Finset.Icc 4 n, b i * c i
  let c₁ : ℕ → ℕ := fun i ↦ if i = 1 then c 1 else if i = 2 then A else if i = 3 then B else 0
  refine ⟨A, B, ?_, ?_⟩
  · rw [sum_Icc_split_three hn (fun i ↦ i * c i), one_mul] at hN
    have hhi : ∑ i ∈ Finset.Icc 4 n, i * c i =
        2 * (∑ i ∈ Finset.Icc 4 n, a i * c i) + 3 * ∑ i ∈ Finset.Icc 4 n, b i * c i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi4 := (Finset.mem_Icc.mp hi).1
      have hab : 2 * a i + 3 * b i = i := by dsimp only [a, b]; omega
      calc
        i * c i = (2 * a i + 3 * b i) * c i := by rw [hab]
        _ = 2 * (a i * c i) + 3 * (b i * c i) := by ring
    omega
  · simp only [partitionG]
    rw [sum_Icc_split_three hn, sum_Icc_split_three hn]
    have hc₁_zero : ∑ i ∈ Finset.Icc 4 n,
        ((c₁ i : ℤ) * (((Nat.digits 2 i).sum : ℤ) - 2) + (Nat.digits 2 (c₁ i)).sum) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi4 := (Finset.mem_Icc.mp hi).1
      simp [c₁, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]
    have hsA : (Nat.digits 2 A).sum ≤
        (Nat.digits 2 (c 2)).sum + ∑ i ∈ Finset.Icc 4 n, (Nat.digits 2 (a i * c i)).sum :=
      (Nat.digits_sum_add_le Nat.prime_two _ _).trans
        (Nat.add_le_add_left (digits_two_sum_finset_sum_le _) _)
    have hsB : (Nat.digits 2 B).sum ≤
        (Nat.digits 2 (c 3)).sum + ∑ i ∈ Finset.Icc 4 n, (Nat.digits 2 (b i * c i)).sum :=
      (Nat.digits_sum_add_le Nat.prime_two _ _).trans
        (Nat.add_le_add_left (digits_two_sum_finset_sum_le _) _)
    let term : ℕ → ℤ := fun i ↦
      (a i * c i : ℤ) + (c i : ℤ) * (((Nat.digits 2 i).sum : ℤ) - 2) +
        (Nat.digits 2 (c i)).sum - (Nat.digits 2 (a i * c i)).sum - (Nat.digits 2 (b i * c i)).sum
    have hterm_even : ∀ i ∈ Finset.Icc 4 n, i % 2 = 0 →
        ((Nat.digits 2 (c i)).sum : ℤ) ≤ term i := by
      intro i hi hev
      have hi4 := (Finset.mem_Icc.mp hi).1
      set j := i / 2
      have hj2 : 2 ≤ j := by omega
      have hai : a i = j := by dsimp only [a]; omega
      have hsi : (Nat.digits 2 i).sum = (Nat.digits 2 j).sum := by
        rw [show i = 2 * j by omega, digits_two_sum_two_mul]
      have hmul_le : ((Nat.digits 2 (j * c i)).sum : ℤ) ≤ (c i : ℤ) * (Nat.digits 2 j).sum := by
        rw [mul_comm]; exact_mod_cast digits_two_sum_mul_le (c i) j
      have hj_nonneg : 0 ≤ ((j : ℤ) - 2) * (c i : ℤ) := mul_nonneg (by omega) (by positivity)
      dsimp only [term]
      rw [hai, show b i = 0 from hev, zero_mul, Nat.digits_zero, List.sum_nil, Nat.cast_zero,
        sub_zero, hsi]
      linarith
    have hterm_nonneg : ∀ i ∈ Finset.Icc 4 n, 0 ≤ term i := by
      intro i hi
      have hi4 := (Finset.mem_Icc.mp hi).1
      rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hev | hodd
      · exact (Nat.cast_nonneg _).trans (hterm_even i hi hev)
      · set j := i / 2
        have hj2 : 2 ≤ j := by omega
        have hai : a i = j - 1 := by dsimp only [a]; omega
        have hsi : (Nat.digits 2 i).sum = (Nat.digits 2 j).sum + 1 := by
          rw [show i = 2 * j + 1 by omega, digits_two_sum_two_mul_add_one]
        have hs_le : ((Nat.digits 2 ((j - 1) * c i)).sum : ℤ) ≤ ((j : ℤ) - 1) * (c i : ℤ) := by
          have h := Nat.digits_sum_le Nat.prime_two ((j - 1) * c i)
          have hcast : (((j - 1) * c i : ℕ) : ℤ) = ((j : ℤ) - 1) * (c i : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
          exact hcast ▸ Nat.cast_le.mpr h
        have hsj_pos := Nat.digits_sum_pos_of_pos Nat.prime_two (by omega : 0 < j)
        have hprod_nonneg : 0 ≤ (c i : ℤ) * (((Nat.digits 2 j).sum : ℤ) - 1) :=
          mul_nonneg (by positivity) (by omega)
        dsimp only [term]
        rw [hai, show b i = 1 from hodd, one_mul, hsi, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
        linarith
    have hsum_ge : ((Nat.digits 2 (c 4)).sum : ℤ) ≤ ∑ i ∈ Finset.Icc 4 n, term i :=
      (hterm_even 4 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) (by decide)).trans
        (Finset.single_le_sum hterm_nonneg (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
    have hs1 : (Nat.digits 2 1).sum = 1 := by decide
    have hs2 : (Nat.digits 2 2).sum = 1 := by decide
    have hs3 : (Nat.digits 2 3).sum = 2 := by decide
    simp only [c₁, ↓reduceIte, show ¬ (2 : ℕ) = 1 by omega, show ¬ (3 : ℕ) = 1 by omega,
      show ¬ (3 : ℕ) = 2 by omega, hs1, hs2, hs3, hc₁_zero]
    have hA_cast : (A : ℤ) = (c 2 : ℤ) + ∑ i ∈ Finset.Icc 4 n, (a i * c i : ℤ) := by
      dsimp only [A]; push_cast; rfl
    have hsA_cast : ((Nat.digits 2 A).sum : ℤ) ≤
        (Nat.digits 2 (c 2)).sum + ∑ i ∈ Finset.Icc 4 n, ((Nat.digits 2 (a i * c i)).sum : ℤ) := by
      exact_mod_cast hsA
    have hsB_cast : ((Nat.digits 2 B).sum : ℤ) ≤
        (Nat.digits 2 (c 3)).sum + ∑ i ∈ Finset.Icc 4 n, ((Nat.digits 2 (b i * c i)).sum : ℤ) := by
      exact_mod_cast hsB
    dsimp only [term] at hsum_ge
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_ge ⊢
    push_cast at *
    linarith

private lemma partitionG_reduce_three {n c₁ A B : ℕ} (hn : 4 ≤ n) :
    let q := B / 2
    let r := B % 2
    partitionG n (fun i ↦
        if i = 1 then c₁ else if i = 2 then A + 3 * q else if i = 3 then r else 0) ≤
      partitionG n (fun i ↦ if i = 1 then c₁ else if i = 2 then A else if i = 3 then B else 0) := by
  intro q r
  simp only [partitionG]
  rw [sum_Icc_split_three hn, sum_Icc_split_three hn]
  have hz1 : ∑ i ∈ Finset.Icc 4 n,
      (((if i = 1 then c₁ else if i = 2 then A + 3 * q else if i = 3 then r else 0 : ℕ) : ℤ) *
        (((Nat.digits 2 i).sum : ℤ) - 2) +
        (Nat.digits 2 (if i = 1 then c₁ else if i = 2 then A + 3 * q
          else if i = 3 then r else 0)).sum) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := (Finset.mem_Icc.mp hi).1
    simp [show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]
  have hz2 : ∑ i ∈ Finset.Icc 4 n,
      (((if i = 1 then c₁ else if i = 2 then A else if i = 3 then B else 0 : ℕ) : ℤ) *
        (((Nat.digits 2 i).sum : ℤ) - 2) +
        (Nat.digits 2 (if i = 1 then c₁ else if i = 2 then A else if i = 3 then B else 0)).sum) =
      0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := (Finset.mem_Icc.mp hi).1
    simp [show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]
  have hsB : (Nat.digits 2 B).sum = (Nat.digits 2 q).sum + r := by
    have hqr : B = 2 * q + r := (Nat.div_add_mod B 2).symm
    rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
    · rw [hqr, hr0, add_zero, add_zero, digits_two_sum_two_mul]
    · rw [hqr, hr1, digits_two_sum_two_mul_add_one]
  have hsr : (Nat.digits 2 r).sum = r := by
    rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
    · rw [hr0]; simp
    · rw [hr1]; decide
  have hsub1 := Nat.digits_sum_add_le Nat.prime_two (A + q) (2 * q)
  have hsub2 := Nat.digits_sum_add_le Nat.prime_two A q
  have hsub3 := Nat.digits_sum_le Nat.prime_two (2 * q)
  rw [show A + q + 2 * q = A + 3 * q by omega] at hsub1
  have hs1 : (Nat.digits 2 1).sum = 1 := by decide
  have hs2 : (Nat.digits 2 2).sum = 1 := by decide
  have hs3 : (Nat.digits 2 3).sum = 2 := by decide
  simp only [↓reduceIte, show ¬ (2 : ℕ) = 1 by omega, show ¬ (3 : ℕ) = 1 by omega,
    show ¬ (3 : ℕ) = 2 by omega, hs1, hs2, hs3, hz1, hz2, hsB, hsr]
  have h1z : ((Nat.digits 2 (A + 3 * q)).sum : ℤ) ≤
      (Nat.digits 2 (A + q)).sum + (Nat.digits 2 (2 * q)).sum := by exact_mod_cast hsub1
  have h2z : ((Nat.digits 2 (A + q)).sum : ℤ) ≤
      (Nat.digits 2 A).sum + (Nat.digits 2 q).sum := by exact_mod_cast hsub2
  have h3z : ((Nat.digits 2 (2 * q)).sum : ℤ) ≤ 2 * (q : ℤ) := by exact_mod_cast hsub3
  push_cast at *
  linarith

private lemma sup_padicValNat_four_le {n : ℕ} (hn : 4 ≤ n) :
    (Finset.Ioc (n - 4) n).sup (padicValNat 2) ≤ padicValNat 2 (n - n % 4) := by
  have h2_le : 2 ≤ padicValNat 2 (n - n % 4) :=
    le_padicValNat_two_of_pow_dvd (by omega) ⟨(n - n % 4) / 4, by omega⟩
  refine Finset.sup_le fun i hi ↦ ?_
  rw [Finset.mem_Ioc] at hi
  rcases eq_or_ne i (n - n % 4) with rfl | hne
  · exact le_rfl
  · by_contra! hgt
    have hdvd4 : 2 ^ 2 ∣ i :=
      (pow_dvd_pow 2 (by omega : 2 ≤ padicValNat 2 i)).trans (pow_padicValNat_two_dvd i)
    omega

private lemma finsupp_eq_single_one_of_eq {n : ℕ} (hn : 1 ≤ n) {c : ℕ →₀ ℕ}
    (hsupp : c.support ⊆ Finset.Icc 1 n) (hsumN : ∑ i ∈ Finset.Icc 1 n, i * c i = n)
    (hc1 : c 1 = n) : c = Finsupp.single 1 n := by
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hrest : ∑ i ∈ (Finset.Icc 1 n).erase 1, i * c i = 0 := by
    have := Finset.add_sum_erase (Finset.Icc 1 n) (fun i ↦ i * c i) h1_mem; omega
  ext i
  rcases eq_or_ne i 1 with rfl | hi1
  · simp [hc1]
  · rw [Finsupp.single_eq_of_ne hi1]
    by_cases hi_icc : i ∈ Finset.Icc 1 n
    · have h0 := Finset.sum_eq_zero_iff.mp hrest i (Finset.mem_erase.mpr ⟨hi1, hi_icc⟩)
      have := (Finset.mem_Icc.mp hi_icc).1
      rcases Nat.mul_eq_zero.mp h0 with hi0 | hci0 <;> omega
    · exact Finsupp.notMem_support_iff.mp fun hs ↦ hi_icc (hsupp hs)

private lemma finsupp_eq_pair_of_sub_eq_two {n : ℕ} (hn : 2 ≤ n) {c : ℕ →₀ ℕ}
    (hsupp : c.support ⊆ Finset.Icc 1 n) (hsumN : ∑ i ∈ Finset.Icc 1 n, i * c i = n)
    (hc1 : c 1 = n - 2) : c = Finsupp.single 1 (n - 2) + Finsupp.single 2 1 := by
  have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2_er : 2 ∈ (Finset.Icc 1 n).erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hn⟩⟩
  have hrest1 : ∑ i ∈ (Finset.Icc 1 n).erase 1, i * c i = 2 := by
    have := Finset.add_sum_erase (Finset.Icc 1 n) (fun i ↦ i * c i) h1_mem; omega
  have hzero3 : ∀ j ∈ ((Finset.Icc 1 n).erase 1).erase 2, c j = 0 := fun j hj ↦ by
    have hle := Finset.single_le_sum (f := fun l ↦ l * c l) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_of_mem_erase hj)
    simp only [Finset.mem_erase, Finset.mem_Icc] at hj
    by_contra hne
    have hmul := Nat.mul_le_mul (by omega : 3 ≤ j) (by omega : 1 ≤ c j)
    omega
  have hc2 : c 2 = 1 := by
    have h := Finset.add_sum_erase ((Finset.Icc 1 n).erase 1) (fun j ↦ j * c j) h2_er
    rw [Finset.sum_eq_zero fun j hj ↦ by simp [hzero3 j hj], add_zero, hrest1] at h; omega
  ext i
  rcases eq_or_ne i 1 with rfl | hi1
  · simp [hc1]
  · rcases eq_or_ne i 2 with rfl | hi2
    · simp [hc2]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hi1, Finsupp.single_eq_of_ne hi2, add_zero]
      by_cases hi_icc : i ∈ Finset.Icc 1 n
      · exact hzero3 i (Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, hi_icc⟩⟩)
      · exact Finsupp.notMem_support_iff.mp fun hs ↦ hi_icc (hsupp hs)

/-- For $1 \le n$ and any partition tuple $c \in \mathcal{P}_{n, k}$ distinct from
$(n, 0, \dots, 0)$, $(n - 2, 1, 0, \dots, 0)$, and $(n - 4, 2, 0, \dots, 0)$, we have
$1 + \max_{c_1 < i \le n} v_2(i) \le n - k + v_2((2n)! / \prod_{i=1}^n (2i)!^{c_i} c_i!)$. -/
theorem max_padicValNat_le_evenPartition_quotient {n k : ℕ} {c : ℕ →₀ ℕ}
    (hn : 1 ≤ n) (hc : c ∈ partitionTuples n k)
    (hexc1 : c ≠ Finsupp.single 1 n)
    (hexc2 : ¬ (2 ≤ n ∧ c = Finsupp.single 1 (n - 2) + Finsupp.single 2 1))
    (hexc3 : ¬ (4 ≤ n ∧ c = Finsupp.single 1 (n - 4) + Finsupp.single 2 2)) :
    1 + (Finset.Ioc (c 1) n).sup (padicValNat 2) ≤
      n - k + padicValNat 2 ((2 * n)! / ∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!)) := by
  obtain ⟨hsupp, hsumK, hsumN⟩ := mem_partitionTuples.mp hc
  rcases lt_or_ge n 4 with hn_lt4 | hn4
  · rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
    · rw [Finset.Icc_self, Finset.sum_singleton, one_mul] at hsumN
      exact absurd (finsupp_eq_single_one_of_eq hn hsupp (by simp [hsumN]) hsumN) hexc1
    · have h12 : Finset.Icc 1 2 = {1, 2} := by decide
      have hsum2 : c 1 + 2 * c 2 = 2 := by
        rw [h12, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)] at hsumN; omega
      rcases (by omega : c 1 = 2 ∨ c 1 = 0) with hc1_2 | hc1_0
      · exact absurd (finsupp_eq_single_one_of_eq hn hsupp hsumN hc1_2) hexc1
      · exact absurd ⟨by omega, finsupp_eq_pair_of_sub_eq_two (by omega) hsupp hsumN hc1_0⟩ hexc2
    · have h123 : Finset.Icc 1 3 = {1, 2, 3} := by decide
      have hsum_eq : c 1 + 2 * c 2 + 3 * c 3 = 3 := by
        rw [h123, Finset.sum_insert (by simp), Finset.sum_pair (by omega : (2 : ℕ) ≠ 3)] at hsumN
        omega
      rcases (by omega : c 1 = 3 ∨ c 1 = 1 ∨ (c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 1)) with
        hc1_3 | hc1_1 | ⟨hc1_0, hc2_0, hc3_1⟩
      · exact absurd (finsupp_eq_single_one_of_eq hn hsupp hsumN hc1_3) hexc1
      · exact absurd ⟨by omega, finsupp_eq_pair_of_sub_eq_two (by omega) hsupp hsumN hc1_1⟩ hexc2
      · obtain ⟨_, hK3, hp_eq⟩ := prod_three_one_eq le_rfl hc1_0 hc2_0 hc3_1 fun i hi h4 ↦ by
          have := (Finset.mem_Icc.mp hi).2; omega
        rw [hc1_0, ← hsumK, hK3, hp_eq]
        simpa using max_padicValNat_le_add_c2_three (n := 3) (c₂ := 0) (by omega)
  · obtain ⟨A, B, hAB_eq, hG1⟩ := partitionG_reduce_ge_four hn4 hsumN
    have hval_c := partitionG_eq_valuation hsumN
    rw [hsumK] at hval_c
    set A' := A + 3 * (B / 2)
    set r := B % 2
    let c' : ℕ → ℕ := fun i ↦ if i = 1 then c 1 else if i = 2 then A' else if i = 3 then r else 0
    have hG2 : partitionG n c' ≤ partitionG n
        (fun i ↦ if i = 1 then c 1 else if i = 2 then A else if i = 3 then B else 0) :=
      partitionG_reduce_three hn4
    have hc4_nonneg : (0 : ℤ) ≤ (Nat.digits 2 (c 4)).sum := by positivity
    rw [← Nat.cast_le (α := ℤ)]
    push_cast
    rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
    · have hc'3_ge : ∀ i ∈ Finset.Icc 1 n, 3 ≤ i → c' i = 0 := fun i _ hi ↦ by
        simp [c', hr0, show i ≠ 1 by omega, show i ≠ 2 by omega]
      obtain ⟨hsumN', hsumK', hprod'⟩ := prod_le_two_eq (n := n) (by omega) (c := c')
        (a := c 1) (b := A') (by simp [c']) (by simp [c']) hc'3_ge
      have hA'_eq : c 1 + 2 * A' = n := by have := Nat.div_add_mod B 2; omega
      have hval_c' := partitionG_eq_valuation (c := c') (hsumN'.trans hA'_eq)
      rw [hsumK', hprod', show n - (c 1 + A') = A' by omega] at hval_c'
      rcases le_or_gt 3 A' with hA'3 | hA'_lt3
      · have hlem9 := Nat.cast_le (α := ℤ).mpr (max_padicValNat_le_add_c2 hA'3 (n := n) (by omega))
        push_cast at hlem9
        rw [show c 1 = n - 2 * A' by omega] at hval_c' ⊢
        linarith
      · rcases (by omega : A' = 0 ∨ A' = 1 ∨ A' = 2) with hA0 | hA1 | hA2
        · exact absurd (finsupp_eq_single_one_of_eq hn hsupp hsumN (by omega)) hexc1
        · exact absurd ⟨by omega, finsupp_eq_pair_of_sub_eq_two (by omega) hsupp hsumN (by omega)⟩
            hexc2
        · have hc1_eq : c 1 = n - 4 := by omega
          have hsp := sum_Icc_split_three hn4 (fun i ↦ i * c i)
          rw [hsumN, one_mul, hc1_eq] at hsp
          have hzero5 : ∀ i ∈ Finset.Icc 5 n, c i = 0 := fun i hi ↦ by
            have hi4 : i ∈ Finset.Icc 4 n := Finset.Icc_subset_Icc_left (by omega) hi
            have hle := Finset.single_le_sum (f := fun j ↦ j * c j) (fun _ _ ↦ Nat.zero_le _) hi4
            have := (Finset.mem_Icc.mp hi).1
            by_contra hne
            have hmul := Nat.mul_le_mul (by omega : 5 ≤ i) (by omega : 1 ≤ c i)
            omega
          have h4_eq : 2 * c 2 + 3 * c 3 + 4 * c 4 = 4 := by
            have h4_mem : 4 ∈ Finset.Icc 4 n := Finset.mem_Icc.mpr ⟨le_rfl, hn4⟩
            rw [← Finset.add_sum_erase _ _ h4_mem, Finset.sum_eq_zero fun i hi ↦ by
              simp only [Finset.mem_erase, Finset.mem_Icc] at hi
              simp [hzero5 i (Finset.mem_Icc.mpr ⟨by omega, hi.2.2⟩)], add_zero] at hsp
            omega
          rcases (by omega : (c 2 = 2 ∧ c 3 = 0 ∧ c 4 = 0) ∨ (c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 1)) with
            ⟨hc2, hc3, hc4⟩ | ⟨_, _, hc4⟩
          · exfalso
            refine hexc3 ⟨hn4, Finsupp.ext fun i ↦ ?_⟩
            rcases eq_or_ne i 1 with rfl | hi1
            · simp [hc1_eq]
            · rcases eq_or_ne i 2 with rfl | hi2
              · simp [hc2]
              · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hi1,
                  Finsupp.single_eq_of_ne hi2, add_zero]
                by_cases hi_icc : i ∈ Finset.Icc 1 n
                · have := (Finset.mem_Icc.mp hi_icc).1
                  have := (Finset.mem_Icc.mp hi_icc).2
                  rcases eq_or_ne i 3 with rfl | hi3
                  · exact hc3
                  · rcases eq_or_ne i 4 with rfl | hi4
                    · exact hc4
                    · exact hzero5 i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                · exact Finsupp.notMem_support_iff.mp fun hs ↦ hi_icc (hsupp hs)
          · have hs_c4 : (Nat.digits 2 (c 4)).sum = 1 := by rw [hc4]; decide
            rw [hs_c4, Nat.cast_one] at hG1
            rw [hc1_eq, hA2, padicValNat_two_mul_factorial_div_c2_two_eq_sub_mod hn4] at hval_c'
            have h2_le : 2 ≤ padicValNat 2 (n - n % 4) :=
              le_padicValNat_two_of_pow_dvd (by omega) ⟨(n - n % 4) / 4, by omega⟩
            have hsup := Nat.cast_le (α := ℤ).mpr (sup_padicValNat_four_le hn4)
            rw [hc1_eq]
            linarith [show ((2 : ℕ) : ℤ) + ((padicValNat 2 (n - n % 4) - 2 : ℕ) : ℤ) =
              (padicValNat 2 (n - n % 4) : ℤ) by omega]
    · have hc'4_ge : ∀ i ∈ Finset.Icc 1 n, 4 ≤ i → c' i = 0 := fun i _ hi ↦ by
        simp [c', show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]
      obtain ⟨hsumN', hsumK', hprod'⟩ := prod_three_one_eq (n := n) (by omega) (c := c')
        (a := c 1) (b := A') (by simp [c']) (by simp [c']) (by simp [c', hr1]) hc'4_ge
      have hA'_eq : c 1 + 2 * A' + 3 = n := by have := Nat.div_add_mod B 2; omega
      have hval_c' := partitionG_eq_valuation (c := c') (hsumN'.trans hA'_eq)
      rw [hsumK', hprod', show n - (c 1 + A' + 1) = A' + 2 by omega,
        show c 1 = n - 2 * A' - 3 by omega] at hval_c'
      have hlem10 := Nat.cast_le (α := ℤ).mpr
        (max_padicValNat_le_add_c2_three (n := n) (c₂ := A') (by omega))
      push_cast at hlem10 hval_c'
      rw [show c 1 = n - 2 * A' - 3 by omega]
      linarith

/-- Divisibility form of the even-partition valuation bound: for $1 \le n$ and any
$c \in \mathcal{P}_{n, k}$ distinct from $(n, 0, \dots, 0)$, $(n - 2, 1, 0, \dots, 0)$, and
$(n - 4, 2, 0, \dots, 0)$, $2^{1 + \max_{c_1 < i \le n} v_2(i)}$ divides
$2^{n - k} \cdot ((2n)! / \prod_{i=1}^n (2i)!^{c_i} c_i!)$. -/
theorem pow_max_padicValNat_dvd_evenPartition_quotient {n k : ℕ} {c : ℕ →₀ ℕ}
    (hn : 1 ≤ n) (hc : c ∈ partitionTuples n k)
    (hexc1 : c ≠ Finsupp.single 1 n)
    (hexc2 : ¬ (2 ≤ n ∧ c = Finsupp.single 1 (n - 2) + Finsupp.single 2 1))
    (hexc3 : ¬ (4 ≤ n ∧ c = Finsupp.single 1 (n - 4) + Finsupp.single 2 2)) :
    2 ^ (1 + (Finset.Ioc (c 1) n).sup (padicValNat 2)) ∣
      2 ^ (n - k) * ((2 * n)! / ∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!)) := by
  set D := ∏ i ∈ Finset.Icc 1 n, ((2 * i)! ^ c i * (c i)!)
  have hdvd : D ∣ (2 * n)! := evenPartitionProdFactorial_dvd (mem_partitionTuples.mp hc).2.2
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦
    mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.factorial_pos _)
  have hq_pos : 0 < (2 * n)! / D := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdvd) hD_pos
  have hle := max_padicValNat_le_evenPartition_quotient hn hc hexc1 hexc2 hexc3
  have hv_mul : padicValNat 2 (2 ^ (n - k) * ((2 * n)! / D)) =
      n - k + padicValNat 2 ((2 * n)! / D) := by
    rw [padicValNat_two_mul (pow_ne_zero _ (by omega)) hq_pos.ne', padicValNat_two_prime_pow]
  rw [← hv_mul] at hle
  exact (pow_dvd_pow 2 hle).trans (pow_padicValNat_two_dvd _)

end EvenPartitionReduction

section SetPartitionCount

private def finpartitionsWithCounts (B : Finset ℕ) (c : ℕ → ℕ) (S : Finset ℕ) :
    Finset (Finpartition S) :=
  Finset.univ.filter fun P : Finpartition S ↦
    (∀ t ∈ P.parts, #t ∈ B) ∧ ∀ i ∈ B, #(P.parts.filter fun t ↦ #t = i) = c i

private lemma mem_finpartitionsWithCounts {B : Finset ℕ} {c : ℕ → ℕ} {S : Finset ℕ}
    {P : Finpartition S} :
    P ∈ finpartitionsWithCounts B c S ↔
      (∀ t ∈ P.parts, #t ∈ B) ∧ ∀ i ∈ B, #(P.parts.filter fun t ↦ #t = i) = c i := by
  simp [finpartitionsWithCounts]

private lemma card_finpartitionsWithCounts_mul {B : Finset ℕ} (hB : ∀ i ∈ B, 1 ≤ i) :
    ∀ (K : ℕ) (c : ℕ → ℕ) (S : Finset ℕ),
      ∑ i ∈ B, c i = K → #S = ∑ i ∈ B, i * c i →
      #(finpartitionsWithCounts B c S) * ∏ i ∈ B, (i ! ^ c i * (c i)!) = (#S)!
  | 0, c, S, hK, hS => by
    have hc0 : ∀ i ∈ B, c i = 0 := Finset.sum_eq_zero_iff.mp hK
    have hS0 : #S = 0 := by
      rw [hS]
      exact Finset.sum_eq_zero fun i hi ↦ by simp [hc0 i hi]
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS0
    have hset : finpartitionsWithCounts B c ∅ = {Finpartition.empty (Finset ℕ)} := by
      ext P
      have hP : P = Finpartition.empty (Finset ℕ) :=
        Finpartition.ext (Finpartition.parts_eq_empty_iff.mpr rfl)
      subst hP
      simp only [mem_finpartitionsWithCounts, Finpartition.empty_parts, Finset.filter_empty,
        Finset.card_empty, Finset.mem_singleton, iff_true]
      exact ⟨fun t ht ↦ False.elim (Finset.notMem_empty t ht), fun i hi ↦ (hc0 i hi).symm⟩
    have hprod1 : ∏ i ∈ B, (i ! ^ c i * (c i)!) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [hc0 i hi]
    simp [hset, hprod1]
  | K + 1, c, S, hK, hS => by
    have hS_pos : 0 < #S := by
      obtain ⟨a, haB, hca⟩ : ∃ a ∈ B, 0 < c a := by
        by_contra! h0
        have := Finset.sum_eq_zero fun i hi ↦ Nat.le_zero.mp (h0 i hi)
        omega
      have hle := Finset.single_le_sum (f := fun i ↦ i * c i) (fun _ _ ↦ Nat.zero_le _) haB
      have := Nat.mul_le_mul (hB a haB) hca
      omega
    set m := S.min' (Finset.card_pos.mp hS_pos)
    have hm : m ∈ S := Finset.min'_mem S (Finset.card_pos.mp hS_pos)
    let dom := (B.filter fun a ↦ 1 ≤ c a).sigma fun a ↦
      ((S.erase m).powersetCard (a - 1)).sigma fun u ↦
        finpartitionsWithCounts B (Function.update c a (c a - 1)) (S \ insert m u)
    have hbij : #(finpartitionsWithCounts B c S) = #dom := by
      refine (Finset.card_bij
        (fun (p : (a : ℕ) × (u : Finset ℕ) × Finpartition (S \ insert m u)) hp ↦
          let ha_sub : insert m p.2.1 ⊆ S := by
            simp only [dom, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_erase] at hp
            exact Finset.insert_subset hm hp.2.1.1.1
          p.2.2.extend (Finset.insert_ne_empty m p.2.1) disjoint_sdiff_self_left
            (Finset.sdiff_union_of_subset ha_sub))
        ?_ ?_ ?_).symm
      · rintro ⟨a, u, P'⟩ hp
        simp only [dom, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_erase, mem_finpartitionsWithCounts] at hp ⊢
        rcases hp with ⟨⟨haB, hca⟩, ⟨⟨hu_sub, hmu⟩, hu_card⟩, hP'_B, hP'_cnt⟩
        have ht0_card : #(insert m u) = a := by
          rw [Finset.card_insert_of_notMem hmu, hu_card]
          have := hB a haB; omega
        have ht0_notMem : insert m u ∉ P'.parts := fun hmem ↦
          (Finset.mem_sdiff.mp (P'.subset hmem (Finset.mem_insert_self m u))).2
            (Finset.mem_insert_self m u)
        refine ⟨fun t ht ↦ ?_, fun i hi ↦ ?_⟩
        · rw [Finpartition.extend_parts] at ht
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact ht0_card ▸ haB
          · exact hP'_B t ht'
        · rw [Finpartition.extend_parts, Finset.filter_insert]
          rcases eq_or_ne a i with rfl | hne
          · rw [ite_eq_left ht0_card, Finset.card_insert_of_notMem
              (fun h ↦ ht0_notMem (Finset.mem_of_mem_filter _ h)), hP'_cnt a haB,
              Function.update_self]
            omega
          · rw [ite_eq_right (ht0_card ▸ hne), hP'_cnt i hi, Function.update_of_ne hne.symm]
      · rintro ⟨a₁, u₁, P₁⟩ hp₁ ⟨a₂, u₂, P₂⟩ hp₂ heq
        simp only [dom, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_erase] at hp₁ hp₂
        have hparts : insert (insert m u₁) P₁.parts = insert (insert m u₂) P₂.parts := by
          simpa only [Finpartition.extend_parts] using congrArg Finpartition.parts heq
        have hm_not1 : ∀ t ∈ P₁.parts, m ∉ t := fun t ht hmt ↦
          (Finset.mem_sdiff.mp (P₁.subset ht hmt)).2 (Finset.mem_insert_self m u₁)
        have hm_not2 : ∀ t ∈ P₂.parts, m ∉ t := fun t ht hmt ↦
          (Finset.mem_sdiff.mp (P₂.subset ht hmt)).2 (Finset.mem_insert_self m u₂)
        have ht0_eq : insert m u₁ = insert m u₂ := by
          rcases Finset.mem_insert.mp (hparts ▸ Finset.mem_insert_self _ _) with h | h
          · exact h
          · exact absurd (Finset.mem_insert_self m u₁) (hm_not2 _ h)
        have hu_eq : u₁ = u₂ := by
          have h := congrArg (·.erase m) ht0_eq
          rwa [Finset.erase_insert hp₁.2.1.1.2, Finset.erase_insert hp₂.2.1.1.2] at h
        subst hu_eq
        have ha_eq : a₁ = a₂ := by
          have h1 := hp₁.2.1.2
          have h2 := hp₂.2.1.2
          have := hB a₁ hp₁.1.1
          have := hB a₂ hp₂.1.1
          omega
        subst ha_eq
        have hP_parts : P₁.parts = P₂.parts := by
          have h := congrArg (·.erase (insert m u₁)) hparts
          rwa [Finset.erase_insert (fun h ↦ hm_not1 _ h (Finset.mem_insert_self m u₁)),
            Finset.erase_insert (fun h ↦ hm_not2 _ h (Finset.mem_insert_self m u₁))] at h
        exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Finpartition.ext hP_parts))))
      · intro P hP
        rw [mem_finpartitionsWithCounts] at hP
        rcases hP with ⟨hP_B, hP_cnt⟩
        set t₀ := P.part m
        have ht₀_mem : t₀ ∈ P.parts := P.part_mem.mpr hm
        have hmt₀ : m ∈ t₀ := P.mem_part hm
        set a := #t₀
        have haB : a ∈ B := hP_B t₀ ht₀_mem
        have hca : 1 ≤ c a := by
          rw [← hP_cnt a haB]
          exact Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨ht₀_mem, rfl⟩⟩
        have hins : insert m (t₀.erase m) = t₀ := Finset.insert_erase hmt₀
        have hsup_erase : (P.parts.erase t₀).sup id = S \ insert m (t₀.erase m) := by
          rw [hins, Finset.sup_eq_biUnion]
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_sdiff]
          refine ⟨fun ⟨t, ⟨ht_ne, ht_mem⟩, hxt⟩ ↦
            ⟨P.subset ht_mem hxt, fun hxt₀ ↦ ht_ne (P.eq_of_mem_parts ht_mem ht₀_mem hxt hxt₀)⟩,
            fun ⟨hxS, hxt₀⟩ ↦ ?_⟩
          obtain ⟨t, ht_mem, hxt⟩ := P.exists_mem hxS
          exact ⟨t, ⟨fun h ↦ hxt₀ (h ▸ hxt), ht_mem⟩, hxt⟩
        let P' : Finpartition (S \ insert m (t₀.erase m)) :=
          P.ofSubset (Finset.erase_subset t₀ P.parts) hsup_erase
        refine ⟨⟨a, t₀.erase m, P'⟩, ?_, ?_⟩
        · simp only [dom, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.subset_erase, mem_finpartitionsWithCounts]
          refine ⟨⟨haB, hca⟩, ⟨⟨(Finset.erase_subset m t₀).trans (P.subset ht₀_mem),
            Finset.notMem_erase m t₀⟩, Finset.card_erase_of_mem hmt₀⟩,
            fun t ht ↦ hP_B t (Finset.mem_of_mem_erase ht), fun i hi ↦ ?_⟩
          change #((P.parts.erase t₀).filter fun t ↦ #t = i) = Function.update c a (c a - 1) i
          rw [Finset.filter_erase]
          rcases eq_or_ne i a with rfl | hne
          · have ht₀_flt : t₀ ∈ P.parts.filter (fun t ↦ #t = a) :=
              Finset.mem_filter.mpr ⟨ht₀_mem, rfl⟩
            rw [Function.update_self, Finset.card_erase_of_mem ht₀_flt, hP_cnt a haB]
          · rw [Function.update_of_ne hne, Finset.erase_eq_of_notMem
              (fun h ↦ hne (Finset.mem_filter.mp h).2.symm), hP_cnt i hi]
        · apply Finpartition.ext
          ext t
          simp only [Finpartition.extend_parts, P', Finpartition.ofSubset_parts, hins,
            Finset.insert_erase ht₀_mem]
    rw [hbij]
    simp only [dom, Finset.card_sigma]
    rw [Finset.sum_mul]
    have hinner : ∀ a ∈ B.filter (fun a ↦ 1 ≤ c a),
        (∑ u ∈ (S.erase m).powersetCard (a - 1),
          #(finpartitionsWithCounts B (Function.update c a (c a - 1)) (S \ insert m u))) *
          ∏ i ∈ B, (i ! ^ c i * (c i)!) =
        (a * c a) * (#S - 1)! := by
      intro a ha_flt
      obtain ⟨haB, hca⟩ := Finset.mem_filter.mp ha_flt
      have ha1 : 1 ≤ a := hB a haB
      have haS : a ≤ #S := by
        rw [hS]
        exact (Nat.le_mul_of_pos_right a hca).trans
          (Finset.single_le_sum (f := fun i ↦ i * c i) (fun _ _ ↦ Nat.zero_le _) haB)
      let c' := Function.update c a (c a - 1)
      have hprod_split : ∏ i ∈ B, (i ! ^ c i * (c i)!) =
          (a * c a) * (a - 1)! * ∏ i ∈ B, (i ! ^ c' i * (c' i)!) := by
        rw [← Finset.mul_prod_erase B _ haB,
          ← Finset.mul_prod_erase B (fun i ↦ i ! ^ c' i * (c' i)!) haB]
        have heq_er : ∏ i ∈ B.erase a, (i ! ^ c i * (c i)!) =
            ∏ i ∈ B.erase a, (i ! ^ c' i * (c' i)!) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [c', Finset.ne_of_mem_erase hi]
        have ha_fac : a ! = a * (a - 1)! := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.factorial_succ]
          congr 1; omega
        have hca_pow : a ! ^ c a * (c a)! = (a * c a) * (a - 1)! * (a ! ^ c' a * (c' a)!) := by
          simp only [c', Function.update_self]
          conv_lhs => rw [show c a = (c a - 1) + 1 by omega, pow_succ', Nat.factorial_succ]
          rw [show c a - 1 + 1 = c a by omega]
          simp_rw [ha_fac]
          ring
        rw [heq_er, hca_pow]
        ring
      have hc'_sumK : ∑ i ∈ B, c' i = K := by
        have h1 := Finset.add_sum_erase B c' haB
        have h2 := Finset.add_sum_erase B c haB
        have heq : ∑ i ∈ B.erase a, c' i = ∑ i ∈ B.erase a, c i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        have hca_eq : c' a = c a - 1 := Function.update_self a (c a - 1) c
        omega
      have hc'_sumN : ∑ i ∈ B, i * c' i = #S - a := by
        have h1 := Finset.add_sum_erase B (fun i ↦ i * c' i) haB
        have h2 := Finset.add_sum_erase B (fun i ↦ i * c i) haB
        have heq : ∑ i ∈ B.erase a, i * c' i = ∑ i ∈ B.erase a, i * c i :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [c', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hmul_sub : a * c' a + a = a * c a := by
          simp only [c', Function.update_self]
          conv_rhs => rw [show c a = (c a - 1) + 1 by omega, mul_add, mul_one]
        omega
      rw [hprod_split, Finset.sum_mul]
      have hconst : ∑ u ∈ (S.erase m).powersetCard (a - 1),
          #(finpartitionsWithCounts B c' (S \ insert m u)) *
            (a * c a * (a - 1)! * ∏ i ∈ B, (i ! ^ c' i * (c' i)!)) =
          ∑ u ∈ (S.erase m).powersetCard (a - 1),
            (a * c a) * ((a - 1)! * (#S - a)!) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.mem_powersetCard, Finset.subset_erase] at hu
        have hcard_u : #(S \ insert m u) = #S - a := by
          rw [Finset.card_sdiff_of_subset (Finset.insert_subset hm hu.1.1),
            Finset.card_insert_of_notMem hu.1.2, hu.2]
          omega
        calc
          #(finpartitionsWithCounts B c' (S \ insert m u)) *
              (a * c a * (a - 1)! * ∏ i ∈ B, (i ! ^ c' i * (c' i)!))
              = (a * c a) * ((a - 1)! * (#(finpartitionsWithCounts B c' (S \ insert m u)) *
                  ∏ i ∈ B, (i ! ^ c' i * (c' i)!))) := by ring
          _ = (a * c a) * ((a - 1)! * (#S - a)!) := by
            rw [card_finpartitionsWithCounts_mul hB K c' (S \ insert m u) hc'_sumK
              (hcard_u.trans hc'_sumN.symm), hcard_u]
      rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        Finset.card_erase_of_mem hm]
      have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : a - 1 ≤ #S - 1)
      rw [show #S - 1 - (a - 1) = #S - a by omega] at hchoose
      calc
        (#S - 1).choose (a - 1) * (a * c a * ((a - 1)! * (#S - a)!))
            = (a * c a) * ((#S - 1).choose (a - 1) * (a - 1)! * (#S - a)!) := by ring
        _ = (a * c a) * (#S - 1)! := by rw [hchoose]
    have hsub_sum : ∑ a ∈ B.filter (fun a ↦ 1 ≤ c a), a * c a * (#S - 1)! =
        ∑ a ∈ B, a * c a * (#S - 1)! :=
      Finset.sum_subset (Finset.filter_subset _ B) fun a haB hnot ↦ by
        rw [Finset.mem_filter, not_and] at hnot
        have : c a = 0 := by have := hnot haB; omega
        simp [this]
    rw [Finset.sum_congr rfl hinner, hsub_sum, ← Finset.sum_mul, ← hS]
    conv_rhs => rw [show #S = (#S - 1) + 1 by omega, Nat.factorial_succ]
    rw [show #S - 1 + 1 = #S by omega]

/-- The finite set of set partitions of $\{1, \dots, N\}$ having exactly $c_i$ blocks of
cardinality $i$ for each $i \in \{1, \dots, N\}$. -/
noncomputable def partitionsWithBlockCounts (N : ℕ) (c : ℕ → ℕ) :
    Finset (Finpartition (Finset.Icc 1 N)) := by
  classical
  exact Finset.univ.filter fun P : Finpartition (Finset.Icc 1 N) ↦
    ∀ i ∈ Finset.Icc 1 N, #(P.parts.filter fun s ↦ #s = i) = c i

@[simp]
theorem mem_partitionsWithBlockCounts {N : ℕ} {c : ℕ → ℕ}
    {P : Finpartition (Finset.Icc 1 N)} :
    P ∈ partitionsWithBlockCounts N c ↔
      ∀ i ∈ Finset.Icc 1 N, #(P.parts.filter fun s ↦ #s = i) = c i := by
  classical
  simp [partitionsWithBlockCounts]

/-- Whenever $\sum_{i=1}^N i c_i = N$, the number of set partitions of $\{1, \dots, N\}$ having
$c_i$ blocks of size $i$ for each $i \in \{1, \dots, N\}$ equals
$N! / \prod_{i=1}^N (i!^{c_i} c_i!)$. -/
theorem card_partitionsWithBlockCounts_of_sum {N : ℕ} {c : ℕ → ℕ}
    (hN : ∑ i ∈ Finset.Icc 1 N, i * c i = N) :
    #(partitionsWithBlockCounts N c) = N ! / ∏ i ∈ Finset.Icc 1 N, (i ! ^ c i * (c i)!) := by
  have heq_set : partitionsWithBlockCounts N c =
      finpartitionsWithCounts (Finset.Icc 1 N) c (Finset.Icc 1 N) := by
    ext P
    rw [mem_partitionsWithBlockCounts, mem_finpartitionsWithCounts]
    refine ⟨fun h ↦ ⟨fun t ht ↦ Finset.mem_Icc.mpr
      ⟨Finset.card_pos.mpr (P.nonempty_of_mem_parts ht), ?_⟩, h⟩, fun h ↦ h.2⟩
    simpa using Finset.card_le_card (P.subset ht)
  have hcard_icc : #(Finset.Icc 1 N) = N := by simp
  have hmul := card_finpartitionsWithCounts_mul
    (fun i hi ↦ (Finset.mem_Icc.mp hi).1) (∑ i ∈ Finset.Icc 1 N, c i) c (Finset.Icc 1 N) rfl
    (hcard_icc.trans hN.symm)
  rw [← heq_set, hcard_icc] at hmul
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 N, (i ! ^ c i * (c i)!) :=
    Finset.prod_pos fun i _ ↦ mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.factorial_pos _)
  exact (Nat.div_eq_of_eq_mul_left hprod_pos hmul.symm).symm

/-- For every partition multiplicity tuple $c \in \mathcal{P}_{N, K}$, the number of set
partitions of $\{1, \dots, N\}$ into $c_i$ blocks of size $i$ ($1 \le i \le N$) equals
$N! / \prod_{i=1}^N (i!^{c_i} c_i!)$. -/
theorem card_partitionsWithBlockCounts {N K : ℕ} {c : ℕ →₀ ℕ} (hc : c ∈ partitionTuples N K) :
    #(partitionsWithBlockCounts N c) = N ! / ∏ i ∈ Finset.Icc 1 N, (i ! ^ c i * (c i)!) :=
  card_partitionsWithBlockCounts_of_sum (mem_partitionTuples.mp hc).2.2

end SetPartitionCount

end Papers.arxiv_2304_11471

end
