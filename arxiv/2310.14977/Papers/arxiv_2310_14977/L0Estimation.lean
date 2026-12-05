module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingyu Wang, "Probabilistic Counting in
   Generalized Turnstile Models", arXiv:2310.14977, https://arxiv.org/abs/2310.14977. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2310_14977.Turnstile
import CslibFrontier.Foundations.Data.Nat.Totient
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin

/-!
# Applications of $\mathbb{F}_p$-PCSA to $L_0$-Estimation in the Turnstile Model

This module formalizes Section 3 of Dingyu Wang, *Probabilistic Counting in Generalized Turnstile
Models* (`arXiv:2310.14977`, `main.tex:617-711`):

* `modPrimeHammingNorm_eq_hammingNorm_of_linfNorm_lt` (§3.2.1, `main.tex:645-646`): if
  $\|x\|_\infty < p$, then $\|x\|_0 = \|x\|_{0;\mathbb{F}_p}$.
* `smallestPrimes` and `thm_random_p` (`thm:random_p`, `main.tex:621-637`): uniformly sampling a
  prime $P$ from the smallest $K \ge \frac{10 \log_2 \|x\|_\infty}{\epsilon}$ primes satisfies
  $\|x\|_0 \ge \|x\|_{0;\mathbb{F}_P}$ and
  $\mathbb{P}(\|x\|_0 - \|x\|_{0;\mathbb{F}_P} > \epsilon \|x\|_0) \le 1/10$.
* `thm_avg_p` (`thm:avg_p`, `main.tex:651-677`) and its $\gamma \in (0, 1)$ generalization
  `thm_avg_p_pow` (Remark at `main.tex:681-684`): uniformly sampling $P$ from $K \ge 10/\epsilon$
  distinct primes all $\ge \|x\|_1 / \|x\|_0$ achieves the same guarantee.
* `massDiscount` and `thm_mass_discount` (§3.3, `main.tex:687-709`): the $(\epsilon/2)$-mass
  discount reduction, showing that ignoring the top $\lfloor \epsilon \|x\|_0 / 2 \rfloor$ largest
  nonzero entries preserves the $1/10$ error bound at error parameter $\epsilon$.
-/

public section

namespace Papers.arxiv_2310_14977

open MeasureTheory
open scoped ENNReal

/-! ### Exact Agreement for Small Maximum Frequency (§3.2.1) -/

section SmallMaxFreq

/-- If $\|x\|_\infty < p$, then no nonzero entry of $x$ is divisible by $p$, so
$\|x\|_{0;\mathbb{F}_p} = \|x\|_0$ (`main.tex:645-646`). -/
theorem modPrimeHammingNorm_eq_hammingNorm_of_linfNorm_lt {U : Type*} [Fintype U]
    (x : U → ℤ) {p : ℕ} (hp : linfNorm x < p) :
    modPrimeHammingNorm x p = hammingNorm x := by
  classical
  rw [modPrimeHammingNorm_eq_card_not_dvd, hammingNorm_eq_card_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hndvd h0
    exact hndvd (h0 ▸ dvd_zero _)
  · intro hne hdvd
    have hpos : 0 < (x v).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
    have hdvd_nat : p ∣ (x v).natAbs := Int.natCast_dvd.mp hdvd
    have hle : p ≤ (x v).natAbs := Nat.le_of_dvd hpos hdvd_nat
    exact absurd (hle.trans (natAbs_le_linfNorm x v)) (not_le_of_gt hp)

end SmallMaxFreq

/-! ### Theorem 3: Random Prime Selection Matching KNW-$L_0$ (`thm:random_p`) -/

section RandomPrime

/-- The finite set of the smallest `K` prime numbers, constructed via `Nat.nth Nat.Prime`. -/
noncomputable def smallestPrimes (K : ℕ) : Finset ℕ :=
  (Finset.range K).image (Nat.nth Nat.Prime)

theorem mem_smallestPrimes_prime {K p : ℕ} (hp : p ∈ smallestPrimes K) : p.Prime := by
  unfold smallestPrimes at hp
  rw [Finset.mem_image] at hp
  obtain ⟨i, _, rfl⟩ := hp
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem card_smallestPrimes (K : ℕ) : (smallestPrimes K).card = K := by
  unfold smallestPrimes
  rw [Finset.card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective,
    Finset.card_range]

theorem smallestPrimes_nonempty {K : ℕ} (hK : 0 < K) : (smallestPrimes K).Nonempty := by
  rw [← Finset.card_pos, card_smallestPrimes]
  exact hK

private lemma uniformOfFinset_real_apply (S : Finset ℕ) (hS : S.Nonempty) (A : Set ℕ)
    [DecidablePred (· ∈ A)] :
    (Measure.uniformOfFinset S).real A =
      ((S.filter (fun p ↦ p ∈ A)).card : ℝ) / (S.card : ℝ) := by
  classical
  rw [Measure.real, Measure.uniformOfFinset_apply]
  have hS0 : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 2
  congr 1
  ext p
  simp

private lemma nat_log_two_le_logb {m : ℕ} (hm : 0 < m) :
    (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 m : ℝ) ≤ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hm)]
  exact hpow

/-- General balls-and-bins bound for Theorem 3 (`thm:random_p`, `main.tex:621-637`):
if `S` is any nonempty finite set of primes with $|S| \ge \frac{10 \log_2 \|x\|_\infty}{\epsilon}$
and $P$ is drawn uniformly from `S`, then $\|x\|_0 \ge \|x\|_{0;\mathbb{F}_P}$ for all $p \in S$
and $\mathbb{P}(\|x\|_0 - \|x\|_{0;\mathbb{F}_P} > \epsilon \|x\|_0) \le 1/10$. -/
theorem thm_random_p_of_finset {U : Type*} [Fintype U] (x : U → ℤ) {ε : ℝ} (hε : 0 < ε)
    (S : Finset ℕ) (hS_ne : S.Nonempty) (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_card : 10 * Real.logb 2 (linfNorm x : ℝ) / ε ≤ (S.card : ℝ)) :
    (∀ p ∈ S, modPrimeHammingNorm x p ≤ hammingNorm x) ∧
    (Measure.uniformOfFinset S).real
      {p | ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) > ε * (hammingNorm x : ℝ)} ≤
      1 / 10 := by
  classical
  refine ⟨fun p _ ↦ modPrimeHammingNorm_le_hammingNorm x p, ?_⟩
  rw [uniformOfFinset_real_apply S hS_ne]
  have hfilter :
      S.filter (fun p ↦ p ∈ {p | ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) >
        ε * (hammingNorm x : ℝ)}) =
      S.filter (fun p ↦
        ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) > ε * (hammingNorm x : ℝ)) := by
    ext p; simp
  rw [hfilter]
  set bad := S.filter (fun p ↦
    ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) > ε * (hammingNorm x : ℝ))
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  by_cases hx0 : hammingNorm x = 0
  · have hbad : bad = ∅ := by
      ext p
      simp only [bad, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro _
      simp [hx0]
    rw [hbad, Finset.card_empty, Nat.cast_zero, zero_div]
    norm_num
  · have hτ_pos : (0 : ℝ) < (hammingNorm x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx0)
    obtain ⟨v₀, hv₀⟩ := hammingNorm_pos_iff.mp (Nat.pos_of_ne_zero hx0)
    have hlinf_pos : 0 < linfNorm x :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hv₀)) (natAbs_le_linfNorm x v₀)
    -- Double-counting balls and bins: ∑_{p ∈ S} y_p ≤ ‖x‖₀ * Nat.log 2 ‖x‖_∞.
    set supp := Finset.univ.filter (fun v : U ↦ x v ≠ 0)
    have hsum_balls :
        ∑ p ∈ S, (hammingNorm x - modPrimeHammingNorm x p) ≤
          hammingNorm x * Nat.log 2 (linfNorm x) := by
      have hswap :
          ∑ p ∈ S, (hammingNorm x - modPrimeHammingNorm x p) =
            ∑ v ∈ supp, (S.filter (fun p : ℕ ↦ (p : ℤ) ∣ x v)).card := by
        simp_rw [hammingNorm_sub_modPrimeHammingNorm]
        calc
          ∑ p ∈ S, (Finset.univ.filter (fun v : U ↦ x v ≠ 0 ∧ (p : ℤ) ∣ x v)).card
              = ∑ p ∈ S, ∑ v ∈ supp, if (p : ℤ) ∣ x v then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
              mul_one]
            congr 1
            ext v
            simp [supp]
          _ = ∑ v ∈ supp, ∑ p ∈ S, if (p : ℤ) ∣ x v then 1 else 0 := Finset.sum_comm
          _ = ∑ v ∈ supp, (S.filter (fun p : ℕ ↦ (p : ℤ) ∣ x v)).card := by
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.card_filter]
      rw [hswap]
      calc
        ∑ v ∈ supp, (S.filter (fun p : ℕ ↦ (p : ℤ) ∣ x v)).card
            ≤ ∑ _v ∈ supp, Nat.log 2 (linfNorm x) := by
          apply Finset.sum_le_sum
          intro v hv
          have hvne : x v ≠ 0 := (Finset.mem_filter.mp hv).2
          have hsub : S.filter (fun p : ℕ ↦ (p : ℤ) ∣ x v) ⊆ (x v).natAbs.primeFactors := by
            intro p hp
            rw [Finset.mem_filter] at hp
            rw [Nat.mem_primeFactors]
            exact ⟨hS_prime p hp.1, Int.natCast_dvd.mp hp.2, Int.natAbs_ne_zero.mpr hvne⟩
          calc
            (S.filter (fun p : ℕ ↦ (p : ℤ) ∣ x v)).card
                ≤ (x v).natAbs.primeFactors.card := Finset.card_le_card hsub
            _ ≤ Nat.log 2 (x v).natAbs := Nat.card_primeFactors_le_log (x v).natAbs
            _ ≤ Nat.log 2 (linfNorm x) := Nat.log_mono_right (natAbs_le_linfNorm x v)
        _ = supp.card * Nat.log 2 (linfNorm x) := by simp
        _ = hammingNorm x * Nat.log 2 (linfNorm x) := by
          rw [hammingNorm_eq_card_filter]
    -- Markov bound on the number of bad primes.
    have hbad_le : (bad.card : ℝ) * (ε * (hammingNorm x : ℝ)) ≤
        (hammingNorm x : ℝ) * Real.logb 2 (linfNorm x : ℝ) := by
      calc
        (bad.card : ℝ) * (ε * (hammingNorm x : ℝ))
            = ∑ _p ∈ bad, ε * (hammingNorm x : ℝ) := by simp
        _ ≤ ∑ p ∈ bad, ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact le_of_lt (Finset.mem_filter.mp hp).2
        _ ≤ ∑ p ∈ S, ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _
          exact Nat.cast_nonneg _
        _ = ((∑ p ∈ S, (hammingNorm x - modPrimeHammingNorm x p) : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
        _ ≤ ((hammingNorm x * Nat.log 2 (linfNorm x) : ℕ) : ℝ) := by exact_mod_cast hsum_balls
        _ = (hammingNorm x : ℝ) * (Nat.log 2 (linfNorm x) : ℝ) := by rw [Nat.cast_mul]
        _ ≤ (hammingNorm x : ℝ) * Real.logb 2 (linfNorm x : ℝ) :=
          mul_le_mul_of_nonneg_left (nat_log_two_le_logb hlinf_pos) hτ_pos.le
    have hbad_bound : (bad.card : ℝ) ≤ Real.logb 2 (linfNorm x : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      have : (bad.card : ℝ) * ε * (hammingNorm x : ℝ) ≤
          Real.logb 2 (linfNorm x : ℝ) * (hammingNorm x : ℝ) := by linarith
      exact le_of_mul_le_mul_right this hτ_pos
    rw [div_le_iff₀ hS_pos]
    calc
      (bad.card : ℝ) ≤ Real.logb 2 (linfNorm x : ℝ) / ε := hbad_bound
      _ = (1 / 10 : ℝ) * (10 * Real.logb 2 (linfNorm x : ℝ) / ε) := by ring
      _ ≤ (1 / 10 : ℝ) * (S.card : ℝ) := mul_le_mul_of_nonneg_left hS_card (by norm_num)

/-- **Theorem 3** (`thm:random_p`, `main.tex:621-637`):
Let $\epsilon > 0$ and let $P$ be drawn uniformly from the set `smallestPrimes K` of the smallest
$K \ge \max(1, 10 \log_2 \|x\|_\infty / \epsilon)$ primes. Then for any $x \in \mathbb{Z}^U$,
$\|x\|_0 \ge \|x\|_{0;\mathbb{F}_P}$ and
$\mathbb{P}(\|x\|_0 - \|x\|_{0;\mathbb{F}_P} > \epsilon \|x\|_0) \le 1/10$. -/
theorem thm_random_p {U : Type*} [Fintype U] (x : U → ℤ) {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (hK_pos : 0 < K) (hK : 10 * Real.logb 2 (linfNorm x : ℝ) / ε ≤ (K : ℝ)) :
    (∀ p ∈ smallestPrimes K, modPrimeHammingNorm x p ≤ hammingNorm x) ∧
    (Measure.uniformOfFinset (smallestPrimes K)).real
      {p | ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) > ε * (hammingNorm x : ℝ)} ≤
      1 / 10 :=
  thm_random_p_of_finset x hε (smallestPrimes K) (smallestPrimes_nonempty hK_pos)
    (fun _ hp ↦ mem_smallestPrimes_prime hp) (by rw [card_smallestPrimes]; exact hK)

end RandomPrime

/-! ### Theorem 4: Average-Frequency Prime Selection (`thm:avg_p`) and $\gamma$-Moment Remark -/

section AvgPrime

private lemma finset_prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {m : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ m) :
    (∏ p ∈ S, p) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a t)
    have ha_dvd : a ∣ m := hdvd a (Finset.mem_insert_self a t)
    have ht_dvd : (∏ p ∈ t, p) ∣ m :=
      ih (fun p hp ↦ hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_prime : p.Prime := hprime p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h ↦ hat (h ▸ hp)
      exact (Nat.coprime_primes ha_prime hp_prime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd

/-- Generalized Theorem 4 (Remark at `main.tex:681-684`): for any $\gamma > 0$, if $S$ is a set of
$K \ge 10/\epsilon$ distinct primes with $\min S \ge (\frac{1}{\|x\|_0} \sum_{x_v \ne 0}
|x_v|^\gamma)^{1/\gamma}$, then a uniformly random prime $P \in S$ satisfies
$\|x\|_0 \ge \|x\|_{0;\mathbb{F}_P}$ and
$\mathbb{P}(\|x\|_0 - \|x\|_{0;\mathbb{F}_P} > \epsilon \|x\|_0) \le 1/10$. -/
theorem thm_avg_p_pow {U : Type*} [Fintype U] (x : U → ℤ) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (S : Finset ℕ) (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_card : 10 / ε ≤ (S.card : ℝ))
    (hS_min : ∀ p ∈ S,
      ((∑ v ∈ Finset.univ.filter (fun v : U ↦ x v ≠ 0), ((x v).natAbs : ℝ) ^ γ) /
        (hammingNorm x : ℝ)) ^ γ⁻¹ ≤ (p : ℝ)) :
    (∀ p ∈ S, modPrimeHammingNorm x p ≤ hammingNorm x) ∧
    (Measure.uniformOfFinset S).real
      {p | ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) > ε * (hammingNorm x : ℝ)} ≤
      1 / 10 := by
  classical
  have hS_pos_real : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hS_card
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hS_pos_real)
  refine ⟨fun p _ ↦ modPrimeHammingNorm_le_hammingNorm x p, ?_⟩
  rw [uniformOfFinset_real_apply S hS_ne]
  have hfilter :
      S.filter (fun p ↦ p ∈ {p | ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) >
        ε * (hammingNorm x : ℝ)}) =
      S.filter (fun p ↦
        ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) > ε * (hammingNorm x : ℝ)) := by
    ext p; simp
  rw [hfilter]
  set bad := S.filter (fun p ↦
    ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) > ε * (hammingNorm x : ℝ))
  by_cases hx0 : hammingNorm x = 0
  · have hbad : bad = ∅ := by
      ext p
      simp only [bad, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro _
      simp [hx0]
    rw [hbad, Finset.card_empty, Nat.cast_zero, zero_div]
    norm_num
  · set supp := Finset.univ.filter (fun v : U ↦ x v ≠ 0)
    have hsupp_card : supp.card = hammingNorm x := (hammingNorm_eq_card_filter x).symm
    have hτ_pos : (0 : ℝ) < (hammingNorm x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx0)
    let pMin : ℕ := S.min' hS_ne
    have hpMin_mem : pMin ∈ S := Finset.min'_mem S hS_ne
    have hpMin_prime : pMin.Prime := hS_prime pMin hpMin_mem
    have hpMin_gt_one : (1 : ℝ) < (pMin : ℝ) := by exact_mod_cast hpMin_prime.one_lt
    -- Product of distinct prime divisors: p_*^(∑ y_p) ≤ ∏_{v ∈ supp} |x_v|.
    have hprod_le :
        pMin ^ (∑ p ∈ S, (hammingNorm x - modPrimeHammingNorm x p)) ≤
          ∏ v ∈ supp, (x v).natAbs := by
      have hpow_le :
          pMin ^ (∑ p ∈ S, (hammingNorm x - modPrimeHammingNorm x p)) ≤
            ∏ p ∈ S, p ^ (hammingNorm x - modPrimeHammingNorm x p) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_le_prod
        intro p hp
        exact Nat.pow_le_pow_left (Finset.min'_le S p hp) _
      have hprod_eq :
          ∏ p ∈ S, p ^ (hammingNorm x - modPrimeHammingNorm x p) =
            ∏ v ∈ supp, ∏ p ∈ S.filter (fun p : ℕ ↦ (p : ℤ) ∣ x v), p := by
        simp_rw [hammingNorm_sub_modPrimeHammingNorm]
        calc
          ∏ p ∈ S, p ^ (Finset.univ.filter (fun v : U ↦ x v ≠ 0 ∧ (p : ℤ) ∣ x v)).card
              = ∏ p ∈ S, ∏ v ∈ supp, if (p : ℤ) ∣ x v then p else 1 := by
            apply Finset.prod_congr rfl
            intro p _
            rw [← Finset.prod_filter]
            have hf : supp.filter (fun v : U ↦ (p : ℤ) ∣ x v) =
                Finset.univ.filter (fun v : U ↦ x v ≠ 0 ∧ (p : ℤ) ∣ x v) := by
              ext v; simp [supp]
            rw [hf, Finset.prod_const]
          _ = ∏ v ∈ supp, ∏ p ∈ S, if (p : ℤ) ∣ x v then p else 1 := Finset.prod_comm
          _ = ∏ v ∈ supp, ∏ p ∈ S.filter (fun p : ℕ ↦ (p : ℤ) ∣ x v), p := by
            apply Finset.prod_congr rfl
            intro v _
            rw [Finset.prod_filter]
      calc
        pMin ^ (∑ p ∈ S, (hammingNorm x - modPrimeHammingNorm x p))
            ≤ ∏ p ∈ S, p ^ (hammingNorm x - modPrimeHammingNorm x p) := hpow_le
        _ = ∏ v ∈ supp, ∏ p ∈ S.filter (fun p : ℕ ↦ (p : ℤ) ∣ x v), p := hprod_eq
        _ ≤ ∏ v ∈ supp, (x v).natAbs := by
          apply Finset.prod_le_prod
          intro v hv
          have hvne : x v ≠ 0 := (Finset.mem_filter.mp hv).2
          have hvpos : 0 < (x v).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hvne)
          apply Nat.le_of_dvd hvpos
          apply finset_prod_primes_dvd_of_forall_dvd
          · intro p hp; exact hS_prime p (Finset.mem_filter.mp hp).1
          · intro p hp; exact Int.natCast_dvd.mp (Finset.mem_filter.mp hp).2
    -- AM-GM inequality on {|x_v|^γ : v ∈ supp}.
    have hamgm :
        (∏ v ∈ supp, ((x v).natAbs : ℝ)) ^ (γ / (hammingNorm x : ℝ)) ≤
          (∑ v ∈ supp, ((x v).natAbs : ℝ) ^ γ) / (hammingNorm x : ℝ) := by
      have hw_nonneg : ∀ v ∈ supp, (0 : ℝ) ≤ (hammingNorm x : ℝ)⁻¹ := fun _ _ ↦ by positivity
      have hw_sum : ∑ _v ∈ supp, (hammingNorm x : ℝ)⁻¹ = 1 := by
        simp [hsupp_card, hτ_pos.ne']
      have hz_nonneg : ∀ v ∈ supp, (0 : ℝ) ≤ ((x v).natAbs : ℝ) ^ γ := fun _ _ ↦ by positivity
      have h := Real.geom_mean_le_arith_mean_weighted supp (fun _ ↦ (hammingNorm x : ℝ)⁻¹)
        (fun v ↦ ((x v).natAbs : ℝ) ^ γ) hw_nonneg hw_sum hz_nonneg
      have hlhs :
          ∏ v ∈ supp, (((x v).natAbs : ℝ) ^ γ) ^ (hammingNorm x : ℝ)⁻¹ =
            (∏ v ∈ supp, ((x v).natAbs : ℝ)) ^ (γ / (hammingNorm x : ℝ)) := by
        rw [← Real.finsetProd_rpow supp _ (fun v _ ↦ Nat.cast_nonneg _)]
        apply Finset.prod_congr rfl
        intro v _
        rw [← Real.rpow_mul (Nat.cast_nonneg _), div_eq_mul_inv]
      have hrhs :
          ∑ v ∈ supp, (hammingNorm x : ℝ)⁻¹ * ((x v).natAbs : ℝ) ^ γ =
            (∑ v ∈ supp, ((x v).natAbs : ℝ) ^ γ) / (hammingNorm x : ℝ) := by
        rw [← Finset.mul_sum, div_eq_inv_mul]
      rwa [hlhs, hrhs] at h
    -- Deduce ∑_{p ∈ S} y_p ≤ ‖x‖₀ from pMin ≥ ((∑ |x_v|^γ)/τ)^(1/γ).
    have hsum_le_τ :
        ((∑ p ∈ S, (hammingNorm x - modPrimeHammingNorm x p) : ℕ) : ℝ) ≤ (hammingNorm x : ℝ) := by
      have hprod_nonneg : (0 : ℝ) ≤ ∏ v ∈ supp, ((x v).natAbs : ℝ) :=
        Finset.prod_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
      have h1 :
          (pMin : ℝ) ^ (((∑ p ∈ S, (hammingNorm x - modPrimeHammingNorm x p) : ℕ) : ℝ) /
              (hammingNorm x : ℝ)) ≤
            (pMin : ℝ) ^ (1 : ℝ) := by
        calc
          (pMin : ℝ) ^ (((∑ p ∈ S, (hammingNorm x - modPrimeHammingNorm x p) : ℕ) : ℝ) /
              (hammingNorm x : ℝ))
              = ((pMin : ℝ) ^ (∑ p ∈ S, (hammingNorm x - modPrimeHammingNorm x p))) ^
                  (hammingNorm x : ℝ)⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
          _ ≤ (∏ v ∈ supp, ((x v).natAbs : ℝ)) ^ (hammingNorm x : ℝ)⁻¹ := by
            apply Real.rpow_le_rpow (by positivity) _ (by positivity)
            exact_mod_cast hprod_le
          _ = ((∏ v ∈ supp, ((x v).natAbs : ℝ)) ^ (γ / (hammingNorm x : ℝ))) ^ γ⁻¹ := by
            rw [← Real.rpow_mul hprod_nonneg]
            congr 1
            field_simp [hγ.ne']
          _ ≤ ((∑ v ∈ supp, ((x v).natAbs : ℝ) ^ γ) / (hammingNorm x : ℝ)) ^ γ⁻¹ :=
            Real.rpow_le_rpow (Real.rpow_nonneg hprod_nonneg _) hamgm (by positivity)
          _ ≤ (pMin : ℝ) := hS_min pMin hpMin_mem
          _ = (pMin : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      have hexp_le := (Real.rpow_le_rpow_left_iff hpMin_gt_one).mp h1
      exact (div_le_one hτ_pos).mp hexp_le
    -- Markov bound on the number of bad primes.
    have hbad_le : (bad.card : ℝ) * (ε * (hammingNorm x : ℝ)) ≤ (hammingNorm x : ℝ) := by
      calc
        (bad.card : ℝ) * (ε * (hammingNorm x : ℝ))
            = ∑ _p ∈ bad, ε * (hammingNorm x : ℝ) := by simp
        _ ≤ ∑ p ∈ bad, ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact le_of_lt (Finset.mem_filter.mp hp).2
        _ ≤ ∑ p ∈ S, ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _
          exact Nat.cast_nonneg _
        _ = ((∑ p ∈ S, (hammingNorm x - modPrimeHammingNorm x p) : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
        _ ≤ (hammingNorm x : ℝ) := hsum_le_τ
    have hbad_bound : (bad.card : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      have : (bad.card : ℝ) * ε * (hammingNorm x : ℝ) ≤ 1 * (hammingNorm x : ℝ) := by linarith
      exact le_of_mul_le_mul_right this hτ_pos
    rw [div_le_iff₀ hS_pos_real]
    calc
      (bad.card : ℝ) ≤ 1 / ε := hbad_bound
      _ = (1 / 10 : ℝ) * (10 / ε) := by ring
      _ ≤ (1 / 10 : ℝ) * (S.card : ℝ) := mul_le_mul_of_nonneg_left hS_card (by norm_num)

/-- **Theorem 4** (`thm:avg_p`, `main.tex:651-677`):
Let $\epsilon > 0$ and let $S$ be a set of $K \ge 10/\epsilon$ distinct primes such that
$\min S \ge \|x\|_1 / \|x\|_0$. If $P$ is drawn uniformly from $S$, then for any
$x \in \mathbb{Z}^U$, $\|x\|_0 \ge \|x\|_{0;\mathbb{F}_P}$ and
$\mathbb{P}(\|x\|_0 - \|x\|_{0;\mathbb{F}_P} > \epsilon \|x\|_0) \le 1/10$. -/
theorem thm_avg_p {U : Type*} [Fintype U] (x : U → ℤ) {ε : ℝ} (hε : 0 < ε)
    (S : Finset ℕ) (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_card : 10 / ε ≤ (S.card : ℝ))
    (hS_min : ∀ p ∈ S, (l1Norm x : ℝ) / (hammingNorm x : ℝ) ≤ (p : ℝ)) :
    (∀ p ∈ S, modPrimeHammingNorm x p ≤ hammingNorm x) ∧
    (Measure.uniformOfFinset S).real
      {p | ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) > ε * (hammingNorm x : ℝ)} ≤
      1 / 10 := by
  apply thm_avg_p_pow x hε zero_lt_one S hS_prime hS_card
  intro p hp
  have hsum : ∑ v ∈ Finset.univ.filter (fun v : U ↦ x v ≠ 0), ((x v).natAbs : ℝ) ^ (1 : ℝ) =
      (l1Norm x : ℝ) := by
    rw [l1Norm_eq_sum_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    exact Real.rpow_one _
  rw [hsum, inv_one, Real.rpow_one]
  exact hS_min p hp

end AvgPrime

/-! ### Section 3.3: $O(\epsilon)$-Mass Discount (`sec:discount`, `main.tex:686-709`) -/

section MassDiscount

/-- The $(\epsilon/2)$-mass discounted vector $x^{(\epsilon/2)}$ (`main.tex:689-692`) of a vector
`x : Fin n → ℤ` sorted in decreasing order of $|x_i|$ (using 1-based coordinate index `i + 1`):
entries with $i + 1 \le \epsilon \|x\|_0 / 2$ are zeroed out, and the rest are preserved. -/
noncomputable def massDiscount {n : ℕ} (x : Fin n → ℤ) (ε : ℝ) : Fin n → ℤ :=
  fun i ↦ if ((i : ℕ) + 1 : ℝ) ≤ ε * (hammingNorm x : ℝ) / 2 then 0 else x i

lemma modPrimeHammingNorm_massDiscount_le {n : ℕ} (x : Fin n → ℤ) (ε : ℝ) (p : ℕ) :
    modPrimeHammingNorm (massDiscount x ε) p ≤ modPrimeHammingNorm x p := by
  classical
  rw [modPrimeHammingNorm_eq_card_not_dvd, modPrimeHammingNorm_eq_card_not_dvd]
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hndvd : ¬((p : ℤ) ∣ massDiscount x ε i) := hi.2
  unfold massDiscount at hndvd
  split_ifs at hndvd with hle
  · exact absurd (dvd_zero _) hndvd
  · exact hndvd

lemma hammingNorm_massDiscount_le {n : ℕ} (x : Fin n → ℤ) (ε : ℝ) :
    hammingNorm (massDiscount x ε) ≤ hammingNorm x := by
  classical
  rw [hammingNorm_eq_card_filter, hammingNorm_eq_card_filter]
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hne : massDiscount x ε i ≠ 0 := hi.2
  unfold massDiscount at hne
  split_ifs at hne with hle
  · exact absurd rfl hne
  · exact hne

lemma hammingNorm_sub_massDiscount_le {n : ℕ} (x : Fin n → ℤ) {ε : ℝ} (hε : 0 ≤ ε) :
    ((hammingNorm x - hammingNorm (massDiscount x ε) : ℕ) : ℝ) ≤
      ε * (hammingNorm x : ℝ) / 2 := by
  classical
  set Sx := Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)
  set Sd := Finset.univ.filter (fun i : Fin n ↦ massDiscount x ε i ≠ 0)
  have hsub : Sd ⊆ Sx := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hne : massDiscount x ε i ≠ 0 := hi.2
    unfold massDiscount at hne
    split_ifs at hne with hle
    · exact absurd rfl hne
    · exact hne
  have hcard_diff :
      hammingNorm x - hammingNorm (massDiscount x ε) = (Sx \ Sd).card := by
    rw [hammingNorm_eq_card_filter, hammingNorm_eq_card_filter, Finset.card_sdiff_of_subset hsub]
  rw [hcard_diff]
  set m : ℕ := Nat.floor (ε * (hammingNorm x : ℝ) / 2)
  have hdiff_sub : Sx \ Sd ⊆ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m) := by
    intro i hi
    rw [Finset.mem_sdiff] at hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi.1).2
    have hdi : ¬(massDiscount x ε i ≠ 0) :=
      fun h ↦ hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hle : ((i : ℕ) + 1 : ℝ) ≤ ε * (hammingNorm x : ℝ) / 2 := by
      by_contra hgt
      apply hdi
      unfold massDiscount
      simp only [hgt, ↓reduceIte]
      exact hxi
    have hnat : (i : ℕ) + 1 ≤ m := Nat.le_floor (by exact_mod_cast hle)
    omega
  have hcard_le : (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)).card ≤ m := by
    have hinj : Set.InjOn (fun i : Fin n ↦ (i : ℕ))
        (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m) : Set (Fin n)) :=
      fun _ _ _ _ h ↦ Fin.ext h
    have himg : (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)).image (fun i : Fin n ↦ (i : ℕ))
        ⊆ Finset.range m := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨i, hi, rfl⟩ := hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    calc
      (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)).card
          = ((Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)).image
              (fun i : Fin n ↦ (i : ℕ))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range m).card := Finset.card_le_card himg
      _ = m := Finset.card_range m
  have hle_m : ((Sx \ Sd).card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_card hdiff_sub).trans hcard_le
  exact hle_m.trans (Nat.floor_le (by positivity))

/-- Pointwise event inclusion for the $(\epsilon/2)$-mass discount theorem (`main.tex:701-708`):
for any `x : Fin n → ℤ`, `ε ≥ 0`, and `p : ℕ`, if
$\|x\|_0 - \|x\|_{0;\mathbb{F}_p} > \epsilon \|x\|_0$, then
$\|x^{(\epsilon/2)}\|_0 - \|x^{(\epsilon/2)}\|_{0;\mathbb{F}_p} >
\frac{\epsilon}{2} \|x^{(\epsilon/2)}\|_0$. -/
theorem massDiscount_event_subset {n : ℕ} (x : Fin n → ℤ) {ε : ℝ} (hε : 0 ≤ ε) (p : ℕ)
    (hgt : ((hammingNorm x - modPrimeHammingNorm x p : ℕ) : ℝ) > ε * (hammingNorm x : ℝ)) :
    ((hammingNorm (massDiscount x ε) - modPrimeHammingNorm (massDiscount x ε) p : ℕ) : ℝ) >
      (ε / 2) * (hammingNorm (massDiscount x ε) : ℝ) := by
  have hle_x : modPrimeHammingNorm x p ≤ hammingNorm x := modPrimeHammingNorm_le_hammingNorm x p
  have hle_d : modPrimeHammingNorm (massDiscount x ε) p ≤ hammingNorm (massDiscount x ε) :=
    modPrimeHammingNorm_le_hammingNorm (massDiscount x ε) p
  have hd_le_x : hammingNorm (massDiscount x ε) ≤ hammingNorm x := hammingNorm_massDiscount_le x ε
  have hmod_le : modPrimeHammingNorm (massDiscount x ε) p ≤ modPrimeHammingNorm x p :=
    modPrimeHammingNorm_massDiscount_le x ε p
  have hdiff := hammingNorm_sub_massDiscount_le x hε
  rw [Nat.cast_sub hle_x] at hgt
  rw [Nat.cast_sub hd_le_x] at hdiff
  rw [Nat.cast_sub hle_d]
  have hmod_le' : (modPrimeHammingNorm (massDiscount x ε) p : ℝ) ≤ (modPrimeHammingNorm x p : ℝ) :=
    Nat.cast_le.mpr hmod_le
  have hd_le_x' : (hammingNorm (massDiscount x ε) : ℝ) ≤ (hammingNorm x : ℝ) :=
    Nat.cast_le.mpr hd_le_x
  have hε_mul : (ε / 2) * (hammingNorm (massDiscount x ε) : ℝ) ≤ (ε / 2) * (hammingNorm x : ℝ) :=
    mul_le_mul_of_nonneg_left hd_le_x' (by linarith)
  linarith

/-- **Section 3.3 Theorem ($O(\epsilon)$-Mass Discount)** (`main.tex:687-709`):
Given $x \in \mathbb{Z}^n$ (sorted in decreasing order of $|x_i|$, though the reduction holds for
any ordering) and $\epsilon \ge 0$, for any random prime $P$ on a probability space $(\Omega, \mu)$
such that
$\mathbb{P}(\|x^{(\epsilon/2)}\|_0 - \|x^{(\epsilon/2)}\|_{0;\mathbb{F}_P} >
\frac{\epsilon}{2} \|x^{(\epsilon/2)}\|_0) \le \frac{1}{10}$, we have
$\mathbb{P}(\|x\|_0 - \|x\|_{0;\mathbb{F}_P} > \epsilon \|x\|_0) \le \frac{1}{10}$. -/
theorem thm_mass_discount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → ℤ) {ε : ℝ} (hε : 0 ≤ ε)
    (P : Ω → ℕ)
    (hP : μ.real {ω | ((hammingNorm (massDiscount x ε) -
        modPrimeHammingNorm (massDiscount x ε) (P ω) : ℕ) : ℝ) >
        (ε / 2) * (hammingNorm (massDiscount x ε) : ℝ)} ≤ 1 / 10) :
    μ.real {ω | ((hammingNorm x - modPrimeHammingNorm x (P ω) : ℕ) : ℝ) >
        ε * (hammingNorm x : ℝ)} ≤ 1 / 10 := by
  have hsub :
      {ω | ((hammingNorm x - modPrimeHammingNorm x (P ω) : ℕ) : ℝ) > ε * (hammingNorm x : ℝ)} ⊆
      {ω | ((hammingNorm (massDiscount x ε) -
        modPrimeHammingNorm (massDiscount x ε) (P ω) : ℕ) : ℝ) >
        (ε / 2) * (hammingNorm (massDiscount x ε) : ℝ)} :=
    fun ω hω ↦ massDiscount_event_subset x hε (P ω) hω
  exact (measureReal_mono hsub).trans hP

end MassDiscount

end Papers.arxiv_2310_14977
