module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis H. Gallardo, Olivier Rahavandrainy,
   "On odd perfect numbers of special forms", arXiv:2304.04109v1,
   https://arxiv.org/abs/2304.04109. Original paper copyright (c) 2023 Luis H. Gallardo,
   Olivier Rahavandrainy, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2304_04109.CyclotomicGoodPrimes
public import TauCeti.Data.Nat.ExactDivisor

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddEulerFactor
import PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.CyclotomicThree
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_04109.OddPerfectTools
import Papers.arxiv_2304_04109.SquarefreeOddPerfect

/-!
# Main Theorems on Odd Perfect Numbers of Special Forms (Section 4)

Formalizes the main theorems and closing proposition of Section 4 of L. H. Gallardo and
O. Rahavandrainy, *On odd perfect numbers of special forms*, `arXiv:2304.04109v1`
(*Aportaciones Matemáticas Investigación* 20, 2011, 109–115):

- `Papers.arxiv_2304_04109.theorem_1_2_a`: Theorem 1.2(a) (`main.tex:255–260`, Section 4),
  proving unconditionally under standard Lean axioms that there is no odd perfect number of the
  form $n = 5^{\alpha} 3^{2b} \prod_{q \in s} q^{6k(q)+2}$ where all $q \in s$ are primes $> 5$
  and at least one $q \in s$ is good.
- `Papers.arxiv_2304_04109.theorem_1_2_b`: Theorem 1.2(b) (`main.tex:261–266`, Section 4),
  proving unconditionally under standard Lean axioms that there is no perfect number of the form
  $n = 5^{\alpha} 3^{2b} \prod_{q \in s} q^{6k(q)+2}$ where all $q \in s$ are primes $> 5$ and
  at least one $q \in s$ satisfies $q \le 157$.
- `Papers.arxiv_2304_04109.theorem_1_2_c`: Theorem 1.2(c) (`main.tex:267–273`, Section 4),
  proving conditionally on Conjecture 1.4 (`AllPrimesGtSevenGood`, i.e.
  `Nat.CyclotomicThreeGoodConjecture`) that there is no odd perfect number of the form
  $n = 5^{\alpha} 3^{2b} \prod_{q \in s} q^{6k(q)+2}$ where all $q \in s$ are primes $> 5$.
- `Papers.arxiv_2304_04109.proposition_4_1`: Proposition 4.1 (`main.tex:379–391`, Section 4),
  proving unconditionally under standard Lean axioms that if $n$ is an odd perfect number with
  $15 \mid n$, $5^{\alpha} \parallel n$, $3^{2b} \parallel n$, $\alpha, b > 0$, and
  $3 \mid (\alpha + 1)(2b + 1)$, then $n$ has a good prime divisor ($31$ or $13$).

## Source correspondence

- `main.tex` (`arXiv:2304.04109v1`):
  - Theorem 1.2(a)–(c) (`main.tex:252–274`) and Section 4 (`main.tex:371–376`):
    `theorem_1_2_a`, `theorem_1_2_b`, `theorem_1_2_c`
  - Proposition 4.1 (`main.tex:379–395`): `proposition_4_1`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04109

open Finset
open scoped ArithmeticFunction.sigma TauCeti.ExactDivisor

/-- Theorem 1.2(a) (`main.tex:255–260`, Section 4): there is no odd perfect number of the form
$n = 5^{\alpha} 3^{2b} \prod_{q \in s} q^{6k(q)+2}$ where every $q \in s$ is a prime exceeding $5$
and at least one $q \in s$ is good. -/
theorem theorem_1_2_a {n α b : ℕ} {s : Finset ℕ} {k : ℕ → ℕ}
    (ho : Odd n) (hp : n.Perfect)
    (hs_pr : ∀ q ∈ s, q.Prime) (hs_gt5 : ∀ q ∈ s, 5 < q)
    (hn : n = 5 ^ α * 3 ^ (2 * b) * ∏ q ∈ s, q ^ (6 * k q + 2))
    (hgood : ∃ q ∈ s, IsGoodPrime q) : False := by
  have hn0 : n ≠ 0 := hp.2.ne'
  have h5_not_s : 5 ∉ s := fun h5 ↦ by have := hs_gt5 5 h5; omega
  have h3_not_s : 3 ∉ s := fun h3 ↦ by have := hs_gt5 3 h3; omega
  have hα_pos : 1 ≤ α := by
    by_contra! hα0
    interval_cases α
    have hsq : IsSquare n := by
      refine ⟨3 ^ b * ∏ q ∈ s, q ^ (3 * k q + 1), ?_⟩
      rw [hn, pow_zero, one_mul]
      have hprod : (∏ q ∈ s, q ^ (3 * k q + 1)) * ∏ q ∈ s, q ^ (3 * k q + 1) =
          ∏ q ∈ s, q ^ (6 * k q + 2) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [← pow_add]
        congr 1; omega
      calc
        3 ^ (2 * b) * ∏ q ∈ s, q ^ (6 * k q + 2)
            = (3 ^ b * 3 ^ b) * ((∏ q ∈ s, q ^ (3 * k q + 1)) * ∏ q ∈ s, q ^ (3 * k q + 1)) := by
              rw [hprod, ← pow_add, show b + b = 2 * b by omega]
        _ = (3 ^ b * ∏ q ∈ s, q ^ (3 * k q + 1)) * (3 ^ b * ∏ q ∈ s, q ^ (3 * k q + 1)) := by
              ring
    obtain ⟨m, hm⟩ := hsq
    have hfac_even : Even (n.factorization n.eulerSpecialPrime) := by
      rw [hm, Nat.factorization_mul (by rintro rfl; simp [hn0] at hm)
        (by rintro rfl; simp [hn0] at hm), Finsupp.add_apply]
      exact Even.add_self _
    exact (Nat.not_even_iff_odd.mpr (hp.odd_factorization_eulerSpecialPrime ho)) hfac_even
  have hb_pos : 1 ≤ b := by
    by_contra! hb0
    interval_cases b
    have hn' : n = 5 ^ α * ∏ q ∈ s, q ^ (2 * (3 * k q + 1)) := by
      rw [hn, mul_zero, pow_zero, mul_one]
      congr 1
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      congr 1; omega
    exact lemma_2_3 (e := fun q ↦ 3 * k q + 1) ho hp Nat.prime_five h5_not_s hs_pr
      (fun q _ ↦ by omega) hn'
  have h15_dvd : 15 ∣ n := by
    rw [hn]
    have h5 : 5 ∣ 5 ^ α := dvd_pow_self 5 (by omega)
    have h3 : 3 ∣ 3 ^ (2 * b) := dvd_pow_self 3 (by omega)
    exact (by decide : (15 : ℕ) = 5 * 3) ▸
      dvd_mul_of_dvd_left (mul_dvd_mul h5 h3) _
  have hn_pf : n.primeFactors = insert 5 (insert 3 s) := by
    have hprod_ne : (∏ q ∈ s, q ^ (6 * k q + 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hs_pr q hq).ne_zero
    have hs_pf : (∏ q ∈ s, q ^ (6 * k q + 2)).primeFactors = s := by
      ext r
      refine ⟨fun hr ↦ ?_, fun hrs ↦ Nat.mem_primeFactors.mpr ⟨hs_pr r hrs,
        (dvd_pow_self r (by omega)).trans (Finset.dvd_prod_of_mem (fun q ↦ q ^ (6 * k q + 2)) hrs),
        hprod_ne⟩⟩
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ ∏ q ∈ s, q ^ (6 * k q + 2) := Nat.dvd_of_mem_primeFactors hr
      have hr_ex : ∃ q ∈ s, r ∣ q ^ (6 * k q + 2) := by
        clear hs_pr hs_gt5 hn hgood h5_not_s h3_not_s hprod_ne hr
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty] at hr_dvd
          exact absurd hr_dvd (Nat.Prime.not_dvd_one hr_pr)
        | insert a s ha ih =>
          rw [Finset.prod_insert ha] at hr_dvd
          rcases hr_pr.dvd_mul.mp hr_dvd with hra | hrs'
          · exact ⟨a, Finset.mem_insert_self a s, hra⟩
          · obtain ⟨q, hq, hqd⟩ := ih hrs'
            exact ⟨q, Finset.mem_insert_of_mem hq, hqd⟩
      obtain ⟨q, hqs, hq_dvd⟩ := hr_ex
      have hrq : r = q :=
        (Nat.prime_dvd_prime_iff_eq hr_pr (hs_pr q hqs)).mp (hr_pr.dvd_of_dvd_pow hq_dvd)
      rwa [hrq]
    rw [hn,
      Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero α (by decide)) (pow_ne_zero _ (by decide)))
        hprod_ne,
      Nat.primeFactors_mul (pow_ne_zero α (by decide)) (pow_ne_zero _ (by decide)),
      Nat.primeFactors_prime_pow (by omega) Nat.prime_five,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_three, hs_pf]
    ext x
    simp
  have hcyc_dvd_n : ∀ q ∈ s, q ^ 2 + q + 1 ∣ n := by
    intro q hq
    have hcyc_sig : q ^ 2 + q + 1 ∣ σ 1 (q ^ (6 * k q + 2)) := by
      rw [← PaperLib.Nat.cyclotomicEval_three]
      exact PaperLib.Nat.cyclotomicEval_three_dvd_sigma_one_prime_pow (hs_pr q hq)
        ⟨2 * k q + 1, by omega⟩
    have hcop_q5 : (q ^ (6 * k q + 2)).Coprime (5 ^ α) :=
      (Nat.prime_five.coprime_iff_not_dvd.mpr fun hd ↦ h5_not_s
        (((Nat.prime_dvd_prime_iff_eq Nat.prime_five (hs_pr q hq)).mp hd) ▸ hq)).symm.pow _ _
    have hcop_q3 : (q ^ (6 * k q + 2)).Coprime (3 ^ (2 * b)) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr fun hd ↦ h3_not_s
        (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hs_pr q hq)).mp hd) ▸ hq)).symm.pow _ _
    have hcop_rest : (q ^ (6 * k q + 2)).Coprime
        (5 ^ α * 3 ^ (2 * b) * ∏ r ∈ s.erase q, r ^ (6 * k r + 2)) := by
      refine (hcop_q5.mul_right hcop_q3).mul_right (Nat.Coprime.prod_right fun r hr ↦ ?_)
      exact (((hs_pr q hq).coprime_iff_not_dvd.mpr fun hd ↦ (Finset.ne_of_mem_erase hr)
        ((Nat.prime_dvd_prime_iff_eq (hs_pr q hq)
          (hs_pr r (Finset.mem_of_mem_erase hr))).mp hd).symm).pow _ _)
    have hn_split : n =
        q ^ (6 * k q + 2) * (5 ^ α * 3 ^ (2 * b) * ∏ r ∈ s.erase q, r ^ (6 * k r + 2)) := by
      rw [hn, ← Finset.mul_prod_erase s (fun r ↦ r ^ (6 * k r + 2)) hq]
      ring
    have hsig_dvd2 : σ 1 (q ^ (6 * k q + 2)) ∣ 2 * n := by
      rw [← hp.sigma_one_eq_two_mul, hn_split, hcop_rest.sigma_one_mul]
      exact dvd_mul_right _ _
    have hodd_cyc : Odd (q ^ 2 + q + 1) := by
      simpa [PaperLib.Nat.cyclotomicEval_three] using PaperLib.Nat.odd_cyclotomicEval_three q
    exact (Nat.coprime_two_right.mpr hodd_cyc).dvd_of_dvd_mul_left (hcyc_sig.trans hsig_dvd2)
  obtain ⟨q₀, hq₀_mem, hq₀_good⟩ := hgood
  have hiter_in_s : ∀ m : ℕ, ∀ r ∈ iterPrimeSet m q₀, r ∈ s := by
    intro m r hr
    refine PaperLib.Nat.cyclotomicThreeIter_induction (n := m) (p := q₀) hq₀_mem
      (fun x r hx hr ↦ ?_) hr
    rw [PaperLib.Nat.mem_cyclotomicThreePrimeStep_iff, PaperLib.Nat.cyclotomicEval_three] at hr
    rcases hr with ⟨hr_pr, hr3, hr_dvd⟩
    have hr_dvd_n : r ∣ n := hr_dvd.trans (hcyc_dvd_n x hx)
    have hr_pf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd_n, hn0⟩
    rw [hn_pf, Finset.mem_insert, Finset.mem_insert] at hr_pf
    have hr5 : r ≠ 5 := fun h5 ↦ by
      rw [h5, ← PaperLib.Nat.cyclotomicEval_three] at hr_dvd
      exact PaperLib.Nat.not_five_dvd_cyclotomicEval_three x hr_dvd
    rcases hr_pf with rfl | rfl | hrs
    · exact absurd rfl hr5
    · exact absurd rfl hr3
    · exact hrs
  rw [isGoodPrime_iff_exists_mem_sigmaSet] at hq₀_good
  obtain ⟨_, _, m, r, hr_iter, hr_sigma⟩ := hq₀_good
  have hr_mod : r % 7 = 2 ∨ r % 7 = 4 := (inSigmaSet_iff.mp hr_sigma).2
  have hrs : r ∈ s := hiter_in_s m r hr_iter
  have h7_dvd_n : 7 ∣ n := by
    have h7_cyc : 7 ∣ r ^ 2 + r + 1 := by
      rw [← PaperLib.Nat.cyclotomicEval_three, PaperLib.Nat.seven_dvd_cyclotomicEval_three_iff]
      exact hr_mod
    exact h7_cyc.trans (hcyc_dvd_n r hrs)
  have h105_dvd : 105 ∣ n :=
    (by decide : (105 : ℕ) = 15 * 7) ▸
      (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15_dvd h7_dvd_n
  exact lemma_2_5 ho hp h105_dvd

/-- Theorem 1.2(b) (`main.tex:261–266`, Section 4): there is no perfect number of the form
$n = 5^{\alpha} 3^{2b} \prod_{q \in s} q^{6k(q)+2}$ where every $q \in s$ is a prime exceeding $5$
and at least one $q \in s$ satisfies $q \le 157$. -/
theorem theorem_1_2_b {n α b : ℕ} {s : Finset ℕ} {k : ℕ → ℕ}
    (hp : n.Perfect)
    (hs_pr : ∀ q ∈ s, q.Prime) (hs_gt5 : ∀ q ∈ s, 5 < q)
    (hn : n = 5 ^ α * 3 ^ (2 * b) * ∏ q ∈ s, q ^ (6 * k q + 2))
    (hle157 : ∃ q ∈ s, q ≤ 157) : False := by
  have ho : Odd n := by
    rw [hn]
    refine ((Odd.pow (by decide : Odd 5)).mul (Odd.pow (by decide : Odd 3))).mul ?_
    refine Nat.odd_finset_prod fun q hq ↦ Odd.pow ?_
    have hq_pr := hs_pr q hq
    have hq5 := hs_gt5 q hq
    exact hq_pr.odd_of_ne_two (by omega)
  obtain ⟨q, hqs, hq157⟩ := hle157
  have hq_pr := hs_pr q hqs
  have hq5 := hs_gt5 q hqs
  have hq_odd := hq_pr.odd_of_ne_two (by omega)
  by_cases hq7 : q = 7
  · -- If q = 7 ∈ s, then 7 ∣ n directly and 15 ∣ n, contradicting Lemma 2.5 (105 ∤ n).
    subst hq7
    exact theorem_1_2_a ho hp hs_pr hs_gt5 hn
      ⟨7, hqs, by
        -- Or directly: 7 ∣ n and 15 ∣ n gives 105 ∣ n
        exfalso
        have h7_dvd : 7 ∣ n := by
          rw [hn]
          exact dvd_mul_of_dvd_right
            ((dvd_pow_self 7 (by omega)).trans
              (Finset.dvd_prod_of_mem (fun r ↦ r ^ (6 * k r + 2)) hqs)) _
        have h5_not_s : 5 ∉ s := fun h5 ↦ by have := hs_gt5 5 h5; omega
        have h3_not_s : 3 ∉ s := fun h3 ↦ by have := hs_gt5 3 h3; omega
        have hn0 : n ≠ 0 := hp.2.ne'
        have hα_pos : 1 ≤ α := by
          by_contra! hα0; interval_cases α
          have hsq : IsSquare n := ⟨3 ^ b * ∏ r ∈ s, r ^ (3 * k r + 1), by
            rw [hn, pow_zero, one_mul]
            have hprod : (∏ r ∈ s, r ^ (3 * k r + 1)) * ∏ r ∈ s, r ^ (3 * k r + 1) =
                ∏ r ∈ s, r ^ (6 * k r + 2) := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_add]; congr 1; omega
            calc
              3 ^ (2 * b) * ∏ r ∈ s, r ^ (6 * k r + 2)
                  = (3 ^ b * 3 ^ b) *
                      ((∏ r ∈ s, r ^ (3 * k r + 1)) * ∏ r ∈ s, r ^ (3 * k r + 1)) := by
                    rw [hprod, ← pow_add, show b + b = 2 * b by omega]
              _ = (3 ^ b * ∏ r ∈ s, r ^ (3 * k r + 1)) * (3 ^ b * ∏ r ∈ s, r ^ (3 * k r + 1)) := by
                    ring⟩
          obtain ⟨m, hm⟩ := hsq
          have hfac_even : Even (n.factorization n.eulerSpecialPrime) := by
            rw [hm, Nat.factorization_mul (by rintro rfl; simp [hn0] at hm)
              (by rintro rfl; simp [hn0] at hm), Finsupp.add_apply]
            exact Even.add_self _
          exact (Nat.not_even_iff_odd.mpr (hp.odd_factorization_eulerSpecialPrime ho)) hfac_even
        have hb_pos : 1 ≤ b := by
          by_contra! hb0; interval_cases b
          exact lemma_2_3 (e := fun r ↦ 3 * k r + 1) ho hp Nat.prime_five h5_not_s hs_pr
            (fun _ _ ↦ by omega) (by
              rw [hn, mul_zero, pow_zero, mul_one]
              congr 1
              exact Finset.prod_congr rfl fun r _ ↦ by congr 1; omega)
        have h15_dvd : 15 ∣ n := by
          rw [hn]
          exact (by decide : (15 : ℕ) = 5 * 3) ▸
            dvd_mul_of_dvd_left
              (mul_dvd_mul (dvd_pow_self 5 (by omega)) (dvd_pow_self 3 (by omega))) _
        exact lemma_2_5 ho hp ((by decide : (105 : ℕ) = 15 * 7) ▸
          (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15_dvd h7_dvd)⟩
  · have h7_lt : 7 < q := by obtain ⟨m, hm⟩ := hq_odd; omega
    exact theorem_1_2_a ho hp hs_pr hs_gt5 hn
      ⟨q, hqs, proposition_1_3 hq_pr h7_lt (by omega)⟩

/-- Theorem 1.2(c) (`main.tex:267–273`, Section 4): assuming Conjecture 1.4 (`AllPrimesGtSevenGood`,
i.e. `Nat.CyclotomicThreeGoodConjecture`), there is no odd perfect number of the form
$n = 5^{\alpha} 3^{2b} \prod_{q \in s} q^{6k(q)+2}$ where every $q \in s$ is a prime exceeding $5$.
-/
theorem theorem_1_2_c (hconj : AllPrimesGtSevenGood) {n α b : ℕ} {s : Finset ℕ} {k : ℕ → ℕ}
    (ho : Odd n) (hp : n.Perfect)
    (hs_pr : ∀ q ∈ s, q.Prime) (hs_gt5 : ∀ q ∈ s, 5 < q)
    (hn : n = 5 ^ α * 3 ^ (2 * b) * ∏ q ∈ s, q ^ (6 * k q + 2)) : False := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨q, hqs⟩
  · have hsub : n.primeFactors ⊆ {5, 3} := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ n := Nat.dvd_of_mem_primeFactors hr
      rw [hn, Finset.prod_empty, mul_one] at hr_dvd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hr_pr.dvd_mul.mp hr_dvd with h5 | h3
      · left
        exact (Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_five).mp (hr_pr.dvd_of_dvd_pow h5)
      · right
        exact (Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_three).mp (hr_pr.dvd_of_dvd_pow h3)
    have hle2 : n.primeFactors.card ≤ 2 :=
      (Finset.card_le_card hsub).trans (by decide)
    have hge3 := lemma_2_1 ho hp
    omega
  · have hq_pr := hs_pr q hqs
    have hq5 := hs_gt5 q hqs
    have hq_odd := hq_pr.odd_of_ne_two (by omega)
    by_cases hq7 : q = 7
    · subst hq7
      exact theorem_1_2_b hp hs_pr hs_gt5 hn ⟨7, hqs, by decide⟩
    · have h7_lt : 7 < q := by obtain ⟨m, hm⟩ := hq_odd; omega
      exact theorem_1_2_a ho hp hs_pr hs_gt5 hn
        ⟨q, hqs, PaperLib.Nat.cyclotomicThreeGoodConjecture_iff.mp hconj hq_pr h7_lt⟩

/-- Proposition 4.1 (`main.tex:379–391`, Section 4): if $n$ is a perfect number with
$5^{\alpha} \parallel n$ and $3^{2b} \parallel n$ such that $3 \mid (\alpha + 1)(2b + 1)$, then
$n$ has a good prime divisor ($31$ or $13$). This strictly generalizes the source statement
(`Odd n`, `15 ∣ n`, `0 < α`, `0 < b` are unnecessary once $5^{\alpha} \parallel n$ and
$3^{2b} \parallel n$ hold). -/
theorem proposition_4_1 {n α b : ℕ} (hp : n.Perfect)
    (h5 : 5 ^ α ∥ n) (h3 : 3 ^ (2 * b) ∥ n)
    (h3_dvd : 3 ∣ (α + 1) * (2 * b + 1)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ IsGoodPrime q := by
  rcases Nat.prime_three.dvd_mul.mp h3_dvd with hα3 | hb3
  · refine ⟨31, by norm_num, ?_, isGoodPrime_thirty_one⟩
    have h31_sig : 31 ∣ σ 1 (5 ^ α) := by
      have hdvd := PaperLib.Nat.cyclotomicEval_three_dvd_sigma_one_prime_pow Nat.prime_five hα3
      rw [PaperLib.Nat.cyclotomicEval_three] at hdvd
      norm_num at hdvd
      exact hdvd
    have hsig_dvd2 : σ 1 (5 ^ α) ∣ 2 * n := by
      have hn_split : n = 5 ^ α * (n / 5 ^ α) := (Nat.mul_div_cancel' h5.dvd).symm
      rw [← hp.sigma_one_eq_two_mul, hn_split, h5.coprime.sigma_one_mul]
      exact dvd_mul_right _ _
    exact (by decide : Nat.Coprime 31 2).dvd_of_dvd_mul_left (h31_sig.trans hsig_dvd2)
  · refine ⟨13, by norm_num, ?_, isGoodPrime_thirteen⟩
    have h13_sig : 13 ∣ σ 1 (3 ^ (2 * b)) := by
      have hdvd := PaperLib.Nat.cyclotomicEval_three_dvd_sigma_one_prime_pow Nat.prime_three hb3
      rw [PaperLib.Nat.cyclotomicEval_three] at hdvd
      norm_num at hdvd
      exact hdvd
    have hsig_dvd2 : σ 1 (3 ^ (2 * b)) ∣ 2 * n := by
      have hn_split : n = 3 ^ (2 * b) * (n / 3 ^ (2 * b)) := (Nat.mul_div_cancel' h3.dvd).symm
      rw [← hp.sigma_one_eq_two_mul, hn_split, h3.coprime.sigma_one_mul]
      exact dvd_mul_right _ _
    exact (by decide : Nat.Coprime 13 2).dvd_of_dvd_mul_left (h13_sig.trans hsig_dvd2)

end Papers.arxiv_2304_04109
