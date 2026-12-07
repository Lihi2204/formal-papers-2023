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

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddEulerFactor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.Data.Nat.ExactDivisor

import PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.SigmaValuation
import PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.UniformExponentBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_04109.OddPerfectTools
import Papers.arxiv_2304_04109.SquarefreeOddPerfect

/-!
# Odd Perfect Numbers of the Form $5^\alpha M^{2\beta}$ (Lemma 2.7, Section 3, Theorem 1.1)

Formalizes Lemma 2.7, the Section 3 equations `(3)`–`(7)`, and Theorem 1.1 of L. H. Gallardo
and O. Rahavandrainy, *On odd perfect numbers of special forms*, `arXiv:2304.04109v1`
(*Aportaciones Matemáticas Investigación* 20, 2011, 109–115), proved unconditionally under standard
Lean axioms:

- `Papers.arxiv_2304_04109.lemma_2_7`,
  `Papers.arxiv_2304_04109.lemma_2_7_of_eq_prime_pow_mul_squarefree_pow`: Yamada's upper bound
  $\omega(n) \le 4\beta^2 + 2\beta + 3$ for every odd perfect number with uniform non-special
  exponent $2\beta$ ($\beta \ge 1$).
- `Papers.arxiv_2304_04109.modFivePrimeDivisors`: the set $S = \{p \mid Q : p \equiv 1 \pmod 5\}$
  of Equation `(3)`.
- `Papers.arxiv_2304_04109.section_3_three_mul_decomp`,
  `Papers.arxiv_2304_04109.section_3_eq_3_2`,
  `Papers.arxiv_2304_04109.section_3_eq_3_3`,
  `Papers.arxiv_2304_04109.section_3_eq_3_4`,
  `Papers.arxiv_2304_04109.section_3_eq_3_5`: the decomposition $M = 3Q$ and Equations
  `(4)`–`(7)` of Section 3.
- `Papers.arxiv_2304_04109.theorem_1_1`: Theorem 1.1, proving there is no odd
  perfect number of the form $n = 5^\alpha M^{2\beta}$ with $M$ square-free and $5 \nmid M$.

## Source correspondence

- `main.tex` (`arXiv:2304.04109v1`):
  - Theorem 1.1 (`main.tex:209–216`): `theorem_1_1`
  - Lemma 2.7 (`main.tex:331–337`): `lemma_2_7`,
    `lemma_2_7_of_eq_prime_pow_mul_squarefree_pow`
  - Section 3 (`main.tex:339–369`): `modFivePrimeDivisors`, `section_3_three_mul_decomp`,
    `section_3_eq_3_2`, `section_3_eq_3_3`, `section_3_eq_3_4`, `section_3_eq_3_5`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04109

open Finset
open scoped ArithmeticFunction.sigma TauCeti.ExactDivisor

private lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) :
    Squarefree (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcop : a.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
      ha_pr.coprime_iff_not_dvd.mpr fun hdvd ↦
        ha (((Nat.prime_dvd_prime_iff_eq ha_pr (hs_pr q hq)).mp hdvd) ▸ hq)
    exact Nat.squarefree_mul_iff.mpr ⟨hcop, ha_pr.squarefree, ih hs_pr⟩

private lemma prod_squarefree_primeFactors_u5 {m : ℕ} (hm0 : m ≠ 0) (hc : Squarefree m) :
    ∏ r ∈ m.primeFactors, r = m := by
  have hprod : ∏ r ∈ m.primeFactors, r ^ m.factorization r = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
  conv_rhs => rw [← hprod]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hpos : 1 ≤ m.factorization r :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hr))
  have hlt2 : m.factorization r < 2 := by
    by_contra! hge2
    have hdvd : r * r ∣ m := pow_two r ▸ (hr_pr.pow_dvd_iff_le_factorization hm0).mpr hge2
    exact (Nat.prime_iff.mp hr_pr).not_isUnit (hc r hdvd)
  have heq1 : m.factorization r = 1 := by omega
  rw [heq1, pow_one]

/-- Lemma 2.7 (`main.tex:331–337`, Yamada 2005): for any odd perfect number $n$ whose non-special
prime divisors all occur with the same exponent $2\beta$ ($\beta \ge 1$), the number of distinct
prime factors satisfies $\omega(n) \le 4\beta^2 + 2\beta + 3$. -/
theorem lemma_2_7 {n β : ℕ} (ho : Odd n) (hp : n.Perfect) (hβ : 1 ≤ β)
    (hunif : ∀ q ∈ n.primeFactors, q ≠ n.eulerSpecialPrime → n.factorization q = 2 * β) :
    n.primeFactors.card ≤ 4 * β ^ 2 + 2 * β + 3 := by
  by_cases hβ1 : β = 1
  · subst hβ1
    set p := n.eulerSpecialPrime
    set c := ∏ q ∈ n.primeFactors.erase p, q
    have hp_mem : p ∈ n.primeFactors := hp.eulerSpecialPrime_mem_primeFactors ho
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hc : Squarefree c := squarefree_prod_primes fun q hq ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have hn : n = p ^ n.factorization p * c ^ 2 := by
      have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self hp.2.ne'
      conv_lhs => rw [← hprod, ← Finset.mul_prod_erase _ _ hp_mem]
      congr 1
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [hunif q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq), mul_one]
    exact (lemma_2_2 ho hp hp_pr hc hn).elim
  · exact PaperLib.Nat.card_primeFactors_le_of_uniform_exponent_odd_perfect ho hp (by omega) hunif

/-- Lemma 2.7 (`main.tex:331–337`, Yamada 2005) in the multiplicative form
$n = p^\alpha M^{2\beta}$ with $p$ prime, $M$ square-free, $p \nmid M$, and $\beta \ge 1$. -/
theorem lemma_2_7_of_eq_prime_pow_mul_squarefree_pow {n p α β M : ℕ} (ho : Odd n)
    (hp : n.Perfect) (hpr : p.Prime) (hM : Squarefree M) (hpM : ¬ p ∣ M) (hβ : 1 ≤ β)
    (hn : n = p ^ α * M ^ (2 * β)) :
    n.primeFactors.card ≤ 4 * β ^ 2 + 2 * β + 3 := by
  by_cases hβ1 : β = 1
  · subst hβ1
    rw [mul_one] at hn
    exact (lemma_2_2 ho hp hpr hM hn).elim
  · exact PaperLib.Nat.card_primeFactors_le_of_eq_prime_pow_mul_squarefree_pow ho hp hpr hM hpM
      (by omega) hn

/-- The set $S = \{p \mid Q : p \text{ prime},\ p \equiv 1 \pmod 5\}$ of Section 3, Equation
`(3)` (`main.tex:343–346`). -/
def modFivePrimeDivisors (Q : ℕ) : Finset ℕ :=
  Q.primeFactors.filter (fun p ↦ p ≡ 1 [MOD 5])

/-- Definitional equation for `modFivePrimeDivisors`. -/
theorem modFivePrimeDivisors_def (Q : ℕ) :
    modFivePrimeDivisors Q = Q.primeFactors.filter (fun p ↦ p ≡ 1 [MOD 5]) := by
  rfl

/-- Membership characterization for `modFivePrimeDivisors`. -/
@[grind =]
theorem mem_modFivePrimeDivisors_iff {Q p : ℕ} :
    p ∈ modFivePrimeDivisors Q ↔ p ∈ Q.primeFactors ∧ p ≡ 1 [MOD 5] := by
  simp [modFivePrimeDivisors_def]

private lemma five_special_of_eq_five_pow_mul_even_pow {n α β M : ℕ} (ho : Odd n)
    (hp : n.Perfect) (h5M : ¬ 5 ∣ M) (hn : n = 5 ^ α * M ^ (2 * β)) :
    n.eulerSpecialPrime = 5 ∧ Odd α ∧ 1 ≤ α ∧ 5 ∈ n.primeFactors := by
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact h5M (dvd_zero 5)
  have hMβ0 : M ^ β ≠ 0 := pow_ne_zero β hM0
  have hn_sq : n = 5 ^ α * (M ^ β) ^ 2 := by
    rw [hn, ← pow_mul, mul_comm β 2]
  have hspec_odd := hp.odd_factorization_eulerSpecialPrime ho
  have hsp : n.eulerSpecialPrime = 5 := by
    by_contra hne
    exact (Nat.not_even_iff_odd.mpr hspec_odd)
      (Nat.even_factorization_of_eq_prime_pow_mul_sq Nat.prime_five hMβ0 hn_sq hne)
  have hcop : Nat.Coprime 5 (M ^ β) := (Nat.prime_five.coprime_iff_not_dvd.mpr h5M).pow_right β
  have hfac5 : n.factorization 5 = α :=
    Nat.factorization_eq_of_eq_prime_pow_mul_sq Nat.prime_five hcop hMβ0 hn_sq
  have hα_odd : Odd α := by
    rw [← hfac5, ← hsp]
    exact hspec_odd
  have hα_pos : 1 ≤ α := by
    obtain ⟨k, hk⟩ := hα_odd
    omega
  have h5_mem : 5 ∈ n.primeFactors := by
    rw [← hsp]
    exact hp.eulerSpecialPrime_mem_primeFactors ho
  exact ⟨hsp, hα_odd, hα_pos, h5_mem⟩

private lemma not_five_dvd_sigma_one_even_pow_of_not_modEq_one {q β : ℕ} (hq : q.Prime)
    (hq5 : q ≠ 5) (hmod : ¬ q ≡ 1 [MOD 5]) : ¬ 5 ∣ σ 1 (q ^ (2 * β)) := by
  rw [Nat.dvd_sigma_one_prime_pow_iff_orderOf_dvd hq Nat.prime_five hmod]
  have hdvd4 : orderOf (q : ZMod 5) ∣ 4 :=
    Nat.orderOf_natCast_dvd_sub_one_of_prime_ne hq Nat.prime_five hq5
  have hpos : 0 < orderOf (q : ZMod 5) :=
    Nat.orderOf_natCast_pos_of_prime_ne hq Nat.prime_five hq5
  have hne1 : orderOf (q : ZMod 5) ≠ 1 := fun h1 ↦
    hmod (Nat.orderOf_natCast_eq_one_iff_modEq_one.mp h1)
  have hle4 : orderOf (q : ZMod 5) ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  have h2dvd : 2 ∣ orderOf (q : ZMod 5) := by
    generalize hd : orderOf (q : ZMod 5) = d at hdvd4 hpos hne1 hle4
    interval_cases d <;> simp_all
  intro hdiv
  have : 2 ∣ 2 * β + 1 := h2dvd.trans hdiv
  omega

private lemma sigma_one_decomp_five_three_Q {n α β Q : ℕ} (hQ : Squarefree Q)
    (h3Q : Nat.Coprime 3 Q) (h5Q : Nat.Coprime 5 Q)
    (hn : n = 5 ^ α * 3 ^ (2 * β) * Q ^ (2 * β)) :
    σ 1 n = σ 1 (5 ^ α) * σ 1 (3 ^ (2 * β)) * ∏ q ∈ Q.primeFactors, σ 1 (q ^ (2 * β)) := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at h3Q
  have hQ_eq : Q = ∏ q ∈ Q.primeFactors, q := (prod_squarefree_primeFactors_u5 hQ0 hQ).symm
  have hQ_pow : Q ^ (2 * β) = ∏ q ∈ Q.primeFactors, q ^ (2 * β) := by
    conv_lhs => rw [hQ_eq, ← Finset.prod_pow]
  have hcop53 : (5 ^ α).Coprime (3 ^ (2 * β)) :=
    (by decide : Nat.Coprime 5 3).pow α (2 * β)
  have hcop53Q : (5 ^ α * 3 ^ (2 * β)).Coprime (Q ^ (2 * β)) :=
    (h5Q.pow α (2 * β)).mul_left (h3Q.pow (2 * β) (2 * β))
  rw [hn, hcop53Q.sigma_one_mul, hcop53.sigma_one_mul, hQ_pow,
    Nat.sigma_one_prod_prime_pow (fun _ hq ↦ Nat.prime_of_mem_primeFactors hq)]

private lemma sigma_one_prime_pow_ne_zero {q e : ℕ} (hq : q.Prime) : σ 1 (q ^ e) ≠ 0 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  exact ne_of_gt (Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩)

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (h : p ∣ ∏ q ∈ s, f q) : ∃ q ∈ s, p ∣ f q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨q, hq, hqd⟩ := ih h2
      exact ⟨q, Finset.mem_insert_of_mem hq, hqd⟩

private lemma factorization_finset_prod_apply {s : Finset ℕ} {f : ℕ → ℕ} {p : ℕ}
    (hf : ∀ q ∈ s, f q ≠ 0) :
    (∏ q ∈ s, f q).factorization p = ∑ q ∈ s, (f q).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht0 : (∏ q ∈ t, f q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.factorization_mul ha0 ht0,
      Finsupp.add_apply, ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)]

/-- Section 3 decomposition: if $n = 5^\alpha M^{2\beta}$ is an odd perfect number with $M$
square-free and $5 \nmid M$, then $M = 3Q$ for a square-free integer $Q \ne 1$ coprime to $3$
and $5$, with $\alpha \ge 1$ and $n = 5^\alpha 3^{2\beta} Q^{2\beta}$. -/
theorem section_3_three_mul_decomp {n α β M : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hM : Squarefree M) (h5M : ¬ 5 ∣ M) (hn : n = 5 ^ α * M ^ (2 * β)) :
    ∃ Q : ℕ, M = 3 * Q ∧ Squarefree Q ∧ Nat.Coprime 3 Q ∧ Nat.Coprime 5 Q ∧ Q ≠ 1 ∧
      1 ≤ α ∧ n = 5 ^ α * 3 ^ (2 * β) * Q ^ (2 * β) := by
  obtain ⟨hsp, _, hα_pos, h5_mem⟩ :=
    five_special_of_eq_five_pow_mul_even_pow ho hp h5M hn
  have h3_dvd_n : 3 ∣ n := by
    have hdiv := hp.add_one_div_two_dvd_of_odd_factorization ho h5_mem
      (hsp ▸ hp.odd_factorization_eulerSpecialPrime ho)
    simpa using hdiv
  have h3_dvd_M : 3 ∣ M := by
    rw [hn] at h3_dvd_n
    have hcop35 : Nat.Coprime 3 (5 ^ α) := (by decide : Nat.Coprime 3 5).pow_right α
    exact Nat.prime_three.dvd_of_dvd_pow (hcop35.dvd_of_dvd_mul_left h3_dvd_n)
  obtain ⟨Q, rfl⟩ := h3_dvd_M
  have hQ : Squarefree Q := hM.of_mul_right
  have h3Q : Nat.Coprime 3 Q :=
    Nat.prime_three.coprime_iff_not_dvd.mpr fun h3 ↦
      (Nat.prime_iff.mp Nat.prime_three).not_isUnit (hM 3 (mul_dvd_mul_left 3 h3))
  have h5Q : Nat.Coprime 5 Q :=
    Nat.prime_five.coprime_iff_not_dvd.mpr fun h5 ↦ h5M (dvd_mul_of_dvd_right h5 3)
  have hnQ : n = 5 ^ α * 3 ^ (2 * β) * Q ^ (2 * β) := by
    rw [hn, mul_pow, mul_assoc]
  have hQ1 : Q ≠ 1 := by
    rintro rfl
    have hsub : n.primeFactors ⊆ {5, 3} := by
      intro q hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ 5 ^ α * 3 ^ (2 * β) := by
        simpa [hnQ] using Nat.dvd_of_mem_primeFactors hq
      rcases hq_pr.dvd_mul.mp hq_dvd with h5 | h3
      · have hq5 := (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_five).mp (hq_pr.dvd_of_dvd_pow h5)
        simp [hq5]
      · have hq3 := (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_three).mp (hq_pr.dvd_of_dvd_pow h3)
        simp [hq3]
    have hle : n.primeFactors.card ≤ 2 :=
      (Finset.card_le_card hsub).trans (by decide)
    have hge := lemma_2_1 ho hp
    omega
  exact ⟨Q, rfl, hQ, h3Q, h5Q, hQ1, hα_pos, hnQ⟩

/-- Section 3, Equation `(4)` (`main.tex:349–352`): under $n = 5^\alpha 3^{2\beta} Q^{2\beta}$ with
$Q$ square-free and $\gcd(3, Q) = \gcd(5, Q) = 1$, there exists $b > 0$ such that
$5^b \parallel 2\beta + 1$, the set $S = \mathrm{modFivePrimeDivisors}(Q)$ is nonempty, and
$\alpha = b \cdot |S|$. -/
theorem section_3_eq_3_2 {n α β Q : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hQ : Squarefree Q) (h3Q : Nat.Coprime 3 Q) (h5Q : Nat.Coprime 5 Q)
    (hn : n = 5 ^ α * 3 ^ (2 * β) * Q ^ (2 * β)) :
    ∃ b : ℕ, 0 < b ∧ (5 ^ b ∥ 2 * β + 1) ∧ 0 < (modFivePrimeDivisors Q).card ∧
      α = b * (modFivePrimeDivisors Q).card := by
  have hn0 : n ≠ 0 := hp.2.ne'
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at h3Q
  have h5_not_3Q : ¬ 5 ∣ 3 * Q := by
    intro h
    rcases Nat.prime_five.dvd_mul.mp h with h53 | h5Q_dvd
    · norm_num at h53
    · exact (Nat.prime_five.coprime_iff_not_dvd.mp h5Q) h5Q_dvd
  have hnM : n = 5 ^ α * (3 * Q) ^ (2 * β) := by rw [hn, mul_pow, mul_assoc]
  obtain ⟨_, _, hα_pos, _⟩ := five_special_of_eq_five_pow_mul_even_pow ho hp h5_not_3Q hnM
  have hsig := sigma_one_decomp_five_three_Q hQ h3Q h5Q hn
  have h5_not_5 : ¬ 5 ∣ σ 1 (5 ^ α) :=
    Nat.prime_five.coprime_iff_not_dvd.mp (Nat.prime_five.coprime_sigma_one_pow α)
  have h5_not_3 : ¬ 5 ∣ σ 1 (3 ^ (2 * β)) :=
    not_five_dvd_sigma_one_even_pow_of_not_modEq_one Nat.prime_three (by decide) (by decide)
  have h5_dvd_prod : 5 ∣ ∏ q ∈ Q.primeFactors, σ 1 (q ^ (2 * β)) := by
    have h5n : 5 ∣ σ 1 n := by
      rw [hp.sigma_one_eq_two_mul, hn]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_pow_self 5 (by omega)) _) _) 2
    rw [hsig] at h5n
    rcases Nat.prime_five.dvd_mul.mp h5n with h5_left | h5_right
    · rcases Nat.prime_five.dvd_mul.mp h5_left with h1 | h2
      · exact (h5_not_5 h1).elim
      · exact (h5_not_3 h2).elim
    · exact h5_right
  obtain ⟨q₀, hq₀_mem, h5_dvd_q₀⟩ := prime_dvd_finset_prod Nat.prime_five h5_dvd_prod
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_ne5 : q₀ ≠ 5 := fun h5 ↦
    (Nat.prime_five.notMem_primeFactors_of_coprime h5Q) (h5 ▸ hq₀_mem)
  have hq₀_mod : q₀ ≡ 1 [MOD 5] := by
    by_contra hnot
    exact not_five_dvd_sigma_one_even_pow_of_not_modEq_one hq₀_pr hq₀_ne5 hnot h5_dvd_q₀
  have hS_pos : 0 < (modFivePrimeDivisors Q).card :=
    Finset.card_pos.mpr ⟨q₀, mem_modFivePrimeDivisors_iff.mpr ⟨hq₀_mem, hq₀_mod⟩⟩
  have h5_dvd_2b1 : 5 ∣ 2 * β + 1 :=
    (Nat.dvd_sigma_one_prime_pow_iff_of_modEq_one hq₀_pr Nat.prime_five (by decide) hq₀_mod).mp
      h5_dvd_q₀
  set b := (2 * β + 1).factorization 5
  have hb_pos : 0 < b :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_five (by omega) h5_dvd_2b1
  have hb_exact : 5 ^ b ∥ 2 * β + 1 := TauCeti.Nat.isExactDivisor_primePow
  have hval_lhs : (σ 1 n).factorization 5 = α := by
    rw [hp.sigma_one_eq_two_mul, Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add, hn,
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
        (pow_ne_zero _ hQ0), Finsupp.add_apply,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
      Finsupp.add_apply,
      Nat.prime_five.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by
        intro h
        have := Nat.prime_five.dvd_of_dvd_pow h
        norm_num at this),
      Nat.factorization_eq_zero_of_not_dvd (by
        intro h
        exact (Nat.prime_five.coprime_iff_not_dvd.mp h5Q) (Nat.prime_five.dvd_of_dvd_pow h)),
      add_zero, add_zero]
  have hval_rhs : (σ 1 n).factorization 5 = b * (modFivePrimeDivisors Q).card := by
    have hprod_ne : (∏ q ∈ Q.primeFactors, σ 1 (q ^ (2 * β))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦
        sigma_one_prime_pow_ne_zero (Nat.prime_of_mem_primeFactors hq)
    rw [hsig, Nat.factorization_mul (mul_ne_zero (sigma_one_prime_pow_ne_zero Nat.prime_five)
        (sigma_one_prime_pow_ne_zero Nat.prime_three)) hprod_ne, Finsupp.add_apply,
      Nat.factorization_mul (sigma_one_prime_pow_ne_zero Nat.prime_five)
        (sigma_one_prime_pow_ne_zero Nat.prime_three), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h5_not_5,
      Nat.factorization_eq_zero_of_not_dvd h5_not_3, zero_add, zero_add,
      factorization_finset_prod_apply fun q hq ↦
        sigma_one_prime_pow_ne_zero (Nat.prime_of_mem_primeFactors hq)]
    have hsum_eq :
        ∑ q ∈ Q.primeFactors, (σ 1 (q ^ (2 * β))).factorization 5 =
          ∑ q ∈ Q.primeFactors, if q ≡ 1 [MOD 5] then b else 0 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_ne5 : q ≠ 5 := fun h5 ↦
        (Nat.prime_five.notMem_primeFactors_of_coprime h5Q) (h5 ▸ hq)
      split_ifs with hmod
      · have hex : 5 ^ b ∥ σ 1 (q ^ (2 * β)) :=
          (lemma_2_6_a hq_pr Nat.prime_five (by decide) hmod).mpr hb_exact
        exact (Nat.isExactDivisor_prime_pow_iff_factorization_eq Nat.prime_five hb_pos.ne'
          (sigma_one_prime_pow_ne_zero hq_pr)).mp hex
      · exact Nat.factorization_eq_zero_of_not_dvd
          (not_five_dvd_sigma_one_even_pow_of_not_modEq_one hq_pr hq_ne5 hmod)
    rw [hsum_eq, ← Finset.sum_filter, ← modFivePrimeDivisors_def, Finset.sum_const, smul_eq_mul,
      mul_comm]
  exact ⟨b, hb_pos, hb_exact, hS_pos, hval_lhs.symm.trans hval_rhs⟩

/-- Section 3, Equation `(5)` (`main.tex:354–357`): under $n = 5^\alpha 3^{2\beta} Q^{2\beta}$ with
$Q$ square-free, $\gcd(3, Q) = \gcd(5, Q) = 1$, and $\beta \ge 1$, one has $3 \nmid 2\beta + 1$,
$3^{2\beta} \parallel \sigma_1(5^\alpha)$, and $3^{2\beta - 1} \parallel \alpha + 1$. -/
theorem section_3_eq_3_3 {n α β Q : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hQ : Squarefree Q) (h3Q : Nat.Coprime 3 Q) (h5Q : Nat.Coprime 5 Q) (hβ : 1 ≤ β)
    (hn : n = 5 ^ α * 3 ^ (2 * β) * Q ^ (2 * β)) :
    ¬ 3 ∣ 2 * β + 1 ∧ (3 ^ (2 * β) ∥ σ 1 (5 ^ α)) ∧ (3 ^ (2 * β - 1) ∥ α + 1) := by
  have hn0 : n ≠ 0 := hp.2.ne'
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at h3Q
  have hQ_eq : Q = ∏ q ∈ Q.primeFactors, q := (prod_squarefree_primeFactors_u5 hQ0 hQ).symm
  have hQ_pow : Q ^ (2 * β) = ∏ q ∈ Q.primeFactors, q ^ (2 * β) := by
    conv_lhs => rw [hQ_eq, ← Finset.prod_pow]
  have h3_not_Q : 3 ∉ Q.primeFactors := Nat.prime_three.notMem_primeFactors_of_coprime h3Q
  have h5_not_Q : 5 ∉ Q.primeFactors := Nat.prime_five.notMem_primeFactors_of_coprime h5Q
  have hnot_3_dvd : ¬ 3 ∣ 2 * β + 1 := by
    intro h3_dvd
    have hβ_mod : β % 3 = 1 := by omega
    have hn_s : n = 5 ^ α * ∏ q ∈ insert 3 Q.primeFactors, q ^ (2 * β) := by
      rw [Finset.prod_insert h3_not_Q, ← hQ_pow, hn]
      ring
    exact lemma_2_3 (e := fun _ ↦ β) ho hp Nat.prime_five
      (by simp [h5_not_Q])
      (fun q hq ↦ (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ Nat.prime_three)
        (fun h ↦ Nat.prime_of_mem_primeFactors h))
      (fun _ _ ↦ hβ_mod) hn_s
  have h3_not_3 : ¬ 3 ∣ σ 1 (3 ^ (2 * β)) :=
    Nat.prime_three.coprime_iff_not_dvd.mp (Nat.prime_three.coprime_sigma_one_pow (2 * β))
  have h3_not_q : ∀ q ∈ Q.primeFactors, ¬ 3 ∣ σ 1 (q ^ (2 * β)) := by
    intro q hq h3_dvd_q
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq3 : q ≠ 3 := fun h3 ↦ h3_not_Q (h3 ▸ hq)
    by_cases hmod1 : q ≡ 1 [MOD 3]
    · exact hnot_3_dvd
        ((Nat.dvd_sigma_one_prime_pow_iff_of_modEq_one hq_pr Nat.prime_three (by decide) hmod1).mp
          h3_dvd_q)
    · rw [Nat.dvd_sigma_one_prime_pow_iff_orderOf_dvd hq_pr Nat.prime_three hmod1] at h3_dvd_q
      have hdvd2 : orderOf (q : ZMod 3) ∣ 2 :=
        Nat.orderOf_natCast_dvd_sub_one_of_prime_ne hq_pr Nat.prime_three hq3
      have hpos : 0 < orderOf (q : ZMod 3) :=
        Nat.orderOf_natCast_pos_of_prime_ne hq_pr Nat.prime_three hq3
      have hne1 : orderOf (q : ZMod 3) ≠ 1 := fun h1 ↦
        hmod1 (Nat.orderOf_natCast_eq_one_iff_modEq_one.mp h1)
      have hle2 : orderOf (q : ZMod 3) ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      have hord2 : orderOf (q : ZMod 3) = 2 := by omega
      rw [hord2] at h3_dvd_q
      omega
  have hsig := sigma_one_decomp_five_three_Q hQ h3Q h5Q hn
  have hval_lhs : (σ 1 n).factorization 3 = 2 * β := by
    rw [hp.sigma_one_eq_two_mul, Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add, hn,
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
        (pow_ne_zero _ hQ0), Finsupp.add_apply,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)),
      Finsupp.add_apply,
      Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by
        intro h
        have := Nat.prime_three.dvd_of_dvd_pow h
        norm_num at this),
      Nat.factorization_eq_zero_of_not_dvd (by
        intro h
        exact (Nat.prime_three.coprime_iff_not_dvd.mp h3Q) (Nat.prime_three.dvd_of_dvd_pow h)),
      zero_add, add_zero]
  have hval_rhs : (σ 1 n).factorization 3 = (σ 1 (5 ^ α)).factorization 3 := by
    have hprod_ne : (∏ q ∈ Q.primeFactors, σ 1 (q ^ (2 * β))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦
        sigma_one_prime_pow_ne_zero (Nat.prime_of_mem_primeFactors hq)
    rw [hsig, Nat.factorization_mul (mul_ne_zero (sigma_one_prime_pow_ne_zero Nat.prime_five)
        (sigma_one_prime_pow_ne_zero Nat.prime_three)) hprod_ne, Finsupp.add_apply,
      Nat.factorization_mul (sigma_one_prime_pow_ne_zero Nat.prime_five)
        (sigma_one_prime_pow_ne_zero Nat.prime_three), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h3_not_3, add_zero,
      factorization_finset_prod_apply fun q hq ↦
        sigma_one_prime_pow_ne_zero (Nat.prime_of_mem_primeFactors hq),
      Finset.sum_eq_zero fun q hq ↦ Nat.factorization_eq_zero_of_not_dvd (h3_not_q q hq), add_zero]
  have hval_eq : (σ 1 (5 ^ α)).factorization 3 = 2 * β := hval_rhs.symm.trans hval_lhs
  have h3_exact_sig : 3 ^ (2 * β) ∥ σ 1 (5 ^ α) := by
    rw [← hval_eq]
    exact TauCeti.Nat.isExactDivisor_primePow
  have hlt : Nat.multOrderPadicVal 3 5 < 2 * β := by
    rw [Nat.multOrderPadicVal_three_five]
    omega
  have h3_exact_α : 3 ^ (2 * β - 1) ∥ α + 1 := by
    have h := (lemma_2_6_b Nat.prime_five Nat.prime_three (by decide)
      (by decide) hlt).mp h3_exact_sig
    rw [Nat.multOrderPadicVal_three_five] at h
    exact h.2
  exact ⟨hnot_3_dvd, h3_exact_sig, h3_exact_α⟩

/-- Section 3, Equation `(6)` (`main.tex:359–362`): under $n = 5^\alpha 3^{2\beta} Q^{2\beta}$ with
$Q$ square-free, $\gcd(3, Q) = \gcd(5, Q) = 1$, and $\beta \ge 1$, the cardinality $\gamma = |S|$
satisfies $(3^{2\beta - 1} - 1) / \ln(2\beta + 1) \le \gamma$. -/
theorem section_3_eq_3_4 {n α β Q : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hQ : Squarefree Q) (h3Q : Nat.Coprime 3 Q) (h5Q : Nat.Coprime 5 Q) (hβ : 1 ≤ β)
    (hn : n = 5 ^ α * 3 ^ (2 * β) * Q ^ (2 * β)) :
    ((3 ^ (2 * β - 1) - 1 : ℕ) : ℝ) / Real.log (2 * β + 1 : ℝ) ≤
      ((modFivePrimeDivisors Q).card : ℝ) := by
  obtain ⟨b, hb_pos, hb_exact, _, hα_eq⟩ := section_3_eq_3_2 ho hp hQ h3Q h5Q hn
  obtain ⟨_, _, h3_exact_α⟩ := section_3_eq_3_3 ho hp hQ h3Q h5Q hβ hn
  have h5b_le : (5 : ℝ) ^ b ≤ (2 * β + 1 : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (by omega) hb_exact.dvd
  have hlog5_gt1 : (1 : ℝ) < Real.log 5 := by
    have hexp : Real.exp 1 < 5 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 5 := Real.log_lt_log (Real.exp_pos 1) hexp
  have hb_le_log : (b : ℝ) ≤ Real.log (2 * β + 1 : ℝ) := by
    have h1 : (b : ℝ) ≤ (b : ℝ) * Real.log 5 :=
      le_mul_of_one_le_right (Nat.cast_nonneg b) hlog5_gt1.le
    have h2 : (b : ℝ) * Real.log 5 ≤ Real.log (2 * β + 1 : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h5b_le
    exact h1.trans h2
  have hlog_pos : 0 < Real.log (2 * β + 1 : ℝ) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hb_pos) hb_le_log
  have hpow_le_α : 3 ^ (2 * β - 1) - 1 ≤ α := by
    have hle : 3 ^ (2 * β - 1) ≤ α + 1 := Nat.le_of_dvd (by omega) h3_exact_α.dvd
    omega
  rw [div_le_iff₀ hlog_pos]
  calc
    ((3 ^ (2 * β - 1) - 1 : ℕ) : ℝ) ≤ (α : ℝ) := Nat.cast_le.mpr hpow_le_α
    _ = (b : ℝ) * ((modFivePrimeDivisors Q).card : ℝ) := by exact_mod_cast hα_eq
    _ ≤ ((modFivePrimeDivisors Q).card : ℝ) * Real.log (2 * β + 1 : ℝ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hb_le_log (Nat.cast_nonneg _)

/-- Section 3, Equation `(7)` (`main.tex:364–367`): under $n = 5^\alpha 3^{2\beta} Q^{2\beta}$ with
$Q$ square-free, $\gcd(3, Q) = \gcd(5, Q) = 1$, and $\beta \ge 1$, Yamada's bound yields
$3^{2\beta - 1} - 1 \le \ln(2\beta + 1)(4\beta^2 + 2\beta + 3)$. -/
theorem section_3_eq_3_5 {n α β Q : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hQ : Squarefree Q) (h3Q : Nat.Coprime 3 Q) (h5Q : Nat.Coprime 5 Q) (hβ : 1 ≤ β)
    (hn : n = 5 ^ α * 3 ^ (2 * β) * Q ^ (2 * β)) :
    ((3 ^ (2 * β - 1) - 1 : ℕ) : ℝ) ≤
      Real.log (2 * β + 1 : ℝ) * ((4 * β ^ 2 + 2 * β + 3 : ℕ) : ℝ) := by
  have h34 := section_3_eq_3_4 ho hp hQ h3Q h5Q hβ hn
  have hlog_pos : 0 < Real.log (2 * β + 1 : ℝ) := by
    apply Real.log_pos
    have hβ_real : (1 : ℝ) ≤ (β : ℝ) := Nat.one_le_cast.mpr hβ
    linarith
  have h3Q_sq : Squarefree (3 * Q) :=
    Nat.squarefree_mul_iff.mpr ⟨h3Q, Nat.prime_three.squarefree, hQ⟩
  have h5_not_3Q : ¬ 5 ∣ 3 * Q := by
    intro h
    rcases Nat.prime_five.dvd_mul.mp h with h53 | h5Q_dvd
    · norm_num at h53
    · exact (Nat.prime_five.coprime_iff_not_dvd.mp h5Q) h5Q_dvd
  have hnM : n = 5 ^ α * (3 * Q) ^ (2 * β) := by rw [hn, mul_pow, mul_assoc]
  have hyamada : n.primeFactors.card ≤ 4 * β ^ 2 + 2 * β + 3 :=
    lemma_2_7_of_eq_prime_pow_mul_squarefree_pow ho hp Nat.prime_five h3Q_sq h5_not_3Q hβ hnM
  have hS_le_n : (modFivePrimeDivisors Q).card ≤ n.primeFactors.card := by
    refine Finset.card_le_card fun q hq ↦ ?_
    have hqQ : q ∈ Q.primeFactors := (mem_modFivePrimeDivisors_iff.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqQ
    have hq_dvd_n : q ∣ n := by
      rw [hn]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqQ) (by omega)) _
    exact Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_n, hp.2.ne'⟩
  have hS_le_bound : ((modFivePrimeDivisors Q).card : ℝ) ≤ ((4 * β ^ 2 + 2 * β + 3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hS_le_n.trans hyamada)
  have hmul : ((3 ^ (2 * β - 1) - 1 : ℕ) : ℝ) ≤
      ((modFivePrimeDivisors Q).card : ℝ) * Real.log (2 * β + 1 : ℝ) :=
    (div_le_iff₀ hlog_pos).mp h34
  calc
    ((3 ^ (2 * β - 1) - 1 : ℕ) : ℝ)
        ≤ ((modFivePrimeDivisors Q).card : ℝ) * Real.log (2 * β + 1 : ℝ) := hmul
    _ = Real.log (2 * β + 1 : ℝ) * ((modFivePrimeDivisors Q).card : ℝ) := mul_comm _ _
    _ ≤ Real.log (2 * β + 1 : ℝ) * ((4 * β ^ 2 + 2 * β + 3 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hS_le_bound hlog_pos.le

private lemma poly_lt_three_pow_sub_one {β : ℕ} (hβ : 4 ≤ β) :
    2 * β * (4 * β ^ 2 + 2 * β + 3) < 3 ^ (2 * β - 1) - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hβ
  induction k with
  | zero => norm_num
  | succ k ih =>
    set m := k + 4
    have hm4 : 4 ≤ m := by omega
    have hstep : 3 ^ (2 * (k + 1 + 4) - 1) = 9 * 3 ^ (2 * m - 1) := by
      have hexp : 2 * (k + 1 + 4) - 1 = (2 * m - 1) + 2 := by omega
      rw [hexp, pow_add]
      ring
    have hpow_pos : 1 ≤ 3 ^ (2 * m - 1) := Nat.one_le_pow _ _ (by decide)
    have hsub : 3 ^ (2 * (k + 1 + 4) - 1) - 1 = 9 * (3 ^ (2 * m - 1) - 1) + 8 := by
      omega
    have hpoly : 2 * (m + 1) * (4 * (m + 1) ^ 2 + 2 * (m + 1) + 3) ≤
        9 * (2 * m * (4 * m ^ 2 + 2 * m + 3)) + 8 := by
      nlinarith
    have hm_eq : k + 1 + 4 = m + 1 := by omega
    rw [hsub, hm_eq]
    omega

/-- Theorem 1.1 (`main.tex:209–216`, Section 1 and Section 3): there is no odd perfect number of
the form $n = 5^\alpha M^{2\beta}$ where $M$ is square-free and $5 \nmid M$. -/
theorem theorem_1_1 {n α β M : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hM : Squarefree M) (h5M : ¬ 5 ∣ M) (hn : n = 5 ^ α * M ^ (2 * β)) : False := by
  rcases eq_or_ne β 0 with rfl | hβ0
  · rw [mul_zero, pow_zero, mul_one] at hn
    have hsub : n.primeFactors ⊆ {5} := by
      intro q hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq5 := (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_five).mp
        (hq_pr.dvd_of_dvd_pow (hn ▸ Nat.dvd_of_mem_primeFactors hq))
      simp [hq5]
    have hle : n.primeFactors.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    have hge := lemma_2_1 ho hp
    omega
  · have hβ : 1 ≤ β := Nat.pos_of_ne_zero hβ0
    obtain ⟨Q, _, hQ, h3Q, h5Q, _, _, hnQ⟩ := section_3_three_mul_decomp ho hp hM h5M hn
    have h35 := section_3_eq_3_5 ho hp hQ h3Q h5Q hβ hnQ
    have hβ_lt3 : β < 3 := by
      by_contra! hβ3
      rcases eq_or_lt_of_le hβ3 with rfl | hβ4
      · have hexp2 : (7 : ℝ) < Real.exp 2 := by
          have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]
            norm_num
          rw [h2]
          nlinarith
        have hlog7 : Real.log 7 < 2 := by
          calc
            Real.log 7 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) hexp2
            _ = 2 := Real.log_exp 2
        norm_num at h35
        linarith
      · have hlog_le : Real.log (2 * β + 1 : ℝ) ≤ (2 * β : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 * β + 1 : ℝ))
          linarith
        have hlt_nat : 2 * β * (4 * β ^ 2 + 2 * β + 3) < 3 ^ (2 * β - 1) - 1 :=
          poly_lt_three_pow_sub_one hβ4
        have hlt_real : (2 * β : ℝ) * ((4 * β ^ 2 + 2 * β + 3 : ℕ) : ℝ) <
            ((3 ^ (2 * β - 1) - 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt_nat
        have hmul_le : Real.log (2 * β + 1 : ℝ) * ((4 * β ^ 2 + 2 * β + 3 : ℕ) : ℝ) ≤
            (2 * β : ℝ) * ((4 * β ^ 2 + 2 * β + 3 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_le (Nat.cast_nonneg _)
        linarith
    obtain ⟨hnot3, _, h3_exact_α⟩ := section_3_eq_3_3 ho hp hQ h3Q h5Q hβ hnQ
    interval_cases β
    · exact hnot3 ⟨1, by rfl⟩
    · have hα_ge2 : 2 ≤ α := by
        have h27 : 27 ∣ α + 1 := by simpa using h3_exact_α.dvd
        have hle := Nat.le_of_dvd (by omega) h27
        omega
      have h5sq_dvd : 5 ^ 2 ∣ n := by
        rw [hnQ]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 5 hα_ge2) _) _
      have h3pow_dvd : 3 ^ 4 ∣ n := by
        rw [hnQ]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _
      have hsig34 : σ 1 (3 ^ 4) = 121 := by
        rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
        decide
      have h11_dvd_n : 11 ∣ n := by
        have hsig_dvd : σ 1 (3 ^ 4) ∣ σ 1 n := by
          rw [sigma_one_decomp_five_three_Q hQ h3Q h5Q hnQ]
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        rw [hsig34, hp.sigma_one_eq_two_mul] at hsig_dvd
        have h11_2n : 11 ∣ 2 * n := (by decide : 11 ∣ 121).trans hsig_dvd
        exact (by decide : Nat.Coprime 11 2).dvd_of_dvd_mul_left h11_2n
      have h11_dvd_Q : 11 ∣ Q := by
        rw [hnQ] at h11_dvd_n
        have h11_pr : Nat.Prime 11 := by decide
        have hcop11 : Nat.Coprime 11 (5 ^ α * 3 ^ 4) :=
          ((by decide : Nat.Coprime 11 5).pow_right α).mul_right
            ((by decide : Nat.Coprime 11 3).pow_right 4)
        exact h11_pr.dvd_of_dvd_pow (hcop11.dvd_of_dvd_mul_left h11_dvd_n)
      have h11sq_dvd : 11 ^ 2 ∣ n := by
        rw [hnQ]
        have h11_4 : 11 ^ 4 ∣ Q ^ 4 := pow_dvd_pow_of_dvd h11_dvd_Q 4
        exact dvd_mul_of_dvd_right ((Nat.pow_dvd_pow 11 (by decide : 2 ≤ 4)).trans h11_4) _
      have hdvd_ab : 3 ^ 4 * 5 ^ 2 * 11 ^ 2 ∣ n := by
        have h1 : 3 ^ 4 * 5 ^ 2 ∣ n :=
          (by decide : Nat.Coprime (3 ^ 4) (5 ^ 2)).mul_dvd_of_dvd_of_dvd h3pow_dvd h5sq_dvd
        exact (by decide : Nat.Coprime (3 ^ 4 * 5 ^ 2) (11 ^ 2)).mul_dvd_of_dvd_of_dvd h1 h11sq_dvd
      exact hp.not_dvd_of_abundant Nat.abundant_three_pow_four_mul_five_sq_mul_eleven_sq hdvd_ab

end Papers.arxiv_2304_04109
