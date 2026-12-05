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
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddEulerFactor
import PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.CyclotomicThree
import PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.SigmaValuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_04109.CyclotomicGoodPrimes

/-!
# Structural Exclusions for Odd Perfect Numbers (Lemmas 2.1–2.2)

Formalizes the classical structural lemmas 2.1 and 2.2 from Section 2 of L. H. Gallardo and
O. Rahavandrainy, *On odd perfect numbers of special forms*, `arXiv:2304.04109v1`
(*Aportaciones Matemáticas Investigación* 20, 2011, 109–115), proved unconditionally under
standard Lean axioms:

- `Papers.arxiv_2304_04109.lemma_2_1`: Sylvester's lower bound $\omega(n) \ge 3$ for any odd
  perfect number $n$.
- `Papers.arxiv_2304_04109.lemma_2_2`: Steuerwald–Kanold impossibility of an odd perfect number
  of the form $n = p^\alpha c^2$ with $c$ square-free.

## Source correspondence

- `main.tex` (`arXiv:2304.04109v1`):
  - Lemma 2.1 (`\label{L2.1}`, lines 295–298): `lemma_2_1`
  - Lemma 2.2 (`\label{L2.2}`, lines 299–302): `lemma_2_2`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04109

open Finset
open scoped ArithmeticFunction.sigma

/-- Lemma 2.1 (`\label{L2.1}`, Sylvester 1888): there is no odd perfect number with fewer than
$3$ distinct prime divisors. -/
theorem lemma_2_1 {n : ℕ} (ho : Odd n) (hp : n.Perfect) : 3 ≤ n.primeFactors.card :=
  Nat.three_le_card_primeFactors_of_odd_of_two_le_abundancyIndex ho hp.abundancyIndex_eq_two.ge

private lemma sigma_one_prime_sq {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  simp [Finset.sum_range_succ]
  ring

private lemma odd_prime_sq_add_self_add_one (q : ℕ) : Odd (q ^ 2 + q + 1) := by
  simpa [PaperLib.Nat.cyclotomicEval_three] using PaperLib.Nat.odd_cyclotomicEval_three q

private lemma not_sq_prime_sq_add_self_add_one {q m : ℕ} (hq : 1 ≤ q) :
    q ^ 2 + q + 1 ≠ m ^ 2 := by
  intro heq
  have hlt1 : q ^ 2 < m ^ 2 := by nlinarith
  have hlt2 : m ^ 2 < (q + 1) ^ 2 := by nlinarith
  have hm_gt : q < m := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlt1
  have hm_lt : m < q + 1 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlt2
  omega

private lemma prod_squarefree_primeFactors {m : ℕ} (hm0 : m ≠ 0) (hc : Squarefree m) :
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

private lemma exists_coprime_squarefree_decomp {n p α c : ℕ} (ho : Odd n) (hp : n.Perfect)
    (hpr : p.Prime) (hc : Squarefree c) (hn : n = p ^ α * c ^ 2) :
    ∃ e m : ℕ, p.Coprime m ∧ Squarefree m ∧ Odd m ∧ m ≠ 0 ∧
      p % 4 = 1 ∧ 1 ≤ e ∧ p ≠ 3 ∧ n = p ^ e * m ^ 2 := by
  have hc_odd : Odd c :=
    ho.of_dvd_nat (hn ▸ dvd_mul_of_dvd_right (dvd_pow_self c (by decide)) _)
  obtain ⟨e, m, hcop, hmsq, hmodd, hneq⟩ :
      ∃ e m : ℕ, p.Coprime m ∧ Squarefree m ∧ Odd m ∧ n = p ^ e * m ^ 2 := by
    by_cases hpc : p ∣ c
    · obtain ⟨d, rfl⟩ := hpc
      have hpd_not : ¬ p ∣ d := fun hpd ↦
        (Nat.prime_iff.mp hpr).not_isUnit (hc p (mul_dvd_mul_left p hpd))
      refine ⟨α + 2, d, hpr.coprime_iff_not_dvd.mpr hpd_not, hc.of_mul_right,
        hc_odd.of_dvd_nat (dvd_mul_left d p), ?_⟩
      rw [hn]
      ring
    · exact ⟨α, c, hpr.coprime_iff_not_dvd.mpr hpc, hc, hc_odd, hn⟩
  have hm0 : m ≠ 0 := Nat.ne_zero_of_prime_of_coprime hpr hcop
  have he_odd : Odd e := by
    have hspec_odd := hp.odd_factorization_eulerSpecialPrime ho
    have hsp_eq : n.eulerSpecialPrime = p := by
      by_contra hne
      exact (Nat.not_even_iff_odd.mpr hspec_odd)
        (Nat.even_factorization_of_eq_prime_pow_mul_sq hpr hm0 hneq hne)
    rwa [hsp_eq, Nat.factorization_eq_of_eq_prime_pow_mul_sq hpr hcop hm0 hneq] at hspec_odd
  have hfac_p : n.factorization p = e :=
    Nat.factorization_eq_of_eq_prime_pow_mul_sq hpr hcop hm0 hneq
  have hp4 : p % 4 = 1 :=
    hp.prime_mod_four_eq_one_of_odd_factorization ho (hfac_p ▸ he_odd)
  have hp3 : p ≠ 3 := by omega
  have he_pos : 1 ≤ e := by obtain ⟨k, hk⟩ := he_odd; omega
  exact ⟨e, m, hcop, hmsq, hmodd, hm0, hp4, he_pos, hp3, hneq⟩

private lemma abundancyIndex_prime_pow_lt_div_pred {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p ^ e).abundancyIndex : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := by positivity
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hcast : ((p ^ e).abundancyIndex : ℝ) =
      ((p : ℝ) ^ (e + 1) - 1) / ((p : ℝ) ^ e * ((p : ℝ) - 1)) := by
    exact_mod_cast hp.abundancyIndex_pow_eq_sub_div e
  rw [hcast, div_lt_div_iff₀ (mul_pos hpe_pos hsub_pos) hsub_pos]
  have hpow : (p : ℝ) ^ (e + 1) = (p : ℝ) ^ e * (p : ℝ) := pow_succ (p : ℝ) e
  nlinarith

private lemma prime_ratio_le_of_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℝ) / ((b : ℝ) - 1) ≤ (a : ℝ) / ((a : ℝ) - 1) := by
  have ha_r : (2 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr ha
  have hb_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma cyclotomicThree_ratio_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((b : ℝ) ^ 2 + (b : ℝ) + 1) / (b : ℝ) ^ 2 ≤ ((a : ℝ) ^ 2 + (a : ℝ) + 1) / (a : ℝ) ^ 2 := by
  have ha_r : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have hb_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hb_pos) (sq_pos_of_pos ha_pos)]
  have h1 : 0 ≤ (a : ℝ) * (b : ℝ) * ((b : ℝ) - (a : ℝ)) := by
    have : 0 ≤ (b : ℝ) - (a : ℝ) := by linarith
    positivity
  have h2 : 0 ≤ ((b : ℝ) - (a : ℝ)) * ((b : ℝ) + (a : ℝ)) := by
    have : 0 ≤ (b : ℝ) - (a : ℝ) := by linarith
    positivity
  linarith

private lemma one_le_cyclotomicThree_ratio {r : ℕ} (hr : 1 ≤ r) :
    (1 : ℝ) ≤ ((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2 := by
  have hr_r : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  rw [one_le_div hr2_pos]
  nlinarith

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hs_nn (ha_nn.trans (hfg a (Finset.mem_insert_self a s)))

private lemma geom_fifteen_third_tail {k : ℕ} :
    ∏ j ∈ range k, (1 + (1 : ℝ) / (15 * (3 : ℝ) ^ j)) ≤ 17 / 15 := by
  have hgen : ∀ m n : ℕ,
      ∏ j ∈ range n, (1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (m + j))) ≤
        1 + (2 : ℝ) / (15 * (3 : ℝ) ^ m) := by
    intro m n
    induction n generalizing m with
    | zero =>
      simp only [range_zero, prod_empty]
      linarith [show (0 : ℝ) < (2 : ℝ) / (15 * (3 : ℝ) ^ m) by positivity]
    | succ n ih =>
      rw [prod_range_succ']
      have ih' := ih (m + 1)
      have hconv : ∀ j ∈ range n,
          1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (m + 1 + j)) =
            1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (m + (j + 1))) := by
        intro j _
        rw [show m + 1 + j = m + (j + 1) by omega]
      rw [Finset.prod_congr rfl hconv] at ih'
      have hterm_nn : 0 ≤ 1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (m + 0)) := by positivity
      have hstep :
          (1 + (2 : ℝ) / (15 * (3 : ℝ) ^ (m + 1))) * (1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (m + 0))) ≤
            1 + (2 : ℝ) / (15 * (3 : ℝ) ^ m) := by
        have hp3 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hpos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
        have h1 : (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m := by ring
        rw [h1]
        have hdiff :
            (1 + 2 / (15 * (3 : ℝ) ^ m)) -
              (1 + 2 / (15 * (3 * (3 : ℝ) ^ m))) * (1 + 1 / (15 * (3 : ℝ) ^ (m + 0))) =
              (15 * (3 : ℝ) ^ m - 2) / (675 * ((3 : ℝ) ^ m) ^ 2) := by
          have h0 : (3 : ℝ) ^ (m + 0) = (3 : ℝ) ^ m := by ring
          rw [h0]
          field_simp
          ring
        have hnonneg : 0 ≤ (15 * (3 : ℝ) ^ m - 2) / (675 * ((3 : ℝ) ^ m) ^ 2) := by
          have : 0 ≤ 15 * (3 : ℝ) ^ m - 2 := by linarith
          positivity
        linarith
      calc
        (∏ j ∈ range n, (1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (m + (j + 1))))) *
            (1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (m + 0)))
            ≤ (1 + (2 : ℝ) / (15 * (3 : ℝ) ^ (m + 1))) * (1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (m + 0))) :=
              mul_le_mul_of_nonneg_right ih' hterm_nn
        _ ≤ 1 + (2 : ℝ) / (15 * (3 : ℝ) ^ m) := hstep
  have h0 := hgen 0 k
  have hconv0 : ∀ j ∈ range k,
      1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (0 + j)) = 1 + (1 : ℝ) / (15 * (3 : ℝ) ^ j) := by
    intro j _
    rw [show 0 + j = j by omega]
  rw [Finset.prod_congr rfl hconv0] at h0
  norm_num at h0 ⊢
  exact h0

private lemma cyclotomicThree_ratio_le_of_lower_bound {r b : ℕ} (hb : 4 ≤ b) (hbr : b ≤ r) :
    ((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2 ≤ 1 + (3 : ℝ) / (b : ℝ) := by
  have hb_r : (4 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.mpr hb
  have hr_r : (b : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hbr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
  have : ((r : ℝ) ^ 2 + (r : ℝ) + 1) * (b : ℝ) ≤ ((b : ℝ) + 3) * (r : ℝ) ^ 2 := by nlinarith
  calc
    (r : ℝ) ^ 2 + (r : ℝ) + 1 = (((r : ℝ) ^ 2 + (r : ℝ) + 1) * (b : ℝ)) / (b : ℝ) := by
      field_simp
    _ ≤ (((b : ℝ) + 3) * (r : ℝ) ^ 2) / (b : ℝ) := div_le_div_of_nonneg_right this hb_pos.le
    _ = (1 + 3 / (b : ℝ)) * (r : ℝ) ^ 2 := by field_simp

private lemma cyclotomicThree_ratio_le_of_forty_five_mul_three_pow {r i : ℕ}
    (hr : 45 * 3 ^ i ≤ r) :
    ((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2 ≤ 1 + (1 : ℝ) / (15 * (3 : ℝ) ^ i) := by
  have hb : 4 ≤ 45 * 3 ^ i := by
    have : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by decide)
    omega
  have hstep := cyclotomicThree_ratio_le_of_lower_bound hb hr
  have hcast : ((45 * 3 ^ i : ℕ) : ℝ) = 45 * (3 : ℝ) ^ i := by push_cast; rfl
  rw [hcast] at hstep
  have heq : (3 : ℝ) / (45 * (3 : ℝ) ^ i) = 1 / (15 * (3 : ℝ) ^ i) := by
    have hpos : (0 : ℝ) < (3 : ℝ) ^ i := by positivity
    field_simp
    ring
  linarith

private lemma forty_five_mul_three_pow_sq_le_thirteen_pow {j : ℕ} (hj : 1 ≤ j) :
    (45 * 3 ^ (j - 1)) ^ 2 + 45 * 3 ^ (j - 1) + 1 ≤ 13 ^ (2 * j + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hpow3 : 45 * 3 ^ (1 + (d + 1) - 1) = 3 * (45 * 3 ^ (1 + d - 1)) := by
      rw [show 1 + (d + 1) - 1 = (1 + d - 1) + 1 by omega, pow_succ']
      ring
    have hpow13 : 13 ^ (2 * (1 + (d + 1)) + 1) = 169 * 13 ^ (2 * (1 + d) + 1) := by
      rw [show 2 * (1 + (d + 1)) + 1 = (2 * (1 + d) + 1) + 2 by omega, pow_add]
      ring
    rw [hpow3, hpow13]
    nlinarith

private lemma odd_prime_pow_dvd_prod_cyclotomicThree_of_coprime {S : Finset ℕ}
    (hS : ∀ r ∈ S, r.Prime) {p e : ℕ} (hpr : p.Prime)
    (hdvd : ∏ r ∈ S, (r ^ 2 + r + 1) ∣ p ^ e * ∏ r ∈ S, r ^ 2)
    (hno : ∀ r ∈ S, ∀ q ∈ S, ¬ q ∣ r ^ 2 + r + 1) :
    ∀ r ∈ S, ∃ a : ℕ, Odd a ∧ 1 ≤ a ∧ r ^ 2 + r + 1 = p ^ a := by
  intro r hr
  have hr_pr : r.Prime := hS r hr
  set m := r ^ 2 + r + 1
  have hm_dvd : m ∣ p ^ e * ∏ u ∈ S, u ^ 2 :=
    (Finset.dvd_prod_of_mem (fun u ↦ u ^ 2 + u + 1) hr).trans hdvd
  have hcop_prod : m.Coprime (∏ u ∈ S, u ^ 2) := by
    refine Nat.Coprime.prod_right fun u hu ↦ ?_
    exact ((hS u hu).coprime_iff_not_dvd.mpr (hno r hr u hu)).symm.pow_right 2
  have hm_dvd_pe : m ∣ p ^ e := hcop_prod.dvd_of_dvd_mul_right hm_dvd
  obtain ⟨a, _, ha_eq⟩ := (Nat.dvd_prime_pow hpr).mp hm_dvd_pe
  have ha_pos : 1 ≤ a := by
    by_contra! ha0
    interval_cases a
    simp only [pow_zero, m] at ha_eq
    have := hr_pr.two_le
    nlinarith
  have ha_odd : Odd a := by
    by_contra ha_even
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ha_even
    rw [hk, ← two_mul, pow_mul'] at ha_eq
    exact not_sq_prime_sq_add_self_add_one hr_pr.one_lt.le ha_eq
  exact ⟨a, ha_odd, ha_pos, ha_eq⟩

private lemma fin_prod_congr_eq {k n : ℕ} (h : k = n) (f : Fin k → ℝ) :
    ∏ i : Fin k, f i = ∏ i : Fin n, f (i.cast h.symm) := by
  subst h; rfl

private lemma finset_prod_eq_orderIsoOfFin (S : Finset ℕ) (g : ℕ → ℝ) :
    ∏ x ∈ S, g x = ∏ i : Fin S.card, g (S.orderIsoOfFin rfl i : ℕ) := by
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  refine (Finset.prod_bij (fun (i : Fin S.card) _ ↦ (e i : ℕ))
    (fun i _ ↦ (e i).2)
    (fun i _ j _ hij ↦ e.injective (Subtype.ext hij))
    (fun x hx ↦ ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ ↦ rfl)).symm

private lemma prod_cyclotomicThree_ratio_le_of_eq_prime_pow {S : Finset ℕ}
    (hS : ∀ r ∈ S, r.Prime ∧ 23 ≤ r) {p : ℕ} (hp13 : 13 ≤ p)
    (hpow : ∀ r ∈ S, ∃ a : ℕ, Odd a ∧ 1 ≤ a ∧ r ^ 2 + r + 1 = p ^ a) :
    ∏ r ∈ S, ((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2 ≤ (553 / 529 : ℝ) * (17 / 15) := by
  rcases eq_or_ne S.card 0 with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]
    norm_num
  · set k := S.card
    let e : Fin k ≃o S := S.orderIsoOfFin rfl
    let r : Fin k → ℕ := fun i ↦ (e i : ℕ)
    have hr_mem : ∀ i : Fin k, r i ∈ S := fun i ↦ (e i).2
    have hr_lt : ∀ {i j : Fin k}, i < j → r i < r j := fun hij ↦ e.lt_iff_lt.mpr hij
    have hexp : ∀ i : Fin k, ∃ a : ℕ, Odd a ∧ 1 ≤ a ∧ (r i) ^ 2 + r i + 1 = p ^ a :=
      fun i ↦ hpow (r i) (hr_mem i)
    choose a ha_odd ha_pos ha_eq using hexp
    have ha_strict : ∀ {i j : Fin k}, i < j → a i < a j := by
      intro i j hij
      have hrij := hr_lt hij
      have hlt_pow : p ^ a i < p ^ a j := by
        rw [← ha_eq i, ← ha_eq j]
        nlinarith
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).mp hlt_pow
    have ha_lb : ∀ i : Fin k, 2 * (i : ℕ) + 1 ≤ a i := by
      intro ⟨i, hi⟩
      induction i with
      | zero => exact ha_pos ⟨0, hi⟩
      | succ m ih =>
        have hlt_a := ha_strict (i := ⟨m, by omega⟩) (j := ⟨m + 1, hi⟩) (Nat.lt_succ_self m)
        have hm_lb := ih (by omega)
        obtain ⟨u, hu⟩ := ha_odd ⟨m, by omega⟩
        obtain ⟨v, hv⟩ := ha_odd ⟨m + 1, hi⟩
        dsimp only at hlt_a hm_lb hu hv ⊢
        omega
    let g : ℕ → ℝ := fun x ↦ ((x : ℝ) ^ 2 + (x : ℝ) + 1) / (x : ℝ) ^ 2
    rw [finset_prod_eq_orderIsoOfFin S g]
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [fin_prod_congr_eq hm, Fin.prod_univ_succ]
    let r' : Fin (m + 1) → ℕ := fun i ↦ r (i.cast hm.symm)
    change g (r' 0) * ∏ i : Fin m, g (r' i.succ) ≤ _
    have hg0 : g (r' 0) ≤ 553 / 529 := by
      have h23 := (hS (r' 0) (hr_mem _)).2
      have hle := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 23) h23
      norm_num at hle
      exact hle
    have htail : ∏ i : Fin m, g (r' i.succ) ≤ 17 / 15 := by
      have hle_each : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          g (r' i.succ) ≤ 1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (i : ℕ)) := by
        intro i _
        have hi1 : 1 ≤ (i : ℕ) + 1 := by omega
        have hpow_le : (45 * 3 ^ ((i : ℕ) + 1 - 1)) ^ 2 + 45 * 3 ^ ((i : ℕ) + 1 - 1) + 1 ≤
            (r' i.succ) ^ 2 + r' i.succ + 1 := by
          calc
            (45 * 3 ^ ((i : ℕ) + 1 - 1)) ^ 2 + 45 * 3 ^ ((i : ℕ) + 1 - 1) + 1
                ≤ 13 ^ (2 * ((i : ℕ) + 1) + 1) := forty_five_mul_three_pow_sq_le_thirteen_pow hi1
            _ ≤ p ^ (2 * ((i : ℕ) + 1) + 1) := Nat.pow_le_pow_left hp13 _
            _ ≤ p ^ a (i.succ.cast hm.symm) :=
                Nat.pow_le_pow_right (by omega) (ha_lb (i.succ.cast hm.symm))
            _ = (r' i.succ) ^ 2 + r' i.succ + 1 := (ha_eq _).symm
        have hr_ge : 45 * 3 ^ (i : ℕ) ≤ r' i.succ := by
          rw [show (i : ℕ) + 1 - 1 = (i : ℕ) by omega] at hpow_le
          by_contra! hlt
          nlinarith
        exact cyclotomicThree_ratio_le_of_forty_five_mul_three_pow hr_ge
      have hprod_le : ∏ i : Fin m, g (r' i.succ) ≤
          ∏ i : Fin m, (1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (i : ℕ))) :=
        finset_prod_le_prod_of_nonneg Finset.univ (fun i _ ↦ zero_le_one.trans
          (one_le_cyclotomicThree_ratio (hS (r' i.succ) (hr_mem _)).1.one_lt.le)) hle_each
      have hfin_range :
          ∏ i : Fin m, (1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (i : ℕ))) =
            ∏ j ∈ range m, (1 + (1 : ℝ) / (15 * (3 : ℝ) ^ j)) := by
        refine Finset.prod_bij (fun (i : Fin m) _ ↦ (i : ℕ))
          (fun i _ ↦ Finset.mem_range.mpr i.2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hfin_range] at hprod_le
      exact hprod_le.trans geom_fifteen_third_tail
    have hg0_nn : 0 ≤ g (r' 0) := zero_le_one.trans
      (one_le_cyclotomicThree_ratio (hS (r' 0) (hr_mem _)).1.one_lt.le)
    have htail_nn : 0 ≤ ∏ i : Fin m, g (r' i.succ) := Finset.prod_nonneg fun i _ ↦
      zero_le_one.trans (one_le_cyclotomicThree_ratio (hS (r' i.succ) (hr_mem _)).1.one_lt.le)
    exact mul_le_mul hg0 htail htail_nn (by norm_num)

private lemma prod_cyclotomicThree_ratio_le_two_of_le_two {A : Finset ℕ} (hA2 : A.card ≤ 2)
    (hA_pr : ∀ r ∈ A, r.Prime) {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b)
    (hmin : ∀ r ∈ A, a ≤ r) (hsecond : ∀ r ∈ A, ∀ q ∈ A, r < q → b ≤ q) :
    ∏ r ∈ A, ((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2 ≤
      (((a : ℝ) ^ 2 + (a : ℝ) + 1) / (a : ℝ) ^ 2) *
        (((b : ℝ) ^ 2 + (b : ℝ) + 1) / (b : ℝ) ^ 2) := by
  let g : ℕ → ℝ := fun r ↦ ((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2
  have hb_ge1 : 1 ≤ b := ha.trans hb
  rcases eq_or_ne A.card 0 with h0 | hne0
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]
    have hga := one_le_cyclotomicThree_ratio ha
    have hgb := one_le_cyclotomicThree_ratio hb_ge1
    nlinarith
  · rcases eq_or_ne A.card 1 with h1 | hne1
    · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp h1
      rw [hr₀, Finset.prod_singleton]
      have hr₀_mem : r₀ ∈ A := hr₀ ▸ Finset.mem_singleton_self r₀
      have hgr₀ := cyclotomicThree_ratio_le_of_le ha (hmin r₀ hr₀_mem)
      have hgb := one_le_cyclotomicThree_ratio hb_ge1
      have hgr₀_nn : 0 ≤ g r₀ :=
        zero_le_one.trans (one_le_cyclotomicThree_ratio (hA_pr r₀ hr₀_mem).one_lt.le)
      calc
        g r₀ = g r₀ * 1 := (mul_one _).symm
        _ ≤ g a * g b := mul_le_mul hgr₀ hgb zero_le_one (by positivity)
    · have hcard2 : A.card = 2 := by omega
      obtain ⟨r₀, r₁, hne, hA_eq⟩ := Finset.card_eq_two.mp hcard2
      rw [hA_eq, Finset.prod_pair hne]
      have hr₀_mem : r₀ ∈ A := hA_eq ▸ Finset.mem_insert_self r₀ {r₁}
      have hr₁_mem : r₁ ∈ A := hA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₁)
      rcases lt_trichotomy r₀ r₁ with hlt | rfl | hgt
      · have ha_le : a ≤ r₀ := hmin r₀ hr₀_mem
        have hb_le : b ≤ r₁ := hsecond r₀ hr₀_mem r₁ hr₁_mem hlt
        exact mul_le_mul (cyclotomicThree_ratio_le_of_le ha ha_le)
          (cyclotomicThree_ratio_le_of_le hb_ge1 hb_le)
          (zero_le_one.trans (one_le_cyclotomicThree_ratio (hA_pr r₁ hr₁_mem).one_lt.le))
          (by positivity)
      · exact False.elim (hne rfl)
      · have ha_le : a ≤ r₁ := hmin r₁ hr₁_mem
        have hb_le : b ≤ r₀ := hsecond r₁ hr₁_mem r₀ hr₀_mem hgt
        rw [mul_comm (g r₀)]
        exact mul_le_mul (cyclotomicThree_ratio_le_of_le ha ha_le)
          (cyclotomicThree_ratio_le_of_le hb_ge1 hb_le)
          (zero_le_one.trans (one_le_cyclotomicThree_ratio (hA_pr r₀ hr₀_mem).one_lt.le))
          (by positivity)

private lemma geom_three_half_tail_from_nine {k : ℕ} :
    ∏ j ∈ range k, (1 + (3 : ℝ) / (2 : ℝ) ^ (j + 9)) ≤ 260 / 256 := by
  have hgen : ∀ m n : ℕ, 2 ≤ m →
      ∏ j ∈ range n, (1 + (3 : ℝ) / (2 : ℝ) ^ (m + j + 2)) ≤ 1 + (4 : ℝ) / (2 : ℝ) ^ (m + 1) := by
    intro m n hm2
    induction n generalizing m with
    | zero =>
      simp only [range_zero, prod_empty]
      linarith [show (0 : ℝ) < (4 : ℝ) / (2 : ℝ) ^ (m + 1) by positivity]
    | succ n ih =>
      rw [prod_range_succ']
      have ih' := ih (m + 1) (by omega)
      have hconv : ∀ j ∈ range n,
          1 + (3 : ℝ) / (2 : ℝ) ^ (m + 1 + j + 2) = 1 + (3 : ℝ) / (2 : ℝ) ^ (m + (j + 1) + 2) := by
        intro j _
        rw [show m + 1 + j + 2 = m + (j + 1) + 2 by omega]
      rw [Finset.prod_congr rfl hconv] at ih'
      have hterm_nn : 0 ≤ 1 + (3 : ℝ) / (2 : ℝ) ^ (m + 0 + 2) := by positivity
      have hstep :
          (1 + (4 : ℝ) / (2 : ℝ) ^ (m + 2)) * (1 + (3 : ℝ) / (2 : ℝ) ^ (m + 0 + 2)) ≤
            1 + (4 : ℝ) / (2 : ℝ) ^ (m + 1) := by
        have hp2 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
          have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm2
          norm_num at this
          exact this
        have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have h1 : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by ring
        have h3 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
        rw [h1, h3]
        have hdiff :
            (1 + 4 / (2 * (2 : ℝ) ^ m)) -
              (1 + 4 / (4 * (2 : ℝ) ^ m)) * (1 + 3 / (4 * (2 : ℝ) ^ m)) =
              ((2 : ℝ) ^ m - 3) / (4 * ((2 : ℝ) ^ m) ^ 2) := by
          field_simp
          ring
        have hnonneg : 0 ≤ ((2 : ℝ) ^ m - 3) / (4 * ((2 : ℝ) ^ m) ^ 2) := by
          have : 0 ≤ (2 : ℝ) ^ m - 3 := by linarith
          positivity
        linarith
      calc
        (∏ j ∈ range n, (1 + (3 : ℝ) / (2 : ℝ) ^ (m + (j + 1) + 2))) *
            (1 + (3 : ℝ) / (2 : ℝ) ^ (m + 0 + 2))
            ≤ (1 + (4 : ℝ) / (2 : ℝ) ^ (m + 2)) * (1 + (3 : ℝ) / (2 : ℝ) ^ (m + 0 + 2)) :=
              mul_le_mul_of_nonneg_right ih' hterm_nn
        _ ≤ 1 + (4 : ℝ) / (2 : ℝ) ^ (m + 1) := hstep
  have h7 := hgen 7 k (by decide)
  have hconv7 : ∀ j ∈ range k,
      1 + (3 : ℝ) / (2 : ℝ) ^ (7 + j + 2) = 1 + (3 : ℝ) / (2 : ℝ) ^ (j + 9) := by
    intro j _
    rw [show 7 + j + 2 = j + 9 by omega]
  rw [Finset.prod_congr rfl hconv7] at h7
  norm_num at h7 ⊢
  exact h7

private lemma pow_two_add_nine_sq_le_thirteen_pow {j : ℕ} (hj : 1 ≤ j) :
    (2 ^ (j + 8)) ^ 2 + 2 ^ (j + 8) + 1 ≤ 13 ^ (2 * j + 3) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow2 : 2 ^ (k + 1 + 8) = 2 * 2 ^ (k + 8) := by
      rw [show k + 1 + 8 = (k + 8) + 1 by omega, pow_succ']
    have hpow13 : 13 ^ (2 * (k + 1) + 3) = 169 * 13 ^ (2 * k + 3) := by
      rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega, pow_add]
      ring
    rw [hpow2, hpow13]
    nlinarith

private lemma prod_cyclotomicThree_ratio_le_of_eq_prime_pow_ge89 {S : Finset ℕ}
    (hS : ∀ r ∈ S, r.Prime ∧ 89 ≤ r) {p : ℕ} (hp13 : 13 ≤ p)
    (hpow : ∀ r ∈ S, ∃ a : ℕ, Odd a ∧ 3 ≤ a ∧ r ^ 2 + r + 1 = p ^ a) :
    ∏ r ∈ S, ((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2 ≤ (8011 / 7921 : ℝ) * (260 / 256) := by
  rcases eq_or_ne S.card 0 with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]
    norm_num
  · set k := S.card
    let e : Fin k ≃o S := S.orderIsoOfFin rfl
    let r : Fin k → ℕ := fun i ↦ (e i : ℕ)
    have hr_mem : ∀ i : Fin k, r i ∈ S := fun i ↦ (e i).2
    have hr_lt : ∀ {i j : Fin k}, i < j → r i < r j := fun hij ↦ e.lt_iff_lt.mpr hij
    have hexp : ∀ i : Fin k, ∃ a : ℕ, Odd a ∧ 3 ≤ a ∧ (r i) ^ 2 + r i + 1 = p ^ a :=
      fun i ↦ hpow (r i) (hr_mem i)
    choose a ha_odd ha_pos ha_eq using hexp
    have ha_strict : ∀ {i j : Fin k}, i < j → a i < a j := by
      intro i j hij
      have hrij := hr_lt hij
      have hlt_pow : p ^ a i < p ^ a j := by
        rw [← ha_eq i, ← ha_eq j]
        nlinarith
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).mp hlt_pow
    have ha_lb : ∀ i : Fin k, 2 * (i : ℕ) + 3 ≤ a i := by
      intro ⟨i, hi⟩
      induction i with
      | zero => exact ha_pos ⟨0, hi⟩
      | succ m ih =>
        have hlt_a := ha_strict (i := ⟨m, by omega⟩) (j := ⟨m + 1, hi⟩) (Nat.lt_succ_self m)
        have hm_lb := ih (by omega)
        obtain ⟨u, hu⟩ := ha_odd ⟨m, by omega⟩
        obtain ⟨v, hv⟩ := ha_odd ⟨m + 1, hi⟩
        dsimp only at hlt_a hm_lb hu hv ⊢
        omega
    let g : ℕ → ℝ := fun x ↦ ((x : ℝ) ^ 2 + (x : ℝ) + 1) / (x : ℝ) ^ 2
    rw [finset_prod_eq_orderIsoOfFin S g]
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [fin_prod_congr_eq hm, Fin.prod_univ_succ]
    let r' : Fin (m + 1) → ℕ := fun i ↦ r (i.cast hm.symm)
    change g (r' 0) * ∏ i : Fin m, g (r' i.succ) ≤ _
    have hg0 : g (r' 0) ≤ 8011 / 7921 := by
      have h89 := (hS (r' 0) (hr_mem _)).2
      have hle := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 89) h89
      norm_num at hle
      exact hle
    have htail : ∏ i : Fin m, g (r' i.succ) ≤ 260 / 256 := by
      have hle_each : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          g (r' i.succ) ≤ 1 + (3 : ℝ) / (2 : ℝ) ^ ((i : ℕ) + 9) := by
        intro i _
        have hi1 : 1 ≤ (i : ℕ) + 1 := by omega
        have hpow_le : (2 ^ ((i : ℕ) + 1 + 8)) ^ 2 + 2 ^ ((i : ℕ) + 1 + 8) + 1 ≤
            (r' i.succ) ^ 2 + r' i.succ + 1 := by
          calc
            (2 ^ ((i : ℕ) + 1 + 8)) ^ 2 + 2 ^ ((i : ℕ) + 1 + 8) + 1
                ≤ 13 ^ (2 * ((i : ℕ) + 1) + 3) := pow_two_add_nine_sq_le_thirteen_pow hi1
            _ ≤ p ^ (2 * ((i : ℕ) + 1) + 3) := Nat.pow_le_pow_left hp13 _
            _ ≤ p ^ a (i.succ.cast hm.symm) :=
                Nat.pow_le_pow_right (by omega) (ha_lb (i.succ.cast hm.symm))
            _ = (r' i.succ) ^ 2 + r' i.succ + 1 := (ha_eq _).symm
        have hr_ge : 2 ^ ((i : ℕ) + 9) ≤ r' i.succ := by
          have : (i : ℕ) + 1 + 8 = (i : ℕ) + 9 := by omega
          rw [this] at hpow_le
          by_contra! hlt
          nlinarith
        have h4 : 4 ≤ 2 ^ ((i : ℕ) + 9) := by
          have : 2 ^ 2 ≤ 2 ^ ((i : ℕ) + 9) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hstep := cyclotomicThree_ratio_le_of_lower_bound h4 hr_ge
        have hcast : ((2 ^ ((i : ℕ) + 9) : ℕ) : ℝ) = (2 : ℝ) ^ ((i : ℕ) + 9) := by push_cast; rfl
        rw [hcast] at hstep
        simpa [g, show (i : ℕ) + 9 = (i : ℕ) + 1 + 8 by omega] using hstep
      have hprod_le : ∏ i : Fin m, g (r' i.succ) ≤
          ∏ i : Fin m, (1 + (3 : ℝ) / (2 : ℝ) ^ ((i : ℕ) + 9)) :=
        finset_prod_le_prod_of_nonneg Finset.univ (fun i _ ↦ zero_le_one.trans
          (one_le_cyclotomicThree_ratio (hS (r' i.succ) (hr_mem _)).1.one_lt.le)) hle_each
      have hfin_range :
          ∏ i : Fin m, (1 + (3 : ℝ) / (2 : ℝ) ^ ((i : ℕ) + 9)) =
            ∏ j ∈ range m, (1 + (3 : ℝ) / (2 : ℝ) ^ (j + 9)) := by
        refine Finset.prod_bij (fun (i : Fin m) _ ↦ (i : ℕ))
          (fun i _ ↦ Finset.mem_range.mpr i.2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hfin_range] at hprod_le
      exact hprod_le.trans geom_three_half_tail_from_nine
    have hg0_nn : 0 ≤ g (r' 0) := zero_le_one.trans
      (one_le_cyclotomicThree_ratio (hS (r' 0) (hr_mem _)).1.one_lt.le)
    have htail_nn : 0 ≤ ∏ i : Fin m, g (r' i.succ) := Finset.prod_nonneg fun i _ ↦
      zero_le_one.trans (one_le_cyclotomicThree_ratio (hS (r' i.succ) (hr_mem _)).1.one_lt.le)
    exact mul_le_mul hg0 htail htail_nn (by norm_num)

private lemma prod_cyclotomicThree_ratio_mod_six_eq_five_ge29_le {B : Finset ℕ}
    (hB_pr : ∀ r ∈ B, r.Prime) (hB_mod : ∀ r ∈ B, r % 6 = 5)
    (hB29 : ∀ r ∈ B, 29 ≤ r) (hB_card : B.card ≤ 6) :
    ∏ r ∈ B, ((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2 ≤
      (871 / 841 : ℝ) * (1723 / 1681) * (2257 / 2209) * (2863 / 2809) * (3541 / 3481) *
        (5113 / 5041) := by
  let g : ℕ → ℝ := fun r ↦ ((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2
  have hg_ge1 : ∀ r ∈ B, (1 : ℝ) ≤ g r := fun r hr ↦
    one_le_cyclotomicThree_ratio (hB_pr r hr).one_lt.le
  set k := B.card
  let e : Fin k ≃o B := B.orderIsoOfFin rfl
  let r : Fin k → ℕ := fun i ↦ (e i : ℕ)
  have hr_mem : ∀ i : Fin k, r i ∈ B := fun i ↦ (e i).2
  have hr_lt : ∀ {i j : Fin k}, i < j → r i < r j := fun hij ↦ e.lt_iff_lt.mpr hij
  have hstep6 : ∀ {i j : Fin k}, i < j → r i + 6 ≤ r j := by
    intro i j hij
    have hlt := hr_lt hij
    have hmi := hB_mod (r i) (hr_mem i)
    have hmj := hB_mod (r j) (hr_mem j)
    omega
  rw [finset_prod_eq_orderIsoOfFin B g]
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · rw [fin_prod_congr_eq h0]; simp; norm_num
  · rw [fin_prod_congr_eq h1, Fin.prod_univ_one]
    let r' : Fin 1 → ℕ := fun i ↦ r (i.cast h1.symm)
    change g (r' 0) ≤ _
    have h0 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 29) (hB29 (r' 0) (hr_mem _))
    norm_num at h0 ⊢; linarith
  · rw [fin_prod_congr_eq h2, Fin.prod_univ_two]
    let r' : Fin 2 → ℕ := fun i ↦ r (i.cast h2.symm)
    have hstep6' : ∀ {i j : Fin 2}, i < j → r' i + 6 ≤ r' j := fun hij ↦ hstep6 hij
    change g (r' 0) * g (r' 1) ≤ _
    have h0 : 29 ≤ r' 0 := hB29 (r' 0) (hr_mem _)
    have h1 : 41 ≤ r' 1 := by
      have := hstep6' (by decide : (0 : Fin 2) < 1)
      have hpr1 := hB_pr (r' 1) (hr_mem _)
      have hmod1 := hB_mod (r' 1) (hr_mem _)
      by_contra! h; have : r' 1 = 35 := by omega
      rw [this] at hpr1; norm_num at hpr1
    have g0 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 29) h0
    have g1 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 41) h1
    have p1 := zero_le_one.trans (hg_ge1 (r' 1) (hr_mem _))
    have m1 := mul_le_mul g0 g1 p1 (by positivity)
    norm_num at m1 ⊢; linarith
  · rw [fin_prod_congr_eq h3, Fin.prod_univ_three]
    let r' : Fin 3 → ℕ := fun i ↦ r (i.cast h3.symm)
    have hstep6' : ∀ {i j : Fin 3}, i < j → r' i + 6 ≤ r' j := fun hij ↦ hstep6 hij
    change g (r' 0) * g (r' 1) * g (r' 2) ≤ _
    have h0 : 29 ≤ r' 0 := hB29 (r' 0) (hr_mem _)
    have h1 : 41 ≤ r' 1 := by
      have := hstep6' (by decide : (0 : Fin 3) < 1)
      have hpr1 := hB_pr (r' 1) (hr_mem _)
      have hmod1 := hB_mod (r' 1) (hr_mem _)
      by_contra! h; have : r' 1 = 35 := by omega
      rw [this] at hpr1; norm_num at hpr1
    have h2 : 47 ≤ r' 2 := by
      have := hstep6' (by decide : (1 : Fin 3) < 2); omega
    have g0 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 29) h0
    have g1 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 41) h1
    have g2 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 47) h2
    have p1 := zero_le_one.trans (hg_ge1 (r' 1) (hr_mem _))
    have p2 := zero_le_one.trans (hg_ge1 (r' 2) (hr_mem _))
    have m1 := mul_le_mul g0 g1 p1 (by positivity)
    have m2 := mul_le_mul m1 g2 p2 (by positivity)
    norm_num at m2 ⊢; linarith
  · rw [fin_prod_congr_eq h4, Fin.prod_univ_four]
    let r' : Fin 4 → ℕ := fun i ↦ r (i.cast h4.symm)
    have hstep6' : ∀ {i j : Fin 4}, i < j → r' i + 6 ≤ r' j := fun hij ↦ hstep6 hij
    change g (r' 0) * g (r' 1) * g (r' 2) * g (r' 3) ≤ _
    have h0 : 29 ≤ r' 0 := hB29 (r' 0) (hr_mem _)
    have h1 : 41 ≤ r' 1 := by
      have := hstep6' (by decide : (0 : Fin 4) < 1)
      have hpr1 := hB_pr (r' 1) (hr_mem _)
      have hmod1 := hB_mod (r' 1) (hr_mem _)
      by_contra! h; have : r' 1 = 35 := by omega
      rw [this] at hpr1; norm_num at hpr1
    have h2 : 47 ≤ r' 2 := by
      have := hstep6' (by decide : (1 : Fin 4) < 2); omega
    have h3 : 53 ≤ r' 3 := by
      have := hstep6' (by decide : (2 : Fin 4) < 3); omega
    have g0 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 29) h0
    have g1 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 41) h1
    have g2 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 47) h2
    have g3 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 53) h3
    have p1 := zero_le_one.trans (hg_ge1 (r' 1) (hr_mem _))
    have p2 := zero_le_one.trans (hg_ge1 (r' 2) (hr_mem _))
    have p3 := zero_le_one.trans (hg_ge1 (r' 3) (hr_mem _))
    have m1 := mul_le_mul g0 g1 p1 (by positivity)
    have m2 := mul_le_mul m1 g2 p2 (by positivity)
    have m3 := mul_le_mul m2 g3 p3 (by positivity)
    norm_num at m3 ⊢; linarith
  · rw [fin_prod_congr_eq h5, Fin.prod_univ_five]
    let r' : Fin 5 → ℕ := fun i ↦ r (i.cast h5.symm)
    have hstep6' : ∀ {i j : Fin 5}, i < j → r' i + 6 ≤ r' j := fun hij ↦ hstep6 hij
    change g (r' 0) * g (r' 1) * g (r' 2) * g (r' 3) * g (r' 4) ≤ _
    have h0 : 29 ≤ r' 0 := hB29 (r' 0) (hr_mem _)
    have h1 : 41 ≤ r' 1 := by
      have := hstep6' (by decide : (0 : Fin 5) < 1)
      have hpr1 := hB_pr (r' 1) (hr_mem _)
      have hmod1 := hB_mod (r' 1) (hr_mem _)
      by_contra! h; have : r' 1 = 35 := by omega
      rw [this] at hpr1; norm_num at hpr1
    have h2 : 47 ≤ r' 2 := by
      have := hstep6' (by decide : (1 : Fin 5) < 2); omega
    have h3 : 53 ≤ r' 3 := by
      have := hstep6' (by decide : (2 : Fin 5) < 3); omega
    have h4 : 59 ≤ r' 4 := by
      have := hstep6' (by decide : (3 : Fin 5) < 4); omega
    have g0 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 29) h0
    have g1 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 41) h1
    have g2 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 47) h2
    have g3 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 53) h3
    have g4 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 59) h4
    have p1 := zero_le_one.trans (hg_ge1 (r' 1) (hr_mem _))
    have p2 := zero_le_one.trans (hg_ge1 (r' 2) (hr_mem _))
    have p3 := zero_le_one.trans (hg_ge1 (r' 3) (hr_mem _))
    have p4 := zero_le_one.trans (hg_ge1 (r' 4) (hr_mem _))
    have m1 := mul_le_mul g0 g1 p1 (by positivity)
    have m2 := mul_le_mul m1 g2 p2 (by positivity)
    have m3 := mul_le_mul m2 g3 p3 (by positivity)
    have m4 := mul_le_mul m3 g4 p4 (by positivity)
    norm_num at m4 ⊢; linarith
  · rw [fin_prod_congr_eq h6, Fin.prod_univ_six]
    let r' : Fin 6 → ℕ := fun i ↦ r (i.cast h6.symm)
    have hstep6' : ∀ {i j : Fin 6}, i < j → r' i + 6 ≤ r' j := fun hij ↦ hstep6 hij
    change g (r' 0) * g (r' 1) * g (r' 2) * g (r' 3) * g (r' 4) * g (r' 5) ≤ _
    have h0 : 29 ≤ r' 0 := hB29 (r' 0) (hr_mem _)
    have h1 : 41 ≤ r' 1 := by
      have := hstep6' (by decide : (0 : Fin 6) < 1)
      have hpr1 := hB_pr (r' 1) (hr_mem _)
      have hmod1 := hB_mod (r' 1) (hr_mem _)
      by_contra! h; have : r' 1 = 35 := by omega
      rw [this] at hpr1; norm_num at hpr1
    have h2 : 47 ≤ r' 2 := by
      have := hstep6' (by decide : (1 : Fin 6) < 2); omega
    have h3 : 53 ≤ r' 3 := by
      have := hstep6' (by decide : (2 : Fin 6) < 3); omega
    have h4 : 59 ≤ r' 4 := by
      have := hstep6' (by decide : (3 : Fin 6) < 4); omega
    have h5 : 71 ≤ r' 5 := by
      have := hstep6' (by decide : (4 : Fin 6) < 5)
      have hpr5 := hB_pr (r' 5) (hr_mem _)
      have hmod5 := hB_mod (r' 5) (hr_mem _)
      by_contra! h; have : r' 5 = 65 := by omega
      rw [this] at hpr5; norm_num at hpr5
    have g0 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 29) h0
    have g1 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 41) h1
    have g2 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 47) h2
    have g3 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 53) h3
    have g4 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 59) h4
    have g5 := cyclotomicThree_ratio_le_of_le (by decide : 1 ≤ 71) h5
    have p1 := zero_le_one.trans (hg_ge1 (r' 1) (hr_mem _))
    have p2 := zero_le_one.trans (hg_ge1 (r' 2) (hr_mem _))
    have p3 := zero_le_one.trans (hg_ge1 (r' 3) (hr_mem _))
    have p4 := zero_le_one.trans (hg_ge1 (r' 4) (hr_mem _))
    have p5 := zero_le_one.trans (hg_ge1 (r' 5) (hr_mem _))
    have m1 := mul_le_mul g0 g1 p1 (by positivity)
    have m2 := mul_le_mul m1 g2 p2 (by positivity)
    have m3 := mul_le_mul m2 g3 p3 (by positivity)
    have m4 := mul_le_mul m3 g4 p4 (by positivity)
    have m5 := mul_le_mul m4 g5 p5 (by positivity)
    norm_num at m5 ⊢; linarith

/-- Lemma 2.2 (`\label{L2.2}`, Steuerwald 1937; Kanold 1941): there is no odd perfect number of
the form $n = p^{\alpha} c^2$ where $c$ is square-free. -/
theorem lemma_2_2 {n p α c : ℕ} (ho : Odd n) (hp : n.Perfect) (hpr : p.Prime)
    (hc : Squarefree c) (hn : n = p ^ α * c ^ 2) : False := by
  obtain ⟨e, m, hcop, hmsq, hmodd, hm0, hp4, he_pos, hp3, hneq⟩ :=
    exists_coprime_squarefree_decomp ho hp hpr hc hn
  set S := m.primeFactors
  have hS_pr : ∀ r ∈ S, r.Prime := fun _ hr ↦ Nat.prime_of_mem_primeFactors hr
  have hS_odd : ∀ r ∈ S, Odd r := fun r hr ↦ hmodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
  have hS_ne_p : ∀ r ∈ S, r ≠ p := fun r hr heq ↦
    hpr.notMem_primeFactors_of_coprime hcop (heq ▸ hr)
  have hm_eq : m = ∏ r ∈ S, r := (prod_squarefree_primeFactors hm0 hmsq).symm
  have hm2_eq : m ^ 2 = ∏ r ∈ S, r ^ 2 := by
    conv_lhs => rw [hm_eq, ← Finset.prod_pow]
  have hn_prod : n = p ^ e * ∏ r ∈ S, r ^ 2 := by rw [hneq, hm2_eq]
  have hS_card2 : 2 ≤ S.card := by
    have h3 := lemma_2_1 ho hp
    rw [Nat.card_primeFactors_of_eq_prime_pow_mul_sq hpr hcop (by omega) hneq] at h3
    dsimp only [S]
    omega
  have hsig_m2 : σ 1 (m ^ 2) = ∏ r ∈ S, (r ^ 2 + r + 1) := by
    rw [hm2_eq, Nat.sigma_one_prod_prime_pow hS_pr]
    exact Finset.prod_congr rfl fun r hr ↦ sigma_one_prime_sq (hS_pr r hr)
  have hprod_dvd : ∏ r ∈ S, (r ^ 2 + r + 1) ∣ p ^ e * ∏ r ∈ S, r ^ 2 := by
    have hdvd2 : σ 1 (m ^ 2) ∣ 2 * n := by
      rw [← hp.sigma_one_eq_two_mul, hneq, (hcop.pow e 2).sigma_one_mul]
      exact dvd_mul_left _ _
    have hodd_sig : Odd (σ 1 (m ^ 2)) := by
      rw [hsig_m2]
      exact Nat.odd_finset_prod fun r _ ↦ odd_prime_sq_add_self_add_one r
    rw [← hsig_m2, ← hn_prod]
    exact (Nat.coprime_two_right.mpr hodd_sig).dvd_of_dvd_mul_left hdvd2
  set S₁ := S.filter (fun r ↦ r % 3 = 1)
  have h3_pow_dvd : 3 ^ S₁.card ∣ p ^ e * ∏ r ∈ S, r ^ 2 := by
    have h3_dvd_S₁ : 3 ^ S₁.card ∣ ∏ r ∈ S₁, (r ^ 2 + r + 1) := by
      rw [← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
      rw [← PaperLib.Nat.cyclotomicEval_three, PaperLib.Nat.three_dvd_cyclotomicEval_three_iff]
      exact (Finset.mem_filter.mp hr).2
    exact h3_dvd_S₁.trans
      ((Finset.prod_dvd_prod_of_subset S₁ S (fun r ↦ r ^ 2 + r + 1)
        (Finset.filter_subset _ S)).trans hprod_dvd)
  have hcop_3pe : (3 : ℕ).Coprime (p ^ e) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3p ↦
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h3p).symm).pow_right e
  have h3_dvd_m2 : 3 ^ S₁.card ∣ ∏ r ∈ S, r ^ 2 :=
    (hcop_3pe.pow_left S₁.card).dvd_of_dvd_mul_left h3_pow_dvd
  let g : ℕ → ℝ := fun r ↦ ((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2
  have hI_eq : (2 : ℝ) = ((p ^ e).abundancyIndex : ℝ) * ∏ r ∈ S, g r := by
    have hI2 : (n.abundancyIndex : ℝ) = 2 := by exact_mod_cast hp.abundancyIndex_eq_two
    rw [← hI2, hneq, (hcop.pow e 2).abundancyIndex_mul, hm2_eq,
      Nat.abundancyIndex_prod_prime_pow hS_pr]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Nat.abundancyIndex_eq_sigma_one_div, sigma_one_prime_sq (hS_pr r hr)]
    push_cast
    rfl
  have hmem_S_of_dvd : ∀ {q : ℕ}, q.Prime → q ∣ n → q ≠ p → q ∈ S := by
    intro q hq hdvd hqp
    have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, hp.2.ne'⟩
    rw [Nat.primeFactors_eq_insert_of_eq_prime_pow_mul_sq hpr hcop (by omega) hneq,
      Finset.mem_insert] at hq_mem
    exact hq_mem.resolve_left hqp
  by_cases h3S : 3 ∈ S
  · -- Case 3 ∈ S: 13 ∣ n, S₁.card ≤ 2, 5, 7, 11, 17, 23 ∉ S, and p ≥ 13, yielding I(n) < 2.
    have hS₁_le2 : S₁.card ≤ 2 := by
      have hm2_split : ∏ r ∈ S, r ^ 2 = 3 ^ 2 * ∏ r ∈ S.erase 3, r ^ 2 :=
        (Finset.mul_prod_erase S (fun r ↦ r ^ 2) h3S).symm
      rw [hm2_split] at h3_dvd_m2
      have hcop_rest : (3 : ℕ).Coprime (∏ r ∈ S.erase 3, r ^ 2) := by
        refine Nat.Coprime.prod_right fun r hr ↦ ?_
        exact (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3r ↦
          (Finset.ne_of_mem_erase hr)
            ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS_pr r (Finset.mem_of_mem_erase hr))).mp
              h3r).symm).pow_right 2
      have h3_le : 3 ^ S₁.card ∣ 3 ^ 2 :=
        (hcop_rest.pow_left S₁.card).dvd_of_dvd_mul_right h3_dvd_m2
      exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp h3_le
    have h13_dvd_n : 13 ∣ n := by
      have hd13 : 13 ∣ ∏ r ∈ S, (r ^ 2 + r + 1) :=
        Finset.dvd_prod_of_mem (fun r ↦ r ^ 2 + r + 1) h3S
      exact hd13.trans (hprod_dvd.trans (hn_prod ▸ dvd_rfl))
    have h7_not_S : 7 ∉ S := by
      intro h7S
      have h7_S₁ : 7 ∈ S₁ := Finset.mem_filter.mpr ⟨h7S, by decide⟩
      have h19_dvd : 19 ∣ n :=
        (show 19 ∣ 7 ^ 2 + 7 + 1 by norm_num).trans
          ((Finset.dvd_prod_of_mem (fun r ↦ r ^ 2 + r + 1) h7S).trans
            (hprod_dvd.trans (hn_prod ▸ dvd_rfl)))
      have h19_S : 19 ∈ S := hmem_S_of_dvd (by norm_num) h19_dvd (by omega)
      have h19_S₁ : 19 ∈ S₁ := Finset.mem_filter.mpr ⟨h19_S, by decide⟩
      have h127_dvd : 127 ∣ n :=
        (show 127 ∣ 19 ^ 2 + 19 + 1 by norm_num).trans
          ((Finset.dvd_prod_of_mem (fun r ↦ r ^ 2 + r + 1) h19_S).trans
            (hprod_dvd.trans (hn_prod ▸ dvd_rfl)))
      have h127_S : 127 ∈ S := hmem_S_of_dvd (by norm_num) h127_dvd (by omega)
      have h127_S₁ : 127 ∈ S₁ := Finset.mem_filter.mpr ⟨h127_S, by decide⟩
      have hsub : ({7, 19, 127} : Finset ℕ) ⊆ S₁ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({7, 19, 127} : Finset ℕ).card ≤ S₁.card := Finset.card_le_card hsub
      have h3_eq : ({7, 19, 127} : Finset ℕ).card = 3 := by decide
      omega
    have h7_not_n : ¬ 7 ∣ n := fun h7n ↦ h7_not_S (hmem_S_of_dvd (by decide) h7n (by omega))
    have h5_not_S : 5 ∉ S := by
      intro h5S
      have h31_dvd : 31 ∣ n :=
        (show 31 ∣ 5 ^ 2 + 5 + 1 by norm_num).trans
          ((Finset.dvd_prod_of_mem (fun r ↦ r ^ 2 + r + 1) h5S).trans
            (hprod_dvd.trans (hn_prod ▸ dvd_rfl)))
      have h31_S : 31 ∈ S := hmem_S_of_dvd (by norm_num) h31_dvd (by omega)
      have h331_dvd : 331 ∣ n :=
        (show 331 ∣ 31 ^ 2 + 31 + 1 by norm_num).trans
          ((Finset.dvd_prod_of_mem (fun r ↦ r ^ 2 + r + 1) h31_S).trans
            (hprod_dvd.trans (hn_prod ▸ dvd_rfl)))
      have h331_S : 331 ∈ S := hmem_S_of_dvd (by norm_num) h331_dvd (by omega)
      have h7_dvd : 7 ∣ n :=
        (show 7 ∣ 331 ^ 2 + 331 + 1 by norm_num).trans
          ((Finset.dvd_prod_of_mem (fun r ↦ r ^ 2 + r + 1) h331_S).trans
            (hprod_dvd.trans (hn_prod ▸ dvd_rfl)))
      exact h7_not_n h7_dvd
    have h11_not_S : 11 ∉ S := by
      intro h11S
      have h7_dvd : 7 ∣ n :=
        (show 7 ∣ 11 ^ 2 + 11 + 1 by norm_num).trans
          ((Finset.dvd_prod_of_mem (fun r ↦ r ^ 2 + r + 1) h11S).trans
            (hprod_dvd.trans (hn_prod ▸ dvd_rfl)))
      exact h7_not_n h7_dvd
    have h23_not_S : 23 ∉ S := by
      intro h23S
      have h7_dvd : 7 ∣ n :=
        (show 7 ∣ 23 ^ 2 + 23 + 1 by norm_num).trans
          ((Finset.dvd_prod_of_mem (fun r ↦ r ^ 2 + r + 1) h23S).trans
            (hprod_dvd.trans (hn_prod ▸ dvd_rfl)))
      exact h7_not_n h7_dvd
    have hp_chain : p ∈ ({13, 61, 97, 3169, 3348577, 3737657091169, 181} : Finset ℕ) := by
      have hstep : ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → q ^ 2 + q + 1 ∣ n := by
        intro q hq hdvd hqp
        have hqS := hmem_S_of_dvd hq hdvd hqp
        exact (Finset.dvd_prod_of_mem (fun r ↦ r ^ 2 + r + 1) hqS).trans
          (hprod_dvd.trans (hn_prod ▸ dvd_rfl))
      exact (thirteen_chain_mem_or_seven_dvd hp4 h13_dvd_n hstep).resolve_right h7_not_n
    have hp13 : 13 ≤ p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_chain
      omega
    have h17_not_S : 17 ∉ S := by
      intro h17S
      have h307_dvd : 307 ∣ n :=
        (show 307 ∣ 17 ^ 2 + 17 + 1 by norm_num).trans
          ((Finset.dvd_prod_of_mem (fun r ↦ r ^ 2 + r + 1) h17S).trans
            (hprod_dvd.trans (hn_prod ▸ dvd_rfl)))
      have h307_S : 307 ∈ S := hmem_S_of_dvd (by norm_num) h307_dvd (by omega)
      have h307_S₁ : 307 ∈ S₁ := Finset.mem_filter.mpr ⟨h307_S, by decide⟩
      have h43_dvd : 43 ∣ n :=
        (show 43 ∣ 307 ^ 2 + 307 + 1 by norm_num).trans
          ((Finset.dvd_prod_of_mem (fun r ↦ r ^ 2 + r + 1) h307_S).trans
            (hprod_dvd.trans (hn_prod ▸ dvd_rfl)))
      have h43_S : 43 ∈ S := hmem_S_of_dvd (by norm_num) h43_dvd (by omega)
      have h43_S₁ : 43 ∈ S₁ := Finset.mem_filter.mpr ⟨h43_S, by decide⟩
      have h733_dvd : 733 ∣ n :=
        (show 733 ∣ 307 ^ 2 + 307 + 1 by norm_num).trans
          ((Finset.dvd_prod_of_mem (fun r ↦ r ^ 2 + r + 1) h307_S).trans
            (hprod_dvd.trans (hn_prod ▸ dvd_rfl)))
      have hp_ne733 : p ≠ 733 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_chain
        omega
      have h733_S : 733 ∈ S := hmem_S_of_dvd (by norm_num) h733_dvd hp_ne733.symm
      have h733_S₁ : 733 ∈ S₁ := Finset.mem_filter.mpr ⟨h733_S, by decide⟩
      have hsub : ({43, 307, 733} : Finset ℕ) ⊆ S₁ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({43, 307, 733} : Finset ℕ).card ≤ S₁.card := Finset.card_le_card hsub
      have h3_eq : ({43, 307, 733} : Finset ℕ).card = 3 := by decide
      omega
    have hS₁_sub : S₁ ⊆ S.erase 3 := fun r hr ↦ by
      have hm := Finset.mem_filter.mp hr
      exact Finset.mem_erase.mpr ⟨by omega, hm.1⟩
    set B := (S.erase 3) \ S₁
    have hB_pr : ∀ r ∈ B, r.Prime := fun r hr ↦
      hS_pr r (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hr).1)
    have hB_mod : ∀ r ∈ B, r % 6 = 5 := by
      intro r hr
      have hm := Finset.mem_sdiff.mp hr
      have hrS := Finset.mem_of_mem_erase hm.1
      have hr3 : r ≠ 3 := Finset.ne_of_mem_erase hm.1
      have hr_not1 : r % 3 ≠ 1 := fun h1 ↦ hm.2 (Finset.mem_filter.mpr ⟨hrS, h1⟩)
      have hr_not0 : r % 3 ≠ 0 := fun h0 ↦
        hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS_pr r hrS)).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
      have hodd := Nat.odd_iff.mp (hS_odd r hrS)
      omega
    have hB29 : ∀ r ∈ B, 29 ≤ r := by
      intro r hr
      have hm := Finset.mem_sdiff.mp hr
      have hrS := Finset.mem_of_mem_erase hm.1
      have hmod6 := hB_mod r hr
      have hne5 : r ≠ 5 := fun h5 ↦ h5_not_S (h5 ▸ hrS)
      have hne11 : r ≠ 11 := fun h11 ↦ h11_not_S (h11 ▸ hrS)
      have hne17 : r ≠ 17 := fun h17 ↦ h17_not_S (h17 ▸ hrS)
      have hne23 : r ≠ 23 := fun h23 ↦ h23_not_S (h23 ▸ hrS)
      omega
    set B_div := B.filter (fun r ↦ 3 ∣ r ^ 2 + r + 1 ∨ ∃ q ∈ S₁, q ∣ r ^ 2 + r + 1)
    set B_pow := B \ B_div
    have hB_div_card : B_div.card ≤ 6 := by
      let D3 := B.filter (fun r ↦ 3 ∣ r ^ 2 + r + 1)
      let Dq : ℕ → Finset ℕ := fun q ↦ B.filter (fun r ↦ q ∣ r ^ 2 + r + 1)
      have hsub_union : B_div ⊆ D3 ∪ S₁.biUnion Dq := by
        intro r hr
        obtain ⟨hrB, hcond⟩ := Finset.mem_filter.mp hr
        rcases hcond with h3r | ⟨q, hqS₁, hqr⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrB, h3r⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨q, hqS₁, Finset.mem_filter.mpr ⟨hrB, hqr⟩⟩)
      have hD3_le2 : D3.card ≤ 2 := by
        have h3_dvd_D3 : 3 ^ D3.card ∣ ∏ r ∈ D3, (r ^ 2 + r + 1) := by
          rw [← Finset.prod_const]
          exact Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2
        have hD3_sub_S : D3 ⊆ S := fun r hr ↦
          Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1
        have h3_dvd_all : 3 ^ D3.card ∣ p ^ e * (3 ^ 2 * ∏ r ∈ S.erase 3, r ^ 2) := by
          rw [Finset.mul_prod_erase S (fun r ↦ r ^ 2) h3S]
          exact h3_dvd_D3.trans
            ((Finset.prod_dvd_prod_of_subset D3 S (fun r ↦ r ^ 2 + r + 1) hD3_sub_S).trans
              hprod_dvd)
        have hcop_rest : (3 : ℕ).Coprime (p ^ e * ∏ r ∈ S.erase 3, r ^ 2) :=
          hcop_3pe.mul_right (Nat.Coprime.prod_right fun r hr ↦
            (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3r ↦
              (Finset.ne_of_mem_erase hr)
                ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
                  (hS_pr r (Finset.mem_of_mem_erase hr))).mp h3r).symm).pow_right 2)
        have h3_le : 3 ^ D3.card ∣ 3 ^ 2 :=
          (hcop_rest.pow_left D3.card).dvd_of_dvd_mul_right
            (by simpa [mul_left_comm] using h3_dvd_all)
        exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp h3_le
      have hDq_le2 : ∀ q ∈ S₁, (Dq q).card ≤ 2 := by
        intro q hqS₁
        have hqS : q ∈ S := (Finset.mem_filter.mp hqS₁).1
        have hq_pr := hS_pr q hqS
        have hq_dvd_Dq : q ^ (Dq q).card ∣ ∏ r ∈ Dq q, (r ^ 2 + r + 1) := by
          rw [← Finset.prod_const]
          exact Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2
        have hDq_sub_S : Dq q ⊆ S := fun r hr ↦
          Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1
        have hq_dvd_all : q ^ (Dq q).card ∣ p ^ e * (q ^ 2 * ∏ r ∈ S.erase q, r ^ 2) := by
          rw [Finset.mul_prod_erase S (fun r ↦ r ^ 2) hqS]
          exact hq_dvd_Dq.trans
            ((Finset.prod_dvd_prod_of_subset (Dq q) S (fun r ↦ r ^ 2 + r + 1) hDq_sub_S).trans
              hprod_dvd)
        have hcop_qpe : q.Coprime (p ^ e) :=
          (hq_pr.coprime_iff_not_dvd.mpr fun hqp ↦
            hS_ne_p q hqS ((Nat.prime_dvd_prime_iff_eq hq_pr hpr).mp hqp)).pow_right e
        have hcop_rest : q.Coprime (p ^ e * ∏ r ∈ S.erase q, r ^ 2) :=
          hcop_qpe.mul_right (Nat.Coprime.prod_right fun r hr ↦
            (hq_pr.coprime_iff_not_dvd.mpr fun hqr ↦
              (Finset.ne_of_mem_erase hr)
                ((Nat.prime_dvd_prime_iff_eq hq_pr
                  (hS_pr r (Finset.mem_of_mem_erase hr))).mp hqr).symm).pow_right 2)
        have hq_le : q ^ (Dq q).card ∣ q ^ 2 :=
          (hcop_rest.pow_left (Dq q).card).dvd_of_dvd_mul_right
            (by simpa [mul_left_comm] using hq_dvd_all)
        exact (Nat.pow_dvd_pow_iff_le_right hq_pr.one_lt).mp hq_le
      have hcard_bi : (S₁.biUnion Dq).card ≤ S₁.card * 2 := by
        calc
          (S₁.biUnion Dq).card ≤ ∑ q ∈ S₁, (Dq q).card := Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ S₁, 2 := Finset.sum_le_sum hDq_le2
          _ = S₁.card * 2 := by simp
      have hcard_un : B_div.card ≤ D3.card + (S₁.biUnion Dq).card :=
        (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
      omega
    have hB_pow_eq : ∀ r ∈ B_pow, ∃ a : ℕ, Odd a ∧ 3 ≤ a ∧ r ^ 2 + r + 1 = p ^ a := by
      intro r hr
      have hm := Finset.mem_sdiff.mp hr
      have hrB := hm.1
      have hr_not_div : ¬ (3 ∣ r ^ 2 + r + 1 ∨ ∃ q ∈ S₁, q ∣ r ^ 2 + r + 1) := fun hcond ↦
        hm.2 (Finset.mem_filter.mpr ⟨hrB, hcond⟩)
      have hrS : r ∈ S := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hrB).1
      have hr_pr := hS_pr r hrS
      have hno_S : ∀ q ∈ S, ¬ q ∣ r ^ 2 + r + 1 := by
        intro q hq hqr
        by_cases hq3 : q = 3
        · exact hr_not_div (Or.inl (hq3 ▸ hqr))
        · have hq_mod1 : q % 3 = 1 := by
            rw [← PaperLib.Nat.cyclotomicEval_three] at hqr
            exact PaperLib.Nat.mod_three_eq_one_of_prime_dvd_cyclotomicEval_three
              (hS_pr q hq) hq3 hqr
          exact hr_not_div (Or.inr ⟨q, Finset.mem_filter.mpr ⟨hq, hq_mod1⟩, hqr⟩)
      have hm_dvd : r ^ 2 + r + 1 ∣ p ^ e * ∏ u ∈ S, u ^ 2 :=
        (Finset.dvd_prod_of_mem (fun u ↦ u ^ 2 + u + 1) hrS).trans hprod_dvd
      have hcop_prod : (r ^ 2 + r + 1).Coprime (∏ u ∈ S, u ^ 2) :=
        Nat.Coprime.prod_right fun u hu ↦
          ((hS_pr u hu).coprime_iff_not_dvd.mpr (hno_S u hu)).symm.pow_right 2
      obtain ⟨a, _, ha_eq⟩ := (Nat.dvd_prime_pow hpr).mp (hcop_prod.dvd_of_dvd_mul_right hm_dvd)
      have ha_odd : Odd a := by
        by_contra ha_even
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ha_even
        rw [hk, ← two_mul, pow_mul'] at ha_eq
        exact not_sq_prime_sq_add_self_add_one hr_pr.one_lt.le ha_eq
      have ha_ge3 : 3 ≤ a := by
        by_contra! ha_lt3
        have ha1 : a = 1 := by obtain ⟨k, hk⟩ := ha_odd; omega
        rw [ha1, pow_one] at ha_eq
        have hr29 := hB29 r hrB
        have hlt71 : r < 71 ∨ 71 ≤ r := lt_or_ge r 71
        rcases hlt71 with hlt | hge71
        · have hcases : r = 29 ∨ r = 41 ∨ r = 47 ∨ r = 53 ∨ r = 59 := by
            have := hB_mod r hrB
            by_contra! hne
            have : r = 35 ∨ r = 65 := by omega
            rcases this with rfl | rfl <;> norm_num at hr_pr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_chain
          rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
            rcases hp_chain with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at ha_eq
        · have hge5113 : 5113 ≤ p := by
            have hsq : 71 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hge71 2
            omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_chain
          rcases hp_chain with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · by_cases hrle : r ≤ 1829
            · have hsq : r ^ 2 ≤ 1829 ^ 2 := Nat.pow_le_pow_left hrle 2
              omega
            · have hsq : 1830 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega : 1830 ≤ r) 2
              omega
          · by_cases hrle : r ≤ 1933301
            · have hsq : r ^ 2 ≤ 1933301 ^ 2 := Nat.pow_le_pow_left hrle 2
              omega
            · have hsq : 1933302 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega : 1933302 ≤ r) 2
              omega
          · omega
      exact ⟨a, ha_odd, ha_ge3, ha_eq⟩
    have hB_pow_ge89 : ∀ r ∈ B_pow, r.Prime ∧ 89 ≤ r := by
      intro r hr
      have hrB := (Finset.mem_sdiff.mp hr).1
      have hr_pr := hB_pr r hrB
      refine ⟨hr_pr, ?_⟩
      obtain ⟨a, ha_odd, ha_ge3, ha_eq⟩ := hB_pow_eq r hr
      have hmod6 := hB_mod r hrB
      have hr29 := hB29 r hrB
      by_contra! hlt89
      have hcases : r = 29 ∨ r = 35 ∨ r = 41 ∨ r = 47 ∨ r = 53 ∨ r = 59 ∨ r = 65 ∨
          r = 71 ∨ r = 77 ∨ r = 83 := by omega
      have ha_lt5 : a < 5 := by
        by_contra! ha5
        have : 13 ^ 5 ≤ p ^ a :=
          (Nat.pow_le_pow_left hp13 5).trans (Nat.pow_le_pow_right (by omega) ha5)
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have ha3 : a = 3 := by obtain ⟨k, hk⟩ := ha_odd; omega
      rw [ha3] at ha_eq
      have hp_lt20 : p < 20 := by
        by_contra! hp20
        have : 20 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp20 3
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hp13_eq : p = 13 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_chain
        omega
      subst hp13_eq
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num at ha_eq
    have hB_div_prod :
        ∏ r ∈ B_div, g r ≤
          (871 / 841 : ℝ) * (1723 / 1681) * (2257 / 2209) * (2863 / 2809) * (3541 / 3481) *
            (5113 / 5041) :=
      prod_cyclotomicThree_ratio_mod_six_eq_five_ge29_le
        (fun r hr ↦ hB_pr r (Finset.mem_filter.mp hr).1)
        (fun r hr ↦ hB_mod r (Finset.mem_filter.mp hr).1)
        (fun r hr ↦ hB29 r (Finset.mem_filter.mp hr).1) hB_div_card
    have hB_pow_prod : ∏ r ∈ B_pow, g r ≤ (8011 / 7921 : ℝ) * (260 / 256) :=
      prod_cyclotomicThree_ratio_le_of_eq_prime_pow_ge89 hB_pow_ge89 hp13 hB_pow_eq
    have hB_prod_le :
        ∏ r ∈ B, g r ≤
          ((871 / 841 : ℝ) * (1723 / 1681) * (2257 / 2209) * (2863 / 2809) * (3541 / 3481) *
            (5113 / 5041)) * ((8011 / 7921 : ℝ) * (260 / 256)) := by
      have hB_div_sub : B_div ⊆ B := Finset.filter_subset _ B
      rw [← Finset.prod_sdiff hB_div_sub, mul_comm (∏ r ∈ B_pow, g r)]
      have hB_pow_nn : 0 ≤ ∏ r ∈ B_pow, g r := Finset.prod_nonneg fun r hr ↦
        zero_le_one.trans (one_le_cyclotomicThree_ratio (hB_pow_ge89 r hr).1.one_lt.le)
      exact mul_le_mul hB_div_prod hB_pow_prod hB_pow_nn (by positivity)
    have hS_split : ∏ r ∈ S, g r = g 3 * ((∏ r ∈ S₁, g r) * (∏ r ∈ B, g r)) := by
      rw [← Finset.mul_prod_erase S g h3S, ← Finset.prod_sdiff hS₁_sub, mul_comm (∏ r ∈ B, g r)]
    have hS₁_pr : ∀ r ∈ S₁, r.Prime := fun r hr ↦ hS_pr r (Finset.mem_filter.mp hr).1
    have hS₁_ge13 : ∀ r ∈ S₁, 13 ≤ r := by
      intro r hr
      have hrS := (Finset.mem_filter.mp hr).1
      have hr_mod : r % 3 = 1 := (Finset.mem_filter.mp hr).2
      have hr_pr := hS_pr r hrS
      have hr2 := hr_pr.two_le
      have hne7 : r ≠ 7 := fun h7 ↦ h7_not_S (h7 ▸ hrS)
      by_contra! hlt13
      have hcases : r = 4 ∨ r = 10 := by omega
      rcases hcases with rfl | rfl <;> norm_num at hr_pr
    have hg3 : g 3 = 13 / 9 := by dsimp [g]; norm_num
    have hS_pos : 0 < ∏ r ∈ S, g r := Finset.prod_pos fun r hr ↦
      zero_lt_one.trans_le (one_le_cyclotomicThree_ratio (hS_pr r hr).one_lt.le)
    have hB_nn : 0 ≤ ∏ r ∈ B, g r := Finset.prod_nonneg fun r hr ↦
      zero_le_one.trans (one_le_cyclotomicThree_ratio (hB_pr r hr).one_lt.le)
    have hprod_S_lt : ((p ^ e).abundancyIndex : ℝ) * ∏ r ∈ S, g r < 2 := by
      by_cases h13_S₁ : 13 ∈ S₁
      · have hp_ne13 : p ≠ 13 :=
          fun hp13_eq ↦ hS_ne_p 13 (Finset.mem_filter.mp h13_S₁).1 hp13_eq.symm
        have hp61 : 61 ≤ p := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_chain
          omega
        have hpe_lt : ((p ^ e).abundancyIndex : ℝ) < 61 / 60 := by
          have hle := (abundancyIndex_prime_pow_lt_div_pred hpr e).trans_le
            (prime_ratio_le_of_le (by decide) hp61)
          norm_num at hle
          exact hle
        have hS₁_sec : ∀ r ∈ S₁, ∀ q ∈ S₁, r < q → 19 ≤ q := by
          intro r hr q hq hrq
          have hr13 := hS₁_ge13 r hr
          have hq_mod : q % 3 = 1 := (Finset.mem_filter.mp hq).2
          have hq_pr := hS₁_pr q hq
          by_contra! hlt19
          have : q = 16 := by omega
          rw [this] at hq_pr; norm_num at hq_pr
        have hA_le : ∏ r ∈ S₁, g r ≤
            (((13 : ℝ) ^ 2 + 13 + 1) / 13 ^ 2) * (((19 : ℝ) ^ 2 + 19 + 1) / 19 ^ 2) :=
          prod_cyclotomicThree_ratio_le_two_of_le_two hS₁_le2 hS₁_pr
            (by decide : 1 ≤ 13) (by decide : 13 ≤ 19) hS₁_ge13 hS₁_sec
        rw [hS_split, hg3] at hS_pos ⊢
        have hAB := mul_le_mul hA_le hB_prod_le hB_nn (by positivity)
        have hmul := mul_lt_mul_of_pos_right hpe_lt hS_pos
        have hnum : (61 / 60 : ℝ) * (13 / 9 *
            (((((13 : ℝ) ^ 2 + 13 + 1) / 13 ^ 2) * (((19 : ℝ) ^ 2 + 19 + 1) / 19 ^ 2)) *
              (((871 / 841 : ℝ) * (1723 / 1681) * (2257 / 2209) * (2863 / 2809) *
                (3541 / 3481) * (5113 / 5041)) * ((8011 / 7921 : ℝ) * (260 / 256))))) < 2 := by
          norm_num
        linarith
      · have hS₁_ge19 : ∀ r ∈ S₁, 19 ≤ r := by
          intro r hr
          have hr13 := hS₁_ge13 r hr
          have hr_mod : r % 3 = 1 := (Finset.mem_filter.mp hr).2
          have hr_pr := hS₁_pr r hr
          have hr13_ne : r ≠ 13 := fun h13 ↦ h13_S₁ (h13 ▸ hr)
          by_contra! hlt19
          have : r = 16 := by omega
          rw [this] at hr_pr; norm_num at hr_pr
        have hpe_lt : ((p ^ e).abundancyIndex : ℝ) < 13 / 12 := by
          have hle := (abundancyIndex_prime_pow_lt_div_pred hpr e).trans_le
            (prime_ratio_le_of_le (by decide) hp13)
          norm_num at hle
          exact hle
        have hS₁_sec : ∀ r ∈ S₁, ∀ q ∈ S₁, r < q → 31 ≤ q := by
          intro r hr q hq hrq
          have hr19 := hS₁_ge19 r hr
          have hq_mod : q % 3 = 1 := (Finset.mem_filter.mp hq).2
          have hq_pr := hS₁_pr q hq
          by_contra! hlt
          have hcases : q = 22 ∨ q = 25 ∨ q = 28 := by omega
          rcases hcases with rfl | rfl | rfl <;> norm_num at hq_pr
        have hA_le : ∏ r ∈ S₁, g r ≤
            (((19 : ℝ) ^ 2 + 19 + 1) / 19 ^ 2) * (((31 : ℝ) ^ 2 + 31 + 1) / 31 ^ 2) :=
          prod_cyclotomicThree_ratio_le_two_of_le_two hS₁_le2 hS₁_pr
            (by decide : 1 ≤ 19) (by decide : 19 ≤ 31) hS₁_ge19 hS₁_sec
        rw [hS_split, hg3] at hS_pos ⊢
        have hAB := mul_le_mul hA_le hB_prod_le hB_nn (by positivity)
        have hmul := mul_lt_mul_of_pos_right hpe_lt hS_pos
        have hnum : (13 / 12 : ℝ) * (13 / 9 *
            (((((19 : ℝ) ^ 2 + 19 + 1) / 19 ^ 2) * (((31 : ℝ) ^ 2 + 31 + 1) / 31 ^ 2)) *
              (((871 / 841 : ℝ) * (1723 / 1681) * (2257 / 2209) * (2863 / 2809) *
                (3541 / 3481) * (5113 / 5041)) * ((8011 / 7921 : ℝ) * (260 / 256))))) < 2 := by
          norm_num
        linarith
    linarith
  · -- Case 3 ∉ S: S₁ = ∅, every r ∈ S has r^2 + r + 1 = p^a with odd a, and p ≥ 13.
    have hS₁_empty : S₁ = ∅ := by
      have hcop3 : (3 : ℕ).Coprime (∏ r ∈ S, r ^ 2) := by
        refine Nat.Coprime.prod_right fun r hr ↦ ?_
        exact (Nat.prime_three.coprime_iff_not_dvd.mpr fun h3r ↦
          h3S (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS_pr r hr)).mp h3r) ▸ hr)).pow_right 2
      have h3_dvd1 : 3 ^ S₁.card ∣ 1 :=
        (hcop3.pow_left S₁.card).dvd_of_dvd_mul_left
          ((mul_one (∏ r ∈ S, r ^ 2)).symm ▸ h3_dvd_m2)
      have hcard0 : S₁.card = 0 := by
        have := Nat.le_of_dvd zero_lt_one h3_dvd1
        rcases eq_or_ne S₁.card 0 with h0 | hpos
        · exact h0
        · have : 3 ≤ 3 ^ S₁.card := Nat.le_self_pow hpos 3
          omega
      exact Finset.card_eq_zero.mp hcard0
    have hS_mod3 : ∀ r ∈ S, r % 3 = 2 := by
      intro r hr
      have hr3 : r ≠ 3 := fun h3 ↦ h3S (h3 ▸ hr)
      have hr_not1 : r % 3 ≠ 1 := fun h1 ↦ by
        have : r ∈ S₁ := Finset.mem_filter.mpr ⟨hr, h1⟩
        rw [hS₁_empty] at this
        exact Finset.notMem_empty r this
      have hr_not0 : r % 3 ≠ 0 := fun h0 ↦
        hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS_pr r hr)).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
    have hno : ∀ r ∈ S, ∀ q ∈ S, ¬ q ∣ r ^ 2 + r + 1 := by
      intro r hr q hq hdvd
      have hq_pr := hS_pr q hq
      have hq3 : q ≠ 3 := fun h3 ↦ h3S (h3 ▸ hq)
      have hq_mod1 : q % 3 = 1 := by
        rw [← PaperLib.Nat.cyclotomicEval_three] at hdvd
        exact PaperLib.Nat.mod_three_eq_one_of_prime_dvd_cyclotomicEval_three hq_pr hq3 hdvd
      have hq_mod2 := hS_mod3 q hq
      omega
    have hpow := odd_prime_pow_dvd_prod_cyclotomicThree_of_coprime hS_pr hpr hprod_dvd hno
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨a₀, _, ha₀_pos, ha₀_eq⟩ := hpow r₀ hr₀
    have hp_dvd_cyc : p ∣ Nat.cyclotomicEval 3 r₀ := by
      rw [PaperLib.Nat.cyclotomicEval_three, ha₀_eq]
      exact dvd_pow_self p (by omega)
    have hp_mod3 : p % 3 = 1 :=
      PaperLib.Nat.mod_three_eq_one_of_prime_dvd_cyclotomicEval_three hpr hp3 hp_dvd_cyc
    have hp13 : 13 ≤ p := by
      have hp2 := hpr.two_le
      omega
    have hS_ge23 : ∀ r ∈ S, r.Prime ∧ 23 ≤ r := by
      intro r hr
      refine ⟨hS_pr r hr, ?_⟩
      have hmod := hS_mod3 r hr
      have hodd := Nat.odd_iff.mp (hS_odd r hr)
      obtain ⟨a, ha_odd, ha_pos, ha_eq⟩ := hpow r hr
      by_contra! hlt23
      have hcases : r = 5 ∨ r = 11 ∨ r = 17 := by omega
      have ha_lt3 : a < 3 := by
        by_contra! ha3
        have : 13 ^ 3 ≤ p ^ a :=
          (Nat.pow_le_pow_left hp13 3).trans (Nat.pow_le_pow_right (by omega) ha3)
        rcases hcases with rfl | rfl | rfl <;> omega
      have ha1 : a = 1 := by obtain ⟨k, hk⟩ := ha_odd; omega
      rw [ha1, pow_one] at ha_eq
      rcases hcases with rfl | rfl | rfl
      · omega
      · rw [show 11 ^ 2 + 11 + 1 = 133 by norm_num] at ha_eq
        subst ha_eq; norm_num at hpr
      · omega
    have hpe_lt : ((p ^ e).abundancyIndex : ℝ) < 13 / 12 := by
      have hle := (abundancyIndex_prime_pow_lt_div_pred hpr e).trans_le
        (prime_ratio_le_of_le (by decide) hp13)
      norm_num at hle
      exact hle
    have hprod_le := prod_cyclotomicThree_ratio_le_of_eq_prime_pow hS_ge23 hp13 hpow
    have hS_pos : 0 < ∏ r ∈ S, g r := Finset.prod_pos fun r hr ↦
      zero_lt_one.trans_le (one_le_cyclotomicThree_ratio (hS_pr r hr).one_lt.le)
    have hmul := mul_lt_mul_of_pos_right hpe_lt hS_pos
    linarith

end Papers.arxiv_2304_04109
