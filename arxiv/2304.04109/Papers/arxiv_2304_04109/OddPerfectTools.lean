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

public import PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.SigmaValuation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.Data.Nat.ExactDivisor

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddEulerFactor
import PaperLib.NumberTheory.ArithmeticFunction.OddPerfect.CyclotomicThree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_04109.CyclotomicGoodPrimes
import Papers.arxiv_2304_04109.SquarefreeOddPerfect

/-!
# Divisibility, Congruence, and Exact-Valuation Tools for Odd Perfect Numbers (Lemmas 2.3–2.6)

Formalizes Lemmas 2.3 through 2.6 from Section 2 of L. H. Gallardo and O. Rahavandrainy,
*On odd perfect numbers of special forms*, `arXiv:2304.04109v1`
(*Aportaciones Matemáticas Investigación* 20, 2011, 109–115), proved unconditionally under
standard Lean axioms:

- `Papers.arxiv_2304_04109.lemma_2_3`: McDaniel's impossibility of an odd perfect number
  $n = p^\alpha q_1^{2e_1} \cdots q_t^{2e_t}$ with $e_1 \equiv \cdots \equiv e_t \equiv 1 \pmod 3$.
- `Papers.arxiv_2304_04109.lemma_2_4`: Starni's divisibility criterion
  $3^{2\beta} \mid \sigma_1(p^\alpha)$ for an odd perfect number
  $n = p^\alpha 3^{2\beta} d^{2\beta}$ with $d$ square-free and $\gcd(3, d) = \gcd(p, d) = 1$.
- `Papers.arxiv_2304_04109.lemma_2_5`: Sylvester's exclusion $105 = 3 \cdot 5 \cdot 7 \nmid n$
  for every odd perfect number $n$.
- `Papers.arxiv_2304_04109.lemma_2_6_a`, `Papers.arxiv_2304_04109.lemma_2_6_b`,
  `Papers.arxiv_2304_04109.lemma_2_6_b_eq`, `Papers.arxiv_2304_04109.lemma_2_6_b_of_one_le`,
  `Papers.arxiv_2304_04109.lemma_2_6_b_literal_counterexample`: Dandapat–Hunsucker–Pomerance
  exact-divisor criteria $q^b \parallel \sigma_1(p^c)$ in both the congruent case
  $p \equiv 1 \pmod q$ and the non-congruent case $p \not\equiv 1 \pmod q$,
  together with a concrete counterexample disproving the literal divisibility wording of
  Lemma 2.6(b).

## Source correspondence

- `main.tex` (`arXiv:2304.04109v1`):
  - Lemma 2.3 (`\label{L2.3}`, lines 303–306): `lemma_2_3`
  - Lemma 2.4 (`\label{L2.4}`, lines 307–310): `lemma_2_4`
  - Lemma 2.5 (`\label{L2.5}`, lines 311–314): `lemma_2_5`
  - Lemma 2.6 (`\label{L2.6}`, lines 319–328): `lemma_2_6_a`, `lemma_2_6_b`, `lemma_2_6_b_eq`,
    `lemma_2_6_b_of_one_le`, `lemma_2_6_b_literal_counterexample`

## Formalization Notes

See `README.md#formalization-notes` for two minor slips in Section 2 of `arXiv:2304.04109v1`:
the misprint $105 = 2 \cdot 5 \cdot 7$ in Lemma 2.5 (line 313) and the divisibility symbol
$q^{b - a_q(p)} \mid c + 1$ in place of exact divisibility $q^{b - a_q(p)} \parallel c + 1$ in
Lemma 2.6(b) (line 326), witnessed by `lemma_2_6_b_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2304_04109

open Finset
open scoped ArithmeticFunction.sigma TauCeti.ExactDivisor

private lemma sigma_one_prime_sq_tools {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  simp [Finset.sum_range_succ]
  ring

private lemma odd_prime_sq_add_self_add_one_tools (q : ℕ) : Odd (q ^ 2 + q + 1) := by
  simpa [PaperLib.Nat.cyclotomicEval_three] using PaperLib.Nat.odd_cyclotomicEval_three q

private lemma not_sq_prime_sq_add_self_add_one_tools {q m : ℕ} (hq : 1 ≤ q) :
    q ^ 2 + q + 1 ≠ m ^ 2 := by
  intro heq
  have hlt1 : q ^ 2 < m ^ 2 := by nlinarith
  have hlt2 : m ^ 2 < (q + 1) ^ 2 := by nlinarith
  have hm_gt : q < m := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlt1
  have hm_lt : m < q + 1 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlt2
  omega

private lemma prod_squarefree_primeFactors_tools {m : ℕ} (hm0 : m ≠ 0) (hc : Squarefree m) :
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

private lemma abundancyIndex_prime_pow_lt_div_pred_tools {p e : ℕ} (hp : p.Prime) :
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

private lemma prime_ratio_le_of_le_tools {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℝ) / ((b : ℝ) - 1) ≤ (a : ℝ) / ((a : ℝ) - 1) := by
  have ha_r : (2 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr ha
  have hb_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma finset_prod_le_prod_of_nonneg_tools {ι : Type*} (s : Finset ι)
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

private lemma geom_thirty_third_tail_tools {k : ℕ} :
    ∏ j ∈ range k, (1 + (1 : ℝ) / (30 * (3 : ℝ) ^ j)) ≤ 16 / 15 := by
  have hgen : ∀ m n : ℕ,
      ∏ j ∈ range n, (1 + (1 : ℝ) / (30 * (3 : ℝ) ^ (m + j))) ≤
        1 + (1 : ℝ) / (15 * (3 : ℝ) ^ m) := by
    intro m n
    induction n generalizing m with
    | zero =>
      simp only [range_zero, prod_empty]
      linarith [show (0 : ℝ) < (1 : ℝ) / (15 * (3 : ℝ) ^ m) by positivity]
    | succ n ih =>
      rw [prod_range_succ']
      have ih' := ih (m + 1)
      have hconv : ∀ j ∈ range n,
          1 + (1 : ℝ) / (30 * (3 : ℝ) ^ (m + 1 + j)) =
            1 + (1 : ℝ) / (30 * (3 : ℝ) ^ (m + (j + 1))) := by
        intro j _
        rw [show m + 1 + j = m + (j + 1) by omega]
      rw [Finset.prod_congr rfl hconv] at ih'
      have hterm_nn : 0 ≤ 1 + (1 : ℝ) / (30 * (3 : ℝ) ^ (m + 0)) := by positivity
      have hstep :
          (1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (m + 1))) * (1 + (1 : ℝ) / (30 * (3 : ℝ) ^ (m + 0))) ≤
            1 + (1 : ℝ) / (15 * (3 : ℝ) ^ m) := by
        have hp3 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        have hpos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
        have h1 : (3 : ℝ) ^ (m + 1) = 3 * (3 : ℝ) ^ m := by ring
        rw [h1]
        have hdiff :
            (1 + 1 / (15 * (3 : ℝ) ^ m)) -
              (1 + 1 / (15 * (3 * (3 : ℝ) ^ m))) * (1 + 1 / (30 * (3 : ℝ) ^ (m + 0))) =
              (15 * (3 : ℝ) ^ m - 1) / (1350 * ((3 : ℝ) ^ m) ^ 2) := by
          have h0 : (3 : ℝ) ^ (m + 0) = (3 : ℝ) ^ m := by ring
          rw [h0]
          field_simp
          ring
        have hnonneg : 0 ≤ (15 * (3 : ℝ) ^ m - 1) / (1350 * ((3 : ℝ) ^ m) ^ 2) := by
          have : 0 ≤ 15 * (3 : ℝ) ^ m - 1 := by linarith
          positivity
        linarith
      calc
        (∏ j ∈ range n, (1 + (1 : ℝ) / (30 * (3 : ℝ) ^ (m + (j + 1))))) *
            (1 + (1 : ℝ) / (30 * (3 : ℝ) ^ (m + 0)))
            ≤ (1 + (1 : ℝ) / (15 * (3 : ℝ) ^ (m + 1))) * (1 + (1 : ℝ) / (30 * (3 : ℝ) ^ (m + 0))) :=
              mul_le_mul_of_nonneg_right ih' hterm_nn
        _ ≤ 1 + (1 : ℝ) / (15 * (3 : ℝ) ^ m) := hstep
  have h0 := hgen 0 k
  have hconv0 : ∀ j ∈ range k,
      1 + (1 : ℝ) / (30 * (3 : ℝ) ^ (0 + j)) = 1 + (1 : ℝ) / (30 * (3 : ℝ) ^ j) := by
    intro j _
    rw [show 0 + j = j by omega]
  rw [Finset.prod_congr rfl hconv0] at h0
  norm_num at h0 ⊢
  exact h0

private lemma forty_five_mul_three_pow_sq_le_thirteen_pow_tools {j : ℕ} (hj : 1 ≤ j) :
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

private lemma fin_prod_congr_eq_tools {k n : ℕ} (h : k = n) (f : Fin k → ℝ) :
    ∏ i : Fin k, f i = ∏ i : Fin n, f (i.cast h.symm) := by
  subst h; rfl

private lemma prod_prime_ratio_le_of_eq_prime_pow {S : Finset ℕ}
    (hS : ∀ r ∈ S, r.Prime ∧ 23 ≤ r) {p : ℕ} (hp13 : 13 ≤ p)
    (hpow : ∀ r ∈ S, ∃ a : ℕ, Odd a ∧ 1 ≤ a ∧ r ^ 2 + r + 1 = p ^ a) :
    ∏ r ∈ S, (r : ℝ) / ((r : ℝ) - 1) ≤ (23 / 22 : ℝ) * (16 / 15) := by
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
    let f : ℕ → ℝ := fun x ↦ (x : ℝ) / ((x : ℝ) - 1)
    have hf_ge1 : ∀ x : ℕ, 2 ≤ x → (1 : ℝ) ≤ f x := by
      intro x hx
      have hx_r : (2 : ℝ) ≤ (x : ℝ) := Nat.ofNat_le_cast.mpr hx
      dsimp only [f]
      rw [one_le_div (by linarith)]
      linarith
    have hprod_eq : ∏ x ∈ S, f x = ∏ i : Fin k, f (r i) := by
      refine (Finset.prod_bij (fun (i : Fin k) _ ↦ r i)
        (fun i _ ↦ (e i).2)
        (fun i _ j _ hij ↦ e.injective (Subtype.ext hij))
        (fun x hx ↦ ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp [r]⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hprod_eq]
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [fin_prod_congr_eq_tools hm, Fin.prod_univ_succ]
    let r' : Fin (m + 1) → ℕ := fun i ↦ r (i.cast hm.symm)
    change f (r' 0) * ∏ i : Fin m, f (r' i.succ) ≤ _
    have hf0 : f (r' 0) ≤ 23 / 22 := by
      have h23 := (hS (r' 0) (hr_mem _)).2
      have hle := prime_ratio_le_of_le_tools (by decide : 2 ≤ 23) h23
      norm_num at hle
      exact hle
    have htail : ∏ i : Fin m, f (r' i.succ) ≤ 16 / 15 := by
      have hle_each : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          f (r' i.succ) ≤ 1 + (1 : ℝ) / (30 * (3 : ℝ) ^ (i : ℕ)) := by
        intro i _
        have hi1 : 1 ≤ (i : ℕ) + 1 := by omega
        have hpow_le : (45 * 3 ^ ((i : ℕ) + 1 - 1)) ^ 2 + 45 * 3 ^ ((i : ℕ) + 1 - 1) + 1 ≤
            (r' i.succ) ^ 2 + r' i.succ + 1 := by
          calc
            (45 * 3 ^ ((i : ℕ) + 1 - 1)) ^ 2 + 45 * 3 ^ ((i : ℕ) + 1 - 1) + 1
                ≤ 13 ^ (2 * ((i : ℕ) + 1) + 1) :=
                  forty_five_mul_three_pow_sq_le_thirteen_pow_tools hi1
            _ ≤ p ^ (2 * ((i : ℕ) + 1) + 1) := Nat.pow_le_pow_left hp13 _
            _ ≤ p ^ a (i.succ.cast hm.symm) :=
                Nat.pow_le_pow_right (by omega) (ha_lb (i.succ.cast hm.symm))
            _ = (r' i.succ) ^ 2 + r' i.succ + 1 := (ha_eq _).symm
        have hr_ge : 45 * 3 ^ (i : ℕ) ≤ r' i.succ := by
          rw [show (i : ℕ) + 1 - 1 = (i : ℕ) by omega] at hpow_le
          by_contra! hlt
          nlinarith
        have h2 : 2 ≤ 45 * 3 ^ (i : ℕ) := by
          have : 1 ≤ 3 ^ (i : ℕ) := Nat.one_le_pow _ 3 (by decide)
          omega
        have hstep := prime_ratio_le_of_le_tools h2 hr_ge
        have hcast : ((45 * 3 ^ (i : ℕ) : ℕ) : ℝ) = 45 * (3 : ℝ) ^ (i : ℕ) := by push_cast; rfl
        rw [hcast] at hstep
        set x : ℝ := (3 : ℝ) ^ (i : ℕ)
        have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num)
        have hx_pos : 0 < x := by positivity
        have hdiv : (45 * x) / (45 * x - 1) ≤ 1 + 1 / (30 * x) := by
          rw [div_le_iff₀ (by linarith)]
          have : (45 * x) * (30 * x) ≤ (30 * x + 1) * (45 * x - 1) := by nlinarith
          calc
            45 * x = ((45 * x) * (30 * x)) / (30 * x) := by field_simp
            _ ≤ ((30 * x + 1) * (45 * x - 1)) / (30 * x) :=
              div_le_div_of_nonneg_right this (by positivity)
            _ = (1 + 1 / (30 * x)) * (45 * x - 1) := by field_simp
        exact hstep.trans hdiv
      have hprod_le : ∏ i : Fin m, f (r' i.succ) ≤
          ∏ i : Fin m, (1 + (1 : ℝ) / (30 * (3 : ℝ) ^ (i : ℕ))) :=
        finset_prod_le_prod_of_nonneg_tools Finset.univ (fun i _ ↦ zero_le_one.trans
          (hf_ge1 _ (hS (r' i.succ) (hr_mem _)).1.two_le)) hle_each
      have hfin_range :
          ∏ i : Fin m, (1 + (1 : ℝ) / (30 * (3 : ℝ) ^ (i : ℕ))) =
            ∏ j ∈ range m, (1 + (1 : ℝ) / (30 * (3 : ℝ) ^ j)) := by
        refine Finset.prod_bij (fun (i : Fin m) _ ↦ (i : ℕ))
          (fun i _ ↦ Finset.mem_range.mpr i.2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hfin_range] at hprod_le
      exact hprod_le.trans geom_thirty_third_tail_tools
    have hf0_nn : 0 ≤ f (r' 0) := zero_le_one.trans (hf_ge1 _ (hS (r' 0) (hr_mem _)).1.two_le)
    have htail_nn : 0 ≤ ∏ i : Fin m, f (r' i.succ) := Finset.prod_nonneg fun i _ ↦
      zero_le_one.trans (hf_ge1 _ (hS (r' i.succ) (hr_mem _)).1.two_le)
    exact mul_le_mul hf0 htail htail_nn (by norm_num)

private lemma lemma_2_3_case_three {n p α : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (ho : Odd n) (hp : n.Perfect) (hpr : p.Prime)
    (hs_pr : ∀ q ∈ s, q.Prime) (he : ∀ q ∈ s, e q % 3 = 1)
    (hn : n = p ^ α * ∏ q ∈ s, q ^ (2 * e q)) (hn0 : n ≠ 0)
    (hcop_s : ∀ q ∈ s, p.Coprime (q ^ (2 * e q)))
    (hcop_prod : p.Coprime (∏ q ∈ s, q ^ (2 * e q)))
    {m : ℕ} (hneq : n = p ^ α * m ^ 2)
    (hα_odd : Odd α) (hp4 : p % 4 = 1)
    (hm_pf : m.primeFactors = s) (hn_pf : n.primeFactors = insert p s)
    (hcyc_dvd_n : ∀ q ∈ s, q ^ 2 + q + 1 ∣ n) (h3s : 3 ∈ s) : False := by
  have h13_dvd : 13 ∣ n := by
    simpa using hcyc_dvd_n 3 h3s
  have hstep : ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → q ^ 2 + q + 1 ∣ n := by
    intro q hq hdvd hqp
    have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, hn0⟩
    rw [hn_pf, Finset.mem_insert] at hq_mem
    exact hcyc_dvd_n q (hq_mem.resolve_left hqp)
  have hp1_half_dvd : (p + 1) / 2 ∣ n := by
    obtain ⟨k, hk⟩ := hα_odd
    have hp1_sig : p + 1 ∣ σ 1 (p ^ α) := by
      rw [hk, ArithmeticFunction.sigma_one_apply_prime_pow hpr]
      clear hk
      induction k with
      | zero =>
        simp [Finset.sum_range_succ, add_comm]
      | succ j ih =>
        rw [show 2 * (j + 1) + 1 + 1 = (2 * j + 1 + 1) + 2 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have heq : (∑ i ∈ range (2 * j + 1 + 1), p ^ i) + p ^ (2 * j + 1 + 1) +
            p ^ (2 * j + 1 + 1 + 1) =
            (p + 1) * p ^ (2 * j + 1 + 1) + ∑ i ∈ range (2 * j + 1 + 1), p ^ i := by ring
        rw [heq]
        exact dvd_add (dvd_mul_right _ _) ih
    have hsig_p_dvd2 : σ 1 (p ^ α) ∣ 2 * n := by
      rw [← hp.sigma_one_eq_two_mul, hn, (hcop_prod.pow_left α).sigma_one_mul]
      exact dvd_mul_right _ _
    have h2_dvd : 2 * ((p + 1) / 2) ∣ 2 * n := by
      have h2eq : 2 * ((p + 1) / 2) = p + 1 := by omega
      rw [h2eq]
      exact hp1_sig.trans hsig_p_dvd2
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2_dvd
  have h7_dvd : 7 ∣ n := by
    rcases thirteen_chain_mem_or_seven_dvd hp4 h13_dvd hstep with hp_chain | h7
    · exact thirteen_chain_imp_seven_dvd hp_chain hp1_half_dvd hstep
    · exact h7
  have h7_step := hstep 7 (by decide) h7_dvd (fun h ↦ by subst h; norm_num at hp4)
  have h19_dvd : 19 ∣ n := dvd_trans ⟨3, rfl⟩ h7_step
  have h19_step := hstep 19 (by decide) h19_dvd (fun h ↦ by subst h; norm_num at hp4)
  have h127_dvd : 127 ∣ n := dvd_trans ⟨3, rfl⟩ h19_step
  have h127_step := hstep 127 (by decide) h127_dvd (fun h ↦ by subst h; norm_num at hp4)
  have h5419_dvd : 5419 ∣ n := dvd_trans ⟨3, rfl⟩ h127_step
  have h5419_step := hstep 5419 (by norm_num) h5419_dvd (fun h ↦ by subst h; norm_num at hp4)
  have h31_dvd : 31 ∣ n := dvd_trans ⟨947451, rfl⟩ h5419_step
  have h31_step := hstep 31 (by decide) h31_dvd (fun h ↦ by subst h; norm_num at hp4)
  have h331_dvd : 331 ∣ n := dvd_trans ⟨3, rfl⟩ h31_step
  have hsq_of_dvd_ne_p : ∀ {q : ℕ}, q.Prime → q ∣ n → q ≠ p → q ^ 2 ∣ n := by
    intro q hq hd hqp
    have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, hn0⟩
    rw [hn_pf, Finset.mem_insert] at hq_mem
    have hqs := hq_mem.resolve_left hqp
    have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors (hm_pf ▸ hqs)
    rw [hneq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqm 2) _
  have h3_sq : 3 ^ 2 ∣ n := hsq_of_dvd_ne_p Nat.prime_three
    (Nat.dvd_of_mem_primeFactors (hn_pf ▸ Finset.mem_insert_of_mem h3s))
    (fun h ↦ by subst h; norm_num at hp4)
  have h7_sq : 7 ^ 2 ∣ n := hsq_of_dvd_ne_p (by decide) h7_dvd (fun h ↦ by subst h; norm_num at hp4)
  have h19_sq : 19 ^ 2 ∣ n :=
    hsq_of_dvd_ne_p (by decide) h19_dvd (fun h ↦ by subst h; norm_num at hp4)
  have h31_sq : 31 ^ 2 ∣ n :=
    hsq_of_dvd_ne_p (by decide) h31_dvd (fun h ↦ by subst h; norm_num at hp4)
  have h127_sq : 127 ^ 2 ∣ n :=
    hsq_of_dvd_ne_p (by decide) h127_dvd (fun h ↦ by subst h; norm_num at hp4)
  have h331_sq : 331 ^ 2 ∣ n :=
    hsq_of_dvd_ne_p (by norm_num) h331_dvd (fun h ↦ by subst h; norm_num at hp4)
  have hbase_dvd : 3 ^ 2 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2 * 331 ^ 2 ∣ n := by
    have c1 : Nat.Coprime (3 ^ 2) (7 ^ 2) := by decide
    have c2 : Nat.Coprime (3 ^ 2 * 7 ^ 2) (19 ^ 2) := by decide
    have c3 : Nat.Coprime (3 ^ 2 * 7 ^ 2 * 19 ^ 2) (31 ^ 2) := by decide
    have c4 : Nat.Coprime (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2) (127 ^ 2) := by decide
    have c5 : Nat.Coprime (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2) (331 ^ 2) := by decide
    exact c5.mul_dvd_of_dvd_of_dvd
      (c4.mul_dvd_of_dvd_of_dvd
        (c3.mul_dvd_of_dvd_of_dvd
          (c2.mul_dvd_of_dvd_of_dvd
            (c1.mul_dvd_of_dvd_of_dvd h3_sq h7_sq) h19_sq) h31_sq) h127_sq) h331_sq
  have hbase_sig : σ 1 (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2 * 331 ^ 2) =
      13 * 57 * 381 * 993 * 16257 * 109893 := by
    have c1 : Nat.Coprime (3 ^ 2) (7 ^ 2) := by decide
    have c2 : Nat.Coprime (3 ^ 2 * 7 ^ 2) (19 ^ 2) := by decide
    have c3 : Nat.Coprime (3 ^ 2 * 7 ^ 2 * 19 ^ 2) (31 ^ 2) := by decide
    have c4 : Nat.Coprime (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2) (127 ^ 2) := by decide
    have c5 : Nat.Coprime (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2) (331 ^ 2) := by decide
    rw [c5.sigma_one_mul, c4.sigma_one_mul, c3.sigma_one_mul, c2.sigma_one_mul, c1.sigma_one_mul,
      sigma_one_prime_sq_tools Nat.prime_three, sigma_one_prime_sq_tools (by decide : Nat.Prime 7),
      sigma_one_prime_sq_tools (by norm_num : Nat.Prime 19),
      sigma_one_prime_sq_tools (by norm_num : Nat.Prime 31),
      sigma_one_prime_sq_tools (by norm_num : Nat.Prime 127),
      sigma_one_prime_sq_tools (by norm_num : Nat.Prime 331)]
    norm_num
  by_cases hp13 : p = 13
  · clear hbase_sig
    have hmem_s_of_dvd : ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 13 → q ∈ s := by
      intro q hq hd hq13
      have hqm : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, hn0⟩
      rw [hn_pf, hp13, Finset.mem_insert] at hqm
      exact hqm.resolve_left hq13
    have h7s : 7 ∈ s := hmem_s_of_dvd 7 (by decide) h7_dvd (by decide)
    have h19s : 19 ∈ s := hmem_s_of_dvd 19 (by decide) h19_dvd (by decide)
    have h31s : 31 ∈ s := hmem_s_of_dvd 31 (by decide) h31_dvd (by decide)
    have h3_dvd_of_mem : ∀ q ∈ s, 3 ∣ 2 * e q + 1 := fun q hq ↦
      ⟨2 * (e q / 3) + 1, by
        have h := he q hq
        have hd := Nat.div_add_mod (e q) 3
        linarith⟩
    have h3_sig_7 : 3 ∣ σ 1 (7 ^ (2 * e 7)) :=
      (Nat.dvd_sigma_one_prime_pow_iff_of_modEq_one (by decide : Nat.Prime 7) Nat.prime_three
        (by decide) (by decide : 7 ≡ 1 [MOD 3])).mpr (h3_dvd_of_mem 7 h7s)
    have h3_sig_19 : 3 ∣ σ 1 (19 ^ (2 * e 19)) :=
      (Nat.dvd_sigma_one_prime_pow_iff_of_modEq_one (by decide : Nat.Prime 19) Nat.prime_three
        (by decide) (by decide : 19 ≡ 1 [MOD 3])).mpr (h3_dvd_of_mem 19 h19s)
    have h3_sig_31 : 3 ∣ σ 1 (31 ^ (2 * e 31)) :=
      (Nat.dvd_sigma_one_prime_pow_iff_of_modEq_one (by decide : Nat.Prime 31) Nat.prime_three
        (by decide) (by decide : 31 ≡ 1 [MOD 3])).mpr (h3_dvd_of_mem 31 h31s)
    have h19_er : 19 ∈ s.erase 7 := Finset.mem_erase.mpr ⟨by decide, h19s⟩
    have h31_er : 31 ∈ (s.erase 7).erase 19 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h31s⟩⟩
    set s' := ((s.erase 7).erase 19).erase 31
    have hs_split : ∏ r ∈ s, r ^ (2 * e r) =
        7 ^ (2 * e 7) * (19 ^ (2 * e 19) * (31 ^ (2 * e 31) * ∏ r ∈ s', r ^ (2 * e r))) := by
      rw [← Finset.mul_prod_erase s (fun r ↦ r ^ (2 * e r)) h7s,
        ← Finset.mul_prod_erase (s.erase 7) (fun r ↦ r ^ (2 * e r)) h19_er,
        ← Finset.mul_prod_erase ((s.erase 7).erase 19) (fun r ↦ r ^ (2 * e r)) h31_er]
    have hcop7 : (7 ^ (2 * e 7)).Coprime
        (19 ^ (2 * e 19) * (31 ^ (2 * e 31) * ∏ r ∈ s', r ^ (2 * e r))) := by
      refine ((by decide : Nat.Coprime 7 19).pow _ _).mul_right
        (((by decide : Nat.Coprime 7 31).pow _ _).mul_right (Nat.Coprime.prod_right fun r hr ↦ ?_))
      have hr7 : r ≠ 7 := (Finset.ne_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
      exact (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr fun hd ↦ hr7
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7)
          (hs_pr r (Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))))).mp hd).symm).pow _ _)
    have hcop19 : (19 ^ (2 * e 19)).Coprime (31 ^ (2 * e 31) * ∏ r ∈ s', r ^ (2 * e r)) := by
      refine ((by decide : Nat.Coprime 19 31).pow _ _).mul_right
        (Nat.Coprime.prod_right fun r hr ↦ ?_)
      have hr19 : r ≠ 19 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
      exact (((by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr fun hd ↦ hr19
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 19)
          (hs_pr r (Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))))).mp hd).symm).pow _ _)
    have hcop31 : (31 ^ (2 * e 31)).Coprime (∏ r ∈ s', r ^ (2 * e r)) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hr31 : r ≠ 31 := Finset.ne_of_mem_erase hr
      exact (((by decide : Nat.Prime 31).coprime_iff_not_dvd.mpr fun hd ↦ hr31
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 31)
          (hs_pr r (Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))))).mp hd).symm).pow _ _)
    have h27_dvd_sig : 27 ∣ σ 1 n := by
      rw [hn, (hcop_prod.pow_left α).sigma_one_mul, hs_split, hcop7.sigma_one_mul,
        hcop19.sigma_one_mul, hcop31.sigma_one_mul]
      have hmul27 : 3 * (3 * 3) ∣ σ 1 (7 ^ (2 * e 7)) * (σ 1 (19 ^ (2 * e 19)) *
          (σ 1 (31 ^ (2 * e 31)) * σ 1 (∏ r ∈ s', r ^ (2 * e r)))) :=
        mul_dvd_mul h3_sig_7 (mul_dvd_mul h3_sig_19 (dvd_mul_of_dvd_left h3_sig_31 _))
      exact dvd_mul_of_dvd_right hmul27 _
    have h27_dvd_n : 27 ∣ n := by
      rw [hp.sigma_one_eq_two_mul] at h27_dvd_sig
      exact (by decide : Nat.Coprime 27 2).dvd_of_dvd_mul_left h27_dvd_sig
    have hcop_3_rest : (3 : ℕ).Coprime (p ^ α * ∏ r ∈ s.erase 3, r ^ (2 * e r)) := by
      refine ((Nat.prime_three.coprime_iff_not_dvd.mpr fun hd ↦
        (by subst hp13; decide : 3 ≠ p)
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp hd)).pow_right α).mul_right
        (Nat.Coprime.prod_right fun r hr ↦ ?_)
      exact ((Nat.prime_three.coprime_iff_not_dvd.mpr fun hd ↦ (Finset.ne_of_mem_erase hr)
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
          (hs_pr r (Finset.mem_of_mem_erase hr))).mp hd).symm).pow_right _)
    have hn_split3 : n = 3 ^ (2 * e 3) * (p ^ α * ∏ r ∈ s.erase 3, r ^ (2 * e r)) := by
      rw [hn, ← Finset.mul_prod_erase s (fun r ↦ r ^ (2 * e r)) h3s]
      ring
    have h27_dvd_3e : 3 ^ 3 ∣ 3 ^ (2 * e 3) := by
      rw [hn_split3] at h27_dvd_n
      exact (hcop_3_rest.pow_left 3).dvd_of_dvd_mul_right h27_dvd_n
    have he3_le : 3 ≤ 2 * e 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
      (Nat.le_of_dvd (pow_pos (by decide) _) h27_dvd_3e)
    have he3_ge4 : 4 ≤ e 3 := by
      have h := he 3 h3s
      have hd := Nat.div_add_mod (e 3) 3
      have hdiv1 : 1 ≤ e 3 / 3 := by
        by_contra! h0
        interval_cases (e 3 / 3)
        linarith
      linarith
    have h3_8_dvd : 3 ^ 8 ∣ n := by
      rw [hn_split3]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by linarith)) _
    set D := (3 ^ 8 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2 * 331 ^ 2) * 13
    have hD_dvd : D ∣ n := by
      have hbase8 : 3 ^ 8 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2 * 331 ^ 2 ∣ n := by
        have c1 : Nat.Coprime (3 ^ 8) (7 ^ 2) := by decide
        have c2 : Nat.Coprime (3 ^ 8 * 7 ^ 2) (19 ^ 2) := by decide
        have c3 : Nat.Coprime (3 ^ 8 * 7 ^ 2 * 19 ^ 2) (31 ^ 2) := by decide
        have c4 : Nat.Coprime (3 ^ 8 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2) (127 ^ 2) := by decide
        have c5 : Nat.Coprime (3 ^ 8 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2) (331 ^ 2) := by decide
        exact c5.mul_dvd_of_dvd_of_dvd
          (c4.mul_dvd_of_dvd_of_dvd
            (c3.mul_dvd_of_dvd_of_dvd
              (c2.mul_dvd_of_dvd_of_dvd
                (c1.mul_dvd_of_dvd_of_dvd h3_8_dvd h7_sq) h19_sq) h31_sq) h127_sq) h331_sq
      exact (by decide :
        Nat.Coprime (3 ^ 8 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2 * 331 ^ 2) 13).mul_dvd_of_dvd_of_dvd
        hbase8 h13_dvd
    have hD_sig : 2 * D < σ 1 D := by
      dsimp only [D]
      have c1 : Nat.Coprime (3 ^ 8) (7 ^ 2) := by decide
      have c2 : Nat.Coprime (3 ^ 8 * 7 ^ 2) (19 ^ 2) := by decide
      have c3 : Nat.Coprime (3 ^ 8 * 7 ^ 2 * 19 ^ 2) (31 ^ 2) := by decide
      have c4 : Nat.Coprime (3 ^ 8 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2) (127 ^ 2) := by decide
      have c5 : Nat.Coprime (3 ^ 8 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2) (331 ^ 2) := by decide
      have c6 : Nat.Coprime (3 ^ 8 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2 * 331 ^ 2) 13 := by decide
      have hsig3_8 : σ 1 (3 ^ 8) = 9841 := by
        rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]; norm_num
      have hsig13 : σ 1 13 = 14 := by
        rw [← pow_one 13, ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]
        norm_num
      rw [c6.sigma_one_mul, c5.sigma_one_mul, c4.sigma_one_mul, c3.sigma_one_mul,
        c2.sigma_one_mul, c1.sigma_one_mul, hsig3_8,
        sigma_one_prime_sq_tools (by decide : Nat.Prime 7),
        sigma_one_prime_sq_tools (by decide : Nat.Prime 19),
        sigma_one_prime_sq_tools (by decide : Nat.Prime 31),
        sigma_one_prime_sq_tools (by decide : Nat.Prime 127),
        sigma_one_prime_sq_tools (by norm_num : Nat.Prime 331), hsig13]
      norm_num
    have hD_ne_n : D ≠ n := by
      rintro rfl
      exact Nat.ne_of_gt hD_sig hp.sigma_one_eq_two_mul
    have hdef : D.Deficient := hp.deficient_of_mem_properDivisors (Nat.mem_properDivisors.mpr
      ⟨hD_dvd, lt_of_le_of_ne (Nat.le_of_dvd hp.2 hD_dvd) hD_ne_n⟩)
    rw [Nat.deficient_iff_sigma_one_lt_two_mul] at hdef
    exact Nat.not_lt_of_gt hD_sig hdef
  · have h13_sq : 13 ^ 2 ∣ n := hsq_of_dvd_ne_p (by norm_num) h13_dvd (Ne.symm hp13)
    set D := (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2 * 331 ^ 2) * 13 ^ 2
    have hD_dvd : D ∣ n :=
      (by decide : Nat.Coprime (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2 * 331 ^ 2)
        (13 ^ 2)).mul_dvd_of_dvd_of_dvd hbase_dvd h13_sq
    have hD_sig : 2 * D < σ 1 D := by
      dsimp only [D]
      have hcop_D : Nat.Coprime (3 ^ 2 * 7 ^ 2 * 19 ^ 2 * 31 ^ 2 * 127 ^ 2 * 331 ^ 2)
          (13 ^ 2) := by decide
      rw [hcop_D.sigma_one_mul, hbase_sig, sigma_one_prime_sq_tools (by decide : Nat.Prime 13)]
      norm_num
    have hD_ne_n : D ≠ n := by
      rintro rfl
      exact Nat.ne_of_gt hD_sig hp.sigma_one_eq_two_mul
    have hdef : D.Deficient := hp.deficient_of_mem_properDivisors (Nat.mem_properDivisors.mpr
      ⟨hD_dvd, lt_of_le_of_ne (Nat.le_of_dvd hp.2 hD_dvd) hD_ne_n⟩)
    rw [Nat.deficient_iff_sigma_one_lt_two_mul] at hdef
    exact Nat.not_lt_of_gt hD_sig hdef

/-- Lemma 2.3 (`\label{L2.3}`, McDaniel 1970): there is no odd perfect number of the form
$n = p^{\alpha} q_1^{2e_1} \cdots q_t^{2e_t}$ with
$e_1 \equiv \cdots \equiv e_t \equiv 1 \pmod 3$. -/
theorem lemma_2_3 {n p α : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (ho : Odd n) (hp : n.Perfect) (hpr : p.Prime) (hps : p ∉ s)
    (hs_pr : ∀ q ∈ s, q.Prime) (he : ∀ q ∈ s, e q % 3 = 1)
    (hn : n = p ^ α * ∏ q ∈ s, q ^ (2 * e q)) : False := by
  have hn0 : n ≠ 0 := hp.2.ne'
  have hcop_s : ∀ q ∈ s, p.Coprime (q ^ (2 * e q)) := fun q hq ↦
    (hpr.coprime_iff_not_dvd.mpr fun hd ↦ hps
      (((Nat.prime_dvd_prime_iff_eq hpr (hs_pr q hq)).mp hd) ▸ hq)).pow_right _
  have hcop_prod : p.Coprime (∏ q ∈ s, q ^ (2 * e q)) := Nat.Coprime.prod_right hcop_s
  set m := ∏ q ∈ s, q ^ e q
  have hm2_eq : ∏ q ∈ s, q ^ (2 * e q) = m ^ 2 := by
    dsimp only [m]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul, mul_comm]
  have hcop_m : p.Coprime m := Nat.Coprime.prod_right fun q hq ↦
    (hpr.coprime_iff_not_dvd.mpr fun hd ↦ hps
      (((Nat.prime_dvd_prime_iff_eq hpr (hs_pr q hq)).mp hd) ▸ hq)).pow_right _
  have hm0 : m ≠ 0 := Nat.ne_zero_of_prime_of_coprime hpr hcop_m
  have hneq : n = p ^ α * m ^ 2 := by rw [hn, hm2_eq]
  have hα_odd : Odd α := by
    have hspec_odd := hp.odd_factorization_eulerSpecialPrime ho
    have hsp_eq : n.eulerSpecialPrime = p := by
      by_contra hne
      exact (Nat.not_even_iff_odd.mpr hspec_odd)
        (Nat.even_factorization_of_eq_prime_pow_mul_sq hpr hm0 hneq hne)
    rwa [hsp_eq, Nat.factorization_eq_of_eq_prime_pow_mul_sq hpr hcop_m hm0 hneq] at hspec_odd
  have hfac_p : n.factorization p = α :=
    Nat.factorization_eq_of_eq_prime_pow_mul_sq hpr hcop_m hm0 hneq
  have hp4 : p % 4 = 1 :=
    hp.prime_mod_four_eq_one_of_odd_factorization ho (hfac_p ▸ hα_odd)
  have hα_pos : 1 ≤ α := hα_odd.pos
  have hp3 : p ≠ 3 := by omega
  have hm_pf : m.primeFactors = s := by
    ext q
    refine ⟨fun hq ↦ ?_, fun hqs ↦ ?_⟩
    · have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
      have hq_ex : ∃ r ∈ s, q ∣ r ^ e r := by
        dsimp only [m] at hq_dvd
        clear hps hs_pr he hn hcop_s hcop_prod m hm2_eq hm0 hcop_m hneq hq
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty] at hq_dvd
          exact absurd hq_dvd (Nat.Prime.not_dvd_one hq_pr)
        | insert a s ha ih =>
          rw [Finset.prod_insert ha] at hq_dvd
          rcases hq_pr.dvd_mul.mp hq_dvd with hqa | hqs'
          · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
          · obtain ⟨r, hr, hrd⟩ := ih hqs'
            exact ⟨r, Finset.mem_insert_of_mem hr, hrd⟩
      obtain ⟨r, hrs, hr_dvd⟩ := hq_ex
      have hqr : q = r :=
        (Nat.prime_dvd_prime_iff_eq hq_pr (hs_pr r hrs)).mp (hq_pr.dvd_of_dvd_pow hr_dvd)
      rwa [hqr]
    · have he_pos : e q ≠ 0 := by have := he q hqs; omega
      exact Nat.mem_primeFactors.mpr ⟨hs_pr q hqs,
        (dvd_pow_self q he_pos).trans (Finset.dvd_prod_of_mem (fun r ↦ r ^ e r) hqs), hm0⟩
  have hn_pf : n.primeFactors = insert p s := by
    rw [Nat.primeFactors_eq_insert_of_eq_prime_pow_mul_sq hpr hcop_m (by omega) hneq, hm_pf]
  have hs_card2 : 2 ≤ s.card := by
    have h3 := lemma_2_1 ho hp
    rw [hn_pf, Finset.card_insert_of_notMem hps] at h3
    omega
  have hcyc_dvd_n : ∀ q ∈ s, q ^ 2 + q + 1 ∣ n := by
    intro q hq
    have h3_dvd : 3 ∣ 2 * e q + 1 := by have := he q hq; omega
    have hcyc_sig : q ^ 2 + q + 1 ∣ σ 1 (q ^ (2 * e q)) := by
      rw [← PaperLib.Nat.cyclotomicEval_three]
      exact PaperLib.Nat.cyclotomicEval_three_dvd_sigma_one_prime_pow (hs_pr q hq) h3_dvd
    have hcop_rest : (q ^ (2 * e q)).Coprime (p ^ α * ∏ r ∈ s.erase q, r ^ (2 * e r)) := by
      refine ((hcop_s q hq).symm.pow_right α).mul_right (Nat.Coprime.prod_right fun r hr ↦ ?_)
      exact (((hs_pr q hq).coprime_iff_not_dvd.mpr fun hd ↦ (Finset.ne_of_mem_erase hr)
        ((Nat.prime_dvd_prime_iff_eq (hs_pr q hq)
          (hs_pr r (Finset.mem_of_mem_erase hr))).mp hd).symm).pow _ _)
    have hn_split : n = q ^ (2 * e q) * (p ^ α * ∏ r ∈ s.erase q, r ^ (2 * e r)) := by
      rw [hn, ← Finset.mul_prod_erase s (fun r ↦ r ^ (2 * e r)) hq]
      ring
    have hsig_dvd2 : σ 1 (q ^ (2 * e q)) ∣ 2 * n := by
      rw [← hp.sigma_one_eq_two_mul, hn_split, hcop_rest.sigma_one_mul]
      exact dvd_mul_right _ _
    exact (Nat.coprime_two_right.mpr (odd_prime_sq_add_self_add_one_tools q)).dvd_of_dvd_mul_left
      (hcyc_sig.trans hsig_dvd2)
  by_cases h3s : 3 ∈ s
  · exact lemma_2_3_case_three ho hp hpr hs_pr he hn hn0 hcop_s hcop_prod hneq hα_odd hp4
      hm_pf hn_pf hcyc_dvd_n h3s
  · -- Case 3 ∉ s: 3 ∤ n, so every q ∈ s has q % 3 = 2 and q^2 + q + 1 = p^a, yielding I(n) < 2.
    have h3_not_n : ¬ 3 ∣ n := by
      intro h3n
      have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
      rw [hn_pf, Finset.mem_insert] at h3_mem
      rcases h3_mem with h3p | h3s'
      · exact hp3 h3p.symm
      · exact h3s h3s'
    have hs_mod3 : ∀ q ∈ s, q % 3 = 2 := by
      intro q hq
      have hq_pr := hs_pr q hq
      have hq3 : q ≠ 3 := fun h3 ↦ h3s (h3 ▸ hq)
      have h3_dvd : 3 ∣ 2 * e q + 1 := by have := he q hq; omega
      have hcop_rest : (q ^ (2 * e q)).Coprime (p ^ α * ∏ r ∈ s.erase q, r ^ (2 * e r)) := by
        refine ((hcop_s q hq).symm.pow_right α).mul_right (Nat.Coprime.prod_right fun r hr ↦ ?_)
        exact (((hs_pr q hq).coprime_iff_not_dvd.mpr fun hd ↦ (Finset.ne_of_mem_erase hr)
          ((Nat.prime_dvd_prime_iff_eq (hs_pr q hq)
            (hs_pr r (Finset.mem_of_mem_erase hr))).mp hd).symm).pow _ _)
      have hn_split : n = q ^ (2 * e q) * (p ^ α * ∏ r ∈ s.erase q, r ^ (2 * e r)) := by
        rw [hn, ← Finset.mul_prod_erase s (fun r ↦ r ^ (2 * e r)) hq]
        ring
      have hsig_dvd2 : σ 1 (q ^ (2 * e q)) ∣ 2 * n := by
        rw [← hp.sigma_one_eq_two_mul, hn_split, hcop_rest.sigma_one_mul]
        exact dvd_mul_right _ _
      have hnot3_sig : ¬ 3 ∣ σ 1 (q ^ (2 * e q)) := fun h3s_dvd ↦ h3_not_n <|
        (Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬ 3 ∣ 2)).dvd_of_dvd_mul_left
          (h3s_dvd.trans hsig_dvd2)
      have hnot_mod1 : ¬ q ≡ 1 [MOD 3] := fun hmod1 ↦ hnot3_sig <|
        (Nat.dvd_sigma_one_prime_pow_iff_of_modEq_one hq_pr Nat.prime_three (by decide) hmod1).mpr
          h3_dvd
      have hnot0 : q % 3 ≠ 0 := fun h0 ↦
        hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_pr).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
      rw [Nat.ModEq] at hnot_mod1
      omega
    have hpow : ∀ q ∈ s, ∃ a : ℕ, Odd a ∧ 1 ≤ a ∧ q ^ 2 + q + 1 = p ^ a := by
      intro q hq
      have hq_pr := hs_pr q hq
      set c := q ^ 2 + q + 1
      have hc_gt1 : 1 < c := by dsimp only [c]; have := hq_pr.two_le; nlinarith
      have hc_dvd : c ∣ p ^ α * ∏ r ∈ s, r ^ (2 * e r) := hn ▸ hcyc_dvd_n q hq
      have hcop_c : c.Coprime (∏ r ∈ s, r ^ (2 * e r)) := by
        refine Nat.Coprime.prod_right fun r hr ↦ ?_
        refine ((hs_pr r hr).coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm.pow_right _
        have hr3 : r ≠ 3 := fun h3 ↦ h3s (h3 ▸ hr)
        have hr_mod1 : r % 3 = 1 := by
          dsimp only [c] at hd
          rw [← PaperLib.Nat.cyclotomicEval_three] at hd
          exact PaperLib.Nat.mod_three_eq_one_of_prime_dvd_cyclotomicEval_three
            (hs_pr r hr) hr3 hd
        have hr_mod2 := hs_mod3 r hr
        omega
      have hc_pe : c ∣ p ^ α := hcop_c.dvd_of_dvd_mul_right hc_dvd
      obtain ⟨a, _, ha_eq⟩ := (Nat.dvd_prime_pow hpr).mp hc_pe
      have ha_pos : 1 ≤ a := by
        by_contra! ha0
        interval_cases a
        simp at ha_eq
        omega
      have ha_odd : Odd a := by
        by_contra ha_even
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ha_even
        rw [hk, ← two_mul, pow_mul'] at ha_eq
        exact not_sq_prime_sq_add_self_add_one_tools hq_pr.one_lt.le ha_eq
      exact ⟨a, ha_odd, ha_pos, ha_eq⟩
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    obtain ⟨a₀, _, ha₀_pos, ha₀_eq⟩ := hpow q₀ hq₀
    have hp_dvd_cyc : p ∣ Nat.cyclotomicEval 3 q₀ := by
      rw [PaperLib.Nat.cyclotomicEval_three, ha₀_eq]
      exact dvd_pow_self p (by omega)
    have hp_mod3 : p % 3 = 1 :=
      PaperLib.Nat.mod_three_eq_one_of_prime_dvd_cyclotomicEval_three hpr hp3 hp_dvd_cyc
    have hp13 : 13 ≤ p := by
      have hp2 := hpr.two_le
      omega
    have hs_ge23 : ∀ q ∈ s, q.Prime ∧ 23 ≤ q := by
      intro q hq
      have hq_pr := hs_pr q hq
      have hmod := hs_mod3 q hq
      have hodd := Nat.odd_iff.mp
        (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hn_pf ▸ Finset.mem_insert_of_mem hq)))
      refine ⟨hq_pr, ?_⟩
      obtain ⟨a, ha_odd, ha_pos, ha_eq⟩ := hpow q hq
      by_contra! hlt23
      have hcases : q = 5 ∨ q = 11 ∨ q = 17 := by omega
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
    have hpe_lt : ((p ^ α).abundancyIndex : ℝ) < 13 / 12 := by
      have hle := (abundancyIndex_prime_pow_lt_div_pred_tools (e := α) hpr).trans_le
        (prime_ratio_le_of_le_tools (by decide) hp13)
      norm_num at hle
      exact hle
    have hI_eq : (2 : ℝ) = ((p ^ α).abundancyIndex : ℝ) *
        ∏ q ∈ s, ((q ^ (2 * e q)).abundancyIndex : ℝ) := by
      have hI2 : (n.abundancyIndex : ℝ) = 2 := by exact_mod_cast hp.abundancyIndex_eq_two
      rw [← hI2, hn, (hcop_prod.pow_left α).abundancyIndex_mul,
        Nat.abundancyIndex_prod_prime_pow hs_pr]
      push_cast
      rfl
    have hprod_le : ∏ q ∈ s, ((q ^ (2 * e q)).abundancyIndex : ℝ) ≤ (23 / 22 : ℝ) * (16 / 15) := by
      have hle_each : ∀ q ∈ s, ((q ^ (2 * e q)).abundancyIndex : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 1) := by
        intro q hq
        exact (abundancyIndex_prime_pow_lt_div_pred_tools (hs_pr q hq)).le
      have hprod_q : ∏ q ∈ s, ((q ^ (2 * e q)).abundancyIndex : ℝ) ≤
          ∏ q ∈ s, (q : ℝ) / ((q : ℝ) - 1) :=
        finset_prod_le_prod_of_nonneg_tools s (fun q hq ↦
          Rat.cast_nonneg.mpr (Nat.abundancyIndex_pos (pow_pos (hs_pr q hq).pos _)).le) hle_each
      exact hprod_q.trans (prod_prime_ratio_le_of_eq_prime_pow hs_ge23 hp13 hpow)
    have hs_pos : 0 < ∏ q ∈ s, ((q ^ (2 * e q)).abundancyIndex : ℝ) :=
      Finset.prod_pos fun q hq ↦
        Rat.cast_pos.mpr (Nat.abundancyIndex_pos (pow_pos (hs_pr q hq).pos _))
    have hmul := mul_lt_mul_of_pos_right hpe_lt hs_pos
    linarith

/-- Lemma 2.4 (`\label{L2.4}`, Starni 2006): if $n = p^{\alpha} 3^{2\beta} d^{2\beta}$ is an odd
perfect number with $d$ square-free and $\gcd(3, d) = \gcd(p, d) = 1$, then
$3^{2\beta} \mid \sigma_1(p^{\alpha})$. -/
theorem lemma_2_4 {n p α β d : ℕ} (ho : Odd n) (hp : n.Perfect) (hpr : p.Prime)
    (hd : Squarefree d) (h3d : Nat.Coprime 3 d) (hpd : Nat.Coprime p d)
    (hn : n = p ^ α * 3 ^ (2 * β) * d ^ (2 * β)) :
    3 ^ (2 * β) ∣ σ 1 (p ^ α) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  · have hd0 : d ≠ 0 := by
      rintro rfl
      simp at h3d
    have hd_eq : d = ∏ q ∈ d.primeFactors, q := (prod_squarefree_primeFactors_tools hd0 hd).symm
    have hd_pow : d ^ (2 * β) = ∏ q ∈ d.primeFactors, q ^ (2 * β) := by
      conv_lhs => rw [hd_eq, ← Finset.prod_pow]
    have hp3 : p ≠ 3 := by
      rintro rfl
      have hn' : n = 3 ^ (α + 2 * β) * (d ^ β) ^ 2 := by
        rw [hn, pow_add, ← pow_mul, mul_comm β 2]
      have hdβ0 : d ^ β ≠ 0 := pow_ne_zero β hd0
      have hspec_odd := hp.odd_factorization_eulerSpecialPrime ho
      have hsp_eq : n.eulerSpecialPrime = 3 := by
        by_contra hne
        exact (Nat.not_even_iff_odd.mpr hspec_odd)
          (Nat.even_factorization_of_eq_prime_pow_mul_sq Nat.prime_three hdβ0 hn' hne)
      have hmod4 := hp.prime_mod_four_eq_one_of_odd_factorization ho (hsp_eq ▸ hspec_odd)
      omega
    have h3_not_d : 3 ∉ d.primeFactors :=
      Nat.prime_three.notMem_primeFactors_of_coprime h3d
    have hp_not_d : p ∉ d.primeFactors :=
      hpr.notMem_primeFactors_of_coprime hpd
    have hnot_3_dvd_2b1 : ¬ 3 ∣ 2 * β + 1 := by
      intro h3_dvd
      have hβ_mod : β % 3 = 1 := by omega
      have hn_s : n = p ^ α * ∏ q ∈ insert 3 d.primeFactors, q ^ (2 * β) := by
        rw [Finset.prod_insert h3_not_d, ← hd_pow, hn]
        ring
      exact lemma_2_3 (e := fun _ ↦ β) ho hp hpr
        (by simp [hp3, hp_not_d])
        (fun q hq ↦ (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ Nat.prime_three)
          (fun h ↦ Nat.prime_of_mem_primeFactors h))
        (fun _ _ ↦ hβ_mod) hn_s
    have hcop_p3 : (p ^ α).Coprime (3 ^ (2 * β)) :=
      (hpr.coprime_iff_not_dvd.mpr fun h ↦
        hp3 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp h)).pow _ _
    have hcop_p3d : (p ^ α * 3 ^ (2 * β)).Coprime (d ^ (2 * β)) :=
      (hpd.pow α (2 * β)).mul_left (h3d.pow (2 * β) (2 * β))
    have hsig_n : σ 1 n =
        σ 1 (p ^ α) * (σ 1 (3 ^ (2 * β)) * ∏ q ∈ d.primeFactors, σ 1 (q ^ (2 * β))) := by
      rw [hn, hcop_p3d.sigma_one_mul, hcop_p3.sigma_one_mul, hd_pow,
        Nat.sigma_one_prod_prime_pow (fun _ hq ↦ Nat.prime_of_mem_primeFactors hq)]
      ring
    have h3_dvd_sig : 3 ^ (2 * β) ∣
        σ 1 (p ^ α) * (σ 1 (3 ^ (2 * β)) * ∏ q ∈ d.primeFactors, σ 1 (q ^ (2 * β))) := by
      rw [← hsig_n, hp.sigma_one_eq_two_mul, hn]
      exact ⟨2 * p ^ α * d ^ (2 * β), by ring⟩
    have hcop_other :
        (3 ^ (2 * β)).Coprime (σ 1 (3 ^ (2 * β)) * ∏ q ∈ d.primeFactors, σ 1 (q ^ (2 * β))) := by
      refine ((Nat.prime_three.coprime_sigma_one_pow (2 * β)).mul_right ?_).pow_left (2 * β)
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq3 : q ≠ 3 := fun h3 ↦ h3_not_d (h3 ▸ hq)
      refine Nat.prime_three.coprime_iff_not_dvd.mpr fun h3_dvd_q ↦ ?_
      by_cases hmod1 : q ≡ 1 [MOD 3]
      · exact hnot_3_dvd_2b1
          ((Nat.dvd_sigma_one_prime_pow_iff_of_modEq_one hq_pr Nat.prime_three (by decide) hmod1).mp
            h3_dvd_q)
      · rw [Nat.dvd_sigma_one_prime_pow_iff_orderOf_dvd hq_pr Nat.prime_three hmod1] at h3_dvd_q
        have hord2 : orderOf ((q : ℕ) : ZMod 3) = 2 := by
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          refine orderOf_eq_prime ?_ ?_
          · have hq_mod2 : q % 3 = 2 := by
              have h0 : q % 3 ≠ 0 := fun h0 ↦
                hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_pr).mp
                  (Nat.dvd_of_mod_eq_zero h0)).symm
              rw [Nat.ModEq] at hmod1
              omega
            have hcast2 : ((q : ℕ) : ZMod 3) = (2 : ZMod 3) := by
              rw [← Nat.cast_two, ZMod.natCast_eq_natCast_iff']
              exact hq_mod2
            rw [hcast2]; decide
          · intro h1
            apply hmod1
            rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at h1
            exact h1
        rw [hord2] at h3_dvd_q
        omega
    exact hcop_other.dvd_of_dvd_mul_right h3_dvd_sig

/-- Lemma 2.5 (`\label{L2.5}`, Sylvester 1888): there is no odd perfect number $n$ divisible by
$105 = 3 \cdot 5 \cdot 7$. -/
theorem lemma_2_5 {n : ℕ} (ho : Odd n) (hp : n.Perfect) : ¬ 105 ∣ n :=
  hp.not_one_hundred_five_dvd_of_odd ho

/-- Lemma 2.6(a) (`\label{L2.6}`, Dandapat–Hunsucker–Pomerance 1975): for primes $p, q$
with $q \ne 2$ and $p \equiv 1 \pmod q$ (note $p \equiv 1 \pmod q$ already implies $p \ne q$),
$q^b \parallel \sigma_1(p^c) \iff q^b \parallel c + 1$. -/
theorem lemma_2_6_a {p q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hmod : p ≡ 1 [MOD q]) :
    (q ^ b ∥ σ 1 (p ^ c)) ↔ (q ^ b ∥ c + 1) :=
  Nat.isExactDivisor_pow_sigma_one_prime_pow_of_modEq_one hp hq hq2 hmod

/-- Lemma 2.6(b) (`\label{L2.6}`, Dandapat–Hunsucker–Pomerance 1975, $b > a_q(p)$): for primes
$p, q$ with $q \ne 2$, $p \not\equiv 1 \pmod q$, and $a_q(p) < b$ (generalizing $p \ne q$, since
$a_q(q) = 0$ and the equivalence holds trivially when $p = q$),
$q^b \parallel \sigma_1(p^c) \iff
\mathrm{ord}_q(p) \mid c + 1 \land q^{b - a_q(p)} \parallel c + 1$. -/
theorem lemma_2_6_b {p q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hmod : ¬ p ≡ 1 [MOD q]) (hlt : Nat.multOrderPadicVal q p < b) :
    (q ^ b ∥ σ 1 (p ^ c)) ↔
      orderOf (p : ZMod q) ∣ c + 1 ∧
        (q ^ (b - Nat.multOrderPadicVal q p) ∥ c + 1) :=
  Nat.isExactDivisor_pow_sigma_one_prime_pow_iff_isExactDivisor_of_lt hp hq hq2 hmod hlt

/-- Lemma 2.6(b) boundary case ($b = a_q(p)$): for distinct primes $p, q$ with $q \ne 2$ and
$p \not\equiv 1 \pmod q$, $q^{a_q(p)} \parallel \sigma_1(p^c) \iff
\mathrm{ord}_q(p) \mid c + 1 \land q \nmid c + 1$. -/
theorem lemma_2_6_b_eq {p q c : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hq2 : q ≠ 2) (hmod : ¬ p ≡ 1 [MOD q]) :
    (q ^ Nat.multOrderPadicVal q p ∥ σ 1 (p ^ c)) ↔
      orderOf (p : ZMod q) ∣ c + 1 ∧ ¬ q ∣ c + 1 :=
  Nat.isExactDivisor_pow_multOrderPadicVal_sigma_one_prime_pow_iff hp hq hpq hq2 hmod

/-- Lemma 2.6(b) (`\label{L2.6}`, unified sharp form for all $b \ge 1$): for primes $p, q$ with
$q \ne 2$, $p \not\equiv 1 \pmod q$, and $1 \le b$ (generalizing $p \ne q$, since for $p = q$ both
sides fail for $b \ge 1$),
$q^b \parallel \sigma_1(p^c) \iff a_q(p) \le b \land \mathrm{ord}_q(p) \mid c + 1 \land
v_q(c + 1) = b - a_q(p)$. -/
theorem lemma_2_6_b_of_one_le {p q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hmod : ¬ p ≡ 1 [MOD q]) (hb : 1 ≤ b) :
    (q ^ b ∥ σ 1 (p ^ c)) ↔
      Nat.multOrderPadicVal q p ≤ b ∧
        orderOf (p : ZMod q) ∣ c + 1 ∧
        padicValNat q (c + 1) = b - Nat.multOrderPadicVal q p :=
  Nat.isExactDivisor_pow_sigma_one_prime_pow_of_not_modEq_one hp hq hq2 hmod hb

/-- Counterexample to the literal divisibility wording of Lemma 2.6(b) (`\label{L2.6}`,
`main.tex:326`, `arXiv:2304.04109v1`): taking
$(p, q, b, c) = (5, 3, 2, 17)$ satisfies all hypotheses of Lemma 2.6(b) together with
$b \ge a_3(5)$, $\mathrm{ord}_3(5) \mid 17 + 1$, and $3^{2 - a_3(5)} \mid 17 + 1$, yet
$3^2 \nparallel \sigma_1(5^{17})$ (in fact $3^3 \parallel \sigma_1(5^{17})$). -/
theorem lemma_2_6_b_literal_counterexample :
    Nat.Prime 5 ∧ Nat.Prime 3 ∧ (5 : ℕ) ≠ 3 ∧ (3 : ℕ) ≠ 2 ∧ ¬ (5 ≡ 1 [MOD 3]) ∧
      Nat.multOrderPadicVal 3 5 ≤ 2 ∧ orderOf (5 : ZMod 3) ∣ 17 + 1 ∧
      3 ^ (2 - Nat.multOrderPadicVal 3 5) ∣ 17 + 1 ∧ ¬ (3 ^ 2 ∥ σ 1 (5 ^ 17)) := by
  refine ⟨by decide, Nat.prime_three, by decide, by decide, by decide,
    by rw [Nat.multOrderPadicVal_three_five]; decide,
    by rw [Nat.orderOf_five_zmod_three]; decide,
    by rw [Nat.multOrderPadicVal_three_five]; decide, ?_⟩
  intro hex
  have hne : σ 1 (5 ^ 17) ≠ 0 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    positivity
  have hfac : (σ 1 (5 ^ 17)).factorization 3 = 2 :=
    (Nat.isExactDivisor_prime_pow_iff_factorization_eq Nat.prime_three (by decide) hne).mp hex
  have hval : padicValNat 3 (σ 1 (5 ^ 17)) = 2 := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_three]
    exact hfac
  have h3 := Nat.padicValNat_three_sigma_one_five_pow_seventeen
  omega

end Papers.arxiv_2304_04109
