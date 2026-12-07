module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hùng Việt Chu, "A Threshold for the Best Two-term Underapproximation by Egyptian Fractions",
arXiv:2306.12564 (v2), https://arxiv.org/abs/2306.12564v2. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2306_12564.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Family Recurrences and All-Length Best Underapproximations (`arXiv:2306.12564v2`)

This module formalizes Section 5 of Hùng Việt Chu,
*"A Threshold for the Best Two-term Underapproximation by Egyptian Fractions"*
(`arXiv:2306.12564v2`), establishing explicit product-plus-one recurrences for the greedy
Egyptian fraction expansion of rational numbers `p / q` in two arithmetic families and deriving
all-length unique best underapproximation optimality for odd denominators with `upsilon p q = 2`.
Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- Recurrence when `upsilon p q ∣ q` (generalizing Nathanson's `p ∣ q + 1` recurrence):
  `Papers.arxiv_2306_12564.mk4`, `Papers.arxiv_2306_12564.mk4_succ`,
  `Papers.arxiv_2306_12564.mk4_dvd_sub_one`.
- Recurrence when `q` is odd and `upsilon p q = 2`:
  `Papers.arxiv_2306_12564.pl1`, `Papers.arxiv_2306_12564.pl1_one_eq_floor`,
  `Papers.arxiv_2306_12564.pl1_succ`, `Papers.arxiv_2306_12564.pl1_dvd_sub_one`.
- Counterexample to eventual `a_0 ∣ a_n - 1` divisibility at `θ = 9 / 28`:
  `Papers.arxiv_2306_12564.example_nine_twenty_eighths`.
- Strict prefix-product inequality from maximal suffix dominance and all-length unique best
  underapproximation theorem for odd `q` with `upsilon p q = 2` (with concrete witness at
  `θ = 3 / 7`):
  `Papers.arxiv_2306_12564.clll1`,
  `Papers.arxiv_2306_12564.fthm2`,
  `Papers.arxiv_2306_12564.example_three_sevenths_unique_best`.

## Source correspondence

- `Egyptian_v3.tex` (`arXiv:2306.12564v2`):
  - Section 1 & Section 5, Theorem `\ref{mk4}` (`\eqref{ef1}`):
    `Papers.arxiv_2306_12564.mk4`, `Papers.arxiv_2306_12564.mk4_succ`,
    `Papers.arxiv_2306_12564.mk4_dvd_sub_one`.
  - Section 1 & Section 5, Proposition `\ref{pl1}`:
    `Papers.arxiv_2306_12564.pl1`, `Papers.arxiv_2306_12564.pl1_one_eq_floor`,
    `Papers.arxiv_2306_12564.pl1_succ`, `Papers.arxiv_2306_12564.pl1_dvd_sub_one`.
  - Section 1, Cited Theorem `\ref{Nathm}`:
    `Real.isUniqueBestEgyptianUnderapprox_of_dvd_add_one`.
  - Section 5, Example at `\theta = 9 / 28`:
    `Papers.arxiv_2306_12564.example_nine_twenty_eighths`.
  - Section 5, Cited Theorem `\ref{ki}`:
    `Real.sum_inv_lt_sum_inv_of_prod_le_nat`.
  - Section 5, Claim `\ref{clll1}`:
    `Papers.arxiv_2306_12564.clll1`.
  - Section 1 & Section 5, Theorem `\ref{fthm2}`:
    `Papers.arxiv_2306_12564.fthm2`,
    `Papers.arxiv_2306_12564.example_three_sevenths_unique_best`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12564

/-! ### 1. Inductive Step for Product-Reciprocal Greedy Remainders -/

private lemma egyptianGreedy_step_of_rem_eq_one_div_mul_prod {θ : ℝ} {r n : ℕ} (hr : 0 < r)
    (hrem : Real.egyptianGreedyRem θ n =
      1 / ((r : ℝ) * ∏ i ∈ Finset.range n, (Real.egyptianGreedy θ i : ℝ))) :
    Real.egyptianGreedy θ n = r * ∏ i ∈ Finset.range n, Real.egyptianGreedy θ i + 1 ∧
      Real.egyptianGreedyRem θ (n + 1) =
        1 / ((r : ℝ) * ∏ i ∈ Finset.range (n + 1), (Real.egyptianGreedy θ i : ℝ)) := by
  set P : ℕ := r * ∏ i ∈ Finset.range n, Real.egyptianGreedy θ i
  have hP_pos : 0 < P :=
    Nat.mul_pos hr (Finset.prod_pos fun i _ ↦ Real.egyptianGreedy_pos θ i)
  have hP_cast : (P : ℝ) =
      (r : ℝ) * ∏ i ∈ Finset.range n, (Real.egyptianGreedy θ i : ℝ) := by
    simp only [P, Nat.cast_mul, Nat.cast_prod]
  have han : Real.egyptianGreedy θ n = P + 1 := by
    rw [Real.egyptianGreedy_def, hrem, ← hP_cast, Real.egyptianGreedyStep_one_div_nat hP_pos]
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
  have hP1_ne : (P : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨han, ?_⟩
  rw [Real.egyptianGreedyRem_succ, hrem, ← hP_cast, Finset.prod_range_succ, ← mul_assoc,
    ← hP_cast, han, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private lemma egyptianGreedy_succ_of_prod_add_one {a : ℕ → ℕ} {r n : ℕ}
    (hn : a n = r * (∏ i ∈ Finset.range n, a i) + 1)
    (hn1 : a (n + 1) = r * (∏ i ∈ Finset.range (n + 1), a i) + 1) :
    a (n + 1) = (a n) ^ 2 - a n + 1 := by
  set P : ℕ := r * ∏ i ∈ Finset.range n, a i
  have han : a n = P + 1 := hn
  rw [hn1, Finset.prod_range_succ, ← mul_assoc,
    show r * ∏ i ∈ Finset.range n, a i = P from rfl, han,
    show (P + 1) ^ 2 = P * (P + 1) + (P + 1) by ring, Nat.add_sub_cancel]

/-! ### 2. Explicit Greedy Recurrence When $\Upsilon(p, q) \mid q$ -/

/-- For positive integers `p ≤ q` such that `upsilon p q ∣ q`, the greedy Egyptian fraction
expansion `(a_n)_{n ≥ 0}` of `p / q` satisfies `a_0 = (q + upsilon p q) / p`,
`r_n = 1 / ((q / upsilon p q) * ∏_{i < n} a_i)` for all `n ≥ 1`, and
`a_n = (q / upsilon p q) * (∏_{i < n} a_i) + 1` for all `n ≥ 1`. -/
theorem mk4 {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hdvd : upsilon p q ∣ q) :
    Real.egyptianGreedy ((p : ℝ) / q) 0 = (q + upsilon p q) / p ∧
      (∀ n : ℕ, 1 ≤ n →
        Real.egyptianGreedyRem ((p : ℝ) / q) n =
          1 / (((q / upsilon p q : ℕ) : ℝ) *
            ∏ i ∈ Finset.range n, (Real.egyptianGreedy ((p : ℝ) / q) i : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n →
        Real.egyptianGreedy ((p : ℝ) / q) n =
          (q / upsilon p q) * ∏ i ∈ Finset.range n, Real.egyptianGreedy ((p : ℝ) / q) i + 1) := by
  set u : ℕ := upsilon p q
  set r : ℕ := q / u
  have hu_pos : 0 < u := upsilon_pos hp q
  have hq_pos : 0 < q := lt_of_lt_of_le hp hpq
  have hur : u * r = q := Nat.mul_div_cancel' hdvd
  have hr_pos : 0 < r := by
    by_contra! hr0
    rw [Nat.le_zero.mp hr0, Nat.mul_zero] at hur
    omega
  have ha0 : Real.egyptianGreedy ((p : ℝ) / q) 0 = (q + u) / p :=
    egyptianGreedy_zero_of_upsilon hp hpq
  have hpa0 : p * Real.egyptianGreedy ((p : ℝ) / q) 0 = q + u := by
    rw [ha0]
    exact Nat.mul_div_cancel' (dvd_add_upsilon hp q)
  have hrem_ind : ∀ k : ℕ,
      Real.egyptianGreedyRem ((p : ℝ) / q) (k + 1) =
        1 / ((r : ℝ) *
          ∏ i ∈ Finset.range (k + 1), (Real.egyptianGreedy ((p : ℝ) / q) i : ℝ)) := by
    intro k
    induction k with
    | zero =>
      rw [Real.egyptianGreedyRem_succ, Real.egyptianGreedyRem_zero, Finset.range_one,
        Finset.prod_singleton]
      have hpa0_real : (p : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) = (q : ℝ) + u := by
        exact_mod_cast hpa0
      have hur_real : (u : ℝ) * (r : ℝ) = (q : ℝ) := by exact_mod_cast hur
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have ha0_ne : (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Real.egyptianGreedy_pos _ 0).ne'
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
      calc (p : ℝ) / (q : ℝ) - 1 / (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ)
          = ((p : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) - (q : ℝ)) /
              ((q : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ)) := by
            field_simp
        _ = (u : ℝ) / ((u : ℝ) * (r : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ)) := by
            rw [hpa0_real, ← hur_real]
            ring
        _ = 1 / ((r : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ)) := by
            field_simp
    | succ k ih =>
      exact (egyptianGreedy_step_of_rem_eq_one_div_mul_prod hr_pos ih).2
  have hrem_all : ∀ n : ℕ, 1 ≤ n →
      Real.egyptianGreedyRem ((p : ℝ) / q) n =
        1 / ((r : ℝ) * ∏ i ∈ Finset.range n, (Real.egyptianGreedy ((p : ℝ) / q) i : ℝ)) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact hrem_ind k
  refine ⟨ha0, hrem_all, fun n hn ↦ ?_⟩
  exact (egyptianGreedy_step_of_rem_eq_one_div_mul_prod hr_pos (hrem_all n hn)).1

/-- Quadratic recurrence `a_{n + 1} = a_n^2 - a_n + 1` for all `n ≥ 1` when `0 < p ≤ q` and
`upsilon p q ∣ q`. -/
theorem mk4_succ {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hdvd : upsilon p q ∣ q) {n : ℕ}
    (hn : 1 ≤ n) :
    Real.egyptianGreedy ((p : ℝ) / q) (n + 1) =
      (Real.egyptianGreedy ((p : ℝ) / q) n) ^ 2 - Real.egyptianGreedy ((p : ℝ) / q) n + 1 := by
  have hprod := (mk4 hp hpq hdvd).2.2
  exact egyptianGreedy_succ_of_prod_add_one (hprod n hn) (hprod (n + 1) (by omega))

/-- Divisibility `a_i ∣ a_n - 1` for all `i < n` and `n ≥ 1` when `0 < p ≤ q` and
`upsilon p q ∣ q`. -/
theorem mk4_dvd_sub_one {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hdvd : upsilon p q ∣ q) {i n : ℕ}
    (hn : 1 ≤ n) (hi : i < n) :
    Real.egyptianGreedy ((p : ℝ) / q) i ∣ Real.egyptianGreedy ((p : ℝ) / q) n - 1 := by
  rw [(mk4 hp hpq hdvd).2.2 n hn, Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)) _

/-! ### 3. Explicit Greedy Recurrence When $q$ Is Odd and $\Upsilon(p, q) = 2$ -/

/-- For positive integers `p ≤ q` with `q` odd and `upsilon p q = 2`, the greedy Egyptian fraction
expansion `(a_n)_{n ≥ 0}` of `p / q` satisfies `a_0 = (q + 2) / p`, `a_1 = (q * a_0) / 2 + 1`,
`r_n = 1 / (q * ∏_{i < n} a_i)` for all `n ≥ 2`, and `a_n = q * (∏_{i < n} a_i) + 1` for all
`n ≥ 2`. -/
theorem pl1 {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hq_odd : Odd q) (hu : upsilon p q = 2) :
    Real.egyptianGreedy ((p : ℝ) / q) 0 = (q + 2) / p ∧
      Real.egyptianGreedy ((p : ℝ) / q) 1 =
        (q * Real.egyptianGreedy ((p : ℝ) / q) 0) / 2 + 1 ∧
      (∀ n : ℕ, 2 ≤ n →
        Real.egyptianGreedyRem ((p : ℝ) / q) n =
          1 / ((q : ℝ) *
            ∏ i ∈ Finset.range n, (Real.egyptianGreedy ((p : ℝ) / q) i : ℝ))) ∧
      (∀ n : ℕ, 2 ≤ n →
        Real.egyptianGreedy ((p : ℝ) / q) n =
          q * ∏ i ∈ Finset.range n, Real.egyptianGreedy ((p : ℝ) / q) i + 1) := by
  have hq_pos : 0 < q := lt_of_lt_of_le hp hpq
  have hp_dvd : p ∣ q + 2 := hu ▸ dvd_add_upsilon hp q
  have ha0 : Real.egyptianGreedy ((p : ℝ) / q) 0 = (q + 2) / p := by
    rw [egyptianGreedy_zero_of_upsilon hp hpq, hu]
  have hpa0 : p * Real.egyptianGreedy ((p : ℝ) / q) 0 = q + 2 := by
    rw [ha0]
    exact Nat.mul_div_cancel' hp_dvd
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have ha0_pos : 0 < Real.egyptianGreedy ((p : ℝ) / q) 0 := Real.egyptianGreedy_pos _ 0
  have ha0_ne : (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ha0_pos.ne'
  have hrem1 : Real.egyptianGreedyRem ((p : ℝ) / q) 1 =
      2 / (((q * Real.egyptianGreedy ((p : ℝ) / q) 0 : ℕ) : ℝ)) := by
    rw [Real.egyptianGreedyRem_succ, Real.egyptianGreedyRem_zero, Nat.cast_mul]
    have hpa0_real : (p : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) = (q : ℝ) + 2 := by
      exact_mod_cast hpa0
    calc (p : ℝ) / (q : ℝ) - 1 / (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ)
        = ((p : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) - (q : ℝ)) /
            ((q : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ)) := by
          field_simp
      _ = 2 / ((q : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ)) := by
          rw [hpa0_real]
          ring
  have ha1 : Real.egyptianGreedy ((p : ℝ) / q) 1 =
      (q * Real.egyptianGreedy ((p : ℝ) / q) 0) / 2 + 1 := by
    rw [Real.egyptianGreedy_def, hrem1, Real.egyptianGreedyStep_def, one_div_div]
    congr 1
    rw [Nat.floor_eq_iff (by positivity)]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (q * Real.egyptianGreedy ((p : ℝ) / q) 0) 2
    · rw [div_lt_iff₀ (by norm_num)]
      have hlt : q * Real.egyptianGreedy ((p : ℝ) / q) 0 <
          ((q * Real.egyptianGreedy ((p : ℝ) / q) 0) / 2 + 1) * 2 := by
        omega
      exact_mod_cast hlt
  have ha0_odd : Odd (Real.egyptianGreedy ((p : ℝ) / q) 0) := by
    have hmul_odd : Odd (p * Real.egyptianGreedy ((p : ℝ) / q) 0) := by
      rw [hpa0]
      exact hq_odd.add_even (even_two)
    exact (Nat.odd_mul.mp hmul_odd).2
  have hqa0_odd : Odd (q * Real.egyptianGreedy ((p : ℝ) / q) 0) := hq_odd.mul ha0_odd
  have h2a1 : 2 * Real.egyptianGreedy ((p : ℝ) / q) 1 =
      q * Real.egyptianGreedy ((p : ℝ) / q) 0 + 1 := by
    obtain ⟨m, hm⟩ := hqa0_odd
    rw [ha1, hm]
    omega
  have hrem_ind : ∀ k : ℕ,
      Real.egyptianGreedyRem ((p : ℝ) / q) (k + 2) =
        1 / ((q : ℝ) *
          ∏ i ∈ Finset.range (k + 2), (Real.egyptianGreedy ((p : ℝ) / q) i : ℝ)) := by
    intro k
    induction k with
    | zero =>
      rw [Real.egyptianGreedyRem_succ, hrem1, Nat.cast_mul, Finset.prod_range_succ,
        Finset.range_one, Finset.prod_singleton, ← mul_assoc]
      have ha1_ne : (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Real.egyptianGreedy_pos _ 1).ne'
      have h2a1_real : 2 * (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ) =
          (q : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) + 1 := by
        exact_mod_cast h2a1
      calc 2 / ((q : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ)) -
            1 / (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ)
          = (2 * (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ) -
              (q : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ)) /
              ((q : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) *
                (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ)) := by
            field_simp
        _ = 1 / ((q : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) *
              (Real.egyptianGreedy ((p : ℝ) / q) 1 : ℝ)) := by
            rw [h2a1_real]
            ring
    | succ k ih =>
      exact (egyptianGreedy_step_of_rem_eq_one_div_mul_prod hq_pos ih).2
  have hrem_all : ∀ n : ℕ, 2 ≤ n →
      Real.egyptianGreedyRem ((p : ℝ) / q) n =
        1 / ((q : ℝ) * ∏ i ∈ Finset.range n, (Real.egyptianGreedy ((p : ℝ) / q) i : ℝ)) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact hrem_ind k
  refine ⟨ha0, ha1, hrem_all, fun n hn ↦ ?_⟩
  exact (egyptianGreedy_step_of_rem_eq_one_div_mul_prod hq_pos (hrem_all n hn)).1

/-- Real-floor formula `a_1 = ⌊(q : ℝ) * a_0 / 2⌋₊ + 1` for the second greedy denominator when
`0 < p ≤ q`, `q` is odd, and `upsilon p q = 2`. -/
theorem pl1_one_eq_floor {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hq_odd : Odd q)
    (hu : upsilon p q = 2) :
    Real.egyptianGreedy ((p : ℝ) / q) 1 =
      ⌊(q : ℝ) * (Real.egyptianGreedy ((p : ℝ) / q) 0 : ℝ) / 2⌋₊ + 1 := by
  rw [(pl1 hp hpq hq_odd hu).2.1]
  congr 1
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self (q * Real.egyptianGreedy ((p : ℝ) / q) 0) 2
  · rw [div_lt_iff₀ (by norm_num)]
    have hlt : q * Real.egyptianGreedy ((p : ℝ) / q) 0 <
        ((q * Real.egyptianGreedy ((p : ℝ) / q) 0) / 2 + 1) * 2 := by omega
    exact_mod_cast hlt

/-- Quadratic recurrence `a_{n + 1} = a_n^2 - a_n + 1` for all `n ≥ 2` when `0 < p ≤ q`, `q` is
odd, and `upsilon p q = 2`. -/
theorem pl1_succ {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hq_odd : Odd q) (hu : upsilon p q = 2)
    {n : ℕ} (hn : 2 ≤ n) :
    Real.egyptianGreedy ((p : ℝ) / q) (n + 1) =
      (Real.egyptianGreedy ((p : ℝ) / q) n) ^ 2 - Real.egyptianGreedy ((p : ℝ) / q) n + 1 := by
  have hprod := (pl1 hp hpq hq_odd hu).2.2.2
  exact egyptianGreedy_succ_of_prod_add_one (hprod n hn) (hprod (n + 1) (by omega))

/-- Divisibility `a_i ∣ a_n - 1` for all `i < n` and `n ≥ 2` when `0 < p ≤ q`, `q` is odd, and
`upsilon p q = 2`. -/
theorem pl1_dvd_sub_one {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hq_odd : Odd q)
    (hu : upsilon p q = 2) {i n : ℕ} (hn : 2 ≤ n) (hi : i < n) :
    Real.egyptianGreedy ((p : ℝ) / q) i ∣ Real.egyptianGreedy ((p : ℝ) / q) n - 1 := by
  rw [(pl1 hp hpq hq_odd hu).2.2.2 n hn, Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)) _

/-! ### 4. Counterexample to Eventual Divisibility at $\theta = 9 / 28$ -/

private lemma mod_four_sq_sub_add_one {x : ℕ} (hx : x % 4 = 3) :
    (x ^ 2 - x + 1) % 4 = 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, x = 4 * m + 3 := ⟨x / 4, by omega⟩
  have hle : 4 * m + 3 ≤ (4 * m + 3) ^ 2 := by nlinarith
  have hid : (4 * m + 3) ^ 2 - (4 * m + 3) + 1 = 4 * (4 * m ^ 2 + 5 * m + 1) + 3 := by
    zify [hle]
    ring
  rw [hid]
  omega

/-- None of the first nine greedy denominators of `9 / 28` satisfies `a_i ≡ 1 (mod 4)`, and since
`a_8 ≡ 3 (mod 4)` and `a_{n + 1} = a_n^2 - a_n + 1` for `n ≥ 1`, every `a_n` with `n ≥ 8`
satisfies `a_n ≡ 3 (mod 4)`. Consequently `a_0 = 4` never divides `a_n - 1` for any `n ≥ 1`. -/
theorem example_nine_twenty_eighths :
    Real.egyptianGreedy (9 / 28) 0 = 4 ∧
      Real.egyptianGreedy (9 / 28) 1 = 15 ∧
      Real.egyptianGreedy (9 / 28) 2 = 211 ∧
      Real.egyptianGreedy (9 / 28) 3 = 44311 ∧
      Real.egyptianGreedy (9 / 28) 4 = 1963420411 ∧
      Real.egyptianGreedy (9 / 28) 5 = 3855019708367988511 ∧
      Real.egyptianGreedy (9 / 28) 6 = 14861176951905611184725545411860008611 ∧
      Real.egyptianGreedy (9 / 28) 7 =
        220854580395850552531842289089175529937535309395681309187277137641134140711 ∧
      Real.egyptianGreedy (9 / 28) 8 =
        48776745681827215201073590705821720129907215948452411133840819544687359972 *
            10 ^ 75 +
          408576801483754037949229638828609122243178453897962110488158061591213444811 ∧
      (∀ i < 9, Real.egyptianGreedy (9 / 28) i % 4 ≠ 1) ∧
      Real.egyptianGreedy (9 / 28) 8 % 4 = 3 ∧
      (∀ n ≥ 8, Real.egyptianGreedy (9 / 28) n % 4 = 3) ∧
      (∀ n ≥ 1, ¬ (Real.egyptianGreedy (9 / 28) 0 ∣ Real.egyptianGreedy (9 / 28) n - 1)) := by
  have ha0 : Real.egyptianGreedy (9 / 28) 0 = 4 := by
    rw [Real.egyptianGreedy_zero]
    exact (Real.egyptianGreedyStep_eq_iff (by norm_num) (by omega)).mpr ⟨by norm_num, by norm_num⟩
  have hrem1 : Real.egyptianGreedyRem (9 / 28) 1 = 1 / ((14 : ℕ) : ℝ) := by
    rw [Real.egyptianGreedyRem_succ, Real.egyptianGreedyRem_zero, ha0]
    norm_num
  have hshift : ∀ k : ℕ,
      Real.egyptianGreedy (9 / 28) (k + 1) = Real.egyptianGreedy (1 / ((14 : ℕ) : ℝ)) k := by
    intro k
    rw [Nat.add_comm k 1, Real.egyptianGreedy_add, hrem1]
  have hsucc : ∀ k : ℕ,
      Real.egyptianGreedy (9 / 28) (k + 2) =
        (Real.egyptianGreedy (9 / 28) (k + 1)) ^ 2 -
          Real.egyptianGreedy (9 / 28) (k + 1) + 1 := by
    intro k
    rw [hshift (k + 1), hshift k]
    exact Real.egyptianGreedy_one_div_nat_succ (q := 14) (by omega) k
  have ha1 : Real.egyptianGreedy (9 / 28) 1 = 15 := by
    rw [hshift 0, Real.egyptianGreedy_zero]
    exact Real.egyptianGreedyStep_one_div_nat (q := 14) (by omega)
  have ha2 : Real.egyptianGreedy (9 / 28) 2 = 211 := by
    rw [hsucc 0, ha1]; norm_num
  have ha3 : Real.egyptianGreedy (9 / 28) 3 = 44311 := by
    rw [hsucc 1, ha2]; norm_num
  have ha4 : Real.egyptianGreedy (9 / 28) 4 = 1963420411 := by
    rw [hsucc 2, ha3]; norm_num
  have ha5 : Real.egyptianGreedy (9 / 28) 5 = 3855019708367988511 := by
    rw [hsucc 3, ha4]; norm_num
  have ha6 : Real.egyptianGreedy (9 / 28) 6 = 14861176951905611184725545411860008611 := by
    rw [hsucc 4, ha5]; norm_num
  have ha7 : Real.egyptianGreedy (9 / 28) 7 =
      220854580395850552531842289089175529937535309395681309187277137641134140711 := by
    rw [hsucc 5, ha6]; norm_num
  have ha8 : Real.egyptianGreedy (9 / 28) 8 =
      48776745681827215201073590705821720129907215948452411133840819544687359972 *
          10 ^ 75 +
        408576801483754037949229638828609122243178453897962110488158061591213444811 := by
    rw [hsucc 6, ha7]; norm_num
  have hmod_lt9 : ∀ i < 9, Real.egyptianGreedy (9 / 28) i % 4 ≠ 1 := by
    intro i hi
    interval_cases i <;> omega
  have ha8_mod : Real.egyptianGreedy (9 / 28) 8 % 4 = 3 := by
    omega
  have hmod_ge8 : ∀ n ≥ 8, Real.egyptianGreedy (9 / 28) n % 4 = 3 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    induction k with
    | zero => simpa using ha8_mod
    | succ k ih =>
      rw [show k + 1 + 8 = (k + 7) + 2 by omega, hsucc (k + 7)]
      exact mod_four_sq_sub_add_one (by simpa [show k + 7 + 1 = k + 8 by omega] using ih)
  have hnot_dvd : ∀ n ≥ 1,
      ¬ (Real.egyptianGreedy (9 / 28) 0 ∣ Real.egyptianGreedy (9 / 28) n - 1) := by
    intro n hn hdvd
    have han_ge2 : 2 ≤ Real.egyptianGreedy (9 / 28) n :=
      Real.two_le_egyptianGreedy (by norm_num) (by norm_num) n
    have hmod_ne1 : Real.egyptianGreedy (9 / 28) n % 4 ≠ 1 := by
      rcases lt_or_ge n 9 with hlt | hge
      · exact hmod_lt9 n hlt
      · have h3 := hmod_ge8 n (by omega)
        omega
    rw [ha0] at hdvd
    obtain ⟨m, hm⟩ := hdvd
    omega
  exact ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, hmod_lt9, ha8_mod, hmod_ge8, hnot_dvd⟩

/-! ### 5. All-Length Unique Best Underapproximations -/

private lemma one_div_mul_prod_le_sub_sum {p q d : ℕ} (hpq : p < q)
    {x : Fin d → ℕ} (hx_pos : ∀ i, 0 < x i)
    (hlt : (∑ i : Fin d, 1 / (x i : ℝ)) < (p : ℝ) / q) :
    1 / ((q : ℝ) * ∏ i : Fin d, (x i : ℝ)) ≤ (p : ℝ) / q - ∑ i : Fin d, 1 / (x i : ℝ) := by
  set P : ℕ := ∏ i : Fin d, x i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ hx_pos i
  have hP_real : (P : ℝ) = ∏ i : Fin d, (x i : ℝ) := by simp [P]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hP_real_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
  have hx_dvd : ∀ i : Fin d, x i ∣ P := fun i ↦ Finset.dvd_prod_of_mem x (Finset.mem_univ i)
  let M : ℤ := (p : ℤ) * P - (q : ℤ) * ∑ i : Fin d, (P / x i : ℕ)
  have hsum_eq : ∑ i : Fin d, 1 / (x i : ℝ) =
      ((∑ i : Fin d, (P / x i : ℕ) : ℕ) : ℝ) / P := by
    rw [eq_div_iff hP_real_pos.ne', Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hx_ne : (x i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hx_pos i).ne'
    have hmul : ((P / x i : ℕ) : ℝ) * (x i : ℝ) = (P : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hx_dvd i)
    rw [one_div, inv_mul_eq_div, div_eq_iff hx_ne]
    exact hmul.symm
  have hdiff_eq : (p : ℝ) / q - ∑ i : Fin d, 1 / (x i : ℝ) = (M : ℝ) / ((q : ℝ) * P) := by
    rw [hsum_eq, div_sub_div _ _ hq_pos.ne' hP_real_pos.ne']
    dsimp only [M]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast]
  have hM_pos : 0 < M := by
    have hdiff_pos : 0 < (M : ℝ) / ((q : ℝ) * P) := by
      rw [← hdiff_eq]
      exact sub_pos.mpr hlt
    have hdenom_pos : 0 < (q : ℝ) * P := mul_pos hq_pos hP_real_pos
    have hM_real_pos : (0 : ℝ) < M := by
      have hmul := mul_pos hdiff_pos hdenom_pos
      rwa [div_mul_cancel₀ _ hdenom_pos.ne'] at hmul
    exact_mod_cast hM_real_pos
  have h1_le_M : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
  rw [← hP_real, hdiff_eq]
  exact div_le_div_of_nonneg_right h1_le_M (mul_pos hq_pos hP_real_pos).le

/-- Given sequences `a, x : Fin (d + 1) → ℕ` with `x` strictly positive and a maximal index
`s < d` satisfying the suffix-product inequality `∏_{i ≥ s} a_i ≤ ∏_{i ≥ s} x_i`, every proper
prefix of the suffix starting at `s` satisfies the strict inequality
`∏_{i = 0}^j a_{s + i} < ∏_{i = 0}^j x_{s + i}` (`j < d - s`). -/
theorem clll1 {d s : ℕ} {a x : Fin (d + 1) → ℕ}
    (hx_pos : ∀ i, 0 < x i) (hs_lt : s < d)
    (hs_prod : ∏ i ∈ Finset.Ici ⟨s, by omega⟩, a i ≤
      ∏ i ∈ Finset.Ici ⟨s, by omega⟩, x i)
    (hmax : ∀ t : Fin (d + 1),
      ∏ i ∈ Finset.Ici t, a i ≤ ∏ i ∈ Finset.Ici t, x i → t.val ≤ s)
    {j : ℕ} (hj_lt : j < d - s) :
    ∏ i : Fin (j + 1), a ⟨s + i.val, by omega⟩ <
      ∏ i : Fin (j + 1), x ⟨s + i.val, by omega⟩ := by
  by_contra! hge
  let t : Fin (d + 1) := ⟨s + j + 1, by omega⟩
  have split_Ici : ∀ f : Fin (d + 1) → ℕ,
      ∏ i ∈ Finset.Ici ⟨s, by omega⟩, f i =
        (∏ i : Fin (j + 1), f ⟨s + i.val, by omega⟩) * ∏ i ∈ Finset.Ici t, f i := fun f ↦ by
    have hdisj : Disjoint (Finset.Ico ⟨s, by omega⟩ t) (Finset.Ici t) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_Ico] at hi1
      rw [Finset.mem_Ici] at hi2
      exact (lt_of_lt_of_le hi1.2 hi2).false
    have hunion : Finset.Ico ⟨s, by omega⟩ t ∪ Finset.Ici t = Finset.Ici ⟨s, by omega⟩ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ici, Fin.le_def, Fin.lt_def, t]
      omega
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_bij
      (fun (i : Fin (d + 1)) (hi : i ∈ Finset.Ico ⟨s, by omega⟩ t) ↦
        (⟨i.val - s, by
          simp only [Finset.mem_Ico, Fin.le_def, Fin.lt_def] at hi
          dsimp only [t] at hi
          omega⟩ : Fin (j + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [Finset.mem_Ico, Fin.le_def] at hi₁ hi₂
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun (k : Fin (j + 1)) _ ↦ by
        refine ⟨⟨s + k.val, by omega⟩, ?_, Fin.ext (by simp)⟩
        rw [Finset.mem_Ico, Fin.le_def, Fin.lt_def]
        exact ⟨by simp, by dsimp only [t]; omega⟩)
      (fun i hi ↦ by
        simp only [Finset.mem_Ico, Fin.le_def] at hi
        congr 1
        exact Fin.ext (by dsimp only; omega))
  have hmul : (∏ i : Fin (j + 1), x ⟨s + i.val, by omega⟩) * ∏ i ∈ Finset.Ici t, a i ≤
      (∏ i : Fin (j + 1), x ⟨s + i.val, by omega⟩) * ∏ i ∈ Finset.Ici t, x i := by
    calc (∏ i : Fin (j + 1), x ⟨s + i.val, by omega⟩) * ∏ i ∈ Finset.Ici t, a i
        ≤ (∏ i : Fin (j + 1), a ⟨s + i.val, by omega⟩) * ∏ i ∈ Finset.Ici t, a i :=
          Nat.mul_le_mul_right _ hge
      _ = ∏ i ∈ Finset.Ici ⟨s, by omega⟩, a i := (split_Ici a).symm
      _ ≤ ∏ i ∈ Finset.Ici ⟨s, by omega⟩, x i := hs_prod
      _ = (∏ i : Fin (j + 1), x ⟨s + i.val, by omega⟩) * ∏ i ∈ Finset.Ici t, x i :=
          split_Ici x
  have hpx_pos : 0 < ∏ i : Fin (j + 1), x ⟨s + i.val, by omega⟩ :=
    Finset.prod_pos fun _ _ ↦ hx_pos _
  have ht_le := hmax t (Nat.le_of_mul_le_mul_left hmul hpx_pos)
  simp only [t] at ht_le
  omega

private lemma prod_Iic_shift_eq_prod_Ici {d s : ℕ} (hs : s ≤ d) (f : Fin (d + 1) → ℕ) :
    ∏ i : Fin (d - s + 1), f ⟨s + i.val, by omega⟩ =
      ∏ i ∈ Finset.Ici ⟨s, by omega⟩, f i := by
  refine Finset.prod_bij (fun i _ ↦ ⟨s + i.val, by omega⟩)
    (fun i _ ↦ Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (Nat.le_add_right s i.val)))
    (fun i₁ _ i₂ _ heq ↦ by
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega))
    (fun t ht ↦ by
      simp only [Finset.mem_Ici, Fin.le_def] at ht
      have ht_lt : t.val < d + 1 := t.isLt
      refine ⟨⟨t.val - s, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext (by dsimp only; omega))
    (fun _ _ ↦ rfl)

private lemma sum_split_at {n s : ℕ} (hs : s ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      (∑ i : Fin s, f ⟨i.val, by omega⟩) + ∑ i : Fin (n - s), f ⟨s + i.val, by omega⟩ := by
  have hle :
      (∑ i : Fin (s + (n - s)), f ⟨i.val, by omega⟩) =
        (∑ i : Fin s, f ⟨i.val, by omega⟩) + ∑ i : Fin (n - s), f ⟨s + i.val, by omega⟩ := by
    rw [Fin.sum_univ_add]
    simp
  rw [← hle]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
    (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- For positive integers `p < q` with `q` odd and `upsilon p q = 2`, the `m`-term greedy Egyptian
sum of `p / q` is the unique best `m`-term underapproximation of `p / q` for every `m : ℕ`. -/
theorem fthm2 {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hq_odd : Odd q) (hu : upsilon p q = 2)
    (m : ℕ) :
    Real.IsUniqueBestEgyptianUnderapprox ((p : ℝ) / q) m := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h0 : 0 < (p : ℝ) / q := div_pos hp_pos hq_pos
  have h1 : (p : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast hpq.le)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m₁
    · exact Real.isUniqueBestEgyptianUnderapprox_zero h0
    rcases m₁ with _ | d₀
    · exact Real.isUniqueBestEgyptianUnderapprox_one h0
    set d : ℕ := d₀ + 1
    change Real.IsUniqueBestEgyptianUnderapprox ((p : ℝ) / q) (d + 1)
    refine Real.isUniqueBestEgyptianUnderapprox_of_monotone h0 h1
      fun x hx_pos hx_mono hle hlt ↦ ?_
    let a : Fin (d + 1) → ℕ := fun i ↦ Real.egyptianGreedy ((p : ℝ) / q) i
    have ha_pos : ∀ i, 0 < a i := fun i ↦ Real.egyptianGreedy_pos _ i
    have hx_sub_ge : 1 / ((q : ℝ) * ∏ i : Fin (d + 1), (x i : ℝ)) ≤
        (p : ℝ) / q - ∑ i : Fin (d + 1), 1 / (x i : ℝ) :=
      one_div_mul_prod_le_sub_sum hpq hx_pos hlt
    have ha_sub_eq : (p : ℝ) / q - ∑ i : Fin (d + 1), 1 / (a i : ℝ) =
        1 / ((q : ℝ) * ∏ i : Fin (d + 1), (a i : ℝ)) := by
      have hr := (pl1 hp hpq.le hq_odd hu).2.2.1 (d + 1) (by omega)
      rw [Real.egyptianGreedyRem_eq_sub_sum, ← Fin.sum_univ_eq_sum_range,
        ← Fin.prod_univ_eq_prod_range] at hr
      exact hr
    have hprod_total : ∏ i : Fin (d + 1), a i ≤ ∏ i : Fin (d + 1), x i := by
      have hdiv_le : 1 / ((q : ℝ) * ∏ i : Fin (d + 1), (x i : ℝ)) ≤
          1 / ((q : ℝ) * ∏ i : Fin (d + 1), (a i : ℝ)) := by
        linarith
      have ha_prod_pos : (0 : ℝ) < ∏ i : Fin (d + 1), (a i : ℝ) :=
        Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (ha_pos i)
      have hx_prod_pos : (0 : ℝ) < ∏ i : Fin (d + 1), (x i : ℝ) :=
        Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hx_pos i)
      have hmul_le := (one_div_le_one_div (mul_pos hq_pos hx_prod_pos)
        (mul_pos hq_pos ha_prod_pos)).mp hdiv_le
      have hle_real : ∏ i : Fin (d + 1), (a i : ℝ) ≤ ∏ i : Fin (d + 1), (x i : ℝ) :=
        le_of_mul_le_mul_left hmul_le hq_pos
      rw [← Nat.cast_prod, ← Nat.cast_prod] at hle_real
      exact Nat.cast_le.mp hle_real
    let S_set : Finset (Fin (d + 1)) :=
      Finset.univ.filter fun t ↦ ∏ i ∈ Finset.Ici t, a i ≤ ∏ i ∈ Finset.Ici t, x i
    have h0_mem : (0 : Fin (d + 1)) ∈ S_set := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hIci0 : Finset.Ici (0 : Fin (d + 1)) = Finset.univ := by
        ext i; simp
      rw [hIci0]
      exact hprod_total
    let s : Fin (d + 1) := S_set.max' ⟨0, h0_mem⟩
    have hs_mem : s ∈ S_set := S_set.max'_mem ⟨0, h0_mem⟩
    have hs_prod : ∏ i ∈ Finset.Ici s, a i ≤ ∏ i ∈ Finset.Ici s, x i :=
      (Finset.mem_filter.mp hs_mem).2
    have hmax : ∀ t : Fin (d + 1),
        ∏ i ∈ Finset.Ici t, a i ≤ ∏ i ∈ Finset.Ici t, x i → t.val ≤ s.val := fun t ht ↦
      Fin.le_def.mp (S_set.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
    by_cases hs_last : s.val = d
    · have hs_eq : s = Fin.last d := Fin.ext hs_last
      have hIci_last : Finset.Ici (Fin.last d) = {Fin.last d} := by
        ext i
        simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.val_last, Fin.ext_iff]
        have hi_lt : i.val < d + 1 := i.isLt
        omega
      have hlast_le : a (Fin.last d) ≤ x (Fin.last d) := by
        rw [hs_eq, hIci_last, Finset.prod_singleton, Finset.prod_singleton] at hs_prod
        exact hs_prod
      have hlast_inv_le : 1 / (x (Fin.last d) : ℝ) ≤ 1 / (a (Fin.last d) : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (ha_pos _)) (Nat.cast_le.mpr hlast_le)
      have ha_split : ∑ i : Fin (d + 1), 1 / (a i : ℝ) =
          (∑ i : Fin d, 1 / (a i.castSucc : ℝ)) + 1 / (a (Fin.last d) : ℝ) :=
        Fin.sum_univ_castSucc _
      have hx_split : ∑ i : Fin (d + 1), 1 / (x i : ℝ) =
          (∑ i : Fin d, 1 / (x i.castSucc : ℝ)) + 1 / (x (Fin.last d) : ℝ) :=
        Fin.sum_univ_castSucc _
      have hle' : ∑ i : Fin (d + 1), 1 / (a i : ℝ) ≤ ∑ i : Fin (d + 1), 1 / (x i : ℝ) := hle
      have hprefix_le : ∑ i : Fin d, 1 / (a i.castSucc : ℝ) ≤
          ∑ i : Fin d, 1 / (x i.castSucc : ℝ) := by
        linarith [ha_split, hx_split, hle', hlast_inv_le]
      have hprefix_lt : (∑ i : Fin d, 1 / (x i.castSucc : ℝ)) < (p : ℝ) / q := by
        have hpos_last : (0 : ℝ) < 1 / (x (Fin.last d) : ℝ) :=
          one_div_pos.mpr (Nat.cast_pos.mpr (hx_pos _))
        linarith [hx_split, hlt, hpos_last]
      have ih_prefix := ih d (Nat.lt_succ_self d)
      have hx_prefix : (fun i : Fin d ↦ x i.castSucc) = fun i ↦ a i.castSucc :=
        ih_prefix.eq_egyptianGreedy_of_monotone (fun i ↦ hx_pos i.castSucc)
          (fun i j hij ↦ hx_mono (Fin.castSucc_le_castSucc_iff.mpr hij)) hprefix_lt hprefix_le
      have hlast_inv_ge : 1 / (a (Fin.last d) : ℝ) ≤ 1 / (x (Fin.last d) : ℝ) := by
        have hsum_eq : ∑ i : Fin d, 1 / (x i.castSucc : ℝ) =
            ∑ i : Fin d, 1 / (a i.castSucc : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [congrFun hx_prefix i]
        linarith [ha_split, hx_split, hle', hsum_eq]
      have hx_last : x (Fin.last d) = a (Fin.last d) := by
        have heq_inv : 1 / (x (Fin.last d) : ℝ) = 1 / (a (Fin.last d) : ℝ) :=
          hlast_inv_le.antisymm hlast_inv_ge
        simp only [one_div] at heq_inv
        exact_mod_cast inv_injective heq_inv
      ext i
      refine Fin.lastCases hx_last (fun j ↦ congrFun hx_prefix j) i
    · exfalso
      have hs_lt : s.val < d := by omega
      let v : ℕ := d - s.val + 1
      let a' : Fin v → ℕ := fun i ↦ a ⟨s.val + i.val, by omega⟩
      let x' : Fin v → ℕ := fun i ↦ x ⟨s.val + i.val, by omega⟩
      have hprod_k : ∀ k : Fin v, ∏ i ∈ Finset.Iic k, a' i ≤ ∏ i ∈ Finset.Iic k, x' i := by
        intro k
        by_cases hk_last : k.val = d - s.val
        · have hIic_eq : Finset.Iic k = Finset.univ := by
            ext i
            simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
            omega
          rw [hIic_eq]
          change ∏ i : Fin (d - s.val + 1), a ⟨s.val + i.val, by omega⟩ ≤
            ∏ i : Fin (d - s.val + 1), x ⟨s.val + i.val, by omega⟩
          rw [prod_Iic_shift_eq_prod_Ici (d := d) (s := s.val) (by omega) a,
            prod_Iic_shift_eq_prod_Ici (d := d) (s := s.val) (by omega) x]
          exact hs_prod
        · have hlt_j := clll1 (d := d) (s := s.val)
            hx_pos hs_lt hs_prod hmax (j := k.val) (by omega)
          have hbij : ∀ f : Fin (d + 1) → ℕ,
              ∏ i ∈ Finset.Iic k, f ⟨s.val + i.val, by omega⟩ =
                ∏ i : Fin (k.val + 1), f ⟨s.val + i.val, by omega⟩ := fun f ↦
            Finset.prod_bij
              (fun i hi ↦ ⟨i.val, Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi))⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
              (fun i _ ↦
                ⟨⟨i.val, by omega⟩, Finset.mem_Iic.mpr (by simp [Fin.le_def]; omega), rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hbij a, hbij x]
          exact hlt_j.le
      have hne_a'x' : x' ≠ a' := by
        intro heq
        have h0_lt := clll1 (d := d) (s := s.val)
          hx_pos hs_lt hs_prod hmax (j := 0) (by omega)
        rw [Fin.prod_univ_one] at h0_lt
        have heq0 := congrFun heq ⟨0, by omega⟩
        dsimp only [a', x'] at heq0
        have heq0' : x ⟨s.val, by omega⟩ = a ⟨s.val, by omega⟩ := by simpa using heq0
        have h0_lt' : a ⟨s.val, by omega⟩ < x ⟨s.val, by omega⟩ := by simpa using h0_lt
        omega
      have htail_lt : ∑ i : Fin v, 1 / (x' i : ℝ) < ∑ i : Fin v, 1 / (a' i : ℝ) :=
        Real.sum_inv_lt_sum_inv_of_prod_le_nat (fun i ↦ ha_pos _) (fun i ↦ hx_pos _)
          (fun i j hij ↦ hx_mono (Fin.mk_le_mk.mpr (Nat.add_le_add_left hij s.val)))
          hne_a'x' hprod_k
      have hsplit_a := sum_split_at (n := d + 1) (s := s.val) (by omega) fun i ↦ 1 / (a i : ℝ)
      have hsplit_x := sum_split_at (n := d + 1) (s := s.val) (by omega) fun i ↦ 1 / (x i : ℝ)
      have htail_eq_a : ∑ i : Fin (d + 1 - s.val), 1 / (a ⟨s.val + i.val, by omega⟩ : ℝ) =
          ∑ i : Fin v, 1 / (a' i : ℝ) :=
        Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
          (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have htail_eq_x : ∑ i : Fin (d + 1 - s.val), 1 / (x ⟨s.val + i.val, by omega⟩ : ℝ) =
          ∑ i : Fin v, 1 / (x' i : ℝ) :=
        Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
          (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have hpref_strict : ∑ i : Fin s.val, 1 / (a ⟨i.val, by omega⟩ : ℝ) <
          ∑ i : Fin s.val, 1 / (x ⟨i.val, by omega⟩ : ℝ) := by
        linarith
      have hpref_under : (∑ i : Fin s.val, 1 / (x ⟨i.val, by omega⟩ : ℝ)) < (p : ℝ) / q := by
        have htail_nonneg : 0 ≤ ∑ i : Fin v, 1 / (x' i : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
      have ih_s := (ih s.val (by omega)).isBest
      have hbest_s := ((Real.isBestEgyptianUnderapprox_iff _ _).mp ih_s).2
        (fun i ↦ x ⟨i.val, by omega⟩) (fun i ↦ hx_pos _) hpref_under
      have heq_a : ∑ i : Fin s.val, 1 / (Real.egyptianGreedy ((p : ℝ) / q) i : ℝ) =
          ∑ i : Fin s.val, 1 / (a ⟨i.val, by omega⟩ : ℝ) := rfl
      linarith

/-- At `θ = 3 / 7`, since `Odd 7` and `upsilon 3 7 = 2`, the greedy denominators begin
`3, 11, 232` and `3 / 7` admits a unique best `m`-term greedy underapproximation for every
`m : ℕ`. -/
theorem example_three_sevenths_unique_best :
    Odd 7 ∧
      upsilon 3 7 = 2 ∧
      Real.egyptianGreedy (3 / 7) 0 = 3 ∧
      Real.egyptianGreedy (3 / 7) 1 = 11 ∧
      Real.egyptianGreedy (3 / 7) 2 = 232 ∧
      ∀ m : ℕ, Real.IsUniqueBestEgyptianUnderapprox (3 / 7) m := by
  have hodd : Odd 7 := by decide
  have hu : upsilon 3 7 = 2 := by rw [upsilon_def]
  have hrec := pl1 (p := 3) (q := 7) (by omega) (by omega) hodd hu
  have ha0 : Real.egyptianGreedy (3 / 7) 0 = 3 := by
    simpa [Nat.cast_ofNat] using hrec.1
  have ha1 : Real.egyptianGreedy (3 / 7) 1 = 11 := by
    have h1 := hrec.2.1
    norm_num [ha0] at h1
    exact h1
  have ha2 : Real.egyptianGreedy (3 / 7) 2 = 232 := by
    have h2 := hrec.2.2.2 2 le_rfl
    norm_num [Finset.prod_range_succ, ha0, ha1] at h2
    exact h2
  refine ⟨hodd, hu, ha0, ha1, ha2, fun m ↦ ?_⟩
  simpa [Nat.cast_ofNat] using fthm2 (p := 3) (q := 7) (by omega) (by omega) hodd hu m

end Papers.arxiv_2306_12564
