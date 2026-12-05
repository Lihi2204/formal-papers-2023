module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narad Rampersad, Jeffrey Shallit,
   "Rudin-Shapiro Sums Via Automata Theory and Logic", arXiv:2302.00405 (v1),
   https://arxiv.org/abs/2302.00405. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2302_00405.ZeroZeroAnalogue

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Extrema, Square-Root Bounds, and Asymptotics for the `00`-Counting Analogue

This module formalizes the second half of Section 11 (*Going further*, `rssums3.tex:1411-1441`,
Theorem 29, parts (c)–(f)) of Narad Rampersad and Jeffrey Shallit, *Rudin-Shapiro Sums Via
Automata Theory and Logic* (`arXiv:2302.00405v1`), under standard Lean axioms:

1. **Extrema of $s'(n)$ on $[4^k, 4^{k + 1})$** (`rssums3.tex:1411-1421`, Theorem 29, part (c)):
   minimum $2^{k + 1} - 1$ ($k \ge 1$, uniquely attained at $(4^{k + 1} - 4)/3$), counterexample
   refuting the printed maximum formula $3 \cdot 4^{k - 1} - 2$ for every $k \ne 3$, and the sharp
   maximum $3 \cdot 2^{k + 1} - 2$ ($k \ge 0$, uniquely attained at $4^{k + 1} - 1$).
2. **Square-root bounds and $\liminf$ for $s'(n)$** (`rssums3.tex:1423-1430`, Theorem 29, parts (d)
   and (e)): $3\sqrt{n}/2 \le s'(n) \le \sqrt{75n/7}$ for all $n \ge 1$ and
   $\liminf_{n \to \infty} s'(n)/\sqrt{n} = \sqrt{3}$ with explicit filter boundedness witnesses.
3. **Bounds and positive-value characterization for $t'(n)$** (`rssums3.tex:1435-1440`, Theorem 29,
   part (f)): counterexamples $t'(2(4^m - 1)/3) = 1$ refuting $t'(n) \le 0$, exact equivalence
   $t'(n) = 1 \iff \exists m, \, 3n = 2(4^m - 1)$, $t'(n) \le 0$ outside that locus, and global
   bounds $-\sqrt{24n/7} \le t'(n) \le 1$ for all $n \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2302_00405.isLeast_rudinShapiroSPrime_four_pow_Ico`,
  `Papers.arxiv_2302_00405.rudinShapiroSPrime_eq_min_four_pow_iff`,
  `Papers.arxiv_2302_00405.isGreatest_rudinShapiroSPrime_four_pow_Ico`,
  `Papers.arxiv_2302_00405.rudinShapiroSPrime_eq_max_four_pow_iff`,
  `Papers.arxiv_2302_00405.rudinShapiroSPrime_max_printed_formula_counterexample`.
- `Papers.arxiv_2302_00405.rudinShapiroSPrime_bounds`,
  `Papers.arxiv_2302_00405.isBoundedUnder_ge_rudinShapiroSPrime_div_sqrt`,
  `Papers.arxiv_2302_00405.isCoboundedUnder_ge_rudinShapiroSPrime_div_sqrt`,
  `Papers.arxiv_2302_00405.liminf_rudinShapiroSPrime_div_sqrt`.
- `Papers.arxiv_2302_00405.rudinShapiroTPrime_pos_counterexample`,
  `Papers.arxiv_2302_00405.rudinShapiroTPrime_eq_one_iff`,
  `Papers.arxiv_2302_00405.rudinShapiroTPrime_le_zero_of_ne`,
  `Papers.arxiv_2302_00405.rudinShapiroTPrime_bounds_repaired`.

## Source correspondence

- `rssums3.tex:1411-1421` (Theorem 29, part (c)): `isLeast_rudinShapiroSPrime_four_pow_Ico`,
  `rudinShapiroSPrime_eq_min_four_pow_iff`, `isGreatest_rudinShapiroSPrime_four_pow_Ico`,
  `rudinShapiroSPrime_eq_max_four_pow_iff`, `rudinShapiroSPrime_max_printed_formula_counterexample`.
- `rssums3.tex:1423-1430` (Theorem 29, parts (d)–(e)): `rudinShapiroSPrime_sq_lower_invariant`,
  `rudinShapiroSPrime_sq_upper_invariant`, `rudinShapiroSPrime_bounds`,
  `isBoundedUnder_ge_rudinShapiroSPrime_div_sqrt`,
  `isCoboundedUnder_ge_rudinShapiroSPrime_div_sqrt`, `liminf_rudinShapiroSPrime_div_sqrt`.
- `rssums3.tex:1435-1440` (Theorem 29, part (f)): `rudinShapiroTPrime_pos_counterexample`,
  `rudinShapiroTPrime_eq_one_iff`, `rudinShapiroTPrime_le_zero_of_ne`,
  `rudinShapiroTPrime_sq_upper_invariant`, `rudinShapiroTPrime_bounds_repaired`.

## Formalization Notes

1. **`rssums3.tex:1416-1421` (`arXiv:2302.00405v1`, Section 11, Theorem 29, part (c) maximum)**:
   The source states that for $k \ge 0$, the maximum of $s'(n)$ on $[4^k, 4^{k + 1})$ is
   $3 \cdot 4^{k - 1} - 2$ (attained uniquely at $n = 4^{k + 1} - 1$). In fact
   $s'(4^{k + 1} - 1) = 3 \cdot 2^{k + 1} - 2$ (e.g. $s'(3) = 4 \ne -5/4$ and $s'(15) = 10 \ne 1$),
   agreeing with $3 \cdot 4^{k - 1} - 2$ only at $k = 3$; see
   `rudinShapiroSPrime_max_printed_formula_counterexample` and
   `isGreatest_rudinShapiroSPrime_four_pow_Ico`.
2. **`rssums3.tex:1435-1436` (`arXiv:2302.00405v1`, Section 11, Theorem 29, part (f) upper bound)**:
   The source states $-\sqrt{24n/7} \le t'(n) \le 0$ for all $n \ge 0$. In fact $t'(n) = 1$
   precisely when $3n = 2(4^m - 1)$ for some $m \in \mathbb{N}$ (e.g. $n = 0, 2, 10$), and
   $t'(n) \le 0$ for all other $n$; see `rudinShapiroTPrime_pos_counterexample`,
   `rudinShapiroTPrime_eq_one_iff`, `rudinShapiroTPrime_le_zero_of_ne`, and
   `rudinShapiroTPrime_bounds_repaired`.
-/

public section

namespace Papers.arxiv_2302_00405

/-! ### Fast Finite Evaluation Helpers for Small Base Cases -/

private def aPrimeFuel : ℕ → ℕ → ℤ
  | _, 0 | 0, _ + 1 => 1
  | fuel + 1, m + 1 =>
    if (m + 1) % 2 = 0 then (-1 : ℤ) ^ ((m + 1) / 2 + 1) * aPrimeFuel fuel ((m + 1) / 2)
    else aPrimeFuel fuel ((m + 1) / 2)

private def aPrimeFast (n : ℕ) : ℤ := aPrimeFuel n n

private def sPrimeFast : ℕ → ℤ | 0 => 1 | n + 1 => sPrimeFast n + aPrimeFast (n + 1)

private def tPrimeFast : ℕ → ℤ
  | 0 => 1 | n + 1 => tPrimeFast n + (-1 : ℤ) ^ (n + 1) * aPrimeFast (n + 1)

private lemma aPrime_eq_fuel (fuel : ℕ) :
    ∀ n ≤ fuel, rudinShapiroPrimeSign n = aPrimeFuel fuel n := by
  induction fuel with
  | zero => intro n hn; obtain rfl : n = 0 := by omega
            simp [aPrimeFuel]
  | succ fuel ih =>
    rintro (_ | m) hn; · simp [aPrimeFuel]
    rw [rudinShapiroPrimeSign_def, aPrimeFuel, ih ((m + 1) / 2) (by omega)]; simp

private lemma aPrime_eq_fast (n : ℕ) : rudinShapiroPrimeSign n = aPrimeFast n :=
  aPrime_eq_fuel n n le_rfl

private lemma sPrime_eq_fast (n : ℕ) : rudinShapiroSPrime n = sPrimeFast n := by
  induction n with
  | zero => simp [sPrimeFast]
  | succ m ih => rw [rudinShapiroSPrime_succ, ih, aPrime_eq_fast]; rfl

private lemma tPrime_eq_fast (n : ℕ) : rudinShapiroTPrime n = tPrimeFast n := by
  induction n with
  | zero => simp [tPrimeFast]
  | succ m ih => rw [rudinShapiroTPrime_succ, ih, aPrime_eq_fast]; rfl

/-! ### Extrema of `s'(n)` on `[4^k, 4^(k + 1))` and Maximum Formula Counterexample -/

private lemma three_mul_four_pow_sub_one_div_three (m : ℕ) :
    3 * ((4 ^ m - 1) / 3) = 4 ^ m - 1 := by
  refine Nat.mul_div_cancel' ?_; induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih; have := Nat.one_le_pow m 4 (by decide); exact ⟨4 * c + 1, by omega⟩

private lemma sPrime_at_ones_base4 (k : ℕ) :
    let p := (4 ^ (k + 1) - 1) / 3
    p ∈ Set.Ico (4 ^ k) (4 ^ (k + 1)) ∧ Odd p ∧
      rudinShapiroPrimeSign p = 1 ∧ rudinShapiroSPrime p = (2 : ℤ) ^ (k + 1) := by
  induction k with
  | zero => exact ⟨⟨by decide, by decide⟩, ⟨0, by decide⟩, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨⟨hplo, hphi⟩, hp_odd, hap, hsp⟩ := ih; set p := (4 ^ (k + 1) - 1) / 3
    have := three_mul_four_pow_sub_one_div_three (k + 1)
    have := three_mul_four_pow_sub_one_div_three (k + 2)
    have := Nat.one_le_pow (k + 1) 4 (by decide); have : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
    rw [show (4 ^ (k + 2) - 1) / 3 = 4 * p + 1 by omega]
    have hp1 : 1 ≤ p := le_trans (Nat.one_le_pow k 4 (by decide)) hplo
    refine ⟨⟨by omega, by omega⟩, ⟨2 * p, by omega⟩, ?_, ?_⟩
    · rw [rudinShapiroPrimeSign_four_mul_add_one hp1, hp_odd.neg_one_pow, hap]; ring
    · rw [rudinShapiroSPrime_four_mul_add_one, hsp, hap]; ring

private lemma sPrime_at_min_arg {k : ℕ} (hk : 1 ≤ k) :
    let m := (4 ^ (k + 1) - 4) / 3
    m ∈ Set.Ico (4 ^ k) (4 ^ (k + 1)) ∧ Even m ∧
      rudinShapiroPrimeSign m = -1 ∧ rudinShapiroSPrime m = (2 : ℤ) ^ (k + 1) - 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨⟨hplo, hphi⟩, hp_odd, hap, hsp⟩ := sPrime_at_ones_base4 j; set p := (4 ^ (j + 1) - 1) / 3
  have := three_mul_four_pow_sub_one_div_three (j + 1)
  have := Nat.one_le_pow (j + 1) 4 (by decide); have : 4 ^ (j + 1 + 1) = 4 * 4 ^ (j + 1) := by ring
  rw [show (4 ^ (j + 1 + 1) - 4) / 3 = 4 * p by omega]
  have hp1 : 1 ≤ p := le_trans (Nat.one_le_pow j 4 (by decide)) hplo
  refine ⟨⟨by omega, by omega⟩, ⟨2 * p, by omega⟩, ?_, ?_⟩
  · rw [rudinShapiroPrimeSign_four_mul hp1, hp_odd.neg_one_pow, hap]; ring
  · rw [rudinShapiroSPrime_four_mul hp1, hsp, hp_odd.neg_one_pow, hap]; ring

private lemma sPrime_min_invariant {k : ℕ} (hk : 1 ≤ k) :
    ∀ n ∈ Set.Ico (4 ^ k) (4 ^ (k + 1)),
      ((2 : ℤ) ^ (k + 1) - 1 ≤ rudinShapiroSPrime n ∧
        (rudinShapiroSPrime n = (2 : ℤ) ^ (k + 1) - 1 ↔ n = (4 ^ (k + 1) - 4) / 3)) ∧
      (rudinShapiroSPrime n = (2 : ℤ) ^ (k + 1) →
        rudinShapiroPrimeSign n = 1 → n = (4 ^ (k + 1) - 1) / 3) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction j with
  | zero =>
    have hfast : ∀ m : Fin 16, 4 ≤ m.val →
        ((3 : ℤ) ≤ sPrimeFast m.val ∧ (sPrimeFast m.val = 3 ↔ m.val = 4)) ∧
        (sPrimeFast m.val = 4 → aPrimeFast m.val = 1 → m.val = 5) := by decide
    intro n ⟨hlo, hhi⟩; norm_num at hlo hhi ⊢
    simpa [sPrime_eq_fast, aPrime_eq_fast] using hfast ⟨n, hhi⟩ hlo
  | succ j ih =>
    intro n ⟨hlo, hhi⟩
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
    have hq_mem : q ∈ Set.Ico (4 ^ (j + 1)) (4 ^ (j + 2)) := by
      refine ⟨?_, ?_⟩ <;> (rw [pow_succ'] at hlo hhi; omega)
    have hq1 : 1 ≤ q := le_trans (Nat.one_le_pow _ 4 (by decide)) hq_mem.1
    obtain ⟨⟨hq_lo, hq_eq⟩, hq_ones⟩ := ih (by omega) q hq_mem
    obtain ⟨_, hqm_even, hqm_sign, hqm_val⟩ := sPrime_at_min_arg (k := j + 1) (by omega)
    obtain ⟨_, hp_odd, hap_prev, hsp_prev⟩ := sPrime_at_ones_base4 (j + 1)
    have hexp2 : j + 1 + 1 = j + 2 := rfl
    rw [hexp2] at hq_lo hq_eq hq_ones hqm_val hp_odd hap_prev hsp_prev
    rw [show j + 1 + 1 + 1 = j + 3 from rfl]
    set mprev := (4 ^ (j + 2) - 4) / 3; set pprev := (4 ^ (j + 2) - 1) / 3
    have hp3 := three_mul_four_pow_sub_one_div_three (j + 2)
    have hp3' := three_mul_four_pow_sub_one_div_three (j + 3)
    have hpow2 : 1 ≤ 4 ^ (j + 2) := Nat.one_le_pow _ 4 (by decide)
    have h4pow : 4 ^ (j + 3) = 4 * 4 ^ (j + 2) := by ring
    have hm_next : (4 ^ (j + 3) - 4) / 3 = 4 * pprev := by omega
    have hp_next : (4 ^ (j + 3) - 1) / 3 = 4 * pprev + 1 := by omega
    have htwopow : (2 : ℤ) ^ (j + 3) = 2 * (2 : ℤ) ^ (j + 2) := by ring
    rcases eq_or_ne q mprev with rfl | hq_ne
    · have hp_even : (-1 : ℤ) ^ mprev = 1 := hqm_even.neg_one_pow
      interval_cases r
      · simp only [Nat.add_zero]; rw [rudinShapiroSPrime_four_mul hq1, hqm_val, hp_even, hqm_sign,
          hm_next]; exact ⟨⟨by omega, by omega⟩, by omega⟩
      · rw [rudinShapiroSPrime_four_mul_add_one, hqm_val, hqm_sign, hm_next]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · rw [rudinShapiroSPrime_four_mul_add_two, hqm_val, hqm_sign, hm_next]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · rw [rudinShapiroSPrime_four_mul_add_three, hqm_val,
          rudinShapiroPrimeSign_four_mul_add_three, hqm_sign, hm_next]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    · have hq_ge : (2 : ℤ) ^ (j + 2) ≤ rudinShapiroSPrime q := by
        have : rudinShapiroSPrime q ≠ (2 : ℤ) ^ (j + 2) - 1 := fun h ↦ hq_ne (hq_eq.mp h); omega
      have ha : -1 ≤ rudinShapiroPrimeSign q ∧ rudinShapiroPrimeSign q ≤ 1 := by
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with h | h <;> omega
      have hp_bnd : -1 ≤ (-1 : ℤ) ^ q ∧ (-1 : ℤ) ^ q ≤ 1 := by
        rcases neg_one_pow_eq_or ℤ q with h | h <;> omega
      interval_cases r
      · simp only [Nat.add_zero]; rw [rudinShapiroSPrime_four_mul hq1, hm_next]
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with haq | haq
        · rcases eq_or_lt_of_le hq_ge with hsq | hsq
          · have hqp := hq_ones hsq.symm haq; subst hqp; rw [← hsq, hp_odd.neg_one_pow, haq]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          · rw [haq]; refine ⟨⟨by omega, ⟨by omega, fun h ↦ ?_⟩⟩, by omega⟩
            rw [show q = pprev by omega] at hsq; omega
        · rw [haq]; refine ⟨⟨by omega, ⟨by omega, fun h ↦ ?_⟩⟩, by omega⟩
          rw [show q = pprev by omega] at haq; omega
      · rw [rudinShapiroSPrime_four_mul_add_one, hm_next, hp_next]
        exact ⟨⟨by omega, by omega⟩, fun hsq ha1 ↦ by have := hq_ones (by omega) (by omega); omega⟩
      · rw [rudinShapiroSPrime_four_mul_add_two, hm_next]; exact ⟨⟨by omega, by omega⟩, by omega⟩
      · rw [rudinShapiroSPrime_four_mul_add_three, hm_next]; exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- For $k \ge 1$, the minimum value of $s'(n)$ over $n \in [4^k, 4^{k + 1})$ is $2^{k + 1} - 1$. -/
theorem isLeast_rudinShapiroSPrime_four_pow_Ico {k : ℕ} (hk : 1 ≤ k) :
    IsLeast (rudinShapiroSPrime '' Set.Ico (4 ^ k) (4 ^ (k + 1))) ((2 : ℤ) ^ (k + 1) - 1) := by
  obtain ⟨hm_mem, _, _, hm_val⟩ := sPrime_at_min_arg hk
  exact ⟨⟨(4 ^ (k + 1) - 4) / 3, hm_mem, hm_val⟩,
    fun _ ⟨n, hn, h⟩ ↦ h ▸ (sPrime_min_invariant hk n hn).1.1⟩

/-- For $k \ge 1$ and $n \in [4^k, 4^{k + 1})$, $s'(n)$ attains its minimum $2^{k + 1} - 1$ if and
only if $n = (4^{k + 1} - 4) / 3$. -/
theorem rudinShapiroSPrime_eq_min_four_pow_iff {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (hn : n ∈ Set.Ico (4 ^ k) (4 ^ (k + 1))) :
    rudinShapiroSPrime n = (2 : ℤ) ^ (k + 1) - 1 ↔ n = (4 ^ (k + 1) - 4) / 3 :=
  (sPrime_min_invariant hk n hn).1.2

private lemma sPrime_max_invariant (k : ℕ) :
    let M : ℤ := 3 * (2 : ℤ) ^ (k + 1) - 2
    (rudinShapiroSPrime (4 ^ (k + 1) - 1) = M ∧ rudinShapiroPrimeSign (4 ^ (k + 1) - 1) = 1) ∧
    (rudinShapiroSPrime (4 ^ (k + 1) - 2) = M - 1 ∧
      Even (4 ^ (k + 1) - 2) ∧ rudinShapiroPrimeSign (4 ^ (k + 1) - 2) = 1) ∧
    ∀ n ∈ Set.Ico (4 ^ k) (4 ^ (k + 1) - 2),
      rudinShapiroSPrime n ≤ M - 2 ∧
        (rudinShapiroSPrime n = M - 2 → rudinShapiroPrimeSign n = 1) := by
  induction k with
  | zero =>
    refine ⟨⟨by rw [sPrime_eq_fast]; decide, by rw [aPrime_eq_fast]; decide⟩,
      ⟨by rw [sPrime_eq_fast]; decide, ⟨1, by decide⟩, by rw [aPrime_eq_fast]; decide⟩, ?_⟩
    intro n ⟨hlo, hhi⟩; norm_num at hlo hhi; obtain rfl : n = 1 := by omega
    exact ⟨by simp, fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨⟨hm1_val, hm1_sgn⟩, ⟨hm2_val, hm2_even, hm2_sgn⟩, hrest⟩ := ih
    set M : ℤ := 3 * (2 : ℤ) ^ (k + 1) - 2
    have hM_next : (3 * (2 : ℤ) ^ (k + 2) - 2 : ℤ) = 2 * M + 2 := by dsimp only [M]; ring
    have hpow1 : 4 ≤ 4 ^ (k + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 4) (show 1 ≤ k + 1 by omega)
    have hpow_succ : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
    refine ⟨?_, ?_, fun n ⟨hlo, hhi⟩ ↦ ?_⟩
    · rw [show 4 ^ (k + 2) - 1 = 4 * (4 ^ (k + 1) - 1) + 3 by omega,
        rudinShapiroSPrime_four_mul_add_three, hm1_val,
        rudinShapiroPrimeSign_four_mul_add_three, hm1_sgn, hM_next]; exact ⟨rfl, rfl⟩
    · rw [show 4 ^ (k + 2) - 2 = 4 * (4 ^ (k + 1) - 1) + 2 by omega,
        rudinShapiroSPrime_four_mul_add_two, hm1_val, hm1_sgn,
        rudinShapiroPrimeSign_four_mul_add_two, hm1_sgn, hM_next]
      exact ⟨by ring, ⟨2 * (4 ^ (k + 1) - 1) + 1, by omega⟩, rfl⟩
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      have hq_lo : 4 ^ k ≤ q := by rw [pow_succ'] at hlo; omega
      have hq1 : 1 ≤ q := le_trans (Nat.one_le_pow k 4 (by decide)) hq_lo
      rw [hM_next]
      rcases eq_or_ne q (4 ^ (k + 1) - 1) with rfl | hq_ne1
      · have hr_lt : r < 2 := by omega
        have hq_odd : (-1 : ℤ) ^ (4 ^ (k + 1) - 1) = -1 := by
          obtain ⟨v, hv⟩ : ∃ v, 4 ^ (k + 1) - 1 = 2 * v + 1 := ⟨(4 ^ (k + 1) - 1) / 2, by omega⟩
          rw [hv, (odd_two_mul_add_one v).neg_one_pow]
        interval_cases r
        · rw [Nat.add_zero, rudinShapiroSPrime_four_mul hq1, hm1_val, hq_odd, hm1_sgn]
          exact ⟨by omega, by omega⟩
        · rw [rudinShapiroSPrime_four_mul_add_one, hm1_val, hm1_sgn,
            rudinShapiroPrimeSign_four_mul_add_one hq1, hq_odd, hm1_sgn]
          exact ⟨by omega, fun _ ↦ by ring⟩
      · rcases eq_or_ne q (4 ^ (k + 1) - 2) with rfl | hq_ne2
        · have hq_ev : (-1 : ℤ) ^ (4 ^ (k + 1) - 2) = 1 := hm2_even.neg_one_pow
          interval_cases r
          · rw [Nat.add_zero, rudinShapiroSPrime_four_mul hq1, hm2_val, hq_ev, hm2_sgn]
            exact ⟨by omega, by omega⟩
          · rw [rudinShapiroSPrime_four_mul_add_one, hm2_val, hm2_sgn]; exact ⟨by omega, by omega⟩
          · rw [rudinShapiroSPrime_four_mul_add_two, hm2_val, hm2_sgn]; exact ⟨by omega, by omega⟩
          · rw [rudinShapiroSPrime_four_mul_add_three, hm2_val,
              rudinShapiroPrimeSign_four_mul_add_three, hm2_sgn]; exact ⟨by omega, fun _ ↦ rfl⟩
        · obtain ⟨hq_le, hq_sgn⟩ := hrest q ⟨hq_lo, by omega⟩
          have ha : -1 ≤ rudinShapiroPrimeSign q ∧ rudinShapiroPrimeSign q ≤ 1 := by
            rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with h | h <;> omega
          have hp : -1 ≤ (-1 : ℤ) ^ q ∧ (-1 : ℤ) ^ q ≤ 1 := by
            rcases neg_one_pow_eq_or ℤ q with h | h <;> omega
          rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
          · have ha1 := hq_sgn hq_eq; interval_cases r
            · rw [Nat.add_zero, rudinShapiroSPrime_four_mul hq1, hq_eq, ha1]
              exact ⟨by omega, by omega⟩
            · rw [rudinShapiroSPrime_four_mul_add_one, hq_eq, ha1]; exact ⟨by omega, by omega⟩
            · rw [rudinShapiroSPrime_four_mul_add_two, hq_eq, ha1]; exact ⟨by omega, by omega⟩
            · rw [rudinShapiroSPrime_four_mul_add_three, hq_eq]; exact ⟨by omega, by omega⟩
          · interval_cases r
            · rw [Nat.add_zero, rudinShapiroSPrime_four_mul hq1]
              exact ⟨by nlinarith, fun h ↦ by exfalso; nlinarith⟩
            · rw [rudinShapiroSPrime_four_mul_add_one]; exact ⟨by omega, by omega⟩
            · rw [rudinShapiroSPrime_four_mul_add_two]; exact ⟨by omega, by omega⟩
            · rw [rudinShapiroSPrime_four_mul_add_three]; exact ⟨by omega, by omega⟩

/-- For every $k \in \mathbb{N}$, the maximum value of $s'(n)$ over $n \in [4^k, 4^{k + 1})$ is
$3 \cdot 2^{k + 1} - 2$. -/
theorem isGreatest_rudinShapiroSPrime_four_pow_Ico (k : ℕ) :
    IsGreatest (rudinShapiroSPrime '' Set.Ico (4 ^ k) (4 ^ (k + 1)))
      (3 * (2 : ℤ) ^ (k + 1) - 2) := by
  obtain ⟨⟨hm1_val, _⟩, ⟨hm2_val, _, _⟩, hrest⟩ := sPrime_max_invariant k
  have hpow : 4 ^ k < 4 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
  refine ⟨⟨4 ^ (k + 1) - 1, ⟨by omega, by omega⟩, hm1_val⟩, ?_⟩; rintro _ ⟨n, ⟨hlo, hhi⟩, rfl⟩
  rcases eq_or_ne n (4 ^ (k + 1) - 1) with rfl | hn1; · rw [hm1_val]
  rcases eq_or_ne n (4 ^ (k + 1) - 2) with rfl | hn2; · rw [hm2_val]; omega
  have := (hrest n ⟨hlo, by omega⟩).1; omega

/-- For every $k \in \mathbb{N}$ and $n \in [4^k, 4^{k + 1})$, $s'(n)$ attains its maximum
$3 \cdot 2^{k + 1} - 2$ if and only if $n = 4^{k + 1} - 1$. -/
theorem rudinShapiroSPrime_eq_max_four_pow_iff (k : ℕ) {n : ℕ}
    (hn : n ∈ Set.Ico (4 ^ k) (4 ^ (k + 1))) :
    rudinShapiroSPrime n = 3 * (2 : ℤ) ^ (k + 1) - 2 ↔ n = 4 ^ (k + 1) - 1 := by
  obtain ⟨⟨hm1_val, _⟩, ⟨hm2_val, _, _⟩, hrest⟩ := sPrime_max_invariant k
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ hm1_val⟩; rcases hn with ⟨hlo, hhi⟩; by_contra hne
  rcases eq_or_ne n (4 ^ (k + 1) - 2) with rfl | hn2; · omega
  have := (hrest n ⟨hlo, by omega⟩).1; omega

/-- Counterexample showing that $3 \cdot 4^{k - 1} - 2$ differs from the block maximum
$s'(4^{k + 1} - 1) = 3 \cdot 2^{k + 1} - 2$ for every $k \ne 3$ (e.g. $k = 0$ gives $-5/4$ vs.
$s'(3) = 4$, and $k = 1$ gives $1$ vs. $s'(15) = 10$). -/
theorem rudinShapiroSPrime_max_printed_formula_counterexample :
    (rudinShapiroSPrime 3 : ℚ) = 4 ∧ 3 * (4 : ℚ) ^ ((0 : ℤ) - 1) - 2 = -5 / 4 ∧
      (rudinShapiroSPrime 15 : ℚ) = 10 ∧ 3 * (4 : ℚ) ^ ((1 : ℤ) - 1) - 2 = 1 ∧
      ∀ k : ℕ, k ≠ 3 →
        ((rudinShapiroSPrime (4 ^ (k + 1) - 1) : ℚ) ≠ 3 * (4 : ℚ) ^ ((k : ℤ) - 1) - 2) := by
  have hs3 : rudinShapiroSPrime 3 = 4 := by rw [sPrime_eq_fast]; decide
  have hs15 : rudinShapiroSPrime 15 = 10 := by rw [sPrime_eq_fast]; decide
  refine ⟨by exact_mod_cast hs3, by norm_num, by exact_mod_cast hs15, by norm_num, fun k hk ↦ ?_⟩
  rw [(sPrime_max_invariant k).1.1]; rcases lt_or_ge k 4 with hk4 | hk4
  · interval_cases k <;> first | exact absurd rfl hk | norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk4
    rw [show ((m + 4 : ℕ) : ℤ) - 1 = ((m + 3 : ℕ) : ℤ) by omega, zpow_natCast]; push_cast
    rw [show (4 : ℚ) ^ (m + 3) = (2 : ℚ) ^ (2 * m + 6) by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (m + 3) = 2 * m + 6 by omega]]
    linarith [pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (show m + 4 + 1 < 2 * m + 6 by omega)]

/-! ### Quadratic Invariants, Square-Root Bounds, and `liminf` for `s'(n)` -/

private lemma sPrime_lower_quad_coupled (n : ℕ) :
    3 * (n : ℤ) + 4 ≤ (rudinShapiroSPrime n + 1) ^ 2 ∧
      (rudinShapiroPrimeSign n = 1 → 3 * (n : ℤ) + 1 ≤ rudinShapiroSPrime n ^ 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · have hfast : ∀ m : Fin 4, 3 * (m.val : ℤ) + 4 ≤ (sPrimeFast m.val + 1) ^ 2 ∧
          (aPrimeFast m.val = 1 → 3 * (m.val : ℤ) + 1 ≤ sPrimeFast m.val ^ 2) := by decide
      simpa [sPrime_eq_fast, aPrime_eq_fast] using hfast ⟨n, hn4⟩
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      have hq1 : 1 ≤ q := by omega
      have hsq_ge : 2 ≤ rudinShapiroSPrime q := two_le_rudinShapiroSPrime_of_pos hq1
      obtain ⟨ih1, ih2⟩ := ih q (by omega)
      interval_cases r <;> push_cast
      · rw [Nat.add_zero, rudinShapiroSPrime_four_mul hq1, rudinShapiroPrimeSign_four_mul hq1]
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with haq | haq <;>
          rcases neg_one_pow_eq_or ℤ q with hp | hp
        · have h2 := ih2 haq; rw [haq, hp]; exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩
        · have h2 := ih2 haq; rw [haq, hp]; exact ⟨by nlinarith, by omega⟩
        · rw [haq, hp]; exact ⟨by nlinarith, by omega⟩
        · rw [haq, hp]; exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩
      · rw [rudinShapiroSPrime_four_mul_add_one]
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with haq | haq
        · have := ih2 haq; rw [haq]; exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩
        · rw [haq]; exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩
      · rw [rudinShapiroSPrime_four_mul_add_two, rudinShapiroPrimeSign_four_mul_add_two]
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with haq | haq
        · have := ih2 haq; rw [haq]; exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩
        · rw [haq]; exact ⟨by nlinarith, by omega⟩
      · rw [rudinShapiroSPrime_four_mul_add_three, rudinShapiroPrimeSign_four_mul_add_three]
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with haq | haq
        · have := ih2 haq; rw [haq]; exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩
        · rw [haq]; exact ⟨by nlinarith, by omega⟩

/-- Exact lower quadratic invariant $3n + 4 \le (s'(n) + 1)^2$ valid for all $n \in \mathbb{N}$. -/
theorem rudinShapiroSPrime_sq_lower_invariant (n : ℕ) :
    3 * (n : ℤ) + 4 ≤ (rudinShapiroSPrime n + 1) ^ 2 := (sPrime_lower_quad_coupled n).1

private lemma sPrime_upper_quad_coupled {n : ℕ} (hn : 5 ≤ n) :
    7 * (rudinShapiroSPrime n + 3) ^ 2 ≤ 75 * (n : ℤ) + 100 ∧
      (rudinShapiroPrimeSign n = -1 → 7 * (rudinShapiroSPrime n + 4) ^ 2 ≤ 75 * (n : ℤ) + 25) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 20 with hn20 | hn20
    · have hfast : ∀ m : Fin 20, 5 ≤ m.val →
          7 * (sPrimeFast m.val + 3) ^ 2 ≤ 75 * (m.val : ℤ) + 100 ∧
          (aPrimeFast m.val = -1 → 7 * (sPrimeFast m.val + 4) ^ 2 ≤ 75 * (m.val : ℤ) + 25) := by
        decide
      simpa [sPrime_eq_fast, aPrime_eq_fast] using hfast ⟨n, hn20⟩ hn
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      have hq1 : 1 ≤ q := by omega
      have hsq3 : 3 ≤ rudinShapiroSPrime q := by
        nlinarith [rudinShapiroSPrime_sq_lower_invariant q, one_le_rudinShapiroSPrime q]
      obtain ⟨ih1, ih2⟩ := ih q (by omega) (by omega)
      interval_cases r <;> push_cast
      · rw [Nat.add_zero, rudinShapiroSPrime_four_mul hq1, rudinShapiroPrimeSign_four_mul hq1]
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with haq | haq <;>
          rcases neg_one_pow_eq_or ℤ q with hp | hp
        · rw [haq, hp]; exact ⟨by nlinarith, by omega⟩
        · rw [haq, hp]; exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩
        · have := ih2 haq; rw [haq, hp]; exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩
        · have := ih2 haq; rw [haq, hp]; exact ⟨by nlinarith, by omega⟩
      · rw [rudinShapiroSPrime_four_mul_add_one]
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with haq | haq
        · rw [haq]; exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩
        · have := ih2 haq; rw [haq]; exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩
      · rw [rudinShapiroSPrime_four_mul_add_two, rudinShapiroPrimeSign_four_mul_add_two]
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with haq | haq
        · rw [haq]; exact ⟨by nlinarith, by omega⟩
        · have := ih2 haq; rw [haq]; exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩
      · rw [rudinShapiroSPrime_four_mul_add_three, rudinShapiroPrimeSign_four_mul_add_three]
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with haq | haq
        · rw [haq]; exact ⟨by nlinarith, by omega⟩
        · have := ih2 haq; rw [haq]; exact ⟨by nlinarith, fun _ ↦ by nlinarith⟩

/-- Exact upper quadratic invariant $7 (s'(n) + 3)^2 \le 75n + 100$ valid for all $n \ge 4$. -/
theorem rudinShapiroSPrime_sq_upper_invariant {n : ℕ} (hn : 4 ≤ n) :
    7 * (rudinShapiroSPrime n + 3) ^ 2 ≤ 75 * (n : ℤ) + 100 := by
  rcases eq_or_lt_of_le hn with rfl | hn5; · rw [sPrime_eq_fast]; decide
  exact (sPrime_upper_quad_coupled (by omega)).1

/-- Sharp two-sided square-root bounds $3\sqrt{n}/2 \le s'(n) \le \sqrt{75n/7}$ for all
$n \ge 1$. -/
theorem rudinShapiroSPrime_bounds {n : ℕ} (hn : 1 ≤ n) :
    3 * Real.sqrt (n : ℝ) / 2 ≤ (rudinShapiroSPrime n : ℝ) ∧
      (rudinShapiroSPrime n : ℝ) ≤ Real.sqrt (75 * (n : ℝ) / 7) := by
  refine ⟨?_, ?_⟩
  · have hlo_r : 3 * (n : ℝ) + 4 ≤ ((rudinShapiroSPrime n : ℝ) + 1) ^ 2 := by
      exact_mod_cast rudinShapiroSPrime_sq_lower_invariant n
    have hpos_s : (0 : ℝ) ≤ (rudinShapiroSPrime n : ℝ) + 1 := by
      have := one_le_rudinShapiroSPrime n; exact_mod_cast (by omega : (0 : ℤ) ≤ _ + 1)
    have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hpos_lhs : 0 ≤ 3 * Real.sqrt (n : ℝ) / 2 + 1 := by positivity
    have hcmp : (3 * Real.sqrt (n : ℝ) / 2 + 1) ^ 2 ≤ ((rudinShapiroSPrime n : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 2)]
    nlinarith [sq_nonneg ((rudinShapiroSPrime n : ℝ) + 1 - (3 * Real.sqrt (n : ℝ) / 2 + 1))]
  · have h75 : 7 * rudinShapiroSPrime n ^ 2 ≤ 75 * (n : ℤ) := by
      rcases lt_or_ge n 4 with hn4 | hn4
      · have hfast : ∀ m : Fin 4, 1 ≤ m.val → 7 * sPrimeFast m.val ^ 2 ≤ 75 * (m.val : ℤ) := by
          decide
        rw [sPrime_eq_fast]; exact hfast ⟨n, hn4⟩ hn
      · nlinarith [rudinShapiroSPrime_sq_upper_invariant hn4, one_le_rudinShapiroSPrime n]
    have h75_r : 7 * (rudinShapiroSPrime n : ℝ) ^ 2 ≤ 75 * (n : ℝ) := by exact_mod_cast h75
    exact Real.le_sqrt_of_sq_le (by linarith)

/-- Explicit eventual lower-boundedness witness for $s'(n) / \sqrt{n}$ along `Filter.atTop`. -/
theorem isBoundedUnder_ge_rudinShapiroSPrime_div_sqrt :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (rudinShapiroSPrime n : ℝ) / Real.sqrt (n : ℝ)) :=
  Filter.isBoundedUnder_of ⟨0, fun n ↦ div_nonneg
    (by have := one_le_rudinShapiroSPrime n; exact_mod_cast (by omega : (0 : ℤ) ≤ _))
    (Real.sqrt_nonneg _)⟩

/-- Explicit coboundedness witness for $s'(n) / \sqrt{n}$ under `(· ≥ ·)` along `Filter.atTop`. -/
theorem isCoboundedUnder_ge_rudinShapiroSPrime_div_sqrt :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (rudinShapiroSPrime n : ℝ) / Real.sqrt (n : ℝ)) := by
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (rudinShapiroSPrime n : ℝ) / Real.sqrt (n : ℝ)) := by
    rw [Filter.IsBoundedUnder, Filter.IsBounded]; refine ⟨Real.sqrt (75 / 7), ?_⟩
    rw [Filter.eventually_map, Filter.eventually_atTop]; refine ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
    calc (rudinShapiroSPrime n : ℝ)
        ≤ Real.sqrt (75 * (n : ℝ) / 7) := (rudinShapiroSPrime_bounds hn).2
      _ = Real.sqrt (75 / 7 * (n : ℝ)) := by ring_nf
      _ = Real.sqrt (75 / 7) * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) (n : ℝ)
  exact hbdd_le.isCobounded_flip

/-- Exact asymptotic limit inferior $\liminf_{n \to \infty} s'(n) / \sqrt{n} = \sqrt{3}$. -/
theorem liminf_rudinShapiroSPrime_div_sqrt :
    Filter.liminf (fun n : ℕ ↦ (rudinShapiroSPrime n : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop =
      Real.sqrt 3 := by
  apply le_antisymm
  · refine Filter.liminf_le_of_frequently_le ?_ isBoundedUnder_ge_rudinShapiroSPrime_div_sqrt
    rw [Filter.frequently_atTop]; intro N; set k := N + 1; have hk : 1 ≤ k := by omega
    obtain ⟨⟨hm_lo, _⟩, _, _, hm_val⟩ := sPrime_at_min_arg hk; set m := (4 ^ (k + 1) - 4) / 3
    have hk_pow : k ≤ 4 ^ k :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by decide) k)
    refine ⟨m, by omega, ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast le_trans (Nat.one_le_pow k 4 (by decide)) hm_lo
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos), ← Real.sqrt_mul (by norm_num) (m : ℝ)]
    apply Real.le_sqrt_of_sq_le
    have h4k : (4 : ℤ) ^ (k + 1) = ((2 : ℤ) ^ (k + 1)) ^ 2 := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (k + 1), pow_mul]
    have h2k : (4 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ 2 ≤ 2 ^ (k + 1))
    have hsq_z : rudinShapiroSPrime m ^ 2 ≤ 3 * (m : ℤ) := by
      have hp3 := three_mul_four_pow_sub_one_div_three k
      have hpow1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      have h3m_z : 3 * (m : ℤ) + 4 = (4 : ℤ) ^ (k + 1) := by
        exact_mod_cast (by omega : 3 * m + 4 = 4 ^ (k + 1))
      rw [hm_val]; nlinarith
    exact_mod_cast hsq_z
  · by_contra! hlt
    set L := Filter.liminf
      (fun n : ℕ ↦ (rudinShapiroSPrime n : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop
    set a := (L + Real.sqrt 3) / 2 with ha_def
    have ha : a < Real.sqrt 3 := by linarith
    have hLa : L < a := by linarith
    have ha_le : a ≤ L := by
      refine Filter.le_liminf_of_le isCoboundedUnder_ge_rudinShapiroSPrime_div_sqrt ?_
      rw [Filter.eventually_atTop]; set δ := Real.sqrt 3 - a; have hδ : 0 < δ := sub_pos.mpr ha
      obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (1 / δ ^ 2)); refine ⟨N, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := by
        have : 1 < N := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hN
        omega
      have hn_r : 1 / δ ^ 2 < (n : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (by exact_mod_cast hn))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hinv_lt : 1 / Real.sqrt (n : ℝ) < δ := by
        rw [div_lt_iff₀ hsqrt_pos]
        nlinarith [sq_nonneg (δ * Real.sqrt (n : ℝ) - 1), (div_lt_iff₀ (pow_pos hδ 2)).mp hn_r,
          Real.sq_sqrt (le_of_lt hn_pos), mul_nonneg (le_of_lt hδ) (le_of_lt hsqrt_pos)]
      have hlo_r : 3 * (n : ℝ) ≤ ((rudinShapiroSPrime n : ℝ) + 1) ^ 2 := by
        have : 3 * (n : ℝ) + 4 ≤ ((rudinShapiroSPrime n : ℝ) + 1) ^ 2 := by
          exact_mod_cast rudinShapiroSPrime_sq_lower_invariant n
        linarith
      have hs_pos : (0 : ℝ) ≤ (rudinShapiroSPrime n : ℝ) + 1 := by
        have := one_le_rudinShapiroSPrime n; exact_mod_cast (by omega : (0 : ℤ) ≤ _ + 1)
      have hsqrt3n : Real.sqrt 3 * Real.sqrt (n : ℝ) ≤ (rudinShapiroSPrime n : ℝ) + 1 := by
        rw [← Real.sqrt_mul (by norm_num) (n : ℝ)]; exact Real.sqrt_le_iff.mpr ⟨hs_pos, hlo_r⟩
      have hdiv : Real.sqrt 3 - 1 / Real.sqrt (n : ℝ) ≤
          (rudinShapiroSPrime n : ℝ) / Real.sqrt (n : ℝ) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hsqrt_pos]; exact hsqrt3n
      linarith
    linarith

/-! ### Bounds and Positive-Value Characterization for `t'(n)` -/

private lemma tPrime_at_twos_base4 (m : ℕ) :
    let x := 2 * (4 ^ m - 1) / 3
    3 * x = 2 * (4 ^ m - 1) ∧ Even x ∧
      rudinShapiroPrimeSign x = 1 ∧ rudinShapiroTPrime x = 1 := by
  induction m with
  | zero => exact ⟨rfl, ⟨0, rfl⟩, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨hx3, _, hax, htx⟩ := ih; set x := 2 * (4 ^ m - 1) / 3
    have hpow : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
    rw [show 2 * (4 ^ (m + 1) - 1) / 3 = 4 * x + 2 by omega]
    refine ⟨by omega, ⟨2 * x + 1, by omega⟩, ?_, ?_⟩
    · rw [rudinShapiroPrimeSign_four_mul_add_two, hax]
    · rw [rudinShapiroTPrime_four_mul_add_two, htx, hax]; ring

/-- Counterexample showing that $t'(n)$ is strictly positive infinitely often ($t'(0) = 1$,
$t'(2) = 1$, and $t'(2(4^m - 1)/3) = 1$ for all $m \in \mathbb{N}$), refuting $t'(n) \le 0$. -/
theorem rudinShapiroTPrime_pos_counterexample :
    rudinShapiroTPrime 0 = 1 ∧ rudinShapiroTPrime 2 = 1 ∧
      ∀ m : ℕ, rudinShapiroTPrime (2 * (4 ^ m - 1) / 3) = 1 :=
  ⟨by simp, by simpa using (tPrime_at_twos_base4 1).2.2.2, fun m ↦ (tPrime_at_twos_base4 m).2.2.2⟩

/-- Exact characterization of all natural numbers $n$ where $t'(n) = 1$: this holds if and only if
$3n = 2(4^m - 1)$ for some $m \in \mathbb{N}$ (i.e. $(n)_4 \in 2^*$). -/
theorem rudinShapiroTPrime_eq_one_iff (n : ℕ) :
    rudinShapiroTPrime n = 1 ↔ ∃ m : ℕ, 3 * n = 2 * (4 ^ m - 1) := by
  refine ⟨?_, fun ⟨m, hm⟩ ↦ by
    rw [show n = 2 * (4 ^ m - 1) / 3 by omega]; exact (tPrime_at_twos_base4 m).2.2.2⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ht1; rcases eq_or_ne n 0 with rfl | hn; · exact ⟨0, by simp⟩
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
    have hle := rudinShapiroTPrime_le_one q
    have ha : -1 ≤ rudinShapiroPrimeSign q ∧ rudinShapiroPrimeSign q ≤ 1 := by
      rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with h | h <;> omega
    interval_cases r
    · have hq1 : 1 ≤ q := by omega
      rw [Nat.add_zero, rudinShapiroTPrime_four_mul hq1] at ht1
      have hp_bnd : -1 ≤ (-1 : ℤ) ^ q * rudinShapiroPrimeSign q ∧
          (-1 : ℤ) ^ q * rudinShapiroPrimeSign q ≤ 1 := by
        rcases neg_one_pow_eq_or ℤ q with h | h <;> rw [h] <;> omega
      obtain ⟨m, hm⟩ := ih q (by omega) (by omega)
      obtain ⟨_, hq_even, haq, _⟩ := tPrime_at_twos_base4 m
      have hp_neg : (-1 : ℤ) ^ q * rudinShapiroPrimeSign q = -1 := by omega
      rw [show q = 2 * (4 ^ m - 1) / 3 by omega, hq_even.neg_one_pow, haq] at hp_neg
      norm_num at hp_neg
    · rw [rudinShapiroTPrime_four_mul_add_one] at ht1; omega
    · rw [rudinShapiroTPrime_four_mul_add_two] at ht1
      obtain ⟨m, hm⟩ := ih q (by omega) (by omega)
      have := Nat.one_le_pow m 4 (by decide); have : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
      exact ⟨m + 1, by omega⟩
    · rw [rudinShapiroTPrime_four_mul_add_three] at ht1; omega

/-- Outside the exceptional sequence $3n = 2(4^m - 1)$, every value of $t'(n)$ satisfies
$t'(n) \le 0$. -/
theorem rudinShapiroTPrime_le_zero_of_ne (n : ℕ) (h : ∀ m : ℕ, 3 * n ≠ 2 * (4 ^ m - 1)) :
    (rudinShapiroTPrime n : ℝ) ≤ 0 := by
  have hle1 := rudinShapiroTPrime_le_one n
  have hne1 : rudinShapiroTPrime n ≠ 1 := fun ht1 ↦
    let ⟨m, hm⟩ := (rudinShapiroTPrime_eq_one_iff n).mp ht1; h m hm
  exact_mod_cast (by omega : rudinShapiroTPrime n ≤ 0)

private lemma tPrime_quad_coupled (n : ℕ) :
    (n ≠ 0 → n ≠ 1 → n ≠ 5 → n ≠ 21 →
        7 * (3 - rudinShapiroTPrime n) ^ 2 ≤ 24 * (n : ℤ) + 16) ∧
      (1 ≤ n → (-1 : ℤ) ^ n * rudinShapiroPrimeSign n = 1 →
        7 * (3 - rudinShapiroTPrime n) ^ 2 ≤ 24 * (n : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 88 with hn88 | hn88
    · have hfast : ∀ m : Fin 88,
          (m.val ≠ 0 → m.val ≠ 1 → m.val ≠ 5 → m.val ≠ 21 →
            7 * (3 - tPrimeFast m.val) ^ 2 ≤ 24 * (m.val : ℤ) + 16) ∧
          (1 ≤ m.val → (-1 : ℤ) ^ m.val * aPrimeFast m.val = 1 →
            7 * (3 - tPrimeFast m.val) ^ 2 ≤ 24 * (m.val : ℤ)) := by decide
      simpa [tPrime_eq_fast, aPrime_eq_fast] using hfast ⟨n, hn88⟩
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      have hq1 : 1 ≤ q := by omega
      obtain ⟨ih1_raw, ih2⟩ := ih q (by omega)
      have ih1 := ih1_raw (by omega) (by omega) (by omega) (by omega)
      have hT_ge : 2 ≤ 3 - rudinShapiroTPrime q := by linarith [rudinShapiroTPrime_le_one q]
      have hpa_cases : (-1 : ℤ) ^ q * rudinShapiroPrimeSign q = 1 ∨
          (-1 : ℤ) ^ q * rudinShapiroPrimeSign q = -1 := by
        rcases neg_one_pow_eq_or ℤ q with hp | hp <;>
          rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with ha | ha <;> (rw [hp, ha]; norm_num)
      interval_cases r <;> push_cast
      · rw [Nat.add_zero, rudinShapiroTPrime_four_mul hq1, show (-1 : ℤ) ^ (4 * q) = 1 by
          rw [show 4 * q = 2 * (2 * q) by omega, (even_two_mul _).neg_one_pow], one_mul,
          rudinShapiroPrimeSign_four_mul hq1]
        rcases hpa_cases with hpa | hpa
        · have := ih2 hq1 hpa; rw [hpa]; exact ⟨fun _ _ _ _ ↦ by nlinarith, fun _ _ ↦ by nlinarith⟩
        · rw [hpa]; exact ⟨fun _ _ _ _ ↦ by nlinarith, fun _ h ↦ by omega⟩
      · rw [rudinShapiroTPrime_four_mul_add_one, show (-1 : ℤ) ^ (4 * q + 1) = -1 by
          rw [show 4 * q + 1 = 2 * (2 * q) + 1 by omega, (odd_two_mul_add_one _).neg_one_pow],
          rudinShapiroPrimeSign_four_mul_add_one hq1,
          show -1 * (-((-1 : ℤ) ^ q) * rudinShapiroPrimeSign q) =
            (-1 : ℤ) ^ q * rudinShapiroPrimeSign q by ring]
        rcases hpa_cases with hpa | hpa
        · have := ih2 hq1 hpa; exact ⟨fun _ _ _ _ ↦ by nlinarith, fun _ _ ↦ by nlinarith⟩
        · exact ⟨fun _ _ _ _ ↦ by nlinarith, fun _ h ↦ by omega⟩
      · rw [rudinShapiroTPrime_four_mul_add_two, show (-1 : ℤ) ^ (4 * q + 2) = 1 by
          rw [show 4 * q + 2 = 2 * (2 * q + 1) by omega, (even_two_mul _).neg_one_pow], one_mul,
          rudinShapiroPrimeSign_four_mul_add_two]
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with haq | haq
        · rw [haq]; exact ⟨fun _ _ _ _ ↦ by nlinarith, fun _ _ ↦ by nlinarith⟩
        · rw [haq]; exact ⟨fun _ _ _ _ ↦ by nlinarith, fun _ h ↦ by omega⟩
      · rw [rudinShapiroTPrime_four_mul_add_three]
        exact ⟨fun _ _ _ _ ↦ by nlinarith, fun _ _ ↦ by nlinarith⟩

/-- Exact quadratic invariant $7 (3 - t'(n))^2 \le 24n + 16$ valid for all $n \ge 22$. -/
theorem rudinShapiroTPrime_sq_upper_invariant {n : ℕ} (hn : 22 ≤ n) :
    7 * (3 - rudinShapiroTPrime n) ^ 2 ≤ 24 * (n : ℤ) + 16 :=
  (tPrime_quad_coupled n).1 (by omega) (by omega) (by omega) (by omega)

/-- Sharp global two-sided bounds $-\sqrt{24n/7} \le t'(n) \le 1$ valid for every
$n \in \mathbb{N}$. -/
theorem rudinShapiroTPrime_bounds_repaired (n : ℕ) :
    -Real.sqrt (24 * (n : ℝ) / 7) ≤ (rudinShapiroTPrime n : ℝ) ∧
      (rudinShapiroTPrime n : ℝ) ≤ 1 := by
  have hle1 := rudinShapiroTPrime_le_one n
  refine ⟨?_, by exact_mod_cast hle1⟩
  rcases eq_or_ne (rudinShapiroTPrime n) 1 with ht1 | ht_ne1
  · rw [ht1, Int.cast_one]; linarith [Real.sqrt_nonneg (24 * (n : ℝ) / 7)]
  · have ht_nonpos : rudinShapiroTPrime n ≤ 0 := by omega
    have hsq24 : 7 * rudinShapiroTPrime n ^ 2 ≤ 24 * (n : ℤ) := by
      rcases lt_or_ge n 22 with hn22 | hn22
      · have hfast : ∀ m : Fin 22, tPrimeFast m.val ≠ 1 →
            7 * tPrimeFast m.val ^ 2 ≤ 24 * (m.val : ℤ) := by decide
        rw [tPrime_eq_fast] at ht_ne1 ⊢; exact hfast ⟨n, hn22⟩ ht_ne1
      · nlinarith [rudinShapiroTPrime_sq_upper_invariant hn22]
    have hsq24_r : 7 * (-(rudinShapiroTPrime n : ℝ)) ^ 2 ≤ 24 * (n : ℝ) := by
      rw [neg_sq]; exact_mod_cast hsq24
    linarith [Real.le_sqrt_of_sq_le (show (-(rudinShapiroTPrime n : ℝ)) ^ 2 ≤ 24 * (n : ℝ) / 7 by
      linarith)]

end Papers.arxiv_2302_00405
