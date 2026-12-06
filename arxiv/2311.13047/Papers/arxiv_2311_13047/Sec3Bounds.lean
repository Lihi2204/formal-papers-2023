module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Nth
public import Papers.arxiv_2311_13047.Defs

import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Papers.arxiv_2311_13047.BinetError
import Papers.arxiv_2311_13047.HeightsAndAnalytic
import Papers.arxiv_2311_13047.SmallNApprox
import Papers.arxiv_2311_13047.UpperBoundN

/-!
# Section 3 Prime-Factor Lower Bounds and Theorem 1.1 for $P(L_n^{(k)}) \ge 8$

This module formalizes Section 3 (`\eqref{eq3.6}`–`\eqref{eq3.16}`) of Batte and Luca
(`arXiv:2311.13047v1`) and establishes Theorem `\label{1.1}` whenever $P(L_n^{(k)}) \ge 8$
(so $L_n^{(k)}$ has $s \ge 2$ primes up to $p_s = P(L_n^{(k)})$), combining Matveev's linear
forms in logarithms bound (`MatveevLaurent`), Lemma `\label{lem3.1}` (`UpperBoundN`), the
small-$n$ approximation `\eqref{eq3.14}` (`SmallNApprox`), and Rosser–Schoenfeld prime bounds
(`HeightsAndAnalytic`).

## Main declarations

- `Papers.arxiv_2311_13047.section3_1_le`: lower bound $(1/46)\log n < p_s$ for $k \le s$.
- `Papers.arxiv_2311_13047.eq3_6`: upper bound `\eqref{eq3.6}` ($\log n < 46 s \log k$) for
  $s < k$.
- `Papers.arxiv_2311_13047.section3_2_large_n`: Section 3.2 bounds (`\eqref{eq3.7}`,
  `\eqref{eq3.8}`, and $(1/86)\log n < p_s$) when $n \ge 2^{k/2}$.
- `Papers.arxiv_2311_13047.section3_3_small_n`: Section 3.3 bounds (`\eqref{eq3.16}` and
  $(1/26)\log\log n < p_s$) when $n < 2^{k/2}$.
- `Papers.arxiv_2311_13047.theorem1_1_of_two_le_s`: unified lower bound
  $(1/86)\log\log n < p_s$ for all $s \ge 2$.
- `Papers.arxiv_2311_13047.theorem1_1_of_eight_le_lpf`: Theorem `\label{1.1}` whenever
  $P(L_n^{(k)}) \ge 8$.

## Source correspondence

- Section 3.1 (`main.tex:370–386`): `section3_1_le`, `eq3_6`.
- Section 3.2 (`main.tex:387–411`), `\eqref{eq3.7}`, `\eqref{eq3.8}`: `section3_2_large_n`.
- Section 3.3 (`main.tex:412–520`), `\eqref{eq3.14}`–`\eqref{eq3.16}`: `section3_3_small_n`.
- Main Theorem `\label{1.1}` (`main.tex:58–64`) for $P(L_n^{(k)}) \ge 8$:
  `theorem1_1_of_two_le_s`, `theorem1_1_of_eight_le_lpf`.

## Formalization notes

- At `main.tex:407`, the paper rewrites $3 \log(2155 s^2)$ as $6 \log s + \log(2155)$ (omitting
  the factor of $3$ on $\log 2155$), and even the unshortened `lemma3_1_of_two_le` estimate does
  not clear $86 s \log s$ at $s = 2$. Proving $\log n < 86 s \log s$ directly at $s = 2$ from
  `add_one_lt_matveev_bound_of_prime_prod` with $k \le 2971$, and for $s \ge 3$ from
  `lemma3_1_of_two_le`, yields `\eqref{eq3.7}`, `\eqref{eq3.8}`, and $(1/86)\log n < p_s$ for all
  $s \ge 2$.
-/

public section

open Finset IntermediateField

namespace Papers.arxiv_2311_13047

/-! ### 1. Numerical Logarithmic and Exponential Helpers -/

private lemma three_mul_log_thirteen_lt_eight : 3 * Real.log 13 < 8 := by
  rw [show 3 * Real.log 13 = Real.log ((13 : ℝ) ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num,
    Real.log_lt_iff_lt_exp (by positivity)]
  have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he8 : (2.7 : ℝ) ^ 8 ≤ Real.exp 8 := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he1 8
  linarith [show (13 : ℝ) ^ (3 : ℕ) < (2.7 : ℝ) ^ 8 by norm_num]

private lemma twenty_le_exp_three : (20 : ℝ) ≤ Real.exp 3 := by
  have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  exact (by norm_num : (20 : ℝ) ≤ (2.718 : ℝ) ^ 3).trans
    (pow_le_pow_left₀ (by norm_num) he1 3)

private lemma twenty_pow_le_exp_three_mul (m : ℕ) : (20 : ℝ) ^ m ≤ Real.exp (3 * (m : ℝ)) := by
  rw [show 3 * (m : ℝ) = (m : ℝ) * 3 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) twenty_le_exp_three m

private lemma log_three_le_bound : Real.log 3 ≤ 111 / 100 := by
  have h98 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  have hsplit : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow,
      show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_two_lt_d9]

private lemma log_sixty_le_bound : Real.log 60 ≤ 4.2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he1 4
  have he02 : (1.2 : ℝ) ≤ Real.exp 0.2 := by linarith [Real.add_one_le_exp (0.2 : ℝ)]
  have hexp42 : (2.7 : ℝ) ^ 4 * 1.2 ≤ Real.exp 4.2 := by
    rw [show (4.2 : ℝ) = 4 + 0.2 by norm_num, Real.exp_add]
    exact mul_le_mul he4 he02 (by norm_num) (Real.exp_pos 4).le
  linarith [show (60 : ℝ) ≤ (2.7 : ℝ) ^ 4 * 1.2 by norm_num]

private lemma log_le_div_exp_one {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos 1))
  rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

private lemma log_n_lt_46_mul_of_le {n s : ℕ} {u : ℝ} (hs : 2 ≤ s) (hu : 2 ≤ u)
    (hs_le : (s : ℝ) ≤ u)
    (hlogn : Real.log (n : ℝ) <
      35 * (s : ℝ) * Real.log s + 3 * (s : ℝ) * Real.log u + 3 * Real.log (13 * u)) :
    Real.log (n : ℝ) < 46 * (s : ℝ) * Real.log u := by
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by positivity
  have hu_pos : (0 : ℝ) < u := by positivity
  have hlogs_le : Real.log s ≤ Real.log u := Real.log_le_log hs_pos hs_le
  have hlog2_le : Real.log 2 ≤ Real.log u := Real.log_le_log two_pos hu
  have hlogu_gt : (0.693 : ℝ) < Real.log u := by linarith [Real.log_two_gt_d9]
  have h13u : 3 * Real.log (13 * u) < 8 + 3 * Real.log u := by
    rw [Real.log_mul (by norm_num) hu_pos.ne', mul_add]
    linarith [three_mul_log_thirteen_lt_eight]
  have h8_lt : (8 : ℝ) < 6 * (s : ℝ) * Real.log u := by nlinarith
  have h3_le : 3 * Real.log u ≤ 1.5 * (s : ℝ) * Real.log u := by nlinarith
  have h35_le : 35 * (s : ℝ) * Real.log s ≤ 35 * (s : ℝ) * Real.log u := by
    gcongr
  have hslogu_pos : 0 < (s : ℝ) * Real.log u := by positivity
  linarith

/-! ### 2. Section 3.1: `k ≤ s` and Equation `\eqref{eq3.6}` -/

/-- Section 3.1 (`main.tex:370–379`): when $k \ge 2$, $n \ge k + 1$, $2 \le s$, $k \le s$, and
$L_n^{(k)} = \prod_{i=1}^s p_i^{\beta_i}$, we have $(1/46)\log n < p_s$. -/
theorem section3_1_le {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hs : 2 ≤ s) (hks : k ≤ s)
    (β : Fin s → ℕ) (hfact : genLucasNat k n = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) :
    (1 / 46 : ℝ) * Real.log n < (Nat.nth Nat.Prime (s - 1) : ℝ) := by
  have hlem := lemma3_1_of_two_le hk hn hs β hfact
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hksR : (k : ℝ) ≤ s := by exact_mod_cast hks
  have hlogk_le : Real.log k ≤ Real.log s := Real.log_le_log hk_pos hksR
  have h12_le : 12 * (s : ℝ) + k ≤ 13 * (s : ℝ) := by linarith
  have hlog13 : Real.log (12 * (s : ℝ) + k) ≤ Real.log (13 * (s : ℝ)) :=
    Real.log_le_log (by positivity) h12_le
  have hlogn_lt : Real.log (n : ℝ) <
      35 * (s : ℝ) * Real.log s + 3 * (s : ℝ) * Real.log s + 3 * Real.log (13 * (s : ℝ)) := by
    have hmul : 3 * (s : ℝ) * Real.log k ≤ 3 * (s : ℝ) * Real.log s := by gcongr
    linarith
  have h46 := log_n_lt_46_mul_of_le hs hs_real le_rfl hlogn_lt
  have hros := mul_log_lt_nth_prime_sub_one (by omega : 1 ≤ s)
  linarith

/-- Equation `\eqref{eq3.6}` (`main.tex:380–385`): when $k \ge 2$, $n \ge k + 1$, $2 \le s < k$,
and $L_n^{(k)} = \prod_{i=1}^s p_i^{\beta_i}$, we have $\log n < 46 s \log k$. -/
theorem eq3_6 {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hs : 2 ≤ s) (hsk : s < k)
    (β : Fin s → ℕ) (hfact : genLucasNat k n = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) :
    Real.log n < 46 * (s : ℝ) * Real.log k := by
  have hlem := lemma3_1_of_two_le hk hn hs β hfact
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs_pos : (0 : ℝ) < s := by positivity
  have hskR : (s : ℝ) ≤ k := by exact_mod_cast hsk.le
  have h12_le : 12 * (s : ℝ) + k ≤ 13 * (k : ℝ) := by linarith
  have hlog13 : Real.log (12 * (s : ℝ) + k) ≤ Real.log (13 * (k : ℝ)) :=
    Real.log_le_log (by positivity) h12_le
  have hlogn_lt : Real.log (n : ℝ) <
      35 * (s : ℝ) * Real.log s + 3 * (s : ℝ) * Real.log k + 3 * Real.log (13 * (k : ℝ)) := by
    linarith
  exact log_n_lt_46_mul_of_le hs hk_real hskR hlogn_lt

/-! ### 3. Section 3.2: The Large-$n$ Case $n \ge 2^{k/2}$ -/

private lemma section3_2_k_bound {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hs : 2 ≤ s)
    (hsk : s < k) (hn_ge : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (n : ℝ)) (β : Fin s → ℕ)
    (hfact : genLucasNat k n = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) :
    (k : ℝ) < 2143 * (s : ℝ) * Real.log s := by
  have hk3 : 3 ≤ k := by omega
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by positivity
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogn_ge : ((k : ℝ) / 2) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos two_pos _) hn_ge
    rwa [Real.log_rpow two_pos] at h
  have heq36 := eq3_6 hk hn hs hsk β hfact
  have h92 : (k : ℝ) * Real.log 2 < 92 * (s : ℝ) * Real.log k := by linarith
  have h133 : (k : ℝ) / Real.log k ^ (1 : ℕ) < 133 * (s : ℝ) := by
    rw [pow_one, div_lt_iff₀ hlogk_pos]
    have hl2 : (92 : ℝ) < 133 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hslk_nn : 0 ≤ (s : ℝ) * Real.log k := by positivity
    have hmul : 92 * ((s : ℝ) * Real.log k) ≤ 133 * Real.log 2 * ((s : ℝ) * Real.log k) :=
      mul_le_mul_of_nonneg_right hl2.le hslk_nn
    have hlt : (k : ℝ) * Real.log 2 < 133 * (s : ℝ) * Real.log k * Real.log 2 := by
      linarith
    exact lt_of_mul_lt_mul_right hlt (Real.log_pos one_lt_two).le
  have hT_gt : (4 * ((1 : ℕ) : ℝ) ^ 2) ^ (1 : ℕ) < 133 * (s : ℝ) := by
    norm_num; nlinarith
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hguz := lt_two_pow_mul_mul_log_pow_of_div_log_pow_lt (by decide : 1 ≤ 1)
    hT_gt hk_gt1 h133
  rw [pow_one, pow_one] at hguz
  have hlog_split : Real.log (133 * (s : ℝ)) = Real.log 133 + Real.log s :=
    Real.log_mul (by norm_num) hs_pos.ne'
  have hlog133 : Real.log 133 ≤ 7 * Real.log 2 + 5 / 128 := by
    rw [show (133 : ℝ) = (2 : ℝ) ^ (7 : ℕ) * (133 / 128) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 133 / 128)]
  have hlog133_nn : 0 ≤ Real.log 133 := Real.log_nonneg (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_s : Real.log 2 ≤ Real.log s := Real.log_le_log two_pos hs_real
  have hcoef : 266 * (Real.log 133 + Real.log 2) < 2143 * Real.log 2 := by
    have hl2 : 266 * (8 * Real.log 2 + 5 / 128) < 2143 * Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    linarith
  have h266_lt : 266 * (Real.log 133 + Real.log s) < 2143 * Real.log s := by
    have h1 : Real.log 133 * Real.log 2 ≤ Real.log 133 * Real.log s :=
      mul_le_mul_of_nonneg_left hlog2_le_s hlog133_nn
    have hmul : 266 * (Real.log 133 + Real.log s) * Real.log 2 <
        2143 * Real.log s * Real.log 2 := by nlinarith
    exact lt_of_mul_lt_mul_right hmul hlog2_pos.le
  calc (k : ℝ) < 2 * (133 * (s : ℝ)) * Real.log (133 * (s : ℝ)) := hguz
    _ = (s : ℝ) * (266 * (Real.log 133 + Real.log s)) := by rw [hlog_split]; ring
    _ < (s : ℝ) * (2143 * Real.log s) := mul_lt_mul_of_pos_left h266_lt hs_pos
    _ = 2143 * (s : ℝ) * Real.log s := by ring

private lemma section3_2_logk_lt {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hk_ub : (k : ℝ) < 2143 * (s : ℝ) * Real.log s) :
    Real.log k < 14 * Real.log s := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by positivity
  have hlogs_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log s := Real.log_le_log two_pos hs_real
  have h1 := Real.log_lt_log hk_pos hk_ub
  rw [Real.log_mul (by positivity) hlogs_pos.ne', Real.log_mul (by norm_num) hs_pos.ne'] at h1
  have h2143 : Real.log 2143 ≤ 11 * Real.log 2 + 95 / 2048 := by
    rw [show (2143 : ℝ) = (2 : ℝ) ^ (11 : ℕ) * (2143 / 2048) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2143 / 2048)]
  have hlogs2 : Real.log (Real.log s) ≤ Real.log s - 1 := Real.log_le_sub_one_of_pos hlogs_pos
  linarith

private lemma section3_2_s_eq_two_logn_lt {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (hk_ub : (k : ℝ) < 2143 * (2 : ℝ) * Real.log 2) (β : Fin 2 → ℕ)
    (hfact : genLucasNat k n = ∏ i : Fin 2, Nat.nth Nat.Prime i.1 ^ β i) :
    Real.log n < 86 * (2 : ℝ) * Real.log 2 := by
  have hmat := add_one_lt_matveev_bound_of_prime_prod hk hn (by decide : 2 ≤ 2) β hfact
  rw [show 2 - 1 = 1 by rfl, Nat.nth_prime_one_eq_three] at hmat
  have hk_lt_nat : k < 2972 := by
    have hkR : (k : ℝ) < 2972 := by linarith [Real.log_two_lt_d9]
    exact_mod_cast hkR
  have hk_le_2971 : (k : ℝ) ≤ 2971 := by exact_mod_cast (by omega : k ≤ 2971)
  have h2rpow : (2 : ℝ) ^ (4.5 : ℝ) ≤ 23 := by
    have h1 : (2 : ℝ) ^ (4.5 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (0.5 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_add two_pos]; norm_num
    have h2 : (2 : ℝ) ^ (0.5 : ℝ) ≤ (142 / 100 : ℝ) := by
      have hsq : ((2 : ℝ) ^ (0.5 : ℝ)) ^ 2 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
      nlinarith [Real.rpow_nonneg zero_le_two (0.5 : ℝ)]
    rw [h1]; norm_num at h2 ⊢; linarith
  have hlog3_sq : Real.log 3 ^ 2 ≤ 2 := by
    have h0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    nlinarith [log_three_le_bound]
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogk_lt_n1 : Real.log k < Real.log ((n : ℝ) + 1) :=
    Real.log_lt_log hk_pos (by exact_mod_cast (by omega : k < n + 1))
  have hlogn1_pos : 0 < Real.log ((n : ℝ) + 1) := hlogk_pos.trans hlogk_lt_n1
  have hn1_gt1 : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 < n + 1)
  let T : ℝ := 2.2e10 * 30 ^ 2 * 23 * (2971 : ℝ) ^ 5 * 2
  have hT_pos : 0 < T := by positivity
  have hdiv_lt : ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1) ^ 3 < T := by
    rw [div_lt_iff₀ (pow_pos hlogn1_pos 3)]
    have hpow5 : (k : ℝ) ^ (2 + 3) ≤ (2971 : ℝ) ^ 5 := by
      rw [show (2 + 3 : ℕ) = 5 by rfl]
      exact pow_le_pow_left₀ hk_pos.le hk_le_2971 5
    have hlog3_n1 : Real.log k ^ 2 * Real.log ((n : ℝ) + 1) < Real.log ((n : ℝ) + 1) ^ 3 := by
      have hsq : Real.log k ^ 2 < Real.log ((n : ℝ) + 1) ^ 2 :=
        pow_lt_pow_left₀ hlogk_lt_n1 hlogk_pos.le (by decide : 2 ≠ 0)
      nlinarith
    have hpre_le : 2.2e10 * 30 ^ 2 * (2 : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + 2) * Real.log 3 ^ 2 ≤
        T := by
      dsimp [T]
      have h1 : (k : ℝ) ^ (3 + 2) ≤ (2971 : ℝ) ^ 5 := by simpa [add_comm] using hpow5
      gcongr
    have hprod_pos : 0 < 2.2e10 * 30 ^ 2 * (2 : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + 2) *
        Real.log 3 ^ 2 := by positivity
    calc (n : ℝ) + 1
        < (2.2e10 * 30 ^ 2 * (2 : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + 2) * Real.log 3 ^ 2) *
            (Real.log k ^ 2 * Real.log ((n : ℝ) + 1)) := by convert hmat using 1; norm_num; ring
      _ < (2.2e10 * 30 ^ 2 * (2 : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (3 + 2) * Real.log 3 ^ 2) *
            Real.log ((n : ℝ) + 1) ^ 3 := mul_lt_mul_of_pos_left hlog3_n1 hprod_pos
      _ ≤ T * Real.log ((n : ℝ) + 1) ^ 3 :=
          mul_le_mul_of_nonneg_right hpre_le (pow_nonneg hlogn1_pos.le 3)
  have hT_gt : (4 * (3 : ℝ) ^ 2) ^ (3 : ℕ) < T := by dsimp [T]; norm_num
  have hguz := lt_two_pow_mul_mul_log_pow_of_div_log_pow_lt (by decide : 1 ≤ 3)
    hT_gt hn1_gt1 hdiv_lt
  have hT_lt_exp : T < Real.exp 75 := by
    have h1 : T < (20 : ℝ) ^ 25 := by dsimp [T]; norm_num
    have h2 := twenty_pow_le_exp_three_mul 25
    norm_num at h2
    linarith
  have hlogT_lt : Real.log T < 75 := (Real.log_lt_iff_lt_exp hT_pos).mpr hT_lt_exp
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by dsimp [T]; norm_num)
  have h8_lt_exp : (2 : ℝ) ^ 3 * Real.log T ^ 3 < Real.exp 18 := by
    have h1 : (2 : ℝ) ^ 3 * Real.log T ^ 3 < 8 * (75 : ℝ) ^ 3 := by
      rw [show (2 : ℝ) ^ 3 = 8 by norm_num]
      gcongr
    have h2 : (8 * (75 : ℝ) ^ 3 : ℝ) < (20 : ℝ) ^ 6 := by norm_num
    have h3 := twenty_pow_le_exp_three_mul 6
    norm_num at h3
    linarith
  have hn_lt_exp : (n : ℝ) < Real.exp 93 := by
    calc (n : ℝ) < (n : ℝ) + 1 := by linarith
      _ < (2 : ℝ) ^ 3 * T * Real.log T ^ 3 := hguz
      _ = T * ((2 : ℝ) ^ 3 * Real.log T ^ 3) := by ring
      _ < Real.exp 75 * Real.exp 18 :=
          mul_lt_mul'' hT_lt_exp h8_lt_exp hT_pos.le (by positivity)
      _ = Real.exp 93 := by rw [← Real.exp_add]; norm_num
  have hlogn_lt : Real.log n < 93 :=
    (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr (by omega))).mpr hn_lt_exp
  linarith [Real.log_two_gt_d9]

/-- Section 3.2 (`main.tex:387–411`): when $k \ge 2$, $n \ge k + 1$, $2 \le s < k$,
$n \ge 2^{k/2}$, and $L_n^{(k)} = \prod_{i=1}^s p_i^{\beta_i}$, we have `\eqref{eq3.7}`
($k < 2143 s \log s$), `\eqref{eq3.8}` ($\log k < 14 \log s$), and $(1/86)\log n < p_s$. -/
theorem section3_2_large_n {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hs : 2 ≤ s) (hsk : s < k)
    (hn_ge : (2 : ℝ) ^ ((k : ℝ) / 2) ≤ (n : ℝ)) (β : Fin s → ℕ)
    (hfact : genLucasNat k n = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) :
    (k : ℝ) < 2143 * (s : ℝ) * Real.log s ∧
      Real.log k < 14 * Real.log s ∧
      (1 / 86 : ℝ) * Real.log n < (Nat.nth Nat.Prime (s - 1) : ℝ) := by
  have hk_ub := section3_2_k_bound hk hn hs hsk hn_ge β hfact
  have hlogk_lt := section3_2_logk_lt hk hs hk_ub
  refine ⟨hk_ub, hlogk_lt, ?_⟩
  have hlogn_lt : Real.log n < 86 * (s : ℝ) * Real.log s := by
    rcases eq_or_lt_of_le hs with rfl | hs3
    · exact section3_2_s_eq_two_logn_lt hk hn hk_ub β hfact
    · have hlem := lemma3_1_of_two_le hk hn hs β hfact
      rcases eq_or_lt_of_le (by omega : 3 ≤ s) with rfl | hs4
      · push_cast at hk_ub hlogk_lt hlem ⊢
        have hk_lt : (k : ℝ) < 7140 := by
          have := hk_ub.trans_le (mul_le_mul_of_nonneg_left log_three_le_bound (by norm_num))
          linarith only [this]
        have h36 : 3 * Real.log (12 * (3 : ℝ) + k) < 27 * Real.log 3 := by
          have h1 : 12 * (3 : ℝ) + k < (3 : ℝ) ^ (9 : ℕ) := by norm_num; linarith only [hk_lt]
          have h2 : Real.log (12 * (3 : ℝ) + k) < 9 * Real.log 3 := by
            rw [show 9 * Real.log 3 = Real.log ((3 : ℝ) ^ (9 : ℕ)) by rw [Real.log_pow]; norm_num]
            exact Real.log_lt_log (by positivity) h1
          linarith only [h2]
        linarith only [hlem, hlogk_lt, h36]
      · have hs_real : (4 : ℝ) ≤ s := by exact_mod_cast hs4
        have hs_pos : (0 : ℝ) < s := by positivity
        have hlogs_pos : 0 < Real.log s := Real.log_pos (by linarith)
        have hk_lt_sq : (k : ℝ) < 2143 * (s : ℝ) ^ 2 := by
          have hl : Real.log s ≤ (s : ℝ) := by linarith [Real.log_le_sub_one_of_pos hs_pos]
          nlinarith
        have h12s_le : 12 * (s : ℝ) ≤ 12 * (s : ℝ) ^ 2 := by nlinarith
        have hpow_nat : 2155 * s ^ 2 < s ^ (3 * s) := by
          have h10 : 10 ≤ 3 * s - 2 := by omega
          have h410 : 2155 < 4 ^ 10 := by decide
          have hs10 : 4 ^ 10 ≤ s ^ (3 * s - 2) :=
            (Nat.pow_le_pow_left hs4 10).trans (Nat.pow_le_pow_right (by omega) h10)
          calc 2155 * s ^ 2 < s ^ (3 * s - 2) * s ^ 2 :=
                Nat.mul_lt_mul_of_pos_right (h410.trans_le hs10) (by nlinarith)
            _ = s ^ (3 * s) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have h12_lt : 12 * (s : ℝ) + k < (s : ℝ) ^ (3 * s) := by
          have hpowR : 2155 * (s : ℝ) ^ 2 < (s : ℝ) ^ (3 * s) := by exact_mod_cast hpow_nat
          linarith
        have hlog12 : 3 * Real.log (12 * (s : ℝ) + k) < 9 * (s : ℝ) * Real.log s := by
          have h1 : Real.log (12 * (s : ℝ) + k) < Real.log ((s : ℝ) ^ (3 * s)) :=
            Real.log_lt_log (by positivity) h12_lt
          rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
          linarith
        have h3s : 3 * (s : ℝ) * Real.log k < 42 * (s : ℝ) * Real.log s := by nlinarith
        linarith
  have hros := mul_log_lt_nth_prime_sub_one (by omega : 1 ≤ s)
  linarith

/-! ### 4. Section 3.3: The Small-$n$ Case $n < 2^{k/2}$ -/

private lemma prod_sub_three_mul_two_pow_eq {k n s : ℕ} (hs : 2 ≤ s) (hn : 2 ≤ n)
    (β : Fin s → ℕ) (hfact : genLucasNat k n = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) :
    PaperLib.Real.mulLinearFormSubOne
        (fun i : Fin s ↦
          if i.1 = 0 then (β i : ℤ) - n + 2
          else if i.1 = 1 then (β i : ℤ) - 1 else (β i : ℤ))
        (fun i : Fin s ↦ (Nat.nth Nat.Prime i.1 : ℝ)) =
      ((genLucasNat k n : ℝ) - 3 * (2 : ℝ) ^ (n - 2)) / (3 * (2 : ℝ) ^ (n - 2)) := by
  let b : Fin s → ℤ := fun i ↦
    if i.1 = 0 then (β i : ℤ) - n + 2
    else if i.1 = 1 then (β i : ℤ) - 1 else (β i : ℤ)
  let w : Fin s → ℝ := fun i ↦
    if i.1 = 0 then ((2 : ℝ) ^ (n - 2))⁻¹
    else if i.1 = 1 then (3 : ℝ)⁻¹ else 1
  have hterm : ∀ i : Fin s,
      (Nat.nth Nat.Prime i.1 : ℝ) ^ b i = (Nat.nth Nat.Prime i.1 : ℝ) ^ β i * w i := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hpi : Nat.nth Nat.Prime i.1 = 2 := by rw [hi0, Nat.nth_prime_zero_eq_two]
      have hbi : b i = (β i : ℤ) + -((n - 2 : ℕ) : ℤ) := by
        dsimp [b]; rw [ite_eq_left hi0]; omega
      rw [hpi, hbi, Nat.cast_ofNat, zpow_add₀ two_ne_zero, zpow_natCast, zpow_neg, zpow_natCast]
      simp [w, hi0]
    · by_cases hi1 : i.1 = 1
      · have hpi : Nat.nth Nat.Prime i.1 = 3 := by rw [hi1, Nat.nth_prime_one_eq_three]
        have hbi : b i = (β i : ℤ) + (-1) := by
          dsimp [b]; rw [ite_eq_right hi0, ite_eq_left hi1]; ring
        rw [hpi, hbi, Nat.cast_ofNat, zpow_add₀ (by norm_num), zpow_natCast, zpow_neg_one]
        simp [w, hi1]
      · have hbi : b i = (β i : ℤ) := by dsimp [b]; rw [ite_eq_right hi0, ite_eq_right hi1]
        rw [hbi, zpow_natCast]
        simp [w, hi0, hi1]
  have hw_prod : ∏ i : Fin s, w i = (3 * (2 : ℝ) ^ (n - 2))⁻¹ := by
    let i0 : Fin s := ⟨0, by omega⟩
    let i1 : Fin s := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by
      have h' := congrArg Fin.val h
      dsimp [i0, i1] at h'
      omega
    have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i0),
      ← Finset.mul_prod_erase (Finset.univ.erase i0) w hi1_mem]
    have hrest : ∏ i ∈ (Finset.univ.erase i0).erase i1, w i = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      obtain ⟨hne1, hmem0⟩ := Finset.mem_erase.mp hi
      obtain ⟨hne0, _⟩ := Finset.mem_erase.mp hmem0
      have h0 : i.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      have h1 : i.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
      simp [w, h0, h1]
    have hw0 : w i0 = ((2 : ℝ) ^ (n - 2))⁻¹ := by simp [w, i0]
    have hw1 : w i1 = (3 : ℝ)⁻¹ := by simp [w, i1]
    rw [hrest, mul_one, hw0, hw1, mul_inv, mul_comm]
  rw [PaperLib.Real.mulLinearFormSubOne_def, Finset.prod_congr rfl (fun i _ ↦ hterm i),
    Finset.prod_mul_distrib, hw_prod]
  have hprod_eq : ∏ i : Fin s, (Nat.nth Nat.Prime i.1 : ℝ) ^ β i = (genLucasNat k n : ℝ) := by
    rw [hfact, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_pow]
  have hden_ne : (3 * (2 : ℝ) ^ (n - 2)) ≠ 0 := by positivity
  rw [hprod_eq]
  field_simp [hden_ne]

private lemma section3_3_matveev_bound {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hs : 2 ≤ s)
    (hsk : s < k) (hn_lt : (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2)) (β : Fin s → ℕ)
    (hfact : genLucasNat k n = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) :
    ((k : ℝ) / 2) * Real.log 2 <
      10 ^ 5 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * Real.log n *
        Real.log (Nat.nth Nat.Prime (s - 1)) ^ s := by
  have hn_sq : n ^ 2 < 2 ^ k := by
    have h1 : (n : ℝ) ^ 2 < ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 :=
      pow_lt_pow_left₀ hn_lt (Nat.cast_nonneg _) (by decide : 2 ≠ 0)
    have h2 : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul two_pos.le,
        show ((k : ℝ) / 2) * ((2 : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [h2] at h1
    exact_mod_cast h1
  have happrox := small_n_three_mul_two_pow_approx hk hn hn_sq
  let K := (⊥ : IntermediateField ℚ ℝ)
  let γ : Fin s → K := fun i ↦ (Nat.nth Nat.Prime i.1 : K)
  let b : Fin s → ℤ := fun i ↦
    if i.1 = 0 then (β i : ℤ) - n + 2
    else if i.1 = 1 then (β i : ℤ) - 1 else (β i : ℤ)
  have hγ_coe : ∀ i : Fin s, (γ i : ℝ) = (Nat.nth Nat.Prime i.1 : ℝ) := fun i ↦ by simp [γ]
  have hγ_pos : ∀ i : Fin s, 0 < (γ i : ℝ) := fun i ↦ by
    rw [hγ_coe]
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1).pos
  have hprod_eq : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) =
      ((genLucasNat k n : ℝ) - 3 * (2 : ℝ) ^ (n - 2)) / (3 * (2 : ℝ) ^ (n - 2)) := by
    simpa [hγ_coe] using prod_sub_three_mul_two_pow_eq hs (by omega : 2 ≤ n) β hfact
  have hΛ : PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ)) ≠ 0 := by
    rw [hprod_eq]
    have hlt : (genLucasNat k n : ℝ) < 3 * (2 : ℝ) ^ (n - 2) := by
      exact_mod_cast genLucasNat_lt_three_mul_two_pow hk hn
    exact div_ne_zero (sub_ne_zero.mpr hlt.ne) (by positivity)
  have hub : |PaperLib.Real.mulLinearFormSubOne b (fun i ↦ (γ i : ℝ))| ≤
      36 * (2 : ℝ) ^ (-((k : ℝ) / 2)) := by
    rw [hprod_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * (2 : ℝ) ^ (n - 2)),
      div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (2 : ℝ) ^ (n - 2))]
    have hpow : (2 : ℝ) ^ (-((k : ℝ) / 2)) = 1 / (2 : ℝ) ^ ((k : ℝ) / 2) := by
      rw [Real.rpow_neg two_pos.le, one_div]
    rw [hpow]
    linarith [show 36 * (1 / (2 : ℝ) ^ ((k : ℝ) / 2)) * (3 * (2 : ℝ) ^ (n - 2)) =
      3 * (2 : ℝ) ^ (n - 2) * (36 / (2 : ℝ) ^ ((k : ℝ) / 2)) by ring]
  have hβ_lt : ∀ i : Fin s, β i < n + 1 := fun i ↦ by
    refine prime_pow_exponent_lt hk (by omega)
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1) ?_
    rw [hfact]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hB : ∀ i : Fin s, |(b i : ℝ)| ≤ (n : ℝ) + 1 := fun i ↦ by
    have hi_le : (β i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (hβ_lt i)
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    by_cases hi0 : i.1 = 0
    · have hbi : (b i : ℝ) = (β i : ℝ) - n + 2 := by
        dsimp [b]; rw [ite_eq_left hi0]; push_cast; ring
      rw [hbi, abs_le]; constructor <;> linarith
    · by_cases hi1 : i.1 = 1
      · have hbi : (b i : ℝ) = (β i : ℝ) - 1 := by
          dsimp [b]; rw [ite_eq_right hi0, ite_eq_left hi1]; push_cast; ring
        rw [hbi, abs_le]; constructor <;> linarith
      · have hbi : (b i : ℝ) = (β i : ℝ) := by
          dsimp [b]; rw [ite_eq_right hi0, ite_eq_right hi1]; push_cast; rfl
        rw [hbi, abs_of_nonneg (Nat.cast_nonneg _)]; linarith
  set ps : ℕ := Nat.nth Nat.Prime (s - 1)
  have hps_ge2 : 2 ≤ ps := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).two_le
  have hfin : Module.finrank ℚ K = 1 := IntermediateField.finrank_bot
  have hA : ∀ i : Fin s,
      max ((Module.finrank ℚ K : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ Real.log ps := fun i ↦ by
    rw [hfin, Nat.cast_one, one_mul, hγ_coe]
    set pi : ℕ := Nat.nth Nat.Prime i.1
    have hpi_le_ps : pi ≤ ps :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : i.1 ≤ s - 1)
    have hpi_ge2 : 2 ≤ pi := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1).two_le
    have hlog_le : Real.log pi ≤ Real.log ps :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpi_le_ps)
    have hlog_pos : 0 < Real.log pi :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < pi))
    have hlogps_gt : 0.69 < Real.log ps := by
      have := Real.log_le_log two_pos (by exact_mod_cast hps_ge2 : (2 : ℝ) ≤ ps)
      linarith [Real.log_two_gt_d9]
    have hht_pi : NumberField.absLogHeight₁ (pi : ℝ) = Real.log pi := by
      have h := absLogHeight₁_rat_div_eq_log_max (p := (pi : ℤ)) (q := 1) le_rfl
        isCoprime_one_right
      simp only [Int.cast_natCast, Nat.cast_one, div_one, Nat.abs_cast] at h
      rw [h, max_eq_left (by exact_mod_cast (by omega : 1 ≤ pi))]
    rw [hht_pi, abs_of_pos hlog_pos]
    exact max_le hlog_le (max_le hlog_le (by linarith))
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev K hγ_pos hΛ hB hA
    (by norm_num : (0 : ℝ) < 36) two_pos hub
  rw [PaperLib.Real.matveevLowerBoundRHS_def, hfin, Nat.cast_one, one_pow, Real.log_one, add_zero,
    mul_one, mul_one, Finset.prod_const, Finset.card_fin] at hmat
  have hn4 : 4 ≤ n := by omega
  have h1logn : 1 + Real.log ((n : ℝ) + 1) < 2 * Real.log n := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hdiv_le : Real.log (((n : ℝ) + 1) / n) ≤ 1 / (n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) hn_pos)
      rw [show ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) by field_simp [hn_pos.ne']; ring] at h
      exact h
    rw [Real.log_div (by positivity) hn_pos.ne'] at hdiv_le
    have hinv_le : 1 / (n : ℝ) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hn4)
    have hlog4 : 2 * Real.log 2 ≤ Real.log n := by
      have := Real.log_le_log (by norm_num) (by exact_mod_cast hn4 : (4 : ℝ) ≤ n)
      rwa [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at this
    linarith [Real.log_two_gt_d9]
  have hs_pos : (0 : ℝ) < s := by positivity
  have hlogps_pos : 0 < Real.log ps :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < ps))
  have hlogn_pos : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h30_split : (30 : ℝ) ^ (s + 3) = 27000 * 30 ^ s := by rw [pow_add]; norm_num; ring
  have hrhs_le : 1.4 * 30 ^ (s + 3) * (s : ℝ) ^ (4.5 : ℝ) * (1 + Real.log ((n : ℝ) + 1)) *
      Real.log ps ^ s <
      75600 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * Real.log n * Real.log ps ^ s := by
    have hpre_pos : 0 < 1.4 * 27000 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * Real.log ps ^ s := by
      positivity
    calc 1.4 * 30 ^ (s + 3) * (s : ℝ) ^ (4.5 : ℝ) * (1 + Real.log ((n : ℝ) + 1)) * Real.log ps ^ s
        = (1.4 * 27000 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * Real.log ps ^ s) *
            (1 + Real.log ((n : ℝ) + 1)) := by rw [h30_split]; ring
      _ < (1.4 * 27000 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * Real.log ps ^ s) *
            (2 * Real.log n) := mul_lt_mul_of_pos_left h1logn hpre_pos
      _ = 75600 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * Real.log n * Real.log ps ^ s := by ring
  have hlog36_lt : Real.log 36 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp4 : (20 : ℝ) * 2.718 ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.exp_add]
      exact mul_le_mul twenty_le_exp_three he1 (by norm_num) (Real.exp_pos 3).le
    linarith
  have htail_ge1 : (1 : ℝ) ≤ 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * Real.log n * Real.log ps ^ s := by
    have h30ps : (10 : ℝ) ≤ 30 ^ s * Real.log ps ^ s := by
      rw [← mul_pow]
      have h20 : (20 : ℝ) ≤ 30 * Real.log ps := by
        have := Real.log_le_log two_pos (by exact_mod_cast hps_ge2 : (2 : ℝ) ≤ ps)
        linarith [Real.log_two_gt_d9]
      exact le_trans (by norm_num) ((pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ s)).trans
        (pow_le_pow_left₀ (by norm_num) h20 s))
    have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ (4.5 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ s)) (by norm_num)
    have hln1 : (1 : ℝ) ≤ Real.log n := by
      have := Real.log_le_log (by norm_num) (by exact_mod_cast hn4 : (4 : ℝ) ≤ n)
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at this
      push_cast at this
      linarith [Real.log_two_gt_d9]
    calc (1 : ℝ) ≤ 10 * 1 * 1 := by norm_num
      _ ≤ (30 ^ s * Real.log ps ^ s) * (s : ℝ) ^ (4.5 : ℝ) * Real.log n := by gcongr
      _ = 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * Real.log n * Real.log ps ^ s := by ring
  nlinarith only [hmat, hrhs_le, hlog36_lt, htail_ge1]

private lemma section3_3_logk_lt {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hdiv_lt : (k : ℝ) / Real.log k ^ (1 : ℕ) <
      1.4e7 * (s : ℝ) ^ (5.5 : ℝ) * (60 * Real.log s) ^ s) :
    Real.log k < 26 * (s : ℝ) * Real.log s := by
  have hs_real : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlogs_pos : 0 < Real.log s := Real.log_pos (by linarith only [hs_real])
  have h60_pos : 0 < 60 * Real.log s := mul_pos (by norm_num) hlogs_pos
  let T : ℝ := 1.4e7 * (s : ℝ) ^ (5.5 : ℝ) * (60 * Real.log s) ^ s
  have h60_ge1 : (1 : ℝ) ≤ (60 * Real.log s) ^ s := by
    refine one_le_pow₀ ?_
    have := Real.log_le_log two_pos hs_real
    linarith only [this, Real.log_two_gt_d9]
  have hs55_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ (5.5 : ℝ) :=
    Real.one_le_rpow (by linarith only [hs_real]) (by norm_num)
  have hT_gt : (4 * ((1 : ℕ) : ℝ) ^ 2) ^ (1 : ℕ) < T := by
    have h14 : (4 * ((1 : ℕ) : ℝ) ^ 2) ^ (1 : ℕ) < 1.4e7 * 1 * 1 := by norm_num
    have h2 : 1.4e7 * 1 * 1 ≤ T := by dsimp [T]; gcongr
    exact h14.trans_le h2
  have hk_gt1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hguz := lt_two_pow_mul_mul_log_pow_of_div_log_pow_lt (by decide : 1 ≤ 1)
    hT_gt hk_gt1 (show (k : ℝ) / Real.log k ^ (1 : ℕ) < T from hdiv_lt)
  rw [pow_one, pow_one] at hguz
  have hT_gt1 : 1 < T := by norm_num at hT_gt; linarith only [hT_gt]
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT_gt1
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hlog_ls : Real.log (Real.log s) ≤ Real.log s / Real.exp 1 :=
    log_le_div_exp_one hlogs_pos
  have hdiv_exp : Real.log s / Real.exp 1 ≤ 0.37 * Real.log s := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    nlinarith only [he1, hlogs_pos]
  have hlog60_ls : Real.log (60 * Real.log s) ≤ 4.2 + 0.37 * Real.log s := by
    rw [Real.log_mul (by norm_num) hlogs_pos.ne']
    linarith only [log_sixty_le_bound, hlog_ls, hdiv_exp]
  have h14_lt : Real.log 1.4e7 < 18 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (1.4e7 : ℝ) < (20 : ℝ) ^ 6 := by norm_num
    have h2 := twenty_pow_le_exp_three_mul 6
    norm_num at h2; linarith only [h1, h2]
  have h28_lt : Real.log 2.8e7 < 18 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2.8e7 : ℝ) < (20 : ℝ) ^ 6 := by norm_num
    have h2 := twenty_pow_le_exp_three_mul 6
    norm_num at h2; linarith only [h1, h2]
  have hlog2_le : Real.log 2 ≤ Real.log s := Real.log_le_log two_pos hs_real
  have hlogs_gt : (0.693147 : ℝ) < Real.log s := by linarith only [hlog2_le, Real.log_two_gt_d9]
  have hlogT_eq : Real.log T =
      Real.log 1.4e7 + 5.5 * Real.log s + (s : ℝ) * Real.log (60 * Real.log s) := by
    dsimp [T]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hs_pos, Real.log_pow]
  have hlogT_lt : Real.log T < 23 * (s : ℝ) * Real.log s := by
    have h1 : (s : ℝ) * Real.log (60 * Real.log s) ≤
        4.2 * (s : ℝ) + 0.37 * (s : ℝ) * Real.log s := by nlinarith only [hlog60_ls, hs_pos]
    have h18 : (18 : ℝ) < 13 * (s : ℝ) * Real.log s := by nlinarith only [hs_real, hlogs_gt]
    have h55 : 5.5 * Real.log s ≤ 2.75 * (s : ℝ) * Real.log s := by
      nlinarith only [hs_real, hlogs_pos]
    have h42 : 4.2 * (s : ℝ) < 6.1 * (s : ℝ) * Real.log s := by nlinarith only [hs_pos, hlogs_gt]
    linarith only [hlogT_eq, h14_lt, h1, h18, h55, h42]
  have hlog23 : Real.log 23 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp4 : (20 : ℝ) * 2.718 ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.exp_add]
      exact mul_le_mul twenty_le_exp_three he1.le (by norm_num) (Real.exp_pos 3).le
    linarith only [hexp4]
  have hloglogT : Real.log (Real.log T) < 4 + Real.log s + 0.37 * Real.log s := by
    have h1 : Real.log (Real.log T) < Real.log (23 * (s : ℝ) * Real.log s) :=
      Real.log_lt_log hlogT_pos hlogT_lt
    rw [Real.log_mul (by positivity) hlogs_pos.ne',
      Real.log_mul (by norm_num) hs_pos.ne'] at h1
    linarith only [h1, hlog23, hlog_ls, hdiv_exp]
  have hlogk_lt : Real.log k <
      Real.log 2.8e7 + 5.5 * Real.log s + (s : ℝ) * Real.log (60 * Real.log s) +
        Real.log (Real.log T) := by
    have h1 : Real.log k < Real.log (2 * T * Real.log T) := Real.log_lt_log hk_pos hguz
    have h2T : 2 * T * Real.log T =
        2.8e7 * (s : ℝ) ^ (5.5 : ℝ) * (60 * Real.log s) ^ s * Real.log T := by
      dsimp [T]; ring
    rw [h2T, Real.log_mul (by positivity) hlogT_pos.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hs_pos, Real.log_pow] at h1
    exact h1
  have hs_sum : (s : ℝ) * Real.log (60 * Real.log s) ≤
      4.2 * (s : ℝ) + 0.37 * (s : ℝ) * Real.log s := by nlinarith only [hlog60_ls, hs_pos]
  have h22 : (22 : ℝ) < 15.87 * (s : ℝ) * Real.log s := by nlinarith only [hs_real, hlogs_gt]
  have h65 : 6.5 * Real.log s ≤ 3.25 * (s : ℝ) * Real.log s := by
    nlinarith only [hs_real, hlogs_pos]
  have h42 : 4.2 * (s : ℝ) < 6.06 * (s : ℝ) * Real.log s := by nlinarith only [hs_pos, hlogs_gt]
  have h037 : (0.37 : ℝ) * (s : ℝ) * Real.log s + 0.37 * Real.log s ≤
      0.56 * (s : ℝ) * Real.log s := by nlinarith only [hs_real, hlogs_pos]
  linarith only [hlogk_lt, h28_lt, hs_sum, hloglogT, h22, h65, h42, h037]

/-- Section 3.3 (`main.tex:412–520`): when $k \ge 2$, $n \ge k + 1$, $2 \le s < k$,
$n < 2^{k/2}$, and $L_n^{(k)} = \prod_{i=1}^s p_i^{\beta_i}$, we have `\eqref{eq3.16}`
($\log k < 26 s \log s$) and $(1/26)\log\log n < p_s$. -/
theorem section3_3_small_n {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hs : 2 ≤ s) (hsk : s < k)
    (hn_lt : (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2)) (β : Fin s → ℕ)
    (hfact : genLucasNat k n = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) :
    Real.log k < 26 * (s : ℝ) * Real.log s ∧
      (1 / 26 : ℝ) * Real.log (Real.log n) < (Nat.nth Nat.Prime (s - 1) : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs_pos : (0 : ℝ) < s := by positivity
  have hmat := section3_3_matveev_bound hk hn hs hsk hn_lt β hfact
  set ps : ℕ := Nat.nth Nat.Prime (s - 1)
  have hps_lt : (ps : ℝ) < (s : ℝ) ^ 2 := by exact_mod_cast nth_prime_sub_one_lt_sq hs
  have hps_pos : (0 : ℝ) < ps :=
    by exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).pos
  have hps_ge1 : (1 : ℝ) ≤ ps :=
    by exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).one_le
  have hlogps_lt : Real.log ps < 2 * Real.log s := by
    calc Real.log ps < Real.log ((s : ℝ) ^ (2 : ℕ)) := Real.log_lt_log hps_pos hps_lt
      _ = 2 * Real.log s := by rw [Real.log_pow]; norm_num
  have h30ps : (30 : ℝ) ^ s * Real.log ps ^ s < (60 * Real.log s) ^ s := by
    rw [← mul_pow]
    refine pow_lt_pow_left₀ (by linarith) ?_ (by omega)
    exact mul_nonneg (by norm_num) (Real.log_nonneg hps_ge1)
  have heq36 := eq3_6 hk hn hs hsk β hfact
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hk_lt_rhs : (k : ℝ) <
      1.4e7 * (s : ℝ) ^ (5.5 : ℝ) * (60 * Real.log s) ^ s * Real.log k := by
    have hk_lt1 : (k : ℝ) <
        3 * 10 ^ 5 * (s : ℝ) ^ (4.5 : ℝ) * Real.log n * (60 * Real.log s) ^ s := by
      have hl2 : (2 * 10 ^ 5 : ℝ) < 3 * 10 ^ 5 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      have htail_nn : 0 ≤ (s : ℝ) ^ (4.5 : ℝ) * Real.log n * Real.log ps ^ s := by
        have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)
        positivity
      have h1 : (k : ℝ) * Real.log 2 <
          2 * 10 ^ 5 * 30 ^ s * ((s : ℝ) ^ (4.5 : ℝ) * Real.log n * Real.log ps ^ s) := by
        linarith
      have h2 : 2 * 10 ^ 5 * 30 ^ s ≤ 3 * 10 ^ 5 * Real.log 2 * 30 ^ s :=
        mul_le_mul_of_nonneg_right hl2.le (pow_nonneg (by norm_num) s)
      have hlt : (k : ℝ) * Real.log 2 <
          (3 * 10 ^ 5 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * Real.log n * Real.log ps ^ s) *
            Real.log 2 := by
        calc (k : ℝ) * Real.log 2
            < (2 * 10 ^ 5 * 30 ^ s) *
                ((s : ℝ) ^ (4.5 : ℝ) * Real.log n * Real.log ps ^ s) := h1
          _ ≤ (3 * 10 ^ 5 * Real.log 2 * 30 ^ s) *
                ((s : ℝ) ^ (4.5 : ℝ) * Real.log n * Real.log ps ^ s) :=
              mul_le_mul_of_nonneg_right h2 htail_nn
          _ = (3 * 10 ^ 5 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * Real.log n * Real.log ps ^ s) *
                Real.log 2 := by ring
      have hmul := lt_of_mul_lt_mul_right hlt (Real.log_pos one_lt_two).le
      have hpre_pos : 0 < 3 * 10 ^ 5 * (s : ℝ) ^ (4.5 : ℝ) * Real.log n := by
        have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
        have hln : 0 < Real.log n := Real.log_pos (by linarith)
        positivity
      calc (k : ℝ)
          < (3 * 10 ^ 5 * (s : ℝ) ^ (4.5 : ℝ) * Real.log n) * (30 ^ s * Real.log ps ^ s) := by
            linarith
        _ < (3 * 10 ^ 5 * (s : ℝ) ^ (4.5 : ℝ) * Real.log n) * (60 * Real.log s) ^ s :=
            mul_lt_mul_of_pos_left h30ps hpre_pos
        _ = 3 * 10 ^ 5 * (s : ℝ) ^ (4.5 : ℝ) * Real.log n * (60 * Real.log s) ^ s := by ring
    have hs55 : (s : ℝ) ^ (4.5 : ℝ) * (s : ℝ) = (s : ℝ) ^ (5.5 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (s : ℝ)]
      rw [← Real.rpow_add hs_pos]; norm_num
    have hpre_pos : 0 < 3 * 10 ^ 5 * (s : ℝ) ^ (4.5 : ℝ) * (60 * Real.log s) ^ s := by
      have hlogs_pos : 0 < Real.log s :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < s))
      positivity
    calc (k : ℝ)
        < (3 * 10 ^ 5 * (s : ℝ) ^ (4.5 : ℝ) * (60 * Real.log s) ^ s) * Real.log n := by linarith
      _ < (3 * 10 ^ 5 * (s : ℝ) ^ (4.5 : ℝ) * (60 * Real.log s) ^ s) *
            (46 * (s : ℝ) * Real.log k) := mul_lt_mul_of_pos_left heq36 hpre_pos
      _ = 1.38e7 * ((s : ℝ) ^ (4.5 : ℝ) * (s : ℝ)) * (60 * Real.log s) ^ s * Real.log k := by
          ring
      _ = 1.38e7 * (s : ℝ) ^ (5.5 : ℝ) * (60 * Real.log s) ^ s * Real.log k := by rw [hs55]
      _ ≤ 1.4e7 * (s : ℝ) ^ (5.5 : ℝ) * (60 * Real.log s) ^ s * Real.log k := by
          have hlogs_nn : 0 ≤ Real.log s :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ s))
          gcongr; norm_num
  have hdiv_lt : (k : ℝ) / Real.log k ^ (1 : ℕ) <
      1.4e7 * (s : ℝ) ^ (5.5 : ℝ) * (60 * Real.log s) ^ s := by
    rw [pow_one, div_lt_iff₀ hlogk_pos]
    exact hk_lt_rhs
  have hlogk_lt := section3_3_logk_lt hk hs hdiv_lt
  refine ⟨hlogk_lt, ?_⟩
  have hlogn_lt_k : Real.log n < k := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 : Real.log n < ((k : ℝ) / 2) * Real.log 2 := by
      have h := Real.log_lt_log hn_pos hn_lt
      rwa [Real.log_rpow two_pos] at h
    have hl2 : Real.log 2 < 2 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hlogn_pos : 0 < Real.log n := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    exact Real.log_pos (by linarith)
  have hloglogn_lt : Real.log (Real.log n) < 26 * (s : ℝ) * Real.log s :=
    (Real.log_lt_log hlogn_pos hlogn_lt_k).trans hlogk_lt
  have hros := mul_log_lt_nth_prime_sub_one (by omega : 1 ≤ s)
  linarith

/-! ### 5. Main Theorem `\label{1.1}` for $s \ge 2$ and $P(L_n^{(k)}) \ge 8$ -/

/-- Unified Section 3 lower bound: for all $k \ge 2$, $n \ge k + 1$, $s \ge 2$, and
$L_n^{(k)} = \prod_{i=1}^s p_i^{\beta_i}$, we have $(1/86)\log\log n < p_s$. -/
theorem theorem1_1_of_two_le_s {k n s : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) (hs : 2 ≤ s)
    (β : Fin s → ℕ) (hfact : genLucasNat k n = ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) :
    (1 / 86 : ℝ) * Real.log (Real.log n) < (Nat.nth Nat.Prime (s - 1) : ℝ) := by
  have h1_lt_log3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog3_le_n : Real.log 3 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n))
  have hlogn_gt1 : 1 < Real.log n := h1_lt_log3.trans_le hlog3_le_n
  have hloglogn_pos : 0 < Real.log (Real.log n) := Real.log_pos hlogn_gt1
  have hloglogn_lt : Real.log (Real.log n) < Real.log n := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hlogn_gt1)]
  rcases le_or_gt k s with hks | hsk
  · have h31 := section3_1_le hk hn hs hks β hfact
    linarith
  · rcases le_or_gt ((2 : ℝ) ^ ((k : ℝ) / 2)) (n : ℝ) with hn_ge | hn_lt
    · have h32 := (section3_2_large_n hk hn hs hsk hn_ge β hfact).2.2
      linarith
    · have h33 := (section3_3_small_n hk hn hs hsk hn_lt β hfact).2
      linarith

/-- Theorem `\label{1.1}` (`main.tex:58–64`) whenever $P(L_n^{(k)}) \ge 8$: for all $k \ge 2$ and
$n \ge k + 1$ with $8 \le P(L_n^{(k)})$, we have
$\frac{1}{86} \log \log n < P(L_n^{(k)})$. -/
theorem theorem1_1_of_eight_le_lpf {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n)
    (hp : 8 ≤ largestPrimeFactorNat (genLucasNat k n)) :
    (1 / 86 : ℝ) * Real.log (Real.log (n : ℝ)) <
      (largestPrimeFactor (genLucas k (n : ℤ)) : ℝ) := by
  set p : ℕ := largestPrimeFactorNat (genLucasNat k n)
  have hge4 := genLucasNat_ge_four hk hn
  have hp_prime : p.Prime := largestPrimeFactorNat_prime (by omega : 2 ≤ genLucasNat k n)
  set s : ℕ := Nat.count Nat.Prime p + 1
  have hps : Nat.nth Nat.Prime (s - 1) = p := by
    rw [show s - 1 = Nat.count Nat.Prime p by omega]
    exact Nat.nth_count hp_prime
  have hs : 2 ≤ s := by
    by_contra hlt
    have hcnt0 : Nat.count Nat.Prime p = 0 := by omega
    have hp2 : p = 2 := by
      have h := Nat.nth_count hp_prime
      rw [hcnt0, Nat.nth_prime_zero_eq_two] at h
      exact h.symm
    omega
  obtain ⟨β, hfact⟩ :=
    (prime_factorization_eq_prod_nth_prime (by omega : genLucasNat k n ≠ 0)
      (by omega : 1 ≤ s)).mp (by rw [hps])
  have h11 := theorem1_1_of_two_le_s hk hn hs β hfact
  rw [hps] at h11
  have hlpf_eq : largestPrimeFactor (genLucas k (n : ℤ)) = p := by
    rw [genLucas_natCast]
    rfl
  rwa [hlpf_eq]

end Papers.arxiv_2311_13047
