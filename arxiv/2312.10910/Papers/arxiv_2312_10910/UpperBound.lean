module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin O'Bryant, "Bounds for Greedy
   $B_h$-Sets", arXiv:2312.10910, https://arxiv.org/abs/2312.10910, DOI:
   https://doi.org/10.37236/12977. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2312_10910.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2312_10910.Formulas

/-!
# Upper Bounds for $\gamma_k(h)$ and Decay of $\alpha_k$

This module formalizes the general upper-bound theorem (`\label{thm:upper bound}`, `main.tex`
lines 135–140) and Section 6 (`\label{sec:upper bound}`, `main.tex` lines 377–508) of Kevin
O'Bryant's *Bounds for Greedy $B_h$-Sets* (`arXiv:2312.10910`), covering:
* Sequences $\alpha_k$ (`greedyBhAlpha`), $\beta_k$ (`greedyBhBeta`), and `greedyBhAlphaStep`,
  with `greedyBhAlphaStep_eq_ordinaryHypergeometric`:
  $\mathrm{greedyBhAlphaStep}(k) = \frac{1}{2^k k!} \, {}_2F_1(1 - k, -k; 1; 2)$.
* Positivity (`greedyBhAlpha_pos`), lower growth bound (`two_pow_mul_greedyBhAlpha_ge`),
  monotonicity (`greedyBhAlpha_succ_le`, `greedyBhAlpha_antitone`), convergence to zero
  (`tendsto_greedyBhAlpha_nhds_zero`), threshold bounds (`greedyBhBeta_bounds`), and
  `\eqref{eq:constraint}` (`greedyBhAlpha_constraint`).
* Unconditional asymptotic upper bounds `greedyBhSeq_upper_bound`,
  `greedyBhSeq_upper_bound_five`, and `greedyBhSeq_upper_bound_isBigO`:
  $\gamma_k(h) \le \alpha_k h^{k-1} + O_k(h^{k-2})$ for all $k \ge 4$ (and in particular $k \ge 5$).
* Decay estimates and sharp convergence range (`greedyBhAlpha_succ_le_centralBinom`,
  `greedyBhAlpha_succ_le_four_pow`, `greedyBhAlpha_decay`,
  `not_tendsto_greedyBhAlpha_decay_of_four_le`, `tendsto_greedyBhAlpha_decay_iff`):
  $(2 - \varepsilon)^k \alpha_k \to 0$ holds for $\varepsilon > 0$ if and only if $\varepsilon < 4$.

## Main declarations

* `Papers.arxiv_2312_10910.greedyBhAlphaStep`, `Papers.arxiv_2312_10910.greedyBhAlpha`,
  `Papers.arxiv_2312_10910.greedyBhBeta`.
* `Papers.arxiv_2312_10910.greedyBhAlphaStep_eq_ordinaryHypergeometric`: hypergeometric
  ${}_2F_1(1 - k, -k; 1; 2)$ identity.
* `Papers.arxiv_2312_10910.greedyBhAlpha_pos`,
  `Papers.arxiv_2312_10910.two_pow_mul_greedyBhAlpha_ge`,
  `Papers.arxiv_2312_10910.greedyBhBeta_bounds`,
  `Papers.arxiv_2312_10910.greedyBhAlpha_constraint`,
  `Papers.arxiv_2312_10910.greedyBhAlpha_succ_le`,
  `Papers.arxiv_2312_10910.greedyBhAlpha_antitone`,
  `Papers.arxiv_2312_10910.tendsto_greedyBhAlpha_nhds_zero`.
* `Papers.arxiv_2312_10910.greedyBhSeq_upper_bound`,
  `Papers.arxiv_2312_10910.greedyBhSeq_upper_bound_five`,
  `Papers.arxiv_2312_10910.greedyBhSeq_upper_bound_isBigO`: `\label{thm:upper bound}`.
* `Papers.arxiv_2312_10910.greedyBhAlpha_succ_le_centralBinom`,
  `Papers.arxiv_2312_10910.greedyBhAlpha_succ_le_four_pow`,
  `Papers.arxiv_2312_10910.greedyBhAlpha_decay`,
  `Papers.arxiv_2312_10910.greedyBhAlpha_lt_of_missing_half_term`,
  `Papers.arxiv_2312_10910.greedyBhAlphaStep_lt_constraint_lhs`,
  `Papers.arxiv_2312_10910.not_tendsto_greedyBhAlpha_decay_of_four_le`,
  `Papers.arxiv_2312_10910.tendsto_greedyBhAlpha_decay_iff`.

## Source correspondence

* Abstract & Section 1 (`main.tex` lines 90, 135–140): `\label{thm:upper bound}`
  (`greedyBhSeq_upper_bound`, `greedyBhSeq_upper_bound_five`, `greedyBhSeq_upper_bound_isBigO`,
  `greedyBhAlphaStep_eq_ordinaryHypergeometric`).
* Section 6 (`main.tex` lines 377–508): `\eqref{eq:engine}`–`\eqref{eq:constraint}`,
  `greedyBhAlpha_succ_le`, `greedyBhAlpha_antitone`, `tendsto_greedyBhAlpha_nhds_zero`,
  `greedyBhAlpha_succ_le_centralBinom`, `greedyBhAlpha_succ_le_four_pow`,
  `greedyBhAlpha_decay`, `tendsto_greedyBhAlpha_decay_iff`.

## Formalization Notes

* In the Abstract (`main.tex` line 90) and `\label{thm:upper bound}` (`main.tex` line 137), the
  displayed recurrence for $\alpha_{k+1}$ ($k \ge 7$) omits the additive term $\alpha_k / 2$
  derived and used in Section 6 (`main.tex` lines 463, 495–499, and 503–506). `greedyBhAlpha`
  follows the Section 6 recurrence $\alpha_{k+1} = \alpha_k / 2 + \mathrm{greedyBhAlphaStep}(k)$,
  and `greedyBhAlphaStep_lt_constraint_lhs` together with
  `greedyBhAlpha_lt_of_missing_half_term` proves that without $\alpha_k / 2$, constraint
  `\eqref{eq:constraint}` fails for every $\beta \in [\alpha_k / 2, \alpha_k]$ when $k \ge 7$.
* Section 6 (`main.tex` line 507) remarks that $(2 - \varepsilon)^k \alpha_k = o(1)$ for every
  $\varepsilon > 0$. Because $2^k \alpha_k \ge 2^7 \alpha_7 > 0$ for all $k \ge 7$
  (`two_pow_mul_greedyBhAlpha_ge`), convergence to $0$ fails whenever $\varepsilon \ge 4$
  (`not_tendsto_greedyBhAlpha_decay_of_four_le`), and holds for $\varepsilon > 0$ if and only if
  $\varepsilon < 4$ (`tendsto_greedyBhAlpha_decay_iff`).
-/

@[expose] public section

open Finset
open scoped Nat

namespace Papers.arxiv_2312_10910

section AlphaBetaDefs

/-- The additive step term
$\frac{1}{2^k k!} \sum_{j=0}^{k-1} \binom{k-1}{j}\binom{k}{j} 2^j$
appearing in the upper-bound recurrence for $\alpha_{k+1}$ (`main.tex` lines 137, 496–499). -/
noncomputable def greedyBhAlphaStep (k : ℕ) : ℝ :=
  (1 / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
    ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * (k.choose j : ℝ) * (2 : ℝ) ^ j

/-- Definitional equality for `greedyBhAlphaStep`. -/
theorem greedyBhAlphaStep_def (k : ℕ) :
    greedyBhAlphaStep k =
      (1 / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
        ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * (k.choose j : ℝ) * (2 : ℝ) ^ j := rfl

@[simp] theorem greedyBhAlphaStep_zero : greedyBhAlphaStep 0 = 0 := by simp [greedyBhAlphaStep]

/-- Nonnegativity of `greedyBhAlphaStep`. -/
theorem greedyBhAlphaStep_nonneg (k : ℕ) : 0 ≤ greedyBhAlphaStep k := by
  rw [greedyBhAlphaStep_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Positivity of `greedyBhAlphaStep` for `1 ≤ k`. -/
theorem greedyBhAlphaStep_pos {k : ℕ} (hk : 1 ≤ k) : 0 < greedyBhAlphaStep k := by
  rw [greedyBhAlphaStep_def]
  refine mul_pos (one_div_pos.mpr (by positivity)) (lt_of_lt_of_le zero_lt_one ?_)
  calc (1 : ℝ) = ((k - 1).choose 0 : ℝ) * (k.choose 0 : ℝ) * (2 : ℝ) ^ 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun j ↦ ((k - 1).choose j : ℝ) *
        (k.choose j : ℝ) * (2 : ℝ) ^ j) (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hk)

/-- The leading upper-bound coefficients $\alpha_k$ (`main.tex` lines 379, 478–499), given by
$\alpha_1 = \alpha_2 = \alpha_3 = 1$, $\alpha_4 = 1/2$, $\alpha_5 = 0.467214$,
$\alpha_6 = 0.382978$, $\alpha_7 = 0.269877$, and
$\alpha_{k+1} = \alpha_k / 2 + \mathrm{greedyBhAlphaStep}(k)$ for $k \ge 7$ (with junk value
`0` at `k = 0`). -/
noncomputable def greedyBhAlpha : ℕ → ℝ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 / 2
  | 5 => 467214 / 1000000 | 6 => 382978 / 1000000 | 7 => 269877 / 1000000
  | k + 1 => greedyBhAlpha k / 2 + greedyBhAlphaStep k

/-- Definitional characterization of `greedyBhAlpha`. -/
theorem greedyBhAlpha_def (k : ℕ) :
    greedyBhAlpha k = match k with
      | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 / 2
      | 5 => 467214 / 1000000 | 6 => 382978 / 1000000 | 7 => 269877 / 1000000
      | n + 1 => greedyBhAlpha n / 2 + greedyBhAlphaStep n := by
  cases k with | zero => rfl | succ n => rcases n with _ | _ | _ | _ | _ | _ | _ | m <;> rfl

@[simp] theorem greedyBhAlpha_zero : greedyBhAlpha 0 = 0 := rfl
@[simp] theorem greedyBhAlpha_one : greedyBhAlpha 1 = 1 := rfl
@[simp] theorem greedyBhAlpha_two : greedyBhAlpha 2 = 1 := rfl
@[simp] theorem greedyBhAlpha_three : greedyBhAlpha 3 = 1 := rfl
@[simp] theorem greedyBhAlpha_four : greedyBhAlpha 4 = 1 / 2 := rfl
@[simp] theorem greedyBhAlpha_five : greedyBhAlpha 5 = 467214 / 1000000 := rfl
@[simp] theorem greedyBhAlpha_six : greedyBhAlpha 6 = 382978 / 1000000 := rfl
@[simp] theorem greedyBhAlpha_seven : greedyBhAlpha 7 = 269877 / 1000000 := rfl

/-- Recurrence relation for `greedyBhAlpha` when `7 ≤ k`. -/
theorem greedyBhAlpha_succ_of_seven_le {k : ℕ} (hk : 7 ≤ k) :
    greedyBhAlpha (k + 1) = greedyBhAlpha k / 2 + greedyBhAlphaStep k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- The threshold parameters $\beta_k$ (`main.tex` lines 383–386, 469–472):
$\beta_4 = 0.406671$, $\beta_5 = 0.308672$, $\beta_6 = 0.203975$, and $\beta_k = \alpha_k / 2$ for
$k \ge 7$ (and also $\alpha_k / 2$ for $k < 4$). -/
noncomputable def greedyBhBeta (k : ℕ) : ℝ :=
  match k with
  | 4 => 406671 / 1000000 | 5 => 308672 / 1000000 | 6 => 203975 / 1000000
  | _ => greedyBhAlpha k / 2

/-- Definitional equality for `greedyBhBeta`. -/
theorem greedyBhBeta_def (k : ℕ) :
    greedyBhBeta k = match k with
      | 4 => 406671 / 1000000 | 5 => 308672 / 1000000 | 6 => 203975 / 1000000
      | _ => greedyBhAlpha k / 2 := rfl

@[simp] theorem greedyBhBeta_four : greedyBhBeta 4 = 406671 / 1000000 := rfl
@[simp] theorem greedyBhBeta_five : greedyBhBeta 5 = 308672 / 1000000 := rfl
@[simp] theorem greedyBhBeta_six : greedyBhBeta 6 = 203975 / 1000000 := rfl

/-- Evaluation of `greedyBhBeta` for `7 ≤ k`. -/
theorem greedyBhBeta_of_seven_le {k : ℕ} (hk : 7 ≤ k) :
    greedyBhBeta k = greedyBhAlpha k / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

end AlphaBetaDefs

section HypergeometricAndConstraints

/-- Hypergeometric identity (`main.tex` line 137):
$\mathrm{greedyBhAlphaStep}(k) = \frac{1}{2^k k!} \, {}_2F_1(1 - k, -k; 1; 2)$ for all $k \ge 1$. -/
theorem greedyBhAlphaStep_eq_ordinaryHypergeometric {k : ℕ} (hk : 1 ≤ k) :
    greedyBhAlphaStep k =
      (1 / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
        ordinaryHypergeometric (1 - (k : ℝ)) (-(k : ℝ)) (1 : ℝ) (2 : ℝ) := by
  rw [greedyBhAlphaStep_def]; congr 1; rw [ordinaryHypergeometric_eq_tsum]
  have hterm (n : ℕ) :
      ((n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval (1 - (k : ℝ)) *
          (ascPochhammer ℝ n).eval (-(k : ℝ)) * ((ascPochhammer ℝ n).eval (1 : ℝ))⁻¹) •
          (2 : ℝ) ^ n = ((k - 1).choose n : ℝ) * (k.choose n : ℝ) * (2 : ℝ) ^ n := by
    have h1k : (1 - (k : ℝ)) = -((k - 1 : ℕ) : ℝ) := by
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_pred hk; linarith
    have ha : (ascPochhammer ℝ n).eval (1 - (k : ℝ)) =
        (-1 : ℝ) ^ n * ((n ! : ℝ) * ((k - 1).choose n : ℝ)) := by
      rw [h1k, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hb : (ascPochhammer ℝ n).eval (-(k : ℝ)) =
        (-1 : ℝ) ^ n * ((n ! : ℝ) * (k.choose n : ℝ)) := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hneg : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [smul_eq_mul, ha, hb, ascPochhammer_eval_one]
    calc _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((n ! : ℝ)⁻¹ * (n ! : ℝ)) *
            ((n ! : ℝ) * (n ! : ℝ)⁻¹) * ((k - 1).choose n : ℝ) * (k.choose n : ℝ) *
            (2 : ℝ) ^ n := by ring
      _ = _ := by rw [hneg, inv_mul_cancel₀ hfac, mul_inv_cancel₀ hfac]; ring
  simp_rw [hterm]; symm; refine tsum_eq_sum fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  simp [Nat.choose_eq_zero_of_lt (by omega : k - 1 < n)]

/-- Positivity of `greedyBhAlpha` for all `k ≥ 1`. -/
theorem greedyBhAlpha_pos {k : ℕ} (hk : 1 ≤ k) : 0 < greedyBhAlpha k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k 8 with hlt | hge
    · interval_cases k <;> norm_num
    · have hk1 : k = (k - 1) + 1 := by omega
      rw [hk1, greedyBhAlpha_succ_of_seven_le (by omega : 7 ≤ k - 1)]
      linarith [ih (k - 1) (by omega) (by omega), greedyBhAlphaStep_nonneg (k - 1)]

/-- Monotonicity of $2^k \alpha_k$ from $k = 7$ onward: $2^7 \alpha_7 \le 2^k \alpha_k$ for all
$k \ge 7$. -/
theorem two_pow_mul_greedyBhAlpha_ge {k : ℕ} (hk : 7 ≤ k) :
    (2 : ℝ) ^ 7 * greedyBhAlpha 7 ≤ (2 : ℝ) ^ k * greedyBhAlpha k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [greedyBhAlpha_succ_of_seven_le hk, mul_add]
    have hstep : 0 ≤ (2 : ℝ) ^ (k + 1) * greedyBhAlphaStep k :=
      mul_nonneg (by positivity) (greedyBhAlphaStep_nonneg k)
    have hpow : (2 : ℝ) ^ (k + 1) * (greedyBhAlpha k / 2) = (2 : ℝ) ^ k * greedyBhAlpha k := by
      rw [pow_add, pow_one]; ring
    linarith

/-- Threshold bounds (`main.tex` line 381): $\alpha_k / 2 \le \beta_k \le \alpha_k$ for `4 ≤ k`. -/
theorem greedyBhBeta_bounds {k : ℕ} (hk : 4 ≤ k) :
    greedyBhAlpha k / 2 ≤ greedyBhBeta k ∧ greedyBhBeta k ≤ greedyBhAlpha k := by
  rcases lt_or_ge k 7 with hlt | hge
  · interval_cases k <;> norm_num [greedyBhBeta_four, greedyBhBeta_five, greedyBhBeta_six]
  · rw [greedyBhBeta_of_seven_le hge]
    exact ⟨le_rfl, by linarith [greedyBhAlpha_pos (by omega : 1 ≤ k)]⟩

private lemma sum_half_eq_greedyBhAlphaStep (k : ℕ) :
    ∑ j ∈ Finset.range k,
        ((k - 1).choose j : ℝ) * (1 / 2 : ℝ) ^ (k - j) /
          ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) =
      greedyBhAlphaStep k := by
  rw [greedyBhAlphaStep_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hchoose : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
      (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj.le
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj.le]
  rw [one_div_pow, hpow, ← hchoose]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j)),
    Nat.cast_ne_zero.mpr (Nat.choose_pos hj.le).ne',
    pow_ne_zero (k - j) two_ne_zero, pow_ne_zero j two_ne_zero]

/-- Constraint inequality (`\eqref{eq:constraint}`, `main.tex` lines 462–464, 492–499):
$$\beta_k + \sum_{j=0}^{k-1} \binom{k-1}{j}
  \frac{(1 - \beta_k / \alpha_k)^{k-j}}{j!(k-j)!} \le \alpha_{k+1}$$
for all `k ≥ 4` (with equality for `k ≥ 7`). -/
theorem greedyBhAlpha_constraint {k : ℕ} (hk : 4 ≤ k) :
    greedyBhBeta k +
      ∑ j ∈ Finset.range k,
        ((k - 1).choose j : ℝ) * (1 - greedyBhBeta k / greedyBhAlpha k) ^ (k - j) /
          ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) ≤
      greedyBhAlpha (k + 1) := by
  rcases lt_or_ge k 7 with hlt | hge
  · interval_cases k <;>
      norm_num [Finset.sum_range_succ, greedyBhBeta_four, greedyBhBeta_five, greedyBhBeta_six,
        Nat.choose, Nat.factorial]
  · rw [greedyBhBeta_of_seven_le hge, greedyBhAlpha_succ_of_seven_le hge]
    have hpos : 0 < greedyBhAlpha k := greedyBhAlpha_pos (by omega)
    have hratio : 1 - (greedyBhAlpha k / 2) / greedyBhAlpha k = (1 / 2 : ℝ) := by
      field_simp [hpos.ne']; ring
    rw [hratio, sum_half_eq_greedyBhAlphaStep]

/-- Strict inequality showing that the omitted $\alpha_k / 2$ term in `\label{thm:upper bound}`
(`main.tex` line 137) is strictly positive: for every $k \ge 7$,
`greedyBhAlphaStep k < greedyBhAlpha (k + 1)`. -/
theorem greedyBhAlpha_lt_of_missing_half_term {k : ℕ} (hk : 7 ≤ k) :
    greedyBhAlphaStep k < greedyBhAlpha (k + 1) := by
  rw [greedyBhAlpha_succ_of_seven_le hk]; linarith [greedyBhAlpha_pos (by omega : 1 ≤ k)]

end HypergeometricAndConstraints

section CountingAndSummationHelpers

private lemma sum_range_pow_le (N m : ℕ) :
    ∑ u ∈ Finset.range N, (u : ℝ) ^ m ≤ (N : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  have hstep (u : ℕ) :
      ((m + 1 : ℕ) : ℝ) * (u : ℝ) ^ m ≤ ((u + 1 : ℕ) : ℝ) ^ (m + 1) - (u : ℝ) ^ (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hu1 : (u : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc ((m + 2 : ℕ) : ℝ) * (u : ℝ) ^ (m + 1)
          = (u : ℝ) * (((m + 1 : ℕ) : ℝ) * (u : ℝ) ^ m) + (u : ℝ) ^ (m + 1) := by push_cast; ring
        _ ≤ ((u + 1 : ℕ) : ℝ) * (((u + 1 : ℕ) : ℝ) ^ (m + 1) - (u : ℝ) ^ (m + 1)) +
              (u : ℝ) ^ (m + 1) := by linarith [mul_le_mul hu1 ih (by positivity) (by positivity)]
        _ = _ := by push_cast; ring
  have hsum : ((m + 1 : ℕ) : ℝ) * ∑ u ∈ Finset.range N, (u : ℝ) ^ m ≤ (N : ℝ) ^ (m + 1) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun u _ ↦ hstep u).trans_eq
      (by simpa using Finset.sum_range_sub (fun u ↦ (u : ℝ) ^ (m + 1)) N)
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mpr (by linarith)

private lemma choose_le_pow_div_factorial (n m : ℕ) :
    (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))]
  exact_mod_cast (by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n m :
    n.choose m * m.factorial ≤ n ^ m)

private lemma add_pow_sub_pow_le (p K : ℝ) (hp : 0 ≤ p) (hK : 0 ≤ K) (h : ℕ) (hh : 1 ≤ h)
    (m : ℕ) :
    (p * (h : ℝ) + K) ^ m ≤ p ^ m * (h : ℝ) ^ m + (p + K) ^ m * (h : ℝ) ^ (m - 1) := by
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, mul_pow]
  have hrem : ∑ i ∈ Finset.range m, (p * (h : ℝ)) ^ i * K ^ (m - i) * (m.choose i : ℝ) ≤
      (p + K) ^ m * (h : ℝ) ^ (m - 1) := by
    rw [add_pow p K m, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ m)) fun _ _ _ ↦ by positivity)
    calc (p * (h : ℝ)) ^ i * K ^ (m - i) * (m.choose i : ℝ)
        = (p ^ i * K ^ (m - i) * (m.choose i : ℝ)) * (h : ℝ) ^ i := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hh1 (Nat.le_pred_of_lt (Finset.mem_range.mp hi))) (by positivity)
  linarith

private def posTuples (j B : ℕ) : Finset (Fin j → ℕ) :=
  (Fintype.piFinset fun _ : Fin j ↦ Finset.range (B + 1)).filter
    (fun g ↦ (∀ i, 1 ≤ g i) ∧ ∑ i, g i ≤ B)

private lemma mem_posTuples_iff {j B : ℕ} {g : Fin j → ℕ} :
    g ∈ posTuples j B ↔ (∀ i, 1 ≤ g i) ∧ ∑ i, g i ≤ B := by
  simp only [posTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ Nat.lt_succ_of_le (le_trans
    (Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) h2), h1, h2⟩⟩

private lemma sum_range_choose_eq (B j : ℕ) :
    ∑ m ∈ Finset.range B, m.choose j = B.choose (j + 1) := by
  induction B with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]; ring

private lemma card_posTuples_le (j B : ℕ) : (posTuples j B).card ≤ B.choose j := by
  induction j generalizing B with
  | zero => exact le_trans (Finset.card_le_univ _) (by simp)
  | succ j ih =>
    rcases eq_or_ne B 0 with rfl | hB0
    · have hempty : posTuples (j + 1) 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
        rw [mem_posTuples_iff] at hg
        have hle := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
        have h0 := hg.1 0; omega
      simp [hempty]
    · let T := (Finset.Icc 1 B).sigma fun a ↦ posTuples j (B - a)
      have hinj : (posTuples (j + 1) B).card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun g ↦ ⟨g 0, Fin.tail g⟩) ?_ ?_
        · intro g hg; rw [Finset.mem_coe, mem_posTuples_iff] at hg
          have hg0_le : g 0 ≤ B := le_trans
            (Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)) hg.2
          refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hg.1 0, hg0_le⟩,
            mem_posTuples_iff.mpr ⟨fun i ↦ hg.1 i.succ, ?_⟩⟩)
          have hsplit := Fin.sum_univ_succ g; dsimp only
          change ∑ i : Fin j, Fin.tail g i ≤ B - g 0
          change ∑ i : Fin (j + 1), g i = g 0 + ∑ i : Fin j, Fin.tail g i at hsplit; omega
        · intro g₁ _ g₂ _ heq; injection heq with h0 htail
          ext i; exact Fin.cases h0 (fun l ↦ congrFun htail l) i
      calc (posTuples (j + 1) B).card ≤ T.card := hinj
        _ = ∑ a ∈ Finset.Icc 1 B, (posTuples j (B - a)).card := by dsimp [T]; rw [Finset.card_sigma]
        _ ≤ ∑ a ∈ Finset.Icc 1 B, (B - a).choose j := Finset.sum_le_sum fun a _ ↦ ih (B - a)
        _ = ∑ m ∈ Finset.range B, m.choose j := Finset.sum_bij (fun a _ ↦ B - a)
            (fun a ha ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ha; omega))
            (fun a₁ ha₁ a₂ ha₂ heq ↦ by rw [Finset.mem_Icc] at ha₁ ha₂; omega)
            (fun m hm ↦ ⟨B - m, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hm; omega,
              by omega⟩, by rw [Finset.mem_range] at hm; omega⟩) (fun _ _ ↦ rfl)
        _ = B.choose (j + 1) := sum_range_choose_eq B j

private def nonnegTuples (m T : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (T + 1)).filter (fun f ↦ ∑ i, f i ≤ T)

private lemma mem_nonnegTuples_iff {m T : ℕ} {f : Fin m → ℕ} :
    f ∈ nonnegTuples m T ↔ ∑ i, f i ≤ T := by
  simp only [nonnegTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun i ↦ Nat.lt_succ_of_le (le_trans
    (Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) h), h⟩⟩

private lemma card_nonnegTuples_le (m T : ℕ) : (nonnegTuples m T).card ≤ (T + m).choose m := by
  have hinj : (nonnegTuples m T).card ≤ (posTuples m (T + m)).card := by
    refine Finset.card_le_card_of_injOn (fun f i ↦ f i + 1) ?_ ?_
    · intro f hf; rw [Finset.mem_coe, mem_nonnegTuples_iff] at hf
      refine Finset.mem_coe.mpr (mem_posTuples_iff.mpr ⟨fun i ↦ by dsimp; omega, ?_⟩)
      have hs : ∑ i : Fin m, (f i + 1) = (∑ i : Fin m, f i) + m := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
      dsimp only; omega
    · intro f₁ _ f₂ _ heq; ext i; have hi := congrFun heq i; dsimp at hi; omega
  exact hinj.trans (card_posTuples_le m (T + m))

private def disjointBoundedPairs (d t u : ℕ) : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
  ((nonnegTuples d t) ×ˢ (nonnegTuples d u)).filter fun p ↦ ∀ i, p.1 i = 0 ∨ p.2 i = 0

private lemma card_disjointPairs_fiber_le (d t u : ℕ) (S' : Finset (Fin d)) :
    ((disjointBoundedPairs d t u).filter
      (fun p ↦ (Finset.univ.filter fun i ↦ p.2 i ≠ 0) = S')).card ≤
      u.choose S'.card * (t + (d - S'.card)).choose (d - S'.card) := by
  let e₁ := S'.equivFin; let e₂ := (S'ᶜ).equivFin
  have hcomp : (S'ᶜ : Finset (Fin d)).card = d - S'.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hinj : ((disjointBoundedPairs d t u).filter
      (fun p ↦ (Finset.univ.filter fun i ↦ p.2 i ≠ 0) = S')).card ≤
      ((posTuples S'.card u) ×ˢ (nonnegTuples (S'ᶜ : Finset (Fin d)).card t)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p ↦ (fun a ↦ p.2 (e₁.symm a).1, fun b ↦ p.1 (e₂.symm b).1)) ?_ ?_
    · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
      rcases hp with ⟨hp_mem, hsupp⟩
      have hsupp' : ∀ i, i ∈ S' ↔ p.2 i ≠ 0 := fun i ↦ by rw [← hsupp, Finset.mem_filter]; simp
      simp only [disjointBoundedPairs, Finset.mem_filter, Finset.mem_product,
        mem_nonnegTuples_iff] at hp_mem
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨mem_posTuples_iff.mpr
        ⟨fun a ↦ Nat.pos_of_ne_zero ((hsupp' _).mp (e₁.symm a).2), ?_⟩,
        mem_nonnegTuples_iff.mpr ?_⟩)
      · rw [show ∑ a : Fin S'.card, p.2 (e₁.symm a).1 = ∑ i ∈ S', p.2 i from by
          rw [← Finset.sum_attach S']; exact Fintype.sum_equiv e₁.symm _ _ fun _ ↦ rfl]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Nat.zero_le _) hp_mem.1.2
      · rw [show ∑ b : Fin (S'ᶜ : Finset (Fin d)).card, p.1 (e₂.symm b).1 = ∑ i ∈ S'ᶜ, p.1 i from
          by rw [← Finset.sum_attach S'ᶜ]; exact Fintype.sum_equiv e₂.symm _ _ fun _ ↦ rfl]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Nat.zero_le _) hp_mem.1.1
    · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      rcases hp₁ with ⟨hp₁_mem, hsupp₁⟩; rcases hp₂ with ⟨hp₂_mem, hsupp₂⟩
      have hs₁ : ∀ i, i ∈ S' ↔ p₁.2 i ≠ 0 := fun i ↦ by rw [← hsupp₁, Finset.mem_filter]; simp
      have hs₂ : ∀ i, i ∈ S' ↔ p₂.2 i ≠ 0 := fun i ↦ by rw [← hsupp₂, Finset.mem_filter]; simp
      simp only [disjointBoundedPairs, Finset.mem_filter] at hp₁_mem hp₂_mem
      have hfst := congrArg Prod.fst heq; have hsnd := congrArg Prod.snd heq; ext i
      · by_cases hi : i ∈ S'
        · exact ((hp₁_mem.2 i).resolve_right ((hs₁ i).mp hi)).trans
            ((hp₂_mem.2 i).resolve_right ((hs₂ i).mp hi)).symm
        · simpa [e₂] using congrFun hsnd (e₂ ⟨i, Finset.mem_compl.mpr hi⟩)
      · by_cases hi : i ∈ S'
        · simpa [e₁] using congrFun hfst (e₁ ⟨i, hi⟩)
        · have h1 : p₁.2 i = 0 := by by_contra h; exact hi ((hs₁ i).mpr h)
          have h2 : p₂.2 i = 0 := by by_contra h; exact hi ((hs₂ i).mpr h)
          exact h1.trans h2.symm
  calc ((disjointBoundedPairs d t u).filter
        (fun p ↦ (Finset.univ.filter fun i ↦ p.2 i ≠ 0) = S')).card ≤ _ := hinj
    _ = (posTuples S'.card u).card * (nonnegTuples (S'ᶜ : Finset (Fin d)).card t).card :=
        Finset.card_product _ _
    _ ≤ u.choose S'.card * (t + (d - S'.card)).choose (d - S'.card) := by
        rw [← hcomp]; exact Nat.mul_le_mul (card_posTuples_le _ _) (card_nonnegTuples_le _ _)

private lemma card_disjointBoundedPairs_le (d t u : ℕ) :
    (disjointBoundedPairs d t u).card ≤
      ∑ j ∈ Finset.range (d + 1), d.choose j * u.choose j * (t + (d - j)).choose (d - j) := by
  classical
  calc (disjointBoundedPairs d t u).card
      = ∑ S' ∈ (Finset.univ : Finset (Fin d)).powerset, ((disjointBoundedPairs d t u).filter
          (fun p ↦ (Finset.univ.filter fun i ↦ p.2 i ≠ 0) = S')).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)
    _ ≤ ∑ S' ∈ (Finset.univ : Finset (Fin d)).powerset,
          u.choose S'.card * (t + (d - S'.card)).choose (d - S'.card) :=
        Finset.sum_le_sum fun S' _ ↦ card_disjointPairs_fiber_le d t u S'
    _ = ∑ j ∈ Finset.range (d + 1), d.choose j * u.choose j * (t + (d - j)).choose (d - j) := by
        rw [Finset.sum_powerset_apply_card (fun j ↦ u.choose j * (t + (d - j)).choose (d - j))]
        simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

end CountingAndSummationHelpers

section InductiveUpperBound

private lemma sum_bh_signed_le {h m B : ℕ} (hh : 1 ≤ h) (a b : Fin m → ℕ) (ha : ∑ i, a i ≤ B) :
    ∑ i : Fin m, (greedyBhSeq h (i.1 + 1) : ℝ) * ((a i : ℝ) - (b i : ℝ)) ≤
      (B : ℝ) * (greedyBhSeq h m : ℝ) := by
  calc ∑ i : Fin m, (greedyBhSeq h (i.1 + 1) : ℝ) * ((a i : ℝ) - (b i : ℝ))
      ≤ ∑ i : Fin m, (greedyBhSeq h (i.1 + 1) : ℝ) * (a i : ℝ) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ ∑ i : Fin m, (greedyBhSeq h m : ℝ) * (a i : ℝ) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (strictMono_greedyBhSeq hh).monotone (by omega)) (Nat.cast_nonneg _)
    _ = (greedyBhSeq h m : ℝ) * ∑ i : Fin m, (a i : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (B : ℝ) * (greedyBhSeq h m : ℝ) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (Nat.cast_nonneg _)

private lemma exists_disjoint_rep_of_mem_greedyBhForbidden {h k x : ℕ}
    (hx : x ∈ greedyBhForbidden h k) :
    ∃ r ∈ Set.Icc 1 h, ∃ m m' : Fin k → ℕ,
      (∑ i, m i ≤ h) ∧ (∑ i, m' i ≤ h - r) ∧ (∀ i, m i = 0 ∨ m' i = 0) ∧
        (r : ℝ) * (x : ℝ) =
          ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℝ) * ((m i : ℝ) - (m' i : ℝ)) := by
  rcases hx with ⟨r, hr, m₀, m₀', hm₀, hm₀', hq⟩
  let m : Fin k → ℕ := fun i ↦ m₀ i - min (m₀ i) (m₀' i)
  let m' : Fin k → ℕ := fun i ↦ m₀' i - min (m₀ i) (m₀' i)
  refine ⟨r, hr, m, m', le_trans (Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _) hm₀,
    le_trans (Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _) hm₀',
    fun i ↦ by dsimp [m, m']; omega, ?_⟩
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr.1)
  have hq_eq : (r : ℚ) * (x : ℚ) =
      ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m₀ i : ℚ) - (m₀' i : ℚ)) := by
    rw [hq]; field_simp [hr_ne]
  have hq_disj : (r : ℚ) * (x : ℚ) =
      ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) := by
    rw [hq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hZ : ((m i : ℤ) - (m' i : ℤ)) = ((m₀ i : ℤ) - (m₀' i : ℤ)) := by dsimp [m, m']; omega
    rw [show ((m i : ℚ) - (m' i : ℚ)) = ((m₀ i : ℚ) - (m₀' i : ℚ)) from by exact_mod_cast hZ]
  exact_mod_cast hq_disj

private lemma greedyBhSeq_succ_le_add_card_filter {h k : ℕ}
    [DecidablePred (· ∈ greedyBhForbidden h k)] (hh : 1 ≤ h) (B : ℕ) :
    greedyBhSeq h (k + 1) ≤
      B + 1 + ((Finset.Ioc B (h * greedyBhSeq h k)).filter (· ∈ greedyBhForbidden h k)).card := by
  let S := (Finset.Ioc B (h * greedyBhSeq h k)).filter (· ∈ greedyBhForbidden h k)
  by_cases hle : greedyBhSeq h (k + 1) ≤ B + 1; · omega
  have hlt : B + 1 < greedyBhSeq h (k + 1) := by omega
  let T := Finset.Ioc B (greedyBhSeq h (k + 1) - 1)
  have hsub : T ⊆ S := fun x hx ↦ by
    rw [Finset.mem_Ioc] at hx
    have hx_forb : x ∈ greedyBhForbidden h k := by
      apply lt_setMex_imp_mem; rw [← greedyBhSeq_succ_eq_mex hh k]; omega
    obtain ⟨r, hr, m, m', hm, _, _, hrx⟩ := exists_disjoint_rep_of_mem_greedyBhForbidden hx_forb
    have hx_r : (x : ℝ) ≤ (r : ℝ) * (x : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg x) (by exact_mod_cast hr.1)
    have hx_ub : x ≤ h * greedyBhSeq h k := by
      exact_mod_cast le_trans hx_r (hrx.symm ▸ sum_bh_signed_le hh m m' hm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hx.1, hx_ub⟩, hx_forb⟩
  have hcard : T.card ≤ S.card := Finset.card_le_card hsub
  have hT_card : T.card = greedyBhSeq h (k + 1) - 1 - B := Nat.card_Ioc B _
  change greedyBhSeq h (k + 1) ≤ B + 1 + S.card; omega

private lemma sum_range_choose_add_le (M₁ rj : ℕ) {K_sum : ℝ}
    (hbase : ((M₁ + rj + 1 : ℕ) : ℝ) ≤ K_sum) :
    ∑ t ∈ Finset.range (M₁ + 1), ((t + rj).choose rj : ℝ) ≤
      K_sum ^ (rj + 1) / ((rj + 1).factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (rj.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos rj)
  have h1 : ∑ t ∈ Finset.range (M₁ + 1), ((t + rj).choose rj : ℝ) ≤
      (∑ u ∈ Finset.range (M₁ + rj + 1), (u : ℝ) ^ rj) / (rj.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, Finset.sum_mul]
    calc _ ≤ ∑ t ∈ Finset.range (M₁ + 1), ((t + rj : ℕ) : ℝ) ^ rj := Finset.sum_le_sum fun t _ ↦
          (le_div_iff₀ hfac_pos).mp (choose_le_pow_div_factorial (t + rj) rj)
      _ ≤ ∑ u ∈ Finset.range (M₁ + rj + 1), (u : ℝ) ^ rj := by
          conv_rhs => rw [show M₁ + rj + 1 = rj + (M₁ + 1) by omega, Finset.sum_range_add]
          rw [show ∑ t ∈ Finset.range (M₁ + 1), ((t + rj : ℕ) : ℝ) ^ rj =
              ∑ t ∈ Finset.range (M₁ + 1), ((rj + t : ℕ) : ℝ) ^ rj from
            Finset.sum_congr rfl fun t _ ↦ by rw [Nat.add_comm]]
          exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hfac_eq : ((rj + 1 : ℕ) : ℝ) * (rj.factorial : ℝ) = ((rj + 1).factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (Nat.succ_ne_zero rj)
  calc _ ≤ (((M₁ + rj + 1 : ℕ) : ℝ) ^ (rj + 1) / ((rj + 1 : ℕ) : ℝ)) / (rj.factorial : ℝ) :=
        le_trans h1 (div_le_div_of_nonneg_right (sum_range_pow_le (M₁ + rj + 1) rj) (by positivity))
    _ = ((M₁ + rj + 1 : ℕ) : ℝ) ^ (rj + 1) / ((rj + 1).factorial : ℝ) := by rw [div_div, hfac_eq]
    _ ≤ _ := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hbase (rj + 1)) (by positivity)

private lemma card_S₁_sigma_bound {k h M₁ : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    {p K₀ K₁ : ℝ} (hp : 0 ≤ p) (hK₁ : 0 ≤ K₁) (hM₁ : (M₁ : ℝ) ≤ p * (h : ℝ) + K₀)
    (hK_bound : ∀ j : ℕ, j < k → K₀ + ((k - 1 - j : ℕ) : ℝ) + 1 ≤ K₁) :
    (((Finset.range (M₁ + 1)).sigma fun t ↦ disjointBoundedPairs (k - 1) t (h - 1)).card : ℝ) ≤
      (∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * p ^ (k - j) /
          ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) * (h : ℝ) ^ k +
        (∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * ((p + K₁) ^ (k - j) /
            ((j.factorial : ℝ) * ((k - j).factorial : ℝ)))) * (h : ℝ) ^ (k - 1) := by
  have hreal : (((Finset.range (M₁ + 1)).sigma
        fun t ↦ disjointBoundedPairs (k - 1) t (h - 1)).card : ℝ) ≤
      ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * (((h - 1).choose j : ℝ) *
        ∑ t ∈ Finset.range (M₁ + 1), ((t + (k - 1 - j)).choose (k - 1 - j) : ℝ)) := by
    have hnat : ((Finset.range (M₁ + 1)).sigma
          fun t ↦ disjointBoundedPairs (k - 1) t (h - 1)).card ≤
        ∑ j ∈ Finset.range k, (k - 1).choose j * ((h - 1).choose j *
          ∑ t ∈ Finset.range (M₁ + 1), (t + (k - 1 - j)).choose (k - 1 - j)) := by
      rw [Finset.card_sigma]
      calc _ ≤ ∑ t ∈ Finset.range (M₁ + 1), ∑ j ∈ Finset.range k,
              (k - 1).choose j * (h - 1).choose j * (t + (k - 1 - j)).choose (k - 1 - j) :=
            Finset.sum_le_sum fun t _ ↦ by
              simpa [Nat.sub_add_cancel hk] using card_disjointBoundedPairs_le (k - 1) t (h - 1)
        _ = _ := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact_mod_cast hnat
  have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
      ((k - 1).choose j : ℝ) * (((h - 1).choose j : ℝ) *
        ∑ t ∈ Finset.range (M₁ + 1), ((t + (k - 1 - j)).choose (k - 1 - j) : ℝ)) ≤
        ((k - 1).choose j : ℝ) * p ^ (k - j) /
          ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) * (h : ℝ) ^ k +
        ((k - 1).choose j : ℝ) * ((p + K₁) ^ (k - j) /
          ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) * (h : ℝ) ^ (k - 1) := by
    rw [Finset.mem_range] at hj
    let rj : ℕ := k - 1 - j; have hrj1 : rj + 1 = k - j := by omega
    have hch : (((h - 1).choose j : ℝ)) ≤ (h : ℝ) ^ j / (j.factorial : ℝ) :=
      le_trans (choose_le_pow_div_factorial (h - 1) j) (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le h 1) j) (by positivity))
    have hsum_t : ∑ t ∈ Finset.range (M₁ + 1), ((t + rj).choose rj : ℝ) ≤
        (p * (h : ℝ) + K₁) ^ (k - j) / ((k - j).factorial : ℝ) := by
      simpa [hrj1] using sum_range_choose_add_le M₁ rj
        (by have hKb := hK_bound j hj; push_cast; linarith)
    have hpow_split : (h : ℝ) ^ j * (p * (h : ℝ) + K₁) ^ (k - j) ≤
        p ^ (k - j) * (h : ℝ) ^ k + (p + K₁) ^ (k - j) * (h : ℝ) ^ (k - 1) := by
      refine (mul_le_mul_of_nonneg_left (add_pow_sub_pow_le p K₁ hp hK₁ h hh (k - j))
        (pow_nonneg (Nat.cast_nonneg h) j)).trans_eq ?_
      calc (h : ℝ) ^ j * (p ^ (k - j) * (h : ℝ) ^ (k - j) +
              (p + K₁) ^ (k - j) * (h : ℝ) ^ (k - j - 1))
          = p ^ (k - j) * ((h : ℝ) ^ j * (h : ℝ) ^ (k - j)) +
              (p + K₁) ^ (k - j) * ((h : ℝ) ^ j * (h : ℝ) ^ (k - j - 1)) := by ring
        _ = _ := by rw [← pow_add, ← pow_add, show j + (k - j) = k by omega,
            show j + (k - j - 1) = k - 1 by omega]
    have hprod : ((h - 1).choose j : ℝ) * ∑ t ∈ Finset.range (M₁ + 1), ((t + rj).choose rj : ℝ) ≤
        (p ^ (k - j) / ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) * (h : ℝ) ^ k +
        ((p + K₁) ^ (k - j) / ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) * (h : ℝ) ^ (k - 1) :=
      calc _ ≤ ((h : ℝ) ^ j / (j.factorial : ℝ)) *
              ((p * (h : ℝ) + K₁) ^ (k - j) / ((k - j).factorial : ℝ)) :=
            mul_le_mul hch hsum_t (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
        _ = ((h : ℝ) ^ j * (p * (h : ℝ) + K₁) ^ (k - j)) /
              ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) := by ring
        _ ≤ (p ^ (k - j) * (h : ℝ) ^ k + (p + K₁) ^ (k - j) * (h : ℝ) ^ (k - 1)) /
              ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) :=
            div_le_div_of_nonneg_right hpow_split (by positivity)
        _ = _ := by ring
    calc _ ≤ ((k - 1).choose j : ℝ) * _ := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
      _ = _ := by ring
  calc _ ≤ _ := hreal
    _ ≤ ∑ j ∈ Finset.range k, _ := Finset.sum_le_sum fun j hj ↦ hterm j hj
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]

private lemma sum_fin_succ_split {M : Type*} [AddCommMonoid M] {d k : ℕ} (hkd : k = d + 1)
    (f : Fin k → M) :
    ∑ i : Fin k, f i = (∑ i : Fin d, f ⟨i.1, by omega⟩) + f ⟨d, by omega⟩ := by
  subst hkd; exact Fin.sum_univ_castSucc f

private lemma mem_S₂_or_S₁_of_mem_forbidden {k h K₀ : ℕ} {D₁ D₂ : ℝ} (hk : 4 ≤ k) (hh : 1 ≤ h)
    (hD₂ : 0 ≤ D₂) (h_prev : (greedyBhSeq h (k - 1) : ℝ) ≤ D₁ * (h : ℝ) ^ (k - 2))
    (h_curr : (greedyBhSeq h k : ℝ) ≤ greedyBhAlpha k * (h : ℝ) ^ (k - 1) + D₂ * (h : ℝ) ^ (k - 2))
    (hK₀ : (D₂ + D₁) / greedyBhAlpha k ≤ (K₀ : ℝ))
    (hH_r3 : 2 * D₂ ≤ greedyBhAlpha k * (h : ℝ)) (hH_mk0 : D₁ ≤ greedyBhBeta k * (h : ℝ))
    {x : ℕ} (hxB : Nat.floor (greedyBhBeta k * (h : ℝ) ^ k) < x)
    (hxF : x ∈ greedyBhForbidden h k) :
    x ∈ Finset.Ioc (Nat.floor (greedyBhBeta k * (h : ℝ) ^ k))
      (Nat.floor (greedyBhBeta k * (h : ℝ) ^ k) + 1 +
        Nat.floor ((D₂ / 2) * (h : ℝ) ^ (k - 1))) ∨
    x ∈ ((Finset.range (Nat.floor ((1 - greedyBhBeta k / greedyBhAlpha k) * (h : ℝ) +
        (K₀ : ℝ)) + 1)).sigma fun t ↦ disjointBoundedPairs (k - 1) t (h - 1)).image
      (fun ⟨t, (n, n')⟩ ↦ ((h - t : ℤ) * (greedyBhSeq h k : ℤ) +
        ∑ i : Fin (k - 1), ((n i : ℤ) - (n' i : ℤ)) * (greedyBhSeq h (i.1 + 1) : ℤ)).toNat) := by
  let α : ℝ := greedyBhAlpha k; let β : ℝ := greedyBhBeta k
  have hα_pos : 0 < α := greedyBhAlpha_pos (by omega)
  have hβ_bounds := greedyBhBeta_bounds hk
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hx_gt_β : β * (h : ℝ) ^ k < (x : ℝ) := Nat.lt_of_floor_lt hxB
  obtain ⟨r, hr, m, m', hm_sum, hm'_sum, hdisj, hrx_eq⟩ :=
    exists_disjoint_rep_of_mem_greedyBhForbidden hxF
  have hk_pow : (h : ℝ) ^ k = (h : ℝ) * (h : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
  have hk_pow2 : (h : ℝ) * (h : ℝ) ^ (k - 2) = (h : ℝ) ^ (k - 1) := by
    conv_rhs => rw [show k - 1 = 1 + (k - 2) by omega, pow_add, pow_one]
  have hrx_ub : (r : ℝ) * (x : ℝ) ≤ (h : ℝ) * (greedyBhSeq h k : ℝ) :=
    hrx_eq ▸ sum_bh_signed_le hh m m' hm_sum
  have h_curr_h : (h : ℝ) * (greedyBhSeq h k : ℝ) ≤ α * (h : ℝ) ^ k + D₂ * (h : ℝ) ^ (k - 1) := by
    calc _ ≤ (h : ℝ) * (α * (h : ℝ) ^ (k - 1) + D₂ * (h : ℝ) ^ (k - 2)) :=
          mul_le_mul_of_nonneg_left h_curr (Nat.cast_nonneg h)
      _ = α * ((h : ℝ) * (h : ℝ) ^ (k - 1)) + D₂ * ((h : ℝ) * (h : ℝ) ^ (k - 2)) := by ring
      _ = _ := by rw [← hk_pow, hk_pow2]
  rcases lt_trichotomy r 2 with hr_lt2 | rfl | hr_gt2
  · have hr1 : r = 1 := by have := hr.1; omega
    subst hr1; right; rw [Finset.mem_image]
    let d : ℕ := k - 1; have hkd : k = d + 1 := by omega
    let mk : ℕ := m ⟨d, by omega⟩; let m'k : ℕ := m' ⟨d, by omega⟩
    let n : Fin d → ℕ := fun i ↦ m ⟨i.1, by omega⟩; let n' : Fin d → ℕ := fun i ↦ m' ⟨i.1, by omega⟩
    have hsum_m_split := sum_fin_succ_split hkd m; have hsum_m'_split := sum_fin_succ_split hkd m'
    have hx_split : (x : ℝ) = ((mk : ℝ) - (m'k : ℝ)) * (greedyBhSeq h k : ℝ) +
        ∑ i : Fin d, (greedyBhSeq h (i.1 + 1) : ℝ) * ((n i : ℝ) - (n' i : ℝ)) := by
      have h1 : (x : ℝ) = ∑ i : Fin k, (greedyBhSeq h (i.1 + 1) : ℝ) *
          ((m i : ℝ) - (m' i : ℝ)) := by simpa using hrx_eq
      rw [h1, sum_fin_succ_split hkd]; simp only [d, Nat.sub_add_cancel (by omega : 1 ≤ k)]; ring
    have h_prefix_sum_le := sum_bh_signed_le hh n n'
      (by change ∑ i : Fin d, m ⟨i.1, by omega⟩ ≤ h; omega)
    have h_d_bound : (h : ℝ) * (greedyBhSeq h (k - 1) : ℝ) ≤ D₁ * (h : ℝ) ^ (k - 1) :=
      (mul_le_mul_of_nonneg_left h_prev (Nat.cast_nonneg h)).trans_eq (by rw [← hk_pow2]; ring)
    have hmk_pos : 1 ≤ mk := by
      by_contra hmk0; have hmk_eq : mk = 0 := by omega
      have hx_le_d : (x : ℝ) ≤ (h : ℝ) * (greedyBhSeq h d : ℝ) := by
        have hm'k_nonpos : (0 : ℝ) - (m'k : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_nonneg m'k)
        rw [hx_split, hmk_eq, Nat.cast_zero]
        linarith [mul_nonpos_of_nonpos_of_nonneg hm'k_nonpos (Nat.cast_nonneg (greedyBhSeq h k))]
      have hlt' : β * (h : ℝ) * (h : ℝ) ^ (k - 1) < D₁ * (h : ℝ) ^ (k - 1) := by
        calc _ = β * (h : ℝ) ^ k := by rw [hk_pow]; ring
          _ < (x : ℝ) := hx_gt_β
          _ ≤ _ := le_trans hx_le_d h_d_bound
      linarith [(mul_lt_mul_iff_left₀ (pow_pos hh_pos (k - 1))).mp hlt']
    have hm'k0 : m'k = 0 := (hdisj ⟨d, by omega⟩).resolve_left (by omega)
    have hmk_le : mk ≤ h := by have := hsum_m_split; change _ = _ + mk at this; omega
    have hx_ub_mk : (x : ℝ) ≤ (mk : ℝ) * α * (h : ℝ) ^ (k - 1) + (D₂ + D₁) * (h : ℝ) ^ (k - 1) := by
      have hx_ub1 : (x : ℝ) ≤ (mk : ℝ) * (greedyBhSeq h k : ℝ) +
          (h : ℝ) * (greedyBhSeq h (k - 1) : ℝ) := by
        rw [hx_split, hm'k0]; simp only [Nat.cast_zero, sub_zero]; linarith
      have hmk_D₂ : (mk : ℝ) * (D₂ * (h : ℝ) ^ (k - 2)) ≤ D₂ * (h : ℝ) ^ (k - 1) :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hmk_le : (mk : ℝ) ≤ (h : ℝ))
          (by positivity)).trans_eq (by rw [← hk_pow2]; ring)
      linarith [mul_le_mul_of_nonneg_left h_curr (Nat.cast_nonneg mk)]
    let t : ℕ := h - mk; let M₁ := Nat.floor ((1 - β / α) * (h : ℝ) + (K₀ : ℝ))
    have ht_real : (t : ℝ) = (h : ℝ) - (mk : ℝ) := by
      exact_mod_cast (show (t : ℤ) = (h : ℤ) - (mk : ℤ) by omega)
    have ht_le_M₁ : t ≤ M₁ := by
      have hlt_mk : β * (h : ℝ) * (h : ℝ) ^ (k - 1) <
          ((mk : ℝ) * α + (D₂ + D₁)) * (h : ℝ) ^ (k - 1) := by
        calc _ = β * (h : ℝ) ^ k := by rw [hk_pow]; ring
          _ < (x : ℝ) := hx_gt_β
          _ ≤ _ := by linarith
      have hlt1 := (mul_lt_mul_iff_left₀ (pow_pos hh_pos (k - 1))).mp hlt_mk
      have hK₀_mul : D₂ + D₁ ≤ α * (K₀ : ℝ) := ((div_le_iff₀ hα_pos).mp hK₀).trans_eq (mul_comm _ _)
      have h_eq : α * ((1 - β / α) * (h : ℝ) + (K₀ : ℝ) - (t : ℝ)) =
          (mk : ℝ) * α - β * (h : ℝ) + α * (K₀ : ℝ) := by
        rw [ht_real]; field_simp [hα_pos.ne']; ring
      have ht_lt : (t : ℝ) < (1 - β / α) * (h : ℝ) + (K₀ : ℝ) :=
        sub_pos.mp ((mul_pos_iff_of_pos_left hα_pos).mp (by linarith))
      by_contra hnot
      have hM1 : (M₁ : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (show M₁ + 1 ≤ t by omega)
      linarith [Nat.lt_floor_add_one ((1 - β / α) * (h : ℝ) + (K₀ : ℝ))]
    refine ⟨⟨t, (n, n')⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht_le_M₁),
        ?_⟩, ?_⟩
    · simp only [disjointBoundedPairs, Finset.mem_filter, Finset.mem_product, mem_nonnegTuples_iff]
      exact ⟨⟨by change ∑ i : Fin d, m ⟨i.1, by omega⟩ ≤ t; omega,
        by change ∑ i : Fin d, m' ⟨i.1, by omega⟩ ≤ h - 1; omega⟩,
        fun i ↦ hdisj ⟨i.1, by omega⟩⟩
    · have hht : (h : ℝ) - (t : ℝ) = (mk : ℝ) := by linarith [ht_real]
      have hx_z : (x : ℤ) = (h - t : ℤ) * (greedyBhSeq h k : ℤ) +
          ∑ i : Fin d, ((n i : ℤ) - (n' i : ℤ)) * (greedyBhSeq h (i.1 + 1) : ℤ) := by
        have hx_r : ((x : ℤ) : ℝ) = (((h - t : ℤ) * (greedyBhSeq h k : ℤ) + ∑ i : Fin d,
            ((n i : ℤ) - (n' i : ℤ)) * (greedyBhSeq h (i.1 + 1) : ℤ) : ℤ) : ℝ) := by
          push_cast; rw [hx_split, hm'k0, hht]; simp only [Nat.cast_zero, sub_zero]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        exact_mod_cast hx_r
      dsimp; rw [← hx_z]; exact Int.toNat_natCast x
  · left; rw [Finset.mem_Ioc]; refine ⟨hxB, ?_⟩
    have h2x : (2 : ℝ) * (x : ℝ) ≤ α * (h : ℝ) ^ k + D₂ * (h : ℝ) ^ (k - 1) := by
      exact_mod_cast hrx_ub.trans h_curr_h
    have hx_le_r2 : (x : ℝ) ≤ β * (h : ℝ) ^ k + (D₂ / 2) * (h : ℝ) ^ (k - 1) := by
      linarith [mul_le_mul_of_nonneg_right (by linarith [hβ_bounds.1] : α ≤ 2 * β)
        (by positivity : 0 ≤ (h : ℝ) ^ k)]
    have hlt_B : (x : ℝ) < ((Nat.floor (β * (h : ℝ) ^ k) + 1 +
        Nat.floor ((D₂ / 2) * (h : ℝ) ^ (k - 1)) : ℕ) : ℝ) + 1 := by
      push_cast; linarith [Nat.lt_floor_add_one (β * (h : ℝ) ^ k),
        Nat.lt_floor_add_one ((D₂ / 2) * (h : ℝ) ^ (k - 1))]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt_B)
  · exfalso
    have h2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hr_gt2 : (3 : ℝ) ≤ r)
      (Nat.cast_nonneg x)
    have hpow := mul_le_mul_of_nonneg_right (by linarith [hβ_bounds.1] : (3 / 2 : ℝ) * α ≤ 3 * β)
      (by positivity : 0 ≤ (h : ℝ) ^ k)
    have hα2 : ((α / 2) * (h : ℝ)) * (h : ℝ) ^ (k - 1) < D₂ * (h : ℝ) ^ (k - 1) := by
      rw [mul_assoc (α / 2), ← hk_pow]; linarith
    linarith [(mul_lt_mul_iff_left₀ (pow_pos hh_pos (k - 1))).mp hα2]

private lemma greedyBhSeq_upper_bound_step {k : ℕ} (hk : 4 ≤ k)
    (h_prev : ∃ C₁ : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBhSeq h (k - 1) : ℝ) ≤ greedyBhAlpha (k - 1) * (h : ℝ) ^ (k - 2) +
        C₁ * (h : ℝ) ^ (k - 3))
    (h_curr : ∃ C₂ : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBhSeq h k : ℝ) ≤ greedyBhAlpha k * (h : ℝ) ^ (k - 1) + C₂ * (h : ℝ) ^ (k - 2)) :
    ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBhSeq h (k + 1) : ℝ) ≤
        greedyBhAlpha (k + 1) * (h : ℝ) ^ k + C * (h : ℝ) ^ (k - 1) := by
  classical
  obtain ⟨C₁, hC₁⟩ := h_prev; obtain ⟨C₂, hC₂⟩ := h_curr
  let D₁ : ℝ := max (greedyBhAlpha (k - 1) + |C₁|) 0; let D₂ : ℝ := max C₂ 0
  have hD₂_nn : 0 ≤ D₂ := le_max_right _ _
  have h_prev_D (h : ℕ) (hh : 1 ≤ h) : (greedyBhSeq h (k - 1) : ℝ) ≤ D₁ * (h : ℝ) ^ (k - 2) := by
    have hc1 : C₁ * (h : ℝ) ^ (k - 3) ≤ |C₁| * (h : ℝ) ^ (k - 2) := mul_le_mul (le_abs_self C₁)
      (pow_le_pow_right₀ (by exact_mod_cast hh) (by omega)) (by positivity) (abs_nonneg C₁)
    linarith [hC₁ h hh, mul_le_mul_of_nonneg_right (le_max_left (greedyBhAlpha (k - 1) + |C₁|) 0)
      (by positivity : 0 ≤ (h : ℝ) ^ (k - 2))]
  have h_curr_D (h : ℕ) (hh : 1 ≤ h) :
      (greedyBhSeq h k : ℝ) ≤ greedyBhAlpha k * (h : ℝ) ^ (k - 1) + D₂ * (h : ℝ) ^ (k - 2) := by
    linarith [hC₂ h hh, mul_le_mul_of_nonneg_right (le_max_left C₂ 0)
      (by positivity : 0 ≤ (h : ℝ) ^ (k - 2))]
  let α : ℝ := greedyBhAlpha k; let β : ℝ := greedyBhBeta k; let α' : ℝ := greedyBhAlpha (k + 1)
  have hα_pos : 0 < α := greedyBhAlpha_pos (by omega)
  have hβ_bounds := greedyBhBeta_bounds hk
  have hβ_pos : 0 < β := by linarith [hβ_bounds.1]
  have hp_nn : 0 ≤ 1 - β / α := sub_nonneg.mpr ((div_le_one hα_pos).mpr hβ_bounds.2)
  let K₀ : ℕ := Nat.ceil ((D₂ + D₁) / α)
  have hK₀ : (D₂ + D₁) / α ≤ (K₀ : ℝ) := Nat.le_ceil _
  let K₁ : ℝ := (K₀ : ℝ) + (k : ℝ) + 1
  let C_sum : ℝ := ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) *
    ((1 - β / α + K₁) ^ (k - j) / ((j.factorial : ℝ) * ((k - j).factorial : ℝ)))
  let C_large : ℝ := 2 + D₂ / 2 + C_sum
  let H₀ : ℕ := max 1 (max (Nat.ceil (2 * D₂ / α)) (Nat.ceil (D₁ / β)))
  have hH₀_large : ∀ h : ℕ, H₀ ≤ h →
      (greedyBhSeq h (k + 1) : ℝ) ≤ α' * (h : ℝ) ^ k + C_large * (h : ℝ) ^ (k - 1) := by
    intro h hhH; have hh : 1 ≤ h := le_trans (le_max_left _ _) hhH
    have hH_r3 : 2 * D₂ ≤ α * (h : ℝ) := ((div_le_iff₀ hα_pos).mp ((Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hhH))).trans_eq
      (mul_comm _ _)
    have hH_mk0 : D₁ ≤ β * (h : ℝ) := ((div_le_iff₀ hβ_pos).mp ((Nat.le_ceil _).trans (by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hhH))).trans_eq
      (mul_comm _ _)
    let B : ℕ := Nat.floor (β * (h : ℝ) ^ k)
    let S := (Finset.Ioc B (h * greedyBhSeq h k)).filter (· ∈ greedyBhForbidden h k)
    have hB_le : (B : ℝ) ≤ β * (h : ℝ) ^ k := Nat.floor_le (by positivity)
    have heng_r : (greedyBhSeq h (k + 1) : ℝ) ≤ (B : ℝ) + 1 + (S.card : ℝ) := by
      exact_mod_cast greedyBhSeq_succ_le_add_card_filter (k := k) hh B
    let M₂ : ℕ := Nat.floor ((D₂ / 2) * (h : ℝ) ^ (k - 1)); let S₂ := Finset.Ioc B (B + 1 + M₂)
    let M₁ : ℕ := Nat.floor ((1 - β / α) * (h : ℝ) + (K₀ : ℝ))
    let S₁ := ((Finset.range (M₁ + 1)).sigma fun t ↦ disjointBoundedPairs (k - 1) t (h - 1)).image
      (fun ⟨t, (n, n')⟩ ↦ ((h - t : ℤ) * (greedyBhSeq h k : ℤ) +
        ∑ i : Fin (k - 1), ((n i : ℤ) - (n' i : ℤ)) * (greedyBhSeq h (i.1 + 1) : ℤ)).toNat)
    have hS_sub : S ⊆ S₂ ∪ S₁ := fun x hx ↦ by
      rw [Finset.mem_filter, Finset.mem_Ioc] at hx
      exact Finset.mem_union.mpr (mem_S₂_or_S₁_of_mem_forbidden hk hh hD₂_nn
        (h_prev_D h hh) (h_curr_D h hh) hK₀ hH_r3 hH_mk0 hx.1.1 hx.2)
    have hS₂_card : (S₂.card : ℝ) ≤ 1 + (D₂ / 2) * (h : ℝ) ^ (k - 1) := by
      have hc : S₂.card = 1 + M₂ := by dsimp [S₂]; rw [Nat.card_Ioc]; omega
      rw [hc]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ (D₂ / 2) * (h : ℝ) ^ (k - 1))]
    have hS₁_card : (S₁.card : ℝ) ≤
        (∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * (1 - β / α) ^ (k - j) /
            ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) * (h : ℝ) ^ k +
          C_sum * (h : ℝ) ^ (k - 1) := by
      refine le_trans (by exact_mod_cast Finset.card_image_le)
        (card_S₁_sigma_bound (by omega) hh hp_nn (by positivity)
          (Nat.floor_le (by positivity)) fun j hj ↦ ?_)
      have hj_r : ((k - 1 - j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 - j ≤ k)
      dsimp [K₁]; linarith
    have hS_card : (S.card : ℝ) ≤ (S₂.card : ℝ) + (S₁.card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hS_sub) (Finset.card_union_le S₂ S₁)
    have h2_le : (2 : ℝ) ≤ 2 * (h : ℝ) ^ (k - 1) := by
      linarith [one_le_pow₀ (by exact_mod_cast hh : (1 : ℝ) ≤ (h : ℝ)) (n := k - 1)]
    have hcons : β + ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * (1 - β / α) ^ (k - j) /
        ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) ≤ α' := greedyBhAlpha_constraint hk
    have hlead_le := mul_le_mul_of_nonneg_right hcons (by positivity : 0 ≤ (h : ℝ) ^ k)
    rw [add_mul] at hlead_le
    have hC_expand : C_large * (h : ℝ) ^ (k - 1) =
        2 * (h : ℝ) ^ (k - 1) + (D₂ / 2) * (h : ℝ) ^ (k - 1) + C_sum * (h : ℝ) ^ (k - 1) := by
      dsimp [C_large]; ring
    linarith
  let M_nat : ℕ := (Finset.Ico 1 H₀).sup (fun n ↦ greedyBhSeq n (k + 1))
  refine ⟨max C_large (M_nat : ℝ), fun h hh ↦ ?_⟩
  rcases lt_or_ge h H₀ with hlt | hge
  · have hle_M : (greedyBhSeq h (k + 1) : ℝ) ≤ (M_nat : ℝ) := Nat.cast_le.mpr
      (Finset.le_sup (f := fun n ↦ greedyBhSeq n (k + 1)) (Finset.mem_Ico.mpr ⟨hh, hlt⟩))
    have h1 : (1 : ℝ) ≤ (h : ℝ) ^ (k - 1) := one_le_pow₀ (by exact_mod_cast hh)
    have hM_nn : (0 : ℝ) ≤ (M_nat : ℝ) := Nat.cast_nonneg M_nat
    linarith [le_mul_of_one_le_right hM_nn h1,
      mul_nonneg (greedyBhAlpha_pos (by omega : 1 ≤ k + 1)).le (by positivity : 0 ≤ (h : ℝ) ^ k),
      mul_le_mul_of_nonneg_right (le_max_right C_large (M_nat : ℝ))
        (by positivity : 0 ≤ (h : ℝ) ^ (k - 1))]
  · linarith [hH₀_large h hge, mul_le_mul_of_nonneg_right (le_max_left C_large (M_nat : ℝ))
      (by positivity : 0 ≤ (h : ℝ) ^ (k - 1))]

private theorem greedyBhSeq_upper_bound_of_base
    (h3 : ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h → (greedyBhSeq h 3 : ℝ) ≤ (h : ℝ) ^ 2 + C * (h : ℝ))
    (h4 : ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBhSeq h 4 : ℝ) ≤ (1 / 2 : ℝ) * (h : ℝ) ^ 3 + C * (h : ℝ) ^ 2)
    {k : ℕ} (hk : 4 ≤ k) :
    ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBhSeq h k : ℝ) ≤ greedyBhAlpha k * (h : ℝ) ^ (k - 1) + C * (h : ℝ) ^ (k - 2) := by
  have hpair : ∀ m : ℕ, 4 ≤ m →
      (∃ C : ℝ, ∀ h : ℕ, 1 ≤ h → (greedyBhSeq h (m - 1) : ℝ) ≤
          greedyBhAlpha (m - 1) * (h : ℝ) ^ (m - 2) + C * (h : ℝ) ^ (m - 3)) ∧
      (∃ C : ℝ, ∀ h : ℕ, 1 ≤ h → (greedyBhSeq h m : ℝ) ≤
          greedyBhAlpha m * (h : ℝ) ^ (m - 1) + C * (h : ℝ) ^ (m - 2)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨by simpa using h3, by simpa using h4⟩
    | succ m hm ih => exact ⟨ih.2, greedyBhSeq_upper_bound_step hm ih.1 ih.2⟩
  exact (hpair k hk).2

/-- For every $k \ge 4$ (and in particular every $k \ge 5$), the $k$-th positive element of the
greedy $B_h$-set satisfies $\gamma_k(h) \le \alpha_k h^{k-1} + O_k(h^{k-2})$ as $h \to \infty$,
where $\alpha_k = \mathrm{greedyBhAlpha}(k)$. -/
theorem greedyBhSeq_upper_bound {k : ℕ} (hk : 4 ≤ k) :
    ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBhSeq h k : ℝ) ≤ greedyBhAlpha k * (h : ℝ) ^ (k - 1) + C * (h : ℝ) ^ (k - 2) := by
  refine greedyBhSeq_upper_bound_of_base ?_ ?_ hk
  · refine ⟨2, fun h hh ↦ ?_⟩
    rw [greedyBhSeq_three hh]
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    push_cast; nlinarith
  · refine ⟨4, fun h hh ↦ ?_⟩
    rw [greedyBhSeq_four hh]
    have hd1 : (((h + 3) / 2 : ℕ) : ℝ) ≤ ((h : ℝ) + 3) / 2 := by
      have : 2 * ((h + 3) / 2) ≤ h + 3 := Nat.mul_div_le (h + 3) 2
      have hcast : (2 : ℝ) * (((h + 3) / 2 : ℕ) : ℝ) ≤ (h : ℝ) + 3 := by exact_mod_cast this
      linarith
    have hd2 : (((3 * h + 2) / 2 : ℕ) : ℝ) ≤ (3 * (h : ℝ) + 2) / 2 := by
      have : 2 * ((3 * h + 2) / 2) ≤ 3 * h + 2 := Nat.mul_div_le (3 * h + 2) 2
      have hcast : (2 : ℝ) * (((3 * h + 2) / 2 : ℕ) : ℝ) ≤ 3 * (h : ℝ) + 2 := by
        exact_mod_cast this
      linarith
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hd1 (sq_nonneg (h : ℝ))]

/-- Abstract specialization of `\label{thm:upper bound}` at $k = 5$ (`main.tex` line 90):
$\gamma_5(h) \le 0.467214 h^4 + O(h^3)$ for all $h \ge 1$. -/
theorem greedyBhSeq_upper_bound_five :
    ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBhSeq h 5 : ℝ) ≤ (467214 / 1000000 : ℝ) * (h : ℝ) ^ 4 + C * (h : ℝ) ^ 3 := by
  simpa using greedyBhSeq_upper_bound (k := 5) (by decide)

/-- Landau `Asymptotics.IsBigO` formulation of `\label{thm:upper bound}` (`main.tex` lines
135–140): for every $k \ge 4$, there exists $E_k(h) = O_k(h^{k-2})$ as $h \to \infty$ such that
$\gamma_k(h) \le \alpha_k h^{k-1} + E_k(h)$ for all $h \ge 1$. -/
theorem greedyBhSeq_upper_bound_isBigO {k : ℕ} (hk : 4 ≤ k) :
    ∃ E : ℕ → ℝ, Asymptotics.IsBigO Filter.atTop E (fun h : ℕ ↦ (h : ℝ) ^ (k - 2)) ∧
      ∀ h : ℕ, 1 ≤ h → (greedyBhSeq h k : ℝ) ≤ greedyBhAlpha k * (h : ℝ) ^ (k - 1) + E h := by
  obtain ⟨C, hC⟩ := greedyBhSeq_upper_bound hk
  refine ⟨fun h ↦ C * (h : ℝ) ^ (k - 2), ?_, hC⟩
  exact Asymptotics.IsBigO.of_bound |C| (Filter.Eventually.of_forall fun h ↦
    le_of_eq (by rw [norm_mul, Real.norm_eq_abs C]))

end InductiveUpperBound

section DecayBounds

private lemma two_mul_le_two_pow {m : ℕ} (hm : 1 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => calc 2 * (m + 1) = 2 * m + 2 := by ring
      _ ≤ 2 ^ m + 2 ^ m := add_le_add ih (by linarith)
      _ = _ := by ring

/-- Central-binomial upper bound on $\alpha_{k+1}$ for $k \ge 7$ (`main.tex` lines 503–504):
$\alpha_{k+1} \le \frac{\alpha_k}{2} + \frac{1}{2k \cdot k!} \binom{2k}{k}$. -/
theorem greedyBhAlpha_succ_le_centralBinom {k : ℕ} (hk : 7 ≤ k) :
    greedyBhAlpha (k + 1) ≤
      greedyBhAlpha k / 2 + ((2 * k).choose k : ℝ) / (2 * (k : ℝ) * (k.factorial : ℝ)) := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
      ((k - 1).choose j : ℝ) * (k.choose j : ℝ) * (2 : ℝ) ^ j / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤
        (k.choose j : ℝ) ^ 2 / (2 * (k : ℝ) * (k.factorial : ℝ)) := by
    rw [Finset.mem_range] at hj
    have hkj_nat : k * (k - 1).choose j = (k - j) * k.choose j := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (n := k - 1) (k := j) (by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (n := k) (k := j) (by omega)
      have hkf : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
      have hkjf : (k - j) * (k - 1 - j).factorial = (k - j).factorial := by
        rw [← show k - j - 1 = k - 1 - j by omega]; exact Nat.mul_factorial_pred (by omega)
      exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < j.factorial * (k - 1 - j).factorial)
        (by calc _ = k * ((k - 1).choose j * j.factorial * (k - 1 - j).factorial) := by ring
          _ = k.choose j * j.factorial * ((k - j) * (k - 1 - j).factorial) := by
              rw [h1, hkf, ← h2, hkjf]
          _ = _ := by ring)
    have hpow2_r : 2 * ((k - j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k - j) := by
      exact_mod_cast two_mul_le_two_pow (by omega)
    have hkj_r : (k : ℝ) * ((k - 1).choose j : ℝ) = ((k - j : ℕ) : ℝ) * (k.choose j : ℝ) := by
      exact_mod_cast hkj_nat
    have hprod_le :
        2 * (k : ℝ) * ((k - 1).choose j : ℝ) ≤ (2 : ℝ) ^ (k - j) * (k.choose j : ℝ) := by
      rw [mul_assoc 2 (k : ℝ), hkj_r, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hpow2_r (Nat.cast_nonneg _)
    have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hj.le]
    refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_; rw [h2k]
    calc _ = (2 * (k : ℝ) * ((k - 1).choose j : ℝ)) *
            ((k.choose j : ℝ) * (2 : ℝ) ^ j * (k.factorial : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = _ := by ring
  have hstep_le : greedyBhAlphaStep k ≤
      ((2 * k).choose k : ℝ) / (2 * (k : ℝ) * (k.factorial : ℝ)) := by
    rw [greedyBhAlphaStep_def]
    calc _ = ∑ j ∈ Finset.range k, ((k - 1).choose j : ℝ) * (k.choose j : ℝ) * (2 : ℝ) ^ j /
              ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) ^ 2 / (2 * (k : ℝ) * (k.factorial : ℝ)) :=
          le_trans (Finset.sum_le_sum fun j hj ↦ hterm j hj) (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.le_succ k)) fun _ _ _ ↦ by positivity)
      _ = _ := by simp only [div_eq_mul_inv, ← Finset.sum_mul]; congr 1
                  exact_mod_cast Nat.sum_range_choose_sq k
  linarith [greedyBhAlpha_succ_of_seven_le hk]

/-- Exponential-factorial upper bound on $\alpha_{k+1}$ for $k \ge 7$ (`main.tex` line 505):
$\alpha_{k+1} \le \frac{\alpha_k}{2} + \frac{4^k}{2k \cdot k!}$. -/
theorem greedyBhAlpha_succ_le_four_pow {k : ℕ} (hk : 7 ≤ k) :
    greedyBhAlpha (k + 1) ≤
      greedyBhAlpha k / 2 + (4 : ℝ) ^ k / (2 * (k : ℝ) * (k.factorial : ℝ)) := by
  have hcb_nat : (2 * k).choose k ≤ 2 ^ (2 * k) :=
    (Finset.single_le_sum (f := fun m ↦ (2 * k).choose m) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose (2 * k))
  have hcb_r : ((2 * k).choose k : ℝ) ≤ (4 : ℝ) ^ k := by
    have h4 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
    exact h4 ▸ (by exact_mod_cast hcb_nat : ((2 * k).choose k : ℝ) ≤ (2 : ℝ) ^ (2 * k))
  linarith [greedyBhAlpha_succ_le_centralBinom hk,
    div_le_div_of_nonneg_right hcb_r (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) * (k.factorial : ℝ))]

/-- Successive step monotonicity of `greedyBhAlpha` (`main.tex` line 379):
$\alpha_{k+1} \le \alpha_k$ for all $k \ge 1$. -/
theorem greedyBhAlpha_succ_le {k : ℕ} (hk : 1 ≤ k) :
    greedyBhAlpha (k + 1) ≤ greedyBhAlpha k := by
  rcases lt_or_ge k 7 with hlt7 | hge7
  · interval_cases k <;> norm_num
  · have hcb := greedyBhAlpha_succ_le_centralBinom hge7
    have h2k := two_pow_mul_greedyBhAlpha_ge hge7
    have hcb_eq : ((2 * k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) =
        ((2 * k).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
      rw [show 2 * k - k = k by omega] at h
      exact_mod_cast h
    have hcb_div : ((2 * k).choose k : ℝ) / (2 * (k : ℝ) * (k.factorial : ℝ)) =
        ((2 * k).factorial : ℝ) / (2 * (k : ℝ) * (k.factorial : ℝ) ^ 3) := by
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [← hcb_eq]
      field_simp [hfac_ne]
    have hb_le : (2 : ℝ) ^ k * ((2 * k).factorial : ℝ) / ((k : ℝ) * (k.factorial : ℝ) ^ 3) ≤
        (2 : ℝ) ^ 7 * greedyBhAlpha 7 := by
      clear hk hcb h2k hcb_eq hcb_div
      have hb7 : (2 : ℝ) ^ 7 * ((14 : ℕ).factorial : ℝ) /
          ((7 : ℝ) * ((7 : ℕ).factorial : ℝ) ^ 3) ≤ (2 : ℝ) ^ 7 * greedyBhAlpha 7 := by
        norm_num [Nat.factorial_succ, Nat.factorial_zero]
      refine le_trans ?_ hb7
      induction k, hge7 using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        refine le_trans ?_ ih
        have h2m : ((2 * (m + 1)).factorial : ℝ) =
            ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hm_fac : ((m + 1).factorial : ℝ) ^ 3 =
            ((m + 1 : ℕ) : ℝ) ^ 3 * (m.factorial : ℝ) ^ 3 := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
        rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, pow_one, h2m, hm_fac]
        have hpoly : 2 * ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * (m : ℝ) ≤
            ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 3 := by
          have hm7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hpos_diff : 0 ≤ ((m : ℝ) + 1) *
              (((m : ℝ) - 7) * ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 13) + 92) :=
            mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) (by positivity))
              (by positivity))
          push_cast
          linarith [show ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ 3 -
              2 * (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * (m : ℝ) =
              ((m : ℝ) + 1) * (((m : ℝ) - 7) * ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 13) + 92) by ring]
        calc (2 : ℝ) ^ m * 2 * (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) *
                ((2 * m).factorial : ℝ)) * ((m : ℝ) * (m.factorial : ℝ) ^ 3)
            = (2 * ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * (m : ℝ)) *
                ((2 : ℝ) ^ m * ((2 * m).factorial : ℝ) * (m.factorial : ℝ) ^ 3) := by ring
          _ ≤ (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 3) *
                ((2 : ℝ) ^ m * ((2 * m).factorial : ℝ) * (m.factorial : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right hpoly (by positivity)
          _ = (2 : ℝ) ^ m * ((2 * m).factorial : ℝ) *
                (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 3 * (m.factorial : ℝ) ^ 3)) := by ring
    have hle_half : ((2 * k).choose k : ℝ) / (2 * (k : ℝ) * (k.factorial : ℝ)) ≤
        greedyBhAlpha k / 2 := by
      rw [hcb_div]
      have hmul : (2 : ℝ) ^ (k + 1) *
          (((2 * k).factorial : ℝ) / (2 * (k : ℝ) * (k.factorial : ℝ) ^ 3)) ≤
          (2 : ℝ) ^ (k + 1) * (greedyBhAlpha k / 2) := by
        have hlhs : (2 : ℝ) ^ (k + 1) *
            (((2 * k).factorial : ℝ) / (2 * (k : ℝ) * (k.factorial : ℝ) ^ 3)) =
            (2 : ℝ) ^ k * ((2 * k).factorial : ℝ) / ((k : ℝ) * (k.factorial : ℝ) ^ 3) := by
          rw [pow_add, pow_one]; ring
        have hrhs : (2 : ℝ) ^ (k + 1) * (greedyBhAlpha k / 2) =
            (2 : ℝ) ^ k * greedyBhAlpha k := by
          rw [pow_add, pow_one]; ring
        linarith
      exact le_of_mul_le_mul_left hmul (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))
    linarith

/-- Nonincreasing property of $\alpha_k$ for $k \ge 1$ (`main.tex` line 379):
`AntitoneOn greedyBhAlpha (Set.Ici 1)`. -/
theorem greedyBhAlpha_antitone : AntitoneOn greedyBhAlpha (Set.Ici 1) := by
  intro m hm n hn hmn
  clear hn
  rw [Set.mem_Ici] at hm
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih => exact (greedyBhAlpha_succ_le (le_trans hm hmk)).trans ih

/-- Strict lower bound showing that for every $k \ge 7$ and every admissible threshold
$\beta \in [\alpha_k / 2, \alpha_k]$, the left-hand side of constraint `\eqref{eq:constraint}`
(`main.tex` line 463) is strictly larger than the standalone sum `greedyBhAlphaStep k` displayed
without $\alpha_k / 2$ on `main.tex` lines 90 and 137. -/
theorem greedyBhAlphaStep_lt_constraint_lhs {k : ℕ} (hk : 7 ≤ k) {β : ℝ}
    (hβ_lo : greedyBhAlpha k / 2 ≤ β) (hβ_hi : β ≤ greedyBhAlpha k) :
    greedyBhAlphaStep k <
      β + ∑ j ∈ Finset.range k,
        ((k - 1).choose j : ℝ) * (1 - β / greedyBhAlpha k) ^ (k - j) /
          ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) := by
  have hpos : 0 < greedyBhAlpha k := greedyBhAlpha_pos (by omega)
  have hstep_le : greedyBhAlphaStep k ≤ greedyBhAlpha k / 2 := by
    linarith [greedyBhAlpha_succ_le (by omega : 1 ≤ k), greedyBhAlpha_succ_of_seven_le hk]
  rcases lt_or_eq_of_le hβ_lo with hβ_gt | hβ_eq
  · have h1_nn : 0 ≤ 1 - β / greedyBhAlpha k :=
      sub_nonneg.mpr ((div_le_one hpos).mpr hβ_hi)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k,
        ((k - 1).choose j : ℝ) * (1 - β / greedyBhAlpha k) ^ (k - j) /
          ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  · rw [← hβ_eq]
    have hratio : 1 - (greedyBhAlpha k / 2) / greedyBhAlpha k = (1 / 2 : ℝ) := by
      field_simp [hpos.ne']; ring
    rw [hratio, sum_half_eq_greedyBhAlphaStep]
    linarith

/-- Asymptotic decay of $\alpha_k$ (`main.tex` line 507): for every $0 < \varepsilon < 4$,
$(2 - \varepsilon)^k \alpha_k \to 0$ as $k \to \infty$. -/
theorem greedyBhAlpha_decay {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 4) :
    Filter.Tendsto (fun k : ℕ ↦ (2 - ε) ^ k * greedyBhAlpha k) Filter.atTop (nhds 0) := by
  let b : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * greedyBhAlpha k
  have hb_step (k : ℕ) (hk : 7 ≤ k) : b (k + 1) ≤ b k + (8 : ℝ) ^ k / (k.factorial : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (greedyBhAlpha_succ_le_four_pow hk)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))
    have hpow2 : (2 : ℝ) ^ (k + 1) * (4 : ℝ) ^ k / (2 * (k : ℝ) * (k.factorial : ℝ)) =
        (8 : ℝ) ^ k / ((k : ℝ) * (k.factorial : ℝ)) := by
      have h8 : (2 : ℝ) ^ k * (4 : ℝ) ^ k = (8 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      rw [pow_add, pow_one, mul_comm ((2 : ℝ) ^ k) 2, mul_assoc, h8]; ring
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hden := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ k)
      (by positivity : (0 : ℝ) < (k.factorial : ℝ)) (le_mul_of_one_le_left (Nat.cast_nonneg _) hk1)
    have hcalc : b (k + 1) ≤ b k + (8 : ℝ) ^ k / ((k : ℝ) * (k.factorial : ℝ)) := by
      rw [← hpow2]; dsimp [b]; refine h1.trans_eq ?_; rw [pow_add, pow_one]; ring
    linarith
  let S_inf : ℝ := ∑' i : ℕ, (8 : ℝ) ^ i / (i.factorial : ℝ); let M : ℝ := b 7 + S_inf
  have hb_le_M (k : ℕ) : b k ≤ M := by
    rcases lt_or_ge k 7 with hlt | hge
    · have hk7 : b k ≤ b 7 := by dsimp [b]; interval_cases k <;> norm_num
      have hS_nn : 0 ≤ S_inf := tsum_nonneg fun _ ↦ by positivity
      linarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge; clear hge
      have hind : b (7 + m) ≤
          b 7 + ∑ i ∈ Finset.range m, (8 : ℝ) ^ (7 + i) / ((7 + i).factorial : ℝ) := by
        induction m with | zero => simp | succ m ih =>
          rw [← add_assoc, Finset.sum_range_succ]; linarith [hb_step (7 + m) (by omega)]
      have hshift : ∑ i ∈ Finset.range m, (8 : ℝ) ^ (7 + i) / ((7 + i).factorial : ℝ) ≤
          ∑ j ∈ Finset.range (7 + m), (8 : ℝ) ^ j / (j.factorial : ℝ) := by
        rw [Finset.sum_range_add]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
      linarith [le_trans hshift ((Real.summable_pow_div_factorial 8).sum_le_tsum
        (Finset.range (7 + m)) fun _ _ ↦ by positivity)]
  have hα_nn (k : ℕ) : 0 ≤ greedyBhAlpha k := by
    rcases eq_or_ne k 0 with rfl | hk0; · simp
    · exact (greedyBhAlpha_pos (Nat.pos_of_ne_zero hk0)).le
  let r : ℝ := |2 - ε| / 2
  have hr1 : r < 1 := by
    have habs : |2 - ε| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    dsimp [r]; linarith
  have htend_M : Filter.Tendsto (fun k : ℕ ↦ M * r ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ r) hr1).const_mul M
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_M
    (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hα_nn k)]
  have hpow_eq : |2 - ε| ^ k * greedyBhAlpha k = b k * r ^ k := by
    have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero; dsimp [b, r]; rw [div_pow]
    field_simp [h2k]
  rw [hpow_eq]; exact mul_le_mul_of_nonneg_right (hb_le_M k) (pow_nonneg (by positivity) k)

/-- Convergence of $\alpha_k$ to $0$ as $k \to \infty$ (`main.tex` line 379). -/
theorem tendsto_greedyBhAlpha_nhds_zero :
    Filter.Tendsto greedyBhAlpha Filter.atTop (nhds 0) := by
  simpa [show (2 : ℝ) - 1 = 1 by ring] using greedyBhAlpha_decay (ε := 1) zero_lt_one (by norm_num)

/-- Disproof of $(2 - \varepsilon)^k \alpha_k \to 0$ when $\varepsilon \ge 4$ (`main.tex` line
507): since $|2 - \varepsilon| \ge 2$ and $2^k \alpha_k \ge 2^7 \alpha_7 > 0$ for all $k \ge 7$,
the sequence is bounded away from $0$. -/
theorem not_tendsto_greedyBhAlpha_decay_of_four_le {ε : ℝ} (hε : 4 ≤ ε) :
    ¬ Filter.Tendsto (fun k : ℕ ↦ (2 - ε) ^ k * greedyBhAlpha k) Filter.atTop (nhds 0) := by
  intro htend
  let c : ℝ := (2 : ℝ) ^ 7 * greedyBhAlpha 7
  have hc_pos : 0 < c := by norm_num [c]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend c hc_pos
  let k : ℕ := max N 7
  have hk7 : 7 ≤ k := le_max_right N 7
  have hdist : dist ((2 - ε) ^ k * greedyBhAlpha k) 0 < c := hN k (le_max_left N 7)
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (greedyBhAlpha_pos (by omega : 1 ≤ k)).le] at hdist
  have habs : (2 : ℝ) ≤ |2 - ε| := le_trans (by linarith) (neg_le_abs (2 - ε))
  have hpow : (2 : ℝ) ^ k ≤ |2 - ε| ^ k := pow_le_pow_left₀ (by positivity) habs k
  have hge : c ≤ |2 - ε| ^ k * greedyBhAlpha k :=
    (two_pow_mul_greedyBhAlpha_ge hk7).trans
      (mul_le_mul_of_nonneg_right hpow (greedyBhAlpha_pos (by omega : 1 ≤ k)).le)
  linarith

/-- Sharp convergence characterization for $(2 - \varepsilon)^k \alpha_k$ (`main.tex` line 507):
for $\varepsilon > 0$, $(2 - \varepsilon)^k \alpha_k \to 0$ as $k \to \infty$ if and only if
$\varepsilon < 4$. -/
theorem tendsto_greedyBhAlpha_decay_iff {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun k : ℕ ↦ (2 - ε) ^ k * greedyBhAlpha k) Filter.atTop (nhds 0) ↔ ε < 4 := by
  refine ⟨fun htend ↦ ?_, greedyBhAlpha_decay hε⟩
  by_contra hge
  exact not_tendsto_greedyBhAlpha_decay_of_four_le (not_lt.mp hge) htend

end DecayBounds

end Papers.arxiv_2312_10910
