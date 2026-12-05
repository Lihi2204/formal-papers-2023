module

/- Source paper attribution (adapted work):
Authors/Creators: S. R. Mane.
Title: Convexity and monotonicity of the probability mass function of the Poisson distribution of
order k.
Source: arXiv:2310.05671 (staged preprint dated 2023-10-09), https://arxiv.org/abs/2310.05671.
Copyright: Copyright © 2023 S. R. Mane (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original author is implied. -/

public import PaperLib.Probability.Distributions.PoissonOrder.Basic
public import Mathlib.Algebra.Group.ForwardDiff

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitions, Notations, and Low-Order Validations for Poisson Distributions of Order $k$

Formalizes the core definitions, notations, finite-difference operators, threshold parameters,
and low-order explicit polynomial validations for the Poisson distribution of order $k$ from
S. R. Mane's preprint *Convexity and monotonicity of the probability mass function of the Poisson
distribution of order $k$* (`CC23_8.tex`, arXiv:2310.05671,
dated 2023-10-09).

## Main declarations

- **Probability mass function**: `ProbabilityTheory.poissonOrderPMF`,
  `ProbabilityTheory.poissonOrderPMF_def`, `ProbabilityTheory.poissonOrderPMF_nonneg`,
  `ProbabilityTheory.poissonOrderPMF_pos`, `ProbabilityTheory.poissonOrderPMF_zero`,
  `ProbabilityTheory.poissonOrderPMF_one`, `ProbabilityTheory.poissonOrderPMF_one_eq`,
  `ProbabilityTheory.poissonOrderPMF_eq_partition_sum`.
- **Scaled PMF polynomials and recurrence**: `ProbabilityTheory.poissonOrderScaledPMF`,
  `ProbabilityTheory.poissonOrderScaledPMF_def`,
  `ProbabilityTheory.poissonOrderScaledPMF_eq_exp_mul_pmf`,
  `ProbabilityTheory.poissonOrderPMF_eq_exp_neg_mul_scaledPMF`,
  `ProbabilityTheory.poissonOrderScaledPMF_zero`,
  `ProbabilityTheory.poissonOrderScaledPMF_eval_zero`,
  `ProbabilityTheory.poissonOrderScaledPMF_one`,
  `ProbabilityTheory.mul_poissonOrderScaledPMF_succ`,
  `ProbabilityTheory.poissonOrderScaledPMF_pos`,
  `ProbabilityTheory.poissonOrderScaledPMF_nonneg`,
  `ProbabilityTheory.poissonOrderScaledPMF_strictMonoOn`.
- **Mean-weight parameter and critical roots**: `ProbabilityTheory.poissonOrderKappa`,
  `ProbabilityTheory.poissonOrderKappa_def`, `ProbabilityTheory.poissonOrderKappa_cast`,
  `ProbabilityTheory.poissonOrderKappa_pos`, `ProbabilityTheory.poissonOrderLevelOneRoot`,
  `ProbabilityTheory.poissonOrderLevelOneRoot_pos`,
  `ProbabilityTheory.poissonOrderLevelOneRoot_scaledPMF_eq`,
  `ProbabilityTheory.poissonOrderLevelOneRoot_unique`,
  `ProbabilityTheory.poissonOrderLevelTwoRoot`,
  `ProbabilityTheory.poissonOrderLevelTwoRoot_pos`,
  `ProbabilityTheory.poissonOrderLevelTwoRoot_scaledPMF_eq`,
  `ProbabilityTheory.poissonOrderLevelTwoRoot_unique`,
  `ProbabilityTheory.poissonOrderLevelOneRoot_lt_levelTwoRoot`,
  `ProbabilityTheory.poissonOrderLevelTwoRoot_two_eq`.
- **Monotone-tail supremum and upper bound**: `ProbabilityTheory.poissonOrderDecSup`,
  `ProbabilityTheory.poissonOrderDecSup_def`, `ProbabilityTheory.poissonOrderDecSup_nonneg`,
  `ProbabilityTheory.lt_four_div_succ_of_strictAnti_tail`,
  `ProbabilityTheory.poissonOrderDecSup_eq_pointwise_sSup`,
  `ProbabilityTheory.poissonOrderDecSup_le_four_div_succ`.
- **Backward finite differences**: `ProbabilityTheory.poissonOrderBackwardDiff`,
  `ProbabilityTheory.poissonOrderBackwardDiff_def`,
  `ProbabilityTheory.poissonOrderBackwardDiff_zero`,
  `ProbabilityTheory.poissonOrderBackwardDiff_one`,
  `ProbabilityTheory.poissonOrderBackwardDiff_two`,
  `ProbabilityTheory.poissonOrderBackwardDiff_succ`,
  `ProbabilityTheory.poissonOrderBackwardDiff_eq_iterate_fwdDiff`.
- **Low-order explicit validations ($k = 2$ and $k = 3$)**:
  `ProbabilityTheory.poissonOrderScaledPMF_two_zero`,
  `ProbabilityTheory.poissonOrderScaledPMF_two_one`,
  `ProbabilityTheory.poissonOrderScaledPMF_two_two`,
  `ProbabilityTheory.poissonOrderScaledPMF_two_three`,
  `ProbabilityTheory.poissonOrderScaledPMF_two_four`,
  `ProbabilityTheory.poissonOrderScaledPMF_two_five`,
  `ProbabilityTheory.poissonOrderScaledPMF_two_six`,
  `ProbabilityTheory.poissonOrderScaledPMF_two_seven`,
  `ProbabilityTheory.poissonOrderScaledPMF_two_eight`,
  `ProbabilityTheory.poissonOrderScaledPMF_three_four`,
  `ProbabilityTheory.poissonOrderScaledPMF_three_five`,
  `ProbabilityTheory.poissonOrderScaledPMF_three_six`,
  `ProbabilityTheory.poissonOrderScaledPMF_three_five_sub_four`,
  `ProbabilityTheory.poissonOrderScaledPMF_three_six_sub_five`,
  `ProbabilityTheory.poissonOrderScaledPMF_three_second_diff_six`,
  `ProbabilityTheory.poissonOrderScaledPMF_three_five_sub_four_neg`,
  `ProbabilityTheory.poissonOrderScaledPMF_three_six_sub_five_neg`,
  `ProbabilityTheory.poissonOrderScaledPMF_three_second_diff_six_neg`,
  `ProbabilityTheory.poissonOrderScaledPMF_three_second_diff_six_pos`,
  `ProbabilityTheory.existsUnique_poissonOrderScaledPMF_three_second_diff_six_eq_zero`.

## Source correspondence

- `CC23_8.tex` (arXiv:2310.05671, dated 2023-10-09):
  - `\label{def:pmf_Poisson_order_k}`, `\label{eq:pmf_Poisson_order_k}`:
    `ProbabilityTheory.poissonOrderPMF`, `ProbabilityTheory.poissonOrderPMF_one`,
    `ProbabilityTheory.poissonOrderPMF_eq_partition_sum`.
  - `\label{sec:definitions}`, `\label{eq:KM_rechk}`:
    `ProbabilityTheory.poissonOrderScaledPMF`, `ProbabilityTheory.mul_poissonOrderScaledPMF_succ`,
    `ProbabilityTheory.poissonOrderKappa`, `ProbabilityTheory.poissonOrderLevelOneRoot`,
    `ProbabilityTheory.poissonOrderLevelTwoRoot`, `ProbabilityTheory.poissonOrderDecSup`.
  - `\label{sec:validation}`, `\label{eq:poly_k2}`:
    `ProbabilityTheory.poissonOrderScaledPMF_two_zero` through
    `ProbabilityTheory.poissonOrderScaledPMF_two_eight`.
  - `\label{eq:Delta_m_def}`, `\label{eq:fd_1_2}`:
    `ProbabilityTheory.poissonOrderBackwardDiff`,
    `ProbabilityTheory.poissonOrderBackwardDiff_zero`,
    `ProbabilityTheory.poissonOrderBackwardDiff_one`,
    `ProbabilityTheory.poissonOrderBackwardDiff_two`,
    `ProbabilityTheory.poissonOrderBackwardDiff_eq_iterate_fwdDiff`.
  - `\label{sec:block_kp1_2k}` (first examples for $k = 3$ and $t_2$ at $k = 2$):
    `ProbabilityTheory.poissonOrderScaledPMF_three_four`,
    `ProbabilityTheory.poissonOrderScaledPMF_three_five`,
    `ProbabilityTheory.poissonOrderScaledPMF_three_six`,
    `ProbabilityTheory.poissonOrderScaledPMF_three_five_sub_four`,
    `ProbabilityTheory.poissonOrderScaledPMF_three_six_sub_five`,
    `ProbabilityTheory.poissonOrderScaledPMF_three_second_diff_six`,
    `ProbabilityTheory.poissonOrderScaledPMF_three_five_sub_four_neg`,
    `ProbabilityTheory.poissonOrderScaledPMF_three_six_sub_five_neg`,
    `ProbabilityTheory.poissonOrderScaledPMF_three_second_diff_six_neg`,
    `ProbabilityTheory.poissonOrderScaledPMF_three_second_diff_six_pos`,
    `ProbabilityTheory.existsUnique_poissonOrderScaledPMF_three_second_diff_six_eq_zero`,
    `ProbabilityTheory.poissonOrderLevelTwoRoot_two_eq`,
    `ProbabilityTheory.poissonOrderDecSup_le_four_div_succ`.

## Formalization Notes

- In `CC23_8.tex` (arXiv:2310.05671, dated 2023-10-09):
  - Eq. `\label{eq:Delta_m_def}` (and the induction display in Proposition
    `\label{prop:monotone_m}`) writes `(-1)^{j-1}` in
    `\sum_{j=0}^m \binom{m}{j} (-1)^{j-1} p_{n-j}`, which gives the negated backward difference
    `-(p_n - p_{n-1})` at `m = 1` rather than `p_n - p_{n-1}` in eq. `\label{eq:fd_1_2}`;
    `ProbabilityTheory.poissonOrderBackwardDiff` uses the intended alternating factor `(-1)^j`.
  - In the first display of the $k = 3$ second-difference calculation (`p_6 + p_4 - 2 p_5`) in
    Section `\label{sec:block_kp1_2k}`, the coefficient of `\lambda^4` is written `7 / 24` in
    place of `1 / 8` (the factored expression immediately following it correctly uses
    `\lambda / 8`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Nat NNReal

namespace ProbabilityTheory

/-! ### Probability mass function `poissonOrderPMF` -/

/-- The probability mass function `f_k(n; r) = (poissonOrderMeasure k r).real {n}` of the Poisson
distribution of order `k` with rate parameter `r : ℝ≥0`. -/
def poissonOrderPMF (k : ℕ) (r : ℝ≥0) (n : ℕ) : ℝ :=
  (poissonOrderMeasure k r).real {n}

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderPMF`. -/
lemma poissonOrderPMF_def (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    poissonOrderPMF k r n = (poissonOrderMeasure k r).real {n} :=
  rfl

/-- Every probability mass value `poissonOrderPMF k r n` is nonnegative. -/
theorem poissonOrderPMF_nonneg (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    0 ≤ poissonOrderPMF k r n := by
  rw [poissonOrderPMF_def]
  exact measureReal_nonneg

/-- Every probability mass value `poissonOrderPMF k r n` is strictly positive when `1 ≤ k` and
`0 < r`. -/
theorem poissonOrderPMF_pos {k : ℕ} (hk : 1 ≤ k) {r : ℝ≥0} (hr : 0 < r) (n : ℕ) :
    0 < poissonOrderPMF k r n := by
  rw [poissonOrderPMF_def]
  exact poissonOrderMeasure_real_singleton_pos hk hr n

/-- Zero-atom probability mass `poissonOrderPMF k r 0 = exp (-k * r)`. -/
theorem poissonOrderPMF_zero (k : ℕ) (r : ℝ≥0) :
    poissonOrderPMF k r 0 = Real.exp (-(k : ℝ) * r) := by
  rw [poissonOrderPMF_def, poissonOrderMeasure_real_singleton_zero]

/-- At order `k = 1`, `poissonOrderPMF 1 r n` agrees with the standard Poisson mass
`(poissonMeasure r).real {n}`. -/
@[simp]
theorem poissonOrderPMF_one (r : ℝ≥0) (n : ℕ) :
    poissonOrderPMF 1 r n = (poissonMeasure r).real {n} := by
  rw [poissonOrderPMF_def, poissonOrderMeasure_one]

/-- Explicit closed form for `poissonOrderPMF 1 r n` as `exp (-r) * r ^ n / n !`. -/
theorem poissonOrderPMF_one_eq (r : ℝ≥0) (n : ℕ) :
    poissonOrderPMF 1 r n = Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) := by
  rw [poissonOrderPMF_one, poissonMeasure_real_singleton]

/-- Weighted-partition expansion of `poissonOrderPMF k r n`. -/
theorem poissonOrderPMF_eq_partition_sum (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    poissonOrderPMF k r n =
      Real.exp (-(k : ℝ) * r) *
        ∑ a ∈ poissonOrderPartitionFinset k n,
          (r : ℝ) ^ (∑ j : Fin k, a j) / ∏ j : Fin k, ((a j)! : ℝ) := by
  rw [poissonOrderPMF_def, poissonOrderMeasure_real_singleton_eq_partition_sum]

/-! ### Scaled PMF polynomials `poissonOrderScaledPMF` -/

/-- The scaled probability mass function `h_k(n; r) = (poissonOrderPoly k n).eval r` of order `k`
at real argument `r : ℝ`. -/
def poissonOrderScaledPMF (k : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  (poissonOrderPoly k n).eval r

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderScaledPMF`. -/
lemma poissonOrderScaledPMF_def (k : ℕ) (r : ℝ) (n : ℕ) :
    poissonOrderScaledPMF k r n = (poissonOrderPoly k n).eval r :=
  rfl

/-- Relation between the scaled PMF and the PMF: `h_k(n; r) = exp (k * r) * f_k(n; r)`. -/
theorem poissonOrderScaledPMF_eq_exp_mul_pmf (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    poissonOrderScaledPMF k (r : ℝ) n = Real.exp ((k : ℝ) * r) * poissonOrderPMF k r n := by
  rw [poissonOrderScaledPMF_def, poissonOrderPMF_def, eval_poissonOrderPoly_eq_exp_mul_measureReal]

/-- Relation between the PMF and the scaled PMF: `f_k(n; r) = exp (-k * r) * h_k(n; r)`. -/
theorem poissonOrderPMF_eq_exp_neg_mul_scaledPMF (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    poissonOrderPMF k r n = Real.exp (-(k : ℝ) * r) * poissonOrderScaledPMF k (r : ℝ) n := by
  rw [poissonOrderPMF_def, poissonOrderScaledPMF_def,
    poissonOrderMeasure_real_singleton_eq_exp_neg_mul_eval]

/-- The degree-`0` scaled PMF value is `1`. -/
@[simp]
theorem poissonOrderScaledPMF_zero (k : ℕ) (r : ℝ) :
    poissonOrderScaledPMF k r 0 = 1 := by
  rw [poissonOrderScaledPMF_def, poissonOrderPoly_zero, Polynomial.eval_one]

/-- Every positive-index scaled PMF vanishes at `r = 0`. -/
theorem poissonOrderScaledPMF_eval_zero (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    poissonOrderScaledPMF k 0 n = 0 := by
  rw [poissonOrderScaledPMF_def, eval_zero_poissonOrderPoly k hn]

/-- At order `k = 1`, `poissonOrderScaledPMF 1 r n = (n !)⁻¹ * r ^ n`. -/
theorem poissonOrderScaledPMF_one (r : ℝ) (n : ℕ) :
    poissonOrderScaledPMF 1 r n = (n ! : ℝ)⁻¹ * r ^ n := by
  rw [poissonOrderScaledPMF_def, poissonOrderPoly_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Multiplicative recurrence identity for `poissonOrderScaledPMF`:
`(n + 1) * h_k(n + 1; r) = r * ∑ j ∈ Finset.Icc 1 (min k (n + 1)), j * h_k(n + 1 - j; r)`. -/
theorem mul_poissonOrderScaledPMF_succ (k : ℕ) (r : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * poissonOrderScaledPMF k r (n + 1) =
      r * ∑ j ∈ Finset.Icc 1 (min k (n + 1)),
        (j : ℝ) * poissonOrderScaledPMF k r (n + 1 - j) := by
  have hpoly := congrArg (Polynomial.eval r) (mul_poissonOrderPoly_succ k n)
  simpa only [poissonOrderScaledPMF_def, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_X, Polynomial.eval_finsetSum] using hpoly

/-- For `1 ≤ k` and `0 < r`, `poissonOrderScaledPMF k r n > 0` for all `n : ℕ`. -/
theorem poissonOrderScaledPMF_pos {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < poissonOrderScaledPMF k r n := by
  rw [poissonOrderScaledPMF_def]
  exact eval_poissonOrderPoly_pos hk n hr

/-- For all `k : ℕ`, `n : ℕ`, and `0 ≤ r`, `0 ≤ poissonOrderScaledPMF k r n`. -/
theorem poissonOrderScaledPMF_nonneg (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ poissonOrderScaledPMF k r n := by
  rcases k with _ | k
  · rcases n with _ | n
    · simp
    · rw [poissonOrderScaledPMF_def, poissonOrderPoly_zero_order (Nat.succ_pos n),
        Polynomial.eval_zero]
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rcases n with _ | n
      · simp
      · rw [poissonOrderScaledPMF_eval_zero _ (Nat.succ_pos n)]
    · exact (poissonOrderScaledPMF_pos (Nat.succ_pos k) hr_pos n).le

/-- For `1 ≤ k` and `1 ≤ n`, `r ↦ poissonOrderScaledPMF k r n` is strictly increasing on
`[0, ∞)`. -/
theorem poissonOrderScaledPMF_strictMonoOn {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    StrictMonoOn (fun r ↦ poissonOrderScaledPMF k r n) (Set.Ici 0) := by
  simpa only [poissonOrderScaledPMF_def] using strictMonoOn_eval_poissonOrderPoly hk hn

/-! ### Mean-weight parameter `poissonOrderKappa` and critical roots `r_k`, `t_k` -/

/-- The mean-weight triangular sum `κ = k * (k + 1) / 2` for order `k`. -/
def poissonOrderKappa (k : ℕ) : ℕ :=
  k * (k + 1) / 2

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderKappa`. -/
lemma poissonOrderKappa_def (k : ℕ) : poissonOrderKappa k = k * (k + 1) / 2 :=
  rfl

/-- Real cast of `poissonOrderKappa k` as `(k : ℝ) * ((k : ℝ) + 1) / 2`. -/
theorem poissonOrderKappa_cast (k : ℕ) :
    ((poissonOrderKappa k : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  have hdvd : 2 ∣ k * (k + 1) := Nat.two_dvd_mul_add_one k
  have hnat : 2 * poissonOrderKappa k = k * (k + 1) := by
    rw [poissonOrderKappa_def]
    exact Nat.mul_div_cancel' hdvd
  have hr : (2 : ℝ) * ((poissonOrderKappa k : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast hnat
  linarith

/-- For `1 ≤ k`, `0 < poissonOrderKappa k`. -/
theorem poissonOrderKappa_pos {k : ℕ} (hk : 1 ≤ k) : 0 < poissonOrderKappa k := by
  rw [poissonOrderKappa_def]
  exact Nat.div_pos (by nlinarith) (by decide)

/-- The unique positive real root `r_k` of `poissonOrderScaledPMF k r k = 1` for `1 ≤ k`. -/
def poissonOrderLevelOneRoot (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  Classical.choose (existsUnique_eval_poissonOrderPoly_eq hk hk zero_lt_one).exists

/-- Positivity of `poissonOrderLevelOneRoot k hk`. -/
theorem poissonOrderLevelOneRoot_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < poissonOrderLevelOneRoot k hk :=
  (Classical.choose_spec (existsUnique_eval_poissonOrderPoly_eq hk hk zero_lt_one).exists).1

/-- Defining equation `h_k(k; r_k) = 1` for `poissonOrderLevelOneRoot`. -/
theorem poissonOrderLevelOneRoot_scaledPMF_eq {k : ℕ} (hk : 1 ≤ k) :
    poissonOrderScaledPMF k (poissonOrderLevelOneRoot k hk) k = 1 := by
  rw [poissonOrderScaledPMF_def]
  exact (Classical.choose_spec (existsUnique_eval_poissonOrderPoly_eq hk hk zero_lt_one).exists).2

/-- Uniqueness of the positive root `r_k` solving `h_k(k; r) = 1`. -/
theorem poissonOrderLevelOneRoot_unique {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (heq : poissonOrderScaledPMF k r k = 1) :
    r = poissonOrderLevelOneRoot k hk := by
  rw [poissonOrderScaledPMF_def] at heq
  exact (existsUnique_eval_poissonOrderPoly_eq hk hk zero_lt_one).unique ⟨hr, heq⟩
    ⟨poissonOrderLevelOneRoot_pos hk, by
      simpa only [poissonOrderScaledPMF_def] using poissonOrderLevelOneRoot_scaledPMF_eq hk⟩

/-- The unique positive real root `t_k` of `poissonOrderScaledPMF k r k = 2` for `1 ≤ k`. -/
def poissonOrderLevelTwoRoot (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  Classical.choose (existsUnique_eval_poissonOrderPoly_eq hk hk zero_lt_two).exists

/-- Positivity of `poissonOrderLevelTwoRoot k hk`. -/
theorem poissonOrderLevelTwoRoot_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < poissonOrderLevelTwoRoot k hk :=
  (Classical.choose_spec (existsUnique_eval_poissonOrderPoly_eq hk hk zero_lt_two).exists).1

/-- Defining equation `h_k(k; t_k) = 2` for `poissonOrderLevelTwoRoot`. -/
theorem poissonOrderLevelTwoRoot_scaledPMF_eq {k : ℕ} (hk : 1 ≤ k) :
    poissonOrderScaledPMF k (poissonOrderLevelTwoRoot k hk) k = 2 := by
  rw [poissonOrderScaledPMF_def]
  exact (Classical.choose_spec (existsUnique_eval_poissonOrderPoly_eq hk hk zero_lt_two).exists).2

/-- Uniqueness of the positive root `t_k` solving `h_k(k; r) = 2`. -/
theorem poissonOrderLevelTwoRoot_unique {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (heq : poissonOrderScaledPMF k r k = 2) :
    r = poissonOrderLevelTwoRoot k hk := by
  rw [poissonOrderScaledPMF_def] at heq
  exact (existsUnique_eval_poissonOrderPoly_eq hk hk zero_lt_two).unique ⟨hr, heq⟩
    ⟨poissonOrderLevelTwoRoot_pos hk, by
      simpa only [poissonOrderScaledPMF_def] using poissonOrderLevelTwoRoot_scaledPMF_eq hk⟩

/-- Strict ordering `r_k < t_k` between the level-`1` and level-`2` roots. -/
theorem poissonOrderLevelOneRoot_lt_levelTwoRoot {k : ℕ} (hk : 1 ≤ k) :
    poissonOrderLevelOneRoot k hk < poissonOrderLevelTwoRoot k hk := by
  have hmono := poissonOrderScaledPMF_strictMonoOn hk hk
  have hlt : poissonOrderScaledPMF k (poissonOrderLevelOneRoot k hk) k <
      poissonOrderScaledPMF k (poissonOrderLevelTwoRoot k hk) k := by
    rw [poissonOrderLevelOneRoot_scaledPMF_eq hk, poissonOrderLevelTwoRoot_scaledPMF_eq hk]
    norm_num
  exact (hmono.lt_iff_lt (poissonOrderLevelOneRoot_pos hk).le
    (poissonOrderLevelTwoRoot_pos hk).le).mp hlt

/-! ### Low-order explicit evaluations (`k = 2` and `k = 3`) -/

/-- Explicit value `h_2(0; r) = 1`. -/
theorem poissonOrderScaledPMF_two_zero (r : ℝ) :
    poissonOrderScaledPMF 2 r 0 = 1 :=
  poissonOrderScaledPMF_zero 2 r

/-- Explicit value `h_2(1; r) = r`. -/
theorem poissonOrderScaledPMF_two_one (r : ℝ) :
    poissonOrderScaledPMF 2 r 1 = r := by
  have h := mul_poissonOrderScaledPMF_succ 2 r 0
  simp only [Nat.reduceAdd, Nat.cast_one, one_mul, min_eq_right (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, poissonOrderScaledPMF_zero, mul_one] at h
  exact h

private lemma scaledPMF_two_step (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) * poissonOrderScaledPMF 2 r (n + 1) =
      r * (poissonOrderScaledPMF 2 r n + 2 * poissonOrderScaledPMF 2 r (n - 1)) := by
  have h := mul_poissonOrderScaledPMF_succ 2 r n
  rw [min_eq_left (by omega : 2 ≤ n + 1), Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton] at h
  rw [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] at h
  push_cast at h ⊢; linarith

/-- Explicit value `h_2(2; r) = r ^ 2 / 2 + r`. -/
theorem poissonOrderScaledPMF_two_two (r : ℝ) :
    poissonOrderScaledPMF 2 r 2 = r ^ 2 / 2 + r := by
  have h := scaledPMF_two_step r (n := 1) (by decide)
  rw [poissonOrderScaledPMF_two_one, Nat.sub_self, poissonOrderScaledPMF_two_zero] at h
  push_cast at h; linarith

/-- Explicit value `h_2(3; r) = r ^ 3 / 6 + r ^ 2`. -/
theorem poissonOrderScaledPMF_two_three (r : ℝ) :
    poissonOrderScaledPMF 2 r 3 = r ^ 3 / 6 + r ^ 2 := by
  have h := scaledPMF_two_step r (n := 2) (by decide)
  rw [poissonOrderScaledPMF_two_two, poissonOrderScaledPMF_two_one] at h; linarith

/-- Explicit value `h_2(4; r) = r ^ 4 / 24 + r ^ 3 / 2 + r ^ 2 / 2`. -/
theorem poissonOrderScaledPMF_two_four (r : ℝ) :
    poissonOrderScaledPMF 2 r 4 = r ^ 4 / 24 + r ^ 3 / 2 + r ^ 2 / 2 := by
  have h := scaledPMF_two_step r (n := 3) (by decide)
  rw [poissonOrderScaledPMF_two_three, poissonOrderScaledPMF_two_two] at h; linarith

/-- Explicit value `h_2(5; r) = r ^ 5 / 120 + r ^ 4 / 6 + r ^ 3 / 2`. -/
theorem poissonOrderScaledPMF_two_five (r : ℝ) :
    poissonOrderScaledPMF 2 r 5 = r ^ 5 / 120 + r ^ 4 / 6 + r ^ 3 / 2 := by
  have h := scaledPMF_two_step r (n := 4) (by decide)
  rw [poissonOrderScaledPMF_two_four, poissonOrderScaledPMF_two_three] at h; linarith

/-- Explicit value `h_2(6; r) = r ^ 6 / 720 + r ^ 5 / 24 + r ^ 4 / 4 + r ^ 3 / 6`. -/
theorem poissonOrderScaledPMF_two_six (r : ℝ) :
    poissonOrderScaledPMF 2 r 6 = r ^ 6 / 720 + r ^ 5 / 24 + r ^ 4 / 4 + r ^ 3 / 6 := by
  have h := scaledPMF_two_step r (n := 5) (by decide)
  rw [poissonOrderScaledPMF_two_five, poissonOrderScaledPMF_two_four] at h; linarith

/-- Explicit value `h_2(7; r) = r ^ 7 / 5040 + r ^ 6 / 120 + r ^ 5 / 12 + r ^ 4 / 6`. -/
theorem poissonOrderScaledPMF_two_seven (r : ℝ) :
    poissonOrderScaledPMF 2 r 7 = r ^ 7 / 5040 + r ^ 6 / 120 + r ^ 5 / 12 + r ^ 4 / 6 := by
  have h := scaledPMF_two_step r (n := 6) (by decide)
  rw [poissonOrderScaledPMF_two_six, poissonOrderScaledPMF_two_five] at h; linarith

/-- Explicit value
`h_2(8; r) = r ^ 8 / 40320 + r ^ 7 / 720 + r ^ 6 / 48 + r ^ 5 / 12 + r ^ 4 / 24`. -/
theorem poissonOrderScaledPMF_two_eight (r : ℝ) :
    poissonOrderScaledPMF 2 r 8 =
      r ^ 8 / 40320 + r ^ 7 / 720 + r ^ 6 / 48 + r ^ 5 / 12 + r ^ 4 / 24 := by
  have h := scaledPMF_two_step r (n := 7) (by decide)
  rw [poissonOrderScaledPMF_two_seven, poissonOrderScaledPMF_two_six] at h; linarith

/-- Closed form `t_2 = √5 - 1` for the level-`2` root at order `k = 2`. -/
theorem poissonOrderLevelTwoRoot_two_eq :
    poissonOrderLevelTwoRoot 2 (by omega) = Real.sqrt 5 - 1 := by
  have hsqrt : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hr_pos : 0 < Real.sqrt 5 - 1 := sub_pos.mpr hsqrt
  have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have heq : poissonOrderScaledPMF 2 (Real.sqrt 5 - 1) 2 = 2 := by
    rw [poissonOrderScaledPMF_two_two]
    linarith [show (Real.sqrt 5 - 1) ^ 2 = (Real.sqrt 5) ^ 2 - 2 * Real.sqrt 5 + 1 by ring]
  exact (poissonOrderLevelTwoRoot_unique (by omega) hr_pos heq).symm

private lemma poissonOrderScaledPMF_three_one (r : ℝ) :
    poissonOrderScaledPMF 3 r 1 = r := by
  have h := mul_poissonOrderScaledPMF_succ 3 r 0
  simp only [Nat.reduceAdd, Nat.cast_one, one_mul, min_eq_right (by decide : 1 ≤ 3),
    Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, poissonOrderScaledPMF_zero, mul_one] at h
  exact h

private lemma poissonOrderScaledPMF_three_two (r : ℝ) :
    poissonOrderScaledPMF 3 r 2 = r ^ 2 / 2 + r := by
  have h := mul_poissonOrderScaledPMF_succ 3 r 1
  rw [min_eq_right (by decide : 2 ≤ 3), Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton] at h
  simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, one_mul, Nat.reduceSub,
    poissonOrderScaledPMF_three_one, poissonOrderScaledPMF_zero, mul_one] at h
  linarith

private lemma scaledPMF_three_step (r : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ((n + 1 : ℕ) : ℝ) * poissonOrderScaledPMF 3 r (n + 1) =
      r * (poissonOrderScaledPMF 3 r n + 2 * poissonOrderScaledPMF 3 r (n - 1) +
        3 * poissonOrderScaledPMF 3 r (n - 2)) := by
  have h := mul_poissonOrderScaledPMF_succ 3 r n
  rw [min_eq_left (by omega : 3 ≤ n + 1), Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton] at h
  rw [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega, show n + 1 - 3 = n - 2 by omega] at h
  push_cast at h ⊢; linarith

private lemma poissonOrderScaledPMF_three_three (r : ℝ) :
    poissonOrderScaledPMF 3 r 3 = r ^ 3 / 6 + r ^ 2 + r := by
  have h := scaledPMF_three_step r (n := 2) (by decide)
  rw [poissonOrderScaledPMF_three_two, poissonOrderScaledPMF_three_one,
    poissonOrderScaledPMF_zero] at h
  linarith

/-- Explicit value `h_3(4; r) = r ^ 4 / 24 + r ^ 3 / 2 + 3 * r ^ 2 / 2`. -/
theorem poissonOrderScaledPMF_three_four (r : ℝ) :
    poissonOrderScaledPMF 3 r 4 = r ^ 4 / 24 + r ^ 3 / 2 + 3 * r ^ 2 / 2 := by
  have h := scaledPMF_three_step r (n := 3) (by decide)
  rw [poissonOrderScaledPMF_three_three, poissonOrderScaledPMF_three_two,
    poissonOrderScaledPMF_three_one] at h
  linarith

/-- Explicit value `h_3(5; r) = r ^ 5 / 120 + r ^ 4 / 6 + r ^ 3 + r ^ 2`. -/
theorem poissonOrderScaledPMF_three_five (r : ℝ) :
    poissonOrderScaledPMF 3 r 5 = r ^ 5 / 120 + r ^ 4 / 6 + r ^ 3 + r ^ 2 := by
  have h := scaledPMF_three_step r (n := 4) (by decide)
  rw [poissonOrderScaledPMF_three_four, poissonOrderScaledPMF_three_three,
    poissonOrderScaledPMF_three_two] at h
  linarith

/-- Explicit value
`h_3(6; r) = r ^ 6 / 720 + r ^ 5 / 24 + 5 * r ^ 4 / 12 + 7 * r ^ 3 / 6 + r ^ 2 / 2`. -/
theorem poissonOrderScaledPMF_three_six (r : ℝ) :
    poissonOrderScaledPMF 3 r 6 =
      r ^ 6 / 720 + r ^ 5 / 24 + 5 * r ^ 4 / 12 + 7 * r ^ 3 / 6 + r ^ 2 / 2 := by
  have h := scaledPMF_three_step r (n := 5) (by decide)
  rw [poissonOrderScaledPMF_three_five, poissonOrderScaledPMF_three_four,
    poissonOrderScaledPMF_three_three] at h
  linarith

/-- Factored difference `h_3(5; r) - h_3(4; r) = (r ^ 2 / 2) * (r ^ 3 / 60 + r ^ 2 / 4 + r - 1)`. -/
theorem poissonOrderScaledPMF_three_five_sub_four (r : ℝ) :
    poissonOrderScaledPMF 3 r 5 - poissonOrderScaledPMF 3 r 4 =
      r ^ 2 / 2 * (r ^ 3 / 60 + r ^ 2 / 4 + r - 1) := by
  rw [poissonOrderScaledPMF_three_five, poissonOrderScaledPMF_three_four]
  ring

/-- Factored difference
`h_3(6; r) - h_3(5; r) = (r ^ 2 / 2) * (r ^ 4 / 360 + r ^ 3 / 15 + r ^ 2 / 2 + r / 3 - 1)`. -/
theorem poissonOrderScaledPMF_three_six_sub_five (r : ℝ) :
    poissonOrderScaledPMF 3 r 6 - poissonOrderScaledPMF 3 r 5 =
      r ^ 2 / 2 * (r ^ 4 / 360 + r ^ 3 / 15 + r ^ 2 / 2 + r / 3 - 1) := by
  rw [poissonOrderScaledPMF_three_six, poissonOrderScaledPMF_three_five]
  ring

/-- Factored second difference
`h_3(6; r) + h_3(4; r) - 2 * h_3(5; r) = r ^ 3 * (r ^ 3 / 720 + r ^ 2 / 40 + r / 8 - 1 / 3)`. -/
theorem poissonOrderScaledPMF_three_second_diff_six (r : ℝ) :
    poissonOrderScaledPMF 3 r 6 + poissonOrderScaledPMF 3 r 4 - 2 * poissonOrderScaledPMF 3 r 5 =
      r ^ 3 * (r ^ 3 / 720 + r ^ 2 / 40 + r / 8 - 1 / 3) := by
  rw [poissonOrderScaledPMF_three_six, poissonOrderScaledPMF_three_four,
    poissonOrderScaledPMF_three_five]
  ring

/-- For `k = 3`, `h_3(5; r) - h_3(4; r) < 0` on `(0, 1 / 2)`. -/
theorem poissonOrderScaledPMF_three_five_sub_four_neg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    poissonOrderScaledPMF 3 r 5 - poissonOrderScaledPMF 3 r 4 < 0 := by
  rw [poissonOrderScaledPMF_three_five_sub_four]
  have hfac : r ^ 3 / 60 + r ^ 2 / 4 + r - 1 < 0 := by
    have h1 : r ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hr1 hr0.le (by decide)
    have h2 : r ^ 2 < (1 / 2 : ℝ) ^ 2 := pow_lt_pow_left₀ hr1 hr0.le (by decide)
    linarith
  exact mul_neg_of_pos_of_neg (by positivity) hfac

/-- For `k = 3`, `h_3(6; r) - h_3(5; r) < 0` on `(0, 1)`. -/
theorem poissonOrderScaledPMF_three_six_sub_five_neg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    poissonOrderScaledPMF 3 r 6 - poissonOrderScaledPMF 3 r 5 < 0 := by
  rw [poissonOrderScaledPMF_three_six_sub_five]
  have hfac : r ^ 4 / 360 + r ^ 3 / 15 + r ^ 2 / 2 + r / 3 - 1 < 0 := by
    have h4 : r ^ 4 < 1 := by simpa only [one_pow] using pow_lt_pow_left₀ hr1 hr0.le (by decide)
    have h3 : r ^ 3 < 1 := by simpa only [one_pow] using pow_lt_pow_left₀ hr1 hr0.le (by decide)
    have h2 : r ^ 2 < 1 := by simpa only [one_pow] using pow_lt_pow_left₀ hr1 hr0.le (by decide)
    linarith
  exact mul_neg_of_pos_of_neg (by positivity) hfac

/-- For `k = 3`, `h_3(6; r) + h_3(4; r) - 2 * h_3(5; r) < 0` on `(0, 1)`. -/
theorem poissonOrderScaledPMF_three_second_diff_six_neg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    poissonOrderScaledPMF 3 r 6 + poissonOrderScaledPMF 3 r 4 -
      2 * poissonOrderScaledPMF 3 r 5 < 0 := by
  rw [poissonOrderScaledPMF_three_second_diff_six]
  have hfac : r ^ 3 / 720 + r ^ 2 / 40 + r / 8 - 1 / 3 < 0 := by
    have h3 : r ^ 3 < 1 := by simpa only [one_pow] using pow_lt_pow_left₀ hr1 hr0.le (by decide)
    have h2 : r ^ 2 < 1 := by simpa only [one_pow] using pow_lt_pow_left₀ hr1 hr0.le (by decide)
    linarith
  exact mul_neg_of_pos_of_neg (by positivity) hfac

/-- For `k = 3`, `h_3(6; r) + h_3(4; r) - 2 * h_3(5; r) > 0` for all `2 ≤ r`. -/
theorem poissonOrderScaledPMF_three_second_diff_six_pos {r : ℝ} (hr2 : 2 ≤ r) :
    0 < poissonOrderScaledPMF 3 r 6 + poissonOrderScaledPMF 3 r 4 -
      2 * poissonOrderScaledPMF 3 r 5 := by
  rw [poissonOrderScaledPMF_three_second_diff_six]
  have hr0 : 0 < r := by linarith
  have hfac : 0 < r ^ 3 / 720 + r ^ 2 / 40 + r / 8 - 1 / 3 := by
    have h3 : (2 : ℝ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hr2 3
    have h2 : (2 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hr2 2
    linarith
  exact mul_pos (by positivity) hfac

/-- Existence and uniqueness of a positive root of `h_3(6; r) + h_3(4; r) - 2 * h_3(5; r) = 0`. -/
theorem existsUnique_poissonOrderScaledPMF_three_second_diff_six_eq_zero :
    ∃! r : ℝ, 0 < r ∧
      poissonOrderScaledPMF 3 r 6 + poissonOrderScaledPMF 3 r 4 -
        2 * poissonOrderScaledPMF 3 r 5 = 0 := by
  let g : ℝ → ℝ := fun r ↦ r ^ 3 / 720 + r ^ 2 / 40 + r / 8 - 1 / 3
  have hg_cont : ContinuousOn g (Set.Icc 1 2) := by fun_prop
  have hg_one : g 1 < 0 := by norm_num [g]
  have hg_two : 0 < g 2 := by norm_num [g]
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hg_cont ⟨hg_one.le, hg_two.le⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_mem.1
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    intro x hx y hy hxy
    have hx3 : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hxy hx (by decide)
    have hx2 : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx (by decide)
    dsimp only [g]
    linarith
  refine ⟨r, ⟨hr_pos, ?_⟩, fun r' ⟨hr'_pos, hr'_eq⟩ ↦ ?_⟩
  · rw [poissonOrderScaledPMF_three_second_diff_six]
    dsimp only [g] at hr_eq
    rw [hr_eq, mul_zero]
  · rw [poissonOrderScaledPMF_three_second_diff_six] at hr'_eq
    have hgr' : g r' = 0 := by
      rcases mul_eq_zero.mp hr'_eq with hpow | hzero
      · exact absurd (eq_zero_of_pow_eq_zero hpow) hr'_pos.ne'
      · exact hzero
    exact hg_mono.injOn hr'_pos.le hr_pos.le (hgr'.trans hr_eq.symm)

/-! ### Monotone-tail supremum `poissonOrderDecSup` and upper bound `4 / (k + 1)` -/

/-- The supremum threshold `λ_k^{\mathrm{dec}}` of positive bounds `Λ` such that for every rate
`r ∈ (0, Λ)`, the PMF `n ↦ poissonOrderPMF k r n` decreases strictly for all `n ≥ k`. -/
def poissonOrderDecSup (k : ℕ) : ℝ :=
  sSup {Λ : ℝ | 0 < Λ ∧ ∀ ⦃r : ℝ≥0⦄, 0 < r → (r : ℝ) < Λ →
    ∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n}

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderDecSup`. -/
lemma poissonOrderDecSup_def (k : ℕ) :
    poissonOrderDecSup k =
      sSup {Λ : ℝ | 0 < Λ ∧ ∀ ⦃r : ℝ≥0⦄, 0 < r → (r : ℝ) < Λ →
        ∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n} :=
  rfl

/-- `poissonOrderDecSup k` is always nonnegative. -/
theorem poissonOrderDecSup_nonneg (k : ℕ) : 0 ≤ poissonOrderDecSup k := by
  rw [poissonOrderDecSup_def]
  exact Real.sSup_nonneg fun _ h ↦ h.1.le

private lemma poissonOrderScaledPMF_strictAnti_iff_pmf {k : ℕ} {r : ℝ≥0} :
    (∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n) ↔
      ∀ n : ℕ, k ≤ n → poissonOrderScaledPMF k (r : ℝ) (n + 1) <
        poissonOrderScaledPMF k (r : ℝ) n := by
  simp_rw [poissonOrderPMF_eq_exp_neg_mul_scaledPMF]
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · exact (mul_lt_mul_iff_right₀ (Real.exp_pos _)).mp (h n hn)
  · exact (mul_lt_mul_iff_right₀ (Real.exp_pos _)).mpr (h n hn)

private lemma poissonOrderScaledPMF_lt_of_strictAnti_tail {k : ℕ} {r : ℝ}
    (hdec : ∀ n : ℕ, k ≤ n →
      poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n)
    {a b : ℕ} (ha : k ≤ a) (hab : a < b) :
    poissonOrderScaledPMF k r b < poissonOrderScaledPMF k r a := by
  induction b, hab using Nat.le_induction with
  | base => exact hdec a ha
  | succ m hm ih => exact (hdec m (ha.trans (Nat.le_of_lt hm))).trans ih

private lemma lt_four_div_succ_of_scaled_strictAnti_tail {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (hdec : ∀ n : ℕ, k ≤ n →
      poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n) :
    r < 4 / ((k : ℝ) + 1) := by
  have hrec := mul_poissonOrderScaledPMF_succ k r (2 * k - 1)
  have h2k_eq : 2 * k - 1 + 1 = 2 * k := by omega
  rw [h2k_eq, min_eq_left (by omega : k ≤ 2 * k)] at hrec
  have hlt_sum :
      ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * poissonOrderScaledPMF k r (2 * k) <
        ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * poissonOrderScaledPMF k r (2 * k - j) := by
    refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, ?_⟩
    · have hj_mem := Finset.mem_Icc.mp hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_mem.1
      have hlt : poissonOrderScaledPMF k r (2 * k) < poissonOrderScaledPMF k r (2 * k - j) :=
        poissonOrderScaledPMF_lt_of_strictAnti_tail hdec (by omega) (by omega)
      exact ((mul_lt_mul_iff_right₀ hj_pos).mpr hlt).le
    · have hlt : poissonOrderScaledPMF k r (2 * k) < poissonOrderScaledPMF k r (2 * k - 1) := by
        simpa only [h2k_eq] using hdec (2 * k - 1) (by omega)
      simpa only [Nat.cast_one, one_mul] using hlt
  have hsum_const :
      ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * poissonOrderScaledPMF k r (2 * k) =
        ((poissonOrderKappa k : ℕ) : ℝ) * poissonOrderScaledPMF k r (2 * k) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    congr 1
    have hrange : ∑ j ∈ Finset.Icc 1 k, j = ∑ j ∈ Finset.range (k + 1), j := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k), zero_add]
      rfl
    rw [hrange, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm, poissonOrderKappa_def]
  have hmul_lt :
      r * (((poissonOrderKappa k : ℕ) : ℝ) * poissonOrderScaledPMF k r (2 * k)) <
        ((2 * k : ℕ) : ℝ) * poissonOrderScaledPMF k r (2 * k) := by
    rw [← hsum_const, hrec]
    exact (mul_lt_mul_iff_right₀ hr).mpr hlt_sum
  have hp_pos : 0 < poissonOrderScaledPMF k r (2 * k) := poissonOrderScaledPMF_pos hk hr (2 * k)
  have hlt_kappa : r * ((poissonOrderKappa k : ℕ) : ℝ) < (2 * k : ℕ) :=
    (mul_lt_mul_iff_left₀ hp_pos).mp (by simpa only [mul_assoc] using hmul_lt)
  rw [poissonOrderKappa_cast] at hlt_kappa
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hcast] at hlt_kappa
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hr_mul : r * ((k : ℝ) + 1) < 4 := by
    nlinarith [show r * ((k : ℝ) * ((k : ℝ) + 1) / 2) = (k : ℝ) * (r * ((k : ℝ) + 1) / 2) by ring]
  exact (lt_div_iff₀ hk1_pos).mpr hr_mul

private lemma prop_induction_step {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) {r : ℝ} (hr : 0 < r)
    (hblock : ∀ j : ℕ, n - k ≤ j → j < n →
      poissonOrderScaledPMF k r (j + 1) < poissonOrderScaledPMF k r j) :
    poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n := by
  have hk1 : 1 ≤ k := by omega
  have hrec1 := mul_poissonOrderScaledPMF_succ k r n
  have hrec0 := mul_poissonOrderScaledPMF_succ k r (n - 1)
  rw [show n - 1 + 1 = n by omega, min_eq_left (by omega : k ≤ n)] at hrec0
  rw [min_eq_left (by omega : k ≤ n + 1)] at hrec1
  have hsplit1 :
      ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * poissonOrderScaledPMF k r (n + 1 - j) =
        ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) * poissonOrderScaledPMF k r (n - i) := by
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ Finset.mem_range.mpr (by have hj' := Finset.mem_Icc.mp hj; omega))
      (fun a ha b hb hab ↦ by
        have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega)
      (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by
        have hi' := Finset.mem_range.mp hi; omega⟩, by omega⟩)
      (fun j hj ↦ by
        have hj' := Finset.mem_Icc.mp hj
        rw [show j - 1 + 1 = j by omega, show n + 1 - j = n - (j - 1) by omega])
  have hsplit0 :
      ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * poissonOrderScaledPMF k r (n - j) =
        ∑ i ∈ Finset.range k, (i : ℝ) * poissonOrderScaledPMF k r (n - i) +
          (k : ℝ) * poissonOrderScaledPMF k r (n - k) := by
    have hIcc : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * poissonOrderScaledPMF k r (n - j) =
        ∑ i ∈ Finset.range (k + 1), (i : ℝ) * poissonOrderScaledPMF k r (n - i) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k), Nat.cast_zero,
        zero_mul, zero_add]; rfl
    rw [hIcc, Finset.sum_range_succ]
  have hdiff : ((n + 1 : ℕ) : ℝ) * poissonOrderScaledPMF k r (n + 1) -
      (n : ℝ) * poissonOrderScaledPMF k r n = r * (∑ j ∈ Finset.range k,
        (poissonOrderScaledPMF k r (n - j) - poissonOrderScaledPMF k r (n - k))) := by
    rw [hrec1, hrec0, ← mul_sub, hsplit1, hsplit0, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    congr 1
    have hsub :
        ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) * poissonOrderScaledPMF k r (n - i) -
            ∑ i ∈ Finset.range k, (i : ℝ) * poissonOrderScaledPMF k r (n - i) =
          ∑ i ∈ Finset.range k, poissonOrderScaledPMF k r (n - i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    linarith
  have hchain : ∀ a b : ℕ, n - k ≤ a → b ≤ n → a < b →
      poissonOrderScaledPMF k r b < poissonOrderScaledPMF k r a := by
    intro a b ha hb hab
    induction b, hab using Nat.le_induction with
    | base => exact hblock a ha (by omega)
    | succ m hm ih => exact (hblock m (ha.trans (Nat.le_of_lt hm)) (by omega)).trans (ih (by omega))
  have hsum_neg : ∑ j ∈ Finset.range k,
      (poissonOrderScaledPMF k r (n - j) - poissonOrderScaledPMF k r (n - k)) < 0 :=
    Finset.sum_lt_sum (fun j hj ↦ sub_nonpos.mpr (hchain (n - k) (n - j) le_rfl (Nat.sub_le n j)
        (by have hj' := Finset.mem_range.mp hj; omega)).le)
      ⟨0, Finset.mem_range.mpr (by omega), by
        simpa only [Nat.sub_zero] using sub_neg.mpr (hchain (n - k) n le_rfl le_rfl (by omega))⟩
      |>.trans_eq (by simp)
  have hdiff_neg : ((n + 1 : ℕ) : ℝ) * poissonOrderScaledPMF k r (n + 1) -
      (n : ℝ) * poissonOrderScaledPMF k r n < 0 := hdiff ▸ mul_neg_of_pos_of_neg hr hsum_neg
  have hp_pos : 0 < poissonOrderScaledPMF k r n := poissonOrderScaledPMF_pos hk1 hr n
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hmul :
      (n + 1 : ℝ) * (poissonOrderScaledPMF k r (n + 1) - poissonOrderScaledPMF k r n) < 0 := by
    push_cast at hdiff_neg; linarith
  exact sub_neg.mp (neg_of_mul_neg_right hmul hn_pos.le)

private lemma poissonOrderScaledPMF_strictAnti_tail_of_init {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr : 0 < r)
    (hinit : ∀ n : ℕ, k ≤ n → n < 2 * k →
      poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n) :
    ∀ n : ℕ, k ≤ n → poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 2 * k
    · exact hinit n hn hlt
    · exact prop_induction_step hk (by omega) hr fun j _ hj2 ↦ ih j hj2 (by omega)

private noncomputable def kmFirstPoly (n : ℕ) : Polynomial ℝ :=
  if n = 0 then 1
  else ∑ j ∈ Finset.Icc 1 n,
    Polynomial.C (((n - 1).choose (j - 1) : ℝ) / (j ! : ℝ)) * Polynomial.X ^ j

private noncomputable def kmTailSubPoly (s : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 0 s,
    Polynomial.C ((s.choose j : ℝ) / (j ! : ℝ)) * Polynomial.X ^ (j + 1)

private lemma coeff_kmFirstPoly_zero (n : ℕ) :
    (kmFirstPoly n).coeff 0 = if n = 0 then 1 else 0 := by
  rw [kmFirstPoly]
  split_ifs with hn
  · simp
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

private lemma coeff_kmFirstPoly_succ {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (kmFirstPoly n).coeff (d + 1) = ((n - 1).choose d : ℝ) / ((d + 1)! : ℝ) := by
  rw [kmFirstPoly, ite_eq_right (by omega), Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_Icc]
  split_ifs with hd
  · simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 < d)]; simp

private lemma coeff_kmTailSubPoly_zero (s : ℕ) : (kmTailSubPoly s).coeff 0 = 0 := by
  rw [kmTailSubPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Nat.succ_ne_zero j).symm]

private lemma coeff_kmTailSubPoly_succ (s d : ℕ) :
    (kmTailSubPoly s).coeff (d + 1) = (s.choose d : ℝ) / (d ! : ℝ) := by
  rw [kmTailSubPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow, Nat.add_right_cancel_iff]
  rw [Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by
      simp only [Finset.mem_Icc, Nat.zero_le, true_and, not_le] at hd; exact hd)]
    simp

private lemma sum_range_choose_eq (n d : ℕ) :
    ∑ t ∈ Finset.range n, t.choose d = n.choose (d + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private lemma sum_range_succ_mul_choose_eq (n d : ℕ) :
    ∑ t ∈ Finset.range n, (t + 1) * t.choose d = (d + 1) * (n + 1).choose (d + 2) := by
  induction n with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < d + 2)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_one_mul_choose_eq n d, mul_comm _ (d + 1),
      ← mul_add, Nat.choose_succ_succ (n + 1) (d + 1), add_comm ((n + 1).choose (d + 1))]

private lemma int_sum_sub_succ_mul_choose (C B : ℤ) (s d : ℕ) :
    ∑ u ∈ Finset.range s, (C - B * ((u + 1 : ℕ) : ℤ)) * (u.choose d : ℤ) =
      C * (s.choose (d + 1) : ℤ) -
        B * (((d + 1 : ℕ) : ℤ) * ((s + 1).choose (d + 2) : ℤ)) := by
  rw [show ∑ u ∈ Finset.range s, (C - B * ((u + 1 : ℕ) : ℤ)) * (u.choose d : ℤ) =
      C * ∑ u ∈ Finset.range s, (u.choose d : ℤ) -
        B * ∑ u ∈ Finset.range s, ((u + 1 : ℕ) : ℤ) * (u.choose d : ℤ) by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [show ∑ u ∈ Finset.range s, (u.choose d : ℤ) = (s.choose (d + 1) : ℤ) by
      exact_mod_cast sum_range_choose_eq s d,
    show ∑ u ∈ Finset.range s, ((u + 1 : ℕ) : ℤ) * (u.choose d : ℤ) =
        ((d + 1 : ℕ) : ℤ) * ((s + 1).choose (d + 2) : ℤ) by
      exact_mod_cast sum_range_succ_mul_choose_eq s d]

private lemma nat_sum_choose_kmFirst_aux (n d : ℕ) :
    (d + 2) * ∑ j ∈ Finset.Icc 1 n, j * (n - j).choose d = (n + 1) * n.choose (d + 1) := by
  have hbij : ∑ j ∈ Finset.Icc 1 n, j * (n - j).choose d =
      ∑ t ∈ Finset.range n, (n - t) * t.choose d :=
    Finset.sum_bij (fun j _ ↦ n - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have hj' := Finset.mem_Icc.mp hj; omega))
      (fun a ha b hb hab ↦ by
        have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega)
      (fun t ht ↦ ⟨n - t, Finset.mem_Icc.mpr ⟨by
        have ht' := Finset.mem_range.mp ht; omega, Nat.sub_le n t⟩, by
        have ht' := Finset.mem_range.mp ht; omega⟩)
      (fun j hj ↦ by have hj' := Finset.mem_Icc.mp hj; rw [show n - (n - j) = j by omega])
  have hsum_z : (∑ t ∈ Finset.range n, ((n - t : ℕ) : ℤ) * (t.choose d : ℤ)) =
      ((n + 1 : ℕ) : ℤ) * (n.choose (d + 1) : ℤ) -
        ((d + 1 : ℕ) : ℤ) * ((n + 1).choose (d + 2) : ℤ) := by
    have hcongr : ∑ t ∈ Finset.range n, ((n - t : ℕ) : ℤ) * (t.choose d : ℤ) =
        ∑ t ∈ Finset.range n, (((n + 1 : ℕ) : ℤ) - 1 * ((t + 1 : ℕ) : ℤ)) * (t.choose d : ℤ) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' := Finset.mem_range.mp ht
      rw [show ((n - t : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - 1 * ((t + 1 : ℕ) : ℤ) by omega]
    rw [hcongr, int_sum_sub_succ_mul_choose, one_mul]
  have hsucc : ((d + 2 : ℕ) : ℤ) * ((n + 1).choose (d + 2) : ℤ) =
      ((n + 1 : ℕ) : ℤ) * (n.choose (d + 1) : ℤ) := by
    exact_mod_cast (by simpa [mul_comm] using (Nat.add_one_mul_choose_eq n (d + 1)).symm :
      (d + 2) * (n + 1).choose (d + 2) = (n + 1) * n.choose (d + 1))
  have hz : ((d + 2 : ℕ) : ℤ) * (∑ t ∈ Finset.range n, ((n - t : ℕ) : ℤ) * (t.choose d : ℤ)) =
      ((n + 1 : ℕ) : ℤ) * (n.choose (d + 1) : ℤ) := by
    rw [hsum_z]
    push_cast at hsucc ⊢
    linear_combination -((d : ℤ) + 1) * hsucc
  rw [hbij]
  exact Nat.cast_injective (by simpa only [Nat.cast_mul, Nat.cast_sum] using hz :
    (((d + 2) * ∑ t ∈ Finset.range n, (n - t) * t.choose d : ℕ) : ℤ) =
      (((n + 1) * n.choose (d + 1) : ℕ) : ℤ))

private lemma mul_kmFirstPoly_succ (n : ℕ) :
    ((n + 1 : ℕ) : Polynomial ℝ) * kmFirstPoly (n + 1) =
      Polynomial.X * ∑ j ∈ Finset.Icc 1 (n + 1), (j : Polynomial ℝ) * kmFirstPoly (n + 1 - j) := by
  ext m
  rcases m with _ | _ | d
  · simp [coeff_kmFirstPoly_zero]
  · rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, coeff_kmFirstPoly_succ (Nat.succ_pos n),
      Nat.succ_sub_one, Nat.choose_zero_right, Nat.factorial_one, Nat.cast_one, div_one,
      Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
    have hsum : ∑ j ∈ Finset.Icc 1 (n + 1),
        ((j : Polynomial ℝ) * kmFirstPoly (n + 1 - j)).coeff 0 = (n + 1 : ℝ) := by
      rw [Finset.sum_eq_single (n + 1)]
      · simp [coeff_kmFirstPoly_zero]
      · intro j hj hne; have hj' := Finset.mem_Icc.mp hj
        rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, coeff_kmFirstPoly_zero,
          ite_eq_right (by omega), mul_zero]
      · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩) hmem
    rw [hsum]; push_cast; ring
  · rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, coeff_kmFirstPoly_succ (Nat.succ_pos n),
      Nat.succ_sub_one, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
    have hsplit : ∑ j ∈ Finset.Icc 1 (n + 1),
        ((j : Polynomial ℝ) * kmFirstPoly (n + 1 - j)).coeff (d + 1) =
          ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (((n - j).choose d : ℝ) / ((d + 1)! : ℝ)) := by
      rw [show Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) from rfl,
        Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le n))]
      have htop : (((n + 1 : ℕ) : Polynomial ℝ) * kmFirstPoly (n + 1 - (n + 1))).coeff (d + 1) =
          0 := by
        rw [Nat.sub_self, kmFirstPoly, ite_eq_left rfl, mul_one, ← Polynomial.C_eq_natCast,
          Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero d)]
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
        coeff_kmFirstPoly_succ (by omega : 1 ≤ n + 1 - j), show n + 1 - j - 1 = n - j by omega]
    have hid : ((d + 2 : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * ((n - j).choose d : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose (d + 1) : ℝ) := by
      exact_mod_cast nat_sum_choose_kmFirst_aux n d
    have hfac1 : ((d + 1)! : ℝ) ≠ 0 := by positivity
    have hfac2 : ((d + 2)! : ℝ) = ((d + 2 : ℕ) : ℝ) * ((d + 1)! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsum_div : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (((n - j).choose d : ℝ) / ((d + 1)! : ℝ)) =
        (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * ((n - j).choose d : ℝ)) / ((d + 1)! : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hsum_div, hfac2, ← mul_div_assoc, ← hid]
    field_simp

private lemma nat_sum_choose_kmTail_aux (k s d : ℕ) :
    ∑ t ∈ Finset.range s, ((k + 1 + t) + (d + 1) * (t + 1)) * (s - t - 1).choose d =
      (k + 1 + s) * s.choose (d + 1) := by
  have href : ∑ t ∈ Finset.range s, ((k + 1 + t) + (d + 1) * (t + 1)) * (s - t - 1).choose d =
      ∑ u ∈ Finset.range s, ((k + 1 + (s - 1 - u)) + (d + 1) * (s - u)) * u.choose d := by
    rw [← Finset.sum_range_reflect
      (fun u ↦ ((k + 1 + (s - 1 - u)) + (d + 1) * (s - u)) * u.choose d) s]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    rw [show s - 1 - (s - 1 - t) = t by omega, show s - (s - 1 - t) = t + 1 by omega,
      show s - 1 - t = s - t - 1 by omega]
  have hsum_z : (∑ u ∈ Finset.range s,
        (((k + 1 + (s - 1 - u) : ℕ) : ℤ) + ((d + 1 : ℕ) : ℤ) * ((s - u : ℕ) : ℤ)) *
          (u.choose d : ℤ)) =
      ((k : ℤ) + ((d + 2 : ℕ) : ℤ) * (s : ℤ) + ((d + 2 : ℕ) : ℤ)) * (s.choose (d + 1) : ℤ) -
        ((d + 2 : ℕ) : ℤ) * (((d + 1 : ℕ) : ℤ) * ((s + 1).choose (d + 2) : ℤ)) := by
    have hcongr : (∑ u ∈ Finset.range s,
          (((k + 1 + (s - 1 - u) : ℕ) : ℤ) + ((d + 1 : ℕ) : ℤ) * ((s - u : ℕ) : ℤ)) *
            (u.choose d : ℤ)) =
        ∑ u ∈ Finset.range s, (((k : ℤ) + ((d + 2 : ℕ) : ℤ) * (s : ℤ) + ((d + 2 : ℕ) : ℤ)) -
          ((d + 2 : ℕ) : ℤ) * ((u + 1 : ℕ) : ℤ)) * (u.choose d : ℤ) :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hu' := Finset.mem_range.mp hu
        have hs1 : ((s - 1 - u : ℕ) : ℤ) = (s : ℤ) - 1 - (u : ℤ) := by omega
        have hs2 : ((s - u : ℕ) : ℤ) = (s : ℤ) - (u : ℤ) := by omega
        push_cast; rw [hs1, hs2]; ring
    rw [hcongr, int_sum_sub_succ_mul_choose]
  have hsucc : ((d + 2 : ℕ) : ℤ) * ((s + 1).choose (d + 2) : ℤ) =
      ((s + 1 : ℕ) : ℤ) * (s.choose (d + 1) : ℤ) := by
    exact_mod_cast (by simpa [mul_comm] using (Nat.add_one_mul_choose_eq s (d + 1)).symm :
      (d + 2) * (s + 1).choose (d + 2) = (s + 1) * s.choose (d + 1))
  have hz : (∑ u ∈ Finset.range s,
        (((k + 1 + (s - 1 - u) : ℕ) : ℤ) + ((d + 1 : ℕ) : ℤ) * ((s - u : ℕ) : ℤ)) *
          (u.choose d : ℤ)) = ((k + 1 + s : ℕ) : ℤ) * (s.choose (d + 1) : ℤ) := by
    rw [hsum_z]
    push_cast at hsucc ⊢
    linear_combination -((d : ℤ) + 1) * hsucc
  rw [href]
  exact Nat.cast_injective (by simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add] using hz :
    ((∑ u ∈ Finset.range s,
        ((k + 1 + (s - 1 - u)) + (d + 1) * (s - u)) * u.choose d : ℕ) : ℤ) =
      (((k + 1 + s) * s.choose (d + 1) : ℕ) : ℤ))

private lemma mul_kmTailSubPoly_succ (k s : ℕ) :
    ((k + 1 + s : ℕ) : Polynomial ℝ) * kmTailSubPoly s =
      Polynomial.X *
        (∑ j ∈ Finset.Icc (k + 1) (k + 1 + s),
            (j : Polynomial ℝ) * kmFirstPoly (k + 1 + s - j) +
          ∑ j ∈ Finset.Icc 1 s, (j : Polynomial ℝ) * kmTailSubPoly (s - j)) := by
  ext m
  rcases m with _ | _ | d
  · simp [coeff_kmTailSubPoly_zero]
  · rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, coeff_kmTailSubPoly_succ,
      Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, div_one,
      Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    have hsum1 : ∑ j ∈ Finset.Icc (k + 1) (k + 1 + s),
        ((j : Polynomial ℝ) * kmFirstPoly (k + 1 + s - j)).coeff 0 =
          ((k + 1 + s : ℕ) : ℝ) := by
      rw [Finset.sum_eq_single (k + 1 + s)]
      · simp [coeff_kmFirstPoly_zero]
      · intro j hj hne; have hj' := Finset.mem_Icc.mp hj
        rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, coeff_kmFirstPoly_zero,
          ite_eq_right (by omega), mul_zero]
      · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hmem
    have hsum2 : ∑ j ∈ Finset.Icc 1 s, ((j : Polynomial ℝ) * kmTailSubPoly (s - j)).coeff 0 =
        0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, coeff_kmTailSubPoly_zero, mul_zero]
    rw [hsum1, hsum2, add_zero, mul_one]
  · rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, coeff_kmTailSubPoly_succ,
      Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    have hsum1 : ∑ j ∈ Finset.Icc (k + 1) (k + 1 + s),
        ((j : Polynomial ℝ) * kmFirstPoly (k + 1 + s - j)).coeff (d + 1) =
          ∑ t ∈ Finset.range s,
            ((k + 1 + t : ℕ) : ℝ) * (((s - t - 1).choose d : ℝ) / ((d + 1)! : ℝ)) := by
      rw [show Finset.Icc (k + 1) (k + 1 + s) = Finset.Ico (k + 1) (k + 1 + s + 1) from rfl,
        Finset.sum_Ico_succ_top (by omega)]
      have htop : (((k + 1 + s : ℕ) : Polynomial ℝ) *
          kmFirstPoly (k + 1 + s - (k + 1 + s))).coeff (d + 1) = 0 := by
        rw [Nat.sub_self, kmFirstPoly, ite_eq_left rfl, mul_one, ← Polynomial.C_eq_natCast,
          Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero d)]
      rw [htop, add_zero]
      exact Finset.sum_bij (fun j _ ↦ j - (k + 1))
        (fun j hj ↦ Finset.mem_range.mpr (by have hj' := Finset.mem_Ico.mp hj; omega))
        (fun a ha b hb hab ↦ by
          have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; omega)
        (fun t ht ↦ ⟨k + 1 + t, Finset.mem_Ico.mpr ⟨by omega, by
          have ht' := Finset.mem_range.mp ht; omega⟩, by omega⟩)
        (fun j hj ↦ by
          have hj' := Finset.mem_Ico.mp hj
          rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
            coeff_kmFirstPoly_succ (by omega : 1 ≤ k + 1 + s - j),
            show k + 1 + s - j - 1 = s - (j - (k + 1)) - 1 by omega,
            show k + 1 + (j - (k + 1)) = j by omega])
    have hsum2 : ∑ j ∈ Finset.Icc 1 s, ((j : Polynomial ℝ) * kmTailSubPoly (s - j)).coeff (d + 1) =
        ∑ t ∈ Finset.range s, ((t + 1 : ℕ) : ℝ) * (((s - t - 1).choose d : ℝ) / (d ! : ℝ)) :=
      Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ Finset.mem_range.mpr (by have hj' := Finset.mem_Icc.mp hj; omega))
        (fun a ha b hb hab ↦ by
          have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega)
        (fun t ht ↦ ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by
          have ht' := Finset.mem_range.mp ht; omega⟩, by omega⟩)
        (fun j hj ↦ by
          have hj' := Finset.mem_Icc.mp hj
          rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, coeff_kmTailSubPoly_succ,
            show j - 1 + 1 = j by omega, show s - (j - 1) - 1 = s - j by omega])
    have hcomb : ∑ t ∈ Finset.range s,
        (((k + 1 + t : ℕ) : ℝ) * (((s - t - 1).choose d : ℝ) / ((d + 1)! : ℝ)) +
          ((t + 1 : ℕ) : ℝ) * (((s - t - 1).choose d : ℝ) / (d ! : ℝ))) =
        (∑ t ∈ Finset.range s, (((k + 1 + t : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)) *
          ((s - t - 1).choose d : ℝ)) / ((d + 1)! : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ ↦ by
        have hfac : ((d + 1)! : ℝ) = ((d + 1 : ℕ) : ℝ) * (d ! : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hdf_ne : (d ! : ℝ) ≠ 0 := by positivity
        rw [hfac]; field_simp
    have hid : ∑ t ∈ Finset.range s,
        (((k + 1 + t : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)) *
          ((s - t - 1).choose d : ℝ) = ((k + 1 + s : ℕ) : ℝ) * (s.choose (d + 1) : ℝ) := by
      exact_mod_cast nat_sum_choose_kmTail_aux k s d
    rw [hsum1, hsum2, ← Finset.sum_add_distrib, hcomb, hid]; ring

private lemma poissonOrderPoly_eq_km_block {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ 2 * k) :
    poissonOrderPoly k n =
      if n ≤ k then kmFirstPoly n else kmFirstPoly n - kmTailSubPoly (n - k - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n
    · simp [kmFirstPoly]
    · have hcast_ne : ((n + 1 : ℕ) : Polynomial ℝ) ≠ 0 := by
        rw [← Polynomial.C_eq_natCast]; exact Polynomial.C_ne_zero.mpr (by positivity)
      by_cases hnk : n + 1 ≤ k
      · rw [ite_eq_left hnk]
        have hm1 := mul_poissonOrderPoly_succ k n
        rw [min_eq_right hnk] at hm1
        have hsum_eq :
            ∑ j ∈ Finset.Icc 1 (n + 1), (j : Polynomial ℝ) * poissonOrderPoly k (n + 1 - j) =
              ∑ j ∈ Finset.Icc 1 (n + 1), (j : Polynomial ℝ) * kmFirstPoly (n + 1 - j) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj' := Finset.mem_Icc.mp hj
            rw [ih (n + 1 - j) (by omega) (by omega), ite_eq_left (by omega)]
        rw [hsum_eq, ← mul_kmFirstPoly_succ n] at hm1
        exact mul_left_cancel₀ hcast_ne hm1
      · rw [ite_eq_right hnk]
        set s := n - k
        have hm1 := mul_poissonOrderPoly_succ k n
        rw [min_eq_left (by omega : k ≤ n + 1)] at hm1
        have hih_sum :
            ∑ j ∈ Finset.Icc 1 k, (j : Polynomial ℝ) * poissonOrderPoly k (n + 1 - j) =
              ∑ j ∈ Finset.Icc 1 k, (j : Polynomial ℝ) * kmFirstPoly (n + 1 - j) -
                ∑ j ∈ Finset.Icc 1 s, (j : Polynomial ℝ) * kmTailSubPoly (s - j) := by
          have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
              (j : Polynomial ℝ) * poissonOrderPoly k (n + 1 - j) =
                (j : Polynomial ℝ) * kmFirstPoly (n + 1 - j) -
                  if j ∈ Finset.Icc 1 s then (j : Polynomial ℝ) * kmTailSubPoly (s - j) else 0 := by
            have hj' := Finset.mem_Icc.mp hj
            rw [ih (n + 1 - j) (by omega) (by omega)]
            by_cases hle : n + 1 - j ≤ k
            · rw [ite_eq_left hle, ite_eq_right (by simp only [Finset.mem_Icc]; omega), sub_zero]
            · rw [ite_eq_right hle, ite_eq_left (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩), mul_sub,
                show n + 1 - j - k - 1 = s - j by omega]
          rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_filter]
          congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have hsplit_first :
            ∑ j ∈ Finset.Icc 1 (n + 1), (j : Polynomial ℝ) * kmFirstPoly (n + 1 - j) =
              ∑ j ∈ Finset.Icc 1 k, (j : Polynomial ℝ) * kmFirstPoly (n + 1 - j) +
                ∑ j ∈ Finset.Icc (k + 1) (n + 1), (j : Polynomial ℝ) * kmFirstPoly (n + 1 - j) :=
          (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ n + 2)).symm
        have hkm2 := mul_kmTailSubPoly_succ k s
        rw [← show n + 1 = k + 1 + s by omega] at hkm2
        have hm_comb : ((n + 1 : ℕ) : Polynomial ℝ) * poissonOrderPoly k (n + 1) =
            ((n + 1 : ℕ) : Polynomial ℝ) * (kmFirstPoly (n + 1) - kmTailSubPoly s) := by
          rw [hm1, hih_sum, mul_sub]
          calc
            Polynomial.X * ∑ j ∈ Finset.Icc 1 k, (j : Polynomial ℝ) * kmFirstPoly (n + 1 - j) -
                Polynomial.X * ∑ j ∈ Finset.Icc 1 s, (j : Polynomial ℝ) * kmTailSubPoly (s - j)
                = Polynomial.X * ∑ j ∈ Finset.Icc 1 (n + 1),
                      (j : Polynomial ℝ) * kmFirstPoly (n + 1 - j) -
                    Polynomial.X * (∑ j ∈ Finset.Icc (k + 1) (n + 1),
                        (j : Polynomial ℝ) * kmFirstPoly (n + 1 - j) +
                      ∑ j ∈ Finset.Icc 1 s, (j : Polynomial ℝ) * kmTailSubPoly (s - j)) := by
                  rw [hsplit_first]; ring
            _ = ((n + 1 : ℕ) : Polynomial ℝ) * (kmFirstPoly (n + 1) - kmTailSubPoly s) := by
                  rw [← mul_kmFirstPoly_succ n, ← hkm2, mul_sub]
        rw [show n + 1 - k - 1 = s by omega]
        exact mul_left_cancel₀ hcast_ne hm_comb

private lemma nat_choose_two_add_le_choose {a m : ℕ} (hm : 2 ≤ m) :
    (m + 2) * a.choose m ≤ (2 * a + 2).choose m := by
  by_cases hma : a < m
  · rw [Nat.choose_eq_zero_of_lt hma, mul_zero]; exact Nat.zero_le _
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction t with
    | zero =>
      simp only [add_zero]
      have h1 : 4 * a.choose 2 = 2 * a * (a - 1) := by
        rw [Nat.choose_two_right]
        have hdvd : 2 ∣ a * (a - 1) := Nat.even_mul_pred_self a |>.two_dvd
        linarith [Nat.mul_div_cancel' hdvd]
      have h2 : (2 * a + 2).choose 2 = (a + 1) * (2 * a + 1) := by
        rw [Nat.choose_two_right,
          show (2 * a + 2) * (2 * a + 2 - 1) = 2 * ((a + 1) * (2 * a + 1)) by
            rw [show 2 * a + 2 - 1 = 2 * a + 1 by omega]; ring,
          Nat.mul_div_cancel_left _ (by decide)]
      zify [show 1 ≤ a by omega] at h1 h2 ⊢; nlinarith
    | succ t ih =>
      set m := 2 + t
      change (m + 3) * a.choose (m + 1) ≤ (2 * a + 2).choose (m + 1)
      by_cases hma' : a < m + 1
      · rw [Nat.choose_eq_zero_of_lt hma', mul_zero]; exact Nat.zero_le _
      · have ih' : (m + 2) * a.choose m ≤ (2 * a + 2).choose m := ih (by omega) (by omega)
        have hstep1 : (m + 1) * (2 * a + 2).choose (m + 1) =
            (2 * a + 2 - m) * (2 * a + 2).choose m := by
          simpa [mul_comm] using Nat.choose_succ_right_eq (2 * a + 2) m
        have hstep2 : (m + 1) * a.choose (m + 1) = (a - m) * a.choose m := by
          simpa [mul_comm] using Nat.choose_succ_right_eq a m
        have hcoef : (m + 3) * (a - m) ≤ (2 * a + 2 - m) * (m + 2) := by
          zify [show m ≤ a by omega, show m ≤ 2 * a + 2 by omega]; nlinarith
        have hmul : (m + 1) * ((m + 3) * a.choose (m + 1)) ≤
            (m + 1) * (2 * a + 2).choose (m + 1) := by
          calc
            (m + 1) * ((m + 3) * a.choose (m + 1)) = ((m + 3) * (a - m)) * a.choose m := by
              rw [mul_left_comm, hstep2]; ring
            _ ≤ ((2 * a + 2 - m) * (m + 2)) * a.choose m := Nat.mul_le_mul_right _ hcoef
            _ ≤ (2 * a + 2 - m) * (2 * a + 2).choose m := by
              rw [mul_assoc (2 * a + 2 - m) (m + 2)]
              exact Nat.mul_le_mul_left _ ih'
            _ = (m + 1) * (2 * a + 2).choose (m + 1) := hstep1.symm
        exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos m)

private lemma poly_eval_neg_of_coeff_neg_lt {P : Polynomial ℝ} {s N : ℕ} (hs : 2 ≤ s)
    (hN : s ≤ N) (hdeg : P.natDegree ≤ N)
    (hlow : ∀ j < s - 1, P.coeff j = 0) (hneg : P.coeff (s - 1) < 0)
    (hhigh : ∀ j, s + 1 ≤ j → 0 ≤ P.coeff j) {r' r : ℝ} (hr' : 0 < r') (hrr' : r' < r)
    (hPr : P.eval r < 0) : P.eval r' < 0 := by
  have hdiv (x : ℝ) (hx : 0 < x) : P.eval x / x ^ s =
      P.coeff (s - 1) / x + P.coeff s + ∑ j ∈ Finset.Icc (s + 1) N, P.coeff j * x ^ (j - s) := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self N))]
    have hsplit : Finset.range (N + 1) = Finset.range (s + 1) ∪ Finset.Icc (s + 1) N := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (s + 1)) (Finset.Icc (s + 1) N) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2; omega
    have hhead : ∑ j ∈ Finset.range (s + 1), P.coeff j * x ^ j =
        P.coeff (s - 1) * x ^ (s - 1) + P.coeff s * x ^ s := by
      rw [Finset.sum_range_succ, show s = (s - 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_eq_zero fun j hj ↦ by rw [hlow j (Finset.mem_range.mp hj), zero_mul],
        zero_add, show s - 1 + 1 = s by omega]
    rw [hsplit, Finset.sum_union hdisj, hhead, add_div, add_div, Finset.sum_div]
    have hx0 : x ≠ 0 := hx.ne'
    have hpow1 : x ^ s = x * x ^ (s - 1) := by rw [← pow_succ', show s - 1 + 1 = s by omega]
    rw [show (P.coeff (s - 1) * x ^ (s - 1)) / x ^ s = P.coeff (s - 1) / x by
        rw [hpow1]; field_simp,
      show (P.coeff s * x ^ s) / x ^ s = P.coeff s by field_simp]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      rw [show x ^ j = x ^ (j - s) * x ^ s by rw [← pow_add, show j - s + s = j by omega]]
      field_simp
  have hr : 0 < r := hr'.trans hrr'
  have hinv : P.coeff (s - 1) / r' < P.coeff (s - 1) / r := by
    simpa only [div_eq_mul_inv, one_mul] using
      mul_lt_mul_of_neg_left (one_div_lt_one_div_of_lt hr' hrr') hneg
  have hsum_le : ∑ j ∈ Finset.Icc (s + 1) N, P.coeff j * r' ^ (j - s) ≤
      ∑ j ∈ Finset.Icc (s + 1) N, P.coeff j * r ^ (j - s) :=
    Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr'.le hrr'.le (j - s)) (hhigh j (Finset.mem_Icc.mp hj).1)
  have hmono : P.eval r' / r' ^ s < P.eval r / r ^ s := by rw [hdiv r' hr', hdiv r hr]; linarith
  have hdiv_neg : P.eval r' / r' ^ s < 0 := hmono.trans (div_neg_of_neg_of_pos hPr (pow_pos hr s))
  have hs_pos : 0 < r' ^ s := pow_pos hr' s
  rw [← div_mul_cancel₀ (P.eval r') hs_pos.ne']
  exact mul_neg_of_neg_of_pos hdiv_neg hs_pos

private lemma poissonOrderScaledPMF_block_step_strictMono {k n : ℕ} (hk : 2 ≤ k)
    (hn1 : k ≤ n) (hn2 : n < 2 * k) {r' r : ℝ} (hr' : 0 < r') (hrr' : r' ≤ r)
    (hlt : poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n) :
    poissonOrderScaledPMF k r' (n + 1) < poissonOrderScaledPMF k r' n := by
  rcases eq_or_lt_of_le hrr' with rfl | hlt_r
  · exact hlt
  · let P : Polynomial ℝ := poissonOrderPoly k (n + 1) - poissonOrderPoly k n
    have hP_eval (x : ℝ) : P.eval x =
        poissonOrderScaledPMF k x (n + 1) - poissonOrderScaledPMF k x n := by
      simp [P, poissonOrderScaledPMF_def]
    have hP_deg : P.natDegree ≤ n + 1 :=
      (Polynomial.natDegree_sub_le_iff_left ((natDegree_poissonOrderPoly (by omega) n).le.trans
        (Nat.le_succ n))).mpr (natDegree_poissonOrderPoly (by omega) (n + 1)).le
    have hPr : P.eval r < 0 := by linarith [hP_eval r]
    suffices h : P.eval r' < 0 by linarith [hP_eval r']
    by_cases hnk : n = k
    · subst n
      have hk1 : 1 ≤ k := by omega
      have hP_eq : P = kmFirstPoly (k + 1) - kmTailSubPoly 0 - kmFirstPoly k := by
        dsimp only [P]
        rw [poissonOrderPoly_eq_km_block hk1 (by omega : k + 1 ≤ 2 * k),
          poissonOrderPoly_eq_km_block hk1 (by omega : k ≤ 2 * k),
          ite_eq_right (by omega), ite_eq_left le_rfl, Nat.add_sub_cancel_left, Nat.sub_self]
      have hP0 : ∀ j < 1, P.coeff j = 0 := by
        intro j hj; obtain rfl : j = 0 := by omega
        rw [hP_eq, Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_kmFirstPoly_zero,
          coeff_kmFirstPoly_zero, coeff_kmTailSubPoly_zero, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        ring
      have hP1 : P.coeff 1 < 0 := by
        rw [hP_eq, Polynomial.coeff_sub, Polynomial.coeff_sub,
          coeff_kmFirstPoly_succ (by omega : 1 ≤ k + 1) 0,
          coeff_kmTailSubPoly_succ 0 0, coeff_kmFirstPoly_succ hk1 0]
        simp
      have hPj : ∀ j, 3 ≤ j → 0 ≤ P.coeff j := by
        intro j hj; obtain ⟨d, rfl⟩ : ∃ d, j = d + 2 := ⟨j - 2, by omega⟩
        rw [hP_eq, Polynomial.coeff_sub, Polynomial.coeff_sub,
          coeff_kmFirstPoly_succ (by omega : 1 ≤ k + 1) (d + 1),
          coeff_kmTailSubPoly_succ 0 (d + 1), coeff_kmFirstPoly_succ hk1 (d + 1),
          Nat.choose_zero_succ, Nat.cast_zero, zero_div, sub_zero, Nat.add_sub_cancel]
        exact sub_nonneg.mpr (div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.choose_le_choose (d + 1) (Nat.sub_le k 1)) (by positivity))
      exact poly_eval_neg_of_coeff_neg_lt le_rfl (by omega) hP_deg hP0 hP1 hPj hr' hlt_r hPr
    · have hk1 : 1 ≤ k := by omega
      have hP_eq : P = (kmFirstPoly (n + 1) - kmTailSubPoly (n - k)) -
          (kmFirstPoly n - kmTailSubPoly (n - k - 1)) := by
        dsimp only [P]
        rw [poissonOrderPoly_eq_km_block hk1 (by omega : n + 1 ≤ 2 * k),
          poissonOrderPoly_eq_km_block hk1 (by omega : n ≤ 2 * k),
          ite_eq_right (by omega), ite_eq_right (by omega), show n + 1 - k - 1 = n - k by omega]
      have hPlow : ∀ j < 2, P.coeff j = 0 := by
        intro j hj; rcases j with _ | _ | j
        · rw [hP_eq, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
            coeff_kmFirstPoly_zero, coeff_kmFirstPoly_zero, coeff_kmTailSubPoly_zero,
            coeff_kmTailSubPoly_zero, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
        · rw [hP_eq, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
            coeff_kmFirstPoly_succ (by omega : 1 ≤ n + 1) 0,
            coeff_kmFirstPoly_succ (by omega : 1 ≤ n) 0,
            coeff_kmTailSubPoly_succ (n - k) 0, coeff_kmTailSubPoly_succ (n - k - 1) 0]; simp
        · omega
      have hP2 : P.coeff 2 < 0 := by
        rw [hP_eq, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
          coeff_kmFirstPoly_succ (by omega : 1 ≤ n + 1) 1,
          coeff_kmFirstPoly_succ (by omega : 1 ≤ n) 1,
          coeff_kmTailSubPoly_succ (n - k) 1, coeff_kmTailSubPoly_succ (n - k - 1) 1,
          Nat.add_sub_cancel, Nat.choose_one_right, Nat.choose_one_right, Nat.choose_one_right,
          Nat.choose_one_right, show (2 ! : ℝ) = 2 by norm_num, show (1 ! : ℝ) = 1 by norm_num]
        have h1 : ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) = 1 := by zify [show 1 ≤ n by omega]; ring
        have h2 : (((n - k : ℕ) : ℝ) - ((n - k - 1 : ℕ) : ℝ)) = 1 := by
          zify [show 1 ≤ n - k by omega]; ring
        linarith
      have hPj : ∀ j, 4 ≤ j → 0 ≤ P.coeff j := by
        intro j hj; obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
        rw [hP_eq, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
          coeff_kmFirstPoly_succ (by omega : 1 ≤ n + 1) (m + 1),
          coeff_kmFirstPoly_succ (by omega : 1 ≤ n) (m + 1),
          coeff_kmTailSubPoly_succ (n - k) (m + 1),
          coeff_kmTailSubPoly_succ (n - k - 1) (m + 1), Nat.add_sub_cancel]
        have hsub1 : (n.choose (m + 1) : ℝ) - ((n - 1).choose (m + 1) : ℝ) =
            ((n - 1).choose m : ℝ) := by
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          rw [Nat.add_sub_cancel, Nat.choose_succ_succ n' m]; push_cast; ring
        have hsub2 : ((n - k).choose (m + 1) : ℝ) - ((n - k - 1).choose (m + 1) : ℝ) =
            ((n - k - 1).choose m : ℝ) := by
          obtain ⟨s', hs'⟩ : ∃ s', n - k = s' + 1 := ⟨n - k - 1, by omega⟩
          rw [hs', Nat.add_sub_cancel, Nat.choose_succ_succ s' m]; push_cast; ring
        have hfac : ((m + 2)! : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm1_ne : ((m + 1)! : ℝ) ≠ 0 := by positivity
        rw [sub_sub_sub_comm, ← sub_div, ← sub_div, hsub1, hsub2, hfac,
          show ((n - 1).choose m : ℝ) / (((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ)) -
              ((n - k - 1).choose m : ℝ) / ((m + 1)! : ℝ) =
            (((n - 1).choose m : ℝ) - ((m + 2 : ℕ) : ℝ) * ((n - k - 1).choose m : ℝ)) /
              (((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ)) by field_simp]
        refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
        exact_mod_cast (nat_choose_two_add_le_choose (by omega : 2 ≤ m)).trans
          (Nat.choose_le_choose m (by omega : 2 * (n - k - 1) + 2 ≤ n - 1))
      exact poly_eval_neg_of_coeff_neg_lt (by decide : 2 ≤ 3) (by omega) hP_deg hPlow hP2 hPj
        hr' hlt_r hPr

private lemma not_strictAnti_tail_zero {r : ℝ}
    (hdec : ∀ n : ℕ, 0 ≤ n → poissonOrderScaledPMF 0 r (n + 1) < poissonOrderScaledPMF 0 r n) :
    False := by
  have h1 := hdec 1 (Nat.zero_le 1)
  rw [poissonOrderScaledPMF_def, poissonOrderScaledPMF_def,
    poissonOrderPoly_zero_order (by decide : 1 ≤ 2),
    poissonOrderPoly_zero_order (by decide : 1 ≤ 1), Polynomial.eval_zero] at h1
  exact lt_irrefl 0 h1

private lemma poissonOrderScaledPMF_strictAnti_tail_downward {k : ℕ} {r' r : ℝ}
    (hr' : 0 < r') (hrr' : r' ≤ r)
    (hdec : ∀ n : ℕ, k ≤ n →
      poissonOrderScaledPMF k r (n + 1) < poissonOrderScaledPMF k r n) :
    ∀ n : ℕ, k ≤ n → poissonOrderScaledPMF k r' (n + 1) < poissonOrderScaledPMF k r' n := by
  rcases k with _ | _ | k'
  · exact False.elim (not_strictAnti_tail_zero hdec)
  · have h2 : poissonOrderScaledPMF 1 r 2 < poissonOrderScaledPMF 1 r 1 := hdec 1 le_rfl
    rw [poissonOrderScaledPMF_one, poissonOrderScaledPMF_one] at h2
    have hr_lt : r < 2 := by
      have : (2 : ℝ)⁻¹ * r ^ 2 < r := by simpa [Nat.factorial] using h2
      nlinarith
    intro n hn
    rw [poissonOrderScaledPMF_one, poissonOrderScaledPMF_one]
    have hr'_lt : r' < (n : ℝ) + 1 := by
      have hn' : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      linarith
    have hfac : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnf_ne : (n ! : ℝ) ≠ 0 := by positivity
    rw [hfac, pow_succ', show (((n : ℝ) + 1) * (n ! : ℝ))⁻¹ * (r' * r' ^ n) =
        (r' / ((n : ℝ) + 1)) * ((n ! : ℝ)⁻¹ * r' ^ n) by field_simp]
    exact mul_lt_of_lt_one_left (mul_pos (by positivity) (pow_pos hr' n))
      ((div_lt_one (by positivity)).mpr hr'_lt)
  · exact poissonOrderScaledPMF_strictAnti_tail_of_init (by omega) hr' fun n hn1 hn2 ↦
      poissonOrderScaledPMF_block_step_strictMono (by omega) hn1 hn2 hr' hrr' (hdec n hn1)

/-- Any positive rate `r` at which `n ↦ poissonOrderPMF k r n` decreases strictly on `n ≥ k`
satisfies `(r : ℝ) < 4 / (k + 1)` (when `1 ≤ k`). -/
theorem lt_four_div_succ_of_strictAnti_tail {k : ℕ} (hk : 1 ≤ k) {r : ℝ≥0} (hr : 0 < r)
    (hdec : ∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n) :
    (r : ℝ) < 4 / ((k : ℝ) + 1) :=
  lt_four_div_succ_of_scaled_strictAnti_tail hk (NNReal.coe_pos.mpr hr)
    (poissonOrderScaledPMF_strictAnti_iff_pmf.mp hdec)

private lemma le_of_Ioo_le {Λ B : ℝ} (hΛ : 0 < Λ)
    (h : ∀ ⦃r : ℝ≥0⦄, 0 < r → (r : ℝ) < Λ → (r : ℝ) ≤ B) : Λ ≤ B := by
  by_contra hgt; push Not at hgt
  set y := max (Λ / 2) ((B + Λ) / 2)
  have hy0 : 0 < y := by linarith [hΛ, le_max_left (Λ / 2) ((B + Λ) / 2)]
  let ry : ℝ≥0 := ⟨y, hy0.le⟩
  have hle := h (r := ry) (NNReal.coe_pos.mp hy0) (max_lt (by linarith) (by linarith))
  have hy_gt : B < y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  change y ≤ B at hle; linarith

/-- Equality between `poissonOrderDecSup k` and the supremum of all pointwise positive rates `r`
for which `n ↦ poissonOrderPMF k r n` is strictly decreasing on `n ≥ k`. -/
theorem poissonOrderDecSup_eq_pointwise_sSup (k : ℕ) :
    poissonOrderDecSup k =
      sSup {x : ℝ | ∃ r : ℝ≥0, (r : ℝ) = x ∧ 0 < r ∧
        ∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n} := by
  let S₁ : Set ℝ := {Λ : ℝ | 0 < Λ ∧ ∀ ⦃r : ℝ≥0⦄, 0 < r → (r : ℝ) < Λ →
    ∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n}
  let S₂ : Set ℝ := {x : ℝ | ∃ r : ℝ≥0, (r : ℝ) = x ∧ 0 < r ∧
    ∀ n : ℕ, k ≤ n → poissonOrderPMF k r (n + 1) < poissonOrderPMF k r n}
  change sSup S₁ = sSup S₂
  rcases k with _ | k
  · have hS1 : S₁ = ∅ := by
      ext Λ; simp only [S₁, Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_and]
      intro hΛ hfor
      let r : ℝ≥0 := ⟨Λ / 2, by linarith⟩
      have hr0 : 0 < r := NNReal.coe_pos.mp (by change 0 < Λ / 2; linarith)
      have hrΛ : (r : ℝ) < Λ := by change Λ / 2 < Λ; linarith
      exact not_strictAnti_tail_zero (poissonOrderScaledPMF_strictAnti_iff_pmf.mp (hfor hr0 hrΛ))
    have hS2 : S₂ = ∅ := by
      ext x; simp only [S₂, Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
      rintro ⟨r, _, _, hfor⟩
      exact not_strictAnti_tail_zero (poissonOrderScaledPMF_strictAnti_iff_pmf.mp hfor)
    rw [hS1, hS2]
  · set m := k + 1
    have hm : 1 ≤ m := Nat.succ_pos k
    have hBdd2 : BddAbove S₂ := ⟨4 / ((m : ℝ) + 1), fun x ⟨r, hr, hr0, hdec⟩ ↦
      hr ▸ (lt_four_div_succ_of_strictAnti_tail hm hr0 hdec).le⟩
    have hBdd1 : BddAbove S₁ := ⟨4 / ((m : ℝ) + 1), fun Λ hΛ ↦ le_of_Ioo_le hΛ.1 fun r hr0 hrΛ ↦
      (lt_four_div_succ_of_strictAnti_tail hm hr0 (hΛ.2 hr0 hrΛ)).le⟩
    have hS2_sub_S1 : S₂ ⊆ S₁ := fun x ⟨r, hr, hr0, hdec⟩ ↦ hr ▸
      ⟨NNReal.coe_pos.mpr hr0, fun r' hr'0 hr'lt ↦ poissonOrderScaledPMF_strictAnti_iff_pmf.mpr
        (poissonOrderScaledPMF_strictAnti_tail_downward (NNReal.coe_pos.mpr hr'0) hr'lt.le
          (poissonOrderScaledPMF_strictAnti_iff_pmf.mp hdec))⟩
    refine le_antisymm ?_ ?_
    · by_cases hne1 : S₁.Nonempty
      · exact csSup_le hne1 fun Λ hΛ ↦ le_of_Ioo_le hΛ.1 fun r hr0 hrΛ ↦
          le_csSup hBdd2 ⟨r, rfl, hr0, hΛ.2 hr0 hrΛ⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne1, Real.sSup_empty]
        exact Real.sSup_nonneg fun _ ⟨r, hr, _, _⟩ ↦ hr ▸ r.coe_nonneg
    · by_cases hne2 : S₂.Nonempty
      · exact csSup_le_csSup hBdd1 hne2 hS2_sub_S1
      · rw [Set.not_nonempty_iff_eq_empty.mp hne2, Real.sSup_empty]
        exact poissonOrderDecSup_nonneg m

/-- Upper bound `poissonOrderDecSup k ≤ 4 / (k + 1)` for all `k : ℕ`. -/
theorem poissonOrderDecSup_le_four_div_succ (k : ℕ) :
    poissonOrderDecSup k ≤ 4 / ((k : ℝ) + 1) := by
  rw [poissonOrderDecSup_eq_pointwise_sSup]
  rcases k with _ | k
  · have hempty : {x : ℝ | ∃ r : ℝ≥0, (r : ℝ) = x ∧ 0 < r ∧
        ∀ n : ℕ, 0 ≤ n → poissonOrderPMF 0 r (n + 1) < poissonOrderPMF 0 r n} = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
      rintro ⟨r, _, _, hfor⟩
      exact not_strictAnti_tail_zero (poissonOrderScaledPMF_strictAnti_iff_pmf.mp hfor)
    rw [hempty, Real.sSup_empty]; positivity
  · set m := k + 1
    by_cases hne : ({x : ℝ | ∃ r : ℝ≥0, (r : ℝ) = x ∧ 0 < r ∧
        ∀ n : ℕ, m ≤ n → poissonOrderPMF m r (n + 1) < poissonOrderPMF m r n}).Nonempty
    · exact csSup_le hne fun x ⟨r, hr, hr0, hdec⟩ ↦
        hr ▸ (lt_four_div_succ_of_strictAnti_tail (Nat.succ_pos k) hr0 hdec).le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; positivity

/-! ### Backward finite differences `poissonOrderBackwardDiff` -/

/-- The `m`-th backward finite difference of `n ↦ poissonOrderScaledPMF k r n`:
`Δ_m(n) = ∑ j ∈ Finset.range (m + 1), (-1)^j * (m.choose j) * h_k(n - j; r)`. -/
def poissonOrderBackwardDiff (k : ℕ) (r : ℝ) (m n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) * poissonOrderScaledPMF k r (n - j)

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderBackwardDiff`. -/
lemma poissonOrderBackwardDiff_def (k : ℕ) (r : ℝ) (m n : ℕ) :
    poissonOrderBackwardDiff k r m n =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * poissonOrderScaledPMF k r (n - j) :=
  rfl

/-- Order-`0` backward finite difference: `Δ_0(n) = h_k(n; r)`. -/
@[simp]
theorem poissonOrderBackwardDiff_zero (k : ℕ) (r : ℝ) (n : ℕ) :
    poissonOrderBackwardDiff k r 0 n = poissonOrderScaledPMF k r n := by
  simp [poissonOrderBackwardDiff_def]

/-- Order-`1` backward finite difference for `1 ≤ n`: `Δ_1(n) = h_k(n; r) - h_k(n - 1; r)`. -/
theorem poissonOrderBackwardDiff_one (k : ℕ) (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    poissonOrderBackwardDiff k r 1 n =
      poissonOrderScaledPMF k r n - poissonOrderScaledPMF k r (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [poissonOrderBackwardDiff_def, Finset.sum_range_succ, Finset.sum_range_one]; simp; ring

/-- Order-`2` backward finite difference for `2 ≤ n`:
`Δ_2(n) = h_k(n; r) - 2 * h_k(n - 1; r) + h_k(n - 2; r)`. -/
theorem poissonOrderBackwardDiff_two (k : ℕ) (r : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    poissonOrderBackwardDiff k r 2 n =
      poissonOrderScaledPMF k r n - 2 * poissonOrderScaledPMF k r (n - 1) +
        poissonOrderScaledPMF k r (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [poissonOrderBackwardDiff_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]; norm_num [Nat.choose]; ring

/-- Recursive step for backward finite differences (`1 ≤ n`):
`Δ_{m + 1}(n) = Δ_m(n) - Δ_m(n - 1)`. -/
theorem poissonOrderBackwardDiff_succ (k : ℕ) (r : ℝ) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    poissonOrderBackwardDiff k r (m + 1) n =
      poissonOrderBackwardDiff k r m n - poissonOrderBackwardDiff k r m (n - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [poissonOrderBackwardDiff_def, poissonOrderBackwardDiff_def, poissonOrderBackwardDiff_def,
    Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_mul,
    Nat.sub_zero, Nat.add_sub_cancel]
  have h1 : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℝ) *
        poissonOrderScaledPMF k r (n' + 1 - (j + 1)) =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (j + 1) * (m.choose j : ℝ) *
          poissonOrderScaledPMF k r (n' + 1 - (j + 1)) +
        ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) *
          poissonOrderScaledPMF k r (n' + 1 - (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add]; ring
  have h2 : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) *
        poissonOrderScaledPMF k r (n' + 1 - (j + 1)) + poissonOrderScaledPMF k r (n' + 1) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * poissonOrderScaledPMF k r (n' + 1 - j) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero,
      mul_zero, zero_mul, add_zero]
    conv_rhs => rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero,
      one_mul, one_mul, Nat.sub_zero]
  have h3 : ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (j + 1) * (m.choose j : ℝ) *
        poissonOrderScaledPMF k r (n' + 1 - (j + 1)) =
      -∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (m.choose j : ℝ) * poissonOrderScaledPMF k r (n' - j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Nat.succ_sub_succ, pow_succ]; ring
  rw [h1]; linarith [h2, h3]

/-- Identification of the backward finite difference with the iterated Mathlib forward difference
`fwdDiff 1`: for `m ≤ n`, `Δ_m(n) = (fwdDiff 1)^[m] (poissonOrderScaledPMF k r) (n - m)`. -/
theorem poissonOrderBackwardDiff_eq_iterate_fwdDiff (k : ℕ) (r : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    poissonOrderBackwardDiff k r m n =
      (fwdDiff (1 : ℕ))^[m] (poissonOrderScaledPMF k r) (n - m) := by
  rw [fwdDiff_iter_eq_sum_shift, poissonOrderBackwardDiff_def]
  exact Finset.sum_bij (fun j _ ↦ m - j)
    (fun j hj ↦ Finset.mem_range.mpr (by have hj' := Finset.mem_range.mp hj; omega))
    (fun a ha b hb hab ↦ by
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; omega)
    (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have hj' := Finset.mem_range.mp hj; omega), by
      have hj' := Finset.mem_range.mp hj; omega⟩)
    (fun j hj ↦ by
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.choose_symm hj_le, show m - (m - j) = j by omega, smul_eq_mul,
        show n - m + (m - j) * 1 = n - j by omega, zsmul_eq_mul]
      push_cast; ring)

end ProbabilityTheory
