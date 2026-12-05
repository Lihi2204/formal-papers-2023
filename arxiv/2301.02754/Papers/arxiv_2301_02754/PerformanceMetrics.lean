module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Yi-Shan Wong, "On
   Frequency-Based Optimal Portfolio with Transaction Costs", arXiv:2301.02754 (v1),
   https://arxiv.org/abs/2301.02754, DOI: https://doi.org/10.1109/LCSYS.2023.3334951. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Realized Portfolio Trading Performance Metrics

This module formalizes the realized portfolio performance evaluation metrics used in the empirical
trading studies of Hsieh and Wong (`arXiv:2301.02754v1`) for a discrete-time account value
trajectory `V : ℕ → ℝ`:

1. **Per-period, cumulative, and logarithmic returns**:
   - `Papers.arxiv_2301_02754.realizedPeriodReturn`: per-period realized portfolio return
     `(V (k + 1) - V k) / V k`, with gross return multiplicative identity
     `Papers.arxiv_2301_02754.one_add_realizedPeriodReturn`.
   - `Papers.arxiv_2301_02754.realizedCumulativeReturn`: `N`-period cumulative rate of return
     `(V N - V 0) / V 0`, with compounding product identity
     `Papers.arxiv_2301_02754.one_add_realizedCumulativeReturn_eq_prod`.
   - `Papers.arxiv_2301_02754.realizedLogReturn`: `N`-period realized logarithmic return
     `Real.log (V N / V 0)`, with additive log-return decomposition
     `Papers.arxiv_2301_02754.realizedLogReturn_eq_sum_log` and the bound
     `Papers.arxiv_2301_02754.realizedLogReturn_le_realizedCumulativeReturn`.
2. **Running maximum and maximum percentage drawdown**:
   - `Papers.arxiv_2301_02754.runningMaxValue`: running peak account value over `0, ..., k`,
     with evaluation at `0`, domination bounds, positivity preservation, and monotonicity.
   - `Papers.arxiv_2301_02754.maxPercentageDrawdown`: maximum percentage drawdown over
     `0, ..., N`, with nonnegativity, upper bound `1` under nonnegative trajectories, and vanishing
     under monotone nondecreasing trajectories.
3. **Sample mean return, return volatility, and Sharpe ratios**:
   - `Papers.arxiv_2301_02754.sampleMeanReturn`: sample mean of per-period realized returns.
   - `Papers.arxiv_2301_02754.sampleReturnVolatility`: Bessel-corrected sample standard deviation
     of per-period realized returns, with nonnegativity and vanishing for constant period returns.
   - `Papers.arxiv_2301_02754.realizedSharpeRatio` and
     `Papers.arxiv_2301_02754.horizonSharpeRatio`: per-period and `N`-period Sharpe ratios
     relative to a risk-free rate `r_f`, with strict positivity criteria.

## Main declarations

* `Papers.arxiv_2301_02754.realizedPeriodReturn`,
  `Papers.arxiv_2301_02754.realizedPeriodReturn_def`,
  `Papers.arxiv_2301_02754.realizedPeriodReturn_apply`,
  `Papers.arxiv_2301_02754.one_add_realizedPeriodReturn`
* `Papers.arxiv_2301_02754.realizedCumulativeReturn`,
  `Papers.arxiv_2301_02754.realizedCumulativeReturn_def`,
  `Papers.arxiv_2301_02754.realizedCumulativeReturn_apply`,
  `Papers.arxiv_2301_02754.one_add_realizedCumulativeReturn_eq_prod`
* `Papers.arxiv_2301_02754.realizedLogReturn`,
  `Papers.arxiv_2301_02754.realizedLogReturn_def`,
  `Papers.arxiv_2301_02754.realizedLogReturn_apply`,
  `Papers.arxiv_2301_02754.realizedLogReturn_eq_sum_log`,
  `Papers.arxiv_2301_02754.realizedLogReturn_le_realizedCumulativeReturn`
* `Papers.arxiv_2301_02754.runningMaxValue`,
  `Papers.arxiv_2301_02754.runningMaxValue_def`,
  `Papers.arxiv_2301_02754.runningMaxValue_zero`,
  `Papers.arxiv_2301_02754.le_runningMaxValue`,
  `Papers.arxiv_2301_02754.self_le_runningMaxValue`,
  `Papers.arxiv_2301_02754.runningMaxValue_pos`,
  `Papers.arxiv_2301_02754.runningMaxValue_mono`
* `Papers.arxiv_2301_02754.maxPercentageDrawdown`,
  `Papers.arxiv_2301_02754.maxPercentageDrawdown_def`,
  `Papers.arxiv_2301_02754.le_maxPercentageDrawdown`,
  `Papers.arxiv_2301_02754.maxPercentageDrawdown_nonneg`,
  `Papers.arxiv_2301_02754.maxPercentageDrawdown_le_one`,
  `Papers.arxiv_2301_02754.maxPercentageDrawdown_eq_zero_of_monotone`
* `Papers.arxiv_2301_02754.sampleMeanReturn`,
  `Papers.arxiv_2301_02754.sampleMeanReturn_def`,
  `Papers.arxiv_2301_02754.sampleMeanReturn_apply`
* `Papers.arxiv_2301_02754.sampleReturnVolatility`,
  `Papers.arxiv_2301_02754.sampleReturnVolatility_def`,
  `Papers.arxiv_2301_02754.sampleReturnVolatility_nonneg`,
  `Papers.arxiv_2301_02754.sampleReturnVolatility_eq_zero_of_const`
* `Papers.arxiv_2301_02754.realizedSharpeRatio`,
  `Papers.arxiv_2301_02754.horizonSharpeRatio`,
  `Papers.arxiv_2301_02754.realizedSharpeRatio_def`,
  `Papers.arxiv_2301_02754.horizonSharpeRatio_def`,
  `Papers.arxiv_2301_02754.realizedSharpeRatio_pos_of_gt`,
  `Papers.arxiv_2301_02754.horizonSharpeRatio_pos_of_gt`

## Source correspondence

Anchored to `main_arxiv.tex` (`arXiv:2301.02754v1`):
* `\label{section: illustrative examples}`: empirical evaluation of portfolio strategies across
  rebalancing frequencies and transaction cost regimes.
* `\label{example: Trading Performance with Different Rebalancing Periods}`: realized per-period
  return, cumulative rate of return, realized logarithmic return, running peak value, maximum
  percentage drawdown, sample mean return, sample return volatility, per-period realized Sharpe
  ratio, and `N`-period horizon Sharpe ratio.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02754

/-! ### Per-period, cumulative, and logarithmic returns -/

/-- Per-period realized portfolio return `(V (k + 1) - V k) / V k` over period `k` for an
account value trajectory `V : ℕ → ℝ`. -/
noncomputable def realizedPeriodReturn (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  (V (k + 1) - V k) / V k

/-- Functional definitional identity for `realizedPeriodReturn`. -/
theorem realizedPeriodReturn_def (V : ℕ → ℝ) :
    realizedPeriodReturn V = fun k ↦ (V (k + 1) - V k) / V k := rfl

/-- Pointwise evaluation formula for `realizedPeriodReturn`. -/
@[simp, grind =]
theorem realizedPeriodReturn_apply (V : ℕ → ℝ) (k : ℕ) :
    realizedPeriodReturn V k = (V (k + 1) - V k) / V k := rfl

/-- When `V k ≠ 0`, `1` plus the realized period return equals the gross return ratio
`V (k + 1) / V k`. -/
theorem one_add_realizedPeriodReturn {V : ℕ → ℝ} {k : ℕ} (hV : V k ≠ 0) :
    1 + realizedPeriodReturn V k = V (k + 1) / V k := by
  rw [realizedPeriodReturn_apply, one_add_div hV, add_sub_cancel]

/-- Realized cumulative rate of return `(V N - V 0) / V 0` over `N` periods for an account value
trajectory `V : ℕ → ℝ`. -/
noncomputable def realizedCumulativeReturn (V : ℕ → ℝ) (N : ℕ) : ℝ :=
  (V N - V 0) / V 0

/-- Functional definitional identity for `realizedCumulativeReturn`. -/
theorem realizedCumulativeReturn_def (V : ℕ → ℝ) :
    realizedCumulativeReturn V = fun N ↦ (V N - V 0) / V 0 := rfl

/-- Pointwise evaluation formula for `realizedCumulativeReturn`. -/
@[simp, grind =]
theorem realizedCumulativeReturn_apply (V : ℕ → ℝ) (N : ℕ) :
    realizedCumulativeReturn V N = (V N - V 0) / V 0 := rfl

/-- If `V k ≠ 0` for all `k ≤ N`, then `1` plus the `N`-period cumulative return equals the
product of the gross period returns `1 + realizedPeriodReturn V k` over `k ∈ Finset.range N`. -/
theorem one_add_realizedCumulativeReturn_eq_prod {V : ℕ → ℝ} {N : ℕ} (hV : ∀ k ≤ N, V k ≠ 0) :
    1 + realizedCumulativeReturn V N = ∏ k ∈ Finset.range N, (1 + realizedPeriodReturn V k) := by
  rw [realizedCumulativeReturn_apply, one_add_div (hV 0 (Nat.zero_le N)), add_sub_cancel]
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty, div_self (hV 0 le_rfl)]
  | succ n ih =>
    have hn : ∀ k ≤ n, V k ≠ 0 := fun k hk ↦ hV k (Nat.le_succ_of_le hk)
    rw [Finset.prod_range_succ, ← ih hn,
      one_add_realizedPeriodReturn (hV n (Nat.le_succ n)),
      mul_comm, div_mul_div_cancel₀ (hV n (Nat.le_succ n))]

/-- Realized logarithmic return `Real.log (V N / V 0)` over `N` periods for an account value
trajectory `V : ℕ → ℝ`. -/
noncomputable def realizedLogReturn (V : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.log (V N / V 0)

/-- Functional definitional identity for `realizedLogReturn`. -/
theorem realizedLogReturn_def (V : ℕ → ℝ) :
    realizedLogReturn V = fun N ↦ Real.log (V N / V 0) := rfl

/-- Pointwise evaluation formula for `realizedLogReturn`. -/
@[simp, grind =]
theorem realizedLogReturn_apply (V : ℕ → ℝ) (N : ℕ) :
    realizedLogReturn V N = Real.log (V N / V 0) := rfl

/-- If `0 < V k` for all `k ≤ N`, then the `N`-period realized logarithmic return equals the sum
of the single-period logarithmic returns `Real.log (1 + realizedPeriodReturn V k)` over
`k ∈ Finset.range N`. -/
theorem realizedLogReturn_eq_sum_log {V : ℕ → ℝ} {N : ℕ} (hV : ∀ k ≤ N, 0 < V k) :
    realizedLogReturn V N = ∑ k ∈ Finset.range N, Real.log (1 + realizedPeriodReturn V k) := by
  have hne : ∀ k ≤ N, V k ≠ 0 := fun k hk ↦ (hV k hk).ne'
  have hprod : V N / V 0 = ∏ k ∈ Finset.range N, (1 + realizedPeriodReturn V k) := by
    rw [← one_add_realizedCumulativeReturn_eq_prod hne, realizedCumulativeReturn_apply,
      one_add_div (hne 0 (Nat.zero_le N)), add_sub_cancel]
  rw [realizedLogReturn_apply, hprod, Real.log_prod]
  intro k hk
  have hk_lt : k < N := Finset.mem_range.mp hk
  rw [one_add_realizedPeriodReturn (hne k hk_lt.le)]
  exact div_ne_zero (hne (k + 1) hk_lt) (hne k hk_lt.le)

/-- When `0 < V 0` and `0 < V N`, the `N`-period realized logarithmic return is bounded above by
the `N`-period realized cumulative return. -/
theorem realizedLogReturn_le_realizedCumulativeReturn {V : ℕ → ℝ} {N : ℕ}
    (hV0 : 0 < V 0) (hVN : 0 < V N) :
    realizedLogReturn V N ≤ realizedCumulativeReturn V N := by
  rw [realizedLogReturn_apply, realizedCumulativeReturn_apply]
  calc Real.log (V N / V 0)
      ≤ V N / V 0 - 1 := Real.log_le_sub_one_of_pos (div_pos hVN hV0)
    _ = (V N - V 0) / V 0 := div_sub_one hV0.ne'

/-! ### Running maximum and maximum percentage drawdown -/

/-- Running maximum account value up to stage `k` for an account value trajectory `V : ℕ → ℝ`. -/
noncomputable def runningMaxValue (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one V

/-- Definitional unfolding of `runningMaxValue`. -/
theorem runningMaxValue_def (V : ℕ → ℝ) (k : ℕ) :
    runningMaxValue V k = (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one V := rfl

/-- At time `0`, the running maximum account value equals the initial account value `V 0`. -/
@[simp, grind =]
theorem runningMaxValue_zero (V : ℕ → ℝ) : runningMaxValue V 0 = V 0 := by
  simp only [runningMaxValue_def, zero_add, Finset.range_one, Finset.sup'_singleton]

/-- For every stage `i ≤ k`, the account value `V i` is bounded above by
`runningMaxValue V k`. -/
theorem le_runningMaxValue (V : ℕ → ℝ) {i k : ℕ} (hik : i ≤ k) :
    V i ≤ runningMaxValue V k :=
  Finset.le_sup' V (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))

/-- At every stage `k`, the current account value `V k` is bounded above by
`runningMaxValue V k`. -/
theorem self_le_runningMaxValue (V : ℕ → ℝ) (k : ℕ) : V k ≤ runningMaxValue V k :=
  le_runningMaxValue V le_rfl

/-- If the initial account value `V 0` is strictly positive, then `runningMaxValue V k` is
strictly positive at every stage `k`. -/
theorem runningMaxValue_pos {V : ℕ → ℝ} (hV0 : 0 < V 0) (k : ℕ) : 0 < runningMaxValue V k :=
  lt_of_lt_of_le hV0 (le_runningMaxValue V (Nat.zero_le k))

/-- The running maximum account value `runningMaxValue V` is monotone nondecreasing in the stage
index. -/
theorem runningMaxValue_mono (V : ℕ → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    runningMaxValue V k₁ ≤ runningMaxValue V k₂ :=
  Finset.sup'_mono V (Finset.range_mono (Nat.succ_le_succ hk)) _

/-- Maximum percentage drawdown over stages `0, ..., N` for an account value trajectory
`V : ℕ → ℝ`. -/
noncomputable def maxPercentageDrawdown (V : ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    (fun k ↦ (runningMaxValue V k - V k) / runningMaxValue V k)

/-- Definitional unfolding of `maxPercentageDrawdown`. -/
theorem maxPercentageDrawdown_def (V : ℕ → ℝ) (N : ℕ) :
    maxPercentageDrawdown V N = (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ (runningMaxValue V k - V k) / runningMaxValue V k) := rfl

/-- For every stage `k ≤ N`, the relative drawdown
`(runningMaxValue V k - V k) / runningMaxValue V k` is bounded above by
`maxPercentageDrawdown V N`. -/
theorem le_maxPercentageDrawdown (V : ℕ → ℝ) {k N : ℕ} (hk : k ≤ N) :
    (runningMaxValue V k - V k) / runningMaxValue V k ≤ maxPercentageDrawdown V N :=
  Finset.le_sup' (fun j ↦ (runningMaxValue V j - V j) / runningMaxValue V j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- When `0 < V 0`, the maximum percentage drawdown over any horizon `N` is nonnegative. -/
theorem maxPercentageDrawdown_nonneg {V : ℕ → ℝ} (hV0 : 0 < V 0) (N : ℕ) :
    0 ≤ maxPercentageDrawdown V N := by
  have hpos : 0 < runningMaxValue V 0 := runningMaxValue_pos hV0 0
  have h0 : 0 ≤ (runningMaxValue V 0 - V 0) / runningMaxValue V 0 :=
    div_nonneg (sub_nonneg.mpr (self_le_runningMaxValue V 0)) hpos.le
  exact le_trans h0 (le_maxPercentageDrawdown V (Nat.zero_le N))

/-- If `0 < V 0` and `0 ≤ V k` for all `k ≤ N`, then `maxPercentageDrawdown V N ≤ 1`. -/
theorem maxPercentageDrawdown_le_one {V : ℕ → ℝ} {N : ℕ} (hV0 : 0 < V 0)
    (hV : ∀ k ≤ N, 0 ≤ V k) : maxPercentageDrawdown V N ≤ 1 := by
  rw [maxPercentageDrawdown_def]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpos : 0 < runningMaxValue V k := runningMaxValue_pos hV0 k
  exact (div_le_one hpos).mpr (sub_le_self _ (hV k hkN))

/-- If `0 < V 0` and `V` is monotone nondecreasing, then `maxPercentageDrawdown V N = 0` for
every horizon `N`. -/
theorem maxPercentageDrawdown_eq_zero_of_monotone {V : ℕ → ℝ} (hV0 : 0 < V 0)
    (hmono : Monotone V) (N : ℕ) : maxPercentageDrawdown V N = 0 := by
  refine le_antisymm ?_ (maxPercentageDrawdown_nonneg hV0 N)
  rw [maxPercentageDrawdown_def]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have hmax : runningMaxValue V k = V k := by
    refine le_antisymm ?_ (self_le_runningMaxValue V k)
    exact Finset.sup'_le _ _ fun i hi ↦ hmono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [hmax, sub_self, zero_div]

/-! ### Sample mean return, return volatility, and Sharpe ratios -/

/-- Sample mean of the per-period realized portfolio returns over periods `0, ..., N - 1`. -/
noncomputable def sampleMeanReturn (V : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, realizedPeriodReturn V k

/-- Functional definitional identity for `sampleMeanReturn`. -/
theorem sampleMeanReturn_def (V : ℕ → ℝ) :
    sampleMeanReturn V =
      fun (N : ℕ) ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, realizedPeriodReturn V k :=
  rfl

/-- Pointwise evaluation formula for `sampleMeanReturn`. -/
@[simp, grind =]
theorem sampleMeanReturn_apply (V : ℕ → ℝ) (N : ℕ) :
    sampleMeanReturn V N = (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, realizedPeriodReturn V k := rfl

/-- Sample standard deviation (volatility) of the per-period realized portfolio returns over
`N` periods, using the `N - 1` Bessel-corrected denominator. -/
noncomputable def sampleReturnVolatility (V : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.sqrt ((1 / ((N - 1 : ℕ) : ℝ)) *
    ∑ k ∈ Finset.range N, (realizedPeriodReturn V k - sampleMeanReturn V N) ^ 2)

/-- Definitional unfolding of `sampleReturnVolatility`. -/
theorem sampleReturnVolatility_def (V : ℕ → ℝ) (N : ℕ) :
    sampleReturnVolatility V N = Real.sqrt ((1 / ((N - 1 : ℕ) : ℝ)) *
      ∑ k ∈ Finset.range N, (realizedPeriodReturn V k - sampleMeanReturn V N) ^ 2) := rfl

/-- The sample return volatility `sampleReturnVolatility V N` is always nonnegative. -/
theorem sampleReturnVolatility_nonneg (V : ℕ → ℝ) (N : ℕ) : 0 ≤ sampleReturnVolatility V N := by
  rw [sampleReturnVolatility_def]
  exact Real.sqrt_nonneg _

/-- If `2 ≤ N` and the realized period return is constant equal to `r` across all periods
`k < N`, then `sampleReturnVolatility V N = 0`. -/
theorem sampleReturnVolatility_eq_zero_of_const {V : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N) {r : ℝ}
    (hconst : ∀ k < N, realizedPeriodReturn V k = r) :
    sampleReturnVolatility V N = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmean : sampleMeanReturn V N = r := by
    rw [sampleMeanReturn_apply,
      Finset.sum_congr rfl fun k hk ↦ hconst k (Finset.mem_range.mp hk)]
    simp [hN_ne]
  rw [sampleReturnVolatility_def]
  have hsum : ∑ k ∈ Finset.range N, (realizedPeriodReturn V k - sampleMeanReturn V N) ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [hconst k (Finset.mem_range.mp hk), hmean, sub_self, sq_eq_zero_iff]
  rw [hsum, mul_zero, Real.sqrt_zero]

/-- Per-period realized Sharpe ratio `(sampleMeanReturn V N - r_f) / sampleReturnVolatility V N`
relative to a per-period risk-free rate `r_f`. -/
noncomputable def realizedSharpeRatio (V : ℕ → ℝ) (r_f : ℝ) (N : ℕ) : ℝ :=
  (sampleMeanReturn V N - r_f) / sampleReturnVolatility V N

/-- Horizon-scaled `N`-period Sharpe ratio `Real.sqrt N * realizedSharpeRatio V r_f N`. -/
noncomputable def horizonSharpeRatio (V : ℕ → ℝ) (r_f : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (N : ℝ) * realizedSharpeRatio V r_f N

/-- Definitional unfolding of `realizedSharpeRatio`. -/
theorem realizedSharpeRatio_def (V : ℕ → ℝ) (r_f : ℝ) (N : ℕ) :
    realizedSharpeRatio V r_f N = (sampleMeanReturn V N - r_f) / sampleReturnVolatility V N := rfl

/-- Definitional unfolding of `horizonSharpeRatio`. -/
theorem horizonSharpeRatio_def (V : ℕ → ℝ) (r_f : ℝ) (N : ℕ) :
    horizonSharpeRatio V r_f N = Real.sqrt (N : ℝ) * realizedSharpeRatio V r_f N := rfl

/-- If the sample mean return exceeds the risk-free rate `r_f` and the sample return volatility
is strictly positive, then the per-period realized Sharpe ratio is strictly positive. -/
theorem realizedSharpeRatio_pos_of_gt {V : ℕ → ℝ} {r_f : ℝ} {N : ℕ}
    (hmean : r_f < sampleMeanReturn V N) (hvol : 0 < sampleReturnVolatility V N) :
    0 < realizedSharpeRatio V r_f N := by
  rw [realizedSharpeRatio_def]
  exact div_pos (sub_pos.mpr hmean) hvol

/-- If `2 ≤ N`, the sample mean return exceeds the risk-free rate `r_f`, and the sample return
volatility is strictly positive, then the `N`-period horizon Sharpe ratio is strictly positive. -/
theorem horizonSharpeRatio_pos_of_gt {V : ℕ → ℝ} {r_f : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hmean : r_f < sampleMeanReturn V N) (hvol : 0 < sampleReturnVolatility V N) :
    0 < horizonSharpeRatio V r_f N := by
  rw [horizonSharpeRatio_def]
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_two hN)
  exact mul_pos (Real.sqrt_pos.mpr hN_pos) (realizedSharpeRatio_pos_of_gt hmean hvol)

end Papers.arxiv_2301_02754
