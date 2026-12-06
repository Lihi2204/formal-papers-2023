module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chung-Han Hsieh, "On Data-Driven Drawdown Control with Restart Mechanism in Trading",
arXiv:2303.02613 (v1, submitted 2023-03-05; DOI: 10.1016/j.ifacol.2023.10.219),
https://arxiv.org/abs/2303.02613. Original paper copyright (c) 2023 Chung-Han Hsieh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2303_02613.RestartProtection
public import PaperLib.Statistics.Nonparametric.HigherMoments

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cumulative Return, Sharpe Ratio, and Transaction-Cost Comparisons

Formalization of the trading performance metrics (cumulative rate of return, per-period Sharpe
ratio, and $N$-period Sharpe ratio), positive wealth-scaling invariance, proportional
transaction-cost wealth recursion, and trajectory witnesses comparing cash-financed drawdown
modulation with and without restart from Section 4 of Chung-Han Hsieh,
*On Data-Driven Drawdown Control with Restart Mechanism in Trading* (`arXiv:2303.02613v1`).

## Main declarations

- **Cumulative rate of return**:
  - `Papers.arxiv_2303_02613.cumulativeReturn`,
    `Papers.arxiv_2303_02613.cumulativeReturn_zero`,
    `Papers.arxiv_2303_02613.cumulativeReturn_eq_div_sub_one`,
    `Papers.arxiv_2303_02613.cumulativeReturn_const_mul`,
    `Papers.arxiv_2303_02613.neg_dmax_le_cumulativeReturn`.
- **Portfolio period returns and Sharpe ratios**:
  - `Papers.arxiv_2303_02613.portfolioPeriodReturns`,
    `Papers.arxiv_2303_02613.periodReturn_const_mul`,
    `Papers.arxiv_2303_02613.sharpeRatio`,
    `Papers.arxiv_2303_02613.sharpeRatio_const_mul_wealth`,
    `Papers.arxiv_2303_02613.sharpeRatio_pos_iff`,
    `Papers.arxiv_2303_02613.sharpeRatio_neg_iff`,
    `Papers.arxiv_2303_02613.nPeriodSharpeRatio`,
    `Papers.arxiv_2303_02613.nPeriodSharpeRatio_const_mul_wealth`,
    `Papers.arxiv_2303_02613.nPeriodSharpeRatio_pos_iff`,
    `Papers.arxiv_2303_02613.nPeriodSharpeRatio_neg_iff`.
- **Proportional transaction-cost wealth recursion**:
  - `Papers.arxiv_2303_02613.accountValueWithCost`,
    `Papers.arxiv_2303_02613.accountValueWithCost_zero_cost`,
    `Papers.arxiv_2303_02613.accountValueWithCost_le_accountValue`,
    `Papers.arxiv_2303_02613.accountValueWithCost_buyAndHold_succ`.
- **Cash-financed performance and transaction-cost witnesses**:
  - `Papers.arxiv_2303_02613.exists_nontrivial_restart_higher_return_and_sharpe`,
    `Papers.arxiv_2303_02613.exists_restart_outperforms_with_transaction_costs`.

## Source correspondence

- Section 4, Footnote 4, Tables 1–2
  (`IFAC_drawdown_restart_submitted_ver.tex:444, 466-485, 526-545`):
  `cumulativeReturn`, `portfolioPeriodReturns`, `sharpeRatio`, `nPeriodSharpeRatio`,
  `exists_nontrivial_restart_higher_return_and_sharpe`.
- Section 4.2.1, Transaction Costs Considerations
  (`IFAC_drawdown_restart_submitted_ver.tex:549-564`):
  `accountValueWithCost`, `accountValueWithCost_zero_cost`,
  `accountValueWithCost_le_accountValue`, `accountValueWithCost_buyAndHold_succ`,
  `exists_restart_outperforms_with_transaction_costs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_02613

open ProbabilityTheory

/-! ### Cumulative rate of return -/

/-- Cumulative rate of return `(V(N) - V(0)) / V(0)` of a wealth trajectory `V` over `N` stages.
-/
noncomputable def cumulativeReturn (V : ℕ → ℝ) (N : ℕ) : ℝ :=
  (V N - V 0) / V 0

/-- Unfolding lemma for `cumulativeReturn`. -/
theorem cumulativeReturn_def (V : ℕ → ℝ) (N : ℕ) :
    cumulativeReturn V N = (V N - V 0) / V 0 :=
  (rfl)

@[simp, grind =]
theorem cumulativeReturn_zero (V : ℕ → ℝ) :
    cumulativeReturn V 0 = 0 := by
  rw [cumulativeReturn_def, sub_self, zero_div]

/-- Expresses `cumulativeReturn V N` as `V N / V 0 - 1` whenever `V 0 ≠ 0`. -/
theorem cumulativeReturn_eq_div_sub_one {V : ℕ → ℝ} (hV0 : V 0 ≠ 0) (N : ℕ) :
    cumulativeReturn V N = V N / V 0 - 1 := by
  rw [cumulativeReturn_def, sub_div, div_self hV0]

/-- Scaling the wealth trajectory by a positive constant `c > 0` leaves `cumulativeReturn`
invariant. -/
theorem cumulativeReturn_const_mul {V : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (N : ℕ) :
    cumulativeReturn (fun k ↦ c * V k) N = cumulativeReturn V N := by
  rw [cumulativeReturn_def, cumulativeReturn_def, ← mul_sub, mul_div_mul_left _ _ hc.ne']

/-- Drawdown protection `percentageDrawdown V N ≤ dmax` with `0 < V 0` and `dmax ≤ 1` implies the
cumulative return floor `-dmax ≤ cumulativeReturn V N`. -/
theorem neg_dmax_le_cumulativeReturn {V : ℕ → ℝ} {N : ℕ} {dmax : ℝ} (hV0 : 0 < V 0)
    (hdmax : dmax ≤ 1) (hd : percentageDrawdown V N ≤ dmax) :
    -dmax ≤ cumulativeReturn V N := by
  have hM : 0 < runningMax V N := runningMax_pos hV0 N
  have h1 := (percentageDrawdown_le_iff hM).mp hd
  have hV0_le : V 0 ≤ runningMax V N := le_runningMax (Nat.zero_le N)
  have hfloor : (1 - dmax) * V 0 ≤ V N :=
    (mul_le_mul_of_nonneg_left hV0_le (sub_nonneg.mpr hdmax)).trans h1
  rw [cumulativeReturn_def, le_div_iff₀ hV0]
  linarith

/-! ### Portfolio period returns and Sharpe ratios -/

/-- Finite tuple of per-period portfolio returns `(V(k + 1) - V(k)) / V(k)` over `k : Fin N`. -/
noncomputable def portfolioPeriodReturns (V : ℕ → ℝ) (N : ℕ) : Fin N → ℝ :=
  fun k ↦ periodReturn V k.1

/-- Unfolding lemma for `portfolioPeriodReturns`. -/
theorem portfolioPeriodReturns_def (V : ℕ → ℝ) (N : ℕ) :
    portfolioPeriodReturns V N = fun k ↦ periodReturn V k.1 :=
  (rfl)

@[simp, grind =]
theorem portfolioPeriodReturns_apply (V : ℕ → ℝ) (N : ℕ) (k : Fin N) :
    portfolioPeriodReturns V N k = periodReturn V k.1 :=
  (rfl)

/-- Scaling a price or wealth sequence by any nonzero constant `c ≠ 0` leaves `periodReturn`
invariant. -/
theorem periodReturn_const_mul {V : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) (k : ℕ) :
    periodReturn (fun j ↦ c * V j) k = periodReturn V k := by
  rw [periodReturn_def, periodReturn_def, ← mul_sub, mul_div_mul_left _ _ hc]

/-- Per-period Sharpe ratio `SR = (sampleMean r - rf) / sampleStdDev r` of a finite return
sample `r : ι → ℝ` relative to risk-free rate `rf`. -/
noncomputable def sharpeRatio {ι : Type*} [Fintype ι] (r : ι → ℝ) (rf : ℝ) : ℝ :=
  (sampleMean r - rf) / sampleStdDev r

/-- Unfolding lemma for `sharpeRatio`. -/
theorem sharpeRatio_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (rf : ℝ) :
    sharpeRatio r rf = (sampleMean r - rf) / sampleStdDev r :=
  (rfl)

/-- Scaling the wealth trajectory by a positive constant `c > 0` leaves the per-period Sharpe ratio
invariant. -/
theorem sharpeRatio_const_mul_wealth {V : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (N : ℕ) (rf : ℝ) :
    sharpeRatio (portfolioPeriodReturns (fun k ↦ c * V k) N) rf =
      sharpeRatio (portfolioPeriodReturns V N) rf := by
  have hfun : portfolioPeriodReturns (fun k ↦ c * V k) N = portfolioPeriodReturns V N := by
    ext k
    exact periodReturn_const_mul hc.ne' k.1
  rw [hfun]

/-- When `0 < sampleStdDev r`, the per-period Sharpe ratio is strictly positive if and only if
`rf < sampleMean r`. -/
theorem sharpeRatio_pos_iff {ι : Type*} [Fintype ι] {r : ι → ℝ} {rf : ℝ}
    (hσ : 0 < sampleStdDev r) :
    0 < sharpeRatio r rf ↔ rf < sampleMean r := by
  rw [sharpeRatio_def, div_pos_iff_of_pos_right hσ, sub_pos]

/-- When `0 < sampleStdDev r`, the per-period Sharpe ratio is strictly negative if and only if
`sampleMean r < rf`. -/
theorem sharpeRatio_neg_iff {ι : Type*} [Fintype ι] {r : ι → ℝ} {rf : ℝ}
    (hσ : 0 < sampleStdDev r) :
    sharpeRatio r rf < 0 ↔ sampleMean r < rf := by
  rw [sharpeRatio_def, div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact absurd h2 hσ.not_gt
    · linarith
  · intro h
    exact Or.inr ⟨sub_neg.mpr h, hσ⟩

/-- $N$-period Sharpe ratio `√N * sharpeRatio r rf` over `N` stages. -/
noncomputable def nPeriodSharpeRatio (N : ℕ) (r : Fin N → ℝ) (rf : ℝ) : ℝ :=
  √(N : ℝ) * sharpeRatio r rf

/-- Unfolding lemma for `nPeriodSharpeRatio`. -/
theorem nPeriodSharpeRatio_def (N : ℕ) (r : Fin N → ℝ) (rf : ℝ) :
    nPeriodSharpeRatio N r rf = √(N : ℝ) * sharpeRatio r rf :=
  (rfl)

/-- Scaling the wealth trajectory by a positive constant `c > 0` leaves the $N$-period Sharpe
ratio invariant. -/
theorem nPeriodSharpeRatio_const_mul_wealth {V : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (N : ℕ) (rf : ℝ) :
    nPeriodSharpeRatio N (portfolioPeriodReturns (fun k ↦ c * V k) N) rf =
      nPeriodSharpeRatio N (portfolioPeriodReturns V N) rf := by
  rw [nPeriodSharpeRatio_def, nPeriodSharpeRatio_def, sharpeRatio_const_mul_wealth hc]

/-- When `0 < N` and `0 < sampleStdDev r`, the $N$-period Sharpe ratio is strictly positive if and
only if `rf < sampleMean r`. -/
theorem nPeriodSharpeRatio_pos_iff {N : ℕ} (hN : 0 < N) {r : Fin N → ℝ} {rf : ℝ}
    (hσ : 0 < sampleStdDev r) :
    0 < nPeriodSharpeRatio N r rf ↔ rf < sampleMean r := by
  have hsqrt : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  rw [nPeriodSharpeRatio_def, mul_pos_iff_of_pos_left hsqrt, sharpeRatio_pos_iff hσ]

/-- When `0 < N` and `0 < sampleStdDev r`, the $N$-period Sharpe ratio is strictly negative if and
only if `sampleMean r < rf`. -/
theorem nPeriodSharpeRatio_neg_iff {N : ℕ} (hN : 0 < N) {r : Fin N → ℝ} {rf : ℝ}
    (hσ : 0 < sampleStdDev r) :
    nPeriodSharpeRatio N r rf < 0 ↔ sampleMean r < rf := by
  have hsqrt : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  rw [nPeriodSharpeRatio_def, mul_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact (sharpeRatio_neg_iff hσ).mp h2
    · exact absurd h1 hsqrt.not_gt
  · intro h
    exact Or.inl ⟨hsqrt, (sharpeRatio_neg_iff hσ).mpr h⟩

/-! ### Proportional transaction-cost account value recursion -/

/-- Discrete-time two-asset account value recursion with proportional transaction cost rate `c` per
unit traded: at stage `k`, the pre-rebalance risky holding is `0` at `k = 0` and
`u (k - 1) * (1 + X (k - 1))` for `k > 0`, so rebalancing to `u k` incurs cost
`c * |u k - prevU|` deducted from the riskless reserve. -/
noncomputable def accountValueWithCost (v₀ c : ℝ) (X rf u : ℕ → ℝ) : ℕ → ℝ
  | 0 => v₀
  | k + 1 =>
    let v := accountValueWithCost v₀ c X rf u k
    let prevU := if k = 0 then 0 else u (k - 1) * (1 + X (k - 1))
    let fee := c * |u k - prevU|
    v + u k * X k + (v - u k - fee) * rf k - fee

@[simp, grind =]
theorem accountValueWithCost_zero (v₀ c : ℝ) (X rf u : ℕ → ℝ) :
    accountValueWithCost v₀ c X rf u 0 = v₀ :=
  (rfl)

@[simp, grind =]
theorem accountValueWithCost_succ (v₀ c : ℝ) (X rf u : ℕ → ℝ) (k : ℕ) :
    accountValueWithCost v₀ c X rf u (k + 1) =
      let v := accountValueWithCost v₀ c X rf u k
      let prevU := if k = 0 then 0 else u (k - 1) * (1 + X (k - 1))
      let fee := c * |u k - prevU|
      v + u k * X k + (v - u k - fee) * rf k - fee :=
  (rfl)

/-- Setting the transaction cost rate `c = 0` recovers the frictionless recursion `accountValue`.
-/
theorem accountValueWithCost_zero_cost (v₀ : ℝ) (X rf u : ℕ → ℝ) (k : ℕ) :
    accountValueWithCost v₀ 0 X rf u k = accountValue v₀ X rf u k := by
  induction k with
  | zero => rw [accountValueWithCost_zero, accountValue_zero]
  | succ k ih =>
    rw [accountValueWithCost_succ, accountValue_succ, ih]
    ring

/-- Under nonnegative transaction cost rate `0 ≤ c` and `0 ≤ 1 + rf j` for all `j < k`,
`accountValueWithCost` is bounded above by the frictionless `accountValue`. -/
theorem accountValueWithCost_le_accountValue {v₀ c : ℝ} {X rf u : ℕ → ℝ} {k : ℕ}
    (hc : 0 ≤ c) (hrf : ∀ j < k, -1 ≤ rf j) :
    accountValueWithCost v₀ c X rf u k ≤ accountValue v₀ X rf u k := by
  induction k with
  | zero => rw [accountValueWithCost_zero, accountValue_zero]
  | succ k ih =>
    have h1rf : 0 ≤ 1 + rf k := by linarith [hrf k (Nat.lt_succ_self k)]
    have hprev := ih fun j hj ↦ hrf j (Nat.lt_succ_of_lt hj)
    set fee : ℝ := c * |u k - if k = 0 then 0 else u (k - 1) * (1 + X (k - 1))|
    have hfee : 0 ≤ fee := mul_nonneg hc (abs_nonneg _)
    rw [accountValueWithCost_succ, accountValue_succ]
    dsimp only
    change accountValueWithCost v₀ c X rf u k + u k * X k +
        (accountValueWithCost v₀ c X rf u k - u k - fee) * rf k - fee ≤
      accountValue v₀ X rf u k + u k * X k + (accountValue v₀ X rf u k - u k) * rf k
    have hmul : (accountValueWithCost v₀ c X rf u k - fee) * (1 + rf k) ≤
        accountValue v₀ X rf u k * (1 + rf k) :=
      mul_le_mul_of_nonneg_right (by linarith) h1rf
    linarith

/-- Under a buy-and-hold schedule `u = priceOfReturns u₀ X`, the pre-rebalance risky holding
`u (k - 1) * (1 + X (k - 1))` equals `u k` for every stage `k ≥ 1`, so transaction fees are
incurred only on the initial allocation at stage `0`. -/
theorem accountValueWithCost_buyAndHold_succ (v₀ u₀ c : ℝ) (X rf : ℕ → ℝ) (k : ℕ) :
    accountValueWithCost v₀ c X rf (priceOfReturns u₀ X) (k + 2) =
      let v := accountValueWithCost v₀ c X rf (priceOfReturns u₀ X) (k + 1)
      let uCurr := priceOfReturns u₀ X (k + 1)
      v + uCurr * X (k + 1) + (v - uCurr) * rf (k + 1) := by
  rw [accountValueWithCost_succ]
  dsimp only
  have hprev : (if k + 1 = 0 then (0 : ℝ)
      else priceOfReturns u₀ X (k + 1 - 1) * (1 + X (k + 1 - 1))) =
      priceOfReturns u₀ X (k + 1) := by
    simp [priceOfReturns_succ, mul_comm]
  rw [hprev, sub_self, abs_zero, mul_zero, sub_zero, sub_zero]

/-! ### Cash-financed performance and transaction-cost comparison witnesses -/

private lemma exp_neg_half_bounds : (1 / 2 : ℝ) < Real.exp (-1 / 2) ∧ Real.exp (-1 / 2) < 1 := by
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_half_sq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp_half_lt : Real.exp (1 / 2) < 2 := by
    by_contra! hle
    have hsq := pow_le_pow_left₀ (by norm_num) hle 2
    linarith
  have hmul : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h1 : 1 / 2 < Real.exp (-1 / 2) := by
    nlinarith [Real.exp_pos (1 / 2), Real.exp_pos (-1 / 2)]
  have h2 : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact ⟨h1, h2⟩

/-- Crash-then-recovery witness comparing cash-financed drawdown modulation with and without
restart across all Table 1/2 metrics: both policies satisfy `|u(k)| ≤ V(k)` at every stage,
yet modulation with restart keeps `maxPercentageDrawdown ≤ dmax`, avoids the stop-loss trap, and
achieves strictly higher `cumulativeReturn` and strictly higher `nPeriodSharpeRatio` (positive vs.
negative). -/
theorem exists_nontrivial_restart_higher_return_and_sharpe :
    ∃ (N : ℕ) (v₀ Xmin Xmax r dmax ε α γ_star : ℝ) (X : ℕ → ℝ),
      0 < N ∧ 0 < v₀ ∧ -1 < Xmin ∧ Xmin < 0 ∧ 0 < Xmax ∧
      r ∈ Set.Ico 0 Xmax ∧ dmax ∈ Set.Ioo 0 1 ∧ ε ∈ Set.Ioo 0 dmax ∧ α ∈ Set.Ioc 0 1 ∧
      γ_star ∈ feasibleGainSet Xmin Xmax r r ∧ |γ_star| ≤ 1 / dmax ∧
      (∀ k, X k ∈ Set.Icc Xmin Xmax) ∧
      let Vm := modulationValue v₀ dmax X (fun _ ↦ r) (fun _ ↦ γ_star)
      let Vr := restartValue v₀ dmax ε γ_star α N X (fun _ ↦ r)
      (∀ k, |modulationPolicy v₀ dmax X (fun _ ↦ r) (fun _ ↦ γ_star) k| ≤ Vm k) ∧
      (∀ k, |restartPolicy v₀ dmax ε γ_star α N X (fun _ ↦ r) k| ≤ Vr k) ∧
      maxPercentageDrawdown Vr N ≤ dmax ∧
      cumulativeReturn Vm N < 0 ∧
      0 < cumulativeReturn Vr N - cumulativeReturn Vm N ∧
      nPeriodSharpeRatio N (portfolioPeriodReturns Vm N) r < 0 ∧
      0 < nPeriodSharpeRatio N (portfolioPeriodReturns Vr N) r := by
  let X : ℕ → ℝ := fun | 0 => -1 / 2 | 1 => 1 | _ + 2 => 0
  have hX_mem : ∀ k, X k ∈ Set.Icc (-1 / 2 : ℝ) 1 :=
    fun | 0 | 1 | _ + 2 => ⟨by norm_num, by norm_num⟩
  have hγ_mem : (2 : ℝ) ∈ feasibleGainSet (-1 / 2) 1 0 0 := by
    rw [mem_feasibleGainSet_iff, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    constructor <;> norm_num
  have hdmax : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hε : (1 / 10 : ℝ) ∈ Set.Ioo 0 (1 / 4) := ⟨by norm_num, by norm_num⟩
  have hα : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  refine ⟨2, 1, -1 / 2, 1, 0, 1 / 4, 1 / 10, 1, 2, X, by norm_num, zero_lt_one, by norm_num,
    by norm_num, zero_lt_one, ⟨le_rfl, zero_lt_one⟩, hdmax, hε, hα, hγ_mem, by norm_num, hX_mem,
    fun k ↦ abs_modulationPolicy_le_of_abs_le_inv_dmax zero_lt_one (by norm_num) hdmax le_rfl
      zero_lt_one hγ_mem (by norm_num) hX_mem (fun _ ↦ ⟨le_rfl, le_rfl⟩) k,
    fun k ↦ abs_restartPolicy_le_of_abs_le_inv_dmax (N := 2) zero_lt_one (by norm_num) hdmax hε hα
      le_rfl zero_lt_one hγ_mem hX_mem (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by norm_num) k, ?_⟩
  let Vm : ℕ → ℝ := modulationValue 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2)
  let Vr : ℕ → ℝ := restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0)
  have hVm0 : Vm 0 = 1 := modulationValue_zero ..
  have hVm1 : Vm 1 = 3 / 4 := by
    change modulationValue 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2) 1 = 3 / 4
    rw [modulationValue_succ_eq_mul,
      percentageDrawdown_zero (by rw [modulationValue_zero]; exact one_ne_zero),
      drawdownModulator_zero, modulationValue_zero]
    norm_num [X]
  have hdm1 : percentageDrawdown Vm 1 = 1 / 4 := by
    rw [percentageDrawdown_def, runningMax_succ, runningMax_zero, hVm0, hVm1]
    norm_num
  have hVm2 : Vm 2 = 3 / 4 := by
    change modulationValue 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2) 2 = 3 / 4
    rw [modulationValue_succ_eq_mul,
      show percentageDrawdown (modulationValue 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2)) 1 = 1 / 4
        from hdm1,
      drawdownModulator_self (by norm_num),
      show modulationValue 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2) 1 = 3 / 4 from hVm1]
    ring
  have hVr0 : Vr 0 = 1 := restartValue_zero ..
  have hur0 : restartPolicy 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 0 = 1 / 2 := by
    rw [restartPolicy_zero one_ne_zero]; norm_num
  have hVr1 : Vr 1 = 3 / 4 := by
    change restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 = 3 / 4
    rw [restartValue_succ, restartValue_zero, hur0]; norm_num [X]
  have hrm_r1 : runningMax Vr 1 = 1 := by
    rw [runningMax_succ, runningMax_zero, hVr0, hVr1]; norm_num
  have hres1 : IsRestartStage 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 := by
    rw [isRestartStage_iff, restartRawDrawdown_def, restartRawMax_succ, restartLocalMax_zero,
      show restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 = 3 / 4 from hVr1]
    norm_num
  have hVr1_ne : restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 ≠ 0 := by
    rw [show restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 = 3 / 4 from hVr1]
    norm_num
  have hur1 : restartPolicy 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 =
      (3 / 8) * Real.exp (-1 / 2) := by
    rw [restartPolicy_def, restartGainCoeff_eq_mul_dmax_of_isRestartStage one_ne_zero (by norm_num)
      hVr1_ne hres1,
      show restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 = 3 / 4 from hVr1]
    push_cast
    ring_nf
  have hVr2 : Vr 2 = 3 / 4 + (3 / 8) * Real.exp (-1 / 2) := by
    change restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 2 = _
    rw [restartValue_succ, hur1, show restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 =
      3 / 4 from hVr1]
    have hX1 : X 1 = 1 := rfl
    rw [hX1]
    ring
  have hmdd_r : maxPercentageDrawdown Vr 2 ≤ 1 / 4 := by
    rw [maxPercentageDrawdown_succ, maxPercentageDrawdown_succ, maxPercentageDrawdown_zero,
      percentageDrawdown_zero (by rw [hVr0]; exact one_ne_zero),
      percentageDrawdown_def, hrm_r1, hVr1]
    refine max_le (by norm_num) ?_
    rw [percentageDrawdown_succ_le_iff (by rw [hrm_r1]; norm_num) (by norm_num), hrm_r1, hVr2]
    linarith [Real.exp_pos (-1 / 2)]
  have hcm : cumulativeReturn Vm 2 = -1 / 4 := by
    rw [cumulativeReturn_def, hVm0, hVm2]; norm_num
  have hcr : cumulativeReturn Vr 2 = -1 / 4 + (3 / 8) * Real.exp (-1 / 2) := by
    rw [cumulativeReturn_def, hVr0, hVr2]; ring
  have hrm0 : portfolioPeriodReturns Vm 2 0 = -1 / 4 := by
    rw [portfolioPeriodReturns_apply, periodReturn_def]
    change (Vm 1 - Vm 0) / Vm 0 = -1 / 4
    rw [hVm0, hVm1]; norm_num
  have hrm1 : portfolioPeriodReturns Vm 2 1 = 0 := by
    rw [portfolioPeriodReturns_apply, periodReturn_def]
    change (Vm 2 - Vm 1) / Vm 1 = 0
    rw [hVm1, hVm2]; norm_num
  have hσm : 0 < sampleStdDev (portfolioPeriodReturns Vm 2) := by
    rw [sampleStdDev_pos_iff]
    exact ⟨0, 1, by rw [hrm0, hrm1]; norm_num⟩
  have hμm : sampleMean (portfolioPeriodReturns Vm 2) = -1 / 8 := by
    rw [sampleMean_apply, Fin.sum_univ_two, hrm0, hrm1]
    norm_num
  have hrr0 : portfolioPeriodReturns Vr 2 0 = -1 / 4 := by
    rw [portfolioPeriodReturns_apply, periodReturn_def]
    change (Vr 1 - Vr 0) / Vr 0 = -1 / 4
    rw [hVr0, hVr1]; norm_num
  have hrr1 : portfolioPeriodReturns Vr 2 1 = (1 / 2) * Real.exp (-1 / 2) := by
    rw [portfolioPeriodReturns_apply, periodReturn_def]
    change (Vr 2 - Vr 1) / Vr 1 = (1 / 2) * Real.exp (-1 / 2)
    rw [hVr1, hVr2]
    ring
  obtain ⟨hexp_lo, _⟩ := exp_neg_half_bounds
  have hσr : 0 < sampleStdDev (portfolioPeriodReturns Vr 2) := by
    rw [sampleStdDev_pos_iff]
    refine ⟨0, 1, ?_⟩
    rw [hrr0, hrr1]
    linarith
  have hμr : 0 < sampleMean (portfolioPeriodReturns Vr 2) := by
    rw [sampleMean_apply, Fin.sum_univ_two, hrr0, hrr1]
    norm_num
    linarith
  refine ⟨hmdd_r, by rw [hcm]; norm_num, by rw [hcm, hcr]; linarith [Real.exp_pos (-1 / 2)], ?_, ?_⟩
  · rw [nPeriodSharpeRatio_neg_iff (by norm_num) hσm, hμm]; norm_num
  · rw [nPeriodSharpeRatio_pos_iff (by norm_num) hσr]; exact hμr

/-- Superiority of modulation with restart under nonzero proportional transaction costs
(`c = 1 / 1000`, corresponding to `0.1%` per trade as in Section 4.2.1): there exist valid
cash-financed market parameters and a bounded trajectory `X` on which `accountValueWithCost`
driven by `restartPolicy` strictly outperforms `accountValueWithCost` driven by `modulationPolicy`
without restart. -/
theorem exists_restart_outperforms_with_transaction_costs :
    ∃ (N : ℕ) (v₀ c Xmin Xmax r dmax ε α γ_star : ℝ) (X : ℕ → ℝ),
      0 < N ∧ 0 < v₀ ∧ c = 1 / 1000 ∧ -1 < Xmin ∧ Xmin < 0 ∧ 0 < Xmax ∧
      r ∈ Set.Ico 0 Xmax ∧ dmax ∈ Set.Ioo 0 1 ∧ ε ∈ Set.Ioo 0 dmax ∧ α ∈ Set.Ioc 0 1 ∧
      γ_star ∈ feasibleGainSet Xmin Xmax r r ∧ |γ_star| ≤ 1 / dmax ∧
      (∀ k, X k ∈ Set.Icc Xmin Xmax) ∧
      accountValueWithCost v₀ c X (fun _ ↦ r)
          (modulationPolicy v₀ dmax X (fun _ ↦ r) (fun _ ↦ γ_star)) N <
        accountValueWithCost v₀ c X (fun _ ↦ r)
          (restartPolicy v₀ dmax ε γ_star α N X (fun _ ↦ r)) N := by
  let X : ℕ → ℝ := fun | 0 => -1 / 2 | 1 => 1 | _ + 2 => 0
  have hX_mem : ∀ k, X k ∈ Set.Icc (-1 / 2 : ℝ) 1 :=
    fun | 0 | 1 | _ + 2 => ⟨by norm_num, by norm_num⟩
  have hγ_mem : (2 : ℝ) ∈ feasibleGainSet (-1 / 2) 1 0 0 := by
    rw [mem_feasibleGainSet_iff, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    constructor <;> norm_num
  have hdmax : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hε : (1 / 10 : ℝ) ∈ Set.Ioo 0 (1 / 4) := ⟨by norm_num, by norm_num⟩
  have hα : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  refine ⟨2, 1, 1 / 1000, -1 / 2, 1, 0, 1 / 4, 1 / 10, 1, 2, X,
    by norm_num, zero_lt_one, rfl, by norm_num, by norm_num, zero_lt_one,
    ⟨le_rfl, zero_lt_one⟩, hdmax, hε, hα, hγ_mem, by norm_num, hX_mem, ?_⟩
  let um : ℕ → ℝ := modulationPolicy 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2)
  let ur : ℕ → ℝ := restartPolicy 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0)
  have hm_le : accountValueWithCost 1 (1 / 1000) X (fun _ ↦ 0) um 2 ≤
      accountValue 1 X (fun _ ↦ 0) um 2 :=
    accountValueWithCost_le_accountValue (by norm_num) (fun _ _ ↦ by norm_num)
  have hVm2_eq : accountValue 1 X (fun _ ↦ 0) um 2 = 3 / 4 := by
    rw [← modulationValue_eq_accountValue]
    have hVm0 : modulationValue 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2) 0 = 1 :=
      modulationValue_zero ..
    have hVm1 : modulationValue 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2) 1 = 3 / 4 := by
      rw [modulationValue_succ_eq_mul,
        percentageDrawdown_zero (by rw [hVm0]; exact one_ne_zero),
        drawdownModulator_zero, hVm0]
      norm_num [X]
    have hdm1 : percentageDrawdown (modulationValue 1 (1 / 4) X (fun _ ↦ 0) (fun _ ↦ 2)) 1 =
        1 / 4 := by
      rw [percentageDrawdown_def, runningMax_succ, runningMax_zero, hVm0, hVm1]
      norm_num
    rw [modulationValue_succ_eq_mul, hdm1, drawdownModulator_self (by norm_num), hVm1]
    ring
  have hur0 : ur 0 = 1 / 2 := by
    change restartPolicy 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 0 = 1 / 2
    rw [restartPolicy_zero one_ne_zero]; norm_num
  have hVr1_nc : restartValue 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 = 3 / 4 := by
    rw [restartValue_succ, restartValue_zero]
    change _ + ur 0 * X 0 + _ = 3 / 4
    rw [hur0]
    norm_num [X]
  have hres1 : IsRestartStage 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 := by
    rw [isRestartStage_iff, restartRawDrawdown_def, restartRawMax_succ, restartLocalMax_zero,
      hVr1_nc]
    norm_num
  have hur1 : ur 1 = (3 / 8) * Real.exp (-1 / 2) := by
    change restartPolicy 1 (1 / 4) (1 / 10) 2 1 2 X (fun _ ↦ 0) 1 = _
    rw [restartPolicy_def, restartGainCoeff_eq_mul_dmax_of_isRestartStage one_ne_zero (by norm_num)
      (by rw [hVr1_nc]; norm_num) hres1, hVr1_nc]
    push_cast
    ring_nf
  have hVr1_c : accountValueWithCost 1 (1 / 1000) X (fun _ ↦ 0) ur 1 = 1499 / 2000 := by
    rw [accountValueWithCost_succ, accountValueWithCost_zero]
    dsimp only
    rw [hur0]
    norm_num [X]
  have hVr2_c : accountValueWithCost 1 (1 / 1000) X (fun _ ↦ 0) ur 2 =
      1499 / 2000 + ur 1 - (1 / 1000) * |ur 1 - 1 / 4| := by
    rw [accountValueWithCost_succ, hVr1_c]
    dsimp only
    have hX0 : X 0 = -1 / 2 := rfl
    have hX1 : X 1 = 1 := rfl
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hur0, hX0, hX1]
    ring
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_neg_half_bounds
  have hur1_lo : 3 / 16 < ur 1 := by rw [hur1]; linarith
  have hur1_hi : ur 1 < 3 / 8 := by rw [hur1]; linarith
  have habs_le : |ur 1 - 1 / 4| ≤ 1 / 4 := by
    rw [abs_le]
    constructor <;> linarith
  have hVr2_gt : 3 / 4 < accountValueWithCost 1 (1 / 1000) X (fun _ ↦ 0) ur 2 := by
    rw [hVr2_c]
    linarith
  exact lt_of_le_of_lt (hm_le.trans_eq hVm2_eq) hVr2_gt

end Papers.arxiv_2303_02613
