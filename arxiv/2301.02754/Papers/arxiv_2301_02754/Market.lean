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

public import PaperLib.Optimization.Conic.StandardQuadratic.Basic
public import PaperLib.Probability.Finance.KellyPortfolio.Optimality

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Market Formulation, Account Value Dynamics, and Concave ELG Program

This module formalizes the discrete-time frequency-dependent portfolio market model with
proportional transaction costs, the reduction of expected logarithmic growth ($\mathrm{ELG}$) to a
single-period fee-adjusted portfolio return problem, and its formulation as a concave maximization
program over the unit simplex.

1. **Unit simplex and linear policy**: `Papers.arxiv_2301_02754.unitSimplex`,
   `Papers.arxiv_2301_02754.linearPolicy`, and `Papers.arxiv_2301_02754.assetShares`, with
   convexity, compactness, closedness, nonemptiness, vertex membership, and budget conservation.
2. **Asset price process and account value dynamics**: `Papers.arxiv_2301_02754.priceProcess`,
   `Papers.arxiv_2301_02754.accountValueFromPrices`, and
   `Papers.arxiv_2301_02754.multiPeriodAccountValue`, together with closed-form product
   expansion, strict positivity, frictionless reduction, and single-period matching.
3. **Compound and fee-adjusted returns**: `Papers.arxiv_2301_02754.compoundReturn`,
   `Papers.arxiv_2301_02754.compoundReturnMin`, `Papers.arxiv_2301_02754.compoundReturnMax`,
   `Papers.arxiv_2301_02754.feeAdjustedReturn`,
   `Papers.arxiv_2301_02754.feeAdjustedGrossReturn`, and the multiplicative account value
   identity `Papers.arxiv_2301_02754.accountValueFromPrices_eq_mul_feeAdjusted`.
4. **Expected logarithmic growth and concave program**: `Papers.arxiv_2301_02754.freqELG`,
   `Papers.arxiv_2301_02754.reducedFreqELG`, `Papers.arxiv_2301_02754.logAdmissibleSimplex`,
   equivalence of objectives, concavity on the log-admissible simplex and full unit simplex,
   continuity via dominated convergence, and Weierstrass attainment of a log-optimal portfolio.

## Main declarations

* `Papers.arxiv_2301_02754.unitSimplex`, `Papers.arxiv_2301_02754.linearPolicy`,
  `Papers.arxiv_2301_02754.assetShares`
* `Papers.arxiv_2301_02754.priceProcess`, `Papers.arxiv_2301_02754.accountValueFromPrices`,
  `Papers.arxiv_2301_02754.multiPeriodAccountValue`
* `Papers.arxiv_2301_02754.compoundReturn`, `Papers.arxiv_2301_02754.compoundReturnMin`,
  `Papers.arxiv_2301_02754.compoundReturnMax`, `Papers.arxiv_2301_02754.feeAdjustedReturn`,
  `Papers.arxiv_2301_02754.feeAdjustedGrossReturn`,
  `Papers.arxiv_2301_02754.accountValueFromPrices_eq_mul_feeAdjusted`
* `Papers.arxiv_2301_02754.freqELG`, `Papers.arxiv_2301_02754.reducedFreqELG`,
  `Papers.arxiv_2301_02754.logAdmissibleSimplex`,
  `Papers.arxiv_2301_02754.freqELG_eq_reducedFreqELG`,
  `Papers.arxiv_2301_02754.concaveOn_logAdmissible_reducedFreqELG`,
  `Papers.arxiv_2301_02754.integrableLogGrowth_feeAdjusted_of_bounded_pos`,
  `Papers.arxiv_2301_02754.concaveOn_reducedFreqELG`,
  `Papers.arxiv_2301_02754.continuousOn_reducedFreqELG`,
  `Papers.arxiv_2301_02754.exists_isMaxOn_reducedFreqELG`,
  `Papers.arxiv_2301_02754.exists_isMaxOn_freqELG`

## Source correspondence

Corresponds to `main_arxiv.tex`:
* `\label{eq: unit simplex}`: `unitSimplex`, `unitSimplex_def`, `mem_unitSimplex_iff`,
  `nonneg_of_mem_unitSimplex`, `sum_eq_one_of_mem_unitSimplex`, `convex_unitSimplex`,
  `isCompact_unitSimplex`, `isClosed_unitSimplex`, `nonempty_unitSimplex`,
  `single_mem_unitSimplex`, `linearPolicy`, `assetShares`.
* `\label{eq: account value in terms of stocks prices}`: `priceProcess`,
  `accountValueFromPrices`, `accountValueFromPrices_zero_cost`, `multiPeriodAccountValue`,
  `multiPeriodAccountValue_one`.
* `\label{eq: account value}`: `compoundReturn`, `compoundReturnMin`, `compoundReturnMax`,
  `feeAdjustedReturn`, `feeAdjustedGrossReturn`, `accountValueFromPrices_eq_mul_feeAdjusted`,
  `portfolioGrossReturn_feeAdjustedGrossReturn_eq`.
* `\label{problem: stochastic log-optimization problem}`,
  `\label{problem: simplified log-optimization problem}`: `freqELG`, `reducedFreqELG`,
  `logAdmissibleSimplex`, `freqELG_eq_reducedFreqELG`, `convex_logAdmissibleSimplex`,
  `concaveOn_logAdmissible_reducedFreqELG`, `integrableLogGrowth_feeAdjusted_of_bounded_pos`,
  `concaveOn_reducedFreqELG`, `continuousOn_reducedFreqELG`, `exists_isMaxOn_reducedFreqELG`,
  `exists_isMaxOn_freqELG`.

## Formalization Notes

In `main_arxiv.tex` (`arXiv:2301.02754v1`), the concave program
reformulation fixes $n \ge 1$ and
$c_i \in (0, 1)$ under the standing lower bound $X_{\min, i} > -1$ without imposing a survival
positivity condition on the $n$-period fee-adjusted gross returns. When
$(1 + X_{\min, i})^n \le c_i$ with positive probability, $1 + K^T \widetilde{\mathcal{X}}_n$ can
become nonpositive at points $K \in \mathcal{K}$, so the real logarithm is undefined without
restricting to `logAdmissibleSimplex` or assuming worst-case survival positivity
`∀ i, 0 < (1 + X_min i) ^ n - c i`. Both formulations are provided here.
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2301_02754

/-! ### Unit simplex and linear portfolio policy -/

section SimplexAndPolicy

/-- The unit simplex $\{K \in \mathbb{R}^m : K_i \ge 0,\; \sum_{i=1}^m K_i = 1\}$ of long-only
fully-invested portfolio weights. -/
def unitSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  Optimization.piStdSimplex (Fin m)

/-- Definitional unfolding of `unitSimplex`. -/
theorem unitSimplex_def (m : ℕ) :
    unitSimplex m = Optimization.piStdSimplex (Fin m) :=
  rfl

/-- Membership characterization for `unitSimplex`. -/
@[simp, grind =]
theorem mem_unitSimplex_iff {m : ℕ} {K : Fin m → ℝ} :
    K ∈ unitSimplex m ↔ (∀ i, 0 ≤ K i) ∧ ∑ i, K i = 1 :=
  Optimization.mem_piStdSimplex_iff.trans ProbabilityTheory.isProbDist_iff

/-- Every coordinate of a weight vector `K ∈ unitSimplex m` is nonnegative. -/
theorem nonneg_of_mem_unitSimplex {m : ℕ} {K : Fin m → ℝ} (hK : K ∈ unitSimplex m)
    (i : Fin m) : 0 ≤ K i :=
  (mem_unitSimplex_iff.mp hK).1 i

/-- The coordinates of a weight vector `K ∈ unitSimplex m` sum to `1`. -/
theorem sum_eq_one_of_mem_unitSimplex {m : ℕ} {K : Fin m → ℝ} (hK : K ∈ unitSimplex m) :
    ∑ i, K i = 1 :=
  (mem_unitSimplex_iff.mp hK).2

/-- The unit simplex `unitSimplex m` is convex over `ℝ`. -/
theorem convex_unitSimplex (m : ℕ) : Convex ℝ (unitSimplex m) :=
  Optimization.convex_piStdSimplex

/-- The unit simplex `unitSimplex m` is compact. -/
theorem isCompact_unitSimplex (m : ℕ) : IsCompact (unitSimplex m) :=
  Optimization.isCompact_piStdSimplex

/-- The unit simplex `unitSimplex m` is closed. -/
theorem isClosed_unitSimplex (m : ℕ) : IsClosed (unitSimplex m) :=
  Optimization.isClosed_piStdSimplex

/-- Whenever `0 < m`, the unit simplex `unitSimplex m` is nonempty. -/
theorem nonempty_unitSimplex {m : ℕ} (hm : 0 < m) : (unitSimplex m).Nonempty := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact Optimization.nonempty_piStdSimplex

/-- Every canonical basis vector `Pi.single i 1` belongs to `unitSimplex m`. -/
theorem single_mem_unitSimplex {m : ℕ} (i : Fin m) :
    Pi.single i (1 : ℝ) ∈ unitSimplex m :=
  Optimization.single_mem_piStdSimplex i

/-- Linear portfolio allocation rule $u_i = K_i V$ allocating fraction $K_i$ of account value $V$
to asset $i$. -/
def linearPolicy {m : ℕ} (K : Fin m → ℝ) (V : ℝ) (i : Fin m) : ℝ :=
  K i * V

/-- Definitional unfolding of `linearPolicy`. -/
theorem linearPolicy_def {m : ℕ} (K : Fin m → ℝ) (V : ℝ) :
    linearPolicy K V = fun i ↦ K i * V :=
  rfl

/-- Coordinatewise evaluation of `linearPolicy`. -/
@[simp, grind =]
theorem linearPolicy_apply {m : ℕ} (K : Fin m → ℝ) (V : ℝ) (i : Fin m) :
    linearPolicy K V i = K i * V :=
  rfl

/-- Under `K ∈ unitSimplex m`, the linear allocations `linearPolicy K V i` sum to `V`. -/
theorem sum_linearPolicy_eq {m : ℕ} {K : Fin m → ℝ} (hK : K ∈ unitSimplex m) (V : ℝ) :
    ∑ i, linearPolicy K V i = V := by
  simp only [linearPolicy_apply, ← Finset.sum_mul, sum_eq_one_of_mem_unitSimplex hK, one_mul]

/-- Number of shares $u_i / S_i = K_i V / S_i$ held in asset $i$ at price $S_i$. -/
noncomputable def assetShares {m : ℕ} (K : Fin m → ℝ) (V S_i : ℝ) (i : Fin m) : ℝ :=
  linearPolicy K V i / S_i

/-- Definitional unfolding of `assetShares`. -/
theorem assetShares_def {m : ℕ} (K : Fin m → ℝ) (V S_i : ℝ) :
    assetShares K V S_i = fun i ↦ linearPolicy K V i / S_i :=
  rfl

/-- Coordinatewise evaluation of `assetShares`. -/
@[simp, grind =]
theorem assetShares_apply {m : ℕ} (K : Fin m → ℝ) (V S_i : ℝ) (i : Fin m) :
    assetShares K V S_i i = linearPolicy K V i / S_i :=
  rfl

end SimplexAndPolicy

/-! ### Asset price process and account value dynamics -/

section PriceAndAccountDynamics

/-- Discrete-time asset price process defined recursively by $S_i(0) = S_{0, i}$ and
$S_i(k + 1) = (1 + X_i(k)) S_i(k)$. -/
def priceProcess {Ω : Type*} {m : ℕ} (S₀ : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) :
    Fin m → ℕ → Ω → ℝ
  | i, 0, _ => S₀ i
  | i, k + 1, ω => (1 + X k ω i) * priceProcess S₀ X i k ω

/-- Definitional recursion characterization of `priceProcess`. -/
theorem priceProcess_def {Ω : Type*} {m : ℕ} (S₀ : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) :
    (∀ i ω, priceProcess S₀ X i 0 ω = S₀ i) ∧
      (∀ i k ω, priceProcess S₀ X i (k + 1) ω = (1 + X k ω i) * priceProcess S₀ X i k ω) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Initial value of `priceProcess` at stage `0`. -/
@[simp, grind =]
theorem priceProcess_zero {Ω : Type*} {m : ℕ} (S₀ : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ)
    (i : Fin m) (ω : Ω) :
    priceProcess S₀ X i 0 ω = S₀ i :=
  rfl

/-- One-step recursion for `priceProcess` at stage `k + 1`. -/
@[simp, grind =]
theorem priceProcess_succ {Ω : Type*} {m : ℕ} (S₀ : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ)
    (i : Fin m) (k : ℕ) (ω : Ω) :
    priceProcess S₀ X i (k + 1) ω = (1 + X k ω i) * priceProcess S₀ X i k ω :=
  rfl

/-- Closed-form product expression for `priceProcess` over `n` stages. -/
theorem priceProcess_eq_mul_prod {Ω : Type*} {m : ℕ} (S₀ : Fin m → ℝ)
    (X : ℕ → Ω → Fin m → ℝ) (i : Fin m) (n : ℕ) (ω : Ω) :
    priceProcess S₀ X i n ω = S₀ i * ∏ k ∈ Finset.range n, (1 + X k ω i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [priceProcess_succ, ih, Finset.prod_range_succ]
    ring

/-- Strict positivity of `priceProcess` when the initial price is positive and per-period
returns strictly exceed `-1`. -/
theorem priceProcess_pos {Ω : Type*} {m : ℕ} {S₀ : Fin m → ℝ} {X : ℕ → Ω → Fin m → ℝ}
    {i : Fin m} {n : ℕ} {ω : Ω} (hS₀ : 0 < S₀ i) (hX : ∀ k < n, -1 < X k ω i) :
    0 < priceProcess S₀ X i n ω := by
  rw [priceProcess_eq_mul_prod]
  refine mul_pos hS₀ (Finset.prod_pos fun k hk ↦ ?_)
  linarith [hX k (Finset.mem_range.mp hk)]

/-- Recovery of the per-period return $X_i(k) = (S_i(k + 1) - S_i(k)) / S_i(k)$ whenever
$S_i(k) \ne 0$. -/
theorem return_eq_price_diff_div {Ω : Type*} {m : ℕ} (S₀ : Fin m → ℝ)
    (X : ℕ → Ω → Fin m → ℝ) (i : Fin m) (k : ℕ) (ω : Ω)
    (hS : priceProcess S₀ X i k ω ≠ 0) :
    (priceProcess S₀ X i (k + 1) ω - priceProcess S₀ X i k ω) /
      priceProcess S₀ X i k ω = X k ω i := by
  rw [priceProcess_succ]
  field_simp [hS]
  ring

/-- Single-rebalancing-period account value after `n` stages under linear policy weights `K` and
proportional transaction cost rates `c`. -/
noncomputable def accountValueFromPrices {Ω : Type*} {m : ℕ} (V₀ : ℝ)
    (S : Fin m → ℕ → Ω → ℝ) (K c : Fin m → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  V₀ + ∑ i, (linearPolicy K V₀ i / S i 0 ω) * (S i n ω - S i 0 ω) -
    ∑ i, linearPolicy K V₀ i * c i

/-- Functional definitional identity for `accountValueFromPrices`. -/
theorem accountValueFromPrices_def {Ω : Type*} {m : ℕ} (V₀ : ℝ)
    (S : Fin m → ℕ → Ω → ℝ) (K c : Fin m → ℝ) (n : ℕ) :
    accountValueFromPrices V₀ S K c n = fun ω ↦
      V₀ + ∑ i, (linearPolicy K V₀ i / S i 0 ω) * (S i n ω - S i 0 ω) -
        ∑ i, linearPolicy K V₀ i * c i :=
  rfl

/-- Pointwise evaluation formula for `accountValueFromPrices`. -/
@[simp, grind =]
theorem accountValueFromPrices_apply {Ω : Type*} {m : ℕ} (V₀ : ℝ)
    (S : Fin m → ℕ → Ω → ℝ) (K c : Fin m → ℝ) (n : ℕ) (ω : Ω) :
    accountValueFromPrices V₀ S K c n ω =
      V₀ + ∑ i, (linearPolicy K V₀ i / S i 0 ω) * (S i n ω - S i 0 ω) -
        ∑ i, linearPolicy K V₀ i * c i :=
  rfl

/-- Frictionless reduction of `accountValueFromPrices` when transaction costs vanish (`c = 0`). -/
theorem accountValueFromPrices_zero_cost {Ω : Type*} {m : ℕ} (V₀ : ℝ)
    (S : Fin m → ℕ → Ω → ℝ) (K : Fin m → ℝ) (n : ℕ) (ω : Ω) :
    accountValueFromPrices V₀ S K 0 n ω =
      V₀ + ∑ i, (linearPolicy K V₀ i / S i 0 ω) * (S i n ω - S i 0 ω) := by
  simp [accountValueFromPrices_apply]

/-- Multi-period account value recursion with rebalancing every `n` stages under linear policy `K`
and proportional transaction cost rates `c`. -/
noncomputable def multiPeriodAccountValue {Ω : Type*} {m : ℕ} (V₀ : ℝ)
    (S : Fin m → ℕ → Ω → ℝ) (K c : Fin m → ℝ) (n : ℕ) : ℕ → Ω → ℝ
  | 0, _ => V₀
  | ℓ + 1, ω =>
    let Vprev := multiPeriodAccountValue V₀ S K c n ℓ ω
    Vprev + ∑ i, (linearPolicy K Vprev i / S i (n * ℓ) ω) *
      (S i (n * (ℓ + 1)) ω - S i (n * ℓ) ω) - ∑ i, linearPolicy K Vprev i * c i

/-- Definitional recursion characterization of `multiPeriodAccountValue`. -/
theorem multiPeriodAccountValue_def {Ω : Type*} {m : ℕ} (V₀ : ℝ)
    (S : Fin m → ℕ → Ω → ℝ) (K c : Fin m → ℝ) (n : ℕ) :
    (∀ ω, multiPeriodAccountValue V₀ S K c n 0 ω = V₀) ∧
      (∀ ℓ ω, multiPeriodAccountValue V₀ S K c n (ℓ + 1) ω =
        let Vprev := multiPeriodAccountValue V₀ S K c n ℓ ω
        Vprev + ∑ i, (linearPolicy K Vprev i / S i (n * ℓ) ω) *
          (S i (n * (ℓ + 1)) ω - S i (n * ℓ) ω) - ∑ i, linearPolicy K Vprev i * c i) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Initial account value `multiPeriodAccountValue V₀ S K c n 0 ω = V₀`. -/
@[simp, grind =]
theorem multiPeriodAccountValue_zero {Ω : Type*} {m : ℕ} (V₀ : ℝ)
    (S : Fin m → ℕ → Ω → ℝ) (K c : Fin m → ℝ) (n : ℕ) (ω : Ω) :
    multiPeriodAccountValue V₀ S K c n 0 ω = V₀ :=
  rfl

/-- One-rebalancing-step recursion for `multiPeriodAccountValue`. -/
@[simp, grind =]
theorem multiPeriodAccountValue_succ {Ω : Type*} {m : ℕ} (V₀ : ℝ)
    (S : Fin m → ℕ → Ω → ℝ) (K c : Fin m → ℝ) (n ℓ : ℕ) (ω : Ω) :
    multiPeriodAccountValue V₀ S K c n (ℓ + 1) ω =
      let Vprev := multiPeriodAccountValue V₀ S K c n ℓ ω
      Vprev + ∑ i, (linearPolicy K Vprev i / S i (n * ℓ) ω) *
        (S i (n * (ℓ + 1)) ω - S i (n * ℓ) ω) - ∑ i, linearPolicy K Vprev i * c i :=
  rfl

/-- After one rebalancing period (`ℓ = 1`), `multiPeriodAccountValue` equals
`accountValueFromPrices`. -/
theorem multiPeriodAccountValue_one {Ω : Type*} {m : ℕ} (V₀ : ℝ)
    (S : Fin m → ℕ → Ω → ℝ) (K c : Fin m → ℝ) (n : ℕ) (ω : Ω) :
    multiPeriodAccountValue V₀ S K c n 1 ω = accountValueFromPrices V₀ S K c n ω := by
  simp [multiPeriodAccountValue_succ, accountValueFromPrices_apply]

end PriceAndAccountDynamics

/-! ### Compound returns, fee-adjusted returns, and account value identity -/

section CompoundAndFeeAdjustedReturns

/-- The `n`-period compound net return
$\mathcal{X}_{n,i}(\omega) = \prod_{k=0}^{n-1}(1 + X_i(k, \omega)) - 1$ of asset `i`. -/
def compoundReturn {Ω : Type*} {m : ℕ} (X : ℕ → Ω → Fin m → ℝ) (n : ℕ)
    (i : Fin m) (ω : Ω) : ℝ :=
  (∏ k ∈ Finset.range n, (1 + X k ω i)) - 1

/-- Functional definitional identity for `compoundReturn`. -/
theorem compoundReturn_def {Ω : Type*} {m : ℕ} (X : ℕ → Ω → Fin m → ℝ) (n : ℕ)
    (i : Fin m) :
    compoundReturn X n i = fun ω ↦ (∏ k ∈ Finset.range n, (1 + X k ω i)) - 1 :=
  rfl

/-- Pointwise evaluation formula for `compoundReturn`. -/
@[simp, grind =]
theorem compoundReturn_apply {Ω : Type*} {m : ℕ} (X : ℕ → Ω → Fin m → ℝ) (n : ℕ)
    (i : Fin m) (ω : Ω) :
    compoundReturn X n i ω = (∏ k ∈ Finset.range n, (1 + X k ω i)) - 1 :=
  rfl

/-- Deterministic lower bound $\mathcal{X}_{\min,i} = (1 + X_{\min,i})^n - 1$ on the `n`-period
compound return of asset `i`. -/
def compoundReturnMin {m : ℕ} (X_min : Fin m → ℝ) (n : ℕ) (i : Fin m) : ℝ :=
  (1 + X_min i) ^ n - 1

/-- Definitional unfolding of `compoundReturnMin`. -/
theorem compoundReturnMin_def {m : ℕ} (X_min : Fin m → ℝ) (n : ℕ) :
    compoundReturnMin X_min n = fun i ↦ (1 + X_min i) ^ n - 1 :=
  rfl

/-- Coordinatewise evaluation of `compoundReturnMin`. -/
@[simp, grind =]
theorem compoundReturnMin_apply {m : ℕ} (X_min : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    compoundReturnMin X_min n i = (1 + X_min i) ^ n - 1 :=
  rfl

/-- Deterministic upper bound $\mathcal{X}_{\max,i} = (1 + X_{\max,i})^n - 1$ on the `n`-period
compound return of asset `i`. -/
def compoundReturnMax {m : ℕ} (X_max : Fin m → ℝ) (n : ℕ) (i : Fin m) : ℝ :=
  (1 + X_max i) ^ n - 1

/-- Definitional unfolding of `compoundReturnMax`. -/
theorem compoundReturnMax_def {m : ℕ} (X_max : Fin m → ℝ) (n : ℕ) :
    compoundReturnMax X_max n = fun i ↦ (1 + X_max i) ^ n - 1 :=
  rfl

/-- Coordinatewise evaluation of `compoundReturnMax`. -/
@[simp, grind =]
theorem compoundReturnMax_apply {m : ℕ} (X_max : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    compoundReturnMax X_max n i = (1 + X_max i) ^ n - 1 :=
  rfl

/-- Gross `n`-period compound return identity
$1 + \mathcal{X}_{n,i}(\omega) = \prod_{k=0}^{n-1} (1 + X_i(k, \omega))$. -/
theorem one_add_compoundReturn {Ω : Type*} {m : ℕ} (X : ℕ → Ω → Fin m → ℝ) (n : ℕ)
    (i : Fin m) (ω : Ω) :
    1 + compoundReturn X n i ω = ∏ k ∈ Finset.range n, (1 + X k ω i) := by
  rw [compoundReturn_apply]
  ring

/-- Expression of `compoundReturn` as the relative price change
$(S_i(n) - S_i(0)) / S_i(0)$ when $S_i(0) \ne 0$. -/
theorem compoundReturn_eq_price_diff_div {Ω : Type*} {m : ℕ} (S₀ : Fin m → ℝ)
    (X : ℕ → Ω → Fin m → ℝ) (n : ℕ) (i : Fin m) (ω : Ω) (hS₀ : S₀ i ≠ 0) :
    (priceProcess S₀ X i n ω - S₀ i) / S₀ i = compoundReturn X n i ω := by
  rw [priceProcess_eq_mul_prod, compoundReturn_apply]
  field_simp [hS₀]

/-- When `-1 < X_min i`, the compound return lower bound `compoundReturnMin X_min n i` strictly
exceeds `-1`. -/
theorem compoundReturnMin_gt_neg_one {m : ℕ} {X_min : Fin m → ℝ} {n : ℕ} {i : Fin m}
    (hX_min : -1 < X_min i) :
    -1 < compoundReturnMin X_min n i := by
  rw [compoundReturnMin_apply]
  have hpos : 0 < (1 + X_min i) ^ n := pow_pos (by linarith) n
  linarith

/-- Deterministic lower and upper bounds on `compoundReturn X n i ω` from per-period return bounds
`X_min i ≤ X k ω i ≤ X_max i` with `-1 < X_min i`. -/
theorem compoundReturn_bounds {Ω : Type*} {m : ℕ} {X : ℕ → Ω → Fin m → ℝ}
    {X_min X_max : Fin m → ℝ} {n : ℕ} {i : Fin m} {ω : Ω}
    (hX_min : -1 < X_min i) (hX : ∀ k < n, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i) :
    compoundReturnMin X_min n i ≤ compoundReturn X n i ω ∧
      compoundReturn X n i ω ≤ compoundReturnMax X_max n i := by
  have hmin_nonneg : 0 ≤ 1 + X_min i := by linarith
  have hlow : (1 + X_min i) ^ n ≤ ∏ k ∈ Finset.range n, (1 + X k ω i) := by
    calc (1 + X_min i) ^ n
        = ∏ _k ∈ Finset.range n, (1 + X_min i) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ k ∈ Finset.range n, (1 + X k ω i) := by
          gcongr with k hk
          linarith [(hX k (Finset.mem_range.mp hk)).1]
  have hupp : ∏ k ∈ Finset.range n, (1 + X k ω i) ≤ (1 + X_max i) ^ n := by
    calc ∏ k ∈ Finset.range n, (1 + X k ω i)
        ≤ ∏ _k ∈ Finset.range n, (1 + X_max i) := by
          gcongr with k hk
          · intro k hk
            exact hmin_nonneg.trans (by linarith [(hX k (Finset.mem_range.mp hk)).1])
          · exact (hX k (Finset.mem_range.mp hk)).2
      _ = (1 + X_max i) ^ n := by rw [Finset.prod_const, Finset.card_range]
  simp only [compoundReturnMin_apply, compoundReturn_apply, compoundReturnMax_apply]
  exact ⟨by linarith, by linarith⟩

/-- Fee-adjusted `n`-period net return $\widetilde{\mathcal{X}}_{n,i}(\omega) =
\mathcal{X}_{n,i}(\omega) - c_i$. -/
def feeAdjustedReturn {Ω : Type*} {m : ℕ} (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ)
    (n : ℕ) (i : Fin m) (ω : Ω) : ℝ :=
  compoundReturn X n i ω - c i

/-- Functional definitional identity for `feeAdjustedReturn`. -/
theorem feeAdjustedReturn_def {Ω : Type*} {m : ℕ} (X : ℕ → Ω → Fin m → ℝ)
    (c : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    feeAdjustedReturn X c n i = fun ω ↦ compoundReturn X n i ω - c i :=
  rfl

/-- Pointwise evaluation formula for `feeAdjustedReturn`. -/
@[simp, grind =]
theorem feeAdjustedReturn_apply {Ω : Type*} {m : ℕ} (X : ℕ → Ω → Fin m → ℝ)
    (c : Fin m → ℝ) (n : ℕ) (i : Fin m) (ω : Ω) :
    feeAdjustedReturn X c n i ω = compoundReturn X n i ω - c i :=
  rfl

/-- Fee-adjusted `n`-period gross return
$1 + \widetilde{\mathcal{X}}_{n,i}(\omega) = 1 + \mathcal{X}_{n,i}(\omega) - c_i$. -/
def feeAdjustedGrossReturn {Ω : Type*} {m : ℕ} (X : ℕ → Ω → Fin m → ℝ)
    (c : Fin m → ℝ) (n : ℕ) (i : Fin m) (ω : Ω) : ℝ :=
  1 + feeAdjustedReturn X c n i ω

/-- Functional definitional identity for `feeAdjustedGrossReturn`. -/
theorem feeAdjustedGrossReturn_def {Ω : Type*} {m : ℕ} (X : ℕ → Ω → Fin m → ℝ)
    (c : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    feeAdjustedGrossReturn X c n i = fun ω ↦ 1 + feeAdjustedReturn X c n i ω :=
  rfl

/-- Pointwise evaluation formula for `feeAdjustedGrossReturn`. -/
@[simp, grind =]
theorem feeAdjustedGrossReturn_apply {Ω : Type*} {m : ℕ} (X : ℕ → Ω → Fin m → ℝ)
    (c : Fin m → ℝ) (n : ℕ) (i : Fin m) (ω : Ω) :
    feeAdjustedGrossReturn X c n i ω = 1 + feeAdjustedReturn X c n i ω :=
  rfl

/-- Product-minus-cost formula for `feeAdjustedGrossReturn`. -/
theorem feeAdjustedGrossReturn_eq_prod_sub {Ω : Type*} {m : ℕ}
    (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) (i : Fin m) (ω : Ω) :
    feeAdjustedGrossReturn X c n i ω = (∏ k ∈ Finset.range n, (1 + X k ω i)) - c i := by
  rw [feeAdjustedGrossReturn_apply, feeAdjustedReturn_apply, compoundReturn_apply]
  ring

/-- Multiplicative account value identity $V_K(n) = (1 + K^T \widetilde{\mathcal{X}}_n) V(0)$
for `K ∈ unitSimplex m` and nonzero initial prices `S₀`. -/
theorem accountValueFromPrices_eq_mul_feeAdjusted {Ω : Type*} {m : ℕ} (V₀ : ℝ)
    (S₀ : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ) (K c : Fin m → ℝ) (n : ℕ) (ω : Ω)
    (hS₀ : ∀ i, S₀ i ≠ 0) (hK : K ∈ unitSimplex m) :
    accountValueFromPrices V₀ (priceProcess S₀ X) K c n ω =
      (1 + ∑ i, K i * feeAdjustedReturn X c n i ω) * V₀ := by
  rw [accountValueFromPrices_apply]
  have hterm : ∀ i : Fin m,
      (linearPolicy K V₀ i / priceProcess S₀ X i 0 ω) *
        (priceProcess S₀ X i n ω - priceProcess S₀ X i 0 ω) =
      K i * compoundReturn X n i ω * V₀ := by
    intro i
    calc (linearPolicy K V₀ i / priceProcess S₀ X i 0 ω) *
          (priceProcess S₀ X i n ω - priceProcess S₀ X i 0 ω)
        = K i * ((priceProcess S₀ X i n ω - S₀ i) / S₀ i) * V₀ := by
          rw [linearPolicy_apply, priceProcess_zero]
          ring
      _ = K i * compoundReturn X n i ω * V₀ := by
          rw [compoundReturn_eq_price_diff_div S₀ X n i ω (hS₀ i)]
  simp_rw [hterm, linearPolicy_apply, feeAdjustedReturn_apply, mul_sub]
  have hsum0 : (∑ i, K i) * V₀ = V₀ := by
    have h := sum_linearPolicy_eq hK V₀
    simpa [linearPolicy_apply, ← Finset.sum_mul] using h
  have hsum1 : ∑ i, K i * compoundReturn X n i ω * V₀ =
      (∑ i, K i * compoundReturn X n i ω) * V₀ := by
    rw [Finset.sum_mul]
  have hsum2 : ∑ i, K i * V₀ * c i = (∑ i, K i * c i) * V₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum1, hsum2, ← hsum0, sum_eq_one_of_mem_unitSimplex hK, Finset.sum_sub_distrib]
  ring

/-- Identification of the single-period portfolio gross return against `feeAdjustedGrossReturn`
with $1 + \sum_{i=1}^m K_i \widetilde{\mathcal{X}}_{n,i}(\omega)$ on `unitSimplex m`. -/
theorem portfolioGrossReturn_feeAdjustedGrossReturn_eq {Ω : Type*} {m : ℕ}
    (X : ℕ → Ω → Fin m → ℝ) (K c : Fin m → ℝ) (n : ℕ) (ω : Ω)
    (hK : K ∈ unitSimplex m) :
    ProbabilityTheory.portfolioGrossReturn K (feeAdjustedGrossReturn X c n) ω =
      1 + ∑ i, K i * feeAdjustedReturn X c n i ω := by
  rw [ProbabilityTheory.portfolioGrossReturn_apply]
  simp_rw [feeAdjustedGrossReturn_apply, mul_add, mul_one, Finset.sum_add_distrib,
    sum_eq_one_of_mem_unitSimplex hK]

end CompoundAndFeeAdjustedReturns

/-! ### Frequency-dependent ELG and concave program formulation -/

section ConcaveProgram

/-- Frequency-dependent expected logarithmic growth rate
$g_n(K) = \frac{1}{n} \mathbb{E}[\log(V_K(n) / V(0))]$ computed directly from account values. -/
noncomputable def freqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : Measure Ω)
    (V₀ : ℝ) (S : Fin m → ℕ → Ω → ℝ) (K c : Fin m → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∫ ω, Real.log (accountValueFromPrices V₀ S K c n ω / V₀) ∂P

/-- Definitional formula for `freqELG`. -/
theorem freqELG_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : Measure Ω)
    (V₀ : ℝ) (S : Fin m → ℕ → Ω → ℝ) (K c : Fin m → ℝ) (n : ℕ) :
    freqELG P V₀ S K c n =
      (1 / (n : ℝ)) * ∫ ω, Real.log (accountValueFromPrices V₀ S K c n ω / V₀) ∂P :=
  rfl

/-- Reduced frequency-dependent expected logarithmic growth rate
$\frac{1}{n} \mathbb{E}[\log(1 + K^T \widetilde{\mathcal{X}}_n)]$ expressed via
`ProbabilityTheory.expectedLogGrowth` on `feeAdjustedGrossReturn`. -/
noncomputable def reducedFreqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (K c : Fin m → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    ProbabilityTheory.expectedLogGrowth P (feeAdjustedGrossReturn X c n) K

/-- Definitional formula for `reducedFreqELG`. -/
theorem reducedFreqELG_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : Measure Ω)
    (X : ℕ → Ω → Fin m → ℝ) (K c : Fin m → ℝ) (n : ℕ) :
    reducedFreqELG P X K c n =
      (1 / (n : ℝ)) *
        ProbabilityTheory.expectedLogGrowth P (feeAdjustedGrossReturn X c n) K :=
  rfl

/-- The log-admissible subset of `unitSimplex m` consisting of weights whose fee-adjusted
portfolio gross return is `P`-almost everywhere strictly positive and log-integrable. -/
def logAdmissibleSimplex {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : Measure Ω)
    (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) : Set (Fin m → ℝ) :=
  {K ∈ unitSimplex m |
    ProbabilityTheory.IsAdmissibleKellyPortfolio P (feeAdjustedGrossReturn X c n) K}

/-- Definitional unfolding of `logAdmissibleSimplex`. -/
theorem logAdmissibleSimplex_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    logAdmissibleSimplex P X c n =
      {K ∈ unitSimplex m |
        ProbabilityTheory.IsAdmissibleKellyPortfolio P (feeAdjustedGrossReturn X c n) K} :=
  rfl

/-- Membership characterization for `logAdmissibleSimplex`. -/
@[simp, grind =]
theorem mem_logAdmissibleSimplex_iff {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ)
    (K : Fin m → ℝ) :
    K ∈ logAdmissibleSimplex P X c n ↔
      K ∈ unitSimplex m ∧
        ProbabilityTheory.IsAdmissibleKellyPortfolio P (feeAdjustedGrossReturn X c n) K :=
  Iff.rfl

private lemma logAdmissibleSimplex_eq_setOf_isAdmissibleKellyPortfolio
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : Measure Ω)
    (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    logAdmissibleSimplex P X c n =
      {K : Fin m → ℝ |
        ProbabilityTheory.IsAdmissibleKellyPortfolio P (feeAdjustedGrossReturn X c n) K} := by
  ext K
  rw [mem_logAdmissibleSimplex_iff, Set.mem_ofPred_eq]
  change (K ∈ Optimization.piStdSimplex (Fin m) ∧ _) ↔ _
  rw [Optimization.mem_piStdSimplex_iff]
  exact and_iff_right_of_imp fun h ↦ h.1

/-- Equivalence between `freqELG` and `reducedFreqELG` whenever `V₀ ≠ 0`, `∀ i, S₀ i ≠ 0`, and
`K ∈ unitSimplex m`. -/
theorem freqELG_eq_reducedFreqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (V₀ : ℝ) (S₀ : Fin m → ℝ) (X : ℕ → Ω → Fin m → ℝ)
    (K c : Fin m → ℝ) (n : ℕ) (hV₀ : V₀ ≠ 0) (hS₀ : ∀ i, S₀ i ≠ 0)
    (hK : K ∈ unitSimplex m) :
    freqELG P V₀ (priceProcess S₀ X) K c n = reducedFreqELG P X K c n := by
  rw [freqELG_def, reducedFreqELG_def, ProbabilityTheory.expectedLogGrowth_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [accountValueFromPrices_eq_mul_feeAdjusted V₀ S₀ X K c n ω hS₀ hK,
    mul_div_cancel_right₀ _ hV₀,
    ← portfolioGrossReturn_feeAdjustedGrossReturn_eq X K c n ω hK,
    ProbabilityTheory.portfolioLogGrowth_apply]

/-- Convexity of `logAdmissibleSimplex P X c n` over `ℝ`. -/
theorem convex_logAdmissibleSimplex {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    Convex ℝ (logAdmissibleSimplex P X c n) := by
  rw [logAdmissibleSimplex_eq_setOf_isAdmissibleKellyPortfolio]
  exact ProbabilityTheory.convex_setOf_isAdmissibleKellyPortfolio

/-- Concavity of `K ↦ reducedFreqELG P X K c n` on `logAdmissibleSimplex P X c n`. -/
theorem concaveOn_logAdmissible_reducedFreqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin m → ℝ) (c : Fin m → ℝ) (n : ℕ) :
    ConcaveOn ℝ (logAdmissibleSimplex P X c n) (fun K ↦ reducedFreqELG P X K c n) := by
  rw [logAdmissibleSimplex_eq_setOf_isAdmissibleKellyPortfolio]
  have hconc : ConcaveOn ℝ
      {K : Fin m → ℝ |
        ProbabilityTheory.IsAdmissibleKellyPortfolio P (feeAdjustedGrossReturn X c n) K}
      (ProbabilityTheory.expectedLogGrowth P (feeAdjustedGrossReturn X c n)) :=
    ProbabilityTheory.concaveOn_admissible_expectedLogGrowth
  have hnonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  simpa [reducedFreqELG_def, smul_eq_mul] using hconc.smul hnonneg

private lemma measurable_feeAdjustedGrossReturn {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {X : ℕ → Ω → Fin m → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (c : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    Measurable (feeAdjustedGrossReturn X c n i) := by
  have hterm : ∀ k ∈ Finset.range n, Measurable (fun ω ↦ 1 + X k ω i) := fun k _ ↦
    measurable_const.add ((measurable_pi_apply i).comp (hX_meas k))
  have hprod : Measurable (fun ω ↦ ∏ k ∈ Finset.range n, (1 + X k ω i)) :=
    Finset.measurable_prod (Finset.range n) hterm
  have hfun : feeAdjustedGrossReturn X c n i =
      fun ω ↦ (∏ k ∈ Finset.range n, (1 + X k ω i)) - c i := by
    ext ω
    exact feeAdjustedGrossReturn_eq_prod_sub X c n i ω
  rw [hfun]
  exact hprod.sub_const (c i)

private lemma measurable_portfolioLogGrowth_feeAdjusted {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {X : ℕ → Ω → Fin m → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (c : Fin m → ℝ) (n : ℕ) (K : Fin m → ℝ) :
    Measurable (ProbabilityTheory.portfolioLogGrowth K (feeAdjustedGrossReturn X c n)) := by
  have hgross : Measurable
      (ProbabilityTheory.portfolioGrossReturn K (feeAdjustedGrossReturn X c n)) := by
    rw [ProbabilityTheory.portfolioGrossReturn_def]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_feeAdjustedGrossReturn hX_meas c n i)
  rw [ProbabilityTheory.portfolioLogGrowth_def]
  exact Real.measurable_log.comp hgross

private lemma pos_of_mem_unitSimplex {m : ℕ} {K : Fin m → ℝ} (hK : K ∈ unitSimplex m) :
    0 < m := by
  by_contra! hm
  have hm0 : m = 0 := Nat.le_zero.mp hm
  subst hm0
  have hsum := sum_eq_one_of_mem_unitSimplex hK
  simp at hsum

private lemma ae_portfolioLogGrowth_bounds {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 0 < m) {P : Measure Ω}
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ}
    (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hsurv : ∀ i, 0 < (1 + X_min i) ^ n - c i) :
    ∃ B : ℝ,
      (∀ᵐ ω ∂P, ∀ K ∈ unitSimplex m,
        0 < ProbabilityTheory.portfolioGrossReturn K (feeAdjustedGrossReturn X c n) ω) ∧
      (∀ᵐ ω ∂P, ∀ K ∈ unitSimplex m,
        ‖ProbabilityTheory.portfolioLogGrowth K (feeAdjustedGrossReturn X c n) ω‖ ≤ B) := by
  have hne : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let L : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (1 + X_min i) ^ n - c i)
  let U : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (1 + X_max i) ^ n - c i)
  have hL_pos : 0 < L := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hsurv i
  refine ⟨max |Real.log L| |Real.log U|, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hX_bnd] with ω hω K hK
    have hR : ∀ i, L ≤ feeAdjustedGrossReturn X c n i ω := by
      intro i
      obtain ⟨hlow, _⟩ := compoundReturn_bounds (hX_min i) (fun k _ ↦ hω k i)
      have hLi : L ≤ (1 + X_min i) ^ n - c i :=
        Finset.inf'_le (fun j ↦ (1 + X_min j) ^ n - c j) (Finset.mem_univ i)
      rw [feeAdjustedGrossReturn_apply, feeAdjustedReturn_apply]
      rw [compoundReturnMin_apply] at hlow
      linarith
    rw [ProbabilityTheory.portfolioGrossReturn_apply]
    have hsumL : L ≤ ∑ i, K i * feeAdjustedGrossReturn X c n i ω := by
      calc L = ∑ i, K i * L := by
            rw [← Finset.sum_mul, sum_eq_one_of_mem_unitSimplex hK, one_mul]
        _ ≤ ∑ i, K i * feeAdjustedGrossReturn X c n i ω :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hR i) (nonneg_of_mem_unitSimplex hK i)
    exact lt_of_lt_of_le hL_pos hsumL
  · filter_upwards [ae_all_iff.mpr hX_bnd] with ω hω K hK
    have hR : ∀ i, L ≤ feeAdjustedGrossReturn X c n i ω ∧
        feeAdjustedGrossReturn X c n i ω ≤ U := by
      intro i
      obtain ⟨hlow, hupp⟩ := compoundReturn_bounds (hX_min i) (fun k _ ↦ hω k i)
      have hLi : L ≤ (1 + X_min i) ^ n - c i :=
        Finset.inf'_le (fun j ↦ (1 + X_min j) ^ n - c j) (Finset.mem_univ i)
      have hUi : (1 + X_max i) ^ n - c i ≤ U :=
        Finset.le_sup' (fun j ↦ (1 + X_max j) ^ n - c j) (Finset.mem_univ i)
      rw [feeAdjustedGrossReturn_apply, feeAdjustedReturn_apply]
      rw [compoundReturnMin_apply] at hlow
      rw [compoundReturnMax_apply] at hupp
      exact ⟨by linarith, by linarith⟩
    rw [ProbabilityTheory.portfolioLogGrowth_apply, ProbabilityTheory.portfolioGrossReturn_apply,
      Real.norm_eq_abs]
    have hsumL : L ≤ ∑ i, K i * feeAdjustedGrossReturn X c n i ω := by
      calc L = ∑ i, K i * L := by
            rw [← Finset.sum_mul, sum_eq_one_of_mem_unitSimplex hK, one_mul]
        _ ≤ ∑ i, K i * feeAdjustedGrossReturn X c n i ω :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hR i).1 (nonneg_of_mem_unitSimplex hK i)
    have hsumU : ∑ i, K i * feeAdjustedGrossReturn X c n i ω ≤ U := by
      calc ∑ i, K i * feeAdjustedGrossReturn X c n i ω
          ≤ ∑ i, K i * U :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hR i).2 (nonneg_of_mem_unitSimplex hK i)
        _ = U := by rw [← Finset.sum_mul, sum_eq_one_of_mem_unitSimplex hK, one_mul]
    have hG_pos : 0 < ∑ i, K i * feeAdjustedGrossReturn X c n i ω := lt_of_lt_of_le hL_pos hsumL
    have hlogL : Real.log L ≤ Real.log (∑ i, K i * feeAdjustedGrossReturn X c n i ω) :=
      Real.log_le_log hL_pos hsumL
    have hlogU : Real.log (∑ i, K i * feeAdjustedGrossReturn X c n i ω) ≤ Real.log U :=
      Real.log_le_log hG_pos hsumU
    rw [abs_le]
    refine ⟨?_, hlogU.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    linarith [neg_abs_le (Real.log L), le_max_left |Real.log L| |Real.log U|]

/-- Under per-period return bounds and worst-case survival positivity
`∀ i, 0 < (1 + X_min i) ^ n - c i`, every portfolio `K ∈ unitSimplex m` belongs to
`ProbabilityTheory.IsAdmissibleKellyPortfolio P (feeAdjustedGrossReturn X c n)`. -/
theorem integrableLogGrowth_feeAdjusted_of_bounded_pos {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ}
    (hm : 0 < m) (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hsurv : ∀ i, 0 < (1 + X_min i) ^ n - c i)
    {K : Fin m → ℝ} (hK : K ∈ unitSimplex m) :
    ProbabilityTheory.IsAdmissibleKellyPortfolio P (feeAdjustedGrossReturn X c n) K := by
  obtain ⟨B, hae_pos, hae_bnd⟩ := ae_portfolioLogGrowth_bounds hm hX_min hX_bnd hsurv
  refine ProbabilityTheory.isAdmissibleKellyPortfolio_iff.mpr
    ⟨Optimization.mem_piStdSimplex_iff.mp hK, hae_pos.mono fun _ hω ↦ hω K hK, ?_⟩
  rw [ProbabilityTheory.integrableLogGrowth_iff]
  refine (integrable_const B).mono'
    (measurable_portfolioLogGrowth_feeAdjusted hX_meas c n K).aestronglyMeasurable
    (hae_bnd.mono fun _ hω ↦ hω K hK)

/-- Under per-period return bounds and worst-case survival positivity
`∀ i, 0 < (1 + X_min i) ^ n - c i`, `logAdmissibleSimplex P X c n` equals `unitSimplex m`. -/
theorem logAdmissibleSimplex_eq_unitSimplex {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ}
    (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hsurv : ∀ i, 0 < (1 + X_min i) ^ n - c i) :
    logAdmissibleSimplex P X c n = unitSimplex m := by
  ext K
  rw [mem_logAdmissibleSimplex_iff]
  refine ⟨fun h ↦ h.1, fun hK ↦ ⟨hK, integrableLogGrowth_feeAdjusted_of_bounded_pos
    (pos_of_mem_unitSimplex hK) hX_meas hX_min hX_bnd hsurv hK⟩⟩

/-- Concavity of `K ↦ reducedFreqELG P X K c n` on `unitSimplex m` under almost-everywhere
positive fee-adjusted gross returns and simplex-wide log-integrability. -/
theorem concaveOn_reducedFreqELG_of_pos {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {X : ℕ → Ω → Fin m → ℝ} {c : Fin m → ℝ} {n : ℕ}
    (h_pos : ∀ᵐ ω ∂P, ∀ i, 0 < feeAdjustedGrossReturn X c n i ω)
    (h_int : ∀ K ∈ unitSimplex m,
      ProbabilityTheory.IntegrableLogGrowth P (feeAdjustedGrossReturn X c n) K) :
    ConcaveOn ℝ (unitSimplex m) (fun K ↦ reducedFreqELG P X K c n) := by
  have hconc : ConcaveOn ℝ {K : Fin m → ℝ | ProbabilityTheory.IsProbDist K}
      (ProbabilityTheory.expectedLogGrowth P (feeAdjustedGrossReturn X c n)) :=
    ProbabilityTheory.concaveOn_expectedLogGrowth h_pos fun K hK ↦
      h_int K (Optimization.mem_piStdSimplex_iff.mpr hK)
  have hset : unitSimplex m = {K : Fin m → ℝ | ProbabilityTheory.IsProbDist K} := by
    ext K
    exact Optimization.mem_piStdSimplex_iff
  rw [hset]
  have hnonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  simpa [reducedFreqELG_def, smul_eq_mul] using hconc.smul hnonneg

/-- Concavity of `K ↦ reducedFreqELG P X K c n` on `unitSimplex m` under per-period return bounds
and worst-case survival positivity `∀ i, 0 < (1 + X_min i) ^ n - c i`. -/
theorem concaveOn_reducedFreqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ}
    (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hsurv : ∀ i, 0 < (1 + X_min i) ^ n - c i) :
    ConcaveOn ℝ (unitSimplex m) (fun K ↦ reducedFreqELG P X K c n) := by
  rw [← logAdmissibleSimplex_eq_unitSimplex hX_meas hX_min hX_bnd hsurv]
  exact concaveOn_logAdmissible_reducedFreqELG P X c n

/-- Continuity of `K ↦ reducedFreqELG P X K c n` on `unitSimplex m` under per-period return
bounds and worst-case survival positivity `∀ i, 0 < (1 + X_min i) ^ n - c i`, proved via
dominated convergence. -/
theorem continuousOn_reducedFreqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ}
    (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hsurv : ∀ i, 0 < (1 + X_min i) ^ n - c i) :
    ContinuousOn (fun K ↦ reducedFreqELG P X K c n) (unitSimplex m) := by
  intro K₀ hK₀
  have hm : 0 < m := pos_of_mem_unitSimplex hK₀
  obtain ⟨B, hae_pos, hae_bnd⟩ := ae_portfolioLogGrowth_bounds hm hX_min hX_bnd hsurv
  let F : (Fin m → ℝ) → Ω → ℝ := fun K ω ↦
    ProbabilityTheory.portfolioLogGrowth K (feeAdjustedGrossReturn X c n) ω
  have hF_meas : ∀ᶠ K in 𝓝[unitSimplex m] K₀, AEStronglyMeasurable (F K) P :=
    Eventually.of_forall fun K ↦
      (measurable_portfolioLogGrowth_feeAdjusted hX_meas c n K).aestronglyMeasurable
  have hF_bound : ∀ᶠ K in 𝓝[unitSimplex m] K₀, ∀ᵐ ω ∂P, ‖F K ω‖ ≤ B :=
    eventually_nhdsWithin_of_forall fun K hK ↦ hae_bnd.mono fun _ hω ↦ hω K hK
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun K ↦ F K ω) (𝓝[unitSimplex m] K₀) (𝓝 (F K₀ ω)) := by
    filter_upwards [hae_pos] with ω hω
    have hpos₀ :
        0 < ProbabilityTheory.portfolioGrossReturn K₀ (feeAdjustedGrossReturn X c n) ω :=
      hω K₀ hK₀
    have hcont_gross :
        Continuous (fun K : Fin m → ℝ ↦
          ProbabilityTheory.portfolioGrossReturn K (feeAdjustedGrossReturn X c n) ω) := by
      simp only [ProbabilityTheory.portfolioGrossReturn_def]
      exact continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul continuous_const
    have hcont_at :
        ContinuousAt (fun K : Fin m → ℝ ↦
          Real.log (ProbabilityTheory.portfolioGrossReturn K (feeAdjustedGrossReturn X c n) ω))
          K₀ :=
      ContinuousAt.log hcont_gross.continuousAt hpos₀.ne'
    exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  have hint_lim : Tendsto (fun K ↦ ∫ ω, F K ω ∂P) (𝓝[unitSimplex m] K₀) (𝓝 (∫ ω, F K₀ ω ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) hF_meas hF_bound
      (integrable_const B) hF_lim
  change ContinuousWithinAt (fun K ↦ reducedFreqELG P X K c n) (unitSimplex m) K₀
  rw [ContinuousWithinAt]
  simp_rw [reducedFreqELG_def, ProbabilityTheory.expectedLogGrowth_def]
  exact tendsto_const_nhds.mul hint_lim

/-- Existence of a maximizer in `unitSimplex m` for `K ↦ reducedFreqELG P X K c n` under
`0 < m`, per-period return bounds, and worst-case survival positivity. -/
theorem exists_isMaxOn_reducedFreqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ}
    (hm : 0 < m) (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hsurv : ∀ i, 0 < (1 + X_min i) ^ n - c i) :
    ∃ KStar ∈ unitSimplex m,
      IsMaxOn (fun K ↦ reducedFreqELG P X K c n) (unitSimplex m) KStar :=
  (isCompact_unitSimplex m).exists_isMaxOn (nonempty_unitSimplex hm)
    (continuousOn_reducedFreqELG hX_meas hX_min hX_bnd hsurv)

/-- Existence of a maximizer in `unitSimplex m` for `K ↦ freqELG P V₀ (priceProcess S₀ X) K c n`
under `0 < m`, nonzero initial wealth and prices, per-period return bounds, and worst-case
survival positivity. -/
theorem exists_isMaxOn_freqELG {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {V₀ : ℝ} {S₀ : Fin m → ℝ} {X : ℕ → Ω → Fin m → ℝ} {X_min X_max c : Fin m → ℝ} {n : ℕ}
    (hm : 0 < m) (hV₀ : V₀ ≠ 0) (hS₀ : ∀ i, S₀ i ≠ 0)
    (hX_meas : ∀ k, Measurable (X k)) (hX_min : ∀ i, -1 < X_min i)
    (hX_bnd : ∀ k, ∀ᵐ ω ∂P, ∀ i, X_min i ≤ X k ω i ∧ X k ω i ≤ X_max i)
    (hsurv : ∀ i, 0 < (1 + X_min i) ^ n - c i) :
    ∃ KStar ∈ unitSimplex m,
      IsMaxOn (fun K ↦ freqELG P V₀ (priceProcess S₀ X) K c n) (unitSimplex m) KStar := by
  obtain ⟨KStar, hKStar, hmax⟩ :=
    exists_isMaxOn_reducedFreqELG hm hX_meas hX_min hX_bnd hsurv
  refine ⟨KStar, hKStar, fun K hK ↦ ?_⟩
  rw [Set.mem_ofPred_eq]
  dsimp only
  rw [freqELG_eq_reducedFreqELG P V₀ S₀ X K c n hV₀ hS₀ hK,
    freqELG_eq_reducedFreqELG P V₀ S₀ X KStar c n hV₀ hS₀ hKStar]
  exact hmax hK

end ConcaveProgram

end Papers.arxiv_2301_02754
