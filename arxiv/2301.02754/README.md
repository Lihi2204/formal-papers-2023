# On Frequency-Based Optimal Portfolio with Transaction Costs

Formalization in Lean 4 of Chung-Han Hsieh and Yi-Shan Wong, *On Frequency-Based Optimal Portfolio with Transaction Costs* (preprint title: *On Frequency Dependent Log-Optimal Portfolio with Transaction Costs*).

## Formalization Notes

This document records four mathematical statement discrepancies identified while formalizing the compiled source `main_arxiv.tex` (`arXiv:2301.02754v1`) of Chung-Han Hsieh and Yi-Shan Wong, *On Frequency-Based Optimal Portfolio with Transaction Costs* (preprint title: *On Frequency Dependent Log-Optimal Portfolio with Transaction Costs*). All four items include machine-checked counterexamples on genuine Section 2 infinite-product Bernoulli markets under standard Lean axioms in [ErrataCounterexamples.lean](Papers/arxiv_2301_02754/ErrataCounterexamples.lean) together with sharp amended theorems in [Market.lean](Papers/arxiv_2301_02754/Market.lean), [DominanceAndSurvival.lean](Papers/arxiv_2301_02754/DominanceAndSurvival.lean), and [TwoAssetExamples.lean](Papers/arxiv_2301_02754/TwoAssetExamples.lean).

---

### 1. Dominance Lemma Without Survival Positivity (Lemma 2.2)

- **Source location**: `main_arxiv.tex`, Section 2.3, Lemma 2.2, lines 345–382 (`arXiv:2301.02754v1`). (The same survival-positivity omission appears in Lemma 2.1, lines 288–300, as later acknowledged by the authors in Section 3, lines 454–456.)
- **Source statement**: For $m \ge 2$ assets, if Asset $j$ satisfies
  $$\mathbb{E}\!\left[\frac{1 + \widetilde{\mathcal{X}}_{n,i}}{1 + \widetilde{\mathcal{X}}_{n,j}}\right] \le 1$$
  for all $i \ne j$, then $K^* = e_j$ maximizes $g_n(K)$ over $\mathcal{K}$ for all $n \ge 1$.
- **Note**: Neither the Section 2 standing assumptions ($X_{\min, i} > -1$, $c_i \in [0, c_{\max}]$ with $c_{\max} \in (0, 1)$) nor Lemma 2.2 require the fee-adjusted gross return $1 + \widetilde{\mathcal{X}}_{n,j} = \prod_{k=0}^{n-1}(1 + X_j(k)) - c_j$ to remain strictly positive almost surely (or $(1 + X_{\min, j})^n > c_j$). In the proof (lines 369–376), Jensen's inequality is applied to $\log((K^T \widetilde{\mathcal{R}}_n) / \widetilde{\mathcal{R}}_{n,j})$, which requires $\widetilde{\mathcal{R}}_{n,j} = 1 + \widetilde{\mathcal{X}}_{n,j} > 0$. When $1 + \widetilde{\mathcal{X}}_{n,j}$ takes negative values with positive probability, the ratio $(1 + \widetilde{\mathcal{X}}_{n,i})/(1 + \widetilde{\mathcal{X}}_{n,j})$ becomes negative on those outcomes, allowing the ratio expectation to be $\le 1$ while $K^* = e_j$ suffers negative terminal wealth ($V_{e_j}(n) \le 0$) with positive probability and achieves strictly lower expected logarithmic growth than riskless cash.
- **Machine-checked counterexamples** ([ErrataCounterexamples.lean](Papers/arxiv_2301_02754/ErrataCounterexamples.lean)):
  - On the infinite-product Bernoulli space `dominanceCounterexampleMeasure` ($p = 9/10$) with $m = 2$, $n = 1$, riskless cash $X_0(k) = 0$ ($c_0 = 0$), and risky asset $X_1(k) \in \{3/2, -1/2\}$ with $c_1 = 3/5$, all Section 2 standing assumptions hold (`dominanceCounterexample_isSection2Market`) and $\mathbb{E}[(1 + \widetilde{\mathcal{X}}_{1,0})/(1 + \widetilde{\mathcal{X}}_{1,1})] = -10/19 \le 1$ (`dominanceCounterexample_ratio_eq`, `dominanceCounterexample_ratio_le`), yet $e_1 = (0, 1)$ survives only with probability $9/10$ (`counterexample_dominance_fails_survival`), experiences negative terminal wealth with probability $1/10$ (`dominanceCounterexample_bankruptcy_prob`), and fails log-admissibility (`counterexample_dominance_without_survival`).
  - Taking downside return $-4001/10000 > -1$ (`dominanceTotalizedCounterexampleReturn`) yields fee-adjusted gross return $-1/10000 < 0$ with probability $1/10$, ratio expectation $\le 1$, and strict suboptimality of $e_1$ relative to riskless cash $e_0$ even under totalized real logarithm (`counterexample_dominance_totalized_log`).
- **Amended statements** ([Market.lean](Papers/arxiv_2301_02754/Market.lean), [DominanceAndSurvival.lean](Papers/arxiv_2301_02754/DominanceAndSurvival.lean)):
  - `concaveOn_logAdmissible_reducedFreqELG` and `dominance_with_costs_logAdmissible`: establish concavity and dominance over `logAdmissibleSimplex P X c n` without extra survival bounds on all assets.
  - `concaveOn_reducedFreqELG`, `continuousOn_reducedFreqELG`, `exists_isMaxOn_freqELG`, `dominance_with_costs`, `dominance_with_costs_of_survival`, and `dominance_freqELG_of_survival`: establish full-simplex concavity, attainment, and dominance across `unitSimplex m` under per-period return bounds and worst-case survival positivity $\forall i,\, 0 < (1 + X_{\min, i})^n - c_i$ (equivalently $X_{\min, i} > c_i^{1/n} - 1$).

---

### 2. Two-Asset Toy Example Cutoff Threshold for $n = 1$ (Example 3.1)

- **Source location**: `main_arxiv.tex`, Section 3.1, Example 3.1, lines 584–593 (`arXiv:2301.02754v1`).
- **Source statement**: For $n = 1$, riskless cash $X_1(k) = 0$ ($c_1 = 0$), and binary risky asset $X_2(k) \in \{-1/2, 1/2\}$ with $P(X_2(k) = 1/2) = p \in (1/2 + c_2, 1)$ and $0 \le c_2 < 1/2$, Equation (17) states that the true log-optimal weight is
  $$K_2^* = \begin{cases} \widehat{K}_2^* & \text{if } p \in \left(\frac{1}{2} + c_2,\, \frac{4c_2^2 + 8c_2 + 3}{4 + 8c_2}\right], \\ 1 & \text{if } p \in \left[\frac{4c_2^2 + 8c_2 + 3}{4 + 8c_2},\, 1\right). \end{cases}$$
- **Note**:
  1. For $0 < c_2 < 1/2$, the true log-optimal weight $K_2^* = (p - 1/2 - c_2) / (1/4 - c_2^2)$ differs from the quadratic KKT solution $\widehat{K}_2^*$ on the interior interval, and the boundary threshold $p_1(c_2) := \frac{4c_2^2 + 8c_2 + 3}{4 + 8c_2}$ is the cutoff at which the **approximate** weight $\widehat{K}_2^*$ reaches $1$, not the threshold at which the **true** log-optimal weight $K_2^*$ reaches $1$.
  2. By Lemma 2.2 applied at $n = 1$, $e_2 = (0, 1)$ is log-optimal if and only if
     $$\mathbb{E}\!\left[\frac{1 + \widetilde{\mathcal{X}}_{1,1}}{1 + \widetilde{\mathcal{X}}_{1,2}}\right] = \frac{p}{3/2 - c_2} + \frac{1 - p}{1/2 - c_2} \le 1 \iff p \ge p_2(c_2) := \frac{3}{4} + c_2 - c_2^2 = \frac{3 + 4c_2 - 4c_2^2}{4}.$$
     Because
     $$p_2(c_2) - p_1(c_2) = \frac{2c_2(1 - 4c_2^2)}{4 + 8c_2} = \frac{c_2(1 - 2c_2)}{2} > 0 \quad \text{for all } c_2 \in \left(0, \tfrac{1}{2}\right),$$
     whenever $p \in [p_1(c_2), p_2(c_2))$, the approximate log-optimal weight is $\widehat{K}_2^* = 1$ whereas the true log-optimal portfolio $K^*$ remains strictly interior ($K_2^* < 1$). Both thresholds coincide at $3/4$ when $c_2 = 0$.
- **Machine-checked counterexample** ([ErrataCounterexamples.lean](Papers/arxiv_2301_02754/ErrataCounterexamples.lean)):
  - `counterexample_twoAsset_n1_approx_vs_exact`: For $c = (0, 1/10)$ and $p = 4/5 = p_1(1/10)$ on the infinite-product Bernoulli market `twoAssetCutoffCounterexampleMeasure` / `twoAssetCutoffReturn`, all Section 2 standing assumptions hold (`twoAssetCutoff_isSection2Market`) and $e_1 = (0, 1)$ satisfies `IsApproxLogOptimalKKT` and maximizes `approxFreqELG` over `unitSimplex 2` (`twoAssetCutoff_approx_isMaxOn`), yet $K = (1/6, 5/6) \in \mathrm{unitSimplex}\, 2$ achieves strictly higher `reducedFreqELG` and `freqELG` than $(0, 1)$ (while the exact dominance threshold is $p_2(1/10) = 21/25 = 0.84$, and at $p = 4/5$ the dominance ratio expectation is $15/14 > 1$).
- **Amended statements** ([TwoAssetExamples.lean](Papers/arxiv_2301_02754/TwoAssetExamples.lean)):
  - `isMaxOn_twoAsset_approx_n1_interior` and `isMaxOn_twoAsset_approx_n1_boundary`: characterize KKT optimality of $\widehat{K}^*$ on $(1/2 + c_2, p_1(c_2)]$ and of $(0, 1)$ on $[p_1(c_2), 1]$.
  - `isMaxOn_twoAsset_exact_n1_interior` and `isMaxOn_twoAsset_exact_n1_dominance`: prove exact `reducedFreqELG` optimality of `twoAssetExactOptWeightOne c₂ p` (with risky weight $(p - 1/2 - c_2)/(1/4 - c_2^2)$) on $(1/2 + c_2, 3/4 + c_2 - c_2^2]$ and of $(0, 1)$ on $[3/4 + c_2 - c_2^2, 1]$.
  - `twoAsset_n1_zero_cost_kelly`, `isMaxOn_twoAsset_exact_n1_zero_cost_kelly_interior`, and `isMaxOn_twoAsset_exact_n1_zero_cost_kelly_boundary`: prove the $c_2 = 0$ exact Kelly identities and `IsMaxOn reducedFreqELG` optimality of $K_2^* = 2(2p - 1)$ on $(1/2, 3/4]$ and $K_2^* = 1$ on $[3/4, 1]$.

---

### 3. Asymptotic Buy-and-Hold Survival Limit (Remark 3.1(i))

- **Source location**: `main_arxiv.tex`, Section 3, Remark 3.1(i), line 446 (`arXiv:2301.02754v1`).
- **Source statement**: "On the other hand, if $n \to \infty$, which corresponds to buy and hold, then we must have $X_{\min, i} > 0$ for all $i$."
- **Note**: For any $c_i \in (0, 1)$, we have $c_i^{1/n} - 1 < 0$ for every $n \ge 1$ and $\lim_{n \to \infty} (c_i^{1/n} - 1) = 0$. Consequently, the limiting inequality deduced from $X_{\min, i} > c_i^{1/n} - 1$ for all $n \ge 1$ is the non-strict bound $X_{\min, i} \ge 0$, not $X_{\min, i} > 0$. Indeed, $X_{\min, i} = 0$ (such as riskless zero-interest cash) satisfies $0 > c_i^{1/n} - 1$ and survives with probability $1$ for every $n \ge 1$.
- **Machine-checked counterexample** ([ErrataCounterexamples.lean](Papers/arxiv_2301_02754/ErrataCounterexamples.lean)):
  - `counterexample_remark31_asymptotic_strict`: for every $c_i \in (0, 1)$, proves $c_i^{1/n} - 1 < 0$ for all $n \ge 1$, $\neg (0 > 0)$, and $P(V_{e_0}(n) > 0) = 1$ for all $n \ge 1$ under `twoAssetReturn` with costs $![c_i, c_i]$.
- **Amended statement** ([DominanceAndSurvival.lean](Papers/arxiv_2301_02754/DominanceAndSurvival.lean)):
  - `nonneg_of_forall_survival_threshold`: proves the sharp asymptotic limit $0 \le X_{\min, i}$.

---

### 4. Two-Asset Toy Example Exact vs. Approximate Optimum for $n = 2$ (Example 3.1)

- **Source location**: `main_arxiv.tex`, Section 3.1, Example 3.1, lines 598–614 (`arXiv:2301.02754v1`).
- **Source statement**: For $n = 2$ and $c_2 \in [0, 1/4)$, Equation (18) states that the log-optimal weight is $K_2^* = \widehat{K}_2^*$ on $(1/2 + c_2, -\frac{4c_2 - 9}{8c_2 + 6} - \frac{1}{4}C)$ and $K_2^* = 1$ on $[-\frac{4c_2 - 9}{8c_2 + 6} - \frac{1}{4}C, 1]$; specializing to $c_2 = 0$, line 614 states $K_2^* = \frac{16p^2 + 16p - 12}{32p^2 - 16p + 9}$ for $p \in (1/2, 3/4)$ and $K_2^* = 1$ for $p \in [3/4, 1]$.
- **Note**: While the boundary cutoff $-\frac{4c_2 - 9}{8c_2 + 6} - \frac{1}{4}C$ is the exact Dominance Lemma threshold for $K_2^* = 1$ (reducing to $3/4$ at $c_2 = 0$), the closed-form interior formula $\widehat{K}_2^*$ maximizes the **quadratic approximation** $\widehat{g}_2(K)$, not the exact expected logarithmic growth $g_2(K)$, even when $c_2 = 0$.
- **Machine-checked counterexample** ([ErrataCounterexamples.lean](Papers/arxiv_2301_02754/ErrataCounterexamples.lean)):
  - `counterexample_twoAsset_n2_approx_vs_exact`: for $c = (0, 0)$ and $p = 2/3 \in (1/2, 3/4)$ on `(ℕ → Bool, iidBernoulliMeasure (2 / 3))`, all Section 2 standing assumptions hold and `twoAssetApproxOptWeightTwo 0 (2 / 3) = ![61 / 113, 52 / 113]` maximizes `approxFreqELG` over `unitSimplex 2`, yet `![1 / 3, 2 / 3] ∈ unitSimplex 2` achieves strictly greater exact `reducedFreqELG` and `freqELG`, so `twoAssetApproxOptWeightTwo 0 (2 / 3)` does not maximize exact `reducedFreqELG` or `freqELG`.
- **Amended statements** ([TwoAssetExamples.lean](Papers/arxiv_2301_02754/TwoAssetExamples.lean)):
  - `isMaxOn_twoAsset_approx_n2_interior`: proves that `twoAssetApproxOptWeightTwo c₂ p` maximizes the quadratic approximation `approxFreqELG` over `unitSimplex 2` for $0 \le c_2 < 1/4$ and $1/2 + c_2 < p \le 1$.
  - `isMaxOn_twoAsset_exact_n2_dominance` and `twoAsset_n2_zero_cost`: prove exact `reducedFreqELG` optimality of $(0, 1)$ on $[-\frac{4c_2 - 9}{8c_2 + 6} - \frac{1}{4}C, 1]$ and the $c_2 = 0$ algebraic specializations.

## Source & Attribution

- **Title**: *On Frequency-Based Optimal Portfolio with Transaction Costs*
- **Author(s)**: Chung-Han Hsieh, Yi-Shan Wong
- **Copyright**: Copyright © 2023 Chung-Han Hsieh, Yi-Shan Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.02754 (`arXiv:2301.02754v1`); DOI: https://doi.org/10.1109/LCSYS.2023.3334951; IEEE Control Systems Letters vol.7, pp. 3489-3494, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Verification

All formalized definitions, theorems, closed-form examples, non-degenerate joint witnesses, and counterexamples are machine-checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero unproved axioms or `sorry` placeholders.

### Formalized Content

1. **Frequency-Dependent Market & Concave ELG Program (Section 2)**:
   - Long-only unit simplex portfolio weights $\mathcal{K} = \{K \in \mathbb{R}^m : K_i \ge 0,\; \sum_{i=1}^m K_i = 1\}$, linear investment rule $u_i(k) = K_i V(k)$, and discrete-time price dynamics $S_i(k+1) = (1 + X_i(k)) S_i(k)$.
   - Account value dynamics under $n$-step rebalancing and proportional transaction cost rates $c_i \in [0, c_{\max}]$, $n$-period compound returns $\mathcal{X}_{n,i}$, fee-adjusted returns $\widetilde{\mathcal{X}}_{n,i} = \mathcal{X}_{n,i} - c_i$, and the multiplicative wealth identity $V_K(n) = (1 + K^T \widetilde{\mathcal{X}}_n) V(0)$.
   - Reduction of frequency-dependent expected logarithmic growth $g_n(K) = \frac{1}{n}\mathbb{E}[\log(V_K(n)/V(0))]$ to the concave maximization problem over $\mathcal{K}$, continuity via dominated convergence, and Weierstrass attainment of optimal weights.
2. **Dominance Lemma with Costs (Section 2.3)**:
   - Single-asset dominance criterion $\mathbb{E}[(1 + \widetilde{\mathcal{X}}_{n,i}) / (1 + \widetilde{\mathcal{X}}_{n,j})] \le 1$ ($i \ne j$) implying optimality of $K^* = e_j$ (proved both on the log-admissible simplex and over the full simplex under survival positivity), plus the frictionless i.i.d. $n$-th-power factorization.
3. **Portfolio Survival Conditions (Section 3 & Appendix A)**:
   - Sufficient condition $X_{\min, i} > c_i^{1/n} - 1$ for almost-sure account survival $P(V_K(n) > 0) = 1$, $n = 1$ specialization, and sharp asymptotic buy-and-hold limit $X_{\min, i} \ge 0$ as $n \to \infty$.
   - Necessary survival condition $\sum_{i=1}^m K_i ((1 + \mu_i)^n - c_i) \ge 0$ under i.i.d. returns and positive costs via Markov's inequality.
4. **Taylor Quadratic Approximation, KKT Conditions & Two-Fund Theorem (Sections 3–4)**:
   - Second-order Taylor quadratic approximation $\widehat{g}_n(K) = \frac{1}{n}(K^T \mathbb{E}[\widetilde{\mathcal{X}}_n] - \frac{1}{2} K^T \mathbb{E}[\widetilde{\mathcal{X}}_n \widetilde{\mathcal{X}}_n^T] K)$, Bochner integrability and positive semidefiniteness of the second moment matrix, concavity, and attainment.
   - Necessary and sufficient Karush–Kuhn–Tucker (KKT) optimality conditions characterizing $\widehat{K}^* \in \mathcal{K}$, the Jensen gap bound $0 \le g_n(K^*) - g_n(\widehat{K}^*) \le \frac{1}{n}\log \mathbb{E}[(1 + K^{*T}\widetilde{\mathcal{X}}_n)/(1 + \widehat{K}^{*T}\widetilde{\mathcal{X}}_n)]$, and the Two-Fund Theorem preserving KKT optimality under convex combinations $\alpha K' + (1 - \alpha) K''$.
   - Mean–variance logarithmic growth feasible region and approximate feasible region $\mathcal{H}$, showing KKT points maximize expected approximate log-growth over $\mathcal{H}$ and preserve first-coordinate optimality under convex combinations.
5. **Closed-Form Two-Asset Illustrations, Synthetic Five-Asset Model & Joint Witnesses (Sections 3.1 & 4.1)**:
   - Construction of an infinite-product Bernoulli market space $(\mathbb{N} \to \mathrm{Bool}, \mu^{\otimes \mathbb{N}})$ and closed-form verification of the $n = 1$ and $n = 2$ two-asset exact and approximate log-optimal weights and dominance thresholds, including exact interior optimality $K_2^* = (p - 1/2 - c_2)/(1/4 - c_2^2)$ at $n = 1$ and the $c_2 = 0$ exact Kelly specialization.
   - Joint multi-theorem instantiation of the five-asset portfolio model (riskless bank account, three ETFs with $0.001\%$ transaction cost, and cryptocurrency with $0.1\%$ transaction cost) on a synthetic i.i.d. Bernoulli market, together with unconditional non-degenerate witnesses for the Two-Fund Theorem (with two distinct KKT-optimal weights), necessary survival condition, frictionless i.i.d. dominance reduction, Jensen gap bound, and online sliding-window optimization.
6. **Realized Performance Metrics & Online Sliding-Window Trading (Sections 5–6)**:
   - Realized per-period return, cumulative rate of return, realized logarithmic return, running maximum wealth, maximum percentage drawdown $d^*$, sample mean return, Bessel-corrected return volatility, and per-period / horizon Sharpe ratios.
   - Algorithm 1 online sliding-window optimization over $M \ge 1$ historical $n$-step return blocks, empirical window probability measure, equivalence bridges to exact and quadratic concave programs, non-anticipativity prefix congruence, and online account value recursion.
7. **Counterexamples & Statement Repairs**:
   - Machine-checked counterexamples and sharp amended formulations for four unqualified statements in `arXiv:2301.02754v1`; see `## Formalization Notes`.

### Empirical Backtest Data

In Sections 4–6 (`Example 4.1`, `Example 5.1`, `Example 5.2`, `Example 5.3`, and `Example 6.1`), the source paper reports numerical backtest tables and plots evaluated on external intraday minute-by-minute Bloomberg prices (December 3, 2021) and daily Yahoo Finance prices (November 20, 2021 – November 20, 2022) that are not included in the arXiv source distribution. Those external historical price series are not reproduced; instead, every mathematical definition, optimality characterization, performance metric, and sliding-window recursion underlying those examples is proved in full generality, and the five-asset model is instantiated on a concrete synthetic i.i.d. Bernoulli probability space.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2301.02754v1`) | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella Re-export | `Papers/arxiv_2301_02754.lean` | Re-exports all eight modules |
| Sec. 2: Simplex, Dynamics, Compound & Fee-Adjusted Returns, Concave ELG Program (Problem 2.1, Lemma 2.1) | [Market.lean](Papers/arxiv_2301_02754/Market.lean) | `unitSimplex`, `linearPolicy`, `priceProcess`, `accountValueFromPrices`, `multiPeriodAccountValue`, `compoundReturn`, `feeAdjustedReturn`, `feeAdjustedGrossReturn`, `accountValueFromPrices_eq_mul_feeAdjusted`, `freqELG`, `reducedFreqELG`, `freqELG_eq_reducedFreqELG`, `concaveOn_reducedFreqELG`, `continuousOn_reducedFreqELG`, `exists_isMaxOn_freqELG` |
| Sec. 2.3: Dominance Lemma with Costs & Frictionless Reduction (Lemma 2.2) | [DominanceAndSurvival.lean](Papers/arxiv_2301_02754/DominanceAndSurvival.lean) | `dominance_with_costs_logAdmissible`, `dominance_with_costs`, `dominance_with_costs_of_survival`, `dominance_freqELG_of_survival`, `integral_prod_ratio_eq_pow_integral_ratio`, `dominance_frictionless_iid_iff` |
| Sec. 3 & App. A: Survival Trades under Costs & Necessary Condition (Lemmas 3.1 & A.1) | [DominanceAndSurvival.lean](Papers/arxiv_2301_02754/DominanceAndSurvival.lean) | `survival_trades_under_costs`, `measure_accountValue_pos_eq_one`, `survival_threshold_one`, `nonneg_of_forall_survival_threshold`, `integral_prod_one_add_eq_pow`, `necessary_survival_condition` |
| Sec. 3: Quadratic Taylor Approximation, KKT Optimality & Jensen Gap (Problem 3.1, Lemma 3.2, Remark 3.2) | [ApproxOptimality.lean](Papers/arxiv_2301_02754/ApproxOptimality.lean) | `expectedFeeAdjustedReturn`, `secondMomentFeeAdjustedReturn`, `approxFreqELG`, `posSemidef_secondMomentFeeAdjustedReturn`, `concaveOn_approxFreqELG`, `exists_isMaxOn_approxFreqELG`, `IsApproxLogOptimalKKT`, `isMaxOn_approxFreqELG_iff_kkt`, `reducedFreqELG_sub_le_log_integral_of_isMaxOn` |
| Sec. 3.1 & Sec. 4.1: Two-Asset ($n = 1, 2$) & Synthetic Five-Asset Illustrations (Examples 3.1 & 4.1) | [TwoAssetExamples.lean](Papers/arxiv_2301_02754/TwoAssetExamples.lean) | `bernoulliBoolMeasure`, `iidBernoulliMeasure`, `twoAssetReturn`, `twoAssetApproxOptWeightOne`, `twoAssetExactOptWeightOne`, `twoAssetApproxThresholdOne`, `twoAssetExactThresholdOne`, `isMaxOn_twoAsset_approx_n1_interior`, `isMaxOn_twoAsset_approx_n1_boundary`, `isMaxOn_twoAsset_exact_n1_interior`, `isMaxOn_twoAsset_exact_n1_dominance`, `twoAsset_n1_zero_cost_kelly`, `isMaxOn_twoAsset_exact_n1_zero_cost_kelly_interior`, `isMaxOn_twoAsset_exact_n1_zero_cost_kelly_boundary`, `twoAssetApproxOptWeightTwo`, `twoAssetDominanceThresholdTwo`, `isMaxOn_twoAsset_approx_n2_interior`, `isMaxOn_twoAsset_exact_n2_dominance`, `fiveAsset_portfolio_joint_satisfiability` |
| Sec. 4: Feasible Region, Approximate Frontier & Two-Fund Theorem (Theorem 4.1, Remark 4.1) | [ApproxOptimality.lean](Papers/arxiv_2301_02754/ApproxOptimality.lean), [FrontierAndOnline.lean](Papers/arxiv_2301_02754/FrontierAndOnline.lean) | `convexCombo`, `two_fund_theorem`, `feasiblePoint`, `feasibleRegion`, `approxFeasiblePoint`, `approxFeasibleRegion`, `fst_approxFeasiblePoint_le_of_isApproxLogOptimalKKT`, `approxFeasiblePoint_convexCombo_fst` |
| Sec. 5: Realized Trading Performance Metrics (Example 5.2) | [PerformanceMetrics.lean](Papers/arxiv_2301_02754/PerformanceMetrics.lean) | `realizedPeriodReturn`, `realizedCumulativeReturn`, `one_add_realizedCumulativeReturn_eq_prod`, `realizedLogReturn`, `realizedLogReturn_eq_sum_log`, `runningMaxValue`, `maxPercentageDrawdown`, `sampleMeanReturn`, `sampleReturnVolatility`, `realizedSharpeRatio`, `horizonSharpeRatio` |
| Sec. 6: Online Sliding-Window Optimization (Algorithm 1, Example 6.1) | [FrontierAndOnline.lean](Papers/arxiv_2301_02754/FrontierAndOnline.lean) | `windowBlockReturn`, `windowBlockReturnOneBased`, `empiricalWindowMeasure`, `slidingWindowExactELG`, `slidingWindowApproxELG`, `slidingWindowExactELG_eq_reducedFreqELG`, `slidingWindowApproxELG_eq_approxFreqELG`, `isMaxOn_slidingWindowApproxELG_iff_kkt`, `two_fund_slidingWindow`, `dominance_slidingWindow`, `onlineSlidingWindowWealth` |
| Non-Degenerate Joint Witnesses | [JointWitnesses.lean](Papers/arxiv_2301_02754/JointWitnesses.lean) | `threeAssetDuplicateReturn`, `witness_two_fund_theorem_distinct`, `witness_necessary_survival_condition`, `witness_dominance_frictionless_iid`, `witness_jensen_gap_bound`, `witness_sliding_window_online` |
| Statement Discrepancy Counterexamples (Lemma 2.2, Remark 3.1(i), Example 3.1) | [ErrataCounterexamples.lean](Papers/arxiv_2301_02754/ErrataCounterexamples.lean) | `IsSection2TwoAssetMarket`, `counterexample_dominance_fails_survival`, `counterexample_dominance_without_survival`, `counterexample_dominance_totalized_log`, `counterexample_twoAsset_n1_approx_vs_exact`, `counterexample_remark31_asymptotic_strict`, `counterexample_twoAsset_n2_approx_vs_exact` |
