# On Data-Driven Drawdown Control with Restart Mechanism in Trading

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`sorry`-free, under standard Lean axioms) formalization of the mathematical framework, drawdown
modulation theory, restart mechanism, optimal drawdown control problem, performance metrics, and
utility extensions from Chung-Han Hsieh's paper (`arXiv:2303.02613v1`).

## Formalization Notes

The notes below record the compiled-source statement discrepancies identified while formalizing
Chung-Han Hsieh, *On Data-Driven Drawdown Control with Restart Mechanism in Trading*
(`arXiv:2303.02613v1`, compiled LaTeX source
`IFAC_drawdown_restart_submitted_ver.tex`, prior to `\end{document}`),
together with compiling Lean counterexamples and repaired formalized statements.

---

### 1. Non-bankruptcy guard $V(k) \ge 0$ in Remark 2.2

- **Source location:** `arXiv:2303.02613v1`, Section 2.2, Remark 2.2 (`IFAC_drawdown_restart_submitted_ver.tex`, lines 210–212).
- **Statement discrepancy:** Remark 2.2 states that the percentage drawdown satisfies
  $d(k) \in [0, 1]$ for all $k$ with probability one. Since
  $d(k) = (V_{\max}(k) - V(k)) / V_{\max}(k) = 1 - V(k) / V_{\max}(k)$ with $V(0) > 0$,
  the lower bound $d(k) \ge 0$ holds unconditionally, whereas $d(k) \le 1$ is equivalent to
  nonnegative account value $V(k) \ge 0$. Prior to Section 3's drawdown control conditions,
  Section 2.2 places no leverage or solvency constraint on the risky allocation $u(k)$, so an
  unconstrained leveraged position can drive $V(1) < 0$ and hence $d(1) > 1$.
- **Compiling Lean counterexample:**
  `Papers.arxiv_2303_02613.exists_leveraged_accountValue_drawdown_gt_one` in
  `Papers/arxiv_2303_02613/Defs.lean` (with $v_0 = 1$, $X_{\min} = -1/2$, $X_{\max} = 1/2$,
  $r_f \equiv 1/10$, $X \equiv -1/2$, and $u \equiv 4$, giving $V(1) = -13/10 < 0$ and
  $d(1) = 23/10 > 1$).
- **Repaired formalized statements:**
  - `Papers.arxiv_2303_02613.percentageDrawdown_mem_Icc` in `Papers/arxiv_2303_02613/Defs.lean`
    explicitly includes $0 \le V(k)$ alongside $0 < V(0)$.
  - `Papers.arxiv_2303_02613.percentageDrawdown_mem_Icc_of_mem_Icc` proves $d(k) \in [0, 1]$
    whenever returns exceed $-1$ and allocations are unleveraged and long-only ($u(j) \in [0, V(j)]$).
  - `Papers.arxiv_2303_02613.percentageDrawdown_mem_Icc_of_le` proves $d(k) \in [0, 1]$ whenever
    $d(k) \le d_{\max} < 1$.

---

### 2. Boundary $r_f(k) = X_{\max}$ in Lemma 3.1

- **Source location:** `arXiv:2303.02613v1`, Section 3, Lemma 3.1
  (`IFAC_drawdown_restart_submitted_ver.tex`, lines 178 and 224–235).
- **Statement discrepancy:** Section 2.2 specifies $r_f(k) \in [0, X_{\max}]$ almost surely, while
  the lower bound in Lemma 3.1 writes $-(M(k) + r_f(k)) / (X_{\max} - r_f(k)) \cdot V(k) \le u(k)$.
  When $r_f(k) = X_{\max}$, the denominator $X_{\max} - r_f(k)$ vanishes; short positions
  $u(k) < 0$ then contribute $(X(k) - X_{\max}) u(k) \ge 0$ to $V(k+1)$, so no lower bound on
  $u(k)$ is needed at that boundary stage.
- **Repaired formalized statements:**
  - `Papers.arxiv_2303_02613.drawdown_modulation_lemma_mul`
    (`Papers/arxiv_2303_02613/DrawdownModulation.lean`) states the equivalent multiplication-form
    characterization $-(M(k) + r_f(k)) V(k) \le (X_{\max} - r_f(k)) u(k)$ and
    $(|X_{\min}| + r_f(k)) u(k) \le (M(k) + r_f(k)) V(k)$ valid for all real $r_f(k)$, including
    $r_f(k) = X_{\max}$.
  - `Papers.arxiv_2303_02613.drawdown_modulation_lemma` formalizes the exact division-form
    equivalence for $r_f(k) \in [0, X_{\max})$.
  - `Papers.arxiv_2303_02613.drawdown_modulation_lemma_of_rf_eq_Xmax` formalizes the boundary
    equivalence at $r_f(k) = X_{\max}$, where the upper bound
    $u(k) \le \frac{M(k) + X_{\max}}{|X_{\min}| + X_{\max}} V(k)$ alone is necessary and sufficient.

---

### 3. Lower endpoint of the feasible gain set $\Gamma$ for time-varying $r_f(k)$

- **Source location:** `arXiv:2303.02613v1`, Section 3.1, Eq. (1) and feasible gain set $\Gamma$
  (`IFAC_drawdown_restart_submitted_ver.tex`, line 323).
- **Statement discrepancy:** Section 3.1 writes
  $$
  \Gamma := \left[ \frac{-1}{X_{\max} - \max_k r_f(k)}, \, \frac{1}{|X_{\min}| + \max_k r_f(k)} \right].
  $$
  Because $r \mapsto -1 / (X_{\max} - r)$ is strictly decreasing on $[0, X_{\max})$, replacing $r_f(k)$
  by $\max_k r_f(k)$ yields a strictly smaller (more negative) left endpoint than
  $-1 / (X_{\max} - r_f(k))$ whenever $r_f(k) < \max_j r_f(j)$. Taking $\gamma$ at the literal
  endpoint $-1 / (X_{\max} - \max_k r_f(k))$ can therefore violate Lemma 3.1's lower allocation
  bound at earlier stages and exceed $d_{\max}$ (even while $V(1) > 0$). When $r_f$ is constant (as
  in Section 4), $\min_k r_f(k) = \max_k r_f(k)$ and the formula is exact.
- **Compiling Lean counterexample:**
  `Papers.arxiv_2303_02613.exists_counterexample_paper_gamma_lower_endpoint` in
  `Papers/arxiv_2303_02613/ModulationPolicy.lean` (with $v_0 = 1$, $X_{\min} = -1/2$,
  $X_{\max} = 1$, $d_{\max} = 1/4$, $r_f(0) = 1/10$, $r_f(1) = 1/2$, $\gamma = -2 = -1/(X_{\max} - r_f^{\max})$,
  and $X \equiv 1$, yielding $V(1) = 13/20 > 0$ and $d(1) = 7/20 > 1/4 = d_{\max}$).
- **Repaired formalized statements:**
  - `Papers.arxiv_2303_02613.feasibleGainSet` (`Papers/arxiv_2303_02613/ModulationPolicy.lean`)
    uses $[-1 / (X_{\max} - r_f^{\min}), \, 1 / (|X_{\min}| + r_f^{\max})]$ for
    $r_f(k) \in [r_f^{\min}, r_f^{\max}] \subseteq [0, X_{\max})$, and
    `Papers.arxiv_2303_02613.feasibleGainSetAt` provides the stage-wise interval $\Gamma_k$ from
    Remark 3.1(iii).
  - `Papers.arxiv_2303_02613.maxPercentageDrawdown_modulationValue_le`,
    `Papers.arxiv_2303_02613.maxPercentageDrawdown_modulationValue_le_of_timeVarying`, and
    `Papers.arxiv_2303_02613.maxPercentageDrawdown_modulationValue_le_const_rf` establish Corollary 3.1
    ($d^* \le d_{\max}$) under both uniform and constant-$r_f$ hypotheses.

---

### 4. Account-value factor $V(k_0)$ in the post-restart allocation bound of Remark 3.3(ii)

- **Source location:** `arXiv:2303.02613v1`, Section 3.3, Remark 3.3(ii)
  (`IFAC_drawdown_restart_submitted_ver.tex`, line 404).
- **Statement discrepancy:** Remark 3.3(ii) writes that after a restart at stage $k_0$, the
  control policy satisfies $|u(k_0)| \le |\gamma^*| \alpha d_{\max}$ since $M(k) \le d_{\max}$.
  Since $u(k_0) = K(k_0) V(k_0)$ with $K(k_0) = \gamma^* \alpha e^{-k_0 / N} M(k_0)$ and
  $e^{-k_0 / N} \le 1$, the unscaled bound $|\gamma^*| \alpha d_{\max}$ bounds the dimensionless
  feedback coefficient $|K(k_0)|$, whereas the dollar allocation $|u(k_0)|$ scales linearly with
  $V(k_0)$. Even when initial wealth is normalized to $V(0) = 1$, prior gains can leave
  $V(k_0) > e^{k_0 / N}$ at a restart stage so that $|u(k_0)| > |\gamma^*| \alpha d_{\max}$.
- **Compiling Lean counterexample:**
  `Papers.arxiv_2303_02613.exists_counterexample_restart_policy_unscaled_bound` in
  `Papers/arxiv_2303_02613/RestartProtection.lean` (with $N = 3$, $v_0 = 1$, $X_{\min} = -1/2$,
  $X_{\max} = 4$, $r = 0$, $d_{\max} = 1/2$, $\varepsilon = 1/10$, $\alpha = 1$, $\gamma^* = 2$,
  $X(0) = 4$, $X(1) = -1/2$, triggering a restart at $k_0 = 2$ with $V(2) = 5/2$ and
  $|u(2)| = \frac{5}{2} e^{-2/3} > 1 = |\gamma^*| \alpha d_{\max}$ while global drawdown
  stays at $1/2 \le d_{\max}$).
- **Repaired formalized statements:**
  - `Papers.arxiv_2303_02613.abs_restartGainCoeff_le_of_isRestartStage` proves
    $|K(k_0)| \le |\gamma^*| \alpha d_{\max}$.
  - `Papers.arxiv_2303_02613.abs_restartPolicy_le_of_isRestartStage` proves
    $|u(k_0)| \le |\gamma^*| \alpha e^{-k_0 / N} d_{\max} V(k_0) \le |\gamma^*| \alpha d_{\max} V(k_0)$.

---

### 5. Typographical extra factor $V(k)$ in Section 4.2's formula for $K^*(k)$

- **Source location:** `arXiv:2303.02613v1`, Section 4.2 (`IFAC_drawdown_restart_submitted_ver.tex`, line 506).
- **Statement discrepancy:** Section 4.2 writes "$u^*(k) = K^*(k) V(k)$ with
  $K^*(k) = \frac{\gamma^*}{2} M(k) V(k)$", duplicating the factor $V(k)$ inside $K^*(k)$ relative
  to Section 3.1's $K(k) = \gamma M(k)$ (and Section 4's introduction on line 417 noting that
  $|u(k)| \le V(k)$ corresponds to $|K^*(k)| \le 1$, as well as line 439's
  $u^*(k) = \gamma^* M(k) V(k)$).
- **Formalization handling:** The formalization follows the intended dimensionless gain
  definition $K(k) = \gamma M(k)$ and fractional scaling $\alpha \gamma^*$ from Section 3.1–3.2
  (`Papers.arxiv_2303_02613.modulationPolicy` in `ModulationPolicy.lean`,
  `Papers.arxiv_2303_02613.restartGainCoeff` in `RestartModulation.lean`,
  `Papers.arxiv_2303_02613.abs_mul_le_self_iff_abs_le_one` in `RestartProtection.lean`, and
  `Papers.arxiv_2303_02613.fractionalGain_mem_feasibleGainSet` in `OptimalControl.lean`).

---

### 6. Parameter and domain restrictions for HARA utility in Section 5

- **Source location:** `arXiv:2303.02613v1`, Section 5 (`IFAC_drawdown_restart_submitted_ver.tex`, lines 583–587).
- **Statement discrepancy:** Section 5 introduces HARA utility as a strictly increasing and
  concave utility $U : \mathbb{R} \to \mathbb{R}$ given by
  $$
  U(x) = \frac{1 - \theta}{\theta} \left( \frac{ax}{1 - \theta} + b \right)^\theta
  $$
  for $a, b > 0$ and $\theta < 1$. At $\theta = 0$, the leading factor $(1 - \theta)/\theta$
  divides by zero (corresponding in the limit to logarithmic utility). For $\theta < 1$ with
  $\theta \neq 0$, the affine base $(ax)/(1-\theta) + b$ vanishes at $x = -b(1 - \theta)/a < 0$
  and becomes negative for $x < -b(1 - \theta)/a$, where fractional powers $\theta$ cease to be
  monotone/concave on all of $\mathbb{R}$ (for instance, at $\theta = -1$, $a = 1$, $b = 1$,
  $U(-3) = 4 > -2 = U(0)$).
- **Compiling Lean counterexamples:**
  - `Papers.arxiv_2303_02613.haraUtility_theta_zero` in `Papers/arxiv_2303_02613/HaraUtility.lean`
    records that the literal formula with $\theta = 0$ degenerates to $0$ under Lean division.
  - `Papers.arxiv_2303_02613.exists_haraUtility_not_monotone_on_univ` in
    `Papers/arxiv_2303_02613/HaraUtility.lean` establishes that at $a = 1, b = 1, \theta = -1$,
    $-3 < 0$ yet $U(0) < U(-3)$ and $U$ is not concave on $\mathbb{R}$.
- **Repaired formalized statements:**
  - `Papers.arxiv_2303_02613.haraDomain a b θ = Set.Ioi (-b * (1 - θ) / a)` restricts $U$ to the
    open half-line where $\frac{ax}{1 - \theta} + b > 0$ (which contains $[0, \infty)$ by
    `Papers.arxiv_2303_02613.Ici_zero_subset_haraDomain`, and hence contains every positive
    terminal wealth $V(N) > 0$).
  - `Papers.arxiv_2303_02613.strictMonoOn_haraUtility`,
    `Papers.arxiv_2303_02613.strictConcaveOn_haraUtility`, and
    `Papers.arxiv_2303_02613.concaveOn_haraUtility` prove strict monotonicity and strict concavity
    on `haraDomain a b θ` for all $a > 0$, $\theta < 1$, and $\theta \neq 0$.
  - `Papers.arxiv_2303_02613.exists_maximizer_expectedHaraUtility` proves existence of an optimal
    gain $\gamma^* \in \Gamma$ maximizing $\mathbb{E}[U(V_\gamma(N))]$ under $a, b > 0$,
    $\theta < 1$, and $\theta \neq 0$.

## Source & Attribution

- **Title:** On Data-Driven Drawdown Control with Restart Mechanism in Trading
- **Author:** Chung-Han Hsieh
- **Copyright:** Copyright © 2023 Chung-Han Hsieh (retained by the author under the CC BY 4.0 license)
- **Source:** [`arXiv:2303.02613v1`](https://arxiv.org/abs/2303.02613) (submitted 2023-03-05),
  published in *IFAC-PapersOnline* (Proceedings of the IFAC World Congress 2023),
  DOI [`10.1016/j.ifacol.2023.10.219`](https://doi.org/10.1016/j.ifacol.2023.10.219);
  compiled source: `IFAC_drawdown_restart_submitted_ver.tex`
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties:** Provided without warranties of any kind (see Section 5 of the
  [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** The Lean 4 modules under `Papers/arxiv_2303_02613/` and
  the companion documentation (`README.md`) are an AI-generated formalization adapted from the
  source preprint, translating and formalizing its definitions, statements, and proofs in Lean 4
  with explicit domain guards where required.
- **Non-Endorsement:** No endorsement by, or affiliation with, the original author or copyright
  holder is implied.

## Scope

Every formalizable mathematical definition, lemma, theorem, corollary, remark, and boundary case in
the compiled LaTeX source (`arXiv:2303.02613v1`, prior to `\end{document}`) is formalized and
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
`Mathlib`, `TauCeti`, and `PaperLib.Statistics.Nonparametric.HigherMoments`.

- **Included theory & comparative witnesses:** discrete-time two-asset wealth recursion with a
  self-financing bridge (`TauCeti.Finance.IsSelfFinancing`), pathwise and almost-sure Drawdown
  Modulation Lemma (including the division-free multiplication form and the boundary case
  $r_f(k) = X_{\max}$), time-varying and constant-rate drawdown protection corollaries, optimal
  expected total return and expected utility maximizer existence over compact feasible gain sets,
  a concrete two-state non-convexity counterexample, the restart feedback state machine with
  epoch-wise drawdown protection, post-restart gain/allocation bounds, global restart-count
  drawdown bounds, cash-financing conditions, wealth-reducing proportional consumption-investment
  dynamics and HARA utility calculus on its natural positivity domain, Sharpe ratio / cumulative
  return metrics, drift-adjusted proportional transaction-cost recursion, and stylized crash-recovery
  trajectories illustrating stop-loss avoidance and transaction-cost outperformance.
- **Omitted empirical artifacts:** Section 4's external historical price series (Vanguard Total
  World Stock Index Fund ETF `VT` and `BTC-USD` over 2019–2022) and the Monte-Carlo numerical
  simulation values in Tables 1–2 are not embedded as datasets; instead, the underlying metrics,
  cash-financing constraint, transaction-cost recursion, and qualitative comparative claims are
  verified on constructive trajectories.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2303_02613`:

| Compiled Source Section (`arXiv:2303.02613v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries), Definition 2.1, Remark 2.2 | `Papers/arxiv_2303_02613/Defs.lean` | `periodReturn`, `priceOfReturns`, `bondPrice`, `accountValue`, `isSelfFinancing_accountValue`, `runningMax`, `percentageDrawdown`, `maxPercentageDrawdown`, `drawdownModulator`, `IsCausalPolicy`, `accountValue_pos_of_mem_Icc`, `exists_leveraged_accountValue_drawdown_gt_one` |
| Section 3, Lemma 3.1 (Drawdown Modulation) | `Papers/arxiv_2303_02613/DrawdownModulation.lean` | `drawdownControlLowerBound`, `drawdownControlUpperBound`, `drawdown_modulation_lemma_mul`, `drawdown_modulation_lemma`, `drawdown_modulation_lemma_of_rf_eq_Xmax`, `drawdown_modulation_lemma_fin`, `ae_percentageDrawdown_le_of_ae_bounds` |
| Section 3.1 (Drawdown Modulation Policy), Eq. (1), Corollary 3.1, Remark 3.1 | `Papers/arxiv_2303_02613/ModulationPolicy.lean` | `modulationState`, `modulationValue`, `modulationPolicy`, `feasibleGainSetAt`, `feasibleGainSet`, `maxPercentageDrawdown_modulationValue_le`, `maxPercentageDrawdown_modulationValue_le_const_rf`, `ae_maxPercentageDrawdown_modulationValue_le`, `accountValue_buyAndHold`, `exists_counterexample_paper_gamma_lower_endpoint`, `exists_nontrivial_drawdown_modulation_witness` |
| Section 3.3 (Modulation with Restart), Inequality (3), Eq. (4), Remark 3.3(i) | `Papers/arxiv_2303_02613/RestartModulation.lean` | `forgettingFactor`, `restartState`, `restartValue`, `restartLocalMax`, `restartActiveGain`, `restartLocalDrawdown`, `restartGainCoeff`, `restartPolicy`, `IsRestartStage`, `restartValue_eq_modulationValue_of_no_restart` |
| Section 3.3 (Remark 3.3(ii)), Section 4 (cash-financing) | `Papers/arxiv_2303_02613/RestartProtection.lean` | `restartValue_pos_and_local_protection`, `abs_restartGainCoeff_le_of_isRestartStage`, `abs_restartPolicy_le_of_isRestartStage`, `exists_counterexample_restart_policy_unscaled_bound`, `restartCount`, `percentageDrawdown_restartValue_le_of_restartCount`, `abs_modulationPolicy_le_of_abs_le_inv_dmax`, `abs_restartPolicy_le_of_abs_le_inv_dmax`, `exists_restart_strictly_outperforms_without_restart`, `exists_restart_global_drawdown_gt_dmax` |
| Section 3.2 (Optimal Drawdown Control Problem), Problem (2), Remark 3.2 | `Papers/arxiv_2303_02613/OptimalControl.lean` | `totalReturn`, `expectedTotalReturn`, `cashFinancedGainSet`, `exists_maximizer_expectedTotalReturn`, `exists_maximizer_expectedTotalReturn_cashFinanced`, `fractionalGain_mem_feasibleGainSet`, `maxPercentageDrawdown_modulationValue_le_fractional`, `exists_expectedTotalReturn_not_concaveOn_and_not_convexOn` |
| Section 5 (Concluding Remarks — consumption-investment and HARA utility) | `Papers/arxiv_2303_02613/HaraUtility.lean` | `consumptionInvestmentObjective`, `accountValueWithConsumption`, `consumptionModulationValue`, `expectedConsumptionInvestment`, `exists_maximizer_expectedConsumptionInvestment`, `expectedUtility`, `exists_maximizer_expectedUtility`, `haraUtility`, `haraUtility_theta_zero`, `haraDomain`, `haraUtility_absRiskAversion`, `strictMonoOn_haraUtility`, `strictConcaveOn_haraUtility`, `exists_maximizer_expectedHaraUtility`, `exists_haraUtility_not_monotone_on_univ` |
| Section 4 (Illustrative Examples, Tables 1–2, Section 4.2.1) | `Papers/arxiv_2303_02613/PerformanceMetrics.lean` | `cumulativeReturn`, `neg_dmax_le_cumulativeReturn`, `portfolioPeriodReturns`, `sharpeRatio`, `nPeriodSharpeRatio`, `accountValueWithCost`, `accountValueWithCost_zero_cost`, `accountValueWithCost_le_accountValue`, `accountValueWithCost_buyAndHold_succ`, `exists_nontrivial_restart_higher_return_and_sharpe`, `exists_restart_outperforms_with_transaction_costs` |

See `## Formalization Notes` for compiled-source formalization notes and verified
counterexamples for boundary and domain conditions.
