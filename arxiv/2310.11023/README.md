# Robust Trading in a Generalized Lattice Market (`arXiv:2310.11023v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chung-Han Hsieh and Xin-Yu Wang, *"Robust Trading in a Generalized Lattice Market"* (`arXiv:2310.11023v1`, *Journal of Economic Dynamics and Control*, 2025).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Chung-Han Hsieh and Xin-Yu Wang, *Robust Trading in a Generalized Lattice Market*, `arXiv:2310.11023v1` (compiled source `MS_main_R0_ver02_arXiv_ver.tex`). Each item cites the exact location in `arXiv:2310.11023v1`, provides a compiling Lean 4 counterexample on genuine admissible carriers satisfying every standing assumption of the paper, and gives the sharp amended statement proved in the formalization.

---

### 1. Strict vs. Non-Strict Inequality in Theorem 3.1 and Corollary 3.2(ii)

- **Source location**: `arXiv:2310.11023v1`, Section 3.2, Theorem 3.1 (lines 614–626, proof lines 630–663) and Section 3.5, Corollary 3.2(ii) (lines 945–950, proof lines 1835–1841).
- **Note**:
  - Theorem 3.1 states that for $k > 1$ and every multi-double linear policy $(\alpha, w, v) \in (0, 1) \times (0, 1)^n \times \mathcal{V}$ in the generalized lattice market, the expected cumulative gain-loss satisfies the *strict* inequality
    $$\overline{\mathcal{G}}(k) > \sum_{i=1}^n V_{i,0}\bigl(\alpha(\beta_i(k) - 1) + (1 - \alpha)(\gamma_i(k) - 1)\bigr),$$
    invoking the strict Jensen inequality $\mathbb{E}[e^Z] > e^{\mathbb{E}[Z]}$ for the strictly convex exponential function (line 645).
  - Corollary 3.2(ii) applies Theorem 3.1 to a symmetric lattice market ($r_f = 0$, $u_i = -d_i$, $\alpha = 1/2$) with $\mathbb{E}[H_i(k)] = k/2$ for all $i$, concluding the strict inequality
    $$\overline{\mathcal{G}}(k) > \sum_{i=1}^n V_{i,0}\bigl([1 - w_i^2 d_i^2]^{k/2} - 1\bigr).$$
  - However, Jensen's inequality $\mathbb{E}[e^Z] \ge e^{\mathbb{E}[Z]}$ holds with equality whenever $Z$ is almost surely constant. In the generalized lattice model of Section 2.1 (Equation (2)), conditional upward probabilities are only required to lie in the closed interval $[0, 1]$ (`HasBoundedCondProb`). When conditional probabilities attain the boundary values $0$ or $1$ along the realized trajectory, the upward return count $H_i(k) = \sum_{j=0}^{k-1} \mathbb{1}_{\{X_i(j) = u_i\}}$ is deterministic, so $Z$ is constant and equality holds in both Theorem 3.1 and Corollary 3.2(ii).
  - *(Note on Corollary 3.2(i))*: In the proof of Corollary 3.2(i) (lines 933–938, proof line 1784), setting $\varepsilon_i = |\mathbb{E}[H_i(k)] - k/2|$ places $\varepsilon_i$ in $(0, k/2]$ rather than $(0, k/2)$ at the boundary cases $\mathbb{E}[H_i(k)] \in \{0, k\}$. The statement of Corollary 3.2(i) itself remains valid with strict `>` for all $\mathbb{E}[H_i(k)] \neq k/2$ by taking $\varepsilon_i = |\mathbb{E}[H_i(k)] - k/2| / 2 \in (0, k/2)$ and using strict monotonicity of $\phi(\varepsilon) = z^\varepsilon + z^{-\varepsilon}$ on $[0, \infty)$.
- **Lean counterexample**: `Papers.arxiv_2310_11023.counterexample_thm_worst_expected_gain_loss_strict` and `Papers.arxiv_2310_11023.counterexample_corollary_symmetric_limitations_ii_strict` in [`Papers/arxiv_2310_11023/GainLossRPE.lean`](Papers/arxiv_2310_11023/GainLossRPE.lean). Take $n = 1$, $m = 1$, $u_1 = 1/2$, $d_1 = -1/2$, $\Phi_{1,0} = 1/2$, $\Phi_{1,1} = -1$, $\Gamma_{1,1} = 0$, $x_1(-1) = -1/2$, $V_0 = 1$, $r_f = 0$, $\alpha = 1/2$, $w_1 = 1/2$, $v_1 = 1$, and $k = 2$. Every standing assumption is satisfied ($-1 < d_1 < 0 < u_1 < 1$, conditional upward probabilities on $\{-1/2, 1/2\}$ are $\{1, 0\} \subseteq [0, 1]$), the alternating process $X_1(0) = 1/2$, $X_1(1) = -1/2$ is an admissible generalized lattice process with $\mathbb{E}[H_1(2)] = 1 = k/2$, and both $\overline{\mathcal{G}}(2)$ and the lower bounds in Theorem 3.1 and Corollary 3.2(ii) equal $-1/16$.
- **Formalized statement**:
  - Non-strict inequality $\ge$ holds unconditionally for all admissible lattice configurations, admissible policies, and stages $k \in \mathbb{N}$ (`theorem_worst_expected_gain_loss_le`, `corollary_symmetric_limitations_ii_le`).
  - Strict inequality $>$ holds if and only if at least one asset $i$ with $v_i > 0$ has non-almost-surely-constant upward return count $H_i(k)$ (`theorem_worst_expected_gain_loss_lt_iff`, `corollary_symmetric_limitations_ii_lt_iff`), and in particular whenever all conditional upward probabilities lie strictly in $(0, 1)$ (`HasStrictCondProb`, for all $k \ge 1$: `theorem_worst_expected_gain_loss_lt_of_strictCondProb`, `corollary_symmetric_limitations_ii_lt_of_strictCondProb`) or $\mathbb{E}[H_i(k)] \notin \mathbb{N}$ (`theorem_worst_expected_gain_loss_lt_of_non_nat_expectedUpCount`).
  - Downstream strict positivity results (Corollary 3.1, Theorem 3.2, Corollary 3.2(i), and Theorem 3.3) remain unconditionally true with strict inequality $\overline{\mathcal{G}}(k) > 0$.

---

### 2. Missing $a b < 1$ Condition for Positivity of $\varepsilon^* > 0$ in Lemma 3.6

- **Source location**: `arXiv:2310.11023v1`, Section 3.4, Lemma 3.6 (lines 760–763, proof lines 1763–1775).
- **Note**:
  - Lemma 3.6 defines $\theta : \mathbb{R}_{++} \to \mathbb{R}$ by $\theta(\varepsilon) := a^\varepsilon + b^\varepsilon$ for $a, b > 0$ with $a, b \neq 1$, and states that whenever either $a > 1$ and $b < 1$, or $a < 1$ and $b > 1$, the function attains a unique minimum on $\mathbb{R}_{++} = (0, \infty)$ at some $\varepsilon^* > 0$ satisfying $a^{\varepsilon^*} \log a + b^{\varepsilon^*} \log b = 0$.
  - On $\mathbb{R}$, $\theta$ is strictly convex and attains a unique global minimum at
    $$\varepsilon^* = \frac{\log(-\log b / \log a)}{\log a - \log b}.$$
    However, $\varepsilon^* > 0$ holds if and only if $a b < 1$ (equivalently $\theta'(0) = \log(ab) < 0$). When $a b \ge 1$, the global minimizer satisfies $\varepsilon^* \le 0$, so $\theta$ is strictly increasing on $(0, \infty)$ and has neither a minimizer nor a stationary point in $\mathbb{R}_{++}$.
  - *(Typographical note)*: The second sentence of Lemma 3.6 (line 762) and lines 1773–1774 print $\phi(\varepsilon)$ in place of $\theta(\varepsilon)$.
- **Lean counterexample**: `Papers.arxiv_2310_11023.counterexample_lemma_strict_convexity` in [`Papers/arxiv_2310_11023/ConvexAuxiliary.lean`](Papers/arxiv_2310_11023/ConvexAuxiliary.lean). Taking $a = 4 > 1$ and $b = 1/2 \in (0, 1)$ gives $a b = 2 > 1$ and global minimizer $\varepsilon^* = -1/3 < 0$; for every $\varepsilon > 0$, $\theta'(\varepsilon) = 4^\varepsilon \log 4 + (1/2)^\varepsilon \log(1/2) > 0$, so $\theta$ attains no minimum on $(0, \infty)$.
- **Formalized statement**: When $a, b > 0$ lie on opposite sides of $1$, the unique global minimizer $\varepsilon^*$ of $\theta(\varepsilon) = a^\varepsilon + b^\varepsilon$ on $\mathbb{R}$ satisfies $\varepsilon^* > 0$ if and only if $a b < 1$ (`expSumMinPt_pos_iff`), in which case $\varepsilon^* \in (0, \infty)$ is the unique minimizer on $\mathbb{R}_{++}$ (`isUniqueMinOn_expSum_Ioi_of_mul_lt_one`). In the subsequent application to Theorem 3.2, the parameters satisfy $a_i b_i = (1 - w_i^2 u_i^2)/(1 - w_i^2 d_i^2) < 1$ in part (i) and $\eta_i \zeta_i = (1 - w_i^2 d_i^2)/(1 - w_i^2 u_i^2) < 1$ in part (ii), so $\varepsilon_i^* > 0$ holds there.

## Source & Attribution

- **Title**: *Robust Trading in a Generalized Lattice Market*
- **Author(s)**: Chung-Han Hsieh, Xin-Yu Wang
- **Copyright**: Copyright © 2023 Chung-Han Hsieh, Xin-Yu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.11023 (`arXiv:2310.11023v1`); DOI: https://doi.org/10.1016/j.jedc.2025.105083; Journal of Economic Dynamics and Control, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

- **Axiomatic basis**: All definitions, theorems, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s or custom axioms.
- **Formalized mathematical scope**: This formalization covers all definitions, lemmas, theorems, and corollaries in **Sections 2–4** of `arXiv:2310.11023v1`, including:
  - the $n$-asset, $m$-lag generalized lattice market with serial autocorrelation and cross-asset return correlation, together with infinite-horizon stochastic trajectory existence via Ionescu–Tulcea `trajMeasure`;
  - multi-double linear trading policies $(\alpha, w, v)$, recursive long-short account dynamics, survivability (almost-sure nonnegativity and strict positivity), probabilistic positivity (Cantelli–Paley–Zygmund lower bound), and zero-weight behavior;
  - the worst-case expected gain-loss bound, special-case positive expected profit criteria, positive expected profits under upward or downward drift trends, and limitations and robust positive expectation (RPE) conditions in symmetric lattice markets;
  - geometric-mean movement factor estimators, zero-diagonal sample cross-asset correlation matrices, the convex polyhedral characterization of admissible Markov coefficients, and existence of constrained least-squares minimizers;
  - concrete non-degenerate multi-asset, multi-lag benchmark configurations and policies verifying joint satisfiability of all main theorem hypotheses.
- **Out-of-scope empirical content**: Section 5 (empirical backtesting on historical S&P 30 Yahoo! Finance equity data and Monte Carlo confidence intervals) is not part of the symbolic formalization.
- **Statement discrepancies**: Two boundary-case statement discrepancies in `arXiv:2310.11023v1` (equality in Theorem 3.1 and Corollary 3.2(ii) when conditional probabilities hit $\{0, 1\}$, and the $a b < 1$ condition for $\varepsilon^* > 0$ in Lemma 3.6) are documented with compiling Lean counterexamples and sharp amended statements in `## Formalization Notes`.

---

## Section-to-Module Mapping

Modules in [`Papers/arxiv_2310_11023/`](Papers/arxiv_2310_11023/) (namespace `Papers.arxiv_2310_11023`).

| Source Section & Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1, Eqs. (1)–(2); Fig. 1 | [`LatticeMarket.lean`](Papers/arxiv_2310_11023/LatticeMarket.lean) | `LatticeConfig`, `InMovementBounds`, `IsBinaryHistory`, `condUpProb`, `HasBoundedCondProb`, `HasStrictCondProb`, `IsAdmissibleLatticeConfig`, `pastHistory`, `historySigma`, `pastFiltration`, `IsGeneralizedLatticeProcess`, `fig_binomial_lattice_stage_zero`, `fig_binomial_lattice_stage_one`, `exists_generalizedLatticeProcess`, `nontrivialTwoAssetConfig` |
| Sections 2.2–2.3, Def. 2.1 | [`Policies.lean`](Papers/arxiv_2310_11023/Policies.lean) | `DoubleLinearPolicy`, `IsAdmissiblePolicy`, `IsInteriorPolicy`, `longAccount`, `shortAccount`, `totalAccount`, `cumGainLoss`, `expectedGainLoss`, `HasRPE`, `memLp_cumGainLoss` |
| Section 3.1, Lemmas 3.1–3.2 | [`Policies.lean`](Papers/arxiv_2310_11023/Policies.lean) | `survivability_nonneg_of_binary`, `lemma_survivability_nonneg`, `lemma_survivability_pos`, `totalAccount_pos_ae_of_interior`, `lemma_probabilistic_positivity` |
| Section 3.2, Lemmas 3.3 & 3.5 | [`Policies.lean`](Papers/arxiv_2310_11023/Policies.lean) | `lemma_probabilistic_positivity_gainLoss`, `lemma_zero_weight_gain_loss`, `lemma_zero_weight_gain_loss_rf_zero`, `expectedUpCount`, `lemma_sum_expected_log_long`, `lemma_sum_expected_log_short`, `lemma_sum_expected_log_long_rf` |
| Section 3.2, Thm. 3.1 | [`GainLossRPE.lean`](Papers/arxiv_2310_11023/GainLossRPE.lean) | `betaFactor`, `gammaFactor`, `worstExpectedGainLoss`, `upCount`, `theorem_worst_expected_gain_loss_le`, `theorem_worst_expected_gain_loss_lt_iff`, `theorem_worst_expected_gain_loss_lt_of_strictCondProb`, `counterexample_thm_worst_expected_gain_loss_strict` |
| Section 3.3, Lemma 3.4 | [`LatticeMarket.lean`](Papers/arxiv_2310_11023/LatticeMarket.lean) | `initUpProb`, `upProb`, `upProb_mem_Icc`, `integral_extendedReturn_eq`, `lemma_prob_recursion` |
| Section 3.3, Cor. 3.1 | [`GainLossRPE.lean`](Papers/arxiv_2310_11023/GainLossRPE.lean) | `one_add_pow_add_one_sub_pow_gt_two`, `betaFactor_ge_zero_rf`, `corollary_some_special_cases_i`, `corollary_some_special_cases_ii` |
| Section 3.4, Lemma 3.6 & inverse $\theta^{-1}$ | [`ConvexAuxiliary.lean`](Papers/arxiv_2310_11023/ConvexAuxiliary.lean) | `expSum`, `strictConvexOn_expSum`, `strictConvexOn_expSum_Ioi`, `hasDerivAt_expSum`, `expSumMinPt`, `expSum_foc_unique`, `expSumMinPt_pos_iff`, `isUniqueMinOn_expSum_Ioi_of_mul_lt_one`, `counterexample_lemma_strict_convexity`, `expSumInv`, `expSumMinPt_lt_expSumInv_of_two_le`, `expSumInv_lt_iff` |
| Section 3.4, Thm. 3.2 (Positive Expected Profits) | [`GainLossRPE.lean`](Papers/arxiv_2310_11023/GainLossRPE.lean) | `theorem_positive_expected_profits_threshold_i`, `theorem_positive_expected_profits_i`, `theorem_positive_expected_profits_i_foc`, `theorem_positive_expected_profits_threshold_ii`, `theorem_positive_expected_profits_ii`, `theorem_positive_expected_profits_ii_foc` |
| Section 3.5, Lemma 3.7 & inverse $\phi^{-1}$ | [`ConvexAuxiliary.lean`](Papers/arxiv_2310_11023/ConvexAuxiliary.lean) | `symmExpSum`, `strictMonoOn_symmExpSum_Ioi`, `strictMonoOn_symmExpSum_Ici`, `bddBelow_symmExpSum_Ioi`, `sInf_symmExpSum_Ioi`, `symmExpSumInv`, `symmExpSum_symmExpSumInv`, `symmExpSumInv_pos`, `symmExpSumInv_lt_iff` |
| Section 3.5, Cor. 3.2 & Thm. 3.3 | [`GainLossRPE.lean`](Papers/arxiv_2310_11023/GainLossRPE.lean) | `corollary_symmetric_limitations_i`, `corollary_symmetric_limitations_ii_le`, `corollary_symmetric_limitations_ii_lt_of_strictCondProb`, `counterexample_corollary_symmetric_limitations_ii_strict`, `symmThreshold_mem_Ioo`, `theorem_rpe_symmetric_lattice`, `nontrivialSymmetricConfig`, `exists_nontrivialSymmetric_rpe` |
| Section 4.1–4.3, Lemma 4.1 & Eq. (7) | [`ParameterEstimation.lean`](Papers/arxiv_2310_11023/ParameterEstimation.lean) | `estUpFactor`, `estDownFactor`, `estCorrMatrix`, `abs_estCorrMatrix_le_one`, `responseVar`, `condExp_responseVar_eq`, `rssObjective`, `polyhedronBound`, `lemma_markov_polyhedron_equiv_of_diag_zero`, `lemma_markov_polyhedron_equiv_general`, `markovPolyhedronSlice`, `isCompact_markovPolyhedronSlice`, `convexOn_rssObjective`, `exists_minimizer_constrained_rss` |
