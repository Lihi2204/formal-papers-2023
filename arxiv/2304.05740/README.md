# Possibility-Theoretic Statistical Inference Offers Performance and Probativeness Assurances

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Possibility-theoretic statistical inference offers performance and probativeness assurances* by Leonardo Cella and Ryan Martin (`arXiv:2304.05740`, compiled source `extended3.tex`).

## Source & Attribution

- **Title**: *Possibility-theoretic statistical inference offers performance and probativeness assurances*
- **Author(s)**: Leonardo Cella, Ryan Martin
- **Copyright**: Copyright © 2023 Leonardo Cella, Ryan Martin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.05740 (`arXiv:2304.05740v2`); DOI: https://doi.org/10.1016/j.ijar.2023.109060; *International Journal of Approximate Reasoning*, volume 163, pages 109060, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All mathematical definitions, theorems, corollaries, structural comparisons, model illustrations, and appendix constructions in `extended3.tex` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Background)**: False confidence of precise posterior probability assignments (including the atomless-at-$\theta$ assumption, metric-ball generalization, and Dirac counterexample), relative likelihood $R(y, \theta) = L_y(\theta)/L_y(\hat{\theta}_y)$, likelihood-driven possibility contour $\pi_y(\theta)$, conjugate necessity–possibility pair $(\underline{\Pi}_y, \overline{\Pi}_y)$, ordering and zero–one consonance constraints, Zadeh extension principle for feature marginalization, and strong validity of the likelihood-driven IM (**Theorem 1**).
- **Section 3 (Two P's in a possibility-theoretic pod)**: Frequentist Type I error control and $(1 - \alpha)$ confidence sets (**Corollary 1**), inheritance of performance guarantees under feature marginalization, comparison with scalar confidence distributions (including the bounded-interval counterexample), dual hypothesis-wise necessity bounds, simultaneous uniform validity across all true and false assertions (**Corollary 2**), and reliability under arbitrary data-dependent probing rules.
- **Section 4 (Comparison with Mayo's severity) & Appendix A (Hypothesis testing details)**: Left- and right-sided p-value functions, Mayo's severity measure in Case 1 (probing subsets of the alternative) and Case 2 (probing supersets of the null), test-based IM contours (`testContour` using the $[0, 1]$-lattice infimum), equivalence with likelihood-driven IMs for singleton likelihood-ratio tests, simplification to $\mathrm{pval}_y^{\le}(\theta)$ in location-shift models, Case 1 exact agreement between IM necessity and Mayo severity, Case 2 strict dominance of severity over IM necessity, uniform probing constraints on non-rejected supersets, and a calibrated counterexample to the literal Section 4.3 uniqueness prose.
- **Section 5 (Illustrations)**: Closed-form models, possibility contours, strong validity, and concrete sample instances for the normal mean model (test-based IM bridged to `pvalLeft`/`testContour` using `ProbabilityTheory.stdNormalQuantile`, numerical checks at $\bar{y} = 152, 151$, Case 2 symmetry coincidence and `mayoSeverityLe` / `im_vs_severity_case2_strict` instantiation, holistic likelihood-based IM bridged to `likelihoodContour`, and the hybrid probing uniqueness counterexample), binomial proportion ($n = 20, y = 8, \theta_0 = 0.2$: exact contour $\pi_8(0.2) < 0.05$, $\overline{\Pi}_8([0, 0.2]) < 0.05$, and necessity refutation $\underline{\Pi}_8(\{\Theta > \theta\}) = 0$ for $\theta \ge 0.4$), bivariate normal correlation (`bivariateStdNormal` i.i.d. model over the full closed interval $\rho \in [-1, 1]$, Cauchy–Schwarz, MLE existence and strong validity for all $n \in \mathbb{N}$, and a synthetic $n = 15$ witness), and $2 \times 2$ contingency tables (row-binomial likelihood, Zadeh marginalization for risk difference $\Theta_0 - \Theta_1$ and `Option`-guarded relative risk $\Theta_0 / \Theta_1$, Table 1 estimates, and midpoint contour lower bounds $> 0.05$). Numerical Monte Carlo and root-finding curve plots in Figures 1–5 are represented through their exact analytical definitions, calibration theorems, and concrete sample inequalities.
- **Formalization & Discrepancy Notes**: Formal counterexamples, sharp repairs, boundary conventions, and exact numerical bounds for Section 2.1, Section 4.3, Section 5.2 vs. Fig. 3(b), Section 5.3, Section 5.4 vs. Fig. 5, and Appendix A.1; see [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2304_05740/LikelihoodIM.lean`](Papers/arxiv_2304_05740/LikelihoodIM.lean): Section 2 — false confidence (`false_confidence_singleton_compl`, `false_confidence_closedBall_compl`, `false_confidence_counterexample_dirac`), relative likelihood, likelihood-driven contour, necessity–possibility pair, Zadeh marginalization, and **Theorem 1**.
- [`Papers/arxiv_2304_05740/PerformanceAndProbativeness.lean`](Papers/arxiv_2304_05740/PerformanceAndProbativeness.lean): Section 3 — **Corollary 1**, marginal performance inheritance, confidence distribution comparison, **Corollary 2**, and data-dependent probing validity.
- [`Papers/arxiv_2304_05740/MayoSeverityComparison.lean`](Papers/arxiv_2304_05740/MayoSeverityComparison.lean): Section 4 and Appendix A — Mayo's severity measure, $[0, 1]$-lattice test-based IMs, Case 1 agreement, Case 2 dominance, and uniform probing constraints.
- [`Papers/arxiv_2304_05740/NormalMeanExample.lean`](Papers/arxiv_2304_05740/NormalMeanExample.lean): Section 5.1, Section 4.3, and Appendix A.1 — normal mean test-based IM (Case 1 and Case 2 severity bridges) and holistic likelihood-based IM, numerical tail checks, the Section 4.3 probing uniqueness counterexample (`probing_uniqueness_counterexample`), and the Appendix A.1 nestedness counterexample and repairs using `ProbabilityTheory.stdNormalQuantile`.
- [`Papers/arxiv_2304_05740/BinomialAndContingency.lean`](Papers/arxiv_2304_05740/BinomialAndContingency.lean): Section 5.2 and Section 5.4 — binomial proportion IM (`(20, 8)` null upper possibility `< 0.05` and right-tail necessity refutation) and $2 \times 2$ contingency table IM with risk difference and `Option`-guarded relative risk marginalization (Table 1 estimates and midpoint bounds).
- [`Papers/arxiv_2304_05740/BivariateCorrelation.lean`](Papers/arxiv_2304_05740/BivariateCorrelation.lean): Section 5.3 — i.i.d. `bivariateStdNormal` correlation IM over $\rho \in [-1, 1]$, MLE existence, almost-sure strong validity for all $n \in \mathbb{N}$, and a synthetic $n = 15$ witness (`efronSampleWitness`).
- [Formalization Notes](#formalization-notes): Formal statement discrepancy log, boundary conventions, counterexamples, and repairs.

## Source Correspondence

| Source Reference (`extended3.tex`) | Lean Declaration (`Papers.arxiv_2304_05740.*`) | Module |
| :--- | :--- | :--- |
| Section 2.1, line 226 (False confidence) | `false_confidence_singleton_compl`, `false_confidence_singleton_compl_hasFalseConfidence`, `false_confidence_closedBall_compl`, `false_confidence_counterexample_dirac` | `LikelihoodIM.lean` |
| Section 2.2, line 262 & Eq. (1) | `IsMLE`, `relativeLikelihood`, `likelihoodContour`, `isPossibilityContour_likelihoodContour` | `LikelihoodIM.lean` |
| Section 2.2, Eqs. (2)–(4) | `imUpperPossibility`, `imLowerPossibility`, `imLowerPossibility_le_imUpperPossibility`, `imLowerPossibility_eq_zero_of_imUpperPossibility_lt_one`, `imUpperPossibility_eq_one_of_imLowerPossibility_pos` | `LikelihoodIM.lean` |
| Section 2.2, Eq. (5) | `marginalLikelihoodContour`, `marginalUpperPossibility`, `marginalLowerPossibility`, `marginalPossibility_eq_preimage` | `LikelihoodIM.lean` |
| **Theorem 1** (Eq. (6), lines 312–319) | `isStronglyCalibratedContour_likelihoodContour`, `im_strong_validity` | `LikelihoodIM.lean` |
| **Corollary 1(a)** (Eq. (7), lines 343–362) | `measureReal_imUpperPossibility_le_contour`, `cor1_typeI_error`, `cor1_typeI_error_subtype` | `PerformanceAndProbativeness.lean` |
| **Corollary 1(b)** (line 349) | `imConfidenceSet`, `cor1_confidence_set`, `cor1_likelihoodIM` | `PerformanceAndProbativeness.lean` |
| Section 3.1, lines 366–370 (Feature inheritance & CDs) | `cor1_marginal_performance`, `confidence_distribution_halfLine_control`, `confidence_distribution_rightHalfLine_control`, `confidence_distribution_interval_counterexample` | `PerformanceAndProbativeness.lean` |
| Section 3.2, Eq. (8) (Dual necessity bound) | `hypothesis_wise_necessity_bound`, `imDontKnow_eq_one_iff` | `PerformanceAndProbativeness.lean` |
| **Corollary 2** (Eq. (9), lines 413–428) | `cor2_uniform_event_eq`, `cor2_uniform_validity_upper`, `cor2_uniform_validity_lower`, `cor2_probing_family`, `cor2_data_dependent_probing`, `cor2_likelihoodIM` | `PerformanceAndProbativeness.lean` |
| Section 4.1–4.2, Eqs. (10)–(11) | `pvalLeft`, `pvalRight`, `isStronglyCalibratedContour_pvalLeft`, `mayoSeverityGt`, `mayoSeverityGt_eq_one_sub_pvalLeft`, `mayoSeverityGt_anti`, `mayoSeverityLe`, `mayoSeverityLe_eq_one_sub_pvalRight`, `mayoSeverityLe_mono` | `MayoSeverityComparison.lean` |
| Section 4.3 (lines 562–586) | `im_vs_severity_case1`, `im_vs_severity_case2`, `im_vs_severity_case2_strict`, `uniform_probing_forbids_superset_support`, `uniform_probing_forbids_superset_support_on_nonrejected`, `testIM_uniform_probing_and_zero_superset_support` | `MayoSeverityComparison.lean` |
| Section 4.3, lines 580–586 (Uniqueness counterexample) | `hybridNormalContour`, `isPossibilityContour_hybridNormalContour`, `isStronglyCalibratedContour_hybridNormalContour`, `imUpperPossibility_hybridNormalContour_Iic`, `probing_uniqueness_counterexample` | `NormalMeanExample.lean` |
| Appendix A.1–A.3, Eqs. (12)–(14) | `testContour`, `testContour_eq_one_of_forall_not`, `testContour_measureReal_lt_le_of_size`, `isStronglyCalibratedContour_testContour_of_size`, `isPossibilityContour_testContour_of_unrejected`, `isPossibilityContour_testContour_of_unrejected_lt_one`, `testContour_eq_likelihoodContour`, `testContour_likelihoodRatio_eq_likelihoodContour`, `testContour_eq_pvalLeft`, `location_shift_testContour_eq_pvalLeft` | `MayoSeverityComparison.lean` |
| Section 5.1 (Normal mean) | `normalMeanModel`, `normalMeanStat`, `normalTestContour`, `pvalLeft_normalMeanModel`, `pvalRight_normalMeanModel`, `testContour_normalMean_eq_normalTestContour`, `im_vs_severity_case1_normalMean`, `mayoSeverityLe_normalMeanModel`, `mayoSeverityLe_normalMeanModel_eq_imUpperPossibility`, `im_vs_severity_case2_strict_normalMean`, `im_vs_severity_case2_strict_151`, `normalTestContour_152_lt_005`, `normalTestContour_151_gt_005`, `normalTestContour_case2_symmetry`, `normalLikContour`, `likelihoodContour_normalMean_eq_normalLikContour`, `imUpperPossibility_normalLikContour_Iic`, `imLowerPossibility_normalLikContour_Ioi`, `imLowerPossibility_normalLikContour_Iic_case2_pos` | `NormalMeanExample.lean` |
| Section 5.2 (Binomial proportion) | `binomModel`, `binomLikelihood`, `binomMLE`, `binomRelLikelihood`, `binomSampleLikelihood_ae_eq`, `binomContour`, `isPossibilityContour_binomContour`, `binomContour_strong_validity`, `isMLE_binom_20_8`, `binomContour_20_8_one_fifth_eq`, `binomContour_20_8_one_fifth_lt_005`, `binomContour_20_8_le_on_Iic_one_fifth`, `imUpperPossibility_binomContour_20_8_Iic_one_fifth_lt_005`, `binomContour_20_8_mle_eq_one`, `imLowerPossibility_binomContour_20_8_Ioi_eq_zero`, `imLowerPossibility_binomContour_20_8_Ioi_two_fifths`, `imLowerPossibility_binomContour_20_8_Ioi_half` | `BinomialAndContingency.lean` |
| Section 5.3 (Bivariate normal correlation) | `bivNormModel`, `bivNormS11`, `bivNormS22`, `bivNormS12`, `bivNormS12_sq_le`, `bivNormLikelihood`, `prod_bivariateStdGaussianPDF_eq`, `exists_isMLE_bivNorm_of_pos`, `exists_isMLE_bivNorm`, `bivNormMLE`, `isMLE_bivNormMLE`, `bivNormModel_ae_quadSum_pos`, `bivNormModel_ae_strict_cs`, `bivNormRelLikelihood`, `bivNormContour`, `isStronglyCalibratedContour_bivNormContour`, `bivNormContour_strong_validity`, `efronSampleWitness_isMLE`, `efronSampleWitness_mle_mem_Ioo` | `BivariateCorrelation.lean` |
| Section 5.4 (Contingency tables, Table 1) | `contingencyModel`, `contingencyLikelihood`, `contingencyMLE`, `contingencySampleLikelihood_ae_eq`, `contingencyContour`, `riskDiff`, `relRisk`, `riskDiffMarginalContour_strong_calibration`, `relRiskMarginalContour_strong_calibration`, `relRiskMarginalContour_gt_strong_calibration`, `clinicalTableMLE_eq`, `clinicalTable_riskDiff`, `clinicalTable_relRisk`, `clinicalTable_relRisk_gt`, `clinicalTable_contour_eq_midpoint_gt_005`, `clinicalTable_riskDiff_null_gt_005`, `clinicalTable_relRisk_one_in_95CI` | `BinomialAndContingency.lean` |
| Appendix A.1, lines 937–939 (Nestedness formula) | `normalZTest`, `appendixCandidateCurve`, `normalZTest_iff_tailProb`, `appendix_normal_nestedness_counterexample`, `appendix_normal_nestedness_repair`, `appendix_normal_nestedness_repair_shift` | `NormalMeanExample.lean` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module 'Papers.arxiv_2304_05740'`
- `lake exe module-system 'Papers.arxiv_2304_05740'`

## Formalization Notes

Compiled source: `extended3.tex` (*Possibility-theoretic statistical inference offers performance and probativeness assurances*, Leonardo Cella and Ryan Martin, `arXiv:2304.05740`, DOI `10.1016/j.ijar.2023.109060`).

### 1. Normal-Model Nestedness Curve Sign/Multiplier Condition (Appendix A.1, lines 937–939)

- **Compiled statement (`extended3.tex`, lines 937–939)**:
  For a sample of size $n$ from $\mathsf{N}(\Theta, \sigma^2)$ and one-sided null hypotheses $H_\theta = (-\infty, \theta]$ tested by rejecting when $\bar{y} - \theta > z_{1-\alpha}\sigma n^{-1/2}$, the text asserts that the half-line hypothesis $H_\theta = (-\infty, \theta]$ with
  $$\theta = \theta_y(\alpha) = \bar{y} - c \, z_{1-\alpha} \, \sigma \, n^{-1/2}, \qquad \text{any } c \in (0, 1],$$
  is not rejected for any $\alpha \in [0, 1]$ (and in particular for all $\alpha$ sufficiently close to $1$).

- **Mathematical discrepancy**:
  For $\alpha \in (1/2, 1)$ (in particular, as $\alpha \to 1$), one has $1 - \alpha \in (0, 1/2)$ and therefore the standard normal quantile $z_{1-\alpha} = \Phi^{-1}(1 - \alpha)$ (`ProbabilityTheory.stdNormalQuantile (1 - α)`) is strictly negative ($z_{1-\alpha} < 0$). Multiplying a strictly negative quantity $z_{1-\alpha}$ by $c \in (0, 1)$ increases it strictly: $c \, z_{1-\alpha} > z_{1-\alpha}$. Consequently, for every $c \in (0, 1)$ and every $\alpha \in (1/2, 1)$,
  $$\bar{y} - \theta_y(\alpha) = c \, z_{1-\alpha} \, \sigma \, n^{-1/2} > z_{1-\alpha} \, \sigma \, n^{-1/2},$$
  so the one-sided z-test rejects $H_{\theta_y(\alpha)}$ ($\delta_\alpha^{\theta_y(\alpha)}(y) = 1$). In addition, at the endpoint $\alpha = 1$, $z_{1-\alpha} = z_0 = -\infty$ is not finite in $\mathbb{R}$.

- **Counterexample and sharp repairs in Lean (`Papers/arxiv_2304_05740/NormalMeanExample.lean`)**:
  - **Canonical standard normal quantile (`ProbabilityTheory.stdNormalQuantile`)**: imported from `PaperLib.Probability.Cdf.QuantileConvergence` (`MeasureTheory.Measure.quantile (gaussianReal 0 1)`), with `normalZTest_iff_tailProb` proving equivalence between `normalZTest ybar σ n α θ` and the upper-tail probability `(gaussianReal θ (σ ^ 2 / n).toNNReal).real (Ioi ybar) < α` for $\sigma > 0$, $n > 0$, and $\alpha \in (0, 1)$.
  - **Counterexample (`Papers.arxiv_2304_05740.appendix_normal_nestedness_counterexample`)**: instantiates $c = 1/2 \in (0, 1]$ and $\alpha = 3/4 \in (1/2, 1)$ for arbitrary $\bar{y} \in \mathbb{R}$, $\sigma > 0$, and $n > 0$, proving `normalZTest ybar σ n (3 / 4) (appendixCandidateCurve ybar σ n (1 / 2) (3 / 4))` via `stdNormalQuantile_neg_of_lt_half`.
  - **Sharp repairs (`Papers.arxiv_2304_05740.appendix_normal_nestedness_repair` and `appendix_normal_nestedness_repair_shift`)**: proves for all $\sigma > 0$, $n > 0$, and $\alpha \in (0, 1) \setminus \{1/2\}$ that `¬ normalZTest ybar σ n α (appendixCandidateCurve ybar σ n c α)` holds if and only if $(\alpha < 1/2 \to c \le 1) \land (1/2 < \alpha \to 1 \le c)$ (forcing $c = 1$ across both regimes), and that the shifted curve $\theta_y(\alpha) = \bar{y} - z_{1-\alpha} \, \sigma \, n^{-1/2} + \eta$ avoids rejection for every $\eta \ge 0$ and $\alpha \in \mathbb{R}$.

### 2. Binomial Illustration Right-Tail Support vs. Figure 3(b) (Section 5.2, line 723 & `binom_nec.pdf`)

- **Compiled statement (`extended3.tex`, lines 721–723, Figure 3)**:
  For $Y \sim \mathsf{Bin}(20, \Theta)$ with observed $y = 8$ successes and null hypothesis $H_0 : \Theta \le 0.2$, the text notes $\overline{\Pi}_8(H_0) < 0.05$ and then states in connection with Fig. 3(b) (`binom_nec.pdf`) that *"bold claims like `Θ > θ` for `θ` near 0.4 or even 0.5 are well supported by the data."*

- **Mathematical discrepancy**:
  While $\overline{\Pi}_8([0, 0.2]) < 0.05$ holds (exact contour at $\theta_0 = 0.2$ is $4164874851889 / 95367431640625 \approx 0.043672 < 0.05$, and $\pi_8(\theta) \le 0.0499 < 0.05$ uniformly on $[0, 0.2]$), the MLE for $n = 20, y = 8$ is $\hat{\theta}_8 = 8/20 = 2/5 = 0.4$, where $\pi_8(2/5) = 1$. Consequently, for every $\theta \ge 2/5$, $2/5 \in \{\Theta > \theta\}^c$, so $\overline{\Pi}_8(\{\Theta > \theta\}^c) = 1$ and the necessity satisfies $\underline{\Pi}_8(\{\Theta > \theta\}) = 0$. In contrast, Fig. 3(b) (`binom_nec.pdf`) drops to $0$ near $\theta \approx 0.58$–$0.6$, matching a larger-success dataset (such as $y = 12$ out of $n = 20$, where $\hat{\theta} = 0.6$).

- **Verification and refutation in Lean (`Papers/arxiv_2304_05740/BinomialAndContingency.lean`)**:
  - **Null hypothesis bound (`binomContour_20_8_one_fifth_eq`, `binomContour_20_8_one_fifth_lt_005`, `imUpperPossibility_binomContour_20_8_Iic_one_fifth_lt_005`)**: proves the exact rational contour $\pi_8(1/5) = 4164874851889 / 95367431640625 < 1/20$ and the uniform upper possibility bound $\overline{\Pi}_8([0, 0.2]) < 1/20$.
  - **Right-tail necessity refutation (`imLowerPossibility_binomContour_20_8_Ioi_eq_zero`, `imLowerPossibility_binomContour_20_8_Ioi_two_fifths`, `imLowerPossibility_binomContour_20_8_Ioi_half`)**: proves under standard Lean axioms that $\underline{\Pi}_8(\{\Theta > \theta\}) = 0$ for all $\theta \in [2/5, 1]$, and in particular at $\theta = 0.4$ and $\theta = 0.5$.

### 3. Clinical Trial Contingency Table Counts vs. Figure 5 (Section 5.4, lines 794–796 & Table 1 lines 825–826)

- **Compiled statement (`extended3.tex`, lines 794–796, Table 1, Figure 5)**:
  Table 1 reports $n = 50$ participants split into two groups of $25$ with diseased counts $(y_{01}, y_{11}) = (14, 8)$ (`Placebo: 11 No, 14 Yes; Drug: 17 No, 8 Yes`), and the accompanying prose referring to Figure 5 (`2x2jointcont.pdf`, `2x2uplowDIFF.pdf`, `2x2contourRR.pdf`, `2x2lowerRR.pdf`) remarks that $\overline{\Pi}_y^f(\{\Theta_0 - \Theta_1 \le 0\})$ is small enough to reject $\Phi \le 0$ and that the $95\%$ marginal IM confidence interval for relative risk $\Theta_0 / \Theta_1$ excludes $\phi = 1$.

- **Mathematical discrepancy**:
  In Fig. 5(a) (`2x2jointcont.pdf`), the dotted MLE crosshairs sit at $(\hat{\theta}_0, \hat{\theta}_1) = (0.60, 0.24)$, corresponding to diseased counts $(15, 6)$ out of $(25, 25)$ rather than the printed Table 1 counts $(14, 8)$ ($\hat{\theta} = (14/25, 8/25) = (0.56, 0.32)$). For the printed Table 1 counts $(14, 8)$, exact evaluation at the midpoint $(\theta_0, \theta_1) = (11/25, 11/25)$ (where $\theta_0 - \theta_1 = 0$ and $\theta_0 / \theta_1 = 1$) gives $\pi_{(14,8)}(11/25, 11/25) > 0.05$ (exact value $\approx 0.2269$). Thus for the printed $(14, 8)$ counts, $\overline{\Pi}_{(14,8)}^f((-\infty, 0]) > 0.05$ and $\phi = 1$ lies inside the $95\%$ marginal IM confidence interval for relative risk.

- **Formalized results in Lean (`Papers/arxiv_2304_05740/BinomialAndContingency.lean`)**:
  - **Table 1 MLE and point estimates (`clinicalTableMLE_eq`, `clinicalTable_riskDiff`, `clinicalTable_relRisk`, `clinicalTable_relRisk_gt`)**: formalizes the printed Table 1 counts $(14, 8)$, MLE $(14/25, 8/25)$, risk difference $6/25$, and relative risk `some (7/4)`.
  - **Exact midpoint lower bounds (`clinicalTable_contour_eq_midpoint_gt_005`, `clinicalTable_riskDiff_null_gt_005`, `clinicalTable_relRisk_one_in_95CI`)**: proves under standard Lean axioms that $1/20 < \pi_{(14,8)}(11/25, 11/25)$, $1/20 < \overline{\Pi}_{(14,8)}^f((-\infty, 0])$, and $1/20 < \pi_{(14,8)}^g(\mathrm{some}\, 1)$.

### 4. False Confidence Atomless-at-$\theta$ Hypothesis (Section 2.1, line 226)

- **Compiled statement (`extended3.tex`, lines 225–226)**:
  Section 2.1 states that any precise posterior probability distribution $Q_y$ suffers from false confidence on false hypotheses, illustrating this with $H = \{\theta\}^c$ where $\theta \notin H$ and $Q_y(H)$ is large with high $P_\theta$-probability.

- **Formalization & counterexample (`Papers/arxiv_2304_05740/LikelihoodIM.lean`)**:
  Without ruling out a point mass at $\theta$, a posterior concentrating positive mass on $\{\theta\}$ (such as the point-mass posterior `Q y = Measure.dirac θ`, proved in `false_confidence_counterexample_dirac`) assigns $(Q_y)(\{\theta\}^c) = 0$ identically and therefore violates the false-confidence inequality. Under the explicit $P_\theta$-a.e. atomless-at-$\theta$ assumption `∀ᵐ y ∂(P θ), (Q y) {θ} = 0`, `false_confidence_singleton_compl` and `false_confidence_singleton_compl_hasFalseConfidence` prove $(P_\theta)^{\mathrm{r}}\{Q_Y(\{\theta\}^c) > \tau\} = 1 > \rho$ for all $(\rho, \tau) \in (0, 1)^2$. In addition, `false_confidence_closedBall_compl` proves the full metric-space open-complement version of Balch–Martin–Ferson false confidence for any independent pair $(\rho, \tau) \in (0, 1)^2$.

### 5. Literal Probing Uniqueness Prose vs. Calibrated Hybrid Contours (Section 4.3, lines 580–586)

- **Compiled statement (`extended3.tex`, lines 580–586)**:
  The informal uniqueness prose in Section 4.3 claims that *"the only probing scheme that (a) rejects $H_0$ if $\mathrm{pval} \le \alpha$ and (b) controls the overall probing error rate at $\alpha$ over any user probing policy"* is one that, when $\mathrm{pval}_y^{\le}(\theta_0)$ is not small, assigns support $\underline{\Pi}_y(H) = 0$ to all supersets $H \supseteq H_0$.

- **Counterexample & verified necessity bound (`Papers/arxiv_2304_05740/NormalMeanExample.lean`, `MayoSeverityComparison.lean`)**:
  The literal prose claim is false as stated: `NormalMeanExample.hybridNormalContour θ₀` agrees with the one-sided test contour `normalTestContour` on $H_0 = (-\infty, \theta_0]$, places its peak $1$ at $\theta_0 + 1$ when $y \le \theta_0$, and uses the two-sided likelihood contour `normalLikContour` elsewhere on $(\theta_0, \infty)$. Theorem `NormalMeanExample.probing_uniqueness_counterexample` proves under standard Lean axioms that `hybridNormalContour θ₀`:
  1. is a genuine `IsPossibilityContour` for every observation $y \in \mathbb{R}$,
  2. rejects $H_0 = (-\infty, \theta_0]$ iff $\mathrm{pval}_y^{\le}(\theta_0) \le \alpha$ for all $y, \alpha \in \mathbb{R}$,
  3. is strongly calibrated (`isStronglyCalibratedContour_hybridNormalContour`) and hence controls the overall probing error rate at $\alpha$ for every $\alpha \in [0, 1]$ and every data-dependent probing rule (`cor2_data_dependent_probing`),
  4. yet at $y = \theta_0$ (where $\mathrm{pval}_{\theta_0}^{\le}(\theta_0) = 1/2$ is not small), assigns strictly positive support `imLowerPossibility (hybridNormalContour θ₀ θ₀) (Iic (θ₀ + 2)) > 9 / 10` to the superset $(-\infty, \theta_0 + 2] \supseteq H_0$.

  What uniform probing error control over all supersets actually forces is proved positively in `MayoSeverityComparison.uniform_probing_forbids_superset_support` and `uniform_probing_forbids_superset_support_on_nonrejected`: whenever for some $\vartheta > \theta$ an event $E$ (in particular, the non-rejected event $\{Y : \alpha_0 < \mathrm{pval}_Y^{\le}(\theta_0)\}$) has $P_\vartheta$-probability strictly exceeding $\alpha$, no uniformly calibrated probing scheme can assign support $\ge 1 - \alpha$ to the superset $(-\infty, \theta]$ uniformly for all $Y \in E$.

### 6. Boundary & Lattice Conventions (`MayoSeverityComparison.lean`, `BivariateCorrelation.lean`)

- **`[0, 1]`-lattice infimum for `testContour` (`Appendix A.1`, Eq. (14), lines 931–937)**:
  `MayoSeverityComparison.testContour` is defined as `sInf (insert (1 : ℝ) {α ∈ Icc (0 : ℝ) 1 | δ α θ y})`, evaluating the infimum inside the complete $[0, 1]$ lattice so empty rejection sets yield `1` (`testContour_eq_one_of_forall_not`) rather than `0`. Consequently `isStronglyCalibratedContour_testContour_of_size` and `isPossibilityContour_testContour_of_unrejected` directly match `extended3.tex:931–937` without extra nonemptiness or $\alpha = 1$-rejection hypotheses.
- **Full `[-1, 1]` parameter domain and synthetic `n = 15` witness (`Section 5.3`, lines 743–750)**:
  `BivariateCorrelation.bivNormModel n` covers the full closed interval $\rho \in [-1, 1]$ (`↥(Icc (-1 : ℝ) 1)`) for all $n \in \mathbb{N}$ via continuous/Dirac boundary likelihood extension at $\rho = \pm 1$. Since Efron's 15 raw `(LSAT, GPA)` pairs are not tabulated in `extended3.tex` line 749, `BivariateCorrelation.efronSampleWitness` provides a concrete synthetic non-collinear $n = 15$ witness verifying non-vacuity of `IsMLE`, interior membership in $(-1, 1)$, and `IsPossibilityContour`.

### 7. Minor Typographical Notes (Section 5.1 line 669; Appendix A.3 line 959)

- **Figure 1(a) caption (`extended3.tex:669`)**: The caption writes $\theta \mapsto \underline{\Pi}_y(\{\Theta > \theta\}) \equiv 0$ in Panel (a), whereas line 661 and Panel (a) (`norm_152.pdf`) plot $\underline{\Pi}_y(\{\Theta > \theta\}) = \Phi(\bar{y} - \theta)$ (proved in `NormalMeanExample.imLowerPossibility_normalTestContour_Ioi`).
- **Location-shift family subscript (`extended3.tex:959`)**: The displayed test family $\delta_\alpha^\theta(y) = \mathbf{1}\{S(y, 0) > \theta_0 + s_\alpha\}$ prints $\theta_0$ in place of $\theta$; `MayoSeverityComparison.locationShiftTest` and `location_shift_testContour_eq_pvalLeft` use $\theta + s_\alpha$ as required by lines 958–961.
