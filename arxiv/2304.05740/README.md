# Possibility-Theoretic Statistical Inference Offers Performance and Probativeness Assurances

Lean 4 formalization of *Possibility-theoretic statistical inference offers performance and probativeness assurances* by Leonardo Cella and Ryan Martin (`arXiv:2304.05740`, compiled source `extended3.tex`).

## Source & Attribution

- **Title**: *Possibility-theoretic statistical inference offers performance and probativeness assurances*
- **Author(s)**: Leonardo Cella, Ryan Martin
- **Copyright**: Copyright © 2023 Leonardo Cella, Ryan Martin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.05740 (`arXiv:2304.05740`); DOI: https://doi.org/10.1016/j.ijar.2023.109060; *International Journal of Approximate Reasoning*, volume 163, pages 109060, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All mathematical definitions, theorems, corollaries, structural comparisons, model illustrations, and appendix constructions in `extended3.tex` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`Background`)**: False confidence of precise posterior probability assignments, relative likelihood $R(y, \theta) = L_y(\theta)/L_y(\hat{\theta}_y)$, likelihood-driven possibility contour $\pi_y(\theta)$, conjugate necessity–possibility pair $(\underline{\Pi}_y, \overline{\Pi}_y)$, ordering and zero–one consonance constraints, Zadeh extension principle for feature marginalization, and strong validity of the likelihood-driven IM (**Theorem 1**).
- **Section 3 (`Two P's in a possibility-theoretic pod`)**: Frequentist Type I error control and $(1 - \alpha)$ confidence sets (**Corollary 1**), inheritance of performance guarantees under feature marginalization, comparison with scalar confidence distributions (including the bounded-interval counterexample), dual hypothesis-wise necessity bounds, simultaneous uniform validity across all true and false assertions (**Corollary 2**), and reliability under arbitrary data-dependent probing rules.
- **Section 4 (`Comparison with Mayo's severity`) & Appendix A (`Hypothesis testing details`)**: Left- and right-sided p-value functions, Mayo's severity measure in Case 1 (probing subsets of the alternative) and Case 2 (probing supersets of the null), test-based IM contours, equivalence with likelihood-driven IMs for singleton likelihood-ratio tests, simplification to $\mathrm{pval}_y^{\le}(\theta)$ in location-shift models, Case 1 exact agreement between IM necessity and Mayo severity, Case 2 strict dominance of severity over IM necessity, and the necessity of zero superset support under uniform probing error control.
- **Section 5 (`Illustrations`)**: Closed-form models, possibility contours, strong validity, and concrete sample instances for the normal mean model (test-based IM bridged to `pvalLeft`/`testContour` using `ProbabilityTheory.stdNormalQuantile`, numerical checks at $\bar{y} = 152, 151$, Case 2 symmetry coincidence and `mayoSeverityLe` / `im_vs_severity_case2_strict` instantiation, and holistic likelihood-based IM bridged to `likelihoodContour`), binomial proportion ($n = 20, y = 8, \theta_0 = 0.2$: exact contour $\pi_8(0.2) < 0.05$, $\overline{\Pi}_8([0, 0.2]) < 0.05$, and necessity refutation $\underline{\Pi}_8(\{\Theta > \theta\}) = 0$ for $\theta \ge 0.4$), bivariate normal correlation (`bivariateStdNormal` i.i.d. model, Cauchy–Schwarz, MLE existence, almost-sure strong validity for $n \ge 2$, and Efron $n = 15$ witness), and $2 \times 2$ contingency tables (row-binomial likelihood, Zadeh marginalization for risk difference $\Theta_0 - \Theta_1$ and `Option`-guarded relative risk $\Theta_0 / \Theta_1$, Table 1 `t:clinical` estimates, and midpoint contour lower bounds $> 0.05$). Numerical Monte Carlo and root-finding curve plots in Figures 1–5 are represented through their exact analytical definitions, calibration theorems, and concrete sample inequalities.
- **Formalization & Discrepancy Notes (`Section 5.2`, `Section 5.4`, `Appendix A.1`)**: Formal counterexamples, sharp repairs, and exact numerical bounds for the Appendix A.1 normal nestedness threshold formula (`extended3.tex` lines 937–939, using `ProbabilityTheory.stdNormalQuantile`), the Section 5.2 $(n = 20, y = 8)$ right-tail necessity claim vs. `Fig. 3(b)`, and the Section 5.4 Table 1 $(14, 8)$ counts vs. `Fig. 5`; see [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2304_05740.lean`](Papers/arxiv_2304_05740/): Umbrella module re-exporting all six formalization modules.
- [`Papers/arxiv_2304_05740/LikelihoodIM.lean`](Papers/arxiv_2304_05740/LikelihoodIM.lean): Section 2 (`S:background`) — false confidence, relative likelihood, likelihood-driven contour, necessity–possibility pair, Zadeh marginalization, and **Theorem 1**.
- [`Papers/arxiv_2304_05740/PerformanceAndProbativeness.lean`](Papers/arxiv_2304_05740/PerformanceAndProbativeness.lean): Section 3 (`S:ps`) — **Corollary 1**, marginal performance inheritance, confidence distribution comparison, **Corollary 2**, and data-dependent probing validity.
- [`Papers/arxiv_2304_05740/MayoSeverityComparison.lean`](Papers/arxiv_2304_05740/MayoSeverityComparison.lean): Section 4 (`S:mayo`) and Appendix A (`app:test.im`) — Mayo's severity measure, test-based IMs, Case 1 agreement, Case 2 dominance, and uniform probing constraints.
- [`Papers/arxiv_2304_05740/NormalMeanExample.lean`](Papers/arxiv_2304_05740/NormalMeanExample.lean): Section 5.1 (`SS:mean`) and Appendix A.1 — normal mean test-based IM (Case 1 and Case 2 severity bridges) and holistic likelihood-based IM, numerical tail checks, and the Appendix A.1 nestedness counterexample and repairs using `ProbabilityTheory.stdNormalQuantile`.
- [`Papers/arxiv_2304_05740/BinomialAndContingency.lean`](Papers/arxiv_2304_05740/BinomialAndContingency.lean): Section 5.2 (`SS:bin`) and Section 5.4 — binomial proportion IM (`(20, 8)` null upper possibility `< 0.05` and right-tail necessity refutation) and $2 \times 2$ contingency table IM with risk difference and `Option`-guarded relative risk marginalization (`Table 1` estimates and midpoint bounds).
- [`Papers/arxiv_2304_05740/BivariateCorrelation.lean`](Papers/arxiv_2304_05740/BivariateCorrelation.lean): Section 5.3 (`SS:corr`) — i.i.d. `bivariateStdNormal` correlation IM, MLE existence, almost-sure strong validity ($n \ge 2$), and Efron $n = 15$ sample witness.
- [Formalization Notes](#formalization-notes): Formal statement discrepancy log with counterexample and repair references.

## Source Correspondence

| Source Reference (`extended3.tex`) | Lean Declaration (`Papers.arxiv_2304_05740.*`) | Module |
| :--- | :--- | :--- |
| Section 2.1, line 226 (False confidence) | `false_confidence_singleton_compl`, `false_confidence_singleton_compl_hasFalseConfidence` | `LikelihoodIM.lean` |
| Section 2.2, line 262 & Eq. `\label{eq:IMcontour}` | `IsMLE`, `relativeLikelihood`, `likelihoodContour`, `isPossibilityContour_likelihoodContour` | `LikelihoodIM.lean` |
| Section 2.2, Eqs. `\label{eq:IMposs}`, `\label{eq:zero.one}` | `imUpperPossibility`, `imLowerPossibility`, `imLowerPossibility_le_imUpperPossibility`, `imLowerPossibility_eq_zero_of_imUpperPossibility_lt_one`, `imUpperPossibility_eq_one_of_imLowerPossibility_pos` | `LikelihoodIM.lean` |
| Section 2.2, Eq. `\label{eq:featureIMcontour}` | `marginalLikelihoodContour`, `marginalUpperPossibility`, `marginalLowerPossibility`, `marginalPossibility_eq_preimage` | `LikelihoodIM.lean` |
| **Theorem 1** (`\label{theorem:IMvalidity}`, Eq. `\label{eq:valid}`) | `isStronglyCalibratedContour_likelihoodContour`, `im_strong_validity` | `LikelihoodIM.lean` |
| **Corollary 1(a)** (`\label{cor1}`, Eq. `\label{eq:valid.up}`) | `measureReal_imUpperPossibility_le_contour`, `cor1_typeI_error`, `cor1_typeI_error_subtype` | `PerformanceAndProbativeness.lean` |
| **Corollary 1(b)** | `imConfidenceSet`, `cor1_confidence_set`, `cor1_likelihoodIM` | `PerformanceAndProbativeness.lean` |
| Section 3.1, lines 366–370 (Feature inheritance & CDs) | `cor1_marginal_performance`, `confidence_distribution_halfLine_control`, `confidence_distribution_rightHalfLine_control`, `confidence_distribution_interval_counterexample` | `PerformanceAndProbativeness.lean` |
| Section 3.2, Eq. `\label{eq:valid.lo}` (Dual necessity bound) | `hypothesis_wise_necessity_bound`, `imDontKnow_eq_one_iff` | `PerformanceAndProbativeness.lean` |
| **Corollary 2** (`\label{cor2}`, Eq. `\label{eq:uniform}`) | `cor2_uniform_event_eq`, `cor2_uniform_validity_upper`, `cor2_uniform_validity_lower`, `cor2_probing_family`, `cor2_data_dependent_probing`, `cor2_likelihoodIM` | `PerformanceAndProbativeness.lean` |
| Section 4.1–4.2, Eqs. `\label{eq:pval.sev}`, `\label{eq:Mayosev}` | `pvalLeft`, `pvalRight`, `isStronglyCalibratedContour_pvalLeft`, `mayoSeverityGt`, `mayoSeverityGt_eq_one_sub_pvalLeft`, `mayoSeverityGt_anti`, `mayoSeverityLe`, `mayoSeverityLe_eq_one_sub_pvalRight`, `mayoSeverityLe_mono` | `MayoSeverityComparison.lean` |
| Section 4.3 (`ss:IMvsSev`, lines 562–586) | `im_vs_severity_case1`, `im_vs_severity_case2`, `im_vs_severity_case2_strict`, `uniform_probing_forbids_superset_support`, `testIM_uniform_probing_and_zero_superset_support` | `MayoSeverityComparison.lean` |
| Appendix A.1–A.3, Eqs. `\label{eq:size}`, `\label{eq:mayo.im.special}` | `testContour`, `testContour_measureReal_lt_le_of_size`, `isStronglyCalibratedContour_testContour_of_size`, `isPossibilityContour_testContour_of_unrejected`, `testContour_eq_likelihoodContour`, `testContour_likelihoodRatio_eq_likelihoodContour`, `testContour_eq_pvalLeft`, `location_shift_testContour_eq_pvalLeft` | `MayoSeverityComparison.lean` |
| Section 5.1 (`SS:mean`, Normal mean) | `normalMeanModel`, `normalMeanStat`, `normalTestContour`, `pvalLeft_normalMeanModel`, `pvalRight_normalMeanModel`, `testContour_normalMean_eq_normalTestContour`, `im_vs_severity_case1_normalMean`, `mayoSeverityLe_normalMeanModel`, `mayoSeverityLe_normalMeanModel_eq_imUpperPossibility`, `im_vs_severity_case2_strict_normalMean`, `im_vs_severity_case2_strict_151`, `normalTestContour_152_lt_005`, `normalTestContour_151_gt_005`, `normalTestContour_case2_symmetry`, `normalLikContour`, `likelihoodContour_normalMean_eq_normalLikContour`, `imUpperPossibility_normalLikContour_Iic`, `imLowerPossibility_normalLikContour_Ioi`, `imLowerPossibility_normalLikContour_Iic_case2_pos` | `NormalMeanExample.lean` |
| Section 5.2 (`SS:bin`, Binomial proportion) | `binomModel`, `binomLikelihood`, `binomMLE`, `binomRelLikelihood`, `binomSampleLikelihood_ae_eq`, `binomContour`, `isPossibilityContour_binomContour`, `binomContour_strong_validity`, `isMLE_binom_20_8`, `binomContour_20_8_one_fifth_eq`, `binomContour_20_8_one_fifth_lt_005`, `binomContour_20_8_le_on_Iic_one_fifth`, `imUpperPossibility_binomContour_20_8_Iic_one_fifth_lt_005`, `binomContour_20_8_mle_eq_one`, `imLowerPossibility_binomContour_20_8_Ioi_eq_zero`, `imLowerPossibility_binomContour_20_8_Ioi_two_fifths`, `imLowerPossibility_binomContour_20_8_Ioi_half` | `BinomialAndContingency.lean` |
| Section 5.3 (`SS:corr`, Bivariate normal correlation) | `bivNormModel`, `bivNormS11`, `bivNormS22`, `bivNormS12`, `bivNormS12_sq_le`, `bivNormLikelihood`, `prod_bivariateStdGaussianPDF_eq`, `exists_isMLE_bivNorm`, `bivNormMLE`, `isMLE_bivNormMLE`, `bivNormModel_ae_strict_cs`, `bivNormRelLikelihood`, `bivNormContour`, `isStronglyCalibratedContour_bivNormContour`, `bivNormContour_strong_validity`, `efronSampleWitness_isMLE` | `BivariateCorrelation.lean` |
| Section 5.4 (`Contingency tables`, Table `\label{t:clinical}`) | `contingencyModel`, `contingencyLikelihood`, `contingencyMLE`, `contingencySampleLikelihood_ae_eq`, `contingencyContour`, `riskDiff`, `relRisk`, `riskDiffMarginalContour_strong_calibration`, `relRiskMarginalContour_strong_calibration`, `relRiskMarginalContour_gt_strong_calibration`, `clinicalTableMLE_eq`, `clinicalTable_riskDiff`, `clinicalTable_relRisk`, `clinicalTable_relRisk_gt`, `clinicalTable_contour_eq_midpoint_gt_005`, `clinicalTable_riskDiff_null_gt_005`, `clinicalTable_relRisk_one_in_95CI` | `BinomialAndContingency.lean` |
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
  For $Y \sim \mathsf{Bin}(20, \Theta)$ with observed $y = 8$ successes and null hypothesis $H_0 : \Theta \le 0.2$, the text notes $\overline{\Pi}_8(H_0) < 0.05$ and then states in connection with `Fig. 3(b)` (`binom_nec.pdf`) that *"bold claims like `Θ > θ` for `θ` near 0.4 or even 0.5 are well supported by the data."*

- **Mathematical discrepancy**:
  While $\overline{\Pi}_8([0, 0.2]) < 0.05$ holds (exact contour at $\theta_0 = 0.2$ is $4164874851889 / 95367431640625 \approx 0.043672 < 0.05$, and $\pi_8(\theta) \le 0.0499 < 0.05$ uniformly on $[0, 0.2]$), the MLE for $n = 20, y = 8$ is $\hat{\theta}_8 = 8/20 = 2/5 = 0.4$, where $\pi_8(2/5) = 1$. Consequently, for every $\theta \ge 2/5$, $2/5 \in \{\Theta > \theta\}^c$, so $\overline{\Pi}_8(\{\Theta > \theta\}^c) = 1$ and the necessity satisfies $\underline{\Pi}_8(\{\Theta > \theta\}) = 0$. In contrast, `Fig. 3(b)` (`binom_nec.pdf`) drops to $0$ near $\theta \approx 0.58$–$0.6$, matching a larger-success dataset (such as $y = 12$ out of $n = 20$, where $\hat{\theta} = 0.6$).

- **Verification and refutation in Lean (`Papers/arxiv_2304_05740/BinomialAndContingency.lean`)**:
  - **Null hypothesis bound (`binomContour_20_8_one_fifth_eq`, `binomContour_20_8_one_fifth_lt_005`, `imUpperPossibility_binomContour_20_8_Iic_one_fifth_lt_005`)**: proves the exact rational contour $\pi_8(1/5) = 4164874851889 / 95367431640625 < 1/20$ and the uniform upper possibility bound $\overline{\Pi}_8([0, 0.2]) < 1/20$.
  - **Right-tail necessity refutation (`imLowerPossibility_binomContour_20_8_Ioi_eq_zero`, `imLowerPossibility_binomContour_20_8_Ioi_two_fifths`, `imLowerPossibility_binomContour_20_8_Ioi_half`)**: proves under standard Lean axioms that $\underline{\Pi}_8(\{\Theta > \theta\}) = 0$ for all $\theta \in [2/5, 1]$, and in particular at $\theta = 0.4$ and $\theta = 0.5$.

### 3. Clinical Trial Contingency Table Counts vs. Figure 5 (Section 5.4, lines 794–796 & Table 1 lines 825–826)

- **Compiled statement (`extended3.tex`, lines 794–796, Table `\label{t:clinical}`, Figure 5)**:
  Table 1 reports $n = 50$ participants split into two groups of $25$ with diseased counts $(y_{01}, y_{11}) = (14, 8)$ (`Placebo: 11 No, 14 Yes; Drug: 17 No, 8 Yes`), and the accompanying prose referring to Figure 5 (`2x2jointcont.pdf`, `2x2uplowDIFF.pdf`, `2x2contourRR.pdf`, `2x2lowerRR.pdf`) remarks that $\overline{\Pi}_y^f(\{\Theta_0 - \Theta_1 \le 0\})$ is small enough to reject $\Phi \le 0$ and that the $95\%$ marginal IM confidence interval for relative risk $\Theta_0 / \Theta_1$ excludes $\phi = 1$.

- **Mathematical discrepancy**:
  In `Fig. 5(a)` (`2x2jointcont.pdf`), the dotted MLE crosshairs sit at $(\hat{\theta}_0, \hat{\theta}_1) = (0.60, 0.24)$, corresponding to diseased counts $(15, 6)$ out of $(25, 25)$ rather than the printed Table 1 counts $(14, 8)$ ($\hat{\theta} = (14/25, 8/25) = (0.56, 0.32)$). For the printed Table 1 counts $(14, 8)$, exact evaluation at the midpoint $(\theta_0, \theta_1) = (11/25, 11/25)$ (where $\theta_0 - \theta_1 = 0$ and $\theta_0 / \theta_1 = 1$) gives $\pi_{(14,8)}(11/25, 11/25) > 0.05$ (exact value $\approx 0.2269$). Thus for the printed $(14, 8)$ counts, $\overline{\Pi}_{(14,8)}^f((-\infty, 0]) > 0.05$ and $\phi = 1$ lies inside the $95\%$ marginal IM confidence interval for relative risk.

- **Formalized results in Lean (`Papers/arxiv_2304_05740/BinomialAndContingency.lean`)**:
  - **Table 1 MLE and point estimates (`clinicalTableMLE_eq`, `clinicalTable_riskDiff`, `clinicalTable_relRisk`, `clinicalTable_relRisk_gt`)**: formalizes the printed Table 1 counts $(14, 8)$, MLE $(14/25, 8/25)$, risk difference $6/25$, and relative risk `some (7/4)`.
  - **Exact midpoint lower bounds (`clinicalTable_contour_eq_midpoint_gt_005`, `clinicalTable_riskDiff_null_gt_005`, `clinicalTable_relRisk_one_in_95CI`)**: proves under standard Lean axioms that $1/20 < \pi_{(14,8)}(11/25, 11/25)$, $1/20 < \overline{\Pi}_{(14,8)}^f((-\infty, 0])$, and $1/20 < \pi_{(14,8)}^g(\mathrm{some}\, 1)$.

### 4. Minor Typographical Notes (Section 5.1 line 669; Appendix A.3 line 959)

- **Figure 1(a) caption (`extended3.tex:669`)**: The caption writes $\theta \mapsto \underline{\Pi}_y(\{\Theta > \theta\}) \equiv 0$ in Panel (a), whereas line 661 and Panel (a) (`norm_152.pdf`) plot $\underline{\Pi}_y(\{\Theta > \theta\}) = \Phi(\bar{y} - \theta)$ (proved in `NormalMeanExample.imLowerPossibility_normalTestContour_Ioi`).
- **Location-shift family subscript (`extended3.tex:959`)**: The displayed test family $\delta_\alpha^\theta(y) = \mathbf{1}\{S(y, 0) > \theta_0 + s_\alpha\}$ prints $\theta_0$ in place of $\theta$; `MayoSeverityComparison.locationShiftTest` and `location_shift_testContour_eq_pvalLeft` use $\theta + s_\alpha$ as required by lines 958–961.
