# A Characterization of Most(More) Powerful Test Statistics with Simple Nonparametric Applications (`arXiv:2303.07986`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Albert Vexler and Alan D. Hutson, *A Characterization of Most(More) Powerful Test Statistics with Simple Nonparametric Applications* (`arXiv:2303.07986`, *The American Statistician*, 2023), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Four minor statement or typographical discrepancies were identified while formalizing the compiled LaTeX source `Paper.tex` (`arXiv:2303.07986`). Each item is verified on concrete sample or Gaussian probability carriers in `Papers/arxiv_2303_07986/ErrataVerification.lean` alongside its amended theorem.

### 1. Missing `0.5` Exponent in the Third Term of the Center-of-Symmetry Normalizer $V$ (`Paper.tex:590`, Section 3.5)

- **Compiled source statement**: In Section 3.5 (`Paper.tex:590-592`), the variance normalizing factor $V$ for the ancillary-adjusted center-of-symmetry test statistic $T_N$ is printed as
  $$V = 1 + \delta^2 + \frac{2\delta S}{\hat{D}} - \frac{\delta \hat{w}}{\hat{D}^{0.5} S \hat{f}(X_{(n/2)})} = 1 + \frac{2\hat{w}}{\hat{D}\hat{f}(X_{(n/2)})} - \frac{1}{\hat{D}}\left(\frac{\hat{w}}{2 S \hat{f}(X_{(n/2)})} + S\right)^2,$$
  where $\hat{D} = S^2 - \hat{w}/\hat{f}(X_{(n/2)}) + (4\hat{f}^2(X_{(n/2)}))^{-1}$ and $\delta = \{\hat{w}/(2 S \hat{f}(X_{(n/2)})) - S\}\hat{D}^{-0.5}$.
- **Formalization note**: Because the asymptotic covariance between $T_o$ and $A$ is $(S - \hat{w}/(2 S \hat{f}))\hat{D}^{-0.5} = -\delta$, expanding $1 + \delta^2 + 2\delta\,\mathrm{Cov}(T_o, A)$ puts $\hat{D}^{0.5}$ in the denominator of both cross terms, simplifying to $1 - \delta^2$ and matching the printed right-hand side. With $\hat{D}$ instead of $\hat{D}^{0.5}$ in the third term on the left-hand side, the two expressions differ whenever $\delta S \neq 0$ and $\hat{D} \neq 1$.
- **Verification & repair**:
  - Concrete witness: `Papers.arxiv_2303_07986.exists_symmetryNormFactorPrintedLHS_ne` (`Papers/arxiv_2303_07986/ErrataVerification.lean`) on $x = (-1, 0, 1) \in \mathbb{R}^3$ with $m = 0$ and $\hat{f} = 1$ ($S = 1$, $\hat{w} = 2/3$, $\hat{D} = 7/12$).
  - Amended identity: `Papers.arxiv_2303_07986.symmetrySampleNormFactor_eq_one_sub_delta_sq` (`Papers/arxiv_2303_07986/NonparametricTests.lean`).

### 2. Summation Upper Index in the Running-Text Denominator of $T_O$ (`Paper.tex:390`, Section 3.1)

- **Compiled source statement**: In the three-sample heteroscedastic Gaussian example (`Paper.tex:390`), the precision-weighted mean $T_O$ is written in running text as
  $$T_O = \sum_{i=1}^3 (X_i/\sigma_i^2) \Big/ \sum_{i=1}^2 (1/\sigma_i^2),$$
  whereas the caption of Figure 1(b) (`Paper.tex:406`) writes the three-term denominator $1/\sigma_1^2 + 1/\sigma_2^2 + 1/\sigma_3^2$.
- **Formalization note**: With the truncated two-term denominator $\sum_{i=1}^2 (1/\sigma_i^2)$, the estimator is biased for $\mu \neq 0$.
- **Verification & repair**:
  - Concrete witness: `Papers.arxiv_2303_07986.exists_threeSampleTruncatedDenomStat_biased` (`Papers/arxiv_2303_07986/ErrataVerification.lean`), showing expectation $169/153 \neq 1$ at $\mu = 1$, $(\sigma_1, \sigma_2, \sigma_3) = (1, 4, 3)$.
  - Amended definition and power ordering: `Papers.arxiv_2303_07986.threeSampleOptimalMean`, `Papers.arxiv_2303_07986.variance_threeSample_ordering`, and `Papers.arxiv_2303_07986.isMorePowerfulStat_threeSample_ordering` (`Papers/arxiv_2303_07986/AncillarySupport.lean`).

### 3. Centering at $\sigma^4$ / $S^4$ Versus $\sigma^2$ / $S^2$ in the Skewness-Adjusted $t$-Test Dispersion (`Paper.tex:512, 514`, Section 3.3)

- **Compiled source statement**: In Section 3.3, the derivation at `Paper.tex:494` uses the exact finite-sample sample-variance variance formula $\mathrm{Var}(S^2) = n^{-1}(\mu_4 - \sigma^4(n-3)/(n-1)) = n^{-1}\mathrm{Var}((X_1 - \mu)^2) + O(n^{-2})$, where $\mathbb{E}[(X_1 - \mu)^2] = \sigma^2$. At `Paper.tex:512` and `Paper.tex:514`, the asymptotic variance and plug-in estimator print $\int ((u - \mu)^2 - \sigma^4)^2 dF(u)$ and $n^{-1}\sum_{i=1}^n ((X_i - \bar{X})^2 - S^4)^2$ (centering $(X - \mu)^2$ at $\sigma^4$ / $S^4$ instead of $\sigma^2$ / $S^2$).
- **Formalization note**: Centering $(X - \mu)^2$ at $\sigma^4$ adds the nonnegative bias $(\sigma^2 - \sigma^4)^2$, which is strictly positive whenever $\sigma^2 > 0$ and $\sigma^2 \neq 1$, and breaks positive scale invariance of the plug-in denominator factor $\hat{\Delta}$. Centering at $S^2$ restores positive scale invariance, exact asymptotic limit $\Delta = (1 - \mu_3^2/(\sigma^2(\mu_4 - \sigma^4)))^{1/2}$, and the finite-sample Cauchy–Schwarz bound $0 < \hat{\Delta}_{\mathrm{rep}} \le 1$.
- **Verification & repair**:
  - Bias formula and finite-sample witness: `Papers.arxiv_2303_07986.integral_sq_sub_pow_four_eq_variance_add_bias` and `Papers.arxiv_2303_07986.exists_skewAdjustedScaleFactor_printed_ne_repaired` (`Papers/arxiv_2303_07986/ErrataVerification.lean`).
  - Repaired scale factor and finite-sample bounds: `Papers.arxiv_2303_07986.repairedSkewAdjustedScaleFactor` and `Papers.arxiv_2303_07986.repairedSkewAdjustedScaleFactor_pos_le_one` (`Papers/arxiv_2303_07986/NonparametricTests.lean`).

### 4. Implicit Likelihood-Ratio Scale Convention in Propositions 2.2 and 2.3 (`Paper.tex:258-261, 270-273`)

- **Compiled source statement**: Propositions 2.2 and 2.3 state that a nonnegative statistic $T$ is a most powerful test statistic if and only if $f_1^{T, A}(u, v) = u f_0^{T, A}(u, v)$ (respectively $\mathbb{E}_1[\phi(D)] = \mathbb{E}_0[\phi(D) T(D)]$ for all test functions $\phi \in [0, 1]$). As noted by the authors in Section 1 (`Paper.tex:193-196`), any strictly increasing transformation $G(\Lambda)$ yields the same family of upper-tail rejection regions $\{G(\Lambda) > C_G\} = \{\Lambda > C\}$, whereas the Appendix proof of Proposition 2.2 (`Paper.tex:1006-1010`) explicitly invokes marginal calibration $f_1^T(u) = u f_0^T(u)$ (`IsCalibratedStat`) to deduce the converse direction.
- **Formalization note**: Without fixing the marginal likelihood-ratio scale (`IsCalibratedStat P₀ P₁ T`), a positively scaled likelihood ratio such as $T = 2\Lambda$ is still a most powerful test statistic (`IsMostPowerfulStat` and `IsRandomizedMostPowerfulStat`) while satisfying $\mathbb{E}_0[T] = 2 \neq 1 = \mathbb{E}_1[1]$. Making marginal calibration explicit (and randomized threshold optimality on general measures with atoms, or non-randomized optimality when $\Lambda$ is atomless under $P_0$) yields exact two-way equivalences.
- **Verification & repair**:
  - Concrete Gaussian witness: `Papers.arxiv_2303_07986.exists_mostPowerfulStat_not_isCalibratedStat` (`Papers/arxiv_2303_07986/ErrataVerification.lean`).
  - Exact equivalences: `Papers.arxiv_2303_07986.proposition_2_2_randomized_iff`, `Papers.arxiv_2303_07986.proposition_2_2_iff`, `Papers.arxiv_2303_07986.proposition_2_3_randomized_iff`, `Papers.arxiv_2303_07986.proposition_2_3_iff`, `Papers.arxiv_2303_07986.proposition_2_5_randomized_iff`, and `Papers.arxiv_2303_07986.proposition_2_5_iff` (`Papers/arxiv_2303_07986/SufficiencyPower.lean`).

## Source & Attribution

- **Title**: *A Characterization of Most(More) Powerful Test Statistics with Simple Nonparametric Applications*
- **Author(s)**: Albert Vexler, Alan D. Hutson
- **Copyright**: Copyright © 2023 Albert Vexler, Alan D. Hutson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.07986 (`arXiv:2303.07986v1`); *The American Statistician* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all mathematical definitions, propositions (Propositions 1.1, 2.1–2.5, and 3.1), remarks (including Remark 2.1 and Section 6 Remark (c)), parametric and ancillary Gaussian constructions (Sections 2.1 and 3.1), nonparametric test-statistic modifications (Sections 3.3–3.5), and Appendix proofs (`Paper.tex`, lines 130–600, 903–909, and 936–1114). Sections 4 and 5 report numerical Monte Carlo power tables and an empirical HDL cholesterol dataset illustration without mathematical propositions.
- **Formalization notes**: Four minor statement or typographical discrepancies in `Paper.tex` are documented in `## Formalization Notes` and verified with concrete witnesses alongside their amended statements in `Papers/arxiv_2303_07986/ErrataVerification.lean`.

## Module Structure

| Module | Source Coverage (`Paper.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2303_07986.Characterization` | Sections 1 & 2.2 (Propositions 1.1 & 2.1; Appendix lines 938–1000) | Neyman–Pearson power orderings (`IsMostPowerfulStat`, `IsRandomizedMostPowerfulStat`, `IsMorePowerfulStat`), marginal likelihood-ratio calibration (`IsCalibratedStat`, `proposition_1_1_calibrated`, `proposition_1_1_density`), interval-squeeze CDF derivative (`likelihoodRatio_hasDerivAt_cdf_eq`), non-sufficiency Gaussian counterexample (`exists_marginal_calibrated_not_mostPowerful`), and joint pushforward calibration (`IsJointlyCalibratedStat`, `proposition_2_1_jointlyCalibrated`). |
| `Papers.arxiv_2303_07986.SufficiencyPower` | Section 2.2 (Propositions 2.2–2.5, Remark 2.1; Appendix lines 1001–1056) | Joint-calibration equivalence (`proposition_2_2_randomized_iff`, `proposition_2_2_iff`), randomized-test integral characterization and real-exponent idempotence (`proposition_2_3_randomized_iff`, `proposition_2_3_iff`, `remark_2_1_idempotent_rpow_iff`), comparative power ordering (`proposition_2_4_of_jointlyCalibrated`), ancillarity under independence (`corollary_ancillary_of_jointlyCalibrated_indep`), and two-measure sufficiency equivalence (`proposition_2_5_randomized_iff`, `proposition_2_5_iff`). |
| `Papers.arxiv_2303_07986.AncillarySupport` | Sections 2.1 & 3.1 (including Figure 1) | Two-observation normal mean optimality (`isMostPowerfulStat_twoSampleMean`), joint bivariate Gaussian pushforward density (`map_weightedTwoMean_pair_eq_withDensity`), density-ratio characterization (`bivariateGaussianDensity_weightedTwoMean_ratio_indep_iff`), and weight optimality (`twoSampleMean_weight_optimality_forall`); two- and three-sample heteroscedastic Gaussian ancillary contrast adjustments, variance minimization, and power orderings (`isMorePowerfulStat_twoSampleOpt`, `isMorePowerfulStat_threeSample_ordering`). |
| `Papers.arxiv_2303_07986.AncillaryEstimation` | Section 3.1 (lines 416–431) | Standard bivariate normal $n$-sample product measure (`bivNormalStdMeasure`), ancillarity of $U_1 = \sum X_i^2$ and $U_2 = \sum Y_i^2$ (`isAncillaryStat_bivNormal_sumSq_fst`, `isAncillaryStat_bivNormal_sumSq_snd`), unconditional unbiasedness of $\sum X_i Y_i / U_1$ (`corrRatioEstimator_bivNormal_unbiased`), and Monte Carlo swindle variance decomposition on the central sample median (`monteCarloSwindle_centralSampleMedian_gaussian`). |
| `Papers.arxiv_2303_07986.MonotoneLikelihood` | Section 3.2 (Proposition 3.1; Appendix lines 1057–1114) | Inverse-transformation CDF derivative ratio (`hasDerivAt_comp_inv_self_ratio`), monotone likelihood-ratio self-calibration (`isCalibratedStat_likelihoodRatio_comp`), joint Radon–Nikodym factorization (`proposition_3_1_joint_density`), and power dominance under ancillary independence (`proposition_3_1_monotone`, `proposition_3_1_antitone`). |
| `Papers.arxiv_2303_07986.NonparametricTests` | Sections 3.3–3.5 & Section 6 Remark (c) | Skewness-adjusted one-sample $t$-test (`covariance_paramAdjustedTStat_opt_eq_zero`, `variance_locationAdjustedMean_opt_le`, `repairedSkewAdjustedScaleFactor_pos_le_one`); KDE-plugged median test (`kdeMedianAdjustedTestStat`, `sampleMeanAbsDev_centralSampleMedian_lt_unbiasedSampleStdDev`); center-of-symmetry test with `studentTStatistic`, `centralSampleMedian`, and `parzenRosenblattKDE` (`kdeSymmetryAdjustedTestStat`, `symmetrySampleNormFactor_centralSampleMedian_pos_le_one`); quantile score variance and covariance formulas (`variance_inv_mul_quantileScore_eq`, `inv_mul_integral_sub_mul_quantileScore_eq_covariance`). |
| `Papers.arxiv_2303_07986.ErrataVerification` | `Paper.tex` lines 258–273, 390, 512–514, 590 | Concrete counterexamples and bias formulas (`exists_symmetryNormFactorPrintedLHS_ne`, `exists_threeSampleTruncatedDenomStat_biased`, `integral_sq_sub_pow_four_eq_variance_add_bias`, `exists_skewAdjustedScaleFactor_printed_ne_repaired`, `exists_mostPowerfulStat_not_isCalibratedStat`). |
| `Papers.arxiv_2303_07986` | Umbrella entry point | Publicly re-exports all seven modules above. |
