# Analysis of the Age of Information in Age-Threshold Slotted ALOHA

Lean 4 formalization of Howard H. Yang, Nikolaos Pappas, Tony Q. S. Quek, and Martin Haenggi,
*Analysis of the Age of Information in Age-Threshold Slotted ALOHA*, `arXiv:2306.09787v1`,
inside `namespace Papers.arxiv_2306_09787`.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source
`WiOpt.2023-v1.tex` (`arXiv:2306.09787v1`, Howard H. Yang, Nikolaos Pappas, Tony Q. S. Quek, and
Martin Haenggi, *Analysis of the Age of Information in Age-Threshold Slotted ALOHA*) together with
their exact counterparts and Lean 4 verifications in `namespace Papers.arxiv_2306_09787`:

- **Section III-B, Eq. (12) vs. Appendix C, Eq. (46)** (`WiOpt.2023-v1.tex:365–370, 703–707`):
  Eq. (12) writes $F(u) = \mathbb{P}(\mu_0^\Phi \ge u)$ while defining $F(u)$ as the CDF of
  $\mu_0^\Phi$ (and Eq. (46) in Appendix C writes $F(u) = \mathbb{P}(\mu_0^\Phi < u)$, matching
  the meta distribution $\bar{F}(u) = 1 - F(u)$ on line 382). On `exists_markedPPP_witness`,
  `Papers.arxiv_2306_09787.theorem1_ge_cdf_ne_gilPelaezLimit` proves
  $\mathbb{P}(\mu_0^\Phi \ge 1) = 0 \neq 1$, while
  `Papers.arxiv_2306_09787.theorem1_markedPPPServiceRate_cdf` and
  `Papers.arxiv_2306_09787.theorem1_markedPPPServiceRate_cdf_of_hasLaw` prove the exact strict
  CDF identity $\mathbb{P}(\mu_0^\Phi < u) = \mathrm{serviceRateCDFRHS}(u)$.
- **Section III-C, Eq. (20) vs. Appendix C, Eq. (45)** (`WiOpt.2023-v1.tex:422–439, 691–701`):
  The proof of Theorem 2 (Eq. (20)) takes $m = -1$ in Eq. (45), whose $k$-th term
  contains the moment $\int_0^1 \left(\frac{\eta}{1 + A\eta s}\right)^k dF(s) = \mathbb{E}[a(s)^k]$,
  not $\varphi^k = (\mathbb{E}[a(s)])^k$. Directly integrating $1 / \mu_0^\Phi$ over the marked
  homogeneous PPP yields the exact formula
  `Papers.arxiv_2306_09787.exactTSAAverageAoI` (with
  `Papers.arxiv_2306_09787.exactNegMomentFactor`, proved in
  `Papers.arxiv_2306_09787.integral_inv_markedPPPServiceRate`,
  `Papers.arxiv_2306_09787.tsum_neg_one_choose_mul_activeProbMoment_eq_neg_exactNegMomentFactor`,
  `Papers.arxiv_2306_09787.theorem2_markedPPP_networkAverageAoI`, and
  `Papers.arxiv_2306_09787.theorem2_markedPPP_exactTSAAverageAoI`). By Jensen's inequality on
  $x \mapsto x^k$, the paper's mean-field Eq. (20) formula `tsaAverageAoI` is a universal lower
  bound (`Papers.arxiv_2306_09787.tsaAverageAoI_le_exactTSAAverageAoI`) and is strictly smaller
  whenever $\lambda > 0$, $r > 0$, $\alpha > 2$, $\theta > 0$, $\rho > 0$, $A > 0$, and
  $0 < \eta < 1$ on any self-consistent marked homogeneous PPP
  (`Papers.arxiv_2306_09787.tsaAverageAoI_lt_exactTSAAverageAoI_of_markedPPP`), with an explicit
  2-point witness in `Papers.arxiv_2306_09787.theorem2_tsaAverageAoI_ne_exactTSAAverageAoI_witness`.
- **Section III-C.2, Eq. (26) ($\eta = 1$ upper bound)** (`WiOpt.2023-v1.tex:462–465`):
  While the upper bound $\bar{\Delta} < \frac{A}{2} + \exp\!\left(\frac{\theta r^\alpha}{\rho} +
  \frac{\lambda \pi r^2 \theta^\delta \Omega_\delta}{(P_s(\theta)/2)^{1-\delta}}\right)$ holds for
  the mean-field closure `tsaAverageAoI`
  (`Papers.arxiv_2306_09787.aggressive_updating_tsaAverageAoI_lt`), it does not hold for arbitrary
  $[0, 1]$-supported probability measures $F$ under the exact negative-moment formula
  `exactTSAAverageAoI` (`Papers.arxiv_2306_09787.aggressive_updating_exactTSAAverageAoI_gt_bound`).
  Note, however, that the 2-point counterexample measure
  $F = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_{10^{-4}}$ used in
  `aggressive_updating_exactTSAAverageAoI_gt_bound` places mass at $1$, which violates the
  finite-SNR service-rate support bound $\mu_0^\Phi \le \exp(-\theta r^\alpha / \rho) < 1$; it is
  therefore not a realizable self-consistent marked-PPP law at $\rho = 1$.
- **Section III-C.3, Eq. (30) (sparse-deployment derivative)** (`WiOpt.2023-v1.tex:478–484`):
  Writing $c = \eta e^{-\theta r^\alpha / \rho} > 0$, Eq. (29) gives
  $\bar{\Delta}(A) = \frac{A + 1}{2} + \frac{(A - 1)/2 + 1/c}{1 + A c}$. By the quotient rule,
  $$\frac{\partial \bar{\Delta}}{\partial A} = \frac{c + 2 A c + A^2 c^2}{2 (1 + A c)^2} > 0,$$
  whereas Eq. (30) omits the square on $(1 + A c)^2$ and prints $A c$ in place of $c + 2 A c$.
  `Papers.arxiv_2306_09787.hasDerivAt_sparseAverageAoI` and
  `Papers.arxiv_2306_09787.deriv_sparseAverageAoI_pos` prove the exact derivative and strict
  positivity for all $A \ge 0$ and $\eta > 0$, and
  `Papers.arxiv_2306_09787.sparseAverageAoI_deriv_ne_paperPrintedSparseDeriv` proves the
  counterexample on genuine intended-domain parameters ($r = 1, \alpha = 4, \theta = 1, \rho = 1,
  A = 1, \eta = 1$).

## Source & Attribution

- **Title**: *Analysis of the Age of Information in Age-Threshold Slotted ALOHA*
- **Author(s)**: Howard H. Yang, Nikolaos Pappas, Tony Q. S. Quek, Martin Haenggi
- **Copyright**: Copyright © 2023 Howard H. Yang, Nikolaos Pappas, Tony Q. S. Quek, Martin Haenggi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.09787 (`arXiv:2306.09787v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, and corollaries are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
external `megatheorem` axioms.

- **Formalized scope**:
  - **Section II (System Model, Eqs. 1–5)**: spatial layout on $\mathbb{R}^2$
    (`EuclideanSpace ℝ (Fin 2)`), discrete-time AoI recursion (`ageEvolution`, `tsaCycleAge`, Fig. 1),
    finite-horizon and asymptotic time averages (`finiteHorizonAverageAoI`, `timeAverageAoI`),
    spatial/Palm network averages (`diskSpatialAverageAoI`, `networkSpatialAverageAoI`,
    `networkAverageAoI`), and fundamental lower bound $(A + 1) / 2$.
  - **Section III-A & Appendix A (Lemma 1, Eqs. 6–8, 34–40)**: typical-link SINR (`typicalSINR`),
    conditional transmission success probability (`condTxSuccessProb`), renewal cycle duration
    $J_k = A + \sum_{n=1}^N I_n$ and cycle AoI area $L_k = J_k(J_k+1)/2$, almost-sure
    renewal-reward strong laws (`ae_tendsto_completedRenewalReward_div`,
    `ae_tendsto_sandwiched_renewalReward_div`), geometric-measure and Wald first/second moments,
    **Lemma 1** (`lemma1_conditionalAverageAoI_of_renewal`,
    `lemma1_timeAverageAoI_eq_conditionalAverageAoI`), and `exists_lemma1_renewal_witness`.
  - **Section III-B & Appendices B–C (Lemmas 2–3, Theorem 1, Corollary 1, Eqs. 9–19, 41–46)**:
    Rayleigh fading and Bernoulli thinning (`lemma2_condSuccessProb_of_indep`,
    `lemma2_condSuccessProb_infinite`, `exists_lemma2_witness`, `exists_lemma2_infinite_witness`),
    marked-PPP service rate `markedPPPServiceRate`, active-stage fraction and **Lemma 3**
    (`ae_tendsto_active_attempts_eq_conditionalActiveProb`, `lemma3_conditionalActiveProb`), 2D polar
    and Beta integrals (`RadialIntegrals.lean`), marked-PPP exponential functional and complex
    characteristic functional (`PoissonExponentialFunctional.lean` and `PoissonMoments.lean`),
    complete Gil-Pelaez inversion (`GilPelaez.lean`), **Theorem 1** (`theorem1_markedPPPServiceRate_cdf`,
    `theorem1_markedPPPServiceRate_cdf_of_hasLaw`, and Eq. 12 counterexample
    `theorem1_ge_cdf_ne_gilPelaezLimit`), and **Corollary 1**
    (`corollary1_markedPPP_covProb_tendsto`, `corollary1_markedPPP_covProb_le_jensen`,
    `covProb_zero_threshold`, `covProb_large_threshold_fixedPoint_iff`).
  - **Section III-C & Section IV (Theorem 2, Eqs. 20–33, Benchmark Parameters)**: both the
    mean-field Eq. (20) expression (`tsaAverageAoI`) and the exact marked-PPP average AoI
    (`exactTSAAverageAoI`, `theorem2_markedPPP_exactTSAAverageAoI`), strict Jensen gap
    (`tsaAverageAoI_lt_exactTSAAverageAoI_of_markedPPP`,
    `theorem2_tsaAverageAoI_ne_exactTSAAverageAoI_witness`), all five operating-regime special cases
    for both formulas (including `aggressive_updating_exactTSAAverageAoI_gt_bound`, repaired Eq. 30
    derivative + `sparseAverageAoI_deriv_ne_paperPrintedSparseDeriv`, and `exists_optimal_noThreshold_eta`),
    and concrete Section IV marked-PPP verification (`section4_benchmark_nonvacuity`,
    `section4_markedPPP_nonvacuity`). The Monte Carlo simulation curves in Figs. 2–6 are empirical
    plots of Eqs. (12)–(33).

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Key Declarations |
|---|---|---|
| Section II & III-A, III-B Lemma 3, Appendices A–B (Eqs. 1–5, 8, 10–11, 16, 34–42) | `Papers/arxiv_2306_09787/RenewalAoI.lean` | `ageEvolution`, `timeAverageAoI`, `networkAverageAoI`, `tsaCycleAge`, `ae_tendsto_completedRenewalReward_div`, `integral_cycleDuration_of_indep`, `integral_sq_cycleDuration_of_indep`, `lemma1_conditionalAverageAoI_of_renewal`, `lemma1_timeAverageAoI_eq_conditionalAverageAoI`, `conditionalActiveProb`, `lemma3_conditionalActiveProb`, `ae_tendsto_active_attempts_eq_conditionalActiveProb`, `unconditionedActiveProb`, `exists_lemma1_renewal_witness` |
| Section III-A & III-B Lemma 2 (Eqs. 6–7, 9) | `Papers/arxiv_2306_09787/ConditionalSINR.lean` | `typicalSINR`, `condTxSuccessProb`, `interfererFactor`, `condSuccessProbProduct`, `lemma2_condSuccessProb_of_indep`, `lemma2_condSuccessProb_infinite`, `exists_lemma2_witness`, `exists_lemma2_infinite_witness`, `markedPPPServiceRate`, `markedPPPServiceRate_sum_dirac_eq_condTxSuccessProb` |
| Appendix C Eq. (46) (Gil-Pelaez inversion) | `Papers/arxiv_2306_09787/GilPelaez.lean` | `tendsto_gilPelaez_symm_of_probMeasure`, `gilPelaez_probMeasure_eq_midpoint`, `gilPelaez_probMeasure_eq_Iio`, `tendsto_gilPelaez_symm_posRV`, `gilPelaez_posRV_eq_midpoint`, `gilPelaez_posRV_eq_lt` |
| Section III-B Eq. (13) & Appendix C Eqs. (43–45) (2D polar & Beta integrals) | `Papers/arxiv_2306_09787/RadialIntegrals.lean` | `pathLossRatio`, `omegaDelta`, `omegaDelta_eq_mul_Gamma`, `radial_beta_integral_eq_choose_mul_omegaDelta`, `lintegral_radial_euclideanTwo`, `integral_planar_comp_pow_div`, `integral_one_sub_interfererFactor_pow`, `integral_one_sub_interfererFactor_cpow_I_mul`, `integral_inv_interfererFactor_sub_one` |
| Poisson Random Measure Exponential Functional (`PaperLib`) | `PaperLib/Probability/RandomMeasure/PoissonExponentialFunctional.lean` | `ae_lintegral_lt_top`, `integral_cexp_neg_I_mul_lintegral`, `lintegral_erealExp_lintegral`, `integrable_exp_lintegral`, `integral_exp_lintegral`, `unit_dirac_exponential_moments` |
| Appendix C Eqs. (43–45) (Marked-PPP moments) | `Papers/arxiv_2306_09787/PoissonMoments.lean` | `activeProbMoment`, `serviceRateMoment`, `serviceRateImagMoment`, `exactNegMomentFactor`, `integral_markedPPPServiceRate_pow_eq_serviceRateMoment`, `not_ae_eq_const_markedPPPServiceRate`, `integral_markedPPPServiceRate_cpow_I_mul`, `integrable_inv_markedPPPServiceRate`, `integral_inv_markedPPPServiceRate`, `exists_markedPPP_witness` |
| Section III-B Theorem 1 & Corollary 1 (Eqs. 12–19, 43–46) | `Papers/arxiv_2306_09787/MetaDistribution.lean` | `poisson_pgfl_laplaceFunctional`, `serviceRateMoment_eq_of_radial_integral`, `serviceRateCDFRHS`, `sinrMetaDistribution`, `theorem1_tendsto_symm_markedPPPServiceRate`, `theorem1_markedPPPServiceRate_cdf`, `theorem1_markedPPPServiceRate_cdf_of_hasLaw`, `theorem1_ge_cdf_ne_gilPelaezLimit`, `interferenceLimitedSuccessProb`, `corollary1_markedPPP_covProb_tendsto`, `corollary1_markedPPP_covProb_le_jensen`, `covProb_zero_threshold`, `covProb_large_threshold_fixedPoint_iff`, `exists_metaDistribution_witness` |
| Section III-C Mean-Field Theorem 2, Special Cases 1–5 & Section IV (Eqs. 20–33) | `Papers/arxiv_2306_09787/AverageAoI.lean` | `integral_conditionalAverageAoI_eq`, `tsum_neg_one_choose_mul_choose_delta_sub_one`, `tsaAverageAoI`, `theorem2_tsaAverageAoI`, `tendsto_activeProb_div_eta_nhdsGT_zero`, `tendsto_tsaAverageAoI_nhdsGT_zero`, `aggressive_updating_one_sub_activeProb_bounds`, `aggressive_updating_tsaAverageAoI_lt`, `sparseAverageAoI`, `hasDerivAt_sparseAverageAoI`, `deriv_sparseAverageAoI_pos`, `sparseAverageAoI_deriv_ne_paperPrintedSparseDeriv`, `noThresholdAverageAoI`, `tendsto_noThresholdAverageAoI_nhdsLT_one`, `deriv_noThresholdAverageAoI_eq_zero_iff`, `tendsto_tsaAverageAoI_div_threshold_atTop`, `section4_benchmark_nonvacuity` |
| Section III-C Exact Marked-PPP Theorem 2, Discrepancy & Special Cases 1–5 | `Papers/arxiv_2306_09787/ExactAverageAoI.lean` | `exactTSAAverageAoI`, `exactNegMomentFactor_eq_tsum_multichoose`, `theorem2_markedPPP_networkAverageAoI`, `theorem2_markedPPP_exactTSAAverageAoI`, `tsaAverageAoI_le_exactTSAAverageAoI`, `tsaAverageAoI_lt_exactTSAAverageAoI_of_markedPPP`, `theorem2_tsaAverageAoI_ne_exactTSAAverageAoI_witness`, `tendsto_exactTSAAverageAoI_nhdsGT_zero`, `aggressive_updating_exactTSAAverageAoI_gt_bound`, `exactTSAAverageAoI_zero_density_eq_sparseAverageAoI`, `tendsto_exactTSAAverageAoI_nhds_zero_density`, `exactTSAAverageAoI_zero_threshold`, `exists_optimal_noThreshold_eta`, `tendsto_exactTSAAverageAoI_div_threshold_atTop`, `section4_markedPPP_nonvacuity` |
