# Type I–Type II Mixture Censoring Scheme for Lifetime Data Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. K. Anakha and V. M. Chacko, *Type I-Type II Mixture Censoring Scheme for
Lifetime Data Analysis* (`arXiv:2308.11660v1`), verified under standard Lean axioms.

## Formalization Notes

The notes below record four mathematical statement discrepancies identified while formalizing
`arXiv:2308.11660v1` (*Type I-Type II Mixture Censoring Scheme for Lifetime Data Analysis* by
K. K. Anakha and V. M. Chacko), together with their formal counterexamples and amended statements.

---

### 1. Unconditioned Binomial Formula for the Number of Observed Failures $K$ (`mixture.tex:153-160`)

- **Source location**: Section 3 (*Expected Duration of Experiment*), unnumbered displayed equations
  at `mixture.tex:153-160` (`arXiv:2308.11660v1`).
- **Source statement**: For $m \le r \le n$, the distribution and expectation of the number of
  observed failures $K$ are written as
  $$P(K = r) = \binom{n}{r} F(T^*; \theta)^r (1 - F(T^*; \theta))^{n - r}, \qquad
  E[K] = \sum_{r=m}^n r \binom{n}{r} F(T^*; \theta)^r (1 - F(T^*; \theta))^{n - r}.$$
- **Mathematical note**:
  1. For any fixed threshold probability $p = F(t; \theta) \in (0, 1)$ and effective sample size
     $m \ge 1$, the unconditioned binomial weights $\binom{n}{r} p^r (1 - p)^{n - r}$ sum over
     $m \le r \le n$ to $1 - \sum_{r=0}^{m-1} \binom{n}{r} p^r (1 - p)^{n - r} < 1$, because the
     positive lower-tail terms $0 \le r < m$ are omitted without conditioning. Moreover, on an actual
     random sample with $T^*$ random, taking expectations of those unconditioned weights still fails
     to normalize to $1$ and differs from $E[K]$.
  2. Under the T1–T2 mixture censoring scheme, the experiment runs until the $m$-th failure
     $X_{m:n} = x$ and then continues for supplementary time $S$, so at least $m$ failures are
     observed by construction. Conditional on $X_{m:n} = x$, each of the remaining $n - m$ lifetimes
     is independent and left-truncated at $x$, failing in $(x, x + S]$ with conditional probability
     $q(x, S) = \frac{F(x + S) - F(x)}{1 - F(x)}$. Thus $K - m \mid (X_{m:n} = x)$ follows a
     $\mathrm{Binomial}(n - m, q(x, S))$ distribution on $r \in \{m, \dots, n\}$, which sums to $1$
     and has conditional expectation $E[K \mid X_{m:n} = x] = m + (n - m) q(x, S)$.
- **Formal counterexamples and amended statements**:
  - `Papers.arxiv_2308_11660.sum_paperFailureMass_lt_one`
    (`Papers/arxiv_2308_11660/FailureCountDistribution.lean`): proves that for $1 \le m$ and
    $0 < p < 1$, $\sum_{r=m}^n \binom{n}{r} p^r (1 - p)^{n - r} < 1$.
  - `Papers.arxiv_2308_11660.integral_sum_paperFailureMass_fin2_eq_half` and
    `Papers.arxiv_2308_11660.integral_paperExpectedFailures_fin2_ne_integral_observedFailureCount`
    (`Papers/arxiv_2308_11660/FailureCountDistribution.lean`): prove on i.i.d.
    `weibullRateMeasure 1 1` lifetimes of $N = 2$ units with $m = 1$ (0-indexed `0 : Fin 2`) and
    $S = 0$ that $\mathbb{E}[\sum_{r=1}^2 \mathrm{paperFailureMass}\ 2\ r\ F(T^*)] = 1 / 2 < 1$ and
    $\mathbb{E}[\mathrm{paperExpectedFailures}\ 2\ 1\ F(T^*)] = 2 / 3 \ne 1 = \mathbb{E}[K]$.
  - `Papers.arxiv_2308_11660.sum_condAdditionalFailureMass_eq_one`,
    `Papers.arxiv_2308_11660.condExpectedFailures_eq`, and
    `Papers.arxiv_2308_11660.measureReal_threshold_and_observedFailureCount_eq_integral`
    (`Papers/arxiv_2308_11660/FailureCountDistribution.lean`): prove that the conditional binomial
    weights sum to $1$ with expectation $m + (n - m) q$, and establish the exact sample-level
    joint probability integral over $(X_{m:n}, K)$ for i.i.d. lifetimes.

---

### 2. Factored Tail-Integral Formula for the Expected Duration $E[T^*]$ (`mixture.tex:171-176`)

- **Source location**: Section 3 (*Expected Duration of Experiment*), unnumbered displayed derivation
  at `mixture.tex:171-176` (`arXiv:2308.11660v1`).
- **Source statement**: The tail-integral derivation writes
  $$\begin{aligned}
  E[T^*] &= \int_0^\infty P(\min\{X_{n:n}, X_{m:n} + S\} \ge x)\,dx \\
  &= \int_0^\infty P(X_{n:n} \ge x) P(X_{m:n} + S \ge x)\,dx \\
  &= \int_0^\infty (1 - F_{n:n}(x; \theta))(1 - F_{m:n}(x + S))\,dx.
  \end{aligned}$$
- **Mathematical note**:
  1. The order statistics $X_{n:n}$ and $X_{m:n}$ belong to the same sample and are not independent,
     so $P(X_{n:n} \ge x \wedge X_{m:n} + S \ge x)$ does not factor into
     $P(X_{n:n} \ge x) P(X_{m:n} + S \ge x)$.
  2. In the final line, $P(X_{m:n} + S \ge x) = P(X_{m:n} \ge x - S) = 1 - F_{m:n}(x - S)$ rather
     than $1 - F_{m:n}(x + S)$. Both the factored intermediate integral (`mixture.tex:174`) and the
     final `+ S` integral (`mixture.tex:175`) disagree with $E[T^*]$ even under strict mixing
     ($m < n$, $S > 0$).
- **Formal counterexamples and amended statements**:
  - `Papers.arxiv_2308_11660.paperFactoredDurationIntegral_fin2_ne_expectedDuration` and
    `Papers.arxiv_2308_11660.paperFactoredDurationLine174_fin2_ne_expectedDuration`
    (`Papers/arxiv_2308_11660/ExpectedDuration.lean`): prove on i.i.d. `weibullRateMeasure 1 1`
    ($\gamma = 1, \delta = 1$) lifetimes for $N = 2, m = 1$ (0-indexed `0 : Fin 2`), $S = 1$ that
    the true expected duration is $3 / 2 - e^{-1}$, whereas the `mixture.tex:175` integral evaluates
    to $(5 / 12) e^{-2}$ and the `mixture.tex:174` integral evaluates to
    $3 / 2 - (4 / 3) e^{-1} + (1 / 4) e^{-2}$.
  - `Papers.arxiv_2308_11660.expectedDuration_eq_lintegral_tail`,
    `Papers.arxiv_2308_11660.expectedDuration_eq_integral_tail`,
    `Papers.arxiv_2308_11660.expectedDuration_eq_add_restrict`, and
    `Papers.arxiv_2308_11660.expectedDuration_eq_cond_mul_prob`
    (`Papers/arxiv_2308_11660/ExpectedDuration.lean`): prove the exact joint tail-integral
    representation $\int_0^\infty P(X_{n:n} \ge x \wedge X_{m:n} + S \ge x)\,dx$ (`mixture.tex:173`)
    and the two-regime conditional decomposition (`mixture.tex:164-166`).

---

### 3. Fixed-`r` Section 4 Fisher Entry $I_{22}$ vs. Random-Stopping Expected Information (`mixture.tex:208-223`)

- **Source location**: Section 4 (*Fisher Information*), displayed matrix and entry formulas at
  `mixture.tex:208-223` (`arXiv:2308.11660v1`).
- **Source statement**: Section 4 defines the Fisher information matrix entries $I_{ij}$ using the
  sum $\sum_{i=1}^r f_{i:n}(t; \gamma, \delta)$ over a fixed integer count $r$, giving
  $I_{22}(\gamma, \delta) = r / \delta^2$.
- **Mathematical note**:
  For the T1–T2 censored Weibull log-likelihood $\ell(\gamma, \delta)$, differentiating twice with
  respect to $\delta > 0$ gives $-\partial^2_\delta \ell(\gamma, \delta) = K / \delta^2$, where $K$
  is the random number of observed failures (`observedFailureCount`). Taking expectations under
  the T1–T2 sampling distribution yields $-E[\partial^2_\delta \ell] = E[K] / \delta^2$, which
  disagrees with the fixed-$r$ expression $r / \delta^2$ whenever $S > 0$ makes $E[K]$ non-integer.
- **Formal counterexample and exact representations**:
  - `Papers.arxiv_2308_11660.expectedNegSecondDerivDelta_fin2_ne_weibullFisherI22`
    (`Papers/arxiv_2308_11660/FisherInformation.lean`): proves on 2 i.i.d. `weibullRateMeasure 1 1`
    lifetimes with $m = 1$ (0-indexed `0 : Fin 2`) and $S = 1$ at $(\gamma, \delta) = (1, 1)$ that
    $-E[\partial^2_\delta \ell] = E[K] = 2 - e^{-1} \in (1, 2)$, which is not equal to
    `weibullFisherI22 2 r 1 1` for any $r \in \mathbb{N}$.
  - `Papers.arxiv_2308_11660.weibullFisherI22_eq`,
    `Papers.arxiv_2308_11660.weibullCensoredFisherMatrix`, and
    `Papers.arxiv_2308_11660.posDef_weibullCensoredFisherMatrix`
    (`Papers/arxiv_2308_11660/FisherInformation.lean`): formalize the exact Section 4 fixed-$r$
    integrals, their hazard-derivative identities, and positive definiteness for $1 \le r \le n$.

---

### 4. Argument-Order Sign Convention in LINEX Loss vs. LINEX Bayes Estimator (`mixture.tex:301-308`)

- **Source location**: Section 6 (*Bayes Estimation*), Equations (10) and (11) at
  `mixture.tex:301-308` (`arXiv:2308.11660v1`).
- **Source statement**: Equation (10) defines the LINEX loss function as
  $$L_{LL}\big(g(\theta), \hat{g}(\theta)\big) =
  e^{d(g(\theta) - \hat{g}(\theta))} - d\big(g(\theta) - \hat{g}(\theta)\big) - 1, \quad d \ne 0,$$
  and Equation (11) states that the corresponding Bayes estimator is
  $$\hat{\theta}_{LL} = -\frac{1}{d}\log\left\{E_\theta\left(e^{-d\theta}\right)\right\}.$$
- **Mathematical note**:
  The Bayes estimator in Equation (11), $\hat{\theta}_{LL} = -\frac{1}{d}\log E_\theta[e^{-d\theta}]$,
  is the unique minimizer of posterior risk under the standard LINEX loss convention written in terms
  of the estimation error $\Delta = \hat{g}(\theta) - g(\theta)$, namely
  $L(\theta, \hat{\theta}) = e^{d(\hat{\theta} - \theta)} - d(\hat{\theta} - \theta) - 1$
  (`ProbabilityTheory.linexLoss d`). When the argument difference is written as
  $g(\theta) - \hat{g}(\theta)$ as in Equation (10) (which equals
  `ProbabilityTheory.linexLoss (-d)`), differentiating $E_\theta[e^{d(\theta - \hat{\theta})} -
  d(\theta - \hat{\theta}) - 1]$ with respect to $\hat{\theta}$ yields the unique minimizer
  $+\frac{1}{d}\log E_\theta[e^{d\theta}]$ (`ProbabilityTheory.linexBayesEst μ (-d)`).
- **Formal counterexample and amended statements**:
  - `Papers.arxiv_2308_11660.linexBayesEst_ne_paperLinexLoss_minimizer`
    (`Papers/arxiv_2308_11660/BayesianInference.lean`): proves on the $w = 1$ conditional posterior
    $\mu = \mathrm{weibullCondPosteriorDeltaMeasure}\ 1\ 1\ (\mathrm{fun}\ \_\ \mapsto 1)\ 1\ 1\ 1\ 1
    = \mathrm{Gamma}(2, 2)$ at $d = 1$ that the Eq. (11) estimator equals $2 \log(3 / 2)$, whereas
    the unique minimizer for Eq. (10) (`paperLinexLoss 1`) equals $2 \log 2 \ne 2 \log(3 / 2)$ and
    achieves strictly lower posterior risk.
  - `Papers.arxiv_2308_11660.linexBayesEst_eq_neg_one_div_mul_log`,
    `Papers.arxiv_2308_11660.linexBayesEst_weibullCondPosteriorDeltaMeasure`,
    `Papers.arxiv_2308_11660.linexRisk_condDelta_ge_linexBayesEst`, and
    `Papers.arxiv_2308_11660.paperLinexLoss_risk_ge_linexBayesEst_neg`
    (`Papers/arxiv_2308_11660/BayesianInference.lean`): prove global Bayes optimality of
    $-\frac{1}{d}\log E_\theta[e^{-d\theta}]$ under `ProbabilityTheory.linexLoss d` and of
    $+\frac{1}{d}\log E_\theta[e^{d\theta}]$ under `paperLinexLoss d` on both the joint and
    conditional Weibull posteriors.

## Source & Attribution

- **Title**: *Type I-Type II Mixture Censoring Scheme for Lifetime Data Analysis*
- **Author(s)**: K. K. Anakha, V. M. Chacko
- **Copyright**: Copyright © 2023 K. K. Anakha, V. M. Chacko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.11660 (`arXiv:2308.11660v1`); DOI: https://doi.org/10.1080/03610918.2025.2531153; arXiv stat.ME (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, likelihood and posterior derivations, score and fixed-point
characterizations, Fisher information representations, Bayes risk optimality theorems,
Metropolis–Hastings-within-Gibbs Markov kernels, empirical HPD credible intervals, and lemmas in
Sections 1–6 of `arXiv:2308.11660v1` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Four mathematical discrepancies identified in
the source manuscript (in §§3, 4, and 6) are formally counterexampled and accompanied by repaired
statements in the Lean modules and `## Formalization Notes`. Sections 7 and 8 consist of
empirical Monte Carlo simulation tables in R and a numerical real-data illustration on March
precipitation readings (`density.pdf`, `ecdf.pdf`, `ppplot.pdf`, `qqplot2.pdf`) and contain no
additional mathematical theorems.

The formalization is stated directly on shared canonical carriers:
- `TauCeti.orderStatistic` (`TauCeti.Data.Fin.Tuple.OrderStatistic`) for sample order statistics
  $X_{1:n} \le \dots \le X_{n:n}$,
- `ProbabilityTheory.orderStatMarginalPDFReal` (`PaperLib.Probability.Density.OrderStatistic`)
  for the general Lebesgue marginal density of $k$-th order statistics,
- `TauCeti.Probability.weibullMeasure`, `TauCeti.Probability.weibullPDFReal`, and
  `TauCeti.Probability.weibullPDFReal_div_one_sub_cdf`
  (`TauCeti.Probability.Distributions.Weibull.{Basic,Scaling,Hazard}`) for the Weibull distribution,
- `ProbabilityTheory.cdf` and `ProbabilityTheory.survivalFun`
  (`Mathlib.Probability.CDF`, `PaperLib.Statistics.Survival.Defs`) for cumulative distribution
  and survival functions,
- `ProbabilityTheory.measureReal_threshold_and_sum_upperOrderStats_eq_integral`
  (`PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration`) and
  `TauCeti.Probability.hasLaw_card_filter_mem_pi`
  (`TauCeti.Probability.Distributions.PoissonBinomial.Count`) for conditional binomial failure
  counts given $X_{m:n}$,
- `ProbabilityTheory.gammaMeasure` and `ProbabilityTheory.gammaPDFReal`
  (`Mathlib.Probability.Distributions.Gamma`) for Gamma priors and the conditional posterior of
  $\delta$,
- `ProbabilityTheory.genQuadLoss`, `ProbabilityTheory.genQuadBayesEst`,
  `ProbabilityTheory.linexLoss`, `ProbabilityTheory.linexBayesEst`, and
  `ProbabilityTheory.linexRisk` (`PaperLib.Statistics.Bayesian.LossFunctions`) for squared-error
  and LINEX Bayesian decision theory,
- `ProbabilityTheory.normalizedDensityMeasure`, `ProbabilityTheory.mhKernel`,
  `ProbabilityTheory.acceptRejectStep`, `ProbabilityTheory.acceptRejectKernel`,
  `ProbabilityTheory.kernelScan`, `ProbabilityTheory.IsCredibleSet`, and
  `TauCeti.Probability.empiricalMeasureOfFintype`
  (`PaperLib.Probability.MonteCarlo.{MetropolisHastings,BlockGibbs}`,
  `PaperLib.Statistics.Bayesian.CredibleConfidence`,
  `TauCeti.Probability.Process.EmpiricalMeasure`) for normalized posteriors, the
  Metropolis–Hastings-within-Gibbs algorithm, and empirical HPD credible intervals.

## Section-to-Module Mapping

| Paper Section (`mixture.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| §1–§2: Model Description & Weibull Likelihood (`mixture.tex:86-148`, Eqs. (1)–(2)) | `Papers/arxiv_2308_11660/ModelAndDuration.lean` | `t1t2StoppingTime`, `t1t2StoppingTime_zero`, `t1t2StoppingTime_last`, `observedFailureCount`, `le_observedFailureCount`, `observedFailureCount_le`, `observedOrderStats`, `censoredLikelihood_observedOrderStats_case_one`, `censoredLikelihood_observedOrderStats_case_two`, `weibullRateMeasure`, `weibullRatePDFReal`, `cdf_weibullRateMeasure_eq`, `weibullCensoredLikelihood`, `weibullCensoredLogLikelihood`, `log_weibullCensoredLikelihood_eq` |
| §3: Failure Count Distribution (`mixture.tex:153-160`) | `Papers/arxiv_2308_11660/FailureCountDistribution.lean` | `paperFailureMass`, `paperExpectedFailures`, `sum_paperFailureMass_lt_one`, `integral_sum_paperFailureMass_fin2_eq_half`, `integral_paperExpectedFailures_fin2_ne_integral_observedFailureCount`, `condAdditionalFailureMass`, `sum_condAdditionalFailureMass_eq_one`, `condExpectedFailures_eq`, `measureReal_threshold_and_observedFailureCount_eq_integral` |
| §3: Expected Duration, Lemma 1 & Lemma 2 (`mixture.tex:161-201`) | `Papers/arxiv_2308_11660/ExpectedDuration.lean` | `expectedDuration_eq_add_restrict`, `expectedDuration_eq_cond_mul_prob`, `expectedDuration_eq_lintegral_tail`, `expectedDuration_eq_integral_tail`, `paperFactoredDurationIntegral_fin2_ne_expectedDuration`, `paperFactoredDurationLine174_fin2_ne_expectedDuration`, `expectedObservedFailureCount_const_mul`, `expectedObservedFailureCount_weibull_scale`, `cdf_weibullRateMeasure_scale`, `expectedDuration_const_mul`, `expectedDuration_const_mul_eq_cond_mul_prob` |
| §5: Maximum Likelihood Estimation (`mixture.tex:227-267`, Eqs. (3)–(6)) | `Papers/arxiv_2308_11660/MaximumLikelihood.lean` | `weibullP`, `weibullQ`, `weibullR`, `hasDerivAt_weibullQ`, `hasDerivAt_weibullCensoredLogLikelihood_gamma`, `hasDerivAt_weibullCensoredLogLikelihood_delta`, `weibullProfileDelta`, `weibullFixedPointGamma`, `weibullProfileLogLikelihood`, `weibullCensoredLogLikelihood_le_profileDelta`, `weibullProfileDelta_mul_weibullP_sub_sum_log_pos`, `mleScoreEquations_iff_fixedPoint_of_nonconst`, `strictConcaveOn_weibullProfileLogLikelihood`, `mleScoreEquations_unique`, `mleScoreEquations_strictGlobalMax` |
| §4: Fisher Information (`mixture.tex:205-224`) | `Papers/arxiv_2308_11660/FisherInformation.lean` | `weibullRateHazard`, `weibullRatePDFReal_div_survivalFun_eq`, `hasDerivAt_log_weibullRateHazard_gamma`, `hasDerivAt_log_weibullRateHazard_delta`, `weibullOrderStatPDF`, `weibullOrderStatPDF_eq_orderStatMarginalPDFReal`, `map_orderStatistic_pi_weibullRateMeasure_eq_withDensity`, `sum_weibullOrderStatPDF_eq`, `weibullFisherI11`, `weibullFisherI12`, `weibullFisherI21`, `weibullFisherI22`, `weibullCensoredFisherMatrix`, `weibullFisherI22_eq`, `posSemidef_weibullCensoredFisherMatrix`, `posDef_weibullCensoredFisherMatrix`, `expectedNegSecondDerivDelta_fin2_ne_weibullFisherI22` |
| §6: Joint Posterior Distribution (`mixture.tex:269-293`, Eqs. (7)–(8)) | `Papers/arxiv_2308_11660/PosteriorDistributions.lean` | `gammaPriorKernel`, `weibullJointPriorKernel`, `weibullJointPosteriorKernel`, `weibullCensoredLikelihood_mul_jointPriorKernel_eq`, `weibullJointPosteriorMeasure`, `isProbabilityMeasure_weibullJointPosteriorMeasure`, `weibullJointPosteriorMeasure_eq_bayes_prior`, `integrable_fst_weibullJointPosteriorMeasure`, `integrable_snd_weibullJointPosteriorMeasure`, `integrable_exp_mul_fst_weibullJointPosteriorMeasure`, `integrable_exp_mul_snd_weibullJointPosteriorMeasure` |
| §6: Conditional Posteriors & Bayes Estimators (`mixture.tex:295-320`, Eqs. (9)–(13); Eq. (8) disintegrations) | `Papers/arxiv_2308_11660/BayesianInference.lean` | `weibullCondPosteriorGammaKernel`, `weibullCondPosteriorGammaMeasure`, `isProbabilityMeasure_weibullCondPosteriorGammaMeasure`, `weibullCondPosteriorDeltaMeasure`, `weibullCondPosteriorDeltaPDF`, `weibullJointPosteriorKernel_div_integral_eq_gammaPDFReal`, `weibullJointPosteriorMeasure_compProd_condDelta`, `weibullJointPosteriorMeasure_compProd_condGamma`, `squaredErrorRisk_ge_posteriorMean`, `squaredErrorRisk_condDelta_ge_closedForm`, `linexBayesEst_eq_neg_one_div_mul_log`, `linexBayesEst_weibullCondPosteriorDeltaMeasure`, `paperLinexLoss_risk_ge_linexBayesEst_neg`, `linexBayesEst_ne_paperLinexLoss_minimizer` |
| §6.1: M–H Algorithm, Burn-in & HPD Credible Intervals (`mixture.tex:321-332`) | `Papers/arxiv_2308_11660/MetropolisHastings.lean` | `truncNormalProposal`, `truncNormalProposalKernel`, `isMarkovKernel_truncNormalProposalKernel`, `mhAcceptanceProb`, `mhAcceptanceProb_detailed_balance`, `weibullGammaMHKernel`, `isReversible_weibullGammaMHKernel`, `weibullGammaUpdateKernel`, `weibullDeltaUpdateKernel`, `weibullMHGibbsKernel`, `weibullMHGibbsSweeps`, `invariant_weibullMHGibbsSweeps`, `postBurnInSample`, `postBurnInOrderStat`, `postBurnInEmpiricalMeasure`, `empiricalHPDInterval`, `isCredibleSet_empiricalHPDInterval`, `empiricalHPDInterval_min_width` |
