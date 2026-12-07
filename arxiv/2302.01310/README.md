# Knowledge Gradient for Multi-Objective Bayesian Optimization with Decoupled Evaluations

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Knowledge Gradient for Multi-Objective Bayesian Optimization with Decoupled Evaluations*
- **Author(s)**: Jack M. Buckingham, Sebastian Rojas Gonzalez, Juergen Branke
- **Copyright**: Copyright © 2023 Jack M. Buckingham, Sebastian Rojas Gonzalez, Juergen Branke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.01310 (`arXiv:2302.01310v3`); DOI: https://doi.org/10.1007/978-981-96-3538-2_9; EMO LNCS 15513 (2025) 117-132
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical model, acquisition functions, convergence analysis, and asymptotic consistency theory of *Knowledge Gradient for Multi-Objective Bayesian Optimization with Decoupled Evaluations* (`arXiv:2302.01310v3`). All declarations in `Papers/arxiv-2302.01310/` live in `namespace Papers.arxiv_2302_01310` and are verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems.

The empirical benchmark study and runtime experiments in Section 5 (and algorithmic implementation details such as L-BFGS-B optimization and Sobol quasi-Monte Carlo sampling heuristics) are outside the scope of mathematical theorem proving; all definitions, formulas, remarks, lemmas, propositions, corollaries, and main consistency theorems from Sections 2–3 and Appendix A of the compiled paper are formalized faithfully.

One minor discrepancy in the source definition of the filtration $\mathcal{F}_n$ in Appendix A.1 (`appendix.tex` line 28, which includes the unobserved noise terms $\varepsilon_{j, m_j}$ in $\mathcal{F}_n$) is documented with a compiling Lean counterexample and exact repair in [Formalization Notes](#formalization-notes) and [`ErrataCounterexamples.lean`](Papers/arxiv_2302_01310/ErrataCounterexamples.lean).

## Module Map and Paper Correspondence

| Paper Reference (`arXiv:2302.01310v3`) | Lean Module | Key Declarations (`Papers.arxiv_2302_01310`) |
| --- | --- | --- |
| Sec. 2.1–2.2, App. A.1 (`eq:conditioning-gp`, `eq:app-obs-model`, filtration $\mathcal{F}_n$) | [`Model.lean`](Papers/arxiv_2302_01310/Model.lean) | `linearScalarize`, `maxScalarized`, `Hist`, `histVal`, `obsFiltration`, `postMean`, `postCov`, `postMeanCont`, `postCovCont`, `isCondMeanCov_post`, `condDistrib_nextObs_ae_eq`, `condExp_postMean_ae_eq`, `condExp_postCov_ae_eq` |
| Sec. 2.3, Sec. 3.1–3.4, App. A.1 (`eq:mokg`–`eq:mokg-costs`, `eq:mokg-discrete`–`eq:mokg-e-discrete`, `eq:bayes-regret`, `eq:app-cmokg`, `eq:app-quasi-sur`, `defn:app-resid-uncert`) | [`Acquisitions.lean`](Papers/arxiv_2302_01310/Acquisitions.lean) | `mokgOf`, `kgOf`, `cmokgOf`, `mokgExpOf`, `cmokgExpOf`, `residUncertOf`, `cmokgAt`, `cmokgExpAt`, `supCmokgAt`, `supCmokgExpAt`, `residUncertAt`, `residUncertExpAt`, `mokgDiscreteOf`, `cmokgDiscreteOf`, `cmokgDiscreteQmcOf`, `r2Metric`, `recUtility`, `bayesRegret`, `IsRecMaximizer`, `IsQuasiSurRandom`, `IsQuasiSurExpectation` |
| Sec. 3.3, App. A.2: Deterministic GP-measure bounds, `thm:cmokg-nonneg` / `thm:app-cmokg-nonneg` | [`AcquisitionBounds.lean`](Papers/arxiv_2302_01310/AcquisitionBounds.lean) | `residUncertOf_nonneg`, `mokgOf_le_residUncertOf`, `abs_mokgOf_sub_le`, `abs_cmokgOf_sub_le`, `abs_residUncertOf_sub_le`, `mokgOf_nonneg`, `cmokgOf_nonneg`, `cmokgExpOf_nonneg`, `cmokgAt_nonneg`, `cmokgExpAt_nonneg` |
| App. A.2: Well-definedness lemma (`appendix.tex:74-97`), Remark (`eq:app-anxn-1`, `eq:app-anxn-2`), Lemmas `thm:app-hn-bigger-than-cmokg`, `thm:app-Hn-supmart`, `thm:app-cmokg-and-h-lipschitz` | [`AcquisitionLemmas.lean`](Papers/arxiv_2302_01310/AcquisitionLemmas.lean) | `ae_integrable_maxScalarized_condDistrib`, `ae_integrable_residUncertAt_rho`, `integrable_residUncertAt`, `integrable_residUncertExpAt`, `cmokgAt_next_ae_eq_sub_condExp_residUncert`, `cmokgAt_next_lamSeq_ae_eq_sub_condExp_residUncert`, `cmokgExpAt_next_ae_eq_sub_condExp_residUncertExp`, `mul_cmokgAt_le_residUncertAt_ae`, `mul_cmokgExpAt_le_residUncertExpAt_ae`, `condExp_residUncertAt_le_ae`, `condExp_residUncertExpAt_le_ae`, `abs_cmokgAt_sub_le_ae`, `abs_residUncertAt_sub_le_ae` |
| App. A.2: Theorem `thm:app-cmokg-e-unif-zero` | [`ExpectationConvergence.lean`](Papers/arxiv_2302_01310/ExpectationConvergence.lean) | `tendsto_supCmokgExpAt_zero_ae`, `tendsto_supCmokgAt_zero_ae_of_expectation` |
| App. A.2: Theorem `thm:app-cmokg-r-unif-zero-liminf` | [`RandomConvergence.lean`](Papers/arxiv_2302_01310/RandomConvergence.lean) | `exists_subseq_tendsto_supCmokgAt_zero_ae`, `liminf_ofReal_supCmokgAt_zero_ae`, `liminf_supCmokgAt_zero_ae` |
| App. A.3: Proposition `thm:app-unif-convergence-cond-gps`, Lemmas `thm:app-const-sample-paths-k`, `thm:app-const-sample-paths-f` | [`PosteriorLimits.lean`](Papers/arxiv_2302_01310/PosteriorLimits.lean) | `obsFiltrationSup`, `limitMean`, `limitCov`, `tendsto_postMeanCont_ae`, `tendsto_postMeanCont_eLpNorm`, `tendsto_postCovCont_ae`, `tendsto_postCovCont_eLpNorm`, `const_sample_paths_limitCov`, `const_sample_paths_sub_limitMean` |
| Sec. 3.3, App. A.3: Corollary `thm:app-cmokg-r-unif-zero`, Theorem `thm:consistency` / `thm:app-consistency` | [`Consistency.lean`](Papers/arxiv_2302_01310/Consistency.lean) | `tendsto_residUncertAt_zero_ae_of_const_sub_limitMean`, `tendsto_supCmokgAt_zero_ae_of_random`, `consistency_ae_of_const_sub_limitMean`, `consistency_L1_of_const_sub_limitMean`, `consistency_cmokg_random`, `consistency_cmokg_expectation`, `witModel_consistency_random`, `witModel_consistency_expectation`, `witModel_consistency_random_at_lam0`, `witModel_consistency_expectation_at_lam0` |
| Intended-domain non-vacuity witness | [`Witness.lean`](Papers/arxiv_2302_01310/Witness.lean) | `witDomain`, `witCov`, `witCost`, `witP`, `witGP`, `witLamSeq`, `witEpsSeq`, `witXRuleRand`, `witMRuleRand`, `witXRuleExp`, `witMRuleExp`, `isQuasiSurRandom_witRand`, `isQuasiSurExpectation_witExp`, `witModel_joint_random_hypotheses`, `witModel_joint_expectation_hypotheses` |
| Appendix A.1 filtration discrepancy counterexample & repair | [`ErrataCounterexamples.lean`](Papers/arxiv_2302_01310/ErrataCounterexamples.lean) | `eq_app_anxn_1_fails_with_noise_in_filtration`, `eq_app_anxn_1_fails_in_stdSimplex`, `eq_app_anxn_2_fails_with_noise_in_filtration`, `eq_app_anxn_1_holds_without_noise_in_filtration`, `eq_app_anxn_2_holds_without_noise_in_filtration` |

## Shared Reusable Mathematical Infrastructure

General probability and Gaussian-process foundations used by this formalization live in `PaperLib`:

- `PaperLib.Probability.Martingale.BanachLevyUpward` — Banach-space almost-sure Lévy upward martingale convergence.
- `PaperLib.Probability.Martingale.BanachLevyLp` — Banach-space $L^p$ ($0 \le p < \infty$) Lévy upward martingale convergence, together with almost-sure and $L^r$ ($1 \le r < \infty$) bilinear conditional-covariance convergence.
- `PaperLib.Statistics.GaussianProcess.ContinuousPaths` — Continuous-path multi-output Gaussian processes on compact metric domains, Fernique integrability of path norms, and one-step rank-1 kriging posterior mean/covariance updates.
- `PaperLib.Statistics.GaussianProcess.SequentialConditioning` — Regular conditional distributions for sequential noisy observations and inductive Matheron Gaussian-process conditioning.
- `PaperLib.Optimization.FirstOrder.SemismoothSimplex` — Canonical standard simplex `Optimization.stdSimplex (Fin M)`.

## Verification

Build the full formalization via:

```bash
lake build
```

## Formalization Notes

This section records discrepancies observed in the compiled LaTeX source of Jack M. Buckingham, Sebastian Rojas Gonzalez, and Juergen Branke, *Knowledge Gradient for Multi-Objective Bayesian Optimization with Decoupled Evaluations* (`arXiv:2302.01310v3`, `paper.tex` and `appendix.tex`).

### 1. Inclusion of Unobserved Observation Noise $\varepsilon_{j, m_j}$ in $\mathcal{F}_n$

- **Source location:** `arXiv:2302.01310v3`, Appendix A.1, `appendix.tex` line 28 (and the resulting one-step identities `eq:app-anxn-1` and `eq:app-anxn-2` in the Remark of Appendix A.2, `appendix.tex` lines 105–116).
- **Statement in source:** Line 28 of `appendix.tex` defines the stage-$n$ filtration as
  $$\mathcal{F}_n = \sigma\bigl(\{\mathbf{x}_j, m_j, y_{j, m_j}, \varepsilon_{j, m_j}\}_{j=1}^n \cup \{\boldsymbol{\lambda}_j\}_{j=1}^\infty\bigr).$$
  Appendix A.2 (`appendix.tex` lines 104–116) then identifies the one-step lookahead mean $\mu_{n+}^s(\mathbf{x}'; \mathbf{x}_{n+1}, m_{n+1}, \boldsymbol{\lambda}_{n+1}) = \mathbb{E}_n[\boldsymbol{\lambda}_{n+1} \cdot \mathbf{f}(\mathbf{x}') \mid y_{n+1, m_{n+1}}]$ with $\mu_{n+1}^s(\mathbf{x}'; \boldsymbol{\lambda}_{n+1}) = \mathbb{E}[\boldsymbol{\lambda}_{n+1} \cdot \mathbf{f}(\mathbf{x}') \mid \mathcal{F}_{n+1}]$, concluding (`eq:app-anxn-1` and `eq:app-anxn-2`) that
  $$\alpha_{\text{C-MOKG}}^n(\mathbf{x}_{n+1}, m_{n+1}; \boldsymbol{\lambda}_{n+1}, \mathbf{c}) = \frac{1}{c_{m_{n+1}}} \bigl(H_n(\boldsymbol{\lambda}_{n+1}) - \mathbb{E}_n[H_{n+1}(\boldsymbol{\lambda}_{n+1})]\bigr) \quad \text{a.s.},$$
  $$\overline{\alpha}_{\text{C-MOKG}}^n(\mathbf{x}_{n+1}, m_{n+1}; \mathbf{c}) = \frac{1}{c_{m_{n+1}}} \bigl(\overline{H}_n - \mathbb{E}_n[\overline{H}_{n+1}]\bigr) \quad \text{a.s.}$$
- **Discrepancy:** Because $y_{j, m_j} = f_{m_j}(\mathbf{x}_j) + \varepsilon_{j, m_j}$, including the unobserved noise term $\varepsilon_{j, m_j}$ in $\mathcal{F}_n$ makes the noiseless objective value $f_{m_j}(\mathbf{x}_j) = y_{j, m_j} - \varepsilon_{j, m_j}$ measurable with respect to $\mathcal{F}_n$. Consequently, $\mathbb{E}[\cdot \mid \mathcal{F}_{n+1}]$ conditions on the exact noiseless evaluation $f_{m_{n+1}}(\mathbf{x}_{n+1})$ rather than solely on the noisy observation $y_{n+1, m_{n+1}}$. Whenever $\sigma_{m_{n+1}} > 0$ and the conditional variance of $f_{m_{n+1}}(\mathbf{x}_{n+1})$ given $\mathcal{F}_n$ is positive, the one-step lookahead expectation $\mu_{n+}^s$ differs from $\mathbb{E}[\boldsymbol{\lambda}_{n+1} \cdot \mathbf{f}(\cdot) \mid \mathcal{F}_{n+1}]$, and both `eq:app-anxn-1` and `eq:app-anxn-2` fail strictly.
- **Formalized counterexample:** In [`ErrataCounterexamples.lean`](Papers/arxiv_2302_01310/ErrataCounterexamples.lean), we construct a concrete two-objective continuous-path Gaussian process on $X = [0, 1]$ with $f(\mathbf{x}) = (x Z_0, x Z_1)$ ($Z_0, Z_1 \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$), prior covariance $K_0(x, x') = \mathrm{diag}(x x', x x')$, unit noise scales $\sigma = (1, 1)$, unit costs $c = (1, 1)$, uniform simplex preference distribution `errRho`, and first query $(x_1, m_1) = (1, 0)$ with noisy observation $y_1 = Z_0 + \varepsilon_{1, 0}$. Under the noise-inclusive $\sigma$-algebra `errSigma1 = σ(y₁, ε₁,₀)`, the formalization proves:
  - `eq_app_anxn_1_fails_with_noise_in_filtration` and `eq_app_anxn_1_fails_in_stdSimplex`: for every $\boldsymbol{\lambda} \in \Delta_1$ with $\lambda_0 > 0$, the left-hand side of `eq:app-anxn-1` is strictly smaller than the right-hand side by the exact factor $1 / \sqrt{2} < 1$.
  - `eq_app_anxn_2_fails_with_noise_in_filtration`: the expectation-over-scalarizations identity `eq:app-anxn-2` likewise fails strictly by the exact factor $1 / \sqrt{2} < 1$.
- **Repair:** Defining the observation filtration without the unobserved noise variables,
  $$\mathcal{F}_n = \sigma\bigl(\{\mathbf{x}_j, m_j, y_{j, m_j}\}_{j=1}^n \cup \{\boldsymbol{\lambda}_j\}_{j=1}^\infty\bigr)$$
  (implemented as `obsFiltration` in [`Model.lean`](Papers/arxiv_2302_01310/Model.lean)), restores exact equality in both `eq:app-anxn-1` and `eq:app-anxn-2` (`eq_app_anxn_1_holds_without_noise_in_filtration` and `eq_app_anxn_2_holds_without_noise_in_filtration` in [`ErrataCounterexamples.lean`](Papers/arxiv_2302_01310/ErrataCounterexamples.lean), and the general sequential identities `cmokgAt_next_ae_eq_sub_condExp_residUncert`, `cmokgAt_next_lamSeq_ae_eq_sub_condExp_residUncert`, and `cmokgExpAt_next_ae_eq_sub_condExp_residUncertExp` in [`AcquisitionLemmas.lean`](Papers/arxiv_2302_01310/AcquisitionLemmas.lean)), after which all remaining proofs in Appendices A.2 and A.3 go through intact.
