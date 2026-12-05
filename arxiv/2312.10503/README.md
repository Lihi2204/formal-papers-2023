# Formalization of `arXiv:2312.10503v1`: A Unified Filter Method for Jointly Estimating State and Parameters of Stochastic Dynamical Systems via the Ensemble Score Filter

Lean 4 formalization of the mathematical theory, algorithms, and benchmark dynamical systems in Feng Bao, Zezhong Zhang, and Guannan Zhang, *A Unified Filter Method for Jointly Estimating State and Parameters of Stochastic Dynamical Systems via the Ensemble Score Filter* (`arXiv:2312.10503v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing Feng Bao, Zezhong Zhang, and Guannan Zhang, *A Unified Filter Method for Jointly Estimating State and Parameters of Stochastic Dynamical Systems via the Ensemble Score Filter* (`arXiv:2312.10503v1`, `United_Filter_arXiv.tex`).

### 1. Bayesian Posterior Update Formula in `\eqref{Bayesian}` (`United_Filter_arXiv.tex`, line 241)

- **Compiled source statement**: In Section 3.1 (, , line 241 of `United_Filter_arXiv.tex` in `arXiv:2312.10503v1`), the recursive Bayesian posterior update is printed as
  $$p(X_{n+1} \mid Y_{1:n+1}) \propto p(X_{n+1} \mid X_n)\, p(Y_{n+1} \mid X_{n+1}),$$
  writing the one-step Markov transition density $p(X_{n+1} \mid X_n)$ rather than the Chapman–Kolmogorov predicted prior filtering density $p(X_{n+1} \mid Y_{1:n})$ defined immediately above in `\eqref{Kolmogorov}` (line 235).
- **Why the literal expression does not hold**: Line 240 states that the Bayesian update combines the likelihood with "the prior", and the log-posterior score identity on line 317 states
  $$\nabla \log p(X_{n+1} \mid Y_{1:n+1}) = \nabla \log p(X_{n+1} \mid Y_{1:n}) + \nabla \log p(Y_{n+1} \mid X_{n+1}),$$
  which requires the prior factor $p(X_{n+1} \mid Y_{1:n}) = \int p(X_n \mid Y_{1:n})\,p(X_{n+1} \mid X_n)\,\mathrm{d}X_n$ rather than the transition kernel $p(X_{n+1} \mid X_n)$ conditioned on a single state $X_n$.
- **Formalized resolution and counterexample**:
  - `Papers.arxiv_2312_10503.bayesPosteriorDensity` (`Papers/arxiv_2312_10503/BayesianFilter.lean`) formalizes the intended prior-based Bayes update $p_{\mathrm{post}}(x) = p_{\mathrm{prior}}(x)\,L(y \mid x) / \int p_{\mathrm{prior}}(u)\,L(y \mid u)\,\mathrm{d}u$, from which `gradient_log_bayesPosteriorDensity` proves the exact additive log-posterior score identity on line 317.
  - `Papers.arxiv_2312_10503.bayes_transition_typo_assumptions_hold` and `Papers.arxiv_2312_10503.bayes_transition_typo_counterexample` (`Papers/arxiv_2312_10503/BayesianFilter.lean`) establish on the concrete one-dimensional linear-Gaussian instance $d = l = m = 1$, $f(x, \gamma) = x$, $\Omega = 1$, $g = \mathrm{id}$, $\Sigma = 1$, $p_0 = \mathcal{N}(0, 1)$, $p_{\mathrm{prior}} = \mathrm{chapmanKolmogorovPredict}\,f\,0\,1\,p_0 = \mathcal{N}(0, 2)$, and $y = 0$ that all standing Bayesian filtering assumptions hold, whereas there exist no conditioning state $x_{\mathrm{curr}} \in \mathbb{R}^1$ and proportionality constant $c \in \mathbb{R}$ satisfying $p_{\mathrm{post}}(x_{\mathrm{next}}) = c\,p(x_{\mathrm{next}} \mid x_{\mathrm{curr}})\,p(0 \mid x_{\mathrm{next}})$ for all $x_{\mathrm{next}} \in \mathbb{R}^1$.

## Source & Attribution

- **Title**: *A Unified Filter Method for Jointly Estimating State and Parameters of Stochastic Dynamical Systems via the Ensemble Score Filter*
- **Author(s)**: Feng Bao, Zezhong Zhang, Guannan Zhang
- **Copyright**: Copyright © 2023 Feng Bao, Zezhong Zhang, Guannan Zhang (including UT-Battelle, LLC under US DOE contract DE-AC05-00OR22725; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.10503 (`arXiv:2312.10503v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in `Papers.arxiv_2312_10503` are formally verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - Joint state-parameter discrete-time stochastic dynamics, observation $\sigma$-algebra filtration, conditional-expectation MMSE optimality, Chapman–Kolmogorov prediction density, Bayesian posterior update, and log-posterior score identity (Section 2 and Section 3.1).
  - Score-based diffusion framework with linear schedule $\alpha_t = 1 - t$ and $\beta_t = t$, forward and reverse-time Fokker–Planck PDE identities, analytic score marginalization, $t \to 1^-$ and $t \to 0^+$ boundary limits, training-free ensemble prior score with strong-law consistency, and damped posterior score (Section 3.1).
  - Exact Chapman–Kolmogorov-to-diffusion score bridge, backward Euler–Maruyama reverse-time SDE sampler, Direct Filter particle weights and multinomial resampling unbiasedness, and the alternating $L$-stage United Filter calibration loop in Algorithm 1 (Sections 3.1–3.4).
  - Analytical formulations, conservation laws, PDE/finite-difference consistency, observation-operator Fréchet calculus, and density-preservation guarantees for the three benchmark models: the 3D SIR epidemic system, the 1D Fokker–Planck PDE and 120D finite-difference discretization with cut-off detector observations, and the 200D chaotic Lorenz-96 system with partial linear and arctangent observations (Section 4).
- **Numerical simulations**: Monte Carlo trajectory plots and empirical RMSE curves reported in Section 4 are numerical experiments rather than mathematical theorem statements and are outside the theorem scope.

## Module Overview

- `Papers/arxiv_2312_10503.lean`: Root umbrella module importing and re-exporting all formalization modules under `Papers.arxiv_2312_10503`.
- `Papers/arxiv_2312_10503/BayesianFilter.lean`: State-parameter transition dynamics (`stateStep`, `stateTrajectory`, `obsStep`, `obsHistory`, `paramWalkStep`, `paramWalkTrajectory`), observation filtration (`obsFiltration`), conditional-expectation MMSE optimality (`optimalStateEstimate_l2_orthog_decomp`, `optimalStateEstimate_mmse_le`), Chapman–Kolmogorov prediction (`chapmanKolmogorovPredict`, `withDensity_bind_stateTransitionKernel`, `isProbDensity_chapmanKolmogorovPredict`, `contDiff_chapmanKolmogorovPredict`, `hasGradientAt_chapmanKolmogorovPredict`), Bayesian posterior update (`bayesPosteriorDensity`, `isProbDensity_bayesPosteriorDensity`, `gradient_log_bayesPosteriorDensity`), and a counterexample resolving the transition-density typo in `\eqref{Bayesian}` (`bayes_transition_typo_counterexample`).
- `Papers/arxiv_2312_10503/DiffusionScore.lean`: Linear diffusion schedule (`ensfAlpha`, `ensfBeta`, `ensfDrift`, `ensfDiffusionSq`), conditional and marginal diffused densities (`diffusionCondPDF`, `diffusionMarginalPDF`), analytic marginalized score (`analyticScore`, `analyticScore_eq_integral`), terminal $t \to 1^-$ and initial $t \to 0^+$ limits (`tendsto_analyticScore_nhdsWithin_one`, `tendsto_analyticScore_nhdsWithin_zero`), forward and reverse-time Fokker–Planck PDEs (`deriv_diffusionCondPDF_eq_fokkerPlanck`, `fokkerPlanck_forward_eq_reverse`), training-free ensemble prior score (`ensemblePriorScore`, `ensemblePriorScore_eq_gradient_log`, `ae_tendsto_ensemblePriorScore`), and damped posterior score (`dampedPosteriorScore`, `dampedPosteriorScore_zero_eq_posterior_score`).
- `Papers/arxiv_2312_10503/EnsembleScoreFilter.lean`: Chapman–Kolmogorov-to-diffusion score bridge (`tendsto_chapmanKolmogorov_priorScore_nhdsWithin_zero`, `tendsto_dampedPosteriorScore_chapmanKolmogorov_nhdsWithin_zero`, `tendsto_dampedPosteriorScore_chapmanKolmogorov_nhdsWithin_one`) and backward Euler–Maruyama reverse-SDE sampler (`reverseSDEStep`, `reverseSDESample`, `ensfPredictEnsemble`, `ensfPosteriorScore`, `ensfStateEstimate`).
- `Papers/arxiv_2312_10503/DirectFilter.lean`: Continuous Bayesian parameter update (`paramBayesPosteriorDensity`, `isProbDensity_paramBayesPosteriorDensity`), particle exploration and state-discrepancy likelihood (`perturbParamParticles`, `paramPredictedState`, `directFilterLikelihood`), normalized importance weights (`directFilterWeights`), weighted and empirical parameter measures (`directFilterWeightedMeasure`, `directFilterEmpiricalMeasure`), and multinomial resampling unbiasedness (`integral_directFilterEstimate_resampled`, `integral_directFilterEstimate_multinomialResampleMeasure`).
- `Papers/arxiv_2312_10503/UnitedFilter.lean`: Stage (I) EnSF state estimation (`unitedFilterStageI`), Stage (II) Direct Filter parameter estimation (`unitedFilterStageII`), $L$-stage inner calibration loop (`unitedFilterInnerLoop`), Algorithm 1 sequential assimilation (`unitedFilterStep`, `unitedFilterRun`), pure-EnSF $L = 0$ reduction (`unitedFilterStep_zero`, `unitedFilterRun_zero_param_invariant`), terminal Gaussian score invariance (`unitedFilterStep_postScore_one`, `unitedFilterRun_postScore_one`), convex-hull stability (`unitedFilterStep_paramEst_mem_convexHull`), and joint nonlinear benchmark satisfiability (`nonlinearBenchmark_joint_satisfiability`).
- `Papers/arxiv_2312_10503/Benchmarks.lean`: SIR epidemic model (`sirDrift`, `sirObs`, `sirDrift_total_population`, `sum_stateTrajectory_sirDrift`, `sir_prior_and_posterior_isProbDensity`), 1D Fokker–Planck PDE and 120D finite-difference scheme with cut-off detector (`fokkerPlanckSpatialOp`, `fokkerPlanckExactSol`, `deriv_fokkerPlanckExactSol_eq_spatialOp`, `tendsto_fpDifferenceStencil_spatialOp`, `fpDiscreteDrift`, `sum_fpDiscreteDrift_eq`, `fpCutoffObs`, `hasFDerivAt_fpCutoffObs`, `fp_120d_prior_and_posterior_isProbDensity`), and 200D Lorenz-96 model with partial linear/arctangent observations (`lorenz96VectorField`, `lorenz96Drift`, `lorenz96VectorField_boundary_indices`, `lorenz96_advection_orthog`, `lorenz96Obs`, `hasFDerivAt_lorenz96Obs`, `lorenz96_200d_prior_and_posterior_isProbDensity`).

## Building

```bash
lake build
```
