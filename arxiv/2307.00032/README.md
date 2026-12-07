# Uncertainty Informed Optimal Resource Allocation with Gaussian Process based Bayesian Inference (`arXiv:2307.00032v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern statements in the compiled LaTeX source of Samarth Gupta and Saurabh Amin, *Uncertainty Informed Optimal Resource Allocation with Gaussian Process based Bayesian Inference* (`arXiv:2307.00032v1`), verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Cross-Covariance Transpose in GP Conditional Derivative Formulas

- **Source location (`arXiv:2307.00032v1`)**: `Bayesian_inference.tex:120` (following Eqs. `eq:joint_x_xdot` and `eq:graph_2`) and `poe_approach.tex:94` (Eq. `supp_eq:graph_2`), together with the kernel derivative definitions in `supplement_icml.tex:20–29`.
- **Printed statement**: Under the definitions $C'_\phi(t, t') = \partial_t K(t, t') = \mathrm{Cov}(\dot{x}_k(t), x_k(t'))$ and ${}'C_\phi(t, t') = \partial_{t'} K(t, t') = \mathrm{Cov}(x_k(t), \dot{x}_k(t'))$ and joint Gaussian covariance
  $$\begin{bmatrix} C_\phi & {}'C_\phi \\ C'_\phi & C''_\phi \end{bmatrix},$$
  lines 120 and 94 print $\mathbf{m}_k = {}'C_{\phi_k} C_{\phi_k}^{-1}(\mathbf{x}_k - \boldsymbol{\mu}_k)$ and $\mathbf{A}_k = C''_{\phi_k} - {}'C_{\phi_k} C_{\phi_k}^{-1} C'_{\phi_k}$.
- **Note**: Conditioning $\dot{\mathbf{x}}_k$ on $\mathbf{x}_k$ in a joint Gaussian vector places the $\mathrm{Cov}(\dot{\mathbf{x}}_k, \mathbf{x}_k) = C'_{\phi_k}$ block on the left and $\mathrm{Cov}(\mathbf{x}_k, \dot{\mathbf{x}}_k) = {}'C_{\phi_k}$ on the right, giving
  $$\mathbf{m}_k = C'_{\phi_k} C_{\phi_k}^{-1}(\mathbf{x}_k - \boldsymbol{\mu}_k), \qquad \mathbf{A}_k = C''_{\phi_k} - C'_{\phi_k} C_{\phi_k}^{-1} {}'C_{\phi_k}.$$
- **Compiling Lean counterexamples** (`Papers/arxiv-2307.00032/BayesianInference.lean`):
  - `rbfKernel_printed_mean_ne_gpDerivCondMean` (and `rbfKernel_printed_mean_eq_neg_gpDerivCondMean`): for the standard RBF kernel $K(s, s') = \exp(-(s - s')^2/2)$ at $t = (0, 1)$, $\boldsymbol{\mu} = 0$, and $\mathbf{x} = (0, 1)$, the joint covariance is positive semidefinite (`posSemidef_gpJointCov_rbfKernel_zero_one`), yet the printed conditional mean equals the negative of the true conditional mean and differs from it.
  - `not_posSemidef_affineLinearKernel_printed_cov` (and `affineLinearKernel_printed_cov_one_one_eq_neg_twelve`): for the valid non-stationary kernel $K(s, s') = 1 + 4 s s'$ at $t = (0, 1)$, whose joint covariance is positive semidefinite (`posSemidef_gpJointCov_affineLinearKernel_zero_one`), the printed covariance has $(1, 1)$ entry $-12 < 0$ and fails to be positive semidefinite.
- **Repaired Lean formalization** (`Papers/arxiv-2307.00032/BayesianInference.lean`): `gpDerivCondMean`, `gpDerivCondCov`, `posSemidef_gpDerivCondCov`, `posDef_gpDerivCondCov`, and `condDistrib_gpDeriv_given_state`.

### 2. Omitted Normalizing Constant in the FGPGM Posterior Equation

- **Source location (`arXiv:2307.00032v1`)**: `Bayesian_inference.tex:390`, Eq. `eq:fgpgm`.
- **Printed statement**: Writes an equality $p(\mathbf{x}, \boldsymbol{\theta} \mid \mathbf{y}, \boldsymbol{\phi}, \sigma, \lambda) = p(\boldsymbol{\theta}) \mathcal{N}(\mathbf{x} \mid \boldsymbol{\mu}, C_\phi) \mathcal{N}(\mathbf{y} \mid \mathbf{x}, \sigma^2 I) \mathcal{N}(\mathbf{f}(\mathbf{x}, \boldsymbol{\theta}) \mid \mathbf{m}, \mathbf{A} + \lambda I)$.
- **Note**: The right-hand side is the *unnormalized* joint density over $(\mathbf{x}, \boldsymbol{\theta}, \mathbf{y})$ evaluated at fixed $\mathbf{y}$; in general it does not integrate to $1$ over $(\mathbf{x}, \boldsymbol{\theta})$ unless divided by the marginal evidence $Z(\mathbf{y})$. (Metropolis–Hastings acceptance ratios cancel $Z(\mathbf{y})$, so MCMC sampling remains valid.)
- **Compiling Lean counterexample** (`Papers/arxiv-2307.00032/BayesianInference.lean`):
  - `fgpgmUnnormalizedPosterior_integral_ne_one_witness`: for a one-dimensional Gaussian model with $C = 1$, $A = 1$, $C' = 0$, $\sigma = \lambda = 1$, $\mu = 0$, $y = 0$, $f = 0$, and Dirac prior on $\theta$, the marginal evidence integral `fgpgmMarginalEvidence` is strictly less than $1$ ($\neq 1$).
- **Repaired Lean formalization** (`Papers/arxiv-2307.00032/BayesianInference.lean`): `fgpgmUnnormalizedPosterior`, `fgpgmMarginalEvidence`, `fgpgmNormalizedPosterior`, `integral_fgpgmNormalizedPosterior_eq_one` (under $0 < Z(\mathbf{y})$), and `fgpgmNormalizedPosterior_div_eq`.

### 3. Susceptible Supply-Adequacy Condition in Theorem 5.2 (`th:feasibiltiy`)

- **Source location (`arXiv:2307.00032v1`)**: `opt_vacc_alloc.tex:131–136`, Theorem 5.2 (`th:feasibiltiy`) and Eqs. `eq:seirm` / `eq:stoc_sc`.
- **Printed statement**: Claims that budget feasibility (Eq. `eq:stoc_budget_v`, $0 \le V_k(t) \le U_t^k$ and bounded total daily supply) alone ensures existence, uniqueness, and feasibility of solutions to the SEIRM ODE constraints on $[0, T]$.
- **Note**: In Eq. `eq:seirm`, vaccination enters $\dot{S}_k(t)$ via an unguarded $-\eta V_k(t)$ term and enters the force of infection via $(S_k(t) - \eta V_k(t))$. Without a lower bound ensuring $S_k(t) \ge \eta V_k(t)$ across $[0, T]$, trajectories starting in the population simplex can drive $S_k(t)$ negative or blow up in finite time due to the quadratic interaction sign flip when $S_k(t) - \eta V_k(t) < 0$.
- **Compiling Lean counterexamples** (`Papers/arxiv-2307.00032/OptimizationAndCounterexample.lean`):
  - `seirm_negativity_violation_counterexample`: for a single population ($N = 1$, `trueSEIRParam`, disease-free initial state $S(0) = 1$, constant budget-feasible policy $V(t) = 2$ with $B_t = U_t^0 = 2$), every SEIRM solution satisfies $S(1) < 0$.
  - `seirm_finite_time_blowup_counterexample`: for a single population ($N = 1$, `blowupParam` in `seirSamplingBox`, initial state in the simplex, continuous budget-feasible vaccination pulse `blowupPolicy` supported on $[0, 1/5000]$), no SEIRM solution exists on $[0, 4]$.
- **Repaired Lean formalization** (`Papers/arxiv-2307.00032/VaccineAllocationWellPosedness.lean`): under the explicit susceptible supply-adequacy condition `IsSEIRMSupplyAdequate` (exponential-linear lower barrier `seirmSusceptibleBarrier`), `existsUnique_seirm_sol_on_Icc` establishes global existence, uniqueness, simplex invariance, and $S_k(t) \ge \eta V_k(t)$, yielding the repaired feasibility equivalences `isStochSEIRMFeasible_iff_isBudgetFeasiblePolicy` and `isNominalSEIRMFeasible_iff_isBudgetFeasiblePolicy` (and unconditionally under zero vaccination via `existsUnique_seirm_noVaccine_sol_on_Icc`).

### 4. Omitted $-\eta V_k(t)$ Outflow Term in Printed SEPIHRM Equations

- **Source location (`arXiv:2307.00032v1`)**: `supplement_icml.tex:281,309,348` (Eqs. `eq:sepihrm_s`, `eq:updated_sepihrm_s`, and the stochastic SEPIHRM formulation).
- **Printed statement**: Although Figure `fig:si_sepihrm` (`img/SEPIHRM_compact.png`) includes the transition arrow $S \to M$ and lines 287 and 354 include $\dot{M}_k(t) = \eta V_k(t)$, the printed equations for $\dot{S}_k(t)$ omit the matching outflow $-\eta V_k(t)$. (Additionally, lines 348–355 contain typographical symbol swaps $V_k^\omega$, $Q_k^\omega$, $\delta_2 \leftrightarrow \delta_3$, and $\gamma_2^\omega \leftrightarrow \gamma_3$ relative to lines 250–311.)
- **Note**: Summing the seven compartment derivatives under the printed equation gives $\eta V_k(t)$ rather than $0$, so total sub-population size increases linearly whenever vaccination is positive and solutions leave the population simplex.
- **Compiling Lean discrepancy theorems & witness** (`Papers/arxiv-2307.00032/VaccineAllocationDefs.lean` and `VaccineAllocationWellPosedness.lean`):
  - `sum_sepihrmFieldPrinted_eq`, `sum_sepihrmPrinted_sol_eq_add`, `sum_sepihrmPrinted_sol_gt`, and `sepihrmPrinted_mass_growth_witness`: prove that under `sepihrmFieldPrinted` and nonzero constant vaccination, the disease-free trajectory `sepihrmPrintedSol` starting in `multiPopSimplex` solves the printed ODE globally, attains total mass $N_k + \eta v t > N_k$, and exits the population simplex.
- **Amended Lean formalization**: `sepihrmField` restores $-\eta V_k(t)$ in $\dot{S}_k(t)$, yielding exact mass conservation (`sum_sepihrmField_eq_zero`), global well-posedness and simplex invariance under `IsSEPIHRMSupplyAdequate` (`existsUnique_sepihrm_sol_on_Icc`), and `isStochSEPIHRMFeasible_iff_isBudgetFeasiblePolicy`.

## Source & Attribution

- **Title**: *Uncertainty Informed Optimal Resource Allocation with Gaussian Process based Bayesian Inference*
- **Author(s)**: Samarth Gupta, Saurabh Amin
- **Copyright**: Copyright © 2023 Samarth Gupta, Saurabh Amin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.00032 (`arXiv:2307.00032v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, algorithms, and counterexamples across the compiled LaTeX source (`neurips_2023.tex` and its 13 `\input`ed section and SI files, up to `\end{document}`) are formalized in Lean 4 inside `namespace Papers.arxiv_2307_00032` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero conjectured hypotheses.

- **Non-theorem experimental figures and tables**: MCMC posterior histogram plots, convergence curves, simulated infection/hospitalization trajectory plots, and GA hyperparameter runs (`sampling_results.tex`, `exp_results.tex` numerical simulation figures, `seir_pop_3_exps.tex`, `seir_pop_4_exps.tex`, `seqihr_exps.tex`, `k_means_results.tex`, and `supplement_icml.tex` §12) are empirical simulation outputs rather than formal mathematical theorems; the underlying ground-truth parameters (`trueSEIRParam`, `trueSEPIHRParam`, `baseMobilityMatrix`, `benchmarkPop3`) are formalized and verified via non-vacuity theorems (`benchmark_seirTraj_nonstationary`, `benchmark_sepihrTraj_nonstationary`, `benchmarkPop3_nonvacuity`).
- **Source notation and statement discrepancies**: For the stochastic SEPIHRM formulation (`supplement_icml.tex:348–355`), we follow the consistent compartment names and rate conventions of `supplement_icml.tex:250–311` (`P_k`, `δ₁, δ₂, δ₃`, `γ₁, γ₂, γ₃`, shared policy `V_k(t)`) rather than the typographical symbol swaps (`Q_k^ω`, `δ₂ ↔ δ₃`, `γ₂^ω ↔ γ₃`, `V_k^ω`) printed at lines 349–353. Four mathematical discrepancies in the compiled preprint—the GP cross-covariance transpose, the omitted normalizing constant in FGPGM, the missing susceptible supply-adequacy condition in Theorem 5.2, and the omitted $-\eta V_k(t)$ outflow in printed SEPIHRM $\dot{S}_k(t)$—are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

| Module | Contents & Source Sections |
|:--- |:--- |
| [`Papers.arxiv_2307_00032`](Papers/arxiv_2307_00032/) | Top-level module re-exporting all six formalization modules |
| [`CompartmentalModels.lean`](Papers/arxiv_2307_00032/CompartmentalModels.lean) | Deterministic SEIR (`neurips_2023.tex` §2), NLLS calibration (§2.1), SEPIHR (`supplement_icml.tex` §8), stability & benchmarks |
| [`BayesianInference.lean`](Papers/arxiv_2307_00032/BayesianInference.lean) | GP derivative conditioning (`Bayesian_inference.tex`), marginal log-likelihood (`supplement_icml.tex` §2–3), FGPGM, PoE independence (`poe_approach.tex`) |
| [`ScenarioReduction.lean`](Papers/arxiv_2307_00032/ScenarioReduction.lean) | Wasserstein LP, exact $k$-means reduction on convex sets (`scenario_reduction.tex`), Lloyd descent, nonconvex sharpness, $c_2^k$ augmentation (`supplement_icml.tex` §4) |
| [`VaccineAllocationDefs.lean`](Papers/arxiv_2307_00032/VaccineAllocationDefs.lean) | Onset sigmoid, `VaccinePolicy`, budget feasibility, multi-population SEIRM & SEPIHRM vector fields, peak objectives, `baseMobilityMatrix` |
| [`VaccineAllocationWellPosedness.lean`](Papers/arxiv_2307_00032/VaccineAllocationWellPosedness.lean) | Susceptible barrier invariance, repaired SEIRM/SEPIHRM feasibility (`opt_vacc_alloc.tex` Thm. 5.2), printed-SEPIHRM mass drift, `K = 3` benchmark |
| [`OptimizationAndCounterexample.lean`](Papers/arxiv_2307_00032/OptimizationAndCounterexample.lean) | Negativity & blowup counterexamples (`opt_vacc_alloc.tex` Thm. 5.2), Lemma 5.3 decomposability, epigraph separability, VSS nonnegativity, Algorithm 1 & elitist GA soundness |

## Shared Mathematical Infrastructure

The formalization builds directly on canonical shared carriers:

- `PaperLib.Analysis.ODE.Compartmental` (`ODE.nonnegOrthant`, `ODE.massSimplex`, `ODE.boxCube`, `ODE.existsUnique_sol_on_Icc_of_lipschitz`, `ODE.norm_sol_sub_le_of_perturbed`, `ODE.mem_nonnegOrthant_of_inward`)
- `TauCeti.Probability.Distributions.Gaussian.{Conditional.Basic,Density,Sum}` and `TauCeti.Analysis.Convolution.Density` (`multivariateGaussian`, `TauCeti.Probability.multivariateGaussianPDFReal`, `EuclideanSpace.gaussianCondMean_of_posDef`, `Matrix.gaussianCondCov_of_posDef`, `TauCeti.Probability.condDistrib_multivariateGaussian`)
- `PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling` and `PaperLib.Statistics.Clustering.KMeans` (`TauCeti.wassersteinEDist`, `uniformProbMeasure`, `finiteProbMeasure`, `IsDiscreteCoupling`, `IsClusterPartition`, `partitionWCSS`, `voronoiCluster`, `partitionWCSS_centroid_le`, `partitionWCSS_lloydStep_le`)

## Verification

Verified under Lean 4 (`v4.36.0`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2307_00032'
lake exe axioms --module 'Papers.arxiv_2307_00032'
```
