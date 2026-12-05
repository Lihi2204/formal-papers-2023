# Learning Collective Behaviors from Observation (`arXiv:2311.00875v1`)

## Formalization Notes

All references below refer to the compiled LaTeX source `main.tex` of Jinchao Feng and Ming Zhong, *"Learning Collective Behaviors from Observation"*, `arXiv:2311.00875v1`.

### 1. Missing Square in the Weighted $L^2(\rho)$ Norm Definition (Section 3.1, Equation (7), line 281)

- **Source statement (`arXiv:2311.00875v1`, line 281)**:
  $$\|\phi_1(\cdot)\cdot - \phi_2(\cdot)\cdot\|_{L^2(\rho)}^2 = \int |\phi_1(r) - \phi_2(r)| r \, d\rho(r).$$
- **Note**: The integrand $|\phi_1(r) - \phi_2(r)| r$ is missing the square on both factors; it should be $r^2 |\phi_1(r) - \phi_2(r)|^2$. Without squaring, the functional scales linearly ($|c|$) rather than quadratically ($c^2$) under scalar multiplication $\phi \mapsto c \phi$, which is incompatible with the quadratic coercivity inequality (Definition 1, line 286):
  $$C_{L, N, \mathcal{H}} \|\varphi(\cdot)\cdot\|_{L^2(\rho)}^2 \le \frac{1}{L} \sum_{l=1}^L \mathbb{E}\left[\|\mathbf{f}_\varphi(\mathbf{X}_l)\|_{\mathcal{S}}^2\right],$$
  whose right-hand side scales by $c^2$.
- **Lean verification & repair**:
  - Counterexample: `Papers.arxiv_2311_00875.errata_l2norm_scaling_counterexample` in [`VariationalCoercivity.lean`](Papers/arxiv_2311_00875/VariationalCoercivity.lean) shows that for $\rho = \delta_1$, $\phi(r) = 1$, and $c = 2$, the unsquared integral scales by $2$ whereas $c^2 = 4$.
  - Amended definition: `Papers.arxiv_2311_00875.weightedL2NormSq` ($\int r^2 (\phi_1(r) - \phi_2(r))^2 \, d\rho(r)$) and `weightedL2Norm` in [`VariationalCoercivity.lean`](Papers/arxiv_2311_00875/VariationalCoercivity.lean).

### 2. Sign of the Convergence Rate Exponent and Coercivity Denominator in Theorem 1 (Section 3.1, Theorem 1, line 298)

- **Source statement (`arXiv:2311.00875v1`, line 298)**:
  $$\mathbb{E}\left[\|\hat{\phi}_{L, M, \mathcal{H}_{n_*}}(\cdot)\cdot - \phi_0(\cdot)\cdot\|_{L^2(\rho)}\right] \le \frac{C}{C_{L, N, \mathcal{H}}} \left(\frac{M}{\log(M)}\right)^{\frac{s}{2s+1}}.$$
- **Note**:
  1. The exponent is printed as $+\frac{s}{2s+1}$ rather than $-\frac{s}{2s+1}$. Because $s > 0$, $(M/\log M)^{s/(2s+1)} \to +\infty$ as $M \to \infty$, whereas the convergence rate decays to $0$ with exponent $-\frac{s}{2s+1}$ (Theorem 3.1 in Lu et al., *PNAS* 116(29):14424–14429, 2019).
  2. Taking square roots in the coercivity bound $C_{L, N, \mathcal{H}} \|\hat{\phi} - \phi_0\|_{L^2(\rho)}^2 \le \mathcal{E}_L(\hat{\phi})$ yields denominator $\sqrt{C_{L, N, \mathcal{H}}}$; replacing $\sqrt{C_{L, N, \mathcal{H}}}$ by $C_{L, N, \mathcal{H}}$ in the denominator holds when $C_{L, N, \mathcal{H}} \le 1$.
- **Lean verification & repair**:
  - Counterexample: `Papers.arxiv_2311_00875.errata_firstOrder_rate_exponent_counterexample` in [`MinimaxRate.lean`](Papers/arxiv_2311_00875/MinimaxRate.lean) proves that $C (M/\log M)^{s/(2s+1)} \to +\infty$ as $M \to \infty$ (exceeding any finite bound $B$), whereas $C (M/\log M)^{-s/(2s+1)} \to 0$.
  - Amended theorems: `Papers.arxiv_2311_00875.firstOrder_minimax_convergence_rate` (with denominator $\sqrt{C_{L, N, \mathcal{H}}}$) and `firstOrder_minimax_convergence_rate_of_coercivity_le_one` (with denominator $C_{L, N, \mathcal{H}}$ under $C_{L, N, \mathcal{H}} \le 1$) in [`MinimaxRate.lean`](Papers/arxiv_2311_00875/MinimaxRate.lean).

### 3. Position vs. Velocity Difference in the Coupled Second-Order Alignment Term (Section 3.6, Equation (16), line 603)

- **Source statement (`arXiv:2311.00875v1`, Section 3.6, Equation (16), lines 603–609)**:
  $$m_i \dot{\mathbf{v}}_i = F^{\mathbf{v}}(\mathbf{y}_i) + \sum_{i'=1, i' \neq i}^N \frac{1}{N_{k_i}} \Big[\phi^E_{k_i, k_{i'}}(\boldsymbol{\xi}^E(\mathbf{y}_i, \mathbf{y}_{i'}))(\mathbf{x}_{i'} - \mathbf{x}_i) + \phi^A_{k_i, k_{i'}}(\boldsymbol{\xi}^A(\mathbf{y}_i, \mathbf{y}_{i'}))(\mathbf{x}_{i'} - \mathbf{x}_i)\Big]$$
  (coupled with $\dot{\mathbf{x}}_i = \mathbf{v}_i$ and $\dot{\zeta}_i = F^\zeta(\mathbf{y}_i) + \sum_{i'=1, i' \neq i}^N \frac{1}{N_{k_i}} \phi^\zeta_{k_i, k_{i'}}(\boldsymbol{\xi}^\zeta(\mathbf{y}_i, \mathbf{y}_{i'}))(\zeta_{i'} - \zeta_i)$).
- **Note**: In the $m_i \dot{\mathbf{v}}_i$ equation of Equation (16), the alignment sum multiplies $\phi^A_{k_i, k_{i'}}(\boldsymbol{\xi}^A(\mathbf{y}_i, \mathbf{y}_{i'}))$ by the position difference $(\mathbf{x}_{i'} - \mathbf{x}_i)$ rather than the velocity difference $(\mathbf{v}_{i'} - \mathbf{v}_i)$, whereas both the general coupled model in Section 2 (Equation (1), lines 169–175, with $\mathbf{w}^A(\mathbf{v}_i, \mathbf{v}_{i'})$ / $\mathbf{w}^A(\mathbf{v}_{i'} - \mathbf{v}_i)$) and the coupled second-order empirical loss right-hand side in Section 3.6 (unnumbered display at lines 616–622) specify $(\mathbf{v}_{i', l}^m - \mathbf{v}_{i, l}^m)$ in the $\varphi^A$ alignment term.
- **Formalization**: Formalized with the consistent velocity-alignment term $(\mathbf{v}_{i'} - \mathbf{v}_i)$ in `Papers.arxiv_2311_00875.coupledSecondOrderPosVelRhs` in [`Models.lean`](Papers/arxiv_2311_00875/Models.lean).

## Source & Attribution

- **Title**: *Learning Collective Behaviors from Observation*
- **Author(s)**: Jinchao Feng, Ming Zhong
- **Copyright**: Copyright © 2023 Jinchao Feng, Ming Zhong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.00875 (`arXiv:2311.00875v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical models, variational least-squares estimators, Gaussian process regression equations, and statistical convergence theory presented in Jinchao Feng and Ming Zhong, *"Learning Collective Behaviors from Observation"* (`arXiv:2311.00875v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - **Interacting agent dynamical models (Sections 2 & 3.1–3.6)**: first-order radial interaction systems, potential gradient flows, second-order systems with energy ($\phi^E$) and alignment ($\phi^A$) kernels, overdamped reduction ($\dot{\mathbf{v}}_i = 0$ with friction $\gamma$), multi-species systems, stochastic dynamics with isotropic noise, Riemannian manifold dynamics, factorized and polynomial-feature non-radial kernels, two-agent general interactions, multi-parameter linear least squares (`MPLS`), and coupled position-velocity systems (Section 3.6).
  - **Variational least-squares & coercivity (Section 3.1, Algorithm 1)**: empirical loss $\mathcal{E}_{L, M}(\varphi)$, population loss $\mathcal{E}_L(\varphi)$, weighted $L^2(\rho)$ norm, first-order coercivity (Definition 1), normal equations $A \vec{\alpha} = \vec{b}$, Gram matrix symmetry and positive semidefiniteness, and equivalence between global empirical risk minimization and solving the normal equations.
  - **Gaussian process regression & RKHS representer theorem (Section 3.7)**: observation representer functionals on RKHS spaces, positive definiteness of $K_y + \sigma^2 I$, negative log marginal likelihood, posterior mean and covariance formulas, posterior variance reduction, and equivalence between GP posterior mean and penalized RKHS empirical risk minimization.
  - **Minimax $L^2(\rho)$ convergence rate (Section 3.1, Theorem 1)**: one-sided Bernstein/Bennett concentration inequalities, volumetric $\delta$-net covering bounds on finite-dimensional subspaces, layer-cake expectation integration, and the optimal convergence rate $\mathbb{E}[\|\hat{\phi}_{L, M, \mathcal{H}_{n_*}}(\cdot)\cdot - \phi_0(\cdot)\cdot\|_{L^2(\rho)}] \le C C_{L, N, \mathcal{H}}^{-1/2} (M / \log M)^{-s / (2s + 1)}$ (and $C C_{L, N, \mathcal{H}}^{-1} (M / \log M)^{-s / (2s + 1)}$ when $C_{L, N, \mathcal{H}} \le 1$) for $n_* = \lfloor (M / \log M)^{1 / (2s + 1)} \rfloor$.
- **Scope boundary**: Numerical simulation experiments, parameter-estimation benchmark tables, and synthetic trajectory plots in Sections 3.1.2, 3.2.2, and 3.3.1 are empirical studies and are not part of the formalized theorem statements.
- **Formalization notes**: Three typographical discrepancies in `arXiv:2311.00875v1` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Source Section | Key Declarations |
| --- | --- | --- |
| [`Models.lean`](Papers/arxiv_2311_00875/Models.lean) | Sections 2, 3.1–3.6 (Coupled Systems in Section 3.6) | `firstOrderRhs`, `systemInner`, `systemNormSq`, `hasGradientAt_energyPotential_eq_firstOrderRhs`, `coupledSecondOrderRhs`, `overdamped_reduction_eq_firstOrderRhs`, `multiSpeciesFirstOrderRhs`, `stochasticDriftLoss_isotropic`, `riemannianFirstOrderRhs`, `factorizedKernel`, `twoAgent_kernel_recovery`, `mplsLinearObjective`, `coupledFirstOrderRhs`, `coupledSecondOrderPosVelRhs` |
| [`VariationalCoercivity.lean`](Papers/arxiv_2311_00875/VariationalCoercivity.lean) | Section 3.1 (Algorithm 1, Definition 1) | `empiricalLoss`, `populationLoss`, `weightedL2NormSq`, `weightedL2Norm`, `SatisfiesFirstOrderCoercivity`, `coercivity_le_populationLoss`, `normalGramMatrix_posSemidef`, `isMinimizer_linearComb_iff_normalEq`, `exists_nontrivial_firstOrder_coercivity_witness`, `errata_l2norm_scaling_counterexample` |
| [`GaussianProcessRepresenter.lean`](Papers/arxiv_2311_00875/GaussianProcessRepresenter.lean) | Section 3.7 (GP/RKHS) | `secondOrderInteractionRhs`, `obsRepresenterE`, `obsRepresenterA`, `regCovMatrix_posDef`, `negLogMarginalLikelihood`, `gpPosteriorMeanE`, `gpPosteriorMeanA`, `gpPosteriorVarE_le_prior`, `gpPosteriorMean_eq_rkhsMinimizer`, `exists_nontrivial_gpRepresenter_witness` |
| [`ConvergenceRate.lean`](Papers/arxiv_2311_00875/ConvergenceRate.lean) | Section 3.1 (Theorem 1) | `AdmissibleKernel`, `ApproxSubspaceFamily`, `singleTrajectoryDefect`, `singleTrajectoryDefect_abs_sub_le`, `single_kernel_bennett_one_sided_upper`, `single_kernel_bennett_one_sided_lower` |
| [`MinimaxRate.lean`](Papers/arxiv_2311_00875/MinimaxRate.lean) | Section 3.1 (Theorem 1) | `empiricalMinimizer_populationLoss_tail`, `empiricalMinimizer_expected_populationLoss`, `firstOrder_minimax_convergence_rate`, `firstOrder_minimax_convergence_rate_of_coercivity_le_one`, `errata_firstOrder_rate_exponent_counterexample` |
