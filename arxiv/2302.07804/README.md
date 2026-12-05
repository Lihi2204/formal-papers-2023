# Uncertainty Quantification in Coastal Aquifers Using the Multilevel Monte Carlo Method

Formalization in Lean 4 (`v4.36.0`) of Alexander Litvinenko, Dmitry Logashenko, Raul Tempone,
Ekaterina Vasilyeva, and Gabriel Wittum, *"Uncertainty quantification in coastal aquifers using the
multilevel Monte Carlo method"* (`arXiv:2302.07804v1`).

## Formalization Notes

The notes below record a statement discrepancy identified while formalizing Alexander Litvinenko,
Dmitry Logashenko, Raul Tempone, Ekaterina Vasilyeva, and Gabriel Wittum, *"Uncertainty quantification
in coastal aquifers using the multilevel Monte Carlo method"* (`arXiv:2302.07804v1`,
`Henry_problem_under_uncertainty.tex`).

### 1. Variance Subscript in Definition 1

- **Source location**: `arXiv:2302.07804v1`, Section 3, Definition 1,
  `Henry_problem_under_uncertainty.tex`, line 653.
- **Source statement**: After defining the level-$\ell$ sample mean
  $Y_\ell = m_\ell^{-1} \sum_{i=1}^{m_\ell} (g_\ell^{(\ell, i)} - g_{\ell-1}^{(\ell, i)})$
  and the full multilevel estimator $Y = \sum_{\ell=0}^L Y_\ell$, Definition 1 states:
  $$\mathbb{E}[Y] = \mathbb{E}[g_L], \qquad
    \mathbb{V}[Y_\ell] = \sum_{\ell=0}^L m_\ell^{-1} V_\ell, \qquad
    V_\ell \equiv \mathbb{V}[g_\ell - g_{\ell-1}].$$
- **Note**: The left-hand side of the variance identity carries the level subscript $\ell$
  ($\mathbb{V}[Y_\ell]$, which also collides with the summation index $\ell$ on the right-hand
  side) rather than the full estimator $Y$. For $m_\ell \ge 1$ independent copies of
  $g_\ell - g_{\ell-1}$ with variance $V_\ell$, the variance of the single-level sample mean
  $Y_\ell$ is $\mathbb{V}[Y_\ell] = m_\ell^{-1} V_\ell$, whereas the sum
  $\sum_{\ell=0}^L m_\ell^{-1} V_\ell$ equals $\mathbb{V}[Y]$, the variance of the full multilevel
  estimator $Y = \sum_{\ell=0}^L Y_\ell$.
- **Formal counterexample**:
  `Papers.arxiv_2302_07804.erratum_def1_variance_subscript_counterexample` in
  [MLMCTheory.lean](Papers/arxiv_2302_07804/MLMCTheory.lean) constructs an explicit Rademacher infinite-product probability
  space (`Measure.infinitePi`) with $L = 1$, $m_0 = m_1 = 1$, and $V_0 = V_1 = 1$, proving that all
  hypotheses of Definition 1 hold while
  $$\mathbb{V}[Y_0] = 1 \neq 2 = \sum_{\ell=0}^1 m_\ell^{-1} V_\ell.$$
- **Amended statements**:
  - `Papers.arxiv_2302_07804.variance_mlmcLevelSampleMean_eq` in
    [MLMCTheory.lean](Papers/arxiv_2302_07804/MLMCTheory.lean): $\mathrm{Var}_\mu(Y_\ell) = m_\ell^{-1} V_\ell$.
  - `Papers.arxiv_2302_07804.variance_mlmcFullEstimator_eq` in
    [MLMCTheory.lean](Papers/arxiv_2302_07804/MLMCTheory.lean): $\mathrm{Var}_\mu(Y) = \sum_{\ell=0}^L m_\ell^{-1} V_\ell$.

## Source & Attribution

- **Title**: *Uncertainty quantification in coastal aquifers using the multilevel Monte Carlo method*
- **Author(s)**: Alexander Litvinenko, Dmitry Logashenko, Raul Tempone, Ekaterina Vasilyeva, Gabriel Wittum
- **Copyright**: Copyright © 2023 Alexander Litvinenko, Dmitry Logashenko, Raul Tempone, Ekaterina Vasilyeva, Gabriel Wittum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.07804 (`arXiv:2302.07804v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2302_07804` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s:

- **Variable-density Henry PDE & Kozeny–Carman constitutive theory**: models the 2D coastal aquifer
  $\mathcal{D} = [0, 2] \times [-1, 0] \subset \mathbb{R}^2$, its Lebesgue measure `2`, boundary
  segments, linear brine density $\rho(c) = \rho_0 + (\rho_1 - \rho_0)c$, isotropic molecular
  diffusion $\mathbf{D} = \phi D \mathbf{I}$, Kozeny–Carman permeability
  $K(\phi) = \kappa_{KC} \frac{\phi^3}{1 - \phi^2}$, strict convexity of $K$ on $(0, 1)$, strict
  Jensen inequality $K(\mathbb{E}[\phi]) < \mathbb{E}[K(\phi)]$ for non-constant random porosity
  fields, variable-density Darcy velocity, boundary/initial conditions, classical solution
  structures, the 12 observation well locations, and explicit analytical steady and time-dependent
  witnesses.
- **Spatio-temporal mesh hierarchy & solver complexity**: formalizes the regular quadrilateral
  degree-of-freedom hierarchy $n_\ell = 2(32 \cdot 2^\ell + 1)(16 \cdot 2^\ell + 1)$, temporal
  step counts $r_\ell = r_0 2^\ell$, step sizes $\tau_\ell = T / r_\ell$, exact verification of
  the adaptive time-stepping benchmark table (`ℓ = 0, …, 5`), two-sided bounds, asymptotic
  refinement ratios (`4` in space, `8` in space-time work), and $\mathcal{O}(2^{(d+1)\gamma\ell})$
  work scaling ($d = 2, \gamma = 1$).
- **Multilevel Monte Carlo theory**: formalizes two-level MLMC unbiasedness and Cauchy–Schwarz
  optimal sample ratio, multilevel telescoping expectation, cost–variance Lagrangian and optimal
  sample allocation, level sample means, full multilevel estimators, exact variance and MSE
  bias–variance decomposition, a Rademacher infinite-product counterexample for the Definition 1
  variance subscript typo, and the three-regime MLMC complexity theorem together with single-level
  Monte Carlo domination.
- **Stochastic Henry problem & MLMC witness**: formalizes the freshwater integral QoI $Q_{FW}$, the
  two-layer random porosity field $\phi(\mathbf{x}, \boldsymbol{\xi})$, uncertain freshwater
  recharge $\hat{q}_{\mathrm{in}}(\xi_3)$, stochastic Kozeny–Carman permeability, the product uniform
  probability measure on $[-1, 1]^3$, exact coordinate and field moments, strict Jensen gap,
  earliest threshold-hitting time QoIs, 2D space-time MLMC complexity, sharpness of the $(d+1)\gamma = 3$
  work exponent, and a concrete non-degenerate intended-domain MLMC witness.
- **Scope boundary**: Weak and strong PDE discretization convergence rates are taken as explicit
  hypotheses in the general MLMC complexity theorems and instantiated unconditionally on a concrete
  stochastic Henry family in `stochasticHenry_mlmc_witness`; empirical `ug4` parallel cluster runs
  and sample-count tables are external numerical experiments rather than Lean-executed PDE solves.

## Section-to-Module Mapping

| Source Section (`arXiv:2302.07804v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | [arxiv-2302.07804.lean](Papers/arxiv_2302_07804/) | Exports all `Papers.arxiv_2302_07804` submodules |
| Sections 2.1–2.2, Table 1, Eqs. (1)–(10) | [HenryPDE.lean](Papers/arxiv_2302_07804/HenryPDE.lean) | `HenryParams`, `henryDomain2D`, `henryKozenyCarman`, `strictConvexOn_kozenyCarmanPerm`, `henryKozenyCarman_integral_lt`, `HenrySolution`, `SteadyHenryFlow`, `henryMonitoringPoints`, `exists_steadyHenryFlow` |
| Section 2.3, Eq. (11), Table 2 | [MeshComplexity.lean](Papers/arxiv_2302_07804/MeshComplexity.lean) | `henryGridDofs`, `henryTimeSteps`, `henryTimeStepSize`, `henryLevelWork`, `henryGridDofs_table2`, `henryTimeSteps_table2`, `henryTimeStepSize_table2`, `tendsto_henryLevelWork_ratio` |
| Section 3, Eqs. (12)–(21), Def. 1, Thm. 2 | [MLMCTheory.lean](Papers/arxiv_2302_07804/MLMCTheory.lean) | `twoLevelMLMCEstimator`, `twoLevelMLMC_optimal_ratio`, `mlmcLagrangeFunctional`, `mlmcOptimalSampleAllocation`, `mlmcFullEstimator`, `variance_mlmcFullEstimator_eq`, `meanSquaredError_mlmcFullEstimator_eq`, `erratum_def1_variance_subscript_counterexample`, `costMLMC_theorem`, `costMLMC_le_mcCost` |
| Section 4, Eqs. (22)–(25) | [StochasticHenry.lean](Papers/arxiv_2302_07804/StochasticHenry.lean) | `freshwaterIntegralQoI`, `henryRandomPorosity`, `henryRandomRecharge`, `henryRandomPermeability`, `uniformCubeMeasure`, `integral_henryRandomPorosity_eq`, `henryRandomPermeability_integral_lt`, `earliestThresholdTime`, `stochasticHenry_mlmc_complexity`, `stochasticHenry_mlmc_witness` |
| Section 3 (Definition 1) | `## Formalization Notes` | Formal analysis and counterexample for Definition 1 variance subscript |
