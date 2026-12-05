# Exact Method of Moments for Multi-Dimensional Population Balance Equations

Lean 4 formalization of Adeel Muneer, Tobias Schikarski, and Lukas Pflug, *Exact Method of Moments for multi-dimensional population balance equations* (`arXiv:2304.10761v1`).

## Source & Attribution

- **Title**: *Exact Method of Moments for multi-dimensional population balance equations*
- **Author(s)**: Adeel Muneer, Tobias Schikarski, Lukas Pflug
- **Copyright**: Copyright © 2023 Adeel Muneer, Tobias Schikarski, Lukas Pflug (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.10761 (`arXiv:2304.10761v1`, version `arXiv:2304.10761v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, equations, and theorems are proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero additional axioms.

- **Formalized mathematical content**:
  - **Section 1 (Definition 1, Eqs. (1)–(2))**: The multi-dimensional population balance continuity equation and component mass-balance coupling (`IsMassBalanceOn`, `IsPopulationBalanceSolution`).
  - **Section 2 (Definition 2, Eqs. (3)–(5))**: The Lagrangian characteristic pullback density, the concentration integral fixed-point problem (`IsConcentrationFixedPoint`), forward and converse eMoM reformulation theorems (`isPopulationBalanceSolution_of_isConcentrationFixedPoint`, `isConcentrationFixedPoint_of_isPopulationBalanceSolution`), and canonical instantiation via nonautonomous Picard characteristic flows (`isMassBalanceOn_nonautFlow_iff_isConcentrationFixedPoint`).
  - **Section 3 (Eqs. (6)–(10))**: Two-species spherical nanoparticle coprecipitation growth kinetics (`coprecipRadiusRate`, `coprecipGrowthRate`, `coprecip_radius_and_fraction_deriv`), size-independent (`n = 0`) and diffusion-limited (`n = -1`) specializations, the analytical characteristic flow (`coprecipCharRadius`, `coprecipCharFraction`, `coprecipCharFlow`), its exact semigroup/cocycle identity (`coprecipCharFlow_comp`), and forward invariance of the admissible shape domain $\mathbb{R}_{\ge x_{\mathrm{n}}} \times [0, 1]$ (`coprecipCharFlow_mem_shapeDomain`).
  - **Section 4 (Eq. (11) & Algorithm 1)**: Quadrature and time-grid discretization, the recursive eMoM time-stepping scheme (`emomScheme`), exact identification of Algorithm 1 trajectories with the two-index discrete characteristic flow (`emomScheme_char_eq_discreteCharFlow`), discrete concentration fixed-point satisfaction (`emomScheme_isDiscreteConcentrationFixedPoint`), discrete shape-domain invariance (`emomScheme_mem_shapeDomain`), and the refinement benchmark initial density (`benchmarkInitialDensity`).
  - **Section 5 (Eqs. (16)–(20))**: Forward characteristic density identities (`charDensity_forward_eq`, `charDensity_forward_eq_div_det`), two-index discrete characteristic flows (`discreteCharFlow`, `discreteCharFlow_comp`) for both $k \le i$ and $k > i$, exact radial agreement on piecewise-constant concentrations (`coprecipCharRadius_eq_discreteCharRadius_of_piecewiseConst`), and discrete backward/forward PBE density approximations (`discretePbeDensityBackward`, `discretePbeDensityForward`, `discretePbeDensityForward_eq_backward`).
  - **Section 6 (Eq. (21))**: Spatial Fréchet differentiability and exact Jacobian determinant of the coprecipitation characteristic flow (`det_fderiv_coprecipCharFlow`, `det_fderiv_coprecipCharFlow_eq_rpow`), coprecipitation mass-balance/fixed-point equivalence (`isMassBalanceOn_coprecip_iff_isConcentrationFixedPoint`), and the inner-particle radial composition profile and spherical-shell conservation law (`innerRadialComposition`, `coprecipCharFraction_eq_shell_integral`, `coprecipCharFraction_eq_half_of_balanced_shell`).
- **Empirical / numerical demonstrations omitted**:
  - MATLAB runtime timings, convergence plots, finite-volume TVD benchmark comparisons (Section 5.1), and numerical Mie scattering extinction spectra (Section 6) are empirical computational demonstrations rather than mathematical theorems and are not formalized.

## Module Structure

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2304_10761.lean`](Papers/arxiv_2304_10761/) | Overview | Re-exports all modules in `Papers.arxiv_2304_10761` |
| [`PopulationBalance.lean`](Papers/arxiv_2304_10761/PopulationBalance.lean) | Sections 1–2, Eq. (16) | `IsMassBalanceOn`, `IsPopulationBalanceSolution`, `IsConcentrationFixedPoint`, `charDensity_solves_pbe_pde`, `isMassBalanceOn_charDensity_iff_isConcentrationFixedPoint`, `charDensity_forward_eq_div_det`, `isMassBalanceOn_nonautFlow_iff_isConcentrationFixedPoint` |
| [`CoprecipitationKinetics.lean`](Papers/arxiv_2304_10761/CoprecipitationKinetics.lean) | Section 3 (Eqs. (6)–(10)) | `coprecipShapeDomain`, `coprecipComponentVol`, `coprecipGrowthRate`, `coprecip_radius_and_fraction_deriv`, `coprecipCharFlow`, `coprecipCharFlow_comp`, `coprecipCharFlow_mem_shapeDomain`, `isCharFlowOn_coprecipCharFlow` |
| [`RadialStructure.lean`](Papers/arxiv_2304_10761/RadialStructure.lean) | Sections 3, 5, 6 (Eq. (21)) | `differentiableAt_coprecipCharFlow`, `det_fderiv_coprecipCharFlow`, `det_fderiv_coprecipCharFlow_eq_rpow`, `isMassBalanceOn_coprecip_iff_isConcentrationFixedPoint`, `innerRadialComposition`, `coprecipCharFraction_eq_shell_integral`, `coprecipCharFraction_eq_half_of_balanced_shell` |
| [`DiscreteEmom.lean`](Papers/arxiv_2304_10761/DiscreteEmom.lean) | Sections 4–5 (Algorithm 1, Eqs. (11), (17)–(20)) | `signedSum`, `discreteCharFlow`, `discreteCharFlow_comp`, `emomScheme`, `emomScheme_char_eq_discreteCharFlow`, `emomScheme_isDiscreteConcentrationFixedPoint`, `discretePbeDensityBackward`, `discretePbeDensityForward`, `discretePbeDensityForward_eq_backward` |
