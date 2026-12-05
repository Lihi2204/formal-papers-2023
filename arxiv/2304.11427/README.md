# High-Order Implicit Shock Tracking Boundary Conditions for Flows with Parametrized Shocks

Lean 4 formalization of `arXiv:2304.11427v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms or unproven hypotheses.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *High-order implicit shock tracking boundary conditions for flows with parametrized shocks*
- **Author(s)**: Tianci Huang, Charles Naudet, Matthew J. Zahr
- **Copyright**: Copyright © 2023 Tianci Huang, Charles Naudet, Matthew J. Zahr (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.11427 (`arXiv:2304.11427v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the continuum governing equations, curvilinear reference-domain
pullbacks, high-order discontinuous Galerkin (DG) discretization, targeted mesh optimization,
many-query and early-terminated parameter continuation algorithms, upstream element removal,
shock-boundary flux conditions, compressible Euler normal-shock theory, and exact 1D space-time
Riemann sweep benchmarks of `arXiv:2304.11427v1`:

- **Formalized continuum, variational, optimization, and analytical benchmark theory (Sections 2–5)**:
  - Steady conservation laws $\nabla \cdot F(U) = S(U)$, Rankine–Hugoniot jump conditions, $C^2$
    reference-to-physical domain diffeomorphisms, the multidimensional nonlinear Piola identity,
    curved-mesh free-stream preservation, pointwise conservation-law pullback equivalence, and
    Nanson normal jump equivalence (`TransformedConservation.lean`).
  - Broken-polynomial $L^2(\bigcup_\kappa K_\kappa)$ equivalence-class DG trial/test spaces
    $\mathcal{V}_h^p$ (`dgSpace`) with pointwise broken-polynomial $L^2$ representatives
    (`dgFnSpace`), continuous piecewise-polynomial domain-mapping spaces $\mathcal{W}_h$
    (`cgSpace`) and $[\mathcal{W}_h]^d$ (`domainMapSpace`) as submodules of
    $C(\bigcup_\kappa K_\kappa, \mathbb{R})$ and $[C(\bigcup_\kappa K_\kappa, \mathbb{R})]^d$,
    exact unconditional polynomial degree-of-freedom dimension formulas (`finrank_dgSpace`,
    `finrank_domainMapSpace`), consistent and conservative reference numerical fluxes, elemental
    Bochner volume/source/boundary integrals, 1D interval and $d$-dimensional box variational
    consistency, curved-mesh box free-stream preservation, and interior-face conservation
    cancellation (`DiscontinuousGalerkin.lean`).
  - Algebraic standard and enriched DG residuals $r(u, x)$ and $R(u, x)$, span-inclusion feasibility
    $R(u, \phi(y)) = 0 \implies r(u, \phi(y)) = 0$, upstream element removal ($K_{\mathrm{up}} \oplus
    K_{\mathrm{down}}$ degree-of-freedom reductions across all four benchmark element counts for
    every polynomial degree $p$, including the exact $1476 \to 756$ count at $p = 2$, and exact
    downstream residual preservation), direct physical-flux vs. Riemann-solver boundary conditions
    across stationary shocks on curved meshes, and a 2-cell 2D space-time advection shock-alignment
    witness proving unique $p = 0$ DG feasibility for every mesh slope $y \in (-1, 1)$ and global
    HOIST optimality if and only if the mesh aligns with the shock (`ShockBoundaryDG.lean`).
  - Targeted mesh DoF isometric splitting $x = (x_c, (y, x_s))$, boundary-preserving and Dirichlet
    PDE-smoothed mesh parametrization $\phi(y)$, the HOIST nonlinear least-squares objective
    $f(u, x) = f_{\mathrm{err}}(u, x) + \kappa^2 f_{\mathrm{msh}}(x)$ with exact Fréchet/gradient
    characterization, positive-definite Levenberg–Marquardt Hessian approximations, and SQP
    $\ell_1$ merit directional descent and step-existence guarantees (`HoistOptimization.lean`).
  - Parametrized HOIST feasibility and solver operators $\Upsilon$, sequential many-query analysis
    (Algorithm 1), fixed-mesh Newton–Raphson flow polishing with local Q-superlinear convergence
    (Remark 1), and early-terminated parameter continuation $\Upsilon_{n, \xi}$ (Algorithm 2) with
    certified iteration-budget bounds (`HoistContinuation.lean`).
  - Steady $d$-dimensional compressible Euler equations, ideal-gas thermodynamic closures,
    first-principles Rankine–Hugoniot derivation of the Rayleigh–Pitot stagnation-pressure formula
    and strict supersonic total-pressure loss, certified rational brackets for the $M_\infty = 3$
    ($T_0 = 2, H_0 = 7, p_{02} \in (12.0609, 12.0610)$) and $M_\infty = 10$
    ($T_0 = 15, H_0 = 52.5, p_{02} \in (129.2169, 129.2170)$) cylinder and sphere benchmarks,
    1D unsteady space-time Euler equations, and supersonic Mach continuation schedule properties
    (`CompressibleEuler.lean`).
  - Exact star-region velocity-matching equation and unique star pressure $p_\star \in (P_R, P_L)$
    for the parametrized 1D Sod-to-blast Riemann sweep $\mu \in [0, 1]$, exact space-time
    Rankine–Hugoniot shock verification, certified rational brackets matching the Sod ($\mu = 0$:
    shock speed $s \in (1.75, 1.76)$, density ratio $\in (2.12, 2.13)$) and blast ($\mu = 1$:
    shock speed $s \in (5.29, 5.31)$, density ratio $\in (5.68, 5.71)$) benchmarks, and exact
    125-stage star-region, shock, and contact properties along the uniform Sod-to-blast sweep
    (`EulerRiemannSweep.lean`).
- **Scope boundary on empirical CFD simulations and unstructured remeshing heuristics (Section 5)**:
  Discrete Euler CFD solves on the unstructured 2D/3D cylinder, sphere, double-wedge, and
  82-triangle space-time Riemann meshes, adaptive $\kappa$ parameter-tuning heuristics, empirical
  SQP iteration histories, and the stage-60 unstructured triangle remeshing heuristic for the Mach
  2.8–6.8 double-wedge flow over $15^\circ$ and $35^\circ$ ramps are empirical numerical
  experiments in the source paper outside the formalized theorems; all continuum equations,
  Rankine–Hugoniot jump laws, upstream-removal DoF reductions ($229 \to 172$, $491 \to 159$,
  $681 \to 576$, $82 \to 42$), solver positive-definiteness and local convergence guarantees, and
  analytical stagnation and Riemann benchmarks are proved under standard Lean axioms.

## Section-to-Module Mapping

| Source Section (`arXiv:2304.11427v1`) | Lean 4 Module | Key Formalized Results |
|:--- |:--- |:--- |
| §2.1–2.2 (`govern.tex`) | `Papers/arxiv_2304_11427/TransformedConservation.lean` | `IsSteadyConservationSol`, `IsSteadyRankineHugoniot`, `IsDomainDiffeo`, `transformedFlux`, `sum_fderiv_adjugate_defGrad_eq_zero`, `matrixDiv_transformedFlux_const_eq_zero`, `isTransformedConservationSol_iff_isSteadyConservationSol`, `isSteadyRankineHugoniot_transformedFlux_iff` |
| §2.3 (`govern.tex`, Eqs. (8)–(10)) | `Papers/arxiv_2304_11427/DiscontinuousGalerkin.lean` | `dgSpace`, `dgSpaceEquiv`, `finrank_dgSpace`, `cgSpace`, `domainMapSpace`, `finrank_domainMapSpace`, `refLaxFriedrichsFlux`, `directBoundaryRefFlux`, `elemDGWeakResidual`, `isElemDGWeakSol_interval1D`, `isElemDGWeakSol_box`, `isElemDGWeakSol_box_freeStream` |
| §2.3 (Eqs. (11)–(12)), §4.2, §5.1 Remark 2 | `Papers/arxiv_2304_11427/ShockBoundaryDG.lean` | `algDGResidual`, `algEnrichedDGResidual`, `mem_hoistFeasibleSet_of_hoistErrObj_eq_zero`, `finrank_dgSpace_sum_lt`, `finrank_dgElemPolySpace_sum_lt`, `upstreamRemoval_benchmark_dof_reductions`, `algDGResidual_downstream_eq_of_upstream_const`, `refLaxFriedrichsFlux_ne_directBoundaryRefFlux_of_isSteadyRankineHugoniot`, `isHoistGlobalMin_advect_iff` |
| §3 (`opt_form.tex`) | `Papers/arxiv_2304_11427/HoistOptimization.lean` | `meshDofEquiv`, `meshParam`, `pdeSmoothMap`, `pdeMeshParam`, `isMinOn_dirichletSmoothEnergy_iff`, `hoistObj`, `hasGradientAt_hoistObj_packed`, `hoistLMMatrix_posDef`, `IsHoistGlobalMin`, `sqp_l1Merit_directional_descent_neg`, `exists_sqpStep_l1Merit_lt` |
| §4 (`bndmov_solve.tex`, Algorithms 1–2, Remark 1) | `Papers/arxiv_2304_11427/HoistContinuation.lean` | `paramHoistFeasibleSet`, `IsHoistSolverOp`, `manyQueryTrajectory_feasible_of_isHoistSolverOp`, `convergesQSuperlinearlyTo_fixedMeshNewtonIter`, `earlyStopIndex`, `approxHoistOp`, `convergesQSuperlinearlyTo_alg2Continuation_newton`, `alg2TotalIterations_le_budget` |
| §5.1–5.2 (`numexp.tex`, Eqs. (26)–(32)) | `Papers/arxiv_2304_11427/CompressibleEuler.lean` | `eulerSteadyFlux`, `isTransformedConservationSol_eulerSteadyFlux_iff`, `rayleighPitotRatio`, `isSteadyRankineHugoniot_normalShock`, `stagnationPressure_normalShock_eq_rayleighPitot`, `rayleighPitotRatio_mach3_bounds`, `rayleighPitotRatio_mach10_bounds`, `eulerSpaceTimeFlux`, `euler_supersonic_mach_schedule_properties`, `euler_mach2_3_10_schedule_properties` |
| §5.2 (`numexp.tex`, Eqs. (33)–(34)) | `Papers/arxiv_2304_11427/EulerRiemannSweep.lean` | `eulerRiemannPressureFn`, `existsUnique_eulerRiemannStarPressure`, `eulerRiemannStarRightState_isSpaceTimeRankineHugoniot`, `sod_eulerRiemannShockSpeed_mem_Ioo`, `blast_eulerRiemannShockSpeed_mem_Ioo`, `sod_lt_blast_shockSpeed_and_densityRatio`, `sodBlastSchedule_starRegion_properties`, `sodBlastSchedule_125_starRegion_properties` |
| End-to-end synthesis & re-export | `Papers/arxiv_2304_11427.lean` | `directBoundaryRefFlux_eq_transformedFlux_of_rh`, `euler_normalShock_curved_boundaryFlux_discrepancy`, `euler_dg_hoist_parametrized_shock_synthesis` |
