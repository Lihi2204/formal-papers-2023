# Coordinate-adaptive integration of PDEs on tensor manifolds

Formalization in Lean 4 of Alec Dektor and Daniele Venturi, *"Coordinate-adaptive integration of PDEs on tensor manifolds"* (`arXiv:2308.02659`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Coordinate-adaptive integration of PDEs on tensor manifolds*
- **Author(s)**: Alec Dektor, Daniele Venturi
- **Copyright**: Copyright © 2023 Alec Dektor, Daniele Venturi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.02659 (`arXiv:2308.02659`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Included mathematical content**:
  - Curvilinear coordinate diffeomorphisms $\bm{y}(\bm{x}, t)$, transported domains $\Omega_y(t)$, material/convective derivative chain-rule identity `\eqref{total_derivative}`, and two-way PDE equivalence `\eqref{nonlinear_IBVP}` $\leftrightarrow$ `\eqref{total_derivative_PDE}` (Section 2 preamble).
  - Hilbert-space orthogonal tangent/normal decomposition on $L^2(\Omega_y(t))$, normal-residual approximation error bound `\eqref{normal_bound}`, convexity and first variation of the TDVP objective `\eqref{TDVP}`, and Euler–Lagrange optimality conditions `\eqref{linear_system_for_f}`–`\eqref{E-L-scalar}` (Sections 2.1–2.2, Proposition 1).
  - Linear coordinate flows $\bm{y}(\bm{x}, t) = \bm{\Gamma}(t)\bm{x}$ on $\mathrm{GL}_d(\mathbb{R})$, time-dependent tensor ridge functions, symmetric positive-semidefinite $d^2 \times d^2$ normal equations `\eqref{TDVP_linear_system}` for both $C(\dot{\bm{\Gamma}}\bm{y})$ (`\eqref{TDVP_linear}`) and $C_2(\dot{\bm{\Gamma}}\bm{y})$ (`\eqref{functional_2}`), matrix differential equation `\eqref{coordinate_flow_MDE}` and matrix-exponential solutions, coupled PDE `\eqref{coordinate_flow_PDE_linear}`, and exact optimality recovery on the 3D Liouville ridge benchmark (Section 2.2.1, Proposition 2).
  - Analytical identities and exact solutions for the Section 3 PDE benchmarks: normalized rank-1 product Gaussian initial conditions `\eqref{PDF_IC}`, divergence-free 2D Hamiltonian stream-function velocity `\eqref{vrtx_vf}`–`\eqref{ns_eig_fun}`, 3D divergence-free drift `\eqref{drift_3D}` and exact matrix-exponential tensor ridge solution `\eqref{3D_tensor_ridge_soln}` to the 3D Liouville equation, and the 3D Fokker–Planck operator `\eqref{fp-equation}` with positive-definite diagonal diffusion tensor.
- **Out of scope**: Fourier pseudo-spectral spatial discretizations, two-step Adams–Bashforth (AB2) numerical time-stepping runs, and empirical rank/error plots in Section 3.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 preamble (`\eqref{nonlinear_IBVP}`–`\eqref{Qdef}`) | `Papers.arxiv_2308_02659.CoordinateFlow` | `IsCoordFlow`, `flowDomain`, `convectiveDeriv`, `convectiveDeriv_eq_deriv`, `coordFlowOperator`, `pde_along_coordinateFlow`, `pde_from_coordinateFlow`, `isSolutionIBVP_iff_isSolutionFlowPDE`, `travelingWave_joint_verification` |
| Sections 2.1–2.2 (`\eqref{Hilbert}`–`\eqref{E-L-scalar}`, Prop. 1) | `Papers.arxiv_2308_02659.TensorManifoldTDVP` | `L2Domain`, `tangentProj`, `normalProj`, `error_deriv_bound_of_normalBound`, `tdvpCost`, `convexOn_tdvpCost`, `hasDerivAt_tdvpCost`, `isMinOn_tdvpCost_iff`, `tdvp_eulerLagrange_scalar`, `tdvp_eulerLagrange_vec`, `tdvp_normal_eq_zero_of_grad_ne_zero`, `unitCube2_tdvp_nonvacuity` |
| Section 2.2.1 (`\eqref{linear_coordinate_flow}`–`\eqref{coordinate_flow_PDE_linear}`, Prop. 2) | `Papers.arxiv_2308_02659.LinearCoordinateFlow` | `linearFlow`, `linearFlowGL`, `tensorRidgeAnsatz`, `linearTdvpCost`, `linearTdvpMatrix`, `linearTdvpRhs`, `linearTdvpMatrix_isSymm`, `linearTdvpMatrix_quadForm_nonneg`, `isMinOn_linearTdvpCost_iff_scalar`, `isMinOn_linearTdvpCost_iff_matrix`, `linearTdvpSystem_of_eulerLagrange`, `linearTotalDerivCost`, `isMinOn_linearTotalDerivCost_iff_matrix`, `IsLinearCoordFlowMDE`, `expMatrixCurve_isLinearCoordFlowMDE`, `linearCoordFlowMDE_left_inv`, `linearFlowPDE_evolution`, `ridgeLinearRecovery3D` |
| Section 3 (`\eqref{advection_equation}`–`\eqref{fp-equation}`) | `Papers.arxiv_2308_02659.Benchmarks` | `gaussianNormFactor`, `gaussianProductIC`, `gaussianProductIC_rankOne`, `integral_gaussianProductIC_eq_one`, `hamiltonianVelocity2D`, `div_hamiltonianVelocity2D_eq_zero`, `vortexStream2D`, `div_hamiltonianVelocity2D_vortexStream2D_eq_zero`, `driftMatrix3D`, `ridgeFlowMatrix3D`, `tensorRidgeSoln3D`, `tensorRidgeSoln3D_solves_liouville`, `fpDiffusion3D`, `fpDiffusion3D_posDef`, `fokkerPlanckOperator3D_eq` |
| Top-level export | `Papers.arxiv_2308_02659` | Public re-export of all four modules above |
