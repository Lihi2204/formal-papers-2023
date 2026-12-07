# Coordinate-adaptive integration of PDEs on tensor manifolds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alec Dektor and Daniele Venturi, *"Coordinate-adaptive integration of PDEs on tensor manifolds"* (`arXiv:2308.02659`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Coordinate-adaptive integration of PDEs on tensor manifolds*
- **Author(s)**: Alec Dektor, Daniele Venturi
- **Copyright**: Copyright © 2023 Alec Dektor, Daniele Venturi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.02659 (`arXiv:2308.02659v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Included mathematical content**:
  - Curvilinear coordinate diffeomorphisms $\bm{y}(\bm{x}, t)$, transported domains $\Omega_y(t)$, material/convective derivative chain-rule identity Eq. (6), and two-way PDE equivalence Eq. (1) $\leftrightarrow$ Eq. (8) (Section 2 preamble).
  - Hilbert-space orthogonal tangent/normal decomposition on $L^2(\Omega_y(t))$, normal-residual approximation error bound Eq. (16), convexity and first variation of the TDVP objective Eq. (17), and Euler–Lagrange optimality conditions Eq. (18)–Eq. (21) (Sections 2.1–2.2, Proposition 2.1).
  - Linear coordinate flows $\bm{y}(\bm{x}, t) = \bm{\Gamma}(t)\bm{x}$ on $\mathrm{GL}_d(\mathbb{R})$, time-dependent tensor ridge functions, symmetric positive-semidefinite $d^2 \times d^2$ normal equations Eq. (28) for both $C(\dot{\bm{\Gamma}}\bm{y})$ (Eq. (27)) and $C_2(\dot{\bm{\Gamma}}\bm{y})$ (Eq. (33)) with positive-definiteness and minimizer uniqueness when the Gram matrix $\bm{A}_2 \succ 0$, matrix differential equation Eq. (35) and matrix-exponential solutions, coupled PDE Eq. (36), and pullback-invariant optimality recovery on the 3D Liouville ridge benchmark (Section 2.2.1, Proposition 2.2, Section 3.1.2).
  - Analytical identities and exact solutions for the Section 3 PDE benchmarks: normalized rank-1 product Gaussian initial conditions Eq. (38), divergence-free 2D Hamiltonian stream-function velocity Eq. (39)–Eq. (41), 3D divergence-free drift Eq. (42) and exact matrix-exponential tensor ridge solution Eq. (43) to the 3D Liouville equation, and the 3D Fokker–Planck operator Eq. (45) with positive-definite diagonal diffusion tensor.
- **Out of scope**: Fourier pseudo-spectral spatial discretizations, two-step Adams–Bashforth (AB2) numerical time-stepping runs, and empirical rank/error plots in Section 3.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 preamble (Eq. (1)–Eq. (9)) | `Papers.arxiv_2308_02659.CoordinateFlow` | `IsCoordFlow`, `flowDomain`, `convectiveDeriv`, `convectiveDeriv_eq_deriv`, `coordFlowOperator`, `pde_along_coordinateFlow`, `pde_from_coordinateFlow`, `isSolutionIBVP_iff_isSolutionFlowPDE`, `travelingWave_joint_verification` |
| Sections 2.1–2.2 (Eq. (11)–Eq. (21), Proposition 2.1) | `Papers.arxiv_2308_02659.TensorManifoldTDVP` | `L2Domain`, `tangentProj`, `normalProj`, `error_deriv_bound_of_normalBound`, `tdvpCost`, `convexOn_tdvpCost`, `hasDerivAt_tdvpCost`, `isMinOn_tdvpCost_iff`, `tdvp_eulerLagrange_scalar`, `tdvp_eulerLagrange_vec`, `tdvp_normal_eq_zero_of_grad_ne_zero`, `unitCube2_tdvp_nonvacuity` |
| Section 2.2.1 (Eq. (25)–Eq. (36), Proposition 2.2, Section 3.1.2 recovery) | `Papers.arxiv_2308_02659.LinearCoordinateFlow` | `linearFlow`, `linearFlowGL`, `tensorRidgeAnsatz`, `linearTdvpCost`, `linearTdvpMatrix`, `linearTdvpRhs`, `linearTdvpMatrix_isSymm`, `linearTdvpMatrix_quadForm_nonneg`, `isMinOn_linearTdvpCost_iff_scalar`, `isMinOn_linearTdvpCost_iff_matrix`, `linearTdvpSystem_of_eulerLagrange`, `linearTotalDerivCost`, `isMinOn_linearTotalDerivCost_iff_matrix`, `linearTotalDerivMatrix_posDef_iff_injective`, `eq_of_isMinOn_linearTotalDerivCost`, `IsLinearCoordFlowMDE`, `expMatrixCurve_isLinearCoordFlowMDE`, `exp_smul_mul_exp_neg_smul`, `linearCoordFlowMDE_left_inv`, `linearFlowPDE_evolution`, `isCoordFlow_ridgeFlowMatrix3D`, `liouvilleOp3D_comp_ridgeFlow`, `tensorRidgeSoln3D_isSolutionIBVP_and_flowPDE`, `liouvillePullback3DOp`, `ridgeLinearRecovery3D`, `ridgeLinearRecovery3D_unique_nonvacuity`, `ridgeLinearRecovery3D_gaussian_nonvacuity` |
| Section 3 (Eq. (37)–Eq. (45)) | `Papers.arxiv_2308_02659.Benchmarks` | `gaussianNormFactor`, `gaussianProductIC`, `gaussianProductIC_rankOne`, `integral_gaussianProductIC_eq_one`, `hamiltonianVelocity2D`, `div_hamiltonianVelocity2D_eq_zero`, `vortexStream2D`, `div_hamiltonianVelocity2D_vortexStream2D_eq_zero`, `driftMatrix3D`, `ridgeFlowMatrix3D`, `tensorRidgeSoln3D`, `tensorRidgeSoln3D_solves_liouville`, `fpDiffusion3D`, `fpDiffusion3D_posDef`, `fokkerPlanckOperator3D_eq` |

## Formalization Notes

- Every definition and theorem in Sections 2 and 3 (analytical benchmarks) is formalized faithfully against the source preprint under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- In Section 3.1.2, for a rank-1 single-Gaussian initial condition `gaussianProductIC` (Eq. (38)), the $9 \times 9$ Gram matrix $\bm{A}_2$ is singular because infinitesimal weighted rotations around the Gaussian center $-\bm{t}$ preserve level sets; as noted in Section 2.2.1, any solution to the normal equations suffices (and $\bm{\Sigma} = \bm{B}$ achieves zero cost). When the linear-flow basis functions are linearly independent in $L^2(\Omega)$ (equivalently $\bm{A}_2 \succ 0$), `eq_of_isMinOn_linearTotalDerivCost` and `ridgeLinearRecovery3D_unique_nonvacuity` establish strict uniqueness of the minimizer $\bm{\Sigma} = \bm{B}$.
