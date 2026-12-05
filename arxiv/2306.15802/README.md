# `arxiv-2306.15802` — Implicit Boundary Conditions in Partial Differential Equations Discretizations: Identifying Spurious Modes and Model Reduction

Lean 4 (`v4.36.0`) formalization under standard Lean axioms of:

> Pascal R. Karam, Bassam Bamieh, *Implicit Boundary Conditions in Partial Differential Equations Discretizations: Identifying Spurious Modes and Model Reduction*, *J. Comput. Phys.* **500** (2024), 112743 (`arXiv:2306.15802`).

## Source & Attribution

- **Title**: *Implicit Boundary Conditions in Partial Differential Equations Discretizations: Identifying Spurious Modes and Model Reduction*
- **Author(s)**: Pascal R Karam, Bassam Bamieh
- **Copyright**: Copyright © 2023 Pascal R Karam, Bassam Bamieh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.15802 (`arXiv:2306.15802`); DOI: https://doi.org/10.1016/j.jcp.2023.112743; J. Comput. Phys. 500 (2024) (Rank #180)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations reside inside `namespace Papers.arxiv_2306_15802` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`Matrix.observabilityMatrix`, `Matrix.unobservableSubmodule`, `Matrix.kalmanBlockEquiv`, `Submodule.principalAngles`, `TauCeti.cosPrincipalAngles`, `Orthonormal.principalCosines_eq_cosPrincipalAngles`, `EuclideanSpace`, `Submodule`, `NormedSpace.exp`, `ContDiff`). The formalization covers all analytical definitions, lemmas, algorithms, and PDE benchmark models in Sections 1–4 and Appendix A of `JCP_revision_final.tex`; empirical MATLAB simulation plots and numerical tables (`Figures 1–5`, `Table 1`) are outside the scope of symbolic theorem proving.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2306_15802.lean` | Public re-export module for all four formalization leaves. |
| `FiniteDAE.lean` | Truncated observability matrices `truncatedObsMatrix` ($\mathcal{O}_k$), monotonicity and Cayley–Hamilton stabilization at $k \ge n$, maximality of $\ker(\mathcal{O}_n)$, continuous-time DAE trajectories `IsDaeSolution`, solvability characterization (Lemma 1), observability block decomposition, and the constraint-free reduced ODE $\dot{y}(t) = (M^{-L} A M) y(t)$ (Lemma 2 and Appendix A). |
| `DAEOperators.lean` | Abstract linear-operator implicit constraint predicate `SatisfiesAllImplicitConstraints` and unobservable submodule `implicitConstraintSubmodule`, invariance and maximality, automatic satisfaction by boundary-conforming eigenfunctions and eigenfunction Galerkin trajectories, and the 1D Dirichlet heat equation hierarchy $\partial_x^{2k}\psi(\pm 1, t) = 0$ (Sections 2 and 2.2). |
| `ModeQuality.lean` | Truncated observability reduction `algFirst_satisfies_truncated_constraints` (Algorithm 1), reconstructed trajectory ODE and boundary-derivative mean-square defects, boundary derivative residual $s = C A M \tilde{v}$ and exactness equivalence (Algorithm 2), Grassmann distance on `Submodule.principalAngles`, orthonormal overlap cosine bridge, and the angle criterion (Algorithm 3) (Sections 3 and 3.2). |
| `PDEExamples.lean` | Canuto hyperbolic PDE system, exact imaginary spectrum $\bar{\lambda}_k = i\frac{3\pi}{8}k$ (`canuto_isEigenvalue_iff`) and collocation matrices (Section 3.1), generalized eigenvalue subspace criterion and plane Poiseuille Orr--Sommerfeld operators (Section 3.2.3), and the 1D acoustic wave equation, implicit boundary conditions, exact modes, initial profiles, and modal truncation (Section 4). |

## Source Correspondence

| Source item (`JCP_revision_final.tex`) | Lean declaration(s) (`Papers.arxiv_2306_15802.*`) | Notes |
|:--- |:--- |:--- |
| Section 2 & 2.2, 1D Dirichlet heat equation (`lines 120–173, 422–478`) | `spatialLaplacian1D`, `dirichletBC`, `IsSmoothHeatSolution`, `heat_iterated_time_deriv_eq_spatial`, `heat_implicit_dirichlet_bc`, `heatUnobservablePred`, `isSmoothHeatSolution_exp_sin_pi_mul` | Equivalence $\partial_t^k \psi = \partial_x^{2k}\psi$, infinite tower $\partial_x^{2k}\psi(\pm 1, t) = 0$, and smooth witness $e^{-\pi^2 t}\sin(\pi x)$. |
| Section 2.1, truncated observability & Cayley–Hamilton (`lines 205–294`) | `truncatedObsMatrix`, `ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo`, `ker_truncatedObsMatrix_anti`, `ker_truncatedObsMatrix_eq_of_le`, `daeSolution_mul_pow_mulVec_eq_zero_of_nonneg` | Bridges to `Matrix.unobservableSubmodule` and `Matrix.observabilityRank`. |
| Section 2.1, Lemma 1 (`lines 295–312`) | `exists_daeSolution_iff_mem_ker_obsMatrix`, `daeSolution_mem_ker_obsMatrix_of_nonneg`, `ker_truncatedObsMatrix_card_isLargestInvariant`, `daeSolution_eq_zero_of_rank_obsMatrix_eq` | DAE solvability iff $z(0) \in \ker(\mathcal{O}_n)$, forward invariance, maximality, and full-rank triviality. |
| Section 2.1 & Appendix A, Lemma 2 (`lines 324–379, 1503–1633`) | `compressedOperator`, `exists_observability_decomposition`, `dae_constraintFree_transformation`, `constraintFree_implies_daeSolution` | Full block decomposition $[N^\top; M_L][Y\; M] = I$ and bidirectional equivalence with $\dot{y} = (M^{-L} A M) y$. |
| Section 2.2, abstract operators & eigenfunction Galerkin (`lines 481–540`) | `SatisfiesAllImplicitConstraints`, `implicitConstraintSubmodule`, `map_op_implicitConstraintSubmodule_le`, `le_implicitConstraintSubmodule_of_invariant`, `satisfiesAllImplicitConstraints_of_isEigenpair`, `satisfiesAllImplicitConstraints_real_galerkin_trajectory`, `satisfiesAllImplicitConstraints_complex_galerkin_trajectory` | Universal satisfaction of $\mathcal{C}\mathcal{A}^k v = 0$ by eigenfunctions and Galerkin combinations. |
| Section 3, Algorithm 1 (`lines 741–770`) | `algFirst_satisfies_truncated_constraints`, `algFirst_mul_eq_zero_of_one_le`, `algFirst_invariant_of_card_le` | Enforces $C A^j M = 0$ for $j < k$ and exact invariance for $k \ge n$. |
| Section 3.1, Canuto hyperbolic system (`lines 791–830`) | `canutoExactEigenvalue`, `IsCanutoEigenpair`, `canutoEigenfunc₁`, `canutoEigenfunc₂`, `canuto_isEigenvalue_iff`, `canutoDiscMatrix`, `canutoDiscBC`, `mem_ker_canutoDiscBC_iff` | Necessary and sufficient characterization $\lambda = i\frac{3\pi}{8}k$ ($k \in \mathbb{Z}$) and block collocation operators. |
| Section 3.2.1, Algorithm 2 (`lines 954–1080`) | `reconstructed_bc_eq_zero`, `reconstructed_ode_defect`, `reconstructed_meanSquare_ode_defect`, `reconstructed_meanSquare_bc_deriv_defect`, `boundaryDerivativeResidual`, `boundaryDerivativeViolation`, `boundaryDerivativeQuality`, `isEigenpair_lift_iff_boundaryDerivativeResidual_eq_zero` | Trajectory defects and boundary derivative residual $\|C A M \tilde{v}\|_2 = 0$ iff $M \tilde{v}$ is an eigenvector of $A$. |
| Section 3.2.2, Algorithm 3 (`lines 1132–1255`) | `complexVecRealSpan`, `complexFamilyRealSpan`, `grassmannDistance`, `grassmannDistance_le_pi_div_two_mul_sqrt_two`, `grassmannDistance_symm`, `grassmannDistance_eq_zero_iff`, `principalCosines_eq_cosPrincipalAngles_of_orthonormal`, `angleCriterion`, `angleCriterion_eq_zero_of_isEigenpair`, `isZeroEigenpair_iff_norm_mulVec_eq_zero` | Built on `Submodule.principalAngles` and `Orthonormal.principalCosines_eq_cosPrincipalAngles`, Grassmann distance (in radians, matching $90\sqrt{2}$ degrees), and zero-eigenvalue norm check. |
| Section 3.2.3, generalized eigenvalues & Orr--Sommerfeld (`lines 1260–1328`) | `IsGenEigenpair`, `IsCompressedGenEigenpair`, `span_real_imag_eq_of_isGenEigenpair`, `isGenEigenpair_lift_of_mem_range`, `poiseuilleBaseFlow`, `orrSommerfeldE`, `orrSommerfeldA`, `orrSommerfeldBC`, `orrSommerfeldBC_orrSommerfeldA_eq_smul` | Coincidence of real 2-planes for $A w = \lambda E w$ ($\lambda \ne 0$) and plane Poiseuille Orr--Sommerfeld operators. |
| Section 4, 1D acoustic wave & modal truncation (`lines 1434–1470`) | `IsSmoothAcousticSolution`, `acoustic_implicit_dirichlet_bc`, `acousticExactEigenvalue`, `acousticEigenPressure`, `acousticEigenVelocity`, `isSmoothAcousticSolution_mode`, `acousticHardIC`, `acousticEasyIC`, `modalTruncationOperator`, `modalTruncationOperator_mulVec_eigenvector` | Implicit boundary conditions $\partial_x^{2k} p(\pm 1, t) = 0$ and $\partial_x^{2k+1} u(\pm 1, t) = 0$, exact modes, initial conditions, and modal reduction $A_r = V_r^L A_1 V_r$. |
