# Augmented Physics-Informed Extreme Learning Machine to Solve the Biharmonic Equations via Fourier Expansions (`arXiv:2310.13947`)

## Formalization Notes

All items below refer to the compiled preprint `FELM2Biharmonic.tex` (`arXiv:2310.13947`). Each discrepancy has a compiling counterexample and a repaired formalization proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 2 (SLFN Exact Interpolation for Arbitrary $C^\infty$ Activations)

- **Source location**: `FELM2Biharmonic.tex`, Section 2, line 212 (citing Huang et al., 2006).
- **Note**: The text states that for *any* infinitely differentiable activation function $\sigma$, single-hidden-layer feedforward networks (SLFNs) with $N$ hidden nodes can exactly interpolate $N$ distinct samples. This requires non-polynomiality of $\sigma$ (as in Huang et al., 2006): for constant $C^\infty$ activations ($\sigma(x) = 1$, at $N = 2$) and non-constant polynomial $C^\infty$ activations ($\sigma(x) = x$, at $N = 3$), there exist $N$ distinct sample points whose target values cannot be interpolated by any width-$N$ SLFN.
- **Lean formalization (`Papers/arxiv_2310_13947/Activations.lean`)**:
  - Counterexamples: `exists_not_slfn_interpolation_const`, `not_exact_interpolation_const`, `exists_not_slfn_interpolation_id`, `not_exact_interpolation_id`.
  - Amended statement for the Fourier sine activation (`Real.sin`): `exists_sin_exact_interpolation` and `exists_sin_exact_interpolation_points`.

### 2. Section 3.1 (Dirichlet Boundary Residual & Tikhonov Normal Equation)

- **Source location**: `FELM2Biharmonic.tex`, Section 3.1, Equation (8) (`\label{residual}`, line 251) and Tikhonov regularization formula (line 383).
- **Note**:
  1. In Equation (8), the Dirichlet value residual $\mathcal{L}_g(\bm{x}_B^p)$ is printed with $- h(\bm{x}_B^p)$ instead of $- g(\bm{x}_B^p)$, whereas the Dirichlet boundary condition (line 232) and the right-hand side vector $\mathbf{S}_g = (g(\bm{x}_B^1), \dots, g(\bm{x}_B^P))^T$ (line 368) use $g$.
  2. In the Tikhonov regularization formula (line 383), the right-hand factor is printed as $\mathbf{H}\mathbf{S}$ without a transpose, i.e., $(\mathbf{H}^T\mathbf{H} + \lambda \mathbf{I})^{-1}\mathbf{H}\mathbf{S}$, rather than $(\mathbf{H}^T\mathbf{H} + \lambda \mathbf{I})^{-1}\mathbf{H}^T\mathbf{S}$. When $\mathbf{H}$ is rectangular ($M \ne N$), $\mathbf{H}\mathbf{S}$ is not dimensionally conformable; when $\mathbf{H}$ is square and non-symmetric, omitting the transpose fails to minimize $\|\mathbf{H}\bm{\beta} - \mathbf{S}\|_2^2 + \lambda\|\bm{\beta}\|_2^2$.
- **Lean formalization (`Papers/arxiv_2310_13947/ELMCollocation.lean`)**:
  - Counterexamples: `not_dirichletValueResidual_eq_sub_h` and `not_tikhonov_without_transpose`.
  - Amended statements: `dirichletValueResidual`, `pielmDirichletMatrix_mulVec_eq_iff`, `pielmTikhonovSolve`, `pielmTikhonovSolve_isLeast_objective`, and `pielmTikhonovSolve_unique_minimizer`.

### 3. Section 3.2 (Lipschitz Continuity Remark & Strict Bounds for Gaussian / $\tanh$)

- **Source location**: `FELM2Biharmonic.tex`, Section 3.2, Remark 1 (lines 408–418) and line 420.
- **Note**:
  1. Remark 1 states that if $\sigma \in C^1(\mathbb{R})$ satisfies $|\sigma(x)| < 1$ and $|\sigma'(x)| < 1$ for all $x \in \mathbb{R}$, then $|\sigma(x) - \sigma(y)| \le |x - y|$ and $|\sigma'(x) - \sigma'(y)| < |x - y|$ for all $x, y \in \mathbb{R}$. While the first inequality holds (and holds strictly for $x \ne y$), the second inequality fails at $x = y$ ($0 < 0$ is false) and also fails for distinct $x \ne y$ without a second-derivative bound (e.g., $\sigma(x) = \frac{1}{4}\cos(3x)$ at $x = \pi/6, y = 0$).
  2. Line 420 states that the Gaussian activation $\sigma(x) = e^{-x^2}$ and $\tanh(x)$ satisfy both strict bounds $|\sigma(x)| < 1$ and $|\sigma'(x)| < 1$ for all $x \in \mathbb{R}$; at $x = 0$, $e^{-0^2} = 1$ and $\tanh'(0) = 1$, though both satisfy the non-strict $1$-Lipschitz inequality (and strict contraction for $x \ne y$).
- **Lean formalization (`Papers/arxiv_2310_13947/Activations.lean`)**:
  - Counterexamples: `lipschitz_remark_deriv_diagonal_counterexample`, `not_lipschitz_remark_second_ineq`, `lipschitz_remark_deriv_distinct_counterexample`, `not_lipschitz_remark_second_ineq_distinct`, `gaussianAct_fails_strict_value_bound`, `tanh_fails_strict_deriv_bound`.
  - Amended statements: `lipschitz_of_abs_deriv_lt_one`, `strict_lipschitz_of_abs_deriv_lt_one`, `lipschitz_gaussianAct`, `strict_lipschitz_gaussianAct`, `lipschitz_tanh`, `strict_lipschitz_tanh`, and `abs_deriv_sigmoid_sub_lt`.

### 4. Section 4.2 (Printed Source Term in Example 4.2)

- **Source location**: `FELM2Biharmonic.tex`, Section 4.2, Example 4.2 (`\label{2D_Dirichlet_E2}`, line 662).
- **Note**: For $u(x_1, x_2) = \sin(x_1)e^{\cos(x_2)}$, computing $\partial_{x_2}^2 u = (\sin^2(x_2) - \cos(x_2))\sin(x_1)e^{\cos(x_2)}$ yields the mixed-derivative term $-2\sin(x_1)e^{\cos(x_2)}[\sin^2(x_2) - \cos(x_2)]$ in $\Delta^2 u$. Line 662 prints $-2\sin(x_1)e^{\cos(x_2)}[\sin^2(x_2) - e^{\cos(x_2)}]$, replacing $\cos(x_2)$ with $e^{\cos(x_2)}$ inside the bracket.
- **Lean formalization (`Papers/arxiv_2310_13947/Benchmarks.lean`)**:
  - Counterexample: `dirichlet2DE2PrintedRhs_ne_biharmonic` (evaluated at $(\pi/2, 0)$).
  - Amended statement: `biharmonic_dirichlet2DE2Sol` for `dirichlet2DE2Rhs`.

## Source & Attribution

- **Title**: *Augmented physics informed extreme learning machine to solve the biharmonic equations via Fourier expansions*
- **Author(s)**: Xi'an Li, Jinran Wu, Yujia Huang, Zhe Ding, Xin Tai, Liang Liu, You-Gan Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2310.13947 (`arXiv:2310.13947`); arXiv math.NA (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 development formalizes the mathematical formulations, differential-operator identities, activation-function calculus, exact single-hidden-layer feedforward network (SLFN) interpolation theory, collocation linear systems, solver characterizations, and analytical benchmark PDEs of `arXiv:2310.13947` (`FELM2Biharmonic.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical runtime benchmarks and finite-sample numerical experiments reported in the tables and figures of Section 4 are not included; every mathematical definition, analytical PDE/boundary-value formulation, collocation system, solver characterization, and analytical benchmark solution in the paper is formalized and verified. Four minor statement discrepancies identified in the source preprint are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 (Eqs. (1)–(3)) & §4.1 (`REL`) | `Papers/arxiv_2310_13947/Biharmonic.lean` | `biharmonic_eq_sum_diag_add_offDiag`, `biharmonic_ridgeAtom_diag_add_offDiag`, `normalDeriv`, `SolvesBiharmonicDirichlet`, `SolvesBiharmonicNavier`, `biharmonicDirichlet_unique_on_euclideanBox`, `biharmonicNavier_unique_on_euclideanBox`, `relL2Error`, `witness_dirichlet_and_navier` |
| §2 (SLFN interpolation) & §3.2 (Activations & Lipschitz remark) | `Papers/arxiv_2310_13947/Activations.lean` | `lipschitz_of_abs_deriv_lt_one`, `strict_lipschitz_of_abs_deriv_lt_one`, `iteratedDeriv_four_sigmoid`, `iteratedDeriv_four_gaussianAct`, `iteratedDeriv_four_tanh`, `iteratedDeriv_four_sin`, `slfnEval`, `slfnDesignMatrix`, `exists_sin_exact_interpolation`, plus counterexamples `not_lipschitz_remark_second_ineq`, `gaussianAct_fails_strict_value_bound`, `tanh_fails_strict_deriv_bound`, `not_exact_interpolation_const`, `not_exact_interpolation_id` |
| §2 (Eq. (4)) & §3.1 (Eqs. (5)–(11), Algorithm 1) | `Papers/arxiv_2310_13947/ELMCollocation.lean` | `elmMap`, `interiorResidual`, `dirichletValueResidual`, `dirichletNormalResidual`, `navierLaplacianResidual`, `pielmInteriorBlock`, `pielmBoundaryValueBlock`, `pielmBoundaryNormalBlock`, `pielmBoundaryLaplacianBlock`, `pielmDirichletMatrix_mulVec_eq_iff`, `pielmNavierMatrix_mulVec_eq_iff`, `pielm_square_solve_unique`, `pielmPseudoInverse_isLeastSquaresSol`, `pielmTikhonovSolve_isLeast_objective`, `fpielmWitness_exact_dirichlet_collocation` |
| §4.2–§4.3 (Examples 4.1–4.6) | `Papers/arxiv_2310_13947/Benchmarks.lean` | `biharmonic_dirichlet2DE1Sol`, `solvesBiharmonicDirichlet_dirichlet2DE1Sol`, `dirichlet2DE1Sol_unique`, `biharmonic_dirichlet2DE2Sol`, `dirichlet2DE2PrintedRhs_ne_biharmonic`, `biharmonic_dirichlet3DE1Sol`, `solvesBiharmonicNavier_navier2DE1Sol`, `biharmonic_navier2DE2Sol`, `solvesBiharmonicNavier_navier3DE1Sol` |
| Umbrella export | `Papers/arxiv_2310_13947.lean` | Re-exports all four modules above |
