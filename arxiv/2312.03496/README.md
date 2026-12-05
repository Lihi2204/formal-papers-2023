# Variational Formulations of the Strong Formulation (`arXiv:2312.03496`)

Lean 4 (`v4.36.0`) formalization of Kent-Andre Mardal, Jarle Sogn, and Marius Zeinhofer, *Variational Formulations of the Strong Formulation - Forward and Inverse Modeling using Isogeometric Analysis and Physics-Informed Networks* (`arXiv:2312.03496`, `main.tex`).

## Formalization Notes

All substantive theorem statements in `main.tex` (`arXiv:2312.03496`) hold as formalized, with one mathematical condition repair in Theorem 2 and four minor manuscript sign/notation slips noted below for traceability:

- `main.tex:157`: in the Green's lemma expansion inside the proof of Theorem 1, the third term is printed with a leading minus sign (`- (\partial_{\mathbf{n}}(-\Delta u - f) + \alpha^2(u - g), v)_{\partial\Omega}`), whereas Green's second identity yields a plus sign matching the boundary condition in Eq. (8) (`\alpha^2 u - \partial_{\mathbf{n}}\Delta u = \alpha^2 g + \partial_{\mathbf{n}} f`).
- `main.tex:243, 263, 270`: Theorem 2 prints the condition $1/\gamma < \beta$ where the Braess penalty-vs-multiplier-norm bound $\gamma^{-2}\|\lambda\|_{L^2(\Omega)}^2 \le \beta^{-2}\|\lambda\|_{L^2(\Omega)}^2 = \|\lambda\|_{M_\beta}^2$ requires $1/\gamma \le 1/\beta$ (equivalently $0 < \beta \le \gamma$, `|β / γ| ≤ 1`). Fixed-parameter well-posedness (`existsUnique_inverseSaddle`, `existsUnique_inverseReduced`, `existsUnique_minOn_inverseFunctional`) holds unconditionally for all $\beta > 0, \gamma > 0$ (hence whenever $1/\gamma < \beta$); parameter-uniform stability in $V_\beta \times G_\beta \times M_\beta$ (`norm_inverseSaddle_le_of_le`, `norm_discreteInverseSaddle_le_of_le`) is proved under $0 < \beta \le \gamma$, while Remark 1 (`InverseRobust.lean`) removes all parameter restrictions with uniform stability constant `14` across all $\beta > 0, \gamma > 0$.
- `main.tex:257–261`: the inf–sup test choice $(\hat{u}, \hat{f}) = (0, \mu)$ produces $(-\Delta \hat{u} - \hat{f}, \mu)_\Omega = -\|\mu\|_{L^2(\Omega)}^2$; taking $(\hat{u}, \hat{f}) = (0, -\mu)$ yields $+\|\mu\|_{L^2(\Omega)}^2$ and inf–sup ratio $+\|\mu\|_{M_\beta}$, as formalized in `inverseConstraintForm_flip_satisfiesInfSupWith`.
- `main.tex:341`: writes $A M^{-1} A = \Delta^2$ for the symmetric Schur-complement operator $A^T M^{-1} A$ representing the weak $\Delta^2$ bilinear form (`galerkin_schur_laplacian_sq_eq`).
- `main.tex:452`: writes $\Omega = (0, 1)$ in Example 2 with a typographical omission of the exponent $^2$ on the two-dimensional unit square $\Omega = (0, 1)^2$.

## Source & Attribution

- **Title**: *Variational Formulations of the Strong Formulation - Forward and Inverse Modeling using Isogeometric Analysis and Physics-Informed Networks*
- **Author(s)**: Kent-Andre Mardal, Jarle Sogn, Marius Zeinhofer
- **Copyright**: Copyright © 2023 Kent-Andre Mardal, Jarle Sogn, Marius Zeinhofer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03496 (`arXiv:2312.03496`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2312_03496.lean`](Papers/arxiv_2312_03496/) (`Papers.arxiv_2312_03496`, declarations in `namespace Papers.arxiv_2312_03496`).
- Reusable saddle-point foundation module in `PaperLib`:
  - [`PaperLib.NumericalAnalysis.SaddlePoint.PenalizedSaddlePoint`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/SaddlePoint/PenalizedSaddlePoint.lean): continuous well-posedness and parameter-uniform inf–sup stability for symmetric positive-semidefinite penalized mixed saddle-point systems on real Hilbert spaces following Braess's stability framework.

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Spaces.lean`](Papers/arxiv_2312_03496/Spaces.lean) | Section 1 (lines 92–120), Section 2 (line 124), Section 3 (lines 212, 270–272) | `WeightedLpSpace`, `ControlSpace`, `MultiplierSpace`, `robustWeight`, `RobustMultiplierSpace`, `h2ZeroTraceSubmodule`, `H2ZeroTraceSpace`, `EllipticH2Regularity`, `WeightedH20Space`, `WeightedBoundaryH2Space`, `WeightedBoundaryH2Space.ofContDiff` |
| [`ForwardProblem.lean`](Papers/arxiv_2312_03496/ForwardProblem.lean) | Section 2, Theorem 1, Eqs. (1)–(2), (6), (7)–(9) (lines 70–75, 123–164) | `forwardFunctional`, `IsForwardVariationalSolution`, `isMinOn_forwardFunctional_iff_variational`, `existsUnique_forwardVariational`, `existsUnique_isMinOn_forwardFunctional`, `forwardSolution`, `norm_forwardSolution_le`, `normalDeriv`, `IsForwardStrongSolution`, `forward_green_identity`, `isForwardVariational_of_strong`, `isMinOn_of_strong`, `isForwardStrong_biharmonic_of_variational` |
| [`ForwardConverse.lean`](Papers/arxiv_2312_03496/ForwardConverse.lean) | Section 2, Theorem 1 converse, Eqs. (6)–(9) (lines 133–161) | `HasLocalC2ReducedBoundary`, `isForwardStrong_laplacian_bdy_of_variational`, `isForwardStrong_robin_bdy_of_variational`, `isForwardStrong_of_variational`, `isForwardVariational_iff_strong`, `hasLocallyFinitePerimeterOn_ball`, `reducedBoundary_ball_eq_sphere`, `outerNormal_ball_eq_of_mem_sphere`, `hasLocalC2ReducedBoundary_ball` |
| [`InverseProblem.lean`](Papers/arxiv_2312_03496/InverseProblem.lean) | Section 3, Theorem 2, Eqs. (3)–(4), (10)–(14) (lines 81–86, 206–265) | `inverseFunctional`, `IsInverseReducedSolution`, `IsInverseSaddleSolution`, `isMinOn_inverseFunctional_iff_reduced`, `isInverseReduced_iff_exists_saddle`, `inversePrimalForm_coercive_on_ker`, `inverseConstraintForm_flip_satisfiesInfSupWith`, `existsUnique_inverseSaddle`, `norm_inverseSaddle_le_of_le`, `existsUnique_inverseReduced`, `existsUnique_minOn_inverseFunctional` |
| [`InverseRobust.lean`](Papers/arxiv_2312_03496/InverseRobust.lean) | Section 3, Remark 1 (parameter-robust spaces, lines 267–273) | `robustWeight_div_gamma_lt_one`, `IsRobustInverseSaddleSolution`, `robustInverseSaddleForm`, `robustInverseSaddleForm_satisfiesInfSupWith`, `existsUnique_robustInverseSaddle`, `norm_robustInverseSaddle_le`, `norm_robustInverseSaddle_le_data` |
| [`Discretization.lean`](Papers/arxiv_2312_03496/Discretization.lean) | Section 3 (`Z`, `Z_h`, conforming discretizations, Eq. (15), and `A^T M⁻¹ A = Δ²`, lines 275–350) | `continuousKernel`, `discreteKernel`, `discreteKernel_subset_continuousKernel_of_laplacian_mem`, `discreteKernel_subset_continuousKernel_of_neg_laplacian_mem_control`, `IsDiscreteInverseSaddleSolution`, `existsUnique_discreteInverseSaddle`, `norm_discreteInverseSaddle_le_of_le`, `IsDiscreteBlockSaddleSolution`, `IsDiscreteSchurSystem`, `exists_isDiscreteBlockSaddleSolution_iff_schur`, `galerkin_rayleigh_upper_bound`, `galerkin_schur_laplacian_sq_eq` |
| [`Examples.lean`](Papers/arxiv_2312_03496/Examples.lean) | Section 4, Examples 1–3 (lines 353–536) | `unitSquareBox`, `obsSubdomainBox`, `ex1Sol`, `ex1Source`, `laplacian_ex1Sol`, `biharmonic_ex1Sol`, `ex1Sol_neumann_boundary`, `ex1Sol_strong_form_and_zero_objective`, `ex2Sol`, `ex2Prior`, `ex2Sol_dirichlet_boundary`, `exists_ex2Sol_mem_h2ZeroTraceSubmodule`, `ex2Sol_nonzero_normal_deriv`, `neg_laplacian_ex2Sol`, `ex2_exact_optimality`, `tensorPolySpace`, `polynomial_laplacian_containment`, `polynomial_laplacian_containment_oneD`, `tanhSecondDeriv`, `shallowNet`, `shallowTanhNet`, `laplacian_shallowTanhNet`, `neg_laplacian_shallowTanhNet_eq_shallowNet` |
| [`NonVacuity.lean`](Papers/arxiv_2312_03496/NonVacuity.lean) | Non-vacuity witnesses for Sections 1 and 3 | `unitIntervalOpens`, `obsIntervalOpens`, `ellipticH2Regularity_unitIntervalOpens`, `exists_nondegenerate_inverse_witness` |

## Scope Notes

- **Dirichlet trace-zero state space**: `H2ZeroTraceSpace Ω` formalizes the manuscript's $H_0^2(\Omega) := H^2(\Omega) \cap H_0^1(\Omega)$ (`main.tex`, lines 115, 209, 452) as the closed preimage of `TauCeti.w1p0Submodule volume Ω 2` under `TauCeti.Wkp.firstOrderL 1`, enforcing only $u|_{\partial\Omega} = 0$. In [`Examples.lean`](Papers/arxiv_2312_03496/Examples.lean), `exists_ex2Sol_mem_h2ZeroTraceSubmodule` and `ex2Sol_nonzero_normal_deriv` verify that Example 2's solution $\sin(\pi k x)\sin(\pi k y)$ belongs to `H2ZeroTraceSpace unitSquareOpens` with non-vanishing normal derivative on the boundary.
- **Standing regularity assumption**: Elliptic $H^2$-regularity on $\Omega$ (Eq. (5), `main.tex`, lines 116–120) is carried explicitly via `EllipticH2Regularity Ω C` and witnessed unconditionally on $(0, 1) \subset \mathbb{R}$ by `ellipticH2Regularity_unitIntervalOpens` in [`NonVacuity.lean`](Papers/arxiv_2312_03496/NonVacuity.lean).
- **Forward strong–variational equivalence**: For smooth functions on bounded domains of locally finite perimeter with local $C^2$ reduced boundary (`HasLocalC2ReducedBoundary`, witnessed on Euclidean balls by `hasLocalC2ReducedBoundary_ball`), `isForwardVariational_iff_strong` proves full equivalence between the variational problem (Eq. (6)) and all three equations of the strong biharmonic boundary value problem (Eqs. (7)–(9)).
- **Parameter-robust stability (Remark 1)**: `robustInverseSaddleForm_satisfiesInfSupWith`, `norm_robustInverseSaddle_le`, and `norm_robustInverseSaddle_le_data` establish parameter-uniform inf–sup stability with explicit parameter-independent constant `1 / 14` (stability constant `14`) across all $0 < \beta$ and $0 < \gamma$.
- **Numerical tables**: Floating-point error tables (`Tables 1–5`) from numerical IGA and neural-network training runs are empirical illustrations rather than mathematical theorem statements; the exact manufactured solutions, polynomial Laplacian containment, and `tanh`/`tanh''` neural-network representation underlying Examples 1–3 are proved symbolically in [`Examples.lean`](Papers/arxiv_2312_03496/Examples.lean).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2312_03496
```
