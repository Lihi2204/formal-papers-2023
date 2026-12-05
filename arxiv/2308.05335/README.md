# Match-Based Solution of General Parametric Eigenvalue Problems (`arXiv:2308.05335`)

Formalization in Lean 4 of Davide Pradovera and Alessandro Borghi, *"Match-based solution of general parametric eigenvalue problems"* (`arXiv:2308.05335`, submitted 2023-08-10; published in *Journal of Computational Physics* 519 (2024), 113384).

## Source & Attribution

- **Title**: *Match-based solution of general parametric eigenvalue problems*
- **Author(s)**: Davide Pradovera, Alessandro Borghi
- **Copyright**: Copyright © 2023 Davide Pradovera, Alessandro Borghi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.05335 (`arXiv:2308.05335`); DOI: https://doi.org/10.1016/j.jcp.2024.113384; J. Comp. Phys. (2024), 519
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations reside in `namespace Papers.arxiv_2308_05335` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers the mathematical formulations, matching constructions, asymptotic bifurcation analysis, adaptive predictor-corrector criteria, counterexamples, and benchmark operator models of `ex_article.tex`:
- **Contour-based non-parametric solvers (Section 2)**: nonlinear and parametric eigenvalue problems, local holomorphy, Keldysh's resolvent decomposition in both compact and closure/open-ball forms, analytic filter contour integral cancellation and resolvent polynomial filtering, Beyn's contour moments, Keldysh-moment factorization, block-Hankel observability/controllability factorization, SVD similarity, and circular trapezoidal quadrature exactness.
- **Match-based parametric interpolation and migrations (Section 3)**: exact multiplicity sampling, balanced distance-cost matching and bipartite assignment equivalence, unique affine interpolants, eigenvector-augmented matching loss, unbalanced rectangular matching, projective weighted harmonic mean curves and contour exit cutoffs, multi-point piecewise chaining and finite-only Lagrange extrapolation, and simultaneous exit/entrance migration cancellation.
- **Bifurcations and implicit polynomial representations (Section 4)**: regular crossings vs. defective order-2 bifurcations, two-point and global Lagrange implicit polynomial representations, the relative-gap bifurcation criterion (`\label{eq:bif_tol}`, totalized cleanly for `N < 2` via `WithTop ℝ`), the asymptotic interleaved-star bifurcation proposition, and prohibited-entry bifurcation flagging for both balanced and unbalanced matches.
- **Adaptive predictor-corrector sampling (Section 5)**: midpoint and quarter-point test grids, pointwise matched max-error and count-sensitive refinement criteria, one-step adaptive grid refinement fixed points, and the sub-grid crossing fooling counterexample.
- **Benchmark spectral models (Section 6)**:
  - Cubic bivariate polynomial and companion pencil, including exactness of the order-3 global implicit polynomial representation.
  - Parametric waveguide Robin quadratic eigenvalue problem: domain geometry (following the literal compiled inequality `(x - 1)^2 + y^2 > p` in `ex_article.tex:488`, while documenting that `ex_article-figure11.pdf` plots circular cutouts of radius `p`, i.e. `(x - 1)^2 + y^2 > p^2`), strong and weak variational PDE formulations, Galerkin Gram-matrix assembly (`K`, `C_out`, `M`) and residual equivalence, and lower half-plane spectrum theorems (`lam.im ≤ 0`, and `lam.im < 0` on nontrivial outlet trace) at continuous, matrix-pencil, and assembled Galerkin levels.
  - Delayed-control heat equation: space-time strong PDE formulation, Fourier sine-mode dispersion equivalence, tridiagonal finite-difference matrix pencil with exact discrete sine eigenpairs, and convergence of discrete to continuous dispersion as mesh size `M → ∞`.
  - Parametric radio-frequency gun cavity pencil: slit-plane holomorphy and neighborhood holomorphy over the closed contour disk `Metric.closedBall 30000 15000` (`α = 108.8774`).

Numerical floating-point experiments, finite-element mesh generation, and wall-clock runtime measurements reported in Section 6 are outside the formal scope; instead, the mathematical operators, domains, variational/PDE formulations, and analytical spectral properties of all four benchmark problems are formalized directly.

## Module Map

- `Papers/arxiv_2308_05335.lean`: root module importing and re-exporting all six submodules below.
- `Papers/arxiv_2308_05335/EigenvalueMatching.lean`: exactness and multiplicity sampling, balanced matching loss, bipartite assignment equivalence, metric properties, affine line interpolants, and eigenvector-augmented loss.
- `Papers/arxiv_2308_05335/MigrationAndGrid.lean`: asymmetric rectangular matching, projective weighted harmonic mean curves, contour exit parameter, multi-point piecewise chaining, finite-only Lagrange extrapolation, and simultaneous migration cancellation.
- `Papers/arxiv_2308_05335/ContourSolver.lean`: nonlinear and parametric eigenvalue formulations, Keldysh's theorem (compact, closure, and open-ball forms), analytic filter contour integral and resolvent polynomial identities, Beyn's contour moments, Keldysh/Hankel factorization, SVD similarity, and circular trapezoidal quadrature exactness.
- `Papers/arxiv_2308_05335/Bifurcations.lean`: regular crossings vs. defective bifurcations, two-point and global implicit polynomials, relative-gap bifurcation criterion, interleaved-star asymptotic proposition, and balanced/unbalanced prohibited-entry flagging.
- `Papers/arxiv_2308_05335/AdaptiveSampling.lean`: midpoint and quarter-point test grids, matched max-error and count-sensitive refinement predicates, one-step adaptive refinement fixed points, and the sub-grid crossing fooling counterexample.
- `Papers/arxiv_2308_05335/NumericalExamples.lean`: cubic bivariate companion pencil and exact implicit representation, waveguide Robin strong/weak PDE, Galerkin assembly, and lower half-plane spectrum theorems, delayed-control heat PDE ansatz equivalence, tridiagonal pencil, and mesh convergence, and radio-frequency gun cavity slit-plane holomorphy.
