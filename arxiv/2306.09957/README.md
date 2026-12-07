# Formalization of *Stable nodal projection method on octree grids* (`arXiv:2306.09957v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Stable nodal projection method on octree grids*
- **Author(s)**: Matthew Blomquist, Scott R. West, Adam L. Binswanger, Maxime Theillard
- **Copyright**: Copyright © 2023 Matthew Blomquist, Scott R. West, Adam L. Binswanger, Maxime Theillard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.09957 (`arXiv:2306.09957v1`); DOI: https://doi.org/10.1016/j.jcp.2023.112695; arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source Paper

- **Title**: *Stable nodal projection method on octree grids*
- **Authors**: Matthew Blomquist, Scott R. West, Adam L. Binswanger, and Maxime Theillard
- **Publication**: *Journal of Computational Physics*, DOI `10.1016/j.jcp.2023.112695`
- **arXiv identifier**: `arXiv:2306.09957v1` (staged LaTeX source
  `main.tex`, submitted 2023-06-16)

## Scope

This formalization proves all analytical and discrete mathematical statements, operator
factorizations, stability theorems, and exact analytical/discretization formulas in the
compiled source (`main.tex`) with zero `sorry`s, all strictly
inside `namespace Papers.arxiv_2306_09957`:

- **Section 2.3**: Exact discrete projection operator properties (idempotence, divergence-freeness,
  symmetry, Pythagorean orthogonality, and $L^2$-contraction).
- **Section 2.5**: Continuous 2D Schwarz commutation ($\Delta \nabla \phi = \nabla \Delta \phi$),
  the pressure reconstruction formula $p = (\rho / \Delta t)\phi - \mu \Delta \phi + C$, and a
  non-degenerate intended-domain witness (`pressure_reconstruction_witness`).
- **Section 3.1**: Iterated nodal projection limit idempotence, limit eigenvalue $\{0, 1\}$
  characterization (`matrixPow_limit_eigenvalue_zero_or_one`,
  `nodalProjection_limit_eigenvalue_zero_or_one`), eigenvalue limit dichotomy ($\mu = 1$ or
  $|\mu| < 1$), incompressible $1$-eigenspace characterization, symmetry-conditional orthogonality
  of the limit, and an explicit non-uniform Dirichlet stencil counterexample to unconditional
  orthogonality.
- **Section 3.2.1**: Concrete 2D uniform periodic Cartesian staggered, interpolation, and collocated
  operators on `ZMod N × ZMod N` with spacing $h > 0$; exact transpose and factorization identities;
  both $L^\infty$ and $L^2$ operator-norm contraction bounds on $\mathcal{I}_E^N$; periodic Poisson
  solver and pinning invariance; energy dissipation, $L^2$-contraction, spectrum containment in
  $[0, 1]$, convergence of $\mathcal{P}_N^k$ to the orthogonal projection onto $\ker(\mathcal{D}_N)$;
  and concrete witnesses on $N = 2$ and $N = 3$ grids.
- **Sections 3.3.1–3.3.4**: Min–Gibou third-order ghost-node interpolation and bivariate quadratic
  exactness; adaptive nodal Laplacian, gradient, and divergence stencils with exact polynomial
  accuracy orders (including the first-order non-uniform divergence witness); general finite 2D
  ghosted quadtree structure `AdaptiveGrid2D` with exact matrix factorizations
  ($\mathcal{L}_N = \mathcal{D}\mathcal{G}\mathcal{I}_N^{\tilde{N}}$,
  $\mathcal{D}_N = \mathcal{D}\mathcal{I}_{\tilde{N}}^{\tilde{E}}\mathcal{I}_N^{\tilde{N}}$,
  $\mathcal{G}_N = \mathcal{I}_{\tilde{E}}^N\mathcal{G}\mathcal{I}_N^{\tilde{N}}$) and failure of
  negative-transpose symmetry on non-uniform edges; ghosted-edge staggered projection
  $\mathcal{P}_{\tilde{E}}$ idempotence, intertwining with $\mathcal{M} = I - \mathcal{I}_p\mathcal{Q}_{\tilde{E}}$,
  compressible eigenvalue transfer, power expansion of $\mathcal{M}^k$, spectral-radius and
  $L^2$-norm sufficient stability theorems, stochastic round-trip eigenvalue localization in the
  closed unit disk (`AdaptiveGrid2D.interpRoundTrip_eigenvalue_norm_le_one`), concrete periodic
  adaptive quadtree instantiation (`concreteAdaptiveGrid`), joint non-vacuity on
  `nonUniformPeriodicGrid2D`, and a uniform periodic $2 \times 2$ counterexample to the converse of
  $\rho(\epsilon\mathcal{Q}_{\tilde{E}}) < 1$.
- **Sections 3.4.1, 4.1.1–4.1.3, & 4.2.1**: Exact analytical Helmholtz–Hodge decomposition test
  field with homogeneous Neumann boundary conditions on $[0, \pi]^2$; variable-step SLBDF2 weights
  and quadratic exactness; RK2 temporal midpoint interpolation, departure point formulas, and linear
  extrapolation with an explicit $O(\Delta t^2)$ error bound; boundary-correction fixed-point
  characterization (`bcCorrectionStep_eq_self_iff`); and full PDE verification of the 2D analytic
  vortex solution to the forced incompressible Navier–Stokes equations (both pointwise and via the
  canonical `TauCeti.PDE.IsClassicalNavierStokesOn` predicate in
  `isClassicalNavierStokesOn_analyticVortex`).

Note on computational sections: Sections 3.2.2, 3.4.2, 4.1.4, 4.2.2–4.2.3, and 5 report C++ solver
experiments, numerical eigenvalue density plots, empirical convergence tables, and 2D/3D CFD
validation simulations rather than mathematical theorems.

## Module Structure

| Module | Paper Sections | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2306_09957.Defs` | §§3.3.1–3.3.2 | `ghostNodeInterp`, `stencilLaplacian`, `stencilDiv`, `stencilGradX`, `stencilGradY`, `AdaptiveGrid2D`, `AdaptiveGrid2D.nodalLaplacianMat`, `AdaptiveGrid2D.nodalDivMat`, `AdaptiveGrid2D.nodalGradMat` |
| `Papers.arxiv_2306_09957.ProjectionOperators` | §§2.3, 3.1 | `nodalProjection`, `nodalProjection_mul_self`, `nodalProjection_norm_le`, `matrixPow_limit_idempotent`, `matrixPow_limit_eigenvalue_zero_or_one`, `nodalProjection_eigenvalue_dichotomy`, `nodalProjection_limit_orthog_of_isSymm`, `exists_oblique_nodalProjection_limit_fin_two` |
| `Papers.arxiv_2306_09957.GhostEdgeStability` | §§3.3.3–3.3.4 | `ghostEdgeProjection`, `ghostEdgeComplement`, `staggeredProjection_eq`, `intertwining_nodalProjection`, `iterOp_pow_succ_eq_sum`, `tendsto_iterOp_of_spectralRadius_lt_one`, `exists_tendsto_iterOp_iff_spectralRadius_lt_one`, `exists_iterOp_tendsto_with_spectralRadius_one_fin_two` |
| `Papers.arxiv_2306_09957.UniformPeriodicOps` | §3.2.1 | `staggeredGrad`, `staggeredDiv`, `interpNodeToEdge`, `interpEdgeToNode`, `nodalDiv`, `nodalGrad`, `nodalLaplacian`, `periodicLaplacianSolve`, `l2_opNorm_interpEdgeToNode_le_one`, `l2_opNorm_interpEdgeToNode_lt_sqrt_two` |
| `Papers.arxiv_2306_09957.UniformPeriodic` | §3.2.1 | `uniformNodalProjection`, `norm_uniformNodalProjection_mulVec_le`, `spectrum_real_uniformNodalProjection_subset_Icc`, `tendsto_uniformNodalProjection_pow`, `uniformNodalProjection_three_not_idempotent`, `staggeredProjResidual_two_spec` |
| `Papers.arxiv_2306_09957.AdaptiveQuadtree` | §§3.3.1–3.3.2 | `ghostNodeInterp_quadratic`, `stencilLaplacian_quadratic`, `stencilGradX_quadratic`, `stencilDiv_affine`, `stencilDiv_not_exact_witness`, `AdaptiveGrid2D.nodalLaplacianMat_eq`, `AdaptiveGrid2D.nodalDivMat_eq`, `AdaptiveGrid2D.nodalGradMat_eq` |
| `Papers.arxiv_2306_09957.AdaptiveStability` | §§3.3.3–3.3.4 | `AdaptiveGrid2D.ghostEdgeProj`, `AdaptiveGrid2D.collocatedProj`, `AdaptiveGrid2D.intertwining_collocatedProj`, `AdaptiveGrid2D.stability_of_spectralRadius_lt_one`, `AdaptiveGrid2D.stability_of_l2_opNorm_lt_inv`, `AdaptiveGrid2D.interpRoundTrip_eigenvalue_norm_le_one` |
| `Papers.arxiv_2306_09957.ConcreteQuadtree` | §3.3 | `concreteAdaptiveGrid`, `concreteAdaptiveGrid_ghostL_eq`, `concreteAdaptiveGrid_ghostR_eq`, `concreteAdaptiveGrid_laplacian_eq`, `concreteAdaptiveGrid_hanging_laplacian_quadratic`, `concreteAdaptiveGrid_staggeredDiv_transpose_ne_neg_grad` |
| `Papers.arxiv_2306_09957.NonUniformWitness` | §§3.1, 3.3.4 | `nonUniformPeriodicGrid2D`, `nonUniformPeriodicGrid2D_spectralRadius_eq`, `nonUniformPeriodicGrid2D_stability`, `nonUniformDirichlet_stencil_matches`, `nonUniformDirichlet_factorizations`, `nonUniformDirichlet_oblique_limit_counterexample` |
| `Papers.arxiv_2306_09957.NavierStokesFormulas` | §§2.5, 3.4.1, 4.2.1 | `pressure_reconstruction`, `pressure_reconstruction_witness`, `projTestVelocityStar_eq_add_grad2D`, `div2D_projTestVelocityExact`, `div2D_analyticVortex`, `analyticVortex_x_momentum`, `analyticVortex_y_momentum`, `isClassicalNavierStokesOn_analyticVortex` |
| `Papers.arxiv_2306_09957.TemporalDiscretization` | §§4.1.1–4.1.3 | `slbdf2Deriv_quadratic`, `halfStepInterp_affine`, `midStepInterp_affine`, `extrapNextVel_error_bound`, `bcCorrectionStep_eq_self_iff`, `rk2DeparturePoint_autonomous_linear` |
| `Papers.arxiv_2306_09957.Main` | §§2.3, 3.1–3.3 | `uniformNodalProjectionLimit_orthog`, `uniformStaggeredProjection`, `l2_opNorm_uniformStaggeredProjection_le_one`, `uniformPeriodic_two_iterOp_counterexample`, `concreteAdaptiveGrid_intertwining_collocatedProj`, `concreteAdaptiveGrid_hanging_laplacian_eq_laplacian2D`, `concreteAdaptiveGrid_hanging_grad_eq_grad2D` |
| `Papers.arxiv_2306_09957` | Umbrella | Re-exports all modules above |

## Formalization Notes

### 1. Non-Orthogonality of the Iterated Limit on Non-Symmetric Grids (Section 3.1)

- **Source location**: `main.tex`, Section `\label{sec:pres_and_gen_prop}`
  (lines 342–356, `arXiv:2306.09957v1`).
- **Mathematical observation**: Line 342 states that if the iterated nodal projection $\mathcal{P}_N^k$
  converges as $k \to \infty$, then "it must converge to the canonical orthogonal projection" onto
  the discrete incompressible subspace $\ker(\mathcal{D}_N)$. The subsequent proof (lines 344–356)
  establishes that $\mathcal{P}_N^\infty$ is an idempotent projection onto the $1$-eigenspace
  $\ker(\mathcal{P}_N - \mathcal{I}) = \ker(\mathcal{D}_N)$, which need not be orthogonal (i.e.,
  symmetric) when $\mathcal{P}_N$ itself is not symmetric—precisely the adaptive/non-uniform
  setting where $\mathcal{D}^T \neq -\mathcal{G}$ (line 446).
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2306_09957.nonUniformDirichlet_oblique_limit_counterexample`
    (`Papers/arxiv_2306_09957/NonUniformWitness.lean`) constructs the 3-interior-node non-uniform
    Dirichlet grid on $[0, 5]$ with spacings $[1, 1, 2, 1]$ using the paper's exact nodal
    Laplacian, divergence, and gradient stencils (`nonUniformDirichlet_stencil_matches`,
    lines 476–479) and staggered factorizations (`nonUniformDirichlet_factorizations`). The nodal
    Laplacian $\mathcal{L}_N$ is invertible, $\ker(\mathcal{G}_N) = \{0\}$, and $\mathcal{P}_N^k$
    converges to a rank-1 idempotent projection $\mathcal{P}_\infty$ onto
    $\ker(\mathcal{D}_N) = \mathrm{span}\{(1,0,1)\}$, yet $\mathcal{P}_\infty$ is not symmetric
    (`¬ P_inf.IsSymm`) and fails orthogonality on $X = (0, 1, 0)$ with
    $\langle \mathcal{P}_\infty X, X - \mathcal{P}_\infty X \rangle = -81/128 \neq 0$.
  - A minimal $2 \times 2$ matrix example is also proved in
    `Papers.arxiv_2306_09957.exists_oblique_nodalProjection_limit_fin_two`
    (`Papers/arxiv_2306_09957/ProjectionOperators.lean`).
- **Sharp repaired statements**:
  - Without symmetry, a convergent sequence $\mathcal{P}_N^k \to \mathcal{P}_N^\infty$ converges to
    a (generally oblique) idempotent projection onto $\ker(\mathcal{D}_N)$
    (`Papers.arxiv_2306_09957.nodalProjection_limit_idempotent`,
    `Papers.arxiv_2306_09957.nodalProjection_limit_fixed_iff_and_div_eq_zero`).
  - When $\mathcal{P}_N$ is symmetric (for example on uniform periodic Cartesian grids), the limit
    $\mathcal{P}_N^\infty$ is symmetric and therefore the canonical orthogonal projection onto
    $\ker(\mathcal{D}_N)$ (`Papers.arxiv_2306_09957.isSymm_nodalProjection_limit`,
    `Papers.arxiv_2306_09957.nodalProjection_limit_orthog_of_isSymm`,
    `Papers.arxiv_2306_09957.uniformNodalProjectionLimit_orthog`).

### 2. Converse of the Spectral-Radius Convergence Condition (Section 3.3.4)

- **Source location**: `main.tex`, Section 3.3.4, lines 574–578,
  `\label{eq:stabilitycondition}` (`arXiv:2306.09957v1`).
- **Mathematical observation**: From the exact power identity
  $\mathcal{M}^k = \mathcal{P}_{\tilde{E}}\sum_{i=0}^{k-1}(\epsilon \mathcal{Q}_{\tilde{E}})^i + (\epsilon \mathcal{Q}_{\tilde{E}})^k$
  (line 572), lines 574–577 conclude that "the limit of $\mathcal{M}^k$ as $k \to \infty$ exists if
  and only if $\rho(\epsilon \mathcal{Q}_{\tilde{E}})$, the spectral radius of
  $\epsilon \mathcal{Q}_{\tilde{E}}$, is less than $1$." While the sufficiency ("if") direction
  holds and supplies the paper's sufficient stability condition, the necessity ("only if") direction
  does not hold in general: $\mathcal{M}^k$ can still converge when $1$ is a semisimple eigenvalue
  of $\epsilon \mathcal{Q}_{\tilde{E}}$ whose eigenvectors lie in $\ker(\mathcal{P}_{\tilde{E}})$,
  as occurs for Nyquist checkerboard modes on even-sized uniform periodic grids.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2306_09957.uniformPeriodic_two_iterOp_counterexample`
    (`Papers/arxiv_2306_09957/Main.lean`) evaluates $\mathcal{P}_{\tilde{E}}$,
    $\mathcal{Q}_{\tilde{E}}$, $\mathcal{I}_p$, $\epsilon = I - \mathcal{I}_p$, and
    $\mathcal{M} = I - \mathcal{I}_p \mathcal{Q}_{\tilde{E}}$ directly on the uniform periodic
    $2 \times 2$ Cartesian grid (`ZMod 2 × ZMod 2`, spacing $h = 1$). The staggered projection
    $\mathcal{P}_2$ is symmetric and idempotent with $\mathcal{Q}_2 \neq 0$, and $\mathcal{M}_2 = I$
    so $\mathcal{M}_2^k \to I$ as $k \to \infty$, yet
    $\rho(\epsilon_2 \mathcal{Q}_2) = 1$ (not $< 1$).
  - An abstract $2 \times 2$ witness is also proved in
    `Papers.arxiv_2306_09957.exists_iterOp_tendsto_with_spectralRadius_one_fin_two`
    (`Papers/arxiv_2306_09957/GhostEdgeStability.lean`).
- **Sharp repaired statements**:
  - **Sufficiency**: $\rho(\epsilon \mathcal{Q}_{\tilde{E}}) < 1$ implies
    $\mathcal{M}^k \to \mathcal{P}_{\tilde{E}}(I - \epsilon \mathcal{Q}_{\tilde{E}})^{-1}$ as
    $k \to \infty$ and $|\lambda| < 1$ for every eigenvalue $\lambda \neq 1$ of $\mathcal{M}$ and
    every compressible eigenvalue $\lambda \neq 1$ of $\mathcal{P}_N$
    (`Papers.arxiv_2306_09957.tendsto_iterOp_of_spectralRadius_lt_one`,
    `Papers.arxiv_2306_09957.ghostEdge_convergence_and_compressible_eigenvalues`,
    `Papers.arxiv_2306_09957.AdaptiveGrid2D.stability_of_spectralRadius_lt_one`).
  - **Sharp equivalence**: assuming $1 \notin \sigma(\epsilon \mathcal{Q}_{\tilde{E}})$ (i.e., no
    nonzero fixed vector of $\epsilon \mathcal{Q}_{\tilde{E}}$), $\lim_{k \to \infty} \mathcal{M}^k$
    exists if and only if $\rho(\epsilon \mathcal{Q}_{\tilde{E}}) < 1$
    (`Papers.arxiv_2306_09957.exists_tendsto_iterOp_iff_spectralRadius_lt_one`).

### 3. Minor Typographical Notes in the Compiled TeX

The following minor typographical slips in `main.tex`
(`arXiv:2306.09957v1`) are resolved cleanly in the Lean definitions without altering the
mathematical content:

- Line 300: the external forcing term $\mathbf{f}$ from line 227 is omitted in the copy of the
  discrete momentum equation for $\mathbf{u}^{n+1}$ before subtraction; `pressure_reconstruction`
  retains arbitrary $\mathbf{f}$ (which cancels identically upon subtraction).
- Line 342: $\mathcal{L}_N \neq \mathcal{G}_N \mathcal{D}_N$ reverses the composition order of
  $\mathcal{D}_N \mathcal{G}_N$.
- Line 432: the contraction proof bounds the Euclidean $L^2$ operator norm
  $\|\mathcal{I}_E^N\|_2 < \sqrt{2}$ by appealing to the $L^\infty$ norm of averaging operators;
  `UniformPeriodicOps.lean` proves both $\|\mathcal{I}_E^N\|_\infty \le 1$
  (`norm_interpEdgeToNode_mulVec_le`) and $\|\mathcal{I}_E^N\|_2 \le 1 < \sqrt{2}$
  (`l2_opNorm_interpEdgeToNode_le_one`, `l2_opNorm_interpEdgeToNode_lt_sqrt_two`).
- Line 470: $\phi_{t_b}$ is a subscript typo for $\phi_{r_b}$
  (cf. line 468 and Figure `\label{fig:laplaciannodes}`).
- Line 540: $\mathcal{I}_N^N$ inside the inverse is a superscript typo for $\mathcal{I}_N^{\tilde{N}}$
  (cf. line 531).
- Lines 729–730 (`\label{eq:xnm1d_intermediate}`–`\label{eq:xnm1d_departure}`):
  $\Delta t_n + \Delta t_{n+1}$ is a subscript typo for $\Delta t_n + \Delta t_{n-1}$ (consistent
  with the midpoint interpolation formula on line 735).
