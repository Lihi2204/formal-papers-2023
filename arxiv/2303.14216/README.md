# Two Finite Element Approaches for the Porous Medium Equation (`arXiv:2303.14216v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the continuous formulations, analytical benchmarks, conforming $P_1$
log-density finite element scheme, and mixed $P_0 \times RT_0$ finite element scheme for the porous
medium equation (PME) from Arjun Vijaywargiya and Guosheng Fu.

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing Arjun Vijaywargiya and
Guosheng Fu, *Two Finite Element Approaches for the Porous Medium Equation That Are Positivity
Preserving and Energy Stable* (`arXiv:2303.14216v1`, DOI `10.1007/s10915-024-02642-x`,
`main.tex`), together with the corresponding compiling counterexamples
and amended theorem statements in `Papers/arxiv_2303_14216/`.

### 1. Delaunay Condition and Positive Edge Weights in Uniform Bound Preservation (`main.tex`, Theorem 2.3, lines 385–425)

- **Source statement**: Theorem 2.3 (lines 387 and 424) states that the non-positivity
  argument requires $\omega_{E_{ij}} > 0$ for all $E_{ij} \in \mathcal{E}_h$ and asserts that this
  condition is equivalent to the triangulation $\Omega_h$ being Delaunay. Additionally, (9)
  (line 293) writes $\omega_E^K = \frac{1}{d(d-1)} |\kappa_E^K| \cot \theta_E^K$ without separating
  the $d = 1$ case.
- **Note**:
  1. Even in dimension $d = 2$, a Delaunay triangulation can have boundary edges with strictly
     negative edge weight $\omega_E < 0$ whenever an adjacent boundary triangle has an obtuse angle
     opposite that boundary edge.
  2. In dimensions $d \ge 3$, a Delaunay triangulation can also have negative assembled weights
     $\omega_E < 0$ on interior edges. (In $d = 2$, Delaunay triangulations do satisfy $\omega_E \ge 0$
     on every interior edge, proved in `SimplicialMesh.totalEdgeWeight_nonneg_of_mem_interiorEdges`,
     and on all edges when boundary triangles have non-obtuse angles opposite boundary edges, proved
     in `SimplicialMesh.totalEdgeWeight_nonneg_of_isDelaunay_of_nonobtuse_boundary`.)
  3. In dimension $d = 1$, the codimension-2 opposite face $\kappa_E^K$ does not exist and the
     formula $\omega_E^K = |K|^{-1}$ applies (`localEdgeWeight_dim_one`).
- **Counterexample and formalization**:
  - `obtuseMesh2D` in `Papers/arxiv_2303_14216/DiscreteWitnesses.lean` constructs a single obtuse
    triangle in $\mathbb{R}^2$ with vertices $(0, 0), (2, 0), (1, 1/2)$. It satisfies the Delaunay
    circumsphere condition (`obtuseMesh2D_isDelaunay`), while its longest edge has strictly negative
    weight (`obtuseMesh2D_totalEdgeWeight_neg`, `obtuseMesh2D_not_forall_totalEdgeWeight_nonneg`),
    and `obtuseMesh2D_violates_uniform_bounds` exhibits a concrete discrete step starting in
    $[1, 4/3]$ whose unique solution leaves $[1, 4/3]$.
  - `Papers/arxiv_2303_14216/LogDensityScheme.lean` states and proves Theorem 2.3 (in both
    single-step and `ℕ`-indexed trajectory forms) under the sharp condition
    `∀ e ∈ mesh.edges, 0 ≤ mesh.totalEdgeWeight e` (`uniform_bounds_logDensityStep_edgeStiffness`,
    `uniform_bounds_nodal_logDensityStep_edgeStiffness`,
    `uniform_bounds_logDensitySeq_edgeStiffness`).

### 2. Mixed-Method Energy Dissipation Hypotheses and Notation (`main.tex`, Theorem 3.1, lines 589–601)

- **Source statement**: Theorem 3.1 states discrete energy dissipation for
  (30) assuming only that $\Omega_h$ is a Delaunay triangulation, writes
  $\varphi_E(\boldsymbol{\alpha})$ inside the dissipation sum in (35b) (line 597),
  and identifies $U^n = \frac{m}{m-1}(\rho^n)^{m-1}$ as the physical energy on line 600.
- **Note**:
  1. Line 462 defines the physical energy density as $U(\rho) = \frac{\rho^m}{m-1}$ (whereas
     $\mu = U'(\rho) = \frac{m}{m-1}\rho^{m-1}$ is the potential), and (35b) /
     (38) use $U(\rho) = \frac{\rho^m}{m-1}$.
  2. Line 597 prints $\varphi_E(\boldsymbol{\alpha})$ instead of the upwind density trace
     $\hat{\rho}_h^{n-1}$ (which appears in the proof on lines 612 and 633).
  3. Energy dissipation requires $m > 1$, $\Delta t > 0$, and nonnegativity $\rho_h^{n-1} \ge 0,
     \rho_h^n \ge 0$ (so that real powers and convexity of $U(\rho) = \frac{\rho^m}{m-1}$ on the
     interval between $\rho_h^{n-1}$ and $\rho_h^n$ hold for general real $m > 1$; nonnegativity of
     $\rho_h^n$ follows from $\rho_h^{n-1} \ge 0$ under the CFL condition (40)).
- **Formalization**: `Papers/arxiv_2303_14216/MixedRT0Scheme.lean` proves the exact energy identity
  (`energy_dissipation_eq_of_isMixedRT0Step`) and the Delaunay energy dissipation inequalities with
  the upwind flux $\hat{\rho}_h^{n-1}$ and explicit hypotheses `1 < m`, `0 < Δt`, and nonnegativity
  (`energy_dissipation_nonpos_of_isMixedRT0Step`, `energy_dissipation_nonpos_of_isMixedRT0Step_of_cfl`).

### 3. Edge-Length Scaling in Normal Flux $\varphi_E$ and Boundary Surface Measure (`main.tex`, lines 551–552, 572)

- **Source statement**: Line 572 defines $\varphi_E(\boldsymbol{\alpha}) := \boldsymbol{\alpha} \cdot \mathbf{n}_E$
  without the edge-length factor $|E|$, and lines 551–552 write $\mathrm{dx}$ in the boundary
  integrals defining $\mathcal{A}_h$ and $\bar{\mathcal{A}}_h$.
- **Note**: Lowest-order Raviart–Thomas degrees of freedom and the velocity mass-lumping
  quadrature (33) require the edge-integrated normal flux
  $|E|(\boldsymbol{\alpha}|_K \cdot \mathbf{n}_K)|_E$ so that $\bar{\mathcal{M}}_h$ is exact on
  constant vector fields.
- **Formalization**: `Papers/arxiv_2303_14216/MixedRT0Space.lean` and
  `Papers/arxiv_2303_14216/MixedRT0Operators.lean` define `SimplicialMesh.edgeNormalFlux` and
  `SimplicialMesh.edgeFlux` with the edge-length factor $|E|$ and prove exactness on constant
  vector fields (`velMass_const_exact`).

### 4. Analytical Benchmark Formulas (`main.tex`, Section 4, lines 739, 889, 1001)

- **Source statement**:
  1. Line 739 writes $\eta_m(t) = \sqrt{\frac{2m}{k(m-1)}}(t+1)^k$ for the right free-boundary
     interface of the 1D Barenblatt profile (42).
  2. Line 889 gives the $d$-dimensional Barenblatt profile (46) without restating the
     $d$-dimensional exponent $k = \frac{d}{d(m-1)+2}$.
  3. Line 1001 states the domain of the 2D complex-support initial data (48) as $[-2, 2]$.
- **Discrepancy & Counterexample**:
  - In line 739, omitting $s_0$ inside the square root shifts the support boundary whenever $s_0 \neq 1$:
    for $s_0 = 3, m = 2, t = 0$, `barenblatt1D_two_three_zero_eta_ne_zero` in
    `Papers/arxiv_2303_14216/ContinuousBenchmarks.lean` proves $\rho_B(\eta_2(0), 0) = 2 \neq 0$.
    The exact radius is `barenblattRadius1D m s₀ t = √(2 m s₀ / (k (m - 1))) (t + 1)^k`.
  - `barenblattExponent d m` defines $k = \frac{d}{d(m-1)+2}$ (reducing to $(m+1)^{-1}$ at $d = 1$),
    and the complex-support domain in (48) is $[-2, 2]^2$.

## Source & Attribution

- **Title**: *Two Finite Element Approaches for the Porous Medium Equation That Are Positivity Preserving and Energy Stable*
- **Author(s)**: Arjun Vijaywargiya, Guosheng Fu
- **Copyright**: Copyright © 2023 Arjun Vijaywargiya, Guosheng Fu (arXiv:2303.14216v1 preprint; 2024 journal version DOI: 10.1007/s10915-024-02642-x; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.14216v1 (`arXiv:2303.14216v1`); DOI: https://doi.org/10.1007/s10915-024-02642-x; Journal of Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every theorem and lemma in `Papers.arxiv_2303_14216` is verified in Lean 4 under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Mathematical coverage**: All continuous PDE formulations and properties ((1), (2), (3), (26))
  on general bounded Lipschitz domains (`IsBoundedLipschitzDomain`), all conforming $P_1$ log-density
  scheme definitions and theorems (both single-step and full `ℕ`-indexed trajectory forms of
  Theorem 2.1, unique solvability Theorem 2.2 via variational convexity and coercivity, Newton
  linearization, and repaired uniform bound preservation Theorem 2.3), all mixed $P_0 \times RT_0$
  scheme definitions and theorems (static condensation (41), single-step and trajectory forms of
  mass conservation and Delaunay energy dissipation Theorem 3.1, and CFL positivity preservation
  Theorem 3.2 / (40)), and all analytical benchmark profiles and exact formulas in Section 4
  ((42), (44), (46), (47), (48)) are formalized.
- **Numerical experiments**: Empirical floating-point convergence tables and NGSolve simulation plots
  in Section 4 (Tables 1, 2 and Figures 1–6) are numerical experiments; see
  `## Formalization Notes` for minor statement discrepancies identified and repaired in the
  discrete and benchmark statements.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2303_14216` across the modules in
`Papers/arxiv_2303_14216/`:

| Module | Contents | Source Reference |
|:--- |:--- |:--- |
| `Continuous.lean` | Density, log-density, and mixed PME PDE predicates, equivalences, mass conservation, positivity, and energy dissipation on general bounded Lipschitz domains (`IsBoundedLipschitzDomain`), plus unit-cube and Euclidean-ball witnesses | Sections 1–3 ((1), (2), (3), (26)) |
| `ContinuousBenchmarks.lean` | 1D and $d$-dimensional Barenblatt exact solutions, mass conservation, waiting-time initial data and exact waiting time, merging Gaussians, and complex-support initial data | Section 4 ((42), (44), (46), (47), (48)) |
| `SimplexEdgeWeights.lean` | Barycentric affine reconstruction, local $P_1$ gradients, and general-$d$ Xu–Zikatan edge weights | Section 2 (Section 2.1, (9)) |
| `ConformingP1Mesh.lean` | Conforming simplicial triangulations (`SimplicialMesh`), nodal hat basis, $H^1$-conforming $P_1$ space, Delaunay circumsphere condition, and continuous/lumped/edge operators | Section 2 (Section 2.1, (4), (8), (9)) |
| `LogDensityScheme.lean` | Semi-discrete and fully discrete log-density schemes (single-step and `ℕ`-indexed trajectories), positivity, mass conservation, energy dissipation, and repaired uniform bound preservation | Section 2 ((5), (6), (7), Theorem 2.1, Theorem 2.3) |
| `LogDensitySolvability.lean` | Nodal matrix-vector residual, variational energy functional, strict convexity, coercivity, single-step and trajectory unique solvability, and Newton linearization | Section 2 ((17), (19), Theorem 2.2, Remark 2.2) |
| `DelaunayEdges2D.lean` | 2D triangle edge combinatorics, outward unit normals, canonical edge orientations, and nonnegativity of interior edge weights on 2D Delaunay meshes | Sections 2–3 ((9), (33)) |
| `MixedRT0Space.lean` | Piecewise constant space $Q_h$ and lowest-order Raviart–Thomas space $\mathbf{V}_h$ with global interior-edge flux isomorphism | Section 3 ((28), (30)) |
| `MixedRT0Operators.lean` | Discrete mixed operators $\mathcal{M}_h, \bar{\mathcal{M}}_h, \mathcal{A}_h, \bar{\mathcal{A}}_h$, upwind density flux trace, Delaunay velocity mass nonnegativity, and exact variational identities | Section 3 ((32), (33), (36), (37)) |
| `MixedRT0Scheme.lean` | Semi-discrete and fully discrete mixed $P_0 \times RT_0$ schemes (single-step and `ℕ`-indexed trajectories), static condensation, mass conservation, energy stability, and CFL positivity preservation | Section 3 ((28), (30), Theorem 3.1, Theorem 3.2 / (40)) |
| `DiscreteWitnesses.lean` | Concrete 1D and 2D Delaunay triangulations, single-step and trajectory scheme witnesses, and a compiling 2D obtuse Delaunay uniform-bound counterexample | Sections 2–3 (Theorem 2.3, Theorem 3.1, Theorem 3.2 / (40)) |
