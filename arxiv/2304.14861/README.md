# Scroll Waves and Filaments in Excitable Media of Higher Spatial Dimension (`arXiv:2304.14861`)

## Formalization Notes

### 1. Phase-Modulation Term in the Leading-Order Linearized RDE (Eq. 7)

- **Source location**: `aps_paper.tex`, Eq. (7) (`\label{eq: linear RDE}`, lines 341–348):
  $$\dot{\tilde{\mathbf{u}}} - \hat{\mathbf{L}}\tilde{\mathbf{u}} = \sum_{c=1}^2 \left[\mathbf{P}\operatorname{div}(\vec{N}_c) + (\vec{N}_c \cdot \dot{\vec{X}})\right]\frac{\partial\mathbf{U}}{\partial \rho^c} + \omega \frac{\partial \mathbf{U}}{\partial \phi}\,.$$
- **Note**: Substituting the superscroll ansatz $\mathbf{u}(x, t) = \mathbf{U}(\rho^1(x, t), \rho^2(x, t), \phi(\sigma, t)) + \tilde{\mathbf{u}}(x, t)$ with $\dot{\phi} = \omega + \tilde{\omega}$ (Eq. 6, lines 333–334) into the reaction-diffusion equation $\partial_t \mathbf{u} = \mathbf{P}\Delta_N \mathbf{u} + \mathbf{F}(\mathbf{u})$ produces a time-derivative contribution $(\omega + \tilde{\omega})\partial_\phi \mathbf{U}$ on the left-hand side and $\mathbf{P}\Delta_2 \mathbf{U} + \mathbf{F}(\mathbf{U})$ on the right-hand side. Because $\mathbf{U}$ is an unperturbed 2D spiral wave rotating at natural frequency $\omega$, it satisfies $\omega \partial_\phi \mathbf{U} = \mathbf{P}\Delta_2 \mathbf{U} + \mathbf{F}(\mathbf{U})$, so $\omega \partial_\phi \mathbf{U}$ cancels identically and leaves $-\tilde{\omega}\partial_\phi \mathbf{U}$ (or $+\tilde{\omega}\partial_\phi \mathbf{U}$ if $\dot{\phi} = \omega - \tilde{\omega}$), rather than $+\omega \partial_\phi \mathbf{U}$. Evaluated literally with $+\omega \partial_\phi \mathbf{U}$, Eq. (7) fails even for a planar stationary superfilament ($\dot{\vec{X}} = \vec{0}$, $\operatorname{div}(\vec{N}_c) = 0$, $\tilde{\mathbf{u}} = \mathbf{0}$, $\tilde{\omega} = 0$) whenever $\omega \neq 0$ and $\partial_\phi \mathbf{U} \neq \mathbf{0}$.
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2304_14861.linearizedRDERhsLiteral` and `Papers.arxiv_2304_14861.linearizedRDERhsLiteral_linearSpiral2D_ne_zero` in [`AreaDissipationAndWitnesses.lean`](Papers/arxiv_2304_14861/AreaDissipationAndWitnesses.lean) exhibit an explicit harmonic 2D rotating wave `linearSpiral2D` solving the 2D rotating RDE with $\mathbf{P} = \operatorname{diag}(1, 1)$, $\mathbf{F}(\mathbf{u}) = (u_1, -u_0)$, and $\omega = 1$ for which the literal Eq. (7) right-hand side is nonzero at $(\rho^1, \rho^2, \phi) = (1, 0, 0)$ despite $\dot{\vec{X}} = \vec{0}$, $\operatorname{div}(\vec{N}_c) = 0$, and $\tilde{\omega} = 0$.
  - `Papers.arxiv_2304_14861.linearizedRDERhsRepaired` and `Papers.arxiv_2304_14861.linearizedRDE_repaired_eq` in [`SuperscrollDynamics.lean`](Papers/arxiv_2304_14861/SuperscrollDynamics.lean) formalize the repaired leading-order residual with $-\tilde{\omega}\partial_\phi \mathbf{U}$, from which the period-averaged Fredholm solvability projection (`superfilament_eom_components_of_solvability`) derives Eqs. (8)–(9) unchanged.

## Source & Attribution

- **Title**: *Scroll Waves and Filaments in excitable Media of higher spatial Dimension*
- **Author(s)**: Marie Cloet, Louise Arno, Desmond Kabus, Joeri Van der Veken, Alexander V. Panfilov, Hans Dierckx
- **Copyright**: Copyright © 2023 Marie Cloet, Louise Arno, Desmond Kabus, Joeri Van der Veken, Alexander V. Panfilov, Hans Dierckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.14861 (`arXiv:2304.14861`); DOI: https://doi.org/10.1103/PhysRevLett.131.208401; *Physical Review Letters*, 131(20), 208401 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, asymptotic derivations, equations of motion, and stability/dissipation theorems in the compiled LaTeX source `aps_paper.tex` (`arXiv:2304.14861`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Compiled TeX scope**: `aps_paper.tex` (up to `\end{document}` at line 596). Un-`\input`ed ancillary files (`supplemental.tex`) and commented-out sections after `\end{document}` are excluded.
- **Numerical simulations**: Forward-Euler numerical simulations in $N = 4$ dimensions (`aps_paper.tex`, lines 414–458, Fig. 2) are non-theorem computational experiments; the mathematical model they integrate (FitzHugh–Nagumo kinetics and diffusivity, Eq. 11) and exact 4D analytical solutions witnessing the predicted shrinking and oblique drift (`evolvingSphere4D_solves_eom_and_area_dissipation`, `meanCurvatureVector_saddleSurface4D_zero`) are formalized.
- **Statement note (`## Formalization Notes`)**: In Eq. (7) (`aps_paper.tex`, line 347), the phase-modulation term is written as $+\omega \partial_\phi \mathbf{U}$ rather than $-\tilde{\omega} \partial_\phi \mathbf{U}$. Both the repaired linearized equation (`linearizedRDERhsRepaired`) and a counterexample to the literal formula (`linearizedRDERhsLiteral_linearSpiral2D_ne_zero`) are formalized; see `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2304_14861` and are exported through [`Papers/arxiv_2304_14861.lean`](Papers/arxiv_2304_14861/):

1. [`ReactionDiffusionNetwork.lean`](Papers/arxiv_2304_14861/ReactionDiffusionNetwork.lean):
   - Continuum reaction-diffusion equation $\partial_t \mathbf{u} = \mathbf{P}\Delta_N \mathbf{u} + \mathbf{F}(\mathbf{u})$ (Eq. 1: `continuumRDERhs`, `IsContinuumRDESolution`, `isContinuumRDESolution_iff_componentwise`, `isContinuumRDESolution_pureDiffusion_quad`).
   - Discrete $2N$-neighbor Cartesian lattice graph via canonical `SimpleGraph.intLatticeGraph` (`latticeGraph N : SimpleGraph (Fin N → ℤ)`, `latticeGraph_degree_eq`, from `PaperLib.Combinatorics.Grid.IntLattice`), finite-difference Laplacian stencil with weight $1/h^2$ (Fig. 1, Eq. 2: `graphLaplacian`, `discreteNetworkLaplacian`, `IsDiscreteNetworkRDESolution`), and second-order Taylor convergence to Eq. (1) as $h \to 0$ (`tendsto_discreteNetworkLaplacian_of_contDiffAt`, `tendsto_discreteNetworkRDERhs_of_contDiff`).
   - FitzHugh–Nagumo model (Eq. 11: `fitzHughNagumo`, `fitzHughNagumoDiffusivity`, `exists_fitzHughNagumo_steadyState`, `existsUnique_fitzHughNagumo_default_steadyState`).
2. [`SuperfilamentGeometry.lean`](Papers/arxiv_2304_14861/SuperfilamentGeometry.lean):
   - Codimension-2 superfilament immersions and orthonormal normal frames (`IsSuperfilamentImmersionOn`, `normalSpace_finrank_eq_two`, `IsSuperfilamentNormalFrameOn`).
   - Weingarten formula (Eq. 3: `superfilament_weingarten`, `superfilament_weingarten_frame`, `superfilament_weingarten_coord`), pointwise parallel normal gauge (`superfilament_pointwise_parallel_gauge`), global 3D Bishop parallel frame via `intervalIntegral` (`bishopAngle`, `exists_bishop_parallel_frame_dim3`), codimension-2 Ricci curvature obstruction for $N \ge 4$ (`ricci_obstruction_parallel_gauge`), and an explicit 4D surface with non-commuting shape operators (`saddleSurface4D`, `not_exists_local_parallel_frame_saddleSurface4D`).
   - Tubular normal coordinates (Eq. 4: `superfilamentTubularMap`, `superfilamentTubularChart`), normal-fiber constancy (`fderiv_superfilamentNormalExt_apply_normal`), and ambient normal-extension divergence identity (Eq. 5: `div_superfilamentNormalExt_eq_neg_inner_meanCurvature`, `div_superfilamentNormalExt_eq_neg_trace_shapeOperator`, `meanCurvatureVector_eq_neg_sum_div_normalExt`).
3. [`SuperscrollDynamics.lean`](Papers/arxiv_2304_14861/SuperscrollDynamics.lean):
   - 2D rotating spiral wave solutions and superscroll gradient-expansion ansatz (Eq. 6: `rot2DLinearIsometryEquiv`, `laplacian_rotatedSpiralProfile`, `IsRotatingSpiralWave2D`, `superscrollAnsatz`, `HasPhaseFrequencyDecomposition`).
   - Moving tubular normal velocity (`hasDerivAt_tubularNormalCoord_at_zero`), chain-rule Laplacian along orthonormal normal coordinates (`laplacian_comp_orthonormal_submersion`), and repaired leading-order linearized RDE (Eq. 7: `linearizedRDERhsRepaired`, `linearizedRDE_repaired_eq`).
   - Period-averaged Fredholm solvability projection (`superfilament_eom_components_of_solvability`), superfilament equations of motion in divergence form (Eq. 8: `superfilamentEOMDivRhs`) and mean-curvature form (Eq. 9: `superfilamentEOMMeanCurvatureRhs`), equivalence via Eq. (5) (`superfilamentEOMDivRhs_eq_meanCurvatureRhs`), $\mathrm{SO}(2)$ gauge invariance (`superfilamentEOMMeanCurvatureRhs_so2_invariant`), stationarity equivalence $\vec{H} = \vec{0}$ (`superfilamentEOMMeanCurvatureRhs_eq_zero_iff`), and $N = 3$ Biktashev–Holden–Zhang reduction (`superfilamentEOMMeanCurvatureRhs_dim3_biktashev`).
4. [`AreaDissipationAndWitnesses.lean`](Papers/arxiv_2304_14861/AreaDissipationAndWitnesses.lean):
   - Generalized area dissipation law $dA/dt = -\gamma_1 \int_{\mathcal{F}} \|\vec{H}\|^2\,dV$ (Eq. 10: `IsSuperfilamentFlowOn` with time-dependent orthonormal normal frames `(N₁, N₂)`, general Gauss first variation `hasDerivAt_superfilamentArea_eq_neg_inner_meanCurvature`, and `hasDerivAt_superfilamentArea`).
   - Monotone area decrease for $\gamma_1 \ge 0$ (`superfilamentArea_antitone_of_nonneg_tension`), strict decrease for $\gamma_1 > 0$ (`strict_decreasing_superfilamentArea_of_pos_tension`), strict growth for $\gamma_1 < 0$ (`superfilamentArea_strict_increasing_of_neg_tension`), minimal surface stationarity (`stationary_superfilamentFlow_iff_minimal`), non-existence of closed boundaryless stationary superfilaments in $\mathbb{R}^N$ (`not_exists_closed_stationary_superfilament`), and $N = 3$ arc-length reduction (`hasDerivAt_filamentLength_dim3`).
   - Concrete witnesses, formal `IsSuperfilamentFlowOn` producers, and Eq. (7) counterexample (`meanCurvatureVector_saddleSurface4D_zero`, `evolvingSphere4D_solves_eom_and_area_dissipation`, `isSuperfilamentFlowOn_helixFlow3D`, `helixFlow3D_tangent_space_varies`, `isSuperfilamentFlowOn_circleFlow3D`, `circleFlow3D_length_dissipation`, `isSuperfilamentFlowOn_evolvingSphere4D`, and `linearizedRDERhsLiteral_linearSpiral2D_ne_zero`).

## Reusable Geometric Modules

General submanifold variation results developed in support of this formalization reside in `PaperLib`:

- [`PaperLib/Geometry/SubmanifoldVariation/Weingarten.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/SubmanifoldVariation/Weingarten.lean): Weingarten equation, normal connection, codimension-2 $\mathrm{SO}(2)$ normal gauge and Ricci obstruction, `normalRot90`, tubular maps, and ambient normal-extension divergence.
- [`PaperLib/Geometry/SubmanifoldVariation/FirstVariation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Riemannian/SubmanifoldVariation/FirstVariation.lean): Gauss's first variation formula for induced Riemannian volume, curvature-driven normal flows, area dissipation/monotonicity, minimal stationarity, and 1D curve-length reduction.
