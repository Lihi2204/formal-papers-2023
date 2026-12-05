# Dynamics in the Kepler Problem on the Heisenberg Group

Formalization of Sergey Basalaev and Sergei Agapov,
*Dynamics in the Kepler problem on the Heisenberg group*,
`arXiv:2311.15746` (*Anal. Math. Phys.* **14**, 58 (2024), DOI `10.1007/s13324-024-00921-2`).

## Formalization Notes

Formalization notes for Sergey Basalaev and Sergei Agapov,
*Dynamics in the Kepler problem on the Heisenberg group*,
`arXiv:2311.15746` (compiled LaTeX source:
`heisenberg-motion.tex`; no arXiv version metadata file is bundled
with the staged source). All formalized declarations reside in namespace
`Papers.arxiv_2311_15746`.

---

### 1. Omitted Velocity-Independence Condition in Section 2 Reductions

- **Source location**: `heisenberg-motion.tex` (`arXiv:2311.15746`), Section 2, unlabelled Proposition (`\eqref{EqEulerLagrange}`, lines 207--295)
  and Proposition `\label{PropHamiltonian}` (`\eqref{EqHamilton}`, lines 358--437).
- **Note**: Both propositions state an equivalence between the Lagrange--d'Alembert
  equations (`\eqref{EqDalembertPrinciple}`) with linear constraints `\eqref{EqConstraints}`, the
  generalized Euler--Lagrange equations $\frac{d}{dt} P\langle X_i \rangle = X_i L$, and the
  generalized Hamiltonian equations $\dot{q}^i = \partial H / \partial p_i$,
  $\dot{p}_i = -X_i H$, without assuming that the Lagrangian $L(q, \dot{q}, t)$ is independent of
  the dependent velocities $\dot{q}^{m+j}$ (i.e. $\partial L / \partial \dot{q}^{m+j} = 0$). In
  general, differentiating $P\langle X_i \rangle = \frac{\partial L}{\partial \dot{q}^i} +
  \sum_{j=1}^k f^j_i(q) \frac{\partial L}{\partial \dot{q}^{m+j}}$ along a trajectory introduces
  the Hamel curvature term $\sum_{j=1}^k (df^j_i(\dot{q})) \frac{\partial L}{\partial \dot{q}^{m+j}}$,
  and differentiating the Legendre transform along $X_i$ acquires the matching mismatch in
  $X_i H + X_i L$. The paper's own Heisenberg Kepler Lagrangians (Section 3) satisfy
  $\partial L / \partial \dot{z} = 0$, so all Section 3 applications are unaffected.
- **Counterexample**: On $\mathbb{R}^3$ with the Heisenberg horizontal constraint
  $\dot{z} = -\frac{y}{2}\dot{x} + \frac{x}{2}\dot{y}$
  (`Papers.arxiv_2311_15746.HeisenbergKepler.heisenbergCartConstraint` in
  [`AlmostPoissonBracket.lean`](Papers/arxiv_2311_15746/AlmostPoissonBracket.lean)) and the smooth, positive-definite
  Riemannian kinetic energy Lagrangian
  $L(q, \dot{q}) = \frac{1}{2}(\dot{x}^2 + \dot{y}^2 + \dot{z}^2)$
  (`Papers.arxiv_2311_15746.Nonholonomic.riemannianKineticLagrangian`, whose restricted Hessian
  is everywhere positive definite with globally invertible smooth Legendre map), the horizontal curve
  $q(t) = (t, 1, -t/2)$
  (`Papers.arxiv_2311_15746.Nonholonomic.riemannianCounterexampleCurve`) solves the
  Lagrange--d'Alembert equations with multiplier $\lambda = 0$
  (`isLagrangeDalembertSolvedOn_riemannianCounterexampleCurve`), yet fails the unqualified
  generalized Euler--Lagrange equation (`not_isGeneralizedEulerLagrangeOn_riemannianCounterexampleCurve`),
  its restricted-Lagrangian reading (`not_isRestrictedEulerLagrangeOn_riemannianCounterexampleCurve`),
  and the unqualified generalized Hamiltonian equations
  (`not_isNonholonomicHamiltonOn_riemannianCounterexampleCurve`) in
  [`NonholonomicCounterexamples.lean`](Papers/arxiv_2311_15746/NonholonomicCounterexamples.lean).
- **Amended statements**: In [`NonholonomicEulerLagrange.lean`](Papers/arxiv_2311_15746/NonholonomicEulerLagrange.lean)
  and [`NonholonomicHamiltonian.lean`](Papers/arxiv_2311_15746/NonholonomicHamiltonian.lean), the general Hamel-corrected
  equivalence holds without velocity-independence
  (`isLagrangeDalembertSolvedOn_iff_hamelEulerLagrange`), and both Section 2 equivalences hold
  under the explicit hypothesis $\partial L / \partial \dot{q}^{m+j} = 0$
  (`isLagrangeDalembertSolvedOn_iff_eqEulerLagrange`,
  `isLagrangeDalembertSolvedOn_iff_eqRestrictedEulerLagrange`, and
  `isLagrangeDalembertSolvedOn_iff_isNonholonomicHamiltonOn`).

---

### 2. Unbounded Outer Sheet of the Negative-Energy Surface Equation

- **Source location**: `heisenberg-motion.tex` (`arXiv:2311.15746`), Section 3,
  Remark (lines 780--805) and Corollary `\label{ThSurfaceGeometry}`, item 1(a) (lines 822--840).
- **Note**: For $H < 0$ ($k > 0$, $F_3 > 0$, $-\frac{k^2}{2 F_3} \le H < 0$), the raw
  unsquared surface equation `\eqref{EqSurface}`,
  $$F_3 = 8 z^2 H + k \sqrt{r^4 + 16 z^2} - \sqrt{k^2 + 2 H F_3}\, r^2 \cos(2(\theta - \theta_0)),$$
  admits both roots of the quadratic in $z^2$ on the vertical axis when $-k^2/(2 F_3) < H < 0$
  (contradicting the Remark's claim that only one $z^2$-root solves `\eqref{EqSurface}`), and
  possesses an unbounded outer sheet along $\theta = \theta_0 + \pi / 2$ for every
  $-k^2/(2 F_3) \le H < 0$. Consequently, the raw locus `\eqref{EqSurface}` is non-compact and
  cannot be homeomorphic to $S^2$ unless intersected with the negative-energy Korányi bound
  $\sqrt{r^4 + 16 z^2} \le k / |H|$ from Theorem `\label{ThBounded}` (which every negative-energy
  trajectory automatically satisfies).
- **Counterexample**: In [`SurfaceQuarticBranches.lean`](Papers/arxiv_2311_15746/SurfaceQuarticBranches.lean),
  `invariantSurfaceCart_neg_energy_two_axis_sheets` exhibits two distinct positive axis heights
  $z_1 < z_2$ solving `\eqref{EqSurface}` (with only $z_1$ satisfying $\rho^2 \le k/|H|$),
  `unbounded_sheet_mem_invariantSurfaceCyl` constructs the explicit unbounded branch
  $z(r) = \frac{1}{4}\sqrt{2 c r^2 + c^2}$ along $\theta = \theta_0 + \pi / 2$ with
  $c = (k + J) / |H|$, and `not_bdd_invariantSurfaceCart_of_neg_energy`,
  `not_isCompact_invariantSurfaceCart_of_neg_energy`, and
  `isEmpty_homeomorph_sphere_invariantSurfaceCart_of_neg_energy` refute boundedness, compactness,
  and $S^2$-homeomorphism of the raw negative-energy locus.
- **Formalized statement**: Restricting `\eqref{EqSurface}` by the negative-energy Korányi bound
  $\rho(x, y, z)^2 \le k / |H|$
  (`Papers.arxiv_2311_15746.HeisenbergKepler.invariantSurfaceCartBounded` in
  [`InvariantSurfaces.lean`](Papers/arxiv_2311_15746/InvariantSurfaces.lean)) contains all negative-energy trajectories
  (`trajectory_mem_invariantSurfaceCartBounded` in
  [`SurfaceQuarticBranches.lean`](Papers/arxiv_2311_15746/SurfaceQuarticBranches.lean)), agrees with the ellipsoid
  `\eqref{EqSurfaceMinH}` at minimum energy (`ellipsoid_eq_invariantSurfaceCartBounded`), and is
  compact and homeomorphic to $S^2$ (`nonempty_homeomorph_sphere_invariantSurfaceCartBounded`,
  `isCompact_invariantSurfaceCartBounded`) in
  [`SurfaceTopologySphere.lean`](Papers/arxiv_2311_15746/SurfaceTopologySphere.lean).

---

### 3. Distance of the $H = 0$ Parallel Lines in the $z = 0$ Trace

- **Source location**: `heisenberg-motion.tex` (`arXiv:2311.15746`), Section 3,
  Corollary `\label{ThSurfaceGeometry}`, item 3(b) (lines 868--870).
- **Note**: For $H = 0$ (where $J = k > 0$ and $F_3 > 0$), setting $z = 0$ in
  `\eqref{EqSurface}` gives
  $$F_3 = r^2 \bigl(k - k \cos(2(\theta - \theta_0))\bigr) = 2 k r^2 \sin^2(\theta - \theta_0),$$
  so the $z = 0$ trace consists of the two parallel lines
  $-x \sin \theta_0 + y \cos \theta_0 = \pm \sqrt{\frac{F_3}{2k}}$ at Euclidean distance
  $\sqrt{\frac{F_3}{2k}}$ from the origin, rather than the printed $\sqrt{\frac{F_3}{k}}$.
- **Counterexample**:
  `Papers.arxiv_2311_15746.HeisenbergKepler.not_zZero_trace_dist_sqrt_F3_div_k` in
  [`SurfaceSymmetriesAndTraces.lean`](Papers/arxiv_2311_15746/SurfaceSymmetriesAndTraces.lean) shows that for $k = 1$,
  $F_3 = 2$, $H = 0$, $\theta_0 = 0$, the point $(0, \sqrt{2}, 0)$ at distance
  $\sqrt{F_3 / k} = \sqrt{2}$ does not lie on the surface, whereas $(0, 1, 0)$ at distance
  $\sqrt{F_3 / (2k)} = 1$ does, and the Euclidean `Metric.infDist` from the origin to the trace is
  strictly less than $\sqrt{2}$.
- **Amended statements**:
  `Papers.arxiv_2311_15746.HeisenbergKepler.zZero_trace_lines_of_zero_energy` and
  `Papers.arxiv_2311_15746.HeisenbergKepler.zZero_trace_dist_of_zero_energy` in
  [`SurfaceSymmetriesAndTraces.lean`](Papers/arxiv_2311_15746/SurfaceSymmetriesAndTraces.lean) establish the exact
  parallel-line characterization and `Metric.infDist` value $\sqrt{F_3 / (2k)}$.

---

### 4. Two Algebraic Typos in Appendix A (`\eqref{Sys4}` Constant Term and $\widetilde{d}$)

- **Source location**: `heisenberg-motion.tex` (`arXiv:2311.15746`), Appendix A:
  1. Constant term in the polynomial expansion of `\eqref{Sys4}` (line 1155);
  2. Reduced coefficient $\widetilde{d}(r, \theta, z)$ of $\widetilde{F}$ (line 1240).
- **Discrepancies**:
  1. Substituting the integrated coefficients $a, d, b$ into $8 r \bigl(2 d + r^3 b_z + 2 r b_\theta\bigr)$
     yields the $r^0$ term $8(\alpha_{\theta\theta\theta} + 4 \alpha_\theta)$ (combining
     $16 \alpha_\theta$ from $2 d$ and $16 \alpha_\theta$ from $2 r b_\theta$), whereas line 1155
     prints $8(\alpha_{\theta\theta\theta} + \alpha_\theta)$. The subsequent 14-parameter family in
     `\eqref{Sys7}`--`\eqref{Sys8}` uses $\cos(2\theta), \sin(2\theta)$ harmonics, matching the
     correct $+4\alpha_\theta$ equation.
  2. In the formula for $\widetilde{d}$ on line 1240, the second bracket is printed as
     $(c_3 x - \frac{4 c_2 z}{r}) \sin(2\theta)$ with $x$ in place of the radial coordinate $r$
     (whereas the immediately following decomposition $\widetilde{F} = c_2 F_1 + c_3 F_2 + c_4 F_3$
     and the formula for $F_2$ on line 1261 use $r$).
- **Counterexamples**:
  1. `Papers.arxiv_2311_15746.HeisenbergKepler.sys4_literalTypo_counterexample` in
     [`QuadraticIntegralsPDE.lean`](Papers/arxiv_2311_15746/QuadraticIntegralsPDE.lean) evaluates
     $\alpha(\theta, z) = \cos(2\theta)$, $\gamma = 0$, $\omega = 0$ at
     $(r, \theta, z) = (1, \pi/4, 0)$, where `\eqref{Sys4}` vanishes identically while the printed
     $8(\alpha_{\theta\theta\theta} + \alpha_\theta)$ expression is nonzero.
  2. `Papers.arxiv_2311_15746.HeisenbergKepler.tildeDLiteralTypo_counterexample` in
     [`ReducedQuadraticIntegrals.lean`](Papers/arxiv_2311_15746/ReducedQuadraticIntegrals.lean) shows that substituting
     $x = r \cos \theta$ (`tildeDLiteralTypo`) at $(c_2, c_3, c_4) = (0, 1, 0)$ and $k = 1$
     disagrees with `firstIntegralF2` at $(1, \pi/4, 0, 1, 1)$ and fails to have vanishing Lie
     derivative along `cylKeplerField 1` at $(1, \pi/4, 0, 0, 1)$.
- **Amended statements**:
  `Papers.arxiv_2311_15746.HeisenbergKepler.integrated_sys4_poly_identity` and
  `Papers.arxiv_2311_15746.HeisenbergKepler.integrated_sys4_iff_coeffs_eq_zero` in
  [`QuadraticIntegralsPDE.lean`](Papers/arxiv_2311_15746/QuadraticIntegralsPDE.lean) prove the exact polynomial identity
  with $+4\alpha_\theta$, and `Papers.arxiv_2311_15746.HeisenbergKepler.tildeD`,
  `four_mul_appendixSolution_sub_eight_mul_cylHamiltonian`,
  `quadIntegralAnsatz_tilde_eq_linear_comb`, and `tilde_satisfies_sys1_to_sys6` in
  [`ReducedQuadraticIntegrals.lean`](Papers/arxiv_2311_15746/ReducedQuadraticIntegrals.lean) verify the repaired
  $\widetilde{d}$ with $c_3 r$.

## Source & Attribution

- **Title**: *Dynamics in the Kepler problem on the Heisenberg group*
- **Author(s)**: Sergey Basalaev, Sergei Agapov
- **Copyright**: Copyright © 2023 Sergey Basalaev, Sergei Agapov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.15746 (`arXiv:2311.15746`); DOI: https://doi.org/10.1007/s13324-024-00921-2; Anal.Math.Phys. 14, 58 (2024) (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Staged source**: `heisenberg-motion.tex` (`arXiv:2311.15746`; no
  arXiv version-number metadata file is present in the staged source bundle).
- **Namespace & Foundations**: All formalization declarations live inside
  `namespace Papers.arxiv_2311_15746` (with sub-namespaces `.Nonholonomic` and
  `.HeisenbergKepler`). Every theorem is proved unconditionally in Lean under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) — no custom axioms, no unproved external
  assumptions, and no `sorry`.
- **Coverage**: Formalizes the mathematical content of Section 2 (nonholonomic Lagrangian and
  generalized Hamiltonian reduction and almost Poisson bracket), Section 3 (Heisenberg contact
  structure, sub-Laplacian fundamental solution, Cartesian and cylindrical Kepler dynamics,
  boundedness, non-existence of linear first integrals, quadratic first integrals $F_1, F_2, F_3$
  and a.e. functional independence, invariant surfaces, topological classification, symmetries,
  $z = 0$ conic traces, horizontal transversality, origin-approaching trajectories, stationary
  solutions, and minimal-energy heteroclinic trajectories), and Appendix A (full PDE reduction,
  14-parameter algebraic family, `(Sys7)`--`(Sys8)` parameter necessity, and reduced basis
  integrals).
- **Non-formalized prose remarks**: Numerical plots (Figures 1 and 2, though the initial state and
  invariants of Figure 2 are verified in `KeplerBoundedness.figTrajectory_invariants`) and the
  elliptic-integral case $s_2, s_3, s_4, s_5$ not all zero that the paper itself leaves unintegrated
  in Appendix A.
- **Statement discrepancies**: Four discrepancies in the compiled source are documented with
  compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

| Source section | Module | Summary |
|:--- |:--- |:--- |
| Section 2 | [`NonholonomicMechanics.lean`](Papers/arxiv_2311_15746/NonholonomicMechanics.lean) | Linear velocity constraints, frame vector fields $X_i$, annihilating 1-forms $\tau^j$, momentum 1-form, energy identity, and Lagrange--d'Alembert equations. |
| Section 2 (`\eqref{EqEulerLagrange}`) | [`NonholonomicEulerLagrange.lean`](Papers/arxiv_2311_15746/NonholonomicEulerLagrange.lean) | Hamel-corrected and velocity-independent generalized Euler--Lagrange reductions (explicit and restricted). |
| Section 2 | [`NonholonomicHamiltonian.lean`](Papers/arxiv_2311_15746/NonholonomicHamiltonian.lean) | Generalized Hamiltonian equations on $\mathcal{D}^*$, restricted velocity-Hessian injectivity, fiberwise quadratic Legendre inversion, and Hamiltonian reduction. |
| Section 2--3 | [`AlmostPoissonBracket.lean`](Papers/arxiv_2311_15746/AlmostPoissonBracket.lean) | Skew-symmetric nonholonomic operator field $J_{\mathrm{nh}}$, almost Poisson bracket laws, and Heisenberg horizontal constraint/distribution bridges. |
| Section 2 (Counterexamples) | [`NonholonomicCounterexamples.lean`](Papers/arxiv_2311_15746/NonholonomicCounterexamples.lean) | Explicit Jacobi-identity failure on $\mathbb{H}^1$ and Riemannian kinetic energy counterexample to unqualified Section 2 equivalences. |
| Section 3 | [`HeisenbergContact.lean`](Papers/arxiv_2311_15746/HeisenbergContact.lean) | Heisenberg contact 1-form $\tau$, commutator $[X, Y] = \partial_z$, sub-Laplacian $\Delta_H = X^2 + Y^2$, and fundamental solution $U = -k/\rho^2$ (with $z^2/16$ check). |
| Section 3 | [`KeplerModel.lean`](Papers/arxiv_2311_15746/KeplerModel.lean) | Cartesian and cylindrical Kepler Hamiltonians and vector fields, and cylindrical-to-Cartesian trajectory pushforward. |
| Section 3 (`\label{ThBounded}`, `\eqref{EqIntegralRelation}`) | [`KeplerBoundedness.lean`](Papers/arxiv_2311_15746/KeplerBoundedness.lean) | Energy conservation, Korányi boundedness for negative energy, formulas and algebraic syzygy for $F_1, F_2, F_3$, `\eqref{EqSurfProof1}`, and Figure 2 invariants. |
| Section 3 | [`KeplerTrajectoryEquiv.lean`](Papers/arxiv_2311_15746/KeplerTrajectoryEquiv.lean) | Three-way equivalences (ODE $\leftrightarrow$ nonholonomic Hamiltonian $\leftrightarrow$ Lagrange--d'Alembert) for Cartesian and cylindrical Heisenberg Kepler dynamics. |
| Section 3 (`\label{PropFirstOrder}`, `\eqref{EqForIntegral}`) | [`FirstIntegralsPDE.lean`](Papers/arxiv_2311_15746/FirstIntegralsPDE.lean) | First-integral Lie derivative PDE, non-existence of non-trivial linear and affine-linear first integrals, and quadratic parity splitting. |
| Section 3 | [`QuadraticIntegrals.lean`](Papers/arxiv_2311_15746/QuadraticIntegrals.lean) | Cylindrical conservation and global Cartesian smoothness/conservation (including the $z$-axis) of $F_1, F_2, F_3$. |
| Section 3 | [`FunctionalIndependence.lean`](Papers/arxiv_2311_15746/FunctionalIndependence.lean) | Linear dependence of all four gradients and Lebesgue-a.e. functional independence of every three of $H, F_1, F_2, F_3$. |
| Appendix A (`\label{AppendixIntegrals}`, part 1) | [`QuadraticIntegralsPDE.lean`](Papers/arxiv_2311_15746/QuadraticIntegralsPDE.lean) | Quadratic momentum ansatz, equivalence with `(Sys1)`--`(Sys6)`, successive integration, repaired $+4\alpha_\theta$ term in `(Sys4)`, and typo witness. |
| Appendix A (`\label{AppendixIntegrals}`, part 2) | [`QuadraticIntegralsFamily.lean`](Papers/arxiv_2311_15746/QuadraticIntegralsFamily.lean) | 14-parameter algebraic family solving `(Sys1)`--`(Sys4)` and exact reductions of `(Sys5)`--`(Sys6)` to `(Sys7)`--`(Sys8)`. |
| Appendix A (`\label{AppendixIntegrals}`, part 3) | [`QuadraticIntegralsConverse.lean`](Papers/arxiv_2311_15746/QuadraticIntegralsConverse.lean) | Elementary solution to `(Sys7)` for $s_2 = s_3 = s_4 = s_5 = 0$ and converse parameter necessity from `(Sys8)`. |
| Appendix A (`\label{AppendixIntegrals}`, part 4) | [`ReducedQuadraticIntegrals.lean`](Papers/arxiv_2311_15746/ReducedQuadraticIntegrals.lean) | Reduced three-parameter integral $\widetilde{F} = 4F - 8c_7 H = c_2 F_1 + c_3 F_2 + c_4 F_3$, PDE conservation of $F_1, F_2, F_3$, and counterexample to $c_3 x$ in $\widetilde{d}$. |
| Section 3 (`\label{PropSurfaces}`, part 1) | [`InvariantSurfaces.lean`](Papers/arxiv_2311_15746/InvariantSurfaces.lean) | Phase parameters $(J, \theta_0)$, regime classification, cylindrical/Cartesian invariant surfaces, and pointwise surface equations. |
| Section 3 (`\label{PropSurfaces}`, part 2 & Remark) | [`SurfaceQuarticBranches.lean`](Papers/arxiv_2311_15746/SurfaceQuarticBranches.lean) | Trajectory confinement on invariant surfaces, quartic branch identity, and proof that the raw $H < 0$ surface has an unbounded outer sheet. |
| Section 3 (`\label{ThSurfaceGeometry}`, 1a) | [`SurfaceTopologySphere.lean`](Papers/arxiv_2311_15746/SurfaceTopologySphere.lean) | Rotated coordinates, $S^2$ homeomorphism, and compactness of bounded negative-energy surfaces including the minimum-energy ellipsoid. |
| Section 3 (`\label{ThSurfaceGeometry}`, 1b) | [`SurfaceTopologyCylinder.lean`](Papers/arxiv_2311_15746/SurfaceTopologyCylinder.lean) | $S^1 \times \mathbb{R}$ cylinder homeomorphism for nonnegative-energy ($H \ge 0$) invariant surfaces. |
| Section 3 (`\label{ThSurfaceGeometry}`, 2--3 & transversality) | [`SurfaceSymmetriesAndTraces.lean`](Papers/arxiv_2311_15746/SurfaceSymmetriesAndTraces.lean) | Reflection and $SO(2)$ symmetries, $z = 0$ conic traces (ellipse, parallel lines at distance $\sqrt{F_3/(2k)}$ refuting $\sqrt{F_3/k}$, hyperbola), and horizontal transversality. |
| Section 3 | [`OriginAndStationaryTrajectories.lean`](Papers/arxiv_2311_15746/OriginAndStationaryTrajectories.lean) | Classification of origin-approaching trajectories (planar straight lines in $z = 0$ with radial witness) and stationary points on $Oz$ ($z = \pm k/(4H)$, $J = 0$). |
| Section 3 (Minimal energy, part 1) | [`MinimalEnergyInvariants.lean`](Papers/arxiv_2311_15746/MinimalEnergyInvariants.lean) | Pointwise ellipsoid identities, velocity/angular separation, and transit-time formula for $J = 0$ trajectories. |
| Section 3 (Minimal energy, part 2) | [`MinimalEnergyHeteroclinic.lean`](Papers/arxiv_2311_15746/MinimalEnergyHeteroclinic.lean) | Transit-time divergence as $z \to \pm z_0$, global time-parameterized inverse, and existence/uniqueness of heteroclinic $J = 0$ orbits. |
| Umbrella export | [`../arxiv-2311.15746.lean`](Papers/arxiv_2311_15746/) | Re-exports all 24 submodules. |
