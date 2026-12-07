# Formalization of `arXiv:2310.06937`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Calin Iulian Martin, *"Liouville-type results for time-dependent stratified water flows
over variable bottom in the $\beta$-plane approximation"*, `arXiv:2310.06937v1` (*Physics of
Fluids*, 2023, DOI `10.1063/5.0156126`).

### 1. Pressure Integration Constants in Theorem 2.1

1. **Source location**: `Liouville_interface_betaplane_archiv_version.tex`, Section 2,
   Theorem 2.1 (lines 253–265) and proof (lines 347–382).
2. **Note**: After reducing the velocity fields in both layers to spatially constant
   functions of time, the proof integrates the spatial pressure gradients
   $P_x, P_y, P_z$ (and $\tilde P_x, \tilde P_y, \tilde P_z$) in the two layers without retaining
   the arbitrary spatial integration constants $C(t)$ and $\tilde C(t)$ (setting $C(t) = 0$ and
   $\tilde C(t) = 0$ implicitly). Under the stated hypotheses of Theorem 2.1 alone,
   the kinematic and dynamic boundary conditions force $C(t) = C_0$ and $\tilde C(t) = \tilde C_0$
   to be constant in time, and the full PDE + boundary-condition system is invariant under
   shifting $P$ and $\tilde P$ by arbitrary constants $C_0, \tilde C_0 \in \mathbb{R}$ (with a
   corresponding vertical shift of $\eta$ and $\tilde\eta$):
   $$P(x, y, z, t) = C_0 - \rho g z, \qquad \tilde P(x, y, z, t) = \tilde C_0 - \tilde\rho g z.$$
   Without fixing the reference pressure gauge $C_0 = \tilde C_0 = 0$, the interface pressure
   continuity condition Eq. (2.8) yields
   $$\eta(x, y, t) = \frac{C_0 - \tilde C_0}{(\rho - \tilde\rho) g},$$
   which is constant in $(x, y, t)$ (flat interface) but need not equal $0$; similarly, the
   dynamic free-surface condition Eq. (2.9) yields
   $$\tilde\eta(x, y, t) = \frac{\tilde C_0 - p\!\left(x + \frac{\omega R}{2} t, y\right)}{\tilde\rho g},$$
   which shifts the stated formula by $\tilde C_0 / (\tilde\rho g)$.
3. **Compiled Lean 4 counterexample** (`Papers/arxiv_2310_06937/Main.lean`):
   - `Papers.arxiv_2310_06937.erratum_pressure_gauge_counterexample`: for any physical parameters
     $(\omega, R, g)$ with $\omega, R, g > 0$, taking $\rho = 2$, $\tilde\rho = 1$, $C_0 = 2$,
     $\tilde C_0 = 1$, $b(x, y) = -2 + \frac{1}{2} \sin y$, $\eta(x, y, t) = 1 / g$,
     $\tilde\eta(x, y, t) = \frac{1}{g} + 2 + \frac{1}{2} \cos(x + \frac{\omega R}{2} t) \cos y$,
     $u = \tilde u = -\omega R / 2$, $v = w = \tilde v = \tilde w = 0$,
     $P = 2 - 2 g z$, $\tilde P = 1 - g z$ satisfies every hypothesis of Theorem 2.1
     (all Euler momentum equations, incompressibility, constant vorticity, bounded velocity and
     pressures, $y$-only bottom, distinct densities, finite-depth bounded vertical sections, and all
     kinematic and dynamic boundary conditions), while $\eta(0, 0, 0) = 1 / g \neq 0$ and
     $\tilde\eta(0, 0, 0) \neq -p(0, 0) / (\tilde\rho g)$.
4. **Sharp amended statements** (`Papers/arxiv_2310_06937/Main.lean`):
   - `Papers.arxiv_2310_06937.theorem_main_interface_and_freeSurface` proves the general result
     with explicit time-independent gauge constants $C_0, \tilde C_0 \in \mathbb{R}$, showing that
     $\eta$ is globally flat and constant in time ($\eta(x, y, t) = \eta_0 = (C_0 - \tilde C_0) /
     ((\rho - \tilde\rho) g)$), $\tilde\eta(x, y, t) = (\tilde C_0 - p(x + \frac{\omega R}{2} t, y)) /
     (\tilde\rho g)$, and $\tilde\eta_t - \frac{\omega R}{2} \tilde\eta_x = 0$.
   - `Papers.arxiv_2310_06937.theorem_main_normalized_gauge` proves that under the reference
     pressure-gauge normalization $C_0 = \tilde C_0 = 0$ (fixed at any single spacetime point in each
     layer, matching the normalization used in the proof), one recovers $\eta(x, y, t) = 0$ and
     $\tilde\eta(x, y, t) = -p(x + \frac{\omega R}{2} t, y) / (\tilde\rho g)$ verbatim.

### 2. Cylindrical $\theta$-Momentum Equation in Section 4 (Appendix), Eq. (4.1)

1. **Source location**: `Liouville_interface_betaplane_archiv_version.tex`, Section 4 (Appendix),
   Eq. (4.1) (line 415).
2. **Note**: In the second cylindrical momentum equation, the source writes
   $\frac{w v_z}{R + z}$ instead of $w v_z$ and omits the metric term $\frac{v w}{R + z}$. Under
   the equatorial thin-shell scaling $y = R\theta$ with $z / R \to 0$ (or $R \to \infty$),
   $\frac{w v_z}{R + z} \to 0$ rather than $w v_z$, so the literal display on line 415 cannot
   recover the $w v_z$ term of Eq. (2.1) (line 433).
3. **Compiled Lean 4 counterexample** (`Papers/arxiv_2310_06937/Appendix.lean`):
   - `Papers.arxiv_2310_06937.erratum_cyl_theta_momentum_counterexample`: for any $\omega, g > 0$
     and $\rho \in \mathbb{R}$, taking the smooth flow $u = 0$, $v(x, y, z, t) = z$, $w = 1$,
     $P = 0$ at $p = (0, 0, 0)$ gives `cylMomentumThetaSource = 1 / R → 0` as $R \to \infty$,
     whereas `betaPlaneResidualY = w v_z = 1` for every $R > 0$.
4. **Sharp amended statement** (`Papers/arxiv_2310_06937/Appendix.lean`):
   - `Papers.arxiv_2310_06937.cylMomentumTheta` includes the standard cylindrical advection and
     metric terms $w v_z + \frac{v w}{R + z}$, and
     `Papers.arxiv_2310_06937.cylMomentumTheta_pullback_sub_betaPlane` together with
     `Papers.arxiv_2310_06937.tendsto_cylMomentumTheta_pullback` prove exact convergence to
     `betaPlaneResidualY` (Eq. (2.1)) as $R \to \infty$.

### Minor Exposition and Typographical Notes

The following minor typographical items in the preprint do not affect the truth of the repaired
theorems and are handled directly in the formalization:

- **Kinematic free-surface boundary condition (Eq. (2.5), line 214)**: writes
  $\tilde w = \tilde\eta_t + \tilde u \tilde\eta_x + \tilde v \eta_y$ with $\eta_y$ instead of
  $\tilde\eta_y$ in the last term; formalized with $\tilde\eta_y$ in
  `Papers.arxiv_2310_06937.IsKinematicFreeSurface` (note that since $\tilde v = 0$ in
  Theorem 2.1, the term vanishes identically in any event).
- **Subcase $\Omega_1 = 0$ and $\Omega_2 + 2\omega = 0$ (lines 320–326)**: when differentiating
  $(\Omega_2 + 2\omega) v_y + (\Omega_3 + \beta y) v_z = 0$ with respect to $x$, dividing by
  $\Omega_2 + 2\omega$ assumes $\Omega_2 + 2\omega \neq 0$. The formalization
  (`Papers.arxiv_2310_06937.IsBetaPlaneEulerLayer.second_pderiv_eq_zero`) also covers the
  degenerate subcase $\Omega_1 = 0 \land \Omega_2 + 2\omega = 0$ directly by differentiating the
  third vorticity equation $(\Omega_3 + \beta y) w_z = \beta v$ with respect to $x$, giving
  $v_x = 0$ and hence $u_{yy} = u_{xx} = 0$ without any additional hypothesis.
- **Vertical acceleration term $\tilde w'(t)$ in upper-layer pressure (line 363)**: the
  intermediate display for $\tilde P_z$ omits $-\tilde\rho \tilde w'(t)$ prior to deducing
  $\tilde w(t) = 0$. `Papers.arxiv_2310_06937.IsBetaPlaneEulerLayer.pressure_formula_of_spatial_const`
  retains the exact `deriv w₀ t` term in the $z$-coefficient before deducing `w₀ t = 0` from
  boundedness in $x$ and $y$, after which `deriv w₀ t = 0` vanishes cleanly.
- **Proof of Remark 2.3 (`b_{xx} = b_{yy} = 0`, line 386)**: asserts
  $b_{xx} = b_{yy} = 0$ from $w(t_0) = u(t_0) b_x(x, y)$, whereas differentiating with respect to
  $x$ and $y$ gives $b_{xx} = b_{xy} = 0$ (for example, $b(x, y) = x + \sin y$ has
  $b_{yy} = -\sin y \neq 0$). `Papers.arxiv_2310_06937.remark_x_dep_no_bounded_pressure_solution`
  (`Papers/arxiv_2310_06937/Main.lean`) avoids second derivatives altogether by integrating
  $b_x = w_0(t) / u_0(t)$ directly in $x$.
- **Domain symbol typos in Theorem 2.1 (lines 254, 256, 259)**: line 254 writes
  "$\Omega \in D_\eta$ and $\tilde\Omega \in D_{\eta, \tilde\eta}$" for vorticity in those
  domains, line 256 has a stray trailing `,0`, and line 259 writes "$\Omega$ and $\tilde\Omega$"
  for the domains $D_\eta$ and $D_{\eta, \tilde\eta}$.

## Source & Attribution

- **Title**: *Liouville-type results for time-dependent stratified water flows over variable bottom in the $\beta$-plane approximation*
- **Author**: Calin Iulian Martin
- **Copyright**: Copyright © 2023 Calin Iulian Martin (retained under CC BY 4.0)
- **Source**: [`https://arxiv.org/abs/2310.06937`](https://arxiv.org/abs/2310.06937) (`arXiv:2310.06937v1`; published in *Physics of Fluids*, 2023, DOI `10.1063/5.0156126`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties under Section 5 of CC BY 4.0 ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated formalization adapted from the source preprint, translating its definitions, theorems, and proofs into Lean 4 and documenting two formalization discrepancies: the pressure integration constants in Theorem 2.1 and the cylindrical $\theta$-momentum equation in Section 4 (Appendix), Eq. (4.1). No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview & Scope

This formalization covers the mathematical theory of time-dependent three-dimensional stratified
geophysical water flows over a variable bottom in the equatorial $\beta$-plane approximation from
`arXiv:2310.06937v1`, proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero `sorry`s.

All classical differential operators, fluid domains, governing PDEs, boundary conditions,
harmonic-analyticity regularity arguments, pressure integrations, non-existence obstructions, and
non-vacuity witnesses are formalized directly over `EuclideanSpace ℝ (Fin 3)` using Mathlib's
Fréchet derivative / `ContDiff` calculus and TauCeti's Euclidean Laplacian and real-analyticity
of harmonic functions (`InnerProductSpace.HarmonicOnNhd.analyticOnNhd`).

Two statement discrepancies in the source preprint are refuted by compiled counterexamples and
repaired in full generality:
1. The arbitrary pressure integration constants $C_0, \tilde C_0 \in \mathbb{R}$ in Theorem 2.1
   (alongside the normalized-gauge specialization recovering $\eta \equiv 0$ and
   $\tilde\eta = -p / (\tilde\rho g)$ verbatim).
2. The $\frac{w v_z}{R + z}$ term in the cylindrical $\theta$-momentum equation of Section 4
   (Appendix), Eq. (4.1).

See `## Formalization Notes` for full details.

## Module Inventory

| Module | Scope |
|:--- |:--- |
| [`Papers.arxiv_2310_06937`](Papers/arxiv_2310_06937/) | Top-level paper umbrella re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2310_06937/Defs.lean) | Euclidean coordinates, partial derivatives, Schwarz symmetry, Laplacian identities, `Params`, fluid layers `lowerDomain`/`upperDomain`, Euler system `IsBetaPlaneEulerLayer` and residuals `betaPlaneResidualX`/`Y`/`Z`, boundary conditions, and `IsTwoLayerBetaPlaneFlow` |
| [`Vorticity.lean`](Papers/arxiv_2310_06937/Vorticity.lean) | Harmonicity & $C^\infty$ regularity of constant-vorticity incompressible flows, vorticity equation (Eq. (2.11)), vanishing of all second spatial derivatives (Eqs. (2.12)–(2.21)), and single-layer Liouville spatial constancy + $v = 0$ (Eq. (2.24)) |
| [`Main.lean`](Papers/arxiv_2310_06937/Main.lean) | Single-layer pressure integration and rigidity, Theorem 2.1 (Part 1 iff, velocity rigidity, hydrostatic pressures with constant gauges $C_0, \tilde C_0$, sharp interface/free-surface theorem, normalized-gauge specialization), Remark 2.3 non-existence for $x$-dependent bounded bottoms, intended-domain non-vacuity witness, and compiled pressure-gauge counterexample |
| [`Appendix.lean`](Papers/arxiv_2310_06937/Appendix.lean) | Field-based cylindrical rotating-frame Euler and mass-conservation equations (Eqs. (4.1)–(4.2)), `cylPullback` chain rules, exact finite-radius identities, Taylor error bounds, $R \to \infty$ limits recovering `betaPlaneResidualX`/`Y`/`Z` and `div3`, and compiled $\theta$-momentum counterexample |

## Source-to-Lean Correspondence

| Source Location | Paper Content | Lean Declarations |
|:--- |:--- |:--- |
| Section 2, Eqs. (2.1)–(2.10) | Fluid layers $D_\eta(t), D_{\eta, \tilde\eta}(t)$, $\beta$-plane Euler & mass conservation, kinematic/dynamic boundary conditions, vorticity | `Papers.arxiv_2310_06937.Params`, `lowerDomain`, `upperDomain`, `IsBetaPlaneEulerLayer`, `betaPlaneResidualX`, `betaPlaneResidualY`, `betaPlaneResidualZ`, `IsKinematicFreeSurface`, `IsKinematicInterface`, `IsKinematicBed`, `IsInterfacePressureBalance`, `IsDynamicFreeSurface`, `IsTwoLayerBetaPlaneFlow`, `vorticity3`, `HasConstantVorticity` |
| Proof of Theorem 2.1 (Eq. (2.11)) | Pressure elimination yielding the 3-component vorticity equation | `Papers.arxiv_2310_06937.IsBetaPlaneEulerLayer.vorticity_eq` |
| Proof of Theorem 2.1 (Eqs. (2.12)–(2.21)) | Harmonicity of $(u, v, w)$ and vanishing of all second spatial derivatives (all vorticity subcases) | `Papers.arxiv_2310_06937.harmonicOnNhd_of_div_zero_curl_const`, `Papers.arxiv_2310_06937.IsBetaPlaneEulerLayer.second_pderiv_eq_zero` |
| Theorem 2.1, Part 1 (Eq. (2.24)) | Equivalence between constant vorticity and spatially constant $(u(t), 0, w(t))$, $(\tilde u(t), 0, \tilde w(t))$ | `Papers.arxiv_2310_06937.IsBetaPlaneEulerLayer.velocity_spatial_const_and_v_eq_zero`, `Papers.arxiv_2310_06937.theorem_main_part1_iff` |
| Theorem 2.1, Part 2 | Bounded pressures and $y$-dependent bed imply $u = \tilde u = -\omega R / 2$, $v = w = \tilde v = \tilde w = 0$, hydrostatic pressures $C_0 - \rho g z$, $\tilde C_0 - \tilde\rho g z$ | `Papers.arxiv_2310_06937.IsBetaPlaneEulerLayer.velocity_rigid_and_hydrostatic_of_bounded_pressure`, `Papers.arxiv_2310_06937.theorem_main_velocity_and_pressure` |
| Theorem 2.1, Part 3 | Distinct densities $\rho \neq \tilde\rho$: flat constant interface $\eta$, traveling free surface $\tilde\eta$, normalized-gauge specialization, and pressure-gauge counterexample | `Papers.arxiv_2310_06937.theorem_main_interface_and_freeSurface`, `Papers.arxiv_2310_06937.theorem_main_normalized_gauge`, `Papers.arxiv_2310_06937.exists_nontrivial_twoLayerBetaPlaneFlow`, `Papers.arxiv_2310_06937.erratum_pressure_gauge_counterexample` |
| Remark 2.3 | Non-existence of bounded-pressure constant-vorticity solutions for bounded bottoms with $b_x \neq 0$ | `Papers.arxiv_2310_06937.remark_x_dep_no_bounded_pressure_solution` |
| Section 4 (Appendix), Eqs. (4.1)–(4.2) | Cylindrical-coordinate Euler and mass-conservation equations, equatorial pullback, Taylor remainder bounds, $R \to \infty$ limits, and $\theta$-momentum counterexample | `Papers.arxiv_2310_06937.cylPullback`, `cylMomentumX`, `cylMomentumTheta`, `cylMomentumThetaSource`, `cylMomentumZ`, `cylMass`, `cylMass_expand`, `tendsto_cylMass_pullback`, `tendsto_cylMomentumX_pullback`, `tendsto_cylMomentumTheta_pullback`, `tendsto_cylMomentumZ_pullback_at_zero`, `tendsto_cylMomentumZ_pullback_rel`, `erratum_cyl_theta_momentum_counterexample`, `abs_cyl_coriolis_x_sub_betaPlane_le` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2310_06937
lake exe module-system PaperLib Papers
```
