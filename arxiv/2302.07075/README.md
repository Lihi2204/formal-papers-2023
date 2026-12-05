# Orbits of Charged Particles with an Azimuthal Initial Velocity in a Dipole Magnetic Field

Lean 4 formalization of the analytical mathematical results of Hanrui Pang, Siming Liu, and Rong
Liu, *Orbits of charged particles with an azimuthal initial velocity in a dipole magnetic field*
(`arXiv:2302.07075v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Reference: Hanrui Pang, Siming Liu, and Rong Liu, *Orbits of charged particles with an azimuthal
initial velocity in a dipole magnetic field*, `arXiv:2302.07075v1` (`apssamp.tex`).

### 1. Radial Speed Sign Beyond $r > (4H)^{-1/3}$ (`apssamp.tex`, Section IV, line 505)

#### Source Statement

In Section IV (`apssamp.tex`, line 505), the paper states:

> "Since $\dot{r}>0$ with $r = (\rho^2+z^2)^{1/2}$ for $r>(4H)^{-1/3}$\,,\citep{1978CeMec..17..215M} we only consider the domain with $r\le (4H)^{-1/3}$, beyond which all particles escape to infinity."

#### Note

Under the paper's standing assumptions (a trajectory $(z(t), \rho(t))$ of the Størmer equations
with energy $H > 0$), the assertion that $\dot{r} > 0$ whenever $r > (4H)^{-1/3}$ does not hold
without additional hypotheses on the initial radial velocity $\dot{r}$ and the threshold radius:

1. **Zero and negative $\dot{r}(t)$ for open orbits with $r(t) > (4H)^{-1/3}$**:
   Consider an open orbit launched from rest in the meridian plane at $(z_0, \rho_0) = (0, 3)$ with
   $(p_{z,0}, p_{\rho,0}) = (0, 0)$. Its conserved energy is
   $$H_0 = V(0, 3) = \frac{1}{2}\left(\frac{1}{3} - \frac{1}{9}\right)^2 = \frac{2}{81} > 0,$$
   and its initial spherical radius is
   $$r(0) = 3 > (4H_0)^{-1/3} = \left(\frac{81}{8}\right)^{1/3} \approx 2.1634.$$
   Because $\dot{z}(0) = p_{z,0} = 0$ and $\dot{\rho}(0) = p_{\rho,0} = 0$, the radial speed at
   $t = 0$ satisfies $\dot{r}(0) = (z(0)\dot{z}(0) + \rho(0)\dot{\rho}(0))/r(0) = 0$, violating
   $\dot{r} > 0$. Moreover, by time-reversal symmetry of open orbits ($z(-t) = z(t)$,
   $\rho(-t) = \rho(t)$), the unique global trajectory through $(0, 3)$ satisfies
   $r(t) \ge 3 > (4H_0)^{-1/3}$ for every $t \in \mathbb{R}$, with $\dot{r}(t) < 0$ for all
   $t < 0$ and $\dot{r}(t) > 0$ for all $t > 0$.

2. **Radial virial threshold $(2H)^{-1/3}$ vs. $(4H)^{-1/3}$**:
   Along any Størmer trajectory of energy $H$, differentiating $R(t) = r(t)^2 = z(t)^2 + \rho(t)^2$
   twice yields the exact radial virial identity
   $$\ddot{(r^2)} = 4H - \frac{2}{r^3} + \frac{2\rho^2}{r^6}.$$
   Since $2\rho^2/r^6 > 0$, the condition $r \ge (2H)^{-1/3}$ (i.e., $4H - 2/r^3 \ge 0$) ensures
   $\ddot{(r^2)} > 0$, so if in addition $\dot{r}(t_0) \ge 0$, then $\dot{r}(t) > 0$ for all
   $t > t_0$ and $r(t) \to +\infty$ as $t \to +\infty$. By contrast, along the bounding dipole
   field line $r = 2\cos^2\lambda = 2(\rho/r)^2$, the potential satisfies $V(z, \rho) = 1/(4r^3)$,
   so a zero-velocity point on that field line has energy $H = 1/(4r^3)$, i.e., $r = (4H)^{-1/3}$.

#### Lean Formalization

- **Counterexamples**:
  - `Papers.«arxiv-2302.07075».stormer_radial_threshold_counterexample` (`DipoleDynamics.lean`):
    proves $H_0 = 2/81 > 0$, $r_0 = 3 > (4H_0)^{-1/3}$, and $\dot{r}(0) = 0$ for every Størmer
    trajectory launched from $(0, 3)$ with zero meridian velocity.
  - `Papers.«arxiv-2302.07075».stormer_radial_threshold_witness` (`EscapeWitnesses.lean`):
    constructs the global Størmer open orbit $(z(t), \rho(t))$ through $(0, 3)$ and proves
    $r(t) > (4H_0)^{-1/3}$ for all $t \in \mathbb{R}$, $\dot{r}(0) = 0$, $\dot{r}(t) < 0$ for all
    $t < 0$, and $\dot{r}(t) > 0$ for all $t > 0$.
- **Adjusted formulations and Boundary Identities**:
  - `Papers.«arxiv-2302.07075».stormer_virial_identity` and
    `Papers.«arxiv-2302.07075».stormer_radial_sq_second_deriv` (`DipoleDynamics.lean`).
  - `Papers.«arxiv-2302.07075».stormer_radial_escape` (`DipoleDynamics.lean`): proves
    $\dot{r}(t) > 0$ for all $t > t_0$ and $r(t) \to +\infty$ as $t \to +\infty$ under the sharp
    hypotheses $H_0 > 0$, $r(t_0) \ge (2H_0)^{-1/3}$, and $\dot{r}(t_0) \ge 0$.
  - `Papers.«arxiv-2302.07075».stormer_field_line_two_potential` (`DipoleDynamics.lean`) and
    `Papers.«arxiv-2302.07075».stormer_outer_boundary_iff` (`OrbitGeometry.lean`): verify
    $V(z, \rho) = 1/(4r^3)$ along $r = 2\cos^2\lambda$ and the outer-side equivalence
    $r \le (4V(z, \rho))^{-1/3} \iff r \le 2\cos^2\lambda$.

## Source & Attribution

- **Title**: *Orbits of charged particles with an azimuthal initial velocity in a dipole magnetic field*
- **Author(s)**: Hanrui Pang, Siming Liu, Rong Liu
- **Copyright**: Copyright © 2023 Hanrui Pang, Siming Liu, Rong Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.07075 (`arXiv:2302.07075v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every analytical definition, equation of motion, conservation law, symmetry property, crossing-index
parity statement, and boundary characterization in `apssamp.tex` is
formalized and verified under standard Lean axioms:

- **Section II**: Dimensionless Størmer meridian-plane Hamiltonian
  $H = \frac{1}{2}(p_z^2 + p_\rho^2) + V(z, \rho)$, effective potential
  $V(z, \rho) = \frac{1}{2}[1/\rho - \rho/(z^2 + \rho^2)^{3/2}]^2$, canonical Hamiltonian
  differential equations, odd/even equatorial force parity, and conservation of $H$ along
  trajectories (`Defs.lean`, `DipoleDynamics.lean`, `OrbitGeometry.lean`).
- **Section III (Subsections III.A–III.B)**: Global initial-value uniqueness for
  $C^1$ autonomous reflection-symmetric second-order planar systems; time-reversal symmetry
  $z(t) = z(-t)$, $\rho(t) = \rho(-t)$ of open orbits launched from rest; existence, distinctness,
  and uniqueness in $(0, T)$ of the half-period static point $t = T/2$; half-period reflection
  antiperiodicity $z(t) = -z(t - T/2)$, $\rho(t) = \rho(t - T/2)$ of symmetric open periodic
  orbits; perpendicular equatorial crossings at $t = T/4$ and $t = 3T/4$ at equal distance from the
  origin; uniqueness of the perpendicular crossing in $[0, T/2)$ and exact multiplicity two in
  $[0, T)$; and the converse showing that any open orbit crossing $z = 0$ perpendicularly at
  $t_1 > 0$ is a symmetric open periodic orbit (`OpenPeriodicOrbits.lean`, `OrbitGeometry.lean`).
- **Section IV**:
  - Equatorial saddle point $(z, \rho) = (0, 2)$ with critical energy $H = 1/32$, zero-potential
    thalweg $\rho^2 = (z^2 + \rho^2)^{3/2} \iff r = \cos^2 \lambda$, and outer boundary equivalence
    $r \le (4 V(z, \rho))^{-1/3} \iff r \le 2\cos^2\lambda$ (`DipoleDynamics.lean`,
    `OrbitGeometry.lean`).
  - Exact meridian-plane radial virial identity $\ddot{(r^2)} = 4H - 2/r^3 + 2\rho^2/r^6$, sharp
    radial escape criterion ($r(t_0) \ge (2H)^{-1/3}$ and $\dot{r}(t_0) \ge 0 \implies \dot{r}(t) > 0$
    for $t > t_0$ and $r(t) \to +\infty$), potential identity $V(z, \rho) = 1/(4r^3)$ along
    $r = 2\cos^2\lambda$, and counterexample to the unguarded claim $\dot{r} > 0$ for
    $r > (4H)^{-1/3}$ (`DipoleDynamics.lean`, `EscapeWitnesses.lean`, `## Formalization Notes`).
  - Equatorial turning-point radii $\rho_{\min}(H)$ and $\rho_{\max}(H)$ for $0 < H < 1/32$,
    uniqueness of the roots of $V(0, \rho) = H$ in $(0, 2)$, and radial confinement of equatorial
    trajectories (`DipoleDynamics.lean`, `OrbitGeometry.lean`).
  - Transverse crossing-number parity law linking odd/even equatorial and thalweg crossing counts
    in $(0, T/2)$ to opposite-side vs. same-side static endpoints (`CrossingParity.lean`).
  - Antiperiodicity of magnetic latitude $\lambda = \arcsin(z / r)$ and vanishing of
    $\lambda_{\max} + \lambda_{\min}$ along symmetric open periodic orbits (`CrossingParity.lean`).

Numerical RK45 integrations, mLCE/escape-time/crossing-time heatmaps, and qualitative descriptions
of numerical phase-space plots in Section IV (Figures 1–7) are empirical computations rather than
mathematical theorems and lie outside the formalization scope.

## Module Map

- `Papers/arxiv-2302.07075.lean`: root export module importing all formalization leaves.
- `Papers/arxiv-2302.07075/Defs.lean`: structures, trajectory/periodicity predicates, and Størmer
  Hamiltonian/potential/turning-point definitions.
- `Papers/arxiv-2302.07075/OpenPeriodicOrbits.lean`: Section III general and symmetric open
  periodic orbit theorems.
- `Papers/arxiv-2302.07075/DipoleDynamics.lean`: Section II & IV Størmer dynamics, energy
  conservation, saddle point, radial escape, equatorial turning points, and formalization note counterexample.
- `Papers/arxiv-2302.07075/OrbitGeometry.lean`: equatorial invariance, full-period crossing
  multiplicity, canonical Hamiltonian derivatives, and thalweg/boundary characterizations.
- `Papers/arxiv-2302.07075/CrossingParity.lean`: transverse crossing parity and magnetic-latitude
  symmetry diagnostics.
- `Papers/arxiv-2302.07075/EscapeWitnesses.lean`: non-static periodic orbit witness and global
  Størmer equatorial trajectory witness launched from `(0, 3)`.
- `## Formalization Notes`: formalization note and counterexample for the Section IV
  radial escape threshold statement.
