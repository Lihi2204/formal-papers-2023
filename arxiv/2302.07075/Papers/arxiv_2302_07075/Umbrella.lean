module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanrui Pang, Siming Liu, Rong Liu, "Orbits
   of charged particles with an azimuthal initial velocity in a dipole magnetic field",
   arXiv:2302.07075 (v1), https://arxiv.org/abs/2302.07075. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07075.CrossingParity
public import Papers.arxiv_2302_07075.Defs
public import Papers.arxiv_2302_07075.DipoleDynamics
public import Papers.arxiv_2302_07075.EscapeWitnesses
public import Papers.arxiv_2302_07075.OpenPeriodicOrbits
public import Papers.arxiv_2302_07075.OrbitGeometry

/-!
# Orbits of Charged Particles with an Azimuthal Initial Velocity in a Dipole Magnetic Field

Root export module for the Lean 4 formalization of Hanrui Pang, Siming Liu, and Rong Liu,
*Orbits of charged particles with an azimuthal initial velocity in a dipole magnetic field*
(`arXiv:2302.07075v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module structure

* `Papers.«arxiv-2302.07075».Defs`: autonomous reflection-symmetric second-order planar ODE
  systems, open orbits, minimum positive periods, symmetric open periodic orbits, the Størmer
  effective potential `V(z, \rho)`, Hamiltonian `H`, force components, and equatorial turning-point
  radii `\rho_{\min}(H)`, `\rho_{\max}(H)`.
* `Papers.«arxiv-2302.07075».OpenPeriodicOrbits`: global initial-value uniqueness, time-reversal
  symmetry of open orbits, half-period static point existence and uniqueness, quarter-period
  perpendicular equatorial crossing, and the perpendicular-crossing converse (Section III).
* `Papers.«arxiv-2302.07075».DipoleDynamics`: conservative force relations, energy conservation,
  equatorial saddle point at `(0, 2)` with critical energy `H = 1/32`, radial virial identity,
  radial escape criterion beyond `(2H)^{-1/3}`, dipole field line `r = 2 \cos^2 \lambda`,
  equatorial radial confinement, and radial threshold counterexample (Sections II and IV).
* `Papers.«arxiv-2302.07075».OrbitGeometry`: equatorial-plane invariance, full-period crossing
  multiplicity, equal crossing radii at `T/4` and `3T/4`, canonical Hamiltonian partial derivatives,
  polar thalweg and outer boundary characterizations, and uniqueness of equatorial turning-point
  roots in `(0, 2)` (Sections I–IV).
* `Papers.«arxiv-2302.07075».CrossingParity`: transverse crossing-number parity law for
  equatorial and thalweg crossings and vanishing of `\lambda_{\max} + \lambda_{\min}` on symmetric
  open periodic orbits (Section IV).
* `Papers.«arxiv-2302.07075».EscapeWitnesses`: non-static symmetric open periodic orbit witness
  and global Størmer open-orbit witness launched from `(0, 3)` (Sections III and IV).
-/

public section

namespace Papers.arxiv_2302_07075

end Papers.arxiv_2302_07075
