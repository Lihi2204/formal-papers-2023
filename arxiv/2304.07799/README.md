# Formalization of `arXiv:2304.07799v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Mass-diffusion internal energy balance (`Section 3.2`, `apssamp.tex`, line 568 vs. Eq. (28) / `eq:dalpdt_md` at line 576)**:
   In Section 3.2, the mass-diffusion sub-system is written on line 568 in conservative form as
   $\partial_t(\alpha_k \rho_k e_k) = -\alpha_k \rho_k \mathbf{w}_k \cdot \nabla e_k - \alpha_k p_k \nabla \cdot \mathbf{w}_k - p_I \partial_t \alpha_k := \mathcal{E}_k - p_I \partial_t \alpha_k$,
   whereas expanding the conservative diffusive energy flux $-\nabla \cdot (\alpha_k \rho_k e_k \mathbf{w}_k)$ from Section 2.3 (Eq. (14) / `eq:final_model`, lines 399–408) yields $-\alpha_k \rho_k \mathbf{w}_k \cdot \nabla e_k + e_k \mathcal{C}_k$, so that $\mathcal{E}_k - p_I \partial_t \alpha_k$ equals the non-conservative internal-energy rate $\alpha_k \rho_k \partial_t e_k$. Under $\alpha_k \rho_k \partial_t e_k = \mathcal{E}_k - p_I \partial_t \alpha_k$ together with $\partial_t(\alpha_k \rho_k) = \mathcal{C}_k$ and instantaneous pressure equilibrium $\partial_t p_1 = \partial_t p_2$, the volume-fraction evolution formula in Eq. (28) (`eq:dalpdt_md`) holds identically (`Papers.arxiv_2304_07799.massDiffusionVolFracRate_eq` and witness `massDiffusionVolFracRate_eq_nonvacuous` in `Papers/arxiv_2304_07799/RelaxationAndDiffusion.lean`). Conversely, if $\partial_t(\alpha_k \rho_k e_k) = \mathcal{E}_k - p_I \partial_t \alpha_k$ were imposed literally when $\mathcal{C}_1 \ne 0$, the pressure-difference terms $p_k \mathcal{C}_k / (\alpha_k \rho_k)$ would cancel out of $\partial_t p_k$, yielding $\partial_t \alpha_1 = 0 \ne 1/2$ on the symmetric test state in `Papers.arxiv_2304_07799.massDiffusionVolFracRate_conservative_counterexample` (with joint satisfiability witness `massDiffusionVolFracRate_conservative_counterexample_nonvacuous`).

2. **Spatial dimension constraint $d \le 3$ for Stokes viscous dissipation (`Section 2.1`, Eq. (4) / `eq:newton_vis`, line 277; `Appendix`, line 875)**:
   The Newtonian viscous stress tensor $\overline{\overline{\tau}}_k = 2\mu_k \overline{\overline{D}}_k + (\mu_{b,k} - \frac{2}{3}\mu_k)(\nabla \cdot \mathbf{u}_k)\mathbf{I}$ uses the 3D Stokes bulk trace coefficient $-2/3$, which implicitly restricts spatial dimension to $d \le 3$. Both `Papers.arxiv_2304_07799.viscousDissipation_nonneg` (`Papers/arxiv_2304_07799/MixtureSplitting.lean`) and `Papers.arxiv_2304_07799.secondLaw_entropy_dissipation` (`Papers/arxiv_2304_07799/EntropyDissipation.lean`) make `hd : d ≤ 3` explicit; `Papers.arxiv_2304_07799.viscousDissipation_four_dim_counterexample` verifies that in dimension $d = 4$ with $\alpha = 1$, $\mu = 1$, $\mu_b = 0$, and isotropic strain $\nabla \mathbf{u} = \mathbf{I}$, viscous dissipation is $-8/3 < 0$.

3. **Non-equilibrium hypothesis $\mathcal{Q}_0 \ne 0$ for thermal-relaxation pressure equilibrium (`Section 3.1`, Eqs. (24)–(25) / `eq:sub_relax_alpk`–`eq:kappa`, lines 518–528)**:
   Deriving $\Lambda$ uniquely from $\partial_t p_0 = \partial_t p_1$ and $\partial_t \alpha_k = \Lambda \mathcal{Q}_k$ in `Papers.arxiv_2304_07799.thermalRelax_pressureEquil_coeff` (`Papers/arxiv_2304_07799/RelaxationAndDiffusion.lean`) requires the implicit non-equilibrium guard `hQ : thermalRelaxation η T 0 ≠ 0`, since at thermal equilibrium ($\mathcal{Q}_0 = 0$) every $\Lambda \in \mathbb{R}$ satisfies the zero-rate equations (`thermalRelax_pressureEquil_at_equil_arbitrary`). Conversely, setting $\Lambda = \mathrm{pressureEquilCoeff}$ unconditionally enforces $\partial_t p_0 = \partial_t p_1$ without `hQ` (`thermalRelax_pressureEquil_coeff_forward`).

## Source & Attribution

- **Title**: *On the computation of thermo-relaxing multi-component flows with the Baer-Nunziato model*
- **Author(s)**: Chao Zhang, Lifeng Wang
- **Copyright**: Copyright © 2023 Chao Zhang, Lifeng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.07799 (`arXiv:2304.07799v1`); arXiv physics.flu-dyn (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers the pointwise mixture-splitting identities, differential-calculus
second-law entropy dissipation proof, pressure-equilibrium relaxation ODE reductions, analytical
linearized ODE solution, and exact 1D pure-diffusion profile in `arXiv:2304.07799v1`, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Two-phase mixture splitting & constitutive identities** (`Section 2.1–2.4`): mass fractions
  $y_k = \alpha_k \rho_k / \rho$, mass-weighted velocity $\mathbf{u}$, diffusion velocities
  $\mathbf{w}_k = \mathbf{u}_k - \mathbf{u}$ with diffusive mass-flux conservation
  $\mathbf{J}_0 + \mathbf{J}_1 = \mathbf{0}$, interfacial pressure identity
  $p_k - p_I = \alpha_{k^*}(p_k - p_{k^*})$, total energy decomposition into advective and
  diffusive kinetic parts, Newtonian viscous stress splitting and non-negativity of viscous
  dissipation $\mathcal{S}_k \ge 0$ in spatial dimension $d \le 3$, and Kagan–Tang
  baro-diffusion coefficients $D_{pk}$.
- **Second-law entropy dissipation inequality** (`Section 2.3` & `Appendix`): exact decomposition
  of the reduced two-phase entropy production rate (taking the reduced phase entropy balance
  Eq. (16) / `eq:reduce_entropy` at line 433 as an explicit hypothesis) into pressure relaxation, thermal relaxation,
  viscous dissipation, and Fourier heat conduction, establishing non-negativity of total entropy
  production in spatial dimension $d \le 3$.
- **Fractional-step relaxation & analytical diffusion solution** (`Section 3.1–3.2` &
  `Section 4.1`): pressure-equilibrium volume-fraction coefficient $\Lambda$ and effective
  thermal relaxation rate $\widehat{\eta}_k$, exact analytical solution of the linearized
  two-temperature relaxation ODE system (including initial conditions, conservation invariant,
  exponential decay, and asymptotic equilibrium limit), pressure-equilibrium mass-diffusion
  volume-fraction rate, and exact 1D error-function binary pure-diffusion density profile solving
  the diffusion and mass-continuity PDEs.

Full multi-dimensional PDE derivations in Sections 2.1–2.4, the two-component Simakov-to-Kagan–Tang
closure equivalence, discrete numerical schemes, and empirical computational fluid dynamics
simulation plots in Section 4 (beyond the exact analytical 1D error-function pure-diffusion
profile in Section 4.1) are outside the scope of this formalization.

## Module Map

- `Papers/arxiv_2304_07799/MixtureSplitting.lean` — Two-phase mixture variables, velocity
  splitting, energy decomposition, Newtonian viscous stress splitting, and baro-diffusion
  coefficients.
- `Papers/arxiv_2304_07799/EntropyDissipation.lean` — Inter-phase relaxation terms, Euclidean
  divergence/gradient product identity, Fourier heat conduction, and the Appendix second-law
  entropy dissipation proof.
- `Papers/arxiv_2304_07799/RelaxationAndDiffusion.lean` — Pressure-equilibrium thermal relaxation
  rate reduction, analytical linearized relaxation ODE solution, mass-diffusion volume-fraction
  evolution, and exact 1D error-function diffusion solution.
- `## Formalization Notes` — Formalization notes and statement discrepancies relative
  to `arXiv:2304.07799v1`.
