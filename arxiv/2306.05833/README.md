# Formalization of arXiv:2306.05833 — *Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails*

- **Paper**: Olivier Pironneau and Pierre-Henri Tournier, *Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails* ([arXiv:2306.05833](https://arxiv.org/abs/2306.05833), version `arXiv:2306.05833v1`)
- **Source**: `scatteringPHT.tex` (compiled lines 1–987, up to `\end{document}`)
- **Root umbrella**: `Papers/arxiv-2306.05833.lean` (`Papers.«arxiv-2306.05833»`)
- **Reused upstream foundations**:
  - `PaperLib.Analysis.KineticTransport.SphericalTurnOperator` (`UnitSphere`, `sphereMeasure`, `sphereArea`, `sphereArea_three`)
  - `PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Generalized` (`Complex.expIntegralTail`)
  - `PaperLib.Geometry.ConvexBoundary.ConvexPerimeter` (`Convex.map_variationMeasure_eq_euclideanHausdorffMeasure_restrict_frontier`)
  - `PaperLib.Probability.Distributions.UniformSphere` (`ProbabilityTheory.map_inner_uniformSphereMeasure_of_finrank_eq_three`)
  - `TauCeti.Analysis.BoundedVariation.ReducedBoundary` (`TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal`)
  - `TauCeti.Analysis.SpecialFunctions.SmoothTransition`
  - `TauCeti.Geometry.Euclidean.Volume.Sphere`
  - `TauCeti.MeasureTheory.Constructions.HaarToSphere`
  - `TauCeti.Probability.Distributions.Uniform.Finite` (`TauCeti.Probability.uniformSphereMeasure`, `TauCeti.Probability.integral_uniformMeasure`)
- **Scope & Axiom Status**: Formalizes all mathematical definitions, integral representations, moment reductions, superposition decompositions, and propositions of `arXiv:2306.05833v1` (excluding empirical finite-element/$\mathcal{H}$-matrix numerical simulations in Sections 4, 5.3, and 6 whose external data tables are not part of the source archive) with `0` errors, `0` warnings, and `0` `sorry`s strictly under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Formalization Notes

All notes below refer to the compiled LaTeX source
`scatteringPHT.tex` (`arXiv:2306.05833v1`, up to `\end{document}` at
line 987). Compiling Lean counterexamples on canonical carriers are verified in
`Papers/arxiv-2306.05833/ErrataCounterexamples.lean` and `Papers/arxiv-2306.05833/Stratified1D.lean`.

### 1. Scattering Albedo Factor in Eqs. `(RTa)` (line 263) and `(ssource)` (line 290)

- **Compiled source**: Equations `(RTa)` (line 263) and `(ssource)` (line 290) write
  $$\mathcal{S}_\nu(\mathbf{x}, \boldsymbol{\omega}) = \kappa_\nu(\mathbf{x})(1 - a_\nu(\mathbf{x}))\bigl(B_\nu(T(\mathbf{x})) + \beta_\nu(\mathbf{x})\,\boldsymbol{\omega}\cdot\mathbf{K}_\nu(\mathbf{x})\bigr) + \kappa_\nu(\mathbf{x})\,a_\nu(\mathbf{x})\,J_\nu(\mathbf{x}),$$
  multiplying the anisotropic flux term $\beta_\nu \boldsymbol{\omega} \cdot \mathbf{K}_\nu$ by $(1 - a_\nu)$ rather than $a_\nu$.
- **Note**: Substituting $p_\nu(\boldsymbol{\omega}, \boldsymbol{\omega}') = 1 + \beta_\nu \boldsymbol{\omega}\cdot\boldsymbol{\omega}'$ into the scattering integral $\frac{1}{4\pi}\kappa_\nu a_\nu \int_{S^2} p_\nu(\boldsymbol{\omega}, \boldsymbol{\omega}') I_\nu(\boldsymbol{\omega}')\,\mathrm{d}\omega'$ of Section 2 (eq. `(onea)`, line 218) yields $\kappa_\nu a_\nu(J_\nu + \beta_\nu \boldsymbol{\omega}\cdot\mathbf{K}_\nu)$, so the factor on $\beta_\nu \boldsymbol{\omega}\cdot\mathbf{K}_\nu$ is $a_\nu$ rather than $1 - a_\nu$. For $\kappa_\nu = 1$, $a_\nu = 1/4$, $\beta_\nu = 1/2$, $B_\nu = 1$, $J_\nu = 1$, and $\mathbf{K}_\nu = \frac{1}{3}\mathbf{e}_0$, the literal `(ssource)` formula evaluates to $9/8$ whereas the consistent source evaluates to $25/24$ (`erratum1_source_prefactor_counterexample`).
- **Amended formalization**: `rteSource3D` in `Papers/arxiv-2306.05833/PhaseAndPlanck.lean` uses $\kappa(1 - a) B + \kappa a(J + \beta\langle\boldsymbol{\omega}, \mathbf{K}\rangle)$ (`rteTransportLHS_eq_iff`).

### 2. Sign of $(\mathbf{y} - \mathbf{x})$ in the Radiative Flux Eq. `(gen1)` (lines 325, 332)

- **Compiled source**: Equation `(gen1)` writes $(\mathbf{y} - \mathbf{x})$ in the boundary flux integral $\mathbf{K}^E_\nu(\mathbf{x})$ (line 325) and volume flux integral $\mathcal{K}[\mathcal{S}_\nu](\mathbf{x})$ (line 332).
- **Note**: Along a backward characteristic $\mathbf{y} = \mathbf{x} - s\boldsymbol{\omega}$ ($s > 0$), the unit propagation direction at $\mathbf{x}$ is $\boldsymbol{\omega} = (\mathbf{x} - \mathbf{y})/|\mathbf{y} - \mathbf{x}| = -(\mathbf{y} - \mathbf{x})/|\mathbf{y} - \mathbf{x}|$. Using $(\mathbf{y} - \mathbf{x})$ negates $\mathbf{K}_\nu(\mathbf{x})$; on the unit ball $B(0, 1) \subset \mathbb{R}^3$ with $\kappa_\nu = 1$ and $\mathcal{S}_\nu(\mathbf{y}, \boldsymbol{\omega}) = \max(0, \omega_0)$, the literal integral is the exact negative of `volumeFlux3D` (`erratum2_flux_sign_counterexample`).
- **Amended formalization**: `boundaryFlux3D`, `volumeFlux3D`, and `fluxVector3D_charIntensity3D_eq` in `Papers/arxiv-2306.05833/IntegralFormulation3D.lean` use $(\mathbf{x} - \mathbf{y})$.

### 3. Incoming vs. Outgoing Ray Direction and Normal-Weight Sign in Eqs. `(SE1)` (line 304), `(SE23)` (line 310), `(gen1)` (lines 325–332), `(SEE1)` (lines 367, 383), and `(REE1)` (lines 390, 404)

- **Compiled source**:
  1. Equations `(SE1)`, `(SE23)`, `(SEE1)`, and `(REE1)` evaluate $Q_\nu$ and $\mathcal{S}_\nu$ at $(\mathbf{y} - \mathbf{x})/|\mathbf{y} - \mathbf{x}|$ (and similarly at $(\mathbf{x}'_n - \mathbf{y})/|\mathbf{x}'_n - \mathbf{y}|$ on reflected segments).
  2. Equations `(SE1)` (line 305), `(gen1)` (line 326), `(SEE1)` (line 368), and `(REE1)` (line 391) write the inflow normal weight as $[(\mathbf{y} - \mathbf{x})\cdot\mathbf{n}(\mathbf{y})]_-$.
- **Note**:
  1. Radiation arriving at $\mathbf{x}$ from $\mathbf{y}$ travels in direction $\boldsymbol{\omega} = (\mathbf{x} - \mathbf{y})/|\mathbf{x} - \mathbf{y}|$, whereas $(\mathbf{y} - \mathbf{x})/|\mathbf{y} - \mathbf{x}| = -\boldsymbol{\omega}$ is the opposite direction. When $\beta_\nu \mathbf{K}_\nu \ne 0$, evaluating $\mathcal{S}_\nu$ at $-\boldsymbol{\omega}$ flips the sign of $\beta_\nu\boldsymbol{\omega}\cdot\mathbf{K}_\nu$ (`erratum3_incoming_direction_counterexample`).
  2. For an outward unit normal $\mathbf{n}(\mathbf{y})$ on a bounded open convex domain $\Omega$ and $\mathbf{x} \in \Omega$, $(\mathbf{y} - \mathbf{x})\cdot\mathbf{n}(\mathbf{y}) \ge 0$ (`ae_inner_sub_domainOuterNormal_nonneg`), so $[(\mathbf{y} - \mathbf{x})\cdot\mathbf{n}(\mathbf{y})]_- = 0$ identically; the true inflow weight is $[(\mathbf{x} - \mathbf{y})\cdot\mathbf{n}(\mathbf{y})]_- = (\mathbf{y} - \mathbf{x})\cdot\mathbf{n}(\mathbf{y})$ (`ae_negPart_sub_domainOuterNormal_eq`).
- **Amended formalization**: `ConvexRayGeometry.lean`, `IntegralFormulation3D.lean`, `ReflectiveMoments3D.lean`, and `ReflectiveFlux3D.lean` pass `radialDir y x` ($(\mathbf{x} - \mathbf{y})/|\mathbf{x} - \mathbf{y}|$) and `radialDir y x'` ($(\mathbf{x}' - \mathbf{y})/|\mathbf{x}' - \mathbf{y}|$), and use the inflow normal weight `negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ` (and `negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ`).

### 4. Radial Power, Unnormalized Reflected Direction, and Planar-Mirror Restriction in Proposition 4.1 / Eq. `(REE1)` (lines 391, 394, 403)

- **Compiled source**: In `(REE1)`, $\mathbf{K}^E_{\nu,1}$ (line 391) divides $(\mathbf{y} - \mathbf{x})[(\mathbf{y} - \mathbf{x})\cdot\mathbf{n}(\mathbf{y})]_-$ by $|\mathbf{y} - \mathbf{x}|^3$ instead of $|\mathbf{y} - \mathbf{x}|^4$ (cf. `(gen1)`, line 326), and $\mathbf{K}^E_{\nu,2}$ (line 394) and $\bar{\mathcal{K}}[\mathcal{S}_\nu]$ (line 403) multiply by the unnormalized displacement $(\mathbf{x} - \mathbf{x}'_n)$ instead of the unit arrival direction $(\mathbf{x} - \mathbf{x}'_n)/|\mathbf{x} - \mathbf{x}'_n|$. Moreover, Proposition 4.1 (`prop3`) states the single-reflection unfolding formulas for general reflective boundaries without explicitly restricting to planar mirrors.
- **Note**: Weighting a scalar radiance contribution $c > 0$ by $(\mathbf{x} - \mathbf{x}'_n)$ scales the flux contribution by $|\mathbf{x} - \mathbf{x}'_n|$, violating the physical flux-to-mean-intensity bound $\|\mathbf{K}_\nu\| \le J_\nu$ whenever $|\mathbf{x} - \mathbf{x}'_n| > 1$ (`erratum4_unnormalized_reflected_direction_counterexample`). Furthermore, isometric ray unfolding via hyperplane reflection $\mathcal{R}_m$ holds for planar mirror patches $\Gamma_m \subseteq \partial\Omega \cap \{\langle \cdot, \mathbf{n}_m \rangle = d_m\}$ with convex unfolded domains $\widetilde{\Omega}_m = \operatorname{int}(\overline{\Omega \cup \mathcal{R}_m(\Omega)})$.
- **Amended formalization**: `ReflectiveMoments3D.lean` and `ReflectiveFlux3D.lean` divide by $|\mathbf{y} - \mathbf{x}|^4$ in $\mathbf{K}^E_{\nu,1}$, use the unit vector $(\mathbf{x} - \mathbf{x}'_n)/|\mathbf{x} - \mathbf{x}'_n|$ in $\mathbf{K}^E_{\nu,2}$ and $\bar{\mathcal{K}}[\mathcal{S}_\nu]$, and formalize Proposition 4.1 (`reflMeanIntensity3D_eq`, `reflFluxVector3D_eq`) on $M$ planar reflective patches $\Gamma_m$.

### 5. Rayleigh Azimuthal Prefactor in Section 5.1 (`scatteringPHT.tex` lines 466, 469, and 473)

- **Compiled source**: Section 5.1 (`scatteringPHT.tex` lines 466 and 469) writes
  $$p_\nu(\mu, \mu') = b_\nu + \beta_\nu \mu' + \frac{3}{16}(1 - b_\nu)\bigl(3 - \mu^2 + (3\mu^2 - 1)\mu'^2\bigr)$$
  and line 473 states $\frac{1}{2}\int_{-1}^1 p_\nu(\mu, \mu')\,\mathrm{d}\mu' = 1$.
- **Note**: Since $\int_{-1}^1 (3 - \mu^2 + (3\mu^2 - 1)\mu'^2)\,\mathrm{d}\mu' = 16/3$, multiplying by $\frac{3}{16}(1 - b_\nu)$ gives $\frac{1}{2}\int_{-1}^1 p_\nu(\mu, \mu')\,\mathrm{d}\mu' = \frac{1 + b_\nu}{2}$ (`integral_compositePhase1D_eq`), which equals $1/2 \ne 1$ at $b_\nu = 0$ (`integral_compositePhase1D_zero_ne_one`, `erratum5_rayleigh_normalization_counterexample`). Azimuthal averaging of the 3D Rayleigh phase function $\frac{3}{4}(1 + \cos^2\Theta)$ yields prefactor $\frac{3}{8}$ rather than $\frac{3}{16}$.
- **Amended formalization**: `Stratified1D.lean` proves the exact integral identity `integral_compositePhase1D_eq` ($\frac{1 + b}{2}$) for the literal formula as well as normalization `integral_compositePhase1D_one_eq_one` at $b = 1$.

### 6. Missing $\kappa_\nu a_\nu$ Factor in $\mathcal{P}_\nu(\tau)$ in Eq. `(DefPRS)` (line 496)

- **Compiled source**: Equation `(DefPRS)` (line 496) defines $\mathcal{P}_\nu(\tau) := \frac{3}{16}(1 - b)(-J_\nu(\tau) + 3 L_\nu(\tau))$, omitting the factor $\kappa_\nu a_\nu$.
- **Note**: In `(RTSlab1)` (line 435), the entire scattering integral is multiplied by $\frac{1}{2}\kappa_\nu a_\nu$, so expanding $\frac{1}{2}\kappa_\nu a_\nu \int_{-1}^1 p_\nu(\mu, \mu') I_\nu(\tau, \mu')\,\mathrm{d}\mu' = \mathcal{R}_\nu(\tau) + \mathcal{P}_\nu(\tau)\mu^2$ in `(RTSlab2R)` (line 480) requires $\mathcal{P}_\nu(\tau) = \kappa_\nu a_\nu \cdot \frac{3}{16}(1 - b)(-J_\nu(\tau) + 3 L_\nu(\tau))$ (`erratum6_stratifiedP_prefactor_counterexample`).
- **Amended formalization**: `stratifiedP` in `Papers/arxiv-2306.05833/Stratified1D.lean` includes the $\kappa a$ factor (`scatteringIntegral1D_eq_stratifiedRP`).

### 7. Green's Function Order, Integration Variable, Reflection Sign, and Redundant `1/2` Factor in Eqs. `(source)` (lines 520–522) and `(algo:two)` (lines 532–544)

- **Compiled source**:
  1. Equation `(source)` (line 522) defines $F_i(\tau, t) := \frac{1}{2} E_3(\kappa_\nu|\tau - t|) + \frac{r_\nu}{2} E_3(\kappa_\nu|\tau + t|)$ with $E_3$ in place of $E_i$.
  2. Equation `(algo:two)` (lines 532–533, 543–544) writes $\mathcal{R}^n_\nu(\tau)$ and $\mathcal{P}^n_\nu(\tau)$ evaluated at $\tau$ inside $\int_0^Z \dots \mathrm{d}t$ rather than $\mathcal{R}^n_\nu(t)$ and $\mathcal{P}^n_\nu(t)$.
  3. Equation `(algo:two)` (lines 539–540) subtracts $\frac{1}{2}\int_\tau^Z F_2(\tau, t)\mathcal{R}^n_\nu(t)\,\mathrm{d}t$ in $K^{n+1}_\nu(\tau)$, which gives $-r_\nu$ instead of $+r_\nu$ on the upward ground-reflected term when $r_\nu > 0$.
  4. Equation `(algo:two)` (lines 532–544) writes an extra factor of $\frac{1}{2}$ in front of each $\int_0^Z F_i(\tau, t)\,\dots\,\mathrm{d}t$ integral, even though $\frac{1}{2}$ is already included in $F_i(\tau, t)$ in `(source)` (line 522).
- **Note**: Integrating `(IntForm)` against $\mu^{k-1}$ produces $E_{k+1}$ and $E_{k+3}$ (`erratum7_green_kernel_and_refl_sign_counterexample`, showing $E_1(1) \ne E_3(1)$ and $-(r_\nu/2) E_2(3) \ne +(r_\nu/2) E_2(3)$ for $r_\nu = 1/2$), with source terms evaluated at the integration variable $t$ and no redundant outer $\frac{1}{2}$ factor.
- **Amended formalization**: `stratifiedGreenKernel`, `meanIntensity1D_charIntensity1D_eq`, `flux1D_charIntensity1D_eq`, and `secondMoment1D_charIntensity1D_eq` (Proposition 5.1) in `Papers/arxiv-2306.05833/StratifiedMoments.lean` use $E_i$, evaluate source terms at $t$, preserve the $+r_\nu$ sign on upward reflected radiation, and omit the redundant outer $\frac{1}{2}$ factor.

## Source & Attribution

- **Title**: *Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails*
- **Author(s)**: Olivier Pironneau, Pierre-Henri Tournier
- **Copyright**: Copyright © 2023 Olivier Pironneau, Pierre-Henri Tournier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.05833 (`arXiv:2306.05833v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Planck Spectrum, Anisotropic 3D Phase Function & Monotone Iteration (`PhaseAndPlanck.lean`)**:
   - Formalizes the unscaled and scaled Planck black-body functions (`planckFun`, `scaledPlanckFun`), proves the frequency–temperature rescaling identity (`planckFun_eq_scaledPlanckFun`), positivity, strict temperature monotonicity, and evaluates the exact Stefan–Boltzmann integral $\int_0^\infty \frac{\nu^3}{e^{\nu/T} - 1}\,\mathrm{d}\nu = \frac{\pi^4}{15} T^4$ via `HurwitzZetaValues`.
   - Formalizes the anisotropic 3D phase function $p_\beta(\boldsymbol{\omega}, \boldsymbol{\omega}') = 1 + \beta \langle\boldsymbol{\omega}, \boldsymbol{\omega}'\rangle$ (`anisoPhase3D`), proves nonnegativity characterization $|\beta| \le 1$, spherical normalization $\int_{S^2} p_\beta(\boldsymbol{\omega}, \boldsymbol{\omega}')\,\mathrm{d}\sigma(\boldsymbol{\omega}') = 4\pi$, and verifies the polar-plot instances $\beta \in \{0, 1/2, 3/4\}$ from Figure 1 (`polar`).
   - Establishes the flux-to-mean-intensity inequality $\|\mathbf{K}_\nu\| \le J_\nu$, exact algebraic equivalences between the 3D integro-differential RTE (`(onea)` / `(RTa)`) and its moment-source form (`rteSource3D`), and weak/strict monotonicity of the source and temperature updates under the strict pointwise order `StrictPointwiseLt` (`(oneaa)`).

2. **3D Convex Domain Ray Geometry & Gauss–Green Boundary Change of Variables (`ConvexRayGeometry.lean`)**:
   - Builds the backward exit time $\tau_{\mathbf{x},\boldsymbol{\omega}}$ (`backwardExitTime`), boundary entry map $\mathbf{x}_\Sigma(\mathbf{x}, \boldsymbol{\omega})$ (`backwardEntryPoint`), radial homeomorphism $\partial\Omega \simeq S^2$ (`frontierHomeomorphSphere`), and arc-length optical depth $\int_{[\mathbf{x},\mathbf{y}]} \kappa$ (`segmentOpticalDepth`) on bounded open convex domains $\Omega \subset \mathbb{R}^3$.
   - Proves the polar-coordinate volume formula on $\Omega$ (`integral_convex_eq_integral_sphere_Ioo`) and the Gauss–Green / divergence-theorem change of variables from $S^2$ to $\partial\Omega$ with inflow weight $[(\mathbf{x} - \mathbf{y}) \cdot \mathbf{n}(\mathbf{y})]_- / \|\mathbf{y} - \mathbf{x}\|^3$ (`integral_sphere_eq_integral_frontier_normalWeight`), backed by a concrete unit-ball witness (`ball_zero_one_rayGeometry_witness`).

3. **3D Integral Formulation & Monotone Source Iteration (`IntegralFormulation3D.lean`)**:
   - Defines the characteristic transport solution `charIntensity3D` along backward rays, proves directional differentiability $(\boldsymbol{\omega} \cdot \nabla_{\mathbf{x}} + \kappa) I = \kappa \mathcal{S}$ (`hasDerivAt_charIntensity3D`), nonnegativity, and monotonicity.
   - Proves Proposition 3.1 (`prop2`, eqs. `(SE1)`, `(SE23)`) and the radiative flux decomposition (`(gen1)`) decomposing $J_\nu(\mathbf{x})$ and $\mathbf{K}_\nu(\mathbf{x})$ into boundary and volume integrals (`meanIntensity3D_charIntensity3D_eq`, `fluxVector3D_charIntensity3D_eq`), and verifies monotonicity of the 3D source-iteration step (`iter3DFields_mono`) together with an explicit constant-source unit-ball witness (`ball_zero_one_integralFormulation_witness`).

4. **Single-Reflection 3D Integral Formulation (`ReflectiveFormulation3D.lean`, `UnfoldedOuterNormal.lean`, `ReflectiveBoundaryUnfolding.lean`, `ReflectiveMoments3D.lean`, `ReflectiveFlux3D.lean`, `HalfBallReflectiveWitness.lean`)**:
   - Formalizes orthogonal hyperplane reflection (`mirrorReflect`), directional reflection (`dirReflect`), broken-ray bounce points $\mathbf{x}'_n$ (`mirrorBouncePoint`), the unfolded reflection domain $\widetilde{\Omega} = \operatorname{int}(\overline{\Omega \cup \mathcal{R}_n(\Omega)})$ (`unfoldedDomain`), and reflected ray exit/entry maps (`boundaryExitTime`, `boundaryEntryPoint`), proving broken-ray path length unfolding (`brokenRayLength_eq_mirrorDist`), optical depth unfolding (`brokenOpticalDepth_eq_mirrorOpticalDepth`), geometric ray unfolding (`mirror_ray_unfolding`), and volume change of variables (`integral_mirror_volume_smul`).
   - Proves the boundary unfolding theorems (`frontier_unfoldedDomain_inter_halfSpace`, `ae_domainOuterNormal_unfoldedDomain_eq`, and `integral_mirror_bdry_eq`) via smooth half-space truncation and compact inner regularity on planar mirror patches $\Gamma_m \subseteq \partial\Omega \cap \{\langle \cdot, \mathbf{n}_m \rangle = d_m\}$.
   - Proves Proposition 4.1 (`prop3`, eqs. `(SEE1)`, `(REE1)`) restricted to $M$ planar reflective patches $\Gamma_m \subseteq \partial\Omega \cap \{\langle \cdot, \mathbf{n}_m \rangle = d_m\}$ with convex unfolded domains, expressing $J_\nu(\mathbf{x})$ and $\mathbf{K}_\nu(\mathbf{x})$ (`reflMeanIntensity3D_eq`, `reflFluxVector3D_eq`) with zero external boundary-unfolding oracle assumptions, verifies reduction to the non-reflective formulation when $M = 0$ or $R_\nu = 0$ (`refl_zero_mirrors_eq`), and provides a concrete $M = 1$ intended-domain witness on the open lower unit half-ball (`halfBall_singleMirror_reflFormulation_witness`).

5. **Stratified 1D Approximation, Exponential Integrals & Characteristic Moment Equations (`Stratified1D.lean`, `StratifiedMoments.lean`)**:
   - Formalizes optical thickness $\tau(z) = \int_0^z \rho(z')\,\mathrm{d}z'$, 1D angular moments $J, K, L$, specular boundary conditions (`StratifiedBoundaryCond`), radiative equilibrium (`StratifiedRadiativeEquilibrium`), the composite cloud + Rayleigh phase function (`compositePhase1D`), and the quadratic-in-$\mu$ moment reduction $\mathcal{R} + \mathcal{P}\mu^2$ (`scatteringIntegral1D_eq_stratifiedRP`).
   - Defines exponential integrals $E_p(X) = \int_0^1 e^{-X/\mu} \mu^{p-2}\,\mathrm{d}\mu$ (`expIntegral`), bridges them to `Complex.expIntegralTail`, and proves positivity, strict antitonicity, recurrence, and derivatives.
   - Proves Proposition 5.1 (`algo:two`, eqs. `(source)`, `(IntForm)`) for general ground albedo $r_\nu \in [0, 1]$ via Fubini–Tonelli (`meanIntensity1D_charIntensity1D_eq`, `flux1D_charIntensity1D_eq`, `secondMoment1D_charIntensity1D_eq`, and their $(\mathcal{R}, \mathcal{P})$ corollaries).

6. **Parabolic Cloud Profile & 3D Superposition Split (`StratifiedSplit.lean`)**:
   - Formalizes the parabolic cloud scattering profile $a(z) = 0.3 \cdot \frac{4}{(Z_M - Z_m)^2} (z - Z_m)^+ (Z_M - z)^+$ (`cloudScatteringCoeff`) and proves $0 \le a(z) \le 0.3$, midpoint peak $a((Z_m + Z_M)/2) = 0.3$, and phase-function nonnegativity.
   - Proves the linear superposition split $I = I^E + I^S$ of the 3D integro-differential RTE (`(oneaz)`–`(onea4)`, `rte3D_superposition_split`, `rte3D_boundary_superposition` with `domainOuterNormal Ω x_g` and ground albedo `r_g`), verifies the no-scattering stratified solar radiance $I^S$ (`hasDerivAt_solarIntensityNoScatter`), and proves Archimedes' spherical projection theorem (`meanIntensity3D_comp_coord2`) to obtain the flat-ground reflected solar average $\frac{1}{2} Q^S B_\nu(T_S) r_\nu E_3(\kappa Z)$ (`flatGroundReflectedSolarMean`).

## Source-to-Lean Correspondence

| Paper Item (`scatteringPHT.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Fig. 1 (`polar`, lines 193–208) | `PhaseAndPlanck.lean` | `anisoPhase3D`, `anisoPhase3D_nonneg_iff`, `anisoPhase3D_polar_witnesses` |
| Sec. 2, 3D RTE & equilibrium (`(onea)`, lines 215–230) | `PhaseAndPlanck.lean` | `planckFun`, `rteSource3D`, `rteTransportLHS_eq_iff`, `radiativeEquilibrium3D_iff` |
| Sec. 2, Monotone scheme (`(oneaa)`, lines 233–250) | `PhaseAndPlanck.lean` | `StrictPointwiseLt`, `rteSource3D_mono_of_nonneg`, `rteSource3D_strictPointwiseLt_of_pos`, `temperatureUpdate3D_mono` |
| Sec. 3, Characteristic solution & `(ssource)` (lines 282–292) | `ConvexRayGeometry.lean`, `IntegralFormulation3D.lean` | `backwardExitTime`, `backwardEntryPoint`, `segmentOpticalDepth`, `charIntensity3D`, `hasDerivAt_charIntensity3D` |
| Sec. 3.1, Prop. 3.1 (`prop2`, `(SE1)`, `(SE23)`, lines 298–314) | `ConvexRayGeometry.lean`, `IntegralFormulation3D.lean` | `integral_sphere_eq_integral_frontier_normalWeight`, `boundaryMeanIntensity3D`, `volumeMeanIntensity3D`, `meanIntensity3D_charIntensity3D_eq` |
| Sec. 3.1–3.2, Flux `(gen1)` & iteration (lines 317–346) | `IntegralFormulation3D.lean` | `boundaryFlux3D`, `volumeFlux3D`, `fluxVector3D_charIntensity3D_eq`, `iter3DFields`, `iter3DFields_mono`, `ball_zero_one_integralFormulation_witness` |
| Sec. 4, Unfolding & boundary/volume CoV (lines 355–408) | `ReflectiveFormulation3D.lean`, `UnfoldedOuterNormal.lean`, `ReflectiveBoundaryUnfolding.lean` | `mirrorReflect`, `dirReflect`, `mirrorBouncePoint`, `unfoldedDomain`, `mirror_ray_unfolding`, `integral_mirror_volume_smul`, `ae_domainOuterNormal_unfoldedDomain_eq`, `integral_mirror_bdry_eq` |
| Sec. 4, Prop. 4.1 (`prop3`, `(SEE1)`, `(REE1)`, lines 355–408) | `ReflectiveMoments3D.lean`, `ReflectiveFlux3D.lean`, `HalfBallReflectiveWitness.lean` | `reflIntensity3D`, `reflMeanIntensity3D_eq`, `reflFluxVector3D_eq`, `refl_zero_mirrors_eq`, `halfBall_singleMirror_reflFormulation_witness` |
| Sec. 5, Stratified 1D RTE (`(RTSlab1)`–`(jeq)`, lines 433–453) | `Stratified1D.lean` | `opticalThickness`, `hasDerivAt_opticalThickness`, `opticalThickness_strictMono`, `meanIntensity1D`, `StratifiedBoundaryCond`, `StratifiedRadiativeEquilibrium` |
| Sec. 5.1, Composite phase & moment reduction (`(RTSlab2R)`–`(DefPRS)`, lines 456–509) | `Stratified1D.lean` | `rayleighPhase1D`, `compositePhase1D`, `compositePhase1D_nonneg`, `stratifiedR`, `stratifiedP`, `scatteringIntegral1D_eq_stratifiedRP` |
| Sec. 5.2, Exponential integrals (`(expintegr)`, lines 513–516) | `Stratified1D.lean` | `expIntegral`, `expIntegral_eq_re_expIntegralTail`, `expIntegral_pos`, `expIntegral_strictAntiOn`, `expIntegral_succ_eq`, `expIntegral_zero_eq` |
| Sec. 5.2, Prop. 5.1 (`algo:two`, `(source)`, `(IntForm)`, lines 518–628) | `StratifiedMoments.lean` | `charIntensity1D`, `stratifiedBoundaryTerm`, `stratifiedGreenKernel`, `meanIntensity1D_charIntensity1D_eq`, `flux1D_charIntensity1D_eq`, `secondMoment1D_charIntensity1D_eq` |
| Sec. 5.3, Planck scaling & Stefan–Boltzmann integral (lines 637–659) | `PhaseAndPlanck.lean` | `scaledPlanckFun`, `planckFun_eq_scaledPlanckFun`, `integral_Ioi_rpow_three_div_exp_sub_one`, `integral_Ioi_scaledPlanckFun` |
| Sec. 5.3.2, Parabolic cloud profile (lines 734–737) | `StratifiedSplit.lean` | `cloudScatteringCoeff`, `cloudScatteringCoeff_le`, `cloudScatteringCoeff_midpoint`, `cloudScatteringCoeff_aniso_bounds` |
| Sec. 6, 3D superposition & reflected solar average (`(oneaz)`–`(onea4)`, lines 875–940) | `StratifiedSplit.lean` | `rteCollisionOp3D`, `rte3D_superposition_split`, `rte3D_boundary_superposition`, `solarIntensityNoScatter`, `hasDerivAt_solarIntensityNoScatter`, `meanIntensity3D_comp_coord2`, `flatGroundReflectedSolarMean` |
| Compiled formula discrepancies (7 items) | `ErrataCounterexamples.lean`, `Stratified1D.lean` | `erratum1_source_prefactor_counterexample` through `erratum7_green_kernel_and_refl_sign_counterexample` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2306.05833/PhaseAndPlanck.lean` | 712 |
| `Papers/arxiv-2306.05833/ConvexRayGeometry.lean` | 1,122 |
| `Papers/arxiv-2306.05833/IntegralFormulation3D.lean` | 1,253 |
| `Papers/arxiv-2306.05833/ReflectiveFormulation3D.lean` | 925 |
| `Papers/arxiv-2306.05833/UnfoldedOuterNormal.lean` | 748 |
| `Papers/arxiv-2306.05833/ReflectiveBoundaryUnfolding.lean` | 1,403 |
| `Papers/arxiv-2306.05833/ReflectiveMoments3D.lean` | 994 |
| `Papers/arxiv-2306.05833/ReflectiveFlux3D.lean` | 580 |
| `Papers/arxiv-2306.05833/HalfBallReflectiveWitness.lean` | 470 |
| `Papers/arxiv-2306.05833/Stratified1D.lean` | 634 |
| `Papers/arxiv-2306.05833/StratifiedMoments.lean` | 1,362 |
| `Papers/arxiv-2306.05833/StratifiedSplit.lean` | 408 |
| `Papers/arxiv-2306.05833/ErrataCounterexamples.lean` | 225 |
| `Papers/arxiv-2306.05833.lean` | 145 |
| **Total (`Papers/arxiv-2306.05833*`)** | **10,981** |
