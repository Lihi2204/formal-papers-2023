# Formalization of `arXiv:2302.04612v1`: Cell Blebbing Sharp-Interface Analysis

## Source & Attribution

- **Title**: *Sharp interface analysis of a diffuse interface model for cell blebbing with linker dynamics*
- **Author(s)**: Philipp Nöldner, Martin Burger, Harald Garcke
- **Copyright**: Copyright © 2023 Philipp Nöldner, Martin Burger, Harald Garcke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.04612 (`arXiv:2302.04612`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Coverage

- **Pinned source version**: `arXiv:2302.04612v1` (submitted 2023-02-09; `main_arxive.tex`).
- **Original language**: English.
- **Coverage**: All compiled definitions, Gâteaux variations, matched asymptotic expansions, force and coupling decompositions, and sharp-interface limit theorems across Sections 2–4 of `main_arxive.tex` are formalized faithfully on canonical `EuclideanSpace ℝ (Fin 3)`, `volume`, `μHE[2]`, signed-distance Weingarten (`EuclideanGeometry`), and phase-field (`PhaseField`) carriers.
  - **Figure 1** (`main_arxive.tex:313–368`, phase-field cell scheme) depicts the concentric membrane/cortex geometry in TikZ (`\cortexRad < \membraneRad`, interior cytosol/exterior phases, and linker attachment); this geometric configuration is instantiated concretely in `concentricSpheres_tubes_disjoint` (`Model.lean`) and `concentricSpheres_isSharpInterfaceSolution` (`SharpSystemWitness.lean`).
  - **Section 5** (`\section{Conclusion}`, `main_arxive.tex:9215–9235`) is prose discussion summarizing the matched asymptotic compatibility proved in `sharpInterfaceLimit_fullSystem`.
  - Minor source-formula discrepancies identified during formalization are logged with counterexamples and sharp repairs in [Formalization Notes](#formalization-notes), and all downstream results are proved under those repaired formulas.

## Module Map

### `Papers/arxiv-2302.04612/` (`namespace Papers.«arxiv-2302.04612»`)

| Module | Sections (`main_arxive.tex`) | Key Contents |
| --- | --- | --- |
| [`Papers/arxiv-2302.04612.lean`](Papers/arxiv_2302_04612/) | Sections 2–4 | Root umbrella re-exporting all 17 formalization modules |
| [`Model.lean`](Papers/arxiv_2302_04612/Model.lean) | Sec. 2.1–2.2 (`L287–1343`) | Diffuse/sharp models, $L^2$-gradients, Gâteaux variations, energy inequality, sphere witnesses |
| [`InnerExpansions.lean`](Papers/arxiv_2302_04612/InnerExpansions.lean) | Sec. 3.1–3.7, 3.9 (`L1353–2931, L4464–4643`) | Outer/inner expansions, parallel curvatures (`lemma_parallel_curvatures`), optimal profile, leading-order velocity/pressure |
| [`WillmoreGradient.lean`](Papers/arxiv_2302_04612/WillmoreGradient.lean) | Sec. 3.6, 3.8 (`L2933–3926`) | Energy cascade, Poincaré–Wirtinger scaling, multi-scale $\mu_\varepsilon$ and Willmore $L^2$-gradient expansions |
| [`WillmoreProfile.lean`](Papers/arxiv_2302_04612/WillmoreProfile.lean) | Sec. 3.8 (`L3928–4463`), Sec. 4.2.3 (`L6953–7064`) | Inner Willmore profile ODEs, $\hat\varphi_1 = 0$, Wang's $\hat\mu_1$, order-$\varepsilon^0$ commutator identity |
| [`CouplingExpansion.lean`](Papers/arxiv_2302_04612/CouplingExpansion.lean) | Sec. 4.1 (`L4665–5209`) | Coupling $L^2$-gradient splits ($A_\varepsilon + B_\varepsilon$, $C_\varepsilon + D_\varepsilon + E_\varepsilon$), normal variation, Lemma 4.1 |
| [`CouplingForces.lean`](Papers/arxiv_2302_04612/CouplingForces.lean) | Sec. 4.1 (`L4877–4953, L5211–5322, L8301–8306`) | Inner gradient-transport expansions for $B_\varepsilon$ and $D_\varepsilon$ |
| [`CortexCouplingForces.lean`](Papers/arxiv_2302_04612/CortexCouplingForces.lean) | Sec. 4.1 (`L4677–4709, L5324–5726`) | Cortex divergence $E_\varepsilon$, active-linker forces $G_\varepsilon, H_\varepsilon$, curved-sphere witnesses |
| [`MomentumLimit.lean`](Papers/arxiv_2302_04612/MomentumLimit.lean) | Sec. 4.2.1–4.2.2 (`L5765–6316`) | Outer Navier–Stokes limit, inner velocity continuity, Cauchy stress-jump LHS limit, RHS tube localization |
| [`SurfaceForceLimits.lean`](Papers/arxiv_2302_04612/SurfaceForceLimits.lean) | Sec. 4.2.3–4.2.4 (`L6317–7703`) | Willmore bending force limit (Lemma 4.2) and Ginzburg–Landau capillary force limit with sphere witnesses |
| [`CouplingIntegralLimits.lean`](Papers/arxiv_2302_04612/CouplingIntegralLimits.lean) | Sec. 4.2.5 (`L7704–8072, L8277–8306`) | Coupling integral limits ($C_\psi, C_\phi$), $(C^0)'$ vs. $(L^2)'$ concentration analysis, surface-integral calculus |
| [`CouplingJumpLimits.lean`](Papers/arxiv_2302_04612/CouplingJumpLimits.lean) | Sec. 4.2.5 (`L7915–8505`) | Sharp-interface variational limits for $\bar A_\varepsilon$–$\bar H_\varepsilon$ and sphere witnesses |
| [`PhaseFieldEvolutionLimit.lean`](Papers/arxiv_2302_04612/PhaseFieldEvolutionLimit.lean) | Sec. 4.3 (`L8636–8749`) | Energy-dissipation mobility elimination and Hamilton–Jacobi normal-velocity limits |
| [`SpeciesLimit.lean`](Papers/arxiv_2302_04612/SpeciesLimit.lean) | Sec. 4.4 (`L8750–9208`) | Cortex linker reaction–diffusion PDE limit (`sharp_species_evolution_limit`) and expanding-sphere witness |
| [`SharpLimit.lean`](Papers/arxiv_2302_04612/SharpLimit.lean) | Sec. 4.2.6 (`L8506–8635`) | Variational jump functionals $\bar I_0$–$\bar M_0$, variational stress-jump limits, level-set fundamental lemma |
| [`PointwiseStressJumps.lean`](Papers/arxiv_2302_04612/PointwiseStressJumps.lean) | Sec. 4.2.6 (`L8593–8635`) | Pointwise normal stress-jump balances on $\Gamma$ and $\Sigma$ |
| [`SharpSystem.lean`](Papers/arxiv_2302_04612/SharpSystem.lean) | Sec. 2.2, Sec. 4 (`L1195–1343, L9209–9214`) | Full sharp-interface free-boundary PDE predicate `IsSharpInterfaceSolution` and `sharpInterfaceLimit_fullSystem` |
| [`SharpSystemWitness.lean`](Papers/arxiv_2302_04612/SharpSystemWitness.lean) | Sec. 2 (Fig. 1), Sec. 3.1 | Curved concentric-spheres joint solution witness `concentricSpheres_isSharpInterfaceSolution` and `erratum_parallel_curvatures_proj_counterexample` |

### Reusable Mathematical Foundations (`PaperLib/Analysis/PDE/PhaseField/`)

| Module | Namespace | Key Contents |
| --- | --- | --- |
| [`OptimalProfile.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/PhaseField/OptimalProfile.lean) | `PhaseField` | Double-well potential $W(r) = \frac{1}{4}(r^2 - 1)^2$, optimal profile $q(z) = \tanh(z/\sqrt{2})$, equipartition, $Z = \frac{2\sqrt{2}}{3}$, linearized Allen–Cahn operator, Wang profile $\psi_W$ |
| [`TubularCalculus.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/PhaseField/TubularCalculus.lean) | `PhaseField` | Extended curvatures $\bar H, \bar K$, interfacial coordinate $\Phi_\varepsilon$, matrix/tangential calculus, parallel-surface transformations |
| [`TubularCoarea.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/PhaseField/TubularCoarea.lean) | `PhaseField` | Exact tubular coarea pullback, Weingarten shift Jacobian change of variables, Hausdorff-finiteness on level sets |
| [`Concentration.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/PhaseField/Concentration.lean) | `PhaseField` | Phase-field interfacial concentration theorems in $(C^0(\overline{T_\delta}))'$ and $(L^2)'$ norm blow-up rate $\varepsilon^{-1/2}$ |

## Formalization Notes

This document logs verified mathematical typos and formula discrepancies found in active compiled lines of `main_arxive.tex` (`arXiv:2302.04612v1`) during Lean 4 formalization. Each entry is a minor, locally repairable discrepancy; every repaired definition and theorem, together with all downstream claims in `Papers.«arxiv-2302.04612»`, is proved in Lean 4 under standard Lean axioms.

1. **Omitted $\gamma, \beta$ prefactors in Section 2.1 $L^2$-gradients (`main_arxive.tex:878–895`)**
   - *Discrepancy*: The displayed equations for $\nabla_\varphi^{L^2}\mathcal{G}_\varepsilon$ and $\nabla_\varphi^{L^2}\mathcal{W}_\varepsilon$ omit the surface-tension coefficient $\gamma$ and bending rigidity $\beta$, although both coefficients appear in the energies (`L424–462`) and in the Lemma 4.2 expansions (`L6325`).
   - *Repair & verification*: `l2GradGL` and `l2GradWillmore` (`Model.lean`) retain $\gamma$ and $\beta$, verified by exact Gâteaux first-variation theorems `glEnergy_first_variation` and `willmoreEnergy_first_variation`.

2. **Omitted kinetic-energy derivative and viscosity $\eta$ in energy inequality (`main_arxive.tex:1111, 1114`)**
   - *Discrepancy*: The displayed energy inequality writes $\frac{d}{dt}\mathcal{F}$ on the left-hand side without $\frac{d}{dt}(\frac{1}{2}\rho\|v\|_{L^2}^2)$ and omits the viscosity factor $\eta$ in front of $\|\nabla v\|_{L^2}^2$ on the right-hand side, in contrast to `totalEnergy` (`L599–607`) and the viscous momentum equation (`L614–632`).
   - *Repair & verification*: `HasEnergyInequality` (`Model.lean`) uses the full `totalEnergy` derivative and includes $\eta$.

3. **Parallel-surface curvature evaluation point (`main_arxive.tex:1491, 1529`)**
   - *Discrepancy*: The displayed formulas in Section 3.1 evaluate the extended curvatures at $\pi_S(x)$ ($z = 0$) in $\iota_{S,\varepsilon}(\pi_S(x))$ instead of at $x = y + \varepsilon z \nabla d(y)$.
   - *Counterexample & repair*: `erratum_parallel_curvatures_proj_counterexample` (`SharpSystemWitness.lean`) exhibits a concrete 3D witness on $S^2(1)$ where $\bar H(x) = -\frac{4}{3} \ne -2 = \bar H(\pi_S(x))$ and $\bar K(x) = \frac{4}{9} \ne 1 = \bar K(\pi_S(x))$. The corrected formulas are proved in `lemma_parallel_curvatures` (`InnerExpansions.lean`).

4. **Auxiliary inner phase-field expansion coefficients and signs (`main_arxive.tex:1882, 1902, 1923, 1958, 1986, 2106`)**
   - *Discrepancies*:
     - `L1882`: omits $\frac{1}{2}$ on $W''(\hat\rho_0)\hat\rho_1^2$ (`erratum_doubleWell_sq_coeff_counterexample`, repaired in `doubleWell_inner_expansion`).
     - `L1902, 1986`: writes $2\hat\rho_0'\hat\rho_1'$ instead of $\hat\rho_0'\hat\rho_1'$ (`erratum_glEnergyDensity_cross_coeff_counterexample`, repaired in `glEnergyDensity_inner_expansion`).
     - `L1923`: writes $+\varepsilon^2\hat\rho_1'/(\hat\rho_0')^2$ instead of minus, contradicting proof `L2007` (`erratum_invGradNorm_sign_counterexample`, repaired in `pfGradNorm_inv_expansion`).
     - `L1958, 2106`: writes $+\hat\rho_1''$ instead of $-\hat\rho_1''$ (`erratum_pfMeanCurv_sign_counterexample`, repaired in `pfMeanCurv_inner_expansion`).
   - *Location*: All four counterexamples and repaired expansions live in `InnerExpansions.lean`.

5. **Laurent square coefficient & Taylor factors in Willmore $L^2$-gradient (`main_arxive.tex:3261, 3451, 3487, 3615, 3637, 3812, 3825`)**
   - *Discrepancies*: `L3261` omits the factor $2$ on $e_{-2}e_0$ in the $\varepsilon^{-2}$ coefficient of $(\sum_{k=-3}^1 \varepsilon^k e_k)^2$ (`erratum_laurent_sq_coeff_negTwo_counterexample`, harmless once $e_{-2} = 0$); `L3451/3487/3615/3637/3812/3825` omit $\frac{1}{2}$ and $\frac{1}{6}$ in the Taylor expansions of $W'$ and $W''$ (`erratum_doubleWellDeriv_taylor_counterexample`, harmless once $\hat\varphi_1 = 0$).
   - *Repair*: `laurent_sq_expansion_eq`, `doubleWellDeriv_scaled_expansion`, and `doubleWellDeriv2_scaled_expansion` in `WillmoreGradient.lean`.

6. **Order-$\varepsilon^{-2}$ Willmore inner ODE sign (`main_arxive.tex:4109, 4165`)**
   - *Discrepancy*: The inner sign flips from `-` (`L4040`) to `+ W''(\hat\varphi_0)\hat\varphi_1`; the true linearized composition is $\mathcal{L}(\mathcal{L}\hat\varphi_1)$.
   - *Counterexample & repair*: `erratum_willmore_order_negTwo_sign_counterexample`, repaired in `willmoreCoeffNegTwo_of_optimal` and `innerPhaseField_one_eq_zero` (`WillmoreProfile.lean`).

7. **Missing gradient and swapped surface/variable in coupling $L^2$-gradients (`main_arxive.tex:4894, 5194–5202`)**
   - *Discrepancies*: `L4894` writes $1/|\psi_0|$ instead of $1/|\nabla\psi_0|$ (`L4790`); `L5194–5202` writes $T_\delta(\Sigma)$ and $x$ instead of $T_\delta(\Gamma)$ and $y$ inside $C_\varepsilon(x)$ (`L4978–4981`).
   - *Repair*: `hasDerivAt_pfUnitNormal_pert`, `couplingGradCortexC`, and `couplingGradCortexC_inner_isBigO` (`CouplingExpansion.lean`).

8. **Swapped optimal profiles in $H_\varepsilon$ expansion (`main_arxive.tex:5703–5720`)**
   - *Discrepancy*: $\hat\phi_0'$ and $\hat\psi_0'$ (and $\phi_0,\psi_0$) are interchanged relative to `L4693–4708` and `L5690–5697`.
   - *Repair*: `momentumForceH_inner_isBigO` (`CortexCouplingForces.lean`) keeps the cortex factor outside and membrane integral inside.

9. **Intermediate $-\mathrm{div}\,\mathbb{T}$ sign, $\eta$, and post-integration domain typos (`main_arxive.tex:5817–5833, 5890–5904, 5960–5982, 6163–6177`)**
   - *Discrepancy*: Intermediate displays flip the sign on transposed Jacobian terms and omit viscosity $\eta$ before restoring both at `L6186–6192`; `L5960` writes $\Gamma_{\varepsilon z}\cup\Sigma_{\varepsilon z}$ after $z$-integration.
   - *Repair*: `innerStressLHS_coarea_eq` and `tendsto_inner_stress_lhs_tube` (`MomentumLimit.lean`).

10. **Extra $\gamma$ in intermediate Ginzburg–Landau chemical potential (`main_arxive.tex:7673`)**
    - *Discrepancy*: Writes $\mu_\varepsilon(\vartheta) = \gamma\hat\vartheta_0'\bar H + O(\varepsilon)$ with an extra $\gamma$ already factored into $\nabla_\vartheta^{L^2}\mathcal{G}_\varepsilon = \gamma\mu_\varepsilon$ (`L7654`); only one factor of $\gamma$ appears at `L7686–7698`.
    - *Repair*: `tendsto_gl_force_tube` (`SurfaceForceLimits.lean`).

11. **Banach–Steinhaus in $L^2(\Omega)$ vs. $(C^0(\overline{T_\delta}))'$ concentration (`main_arxive.tex:7884–7914`)**
    - *Discrepancy*: The Banach–Steinhaus concentration argument in Section 4.2.5 applies Banach–Steinhaus in $(L^2(\Omega))'$ to the concentration functionals $F_\varepsilon[f] = \varepsilon^{-1}\int_{T_\delta} (q'(\frac{d}{\varepsilon}))^2 f\,dx$. In fact $\|F_\varepsilon\|_{(L^2(\Omega))'} \gtrsim \varepsilon^{-1/2} \to \infty$ as $\varepsilon \searrow 0$.
    - *Counterexample & repair*: `erratum_coupling_banachSteinhaus_l2_unbounded` (`CouplingIntegralLimits.lean`) and `PhaseField.concentration_l2_dual_unbounded` (`PaperLib/Analysis/PDE/PhaseField/Concentration.lean`); true uniform boundedness and continuity hold in $(C^0(\overline{T_\delta}))'$ (`PhaseField.tendsto_concentration_integral_uniform`, `tendsto_couplingIntCortex_joint`).

12. **Optimal-profile equipartition normalization & downstream prefactors (`main_arxive.tex:7835, 7861, 7955–8635, 8816, 9148–9180`)**
    - *Discrepancy*: At `L7835` (and `L8816`), the text writes $W(q) = (q')^2$ instead of the Modica–Mortola equipartition identity $W(q) = \frac{1}{2}(q')^2$, producing $\frac{1}{2}(q')^2 + W(q) = \frac{3}{2}(q')^2$ instead of $(q')^2$. This propagates to spurious prefactors $\frac{3}{2}Z$ (`L7861`), $\frac{3}{2}Z^2$ and $\frac{9}{4}Z^2$ in the seven coupling pairings and $\bar I_0$–$\bar M_0$ (`L7955–8635`), and $\frac{3}{2}$ on time/diffusive/reaction terms versus $1$ on the normal-velocity curvature term (`L9148–9180`, inducing a spurious $\frac{2}{3}$ factor).
    - *Counterexamples & repair*: `erratum_doubleWell_optimalProfile_ne_deriv_sq` (`SpeciesLimit.lean`) and `erratum_coupling_jump_prefactor_counterexample` (`SharpLimit.lean`). Using exact equipartition `PhaseField.ginzburgLandauProfile_eq_deriv_sq`, all sharp coupling jump functionals carry the uniform prefactor $Z^2$ (`CouplingIntegralLimits.lean`, `CouplingJumpLimits.lean`, `SharpLimit.lean`, `PointwiseStressJumps.lean`, `SharpSystem.lean`, verified by `concentricSpheres_isSharpInterfaceSolution`), and the species curvature dilution factor in `IsSharpSpeciesEvolution` equals $1$ (`sharp_species_evolution_limit`).

13. **Order-$O(1)$ mobility gradient square cross-term (`main_arxive.tex:8702`)**
    - *Discrepancy*: Writes $\hat f_0^2 + \hat f_{-1}\hat f_1$ omitting the factor $2$ on $\langle \hat f_{-1}, \hat f_1\rangle$ (harmless once $\hat f_{-1} = 0$).
    - *Counterexample & repair*: `erratum_mobility_grad_sq_coeff_zero_counterexample` and `laurent_vec_norm_sq_eq` (`PhaseFieldEvolutionLimit.lean`).
