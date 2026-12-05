# Entropy and Energy Conservation for Thermal Atmospheric Dynamics Using Mixed Compatible Finite Elements (`arXiv:2305.12343v1`)

Lean 4 formalization of the continuous and semi-discrete compatible finite element formulations, skew-symmetric bracket identities, and energy and chain-rule-free mathematical entropy conservation theorems in Kieran Ricardo, David Lee, and Kenneth Duru, *"Entropy and energy conservation for thermal atmospheric dynamics using mixed compatible finite elements"* (`arXiv:2305.12343v1`).

## Formalization Notes

The following formula and notation discrepancies in `ThermalAtmos.tex` (`arXiv:2305.12343v1`) were identified during formalization and resolved in the Lean 4 modules.

### 1. Extraneous Inner $\boldsymbol{\mathsf{M}}_2$ Factors in Eq. (33b) (`\label{eq::dSdh}`, Lines 741–746)

- **Source text (`ThermalAtmos.tex`, lines 741–746)**:
  $$\boldsymbol{\mathsf{M}}_2\frac{\delta\mathcal{S}_{c,h}^{tsw}}{\delta h_h} + \boldsymbol{\mathsf{M}}_2\frac{\delta\mathcal{S}_{c,h}^{tsw}}{\delta b_h'}\cdot\frac{\delta b_h'}{\delta h_h} = \frac{1}{2}\boldsymbol{\mathsf{M}}_{2*}(b_h',b_h') - \boldsymbol{\mathsf{M}}_2\boldsymbol{\mathsf{M}}_{2*}^{-1}\Big(h_h, \boldsymbol{\mathsf{M}}_2\boldsymbol{\mathsf{M}}_{2*}\Big(B_h, \boldsymbol{\mathsf{M}}_2\boldsymbol{\mathsf{M}}_{2*}^{-1}\Big(h_h, \boldsymbol{\mathsf{M}}_2\boldsymbol{\mathsf{M}}_{2*}(h_h,b_h')\Big)\Big)\Big) = -\frac{1}{2}\boldsymbol{\mathsf{M}}_{2*}(b_h',b_h').$$
- **Note**: Under the operator signatures in Eq. (22) ($\boldsymbol{\mathsf{M}}_2 : \mathbb{V}_2 \to \mathbb{V}_2'$ and $\boldsymbol{\mathsf{M}}_{2*} : \mathbb{V}_2 \otimes \mathbb{V}_2 \to \mathbb{V}_2'$), applying $\boldsymbol{\mathsf{M}}_2$ to the output of $\boldsymbol{\mathsf{M}}_{2*}(h_h, b_h') \in \mathbb{V}_2'$ (and inside the second argument of $\boldsymbol{\mathsf{M}}_{2*}(B_h, \cdot)$) is a domain/codomain mismatch. Moreover, in finite-element basis coordinates where $\boldsymbol{\mathsf{M}}_2$ is the symmetric positive-definite mass matrix $M_2$ and $\boldsymbol{\mathsf{M}}_{2*}(u, \cdot)$ is the weighted mass matrix $M_{2*}(u)$, the three extraneous inner $M_2$ factors scale the second term by $M_2^3$ and fail whenever $M_2 \neq I$.
- **Counterexample and formalization**:
  - **Counterexample (`Papers.arxiv_2305_12343.eq33b_extra_M2_counterexample` in `Papers/arxiv_2305_12343/DiscreteTSWCoupled.lean`)**: On `coupledComplex2DWitness` with $h_h = 1 > 0$, $b_h' = \sqrt{2}$, $B_h = h_h b_h' = \sqrt{2}$, and basis mass-matrix scaling $M_{2,\mathrm{mat}} w = \langle b_h', b_h' \rangle w = 2w$, the expression with the three extraneous inner $\boldsymbol{\mathsf{M}}_2$ factors evaluates on $b_h'$ to $-15\sqrt{2}$, whereas $-\frac{1}{2}\boldsymbol{\mathsf{M}}_{2*}(b_h', b_h')(b_h') = -\sqrt{2}$.
  - **Repair (`Papers.arxiv_2305_12343.coupledTSW_entropy_dSdh_dSdB_inverse_identity` in `Papers/arxiv_2305_12343/DiscreteTSWCoupled.lean`)**: Removing the three extraneous inner $\boldsymbol{\mathsf{M}}_2$ operators yields
    $$\frac{1}{2}\boldsymbol{\mathsf{M}}_{2*}(b_h',b_h') - \boldsymbol{\mathsf{M}}_2\boldsymbol{\mathsf{M}}_{2*}^{-1}\Big(h_h, \boldsymbol{\mathsf{M}}_{2*}\Big(B_h, \boldsymbol{\mathsf{M}}_{2*}^{-1}\Big(h_h, \boldsymbol{\mathsf{M}}_{2*}(h_h,b_h')\Big)\Big)\Big) = -\frac{1}{2}\boldsymbol{\mathsf{M}}_{2*}(b_h',b_h'),$$
    matching Eq. (33c) (`\label{eq::dSdB}`, line 748) and the continuous variational derivative $-\frac{1}{2}b'^2$.

### 2. Typographical Slips in 3D Compressible Euler Operator Signatures and Diagnostics (Lines 848–867)

- **Eq. (38h) (`ThermalAtmos.tex`, line 848)**: Prints $\boldsymbol{\mathsf{M}}_{2*} : \mathbb{W}_2 \otimes \mathbb{W}_3 \to \mathbb{W}_3'$, whereas line 849 defines $\boldsymbol{\mathsf{M}}_{2*}(\boldsymbol{v}_h, \phi_h) := \langle \phi_h \boldsymbol{v}_h, \cdot \rangle$ for $\boldsymbol{v}_h \in \mathbb{W}_2$ and $\phi_h \in \mathbb{W}_3$, which pairs with vector test functions in $\mathbb{W}_2$ and therefore maps into $\mathbb{W}_2'$. Formalized with codomain `StrongDual ℝ C.W₂` in `CompatibleComplex3D.ceM₂_star` (`Papers/arxiv_2305_12343/DiscreteEulerAndTestCases.lean`).
- **Eq. (39a) (`ThermalAtmos.tex`, line 863)**: Prints $\boldsymbol{\mathsf{M}}_{1*}(\boldsymbol{q}_h, h_h) = -\boldsymbol{\mathsf{R}}_2^{\top}\boldsymbol{u}_h + \langle \boldsymbol{\psi}_h, f_h \boldsymbol{e}_z \rangle$, carrying over the 2D shallow-water depth symbol $h_h$ from Section 2.1 in place of the 3D air density $\rho_h \in \mathbb{W}_3$ (line 830). Formalized with $\rho_h$ in `DiscreteEulerDiagnostics.vorticity_eq` (`Papers/arxiv_2305_12343/DiscreteEulerAndTestCases.lean`).
- **Eq. (39c) (`ThermalAtmos.tex`, line 867)**: Prints $\boldsymbol{\mathsf{M}}_3 \Phi_h = \frac{1}{2}\boldsymbol{\mathsf{K}}_3(\boldsymbol{u}_h, \boldsymbol{u}_h) + \langle \phi_h, g z \boldsymbol{e}_z \rangle$, placing the vertical unit vector $\boldsymbol{e}_z$ inside a scalar $\mathbb{W}_3'$ pairing with $\phi_h \in \mathbb{W}_3$ (contrast the scalar geopotential term $\rho g z$ in Eq. 16, line 424, and the vector pairing $\langle \boldsymbol{\psi}_h, f_h \boldsymbol{e}_z \rangle$ in Eq. 39a, line 864). Formalized with scalar $g z$ in `DiscreteEulerDiagnostics.bernoulli_eq` (`Papers/arxiv_2305_12343/DiscreteEulerAndTestCases.lean`).

## Source & Attribution

- **Title**: *Entropy and energy conservation for thermal atmospheric dynamics using mixed compatible finite elements*
- **Author(s)**: Kieran Ricardo, David Lee, Kenneth Duru
- **Copyright**: Copyright © 2023 Kieran Ricardo, David Lee, Kenneth Duru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.12343 (`arXiv:2305.12343v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Map

All paper declarations live inside `namespace Papers.arxiv_2305_12343` and are re-exported by `Papers/arxiv_2305_12343.lean`:

- **`Papers/arxiv_2305_12343/ContinuousTSW.lean`** (Section 1.1, Eqs. 1–15):
  - Continuous thermal shallow-water (TSW) equations in material, flux, mixed material-flux, and coupled flux forms (`\label{eq::tsw_cont}`–`\label{eq::tsw_coupled}`).
  - Skew-symmetry of the spatial differential operators (`tswCoupledOp_skew`), total energy conservation (`coupledTSW_energy_conservation`), chain-rule-dependent entropy conservation in material and flux forms (`materialEntropyTendency_zero`, `fluxEntropyTendency_zero`), and chain-rule-free entropy conservation in mixed and coupled forms (`mixedTSW_entropy_conservation_chainRuleFree`, `coupledTSW_entropy_conservation`).
- **`Papers/arxiv_2305_12343/ContinuousEuler.lean`** (Section 1.2, Eqs. 16–20; Sections 3.1–3.2, Eqs. 44a–45):
  - Continuous 3D compressible Euler equations with ideal gas Exner pressure `\Pi(\Theta) = c_p (R \Theta / p_0)^{R / c_v}` and variational derivative identity `\partial_{\Theta}((c_v / c_p) \Theta \Pi(\Theta)) = \Pi(\Theta)` (`hasDerivAt_internalEnergyDensity`).
  - Skew-symmetric coupled operator (`eulerCoupledSkew_skew`), total energy conservation (`eulerCoupled_energy_rate_zero`), and chain-rule-free entropy conservation (`eulerCoupled_entropy_rate_zero`).
  - Analytical spherical thermogeostrophic steady-state profile (`thermogeostrophicH_pos`, `thermogeostrophic_balance`, Eqs. 44a–44d) and perturbed shear-flow buoyancy profile (`shearFlowBuoyancy_bounds`, `shearFlowBuoyancy_le_gravity`, Eq. 45).
- **`Papers/arxiv_2305_12343/DiscreteTSWMixed.lean`** (Section 2.1.1, Eqs. 21–30):
  - Two-dimensional conforming discrete de Rham subcomplex `V₀ →^{∇⊥} V₁ →^{∇·} V₂` (`CompatibleComplex2D`), weak-form discrete operators (`M₁`, `M₂`, `D₂`, `R₁`, `C₁`, `M₁*`, `M₂*`, `K₂`, `D₂*`) and their transposes.
  - Semi-discrete mixed TSW formulation, semi-discrete total energy conservation, material/flux discrete entropy variational derivatives, entropy production residuals (Eqs. 29–30) and their vanishing under exact projection (`tswMixedEntropyTendency_zero_of_exact`), global mass and vorticity conservation, and concrete `[Nontrivial]` witnesses (`tswMixedConservationWitness`).
- **`Papers/arxiv_2305_12343/DiscreteTSWCoupled.lean`** (Section 2.1.2, Eqs. 31–36):
  - Semi-discrete coupled TSW formulation.
  - Discrete variational derivatives of `S_{c,h}^{tsw} = (1/2) ⟨h_h b_h', b_h'⟩` (`coupledTSW_entropy_variational_identity`, `coupledTSW_entropy_dSdh_dSdB_inverse_identity`), exact 4-term chain-rule-free RHS cancellation (`coupledTSW_rhs_entropy_pairing_zero`), semi-discrete entropy conservation (`hasDerivAt_discreteCoupledEntropy_zero`), global conservation of density-weighted buoyancy (`hasDerivAt_coupledTSW_totalBuoyancy_zero`), and non-vacuity and formalization notes witnesses (`coupledTSWConservationWitness`, `eq33b_extra_M2_counterexample`).
- **`Papers/arxiv_2305_12343/DiscreteEulerAndTestCases.lean`** (Section 2.2, Eqs. 37–43):
  - Three-dimensional conforming discrete de Rham subcomplex `W₀ →^{∇} W₁ →^{∇×} W₂ →^{∇·} W₃` (`CompatibleComplex3D`), all 11 discrete 3D finite element operators and their transposes (`ceM₁` through `ceD₃_starT`).
  - Diagnostic equations (Eqs. 39a–39d, Eq. 40), semi-discrete coupled 3D compressible Euler system (Eqs. 41a–41c), 9-term semi-discrete energy conservation (`discreteEuler_energy_conservation`, Eq. 42), 4-term chain-rule-free semi-discrete entropy conservation (`discreteEuler_entropy_conservation`, Eq. 43), global mass and potential temperature conservation, and concrete `[Nontrivial]` witnesses (`unitDiscreteEuler_nontrivial_conservation`).

Supporting reusable dual discrete differential operators and weighted `L²` pairings on Hilbert complexes are placed in `PaperLib/NumericalAnalysis/HilbertComplex/RieszMass.lean`.

## Scope & Non-Theorem Boundaries

- Every analytical definition, variational identity, skew-symmetry property, and semi-discrete energy, entropy, mass, buoyancy, and vorticity conservation theorem in Sections 1.1–3.2 of `arXiv:2305.12343v1` is formalized.
- Numerical time-integration experiments and convergence/conservation plots in Sections 3.1–3.3 (explicit Runge–Kutta time-stepping runs on cubed-sphere and extruded meshes) are empirical simulation figures rather than theorem statements and are outside the scope of static theorem formalization.
- Minor formula/type discrepancies identified in `ThermalAtmos.tex` (`arXiv:2305.12343v1`) are documented with counterexamples and repairs in `## Formalization Notes`.
