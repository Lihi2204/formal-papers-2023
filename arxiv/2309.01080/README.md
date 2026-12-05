# Quantum Geometric Formulation of Brans-Dicke Theory for Bianchi I Spacetime (`arXiv:2309.01080v1`)

Formalization in Lean 4 of Sharma, Vicente, Graef, Ramos, and Wang, *"Quantum geometric formulation of Brans-Dicke theory for Bianchi I spacetime"*, `arXiv:2309.01080v1` (Phys. Rev. D 111, 043501, 2025).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of Sharma, Vicente, Graef, Ramos, and Wang, *"Quantum geometric formulation of Brans-Dicke theory for Bianchi I spacetime"*, `arXiv:2309.01080v1` (`BDT_v4.tex`), together with compiling Lean counterexamples and amended statements.

1. **Inverted differential time-gauge relation (`Eq. 3.18`, , `BDT_v4.tex:587–589`)**
   * **Source statement**: Displays $d\tau \equiv N\,dt = \sqrt{p_1 p_2 p_3}\,dt$ alongside the convention that a dot denotes $\partial/\partial t$ and a prime denotes $\partial/\partial \tau$ (`BDT_v4.tex:585`).
   * **Note**: Throughout Sections 3.2–4, prime derivatives (`Eqs. 3.19–3.22`, `4.6–4.9`) are Poisson brackets with the smeared constraint $N C_{\mathcal{H}}$ using lapse $N = \sqrt{p_1 p_2 p_3}$, whereas cosmic-time derivatives (`Eqs. 4.11`, `4.19`, `4.23`) satisfy $\dot{f} = f' / \sqrt{p_1 p_2 p_3}$, corresponding to $dt = N\,d\tau = \sqrt{p_1 p_2 p_3}\,d\tau$. Simultaneous validity of $d\tau/dt = N$ and $dt/d\tau = N$ is impossible whenever $N > 0$ and $N \neq 1$.
   * **Compiling counterexample**: `Papers.arxiv_2309_01080.cosmic_harmonic_time_gauge_inconsistent_of_prod_ne_one` (and `cosmic_harmonic_time_gauge_inconsistent_of_ne_one`) in [`ClassicalDynamics.lean`](Papers/arxiv_2309_01080/ClassicalDynamics.lean).
   * **Formalization repair**: [`ClassicalDynamics.lean`](Papers/arxiv_2309_01080/ClassicalDynamics.lean) proves the consistent chain rules `hasDerivWithinAt_comp_cosmicTime`, `hasDerivWithinAt_comp_harmonicTime`, and `hasDerivWithinAt_coordPhi_cosmicTime` under $dt = \sqrt{p_1 p_2 p_3}\,d\tau$.

2. **Average scale factor vs. average Hubble parameter (`Eq. 4.10`, , `BDT_v4.tex:823–826`)**
   * **Source statement**: Defines $H \equiv (H_1 + H_2 + H_3)/3$ and $a \equiv \sqrt{a_1 a_2 a_3}$ with $H_I = \dot{a}_I / a_I$.
   * **Note**: Differentiating $a_{\mathrm{lit}} = \sqrt{a_1 a_2 a_3}$ gives $\dot{a}_{\mathrm{lit}}/a_{\mathrm{lit}} = \tfrac{1}{2}(H_1 + H_2 + H_3) = \tfrac{3}{2} H$ (`hasDerivAt_paperAvgScaleFactor`), which differs from $H$ unless $H = 0$. Consistency with $H = \dot{a}/a$ requires the geometric mean $a = (a_1 a_2 a_3)^{1/3}$.
   * **Compiling counterexample**: `Papers.arxiv_2309_01080.paperAvgScaleFactor_hubble_counterexample` in [`MuAScheme.lean`](Papers/arxiv_2309_01080/MuAScheme.lean), evaluated on $a_1(s) = s + 1$, $a_2(s) = a_3(s) = 1$ at $s = 0$ ($\dot{a}_{\mathrm{lit}}/a_{\mathrm{lit}} = 1/2 \neq 1/3 = H$).
   * **Formalization repair**: `geomAvgScaleFactor` and `hasDerivAt_geomAvgScaleFactor` in [`MuAScheme.lean`](Papers/arxiv_2309_01080/MuAScheme.lean) prove $\dot{a}/a = (H_1 + H_2 + H_3)/3$ for $a = (a_1 a_2 a_3)^{1/3}$.

3. **Extra lapse factor in the `\bar{\mu}_A` average Hubble parameter (`Eq. 4.11`, , `BDT_v4.tex:832–849`)**
   * **Source statement**: Expresses $H$ with $-\frac{\dot{\phi}}{6\phi \sqrt{p_1 p_2 p_3}} \sum_{I=1}^3 \cos(\bar{\mu}_I \tilde{c}_I)$ as its last term.
   * **Note**: Because $\phi' = \{\phi, C_{\mathrm{eff}}\} = \sqrt{p_1 p_2 p_3}\,\dot{\phi}$, substituting $\phi' / \sqrt{p_1 p_2 p_3}$ for the $\gamma \pi_\phi \phi + \sum \mathcal{G}_I$ piece in $p_I'/p_I$ cancels the factor $1/\sqrt{p_1 p_2 p_3}$ in the $\dot{\phi}$ term, leaving $-\frac{\dot{\phi}}{6\phi} \sum_{I=1}^3 \cos(\bar{\mu}_I \tilde{c}_I)$.
   * **Compiling counterexamples**: `Papers.arxiv_2309_01080.paperAvgHubbleEq411_ne_avgHubbleA` (general inequality whenever $\phi \neq 0$, $\dot{\phi} \neq 0$, $p_1 p_2 p_3 \neq 1$, and $\sum \cos(\bar{\mu}_I \tilde{c}_I) \neq 0$) and the concrete on-shell phase-space witness `paperAvgHubbleEq411_counterexample` ($\omega = 5/2, \gamma = 1, \Delta = 1, \phi = 1, p_I = 4, P_\Phi = 8, C_{\mathrm{eff}} = 0$, giving $31/96 \neq 1/4$) in [`MuAScheme.lean`](Papers/arxiv_2309_01080/MuAScheme.lean).
   * **Formalization repair**: `avgHubbleA`, `avgHubbleA_eq_of_hamiltonEOM`, and `avgHubbleA_eq_of_scaleFactors` in [`MuAScheme.lean`](Papers/arxiv_2309_01080/MuAScheme.lean).

4. **Missing quadrant signs in the `\bar{\mu}_B` modified Friedmann equation (`Eq. 4.25`, , `BDT_v4.tex:1026–1043`)**
   * **Source statement**: Substitutes $\sqrt{\rho_{\mathrm{eff}}^{(I)} / (3\rho_c)}$ for $\sin(\bar{\mu}_I \tilde{c}_I)$ and $\sqrt{1 - \rho_{\mathrm{eff}}^{(I)}/\rho_c}$ for $\cos(\bar{\mu}_I \tilde{c}_I)$ inside the squared trigonometric sum of `Eq. (4.23)`.
   * **Note**: This identification holds only when $\gamma > 0$ and every angle $\theta_I = \bar{\mu}_I \tilde{c}_I$ lies in the first quadrant ($0 \le \sin \theta_I$ and $0 \le \cos \theta_I$). Outside that quadrant—in particular for the paper's Section V initial data with $\tilde{c}_0 = -0.13 < 0$, $\tilde{c}_1 = -0.12 < 0$—the relative signs of the cross terms differ and the unsigned square-root expression strictly disagrees with `Eq. (4.23)`.
   * **Compiling counterexamples**: `Papers.arxiv_2309_01080.modifiedFriedmannB_unsigned_ne_of_mixed_signs` and the on-shell Section V witness `modifiedFriedmannB_unsigned_counterexample` ($c_0 = -0.13, c_1 = -0.12, p = (1000, 2000, 3000), \phi = 1, \dot{\phi} = 0, P_\Phi = 0, C_{\mathrm{eff}}^B = 0$) in [`MuBScheme.lean`](Papers/arxiv_2309_01080/MuBScheme.lean).
   * **Formalization repairs**: `modifiedFriedmannB_firstQuadrant_eq` (with explicit first-quadrant and $\gamma > 0$ hypotheses) and the all-quadrant signed identity `modifiedFriedmannB_signed_eq` in [`MuBScheme.lean`](Papers/arxiv_2309_01080/MuBScheme.lean).

5. **Exact `\dot{\phi} \mapsto -\dot{\phi}` invariance claim for Section V trajectories (`BDT_v4.tex:1123–1127, 1138`)**
   * **Source statement**: Claims that the directional scale factors $a_I$ and average Hubble parameter $H$ for $(\phi, \dot{\phi}) = (1.0, \pm 5.5\times 10^{-5})$ "remain the same" / "do not depend on the signs of $\dot{\phi}(t_i)$", citing the $\dot{\phi}^2$ dependence of $\rho_{\mathrm{eff}}$ in `Eqs. (4.14)–(4.15)`.
   * **Note**: While $\rho_{\mathrm{eff}}$ (`effectiveEnergyDensityA`, `effectiveEnergyDensityB`) and the initial on-shell constraint value for $\mathcal{G}_3$ are strictly invariant under $\dot{\phi} \mapsto -\dot{\phi}$ (`phiDot_neg_invariance`), both the area rate $p_I'$ (`Eq. 4.7`) and the average Hubble parameter $H$ (`Eqs. 4.11, 4.23`) depend linearly on $\dot{\phi}$ (`avgHubble_phiDot_neg_diff`). Consequently, exact equality fails whenever $\dot{\phi} \neq 0$ and $\sum \cos\theta_I \neq 0$ (the numerical curves overlap visually only because $|\dot{\phi}| = 5.5\times 10^{-5}$ is small).
   * **Compiling counterexample**: `Papers.arxiv_2309_01080.sectionV_phiDot_asymmetry_muA` in [`SingularityResolution.lean`](Papers/arxiv_2309_01080/SingularityResolution.lean), exhibiting matching on-shell Section V `(c)` and `(d)` points with identical $(\tilde{c}_I, p_I, \phi, P_\Phi)$ and $\rho_{\mathrm{eff}}$ yet `avgHubbleA(z₋) ≠ avgHubbleA(z₊)` and `p₀'(z₋) ≠ p₀'(z₊)`.
   * **Formalization characterization**: `phiDot_neg_invariance` and `avgHubble_phiDot_neg_diff` in [`SingularityResolution.lean`](Papers/arxiv_2309_01080/SingularityResolution.lean).

## Source & Attribution

- **Title**: *Quantum geometric formulation of Brans-Dicke theory for Bianchi I spacetime*
- **Author(s)**: Manabendra Sharma, Gustavo S. Vicente, Leila L. Graef, Rudnei O. Ramos, Anzhong Wang
- **Copyright**: Copyright © 2023 Manabendra Sharma, Gustavo S. Vicente, Leila L. Graef, Rudnei O. Ramos, Anzhong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.01080 (`arXiv:2309.01080v1`); DOI: https://doi.org/10.1103/PhysRevD.111.043501; arXiv gr-qc (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, and theorems are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms or external theorem postulates. All declarations live strictly inside `namespace Papers.arxiv_2309_01080`.

* **Covariant & Canonical Preliminaries (Section 2)**: The 4D Brans-Dicke action density and its 3+1 ADM/Ashtekar-Barbero reductions are formalized in reduced Planck units ($M_{\mathrm{Pl}} = 1$, $\kappa^2 = 1$). Conjugate momenta (`admMetricMomentum`, `admScalarMomentum`) and primary constraints (`p_N = 0`, `p_a = 0`) are proved via finite-dimensional directional derivatives (`hasDerivAt_admBDTLagrangian_*`), and the ADM-to-Ashtekar scalar constraint equivalence (`ashtekarBDTScalarConstraint_eq_adm`) assumes the Gauss-Codazzi curvature hypothesis `hF`, jointly instantiated on a concrete anisotropic nonzero-curvature metric (`q = diag(1, 4, 9)`, `spatialR = -1/6`) in `exists_anisotropic_ashtekar_adm_witness`.
* **Symmetry Reduction & Classical Dynamics (Section 3)**: Constructed on canonical `TauCeti.Manifold.ContMDiffNondegenerateMetric`, `IsLorentzianMetric 3`, `IsKillingField`, `LieAlgebra.bianchiType`, and `TauCeti.SymplecticForm` (`strongDualCotangentSymplecticForm`, `.rescale`, `.prod`). Formalizes vanishing of the Gauss and diffeomorphism constraints, fiducial-cell integration (`[0, l₀]³`), classical Hamilton EOMs, conservation of `C_{\mathcal{H}}` and `\tilde{c}_I p_I`, cosmic/harmonic time-gauge correspondence, and the vacuum GR limit `\omega \to \infty`.
* **Effective Quantum Dynamics in `\bar{\mu}_A` and `\bar{\mu}_B` (Section 4)**: Formalizes classical limits (`\Delta \to 0^+`, `p \to +\infty`), Fréchet differentiability and all five quantum Hamilton ODEs (including massless scalar matter `(\Phi, P_\Phi)`), conservation of `P_\Phi`, `C_{\mathrm{eff}}`, and `\mathcal{G}_I`, singularity-avoidance bounds `(|{\mathcal{G}_I}| \sqrt{\Delta})^{2/3} \le p_I`, energy-density ceiling `\rho_{\mathrm{eff}} \le \rho_c`, minimal spatial volume bound, isotropic Brans-Dicke / LQC Friedmann limits, local Cauchy-Lipschitz integral curves on regular loci (`exists_integralCurve_singularityAvoidanceA`, `exists_integralCurve_singularityAvoidanceB`), and volume turning-point / bounce characterizations.
* **Section V Initial Data & Numerical Plots (Section 5)**: The numerical ODE trajectories integrated to $M_{\mathrm{Pl}} t \approx 300$ in Figs. 1–4 of the paper are empirical numerical plots rather than closed-form theorems; here we formally construct the exact on-shell initial phase-space data `(a)–(d)` (`sectionV_initial_conditions_muA`, `sectionV_initial_conditions_muB`), prove local ODE singularity avoidance from any such datum, and quantify `\dot{\phi} \mapsto -\dot{\phi}` invariance versus linear-in-`\dot{\phi}` asymmetry (`phiDot_neg_invariance`, `avgHubble_phiDot_neg_diff`, `sectionV_phiDot_asymmetry_muA`).
* **Notation & Discrepancies**: In `Eq. (4.6)` and Section 5, the source prints `c_I` with the tilde omitted for the fiducial-cell rescaled connection `\tilde{c}_I`; substantive statement discrepancies discovered during formalization are documented with compiling counterexamples and repairs in `## Formalization Notes`.

## Module Map

* [`Papers/arxiv_2309_01080.lean`](Papers/arxiv_2309_01080/) — Root entry module re-exporting all six submodules.
* [`HamiltonianBDT.lean`](Papers/arxiv_2309_01080/HamiltonianBDT.lean) — ADM and Ashtekar-Barbero Hamiltonian formulation of Brans-Dicke theory (`Sec. 2`).
* [`BianchiISpacetime.lean`](Papers/arxiv_2309_01080/BianchiISpacetime.lean) — 4D Bianchi I Lorentzian metric, Killing symmetries, abelian classification, Ashtekar symmetry reduction, and canonical symplectic form (`Sec. 3.1`).
* [`ClassicalDynamics.lean`](Papers/arxiv_2309_01080/ClassicalDynamics.lean) — Classical Bianchi I Brans-Dicke Hamilton equations, conservation laws, time-gauge correspondence, and vacuum GR limit (`Sec. 3.2`).
* [`MuAScheme.lean`](Papers/arxiv_2309_01080/MuAScheme.lean) — Loop quantum effective dynamics in the `\bar{\mu}_A` scheme (`Sec. 4.1`).
* [`MuBScheme.lean`](Papers/arxiv_2309_01080/MuBScheme.lean) — Loop quantum effective dynamics in the `\bar{\mu}_B` scheme (`Sec. 4.2`).
* [`SingularityResolution.lean`](Papers/arxiv_2309_01080/SingularityResolution.lean) — Anisotropic Ashtekar-ADM non-vacuity witness, local ODE singularity avoidance, bounce turning-point theorems, Section V on-shell initial data `(a)–(d)`, and `\dot{\phi} \mapsto -\dot{\phi}` asymmetry (`Secs. 2, 4, 5`).
