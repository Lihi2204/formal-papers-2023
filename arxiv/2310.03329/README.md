# Nonextensive Effect on the Lump Soliton Structures in Dusty Plasma (`arXiv:2310.03329v1`)

Lean 4 formalization of the mathematical derivations, reductive perturbation analysis, and exact
Hirota bilinear lump soliton solutions for collisionless magnetized dusty plasmas with Tsallis
`q`-nonextensive electrons.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
(`ruhul-amin-3-10-23.tex`, `arXiv:2310.03329v1`) of Prasanta
Chatterjee, Uday Narayan Ghosh, Snehalata Nasipuri, and M. Ruhul Amin, *"Nonextensive Effect on
the Lump Soliton Structures in Dusty Plasma"*, together with their exact corrections and
compiling Lean 4 counterexamples in `Papers/arxiv-2310.03329/ErrataCounterexamples.lean`.

### 1. Missing Equilibrium Electron Density `n_{e0}` in `\beta` (Section 3, Line 117)

- **Compiled statement (`arXiv:2310.03329v1`, Section 3, line 117)**:
  `Where \beta = \frac{4\pi e^2}{T_e} r_g^2`.
- **Note**: Under the dimensional scaling `t = \Omega T`,
  `\nabla = (c_s / \Omega) \nabla' = r_g \nabla'`, `\phi = e \psi / T_e` (line 94) and the
  dimensional Poisson equation `(\nabla')^2 \psi = -4\pi(-e n_e + e n_i - e z_d n_d)`
  (Eq. (2.3), line 90) with `n_e = n_{e0}(1 + a_1 \phi + \dots)`, `n_i = n_{i0} n`,
  `n_d = n_{d0}`, `\delta_1 = n_{i0} / n_{e0}`, and `\delta_2 = z_d n_{d0} / n_{e0}`,
  obtaining the dimensionless Poisson equation Eq. (3.3) (line 115) requires
  $$\beta = \frac{4\pi n_{e0} e^2}{T_e} r_g^2 = \left(\frac{r_g}{\lambda_e}\right)^2.$$
  Omitting `n_{e0}` leaves `\beta` with dimensions of length rather than dimensionless and
  causes the printed formula to disagree with `(r_g / \lambda_e)^2` whenever `n_{e0} \neq 1`.
- **Formal counterexample & repair**: `erratum1_printedBeta_ne_trueBeta` and
  `erratum1_concrete_counterexample` (`n_{e0} = 2`) in `ErrataCounterexamples.lean`; sharp
  definition in `PlasmaConstants.beta` (`GoverningModel.lean`).

### 2. Extra `+ 1` on `k_z^2` in the Linear Dispersion Relation (Section 4, Eq. (4.7), Line 149)

- **Compiled statement (`arXiv:2310.03329v1`, Section 4, Eq. (4.7), line 149)**:
  $$\omega = k_z \left[ \frac{a_1}{\delta_1} + \left(1 + \frac{1}{\beta \delta_1}\right) k_x^2 + \left(1 + \frac{1}{\beta \delta_1}\right) k_z^2 \right]^{-1/2}.$$
- **Note**: Expanding the $5 \times 5$ linearized determinant in Eq. (4.6) (lines 138–145)
  yields
  $$\omega^2 (1 - \omega^2)(k_x^2 + k_z^2 + a_1 \beta) + \beta \delta_1 \omega^2 k_x^2 - \beta \delta_1 k_z^2 (1 - \omega^2) = 0.$$
  In the low-frequency regime `\omega^2 \ll 1` (`1 - \omega^2 \approx 1`), dividing by
  `\beta \delta_1` gives
  $$\omega^2 \left[ \frac{a_1}{\delta_1} + \left(1 + \frac{1}{\beta \delta_1}\right) k_x^2 + \frac{1}{\beta \delta_1} k_z^2 \right] = k_z^2.$$
  Eq. (4.7) carries an extra `+ 1` in the `k_z^2` coefficient, differing from
  the exact low-frequency bracket by `k_z^2 > 0` for every mode with `k_z \neq 0` (while
  preserving the `k \to 0` phase velocity `V^2 = \delta_1 / a_1`).
- **Formal counterexample & repair**: `erratum2_printedDispersion_ne_trueDispersion` in
  `ErrataCounterexamples.lean`; exact determinant identity and low-frequency limit in
  `DispersionAndRPT.lean`.

### 3. Transverse Term Sign in the Unscaled KP Equation (Section 4.1, Eq. (4.21), Line 197)

- **Compiled statement (`arXiv:2310.03329v1`, Section 4.1, Eq. (4.21), line 197)**:
  $$\frac{\partial}{\partial \xi}\left[\frac{\partial \phi_1}{\partial \tau}+A \phi_1 \frac{\partial \phi_1}{\partial \xi}+B \frac{\partial^3 \phi_1}{\partial \xi^3}\right] -C \frac{\partial^2 \phi_1}{\partial \chi^2}=0 \quad \text{with } C = \frac{V}{2} > 0.$$
- **Note**: Substituting the RPT series Eqs. (4.11)–(4.15) (lines 165–177) into the stretched
  system Eqs. (4.16)–(4.20) (lines 181–193) yields at `O(\epsilon^4)` of the `x`-momentum
  equation Eq. (4.17) (line 184)
  $$-V \frac{\partial v_{x1}}{\partial \xi} = -\frac{\partial \phi_1}{\partial \chi} \implies \frac{\partial v_{x1}}{\partial \xi} = +\frac{1}{V} \frac{\partial \phi_1}{\partial \chi}.$$
  Eliminating `(n_1, v_{z1}, n_2, v_{z2}, \phi_2, v_{x1})` across `O(\epsilon^2)`–`O(\epsilon^5)`
  therefore produces `+ C \partial_\chi^2 \phi_1 = 0` (`KP-II`) rather than `- C \partial_\chi^2 \phi_1 = 0`
  (`KP-I`). (In addition, under the stretching `\chi = \epsilon^2 x` in Eq. (4.8) and
  `\phi = O(\epsilon^2)` in Eq. (4.15), the transverse electric-field term
  `-\epsilon^2 \partial_\chi \phi` in Eq. (4.17) (line 184) is `O(\epsilon^4)`, so the Lorentz
  coupling forces `v_{y1} = 0` at `O(\epsilon^3)` of Eq. (4.17) and `v_{x1} = 0` at
  `O(\epsilon^3)` of Eq. (4.18) (line 187); even starting `v_y` at `O(\epsilon^2)` still
  forces `v_{y0} = v_{y1} = 0` at `O(\epsilon^2)`–`O(\epsilon^3)` of Eq. (4.17) and hence
  `v_{x1} = 0` in Eq. (4.18). An `O(1)` axial magnetic field requires Zakharov–Kuznetsov
  scaling `\chi = \epsilon x`, whereas KP scaling `\chi = \epsilon^2 x` requires weak or
  absent magnetization.)
- **Formal counterexample & repair**: `erratum5_kp_transverse_sign` in
  `ErrataCounterexamples.lean`; exact order-by-order expansion `stretched_rpt_order_expansion`
  and elimination `rpt_kp_derivation` in `DispersionAndRPT.lean`.

### 4. Sign Discrepancy `C = -V / 2` in the Lump Coefficient List (Section 5, Line 313)

- **Compiled statement (`arXiv:2310.03329v1`, Section 5, line 313)**:
  `C = \frac{-V}{2}`.
- **Note**: Eq. (4.21) (line 197) writes `- C \partial_\chi^2 \phi_1`
  with `C = V / 2 > 0` (line 199, where `V = \sqrt{\delta_1 / a_1} > 0`), so that the real
  coordinate rescaling `\chi = (1/\sqrt{\sigma}) \bar{\chi} B^{1/6} C^{1/2}` (Eq. (4.22),
  line 212) with `\sigma = 1` (KP-I, line 222) uses `C^{1/2} = \sqrt{V/2} \in \mathbb{R}`.
  Setting `C = -V / 2 < 0` on line 313 makes `C` strictly negative for all physical parameters
  (`q > -1`, `\delta_1 > 0`), rendering `C^{1/2}` non-real in Eqs. (5.12)–(5.27).
- **Formal counterexample & repair**: `erratum3_line313_negC_nonreal_sqrt` in
  `ErrataCounterexamples.lean`; positive `kpCoeffC = kpPhaseVelocity / 2` used throughout
  `DispersionAndRPT.lean` and `LumpSolitons.lean`.

### 5. Typographical Subscript Error `_2 d_5` in `d_9` (Section 5, Eq. (5.5), Line 255)

- **Compiled statement (`arXiv:2310.03329v1`, Section 5, Eq. (5.5), line 255)**:
  `d_9 = \frac{3(d_1^2 + d_5^2)^3}{(d_1 d_6 -_2 d_5)^2}`.
- **Note**: The letter `d` before `_2` is omitted in the denominator; the
  intended expression is the squared $2 \times 2$ determinant
  `\Delta^2 = (d_1 d_6 - d_2 d_5)^2` stated immediately below in Eq. (5.6) (line 261) and
  Eq. (5.7) (line 270).
- **Formal repair**: `KadomtsevPetviashvili.LumpParams.d₉` in `PaperLib/Analysis/PDE/KadomtsevPetviashvili.lean`.

### 6. Monotonicity of Set 2 Lump Peak Amplitude with `q` (Section 6, Line 424)

- **Compiled statement (`arXiv:2310.03329v1`, Section 6, line 424)**:
  *"From Figure (4), it has been observed that, the amplitude of lump solitons are gradually
  increasing for increasing values of nonextensive parameter $q$."* (for Set 2:
  `d_1 = 1, d_2 = 2, d_4 = 0, d_5 = 1, d_6 = -1, d_8 = 0`, `\beta = 0.2`, `\delta_1 = 1.005`,
  `q \in \{1.05, 1.45, 1.85\}` at `\tau = 0`).
- **Note**: Evaluating Eq. (5.23) (line 352) at the lump center
  `(\xi, \chi, \tau) = (0, 0, 0)` yields
  $$\phi(0, 0, 0) = 48 \cdot \frac{6 B^{1/3}}{A} \cdot \frac{16}{16^2} = \frac{18 B^{1/3}}{A} = \frac{36 (2 \delta_1)^{2/3}}{\beta^{1/3} \left[(3 + \delta_1) q + 3(1 - \delta_1)\right]}.$$
  For `\beta = 0.2 > 0` and `\delta_1 = 1.005 > 0`, the denominator
  `(3 + \delta_1) q + 3(1 - \delta_1) = 4.005 q - 0.015` is strictly positive and strictly
  increasing for all `q > 3(\delta_1 - 1) / (3 + \delta_1) = 0.015 / 4.005`, while the numerator
  is positive and independent of `q`. Consequently, the Set 2 lump peak amplitude strictly
  **decreases** as `q` increases (`\phi(q = 1.85) < \phi(q = 1.45) < \phi(q = 1.05)`), exhibiting
  the same decreasing dependence on `q` as Parameter Sets 1 and 3 rather than increasing.
- **Formal counterexample & repair**: `set2_origin_value_eq_exactPeak` and
  `erratum4_set2_amplitude_strictly_decreasing` in `ErrataCounterexamples.lean`.

## Source & Attribution

- **Title**: *Nonextensive Effect on the Lump Soliton Structures in Dusty Plasma*
- **Author(s)**: Prasanta Chatterjee, Uday Narayan Ghosh, Snehalata Nasipuri, M. Ruhul Amin
- **Copyright**: Copyright © 2023 Prasanta Chatterjee, Uday Narayan Ghosh, Snehalata Nasipuri, M. Ruhul Amin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.03329 (`arXiv:2310.03329v1`); arXiv physics.plasm-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, derivations, identities, and counterexamples in this formalization are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 6 of the
source preprint also presents numerical surface and contour plots (Figures 1–10) for selected
parameter values; the analytical peak-amplitude behavior and strict monotonicity in `q` underlying
those plots are proved symbolically in `LumpSolitons.lean` and `ErrataCounterexamples.lean`.

## Module Map

- **Shared PDE Theory (`PaperLib`)**:
  - [`PaperLib/Analysis/PDE/KadomtsevPetviashvili.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/KadomtsevPetviashvili.lean):
    standard Kadomtsev–Petviashvili (KP-I / KP-II) differential operator, Hirota self-bilinear form,
    Cole–Hopf logarithmic transformation `ϕ = 2 ∂_ξ² (ln f)`, and the general 6-parameter rational
    lump soliton family (`LumpParams`, `kpResidual_lumpSolution`, `lumpSolution_center`,
    `tendsto_lumpSolution_zero`).
- **Paper Modules (`Papers.«arxiv-2310.03329»`)**:
  - [`Papers/arxiv-2310.03329.lean`](Papers/arxiv_2310_03329/): root export module re-exporting all
    formalized paper modules.
  - [`Papers/arxiv-2310.03329/GoverningModel.lean`](Papers/arxiv_2310_03329/GoverningModel.lean): dimensional magnetized
    dusty-plasma hydrodynamic equations (Eqs. (2.1)–(2.3)), dimensionless rescaling to the
    normalized system (Eqs. (3.1)–(3.3)), and third-order Taylor expansion of the Tsallis
    `q`-nonextensive electron density (Eqs. (2.4)–(2.5)).
  - [`Papers/arxiv-2310.03329/DispersionAndRPT.lean`](Papers/arxiv_2310_03329/DispersionAndRPT.lean): reduced `2D` (`x-z`)
    system (Eqs. (4.1)–(4.5)), exact `5 × 5` linearized dispersion determinant (Eq. (4.6)) and
    low-frequency dispersion relation (Eq. (4.7)), stretched coordinates (Eqs. (4.8)–(4.10)),
    reductive perturbation derivation of the unscaled KP equation (Eq. (4.21)), and coordinate
    rescaling to standard KP-I (Eqs. (4.22)–(4.23)).
  - [`Papers/arxiv-2310.03329/LumpSolitons.lean`](Papers/arxiv_2310_03329/LumpSolitons.lean): Hirota bilinear lump solutions
    of the unscaled dusty-plasma KP-I equation (Eqs. (5.5)–(5.14)), explicit algebraic
    specializations for Parameter Sets 1–3 (Eqs. (5.15)–(5.27)), joint non-vacuity in
    the Section 6 physical regime (`β = 0.2, δ₁ = 1.005`), and strict monotone decrease of the
    lump amplitude prefactor in `q`.
  - [`Papers/arxiv-2310.03329/ErrataCounterexamples.lean`](Papers/arxiv_2310_03329/ErrataCounterexamples.lean) &
    `## Formalization Notes`: formal counterexamples and adjusted formulations for
    six mathematical discrepancies identified in `arXiv:2310.03329v1`.
