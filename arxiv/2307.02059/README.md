# Noise Decoupling for State Transfer in Continuous Variable Systems

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, dynamical decoupling protocols, phase-space filter representations, symplectic Trotter approximations, and exact vacuum transfer fidelities from Fattah Sakuldee and Behnam Tonekaboni, *Noise Decoupling for State Transfer in Continuous Variable Systems* (`arXiv:2307.02059v4`).

## Source & Attribution

- **Title**: *Noise Decoupling for State Transfer in Continuous Variable Systems*
- **Author(s)**: Fattah Sakuldee, Behnam Tonekaboni
- **Copyright**: Copyright © 2023 Fattah Sakuldee, Behnam Tonekaboni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.02059 (`arXiv:2307.02059v4`); arXiv quant-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, joint domain witnesses, and counterexamples in `Papers.arxiv_2307_02059` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Canonical carriers**: Continuous-variable states live on `CVHilbert := Lp ℂ 2 (volume : Measure ℝ)` with Fock basis `TauCeti.hermiteHilbertBasis ℂ`, Schwartz domain `𝓢(ℝ, ℂ)` for unbounded quadrature/ladder operators, and trace-class density states (`TauCeti.TraceClassEnd CVHilbert`, `TauCeti.IsDensityState`, `TauCeti.IsTraceClassCPTP`).
- **Conventions ($\hbar = 1$)**: Canonical commutators $[\hat{x}, \hat{p}] = i$ and $[\hat{a}, \hat{a}^\dagger] = 1$, complex phase-space coordinate $\alpha = (x + i p)/\sqrt{2}$, and ground-state Gaussian spread $\sigma_0 = 1/\sqrt{2}$ giving $W_{\rho_{\mathrm{vac}}}(x, p) = \pi^{-1} e^{-(x^2+p^2)}$ (Eq. `(82)`, `main.tex:600`).
- **Repaired source discrepancies**: Nine mathematical statement discrepancies in `arXiv:2307.02059v4` are repaired in the main formalization and refuted by compiling counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2307_02059/ErrataCounterexamples.lean); see [Formalization Notes](#formalization-notes).
- **Numerical simulation plots (Sec. 5)**: The Monte Carlo ensemble trajectories (`200` realizations) and phenomenological logistic curve fits in `fig:DisNoise`, `fig:SqzNoise`, `fig:combNoise`, and `fig:FvsN` are numerical visualizations rather than theorems. All exact analytical Sec. 5 formulas—Uhlmann/pure-state vacuum fidelity coincidence, exact Gaussian and ensemble transfer fidelities, normalized empirical ensemble averages, even-step restoration to fidelity `1`, and strict degradation under uncontrolled nonzero noise—are formally proved.

## Module Map

| Module | Paper Section | Core Contents |
| :--- | :--- | :--- |
| [Channels.lean](Papers/arxiv_2307_02059/Channels.lean) | Sec. 2.1, 3.1, 3.2, 5 | `CVHilbert`, `randomUnitaryChannel`, `seqCompose`, `seqInterleaved`, `seqInterleaved_split`, `groupAverageOp`, `hahnSpinEcho_eq_one`, `pureFidelity`, `uhlmannFidelity` |
| [LadderOperators.lean](Papers/arxiv_2307_02059/LadderOperators.lean) | Sec. 2.2, 2.3 | `phaseCoord`, `hermiteSchwartzℂ`, `vacuumVec`, `vacuumState`, `posOp`, `momOp`, `annihilateOp`, `createOp`, CCRs, Fock ladder actions |
| [PhaseRotations.lean](Papers/arxiv_2307_02059/PhaseRotations.lean) | Sec. 3.4, 4.1, 4.3 | `parityOp`, `parityChannel`, `numberRotationOp`, `phaseRotationOp`, `rotChannel`, parity/rotation conjugation of ladder operators |
| [DisplaceOps.lean](Papers/arxiv_2307_02059/DisplaceOps.lean) | Sec. 2.2, 3.4 | `displaceOp` (via `Metaplectic.symmTFShiftLp`), Weyl composition `displaceOp_add`, parity inversion `parityOp_displaceOp_parityOp`, `displaceChannel` |
| [SqueezeOps.lean](Papers/arxiv_2307_02059/SqueezeOps.lean) | Sec. 2.2, 2.3, 4.1 | `realSqueezeOp` (via `Gabor.dilateLp`), `complexSqueezeOp`, quarter-turn inversion `rotHalf_complexSqueezeOp_conj`, CPTP channels |
| [Wigner.lean](Papers/arxiv_2307_02059/Wigner.lean) | Sec. 2.3 | `wignerOp`, `wignerOpℂ`, `wignerDual`, STFT identity, joint continuity, covariance under displacement, squeezing, parity, and rotation |
| [WignerMoyal.lean](Papers/arxiv_2307_02059/WignerMoyal.lean) | Sec. 2.3 | `wignerOpLpCLM : TraceClassEnd CVHilbert →L[ℂ] L²(ℝ × ℝ; ℂ)`, Moyal Born trace identity `moyal_trace`, general Wigner normalization `integral_wignerOp_eq_trace` |
| [WignerGaussians.lean](Papers/arxiv_2307_02059/WignerGaussians.lean) | Sec. 2.3, 5 | `gaussianSpreadVec`, `gaussianSpreadState`, `wignerOp_gaussianSpreadState`, `wignerOp_hermiteZeroState`, Wigner normalization, convex mixtures |
| [OrderedProd.lean](Papers/arxiv_2307_02059/OrderedProd.lean) | Sec. 3.1, 3.2, 3.4 | `orderedProd`, unitary closure, exponential remainder bounds, Cesàro convergence `tendsto_orderedProd_exp_of_cesaro_zero` |
| [FiniteGroupDD.lean](Papers/arxiv_2307_02059/FiniteGroupDD.lean) | Sec. 3.1 | `ddCycleStep`, `ddCycleOp`, operator-norm and trace-norm finite-group DD convergence |
| [ErgodicDecoupling.lean](Papers/arxiv_2307_02059/ErgodicDecoupling.lean) | Sec. 3.4 | Linearity of `groupAverageOp`, Birkhoff almost-sure and trace-norm ergodic DD convergence |
| [PolynomialControl.lean](Papers/arxiv_2307_02059/PolynomialControl.lean) | Sec. 2.2, 4.1, 4.3 | `quadNoiseGen`, `polyNoiseGen`, cyclic `phaseRotZMod`, two-element `𝒢_S` (`Eq. (63)`), `ℤ₄` and `ℤ₂ₘ` generator averaging and sharpness |
| [DisplacementDecoupling.lean](Papers/arxiv_2307_02059/DisplacementDecoupling.lean) | Sec. 3.2–3.4 | `dispPathIncrement`, `dispProtocolA`, `phaseFourier`/`phaseConv` filter identity, ergodic displacement DD |
| [DisplacementGaussian.lean](Papers/arxiv_2307_02059/DisplacementGaussian.lean) | Sec. 3.3 | `altStepFn`, double-integral path covariance `dispCovMatrix_path_*`, 2D Gaussian inverse Fourier transform, probabilistic CPP extremes |
| [SqueezingDecoupling.lean](Papers/arxiv_2307_02059/SqueezingDecoupling.lean) | Sec. 2.3, 4.1 | `bogoliubovMode`, `squeezeProtocolA`, guarded Mellin transform `mellin_realSqueeze_phase_general`, guarded 2D log-Fourier `logCoordFourier_realSqueezeChannel` |
| [SqueezingTrotter.lean](Papers/arxiv_2307_02059/SqueezingTrotter.lean) | Sec. 4.2, 4.3 | `squeezeSL2R`, symplectic BCH/Trotter error bounds, `ℤ₄` and `ℤ₂ₘ` finite-group decoupling convergence |
| [FidelityAndErrata.lean](Papers/arxiv_2307_02059/FidelityAndErrata.lean) | Sec. 5 & Witnesses | Exact vacuum fidelities, `empiricalAvgState`, joint `ZMod 3`, `ℤ₄` skew-adjoint, Mellin, and 2D log-Fourier witnesses |
| [ErrataCounterexamples.lean](Papers/arxiv_2307_02059/ErrataCounterexamples.lean) | Errata | Compiling genuine-carrier refutations of the nine source discrepancies in `arXiv:2307.02059v4` |

## Formalization Notes

Formalization notes recording mathematical statement discrepancies identified in the compiled source of Fattah Sakuldee and Behnam Tonekaboni, *Noise Decoupling for State Transfer in Continuous Variable Systems* (`arXiv:2307.02059v4`, `main.tex`). Each item below is falsified under all standing assumptions of the preprint by a compiling counterexample on canonical carriers in [ErrataCounterexamples.lean](Papers/arxiv_2307_02059/ErrataCounterexamples.lean) and paired with the corresponding corrected statement in `Papers.arxiv_2307_02059`.

*(Note on references: compiled PDF equation numbers `(1)`–`(89)` and LaTeX `\label`s are given alongside `main.tex` line numbers.)*

---

### 1. Sign of the Phase-Space Shift Under Displacement Channels

- **Source location**: Sec. 2.3, Eq. (14) (`\label{eq:T_D}`, `main.tex:144–146`), propagated to Sec. 3.3, `main.tex:292` (Eq. (36)) and `main.tex:306–308` (Eq. (38)).
- **Discrepancy**: The preprint states $T_D(\alpha')[W_\rho](\alpha) := W_{\mathcal{D}(\alpha')[\rho]}(\alpha) = W_\rho(\alpha + \alpha')$. Under $\hat{D}(\alpha') = \exp(\alpha'\hat{a}^\dagger - \alpha'^*\hat{a})$ and $W_\rho(x, p)$ in Eq. (7), conjugation $\hat{D}(\alpha')\rho \hat{D}(\alpha')^\dagger$ translates phase-space coordinates by $+\alpha'$, so evaluating the output Wigner function at $\alpha$ samples $W_\rho$ at $\alpha - \alpha'$, not $\alpha + \alpha'$.
- **Counterexample**: `erratum_eq145_displace_wigner_sign` proves $W_{\mathcal{D}(1)[\rho_{\mathrm{vac}}]}(1) \neq W_{\rho_{\mathrm{vac}}}(1 + 1)$ (`1/π ≠ e^{-8}/π`).
- **Repair**: `wignerOpℂ_displaceChannel` and `wignerOp_displaceChannel` (`Wigner.lean`), and `wignerOp_randomUnitaryChannel_displaceOp` (`DisplacementDecoupling.lean`), proving $W_{\mathcal{D}(\alpha')[\rho]}(\alpha) = W_\rho(\alpha - \alpha')$.

### 2. Direction of Phase-Space Scaling Under Real Squeezing

- **Source location**: Sec. 2.3, Eq. (16) (`\label{eq:T_S-real}`, `main.tex:152–154`), repeated in Sec. 4.1, Eq. (70)–(71) (`\label{eq:W_AS}`, `main.tex:511–517`).
- **Discrepancy**: The preprint states $W_{\mathcal{S}(\gamma)[\rho]}(x, p) = W_\rho(e^{-\gamma} x, e^\gamma p)$. Under Eq. (4) ($\hat{S}(\gamma) = \exp[\frac{\gamma}{2}(\hat{a}^2 - (\hat{a}^\dagger)^2)]$), the unitary action $(\hat{S}(\gamma)\psi)(x) = e^{\gamma/2}\psi(e^\gamma x)$ contracts the position wavepacket width by $e^{-\gamma}$ and stretches momentum, yielding $W_{\mathcal{S}(\gamma)[\rho]}(x, p) = W_\rho(e^\gamma x, e^{-\gamma} p)$.
- **Counterexample**: `erratum_eq153_squeeze_wigner_sign` proves $W_{\mathcal{S}(1)[\rho_{\mathrm{vac}}]}(1, 0) \neq W_{\rho_{\mathrm{vac}}}(e^{-1}, 0)$.
- **Repair**: `wignerOp_realSqueezeChannel` (`Wigner.lean`) and `wignerOp_realSqueezeChannel_logCoord` (`SqueezingDecoupling.lean`), proving $W_{\mathcal{S}(\gamma)[\rho]}(x, p) = W_\rho(e^\gamma x, e^{-\gamma} p)$.

### 3. Bogoliubov Reparameterization of Complex Squeezing

- **Source location**: Sec. 2.3, Eq. (17) (`\label{eq:S_c}`, `main.tex:158–161`).
- **Discrepancy**: Assuming $t, r > 0$ with $t + r = 1$ for $\hat{c}(z) = (\sqrt{t}\,\hat{a} + \sqrt{r}\,\hat{a}^\dagger)e^{i\theta}$ gives $[\hat{c}(z), \hat{c}^\dagger(z)] = t - r < 1$ rather than the canonical bosonic commutator $1$ (which requires $t - r = 1$). Moreover, $\hat{c}^2 - (\hat{c}^\dagger)^2$ contains an additional number-preserving cross term $2i\sin(2\theta)\sqrt{tr}(\hat{a}\hat{a}^\dagger + \hat{a}^\dagger\hat{a})$, so $\frac{\gamma}{2}(\hat{c}^2 - (\hat{c}^\dagger)^2)$ does not reduce to a pure squeezing generator $\frac{1}{2}(z^*\hat{a}^2 - z(\hat{a}^\dagger)^2)$ when $\sin(2\theta) \neq 0$.
- **Counterexample**: `erratum_eq160_bogoliubov_ccr_and_gen` exhibits $t = 2/3$, $r = 1/3$, $\theta = \pi/4$ on `|0⟩`, proving $[\hat{c}, \hat{c}^\dagger] \neq 1$, nonzero cross term, and non-equality with $\frac{1}{2}(z^*\hat{a}^2 - z(\hat{a}^\dagger)^2)|0\rangle$ for all $z \in \mathbb{C}$.
- **Repair**: `bogoliubov_commutator_eq_id_iff` and `bogoliubov_sq_diff_eq` (`SqueezingDecoupling.lean`); complex squeezing $\hat{S}(z)$ is faithfully defined via polar conjugation $\hat{R}_{-\arg(z)/2}\hat{S}(\|z\|)\hat{R}_{\arg(z)/2}$ in `complexSqueezeOp` (`SqueezeOps.lean`).

### 4. `(2π)⁻¹` Normalization Factor Between the Filter Function and Its Convolution

- **Source location**: Sec. 3.3, Eq. (38) (`\label{eq:W_r-conv}`, `main.tex:305–309`), Eq. (40) (`\label{eq:f-delta-cond}`, `main.tex:317–319`), and Eq. (42) (`\label{eq:f_s-GausNoise-beta-Matrix}`, `main.tex:327`) versus Eq. (48) (`\label{eq:f-Gauss-normal}`, `main.tex:355–357`), `main.tex:362`, and Eq. (49) (`\label{eq:f_s-CPP-const}`, `main.tex:364–369`).
- **Discrepancy**: Eq. (38) writes $(2\pi)^{-1}[f_n \ast W_\rho](\alpha_0)$ with Eq. (40) requiring $f_n = 2\pi\delta$ (total integral $2\pi$) and Eq. (42) defining $f_n = \mathfrak{F}^{-1}[\exp(-\frac{1}{2}\boldsymbol{\beta}_0^T \boldsymbol{\Sigma}_n \boldsymbol{\beta}_0)]$ (which also integrates to $2\pi$). However, Eq. (48), `main.tex:362`, and the odd-$n$ branch of Eq. (49) include an extra $(2\pi)^{-1}$ prefactor in $f_n$, turning $f_n$ into a unit-integral probability density and under-normalizing $(2\pi)^{-1}[f_n \ast W_\rho]$ to total integral $(2\pi)^{-1} \neq 1$.
- **Counterexample**: `erratum_eq308_eq356_norm_factor` evaluates the isotropic unit Gaussian `S = I₂` at `(0, 0)` on `vacuumState`, showing the true displaced vacuum Wigner value is `(3π)⁻¹` whereas `(2π)⁻¹ (κ ∗ W_{ρ_vac})(0, 0)` differs from it, and `phaseFourierInv [exp(-‖q‖²/2)](0, 0) = 1 ≠ (2π)⁻¹`.
- **Repair**: `phaseFourierInv_gaussianMatrix`, `integral_gaussianMatrix_inv_eq_two_pi`, `cpp_extreme_full_jumps_filter`, and `cpp_extreme_zero_jumps_odd_filter` (`DisplacementGaussian.lean`), and `wignerOp_randomUnitaryChannel_withDensity` (`DisplacementDecoupling.lean`), separating the normalized density `κ_n` (whose convolution is `κ_n ∗ W_ρ`) from `f_n = 2π κ_n` (whose convolution carries `(2π)⁻¹`).

### 5. Boundary Indexing and Even-Step Parity Remainder in Displacement Decoupling

- **Source location**: Sec. 3.4, Eq. (54) (`\label{eq:A-n-revisit}`, `main.tex:403–408`) and Eq. (55) (`\label{eq:A-sk-revisit}`, `main.tex:410–412`).
- **Discrepancy**: To realize $\mathcal{N}_k = \hat{\Pi}\cdot\hat{\Pi}$ for odd $k$ and $\mathrm{id}$ for even $k$ together with $\mathcal{M}_k = \hat{\Pi}\cdot\hat{\Pi}$ for even $k$ and $\mathrm{id}$ for odd $k$ (Eq. (53)) while keeping $\mathcal{A}_0 = \mathcal{M}_0 = \hat{\Pi}\cdot\hat{\Pi}$, the final boundary operation $\mathcal{A}_n = \mathcal{N}_n$ must be $\mathrm{id}$ for even $n$ and $\hat{\Pi}\cdot\hat{\Pi}$ for odd $n$. Eq. (54) swaps the `even n` and `odd n` branches, and Eq. (55) sets $\mathcal{A}_k = \hat{\Pi}\cdot\hat{\Pi}$ for all $k = 0, \dots, n$, leaving a residual outer parity inversion $\Pi$ when $n$ is even.
- **Counterexample**: `erratum_eq404_eq411_disp_boundary` checks both prescriptions on the non-parity-symmetric density state `gaussianSpreadState (phaseCoord 1 0) one_pos` at zero noise (`α = 0`, `n = 1` and `n = 2`).
- **Repair**: `dispProtocolA`, `seqInterleaved_dispProtocolA_eq`, `seqInterleaved_dispProtocolA_const_even`, and `seqInterleaved_allParity_even_eq` (`DisplacementDecoupling.lean`).

### 6. Sign in Phase-Rotation Conjugation of Annihilation Operators

- **Source location**: Sec. 4.1 (`main.tex:464`) and Sec. 4.3 (`main.tex:570`).
- **Discrepancy**: For $\hat{R}_\omega = e^{-i\omega\hat{a}\hat{a}^\dagger}$, the text states $e^{i\omega\hat{a}\hat{a}^\dagger}\hat{a}e^{-i\omega\hat{a}\hat{a}^\dagger} = e^{i\omega}\hat{a}$ (and $\hat{g}_1^\dagger \hat{a} \hat{g}_1 = e^{i\pi/m}\hat{a}$ for $\hat{g}_1 = e^{-i\pi\hat{a}\hat{a}^\dagger/m}$). Using $[\hat{a}\hat{a}^\dagger, \hat{a}] = -\hat{a}$, Hadamard's lemma gives $e^{i\omega\hat{a}\hat{a}^\dagger}\hat{a}e^{-i\omega\hat{a}\hat{a}^\dagger} = e^{-i\omega}\hat{a}$ (and $e^{-i\pi/m}\hat{a}$), while the group-average cancellation across the cycle remains valid for both signs.
- **Counterexample**: `erratum_eq464_eq573_rot_conj_sign` evaluates the adjoint action at `ω = π/2` on `|1⟩`, showing `-i |0⟩ ≠ i |0⟩`.
- **Repair**: `phaseRotationOp_conj_annihilateOp_pow_hermite` (`PhaseRotations.lean`), `sum_exp_neg_zmod_phase_eq_zero` (`PolynomialControl.lean`), and `rotConjZMod_polyNoiseGen_average_zero` (`SqueezingTrotter.lean`).

### 7. Control-Step Conditioning on Total Step Count `n` Instead of Index `k` in Squeezing DD

- **Source location**: Sec. 4.1, Eq. (66) (`\label{eq:A-k-S}`, `main.tex:480–485`) and Eq. (67) (`\label{eq:NM-S-sk-revisit}`, `main.tex:487–496`).
- **Discrepancy**: Eq. (66) and Eq. (67) branch on the parity of the total step count $n$ rather than the step index $k$, and apply $\hat{R}_{\pi/2}\cdot\hat{R}_{\pi/2}^\dagger$ at every $k = 0, \dots, n$ when $n$ is even. Because $(\hat{R}_{\pi/2})^{n+1} \neq \mathrm{id}$ on non-rotationally-symmetric states when $n$ is even (for $n = 2$, $\hat{R}_{\pi/2}^3 = \hat{R}_{-\pi/2}$), this prescription fails to restore even noiseless states.
- **Counterexample**: `erratum_eq481_squeeze_boundary` tests `n = 2` with zero squeezing noise on `gaussianSpreadState (phaseCoord 1 0) one_pos`.
- **Repair**: `squeezeProtocolA`, `squeezeM`, `squeezeN`, `seqInterleaved_squeezeProtocolA_complex`, and `seqInterleaved_squeezeProtocolA_const_even` (`SqueezingDecoupling.lean`): for `0 < n`, `squeezeProtocolA n` applies `rotChannel (π/2)` at step `0`, `rotChannel (-π/2)` at odd intermediate steps `0 < k < n`, `rotChannel (π/2)` at even intermediate steps `0 < k < n`, and `rotChannel (-π/2)` (for `Odd n`) or `id` (for `Even n`) at step `n` (`id` at `k = 0` when `n = 0`).

### 8. Non-Existence of an Additive Phase-Space Convolution Kernel for Real Squeezing

- **Source location**: Sec. 4.1, Eq. (71)–(73) (`\label{eq:W_r-conv-S}`, `main.tex:515–530`).
- **Discrepancy**: Eq. (71) expresses the averaged squeezed Wigner function $\mathbb{E}[W_\rho(e^{-\Gamma_n}x_0, e^{\Gamma_n}p_0)]$ as an additive phase-space convolution $(2\pi)^{-1}[f_n \ast W_\rho](x_0, p_0)$ while simultaneously defining $f_n$ via logarithmic Fourier variables $(\ln|x|, \ln|p|)$. Any additive convolution commutes with phase-space translations $\mathcal{D}(\alpha)$, whereas dilation $x \mapsto e^\Gamma x$ does not commute with translations for $\Gamma \neq 0$; hence no additive kernel $f$ can represent $\mathcal{S}(\Gamma)$ across all states and coordinates.
- **Counterexample**: `erratum_eq516_no_additive_conv_kernel` proves that for every $\Gamma \neq 0$ and every function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$, the additive convolution identity fails when tested on `vacuumState` and `displaceChannel (phaseCoord 1 0) vacuumState`.
- **Repair**: Log-coordinate shift `wignerOp_realSqueezeChannel_logCoord` (`W_{𝒮(γ)[ρ]}(s₁ e^u, s₂ e^v) = W_ρ(s₁ e^{u+γ}, s₂ e^{v-γ})`), guarded Mellin-transform diagonalization `mellin_realSqueeze_phase_general` and `mellin_realSqueeze_phase` (`MellinConvergent` hypotheses), and guarded 2D log-coordinate Fourier–Laplace covariance `logCoordFourier_realSqueezeChannel` and `logCoordFourier_realSqueezeChannel_unit_weight` (`Integrable` hypotheses) in `SqueezingDecoupling.lean`, jointly instantiated on `vacuumState` in `FidelityAndErrata.lean`.

### 9. Missing `1/M` Normalization in the Empirical Ensemble Average State

- **Source location**: Sec. 5.1, Eq. (84) (`main.tex:613–615`).
- **Discrepancy**: The ensemble-averaged state over $M$ realizations is written as $\overline{\rho}(\ell) = \sum_{\zeta=1}^M \rho_\zeta(\ell)$ without dividing by $M$, giving $\mathrm{Tr}(\overline{\rho}(\ell)) = M \neq 1$ for $M \neq 1$.
- **Counterexample**: `erratum_eq614_avg_trace` verifies that summing $M = 2$ copies of `vacuumState` produces trace $2 \neq 1$, whereas `empiricalAvgState 2` is a density state of trace $1$.
- **Repair**: `empiricalAvgState`, `traceClassTraceCLM_empiricalAvgState`, `isDensityState_empiricalAvgState`, and `pureFidelity_empiricalAvgState` (`FidelityAndErrata.lean`).
