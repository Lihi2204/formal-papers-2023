# Formalization of `arXiv:2307.04697v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every mathematical definition, lemma, theorem, remark, and proof in Afaf Ahmima and Abdelfeteh Fareh, *"On the time behavior of a porous thermoelastic system with only thermal dissipation given by Gurtin–Pipkin law"*, formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `sorry`s, and zero external megatheorems.

## Source & Attribution

- **Title**: *On the time behavior of a porous thermoelastic system with only thermal dissipation given by Gurtin–Pipkin law*
- **Author(s)**: Afaf Ahmima, Abdelfeteh Fareh
- **Copyright**: Copyright © 2025 Afaf Ahmima, Abdelfeteh Fareh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.04697 (`arXiv:2307.04697v1`); DOI: https://doi.org/10.1007/s40687-025-00549-z; *Research in the Mathematical Sciences* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancies

- **Scope**: Every result in `Papers/arxiv_2307_04697/` and its supporting `PaperLib/` library modules (`IntervalElliptic`, `HilbertGeneration`, `WeightedHistory.Basic`, `WeightedHistory.Shift`) is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Discrepancies & Minor Typographical Repairs**: Five mathematical statement discrepancies in `arXiv:2307.04697v1` are documented with compiling counterexamples in [Formalization Notes](#formalization-notes) and `Papers/arxiv_2307_04697/Errata.lean`. Routine typographical misprints fixed silently during formalization are also summarized below:
  - `(I - \mathcal{A})U = F` vs. `(I + \mathcal{A})U = F`, `(1 - e^s)` vs. `(1 - e^{-s})`, omitted spatial derivatives on `\theta` and `\phi` in Eq. (41), and `L^2(0,\pi)` vs. `H_0^1(0,\pi)` in `\mathcal{W}` (`WellPosedness.lean`);
  - `\sqrt{a}`/`a` printed for `\sqrt{\mu}`/`\mu` in Eq. (55), Eq. (63), Eq. (51), Eq. (58), and Lemma 8, plus `(N - C)E(t)` printed on both sides of the Lyapunov equivalence bound instead of `(N + C)E(t)` on the right (`MultiplierBounds.lean`, `Stability.lean`);
  - `\sin(n\pi)` printed for `\sin(nx)` in the mode ansatz of Theorem 4, `\int_0^\infty \kappa(s) |D_n(s)|^2\,ds < 0` vs. `< \infty`, and the omitted `\rho \beta^2 / \alpha` term in Bullet 2 of Section 5 (`Instability.lean`).

## Result Correspondence

| Paper Location | Mathematical Content | Formalized Declaration(s) |
| :--- | :--- | :--- |
| Section 1 (Eqs. (2)–(3)) | Constitutive laws & medium assumptions | `PorousMedium`, `stressTensor`, `equilibratedStress`, `equilibratedBodyForce`, `entropyDensity`, `constitutive_*` |
| Section 1 (Eq. (23)) | Normalized spatial-mean harmonic mode | `spatialMeanMode`, `spatialMeanMode_ode`, `integral_sub_spatialMeanMode_zero` |
| Section 1 (`(h1)`–`(h4)`) | Gurtin–Pipkin memory kernel hypotheses | `MemoryKernel`, `MemoryKernel.gZero_pos`, `MemoryKernel.toIsExponentialDampingKernel` |
| Section 2 (Eq. (25); Remark 1, Eq. (26)) | Phase space $\mathcal{H}$ & mechanical coercivity | `EnergySpace`, `EnergySpace.instCompleteSpace`, `mechanical_energy_identity`, `mechanical_energy_lower_bound` |
| Section 2 (Eq. (24), Lemma 1, Eq. (27)) | Energy functional & trajectory derivative | `energy`, `paperEnergy`, `hasDerivWithinAt_energy_solution`, `hasDerivAt_energy_solution` |
| Section 3 (Eqs. (28)–(29), Lemma 2) | History shift $T$ (Eqs. (30)–(31)) & operator $\mathcal{A}$ | `historyShiftOp`, `inner_historyShiftOp_self`, `historyShiftOp_coercive`, `systemOperator` |
| Section 3 (Lemma 3) | Monotonicity of $\mathcal{A}$ | `inner_systemOperator_self`, `isMonotone_systemOperator` |
| Section 3 (Lemma 4) | Maximality of $\mathcal{A}$ via Lax–Milgram | `resolventBilinForm`, `resolventBilinForm_isCoercive`, `systemOperator_id_add_surjective`, `isMaximalMonotone_systemOperator` |
| Section 3 (Theorem 2) | Hille–Yosida theorem for maximal monotone operators | `hille_yosida_maximal_monotone` |
| Section 3 (Theorem 1, Remark 3) | Mild and classical Cauchy problem well-posedness | `solutionSemigroup`, `well_posedness_mild`, `well_posedness_classical` |
| Section 3 (Remark 2, Eq. (33)) | Energy dissipation $\frac{d}{dt} E(t) \le 0$ | `hasDerivWithinAt_energy_dissipation`, `energy_antitoneOn` |
| Section 4 (Lemma 5, Eqs. (46)–(50)) | First multiplier $F_1$ & differential inequality | `functionalF1`, `hasDerivWithinAt_functionalF1`, `exists_functionalF1_deriv_le` |
| Section 4 (Lemma 6, Eqs. (51)–(56)) | Second multiplier $F_2$ & differential inequality | `functionalF2`, `hasDerivWithinAt_functionalF2`, `exists_functionalF2_deriv_le` |
| Section 4 (Lemma 7, Eqs. (57)–(65)) | Multipliers $I_1, I_2, I_3, F_3$ & estimate for $\chi_g = 0$ | `functionalI1`, `functionalI2`, `functionalI3`, `functionalF3`, `hasDerivWithinAt_functional*`, `exists_functionalF3_deriv_le` |
| Section 4 (Lemma 8) | Fourth multiplier $F_4$ & differential inequality | `functionalF4`, `hasDerivWithinAt_functionalF4`, `exists_functionalF4_deriv_le` |
| Section 4 (Theorem 3) | Lyapunov equivalence & uniform exponential decay | `lyapunovFunctional`, `lyapunovFunctional_{lower,upper}_bound`, `exists_uniform_energy_exponential_decay`, `solutionSemigroup_isUniformlyExponentiallyStable`, `stableMedium_isUniformlyExponentiallyStable` |
| Section 5 (Theorem 5, Prüss Theorem) | Imaginary-axis resolvent criterion | `contractionSemigroup_exponentially_stable_iff_lower_bound_imag`, `solutionSemigroup_exponentially_stable_iff_lower_bound_imag` |
| Section 5 (Theorem 4) | Resonant mode divergence & lack of exponential stability | `forcingMode`, `modeRe`, `modeIm`, `tendsto_norm_mode_sq_case*`, `not_solutionSemigroup_isUniformlyExponentiallyStable`, `not_gammaZeroMedium_isUniformlyExponentiallyStable`, `not_chiNeZeroMedium_isUniformlyExponentiallyStable` |
| Abstract / Section 1, Sections 4–5 | Complete stability dichotomy | `solutionSemigroup_isUniformlyExponentiallyStable_iff`, `solutionSemigroup_isUniformlyExponentiallyStable_iff_chiG_eq_zero` |

## Module Structure

### `Papers/arxiv_2307_04697/`

* [`Defs.lean`](Papers/arxiv_2307_04697/Defs.lean) — constitutive medium `PorousMedium`, Section 1 relations, `spatialMeanMode`, `MemoryKernel`, stability numbers `gammaG` and `chiG`, and spatial/energy space types.
* [`Kernel.lean`](Papers/arxiv_2307_04697/Kernel.lean) — properties of `(h1)`–`(h4)`, exponential decay, half-line Fourier transform `fourierKappa`, and concrete parameter witnesses (`expMemoryKernel`, `stableMedium`, `gammaZeroMedium`, `chiNeZeroMedium`).
* [`SpatialSpaces.lean`](Papers/arxiv_2307_04697/SpatialSpaces.lean) — Hilbert spaces `DirichletH1`, `H1ZeroMean`, `L2ZeroMean`, `HistorySpace`, Poincaré inequalities, and zero-mean primitives.
* [`EnergySpace.lean`](Papers/arxiv_2307_04697/EnergySpace.lean) — coupled mechanical coercivity (Remark 1, Eq. (26)), Hilbert space structure on `EnergySpace P K`, normalized `energy` and literal `paperEnergy`, and non-degenerate witnesses.
* [`Operator.lean`](Papers/arxiv_2307_04697/Operator.lean) — shift operator $T$, system operator $\mathcal{A}$ and domain $D(\mathcal{A})$, monotonicity (Lemma 3), and trigonometric eigenmodes.
* [`WellPosedness.lean`](Papers/arxiv_2307_04697/WellPosedness.lean) — Lax–Milgram surjectivity (Lemma 4), Hille–Yosida generation (Theorem 2), mild/classical well-posedness (Theorem 1), and energy dissipation (Lemma 1, Remark 2).
* [`Multipliers.lean`](Papers/arxiv_2307_04697/Multipliers.lean) — multiplier and Lyapunov definitions, integration-by-parts identities, and exact derivatives of $F_1, F_2, F_4$.
* [`MultiplierF3.lean`](Papers/arxiv_2307_04697/MultiplierF3.lean) — exact derivatives of $I_1, I_2, I_3$ and combined multiplier $F_3$.
* [`MultiplierBounds.lean`](Papers/arxiv_2307_04697/MultiplierBounds.lean) — multiplier differential inequalities (Lemma 5, Lemma 6, Lemma 7, Lemma 8) and Lyapunov equivalence bounds.
* [`Stability.lean`](Papers/arxiv_2307_04697/Stability.lean) — Lyapunov Gronwall decay, density extension, uniform exponential stability (Theorem 3), and complete necessary-and-sufficient dichotomy.
* [`Instability.lean`](Papers/arxiv_2307_04697/Instability.lean) — Prüss imaginary-axis criterion (Theorem 5), four asymptotic divergence regimes, and lack of exponential stability (Theorem 4).
* [`Errata.lean`](Papers/arxiv_2307_04697/Errata.lean) — compiling counterexamples for all five statement discrepancies in [Formalization Notes](#formalization-notes).

### Reusable Library Modules (`PaperLib/`)

* [`PaperLib/Analysis/Sobolev/IntervalElliptic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/IntervalElliptic.lean) — zero-mean $L^2 / H^1$ submodules, zero-mean primitive map, trace/Poincaré inequalities, and 1D Dirichlet/Neumann $H^2$ regularity on $(0, \pi)$.
* [`PaperLib/Analysis/Semigroups/HilbertGeneration.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Semigroups/HilbertGeneration.lean) — maximal monotone generation bridges to `TauCeti.Semigroups`, complexification of real Hilbert semigroups, and real/complex Prüss imaginary-axis criteria.
* [`PaperLib/Analysis/Semigroups/WeightedHistory/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Semigroups/WeightedHistory/Basic.lean) and [`Shift.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Semigroups/WeightedHistory/Shift.lean) — weighted past-history Hilbert space $L^2_\kappa((0, \infty); E)$, history shift generator $T$, resolvent, and periodic trigonometric history modes.

## Formalization Notes

This note records five statement discrepancies identified in Afaf Ahmima and Abdelfeteh Fareh, *"On the time behavior of a porous thermoelastic system with only thermal dissipation given by Gurtin–Pipkin law"* (`arXiv:2307.04697v1`, `Stability_of_a_porous_thermoelastic_system_with_G-P_law.tex`), together with the repaired formulations used in the formalization and compiling counterexamples in [`Errata.lean`](Papers/arxiv_2307_04697/Errata.lean) constructed on the canonical phase-space, Sobolev, and weighted-history carriers under all standing paper assumptions.

---

### 1. Missing $1/2$ Weight on the Past-History Norm in Energy Eq. (24)

* **Source location**: Section 2, Eq. (24), compared with Eq. (25), Lemma 1 (Eq. (27)), and Remark 2 (Eq. (33)).
* **Discrepancy**: Equation (24) defines $E(t)$ with weight $1$ on $\int_0^{+\infty} \kappa(s) \int_0^\pi \eta_x^2(s)\,dx\,ds$ rather than $\frac{1}{2}$ (whereas Eq. (25) gives $\|U\|_{\mathcal{H}}^2$ with weight $1$, so $\frac{1}{2} \|U\|_{\mathcal{H}}^2$ carries $\frac{1}{2}$ on every component). Because $\partial_t \eta = \theta - \eta_s$, differentiating the unhalved history integral introduces an extra $+\int_0^\infty \kappa(s) \langle \theta, \eta_x(s) \rangle_{H_0^1}\,ds$ term that is not cancelled by the spatial heat equation, so Eqs. (27) and (33) do not hold for the literal formula Eq. (24) and $E_{\mathrm{paper}}(t)$ can strictly increase at $t = 0$.
* **Counterexample** (`errata_paperEnergy_deriv_counterexample` in `Errata.lean`): For `stableMedium`, `expMemoryKernel` ($\kappa(s) = e^{-s}$), and $U_0 = (0, 0, 0, 0, 2 \sin x, (1 - e^{-s}) \sin x) \in D(\mathcal{A})$ (`errataPaperEnergyInit`), the classical trajectory satisfies $\frac{d}{dt}^+ E_{\mathrm{paper}}(U(t))\big|_{t=0} = \pi / 3 > 0$, whereas $\langle T \eta_0, \eta_0 \rangle_{\mathcal{V}} = -\pi / 12 < 0$.
* **Repair**: Defining `energy U = (1 / 2) * ‖U‖ ^ 2` restores Lemma 1 (`hasDerivWithinAt_energy_solution`), Remark 2 (`hasDerivWithinAt_energy_dissipation`, `energy_antitoneOn`), and uniform exponential decay (`exists_uniform_energy_exponential_decay`, while `exists_uniform_paperEnergy_exponential_decay` transfers decay to `paperEnergy` via `energy_le_paperEnergy` and `paperEnergy_le_two_mul_energy`).

---

### 2. Sign of the Past-History Shift Pairing in Lemma 2 (Eq. (30))

* **Source location**: Section 3, Lemma 2, Eq. (30), compared with Eq. (31) and the proof of Lemma 2.
* **Discrepancy**: Equation (30) states $\langle T \eta, \eta \rangle_{\mathcal{V}} = -\frac{1}{2} \int_0^{+\infty} \kappa'(s) \|\eta_x(s)\|^2\,ds$ with a leading minus sign. Since $\kappa'(s) \le 0$ by `(h2)`, that right-hand side is nonnegative, contradicting dissipativity of $T \eta = -\eta_s$ and the proof's own identity $\frac{1}{2} \int_0^{+\infty} \kappa'(s) \|\eta_x(s)\|^2\,ds$.
* **Counterexample** (`errata_historyShiftOp_sign_counterexample` in `Errata.lean`): For `expMemoryKernel` ($\kappa(s) = e^{-s}$) and $\eta_0(x, s) = (1 - e^{-s}) \sin x \in D(T)$ (`errataHistoryEta0`), `errata_historyShiftOp_sign_counterexample` proves $\langle T \eta_0, \eta_0 \rangle_{\mathcal{V}} = -\pi / 12 < 0$, whereas $-\frac{1}{2} \int_0^\infty \kappa'(s) \|\eta_{0,x}(s)\|^2\,ds = +\pi / 12 > 0$.
* **Repair**: `WeightedHistory.inner_historyShiftOp_self` proves $\langle T \eta, \eta \rangle_{\mathcal{V}} = \frac{1}{2} \int_0^{+\infty} \kappa'(s) \|\eta_x(s)\|^2\,ds \le -\frac{\delta}{2} \|\eta\|_{\mathcal{V}}^2 \le 0$.

---

### 3. Fourth Component $L_*^2(0, \pi)$, Spatial Derivatives $\theta_x, \psi_x$ in Eq. (29), and Neumann Trace $\phi_x(0) = \phi_x(\pi) = 0$ in $D(\mathcal{A})$

* **Source location**: Section 2 and Section 3 (Eq. (29), definition of $D(\mathcal{A})$, and Lemma 4).
* **Discrepancy**: Three closely coupled domain and operator specifications omit boundary or zero-mean conditions assumed elsewhere in the argument:
  1. The phase-space display in Section 2 prints $L^2(0, \pi)$ rather than $L_*^2(0, \pi)$ for the fourth component $\psi = \phi_t$. For any $U \in D(\mathcal{A})$, integration by parts under homogeneous Neumann boundary conditions forces the fourth component of $(I + \mathcal{A}) U$ to have spatial integral $0$, so $I + \mathcal{A}$ cannot hit $F = (0, 0, 0, 1, 0, 0)$ unless the fourth component lies in $L_*^2(0, \pi)$.
  2. Component lines 4–5 of Eq. (29) print $\frac{\beta}{J}\theta$ and $\frac{\beta}{c}\psi$ without spatial derivatives, whereas Eq. (22)₂–₃, Eqs. (37)–(38), and zero-mean invariance of component 4 require $\frac{\beta}{J}\theta_x$ and $\frac{\beta}{c}\psi_x$.
  3. The definition of $D(\mathcal{A})$ specifies $\phi \in H^2(0, \pi)$ without the homogeneous Neumann boundary conditions $\phi_x(0) = \phi_x(\pi) = 0$ from Eq. (20) and Lemma 4. Without $\phi_x(0) = \phi_x(\pi) = 0$, integrating $\langle \phi_{xx}, \phi \rangle$ and $\langle u_{xx}, \phi_x \rangle$ by parts leaves nonvanishing boundary terms, violating monotonicity of $\mathcal{A}$ (Lemma 3).
* **Counterexamples** (`Errata.lean`):
  1. `errata_resolvent_psi_zero_mean_obstruction` proves $\int_0^\pi ((I + \mathcal{A}) U)_\psi(x)\,dx = 0$ for every $U \in D(\mathcal{A})$, whereas constant $1 \in L^2(0, \pi)$ has integral $\pi \neq 0$.
  2. `errata_undifferentiated_theta_not_zeroMean` proves that for $\theta_1(x) = \sin x \in H_0^1(0, \pi)$, $(\beta / J) \theta_1$ has integral $2\beta / J \neq 0$ and lies outside $L_*^2(0, \pi)$, while $(\beta / J) \theta_{1,x} \in L_*^2(0, \pi)$.
  3. `errata_neumann_bc_monotonicity_counterexample` constructs $U = (0, 0, \varphi, \varphi, 0, 0)$ with $\varphi(x) = x - \pi / 2 \in H^2(0, \pi) \cap H_*^1(0, \pi)$ (satisfying every condition in $D(\mathcal{A})$ except $\varphi_x(0) = \varphi_x(\pi) = 1 \neq 0$) and proves $\langle \mathcal{A}_{\mathrm{ung}} U, U \rangle_{\mathcal{H}} = -\alpha \pi < 0$.
* **Repair**: `EnergySpace` uses `L2ZeroMean` for $\psi$, `systemOperator` includes $\theta_x$ and $\psi_x$ from Eq. (22), and `OperatorDomain` includes `domPhi2_trace` ($\phi_x(0) = \phi_x(\pi) = 0$).

---

### 4. Equality `=` in Place of Inequality `≤` in the Second Multiplier Estimate (Lemma 6, Eq. (51))

* **Source location**: Section 4, Lemma 6, Eq. (51).
* **Discrepancy**: Equation (51) prints an equality `=` between $\frac{d}{dt} F_2(t)$ and the Young-bounded upper estimate rather than `≤` (whereas the proof at Eqs. (53)–(56) derives `≤`).
* **Counterexample** (`errata_multiplierF2_equality_counterexample` in `Errata.lean`): For arbitrary `P : PorousMedium` and `K : MemoryKernel`, along the classical trajectory starting at $U_0 = (0, 0, 0, \cos x, 0, 0) \in D(\mathcal{A})$ (`errataMultiplierF2Init`), the right derivative of $F_2$ at $t = 0$ equals $-J \pi / 2$, whereas the right-hand side `errataMultiplierF2Rhs P K M ε₂ U₀` equals $-J \pi / 4 > -J \pi / 2$ for every $M, \varepsilon_2 \in \mathbb{R}$.
* **Repair**: `exists_functionalF2_deriv_le` states and proves the differential inequality `≤`.

---

### 5. Missing $1 / \pi$ Normalization in the Zero-Mean Initial Data (Eq. (23))

* **Source location**: Section 1, Eq. (23) and the preceding harmonic-mode display.
* **Discrepancy**: On $(0, \pi)$, subtracting the spatially constant harmonic oscillator mode $m(t)$ from $\phi(x, t)$ so that $\overline{\phi}(x, t) = \phi(x, t) - m(t)$ satisfies $\int_0^\pi \overline{\phi}(x, t)\,dx = 0$ requires dividing $\int_0^\pi \phi_0(x)\,dx$ and $\int_0^\pi \phi_1(x)\,dx$ by the interval length $\pi$ (and multiplying the $\sin(\sqrt{\xi / J}\,t)$ coefficient by $\sqrt{J / \xi}$ rather than $\sqrt{\xi / J}$ so that $m'(0) = \frac{1}{\pi} \int_0^\pi \phi_1(x)\,dx$ and $J m''(t) + \xi m(t) = 0$).
* **Counterexample** (`errata_spatialMean_unnormalized_counterexample` in `Errata.lean`): For $\varphi_0 \equiv 1 \in L^2(0, \pi)$, subtracting the unnormalized integral $\int_0^\pi \varphi_0(x)\,dx = \pi$ yields spatial integral $\pi (1 - \pi) < 0$ ($\neq 0$), whereas subtracting `spatialMeanMode P (∫ x in Ioo 0 Real.pi, φ₀ x) 0 0` ($= 1$) gives spatial integral $0$.
* **Repair**: `spatialMeanMode` divides both spatial integrals by $\pi$ and scales the sine term by $\sqrt{J / \xi}$, satisfying `spatialMeanMode_ode`, `deriv_spatialMeanMode_zero`, and `integral_sub_spatialMeanMode_zero`.
