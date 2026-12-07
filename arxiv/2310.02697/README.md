# Sounding the Metabolic Orchestra: A Delay Dynamical Systems Perspective on the Glucose-Insulin Regulatory Response to On-Off Glucose Infusion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the analytical mathematical content of:

> Stefan Ruschel and Benoit Huard,
> *Sounding the metabolic orchestra: A delay dynamical systems perspective on the glucose-insulin regulatory response to on-off glucose infusion*,
> `arXiv:2310.02697v1` (`math.DS`, submitted 2023-10-04).

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered when formalizing the compiled manuscript `main.tex` (`arXiv:2310.02697v1`, *Sounding the metabolic orchestra: A delay dynamical systems perspective on the glucose-insulin regulatory response to on-off glucose infusion*, by Stefan Ruschel and Benoit Huard) strictly prior to `\end{document}` (line 491).

Routine formalization conventions — such as explicit positivity guards on concentrations (`0 < G`, `0 < I`) when differentiating real powers `x ^ h`, explicit non-zero period/frequency guards (`T_in ≠ 0`, `0 < ω`) when dividing by `T_in` or `ω`, the short-pulse condition `0 < t_in ≤ T_in / 2` matching the active support of the two-sigmoid product in the periodic forcing formula (Methods, *On-off periodic infusion*), and ignoring `%`-commented source lines — are handled directly in the Lean signatures and are not listed as discrepancies below.

---

### 1. Signs in the Parametric Hopf Delay Formula `\tau_{1,2}(\omega)`

- **Source location**: `main.tex`, `Methods`, Subsection *Critical delay values for oscillatory behavior when infusion rate is constant*, Eq. (4) (`line 394`).
- **Note**: To solve `0 = \chi(i\omega) = -\omega^2 + i\alpha_1\omega + \alpha_0 + \beta_1 e^{-i\omega\tau_1} + \beta_2 e^{-i\omega\tau_2}` (`\omega > 0`) parametrically for `\tau_1` and `\tau_2`, line 394 writes
  $$\tau_{1,2}(\omega) = \frac{1}{\omega}\left(\arctan\left(\frac{\alpha_1\omega}{\omega^2-\alpha_0}\right) + \arccos\left(\frac{\beta_{2,1}^2-\beta_{1,2}^2-(\omega^2-\alpha_0)^2 -\alpha_1^2\omega^2}{2\beta_{1,2}\sqrt{(\omega^2-\alpha_0)^2 +\alpha_1^2\omega^2}}\right)\right).$$
  Writing `R(\omega) = \sqrt{(\omega^2 - \alpha_0)^2 + \alpha_1^2\omega^2}` and `\theta(\omega) = \arccos\bigl((\omega^2 - \alpha_0)/R(\omega)\bigr)` (which equals `\arctan\bigl(\alpha_1\omega / (\omega^2 - \alpha_0)\bigr)` whenever `\omega^2 > \alpha_0`, as holds on the fasting equilibrium), `\chi(i\omega) = 0` is equivalent to `\beta_1 e^{i(\omega\tau_1 - \theta(\omega))} + \beta_2 e^{i(\omega\tau_2 - \theta(\omega))} = R(\omega)`. Two sign discrepancies prevent the printed pair `(\tau_1, \tau_2)` from solving `\chi(i\omega) = 0`:
  1. By the law of cosines on `|R(\omega) - \beta_1 e^{i\phi_1}|^2 = \beta_2^2`, `\cos(\omega\tau_{1,2} - \theta(\omega)) = (\beta_{1,2}^2 + R(\omega)^2 - \beta_{2,1}^2) / (2\beta_{1,2} R(\omega))`, which has the opposite sign from the printed numerator `\beta_{2,1}^2 - \beta_{1,2}^2 - R(\omega)^2`.
  2. From `\beta_1 \sin(\omega\tau_1 - \theta(\omega)) + \beta_2 \sin(\omega\tau_2 - \theta(\omega)) = 0` with `\beta_1, \beta_2 > 0`, the two `\arccos` offsets in `[0, \pi]` must enter with **opposite** signs (`\mp \arccos` and `\pm \arccos`); adding `+ \arccos(\cdots)` in both components makes both sines strictly positive at every interior admissible frequency `|\beta_1 - \beta_2| < R(\omega) < \beta_1 + \beta_2`.
- **Compiling Lean counterexamples** (`Papers/arxiv-2310.02697/LinearizationHopf.lean`):
  - `Papers.arxiv_2310_02697.charQuasiPoly_printedHopf_ne_zero`: proves for all `0 < \omega`, `0 < \alpha_1`, `0 < \beta_1`, `0 < \beta_2` with `\alpha_0 < \omega^2` and `|\beta_1 - \beta_2| < R(\omega) < \beta_1 + \beta_2` that `charQuasiPoly` is nonzero at `(printedHopfTau1, printedHopfTau2)`.
  - `Papers.arxiv_2310_02697.fasting_printedHopf_counterexample`: instantiates this directly on the paper's physiological fasting equilibrium `(fastingGStar, fastingIStar)` at `\omega = (fastingOmegaI + fastingOmegaG) / 2`.
- **Formalized statement**: Implemented in `hopfTau1`, `hopfTau2` (physiological branch `(-, +)`), `hopfTau1Conj`, `hopfTau2Conj` (conjugate branch `(+, -)`), and `hopfCurve`, with exact root verification and complete two-branch characterization proved in `charQuasiPoly_hopfCurve_eq_zero`, `charQuasiPoly_I_mul_eq_zero_iff_branches`, and `fasting_hopfCurve_witness` (`LinearizationHopf.lean`).

---

### 2. Unshifted `-\alpha_0^2` Term in the `\tau_I = 0` Boundary Frequency `\omega_I`

- **Source location**: `main.tex`, `Methods`, lines 406–407.
- **Note**: For the boundary frequency `\omega_I` where `\tau_I(\omega_I) = 0` (`\tau_1 = 0`, `\tau_2 = \tau_G`), lines 406–407 state
  $$\omega_I = \sqrt{\alpha_0 + \beta_1 - \frac{\alpha_1^2}{2} + \sqrt{\left(\alpha_0 + \beta_1 - \frac{\alpha_1^2}{2}\right)^2 + \beta_2^2 - \alpha_0^2}}.$$
  Setting `\tau_1 = 0` in `\chi(i\omega) = 0` gives `(\omega^2 - (\alpha_0 + \beta_1)) + i\alpha_1\omega = \beta_2 e^{i\omega\tau_G}`, whose modulus-squared equation is `(\omega^2 - (\alpha_0 + \beta_1))^2 + \alpha_1^2\omega^2 = \beta_2^2` (consistent with `\omega_I^2 - \alpha_0 - \beta_1` in line 413). Solving this biquadratic replaces `\alpha_0` by `\alpha_0 + \beta_1` in all three occurrences, requiring `-(\alpha_0 + \beta_1)^2` rather than `-\alpha_0^2` under the inner square root. With `-\alpha_0^2`, `|(\omega^2 - \alpha_0 - \beta_1) + i\alpha_1\omega|^2 = \beta_2^2 + \beta_1(2\alpha_0 + \beta_1) > \beta_2^2` whenever `\alpha_0, \beta_1 > 0`, so no real `\tau_G` can satisfy `\chi(i\omega) = 0` at `\tau_I = 0`.
- **Compiling Lean counterexamples** (`Papers/arxiv-2310.02697/LinearizationHopf.lean`):
  - `Papers.arxiv_2310_02697.charQuasiPoly_printedOmegaI_ne_zero` and `Papers.arxiv_2310_02697.fasting_printedOmegaI_counterexample`: prove on the physiological fasting equilibrium `(fastingGStar, fastingIStar)` that for **every** `\tau_G : ℝ`, `charQuasiPoly fastingAlpha1 fastingAlpha0 fastingBeta1 fastingBeta2 0 tauG (Complex.I * fastingPrintedOmegaI) ≠ 0`.
- **Formalized statement**: Replace `-\alpha_0^2` with `-(\alpha_0 + \beta_1)^2` in `omegaI` (`fastingOmegaI`), proved necessary and sufficient for `\tau_I = 0` imaginary roots and matching line 413's `tauGAtOmegaI` in `exists_tauG_charQuasiPoly_tauI_zero_iff`, `charQuasiPoly_tauGAtOmegaI_eq_zero`, and `hopfCurve_at_omegaI` (`LinearizationHopf.lean`).

---

### 3. First-Order Small-`\beta_1` Perturbation Coefficient `\omega_1`

- **Source location**: `main.tex`, `Methods`, line 421.
- **Note**: Expanding `\omega = \omega_0 + \beta_1\omega_1 + \mathcal{O}(\beta_1^2)` in small `\beta_1` for fixed `\tau_I`, line 421 writes the formal expression
  $$\omega_1 = \frac{\omega_0}{\alpha_1 - \alpha_0 + \omega_0^2}\tau_I.$$
  Eliminating `\tau_2` from `\chi(i\omega) = 0` yields the exact implicit relation `(\omega^2 - \alpha_0 - \beta_1\cos(\omega\tau_I))^2 + (\alpha_1\omega - \beta_1\sin(\omega\tau_I))^2 = \beta_2^2`. Implicit differentiation with respect to `\beta_1` at `\beta_1 = 0`, `\omega(0) = \omega_0` gives
  $$\left.\frac{\mathrm{d}\omega}{\mathrm{d}\beta_1}\right|_{\beta_1 = 0} = \frac{(\omega_0^2 - \alpha_0)\cos(\omega_0\tau_I) + \alpha_1\omega_0\sin(\omega_0\tau_I)}{\omega_0\bigl(2(\omega_0^2 - \alpha_0) + \alpha_1^2\bigr)}.$$
  In particular, at `\tau_I = 0` (where `\omega(\beta_1)` equals the closed-form zero-delay-1 frequency `\omega_I(\beta_1)`), the printed expression gives `\omega_1(0) = 0`, whereas `\left.\mathrm{d}\omega / \mathrm{d}\beta_1\right|_{\beta_1=0} = (\omega_0^2 - \alpha_0) / \bigl(\omega_0(2(\omega_0^2 - \alpha_0) + \alpha_1^2)\bigr) > 0` whenever `\omega_0^2 > \alpha_0`; the two expressions likewise differ at the baseline delay `\tau_I = 5` min (`line 376`). Note that the zeroth-order frequency `\omega_0` (`line 419`), the AM-GM inequality `\frac{\omega_0}{\alpha_1 - \alpha_0 + \omega_0^2}\tau_I \le \frac{1}{2\sqrt{\alpha_1 - \alpha_0}}\tau_I` (`line 421`), and the zeroth-order slope-`-1` limit `\tau_I \mapsto \tau_2(\omega_0) - \tau_I` as `\beta_1 \to 0` (`line 430`) all hold as stated.
- **Compiling Lean counterexamples** (`Papers/arxiv-2310.02697/HopfAsymptotics.lean`):
  - `Papers.arxiv_2310_02697.fastingExactOmega1_zero_ne_fastingPrintedOmega1_zero` and `Papers.arxiv_2310_02697.fastingExactOmega1_five_ne_fastingPrintedOmega1_five`: prove on the physiological fasting equilibrium that the true first-order derivative differs from `fastingPrintedOmega1` both at `\tau_I = 0` and at `\tau_I = 5`.
- **Formalized statement**: `exactOmega1` (`fastingExactOmega1`), proved to be the exact derivative at `\beta_1 = 0` of any continuous small-`\beta_1` Hopf frequency branch in `hasDerivAt_isSmallBeta1HopfFreq`, `exists_smallBeta1HopfBranch`, and `hasDerivAt_zeroDelayOmega` (`HopfAsymptotics.lean`), alongside `printedOmega1_le` and `tendsto_perturbedTauG_zeroOrderHopfTauG`.

---

### 4. Sign in `y'(t)` and Phase-vs.-Time Delay Shift in the Appended Oscillator System

- **Source location**: `main.tex`, `Methods`, Subsection *Numerical bifurcation analysis of time-delay systems with periodic infusion*, lines 465–471.
- **Note**: Lines 465–469 append the planar ODE
  $$x'(t) = x - \omega y(t) - x(t)(x(t)^2 + y(t)^2), \qquad y'(t) = -\omega x(t) + y - y(t)(x(t)^2 + y(t)^2),$$
  stating that `(x(t), y(t)) = (\cos(\omega t), \sin(\omega t))` is its stable periodic solution (`line 468`) and that setting `G_{\mathrm{in}}(t) = G_{\max} h(y(t - \sigma_G)) h(y(t - \sigma_G - t_{\mathrm{in}}\omega - \pi))` with `\omega = 2\pi / T_{\mathrm{in}}` reproduces the periodic forcing formula (Methods, *On-off periodic infusion*, `line 469`):
  1. Differentiating `y(t) = \sin(\omega t)` yields `y'(t) = +\omega\cos(\omega t) = +\omega x(t)`, whereas line 466 writes `-\omega x(t)`; at `t = 0`, `y'(0) = \omega \ne -\omega` for every `\omega \ne 0`.
  2. Along `y(\tau) = \sin(\omega\tau)`, `y(t - \sigma_G - t_{\mathrm{in}}\omega - \pi) = \sin(\omega(t - \sigma_G) - t_{\mathrm{in}}\omega^2 - \omega\pi)`, whereas the periodic forcing formula requires `\sin(\omega(t - \sigma_G - t_{\mathrm{in}}) - \pi) = y(t - \sigma_G - t_{\mathrm{in}} - \pi/\omega)` (dividing the phase shift `t_{\mathrm{in}}\omega + \pi` by `\omega` to obtain a time shift).
- **Compiling Lean counterexamples** (`Papers/arxiv-2310.02697/PeriodicInfusion.lean`):
  - `Papers.arxiv_2310_02697.not_isPrintedAppendedOscillatorSol_cos_sin` and `Papers.arxiv_2310_02697.not_isPrintedAppendedOscillatorSol_fig1d`: prove that `(\cos(\omega\cdot), \sin(\omega\cdot))` fails the printed ODE for every `\omega \ne 0` (including `\omega = 2\pi / 60` from Figure 1(d)).
  - `Papers.arxiv_2310_02697.printedAutonomousInfusion_ne_periodicGlucoseInfusion_fig1d`: proves at the Figure 1(d) protocol parameters (`T_{\mathrm{in}} = 60`, `t_{\mathrm{in}} = 30`, `\sigma_G = 0`, `G_{\max} = 1.35`, `k = 100`, `\omega = 2\pi / 60`) and `t = \pi` that `printedAutonomousInfusion` disagrees with `periodicGlucoseInfusion`.
- **Formalized statement**: Replace `-\omega x(t)` by `+\omega x(t)` in `IsRepairedAppendedOscillatorSol` and replace the second delay shift `t_{\mathrm{in}}\omega + \pi` by `t_{\mathrm{in}} + \pi / \omega` in `repairedAutonomousInfusion`, with harmonic limit-cycle solvability, global orbital asymptotic stability (`x(t)^2 + y(t)^2 \to 1` for all `(x_0, y_0) \ne (0, 0)`), and pointwise identity with `periodicGlucoseInfusion` proved in `isRepairedAppendedOscillatorSol_cos_sin`, `global_orbital_stability_repairedOscillator`, `repairedAutonomousInfusion_eq_periodicGlucoseInfusion`, and `isGlucoseInsulinSol_periodic_iff_coupledAutonomous` (`PeriodicInfusion.lean`).

## Source & Attribution

- **Title**: *Sounding the metabolic orchestra: A delay dynamical systems perspective on the glucose-insulin regulatory response to on-off glucose infusion*
- **Author(s)**: Stefan Ruschel, Benoit Huard
- **Copyright**: Copyright © 2023 Stefan Ruschel, Benoit Huard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.02697 (`arXiv:2310.02697`, `arXiv:2310.02697v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations reside inside `namespace Papers.arxiv_2310_02697` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiomatic megatheorems, and zero unproven conjecture hypotheses.

The formalization covers the mathematical definitions, analytical derivations, qualitative bounds, characteristic equations, parametric Hopf bifurcation loci, perturbation asymptotics, and periodic forcing constructions in the compiled source `main.tex` (`lines 1–491`). Numerical time-series integrations (`pydelay`) and numerical bifurcation continuation diagrams (`DDE-BIFTOOL`) displayed in Figures 1–5 (`Results` and `Methods` Subsection 4) are computational experiments rather than mathematical theorems; all underlying delayed differential equations, linearized characteristic quasi-polynomials, analytical Hopf bifurcation curves, forcing protocols, dose-averaging limits, timing-shift invariances, and autonomous continuation embeddings are formalized.

Four algebraic and sign discrepancies in the `Methods` derivations (Eq. (4) on line 394, `\omega_I` on lines 406–407, `\omega_1` on line 421, and the appended autonomous oscillator system on lines 465–471) are documented with compiling Lean counterexamples on the paper's physiological parameter values and sharp amended theorems in `## Formalization Notes`.

## Module Structure

| Source Section (`main.tex`) | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Introduction (`lines 100–117`), Discussion (`lines 323–324`), Methods Subsec. 1 (Eqs. (1)–(2), `lines 353–379`) | [`Model.lean`](Papers/arxiv_2310_02697/Model.lean) | Hill response functions (`hillFn`) and derivatives, pathways `f₁`–`f₅` and physiological specializations (`stdF1`–`stdF5`, `stdD`), two-delay DDE solution predicates (`IsGlucoseInsulinSol`, `IsGlucoseInsulinSolOn`), forward strict positivity invariance and exponential dissipative bounds, unique positive constant-infusion equilibrium (`existsUnique_constantInfusionEquilibrium`), and rigorous enclosure of the fasting equilibrium (`8400 < fastingGStar < 8800`, `67 < fastingIStar < 74`). |
| Results (`lines 150–156`), Methods Subsec. 2 Part 1 (Eqs. (3)–(4), `lines 380–415`) | [`LinearizationHopf.lean`](Papers/arxiv_2310_02697/LinearizationHopf.lean) | Linearized coefficients (`linAlpha1`, `linAlpha0`, `linBeta1`, `linBeta2`) and rigorous fasting inequalities (`fastingAlpha0 < fastingAlpha1`, `fastingAlpha0 + fastingBeta1 < fastingBeta2`), directional linearization of the nonlinear DDE, exponential mode equivalence with `charQuasiPoly ... = 0`, `2πℤ / ω` periodic delay shifts, complete `↔` characterization of imaginary roots via repaired `hopfTau1`, `hopfTau2`, and `hopfCurve`, boundary frequencies `omegaG` and repaired `omegaI` with `tauIAtOmegaG` and `tauGAtOmegaI`, and Discrepancy 1–2 counterexamples. |
| Results (`lines 185–193`), Methods Subsec. 2 Part 2 (`lines 417–431`) | [`HopfAsymptotics.lean`](Papers/arxiv_2310_02697/HopfAsymptotics.lean) | Zeroth-order Hopf frequency `omega0`, total delay `tau2Zero`, and critical line `zeroOrderHopfTauG` of exact slope `-1`, small-`\beta_1` branch existence/uniqueness (`existsUnique_isSmallBeta1HopfFreq`) and convergence `\omega(\beta_1) \to \omega_0` and `\tau_G(\beta_1) \to \tau_2^{(0)} - \tau_I` as `\beta_1 \to 0`, AM-GM upper bound on `printedOmega1`, exact implicit derivative `exactOmega1` (`hasDerivAt_isSmallBeta1HopfFreq`) with Discrepancy 3 counterexamples at `\tau_I = 0` and `\tau_I = 5`, and strict monotonicity of `(G*(G_in), I*(G_in))` with respect to constant `G_in ≥ 0`. |
| Results (`lines 203–288`), Discussion (`lines 301–304`, `320–321`), Methods Subsecs. 3–4 (periodic forcing Eq., `lines 432–472`) | [`PeriodicInfusion.lean`](Papers/arxiv_2310_02697/PeriodicInfusion.lean) | Sigmoidal step `smoothStep k y = Real.sigmoid (k * y)` and pointwise convergence to `infusionHeaviside`, smooth `T_in`-periodic `shotProfile` and `periodicGlucoseInfusion`, square-wave pointwise and period-averaged `k → +∞` convergence to `avgInfusionRate G_max t_in T_in = G_max * t_in / T_in` for `0 < t_in ≤ T_in / 2`, 12-hour (`720`-min) equal-dose pulse comparison (`288` mg/dl), `(p : q)` rational resonance locking period, timing-shift (`\sigma_G`) invariance of periodic solutions and glucose-insulin extrema, Discrepancy 4a–4b counterexamples, global orbital asymptotic stability (`x(t)² + y(t)² → 1`) of the repaired Stuart–Landau oscillator, and exact autonomous DDE continuation equivalence. |

## Physiological Domain Instantiations

All theorems and hypothesis conditions are verified on the paper's actual Sturis–Li–Huard physiological parameter set (`R_m = 210`, `V_i = 11`, `V_g = 10`, `E = 0.2`, `U_b = 72`, `t_i = 100`, `C_3 = 1000`, `R_g = 180`, `U_0 = 40`, `V_p = 3`, `U_m = 940`, `h_1 = 2`, `k_1 = 6000`, `h_2 = 1.8`, `k_2 = 103.5`, `h_4 = 1.5`, `k_4 = 80`, `h_5 = -8.54`, `k_5 = 26.7`, `d = 0.06`):

- `isConstantInfusionEquilibrium_fasting`, `fastingGStar_bounds`, and `fastingIStar_bounds` (`Model.lean`): establish existence, uniqueness, and tight bounds for the positive fasting equilibrium `(fastingGStar, fastingIStar)`.
- `fasting_hopf_param_inequalities` and `fasting_hopfCurve_witness` (`LinearizationHopf.lean`): verify `0 < fastingOmegaI < fastingOmegaG`, joint admissibility across `[fastingOmegaI, fastingOmegaG]`, vanishing of `charQuasiPoly` along `hopfCurve`, and positivity of both physiological delays on `(fastingOmegaI, fastingOmegaG)`.
- `fastingOmega0_param_bounds` (`HopfAsymptotics.lean`) and `clinicalEqualDoseComparison_720` (`PeriodicInfusion.lean`): instantiate the small-`\beta_1` perturbation bounds and the `T_in = 180` min clinical equal-dose comparison (`G_max = 2.4, t_in = 30` vs. `G_max = 1.2, t_in = 60`).
