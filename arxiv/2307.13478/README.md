# Analytic Characterization of Stability Islands on Two Point Vortex Systems (`arXiv:2307.13478v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During the formalization of Gil M. Marques, Sílvio Gama, and Fernando L. Pereira, *"Analytic characterization of stability islands on two point vortex systems"*, `arXiv:2307.13478v1` (`RSPA_Author_tex.tex`), four local formula discrepancies were identified in the compiled preprint text. Each discrepancy is accompanied by a compiling counterexample on genuine parameter values in [`ErrataCounterexamples.lean`](Papers/arxiv_2307_13478/ErrataCounterexamples.lean) and its corrected counterpart in the main modules.

---

### 1. Planar Stream Function Prefactor (Section 1, Eq. (2))

- **Source location**: Section 1, Eq. (2) (`arXiv:2307.13478v1`).
- **Printed expression**:
  $$\psi(z, t) = -\frac{1}{4\pi}\sum_{\alpha=1}^{n} \Gamma_{\alpha}\log\lvert z - z_{\alpha}(t)\rvert,$$
  followed by $\dot{x} = \frac{\partial \psi}{\partial y}$, $\dot{y} = -\frac{\partial \psi}{\partial x}$, and $\dot{z}^* = 2i\frac{\partial \psi}{\partial z}$ with $\dot{z}^* = \frac{1}{2\pi i}\sum_{\alpha=1}^n \frac{\Gamma_\alpha}{z - z_\alpha}$ (Eq. (3)).
- **Note**: Because $\log\lvert z - z_\alpha\rvert = \frac{1}{2}\log\lvert z - z_\alpha\rvert^2$, the prefactor in front of $\log\lvert z - z_\alpha\rvert$ is $-\frac{1}{2\pi}$ (equivalently $-\frac{1}{4\pi}\log\lvert z - z_\alpha\rvert^2$, which matches the authors' subsequent rescaled stream function $\psi(x, y) = -\frac{1}{2}[\log(x^2 + (y - \frac{1}{2})^2) - \log(x^2 + (y + \frac{1}{2})^2) + 2y]$ in Section 2.1, Eq. (12)). With $-\frac{1}{4\pi}\log\lvert z - z_\alpha\rvert$, the partial derivatives $\partial_y \psi$ and $-\partial_x \psi$ yield half of the velocity field in Eq. (3).
- **Counterexample**: `erratum_printedStreamFunction_im_deriv` and `erratum_printedStreamFunction_re_deriv` in [`ErrataCounterexamples.lean`](Papers/arxiv_2307_13478/ErrataCounterexamples.lean) evaluate `printedStreamFunction` for $n = 1$, $\Gamma_1 = 2\pi$, $z_1 = 0$, proving $\frac{\partial \psi_{\mathrm{print}}}{\partial y}(0, 1) = -\frac{1}{2} \neq -1 = \dot{x}(0, 1)$ and $\frac{\partial \psi_{\mathrm{print}}}{\partial x}(1, 0) = -\frac{1}{2} \neq -1 = -\dot{y}(1, 0)$.
- **Corrected formalization**: `vortexStreamFunction`, `hasDerivAt_vortexStreamFunction_re`, `hasDerivAt_vortexStreamFunction_im`, and `passiveConjugateVelocity_eq_two_mul_I_mul_wirtinger` in [`PointVortexSystem.lean`](Papers/arxiv_2307_13478/PointVortexSystem.lean).

---

### 2. Sign of the Third Term in $DF_{21}(x, y)$ for $\Gamma_1 + \Gamma_2 = 0$ (Section 2.1, Eq. (10))

- **Source location**: Section 2.1, Eq. (10) (`arXiv:2307.13478v1`).
- **Printed expression**:
  $$DF(x, y)_{21} = -\frac{1}{\ell_+} + \frac{1}{\ell_-} - \frac{2x^2}{\ell_+^2} - \frac{2x^2}{\ell_-^2},$$
  where $\dot{y} = \frac{x}{\ell_-} - \frac{x}{\ell_+}$, $\ell_+(x, y) = x^2 + (y + \frac{1}{2})^2$, and $\ell_-(x, y) = x^2 + (y - \frac{1}{2})^2$.
- **Note**: Differentiating $-\frac{x}{\ell_+}$ with respect to $x$ gives $-\frac{1}{\ell_+} + \frac{2x^2}{\ell_+^2}$, so the third term carries a $+$ sign rather than a $-$ sign:
  $$DF(x, y)_{21} = -\frac{1}{\ell_+} + \frac{1}{\ell_-} + \frac{2x^2}{\ell_+^2} - \frac{2x^2}{\ell_-^2}.$$
  At the stagnation points $(\pm\frac{\sqrt{3}}{2}, 0)$, where $\ell_+ = \ell_- = 1$ and $x^2 = \frac{3}{4}$, the corrected expression evaluates to $0$ (agreeing with the authors' own diagonal matrix in Eq. (11)), whereas the printed expression evaluates to $-3$.
- **Counterexample**: `erratum_printedZeroSumJacobian_saddle_pos` in [`ErrataCounterexamples.lean`](Papers/arxiv_2307_13478/ErrataCounterexamples.lean) proves `printedZeroSumJacobian (√3 / 2) 0 1 0 = -3 ≠ 0`.
- **Corrected formalization**: `zeroSumJacobian`, `hasFDerivAt_zeroSumField`, `zeroSumJacobian_saddle_pos`, and `zeroSumJacobian_saddle_neg` in [`ZeroCirculation.lean`](Papers/arxiv_2307_13478/ZeroCirculation.lean).

---

### 3. Exponent Sign in the Co-Rotating Coordinate Transformation (Section 2.2, before Eq. (22))

- **Source location**: Section 2.2, inline co-rotating coordinate transformation before Eq. (22) (`arXiv:2307.13478v1`).
- **Printed expression**:
  $$w = \left(\frac{z - C_{\mathrm{vort}}}{d}\right) e^{i\theta t}.$$
- **Note**: Because the vortices rotate counterclockwise with angle $+i\theta t$ ($z_1(t) = C_{\mathrm{vort}} + (1 - \gamma) d e^{i\theta t}$ and $z_2(t) = C_{\mathrm{vort}} - \gamma d e^{i\theta t}$ in Eq. (20)), freezing the vortices at $w_1(t) = 1 - \gamma$ and $w_2(t) = -\gamma$ and obtaining the authors' own conjugate derivative formula $\dot{w}^* = \frac{\dot{z}^*}{d^*} e^{i\theta t} + i\theta w^*$ and autonomous ODE in Eq. (22) require the inverse rotation factor $e^{-i\theta t}$:
  $$w = \left(\frac{z - C_{\mathrm{vort}}}{d}\right) e^{-i\theta t}.$$
  With $+i\theta t$, $w_1(t) = (1 - \gamma) e^{2i\theta t}$ rotates at angular velocity $2\theta$.
- **Counterexample**: `erratum_corotating_vortex₁_ode` and `erratum_printedCorotatingCoord_not_stationary` in [`ErrataCounterexamples.lean`](Papers/arxiv_2307_13478/ErrataCounterexamples.lean) verify that for $\Gamma_1 = \Gamma_2 = \pi$, $z_{1,0} = 1$, $z_{2,0} = -1$ ($C_{\mathrm{vort}} = 0$, $d = 2$, $\theta = 1/4$), $z_1(t) = e^{it/4}$ solves Eq. (1) while `printedCorotatingCoord` maps $z_1(0) = 1$ to $1/2$ and $z_1(\pi / (2\theta)) = i$ to $-1/2 \neq 1/2$.
- **Corrected formalization**: `nonzeroSumCorotatingCoord`, `nonzeroSumCorotatingCoord_vortex₁`, `nonzeroSumCorotatingCoord_vortex₂`, and `hasDerivAt_nonzeroSumCorotatingCoord` in [`NonzeroCirculation.lean`](Papers/arxiv_2307_13478/NonzeroCirculation.lean).

---

### 4. Denominator of the Second Term in $DF_{22}(x, y)$ for $\Gamma_1 + \Gamma_2 \neq 0$ (Section 2.2, Eq. (32))

- **Source location**: Section 2.2, Eq. (32) (`arXiv:2307.13478v1`).
- **Printed expression**:
  $$DF(x, y)_{22} = -\frac{2(1 - \gamma)(x + \gamma)y}{\ell_+^2} - \frac{2\gamma(x - (1 - \gamma))y}{\ell_+^2},$$
  where $\ell_+(x, y) = (x + \gamma)^2 + y^2$ and $\ell_-(x, y) = (x - (1 - \gamma))^2 + y^2$.
- **Note**: Differentiating $\dot{y} = \frac{(x - (1 - \gamma))\gamma}{\ell_-} + \frac{(1 - \gamma)(x + \gamma)}{\ell_+} - x$ (Eq. (31)) with respect to $y$ gives $\ell_-^2$ in the denominator of the second term:
  $$DF(x, y)_{22} = -\frac{2(1 - \gamma)(x + \gamma)y}{\ell_+^2} - \frac{2\gamma(x - (1 - \gamma))y}{\ell_-^2},$$
  which also restores divergence-freeness $\mathrm{tr}\,DF(x, y) = 0$ everywhere. (Along the collinear axis $y = 0$ and on the equilateral locus $\ell_+ = \ell_- = 1$ at $p_{3,4}$, both terms vanish or have equal denominators, so Theorem 1 and Table 2 are unaffected.)
- **Counterexample**: `erratum_printedNonzeroSumJacobian_fderiv` and `erratum_printedNonzeroSumJacobian_trace` in [`ErrataCounterexamples.lean`](Papers/arxiv_2307_13478/ErrataCounterexamples.lean) show that at $\gamma = 1/2$ and $(x, y) = (1, 1)$, `printedNonzeroSumJacobian (1 / 2) 1 1 1 1 = -32/169`, whereas $\frac{\partial \dot{y}}{\partial y}(1, 1) = -1952/4225$ and $\mathrm{tr}\,DF_{\mathrm{print}}(1, 1) = 1152/4225 \neq 0$.
- **Corrected formalization**: `nonzeroSumJacobian`, `hasFDerivAt_nonzeroSumField`, and `nonzeroSumJacobian_trace` in [`NonzeroCirculationStability.lean`](Papers/arxiv_2307_13478/NonzeroCirculationStability.lean).

## Source & Attribution

- **Title**: *Analytic characterization of stability islands on two point vortex systems*
- **Author(s)**: Gil M. Marques, Sílvio Gama, Fernando L. Pereira
- **Copyright**: Copyright © 2023 Gil M. Marques, Sílvio Gama, Fernando L. Pereira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.13478 (`arXiv:2307.13478v1`); arXiv nlin.CD (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the analytical results of Gil M. Marques, Sílvio Gama, and Fernando L. Pereira, *"Analytic characterization of stability islands on two point vortex systems"* (`arXiv:2307.13478v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Planar $n$-vortex dynamics and stream functions (Section 1)**: equations of motion for $n$ point vortices (Eq. (1)), stream function (Eq. (2)), passive particle advection (Eq. (3)), Cauchy–Riemann and complex Wirtinger stream-function relations $\dot{z}^* = 2i\,\partial\psi/\partial z$, and $n = 2$ center-of-vorticity conservation.
- **Zero total circulation regime $\Gamma_1 + \Gamma_2 = 0$ (Section 2.1)**: parallel translating vortex trajectories (Eq. (4)), co-moving frame reduction (Eq. (6)), stagnation points $w = \pm\sqrt{3}/2$, invariant real-axis ODE (Eq. (7)), its logarithmic integral invariant (Eq. (8)), and $t \to +\infty$ trajectory asymptotics, rescaled 2D vector field (Eq. (9)), Jacobian $DF(x, y)$ (Eq. (10)) and saddle hyperbolicity (Eq. (11)), time-independent stream functions $\psi$ (Eq. (12)) and $\widetilde{\psi} = e^{-2\psi}$ (Eq. (13)), trajectory conservation, horizontal drift bound $\dot{x} < 0 < 1$ for $\lvert y\rvert > 1/2$, implicit separatrix equation (Eq. (14)), four-fold symmetry, quadrant profile $x^2(y) = -y^2 + y\coth y - \frac{1}{4}$, unique positive apex $\widetilde{y} \in (1.04362, 1.04363)$, and exact integral expressions and certified 3-decimal-place numerical enclosures for the island area $A d^2$ ($1.4245 < A < 1.4255$, $A \approx 1.425$, Eq. (16)), quadrant arc length $L$ ($1.5055 < L < 1.5065$, $L \approx 1.506$), and perimeter $(2L + \sqrt{3}) d$ ($4.7435 < 2L + \sqrt{3} < 4.7445$, perimeter $\approx 4.744\,d$, Eq. (17)) summarized in Table 1.
- **Nonzero total circulation regime $\Gamma_1 + \Gamma_2 \neq 0$ (Section 2.2)**: center of vorticity $C_{\mathrm{vort}}$ (Eq. (18)), angular velocity $\theta$ (Eq. (19)), circulation ratio $\gamma = \frac{\Gamma_1}{\Gamma_1 + \Gamma_2}$, circular vortex trajectories (Eq. (20)), co-rotating frame reduction (Eq. (22)), stagnation-point classification into off-axis equilateral points $p_{3,4} = (\frac{1 - 2\gamma}{2}, \pm\frac{\sqrt{3}}{2})$ (Eq. (25)) and collinear roots of the cubic (Eq. (26)) with discriminant $\Delta$ (Eq. (27)), trigonometric closed-form roots (Eq. (29)) for $\gamma \in (0, 1)$, unique hyperbolic root (Eq. (30)) for $\gamma \in \mathbb{R} \setminus [0, 1]$, Jacobian $DF(x, y)$ (Eq. (32)), **Theorem 1**, complete linear stability classification in Table 2, time-independent stream function $\psi$ (Eq. (40)) and modified stream function $\widetilde{\psi}$ (Eq. (41)), trajectory conservation, symmetric $\gamma = 1/2$ Cassini-oval form, and separatrix level values at $p_{3,4}$.
- **Asymptotic limit $\gamma \to \pm\infty$ (Section 3)**: convergence of the time-rescaled co-rotating vector field and renormalized modified stream function under midpoint centering $X = x - (\frac{1}{2} - \gamma)$ to the $90^\circ$-rotated zero-total-circulation system.

The numerical values reported in Table 1 ($A \approx 1.425$, $2L + \sqrt{3} \approx 4.744$; given to 14 digits in Eqs. (16)–(17) as $1.42505829613753 \pm 5\times 10^{-14}$ and $1.50587929704238 \pm 5\times 10^{-14}$) are formally certified to 3-decimal-place precision via exact integral definitions and rigorous interval-quadrature enclosures (`zeroSumIslandApex_bounds`, `zeroSumIslandAreaCoeff_bounds`, `zeroSumIslandArcLength_bounds`, and `zeroSumIslandPerimeterCoeff_bounds`), while numerical parameter plots in Figure 5 are omitted. Four printed formula discrepancies in `RSPA_Author_tex.tex` are documented with compiling counterexamples in `## Formalization Notes`.

## Module Overview

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| [`PointVortexSystem.lean`](Papers/arxiv_2307_13478/PointVortexSystem.lean) | Section 1 (Eqs. (1)–(3)) | Vortex and passive particle conjugate velocities, stream function, Wirtinger/Cauchy–Riemann identities, $n = 2$ linear impulse conservation |
| [`ZeroCirculation.lean`](Papers/arxiv_2307_13478/ZeroCirculation.lean) | Section 2.1 (Eqs. (4)–(13)) | Parallel translating trajectories, co-moving frame, stagnation points $\pm\sqrt{3}/2$, real-axis integral invariant, 2D vector field, Jacobian $DF$, saddle linearization, stream functions $\psi, \widetilde{\psi}$, drift bound |
| [`ZeroCirculationIslandData.lean`](Papers/arxiv_2307_13478/ZeroCirculationIslandData.lean) | Section 2.1 (Table 1 helper) | Rational dyadic/decimal node table (`qNode 0`–`48`), segment table (`qSeg 0`–`47`), and kernel-checked integer inequalities for Table 1 quadrature |
| [`ZeroCirculationQuadrature.lean`](Papers/arxiv_2307_13478/ZeroCirculationQuadrature.lean) | Section 2.1 (Table 1 helper) | Concave/convex trapezoid quadrature bounds, Taylor bounds for `Real.exp`, and certified interval area reduction |
| [`ZeroCirculationArcQuadrature.lean`](Papers/arxiv_2307_13478/ZeroCirculationArcQuadrature.lean) | Section 2.1 (Table 1 helper) | Secant arc-length upper bounds, chord lower bounds, per-node profile/slope bounds, and certified arc-length/perimeter reduction |
| [`ZeroCirculationIslands.lean`](Papers/arxiv_2307_13478/ZeroCirculationIslands.lean) | Section 2.1 (Eqs. (14)–(17), Table 1) | Real-axis $t \to +\infty$ asymptotics, separatrix curve, quadrant profile $x^2(y)$, unique apex $\widetilde{y} \in (1.04362, 1.04363)$, area $A d^2$ and perimeter $(2L + \sqrt{3}) d$ integrals and certified enclosures |
| [`NonzeroCirculation.lean`](Papers/arxiv_2307_13478/NonzeroCirculation.lean) | Section 2.2 (Eqs. (18)–(30)) | Center of vorticity, $\theta$, $\gamma$, rotating vortex trajectories, co-rotating frame, stagnation equations, off-axis points $p_{3,4}$, cubic discriminant $\Delta$, trigonometric and hyperbolic closed-form roots |
| [`NonzeroCirculationStability.lean`](Papers/arxiv_2307_13478/NonzeroCirculationStability.lean) | Section 2.2 (Eqs. (31)–(39), Theorem 1, Table 2) | Rescaled 2D field, Jacobian $DF$, Fréchet derivative, divergence-freeness, off-axis determinant $3\gamma(1 - \gamma)$, collinear stability sign (**Theorem 1**), full Table 2 classification |
| [`NonzeroCirculationStream.lean`](Papers/arxiv_2307_13478/NonzeroCirculationStream.lean) | Sections 2.2 & 3 (Eqs. (40)–(41)) | Stream functions $\psi, \widetilde{\psi}$, trajectory conservation, $\gamma = 1/2$ Cassini-oval form, separatrix level $e^{-(1 - \gamma + \gamma^2)}$, $\gamma \to \pm\infty$ asymptotic reduction |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2307_13478/ErrataCounterexamples.lean) | Section 1 Eq. (2); Section 2.1 Eq. (10); Section 2.2 before Eq. (22) & Eq. (32) | Compiling counterexamples to four typographical formula discrepancies in the source preprint |
