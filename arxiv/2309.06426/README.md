# Suppression of Lift-Up Effect in the 3D Boussinesq Equations Around a Stably Stratified Couette Flow

Formalization in Lean 4 of the linear stability results in Michele Coti Zelati and Augusto Del Zotto, *"Suppression of lift-up effect in the 3D Boussinesq equations around a stably stratified Couette flow"* (`arXiv:2309.06426`, `2023-09-12`).

## Formalization Notes

All items below refer to the compiled LaTeX source `CZDZ-Linear3DBoussinesq.tex` of Michele Coti Zelati and Augusto Del Zotto, *"Suppression of lift-up effect in the 3D Boussinesq equations around a stably stratified Couette flow"*, `arXiv:2309.06426` (`2023-09-12`). Each discrepancy is accompanied by a formal counterexample on the paper's actual Fourier carriers and a sharp amended theorem in [`Errata.lean`](Papers/arxiv_2309_06426/Errata.lean).

### 1. Cross-Term Sign in the Augmented Energy Functional (`def:pointwise-functional-Couette`, eq. (2.16), line 263)

- **Source statement**: Eq. (2.16) (`def:pointwise-functional-Couette`) defines the pointwise energy functional with a plus sign on the cross-term:
  $$\mathsf{E}(t) = \frac{1}{2}\left[|G(t)|^2 + |\Gamma(t)|^2 + \frac{1}{2\beta}\frac{p'}{|k,l|p^{1/2}}\operatorname{Re}\bigl(G(t)\overline{\Gamma(t)}\bigr)\right].$$
- **Note**: In the symmetrized system eqs. (2.14)–(2.15) (`eq:simQ`–`eq:simT`), the shear-stretching terms carry opposite signs ($+\frac{1}{4}\frac{p'}{p}G$ in eq. (2.14) and $-\frac{1}{4}\frac{p'}{p}\Gamma$ in eq. (2.15)), while the buoyancy coupling is skew-symmetric ($-\beta|k,l|p^{-1/2}\Gamma$ and $+\beta|k,l|p^{-1/2}G$). Differentiating $\operatorname{Re}(G\overline{\Gamma})$ produces $-\beta|k,l|p^{-1/2}(|\Gamma|^2 - |G|^2)$. Thus a **minus** sign in eq. (2.16) cancels the indefinite shear-stretching term $\frac{1}{4}\frac{p'}{p}(|\Gamma|^2 - |G|^2)$ to yield eq. (2.18) (`eq:energqueq`), whereas a plus sign doubles it and violates the energy inequality eq. (2.23) (line 302).
- **Formal verification**:
  - Counterexample: `Papers.«arxiv-2309.06426».erratum_eq213_sign_counterexample` constructs an exact solution of eqs. (2.14)–(2.15) at $(k, \eta, l) = (1, -2, 0)$ with $\beta = 1$ and $\nu = \kappa = 1/100$ for which `paperPointwiseEnergy` has derivative $7/20 > 0$ at $t = 0$ and violates eq. (2.23).
  - Amended statement: `Papers.«arxiv-2309.06426».erratum_eq213_sign_repaired` (and `pointwiseEnergy`, `deriv_pointwiseEnergy_le` in [`NonzeroEnergy.lean`](Papers/arxiv_2309_06426/NonzeroEnergy.lean)) establishes eqs. (2.17)–(2.23) with $-\frac{1}{2\beta}\frac{p'}{|k,l|p^{1/2}}\operatorname{Re}(G\overline{\Gamma})$.

### 2. Total Variation of $p'/(|k,l|p^{1/2})$ (`eq:energyboundP`, eqs. (1.7), (2.24), (2.26), lines 126, 307, 315)

- **Source statement**: From $|p'/(|k,l|p^{1/2})| \le 2$, eq. (2.24) (`eq:energyboundP`) bounds the integrating factor by $\exp\bigl(\frac{1}{2\beta - 1}\bigr)$, leading to $C_\beta = \bigl[\frac{2\beta+1}{2\beta-1}\exp\bigl(\frac{1}{2\beta-1}\bigr)\bigr]^{1/2}$ in eq. (1.7) (`eq:Cbeta`) and eq. (2.26) (`eq:energybound`).
- **Note**: Because $r(s) := p'(s)/(|k,l|p(s)^{1/2})$ is strictly decreasing from $+2$ as $s \to -\infty$ to $-2$ as $s \to +\infty$, its total variation is $\int_{-\infty}^{\infty} |r'(s)|\,\mathrm{d}s = 4$ rather than $2$. Consequently,
  $$\frac{1}{2(2\beta - 1)}\int_0^t \left|\partial_s\!\left(\frac{p'(s)}{|k,l|p(s)^{1/2}}\right)\right|\mathrm{d}s < \frac{4}{2(2\beta - 1)} = \frac{2}{2\beta - 1}.$$
- **Formal verification**:
  - Counterexample: `Papers.«arxiv-2309.06426».erratum_eq223_variation_counterexample` exhibits $k = 1$, $l = 0$, $\eta = 2$, $t = 4$ where $\frac{1}{2(2\beta - 1)}(r(4) - r(0)) = \frac{4}{\sqrt{5}(2\beta - 1)} > \frac{1}{2\beta - 1}$ and `paperBetaConst β < repairedBetaConst β`.
  - Amended statement: `Papers.«arxiv-2309.06426».erratum_eq223_variation_repaired` (and `repairedBetaConst`, `prop_enhancedQT` in [`NonzeroEnergy.lean`](Papers/arxiv_2309_06426/NonzeroEnergy.lean)) establishes Proposition 2.1 (`eq:energenhanced`, eq. (2.19)) and Theorem 1 with $\exp\bigl(\frac{2}{2\beta - 1}\bigr)$.

### 3. $z$-Mean-Free Hypothesis ($l \neq 0$) in Theorem 2 (`thm:noliftup`, eq. (1.11), line 158)

- **Source statement**: Theorem 2 states $\|(u,\theta)_0(t)\|_{L^2} \lesssim_\beta e^{-\min\{\nu,\kappa\}t}\|(u,\theta)_0(0)\|_{H^4}$ for the full $x$-zero-mode system eq. (1.5).
- **Note**: On the $z$-independent sub-sector $(k, l) = (0, 0)$, the system eq. (3.1) decouples into 1D heat equations $\partial_t u^1_{0,0} = -\nu \eta^2 u^1_{0,0}$, $\partial_t u^2_{0,0} = 0$, $\partial_t u^3_{0,0} = -\nu \eta^2 u^3_{0,0}$, $\partial_t \theta_{0,0} = -\kappa \eta^2 \theta_{0,0}$ (`zeroModeHeatSolution`). Because $|\eta, 0|^2 = \eta^2$ vanishes as $\eta \to 0$, $x$- and $z$-independent shear modes ($u^1_{0,0}$) decay algebraically in $L^2(\mathbb{R}_y)$ rather than exponentially as $e^{-\min\{\nu,\kappa\}t}$. Theorem 2 applies to the $z$-mean-free streak modes $u_{0,\neq z}, \theta_{0,\neq z}$ ($l \neq 0$), where $|\eta, l|^2 = \eta^2 + l^2 \ge 1$.
- **Formal verification**:
  - Counterexample: `Papers.«arxiv-2309.06426».erratum_thm2_l_zero_counterexample` constructs an exact solution at $(k, l) = (0, 0)$ (`zeroModeHeatSolution`) violating uniform exponential decay at rate $\min\{\nu,\kappa\}$ at $\eta = 0$.
  - Amended statement: `Papers.«arxiv-2309.06426».erratum_thm2_l_zero_repaired` (and `thm_noliftup` in [`StreakBounds.lean`](Papers/arxiv_2309_06426/StreakBounds.lean)) establishes eq. (1.11) for $z$-mean-free streak modes ($l \neq 0$).

### 4. $(\nu, \kappa)$-Dependence in the Theorem 2 Prefactor (`thm:noliftup`, eqs. (1.11)–(1.12), lines 158–164)

- **Source statement**: Theorem 2 states a $(\nu, \kappa)$-independent prefactor $O_\beta(1)$ in eq. (1.11) and $O(1/\beta)$ in eq. (1.12) (`\|u^1_0(t)\|_{L^2} \lesssim e^{-\min\{\nu,\kappa\}t}[\|u^1_0(0)\|_{H^4} + \frac{1}{\beta}(\|u^2_0(0)\|_{H^4} + \|\theta_0(0)\|_{H^4})]$).
- **Note**: In the propagator estimate `eq:stimecoshsinh2` (line 573), the upper-right entry $\mathfrak{m}_{11}(t)$ carries the factor $\frac{\nu - \kappa}{\mathfrak{b}^2}|\eta, l|^2$, where $\mathfrak{b} = \beta|l|/|\eta, l|$. Bounding $e^{\min\{\nu,\kappa\}|\eta,l|^2 t}\|\mathfrak{m}_{11}(t)\|$ yields $\frac{4|\nu - \kappa||\eta, l|^4}{\beta^2 l^2} + \frac{2|\eta, l|}{\beta|l|}$ (`streakM_entries_bound`), which scales as $\frac{4|\nu - \kappa|}{\beta^2} + \frac{2}{\beta}$ rather than being $(\nu, \kappa)$-independent of order $O(1/\beta)$ when $\kappa \gg \nu$ or $\beta \ll 1$.
- **Formal verification**:
  - `Papers.«arxiv-2309.06426».thm_noliftup_u1` and `Papers.«arxiv-2309.06426».thm_noliftup` (as well as `erratum_thm2_l_zero_repaired` in [`Errata.lean`](Papers/arxiv_2309_06426/Errata.lean)) use the explicit $(\beta, \nu, \kappa)$-dependent prefactor `streakNoLiftUpConst β ν κ = √3 * (9 + (4|ν - κ|/β^2 + 2/β) + 4/β)`.

## Source & Attribution

- **Title**: *Suppression of lift-up effect in the 3D Boussinesq equations around a stably stratified Couette flow*
- **Author(s)**: Michele Coti Zelati, Augusto Del Zotto
- **Copyright**: Copyright © 2023 Michele Coti Zelati, Augusto Del Zotto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.06426v1 (`arXiv:2309.06426v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and proofs in this formalization are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

- **Physical and Fourier carriers**: The spatial channel $\mathbb{T} \times \mathbb{R} \times \mathbb{T}$ is modeled using `AddCircle (2 * Real.pi)` for the periodic directions $(x, z)$ and `ℝ` for the vertical shear coordinate $y$. Streamwise streak projections (`xZeroMode`, `xNonzeroMode`), Fourier mode integrals (`fourierMode`), moving-frame coordinates (`toMovingFrame`, `fromMovingFrame`), and $y$-translation invariance are formalized directly on these carriers.
- **Fourier-side evolution systems**: The linearized 3D Boussinesq equations around the stably stratified Couette background $(y, 0, 0)$ with stratification parameter $\beta > 0$, viscosity $\nu > 0$, and thermal diffusivity $\kappa > 0$ are formulated on the Fourier coefficients via `IsNonzeroFourierSol` ($k \neq 0$) and `IsZeroFourierSol` ($k = 0$), rather than via a classical PDE-to-Fourier equivalence theorem.
- **Main results formalized**:
  - **Theorem 1 (`thm:enhancelin`)**: Linear enhanced dissipation at rate $\lambda_{\nu,\kappa}$ on time-scales $O(\min\{\nu,\kappa\}^{-1/3})$ for nonzero streamwise modes ($k \neq 0$) in $L^2$, with algebraic inviscid-damping weights $\langle t \rangle^{3/2}$ on $u^2_{\neq}$ and $\langle t \rangle^{1/2}$ on $\theta_{\neq}$ (`thm_enhancelin`), proved via the symmetrized energy functional (`pointwiseEnergy`), Proposition 2.1 (`prop_enhancedQT`), and Proposition 2.2 (`prop_enhancedu1u3_U1`, `prop_enhancedu1u3_U3`).
  - **Theorem 2 (`thm:noliftup`)**: Suppression of the lift-up effect on $z$-mean-free streamwise streaks ($k = 0$, $l \neq 0$) with exponential decay $e^{-\min\{\nu,\kappa\}t}$ (`thm_noliftup` with prefactor `streakNoLiftUpConst β ν κ`, and `thm_noliftup_u1` with explicit prefactor $\frac{4|\nu-\kappa|}{\beta^2} + \frac{2}{\beta}$ on $\|u^2_{0,\neq z}(0)\|_{H^4}$; see Formalization Notes item 4), proved via the explicit branch-free matrix exponential (`streakRescaledSolution`) and propagator entry bounds (`streakM_entries_bound`).
  - **Inviscid lift-up & $l = 0$ streak dynamics**: Exact linear algebraic growth $u^1_0(t) = u^1_0(0) - t u^2_0(0)$ in the unstratified inviscid regime (`liftUpStreakSolution`, `isZeroFourierSol_liftUpStreakSolution`) and exact decoupled 1D heat evolution at $(k, l) = (0, 0)$ (`zeroModeHeatSolution`, `isZeroFourierSol_zeroModeHeatSolution`).
  - **Formalization notes counterexamples and adjusted formulations**: Formal disproofs on genuine paper carriers and sharp amended theorems for three minor constant/hypothesis discrepancies documented in `## Formalization Notes` (`Errata.lean`).

## Module Map

| Source section (`CZDZ-Linear3DBoussinesq.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1.1–1.2, Section 2.1 (`eq:3DBoussinesqLin`, `eq:steadystate`, `eq:k=0mode`, `eq:Cbeta`–`eq:lambdarate`) | [`Defs.lean`](Papers/arxiv_2309_06426/Defs.lean) | `Torus2Pi`, `Domain3D`, `xZeroMode`, `xNonzeroMode`, `fourierMode`, `toMovingFrame`, `movingSymbol`, `enhancedRate`, `IsNonzeroFourierSol`, `IsZeroFourierSol` |
| Section 1.1, Section 3 (`eq:liftupsol`, `eq:k=0modeFou`) | [`FourierBridge.lean`](Papers/arxiv_2309_06426/FourierBridge.lean) | `xZeroMode_xZeroMode`, `xZeroMode_xNonzeroMode`, `fourierMode_xZeroMode_of_ne_zero`, `fourierMode_xNonzeroMode_zero`, `fourierMode_toMovingFrame`, `integral_norm_sq_shift_y`, `liftUpStreakSolution` |
| Section 2.2–2.3 (`eq:SimVar`, `def:pointwise-functional-Couette`, `prop:enhancedQT`) | [`NonzeroEnergy.lean`](Papers/arxiv_2309_06426/NonzeroEnergy.lean) | `symG`, `symGamma`, `symbolAngleRatio`, `pointwiseEnergy`, `pointwiseEnergy_coercive`, `deriv_pointwiseEnergy_le`, `movingSymbolIntegral_ge`, `prop_enhancedQT` |
| Section 2.4 (`eq:intp34`, `prop:enhancedu1u3`) | [`NonzeroModes.lean`](Papers/arxiv_2309_06426/NonzeroModes.lean) | `movingSymbolRpowMajorant`, `prop_enhancedu1u3_U1`, `prop_enhancedu1u3_U3` |
| Section 1.2, Section 2.3–2.4 (`lines 319–340`, `392–400`, `thm:enhancelin`) | [`NonzeroMain.lean`](Papers/arxiv_2309_06426/NonzeroMain.lean) | `pointwise_U1_sq_le`, `pointwise_U2_sq_le`, `pointwise_U3_sq_le`, `pointwise_Theta_sq_le`, `thm_enhancelin` |
| Section 3 (`eq:SimVarZero`–`eq:expMt`, `eq:solutionZero`) | [`ZeroModes.lean`](Papers/arxiv_2309_06426/ZeroModes.lean) | `zeroModeHeatSolution`, `eq_zeroModeHeatSolution_of_u2_zero`, `streakRescaled`, `hasDerivAt_streakRescaled`, `streakCos`, `streakSinc`, `streakRescaledSolution`, `eq_streakRescaledSolution_of_ode` |
| Section 1.2, Section 3.1 (`eq:stimecoshsinh1`–`eq:stimecoshsinh2`, `thm:noliftup`) | [`StreakBounds.lean`](Papers/arxiv_2309_06426/StreakBounds.lean) | `streakM_entries_bound`, `streak_mode_pointwise_bounds`, `thm_noliftup_u1`, `thm_noliftup` |
| Section 1.2, Section 2.3, Section 3.1 (formalization notes counterexamples & repairs) | [`Errata.lean`](Papers/arxiv_2309_06426/Errata.lean) | `erratum_eq213_sign_counterexample`, `erratum_eq213_sign_repaired`, `erratum_eq223_variation_counterexample`, `erratum_eq223_variation_repaired`, `erratum_thm2_l_zero_counterexample`, `erratum_thm2_l_zero_repaired` |
| Umbrella re-export | [`../arxiv-2309.06426.lean`](Papers/arxiv_2309_06426/) | Publicly imports all eight modules above |
