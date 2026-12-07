# Oscillating Shock Profiles in Relativistic Fluid Dynamics (`arXiv:2301.11743v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Valentin Pellhammer, *Oscillating Shock Profiles in Relativistic Fluid
Dynamics* (`arXiv:2301.11743v1`, `OscillatingShocks.tex`, lines
1–462), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Oscillating Shock Profiles in Relativistic Fluid Dynamics*
- **Author(s)**: Valentin Pellhammer
- **Copyright**: Copyright © 2023 Valentin Pellhammer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11743 (`arXiv:2301.11743v1`); DOI: https://doi.org/10.1007/978-3-031-55260-1_26; arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All compiled definitions, lemmas, and theorems of `arXiv:2301.11743v1` are formalized inside
`namespace Papers.arxiv_2301_11743` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with two typographical misprints in `\eqref{defEps}` (`OscillatingShocks.tex`,
line 204) and Lemma 1 (, line 166) documented, refuted via explicit
counterexamples, and repaired in [Formalization Notes](#formalization-notes):

1. **4D BDN Relativistic Radiation Fluid, Standing-Shock Reduction & Euler Hyperbolicity (`RelativisticModel.lean`)**:
   - Constructs the 4D pure-radiation ideal energy-momentum tensor $T^{\alpha\beta}$ and the
     Bemfica–Disconzi–Noronha (BDN) dissipation tensor
     $B^{\alpha\beta\gamma\delta} = \eta B_{\mathrm{visc}} - \mu B_1 - \nu B_2$ on the Minkowski
     metric $g^{\alpha\beta} = \mathrm{diag}(-1, 1, 1, 1)$ (`TauCeti.minkowskiDual 3`, `idealEMT4`,
     `dissipationTensor4`).
   - Characterizes subluminality `\eqref{luminal}` (`IsSubluminalBDN`) and sharp causality
     `\eqref{sharpCausal}` (`IsSharplyCausalBDN`, `isSharplyCausalBDN_iff`,
     `defEps_counterexample`), derives the exact planar standing-shock ODE reduction
     $B^\#(\psi, \varepsilon) \psi' = F(\psi, q)$ (`lowered_normalFlux4_embedPlanar4_eq`,
     `dissipationTensor4_embedPlanar4_eq`), computes the Fréchet derivative `hasFDerivAt_fluxVec`,
     and proves strict hyperbolicity of the 1D pure-radiation Euler system
     (`hasFDerivAt_eulerConservedVec`, `eulerCharSpeedMinus_lt_eulerCharSpeedPlus`,
     `det_linMatA_sub_smul_eulerTimeMatA0`).

2. **Lax-Shock Equilibria, Symmetries & Linear/Nonlinear Stability (`ShockEquilibria.lean`)**:
   - Proves **Lemma 1** (, `restPointSet_nontrivial_iff`,
     `lemmaRestPoints_full`, `fluxVec_eq_zero_iff_normalized`): sharp unnormalized equilibrium
     classification ($q^1 > 0$ and $(q^1)^2 < (q^0)^2 < \frac{4}{3}(q^1)^2$, refuting the printed
     $\frac{2}{\sqrt{3}}(q^1)^2$ bound in `lemmaRestPoints_bound_counterexample`), exact
     two-element rest-point set $\{\psi_{\mathrm{sup}}, \psi_{\mathrm{sub}}\}$, reflection and
     scaling symmetries (`reflectPlanar`, `fluxVec_reflectPlanar_eq_zero_iff`,
     `fluxVec_smul_eq_zero_iff`), and standing Lax-shock characteristic inequalities for both
     right-moving ($q^0 > 0$, 1-shock) and left-moving ($q^0 < 0$, 2-shock) flows.
   - Proves **Lemma 2** (, `psiMinus_saddle_det`,
     `psiMinus_hyperbolic_saddle`, `psiPlus_attractor_det_and_trace`,
     `psiPlus_isLocallyAsymptoticallyStable`): for all $\varepsilon \in (0, 1]$ and
     $\tilde{q} \in (3/4, 1)$, $\psi_-(\tilde{q})$ is a hyperbolic saddle ($\det < 0$, real
     eigenvalues $\lambda_1 < 0 < \lambda_2$, and nonlinear Lyapunov instability
     `¬ ODE.IsLyapunovStable`) and $\psi_+(\tilde{q})$ is an attractor ($\det > 0$,
     $\mathrm{tr} < 0$, all eigenvalues in the open left half-plane, and nonlinear local asymptotic
     stability `ODE.IsLocallyAsymptoticallyStable`).

3. **Linearization Discriminant & Cubic Root Localization (`LinearizationDiscriminant.lean`)**:
   - Factors the characteristic discriminant $D(\psi, \varepsilon) = \mathrm{tr}(M)^2 - 4\det(M)$
     of the scaled linearization $M(\psi, \varepsilon) = B^\#(\psi, \varepsilon)^{-1} A(\psi)$ (and
     its unscaled counterpart) in terms of the cubic polynomial
     $P(v^2, \varepsilon) = a_3(\varepsilon) v^6 + a_2(\varepsilon) v^4 + a_1(\varepsilon) v^2 +
     a_0(\varepsilon)$ (`linDiscriminant_lt_zero_iff`, `unscaled_linDiscriminant_lt_zero_iff`,
     `unscaled_linDiscriminant_gt_zero_iff`).
   - Proves **Lemma 3** (, `discPoly_root_locations`, `epsHat_approx`):
     positivity of the cubic discriminant on $(0, 1]$, continuity of the three ordered real roots
     $w_1(\varepsilon) < w_2(\varepsilon) \le w_3(\varepsilon)$ on $[0, 1]$, endpoint values at
     $\varepsilon \in \{0, \hat{\varepsilon}, 1\}$, numerical bracket
     $\hat{\varepsilon} \in (0.7102, 0.7104)$, and interval localization $w_1(\varepsilon) < 0$,
     $w_2(\varepsilon) \in (1/8, 1/2)$ on $(0, \hat{\varepsilon})$,
     $w_2(\varepsilon) \in (0, 1/8)$ on $(\hat{\varepsilon}, 1)$, and
     $w_3(\varepsilon) \in (1/3, 1/2)$ on $(0, 1)$.

4. **Parameter-Space Separatrices & Universal Oscillation (`SeparatricesOscillation.lean`)**:
   - Constructs the explicit rational inverse $V_+^{-1}(z) = \frac{(4z + 1)^2}{16 z (z + 1)}$ of
     $\tilde{q} \mapsto v_+^2(\tilde{q})$ (`qTildeOfVPlusSq`) and defines the separatrices
     $\tilde{q}_1 = V_+^{-1} \circ w_3$ on $(0, 1]$ and $\tilde{q}_2 = V_+^{-1} \circ w_2$ on
     $(0, \hat{\varepsilon})$.
   - Proves **Theorem 2** (, `\eqref{limits}`,
     `classification_psiPlus_node_focus`, `parameterRegions_nonempty`): the parameter domain
     $\Omega = (0, 1] \times (3/4, 1)$ decomposes into pairwise disjoint open focus and node
     regions separated by the graphs $Q_1, Q_2$ with explicit eigenvalue characterizations,
     boundary limits $\tilde{q}_1(1) = 49/64$, $\lim_{\varepsilon \to \hat{\varepsilon}^-}
     \tilde{q}_2(\varepsilon) = 1$, and $\lim_{\varepsilon \to 0^+} \tilde{q}_1(\varepsilon) =
     \lim_{\varepsilon \to 0^+} \tilde{q}_2(\varepsilon) = 3/4$, and non-vacuity witnesses for
     all five regions.
   - Proves **Main Theorem 1** (, `main_oscillating_shock_profiles`,
     `main_oscillating_shock_profiles_witnesses`): for every sharply causal triple
     $(\eta, \mu, \nu)$, there exists a non-empty open interval of standing Lax-shock strengths
     $\tilde{q} \in (3/4, 1)$ in $\Omega_{\mathrm{focus}}$ for which every planar or planar-slice
     4D dissipative shock profile connecting $\psi_-(\tilde{q})$ to $\psi_+(\tilde{q})$ fails to
     be componentwise monotone or antitone in the spatial variable $z$ in any regular coordinate
     chart.

## Source-to-Lean Correspondence

| Compiled Source Location (`OscillatingShocks.tex`) | Lean Module | Key Declaration(s) |
| :--- | :--- | :--- |
| Section 1, `\eqref{PDE}`–`\eqref{sharpCausal}` (lines 77–135) | `RelativisticModel.lean` | `idealEMT4`, `dissipationTensor4`, `IsSubluminalBDN`, `IsSharplyCausalBDN`, `IsDissipativeShockProfile4` |
| Section 1, `\eqref{Euler}`–`\eqref{shockWave}` (lines 108–116) | `RelativisticModel.lean` | `eulerConservedVec`, `eulerTimeMatA0`, `eulerCharSpeedMinus`, `eulerCharSpeedPlus`, `det_linMatA_sub_smul_eulerTimeMatA0` |
| Section 2, `\eqref{profileEquation2}`–`\eqref{odeSystem2}` (lines 146–247) | `RelativisticModel.lean` | `lowered_normalFlux4_embedPlanar4_eq`, `dissipationTensor4_embedPlanar4_eq`, `isSharplyCausalBDN_iff`, `defEps_counterexample` |
| Section 2, Lemma 1 (, `\eqref{VSquared}`, `\eqref{intervallsVsquare}`, lines 163–199) | `ShockEquilibria.lean` | `psiMinus`, `psiPlus`, `fluxVec_eq_zero_iff_normalized`, `restPointSet_nontrivial_iff`, `lemmaRestPoints_bound_counterexample`, `lemmaRestPoints_full` |
| Section 2, Lemma 2 (, lines 248–275) | `ShockEquilibria.lean` | `planarVectorField`, `psiMinus_saddle_det`, `psiMinus_hyperbolic_saddle`, `psiPlus_attractor_det_and_trace`, `psiPlus_isLocallyAsymptoticallyStable` |
| Section 3, `\eqref{linearization}`–$P(z, \varepsilon)$ (lines 289–335) | `LinearizationDiscriminant.lean` | `linDiscriminant`, `discPoly`, `linDiscriminant_lt_zero_iff`, `unscaled_linDiscriminant_lt_zero_iff`, `unscaled_linDiscriminant_gt_zero_iff` |
| Section 3, Lemma 3 (, lines 336–385) | `LinearizationDiscriminant.lean` | `epsHat`, `epsHat_approx`, `rootW1`, `rootW2`, `rootW3`, `discPoly_root_locations` |
| Section 3, Theorem 2 (Figure 1 , `\eqref{limits}`, lines 387–422) | `SeparatricesOscillation.lean` | `sepCurve1`, `sepCurve2`, `omegaFocus`, `omegaNode`, `classification_psiPlus_node_focus`, `parameterRegions_nonempty` |
| Section 1 / 3, Theorem 1 (, lines 138–140, 386) | `SeparatricesOscillation.lean` | `IsPlanarShockProfile`, `planar_shock_profile_oscillates_of_omegaFocus`, `main_oscillating_shock_profiles`, `main_oscillating_shock_profiles_witnesses` |

## Formalization Notes

This file records statement discrepancies observed while formalizing Valentin Pellhammer,
*Oscillating Shock Profiles in Relativistic Fluid Dynamics* (`arXiv:2301.11743v1`, compiled source
`OscillatingShocks.tex`).

### 1. Typographical Misprint in `\eqref{defEps}` (`OscillatingShocks.tex`, Section 2, Line 204)

- **Source location**: `OscillatingShocks.tex`, Section 2, line 204
  (`\eqref{defEps}` in `arXiv:2301.11743v1`).
- **Discrepancy**: After rescaling the independent variable by $t \mapsto t/\mu$ in the planar
  standing-shock system `\eqref{profileEquation2}` with
  $$B^{\alpha 1 \gamma 1} = \eta B_{\mathrm{visc}}^{\alpha 1 \gamma 1} - \mu B_1^{\alpha 1 \gamma 1} - \nu B_2^{\alpha 1 \gamma 1},$$
  the dimensionless viscosity ratio $\varepsilon$ is printed in `\eqref{defEps}` as
  $$\varepsilon := \frac{4\nu}{3\mu}$$
  rather than
  $$\varepsilon := \frac{4\eta}{3\mu}.$$
  Under the sharp causality relation `\eqref{sharpCausal}` ($\mu \ge \frac{4}{3}\eta$ and
  $\nu = \bigl(\frac{1}{3\eta} - \frac{1}{9\mu}\bigr)^{-1}$), defining
  $\varepsilon := \frac{4\eta}{3\mu}$ gives $\varepsilon \in (0, 1]$ and
  $$\frac{\nu}{\mu} = \frac{1}{\frac{\mu}{3\eta} - \frac{1}{9}} = \frac{1}{\frac{4}{9\varepsilon} - \frac{1}{9}} = \frac{9\varepsilon}{4 - \varepsilon},$$
  which matches the coefficient $-\frac{9\varepsilon}{4-\varepsilon} B_2(\psi)$ in
  `\eqref{odeSystem2}` (line 224) and the equivalence with $0 < \varepsilon \le 1$ (line 246). By
  contrast, with the printed formula $\varepsilon_{\mathrm{printed}} = \frac{4\nu}{3\mu} =
  \frac{12\varepsilon}{4 - \varepsilon}$, one obtains $\varepsilon_{\mathrm{printed}} \in (0, 4]$
  rather than $(0, 1]$, and at the sonic boundary $\mu = \frac{4}{3}\eta$ (where $\varepsilon = 1$)
  one gets $\varepsilon_{\mathrm{printed}} = 4$, causing division by zero in
  $\frac{9\varepsilon}{4-\varepsilon}$.
- **Counterexample on genuine sharply causal parameters**: Take $(\eta, \mu, \nu) = (1, 4/3, 4)$,
  which satisfies $\eta, \mu, \nu > 0$, $\mu \ge \frac{4}{3}\eta$, and
  $\nu = \bigl(\frac{1}{3\eta} - \frac{1}{9\mu}\bigr)^{-1}$. Then the printed expression
  $\frac{4\nu}{3\mu} = 4 \notin (0, 1]$ and $4 - \frac{4\nu}{3\mu} = 0$, whereas the repaired
  definition `causalEps η μ := (4 * η) / (3 * μ)` gives `causalEps 1 (4 / 3) = 1 ∈ (0, 1]` and
  $\frac{\nu}{\mu} = 3 = \frac{9\,\mathrm{causalEps}(1, 4/3)}{4 - \mathrm{causalEps}(1, 4/3)}$
  (formalized in `defEps_counterexample` and `isSharplyCausalBDN_iff` in
  `Papers/arxiv_2301_11743/RelativisticModel.lean`):
  ```lean
  theorem defEps_counterexample :
      IsSharplyCausalBDN 1 (4 / 3) 4 ∧
      (4 * (4 : ℝ)) / (3 * (4 / 3)) ∉ Set.Ioc 0 1 ∧
      4 - (4 * (4 : ℝ)) / (3 * (4 / 3)) = 0 ∧
      causalEps 1 (4 / 3) ∈ Set.Ioc 0 1 ∧
      (4 : ℝ) / (4 / 3) = 9 * causalEps 1 (4 / 3) / (4 - causalEps 1 (4 / 3))
  ```
- **Repair in formalization**: `Papers/arxiv_2301_11743/RelativisticModel.lean` defines
  `causalEps η μ := (4 * η) / (3 * μ)` and proves the exact equivalence
  `isSharplyCausalBDN_iff` between `IsSharplyCausalBDN η μ ν` and
  `causalEps η μ ∈ Set.Ioc 0 1 ∧ ν / μ = 9 * causalEps η μ / (4 - causalEps η μ)`.

### 2. Typographical Misprint in Lemma 1 (, `OscillatingShocks.tex`, Section 2, Line 166)

- **Source location**: `OscillatingShocks.tex`, Section 2, line 166
  (Lemma 1,  in `arXiv:2301.11743v1`).
- **Discrepancy**: In the unnormalized rest-point existence criterion for `\eqref{profileEquation2}`,
  the upper bound on $(q^0)^2$ is printed as
  $$q^1 > 0, \quad (q^1)^2 < (q^0)^2 < \frac{2}{\sqrt{3}}(q^1)^2$$
  rather than
  $$q^1 > 0, \quad (q^1)^2 < (q^0)^2 < \frac{4}{3}(q^1)^2.$$
  By equations `\eqref{VSquared}` (lines 181–193), the two equilibria $(\psi_-, \psi_+)$ exist if and
  only if $\tilde{q} := (q^1/q^0)^2 \in (\frac{3}{4}, 1)$, which for $q^1 > 0$ rearranges to
  $(q^1)^2 < (q^0)^2 < \frac{4}{3}(q^1)^2$ (note $\frac{2}{\sqrt{3}} = \sqrt{4/3} \approx 1.1547 <
  \frac{4}{3} \approx 1.3333$, the square root of the true constant).
- **Counterexample on genuine two-equilibrium flux parameters**: Take $(q^0, q^1) = (\sqrt{5}/2, 1)$,
  which corresponds to $\tilde{q} = (q^1/q^0)^2 = \frac{4}{5} \in (\frac{3}{4}, 1)$. Then
  `restPointSet (Real.sqrt 5 / 2) 1` contains two distinct equilibria
  (`psiMinus (4 / 5)` and `psiPlus (4 / 5)`), whereas $(q^0)^2 = \frac{5}{4} > \frac{2}{\sqrt{3}}$
  violates the printed upper bound while satisfying $(q^0)^2 = \frac{5}{4} < \frac{4}{3}(q^1)^2$
  (formalized in `lemmaRestPoints_bound_counterexample` and `restPointSet_nontrivial_iff` in
  `Papers/arxiv_2301_11743/ShockEquilibria.lean`):
  ```lean
  theorem lemmaRestPoints_bound_counterexample :
      (restPointSet (Real.sqrt 5 / 2) 1).Nontrivial ∧
      0 < (1 : ℝ) ∧
      (1 : ℝ) ^ 2 < (Real.sqrt 5 / 2) ^ 2 ∧
      ¬ ((Real.sqrt 5 / 2) ^ 2 < (2 / Real.sqrt 3) * (1 : ℝ) ^ 2) ∧
      (Real.sqrt 5 / 2) ^ 2 < (4 / 3 : ℝ) * (1 : ℝ) ^ 2
  ```
- **Repair in formalization**: `Papers/arxiv_2301_11743/ShockEquilibria.lean` proves the sharp
  necessary and sufficient equivalence `restPointSet_nontrivial_iff` with
  $(q^1)^2 < (q^0)^2 < \frac{4}{3}(q^1)^2$ and the full two-element Lax-shock characterization
  `lemmaRestPoints_full`.
