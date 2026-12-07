# `arxiv-2304.12864`: Stability Analysis of SIR and SIRS Models with Non-Monotone Incidence Function and Various Mortality Rates

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`v4.36.0`, `module` system) of Y. Mohamed, A. Ahmedou, and
M. S. B. Elemine Vall, *Stability analysis of SIR and SIRS models with non monotone incidence
function and various mortality rates*, `arXiv:2304.12864v1`.

All declarations live in `namespace Papers.arxiv_2304_12864`. In Section 6
(`Stability_Analysis_2023.tex:288-290`, `:322`, `arXiv:2304.12864v1`; carried to SIRS on `:341`),
global asymptotic stability of the endemic equilibrium $x^*$ does not hold on the full closed
simplex $D$ because the disease-free boundary $\{I = 0\} \cap D$ is forward invariant and
converges to $x_{\mathrm{DFE}} = (1, 0) \neq x^*$ (proved in `EndemicGlobal.lean` and
`SIRSModel.lean`, see `## Formalization Notes`); Theorem 4 is proved on its sharp infective
domain $D_+ = \{(S, I) \in D \mid I > 0\}$ and on $\mathrm{int}(D)$.

## Source & Attribution

- **Title**: *Stability analysis of SIR and SIRS models with non monotone incidence function and various mortality rates*
- **Authors**: Y. Mohamed, A. Ahmedou, M. S. B. Elemine Vall
- **Copyright**: Copyright © 2023 Y. Mohamed, A. Ahmedou, M. S. B. Elemine Vall (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2304.12864 (formalized version: `arXiv:2304.12864v1`, submitted 2023-04-22; local source `Stability_Analysis_2023.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 without warranties of any kind, as set forth in Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2304_12864/` together with this `README.md` (`## Formalization Notes`) constitute an AI-generated formalization adapted from the `arXiv:2304.12864v1` preprint, translating its mathematical definitions, differential equations, and proofs into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Formalization Notes

- **Domain of global asymptotic stability of the endemic equilibrium (`Stability_Analysis_2023.tex:288-290`, `Stability_Analysis_2023.tex:322`, `Stability_Analysis_2023.tex:341`, `arXiv:2304.12864v1`)**:
  Section 2 (`Stability_Analysis_2023.tex:191`) defines the biological domain as the closed compact simplex $D = \{(S, I) \in \mathbb{R}_+^2 : S + I \le 1\}$, which contains the disease-free boundary segment $\{(S, 0) : 0 \le S \le 1\}$ and $x_{\mathrm{DFE}} = (1, 0) \in D$. Section 6, Theorem 4 (`:288-290`) and the concluding sentence of Subsection 6.2 (`:322`) state global asymptotic stability of $x^* = (S^*, I^*)$ in $D$ when $R_0 > 1$ (extended to SIRS on `:341`). Under system Eq. (2.5) (`:182`), the boundary line $I = 0$ is invariant ($I' = 0$) and every explicit trajectory $(S(t), I(t)) = (1 + (S_0 - 1) e^{-\mu_3 t}, 0)$ with $S_0 \in [0, 1]$ stays in $D$ and converges to $x_{\mathrm{DFE}} = (1, 0) \neq x^*$. Consistently, both the Dulac multiplier $B(S, I) = \frac{1 + \alpha I^2}{\beta S I}$ (`:297`) and the Volterra term $I - I^* - I^* \ln(I / I^*)$ (`:308`) are defined for $I > 0$.
  - **Formal disproofs on $D$ (standard Lean axioms)**: `Papers.arxiv_2304_12864.not_isGloballyAsymptoticallyStableIn_sirBiologicalDomain_sirEndemicEquilibrium` (`EndemicGlobal.lean`) and `Papers.arxiv_2304_12864.not_isGloballyAsymptoticallyStableIn_sirBiologicalDomain_sirsEndemicEquilibrium` (`SIRSModel.lean`), witnessed at strictly positive parameters ($\mu_1 = 1/10$, $\mu_2 = 1/5$, $\mu_3 = 1/10$, $\gamma = 4/5$, $\beta = 2$, $\alpha = 2$, $\rho = 1/4$, $R_0 = 2$) in `Papers.arxiv_2304_12864.sir_sirs_supercritical_benchmark`.
  - **Sharp repaired statements**: global asymptotic stability of $x^*$ (and $x^*_{\mathrm{SIRS}}$) on the maximal infective subdomain $D_+ = \{(S, I) \in D : I > 0\}$ (`Papers.arxiv_2304_12864.isGloballyAsymptoticallyStableIn_sirPositiveDomain`, `Papers.arxiv_2304_12864.isGloballyAsymptoticallyStableIn_sirsEndemicEquilibrium_sirPositiveDomain`) and, when $\gamma > 0$, on $\mathrm{int}(D)$ (`Papers.arxiv_2304_12864.isGloballyAsymptoticallyStableIn_interior_sirBiologicalDomain`, `Papers.arxiv_2304_12864.isGloballyAsymptoticallyStableIn_sirsEndemicEquilibrium_interior`).
- **Intermediate proof-display notes (not affecting theorem statements)**:
  - *Section 3, Theorem 1 proof (`Stability_Analysis_2023.tex:219`)*: at the non-hyperbolic threshold $R_0 = 1$, $\lambda_2 = (\mu_2 + \gamma)(R_0 - 1) = 0$ rather than strictly positive. Theorem 1's statement holds verbatim in $\mathbb{R}^2$ (ambient Lyapunov instability at $R_0 = 1$ is proved via a center-direction wedge in $\{I < 0\}$ in `Papers.arxiv_2304_12864.not_isLyapunovStable_sirDFE_of_eq_one` and `Papers.arxiv_2304_12864.isLocallyAsymptoticallyStable_sirDFE_iff`), while trajectories restricted to $D$ converge to $x_{\mathrm{DFE}}$ (`Papers.arxiv_2304_12864.tendsto_sirDFE_of_mem_sirBiologicalDomain_of_eq_one`).
  - *Section 5, Theorem 3 proof (`Stability_Analysis_2023.tex:245, 271, 280`)*: line 245 writes $I$ for $I^*$, line 271 writes $1 + \alpha I^*$ for $1 + \alpha (I^*)^2$, and line 280 writes $Y = \frac{\alpha \beta S^* (I^*)^2}{2(1 + \alpha (I^*)^2)^2}$ rather than $Y = \frac{2\alpha \beta S^* (I^*)^2}{(1 + \alpha (I^*)^2)^2}$ from line 269. Using `Papers.arxiv_2304_12864.sirEndemicJacY` ($2$ in the numerator), $J(x^*)$ on lines 274–278, $\mathrm{Tr}(J(x^*)) < 0$, $\det(J(x^*)) > 0$, and Theorem 3 hold verbatim (`EndemicLocal.lean`).
  - *Subsection 6.2 (`Stability_Analysis_2023.tex:304, 313-316`)*: line 304 cross-references Theorem 1 instead of Theorem 4 (`:288`), and intermediate lines 313 and 315 carry sign slips that cancel on the next line so that the final derivative display (`:316`) holds verbatim (`Papers.arxiv_2304_12864.hasDerivWithinAt_sirEndemicLyapunov_comp`).

## Mathematical Coverage

Covers Sections 1–7 of `arXiv:2304.12864v1` (`Stability_Analysis_2023.tex`, lines 1–371; the unreferenced template file `templatePRIME.tex` in the e-print archive is not part of the compiled paper), including:
- Bilinear, Holling type II, general Liu, and non-monotone incidence rates $g(I) S = \frac{\beta S I}{1 + \alpha I^2}$, with monotonicity on $[0, (\sqrt{\alpha})^{-1}]$ and antitonicity on $[(\sqrt{\alpha})^{-1}, \infty)$.
- Three-dimensional SIR equations with differential mortality rates $\mu_1, \mu_2, \mu_3$ and recruitment balance $b = \mu_1 S + \mu_2 I + \mu_3 R$, total-population conservation $S + I + R = N$, planar reduction, dimensionless rescaling, positive invariance of the compact biological simplex $D = \{(S, I) \in \mathbb{R}_+^2 : S + I \le 1\}$, and global forward existence and uniqueness of ODE trajectories on $[0, \infty)$.
- Uniqueness and Jacobian spectrum of the disease-free equilibrium $x_{\mathrm{DFE}} = (1, 0)$, basic reproduction number $R_0 = \frac{\beta}{\mu_2 + \gamma} = \frac{1}{\mu_2 + \gamma} g'(0)$, local asymptotic stability in $\mathbb{R}^2$ if and only if $R_0 < 1$ (including Lyapunov instability at the non-hyperbolic threshold $R_0 = 1$ via a center-direction wedge), and global asymptotic stability in $D$ when $R_0 < 1$.
- Explicit formula, uniqueness among positive equilibria, Hurwitz Jacobian analysis, and local asymptotic stability of the endemic equilibrium $x^* = (S^*, I^*)$ when $R_0 > 1$.
- Both global endemic stability methods of Section 6: (1) Dulac's criterion with $B(S, I) = \frac{1 + \alpha I^2}{\beta S I}$, exact divergence formula, and Bendixson–Dulac exclusion of simple closed tangent curves in $D$ via Green's theorem on Jordan domains, plus unconditional exclusion of non-constant periodic orbits in $D$; and (2) the quadratic–Volterra Lyapunov function $V(S, I)$, exact negative-definite dissipation identity, formal boundary disproof on the full closed simplex $D$ (due to invariance of $\{I = 0\}$), and sharp global asymptotic stability of $x^*$ on $D_+ = \{(S, I) \in D : I > 0\}$ and $\mathrm{int}(D)$.
- Three-dimensional and planar SIRS models with immunity-loss rate $\rho$, exact parameter-shift equivalence $\mu_3 \mapsto \mu_3 + \rho$ with the SIR system, all deduced SIRS stability theorems, strict increase of endemic infection prevalence when $\rho > 0$, and concrete numerical benchmarks across $R_0 < 1$, $R_0 = 1$, and $R_0 > 1$.

## Module Architecture

```
Defs
 ├──▶ ModelReduction ──▶ DiseaseFreeLocal ──▶ DiseaseFreeGlobal
 │                   ├──▶ EndemicLocal
 │                   └──▶ EndemicLyapunov ──┐
 └──▶ SimplexWellPosedness ──────────────────┼──▶ EndemicGlobal
                     ├──▶ EndemicDulac       │
                     └──▶ SIRSReduction ─────┴──▶ SIRSModel
```

| Module | Mathematical Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2304_12864/Defs.lean) | Incidence rates, 3D SIR & planar dimensionless vector fields, Jacobian matrix, biological simplex $D$, infective domain $D_+$, $x_{\mathrm{DFE}}$, $R_0$, and $x^*$ |
| [`ModelReduction.lean`](Papers/arxiv_2304_12864/ModelReduction.lean) | Non-monotone contact calculus, 3D population conservation, planar trajectory lifting/rescaling, Fréchet derivative, and endemic equilibrium algebra |
| [`SimplexWellPosedness.lean`](Papers/arxiv_2304_12864/SimplexWellPosedness.lean) | $C^\infty$ smoothness & local Lipschitz regularity, compactness/convexity of $D$, positive invariance of $D$ and $D_+$, global well-posedness, and disease-free trajectories |
| [`DiseaseFreeLocal.lean`](Papers/arxiv_2304_12864/DiseaseFreeLocal.lean) | Section 3: uniqueness of $x_{\mathrm{DFE}}$ on $\{I = 0\}$, $J(1, 0)$ eigenvalues, and local/Lyapunov stability iff $R_0 < 1$ |
| [`DiseaseFreeGlobal.lean`](Papers/arxiv_2304_12864/DiseaseFreeGlobal.lean) | Section 4 (Theorem 2): $V(S, I) = I$, zero-dissipation invariant-set reduction, global stability in $D$ for $R_0 < 1$, and attractivity in $D$ at $R_0 = 1$ |
| [`EndemicLocal.lean`](Papers/arxiv_2304_12864/EndemicLocal.lean) | Section 5: uniqueness & $R_0 > 1$ threshold of $x^*$, Hurwitz trace/det of $J(x^*)$, and local asymptotic stability of $x^*$ |
| [`EndemicDulac.lean`](Papers/arxiv_2304_12864/EndemicDulac.lean) | Subsection 6.1: Dulac multiplier $B(S, I)$, divergence formula, negativity on $\{S > 0, 0 < I < 1\}$, and Bendixson–Dulac curve exclusion |
| [`EndemicLyapunov.lean`](Papers/arxiv_2304_12864/EndemicLyapunov.lean) | Subsection 6.2: Volterra divergence, quadratic–Volterra Lyapunov function $V(S, I)$, and exact negative-definite dissipation identity |
| [`EndemicGlobal.lean`](Papers/arxiv_2304_12864/EndemicGlobal.lean) | Section 6 (Theorem 4): boundary disproof on $D$, sharp global asymptotic stability on $D_+$ and $\mathrm{int}(D)$, and unconditional periodic-orbit exclusion |
| [`SIRSReduction.lean`](Papers/arxiv_2304_12864/SIRSReduction.lean) | Section 7: 3D & planar SIRS systems and exact parameter-shift equivalence $\mu_3 \mapsto \mu_3 + \rho$ |
| [`SIRSModel.lean`](Papers/arxiv_2304_12864/SIRSModel.lean) | Section 7: deduced SIRS local/global stability, boundary counterexample, prevalence shift for $\rho > 0$, and concrete epidemiological benchmarks |

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2304_12864`.

| Source Item (`Stability_Analysis_2023.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Incidence rates Eq. (1.1)–(1.4) (`:89-108, 129`) | `bilinearIncidence`, `hollingIIIncidence`, `liuIncidence`, `liuIncidence_one_two`, `nonmonotoneContact`, `strictMonoOn_nonmonotoneContact`, `strictAntiOn_nonmonotoneContact`, `nonmonotoneIncidence` | `Defs`, `ModelReduction` |
| Recruitment balance Eq. (2.1) & 3D SIR systems Eq. (2.2), Eq. (2.3) (`:123-171`) | `sirRecruitment`, `sirField3D`, `sirBalancedField3D`, `sirField3D_eq_sirBalancedField3D`, `sum_eq_const_of_isGlobalForwardODESol_sirBalancedField3D` | `Defs`, `ModelReduction` |
| Planar reductions Eq. (2.4), Eq. (2.5) & simplex $D$ (`:174-191`) | `sirUnnormalizedPlanarField`, `sirPlanarField`, `isGlobalForwardODESol_sirPlanarField_rescale_iff`, `sirBiologicalDomain`, `isCompact_sirBiologicalDomain`, `isPositivelyInvariant_sirBiologicalDomain`, `exists_globalForwardODESol_sirBiologicalDomain` | `Defs`, `ModelReduction`, `SimplexWellPosedness` |
| $x_{\mathrm{DFE}} = (1, 0)$, $R_0 = \frac{\beta}{\mu_2 + \gamma}$, Jacobian $J(S, I)$ (`:193-218`) | `sirDFE`, `eq_sirDFE_iff`, `sirBasicReproductionNumber`, `sirBasicReproductionNumber_eq_deriv`, `sirJacobian`, `hasFDerivAt_sirPlanarField`, `sirJacobian_sirDFE`, `charpoly_sirJacobian_sirDFE_eval_eq_zero_iff` | `Defs`, `ModelReduction`, `DiseaseFreeLocal` |
| **Section 3, Theorem 1 (`:197-199`)** | `isLocallyAsymptoticallyStable_sirDFE_of_lt_one`, `not_isLyapunovStable_sirDFE_of_one_lt`, `not_isLyapunovStable_sirDFE_of_eq_one`, `not_isLyapunovStable_sirDFE_of_one_le`, `isLocallyAsymptoticallyStable_sirDFE_iff`, `isLyapunovStable_sirDFE_iff`, `exists_mem_sirPositiveDomain_exit_sirDFE_of_one_lt` | `DiseaseFreeLocal` |
| **Section 4, Theorem 2 (`:224-240`)** | `sirDFELyapunov`, `sirDFELyapunovDeriv_le`, `eq_singleton_sirDFE_iff_twoSidedInvariant_zero_dissipation`, `isGloballyAsymptoticallyStableIn_sirDFE`, `tendsto_sirDFE_of_mem_sirBiologicalDomain_of_eq_one` | `DiseaseFreeGlobal` |
| Endemic equilibrium $x^* = (S^*, I^*)$ (`:242-251`) | `sirEndemicI`, `sirEndemicS`, `sirEndemicEquilibrium`, `sirEndemicEquilibrium_mem_sirPositiveDomain`, `sirPlanarField_sirEndemicEquilibrium`, `eq_sirEndemicEquilibrium_of_pos_snd`, `sirPlanarField_eq_zero_mem_sirBiologicalDomain_iff` | `Defs`, `ModelReduction`, `EndemicLocal` |
| **Section 5, Theorem 3 (`:253-284`)** | `trace_sirJacobian_sirEndemicEquilibrium_neg`, `det_sirJacobian_sirEndemicEquilibrium_pos`, `forall_re_neg_charpoly_sirJacobian_sirEndemicEquilibrium`, `isLocallyAsymptoticallyStable_sirEndemicEquilibrium` | `EndemicLocal` |
| **Subsection 6.1, Dulac's criterion (`:287-302`)** | `sirDulacMultiplier`, `planarDivergence_sirDulacMultiplier_eq`, `planarDivergence_sirDulacMultiplier_neg`, `not_simpleClosed_tangent_sirPlanarField_of_mem_sirBiologicalDomain`, `not_simpleClosed_isGlobalForwardODESol_sirPlanarField`, `eq_const_of_periodic_in_sirBiologicalDomain` | `EndemicDulac`, `EndemicGlobal` |
| **Subsection 6.2 & Theorem 4 (`:288-290, 303-323`)** | `sirEndemicLyapunov`, `sirEndemicLyapunovDeriv`, `hasDerivWithinAt_sirEndemicLyapunov_comp`, `not_isGloballyAsymptoticallyStableIn_sirBiologicalDomain_sirEndemicEquilibrium`, `isGloballyAsymptoticallyStableIn_sirPositiveDomain`, `isGloballyAsymptoticallyStableIn_interior_sirBiologicalDomain` | `EndemicLyapunov`, `EndemicGlobal` |
| **Section 7, SIRS model, Eq. (7.1)–(7.2) (`:324-341`)** | `sirsField3D`, `sirsBalancedField3D`, `sirsField3D_eq_sirsBalancedField3D`, `sirsBalancedField3D_eq_sirBalancedField3D`, `sirsPlanarField`, `sirsPlanarField_eq_sirPlanarField`, `isLocallyAsymptoticallyStable_sirsDFE_iff`, `isGloballyAsymptoticallyStableIn_sirsDFE`, `sirsEndemicEquilibrium`, `isLocallyAsymptoticallyStable_sirsEndemicEquilibrium`, `isGloballyAsymptoticallyStableIn_sirsEndemicEquilibrium_sirPositiveDomain` | `SIRSReduction`, `SIRSModel` |
| Concrete epidemiological benchmarks ($R_0 = 1/2, 1, 2$) | `sir_sirs_subcritical_benchmark`, `sir_critical_threshold_benchmark`, `sir_sirs_supercritical_benchmark` | `SIRSModel` |
