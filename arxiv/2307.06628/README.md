# Stability of Coupled Wilson–Cowan Systems with Distributed Delays

Lean 4 formalization of Eva Kaslik, Emanuel-Attila Kökövics, and Anca Rădulescu,
*Stability of coupled Wilson-Cowan systems with distributed delays*, `arXiv:2307.06628`
(`main2.tex`).

## Source & Attribution

- **Title**: *Stability of coupled Wilson-Cowan systems with distributed delays*
- **Author(s)**: Eva Kaslik, Emanuel-Attila Kokovics, Anca Radulescu
- **Copyright**: Copyright © 2023 Eva Kaslik, Emanuel-Attila Kokovics, Anca Radulescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.06628 (`arXiv:2307.06628`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, models, stability and bifurcation theorems, Appendix 1 root
classifications, and Section 4 neural-circuit analytical criteria in `arXiv:2307.06628` are
formalized inside `namespace Papers.arxiv_2307_06628` and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders:

- **Delay Kernels & Laplace Transforms (`DelayKernels.lean`)**: probability measures on `[0, ∞)`
  (`IsDelayKernel`), Laplace and normalized Laplace transforms `laplaceTransform` and
  `normLaplaceTransform`, exponential moment differentiability (`HasLaplaceExpMoment`), and the
  Dirac (`diracDelayMeasure`) and weak Gamma (`weakGammaMeasure`) kernels.
- **Four-Unit Model & Connectivity Schemes (`Model.lean`)**: nonlinear system (`wcNoDelayField`,
  `wcDelayRHS`), equilibria (`IsWcEquilibrium`), Jacobian linearization (`wcJacobian`), exponential
  mode bridge (`IsDistDelayLinearSol`), characteristic determinant reductions (`wcCharDet_schemeA`
  through `wcCharDet_schemeD`) for all four schemes in Table 1, and Scheme C sign criterion
  (`schemeC_sign_iff`).
- **No-Delay & General Distributed-Delay Analysis (`NoDelayAndGeneral.lean`)**: Routh–Hurwitz
  characterization of the no-delay stability region `\mathcal{S}` (`inNoDelayStabilityRegion`,
  `thm_noDelay_localExpDecay`), delay-independent instability for `β < α - 1`
  (`thm_delayIndep_instability`), saddle-node bifurcation curve `β = α - 1` iff `α ≠ 2`
  (`thm_saddleNode_derivs`, `thm_saddleNode_branch_of_delayKernel`), simple bound `|α| + |β| < 1`
  (`thm_simple_delayIndep_stability`), and full delay-independent stability region `\mathcal{R}`
  (`inDelayIndepRegion`, `thm_delayIndep_stability_region`).
- **Hopf Bifurcation Framework (`HopfBifurcation.lean`)**: polar characterization of pure imaginary
  roots in Case 1 (`β ≥ α² / 4`) and Case 2 (`β < α² / 4`, subcases (i)–(iii) including
  `thm_case2_i_delayIndep_stability`), general and case-specific transversality identities, and
  implicit-function crossing theorems (`thm_hopf_transverse_crossing_pos`,
  `thm_hopf_transverse_crossing_neg`).
- **Dirac & Weak Gamma Analysis (`DiracStability.lean`, `WeakGammaAnalysis.lean`,
  `WeakGammaStability.lean`, `KernelComparison.lean`)**: exact Dirac frequencies/delays, ordering,
  positive transversality, stability before first onset (`thm_dirac_stability_below_crit`), and
  persistent instability (`thm_dirac_persistent_instability`); complete Appendix 1 Case 1/Case 2
  weak Gamma classification, stability on `\mathcal{R}_Γ` (`thm_weakGamma_delayIndep_stability`),
  Hopf crossings and large-delay stability regain (`thm_weakGamma_stability_below_and_large_delay`),
  strict nesting `\mathcal{R} ⊊ \mathcal{R}_D ⊊ \mathcal{R}_Γ ⊊ \mathcal{S}`, and critical-delay
  contrast `diracCritDelayMin < weakGammaCritDelayMin` (`thm_dirac_vs_weakGamma_contrast`).
- **Brain Circuit Applications (`WangBasalGanglia.lean`, `PfcBlaCircuit.lean`)**: Section 4.1
  cortex–basal ganglia activation (`wangSigmoid`), Table 2 baseline, global equilibrium uniqueness
  (`existsUnique_wangEquilibrium`), quadrant signs, `W_GS = 0` thresholds, and kernel-contrast
  witnesses; Section 4.2 PFC–BLA activation (`pfcBlaSigmoid`), Models A and B matrices, global
  equilibrium existence (`exists_pfcBlaModelA_eq`, `exists_pfcBlaModelB_eq`), parabola positioning
  (`pfcBlaModelA_below_parabola`, `pfcBlaModelB_above_parabola_criterion`), and witnesses.
- **Discrepancy Counterexamples (`ErrataCounterexamples.lean`)**: explicit counterexamples and
  repaired statements for minor printing/sign/formula discrepancies in `main2.tex` (see
  [Formalization Notes](#formalization-notes)).

Empirical trajectory simulations, color-coded parameter-plane heatmaps, and numerical frequency-band
plots in Sections 3.3–3.4, Sections 4.1–4.2, and Appendices 2A–2B (as well as informal biological
discussion in Sections 1 and 5) are numerical illustrations rather than mathematical theorems and
are not formalized.

The formalization builds on shared ODE stability, Routh–Hurwitz, complex Hurwitz, and `4 × 4`
determinant results from `PaperLib.Analysis.ODE.{DelayStability,LocalStability,QuarticRouthHurwitz}`
and `TauCeti.Analysis.Complex.Conformal.Hurwitz`.

## Module Structure

- [`Papers/arxiv_2307_06628.lean`](Papers/arxiv_2307_06628/): root export module.
- [`Papers/arxiv_2307_06628/DelayKernels.lean`](Papers/arxiv_2307_06628/DelayKernels.lean): delay kernel measures, Laplace
  transforms, Dirac and weak Gamma kernels.
- [`Papers/arxiv_2307_06628/Model.lean`](Papers/arxiv_2307_06628/Model.lean): coupled Wilson–Cowan dynamics, linearization,
  and Table 1 characteristic determinant reductions.
- [`Papers/arxiv_2307_06628/NoDelayAndGeneral.lean`](Papers/arxiv_2307_06628/NoDelayAndGeneral.lean): no-delay stability,
  saddle-node curve, and delay-independent stability region `\mathcal{R}`.
- [`Papers/arxiv_2307_06628/WeakGammaAnalysis.lean`](Papers/arxiv_2307_06628/WeakGammaAnalysis.lean): Appendix 1 root and
  parameter-region analysis for the weak Gamma kernel.
- [`Papers/arxiv_2307_06628/HopfBifurcation.lean`](Papers/arxiv_2307_06628/HopfBifurcation.lean): Case 1/Case 2 polar Hopf
  conditions and transversality theorems.
- [`Papers/arxiv_2307_06628/ErrataCounterexamples.lean`](Papers/arxiv_2307_06628/ErrataCounterexamples.lean): formal
  counterexamples for statement discrepancies in `main2.tex`.
- [`Papers/arxiv_2307_06628/DiracStability.lean`](Papers/arxiv_2307_06628/DiracStability.lean): Dirac delay stability and
  critical-delay ordering.
- [`Papers/arxiv_2307_06628/WeakGammaStability.lean`](Papers/arxiv_2307_06628/WeakGammaStability.lean): weak Gamma stability
  region `\mathcal{R}_Γ`, crossings, and stability regain.
- [`Papers/arxiv_2307_06628/KernelComparison.lean`](Papers/arxiv_2307_06628/KernelComparison.lean): strict region inclusions,
  persistent Dirac instability, and critical-delay comparison.
- [`Papers/arxiv_2307_06628/WangBasalGanglia.lean`](Papers/arxiv_2307_06628/WangBasalGanglia.lean): Section 4.1
  cortex–basal ganglia circuit analysis.
- [`Papers/arxiv_2307_06628/PfcBlaCircuit.lean`](Papers/arxiv_2307_06628/PfcBlaCircuit.lean): Section 4.2 PFC–BLA Models
  A and B analysis.
- [Formalization Notes](#formalization-notes): statement discrepancies and formalization
  notes.

## Formalization Notes

The following minor typographical and formula discrepancies were identified while formalizing
`main2.tex` (`arXiv:2307.06628`):

1. **Omitted `1 / \overline{\tau}` factor in matrix Laplace equation (`main2.tex:130`, `\eqref{sys.laplace.matrix}`)**:
   - *Source statement*: Displays $[(z + 1/\overline{\tau})I - H(z) C_\Phi]\mathcal{L} = \mathcal{L}(0)$, omitting the factor $1/\overline{\tau}$ before $H(z) C_\Phi$.
   - *Context & repair*: The scalar linearized ODE (`main2.tex:114`), component Laplace equation (`main2.tex:124`), and explicit matrix $\mathcal{J}$ (`main2.tex:160`) all retain $1/\overline{\tau}$.
   - *Formal witness*: `Papers.arxiv_2307_06628.erratum_laplace_matrix_omits_inv_taubar` demonstrates the discrepancy at $\overline{\tau} = 15$; `wcCharMatrix` includes the exact `τbar⁻¹` factor.

2. **Saddle-node line sign in Section 3.2 prose (`main2.tex:275`)**:
   - *Source statement*: Writes the saddle-node bifurcation curve as $\beta = 1 - \alpha$.
   - *Context & repair*: Both Theorem `\label{SNcurve}` (`main2.tex:241`) and $Q(0) = 1$ in $Q^2 - \alpha Q + \beta = 0$ give $\beta = \alpha - 1$.
   - *Formal witness*: `Papers.arxiv_2307_06628.erratum_saddleNode_line_sign` verifies that $(\alpha, \beta) = (3, -2)$ on $\beta = 1 - \alpha$ is not a zero root, whereas $(3, 2)$ on $\beta = \alpha - 1$ is.

3. **Weak Gamma transversality formulas (`main2.tex:465, 471`)**:
   - *Case 2 (`main2.tex:465`)*: Prints $(\ln(\omega^2 / (1 + \omega^2)))'$ (which equals $2(1 - \omega^2) / (\omega(1 + \omega^2))$, omitting the exponent $1/2$ and denominator $(1 + \omega^2)^2$ from $|\rho(\omega)\sin\theta(\omega)| = \omega / (1 + \omega^2)$) and retains $\omega$ in the final denominator $\frac{1 - \omega^2}{\omega(1 + \omega^2)\|G(\omega)\|^2}$, whereas multiplying by $\omega / \|G(\omega)\|^2$ cancels $\omega$. `weakGamma_case2_transversality` proves the exact identity $\mathrm{Re}(dz/d\tilde{\tau}) = \frac{1 - \omega^2}{(1 + \omega^2)\|G(\omega)\|^2}$.
   - *Case 1 (`main2.tex:471`)*: Drops the positive prefactor $\omega^2 / (\tilde{\tau}^* \|G(\omega)\|^2)$ after the second equality. `Papers.arxiv_2307_06628.erratum_weakGamma_case1_transversality_factor` exhibits an explicit Case 1 Hopf point where the printed RHS differs from $\mathrm{Re}(dz/d\tilde{\tau})$, and `weakGamma_case1_transversality` proves the corrected identity.

4. **Appendix 1 Case 1 critical points `u_{1,3}` and Cases B/C range (`main2.tex:752, 764–774`)**:
   - *Critical points (`main2.tex:752`)*: Prints $u_{1,3} = (-1 + \sqrt{\beta} \mp \sqrt{-4\sqrt{\beta} + \beta}) / \sqrt{2}$, whereas the zeros of $g(\omega) = 1 - \omega\sqrt{-1 + \sqrt{\beta}/(1 + \omega^2)}$ for $\beta \ge 16$ are $u_{1,3} = (\beta^{1/4} \mp \sqrt{\sqrt{\beta} - 4}) / 2$. `Papers.arxiv_2307_06628.erratum_app1_u1_u3_formula` verifies at $\beta = 25$ that the printed `u_3` exceeds $\omega_{\max} = 2$ and the printed `u_1` neither solves $u^4 + (2 - \sqrt{\beta}) u^2 + 1 = 0$ nor achieves $f(u_1) = -2\sqrt{\beta}$.
   - *Cases B and C interval (`main2.tex:766, 772`)*: Prints $0 < \alpha < 4 - 2\sqrt{\beta}$, which is empty for all $\beta > 16$. The actual parameter window permitting roots in Case 1 is $-2\sqrt{\beta} < \alpha < 4 - 2\sqrt{\beta}$. `Papers.arxiv_2307_06628.erratum_app1_cases_BC_range` proves emptiness of the printed interval for all $\beta > 16$ and exhibits two-root and four-root points at $\beta = 25$ and $\beta = 100$.

5. **Appendix 1 Case 2 equation, radical typo, and four-root region (`main2.tex:800, 813, 816, 822–826`)**:
   - *Missing square (`main2.tex:813`) and missing `^2` (`main2.tex:816`)*: Line 813 omits the square on $\omega / (\omega^2 + 1)$ (`(\omega / (\omega^2 + 1))^2 = 2 / |\alpha - \sqrt{\alpha^2 - 4\beta}|`), and line 816 prints $\sqrt{\alpha - 4\beta}$ for $\sqrt{\alpha^2 - 4\beta}$.
   - *Four critical delays in Case 2 (`main2.tex:800, 822–826`)*: Whenever $\alpha < -8$ and $-16 - 4\alpha < \beta < \alpha^2 / 4$, both $r_1$ and $r_2$ give $8 < |\alpha \mp \sqrt{\alpha^2 - 4\beta}|$, producing four distinct positive critical delays $\tilde{\tau}^*(\omega_{1,-}) < \tilde{\tau}^*(\omega_{2,-}) < \tilde{\tau}^*(\omega_{2,+}) < \tilde{\tau}^*(\omega_{1,+})$ rather than two (contrary to the caption of Figure 13).
   - *Formal witness*: `Papers.arxiv_2307_06628.erratum_app1_case2_missing_square_and_four_roots` verifies both discrepancies at $(\alpha, \beta) = (-12, 35)$.

6. **Domain/sign clarifications and Section 4 parameter/notation notes (`main2.tex:426, 444, 452, 565, 692, 703, 711, 829–830`)**:
   - *Dirac Case 2 branch (`main2.tex:426`)*: Among $\omega_k^\pm$, only $\omega_k^+$ ($k \ge 0$) satisfies $\tan \omega > 0$ (`diracCase2_roots_and_ordering`).
   - *Standing intersection with `\mathcal{S}` (`main2.tex:452, 829–830`)*: Description of $\mathcal{R}_\Gamma$ via the three boundary curves tacitly intersects with the no-delay stability region $\mathcal{S}$ (`inWeakGammaRegion`).
   - *Figure 3C caption (`main2.tex:444`), Wang ratio (`main2.tex:565`), and Table 3 / Section 4.2 labels (`main2.tex:692, 703, 711`)*: Figure 3C repeats $\tilde{\tau}(\omega_-)$ instead of $\tilde{\tau}(\omega_+)$; line 565 prints $\tilde{\tau} = T/\overline{\tau} = 0.0026$ for $3.9492 / 15 \approx 0.26328$ (and $W_{GS} = 4.7$ on line 565, $3.87$ on line 597, $w_{SC}$ on line 578, $W_{SG}$ on line 649); Table 3 (`main2.tex:692`) prints $w_{E_2 I_1}$ and lines 703/711 print $w_{E_2 I_1}, w_{E_1 I_2}$ where Scheme C uses $w_{I_1 E_2}, w_{I_2 E_1}$ (`Papers.arxiv_2307_06628.erratum_minor_wang_table3_caption`). Moreover, line 703 characterizes Model B trajectories qualitatively as lying above $\beta = \alpha^2/4$; `pfcBlaModelB_above_parabola_criterion` makes exact that positive symmetric cross-coupling ($0 < c < 128 \varphi_1 \varphi_2$) lies strictly above $\beta = \alpha^2/4$ whereas $w_{E_1 E_2} = 0$ with $\varphi_1 \varphi_2 \ne \varphi_3 \varphi_4$ lies strictly below.
