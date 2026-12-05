# Formalization of `arXiv:2312.05785v3`: *On Possible Indicators of Negative Selection in Germinal Centers*

## Formalization Notes

Source file: `GerminalCentersV7_Merge.tex` (`arXiv:2312.05785v3`, Bertrand Ottino-Loffler and Gabriel D. Victora, *On Possible Indicators of Negative Selection in Germinal Centers*).

All entries below are minor typographical or algebraic slips in the compiled preprint text whose intended statements and downstream results hold unconditionally once repaired. Where applicable, discrepancies are accompanied by compiling genuine-carrier counterexamples and adjusted formulations in `namespace Papers.arxiv_2312_05785`.

---

### 1. Index Shift in the Third Double-Sum Swapping Identity (Appendix E, Lemma 3)

- **Location**: Appendix E, Lemma 3 (`GerminalCentersV7_Merge.tex`).
- **Note**: The third summation-order identity prints
  $$\sum_{k=0}^{m}\sum_{w=0}^{k-2} f(k, w) = \sum_{k=0}^{m-2}\sum_{w=k}^{m-2} f(w, k),$$
  omitting the $+ 2$ shift in the first argument of $f(w + 2, k)$ on the right-hand side.
- **Counterexample**: At $m = 2$ and $f(w, k) = w$, the left-hand side evaluates to $f(2, 0) = 2$, whereas the printed right-hand side evaluates to $f(0, 0) = 0$. Formalized in `Papers.arxiv_2312_05785.counterexample_lem_sumorder_third` (`Papers/arxiv_2312_05785/Benchmarks.lean`).
- **Formalization**: Shifting the index gives $\sum_{k=0}^{m}\sum_{w=0}^{k-2} f(k, w) = \sum_{k=0}^{m-2}\sum_{w=k}^{m-2} f(w + 2, k)$, proved for all $m \in \mathbb{N}$ and $f : \mathbb{N} \to \mathbb{N} \to M$ in `Papers.arxiv_2312_05785.sum_swap_lt_two` (`Papers/arxiv_2312_05785/IntegrationLemmas.lean`).

---

### 2. Constant-Term Offset $p_0$ in the Damped Polynomial-Exponential ODE Lemma (Appendix E, Lemma 1)

- **Location**: Appendix E, Lemma 1 (`GerminalCentersV7_Merge.tex`).
- **Note**: For $\partial_t z + \tau z = \sum_{k=0}^m d_k t^k + \sum_{k=0}^n c_k t^k e^{-\tau t}$ with $z(0) = z_0$, evaluating the ansatz $z(t) = \sum_{k=0}^m q_k t^k + \sum_{k=0}^{n+1} p_k t^k e^{-\tau t}$ at $t = 0$ yields $z_0 = z(0) = q_0 + p_0$, so $p_0 = z_0 - q_0$. Because $q_0 = \sum_{w=0}^m d_w (-1)^w w! / \tau^{w+1}$, the negated expression is $p_0 = z_0 + \sum_{w=0}^m d_w (-1)^{w+1} w! / \tau^{w+1}$, whereas the compiled text prints $p_0 = z_0 + \sum_{k=0}^m q_k (-1)^{k+1} k! / \tau^{k+1}$ (substituting $q_k$ in place of $d_k$).
- **Counterexample**: At $\tau = 1$, $m = 1$, $d_0 = 0$, $d_1 = 1$, $c \equiv 0$, and $z_0 = 0$, we have $q_0 = -1$ and $q_1 = 1$, so the printed formula gives $2 \ne 1 = z_0 - q_0$ (which yields $z(0) = 1 \ne 0$). Formalized in `Papers.arxiv_2312_05785.counterexample_lem_ind_p0` (`Papers/arxiv_2312_05785/Benchmarks.lean`).
- **Formalization**: Setting $p_0 = z_0 - q_0$ (`dampedExpCoeff`) gives exact initial value $z(0) = z_0$ and uniqueness in `Papers.arxiv_2312_05785.solve_damped_ode_polyExp` and `Papers.arxiv_2312_05785.solve_damped_ode_polyExp_unique` (`Papers/arxiv_2312_05785/IntegrationLemmas.lean`).

---

### 3. Constant-Term Offset $q_0$ in the Undamped Polynomial-Exponential ODE Lemma (Appendix E, Lemma 2)

- **Location**: Appendix E, Lemma 2 (`GerminalCentersV7_Merge.tex`).
- **Note**: For $\partial_t z = \sum_{k=0}^m d_k t^k + \sum_{k=0}^n c_k t^k e^{-\tau t}$ with $z(0) = z_0$, evaluating $z(t) = \sum_{k=0}^{m+1} q_k t^k + \sum_{k=0}^n p_k t^k e^{-\tau t}$ at $t = 0$ gives $q_0 = z_0 - p_0 = z_0 + \sum_{k=0}^n c_k k! / \tau^{k+1}$, whereas the compiled text prints $q_0 = z_0 + \sum_{k=0}^n d_k k! / \tau^{k+1}$ (using $d_k$ instead of $c_k$).
- **Counterexample**: At $\tau = 1$, $m = 0$, $n = 0$, $d_0 = 1$, $c_0 = 0$, and $z_0 = 0$, the printed formula gives $1 \ne 0 = z_0 - p_0$ (yielding $z(0) = 1 \ne 0$). Formalized in `Papers.arxiv_2312_05785.counterexample_lem_nonind_q0` (`Papers/arxiv_2312_05785/Benchmarks.lean`).
- **Formalization**: Setting $q_0 = z_0 - p_0$ (`purePolyCoeff`) gives exact initial value $z(0) = z_0$ and uniqueness in `Papers.arxiv_2312_05785.solve_pure_ode_polyExp` and `Papers.arxiv_2312_05785.solve_pure_ode_polyExp_unique` (`Papers/arxiv_2312_05785/IntegrationLemmas.lean`).

---

### 4. Missing $-\mu / \tau$ Constant Offset in the Explicit Formula for $\mathcal{M}_1(t)$

- **Location**: Section V and Appendix D (`GerminalCentersV7_Merge.tex`).
- **Note**: Solving $\partial_t \mathcal{M}_1 = -\tau \mathcal{M}_1 + \mathcal{S}_1 + M_M + \tau M_S$ with $\mathcal{S}_1(t) = \tau \mu t + \theta_1^S$ and $\mathcal{M}_1(0) = \theta_1^M$ gives steady-state polynomial term $q_0^{M1} + q_1^{M1} t = \mu t + (M_M + \tau M_S + \theta_1^S - \mu)/\tau$. Both display equations omit the $-\mu$ term in the numerator of $(M_M + \tau M_S + \theta_1^S - \mu)/\tau$ (though the $-\mu/\tau$ term is properly retained in Equation (14) in Section V).
- **Counterexample**: Whenever $\tau \ne 0$ and $\mu \ne 0$ (and in particular at the paper's benchmark parameters `benchmarkParams`), the printed function `printedM1` fails $\partial_t \mathcal{M}_1 = -\tau \mathcal{M}_1 + \mathcal{S}_1 + M_M + \tau M_S$ by an additive residual of $\mu \ne 0$. Formalized in `Papers.arxiv_2312_05785.counterexample_printedM1_ode` and `Papers.arxiv_2312_05785.counterexample_printedM1_benchmark` (`Papers/arxiv_2312_05785/Benchmarks.lean`).
- **Formalization**: Including $-\mu / \tau$ in `solM1` (`Papers/arxiv_2312_05785/IntegrationLemmas.lean`) and `momentM p thetaS thetaM 1` (`Papers/arxiv_2312_05785/MomentRecursion.lean`) solves the ODE and initial condition identically.

---

### 5. Index and Exponent Typos in Equations (S14) and (S15)

- **Location**: Appendix D, Equations (S14) and (S15) (`GerminalCentersV7_Merge.tex`).
- **Note**:
  1. Equation (S14) prints $q_0^{S(a+1)} = \theta_{a+1}^S + \sum_{w=0}^{a-1} \frac{w!}{\tau^{w+1}} c_k^{S(a+1)}$ with free index $k$ instead of summation index $w$ in $c_w^{S(a+1)}$.
  2. Equation (S15) prints $p_k^{S(a+1)} = -\sum_{w=k}^{a-1} c_k^{S(a-1)} \frac{w!}{k!} \frac{1}{\tau^{w+1}}$ with $c_k^{S(a-1)}$ and $\tau^{w+1}$ instead of $c_w^{S(a+1)}$ and $\tau^{w-k+1}$.
- **Counterexample**: On `benchmarkParams` at $a = 1$ with $\theta^S \equiv \theta^M \equiv 0$, `printedCoeffQS0 ... 1 1 = 0 \ne coeffQS ... 2 0` and `printedCoeffPS ... 1 0 = 0 \ne coeffPS ... 2 0`. Formalized in `Papers.arxiv_2312_05785.counterexample_eq_qS0_and_eq_pSk` (`Papers/arxiv_2312_05785/Benchmarks.lean`).
- **Formalization**: Using $c_w^{S(a+1)}$ in `coeffQS` and $c_w^{S(a+1)} / \tau^{w-k+1}$ in `coeffPS` (`Papers/arxiv_2312_05785/MomentRecursion.lean`) satisfies $\mathcal{S}_{a+1}(0) = \theta_{a+1}^S$ (`momentS_at_zero`) and the exact ODE system (`hasDerivAt_momentS_and_momentM`).

---

### 6. Omitted Terms in the Infinite-Birth Mutant Rate $\partial_t h_m$ (Appendix B.1)

- **Location**: Appendix B.1 (`GerminalCentersV7_Merge.tex`).
- **Note**: Taking the $r_B \to \infty$ limit of the Appendix A master equation for $\partial_t h_m$ (where $Z_B \to 0$ and $r_B Z_B \to \frac{1}{2h}$) yields
  $$\partial_t h_m = \frac{h_m}{2h}(1 - \bar\rho_H) + \frac{h_{m-1}}{2h}\bar\alpha_H - \frac{h_m}{r_D} Z_D,$$
  whereas Appendix B.1 prints only $\partial_t h_m = \frac{h_m}{2h}(1 - \bar\rho_H)$, omitting the neutral-mutation inflow term $\frac{h_{m-1}}{2h}\bar\alpha_H$ and the death term $-\frac{h_m}{r_D} Z_D$.
- **Formalization**: `Papers.arxiv_2312_05785.infBirthMutantHDot` (`Papers/arxiv_2312_05785/InfiniteLimits.lean`) restores the omitted terms from the $r_B \to \infty$ limit of the Appendix A equation.

---

### 7. Minor Display-Equation Typos in Section III

- **Location**: Section III (`GerminalCentersV7_Merge.tex`).
- **Note**:
  1. In the steady-state equation for $h$, the second denominator prints $h(r_b + 1$ instead of $h(r_B - 1) + 1$.
  2. When substituting $h = 1/(1 + r_B g)$ into the $h$-quadratic, the displayed $g$-quadratic inadvertently repeats the coefficients of the $h$-quadratic verbatim rather than the transformed coefficients in $g$ (the subsequent explicit root $g = \frac{1}{2\beta_L r_B r_D}(1 - \beta_L + r_B r_D(\beta_H - 1) + \sqrt{\hat g(r_B r_D)})$ and Equation (2) use the intended $g$-quadratic).
- **Formalization**: `Papers.arxiv_2312_05785.hDotAtCap_eq_zero_iff_quadratic` and `Papers.arxiv_2312_05785.steadyStateH` (`Papers/arxiv_2312_05785/InfiniteLimits.lean`, `Papers/arxiv_2312_05785/SelectionModel.lean`) formalize the exact steady-state quadratic and its solution.

## Source & Attribution

- **Title**: *On Possible Indicators of Negative Selection in Germinal Centers*
- **Authors**: Bertrand Ottino-Loffler, Gabriel D. Victora
- **Preprint Identifier**: `arXiv:2312.05785v3` (`q-bio.PE`, `math.DS`), <https://arxiv.org/abs/2312.05785>
- **Copyright**: Copyright © 2023–2024 Bertrand Ottino-Loffler, Gabriel D. Victora
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This Lean 4 formalization is an AI-generated adapted work translating the mathematical definitions, equations, and proofs of `GerminalCentersV7_Merge.tex` (`arXiv:2312.05785v3`) into machine-checked Lean 4.
- **No Endorsement**: Neither the original authors nor any affiliated institutions endorse this formalization.

## Scope

- Every mathematical definition, lemma, proposition, and theorem in `GerminalCentersV7_Merge.tex` (`arXiv:2312.05785v3`) is formalized in `namespace Papers.arxiv_2312_05785` and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
- Figures 1–10 in `GerminalCentersV7_Merge.tex` are numerical heatmaps and Monte Carlo simulation plots illustrating the analytical formulas at the benchmark parameters $(\alpha_H, \alpha_L, \beta_H, \beta_L, r_B, r_D) = (0.196, 0.679, 0.504, 0.021, 10, 5)$; these parameters are instantiated and verified non-vacuous in `Papers/arxiv_2312_05785/Benchmarks.lean`.
- Minor typographical and algebraic discrepancies in `arXiv:2312.05785v3` are documented with adjusted formulations and compiling genuine-carrier counterexamples in `## Formalization Notes`.

## Module Map

| Module | Source Coverage (`GerminalCentersV7_Merge.tex`) | Key Declarations (`Papers.arxiv_2312_05785`) |
| --- | --- | --- |
| [`SelectionModel.lean`](Papers/arxiv_2312_05785/SelectionModel.lean) | Sections II–IV (Equations (1)–(5)), Appendices A–B | `SelectionParams`, `steadyStateH`, `steadyStateH_neutral`, `steadyStateH_lt_ceiling`, `negative_selection_necessary_of_gt_ceiling`, `ancestryRatioH`, `ancestryRatioL`, `ancestryRatioH_balance`, `ancestryRatioL_balance`, `TwoDaughterParams`, `twoDaughter_hDot_eq`, `twoDaughter_ancestryRatioH_eq`, `twoDaughter_ancestryRatioL_eq`, `infBirthSteadyStateH` |
| [`IntegrationLemmas.lean`](Papers/arxiv_2312_05785/IntegrationLemmas.lean) | Appendix E (Lemmas 1–4) | `sum_swap_le`, `sum_swap_lt_one`, `sum_swap_lt_two`, `linear_recurrence_closed_form`, `solve_damped_ode_polyExp`, `solve_damped_ode_polyExp_unique`, `solve_pure_ode_polyExp`, `solve_pure_ode_polyExp_unique`, `solS1`, `solM1` |
| [`MomentSystem.lean`](Papers/arxiv_2312_05785/MomentSystem.lean) | Section V (Equations (6)–(12)), Appendix C | `mutantHDot`, `mutantLDot`, `momentHDot`, `momentLDot`, `matrixJD`, `matrixJS`, `matrixJ`, `det_matrixJ_eq`, `matrixJ_exp_sol_hasDerivAt`, `momentTotal`, `momentAux`, `tau`, `mu`, `ode_momentTotal_momentAux`, `mu_eq_explicit`, `mu_pos` |
| [`MomentRecursion.lean`](Papers/arxiv_2312_05785/MomentRecursion.lean) | Section V (Equations (13)–(14)), Appendix D (Equations (S3)–(S15)) | `coeffDS`, `coeffCS`, `coeffQS`, `coeffPS`, `coeffDM`, `coeffCM`, `coeffQM`, `coeffPM`, `momentS`, `momentM`, `momentS_at_zero`, `momentM_at_zero`, `hasDerivAt_momentS_and_momentM`, `momentTotal_momentAux_eq_of_ode`, `coeffQM_diag`, `coeffQS_diag`, `coeffQS_subdiag`, `coeffQM_subdiag_zpow` |
| [`InfiniteLimits.lean`](Papers/arxiv_2312_05785/InfiniteLimits.lean) | Section III, Section IV ($r_B \to \infty$), Section V ($r_D \to \infty$), Appendix B | `hDotAtCap_eq_zero_iff_quadratic`, `steadyStateH_lt_ceiling_iff`, `twoDaughter_ancestryRatioH_balance`, `twoDaughter_ancestryRatioL_balance`, `infBirthMutantHDot`, `tendsto_tau_atTop_rB`, `tendsto_mu_atTop_rB`, `varSlope`, `tendsto_mu_atTop_rD`, `tendsto_varSlope_atTop_rD`, `infDeathM1`, `infDeathM2`, `infDeathM3`, `infDeathSkewness`, `tendsto_infDeathSkewness_atTop` |
| [`PoissonLimit.lean`](Papers/arxiv_2312_05785/PoissonLimit.lean) | Section V Poisson comparison (`Po(\mathbb{R}, \gamma t)` via `TauCeti`) | `poisson_moment_zero_eq`–`poisson_moment_three_eq`, `hasDerivAt_poisson_moment`, `poisson_centralMoment_two_eq`, `poisson_centralMoment_three_eq`, `poisson_skewness_eq`, `tendsto_poisson_skewness_atTop` |
| [`CentralMoments.lean`](Papers/arxiv_2312_05785/CentralMoments.lean) | Sections V–VI (Equations (15)–(18), mutation ratio limit) | `centralMoment`, `centralPolyCoeff`, `centralExpRemainder`, `centralMoment_eq_poly_add_expRemainder`, `tendsto_centralExpRemainder_atTop`, `centralPolyCoeff_top_eq_zero`, `centralPolyCoeff_subdiag`, `tendsto_centralMoment_two_div_id_atTop`, `skewness`, `tendsto_skewness_atTop`, `reconstructH`, `reconstructL`, `tendsto_reconstructL_div_reconstructH_one_atTop` |
| [`Benchmarks.lean`](Papers/arxiv_2312_05785/Benchmarks.lean) | Figures 1–10 parameters, ceiling regime, and `## Formalization Notes` counterexamples | `benchmarkParams`, `benchmarkParams_tau_pos`, `benchmarkParams_mu_pos`, `benchmarkParams_varSlope_pos`, `benchmarkTwoDaughter`, `ceilingExceedingParams_witness`, `counterexample_lem_sumorder_third`, `counterexample_lem_ind_p0`, `counterexample_lem_nonind_q0`, `counterexample_printedM1_ode`, `counterexample_eq_qS0_and_eq_pSk` |
