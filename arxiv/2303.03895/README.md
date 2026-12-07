# Formalization of `arXiv:2303.03895v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Age of Information Under Frame Slotted ALOHA-Based Status Updating Protocol*
- **Author(s)**: Zhiling Yue, Howard H. Yang, Meng Zhang, Nikolaos Pappas
- **Copyright**: Copyright © 2023 Zhiling Yue, Howard H. Yang, Meng Zhang, Nikolaos Pappas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.03895 (`arXiv:2303.03895v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations in `Papers/arxiv_2303_03895/` compile inside `namespace Papers.arxiv_2303_03895` with zero `sorry`s and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and analytical insights in Sections II–V and Appendices A–G of `FSA_final_1.tex`, including genuine-carrier realizations and formal repairs for printed formula discrepancies documented in [Formalization Notes](#formalization-notes), across all power-control and spatial-contention regimes:

- **Fractional power-control parameter (`ε ∈ [0, 1]`)**: Theorems 5–6 (`cellular_avg_aoi`, `cellular_var_aoi`), Corollaries 2–3 (`cellular_marked_ppp_avg_aoi`, `cellular_sa_var_aoi`), and their Section V-B.1–2 specializations (`cellular_sa_avg_aoi`, `cellular_avg_aoi_eq_sa_add_Q2`) hold for `0 < ε ≤ 1`, where sublinear `g_θ` / `G_θ` growth guarantees unconditional outer exponential integrability. The no-power-control boundary `ε = 0` is proved in Section V-B.3 (`cellular_no_power_control_avg_aoi_lt_one`, `cellular_no_power_control_inv_mu_eq_top`, `cellular_voronoi_no_power_control_avg_aoi_lt_one`, `cellular_voronoi_no_power_control_inv_mu_eq_top`) as an explicit finite vs. `⊤` dichotomy across the `< 1` / `1 ≤` spatial-contention threshold.
- **Maximum-power cellular contention regimes (Section V-B.5)**: `maxPower_cellular_avg_aoi` and `maxPower_cellular_avg_aoi_piecewise` hold in the subcritical regime `(4 / 5) * (λ_s / λ_d) * Ω_δ * (η / F) * (1 - η / F)^(2 / α - 1) < 1`; above the saturated threshold, `maxPower_cellular_inv_mu_eq_top` proves that the unconditional expected inverse success probability diverges to `⊤` (see [Formalization Notes](#formalization-notes) §5).
- **Simulation plots and Matlab quadrature note (Sections III-B, IV-C, V-C; Section V-B, Remark 1)**: Sections III-B, IV-C, and V-C display Monte Carlo simulation plots alongside the analytical curves, and Section V-B Remark 1 notes numerical evaluation in Matlab via `integral` and `integral2` (with `inf` or a finite upper cutoff); the underlying analytical formulas, improper-integral integrability results (`integrableOn_exp_neg_add_const_mul_gTheta`, `integrable_cellular_avg_aoi`, `integrableOn_exp_neg_add_const_mul_GTheta_var`), and moment identities are proved in the modules below.

## Module Map

| Module | Source Coverage | Main Declarations |
| :--- | :--- | :--- |
| [`StochasticTools.lean`](Papers/arxiv_2303_03895/StochasticTools.lean) | Appendices C–E | `Plane`, `planeLebesgue`, `lintegral_radial_plane`, `realChoose_eq_gamma_div`, `integral_rpow_div_add_gamma`, `hasSum_bipolar_var_series`, `poisson_pgfl_le_one`, `poisson_pgfl_ge_one`, `exp_integral_log_sum_dirac` |
| [`ConditionalAoI.lean`](Papers/arxiv_2303_03895/ConditionalAoI.lean) | Sections II–III, IV-B.5, Appendices A–B | `conditionalAvgAoI`, `conditionalQuadAoI`, `fsaAoI`, `conditional_avg_aoi_ae_tendsto`, `conditional_quad_aoi_ae_tendsto`, `conditional_tx_power_ae_tendsto`, `exists_fsa_renewal_process` |
| [`RayleighSIR.lean`](Papers/arxiv_2303_03895/RayleighSIR.lean) | Sections III-A.1, IV-A–B, V-A–B, Appendix C | `fsaActiveMeasure`, `rayleigh_sir_exceedance_prob`, `bipolar_cond_success_prob`, `cellular_cond_success_prob`, `maxPowerTransmit`, `maxPower_cellular_cond_success_prob`, `exists_rayleigh_fsa_channel` |
| [`PoissonBipolar.lean`](Papers/arxiv_2303_03895/PoissonBipolar.lean) | Section IV, Appendices D–E | `bipolar_avg_aoi`, `bipolar_var_aoi`, `bipolar_sa_var_aoi`, `bipolar_sa_avg_aoi`, `tendsto_bipolarSAAvgAoI_nhdsGT_zero`, `tendsto_bipolarSAAvgAoI_nhdsLT_one`, `bipolarQ1_neg_case_a`, `bipolarQ1_neg_case_b`, `bipolar_avg_aoi_ge_amgm`, `hasDerivAt_bipolarAvgAoI_eq_y`, `bipolar_spatial_throughput`, `bipolar_throughput_max_not_aoi_min`, `bipolar_var_aoi_eq_sa_add_Q2` |
| [`PoissonCellularKernel.lean`](Papers/arxiv_2303_03895/PoissonCellularKernel.lean) | Section V-A–B, Appendix F | `voronoiSensorMeasure`, `condSensorKernel`, `isMarkovKernel_condSensorKernel`, `cellularMarkedIntensity`, `lintegral_cellular_radial_reduction`, `integral_cellular_cond_reduction` |
| [`PoissonCellularAvg.lean`](Papers/arxiv_2303_03895/PoissonCellularAvg.lean) | Section V-B, Appendix F | `gTheta`, `gTheta_le_const_add_rpow`, `integrableOn_exp_neg_add_const_mul_gTheta`, `integrable_cellular_mu`, `cellular_mean_mu`, `integrable_cellular_inv_mu`, `cellular_mean_inv_mu`, `cellularAvgAoIFormula`, `integrable_cellular_avg_aoi`, `cellular_avg_aoi` |
| [`PoissonCellularApprox.lean`](Papers/arxiv_2303_03895/PoissonCellularApprox.lean) | Section V-B (Corollary 2), Appendix G | `nearestBSMeasure`, `indepMarkedIntensity`, `cellular_marked_ppp_avg_aoi`, `cellular_no_power_control_avg_aoi_lt_one`, `cellular_no_power_control_inv_mu_eq_top`, `cellular_marked_ppp_full_inv_avg_aoi` |
| [`PoissonCellularSpecial.lean`](Papers/arxiv_2303_03895/PoissonCellularSpecial.lean) | Section V-B.1–4 | `cellularSAAvgAoIFormula`, `cellular_sa_avg_aoi`, `cellularQ2`, `cellular_avg_aoi_eq_sa_add_Q2`, `cellularQ2_two_neg_iff`, `gTheta_zero_eps`, `cellular_voronoi_no_power_control_avg_aoi_lt_one`, `fullInvIntegral`, `gTheta_one_eps`, `cellular_full_inv_avg_aoi` |
| [`PoissonCellularMaxPower.lean`](Papers/arxiv_2303_03895/PoissonCellularMaxPower.lean) | Section V-B.5 | `maxPowerCellularMuOfMeasure`, `maxPowerCapConst`, `gThetaMaxPower`, `gThetaMaxUncapped`, `gThetaMaxCapCorr`, `maxPower_cellular_avg_aoi`, `maxPower_cellular_avg_aoi_piecewise`, `maxPower_cellular_inv_mu_eq_top` |
| [`PoissonCellularVar.lean`](Papers/arxiv_2303_03895/PoissonCellularVar.lean) | Section V-B (Theorem 6, Corollary 3) | `GTheta`, `GTheta_eq_gTheta`, `cellular_mean_inv_mu_sq`, `cellularVarAoIFormula`, `cellular_var_aoi`, `cellularSAVarAoIFormula`, `cellular_sa_var_aoi`, `exists_joint_cellular_and_bipolar_fsa_network` |

## Upstream Carrier Reuse

Point processes use `TauCeti.Probability.IsPoissonRandomMeasure`, `MeasureTheory.Measure.poissonLaw`, and `MeasureTheory.Measure.laplaceFunctional_poissonLaw` from `TauCeti`. Planar geometry, renewal-reward strong laws, Radon–Nikodym kernels, exponential/geometric/uniform distributions, and Gamma/Beta integrals use canonical `Mathlib` types and theorems.

## Formalization Notes

The items below document mathematical statement discrepancies observed when formalizing compiled results in `FSA_final_1.tex` (`arXiv:2303.03895v1`). Every item is accompanied by a compiling counterexample on genuine Poisson random measure realizations and a proved repaired formula in `Papers/arxiv_2303_03895/`.

### 1. Poisson Bipolar AoI Variance Constant Term and `Q₂` Comparison

- **Compiled source**: Section IV-B, Theorem 4 (Eq. (19), lines 743–750; note that the source `.tex` reuses the TeX label `the:bipo_var` for both Theorem 4 and Theorem 6) and Eq. (21) (lines 785–791) of `FSA_final_1.tex` (`arXiv:2303.03895v1`).
- **Discrepancy**:
  1. Expanding $\mathbb{E}[\Delta_0^2] - (\mathbb{E}[\Delta_0])^2$ from Theorems 1–2 yields the constant term $\frac{F(F - 1)}{2} - \left(\frac{1 - F}{2}\right)^2 = \frac{F^2 - 1}{4}$, whereas Eq. (19) prints $\frac{F^2 + 2F - 3}{4} = \frac{F^2 - 1}{4} + \frac{F - 1}{2}$. For all $F > 1$, the printed variance exceeds the true variance by $\frac{F - 1}{2}$.
  2. In Eq. (21), $Q_2$ uses $-\bigl(\frac{F^2 - 1}{12 \beta} e^{-C / \beta} - \frac{F}{2}\bigr)^2 + \frac{2F^2 + 2F - 3}{4}$ instead of $-\bigl(\frac{(F^2 - 1)\eta}{12 F} e^{-C \eta / F} - \frac{F}{2}\bigr)^2 + \frac{2F^2 - 1}{4}$ and omits the cross-term $-\frac{F^2 - F}{\eta} \exp\!\bigl(C \frac{\eta}{F}(1 - \frac{\eta}{F})^{\delta - 1}\bigr)$.
- **Counterexamples & Repairs**:
  - `bipolar_var_aoi` (repaired Theorem 4) and `bipolar_var_aoi_source_erratum_counterexample` in [`PoissonBipolar.lean`](Papers/arxiv_2303_03895/PoissonBipolar.lean), evaluating to exact discrepancy $-\frac{1}{2}$ on `(planeLebesgue 1).poissonLaw` at $(\lambda, r, \theta, \alpha, \eta, F) = (1, 1, 1, 4, \frac{1}{2}, 2)$.
  - `bipolar_var_aoi_eq_sa_add_Q2` and `bipolar_var_Q2_source_erratum_counterexample` in [`PoissonBipolar.lean`](Papers/arxiv_2303_03895/PoissonBipolar.lean).

### 2. Corollary 2: Constant `C₂` and `ε = 0` Series Convergence

- **Compiled source**: Section V-B, Corollary 2 (Eq. (29), lines 955–964) and Appendix G (lines 1484–1501) of `FSA_final_1.tex` (`arXiv:2303.03895v1`).
- **Discrepancy**:
  1. Line 964 defines $C_2 = \frac{\lambda_{\mathrm{s}}}{\lambda_{\mathrm{d}}} \frac{\eta}{F} (1 - \frac{\eta}{F}) \theta^\delta \Gamma(1 - \delta) \Gamma(1 + \delta) \Gamma(1 + \epsilon)$, replacing the factor $(1 - \frac{\eta}{F})^{\delta - 1}$ derived in Appendix G (lines 1490, 1498) by $(1 - \frac{\eta}{F})^1$. Because $0 < 1 - \frac{\eta}{F} < 1$ and $\delta - 1 < 0 < 1$, $(1 - \frac{\eta}{F}) < (1 - \frac{\eta}{F})^{\delta - 1}$ for all $0 < \eta < F$ and $\alpha > 2$.
  2. The power-series expansion $\sum_{n=0}^\infty \frac{\Gamma(1 + (1-\epsilon)n)}{n!}\bigl(\frac{F^2-1}{12F}\eta(-C_1)^n + \frac{F}{\eta}C_2^n\bigr)$ is stated without excluding $\epsilon = 0$ (or requiring $C_2 < 1$ at $\epsilon = 0$); at $\epsilon = 0$, $\Gamma(1 + n) = n!$ and the series diverges whenever $1 \le C_2$.
- **Counterexample & Repair**: `cellular_marked_ppp_avg_aoi`, `not_summable_cellular_cor2_series_at_zero`, and `cellular_cor2_source_erratum_counterexample` in [`PoissonCellularApprox.lean`](Papers/arxiv_2303_03895/PoissonCellularApprox.lean), realized on `(indepMarkedIntensity 1 1).poissonLaw` at $(\lambda_{\mathrm{s}}, \lambda_{\mathrm{d}}, \theta, \alpha, \eta, F) = (1, 1, 1, 4, \frac{1}{2}, 1)$.

### 3. Section V-B.3: No Power Control (`ε = 0`) Voronoi vs. Independent-PPP Factor `4/5`

- **Compiled source**:
  - Section V-B.3, Eq. (33) (lines 1007–1021) of `FSA_final_1.tex` (`arXiv:2303.03895v1`).
  - Compared against Section V-B, Theorem 5 (lines 932–945) of `FSA_final_1.tex` (`arXiv:2303.03895v1`).
- **Discrepancy**: Printed Eq. (33) uses $\frac{\lambda_{\mathrm{s}}}{\lambda_{\mathrm{d}}} \Omega_\delta \frac{\eta}{F}$ without the factor $\frac{4}{5}$, matching the independent marked-PPP model of Corollary 2 (`nearestBSMeasure` + `indepMarkedIntensity`) at $\epsilon = 0$. Specializing Theorem 5 itself (`voronoiSensorMeasure` + `cellularMarkedIntensity`) at $\epsilon = 0$ instead evaluates $g_\theta(0) = \frac{4}{5} m^{\delta - 1} \Omega_\delta z$, yielding an extra factor $\frac{4}{5}$ multiplying $\frac{\lambda_{\mathrm{s}}}{\lambda_{\mathrm{d}}} \Omega_\delta \frac{\eta}{F}$.
- **Formalizations & Comparison**: Both regimes are formalized: `cellular_no_power_control_avg_aoi_lt_one` (independent PPP, matching Eq. (33)) in [`PoissonCellularApprox.lean`](Papers/arxiv_2303_03895/PoissonCellularApprox.lean), `cellular_voronoi_no_power_control_avg_aoi_lt_one` (Voronoi specialization of Theorem 5) in [`PoissonCellularSpecial.lean`](Papers/arxiv_2303_03895/PoissonCellularSpecial.lean), and the strict comparison `cellular_voronoi_vs_nearestBS_no_power_control_discrepancy` at $(\lambda_{\mathrm{s}}, \lambda_{\mathrm{d}}, \theta, \alpha, \eta, F) = (\frac{1}{4}, 1, 1, 4, \frac{1}{2}, 1)$.

### 4. Section V-B.4: Full Path Inversion (`ε = 1`) Exact and Approximated Equations

- **Compiled source**: Section V-B.4, exact Eq. (34) (lines 1029–1033) and approximated Eq. (35) (lines 1036–1040) of `FSA_final_1.tex` (`arXiv:2303.03895v1`).
- **Discrepancy**:
  1. In Eq. (34), the first exponential carries $+\frac{4}{5}$ instead of $-\frac{4}{5}$, and both double-integral denominators print $s^\delta / \theta$ (with $\delta = 2/\alpha$) instead of $1 / (\theta s^{\alpha / 2})$. Because $s^\delta / \theta \le 1 / \theta$ on $s \in (0, 1)$, the printed double integral over $(0, \infty) \times (0, 1)$ diverges to $+\infty$ for every $\theta > 0, \alpha > 2, m > 0$.
  2. In Eq. (35), specializing Corollary 2 at $\epsilon = 1$ gives $\Gamma(1 + \epsilon) = \Gamma(2) = 1$, whereas printed Eq. (35) writes a spurious factor of $2$ in both exponential arguments.
- **Counterexamples & Repairs**:
  - `cellular_full_inv_avg_aoi` and `cellular_full_inv_source_erratum_counterexample` in [`PoissonCellularSpecial.lean`](Papers/arxiv_2303_03895/PoissonCellularSpecial.lean) (proving divergence of the printed integral and strict inequality on `(cellularMarkedIntensity 1 1 _).poissonLaw` at $F = 2, \eta = 1$ even after repairing the denominator).
  - `cellular_marked_ppp_full_inv_avg_aoi` and `cellular_full_inv_approx_source_erratum_counterexample` in [`PoissonCellularApprox.lean`](Papers/arxiv_2303_03895/PoissonCellularApprox.lean).

### 5. Section V-B.5: Truncated Maximum-Power Cellular Average AoI

- **Compiled source**: Section V-B.5, Eqs. (37)–(39) (lines 1055–1076) of `FSA_final_1.tex` (`arXiv:2303.03895v1`).
- **Discrepancy**:
  1. Printed Eq. (37) states the maximum-power average AoI unconditionally without any spatial-contention convergence condition, whereas `maxPower_cellular_inv_mu_eq_top` proves that $\mathbb{E}[(\mu_0^\Phi)^{-1}]$ diverges to $+\infty$ whenever $1 \le \frac{4}{5} e^{-C_\epsilon} \frac{\lambda_{\mathrm{s}}}{\lambda_{\mathrm{d}}} \Omega_\delta \frac{\eta}{F}(1 - \frac{\eta}{F})^{\delta - 1}$. Accordingly, the finite-AoI theorems (`maxPower_cellular_avg_aoi`, `maxPower_cellular_avg_aoi_piecewise`) enforce the subcriticality hypothesis $\frac{4}{5} \frac{\lambda_{\mathrm{s}}}{\lambda_{\mathrm{d}}} \Omega_\delta \frac{\eta}{F}(1 - \frac{\eta}{F})^{\delta - 1} < 1$.
  2. Algebraically, printed Eq. (37) omits the density-activity factor $\frac{\lambda_{\mathrm{s}}}{\lambda_{\mathrm{d}}} \frac{\eta}{F}$ (and the minus sign in the first-moment exponent), writes $\frac{F^2 - 1}{12} \eta$ instead of $\frac{F^2 - 1}{12 F} \eta$, passes $m = 0$ (and $m = 1$ on $[C_\epsilon, \infty)$) and $b = -1$ into the inverse-moment correction, includes a spurious $1 - e^{-(48/25) z q}$ factor, inverts the SNR terms inside the cap-correction integral, and writes lower integration limits $C_\epsilon z^n$ instead of $q > C_\epsilon / z$ and $s \in (C_\epsilon / (z q), 1)$.
- **Counterexample & Repairs**: `maxPower_cellular_avg_aoi`, `maxPower_cellular_avg_aoi_piecewise`, `maxPower_cellular_inv_mu_eq_top`, and `maxPower_cellular_source_erratum_counterexample` in [`PoissonCellularMaxPower.lean`](Papers/arxiv_2303_03895/PoissonCellularMaxPower.lean), showing both unconditional divergence to $+\infty$ above threshold and strict monotonicity in $\lambda_{\mathrm{s}}$ on genuine cellular PPPs at $\lambda_{\mathrm{s}} \in \{\frac{1}{20}, \frac{1}{10}\}$ against the $\lambda_{\mathrm{s}}$-independent printed formula.

### 6. Theorem 6 and Corollary 3: Poisson Cellular AoI Variance and SA Specialization

- **Compiled source**: Section V-B, Theorem 6 (Eq. (40), lines 1081–1090; statement at lines 1099–1107, which reuses the TeX label `the:bipo_var` from Theorem 4) and Corollary 3 (Eq. (43), lines 1126–1135) of `FSA_final_1.tex` (`arXiv:2303.03895v1`).
- **Discrepancy**:
  1. In both Eqs. (40) and (43), the $g_\theta$-reduction tuples $(1 - \frac{\eta}{F}, 1, 0, 0, 0, 0)$ and $(1, 1, 0, 0, 0, 0)$ print $\varrho = 0$, making the $G_\theta$ sub-denominator $c(d + W)^l + \varrho = 0$ identically; setting $\varrho = 1$ recovers $g_\theta$.
  2. Even with $\varrho = 1$, Eqs. (40) and (43) multiply $G_\theta$ in the $\frac{2 F^2}{\eta^2}$ term by $2 \frac{\eta}{F}$ instead of $\frac{\eta}{F}$, place $e^{-2z}$ terms inside a single outer $\int_0^\infty \cdots \mathrm{d}z$ integral rather than squaring and multiplying separate unconditional $z$-integrals from $(\mathbb{E}[\Delta_0])^2$ (adding a cross-term $G_\theta((1-\frac{\eta}{F}, 1, 1, 1, -1, 0), \dots)$), flip the minus sign in the $\frac{(F^2 - 1)\eta}{12}$ exponent, and print $\frac{F^2 + 2F - 3}{4}$ instead of $\frac{F^2 - 1}{4}$.
- **Counterexamples & Repairs**: `cellular_var_aoi`, `cellular_var_aoi_source_erratum_counterexample`, `cellular_sa_var_aoi`, and `cellular_sa_var_aoi_source_erratum_counterexample` in [`PoissonCellularVar.lean`](Papers/arxiv_2303_03895/PoissonCellularVar.lean), refuting both the literal ($\varrho = 0$) and $\varrho = 1$-patched printed formulas on `(cellularMarkedIntensity 1 1 _).poissonLaw`.
