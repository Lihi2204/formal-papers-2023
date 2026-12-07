# An Optimal Periodic Dividend and Risk Control Problem for an Insurance Company (`arXiv:2312.17131v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark Kelbert and Harold A. Moreno-Franco, *An Optimal Periodic Dividend and Risk Control Problem for an Insurance Company*, `arXiv:2312.17131v2` (manuscript `Document_5.tex`).

## Source & Attribution

- **Title**: *An Optimal Periodic Dividend and Risk Control Problem for an Insurance Company*
- **Author(s)**: Mark Kelbert, Harold A. Moreno-Franco (`arXiv:2312.17131v2`; `arXiv:2312.17131v1` additionally listed Nikolai P. Pogorelov)
- **Copyright**: Copyright © 2023 Mark Kelbert, Harold A. Moreno-Franco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.17131 (`arXiv:2312.17131v2`); arXiv `math.OC`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, construction, lemma, proposition, theorem, and remark in Sections 2–3 of `Document_5.tex` (`arXiv:2312.17131v2`), together with the asymptotic limit results of Remark 8 (detailed in Section 4 of `arXiv:2312.17131v1`), is formalized in `namespace Papers.arxiv_2312_17131` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Minor repairable source discrepancies**: A missing minus sign in `c_{3,3}(\widehat{M}_\gamma)` in Eq. `(3.46)` (`\label{c8.1}`) of `Document_5.tex` (`arXiv:2312.17131v2`), together with two minor typographical discrepancies present only in `arXiv:2312.17131v1` (an inconsistent `x_\gamma = \bar{f}_0(\alpha_\gamma)` summary sentence in Section 3.1.2 and `x - b` instead of `x - \hat{x}` in the cheap critical solution in Section 4.2), are documented in [Formalization Notes](#formalization-notes) with machine-checked counterexample theorems and repaired formulas; all downstream theorems are proved for the repaired formulas.
- **Section 4 (Numerical results)**: Table 1's three parameter regimes (`(0.5, 0.3, 1.2, 0.2)`, `(1.5, 0.3, 0.8, 0.5)`, `(1.5, 0.5, 0.7, 0.7)`) are instantiated as non-vacuity theorems (`optimal_table1_nonvacuity`, `erratum_c8_1_sign_error_table1_row2`, `erratum_x_gamma_fBar_zero_lt_table1_row2`, `erratum_cheapCriticalSol_x_sub_b`). Figures 1–3 (`mr_1.eps`, `lr_1.eps`, `cr_1.eps`) are numerical plots illustrating the analytical curves proved in Section 3 and contain no additional mathematical claims.

## Module Map

### Problem Setup, ODEs, and Explicit HJB Solutions (Sections 2–3 & Remark 8)

| Module | Main Contents & Paper Correspondence |
|---|---|
| `ProblemSetup.lean` | HJB equation `\eqref{eq1}`, NLPDS `\eqref{eq4.1}`–`\eqref{eq4.3}`, feedback thresholds `maxRetentionThreshold` (`x_\gamma`), `dividendBarrierThreshold` (`b_\gamma`), `optimalRetentionFeedback`, Lemma 2.1 (`lmax1`) / Remark 2 (`sol1`) / NLPDS equivalence (`p1`), controlled surplus SDE, admissible & periodic barrier strategies, `expectedNpv`, `valueFunction`, admissibility existence. |
| `PiecewiseSmoothFit.lean` | `etaBar` (`\bar{\eta} = 2\sigma^2/\mu^2`), `C^2` piecewise smooth-fit gluing helpers across one and two knots. |
| `ReinsuranceGamma.lean` | Gamma-type density `reinsuranceGammaPdf` (`g`), CDF `reinsuranceGammaCdf` (`G`), inverse CDF `reinsuranceGammaCdfInv`, and monotonicity/asymptotic properties used in Section 3.1.2 and 3.2. |
| `NonCheapHighMargin.lean` | Section 3.1.1 (`\mu \ge 2\eta`): characteristic roots `\theta_1, \theta_2, \lambda_\gamma`, `h_1`, `g_1`, `f_1`, `\gamma_0`, Proposition `pr1`, Lemmas `l1` and `l2`, Proposition `T1` (`highMarginSol` for `\gamma > \gamma_0` and `highMarginZeroBarrierSol` for `\gamma \le \gamma_0`). |
| `NonCheapLowMarginHighGamma.lean` | Section 3.1.2 (`\eta < \mu < 2\eta`, `\gamma > \gamma_1`): `\bar{x}`, `h_2`, `g_2`, `\gamma_1`, Proposition `pr2`, Remark `rem_c5_2`, Lemma `l3`, Proposition `T2` (`lowMarginHighGammaSol`, `0 < \bar{x} < b_\gamma`). |
| `NonCheapLowMarginThresholds.lean` | Section 3.1.2 (`\eta < \mu < 2\eta`, `0 < \gamma < \gamma_1`): Lemma `l4`, Remark `rem3_13`, `\gamma_2` (`gamma2Threshold`), `lowMarginM2`, and zero-barrier parameter `lowMarginZeroBarrierM` (`M_\gamma`). |
| `NonCheapLowMarginRoots.lean` | Section 3.1.2 root-finding: `lowMarginF6` (`f_6`), `lowMarginZeroGammaM` (`M_0`), `lowMarginBMax` (`b_{\max}`), and parametric inverse `fBarFunc` (`\bar{f}_\beta`). |
| `NonCheapLowMarginLowGammaSol.lean` | Section 3.1.2 explicit candidate solutions: `lowMarginZeroBarrierSol` (repaired `\eqref{c8.1}`), `lowMarginZeroBarrierSolPrinted`, and `lowMarginLowGammaSol` (`\eqref{c8}`). |
| `NonCheapLowMarginLowGammaProps.lean` | Section 3.1.2 Proposition `T3` (`T3_low`, `T3_mid`, `T3`) and counterexample theorems `erratum_c8_1_sign_error`, `erratum_c8_1_sign_error_table1_row2`, `erratum_x_gamma_fBar_zero_lt`, `erratum_x_gamma_fBar_zero_lt_table1_row2`. |
| `CheapHighGamma.lean` | Section 3.2 (`\eta = \mu`, `\gamma > \bar{\gamma}_1`): `\hat{x}`, `h_3`, `g_4`, `\bar{\gamma}_1`, Proposition `pr4`, Lemma `l3_1`, Proposition `T2_1` (`cheapHighGammaSol`, `0 < \hat{x} < b_\gamma`). |
| `CheapLowGamma.lean` | Section 3.2 (`\eta = \mu`, `0 < \gamma < \bar{\gamma}_1`): Proposition `prop5`, `rem_cheapLowGammaSol`, Proposition `prop6` (`cheapLowGammaSol`, `0 < b_\gamma < x_\gamma`). |
| `AsymptoticHighAndCheap.lean` | Remark 8 (detailed in `v1` Section 4.1.1 & 4.2): `\mu \ge 2\eta` and cheap `\eta = \mu` `\gamma \uparrow \infty` singular limits, critical `\gamma = \bar{\gamma}_1` solution `cheapCriticalSol`, two-sided limits, and `erratum_cheapCriticalSol_x_sub_b`. |
| `AsymptoticLowMargin.lean` | Remark 8 (detailed in `v1` Section 4.1.2, `\eta < \mu < 2\eta`): singular limit `\gamma \uparrow \infty`, critical `\gamma = \gamma_1` solution `lowMarginCriticalSol`, right-side limit `\gamma \downarrow \gamma_1`, and threshold limits as `\gamma \uparrow \gamma_1` and `\gamma \downarrow \gamma_2`. |
| `AsymptoticLowMarginLeft.lean` | Remark 8 (detailed in `v1` Section 4.1.2, `\eta < \mu < 2\eta`, `\gamma \uparrow \gamma_1`): critical coefficient identity `c_{2,3}(\bar{x}) = c_{3,2}(1)`, threshold limits `b_\gamma \to \bar{x}` and `x_\gamma \to \bar{x}`, and pointwise convergence `v_{\gamma, b_\gamma}(x) \to v_{\gamma_1, \bar{x}}(x)` for all `x \ge 0`. |

### Stochastic Model, Controlled Barrier SDE, and Verification Theorem (Section 2)

| Module | Main Contents & Paper Correspondence |
|---|---|
| `Verification/BrownianPoissonModel.lean` | Canonical Brownian–Poisson probability space `IsBrownianPoissonSetup`, existence `exists_brownianPoissonSetup`, filtration null augmentation, and Poisson arrival time sequence `T_i`. |
| `Verification/FeedbackLipschitz.lean` | Global Lipschitz and linear-growth bounds for the optimal retention feedback `u^*(x)` and drift/diffusion coefficients. |
| `Verification/PoissonCompensator.lean` | Compensated Poisson martingales `N^\gamma_t - \gamma t` and discounted jump-integral identities. |
| `Verification/PoissonMaximal.lean` | Maximal inequalities and `L^p` / exponential integrability estimates for Poisson jump counts and Brownian suprema. |
| `Verification/BarrierSDEHelpers.lean` | Inter-arrival SDE helpers and pathwise concatenation across Poisson observation times `T_i`. |
| `Verification/BarrierSDE.lean` | Strong existence of the periodic barrier controlled surplus SDE `\eqref{SDE3}` and admissibility (`exists_isPeriodicBarrierStrategy`). |
| `Verification/BarrierSDEUniqueness.lean` | Pathwise uniqueness of the inter-arrival controlled SDE. |
| `Verification/VerificationItoHelpers.lean` | Discounted Itô / Meyer–Itô formula with Poisson jumps on `[0, \tau_{a,b} \wedge t]` and local-martingale stopping. |
| `Verification/VerificationTheorem.lean` | Stopped HJB supermartingale inequality and barrier martingale identity on bounded intervals `[a, b]`. |
| `Verification/MainVerification.lean` | Theorem 2.2 (`ver0`, `ver0_ambientNullAugmentation`, `ver0_on_canonicalSetup`), `ver5_ineq`, `valueFunction_le_of_isHjbSolution`, `ver5_barrier_eq`, and `expectedNpv_barrier_eq_of_isHjbSolution`. |
| `OptimalStrategies.lean` | End-to-end optimal strategy theorems (`optimal_nonCheapHighMargin`, `optimal_nonCheapLowMarginHighGamma`, `optimal_nonCheapLowMarginCritical`, `optimal_nonCheapLowMarginLowGamma`, `optimal_cheapHighGamma`, `optimal_cheapCritical`, `optimal_cheapLowGamma`, `optimal_complete_classification`, and `optimal_table1_nonvacuity`). |

## Verification

Build and check the full formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2312_17131'
```

## Formalization Notes

This section records verified mathematical discrepancies found in the source manuscript `Document_5.tex` (`arXiv:2312.17131v2`) of Mark Kelbert and Harold A. Moreno-Franco, *An Optimal Periodic Dividend and Risk Control Problem for an Insurance Company*, as well as two additional typographical slips present only in `arXiv:2312.17131v1` (`OPR_one_barrier_claims_12_12_23.tex`). All three discrepancies are minor, repairable typographical slips; each is accompanied by a machine-checked counterexample theorem under standard Lean axioms and a verified repair used in all downstream proofs.

---

### 1. Missing minus sign in `c_{3,3}(\widehat{M}_\gamma)` in Eq. `(3.46)` (`\label{c8.1}`, Section 3.1.2)

- **Source location**: `Document_5.tex` (`arXiv:2312.17131v2`), Eq. `(3.46)` (`\label{c8.1}`) in Section 3.1.2 (also present in `arXiv:2312.17131v1`).
- **Printed claim**: For `\eta < \mu < 2\eta` and `\gamma \in (0, \gamma_2)`, the zero-barrier candidate value function on `(0, x_0)` is printed with coefficient `c_{3,3}(M_\gamma)` alongside `H_{-M_\gamma}(\mathrm{e}^{\hat{\varphi}^{-1}(x)})`.
- **Discrepancy**: Because `\hat{\varphi}(M_\gamma) = 0`, evaluating the printed expression as `x \downarrow 0` gives `\hat{\varphi}^{-1}(x) \to M_\gamma` and `H_{-M_\gamma}(\mathrm{e}^{M_\gamma}) = 0`, so
  $$\lim_{x \downarrow 0} v_{\gamma, 0}^{\mathrm{printed}}(x) = \frac{\mathrm{e}^{-M_\gamma}}{\delta + \gamma}\left(\frac{g(\mathrm{e}^{M_\gamma})\mathrm{e}^{M_\gamma}}{\bar{\eta}}\, c_{3,3}(M_\gamma) - (\mu - \eta)\right).$$
  With the definition `c_{3,3}(\beta) = \bar{\eta}(\mu - \eta) / (\mathrm{e}^{-\beta} g(\mathrm{e}^{-\beta}))`, the boundary condition `v_{\gamma,0}(0+) = 0` requires `c_{3,3}(-M_\gamma)`, whereas `c_{3,3}(-M_\gamma) < c_{3,3}(M_\gamma)` whenever `M_\gamma > 0`, making the right-hand limit strictly positive and violating `v(0) = 0`.
- **Formalized counterexamples**:
  - `Papers.arxiv_2312_17131.erratum_c8_1_sign_error` (`NonCheapLowMarginLowGammaProps.lean`): proves `c33Coeff δ σ μ η γ (-Mγ) < c33Coeff δ σ μ η γ Mγ` and `∃ L > 0, Tendsto (lowMarginZeroBarrierSolPrinted δ σ μ η γ) (𝓝[>] 0) (𝓝 L)` for all `\delta, \sigma, \eta > 0`, `\eta < \mu < 2\eta`, and `\gamma \in (0, \gamma_2)`.
  - `Papers.arxiv_2312_17131.erratum_c8_1_sign_error_table1_row2` (`NonCheapLowMarginLowGammaProps.lean`): concrete instantiation on Table 1 Row 2 (`\delta = 3/2, \sigma = 3/10, \mu = 4/5, \eta = 1/2, \gamma = \gamma_2 / 2`).
- **Repair**: Replace `c_{3,3}(M_\gamma)` by `c_{3,3}(-M_\gamma)` (`lowMarginZeroBarrierSol` in `NonCheapLowMarginLowGammaSol.lean`). With this repair, `v_{\gamma,0}(0+) = 0` holds and Proposition `T3` (ii) and `optimal_nonCheapLowMarginLowGamma` are proved.

---

### 2. Threshold formula `x_\gamma = \bar{f}_0(\alpha_\gamma)` in the Section 3.1.2 *Optimal strategy* summary (`v1` only)

- **Source location**: `OPR_one_barrier_claims_12_12_23.tex:787` (`arXiv:2312.17131v1` only; this summary paragraph was removed in `Document_5.tex` / `arXiv:2312.17131v2`, where Proposition 3.10(ii) Eq. `(3.48)` `\label{bar_x_2}` correctly gives `b_1^\gamma = \hat{f}_{-\widehat{M}_\gamma}(\alpha_\gamma)`).
- **Printed claim**: For `\mu < 2\eta` and `\gamma \in (0, \gamma_2]`, the prose summary writes `x_\gamma = \bar{f}_0(\alpha_\gamma)` (in contrast to Eq. `\eqref{bar_x_2}` at line 775 of Proposition `T3` (ii), which correctly writes `x_\gamma = \bar{f}_{-M_\gamma}(\alpha_\gamma)`).
- **Discrepancy**: For every `\gamma \in (0, \gamma_2)`, `M_\gamma > 0` and `\bar{f}_{-M_\gamma}(\alpha_\gamma) < \bar{f}_0(\alpha_\gamma)` strictly (equality holds only at `\gamma = \gamma_2`, where `M_{\gamma_2} = 0`).
- **Formalized counterexamples**:
  - `Papers.arxiv_2312_17131.erratum_x_gamma_fBar_zero_lt` (`NonCheapLowMarginLowGammaProps.lean`): proves `fBarFunc δ σ μ η γ (-Mγ) (alphaGamma δ σ μ η γ) < fBarFunc δ σ μ η γ 0 (alphaGamma δ σ μ η γ)` for all `\delta, \sigma, \eta > 0`, `\eta < \mu < 2\eta`, and `\gamma \in (0, \gamma_2)`.
  - `Papers.arxiv_2312_17131.erratum_x_gamma_fBar_zero_lt_table1_row2` (`NonCheapLowMarginLowGammaProps.lean`): concrete instantiation on Table 1 Row 2 (`\delta = 3/2, \sigma = 3/10, \mu = 4/5, \eta = 1/2, \gamma = \gamma_2 / 2`).
- **Repair**: Use `x_\gamma = \bar{f}_{-M_\gamma}(\alpha_\gamma)` (`lowMarginZeroBarrierXB`), matching Eq. `\eqref{bar_x_2}`, in Proposition `T3` (ii) and `optimal_nonCheapLowMarginLowGamma`.

---

### 3. Unbound offset `x - b` in the cheap-reinsurance critical solution at `\gamma = \bar{\gamma}_1` (`v1` only)

- **Source location**: `OPR_one_barrier_claims_12_12_23.tex:1018` (`arXiv:2312.17131v1` only, Section 4.2 displayed equation for `v_{\gamma, \hat{x}}(x)` as `\gamma \downarrow \bar{\gamma}_1`; in `Document_5.tex` / `arXiv:2312.17131v2`, Section 4 is Numerical results and the asymptotic discussion is condensed into Remark 8).
- **Printed claim**: On `(\hat{x}, \infty)`, the critical solution is printed as
  $$c_{4,2}(\hat{x})\,\mathrm{e}^{\lambda_{\bar{\gamma}_1}(x - \hat{x})} + \frac{\bar{\gamma}_1}{\bar{\gamma}_1 + \delta}\left[x - b + v_{\gamma,\hat{x}}(\hat{x}) + \frac{\mu}{\delta + \bar{\gamma}_1}\right],$$
  leaving an unbound `b` in place of `\hat{x}`.
- **Discrepancy**: Whenever `b \neq \hat{x}`, the printed formula shifts the right branch by `(\bar{\gamma}_1 / (\bar{\gamma}_1 + \delta))(\hat{x} - b) \neq 0`, creating a jump discontinuity at `\hat{x}` and violating the HJB equation.
- **Formalized counterexample**:
  - `Papers.arxiv_2312_17131.erratum_cheapCriticalSol_x_sub_b` (`AsymptoticHighAndCheap.lean`): proves that for all `\delta, \sigma, \mu > 0` and `b \neq \hat{x}`, `cheapCriticalSolPrinted δ σ μ b` differs from `cheapCriticalSol δ σ μ` on `[\hat{x}, \infty)` and is discontinuous at `\hat{x}`, and demonstrates on Table 1 Row 3 (`\delta = 3/2, \sigma = 1/2, \mu = 7/10`, `b = 0`) that `¬ isHjbSolution δ σ μ μ (gamma1BarThreshold δ σ μ) (cheapCriticalSolPrinted δ σ μ 0)`.
- **Repair**: Replace `x - b` with `x - \hat{x}` (`cheapCriticalSol` in `AsymptoticHighAndCheap.lean`). With this repair, `cheapCriticalSol_isHjbSolution`, `tendsto_cheapHighGammaSol_nhdsGT_gamma1Bar`, `tendsto_cheapLowGammaSol_nhdsLT_gamma1Bar`, and `optimal_cheapCritical` are proved.
