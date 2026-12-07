# Formalization of `arXiv:2308.08804v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled manuscript `R3.tex` (`arXiv:2308.08804v1`). Formal repairs and counterexamples are proved under standard Lean axioms on the canonical Rayleigh channel law `rayleighChannelLaw` in [`ExactSOP.lean`](Papers/arxiv_2308_08804/ExactSOP.lean), [`WeightedVsExactSOP.lean`](Papers/arxiv_2308_08804/WeightedVsExactSOP.lean), and [`ErrataCounterexamples.lean`](Papers/arxiv_2308_08804/ErrataCounterexamples.lean).

### 1. Marginal Factorization and Boundary $Z_n = 0$ in Equations (10) and (13)

- **Compiled location**: `R3.tex`, Section IV, Equations (10) (lines 184–197) and (13) (lines 241–248).
- **Note**:
  1. Equations (10) and (13) expand the secrecy outage probability as
     $$S_n = \mathbb{P}\{\gamma_{mn} < \gamma_{\mathrm{th}}\} S_n^i + \mathbb{P}\{\gamma_{mn} \ge \gamma_{\mathrm{th}}\} S_n^p,$$
     where $S_n^i$ and $S_n^p$ are the *unconditional* imperfect- and perfect-SIC outage probabilities (`sop1Weighted`, `sop2Weighted`). However, both the first-stage SIC indicator $\{\gamma_{mn} < \gamma_{\mathrm{th}}\}$ and the second-stage secrecy rate $R_{sn}$ depend on the same channel power gain $|h_n|^2$ (because $\gamma_{21}$ and $\gamma_{11[P]}$ are functions of $|h_1|^2$, and $\gamma_{12}$ and $\gamma_{22[P]}$ are functions of $|h_2|^2$), so the events are positively/negatively coupled rather than independent. By the monotonicity and positivity of the residual interference gap, the true proposed-model secrecy outage threshold at counterpart gain $y$ is $\max(W_n(y), W_n^p(y))$ (`ratio11Proposed_lt_iff_lt_max`, `ratio22Proposed_lt_iff_lt_max`), and `sop1Weighted` (resp. `sop2Weighted`) strictly underestimates `exactSOP1` (resp. `exactSOP2`) whenever $Z_n > 0$ and $\zeta > 0$ (`sop1Weighted_lt_exactSOP1`, `sop2Weighted_lt_exactSOP2`). Equality holds when $Z_n \le 0$ (`sop1Weighted_eq_exactSOP1_of_Z1_nonpos`, `sop2Weighted_eq_exactSOP2_of_Z2_nonpos`) or $\zeta = 0$.
  2. The piecewise case split in Equation (10) puts $\alpha \le 1 / (1 + \gamma_{\mathrm{th}})$ ($Z_1 \ge 0$) in the first branch $1 - \exp(-\gamma_{\mathrm{th}} / (Z_1 \lambda_1))$ and Equation (13) puts $\alpha \ge \gamma_{\mathrm{th}} / (1 + \gamma_{\mathrm{th}})$ ($Z_2 \ge 0$) in the first branch $1 - \exp(-\gamma_{\mathrm{th}} / (Z_2 \lambda_2))$. At equality $\alpha = 1 / (1 + \gamma_{\mathrm{th}})$ (resp. $\alpha = \gamma_{\mathrm{th}} / (1 + \gamma_{\mathrm{th}})$), $Z_n = 0$ puts $0$ in the denominator while the exact SIC failure probability equals $1$ (`sicFailProb1_eq`, `sicFailProb2_eq`).
- **Verified counterexamples**:
  - `sop1Weighted_lt_exactSOP1_witness` ($\alpha = 1/4, \rho_t = 2, \gamma_{\mathrm{th}} = 1, \zeta = 1/8, R_{s1}^{\mathrm{th}} = 0, \lambda_1 = 2, \lambda_2 = 1$), `sop1Weighted_lt_exactSOP1_section5` (Section V parameters $\alpha = 0.33, d_1 = 50, d_2 = 100, L_c = 1, e = 3, \rho_t = 10^7, \gamma_{\mathrm{th}} = 1, \zeta = 10^{-10}, R_{s1}^{\mathrm{th}} = 0.1$), and `sop2Weighted_lt_exactSOP2_witness` ($\alpha = 3/4, \rho_t = 2, \gamma_{\mathrm{th}} = 1, \zeta = 1/8, R_{s2}^{\mathrm{th}} = 0, \lambda_1 = 2, \lambda_2 = 1$).
  - `sop1_Z1_zero_boundary_witness` and `sop2_Z2_zero_boundary_witness` ($\alpha = 1/2, \gamma_{\mathrm{th}} = 1, \rho_t = 2, \lambda_1 = 2, \lambda_2 = 1$).
- **Formal repair**: Exact joint conditioning (`exactSOP1_eq_integral`, `exactSOP2_eq_integral`) with threshold $\max(W_n(y), W_n^p(y))$ and open-interval condition $Z_n > 0$ (`sicFailProb1_eq`, `sicFailProb2_eq`). Note that the high-SNR approximations Equations (16) and (19) still match `exactSOP1` and `exactSOP2` asymptotically as $\rho_t \to \infty$ (`tendsto_exactSOP1_sub_weightedAsy`, `tendsto_exactSOP2_sub_weightedAsy`).

### 2. Unclipped Denominator Sign Reversal in Equations (11) and (14)

- **Compiled location**: `R3.tex`, Section IV, Equations (11) (lines 202–208) and (14) (lines 251–254).
- **Note**: Expressing the unclipped imperfect-SIC SINR ratio condition $(1 + \gamma_{nn[P]}^i) / (1 + \gamma_{nm}) < \Pi_n$ globally on $|h_n|^2 \in [0, \infty)$ as the quadratic inequality $A_n (|h_n|^2)^2 + B_n |h_n|^2 + C_n < 0$ (or $|h_n|^2 < W_n$) clears the denominator $(\gamma_{\mathrm{th}} - \gamma_{mn}) \zeta + \rho_t^{-1}$. On $|h_n|^2 \ge 0$, that denominator remains strictly positive everywhere if and only if $Z_1 \zeta \le \alpha$ for $U_1$ (resp. $Z_2 \zeta \le 1 - \alpha$ for $U_2$). When $Z_1 \zeta > \alpha$ (resp. $Z_2 \zeta > 1 - \alpha$), the denominator vanishes at the pole $x_{\mathrm{pole},1} = (\gamma_{\mathrm{th}} \zeta + \rho_t^{-1}) / (Z_1 \zeta - \alpha)$ (resp. $x_{\mathrm{pole},2}$) and becomes negative for $|h_n|^2 > x_{\mathrm{pole},n}$, making $\gamma_{nn[P]}^i < 0$ and the ratio $< \Pi_n$ across the entire tail $(x_{\mathrm{pole},n}, \infty)$. Consequently, `imperfectRatioSOP1` exceeds `imperfectIntegralSOP1` by $\exp(-x_{\mathrm{pole},1} / \lambda_1) > 0$ (`imperfectRatioSOP1_eq_integral_add_pole`, `imperfectIntegralSOP1_lt_imperfectRatioSOP1`), and symmetrically for $U_2$ (`imperfectRatioSOP2_eq_integral_add_pole`, `imperfectIntegralSOP2_lt_imperfectRatioSOP2`). Inside the physical proposed-model imperfect-SIC region $\{\gamma_{mn} < \gamma_{\mathrm{th}}\}$, the gap $\gamma_{\mathrm{th}} - \gamma_{mn}$ is positive, so the denominator never flips sign in `exactSOP1` or `exactSOP2`.
- **Verified counterexamples**: `imperfectRatioSOP1_pole_witness` ($\alpha = 1/4, \rho_t = 10, \gamma_{\mathrm{th}} = 1, \zeta = 1, R_{s1}^{\mathrm{th}} = 0, \lambda_1 = 2, \lambda_2 = 1$, exact tail $\exp(-11/95)$), `imperfectRatioSOP2_pole_witness` ($\alpha = 3/4, \rho_t = 10, \gamma_{\mathrm{th}} = 1, \zeta = 1, R_{s2}^{\mathrm{th}} = 0, \lambda_1 = 2, \lambda_2 = 1$, exact tail $\exp(-22/95)$), and `imperfectRatioSOP1_pole_section5_compatible` ($\alpha = 0.33, d_1 = 50, d_2 = 100, \rho_t = 100, \gamma_{\mathrm{th}} = 1, \zeta = 1, R_{s1}^{\mathrm{th}} = 0.1$).
- **Formal repair**: Require $Z_1 \zeta \le \alpha$ (resp. $Z_2 \zeta \le 1 - \alpha$) for equality (`imperfectRatioSOP1_eq_integral`, `imperfectRatioSOP2_eq_integral`), or include the pole tail $\exp(-x_{\mathrm{pole},n} / \lambda_n)$ in the unclipped ratio probability (`imperfectRatioSOP1_eq_integral_add_pole`, `imperfectRatioSOP2_eq_integral_add_pole`); for the conditioned proposed model, use `exactSOP1_eq_integral` and `exactSOP2_eq_integral`.

### 3. Minor Notational Notes

- In `R3.tex`, line 152 writes $\gamma_{11[P]}$ where the context and Equation (9) refer to $\gamma_{22[P]}$.
- In `R3.tex`, the third lines of Equations (18) (line 310) and (21) (line 341) print $C_1$ and $C_2$ for the asymptotic coefficients $\widehat{C}_1$ and $\widehat{C}_2$ referenced on lines 303 and 334 (`quadC1Asy`, `quadC2Asy`).

## Source & Attribution

- **Title**: *Secrecy Outage Probability Analysis for Downlink Untrusted NOMA Under Practical SIC Error*
- **Author(s)**: Sapna Thapar, Deepak Mishra, Derrick Wing Kwan Ng, Ravikant Saini
- **Copyright**: Copyright © 2023 Sapna Thapar, Deepak Mishra, Derrick Wing Kwan Ng, Ravikant Saini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.08804 (`arXiv:2308.08804v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, constructions, remarks, asymptotic limits, and qualitative comparative statics in the compiled preprint (`R3.tex`, `arXiv:2308.08804v1`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2308_08804`.

- **Empirical simulations boundary**: Numerical Monte Carlo simulation curves (`10^6` random draws) and plot rendering in Section 5 (`figures/result1.eps`, `result2.eps`, `result3.eps`, `result4.eps`, `result6.eps`) are outside the theorem scope; all underlying mathematical monotonicity, asymptotic convergence, optimal power-allocation existence, and Section 5 parameter non-vacuity statements are formally proved (`ComparativeStatics.lean`, `AsymptoticSOP.lean`).
- **Compiled source discrepancies**: Two mathematical formula discrepancies in Section IV-A (Equations (10), (11), (13), and (14)) are documented with genuine-carrier counterexamples and adjusted formulations in `## Formalization Notes` and [`ErrataCounterexamples.lean`](Papers/arxiv_2308_08804/ErrataCounterexamples.lean).

## Probabilistic Carriers and Module Architecture

Channel vectors $(h_1, h_2) \in \mathbb{C}^2$ are modeled canonically via `TauCeti.Probability.properComplexGaussianMeasure 0 (rayleighChannelCov lam₁ lam₂)` (`rayleighChannelLaw`), yielding two-degree `TauCeti.Probability.chiMeasure` envelopes and independent `ProbabilityTheory.expMeasure` power gains $|h_1|^2, |h_2|^2$.

| Module | Compiled Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| [`ChannelAndRates.lean`](Papers/arxiv_2308_08804/ChannelAndRates.lean) | Section II | `pathLossMean`, `transmitSNR`, `rayleighChannelLaw`, Rayleigh envelopes, independent exponential power gains, 4 decoding orders (`card_decodingOrder`), `achievableRate`, `secrecyRate` |
| [`ResidualInterference.lean`](Papers/arxiv_2308_08804/ResidualInterference.lean) | Section III + Section II-B | Constant/fixed/proposed SINR-gap RI models (Equations (8), (9)), monotonicity, measurability, and optimality of $\mathbf{D}_2$ (`decodingOrderTwo_optimal_secrecyRate`) |
| [`OutageThresholds.lean`](Papers/arxiv_2308_08804/OutageThresholds.lean) | Section IV-A (Equations (11), (12)) | Strong-user thresholds $Z_1, K_1, A_1, B_1, C_1, V_1, W_1$, exact outage equivalence, and `imperfectPole1` denominator-pole split |
| [`WeakAndProposedThresholds.lean`](Papers/arxiv_2308_08804/WeakAndProposedThresholds.lean) | Section IV-A (Equations (14), (15), `[globecom]`) | Weak-user thresholds $A_2, B_2, C_2, W_2$, $1 - \alpha$ exchange symmetry, perfect-SIC $W_1^p, W_2^p$, and exact piecewise threshold $\max(W_n, W_n^p)$ |
| [`AsymptoticThresholds.lean`](Papers/arxiv_2308_08804/AsymptoticThresholds.lean) | Section IV-B (Equations (18), (21)) | Asymptotic coefficients/roots $\widehat{W}_n, \widehat{W}_n^p$, strict dominance $W_n < \widehat{W}_n$, and pointwise high-SNR limits `tendsto_quadW1_atTop`, `tendsto_quadW2_atTop` |
| [`ThresholdMonotonicity.lean`](Papers/arxiv_2308_08804/ThresholdMonotonicity.lean) | Sections IV-A & V | Monotonicity of $W_n, W_n^p, \max(W_n, W_n^p), \widehat{W}_n$ in $y, \Pi_n, \zeta, \gamma_{\mathrm{th}}$ and Borel measurability |
| [`ExactSOP.lean`](Papers/arxiv_2308_08804/ExactSOP.lean) | Section IV-A (Equations (10), (11), (13), (14)) | `sicFailProb{1,2}`, exact proposed SOPs `exactSOP{1,2}`, Fubini integral evaluations, and `imperfectRatioSOP{1,2}` pole-tail identities |
| [`WeightedVsExactSOP.lean`](Papers/arxiv_2308_08804/WeightedVsExactSOP.lean) | Section IV-A (Equations (10), (13), Remarks 1–2) | `[globecom]` `perfectSOP{1,2}`, marginal-weighted vs. exact underestimation (`sop{1,2}Weighted_lt_exactSOP{1,2}`), and $\gamma_{\mathrm{th}}, R_{sn}^{\mathrm{th}}$ monotonicity |
| [`AsymptoticSOP.lean`](Papers/arxiv_2308_08804/AsymptoticSOP.lean) | Section IV-B (Equations (16)–(20)) & Section V-C | Asymptotic SOP approximations, finite-SNR strict upper bounds, Lebesgue dominated convergence (`tendsto_exactSOP1_sub_weightedAsy`, `tendsto_exactSOP2_sub_weightedAsy`), error floor, and SNR-gap collapse |
| [`ComparativeStatics.lean`](Papers/arxiv_2308_08804/ComparativeStatics.lean) | Section V | Monotonicity in $\zeta$, $\rho_t$ ($\zeta = 0$), $\lambda_1, \lambda_2$, distance $d_2$, gain-contrast theorem, continuity in $\alpha \in (0, 1)$, optimal PA existence (`exists_isMinOn_exactSOP{1,2}_Icc`), and Section V benchmark non-vacuity |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2308_08804/ErrataCounterexamples.lean) | Section IV-A (Equations (10)–(14)) | Concrete `rayleighChannelLaw` counterexamples and general pole-tail theorems |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2308_08804'
lake exe axioms --module 'Papers.arxiv_2308_08804'
```
