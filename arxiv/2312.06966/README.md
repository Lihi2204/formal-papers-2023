# How Much Data is Needed for Channel Knowledge Map Construction?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, spatial channel prediction estimators, nearest-neighbor
distance distributions, analytical average mean square error (AMSE) formulas, and local parameter
estimation error analysis from **Xiaoli Xu and Yong Zeng**, *How Much Data is Needed for Channel
Knowledge Map Construction?* (`arXiv:2312.06966v1`).

## Formalization Notes

The notes below record five minor statement and derivation discrepancies identified in the compiled
source `CKMConstruction.tex` of **Xiaoli Xu and Yong Zeng**, *How Much Data is Needed for Channel
Knowledge Map Construction?* (`arXiv:2312.06966v1`), together with their compiling Lean 4
counterexamples and amended theorems in `namespace Papers.arxiv_2312_06966`.

---

### 1. Single-Nearest-Neighbor ($k = 1$) Shadowing Estimator Denominator (Eq. 8, Section III-B, lines 174–177)

- **Source location**: `CKMConstruction.tex`, Section III-B, lines 174–177 (Eq. 8), `arXiv:2312.06966v1`.
- **Note**: For general $k$, Section III-A defines the correlation matrix entries by
  $[\mathbf{R}_Q]_{ij} = \varepsilon(\|\mathbf{q}_i - \mathbf{q}_j\|)$ where
  $\varepsilon(h) = \alpha \exp(-h/\beta)$ (Eq. 4, line 140), and defines the MMSE shadowing
  estimator in Eq. (5) (line 155) by
  $\tilde{v}(\mathbf{q}) = \phi_Q^T(\mathbf{q})(\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k})^{-1}
  (\mathbf{y}_Q - K_{\mathrm{dB}} - n_{\mathrm{PL}}\mathbf{h})$. When $k = 1$,
  $\mathbf{R}_Q = [\varepsilon(0)] = [\alpha]$ and
  $(\mathbf{R}_Q + \sigma^2 \mathbf{I}_{1 \times 1})^{-1} = [(\alpha + \sigma^2)^{-1}]$. In line 174,
  the prose states $\mathbf{R}_Q = 1$ and displays Eq. (8) with
  denominator $1 + \sigma^2$:
  $$\tilde{v}(\mathbf{q}) = \frac{\alpha}{1 + \sigma^2}\exp\left(-\frac{d_{\min}}{\beta}\right)
  v(\mathbf{q}_1).$$
  Notice that the immediately following $k = 1$ MSE equation (Eq. 9, line 180)
  uses the true denominator $\alpha + \sigma^2$:
  $$\xi_{\mathrm{dB}}(\mathbf{q})|_{(k=1)} = \alpha + \sigma^2 -
  \frac{\alpha^2}{\alpha + \sigma^2}\exp\left(-\frac{2 d_{\min}}{\beta}\right).$$
- **Lean counterexample & amended statement (`Papers/arxiv_2312_06966/RandomCGM.lean`)**:
  - Repaired $k = 1$ specialization of Eq. (5): `estShadowing_fin_one` and
    `estShadowing_fin_one_eq_estShadowingK1` prove that for $k = 1$, `estShadowing` reduces to
    `estShadowingK1` with prefactor $\frac{\alpha}{\alpha + \sigma^2}$.
  - Counterexample under the paper's Section V benchmark parameters ($\alpha = 8$, $\beta = 30$,
    $\sigma^2 = 2 > 0$): `estShadowingK1_ne_printed`, `benchmark_estShadowingK1_ne_printed`, and
    `benchmark_estShadowing_fin_one_ne_printed` prove that at $d_{\min} = 0$ and unit residual, the
    true $k = 1$ MMSE estimator evaluates to $\frac{8}{8 + 2} = \frac{4}{5}$ whereas the printed
    expression `estShadowingK1Printed` evaluates to $\frac{8}{1 + 2} = \frac{8}{3} \ne \frac{4}{5}$
    (coinciding if and only if $\alpha = 1$, proved in `estShadowingK1_eq_printed_of_alpha_eq_one`).

---

### 2. Parenthesis Placement in Appendix A Evaluation of $\Xi(\lambda)$ (Appendix A, lines 552–553)

- **Source location**: `CKMConstruction.tex`, Appendix A, lines 552–553, `arXiv:2312.06966v1`.
- **Note**: In Appendix A, step `(a)` evaluates $\Xi(\lambda) = \int_0^\infty x \exp(-\pi\lambda x^2 - 2x/\beta)\,\mathrm{d}x$ as
  $$\frac{1}{2\pi\lambda}\left(1 - \frac{1}{\beta\sqrt{\lambda}}\exp\left(\frac{1}{\pi\lambda\beta^2}\right)\right)\left(1 - \Phi\left(\frac{1}{\beta\sqrt{\pi\lambda}}\right)\right),$$
  closing the first parenthesis before $(1 - \Phi(\cdot))$ so that $(1 - \Phi(\cdot))$ multiplies
  both $1$ and $-\frac{1}{\beta\sqrt{\lambda}}\exp(\frac{1}{\pi\lambda\beta^2})$. In the main text of
  Lemma 1 (lines 205–206), the parentheses are placed properly so that
  $(1 - \Phi(\cdot))$ multiplies only the second term:
  $$\zeta_r(\lambda) = 2\pi\lambda \Xi(\lambda) =
  1 - \frac{1}{\beta\sqrt{\lambda}}\exp\left(\frac{1}{\pi\lambda\beta^2}\right)
  \left(1 - \Phi\left(\frac{1}{\beta\sqrt{\pi\lambda}}\right)\right).$$
- **Lean counterexample & amended statement (`Papers/arxiv_2312_06966/RandomCGM.lean`)**:
  - Amended statement: `xiRandomIntegral_eq` and `zetaRandomIntegral_eq_zetaRandom` prove that for
    all $\lambda > 0$ and $\beta > 0$, $\Xi(\lambda) = \frac{1}{2\pi\lambda}\zeta_r(\lambda)$ and
    $\int_0^\infty e^{-2x/\beta} P_r(x)\,\mathrm{d}x = \zeta_r(\lambda)$.
  - Discrepancy proof: `xiRandomIntegral_sub_xiRandomAppendixPrinted`,
    `xiRandomAppendixPrinted_lt_xiRandomIntegral`, and `xiRandomAppendixPrinted_ne_xiRandomIntegral`
    prove that for all $\lambda > 0$ and $\beta > 0$, the Appendix A parenthesization
    `xiRandomAppendixPrinted` is strictly smaller than the true integral `xiRandomIntegral` by
    $\frac{1}{2\pi\lambda}\Phi\left(\frac{1}{\beta\sqrt{\pi\lambda}}\right) > 0$.

---

### 3. Sign of the Rank-One Term in the Sherman-Morrison Inverse (Eq. 12, Section III-B, lines 217–218)

- **Source location**: `CKMConstruction.tex`, Section III-B, lines 217–218 (Eq. 12), `arXiv:2312.06966v1`.
- **Note**: Equation (12) states the inverse of the limiting
  observation covariance matrix $\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k}$
  with a plus sign before the rank-one term:
  $$(\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k})^{-1} =
  \frac{1}{\sigma^2}\mathbf{I}_{k \times k} +
  \frac{\alpha}{\sigma^2(k\alpha + \sigma^2)}\mathbf{1}_{k \times k}.$$
  By the Sherman-Morrison formula (since $\mathbf{1}_{k \times k}^2 = k \mathbf{1}_{k \times k}$),
  the sign before the rank-one term must be minus:
  $$(\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k})^{-1} =
  \frac{1}{\sigma^2}\mathbf{I}_{k \times k} -
  \frac{\alpha}{\sigma^2(k\alpha + \sigma^2)}\mathbf{1}_{k \times k}.$$
  The paper's immediately following limiting MSE formula (Eq. 13, line 223) and
  Lemma 2 (Eq. 14, line 230),
  $\alpha + \sigma^2 - \frac{k\alpha^2}{k\alpha + \sigma^2}$, are derived from the true inverse with
  the minus sign.
- **Lean counterexample & amended statement (`Papers/arxiv_2312_06966/RandomCGM.lean`)**:
  - Amended statement: `limitObsCovMatrix_mul_limitObsCovInv`, `inv_limitObsCovMatrix`, and
    `predictionMSE_of_coincident` prove that `limitObsCovInv` (with the minus sign) is the exact
    matrix inverse of $\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k}$ whenever
    $\sigma^2 \ne 0$ and $k\alpha + \sigma^2 \ne 0$, and that substituting it into `predictionMSE`
    yields Eq. (13) (`limitMSE`).
  - Counterexample: `limitObsCovMatrix_mul_limitObsCovInvPrinted`,
    `limitObsCovMatrix_mul_limitObsCovInvPrinted_ne_one`, and
    `benchmark_limitObsCovMatrix_mul_limitObsCovInvPrinted_ne_one` prove that multiplying
    $\alpha \mathbf{1}_{k \times k} + \sigma^2 \mathbf{I}_{k \times k}$ by the printed matrix
    `limitObsCovInvPrinted` (with the plus sign) yields
    $\mathbf{I}_{k \times k} + \frac{2\alpha}{\sigma^2}\mathbf{1}_{k \times k} \ne
    \mathbf{I}_{k \times k}$ for every $k \ge 1$, $\alpha \ne 0$, and $\sigma^2 \ne 0$ (in
    particular under the Section V benchmark parameters $\alpha = 8$, $\sigma^2 = 2$).

---

### 4. Intermediate Two-Integral Split for $\zeta_g(d)$ in Lemma 3 (Section III-C, lines 266–269)

- **Source location**: `CKMConstruction.tex`, Section III-C, Lemma 3, lines 266–269, `arXiv:2312.06966v1`.
- **Note**: From Eq. (15) (lines 244–247), the grid nearest-neighbor
  distance density is $P_g(x) = \frac{2\pi x}{d^2}$ on $[0, \frac{d}{2}]$ and
  $P_g(x) = \frac{4x}{d^2}(\frac{\pi}{2} - 2\arccos(\frac{d}{2x})) =
  \frac{2\pi x}{d^2} - \frac{8x}{d^2}\arccos(\frac{d}{2x})$ on
  $[\frac{d}{2}, \frac{\sqrt{2}d}{2}]$. Therefore, the expectation
  $\zeta_g(d) = \int_0^{\sqrt{2}d/2} e^{-2x/\beta} P_g(x)\,\mathrm{d}x$ decomposes as
  $$\zeta_g(d) = \int_0^{\frac{\sqrt{2}d}{2}} \frac{2\pi x}{d^2} e^{-\frac{2x}{\beta}}\,\mathrm{d}x
  - \int_{\frac{d}{2}}^{\frac{\sqrt{2}d}{2}} \frac{8x}{d^2} e^{-\frac{2x}{\beta}}
  \arccos\left(\frac{d}{2x}\right)\,\mathrm{d}x,$$
  which evaluates to the closed-form expression on line 268 of Lemma 3:
  $$\frac{\pi\beta^2}{2d^2}\left(1 - \left(1 + \frac{\sqrt{2}d}{\beta}\right)
  e^{-\sqrt{2}d/\beta}\right) - 2\Psi\left(\frac{d}{\beta}\right).$$
  However, the intermediate display on lines 266–267 of Lemma 3 writes the upper limit of the first
  integral as $\frac{d}{2}$ instead of $\frac{\sqrt{2}d}{2}$ and writes $+$ instead of $-$ before the
  second integral:
  $$\int_0^{\frac{d}{2}} \frac{2\pi x}{d^2} e^{-\frac{2x}{\beta}}\,\mathrm{d}x +
  \int_{\frac{d}{2}}^{\frac{\sqrt{2}d}{2}} \frac{8x}{d^2} e^{-\frac{2x}{\beta}}
  \arccos\left(\frac{d}{2x}\right)\,\mathrm{d}x.$$
- **Lean counterexample & amended statement (`Papers/arxiv_2312_06966/GridCGM.lean`)**:
  - Amended statement: `zetaGridIntegral_eq_zetaGrid` and `integral_mse_grid_k1_eq_amseGridK1`
    prove that for all $d > 0$ and $\beta > 0$, the true expectation
    $\int_0^{\sqrt{2}d/2} e^{-2x/\beta} P_g(x)\,\mathrm{d}x$ (`zetaGridIntegral d beta`) equals the
    closed-form expression on line 268 (`zetaGrid d beta`).
  - Counterexample: `zetaGridPrintedSplit_sub_zetaGrid`, `zetaGrid_lt_zetaGridPrintedSplit_one_one`,
    `zetaGridPrintedSplit_ne_zetaGrid_one_one`, and `zetaGridPrintedSplit_ne_zetaGrid_one_ten` prove
    that at $(d, \beta) = (1, 1)$ and $(d, \beta) = (1, 10)$ (with $d > 0, \beta > 0$), the
    intermediate sum `zetaGridPrintedSplit` on lines 266–267 does not equal `zetaGrid` or
    `zetaGridIntegral` (and at $(d, \beta) = (1, 10)$ exceeds $1$, whereas $\zeta_g(d, \beta) \le 1$
    everywhere).

---

### 5. Missing Square on $\log_{10}(\delta_{\max}/\delta_{\min})$ in the Decibel-Distance Variance $\chi$ (Lemma 5, Section IV-A, line 346 & Appendix C, line 635)

- **Source location**: `CKMConstruction.tex`, Section IV-A, Lemma 5, line 346, and Appendix C, Eq. (39), lines 634–635, `arXiv:2312.06966v1`.
- **Note**: For $d_i \sim \mathcal{U}(\delta_{\min}, \delta_{\max})$ with
  $0 < \delta_{\min} < \delta_{\max}$, Appendix C defines $y_i = 10 \log_{10} d_i$ with density
  $f(y) = \frac{\ln 10}{\delta_{\max} - \delta_{\min}} 10^{y/10 - 1}$ (Eq. 37), mean
  $\mu = \int_{10\log_{10}\delta_{\min}}^{10\log_{10}\delta_{\max}} y f(y)\,\mathrm{d}y$ (Eq. 38),
  and variance
  $\chi = \int_{10\log_{10}\delta_{\min}}^{10\log_{10}\delta_{\max}} (y - \mu)^2 f(y)\,\mathrm{d}y$
  (Eq. 39, line 634). Evaluating the variance integral yields
  $$\chi = \frac{100}{(\ln 10)^2} -
  \frac{100\,\delta_{\max}\delta_{\min}\left(\log_{10}(\delta_{\max}/\delta_{\min})\right)^2}
  {(\delta_{\max} - \delta_{\min})^2}.$$
  In line 346 of Lemma 5 and line 635 of Appendix C, the exponent $2$ on
  $\log_{10}(\delta_{\max}/\delta_{\min})$ is omitted:
  $$\chi_{\mathrm{printed}} = \frac{100}{(\ln 10)^2} -
  \frac{100\,\delta_{\max}\delta_{\min}\log_{10}(\delta_{\max}/\delta_{\min})}
  {(\delta_{\max} - \delta_{\min})^2}.$$
  Without the square on $\log_{10}(\delta_{\max}/\delta_{\min})$, the second term diverges to
  $+\infty$ as $\delta_{\max} \to \delta_{\min}^+$, making $\chi_{\mathrm{printed}} < 0$.
- **Lean counterexample & amended statement (`Papers/arxiv_2312_06966/ParameterEstimation.lean`)**:
  - Amended statement: `integral_sq_sub_mul_logDistPdf_eq_logDistVar`,
    `integral_sq_ten_mul_logb_sub_eq_logDistVar`, and `logDistVar_pos` prove that for all
    $0 < \delta_{\min} < \delta_{\max}$, the defining variance integral
    $\int_{10\log_{10}\delta_{\min}}^{10\log_{10}\delta_{\max}} (y - \mu)^2 f(y)\,\mathrm{d}y$
    equals `logDistVar` (with $(\log_{10}(\delta_{\max}/\delta_{\min}))^2$) and is strictly positive.
  - Counterexample: `logDistVarPrinted_eq_logDistVar_iff` proves that `logDistVarPrinted` agrees
    with `logDistVar` on $0 < \delta_{\min} < \delta_{\max}$ if and only if
    $\delta_{\max}/\delta_{\min} = 10$, and `logDistVarPrinted_one_two_lt_zero` and
    `logDistVarPrinted_one_two_ne_integral` prove that at $\delta_{\min} = 1 < \delta_{\max} = 2$,
    `logDistVarPrinted 1 2 < 0` whereas the variance integral is strictly positive (`0 < logDistVar 1 2`).

## Source & Attribution

- **Title**: *How Much Data is Needed for Channel Knowledge Map Construction?*
- **Author(s)**: Xiaoli Xu, Yong Zeng
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2312.06966 (`arXiv:2312.06966v1`); arXiv cs.IT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, derivations, and analytical results from Sections II–IV and Appendices
A–C of `arXiv:2312.06966v1` (together with the benchmark parameter configuration of Section V) are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2312_06966`, with zero external axioms or `sorry`s. Empirical ray-tracing
simulation plots in Section V are numerical case studies and are represented by the paper's benchmark
parameter witnesses.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section II | `Papers.arxiv_2312_06966.SystemModel` | Planar location carrier `Location` ($\mathbb{R}^2$), macro-cell square `cellSquare` ($\mathcal{A} = [-D/2, D/2]^2$), Lebesgue area theorem `volume_real_cellSquare` ($|\mathcal{A}| = D^2$), random and grid sample counts `randomSampleCount` ($\lambda D^2$) and `gridSampleCount` ($(D/d)^2$), and spatial average mean square error `spatialAMSE` (Eq. 2). |
| Section III & III-A | `Papers.arxiv_2312_06966.SystemModel` | Multiplicative and decibel channel gain model `linearChannelGain`, `toDecibel`, `pathLossDb`, `channelGainDb` (Eq. 3), Gudmundson shadowing correlation `shadowingCorr` ($\varepsilon(h) = \alpha \exp(-h/\beta)$, Eq. 4), $k$-nearest-neighbor MMSE shadowing estimator `estShadowing` (Eq. 5), channel gain predictor `estChannelGainDb` (Eq. 6), analytical MMSE `predictionMSE` (Eq. 7), and second-moment derivation and quadratic optimality (`expected_sq_err_mmse_eq_predictionMSE`, `predictionMSE_le_linearEstimatorMSE`). |
| Section III-B & Appendix A (Lemmas 1–2) | `Papers.arxiv_2312_06966.RandomCGM` | Single-nearest-neighbor ($k = 1$) MMSE shadowing reduction `estShadowing_fin_one` (Eq. 8) and MSE `predictionMSE_fin_one` (`mseK1`, Eq. 9), 2D homogeneous Poisson point process nearest-neighbor distance PDF `pppNearestDistPdf` (Eq. 10) and normalization `integral_Ioi_pppNearestDistPdf`, Gauss error function `gaussErf`, random CGM correlation factor `zetaRandom` ($\zeta_r(\lambda)$), completion-of-the-square derivation `zetaRandomIntegral_eq_zetaRandom` (Appendix A) and Lemma 1 (`integral_Ioi_mseK1_pppNearestDistPdf_eq_amseRandomK1`, Eq. 11), Sherman-Morrison inverse `inv_limitObsCovMatrix` (Eq. 12), limiting MSE `limitMSE` (`predictionMSE_of_coincident`, Eq. 13), Lemma 2 general-$k$ approximate AMSE `amseRandomApprox` (`integral_Ioi_mseClusteredK_pppNearestDistPdf_eq_amseRandomApprox`, Eq. 14), and $k$-derivative `hasDerivAt_amseRandomApproxReal_k`. |
| Section III-C & Appendix B (Lemmas 3–4) | `Papers.arxiv_2312_06966.GridCGM` | Grid Voronoi square $[-d/2, d/2]^2$ nearest-neighbor reduction `gridVoronoi_origin_nearest` and distance bound `gridVoronoi_dist_le_sqrt_two_div_two`, grid nearest-neighbor PDF `gridNearestDistPdf` (Eq. 15), Appendix B ring-area limits `tendsto_ring_area_ratio_grid` and `tendsto_clipped_ring_area_ratio_grid`, CDF normalization `integral_gridNearestDistPdf`, auxiliary integral `psiGrid` ($\Psi(x)$), grid correlation factor `zetaGrid` ($\zeta_g(d)$), Lemma 3 (`zetaGridIntegral_eq_zetaGrid`, `integral_mse_grid_k1_eq_amseGridK1`, Eqs. 16–17), Lemma 4 general-$k$ approximate AMSE `amseGridApprox` (Eq. 18), and asymptotic limits as $d \to 0^+$ and $d \to \infty$ (`tendsto_amseGridApprox_zero`, `tendsto_amseGridApprox_atTop`). |
| Section IV & Appendix C (Lemma 5) | `Papers.arxiv_2312_06966.ParameterEstimation` | Local path-loss design matrix `pathLossDesignMatrix`, least-squares objective `pathLossLsObjective` (Eq. 19), closed-form OLS estimator `lsPathLossEst` (Eq. 20), exact error covariance matrix `lsErrorCovMatrix` (Eqs. 21–22), spatial correlation grouping factors `groupingFactorRandom` and `groupingFactorGrid`, decibel-distance density `logDistPdf` (Eq. 37) and normalization `integral_logDistPdf`, expectation `logDistMean` ($\mu$, Eq. 38, `integral_mul_logDistPdf_eq_logDistMean`), variance `logDistVar` ($\chi$, Eq. 39, `integral_sq_sub_mul_logDistPdf_eq_logDistVar`), $2 \times 2$ asymptotic Gram inverse `asympGramMatrix_inv` (Eq. 40) and Lemma 5 variance expressions `approxInterceptErrorVar` and `approxExponentErrorVar` (Eqs. 23–24), log-domain weighted least-squares shadowing estimator `estShadowingLogParams` (Eqs. 25–28), multipath fading variance estimator `estFadingVar` (Eq. 29), path-loss-only predictor `estPathLossOnlyDb` (Eq. 30), pointwise MSE `estParamPointwiseMSE` (`expected_sq_err_estPathLossOnlyDb`, Eq. 31), and low-$\beta$ AMSE `amseLowBeta` ($(\alpha + \sigma^2)(1 + 2/N)$, Eq. 32, `integral_estParamPointwiseMSE_eq_amseLowBeta`). |
| Section V | `Papers.arxiv_2312_06966.SystemModel`, `Papers.arxiv_2312_06966.RandomCGM` | Benchmark parameter configuration (`benchmarkNPL = 2.2`, `benchmarkKdB = -80`, `benchmarkAlpha = 8`, `benchmarkBeta = 30`, `benchmarkSigmaSq = 2`, `benchmarkCellSide = 1000`) and concrete evaluations. |
