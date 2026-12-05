# The Calculation of the Distribution Function of a Strictly Stable Law at Large X

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Viacheslav V. Saenko, *The calculation of the distribution function of a strictly stable law at large X* (`arXiv:2303.12488v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `cdf_x2inf_eng.tex` of Viacheslav V. Saenko, *The calculation of the distribution function of a strictly stable law at large X*, `arXiv:2303.12488v1`.

### 1. Deterministic Boundary $(\alpha, \theta) = (1, \pm 1)$ in Eq. (2), Appendix A Lemma 1, and Appendix A Corollary 2 Item 2

- **Source location**: `cdf_x2inf_eng.tex` (`arXiv:2303.12488v1`), Section 2 Eq. (2) (lines 49–51), Appendix A Lemma 1 (lines 493–502), and Appendix A Corollary 2 Item 2 (lines 521–524, generalized Cauchy closed form for $G(x, 1, \theta)$).
- **Note**: At the deterministic boundary $(\alpha, \theta) = (1, \pm 1)$ (within the admissible region $|\theta| \le \min(1, 2/\alpha - 1)$), the characteristic function in Eq. (1) simplifies to $\hat{g}(t, 1, \pm 1, \lambda) = e^{\pm i \lambda t}$, which is the characteristic function of a Dirac point mass $\delta_{\pm \lambda}$ (`stableFormCMeasure_one_one` and `stableFormCMeasure_one_neg_one` in `FormC.lean`). Consequently:
  1. In Eq. (2), right-continuity of the cumulative distribution function gives $G(1, 1, 1) = 1$ while $1 - G(-1, 1, -1) = 1 - 1 = 0 \ne 1$.
  2. In Appendix A Lemma 1, $\hat{g}(t, 1, \pm 1, \lambda)$ has unit modulus everywhere on $\mathbb{R}$ and is not Lebesgue integrable on $\mathbb{R}$ or $(0, \infty)$.
  3. In Appendix A Corollary 2 Item 2, the denominator $\cos(\pi\theta/2)$ vanishes at $\theta = \pm 1$, whereas the true distribution function is a step function taking values $G(0, 1, 1) = 0$ and $G(0, 1, -1) = 1$ at $x = 0$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2303_12488.not_inversionFormula_one_one_neg_one` (`FormC.lean`), `Papers.arxiv_2303_12488.not_integrable_stableFormCCharFun_one_one`, `Papers.arxiv_2303_12488.not_integrable_stableFormCCharFun_one_neg_one`, `Papers.arxiv_2303_12488.stableFormCCDF_one_one_zero`, and `Papers.arxiv_2303_12488.stableFormCCDF_one_neg_one_zero` (`IntegralRepresentation.lean`).
  - Amended statements: `stableFormCCDF_neg_eq` and `stableFormCCDF_neg_eq_of_ne` (`FormC.lean`), `integrable_stableFormCCharFun`, `stableFormCPDF_eq_halfLine_re_integral`, and `stableFormCPDF_eq_halfLine_re_integral_neg_theta` (`IntegralRepresentation.lean`), and `stableFormCCDF_one_eq_arctan` (`CauchyExpansion.lean`) impose the sharp non-degenerate condition $\alpha \ne 1 \lor |\theta| < 1$ (or $|\theta| < 1$ when $\alpha = 1$), while `stableFormCCDF_zero` (`IntegralRepresentation.lean`) establishes $G(0, \alpha, \theta) = (1 - \theta)/2$ across the entire admissible domain including $(\alpha, \theta) = (1, \pm 1)$.

### 2. Small-$x$ Domain of the Remainder Bounds in Theorems 1 and 2 and Contour Rotation Angle in Eq. (9)

- **Source location**: `cdf_x2inf_eng.tex` (`arXiv:2303.12488v1`), Section 2 Theorem 1 (lines 56–69, Eq. (3)), Theorem 2 (lines 73–83, Eqs. (4)–(6)), and the proof of Theorem 2 Eq. (9) (lines 99–126).
- **Note**:
  1. Both Theorem 1 and Theorem 2 state their remainder upper bounds with the side condition $x > 0$ (and $N \ge 1$ for Eq. (6) so $\Gamma(\alpha N)$ avoids the pole at $0$), whereas the proof explicitly takes the asymptotic limit $\tau/x \to 0$ (line 103). Near $x = 1$, the stated $\frac{1}{\pi N!}$ remainder bounds fail: at $\alpha = 1, \theta = 99/100, N = 2, x = 1$, the CDF remainder exceeds $\frac{1}{2\pi}(\Gamma(2) + \Gamma(3)) = \frac{3}{2\pi}$; at $\alpha = 1, \theta = 9/10, N = 1, x = 1$, the PDF remainder exceeds $\frac{1}{\pi}(\Gamma(2) + \Gamma(3)) = \frac{3}{\pi}$.
  2. In the proof of Theorem 2 (lines 99–126, Eq. (9)), rotating the integration contour to the ray $\delta = \frac{\pi}{2}(1 - \theta)$ introduces the factor $\exp(-z^\alpha e^{i\pi\alpha\theta/2}) = \exp(-\tau^\alpha e^{-i\alpha\pi/2})$, whose exponent has negative real part for $\alpha < 1$ but positive real part for $1 < \alpha \le 2$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2303_12488.not_cdfRemainderBound_one_near_one` and `Papers.arxiv_2303_12488.not_pdfRemainderBound_one_near_one` (`CauchyExpansion.lean`).
  - Amended statements: `abs_stableFormCPDF_sub_seriesSum_le_eventually` and `abs_stableFormCCDF_sub_seriesSum_le_eventually` (`AsymptoticExpansion.lean`) establish the exact stated remainder bounds as $|x| \to \infty$ (`Filter.cocompact ℝ`) for all $\alpha \in (0, 2]$, $|\theta| \le \min(1, 2/\alpha - 1)$, $\theta \ne \pm 1$, using the canonical tilt angle `canonicalTiltAngle` $\delta = \min(\pi/4, (\pi/2 - \alpha\pi|\theta|/2)/(2\alpha))$ (`SeriesExpansion.lean`) so both exponential factors decay simultaneously for all $\alpha \in (0, 2]$. Global non-asymptotic bounds are proved in `abs_stableFormCPDF_sub_seriesSum_le_of_lt_one` and `abs_stableFormCCDF_sub_seriesSum_le_of_lt_one` (`AsymptoticExpansion.lean`, for $0 < \alpha < 1$ and $x \ne 0$, with factor $\cos(\pi|\theta|/2)^{-(\alpha N + 1)}$) and in `abs_stableFormCCDF_one_sub_series_le` and `abs_stableFormCPDF_one_sub_sum_le_of_le_abs` (`CauchyExpansion.lean`, for $\alpha = 1$ and $|x| \ge 1 + N^{-1}$).

### 3. Upper Skewness Boundary $\theta = \pm(2/\alpha - 1)$ in Corollary 1 Item 3 (Eq. (16))

- **Source location**: `cdf_x2inf_eng.tex` (`arXiv:2303.12488v1`), Section 2 Corollary 1 Item 3, Eq. (16) (lines 186–190).
- **Note**: Item 3 states that for $\alpha > 1$ the series in Eq. (5) diverges for *any* admissible $\theta$ as $N \to \infty$. However, for $1 < \alpha \le 2$, the admissible skewness interval is $|\theta| \le 2/\alpha - 1$; at the upper endpoint $\theta^* = 2/\alpha - 1$ (i.e. $\theta = 2/\alpha - 1$ when $x > 0$, or $\theta = -(2/\alpha - 1)$ when $x < 0$), one has $\frac{\pi}{2}\alpha n(1 + \theta^*) = \pi n$, so $\sin(\pi n) = 0$ for every $n \ge 1$ and every term of the series vanishes identically (making the series trivially convergent with sum $0$).
- **Formalization**: `Papers.arxiv_2303_12488.not_summable_stableFormCCDFSeriesTerm_of_one_lt` (`SeriesConvergence.lean`) proves termwise divergence throughout the open skewness interval $|\theta| < 2/\alpha - 1$ (for $x \ne 0$), while `isBigO_stableFormCCDF_sub_approx` (`SeriesConvergence.lean`) establishes the $O(|x|^{-\alpha N})$ asymptotic expansion across the full closed admissible interval $|\theta| \le \min(1, 2/\alpha - 1)$. (Similarly, Corollary 1 Item 1, Eq. (14), holds for all $x \ne 0$ since $|x|^{-\alpha n}$ is undefined at $x = 0$, formalized in `stableFormCCDF_eq_tsum_of_lt_one`.)

### 4. Inverted-Coordinate Domain, Sign, and Index `n` in Section 2 Remark 1 (Eqs. (23) and (26))

- **Source location**: `cdf_x2inf_eng.tex` (`arXiv:2303.12488v1`), Section 2 Remark 1 and its proof, lines 284–356 (including Eq. (23) for $G^{(+)}(y, 1, \theta)$ and Eq. (26) for its $n$-th derivative at $y = 0$).
- **Note**:
  1. Eq. (23) (line 295) defines $G^{(+)}(y, 1, \theta)$ via $x = 1/y$ for $y \ge 0$ with $G^{(+)}(0, 1, \theta) = 1$; across $y = 0$, $y \mapsto \frac{1}{2} + \frac{1}{\pi}\arctan(\dots)$ jumps by $1$ (`not_continuousAt_cauchyInvCDF_zero`), so differentiability and Taylor expansion at $y = 0$ hold on $[0, 1)$ (or on $(-1, 1)$ for the smooth branch `cauchyInvCDFBranch`).
  2. Eq. (26) (line 336) drops the leading minus sign carried in line 334, printing $\frac{(n-1)!}{\pi}(-1)^{n-1}\sin(\frac{\pi}{2}n(1+\theta))$ rather than $-\frac{(n-1)!}{\pi}(-1)^{n-1}\sin(\frac{\pi}{2}n(1+\theta))$, and the subsequent unnumbered displays on lines 345, 351, and 355 omit the factor $n$ inside $\sin(\frac{\pi}{2}n(1+\theta))$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2303_12488.not_continuousAt_cauchyInvCDF_zero` (`CauchyExpansion.lean`).
  - Amended statements: `contDiffOn_cauchyInvCDF`, `contDiffOn_cauchyInvCDFBranch`, `iteratedDerivWithin_cauchyInvCDF_zero`, `hasSum_taylor_cauchyInvCDF`, and `hasSum_taylor_stableFormCCDF_one` (`CauchyExpansion.lean`).

### 5. Typographical Denominator $\alpha N!$ in Eq. (27)

- **Source location**: `cdf_x2inf_eng.tex` (`arXiv:2303.12488v1`), Section 2 line 377 and Eq. (27) (line 385).
- **Note**: Line 377 and Eq. (27) (line 385) print $\alpha N!$ in the denominator of the remainder bound instead of $\pi N!$ from Eq. (6) (line 81); the subsequent asymptotic derivation in Eq. (30) (lines 426–439) explicitly uses $\pi$.
- **Formalization**: `Papers.arxiv_2303_12488.cdfThresholdCoord` and `stableFormCCDFRemainderBound_cdfThresholdCoord` (`ThresholdCoordinate.lean`) define $x_\varepsilon^N$ using the exact $\pi N!$ remainder bound `stableFormCCDFRemainderBound` from Eq. (6).

## Source & Attribution

- **Title**: *The calculation of the distribution function of a strictly stable law at large X*
- **Author(s)**: Viacheslav V. Saenko
- **Copyright**: Copyright © 2023 Viacheslav V. Saenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.12488 (`arXiv:2303.12488`, version `arXiv:2303.12488v1`); arXiv math.ST (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every formalizable mathematical definition, property, lemma, theorem, corollary, and remark in `cdf_x2inf_eng.tex` is formalized and proved without `sorry` under standard Lean axioms, built on the probability measure, Fourier-inversion density, and cumulative distribution function infrastructure of `TauCeti.Probability.Distributions.Stable`:

- **Parameterization ``C'' & Inversion Symmetry**: Realizes strictly stable laws with characteristic function $\hat{g}(t, \alpha, \theta, \lambda) = \exp(-\lambda |t|^\alpha \exp(-i\frac{\pi}{2}\alpha\theta \operatorname{sign} t))$ on the full admissible region $0 < \alpha \le 2$, $|\theta| \le \min(1, 2/\alpha - 1)$, $\lambda > 0$, proves scale reduction from general $\lambda > 0$ to standard $\lambda = 1$, and proves distributional reflection $Y(\alpha, -\theta) \stackrel{d}{=} -Y(\alpha, \theta)$ and the CDF inversion formula $G(-x, \alpha, \theta) = 1 - G(x, \alpha, -\theta)$ away from the deterministic Dirac endpoints $(\alpha, \theta) = (1, \pm 1)$.
- **Integral Representations (Appendix A)**: Proves the full-line and half-line Fourier-inversion formulas for the density $g(x, \alpha, \theta)$, Zolotarev's definite-integral representation for $G(x, \alpha, \theta)$ when $\alpha \ne 1$ and $x \ne 0$, the generalized Cauchy arctangent closed form when $\alpha = 1$ and $|\theta| < 1$, and the value $G(0, \alpha, \theta) = (1 - \theta)/2$ across all admissible parameters.
- **Large-`|x|` Power-Series Expansions & Remainder Bounds**: Establishes the partial sums $g_N^\infty$ and $G_N^\infty$, the rotated-ray Laplace–Gamma integral identity, the complex exponential Taylor remainder bound in the closed left half-plane, global $x \ne 0$ remainder bounds for $0 < \alpha < 1$, explicit $|x| \ge 1 + N^{-1}$ remainder bounds for $\alpha = 1$, and the exact asymptotic remainder bounds of Theorems 1 and 2 as $|x| \to \infty$ across all $\alpha \in (0, 2]$ with $\theta \ne \pm 1$.
- **Convergence Regimes & Remark 1 Taylor Series**: Proves Corollary 1 across all three stability regimes: global $x \ne 0$ series convergence for $\alpha < 1$; convergence for $|x| > 1$ and divergence for $0 < |x| < 1$ when $\alpha = 1$ (including the Taylor expansion of $G^{(+)}(y, 1, \theta)$ in $y = x^{-1}$ around $y = 0$); and termwise divergence for $|\theta| < 2/\alpha - 1$ alongside the $O(|x|^{-\alpha N})$ asymptotic expansion as $|x| \to \infty$ for $1 < \alpha \le 2$.
- **Threshold Coordinate $x_\varepsilon^N$ & Guaranteed-Accuracy Region**: Proves existence and uniqueness of the positive threshold coordinate $x_\varepsilon^N$ solving the remainder equation, establishes the guaranteed error bound $|G(x, \alpha, \theta) - G_N(x, \alpha, \theta)| \le \varepsilon$ on $|x| \ge x_\varepsilon^N$, and proves $\lim_{N \to \infty} x_\varepsilon^N = 0$ ($\alpha < 1$), $1$ ($\alpha = 1$), and $+\infty$ ($\alpha > 1$).

Numerical quadrature plots in Section 2 (Figures 1–3) and Section 3 (Figures 4–5) illustrate empirical Gauss–Kronrod quadrature breakdowns at large $x$; all analytical formulas, error bounds, and threshold asymptotics underlying those figures are formalized in full.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2303_12488.lean` | Top-level entry module re-exporting all submodules. |
| `Papers/arxiv_2303_12488/FormC.lean` | Form ``C'' characteristic function (Eq. (1)), measure, PDF, CDF, scaling, Property 1, and Eq. (2). |
| `Papers/arxiv_2303_12488/ZolotarevKernel.lean` | Zolotarev phase function $U(\varphi, \alpha, \theta)$, integral CDF $G^{(+)}$ / $G$, Gaussian $\alpha = 2$ realization, and steepest-descent contour kernel. |
| `Papers/arxiv_2303_12488/CauchyExpansion.lean` | Generalized Cauchy $\alpha = 1$ closed form (Appendix A, Corollary 2 Item 2), Section 2 Remark 1 Taylor expansion in $y = x^{-1}$ (Eqs. (22)–(26)), and explicit $\alpha = 1$ remainder bounds. |
| `Papers/arxiv_2303_12488/IntegralRepresentation.lean` | Appendix A Fourier-inversion Lemma 1 and Zolotarev integral representation Corollary 2. |
| `Papers/arxiv_2303_12488/SeriesExpansion.lean` | Power-series partial sums (Eqs. (3) and (5)), remainder bounds (Theorem 1 and Eq. (6)), rotated Laplace–Gamma identity (Eq. (12)), and tilted-ray remainder estimate. |
| `Papers/arxiv_2303_12488/AsymptoticExpansion.lean` | Global $x \ne 0$ remainder bounds for $\alpha < 1$ and Theorems 1 and 2 as $|x| \to \infty$. |
| `Papers/arxiv_2303_12488/SeriesConvergence.lean` | Corollary 1 (Eqs. (14)–(16)) convergence for $\alpha < 1$ and $\alpha = 1$ ($|x| > 1$), divergence for $\alpha = 1$ ($|x| < 1$) and $\alpha > 1$, and $O(|x|^{-\alpha N})$ asymptotic expansion. |
| `Papers/arxiv_2303_12488/ThresholdCoordinate.lean` | Threshold coordinate $x_\varepsilon^N$ (Eq. (27)), guaranteed-accuracy region (Eq. (28)), truncated approximation (Eq. (29)), and large-$N$ limits (Eq. (30)). |

## Source Correspondence

| Source Reference (`cdf_x2inf_eng.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Eq. (1) (line 30) | `stableFormCCharFun`, `charFun_stableFormCMeasure` (`FormC`) |
| Section 2, Property 1 (line 41) | `stableFormCMeasure_map_neg` (`FormC`) |
| Section 2, Eq. (2) (line 49) | `stableFormCCDF_neg_eq`, `stableFormCCDF_neg_eq_of_ne` (`FormC`) |
| Section 2, Theorem 1 and Eq. (3) (line 56) | `stableFormCPDFSeriesSum`, `stableFormCPDFRemainderBound` (`SeriesExpansion`), `abs_stableFormCPDF_sub_seriesSum_le_eventually` (`AsymptoticExpansion`) |
| Section 2, Theorem 2 and Eqs. (4)–(6) (line 73) | `stableFormCCDFSeriesSum`, `stableFormCCDFRemainderBound` (`SeriesExpansion`), `abs_stableFormCCDF_sub_seriesSum_le_eventually` (`AsymptoticExpansion`) |
| Section 2, Eq. (12) (line 138) | `integral_rpow_sub_one_mul_exp_neg_mul_cexp_I` (`SeriesExpansion`) |
| Section 2, Corollary 1 Item 1, Eq. (14) (line 178) | `hasSum_stableFormCCDF_of_lt_one`, `stableFormCCDF_eq_tsum_of_lt_one` (`SeriesConvergence`) |
| Section 2, Corollary 1 Item 2, Eq. (15) (line 182) | `hasSum_stableFormCCDF_one_eq_series` (`CauchyExpansion`), `hasSum_stableFormCCDF_one_eq_tsum`, `not_summable_stableFormCCDFSeriesTerm_one` (`SeriesConvergence`) |
| Section 2, Corollary 1 Item 3, Eq. (16) (line 186) | `not_summable_stableFormCCDFSeriesTerm_of_one_lt`, `isBigO_stableFormCCDF_sub_approx` (`SeriesConvergence`) |
| Section 2, Remark 1 and Eqs. (22)–(26) (lines 284–370) | `cauchyInvCDF`, `cauchyInvCDFBranch`, `iteratedDerivWithin_cauchyInvCDF_zero`, `hasSum_taylor_stableFormCCDF_one` (`CauchyExpansion`) |
| Section 2, Eqs. (27)–(29) (lines 384–397) | `cdfThresholdCoord`, `stableFormCCDFRemainderBound_cdfThresholdCoord`, `abs_stableFormCCDF_sub_approx_le_of_lt_one_threshold`, `abs_stableFormCCDF_sub_approx_le_one_threshold`, `abs_stableFormCCDF_sub_approx_le_eventually_threshold` (`ThresholdCoordinate`) |
| Section 2, Eq. (30) (line 431) | `tendsto_cdfThresholdCoord_of_lt_one`, `tendsto_cdfThresholdCoord_one`, `tendsto_cdfThresholdCoord_of_one_lt` (`ThresholdCoordinate`) |
| Appendix A, Lemma 1 (line 493) | `integrable_stableFormCCharFun`, `stableFormCPDF_eq_re_integral`, `stableFormCPDF_eq_halfLine_re_integral`, `stableFormCPDF_eq_halfLine_re_integral_neg_theta` (`IntegralRepresentation`) |
| Appendix A, Corollary 2 Item 1 (line 509) | `zolotarevPhaseU`, `zolotarevCDFPos`, `zolotarevCDF` (`ZolotarevKernel`), `stableFormCCDF_eq_zolotarevCDFPos`, `stableFormCCDF_eq_zolotarevCDF` (`IntegralRepresentation`) |
| Appendix A, Corollary 2 Item 2 (line 521) | `stableFormCCDF_one_eq_arctan` (`CauchyExpansion`) |
| Appendix A, Corollary 2 Item 3 (line 525) | `stableFormCCDF_zero` (`IntegralRepresentation`) |
