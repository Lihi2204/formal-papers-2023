# Formalization of `arXiv:2307.05878v3`

Lean 4 formalization of the mathematical operators, discretization schemes, Tikhonov and truncated
singular value decomposition (SVD) regularizers, generalized cross-validation (GCV) criteria, and
analytical relaxation test models in *Exponential relaxation data analysis by parametrized
regularization of severely ill-posed Fredholm integral equations of the first kind* by Vladimir V.
Kryzhniy (`arXiv:2307.05878v3`).

## Formalization Notes

The notes below record one typographical formula discrepancy encountered while formalizing
`arXiv:2307.05878v3` (*Exponential relaxation data analysis by parametrized regularization of
severely ill-posed Fredholm integral equations of the first kind* by Vladimir V. Kryzhniy; compiled
source `kryzhniy_ArXiv_v3.tex`).

### 1. Log-Normal Component Formula in Section 4, Equation (12) (`\label{13}`, lines 166–171)

- **Source location (`arXiv:2307.05878v3`)**: `kryzhniy_ArXiv_v3.tex`,
  Section 4 (*Numerical Examples*), Equation `\label{13}` (displayed equation (12) in the compiled
  numbering, lines 166–171):
  > \[
  >   f(t; S, \theta) = \frac{1}{t \sqrt{2\pi S}}\exp\!\left(\frac{\log t - \log \theta}{2 S}\right),
  > \]
  > "For $S > 1$, the log-normal distribution reaches its maximum at $t \approx \theta$, and as
  > $S \to \infty$, $f(t; S, \theta)$ tends to $\delta(t - \theta)$."
- **Mathematical note**: In the precision parametrization where $S = \sigma^{-2} > 0$ denotes the
  inverse log-variance (so larger $S$ corresponds to narrower peaks, as in Figures 2–4 with
  $S \in \{5, 10, 13, 15\}$ versus the broader overlapping peaks in Figure 5 with $S = 3$) and
  $\theta > 0$ denotes the median relaxation time ($\mu = \log \theta$), the log-normal probability
  density on $(0, \infty)$ is
  \[
    f_{\mathrm{corr}}(t; S, \theta)
    = \sqrt{\frac{S}{2\pi}}\,\frac{1}{t}\exp\!\left(-\frac{S}{2}(\log t - \log \theta)^2\right).
  \]
  In the displayed expression `\label{13}` of `arXiv:2307.05878v3`, $S$ appears in the denominator
  of both $\sqrt{2\pi S}$ and the exponent, and the exponent omits the minus sign and square on
  $(\log t - \log \theta)^2$. Simplifying the literal printed expression on $t > 0$ gives the
  pure power law
  \[
    f_{\mathrm{lit}}(t; S, \theta)
    = \frac{\theta^{-1/(2S)}}{\sqrt{2\pi S}}\,t^{\frac{1}{2S} - 1}.
  \]
  For every $S > 1$ and $\theta > 0$, the exponent satisfies $-1 < \frac{1}{2S} - 1 < -\frac{1}{2} < 0$,
  so $f_{\mathrm{lit}}(\cdot; S, \theta)$ is strictly decreasing on $(0, \infty)$ (attaining no
  maximum on $(0, \infty)$), is not integrable on $(0, \infty)$, and satisfies
  $\lim_{S \to \infty} \int_a^b f_{\mathrm{lit}}(t; S, \theta)\,\mathrm{d}t = 0 \neq 1$ on every
  bounded open interval $(a, b)$ containing $\theta$.
- **Compiling counterexample (`Papers/arxiv_2307_05878/RelaxationExamples.lean`)**:
  Under all standing assumptions $S > 1$ and $\theta > 0$ on $(0, \infty)$:
  - `Papers.arxiv_2307_05878.literalLogNormalEq13_eq_rpow`: establishes the exact power-law
    reduction on $(0, \infty)$.
  - `Papers.arxiv_2307_05878.strictAntiOn_literalLogNormalEq13` and
    `Papers.arxiv_2307_05878.not_exists_isMaxOn_literalLogNormalEq13`: prove that
    `literalLogNormalEq13 S θ` is strictly decreasing on $(0, \infty)$ and has no maximum point on
    $(0, \infty)$.
  - `Papers.arxiv_2307_05878.not_integrableOn_literalLogNormalEq13`: proves that
    `literalLogNormalEq13 S θ` is not Lebesgue integrable on $(0, \infty)$.
  - `Papers.arxiv_2307_05878.tendsto_integral_literalLogNormalEq13_Ioo_zero` and
    `Papers.arxiv_2307_05878.dirac_real_Ioo_eq_one`: prove that for any $0 < a < \theta < b$,
    $\int_a^b f_{\mathrm{lit}}(t; S, \theta)\,\mathrm{d}t \to 0$ as $S \to \infty$, whereas the
    Dirac measure $\delta_\theta$ assigns mass $1$ to $(a, b)$.
- **Amended statement (`Papers/arxiv_2307_05878/RelaxationExamples.lean`)**:
  - `Papers.arxiv_2307_05878.logNormalPrecisionPDF` and
    `Papers.arxiv_2307_05878.logNormalPrecisionPDF_eq_logNormalPDFReal`: define the
    precision-parametrized log-normal density $f_{\mathrm{corr}}(t; S, \theta)$ and identify it for
    all $S > 0$, $\theta > 0$, and $t \in \mathbb{R}$ with
    `TauCeti.Probability.logNormalPDFReal (Real.log θ) ⟨S⁻¹, ...⟩ t` (with unit integral
    `Papers.arxiv_2307_05878.integral_logNormalPrecisionPDF_eq_one`).
  - `Papers.arxiv_2307_05878.logNormalPrecisionPDF_lt_mode_of_ne`,
    `Papers.arxiv_2307_05878.isMaxOn_logNormalPrecisionPDF_mode`,
    `Papers.arxiv_2307_05878.logNormalMode_mem_Ioo_of_one_lt`,
    `Papers.arxiv_2307_05878.abs_logNormalMode_sub_lt`, and
    `Papers.arxiv_2307_05878.tendsto_logNormalMode_atTop`: prove that
    $f_{\mathrm{corr}}(\cdot; S, \theta)$ attains its strict unique global maximum at
    $t_{\max}(S, \theta) = \theta e^{-1/S} \in (\theta e^{-1}, \theta)$ for $S > 1$, with
    $|t_{\max}(S, \theta) - \theta| < \theta / S$ and
    $\lim_{S \to \infty} t_{\max}(S, \theta) = \theta$.
  - `Papers.arxiv_2307_05878.tendsto_logNormalPrecisionMeasure_atTop_dirac` and
    `Papers.arxiv_2307_05878.tendsto_integral_logNormalPrecisionPDF_mul_bcf`: prove weak
    convergence of the associated probability measures to $\delta_\theta$ as $S \to \infty$, i.e.,
    $\lim_{S \to \infty} \int_0^\infty f_{\mathrm{corr}}(t; S, \theta)\,\varphi(t)\,\mathrm{d}t = \varphi(\theta)$
    for every bounded continuous function $\varphi : \mathbb{R} \to \mathbb{R}$.

## Source & Attribution

- **Title**: *Exponential relaxation data analysis by parametrized regularization of severely
  ill-posed Fredholm integral equations of the first kind*
- **Author / Creator**: Vladimir V. Kryzhniy
- **Source**: https://arxiv.org/abs/2307.05878 (`arXiv:2307.05878v3`, initial submission
  2023-07-11, `v3` dated September 4, 2023; `kryzhniy_ArXiv_v3.tex`)
- **Copyright**: Copyright © 2023 Vladimir V. Kryzhniy (retained under the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical deed https://creativecommons.org/licenses/by/4.0/ and full legal code
  https://creativecommons.org/licenses/by/4.0/legalcode.
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 "as-is" without
  warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of
  Liability) of CC BY 4.0.
- **Modifications / Adaptation Notice**: The Lean 4 modules `Papers/arxiv_2307_05878.lean` and
  `Papers/arxiv_2307_05878/*.lean`, together with `README.md`, constitute an
  AI-generated formalization adapted from the `arXiv:2307.05878v3` preprint.
- **Non-Endorsement**: Nothing in this formalization implies that the original author or licensor
  endorses this adaptation or its use.

## Scope

- **Mathematical content formalized** (`kryzhniy_ArXiv_v3.tex`):
  1. **Continuous Fredholm Integral Equations & Reciprocal-Time Reduction** (Section 1,
     Footnote 1; Section 4, line 207): the real Laplace relaxation operator
     $g(s) = \int_0^\infty e^{-st} f(t)\,\mathrm{d}t$ (linearity, $L^1$ bound, monotonicity, and
     $s \to \infty$ decay), the nuclear magnetic resonance (NMR) relaxometry operator
     $g(s) = \int_0^\infty e^{-s/t} f(t)\,\mathrm{d}t$, the $\tau = t^{-1}$ change-of-variables
     reduction $\mathcal{N}(f)(s) = \mathcal{L}(\tau \mapsto \tau^{-2} f(\tau^{-1}))(s)$, and rapid
     small-$t$ exponential suppression $e^{-s/t} / t^k \to 0$ as $t \to 0^+$.
  2. **Quadrature Discretization, SVD Formal Inverse, and Truncated SVD** (Section 1,
     `\label{3}`–`\label{6}`): quadrature-discretized Fredholm matrices $K_{ij} = w_j \kappa(s_i,
     t_j)$, the orthogonal SVD formal inverse $K^{-1} g = \sum_{i=1}^n s_i^{-1} (u_i^{\top} g) v_i$
     and general Moore–Penrose SVD expansion, the $n_0$-term truncated SVD regularizer
     $f_r = \sum_{i < n_0} (\beta_i / s_i) v_i$ ($\beta = U^{\top} g$) bridged to
     `Matrix.truncatedSVD`, subspace dimension bounds, and singular-mode noise amplification.
  3. **Multiplicative-Kernel Integral Regularizers & Nodal Discrepancy** (Section 2): Mellin-type integral regularizing operators $f_r(t) = \int_0^\infty g(u)\,
     \Pi(tu)\,\mathrm{d}u$ (linearity, dilation equivariance, and exponential test evaluation) and
     the discrete squared-difference discrepancy between pairs of regularized solutions.
  4. **Semilogarithmic Discretization, $\Omega = I, L_2$ Tikhonov Regularization, and Joint GCV**
     (Section 3; Section 4, lines 145–147, 210–211): logarithmically
     distributed nodes and quadrature weights on $(t_{\mathrm{min}}, t_{\mathrm{max}})$ with
     midpoint Riemann-sum convergence, parametrized Laplace and NMR matrices, the second
     divided-difference matrix $L_2$ (quadratic exactness, affine kernel characterization, and
     scaling dependence on $(t_{\mathrm{min}}, t_{\mathrm{max}})$), Chebyshev symmetrization proofs
     that $\ker K \cap \ker L_2 = \{0\}$ for all non-constant observation grids, Golub–Heath–Wahba
     GCV (`PaperLib.NumericalAnalysis.LinearAlgebra.TikhonovInfluence`) with strict positivity of
     $\mathrm{trace}(I - K K^\sharp)$, global four-parameter GCV minimizer attainment over finite
     candidate point counts and compact parameter domains, and an explicit proof that agreement
     $f_r^{(I)} = f_r^{(L)}$ does not imply proximity to an exact solution of $K f = g$.
  5. **Analytical Laplace Pair & Multi-Peak Log-Normal Relaxation Models** (Section 4,
     `\label{fig1}`–`\label{fig5}`): exact closed-form Laplace
     transform $\int_0^\infty e^{-st}\,\frac{1}{2t\sqrt{2\pi t}} e^{-1/(8t)}\,\mathrm{d}t =
     \exp(-\sqrt{s/2})$ via the Lévy distribution of scale $1/4$, analysis of the typographical
     power-law expression in `\label{13}` paired with the precision-parametrized log-normal density
     $f_{\mathrm{corr}}(t; S, \theta)$ (unique global mode $t_{\max} = \theta e^{-1/S} \to \theta$
     and weak convergence to $\delta_\theta$ as $S \to \infty$), and multi-peak log-normal mixture
     properties instantiated on the parameter configurations of Figures 2–5.
- **Empirical computations outside formalization scope**:
  Simulated noisy inversions, figure plot renderings (`Figures 1–6`, whose external `.pdf` graphics
  and experimental NMR dataset `GI55A` are not part of the TeX source), qualitative visual peak
  comparisons, and external GitHub / Google Drive Jupyter notebooks cited in Sections 2, 4, and 5
  are outside the scope of formal mathematical proof.

## Module Overview

| Source Section (`kryzhniy_ArXiv_v3.tex`) | Lean Module | Main Mathematical Results |
|:--- |:--- |:--- |
| Sections 1–2 (`\label{1}`, `\label{3}`–`\label{8}`) & Section 4 (line 207) | `Papers/arxiv_2307_05878/FredholmOperators.lean` | Laplace & NMR integral operators, $\tau = t^{-1}$ reduction, small-$t$ NMR suppression, quadrature matrices, SVD/TSVD expansions & noise amplification, Mellin integral regularizers, two-solution discrepancy |
| Section 3 & Section 4 (lines 145–147, 210–211) | `Papers/arxiv_2307_05878/ParametrizedRegularization.lean` | Semilogarithmic quadrature & convergence, $L_2$ second divided differences, Laplace/NMR trivial joint kernel ($\ker K \cap \ker L_2 = \{0\}$), $\Omega = I, L_2$ Tikhonov optimality, positive-DoF 4-parameter GCV attainment, $f_r^{(I)} = f_r^{(L)}$ non-exactness |
| Section 4 (`\label{fig1}`–`\label{fig5}`) | `Papers/arxiv_2307_05878/RelaxationExamples.lean` | Exact Lévy Laplace pair $\exp(-\sqrt{s/2})$, literal `\label{13}` power-law counterexamples, precision log-normal mode $\theta e^{-1/S}$ & weak $\delta_\theta$ limit, multi-peak mixtures & Figures 2–5 instances |
| Reusable GCV & Tikhonov influence infrastructure | `PaperLib/NumericalAnalysis/LinearAlgebra/TikhonovInfluence.lean` | Influence & residual matrices, `residualDoF`, Golub–Heath–Wahba `gcvScore`, orthogonal conjugation invariance, constant-diagonal LOO identity, `genTikhonovRegMatrix` Loewner bounds $0 \preceq K K^\sharp \preceq I$ & exact DoF positivity criterion, SVD spectral formula |
| Umbrella module | `Papers/arxiv_2307_05878.lean` | Public re-export of all three paper modules |
