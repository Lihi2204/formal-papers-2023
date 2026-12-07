# Formalization of `arXiv:2307.05878v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical operators, discretization schemes, Tikhonov and truncated
singular value decomposition (SVD) regularizers, generalized cross-validation (GCV) criteria, and
analytical relaxation test models in *Exponential relaxation data analysis by parametrized
regularization of severely ill-posed Fredholm integral equations of the first kind* by Vladimir V.
Kryzhniy (`arXiv:2307.05878v3`).

## Formalization Notes

The notes below record the typographical formula repair and specification choices encountered while
formalizing `arXiv:2307.05878v3` (*Exponential relaxation data analysis by parametrized
regularization of severely ill-posed Fredholm integral equations of the first kind* by Vladimir V.
Kryzhniy; compiled source `kryzhniy_ArXiv_v3.tex`).

### 1. Log-Normal Component Formula in Section 4, Equation (12) (`kryzhniy_ArXiv_v3.tex`, lines 166–171)

- **Source location (`arXiv:2307.05878v3`)**: `kryzhniy_ArXiv_v3.tex`,
  Section 4 (*Numerical Examples*), displayed Equation (12) (lines 166–171):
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
  In the displayed expression of Equation (12) in `arXiv:2307.05878v3`, $S$ appears in the
  denominator of both $\sqrt{2\pi S}$ and the exponent, and the exponent omits the minus sign and
  square on $(\log t - \log \theta)^2$. Simplifying the literal printed expression on $t > 0$ gives
  the pure power law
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

### 2. Unspecified Semilogarithmic Quadrature and $L_2$ Stencil (Section 3, lines 115–117; Section 4, line 146)

- **Mathematical note**: Section 3 (`kryzhniy_ArXiv_v3.tex`, lines 115–117) describes $n$
  logarithmically distributed quadrature points on $(t_{\mathrm{min}}, t_{\mathrm{max}})$ without
  specifying the exact rule (midpoint vs. endpoint/trapezoidal), and Section 4 (line 146)
  introduces $L_2$ as a matrix approximating the second derivative without specifying a finite-difference
  stencil.
- **Formalization (`Papers/arxiv_2307_05878/ParametrizedRegularization.lean`)**:
  The formalization instantiates canonical midpoint semilogarithmic quadrature (`semilogNode`,
  `semilogWeight`, proved convergent to the Riemann/interval integral in
  `tendsto_sum_semilogWeight_mul_intervalIntegral`) and the three-point second divided-difference
  stencil (`secondDivDiffMatrix`, `semilogSecondDiff`), and also proves quadrature- and
  stencil-general trivial joint kernel and GCV denominator positivity theorems
  (`hasJointTrivialKernel_of_strictMono_ratio_of_ker_affine`,
  `hasJointTrivialKernel_laplaceQuadMatrix_of_ker_affine`,
  `hasJointTrivialKernel_nmrQuadMatrix_of_ker_affine`,
  `hasJointTrivialKernel_laplaceQuadMatrix_fornberg`,
  `hasJointTrivialKernel_nmrQuadMatrix_fornberg`,
  `residualDoF_laplaceQuadMatrix_pos_of_ker_affine`,
  `residualDoF_nmrQuadMatrix_pos_of_ker_affine`) for arbitrary strictly increasing positive nodes
  `t`, positive weights `w`, and any affine-kernel stabilizer $\Omega$ (including
  `fornbergDiffMatrix t 2`).

### 3. Four-Parameter GCV Domain and Necessary Regularity Hypotheses (Section 3, Eq. (10), lines 129–136)

- **Mathematical note**: Equation (10) (`kryzhniy_ArXiv_v3.tex`, lines 129–136) writes
  $\min_{\alpha, n, t_{\mathrm{min}}, t_{\mathrm{max}}}$ over an unspecified parameter domain,
  whereas an unconstrained infimum over the open domain $(0, \infty) \times \{0 < t_{\mathrm{min}} <
  t_{\mathrm{max}}\}$ need not be attained. Furthermore, for $\Omega = L_2$ and $n \ge 2$, both
  non-constant observation points ($\exists i_1, i_2,\ s_{i_1} \ne s_{i_2}$) and $|m| > 2$ are
  mathematically necessary for $\ker K \cap \ker L_2 = \{0\}$ and nonzero GCV denominator
  $\mathrm{trace}(I - K K^\sharp) > 0$.
- **Formalization (`Papers/arxiv_2307_05878/ParametrizedRegularization.lean`)**:
  Global minimizer attainment (`exists_isMinOn_laplaceParamGcvId`,
  `exists_isMinOn_laplaceParamGcvL2`, `exists_isMinOn_nmrParamGcvId`,
  `exists_isMinOn_nmrParamGcvL2`) is formalized over a nonempty finite candidate grid-size set
  `ns` and a nonempty compact domain `P ⊆ {p | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < p.2.2}`, and the
  necessity of both $\Omega = L_2$ hypotheses is proved in
  `not_hasJointTrivialKernel_paramLaplaceMatrix_semilogSecondDiff_of_const`,
  `not_hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff_of_const`,
  `residualDoF_paramLaplaceMatrix_semilogSecondDiff_eq_zero_of_card_le_two`, and
  `residualDoF_paramNmrMatrix_semilogSecondDiff_eq_zero_of_card_le_two`.

### 4. Non-Exactness of Agreeing Reconstructions (Section 4, lines 209–211)

- **Mathematical note**: Section 4 (`kryzhniy_ArXiv_v3.tex`, lines 209–211, Figure 5) observes that
  closeness of the $\Omega = I$ and $\Omega = L_2$ regularized reconstructions $f_r^{(I)}$ and
  $f_r^{(L)}$ does not imply closeness to the exact solution $f_{\mathrm{exact}}$.
- **Formalization (`Papers/arxiv_2307_05878/ParametrizedRegularization.lean`, `Papers/arxiv_2307_05878/OverdeterminedNonExactness.lean`)**:
  This logical negation is established both via an underdetermined $2 \times 3$ nullspace witness
  (`exists_underdetermined_tikhonov_far_from_exact`, `exists_laplace_close_regularized_far_from_exact`)
  and via full-column-rank ($\ker K = \{0\}$) overdetermined $(n + 1) \times n$ nonzero-data
  ($g = K f_{\mathrm{exact}} \ne 0$) NMR and general injective-operator theorems: exact equality
  $f_r^{(I)} = f_r^{(L)} \ne 0$ far from $f_{\mathrm{exact}}$
  (`exists_overdetermined_nmr_equal_regularized_far_from_exact`) and fixed-grid arbitrary closeness
  $\|f_r^{(I)} - f_r^{(L)}\|_2^2 < \varepsilon$ far from $f_{\mathrm{exact}}$
  (`exists_close_regularized_far_from_exact_of_ker_eq_bot`,
  `exists_overdetermined_nmr_close_regularized_far_from_exact`).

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
- **Modifications / Adaptation Notice**: The Lean 4 modules `Papers/arxiv_2307_05878/*.lean`,
  together with `README.md`, constitute an AI-generated formalization adapted from the
  `arXiv:2307.05878v3` preprint.
- **Non-Endorsement**: Nothing in this formalization implies that the original author or licensor
  endorses this adaptation or its use.

## Scope

- **Mathematical content formalized** (`kryzhniy_ArXiv_v3.tex`):
  1. **Continuous Fredholm Integral Equations & Reciprocal-Time Reduction** (Section 1, Eq. (1),
     Footnote 1, Eq. (2); Section 4, line 207): the real Laplace relaxation operator
     $g(s) = \int_0^\infty e^{-st} f(t)\,\mathrm{d}t$ (linearity, $L^1$ bound, monotonicity, and
     $s \to \infty$ decay), the nuclear magnetic resonance (NMR) relaxometry operator
     $g(s) = \int_0^\infty e^{-s/t} f(t)\,\mathrm{d}t$, the $\tau = t^{-1}$ change-of-variables
     reduction $\mathcal{N}(f)(s) = \mathcal{L}(\tau \mapsto \tau^{-2} f(\tau^{-1}))(s)$, and rapid
     small-$t$ exponential suppression $e^{-s/t} / t^k \to 0$ as $t \to 0^+$.
  2. **Quadrature Discretization, SVD Formal Inverse, and Truncated SVD** (Section 1,
     Eqs. (3)–(6), lines 43–83): quadrature-discretized Fredholm matrices $K_{ij} = w_j \kappa(s_i,
     t_j)$, the orthogonal SVD formal inverse $K^{-1} g = \sum_{i=1}^n s_i^{-1} (u_i^{\top} g) v_i$
     and general Moore–Penrose SVD expansion, the $n_0$-term truncated SVD regularizer
     $f_r = \sum_{i < n_0} (\beta_i / s_i) v_i$ ($\beta = U^{\top} g$) bridged to
     `Matrix.truncatedSVD`, subspace dimension bounds, and singular-mode noise amplification.
  3. **Multiplicative-Kernel Integral Regularizers & Nodal Discrepancy** (Section 2, Eqs. (7)–(8),
     lines 95–112): Mellin-type integral regularizing operators $f_r(t) = \int_0^\infty g(u)\,
     \Pi(tu)\,\mathrm{d}u$ (linearity, dilation equivariance, and exponential test evaluation) and
     the discrete squared-difference discrepancy between pairs of regularized solutions.
  4. **Semilogarithmic Discretization, $\Omega = I, L_2$ Tikhonov Regularization, and Joint GCV**
     (Section 3, Eqs. (9)–(10), lines 115–141; Section 4, lines 145–147, 209–211): logarithmically
     distributed nodes and quadrature weights on $(t_{\mathrm{min}}, t_{\mathrm{max}})$ with
     midpoint Riemann-sum convergence, parametrized Laplace and NMR matrices, the second
     divided-difference matrix $L_2$ (quadratic exactness, affine kernel characterization, and
     scaling dependence on $(t_{\mathrm{min}}, t_{\mathrm{max}})$), Chebyshev symmetrization proofs
     that $\ker K \cap \ker L_2 = \{0\}$ for both canonical midpoint/$L_2$ and general positive
     quadratures and affine-kernel stabilizers, Golub–Heath–Wahba GCV
     (`PaperLib.NumericalAnalysis.LinearAlgebra.TikhonovInfluence`) with strict positivity of
     $\mathrm{trace}(I - K K^\sharp)$, global four-parameter GCV minimizer attainment over finite
     candidate point counts and compact parameter domains with necessity proofs for $2 < |m|$ and
     non-constant $s$, and non-exactness of agreeing or close reconstructions $f_r^{(I)}$ and
     $f_r^{(L)}$ via both underdetermined nullspace and overdetermined full-column-rank nonzero-data
     constructions.
  5. **Analytical Laplace Pair & Multi-Peak Log-Normal Relaxation Models** (Section 4,
     Figures 1–5, Eqs. (11)–(12), lines 148–212): exact closed-form Laplace
     transform $\int_0^\infty e^{-st}\,\frac{1}{2t\sqrt{2\pi t}} e^{-1/(8t)}\,\mathrm{d}t =
     \exp(-\sqrt{s/2})$ via the Lévy distribution of scale $1/4$, analysis of the typographical
     power-law expression in Eq. (12) paired with the precision-parametrized log-normal density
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
| Sections 1–2 (Eqs. (1)–(8), lines 26–112) & Section 4 (line 207) | `Papers/arxiv_2307_05878/FredholmOperators.lean` | Laplace & NMR integral operators, $\tau = t^{-1}$ reduction, small-$t$ NMR suppression, quadrature matrices, SVD/TSVD expansions & noise amplification, Mellin integral regularizers, two-solution discrepancy |
| Section 3 (Eqs. (9)–(10), lines 115–141) & Section 4 (lines 145–147, 210–211) | `Papers/arxiv_2307_05878/ParametrizedRegularization.lean` | Semilogarithmic quadrature & convergence, $L_2$ second divided differences, general & canonical Laplace/NMR trivial joint kernel ($\ker K \cap \ker \Omega = \{0\}$) and non-constant $s$ necessity, $\Omega = I, L_2$ Tikhonov optimality, positive-DoF 4-parameter GCV attainment & $2 < |m|$ necessity, underdetermined $f_r^{(I)} = f_r^{(L)}$ non-exactness |
| Section 4 (lines 209–211) | `Papers/arxiv_2307_05878/OverdeterminedNonExactness.lean` | Full-column-rank $(n+1) \times n$ Vandermonde injectivity ($\ker K = \{0\}$) for NMR & Laplace matrices, overdetermined nonzero-data ($g \ne 0$) non-exactness for exact $f_r^{(I)} = f_r^{(L)} \ne 0$ and fixed-grid $\|f_r^{(I)} - f_r^{(L)}\|_2^2 < \varepsilon$ |
| Section 4 (Figures 1–5, Eqs. (11)–(12), lines 148–212) | `Papers/arxiv_2307_05878/RelaxationExamples.lean` | Exact Lévy Laplace pair $\exp(-\sqrt{s/2})$, literal Eq. (12) power-law counterexamples, precision log-normal mode $\theta e^{-1/S}$ & weak $\delta_\theta$ limit, multi-peak mixtures & Figures 2–5 instances |
| Reusable GCV & Tikhonov influence infrastructure | `PaperLib/NumericalAnalysis/LinearAlgebra/TikhonovInfluence.lean` | Influence & residual matrices, `residualDoF`, Golub–Heath–Wahba `gcvScore`, orthogonal conjugation invariance, constant-diagonal LOO identity, `genTikhonovRegMatrix` Loewner bounds $0 \preceq K K^\sharp \preceq I$ & exact DoF positivity criterion, SVD spectral formula |
