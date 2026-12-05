# Formalization of *A Continuation Method for Fitting a Bandlimited Curve to Points in the Plane* (`arXiv:2301.04241v1`)

This directory contains a Lean 4 formalization of Mohan Zhao and Kirill Serkh,
*"A Continuation Method for Fitting a Bandlimited Curve to Points in the Plane"*
(`arXiv:2301.04241v1`), proved in Lean with standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record minor typographical, boundary-indexing, and non-uniform bandwidth collocation
discrepancies noticed while formalizing Mohan Zhao and Kirill Serkh, *"A Continuation Method for
Fitting a Bandlimited Curve to Points in the Plane"* (`arXiv:2301.04241v1`,
`test131.tex`). Each item pairs a compiling counterexample to the
literal printed statement on genuine smooth inputs with the amended statement proved in Lean with
standard Lean axioms.

---

### 1. Discrete Chebyshev Transform Parenthesization & Nyquist Normalization (§2.3, Eqs. `eq:chebcoefs0`–`eq:chebcoefs`)

- **Source location**: `arXiv:2301.04241v1` (`test131.tex`, §2.3, lines 742–755,  and ).
- **Note**:
  1. In both `eq:chebcoefs0` and `eq:chebcoefs`, the closing parenthesis of $\bigl(\frac{1}{2}(f(x_0) \pm f(x_{n-1}))\bigr)$ appears immediately before $+\sum_{i=1}^{n-2} f(x_i) T_k(x_i)$, so the normalization prefactor $\frac{1}{n-1}$ (for $k = 0$) or $\frac{2}{n-1}$ (for $k \ge 1$) multiplies only the endpoint term rather than the full Lobatto quadrature sum.
  2. Even with outer parentheses enclosing the entire sum, `eq:chebcoefs` specifies the prefactor $\frac{2}{n-1}$ for all $k = 1, \dots, n - 1$. At the top Lobatto mode $k = n - 1$, discrete cosine orthogonality $\sum_{i=0}^{n-1}'' T_{n-1}(x_i)^2 = \sum_{i=0}^{n-1}'' 1 = n - 1$ requires the prefactor $\frac{1}{n-1}$ (matching $k = 0$) rather than $\frac{2}{n-1}$ in order to satisfy the collocation equations `eq:chebcoefsdef` (line 728).
- **Counterexamples & amended theorem (`Papers/arxiv_2301_04241/ChebyshevSpectral.lean`)**:
  - `erratum_printedChebCoef0_counterexample`: for $n = 3$ and $f \equiv 1$ on $[-1, 1]$, `printedChebCoef0` yields $\frac{3}{2} \neq 1$ and fails collocation at every Lobatto node.
  - `erratum_printedChebCoef_counterexample`: for $n = 3$ and $f(x) = T_2(x) = 2x^2 - 1$, using $\frac{2}{n-1}$ at $k = n - 1 = 2$ yields $\hat{f}_2 = 2 \neq 1$ and reconstructs $2 T_2(x) \neq f(x)$ at all three Lobatto nodes.
  - `discreteChebyshevCoeff` and `chebyshevSeries_discreteChebyshevCoeff` prove exact collocation inversion for all $n \ge 2$ when $\frac{1}{n-1}$ is applied to the full Lobatto sum at $k \in \{0, n - 1\}$ and $\frac{2}{n-1}$ is applied to the full Lobatto sum for $1 \le k \le n - 2$.

---

### 2. Boundary Modes in Chebyshev Spectral Differentiation & Integration (§2.3.1)

- **Source location**: `arXiv:2301.04241v1` (`test131.tex`, §2.3.1, lines 760–783 and lines 785–818,  and ).
- **Note**:
  1. Line 760 states $2 T_k(x) = \frac{T'_{k+1}(x)}{k+1} - \frac{T'_{k-1}(x)}{k-1}$ for $k \ge 1$, where the denominator $k - 1$ vanishes at $k = 1$ (the identity holds for $k \ge 2$, while $2 T_1 = \frac{1}{2} T'_2$). In lines 780–782, the backward loop iterates $k = n - 1, \dots, 2$ updating $\hat{f}'_{k-1} \leftarrow 2k\hat{f}_k$ and $\hat{f}_{k-2} \leftarrow \frac{k}{k-2}\hat{f}_k + \hat{f}_{k-2}$, which divides by $k - 2 = 0$ at $k = 2$, stops before computing $\hat{f}'_0$ from $k = 1$, and omits the $\frac{1}{2}$ normalization on mode $0$.
  2. Similarly, `eq:chebint` (lines 787 and 805) writes $\frac{1}{k-1}$ in a sum starting at $k = 1$. In the in-place integration procedure (lines 810–818), pre-assigning $\hat{f}_1 \leftarrow \hat{f}_1 + \hat{f}_0$ *before* iterating $k = n - 1, \dots, 1$ causes $\hat{f}_0$ to be integrated a second time during the $k = 1$ update $\hat{f}_2 \leftarrow \hat{f}_2 + \frac{\hat{f}_1}{4}$.
- **Counterexamples & amended theorems (`Papers/arxiv_2301_04241/ChebyshevSpectral.lean`)**:
  - `erratum_printedChebDiff_missing_zero_mode` and `erratum_printedChebDiff_unnormalized_zero_mode` demonstrate on $f(x) = T_1(x) + T_2(x)$ ($n = 3$) and $f(x) = T_3(x)$ ($n = 4$) that omitting $k = 1$ or the $\frac{1}{2}$ zero-mode factor yields incorrect derivatives; `chebyshevDiffCoeffs` and `chebyshevSeries_chebyshevDiffCoeffs` prove the exact spectral derivative for all $n$.
  - `erratum_printedChebInt_counterexample` shows on $n = 2, f(x) = T_0(x) = 1$ that pre-mutating $\hat{f}_1 \leftarrow \hat{f}_1 + \hat{f}_0$ produces spurious mode $\hat{\tilde{f}}_2 = \frac{1}{4} \neq 0$; `chebyshevIntCoeffs` and `chebyshevSeries_chebyshevIntCoeffs` prove exact spectral integration on $[-1, t]$ for all $n$.

---

### 3. Extra `1 / n` Prefactor in Centered-DFT Spectral Calculus (§2.4.1, Eqs. `eq:dftdiff` & `eq:dftint`)

- **Source location**: `arXiv:2301.04241v1` (`test131.tex`, §2.4.1, lines 888, 895 , and lines 906, 913, 922 ).
- **Note**: In §2.4, the centered DFT `eq:rmk1` (line 848) already absorbs the factor $\frac{1}{n}$ into $\hat{f}_k$, so the truncated Fourier series `eq:dft3` (line 872) is $f(x) \approx \sum_{k=-n/2}^{n/2-1} \hat{f}_k e^{2\pi i k x}$ with no outer $\frac{1}{n}$. Differentiating and integrating `eq:dft3` termwise therefore has no outer $\frac{1}{n}$ prefactor, whereas lines 888, 895, 906, 913, and 922 write an additional $\frac{1}{n}$ outside the sum (scaling the derivative and integral by $\frac{1}{n}$). Note that the coefficient assignment rules in prose at lines 899–900 ($\hat{f}'_k = 2\pi i k \hat{f}_k$) and lines 927–929 ($\hat{\tilde{f}}_k = \frac{\hat{f}_k}{2\pi i k}$) are themselves exact once used without the extra $\frac{1}{n}$.
- **Counterexamples & amended theorems (`Papers/arxiv_2301_04241/FourierFilter.lean`)**:
  - `erratum_printedFourierDiff_counterexample` and `erratum_printedFourierInt_counterexample` verify on $n = 4, f(x) = e^{2\pi i x}$ ($\hat{f}_1 = 1$) that the extra $\frac{1}{4}$ factor under-scales both $f'(0)$ and $\int_0^{1/4} f(x)\,dx$ by a factor of $4$.
  - `hasDerivAt_trigInterp`, `integral_trigInterp`, and `periodic_integral_trigInterp_iff` prove exact termwise differentiation and periodic zero-mean integration without the extraneous $\frac{1}{n}$.

---

### 4. Discrete Gaussian Filter Sampling & Circular Convolution (§2.5, Eq. `eq:filterf2`)

- **Source location**: `arXiv:2301.04241v1` (`test131.tex`, §2.5, lines 946–956 and line 970 ).
- **Note**:
  1. Lines 946–956 state that the IDFT $g_0, \dots, g_{n-1}$ of the truncated Gaussian multiplier $\hat{g}_k = e^{-\pi k^2 / a^2}$ ($k = -n/2, \dots, n/2 - 1$) coincides with the unperiodized continuous Gaussian $g(x) = a e^{-\pi a^2 x^2}$ at $x_j = j/n$. Because $\hat{g}_k$ is finitely truncated in frequency (and periodic in index), its finite IDFT is an aliased/truncated trigonometric sum rather than exact pointwise samples of $a e^{-\pi a^2 x^2}$.
  2. Equation `eq:filterf2` (line 970) writes the IDFT of the pointwise product $\hat{h}_k = \hat{g}_k \hat{f}_k$ as the non-circular causal sum $h_j = \frac{1}{n} \sum_{k=0}^j g_k f_{j-k}$ ($j = 0, \dots, n - 1$), omitting wrap-around terms $k > j$ where $(j - k) \bmod n \in \{j + 1, \dots, n - 1\}$.
- **Counterexamples & amended theorems (`Papers/arxiv_2301_04241/FourierFilter.lean`)**:
  - `erratum_gaussianIDFT_ne_kernel_counterexample`: at $n = 2, a = 1, j = 0$, the IDFT evaluates to $1 + e^{-\pi} \neq 1 = g(0)$.
  - `erratum_printedFilterConv_counterexample`: at $n = 3, a = 1, f = (0, 0, 1), j = 0$, the truncated sum `eq:filterf2` gives $0$, whereas the exact filtered IDFT is $\frac{1 - e^{-\pi}}{3} \neq 0$.
  - `centeredIDFT_fourierGaussianFilter_eq_circularConv` proves the exact cyclic convolution identity over $\mathbb{Z}/n\mathbb{Z}$.

---

### 5. Euclidean Rigid-Motion / Similarity Invariance vs. General Affine Shears (§1 & §3.5)

- **Source location**: `arXiv:2301.04241v1` (`test131.tex`, §1 line 419 and §3.5 line 1334).
- **Note**: Lines 419 and 1334 describe the curve construction and centroid/rotation repositioning step (`eq:repos2`) as producing an "affine invariant" curve. Because filtering acts on arc-length speed $s'(t) = \lVert \gamma'(t)\rVert_2$ and Euclidean tangential angle $\theta(t) = \mathrm{atan2}(y'(t), x'(t))$, and repositioning optimizes over rigid translations $(\Delta x, \Delta y)$ and orthogonal rotations $\psi \in \mathbb{R}$, the construction is equivariant under proper Euclidean rigid motions (and uniform positive similarities when bandwidths scale accordingly), rather than under general non-conformal affine maps such as shears.
- **Counterexamples & amended theorems (`Papers/arxiv_2301_04241/ClosureReposition.lean`)**:
  - `horizShear_unitCircle_speed_not_const`, `horizShear_unitCircle_angle_not_const_shift`, and `horizShear_square_reposition_residual_pos` prove that under the nonsingular horizontal shear $S(x, y) = (x + y, y)$ (`horizShear_bijective`), the unit circle loses constant speed ($2\pi\sqrt{2}$ vs. $2\pi$), its tangential angle does not shift by a constant modulo $2\pi$, and rigidly repositioning the unit-circle vertices to match their sheared images leaves a strictly positive least-squares residual for every $(\psi, \Delta)$.
  - `reconstructCurve_similarityMap`, `repositionObjective_rigidMotion_both`, and `repositionPoint_opt_rigidMotion_target` establish exact equivariance under Euclidean similarities and rigid motions.

---

### 6. Non-Uniform Per-Point Gaussian Collocation Singularity (§3.6)

- **Source location**: `arXiv:2301.04241v1` (`test131.tex`, §3.6, lines 1345, 1354–1355, and 1379–1391).
- **Note**: Section 3.6 defines per-point Gaussian perturbation functions $g_j(t) = e^{-\sigma_j ((t - \tilde{t}_j)/L)^2}$ (open) and $g_j(t) = \sum_{k \in \mathbb{Z}} e^{-\sigma_j ((t - \tilde{t}_j)/L + k)^2}$ (closed) with individual bandwidths $\sigma_j > 0$ and solves the $(n + 1) \times (n + 1)$ collocation systems $G c_x = \mathbf{C}_x - x(\tilde{t})$, $G c_y = \mathbf{C}_y - y(\tilde{t})$ (`G_{ij} = g_j(\tilde{t}_i)`) without imposing either uniform bandwidth ($\sigma_0 = \dots = \sigma_n$) or a separation-dependent lower bound on $\min_i \sigma_i$. While uniform $\sigma_j \equiv \sigma > 0$ guarantees strict positive definiteness for all distinct footpoints, arbitrary strictly positive non-uniform $\sigma_j > 0$ can produce a singular non-symmetric collocation matrix $G$ whose perturbation linear system has no solution.
- **Counterexample & amended theorems (`Papers/arxiv_2301_04241/GaussianSchedule.lean` & `ContinuationLoop.lean`)**:
  - `erratum_nonUniformOpenGaussian_singular_counterexample`: for $n = 2$, $L = 1$, strictly increasing footpoints $\tilde{t} = (0, 1/2, 1) \subseteq [0, 1]$, and strictly positive per-point bandwidths $\sigma = (4\log\frac{4}{3},\, 4\log\frac{384}{337},\, 4\log\frac{4}{3})$, the collocation matrix satisfies $G (1, -3/2, 1)^T = 0$, $\det G = 0$, $\neg\,\mathrm{IsUnit}(G)$, and admits no perturbation vector $(c_x, c_y)$ interpolating $\mathbf{C} = ((1,0),(0,0),(0,0))$ from $p \equiv 0$.
  - Unique collocation solvability holds under either (a) uniform bandwidth $\sigma_j \equiv \sigma_0 > 0$ (`posDef_openGaussianMatrix`, `posDef_periodicGaussianMatrix`, `isUnit_openGaussianVarMatrix_const`, `isUnit_periodicGaussianVarMatrix_const`), or (b) arbitrary per-point bandwidths $\sigma_j \ge \sigma_{\min} > 0$ whose minimum bandwidth $\sigma_{\min}$ satisfies the strict row diagonal-dominance separation threshold (`isStrictlyRowDiagDominant_openGaussianVarMatrix`, `isUnit_openGaussianVarMatrix_of_min_sigma`, `isStrictlyRowDiagDominant_periodicGaussianVarMatrix`, `isUnit_periodicGaussianVarMatrix_of_min_sigma`, formalizing the $\min_i \sigma_i$ banded regime of line 1391).

## Source & Attribution

- **Title**: *A Continuation Method for Fitting a Bandlimited Curve to Points in the Plane*
- **Author(s)**: Mohan Zhao, Kirill Serkh
- **Copyright**: Copyright © 2023 Mohan Zhao, Kirill Serkh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.04241 (`arXiv:2301.04241v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, algebraic identities, spectral transforms, linear collocation systems,
variational subproblems, and continuation invariants in §2 and §3 of `arXiv:2301.04241v1` are
formalized in Lean with standard Lean axioms on `EuclideanSpace ℝ (Fin 2)`:

- **Planar Curve Geometry (§2.1)**: velocity vector $T(t) = (x'(t), y'(t))$, cumulative arc length
  $s(t) = \int_a^t \lVert T(\tau)\rVert\,d\tau$ and $s'(t) = \lVert T(t)\rVert$, principal
  tangential angle $\theta(t) = \mathrm{atan2}(y'(t), x'(t)) \in (-\pi, \pi]$, continuous angle
  unwrapping with integer winding jump $2\pi\omega$, linear-ramp periodic detrending, exact curve
  reconstruction from $(s', \theta)$, and closed-curve integral closure conditions.
- **Cubic Bézier Curves & $C^2$ Interpolating Splines (§2.2, §3.1)**: general degree-$m$ and cubic
  Bézier curves, exact first and second derivatives, interior $C^1$ and $C^2$ control-point
  matching equivalences, strict row diagonal dominance and unique solvability of both the open
  clamped tridiagonal system and the closed cyclic-tridiagonal system (together with invertible
  row equivalence to the paper's eliminated boundary equation), exact knot interpolation, and
  global $C^2$ regularity (`ContDiffOn ℝ 2` on $[0, n]$ for open curves and $(n + 1)$-periodic
  `ContDiff ℝ 2` on $\mathbb{R}$ for closed curves).
- **Chebyshev & Fourier Spectral Calculus and Gaussian Filtering (§2.3–§2.5, §3.2–§3.3)**:
  Chebyshev–Gauss–Lobatto nodes, discrete cosine orthogonality, exact collocation inversion of the
  Discrete Chebyshev Transform, Chebyshev spectral differentiation and integration recurrences,
  standard and centered DFT/IDFT inversion, Hermitian conjugate symmetry for real sequences,
  Fourier spectral differentiation and zero-mean periodic integration, Gaussian low-pass circular
  convolution, symmetric cosine-to-Fourier Chebyshev filtering, and $C^\infty$ open and closed
  filtered curve reconstructions.
- **Curve Closure, Rigid Repositioning, Gaussian Perturbations & Continuation Loop (§3.4–§3.8)**:
  two-step trapezoidal Gram–Schmidt speed orthogonalization (proving exact discrete orthogonality
  to $\cos\theta$ and $\sin\theta$, idempotence, and unique $\ell^2$ distance optimality, alongside
  its continuous $L^2[0, L]$ counterpart), centroid-and-rotation Procrustes decoupling and global
  closed-form minimizer $(\psi^*, \Delta^*)$, centroid radial-rescaling closest-point distortion
  (Remark `rem:repos1`), Euclidean rigid-motion and similarity equivariance, open and $L$-periodized
  Gaussian lattice-sum collocation for both uniform bandwidth $\sigma > 0$ (strict positive
  definiteness `Matrix.PosDef` via Bochner characteristic-function positivity and Gaussian Poisson
  summation + Vandermonde) and per-point bandwidth schedules $\sigma : \mathrm{Fin}(n+1) \to \mathbb{R}$
  (strict row diagonal dominance governed by $\min_i \sigma_i$), unique exact data-point
  interpolation $\tilde{\bar{\gamma}}(\tilde{t}_i) = \mathbf{C}_i$, closest-point tangential
  orthogonality, spectral termination thresholds $\delta_\theta, \delta_{s'}$ and exponential-decay
  mode-count identity $n_{\mathrm{coefs}}^\delta$, and concrete end-to-end open and closed
  continuation pipelines.
- **Empirical Benchmarks (§4)**: Section 4 of the preprint reports Fortran/FFTW wall-clock timings
  and visual plots on sampled planar curves; in this formalization, concrete open and closed
  analytic and cubic-spline benchmarks (parabola, unit circle, square spline, 3-point open Bézier
  spline, and non-circular ellipse with both uniform and non-uniform per-point bandwidth schedules)
  instantiate and verify all pipeline hypotheses, spectral-feedback runners, and invariants
  simultaneously.

Minor typographical, boundary-indexing, and non-uniform bandwidth collocation discrepancies noticed
in several formulas of `arXiv:2301.04241v1` are documented in `## Formalization Notes`, each paired
with both a compiling counterexample to the literal printed statement and a proof of the repaired
result.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §2.1, §3.2.2, §3.3 | `Papers/arxiv_2301_04241/Geometry.lean` | `tangentVec`, `arcLength`, `deriv_arcLength`, `tangentialAngle`, `exists_isContinuousAngleLift`, `detrendAngle`, `reconstructCurve_tangent`, `reconstructCurve_closed_iff` |
| §2.2, §2.2.1, §3.1 (open) | `Papers/arxiv_2301_04241/BezierSpline.lean` | `bezierCurve`, `cubicBezier`, `cubicBezier_c2_eliminated_iff`, `openBezierMatrix_strictlyRowDiagDominant`, `openCubicBezierSpline`, `openCubicBezierSpline_contDiffOn`, `openCubicBezierSpline_unique_controlPoints` |
| §2.2.2, §3.1 (closed) | `Papers/arxiv_2301_04241/BezierClosed.lean` | `closedBezier_bres6_iff`, `closedBezier_bres7_iff`, `closedBezierSymmMatrix_strictlyRowDiagDominant`, `closedBezierPaperMatrix_isUnit`, `closedCubicBezierSpline_periodic`, `closedCubicBezierSpline_contDiff` |
| §2.3, §2.5 (Chebyshev), §3.2.1, §3.3.1 | `Papers/arxiv_2301_04241/ChebyshevSpectral.lean` | `discreteChebyshevCoeff`, `chebyshevSeries_discreteChebyshevCoeff`, `chebyshevDiffCoeffs`, `chebyshevSeries_chebyshevDiffCoeffs`, `chebyshevIntCoeffs`, `chebyshevSeries_chebyshevIntCoeffs`, `chebyshevSeries_cos_two_pi_eq_symm_fourier`, `filteredOpenCurve` |
| §2.4, §2.5 (Fourier), §3.2.2, §3.3.2, `rem:dft` | `Papers/arxiv_2301_04241/FourierFilter.lean` | `stdIDFT_stdDFT`, `centeredIDFT_centeredDFT`, `centeredDFT_real_conj`, `hasDerivAt_trigInterp`, `periodic_integral_trigInterp_iff`, `centeredIDFT_fourierGaussianFilter_eq_circularConv`, `filteredClosedCurve` |
| §3.4, §3.5, §1 | `Papers/arxiv_2301_04241/ClosureReposition.lean` | `closeCurveSpeed`, `isDiscreteClosedSpeed_closeCurveSpeed`, `isLeast_closeCurveSpeed_l2`, `closeContinuousSpeed`, `repositionObjective_decouple`, `repositionObjective_global_min`, `repositionPoint_opt_rigidMotion_target` |
| §3.6, §3.7, §3.8 | `Papers/arxiv_2301_04241/ContinuationLoop.lean` | `openGaussianBasis`, `periodicGaussianBasis_eq_tsum_fourier`, `posDef_openGaussianMatrix`, `posDef_periodicGaussianMatrix`, `existsUnique_openGaussian_perturbation`, `existsUnique_periodicGaussian_perturbation`, `tangential_orthogonality_of_closest_point`, `exp_neg_decayRate_mul_modeCountThreshold`, `ellipse_intended_domain_witness` |
| §3.2, §3.7, §3.8 | `Papers/arxiv_2301_04241/SpectralFeedback.lean` | `openSpectralTangent`, `closedSpectralJump`, `closedSpectralTangent`, `openSpectralContinuationStep_spec`, `closedSpectralContinuationStep_spec`, `openCurveSatisfiesTermination`, `closedCurveSatisfiesTermination`, `truncateOpenCurveCoeffs`, `truncateClosedCurveCoeffs`, `runOpenAlgorithmBounded_spec`, `runClosedAlgorithmBounded_spec` |
| §3.1–§3.8 (coupled) | `Papers/arxiv_2301_04241/Pipeline.lean` | `openSplinePipeline_spec`, `closedSplinePipeline_spec`, `concreteDiscreteClosedStep_spec`, `openSpectralContinuationStep_depends_on_curve_sigma_C`, `open_spectral_algorithm_benchmark`, `ellipse_closed_spectral_algorithm_benchmark` |
| §3.5 (`rem:repos1`), §3.6 (per-point `σ_i`), §3.8 | `Papers/arxiv_2301_04241/GaussianSchedule.lean` | `radialScale_distorts_closest_point`, `openGaussianVarMatrix`, `periodicGaussianVarMatrix`, `erratum_nonUniformOpenGaussian_singular_counterexample`, `isStrictlyRowDiagDominant_openGaussianVarMatrix`, `isStrictlyRowDiagDominant_periodicGaussianVarMatrix`, `openVarSplinePipeline_spec`, `closedVarSplinePipeline_spec`, `ellipse_nonUniform_closed_benchmark` |
| Umbrella | `Papers/arxiv_2301_04241.lean` | Re-exports all modules under `namespace Papers.arxiv_2301_04241` |
