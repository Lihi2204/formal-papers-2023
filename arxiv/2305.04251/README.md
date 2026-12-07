# Mellin Definition of the Fractional Laplacian (`arXiv:2305.04251v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gianni Pagnini and Claudio Runfola, *Mellin definition of the fractional Laplacian* (`arXiv:2305.04251v2`, `main.tex`, submitted `2023-05-07`, announced `2023-05-09`).

## Formalization Notes

The notes below record four statement discrepancies observed while formalizing Gianni Pagnini and Claudio Runfola, *Mellin definition of the fractional Laplacian* (`arXiv:2305.04251v2`, `main.tex`, `2023-05-07`).

### 1. Exponent in Ormerod's Integral Identity and Poles of Theorem 4 (`main.tex`, lines 621–644)

- **Source location**: `arXiv:2305.04251v2` (`main.tex`, Section 3.1, lines 621–622, Theorem 4, eq. (3.3); lines 634–644, eq. (3.4), citing Ormerod 1979, eq. (3)).
- **Note**:
  1. Equation (3.4) prints the radial integral identity as
     $$\int_0^\infty f(r)\, r^{s-1}\, dr = \pi^{\frac{n}{2} - s} \frac{\Gamma(s/2)}{\Gamma[(n - s)/2]} \int_0^\infty (\mathcal{F}' f)(r)\, r^{n - s}\, dr,$$
     omitting `- 1` in the radial Mellin weight on the right-hand side (`r^{n - s - 1}` is the Mellin weight at $n - s$, matching Theorem 4, eq. (3.3)).
  2. Theorem 4 states that eq. (3.3) holds by analytic continuation for all $s \in \mathbb{C}$ with $s \neq 0$, without excluding the simple poles of $\Gamma(s/2)$ at $s = -2k$ ($k \in \mathbb{N}$, $k \ge 1$). For a generic radial Schwartz function such as the Gaussian $f(x) = e^{-\pi\|x\|^2}$, $\mathcal{M}(\mathcal{F}' f)(n - s)$ is holomorphic and non-zero at $s = -2$, whereas $\Gamma(s/2)$ has a simple pole there.
- **Lean counterexamples**:
  - `Papers.arxiv_2305_04251.ormerod_identity_printed_exponent_ne` in [`Ormerod.lean`](Papers/arxiv_2305_04251/Ormerod.lean) evaluates both sides on `gaussianPi 2` in dimension $n = 2$ at $s = 1$, showing that the left-hand side equals $1/2$ whereas the printed right-hand side with weight $r^{2 - 1}$ equals $1/(2\pi)$ (`1 / 2 ≠ 1 / (2 * π)`).
  - `Papers.arxiv_2305_04251.ormerod_gaussianPi_pole_neg_two` and `Papers.arxiv_2305_04251.not_continuousAt_mellinRadialMero_gaussianPi_neg_two` in [`Ormerod.lean`](Papers/arxiv_2305_04251/Ormerod.lean) establish that $\mathcal{M}(e^{-\pi\|\cdot\|^2})$ has a genuine pole (is discontinuous) at $s = -2$.
- **Formalized statement**: `Papers.arxiv_2305_04251.ormerod_integral_identity_strip` (with weight $r^{n - s - 1}$) and `Papers.arxiv_2305_04251.ormerod_mellin_fourierPrime_mero` (with explicit pole exclusions $\forall k \in \mathbb{N},\; s \neq -2k$) in [`Ormerod.lean`](Papers/arxiv_2305_04251/Ormerod.lean).

### 2. Pole Exclusion $s \neq \alpha$ in Theorem 1 (`main.tex`, lines 407–419)

- **Source location**: `arXiv:2305.04251v2` (`main.tex`, Section 2, lines 407–419, Theorem 1, eq. (2.1)).
- **Note**: Theorem 1 states
  $$\mathcal{M}(\mathcal{L}_\alpha f)(s) = -2^\alpha \frac{\Gamma(s/2)\,\Gamma\left[\frac{n - (s - \alpha)}{2}\right]}{\Gamma\left(\frac{n - s}{2}\right)\,\Gamma\left(\frac{s - \alpha}{2}\right)}\, \mathcal{M} f(s - \alpha)$$
  for all $s \in \mathbb{C}$ with $0 < \operatorname{Re}(s) < n$, omitting the restriction $s \neq \alpha$ when $\alpha < n$. At $s = \alpha$ (which lies inside the strip $0 < \operatorname{Re}(s) < n$ whenever $\alpha < n$), $\Gamma((s - \alpha)/2)$ has a simple pole at $0$ that cancels the simple pole of the meromorphic continuation $\mathcal{M} f(s - \alpha)$ at $s - \alpha = 0$ (where $f(0) \neq 0$), so the literal quotient on the right-hand side evaluates to $0$ in Lean's totalized division while the true Mellin transform $\mathcal{M}(\mathcal{L}_\alpha f)(\alpha)$ is finite and non-zero.
- **Lean counterexample**: `Papers.arxiv_2305_04251.mellin_fractionalLaplacian_pole_at_alpha_witness` in [`FractionalLaplacianMellin.lean`](Papers/arxiv_2305_04251/FractionalLaplacianMellin.lean) exhibits $n = 2$, $\alpha = 1$, $s = 1$, and $f(x) = e^{-\pi\|x\|^2}$ (`gaussianPi 2`), where the literal right-hand side is $0$ whereas $\mathcal{M}(\mathcal{L}_1 f)(1) = -1 \neq 0$.
- **Formalized statement**: `Papers.arxiv_2305_04251.mellin_fractionalLaplacian_eq` (assuming $s \neq \alpha$) and `Papers.arxiv_2305_04251.tendsto_mellin_fractionalLaplacian_nhdsWithin_alpha` (the punctured limit as $s \to \alpha$) in [`FractionalLaplacianMellin.lean`](Papers/arxiv_2305_04251/FractionalLaplacianMellin.lean).

### 3. Removable Singularity Exclusion $s \neq \alpha - 1$ in Corollary 1 (`main.tex`, lines 430–439)

- **Source location**: `arXiv:2305.04251v2` (`main.tex`, Section 2, lines 430–439, Corollary 1, eq. (2.2)).
- **Note**: Corollary 1 states
  $$\mathcal{M}(\mathcal{D}_x^\alpha f)(s) = -\frac{\Gamma(s)\cos(\frac{\pi}{2} s)}{\Gamma(s - \alpha)\cos[\frac{\pi}{2}(s - \alpha)]}\, \mathcal{M} f(s - \alpha)$$
  for all $s \in \mathbb{C}$ with $0 < \operatorname{Re}(s) < 1$ and $0 < \alpha < 2$. When $1 < \alpha < 2$, the point $s = \alpha - 1$ lies inside the strip $0 < \operatorname{Re}(s) < 1$, and at $s = \alpha - 1$ the denominator factor $\cos[\frac{\pi}{2}(s - \alpha)] = \cos(-\pi/2)$ vanishes, so the literal right-hand side evaluates to $0$ in Lean whereas $\mathcal{M}(\mathcal{D}_x^\alpha f)(\alpha - 1)$ is non-zero.
- **Lean counterexample**: `Papers.arxiv_2305_04251.mellin_rieszDeriv_removable_pole_witness` in [`RieszDerivative.lean`](Papers/arxiv_2305_04251/RieszDerivative.lean) exhibits $\alpha = 3/2$, $s = 1/2$, and $f(x) = e^{-\pi x^2}$ (`gaussianPi 1`), showing that the literal right-hand side is $0$ while $\mathcal{M}(\mathcal{D}_x^{3/2} f)(1/2) \neq 0$.
- **Formalized statement**: `Papers.arxiv_2305_04251.mellin_rieszDeriv_eq` (assuming $0 < \operatorname{Re}(s) < 1$, $s \neq \alpha$, and $s \neq \alpha - 1$) in [`RieszDerivative.lean`](Papers/arxiv_2305_04251/RieszDerivative.lean).

### 4. Dimensional Scaling Exponent $t^{-n/\alpha}$ vs. $t^{-1/\alpha}$ in Section 4 (`main.tex`, line 1013)

- **Source location**: `arXiv:2305.04251v2` (`main.tex`, Section 4, line 1013, self-similar ansatz for the $n$-dimensional space-fractional diffusion equation eq. (4.1)).
- **Note**: For the $n$-dimensional space-fractional diffusion equation $\partial_t P = \mathcal{L}_\alpha P$ on $\mathbb{R}^n$, line 1013 prints the self-similar scaling ansatz with prefactor $t^{-1/\alpha}$, i.e., $P(x; t) = t^{-1/\alpha} \mathcal{P}(|x| t^{-1/\alpha})$, rather than $t^{-n/\alpha} \mathcal{P}(\|x\| t^{-1/\alpha})$. Because the change of variables $x = t^{1/\alpha} y$ on $\mathbb{R}^n$ has Jacobian determinant $t^{n/\alpha}$, the prefactor $t^{-1/\alpha}$ preserves unit probability mass only in dimension $n = 1$ and gives total mass $t^{(n-1)/\alpha} \neq 1$ for $n \ge 2$ and $t \neq 1$.
- **Lean counterexample**: `Papers.arxiv_2305_04251.levyStableFundamental_printed_scaling_mass_ne` in [`SpaceFractionalDiffusion.lean`](Papers/arxiv_2305_04251/SpaceFractionalDiffusion.lean) proves in dimension $n = 2$ with $\alpha = 1$ and $t = 2$ that the true fundamental solution $P_1(x; 2) = 2^{-2} \mathcal{P}_1(\|x\| 2^{-1})$ has total integral $1$, whereas the printed ansatz $2^{-1} \mathcal{P}_1(\|x\| 2^{-1})$ has total integral $2 \neq 1$.
- **Formalized statement**: `Papers.arxiv_2305_04251.levyStableFundamental_scaling` (with prefactor $t^{-n/\alpha}$) and `Papers.arxiv_2305_04251.levyStableFundamental_one_dim_scaling` (the $n = 1$ specialization with $t^{-1/\alpha}$) in [`SpaceFractionalDiffusion.lean`](Papers/arxiv_2305_04251/SpaceFractionalDiffusion.lean).

## Source & Attribution

- **Title**: *Mellin definition of the fractional Laplacian*
- **Author(s)**: Gianni Pagnini, Claudio Runfola
- **Copyright**: Copyright © 2023 Gianni Pagnini, Claudio Runfola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.04251v2 (`arXiv:2305.04251v2`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations live inside `namespace Papers.arxiv_2305_04251` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Section 2 & Section 3.1 (Ormerod's Functional Equation & Mellin Definition of $\mathcal{L}_\alpha$)**: Formalized in $n \ge 1$ dimensions for radial Schwartz functions on `EuclideanSpace ℝ (Fin n)` and extended to radial $L^1(\mathbb{R}^n)$ functions with radial integrable $\mathcal{F}'$, proving Theorem 4 (eq. (3.3)) and Theorem 1 (eq. (2.1)) along with the $s \to \alpha$ limit.
- **Section 2, Section 3.2 & Section 3.3 (Riesz, Caputo, and Riemann--Liouville Derivatives)**: Formalized in dimension $n = 1$ for $0 < \alpha < 2$ on radial Schwartz functions on `EuclideanSpace ℝ (Fin 1)` (unconditionally for Remark 2 and Theorem 2, and under $\phi(0) = 0$ for Remark 3, Theorem 3, and Corollary 4 since $\phi'(0) = 0$ holds by radial symmetry), including equivalence with $\mathcal{L}_\alpha$, Corollary 1 (eq. (2.2)), Podlubny's Caputo Mellin formula, Remarks 2 and 3 (eqs. (3.17) and (3.18)), the Mellin kernel convolution identity eq. (3.19), Theorems 2 and 3 (eqs. (2.4) and (2.7) via Mellin vertical-line uniqueness), the Hilbert transform corollary (Corollary 2, eq. (2.5), under mild decay $\|f(y)\| \le C$, $|y|\|f'(y)\| \le C$ as well as on Schwartz space), the $\alpha = 2$ reduction (Corollary 3, eq. (2.6)), and the Miller--Ross corollary (Corollary 4).
- **Section 4 (Space-Fractional Diffusion Equation)**: Formalized in arbitrary dimension $n \ge 1$, covering the Mellin-space equivalence `(4.5)`--`(4.7)`, the isotropic $\alpha$-stable Lévy fundamental solution $P_\alpha(x; t)$, its self-similar scaling $t^{-n/\alpha}\mathcal{P}_\alpha(\|x\| t^{-1/\alpha})$, unit mass normalization (under $L^1$ integrability of $P_\alpha(\cdot; t)$), pointwise satisfaction of eq. (4.1) (under absolute integrability of the $t$-differentiated spectral integrand), and the $n = 1$ specialization.

## Section-to-Module Map

| Source Section / Result (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 & 3.1 (eqs. (3.2), (3.1), radial Schwartz profiles) | [`Papers/arxiv_2305_04251/RadialSchwartz.lean`](Papers/arxiv_2305_04251/RadialSchwartz.lean) | `IsRadial`, `radialProfile`, `paperFourier`, `paperFourierPrime`, `mellinRadialMero`, `gaussianPi` |
| Sec. 3.1 & Appendix, Theorem 4 (eqs. (3.3), (3.4)) | [`Papers/arxiv_2305_04251/Ormerod.lean`](Papers/arxiv_2305_04251/Ormerod.lean) | `ormerod_integral_identity_strip`, `ormerod_mellin_fourierPrime_strip`, `ormerod_mellin_fourierPrime_mero`, `ormerod_gaussianPi_pole_neg_two` |
| Sec. 1 (eqs. (1.1), (1.3), Riesz potential) | [`Papers/arxiv_2305_04251/FractionalLaplacian.lean`](Papers/arxiv_2305_04251/FractionalLaplacian.lean) | `fractionalLaplacian`, `heatPropagator`, `fractionalLaplacian_eq_heatSemigroup`, `paperFourier_fractionalLaplacian` |
| Sec. 2 & 3.1 ($\mathcal{L}_\alpha f \in L^1(\mathbb{R}^n)$, radial preservation) | [`Papers/arxiv_2305_04251/FractionalLaplacianIntegrable.lean`](Papers/arxiv_2305_04251/FractionalLaplacianIntegrable.lean) | `integrable_fractionalLaplacian`, `integrable_paperFourierPrime_fractionalLaplacian`, `IsRadial.fractionalLaplacian` |
| Sec. 3.1 (eq. (3.3) for integrable radial functions) | [`Papers/arxiv_2305_04251/OrmerodIntegrable.lean`](Papers/arxiv_2305_04251/OrmerodIntegrable.lean) | `ormerod_mellin_fourierPrime_of_integrable` |
| Sec. 2 & 3.1, Theorem 1 (eq. (2.1)) & $s \to \alpha$ limit | [`Papers/arxiv_2305_04251/FractionalLaplacianMellin.lean`](Papers/arxiv_2305_04251/FractionalLaplacianMellin.lean) | `mellin_fractionalLaplacian_eq`, `tendsto_mellin_fractionalLaplacian_nhdsWithin_alpha`, `mellin_fractionalLaplacian_pole_at_alpha_witness` |
| Sec. 1, 2 & 3.2 (eq. (1.5), Corollary 1, eq. (2.2)) | [`Papers/arxiv_2305_04251/RieszDerivative.lean`](Papers/arxiv_2305_04251/RieszDerivative.lean) | `rieszDeriv`, `rieszDeriv_eq_fractionalLaplacian_one`, `mellin_rieszDeriv_eq`, `mellin_rieszDeriv_removable_pole_witness` |
| Sec. 3.3 (Podlubny Caputo Mellin formula & prefactor identity) | [`Papers/arxiv_2305_04251/CaputoMellin.lean`](Papers/arxiv_2305_04251/CaputoMellin.lean) | `mellin_riemannLiouvilleIntegral`, `mellin_iteratedDeriv`, `mellin_caputoDerivOrder`, `riesz_gamma_factor_eq_sin_ratio_mul_caputo_factor` |
| Sec. 3.3 & Appendix (Mellin kernel $\mathcal{K}_\alpha$ & $\alpha = 1, 2$ reductions) | [`Papers/arxiv_2305_04251/MellinKernel.lean`](Papers/arxiv_2305_04251/MellinKernel.lean) | `mellinKernelOp`, `mellinKernelOp_one`, `mellinKernelOp_two`, `mellin_kernel_trig_identity`, `integral_Ioo_one_sub_cpow_sub_one_add_cpow_div_id` |
| Sec. 3.3 & Appendix (Mellin convolution identity eq. (3.19)) | [`Papers/arxiv_2305_04251/MellinKernelConvolution.lean`](Papers/arxiv_2305_04251/MellinKernelConvolution.lean) | `HasMellinKernelDecay`, `HasMellinKernelDecay.continuousOn_mellinKernelOp`, `HasMellinKernelDecay.mellin_hilbertTransformPV_oddExt`, `HasMellinKernelDecay.mellin_mellinKernelOp` |
| Sec. 3.3 (Schwartz Caputo regularity & far-field decay) | [`Papers/arxiv_2305_04251/CaputoKernelDecay.lean`](Papers/arxiv_2305_04251/CaputoKernelDecay.lean) | `hasMellinKernelDecay_riemannLiouvilleIntegral_schwartz`, `hasMellinKernelDecay_caputoDerivOrder_one_schwartz`, `hasMellinKernelDecay_caputoDerivOrder_two_schwartz` |
| Sec. 2 & 3.3, Remarks 2–3, Theorems 2–3 (eqs. (2.4), (2.7), (3.17), (3.18)) | [`Papers/arxiv_2305_04251/RieszCaputoKernel.lean`](Papers/arxiv_2305_04251/RieszCaputoKernel.lean) | `mellin_rieszDeriv_eq_sin_ratio_caputo`, `rieszDeriv_eq_kernel_caputo`, `rieszDeriv_one_eq_neg_hilbert_deriv`, `rieszDeriv_two_eq_caputo_limit`, `rieszDeriv_eq_kernel_riemannLiouville`, `millerRossDeriv` |
| Sec. 4 (eq. (4.1), (4.5)–(4.7), Lévy fundamental solution $P_\alpha(x; t)$) | [`Papers/arxiv_2305_04251/SpaceFractionalDiffusion.lean`](Papers/arxiv_2305_04251/SpaceFractionalDiffusion.lean) | `mellin_sfde_comparison`, `levyStableFundamental`, `levyStableFundamental_scaling`, `hasDerivAt_levyStableFundamental_eq_fractionalLaplacian`, `hasDerivAt_mellin_levyStableChar` |

## Source Notes

See `## Formalization Notes` for four minor exponent, pole-exclusion, and dimensional scaling notes on `arXiv:2305.04251v2` (`main.tex`, `2023-05-07`), each accompanied by a compiling Lean counterexample and the sharp amended statement.
