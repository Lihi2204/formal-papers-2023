# A Bessel Analog of the Riesz Composition Formula (`arXiv:2311.05095v1`)

## Formalization Notes

All references below are to the compiled preprint `main.tex` (`arXiv:2311.05095v1`, Christoph Fischbacher, Fritz Gesztesy, and Roger Nichols, *"A Bessel Analog of the Riesz Composition Formula"*). For each discrepancy, the formalization proves both the amended theorem and a concrete counterexample refuting the printed expression under the paper's standing assumptions.

1. **Section 2, Lemma 2.1 (eq. `(2.6)`, `main.tex:490–499`)**:
   Under the unitary Fourier transform convention `(A.1)`, $(\mathcal{F} f)(\xi) = (2\pi)^{-n/2} \int_{\mathbb{R}^n} f(x) e^{-i x \cdot \xi}\,dx$, the printed identity $(g_{\alpha,n}^{\vee}(z; \cdot))^{\wedge}(\xi) = (|\xi|^2 - z)^{-\alpha}$ omits the $(2\pi)^{-n/2}$ prefactor.
   - **Formalization**: `bochnerFourier_besselPotentialKernel_eq_smul` proves `(bochnerFourier g_{α,n}^∨(z; ·)) ξ = (2π)^{-n/2} (|ξ|^2 - z)^{-α}` (`HelmholtzLaplacian.lean`).
   - **Counterexample**: `bochnerFourier_besselPotentialKernel_ne_printed_206` refutes the printed equality at $n = 1$, $\alpha = 1$, $z = -1$, $\xi = 0$ (`(2π)^{-1/2} ≠ 1`).

2. **Section 2, Small-Argument Asymptotics at $\alpha = n/2$ (eqs. `(2.19)`–`(2.20)`, `main.tex:585–603`)**:
   For $\alpha = n/2$, the printed leading coefficient $C_{n/2, n} = -\pi^{-n/2} 2^{1-n} \Gamma(n/2)$ in `(2.20)` (`main.tex:600`) places $\Gamma(n/2)$ in the numerator instead of the denominator. Substituting $K_0(\zeta) \sim -\ln \zeta$ into `(2.5)` yields $C_{n/2, n} = -\pi^{-n/2} 2^{1-n} \Gamma(n/2)^{-1}$.
   - **Formalization**: `besselSmallArgConst` and `besselPotentialKernel_smallArg_eq` (`BesselKernelAsymptotics.lean`).
   - **Counterexample**: `besselPotentialKernel_ne_printed_smallArg_225` refutes the printed coefficient at $n = 6$, $\alpha = 3$, $z = -1$ (where $\Gamma(3) = 2 \neq 1/2$, so the ratio of the true leading term to the printed leading term tends to $\Gamma(3)^{-2} = 1/4 \neq 1$).

3. **Section 2, Heat-Kernel Subordination Prefactor (eqs. `(2.30)`–`(2.31)`, `main.tex:682–687`)**:
   Substituting `(2.5)` into `(2.29)` omits the factor $(2\pi)^{-n/2}$ from `(2.5)`, printing $2^{-n/2}$ in place of $(4\pi)^{-n/2} = (2\pi)^{-n/2} 2^{-n/2}$.
   - **Formalization**: `besselPotentialKernel_eq_integral_div` and `besselPotentialKernel_eq_integral_heatKernel` (`BesselKernel.lean`).
   - **Counterexample**: `besselPotentialKernel_ne_printed_heatKernel_236` refutes the printed prefactor at $n = 1$, $\alpha = 1$, $z = -1$, $x = e_1$ (`(1/2)e^{-1} ≠ (2π)^{1/2}(1/2)e^{-1}`).

4. **Section 3, Theorem 3.1 `(i)` (`main.tex:886`)**:
   Item `(i)` states almost-everywhere convergence of $(\mathcal{R}_{\alpha,n} f)(x)$ for all $p \in [1, \infty)$ without the upper integrability threshold $p < n / (2\mathrm{Re}(\alpha))$. When $p \ge n / (2\mathrm{Re}(\alpha))$, $|x - y|^{2\mathrm{Re}(\alpha) - n}$ fails to lie in $L^{p'}(\{|y| > 1\})$, so the convolution integral can diverge everywhere.
   - **Formalization**: `ae_integrable_rieszPotentialKernel_mul` assumes $1 \le p$ and $(p : \mathbb{R}) < n / (2\mathrm{Re}(\alpha))$ (`RieszPotential.lean`).
   - **Counterexample**: `not_integrable_rieszPotential_of_ge_threshold` shows that for $n = 3$, $\alpha = 1$, $p = 2$ (so $0 < \alpha < 3/2$ and $p \ge 3/2 = n/(2\alpha)$), $f(y) = \mathbf{1}_{\{\|y\| \ge 1\}} \|y\|^{-2} \in L^2(\mathbb{R}^3)$ has non-integrable Riesz integrand $y \mapsto r_{1,3}(x - y) f(y)$ at **every** $x \in \mathbb{R}^3$.

5. **Section 3, Theorem 3.1 `(ii)` (`main.tex:887`)**:
   Item `(ii)` prints $p(\alpha, n, q) := n q / [2 + 2 q \mathrm{Re}(\alpha)]$ with $2$ in place of the ambient dimension $n$ in the denominator (violating scaling invariance $1/q = 1/p - 2\mathrm{Re}(\alpha)/n$, i.e., $p = nq / (n + 2q\mathrm{Re}(\alpha))$), and states $q \in (1, \infty)$ without restricting to $q > n / (n - 2\mathrm{Re}(\alpha))$ (equivalently $1 < p$).
   - **Formalization**: `eLpNorm_rieszPotentialIntegral_le` and `rieszPotentialOp` (`RieszPotential.lean`).
   - **Counterexamples**: `not_bounded_rieszPotential_printed_exponent` refutes the printed exponent by dilation scaling when $n \neq 2$, and `not_bounded_rieszPotential_endpoint` refutes $L^1 \to L^q$ boundedness at $p = 1$, $q = n/(n - 2\mathrm{Re}(\alpha))$.

6. **Section 3, Proposition 3.2 (`main.tex:940–952`)**:
   States $C_0^\infty(\mathbb{R}^n) \subset \mathrm{dom}(H_0^{-\alpha})$ if and only if $\alpha \in (0, n/4)$ (and analogously for $\mathcal{S}(\mathbb{R}^n)$), omitting the standing restriction $\alpha > 0$ (or $\mathrm{Re}(\alpha) > 0$). For $\mathrm{Re}(\alpha) \le 0$ — e.g. $\alpha = 0$ ($\mathrm{dom}(H_0^0) = L^2$) or $\alpha = -1$ ($\mathrm{dom}(H_0) = W^{2,2}$) — $|\xi|^{-2\alpha}$ has polynomial growth, so $C_0^\infty(\mathbb{R}^n) \subset \mathcal{S}(\mathbb{R}^n) \subset \mathrm{dom}(H_0^{-\alpha})$.
   - **Formalization**: `testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff` and `schwartzSubmodule_le_freeLaplacianNegPow_domain_iff` establish equivalence with $\mathrm{Re}(\alpha) < n/4$ for all $\alpha \in \mathbb{C}$, while `testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff_of_pos` recovers $\mathrm{Re}(\alpha) \in (0, n/4)$ when $\mathrm{Re}(\alpha) > 0$ (`OperatorCores.lean`).
   - **Counterexamples**: `testFunctionSubmodule_le_freeLaplacianNegPow_domain_zero` ($\alpha = 0$) and `testFunctionSubmodule_le_freeLaplacianNegPow_domain_neg_one` ($\alpha = -1$).

7. **Section 3, Lemma 3.3 (`main.tex:970–989`)**:
   Claims that any subset $\mathcal{C} \subseteq \mathrm{dom}(M_\eta)$ that is dense in $L^2(\mathbb{R}^n)$ is an operator core for the maximal multiplication operator $M_\eta$. For unbounded $\eta$, $L^2$-density does not imply density in the graph norm of $M_\eta$: the adjoint identity $(M_\eta|_{\mathcal{C}})^* = M_{\overline{\eta}}$ fails when $\mathcal{C}$ is annihilated by a vector in $L^2 \setminus \mathrm{dom}(M_{\overline{\eta}})$.
   - **Formalization**: `l2MultOp_hasCore_iff_graph_subset` (graph-norm density) and `l2MultOp_hasCore_of_annular_approx` (sufficient annular-cutoff criterion used in Corollaries 3.4–3.5) (`OperatorCores.lean`).
   - **Counterexample**: `exists_dense_l2MultOpDomain_not_hasCore` constructs on $\mathbb{R}^1$ with $\eta(\xi) = 1 + |\xi|^2$ and $v(\xi) = (1 + |\xi|^2)^{-1} \in L^2(\mathbb{R}^1) \setminus \mathrm{dom}(M_\eta)$ the codimension-$1$ subspace $\mathcal{C} = \{g \in \mathrm{dom}(M_\eta) \mid \langle v, M_\eta g\rangle_{L^2} = 0\}$, which is dense in $L^2(\mathbb{R}^1)$ but not a core for $M_\eta$.

8. **Section 3, Moment-Derivative Identity (eq. `(3.19)`, `main.tex:1035`) and Theorem 3.6, eq. `(3.26)` (`main.tex:1087`)**:
   - **Equation `(3.19)` (`main.tex:1035`)**: Under the unitary Bochner–Fourier transform `(A.1)`, differentiating under the integral sign gives $(\partial^m f^\wedge)(0) = (2\pi)^{-n/2} (-i)^{|m|} \int_{\mathbb{R}^n} x^m f(x)\,dx$, so $\int_{\mathbb{R}^n} x^m f(x)\,dx = (2\pi)^{n/2} i^{|m|} (\partial^m f^\wedge)(0)$; eq. `(3.19)` prints $i^{-|m|} (\partial^m f^\wedge)(0)$ (omitting $(2\pi)^{n/2}$ and inverting the sign of the exponent of $i$). Repaired by `integral_monomial_mul_schwartz_eq_iteratedFDeriv_zero` and refuted at $n = 1, m = (1)$ by `integral_monomial_mul_schwartz_ne_printed_1035` (`LizorkinSpace.lean`).
   - **Equation `(3.26)` (`main.tex:1087`)**: Prints $\|g_{\alpha,n}^{\vee}(-\lambda, \cdot)\|_{L^1} = (2\pi)^{-n/2} g_{\alpha,n}(-\lambda, 0) = (2\pi)^{-n/2} (-\lambda)^{-\alpha}$, which includes a spurious $(2\pi)^{-n/2}$ factor (arising from Lemma 2.1's missing prefactor) and writes $(-\lambda)^{-\alpha}$ in place of $(- (-\lambda))^{-\alpha} = \lambda^{-\alpha}$. Repaired by `integral_norm_besselPotentialKernel_neg_ofReal` (`= λ^{-α}`) and refuted by `integral_norm_besselPotentialKernel_ne_printed_325_smul` ($n = 1, \alpha = 1, \lambda = 1$: $1 \neq (2\pi)^{-1/2}$), `integral_norm_besselPotentialKernel_ne_printed_325_pow` ($n = 1, \alpha = 1/2, \lambda = 1$: $1 \neq -(2\pi)^{-1/2} i$), and `integral_norm_besselPotentialKernel_ne_neg_pow` ($n = 1, \alpha = 1/2, \lambda = 1$: $1 \neq (-1)^{-1/2} = -i$) (`BesselPotentialOp.lean`).

9. **Section 4, Remark 4.5, eq. `(4.17)` (`main.tex:1258–1260`) and Appendix A, Remark A.3, eq. `(A.27)` (`main.tex:1433`)**:
   - **Equation `(4.17)` (`main.tex:1258–1260`)**: Prints $\int_{\mathbb{R}^n} d^n y\, g_{\alpha,n}^{\vee}(z; y) g_{\alpha,n}^{\vee}(z; x - y) = g_{\alpha,n}^{\vee}(z; x)$ with index $\alpha$ instead of $2\alpha$ on the right-hand side. Repaired by `besselPotentialKernel_self_convolution` (`= g_{2\alpha,n}^{\vee}(z; x)`) and refuted at $n = 1, \alpha = 1, z = -1, x = 2e_1$ (`(3/4)e^{-2} ≠ (1/2)e^{-2}`) by `besselPotentialKernel_self_convolution_ne_printed_417` (`BesselComposition.lean`).
   - **Remark A.3, eq. `(A.27)` (`main.tex:1433`)**: For $p \in (2, \infty)$ and $K_{f,g} = M_f \circ A_g$ on $L^2(\mathbb{R}^n)$, prints $\|K_{f,g}\|_{\mathcal{B}_p(L^2)} \le \|f\|_{L^p} \|g\|_{L^p}$ with $g \in L^p$ instead of the Hölder-conjugate exponent $q$ ($1/p + 1/q = 1$), $\|K_{f,g}\|_{\mathcal{B}_p(L^2)} \le \|f\|_{L^p} \|g\|_{L^q}$. Repaired by `gauge_schatten_schattenIntegralOp_le` and refuted at $n = 1, p = 4, f = g = \mathbf{1}_{[0, 100]}$ (`‖K_{f,g}‖_{\mathcal{B}_4} ≥ 50 > 10 = \|f\|_4 \|g\|_4`) by `schattenIntegralOp_counterexample_not_le_printed` (`SchattenIntegralOp.lean`).

## Source & Attribution

- **Title**: *A Bessel Analog of the Riesz Composition Formula*
- **Author(s)**: Christoph Fischbacher, Fritz Gesztesy, Roger Nichols
- **Copyright**: Copyright © 2023 Christoph Fischbacher, Fritz Gesztesy, Roger Nichols (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.05095v1 (`arXiv:2311.05095v1`, submitted 2023-11-08); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, equations, lemmas, propositions, theorems, corollaries, and remarks in `main.tex` (`arXiv:2311.05095v1`, Sections 1–4 and Appendix A, lines 362–1437) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

All declarations reside in `namespace Papers.«arxiv-2311.05095»` over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `MeasureTheory.Lp ℂ p volume`, `LinearPMap`, `SchwartzMap`, `TestFunction`, `TemperedDistribution`, `TauCeti.heatKernel`, and Schatten-von Neumann trace ideals). Adjusted formulations and compiling counterexamples are included for the source statement discrepancies documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2311.05095.lean`](Papers/arxiv_2311_05095/) — root umbrella exporting all 16 formalization modules.
- [`Papers/arxiv-2311.05095/Convolution.lean`](Papers/arxiv_2311_05095/Convolution.lean) — unitary Bochner–Plancherel ball-limit representation `(A.1)`, Lemma 2.3 `(2.33)`, bounded Fourier multipliers `(2.39)`, Theorem A.1 `(A.2)`, Young's convolution inequality `(A.3)`–`(A.6)`, Theorem A.2 `(A.8)`, and unbounded negative fractional powers $H_0^{-\alpha}$ `(3.8)`.
- [`Papers/arxiv-2311.05095/BesselKernel.lean`](Papers/arxiv_2311_05095/BesselKernel.lean) — Riesz and Bessel normalization and composition constants $\gamma_{\alpha,n}, k_{\alpha,\beta,n}, \eta_{\alpha,n}, \kappa_{\alpha,\beta,n}$, complex-order Macdonald function `macdonaldK`, Bessel potential kernel $g_{\alpha,n}^{\vee}(z; x)$ `(2.4)`–`(2.5)`, and Mellin/Bochner heat-kernel subordination `(2.29)`–`(2.31)`.
- [`Papers/arxiv-2311.05095/BesselKernelAsymptotics.lean`](Papers/arxiv_2311_05095/BesselKernelAsymptotics.lean) — large-$|x|$ `(2.16)`–`(2.17)` and small-$|x|$ `(2.18)`–`(2.20)` asymptotics of `macdonaldK` and $g_{\alpha,n}^{\vee}(z; x)$.
- [`Papers/arxiv-2311.05095/BesselKernelProps.lean`](Papers/arxiv_2311_05095/BesselKernelProps.lean) — $L^1$/$L^q$ membership `(2.21)`–`(2.22)` and Lemma 2.2 `(i)`–`(iii)` (strict monotonicity in $\lambda$, sharp Riesz domination `(2.25)`, and sectorial limit `(2.27)` to the Riesz kernel).
- [`Papers/arxiv-2311.05095/FreeLaplacian.lean`](Papers/arxiv_2311_05095/FreeLaplacian.lean) — self-adjoint free Laplacian $H_0 = -\Delta$ on $W^{2,2}(\mathbb{R}^n)$ `(2.1)` and its purely absolutely continuous spectrum $\sigma(H_0) = \sigma_{\mathrm{ac}}(H_0) = [0, \infty)$ `(2.2)`.
- [`Papers/arxiv-2311.05095/HelmholtzLaplacian.lean`](Papers/arxiv_2311_05095/HelmholtzLaplacian.lean) — negative fractional powers $(H_0 - zI)^{-\alpha}$, resolvent kernel formulas `(2.3)`–`(2.4)` and `(2.23)`–`(2.24)`, Lemma 2.1 `(2.6)`, and operator semigroup identity `(1.11)`/`(4.1)`.
- [`Papers/arxiv-2311.05095/HelmholtzSpectrum.lean`](Papers/arxiv_2311_05095/HelmholtzSpectrum.lean) — spectra of $H_0^{-\alpha}$ and $(H_0 + \lambda I)^{-\alpha}$ and norm-resolvent convergence as $\lambda \downarrow 0$ (Theorem 2.4, `(2.40)`–`(2.41)`).
- [`Papers/arxiv-2311.05095/RieszPotential.lean`](Papers/arxiv_2311_05095/RieszPotential.lean) — Riesz potential kernel $r_\alpha(x)$, Bochner subordination `(4.13)`, and Theorem 3.1 `(i)`–`(ii)` (`(3.1)`–`(3.3)`).
- [`Papers/arxiv-2311.05095/SchwartzRieszPotentials.lean`](Papers/arxiv_2311_05095/SchwartzRieszPotentials.lean) — Schwartz and $L^p$ ($1 \le p \le 2$) Bochner–Fourier transforms and Theorem 3.1 `(iii)` (`(3.4)`).
- [`Papers/arxiv-2311.05095/RieszPotentialL2.lean`](Papers/arxiv_2311_05095/RieszPotentialL2.lean) — critical exponent $p(\alpha, n, 2) = 2n/(n + 4\alpha)$, Theorem 3.1 `(iv)` (`(3.5)`–`(3.7)`), and domain/action identities `(3.9)`–`(3.10)`.
- [`Papers/arxiv-2311.05095/OperatorCores.lean`](Papers/arxiv_2311_05095/OperatorCores.lean) — Proposition 3.2, Lemma 3.3, and Corollaries 3.4–3.5 on test-function and Schwartz cores for $H_0^{-\alpha}$.
- [`Papers/arxiv-2311.05095/LizorkinSpace.lean`](Papers/arxiv_2311_05095/LizorkinSpace.lean) — tempered-distribution Fourier transform `(3.12)`, Lizorkin space $\mathcal{L}(\mathbb{R}^n)$ `(3.17)` and $\mathcal{L}^{\wedge}(\mathbb{R}^n)$ `(3.18)`, explicit flat witness $f_0^{\wedge}(\xi) = e^{-|\xi|^2 - |\xi|^{-2}}$ `(3.20)`, multiplier invariance, and Riesz semigroup composition `(3.22)`.
- [`Papers/arxiv-2311.05095/BesselPotentialOp.lean`](Papers/arxiv_2311_05095/BesselPotentialOp.lean) — Bessel potential operator $\mathcal{B}_{\alpha,n,z}$ on $L^p(\mathbb{R}^n)$ (`1 ≤ p ≤ ∞`) and exact norm formulas (Theorem 3.6, `(3.23)`–`(3.26)`).
- [`Papers/arxiv-2311.05095/BesselComposition.lean`](Papers/arxiv_2311_05095/BesselComposition.lean) — Bessel kernel composition formula (Theorem 4.1, `(4.1)`–`(4.3)`, `(1.6)`–`(1.7)`), `(4.8)`, and direct Bessel heat-kernel subordination `(4.16)` and self-convolution `(4.17)` (Remark 4.5).
- [`Papers/arxiv-2311.05095/RieszComposition.lean`](Papers/arxiv_2311_05095/RieszComposition.lean) — Riesz composition formula (Theorem 4.2, `(4.5)`–`(4.7)`, `(1.1)`–`(1.2)`), necessity of parameter bounds (Remark 4.3), and independent heat-kernel subordination proof (Remark 4.4).
- [`Papers/arxiv-2311.05095/SchattenIntegralOp.lean`](Papers/arxiv_2311_05095/SchattenIntegralOp.lean) — Schatten $p$-ideal membership and norm bound for $K_{f,g} = M_f \circ A_g$ on $L^2(\mathbb{R}^n)$ (Remark A.3, `(A.26)`–`(A.27)`).

## Main Results & Source Correspondence

| Source item (`main.tex`) | Primary Lean declaration(s) | Module |
|:--- |:--- |:--- |
| `(2.1)`–`(2.2)` ($H_0 = -\Delta$, spectrum) | `freeLaplacianOp`, `isSelfAdjoint_freeLaplacianOp`, `spectrum_freeLaplacianOp`, `pvmACSpectrum_freeLaplacianOp` | `FreeLaplacian.lean` |
| `(2.3)`–`(2.5)`, `(2.23)`–`(2.24)`, `(1.11)` | `besselPotentialKernel`, `helmholtzNegPow`, `helmholtzNegPow_ae_eq_convolution`, `helmholtzNegPow_comp` | `BesselKernel.lean`, `HelmholtzLaplacian.lean` |
| Lemma 2.1 (`(2.6)`) | `bochnerFourier_besselPotentialKernel_eq_smul`, `bochnerFourier_besselPotentialKernel_ne_printed_206` | `HelmholtzLaplacian.lean` |
| `(2.16)`–`(2.20)` (asymptotics) | `besselPotentialKernel_largeArg_tendsto`, `besselPotentialKernel_smallArg_re_lt`, `besselPotentialKernel_smallArg_eq`, `besselPotentialKernel_smallArg_re_gt` | `BesselKernelAsymptotics.lean` |
| `(2.21)`–`(2.22)`, Lemma 2.2 (`(2.25)`–`(2.31)`) | `integrable_besselPotentialKernel`, `memLp_besselPotentialKernel_of_conj`, `strictAntiOn_re_besselPotentialKernel_ofReal`, `norm_besselPotentialKernel_lt_sharp`, `tendsto_besselPotentialKernel_nhds_zero_sectorLeft_rieszPotentialKernel` | `BesselKernelProps.lean` |
| Lemma 2.3 (`(2.33)`) | `boundedMultOp`, `norm_boundedMultOp` | `Convolution.lean` |
| Theorem 2.4 (`(2.40)`–`(2.41)`) | `rieszSpectrum`, `spectrum_freeLaplacianNegPow`, `spectrum_helmholtzNegPow_neg_ofReal`, `tendsto_norm_resolvent_helmholtzNegPow_sub_freeLaplacianNegPow` | `HelmholtzSpectrum.lean` |
| Theorem 3.1 (`(3.1)`–`(3.7)`) | `rieszPotentialKernel`, `ae_integrable_rieszPotentialKernel_mul`, `rieszPotentialOp`, `rieszPotentialIntegral_eq_bochnerFourierInv_testFunction`, `bochnerPlancherelEquiv_symm_laplacianNegPowSymbol_mul` | `RieszPotential.lean`, `SchwartzRieszPotentials.lean`, `RieszPotentialL2.lean` |
| `(3.8)`–`(3.10)` ($H_0^{-\alpha}$ domain/action) | `freeLaplacianNegPow`, `mem_freeLaplacianNegPow_domain_of_memLp_rieszCriticalExp`, `freeLaplacianNegPow_eq_rieszPotentialOp` | `Convolution.lean`, `RieszPotentialL2.lean` |
| Proposition 3.2 | `testFunctionSubmodule_le_freeLaplacianNegPow_domain_iff`, `schwartzSubmodule_le_freeLaplacianNegPow_domain_iff` | `OperatorCores.lean` |
| `(3.12)` ($r_\alpha \in \mathcal{S}'(\mathbb{R}^n)$) | `rieszTemperedDist`, `bochnerFourierTD_rieszTemperedDist_apply`, `contDiffOn_rieszTemperedDist_fourier_compl_zero` | `LizorkinSpace.lean` |
| Lemma 3.3, Corollaries 3.4–3.5 | `l2MultOp_hasCore_iff_graph_subset`, `hasCore_l2MultOp_laplacianNegPowSymbol_testFunctionComplZero`, `hasCore_freeLaplacianNegPow_testFunctionSubmodule` | `OperatorCores.lean` |
| Lizorkin space & `(3.22)` | `lizorkinBochnerFourierCLE`, `lizorkinFlatWitness_mem_psiSubmodule`, `laplacianNegPowMulCLM`, `rieszPotentialIntegral_comp_of_mem_lizorkinSubmodule` | `LizorkinSpace.lean` |
| Theorem 3.6 (`(3.23)`–`(3.26)`) | `besselPotentialOp`, `norm_besselPotentialOp_le`, `besselPotentialOp_two_eq_helmholtzNegPow`, `integral_norm_besselPotentialKernel_neg_ofReal`, `norm_besselPotentialOp_neg_ofReal` | `BesselPotentialOp.lean` |
| Theorem 4.1 (`(4.1)`–`(4.3)`, `(1.6)`) | `convOpLp_besselPotentialKernel_comp`, `besselPotentialKernel_convolution`, `besselComposition_macdonaldK`, `besselComposition_macdonaldK_neg_ofReal` | `BesselComposition.lean` |
| Theorem 4.2 (`(4.5)`–`(4.7)`, `(1.1)`) | `rieszPotentialKernel_convolution`, `rieszComposition`, `rieszComposition_real` | `RieszComposition.lean` |
| Remarks 4.3, 4.4, 4.5 | `integrable_rieszComposition_iff`, `rieszComposition_via_heatKernel`, `besselPotentialKernel_convolution_via_heatKernel`, `besselPotentialKernel_self_convolution` | `BesselComposition.lean`, `RieszComposition.lean` |
| Appendix A: `(A.1)`, Theorems A.1–A.2, Remark A.3 | `tendsto_bochnerFourier_indicator_closedBall_lp`, `fourierMultiplierOp_ae_eq_integral_of_integrable`, `norm_convOpLp_eq_of_ae_nonneg`, `gauge_schatten_schattenIntegralOp_le` | `Convolution.lean`, `SchattenIntegralOp.lean` |
