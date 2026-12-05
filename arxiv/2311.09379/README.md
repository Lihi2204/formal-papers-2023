# A Characteristic Mapping Method for Vlasov--Poisson with Extreme Resolution Properties

Lean 4 formalization of the analytical formulations, numerical schemes, error estimates, and benchmark properties in Philipp Krah, Xi-Yuan Yin, Julius Bergmann, Jean-Christophe Nave, and Kai Schneider, *A Characteristic Mapping Method for Vlasov--Poisson with Extreme Resolution Properties* (`arXiv:2311.09379v2`, *Commun. Comput. Phys.*, 35 (2024), pp. 905–937).

## Formalization Notes

The following minor formula and convention discrepancies were identified when formalizing the compiled LaTeX source (`main.tex`, `arXiv:2311.09379v2`) of Philipp Krah, Xi-Yuan Yin, Julius Bergmann, Jean-Christophe Nave, and Kai Schneider, *A Characteristic Mapping Method for Vlasov--Poisson with Extreme Resolution Properties*. For each item, the Lean formalization includes a compiling counterexample on genuine analytical carriers satisfying the paper's standing hypotheses as well as the sharp amended theorem.

### 1. Potential Energy Sign and Coupling Normalization (Section 2, lines 147–162)

- **Compiled source**: Under the Poisson equation $\partial_{xx}\phi + 1 - l \int f\,\mathrm{d}v = 0$ (`\label{eq:Vlasov--Poisson}`, line 107) and $E(x, t) = -\partial_x\phi(x, t)$ (line 110), line 148 writes
  $$\mathcal{E}_{\mathrm{pot}}(t) = \frac{1}{2}\int_{\Omega_x} |E(x,t)|^2\,\mathrm{d}x = \frac{1}{2}\iint_{\Omega_x} \rho(t,x)\phi(t,x)\,\mathrm{d}x,$$
  and line 161 states $\frac{\mathrm{d}\mathcal{E}}{\mathrm{d}t}(t) = 0$ for $\mathcal{E} = \mathcal{E}_{\mathrm{pot}} + \mathcal{E}_{\mathrm{kin}}$.
- **Note**: Integrating $\frac{1}{2}\int_0^{L_x} |-\partial_x\phi|^2\,\mathrm{d}x$ by parts on periodic $[0, L_x]$ and substituting $\partial_{xx}\phi = l\rho - 1$ gives
  $$\mathcal{E}_{\mathrm{pot}}(t) = \frac{1}{2}\int_0^{L_x} (1 - l\rho(x,t))\phi(x,t)\,\mathrm{d}x = -\frac{l}{2}\int_0^{L_x} \rho(x,t)\phi(x,t)\,\mathrm{d}x$$
  (when $\int_0^{L_x}\phi\,\mathrm{d}x = 0$), which carries the opposite sign to $+\frac{1}{2}\int \rho\phi\,\mathrm{d}x$ at $l = 1$. Moreover, differentiating $\mathcal{E}_{\mathrm{pot}} + \mathcal{E}_{\mathrm{kin}}$ yields $\frac{\mathrm{d}\mathcal{E}}{\mathrm{d}t} = (1 - l)\int_0^{L_x} (\partial_x\phi)\,j\,\mathrm{d}x$, so $\mathcal{E}$ is conserved at $l = 1$, whereas for general $l \neq 0$ the $l$-rescaled total energy $\frac{1}{l}\mathcal{E}_{\mathrm{pot}} + \mathcal{E}_{\mathrm{kin}}$ is conserved.
- **Lean witness and repair** (`Papers/arxiv_2311_09379/VlasovPoisson.lean`):
  - Counterexample: `Papers.arxiv_2311_09379.potentialEnergy_ne_pos_rho_mul_phi_witness` exhibits a smooth periodic Vlasov–Poisson state at $l = 1$ with $\mathcal{E}_{\mathrm{pot}}(0) = \frac{\pi}{8} \neq -\frac{\pi}{8} = \frac{1}{2}\int_0^{2\pi} \rho(x,0)\phi(x,0)\,\mathrm{d}x$.
  - Amended theorems: `Papers.arxiv_2311_09379.potentialEnergy_eq_integral_one_sub_mul_phi`, `Papers.arxiv_2311_09379.potentialEnergy_eq_neg_half_integral_chargeDensity_mul_phi`, `Papers.arxiv_2311_09379.deriv_totalEnergy_eq_zero` ($l = 1$), and `Papers.arxiv_2311_09379.deriv_weightedTotalEnergy_eq_zero` (general $l \neq 0$).

### 2. Rescaling Shift Normalization for the Smooth Heaviside Profile (Section 3.2.1, line 297)

- **Compiled source**: Line 297 defines the rescaled and shifted smooth Heaviside function on $\Omega_v = [-L_v, L_v]$ by
  $$h(v) = \frac{\sigma - \int_{\Omega_v}\sigma(v)\,\mathrm{d}v}{\max(\sigma - \int_{\Omega_v}\sigma(v)\,\mathrm{d}v)},$$
  requiring $\int_{\Omega_v} h(v)\,\mathrm{d}v = 0$ (`\label{eq:h_circ_condition}`, line 292) and $h(v) = 1$ on $[-v^*, v^*]$.
- **Note**: Subtracting the unnormalized domain integral $\int_{-L_v}^{L_v}\sigma(w)\,\mathrm{d}w$ instead of the domain average $\bar{\sigma} = \frac{1}{2L_v}\int_{-L_v}^{L_v}\sigma(w)\,\mathrm{d}w$ leaves a nonzero mean whenever $2L_v \neq 1$.
- **Lean witness and repair** (`Papers/arxiv_2311_09379/Periodization.lean`):
  - Counterexample: `Papers.arxiv_2311_09379.integral_paperRescaledHeaviside_ne_zero_landau` proves $\int_{-4\pi}^{4\pi} h_{\mathrm{paper}}(v)\,\mathrm{d}v \neq 0$ for the Landau damping parameters $L_v = 4\pi$, $a = 0.1 L_v$.
  - Amended definition and theorems: `Papers.arxiv_2311_09379.rescaledHeaviside` subtracts the domain average $\bar{\sigma}$, simplifying to $1 - \frac{2L_v}{a}\eta((|v| - L_v)/a)$ (`rescaledHeaviside_eq`) with $\int_{-L_v}^{L_v} h(v)\,\mathrm{d}v = 0$ (`intervalIntegral_rescaledHeaviside`) and $h(v) = 1$ on $[-(L_v - a), L_v - a]$ (`rescaledHeaviside_eq_one_of_mem_Icc`).

### 3. One-Sided Support Indicator in the Advection Error Estimate (Section 3.2.1, lines 305–309)

- **Compiled source**: Writing $R_t = X_{[t,0]}^{-1}(R_0)$ for the exact support of $f = f_0 \circ X_{[t,0]}$ and $\Phi_{[t,0]}$ for the modified backward map, lines 305–309 state
  $$\|f_0(\Phi_{[t,0]}) - f_0(X_{[t,0]})\|_\infty \le C \|\nabla f_0|_{X_{[t,0]}} (\Phi_{[t,0]} - X_{[t,0]})\|_\infty \le C \|\nabla f_0\|_\infty \|(\Phi_{[t,0]} - X_{[t,0]})\mathbf{1}_{R_t}\|_\infty.$$
- **Note**: At a point $z \in \tilde{R}_t \setminus R_t$ where $\Phi_{[t,0]}(z) \in R_0$ (so $f_0(\Phi_{[t,0]}(z)) \neq 0$) while $X_{[t,0]}(z) \notin R_0$ (so $f_0(X_{[t,0]}(z)) = 0$ and $\mathbf{1}_{R_t}(z) = 0$), the left-hand side is nonzero while the right-hand side vanishes.
- **Lean witness and repair** (`Papers/arxiv_2311_09379/Periodization.lean`):
  - Counterexample: `Papers.arxiv_2311_09379.advection_error_gt_one_side_support_bound` constructs smooth compactly supported $f_0$ and maps $X, \Phi$ where $|f_0(\Phi z) - f_0(X z)| > L \|\Phi z - X z\|\,\mathbf{1}_{R_t}(z) = 0$.
  - Amended theorems: `Papers.arxiv_2311_09379.advection_error_le_union_support_of_lipschitz` restores the pointwise bound using the union indicator $\mathbf{1}_{R_t \cup \tilde{R}_t}$, and `Papers.arxiv_2311_09379.periodized_pullback_eq_exact_of_support_subset_strip` proves exact global equality $f_0 \circ X_t = f_0 \circ \Phi_t$ when trajectories remain inside $[-v^*, v^*]$.

### 4. Inclusive Cutoff Mode Aliasing at $N = 3 k_C$ (Section 4, line 445)

- **Compiled source**: Line 445 states that Fourier modes with $|\mathbf{k}| \le k_C$ are fully dealiased on a grid with $N = 3 k_C$ points in each direction.
- **Note**: Under the inclusive mode bound $|\mathbf{k}| \le k_C$ (rather than $|\mathbf{k}| < k_C$), the quadratic product of two modes at $+k_C$ produces frequency $2 k_C \equiv -k_C \pmod{3 k_C}$, which aliases onto the retained mode $-k_C$ when $N = 3 k_C$. Full dealiasing for $|\mathbf{k}| \le k_C$ holds under the strict inequality $3 k_C < N$ (such as $k_C = 85$, $N = 256$ used in Section 5.1.1, line 684).
- **Lean witness and repair** (`Papers/arxiv_2311_09379/PseudoSpectral.lean`):
  - Counterexample: `Papers.arxiv_2311_09379.pseudoSpectral_ne_fourierGalerkin_at_three_mul` proves discrepancy at $k_C = 1$, $N = 3$.
  - Amended theorem: `Papers.arxiv_2311_09379.pseudoSpectralProjSym_mul_eq_fourierProjSym` proves exact equality between the dealiased pseudo-spectral product and the Fourier–Galerkin projected product whenever $3 k_C < N$.

### 5. Sign Inversion in the Experimental Order of Convergence Formula (Section 5, line 489)

- **Compiled source**: Line 489 defines
  $$\mathrm{EOC}(N) = \frac{\log\frac{\|f - f_{2N}\|}{\|f - f_N\|}}{\log 2},$$
  while Tables 4, 5, 7, and 8 report positive orders $\mathrm{EOC}(N) \approx 3$ for third-order convergence.
- **Note**: Placing $\|f - f_{2N}\|$ in the numerator and $\|f - f_N\|$ in the denominator negates the convergence rate: for $\mathrm{err}(N) = C N^{-p}$ with $C > 0$, $\log(\mathrm{err}(2N)/\mathrm{err}(N)) / \log 2 = -p < 0$.
- **Lean witness and repair** (`Papers/arxiv_2311_09379/Benchmarks.lean`):
  - Counterexample: `Papers.arxiv_2311_09379.paperEOC_algebraic_eq_neg` and `Papers.arxiv_2311_09379.paperEOC_cubic_eq_neg_three` prove that `paperEOC` evaluates to $-p$ (and $-3 < 0$ at $p = 3$).
  - Amended definition and theorem: `Papers.arxiv_2311_09379.experimentalOrderOfConvergence` uses $\log(\mathrm{err}(N) / \mathrm{err}(2N)) / \log 2$ and evaluates to $+p$ (`experimentalOrderOfConvergence_algebraic`, `experimentalOrderOfConvergence_cubic`).

## Source & Attribution

- **Title**: *A Characteristic Mapping Method for Vlasov--Poisson with Extreme Resolution Properties*
- **Author(s)**: Philipp Krah, Xi-Yuan Yin, Julius Bergmann, Jean-Christophe Nave, Kai Schneider
- **Copyright**: Copyright © 2023 Philipp Krah, Xi-Yuan Yin, Julius Bergmann, Jean-Christophe Nave, Kai Schneider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.09379 (`arXiv:2311.09379v2`); DOI: https://doi.org/10.4208/cicp.OA-2024-0012; *Commun. Comput. Phys.*, 35 (2024), pp. 905–937
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, theorems, counterexamples, and amended statements are proved in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Included**: Every analytical and numerical-analysis definition, identity, conservation law, velocity-periodization construction, bicubic Hermite streamfunction velocity discretization, remapping invariant, third-order error propagation inequality, $2/3$-rule dealiasing equivalence, recurrence-time aliasing formula, experimental order of convergence, and initial-value moment identity across Sections 2–5 and Appendix A (`arXiv:2311.09379v2`).
- **Excluded (empirical simulation runs)**: Hardware timings, GPU memory telemetry, and empirical numerical solver outputs reported in the tables and figures of Section 5 and Appendix B (MATLAB CPU and NVIDIA A100 CUDA simulation runs) are experimental measurements rather than mathematical theorems and are not formalized.

## Module Overview

- [`Papers/arxiv_2311_09379.lean`](Papers/arxiv_2311_09379/) (`Papers.arxiv_2311_09379`): Top-level module re-exporting all six formalization modules.
- [`Papers/arxiv_2311_09379/VlasovPoisson.lean`](Papers/arxiv_2311_09379/VlasovPoisson.lean) (`Papers.arxiv_2311_09379.VlasovPoisson`): Section 2 — 1d+1d Vlasov–Poisson system, electron charge and current densities, mass, momentum, kinetic/potential/total energies, divergence-free phase-space velocity field, potential energy integration by parts, and conservation of mass, momentum, and rescaled/total energy.
- [`Papers/arxiv_2311_09379/CharacteristicMap.lean`](Papers/arxiv_2311_09379/CharacteristicMap.lean) (`Papers.arxiv_2311_09379.CharacteristicMap`): Sections 3.1–3.2 — scalar advection along characteristic curves, backward characteristic map pullback, physical bounds preservation, Liouville volume preservation ($\det \nabla \mathbf{X} = 1$), 2D stream function skew-gradient, multi-map composition, and Jacobian determinant remapping criterion.
- [`Papers/arxiv_2311_09379/Periodization.lean`](Papers/arxiv_2311_09379/Periodization.lean) (`Papers.arxiv_2311_09379.Periodization`): Section 3.2.1 and Appendix A — compactly supported bump mollifier, zero-circulation condition, rescaled and shifted smooth Heaviside profile, $2L_v$-periodic velocity extension, two-sided support advection error bound, strip containment exactness, real-analytic impossibility for flat-core zero-mean vorticity extensions, and boundary-layer width optimization.
- [`Papers/arxiv_2311_09379/NumericalCMM.lean`](Papers/arxiv_2311_09379/NumericalCMM.lean) (`Papers.arxiv_2311_09379.NumericalCMM`): Sections 3.3–3.4 — uniform phase-space grids, bicubic Hermite map interpolation and separable stream-function skew-gradient velocity reconstruction, three-stage Runge–Kutta characteristic integration, remapping step invariants, Poisson velocity-to-map Lipschitz coupling, and third-order $O(\Delta x^3 + \Delta t^3)$ convergence bounds.
- [`Papers/arxiv_2311_09379/PseudoSpectral.lean`](Papers/arxiv_2311_09379/PseudoSpectral.lean) (`Papers.arxiv_2311_09379.PseudoSpectral`): Section 4 — continuous and discrete Fourier transforms on $\mathbb{T}^2$, spectral cutoff projectors, Fourier–Poisson potential inversion, Orszag $2/3$-rule dealiasing equivalence for $3 k_C < N$, and $L^2$-norm and mass conservation of the Fourier–Galerkin discretization.
- [`Papers/arxiv_2311_09379/Benchmarks.lean`](Papers/arxiv_2311_09379/Benchmarks.lean) (`Papers.arxiv_2311_09379.Benchmarks`): Section 5 — experimental order of convergence, linear and nonlinear Landau damping initial conditions and moments, recurrence time $t_{\mathrm{rec}} = 2\pi / (k \Delta v)$ and discrete quadrature aliasing, and two-stream instability initial moments.
- `## Formalization Notes`: Formalization notes documenting five minor formula and sign discrepancies in `arXiv:2311.09379v2` together with compiling Lean counterexamples and amended statements.
