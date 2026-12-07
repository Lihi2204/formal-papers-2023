# Formalization of `arXiv:2304.02282v1` — *About optimal loss function for training physics-informed neural networks under respecting causality*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and convention clarifications identified during
formalization of the compiled source `Eskin_PINN_2023.tex` (*About optimal loss function for
training physics-informed neural networks under respecting causality*, Vasiliy A. Es'kin,
Danil V. Davydov, Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov, and
Mikhail E. Smorkalov, `arXiv:2304.02282v1`). Each item below is accompanied by a compiling Lean 4
counterexample or witness on genuine carriers satisfying all standing hypotheses of the paper and
a formally proved amended statement in `namespace Papers.arxiv_2304_02282`.

---

### 1. Missing $1/\pi$ Normalization Factor in the Cauchy–Lorentz Delta Representation (Section 2.3, Eq. (22))

- **Source location**: `Eskin_PINN_2023.tex`, Section 2.3, Eq. (22) (line 278).
- **Printed statement**:
  $$\delta(x) = \lim_{\sigma \to 0} \frac{\sigma}{x^2 + \sigma^2}.$$
- **Note**: For every $\sigma > 0$, the integral of the unnormalized kernel
  $K_{\mathrm{unnorm},\sigma}(x) = \sigma / (x^2 + \sigma^2)$ over $\mathbb{R}$ equals $\pi$ rather
  than $1$. Consequently, for every bounded continuous test function $f : \mathbb{R} \to \mathbb{R}$
  and every $a \in \mathbb{R}$,
  $$\lim_{\sigma \to 0^+} \int_{-\infty}^{\infty} f(x)\,\frac{\sigma}{(x - a)^2 + \sigma^2}\,dx = \pi f(a) \neq f(a)$$
  whenever $f(a) \neq 0$, violating the stated normalization $\int_{-\infty}^{\infty} f(x)\delta(x - a)\,dx = f(a)$
  (line 287).
- **Lean counterexample & witness** (`Papers/arxiv_2304_02282/Mollifiers.lean`):
  - `Papers.arxiv_2304_02282.integral_cauchyKernelUnnorm`: proves
    $\int_{-\infty}^{\infty} \sigma / (x^2 + \sigma^2)\,dx = \pi$ for all $\sigma > 0$.
  - `Papers.arxiv_2304_02282.tendsto_integral_cauchyKernelUnnorm_mul`: proves convergence to
    $\pi f(a)$ for every bounded continuous $f$ and every $a \in \mathbb{R}$ (in particular
    $\pi \neq 1$ for $f \equiv 1$).
- **Amended statement** (`Papers/arxiv_2304_02282/Mollifiers.lean`):
  - With the normalized Cauchy–Lorentz kernel
    `Papers.arxiv_2304_02282.cauchyKernel σ x = (1 / π) * (σ / (x^2 + σ^2))`,
    `Papers.arxiv_2304_02282.integral_cauchyKernel` proves total mass $1$ for all $\sigma > 0$,
    and `Papers.arxiv_2304_02282.tendsto_integral_cauchyKernel_mul` proves
    $\lim_{\sigma \to 0^+} \int_{-\infty}^{\infty} f(x)\,K_\sigma(x - a)\,dx = f(a)$ for all
    bounded continuous $f$ and $a \in \mathbb{R}$.

---

### 2. Reversed Heaviside Signs in the Space–Time Boundary Forcing Terms (Section 2.4, Eqs. (28)–(29))

- **Source location**: `Eskin_PINN_2023.tex`, Section 2.4, Eqs. (28)–(29) (lines 326–327 and 335–336).
- **Printed statement**: With the extended solution (Eq. (27)) equal to $\vec{f}_1(t)$ on $x < X_1$
  (via $\chi(X_1 - x)$) and $\vec{f}_2(t)$ on $x > X_2$ (via $\chi(x - X_2)$), Eq. (28) adds the
  differential-operator forcing term
  $$\bigl\{\mathcal{N}[\vec{f}_1(t)]\,\chi(x - X_1) + \mathcal{N}[\vec{f}_2(t)]\,\chi(X_2 - x)\bigr\}\chi(t),$$
  and Eq. (29) asserts that the resulting residual $\mathcal{R}^*[\vec{U}_{\bm{\theta}}, \vec{g}]\,(t, x)$
  vanishes for $t < 0$ or $x \notin [X_1, X_2]$.
- **Note**: The Heaviside arguments in the $\mathcal{N}[\vec{f}_1]$ and $\mathcal{N}[\vec{f}_2]$
  terms are reversed relative to the exterior supports $\{x < X_1\}$ and $\{x > X_2\}$ (which match
  the time-derivative forcing terms $\partial_t \vec{f}_1\,\chi(X_1 - x) + \partial_t \vec{f}_2\,\chi(x - X_2)$
  on lines 324–325). As written, for $t > 0$ and $x < X_1$, $\chi(x - X_1) = 0$ and $\chi(X_2 - x) = 1$,
  so the residual equals $\mathcal{N}[\vec{f}_1(t)] - \mathcal{N}[\vec{f}_2(t)]$ instead of $0$;
  similarly, inside $(X_1, X_2)$ it subtracts the spurious term $\mathcal{N}[\vec{f}_1(t)] + \mathcal{N}[\vec{f}_2(t)]$.
- **Lean counterexample** (`Papers/arxiv_2304_02282/Foundations.lean`):
  - `Papers.arxiv_2304_02282.eq28_printed_forcing_counterexample`: for the local operator
    $\mathcal{N}[u] = u$, $X_1 = 0 < X_2 = 1$, constant boundary data $f_1(t) = 2$, $f_2(t) = 0$,
    $u(t, x) = g(x) = 2(1 - x)$, at $t = 1 > 0$ and $x = -1 \notin [0, 1]$, the printed Eq. (28)
    residual evaluates to $2 \neq 0$.
- **Amended statement** (`Papers/arxiv_2304_02282/Foundations.lean`):
  - Replacing the forcing term with `Papers.arxiv_2304_02282.repairedSpaceTimeForcing`
    $\mathcal{N}[\vec{f}_1(t)]\,\chi(X_1 - x) + \mathcal{N}[\vec{f}_2(t)]\,\chi(x - X_2)$,
    `Papers.arxiv_2304_02282.repairedSpaceTimeResidual_of_neg`,
    `Papers.arxiv_2304_02282.repairedSpaceTimeResidual_of_pos_lt_left`,
    `Papers.arxiv_2304_02282.repairedSpaceTimeResidual_of_pos_gt_right`, and
    `Papers.arxiv_2304_02282.repairedSpaceTimeResidual_of_pos_mem_Ioo` prove exact vanishing on
    $t < 0$, $x < X_1$, and $x > X_2$, and reduction to $\mathcal{R}[u]\,(t, x)$ on $t > 0$,
    $x \in (X_1, X_2)$.

---

### 3. Dropped $\delta'$ and $\delta''$ Boundary Terms in the KdV Third-Derivative Reduction (Section 4.2.1, Eqs. (68)–(70))

- **Source location**: `Eskin_PINN_2023.tex`, Section 4.2.1, Eqs. (68)–(70) (lines 647–664).
- **Printed statement**: Starting from the Leibniz expansion Eq. (68) of $\partial_x^3 U^*$ for the
  spatially extended profile $U^*(x) = v(x)[\chi(x - X_1) - \chi(x - X_2)] + f_1\chi(X_1 - x) + f_2\chi(x - X_2)$,
  the paper invokes Eq. (69) ($\int_{-\infty}^{\infty} f(x)\,\delta^{(n)}(x)\,dx = -\int_{-\infty}^{\infty} f'(x)\,\delta^{(n-1)}(x)\,dx$)
  to reduce the $\mu^2 \partial_x^3 U^*$ contribution in Eq. (70) to
  $$\mu^2 v'''(x)[\chi(x - X_1) - \chi(x - X_2)] + \mu^2 v''(x)[\delta(x - X_1) - \delta(x - X_2)].$$
- **Note**: Eq. (68)'s smooth-multiplier Leibniz form is exact in $\mathcal{D}'(\mathbb{R})$
  (`Papers.arxiv_2304_02282.lineDerivOp_three_distUStar_eq_eq68_leibniz`). However, Eq. (69) holds
  for pairing $\delta^{(n)}$ against a test function $f$, not as an identity of distributions
  $g\cdot\delta^{(n)} = -g'\cdot\delta^{(n-1)}$ (since $\langle g\cdot\delta^{(n)}, \varphi\rangle = -\langle \delta^{(n-1)}, g'\varphi + g\varphi'\rangle$
  retains the $\varphi'$ term). Applying Eq. (69) directly to the multipliers drops the singular
  $\delta'$ and $\delta''$ terms:
  $$\partial_x^3 U^* - \text{Eq.\,(70)} = v'(X_1)\,\delta'_{X_1} - v'(X_2)\,\delta'_{X_2} + \bigl(v(X_1) - f_1\bigr)\,\delta''_{X_1} + \bigl(f_2 - v(X_2)\bigr)\,\delta''_{X_2}.$$
  Because $\{\delta_a^{(k)}\}_{k \in \mathbb{N}}$ are linearly independent in $\mathcal{D}'(\mathbb{R})$,
  Eq. (68) and Eq. (70) agree as distributions if and only if
  $v(X_1) = f_1$, $v(X_2) = f_2$, $v'(X_1) = 0$, and $v'(X_2) = 0$.
- **Lean counterexamples** (`Papers/arxiv_2304_02282/KdVDistributional.lean`):
  - `Papers.arxiv_2304_02282.eq68_ne_eq70_kdvIC_counterexample`: on the paper's KdV initial profile
    $v(x) = \cos(\pi x)$ (Eq. (65)) with $X_1 = -1$, $X_2 = 1$, $f_1 = f_2 = 0$,
    $\partial_x^3 U^* \neq \text{Eq.\,(70)}$ in $\mathcal{D}'(\mathbb{R})$.
  - `Papers.arxiv_2304_02282.eq68_ne_eq70_allenCahnIC_counterexample`: on the paper's Allen–Cahn
    initial profile $v(x) = x^2\cos(\pi x)$ (Eq. (62)) with matched Dirichlet values
    $f_1 = f_2 = -1$ on $[-1, 1]$ (where $v'(-1) = 2 \neq 0$),
    $\partial_x^3 U^* \neq \text{Eq.\,(70)}$ in $\mathcal{D}'(\mathbb{R})$.
- **Amended statement** (`Papers/arxiv_2304_02282/KdVDistributional.lean`):
  - `Papers.arxiv_2304_02282.lineDerivOp_three_distUStar` proves the exact distributional identity
    $$\partial_x^3 U^* = v'''\mathbf{1}_{(X_1, X_2)} + v''(X_1)\delta_{X_1} - v''(X_2)\delta_{X_2} + v'(X_1)\delta'_{X_1} - v'(X_2)\delta'_{X_2} + (v(X_1) - f_1)\delta''_{X_1} + (f_2 - v(X_2))\delta''_{X_2},$$
    and `Papers.arxiv_2304_02282.lineDerivOp_three_distUStar_eq_eq70_iff` characterizes exact
    equality with Eq. (70).

---

### 4. Unshifted Spatial Cauchy Denominator at $x \to X_1$ (Section 4.2.1, Eq. (73))

- **Source location**: `Eskin_PINN_2023.tex`, Section 4.2.1, Eq. (73) (lines 685–686).
- **Printed statement**: To approximate $\delta(x - X_1)$ in the boundary-mismatch terms of the
  periodic KdV residual loss, Eq. (73) writes
  $$\lim_{\substack{\sigma \to 0 \\ x \to X_1}} \frac{\sigma}{x^2 + \sigma^2}.$$
- **Note**: The denominator uses $x^2 + \sigma^2$ rather than $(x - X_1)^2 + \sigma^2$.
  For every $X_1 \neq 0$ — in particular at the paper's KdV left boundary $X_1 = -1$ (Eq. (64)) —
  the denominator approaches $X_1^2 > 0$, so the printed limit equals $0$ rather than diverging as
  $\sigma^{-1}$.
- **Lean counterexample** (`Papers/arxiv_2304_02282/KdVDistributional.lean`):
  - `Papers.arxiv_2304_02282.tendsto_unshifted_cauchy_of_ne_zero` and
    `Papers.arxiv_2304_02282.eq73_unshifted_cauchy_limit_counterexample`: prove that
    $\lim_{(x, \sigma) \to (-1, 0)} \sigma / (x^2 + \sigma^2) = 0$.
- **Amended statement** (`Papers/arxiv_2304_02282/KdVDistributional.lean`):
  - With the shifted denominator $(x - X_1)^2 + \sigma^2$,
    `Papers.arxiv_2304_02282.shifted_cauchy_self` proves
    $\sigma / ((X_1 - X_1)^2 + \sigma^2) = \sigma^{-1}$ for $\sigma \neq 0$, and
    `Papers.arxiv_2304_02282.tendsto_shifted_cauchy_self_atTop` proves divergence to $+\infty$ as
    $\sigma \to 0^+$.

---

### 5. Minimal-Period Hypothesis for the Fourier Feature Embedding (Section 3.6, Eq. (60))

- **Source location**: `Eskin_PINN_2023.tex`, Section 3.6, Eq. (60).
- **Note**: When $m = 0$, the Fourier feature embedding `Papers.arxiv_2304_02282.fourierFeatureEmbedding L 0`
  reduces to the constant vector $[1]$, so every positive real number (such as $1$ and $1/2$) is a
  period (`Papers.arxiv_2304_02282.exists_subperiod_fourierFeatureEmbedding_zero`). Accordingly,
  the minimal-period characterizations `Papers.arxiv_2304_02282.fourierFeatureEmbedding_eq_iff`
  and `Papers.arxiv_2304_02282.minimal_period_fourierFeatureEmbedding` explicitly assume $m \ge 1$
  and $L > 0$.

---

### 6. Conservative Burgers Flux vs. Non-Conservative Product in the KdV Spatial Extension (Section 4.2.1, Eqs. (68) and (72))

- **Source location**: `Eskin_PINN_2023.tex`, Section 4.2.1, Eq. (68) (lines 645–646) and Eq. (72)
  (line 677).
- **Printed statement**: Expanding $\eta U^* \partial_x U^*$ in Eq. (67) for the discontinuous
  spatial extension $U^*(x) = v(x)[\chi(x - X_1) - \chi(x - X_2)] + f_1\chi(X_1 - x) + f_2\chi(x - X_2)$,
  Eq. (68) prints the boundary-jump contribution
  $$\eta f_1(t)\bigl[u_{\bm{\theta}}(t, x) - f_1(t)\bigr]\delta(x - X_1) + \eta f_2(t)\bigl[u_{\bm{\theta}}(t, x) - f_2(t)\bigr]\delta(x - X_2)$$
  (and for periodic boundary data $f_1 = f_2 = u_{\bm{\theta}}(t, X_2)$, Eq. (72) prints
  $2\eta u_{\bm{\theta}}(t, X_2)\bigl[u_{\bm{\theta}}(t, x) - u_{\bm{\theta}}(t, X_2)\bigr]\delta(x - X_1)$).
- **Note**: Whenever $v(X_1) \neq f_1$ or $v(X_2) \neq f_2$, $U^*$ has jump discontinuities at
  $X_1, X_2$ while $\partial_x U^*$ carries Dirac masses $(v(X_1) - f_1)\delta_{X_1} + (f_2 - v(X_2))\delta_{X_2}$
  at the same points, so the non-conservative product $U^* \partial_x U^*$ is undefined in
  $\mathcal{D}'(\mathbb{R})$. Instead, rewriting the Burgers advection term in conservative flux form
  $\frac{1}{2}\partial_x\bigl((U^*)^2\bigr)$ is everywhere well-defined in $\mathcal{D}'(\mathbb{R})$
  because $(U^*)^2 \in L^1_{\mathrm{loc}}(\mathbb{R})$, and yields the Rankine–Hugoniot jump weights
  $$\frac{1}{2}\partial_x\bigl((U^*)^2\bigr) = v v'\,\mathbf{1}_{(X_1, X_2)} + \frac{v(X_1)^2 - f_1^2}{2}\,\delta_{X_1} + \frac{f_2^2 - v(X_2)^2}{2}\,\delta_{X_2},$$
  matching the symmetric Heaviside midpoint $\frac{1}{2}(v(X_i) + f_i)$ rather than the exterior
  multiplier $f_1$ at $X_1$ or the reversed-sign $+f_2(v - f_2)$ term at $X_2$.
- **Lean theorems & counterexample** (`Papers/arxiv_2304_02282/KdVDistributional.lean`):
  - `Papers.arxiv_2304_02282.lineDerivOp_half_sq_distUStar`: proves the exact distributional
    identity for $\frac{1}{2}\partial_x\bigl((U^*)^2\bigr)$ in $\mathcal{D}'(\mathbb{R})$.
  - `Papers.arxiv_2304_02282.lineDerivOp_half_sq_distUStar_sub_eq68`: proves the exact jump
    discrepancy $\frac{(v(X_1) - f_1)^2}{2}\delta_{X_1} - \frac{(v(X_2) - f_2)(v(X_2) + 3f_2)}{2}\delta_{X_2}$
    relative to Eq. (68)'s printed boundary terms.
  - `Papers.arxiv_2304_02282.eq68_burgers_jump_ne_half_sq_kdvIC`: witnesses strict inequality on
    the paper's KdV initial profile $v(x) = \cos(\pi x)$ (`X₁ = -1`, `X₂ = 1`, `f₁ = f₂ = 0`).

## Source & Attribution

- **Title**: *About optimal loss function for training physics-informed neural networks under respecting causality*
- **Authors**: Vasiliy A. Es'kin, Danil V. Davydov, Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov, and Mikhail E. Smorkalov
- **Copyright**: Copyright © 2023 Vasiliy A. Es'kin, Danil V. Davydov, Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov, and Mikhail E. Smorkalov (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2304.02282v1](https://arxiv.org/abs/2304.02282v1) (`arXiv:2304.02282v1`; published in *Dokl. Math.*, 2024, DOI: `10.1134/S106456242460194X`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal text: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2304_02282/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization (`Papers.arxiv_2304_02282`, all declarations in `namespace Papers.arxiv_2304_02282`) is verified in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no imported megatheorems or open-conjecture assumptions.

**Formalized scope**: All mathematical definitions, generalized-function identities, distributional PDE reformulations, causal and spatio-temporal weighted loss functionals, adaptive training-algorithm rules, Fourier-feature and neural-network architectures (homogeneous MLPs and the 7-layer heterogeneous KdV PAF-MLP), learning-rate schedules, and exact analytical PDE/ODE benchmark results from Sections 2–4 and Appendix B of `Eskin_PINN_2023.tex`.

**Out-of-scope empirical content**: Empirical PyTorch/GPU optimization trajectories and experimentally reported relative $L^2$ error measurements in Tables 1–3 and Figures 2–7 are numerical experiments rather than mathematical theorems and are not formalized.

## Module Architecture

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [`Papers/arxiv_2304_02282/Mollifiers.lean`](Papers/arxiv_2304_02282/Mollifiers.lean) | Sec. 2.2–2.3, 3.3, 4.2.1 (Eqs. (14), (20), (22), (43), (47), (69)) | Symmetric Heaviside step function & classical distributional derivative $\partial_t \chi = \delta_0$; higher-order point-mass derivatives; logistic, Cauchy–Lorentz (with $1/\pi$ normalization and Note 1), and Gaussian mollifier convergence. |
| [`Papers/arxiv_2304_02282/Foundations.lean`](Papers/arxiv_2304_02282/Foundations.lean) | Sec. 2.1–2.4, 4 (Eqs. (1)–(30), (52), (61), (63)) | Composite PINN loss; rigorous distributional time-domain IVP reformulation including nonlinear spatial operators (`timeExtended_distributional_sol_iff`); discrete MSE/MAE single-term losses; space–time extension and Note 2; relative $L^2$ error (`eq61_relL2Error_eq_relativeL2Error`) and log-loss optimality equivalence. |
| [`Papers/arxiv_2304_02282/CausalLoss.lean`](Papers/arxiv_2304_02282/CausalLoss.lean) | Sec. 3.1–3.3 (Eqs. (31)–(51)) | Discrete temporal slice losses; Wang et al. cumulative weights and $N_t \to \infty$ continuous collapse via Dominated Convergence (`tendsto_vanillaContinuousLoss_zero`); modified mean-cumulative, Heaviside-logistic (including $\varepsilon \to \infty$ convergence), and Dirac-Gaussian causal weights with uniform bounds, AM–GM comparison, and strict continuous positivity. |
| [`Papers/arxiv_2304_02282/SpatioTemporal.lean`](Papers/arxiv_2304_02282/SpatioTemporal.lean) | Sec. 3.4–3.5 (Eqs. (53)–(59), Algorithms 1–2) | Spatio-temporal forward/backward causal weights with exact reversal symmetry and zero-loss equivalence; Algorithms 1–2 adaptive $\varepsilon$-threshold characterization, fixed-point invariance, and strict gradient-descent separation witnesses. |
| [`Papers/arxiv_2304_02282/KdVDistributional.lean`](Papers/arxiv_2304_02282/KdVDistributional.lean) | Sec. 4.1–4.2 (Eqs. (62), (64)–(74)) | 1D Allen–Cahn benchmark equilibria and initial-data boundary analysis; 1D Korteweg–de Vries residual, bridge to `TauCeti.IsKdVSolution` / `TauCeti.kdvSoliton`, and exact necessary-and-sufficient dispersion/amplitude characterization for $\mathrm{sech}^2$ solitons (`kdvResidual_solitonProfile_eq_zero_iff`); exact 1st/2nd/3rd distributional derivatives and conservative Burgers flux for the spatial extension $U^*$; Eq. (68) Leibniz equivalence and Formalization Notes 3–4 and 6. |
| [`Papers/arxiv_2304_02282/PetrovKudrin.lean`](Papers/arxiv_2304_02282/PetrovKudrin.lean) | Sec. 4.3 (Eqs. (75)–(77)) | Petrov–Kudrin electromagnetic PDE system; existence, uniqueness, symmetry, monotonicity, and axis Taylor expansion ($E_\rho(0, 0) = 0$, $E_{\rho\rho}(0, 0) = -3e^\alpha$) of the implicit initial profile $E(0, \rho)$; exact axis solution $E(\tau, 0) = (1 - \tau^2)/(1 + \tau^2)^2$, full verification that the implicit complex solution Eq. (77) solves the nonlinear PDE Eq. (75) (`satisfiesPetrovKudrin_of_implicit`), and 2D Implicit Function Theorem local smooth solution existence. |
| [`Papers/arxiv_2304_02282/PetrovKudrinAxis.lean`](Papers/arxiv_2304_02282/PetrovKudrinAxis.lean) | Sec. 4.3.1 (Eqs. (78)–(81)) | Near-axis reduction of the Petrov–Kudrin system to the nonlinear ODE Eq. (78), existence and uniqueness of the axis amplitude $E_{\mathrm{approx}}(\tau)$, exact halving-time derivation Eqs. (79)–(81), and Dirac-delta scale parameter. |
| [`Papers/arxiv_2304_02282/Architectures.lean`](Papers/arxiv_2304_02282/Architectures.lean) | Sec. 3.6 (Eq. (60)), Sec. 4.2.2 (items 1–7), App. B (Tables 5–6) | $(2m+1)$-dimensional Fourier feature embedding, $C^\infty$ smoothness, exact $L$-periodicity of arbitrary network compositions and all iterated spatial derivatives, and minimal-period characterization; homogeneous PINN MLP architectures over `NeuralNetwork.ANN` with exact parameter counts (`55169`, `33537`, `21122`); heterogeneous-activation layers/chains, $\mathrm{sech}^2$ analysis, the 7-layer KdV PAF-MLP (`65513` parameters) with exact representability of single solitons and sums of up to 10 solitons; `ExponentialLR` and `StepLR` schedulers. |

## Source Correspondence

| Paper Item (`Eskin_PINN_2023.tex`) | Module | Key Declarations (in `Papers.arxiv_2304_02282`) |
|:--- |:--- |:--- |
| Sec. 2.1, Eqs. (1)–(9) | `Foundations.lean` | `timeDeriv`, `pdeResidual`, `compositePINNLoss`, `compositePINNLoss_eq_zero_iff`, `isMinOn_compositePINNLoss_of_exact` |
| Sec. 2.2, Eqs. (13)–(20) | `Mollifiers.lean`, `Foundations.lean` | `heavisideStep`, `heavisideStep_neg_eq_one_sub`, `heavisideDist`, `lineDerivOp_heavisideDist`, `timeExtended`, `lineDerivOp_timeExtended_ofFun`, `timeReformulatedResidualDist`, `timeExtended_distributional_sol_iff` |
| Sec. 2.3, Eqs. (21)–(25) | `Mollifiers.lean`, `Foundations.lean` | `sq_add_le_sq_add_two_mul_abs_add_sq`, `cauchyKernelUnnorm`, `cauchyKernel`, `integral_cauchyKernelUnnorm`, `integral_cauchyKernel`, `tendsto_integral_cauchyKernel_mul`, `discreteReformulatedLoss`, `discreteReformulatedLoss_eq_zero_iff`, `discreteMAELoss` |
| Sec. 2.4, Eqs. (26)–(30) | `Foundations.lean` | `spatialExtended`, `spaceTimeExtended`, `repairedSpaceTimeResidual`, `eq28_printed_forcing_counterexample` |
| Sec. 3, Eqs. (31)–(36) | `CausalLoss.lean` | `weightedTemporalLoss`, `discreteSliceLoss`, `vanillaCausalWeight`, `vanillaCausalWeight_antitone`, `tendsto_vanillaContinuousWeight_zero`, `tendsto_vanillaContinuousLoss_zero` |
| Sec. 3.1, Eqs. (37)–(40) | `CausalLoss.lean` | `meanCausalScore`, `modifiedCausalWeight`, `vanillaCausalWeight_le_modifiedCausalWeight`, `exp_neg_le_modifiedCausalWeight`, `continuousModifiedCausalLoss`, `continuousModifiedCausalLoss_pos` |
| Sec. 3.3, Eqs. (41)–(45) | `Mollifiers.lean`, `CausalLoss.lean` | `logisticHeaviside`, `tendsto_logisticHeaviside_atTop`, `heavisideCausalWeight`, `heavisideCausalWeight_eq_one_sub_logistic`, `heavisideCausalWeight_le_half_modifiedCausalWeight`, `continuousHeavisideCausalLoss_pos` |
| Sec. 3.3.1, Eqs. (46)–(51) | `Mollifiers.lean`, `CausalLoss.lean` | `gaussianKernel`, `integral_gaussianKernel`, `tendsto_integral_gaussianKernel_mul`, `timeWeightedCausalScore`, `diracCausalWeight`, `diracCausalWeight_grid_scaling`, `continuousDiracCausalLoss_pos` |
| Sec. 3.4, Eqs. (53)–(57) | `SpatioTemporal.lean` | `spatialResidualLoss`, `forwardSpatialWeight`, `backwardSpatialWeight`, `backwardSpatialWeight_eq_forwardSpatialWeight_rev`, `spatioTemporalSliceLoss`, `spatioTemporalLoss`, `spatioTemporalLoss_eq_zero_iff` |
| Sec. 3.5, Algorithms 1–2, Eqs. (58)–(59) | `SpatioTemporal.lean` | `updateCausalParam`, `updateCausalParamST`, `algorithm1Step`, `algorithm2Step`, `forall_exp_neg_gt_iff_lt_neg_log_div`, `iterate_trigger_causalParam_eq` |
| Sec. 3.6, Eq. (60) | `Architectures.lean` | `fourierFeatureEmbedding`, `fourierFeatureEmbedding_periodic`, `periodic_iteratedDeriv_comp_fourierFeatureEmbedding`, `fourierFeatureEmbedding_eq_iff` |
| Sec. 4, Eqs. (61), (63) | `Foundations.lean` | `eq61RelL2Error`, `eq61_relL2Error_eq_relativeL2Error`, `isMinOn_log_comp_iff` |
| Sec. 4.1, Eq. (62) | `KdVDistributional.lean`, `Architectures.lean` | `allenCahnResidual`, `allenCahnIC`, `allenCahnResidual_const_eq_zero_iff`, `IsAllenCahnMLP`, `IsAllenCahnMLP.paramCount_eq_twenty` |
| Sec. 4.2, Eqs. (64)–(74) | `KdVDistributional.lean`, `Architectures.lean` | `kdvResidual`, `kdvIC`, `kdvSolitonProfile`, `kdvResidual_solitonProfile_eq_zero_iff`, `distUStar`, `lineDerivOp_three_distUStar`, `lineDerivOp_three_distUStar_eq_eq68_leibniz`, `lineDerivOp_half_sq_distUStar`, `lineDerivOp_half_sq_distUStar_sub_eq68`, `eq68_burgers_jump_ne_half_sq_kdvIC`, `lineDerivOp_three_distUStar_eq_eq70_iff`, `eq68_ne_eq70_kdvIC_counterexample`, `eq73_unshifted_cauchy_limit_counterexample`, `KdVPAFMLP`, `exists_kdvPAFMLP_realize_sum_solitons` |
| Sec. 4.3, Eqs. (75)–(81) | `PetrovKudrin.lean`, `PetrovKudrinAxis.lean`, `Architectures.lean` | `SatisfiesPetrovKudrin`, `existsUnique_petrovKudrinInitE`, `petrovKudrinInitE`, `SatisfiesPetrovKudrinImplicit`, `petrovKudrinAxisE`, `satisfiesPetrovKudrin_of_implicit`, `petrovKudrinApproxE`, `hasDerivAt_petrovKudrinApproxE_ode`, `petrovKudrinApproxE_decayTime`, `petrovKudrinDecayTime_unique`, `IsPetrovKudrinMLP` |
| App. B, Tables 5–6 | `Architectures.lean` | `exponentialLRDecay`, `exponentialLR`, `stepLR`, `exponentialLR_zero`, `exponentialLR_end`, `exponentialLR_antitone`, `stepLR_zero`, `stepLR_antitone`, `stepLR_add_period` |
