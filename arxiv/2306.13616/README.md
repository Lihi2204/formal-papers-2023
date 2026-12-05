# Chimera Dynamics of Generalized Kuramoto-Sakaguchi Oscillators in Two-population Networks

Lean 4 formalization of the analytical definitions, derivations, symmetry reductions, conserved
quantities, and stability thresholds in Seungjae Lee and Katharina Krischer, *Chimera Dynamics of
Generalized Kuramoto-Sakaguchi Oscillators in Two-population Networks* (`arXiv:2306.13616v1`,
*J. Phys. A: Math. Theor.* **56**, 405001, 2023).

## Formalization Notes

The notes below record typographical and branch-sign discrepancies identified in the compiled LaTeX
source `IOPLaTeXGuidelines.tex` (`arXiv:2306.13616v1`, Seungjae Lee
and Katharina Krischer, *Chimera Dynamics of Generalized Kuramoto-Sakaguchi Oscillators in
Two-population Networks*, `2023 J. Phys. A: Math. Theor. 56 405001`), together with their
corresponding counterexamples and repairs in `Papers/arxiv_2306_13616/Errata.lean` and
`Papers/arxiv_2306_13616/RealTwoPop.lean`.

### 1. Microscopic Second Invariant $C_2(t)$ (`subsec:microscopic_complex`, line 426)

- **Printed statement**: Equation (426) in Section 4.3 (`subsec:microscopic_complex`) writes
  $$C_2(t) := \bigl(|m^{(1)}_1(t)||m^{(2)}_2(t)| - |m^{(2)}_2(t)||m^{(1)}_1(t)|\bigr)^2.$$
- **Note**: By commutativity of real multiplication, the printed expression vanishes
  identically for every pair of vectors $\mathbf{m}^{(1)}, \mathbf{m}^{(2)} \in \mathbb{C}^2$
  (`literal_microscopic_C2_eq_zero`), whereas the intended determinant-type invariant matching
  Eq. (`eq:sym2`) (line 385) is $(|m^{(1)}_1(t)||m^{(2)}_2(t)| - |m^{(1)}_2(t)||m^{(2)}_1(t)|)^2$.
- **Counterexample and formalization**: `microscopic_C2_counterexample` exhibits open-unit-ball vectors
  $\mathbf{m}^{(1)} = (1/2, 0)^\top$ and $\mathbf{m}^{(2)} = (0, 1/2)^\top$ in $\mathbb{C}^2$
  where the printed formula equals $0$ while `complexConservedC2 m₁ m₂ > 0`.

### 2. Coefficient $h_1$ vs. $h_2$ in Cross-Term Derivative (`append:derivation2`, Eq. `eq:derv1`, line 638)

- **Printed statement**: The first term on the right-hand side of
  $\partial_t \langle \boldsymbol{\psi}_1 | \mathbf{K} | \boldsymbol{\psi}_2 \rangle$ in
  Eq. (`eq:derv1`) (line 638) prints
  $$-\mu h_2 \bigl(|\boldsymbol{\psi}_1|^2 \cos\alpha\,\langle \boldsymbol{\psi}_1 | \mathbf{K} | \boldsymbol{\psi}_2 \rangle - \langle \boldsymbol{\psi}_1 | \boldsymbol{\psi}_2 \rangle\bigr)$$
  with $h_2 := h(|\boldsymbol{\psi}_2|^2, M)$.
- **Note**: Differentiating $\boldsymbol{\psi}_1$ via Eq. (`eq:WS_two_population_real`)
  introduces the intra-population mean-field coefficient $\mu h_1$ with
  $h_1 := h(|\boldsymbol{\psi}_1|^2, M)$, rather than $\mu h_2$. (Note that the final reduced
  equation Eq. `eq:magnitude_dynamics_real` on line 514 uses the correct factor $\mu h(\rho_1^2, M)$.)
- **Counterexample and formalization**: `real_cross_term_h1_vs_h2_counterexample` and
  `real_cross_term_h1_vs_h2_carrier_counterexample` (on $\boldsymbol{\psi}_1 = (1/2, 0, 0, 0)^\top$,
  $\boldsymbol{\psi}_2 = (1/4, 0, 0, 0)^\top$ in $\mathbb{R}^4$) verify the disagreement, and
  `hasDerivAt_inner_applyMat_cross` proves the exact derivative with $-\mu h_1$.

### 3. Definition of Phase Angle $\phi_2$ in $\mathbb{R}^4$ (`sec:real_system`, line 526)

- **Printed statement**: Line 526 defines the four block phase angles for
  $\boldsymbol{\psi}_1 = (x_1, x_2, x_3, x_4)^\top$ and
  $\boldsymbol{\psi}_2 = (y_1, y_2, y_3, y_4)^\top$ as
  $\theta_1 := \tan^{-1}(x_2/x_1)$, $\theta_2 := \tan^{-1}(x_4/x_3)$,
  $\phi_1 := \tan^{-1}(y_2/y_1)$, and $\phi_2 := \tan^{-1}(x_4/x_3)$.
- **Note**: The definition of $\phi_2$ duplicates $\theta_2 = \tan^{-1}(x_4/x_3)$ instead of
  using the second-population coordinates $\phi_2 := \tan^{-1}(y_4/y_3)$ needed for
  $\Theta_2 := \phi_2 - \theta_2$.
- **Counterexample and formalization**: `real4_phi2_definition_counterexample` exhibits open-unit-ball vectors
  $\mathbf{x} = (1/2, 0, 1/2, 0)^\top$ and $\mathbf{y} = (0, 1/2, 1/2, 1/2)^\top$ in $\mathbb{R}^4$
  where $\arctan(x_4/x_3) \neq \arctan(y_4/y_3)$.

### 4. Square-Root Branch Sign in Eq. (`eq:derv2`) (`append:derivation2`, lines 641–646)

- **Printed statement**: Setting $\xi := \langle \boldsymbol{\psi}_1 | \mathbf{K} | \boldsymbol{\psi}_2 \rangle = |\boldsymbol{\psi}_1||\boldsymbol{\psi}_2|\cos\theta$, Eq. (`eq:derv2`) writes
  $\langle \boldsymbol{\psi}_1 | \boldsymbol{\psi}_2 \rangle = \xi\cos\alpha + \sin\alpha\sqrt{|\boldsymbol{\psi}_1|^2|\boldsymbol{\psi}_2|^2 - \xi^2}$
  (and analogously for $\langle \boldsymbol{\psi}_1 | \mathbf{K}^\dagger | \boldsymbol{\psi}_2 \rangle$
  and $\langle \boldsymbol{\psi}_1 | \mathbf{K}^2 | \boldsymbol{\psi}_2 \rangle$) without specifying the
  sign of $\sin\theta$.
- **Note**: Because $\sqrt{|\boldsymbol{\psi}_1|^2|\boldsymbol{\psi}_2|^2 - \xi^2} = |\boldsymbol{\psi}_1||\boldsymbol{\psi}_2|\,|\sin\theta|$, the positive sign holds when $\sin\theta \ge 0$, whereas on the branch $\sin\theta < 0$ the sign before $\sin\alpha$ (and $\sin 2\alpha$) reverses.
- **Counterexample and formalization**: `real_trig_branch_counterexample` constructs $\mathbb{R}^4$ vectors
  at $\theta = -\pi/2$, $\alpha = \pi/2$ where the positive-root formula fails;
  `sqrt_norm_sq_prod_sub_sq` and `trig_closure_inner*` formalize the identities under the explicit
  branch hypothesis `0 ≤ Real.sin θ`.

### 5. Missing $\xi$ Factor in Eq. (`eq:magnitude_dynamics_real`) (`sec:real_system`, line 516)

- **Printed statement**: The $\nu h(\rho_1^2, M)$ term in the evolution equation for $\dot{\xi}$ in
  Eq. (`eq:magnitude_dynamics_real`) (line 516) prints
  $$\nu h(\rho_1^2, M)\Bigl((\rho_1^2 - \xi^2)\cos 2\alpha - \sin 2\alpha\sqrt{\rho_1^2\rho_2^2 - \xi^2}\Bigr).$$
- **Note**: Substituting Eq. (`eq:derv2`) into the final term
  $-\nu h_1 \bigl(\xi \langle \boldsymbol{\psi}_1 | \mathbf{K}^\dagger | \boldsymbol{\psi}_2 \rangle - \rho_1^2 \cos 2\alpha\bigr)$
  of Eq. (`eq:derv1`) yields a factor of $\xi$ multiplying $\sin 2\alpha\sqrt{\rho_1^2\rho_2^2 - \xi^2}$:
  $$\nu h(\rho_1^2, M)\Bigl((\rho_1^2 - \xi^2)\cos 2\alpha - \xi\sin 2\alpha\sqrt{\rho_1^2\rho_2^2 - \xi^2}\Bigr).$$
- **Counterexample and formalization**: `real_magnitude_dynamics_missing_xi_counterexample` exhibits an
  open-unit-ball configuration in $\mathbb{R}^4$ on the positive branch $\sin\theta = 1 \ge 0$ where
  the omitted $\xi$ changes the value of the term, and `hasDerivAt_reduced_magnitude_ode` proves
  the corrected $\dot{\xi}$ equation.

### 6. Missing $\rho$ Factor in 3D Poisson Generating Formula (`subsec:microscopic_complex`, line 486)

- **Printed statement**: Line 486 writes
  $$f_{\mathrm{real}}(\theta, \phi; t) = \frac{1}{S_3}\left(2\rho\frac{\partial}{\partial\rho}\frac{1}{\sqrt{1 + \rho^2 - 2\hat{r}\cdot\hat{\rho}}} + \frac{1}{\sqrt{1 + \rho^2 - 2\hat{r}\cdot\hat{\rho}}}\right).$$
- **Note**: Substituting the Legendre generating function $\sum_{l=0}^\infty \rho^l P_l(\hat{r}\cdot\hat{\rho}) = (1 + \rho^2 - 2\rho\,\hat{r}\cdot\hat{\rho})^{-1/2}$ (line 481) requires the factor $\rho$ multiplying $\hat{r}\cdot\hat{\rho}$, as correctly shown in the simplified expression on line 489. Without $\rho$, the radicand $1 + \rho^2 - 2\hat{r}\cdot\hat{\rho}$ becomes negative for $\rho \in (0, 1)$ when $\hat{r}\cdot\hat{\rho}$ is near $1$.
- **Counterexample and formalization**: `poisson3d_missing_rho_counterexample` exhibits $\rho = 1/2 \in (0, 1)$
  and $\hat{r}\cdot\hat{\rho} = 1 \in [-1, 1]$ where $1 + \rho^2 - 2\hat{r}\cdot\hat{\rho} < 0 < 1 + \rho^2 - 2\rho\,\hat{r}\cdot\hat{\rho}$.

### 7. Repeated $C_1(t)$ Without Absolute Value (`sec:real_system`, line 545)

- **Printed statement**: Line 545 states that Figure 6(b) shows
  "$\sup_{t \in [t_0, t_1]} C_1(t)$ and $\sup_{t \in [t_0, t_1]} C_1(t)$".
- **Note**: Compare line 397 (`subsec:antiphase_chaos`), which measures
  $\sup_{t \in [t_0, t_1]} |C_1(t)|$ and $\sup_{t \in [t_0, t_1]} |C_2(t)|$; line 545 repeats
  $C_1(t)$ in place of $C_2(t)$ and omits the absolute value bars (which are necessary because
  $C_1 = \sin(\Theta_1 - \Theta_2)$ takes negative values).
- **Counterexample and formalization**: `real4_C1_ne_C2_counterexample` demonstrates that $C_1$ can be
  strictly negative while $C_2 > 0$.

## Source & Attribution

- **Title**: *Chimera Dynamics of Generalized Kuramoto-Sakaguchi Oscillators in Two-population Networks*
- **Author(s)**: Seungjae Lee, Katharina Krischer
- **Copyright**: Copyright © 2023 Seungjae Lee, Katharina Krischer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.13616 (`arXiv:2306.13616v1`); DOI: https://doi.org/10.1088/1751-8121/acf4d6; 2023 J. Phys. A: Math. Theor. 56 405001
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All declarations live in `namespace Papers.arxiv_2306_13616` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Formalized analytical content**:
  - One-dimensional Kuramoto-Sakaguchi complex-exponential formulation, Watanabe-Strogatz Möbius
    transformation dynamics, and normalized 1D Poisson kernel Fourier moments (`Sec:review`,
    Eqs. `eq:KS_phase`–`eq:order_parameter_and_WS_variable`).
  - Generalized spherical Kuramoto-Sakaguchi microscopic vector fields, Tanaka's vector Möbius
    transformation $M_{\mathbf{A},\mathbf{b}}(\mathbf{x}_0)$, polar decomposition
    $\mathbf{A} = \mathbf{H}(\mathbf{b})^{1/2}\mathbf{U}$, unit-sphere invariance, and macroscopic
    Watanabe-Strogatz ODEs (`Sec:review`, Eqs. `eq:COM`–`eq:order_complex`).
  - Coupling matrices for even real ($M = 2p$), odd real ($M = 2p + 1$), and complex ($\mathbb{C}^M$)
    spaces, radial magnitude dynamics, positivity of Tanaka's hypergeometric scaling factor
    $h(s, M)$, and the Benjamin-Feir instability threshold $\alpha_{\mathrm{BF}} = \pi/2$
    (`sec:BF`, Eqs. `eq:one_pop_governing`–`eq:one_pop_magnitude_dynamics`).
  - Two-population $\mathbb{C}^M$ norm and cross-product dynamics, reduction to the two-dimensional
    Abrams-Strogatz Ott-Antonsen equations on $\rho_2 = 1$, componentwise unitary equivariance,
    Lagrange/Cauchy-Schwarz factorization and collinearity invariance of $C_1, C_2$, 1D marginal
    Poisson kernel pushforward along $\boldsymbol{\psi}_1$, and higher-dimensional complex/real
    Poisson kernel center-of-mass integrals (`sec:complex_system`,
    Eqs. `eq:micro_two_pop`–`eq:higher_poisson_real` and Eqs. `480`–`490`).
  - Two-population $\mathbb{R}^M$ reduced $(\rho_1, \rho_2, \xi)$ 3-ODE system, $\mathbb{R}^4$
    block-rotation equivariance, and Cauchy-Schwarz factorization of $C_1, C_2$ (`sec:real_system`,
    Eqs. `eq:WS_two_population_real`–`eq:con2_real`, and `append:derivation2`,
    Eqs. `eq:derv1`–`eq:derv2`).
  - Finite-to-continuum power-series expansion, Gamma/Pochhammer identities, and trigonometric
    Beta-moment derivation of $h(|\mathbf{b}|^2, M)$ (`append:order_parameter`,
    Eqs. `eq_append:b_m`–`eq_append:C-l`), plus the 3D closed-form expression for $h(r^2, 3)$ and
    linearized stability of the polar equilibria and equatorial limit cycle (`append:3d_Benjamin`).
  - Concrete counterexamples and adjusted formulations for typographical and branch-sign discrepancies in the
    compiled source (documented in `## Formalization Notes`).
- **Numerical observations outside deductive scope**:
  - Figures 1–6 and Figure A1 report numerical ODE integrations, continuation bifurcation diagrams
    ($A_{\mathrm{LP}}$, $A_{\mathrm{HB}}$, $A_{\mathrm{Hom}}$, $A_g$, $A_c$), Poincaré sections, and
    Lyapunov exponent spectra; these empirical simulation findings are outside the deductive theorem
    statements.

## Module Map

- [`Papers/arxiv_2306_13616.lean`](Papers/arxiv_2306_13616/): Root umbrella importing all six submodules.
- [`Papers/arxiv_2306_13616/Defs.lean`](Papers/arxiv_2306_13616/Defs.lean): Matrix action `applyMat`, coupling matrices
  (`evenCouplingMatrix`, `oddCouplingMatrix`, `complexCouplingMatrix`), order parameters, vector
  fields (`microVectorField`, `wsVectorFieldReal`, `wsVectorFieldComplex`, `twoPopComplexRHS`,
  `twoPopRealRHS`), `realOrderScale`, `wsPolarFactor`, `mobiusTransformVec`, Poisson kernels, and
  conserved quantities $C_1, C_2$.
- [`Papers/arxiv_2306_13616/BenjaminFeir.lean`](Papers/arxiv_2306_13616/BenjaminFeir.lean): 1D Kuramoto-Sakaguchi and
  Watanabe-Strogatz preliminaries (`Sec:review`), coupling-matrix quadratic forms and the
  Benjamin-Feir threshold $\alpha_{\mathrm{BF}} = \pi/2$ (`sec:BF`), and 3D polar/equatorial
  stability (`append:3d_Benjamin`).
- [`Papers/arxiv_2306_13616/ComplexTwoPop.lean`](Papers/arxiv_2306_13616/ComplexTwoPop.lean): Two-population $\mathbb{C}^M$
  norm/cross-product ODEs and reduction to the 2D Ott-Antonsen equations (`subsec:stationary_breathing`),
  unitary equivariance and $C_1, C_2$ collinearity manifold (`subsec:antiphase_chaos`), and 1D/higher-D
  Poisson kernel calculations (`subsec:microscopic_complex`).
- [`Papers/arxiv_2306_13616/RealTwoPop.lean`](Papers/arxiv_2306_13616/RealTwoPop.lean): Coupling-matrix orthogonality/symmetry
  algebra, Appendix C derivative identities (`eq:derv1`), trigonometric closure (`eq:derv2`), reduced
  3-ODE system (`eq:magnitude_dynamics_real`), and $\mathbb{R}^4$ block-rotation symmetry and invariants
  (`sec:real_system`).
- [`Papers/arxiv_2306_13616/OrderParameterDerivation.lean`](Papers/arxiv_2306_13616/OrderParameterDerivation.lean): Generalized
  Watanabe-Strogatz ODE derivation (`eq:WS_dynamics_Tanaka`) and Appendix A moment/hypergeometric
  derivation of `eq:order_real` and `eq:order_complex`.
- [`Papers/arxiv_2306_13616/Errata.lean`](Papers/arxiv_2306_13616/Errata.lean): Formalized counterexamples and adjusted formulations for
  printed discrepancies in `arXiv:2306.13616v1`.
- `## Formalization Notes`: Detailed log of source discrepancies and repairs.
