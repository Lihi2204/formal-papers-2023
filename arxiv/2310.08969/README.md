# Generalization of Splitting Methods Based on Modified Potentials to Nonlinear Evolution Equations of Parabolic and Schrödinger Type (`arXiv:2310.08969`)

Complete Lean 4 formalization of the mathematical definitions, commutator derivations, invariance
principle, spectral and exact-flow representations, and complex-splitting order-reduction analysis
from Blanes, Casas, González, and Thalhammer (`arXiv:2310.08969`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Foundations

- **Axioms**: Every theorem in `Papers.arxiv_2310_08969` is proved unconditionally from `Mathlib`
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: Covers all mathematical constructions, algebraic identities, Gâteaux derivative
  calculations, iterated commutator expansions, the invariance principle and exact exponential flow
  for the modified Gross–Pitaevskii subproblem, Fourier spectral eigenfunction relations, Gaussian
  and polynomial test cases, the Gross–Pitaevskii energy functional, fourth-order Strang
  sub-splitting and exact Bernoulli ODE flow for the parabolic equation, and the fourth-order
  Taylor/order-reduction analysis of complex splitting methods in Sections 1–6 and Appendix B of
  `DoubleCommmutator_GPE_Parabolic_October2023.tex` (compiled lines
  1–1244). Empirical convergence figures (Figures 1–6) and the external MATLAB code description
  (Appendix A) are computational illustrations outside the formal theorem scope.
- **Source Discrepancies**: Two localized source discrepancies—an omitted elapsed-time factor $(t - t_n)$ in
  the cubic Schrödinger exact step `\eqref{eq:NLS2}` (Section 5, line 583) and a sign inversion in
  the parabolic Gaussian harmonic-trap exact solution (Section 6, line 818)—are documented with
  compiling counterexamples and repaired theorems in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2310_08969.lean`](Papers/arxiv_2310_08969/): Root umbrella module exporting all
  nine formalization files under `namespace Papers.arxiv_2310_08969`.
- [`SplittingMethods.lean`](Papers/arxiv_2310_08969/SplittingMethods.lean) (Sections 1–2):
  - Ring commutator $[B, A] = BA - AB$ and iterated commutator $[B, [B, A]] = B^2 A - 2BAB + AB^2$
    (`ringCommutator`, `iteratedCommutator`, `iteratedCommutator_eq`).
  - General $s$-stage splitting schemes $(a_j, b_j)_{j=1}^s$, consistency, palindromic symmetry,
    and linear/nonlinear flow composition (`SplittingScheme`, `IsConsistentScheme`,
    `IsSymmetricScheme`, `linearMatrixSplittingStep`, `nonlinearSplittingStep`,
    `\eqref{eq:SplittingNonlinear}`).
  - First-order Lie–Trotter (`lieTrotterScheme`), second-order Strang (`strangScheme`), and
    fourth-order real and complex Yoshida schemes (`yoshidaRealScheme`, `yoshidaComplexScheme`),
    including triple-jump fourth-order conditions (`yoshidaRealScheme_triple_jump`,
    `yoshidaComplexScheme_triple_jump`), the negative real coefficient barrier
    (`yoshidaRealScheme_neg_coeff`), and non-negative real parts $\Re(a_j) \ge 0$ for the complex
    Yoshida scheme (`yoshidaComplexScheme_re_nonneg`).
- [`ModifiedSplitting.lean`](Papers/arxiv_2310_08969/ModifiedSplitting.lean) (Sections 1 & 3):
  - Chin's fourth-order modified potential splitting method (`chinLinearStep`, `chinNonlinearStep`,
    `chin_weights_pos`, `\eqref{eq:ModifiedSplittingLinear}`, `\eqref{eq:ModifiedSplittingNonlinear}`)
    and degree-4 polynomial Taylor/BCH cancellation (`expTrunc4`,
    `chin_fourth_order_truncation_poly`, `chin_fourth_order_truncation`).
  - Gâteaux directional derivative (`gateauxDeriv`, `\eqref{eq:Gateaux}`), nonlinear commutators
    $G_1, G_2$ (`nonlinearCommutator₁`, `nonlinearCommutator₂`, `\eqref{eq:IteratedCommutator}`),
    continuous linear reduction (`nonlinearCommutator₁_clm`, `nonlinearCommutator₂_clm`), and the
    general $C^2$ Fréchet expansion (`nonlinearCommutator₂_eq_fderiv2`,
    `\eqref{eq:G2Introduction}`).
- [`SpatialCalculus.lean`](Papers/arxiv_2310_08969/SpatialCalculus.lean) (Sections 2, 4, 5):
  - Coordinate-free Euclidean gradient pairing $(\nabla u)^{\mathsf{T}} \nabla v$ (`gradPair`),
    orthonormal basis invariance (`gradPair_eq_sum_orthonormalBasis`), and Laplacian representation
    (`laplacian_eq_sum_lineDeriv`).
  - Conjugation identities, space-time derivative commutation (`hasDerivAt_lineDeriv_spaceTime`,
    `hasDerivAt_laplacian_spaceTime`), and Leibniz/power rules for `gradPair` and `Δ`
    (`laplacian_mul`, `laplacian_sq`, `laplacian_cube_real`, `laplacian_sq_mul_star`).
  - Linear force-gradient double-commutator identity
    $[B, [B, A]] v = 2 \bar{c} |c|^2 (\nabla V)^{\mathsf{T}} (\nabla V) v$
    (`linear_double_commutator_potential`, `\eqref{eq:B}`–`\eqref{eq:BBA}`).
- [`FirstCommutators.lean`](Papers/arxiv_2310_08969/FirstCommutators.lean) (Sections 1, 3, 4):
  - Operators $F_1(v) = c \Delta v$ and $F_2(v) = \bar{c}(V + \vartheta |v|^2)v$, operator-splitting
    reformulations (`gpe_pde_iff_op_sum`, `parabolic_pde_eq_op_sum`), and Gâteaux derivatives with
    difference-quotient limits (`hasDerivAt_gpeParabolicOpF₁`, `tendsto_slope_gpeParabolicOpF₁`,
    `hasDerivAt_gpeParabolicOpF₂`, `tendsto_slope_gpeParabolicOpF₂`).
  - First nonlinear commutators $G_1(v)$ for general $c \in \mathbb{C}$, $c = 1$, and
    $c = \mathrm{i}$ (`firstCommutatorGeneral_eq`, `firstCommutator_parabolic`,
    `firstCommutatorParabolic_eq_commutator`, `firstCommutator_gpe`).
- [`IteratedCommutators.lean`](Papers/arxiv_2310_08969/IteratedCommutators.lean) (Section 4):
  - Second iterated commutators $G_2(v) = F_2'(v) G_1(v) - G_1'(v) F_2(v)$ for the parabolic
    equation (`iteratedCommutatorParabolic`, `iteratedCommutator_parabolic`, `\eqref{eq:G2Parabolic}`)
    and Gross–Pitaevskii equation (`iteratedCommutatorGPE`, `iteratedCommutator_gpe`,
    `\eqref{eq:G2GPE}`), plus the linear limit $\vartheta = 0$ (`iteratedCommutatorParabolic_zero`,
    `iteratedCommutatorGPE_zero`).
- [`ModifiedPotential.lean`](Papers/arxiv_2310_08969/ModifiedPotential.lean) (Section 5):
  - Modified potential functionals $g_1, \dots, g_6$, $f_1, f_2$, and
    $f(v) = \beta_1 f_1(v) + \beta_2 \tau^2 f_2(v)$ (`modPotF`, `\eqref{eq:fDefinition}`) and
    spatial $C^n$ regularity (`contDiff_modPotF`).
  - Pointwise Gâteaux formulas (`gateauxInvG₁`–`gateauxInvG₆`, `gateauxModPotF`) and annihilation
    identities along $\mathrm{i}\,\phi\,v$ (`gateauxModPotF_I_mul`, `gateauxModPotF_self`).
- [`InvariancePrinciple.lean`](Papers/arxiv_2310_08969/InvariancePrinciple.lean) (Section 5):
  - Exact `HasDerivAt` Gâteaux derivatives (`hasDerivAt_invG₁`–`hasDerivAt_invG₄`,
    `hasDerivAt_modPotF`) and vanishing time derivative along $C^4$ solutions
    (`hasDerivAt_modPotF_along_solution`).
  - Conservation theorem $f(\psi(t)) = f(\psi(0))$ (`invariance_principle`), exact exponential step
    $\psi(t, x) = \mathrm{e}^{-\mathrm{i} t f(\psi_0)(x)} \psi_0(x)$ (`gpe_modified_step_exact`,
    `\eqref{eq:EF2G2GPE}`), cubic Schrödinger specialization (`nls_cubic_invariance`,
    `nls_cubic_step_exact`, repaired `nls_cubic_step_exact_from` for `\eqref{eq:NLS2}`), line 583
    erratum counterexample (`nls_cubic_step_time_factor_counterexample`), and non-vacuous Gaussian
    wavepacket witness (`gaussian_wavepacket_witness`).
- [`SpectralAndParabolic.lean`](Papers/arxiv_2310_08969/SpectralAndParabolic.lean) (Sections 5 & 6):
  - Bridge identity $\beta_1 F_2(v) + \beta_2 \tau^2 G_2(v) = -\mathrm{i} f(v) v$
    (`gpe_modified_rhs_eq_modPotF`).
  - Fourier basis eigenfunctions $\mathcal{F}_m$, periodicity, eigenvalue equations
    $\nabla \mathcal{F}_m = \mu_m \mathcal{F}_m$ and $\Delta \mathcal{F}_m = \lambda_m \mathcal{F}_m$,
    and exact linear spectral evolution (`fourierBasisFun`, `lineDeriv_fourierBasisFun`,
    `laplacian_fourierBasisFun`, `hasDerivAt_fourierLinearMode`).
  - Gaussian initial state and polynomial potentials ($q \in \{2, 4\}$), repaired harmonic-trap
    exact solution (`gaussian_harmonic_exact_solution`), and line 818 sign erratum counterexample
    (`parabolic_gaussian_formula_counterexample`).
  - Gross–Pitaevskii energy functional (`gpeEnergy`, `gpeEnergyDeviation`, `\eqref{eq:Energy}`),
    fourth-order polynomial Strang sub-splitting (`parabolic_strang_substep_fourth_order_poly`,
    `parabolic_strang_substep_fourth_order`), and exact piecewise
    Bernoulli ODE flow (`parabolicNonlinearExactFlow`, `hasDerivAt_parabolicNonlinearExactFlow_ne`,
    `hasDerivAt_parabolicNonlinearExactFlow_eq_zero`).
- [`ComplexOrderReduction.lean`](Papers/arxiv_2310_08969/ComplexOrderReduction.lean) (Appendix B):
  - Fourth-order local Taylor expansions for real and complex cubic ODEs (`cubicRealTaylor4`,
    `cubicComplexTaylor4`, `hasDerivAt_cubic_real_1`–`4`, `hasDerivAt_cubic_complex_1`–`4`,
    `iteratedDeriv_cubic_real`, `iteratedDeriv_cubic_complex`) together with non-vacuous local
    solution witnesses (`cubic_real_local_solution_witness`, `cubic_complex_local_solution_witness`,
    `yoshidaComplex_local_solution_witness`).
  - Fourfold palindromic composition (`yoshidaComplexCubicStep3_expansion`), exact $\tau^3$
    discrepancy $\frac{4}{3}\mathrm{i}\, u_0^7\, \Im(b_1)\,(1 - \Re(b_1))\,\tau^3$, and local
    $\mathcal{O}(\tau^3)$ order reduction for Yoshida's complex scheme
    (`yoshidaComplexScheme_order_reduction`).

## Source & Attribution

- **Title**: *Generalization of splitting methods based on modified potentials to nonlinear evolution equations of parabolic and Schrödinger type*
- **Author(s)**: Sergio Blanes, Fernando Casas, Cesáreo González, Mechthild Thalhammer
- **Copyright**: Copyright © 2023 Sergio Blanes, Fernando Casas, Cesáreo González, Mechthild Thalhammer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.08969 (`arXiv:2310.08969`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source manuscript: Sergio Blanes, Fernando Casas, Cesáreo González, and Mechthild Thalhammer,
*Generalisation of splitting methods based on modified potentials to nonlinear evolution equations
of parabolic and Schrödinger type*, `arXiv:2310.08969` (submitted 2023-10-13; compiled LaTeX file
`DoubleCommmutator_GPE_Parabolic_October2023.tex`, lines 1–1244).

### 1. Omitted Elapsed-Time Factor in the Cubic Schrödinger Subproblem Flow (Section 5, line 583)

- **Location**: Section 5 (*Invariance principle*), `\eqref{eq:NLS2}`, line 583 of
  `DoubleCommmutator_GPE_Parabolic_October2023.tex` (`arXiv:2310.08969`).
- **Statement in source**: For the cubic Schrödinger subproblem ($V = 0$, $\vartheta = 1$)
  $$\mathrm{i} \, \partial_t \Psi_2(x, t) = \beta_1 \, |\Psi_2(x, t)|^2 \, \Psi_2(x, t),
    \quad \beta_1 \in \mathbb{R}, \quad (x, t) \in \Omega \times [t_n, t_n + \tau],$$
  the manuscript reduces the equation via density invariance $|\Psi_2(x, t)|^2 = |\Psi_2(x, t_n)|^2$
  and writes the pointwise solution formula at line 583 as
  $$\Psi_2(x, t) = \mathrm{e}^{-\mathrm{i} \, \beta_1 \, |\Psi_2(x, t_n)|^2} \, \Psi_2(x, t_n),
    \qquad (x, t) \in \Omega \times [t_n, t_n + \tau].$$
- **Mathematical discrepancy**: Solving the autonomous linear-in-$\Psi_2$ ODE
  $\mathrm{i} \, \partial_t \Psi_2(x, t) = \beta_1 \, |\Psi_2(x, t_n)|^2 \, \Psi_2(x, t)$ from initial
  time $t_n$ yields an elapsed-time factor $(t - t_n)$ in the exponent:
  $$\Psi_2(x, t) = \mathrm{e}^{-\mathrm{i} \, (t - t_n) \, \beta_1 \, |\Psi_2(x, t_n)|^2} \, \Psi_2(x, t_n).$$
  Without the factor $(t - t_n)$, the formula is independent of $t$ (corresponding only to
  $t - t_n = 1$), so its time derivative vanishes and at $t = t_n$ it disagrees with the prescribed
  initial datum $\Psi_2(x, t_n)$ whenever $\beta_1 |\Psi_2(x, t_n)|^2 \notin 2\pi \mathbb{Z}$. Notice
  that in the general modified-potential summary `\eqref{eq:EF2G2GPE}` (line 723), the factor $\tau$
  is explicitly present.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2310_08969.nls_cubic_step_time_factor_counterexample` in
    `Papers/arxiv_2310_08969/InvariancePrinciple.lean` (verifies for $E = \mathbb{R}^1$,
    $\beta_1 = 1$, $t_n = 0$, $\tau = 1$, and $\Psi_0(x) = 1$ that the literal line-583 expression
    evaluates identically to $\mathrm{e}^{-\mathrm{i}}$, failing both the initial condition
    $\mathrm{e}^{-\mathrm{i}} \neq 1$ at $t = t_n$ and the ODE on $[t_n, t_n + \tau]$).
  - Repaired statements: `Papers.arxiv_2310_08969.nls_cubic_step_exact_from` (arbitrary interval
    $[t_n, t_n + \tau]$ with $(t - t_n)$ restored) and `Papers.arxiv_2310_08969.nls_cubic_step_exact`
    (specialization of `gpe_modified_step_exact` on $[0, \tau]$ for $\beta_2 = 0$) in
    `Papers/arxiv_2310_08969/InvariancePrinciple.lean`.

### 2. Sign of the Exponential Rate in the Exact Gaussian Harmonic-Trap Solution (Section 6, line 818)

- **Location**: Section 6 (*Numerical results*), lines 816–819 of
  `DoubleCommmutator_GPE_Parabolic_October2023.tex` (`arXiv:2310.08969`).
- **Statement in source**: For the Gaussian initial state
  $$u_0(x) = \mathrm{e}^{-\frac{1}{2}(x_1^2 + \dots + x_d^2)},$$
  the quadratic potential $V(x) = C_0 \sum_{j=1}^d x_j^2$ with $C_0 \in \{1, -1\}$ chosen according
  to the equation type, and $\vartheta = 0$, the manuscript writes the exact solution of
  $\partial_t u = c \, \Delta u + \bar{c} \, V(x) \, u$ as
  $$u(x, t) = \mathrm{e}^{d \, \bar{c} \, t} \, u_0(x), \qquad (x, t) \in \mathbb{R}^d \times [0, T].$$
- **Mathematical discrepancy**: Since $\Delta u_0(x) = \big(\sum_{j=1}^d x_j^2 - d\big) u_0(x)$,
  substituting $u(x, t) = \mathrm{e}^{\gamma t} u_0(x)$ into
  $\partial_t u = c \, \Delta u + \bar{c} \, V(x) \, u$ yields
  $$\gamma \, u(x, t) = \Big((c + \bar{c} C_0) \sum_{j=1}^d x_j^2 - d c\Big) u(x, t).$$
  - In the Schrödinger case ($c = \mathrm{i}$, $\bar{c} = -\mathrm{i}$, $C_0 = 1$), we have
    $c + \bar{c} C_0 = 0$ and $-d c = -\mathrm{i} d = d \bar{c}$, so
    $u(x, t) = \mathrm{e}^{d \bar{c} t} u_0(x)$ holds.
  - In the parabolic case ($c = 1$, $\bar{c} = 1$, $C_0 = -1$), $c + \bar{c} C_0 = 0$ still
    cancels the quadratic spatial term, but the exponential rate is $-d c = -d$ rather than
    $d \bar{c} = +d$. Thus $u(x, t) = \mathrm{e}^{-d t} u_0(x)$, whereas $\mathrm{e}^{d t} u_0(x)$
    has the opposite sign in the exponent.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2310_08969.parabolic_gaussian_formula_counterexample` in
    `Papers/arxiv_2310_08969/SpectralAndParabolic.lean` (verifies for $d = 1$, $c = 1$,
    $C_0 = -1$, $\vartheta = 0$ that $u_{\mathrm{paper}}(x, t) = \mathrm{e}^t u_0(x)$ has
    $\partial_t u_{\mathrm{paper}}(0, 0) = 1 \neq -1 = (\Delta u_{\mathrm{paper}} + V
    u_{\mathrm{paper}})(0, 0)$).
  - Repaired general theorem: `Papers.arxiv_2310_08969.gaussian_harmonic_exact_solution` and
    Schrödinger specialization `Papers.arxiv_2310_08969.gaussian_harmonic_gpe_exact` in
    `Papers/arxiv_2310_08969/SpectralAndParabolic.lean`, proving that for all $d \in \mathbb{N}$
    and $c \in \mathbb{C}, C_0 \in \mathbb{R}$ with $c + \bar{c} C_0 = 0$, the exact solution is
    $u(x, t) = \mathrm{e}^{-d c t} u_0(x)$.
