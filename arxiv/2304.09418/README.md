# Hidden Convexity in the Heat, Linear Transport, and Euler's Rigid Body Equations: A Computational Approach

## Formalization Notes

The notes below record five minor statement discrepancies identified while formalizing the compiled LaTeX source `dual_heat_wave_ERB.tex` (`arXiv:2304.09418v1`, submitted 2023-04-19). None of these items affect the underlying hidden-convexity variational framework of the paper; each is a localized algebraic or typographical slip in a printed formula. For each item, the Lean modules retain the literal expression, verify a concrete counterexample under the standing benchmark assumptions of the paper, and formalize the amended statement under standard Lean axioms.

---

### 1. Steady Dual Polynomial Ansatz for the Heat Equation (Subsection 5.1.1)

- **Source location**: `arXiv:2304.09418v1`, `dual_heat_wave_ERB.tex`, Subsection 5.1.1, Equations `(23)`–`(24)` (lines 507–515).
- **Printed statement**: For the steady heat benchmark $\theta(x, t) = 3x + 1$ on $L = 1$ (`k = 1`, `T = 1.1`), Equations `(23)`–`(24)` state the dual Dirichlet boundary data
  $$l_l(t) = 0, \qquad l_r(t) = -\frac{13}{6}, \qquad l_T(x) = \frac{x^3}{3} + \frac{x^2}{2} - 3x,$$
  and state that
  $$p(x, t) = \frac{3x^2}{2} + 2, \qquad l(x, t) = \frac{1}{k}\left(\frac{x^3}{3} + \frac{x^2}{2} - 3x\right)$$
  solves the dual heat system (Equation `(6)`) and recovers $\theta(x, t) = 3x + 1$ under the DtP mapping (Equation `(4)`: $\theta = \partial_x p + \partial_t l$, $\pi = p - k \partial_x l$).
- **Note**: Because $p$ omits the linear $+x$ term and $l$ has cubic coefficient $\frac{1}{3}$ instead of $\frac{1}{2}$ (with linear coefficient $-3$ instead of $c_p - 3$), differentiating gives $\partial_x p + \partial_t l = 3x \neq 3x + 1$ and $p - k \partial_x l = \frac{1}{2}x^2 - x + 5 \neq 3$, so the printed pair does not satisfy Equation `(6)`.
- **Lean counterexample & repair (`HeatExamples.lean`)**:
  - Literal definitions and counterexample: `Papers.«arxiv-2304.09418».paperSteadyDualP`, `Papers.«arxiv-2304.09418».paperSteadyDualL`, `Papers.«arxiv-2304.09418».not_isDualHeatSolution_paperSteadyDual`, and `Papers.«arxiv-2304.09418».paperSteadyDual_counterexample` (evaluated on the paper's benchmark parameters $k = 1, L = 1, T = 11/10$).
  - Repaired family: integrating $\partial_x p = 3x + 1$ and $k \partial_x l = p - 3$ yields the sharp two-parameter steady family
    $$p(x, t) = \frac{3}{2}x^2 + x + c_p, \qquad l(x, t) = \frac{1}{k}\left(\frac{1}{2}x^3 + \frac{1}{2}x^2 + (c_p - 3)x\right) + c_l$$
    (`Papers.«arxiv-2304.09418».steadyDualP`, `Papers.«arxiv-2304.09418».steadyDualL`), proved in `Papers.«arxiv-2304.09418».isDualHeatSolution_steadyDual` and `Papers.«arxiv-2304.09418».dualHeatDirichletWeakResidual_steadyDual_eq_zero` to solve the dual heat PDE and weak form and recover $\theta(x, t) = 3x + 1$, $\pi(x, t) = 3$ for all $k \neq 0$ and $c_p, c_l \in \mathbb{R}$ (giving $l(1, t) = -2$, $l(x, T) = \frac{1}{2}x^3 + \frac{1}{2}x^2 - 3x$ at $(c_p, c_l) = (0, 0)$ and homogeneous lateral conditions $l(0, t) = l(1, t) = 0$ at $(c_p, c_l) = (2, 0)$).

---

### 2. Boundary Variations and Inflow Wave-Speed Factor in the Transport Weak and Discrete Forms (Subsections 3.2 & 5.2)

- **Source location**: `arXiv:2304.09418v1`, `dual_heat_wave_ERB.tex`, Subsection 3.2, Equation `(15)` (lines 275–284), and Subsection 5.2, discrete weak form display (lines 724–726).
- **Printed statement**: Equation `(15)` writes the weak form of the dual transport functional `S[\lambda]` (Equation `(12)`, lines 198–200: $-\frac{1}{2}\int_0^T\int_0^L (\partial_t \lambda + c \partial_x \lambda)^2\,dx\,dt - \int_0^L \lambda(x, 0) u_0(x)\,dx - \int_0^T \lambda(0, t) u_l(t) c\,dt$) as
  $$-\int_0^T\int_0^L \partial_t \delta\lambda\,(\lambda_t + c \lambda_x)\,dx\,dt - \int_0^T\int_0^L c\,\partial_x \delta\lambda\,(\lambda_t + c \lambda_x)\,dx\,dt - \int_0^T \lambda(0, t) u_l(t)\,dt - \int_0^L \lambda(x, 0) u_0(x)\,dx = 0$$
  (along with a minor typographical slip $\lambda(x, T) = \lambda_T(T)$ for $\lambda(x, T) = \lambda_T(x)$ on line 281, matching line 729). In Subsection 5.2 (lines 724–726), the discrete load vector restores the test shape function $N^A$ on the boundaries,
  $$R^A = \int_0^T N^A(0, t) u_l(t)\,dt + \int_0^L N^A(x, 0) u_0(x)\,dx,$$
  while likewise omitting the inflow wave-speed factor $c$.
- **Note**: Taking the first variation of `S[\lambda]` (Equation `(12)`) requires the test variation $\delta\lambda$ in both boundary integrals and retains the normal-flux factor $c$ in the inflow integral $-\int_0^T c\,u_l(t)\,\delta\lambda(0, t)\,dt$ (matching integration by parts of $-c\,\partial_x \delta\lambda\,u$ at $x = 0$). Without the factor $c$, when $c \neq 1$ and $u_l \not\equiv 0$, natural boundary recovery produces $c\,u(0, t) = u_l(t)$ rather than $u(0, t) = u_l(t)$.
- **Lean counterexample & repair (`TransportWeakForm.lean`)**:
  - Literal definitions and counterexample: `Papers.«arxiv-2304.09418».paperTransportWeakResidual`, `Papers.«arxiv-2304.09418».unweightedTransportWeakResidual`, `Papers.«arxiv-2304.09418».paperTransportLoadR`, and `Papers.«arxiv-2304.09418».paperTransportWeakResidual_counterexample` (exhibiting a smooth homogeneous-BC exact dual solution on the Subsection 5.2.1 benchmark parameters $c = 1/4, L = 2, T = 1$ for which `dualTransportWeakResidual` vanishes identically across all admissible $C^1$ test variations, whereas `paperTransportWeakResidual` is nonzero at $\delta\lambda = 0$ and `unweightedTransportWeakResidual` is nonzero at $\delta\lambda(x, t) = (2 - x)(1 - t)$).
  - Amended formulation: `Papers.«arxiv-2304.09418».dualTransportWeakResidual` and `Papers.«arxiv-2304.09418».transportLoadR`, verified to equal the exact Gâteaux derivative of `dualTransportFunctional` (`Papers.«arxiv-2304.09418».hasDerivAt_dualTransportFunctional`), to vanish on classical solutions (`Papers.«arxiv-2304.09418».dualTransportWeakResidual_eq_zero_of_solution`), and to recover both the primal transport PDE and $u(0, t) = u_l(t)$ (`Papers.«arxiv-2304.09418».primal_recovery_of_dualTransportWeakResidual_eq_zero`).

---

### 3. Off-Diagonal Base-State Coupling in the Euler Dual-to-Primal Mapping (Section 4 & Subsection 5.3)

- **Source location**: `arXiv:2304.09418v1`, `dual_heat_wave_ERB.tex`, Section 4, Equation `(17)` (lines 310–312; repeated in an unnumbered display in Subsection 5.3, line 864).
- **Printed statement**: For the shifted quadratic potential $H(\omega, t) = \frac{1}{2}\sum_{i=1}^3 a(\omega_i - \tilde{\omega}_i(t))^2$ around a base state $\tilde{\omega}(t)$, Equation `(17)` writes the DtP mapping as
  $$\omega_i - \tilde{\omega}_i = \sum_j \mathbb{K}^{-1}_{ij}\bigl(I_j \dot{\lambda}_j - \nu I_j \lambda_j\bigr).$$
- **Note**: Pointwise stationarity $\partial_{\omega_i}\widehat{\mathcal{L}} = 0$ of the pre-dual integrand in Equation `(18)` (lines 331–336) gives $\sum_j \mathbb{K}_{ij}\omega_j = a\tilde{\omega}_i + I_i\dot{\lambda}_i - \nu I_i\lambda_i$. Since $\mathbb{K} = a I_3 + \mathbb{K}_0(\lambda)$ where $\mathbb{K}_0(\lambda)$ is the off-diagonal coupling matrix with entries $c_k \lambda_k$, subtracting $\mathbb{K}\tilde{\omega} = a\tilde{\omega} + \mathbb{K}_0(\lambda)\tilde{\omega}$ yields
  $$\omega = \mathbb{K}^{-1}\bigl(a\tilde{\omega} + I\dot{\lambda} - \nu I\lambda\bigr) = \tilde{\omega} + \mathbb{K}^{-1}\bigl(I\dot{\lambda} - \nu I\lambda - \mathbb{K}_0(\lambda)\tilde{\omega}\bigr).$$
  Note that Subsection 5.3's DtP derivative formulas $\partial\hat{\omega}/\partial\lambda_k = \mathbb{K}^{-1}\mathbf{f}_k$ (lines 920–939) were in fact derived by differentiating the exact stationarity relation $\mathbb{K}\omega = a\tilde{\omega} + I\dot{\lambda} - \nu I\lambda$: when $\tilde{\omega} \neq 0$ and $\lambda = \dot{\lambda} = 0$, the printed formula Equation `(17)` gives $\partial\omega/\partial\lambda_k = 0$ instead of $\mathbb{K}^{-1}\mathbf{f}_k$, and its Gâteaux variation of Equation `(18)` fails to match the weak residual Equation `(19)`. The two expressions agree whenever $\tilde{\omega} = 0$ or $\lambda = 0$ (including at Algorithm 1's stage initialization $\lambda^{(s)(-1)} = 0$).
- **Lean counterexamples & repair (`EulerRigidBodyDuality.lean`)**:
  - Literal definition and counterexamples on Subsection 5.3.1 Example 1 ($a = 1, \nu = 0, I = [1, 2, 3], \tilde{\omega} = [1, 0, 3], T = 1/2$): `Papers.«arxiv-2304.09418».paperEulerDtP`, `Papers.«arxiv-2304.09418».paperEulerDtP_deriv_ne_eulerDerivVecF`, and `Papers.«arxiv-2304.09418».paperEulerDtP_gateaux_ne_eulerWeakResidual`.
  - Repaired mapping: `Papers.«arxiv-2304.09418».eulerDtP` (agreeing with `paperEulerDtP` at $\tilde{\omega} = 0$ or $\lambda = 0$ via `eulerDtP_zero_base_eq_paperEulerDtP` and `eulerDtP_zero_lam_eq_paperEulerDtP`), satisfying unique pre-dual stationarity (`existsUnique_critical_eulerPreDualIntegrand`), the Subsection 5.3 partial-derivative formulas (`hasDerivAt_eulerDtP_lam_single`, `hasDerivAt_eulerDtP_lamDeriv_single`), and exact Gâteaux equivalence with Equation `(19)` (`hasDerivAt_eulerDualFunctional`).

---

### 4. Sine-Series Normalization Factor of $2$ for the Smoothed-Jump Heat Solution (Appendix B)

- **Source location**: `arXiv:2304.09418v1`, `dual_heat_wave_ERB.tex`, Appendix B (lines 1216–1243).
- **Printed statement**: Appendix B writes the exact solution of $\partial_t \theta = k \partial_{xx}\theta$ on $[0, 1]$ for the smoothed-jump initial profile $\theta_0(x)$ as
  $$\theta(x, t) = \beta + \sum_{m=1}^\infty a_m \sin(2\pi m x) e^{-(2m)^2 \pi^2 k t}, \qquad a_m = a_{m_1} + a_{m_2} + a_{m_3}.$$
- **Note**: Direct evaluation of the three piecewise integrals $a_{m_1}, a_{m_2}, a_{m_3}$ confirms that $a_m = \int_0^1 (\theta_0(x) - \beta)\sin(2\pi m x)\,dx = (-1)^{m-1}\frac{\sin(2\pi m \varepsilon)}{2\pi^2 m^2 \varepsilon}$. Because $\int_0^1 \sin^2(2\pi m x)\,dx = \frac{1}{2}$ on $[0, 1]$, the $L^2(0, 1)$ Fourier sine expansion requires the prefactor $2$ in front of the sum (matching Equation `(26)`, lines 569–571, which carries the factor $2$ and equals the $\varepsilon \to 0^+$ limit of $2\sum_{m=1}^\infty a_m \sin(2\pi m x)e^{-(2m)^2\pi^2 k t}$). Without the factor $2$, evaluating the printed series at $t = 0$ yields $\frac{1}{2}(\beta + \theta_0(x))$ rather than $\theta_0(x)$.
- **Lean counterexample & repair (`HeatFourierSeries.lean`)**:
  - Closed-form integral verification and literal series: `Papers.«arxiv-2304.09418».paperSmoothedCoeffA_succ_eq`, `Papers.«arxiv-2304.09418».paperSmoothedHeatSeries`, `Papers.«arxiv-2304.09418».paperSmoothedHeatSeries_zero_time_eq`, and `Papers.«arxiv-2304.09418».paperSmoothedHeatSeries_counterexample` (showing that at $\beta = 10, \varepsilon = 1/4, k = 1/10, x = 1/4, t = 0$, the unnormalized series evaluates to $41/4 \neq 21/2 = \theta_0(1/4)$).
  - Repaired series: `Papers.«arxiv-2304.09418».smoothedHeatSeries` ($\beta + 2\sum_{m=1}^\infty a_m \sin(2\pi m x)e^{-(2m)^2\pi^2 k t}$), proved to recover $\theta_0(x)$ pointwise on $[0, 1]$ at $t = 0$ (`Papers.«arxiv-2304.09418».smoothedHeatSeries_zero_time_eq`), solve the classical heat PDE for $t > 0$ (`Papers.«arxiv-2304.09418».smoothedHeatSeries_heat_eq`), and converge to `discontinuousHeatSeries` as $\varepsilon \to 0^+$ (`Papers.«arxiv-2304.09418».tendsto_smoothedHeatSeries_nhdsWithin_zero`).

---

### 5. Kronecker Delta Subscript in the Discrete Euler Residual (Subsection 5.3)

- **Source location**: `arXiv:2304.09418v1`, `dual_heat_wave_ERB.tex`, Subsection 5.3, unnumbered discrete residual display (lines 879–882).
- **Printed statement**: Substituting the temporal Galerkin approximation $\lambda_i(t) = \lambda_i^A N^A(t)$ into the continuum weak residual Equation `(28)` (lines 847–850), lines 879–881 print the discrete nodal residual at degree-of-freedom pair $(A, i)$ as
  $$R_i^A = \int_0^T dt\,\bigl(-I_i\,\hat{\omega}_i\,\dot{N}^A(t) + c_i\,\hat{\omega}_{i+1}\,\hat{\omega}_{i+2}\,N^A(t) + \nu I_i\,\hat{\omega}_i\,N^A(t)\bigr) - I_i\,\omega_i^0\,\delta_{i0}.$$
- **Note**: In Equation `(28)`, the initial-condition boundary term is $-\sum_i I_i\,\omega_i^0\,\delta\lambda_i(0) = -\sum_{A, i} \delta\lambda_i^A\,I_i\,\omega_i^0\,N^A(0)$, whose coefficient at $(A, i)$ is $-I_i\,\omega_i^0\,N^A(0)$ (equal to $-I_i\,\omega_i^0\,\delta_{A, A_0}$ for a nodal Lagrange basis with initial node $A_0$ at $t = 0$). Writing $\delta_{i0}$ places the Kronecker delta subscript on the spatial/body component index $i$ rather than on the temporal node index $A$: under Subsection 5.3's 1-indexed convention $i \in \{1, 2, 3\}$ (`c_1, c_2, c_3` on lines 870–872), $\delta_{i0} = 0$ omits the initial condition altogether, and even under 0-indexed $i \in \{0, 1, 2\}$, $\delta_{i0}$ depends on component $i$ rather than node $A$.
- **Lean counterexample & repair (`EulerGalerkinAlgorithm.lean`)**:
  - Literal definitions and counterexample: `Papers.«arxiv-2304.09418».paperEulerDiscreteResOneIdx` (1-indexed $i \in \{1, 2, 3\} \implies \delta_{i0} = 0$), `Papers.«arxiv-2304.09418».paperEulerDiscreteResZeroIdx` (0-indexed $i \in \{0, 1, 2\} \implies \delta_{i0} = [i = 0]$), and `Papers.«arxiv-2304.09418».paperEulerDiscreteRes_galerkin_counterexample` (showing on Subsection 5.3.1 Example 1, $I = [1, 2, 3], \omega_0 = [1, 0, 3], \nu = 0, a = 1, \lambda = 0$, and the 2-node linear Lagrange mesh $N = [1 - t/T, t/T]$ on $[0, T]$ with $0 < T$ that for the homogeneous-terminal test variation $\delta d_{0, 2} = 1$, the continuum weak residual `eulerWeakResidual` vanishes, whereas both literal discrete residual contractions evaluate to $9 \neq 0$, and at terminal node $(A = 1, i = 0)$ the 0-indexed literal residual also differs from `eulerDiscreteRes`).
  - Repaired discrete residual: `Papers.«arxiv-2304.09418».eulerDiscreteRes` (carrying $-I_i\,\omega_i^0\,N^A(0)$) and `Papers.«arxiv-2304.09418».eulerDiscreteRes_of_nodal_zero` (specializing $N^A(0) = \delta_{A, A_0}$), proved in `Papers.«arxiv-2304.09418».eulerWeakResidual_galerkin_eq_sum_eulerDiscreteRes` to satisfy exact Galerkin contraction $\sum_{A, i} \delta d_i^A R_i^A = R[\lambda; \delta\lambda]$.

## Source & Attribution

- **Title**: *Hidden convexity in the heat, linear transport, and Euler's rigid body equations: A computational approach*
- **Author(s)**: Uditnarayan Kouskiya, Amit Acharya
- **Copyright**: Copyright © 2023 Uditnarayan Kouskiya, Amit Acharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.09418 (`arXiv:2304.09418v1`, submitted 2023-04-19; `arXiv math.NA (2023)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2304.09418v1`. Mathematical definitions, variational formulations, discrete Galerkin and Newton–Raphson equations, analytical benchmarks, and proofs have been translated and formalized in Lean 4, alongside formalization notes for minor statement discrepancies recorded in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical content of `arXiv:2304.09418v1` (`dual_heat_wave_ERB.tex`) in Lean 4 inside `namespace Papers.«arxiv-2304.09418»`, exported via `Papers/arxiv-2304.09418.lean`.

- **Formalized vs. empirical content**: All analytical derivations, dual variational functionals, dual-to-primal (DtP) mappings, degenerate-ellipticity characterizations, formal uniqueness arguments, weak formulations, variational primal-recovery theorems, discrete finite-element Galerkin stiffness/load/Jacobian systems, Newton–Raphson linearizations, constrained discrete $L^2$ projections, multi-stage time-slicing concatenation identities, error-metric shift properties, and exact analytical benchmarks across Sections 2–5 and Appendices A–D are formalized. Empirical mesh-refinement percentage readings, two-point Gauss quadrature numerical plots, and `MATLAB ode45` reference trajectories reported in Section 5 are computational experiments rather than deductive theorems.
- **Statement discrepancies**: Five minor algebraic/typographical discrepancies in `arXiv:2304.09418v1` are documented with compiling counterexamples on the paper's benchmark parameters and paired with sharp mathematical repairs in `## Formalization Notes`.

## Canonical Shared Carriers

The formalization states its domain objects on concrete shared `Mathlib`, `TauCeti`, and `PaperLib` leaf modules and carriers:

- **Rigid-body mechanics & Jacobi elliptic functions**: `PaperLib.Dynamics.RigidBody.EulerEquations` and `PaperLib.Dynamics.RigidBody.FrameMotion` (`Dynamics.bodyAngularVel`, `Dynamics.IsPrincipalEulerSolution`, `Dynamics.angularMomentumNormSq`, `Dynamics.rotKineticEnergyTwo`, `Dynamics.eulerJacobiCurve`, `Dynamics.ellipticModulus`, `Dynamics.ellipticModulusSq`, `Dynamics.eulerRate`), together with `TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic` (`TauCeti.Real.jacobiAm`, `TauCeti.Real.jacobiSn`, `TauCeti.Real.jacobiCn`, `TauCeti.Real.jacobiDn`, `TauCeti.Real.legendreF`).
- **Legendre–Fenchel conjugation**: `TauCeti.Analysis.Convex.Conjugate` (`TauCeti.fenchelConjugate`, `TauCeti.fenchelConjugate_le`, `TauCeti.sub_le_fenchelConjugate`), paired via `dotProductBilin` from `Mathlib.LinearAlgebra.Matrix.ToLin`.
- **Hyperbolic characteristic transport**: `PaperLib.Analysis.PDE.CharacteristicTransport` (`TauCeti.PDE.linearTransportSol`).
- **Fourier sine series**: `TauCeti.Analysis.Fourier.SineSeries` (`TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero`).
- **Variational fundamental lemmas & smooth endpoint cutoffs**: `PaperLib.Analysis.Variational.SmoothCutoffTrace` (`TauCeti.smoothSubintervalBump`, `TauCeti.smoothEndpointCutoff`, `TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero`, `TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_eq_zero`, `TauCeti.eq_zero_on_prod_Icc_of_iterated_intervalIntegral_mul_smooth_tsupport_eq_zero`).
- **Calculus, matrices & function spaces**: `ContDiff`, `HasFDerivAt`, `HasDerivAt`, `Matrix`, `MeasureTheory.MemLp`, and `intervalIntegral` from `Mathlib`.

## Module Overview

1. **`AlgebraicDuality.lean`** (*Appendix A & Section 5 Preamble*):
   - General finite-dimensional algebraic duality (`preDualObjective`, `IsAdmissibleDtPMap`, `dualObjective`), Fréchet chain rule (`hasFDerivAt_dualObjective`), primal solution recovery (`dualObjective_critical_solves_primal`), potential invariance under primal uniqueness (`dualObjective_critical_potential_invariance`), and minimum-norm selection (`underdetermined_quad_selects_min_norm`).
   - Comparison with least squares (`leastSquaresObjective`, `exists_leastSquares_critical_ne_zero`, `exists_normalEquations_solution`, `exists_inconsistent_normalEquations_solution`), quadratic linear-system duality (`concaveOn_dualObjective_linearQuad`), column-space identity (`range_mulVecLin_eq_range_mul_transpose`), and exact solvability equivalence (`exists_dual_linearQuad_iff_exists_primal`).
   - Pointwise Legendre–Fenchel conjugate identity $\mathcal{L}_H(\mathcal{D}, U_H) = -M^*(P(\mathcal{D}), \mathcal{D})$ via `TauCeti.fenchelConjugate` (`fenchelConjugate_eq_coe_of_convexOn`, `mixedLagrangian_eq_neg_fenchelConjugate`, `mixedLagrangian_eq_neg_toReal_fenchelConjugate`).
   - Constrained discrete $L^2$ projection equivalence and uniqueness (`l2ProjEnergy_min_iff_variational`, `l2Proj_variational_iff_nodal`, `l2Proj_unique_of_ae_linearIndependent`), plus pointwise and spatial $\mathrm{rms}$ percentage error metrics and their strict monotonic reduction under constant profile shifts $\beta$ (`pointwisePctError_shift_strictAnti`, `localRmsPctError_shift_strictAnti`, `globalRmsPctError_shift_strictAnti`).
2. **`HeatDuality.lean`** (*Section 2 & Subsection 2.1*):
   - Space-time partial derivative API (`partialX`, `partialT`, `partialXX`, `partialTT`, `partialXT`, `partialTX`), Schwarz symmetry (`partialXT_eq_partialTX`), first-order primal heat system (`IsPrimalHeatFirstOrder`), DtP stationarity (`heatPreDual_stationary_iff_dtp`), dual second-order PDE equivalence (`isDualHeatSolution_iff_isPrimalHeatFirstOrder`), rank-one degenerate ellipticity (`dualHeatQuadForm`), unconstrained 7-term weak identity (`dualHeatUnconstrainedWeakIdentity`), backward-heat reduction (`dualHeatDiff_pointwise_and_backwardHeat`), and formal uniqueness (`dualHeatSolution_unique`).
3. **`HeatWeakForm.lean`** (*Subsection 2.2*):
   - Mixed Neumann-right and Dirichlet-right dual heat action functionals and weak residuals (`dualHeatFunctional`, `dualHeatWeakResidual`, `dualHeatDirichletFunctional`, `dualHeatDirichletWeakResidual`), Gâteaux derivatives, concavity global optimality, classical consistency, and weak-to-strong primal PDE and boundary-trace recovery (`primal_recovery_of_dualHeatWeakResidual_eq_zero`, `primal_recovery_of_dualHeatDirichletWeakResidual_eq_zero`).
4. **`HeatFiniteElement.lean`** (*Subsection 5.1*):
   - Space-time Galerkin finite element expansion (`feSpaceTimeField`), block stiffness matrices (`heatStiffK11`, `heatStiffK12`, `heatStiffK21`, `heatStiffK22`), mixed and Dirichlet-right load vectors, symmetry, negative semidefiniteness (`heatStiff_quadratic_nonpos`), and nodal matrix equivalence (`dualHeatWeakResidual_fe_iff_nodal`, `dualHeatDirichletWeakResidual_fe_iff_nodal`).
5. **`HeatFourierSeries.lean`** (*Subsection 5.1.3 & Appendix B*):
   - Discontinuous initial profile (`discontinuousHeatIC`), exact Fourier sine-heat series (`discontinuousHeatSeries`), classical heat PDE (`discontinuousHeatSeries_heat_eq`), and $L^2(0, 1)$ initial convergence (`tendsto_discontinuousHeatSeries_L2_initial`).
   - Smoothed-jump initial profile (`smoothedJumpIC`), closed-form piecewise Fourier sine integrals (`paperSmoothedCoeffA_succ_eq`), normalization discrepancy witness (`paperSmoothedHeatSeries_counterexample`), repaired series (`smoothedHeatSeries`, `smoothedHeatSeries_zero_time_eq`, `smoothedHeatSeries_heat_eq`), and $\varepsilon \to 0^+$ convergence (`tendsto_smoothedHeatSeries_nhdsWithin_zero`).
6. **`HeatExamples.lean`** (*Subsections 5.1.1, 5.1.2 & 5.1.3 Bridges*):
   - Forward-heat uniqueness and DtP gauge invariance (`heatDtP_gauge_invariance_dirichlet`, `heatDtP_gauge_invariance_mixed`), steady heat benchmark and steady dual family (`paperSteadyDual_counterexample`, `isDualHeatSolution_steadyDual`), transient mixed-BC heat benchmark (`isPrimalHeatFirstOrder_transientHeat`, `transientHeat_recovery_of_dualSolution`), and baseline-shift $\beta$ error-reduction theorems on `smoothedHeatSeries`.
7. **`TransportDuality.lean`** (*Section 3 & Subsection 3.1*):
   - Primal and dual linear transport PDEs (`IsPrimalTransportSolution`, `IsDualTransportSolution`, `isDualTransportSolution_iff_isPrimalTransportSolution`), symmetric $2 \times 2$ flux matrix and characteristic degeneracy along $a(1, -c)$ (`dualTransportMatrix`, `dualTransportMatrix_degenerate_dir`, `div_dualTransportMatrix_grad_eq`), backward method-of-characteristics dual construction (`characteristicDualTransport`), and two-stage energy uniqueness (`dualTransportSolution_unique`).
8. **`TransportWeakForm.lean`** (*Subsections 3.2 & 5.2*):
   - Literal and repaired transport weak residuals (`paperTransportWeakResidual`, `unweightedTransportWeakResidual`, `dualTransportWeakResidual`), benchmark discrepancy counterexample (`paperTransportWeakResidual_counterexample`), Gâteaux variation (`hasDerivAt_dualTransportFunctional`), concavity optimality (`dualTransportFunctional_le_of_weakResidual_eq_zero`), variational primal recovery (`primal_recovery_of_dualTransportWeakResidual_eq_zero`), and discrete Galerkin stiffness and load equations (`transportStiffK`, `transportLoadR`, `dualTransportWeakResidual_fe_iff_nodal`).
9. **`TransportTimeSlicing.lean`** (*Subsection 5.2.1*):
   - Discontinuous traveling wave benchmark (`discontinuousWaveExact`) bridged globally to `TauCeti.PDE.linearTransportSol` (`discontinuousWaveExact_eq_linearTransportSol`), backward-characteristic dual shock jump (`discontinuousWaveDual_shock_jump`), multi-stage time-slicing semigroup concatenation (`stageTransportSol_eq_global`), 10-stage benchmark specialization (`tenStage_discontinuousWave_eq_exact`), and stage-interface dual gauge jump (`characteristicDualTransport_stage_gauge_jump`, `stageInterface_dual_gauge_jump`).
10. **`EulerRigidBodyMechanics.lean`** (*Appendices C & D, Subsections 5.3.1 & 5.3.2*):
    - Moving-frame torque balance (`hasDerivAt_spatialAngularMomentum_iff_eulerTorque`), Rayleigh damped Euler ODE (`IsDampedEulerSolution`), exact viscous angular-momentum decay $L(t) = L(0)e^{-\nu t}$ (`sqrt_angularMomentumNormSq_of_isDampedEulerSolution`, `angularMomentum_decay_example2`), kinetic-energy dissipation (`antitone_rotKineticEnergy_of_isDampedEulerSolution`), Jacobi elliptic orbit derivation (`classicalEulerJacobiCurve_eq_eulerJacobiCurve`, `isDampedEulerSolution_classicalEulerJacobiCurve`), free-rotation Cauchy uniqueness (`example1_unique_solution`), and vector percentage error (`eulerVecPctError`).
11. **`EulerRigidBodyDuality.lean`** (*Section 4*):
    - Dual Hessian $\mathbb{K}$ (`eulerDualMatrix`, `det_eulerDualMatrix`), literal vs. repaired base-state DtP mappings (`paperEulerDtP_deriv_ne_eulerDerivVecF`, `paperEulerDtP_gateaux_ne_eulerWeakResidual`, `eulerDtP`, `existsUnique_critical_eulerPreDualIntegrand`), partial derivatives (`hasDerivAt_eulerDtP_lam_single`, `hasDerivAt_eulerDtP_lamDeriv_single`), Gâteaux variation (`hasDerivAt_eulerDualFunctional`), consistent $\lambda = 0$ solution (`zero_dual_solves_weak_of_isDampedEulerSolution`), and weak-to-strong primal recovery (`primal_recovery_of_eulerWeakResidual_eq_zero`).
12. **`EulerNewtonRaphson.lean`** (*Subsection 5.3, Continuum Linearization*):
    - DtP perturbation linearity and partial-derivative expansion (`eulerDtPVar_eq_sum_deriv_single`), continuum directional Jacobian (`eulerJacobian`, `eulerJacobian_eq_three_integrals`), and exact directional derivative of the Euler weak residual (`hasDerivAt_eulerWeakResidual_eq_eulerJacobian`).
13. **`EulerGalerkinAlgorithm.lean`** (*Subsection 5.3, Discrete Galerkin System & Algorithm 1*):
    - Temporal Galerkin field (`eulerGalerkinField`), literal vs. repaired nodal residuals and discrete Jacobian (`paperEulerDiscreteResOneIdx`, `paperEulerDiscreteResZeroIdx`, `paperEulerDiscreteRes_galerkin_counterexample`, `eulerDiscreteRes`, `eulerDiscreteJac`, `hasDerivAt_eulerDiscreteRes_eq_eulerDiscreteJac`), Newton–Raphson update and max-norm stopping criterion (`eulerNewtonUpdate`, `eulerIncrementMaxNorm_lt_iff`, `eulerNewtonStep_dirichletTerminal_iff`), and Algorithm 1 stage-wise constant base-state initialization (`eulerDtP_stage_init`, `stage_init_dtp_weakResidual_eq_zero_iff`, `example1_stage_init_nontrivial_and_linear_fe_mesh`).
