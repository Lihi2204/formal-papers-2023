# On the Boundary Stabilization of the KdV--KdV System with Time-Dependent Delay

## Formalization Notes

### Source Statement Discrepancies (`arXiv:2305.15532v1`)

The four items below record minor statement discrepancies identified while formalizing the compiled source of Capistrano-Filho, Chentouf, Gonzalez Martinez, and Muñoz, *On the boundary stabilization of the KdV-KdV system with time-dependent delay* (`KdV-KdV-Boundary-time-dep-delay.tex`, `arXiv:2305.15532v1`, 2023-05-24). Every counterexample is formalized and verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) along the unique global classical PDE trajectory (`IsKdvGlobalClassicalSolution`) satisfying all standing hypotheses of the paper ($0 < L < \sqrt{3}\pi$, `IsAdmissibleDelay M d τ`, `IsFeedbackGain α β d`, $\beta \neq 0$, and $u_0 \in D(A(0))$).

---

### 1. Proposition 2.3 (Eq. (2.10), `KdV-KdV-Boundary-time-dep-delay.tex`, lines 501--514)

- **Compiled statement**: Equates $\frac{d}{dt} E(t)$ to $\frac{1}{2} (\eta_x(t, L), z(t, 1)) \Phi_{\alpha,\beta} (\eta_x(t, L), z(t, 1))^T$, where $\Phi_{\alpha,\beta}$ uses the upper bound $d$ in its $(2,2)$-entry $|\beta|(d - 1)$ instead of the instantaneous derivative $\dot\tau(t)$.
- **Actual behavior**: Using the true time-dependent transport coefficient yields equality with `phiMatrixAt α β (derivWithin τ (Ici 0) t)`, which has $(2,2)$-entry $|\beta|(\dot\tau(t) - 1)$. Whenever $\dot\tau(t) < d$ and $z(t, 1) \neq 0$, replacing $\dot\tau(t)$ by $d$ yields an inequality ($\le$) rather than equality ($=$).
- **Lean counterexample**: [`not_hasDerivWithinAt_totalEnergy_phiMatrix_of_const_delay`](Papers/arxiv_2305_15532/Discrepancies.lean) takes $L = 1$, $M = 1$, $d = 1/2$, constant delay $\tau(t) = 1$, $\alpha = 3$, $\beta = 1$, $\eta_0 = 0$, $\omega_0(x) = x^2 - x$, and $z_0(\rho) = \rho$, obtaining $E'(0) = -1/2$ while $\frac{1}{2} (\eta_x(0, L), z(0, 1)) \Phi_{3,1} (\eta_x(0, L), z(0, 1))^T = -1/4$.
- **Repaired formalization**: [`hasDerivWithinAt_totalEnergy_classical`](Papers/arxiv_2305_15532/LinearTraces.lean) and [`antitoneOn_totalEnergy_kdvLinearMildSol`](Papers/arxiv_2305_15532/LinearTraces.lean).

---

### 2. Proposition 2.4 (Eq. (2.11), `KdV-KdV-Boundary-time-dep-delay.tex`, lines 524--540)

- **Compiled statement**: Writes $\lVert(\eta, \omega)\rVert_{X_0}^2 + |\beta|\lVert z\rVert_{L^2(0, 1)}^2 \le \lVert(\eta_0, \omega_0)\rVert_{X_0}^2 + |\beta|\lVert z_0(-\tau(0)\cdot)\rVert_{L^2(0, 1)}^2$, omitting the delay weights $\tau(t)$ and $\tau(0)$ present in $E(t)$ (Eq. (1.8)).
- **Actual behavior**: Energy monotonicity $E(t) \le E(0)$ implies $\lVert(\eta(t), \omega(t))\rVert_{X_0}^2 + |\beta|\tau(t)\lVert z(t)\rVert_{L^2(0,1)}^2 \le \lVert(\eta_0, \omega_0)\rVert_{X_0}^2 + |\beta|\tau(0)\lVert z_0\rVert_{L^2(0,1)}^2$ (and with $\tau(0) \le \tau(t)$ on the left, equivalently a ratio factor $\tau(t)/\tau(0)$ or uniform weight $\tau(0)$). When $\tau(0) < 1$ is small, the unweighted quantity $\lVert(\eta(t), \omega(t))\rVert_{X_0}^2 + |\beta|\lVert z(t)\rVert_{L^2(0, 1)}^2$ can strictly increase for $t > 0$.
- **Lean counterexample**: [`exists_classical_unweighted_norm_sq_gt_initial`](Papers/arxiv_2305_15532/Discrepancies.lean) takes $L = 1$, $M = 1$, $d = 1/2$, $\tau(t) = 1/10$, $\alpha = 3$, $\beta = 1$, $\eta_0(x) = x^3 - x^2$, $\omega_0(x) = -3x^2 + 3x$, and $z_0(\rho) = 1 - \rho$, proving that the right-derivative of $\lVert(\eta(t), \omega(t))\rVert_{X_0}^2 + |\beta|\lVert z(t)\rVert_{L^2(0,1)}^2$ at $t = 0$ is $+4 > 0$, hence strictly exceeding its initial value at some $t > 0$.
- **Repaired formalization**: [`kdv_kato_energy_le`](Papers/arxiv_2305_15532/KatoSmoothing.lean).

---

### 3. Proposition 2.4 (Eq. (2.12), `KdV-KdV-Boundary-time-dep-delay.tex`, lines 542--547)

- **Compiled statement**: Writes $\lVert \eta_x(\cdot, L)\rVert_{L^2(0, T)}^2 + \lVert z(\cdot, 1)\rVert_{L^2(0, T)}^2 \le \lVert(\eta_0, \omega_0)\rVert_{X_0}^2 + \lVert z_0(-\tau(0)\cdot)\rVert_{L^2(0, 1)}^2$ without the initial delay factor $\tau(0)$ or the dissipation-gap constant from $\Phi_{\alpha,\beta}$.
- **Actual behavior**: Energy dissipation gives `phiGap α β d * (‖η_x(·, L)‖² + ‖z(·, 1)‖²) ≤ totalEnergy β (τ 0) u₀`, so the right-hand side carries both $|\beta|\tau(0)$ (respectively the effective weight when $\beta = 0$) and the inverse dissipation gap `1 / effTraceGap α β d`. For large $\tau(0)$, the trace integral can exceed $\lVert(\eta_0, \omega_0)\rVert_{X_0}^2 + \lVert z_0\rVert_{L^2(0, 1)}^2$.
- **Lean counterexample**: [`exists_classical_trace_integral_gt_unweighted_norm_sq`](Papers/arxiv_2305_15532/Discrepancies.lean) takes $L = 1$, $M = 10$, $d = 1/2$, $\tau(t) = 10$, $T = 10$, $\alpha = 3$, $\beta = 1$, and compactly supported $C^2$ delay data $u_0 = (0, 0, z_0)$ supported in $[1/8, 3/8]$, showing via a transported smooth cutoff multiplier that $\int_0^{10} z(t, 1)^2\,dt \ge 10\lVert z_0\rVert_{L^2(0, 1)}^2 > \lVert(\eta_0, \omega_0)\rVert_{X_0}^2 + \lVert z_0\rVert_{L^2(0, 1)}^2$.
- **Repaired formalization**: [`kdv_kato_trace_le_totalEnergy`](Papers/arxiv_2305_15532/KatoSmoothing.lean) ($\beta \neq 0$) and [`kdv_kato_trace_le`](Papers/arxiv_2305_15532/KatoSmoothing.lean) (all real $\alpha, \beta$).

---

### 4. Proposition 2.4 (Eq. (2.15), `KdV-KdV-Boundary-time-dep-delay.tex`, lines 584--588)

- **Compiled statement**: Writes $\lVert z_0(-\tau(0)\cdot)\rVert_{L^2(0, 1)}^2 \le C_1(d, M)(\lVert z(T, \cdot)\rVert_{L^2(0, 1)} + \lVert z(\cdot, 1)\rVert_{L^2(0, T)}^2)$, where $\lVert z(T, \cdot)\rVert_{L^2(0, 1)}$ lacks the square exponent (although line 640 of the proof derives $\tau(T)\int_0^1 z^2(T, \rho)\,d\rho$) and $C_1$ omits dependence on $1/\tau(0)$ and $\sup_{[0, T]} |\dot\tau|$ when dividing out $\tau_0$ from line 638.
- **Actual behavior**: With unsquared $\lVert z(T, \cdot)\rVert_{L^2(0, 1)}$, scaling a classical solution violates the inequality for every fixed constant $C_1 \in \mathbb{R}$. The true inequality squares $\lVert z(T, \cdot)\rVert_{L^2(0, 1)}$ and includes dependence on $1/\tau(0)$ and $\sup_{[0, T]} |\dot\tau|$.
- **Lean counterexample**: [`exists_classical_delay_norm_sq_gt_linear_observability`](Papers/arxiv_2305_15532/Discrepancies.lean) fixes $L = 1$, $M = 2$, $d = 1/2$, $\tau(t) = 2$, $T = 1$, $\alpha = 3$, $\beta = 1$, and scales a transported $C^2$ bump wave inside $(0, 1)$ so $z(t, 1) = 0$ on $[0, 1]$ and $\lVert z(1)\rVert_{L^2(0, 1)} = \lVert z_0\rVert_{L^2(0, 1)}$, refuting the unsquared bound for every $C_1 \in \mathbb{R}$.
- **Repaired formalization**: [`kdv_kato_initial_delay_weighted_le`](Papers/arxiv_2305_15532/KatoSmoothing.lean) and [`exists_kdv_kato_initial_delay_le`](Papers/arxiv_2305_15532/KatoSmoothing.lean).

### Parameter Dependence Notes

- **Kato smoothing constant (Proposition 2.4, Eq. (2.13))**: In [`kdv_kato_smoothing_le`](Papers/arxiv_2305_15532/KatoSmoothing.lean), the bounding constant is `kdvKatoConst α β d (τ 0) L T`, which depends also on $\beta$, $d$, and $\tau(0)$ (in addition to $\alpha$, $L$, and $T$) via the energy-trace bound.

## Source & Attribution

- **Title**: *On the boundary stabilization of the KdV-KdV system with time-dependent delay*
- **Author(s)**: Roberto de A. Capistrano-Filho, Boumediène Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo Muñoz
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2305.15532 (`arXiv:2305.15532v1`, submitted `2023-05-24`); DOI: https://doi.org/10.1016/j.nonrwa.2024.104122; *Nonlinear Analysis: Real World Applications* / Elsevier Mathematics Journals
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory formalizes the mathematical definitions, well-posedness theory, a priori and Kato smoothing estimates, local nonlinear Banach fixed-point theory, global linear exponential stabilization, and decay-rate optimization of the coupled Boussinesq KdV--KdV boundary-delay system from `arXiv:2305.15532v1` (`KdV-KdV-Boundary-time-dep-delay.tex`).

**Axiom usage (disclosed upfront)**:
- **Foundational analytic, algebraic, and counterexample results** (`Spaces.lean`, `Defs.lean`, `DecayOptimization.lean`, `IntervalEstimates.lean`, `BilinearEstimate.lean`, `ResolventMaximality.lean`, `Discrepancies.lean`, and [`EvolutionFamily.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Semigroups/EvolutionFamily.lean)) are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). This includes Claim 1 (maximality of $A(t)$), the sharp 1D Dirichlet Wirtinger inequality on $H^1_0(0, L)$, the 1D Gagliardo--Nirenberg inequalities, Proposition 2.6 (the Bourgain-space $T^{1/4}$ bilinear estimate), Claims 2--3, Proposition 3.1 (decay-rate optimization), and all four Section 2.1 classical-PDE counterexamples.
- **Nonautonomous hyperbolic evolution-family generation** (`CauchyWellPosedness.lean`, `LinearTraces.lean`, `KatoSmoothing.lean`, `InhomogeneousSource.lean`, `NonlinearContraction.lean`, and `LyapunovDecay.lean`) proves Kato's density, Lumer--Phillips m-dissipativity, variable-norm stability, and $W^{2,\infty}$ generator variation bounds under standard Lean axioms, and invokes the external peer-reviewed published evolution-family existence theorem [`LinearEvolution.kato_constantDomain_evolutionFamily`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Semigroups/KatoHyperbolic.lean) (T. Kato 1970, *J. Fac. Sci. Univ. Tokyo Sect. I* 17, 241--258, Thms. 5.1 & 6.1; T. Kato 1973, *J. Math. Soc. Japan* 25(4), 648--666, Thms. I & II; A. Pazy 1983, *Semigroups of Linear Operators and Applications to Partial Differential Equations*, Springer, Ch. 5, §§5.3--5.4) via `KatoHyperbolic.lean`.

**Scope notes and generalizations beyond the preprint text**:
- **Zero delay feedback ($\beta = 0$)**: Whereas the naive time-dependent weight $|\beta| \tau(t)$ vanishes when $\beta = 0$, the formalization introduces the equivalent non-degenerate weight `effGain α β` (`> 0` for all real $\alpha, \beta$ satisfying `(2α - |β|)(1 - d) > |β|`) so Theorems 1.1 and 2.2, Proposition 2.4, Theorem 2.5, and Theorem 2.7 all hold uniformly including $\beta = 0$.
- **Relaxed parameter bounds in Section 4.1(5)--(6)**: `DecayOptimization.lean` and `LyapunovDecay.lean` prove negative (semi)definiteness of $\Psi_{\mu_1, \mu_2}$ and global exponential stabilization at `optimalDecayRate` without the preprint's side remark requiring $|\alpha| < 1$ (`KdV-KdV-Boundary-time-dep-delay.tex` line 1149) and without requiring $\mu_2 < 1$ on the companion curve (using `(1 - μ₁ * L) * E(t) ≤ V(t)`).
- **Trace interval in Eq. (2.14)**: In Proposition 2.4(4), `kdv_kato_initial_spatial_le` uses `‖kdvLinearTraceZ1L hL hτ hgain hT u₀‖ ^ 2` over `(0, T)` as derived in the paper's proof (`KdV-KdV-Boundary-time-dep-delay.tex` line 633) rather than the `(0, 1)` interval written in the display on line 580.
- **Section 2.1 statement discrepancies**: Four minor statement discrepancies in Propositions 2.3 and 2.4 are repaired in `LinearTraces.lean` / `KatoSmoothing.lean` and witnessed by compiling classical-PDE counterexamples in `Discrepancies.lean` (see [Formalization Notes](#formalization-notes)).

---

## Module & Source Mapping

### Supporting Library Modules (`PaperLib/Analysis/Semigroups/`)

| Module | Contents & Key Declarations | Reference |
| :--- | :--- | :--- |
| [EvolutionFamily.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Semigroups/EvolutionFamily.lean) | `LinearEvolution.GraphSpace`, `IsKatoStableFamily`, `isKatoStableFamily_of_variable_norm`, `HasLipschitzGeneratorDeriv`, `duhamelEvolution`, `IsKatoEvolutionFamily`, `IsNonautClassicalSolutionOn`, uniqueness & Duhamel well-posedness under standard Lean axioms | Kato (1970, 1973); Pazy (1983, Ch. 5) |
| [KatoHyperbolic.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Semigroups/KatoHyperbolic.lean) | `kato_constantDomain_evolutionFamily` (external `megatheorem`), `exists_unique_katoEvolutionFamily`, `exists_unique_homNonautClassicalSolutionOn`, `IsGlobalKatoEvolutionFamily`, `exists_global_katoEvolutionFamily` | Kato (1970 Thms. 5.1, 6.1; 1973 Thms. I, II); Pazy (1983) |

### Paper Modules (`Papers/arxiv_2305_15532/`, `namespace Papers.arxiv_2305_15532`)

| Paper Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Root export umbrella | [arxiv_2305_15532.lean](Papers/arxiv_2305_15532/) | Re-exports all 13 paper modules |
| §1.2--1.3, §2.1 Spaces $X_0, H, \mathcal{B}$, $H^1$--$H^3$, inner product (Eq. (2.3)), energy (Eq. (1.8)) | [Spaces.lean](Papers/arxiv_2305_15532/Spaces.lean) | `SpatialL2`, `DelayL2`, `PairL2`, `PhaseSpace`, `kineticEnergy`, `delayInner`, `totalEnergy`, `WeightedPhaseSpace`, `SpatialH1`, `SpatialH01Submodule`, `SpatialH2`, `SpatialH3`, `DelayH1`, `BourgainSpace`, trace/derivative operators `h3Deriv1L2L`, `h3Deriv3L2L`, `h3DerivTraceL`, `delayTrace0`, `delayTrace1` |
| §1.3, §2.1, §3 Predicates (Eqs. (1.5)--(1.6)), matrices $\Phi_{\alpha,\beta}, \Psi_{\mu_1,\mu_2}$, operators $A(t), \hat{A}$ (Eqs. (2.4)--(2.5)) | [Defs.lean](Papers/arxiv_2305_15532/Defs.lean) | `IsAdmissibleDelay`, `IsFeedbackGain`, `phiMatrixAt`, `phiMatrix`, `quadForm2`, `phiGap`, `psiMatrix`, `exists_mu_quadForm2_psiMatrix_nonpos`, `kappaRate`, `kdvDelayDomain`, `kdvDelayOp`, `kdvDampedOp` |
| §1.2, §2.1--2.2, §3 $H^3$/$H^1$ integration by parts, Morawetz & delay multipliers, sharp Wirtinger inequality | [IntervalEstimates.lean](Papers/arxiv_2305_15532/IntervalEstimates.lean) | `inner_kdvLinear_symm_eq`, `integral_h3_sq_mul_deriv_eq_zero`, `coordMulL2L`, `inner_kdvLinear_coordMul_eq`, `oneSubRhoMulL`, `inner_delayTransportMulL_self`, `inner_delayTransportMulL_oneSubRho`, `norm_sq_value_le_wirtinger`, `exists_mem_spatialH01_wirtinger_eq` |
| §1.2 Uncontrolled identity; §2.2 Proposition 2.6 | [BilinearEstimate.lean](Papers/arxiv_2305_15532/BilinearEstimate.lean) | `inner_kdvUncontrolled_eq`, `abs_intervalRepresentativeL_le`, `abs_intervalRepresentativeL_le_of_mem_h01`, `kdvNonlinSpatial`, `kdvNonlinBochnerL1`, `kdvBilinearConst`, `norm_kdvNonlinBochnerL1_sub_le`, `continuous_kdvNonlinBochnerL1` |
| §2.1 Claim 1 | [ResolventMaximality.lean](Papers/arxiv_2305_15532/ResolventMaximality.lean) | `surjective_sub_kdvDampedOp`, `delayResolventGain`, `delayResolventGain_lt_one`, `effectiveDamping_pos`, `exists_delayH1_resolvent`, `surjective_sub_kdvDelayOp` |
| §2.1 Theorems 2.1 & 2.2 (Global Linear Cauchy Problem, Eq. (2.1)) | [CauchyWellPosedness.lean](Papers/arxiv_2305_15532/CauchyWellPosedness.lean) | `kato_cauchy_wellPosed`, `dense_kdvDelayDomain`, `kdvDelayOpFamily`, `exists_semigroup_kdvDelayOp`, `exists_isKatoStableFamily_kdvDelayOpFamily`, `hasLipschitzGeneratorDeriv_kdvDelayOpFamily`, `kdvEvolutionFamily`, `kdvLinearMildSol`, `IsKdvGlobalClassicalSolution`, `kdv_linear_cauchy_wellPosed` |
| §2.1 `GraphSpace` Sobolev lift & Proposition 2.3 (Eq. (2.10)) | [LinearTraces.lean](Papers/arxiv_2305_15532/LinearTraces.lean) | `graphSpatialEtaL`, `graphSpatialOmegaL`, `graphDelayZetaL`, `graphEtaDerivTraceL`, `graphDelayTrace1L`, `hasDerivWithinAt_totalEnergy_classical`, `antitoneOn_totalEnergy_kdvLinearMildSol`, `classical_effEnergy_trace_bound`, `classical_morawetz_kato_bound` |
| §2.1 Proposition 2.4 (Eqs. (2.11)--(2.15)) | [KatoSmoothing.lean](Papers/arxiv_2305_15532/KatoSmoothing.lean) | `kdvLinearDelayContL`, `kdvLinearBourgainL`, `kdvLinearTraceEtaXL`, `kdvLinearTraceZ1L`, `kdv_kato_energy_le`, `kdv_kato_trace_le_totalEnergy`, `kdv_kato_trace_le`, `kdv_kato_smoothing_le`, `kdv_kato_initial_spatial_le`, `kdv_kato_initial_delay_weighted_le`, `exists_kdv_kato_initial_delay_le` |
| §2.1 Theorem 2.5 (Eqs. (2.18)--(2.19)) | [InhomogeneousSource.lean](Papers/arxiv_2305_15532/InhomogeneousSource.lean) | `kdvSourceMildSol`, `kdvSourceConst`, `kdvSourceBourgainSol`, `kdvSourceTraces`, `kdv_inhomogeneous_wellPosed` |
| §2.2 Theorem 2.7 | [NonlinearContraction.lean](Papers/arxiv_2305_15532/NonlinearContraction.lean) | `kdvPicardMap`, `kdvPicardMildSol`, `norm_kdvPicardMap_le`, `norm_kdvPicardMap_sub_le`, `kdv_nonlinear_contraction_wellPosed` |
| §3.2 Proposition 3.1, Claims 2--3, §4.1(5), Figure 1 | [DecayOptimization.lean](Papers/arxiv_2305_15532/DecayOptimization.lean) | `mu1UpperBound`, `mu2Companion`, `quadForm2_psiMatrix_mu2Companion_nonpos`, `spatialDecayBranch`, `delayDecayBranch`, `combinedDecayRate`, `strictMonoOn_spatialDecayBranch`, `strictAntiOn_delayDecayBranch`, `existsUnique_eq_decayBranches`, `optimalMu1`, `optimalDecayRate`, `isMaxOn_combinedDecayRate_Icc`, `isAdmissibleDelay_fig1`, `optimalDecayRate_fig1_pos` |
| §1.3 Theorem 1.1, §3.1 Lyapunov proofs, §4.1(6) | [LyapunovDecay.lean](Papers/arxiv_2305_15532/LyapunovDecay.lean) | `lyapunovV1`, `lyapunovV2`, `lyapunovFunctional`, `lyapunovPrefactor`, `lyapunovFunctional_bounds`, `hasDerivWithinAt_lyapunovV1_on_classical`, `hasDerivWithinAt_lyapunovV2_on_classical`, `lyapunovFunctional_le_exp_neg_of_psiMatrix_nonpos`, `kdv_linear_exponential_stabilization`, `totalEnergy_le_exp_neg_optimalDecayRate`, `totalEnergy_le_exp_neg_fig1` |
| §2.1 Counterexamples for Eqs. (2.10), (2.11), (2.12), (2.15) | [Discrepancies.lean](Papers/arxiv_2305_15532/Discrepancies.lean) | `not_hasDerivWithinAt_totalEnergy_phiMatrix_of_const_delay`, `exists_classical_delay_norm_sq_gt_linear_observability`, `exists_classical_trace_integral_gt_unweighted_norm_sq`, `exists_classical_unweighted_norm_sq_gt_initial` |

---

## Verification

On the frozen commit containing all files above:
- `lake build` succeeds with zero errors, zero warnings, and zero `sorry`.
- `lake exe runLinter --no-build` and `lake exe module-system Papers.arxiv_2305_15532` pass.
- `lake exe axioms --module Papers.arxiv_2305_15532` confirms that all declarations depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus the single registered megatheorem `LinearEvolution.kato_constantDomain_evolutionFamily`.
