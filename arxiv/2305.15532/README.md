# On the Boundary Stabilization of the KdV--KdV System with Time-Dependent Delay

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Source Statement Discrepancies (`arXiv:2305.15532v3`)

The five items below record minor statement discrepancies identified while formalizing the compiled source of Capistrano-Filho, Chentouf, Gonzalez Martinez, and Muñoz, *On the boundary stabilization of the KdV-KdV system with time-dependent delay* (`KdV-KdV-Boundary-time-dep-delay.tex`, `arXiv:2305.15532v3`, 2023-05-24). Every counterexample is formalized and verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) along the unique global classical PDE trajectory (`IsKdvGlobalClassicalSolution`) satisfying all standing hypotheses of the paper ($0 < L < \sqrt{3}\pi$, `IsAdmissibleDelay M d τ`, `IsFeedbackGain α β d`, $\beta \neq 0$, and $u_0 \in D(A(0))$).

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

### 4. Proposition 2.4 (Eq. (2.14), `KdV-KdV-Boundary-time-dep-delay.tex`, lines 563--582)

- **Compiled statement**: Writes $\lVert(\eta_0, \omega_0)\rVert_{X_0}^2 \le \frac{1}{T}\lVert(\eta, \omega)\rVert_{L^2(0, T; X_0)}^2 + (2\alpha + |\beta|)\lVert \eta_x(\cdot, L)\rVert_{L^2(0, T)}^2 + |\beta|\lVert z(\cdot, 1)\rVert_{L^2(0, 1)}^2$, printing $L^2(0, 1)$ instead of $L^2(0, T)$ in the final term on line 580.
- **Actual behavior**: Multiplying the spatial equations by $(T - t)\eta$ and $(T - t)\omega$ and integrating over $(0, T) \times (0, L)$ (lines 621--635) integrates $z^2(t, 1)$ over $(0, T)$, not $(0, 1)$.
- **Repaired formalization**: [`kdv_kato_initial_spatial_le`](Papers/arxiv_2305_15532/KatoSmoothing.lean) uses `‖kdvLinearTraceZ1L hL hτ hgain hT u₀‖ ^ 2` over $(0, T)$ for all $T > 0$.

---

### 5. Proposition 2.4 (Eq. (2.15), `KdV-KdV-Boundary-time-dep-delay.tex`, lines 584--588)

- **Compiled statement**: Writes $\lVert z_0(-\tau(0)\cdot)\rVert_{L^2(0, 1)}^2 \le C_1(d, M)(\lVert z(T, \cdot)\rVert_{L^2(0, 1)} + \lVert z(\cdot, 1)\rVert_{L^2(0, T)}^2)$, where $\lVert z(T, \cdot)\rVert_{L^2(0, 1)}$ lacks the square exponent (although line 640 of the proof derives $\tau(T)\int_0^1 z^2(T, \rho)\,d\rho$) and $C_1$ omits dependence on $1/\tau(0)$ and $\sup_{[0, T]} |\dot\tau|$ when dividing out $\tau_0$ from line 638.
- **Actual behavior**: With unsquared $\lVert z(T, \cdot)\rVert_{L^2(0, 1)}$, scaling a classical solution violates the inequality for every fixed constant $C_1 \in \mathbb{R}$. The true inequality squares $\lVert z(T, \cdot)\rVert_{L^2(0, 1)}$ and includes dependence on $1/\tau(0)$ and $\sup_{[0, T]} |\dot\tau|$.
- **Lean counterexample**: [`exists_classical_delay_norm_sq_gt_linear_observability`](Papers/arxiv_2305_15532/Discrepancies.lean) fixes $L = 1$, $M = 2$, $d = 1/2$, $\tau(t) = 2$, $T = 1$, $\alpha = 3$, $\beta = 1$, and scales a transported $C^2$ bump wave inside $(0, 1)$ so $z(t, 1) = 0$ on $[0, 1]$ and $\lVert z(1)\rVert_{L^2(0, 1)} = \lVert z_0\rVert_{L^2(0, 1)}$, refuting the unsquared bound for every $C_1 \in \mathbb{R}$.
- **Repaired formalization**: [`kdv_kato_initial_delay_weighted_le`](Papers/arxiv_2305_15532/KatoSmoothing.lean) and [`exists_kdv_kato_initial_delay_le`](Papers/arxiv_2305_15532/KatoSmoothing.lean).

---

### Parameter Dependence and Hypothesis Clarifications

- **Kato smoothing constant (Proposition 2.4, Eq. (2.13), `KdV-KdV-Boundary-time-dep-delay.tex`, lines 550--561)**: In [`kdv_kato_smoothing_le`](Papers/arxiv_2305_15532/KatoSmoothing.lean), the bounding constant is `kdvKatoConst α β d (τ 0) L T`, which depends also on $\beta$, $d$, and $\tau(0)$ (in addition to $\alpha$, $L$, and $T$) via the energy-trace bound.
- **Generator variation in Theorem 2.1 (`KdV-KdV-Boundary-time-dep-delay.tex`, lines 296--305)**: [`kato_cauchy_wellPosed`](Papers/arxiv_2305_15532/CauchyWellPosedness.lean) uses `LinearEvolution.HasLipschitzGeneratorDeriv` (strong Lipschitz / $W^{1,\infty}$ variation of $t \mapsto A(t)z$ on $[0, T]$, matching Kato 1970 Thms. 5.1 & 6.1 and verified for `kdvDelayOpFamily` in `hasLipschitzGeneratorDeriv_kdvDelayOpFamily` from $\tau \in W^{2,\infty}([0, T])$) rather than $L^\infty_*([0, T], B(\mathcal{Z}, H))$.
- **Nonzero delay gain in decay optimization (Proposition 3.1, Claims 2--3, Section 4.1(5), `KdV-KdV-Boundary-time-dep-delay.tex`, lines 1038--1099, 1138--1209)**: [`DecayOptimization.lean`](Papers/arxiv_2305_15532/DecayOptimization.lean), [`totalEnergy_le_exp_neg_combinedDecayRate`](Papers/arxiv_2305_15532/LyapunovDecay.lean), and [`totalEnergy_le_exp_neg_optimalDecayRate`](Papers/arxiv_2305_15532/LyapunovDecay.lean) explicitly assume $\beta \neq 0$, which is implicit in the companion formula for $\mu_2$ dividing by $|\beta|(1 - d)$ and in strict monotonicity $g'(\mu_1) < 0$ (whose numerator carries $|\beta|$; when $\beta = 0$, $g(\mu_1) = (1 - d)/M$ is constant).
- **Zero delay feedback ($\beta = 0$)**: Whereas the naive time-dependent weight $|\beta| \tau(t)$ vanishes when $\beta = 0$, the formalization introduces the equivalent non-degenerate weight `effGain α β` (`> 0` for all real $\alpha, \beta$ satisfying `(2α - |β|)(1 - d) > |β|`) so Theorems 1.1 and 2.2, Proposition 2.4, Theorem 2.5, and Theorem 2.7 all hold uniformly including $\beta = 0$.
- **Branch denominator and relaxed parameter bounds in Theorem 1.1 and Section 4.1(5)--(6) (`KdV-KdV-Boundary-time-dep-delay.tex`, lines 262--276, 998, 1007, 1050, 1149, 1221)**: The display of Theorem 1.1 (line 270) and Section 3.1/4.1(6) (lines 1007, 1221) writes $L^2(1 + \mu_1)$ in the denominator of the spatial branch whereas the derivation (line 998) and Section 3.2 (line 1050) yield $L^2(1 + \mu_1 L)$; [`kdv_linear_exponential_stabilization`](Papers/arxiv_2305_15532/LyapunovDecay.lean) establishes the decay estimate under both expressions simultaneously. Moreover, `DecayOptimization.lean` and `LyapunovDecay.lean` prove negative (semi)definiteness of $\Psi_{\mu_1, \mu_2}$ and global exponential stabilization at `optimalDecayRate` without the preprint's side remark requiring $|\alpha| < 1$ (line 1149) and without requiring $\mu_2 < 1$ on the companion curve (using `(1 - μ₁ * L) * E(t) ≤ V(t)`).

## Source & Attribution

- **Title**: *On the boundary stabilization of the KdV-KdV system with time-dependent delay*
- **Author(s)**: Roberto de A. Capistrano-Filho, Boumediène Chentouf, Victor H. Gonzalez Martinez, Juan Ricardo Muñoz
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2305.15532 (`arXiv:2305.15532v3`, submitted `2023-05-24`); DOI: https://doi.org/10.1016/j.nonrwa.2024.104122; *Nonlinear Analysis: Real World Applications* / Elsevier Mathematics Journals
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory formalizes the mathematical definitions, well-posedness theory, a priori and Kato smoothing estimates, local nonlinear Banach fixed-point theory, global linear exponential stabilization, and decay-rate optimization of the coupled Boussinesq KdV--KdV boundary-delay system from `arXiv:2305.15532v3` (`KdV-KdV-Boundary-time-dep-delay.tex`).

**Axiom usage**:
- **All 13 paper modules and supporting `PaperLib` semigroup modules** are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero external megatheorem axioms. This covers Claim 1 (maximality of $A(t)$), Kato's nonautonomous hyperbolic evolution-family theorem [`LinearEvolution.kato_constantDomain_evolutionFamily`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Semigroups/KatoHyperbolic.lean) (T. Kato 1970, *J. Fac. Sci. Univ. Tokyo Sect. I* 17, 241--258, Thms. 5.1 & 6.1; T. Kato 1973, *J. Math. Soc. Japan* 25(4), 648--666, Thms. I & II; A. Pazy 1983, *Semigroups of Linear Operators and Applications to Partial Differential Equations*, Springer, Ch. 5, §§5.3--5.4), the sharp 1D Dirichlet Wirtinger inequality on $H^1_0(0, L)$, the 1D Gagliardo--Nirenberg inequalities, Proposition 2.6 (the Bourgain-space $T^{1/4}$ bilinear estimate), Claims 2--3, Proposition 3.1 (decay-rate optimization), and all four Section 2.1 classical-PDE counterexamples.

See [Formalization Notes](#formalization-notes) for all minor statement discrepancies, parameter-dependence notes, explicit hypothesis clarifications, and scope generalizations.

---

## Module & Source Mapping

### Supporting Library Modules (`PaperLib/Analysis/Semigroups/`)

| Module | Contents & Key Declarations | Reference |
| :--- | :--- | :--- |
| [EvolutionFamily.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Semigroups/EvolutionFamily.lean) | `LinearEvolution.GraphSpace`, `IsKatoStableFamily`, `isKatoStableFamily_of_variable_norm`, `HasLipschitzGeneratorDeriv`, `duhamelEvolution`, `IsKatoEvolutionFamily`, `IsNonautClassicalSolutionOn`, uniqueness & Duhamel well-posedness under standard Lean axioms | Kato (1970, 1973); Pazy (1983, Ch. 5) |
| [KatoHyperbolic.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Semigroups/KatoHyperbolic.lean) | `kato_constantDomain_evolutionFamily`, `exists_unique_katoEvolutionFamily`, `exists_unique_homNonautClassicalSolutionOn`, `IsGlobalKatoEvolutionFamily`, `exists_global_katoEvolutionFamily` (all proved under standard Lean axioms) | Kato (1970 Thms. 5.1, 6.1; 1973 Thms. I, II); Pazy (1983) |

### Paper Modules (`Papers/arxiv_2305_15532/`, `namespace Papers.arxiv_2305_15532`)

| Paper Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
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
- `lake exe axioms --root Papers` confirms that all declarations depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms.
