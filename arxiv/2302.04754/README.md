# Stochastic Switching of Delayed Feedback Suppresses Oscillations in Genetic Regulatory Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, derivations, and stability results of
**Bhargav R. Karamched** and **Christopher E. Miles**, *"Stochastic switching of delayed feedback
suppresses oscillations in genetic regulatory systems"*, `arXiv:2302.04754v2`.

## Formalization Notes

This document records minor statement discrepancies and typographical notes encountered while
formalizing Bhargav R. Karamched and Christopher E. Miles, *"Stochastic switching of delayed
feedback suppresses oscillations in genetic regulatory systems"*, `arXiv:2302.04754v2`
(`main.tex`).

### 1. Gain Threshold $w f'(y^*) > \gamma$ for Single-Delay Hopf Bifurcation (`main.tex:137`)

- **Source location**: Section 2.1, `main.tex:137`, following Eq. (2.4) (`main.tex:130-136`).
- **Source statement**: After deriving the single-delay Hopf conditions Eq. (2.4)
  ($\omega = w f'(y^*) \sin(\omega \tau)$ and $-\gamma = w f'(y^*) \cos(\omega \tau)$), the prose
  states: *"On the other hand, for $\tau > 0$, there exist $(\omega_c, \tau_c)$ satisfying
  conditions (4)."*
- **Formalization note**: Squaring and adding the first two equations of Eq. (2.4) gives
  $\omega^2 + \gamma^2 = (w f'(y^*))^2$ (`IsSingleDelayHopf.sq_add_sq_eq`). Consequently, a
  positive Hopf frequency $\omega_c > 0$ (and critical delay $\tau_c > 0$) exists if and only if
  $|w f'(y^*)| > \gamma$ (i.e., $w f'(y^*) > \gamma$ for positive parameters; see
  `exists_pos_isSingleDelayHopf_iff`). When $|w f'(y^*)| \le \gamma$, no positive frequency
  $\omega > 0$ can satisfy Eq. (2.4) for any delay $\tau > 0$ (verified by
  `not_exists_pos_isSingleDelayHopf_of_le`), and when $|w f'(y^*)| < \gamma$ every eigenvalue has
  $\mathrm{Re}(\lambda) < 0$ for all $\tau \ge 0$ (`singleDelayEigenvalue_re_neg_of_lt_gain`) in
  `Papers/arxiv_2302_04754/SingleDelay.lean`. (For the parameter regime studied in the paper,
  $w f'(y^*) > \gamma$ holds.)

### 2. Transposition of $\alpha$ and $\beta$ in the Two-Delay Hopf Equations Eq. (4.3) (`main.tex:335-337`)

- **Source location**: Section 4.1, Eq. (4.3) (`main.tex:333-339`), immediately
  following the two-delay auxiliary equation (`main.tex:330`).
- **Source statement**: The auxiliary characteristic equation at `main.tex:330` (consistent with
  the stationary distribution $|\phi\rangle = \frac{1}{\alpha + \beta} (\beta, \alpha)^T$ at
  `main.tex:298-302`, the effective delay equation Eq. (4.2) at `main.tex:311`, and the
  linearization at `main.tex:318`) assigns weight $\frac{w \beta}{\alpha + \beta}$ to the
  $\tau_1$ term and weight $\frac{w \alpha}{\alpha + \beta}$ to the $\tau_2$ term:
  $$\lambda = -\gamma - \frac{w \beta}{\alpha + \beta} f'(y^*) e^{-\lambda \tau_1}
    - \frac{w \alpha}{\alpha + \beta} f'(y^*) e^{-\lambda \tau_2}.$$
  However, upon substituting $\lambda = i \omega$, Eq. (4.3) (`main.tex:335-337`) is printed
  with $\alpha$ and $\beta$ swapped:
  $$\omega = w \frac{\alpha}{\alpha + \beta} f'(y^*) \sin(\omega \tau_1)
    + w \frac{\beta}{\alpha + \beta} f'(y^*) \sin(\omega \tau_2),$$
  $$-\gamma = w \frac{\alpha}{\alpha + \beta} f'(y^*) \cos(\omega \tau_1)
    + w \frac{\beta}{\alpha + \beta} f'(y^*) \cos(\omega \tau_2).$$
- **Formalization note**: In `Papers/arxiv_2302_04754/TwoDelayStabilization.lean`,
  `IsTwoDelayHopf` formalizes the exact imaginary-axis specialization of `main.tex:330`
  (`isTwoDelayEigenvalue_I_mul_iff_isTwoDelayHopf`), while `IsTwoDelayHopfPrinted` formalizes the
  printed formula in `main.tex:335-336`. When $\alpha = \beta$ (as in Figure 4, `main.tex:324`,
  where $\alpha = 1, \beta = 1$), the two predicates are equivalent
  (`isTwoDelayHopf_iff_printed_of_symm`). For asymmetric rates $\alpha \neq \beta$ and distinct
  delays $\tau_1 \neq \tau_2$, `exists_isTwoDelayEigenvalue_I_not_printed` provides an explicit
  positive parameter tuple ($\gamma = 2, a = 3, \alpha = 2, \beta = 1, \tau_1 = \pi / 2,
  \tau_2 = \pi, \omega = 1$) where $\lambda = i \omega$ is an exact root of `main.tex:330` but does
  not satisfy `IsTwoDelayHopfPrinted`.

### 3. Minor Typographical Exponent in Section 4 (`main.tex:290, 292`) and Scalar $w$ in Expected Hill Display (`main.tex:207`)

- **Source location**: Section 3 (`main.tex:207`) and the unnumbered two-state Chapman-Kolmogorov
  display in Section 4 (`main.tex:290, 292`).
- **Formalization note**: In `arXiv:2302.04754v2`, the authors corrected the exponent $K^m$ to
  $K^n$ (and replaced $x(t - \tau_i)$ by the certainty-equivalent delayed variable $\chi_i$) in
  Eq. (3.3) (`main.tex:201`), while the unnumbered two-state Chapman-Kolmogorov equations in
  Section 4 (`main.tex:290, 292`) still print exponent $m$ in $\frac{\chi_1^m}{K^m + \chi_1^m}$
  and $\frac{\chi_2^m}{K^m + \chi_2^m}$ instead of the Hill cooperativity exponent $n$ used in
  Eq. (3.2) (`main.tex:195`), $\mathbb{L}_i$ (`main.tex:247`), the two-state Smoluchowski
  equation (`main.tex:305-306`), and Eq. (4.2) (`main.tex:311`). In addition, the new
  defining display at `main.tex:207` prints
  $\mathbb{E}\!\left(\frac{w\xi^n}{K^n + \xi^n}\right) \equiv \frac{\chi_i^n}{K^n + \chi_i^n}$
  with $w$ inside the expectation on the left-hand side and omitted on the right-hand side, whereas
  Eq. (3.3) (`main.tex:201`) factors $w$ outside as $w \frac{\chi_i^n}{K^n + \chi_i^n}$. The
  formalization consistently uses the Hill exponent $n$ via `hillFunction K n` and defines $\chi_i$
  via $\mathbb{E}\!\left(\frac{\xi^n}{K^n + \xi^n}\right) = \frac{\chi_i^n}{K^n + \chi_i^n}$
  (`existsUnique_certaintyEquivalent_delay_of_density`).

### 4. Simulation Parameter Value $K = 9.5$ vs. $\tau_c \approx 0.9$ (`main.tex:139`)

- **Source location**: Section 2.1, `main.tex:139` (and Figures 1b, 3, 4, and 5a).
- **Source statement**: *"In the simulations shown, the parameters chosen are $I=10$, $K=9.5$,
  $\gamma=1$, $n=4$, and $w=9.5$. These will be used elsewhere throughout the manuscript unless
  noted otherwise. For these parameter values, $\tau_c \approx 0.9$. The two delays in Fig. 1
  correspond to values of $\tau$ above and below this bifurcation, $\tau = 0.6$ and $\tau = 1.2$
  respectively."*
- **Formalization note**: For the literally printed values $I = 10$, $K = 9.5 = 19/2$, $\gamma = 1$,
  $n = 4$, and $w = 9.5 = 19/2$, the unique nonnegative equilibrium $y^*$ of Eq. (2.2)
  satisfies $7.42 < y^* < 7.43$ ($y^* \approx 7.4217$) and the linearized feedback gain
  $a = w f'(y^*)$ satisfies $1 < a < 1.017 < 16/9$ ($a \approx 1.0125$), which yields a critical
  Hopf delay $\tau_c > 12$ ($\tau_c \approx 18.85$, not $\approx 0.9$; in particular $\tau = 1.2$
  and the Figure 4 star $(\tau_1, \tau_2) = (1, 3)$ are strictly below $\tau_c$ at $K = 9.5$).
  This lower bound $\tau_c > 12$, together with full complex-plane two-delay stabilization for
  supercritical delays $\tau_1, \tau_2 > \tau_c$ at $K = 9.5$, is proved in
  `paper_benchmark_equilibrium_and_twoDelay_stabilization`
  (`Papers/arxiv_2302_04754/TwoDelayBenchmarks.lean`). By contrast, taking $K = 2$ (with the
  same $I = 10$, $\gamma = 1$, $n = 4$, $w = 9.5$) reproduces Figure 1b's steady state
  $2.699 < y^* < 2.700$ ($y^* \approx 2.6995$), linearized gain $5/2 < w f'(y^*) < 2.51$
  ($\approx 2.5045$), and single-delay threshold $\tau_c < 1$ ($\tau_c \approx 0.86 \approx 0.9$)
  matching Figures 1b and 4, as proved with full complex-plane spectral stability
  ($\mathrm{Re}(\lambda) < 0$ for all eigenvalues $\lambda \in \mathbb{C}$) in
  `fig4_K2_equilibrium_and_star_hopf_free` (and at the illustrative linearized gain $a = 5/2$ in
  `fig4_star_supercritical_and_hopf_free`, via `twoDelayEigenvalue_re_neg_at_one_three`).

### 5. Piecewise-Deterministic Regularity of Switched DDE Trajectories (`main.tex:146-154`)

- **Source location**: Section 2.2, Eq. (2.7) (`main.tex:146-154`).
- **Formalization note**: Because the delay $\tau(t)$ switches piecewise-constantly as a
  continuous-time Markov chain, non-constant trajectories $y(t)$ of a stochastic hybrid /
  piecewise-deterministic Markov process have corners (different left and right derivatives) at
  jump instants of $\tau(t)$. Accordingly, `IsSwitchedDDESolution G τ y` requires $y$ to be
  globally continuous (`Continuous y`) and to satisfy $\frac{\mathrm{d}y}{\mathrm{d}t}(t) =
  G(y(t), y(t - \tau(t)))$ at every continuity point `ContinuousAt τ t` (between switching times).
  At any right-constant jump time $t_0$ of $\tau$, continuous right-differentiability
  `HasDerivWithinAt y (G (y t₀) (y (t₀ - τ t₀))) (Set.Ici t₀) t₀` follows automatically when $G$
  is continuous (`hasDerivWithinAt_Ici_of_isSwitchedDDESolution`), and a non-constant corner
  solution is constructed in `exists_isSwitchedDDESolution_piecewise_nontrivial`.

## Source & Attribution

- **Title**: *Stochastic switching of delayed feedback suppresses oscillations in genetic regulatory systems*
- **Author(s)**: Bhargav R. Karamched, Christopher E. Miles
- **Copyright**: Copyright © 2023 Bhargav R. Karamched, Christopher E. Miles (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.04754 (`arXiv:2302.04754v2`); DOI: https://doi.org/10.1098/rsif.2023.0059; Journal of the Royal Society Interface, 20:20230059, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical scope**: Every analytical definition, equation, certainty-equivalent identification
  of $\chi_i$, quasi-steady-state projection step, characteristic equation, Hopf bifurcation
  condition, non-reducibility claim, and stabilization mechanism in Sections 2–5
  (`main.tex:94-365`) is formalized.
- **Numerical simulation plots**: The stochastic trajectory realizations and power-spectrum
  heatmaps in Figures 1b, 2b, 3, 4 (numerical heatmap), and 5 (`main.tex:97-102, 158-178,
  321-326, 345-350`) are empirical numerical illustrations; the analytical Hopf boundaries, full
  complex-plane stability ($\mathrm{Re}(\lambda) < 0$ for all eigenvalues $\lambda \in \mathbb{C}$)
  and Hopf-freedom at the Figure 4 starred point $(\tau_1, \tau_2) = (1, 3)$ at both the
  illustrative linearized gain $a = 5/2$ and the exact $K = 2$ Hill equilibrium matching Figures 1b
  and 4 ($y^* \approx 2.70$, $\tau_c \approx 0.86 \approx 0.9$), and the full complex-plane
  stabilization for the literally printed parameters $I = 10, K = 9.5, \gamma = 1, n = 4, w = 9.5$
  ($y^* \approx 7.42$, $\tau_c > 12$; see `## Formalization Notes`) are proved in
  `TwoDelayBenchmarks.lean`.

## Module Structure

1. **`Papers/arxiv_2302_04754/SingleDelay.lean`** (Section 2, `main.tex:94-180`, and Section 3 Hill
   injectivity, `main.tex:205-209`):
   - Hill feedback function $f(y) = \frac{y^n}{K^n + y^n}$ (`hillFunction`, `hillFunctionDeriv`),
     derivative formula (`hasDerivAt_hillFunction`), strict monotonicity on $[0, \infty)$
     (`strictMonoOn_hillFunction`), asymptotic saturation (`tendsto_hillFunction_atTop`),
     injectivity on $[0, \infty)$ (`injOn_hillFunction`), and unique inversion on $[0, 1)$
     (`existsUnique_hillFunction_eq_of_mem_Ico`).
   - Single-delay negative feedback equation (Eq. (2.1), `dnfDrift`, `IsDNFSolution`),
     equilibrium condition $\gamma y^* + w f(y^*) = I$ (Eq. (2.2),
     `IsDNFEquilibrium`), and existence/uniqueness of the positive steady state
     (`existsUnique_isDNFEquilibrium_hillFunction`).
   - Linearization around $y^*$ (`linearizedDNFDrift`, `hasDerivAt_dnfDrift_linearization`,
     `IsLinearizedDNFSolution`, `IsComplexLinearizedDNFSolution`), equivalence of exponential modes
     $u(t) = K e^{\lambda t}$ ($K \neq 0$) to Eq. (2.3) (`IsSingleDelayEigenvalue`,
     `isComplexLinearizedDNFSolution_exp_iff`), and complex conjugate symmetry
     (`isSingleDelayEigenvalue_conj`).
   - Single-delay Hopf bifurcation conditions (Eq. (2.4), `IsSingleDelayHopf`,
     `isSingleDelayEigenvalue_I_mul_iff_isSingleDelayHopf`, `IsSingleDelayHopf.neg_div_eq_tan`),
     absence of Hopf bifurcation at zero delay (`not_isSingleDelayHopf_zero_delay`,
     `isSingleDelayEigenvalue_zero_delay_re_neg`), sub-gain stability
     (`singleDelayEigenvalue_re_neg_of_lt_gain`), necessary and sufficient gain condition
     $w f'(y^*) > \gamma$ for $(\omega_c, \tau_c)$ (`exists_pos_isSingleDelayHopf_iff`,
     `singleDelayHopfFreq`, `singleDelayHopfDelay`), minimality of $\tau_c$
     (`singleDelayHopfDelay_le_of_isSingleDelayHopf`), subcritical left-half-plane stability for
     $0 \le \tau < \tau_c$ (`singleDelayEigenvalue_re_neg_of_lt_hopfDelay`), and supercritical
     instability $\mathrm{Re}(\lambda) > 0$ for **every** $\tau > \tau_c$
     (`exists_isSingleDelayEigenvalue_re_pos_of_gt_hopfDelay`,
     `exists_supercritical_isSingleDelayEigenvalue_re_pos`).
   - Continuous-time Markov switching equations (Eq. (2.7), `IsSwitchedDDESolution`,
     `isSwitchedDDESolution_const_iff`, `hasDerivWithinAt_Ici_of_isSwitchedDDESolution`;
     Eq. (2.8), `masterRHS`, `IsMasterSolution`, `sum_masterRHS_eq_zero`;
     Eq. (2.9), `twoStatePropensity`, `masterRHS_twoState_zero`,
     `masterRHS_twoState_eq_of_sum_eq_one`), plus non-degenerate joint-hypothesis witnesses
     (`exists_isMasterSolution_twoState_nontrivial`,
     `exists_isDNFSolution_and_switched_hillFunction`,
     `exists_isSwitchedDDESolution_piecewise_nontrivial`).

2. **`Papers/arxiv_2302_04754/FastSwitching.lean`** (Section 3, `main.tex:181-285`):
   - Microscopic delayed master equation (Eq. (3.1), `delayedMasterFeedback`,
     `delayedMasterRHS`) and factorization under two-time statistical independence
     (`delayedMasterFeedback_indep_eq`, `delayedMasterRHS_indep_eq`).
   - Chapman-Kolmogorov equations from the van Kampen expansion (Eq. (3.2),
     `chapmanKolmogorovIntegralRHS`, and Eq. (3.3), `chapmanKolmogorovMeanRHS`), unique
     identification of the certainty-equivalent delayed variables $\chi_i \ge 0$
     (`existsUnique_certaintyEquivalent_delay_of_density`,
     `existsUnique_chi_chapmanKolmogorovIntegralRHS_eq_meanRHS`), and reduction of Eq. (3.2)
     to Eq. (3.3) (`chapmanKolmogorovIntegralRHS_eq_chapmanKolmogorovMeanRHS`).
   - Matrix-vector fast-switching PDE formulation (Eq. (3.4), `switchingRateMatrix`,
     `isMetzler_switchingRateMatrix`, `smoluchowskiFluxOp`, `smoluchowskiVectorOp`,
     `IsFastSwitchingCKSystem`).
   - Co-kernel vector $\langle \psi | = (1, 1, \dots, 1)$ (`cokernelOnes`,
     `vecMul_cokernelOnes_switchingRateMatrix`), normalized stationary kernel vector
     $|\phi\rangle$ (`IsNormalizedStationaryVec`), and spatiotemporal projection decomposition
     $|p(x, \pmb{\chi}, t)\rangle = |w(x, \pmb{\chi}, t)\rangle + q(x, \pmb{\chi}, t) |\phi\rangle$
     (`cokernelComponent`, `orthogonalComponent`, `cokernelField`, `orthogonalField`,
     `cokernelOnes_dotProduct_orthogonalComponent`, `decomp_eq_orthogonalComponent_add`,
     `decomp_field_eq`).
   - Projected PDE evolution equations for $q(x, \pmb{\chi}, t)$ (Eq. (3.5),
     `hasDerivAt_cokernelComponent_eq_left`) and $|w(x, \pmb{\chi}, t)\rangle$ (Eq. (3.6),
     `complementProjector`, `hasDerivAt_orthogonalComponent_eq_mid`), explicit $\varepsilon \to 0^+$
     collapse of $|w_\varepsilon\rangle$ and leading-order closure $|w_0\rangle = 0$ derived directly
     from Eq. (3.6) (`tendsto_orthogonalField_eq_zero_of_ck`,
     `leadingOrder_orthogonalComponent_eq_zero_of_ck`, `leadingOrder_orthogonalComponent_eq_zero`),
     end-to-end asymptotic and exact derivations of the multivariate Smoluchowski equation (Eq. (3.7),
     `smoluchowskiEffectiveRHS`, `tendsto_deriv_cokernelField_sub_smoluchowski_zero`,
     `tendsto_deriv_cokernelField_smoluchowski`,
     `hasDerivAt_cokernelField_smoluchowski_of_orthogonalField_eq_zero`,
     `smoluchowskiEffectiveRHS_eq_sum`, `smoluchowskiEffectiveRHS_eq_flux`,
     `hasDerivAt_cokernelField_smoluchowski_sum_of_orthogonalField_eq_zero`), and non-degenerate
     joint-hypothesis witnesses (`exists_isFastSwitchingCKSystem_twoState_witness`,
     `exists_smoluchowski_limit_twoState_witness`).

3. **`Papers/arxiv_2302_04754/TwoDelayReduction.lean`** (Section 4, `main.tex:286-320`, `354`):
   - Two-state switching rate matrix and stationary distribution
     $|\phi\rangle = \frac{1}{\alpha + \beta} (\beta, \alpha)^T$ (`twoStateRateMatrix`,
     `twoStateStationary`, `isNormalizedStationaryVec_twoStateStationary`,
     `ker_twoStateRateMatrix_eq_span`, `twoState_leadingOrder_orthogonalComponent_eq_zero`,
     `twoState_tendsto_orthogonalComponent_eq_zero`, `twoStateStationary_smul_inv`).
   - Two-state Smoluchowski equation (`twoStateSmoluchowskiRHS`,
     `smoluchowskiEffectiveRHS_twoState_eq`) and effective two-delay kinetic equation
     (Eq. (4.2), `effectiveTwoDelayDrift`, `IsEffectiveTwoDelaySolution`,
     `twoStateSmoluchowskiRHS_eq_effectiveFlux`, `exists_isEffectiveTwoDelaySolution_fig4_witness`,
     `exists_smoluchowski_eps_limit_twoState_witness`).
   - Proof that the nonlinear effective two-delay equation cannot be replaced by any single
     effective delay even on globally differentiable nonnegative histories
     (`not_exists_single_effective_delay`, `not_exists_single_effective_delay_hillFunction`).
   - Invariance of the equilibrium $y^*$ (`effectiveTwoDelayDrift_const_eq_zero_iff_isDNFEquilibrium`,
     `isEffectiveTwoDelaySolution_const_iff_isDNFEquilibrium`) and first-order linearization
     (`hasDerivAt_effectiveTwoDelayDrift_linearization`).

4. **`Papers/arxiv_2302_04754/TwoDelayStabilization.lean`** (Section 4.1, `main.tex:317-342`, and
   Section 5, `main.tex:352-365`):
   - Linearized two-delay drift (`linearizedTwoDelayDrift`), complexified equation
     (`IsComplexLinearizedTwoDelaySolution`), two-delay characteristic equation
     (`IsTwoDelayEigenvalue`, `isComplexLinearizedTwoDelaySolution_exp_iff`,
     `isTwoDelayEigenvalue_same_delay_iff`, `isTwoDelayEigenvalue_conj`).
   - Two-delay Hopf bifurcation conditions (Eq. (4.3), `IsTwoDelayHopf`,
     `isTwoDelayEigenvalue_I_mul_iff_isTwoDelayHopf`, `IsTwoDelayHopf.neg_div_eq_ratio`) and
     comparison with the printed formula (`IsTwoDelayHopfPrinted`,
     `isTwoDelayHopf_iff_printed_of_symm`, `exists_isTwoDelayEigenvalue_I_not_printed`).
   - Phase-interference frequency reduction (`IsTwoDelayHopf.sq_add_sq_mul_eq`,
     `IsTwoDelayHopf.sq_add_sq_eq_of_symm`, `IsTwoDelayHopf.le_singleDelayHopfFreq`), stabilization
     on the ray $\tau_2 = 3 \tau_1$ (`twoDelayTripleRayThreshold`,
     `singleDelayHopfDelay_lt_twoDelayTripleRayThreshold`,
     `not_isTwoDelayHopf_triple_delay_of_le_threshold`), and full complex-plane spectral
     stabilization (`twoDelayEigenvalue_re_add_le_of_double_delay`,
     `twoDelayEigenvalue_re_neg_of_double_delay`,
     `exists_supercritical_delays_singleDelay_unstable_twoDelay_stable`,
     `twoDelayEigenvalue_re_neg_at_one_three`).

5. **`Papers/arxiv_2302_04754/TwoDelayBenchmarks.lean`** (Section 2.1, `main.tex:139`, and
   Section 4.1, `main.tex:321-326, 340-342`):
   - Figure 4 benchmark stabilization at $(\tau_1, \tau_2) = (1, 3)$ both at illustrative linearized
     gain $a = 5/2$ (`fig4_star_supercritical_and_hopf_free`) and at the exact $K = 2$ Hill
     equilibrium matching Figures 1b and 4 ($2.699 < y^* < 2.700$, $\tau_c < 1 < 3$, both
     individual subsystems unstable, every two-delay eigenvalue satisfying $\mathrm{Re}(\lambda) < 0$
     and no positive Hopf frequencies; `fig4_K2_equilibrium_and_star_hopf_free`).
   - Full complex-plane stabilization for the literally printed Hill parameters $I = 10$, $K = 9.5$,
     $\gamma = 1$, $n = 4$, $w = 9.5$ ($7.42 < y^* < 7.43$, $1 < w f'(y^*) < 16/9$, $\tau_c > 12$;
     `paper_benchmark_equilibrium_and_twoDelay_stabilization`).
