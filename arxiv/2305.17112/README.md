# Optimal Control for Sampling the Transition Path Process and Estimating Rates (`arXiv:2305.17112v1`)

Lean 4 formalization of Jiaxin Yuan, Amar Shah, Channing Bentz, and Maria Cameron,
*Optimal control for sampling the transition path process and estimating rates* (`arXiv:2305.17112v1`, 2023-05-26).

## Source & Attribution

- **Title**: *Optimal control for sampling the transition path process and estimating rates*
- **Author(s)**: Jiaxin Yuan, Amar Shah, Channing Bentz, Maria Cameron
- **Copyright**: Copyright © 2023 Jiaxin Yuan, Amar Shah, Channing Bentz, Maria Cameron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.17112 (`arXiv:2305.17112v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical theorem, corollary, identity, and appendix proof in `main_arXiv.tex` (`arXiv:2305.17112v1`) is formalized inside `namespace Papers.arxiv_2305_17112` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external `megatheorem` dependencies. Empirical numerical experiments, neural-network training tables, and Monte Carlo confidence-interval plots (Sections 5.2, 6.1, 6.3, 6.4, and Appendices E and G) are not theorems and are outside the formal scope; all analytical claims inside those sections (the neural-network boundary ansatz, importance-sampling reweighting, 10D rugged Mueller committor lift, exact 1D committor and parabola arclength in Appendix D, and FEM weak formulations in Appendix F) are formalized in full.

Five source-text discrepancies in `arXiv:2305.17112v1` (including the failure of the stopped-time Novikov admissibility condition in Appendix C Step 5 for all $N > 2\pi/\sqrt{3}$) are documented in [Formalization Notes](#formalization-notes), each paired with a formal counterexample and a verified repair proving all downstream results including Theorem 3.1.

## Module Overview

- [`Papers/arxiv_2305_17112.lean`](Papers/arxiv_2305_17112/) — Umbrella export of all modules below.
- [`Defs.lean`](Papers/arxiv_2305_17112/Defs.lean) — Core transition path theory operators (`itoGenerator`, `stationaryCurrent`, `adjointGenerator`, `timeReversedDrift`, `timeReversedGenerator`, `tppDrift`, `tppGenerator`, `tppAdjointGenerator`, `reactiveDensity`, `reactiveCurrent`), committor BVPs (`IsCommittorBVP`, `IsBackwardCommittorBVP`), and stochastic optimal control functionals (`controlledDrift`, `controlRunningCost`, `controlledHamiltonian`, `regExitCost`, `exitCostENN`, `regCommittor`, `regOptimalControl`, `optimalControl`, `expectedRegCost`, `expectedCostENN`).
- [`ReactiveCurrent.lean`](Papers/arxiv_2305_17112/ReactiveCurrent.lean) — Section 2.2 and Appendix B: matrix-vector divergence identity (`spatialDiv_matrix_mulVec`), divergence-free reactive current (`neg_spatialDiv_reactiveCurrent_eq_zero`), stationary invariance of `μ_AB` (`tppAdjointGenerator_reactiveDensity_eq_zero`), Doob $h$-transform generator identity (`tppGenerator_eq_doob_transform`), boundary flux conservation (`boundary_flux_conservation_of_bvp`), and the Ornstein–Uhlenbeck counterexample to the literal Eq. (20) operator (`erratum_eq20_literal_ne_zero_on_const_one`).
- [`TransitionRate.lean`](Papers/arxiv_2305_17112/TransitionRate.lean) — Sections 2.1, 4, 5.1, Appendix A, and Appendix D: ergodic transition rate identity `ν_{AB} = ρ_{AB} / E[τ_{AB}]` (`transitionRate_eq_reactiveProb_div_expectedCrossoverTime`), escape-rate identities (`escapeRate_eq_transitionRate_div_probA`, `expectedEscapeTime_eq_crossoverTime_mul_ratio`), signed parabola arclength (`parabolaArcLength_*`), exact 1D committor ODE solution (`exactCommittor1D_solves_ode`, `legollLelievre_exactCommittor1D_spec`), neural-network boundary ansatz (`boundaryAnsatz_*`), and importance-sampling reweighting (`importance_sampling_reweight`).
- [`OptimalControlRegularized.lean`](Papers/arxiv_2305_17112/OptimalControlRegularized.lean) — Appendix C Steps 1–5: regularized committor properties, Girsanov–Jensen lower bound (`girsanov_jensen_regCost_lower_bound`), HJB quadratic minimization (`controlledHamiltonian_eq_min_iff`, `sInf_controlledHamiltonian`), Cole–Hopf transformation (`cole_hopf_hjb`), exit-time HJB verification (`regOptimalCost_eq_sInf`), and finite-horizon Novikov admissibility (`finiteHorizon_novikov_of_bounded_control`).
- [`OptimalControl.lean`](Papers/arxiv_2305_17112/OptimalControl.lean) — Section 3.1 and Appendix C Step 6: `N → ∞` limit lower bound (`neg_log_committor_le_expectedCostENN`), Doob $h$-transform harmonicity of `1 / q⁺` (`tppGenerator_inv_committor`), `δ`-truncation Feynman–Kac attainment (`expectedCostENN_optimalControl_eq`), and **Theorem 3.1** (`theorem_3_1_optimalControl`).
- [`OverdampedLangevin.lean`](Papers/arxiv_2305_17112/OverdampedLangevin.lean) — Sections 2.1, 3.2, 4, 6.2, and Appendix F.1: overdamped Langevin dynamics in collective variables (**Corollary 3.1.1**: `overdampedCV_optimalControl_unique`, `controlledDrift_overdampedCV_optimal`), time-reversibility (`overdampedCV_backwardCommittor`), Dirichlet energy variational principle and rate overestimation (`dirichletEnergy_split_of_orthog`, `dirichletEnergy_le_of_orthog`), 10D rugged Mueller committor lift (`ruggedMueller_committor_lift`), and reversible FEM weak form (`reversible_fem_decomposition_weak_form`).
- [`UnderdampedLangevin.lean`](Papers/arxiv_2305_17112/UnderdampedLangevin.lean) — Sections 2.1, 3.3, and Appendix F.2: full Langevin dynamics (**Corollary 3.1.2**: `langevin_optimalControl_eq_on_range`, `controlledDrift_langevin_optimal`), momentum-reversal symmetry (`langevin_backwardCommittor_of_flipMom`), repaired general-mass reactive current (`reactiveCurrent_langevin`) and unit-mass counterexample (`erratum_rcur5_non_divergence_free`), and 1D hypoelliptic FEM symmetrization and weak form (`langevin_fem_symmetrization`, `langevin_fem_decomposition_weak_form`, `erratum_fem6_sign_flip`).
- [`WienerBridgeHelpers.lean`](Papers/arxiv_2305_17112/WienerBridgeHelpers.lean) — Bridge lemmas connecting localized multi-Brownian Itô processes on `MultiWienerSpace` with `ProbabilityTheory.firstExitTime` and `IsExitDiffusion`.
- [`WienerWitnessAndErrata.lean`](Papers/arxiv_2305_17112/WienerWitnessAndErrata.lean) — Unconditional stopped-time Novikov blowup counterexample on `MultiWienerSpace (Fin 1)` for every $N > 2\pi / \sqrt{3}$ (`erratum_step5_novikov_blowup`, `erratum_step5_novikov_not_integrable`).
- [`OptimalControlWitness.lean`](Papers/arxiv_2305_17112/OptimalControlWitness.lean) — Unconditional 3D Bessel realization of all parts of Theorem 3.1 on `MultiWienerSpace (Fin 3)` (`theorem_3_1_bessel3D_witness`), full Langevin transition rate specialization (`transitionRate_langevin_eq`), reversible FEM weak-form counterexample (`erratum_fem1_missing_grad`), and concrete 1D overdamped Langevin non-vacuity witness (`overdamped1D_bvp_and_reactiveCurrent_witness`).

## Formalization Notes

This file records discrepancies identified in the compiled LaTeX source
(`main_arXiv.tex`, `arXiv:2305.17112v1`) of
Jiaxin Yuan, Amar Shah, Channing Bentz, and Maria Cameron,
*Optimal control for sampling the transition path process and estimating rates* (2023).
Each entry below is accompanied by a formal counterexample and repaired statement proved under
standard Lean axioms inside `namespace Papers.arxiv_2305_17112`.

### 1. Omitted `· ∇f` factor in the time-reversed generator (Section 2.1, Eq. 20)

- **Source location**: `main_arXiv.tex:413` (`arXiv:2305.17112v1`).
- **Literal statement**:
  $$\mathcal{L}^\dagger f(x) = -b \cdot \nabla f + \frac{1}{\mu}\operatorname{div}(\sigma\sigma^\top \mu) + \frac{1}{2}\operatorname{tr}(\sigma\sigma^\top \nabla\nabla f).$$
- **Discrepancy**: The vector-valued second term $\frac{1}{\mu}\operatorname{div}(\sigma\sigma^\top \mu)$ is missing its inner product with $\nabla f$. Even in dimension $d = 1$ (where vector and scalar types coincide), the literal operator fails to annihilate constant functions on a time-reversible diffusion. For the 1D Ornstein–Uhlenbeck process $b(x) = -x$, $\sigma(x) = \sqrt{2}$, $\mu(x) = e^{-x^2/2}$, evaluating the literal expression on $f \equiv 1$ at $x = 1$ yields $-2 \neq 0$.
- **Formal counterexample**: `Papers.arxiv_2305_17112.erratum_eq20_literal_eval` and `Papers.arxiv_2305_17112.erratum_eq20_literal_ne_zero_on_const_one` (`ReactiveCurrent.lean`).
- **Repair**: Include the inner product $\frac{1}{\mu}\operatorname{div}(\sigma\sigma^\top \mu) \cdot \nabla f$, formalized as `Papers.arxiv_2305_17112.timeReversedGenerator` (`Defs.lean`). With this repair, the time-reversed generator annihilates constants (`ou_timeReversedGenerator_const_one`), agrees with $\mathcal{L}$ on reversible diffusions (`timeReversedGenerator_overdampedCV_eq`), and yields $-\nabla \cdot J_{AB} = 0$ (`neg_spatialDiv_reactiveCurrent_eq_zero`).

### 2. Stopped-time Novikov condition for the regularized optimal control (Theorem 3.1 / Appendix C Step 5)

- **Source location**: `main_arXiv.tex:699` and `main_arXiv.tex:2048-2063` (`\label{bvN}`–`\label{adm}`, `arXiv:2305.17112v1`).
- **Literal claim**: From the uniform bound $\|\sigma^\top v_N^*\| \le e^N \max \|\nabla q_N^+\| < \infty$ and $\tau_{AB} < \infty$ a.s., the proof concludes that the stopped-time Novikov expectation
  $$\mathbb{E}_{P,x}\left[\exp\left(\frac{1}{2}\int_0^{\tau_{AB}} \|\sigma^\top v_N^*(Y_s)\|^2\,ds\right)\right]$$
  is finite for large $N$, placing $v_N^*$ in the stopped-time Novikov admissible class $\mathcal{V}$.
- **Discrepancy**: Almost-sure finiteness of a bounded integrand over an unbounded stopping time $\tau_{AB}$ does not imply finite exponential moments. For 1D standard Brownian motion $X_t = x_0 + W_t$ on $D = (0, 1)$ with $A = (-\infty, 0]$, $B = [1, \infty)$, $\sigma \equiv 1$, and exact forward committor $q^+(x) = x$, the associated Feynman–Kac ODE in $y = q_N^+(x)$ reduces to the Euler–Cauchy equation $y^2 v''(y) + v(y) = 0$ with indicial roots $\frac{1}{2} \pm i\frac{\sqrt{3}}{2}$ and oscillation half-period $\frac{2\pi}{\sqrt{3}}$ in $-\log y$. Consequently, for every $N > \frac{2\pi}{\sqrt{3}}$ (in particular for all integers $N \ge 4$), starting at the geometric midpoint $x_0(N) \in (0, 1)$ where $q_N^+(x_0) = e^{-N/2}$, the stopped-time Novikov expectation equals $+\infty$.
- **Formal counterexample**: `Papers.arxiv_2305_17112.erratum_step5_novikov_blowup` and `Papers.arxiv_2305_17112.erratum_step5_novikov_not_integrable` on canonical `MultiWienerSpace (Fin 1)` (`WienerWitnessAndErrata.lean`).
- **Repair**: Theorem 3.1 and its regularized optimal value $c_N^*(x) = -\log q_N^+(x)$ remain true and are established via HJB / exit-time verification (`IsExitDiffusion`, `regOptimalCost_eq_sInf` in `OptimalControlRegularized.lean`), finite-horizon Novikov admissibility (`finiteHorizon_novikov_of_bounded_control`), and Doob $h$-transform $\delta$-truncation Feynman–Kac attainment in the limit $N \to \infty$ (`theorem_3_1_optimalControl` in `OptimalControl.lean`, realized unconditionally on `MultiWienerSpace (Fin 3)` by `theorem_3_1_bessel3D_witness` in `OptimalControlWitness.lean`).

### 3. Omitted mass factors in the full Langevin reactive current (Section 2.1)

- **Source location**: `main_arXiv.tex:498-504` (`\label{rcur5}`, `arXiv:2305.17112v1`).
- **Literal statement**:
  $$J_{AB} = Z_H^{-1} e^{-H/\varepsilon} q^+ q^- \begin{pmatrix} p \\ -\nabla_x V \end{pmatrix} + \varepsilon \gamma Z_H^{-1} e^{-H/\varepsilon} \begin{pmatrix} 0 \\ q^- \partial_p q^+ - q^+ \partial_p q^- \end{pmatrix}.$$
- **Discrepancy**: The general SDE (`sde51`) and Hamiltonian (`mu5`) include a mass parameter $m > 0$ with position drift $m^{-1} p$ and momentum diffusion covariance $2\gamma\varepsilon m I$, so the reactive current requires $m^{-1} p$ in the position block and an extra factor $m$ in the momentum diffusion block. The literal expression matches only when $m = 1$; for $d = 1$, $m = 2$, $\gamma = \varepsilon = Z = 1$, $V(x) = x^2/2$, and $q^+ = q^- = 1$, its divergence at $(1, 1)$ is $-\frac{1}{2}e^{-3/4} \neq 0$.
- **Formal counterexample**: `Papers.arxiv_2305_17112.erratum_rcur5_non_divergence_free` (`UnderdampedLangevin.lean`).
- **Repair**: Use the mass-consistent drift `langevinDrift` and diffusion `langevinSigma` inside the general `reactiveCurrent` formula, proved in explicit block form in `Papers.arxiv_2305_17112.reactiveCurrent_langevin` (`UnderdampedLangevin.lean`), which has zero divergence (`neg_spatialDiv_reactiveCurrent_eq_zero`, `spatialDiv_stationaryCurrent_langevin_eq_zero`).

### 4. Missing gradient on the test function in the reversible FEM weak form (Appendix F.1)

- **Source location**: `main_arXiv.tex:2228` (`\label{FEM1}`, `arXiv:2305.17112v1`).
- **Literal statement**:
  $$\int_{\Omega_{AB}} e^{-\beta F(x)} w(x)^\top M(x) \nabla q_0 = -\int_{\Omega_{AB}} e^{-\beta F(x)} w(x)^\top M(x) \nabla q_1.$$
- **Discrepancy**: Integrating by parts moves a gradient onto the test function $w$, giving $\nabla w(x)^\top M(x) \nabla q_0$ (as correctly written later in `\label{FEM4}` at `main_arXiv.tex:2246`). Without $\nabla$ on $w$, the 1D specialization on $(0, 1)$ with $F = 0$, $M = 1$, $\beta = 1$, $q_0(x) = x(1-x)$, $q_1(x) = x^2$ (so $q_0 + q_1 = x$ is harmonic), and $w(x) = x(1-x)$ gives $\int_0^1 w q_0' = 0 \neq -\frac{1}{6} = -\int_0^1 w q_1'$.
- **Formal counterexample**: `Papers.arxiv_2305_17112.erratum_fem1_missing_grad` (`OptimalControlWitness.lean`).
- **Repair**: Replace $w(x)^\top$ with $\nabla w(x)^\top$, proved in general dimension in `Papers.arxiv_2305_17112.reversible_fem_decomposition_weak_form` (`OverdampedLangevin.lean`).

### 5. Sign flip and mass factor in the 1D Langevin FEM symmetrization (Appendix F.2, `\label{FEM5}`–`\label{FEM8}`)

- **Source location**: `main_arXiv.tex:2267-2299` (`\label{FEM5}`–`\label{FEM8}`, `arXiv:2305.17112v1`).
- **Literal statement**: Equation `\label{FEM6}` rewrites `\label{FEM5}` with advection vector $(p/m, +V'(x))^\top$ instead of $(p/m, -V'(x))^\top$, and Equations `\label{FEM5}`–`\label{FEM8}` use the Gaussian weight $e^{-p^2/(2\varepsilon)}$ (which omits $m$ in the denominator for $m \neq 1$, and is also placed outside the integral in `\label{FEM7}`–`\label{FEM8}`).
- **Discrepancy**: Even at unit mass $m = 1$ with $\gamma = \varepsilon = 1$, $V(x) = x^2/2$, $q_0(x, p) = p$, and $z = (1, 0)$, the true weighted generator evaluates to $-1$, whereas the literal left-hand side of `\label{FEM6}` evaluates to $+1$.
- **Formal counterexample**: `Papers.arxiv_2305_17112.erratum_fem6_sign_flip` (`UnderdampedLangevin.lean`).
- **Repair**: Use the mass-consistent weight $\varepsilon^{-1} e^{-p^2/(2m\varepsilon)}$ (inside the integral in `\label{FEM7}`) and advection vector $(p/m, -V'(x))^\top$, proved pointwise in `Papers.arxiv_2305_17112.langevin_fem_symmetrization` and in Gauss–Green weak integral form in `Papers.arxiv_2305_17112.langevin_fem_decomposition_weak_form` (`UnderdampedLangevin.lean`).
