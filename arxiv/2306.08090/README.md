# Geometric Active Disturbance Rejection Control of Rotorcraft on $SE(3)$ with Fast Finite-Time Stability

Lean 4 (`v4.36.0`) formalization of `arXiv:2306.08090v1` (*Geometric Active Disturbance
Rejection Control of Rotorcraft on $SE(3)$ with Fast Finite-Time Stability*).

## Formalization Notes

Source: `IEEE_TCST_FFTSESO.tex` (`arXiv:2306.08090v1`,
Ningshan Wang, Reza Hamrah, Amit K. Sanyal, Mark N. Glauser).

The following mathematical discrepancies in the compiled preprint are formally refuted on genuine
domain carriers and amended under standard Lean axioms in `Papers/arxiv_2306_08090/`:

1. **One-dimensional boundary of `\eqref{eqn:Property2B max}` (Section III, line 252)**:
   - *Preprint statement*: $\lambda_{\max}\{\phi_1'(e_1)\} = k_3 + (e_1^\top e_1)^{\frac{1-p}{3p-2}}$
     for all $e_1 \in \mathbb{R}^n$.
   - *Counterexample / boundary witness*: When $n = 1$ and $e_1 \ne 0$, the rank-one projection
     $e_1 e_1^\top / (e_1^\top e_1)$ equals $I_1$, so
     $\phi_1'(e_1) = \bigl(k_3 + (e_1^\top e_1)^{\frac{1-p}{3p-2}} \frac{p}{3p-2}\bigr) I_1$
     (`holderPhi1Jacobian_fin_one_eq_smul` in `HolderMaps.lean`), giving the strict inequality
     $\lambda_{\max}\{\phi_1'(e_1)\} < k_3 + (e_1^\top e_1)^{\frac{1-p}{3p-2}}$ for $p > 1$
     (`maxEigenvalue_holderPhi1Jacobian_fin_one_lt`).
   - *Repair*: The upper bound holds for every $n \ge 1$ (`maxEigenvalue_holderPhi1Jacobian_le`), and
     exact equality holds whenever $n \ge 2$ (`maxEigenvalue_holderPhi1Jacobian_eq`).

2. **Missing Jacobian factor $\phi_1'(e_1)$ on unmatched perturbations in Corollary 1 & Corollary 2
   proofs (Section III, `\eqref{eqn:Lyapunov Derivative 4}`–`\eqref{eqn:Lyapunov Derivative 5}`, lines
   433–443)**:
   - *Preprint statement*: Differentiating $\zeta_1 = \phi_1(e_1)$ under
     $\dot{e}_1 = -k_1 \phi_1(e_1) + e_2 + \delta_1$ yields
     $\dot{\zeta}_1 = \phi_1'(e_1)(-k_1 \phi_1(e_1) + e_2 + \delta_1)$, yet lines 433–443 drop the
     unbounded Jacobian factor $\phi_1'(e_1)$ on $\delta_1$ (whose norm grows like $\|e_1\|^{\frac{2(1-p)}{3p-2}}$
     as $e_1 \to 0$ for $1 < p < 2$) and claim $\dot{V} \le -\gamma_1 V - \gamma_2 V^{1/p} +
     2 \lambda_{\max}(\mathcal{P}) \bar{\delta} \|\zeta\|$.
   - *Counterexample*: `counterexample_unmatched_perturbation_ineq` (`DifferentiatorRobustness.lean`)
     exhibits a smooth constant solution on $\mathbb{R}^3$ with $e_1(0) \ne 0$,
     $\|(\delta_1, \delta_2)\| \le 1$, and $\dot{V}(0) = 0$ strictly above the claimed right-hand
     sides of both `\eqref{eqn:Lyapunov Derivative 4}` and `\eqref{eqn:Lyapunov Derivative 5}`.
   - *Repair*: Both inequalities hold verbatim for matched disturbances $\delta_1 = 0$ (Remark 2;
     `diffLyapunov_deriv_matched_le_four`, `diffLyapunov_deriv_matched_le_five`,
     `holder_differentiator_matched_pfts`), for Jacobian-weighted perturbations bounding
     $(\phi_1'(e_1)\delta_1, \delta_2)$ (`holder_differentiator_weighted_pfts`,
     `holder_differentiator_noise_weighted_pfts`), and on any collar region $\|e_1(t)\| \ge r_0 > 0$
     (`holder_differentiator_collar_pfts`, `holder_differentiator_noise_collar_pfts`).

3. **Interior claim for $\mathcal{S}$ in Lemma 6 (Section IV-C, `\eqref{eqn:S Definition}`, lines
   543–553)**:
   - *Preprint statement*: Lemma 6 defines $\mathcal{S} = \{R \in \mathrm{SO}(3) \mid R_{ii} \ge 0,\
     R_{ij} R_{ji} \le 0\ (\forall i \ne j)\}$ and describes $\mathcal{S}$ as containing $I$ in its
     interior.
   - *Counterexample*: In the subspace topology on $\mathrm{SO}(3)$, $I$ lies on the boundary of
     $\mathcal{S}$: along the smooth curve `diagAxisRot θ` $\in \mathrm{SO}(3)$ (`diagAxisRot 0 = I`),
     every $\theta \in (0, \pi)$ satisfies $R_{01}(\theta) R_{10}(\theta) > 0$, so
     `one_not_mem_interior_morseSignSet_so3` (`MorseSO3.lean`) proves $I \notin \mathrm{int}(\mathcal{S})$.
   - *Repair*: The bound $s_K(R)^\top s_K(R) \ge \langle K, I - R \rangle$ holds on $\mathcal{S}$
     (`morseFunction_le_dotProduct_morseGradVec_of_mem_morseSignSet`) and on the larger closed
     trace-nonnegative neighborhood $\mathcal{S}_{\mathrm{tr}} = \{R \in \mathrm{SO}(3) \mid
     \mathrm{tr}(R) \ge 0\}$ (`morseFunction_le_dotProduct_morseGradVec_of_trace_nonneg`), which
     genuinely contains $I$ in its $\mathrm{SO}(3)$-interior (`one_mem_interior_morseTraceNonnegSet_so3`)
     and contains $\{R \in \mathrm{SO}(3) \mid \langle K, I - R \rangle \le 3 K_3\}$.

4. **Global Lyapunov inequality claimed in Theorem 3 proof (Section V-B, `\eqref{eqn:Lyapunov
   Derivative Attitude ESO 4}`, lines 847–849 and 874–875)**:
   - *Preprint statement*: Claims $\dot{V}_a \le -\Gamma_{a1} V_a - \Gamma_{a2} V_a^{1/p}$ holds on
     $\mathrm{SO}(3) \times \mathbb{R}^3 \times \mathbb{R}^3$ via Lemma 6 without restricting to a
     sublevel neighborhood.
   - *Counterexample*: `counterexample_global_attEso_lyapunov_ineq` (`AttitudeESO.lean`) pairs hover
     motion $R \equiv I$ with the stationary non-identity critical observer state
     $\widehat{R} \equiv \mathrm{diag}(1, -1, -1) \in C \setminus \{I\}$, $\widehat{\Omega} \equiv 0$,
     $\widehat{\tau}_D \equiv 0$, giving $V_a(t) = 2(K_2 + K_3) > 0$ and $\dot{V}_a(t) = 0 >
     -\Gamma_{a1} V_a(t) - \Gamma_{a2} V_a(t)^{1/p}$.
   - *Repair*: Global dissipation to the four-point critical equilibrium set $S$
     (`attitude_eso_dissipation_to_equilibrium_set`), Lyapunov instability of all three non-identity
     equilibria (`non_identity_attEso_equilibria_unstable`), local FFTS with rates
     $\Gamma_{a1}, \Gamma_{a2}$ on $\{V_a \le 3 K_3\}$ (`attitude_eso_ffts_local`), and almost-global
     FFTS on every sublevel $\{V_a \le c\}$ with $c < 2(K_2 + K_3)$ (`attitude_eso_ag_ffts`).

5. **Omitted $L_T$ matrix weight in Translational ADRC Lyapunov candidate and derivative (Section VI-A,
   `\eqref{eqn:Translational ADRC Lyapunov Function}` & `\eqref{eqn:Translational ADRC Lyapunov
   Derivative 1}`, lines 961 & 970)**:
   - *Preprint statement*: Line 961 defines $V_T^{\mathrm{paper}} = V_t + \frac{1}{2} m \psi_T^\top
     \psi_T + \frac{1}{2} k_{TP} \tilde{b}^\top \tilde{b}$ (omitting $L_T$ in the potential term),
     while line 970 replaces the closed-loop term $-k_{TP} \psi_T^\top L_T \tilde{b}$ from
     `\eqref{eqn:Translational Tracking Error Dynamics 1}` with $-k_{TP} \psi_T^\top \tilde{b}$.
   - *Counterexample*: For anisotropic diagonal $L_T = \mathrm{diag}(1, 10, 1) \succ 0$ on
     `benchmarkRotorcraftParams`, `counterexample_anisotropic_LT_lyapunov_ineq`
     (`TranslationalControl.lean`) constructs a closed-loop trajectory satisfying Proposition 3 with
     $\dot{V}_T^{\mathrm{paper}}(0) \ge 472 > 0$.
   - *Repair*: `transAdrcLyapunov` includes $L_T$ in $\frac{1}{2} k_{TP} \tilde{b}^\top L_T \tilde{b}$
     with $L_T$-weighted decay rate `transAdrcGamma2`, proving Theorem 4 for every symmetric
     $L_T \succ 0$ (`translational_adrc_ffts`, `translational_adrc_closed_loop_ffts`) and recovering
     lines 961–990 identically when $L_T = I_3$ (`translational_adrc_ffts_isotropic`).

6. **Feedforward sign in Proposition 4 attitude-tracking torque law (Section VI-B, `\eqref{eqn:Attitude
   Tracking}`, line 1024)**:
   - *Preprint statement*: Line 1024 writes $-J(Q^\top \dot{\Omega}^d - \omega^\times Q^\top
     \Omega^d)$, which has the same sign as $+J(\omega^\times Q^\top \Omega^d - Q^\top \dot{\Omega}^d)$
     in `\eqref{eqn:Attitude Tracking Error Kinematics and Dynamics}` (line 594) instead of cancelling it.
   - *Counterexample*: `attitude_adrc_error_dynamics_paper_residual` and
     `counterexample_attControlTorque_feedforward_sign` (`AttitudeControl.lean`) show for every
     rotorcraft `P` and valid Proposition 2/4 gains `IsAttitudeAdrcGains` that applying
     `attControlTorquePaper` along a smooth $SE(3)$ trajectory leaves the nonzero residual
     $2 J (\omega^\times Q^\top \Omega^d - Q^\top \dot{\Omega}^d) = -2 J \mathbf{e}_3 \ne 0$
     against `\eqref{eqn:Attitude Tracking Error Dynamics}`.
   - *Repair*: `attControlTorque` flips the feedforward term to
     $+J(Q^\top \dot{\Omega}^d - \omega^\times Q^\top \Omega^d)$, cancelling the kinematics
     feedforward identically (`attitude_adrc_error_dynamics`) while coinciding with
     `attControlTorquePaper` whenever $\Omega^d = 0$ and $\dot{\Omega}^d = 0$
     (`attControlTorquePaper_eq_of_angVel_ref_zero`).

7. **Global Lyapunov inequality claimed in Theorem 5 proof (Section VI-B, `\eqref{eqn:Attitude ADRC
   Lyapunov Derivative 2}`, lines 1113–1115)**:
   - *Preprint statement*: Claims $\dot{V}_A \le -\Gamma_{A1} V_A - \Gamma_{A2} V_A^{1/p}$ globally.
   - *Counterexample*: `counterexample_global_attAdrc_lyapunov_ineq` (`AttitudeControlWitnesses.lean`)
     exhibits a stationary hover trajectory with $Q \equiv E_R \equiv \mathrm{diag}(1, -1, -1)$ where
     $V_A(t) = (1 + k_{AP}) \cdot 2(K_2 + K_3) > 0$ and $\dot{V}_A(t) = 0$.
   - *Repair*: Off-countable global dissipation to the 16-point equilibrium set
     (`attitude_adrc_dissipation_to_equilibrium_set` in `AttitudeControlStability.lean`), Lyapunov
     instability of all 15 non-identity equilibria (`non_identity_attAdrc_equilibria_unstable`), local
     FFTS on $\{V_A \le \min(1, k_{AP})(3 K_3)\}$ (`attitude_adrc_ffts_local`), and almost-global FFTS
     on every sublevel $\{V_A \le \min(1, k_{AP}) c\}$ with $c < 2(K_2 + K_3)$ (`attitude_adrc_ag_ffts`,
     `attitude_adrc_closed_loop_ffts` in `AttitudeControlFFTS.lean`).

8. **Gain coefficient $k_{AP}^{(p-1)/p}$ vs. $k_{AI}^{(p-1)/p}$ in $\Gamma_{A2}$ (Section VI-B,
   `\eqref{eqn:Attitude ADRC Lyapunov Derivative 1}`, lines 1108 & 1129)**:
   - *Preprint statement*: Writes $2^{1/p} k_{AP}^{(p-1)/p} \lambda_{\min}(L_A) \bigl(\frac{1}{2}
     k_{AI} \psi_{AI}^\top \psi_{AI}\bigr)^{1/p}$ in line 1108 and copies $2^{1/p} k_{AP}^{(p-1)/p}
     \lambda_{\min}(L_A)$ into $\Gamma_{A2}$ in line 1129. Since $\frac{1}{2} \psi_{AI}^\top
     \psi_{AI} = k_{AI}^{-1} (\frac{1}{2} k_{AI} \psi_{AI}^\top \psi_{AI})$, the algebra yields
     $k_{AI}^{(p-1)/p}$ rather than $k_{AP}^{(p-1)/p}$, which overstates $\Gamma_{A2}$ whenever
     $k_{AI} < k_{AP}$ (including Section VII-B LGVI gains $k_{AP} = 3$, $k_{AI} = 0.1$).
   - *Counterexample*: Using the exact Section VII-B LGVI parameters on `benchmarkRotorcraftParams`,
     `counterexample_attAdrc_paper_gamma2` (`AttitudeControlWitnesses.lean`) exhibits a smooth
     closed-loop trajectory with $Q(0) = E_R(0) = I$, $V_A(0) = 1/20$, and $\dot{V}_A(0) = -1/10$,
     satisfying the amended bound $\dot{V}_A(0) \le -\Gamma_{A1} V_A(0) - \Gamma_{A2} V_A(0)^{1/p}$
     while strictly violating $\dot{V}_A(0) \le -\Gamma_{A1} V_A(0) - \Gamma_{A2}^{\mathrm{paper}}
     V_A(0)^{1/p}$.
   - *Repair*: `attAdrcGamma2` and `attAdrcSublevelGamma2` (`AttitudeControl.lean`) use
     $2^{1/p} k_{AI}^{(p-1)/p} \lambda_{\min}(L_A)$, with which Theorem 5 is proved cleanly.

## Source & Attribution

- **Title**: *Geometric Active Disturbance Rejection Control of Rotorcraft on $SE(3)$ with Fast Finite-Time Stability*
- **Author(s)**: Ningshan Wang, Reza Hamrah, Amit K. Sanyal, Mark N. Glauser
- **Copyright**: Copyright © 2023 Ningshan Wang, Reza Hamrah, Amit K. Sanyal, Mark N. Glauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.08090 (`arXiv:2306.08090v1`, specifically `arXiv:2306.08090v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, lemmas, theorems, corollaries, repairs, counterexamples, and
  benchmark non-vacuity witnesses in `Papers/arxiv_2306_08090/` are formalized inside
  `namespace Papers.arxiv_2306_08090` and verified under **standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`) with zero external pillars and zero `sorry`s.
- Section VII of the preprint (`\ref{sec:Numerical}`, Figs. 1–6) reports empirical MATLAB/Simulink
  ODE4 and discrete-time Lie group variational integrator (LGVI) simulation plots rather than
  mathematical theorems; all Section VII-A/B rotorcraft physical constants (`m = 4.34 kg`,
  `J = diag(0.0820, 0.0845, 0.1377) kg·m²`) and Section VII-B LGVI controller/observer gains are
  instantiated in verified Lean 4 non-vacuity and counterexample theorems (`benchmarkRotorcraftParams`,
  `benchmark_lyapunov_nonvacuous`, `benchmark_holderDifferentiator_nonvacuous`,
  `benchmark_differentiatorRobustness_nonvacuous`, `benchmark_translational_adrc_nonvacuous`,
  `benchmark_attitude_adrc_nonvacuous`).
- Eight mathematical discrepancies found in `arXiv:2306.08090v1` are paired with genuine-carrier
  counterexamples and proved adjusted formulations; see `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Formalized Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2306_08090`](Papers/arxiv_2306_08090/) | Root Export | Public export of all 15 modules |
| [`PowerAndNoiseBounds`](Papers/arxiv_2306_08090/PowerAndNoiseBounds.lean) | Sec. II, Appendix | Lemma 4 (`rpow_inv_add_ge_of_one_lt`, `rpow_inv_add₃_le`, `rpow_inv_add₄_le`), Def. 1 (`reflectionPerturbMatrix`, derivative chain rule), Lemma 5 (`noiseDiffSq_le_neg_half`, `norm_noiseDiffVec_le`) |
| [`LyapunovStability`](Papers/arxiv_2306_08090/LyapunovStability.lean) | Sec. II | Countable right-isolated singular-set calculus, Lemma 1 (`lyapunov_fts`), Lemma 2 (`lyapunov_ffts`), Lemma 3 (`lyapunov_pfts`), `benchmark_lyapunov_nonvacuous` |
| [`KinematicsAndMorse`](Papers/arxiv_2306_08090/KinematicsAndMorse.lean) | Sec. IV-A–B, D–E | $\mathrm{SE}(3)$ matrices, `RotorcraftParams`, `IsPhysicalRotorcraft`, `IsRotorcraftMotionOn`, tracking & ESO error kinematics/dynamics, `benchmarkRotorcraftParams` |
| [`MorseSO3`](Papers/arxiv_2306_08090/MorseSO3.lean) | Sec. IV-C | Lemma 6, Remark 1, critical set $C$, `one_not_mem_interior_morseSignSet_so3`, `morseTraceNonnegSet`, `exists_pos_rayleigh_morseGradVec_on_sublevel` |
| [`HolderMaps`](Papers/arxiv_2306_08090/HolderMaps.lean) | Sec. III | `euclidNorm`, Rayleigh eigenvalue API, $\phi_1, \phi_2, \phi_1'$, Properties 1 & 2, $n = 1$ eigenvalue witness `holderPhi1Jacobian_fin_one_eq_smul`, `maxEigenvalue_holderPhi1Jacobian_fin_one_lt` |
| [`AugmentedLyapunov`](Papers/arxiv_2306_08090/AugmentedLyapunov.lean) | Sec. III | $2 \times 2$ Hurwitz companion matrix, `lyapunovSol2`, `augmentMatrix2`, `diffLyapunov`, Schur dissipation `neg_dotProduct_mul_diffDiagJacobian_le` |
| [`HolderDifferentiator`](Papers/arxiv_2306_08090/HolderDifferentiator.lean) | Sec. III | Off-countable Lyapunov right derivatives, Theorem 1 (`holder_differentiator_ffts`, `holder_differentiator_fts`), `benchmark_holderDifferentiator_nonvacuous` |
| [`DifferentiatorRobustness`](Papers/arxiv_2306_08090/DifferentiatorRobustness.lean) | Sec. III, Remarks 2–3 | Corollaries 1 & 2 (matched, weighted, collar PFTS), Remark 3 noise monotonicity (`strictMonoOn_diffNoiseResidualEta`), `counterexample_unmatched_perturbation_ineq` |
| [`TranslationalESO`](Papers/arxiv_2306_08090/TranslationalESO.lean) | Sec. V-A, Remarks 2–3 | Proposition 1 (`transEsoPsi`, `HasTranslationalEsoAt`), Theorem 2 (`translational_eso_error_dynamics`, `translational_eso_ffts`, `translational_eso_closed_loop_ffts`), `translational_eso_pfts_disturbance` |
| [`TranslationalControl`](Papers/arxiv_2306_08090/TranslationalControl.lean) | Sec. VI-A | Proposition 3 (`transControlForce`, `desiredThrustAxis`), Theorem 4 (`translational_adrc_ffts`, `translational_adrc_closed_loop_ffts`, `translational_adrc_ffts_isotropic`), `counterexample_anisotropic_LT_lyapunov_ineq`, `benchmark_translational_adrc_nonvacuous` |
| [`AttitudeESO`](Papers/arxiv_2306_08090/AttitudeESO.lean) | Sec. V-B, Remark 2 | Proposition 2, Theorem 3 (`attitude_eso_error_dynamics`, `attitude_eso_dissipation_to_equilibrium_set`, `non_identity_attEso_equilibria_unstable`, `attitude_eso_ffts_local`, `attitude_eso_ag_ffts`, `attitude_eso_pfts_disturbance`), `counterexample_global_attEso_lyapunov_ineq` |
| [`AttitudeControl`](Papers/arxiv_2306_08090/AttitudeControl.lean) | Sec. VI-B | Spectral identity $\lambda_{\min}(J^{-2}) = \lambda_{\max}(J)^{-2}$, Proposition 4 (`attControlTorque`, `attIntegralRhs`, `IsAttitudeAdrcGains`), `attAdrcLyapunov`, `attAdrcEquilibriumSet`, `counterexample_attControlTorque_feedforward_sign` |
| [`AttitudeControlStability`](Papers/arxiv_2306_08090/AttitudeControlStability.lean) | Sec. VI-B | Right-isolated singular crossing set `attAdrcSingularSet` and off-countable dissipation to `attAdrcEquilibriumSet` (`attitude_adrc_dissipation_to_equilibrium_set`) |
| [`AttitudeControlFFTS`](Papers/arxiv_2306_08090/AttitudeControlFFTS.lean) | Sec. VI-B | `non_identity_attAdrc_equilibria_unstable`, local FFTS (`attitude_adrc_ffts_local`), almost-global FFTS (`attitude_adrc_ag_ffts`, `attitude_adrc_closed_loop_ffts`) |
| [`AttitudeControlWitnesses`](Papers/arxiv_2306_08090/AttitudeControlWitnesses.lean) | Sec. VI-B, VII-B | `counterexample_global_attAdrc_lyapunov_ineq`, `counterexample_attAdrc_paper_gamma2`, `benchmark_attitude_adrc_nonvacuous` |
