# Safe Control of Euler-Lagrange Systems with Limited Model Information (`arXiv:2309.04839v1`)

## Formalization Notes

The notes below record the four mathematical discrepancies found in the compiled preprint `main.tex` (`arXiv:2309.04839v1`, Yujie Wang & Xiangru Xu, *Safe Control of Euler-Lagrange Systems with Limited Model Information*) together with compiling counterexamples on genuine Euclidean/matrix carriers in [ErrataCounterexamples.lean](Papers/arxiv_2309_04839/ErrataCounterexamples.lean) and repaired formalizations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Property 1 (P1), Equation (2): Diagonal-`q` Inertia Bound vs. Uniform Rayleigh Bound

- **Location**: Section II-B, Property 1 (P1), Equation (2) (`main.tex` lines 258–264), used in the proof of Theorem 1 (lines 432 and 436).
- **Literal statement**: Property 1 writes $\lambda_1 \|q\|^2 \le q^\top M(q) q \le \lambda_2 \|q\|^2$ for all $q \in \mathbb{R}^n$, reusing the configuration variable $q$ as the quadratic-form test vector instead of quantifying over arbitrary vectors $v \in \mathbb{R}^n$.
- **Counterexample (`erratum_property1_rayleigh_collision`)**: On $\mathbb{R}^2$ with orthogonal vector $w(q) = (-q_1, q_0)^\top$, both smooth symmetric positive-definite matrices
  $$M_1(q) = I_2 + 99\, w(q) w(q)^\top, \qquad M_2(q) = I_2 - \frac{1}{1 + \|q\|^2} w(q) w(q)^\top$$
  satisfy `IsLiteralDiagonalInertiaBound M 1 1` (since $q^\top w(q) = 0$ identically, giving $q^\top M_i(q) q = \|q\|^2$), yet at $q = e_0$:
  1. $e_1^\top M_1(e_0)^{-1} e_1 = 1/100 < 1 = \lambda_2^{-1} \|e_1\|^2$ (counterexample to line 436);
  2. $\|M_2(e_0)^{-1}\| \ge 2 > 1 = \lambda_1^{-1}$ (counterexample to line 432).
- **Formalization**: `IsUniformlyPosDefInertia` ([Defs.lean](Papers/arxiv_2309_04839/Defs.lean)) quantifies $\lambda_1 \|v\|^2 \le v^\top M(q) v \le \lambda_2 \|v\|^2$ over all $q, v \in \mathbb{R}^n$, yielding `IsUniformlyPosDefInertia.opNorm_inv_le`, `IsUniformlyPosDefInertia.inner_inv_ge`, and `IsUniformlyPosDefInertia.le_opNorm_inv`.

### 2. Remark 2: Identity Quadratic Lyapunov Candidate and Smallest-Eigenvalue Criterion

- **Location**: Section III-C, Remark 2 (`main.tex` lines 527–545).
- **Literal statement**: For the $2n \times 2n$ companion matrix $A = \begin{bmatrix} 0 & I \\ -\alpha_1 I & -\alpha_2 I \end{bmatrix}$ ($\alpha_1, \alpha_2 \in \mathbb{R}$), Remark 2 writes $\sigma_{\min}(A) = -\alpha < -1/2$ (writing $\sigma_{\min}(A)$ for the smallest eigenvalue of $A$ while later taking $\sigma_{\min}$ to be negative) and claims $\dot{V} = \varepsilon^\top A \varepsilon + E_q^\top (e_q + \xi) \le -(2\alpha - 1) V + \frac{(D_1 + L)^2}{2}$ for $V = \frac{1}{2} \varepsilon^\top \varepsilon$. Neither reading holds: singular values are nonnegative, the symmetric part $\frac{1}{2}(A + A^\top)$ of a companion matrix always has a nonnegative eigenvalue whenever $\alpha_1 \neq 1$, and bounding the smallest eigenvalue below $-1/2$ does not preclude positive eigenvalues of $A$.
- **Counterexamples (`erratum_remark2_identity_lyapunov`, `erratum_remark2_unstable_min_eig`)**:
  1. For $n = 1, \alpha_1 = 2, \alpha_2 = 3$, $A$ has spectrum $\{-1, -2\}$ (so the smallest eigenvalue is $-2 < -1/2$), yet at $\varepsilon = (10, 0)^\top$ with $D_1 = L = 1$ and $e_q = \xi = 0$, $\dot{V} = 0 > -148 = -(2 \cdot 2 - 1) V + (D_1 + L)^2 / 2$.
  2. For $n = 1, \alpha_1 = -1, \alpha_2 = 0$, $A = \bigl[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr]$ has eigenvalues $-1$ and $1$ (smallest eigenvalue $-1 < -1/2$), yet $E_q(t) = E_\mu(t) = e^t$ solves the nominal proxy subsystem with $e_q = \xi = 0$ and is not `IsUniformlyUltimatelyBounded`.
- **Formalization**: `remark2_hurwitz_nominal_uub` ([JointSpaceCBF.lean](Papers/arxiv_2309_04839/JointSpaceCBF.lean)) proves `IsUniformlyUltimatelyBounded` for all $\alpha_1, \alpha_2 > 0$ using `ODE.planarHurwitzLyapunov` coordinate-wise.

### 3. Proposition 1: Omitted `∂δ/∂q` Term in Task-Space Backstepping Equation (24b)

- **Location**: Section IV, Proposition 1, Equations (24a)–(24b) (`main.tex` lines 610–638).
- **Literal statement**: Differentiating the virtual backstepping velocity $\delta(p, q, t) = J^\dagger(q)(-l_1 \varepsilon_d + \dot{p}_d - \frac{1}{2}\|J(q)\|^2 \varepsilon_d)$ along $p = f(q)$ and $\dot{q} = \eta + e_p + \xi$, Equation (24b) and lines 631–636 write $\dot{\delta} = \frac{\partial\delta}{\partial p} J(\eta + e_p + \xi) + \frac{\partial\delta}{\partial t}$, omitting the configuration derivative $\frac{\partial\delta}{\partial q}(\eta + e_p + \xi)$ and omitting $\frac{\partial\delta}{\partial q}$ from the quadratic damping coefficient $\frac{1}{2}\|\frac{\partial\delta}{\partial p} J\|^2 \varepsilon_\eta$.
- **Counterexamples (`erratum_prop1_deriv_ineq`, `erratum_prop1_not_uub`)**:
  1. For $n = k = 1$, $f(q) = 2q + \sin q$, $p_d = e_p = \xi = 0$, $D_1 = L = 1/2$, $l_1 = l_2 = 1$, a global closed-loop trajectory under `taskBacksteppingLiteral` from $(q_0, \eta_0) = (10\pi - \pi/2, 100)$ strictly violates the line 635 derivative inequality at $t = 0$.
  2. For $n = k = 1$, $f(q) = \operatorname{arsinh} q$, $p_d(t) = t^2$, $e_p = \xi = 0$, $D_1 = L = l_1 = l_2 = 1$, a global closed-loop trajectory under `taskBacksteppingLiteral` exists on $[0, \infty)$ yet `fun t ↦ f (q t) - p_d t` fails `IsUniformlyUltimatelyBounded`.
- **Formalization**: `taskBacksteppingRepaired` and `proposition_task_tracking_repaired` ([TaskSpace.lean](Papers/arxiv_2309_04839/TaskSpace.lean)) restore $\partial\delta/\partial q$ in $D_{\mathrm{tot}} = (\partial\delta/\partial p) J(q) + \partial\delta/\partial q$ (using a smooth upper bound $\kappa(q) \ge \|J(q)\|^2$), and `proposition_task_tracking_const_jacobian` proves literal Equation (24b) holds whenever $J(q)$ is constant ($\partial\delta/\partial q = 0$).

### 4. Theorem 3: Typographical Substitution `∂h̄/∂q` for `∂h̄/∂p` in Equation (25a)

- **Location**: Section IV, Theorem 3, Equations (25a)–(25b) (`main.tex` lines 641–655).
- **Literal statement**: Equation (25a) prints
  $$\Phi_0 = \frac{\partial \bar{h}}{\partial q}(J\eta + \hat{\omega}) - \left\|\frac{\partial \bar{h}}{\partial q} J\right\| (D_1 + L) - \left\|\frac{\partial \bar{h}}{\partial q}\right\| D_1 + \gamma \bar{h},$$
  duplicating $\partial \bar{h}/\partial q$ in the first two occurrences instead of $\partial \bar{h}/\partial p$ (matching $\dot{p} = J(q)(\eta + e_p + \xi)$ and $\dot{q} = \hat{\omega} + \xi$, and required dimensionally whenever $k \neq n$ since $J\eta \in \mathbb{R}^k$ while $\partial\bar{h}/\partial q$ acts on $\mathbb{R}^n$).
- **Counterexample (`erratum_theorem3_task_cbf_exit`)**: For $n = k = 1$, $f = \mathrm{id}$, $h(p) = 1 - p^2$, $\beta = 1, \lambda = 3, \gamma = 10, D_1 = L = 1$, $e_p = \xi = 0$, the globally Lipschitz feedback $\upsilon(p, \eta) = -10\eta - 25 p$ satisfies `taskCbfPhi0Literal + ⟪Φ₁, υ⟫ = 10 > 0` everywhere with $h(p(0)) = 1 > 0$ and $\bar{h}(0) = 1 \ge 0$, yet the closed-loop trajectory $q(t) = p(t) = 100 t e^{-5t}$ violates safety at $t = 1/5$ ($h(20 e^{-1}) < 0$).
- **Formalization**: `taskCbfPhi0` and `theorem_task_cbf_proxy` ([TaskSpace.lean](Papers/arxiv_2309_04839/TaskSpace.lean)) use `taskAuxBarrierFDerivP` ($\partial\bar{h}/\partial p$) in the first two terms. In addition, the formalization explicitly requires $C^2$ regularity of the forward kinematics $f$ (`ContDiff ℝ 2 f`) to differentiate $J(q) = \partial f/\partial q$ inside $\partial\bar{h}/\partial q$; this regularity is implicit in Theorem 3's formula even though Problem 2 only states that $f$ is $C^1$.

### Section V Parameter and Notation Notes

The formalization also documents the following minor numerical/notational discrepancies in `main.tex` without modifying the core theory:
- **Section V-A noise magnitude (`main.tex:702`)**: The simulation chooses $\xi(t) = [0.2\sin(2t), 0.2\sin(2t)]^\top$ with $D_1 = 0.2$, whose Euclidean 2-norm at $t = \pi/4$ is $0.2\sqrt{2} > 0.2$ (`twoLink_paper_noise_exceeds_bound`). [TwoLinkManipulator.lean](Papers/arxiv_2309_04839/TwoLinkManipulator.lean) uses $\xi(t) = [0.1\sin(2t), 0.1\sin(2t)]^\top$ (`D₁ = 1/5`, `D₂ = 2/5`).
- **Section V BLF gains (`main.tex:702, 736`)**: With $\varepsilon = \varepsilon_1 = \varepsilon_2 = 0.01$ ($\Lambda = 0.03$), Section V-A uses $L = 0.3$ and $k_1 = 0.1 < \Lambda/L^2 = 1/3$, and Section V-B uses $L = 0.05$ and $k_1 = 3 < \Lambda/L^2 = 12$; `twoLinkJoint_blf_gain_condition` and `twoLinkTask_blf_gain_condition` certify $k_1 = 1 > 1/3$ and $k_1 = 13 > 12$, respectively.
- **Minor notation slips**: Problem 2 (`main.tex:305`) writes $\mathbb{R}^p$ for the task space $\mathbb{R}^k$; Section IV (`main.tex:644, 663–665`) writes $K_{BF}^p(p, q, \mu)$ and $\min_{\nu}$ where $\eta, \upsilon$ are used elsewhere in Section IV.

## Source & Attribution

- **Title**: *Safe Control of Euler-Lagrange Systems with Limited Model Information*
- **Author(s)**: Yujie Wang, Xiangru Xu
- **Copyright**: Copyright © 2023 Yujie Wang, Xiangru Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.04839 (`arXiv:2309.04839v1`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This Lean 4 formalization proves all mathematical definitions, structural bounds, subsystem decompositions, adaptive barrier Lyapunov function (BLF) theorems, control barrier function (CBF) and CBF-QP closed-loop safety guarantees, remarks, two-link planar manipulator witnesses, and repaired-formalization counterexamples from `arXiv:2309.04839v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external `megatheorem` assumptions.

All declarations live inside `namespace Papers.arxiv_2309_04839` on `EuclideanSpace ℝ (Fin n)` / `Matrix (Fin n) (Fin n) ℝ` carriers (`Matrix.toEuclideanCLM`), reusing upstream ODE comparison, compact-exit, CBF halfspace projection, Morse/Hessian calculus, and planar Hurwitz Lyapunov results from `Mathlib`, `TauCeti`, and `PaperLib`.

### Scope Notes
- **Amended statements**: Four statements in `arXiv:2309.04839v1` (Property 1 eq. (2), Remark 2, Proposition 1 eq. (24b), and Theorem 3 eq. (25a)) do not hold as literally printed; each is proved in amended form and refuted in literal form by compiling counterexamples in `ErrataCounterexamples.lean` (see `## Formalization Notes`).
- **Regularity of forward kinematics in Theorem 3**: Formalizing Theorem 3 requires $f \in C^2$ (`ContDiff ℝ 2 f`) so that $J(q) = \partial f/\partial q$ is differentiable in $\partial\bar{h}/\partial q$ (implicit in the paper's formula, whereas Problem 2 only states $f \in C^1$).
- **Section V simulations**: Section V presents numerical simulation plots (`Fig. 2`, `Fig. 3`); we formalize the analytical two-link manipulator dynamics, Rayleigh/Coriolis/gravity bounds, admissible disturbance/noise signals (noting parameter adjustments where printed values violate the paper's own norm/gain conditions), and joint satisfiability of Theorems 1–3, rather than numerical ODE plots.

## Module Map

| Module | Paper Section | Key Formalized Contents |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2309_04839/Defs.lean) | §§II-B–C, III-A, IV | `EulerLagrangeDynamics`, `IsBoundedDisturbance`, `IsBoundedVelocityNoise`, `IsUniformlyPosDefInertia` (repaired Property 1 + inverse Rayleigh/operator-norm bounds), `IsBoundedCoriolisGravity`, `IsJointProxyTrajectory`, `IsVirtualTrackingTrajectory`, `IsTaskProxyTrajectory`, subsystem decomposition equivalences, `IsSafeTrajectory`, `IsUniformlyUltimatelyBounded` |
| [BarrierFunctions.lean](Papers/arxiv_2309_04839/BarrierFunctions.lean) | §II-A | `IsZeroingCbf`, `cbfAdmissibleSet`, Lemma 1 (`lemma_zeroing_cbf_forward_invariant`, `lemma_zeroing_cbf_maximal_invariant`), Definition 1 (`IsBarrierLyapunovFunction`, instantiated on `Metric.ball 0 L`), Lemma 2 (`blfLyapunov`, `lemma_tee_blf`, `isBarrierLyapunovFunction_blfLyapunov`, `lemma_tee_blf_autonomous`) |
| [JointSpaceBLF.lean](Papers/arxiv_2309_04839/JointSpaceBLF.lean) | §III-B | `errorConstraintBall`, `adaptiveBlfGain`, `adaptiveBlfTorque`, `IsAdaptiveThetaLaw`, `candidateBlf`, Comparison Lemma positivity (`thetaHat_pos_of_norm_lt`), logarithmic/rational barrier estimates, Theorem 1 (`theorem_blf_virtual_tracking`, `theorem_blf_virtual_tracking_of_eq_zero`) |
| [JointSpaceCBF.lean](Papers/arxiv_2309_04839/JointSpaceCBF.lean) | §III-C | `jointAuxBarrier`, `jointAuxGradVec`, `jointCbfPsi0`, `jointCbfPsi1`, `jointCbfAdmissibleSet`, Theorem 2 (`theorem_cbf_joint_proxy`), CBF-QP (18) (`jointCbfQpControl`), Problem 1 (`theorem_joint_safe_closed_loop`, `theorem_joint_cbf_qp_closed_loop`, `theorem_joint_cbf_qp_strict_closed_loop`), Remarks 1–4 (`remark2_hurwitz_nominal_uub`, `remark3_finite_zeros_feasible`, `remark3_unique_zero_feasible`) |
| [TaskSpace.lean](Papers/arxiv_2309_04839/TaskSpace.lean) | §IV | `taskJacobian`, `taskVirtualVelocity`, `taskBacksteppingLiteral`, `taskBacksteppingRepaired`, Proposition 1 (`proposition_task_tracking_repaired`, `proposition_task_tracking_const_jacobian`), `taskPullbackGrad`, `taskAuxBarrier`, `taskCbfPhi0`, `taskCbfPhi1`, Theorem 3 (`theorem_task_cbf_proxy`), CBF-QP (26) (`taskCbfQpControl`), Problem 2 (`theorem_task_safe_closed_loop`, `theorem_task_safe_qp_closed_loop`, `theorem_task_safe_qp_closed_loop_of_spatial`) |
| [TwoLinkManipulator.lean](Papers/arxiv_2309_04839/TwoLinkManipulator.lean) | §V | Concrete 2-DOF manipulator (`twoLinkDynamics`), `twoLink_isUniformlyPosDefInertia`, `twoLink_isBoundedCoriolisGravity`, disturbance/noise witnesses, joint-space and task-space (Cases 1–3) non-vacuity (`twoLinkJoint_joint_satisfiability`, `twoLinkTask_joint_satisfiability`) |
| [ErrataCounterexamples.lean](Papers/arxiv_2309_04839/ErrataCounterexamples.lean) | §§II-B, III-C, IV | Compiling disproofs `erratum_property1_rayleigh_collision`, `erratum_remark2_identity_lyapunov`, `erratum_remark2_unstable_min_eig`, `erratum_prop1_deriv_ineq`, `erratum_prop1_not_uub`, and `erratum_theorem3_task_cbf_exit` |
| [../arxiv_2309_04839.lean](Papers/arxiv_2309_04839/) | — | Top-level umbrella re-exporting all seven modules |
