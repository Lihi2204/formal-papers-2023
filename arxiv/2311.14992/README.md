# Model-Free Reinforcement Learning for $H_2/H_\infty$ Control of Stochastic Discrete-Time Systems

Lean 4 formalization of Xiushan Jiang, Li Wang, Dongya Zhao, and Ling Shi, *"Model-free
Reinforcement Learning for ${H_{2}/H_{\infty}}$ Control of Stochastic Discrete-time Systems"*,
`arXiv:2311.14992v1`.

## Formalization Notes

This section records five statement discrepancies identified in the compiled LaTeX source of
Xiushan Jiang, Li Wang, Dongya Zhao, and Ling Shi, *"Model-free Reinforcement Learning for
${H_{2}/H_{\infty}}$ Control of Stochastic Discrete-time Systems"*, `arXiv:2311.14992v1`
(`final_version.tex`)—namely Lemma 4's opponent-fixed requirement, Lemma 5's non-monotonicity in
coupled multi-dimensional systems, Lemma 6's $H_\infty$-feasibility requirement, the $Q_1^{(i)}$
vs. $Q_2^{(i)}$ subscript and $P_2^{(i)} > 0$ conditions in Eq. (39) and Theorem 3, and
non-existence of stabilizing coupled GAREs under single-player $H_\infty$ feasibility affecting
Lemma 6 and Theorem 2—together with their Lean 4 counterexamples (verified under standard Lean
axioms in `Papers/arxiv_2311_14992/ErrataWitnesses.lean`) and the corresponding amended statements
proved in `Papers/arxiv_2311_14992/Optimality.lean`, `Papers/arxiv_2311_14992/ValueIteration.lean`,
`Papers/arxiv_2311_14992/ConvergenceAnalysis.lean`, and `Papers/arxiv_2311_14992/F16Autopilot.lean`.

---

### 1. Opponent-Fixed Requirement in Lemma 4

- **Compiled source location (`arXiv:2311.14992v1`)**: Section III-C, Lemma 4
  (`final_version.tex`, lines 814–832, Eq. (38)).
- **Note**: Lemma 4 defines $\Psi_1^{(0)} = V_1^{(0)} = 0$ and
  $\Psi_2^{(0)} = V_2^{(0)} = 0$ with
  $\Psi_m^{(i+1)}(x_k) = r_m(x_k, \eta_2^{(i)} x_k, \eta_1^{(i)} x_k) + \Psi_m^{(i)}(x_{k+1})$ for
  arbitrary gain sequences $\{\eta_1^{(i)}\}$ and $\{\eta_2^{(i)}\}$, and asserts both
  $\Psi_1^{(i)}(x_k) \ge V_1^{(i)}(x_k)$ and $\Psi_2^{(i)}(x_k) \ge V_2^{(i)}(x_k)$. In the coupled
  nonzero-sum / saddle-point VI update (Eq. (36)), however, $v_k^{(i)} =
  K_1^{(i)} x_k$ minimizes $r_1 + \mathbb{E}[x_{k+1}^\top P_1^{(i)} x_{k+1}]$ only while the control
  gain is held fixed at $u_k^{(i)} = K_2^{(i)} x_k$ (and $\Delta_1(P_1^{(i)}) \ge 0$), because the
  control penalty $-\|u_k\|^2$ enters $r_1$ with a negative sign; symmetrically, $u_k^{(i)} =
  K_2^{(i)} x_k$ minimizes $r_2 + \mathbb{E}[x_{k+1}^\top P_2^{(i)} x_{k+1}]$ only while the
  disturbance gain is held fixed at $v_k^{(i)} = K_1^{(i)} x_k$. Allowing both gains to vary
  simultaneously reverses each inequality.
- **Lean counterexample**: `Papers.arxiv_2311_14992.erratum1_lemfai_unconstrained_counterexample`
  (`Papers/arxiv_2311_14992/ErrataWitnesses.lean`) constructs the scalar SDLTI system $A_1 = 2$,
  $A_2 = 0$, $B_1 = 1$, $C_1 = 1$, $C_2 = 0$, $C = 1$, $\gamma = 3$, proves exact observability,
  admissibility of $K_2 = -2$, strict disturbance attenuation $\|\mathcal{L}_{-2}\| \le 5/2 < 3$,
  and well-definedness of steps $0$ and $1$, and shows:
  1. For $\eta_1^{(0)} = 0$ and $\eta_2^{(0)} = 1$, $\Psi_1^{(1)}(1) = -2 < -1 = V_1^{(1)}(1)$.
  2. For $\eta_1^{(0)} = \eta_2^{(0)} = 0$, $\eta_1^{(1)} = -2$, and $\eta_2^{(1)} = 0$,
     $\Psi_2^{(2)}(1) = 1 < 937/289 = V_2^{(2)}(1)$.
- **Formalized statement**: `Papers.arxiv_2311_14992.psiMat1_sub_viMat1_posSemidef` /
  `Papers.arxiv_2311_14992.viVal1_le_psiVal1` (holding when $\eta_2^{(j)} = K_2^{(j)}$ and the
  step is well-defined for $j < i$) and `Papers.arxiv_2311_14992.psiMat2_sub_viMat2_posSemidef` /
  `Papers.arxiv_2311_14992.viVal2_le_psiVal2` (holding when $Q \ge 0$, $\eta_1^{(j)} = K_1^{(j)}$,
  and the step is well-defined for $j < i$) in `Papers/arxiv_2311_14992/ValueIteration.lean`.

---

### 2. Non-Monotonicity of Coupled Value Iterates in Lemma 5

- **Compiled source location (`arXiv:2311.14992v1`)**: Section III-C, Lemma 5
  (`final_version.tex`, lines 833–838) and Appendix B (lines 1599–1651).
- **Note**: Lemma 5 asserts that under zero initialization $V_1^{(0)} = 0$ and
  $V_2^{(0)} = 0$, the coupled VI sequences satisfy $V_1^{(i+1)}(x_k) \le V_1^{(i)}(x_k)$ and
  $V_2^{(i+1)}(x_k) \ge V_2^{(i)}(x_k)$ for all $i \in \mathbb{N}$ and all $x_k$. Appendix B applies
  Lemma 4 with $(\eta_1, \eta_2) = (K_1^{(n-1)}, K_2^{(n-1)})$ at step $n$ (where $K_2^{(n-1)} \ne
  K_2^{(n)}$) and with $(\widetilde{\eta}_1, \widetilde{\eta}_2) = (K_1^{(i+1)}, K_2^{(i+1)})$ at
  step $i$ (where $K_1^{(i+1)} \ne K_1^{(i)}$). In multi-dimensional coupled $H_2/H_\infty$ systems
  with nonzero disturbance channels, the cross-coupling between $K_1^{(i)}$ and $K_2^{(i)}$ can
  cause $P_2^{(i)}$ to fail Loewner monotonicity even when exact observability and $H_\infty$
  feasibility hold (as noted in the coupled Riccati analysis of Zhang, Huang, & Xie, *Automatica*
  44(9), 2008).
- **Lean counterexample**: `Papers.arxiv_2311_14992.erratum2_lemv1v2_not_monotone_counterexample`
  (`Papers/arxiv_2311_14992/ErrataWitnesses.lean`, building on
  `Matrix.not_monotone_snd_coupled_gare_iter`) exhibits a $2 \times 2$ SDLTI system
  ($A_1 = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$, $A_2 = 0$,
  $B_1 = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, $C_1 = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$,
  $C_2 = 0$, $C = I_2$, $\gamma = 4$) satisfying $\gamma > 0$, exact observability, and $H_\infty$
  feasibility ($\|\mathcal{L}_0\| \le 7/2 < 4$), for which $V_2^{(4)}(e_0) < V_2^{(3)}(e_0)$
  (`¬ (viMat2 ... 4 - viMat2 ... 3).PosSemidef`).
- **Amended statements**:
  1. Pure-LQR monotonicity when the disturbance channel is absent (`[IsEmpty m₂]`):
     `Papers.arxiv_2311_14992.viIter_empty_m2_monotone` proves
     $V_1^{(i+1)}(x) \le V_1^{(i)}(x)$ and $V_2^{(i)}(x) \le V_2^{(i+1)}(x)$ for all $i$ and $x$.
  2. General sign invariants for arbitrary disturbance dimension:
     `Papers.arxiv_2311_14992.viMat2_posSemidef` ($P_2^{(i)} \ge 0$),
     `Papers.arxiv_2311_14992.viMat2_posDef_of_posDef` ($P_2^{(i)} > 0$ for $i \ge 1$ when
     $Q > 0$), and `Papers.arxiv_2311_14992.viMat1_neg_posSemidef` ($P_1^{(i)} \le 0$ along
     well-defined prefixes) in `Papers/arxiv_2311_14992/ValueIteration.lean`, while global
     convergence in Theorem 2 follows unconditionally in the pure-LQR case via
     `Matrix.stochH2HInftyIter_tendsto_of_isEmpty_m2` and in the general-$m_2$ limit-point case via
     `Matrix.isStabilizingCoupledGARE_of_tendsto_stochH2HInftyIter` without relying on Loewner
     monotonicity.

---

### 3. $H_\infty$-Feasibility Hypothesis in Lemma 6

- **Compiled source location (`arXiv:2311.14992v1`)**: Section III-C, Lemma 6
  (`final_version.tex`, lines 841–846) and Appendix C (lines 1652–1705).
- **Note**: Lemma 6 states without an explicit disturbance-attenuation feasibility
  condition ($\|\mathcal{L}_{K_2}\| < \gamma$) that there exists an upper bound $Y(x_k)$ satisfying
  $0 \le V_2^{(i)}(x_k) \le Y(x_k)$ for all $i \in \mathbb{N}$, and Appendix C invokes Lemma 4 with
  a constant policy pair $(\eta_1, \eta_2)$. Under Assumptions 1 and 2 alone (existence of an
  admissible control and exact observability) with $\gamma > 0$, if $\gamma$ equals the minimal
  achievable perturbation norm $\|\mathcal{L}\|$ so strict $H_\infty$ feasibility fails, every step
  of the recursion can remain strictly well-defined while $V_2^{(i)}(x_k)$ diverges to $+\infty$.
- **Lean counterexample**:
  `Papers.arxiv_2311_14992.erratum3_lemv2youjie_unbounded_without_feasibility`
  (`Papers/arxiv_2311_14992/ErrataWitnesses.lean`) considers the scalar SDLTI system $A_1 = 1/2$,
  $A_2 = 0$, $B_1 = 0$, $C_1 = 1$, $C_2 = 0$, $C = 1$, $\gamma = 2$. Here $\gamma > 0$,
  $(A_1, A_2; C)$ is exactly observable ($C^\top C = 1 > 0$), $K_2 = 0$ is admissible (Assumption 1
  and Assumption 2 both hold), and every iterate $i \in \mathbb{N}$ satisfies
  `Matrix.IsWellDefinedCoupledGARE` with $P_1^{(i)} = -2 + \frac{2}{i+1}$ and
  $\Delta_1(P_1^{(i)}) = 2 + \frac{2}{i+1} > 2$, yet
  $$
    P_2^{(i)} = \frac{2 i^3 + 9 i^2 + 13 i}{6 (i + 1)^2} \ge \frac{i}{3},
  $$
  so $\{V_2^{(i)}(1)\}_{i \in \mathbb{N}}$ has no finite upper bound.
- **Amended statements**: `Papers.arxiv_2311_14992.viVal2_bounded_of_isEmpty_m2` (for the pure
  stochastic LQR specialization `[IsEmpty m₂]` under $Q \ge 0$ and existence of an admissible
  control) and `Papers.arxiv_2311_14992.viVal2_bounded_of_tendsto_iter` (for arbitrary `m₂` when
  the zero-initialized sequence $P_2^{(i)}$ converges entrywise) in
  `Papers/arxiv_2311_14992/ValueIteration.lean` prove existence of $Y \ge 0$ such that
  $0 \le V_2^{(i)}(x) \le x^\top Y x$ for all $i \in \mathbb{N}$ and $x \in \mathbb{R}^n$,
  alongside the exact constant-policy telescoping identity
  `Papers.arxiv_2311_14992.psiMat2_const_eq_sum_iterate` (see also Section 5 for nonzero-sum
  non-existence under single-player $H_\infty$ feasibility).

---

### 4. Subscript and Positive-Definiteness Conditions in Theorem 3

- **Compiled source location (`arXiv:2311.14992v1`)**: Section III-C, Theorem 3 and Eq. (39)
  (`final_version.tex`, lines 875–911).
- **Note**:
  1. Whereas condition 3) of Algorithm 1 (line 592) writes
     $Q_2^{(i+1)}(x_k, u_k^{(i+1)}, v_k^{(i+1)}) - Q_2^{(i)}(x_k, u_k^{(i)}, v_k^{(i)}) <
     r_2(x_k, u_k^{(i+1)}, v_k^{(i+1)})$, Eq. (39) (lines 879 and 898)
     subtracts $Q_1^{(i)}(x_k, u_k^{(i)}, v_k^{(i)})$ instead of $Q_2^{(i)}$, before substituting
     $H_2^{(i)}$ and $P_2^{(i)}$ at lines 902–905. Along zero-initialized iterates where
     $P_1^{(i)} \le 0 \le P_2^{(i)}$, the printed inequality with $Q_1^{(i)}$ cannot hold for any
     $x_k \ne 0$; conversely, if $H_1^{(0)}$ is initialized with a positive state block, the printed
     inequality can hold even when the resulting closed-loop system is unstable.
  2. Line 911 deduces $P_2^{(i)} > 0$ for all $i \in \mathcal{N}_+ = \{0, 1, 2, \dots\}$ from
     Lemma 5, so that $P_2^{(i)}$ serves as a strict Lyapunov matrix. However, at $i = 0$ one has
     $P_2^{(0)} = 0 \not> 0$, and when $Q = C^\top C$ is only positive semidefinite (even under
     exact observability), $P_2^{(1)} = C^\top C$ is also not positive definite.
- **Lean counterexamples**:
  1. `Papers.arxiv_2311_14992.not_qStoppingCondPrinted_of_qBellmanIter` proves that on any
     nonempty state space, whenever $-P_1^{(i)} \ge 0$ and $P_2^{(i)} \ge 0$, the printed condition
     `qStoppingCondPrinted` is never satisfied along `qBellmanIter`.
  2. `Papers.arxiv_2311_14992.erratum4_stopping_printed_and_posdef_counterexample`
     (`Papers/arxiv_2311_14992/ErrataWitnesses.lean`) proves both: (a) on the exactly observable,
     $H_\infty$-feasible scalar system $A_1 = 2, A_2 = 0, B_1 = 1, C_1 = C_2 = 0, C = 1, \gamma = 1$,
     setting $H_1^{(0)} = \mathrm{diag}(2, -1, 1)$ and $H_2^{(0)} = \mathrm{diag}(0, 1, 0)$ satisfies
     `qStoppingCondPrinted` with invertible gain blocks while the extracted closed-loop dynamics
     $x_{k+1} = 2 x_k$ fails `Matrix.IsASMS`; and (b) on the $2 \times 2$ exactly observable,
     $H_\infty$-feasible system $A_1 = \begin{bmatrix} 0 & 2 \\ 0 & 0 \end{bmatrix}$, $A_2 = 0$,
     $B_1 = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, $C_1 = C_2 = 0$, $C = \begin{bmatrix} 1 & 0
     \end{bmatrix}$, $\gamma = 1$, both $P_2^{(0)} = 0$ and $P_2^{(1)} = C^\top C$ fail
     `Matrix.PosDef`.
- **Amended statements**: `Papers.arxiv_2311_14992.isASMS_of_qStoppingCond` (and data-driven
  `Papers.arxiv_2311_14992.isASMS_of_qStoppingCond_dataIter`) in
  `Papers/arxiv_2311_14992/ConvergenceAnalysis.lean` prove that when the Algorithm 1 condition
  `qStoppingCond` (subtracting $Q_2^{(i)}$) holds and $P_2^{(i)} > 0$, the closed-loop system under
  $(u_k^{(i+1)}, v_k^{(i+1)})$ is ASMS with $l_\omega^2$ trajectories; moreover,
  `Papers.arxiv_2311_14992.isASMS_of_qStoppingCond_posDef_obs` (and
  `Papers.arxiv_2311_14992.isASMS_of_qStoppingCond_dataIter_posDef_obs`) establish that when
  $C^\top C > 0$ and $i \ge 1$, $P_2^{(i)} > 0$ holds automatically, so `qStoppingCond` alone
  guarantees closed-loop ASMS.

---

### 5. Non-Existence of Coupled GAREs Under Single-Player $H_\infty$ Feasibility (Lemma 6, Theorem 2)

- **Compiled source location (`arXiv:2311.14992v1`)**: Section II, Assumptions 1–2 and Problem 1
  (`final_version.tex`, lines 229–234 and 259–269), and Section III-C, Lemma 6 /
  Theorem 2 / Appendix C (`final_version.tex`, lines 841–858 and 1652–1705).
- **Note**: Under Assumptions 1 and 2 alone—and even when strengthened with
  single-player $H_\infty$ disturbance-attenuation feasibility ($\exists K_2$ admissible with
  $\|\mathcal{L}_{K_2}\| < \gamma$)—the coupled nonzero-sum GAREs need not admit any stabilizing
  solution $(P_1^*, K_1^*, P_2^*, K_2^*)$. Consequently, Theorem 2's assertion
  that $(u_k^{(i)}, v_k^{(i)})$ and $(Q_1^{(i)}, Q_2^{(i)})$ unconditionally converge to the
  optimal coupled Nash solution of Problem 1 cannot hold universally under single-player
  feasibility alone (such convergence requires additional joint coupled-game existence or iterate
  convergence hypotheses).
- **Lean counterexample**: `Papers.arxiv_2311_14992.erratum5_singlePlayer_feasible_no_coupled_gare`
  (`Papers/arxiv_2311_14992/ErrataWitnesses.lean`, wrapping
  `Matrix.not_exists_stabilizingCoupledGARE_of_singlePlayer_feasible` in
  `PaperLib/Optimization/Control/StochasticH2HInfty/Sharpness.lean`) constructs the $1 \times 1$
  deterministic-coefficient SDLTI system $(A_1, A_2, B_1, C_1, C_2, C) = (9/10, 0, 1, 1, 0, 1/10)$
  with $\gamma = 3/4 > 0$. Here $(A_1, A_2; C)$ is exactly observable ($C^\top C = 1/100 > 0$) and
  $K_2 = -1/10$ is admissible with strict $H_\infty$ norm $\|\mathcal{L}_{K_2}\| \le 18/25 < 3/4 =
  \gamma$ (certified by the Bounded Real Lemma with $P_{\mathrm{BRL}} = 1/10$), yet algebraic
  elimination of the coupled GARE system produces a strictly negative polynomial sum-of-squares
  contradiction on $P_2^* > 0$, proving that no stabilizing coupled GARE solution exists.
- **Amended statements**:
  1. Pure stochastic LQR (`[IsEmpty m₂]`): `Papers.arxiv_2311_14992.exists_stabilizingCoupledGARE_empty_m2`,
     `Papers.arxiv_2311_14992.viVal2_bounded_of_isEmpty_m2`,
     `Papers.arxiv_2311_14992.qLearning_converges_to_optimal_of_isEmpty_m2`, and
     `Papers.arxiv_2311_14992.qDataIter_converges_to_optimal_of_isEmpty_m2` establish global
     convergence to a stabilizing coupled GARE solution ($P_1^* = -P_2^*$) solving Problem 1
     unconditionally under standard Lean axioms.
  2. General disturbance dimension (`m₂` arbitrary):
     `Papers.arxiv_2311_14992.exists_stabilizingCoupledGARE_of_tendsto_iter`,
     `Papers.arxiv_2311_14992.viVal2_bounded_of_tendsto_iter`,
     `Papers.arxiv_2311_14992.qLearning_converges_to_optimal_of_tendsto`, and
     `Papers.arxiv_2311_14992.qDataIter_converges_to_optimal_of_tendsto` prove coupled GARE
     stability, Problem 1 optimality, and policy convergence whenever the zero-initialized coupled
     iterates converge entrywise to a well-defined limit with admissible control and ASMS closed
     loop.
  3. Section IV F-16 autopilot model: `Papers.arxiv_2311_14992.f16_exists_stabilizingCoupledGARE`
     and `Papers.arxiv_2311_14992.f16_exists_stochasticH2HInftySolution` establish existence of a
     stabilizing coupled GARE solution solving Problem 1 constructively via Banach fixed-point
     contraction (`F16FixedPoint.lean`).

## Source & Attribution

- **Title**: *Model-free Reinforcement Learning for ${H_{2}/H_{\infty}}$ Control of Stochastic Discrete-time Systems*
- **Author(s)**: Xiushan Jiang, Li Wang, Dongya Zhao, Ling Shi
- **Copyright**: Copyright © 2023 Xiushan Jiang, Li Wang, Dongya Zhao, Ling Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.14992 (`arXiv:2311.14992v1`, submitted 2023-11-25); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **All modules proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`)** with zero custom axioms or external megatheorems:
  - Section II (`ProblemSetup.lean`, `Optimality.lean`): regulated SDLTI output norm identity,
    stage-cost identities, Bellman one-step splits, finite-gain $l_\omega^2$ stability of ASMS
    driven trajectories (`exists_l2_state_bound_of_isASMS`), Bounded Real Lemma disturbance
    attenuation (`perturbationNormLt_of_isStabilizingCoupledGARE`), coupled GARE Nash saddle-point
    optimality solving Problem 1 (`isStochasticH2HInftySolution_of_isStabilizingCoupledGARE`),
    unconditional coupled GARE existence in the pure stochastic LQR specialization (`[IsEmpty m₂]`,
    `exists_stabilizingCoupledGARE_empty_m2`), and general convergent-iterate optimality
    (`exists_stabilizingCoupledGARE_of_tendsto_iter`).
  - Section III-A (`QFunctions.lean`): augmented state-action-disturbance quadratic Q-matrices
    (`qMat1`, `qMat2`), block identifications (`qBlock_qMat1`, `qBlock_qMat2`), second-moment
    expectation identities, HJB saddle-point characterizations
    (`qMat_hjb_saddle_of_isStabilizingCoupledGARE`), feedback evaluation (`qEvalMat_qMat1`,
    `qEvalMat_qMat2`), and purely model-free gain extraction (`qGain1_qMat`, `qGain2_qMat`).
  - Section III-B (`QLearningAlgorithm.lean`): upper-triangular half-vectorization (`vecs`,
    `vech`, `unvecs`), trace and second-moment inner-product identities (`vech_dotProduct_vecs`,
    `qFuncFromMat_eq_vech_dotProduct_vecs`), TD target identities, full-rank least-squares recovery
    and sample-count lower bound $N \ge p(p+1)/2$ (`leastSquaresVec_mulVec_eq`,
    `leastSquaresVec_isLeast_sqNorm`, `symVecDim_le_of_isUnit_det_transpose_mul_self`), and
    equivalence of the data-driven least-squares update with the Bellman Q-learning step
    (`qDataStep_eq_qBellmanStep`).
  - Section III-C & Appendices A–D (`ValueIteration.lean`, `ConvergenceAnalysis.lean`): equivalence
    of Q-learning with the coupled Riccati iteration (`lem_q_p_riccati`, Lemma 2), exact
    cancellation of probing-noise cross and quadratic terms and least-squares unbiasedness
    (`probingNoise_bellman_cancellation_1`, `probingNoise_bellman_cancellation_2`,
    `probingNoise_leastSquares_unbiased`, `qDataIter_eq_qBellmanIter`, Theorem 1), equivalence of
    Value Iteration with the coupled Riccati iteration and with Q-learning (`lem_vi_p_riccati`,
    `qLearning_dataIter_eq_viIter`, Lemma 3), repaired opponent-fixed comparison inequalities
    (`viVal1_le_psiVal1`, `viVal2_le_psiVal2`, Lemma 4), pure-LQR monotonicity and boundedness plus
    general definiteness invariants and convergent-iterate boundedness (`viIter_empty_m2_monotone`,
    `viMat2_posSemidef`, `viMat2_posDef_of_posDef`, `viMat1_neg_posSemidef`,
    `viVal2_bounded_of_isEmpty_m2`, `viVal2_bounded_of_tendsto_iter`, Lemmas 5–6), value-sum
    non-negativity (`viVal1_add_viVal2_nonneg`, Lemma 7), pure-LQR and general limit-point
    convergence (`qLearning_converges_to_optimal_of_isEmpty_m2`,
    `qLearning_converges_to_optimal_of_tendsto`, `qDataIter_converges_to_optimal_of_isEmpty_m2`,
    `qDataIter_converges_to_optimal_of_tendsto`, Theorem 2), and repaired energy-decrease stopping
    stability (`isASMS_of_qStoppingCond`, `isASMS_of_qStoppingCond_posDef_obs`, Theorem 3).
  - Section IV (`F16FixedPoint.lean`, `F16Autopilot.lean`): 18-dimensional preconditioned Banach
    contraction certification (`exists_stabilizingCoupledGARE_fin3_of_contraction`), third-order
    F-16 autopilot exact observability, zero-control admissibility, and strict disturbance
    attenuation $\|\mathcal{L}_0\| \le 3/4 < 1$ (`f16_feasible_and_observable`), and constructive
    fixed-point existence/localization of a stabilizing coupled GARE solution solving Problem 1
    (`f16_exists_stabilizingCoupledGARE`, `f16_exists_stochasticH2HInftySolution`).
  - Formalization notes witnesses (`ErrataWitnesses.lean`): all five counterexample theorems documented in
    `## Formalization Notes`, including Note 5 showing that single-player $H_\infty$ feasibility does not
    suffice for existence of a stabilizing coupled GARE solution in general nonzero-sum systems.
- **Simulation plots in Section IV**:
  - All mathematical parameters, initial conditions, reference matrices, and probing-noise sequences
    (Cases 1–3) of Section IV are formalized in `F16Autopilot.lean` together with analytic proofs of
    observability, admissibility, disturbance attenuation, and Problem 1 solvability. Empirical
    trajectory plots (`Fig. 1`–`Fig. 9`, whose `.eps` figure files are not included in the arXiv
    source archive) are numerical illustrations and are outside formal theorem scope.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Canonical SDLTI & Coupled GARE Carriers | `PaperLib/Optimization/Control/StochasticH2HInfty/{Basic,Stability,CoupledGARE,MonotoneLQR,Sharpness}.lean` | `Matrix.stochLyapunovMap`, `Matrix.stochClosedLoopOp`, `ProbabilityTheory.IsIndependentWhiteNoise`, `ProbabilityTheory.IsL2Process`, `Matrix.stochStateTrajectory`, `Matrix.IsASMS`, `Matrix.IsAdmissibleCtrl`, `Matrix.IsExactObservable`, `Matrix.PerturbationNormLt`, `Matrix.IsStabilizingCoupledGARE`, `Matrix.stochH2HInftyIter`, `Matrix.stochH2HInftyIter_tendsto_of_isEmpty_m2`, `Matrix.isStabilizingCoupledGARE_of_tendsto_stochH2HInftyIter`, `Matrix.not_exists_stabilizingCoupledGARE_of_singlePlayer_feasible` |
| Section II (Eq. (1), Problem 1) | `Papers/arxiv_2311_14992/ProblemSetup.lean` | `sdltiOutput`, `sdltiOutput_dotProduct_self`, `stageCost1`, `stageCost2`, `perfIndex1`, `perfIndex2`, `IsWorstCaseDisturbance`, `IsStochasticH2HInftySolution` |
| Section II (Eqs. (3)–(7)) | `Papers/arxiv_2311_14992/Optimality.lean` | `exists_l2_state_bound_of_isASMS`, `perturbationNormLt_of_isStabilizingCoupledGARE`, `isStochasticH2HInftySolution_of_isStabilizingCoupledGARE`, `exists_stabilizingCoupledGARE_empty_m2`, `exists_stabilizingCoupledGARE_of_tendsto_iter` |
| Section III-A (Eqs. (8)–(22)) | `Papers/arxiv_2311_14992/QFunctions.lean` | `augVec`, `qMat1`, `qMat2`, `qMat1_quad_expectation_eq`, `qMat2_quad_expectation_eq`, `qEvalMat`, `qGain1`, `qGain2`, `qMat_hjb_saddle_of_isStabilizingCoupledGARE` |
| Section III-B (Eqs. (23)–(32), Algorithm 1) | `Papers/arxiv_2311_14992/QLearningAlgorithm.lean` | `SymUpperIdx`, `vecs`, `vech`, `unvecs`, `vech_dotProduct_vecs`, `tdTarget1`, `tdTarget2`, `leastSquaresVec`, `qBellmanIter`, `qDataStep_eq_qBellmanStep`, `qStoppingCond` |
| Section III-C & Appendices B–D (Algorithm 2, Lemmas 3–7) | `Papers/arxiv_2311_14992/ValueIteration.lean` | `viMat1`, `viMat2`, `lem_vi_p_riccati`, `viVal1_le_psiVal1`, `viVal2_le_psiVal2`, `viIter_empty_m2_monotone`, `viVal2_bounded_of_isEmpty_m2`, `viVal2_bounded_of_tendsto_iter`, `viVal1_add_viVal2_nonneg` |
| Section III-C & Appendix A (Lemma 2, Theorems 1–3) | `Papers/arxiv_2311_14992/ConvergenceAnalysis.lean` | `lem_q_p_riccati`, `probingNoise_leastSquares_unbiased`, `qDataIter_eq_qBellmanIter`, `qLearning_converges_to_optimal_of_isEmpty_m2`, `qLearning_converges_to_optimal_of_tendsto`, `qDataIter_converges_to_optimal_of_isEmpty_m2`, `qDataIter_converges_to_optimal_of_tendsto`, `isASMS_of_qStoppingCond`, `isASMS_of_qStoppingCond_posDef_obs` |
| Section IV (Preconditioned Contraction) | `Papers/arxiv_2311_14992/F16FixedPoint.lean` | `symmMat3`, `rowMat3`, `coupledGAREResidual18`, `coupledGAREDiff18`, `exists_stabilizingCoupledGARE_fin3_of_contraction` |
| Section IV (F-16 Aircraft Autopilot) | `Papers/arxiv_2311_14992/F16Autopilot.lean` | `f16A1`, `f16B1`, `f16C1`, `f16A2`, `f16C2`, `f16_isExactObservable`, `f16_zeroCtrl_isAdmissible`, `f16_zeroCtrl_perturbationNormLt`, `f16_feasible_and_observable`, `f16_exists_stabilizingCoupledGARE`, `f16_exists_stochasticH2HInftySolution` |
| Source Statement Discrepancies | `Papers/arxiv_2311_14992/ErrataWitnesses.lean` | `erratum1_lemfai_unconstrained_counterexample`, `erratum2_lemv1v2_not_monotone_counterexample`, `erratum3_lemv2youjie_unbounded_without_feasibility`, `not_qStoppingCondPrinted_of_qBellmanIter`, `erratum4_stopping_printed_and_posdef_counterexample`, `erratum5_singlePlayer_feasible_no_coupled_gare` |
