# Policy Evaluation in Distributional LQR (`arXiv:2303.13657v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zifan Wang, Yulong Gao, Siyi Wang, Michael M. Zavlanos, Alessandro Abate, and Karl H. Johansson**, *"Policy Evaluation in Distributional LQR"*, `arXiv:2303.13657v1`.

## Formalization Notes

This section records mathematical discrepancies and adjustments identified during the formalization of **Zifan Wang, Yulong Gao, Siyi Wang, Michael M. Zavlanos, Alessandro Abate, and Karl H. Johansson**, *"Policy Evaluation in Distributional LQR"*, `arXiv:2303.13657v1`, together with their formal counterexamples and amended statements in Lean 4.

---

### 1. Theorem 2 (`3_Main.tex`, Section 3.2, lines 93–173; Eqs. (10)–(15)): CDF Convolution Step, Lipschitzness of $F^K_{x,N}$, and $L_0$-Dependence of $C$

#### Source Location (`arXiv:2303.13657v1`)

- **Statement of Theorem 2** (`3_Main.tex`, Section 3.2, lines 93–100; displayed bound in Eq. (10)):
  Assumes that the probability density functions of $w_k$ exist and are bounded, $\mathbb{E}[w_k^\top w_k] \le \sigma_0^2$, $\mathbb{E}[\|w_k\|_2] \le \mu_0$ for all $k \in \mathbb{N}$, and $\|A_K\|_2 = \rho_K < 1$, and states in Eq. (10) that
  $$\sup_z \bigl|F^K_x(z) - F^K_{x,N}(z)\bigr| \le C \gamma^N,$$
  where $C$ is stated on lines 98–99 to depend only on $A, B, Q, R, K, x, \gamma, \rho_K, \sigma_0, \mu_0$.
- **Proof of Theorem 2** (`3_Main.tex`, lines 102–173; Eqs. (11)–(15)):
  1. **Convolution identity in Eq. (11)** (`3_Main.tex`, lines 104–110): Writing $G^K(x) = G^K_N(x) + Y_N$, the proof writes
     $$\mathbb{P}(G^K_N(x) \le z) - \mathbb{P}(G^K_N(x) + Y_N \le z) = \int_{-\infty}^\infty \mathbb{P}(Y_N = t)\,\bigl(F^K_{x,N}(z) - F^K_{x,N}(z - t)\bigr)\,dt,$$
     which requires $G^K_N(x)$ and $Y_N$ to be independent; however, the third series in $Y_N$ (`3_Main.tex`, lines 119–123),
     $$2 \sum_{k=N}^\infty \gamma^{k+1} w_k^\top P \sum_{\tau=0}^{k-1} A_K^{k-\tau} w_\tau,$$
     explicitly contains the early disturbances $w_0, \dots, w_{N-1}$ (for $\tau < N$) that also determine $G^K_N(x)$.
  2. **Bounded density vs. Lipschitzness of $F^K_{x,N}$ in Eq. (12)** (`3_Main.tex`, lines 111–116, and the Remark on lines 175–177): The proof claims that if the probability density function of $w_t$ exists and is bounded, then the probability density function $f^K_{x,N}$ of $G^K_N(x)$ is bounded by some constant $L_0$, so that $|F^K_{x,N}(z) - F^K_{x,N}(z - t)| \le L_0 |t|$ on $\mathbb{R}$, and the Remark states that these conditions hold for uniform noise.
  3. **Omitted $L_0$-dependence of $C$ (`3_Main.tex`, lines 98–99 and 167–170)**: Although lines 98–99 list only $(A, B, Q, R, K, x, \gamma, \rho_K, \sigma_0, \mu_0)$ as the dependencies of $C$, the proof's constant $C$ on lines 167–170 multiplies the $L^1$ tail bound by the Lipschitz/density bound $L_0$ of $F^K_{x,N}$, which depends on the noise distribution $\mathcal{D}$ itself. Even on the $A_K = 0$ system below ($\gamma = 1/2, P = 5/4, x = 0, \rho_K = 0, \sigma_0 = \mu_0 = 1$), varying $w_k \sim \mathrm{Uniform}(\frac{1}{2}-\varepsilon, \frac{1}{2}+\varepsilon)$ makes $F^K_{0,N}$ $O(\varepsilon^{-1})$-steep and yields $\sup_z |F^K_0(z) - F^K_{0,N}(z)| = 1$ whenever $2^{-N} > 8\varepsilon$, so no $\mathcal{D}$-independent constant $C(A,B,Q,R,K,x,\gamma,\rho_K,\sigma_0,\mu_0)$ can hold uniformly across all bounded-density distributions satisfying the moment bounds.

#### Formal Counterexamples to Theorem 2 Proof Steps

1. **Unconditional Lipschitzness of $F^K_{x,N}$ under bounded uniform density (`3_Main.tex`, lines 111–116 and 175–177)**:
   Consider the 1D LQR system on `Fin 1` with $A = 1/2$, $B = 1$, $Q = 1$, $R = 1$, stabilizing feedback gain $K = -1/2$ (so $A_K = A + B K = 0$ and $\|A_K\|_2 = 0 < 1$), discount factor $\gamma = 1/2$, positive-definite Lyapunov solution $P = Q_K = 5/4 > 0$, initial state $x = 0$, truncation horizon $N = 1$, and i.i.d. disturbances $w_k \sim \mathrm{Uniform}(-1, 1)$ on `Measure.infinitePi` with bounded density $f_w(u) = \frac{1}{2} \mathbf{1}_{[-1,1]}(u) \le 1/2$. Then:
   $$G^K_1(0) = \gamma w_0^\top P w_0 = \frac{5}{8} w_0^2,$$
   whose cumulative distribution function on $(0, 5/8)$ is $F^K_{0,1}(z) = \mathbb{P}\bigl(\frac{5}{8} w_0^2 \le z\bigr) = \sqrt{8z/5}$ with $F^K_{0,1}(0) = 0$. Because $\lim_{z \to 0^+} \frac{\sqrt{8z/5} - 0}{z} = +\infty$, $F^K_{0,1}$ is not globally $L_0$-Lipschitz for any $L_0 \ge 0$.

2. **Independence of $G^K_N(x)$ and $Y_N$ in Eq. (11) (`3_Main.tex`, lines 104–110)**:
   Consider the 1D LQR system on `Fin 1` with $A = B = Q = R = 1$, $K = -1/2$ (so $A_K = 1/2$ and $\|A_K\|_2 = 1/2 < 1$), $\gamma = 1/2$, $P = 10/7 > 0$, $x = 0$, $N = 1$, and i.i.d. disturbances $w_k \sim \mathrm{Uniform}(0, 1)$ on `Measure.infinitePi` (bounded PDF $\le 1$). All moment and stability hypotheses of Theorem 2 hold, yet the cross-noise coupling between $w_0$ and $\{w_t\}_{t \ge 1}$ yields $\mathrm{Cov}(G^K_1(0), Y_1) > 0$, so $G^K_1(0)$ and $Y_1$ are not independent.

These counterexamples are formalized and verified under standard Lean axioms in `Papers/arxiv_2303_13657/Counterexamples.lean` as:
- `Papers.arxiv_2303_13657.uniform_fin_one_returnApprox_one_counterexample`
- `Papers.arxiv_2303_13657.uniform_infinitePi_returnApproxCDF_not_lipschitz`
- `Papers.arxiv_2303_13657.uniform_infinitePi_returnApprox_not_indep_returnTail`

#### Amended Statements and Joint Non-Vacuity in Lean 4

In `Papers/arxiv_2303_13657/TailBounds.lean`, `Papers/arxiv_2303_13657/ApproxBound.lean`, `Papers/arxiv_2303_13657/Counterexamples.lean`, and `Papers/arxiv_2303_13657/RiskAverse.lean`, we prove the exact $L^1$ truncation bound, sharp formulations of the distributional convergence and CDF/CVaR error bounds, and a joint non-vacuity witness:

1. **Exact $L^1$ tail bound (`integral_abs_returnTail_le` in `ApproxBound.lean`, combining Eqs. (13)–(15) from `3_Main.tex` lines 138–170)**:
   Under the paper's moment and stability assumptions ($\|A_K\|_2 \le \rho_K < 1$, $\mathbb{E}[\|w_k\|_2] \le \mu_0$, $\mathbb{E}[w_k^\top w_k] \le \sigma_0^2$, with zero density or Lipschitz assumptions),
   $$\mathbb{E}\bigl[\,|G^K(x) - G^K_N(x)|\,\bigr] = \mathbb{E}|Y_N| \le \left( \frac{\gamma \sigma_0^2 \lambda_{\max}(P)}{1 - \gamma} + \frac{2 \gamma \mu_0 \|P\|_2 \|x\|_2}{1 - \gamma \rho_K} + \frac{2 \gamma \rho_K \mu_0^2 \|P\|_2}{(1 - \gamma)(1 - \rho_K)} \right) \gamma^N.$$
2. **$O(\gamma^N)$ CDF bound under explicit Lipschitzness and tail independence (`theorem2_cdf_approx_bound_of_indepFun` and `theorem2_iSup_cdf_approx_bound_of_indepFun` in `ApproxBound.lean`, with `approxBoundConst P γ ρ_K σ₀ μ₀ L₀ x` tracking the $L_0$-dependence; inhabited on `Measure.infinitePi` with `uniformMeasure 1 2` and $A_K = 0$ by `nonvacuity_theorem2_indep_of_zero_closedLoop` in `Counterexamples.lean`)**:
   When $F^K_{x,N}$ is $L_0$-Lipschitz and $G^K_N(x)$ and $Y_N$ are independent, Eqs. (11)–(12) hold verbatim and give $\sup_{z \in \mathbb{R}} |F^K_x(z) - F^K_{x,N}(z)| \le L_0 \mathbb{E}|Y_N| \le C \gamma^N$ where $C = L_0 C_{\mathrm{tail}}$.
3. **Unconditional $O(\gamma^{N/2})$ CDF bound without independence (`theorem2_cdf_approx_bound_sqrt` and `theorem2_iSup_cdf_approx_bound_sqrt` in `ApproxBound.lean`)**:
   When $F^K_{x,N}$ is $L_0$-Lipschitz (with no independence assumption between $G^K_N(x)$ and $Y_N$), Kolmogorov smoothing gives
   $$\sup_{z \in \mathbb{R}} |F^K_x(z) - F^K_{x,N}(z)| \le 2 \sqrt{L_0 \mathbb{E}|Y_N|} \le 2 \sqrt{C \gamma^N}.$$
4. **Pointwise convergence in distribution and $O(\gamma^N)$ CVaR convergence without Lipschitz or independence assumptions (`tendsto_returnApproxCDF_of_continuousAt` in `ApproxBound.lean`, `abs_exactRiskObjective_sub_approxRiskObjective_le` in `RiskAverse.lean`)**:
   At every continuity point $z$ of $F^K_x$, $\lim_{N \to \infty} F^K_{x,N}(z) = F^K_x(z)$, and for every CVaR level $\alpha \in (0, 1]$,
   $$|\mathcal{C}(K) - \hat{\mathcal{C}}_N(K)| = \bigl|\mathrm{CVaR}_\alpha(G^K(x)) - \mathrm{CVaR}_\alpha(G^K_N(x))\bigr| \le \frac{1}{\alpha} \mathbb{E}|Y_N| \le \frac{C_{\mathrm{tail}}}{\alpha} \gamma^N.$$

---

### 2. Classical LQR Optimal Feedback Gain (`2_Proble.tex`, line 33)

#### Source Location (`arXiv:2303.13657v1`)

In `2_Proble.tex`, line 33, the background discussion of classical discounted LQR writes the optimal feedback gain as
$$K^* = -\gamma (R + \gamma B^\top P B)^{-1} P A,$$
omitting the $B^\top$ factor required for matrix dimension compatibility $p \times n$ when $p \ne n$ and for consistency with the quadratic cross term $-\gamma^2 A^\top P B (R + \gamma B^\top P B)^{-1} B^\top P A$ in the algebraic Riccati equation stated in the same sentence.

#### Amended Formula and Formal Counterexample in Lean 4

- **Conformable optimal gain (`discountedOptimalGain` and `discountedLyapunov_optimalGain_eq_discountedRiccatiRHS` in `Papers/arxiv_2303_13657/Defs.lean`)**:
  We define $K^\star = -\gamma (R + \gamma B^\top P B)^{-1} B^\top P A$, bridge it to `Matrix.lqrGain`, and prove the exact discounted Joseph completion-of-squares identity connecting `closedLoopCostMatrix Q R K^\star + γ • (A_{K^\star}ᵀ * P * A_{K^\star})` to `discountedRiccatiRHS A B Q R γ P`.
- **Formal counterexample (`literalOptimalGain_2_Proble_ne_discountedOptimalGain` in `Papers/arxiv_2303_13657/Counterexamples.lean`)**:
  On the $1 \times 1$ system $A = 1$, $B = 2$, $Q = 5/6 > 0$, $R = 1 > 0$, $\gamma = 1/2 \in (0, 1)$, and positive-definite Riccati solution $P = 1$ (which satisfies `P = discountedRiccatiRHS A B Q R γ P`), the repaired gain $K^\star = -1/3$ yields Schur-stable closed-loop matrix $A_{K^\star} = 1/3$ and solves the discounted Lyapunov equation, whereas the literal `2_Proble.tex` line 33 formula $-\gamma (R + \gamma B^\top P B)^{-1} P A$ evaluates to $-1/6 \ne -1/3$ and fails the Riccati/Lyapunov identity ($13/12 \ne 1$).

## Source & Attribution

- **Title**: *Policy Evaluation in Distributional LQR*
- **Author(s)**: Zifan Wang, Yulong Gao, Siyi Wang, Michael M. Zavlanos, Alessandro Abate, Karl H. Johansson
- **Copyright**: Copyright © 2023 Zifan Wang, Yulong Gao, Siyi Wang, Michael M. Zavlanos, Alessandro Abate, Karl H. Johansson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.13657 (`arXiv:2303.13657v1`); arXiv `math.OC`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, theorems, corollaries, and counterexamples in this directory are formalized inside `namespace Papers.arxiv_2303_13657` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Section 2 (Problem Statement)**: Stochastic linear dynamics $x_{k+1} = A x_k + B u_k + w_k$, linear feedback policies $u_k = K x_k$, closed-loop matrix $A_K = A + B K$, closed-loop stage cost $Q_K = Q + K^\top R K$, discounted Lyapunov equation $P = Q_K + \gamma A_K^\top P A_K$ with unique positive-definite Stein-series solvability (`existsUnique_posDef_isDiscountedLyapunovSol`), discounted control Hessian, optimal feedback gain $K^\star = -\gamma (R + \gamma B^\top P B)^{-1} B^\top P A$ (repairing the missing $B^\top$ factor in `2_Proble.tex` line 33; see `## Formalization Notes` §2 and `literalOptimalGain_2_Proble_ne_discountedOptimalGain`), discounted algebraic Riccati operator, classical LQR expected value function $V^K(x) = x^\top P x + \frac{\gamma}{1-\gamma} \mathrm{tr}(P \Sigma_w)$, almost-sure equivalence of the discounted stage-cost series (`ae_hasSum_closedLoopStageCost_returnExact`), and $\mathbb{E}[G^K(x)] = V^K(x)$ (`integral_returnExact_eq_quadraticValueFunction`).
- **Section 3.1 (Theorem 1 — Exact Expression of the Random Return)**: Closed-form infinite-series expression $G^K(x)$ (Eq. (7)), finite-horizon telescoping identity connecting the discounted stage-cost sum $\sum_{k=0}^{N-1} \gamma^k (x_k^\top Q x_k + u_k^\top R u_k) + \gamma^N x_N^\top P x_N$ to the $N$-step return functional $G^K_N(x)$, pathwise decomposition of $x^\top Q_K x + \gamma G^K(A_K x + v_0)$ into $x^\top P x + T_1 + T_2 + T_3$, index-shift identities under disturbance prepending $\xi = (v_0, w_0, w_1, \dots)$, almost-sure summability under Schur stability (`ae_summable_returnExact_of_isSchurStable`), and distributional Bellman fixed-point equality $G^K(x) \stackrel{D}{=} x^\top Q_K x + \gamma G^K(A_K x + v_0)$ (`returnExact_distributional_bellman_fixed_point`, `returnApprox_distributional_bellman_step`).
- **Section 3.2 (Theorem 2 — Approximate Return & Error Bounds)**: $N$-parameter truncated return $G^K_N(x)$ (Eq. (9)), remainder $Y_N = G^K(x) - G^K_N(x)$, componentwise $L^1$ bounds Eqs. (13), (14), and (15) (`integral_abs_quadNoiseTail_le_eigenvalues₀_zero`, `integral_abs_linearStateTail_le`, `integral_abs_crossNoiseTail_le`), combined $L^1$ tail bound $\mathbb{E}|Y_N| \le C_{\mathrm{tail}} \gamma^N$ (`integral_abs_returnTail_le`), convolution CDF identity Eq. (11) and Lipschitz bound Eq. (12) (`cdf_sub_cdf_add_eq_integral_of_indepFun`, `theorem2_cdf_approx_bound_of_indepFun`, `theorem2_iSup_cdf_approx_bound_of_indepFun`, explicitly tracking the $L_0$-dependence omitted on `3_Main.tex` lines 98–99), unconditional Kolmogorov smoothing bound $\sup_z |F^K_x(z) - F^K_{x,N}(z)| \le 2\sqrt{C\gamma^N}$ without requiring independence of $G^K_N(x)$ and $Y_N$ (`theorem2_cdf_approx_bound_sqrt`, `theorem2_iSup_cdf_approx_bound_sqrt`), pointwise convergence in distribution $\lim_{N \to \infty} F^K_{x,N}(z) = F^K_x(z)$ at all continuity points of $F^K_x$ (`tendsto_returnApproxCDF_of_continuousAt`), formal measure-space counterexamples to the unstated independence and Lipschitz steps (`uniform_infinitePi_returnApproxCDF_not_lipschitz`, `uniform_infinitePi_returnApprox_not_indep_returnTail`), and a joint non-vacuity witness (`nonvacuity_theorem2_indep_of_zero_closedLoop`). See `## Formalization Notes` §1 for details on the proof steps and constant dependencies in Theorem 2.
- **Section 3.3 & Section 4 (Risk-Averse LQR, Algorithm 1 & Numerical Benchmark)**: Value-at-Risk $\mathrm{VaR}_\alpha$ and Conditional Value-at-Risk $\mathrm{CVaR}_\alpha$, risk-neutral reduction $\mathrm{CVaR}_1(Z) = \mathbb{E}[Z]$, Rockafellar–Uryasev variational formula, conditional tail expectation formula, $L^1$ Lipschitz continuity of $\mathrm{CVaR}_\alpha$, exponential convergence $|\mathcal{C}(K) - \hat{\mathcal{C}}_N(K)| \le \alpha^{-1} C_{\mathrm{tail}} \gamma^N$, Algorithm 1 zeroth-order policy gradient iteration (`riskAversePGIter`, `riskAversePGGain`, `riskAverseEvalObj`, `posDef_and_existsUnique_discountedLyapunovSol_perturbedGain`), verification of the scalar benchmark solution $P^\star = \frac{1+\sqrt{61}}{6}$ and $K^\star = \frac{5-\sqrt{61}}{6} \in (-0.4684, -0.4683)$ (`benchmark_scalar_riccati_and_gain`), and joint non-vacuity with continuous `uniformMeasure (-1) 1` disturbances (`nonvacuity_benchmark_distributional_lqr`). Empirical histogram/curve plots in Figures 1–2 are numerical simulation outputs; their underlying analytical benchmark parameters and optimal Riccati gain $K^\star \approx -0.4684$ are verified analytically in `RiskAverse.lean`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Eqs. (1)–(3): LQR dynamics, stage cost, discounted Lyapunov & Riccati equations, classical value function | `Papers/arxiv_2303_13657/Defs.lean` | `closedLoopMatrix`, `closedLoopCostMatrix`, `stageCost`, `closedLoopTrajectory`, `IsDiscountedLyapunovSol`, `discountedControlHessian`, `discountedOptimalGain`, `discountedRiccatiRHS`, `discountedLyapunov_optimalGain_eq_discountedRiccatiRHS`, `quadraticValueFunction`, `quadraticValueFunction_bellman_expectation` |
| Section 2, Eq. (4) & Section 3.1–3.2, Eqs. (7), (9): Exact return $G^K(x)$, truncated return $G^K_N(x)$, finite-horizon telescoping | `Papers/arxiv_2303_13657/Defs.lean` | `quadNoiseTerm`, `linearStateTerm`, `crossNoiseInnerSum`, `crossNoiseTerm`, `returnApproxPath`, `returnExactPath`, `returnTailPath`, `returnApprox`, `returnExact`, `returnTail`, `sum_closedLoopStageCost_add_terminal_eq_returnApproxPath` |
| Section 3.2, Eqs. (13)–(15): $L^1$ truncation tail bounds for quadratic, linear, and cross noise series | `Papers/arxiv_2303_13657/TailBounds.lean` | `quadNoiseTail`, `linearStateTail`, `crossNoiseTail`, `returnTailPath_eq_pow_mul`, `integral_abs_quadNoiseTail_le_eigenvalues₀_zero`, `integral_abs_linearStateTail_le`, `integral_abs_crossNoiseTail_le` |
| Section 2 & Section 3.1: Discounted Lyapunov unique positive-definite solvability & pathwise $T_1, T_2, T_3$ Bellman decomposition | `Papers/arxiv_2303_13657/BellmanDecomposition.lean` | `isSchurStable_smul_sqrt`, `discountedLyapunovSol`, `existsUnique_isDiscountedLyapunovSol`, `existsUnique_posDef_isDiscountedLyapunovSol`, `prependDisturbance`, `bellmanT1`, `bellmanT2`, `bellmanT3`, `bellmanRHSPath`, `bellmanRHS`, `bellmanRHS_returnExactPath_eq_prependDisturbance`, `bellmanRHS_returnApproxPath_eq_prependDisturbance` |
| Section 3.1, Theorem 1 & Eqs. (6)–(7): Exact return & distributional Bellman equation | `Papers/arxiv_2303_13657/ExactReturn.lean` | `identDistrib_seq_prependDisturbance`, `quadNoiseTerm_integrable_and_summable_norm`, `linearStateTerm_integrable_and_summable_norm`, `crossNoiseTerm_integrable_and_summable_norm`, `ae_summable_returnExact_of_isSchurStable`, `returnExact_distributional_bellman_fixed_point`, `returnApprox_distributional_bellman_step` |
| Section 2, Eqs. (3)–(4) & line 63: Stage-cost series equivalence & expectation identity $\mathbb{E}[G^K(x)] = V^K(x)$ | `Papers/arxiv_2303_13657/BellmanExpectation.lean` | `ae_hasSum_closedLoopStageCost_returnExact`, `integrable_returnExact_of_isSchurStable`, `integral_returnExact_eq_quadraticValueFunction` |
| Section 3.2, Theorem 2 & Eqs. (10)–(12): Combined $L^1$ tail bound, CDF approximation bounds, convergence in distribution | `Papers/arxiv_2303_13657/ApproxBound.lean` | `tailL1BoundConst`, `approxBoundConst`, `integral_abs_returnTail_le`, `integrable_returnExact`, `cdf_sub_cdf_add_eq_integral_of_indepFun`, `theorem2_cdf_approx_bound_of_indepFun`, `theorem2_iSup_cdf_approx_bound_of_indepFun`, `theorem2_cdf_approx_bound_sqrt`, `theorem2_iSup_cdf_approx_bound_sqrt`, `tendsto_returnApproxCDF_of_continuousAt` |
| Section 2 (`line 33`) & Section 3.2, Theorem 2 (`## Formalization Notes`): Formal counterexamples & independence non-vacuity witness | `Papers/arxiv_2303_13657/Counterexamples.lean` | `uniform_fin_one_returnApprox_one_counterexample`, `uniform_infinitePi_returnApproxCDF_not_lipschitz`, `uniform_infinitePi_returnApprox_not_indep_returnTail`, `literalOptimalGain_2_Proble_ne_discountedOptimalGain`, `nonvacuity_theorem2_indep_of_zero_closedLoop` |
| Section 3.3 & Section 4: $\mathrm{VaR}_\alpha$, $\mathrm{CVaR}_\alpha$, CVaR truncation bound, Algorithm 1 zeroth-order policy gradient, scalar benchmark $K^\star \approx -0.4684$, joint non-vacuity | `Papers/arxiv_2303_13657/RiskAverse.lean` | `varLevel`, `cvar`, `cvar_one_eq_integral`, `cvar_eq_cond_tail_integral_of_cdf`, `abs_cvar_sub_cvar_le`, `exactRiskObjective`, `approxRiskObjective`, `abs_exactRiskObjective_sub_approxRiskObjective_le`, `tendsto_approxRiskObjective`, `perturbedGain`, `zerothOrderGradEst`, `policyGradientStep`, `riskAversePGIter`, `riskAversePGGain`, `riskAverseEvalObj`, `posDef_and_existsUnique_discountedLyapunovSol_perturbedGain`, `benchmarkPStar`, `benchmarkKStar`, `benchmark_scalar_riccati_and_gain`, `nonvacuity_benchmark_distributional_lqr` |
