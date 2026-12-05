# A Bi-level Globalization Strategy for Non-convex Consensus ADMM and ALADIN

## Formalization Notes

All items below refer to the compiled LaTeX source `TAC.tex` of Xu Du, Jingzhe Wang, Xiaohua Zhou, and Yijie Mao, *"A Bi-level Globalization Strategy for Non-convex Consensus ADMM and ALADIN"* (`arXiv:2309.02660v1`).

### 1. Theorem 3 and Appendix E: Monotonicity of the Lower-Level Lyapunov Function

- **Source location**: `TAC.tex`, Section 4.1, Theorem 3 and Appendix E.
- **Note**: Theorem 3 states that for a KKT point $(y^*, \lambda^*)$ of Problem (7) and general positive definite matrices $B_i \succ 0$, the Lyapunov function
  $$\mathcal{L}(y, \lambda) = \sum_{i=1}^{N} \|y - y^*\|_{B_i}^2 + \sum_{i=1}^{N} \|\lambda_i - \lambda_i^*\|_{B_i^{-1}}^2$$
  is monotonically nonincreasing ($\mathcal{L}(y^+, \lambda^+) - \mathcal{L}(y, \lambda) \le 0$) along the lower-level iterations of Algorithm 1 (`CALADIN-Prox`). In Appendix E, the proof invokes $\sum_{i=1}^{N} \lambda_i = 0$ from the KKT optimality condition of Problem (7). Two hypotheses are omitted:
  1. **Consensus proximal parameter $\beta = 0$ and dual balance $\sum_{i=1}^{N} \lambda_i = 0$**: The KKT condition of Problem (7) implies $\sum_{i=1}^{N} \lambda_i^* = 0$ at the KKT multiplier $\lambda^*$, whereas the consensus QP step (Eqs. (15)–(16)) satisfies $\sum_{i=1}^{N} \lambda_i^+ = \beta(y^+ - y)$. When $\beta > 0$ and $y^+ \ne y$, dual balance is violated and the exact algebraic difference identity (`lyapunovFun_sub_eq` in `LowerLevelLyapunov.lean`) acquires non-vanishing boundary inner products:
     $$\mathcal{L}(y^+, \lambda^+) - \mathcal{L}(y, \lambda) = 4\sum_{i=1}^{N} \langle \lambda_i - \lambda_i^* + B_i(x_i^+ - y), x_i^+ - y^* \rangle - 2\left\langle \sum_{i=1}^{N} \lambda_i^+, y^+ - y^* \right\rangle - 2\left\langle \sum_{i=1}^{N} \lambda_i, y - y^* \right\rangle.$$
  2. **Exact proximal local subproblem stationarity (versus linearized local step Eq. (12))**: Even when $\beta = 0$ and $\sum_{i=1}^{N} \lambda_i = 0$, non-positivity of $4\sum_{i=1}^{N} \langle \lambda_i - \lambda_i^* + B_i(x_i^+ - y), x_i^+ - y^* \rangle$ uses $\lambda_i + B_i(x_i^+ - y) = -\nabla F_i^z(x_i^+)$ (first-order optimality of the exact proximal local minimization subproblem, yielding $-4\sum_{i=1}^{N} \langle \nabla F_i^z(x_i^+) - \nabla F_i^z(y^*), x_i^+ - y^* \rangle \le 0$ by monotonicity of $\nabla F_i^z$ for convex $F_i^z$). In contrast, Algorithm 1's linearized local step Eq. (12) sets $\lambda_i + B_i(x_i^+ - y) = -\nabla F_i^z(y)$ (evaluated at $y$ rather than $x_i^+$), which can overshoot when $\gamma$ is large relative to $B_i$.
- **Compiling Lean counterexamples (`Papers/arxiv_2309_02660/Errata.lean`)**:
  - `erratum_lyapunov_increases_of_pos_beta`: on `EuclideanSpace ℝ (Fin 1)` with $N = 1$, $f_0(x) = \frac{1}{2}\|x\|^2$, $z = 0$, $\gamma = 1$, $B_0 = I_1 \succ 0$, $\beta = 5 > 0$, KKT point $(y^*, \lambda^*) = (0, 0)$, initial $(y, \lambda) = (1, 0)$, and exact proximal minimizer $x_0^+ = \frac{1}{3}$, one step yields $y^+ = \frac{7}{9}$, $\lambda_0^+ = -\frac{10}{9}$, and $\mathcal{L}(y, \lambda) = 1 < \frac{149}{81} = \mathcal{L}(y^+, \lambda^+)$.
  - `erratum_lyapunov_increases_of_linearized_step`: on `EuclideanSpace ℝ (Fin 1)` with $N = 1$, $f_0(x) = \frac{1}{2}\|x\|^2$, $z = 0$, $\gamma = 3$, $B_0 = I_1 \succ 0$, $\beta = 0$, KKT point $(y^*, \lambda^*) = (0, 0)$, and initial $(y, \lambda) = (1, 0)$, Algorithm 1's linearized step `localStepCaladin` (Eq. (12)) yields $x_0^+ = -3$, $y^+ = -7$, $\lambda_0^+ = 0$, and $\mathcal{L}(y, \lambda) = 1 < 49 = \mathcal{L}(y^+, \lambda^+)$.
- **Amended theorems (`Papers/arxiv_2309_02660/LowerLevelLyapunov.lean`)**: `theorem_lyapunov_nonincreasing` and `theorem_lyapunov_strict_decrease_of_strongConvex` establish that when $\beta = 0$, $\sum_{i=1}^{N} \lambda_i = 0$, $(y^*, \lambda^*)$ is a lower-level KKT point, each $x_i^+$ satisfies exact local proximal stationarity $\nabla F_i^z(x_i^+) + \lambda_i + B_i(x_i^+ - y) = 0$, and each $F_i^z$ is convex (respectively $\mu_i$-strongly convex), dual balance $\sum_{i=1}^{N} \lambda_i^+ = 0$ is preserved inductively and $\mathcal{L}(y^+, \lambda^+) - \mathcal{L}(y, \lambda) \le 0$ (respectively $\le -4\sum_{i=1}^{N} \mu_i \|x_i^+ - y^*\|^2$).

### 2. Theorem 2 and Appendix D: Strict Negativity of the Consensus-Step Directional Derivative

- **Source location**: `TAC.tex`, Section 4.1, Theorem 2 and Appendix D.
- **Note**: Theorem 2 asserts strict negativity $\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}] < 0$ whenever $\sigma_i > \|\lambda_i^+\|_\infty$ for all $i$. Appendix D derives
  $$\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}] \le -\sum_{i=1}^{N} \|\Delta\tilde{x}_i\|_{B_i}^2 - \sum_{i=1}^{N} \left(\sigma_i - \|\lambda_i^+\|_\infty\right)\|\Delta\tilde{x}_i\|_1$$
  using exact gradient stationarity $B_i \Delta\tilde{x}_i + \lambda_i^+ + \nabla F_i^z(x_i^+) = 0$ (which holds for exact local subproblem minimization rather than Algorithm 1 Step 2's linearized formula $g_i = B_i(y - x_i^+) - \lambda_i$). Even under exact stationarity, when $x_i^+ = y^+$ for all $i$ ($\Delta\tilde{x} = 0$), the right-hand side and the directional derivative both equal $0$ rather than being strictly negative.
- **Compiling Lean counterexample (`Papers/arxiv_2309_02660/Errata.lean`)**: `erratum_theorem_decrease2_at_consensus` constructs a 1-agent instance on `EuclideanSpace ℝ (Fin 1)` with $x_0^+ = y^+ = 0$ and $\sigma_0 = 1 > 0 = \|\lambda_0^+\|_\infty$ where $\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}] = 0$.
- **Amended theorems (`Papers/arxiv_2309_02660/LowerLevelMerit.lean`)**: `theorem_decrease2_nonpos` proves $\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}] \le 0$ unconditionally under exact stationarity, $B_i \succ 0$, and $\sigma_i > \|\lambda_i^+\|_\infty$, and `theorem_decrease2_strict` establishes $\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}] < 0$ under the additional non-degeneracy hypothesis $\exists i, x_i^+ \ne y^+$ ($\Delta\tilde{x} \ne 0$).

## Source & Attribution

- **Title**: *A Bi-level Globalization Strategy for Non-convex Consensus ADMM and ALADIN*
- **Author(s)**: Xu Du, Jingzhe Wang, Xiaohua Zhou, Yijie Mao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2309.02660 (`arXiv:2309.02660v1`); arXiv math.OC (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers all compiled mathematical definitions, algorithms, lemmas, and theorems in `TAC.tex` (`arXiv:2309.02660v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Problem formulation & bi-level proximal regularization (Section 2)**: non-convex distributed consensus problem (Eq. (1)), augmented Lagrangian (Eq. (2)), classical C-ADMM (Eq. (3)) and C-ALADIN (Eq. (4)), proximal objectives (Eqs. (6)–(7)), strong convexity from weak convexity or Lipschitz gradients, KKT characterization, existence and uniqueness of lower-level global minimizers, and $\ell_1$ merit functions (Eqs. (8)–(11)).
2. **Conservative lower-level updates & algorithms (Section 3 & Appendix A)**: linearized and exact-proximal local primal updates (Eqs. (12)–(13), (32)–(35)), consensus quadratic program (Eq. (15)), closed-form consensus updates (Eqs. (16)–(17)), dual multipliers, monotone $\ell_\infty$ penalty updates, upper-level acceptance rule, `CALADIN-Prox` (Algorithm 1), and `CADMM-Prox` (Algorithm 2).
3. **Lower-level merit & Lyapunov analysis (Section 4.1 & Appendices B–E)**: directional derivatives (Eqs. (18), (20)), Lemma 1, Theorem 1, Theorem 2, Remark 4, and Theorem 3.
4. **Upper-level global convergence (Section 4.2 & Appendix F)**: Theorem 4, telescoping (Eq. (30)), square-summability (Eq. (31)), vanishing step norms, first-order criticality of limit points, and linear contraction rate (Remark 5).

**Scope notes & amended hypotheses**:
- Two statements in Section 4.1 (Theorem 2 strict negativity at $\Delta\tilde{x} = 0$ / approximate $g_i$, and Theorem 3 Lyapunov monotonicity when $\beta > 0$ or under linearized local steps) require sharper hypotheses than stated in the preprint. Both the exact counterexamples and the sharp amended theorems are formalized and documented in `## Formalization Notes`.
- External results cited in passing remarks—finite-step convergence of convex C-ADMM (Shi et al., 2014, cited in Remark 4) and the lower-level linear contraction factor $\delta(z^k)$ (Du & Wang, 2023, cited in Remark 5)—are parameterized via explicit hypotheses rather than assumed as additional axioms.

## Module Map

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | [`Problem.lean`](Papers/arxiv_2309_02660/Problem.lean) | `consensusObj`, `IsConsensusLocalMin`, `IsConsensusCritical`, `augLagrangian`, `IsCadmmStep`, `IsCaladinStep`, `proxObj`, `strongConvexOn_proxObj_of_isWeaklyConvex`, `lowerLevelObj`, `IsLowerLevelKKT`, `existsUnique_isMinOn_lowerLevel`, `subMerit`, `meritFun`, `meritFun_self_const` |
| Section 3 & Appendix A | [`Algorithms.lean`](Papers/arxiv_2309_02660/Algorithms.lean) | `localStepCaladin`, `isMinOn_localStepCaladin_subproblem`, `localStepCadmm`, `localStepCaladinExactProx`, `localStepCaladinIter`, `localStepCadmmExactProx`, `localStepCadmmIter`, `approxSubgrad`, `consensusQPObj`, `consensusStepCaladin`, `isMinOn_consensusQPObj_caladin`, `consensusStepCadmm`, `upperGlobalUpdate`, `IsCaladinProxLowerStep`, `IsCadmmProxLowerStep` |
| Section 4.1 & Appendices B–D | [`LowerLevelMerit.lean`](Papers/arxiv_2309_02660/LowerLevelMerit.lean) | `HasDirDerivAt`, `dirDeriv`, `hasDirDerivAt_l1Norm_sub`, `hasDirDerivAt_meritFun_consensusIncrement`, `dirDeriv_meritFun_consensusIncrement` (Lemma 1), `theorem_decrease1_caladin`, `theorem_decrease1_cadmm` (Theorem 1), `theorem_decrease2_nonpos`, `theorem_decrease2_strict` (Theorem 2), `meritFun_const_lt_self_of_lowerLevelObj_lt` (Remark 4) |
| Section 4.1 (Theorem 3) & Appendix E | [`LowerLevelLyapunov.lean`](Papers/arxiv_2309_02660/LowerLevelLyapunov.lean) | `lyapunovFun`, `posDef_inv_of_posDef`, `caladin_midpoint_eq`, `lyapunovFun_sub_eq`, `theorem_lyapunov_nonincreasing`, `theorem_lyapunov_strict_decrease_of_strongConvex` (Theorem 3) |
| Section 4.2 & Appendix F | [`GlobalConvergence.lean`](Papers/arxiv_2309_02660/GlobalConvergence.lean) | `theorem_global_convergence_strict`, `theorem_global_convergence_of_isMinOn` (Theorem 4), `meritFun_telescoping`, `tendsto_meritFun_self_of_bddBelow`, `summable_step_norm_sq`, `tsum_step_norm_sq_le`, `exists_forall_step_norm_sq_le`, `isConsensusCritical_of_tendsto_lowerLevel_min`, `linear_rate_of_contraction` (Remark 5) |
| Section 4.1 formalization notes & Non-Vacuity | [`Errata.lean`](Papers/arxiv_2309_02660/Errata.lean) | `erratum_lyapunov_increases_of_pos_beta`, `erratum_lyapunov_increases_of_linearized_step`, `erratum_theorem_decrease2_at_consensus`, `nonvacuity_joint_intended_domain` |
