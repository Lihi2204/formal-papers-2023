# A Positive Semidefinite Safe Approximation of Multivariate Distributionally Robust Constraints Determined by Simple Functions

Lean 4 formalization of `arXiv:2310.05612v2` (`2025-06-06` revision; originally posted October 2023) by J. Dienstbier, F. Liers, and J. Rolfes.

## Formalization Notes

The notes below record statement discrepancies and structural observations identified while formalizing J. Dienstbier, F. Liers, and J. Rolfes, *A Positive Semidefinite Safe Approximation of Multivariate Distributionally Robust Constraints Determined by Simple Functions*, `arXiv:2310.05612v2` (`2025-06-06` revision), together with the corresponding Lean 4 counterexamples and amended theorems in `Papers.arxiv_2310_05612`.

---

### 1. Missing Matrix Inverse $\Sigma^{-1}$ in the Prose First-Moment Ellipsoid Formula

- **Source location**: Section 2.2 (`problem-setting.tex`, line 118, preceding the first-moment LMI constraint), and Section 4 (`computational_results.tex`, line 25) of `arXiv:2310.05612v2` (`2025-06-06` revision).
- **Description**: Line 118 of `problem-setting.tex` writes the ellipsoidal first-moment uncertainty set as
  $$\varepsilon_{\mu} - (\mathbb{E}_{\mathbb{P}}(t) - \mu)^\top \Sigma (\mathbb{E}_{\mathbb{P}}(t) - \mu) \ge 0, \quad \Sigma \succeq 0,$$
  and states that applying Schur's complement yields the equivalent positive semidefinite block constraint (the first-moment LMI),
  $$\left\langle \begin{bmatrix} \Sigma & t - \mu \\ (t - \mu)^\top & \varepsilon_{\mu} \end{bmatrix}, \mathbb{P} \right\rangle \succeq 0.$$
  For positive definite $\Sigma \succ 0$, the Schur complement of $\begin{bmatrix} \Sigma & \mathbb{E}_{\mathbb{P}}(t) - \mu \\ (\mathbb{E}_{\mathbb{P}}(t) - \mu)^\top & \varepsilon_{\mu} \end{bmatrix} \succeq 0$ involves the inverse covariance matrix $\Sigma^{-1}$ rather than $\Sigma$:
  $$\varepsilon_{\mu} - (\mathbb{E}_{\mathbb{P}}(t) - \mu)^\top \Sigma^{-1} (\mathbb{E}_{\mathbb{P}}(t) - \mu) \ge 0.$$
- **Lean counterexample**: `Papers.arxiv_2310_05612.erratum_firstMoment_ellipsoid_missing_inv` (`ProblemSetting.lean`) constructs a one-dimensional instance on compact $T = [0, 2]$ with $\Sigma = 2 \succ 0$, $\mu = 0$, $\varepsilon_{\mu} = 1 > 0$, and probability measure $\mathbb{P} = \delta_1$ supported on $T$, where the first-moment LMI is positive semidefinite ($1 - 1 \cdot 2^{-1} \cdot 1 = 1/2 \ge 0$) while $\varepsilon_{\mu} - (\mathbb{E}_{\mathbb{P}}(t) - \mu)^\top \Sigma (\mathbb{E}_{\mathbb{P}}(t) - \mu) = 1 - 2 = -1 < 0$.
- **Amended Lean theorems**: `Papers.arxiv_2310_05612.posSemidef_fromBlocks_firstMoment_iff_schur` and `Papers.arxiv_2310_05612.posSemidef_integral_firstMoment_iff_schur` (`ProblemSetting.lean`).

---

### 2. Uncentered Second-Moment LMI vs. Covariance Matrix Upper Bound

- **Source location**: Section 2.2, second-moment LMI constraint (`problem-setting.tex`, lines 130–133, `arXiv:2310.05612v2`, `2025-06-06` revision).
- **Description**: Lines 130–133 state that the second-moment constraint around the nominal mean $\mu$,
  $$\langle -(t - \mu)(t - \mu)^\top, \mathbb{P} \rangle \succeq -\varepsilon_{\Sigma} \Sigma,$$
  holds "equivalently" to $\mathrm{Var}_{\mathbb{P}}(t) \preceq \varepsilon_{\Sigma} \Sigma$. Because
  $$\mathbb{E}_{\mathbb{P}}[(t - \mu)(t - \mu)^\top] = \mathrm{Cov}_{\mathbb{P}}(t) + (\mathbb{E}_{\mathbb{P}}(t) - \mu)(\mathbb{E}_{\mathbb{P}}(t) - \mu)^\top,$$
  the uncentered second-moment LMI always implies $\mathrm{Cov}_{\mathbb{P}}(t) \preceq \varepsilon_{\Sigma} \Sigma$, and the two conditions are equivalent when $\mathbb{E}_{\mathbb{P}}(t) = \mu$. When $\mathbb{E}_{\mathbb{P}}(t) \ne \mu$ (as permitted by the ellipsoidal first-moment constraint with $\varepsilon_{\mu} > 0$), $\mathrm{Cov}_{\mathbb{P}}(t) \preceq \varepsilon_{\Sigma} \Sigma$ does not imply the uncentered second-moment LMI.
- **Lean counterexample**: `Papers.arxiv_2310_05612.erratum_secondMoment_covMatrix_not_iff` (`ProblemSetting.lean`) exhibits a probability measure $\mathbb{P} = \delta_2$ supported on compact $T = [0, 2]$ with $\Sigma = 1 \succ 0$, $\mu = 0$, and $\varepsilon_{\Sigma} = 1 \ge 1$ for which $\mathrm{Cov}_{\mathbb{P}}(t) = 0 \preceq \varepsilon_{\Sigma} \Sigma$, whereas $\langle -(t - \mu)(t - \mu)^\top, \mathbb{P} \rangle - (-\varepsilon_{\Sigma} \Sigma) = -4 + 1 = -3 < 0$.
- **Amended Lean theorems**: `Papers.arxiv_2310_05612.integral_sub_mul_sub_eq_covMatrix_add`, `Papers.arxiv_2310_05612.posSemidef_covMatrix_bound_of_secondMoment`, and `Papers.arxiv_2310_05612.posSemidef_secondMoment_iff_covMatrix_of_mean_eq` (`ProblemSetting.lean`).

---

### 3. Non-Degenerate Gaussian Hypothesis on Compact $T$ in Theorem 1

- **Source location**: Section 3.1, Theorem 1 (`dist-rob-indicator-functions.tex`, lines 92–99, `arXiv:2310.05612v2`, `2025-06-06` revision).
- **Description**: Theorem 1 assumes that $\mathbb{P} \sim \mathcal{N}(\mu, \Sigma)$ is both a strictly positive Radon measure and feasible for the primal moment program on the compact domain $T \subset \mathbb{R}^m$. Under the standing normalization convention $T_1 = T_2 = T$ and $\varepsilon_1 = -1, \varepsilon_2 = 1$ (`problem-setting.tex`, line 140), primal feasibility requires $\mathbb{P}(T) = 1$. However, every non-degenerate Gaussian distribution on $\mathbb{R}^m$ assigns strictly positive probability mass to $T^\complement$, so its restriction to any compact $T \subset \mathbb{R}^m$ has total mass strictly less than $1$ and violates the lower normalization bound $\langle \mathbb{1}_{T_2}^c, \mathbb{P} \rangle \ge 1$. As noted in the proof of Theorem 1 (lines 96–99), zero duality gap only requires primal consistency (existence of a primal-feasible finite Borel measure on compact $T$) together with bounded total mass on $T$.
- **Lean counterexample**: `Papers.arxiv_2310_05612.erratum_gaussian_not_supported_on_compact` (`StrongDuality.lean`) proves that for every compact $T \subseteq \mathbb{R}^1$, mean $\mu$, and nonzero variance $v \ne 0$, the Gaussian measure $\mathcal{N}(\mu, v)$ is strictly positive on nonempty open sets, satisfies $\mathbb{P}(T^\complement) > 0$, and its restriction to $T$ is infeasible for `IsPrimalMomentFeasible` whenever $(T_2 = 1, \varepsilon_2 = 1)$ is included.
- **Amended Lean theorems**: `Papers.arxiv_2310_05612.strong_duality_primal_dual_moment`, `Papers.arxiv_2310_05612.strong_duality_of_unit_confidence`, and non-vacuity witness `Papers.arxiv_2310_05612.exists_joint_strong_duality_witness` (`StrongDuality.lean`).

---

### 4. Boundary Mean $\mu \in \partial T_i$ in Lemma 1 Uniform Dual Bounds

- **Source location**: Section 3.2, Lemma 1 (`dist-rob-indicator-functions.tex`, lines 141–210, `arXiv:2310.05612v2`, `2025-06-06` revision).
- **Description**: Lemma 1 assumes $T_1 = T$, $\varepsilon_1 = -1$, and for $i \in I \setminus \{1\}$, $\mu \in T_i$ if $\varepsilon_i > 0$ and $\mu \notin T_i$ if $\varepsilon_i < 0$, concluding that the quadratic polynomial has a uniform Lipschitz constant across all dual-feasible solutions $(y, Y_1, Y_2)$. For $\varepsilon_i > 0$, the Section 3.1 Urysohn approximation condition requires the continuous function $\mathbb{1}_{T_i}^c$ to satisfy $\mathbb{1}_{T_i}^c(t) \le \mathbb{1}_{T_i}(t)$ on $T$. When $\mu$ lies on the relative boundary $\partial_T T_i$ (so $\mu \in T_i$, yet $\mu \in \overline{T \setminus T_i}$), continuity forces $\mathbb{1}_{T_i}^c(\mu) \le 0 < \varepsilon_i$, so the proof's identity $\tau_i = \mathrm{sign}(\varepsilon_i)\mathbb{1}_{T_i}^c(\mu) = 1 > \varepsilon_i$ (line 208) fails and the feasible dual traces $\mathrm{Tr}(Y_1), \mathrm{Tr}(Y_2)$ and Lipschitz constants can be unbounded. In addition, dividing by $\lambda_{\min}\!\begin{bmatrix}\Sigma & 0 \\ 0 & \varepsilon_\mu\end{bmatrix}$ and $\varepsilon_\Sigma \lambda_{\min}(\Sigma)$ in the trace-bounding steps of the proof uses $\Sigma \succ 0$, $\varepsilon_\mu > 0$, and $\varepsilon_\Sigma > 0$ (stated explicitly in `computational_results.tex`, line 60).
- **Lean counterexample**: `Papers.arxiv_2310_05612.erratum_lemma1_unbounded_trace_on_boundary_mu` (`SafeApproximations.lean`) constructs on $T = [0, 1]$ with $\Sigma = 1 \succ 0$, $\varepsilon_\mu = 1$, $\varepsilon_\Sigma = 1$, $\mu = 0 \in T_3 = [0, 1/2]$, and $\varepsilon_3 = 1/2$ a continuous Urysohn approximator family satisfying every hypothesis of Lemma 1 together with dual-feasible triples $(y, Y_1, Y_2)$ whose traces $\mathrm{Tr}(Y_1), \mathrm{Tr}(Y_2)$ and Lipschitz constants exceed any prescribed bound $M_{\mathrm{bound}}$.
- **Amended Lean theorems**: `Papers.arxiv_2310_05612.trace_bounds_of_continuousDualFeasible` and `Papers.arxiv_2310_05612.uniform_lipschitz_of_continuousDualFeasible` (`SafeApproximations.lean`), proved under $\Sigma \succ 0$, $\varepsilon_\mu > 0$, $\varepsilon_\Sigma > 0$, $\mu \in T$, and $\varepsilon_i \le \mathrm{sign}(\varepsilon_i)\mathbb{1}_{T_i}^c(\mu)$ for all $i \in I$ (which holds whenever $\mu$ lies in the interior where $\mathbb{1}_{T_i}^c(\mu) = 1$ for $\varepsilon_i > 0$ and $\mathbb{1}_{T_i}^c(\mu) = 0$ for $\varepsilon_i < 0$).

---

### 5. Polynomial Sign and Multiplier-Weighted Level Sets in Lemma 2

- **Source location**: Section 3.2, Lemma 2 (`dist-rob-indicator-functions.tex`, lines 135–138 and 223–255, `arXiv:2310.05612v2`, `2025-06-06` revision).
- **Description**: Two sign and weighting conventions differ between the auxiliary definitions and the dual constraint function $f^c$:
  1. Line 135 defines $p_Y(t) := +\left\langle \begin{bmatrix} \Sigma & t - \mu \\ (t - \mu)^\top & \varepsilon_\mu \end{bmatrix}, Y_1 \right\rangle + \langle (t - \mu)(t - \mu)^\top, Y_2 \rangle$, whereas the dual slack $f^c(t)$ in lines 228–232 (and the Section 3.1 dual semi-infinite constraint, lines 73–77) carries a minus sign on the $Y_1$ term and a plus sign on the $Y_2$ term. Because linear parts of the $Y_1$ and $Y_2$ terms can cancel in $p_Y$ while reinforcing in $f^c$, a Lipschitz constant $L$ for $p_Y$ need not bound the polynomial part of $f^c$.
  2. Line 223 defines the level sets $L_h := \{t \in T : \sum_{j=1}^k x_j \mathbb{1}_{X_j}(t) - \sum_{i \in I} \mathrm{sign}(\varepsilon_i)\mathbb{1}_{T_i}(t) = h\}$ without the dual multipliers $y_i \ge 0$ (and lines 251–252 omit $y_i$ from the displayed sum), whereas $f^c(t)$ weights each confidence indicator by $y_i$. Equal unweighted level values $h$ at $t$ and $\bar{t}$ do not imply equal $y_i$-weighted indicator jumps when $y_i \ne 1$.
- **Lean counterexamples**:
  - `Papers.arxiv_2310_05612.erratum_lemma2_paperQuadPoly_sign_mismatch` (`SafeApproximations.lean`) gives an example on $T = [0, 2]$ ($I = \emptyset$, $\delta = 2$, $L = 2$) where `paperQuadPoly` is $2$-Lipschitz and $f(\bar{t}) - L\delta\sqrt{m} \ge 0$ holds at every grid point $\bar{t} \in T_N$, yet $f^c(1) < 0$.
  - `Papers.arxiv_2310_05612.erratum_lemma2_unweighted_levelSet_mismatch` (`SafeApproximations.lean`) gives an example on $T = [0, 1]$ ($Y_1 = 0, Y_2 = 0$, so both polynomials are $0$-Lipschitz) where the unweighted level function is constant on $T$ and $f(\bar{t}) - L\delta\sqrt{m} \ge 0$ holds on $T_N$, yet $f^c(1/2) < 0$.
- **Amended Lean theorems**: `Papers.arxiv_2310_05612.trueDualFunc_nonneg_of_grid` and `Papers.arxiv_2310_05612.dualContinuousFunc_nonneg_of_grid` (`SafeApproximations.lean`), using Lipschitz continuity of `dualQuadPoly` (noting that the analytical trace bound of Proposition 1 bounds both `paperQuadPoly` and `dualQuadPoly` simultaneously) and indicator-cell preservation on $X_j$ and $T_i$ (which holds automatically on `cubeGridFinset` for Theorem 3's grid-aligned boxes via `exists_cubeGrid_same_box_indicator_le`).

---

### 6. Symmetric Hausdorff Distance vs. Point-to-Set Distance in the Box Approximator

- **Source location**: Section 4 (`computational_results.tex`, lines 28–31, `arXiv:2310.05612v2`, `2025-06-06` revision).
- **Description**: Lines 28–30 write the continuous univariate Urysohn upper approximator for $\mathbb{1}_{[x_i^-, x_i^+]}$ as
  $$\mathbb{1}_{[x_i^-, x_i^+]}^c(s) = \frac{d_H(\{s\}, (-\infty, x_i^- - \delta_N] \cup [x_i^+ + \delta_N, \infty))}{d_H(\{s\}, [x_i^-, x_i^+]) + d_H(\{s\}, (-\infty, x_i^- - \delta_N] \cup [x_i^+ + \delta_N, \infty))}$$
  with $d_H(X, Y) := \max\{\sup_{x \in X}\inf_{y \in Y}|x - y|, \sup_{y \in Y}\inf_{x \in X}|x - y|\}$. Because $(-\infty, x_i^- - \delta_N] \cup [x_i^+ + \delta_N, \infty)$ is unbounded, the symmetric Hausdorff distance $d_H(\{s\}, (-\infty, x_i^- - \delta_N] \cup [x_i^+ + \delta_N, \infty))$ is $+\infty$ for every $s \in \mathbb{R}$; moreover, when $x_i^- < x_i^+$ and $s \in [x_i^-, x_i^+]$, $d_H(\{s\}, [x_i^-, x_i^+]) = \max(s - x_i^-, x_i^+ - s) > 0$ rather than $0$. Replacing symmetric $d_H(\{s\}, Y)$ by the point-to-set distance $\mathrm{infDist}(s, Y) = \inf_{y \in Y} |s - y|$ (the directed Hausdorff distance $\sup_{x \in \{s\}}\inf_{y \in Y}|x - y|$) yields the standard Urysohn quotient, which is continuous, takes values in $[0, 1]$, equals $1$ on $[x_i^-, x_i^+]$, vanishes outside $(x_i^- - \delta_N, x_i^+ + \delta_N)$, and satisfies the Section 3.1 Urysohn approximation condition.
- **Lean disproofs**: `Papers.arxiv_2310_05612.hausdorffEDist_singleton_outer_eq_top` and `Papers.arxiv_2310_05612.hausdorffDist_singleton_Icc_pos_of_lt` (`GridAndLipschitz.lean`).
- **Amended Lean declarations**: `Papers.arxiv_2310_05612.directedHausdorffDist_singleton_eq_infDist`, `Papers.arxiv_2310_05612.hausdorffIntervalApprox`, `Papers.arxiv_2310_05612.continuous_hausdorffIntervalApprox`, `Papers.arxiv_2310_05612.indicator_le_hausdorffIntervalApprox`, `Papers.arxiv_2310_05612.hausdorffBoxApprox`, `Papers.arxiv_2310_05612.indicator_le_hausdorffBoxApprox` (`GridAndLipschitz.lean`), and `Papers.arxiv_2310_05612.satisfiesUrysohnApproxOn_hausdorffBoxApprox` (`SafeApproximations.lean`).

---

### 7. Coordinate Bound $\mu_{\min} + \mu_{\max} \le M$ vs. $\mu_{\min} \le M / 2$ in Proposition 1 ($m \ge 2$)

- **Source location**: Section 4, Proposition 1 (`computational_results.tex`, lines 61–96, `arXiv:2310.05612v2`, `2025-06-06` revision).
- **Description**: Proposition 1 assumes $T = [0, M]^m$ and $\mu_{\min} := \min_{i \in [m]} \mu_i \le M / 2$, stating that the quadratic polynomial is Lipschitz on $T$ with constant $L = 2\mathrm{Tr}(Y_1) + (M - \mu_{\min})\mathrm{Tr}(Y_2)2\sqrt{m}$. Step 92 of the proof bounds $|t_j - \mu_j| \le M - \mu_{\min}$ for all $t \in [0, M]^m$ and $j \in [m]$. While $t_j - \mu_j \le M - \mu_j \le M - \mu_{\min}$ always holds on $[0, M]^m$, the lower endpoint $t_j = 0$ requires $\mu_j - 0 \le M - \mu_{\min}$ for every $j$, i.e., $\mu_{\min} + \mu_{\max} \le M$. For $m = 1$ or constant vectors $\mu$ (including $\mu = 0$ in Example 1), $\mu_{\min} = \mu_{\max}$ so $\mu_{\min} \le M / 2$ is equivalent to $\mu_{\min} + \mu_{\max} \le M$; for $m \ge 2$ with distinct entries of $\mu$, $\mu_{\min} \le M / 2$ alone is insufficient.
- **Lean counterexample**: `Papers.arxiv_2310_05612.erratum_prop1_lipschitz_counterexample` (`GridAndLipschitz.lean`) constructs on $m = 2$, $M = 1$, $T = [0, 1]^2$ the vector $\mu = (1/2, 1)^\top \in [0, 1]^2$ (satisfying $\mu_{\min} = 1/2 \le M / 2$) and positive definite $Y_1, Y_2$ such that neither `paperQuadPoly` nor `dualQuadPoly` is Lipschitz on $[0, 1]^2$ with constant $L = 2\mathrm{Tr}(Y_1) + (1 - \mu_{\min})\mathrm{Tr}(Y_2)2\sqrt{2}$.
- **Amended Lean theorems**: `Papers.arxiv_2310_05612.forall_abs_sub_le_sub_inf_iff`, `Papers.arxiv_2310_05612.lipschitzOnWith_paperQuadPoly`, `Papers.arxiv_2310_05612.lipschitzOnWith_dualQuadPoly`, `Papers.arxiv_2310_05612.lipschitzOnWith_paperQuadPoly_of_subsingleton_or_const`, `Papers.arxiv_2310_05612.lipschitzOnWith_dualQuadPoly_of_subsingleton_or_const`, and `Papers.arxiv_2310_05612.lipschitzOnWith_quadPoly_general` (`GridAndLipschitz.lean`).

---

### 8. Width-Only Box Constraints and Full-Cube Lower Corner in the Simplified Bin-Creating Model

- **Source location**: Section 4, simplified bin-creating safe approximation (`computational_results.tex`, lines 103–117 and line 154, `arXiv:2310.05612v2`, `2025-06-06` revision).
- **Description**: In simplifying Theorem 3's mixed-integer semidefinite program to the single-box bin-creating safe approximation, the jump-tracking constraints (23c)–(23h) are omitted, retaining only the width inequality $x_j^+ - x_j^- \ge \delta_N(\sum_{l \in M_\delta} \tilde{b}_{t_0 + l e_j} - 1)$ alongside $x^-, x^+ \in [0, M]^m$. Because this width inequality is invariant under translations of $[x^-, x^+]$ inside $[0, M]^m$, a feasible solution can activate grid variables $\tilde{b}_{\bar{t}} = 1$ in the high-probability region while placing $[x^-, x^+]$ in a disjoint zero-probability region of $[0, M]^m$. Separately, line 154 writes $x_i^- = -1, x_i^+ = 1$ for the full-domain feasible point on $T = [0, 1]^m$ (where line 114 requires $x^- \in [0, 1]^m$, i.e., $x_i^- = 0$).
- **Lean counterexample**: `Papers.arxiv_2310_05612.erratum_binSafeApprox_missing_box_containment` (`BinCreatingWitness.lean`) exhibits a feasible solution of the simplified bin-creating model on $m = 1$, $M = 1$, $N = 2$, $\delta = 1/2$, $b = 1/10$, $L = 1$, $\mu = 0$, $\varepsilon_\mu = 1/100$, $\varepsilon_\Sigma = 1$ with $[x^-, x^+] = [1/2, 1]$ and $\tilde{b}(0) = \tilde{b}(1/2) = 1$, while $\mathbb{P} = \delta_0$ belongs to the moment–confidence ambiguity set and assigns $\mathbb{P}([1/2, 1]) = 0 < 1/10$.
- **Amended Lean theorems**: `Papers.arxiv_2310_05612.isCase2Feasible_of_isBinSafeApproxFeasible` (establishing Case 2 DRO safety under active-cell containment, or directly via the full Theorem 3 MISDP `isCase2Feasible_of_isCase2MISDPFeasible_univ_conf`) and `Papers.arxiv_2310_05612.exists_case2MISDPFeasible_fullCube_of_delta_le` (proving feasibility of the full-cube assignment $x^- = 0, x^+ = (M, \dots, M)$ for the full Theorem 3 MISDP whenever $L\delta_N\sqrt{m} \le 1 - b$, instantiated in two dimensions by `binCreating_misdp_nonvacuous_witness_m2`).

---

### 9. Collapse of Theorem 3's Exact MISDP Jump Constraints to $x^- = 0$ ($m \ge 1$) and the Full Cube ($m \ge 2$)

- **Source location**: Section 3.3, Theorem 3, MISDP jump constraints (23c)–(23h) (`dist-rob-indicator-functions.tex`, `arXiv:2310.05612v2`, `2025-06-06` revision).
- **Description**: `Papers.arxiv_2310_05612.SatisfiesBoxJumpMIP` (`GridAndLipschitz.lean`) faithfully transcribes the exact jump-tracking and sign/empty-set constraints (23c)–(23h) of Theorem 3's mixed-integer semidefinite program on the grid $T_N = (\delta \mathbb{Z})^m \cap [0, M]^m$ with $M = N\delta$. A structural consequence of the paper's exact sign and empty-set constraints (23g)–(23h) is that every feasible assignment forces the lower corner $x^- = 0$ for all $m \ge 1$ and collapses the upper corner to the full cube $x^+ = (M, \dots, M) = (N\delta, \dots, N\delta)$ whenever $m \ge 2$. While `bTilde_eq_box_indicator_of_satisfiesBoxJumpMIP` verifies the exact indicator identity $\tilde{b}_{\bar{t}} = \mathbb{1}_{[x^-, x^+]}(\bar{t})$ on `cubeGridFinset` and `exists_cubeGrid_same_box_indicator_le` relies on this structural rigidity to obtain automatic $\delta\sqrt{m}$ cell preservation without extra grid-alignment hypotheses, Theorem 3's exact MISDP constraints (23g)–(23h) do not admit non-full-cube feasible boxes in dimensions $m \ge 2$.
- **Lean declarations**: `Papers.arxiv_2310_05612.SatisfiesBoxJumpMIP`, `Papers.arxiv_2310_05612.bTilde_eq_box_indicator_of_satisfiesBoxJumpMIP`, `Papers.arxiv_2310_05612.exists_cubeGrid_same_box_indicator_le`, and the private structural lemmas `line_profile_of_satisfiesBoxJumpMIP` and `xPlus_eq_fullCube_of_two_le` (`GridAndLipschitz.lean`), together with `isCase2Feasible_of_isCase2MISDPFeasible_univ_conf` (`SafeApproximations.lean`) and `binCreating_misdp_nonvacuous_witness_m2` (`BinCreatingWitness.lean`).

## Source & Attribution

- **Title**: *A Positive Semidefinite Safe Approximation of Multivariate Distributionally Robust Constraints Determined by Simple Functions*
- **Author(s)**: J. Dienstbier, F. Liers, J. Rolfes
- **Copyright**: Copyright © 2023–2025 J. Dienstbier, F. Liers, J. Rolfes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.05612 (`arXiv:2310.05612v2`, revised `2025-06-06`; originally submitted October 2023); arXiv math.OC, math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2310_05612` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero open-conjecture assumptions.

- **Formalized mathematical content**: Every mathematical definition, optimization formulation, remark, lemma, proposition, theorem, and analytical example property in Sections 1–4 (`introduction.tex`, `problem-setting.tex`, `dist-rob-indicator-functions.tex`, and `computational_results.tex`) is formalized on canonical measure-theoretic, topological, Euclidean, and positive semidefinite matrix spaces (`EuclideanSpace ℝ (Fin m)`, `MeasureTheory.Measure`, `MeasureTheory.RadonSignedMeasure`, `C(T, ℝ)`, `Matrix.SymmFrobenius`, `ProperCone.psdCone`, and `TauCeti.covMatrix`).
- **Empirical benchmark boundary**: The SCIP-SDP and MOSEK numerical solver runtimes and objective-value curves reported in Figure 1 (`computational_results.tex`, lines 123–156) are external computational experiments and are not re-executed in Lean. The analytical full-cube feasibility threshold on line 154 ($\delta_N \le (1 - b) / (L\sqrt{m})$) and a concrete two-dimensional joint Slater and mixed-integer semidefinite witness on the paper's covariance matrix $\Sigma = \begin{pmatrix} 2 & 0.5 \\ 0.5 & 1 \end{pmatrix}$ are proved in `BinCreatingWitness.lean`.
- **Statement discrepancies and structural notes**: Eight statement discrepancies in `arXiv:2310.05612v2` (`2025-06-06` revision) and one structural observation on Theorem 3's exact MISDP constraints are documented in `## Formalization Notes` alongside compiling counterexamples and sharp amended theorems.

## Section-to-Module Mapping

| Paper Section / Source File | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| §1 Introduction (`introduction.tex`, general DRO constraint) | General distributionally robust constraint $\inf_{\mathbb{P} \in \mathcal{P}} \mathbb{E}_{\mathbb{P}}[v(x, t)] \ge b$; singleton stochastic and Dirac point-mass robust reductions | `ProblemSetting.lean`: `IsDROFeasible`, `isDROFeasible_iff_le_sInf`, `isDROFeasible_singleton_iff`, `isDROFeasible_diracImage_iff` |
| §2.1 Problem Formulation (`problem-setting.tex`, simple-function DRO constraint, Case 1 and Case 2 problems) | Multivariate simple functions $\sum_{i=1}^k x_i \mathbb{1}_{X_i}$; Case 1 coefficient optimization; portfolio mean-variance model; Case 2 box optimization on `hypercube x⁻ x⁺`; nonconvexity of box indicators | `ProblemSetting.lean`: `simpleFunc`, `integral_simpleFunc_eq_sum`, `IsSimpleDROFeasible`, `IsCase1Feasible`, `portfolioSimplex`, `concaveOn_neg_diagQuad`, `integral_portfolioReturn_eq`, `hypercube`, `IsCase2Feasible`, `not_convexOn_hypercube_indicator` |
| §2.2–§2.3 Radon Pairing & Moment–Confidence Ambiguity Sets (`problem-setting.tex`, first- and second-moment LMIs and confidence-set bounds) | Signed Radon measure duality pairing $\langle f, \mu \rangle$; probability normalization via $\pm 1$; first-moment Schur complement with $\Sigma^{-1}$; centered second-moment covariance identity; confidence-set bounds | `ProblemSetting.lean`: `radonPairing`, `isProbabilityMeasure_iff_radonPairing_one_bounds`, `firstMomentSymm`, `secondMomentSymm`, `posSemidef_integral_firstMoment_iff_schur`, `integral_sub_mul_sub_eq_covMatrix_add`, `posSemidef_covMatrix_bound_of_secondMoment`, `posSemidef_secondMoment_iff_covMatrix_of_mean_eq` |
| §3.1 Continuous Reformulation, Adjoint Operator & Strong Conic Duality (`dist-rob-indicator-functions.tex`, Urysohn approximation condition, Remark 1, Theorem 1) | Normal-space Urysohn upper/lower approximators; continuous primal moment program; primal and adjoint moment operators ($\mathcal{A}$, $\mathcal{A}^*$) and Riesz uniqueness; dual semi-infinite SDP, weak duality, and zero-gap strong conic duality with primal attainment | `ProblemSetting.lean`: `SatisfiesUrysohnApprox`, `exists_urysohn_upper_approx`, `exists_urysohn_lower_approx`; `StrongDuality.lean`: `IsPrimalMomentFeasible`, `primalMomentOp`, `adjointMomentOp`, `radonPairing_adjointMomentOp_eq_inner`, `eq_adjointMomentOp_of_forall_radonPairing`, `IsDualMomentFeasible`, `dualMomentObj_le_primalMomentObj`, `strong_duality_primal_dual_moment`, `strong_duality_of_unit_confidence` |
| §3.2 Uniform Dual Bounds & Discretized Inner Approximation (`dist-rob-indicator-functions.tex`, Lemma 1, Lemma 2) | Rayleigh–Ritz uniform trace bounds on $Y_1, Y_2$ and uniform Lipschitz bound for the quadratic polynomial; grid discretization and multiplier-weighted level-set inner approximation | `SafeApproximations.lean`: `trace_bounds_of_continuousDualFeasible`, `uniform_lipschitz_of_continuousDualFeasible`, `trueDualFunc_nonneg_of_grid`, `dualContinuousFunc_nonneg_of_grid` |
| §3.3 Tractable SDP & MISDP Safe Approximations (`dist-rob-indicator-functions.tex`, Theorem 2, Theorem 3) | Case 1 finite-dimensional SDP safe approximation; multidimensional grid $T_N = (\delta \mathbb{Z})^m \cap [0, M]^m$, binary jump variables $\Delta^{\pm}$, exact box-indicator characterization $\tilde{b}_{\bar{t}}^i = \mathbb{1}_{[x_i^-, x_i^+]}(\bar{t})$, automatic $\delta\sqrt{m}$ cell density, and Case 2 MISDP safe approximation | `GridAndLipschitz.lean`: `cubeGridFinset`, `SatisfiesBoxJumpMIP`, `bTilde_eq_box_indicator_of_satisfiesBoxJumpMIP`, `exists_cubeGrid_same_box_indicator_le`; `SafeApproximations.lean`: `IsCase1SDPFeasible`, `isCase1Feasible_of_isCase1SDPFeasible`, `isCase1Feasible_trueMoment_of_isCase1SDPFeasible`, `IsCase2MISDPFeasible`, `isCase2Feasible_of_isCase2MISDPFeasible`, `isCase2Feasible_of_isCase2MISDPFeasible_univ_conf`, `isSimpleDROFeasible_trueMoment_of_isCase2MISDPFeasible` |
| §4 Bin-Creating Problem & Explicit Lipschitz / Urysohn Constructions (`computational_results.tex`, Example 1, Proposition 1, simplified bin-creating safe approximation) | Point-to-set distance Urysohn interval/box approximators; Frobenius-to-trace PSD bound and quadratic matrix polynomial Lipschitz constants; spectral analysis of $\Sigma = \begin{pmatrix} 2 & 0.5 \\ 0.5 & 1 \end{pmatrix}$; single-box safe approximation, analytical full-cube threshold, and 2D non-vacuity witness | `GridAndLipschitz.lean`: `hausdorffIntervalApprox`, `hausdorffBoxApprox`, `lipschitzOnWith_quadPoly_general`, `lipschitzOnWith_paperQuadPoly`, `lipschitzOnWith_dualQuadPoly`, `binSigma`, `rayleigh_binSigma_ge`; `BinCreatingWitness.lean`: `IsBinSafeApproxFeasible`, `isCase2Feasible_of_isBinSafeApproxFeasible`, `exists_case2MISDPFeasible_fullCube_of_delta_le`, `binCreating_misdp_nonvacuous_witness_m2` |

## Verification

Build the umbrella target and inspect its axiom footprint from the repository root:

```bash
lake build
lake exe axioms --module Papers.arxiv_2310_05612
```
