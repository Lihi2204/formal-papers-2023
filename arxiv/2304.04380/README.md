# Formalization of arXiv:2304.04380v1

Lean 4 formalization of Jingyi Wang, Ignacio Aravena, and Cosmin G. Petra,
*"A sequential quadratic programming method for nonsmooth stochastic optimization with
upper-$\mathcal{C}^2$ objective"*, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero `sorry`s.

All Lean declarations reside strictly inside `namespace Papers.«arxiv-2304.04380»`.

## Formalization Notes

The following notes record six minor statement discrepancies identified while formalizing the
compiled LaTeX source of Jingyi Wang, Ignacio Aravena, and Cosmin G. Petra,
*"A sequential quadratic programming method for nonsmooth stochastic optimization with
upper-$\mathcal{C}^2$ objective"* (`arXiv:2304.04380v1`). Each entry cites the exact compiled
location in `arXiv:2304.04380v1`, provides a machine-checked counterexample on genuine Euclidean
and probability spaces in `Papers/arxiv-2304.04380/ErrataCounterexamples.lean`, and identifies
the sharp amended statement proved in the formalization.

---

### 1. Subproblem LICQ at `(x_k, x_k + d_k)` vs. LICQ at `x_k` (Lemmas 4.5 and 4.9)

* **Source location (`arXiv:2304.04380v1`)**: `Sections_journal/Algorithm_linesearch.tex`,
  Assumption 4.2 (lines 158–161), Lemma 4.5 (lines 345–372), and Lemma 4.9 (lines 478–490).
* **Note**: Assumption 4.2 assumes LICQ of the constraints $c(x) = 0$ and $x \in C$ at
  every accumulation point $\bar{x}$ of $\{x_k\}$. In the KKT stationarity system of the
  linearized subproblem,
  $$g_k + \alpha_k d_k + \sum_{j=1}^m \lambda_j^{k+1} \nabla c_j(x_k) + v_k = 0,$$
  however, the normal vector $v_k$ belongs to the normal cone $N_C(x_k + d_k)$ at the trial point
  $x_k + d_k$, whereas the constraint gradients $\nabla c_j(x_k)$ are evaluated at $x_k$. Even
  when $x_k$ converges to an interior point $\bar{x} \in \mathrm{int}(C)$ where classical LICQ
  holds unconditionally, the subproblem trial points $x_k + d_k$ may lie on $\partial C$ with a
  nonzero normal cone vector $v_k \in N_C(x_k + d_k)$ positively cancelling
  $\sum_{j=1}^m \lambda_j^{k+1} \nabla c_j(x_k)$, yielding an unbounded sequence of valid
  subproblem multipliers $\{\lambda^{k+1}\}$.
* **Lean counterexample**:
  `Papers.«arxiv-2304.04380».exists_licq_at_x_unbounded_subproblem_multipliers_counterexample`
  (`Papers/arxiv-2304.04380/ErrataCounterexamples.lean`). On $C = [-1, 1] \subset \mathbb{R}$
  with $c(x) = x - 1$ ($H = 0$), constant upper-$\mathcal{C}^2$ objective $r(x) = 0$, and
  $x_k = 0 \in \mathrm{int}(C)$ for all $k$, classical LICQ holds at the unique accumulation point
  $\bar{x} = 0$ and every subproblem has unique feasible step $d_k = 1$
  ($x_k + d_k = 1 \in \partial C$), while $\lambda^{k+1} = -(k+1)$ and $v_k = k \in N_C(1)$
  satisfy the subproblem KKT conditions for all $k$ with $|\lambda^{k+1}| \to \infty$.
* **Formalized statement**: Formulating the constraint qualification on the subproblem pair
  $(x, y)$ (`HasSubproblemLICQ c C x y`: $\sum_j \lambda_j \nabla c_j(x) + v = 0$ with
  $v \in N_C(y)$ implies $\lambda = 0$ and $v = 0$) at every cluster point of
  $\{(x_k, x_k + d_k)\}$ (respectively on feasible subproblem pairs in $C \times C$) makes the
  compactness contradiction argument valid and yields uniform boundedness of $\{\lambda^{k+1}\}$
  and $\{\theta_k\}$ in `eqcons_true_multipliers_bounded` (Lemma 4.5) and
  `eqcons_sto_multipliers_bounded_ae` / `eqcons_sto_multipliers_uniformly_bounded` (Lemma 4.9)
  (`Papers/arxiv-2304.04380/LineSearchBounds.lean`).

---

### 2. Constant `c_β` in the Conditional Cross-Term Bound (Lemma 4.11)

* **Source location (`arXiv:2304.04380v1`)**: `Sections_journal/Algorithm_linesearch.tex`,
  Lemma 4.11 (lines 535–621), specifically the proof step
  at line 617 following eq. (4.38).
* **Note**: Line 614 correctly derives the conditional bound
  $$\mathbb{E}_k[\bar{\beta}_k (g_k - \bar{g}_k)^T d_k]
    \le \nu_k (\pi_u + \mu_k - \pi_l) \mathbb{E}_k[\|g_k - \bar{g}_k\|] \|d_k\|.$$
  Line 617 then sets $c_\beta = \pi_u - \pi_l$ and writes
  "$c_\beta = \pi_u - \pi_l \ge \pi_u + \mu_k - \pi_l \ge 0$", which reverses the inequality
  whenever $\mu_k > 0$ (since $\mu_k \in [0, 1]$ is nonnegative). In particular, when
  $\pi_u = \pi_l$ (so $\pi_u - \pi_l = 0$) and $\mu_k > 0$, the quantity
  $\mathbb{E}_k[\bar{\beta}_k (g_k - \bar{g}_k)^T d_k]$ can be strictly positive, so the bound
  with $c_\beta = \pi_u - \pi_l$ fails.
* **Lean counterexample**:
  `Papers.«arxiv-2304.04380».exists_cBeta_formula_counterexample`
  (`Papers/arxiv-2304.04380/ErrataCounterexamples.lean`). On the two-point fair-coin probability
  space with $\pi_l = \pi_u = 1/2$, $\nu = 1$, $\mu_k = 1/2$, $d = 1$, $g - \bar{g} \in \{\pm 1\}$,
  and $\bar{\beta} \in \{1, 1/2\}$ aligned with the sign of $g - \bar{g}$, we have
  $\nu \pi_l \le \bar{\beta} \le \nu (\pi_u + \mu_k)$ and $\mathbb{E}[\bar{g}] = g$, yet
  $\mathbb{E}[\bar{\beta}(g - \bar{g}) d] = 1/4 > 0 = (\pi_u - \pi_l) \nu \sqrt{M} \|d\|$.
* **Formalized statement**: Since $\mu_k \in [0, 1]$, replacing $c_\beta = \pi_u - \pi_l$ by
  $c_\beta = \pi_u + 1 - \pi_l$ (or the step-dependent bound $\pi_u + \mu_k - \pi_l$) restores
  the inequality $\pi_u + \mu_k - \pi_l \le c_\beta$ for all $k$ while leaving Lemma 4.12,
  Lemma 4.13, Theorem 4.14, and Section 5 intact. Proved in `eqcons_condExp_cross_term_le`
  (`Papers/arxiv-2304.04380/LineSearchSQP.lean`).

---

### 3. Step-Size Lower Bound `\limsup_{k \to \infty} \nu_k > 0` vs. `\liminf_{k \to \infty} \nu_k > 0` (Theorems 4.14 and 5.3)

* **Source location (`arXiv:2304.04380v1`)**: `Sections_journal/Algorithm_linesearch.tex`,
  Theorem 4.14 (lines 819–846), and `Sections_journal/Adaptive_sampling.tex`, Theorem 5.3
  (lines 79–82).
* **Note**: Both theorems state the hypothesis $\limsup_{k \to \infty} \nu_k > 0$ on
  $\nu_k \in (0, 1]$, and the proof of Theorem 4.14 (line 838) deduces from this that
  *"there exists $c_\nu > 0$ such that $\nu_k > c_\nu$ for all $k$"*. However,
  $\limsup_{k \to \infty} \nu_k > 0$ only guarantees that $\nu_k$ exceeds a positive constant
  along a subsequence; a sequence $\nu_k \in (0, 1]$ with $\limsup_{k \to \infty} \nu_k = 1$ can
  have a rapidly decaying odd subsequence so that $\sum_k \nu_k \|\bar{d}_k\|^2 < \infty$ holds
  without $\sum_k \|\bar{d}_k\|^2 < \infty$ or $\|\bar{d}_k\| \to 0$.
* **Lean counterexample**:
  `Papers.«arxiv-2304.04380».exists_limsup_pos_not_bddBelow_pos_counterexample`
  (`Papers/arxiv-2304.04380/ErrataCounterexamples.lean`). Taking $\nu_{2m} = 1$,
  $\nu_{2m+1} = 2^{-(2m+1)}$ and $a_{2m} = 0$, $a_{2m+1} = 1$ gives $\nu_k \in (0, 1]$ with
  $\limsup_{k \to \infty} \nu_k = 1 > 0$, no uniform positive lower bound $c_\nu > 0$, and
  $\sum_{k=0}^\infty \nu_k a_k < \infty$ while $\sum_{k=0}^\infty a_k = \infty$ and $a_k \not\to 0$.
* **Formalized statement**: Replacing $\limsup_{k \to \infty} \nu_k > 0$ by the uniform positive
  lower bound $\exists c_\nu > 0, \forall k, c_\nu \le \nu_k$ (equivalently
  $\liminf_{k \to \infty} \nu_k > 0$ for $\nu_k > 0$) justifies line 838 verbatim and recovers all
  conclusions of both theorems. Proved in `eqcons_sqp_convergence`
  (`Papers/arxiv-2304.04380/LineSearchSQP.lean`) and `adaptive_sqp_convergence`
  (`Papers/arxiv-2304.04380/AdaptiveSampling.lean`).

---

### 4. Strict Inequality `>` at Stationary Iterates `d_k = 0` (Lemma 5.2)

* **Source location (`arXiv:2304.04380v1`)**: `Sections_journal/Adaptive_sampling.tex`,
  Lemma 5.2 (eq. (5.3), lines 25–40 and line 63).
* **Note**: Equation (5.3) states the strict inequality
  $$\mathbb{E}_k[\varphi(x_k, \bar{\theta}_k) - \varphi(x_{k+1}, \bar{\theta}_k)]
    > c_\varphi \nu_k \|d_k\|^2$$
  whenever $c_\varphi > 0$. However, when the deterministic subproblem step vanishes ($d_k = 0$),
  Assumption 5.1 gives $\mathbb{E}_k[\|\bar{g}_k - g_k\|^2] \le \eta \alpha_k \|d_k\|^2 = 0$,
  so $\bar{g}_k = g_k$ and $\bar{d}_k = 0$ almost surely, whence $x_{k+1} = x_k$ and both sides
  of eq. (5.3) equal $0$, violating the strict inequality `0 > 0`. Moreover, even when $d_k \ne 0$,
  the derivation at lines 63–65 combines non-strict `≥` bounds from Lemma 4.12, so strict
  inequality holds with any strictly smaller positive constant $c_\varphi' < c_\varphi$ on the
  event $\{d_k \ne 0\}$.
* **Lean counterexample**:
  `Papers.«arxiv-2304.04380».exists_adaptive_strict_ineq_zero_dir_counterexample`
  (`Papers/arxiv-2304.04380/ErrataCounterexamples.lean`). On $C = [-1, 1] \subset \mathbb{R}$
  with $r(x) = 0$ and $c(x) = x$ at the stationary iterate $x_k = 0$ with $d_k = \bar{d}_k = 0$
  and $\alpha = 4$, $\eta_\beta = 1/2$, $\eta = 1/100$, $\nu = 1$, every hypothesis of Lemma 5.2
  holds with $c_\varphi = \mathrm{cPhiAdaptive}(1/2, 1, 1, 1/100, 4, 0) > 0$, yet both sides of
  eq. (5.3) equal $0$.
* **Formalized statement**: The sharp non-strict inequality
  $$\mathbb{E}_k[\varphi(x_k, \bar{\theta}_k) - \varphi(x_{k+1}, \bar{\theta}_k)]
    \ge c_\varphi \nu_k \|d_k\|^2$$
  holds almost surely everywhere (including $d_k = 0$), and for every $0 < c_\varphi' < c_\varphi$
  with $\nu_k > 0$, the strict inequality
  $\mathbb{E}_k[\varphi(x_k, \bar{\theta}_k) - \varphi(x_{k+1}, \bar{\theta}_k)]
    > c_\varphi' \nu_k \|d_k\|^2$
  holds almost surely on $\{d_k \ne 0\}$. These two statements are proved in
  `adaptive_condExp_merit_decrease_le` and
  `adaptive_condExp_merit_decrease_strict_of_ne_zero`
  (`Papers/arxiv-2304.04380/AdaptiveSampling.lean`).

---

### 5. Damped Step Size `\bar{\beta}_k` and the Line Search Inequality (Lemma 4.4)

* **Source location (`arXiv:2304.04380v1`)**: `Sections_journal/Algorithm_linesearch.tex`,
  Algorithm 2 (steps 7–8, lines 144–147) and Lemma 4.4 (eq. (4.10), lines 274–280 and proof line 341).
* **Note**: Step 7 of Algorithm 2 chooses $\bar{\zeta}_k \in (0, 1]$ by halving from $1$
  until eq. (4.7) (`LineSearchCond`) holds, and Step 8 sets
  $\bar{\beta}_k = \min\{\nu_k \bar{\zeta}_k, \nu_k(\bar{\pi}_k + \mu_k)\}$. Line 341 claims
  that $\bar{\beta}_k \le \min\{\bar{\zeta}_k, \bar{\pi}_k + \mu_k\}$ implies that $\bar{\beta}_k$
  satisfies the threshold bound (4.14) ($0 < \bar{\beta}_k \le \frac{\eta_\beta \alpha_k}{H \bar{\theta}_k m}$)
  and hence eq. (4.10) (`LineSearchCond` at $\bar{\beta}_k$). However, for nonconvex smooth
  constraints $c$, $\bar{\zeta}_k = 1$ may satisfy eq. (4.7) even when
  $\frac{\eta_\beta \alpha_k}{H \bar{\theta}_k m} < 1$, and then damping by $\nu_k \in (0, 1)$
  with $\mu_k = 1$ can produce $\bar{\beta}_k = \nu_k \bar{\zeta}_k \in (\bar{\pi}_k, \bar{\zeta}_k)$
  that violates eq. (4.10).
* **Lean counterexample**:
  `Papers.«arxiv-2304.04380».exists_line_search_damped_beta_counterexample`
  (`Papers/arxiv-2304.04380/ErrataCounterexamples.lean`). On $C = \overline{B}(0, 1) \subset \mathbb{R}^2$
  with $r(y) = -y_0$ and smooth constraint $c(y) = y_1 + y_0^2 (1 - y_0)^2$ ($H = 26$), at
  $x = (0, 0)$ with $g = (-1, 0)$, $d = (1, 0)$, $\alpha = 1$, $\eta_\beta = 1/5$, $\gamma = 1$,
  $\theta = 1$, $\nu = 1/2$, $\mu = 1$, all standing hypotheses (including `HasSubproblemLICQ`)
  hold and Step 7 terminates immediately at $\bar{\zeta} = 1$ (`c(1, 0) = 0`), yielding
  $\bar{\beta} = 1/2$, yet at $x + \frac{1}{2} d = (1/2, 0)$ we have
  $|c(1/2, 0)| = 1/16 > 1/20 = \frac{1}{2} \eta_\beta \alpha \bar{\beta} \|d\|^2$, so eq. (4.10)
  fails.
* **Formalized statement**: Equation (4.10) holds for every $\beta \in [0, 1]$ satisfying
  $H \theta m \beta \le \eta_\beta \alpha$ (in particular for $\beta = \nu \bar{\pi}_k$ with
  $\nu \in [0, 1]$, or whenever backtracking checks eq. (4.10) directly at $\bar{\beta}_k$).
  Proved in `eqcons_line_search_well_defined` and `lineSearchCond_of_mul_piThreshold`
  (`Papers/arxiv-2304.04380/LineSearchBounds.lean`), and used cleanly in `LineSearchSQP.lean` and
  `AdaptiveSampling.lean`.

---

### 6. Finite Stabilization of the Pure-Max Penalty Update (Lemmas 4.5, 4.9, and 4.10)

* **Source location (`arXiv:2304.04380v1`)**: `Sections_journal/Algorithm_linesearch.tex`,
  Algorithm 2 (step 6, line 143), Lemma 4.5 (proof line 369), Lemma 4.9 (lines 478–490), and
  Lemma 4.10 (lines 495 and 524).
* **Note**: Step 6 defines $\bar{\theta}_k = \max\{\bar{\theta}_{k-1}, \|\bar{\lambda}^{k+1}\|_\infty + \gamma\}$.
  Lines 369 and 524 assert that because $\{\theta_k\}$ (resp. $\{\bar{\theta}_k\}$) is
  monotonically non-decreasing and bounded, there exists $N \in \mathbb{N}$ such that
  $\bar{\theta}_k$ is constant for all $k > N$. A bounded non-decreasing real sequence produced
  by a pure `max` update need not stabilize in finitely many steps: if
  $\|\lambda^{k+1}\|_\infty = 1 - 2^{-(k+1)}$ and $\gamma = 1$, $\theta_0 = 1$, then
  $\theta_k = 2 - 2^{-k}$ increases strictly at every iteration.
* **Lean counterexample**:
  `Papers.«arxiv-2304.04380».exists_monotone_max_penalty_not_eventually_const_counterexample`
  (`Papers/arxiv-2304.04380/ErrataCounterexamples.lean`).
* **Formalized statement**: Replacing Step 6 by the standard thresholded $\delta$-increment update
  ($\theta_{k+1} = \theta_k$ if $\|\lambda^{k+1}\|_\infty + \gamma \le \theta_k$, else
  $\max\{\theta_k + \delta, \|\lambda^{k+1}\|_\infty + \gamma\}$ with $\delta > 0$) guarantees
  finite stabilization $\exists N, \forall k \ge N, \theta_k = \theta_N$ whenever $\{\theta_k\}$
  is bounded; proved in `exists_stabilization_of_increment_penalty_update`
  (`Papers/arxiv-2304.04380/LineSearchBounds.lean`). Downstream theorems (`eqcons_sqp_convergence`
  and `adaptive_sqp_convergence`) explicitly assume finite stabilization of $\bar{\pi}_k$
  (`∀ k > N, StronglyMeasurable[ℱ k] (πBar k)`), and `eqcons_step_size_condExp_bounds`
  establishes Part 3 of Lemma 4.10 whenever $\bar{\theta}_k$ is $\mathcal{F}_k$-measurable.

## Source & Attribution

* **Title**: A sequential quadratic programming method for nonsmooth stochastic optimization with
  upper-$\mathcal{C}^2$ objective
* **Authors**: Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
* **Copyright**: Copyright © 2023 Jingyi Wang, Ignacio Aravena, Cosmin G. Petra (retained under the
  source license; prepared by Lawrence Livermore National Laboratory under Contract
  DE-AC52-07NA27344, LLNL-JRNL-846514)
* **Source**: [https://arxiv.org/abs/2304.04380](https://arxiv.org/abs/2304.04380)
  (`arXiv:2304.04380v1`, submitted 2023-04-10)
* **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without
  warranties of any kind (see Section 5 of the
  [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2304.04380/`
  (together with `Papers/arxiv-2304.04380.lean`, this `README.md`) are an
  AI-generated formalization adapted from the source preprint `arXiv:2304.04380v1`. Mathematical
  definitions, assumptions, lemmas, and theorems have been translated into Lean 4, with six
  minor statement discrepancies in the preprint documented in `## Formalization Notes` and accompanied by
  formal counterexamples and repaired statements. No endorsement by, or affiliation with, the
  original authors, Lawrence Livermore National Laboratory, or the U.S. Department of Energy is
  implied.

## Mathematical Scope

This formalization covers the complete theoretical development of the compiled preprint
`arXiv:2304.04380v1` (Sections 2–5):

* **Section 2 — Problem Formulation & Upper-$\mathcal{C}^2$ Variational Background**:
  regular lower and upper subdifferentials, coincidence of the upper regular subdifferential with
  Clarke's subdifferential on weakly concave (upper-$\mathcal{C}^2$) functions, the
  upper-$\mathcal{C}^2$ quadratic inequality, convex normal cones, smooth equality constraints
  with Lipschitz continuous gradients, the exact $\ell_1$ merit function backed by the canonical
  `Optimization.l1Merit` carrier, KKT stationarity conditions, strongly convex quadratic
  subproblem solvability, and uniform multiplier bounds under subproblem LICQ (`Defs.lean`,
  `Foundations.lean`).
* **Section 3 — Simplified Stochastic SQP with Convex Set Constraint**:
  deterministic objective decrease (Lemma 3.3), conditional $L^1$ subgradient error bound
  (Lemma 3.5), conditional $L^1$/$L^2$ search-direction perturbation bounds (Lemma 3.6),
  one-step expected objective decrease (Lemma 3.7), global convergence in expectation
  (Theorem 3.8), almost-sure KKT stationarity of every accumulation point (Theorem 3.9), the
  Robbins–Siegmund supermartingale convergence lemma (Lemma 3.10), and a moving stochastic
  trajectory non-vacuity witness (`ProbabilityTools.lean`, `ConvexSQP.lean`).
* **Section 4 — Stochastic SQP with Equality Constraints and Backtracking Line Search**:
  dyadic step-size threshold $\bar{\pi}_k$ and its measurability, deterministic objective decrease
  along damped steps (Lemma 4.3), finite termination and well-definedness of backtracking line
  search (Lemma 4.4), multiplier and penalty boundedness under subproblem LICQ together with
  finite stabilization under $\delta$-increment penalty updates (Lemmas 4.5 and 4.9), conditional
  subgradient and direction bounds (Lemmas 4.6–4.7), step-size bounds and conditional expectation
  bounds after stabilization (Lemma 4.10), conditional cross-term upper bound with repaired
  constant $c_\beta = \pi_u + 1 - \pi_l$ (Lemma 4.11), one-step conditional merit decrease
  (Lemma 4.12), telescoping expected merit bound (Lemma 4.13), and end-to-end global convergence
  in expectation together with almost-sure KKT stationarity of accumulation points (Theorem 4.14)
  (`LineSearchBounds.lean`, `LineSearchSQP.lean`).
* **Section 5 — Adaptive Sampling SQP**:
  explicit adaptive merit-decrease constant $c_\varphi$ and conditional expected merit decrease
  under the norm-type adaptive variance condition (Lemma 5.2), end-to-end almost-sure KKT
  convergence via a Lyapunov supermartingale construction and Robbins–Siegmund convergence
  (Theorem 5.3), unbiasedness of the sample-variance estimator in eq. (5.6), and a unified moving
  stochastic trajectory non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` jointly instantiating
  Theorems 4.14 and 5.3 (`AdaptiveSampling.lean`, `EqConsWitness.lean`).
* **Section 6 — Numerical Examples (Not Formalized)**:
  Section 6 (`Sections_journal/Examples.tex`) presents two empirical numerical experiments (a
  two-stage joint production/pricing/shipment linear recourse benchmark and a smoothed
  security-constrained AC optimal power flow benchmark) with no formal theorem, lemma, or
  proposition environments; these numerical simulations are outside the scope of this
  formalization.
* **Statement Discrepancies and Formal Counterexamples**:
  Six minor discrepancies in the compiled statements of `arXiv:2304.04380v1` (in Lemmas 4.4,
  4.5/4.9/4.10, 4.11, 5.2, and Theorems 4.14/5.3) are documented in [Formalization Notes](#formalization-notes) with
  machine-checked counterexamples in `ErrataCounterexamples.lean` and sharp amended statements
  proved in `LineSearchBounds.lean`, `LineSearchSQP.lean`, and `AdaptiveSampling.lean`.

## Section-to-Module Map

| Preprint Section (`arXiv:2304.04380v1`) | Lean Module | Key Declarations (`Papers.«arxiv-2304.04380».*`) |
| --- | --- | --- |
| Umbrella re-export | `Papers/arxiv-2304.04380.lean` | Re-exports all nine modules below |
| Core definitions (Secs. 2–5) | `Papers/arxiv-2304.04380/Defs.lean` | `lowerRegularSubdiff`, `upperRegularSubdiff`, `l1Norm`, `meritFun`, `quadModel`, `predDecrease`, `HasLipschitzGradOn`, `IsConvexKKTPoint`, `IsConvexSubproblemKKT`, `IsEqConsKKTPoint`, `IsEqConsSubproblemKKT`, `HasConstrainedLICQ`, `HasSubproblemLICQ`, `LineSearchCond`, `piThreshold`, `cPhiAdaptive` |
| Sec. 2 (`Twostage.tex`) variational & KKT foundations | `Papers/arxiv-2304.04380/Foundations.lean` | `upperC2_ineq`, `upperRegularSubdiff_eq_clarkeGradSubdiff_of_isWeaklyConcave`, `abs_constraint_sub_linear_le`, `isMinOn_quadModel_iff_exists_convexSubproblemKKT`, `existsUnique_convexSubproblem_sol`, `exists_bound_multipliers_of_subproblemLICQ`, `exists_uniform_bound_multipliers_of_subproblemLICQ_on_feasible`, `eqcons_clusterPt_isEqConsKKTPoint` |
| Sec. 3 (`Algorithm_convex.tex`) probability tools & Lemma 3.10 | `Papers/arxiv-2304.04380/ProbabilityTools.lean` | `condExp_sq_ge_sq_condExp`, `ae_condExp_norm_le_sqrt`, `ae_tendsto_zero_of_summable_integral_sq`, `supermartingale_convergence_lemma` (Lemma 3.10), `ae_condExp_inner_sub_eq_zero`, `exists_nontrivial_upperC2_clarke_witness` |
| Sec. 3 (`Algorithm_convex.tex`) convex-set SQP | `Papers/arxiv-2304.04380/ConvexSQP.lean` | `convex_obj_decrease_ge_model_drop` (Lemma 3.3), `convex_condExp_norm_subgrad_le` (Lemma 3.5), `convex_condExp_dir_diff_le` (Lemma 3.6), `convex_condExp_obj_decrease_le` (Lemma 3.7), `convex_sqp_summable_and_tendsto_zero` (Theorem 3.8), `convex_sqp_ae_clusterPt_isConvexKKTPoint` (Theorem 3.9), `exists_nontrivial_convex_sqp_instance` |
| Sec. 4 (`Algorithm_linesearch.tex`) Lemmas 4.3–4.10 | `Papers/arxiv-2304.04380/LineSearchBounds.lean` | `piThreshold_pos_and_le_one`, `measurable_piThreshold`, `eqcons_obj_decrease_ge_model_drop` (Lemma 4.3), `eqcons_line_search_well_defined` (Lemma 4.4), `eqcons_true_multipliers_bounded` (Lemma 4.5), `eqcons_condExp_norm_subgrad_le` (Lemma 4.6), `eqcons_condExp_dir_diff_le` (Lemma 4.7), `eqcons_sto_multipliers_bounded_ae` / `eqcons_sto_multipliers_uniformly_bounded` (Lemma 4.9), `exists_stabilization_of_increment_penalty_update`, `eqcons_step_size_bounds` / `eqcons_step_size_condExp_bounds` (Lemma 4.10) |
| Sec. 4 (`Algorithm_linesearch.tex`) Lemmas 4.11–4.13 & Theorem 4.14 | `Papers/arxiv-2304.04380/LineSearchSQP.lean` | `eqcons_condExp_cross_term_le` (Lemma 4.11), `eqcons_merit_decrease_pointwise`, `eqcons_condExp_merit_decrease_general` / `eqcons_condExp_merit_decrease_le` (Lemma 4.12), `eqcons_telescoping_merit_bound` (Lemma 4.13), `eqcons_sqp_convergence` (Theorem 4.14) |
| Sec. 5 (`Adaptive_sampling.tex`) | `Papers/arxiv-2304.04380/AdaptiveSampling.lean` | `cPhiAdaptive_eq_expanded`, `adaptive_condExp_merit_decrease_le` / `adaptive_condExp_merit_decrease_strict_of_ne_zero` (Lemma 5.2), `adaptive_sqp_convergence` (Theorem 5.3), `sampleMeanVariance_unbiased` (eq. 5.6) |
| Joint Sec. 4 & 5 witness | `Papers/arxiv-2304.04380/EqConsWitness.lean` | `exists_nontrivial_eqcons_adaptive_sqp_instance` |
| Counterexamples for `## Formalization Notes` | `Papers/arxiv-2304.04380/ErrataCounterexamples.lean` | `exists_licq_at_x_unbounded_subproblem_multipliers_counterexample`, `exists_cBeta_formula_counterexample`, `exists_limsup_pos_not_bddBelow_pos_counterexample`, `exists_adaptive_strict_ineq_zero_dir_counterexample`, `exists_line_search_damped_beta_counterexample`, `exists_monotone_max_penalty_not_eventually_const_counterexample` |

## Verification

All modules compile without warnings or `sorry`s and depend only on the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.«arxiv-2304.04380»'
```
