# Collision Avoidance using Iterative Dynamic and Nonlinear Programming with Adaptive Grid Refinements (`arXiv:2311.03148v3`)

Lean 4 (`v4.36.0`) formalization of the problem formulations, Bellman recursion, inverse space
mapping, adaptive state-space grid refinements, Algorithm 1 coupling, and 18-dimensional satellite
manipulator benchmark from Rebecca Richter, Alberto De Marchi, and Matthias Gerdts, *Collision
Avoidance using Iterative Dynamic and Nonlinear Programming with Adaptive Grid Refinements*.

## Formalization Notes

All notes below pertain strictly to the compiled LaTeX source of `arXiv:2311.03148v3`
(`main.tex`, Rebecca Richter, Alberto De Marchi, and Matthias Gerdts,
*Collision Avoidance using Iterative Dynamic and Nonlinear Programming with Adaptive Grid
Refinements*, 2024 European Control Conference, pp. 52–57). Each entry documents a statement
discrepancy under the paper's stated assumptions together with its Lean counterexample and repaired
formulation.

### 1. Discrete time grid inclusive sum (`Text/dynamic_programming.tex`, line 36)

- **Source text**: For $h \in \mathbb{H} \subset \mathbb{R}_+^M$, the discrete time grid
  $\mathbb{G}_\tau$ is defined by $\tau_i = \sum_{j=0}^i h_j$ for $i = 0, \dots, M$.
- **Note**: Because $h \in \mathbb{R}_+^M$ has $M$ entries indexed $0, \dots, M - 1$, the
  inclusive sum $\sum_{j=0}^i h_j$ references an undefined entry $h_M$ at $i = M$, and at $i = 0$
  yields $\tau_0 = h_0 \ne 0$ whenever $h_0 > 0$, contradicting the initial-time convention
  $\tau_0 = 0$ used in $w_h(\tau_0) = \Omega(x_0)$ and the timestamp scaling $T \tau_j / \tau_M$.
- **Counterexample**: `Papers.arxiv_2311_03148.erratum_time_grid_inclusive_sum`
  (`Papers/arxiv_2311_03148/OverallProblem.lean`) exhibits `M = 1` with constant step `1`, where
  `h 0 = 1 > 0` defines a step sequence in `stepSeqSet 1 1 2`, yet `literalTimeGrid h 0 ≠ 0` and
  `literalTimeGrid h (Fin.last 1) ≠ cumTimeGrid h' (Fin.last 1)`.
- **Formalized statement**: `Papers.arxiv_2311_03148.cumTimeGrid` defines the exclusive prefix sum
  $\tau_i = \sum_{j < i} h_j$, proving `cumTimeGrid_zero` ($\tau_0 = 0$), `cumTimeGrid_succ`
  ($\tau_{i+1} = \tau_i + h_i$), and `cumTimeGrid_last` ($\tau_M = \sum_{j=0}^{M-1} h_j$).

### 2. Decoupled horizon choice in the approximate DP Bellman recursion (`Text/dynamic_programming.tex`, line 57)

- **Source text**: Equation (4) writes
  $$
  \vartheta(\tau_\ell, w_\ell) := \min_{v_{h,\ell} \in \mathbb{G}_v,\, h \in \mathbb{H}}
  \Bigl\{ \rho h_\ell \mathcal{P}(w_\ell) + \sum_{j=1}^{2^{n_w}} \gamma_j(\bar{f}_{h,\ell}(w_\ell, v_{h,\ell}))\, \vartheta\bigl(\tau_{\ell+1}, \Pi_j^{\ell+1}[\bar{f}_{h,\ell}(w_\ell, v_{h,\ell})]\bigr) \Bigr\}.
  $$
- **Note**: Minimizing independently at each stage $\ell$ over the entire sequence
  $h \in \mathbb{H} = \{h \in \mathbb{R}_+^M \mid \sum_{i=0}^{M-1} h_i \in [T_{\min}, T_{\max}]\}$
  allows each stage $\ell$ to select a different sequence $h^{(\ell)} \in \mathbb{H}$ with
  $h^{(\ell)}_\ell = 0$ (putting all positive horizon mass in other coordinates $i \ne \ell$), while
  still using only the single step $h^{(\ell)}_\ell = 0$. Consequently, the literal recursion can
  collapse strictly below the discrete DP minimum of Equation (3) whenever $M \ge 2$
  and $\mathbb{H}$ contains sequences with a zero component (note that line 67 of the same section
  observes that in practice one restricts individual steps via $T_{\min}/M \le h_i \le T_{\max}/M$).
- **Counterexample**: `Papers.arxiv_2311_03148.erratum_ul_approx_value_function_decoupled_horizon`
  (`Papers/arxiv_2311_03148/DiscreteDP.lean`) constructs a $2$-step $1\text{D}$ instance with
  $T_{\min} = 1$, $T_{\max} = 2$, $\rho = 1$, $X = [0, 1]$, $\Omega = b = \mathrm{id}$,
  $g \equiv 1$, $\bar{f} \equiv 1$, $x_0 = 0$, and exact interpolation, proving that
  `IsDiscDPFeasible` is nonempty and every feasible trajectory has `1 ≤ discDPCost`, yet
  `literalApproxDPValue ... 2 0 = 0`.
- **Formalized statement**: `Papers.arxiv_2311_03148.approxDPValue` and
  `Papers.arxiv_2311_03148.approxDPStage` minimize at each stage over a per-step admissible set
  `H_step : Set ℝ`. Theorems `approxDPStage_le_rollout`,
  `approxDPStage_zero_le_discDPCost_of_box` (with `H_step = Set.Icc (T_min / M) (T_max / M)`), and
  `exists_optimal_trajectory_of_finset` establish that the decoupled-step Bellman value bounds
  every rollout cost from below and recovers an optimal discrete DP trajectory on finite grids.

### 3. Omitted terminal condition in obstacle-free `HDP` transfer (`Text/nonlinear_programming.tex`, line 27)

- **Source text**: "Therefore, if the generated trajectory happens to avoid obstacles, then it is a
  valid solution to the original problem (1), up to the NLP discretization and
  tolerance."
- **Note**: Formulation (HDP) enforces the waypoint constraints
  $p_j(x(T\tau_j/\tau_M)) = 0$ for $j = 0, \dots, M$ (e.g., $p_j(x) = \Omega(x) - w_j$) rather
  than the high-dimensional terminal condition $b(x(T)) = 0$ of Equation (1). Because
  the dimensional projection $\Omega \colon X \to W$ is generally non-injective, satisfying
  $\Omega(x(T)) = w_M$ even when $w_M$ admits some point $y \in X$ with $\Omega(y) = w_M$ and
  $b(y) = 0$ does not guarantee $b(x(T)) = 0$.
- **Counterexample**: `Papers.arxiv_2311_03148.erratum_hdp_without_terminal_condition`
  (`Papers/arxiv_2311_03148/TrajectoryNLP.lean`) exhibits a $2$-state trajectory $x(t) = (t, t)$
  with $\Omega(x_0, x_1) = x_0$, $b(x_0, x_1) = (x_0 - 1, x_1)$, $g \equiv 0$, and $T = 1$, where
  `IsHDPFeasible`, obstacle avoidance, and existence of $y = (1, 0) \in X$ satisfying
  $\Omega(y) = w_1$ and $b(y) = 0$ all hold, yet $b(x(1)) \ne 0$ and `¬ IsOverallFeasible`.
- **Formalized statement**: `Papers.arxiv_2311_03148.isOverallFeasible_of_isHDPFeasible` adds the
  explicit terminal condition `b (x T) = 0`, and
  `Papers.arxiv_2311_03148.isOverallFeasible_of_isHDPFeasible_of_terminal_imp` establishes overall
  feasibility whenever $\tau_M \ne 0$ and the final waypoint constraint enforces $b(z) = 0$ on $X$.

### 4. Empty splitting set in the displayed state-grid update (`Text/splitting.tex`, lines 9, 27, 31)

- **Source text**: Line 31 writes the formal grid update $\mathbb{G}_w^j \gets \bigcup_{c \in \mathbb{K}_w^j} \mathcal{S}_w^j(c)$, where line 9 defines $\mathcal{S}_w^j(c)$ as returning the grid extended by the points from splitting $c$; line 27 (Equation (6)) defines $\mathbb{K}_w^j$ using $\tau \in [\tau_{j-1}, \tau_{j+1}]$ for $j = 0, \dots, M$.
- **Note**: When $\mathbb{K}_w^j = \emptyset$ (for time indices outside the active window of
  any failed or colliding waypoint), an indexed union over $\mathbb{K}_w^j$ alone evaluates to
  $\emptyset$ if $\mathcal{S}_w^j(c)$ supplies newly generated splitting points rather than the whole
  grid. In addition, the endpoints $\tau_{j-1}$ and $\tau_{j+1}$ in line 27 exceed `0..M` at the
  boundaries $j = 0$ and $j = M$ (and line 20's half-open search $\tau_{j-1} < \tau_k \le \tau_j$
  excludes $\tau_k = \tau_0 = 0$).
- **Counterexample**: `Papers.arxiv_2311_03148.erratum_literal_grid_update_empty`
  (`Papers/arxiv_2311_03148/AdaptiveGrid.lean`) verifies that `literalRefineGrid ∅ split = ∅`
  for a nonempty grid `{0}`, whereas `refineGrid {0} ∅ split = {0}`.
- **Formalized statement**: `Papers.arxiv_2311_03148.splittingCellSet` clamps boundary indices to
  `⟨j.1 - 1, _⟩` and `⟨min (j.1 + 1) M, _⟩` (agreeing with the literal endpoints on interior steps
  in `splittingCellSet_interior_iff`), `Papers.arxiv_2311_03148.refineGrid` forms
  `G ∪ ⋃ c ∈ K, split c` (`subset_refineGrid`), and
  `Papers.arxiv_2311_03148.exists_refined_pair_of_mem_waypoints` uses closed subintervals
  `[τ k.castSucc, τ k.succ]` covering `[0, τ_M]`.

### 5. Initial node `i = 0` omitted in Algorithm 1 termination check (`Alg/Algorithm.tex`, lines 8–9)

- **Source text**: Lines 8–9 of `Alg/Algorithm.tex` (step labeled `algstep:constraintevaluation`
  and the following step) test $\forall i \in \{1, \dots, N\}\, g(x_i) \le 0$ for termination and
  extract colliding waypoints with $g(x_k) > 0$.
- **Note**: Omitting $i = 0$ from the termination test allows Algorithm 1 to return a
  trajectory whose initial state violates the collision constraint ($g(x_0) \not\le 0$), even when
  inverse space mapping succeeded at $w_0 = \Omega(x_0)$ via a distinct collision-free point $y$
  in the non-injective fiber $\Omega^{-1}(w_0) \cap X$. (In the subsequent waypoint-extraction
  step, the printed condition $g(x_k) > 0$ for vector-valued $g$ intends failure of
  $g(x_i) \le 0$, i.e. $\neg(g(x_i) \le 0)$.)
- **Counterexample**: `Papers.arxiv_2311_03148.erratum_algorithm1_skips_i0`
  (`Papers/arxiv_2311_03148/Algorithm.lean`) constructs a $1$-step $2\text{D} \to 1\text{D}$
  instance where `IsDiscDPFeasible`, inverse space mapping at both waypoints (via $y = (0, 1)$ at
  $w_0 = (0)$), `IsDiscHDPFeasible`, and `∀ i : Fin 2, 0 < i.1 → IsCompNonpos (g (xSeq i))` all
  hold, yet `¬ IsCompNonpos (g (xSeq 0))`.
- **Formalized statement**: `Papers.arxiv_2311_03148.IsIDNPStep` checks
  `∀ i : Fin (N + 1), IsCompNonpos (g (xSeq i))` across all nodes $0, \dots, N$ on termination and
  uses `¬ IsCompNonpos (g (x i))` in `collidingNLPWaypoints`.

## Source & Attribution

- **Title**: *Collision Avoidance using Iterative Dynamic and Nonlinear Programming with Adaptive Grid Refinements*
- **Authors**: Rebecca Richter, Alberto De Marchi, and Matthias Gerdts
- **Copyright**: Copyright © 2023 the authors (retained under the Creative Commons license below).
- **Source**: [https://arxiv.org/abs/2311.03148](https://arxiv.org/abs/2311.03148) (`arXiv:2311.03148v3`; 2024 European Control Conference (ECC), Stockholm, Sweden, pp. 52–57; DOI: `10.23919/ECC64448.2024.10591064`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source material and this adapted work are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2311_03148.lean`, `Papers/arxiv_2311_03148/*.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating and formalizing the mathematical problem formulations, operators, structural theorems, and concrete witnesses into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization is proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms (`#print axioms` / `lake exe axioms`).

The source paper introduces an empirical hybrid DP/NLP algorithm (`Algorithm 1`) and evaluates it
numerically in C++ using external solvers (`IPOPT` with `HSL`, `Ifopt`, and `autodiff`). Because
the paper does not assert or prove a global convergence theorem for Algorithm 1 or supply full
closed-form multibody equations of motion for the Lagrangian mass/force matrices
$M(\tilde{q}, \dot{\tilde{q}})$ and $\tilde{f}(\tilde{q}, \dot{\tilde{q}}, \tilde{u}_q)$, the
scope of this formalization covers:

1. Exact Euclidean-space (`EuclideanSpace ℝ (Fin n)`) formulations of the continuous-time
   overall feasibility problem (1), the low-dimensional DP problem (`LDP`),
   the Mayer and penalty functions $\mathcal{M}$ and $\mathcal{P}$ (Equation (2)), the
   time-discretized DP problem (Equation (3)), the approximate DP Bellman recursion (Equation (4)),
   the continuous and discretized high-dimensional NLP (`HDP`), the inverse space-mapping problem
   (Equation (5)), the adaptive cube-grid splitting operators (Equation (6)), and Algorithm 1 step
   semantics.
2. Rigorous mathematical theorems connecting the components: Lipschitz continuity and compact
   attainment of $\mathcal{M}$ and $\mathcal{P}$, continuous projection optimality from overall
   feasibility to `LDP`, Bellman rollout lower bounds and finite-grid attainment/optimality,
   slack elimination and uniqueness in inverse space mapping, strict penalty positivity on failed
   space-mapping queries, paired-grid monotonicity under adaptive splitting, and soundness of
   terminated Algorithm 1 iterates.
3. Concrete non-degenerate intended-domain witnesses, including a 2D collision-avoiding trajectory,
   a 2D-to-1D projection optimality witness, a 3D Section 5 cube-grid refinement witness, a
   two-iteration adaptive refinement execution, and an end-to-end 18-state satellite-manipulator
   benchmark trajectory jointly satisfying `IsOverallFeasible`, `IsLDPFeasible` (`ldpCost = 0`),
   `IsDiscDPFeasible` (`M = 20`, `discDPCost = 0`), `IsHDPFeasible`, `IsSpaceMappingFeasible` at
   all 21 waypoints, and `N = 200` NLP grid embedding (using diagonal mass matrix `M` and explicit
   3D forward kinematics `satelliteTCP`, parameterized over arbitrary invertible `6 × 6` mass
   inverse and generalized force map `fTilde`).
4. Five source statement discrepancies verified with Lean counterexamples and amended formulations
   in `## Formalization Notes`.

Empirical runtime timings and IPOPT convergence statistics from Section 5 are experimental results
not formalized here.

## Architecture and Source Correspondence

| Module | Source Section / References | Main Contents |
|:--- |:--- |:--- |
| [OverallProblem.lean](Papers/arxiv_2311_03148/OverallProblem.lean) | Sec. 1 (Eq. (1)), Sec. 2 (lines 28–36, 67), Sec. 3 (lines 7, 18, 25) | `IsCompNonpos`, `posPartVec`, `IsOverallFeasible`, `IsOverallPiecewiseFeasible`, `stepSeqSet`, `cumTimeGrid`, `scaledWaypointTime`, 2D witness |
| [LowDimDP.lean](Papers/arxiv_2311_03148/LowDimDP.lean) | Sec. 2 (`LDP`, Eq. (2), lines 1–25) | `mayerCost`, `mayerCostENNReal`, `penaltyFun`, `IsLDPFeasible`, `ldpCost`, projection optimality bridge, 2D→1D witness |
| [DiscreteDP.lean](Papers/arxiv_2311_03148/DiscreteDP.lean) | Sec. 2 (Eqs. (3)–(4), lines 27–78), Sec. 5 (line 93) | `eulerStep`, `IsDiscDPFeasible`, `discDPCost`, `discDPCostNoStep`, `approxDPValue`, `approxDPStage`, rollout lower bounds, finite-grid optimality |
| [TrajectoryNLP.lean](Papers/arxiv_2311_03148/TrajectoryNLP.lean) | Sec. 3 (`HDP`), Sec. 3.1 (Eq. (5)) | `IsHDPFeasible`, `IsDiscHDPFeasible`, `IsSpaceMappingFeasible`, `spaceMappingObj`, slack elimination, terminal-implication bridge |
| [AdaptiveGrid.lean](Papers/arxiv_2311_03148/AdaptiveGrid.lean) | Sec. 4 (Eq. (6), lines 7–34), Sec. 5 (Table I, line 90) | `splittingCellSet`, `splittingCellFinset`, `refineGrid`, `CubeCell`, `dyadicCellIdx`, `dyadicCell`, `section5StateBox`, 3D witness |
| [Algorithm.lean](Papers/arxiv_2311_03148/Algorithm.lean) | Sec. 3.1 (line 18), Sec. 4 (Algorithm 1, `Alg/Algorithm.tex`) | `penaltyFun_pos_iff_not_exists_isSpaceMappingFeasible`, `failedSpaceMappingWaypoints`, `collidingNLPWaypoints`, `idnpRefineGrids`, `IsIDNPStep`, two-iteration witness |
| [SatelliteBenchmark.lean](Papers/arxiv_2311_03148/SatelliteBenchmark.lean) | Sec. 5 (Table I, `SatelliteRobot.tex`, lines 14–97) | Table I 18D/9D/3D bounds, `satelliteTerminalCond`, `satelliteDiagMassMatrix`, `satelliteDynamics`, `satelliteTCP`, `satelliteBoxObstacle`, joint 18D feasibility witness |
| [../arxiv_2311_03148.lean](Papers/arxiv_2311_03148/) | Full paper umbrella | Re-exports all seven modules |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2311_03148`
- `lake exe axioms --module Papers.arxiv_2311_03148`
