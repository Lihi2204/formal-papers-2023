# A Greedy Approach for Offering to Telecom Subscribers (`arXiv:2308.12606v1`)

Lean 4 formalization of the mathematical formulation, greedy algorithm, data structures, complexity bounds, optimality results, approximation guarantees, and counterexamples from Bhunre, Sen, and Sarkar (*A Greedy Approach for Offering to Telecom Subscribers*, `arXiv:2308.12606v1`), proved completely under standard Lean axioms.

## Formalization Notes

The notes below document mathematical statement discrepancies encountered while formalizing *A Greedy Approach for Offering to Telecom Subscribers* (`arXiv:2308.12606v1`, `main.tex`). All counterexamples satisfy the paper's standing parameter assumptions ($\alpha_i \in [0, 1]$, $\gamma_i \ge 0$, $p_i \ge 0$, $\delta_j \ge 0$).

### 1. Loop Iteration Count in Complexity Analysis (`main.tex`, Section 3.3, line 378)

- **Source statement**: In Section 3.3 (line 378), the text states that the `while` loop (`while (K > 0 & S ≠ ∅)`, line 351) executes $\max\{n, m\}$ times, where $m = \sum_{j=1}^k n_j$ is the total number of available offers.
- **Note**: Because the loop terminates as soon as either $S = \emptyset$ ($n$ subscribers exhausted) or $K = 0$ ($m$ offers exhausted), the exact iteration count is $\min\{n, m\}$ (consistent with line 379, which notes that $m < n$ gives $m$ iterations). Whenever $n \neq m$, $\min\{n, m\} < \max\{n, m\}$.
- **Formalization & witness**: `greedyTrace_length` in `Papers/arxiv-2308.12606/Algorithm.lean` establishes that the exact length of the execution trace is $\min(n, K)$, and `complexity_loop_count_counterexample` in `Papers/arxiv-2308.12606/Counterexamples.lean` verifies $\min(n, K) = 1 < 2 = \max(n, K)$ on $n = 2, K = 1$.

### 2. Full-Subscriber Revenue Monotonicity (`main.tex`, Observation 1, lines 394–404)

- **Source statement**: Observation 1 states that if `GreedyOffer` determines offers $x_{i_1}, x_{i_2}, \ldots, x_{i_n}$ to all $n$ subscribers in selection order (where unassigned subscribers receive $x_i = 0$ when $K < n$, line 286), then $f(x_{i_1}; \alpha_{i_1}, \gamma_{i_1}, p_{i_1}) \ge f(x_{i_2}; \alpha_{i_2}, \gamma_{i_2}, p_{i_2}) \ge \cdots \ge f(x_{i_n}; \alpha_{i_n}, \gamma_{i_n}, p_{i_n})$.
- **Note**: Non-increasing order holds across the first $\min(n, K)$ offer-receiving steps (`greedyTrace_revenue_antitone`), because each greedy step maximizes $f_i(\delta_j)$ over a shrinking set of available `(subscriber, offerType)` pairs. However, when $K < n$, an unassigned subscriber $i_2$ receiving $x_{i_2} = 0$ can satisfy $f_{i_2}(\delta_j) < f_{i_1}(\delta_j)$ yet have a larger zero-offer baseline revenue $f_{i_2}(0) = (1 - \alpha_{i_2})p_{i_2} > f_{i_1}(\delta_j)$.
- **Formalization & counterexample**: `greedyTrace_revenue_antitone` (`Papers/arxiv-2308.12606/Optimality.lean`) formalizes monotonicity along the $\min(n, K)$ offer-receiving steps, while `observation1_counterexample` (`Papers/arxiv-2308.12606/Counterexamples.lean`) exhibits $n = 2$ subscribers ($\alpha_0 = 1, \gamma_0 = 1, p_0 = 2$ and $\alpha_1 = 0, \gamma_1 = 1, p_1 = 1$) and $k = 1$ offer ($\delta_0 = 1, n_0 = 1$), where `GreedyOffer` assigns the offer to subscriber $0$ ($f_0(1) = 1 - e^{-1} > e^{-1} = f_1(1)$), leaving subscriber $1$ with $x_1 = 0$ and $f_1(0) = 1 > 1 - e^{-1} = f_0(1)$.

### 3. Unconditional Global Optimality (`main.tex`, Theorem 1, lines 408–410, and Theorem 2, lines 451–454)

- **Source statement**: Theorem 1 and Theorem 2 assert that Algorithm `GreedyOffer` produces a globally optimal solution to the Offer Optimization Problem (Eq. (2)) for arbitrary parameter inputs.
- **Note**: In general, `GreedyOffer` can be strictly suboptimal for two independent reasons (in the proof at lines 437–447, Eq. (6) compares $f_i(x_i)$ only against available non-zero offers rather than $y_i = 0$, and line 447 compares $f_{i+1}(x_{i+1})$ against $f_{i+1}(y_{i+1})$ even though earlier greedy selections may have depleted the offer type used by $y_{i+1}$):
  1. **Total revenue vs. marginal gain (`k = 1`)**: Ranking pairs by total revenue $f_i(\delta_j) = (1 - \alpha_i)p_i + \Delta_i(\delta_j)$ rather than net marginal revenue gain $\Delta_i(\delta_j)$ can assign an offer to a low-churn subscriber with large baseline revenue $(1 - \alpha_i)p_i$ whose revenue strictly decreases upon accepting the offer ($\Delta_i(\delta_j) < 0$), instead of a high-churn subscriber with $\Delta_i(\delta_j) > 0$.
  2. **Heterogeneous offer denominations (`k ≥ 2`)**: Even when all subscribers have zero baseline revenue ($\alpha_i = 1$, so $f_i(x) = \Delta_i(x) \ge 0$), distinct offer denominations $\delta_1 \neq \delta_2$ induce a weighted bipartite matching problem where greedy selection of the single largest entry can preclude a strictly heavier matching.
- **Formalization & counterexamples**:
  - `theorem1_counterexample_single_type` (`Papers/arxiv-2308.12606/Counterexamples.lean`) exhibits $k = 1$ ($\delta_0 = 1, n_0 = 1$) and $n = 2$ ($\alpha_0 = 0, \gamma_0 = 1, p_0 = 10$ and $\alpha_1 = 1, \gamma_1 = 1, p_1 = 5$), where `GreedyOffer` obtains $9 + e^{-1}$ while assigning the offer to subscriber $1$ obtains $14 - 4 e^{-1} > 9 + e^{-1}$.
  - `theorem1_counterexample_heterogeneous` (`Papers/arxiv-2308.12606/Counterexamples.lean`) exhibits $k = 2$ ($\delta = [1, 2]$, $\mathrm{cap} = [1, 1]$) and $n = 2$ ($\alpha = [1, 1]$, $\gamma = [1, 1]$, $p = [2, 5/2]$), where $\Delta_i(\delta_j) \ge 0$ everywhere and `GreedyOffer` obtains $\frac{3}{2}(1 - e^{-1})$ while the diagonal matching obtains $(1 - e^{-1}) + \frac{1}{2}(1 - e^{-2})$.
  - `greedy_optimal_uniform_offers` (`Papers/arxiv-2308.12606/Optimality.lean`) proves that `GreedyOffer` is globally optimal in the uniform-denomination, equal-baseline regime ($\delta_j = \delta_0$, $(1 - \alpha_i)p_i = c_0$, $\Delta_i(\delta_0) \ge 0$), and `marginalGreedy_half_approx` (`Papers/arxiv-2308.12606/Approximation.lean`) proves a $\frac{1}{2}$-approximation guarantee for the marginal-gain greedy algorithm on general heterogeneous instances.

### 4. Minor Notational Typos in Problem Formulation (`main.tex`, lines 185 and 190)

- **Source statements**: Line 185 writes $\beta_i = 1 - e^{-\gamma x_i}$ with an unindexed rate $\gamma$, whereas line 178 introduces the subscriber-indexed rate $\gamma_i$ and Eq. (2) (line 217) writes $\beta_i = 1 - e^{-\gamma_i \sum_{j=1}^k \delta_j x_{i,j}}$. Line 190 writes in prose that the subscriber accepts with probability $1 - \beta_i$ and rejects with probability $\beta_i$, immediately followed on lines 191–195 by the expected revenue formula $f(x_i; \alpha_i, \gamma_i, p_i) = \beta_i(p_i - x_i) + (1 - \beta_i)(1 - \alpha_i)p_i$.
- **Formalization**: `acceptanceProb` and `subscriberRevenue` in `Papers/arxiv-2308.12606/Problem.lean` follow Eq. (1) (line 195) and Eq. (2) (line 217) with subscriber-indexed rate $\gamma_i$ and acceptance probability $\beta_i$.

## Source & Attribution

- **Title**: *A Greedy Approach for Offering to Telecom Subscribers*
- **Author(s)**: Piyush Kanti Bhunre, Tanmay Sen, Arijit Sarkar
- **Copyright**: Copyright © 2023 Piyush Kanti Bhunre, Tanmay Sen, Arijit Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.12606 (`arXiv:2308.12606v1`); arXiv stat.ML (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

All theorems in `Papers.«arxiv-2308.12606»` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical benchmark timings (`Section 4`) are outside mathematical theorem scope.

- **`Papers/arxiv-2308.12606/Problem.lean`**:
  - Exponential acceptance probability `acceptanceProb` ($\beta_i = 1 - e^{-\gamma_i x_i}$) and expected subscriber revenue `subscriberRevenue` ($f(x_i; \alpha_i, \gamma_i, p_i) = \beta_i(p_i - x_i) + (1 - \beta_i)(1 - \alpha_i)p_i$, Eq. (1)).
  - Exact net marginal gain decomposition `subscriberRevenue_eq_baseline_add_marginal` ($f_i(x) = (1 - \alpha_i)p_i + \Delta_i(x)$) and threshold characterization `subscriberRevenue_gt_zero_iff` ($f_i(x) > f_i(0) \iff x < \alpha_i p_i$ for $\gamma_i, x > 0$).
  - Feasibility predicate `IsFeasibleAssignment` for the binary integer program (Eq. (2)), implicit per-type and total campaign budget bounds (`type_budget_bound`, `total_budget_bound`), exact linearization `totalExpectedRevenue_eq_linear`, existence of an optimal feasible binary assignment `exists_optimal_assignment`, and reindexing equivalence for heterogeneous non-monetary offers (`heterogeneous_reduction`, `heterogeneous_revenue_eq`, Section 3.5).
- **`Papers/arxiv-2308.12606/Algorithm.lean`**:
  - Formal execution of Algorithm `GreedyOffer` (`AGO`, `greedyTrace`, `greedyAssignment`), proof that every returned assignment satisfies all constraints of Eq. (2) (`greedyAssignment_isFeasible`), and exact loop iteration count $\min(n, K)$ (`greedyTrace_length`).
  - Abstract representation and invariant preservation for the $k$ max-priority queues $Q_1, \dots, Q_k$, root array $L$, and $n \times k$ lookup table $T$ (`OfferQueueSystem`, `OfferQueueInvariant`, `initOfferQueueSystem_invariant`, `findMaxOfMax_eq_global_max`, `offerQueue_step_invariant`, Figure 1).
  - Operation and memory bounds `greedyTotalOps_bound` ($O(k n \log n)$) and `greedySpaceCells_bound` ($O(k n)$, Section 3.3 and Theorem 2).
- **`Papers/arxiv-2308.12606/Optimality.lean`**:
  - Assigned-sequence revenue monotonicity `greedyTrace_revenue_antitone` across all $\min(n, K)$ offer-receiving steps (clarifying `Observation 1`).
  - Global optimality `greedy_optimal_uniform_offers` of `GreedyOffer` in the uniform-denomination, equal-baseline regime ($\delta_j = \delta_0$, $(1 - \alpha_i)p_i = c_0$, $\Delta_i(\delta_0) \ge 0$; clarifying `Theorem 1` and `Theorem 2`).
- **`Papers/arxiv-2308.12606/Approximation.lean`**:
  - Marginal-gain greedy algorithm (`marginalGreedyAssignment`) selecting available pairs $(i, j)$ maximizing $\Delta_i(\delta_j) > 0$, feasibility (`marginalGreedyAssignment_isFeasible`), and its $\frac{1}{2}$-approximation guarantee `marginalGreedy_half_approx` for net expected revenue gain on arbitrary heterogeneous instances.
- **`Papers/arxiv-2308.12606/Counterexamples.lean`**:
  - Explicit finite counterexamples (`complexity_loop_count_counterexample`, `observation1_counterexample`, `theorem1_counterexample_single_type`, `theorem1_counterexample_heterogeneous`) and non-degenerate intended-domain witnesses (`uniform_optimality_intended_witness`, `marginal_half_approx_intended_witness`). See `## Formalization Notes` for details.
