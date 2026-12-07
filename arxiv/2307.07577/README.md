# Decomposition Based Refinement for the Network Interdiction Problem (`arXiv:2307.07577`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, QUBO penalty reductions, decomposition
algorithms, directed grid network identities, and solution quality metric from Krish Matta,
Xiaoyuan Liu, and Ilya Safro, *"Decomposition Based Refinement for the Network Interdiction
Problem"* (`arXiv:2307.07577`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Decomposition Based Refinement for the Network Interdiction Problem*
- **Author(s)**: Krish Matta, Xiaoyuan Liu, Ilya Safro
- **Copyright**: Copyright © 2023 Krish Matta, Xiaoyuan Liu, Ilya Safro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.07577 (`arXiv:2307.07577v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

This formalization covers all mathematical models, exact reformulations, algorithmic invariants,
and structural grid/metric properties in `main.tex` (Sections 3–5).
Empirical solver runtime benchmarks and experimental scatter plots (Section 5, Figures 2–4) are
computational measurements outside theorem proving.

Canonical upstream carriers and theorems reused directly:

- `TauCeti.Combinatorics.Network.{Basic,Walk,Flow,Augmentation,Decomposition}` (`TauCeti.Assignment`,
  `TauCeti.ArrowWalk`, `TauCeti.Flow`, `TauCeti.walkAssignment`, `TauCeti.Flow.exists_paths_card_eq_val`)
- `TauCeti.Combinatorics.Quiver.UnderlyingGraph` (`TauCeti.Quiver.underlyingGraph`)
- `CslibFrontier.Algorithms.Lean.BellmanFord.Basic`
  (`Cslib.Algorithms.Lean.BellmanFord.bellmanFord`, `bellmanFord_eq_some`,
  `isShortestDist_of_bellmanFord_eq_some`)
- `Mathlib.Combinatorics.Quiver.Path.Weight` (`Quiver.Path.addWeight`) and
  `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected` (`SimpleGraph.Connected`, `SimpleGraph.induce`)

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2307_07577.Defs` | `SPNIInstance`, `effectiveWeight`, `walkLength`, `shortestDist`, `calcLength`, `IsShortestSTPath`, `spniOptimum`, `maxPotentialBound`, `IsConnectedPartition`, `associatedArcs` / `internalArcs` / `boundaryArcs` |
| `Papers.arxiv_2307_07577.Formulation` | `UnitSTFlow`, `biobjective_inner_min_eq_calcLength`, `IsDualFeasible`, `exists_boundedDual_eq_calcLength`, `spniOptimum_eq_dual`, `literal_eq_dual_unbounded_counterexample`, `bellmanFord_eq_some_shortestDist` |
| `Papers.arxiv_2307_07577.QUBO` | `QUBOAssignment`, `quboObjective`, `qubo_max_eq_spniOptimum`, `karimiDecode_le`, `exists_karimiDecode_eq`, `continuous_qubo_penalty_not_exact`, `recombineSolution_feasible`, `subproblem_eq_full_qubo_of_univ`, `subproblem_qubo_exact_penalty` |
| `Papers.arxiv_2307_07577.Algorithm` | `calcLength_union_eq_of_disjoint_shortestPath`, `exists_arc_mem_of_calcLength_lt`, `literalUpdateCandidates_empty_counterexample`, `initialSolutionGen_feasible_and_monotone`, `solutionRefinement_feasible_and_monotone`, `refineStep_exact_of_univ_partition` |
| `Papers.arxiv_2307_07577.GridAndQuality` | `GridVertex`, `GridArc`, `card_gridVertex`, `card_gridArc`, `card_gridArc_square`, `card_gridArc_eq_two_mul_iff`, `grid_acyclic`, `grid_shortestPath_bounds`, `qualityMetric` properties, `grid3x3_nonvacuity`, `diamond_joint_nonvacuity` |

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| SPNI instance & effective weights (§3, L91; §4, L144) | `Papers.arxiv_2307_07577.SPNIInstance`, `effectiveWeight`, `IsFeasibleInterdiction` |
| Biobjective IP formulation (§3, L92–100) | `Papers.arxiv_2307_07577.UnitSTFlow`, `flowCost`, `biobjective_inner_min_eq_calcLength` |
| Dual single-objective LP, Eq. `(1)` (`eq:dual`, L102–109) | `Papers.arxiv_2307_07577.IsDualFeasible`, `exists_boundedDual_eq_calcLength`, `spniOptimum_eq_dual` |
| Potential & slack box bounds (§3, L110, L116–118) | `Papers.arxiv_2307_07577.maxPotentialBound`, `shortestDist_le_maxPotentialBound`, `exists_boundedDual_eq_calcLength` |
| Full-network QUBO & binary mapping (§3, L112–122) | `Papers.arxiv_2307_07577.quboObjective`, `qubo_max_eq_spniOptimum`, `karimiDecode_le`, `exists_karimiDecode_eq` |
| Connected partition & arc split (§3, L124–126) | `Papers.arxiv_2307_07577.IsConnectedPartition`, `associatedArcs_eq_union`, `disjoint_internalArcs_boundaryArcs` |
| Subproblem QUBO, Eq. `(3)` (`eq:form`, L127–139, L154) | `Papers.arxiv_2307_07577.subproblemQUBOObjective`, `recombineSolution_feasible`, `recombineSolution_outside_iff`, `subproblem_eq_full_qubo_of_univ`, `subproblem_qubo_exact_penalty` |
| Shortest-path hitting property (§4, L156) | `Papers.arxiv_2307_07577.calcLength_union_eq_of_disjoint_shortestPath`, `calcLength_insert_eq_of_notMem_shortestPath`, `exists_arc_mem_of_calcLength_lt` |
| Algorithm 1 (`alg:init`, L160–207) | `Papers.arxiv_2307_07577.initialSolutionGen`, `initialSolutionGen_feasible_and_monotone`, `initialSolutionGen_ge_empty` |
| Algorithm 2 (`alg:refine`, L209–283) | `Papers.arxiv_2307_07577.solutionRefinement`, `solutionRefinement_feasible_and_monotone`, `solutionRefinement_ge_initial`, `refineStep_exact_of_univ_partition` |
| Grid networks & arc count `\|A\| = 2(\|N\| - 2)` (§5, L285–298) | `Papers.arxiv_2307_07577.GridVertex`, `GridArc`, `card_gridVertex`, `card_gridArc_square`, `card_gridArc_eq_two_mul_iff`, `grid_acyclic`, `grid_shortestPath_bounds` |
| Quality metric, Eq. `(4)` (`eq:qual`, L300–304) | `Papers.arxiv_2307_07577.qualityMetric`, `qualityMetric_pos_iff`, `qualityMetric_mem_Icc`, `qualityMetric_antisymm`, `qualityMetric_scale_inv` |

## Formalization Notes

Three minor statement and pseudocode discrepancies in `main.tex`
(`arXiv:2307.07577`) were clarified during formalization, each documented with a compiling
counterexample and its repaired counterpart under standard Lean axioms:

1. **Dual constraint index in Eq. `(1)` (`main.tex:105`)**: Eq. `(1)` prints
   $\pi_j - \pi_t - d_k x_k \le c_k$ for $k = (i, j) \in A$, with $\pi_t$ in place of $\pi_i$.
   On the 3-node unit-weight path `0 → 1 → 2` (true shortest-path length `2`), the literal
   constraint leaves $\pi_t$ unbounded above
   (`Papers.arxiv_2307_07577.literal_eq_dual_unbounded_counterexample`). The intended dual
   constraint $\pi_j - \pi_i - d_k x_k \le c_k$ (already used by the authors in the QUBO
   objective at `main.tex:114`) is formalized in `IsDualFeasible` and proved strongly dual to SPNI
   in `exists_boundedDual_eq_calcLength` and `spniOptimum_eq_dual`.
2. **Integer vs. continuous variables in the quadratic-penalty QUBO (`main.tex:110-122`)**: Over
   integer (binary-encoded) bounded variables $\pi_i, m_k, n \in \mathbb{Z}$, choosing any penalty
   $P > |N| \max_{k'}(c_{k'} + d_{k'})$ makes the quadratic penalty exact
   (`Papers.arxiv_2307_07577.qubo_max_eq_spniOptimum`, `subproblem_qubo_exact_penalty`), and
   `exists_karimiDecode_eq` verifies the Karimi–Ronagh binary decomposition of `[0, U]`. Over
   continuous real variables, however, no finite $P > 0$ yields an exact quadratic penalty
   (`Papers.arxiv_2307_07577.continuous_qubo_penalty_not_exact`), confirming the necessity of the
   discrete binary encoding noted at `main.tex:122`.
3. **Candidate-set update and loop updates in Algorithms 1 and 2 (`main.tex:194-199, 225-281`)**:
   In `alg:init` (`main.tex:194-199`) and `alg:refine` (`main.tex:245-250`), the literal pseudocode
   clears `next-sols ← ∅` when `curr-length > best-length` without updating
   `best-length ← curr-length`, leaving `next-sols = ∅` on any strictly improving candidate
   (`Papers.arxiv_2307_07577.literalUpdateCandidates_empty_counterexample`). The formalization
   follows the paper's prose description (`main.tex:156`), updating `best-length` alongside
   `next-sols := {curr-sol}`, and includes the explicit iteration counter increment (`i ← i + 1`)
   and lookup variable (`partition` in place of `N_p` at `main.tex:269`) in `solutionRefinement`.
