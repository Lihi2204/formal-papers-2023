# Engineering Fully Dynamic $\Delta$-Orientation Algorithms (`arXiv:2301.06968`)

## Source & Attribution

- **Title**: *Engineering Fully Dynamic $\Delta$-Orientation Algorithms*
- **Author(s)**: Jannick Borowitz, Ernestine Großmann, Christian Schulz
- **Copyright**: Copyright © 2023 Jannick Borowitz, Ernestine Großmann, Christian Schulz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.06968 (`arXiv:2301.06968`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, algorithmic specifications, correctness
invariants, and analytical complexity bounds from *Engineering Fully Dynamic $\Delta$-Orientation
Algorithms* (`arXiv:2301.06968`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Section 4's empirical C++ benchmark timings, Gurobi solver runs, and plots on
real-world graphs are experimental observations outside formal proof, while the mathematical
properties of the Dolan–Moré performance profiles used in Section 4 are formalized.

### Modules

| Module | Source sections | Key formalized results |
| :--- | :--- | :--- |
| `Papers.arxiv_2301_06968.Defs` | §§1, 2.1, 3, 3.3 | `IsOrientationOf` (bridged to TauCeti `Graph.Orientation`), `adjacentQuery_eq_true_iff`, static $\alpha$-orientation existence (`exists_arboricityOrientation`), $C_3$ separation (`cycleGraph_three_minMaxOutDegree_lt_arboricity`), Section 3.3 pruning rules (`maxOutDegree_insertArc_eq_of_lt`, `minMaxOutDegree_eq_one_of_oneOrientation`), directed-path flipping and improving-path potential decrease (`improvingPath_maxOutDegree_le`, `improvingPath_potentialSq_lt`). |
| `Papers.arxiv_2301_06968.StaticILP` | §3.1 (`sec:ilp`) | Exact ILP–orientation bijection (`ilpFeasibleEquivCOrientation`), ILP optimality (`ilpOptimum_eq_minMaxOutDegree`), LP relaxation lower bound (`lpOptimum_le_minMaxOutDegree`), ceiling-rounding counterexample (`ceilRound_not_orientation_counterexample`), and 2-approximate half-threshold rounding (`thresholdRound_isCOrientation`). |
| `Papers.arxiv_2301_06968.PathSearch` | §§3.2.1, 3.2.2, 3.2.4 (Algs. 1 & 2, Naive) | Depth-$d$ BFS soundness, completeness (`bfsRun_complete`, `bfsSearch_complete`), $O(\Delta^d)$ edge-inspection bound (`bfsRun_edgesInspected_le`, `bfsRun_edgesInspected_le_two_mul_pow`), and insertion improvement guarantee (`bfsInsert_preserves_maxOutDegree_of_reachable`); Random Paths marked-walk simplicity and $O(d)$ / $O(r d)$ step bounds (`randomPathWalk_sound`, `randomPathRepeat_steps_le`); Naive $O(1)$ insertion correctness and local optimality (`naiveInsert_optimal_local`). |
| `Papers.arxiv_2301_06968.DescendingDegrees` | §3.2.3 (Alg. 3) | Well-founded recursive `descendingDegrees` and `descendingDegreesWhile`, exact root out-degree decrease (`descendingDegrees_outDegree_self_of_changed`), single-call $O(\Delta^2)$ scan bound (`descendingDegrees_scanSteps_le`), and full worst-case $O(\Delta^3)$ insertion bound (`descendingDegreesInsert_correct_and_cubic_bound`). |
| `Papers.arxiv_2301_06968.KFlipsAndBrodalFagerberg` | §§3.2.5, 3.2.6, 4 (Algs. 4 & 5) | FIFO-queue $K$-Flips invariants and $O(k)$ worst-case flip count (`kFlipsInsert_correct`, `kFlipsDelete_correct`); Brodal–Fagerberg disagreement potential drop (`disagreement_flipAllOutEdges_le`), worklist invariant (`bfStep_preserves_invariant`), finite-flip termination for $\tilde\alpha \ge 2\alpha$ (`bfInsert_terminates_and_valid`), amortized edge-flip bound and $O(1)$ regime for $\tilde\alpha \ge 3\alpha$ (`bfInsertList_amortized_flips_le`, `bfInsertList_amortized_O1`), deletion and rebuild (`bfDelete_isCOrientation`, `bfRebuild_terminates_and_valid`); Section 4 performance profile bounds, monotonicity, piecewise constancy, and $\tau = 1$ identity. |
| `Papers.arxiv_2301_06968.Witnesses` | §§2–4 | Unconditional non-degenerate finite-graph witnesses (`witness_editSequence_four`, `witness_static_ilp_and_lp_rounding`, `witness_bfs_randomPath_naive_and_descDegrees`, `witness_kFlips_and_brodalFagerberg`, `witness_performanceProfile`). |

## Formalization Notes

1. **LP relaxation rounding rule (`main.tex:418–419`, `arXiv:2301.06968`)**:
   In Section 3.1, the source text states that after solving the LP relaxation with
   $e_{(u,v)} + e_{(v,u)} = 1$ and $e_{(u,v)} \in [0, 1]$, a feasible orientation is constructed
   by picking $(u, v)$ if $\lceil e_{(u,v)} \rceil = 1$ (and breaking ties randomly when
   $e_{(u,v)} = e_{(v,u)} = 0.5$). For any fractional value $0 < e_{(u,v)} < 1$ with
   $e_{(u,v)} \neq 0.5$, both $\lceil e_{(u,v)} \rceil = 1$ and $\lceil e_{(v,u)} \rceil = 1$,
   which selects both opposite directions of the edge.
   - **Compiling counterexample**: `Papers.arxiv_2301_06968.ceilRound_not_orientation_counterexample`
     exhibits the LP-feasible solution $x(0, 1) = 1/3$, $x(1, 0) = 2/3$, $\phi = 2/3$ on the
     finite simple graph $K_2$ (with no $0.5$ tie) for which `ceilRoundDigraph` fails
     `IsOrientationOf`.
   - **Repaired rounding & witness**: `Papers.arxiv_2301_06968.thresholdRoundDigraph` selects
     $(u, v)$ when $e_{(u,v)} > 1/2$ and uses any antisymmetric tie-breaker `IsTieBreaker` when
     $e_{(u,v)} = e_{(v,u)} = 1/2$. `Papers.arxiv_2301_06968.thresholdRound_isCOrientation` proves
     that this always produces a valid orientation of $G$ with maximum out-degree at most
     $\lfloor 2\phi \rfloor$ (a 2-approximation of the LP optimum) and agrees identically with the
     exact ILP orientation on integral solutions
     (`Papers.arxiv_2301_06968.thresholdRound_eq_digraphOfILP`), witnessed on $C_3$ and $K_4$ by
     `Papers.arxiv_2301_06968.witness_static_ilp_and_lp_rounding`.
