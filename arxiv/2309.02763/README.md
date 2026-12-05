# Once-Marking and Always-Marking 1-Limited Automata (`arXiv:2309.02763`)

Lean 4 (`v4.36.0`) formalization of Giovanni Pighizzini and Luca Prigioniero, *"Once-Marking and Always-Marking 1-Limited Automata"* (`arXiv:2309.02763v1`, DOI `10.4204/EPTCS.386.17`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Once-Marking and Always-Marking 1-Limited Automata*
- **Author(s)**: Giovanni Pighizzini, Luca Prigioniero
- **Copyright**: Copyright © 2023 Giovanni Pighizzini, Luca Prigioniero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.02763v1 (`arXiv:2309.02763v1`); DOI: https://doi.org/10.4204/EPTCS.386.17
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2309_02763` and are re-exported by `Papers/arxiv_2309_02763.lean`:

- `Papers/arxiv_2309_02763/Defs.lean`: Automaton models (`PartialDFA`, `TwoWayNFA`, `OneLimitedAutomaton`) building on Mathlib's `DFA`, `NFA`, and `Language`; tape and marked-symbol alphabets (`Dir`, `TapeSym`, `MarkedSym`); **Definitions 1 and 2** (`OneLimitedAutomaton.IsOnceMarking`, `OneLimitedAutomaton.IsAlwaysMarking`), `OneLimitedAutomaton.NoFrozenMarkBeforeMark`, and witness languages `langK` ($K_n$) and `langJ` ($J_n = K_n^R$).
- `Papers/arxiv_2309_02763/Shepherdson.lean`: Shepherdson's `2NFA → 1DFA` conversion (`2^{k + k^2}` states) and reversal variant (`twoWayNFA_to_dfa_bound`, `twoWayNFA_reverse_to_dfa_bound`).
- `Papers/arxiv_2309_02763/LowerBounds.lean`: Myhill–Nerode and Birget fooling-set lower bounds for $J_n$ and $K_n$ (**Theorem 2**, `witness_lower_bounds`).
- `Papers/arxiv_2309_02763/TransitionTables.lean`: Transition-table simulations of general `1-LA`s and `AM-1-LA`s by `1NFA`s, `2NFA`s, and complete `1DFA`s (**Theorem 6**, `am_to_nfa_and_complete_dfa_bound`).
- `Papers/arxiv_2309_02763/DetTransitionTables.lean`: Deterministic transition-table simulations of `D-1-LA`s and `D-AM-1-LA`s by partial/complete `1DFA`s and `1NFA`s (`det_oneLA_to_partialDFA_and_nfa_bound`, **Theorem 8**, `dam_to_partialDFA_and_nfa_bound`) plus the `n = 1` complete-`DFA` sharpness witness (`complete_dfa_sharpness_n1`).
- `Papers/arxiv_2309_02763/OnceMarkingAutomaton.lean`: `(10 * n + 1)`-state sweeping `OM-1-LA` `omAutomatonK` for $K_n$ and its reachability, sweeping, once-marking, and post-first-visit determinism invariants.
- `Papers/arxiv_2309_02763/OnceMarkingWitness.lean`: Language equivalence `omAutomatonK_language` ($L(\text{omAutomatonK } n) = K_n$) and **Theorems 1, 3, and 4** (`langK_accepted_by_linear_oneLA`, `langK_accepted_by_sweeping_omLA`, `omLA_simulation_bounds`).
- `Papers/arxiv_2309_02763/DetOnceMarkingGraph.lean`: Sink-pruned pre-marking configuration graph `preNext` and ordered predecessor search for Theorem 5.
- `Papers/arxiv_2309_02763/DetOnceMarkingDFS.lean`: Cubic-state `2DFA` construction `domToTwoWayDFA` (`5 * n^3 + n^2 + n + 1` states) and backward-tree DFS and rollback correctness.
- `Papers/arxiv_2309_02763/DetOnceMarking.lean`: Language equivalence `domToTwoWayDFA_language` and **Theorem 5** (`det_omLA_to_twoWayDFA`).
- `Papers/arxiv_2309_02763/DetOnceMarkingWitnesses.lean`: Concrete witnesses for Theorem 5 (`frozen_mark_twice_counterexample`, `marking_cycle_and_nonvacuity_witness`).
- `Papers/arxiv_2309_02763/AlwaysMarkingWitness.lean`: `(10 * n + 3)`-state `D-AM-1-LA` `damAutomatonJ` for $J_n$, **Theorem 7** (`langJ_damLA_vs_twoWayNFA`), and the Conclusion exponential `AM-1-LA` lower bound for $K_n$ (`langK_amLA_lower_bound`).

## Paper-to-Lean Mapping

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2309_02763.*`) | Module |
| :--- | :--- | :--- |
| Witness languages $K_n$, $J_n$ (`main.tex:566-578`) | `langK`, `langJ`, `langJ_eq_reverse_langK` | `Defs.lean` |
| **Theorem 1** (`th:Kn`, `main.tex:582-587`) | `langK_accepted_by_linear_oneLA` | `OnceMarkingWitness.lean` |
| **Definition 1** (`def:once-marking`, `main.tex:610-616`) | `OneLimitedAutomaton.IsOnceMarking` | `Defs.lean` |
| **Definition 2** (`def:always-marking`, `main.tex:625-630`) | `OneLimitedAutomaton.IsAlwaysMarking` | `Defs.lean` |
| **Theorem 2** (`th:WitnesslowerBounds`, `main.tex:657-664`) | `witness_lower_bounds` | `LowerBounds.lean` |
| **Theorem 3** (`th:KnOnceMarking`, `main.tex:692-696`) | `langK_accepted_by_sweeping_omLA` | `OnceMarkingWitness.lean` |
| **Theorem 4** (`th:boundsOnceMaking`, `main.tex:739-743`) | `omLA_simulation_bounds` | `OnceMarkingWitness.lean` |
| **Theorem 5** (`th:det-OM`, `main.tex:761-764`) | `det_omLA_to_twoWayDFA`, `domToTwoWayDFA_language` | `DetOnceMarking.lean` |
| **Theorem 6** (`th:upperNonDetAM`, `main.tex:1011-1015`) | `am_to_nfa_and_complete_dfa_bound` | `TransitionTables.lean` |
| **Theorem 7** (`th:DAM->2DFA`, `main.tex:1081-1085`) | `langJ_damLA_vs_twoWayNFA` | `AlwaysMarkingWitness.lean` |
| **Theorem 8** (`th:upperDetAM`, `main.tex:1126-1128`) | `det_oneLA_to_partialDFA_and_nfa_bound`, `dam_to_partialDFA_and_nfa_bound` | `DetTransitionTables.lean` |
| Conclusion remark on $K_n$ for `AM-1-LA`s (`main.tex:1213-1216`) | `langK_amLA_lower_bound` | `AlwaysMarkingWitness.lean` |

## Formalization Notes

1. **Theorem 5 (`th:det-OM`, `main.tex:761-922`, `arXiv:2309.02763v1`) — frozen-cell marking transitions and pre-marking graph cycles**:
   - *Frozen-cell marking before the effective mark (`main.tex:858-860`)*: In the proof of Theorem 5, the simulation checks whether a candidate cell was marked by searching for a pre-marking path from the initial configuration to a marking transition `(s, j)`. Because a `1`-limited automaton ignores writes to already-visited (frozen) cells, a deterministic once-marking `1-LA` can execute a marking transition first on a frozen cell (without modifying the tape) and later execute a marking transition on an unvisited cell (marking at most one cell overall). This behavior is witnessed under standard Lean axioms by the `5`-state binary `D-OM-1-LA` `Papers.arxiv_2309_02763.frozenMarkTwiceM` in `Papers.arxiv_2309_02763.frozen_mark_twice_counterexample` (`DetOnceMarkingWitnesses.lean`), which fires its marking transition on frozen cell `0` before marking unvisited cell `2` on `[false, true, false]` (`aba`). Adding the sharp hypothesis `OneLimitedAutomaton.NoFrozenMarkBeforeMark` (requiring that while the tape is still completely unmarked, any reachable marking transition occurs on an unvisited cell) restores the `O(n^3)` `2DFA` simulation verbatim (`5 * n^3 + n^2 + n + 1 ≤ 8 * n^3` states, independent of alphabet size) in `Papers.arxiv_2309_02763.det_omLA_to_twoWayDFA`.
   - *Cycles through candidate marking configurations (`main.tex:888-891`)*: In the unmodified unmarked-tape transition graph, a cycle may pass through a candidate marking configuration `(s, j)`. The `3`-state binary automaton `Papers.arxiv_2309_02763.markingCycleM` in `Papers.arxiv_2309_02763.marking_cycle_and_nonvacuity_witness` (`DetOnceMarkingWitnesses.lean`) satisfies `IsDeterministic`, `IsOnceMarking`, and `NoFrozenMarkBeforeMark`, accepts `[false, false]` and rejects `[]` (providing a joint non-vacuity witness for `det_omLA_to_twoWayDFA`), and exhibits the `2`-cycle `(0, 1) ↔ (1, 2)` in the unmodified unmarked transition relation. Pruning outgoing edges from all marking configurations in the pre-marking graph `preNext` makes every candidate marking root a sink whose backward component is a cycle-free tree, allowing the backward DFS to terminate and verify reachability cleanly.

2. **Theorem 8 (`th:upperDetAM`, `main.tex:1126-1128`, `arXiv:2309.02763v1`) — partial vs. complete `1DFA` state count**:
   - The `n · (n + 1)^n` upper bound holds for **partial** `1DFA`s (`PartialDFA`, where undefined transitions reject) and for `1NFA`s (`NFA`), as proved generally for all deterministic `1-LA`s in `Papers.arxiv_2309_02763.det_oneLA_to_partialDFA_and_nfa_bound` and specialized to `D-AM-1-LA`s in `Papers.arxiv_2309_02763.dam_to_partialDFA_and_nfa_bound`. A **complete** `1DFA` (`DFA` with a total transition function) requires `n · (n + 1)^n + 1` states in general (accounting for a rejecting dead state). At `n = 1` (where `n · (n + 1)^n = 2`), the `1`-state binary `D-AM-1-LA` `Papers.arxiv_2309_02763.completeDFASharpnessM` accepts `[]`, `[false]`, and `[true]`, and rejects every word of the form `[false, true] ++ z`, while every equivalent complete `DFA` requires at least `3` states (`Papers.arxiv_2309_02763.complete_dfa_sharpness_n1`, `DetTransitionTables.lean`).

## Verification

Built and verified with zero `sorry`s and zero custom axioms on Lean `v4.36.0`:

```bash
lake build
lake exe module-system Papers.arxiv_2309_02763
lake exe axioms --module Papers.arxiv_2309_02763
lake exe runLinter --no-build
```
