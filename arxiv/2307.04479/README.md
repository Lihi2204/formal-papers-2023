# Lean 4 Formalization of "A Linear Time Quantum Algorithm for Pairwise Sequence Alignment"

## Source & Attribution

- **Title**: *A Linear Time Quantum Algorithm for Pairwise Sequence Alignment*
- **Author(s)**: Md. Rabiul Islam Khan, Shadman Shahriar, Shaikh Farhan Rafid
- **Copyright**: Copyright © 2023 Md. Rabiul Islam Khan, Shadman Shahriar, Shaikh Farhan Rafid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.04479 (`arXiv:2307.04479`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the discrete edit-graph framework, scoring bounds, worked examples, and
quantum circuit primitives of *A Linear Time Quantum Algorithm for Pairwise Sequence Alignment*
(`arXiv:2307.04479`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), reusing canonical definitions and theorems from `Mathlib` and `CslibFrontier`
(`Cslib.Algorithms.Lean.EditDistance`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.qft`,
`Cslib.Quantum.grover`, and the BBBV lower bound `Cslib.Quantum.card_sub_two_le`).

All sound combinatorial bounds, worked examples, and quantum circuit primitives (qRAM, Hadamard
path-register superposition, Draper's QFT quantum adder with Equation (3) controlled phase
rotations, and the Figure 7 character-matching circuit) are proved in full. Two local statement
and circuit discrepancies (Section 3.1 profit parameters vs. unit Levenshtein distance, and
Figure 8's missing diagonal-transition control on the match-bonus increment) are documented with
explicit counterexamples and sharp repairs. The paper's headline complexity claim (finding the
optimal edit-graph path via unstructured Grover search in `O(√N)` search steps and `O(N)` total
time in the sequence length `N`) and its claim that Grover's algorithm operates deterministically
with probability `1` are formally refuted under standard Lean axioms.

## Module Structure

- `Papers/arxiv_2307_04479.lean`: Root export module re-exporting all submodules inside
  `namespace Papers.arxiv_2307_04479`.
- `Papers/arxiv_2307_04479/Defs.lean`: DNA nucleotide alphabet and Table 2 two-qubit encoding
  (`Nucleotide`, `nucleotideEquiv`), `(m + 1) × (n + 1)` edit-graph grid (`EditGridNode`),
  Table 1 transition encoding (`GridMove`, `qubitTransitionEquiv`, `stepProfit`,
  `qubitStepProfit`), valid edit-graph paths (`EditPath`), path profit (`pathProfit`), and
  Delannoy numbers (`delannoy`).
- `Papers/arxiv_2307_04479/EditGraphProfit.lean`: 1-to-1 correspondence with
  `Cslib.Algorithms.Lean.EditDistance.EditScript` (`editPathEquivScript`), verification of the
  Section 2.1–2.2 / Figure 3 worked example (`70` nodes, optimal unit edit distance `4`),
  Section 3.3 transition-count bounds and tightness, Section 3.4 maximum-profit bounds and
  register bit widths (`minBits`), exact duality between `(1, 1, 2)` path profit and
  `Costs.indel` / `lcsLength`, Section 3.1 unit-edit-distance counterexamples and sharp affine
  repair (`pathProfit_max_iff_unit_min`), and exact Delannoy cardinality
  `Fintype.card (EditPath m n) = delannoy m n` with `3 ^ N ≤ delannoy N N`.
- `Papers/arxiv_2307_04479/QuantumPrimitives.lean`: Genuine unitary qRAM (`qramGate`,
  Equations (1)–(2)), Hadamard superposition over `4 ^ t` transition strings (`hadamardLayer`,
  Section 4.1 / Figure 5), Draper QFT quantum adder (`draperPhaseGate`, Equation (3),
  `draperPhase_prod_eq_stdAddChar`, `draperAddUnitary`, `ctrlDraperIncUnitary`, Section 4.2 /
  Figure 6), Figure 7 character-matching circuit (`fig7Circuit`, Section 4.3), and Figure 8
  single-step profit circuit counterexample (`fig8_literal_violates_table1`) together with the
  repaired multi-step profit accumulation (`repairedStepUnitary`, `repairedMultiStep_editPath`,
  Section 4.4).
- `Papers/arxiv_2307_04479/ComplexityAnalysis.lean`: Section 4.5 Grover search recall
  (`grover_search_upper_bound`, `grover_multi_marked_amplitude`), BBBV exponential query lower
  bounds (`circuit_search_query_lower_bound`, `validPath_search_query_lower_bound`), formal
  refutations of `O(√N)`, `O(N)`, and polynomial unstructured quantum search, vanishing Grover
  success probability under `O(N)` iterations, non-determinism of Grover's algorithm on every
  search space of size `S ≥ 5`, and joint standing-hypothesis non-vacuity
  (`standing_hypotheses_nonvacuous`).

## Refuted Key Results

- **Section 4.7 Complexity Claim — unnumbered prose Proposition 4.7 (`main.tex:638-639`, `arXiv:2307.04479`)**: Claimed `O(√N)` Grover search steps and `O(N) + O(√N) = O(N)` linear-time pairwise sequence alignment (also stated in Abstract, `main.tex:55`; Figure 9, `main.tex:627`; Section 5, `main.tex:644`): refuted by `Papers.arxiv_2307_04479.refute_sqrt_time_quantum_search_validPaths`, `Papers.arxiv_2307_04479.refute_linear_time_quantum_search_validPaths`, `Papers.arxiv_2307_04479.refute_poly_time_quantum_search_validPaths`, `Papers.arxiv_2307_04479.refute_poly_time_quantum_search_circuit`, `Papers.arxiv_2307_04479.grover_fails_under_linear_queries_validPaths`, and `Papers.arxiv_2307_04479.grover_fails_under_linear_queries_circuit` (standing-hypothesis non-vacuity witness: `Papers.arxiv_2307_04479.standing_hypotheses_nonvacuous`). Downstream results not formalized (depend on refuted Section 4.7 complexity claim): the claimed `O(N)` end-to-end linear-time pairwise sequence alignment guarantee and claimed quadratic speedup over classical `O(N^2)` dynamic programming via unstructured Grover search over edit-graph paths (`main.tex:55`, `main.tex:639-640`, `main.tex:644`).
- **Section 4.7 / Section 5 Determinism Claim — unnumbered prose Proposition 5 (`main.tex:640`, `main.tex:644`, `arXiv:2307.04479`)**: Claimed deterministic probability-`1` recovery of the optimal alignment by Grover's search algorithm (also stated in Abstract, `main.tex:55`; Section 1, `main.tex:62`): refuted by `Papers.arxiv_2307_04479.refute_grover_deterministic`, `Papers.arxiv_2307_04479.refute_grover_deterministic_validPaths`, and `Papers.arxiv_2307_04479.refute_grover_deterministic_circuit` (derived from strict probability upper bounds `Papers.arxiv_2307_04479.grover_not_deterministic`, `Papers.arxiv_2307_04479.grover_not_deterministic_validPaths`, and `Papers.arxiv_2307_04479.grover_not_deterministic_circuit`). Downstream results not formalized (depend on refuted determinism claim): deterministic probability-`1` optimality guarantees for the Grover maximum-profit search subroutine on sequences of length `N ≥ 2` (`main.tex:55`, `main.tex:62`, `main.tex:640`, `main.tex:644`).

## Formalization Notes

1. **Section 3.1 profit parameters vs. unit Levenshtein edit distance (`main.tex:186-220`,
   `arXiv:2307.04479`)**:
   - Section 3.1 sets `x, y, z > 0`, `z > y`, specializes to `(x, y, z) = (1, 1, 2)`, and states
     that the highest-profit path corresponds to the optimal edit-distance alignment (where
     Section 2.2 counts substitutions, insertions, and deletions as edit operations).
   - For any valid path from `(0, 0)` to `(m, n)` with `d_=` matching diagonal transitions and
     `d_≠` mismatching diagonal transitions, `pathProfit_add_mul_diag` proves
     `pathProfit x y z u v p + x * (d_= + d_≠) = x * (m + n) + z * d_= + y * d_≠`.
   - Specializing to `(1, 1, 2)` yields `pathProfit 1 1 2 u v p = m + n + d_=`
     (`pathProfit_paper_eq`), which is independent of `d_≠` and is dual to the
     insertion–deletion distance `Costs.indel` and longest common subsequence length `lcsLength`
     (`two_mul_pathProfit_paper_add_indel_cost`, `pathProfit_paper_max_iff_indel_min`).
   - Under unit Levenshtein distance (`Costs.unit`, where substitution costs `1`), maximizing
     `pathProfit 1 1 2` can select a strictly suboptimal alignment:
     `not_paper_profit_optimality_unit_editDist` exhibits `u = [C, A, A]` and `v = [G, G, C]`,
     where a path achieving maximum profit `7` has unit edit distance `4`, whereas the optimal
     unit edit distance is `3` (profit `6`). Similarly, `not_general_profit_optimality_unit_editDist`
     shows that `(x, y, z) = (3, 1, 2)` satisfies `x, y, z > 0` and `z > y` yet penalizes diagonal
     matches relative to pairs of indels on `u = [A], v = [A]`.
   - **Sharp repair**: `pathProfit_add_unit_cost_of_linear` and `pathProfit_max_iff_unit_min`
     prove that whenever `x < y` and `z + x = 2 * y` (for example `(x, y, z) = (1, 2, 3)`),
     maximizing `pathProfit x y z` is exactly equivalent to minimizing unit Levenshtein edit
     distance (`Costs.unit`).

2. **Section 4.4 Figure 8 profit-calculation circuit (`main.tex:461-524`, `arXiv:2307.04479`) and
   Section 4.2 remark (`main.tex:412`)**:
   - In Figure 8 (`main.tex:511`), the match-bonus `+1` increment on the profit register is
     negatively controlled only on the XORed character register `q[6]`, without conditioning on
     both transition qubits `(step_horz, step_vert) = (1, 1)`. As proved in
     `fig8_literal_violates_table1`, this causes the literal Figure 8 step unitary to add `+1`
     on a no-transition step `|00⟩` (yielding `1 ≠ 0`) and on a horizontal step `|10⟩` (yielding
     `2 ≠ 1`) whenever the characters at the current counters agree, disagreeing with Table 1
     (`main.tex:228-236`).
   - **Repair**: `repairedStepUnitary` adds the `(stepH && stepV)` control to the match-bonus
     increment and uncomputes the character scratch registers; `repairedStepUnitary_eval_ket` and
     `repairedMultiStep_editPath` prove that it computes the exact Table 1 transition profits and
     accumulates `pathProfit 1 1 2 u v p` along any valid `EditPath`.
   - In Section 4.2 (`main.tex:412`), the prose remarks that "the maximum profit from a single step
     is equal to 1"; each individual `+1` quantum-adder invocation in Figure 8 adds at most `1`,
     whereas Table 1 (`main.tex:235`) and Section 3.4 (`main.tex:254-256`) assign single-transition
     profit up to `x + z = 3` (realized by three `+1` calls per step in Figure 8).

3. **Section 4.7 complexity analysis and Grover determinism (`main.tex:55`, `main.tex:627`,
   `main.tex:637-640`, `main.tex:644`, `arXiv:2307.04479`)**:
   - Section 4.5 applies Grover / Ahuja–Kapoor maximum finding over an array `D` of size `S` in
     `O(√S)` queries (`grover_search_upper_bound`), and Section 4.7 substitutes the sequence
     length `N` for `S` to obtain `O(N) + O(√N) = O(N)`.
   - However, the Hadamard layer on `2 * t` step qubits (`t ≥ N`) generates a uniform
     superposition over `S = 4 ^ t ≥ 4 ^ N` candidate transition sequences
     (`hadamardLayer_step_register_uniform`, `four_pow_le_circuit_path_space`), and even
     restricting strictly to valid edit-graph paths from `(0, 0)` to `(N, N)` yields
     `S = delannoy N N ≥ 3 ^ N` paths (`card_editPath`, `three_pow_le_delannoy_diag`).
   - By the BBBV quantum query lower bound (`Cslib.Quantum.card_sub_two_le`), any unstructured
     quantum search achieving probability at least `2 / 3` over either search space requires
     `T = Ω(2^N)` (`circuit_search_query_lower_bound`) or `T = Ω(3^{N/2})`
     (`validPath_search_query_lower_bound`), formally refuting `O(√N)`, `O(N)`, and every
     polynomial bound `O(N^d)` via
     `Papers.arxiv_2307_04479.refute_sqrt_time_quantum_search_validPaths`,
     `Papers.arxiv_2307_04479.refute_linear_time_quantum_search_validPaths`,
     `Papers.arxiv_2307_04479.refute_poly_time_quantum_search_validPaths`, and
     `Papers.arxiv_2307_04479.refute_poly_time_quantum_search_circuit`, with vanishing Grover
     success probability under `O(N)` iterations proved by
     `Papers.arxiv_2307_04479.grover_fails_under_linear_queries_validPaths` and
     `Papers.arxiv_2307_04479.grover_fails_under_linear_queries_circuit` (standing-hypothesis
     non-vacuity witness: `Papers.arxiv_2307_04479.standing_hypotheses_nonvacuous`).
   - Moreover, by `Papers.arxiv_2307_04479.refute_grover_deterministic`,
     `Papers.arxiv_2307_04479.refute_grover_deterministic_validPaths`, and
     `Papers.arxiv_2307_04479.refute_grover_deterministic_circuit` (corollaries of
     `Papers.arxiv_2307_04479.grover_not_deterministic`,
     `Papers.arxiv_2307_04479.grover_not_deterministic_validPaths`, and
     `Papers.arxiv_2307_04479.grover_not_deterministic_circuit`, proved via a Chebyshev
     denominator argument), Grover's algorithm has success probability strictly below `1` for
     every iteration count `k` whenever `S ≥ 5` (covering all `N ≥ 2` and `t ≥ 2`).
