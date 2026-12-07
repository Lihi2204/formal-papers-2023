# Directional Movement of a Collective of Compassless Automata on Square Lattice of Width 2

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergey V. Sapunov's preprint *Directional movement of a collective of compassless automata on square lattice of width 2* (`arXiv:2309.00292v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Directional movement of a collective of compassless automata on square lattice of width 2*
- **Author(s)**: Sergey V. Sapunov
- **Copyright**: Copyright © 2023 Sergey V. Sapunov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.00292 (`arXiv:2309.00292v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies collectives of type `(1, m)` consisting of one active compassless finite automaton `A₁` and `m` distinguishable single-state pebbles `A₂, …, A_{m+1}` operating on the infinite square lattice of width `2`, `E = ℤ × ℤ₂`. Each member observes only the subset of collective members at its current vertex and the unordered set of member subsets at the three neighboring vertices, and outputs either `stay` or a target occupant subset (where `∅` selects an arbitrary free neighbor nondeterministically). Pebbles have a single internal state and may move only when co-located with `A₁` and to the same destination vertex as `A₁`.

This formalization establishes the sharp threshold `m = 4`:
- No collective of type `(1, 0)`, `(1, 1)`, `(1, 2)`, or `(1, 3)` can maintain directed movement from any initial configuration: in every case there exists a valid execution whose member coordinates remain bounded for all time.
- There exists an explicit collective of type `(1, 4)` (implementing Algorithm 1) and an initial configuration from which every execution advances by `(1, 0)` per iteration (taking either `9` or `11` steps per iteration) while maintaining diameter at most `2`.

## Main Results

| Source Item (`arXiv:2309.00292v1`) | Lean Declaration | Summary |
| :--- | :--- | :--- |
| Section 2 (`main.tex:166`) | `Papers.arxiv_2309_00292.isIsolatedSubcollective_compl` | Isolation of a sub-collective implies isolation of its complement. |
| Theorem 1 (`main.tex:170-178`) | `Papers.arxiv_2309_00292.theorem_one` (`theorem_one_part1`–`theorem_one_part4`) | No compassless collective of type `(1, m)` with `m ≤ 3` maintains directed movement on `ℤ × ℤ₂` from any initial configuration (via `exists_bounded_execution_of_le_three`). |
| Isolated sub-collectives (`main.tex:185, 194, 216`) | `Papers.arxiv_2309_00292.not_isDirectedCollective_of_proper_isolated`, `not_isDirectedCollective_of_isolated_card_le_four` | Any collective admitting a proper nonempty isolated sub-collective, or an isolated sub-collective containing `A₁` and at most three pebbles, does not perform directed movement. |
| Algorithm 1 (`main.tex:300-327`) | `Papers.arxiv_2309_00292.alg1Collective`, `Papers.arxiv_2309_00292.alg1InitPos`, `Papers.arxiv_2309_00292.alg1_iteration`, `Papers.arxiv_2309_00292.alg1_strictValidMove_all` | Explicit `(1, 4)` collective and initial configuration whose every iteration advances by `(1, 0)` in `9` or `11` steps with diameter `≤ 2` and strict neighbor matching at every step. |
| Theorem 2 (`main.tex:289-291`) | `Papers.arxiv_2309_00292.theorem_two`, `Papers.arxiv_2309_00292.alg1_isDirected` | Existence of a `(1, 4)` collective maintaining directed movement on `ℤ × ℤ₂`, together with explicit `9`-step and `11`-step uniform directed executions (`alg1_both_branches_exist`, `alg1_branches_uniform`). |

## Formalization Notes

In the formal definition of directed movement at `main.tex:143` of `arXiv:2309.00292v1`, an implementation is called directed if there exist constants `c₁, c₂ ∈ ℕ` such that the diameter satisfies `d_𝒜 ≤ c₁` and for every moment `t` there exist `t', t'' ≤ c₂` with `v_𝒜(t + t') - v_𝒜(t) = v_𝒜(t + t' + t'') - v_𝒜(t + t')`. Two literal aspects of this wording diverge from the paper's intended directional-progress condition (as used in `main.tex:85-87` and in the cycle analysis of `main.tex:372-388`):

1. **Nonzero fixed-direction requirement (`main.tex:143` vs. Theorem 1).** Because `0 ∈ ℕ` (`main.tex:78`) and zero or varying displacements are not excluded in `main.tex:143`, a stationary single automaton satisfies the literal condition on every execution even when `0 < t', t''` are required (`Papers.arxiv_2309_00292.stationary_single_satisfies_literal_pos`). Moreover, even if nonzero displacements `v_𝒜(t + t') - v_𝒜(t) ≠ (0, 0)` are required without fixing a common direction, a bounded type `(1, 2)` execution oscillating strictly between `(0, 0)` and `(1, 0)` satisfies the literal equation with `c₁ = 1` and `c₂ = 5` (`Papers.arxiv_2309_00292.oscillating_one_two_satisfies_literal_nonzero`).
2. **Checkpoint sequence vs. arbitrary intermediate moments (`main.tex:143` vs. Algorithm 1 in `main.tex:300-388`).** In the proof of Theorem 2 (`main.tex:372-388`), the displacement identity `v_𝒜(t + t') - v_𝒜(t) = v_𝒜(t + t' + t'') - v_𝒜(t + t') = (1, 0)` is established at iteration-boundary times `T₀ = 0 < T₁ < T₂ < …` with `T_{k+1} - T_k ∈ {9, 11}`. If instead the equation with `0 < t', t''` is required at every intermediate step `t ∈ ℕ`, then the valid execution `alg1MixedExec` of Algorithm 1 that takes the `else`-branch in iteration `0` and the `if`-branch in every subsequent iteration violates the equation at `t = 9` for every bound `c₂` (`Papers.arxiv_2309_00292.alg1_mixed_not_literal_pos`), because the second centroid coordinate is `2/5` at `t = 9` (`coord_snd_alg1MixedExec_nine`) and lies in `{1/5, 3/5}` for all `t > 9` (`coord_snd_alg1MixedExec_gt_nine`).

Accordingly, `Papers.arxiv_2309_00292.IsDirectedExec` formalizes the natural repaired definition matching `main.tex:85-87` and `main.tex:372-388`: bounded diameter `d_𝒜(t) ≤ c₁` at all times together with a bounded-gap checkpoint sequence `0 = T 0 < T 1 < …` (`0 < T (k + 1) - T k ≤ c₂`) advancing by a constant nonzero vector `w ≠ (0, 0)` per checkpoint step. Under this definition, both Theorem 1 (via universal existence of bounded executions for `m ≤ 3`) and Theorem 2 (via Algorithm 1 as stated) hold unconditionally.

3. **Totalization of unmatched move outputs (`main.tex:113`).** At `main.tex:113`, an output `y = .move s` directs an automaton to move to a neighboring vertex whose occupant set equals `s`. To ensure the one-step transition relation is serial (`exists_validStep`) so every collective admits infinite executions rather than deadlocking (which would otherwise make `IsDirectedCollective` vacuously true), `ValidMove` falls back to staying at the current vertex `u` when no neighbor has occupant set `s`, while `StrictValidMove` captures exact neighbor matching. `Papers.arxiv_2309_00292.alg1_strictValidMove_all` proves that every execution of Algorithm 1 starting from `alg1InitPos i` satisfies `StrictValidMove` at every step `t : ℕ` and never invokes the stay-in-place fallback.

## Module Structure

- `Papers/arxiv_2309_00292/Defs.lean`: lattice `ℤ × Fin 2`, compassless automata and type `(1, m)` collectives, nondeterministic executions, centroid, diameter, directed movement, isolated sub-collectives, and the invariant/escape splicing lemma.
- `Papers/arxiv_2309_00292/TrapModes.lean`: adversary trap invariants (Modes 0, 1, 2, 3, and 3-escape) for collectives with at most three pebbles.
- `Papers/arxiv_2309_00292/Impossibility.lean`: remaining trap modes, free-walk reduction, boundedness theorem `exists_bounded_execution_of_le_three`, and Theorem 1 (`theorem_one`, `theorem_one_part1`–`theorem_one_part4`).
- `Papers/arxiv_2309_00292/AlgorithmOne.lean`: Algorithm 1 collective `alg1Collective`, cycle verification `alg1_iteration`, strict step matching `alg1_strictValidMove_all`, Theorem 2 (`theorem_two`, `alg1_isDirected`), and explicit branch executions.
- `Papers/arxiv_2309_00292/FormalizationNotes.lean`: compiling counterexamples supporting the formalization notes above.
