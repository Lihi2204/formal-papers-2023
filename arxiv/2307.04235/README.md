# Optimizing an LTS-Simulation Algorithm (`arXiv:2307.04235`)

Lean 4 formalization of *Optimizing an LTS-Simulation Algorithm (Technical Report)* by Lukáš Holík
and Jiří Šimáček (`arXiv:2307.04235v1`, 2023 arXiv version of Technical Report No. FIT-TR-2009-03).

## Source & Attribution

- **Title**: *Optimizing an LTS-Simulation Algorithm (Technical Report)*
- **Author(s)**: Lukáš Holík, Jiří Šimáček
- **Copyright**: Copyright © 2023 Lukáš Holík, Jiří Šimáček (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.04235 (`arXiv:2307.04235v1`; version of Technical Report No. FIT-TR-2009-03, FIT BUT, 2009)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical definitions, algorithmic correctness theorems,
amortized time and space complexity analyses, and tree-automaton simulation reductions in
`arXiv:2307.04235` (Sections 2–6), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

The formalization reuses upstream carriers from `Cslib`, `TauCeti`, and `Mathlib`:
- `Cslib.LTS`, `Cslib.LTS.IsHomSimulation`, `Cslib.LTS.HomSimilarity`, `Cslib.LTS.reverse`,
  `Cslib.LTS.setImage`, `Cslib.LTS.outgoingLabels`, `Cslib.LTS.HasOutLabel`
  (`Cslib.Foundations.Semantics.LTS.*`)
- `Finpartition` (`Mathlib.Order.Partition.Finpartition`),
  `TauCeti.Order.Partition.Finpartition.bipartition`, and
  `TauCeti.Order.Partition.Finpartition.refinementParent`
  (`TauCeti.Order.Partition.Finpartition`)
- `IsPreorder` and `IsPartialOrder` (`Mathlib.Order.Defs.Unbundled`)

All declarations reside in `namespace Papers.arxiv_2307_04235` and are exported through
`Papers/arxiv_2307_04235.lean`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2307_04235.lean` | Root export module |
| `Papers/arxiv_2307_04235/Defs.lean` | Partition-relation pairs, `∼_I` (`maxSim`), `Out` (`outputPreorder`), `I ∩ Out` (`interOut`), block splitting, and Note 2 counterexample |
| `Papers/arxiv_2307_04235/LRT.lean` | LRT transition relation, well-foundedness, loop invariants, and Theorem 1 (`theorem_LRT`) |
| `Papers/arxiv_2307_04235/Counterexamples.lean` | Note 1 counterexample (`lrtLiteralStep_counterexample`) for Algorithm 1 counter decrement |
| `Papers/arxiv_2307_04235/OLRT.lean` | Claim 1 (`claim1_skip_not_in`), Claim 2 (`claim2_restrict_remove`), and OLRT correctness (`olrt_correct`) |
| `Papers/arxiv_2307_04235/Traces.lean` | Execution traces, monotonicity, disjointness of processed remove sets, and uniqueness of removed block pairs |
| `Papers/arxiv_2307_04235/Complexity.lean` | Lines 14–16, lines 17–20, `I ∩ Out` initialization, counter allocation, OLRT space & overall time bounds, and LRT comparison bounds |
| `Papers/arxiv_2307_04235/TreeAutomata.lean` | Bottom-up tree automata, downward/upward simulations, `A^•`/`A^⊙`, Theorem 2 (`tree_sim_theorem`), output-preorder & extension characterizations, and Note 3 counterexample |
| `Papers/arxiv_2307_04235/TreeAutomataComplexity.lean` | Specialized OLRT and LRT space/time complexity bounds for downward and upward tree-automaton simulation |
| `Papers/arxiv_2307_04235/Witnesses.lean` | Concrete non-degenerate joint witnesses inhabiting the hypotheses of the LTS and tree-automaton theorems |

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2307_04235.*`) |
| :--- | :--- |
| Preliminaries: coarsest partition-relation pair, `∼_I`, `Out`, `I ∩ Out` (§2, L349–399; §4, L481–497) | `PartitionRelPair`, `coarsestPairOfRel`, `maxSim`, `maxSim_top_iff_homSimilarity`, `outputPreorder`, `interOut`, `maxSim_interOut_iff` |
| **Theorem 1** (L469–474): LRT termination and correctness | `theorem_LRT` |
| **Claim 1** (L503–530): skipping iterations with `a ∉ in(B)` preserves output | `claim1_skip_not_in` |
| **Claim 2** (L533–575): restricting `Remove` by `S \ δ_a⁻¹(S)` preserves `Split` and step state | `claim2_restrict_remove`, `lrtOutInvariant_of_reachable` |
| **OLRT correctness & termination** (§4, L476–594) | `olrt_correct`, `olrt_wf`, `olrt_exists_terminal` |
| **OLRT & LRT trace disjointness and uniqueness** (§5, L643–646, L681–689, L730–738) | `lrtTrace_remove_disjoint`, `olrtTrace_remove_disjoint`, `lrtTrace_removedPair_unique`, `olrtTrace_removedPair_unique` |
| **OLRT & LRT lines 14–16 and 17–20 work bounds** (§5, L656–689, L776) | `lrt_lines14to16_bound`, `olrt_lines14to16_bound_out`, `olrt_lines14to16_bound_in`, `lrt_lines17to20_bound`, `olrt_lines17to20_bound` |
| **OLRT initialization, space, and overall time complexity** (§5, L692–700, L771–786) | `initOutRefinementWork_bound`, `olrt_space_bound`, `olrt_counterAllocWork_bound`, `olrt_overall_time_bound` |
| **LRT comparison complexity** (§5, L770, L789–790) | `lrt_whileLoop_time_and_space_bound` |
| **Theorem 2** (L885–888): downward & upward TA simulation via `A^•`, `A^⊙` | `tree_sim_theorem`, `downward_sim_iff`, `upward_sim_iff` |
| **TA output-preorder & simulation extensions** (§6, L903–906, L915–926) | `downward_outputPreorder_lhs_iff`, `upward_outputPreorder_env_iff`, `downward_sim_lhs_iff`, `downward_sim_equiv_lhs_iff`, `upward_sim_env_iff` |
| **Downward TA OLRT & LRT space/time complexity** (§6, L939–949, L959–961) | `downward_olrt_complexity`, `downward_lrt_complexity` |
| **Upward TA OLRT & LRT space/time complexity** (§6, L950–955, L962–964) | `upward_olrt_complexity`, `upward_olrt_complexity_of_le`, `upward_lrt_complexity` |
| **Concrete non-degenerate joint witnesses** | `lts_joint_nonvacuity_witness`, `tree_automaton_joint_nonvacuity_witness` |

## Formalization Notes

Three minor typographical slips in `arXiv:2307.04235` (`main.tex`)
affect literal formalization of definitions or algorithm steps; in each case we verify a concrete
counterexample to the literal text under standard Lean axioms and formalize the intended
mathematical formulation used by the paper's proofs and downstream theorems:

1. **Counter decrement multiplicity in Algorithm 1 (`main.tex:111-112`, `arXiv:2307.04235`)**:
   Algorithm 1 writes `for all b ∈ Σ and v ∈ δ_b⁻¹(D) do Count_b(v, C) ← Count_b(v, C) - 1`,
   which decrements the counter by `1` per predecessor state `v` rather than by `|δ_b(v) ∩ D|`
   (once per transition `(v, w) ∈ δ_b` with `w ∈ D`, as required to preserve the invariant
   `Count_b(v, C) = |δ_b(v) ∩ ⋃ Rel(C)|` stated at `main.tex:448-449` and `main.tex:666-667`).
   Under the literal per-state decrement, the counter can remain strictly positive after `D` is
   removed even when `v` has multiple `b`-transitions into `D` and none into the remaining
   `Rel(C)` blocks, causing LRT to terminate with a non-simulation relation.
   - Counterexample: `Papers.arxiv_2307_04235.lrtLiteralStep_counterexample`
     (`Papers/arxiv_2307_04235/Counterexamples.lean`), constructing a 5-state, 2-label LTS where a
     literal LRT execution reaches a terminal state still relating `(0, 1)` although
     `¬maxSim T ⊤ 0 1`.
   - Formalized step: `lrtCountDecr` decrements by `∑ D ∈ rmBlocks, |postImage T b v ∩ D|`,
     matching `main.tex:448-449` and yielding Theorem 1 (`theorem_LRT`), Claim 1, Claim 2, OLRT
     correctness (`olrt_correct`), and all Section 5 complexity bounds.

2. **Set formula for the output preorder `Out` (`main.tex:484-486`, `arXiv:2307.04235`)**:
   Line 485 writes `Out = ⋂_{a ∈ Σ} δ_a⁻¹(S) × δ_a⁻¹(S)`, immediately followed on line 486 by the
   intended characterization `(u, v) ∈ Out ↔ out(u) ⊆ out(v)` (which is `⋂_{a ∈ Σ} ((δ_a⁻¹(S) × δ_a⁻¹(S)) ∪ ((S \ δ_a⁻¹(S)) × S))`).
   The literal intersection on line 485 excludes any state lacking an outgoing `a`-transition and is
   not reflexive in general.
   - Counterexample: `Papers.arxiv_2307_04235.literalOutFormula_ne_outputPreorder`
     (`Papers/arxiv_2307_04235/Defs.lean`), exhibiting a 2-state, 1-label LTS (`Fin 2`, `Fin 1`) with
     transition `0 -0-> 0` where `(1, 1) ∈ outputPreorder T` holds while
     `(1, 1) ∈ literalOutFormula T` fails.
   - Formalized definition: `outputPreorder T u v := ∀ a, T.HasOutLabel u a → T.HasOutLabel v a`,
     matching line 486.

3. **Upward translation `A^⊙` and initial relation `I^⊙` (`main.tex:875, 878`, `arXiv:2307.04235`)**:
   On line 875, `(t(i)^⊙, q^⊙) ∈ δ_a^⊙` uses an unbound symbol `a` in place of the rule's label `f`
   (`δ_f^⊙`). On line 878, `I^⊙` states `r ∈ F → q ∈ F`, reversing condition (ii) of upward
   simulation (`q ∈ F → r ∈ F`, `main.tex:827`); under the reversed implication, Theorem 2
   (`main.tex:885-888`) fails on a 2-state automaton with no rules and `F = {1}`.
   - Counterexample: `Papers.arxiv_2307_04235.upward_literal_init_counterexample`
     (`Papers/arxiv_2307_04235/TreeAutomata.lean`), showing `(0, 1) ∈ U` while
     `(0^⊙, 1^⊙) ∉ ∼^⊙_lit`.
   - Formalized definition: `upwardLTS` uses `δ_f^⊙` and `upwardInit` uses `q ∈ A.final → r ∈ A.final`,
     yielding Theorem 2 (`tree_sim_theorem`) and all Section 6 complexity bounds.

4. **Asymptotic regime for upward tree-automaton bounds (`main.tex:950-954, 962-964`, `arXiv:2307.04235`)**:
   Line 951 contains a prose slip ("runs in time `O(Space_U)`" for "space `O(Space_U)`"), and the
   simplified expressions `Space_U`, `Time_U`, `Space_U^{old}`, and `Time_U^{old}` absorb `|Q|`
   into `|Env|`, `|Q/U|` into `|Env/U|`, and (in `Space_U^{old}`) `r_m` into `|Σ|`. We prove both
   the unconditional exact bound (`upward_olrt_complexity`, which retains the explicit `|Q|` and
   `|Q/U|^2` terms) and the simplified bounds under `|Q| ≤ |Env|`, `|Q/U| ≤ |Env/U|` (and
   `r_m ≤ |Σ|` for LRT) in `upward_olrt_complexity_of_le` and `upward_lrt_complexity`.
