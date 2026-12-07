# Global Synthesis of CNOT Circuits with Holes (`arXiv:2308.16496`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, algorithms, mathematical soundness theorems, and worked
matrix/circuit examples from Ewan Murphy and Aleks Kissinger, *Global Synthesis of CNOT Circuits
with Holes* (`arXiv:2308.16496`, QPL 2023, DOI `10.4204/EPTCS.384.5`), proved unconditionally
under standard Lean axioms.

## Source & Attribution

- **Title**: *Global Synthesis of CNOT Circuits with Holes*
- **Author(s)**: Ewan Murphy, Aleks Kissinger
- **Copyright**: Copyright © 2023 Ewan Murphy, Aleks Kissinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.16496 (`arXiv:2308.16496v1`); DOI: https://doi.org/10.4204/EPTCS.384.5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, soundness claims, and worked examples from Sections 2.1–3
of `main.tex` (Definition 2.1, Algorithms 1–4, Figures 1–2, and
Figures 6–7) are formalized unconditionally under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `CslibFrontier` quantum-circuit carriers (`Cslib.Quantum.Qubits`, `Gate`,
`PlacedGate`, `Circuit`, `Matrix.transvection`, and `SimpleGraph.IsCutVertex`).

Section 4 (`sec:resandcon`, lines 809–844) consists of empirical CNOT-overhead benchmarks on
randomly generated circuits over 9–20 qubit hardware graphs (Figures 9–10 and Table 1), which are
computational experiments outside formal theorem scope.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2308_16496.ParityMatrix` | Section 2.1 (`sec:paritymatrix`): `CnotGate`, `CnotCircuit`, `ZMod 2` parity matrices (`Matrix.transvection`), unitary faithfulness on `Cslib.Quantum.Qubits n`, and Figures 1–2 worked examples |
| `Papers.arxiv_2308_16496.RowCol` | Section 2.2 (`sec:rowcol`) & Algorithm 1 (`alg:rowcol`): `SupportedOn`, `exists_nonCutting_vertex` (via `TauCeti`'s `SimpleGraph.IsCutVertex`), BFS-tree elimination `rowColElim`, and full `rowCol` soundness |
| `Papers.arxiv_2308_16496.QuantumComb` | Section 2.3 (`sec:combs`), Algorithm 2 (`alg:plugging`), & Definition 2.1 (`def:comb`): `GateOp`, `MixedCircuit`, `CommuteEquiv`, `splitCausalAfter`, `combCompose`, `IsComb`, cyclic failure witnesses, and `natCircuitMatrix_plug_eq_contract` |
| `Papers.arxiv_2308_16496.CombDecompose` | Algorithm 3 (`alg:decomp`): temporal-qubit schedules (`temporalAt`, `logicalOfFin`, `holesRev`), `RespectsSchedule`, `combCompose_of_respectsSchedule`, `combCompose_matrix_eq_of_parityMatrix_eq`, `combDecompose`, `combDecompose_isComb`, and `combDecompose_roundtrip_matrix` |
| `Papers.arxiv_2308_16496.CombSynth` | Section 3 (`sec:combsynth`) & Algorithm 4 (`alg:combsynth`): `IsAvailable`, `IsExtractible`, `subMatrix`, `temporalAt_chain`, `IsCombParityMatrix`, `exists_extractible_of_combDecompose`, `combSynth`, `combSynth_plugged_correct`, end-to-end `routeCircuit`, Figures 6–7 verification, and the 4-qubit path graph witness `path4_routing_witness` |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2308_16496`) |
| :--- | :--- |
| Section 2.1 (`sec:paritymatrix`, L287–327): CNOT parity matrix & unitary faithfulness | `CnotGate`, `CnotCircuit`, `CnotCircuit.parityMatrix`, `CnotCircuit.isUnit_parityMatrix`, `CnotCircuit.eval_ket`, `CnotCircuit.matrix_eq_iff_parityMatrix_eq` |
| Figure 1 (`fig:cnotparitymatrix`, L300) & Section 2.1 inverse/row-op correspondence (L310) | `fig1_cnot_parityMatrix`, `CnotCircuit.parityMatrix_reverse_mul`, `CnotCircuit.parityMatrix_reverse_of_mul_eq_one` |
| Section 2.2 (`sec:rowcol`, L358) & Algorithm 1 (`alg:rowcol`, L370): RowCol synthesis | `exists_nonCutting_vertex`, `rowColElim`, `rowColElim_spec`, `rowCol`, `rowCol_respectsTopology`, `rowCol_parityMatrix`, `rowCol_matrix` |
| Figure 2 & Section 2.2 worked example (`fig:paritymatrixexample`, L443–536) | `fig2ParityMatrix`, `fig2RowColOps`, `fig2_rowCol_reduction` |
| Section 2.3 (`sec:combs`, L546–596) & Algorithm 2 (`alg:plugging`, L574): Comb composition | `GateOp`, `MixedCircuit`, `CommuteEquiv`, `CommuteEquiv.natCircuitMatrix_eq`, `splitCausalAfter`, `combCompose`, `natCircuitMatrix_plug_eq_contract` |
| Definition 2.1 (`def:comb`, L598) & cyclic non-comb remark (L603) | `IsComb`, `direct_cycle_not_isComb`, `causal_cycle_not_isComb` |
| Algorithm 3 (`alg:decomp`, L605) & comb-validity/round-trip claims (L603, L638) | `combDecompose`, `combDecomposeCnot`, `combDecompose_isComb`, `combCompose_of_respectsSchedule`, `combCompose_matrix_eq_of_parityMatrix_eq`, `combDecompose_roundtrip_matrix` |
| Section 3 (L664–666): Available/extractible qubits & maximal transitive hole chains | `IsAvailable`, `IsExtractible`, `subMatrix`, `temporalAt_isAvailable`, `isAvailable_iff_mem_temporalAt`, `temporalAt_chain` |
| Section 3 (L693): Latest cut-out temporal qubit is always extractible | `IsCombParityMatrix`, `IsCombParityMatrix.of_combDecompose`, `exists_extractible_of_combDecompose` |
| Algorithm 4 (`alg:combsynth`, L670) & global routing claim (L638, L711) | `combSynth`, `combSynth_parityMatrix`, `combSynth_isComb`, `combSynth_respectsLogicalTopology`, `combSynth_plugged_correct`, `routeCircuit`, `routeCircuit_respectsTopology`, `routeCircuit_matrix`, `routeCircuit_eval` |
| Figures 6–7 (`fig:submatrixgen`, `fig:submatrixrowop`, L713–800) | `fig6_parityMatrix`, `fig6_rsched`, `fig6_submatrix`, `fig7_ops`, `fig7_combSynth_reduction`, `fig7_isComb` |
| Non-complete hardware topology non-vacuity witness | `path4`, `path4_connected`, `sampleUnroutedCircuit`, `path4_routing_witness` |

## Upstream Declarations Reused

- **`CslibFrontier`**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.not`, `Cslib.Quantum.Circuit.matrix`, `Cslib.Quantum.Circuit.eval`, `Cslib.Quantum.AgreeOff`, `Cslib.Quantum.PlacedGate.mapWires`, `Cslib.Quantum.Circuit.mapWires`, `Cslib.Quantum.Circuit.matrix_mapWires`.
- **`TauCeti`**: `SimpleGraph.IsCutVertex`, `SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support`.
- **`Mathlib`**: `Matrix.transvection`, `SimpleGraph.Connected`, `SimpleGraph.dist`, `SimpleGraph.Connected.exists_connected_induce_compl_singleton_of_finite_nontrivial`, `ZMod`, `Relation.ReflTransGen`.
