# Node Connectivity Augmentation of Highly Connected Graphs (`arXiv:2311.17010`)

`sorry`-free Lean 4 formalization of every theorem, lemma, and corollary in the compiled source (`main.tex`, Section 2) of Waldo Galvez, Dylan Hyatt-Denesik, Afrouz Jabal Ameli, and Laura Sanita, *"Node Connectivity Augmentation of Highly Connected Graphs"* (`arXiv:2311.17010`), together with full proofs of the referenced preliminary theorems (`thm:from_connectivity_to_obstructions` and `thm:ChainDecomposition`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with explicit polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) and formal approximation certification (`Cslib.Complexity.NPOptimizationProblem.IsApproximate 2`).

## Source & Attribution

- **Title**: *Node Connectivity Augmentation of Highly Connected Graphs*
- **Author(s)**: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz Jabal Ameli, Laura Sanita
- **Copyright**: Copyright © 2023 Waldo Galvez, Dylan Hyatt-Denesik, Afrouz Jabal Ameli, Laura Sanita (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.17010 (`arXiv:2311.17010`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Coverage

| Source item (`main.tex`) | Lean declaration(s) | Module(s) |
| :--- | :--- | :--- |
| `(n - d)`-Node-Connectivity Augmentation & `d`-Obstruction Covering (`main.tex:117, 159-160, 178`) | `Papers.arxiv_2311_17010.NodeConnAugInstance`, `IsFeasibleAug`, `IsObstruction`, `ObstructionCoverInstance`, `IsFeasibleObstructionCover`, `NodeConnAug4Table`, `nodeConnAug4Problem` | `Defs.lean`, `MainTheorem.lean` |
| Referenced Prelim. Theorem (`thm:from_connectivity_to_obstructions`, cited at `main.tex:178, 254`) | `Papers.arxiv_2311_17010.isVertexConnected_sub_add_one_iff_no_obstruction`, `isVertexConnected_sub_iff_no_obstruction`, `isFeasibleAug_iff_isFeasibleObstructionCover` | `Obstructions.lean` |
| Referenced Prelim. Theorem (`thm:ChainDecomposition`, cited at `main.tex:180, 203, 231, 237, 245, 254`) | `Papers.arxiv_2311_17010.theorem_ChainDecomposition`, `findChainDecompositionData_spec`, `findChainDecompositionTable_eq`, `computableInPolyTime_findChainDecompositionTable` | `ChainDecompositionAux.lean`, `ChainDecompositionBuild.lean`, `ChainDecomposition.lean`, `PolyTimeChainDefs.lean`, `PolyTimeChain.lean`, `PolyTimeChainEq.lean` |
| **Theorem** (`thm:3/2-apx`, `main.tex:173-176`) | `Papers.arxiv_2311_17010.theorem_3_2_approx`, `theorem_3_2_approx_graph`, `theorem_3_2_approx_obstruction` | `MainTheorem.lean`, `PolyTimeLowDeg.lean`, `PolyTimeApproxEq.lean` |
| **Corollary** (`cor:4regularFactorization`, `main.tex:187-189`) | `Papers.arxiv_2311_17010.corollary_4regularFactorization`, `corollary_4regularFactorization_polyTime` | `Factorization.lean`, `PolyTimeFactorization.lean` |
| **Lemma** (`lem:SEdgeCover`, `main.tex:198-201`) | `Papers.arxiv_2311_17010.lemma_SEdgeCover`, `lemma_SEdgeCover_polyTime`, `solveMultiNEdgeCoverTable_eq` | `EdgeCoverAux.lean`, `EdgeCover.lean`, `MultiEdgeCover.lean`, `PolyTimeEdgeCoverDefs.lean`, `PolyTimeEdgeCover.lean`, `PolyTimeMultiEdgeCover.lean` |
| **Lemma** (`lem:reducedegrees`, `main.tex:235-239`) | `Papers.arxiv_2311_17010.lemma_reducedegrees`, `lemma_reducedegrees_polyTime` | `DegreeReductionCore.lean`, `DegreeReductionAux.lean`, `DegreeReduction.lean`, `PolyTimeReduction.lean`, `PolyTimeReductionEq.lean` |
| **Lemma** (`lem:degree12edgecover`, `main.tex:243-246`) | `Papers.arxiv_2311_17010.lemma_degree12edgecover`, `lemma_degree12edgecover_polyTime` | `LadderStructure.lean`, `LocalComponentSolverDefs.lean`, `LocalComponentSolver.lean`, `LowDegreeSolverCore.lean`, `LowDegreeSolverAux.lean`, `LowDegreeSolver.lean`, `PolyTimeLocalSmall.lean`, `PolyTimeLocalSolver.lean`, `PolyTimeLowDeg.lean`, `PolyTimeLocalSmallEq.lean`, `PolyTimeLocalSolverEq.lean`, `PolyTimeLowDegEq.lean` |

### Key Algorithmic & Proof Components

- **Edmonds' Minimum-Weight Perfect Matching** (`WeightedMatchingDefs.lean`, `WeightedMatchingInv.lean`, `WeightedMatchingGrow.lean`, `WeightedMatchingDual.lean`, `WeightedMatchingShrink.lean`, `WeightedMatchingExpand.lean`, `WeightedMatchingReroot.lean`, `WeightedMatchingAugment.lean`, `WeightedMatching.lean`, `PolyTimeBasic.lean`, `PolyTimeCombinators.lean`, `PolyTimeMatchingEnc.lean`, `PolyTimeMatchingStepsA.lean`, `PolyTimeMatchingStepsB.lean`, `PolyTimeMatchingInv.lean`, `PolyTimeMatching.lean`): self-contained primal-dual blossom algorithm over integer edge weights with certified polynomial-time multi-tape Turing computability, powering `lem:SEdgeCover`, `lem:reducedegrees`, and `lem:degree12edgecover`.
- **Eulerian `4`-Regular Factorization** (`Factorization.lean`, `PolyTimeFactorization.lean`): builds on `Cslib.Algorithms.Lean.Euler.eulerianTrail` to decompose any `4`-regular graph (and padded auxiliary multigraphs) into two `2`-regular spanning subgraphs in polynomial time.
- **Chain Decomposition & Degree Reduction** (`ChainDecompositionAux.lean`, `ChainDecompositionBuild.lean`, `ChainDecomposition.lean`, `DegreeReductionCore.lean`, `DegreeReductionAux.lean`, `DegreeReduction.lean`, `PolyTimeChainDefs.lean`, `PolyTimeChain.lean`, `PolyTimeChainEq.lean`, `PolyTimeReduction.lean`, `PolyTimeReductionEq.lean`): constructs the chain decomposition of graphs without `5`-obstructions (hexagonal prism and ladder components), computes the half-cost partial cover `F₁` via `lem:SEdgeCover` and `cor:4regularFactorization`, and constructs `(G'', L'', c'')` with `componentDegree ≤ 2` and polynomial-time lifting (omitting doubly-detached cut edges whose replacement by an isolated dummy edge would lie outside every `4`-obstruction, leaving the family of `4`-obstructions and optimum unchanged).
- **Degree-`≤ 2` Exact Solver** (`LadderStructure.lean`, `LocalComponentSolverDefs.lean`, `LocalComponentSolver.lean`, `LowDegreeSolverCore.lean`, `LowDegreeSolverAux.lean`, `LowDegreeSolver.lean`, `PolyTimeLocalSmall.lean`, `PolyTimeLocalSmallEq.lean`, `PolyTimeLocalSolver.lean`, `PolyTimeLocalSolverEq.lean`, `PolyTimeLowDeg.lean`, `PolyTimeLowDegEq.lean`): solves small components (`≤ 8` vertices) by bounded subset search and large ladders by an `8`-state dynamic program, combining local solutions with Case A / Case B gadget reductions to Minimum `N`-Edge Cover on multigraphs.

### Non-Degenerate Joint-Hypothesis Witnesses

All main theorems and nontrivial edge cases are exercised by unconditional witnesses in `MainTheorem.lean`:

- `Papers.arxiv_2311_17010.witness_reducedInstance_degree_zero_component`: `6`-vertex `2`-vertex-connected graph (`K_6 \ C_4`, complement `C_4 ⊔ 2K_1`) where `reducedInstance` produces a chain component of `componentDegree = 0`.
- `Papers.arxiv_2311_17010.witness_caseB_component`: `6`-vertex graph with two `K_{1,3}` obstructions, a `C_4` obstruction, `componentDegree ≤ 2`, and `isCaseBComp = true`.
- `Papers.arxiv_2311_17010.witness_nodeConnAug4_nontrivial`: `6`-vertex `NodeConnAug4Table` instance satisfying `nodeConnAug4Problem.Feasible` with non-trivial optimum (`2`) and verified `3/2`-approximate output.
- `Papers.arxiv_2311_17010.witness_4regular_K5`: `4`-regular `K_5` decomposed by `corollary_4regularFactorization` into two `2`-regular spanning subgraphs.
- `Papers.arxiv_2311_17010.witness_negCost_NEdgeCover`: `N`-edge cover instance with negative and positive `ℤ` edge costs solved optimally by `lemma_SEdgeCover_polyTime`.

## Formalization Notes

1. **Degree-`0` chain components in `Lemma~\ref{lem:reducedegrees}` (`main.tex:237`, `arXiv:2311.17010`)**:
   Item 1 of `Lemma~\ref{lem:reducedegrees}` (`main.tex:237`) writes that every chain component of `G''` has degree `1` or `2`, while the surrounding exposition (`main.tex:231, 254`) states degree *at most* `2`. In fact, degree-`0` chain components arise whenever a chain component has no incident cut edges (or all of its cut edges are deleted in `G''`), as witnessed unconditionally under standard Lean axioms by `Papers.arxiv_2311_17010.witness_reducedInstance_degree_zero_component` on the `6`-vertex `2`-vertex-connected graph `K_6 \ C_4` (complement `C_4 ⊔ 2K_1`, where `computePartialCover = some ∅` and the unique `C_4` component has `componentDegree = 0`). Both `lemma_reducedegrees` / `lemma_reducedegrees_polyTime` and `lemma_degree12edgecover` / `lemma_degree12edgecover_polyTime` are proved for the full `componentDegree ≤ 2` setting, strictly covering degree-`0`, degree-`1`, and degree-`2` components.

## Upstream Reuse

This formalization directly reuses upstream declarations from `Mathlib`, `Cslib`, and `CslibFrontier`, including:

- `SimpleGraph.IsVertexConnected` (from `Mathlib`) for `(n - d)`-vertex-connectivity in `NodeConnAugInstance` and `Obstructions.lean`.
- `Cslib.Algorithms.Lean.Euler.eulerianTrail` (from `Cslib`) for Eulerian trail decomposition in `Factorization.lean` and `PolyTimeFactorization.lean`.
- `Cslib.Complexity.NPOptimizationProblem` and `Cslib.Complexity.NPOptimizationProblem.IsApproximate` (from `CslibFrontier`) for the formal `3/2`-approximation theorem `theorem_3_2_approx` (`2 * obj(sol) ≤ 3 * obj(opt)`).
- `Turing.MultiTapeTM.ComputableInPolyTime`, encodings (`encList`, `encPair`, `encOption`, `encUnary`, `encNat`, `encIntBin`, `encBool`), and polynomial-time combinators (from `CslibFrontier`) for all polynomial-time complexity certificates.
