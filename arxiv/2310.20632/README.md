# Constrained Planarity in Practice -- Engineering the Synchronized Planarity Algorithm (`arXiv:2310.20632`)

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, constrained planarity problem
formulations, structural rotation-system and PQ-tree operation invariants, dataset-generation graph
properties, and statistical significance methodology from Simon D. Fink and Ignaz Rutter,
*"Constrained Planarity in Practice -- Engineering the Synchronized Planarity Algorithm"*
(`arXiv:2310.20632`).

> **Scope note:** The source manuscript (`main.tex`) is an
> algorithm-engineering and experimental-evaluation paper with no numbered theorem environments
> (and its external graphics assets under `graphics/*` are absent from the staged TeX archive).
> This package formalizes all genuine mathematical definitions, graph-embedding and reduction
> soundness claims, dataset-generation graph-theoretic properties (with verified counterexamples
> and sharp repairs for three prose inaccuracies), and statistical significance proofs appearing
> in `main.tex`. Empirical runtime measurements, hardware benchmarks, and C++/OGDF implementation
> statistics are outside the scope of mathematical formalization.

## Source & Attribution

- **Title**: *Constrained Planarity in Practice -- Engineering the Synchronized Planarity Algorithm*
- **Author(s)**: Simon D. Fink, Ignaz Rutter
- **Copyright**: Copyright (c) 2023 Simon D. Fink, Ignaz Rutter (source `acmart` template lists `\copyrightyear{2018}`)
- **Source**: https://arxiv.org/abs/2310.20632 (`arXiv:2310.20632`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

Entrypoint: `Papers/arxiv_2310_20632.lean` (`Papers.arxiv_2310_20632`). All declarations reside
in `namespace Papers.arxiv_2310_20632` and reuse canonical upstream carriers from `Mathlib`,
`TauCeti` (`SimpleGraph.blockCutGraph`, `SimpleGraph.IsCutVertex`, `SimpleGraph.IsBlock`,
`TauCeti.IsJordanCurve`, `TauCeti.JordanStrictlyEncloses`, `TauCeti.orbitCount`,
`List.formPerm_map_equiv`), and `PaperLib` (`SimpleGraph.IsPlanarDrawing`,
`SimpleGraph.IsTopologicallyPlanar`, `SimpleGraph.PlanarMap`,
`SimpleGraph.not_isTopologicallyPlanar_completeGraph_fin5`,
`SimpleGraph.exists_planarMap_completeGraph_fin4`).

| Module | Contents |
| --- | --- |
| `ConstrainedPlanarity.lean` | BC-forests & block-vertices, Level Planarity, Clustered Planarity (Jordan-curve nesting & witnesses), SEFE / Connected SEFE (`Fin 5` non-planar union witness) |
| `SynchronizedPlanarity.lean` | Genus-zero rotation systems (`PlanarRotationSystem`), pipes (`Pipe`), Synchronized Planarity (`SyncPlanInstance`, `IsSynchronizedPlanar`), `SimplifyMatching` equivalences |
| `PlanarJoin.lean` | Face-simplicity implies block-vertex (`FaceSimpleAt.not_isCutVertex`), combinatorial `joinGraph` & `joinPlanarMap` (Euler characteristic preservation), `K₄ # K₄` witness |
| `PQTreeAndReduction.lean` | Inductive `PQTree` & Booth–Lueker frontier semantics (P-node universality, Q-node binary rigidity, reversal invariance, pipe intersection, `Fin 4` separation), three-phase `ReductionTrace`, termination & embedding undo |
| `DatasetGeneration.lean` | Euler edge bound `\|E\| + 6 ≤ 3\|V\|`, OGDF DFS-subtree separation witness (`ogdfFailureGraph`), octahedron counterexample to the prose "at most two neighbors" claim & cut-vertex / unique-neighbor repairs |
| `StatisticalSignificance.lean` | Binomial sign test Type-I error bound (`ProbabilityTheory.binomial`), advantage discounting monotonicity, and counterexamples to the prose lower-tail and `min(1, c · Δ')` inaccuracies |

## Source-to-Lean Correspondence

| Source location (`main.tex`) | Mathematical concept / claim | Lean declaration (`Papers.arxiv_2310_20632.*`) | Status |
| --- | --- | --- | --- |
| §1.1 (`L208–210`) | BC-forest acyclicity, connectedness, block-vertices | `IsBlockVertex`, `isBlockVertex_iff_existsUnique_isBlock_mem`, `bcForest_isAcyclic`, `bcForest_isTree_iff` | `FAITHFUL` |
| §1 (`L145–152`) | Level Planarity (`y`-monotone edges, level stratification) | `IsLevelPlanarDrawing`, `IsLevelPlanar`, `IsLevelPlanar.adj_level_ne`, `isLevelPlanar_pathGraph_three`, `not_isLevelPlanar_completeGraph_fin_three_two_levels` | `FAITHFUL` |
| §1, §2 (`L153–157`, `L242`) | Clustered Planarity (laminar cluster tree, Jordan enclosures) | `ClusterTree`, `IsClusteredPlanarDrawing`, `IsClusteredPlanar`, `IsClusteredPlanarDrawing.jordanStrictlyEncloses_of_isDescendant`, `isClusteredPlanar_pathGraph_three_two_clusters`, `not_isClusteredPlanar_completeGraph_fin_five` | `FAITHFUL` |
| §1, §2 (`L158–164`, `L236–240`) | SEFE & Connected SEFE (non-planar union separation) | `IsSEFEDrawing`, `IsSEFE`, `IsConnectedSEFE`, `isSEFE_of_sup_isTopologicallyPlanar`, `exists_connectedSEFE_sup_not_isTopologicallyPlanar` | `FAITHFUL` |
| §1.1, §2 (`L204–205`, `L253–262`) | Rotation systems, pipes, Synchronized Planarity | `PlanarRotationSystem`, `Pipe`, `PlanarRotationSystem.RespectsPipe`, `SyncPlanInstance`, `IsSynchronizedPlanar`, `PlanarRotationSystem.respectsPipe_symm`, `PlanarRotationSystem.respectsPipe_mirror` | `FAITHFUL` |
| §2 (`L299–304`, `L313`, `L318`) | `SimplifyMatching` pipe-removal & short-circuit equivalences | `isSynchronizedPlanar_empty_pipes_iff`, `isSynchronizedPlanar_removePipe_of_deg_le_two`, `isSynchronizedPlanar_removePipe_of_free`, `PlanarRotationSystem.respectsPipe_shortCircuit`, `isSynchronizedPlanar_removePipe_of_selfParallel` | `FAITHFUL` |
| §2, §5.2 (`L210`, `L290–294`, `L700–703`) | Face-simplicity implies block-vertex; Planar Join (`K₄ # K₄`) | `FaceSimpleAt`, `FaceSimpleAt.connected_compl`, `FaceSimpleAt.not_isCutVertex`, `joinGraph`, `joinDartEquiv`, `joinPlanarMap`, `exists_joinPlanarMap_k4_k4` | `FAITHFUL` |
| §1.1, §2, §5.2 (`L206–207`, `L296–300`, `L704–707`) | PQ-trees / embedding trees, P-universality, Q-rigidity, intersection | `PQTree`, `PQTree.MemFrontier`, `PQTree.RepresentsCyclicOrder`, `PQTree.memFrontier_reverse`, `PQTree.representsCyclicOrder_inv`, `PQTree.trivial_represents_all`, `PQTree.rigid_representsCyclicOrder_iff`, `PQTree.pipe_compatible_iff_inter`, `pqTree_fin4_separation` | `FAITHFUL` |
| §2 (`L311–320`) | Three-phase reduction, potential-bounded termination, undo | `SyncPlanStep`, `ReductionTrace`, `ReductionTrace.iff_reduced_planar`, `ReductionTrace.undo_embedding`, `exists_bounded_reduction`, `exists_nondegenerate_reductionTrace` | `FAITHFUL` |
| §4.1, §5 (`L443`, `L462`, `L639`) | Euler maximal planar edge bound `\|E\| + 6 ≤ 3\|V\|` | `PlanarMap.card_edgeFinset_add_six_le` | `FAITHFUL` |
| §4.1 (`L429`, `L449–451`) | OGDF DFS-subtree separation failure (`ogdfFailureGraph`) | `ogdfFailureGraph`, `isTopologicallyPlanar_ogdfFailureGraph`, `ogdfFailureGraph_connected_cluster_disconnected_compl` | `FAITHFUL` |
| §4.1 (`L455–456`) | Triangulation generator "at most two neighbors" condition | `octahedron_two_neighbors_disconnects_compl` (counterexample), `insert_connected_compl_iff_not_isCutVertex`, `isTree_induce_insert_of_unique_neighbor` (repairs) | `SOURCE_NOTE_REPAIRED` |
| §6.2 (`L855–866`) | Binomial sign test Type-I error & upper tail | `literalLowerTail_counterexample_L863` (counterexample), `binomialUpperTail`, `binomialSignTest_typeI_error_le` (repair) | `SOURCE_NOTE_REPAIRED` |
| §6.2 (`L867–871`) | Advantage discounting (`max(1, c · Δ')`) & test power | `literalDiscount_counterexample_L870` (counterexample), `discountedAdvantage`, `discountedAdvantage_increases_power` (repair) | `SOURCE_NOTE_REPAIRED` |

## Formalization Notes

Three minor prose inaccuracies were identified in `main.tex`
(`arXiv:2310.20632`). Each is witnessed by a compiling counterexample theorem under standard Lean
axioms and accompanied by its sharp mathematical repair:

1. **Triangulation-generator neighbor condition (§4.1, `main.tex:455-456`, `arXiv:2310.20632`):**
   The prose states that, when growing a cluster tree inside a triangulated planar graph, adding a
   vertex that has *"at most two neighbors that are already selected for the tree"* leaves the
   remaining non-tree vertices connected. In fact, adding a vertex with two already-selected
   neighbors can close a separating cycle (disconnecting the complement) even in a maximal planar
   triangulation: `Papers.arxiv_2310_20632.octahedron_two_neighbors_disconnects_compl` verifies on
   the maximal planar octahedron `octahedronGraph` (`K_{2,2,2}`, `6` vertices, `12` edges, `8`
   triangular faces, planar map witnessed by `exists_planarMap_octahedronGraph`) that for the
   induced tree `T = {0, 1, 2}` with connected complement `{3, 4, 5}`, vertex `3 ∉ T` has exactly
   two neighbors in `T` (`0` and `2`), yet adding `3` yields `T' = {0, 1, 2, 3}` whose complement
   `{4, 5}` is disconnected. The exact necessary and sufficient condition preserving connectivity
   of the complement is that `v` is not a cut-vertex of `G[Tᶜ]`
   (`Papers.arxiv_2310_20632.insert_connected_compl_iff_not_isCutVertex`), and requiring a
   *unique* neighbor in `T` preserves acyclicity and tree structure of `G[insert v T]`
   (`Papers.arxiv_2310_20632.isTree_induce_insert_of_unique_neighbor`).

2. **Binomial sign-test tail direction (§6.2, `main.tex:863`, `arXiv:2310.20632`):**
   Testing `H₀ : π < p` against `H₁ : π ≥ p` (`p = 0.5`), the prose writes that the p-value is the
   probability of observing *"at most `k` successes"* (`P[X ≤ k]`) rather than *at least `k`
   successes* (`P[X ≥ k]`). Using the lower tail `P[X ≤ k]` rejects `H₀` at `k = 0` wins out of
   `10` (`P[X ≤ 0] = 2⁻¹⁰ < 0.05`) and fails to reject at `k = 10` wins out of `10`
   (`P[X ≤ 10] = 1 > 0.05`), as verified by
   `Papers.arxiv_2310_20632.literalLowerTail_counterexample_L863`. The intended upper-tail test
   (`Papers.arxiv_2310_20632.binomialUpperTail`) is monotone in `π`, anti-monotone in `k`, and
   controls Type-I error at level `α` uniformly over the composite null `π ≤ p`
   (`Papers.arxiv_2310_20632.binomialSignTest_typeI_error_le`).

3. **Advantage-discounting clamp direction (§6.2, `main.tex:870`, `arXiv:2310.20632`):**
   To discount a measured advantage threshold `Δ' ≥ 1` by a factor `c = 0.75` while keeping
   `Δ ≥ 1`, the prose writes `Δ = min(1, c · Δ')` instead of `Δ = max(1, c · Δ')`. Literally
   evaluating `min(1, 0.75 · Δ')` yields `0.75 < 1` at `Δ' = 1` (violating `Δ ≥ 1`) and clamps
   `Δ' = 4` down to `1` instead of `3`, as verified by
   `Papers.arxiv_2310_20632.literalDiscount_counterexample_L870`. With the intended formula
   `discountedAdvantage c Δ' = max 1 (c * Δ')`, we have `1 ≤ discountedAdvantage c Δ' ≤ Δ'` for
   `0 ≤ c ≤ 1` and `1 ≤ Δ'`, which monotonically increases the number of qualifying wins and
   reduces the sign-test p-value
   (`Papers.arxiv_2310_20632.discountedAdvantage_increases_power`).
