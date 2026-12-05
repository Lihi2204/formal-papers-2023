# Convex Covering Using Collections of Convex Polygons and Set Cover (`arXiv:2303.07696`)

Lean 4 formalization of the definitions, enumeration algorithms, witness constructions, set-cover formulations, and mathematical results from *Convex Covering Using Collections of Convex Polygons and Set Cover* (`arXiv:2303.07696`, staged source `main.tex`, titled *Shadoks Approach to Convex Covering* in the SoCG 2023 CG Challenge proceedings) by Guilherme D. da Fonseca.

All declarations live in `namespace Papers.arxiv_2303_07696`, are exported via [Papers/arxiv_2303_07696.lean](Papers/arxiv_2303_07696/), and are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Convex Covering Using Collections of Convex Polygons and Set Cover*
- **Author(s)**: Guilherme D. da Fonseca
- **Copyright**: \Copyright{Guilherme D. da Fonseca}
- **Source**: https://arxiv.org/abs/2303.07696 (`arXiv:2303.07696`); DOI: https://doi.org/10.4230/LIPIcs.SoCG.2023.67
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules and Formalized Results

| Module | Source section (`main.tex`) | Key formalized definitions and theorems |
| :--- | :--- | :--- |
| `Defs.lean` | §§1–3 (lines 77–236) | `IsConvexPolygon`, `SimplePolygon` (built on `Mathlib`'s `Polygon` and `TauCeti.filledHull`), `PolygonWithHoles` (`|E| = |V|` via `card_edgeIndex_eq_card_vertexFinset`), `IsConvexCover`, `IsSMaximalConvexPolygon`, `isSMaximalConvexPolygon_iff_maximal`, `maximalConvexSubsetEquivSMaximal`, `visibilityGraph`, `IsExactWitnessSet`. |
| `BronKerbosch.lean` | §2, Listings 1–2 (lines 119–178) | `bronKerbosch` (`mem_bronKerbosch_iff`, `nodup_bronKerbosch`) and `modifiedBronKerbosch` (`mem_modifiedBronKerbosch_iff`, `nodup_modifiedBronKerbosch`, plus `modifiedBronKerbosch_eq_unpruned` proving the `X ∩ conv(R) ≠ ∅` pruning check preserves the exact output list). |
| `VisibilityBijection.lean` | §2, §5 (lines 146, 330) | `convexHull_triple_subset_filledHull_edges`, `convexHull_subset_of_pairwise_segment_subset`, `visibilityMaximalCliquesEquivSMaximal` and `SimplePolygon.visibilityMaximalCliquesEquivSMaximal` (bijection for hole-free polygons), `bronKerbosch_visibility_eq_modifiedBronKerbosch`, and `no_bijection_with_hole` refuting the bijection on the 1-hole square frame `[0, 10]² \ (4, 6)²`. |
| `CandidateSetsAndBloating.lean` | §2 (lines 199–208) | `maxSegmentEndpoints` (endpoints lie on `frontier P`), `candidateSetS1` (`|S₁| ≤ 2|V|` via `card_candidateSetS1_le`), `candidateSetS2` (`|S₂| ≤ |V|.choose 2` via `card_candidateSetS2_le` and `candidateSetS1_subset_candidateSetS2`), `polyCandidateSetS1`/`polyCandidateSetS2` (`O(|C|)` and `O(|C|²)` bounds), `bloat` (`isSMaximalConvexPolygon_bloat`), and `replicatedBloat` (`isConvexCover_replicatedBloat`). |
| `Witnesses.lean` | §3, §5 (lines 217–245, 328) | `AffineLine2D`, `signCell`, `card_nonempty_signCells_le` (`≤ 1 + m(m + 1) / 2`), `isExactWitnessSet_of_component_witnesses`, `exists_exactWitnessSet_of_lineArrangement`, `vertexWitnesses_cover_nhds`, `sum_quickVertexWitnesses_le` (`≤ 2|E(𝒞)| + |V|`), `CoversRayAt`, `quickVertexWitnesses_cover_nhds`, `mem_edge_endpoints_of_not_collinear`, `card_quadGridCollection_le` (`≤ 4n + 1`), and `quadGrid_witness_card_ge` (`n² ≤ |W|`). |
| `SetCoverAndSolver.lean` | §§1, 3, 4 (lines 84, 247–272, 320) | `isConvexCover_repair`, `isConvexCover_mergePair`, `ConstraintGenRun.terminates` (`≤ 2 ^ |𝒞|`), `ConstraintGenRun.optimal_of_step_optimal`, `setCoverIPEquivSubcover`, `ipObjective_eq_card_setCoverIPEquivSubcover`, `greedyPolygonCover` (via `CslibFrontier`'s `Cslib.Algorithms.Lean.SetCover.greedy` with `greedyPolygonCover_covers` and `greedyPolygonCover_length_le_harmonic`), `pruneRedundant_minimal`, `saAcceptProb_strictAnti_iter`, `saAcceptProb_strictAnti_newSize`, `optCoverCard_mergedCollection_le`, and `relativeSolutionSize_properties`. |
| `Examples.lean` | Non-vacuity witnesses | `lShape_joint_witness` (non-convex L-shaped simple polygon, 2-polygon optimal cover, 2-point exact witness set, 6-line arrangement, feasible IP vector, 2-iteration `ConstraintGenRun`) and `holeFramePolygon_joint_witness` (8-vertex, 1-hole non-convex polygon). |

## Upstream Reuse

- **Mathlib**: `EuclideanSpace ℝ (Fin 2)`, `Polygon` (`Mathlib.Geometry.Polygon.Basic`), `convexHull`, `segment`, Carathéodory's theorem (`Mathlib.Analysis.Convex.Caratheodory`), and `SimpleGraph.IsClique` (`Mathlib.Combinatorics.SimpleGraph.Clique`).
- **TauCeti**: `TauCeti.filledHull` and `TauCeti.subset_filledHull_of_frontier_subset` (`TauCeti.Topology.FilledHull`).
- **CslibFrontier**: `Cslib.Algorithms.Lean.SetCover.greedy`, `greedy_covers`, `greedy_subset`, `nodup_greedy`, and `sum_greedy_le_harmonic_card_mul` (`CslibFrontier.Algorithms.Lean.SetCover.Greedy`).

## Scope

The staged source (`main.tex`, `arXiv:2303.07696`) is a SoCG 2023 CG Challenge paper presenting algorithms, geometric definitions, and mathematical claims in prose alongside empirical CGAL/CPLEX benchmark timings and plots on the 206 CG:SHOP instances (Section 4, Figures 1, 4–5, and 7–13) and open problems (Section 5). Every mathematical definition, algorithmic correctness, termination, and optimality result, witness guarantee, and cardinality bound in Sections 1–5 is formalized unconditionally under standard Lean axioms; the empirical benchmark timings and plots are outside the scope of formal proof.
