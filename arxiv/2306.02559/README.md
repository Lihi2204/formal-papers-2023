# Formalization of *Efficient Exact Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron*

## Source & Attribution

- **Title**: *Efficient Exact Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron*
- **Author(s)**: Kazuma Tateiri
- **Copyright**: Copyright © 2023 Kazuma Tateiri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.02559 (`arXiv:2306.02559`); DOI: https://doi.org/10.1142/S0218195923500048
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, geometric properties, algorithms, exactness theorems, and output-sensitive complexity bounds in Kazuma Tateiri, *Efficient Exact Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron* (`arXiv:2306.02559`), under `namespace Papers.arxiv_2306_02559`. Section 7.1 of the paper reports empirical C++ runtime/memory measurements and informal heuristic observations (`Θ(R³)` guess on a torus) rather than proved mathematical theorems and is therefore outside formalization scope.

Upstream libraries directly reused:
- **`TauCeti.Combinatorics.PolygonalComplex.{Basic,SurfaceModel,Triangulate}`** for closed, triangulated, orientable polyhedral surfaces and half-edge/corner links.
- **`CslibFrontier.DataStructure.AVLTree.{Basic,Erase}`** and **`CslibFrontier.DataStructure.OrderedSet.Basic`** for verified balanced binary search trees with logarithmic height bounds (`AVLTree.Valid.cachedHeight_le_two_mul_log`) and node-visit counters powering both the event priority queue and per-vertex circular incoming-angle BSTs in Theorem 7.1.
- **`Mathlib`** for `EuclideanSpace ℝ (Fin 3)`, Euclidean angles, complex rigid motions, `WithTop ℝ`, `Finset`, and `Asymptotics.IsBigO`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2306_02559.Polyhedron` | `SimplicialPolyhedron` on `TauCeti.SurfaceModel`, half-edge navigation, total vertex angle `τ(v)`, discrete curvature, vertex classification (Def. 2.1, Rem. 2.2, Rem. 4.4). |
| `Papers.arxiv_2306_02559.AngleReduction` | Circular arcs mod `τ`, connectability, Algorithm 7 counterexample & sharp repair (`reducedBounds`), pairwise disjointness (Rem. 6.1), union coverage, minimum-depth arrival, 5-angle worked example. |
| `Papers.arxiv_2306_02559.Geodesic` | 2D complex unfolding isometries, `StraightUnfoldedSegment`, `VertexTransit`, `Geodesic` (Def. 2.3), **Lemma 2.4**, primitive geodesics (Def. 2.7), `BoundedGeodesics` (Def. 2.9). |
| `Papers.arxiv_2306_02559.Interval` | `Interval` (Def. 4.1), ray projection & distance, event times, edge propagation (Alg. 3), `GetIntervals` (Def. 5.2), backtracking (Algs. 5 & 8). |
| `Papers.arxiv_2306_02559.GeodesicGraph` | `PrimitiveNetwork` with multi-edges (Rems. 6.3–6.4), `geodesicGraphEdges` (Def. 6.2), factoring theorem (`mem_geodesicGraphEdges_iff`), exactness of Alg. 9 (`reducedEnumQuery_exact`) and Alg. 10 (`runConstructGeodesicGraph_eq_geodesicGraphEdges`). |
| `Papers.arxiv_2306_02559.Complexity` | AVL-backed event queue & per-vertex circular angle BSTs, `GITTrace` for complete & reduced modes (Algs. 1–4, 6–7), exact non-asymptotic bounds and **Theorem 7.1** (`O(N log N)` time, `O(N)` space). |
| `Papers.arxiv_2306_02559.Witnesses` | Non-degenerate 3D non-convex saddle octahedron (`τ(v₀) = 8π/3`, `τ(v₁) < 2π`), geodesic, interval propagation, multi-edge `PrimitiveNetwork`, and `GITTrace` witnesses. |
| `Papers.arxiv_2306_02559` | Root module re-exporting all seven submodules. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2306_02559.*`) | Module | Status |
| :--- | :--- | :--- | :--- |
| Def. 2.1 (`L99–118`), Rem. 2.2 (`L120–122`) | `SimplicialPolyhedron`, `totalAngle`, `angleDefect`, `IsSpherical`, `IsEuclidean`, `IsHyperbolic`, `vertex_classification_trichotomy` | `Polyhedron` | Formalized |
| Def. 2.3 (`L126–144`, `def_geodesics`) | `StraightUnfoldedSegment`, `VertexTransit`, `Geodesic`, `connectable_iff_side_angles` | `Geodesic`, `AngleReduction` | Formalized |
| **Lemma 2.4** (`L177–182`) | `geodesic_not_pass_through_spherical` | `Geodesic` | Proved |
| Def. 2.7 (`L209–211`, primitive geodesic) | `Geodesic.IsPrimitive`, `PrimitiveChain`, `Geodesic.decomposePrimitive` | `Geodesic` | Formalized |
| Def. 2.9 (`L231–235`, `problem_def`) | `BoundedGeodesics`, `PrimitiveNetwork.boundedGeodesics` | `Geodesic`, `GeodesicGraph` | Formalized |
| Def. 4.1 (`L305–325`, `interval`), Rem. 4.4 (`L341–348`) | `Interval`, `Interval.project`, `Interval.distance`, `Interval.yieldsGeodesic`, `localApex`, `unfoldToNext`, `unfoldToPrev` | `Interval`, `Geodesic` | Formalized |
| Algs. 1–2 (`L371–413`, `algo_main`, `algo_init`) | `GITEvent`, `gitInitState`, `GITTrace.init` | `Interval`, `Complexity` | Formalized |
| Alg. 3 (`L426–442`, `algo_edge_event`) | `Interval.propagateAcrossEdge`, `projectToNext_distance_eq`, `projectToPrev_distance_eq`, `projectToNext_edgeEventTime_ge`, `GITTrace.handleEdge` | `Interval`, `Complexity` | Proved |
| Alg. 4 (`L449–469`, `algo_vertex_event_naive`) | `GITTrace.handleVertex` (`GITMode.complete`) | `Complexity` | Formalized |
| Def. 5.2 (`L482–490`, `def_get_intervals`) | `IntervalPool.getIntervals`, `mem_getIntervals_inFace_iff`, `mem_getIntervals_onEdge_iff`, `mem_getIntervals_vertex_iff` | `Interval` | Proved |
| Algs. 5–6 (`L494–522`, `algo_construct_geodesic`, `algo_geodesic_query_naive`) | `IntervalPool.ancestorChain`, `IntervalPool.constructPrimitiveChain`, `constructPrimitiveChain_depth_eq` | `Interval` | Proved |
| Sec. 6.1–6.2, Rem. 6.1, Alg. 7 (`L541–609`, `algo_vertex_event_reduced`) | `naiveReducedBounds` + `naiveReducedBounds_duplicate_overlap` (counterexample), sharp repair `reducedBounds`, `reducedRanges_pairwise_disjoint`, `reducedRanges_cover_union`, `reducedRanges_min_depth`, `section6_five_angle_example` | `AngleReduction` | Repaired & Proved (see Formalization Notes) |
| Alg. 8 (`L627–646`, `algo_primitive_geodesic`) | `IntervalPool.constructPrimitiveChain`, `constructPrimitiveChain_depth_zero_of_isSource` | `Interval` | Proved |
| Alg. 9 (`L648–685`, `algo_geodesic_query_reduced`) | `PrimitiveNetwork.reducedEnumDFS`, `reducedEnumQuery`, `exists_arcCount_bound`, `reducedEnumQuery_exact` | `GeodesicGraph` | Proved |
| Def. 6.2 (`L697–703`), Rems. 6.3–6.4 (`L705–712`), Factoring (`L734`) | `GraphNode`, `PrimitiveArc`, `PrimitiveNetwork`, `geodesicGraphEdges`, `geodesicGraphVertices`, `mem_geodesicGraphEdges_iff` | `GeodesicGraph` | Proved |
| Alg. 10 (`L750–796`, `algo_geodesic_graph`) | `PrimitiveNetwork.DijkstraInv`, `DijkstraInv.init`, `DijkstraInv.step`, `runConstructGeodesicGraph_eq_geodesicGraphEdges` | `GeodesicGraph` | Proved |
| **Theorem 7.1** (`L815–820`) | `GITTrace.timeCost_le`, `GITTrace.peakSpace_le`, `gitTimeUpperBound_isBigO`, `gitSpaceUpperBound_isBigO`, `git_family_time_isBigO`, `git_family_space_isBigO` | `Complexity` | Proved |

## Formalization Notes

### Duplicate Incoming Angles in Algorithm 7 (`main.tex:589–598`, `arXiv:2306.02559`)

In Section 6.2 (`main.tex:589–598`), Algorithm 7 computes the reduced outgoing angle range `[l, r]` for an incoming angle `α` at a hyperbolic vertex `v` (`τ > 2π`, `δ = τ - 2π > 0`) by querying the set of previously processed incoming angles `prev` in the strict open intervals `(α - δ, α)` and `(α, α + δ)` modulo `τ`. When all incoming angles arriving at `v` are pairwise distinct modulo `τ`, this yields pairwise disjoint outgoing angle cones (Remark 6.1, `main.tex:570–572`).

However, on a non-convex polyhedron two distinct primitive geodesics can arrive at the same hyperbolic vertex `v` along the same incoming direction `α ≡ α' (mod τ)`. Under the literal strict open queries `(α - δ, α)` and `(α, α + δ)` (`Papers.arxiv_2306_02559.naiveReducedBounds`), the previously processed angle `α'` is excluded from both open intervals; consequently, the second arrival re-emits a nonempty outgoing cone that overlaps the cone already emitted at `α'`, violating Remark 6.1's disjointness property:

- **General counterexample**: `Papers.arxiv_2306_02559.naiveReducedBounds_duplicate_overlap` (`AngleReduction.lean`).
- **Concrete witness**: `Papers.arxiv_2306_02559.naiveReducedBounds_duplicate_overlap_concrete` (`τ = 8π/3`, `prev = {0}`, duplicate arrival `α = 0`, where the literal open query re-emits the entire cone `[π, 5π/3]`, overlapping itself).

**Sharp repair**: Replacing the strict open queries with the half-closed queries `(α - δ, α]` and `[α, α + δ)` modulo `τ` (`Papers.arxiv_2306_02559.reducedBounds`) leaves the algorithm completely unchanged whenever `α ∉ prev (mod τ)` (`reducedBounds_eq_naiveReducedBounds_of_notMem`) while emitting an empty range whenever `α ∈ prev (mod τ)` (`reducedBounds_empty_of_mem_mod`). With this repair, every downstream property of Section 6 holds unconditionally:
- Pairwise disjointness of emitted ranges (Remark 6.1): `reducedRanges_pairwise_disjoint`.
- Exact coverage of the union of connectable cones: `reducedRanges_cover_union`.
- Minimum-depth arrival for every connectable outgoing direction (Sections 6.3–6.4): `reducedRanges_min_depth`.
