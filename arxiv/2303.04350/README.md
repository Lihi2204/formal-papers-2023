# Improved Bounds for Covering Paths and Trees in the Plane (`arXiv:2303.04350`)

Lean 4 (`v4.36.0`) formalization of Ahmad Biniaz, *"Improved Bounds for Covering Paths and Trees in the Plane"* (`arXiv:2303.04350`). All mathematical existence and combinatorial-geometry bounds in the paper—covering paths, covering cycles, covering trees, enclosing simple polygons of trees, and perfect rainbow polygons—are formalized and proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Improved Bounds for Covering Paths and Trees in the Plane*
- **Author(s)**: Ahmad Biniaz
- **Copyright**: Copyright © 2023 Ahmad Biniaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.04350 (`arXiv:2303.04350`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

Every declaration lives in `namespace Papers.arxiv_2303_04350` and is re-exported by [Papers/arxiv_2303_04350.lean](Papers/arxiv_2303_04350/).

| Source result (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Erdős–Szekeres Cups–Caps Theorem (`main.tex:166-172`) | `erdos_szekeres_cup_cap`, `exists_five_cup_or_cap_of_card_ge` | [ConvexPath.lean](Papers/arxiv_2303_04350/ConvexPath.lean) |
| **Lemma 1** (`\label{convex-lemma}`, `main.tex:182-190`) | `convex_lemma`, `convex_lemma_general`, `convex_lemma_empty_boundary_counterexample` | [ConvexPath.lean](Papers/arxiv_2303_04350/ConvexPath.lean) |
| **Lemma 2** (`\label{27-lemma}`, `main.tex:196-199`) | `covering_path_23_lemma`, `covering_path_23_core` | [CoveringPaths.lean](Papers/arxiv_2303_04350/CoveringPaths.lean) |
| **Corollary 1** (`\label{26-cor}`, `main.tex:289-292`) | `covering_path_22_cor` | [CoveringPaths.lean](Papers/arxiv_2303_04350/CoveringPaths.lean) |
| **Theorem 1** (`\label{path-thr}`, `main.tex:301-305`) | `covering_path_bound`, `coveringPathNumber_le` | [CoveringPaths.lean](Papers/arxiv_2303_04350/CoveringPaths.lean) |
| **Corollary 2** (`\label{cycle-cor}`, `main.tex:330-334`) | `covering_cycle_bound`, `covering_cycle_one_counterexample` | [CoveringPaths.lean](Papers/arxiv_2303_04350/CoveringPaths.lean) |
| **Theorem 2** (`\label{tree-thr}`, `main.tex:345-349`) | `covering_tree_bound`, `coveringTreeNumber_le` | [CoveringTrees.lean](Papers/arxiv_2303_04350/CoveringTrees.lean) |
| **Lemma 3** (`\label{tree-polygon-lemma}`, `main.tex:446-449`) | `tree_polygon_lemma`, `tree_enclosing_polygon_thickening` | [TreePolygon.lean](Papers/arxiv_2303_04350/TreePolygon.lean) |
| **Theorem 3** (`\label{polygon-thr}`, `main.tex:465-468`) | `perfect_rainbow_polygon_bound`, `rainbowIndex_le` | [RainbowPolygons.lean](Papers/arxiv_2303_04350/RainbowPolygons.lean) |
| **Theorem 4** (`\label{tree-polygon-thr}`, `main.tex:476-479`) | `better_covering_tree` | [RainbowPolygons.lean](Papers/arxiv_2303_04350/RainbowPolygons.lean) |

Non-degenerate concrete planar witnesses (`nondegenerate_rainbow_input_witness`, `nondegenerate_rainbow_polygon_witness`) are provided in [RainbowPolygons.lean](Papers/arxiv_2303_04350/RainbowPolygons.lean).

## Module Overview

- **Core Geometry & Definitions**: [Defs.lean](Papers/arxiv_2303_04350/Defs.lean) (`EuclideanSpace ℝ (Fin 2)` orientation, slopes, rotations, reflections, `InGeneralPosition`, `DistinctX`, `PolygonalPath`, `coveringPathNumber`, `IsCoveringCycle`) and [TreeDefs.lean](Papers/arxiv_2303_04350/TreeDefs.lean) (`GeometricTree`, `coveringTreeNumber`, `TreeSegment`, `IsSegmentPartition`, `IsMinimalSegmentPartition`, `forkMultiplicity`, `totalForkMultiplicity`, `polygonInterior`, `polygonClosure`, `polygonArea`, `IsPerfectRainbowPolygon`, `rainbowIndex`, built on `TauCeti.Polygon` and `TauCeti.filledHull`).
- **Section 2 — Covering Paths & Cycles**: [ConvexPath.lean](Papers/arxiv_2303_04350/ConvexPath.lean), [HullHelpers.lean](Papers/arxiv_2303_04350/HullHelpers.lean), [FivePointCases.lean](Papers/arxiv_2303_04350/FivePointCases.lean), [CoveringPathsGPHelpers.lean](Papers/arxiv_2303_04350/CoveringPathsGPHelpers.lean), [CoveringPathsGPCutA.lean](Papers/arxiv_2303_04350/CoveringPathsGPCutA.lean), [CoveringPathsGPCut.lean](Papers/arxiv_2303_04350/CoveringPathsGPCut.lean), [CoveringPathsGP.lean](Papers/arxiv_2303_04350/CoveringPathsGP.lean), [CoveringPathsColHelpers.lean](Papers/arxiv_2303_04350/CoveringPathsColHelpers.lean), [CoveringPathsCollinear.lean](Papers/arxiv_2303_04350/CoveringPathsCollinear.lean), and [CoveringPaths.lean](Papers/arxiv_2303_04350/CoveringPaths.lean).
- **Section 3 — Covering Trees**: [CoveringTreesHelpers.lean](Papers/arxiv_2303_04350/CoveringTreesHelpers.lean) and [CoveringTrees.lean](Papers/arxiv_2303_04350/CoveringTrees.lean).
- **Section 4 — Tree Enclosing Polygons (Lemma 3)**: [TreeEulerTour.lean](Papers/arxiv_2303_04350/TreeEulerTour.lean), [TreeCornerCount.lean](Papers/arxiv_2303_04350/TreeCornerCount.lean), [TreeThickening.lean](Papers/arxiv_2303_04350/TreeThickening.lean), [TreePolygonHelpers.lean](Papers/arxiv_2303_04350/TreePolygonHelpers.lean), [TreePolygonCore.lean](Papers/arxiv_2303_04350/TreePolygonCore.lean), [TreePolygonSimple.lean](Papers/arxiv_2303_04350/TreePolygonSimple.lean), and [TreePolygon.lean](Papers/arxiv_2303_04350/TreePolygon.lean).
- **Section 4 — Rainbow Covering Trees & Shaved Polygons (Theorems 3 & 4)**: [RainbowSegOps.lean](Papers/arxiv_2303_04350/RainbowSegOps.lean), [RainbowMoveLeaf.lean](Papers/arxiv_2303_04350/RainbowMoveLeaf.lean), [RainbowScanCore.lean](Papers/arxiv_2303_04350/RainbowScanCore.lean), [RainbowScanCasesBA1.lean](Papers/arxiv_2303_04350/RainbowScanCasesBA1.lean), [RainbowScanCasesA2.lean](Papers/arxiv_2303_04350/RainbowScanCasesA2.lean), [RainbowScanCasesA2Tri.lean](Papers/arxiv_2303_04350/RainbowScanCasesA2Tri.lean), [RainbowTreeStep.lean](Papers/arxiv_2303_04350/RainbowTreeStep.lean), [TreePolygonShavedCore.lean](Papers/arxiv_2303_04350/TreePolygonShavedCore.lean), [TreePolygonShavedCoords.lean](Papers/arxiv_2303_04350/TreePolygonShavedCoords.lean), [TreePolygonShavedLocal.lean](Papers/arxiv_2303_04350/TreePolygonShavedLocal.lean), [TreePolygonShavedSlab.lean](Papers/arxiv_2303_04350/TreePolygonShavedSlab.lean), [TreePolygonShavedSimple.lean](Papers/arxiv_2303_04350/TreePolygonShavedSimple.lean), [TreePolygonShavedHelpers.lean](Papers/arxiv_2303_04350/TreePolygonShavedHelpers.lean), [TreePolygonShavedBackbone.lean](Papers/arxiv_2303_04350/TreePolygonShavedBackbone.lean), [TreePolygonShavedEdges.lean](Papers/arxiv_2303_04350/TreePolygonShavedEdges.lean), [TreePolygonShaved.lean](Papers/arxiv_2303_04350/TreePolygonShaved.lean), and [RainbowPolygons.lean](Papers/arxiv_2303_04350/RainbowPolygons.lean).

## Formalization Notes

1. **Lemma 1 (`\label{convex-lemma}`, `main.tex:182-190`, `arXiv:2303.04350`) — empty interior set on a flat boundary face**:
   When $P = \emptyset$ and the two distinct boundary points $p, q \in \partial C$ lie on the same flat face of a convex region $C$ (for instance $C = [0,1]^2$, $p = (0,0)$, $q = (1,0)$), the unique 1-edge spanning path $pq$ has its relative interior contained in $\partial C$ rather than $\mathrm{int}(C)$. This boundary case is witnessed by `Papers.arxiv_2303_04350.convex_lemma_empty_boundary_counterexample` in [ConvexPath.lean](Papers/arxiv_2303_04350/ConvexPath.lean). The sharp side condition `P.Nonempty ∨ openSegment ℝ p q ⊆ interior C` restores the conclusion (`convex_lemma` and `convex_lemma_general`) and holds whenever $P$ is nonempty or $C$ is strictly convex.

2. **Corollary 2 (`\label{cycle-cor}`, `main.tex:330-334`, `arXiv:2303.04350`) — single-point case $n = 1$**:
   For a single-point set $P = \{p\}$, the bound formula evaluates to $\lceil 21 \cdot 1 / 22 \rceil + 1 = 2$, whereas every simple planar polygon covering $p$ has at least $3$ edges. This is witnessed by `Papers.arxiv_2303_04350.covering_cycle_one_counterexample` in [CoveringPaths.lean](Papers/arxiv_2303_04350/CoveringPaths.lean). The sharp repaired statement `covering_cycle_bound` holds for every planar point set with `2 ≤ P.card`.

3. **Theorem 4 (`\label{tree-polygon-thr}`, `main.tex:454, 460, 476-479, 521-531`, `arXiv:2303.04350`) — total fork multiplicity and avoiding non-selected points in Theorem 3**:
   In the iterative scan proof of Theorem 4 (`main.tex:521-531`), a leftward ray shot from a Steiner intersection point $x$ to connect to the existing tree $T$ can, for special general-position point sets with concurrent auxiliary lines, meet an existing multiplicity-$1$ fork vertex $f$ of $T$ from the opposite side of its host segment, turning $f$ into a fork of multiplicity $2$ rather than adding a fresh fork of multiplicity $1$. In all cases, however, the total fork multiplicity $t$ increases by at most $1$ per iteration, so `totalForkMultiplicity T M ≤ ⌈k/5⌉₊` holds unconditionally (`better_covering_tree`), matching the summary bounds $s \le \lceil 3k/5 \rceil + 2$ and $t \le \lceil k/5 \rceil$ used in `main.tex:454, 460` and Lemma 3. Similarly, in the `Case A2` step (`main.tex:521-522`), the leaf-ended leg segment `x—a` between the Steiner intersection point $x$ and a selected point $a \in K$ can pass through a non-selected point $q \in P \setminus K$ even when $P$ is in general position; the formalization handles this unconditionally in [TreePolygonShaved.lean](Papers/arxiv_2303_04350/TreePolygonShaved.lean) (`tree_enclosing_polygon_avoiding`) by shaving the polygon boundary along those pairwise-disjoint leaf-ended legs so that `K ⊆ polygonInterior poly` while every $q \in P \setminus K$ lies outside `polygonClosure poly`.

4. **Asymptotic running-time scope (`main.tex:304, 333, 348, 467, 478`)**:
   The Lean 4 formalization establishes the purely mathematical existence and combinatorial-size bounds of Theorems 1–4, Lemmas 1–3, and Corollaries 1–2; real-RAM algorithmic running-time bounds ($O(n \log n)$ and $O(k \log k)$) are outside the scope of this formalization.
