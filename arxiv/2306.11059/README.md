# Geodesic Complexity of a Tetrahedron (`arXiv:2306.11059`)

Complete Lean 4 formalization of Donald M. Davis, *"Geodesic complexity of a tetrahedron"*
(`arXiv:2306.11059v1`), proving under standard Lean axioms with zero megatheorems that the
normalized Recio-Mitter geodesic complexity of the surface $T$ of a regular tetrahedron satisfies
$\mathrm{GC}(T) \in \{3, 4\}$, while Farber's topological complexity satisfies
$\mathrm{TC}(T) = \mathrm{TC}(S^2) = 2$.

## Mathematical Overview

For a metric space $X$, Recio-Mitter's normalized geodesic complexity $\mathrm{GC}(X)$
(`Topology.geodesicComplexity`) is the smallest $k \in \mathbb{N}$ admitting a partition
$$X \times X = E_0 \sqcup E_1 \sqcup \cdots \sqcup E_k$$
into locally compact subsets (`Topology.GeodesicMotionPlanningPartition`), each equipped with a
continuous geodesic motion-planning rule $\phi_i : E_i \to C(I, X)$ assigning to every $(x_0, x_1)$
a minimal geodesic from $x_0$ to $x_1$ (`Topology.IsGeodesicMotionPlanningRule`).

This package formalizes both canonical metric models of the regular tetrahedron surface and proves
their exact $\sqrt{2}$-similarity:

1. **Intrinsic polyhedral boundary in $\mathbb{R}^3$ (`Papers.arxiv_2306_11059.RegularTetrahedronSurface`)**:
   the union of the four triangular faces of `EuclideanGeometry.regularTetrahedron` in
   `EuclideanSpace ℝ (Fin 3)` equipped with the intrinsic path-length metric via
   `GromovHausdorff.WithInducedLength`.
2. **Flat Euclidean wallpaper orbifold (`Papers.arxiv_2306_11059.TetraOrbifold`)**:
   the quotient of `EuclideanSpace ℝ (Fin 2)` by the index-2 orientation-preserving wallpaper
   group $\Gamma = \mathbb{Z}(2,0) \oplus \mathbb{Z}(1,\sqrt{3}) \rtimes \{\pm I\}$
   (`Papers.arxiv_2306_11059.TetraGroup`) with the orbital quotient metric `MulAction.orbitDist`.
   Via the piecewise-affine folding map `Papers.arxiv_2306_11059.tetraOrbifoldEquivSurface`,
   distances scale by $\sqrt{2}$ (`Papers.arxiv_2306_11059.dist_tetraOrbifoldEquivSurface_eq`),
   preserving minimal geodesics and geodesic complexity
   (`Papers.arxiv_2306_11059.geodesicComplexity_regularTetrahedronSurface_eq`).

## Paper-to-Lean Correspondence

| Source Reference (`main.tex`) | Mathematical Statement | Lean Declarations |
| :--- | :--- | :--- |
| Section 1 (`main.tex:308–310`) | Locally compact partitions, geodesic motion-planning rules, $\mathrm{GC}(X)$, ENR comparison $\mathrm{TC}(X) \le \mathrm{GC}(X)$, and similarity invariance | `Topology.LocallyCompactPartition`, `Topology.GeodesicMotionPlanningPartition`, `Topology.geodesicComplexity`, `Topology.topologicalComplexity_le_geodesicComplexity`, `Topology.geodesicComplexity_eq_of_dist_eq_mul` (`PaperLib/Topology/Homotopy/GeodesicComplexity.lean`) |
| **Theorem 1.1** (`main.tex:315`) | $\mathrm{GC}(T) = 3 \text{ or } 4$ | `Papers.arxiv_2306_11059.geodesicComplexity_regularTetrahedronSurface_eq_three_or_four`, `Papers.arxiv_2306_11059.geodesicComplexity_tetraOrbifold_eq_three_or_four` (`Papers/arxiv_2306_11059/Polyhedron.lean`) |
| Section 1 (`main.tex:316`) | $\mathrm{TC}(T) = \mathrm{TC}(S^2) = 2$ and strict gap $\mathrm{TC}(T) < \mathrm{GC}(T)$ | `Papers.arxiv_2306_11059.topologicalComplexity_sphere_two`, `Papers.arxiv_2306_11059.topologicalComplexity_regularTetrahedronSurface`, `Papers.arxiv_2306_11059.topologicalComplexity_tetraOrbifold`, `Papers.arxiv_2306_11059.topologicalComplexity_lt_geodesicComplexity_regularTetrahedronSurface` (`Papers/arxiv_2306_11059/Polyhedron.lean`) |
| **Theorem 2.3** & eq. `(2.4)` (`main.tex:408–413`) | Expanded cut locus and Voronoi hexagon $G_P$ for $P = (x, \alpha\sqrt{3})$ in the interior of $\triangle aCM$, with explicit coordinates $U_\pm, U_0, L_\pm, L_0$ and cut locus $Y_1 \cup Y_2$ | `Papers.arxiv_2306_11059.uPlus`, `Papers.arxiv_2306_11059.uMinus`, `Papers.arxiv_2306_11059.uZero`, `Papers.arxiv_2306_11059.lPlus`, `Papers.arxiv_2306_11059.lMinus`, `Papers.arxiv_2306_11059.lZero`, `Papers.arxiv_2306_11059.dist_pointP_eq_of_inClosedHexagon`, `Papers.arxiv_2306_11059.unique_geodesicPath_of_inOpenHexagon`, `Papers.arxiv_2306_11059.three_geodesicPaths_at_uZero`, `Papers.arxiv_2306_11059.two_geodesicPaths_on_open_dPlus_uPlus`, `Papers.arxiv_2306_11059.two_geodesicPaths_on_open_a_uZero`, `Papers.arxiv_2306_11059.two_geodesicPaths_on_open_uPlus_lPlus` (`Papers/arxiv_2306_11059/ExpandedCutLocus.lean`) |
| Section 2 (`main.tex:425–552`) | Tetrahedral $A_4$ and reflection symmetries, fundamental domain reduction to closed $\triangle aCM$, and boundary degeneration of $G_P$ along edges and medians | `Papers.arxiv_2306_11059.TetraA4`, `Papers.arxiv_2306_11059.applyA4`, `Papers.arxiv_2306_11059.orbReflY`, `Papers.arxiv_2306_11059.exists_a4_refl_inClosedACM` (`Papers/arxiv_2306_11059/Symmetry.lean`), `Papers.arxiv_2306_11059.dist_pointP_eq_of_inClosedHexagon_acm` (`Papers/arxiv_2306_11059/UpperBoundDefs.lean`) |
| **Theorem 3.1** (`main.tex:555–556`) | Decomposition $T \times T = E'_1 \sqcup E'_2 \sqcup E'_3 \sqcup E'_4 \sqcup E'_5$ into five locally compact pieces with continuous geodesic motion-planning rules ($\mathrm{GC}(T) \le 4$) | `Papers.arxiv_2306_11059.upperBoundPartition`, `Papers.arxiv_2306_11059.nonempty_geodesicMotionPlanningPartition_five`, `Papers.arxiv_2306_11059.geodesicComplexity_tetraOrbifold_le_four` (`Papers/arxiv_2306_11059/UpperBound.lean`), `Papers.arxiv_2306_11059.nonempty_geodesicMotionPlanningPartition_regularTetrahedronSurface_five`, `Papers.arxiv_2306_11059.geodesicComplexity_regularTetrahedronSurface_le_four` (`Papers/arxiv_2306_11059/Polyhedron.lean`) |
| **Theorem 4.1** (`main.tex:698`) | Impossibility of partitioning $T \times T = E_1 \sqcup E_2 \sqcup E_3$ with a geodesic motion-planning rule on each piece ($\mathrm{GC}(T) \ge 3$) | `Papers.arxiv_2306_11059.not_nonempty_geodesicMotionPlanningPartition_three`, `Papers.arxiv_2306_11059.three_le_geodesicComplexity_tetraOrbifold` (`Papers/arxiv_2306_11059/LowerBound.lean`), `Papers.arxiv_2306_11059.not_nonempty_geodesicMotionPlanningPartition_regularTetrahedronSurface_three`, `Papers.arxiv_2306_11059.three_le_geodesicComplexity_regularTetrahedronSurface` (`Papers/arxiv_2306_11059/Polyhedron.lean`) |

## Proof Notes on Section 3

All theorem statements in `main.tex` hold verbatim as stated. In the
proof of Theorem 3.1 (`main.tex:561–655`), three boundary point-set descriptions in the naive
pieces $(E_1, \dots, E_5)$ are formally analyzed (`Papers.arxiv_2306_11059.naiveE1_not_locallyCompactSpace`,
`Papers.arxiv_2306_11059.naiveE1_second_char_misses_a_d`, and
`Papers.arxiv_2306_11059.naiveE3_type2_overlaps_E4`) and repaired by the boundary-adjusted
5-piece partition `(E1', E2', E3', E4', E5')`; see `README.md` (`## Formalization Notes`) for details.

## Module Structure

- `PaperLib/Topology/Homotopy/GeodesicComplexity.lean`: General theory of locally compact
  partitions, Farber's partition topological complexity, Recio-Mitter's geodesic complexity,
  similarity invariance, ENR equivalence with open-cover topological complexity, and benchmark
  values on convex Euclidean sets and the unit circle.
- `Papers/arxiv_2306_11059/Orbifold.lean`: Wallpaper group `TetraGroup`, flat Euclidean orbifold
  `TetraOrbifold`, straight-line geodesics, and lifting of minimal geodesics from non-vertex points.
- `Papers/arxiv_2306_11059/ExpandedCutLocus.lean`: Voronoi hexagon $G_P$, formulas `(2.4)` for
  $U_\pm, U_0, L_\pm, L_0$, geodesic multiplicity classification, and Theorem 2.3.
- `Papers/arxiv_2306_11059/Symmetry.lean`: Planar and orbifold $A_4 \rtimes \mathbb{Z}/2$
  symmetries, fundamental domain $\triangle aCM$, and 2D orientation determinant `det2`.
- `Papers/arxiv_2306_11059/LowerBound.lean`: Three-direction approach families near $(M, B)$,
  $A_4$ symmetry reduction, nested diagonalization, and Theorem 4.1 ($\mathrm{GC}(T) \ge 3$).
- `Papers/arxiv_2306_11059/UpperBoundDefs.lean`: Repaired pieces `E1'`, `E3'`, `E4'`, `E5'`,
  boundary extension of `dist_pointP_eq_of_inClosedHexagon` to $\triangle aCM \setminus \{a\}$,
  and continuous geodesic motion-planning rules on `E1'` and `E4'`.
- `Papers/arxiv_2306_11059/UpperBoundRules.lean`: Gluing and $A_4$-equivariance helpers, formal
  proofs of the three Section 3 boundary discrepancies, and the motion-planning rule on `E5'`.
- `Papers/arxiv_2306_11059/UpperBoundE2.lean`: Complement piece `E2'`, local compactness,
  $A_4 \rtimes \mathbb{Z}/2$ invariance, and Voronoi half-turn uniqueness on `E2'`.
- `Papers/arxiv_2306_11059/UpperBound.lean`: Right-hand continuous geodesic motion-planning rule
  on `E2'`, continuous rule on `E3'`, pairwise disjointness, and Theorem 3.1 ($\mathrm{GC}(T) \le 4$).
- `Papers/arxiv_2306_11059/Polyhedron.lean`: Intrinsic surface `RegularTetrahedronSurface` in
  $\mathbb{R}^3$, exact $\sqrt{2}$-similarity with `TetraOrbifold`, radial homeomorphism to $S^2$,
  $\mathrm{TC}(T) = \mathrm{TC}(S^2) = 2$, ENR instances, and Main Theorem 1.1.
- `Papers/arxiv_2306_11059.lean`: Root umbrella module importing all package leaves.

## Formalization Notes

### Source Proof Notes and Repaired Boundary Assignments (`arXiv:2306.11059v1`)

All four theorem statements in Donald M. Davis, *"Geodesic complexity of a tetrahedron"*
(`arXiv:2306.11059v1`, `main.tex`)—Theorem 1.1 (`main.tex:315`),
Theorem 2.3 (`main.tex:408`), Theorem 3.1 (`main.tex:555`), and Theorem 4.1 (`main.tex:698`)—hold
verbatim as printed and are proved unconditionally in `Papers.arxiv_2306_11059`.

In the proof of Theorem 3.1 (`main.tex:558–694`), three boundary point-set descriptions in the
informal decomposition $T \times T = E_1 \sqcup E_2 \sqcup E_3 \sqcup E_4 \sqcup E_5$ require
minor boundary adjustments so that the five pieces are pairwise disjoint and locally compact:

1. **Non-local-compactness of the literal complement of the total cut locus (`main.tex:561`).**
   Line 561 defines $E_1$ as the complement of the total cut locus of $T$, i.e., the set
   `Papers.arxiv_2306_11059.naiveE1` of pairs $(P, Q)$ joined by a unique minimal geodesic.
   Because `naiveE1` is dense in $T \times T$ (`Papers.arxiv_2306_11059.dense_naiveE1`), any
   locally compact subspace topology on `naiveE1` would force `naiveE1` to be open. However, for
   adjacent vertices $a$ and $d$, $(a, d) \in \text{naiveE1}$
   (`Papers.arxiv_2306_11059.ptA_ptD_mem_naiveE1`), whereas points $P_n = (0, (1 - \frac{1}{n+2})\sqrt{3})$
   approaching $a$ along the median $aC$ have two distinct minimal geodesics to $d$ (via $d_+ = (2,\sqrt{3})$
   and $d_- = (-2,\sqrt{3})$). Consequently, `naiveE1` is not locally compact, as proved in
   `Papers.arxiv_2306_11059.naiveE1_not_locallyCompactSpace`.

2. **Vertex–vertex pairs in the second characterization of $E_1$ (`main.tex:561`).**
   The second sentence of `main.tex:561` characterizes $E_1$ as pairs $(P, Q)$ with $Q$ interior
   to $G_P$, together with pairs where $Q$ is a vertex *"except for cases such as $(P, d)$ in
   Figure 2.6"*. For $P = a$ and $Q = d$, no `TetraGroup` image of $d$ lies in the open Figure 2.6
   region `Papers.arxiv_2306_11059.inOpenFig0A`, and $(a, d)$ is excluded by the Figure 2.6
   exception clause even though $(a, d)$ has a unique minimal geodesic, as proved in
   `Papers.arxiv_2306_11059.naiveE1_second_char_misses_a_d`.

3. **Boundary overlap between Type (2) of $E_3$ and $E_4$ (`main.tex:649–653`).**
   Line 649 includes the vertex endpoint $P = V$ in Type (2) of $E_3$ with $Q$ in the closed
   segment $dL$. At $P = a$, the associated point $L$ equals the opposite face centroid
   $C_{bcd}$, so $(a, C_{bcd})$ belongs simultaneously to Type (2) of $E_3$ and to the
   vertex–centroid set $E_4$ (`main.tex:653`), as proved in
   `Papers.arxiv_2306_11059.naiveE3_type2_overlaps_E4`.

### Repaired 5-Piece Partition

In `Papers.arxiv_2306_11059.UpperBoundDefs`, `Papers.arxiv_2306_11059.UpperBoundRules`,
`Papers.arxiv_2306_11059.UpperBoundE2`, and `Papers.arxiv_2306_11059.UpperBound`, we restrict
`Papers.arxiv_2306_11059.E1'` to non-vertex pairs (`P ∉ Vset ∧ Q ∉ Vset`) with a unique minimal
geodesic (`Papers.arxiv_2306_11059.isOpen_E1'`), remove `E4'` and `ClosedE5Star` from the closed
$UL$-family to form `Papers.arxiv_2306_11059.E3'`, adjoin the remaining vertex-source fibers
(outside opposite $Y$-trees and centroids) as topologically isolated star-shaped components of
`Papers.arxiv_2306_11059.E5'`, and set `Papers.arxiv_2306_11059.E2'` to be the complement.
This yields the pairwise disjoint locally compact 5-piece geodesic motion-planning partition
`Papers.arxiv_2306_11059.upperBoundPartition`, proving Theorem 3.1 (`main.tex:555`) verbatim.

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from:

- **Author:** Donald M. Davis
- **Title:** *Geodesic complexity of a tetrahedron*
- **Source:** `arXiv:2306.11059` (`arXiv:2306.11059v1`), <https://arxiv.org/abs/2306.11059>
- **Copyright & License:** Copyright (c) 2023 the author(s). Licensed under the Creative Commons
  Attribution 4.0 International License (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; full legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties & Adaptation Notice:** The original work is provided without
  warranties of any kind (see Section 5 of the `CC BY 4.0` legal code). Mathematical definitions,
  theorem statements, and proofs have been translated, adapted, and mechanized in Lean 4 (including
  repaired boundary assignments in the proof of Theorem 3.1 documented in
  `README.md` (`## Formalization Notes`)); no endorsement by the original author is implied.
