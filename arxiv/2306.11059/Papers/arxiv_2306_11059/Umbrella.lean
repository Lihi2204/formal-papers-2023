module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, "Geodesic complexity of a
   tetrahedron", arXiv:2306.11059, https://arxiv.org/abs/2306.11059. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11059.Orbifold
public import Papers.arxiv_2306_11059.ExpandedCutLocus
public import Papers.arxiv_2306_11059.Symmetry
public import Papers.arxiv_2306_11059.LowerBound
public import Papers.arxiv_2306_11059.UpperBoundDefs
public import Papers.arxiv_2306_11059.UpperBoundRules
public import Papers.arxiv_2306_11059.UpperBoundE2
public import Papers.arxiv_2306_11059.UpperBound
public import Papers.arxiv_2306_11059.Polyhedron

/-!
# Geodesic Complexity of a Tetrahedron (`arXiv:2306.11059`)

Root umbrella module for the Lean 4 formalization of Donald M. Davis,
*"Geodesic complexity of a tetrahedron"* (`arXiv:2306.11059v1`), proving under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems:

- **Main Theorem 1.1** (`geodesicComplexity_regularTetrahedronSurface_eq_three_or_four`,
  `geodesicComplexity_tetraOrbifold_eq_three_or_four`):
  $\mathrm{GC}(T) \in \{3, 4\}$ on both the intrinsic regular tetrahedron surface
  `RegularTetrahedronSurface` in $\mathbb{R}^3$ and the flat Euclidean wallpaper orbifold
  `TetraOrbifold`, while $\mathrm{TC}(T) = \mathrm{TC}(S^2) = 2$
  (`topologicalComplexity_regularTetrahedronSurface`, `topologicalComplexity_sphere_two`);
- **Theorem 2.3** (`expandedCutLocus_pointP_eq`, `expandedCutLocus_pointP_eq_union_yTrees`):
  complete classification of minimal geodesic multiplicities and the expanded cut locus
  $Y_1 \cup Y_2$ of interior points of $\triangle ACM$;
- **Theorem 3.1** (`upperBoundPartition`, `nonempty_geodesicMotionPlanningPartition_five`,
  `nonempty_geodesicMotionPlanningPartition_regularTetrahedronSurface_five`,
  `geodesicComplexity_regularTetrahedronSurface_le_four`):
  explicit 5-piece locally compact geodesic motion-planning partition, together with formal
  proofs and boundary repairs of three point-set slips in Section 3 of the source preprint
  (see `README.md` (`## Formalization Notes`));
- **Theorem 4.1** (`not_nonempty_geodesicMotionPlanningPartition_three`,
  `not_nonempty_geodesicMotionPlanningPartition_regularTetrahedronSurface_three`,
  `three_le_geodesicComplexity_regularTetrahedronSurface`):
  impossibility of a 3-piece geodesic motion-planning partition ($3 \le \mathrm{GC}(T)$).
-/

public section

namespace Papers.arxiv_2306_11059

end Papers.arxiv_2306_11059
