# On Interval Edge-Colorings of Planar Graphs (`arXiv:2303.11466v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Arsen Hambardzumyan, Levon Muradyan
- **Title**: *On interval edge-colorings of planar graphs*
- **Source**: `arXiv:2303.11466v1` (https://arxiv.org/abs/2303.11466)

## Source & Attribution

- **Title**: *On interval edge-colorings of planar graphs*
- **Author(s)**: Arsen Hambardzumyan, Levon Muradyan
- **Copyright**: Copyright © 2023 Arsen Hambardzumyan, Levon Muradyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.11466 (`arXiv:2303.11466v1`); arXiv cs.DM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, construction, and sharpness family in `arXiv:2303.11466v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2303_11466`. No additional axioms, megatheorems, or open-conjecture hypotheses are used.

The formalization builds directly on canonical shared graph-theoretic and topological carriers:
- Interval edge colorings (`SimpleGraph.EdgeLabeling`, `SimpleGraph.IsProperEdgeColoring`, `SimpleGraph.IsIntervalEdgeColoring`, `SimpleGraph.IsNormalizedIntervalEdgeColoring`, `SimpleGraph.IsIntervalColorable`, and `SimpleGraph.maxIntervalColors` for $W(G)$) from `PaperLib.Combinatorics.IntervalEdgeColoring.Basic`.
- Forest and tree interval colorability (`SimpleGraph.IsAcyclic.isIntervalColorable`) from `PaperLib.Combinatorics.IntervalEdgeColoring.Thickness.Basic`.
- Topological planarity (`SimpleGraph.IsTopologicallyPlanar`) and Euler's planar edge bound from `PaperLib.Combinatorics.StructuralDecomposition.EulerFormula`.
- Outerplanarity (`SimpleGraph.IsOuterplanar`, via topological planarity of the apex join `(⊤ : SimpleGraph Unit).join G`) and the outerplanar edge bound $|E(G)| \le 2|V(G)| - 3$ from `PaperLib.Combinatorics.PlanarExtremal.Outerplanar`.
- Noncrossing real linear orderings (`SimpleGraph.IsNoncrossingOrdering`) and outerplanarity of all finite forests and trees (`SimpleGraph.isOuterplanar_of_isAcyclic_of_finite`, `SimpleGraph.IsTree.isOuterplanar`) from `PaperLib.Combinatorics.PlanarExtremal.TreeOuterplanar`.
- General caterpillars (`SimpleGraph.IsCaterpillar`), path graphs (`SimpleGraph.pathGraph`), parameterized caterpillar trees (`SimpleGraph.caterpillarGraph`), and the finite caterpillar classification theorem (`SimpleGraph.IsCaterpillar.exists_iso_caterpillarGraph`) from `PaperLib.Combinatorics.GrundyDomination.Forest`, `PaperLib.Combinatorics.Caterpillar.Parameterized`, and `PaperLib.Combinatorics.Caterpillar.Classification`.

Note on trivial orders and parity: an interval $t$-coloring requires $t \ge 1$ used colors (hence at least one edge and $|V(G)| \ge 2$; `not_isIntervalColorable_of_card_le_one` records that single-vertex trees such as $K_1$ are not interval colorable under $t \ge 1$), and Axenovich's planar sharpness family $G_{2m}$ attains $W(G) = (3|V(G)| - 4)/2$ for every even order $n = 2m \ge 2$ (`exists_isTopologicallyPlanar_maxIntervalColors_eq_of_even`).

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Key Declarations (`namespace Papers.arxiv_2303_11466`) |
|:--- |:--- |:--- |
| Section 2, Lemma 2.1 | `Papers/arxiv_2303_11466/SliceDecomposition.lean` | `ncard_edgeSet_add_six_le_of_isTopologicallyPlanar`, `ncard_edgeSet_le_of_isTopologicallyPlanar_of_three_le`, `ncard_edgeSet_add_five_le_of_isTopologicallyPlanar`, `ncard_edgeSet_le_of_isTopologicallyPlanar_of_two_le` |
| Section 2, Lemma 2.2 | `Papers/arxiv_2303_11466/SliceDecomposition.lean` | `ncard_edgeSet_add_three_le_of_isOuterplanar`, `ncard_edgeSet_le_of_isOuterplanar_of_two_le` |
| Section 2, Lemma 2.3 | `Papers/arxiv_2303_11466/SliceDecomposition.lean` | `uniqueColorSet`, `uniqueColorCount`, `two_mul_le_ncard_edgeSet_add_uniqueColorCount`, `le_ncard_edgeSet_add_uniqueColorCount_div_two`, `real_le_ncard_edgeSet_add_uniqueColorCount_div_two`, `two_mul_maxIntervalColors_le_ncard_edgeSet_add_uniqueColorCount`, `maxIntervalColors_le_ncard_edgeSet_add_uniqueColorCount_div_two`, `maxIntervalColors_real_le_ncard_edgeSet_add_uniqueColorCount_div_two`, `two_le_card_of_isIntervalEdgeColoring_of_pos`, `two_le_card_of_isIntervalColorable` |
| Section 2, Unique-color slice decomposition $G_i, G'_i$ (Theorem 2.4 proof) | `Papers/arxiv_2303_11466/SliceDecomposition.lean` | `sliceBoundaryColor`, `uniqueEdge`, `prefixEdges`, `sliceEdges`, `prefixVerts`, `sliceVerts`, `prefixVerts_inter_sliceVerts_succ_eq_edgeVerts`, `sliceVerts_inter_sliceVerts_succ_eq_edgeVerts`, `prefixEdges_inter_sliceEdges_succ_eq_singleton`, `sliceEdges_inter_sliceEdges_succ_eq_singleton` |
| Section 2, Theorem 2.4: planar bound $W(G) \le (3\|V(G)\|-4)/2$ and Axenovich's conjecture $W(G) \le \frac{3}{2}\|V(G)\|$ | `Papers/arxiv_2303_11466/PlanarBound.lean` | `ncard_sliceVerts_eq_ncard_sdiff_add_two`, `ncard_prefixEdges_sdiff_add_one_eq_ncard_sliceEdges`, `sliceGraph`, `ncard_sliceEdges_add_five_le_three_mul_ncard_sliceVerts`, `ncard_sliceEdges_add_six_le_three_mul_ncard_sliceVerts_of_two_le`, `two_mul_le_three_mul_card_sub_four_of_isTopologicallyPlanar`, `le_three_mul_card_sub_four_div_two_of_isTopologicallyPlanar`, `le_three_mul_card_sub_four_div_two_of_pos_isTopologicallyPlanar`, `real_le_three_mul_card_sub_four_div_two_of_pos_isTopologicallyPlanar`, `real_le_three_halves_of_pos_isTopologicallyPlanar`, `two_mul_maxIntervalColors_le_three_mul_card_sub_four_of_isTopologicallyPlanar`, `maxIntervalColors_le_of_isTopologicallyPlanar`, `maxIntervalColors_real_le_of_isTopologicallyPlanar`, `maxIntervalColors_le_three_halves_of_isTopologicallyPlanar` |
| Section 2, Theorem 2.5: outerplanar bound $W(G) \le \|V(G)\| - 1$ | `Papers/arxiv_2303_11466/OuterplanarBound.lean` | `ncard_sliceEdges_add_three_le_two_mul_ncard_sliceVerts`, `ncard_sliceEdges_le_two_mul_ncard_sliceVerts_sub_three`, `sliceNonUniqueColors`, `two_mul_ncard_sliceNonUniqueColors_add_ncard_le`, `ncard_sliceNonUniqueColors_one_le`, `ncard_sliceNonUniqueColors_le_of_two_le`, `ncard_sliceNonUniqueColors_last_le`, `le_uniqueColorCount_add_slice_nonUnique_bounds`, `le_card_sub_one_of_isOuterplanar`, `le_card_sub_one_of_pos_isOuterplanar`, `add_one_le_card_of_isOuterplanar`, `maxIntervalColors_le_of_isOuterplanar`, `maxIntervalColors_add_one_le_of_isOuterplanar`, `maxIntervalColors_top_fin_two_eq_planar_and_outerplanar_bounds` |
| Section 2, Trees, paths $P_n$, and arbitrary caterpillar trees $T_n$ | `Papers/arxiv_2303_11466/CaterpillarSharpness.lean` | `pathGraphMaxColoring`, `isNormalizedIntervalEdgeColoring_pathGraphMaxColoring`, `isIntervalColorable_pathGraph`, `maxIntervalColors_pathGraph`, `isOuterplanar_caterpillarGraph`, `caterpillarOffset`, `caterpillarMaxColoring`, `isNormalizedIntervalEdgeColoring_caterpillarMaxColoring`, `isIntervalColorable_caterpillarGraph`, `maxIntervalColors_caterpillarGraph`, `isOuterplanar_of_isTree`, `isIntervalColorable_of_isTree`, `isIntervalColorable_of_isTree_of_two_le_card`, `not_isIntervalColorable_of_card_le_one`, `isOuterplanar_of_isCaterpillar`, `isIntervalColorable_of_isCaterpillar`, `maxIntervalColors_of_isCaterpillar`, `exists_isCaterpillar_maxIntervalColors_eq` |
| Section 2, Planar sharpness on $G_{2m}$, Figure 1 ($G_8$), fan graphs $F_{m+1}$ / $F_n$, and unified sharpness | `Papers/arxiv_2303_11466/Sharpness.lean` | `axenovichPlanarGraph`, `axenovichPlanarColoring`, `isNormalizedIntervalEdgeColoring_axenovichPlanarColoring`, `isIntervalColorable_axenovichPlanarGraph`, `isTopologicallyPlanar_axenovichPlanarGraph`, `maxIntervalColors_axenovichPlanarGraph`, `fig1PlanarGraph`, `fig1PlanarColoring`, `isTopologicallyPlanar_fig1PlanarGraph`, `isNormalizedIntervalEdgeColoring_fig1PlanarColoring`, `maxIntervalColors_fig1PlanarGraph`, `fanGraph`, `isOuterplanar_fanGraph`, `fanColoring`, `isNormalizedIntervalEdgeColoring_fanColoring`, `isIntervalColorable_fanGraph`, `maxIntervalColors_fanGraph`, `card_fanGraph_sub_one`, `isOuterplanar_fanGraph_sub_one`, `exists_isNormalizedIntervalEdgeColoring_fanGraph_of_three_lt`, `maxIntervalColors_fanGraph_of_three_lt`, `exists_isTopologicallyPlanar_maxIntervalColors_eq_of_even`, `exists_isOuterplanar_maxIntervalColors_eq` |
