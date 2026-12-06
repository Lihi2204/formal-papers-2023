module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03540.Errata.BipartiteCounterexample
public import Papers.arxiv_2305_03540.Errata.CutVertexCounterexample
public import Papers.arxiv_2305_03540.Errata.EvenSunAndMainLemma

/-!
# Source Discrepancy Counterexamples for `arXiv:2305.03540v1`

Re-exports formal Lean 4 counterexamples on genuine `SimpleGraph` carriers for all eight source
discrepancies in Ravindra, Ghosh, and Abraham, *Odd sun-free Triangulated Graphs are $S$-perfect*
(`main.tex`, `arXiv:2305.03540v1`).

## Main declarations

- **Erratum 1 (`ExtendedSunRemark`)**:
  `completeSunFin`, `isChordal_completeSunFin`, `isExtendedSun_completeSunFin`,
  `not_hasInducedSun_three_sunGraphFin_four`, `not_hasInducedSun_three_completeSunFin`.
- **Erratum 2 (`BipartiteCounterexample`)**:
  `g18Graph`, `isBipartite_g18Graph`, `cliqueFree_three_g18Graph`,
  `not_hasInducedCycle_three_g18Graph`, `isOddSuperSunFree_g18Graph`,
  `eq_six_of_hasInducedCycle_g18Graph`, `sIndepNumber_g18Graph`, `dominationNumber_g18Graph`,
  `inducedStarCoverNumber_g18Graph`, `not_isStarPerfect_g18Graph`, `not_isSPerfect_g18Graph`.
- **Erratum 3 (`CutVertexCounterexample`)**:
  `g12Graph`, `isCutVertex_g12Graph_zero`, `not_isBlock_univ_g12Graph`,
  `sIndepNumber_g12Graph`, `dominationNumber_g12Graph`, `isMinimalSImperfect_g12Graph`.
- **Errata 4–6 (`SimplicialAndNeighborhood`)**:
  `isMinimalSImperfect_cycleGraph_five`, `cycleGraph_five_not_isChordal`,
  `not_isSimplicial_cycleGraph_five`, `isMinimalSImperfect_sunGraphFin_three`,
  `exists_closedNeighborSet_subset_sunGraphFin_three`, `c5AppendSimplicial`,
  `isMinimalSImperfect_deleteVertex_five_c5AppendSimplicial`,
  `sIndepNumber_c5AppendSimplicial`, `dominationNumber_c5AppendSimplicial`.
- **Errata 7–8 (`EvenSunAndMainLemma`)**:
  `isMinimalSImperfect_completeSunFin_five`, `not_hasInducedSun_three_completeSunFin_five`,
  `g16Graph`, `isChordal_g16Graph`, `isSun_g16Graph_eight`, `not_hasInducedSun_three_g16Graph`,
  `not_isSPerfect_g16Graph`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`): lines 111, 134–136, 154–156,
162–177, 194–200, 223–244, and 262–270.

## Formalization Notes

All eight formal counterexamples re-exported here correspond to discrepancies in
`arXiv:2305.03540v1`.
-/

@[expose] public section
