# Solving Edge Clique Cover Exactly via Synergistic Data Reduction (`arXiv:2306.17804`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory, problem transformation, degeneracy size
bounds, and ECC/VCC data reduction rules from *Solving Edge Clique Cover Exactly via Synergistic
Data Reduction*.

## Source & Attribution

- **Title**: *Solving Edge Clique Cover Exactly via Synergistic Data Reduction*
- **Author(s)**: Anthony Hevia, Benjamin Kallus, Summer McClintic, Samantha Reisner, Darren Strash, Johnathan Wilson
- **Copyright**: \Copyright{Anthony Hevia, Benjamin Kallus, Summer McClintic, Samantha Reisner, Darren Strash, and Johnathan Wilson}
- **Source**: https://arxiv.org/abs/2306.17804 (`arXiv:2306.17804`); arXiv:2306.17804
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical graph-theory carriers and theorems from `Mathlib`,
`PaperLib`, and `CslibFrontier`:

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsClique`, `SimpleGraph.cliqueFinset`,
  `SimpleGraph.chromaticNumber`, `SimpleGraph.commonNeighbors`, `SimpleGraph.Subgraph.IsMatching`,
  `SimpleGraph.ConnectedComponent`, and `Asymptotics.IsBigO`.
- **`PaperLib`**: `SimpleGraph.degeneracy`, `SimpleGraph.IsDegenerate`,
  `SimpleGraph.IsDegeneracyOrdering`, `SimpleGraph.earlierNeighborFinset`,
  `SimpleGraph.isDegenerate_degeneracy_of_finite`, `SimpleGraph.IsDegenerate.card_edgeFinset_le`
  (`PaperLib.Combinatorics.SimpleGraph.Degeneracy`), and `SimpleGraph.IsSimplicial`
  (`PaperLib.Combinatorics.SimpleGraph.Chordal.Defs`).
- **`CslibFrontier`**: `SimpleGraph.exists_cliqueCover_iff_colorable_compl`
  (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.CliqueCover`), connecting `vccNum G :=
  Gᶜ.chromaticNumber` to finite vertex clique covers `IsVCC`.

## Module Architecture

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2306_17804.Defs` | Core definitions (`vccNum`, `IsVCC`, `IsMinVCC`, `partialECCNum`, `IsPartialECC`, `IsMinPartialECC`, `eccNum`, `partialVccGraph`, `vccGraph`, `liftClique`, `liftCover`, `lowerClique`, `lowerCover`, `IsCliqueRemovalReduction`, `IsHeadCrown`, `IsStraightCrown`, `IsFlaredCrown`, `foldGraph`, `IsFoldableDegTwo`, `IsPrisoner`, `IsExit`) and basic API. |
| `Papers.arxiv_2306_17804.Transformation` | Observation 1 (`obs_triquad`), degeneracy clique bounds, Theorem 1 (`vccGraph_size_of_degeneracy`, `vccGraph_edgeFinset_bigO_degeneracy`, `vccGraph_avgDegree_bound`), Observation 2 (`obs_same`), Theorem 2 (`thm_equivalent`, `partialECCNum_eq_vccNum`, `thm_equivalent_min`, `counterexample_nonmin_vcc_card_lt`), and the degree-2 contrast between `G_{VCC}` and `G'_{VCC}`. |
| `Papers.arxiv_2306_17804.EccReductions` | ECC Reduction 1 (`ecc_reduction_gramm_1`, `ecc_reduction_gramm_1_updates`), ECC Reduction 2 (`ecc_reduction_gramm_2`), Appendix A ECC Reduction 3 (`not_isLiteralPrisoner`, `not_isLiteralExit`, `ecc_reduction_gramm_3_repaired`, `ecc_reduction_gramm_3_uncovered`, `ecc_reduction_gramm_3_counterexample`, `ecc_reduction_gramm_3_counterexample_exhaustive_gramm12`), and Appendix A ECC Reduction 4 (`ecc_reduction_gramm_4`). |
| `Papers.arxiv_2306_17804.VccReductions` | Theorem 3 (`thm_lift_clique_removal_vcc_reduction`), VCC Reduction 1 (`vcc_reduction_simplicial`), Lifted Simplicial ECC Reduction 5 (`ecc_reduction_lifted_simplicial`, `ecc_reduction_gramm_2_implies_simplicial`, `ecc_reduction_lifted_simplicial_strictly_stronger`), VCC Reduction 2 (`IsHeadCrown.card_le`, `IsHeadCrown.straight_or_flared`, `vcc_reduction_crown`, `ecc_reduction_lifted_crown`), and VCC Reduction 3 (`clique_foldGraph_subset_neighbor`, `unfoldDegTwoCover`, `vcc_reduction_degree2_folding`). |
| `Papers.arxiv_2306_17804.Witnesses` | Unconditional non-degenerate intended-domain joint-hypothesis witnesses for all headline theorems and reduction rules. |
| `Papers.arxiv_2306_17804` | Public umbrella re-exporting all five submodules. |

## Paper-to-Lean Coverage Map

All 13 compiled formal statements (2 Observations, 3 Theorems, 5 ECC Reductions, 3 VCC Reductions)
and supporting structural remarks in `main.tex` are formalized under
`namespace Papers.arxiv_2306_17804`:

| Paper Item | Source (`main.tex`) | Lean Declaration(s) |
| --- | --- | --- |
| ECC Reduction 1 (`red:gramm_1`) | L252–255 | `ecc_reduction_gramm_1`, `ecc_reduction_gramm_1_updates` |
| ECC Reduction 2 (`red:gramm_2`) | L259–262 | `ecc_reduction_gramm_2`, `card_commonNeighbors_lt_degeneracy_of_isClique` |
| Observation 1 (`obs:triquad`) | L286–289 | `obs_triquad`, `obs_triquad_mk` |
| Theorem 1 (degeneracy bounds) | L296–308 | `vccGraph_size_of_degeneracy`, `vccGraph_edgeFinset_bigO_degeneracy`, `vccGraph_avgDegree_bound` |
| `G'_{VCC} ≅ G_{VCC}[E']` | L319 | `partialVccGraphIsoInduce` |
| Observation 2 (`obs:same`) | L333–336 | `obs_same`, `isClique_partialVccGraph_iff` |
| Theorem 2 (`thm:equivalent`) | L340–348 | `thm_equivalent`, `partialECCNum_eq_vccNum`, `eccNum_eq_vccNum_vccGraph`, `thm_equivalent_min` |
| Theorem 3 (lifting reductions) | L361–362 | `isCliqueRemovalReduction_iff_vccNum_eq`, `thm_lift_clique_removal_vcc_reduction` |
| VCC Reduction 1 (`vcc:simplicial`) | L387–390 | `vcc_reduction_simplicial` |
| ECC Reduction 5 (`ecc:simplicial`) | L392, L401–404 | `ecc_reduction_lifted_simplicial`, `ecc_reduction_gramm_2_implies_simplicial`, `ecc_reduction_lifted_simplicial_strictly_stronger` |
| VCC Reduction 2 (`red:crown`) | L438–450 | `IsHeadCrown.card_le`, `IsHeadCrown.straight_or_flared`, `vcc_reduction_crown`, `ecc_reduction_lifted_crown` |
| VCC Reduction 3 (`vcc:degree2`) | L475–488 | `clique_foldGraph_subset_neighbor`, `vcc_reduction_degree2_folding`, `not_exists_deg_two_nonadj_neighbors_vccGraph`, `exists_deg_two_nonadj_neighbors_partialVccGraph` |
| ECC Reduction 3 (`red:gramm_3`, App. A) | L707–716 | `ecc_reduction_gramm_3_repaired`, `ecc_reduction_gramm_3_uncovered` (see Formalization Notes) |
| ECC Reduction 4 (`red:gramm_4`, App. A) | L718–721 | `ecc_reduction_gramm_4` |

## Formalization Notes

1. **Cardinality remark after Theorem 2 (`main.tex:348`, `arXiv:2306.17804`)**:
   The prose remark immediately following Theorem 2 states that `|\mathcal{C}| = |\mathcal{C}'|`
   when lifting a VCC `\mathcal{C}'` of `G'_{VCC}` to a partial ECC `\mathcal{C}` of `(G, E')`.
   For a non-minimum VCC `\mathcal{C}'`, distinct cliques in `G'_{VCC}` can lift to the same clique
   in `G`, giving strict inequality `|\mathcal{C}| < |\mathcal{C}'|`; this is verified on `K_3` in
   `Papers.arxiv_2306_17804.counterexample_nonmin_vcc_card_lt` (`|\mathcal{C}'| = 2`,
   `|\mathcal{C}| = 1`). In general `|\mathcal{C}| \le |\mathcal{C}'|` holds (`thm_equivalent`), and
   exact equality `|\mathcal{C}| = |\mathcal{C}'|` holds for every **minimum** VCC `\mathcal{C}'`
   (`Papers.arxiv_2306_17804.thm_equivalent_min`), preserving the paper's exact minimum-cover
   equivalence `partialECCNum G E' = vccNum (partialVccGraph G E')`.

2. **Non-disjoint minimum VCCs in VCC Reduction 3 (`main.tex:479-484`, `arXiv:2306.17804`)**:
   Because Section 2 (`main.tex:225`) defines a VCC as a vertex clique cover without requiring
   cliques to be pairwise disjoint, a minimum VCC `\mathcal{C}^f` of the folded graph `G^f` can
   contain more than one clique covering the contracted vertex `v'` (for example, on `P_5`, where
   `G^f \cong P_3` admits the minimum VCC `\{\{0, v'\}, \{v', 4\}\}`, verified in
   `Papers.arxiv_2306_17804.witness_vcc_reduction_3_degree2_folding`). Leaving `v'` inside a
   second clique in `\mathcal{C}^f \setminus \{C_{v'}\}` would not yield a subset of `V(G)`. Our
   unfolding operator `Papers.arxiv_2306_17804.unfoldDegTwoCover` strips `v'` from all remaining
   cliques in `\mathcal{C}^f \setminus \{C_{v'}\}`: this agrees verbatim with the displayed formula
   whenever `C_{v'}` is the unique clique covering `v'` (in particular for every disjoint minimum
   VCC) and makes `Papers.arxiv_2306_17804.vcc_reduction_degree2_folding` sound for all minimum
   VCCs of `G^f`.

3. **Literal prisoner/exit neighborhood notation in Appendix A (`main.tex:707`, `arXiv:2306.17804`)**:
   The Appendix A summary writes `N(p) \subset N(v)` for a prisoner `p \in N(v)` and
   `N(x) \setminus N(v) = \emptyset` for an exit `x \in N(v)`. Because `G` is loopless, every
   neighbor `u` of `v` satisfies `v \in N(u)` while `v \notin N(v)`, so neither literal condition
   can be satisfied by any vertex in any simple graph (proved unconditionally in
   `Papers.arxiv_2306_17804.not_isLiteralPrisoner` and
   `Papers.arxiv_2306_17804.not_isLiteralExit`). Following Gramm et al. (2009), the intended
   conditions use the closed neighborhood `N[v]`: `N(p) \subseteq N[v]` (`IsPrisoner`) and
   `N(x) \setminus N[v] \ne \emptyset` (`IsExit`).

4. **Partially-covered exit-domination condition in Appendix A ECC Reduction 3 (`main.tex:711-716`, `arXiv:2306.17804`)**:
   Even with the closed-neighborhood definitions (`IsPrisoner`, `IsExit`), requiring only plain
   adjacency `{p, x} \in E` between each exit `x` and some prisoner `p` does not preserve
   `partialECCNum G E'` on partially-covered instances when `{p, x}` is already covered while
   `{v, x}` is uncovered. This is witnessed on a 5-vertex graph
   (`Papers.arxiv_2306_17804.ecc_reduction_gramm_3_counterexample`, dropping `partialECCNum` from
   `3` to `2`) and on a 13-vertex two-octahedra graph on which ECC Reductions 1 and 2 are completely
   inapplicable (`Papers.arxiv_2306_17804.ecc_reduction_gramm_3_counterexample_exhaustive_gramm12`,
   dropping `partialECCNum` from `9` to `8`). Requiring that every exit `x` with `{v, x} \in E'` be
   connected to some prisoner `p` via an **uncovered** edge `{p, x} \in E'` restores full soundness
   on arbitrary partially-covered instances (`Papers.arxiv_2306_17804.ecc_reduction_gramm_3_repaired`),
   and automatically specializes to plain adjacency whenever all edges are uncovered (`E' = E`,
   `Papers.arxiv_2306_17804.ecc_reduction_gramm_3_uncovered`).
