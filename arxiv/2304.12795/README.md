# The Diameter of Sum Basic Equilibria Games (`arXiv:2304.12795v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aida Abiad, Carme Alvarez, and Arnau Messegué, *The Diameter of Sum Basic Equilibria Games* (`arXiv:2304.12795v1` / `arXiv:2304.12795v1`; *Theoretical Computer Science*, 2024, `DOI: 10.1016/j.tcs.2024.114807`), from `main.tex`.

## Source & Attribution

- **Title**: *The Diameter of Sum Basic Equilibria Games*
- **Author(s)**: Aida Abiad, Carme Alvarez, Arnau Messegué
- **Copyright**: Copyright © 2023 Aida Abiad, Carme Alvarez, Arnau Messegué (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.12795 (`arXiv:2304.12795v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, theorems, and corollaries in `main.tex` (Sections 1–3, strictly before `\end{document}`) are formalized on canonical `SimpleGraph` carriers inside `namespace Papers.arxiv_2304_12795`.

## Module and Result Index

| Source Location | Description | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Section 1 | Single-edge swap & equilibrium definition | `Papers.arxiv_2304_12795.swapEdge`, `Papers.arxiv_2304_12795.totalEDist`, `Papers.arxiv_2304_12795.IsSumBasicEquilibrium` | `Papers/arxiv_2304_12795/Defs.lean` |
| Section 1 | Trees have `diam ≤ 2` and are stars | `Papers.arxiv_2304_12795.IsSumBasicEquilibrium.diam_le_two_and_exists_eq_starGraph_of_isTree` | `Papers/arxiv_2304_12795/Basic.lean` |
| Section 2 | Averaged local swap formula `Δ_w(u, v)` | `Papers.arxiv_2304_12795.deltaAt`, `Papers.arxiv_2304_12795.deltaAt_eq` | `Papers/arxiv_2304_12795/BipartiteLocalSwap.lean` |
| Section 2 | `2`-edge-connected components in bipartite equilibria have induced `diam ≤ 2` | `Papers.arxiv_2304_12795.IsSumBasicEquilibrium.diam_induce_le_two_of_isBipartite_of_isTwoEdgeComp` | `Papers/arxiv_2304_12795/BipartiteDiamH.lean` |
| Section 2 | One endpoint of any bridge has degree `1` | `Papers.arxiv_2304_12795.IsSumBasicEquilibrium.degree_eq_one_or_of_isBridge` | `Papers/arxiv_2304_12795/Basic.lean` |
| Section 2 | At most one vertex in a `2`-edge-connected component has nontrivial branch `W_H(u)` | `Papers.arxiv_2304_12795.IsSumBasicEquilibrium.subsingleton_branchComponent_ne_singleton` | `Papers/arxiv_2304_12795/Bipartite.lean` |
| Section 2 (Corollary) | Nontrivial bipartite equilibria are `K_{r,s}` (`r, s ≥ 1`), and all bipartite equilibria have `diam ≤ 2` | `Papers.arxiv_2304_12795.isBipartite_and_isSumBasicEquilibrium_iff_exists_iso_completeBipartiteGraph`, `Papers.arxiv_2304_12795.IsSumBasicEquilibrium.diam_le_two_of_isBipartite` | `Papers/arxiv_2304_12795/Bipartite.lean` |
| Section 3 | Adjacent block vertices cannot both have `|W_H(u)| > 1` | `Papers.arxiv_2304_12795.IsSumBasicEquilibrium.ncard_branchComponent_eq_one_or_of_isBlock_of_adj` | `Papers/arxiv_2304_12795/Block.lean` |
| Section 3 | Block-graph equilibria have `diam ≤ 2` | `Papers.arxiv_2304_12795.IsSumBasicEquilibrium.diam_le_two_of_isBlockGraph` | `Papers/arxiv_2304_12795/Block.lean` |
| Section 3 | Cycle metric and single-edge swap cost inequalities | `Papers.arxiv_2304_12795.cycleGraph_dist_eq_min`, `Papers.arxiv_2304_12795.cycle_swap_bound` | `Papers/arxiv_2304_12795/CactusCycle.lean` |
| Section 3 | Cactus cycles have length `≤ 5` and equal branch sizes for lengths `4, 5` | `Papers.arxiv_2304_12795.IsSumBasicEquilibrium.cycle_length_le_five_and_ncard_branchComponent_eq` | `Papers/arxiv_2304_12795/Cactus.lean` |
| Section 3 | Cactus equilibria contain at most one cycle of length `> 3` | `Papers.arxiv_2304_12795.IsSumBasicEquilibrium.toSubgraph_eq_of_isCactus_of_three_lt_length` | `Papers/arxiv_2304_12795/Cactus.lean` |
| Section 3 (Theorem) | Cactus equilibria have `diam ≤ 2` | `Papers.arxiv_2304_12795.IsSumBasicEquilibrium.diam_le_two_of_isCactus` | `Papers/arxiv_2304_12795/Cactus.lean` |

Supporting reusable graph-decomposition modules imported by this formalization include `PaperLib.Combinatorics.VertexSpan.BridgeMetric` (bridge reachability and cut-edge distance splitting), `PaperLib.Combinatorics.TwoEdgeComponent.Basic` and `PaperLib.Combinatorics.TwoEdgeComponent.Branch` (`2`-edge-connected components and branch components `W_H(u)`), and `PaperLib.Combinatorics.BlockGraph.Basic` and `PaperLib.Combinatorics.BlockGraph.Cactus` (block graphs and cactus cycle-block decompositions).

## Concrete Witnesses

Each formalization module verifies non-vacuity and sharpness on explicit graphs:

- `Papers.arxiv_2304_12795.isSumBasicEquilibrium_starGraph_fin_three` and `Papers.arxiv_2304_12795.not_isSumBasicEquilibrium_pathGraph_four` (`Basic.lean`).
- `Papers.arxiv_2304_12795.completeBipartiteGraph_two_three_witness` (`K_{2,3}`) and `Papers.arxiv_2304_12795.not_isSumBasicEquilibrium_cycleGraph_six` (`C_6`) (`Bipartite.lean`).
- `Papers.arxiv_2304_12795.twoTriangleCactus_witness` (`F_5`, a non-bipartite multi-block equilibrium of diameter `2`) (`Block.lean`).
- `Papers.arxiv_2304_12795.cycleGraph_five_witness` (`C_5`, a non-bipartite, non-block-graph cactus equilibrium of diameter `2`) and `Papers.arxiv_2304_12795.cycleGraph_six_cactus_not_equilibrium` (`C_6`) (`Cactus.lean`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2304_12795'
```
