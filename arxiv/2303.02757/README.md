# Union Vertex-Distinguishing Edge Colorings (`arxiv-2303.02757`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Teeradej Kittipassorn and Preechaya Sanyatit, *Union vertex-distinguishing edge colorings*, `arXiv:2303.02757v1` (Discrete Mathematics, 2024).

## Source & Attribution

- **Title**: *Union vertex-distinguishing edge colorings*
- **Author(s)**: Teeradej Kittipassorn, Preechaya Sanyatit
- **Copyright**: Copyright © 2023 Teeradej Kittipassorn, Preechaya Sanyatit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.02757 (`arXiv:2303.02757v1`, DOI: https://doi.org/10.1016/j.disc.2024.114095); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For a simple graph $G = (V, E)$ and $k \in \mathbb{N}$, an edge labeling $c : E(G) \to \mathcal{P}([k]) \setminus \{\varnothing\}$ is *union vertex-distinguishing* if every vertex union color $c_\cup(v) = \bigcup_{uv \in E(G)} c(uv)$ is nonempty and $c_\cup : V(G) \to \mathcal{P}([k]) \setminus \{\varnothing\}$ is injective. The *union vertex-distinguishing chromatic index* $\chi'_\cup(G)$ (`Papers.arxiv_2303_02757.unionChromaticIndex`, recalling `SimpleGraph.unionChromaticIndex : ℕ∞`) is the minimum such $k$ (or $\top$ if none exists).

This formalization proves every theorem, lemma, and concluding remark in `main.tex`:

1. **Main Two-Value Theorem**: For every finite graph $G$ on $n$ vertices without connected components of order at most two (`∀ C : G.ConnectedComponent, 3 ≤ Nat.card C`),
   $$\chi'_\cup(G) \in \left\{ \left\lceil \log_2(n + 1) \right\rceil,\, \left\lceil \log_2(n + 1) \right\rceil + 1 \right\}$$
   (`Papers.arxiv_2303_02757.unionChromaticIndex_mem_ceil_logb_pair`, `Papers.arxiv_2303_02757.unionChromaticIndex_mem_clog_pair`).
2. **Exact Index on Forests of $1$-Stars**: Every finite forest $F$ of $1$-stars on $n$ vertices satisfies $\chi'_\cup(F) = \left\lceil \log_2(n + 1) \right\rceil$ (`Papers.arxiv_2303_02757.IsOneStarForest.unionChromaticIndex_eq`), proved via spanning $1$-star forest extraction (`Papers.arxiv_2303_02757.exists_spanning_isOneStarForest`) and componentwise edge-coloring realization.
3. **Power-Set Star-Forest Decomposition & Doubling Lemma**: Whenever $m_1 + \dots + m_r = 2^k - 1$, $\mathcal{P}(\mathrm{Fin}\ k) \setminus \{\varnothing\}$ decomposes into pairwise disjoint set $m_i$-stars (`Papers.arxiv_2303_02757.nonemptySubsets_isSetStarForest`, `Papers.arxiv_2303_02757.IsSetStar.double_fin`).
4. **Empty-Allowed Variant (`\label{sec:conclude}`, lines 287–291)**: When $\varnothing$ is also allowed as an edge color, $\mathcal{P}(\mathrm{Fin}\ k)$ decomposes into an $(m_1, \dots, m_r)$-forest whenever $\sum_i m_i = 2^k$ (`Papers.arxiv_2303_02757.univ_isSetStarForest`), and every nonempty finite graph $G$ without connected components of order at most two achieves $\chi'_{\cup,\varnothing}(G) = \left\lceil \log_2 n \right\rceil$ (`Papers.arxiv_2303_02757.emptyAllowedUnionChromaticIndex_eq_ceil_logb`, `Papers.arxiv_2303_02757.emptyAllowedUnionChromaticIndex_eq_clog`).
5. **Open Forest Conjecture (`\label{sec:conclude}`, lines 298–300)**: Formalized strictly as a `Prop` predicate (`Papers.arxiv_2303_02757.SatisfiesForestUnionChromatic`, `Papers.arxiv_2303_02757.ForestUnionChromaticConjecture`), paired with its universe-polymorphic characterization (`Papers.arxiv_2303_02757.forestUnionChromaticConjecture_iff_forall_finite`) and unconditional specialization to $1$-star forests (`Papers.arxiv_2303_02757.IsOneStarForest.satisfiesForestUnionChromatic`).
6. **Witnesses & Sharpness**: Explicit evaluations on $P_3$ ($\chi'_\cup(P_3) = 2$), $K_3$ ($\chi'_\cup(K_3) = 3$ vs. $\chi'_{\cup,\varnothing}(K_3) = 2$), $P_3 \oplus P_4$ ($7$-vertex disconnected $1$-star forest with $\chi'_\cup = 3$), and $K_1, K_2$ ($\chi'_\cup = \top$, certifying sharpness of the component-order $\ge 3$ hypothesis).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2303_02757` | Umbrella module re-exporting all declarations |
| `Papers.arxiv_2303_02757.Defs` | Paper-level abbreviations and recalls of `unionVertexColoring`, `IsUnionVertexDistinguishing`, `unionChromaticIndex`, empty-allowed variants, small-component impossibility, counting lower bounds, spanning-subgraph extension, componentwise gluing, and `ForestUnionChromaticConjecture` from `PaperLib.Combinatorics.SimpleGraph.UnionChromaticIndex.{Defs,Bounds}`, plus `ceil_logb_two_eq_clog` |
| `Papers.arxiv_2303_02757.OneStar` | `IsOneStar` built on canonical `SimpleGraph.subdivideEdges` (`PaperLib.Combinatorics.SimpleGraph.SubdivisionMetric.Defs`) and `oneStarModel` |
| `Papers.arxiv_2303_02757.OneStarForest` | `IsOneStarForest`, `IsOneStarForest.sum`, and `exists_spanning_isOneStarForest` |
| `Papers.arxiv_2303_02757.SetStars` | `IsOrderedSetStar`, `IsSetStar`, `appendElem`, and `IsSetStarForest` |
| `Papers.arxiv_2303_02757.SetStarDoubling` | Doubling constructions for set stars and Lemma 4 (`IsSetStar.double_fin`) |
| `Papers.arxiv_2303_02757.PowerSetPartition` | Power-set decompositions for Theorem 3 (`nonemptySubsets_isSetStarForest`) and Section 3 (`univ_isSetStarForest`) |
| `Papers.arxiv_2303_02757.MainResults` | `1`-star realization, Theorem 2, Theorem 1, Section 3 empty-allowed theorem & open forest conjecture, concrete two-value / multi-component / sharpness witnesses |

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Section 3's open conjecture on general forests (`Papers.arxiv_2303_02757.ForestUnionChromaticConjecture`, recalling `SimpleGraph.ForestUnionChromaticConjecture`) is defined purely as a `Prop` and is never assumed as an axiom or used in any unconditional theorem.
