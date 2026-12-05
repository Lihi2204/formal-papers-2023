module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
"Linearity Property of Unique Colourings in Random Graphs", arXiv:2311.11733 (v1),
https://arxiv.org/abs/2311.11733 (CC-BY-4.0). Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2311_11733.Defs
public import Papers.arxiv_2311_11733.RandomGraph
public import Papers.arxiv_2311_11733.PartitionColoring
public import Papers.arxiv_2311_11733.UniqueColoring
public import Papers.arxiv_2311_11733.TreeSubgraph
public import Papers.arxiv_2311_11733.TreeColoring

/-!
# Linearity Property of Unique Colourings in Random Graphs (`arXiv:2311.11733`)

Complete Lean 4 formalization of Ghurumuruhan Ganesan,
"Linearity Property of Unique Colourings in Random Graphs", `arXiv:2311.11733v1` (2023).

## Module map

- `Papers.arxiv_2311_11733.Defs`: unique vertices and unique colour counts, unique `k`-colouring
  up to colour permutation, partial `η`-injective colourings and `χ_{i,η}(G)`,
  `r`-unique colourings and `χ_{U,r}(G)`, conflict-free and strong injective colourings with strict
  converse-failure witnesses, `T`-unique colourings and `χ_T(G)`, and the
  `l`-level `t`-branching rooted nearly-regular tree `T_{l,t}`.
- `Papers.arxiv_2311_11733.RandomGraph`: Erdős–Rényi random graph `G(V, p)` edge-indicator
  independence, multiplicative Chernoff bounds, two-sided
  and upper degree concentration, undirected Lovász Local
  Lemma, and uniform random `q`-colourings.
- `Papers.arxiv_2311_11733.PartitionColoring`: deterministic block-partition colouring and
  singleton-neighbour Chernoff bound.
- `UniqueColoring`: probabilistic-method uniform `q`-colouring bound,
  `rUniqueChromaticNumber_bounds`,
  `etaInjectiveChromaticNumber_bounds`, and non-vacuity
  witnesses.
- `TreeSubgraph`: edge-count concentration, degree-sandwich existence, deterministic
  minimum-degree tree embedding, and
  `tree_subgraph_prob_bound`.
- `Papers.arxiv_2311_11733.TreeColoring`: bounded-degree connected `t`-subset bound, uniform
  `q`-colouring bad-tree-support bound, subset tree-containment union bound,
  `treeUniqueChromaticNumber_bounds`, and
  non-vacuity witness.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11733

end Papers.arxiv_2311_11733
