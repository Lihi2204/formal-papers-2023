module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.Algorithm.Core
public import Papers.arxiv_2310_00350.Algorithm.Invariants
public import Papers.arxiv_2310_00350.Algorithm.Diagram
public import Papers.arxiv_2310_00350.Algorithm.Counterexample

/-!
# One-Pass Union-Find Algorithm for $k$-Cluster Persistence

This module re-exports the Section 4 (`Algorithm`, `main.tex` lines 156–265) formalization of
Bobrowski–Skraba, *Cluster-Persistence for Weighted Graphs* (`arXiv:2310.00350v1`):

1. `Algorithm.Core`: union-find state `OnePassState`, repaired transition `onePassStep`
   (`SIZE(u) + SIZE(v) ≥ k`), full runs `onePassRun` / `onePassRunZeroInit`, and sorted edge-list
   specification `IsSortedEdgeList` / `edgeListGraph`.
2. `Algorithm.Invariants`: inductive loop invariants `OnePassMstInv` / `OnePassInv`, minimum
   spanning forest/tree optimality (`onePassRun_mst_min_cost_standard`,
   `onePassRun_mst_min_cost_kCluster`, Lemma 4.2), exact vertex filtration recovery
   (`onePassRun_tau_eq_kClusterVertexTime`), canonical root minimality
   (`onePassRun_root_eq_canonicalComponentRep`, `onePassRun_tau_root_le`), and the $O(|V|)$
   update-count bound (`onePassRun_tauUpdates_le_card`).
3. `Algorithm.Diagram`: active-component snapshot invariant and exact persistence diagram recovery
   for arbitrary edge weights (`onePassRun_dgm_filter_eq_kClusterDiagram`,
   `onePassRunZeroInit_one_dgm_filter_eq_kClusterDiagram`) and injective edge weights
   (`onePassRun_dgm_eq_kClusterDiagram_of_injOn`).
4. `Algorithm.Counterexample`: explicit 4-vertex path counterexample refuting the literal
   `SIZE(u) + SIZE(v) > k` printed at `main.tex:223` (`onePassRunLiteral_counterexample_tau_ne`,
   `onePassRunLiteral_counterexample_dgm_ne`,
   `onePassRunLiteralZeroInit_counterexample_dgm_ne`).

## Main declarations

- `Papers.arxiv_2310_00350.OnePassState`, `Papers.arxiv_2310_00350.onePassStep`,
  `Papers.arxiv_2310_00350.onePassRun`, `Papers.arxiv_2310_00350.IsSortedEdgeList`.
- `Papers.arxiv_2310_00350.onePassRun_tau_eq_kClusterVertexTime`,
  `Papers.arxiv_2310_00350.onePassRun_root_eq_canonicalComponentRep`,
  `Papers.arxiv_2310_00350.onePassRun_tau_root_le`,
  `Papers.arxiv_2310_00350.onePassRun_tauUpdates_le_card`.
- `Papers.arxiv_2310_00350.onePassRun_mst_isSpanningTree`,
  `Papers.arxiv_2310_00350.onePassRun_mst_min_cost_standard`,
  `Papers.arxiv_2310_00350.onePassRun_mst_min_cost_kCluster`.
- `Papers.arxiv_2310_00350.onePassRun_dgm_filter_eq_kClusterDiagram`,
  `Papers.arxiv_2310_00350.onePassRun_dgm_eq_kClusterDiagram_of_injOn`.
- `Papers.arxiv_2310_00350.onePassRunLiteral`,
  `Papers.arxiv_2310_00350.onePassRunLiteralZeroInit`,
  `Papers.arxiv_2310_00350.onePassRunLiteral_counterexample_tau_ne`,
  `Papers.arxiv_2310_00350.onePassRunLiteral_counterexample_dgm_ne`,
  `Papers.arxiv_2310_00350.onePassRunLiteralZeroInit_counterexample_dgm_ne`.

## Source correspondence

- `main.tex` Section 4 (`sec:alg`, lines 156–265, Algorithm 1 & Lemma 4.2).

## Formalization Notes

- `main.tex` line 223 (`Algorithm 1`, line 8): prints `SIZE(u) + SIZE(v) > k` instead of
  `SIZE(u) + SIZE(v) ≥ k` (contradicting the prose at lines 196 and 251). Formalized and
  refuted on `counterexamplePath4`; see `README.md#formalization-notes`.
-/
