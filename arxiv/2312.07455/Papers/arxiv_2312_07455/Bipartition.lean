module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving
   high-dimensional Fokker-Planck equation with functional hierarchical tensor",
   arXiv:2312.07455, https://arxiv.org/abs/2312.07455. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07455.Bipartition.Tree
public import Papers.arxiv_2312_07455.Bipartition.Network
public import Papers.arxiv_2312_07455.Bipartition.Existence
public import Papers.arxiv_2312_07455.Bipartition.Grid

/-!
# Dyadic Hierarchical Bipartition, Functional Hierarchical Tensors, and Grid Interleaving

Umbrella module re-exporting the Section 1.2, 2.1, 2.2, and 4 hierarchical bipartition and
functional hierarchical tensor (FHT) formalization from Xun Tang and Lexing Ying, *Solving
high-dimensional Fokker-Planck equation with functional hierarchical tensor*:

* `Papers.arxiv_2312_07455.Bipartition.Tree`: subvector restriction/gluing, functional tensor
  forward map and `L^2` Parseval identity, dyadic hierarchical bipartition, and bipartition
  unfolding matrices.
* `Papers.arxiv_2312_07455.Bipartition.Network`: `HierarchicalTensorNetwork`, subtree and
  environment contractions, forward unfolding rank bound, and `O(d r^3)` parameter count bound.
* `Papers.arxiv_2312_07455.Bipartition.Existence`: inductive core existence from low-rank
  bipartition unfoldings.
* `Papers.arxiv_2312_07455.Bipartition.Grid`: concrete `L = 3, d = 8` rank-1/rank-2 witnesses
  and Section 4 bit-interleaved grid bipartition.

## Main declarations

* `Papers.arxiv_2312_07455.subvec`, `Papers.arxiv_2312_07455.glueSubvec`,
  `Papers.arxiv_2312_07455.functionalTensorEval`,
  `Papers.arxiv_2312_07455.integral_functionalTensorEval_mul`.
* `Papers.arxiv_2312_07455.dyadicBlock`, `Papers.arxiv_2312_07455.bipartitionUnfold`,
  `Papers.arxiv_2312_07455.HierarchicalTensorNetwork`,
  `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.rank_bipartitionUnfold_contractTensor_le`,
  `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.paramCount_le`.
* `Papers.arxiv_2312_07455.exists_hierarchicalTensorNetwork_of_rank_le`.
* `Papers.arxiv_2312_07455.bitInterleaveEquiv`,
  `Papers.arxiv_2312_07455.mem_dyadicBlock_bitInterleaveEquiv_iff`.

## Source correspondence

* Sections 1.2, 2.1, 2.2, and 4 of `arXiv:2312.07455`.

## Formalization Notes

None.
-/
