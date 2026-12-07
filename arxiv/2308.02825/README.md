# Burning a Binary Tree and Its Generalization (`arXiv:2308.02825`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sandip Das, Sk Samim Islam, Ritam M Mitra, and Sanchita Paul, *Burning a
binary tree and its generalization* (`arXiv:2308.02825v2`).

All definitions, propositions, theorems, corollaries, and proofs are formalized on canonical
`SimpleGraph` trees (`SimpleGraph.IsTree`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Proposition 1 (`main.tex:333-335`, `arXiv:2308.02825v2`)**: The
  statement quantifies over "any positive integer $k$" ($k \ge 1$) and asserts the existence of a
  maximal non-perfect full binary tree (FBTNP) of order $3(2^k - 1) - 2k$ burnable in $k$ steps.
  At $k = 1$, $3(2^1 - 1) - 2(1) = 1$, and no FBTNP exists on $1$ vertex (nor can any FBTNP be
  burned in $1$ step, since the unique $1$-vertex tree is perfect and every FBTNP has height
  $\ge 2$ and at least $5$ vertices); the proof itself (`main.tex:378`) constructs a perfect
  binary tree of height $k - 2$, which implicitly requires $k \ge 2$.
  - **Formalized counterexample**: `Papers.arxiv_2308_02825.not_burningNumber_le_one_of_isFBTNP`
    and `Papers.arxiv_2308_02825.not_exists_isFBTNP_fin_k_eq_one` in
    `Papers/arxiv_2308_02825/FullBinaryTree.lean`.
  - **Formalization**: `Papers.arxiv_2308_02825.exists_maximal_isFBTNP_burningNumber_eq` and
    `Papers.arxiv_2308_02825.exists_maximal_isFBTNP_burningNumber_le` establish the result for
    all $k \ge 2$ (witnessed at $k = 2$ by `Papers.arxiv_2308_02825.exists_isFBTNP_fin_five_witness`).

## Source & Attribution

- **Title**: *Burning a binary tree and its generalization*
- **Author(s)**: Sandip Das, Sk Samim Islam, Ritam M Mitra, Sanchita Paul
- **Copyright**: Copyright © 2023 Sandip Das, Sk Samim Islam, Ritam M Mitra, Sanchita Paul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.02825 (`arXiv:2308.02825v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2308_02825/Defs.lean`: Section 1 & Section 2
  definitions of rooted binary tree classes (`IsBinaryTree`, `IsFullBinaryTree`,
  `IsPerfectBinaryTree`, `IsFBTNP`, `NeedsOneLeafToBePerfect`, `completeBinaryHeapGraph`,
  `IsCompleteBinaryTree`, `IsCompleteBinaryTreeMissingTwoLeaves`, `IsThreeKAryTree`), levels
  (`vertexLevel`, `levelSet`,
  `levelFinset`, `sectorLevelFinset`), parent-leaves (`IsParentLeaf`), siblings (`AreSiblings`),
  degree-`2` vertex count (`degreeTwoCount`), sector bridge distance, level cardinality bounds, and
  closed-ball level intersection bounds.
- `Papers/arxiv_2308_02825/PerfectAndComplete.lean`: Section 3 and Section 4:
  - Theorem 1: `burningNumber_eq_height_add_one_of_isPerfectBinaryTree`
    ($b(T) = h + 1$ for any perfect binary tree of height $h$) and Burning Number Conjecture
    validation `isWellBurnable_of_isPerfectBinaryTree`.
  - Theorem 2: `burningNumber_eq_height_add_one_of_needsOneLeafToBePerfect`
    ($b(T) = h + 1$ for any binary tree of height $h$ needing $1$ more leaf to be perfect).
  - Theorem 3:
    `burningNumber_eq_height_of_isCompleteBinaryTreeMissingTwoLeaves` ($b(T) = h$ for any complete
    binary tree of height $h$ missing at least $2$ leaves at its last level) and Burning Number
    Conjecture validation `isWellBurnable_of_isCompleteBinaryTree`.
- `Papers/arxiv_2308_02825/FullBinaryTree.lean`: Section 5:
  - Theorem 4: `burningNumber_le_height_of_isFBTNP` ($b(T) \le h$ for any full
    binary tree of height $h$ that is not perfect).
  - Proposition 1: maximal ball-capacity upper bound
    `card_le_three_mul_two_pow_sub_one_sub_two_mul_of_burningNumber_le`, constructive existence
    `exists_maximal_isFBTNP_burningNumber_eq` / `exists_maximal_isFBTNP_burningNumber_le` of a
    maximal non-perfect full binary tree of order $3(2^k - 1) - 2k$ with burning number $k$ for
    all $k \ge 2$, and the $k = 1$ boundary counterexamples `not_burningNumber_le_one_of_isFBTNP`
    and `not_exists_isFBTNP_fin_k_eq_one` (see `## Formalization Notes`).
  - Diametral-path subtrees $T(u_i)$ and $T'(u_i)$ and sector pruning (`prunedSectorSet`) from
    Section 5.1 and Section 5.2.
- `Papers/arxiv_2308_02825/AlgorithmsAndGeneralTree.lean`: Section 5.1, Section 5.2, and Section 6:
  - Theorem 5: `burningNumber_le_ceil_sqrt_of_isFBTNP` ($b(T) \le \lceil \sqrt{n} \rceil$)
    and `isWellBurnable_of_isFBTNP`.
  - Theorem 6: `burningNumber_le_ceil_sqrt_card_add_nine_sub_one_of_isFBTNP`
    ($b(T) \le \lceil \sqrt{n + 9} \rceil - 1$ for any non-perfect full binary tree of order $n$).
  - Theorem 7:
    `burningNumber_le_ceil_sqrt_card_add_degreeTwoCount_add_eight_sub_one`
    ($b(T) \le \lceil \sqrt{n + n_2 + 8} \rceil - 1$ for any tree $T$ of order $n$ with $n_2$
    degree-$2$ vertices) and general-tree / connected-graph corollaries ($b(T) \le \lceil \sqrt{2n + 6} \rceil - 1$
    and $b(T) \le \lceil \sqrt{4n/3 + 8} \rceil - 1$ when $n_2 \le n/3$).
