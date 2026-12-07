# Spectral Properties of Edge Laplacian Matrix (`arXiv:2309.15841v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Corollary 4 (`main.tex`, Section 2, lines 423–426; `arXiv:2309.15841v1`)

- **Compiled source statement**:
  > *"Let $X$ be a tree on the $n$ vertices and $(d_1, d_2, \ldots, d_n)$ be the degree sequence of $X$. Then $d_i - 1$ is an eigenvalue of $N$ with multiplicity $d_i$, where $1 \leq i \leq n$."*

- **Note**:
  By Theorem 3 (`thm:inteigen`), the characteristic polynomial of the edge Laplacian matrix $N(X)$ of a tree $X$ equals the characteristic polynomial of its diagonal edge degree matrix $D(X)$. Because each vertex $v_i$ of degree $d_i$ is the terminal vertex $t(e) = v_i$ of $d_i$ directed edges, $v_i$ contributes the factor $(\lambda - (d_i - 1))^{d_i}$ to $\phi_D(\lambda)$:
  $$\phi_{N(X)}(\lambda) = \prod_{i=1}^{n} (\lambda - (d_i - 1))^{d_i}.$$
  Consequently:
  1. Whenever two or more vertices of $X$ have the same degree $d$, their contributions to the algebraic multiplicity of $d - 1$ add rather than remaining equal to a single $d_i$. In particular, every finite tree on $n \geq 2$ vertices has at least two leaves ($d_i = 1$), so the eigenvalue $0 = 1 - 1$ always has algebraic multiplicity equal to the number of leaves (at least $2$, never $1$). Note that the paper's own Table 1 (`main.tex`, lines 244–370) correctly sums these multiplicities across equal-degree vertices (for example, listing spectrum $\{0^2, 1^8\}$ for the $6$-vertex path $P_6$, whose degree sequence is $(1, 2, 2, 2, 2, 1)$).
  2. When $n = 1$ (the singleton tree $K_1$), the unique vertex has degree $d_1 = 0$, so $(\lambda - (d_1 - 1))^{d_1} = (\lambda + 1)^0 = 1$ and $d_1 - 1 = -1$ has algebraic multiplicity $0$ (it is not an eigenvalue of the $0 \times 0$ matrix $N(K_1)$).

- **Compiling Lean counterexamples (`Papers/arxiv_2309_15841/ForestAndTree.lean`)**:
  - `Papers.arxiv_2309_15841.counterexample_tree_leaf_multiplicity_at_least_two`: proves that for every finite tree `G : SimpleGraph V` (`G.IsTree`) with `2 ≤ Fintype.card V`, there exists a leaf `u : V` with `G.degree u = 1` such that `(edgeLaplacianMatrix G ℝ).charpoly.rootMultiplicity ((G.degree u : ℝ) - 1) ≥ 2` (and hence `≠ G.degree u`).
  - `Papers.arxiv_2309_15841.counterexample_pathGraph_six_corollary`: on the $6$-vertex path tree `SimpleGraph.pathGraph 6` (Row 1 of Table 1), proves `(pathGraph 6).IsTree`, `(pathGraph 6).degree 0 = 1`, `(pathGraph 6).degree 1 = 2`, `(edgeLaplacianMatrix (pathGraph 6) ℝ).charpoly.rootMultiplicity 0 = 2`, and `(edgeLaplacianMatrix (pathGraph 6) ℝ).charpoly.rootMultiplicity 1 = 8`.
  - `Papers.arxiv_2309_15841.counterexample_singleton_tree_corollary`: on the singleton tree `⊥ : SimpleGraph (Fin 1)`, proves `G.IsTree`, `G.degree 0 = 0`, and `¬ (edgeLaplacianMatrix G ℝ).charpoly.IsRoot ((G.degree 0 : ℝ) - 1)`.

- **Amended Lean theorems (`Papers/arxiv_2309_15841/ForestAndTree.lean`)**:
  - `Papers.arxiv_2309_15841.charpoly_edgeLaplacianMatrix_of_isTree`: for any finite tree `G` and commutative ring `R`,
    `(edgeLaplacianMatrix G R).charpoly = ∏ v : V, (X - C ((G.degree v : R) - 1)) ^ G.degree v`.
  - `Papers.arxiv_2309_15841.rootMultiplicity_edgeLaplacianMatrix_of_isTree`: for any finite tree `G`, field `K`, and scalar `μ : K`,
    `(edgeLaplacianMatrix G K).charpoly.rootMultiplicity μ = ∑ v ∈ Finset.univ.filter (fun v : V ↦ ((G.degree v : K) - 1) = μ), G.degree v`.

## Source & Attribution

- **Title**: *Spectral properties of edge Laplacian matrix*
- **Author(s)**: Shivani Chauhan, A. Satyanarayana Reddy
- **Copyright**: Copyright © 2023 Shivani Chauhan, A. Satyanarayana Reddy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.15841 (`arXiv:2309.15841v1`); *Proceedings of the Jangjeon Mathematical Society*, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, corollaries, examples, and table entries from the compiled source `main.tex` (`arXiv:2309.15841v1`) are formalized inside `namespace Papers.arxiv_2309_15841` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional open-conjecture hypotheses.

Routine standing conventions for finite graph families are stated explicitly in theorem signatures:
- In Theorem 1 (`isBipartite_iff_isConj_edgeDeg_add_sub`), the forward direction holds for all finite bipartite graphs over any ring (`isConj_edgeDeg_add_sub_of_isBipartite`), while the equivalence retains the paper's irreducibility hypothesis `(edgeAdjacencyMatrix G ℝ).IsIrreducible`.
- In the `k`-regular graph spectrum formula (Section 2, lines 231–235), the uncancelled polynomial Ihara–Bass relation holds for all `k ≥ 1` (`ihara_bass_edgeLaplacianMatrix_of_isRegular`), and the cancelled multiplicity `m - n` formula holds for `k ≥ 2` where `m ≥ n` (`charpoly_edgeLaplacianMatrix_of_isRegular`, `roots_charpoly_edgeLaplacianMatrix_of_isRegular_complex`).
- In Theorem 5 (`charpoly_edgeLaplacianMatrix_completeBipartiteGraph`, `roots_charpoly_edgeLaplacianMatrix_completeBipartiteGraph`), the complete bipartite graph `K_{p,q}` has nonempty parts `1 ≤ p` and `1 ≤ q`.
- Corollary 4 (`main.tex`, lines 423–426) requires summing vertex degrees across all vertices sharing the same degree (and excluding degree-`0` multiplicity on the singleton tree); see `## Formalization Notes` for details and compiling counterexamples.

## Section-to-Module Mapping

| Source section / item (`main.tex`) | Lean module | Key declarations (`namespace Papers.arxiv_2309_15841`) |
|:--- |:--- |:--- |
| §1 Definitions of `M(X)`, `D(X)`, `N(X)` (lines 65–76) | `Papers/arxiv_2309_15841/Defs.lean` | `edgeAdjacencyMatrix`, `edgeDegMatrix`, `edgeLaplacianMatrix`, `edgeLaplacianMatrix_eq_outLaplacian`, `edgeLaplacianMatrix_mulVec_one` |
| §1 Simplicity of eigenvalue `0` of `N` when `M` is irreducible (line 76) | `Papers/arxiv_2309_15841/Bipartite.lean` | `rootMultiplicity_zero_charpoly_edgeLaplacianMatrix_eq_one`, `exists_eq_const_of_edgeLaplacianMatrix_mulVec_eq_zero` |
| §1 Figure 1: `C_3` orientation, `M(C_3)` digraph, and `6 × 6` matrix `N(C_3)` (lines 76, 81–176) | `Papers/arxiv_2309_15841/DoubleCoverAndExamples.lean` | `cycleThreeOrientation`, `cycleThreeDartEquiv`, `edgeLaplacianMatrix_cycleGraph_three_submatrix`, `not_isIrreducible_edgeAdjacencyMatrix_cycleGraph_three`, `charpoly_edgeLaplacianMatrix_cycleGraph_three`, `rootMultiplicity_zero_edgeLaplacianMatrix_cycleGraph_three` |
| §2 Equation (1): `2 × 2` orientation blocks `[[P, Q], [R, S]]`, regular symmetries, equal cofactors, line-graph sum `P + Q + R + S = L(L(X))` (lines 182–205) | `Papers/arxiv_2309_15841/Defs.lean` | `orientationDartEquiv`, `edgeLaplacianBlocks`, `isSymm_edgeLaplacianBlock₁₂`, `isSymm_edgeLaplacianBlock₂₁`, `edgeLaplacianBlock₁₁_eq_transpose_block₂₂`, `edgeLaplacianMatrix_transpose_of_isRegular`, `cofactor_edgeLaplacianMatrix_eq_of_isRegular`, `sum_edgeAdjacencyBlocks_eq_adjMatrix_lineGraph`, `sum_edgeLaplacianBlocks_eq_lapMatrix_lineGraph` |
| §2 Equation (2) & Theorem 1 (`thm:similar`): bipartiteness iff `D + M` and `D - M` are similar (lines 209–229) | `Papers/arxiv_2309_15841/Bipartite.lean` | `bipartiteOrientation`, `edgeAdjacencyBlocks_of_coloring`, `isConj_edgeDeg_add_sub_of_isBipartite`, `isBipartite_of_isConj_edgeDeg_add_sub`, `isBipartite_iff_isConj_edgeDeg_add_sub`, `isIrreducible_edgeAdjacencyMatrix_completeBipartiteGraph` |
| §2 Spectrum of `N(X)` for `k`-regular graphs (lines 231–235) | `Papers/arxiv_2309_15841/CompleteBipartiteAndRegular.lean` | `ihara_bass_edgeAdjacencyMatrix`, `ihara_bass_edgeLaplacianMatrix_of_isRegular`, `charpoly_edgeLaplacianMatrix_of_isRegular`, `charpoly_edgeLaplacianMatrix_of_isRegular_complex`, `roots_charpoly_edgeLaplacianMatrix_of_isRegular_complex` |
| §2 Table 1 (`tab:6vertices`): spectra of `N(X)` for all 6 trees on 6 vertices (lines 237–373) | `Papers/arxiv_2309_15841/DoubleCoverAndExamples.lean` | `sixVertexPathTree`, `sixVertexBroomTree`, `sixVertexSubdividedStarTree`, `sixVertexForkTree`, `sixVertexDoubleStarTree`, `sixVertexStarTree` and their `isTree_*` and `charpoly_edgeLaplacianMatrix_*` theorems |
| §2 Theorem 2 (`thm:nil`): `M` is nilpotent iff `X` is a forest (lines 375–378) | `Papers/arxiv_2309_15841/ForestAndTree.lean` | `edgeAdjacencyMatrix_pow_card_eq_zero_of_isAcyclic`, `isNilpotent_edgeAdjacencyMatrix_iff_isAcyclic` |
| §2 Theorem 3 (`thm:inteigen`): for connected `X`, `N` and `D` have the same eigenvalues iff `X` is a tree (lines 380–421) | `Papers/arxiv_2309_15841/ForestAndTree.lean` | `charpoly_edgeLaplacianMatrix_eq_charpoly_edgeDegMatrix_of_isAcyclic`, `isAcyclic_of_charpoly_edgeLaplacianMatrix_eq`, `charpoly_edgeLaplacianMatrix_eq_charpoly_edgeDegMatrix_iff_isTree`, `rootMultiplicity_edgeLaplacianMatrix_eq_edgeDegMatrix_iff_isTree` |
| §2 Corollary 4: degree-sequence spectrum of `N(X)` for trees (lines 423–426) | `Papers/arxiv_2309_15841/ForestAndTree.lean` | `charpoly_edgeLaplacianMatrix_of_isTree`, `rootMultiplicity_edgeLaplacianMatrix_of_isTree` (repaired; counterexamples in `counterexample_tree_leaf_multiplicity_at_least_two`, `counterexample_pathGraph_six_corollary`, `counterexample_singleton_tree_corollary`) |
| §2 Theorem 5 (`thm:cbi`): spectrum of `N(K_{p,q})` (lines 435–466) | `Papers/arxiv_2309_15841/CompleteBipartiteAndRegular.lean` | `edgeLaplacianMatrix_completeBipartiteGraph_blocks`, `charpoly_edgeLaplacianMatrix_completeBipartiteGraph`, `charpoly_edgeLaplacianMatrix_completeBipartiteGraph_complex`, `roots_charpoly_edgeLaplacianMatrix_completeBipartiteGraph` |
| §2 Theorem 6 (`thm:unionspectra`): spectrum of `[[A', B'], [B', A']]` (lines 469–475) | `Papers/arxiv_2309_15841/DoubleCoverAndExamples.lean` | `charpoly_fromBlocks_self_symm`, `roots_charpoly_fromBlocks_self_symm`, `rootMultiplicity_fromBlocks_self_symm` |
| §2 Theorem 7 (`thm:coverN`): `ϕ_{N(X)} ∣ ϕ_{N(X × K_2)}` on the Kronecker double cover (lines 477–506) | `Papers/arxiv_2309_15841/DoubleCoverAndExamples.lean` | `edgeAdjacencyMatrix_submatrix_hortonDoubleCoverDartEquiv`, `charpoly_edgeLaplacianMatrix_bipartiteDoubleCover`, `charpoly_edgeLaplacianMatrix_dvd_bipartiteDoubleCover`, `charpoly_edgeLaplacianMatrix_tensorProd_completeGraph_two`, `charpoly_edgeLaplacianMatrix_dvd_tensorProd_completeGraph_two` |
