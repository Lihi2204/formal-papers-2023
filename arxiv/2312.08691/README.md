# Matrices with Simple Symmetric Digraphs and Their Group Inverses

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Raju Nandi, *"Matrices with simple symmetric digraphs and their group inverses"* (`arXiv:2312.08691`).

## Formalization Notes

Two minor edge-case omissions appear in Section 2 of Raju Nandi, *"Matrices with simple symmetric digraphs and their group inverses"* (`arXiv:2312.08691`):

### 1. Remark 2.2 (Matching Cardinality and Pendant-Adjacent Case at $n = 2$)

- **Source location**: `arXiv:2312.08691`, Section 2, Remark 2.2, lines 351–353 of `main.tex`:
  > *"Let $D\in \mathcal{D}$ have $k$ non-pendant vertices. Then, the number of 2-cycles in a maximum matching is always $k$."*
  (And Proposition 2.3 / Remark 2.2 rely on pendant cycles having one pendant and one non-pendant endpoint.)
- **Note**: The digraph $K_2$ (2 vertices with a single 2-cycle between them, realized by `k2Matrix = !![0, (1 : ℝ); 1, 0]`) is strongly connected and belongs to $\mathcal{D}$ (vacuously, since both vertices are pendant, so there are $k = 0$ non-pendant vertices). However, its unique maximum matching has cardinality $1 \neq 0$, and both endpoints of its unique 2-cycle are pendant.
- **Lean counterexample**: `Papers.arxiv_2312_08691.erratum_remark22_k2Matrix` in `Papers/arxiv_2312_08691/Examples.lean`.
- **Formalized statement**: Assuming $n \ge 3$ (so a strongly connected digraph in $\mathcal{D}$ has no edge between two pendant vertices), every maximum matching has cardinality exactly $k$ (`IsClassD.card_maxMatching_eq_card_nonPendant`), and the main results (Theorems 1.3, 1.4, and 1.5, Corollary 3.4, Proposition 3.5) all remain valid for $n = 2$ by handling $K_2$ separately.

### 2. Remark 2.6(i) (Single-Pendant Neighbor Intersection at $s = 0$)

- **Source location**: `arXiv:2312.08691`, Section 2, Remark 2.6, part (i), lines 421–425 of `main.tex`:
  > *"Let $\{i_1,i_2,\ldots ,i_{s+1}\}$ be a set of all pendant vertices with a common neighbour $q$. Then, (i) $\mathbb{M}=\cup _{m=1}^{s+1}\mathbb{M}(i_m)$ and $\cap _{m=1}^{s+1}\mathbb{M}(i_m)=\phi$."*
- **Note**: When $q$ has a unique pendant neighbor (i.e. $s = 0$, so the set is $\{i_1\}$ — as occurs whenever $D$ is a corona digraph or at vertices $2$ and $4$ of Example 1.2 / $D_1$), the intersection over $m \in \{1, \dots, s+1\}$ reduces to $\mathbb{M}(i_1) = \mathbb{M}$, which is non-empty whenever $\mathbb{M} \neq \emptyset$.
- **Lean counterexample**: `Papers.arxiv_2312_08691.erratum_remark26_single_pendant` in `Papers/arxiv_2312_08691/Examples.lean`, verified on the 4-vertex corona matrix `coronaFourMatrix`.
- **Formalized statement**: The sets $\mathbb{M}(i_m)$ are pairwise disjoint for distinct pendant neighbors $i_m \neq i_t$ (`IsSimpleSymmetric.disjoint_matchedMaxMatchings_of_ne`), which is equivalent to $\bigcap_{m=1}^{s+1} \mathbb{M}(i_m) = \emptyset$ precisely when $s \ge 1$ (at least two pendant neighbors).

## Source & Attribution

- **Title**: *Matrices with simple symmetric digraphs and their group inverses*
- **Author(s)**: Raju Nandi
- **Copyright**: Copyright © 2025 Raju Nandi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.08691 (`arXiv:2312.08691v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all definitions, lemmas, propositions, corollaries, theorems, and concrete matrix/digraph examples from Sections 1–3 of `arXiv:2312.08691` (including Theorem 1.3 recalled in the introduction from Nandi–Sivakumar 2022 as the specialization of Theorem 1.4 to tree digraphs). All main results are proved over general commutative rings (combinatorial/matrix identities) and arbitrary fields (group inverses), strictly generalizing the preprint's $\mathbb{R}$-matrix hypotheses, and Proposition 3.5(ii) is proved for arbitrary finite corona digraphs without requiring strong connectivity or an extra $\Delta_A \neq 0$ hypothesis.

## Module Structure & Source Correspondence

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_2312_08691.Defs` | Sec. 1–3 definitions ($D(A)$, $\mathcal{D}$, $\delta(F)$, $\overline{F}$, $\mathbb{M}$, perfect matchings, $\Delta_A$, $C_m(i,j)$, $\beta_{ij}$, $\mu_{ij}$, star-tree, corona) | `matrixDigraph`, `IsSimpleSymmetric`, `IsPendant`, `IsNonPendant`, `IsClassD`, `digraphBoundary`, `digraphClosure`, `IsPerfectMatching`, `maxMatchings`, `deltaMatrix`, `IsCycleChain`, `IsAlternatingChain`, `betaEntry`, `muEntry`, `IsStarTreeDigraph`, `IsCoronaDigraph` |
| `Papers.arxiv_2312_08691.AlternatingChains` | Sec. 2: Prop. 2.1, Remark 2.2 (repaired for $n \ge 3$), Prop. 2.3, Remark 2.6 (repaired for $s \ge 1$), $\Delta_A$ product formula | `IsClassD.not_mem_of_isNonPendantCycle`, `IsClassD.card_maxMatching_eq_card_nonPendant`, `IsClassD.length_le_four_of_isAlternatingChain`, `IsClassD.eq_of_isAlternatingChain`, `IsClassD.deltaMatrix_eq_prod_alphaCoeff` |
| `Papers.arxiv_2312_08691.GroupInverse` | Sec. 1–3: Prop. 2.5, Lemma 2.7, Cor. 2.8, Remark 2.9, Lemma 2.10, Lemma 2.11, Theorem 1.4, Cor. 3.2 | `graphicalNumeratorMatrix`, `IsClassD.mul_graphicalNumeratorMatrix_comm`, `IsClassD.mul_graphicalNumeratorMatrix_apply`, `IsClassD.mul_graphicalNumeratorMatrix_ne_zero_only_pendant_common_neighbor`, `IsClassD.mul_graphicalNumeratorMatrix_mul`, `IsClassD.graphicalNumeratorMatrix_mul_graphicalNumeratorMatrix`, `IsClassD.isGroupInvertible_iff_deltaMatrix_ne_zero`, `IsClassD.drazinInverse_eq_deltaMatrix_inv_smul`, `IsClassD.mul_drazinInverse_apply`, `IsClassD.drazinInverse_ne_zero_of_isMaximallyMatchable` |
| `Papers.arxiv_2312_08691.Classification` | Sec. 1 & 3: Theorem 1.3, Cor. 3.4, Prop. 3.5, Theorem 1.5 | `IsClassD.drazinInverse_ne_zero_iff_isMaximallyMatchable`, `IsClassD.isSimpleSymmetric_matrixDigraph_drazinInverse`, `IsTreeDigraph.drazinInverse_eq_deltaMatrix_inv_smul`, `IsStarTreeDigraph.matrixDigraph_drazinInverse`, `isCoronaDigraph_toDigraph_corona`, `IsCoronaDigraph.deltaMatrix_ne_zero`, `IsCoronaDigraph.matrixDigraph_drazinInverse`, `IsClassD.matrixDigraph_drazinInverse_isClassD_iff` |
| `Papers.arxiv_2312_08691.Examples` | Examples 1.2, 2.12, 3.1, 3.3, Remark 2.4, non-vacuity benchmarks, and formalization notes counterexamples | `isClassD_example12D1`, `not_isClassD_example12D2`, `example212_values`, `remark24_multiple_cycleChains`, `example31A_witness`, `example31B_witness`, `example31B_tree_witness`, `example33_witness`, `coronaFourMatrix_witness`, `disconnectedCoronaMatrix_witness`, `erratum_remark22_k2Matrix`, `erratum_remark26_single_pendant` |
| `Papers.arxiv_2312_08691` | Root umbrella | Re-exports all modules |

## Related Documentation

- `## Formalization Notes` — Two edge-case discrepancies in Remarks 2.2 and 2.6 of the preprint, with amended statements and machine-checked Lean counterexamples.
