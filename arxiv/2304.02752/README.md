# Dense Clusters in Hypergraphs (`arXiv:2304.02752`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuly Billig, *"Dense clusters in hypergraphs"* (`arXiv:2304.02752v2`, 2023-05-07).

## Formalization Notes

Source checked: Yuly Billig, *"Dense clusters in hypergraphs"* (`arXiv:2304.02752v2`, 2023-05-07; `main.tex`).

### 1. Remark 3.2 (Section 3 Extraction Remark)

#### Note

Remark 3.2 (following Proposition 3.1) states that if $A$ is any optimal support matrix for $H$ minimizing $s_{\max}(A)$, then defining

$$V' = \{ v_j \in V \mid s_j(A) = s_{\max}(A) \}, \qquad E' = \{ e_i \in E \mid \exists v_j \in V',\; a_{ij} \neq 0 \}$$

produces a subhypergraph $H' = (V', E')$ of $H$ of maximum density.

Without additional hypotheses on $A$, this assertion does not hold, even for connected hypergraphs satisfying every standing assumption of the paper (positive vertex and hyperedge weights, every vertex belonging to at least one hyperedge, every hyperedge having nonempty support) as well as pairwise distinct hyperedge supports and unit weights $w_j = u_i = 1$. An optimal support matrix need not satisfy the strict column-sum separation of a block-decomposed spectral support matrix: a vertex $v_j$ outside the unique densest subhypergraph $H^*$ can still attain column sum $s_j(A) = s_{\max}(A)$ via positive entries $a_{ij} > 0$ on a hyperedge $e_i$ that also contains vertices with strictly smaller column sum. Consequently, $E'$ can include $e_i$ without $V'$ containing all of $\mathrm{supp}(e_i)$, so $(V', E')$ fails to be a subhypergraph and its ratio $\mathrm{wt}(E') / \mathrm{wt}(V')$ can strictly exceed $s_{\max}(A)$.

#### Verified Lean counterexamples

Both counterexamples are formalized in `Papers/arxiv_2304_02752/Witnesses.lean`:

1. **Weighted simple-support counterexample** (`WeightedHypergraph.remarkCounterexampleWeighted`, `WeightedHypergraph.remarkCounterexampleWeightedA`, `WeightedHypergraph.remarkCounterexampleWeighted_spec`):
   - Vertices $V = \{0, 1, 2\}$ with weights $w = (1, 1, 1)$; hyperedges $e_0 = \{0\}$ (weight $2$) and $e_1 = \{0, 1, 2\}$ (weight $3$).
   - Optimal support matrix $A = \begin{pmatrix} 2 & 0 & 0 \\ 0 & 2 & 1 \end{pmatrix}$ has column sums $s = (2, 2, 1)$ and achieves $\min_{B \in \mathcal{S}(H)} s_{\max}(B) = 2 = \alpha(\{0\}, \{e_0\})$.
   - The Remark's construction gives $V' = \{0, 1\}$ and $E' = \{e_0, e_1\}$, which is not a subhypergraph because $2 \in \mathrm{supp}(e_1) \setminus V'$, and satisfies $\mathrm{wt}(E')/\mathrm{wt}(V') = 5/2 > 2 = s_{\max}(A)$.

2. **Unweighted simple-support counterexample** (`WeightedHypergraph.remarkCounterexampleUnweighted`, `WeightedHypergraph.remarkCounterexampleUnweightedA`, `WeightedHypergraph.remarkCounterexampleUnweighted_spec`):
   - Unit weights $w_j = 1$, $u_i = 1$ on $V = \{0, 1, 2, 3\}$ with five distinct hyperedges $e_0 = \{0, 1\}$, $e_1 = \{0\}$, $e_2 = \{1\}$, $e_3 = \{0, 2, 3\}$, $e_4 = \{1, 2, 3\}$.
   - Optimal support matrix $A$ with rows $(1/2, 1/2, 0, 0)$, $(1, 0, 0, 0)$, $(0, 1, 0, 0)$, $(0, 0, 1, 0)$, $(0, 0, 1/2, 1/2)$ has column sums $(3/2, 3/2, 3/2, 1/2)$, attaining the minimum $s_{\max}(A) = 3/2 = \alpha(\{0, 1\}, \{e_0, e_1, e_2\})$.
   - The Remark yields $V' = \{0, 1, 2\}$ and $E' = \{e_0, e_1, e_2, e_3, e_4\}$, which is not a subhypergraph (since $3 \in \mathrm{supp}(e_3) \setminus V'$) and has $|E'|/|V'| = 5/3 > 3/2 = s_{\max}(A)$.

#### Amended statements

- **Restricted vertex support** (`WeightedHypergraph.maxColSumVerts_subhypergraph_of_subset` in `Papers/arxiv_2304_02752/Witnesses.lean`): If $(V^*, E^*)$ is a nonempty-vertex subhypergraph attaining $\alpha(V^*, E^*) = s_{\max}(A)$ and no vertex outside $V^*$ attains $s_{\max}(A)$ (for instance, for a block-decomposed optimal support matrix as in Theorem 4.5), then $(V', E')$ coincides identically with $(V^*, E^*)$ and is a maximum-density subhypergraph.
- **Alternating-closure extraction** (`WeightedHypergraph.pairAlpha_eq_sMax_of_closed_block` in `Papers/arxiv_2304_02752/Witnesses.lean` and `WeightedHypergraph.isSubhypergraphPair_extract` in `Papers/arxiv_2304_02752/Algorithm.lean`): Iterating edge inclusion from nonzero entries in $A$ together with full hyperedge support closure (Section 7 Step 3) always produces a valid subhypergraph, and attains density $s_{\max}(A)$ once closed on vertices with column sum $s_{\max}(A)$.

### 2. Standing Assumptions and Nonempty-Subset Conventions (Lemma 2.3 and Lemma 4.2)

- **Lemma 2.3(c) nonempty hyperedge supports** (`WeightedHypergraph.dual_pairAlpha_le_inv_of_forall_le`, `WeightedHypergraph.dual_restrict_alpha_le_inv_of_forall_le` in `Papers/arxiv_2304_02752/WeightedHypergraph.lean`): The dual upper bound requires every hyperedge of $H$ to have nonempty support (`∀ e ∈ H.edges, (H.inc e).Nonempty`). In `main.tex`, this standing assumption (*"each vertex belongs to some hyperedge, and each hyperedge has a non-empty support"*) is introduced five lines after the proof of Lemma 2.3. Sharpness of this hypothesis is verified by `WeightedHypergraph.emptySupport_dual_sharpness_spec` in `Papers/arxiv_2304_02752/Witnesses.lean`.
- **Nonempty-subset conventions in Lemma 2.3(b) and Lemma 4.2**:
  - In Lemma 2.3(b) (`WeightedHypergraph.alpha_eq_weighted_avg`, `WeightedHypergraph.alpha_eq_weighted_avg_restrict`), a proper subgraph $H' = (V', E')$ is formalized with both `V'.Nonempty` and `(H.verts \ V').Nonempty` so that the density denominators $\mathrm{wt}(V')$ and $\mathrm{wt}(V'')$ are positive.
  - In Lemma 4.2 (`WeightedHypergraph.pairAlpha_inter_eq_of_le` in `Papers/arxiv_2304_02752/SpectralDecomposition.lean`), the density-ratio conclusion $\alpha(H_1 \cap H_2) = \alpha$ assumes `(V₁ ∩ V₂).Nonempty`, while `WeightedHypergraph.wtE_union_inter_eq_of_le` provides the unconditional weight-balance identity and `WeightedHypergraph.pairAlpha_union_eq_of_le` covers the union.

## Source & Attribution

- **Title**: *Dense clusters in hypergraphs*
- **Author(s)**: Yuly Billig
- **Copyright**: Copyright © 2023 Yuly Billig (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.02752 (`arXiv:2304.02752v2`, submitted 2023-04-05, updated 2023-05-07); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, algorithmic steps, and the worked numerical example in Sections 1–7 of `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s:

- **Weighted and unweighted hypergraphs**: Built directly on finite edge-indexed multi-hypergraphs `MultiHypergraph V E` (`WeightedHypergraph.ofMultiHypergraph` for unit weights, `WeightedHypergraph.dual` for transpose duality), with real support matrices `Matrix H.edges H.verts ℝ` and Euclidean `L²` operator norms `‖(scaledSupportMatrix H A)ᵀ * scaledSupportMatrix H A‖`.
- **Main results proved**:
  - Subhypergraph–quotient complement and duality equivalences, weighted-average density identity, dual density inversion, and support-matrix upper bound $\alpha(H') \le s_{\max}(A)$ (Section 2).
  - Hu–Wu–Chan linear-programming equivalence, Farkas-based support-matrix existence, minimax theorem $\max_{H' \subset H} \alpha(H') = \min_{A \in \mathcal{S}(H)} s_{\max}(A)$, and block decomposition (Sections 2–3).
  - Boolean lattice closure of maximum-density subhypergraphs, unique maximal densest subhypergraph, inductive spectral decomposition, block-decomposed spectral column-sum matrix existence, spectral-norm minimax $\max_{H' \subset H} \alpha(H') = \min_{A \in \mathcal{S}(H)} \|\widetilde{A}^T \widetilde{A}\|$, and distributive lattice of equal-density subhypergraphs `MaxDensitySubhypergraph` (Sections 1 & 4).
  - Recovery of the spectral decomposition from an optimal block-column-sum matrix and spectral decomposition duality under $H \mapsto H^*$ with inverted factor densities (Sections 1 & 5).
  - Unweighted support-matrix minimax theorem, minimal exterior covers, Dulmage–Mendelsohn partition $(V^+, V^0, V^-; E^+, E^0, E^-)$, subgraph closures, and exact coincidence with spectral unions in regimes $\alpha > 1$, $\alpha = 1$, and $\alpha < 1$ (Sections 1 & 6).
  - Iterative support-matrix algorithm: Step 0 degree/weight initialization, Step 1 Row Equalization via the champagne-glass pouring model (`sMax_rowEqualize_le`), Step 2 iterated row sweeps, Step 3 alternating-closure extraction, unweighted $1/(d|V|)$ optimality gap certificate, and the six-column numerical example (Section 7).
- **Open problems & notes**:
  - The Section 1 open question (*"What are the vertices of the simplex of optimal support matrices?"*) and the conjectured $O(\log n)$ / $\log |E|$ expected convergence rate of the algorithm are non-theorem open questions in the source paper and are not formalized.
  - A discrepancy in Remark 3.2 (Section 3 extraction remark) is refuted by compiling weighted and unweighted counterexamples and paired with sharp amended theorems in `## Formalization Notes`.
  - In Section 7, individual Row Equalization steps and row sweeps are proved to satisfy weak decrease (`sMax_rowEqualize_le`, `sMax_sweepIter_le`), and `step1_non_strict_decrease_spec` exhibits a non-optimal matrix where equalizing a row strictly modifies the matrix while leaving $s_{\max}$ unchanged.

## Module Structure & Source Correspondence

| Module | Paper Section(s) | Key Declarations |
|:--- |:--- |:--- |
| [WeightedHypergraph.lean](Papers/arxiv_2304_02752/WeightedHypergraph.lean) | Section 2 | `WeightedHypergraph`, `ofMultiHypergraph`, `dual`, `IsStanding`, `IsSubhypergraphPair`, `IsQuotientPair`, `restrict`, `alpha`, `pairAlpha`, `alpha_dual`, `alpha_eq_weighted_avg`, `dual_pairAlpha_le_inv_of_forall_le`, `IsSupportMatrix`, `colSum`, `sMax`, `pairAlpha_le_sMax_of_isSupportMatrix`, `exists_isSupportMatrix` |
| [MinimaxLP.lean](Papers/arxiv_2304_02752/MinimaxLP.lean) | Section 2 (Theorem 2.6), Section 3 | `subhypergraphPairs`, `maxSubhypergraphAlpha`, `sum_eWeight_mul_le_of_le_inc`, `IsLPFeasible`, `isGreatest_lpObjective_maxSubhypergraphAlpha`, `exists_isSupportMatrix_colSum_eq`, `exists_isSupportMatrix_colSum_le`, `exists_isSupportMatrix_sMax_eq_maxSubhypergraphAlpha`, `isLeast_sMax_maxSubhypergraphAlpha`, `sInf_sMax_eq_maxSubhypergraphAlpha`, `IsSupportMatrix.block_decomposition_of_colSum_eq` |
| [SpectralDecomposition.lean](Papers/arxiv_2304_02752/SpectralDecomposition.lean) | Section 1 (Theorem 1.2), Section 4 | `wtE_union_inter_eq_of_le`, `pairAlpha_union_eq_of_le`, `maxDensestVerts`, `maxDensestEdges`, `existsUnique_maximal_pairAlpha_eq_maxSubhypergraphAlpha`, `spectralDecomposition`, `IsSpectralDecomposition`, `exists_isSupportMatrix_spectral_colSum`, `scaledSupportMatrix`, `isLeast_l2_opNorm_scaled_maxSubhypergraphAlpha`, `sInf_l2_opNorm_scaled_eq_maxSubhypergraphAlpha`, `sInf_l2_opNorm_transpose_mul_self_eq_maxSubhypergraphAlpha`, `MaxDensitySubhypergraph` |
| [Duality.lean](Papers/arxiv_2304_02752/Duality.lean) | Section 1 (Theorem 1.4), Section 5 | `ofMultiHypergraph_dual`, `isSpectralDecomposition_of_partition_colSum`, `eq_spectralDecomposition_of_partition_colSum`, `dualSupportMatrix`, `isSupportMatrix_dualSupportMatrix`, `colSum_dualSupportMatrix`, `spectralDecomposition_dual`, `spectralDecomposition_dual_densities`, `spectralDecomposition_dual_ofMultiHypergraph` |
| [DulmageMendelsohn.lean](Papers/arxiv_2304_02752/DulmageMendelsohn.lean) | Section 1 (Theorems 1.3, 1.5), Section 6 | `isSupportMatrix_ofMultiHypergraph_iff`, `sInf_sMax_ofMultiHypergraph_eq_maxSubhypergraphAlpha`, `IsExteriorCover`, `IsMinimalExteriorCover`, `minimalExteriorCovers`, `dmPosVerts`, `dmZeroVerts`, `dmNegVerts`, `dmPosEdges`, `dmZeroEdges`, `dmNegEdges`, `isSubhypergraphPair_dmPos`, `isSubhypergraphPair_dmPos_union_dmZero`, `dulmageMendelsohn_eq_spectralDecomposition` |
| [Algorithm.lean](Papers/arxiv_2304_02752/Algorithm.lean) | Section 7 | `initSupportMatrix`, `isSupportMatrix_initSupportMatrix`, `pouredVolume`, `equalizeLevel`, `rowEqualize`, `isSupportMatrix_rowEqualize`, `colSum_rowEqualize_eq_of_ne_zero`, `equalizeLevel_le_colSum_rowEqualize_of_eq_zero`, `sMax_rowEqualize_le`, `sweepRows`, `sweepIter`, `extractVerts`, `extractEdges`, `isSubhypergraphPair_extract`, `unweighted_optimality_certificate`, `section7Example_spec` |
| [Witnesses.lean](Papers/arxiv_2304_02752/Witnesses.lean) | Sections 2–7 | `maxColSumVerts_subhypergraph_of_subset`, `pairAlpha_eq_sMax_of_closed_block`, `workedExample_spec`, `remarkCounterexampleWeighted_spec`, `remarkCounterexampleUnweighted_spec`, `step1_non_strict_decrease_spec`, `emptySupport_dual_sharpness_spec`, `twoLevelWeightedWitness_spec`, `threeLevelUnweightedWitness_spec` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2304_02752
lake exe axioms --module Papers.arxiv_2304_02752
```
