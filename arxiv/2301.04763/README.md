# Behaviors of pairs of dimensions and depths of edge ideals (`arXiv:2301.04763v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Behaviors of pairs of dimensions and depths of edge ideals*
- **Author(s)**: Akihiro Higashitani, Akane Kanno, Ryota Ueji
- **Copyright**: Copyright © 2023 Akihiro Higashitani, Akane Kanno, Ryota Ueji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.04763 (`arXiv:2301.04763v2`); DOI: https://doi.org/10.1080/00927872.2023.2186698; *Communications in Algebra*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and remarks in `main.tex` (`arXiv:2301.04763v2`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a field `k` and a finite simple graph `G` on `Fin n`, let `G.EdgeRing k` denote the quotient of the polynomial ring `MvPolynomial (Fin n) k` by the quadratic monomial edge ideal `G.edgeIdeal k`. The paper investigates the set of pairs `(depth, dim)` of `G.EdgeRing k` over connected simple graphs (`graphDepthDim k n`) and connected chordal simple graphs (`chordalGraphDepthDim k n`), comparing both against the explicit integer lattice region

$$C^*(n) = \left\{(a, b) \in \mathbb{Z}^2 : 1 \le a \le b \le n - 1,\; a \le b + 1 - \left\lceil \frac{b}{n - b} \right\rceil\right\}.$$

Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the cited foundational prerequisites (Auslander–Buchsbaum for edge rings, Gitler–Valencia's Cohen–Macaulay bound $2\alpha(G) \le |V(G)|$, Kimura's strongly disjoint bouquet lower bound, Kimura's chordal minimal-vertex-cover characterization of projective dimension, Dirac's perfect elimination ordering characterization of chordal graphs, and the Hibi–Kanno–Kimura–Matsuda–Van Tuyl family realization for $a + b > n$). Two statement discrepancies in `arXiv:2301.04763v2`—Example 3.5 (`main.tex` lines 676–677, listing $(6, 6) \in C^*(11)$ and $(8, 9) \in C^*(12)$) and the literal equality at $v_n$ in Lemma 4.2(2) (`main.tex` lines 749–750, refuted on $P_4$ by `Papers.arxiv_2301_04763.exists_connected_isChordal_isPerfectElimination_edgeRingDepth_ne_min`)—together with the explicit `2 ≤ n` boundary guard in Theorem 1.3, Corollary 1.4, and Proposition 3.1 are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`; all downstream main theorems (including Theorem 1.5) hold unconditionally without any omitted dependents.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 ($\mathrm{Graph}_{\mathrm{depth},\dim}(n)$, $\mathrm{Graph}_{\mathrm{depth},\dim}^{\mathrm{chordal}}(n)$, $C^*(n)$) | `Papers/arxiv_2301_04763/Defs.lean` | `graphDepthDim`, `chordalGraphDepthDim`, `cStar`, `chordalGraphDepthDim_subset_graphDepthDim` |
| Theorem 1.1 | `Papers/arxiv_2301_04763/MainTheorems.lean` | `cStar_subset_graphDepthDim` |
| Theorem 1.3 | `Papers/arxiv_2301_04763/LargeIndep.lean` | `mem_cStar_of_mem_graphDepthDim_of_sub_three_le` |
| Corollary 1.4 | `Papers/arxiv_2301_04763/MainTheorems.lean` | `cStar_eq_graphDepthDim_of_two_le_of_le_twelve`, `cStar_eq_graphDepthDim_zero`, `not_cStar_eq_graphDepthDim_one` |
| Theorem 1.5 | `Papers/arxiv_2301_04763/MainTheorems.lean` | `cStar_eq_chordalGraphDepthDim`, `witness_nondegenerate_rat` |
| Section 2.1–2.3 ($\dim G$, $\mathrm{depth}\, G$, $\mathrm{pdim}\, G$, Theorems 2.1 & 2.2, bouquets, Auslander–Buchsbaum) | `Papers/arxiv_2301_04763/LargeIndep.lean`, `Papers/arxiv_2301_04763/ChordalBound.lean` | `mem_graphDepthDim_iff_edgeRing`, `sSup_ncard_stronglyDisjointBouquetFlowers_le_edgeRingProjDim`, `IsChordal.edgeRingProjDim_eq_sSup_bouquetFlowers_and_isMinimalVertexCover` |
| Section 2.4 ($C^-(n)$, Remarks 2.3 & 2.4) | `Papers/arxiv_2301_04763/Defs.lean`, `Papers/arxiv_2301_04763/LargeIndep.lean` | `cMinus`, `cMinus_subset_cStar`, `mem_cMinus_of_add_le`, `eq_one_of_sub_one_mem_graphDepthDim` |
| Proposition 3.1 | `Papers/arxiv_2301_04763/LargeIndep.lean` | `mem_cStar_of_diag_mem_graphDepthDim` |
| Proposition 3.2 | `Papers/arxiv_2301_04763/LargeIndep.lean` | `sub_two_notMem_graphDepthDim_of_notMem_cStar` |
| Proposition 3.3 | `Papers/arxiv_2301_04763/LargeIndep.lean` | `sub_three_notMem_graphDepthDim_of_notMem_cStar` |
| Remark 3.4 & Example 3.5 | `Papers/arxiv_2301_04763/Defs.lean`, `Papers/arxiv_2301_04763/MainTheorems.lean` | `cPrime_eq_empty_of_le_six`–`cPrime_thirteen`, `graphDepthDim_thirteen_eq_cases`, `cStar_eq_cMinus_of_small`, `cStar_nine`, `cStar_eleven`, `cStar_twelve` |
| Section 4.1 ($C^*(n) \subset \mathrm{Graph}_{\mathrm{depth},\dim}^{\mathrm{chordal}}(n)$, Proposition 4.1) | `Papers/arxiv_2301_04763/Realizability.lean` | `lowSumChordalGraph`, `mem_chordalGraphDepthDim_of_add_le`, `hkkmvGraph`, `mem_chordalGraphDepthDim_of_mem_cStar_of_lt_add`, `cStar_subset_chordalGraphDepthDim` |
| Section 4.2 ($\mathrm{Graph}_{\mathrm{depth},\dim}^{\mathrm{chordal}}(n) \subset C^*(n)$, Lemma 4.2) | `Papers/arxiv_2301_04763/ChordalBound.lean` | `IsPerfectElimination.min_le_edgeRingDepth_and_le_deleteClosedNbr_add_one`, `IsPerfectElimination.edgeRingDepth_eq_min_of_adj_zero`, `exists_connected_isChordal_isPerfectElimination_edgeRingDepth_ne_min`, `IsChordal.edgeRingDim_le_mul_of_forall_exists_adj`, `chordalGraphDepthDim_subset_cStar` |

## Formalization Notes

All line references below refer to `main.tex` (`arXiv:2301.04763v2`).

### 1. Explicit `2 ≤ n` Boundary Guard in Theorem 1.3, Corollary 1.4, and Proposition 3.1

In the paper, $n \ge 2$ is a standing convention when comparing $\mathrm{Graph}_{\mathrm{depth},\dim}(n)$ against $C^*(n)$ (matching Theorems 1.1 and 1.5 and the $2 \le n \le 12$ case split in the proof of Corollary 1.4). At $n = 1$, the single-vertex connected graph $K_1$ has $\mathrm{depth}\, K_1 = \dim K_1 = 1$, so $\mathrm{Graph}_{\mathrm{depth},\dim}(1) = \{(1, 1)\}$, whereas $C^*(1) = \emptyset$ because $1 \le b \le n - 1 = 0$ is unsatisfiable. Accordingly, the formalization makes the `2 ≤ n` guard explicit in three statements where `n = 1` would otherwise be a degenerate exception:

- **Theorem 1.3** (`Papers.arxiv_2301_04763.mem_cStar_of_mem_graphDepthDim_of_sub_three_le`): includes `hn : 2 ≤ n`, since at `n = 1` the pair `(1, 1) ∈ graphDepthDim k 1` satisfies `1 ≥ 1 - 3` while `(1, 1) ∉ cStar 1`.
- **Corollary 1.4** (`Papers.arxiv_2301_04763.cStar_eq_graphDepthDim_of_two_le_of_le_twelve`): includes `hn2 : 2 ≤ n` alongside `hn12 : n ≤ 12`. The degenerate vertex counts `n = 0` and `n = 1` are formalized explicitly as `Papers.arxiv_2301_04763.cStar_eq_graphDepthDim_zero` (`cStar 0 = ∅ = graphDepthDim k 0`) and `Papers.arxiv_2301_04763.not_cStar_eq_graphDepthDim_one` (`cStar 1 ≠ graphDepthDim k 1`).
- **Proposition 3.1** (`Papers.arxiv_2301_04763.mem_cStar_of_diag_mem_graphDepthDim`): includes `hn : 2 ≤ n`, since at `n = 1` the diagonal pair `(1, 1)` lies in `graphDepthDim k 1` while `cStar 1 = ∅`.

### 2. Example 3.5 (`main.tex` lines 676–677)

- **Source statement (`arXiv:2301.04763v2`, Example 3.5, lines 676–677)**:
  $$C^*(11) = C^-(11) \cup \{(6, 6), (6, 7), (6, 8)\}, \qquad C^*(12) = C^-(12) \cup \{(7, 8), (7, 9), (8, 9)\}.$$
- **Note**:
  Under the definition of $C^*(n)$ in `main.tex` line 156,
  $$C^*(n) = \left\{(a, b) \in \mathbb{Z}^2 : 1 \le a \le b \le n - 1,\; a \le b + 1 - \left\lceil\frac{b}{n - b}\right\rceil\right\},$$
  neither $(6, 6) \in C^*(11)$ nor $(8, 9) \in C^*(12)$ holds:
  1. For $(a, b) = (6, 6)$ at $n = 11$, $b + 1 - \lceil 6 / (11 - 6) \rceil = 7 - 2 = 5 < 6$ (and by Proposition 3.1, any diagonal pair $(b, b) \in C^*(n)$ satisfies $2b \le n$).
  2. For $(a, b) = (8, 9)$ at $n = 12$, $b + 1 - \lceil 9 / (12 - 9) \rceil = 10 - 3 = 7 < 8$ (consistent with `main.tex` line 653, which lists $(8, 9) \in C'(12)$).
- **Formal disproofs and adjusted statements (`Papers/arxiv_2301_04763/Defs.lean`)**:
  - Disproofs: `Papers.arxiv_2301_04763.six_six_notMem_cStar_eleven`, `Papers.arxiv_2301_04763.cStar_eleven_ne_cMinus_union_with_six_six`, `Papers.arxiv_2301_04763.eight_nine_notMem_cStar_twelve`, and `Papers.arxiv_2301_04763.cStar_twelve_ne_cMinus_union_with_eight_nine`.
  - Adjusted formulations:
    - `Papers.arxiv_2301_04763.cStar_eleven`: $C^*(11) = C^-(11) \cup \{(6, 7), (6, 8)\}$.
    - `Papers.arxiv_2301_04763.cStar_twelve`: $C^*(12) = C^-(12) \cup \{(7, 8), (7, 9)\}$.

### 3. Lemma 4.2(2) and Section 4.2 (`main.tex` lines 749–808)

- **Source statement (`arXiv:2301.04763v2`, Lemma 4.2(2), lines 749–750)**:
  For a chordal graph $G$ and a perfect elimination ordering $v_n, \ldots, v_1$ of $G$,
  $$\mathrm{depth}\, G = \min\{\mathrm{depth}(G \setminus N[v_n]) + 1, \mathrm{depth}(G \setminus v_n)\}.$$
- **Note**:
  In the proof (`main.tex` lines 768–772), when $v_n \in C$ for a minimal vertex cover $C$ of $G$ attaining $|C| = \mathrm{pdim}\, G$, the reduced vertex cover $C' = C \setminus \{v_n\}$ of $G \setminus v_n$ need not attain $\mathrm{pdim}(G \setminus v_n)$. On the connected chordal 4-path $P_4$ (`0 — 1 — 2 — 3`) with perfect elimination ordering $v_4 = 0, v_3 = 1, v_2 = 2, v_1 = 3$:
  - $C = \{0, 2\}$ is a minimal vertex cover of $P_4$ of maximum size $\mathrm{pdim}(P_4) = 2$, so $\mathrm{depth}(P_4) = 4 - 2 = 2$.
  - However, $C \setminus \{0\} = \{2\}$ has size $1 < 2 = \mathrm{pdim}(P_4 \setminus 0)$ (attained by $\{1, 3\}$ on the path $1 — 2 — 3$), so $\mathrm{depth}(P_4 \setminus 0) = 3 - 2 = 1$, while $P_4 \setminus N[0] \cong K_2$ has $\mathrm{depth}(P_4 \setminus N[0]) = 1$.
  - Thus $\mathrm{depth}(P_4) = 2 \ne 1 = \min\{\mathrm{depth}(P_4 \setminus N[0]) + 1, \mathrm{depth}(P_4 \setminus 0)\}$.
- **Formal disproof and adjusted statements (`Papers/arxiv_2301_04763/ChordalBound.lean`)**:
  - Disproof on a connected chordal graph with a verified perfect elimination ordering: `Papers.arxiv_2301_04763.exists_connected_isChordal_isPerfectElimination_edgeRingDepth_ne_min`.
  - Adjusted formulations:
    - Two-sided inequality at the initial simplicial vertex $v_n = \sigma(0)$ (`Papers.arxiv_2301_04763.IsPerfectElimination.min_le_edgeRingDepth_and_le_deleteClosedNbr_add_one`):
      $$\min\{\mathrm{depth}(G \setminus N[v_n]) + 1, \mathrm{depth}(G \setminus v_n)\} \le \mathrm{depth}\, G \le \mathrm{depth}(G \setminus N[v_n]) + 1.$$
    - Exact equality at any neighbor $w$ of $v_n$ (`Papers.arxiv_2301_04763.IsPerfectElimination.edgeRingDepth_eq_min_of_adj_zero`):
      $$\mathrm{depth}\, G = \min\{\mathrm{depth}(G \setminus N[w]) + 1, \mathrm{depth}(G \setminus w)\}.$$
    - Note for Section 4.2 (`main.tex` lines 797–808): because $v = v_n$ is simplicial, Lemma 4.2(1) always gives $\dim G = \dim(G \setminus N[v]) + 1$ (`Papers.arxiv_2301_04763.IsSimplicial.edgeRingDim_eq_deleteClosedNbr_add_one`), so the $b = b'$ branch is never needed and Section 4.2 uses only the valid upper bound $\mathrm{depth}\, G \le \mathrm{depth}(G \setminus N[v_n]) + 1$. Furthermore, deleting $N[v]$ from a connected chordal graph can leave isolated vertices, so `Papers.arxiv_2301_04763.IsChordal.edgeRingDim_le_mul_of_forall_exists_adj` decomposes $G \setminus N[v]$ into its isolated vertices and isolation-free chordal core to establish Theorem 1.5 unconditionally for all $n \ge 2$.
