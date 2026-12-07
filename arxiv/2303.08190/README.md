# Formalization of *The $i$-Graphs of Paths and Cycles* (`arXiv:2303.08190`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The $i$-Graphs of Paths and Cycles*
- **Author(s)**: R. C. Brewster, C. M. Mynhardt, L. E. Teshima
- **Copyright**: Copyright © 2023 R. C. Brewster, C. M. Mynhardt, L. E. Teshima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.08190 (`arXiv:2303.08190v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, observations, theorems, and concrete diagram
verifications from the compiled source article `i-GraphsPathsCycles.tex`
(with macro definitions from `LTthesisCmd.tex`, submitted `2023-03-14` as `arXiv:2303.08190`; uncompiled
auxiliary `.tex` files in the source directory are excluded).

- **Namespace & Carriers**: All declarations live inside `namespace Papers.arxiv_2303_08190` and
  build directly on shared canonical `SimpleGraph`, `pathGraph`, `cycleGraph`, `completeGraph`,
  `SimpleGraph.IsHamiltonian`, `SimpleGraph.HasHamiltonianPath`, `SimpleGraph.IsIndepDominatingSet`,
  `SimpleGraph.indepDominationNumber`, and `Combinatorics.Grid.gridGraphZ2` carriers.
- **Section 4 Open Problems**: Section 4 poses four open research problems (the structure of
  $i$-graphs of families of trees, finding more classes of Hamiltonian or traceable $i$-graphs,
  domination-chain periodicity, and the self-$i$-graph characterization question)
  which are open questions rather than claimed theorems; the concrete example
  $\mathscr{I}(K_n) \cong K_n$ ($n \ge 1$) and $\mathscr{I}(C_k) \cong C_k$ ($k \equiv 2 \pmod 3$)
  is proved in `Basic.lean` and `CyclesCount.lean`.
- **Statement Refinements**: As documented in [Formalization Notes](#formalization-notes), the Section 3.2 degree and
  Type 1 neighbor claims for $\mathfrak{B}_k$ and $\mathscr{I}(C_{3k+1})$ do not hold at $k = 1$
  ($C_4$, where $\mathscr{I}(C_4) \cong \mathfrak{B}_1 \cong \overline{K_2}$ is edgeless); the
  amended statements are proved for $2 \le k$ alongside explicit $C_4$ counterexamples. In addition,
  for even $k = 2k'$ in the proof of Theorem 3.10, the innermost induced subgraph
  $\mathcal{H}_{6k'-4,6k'-1}$ has chords between distance-$(6k'-1)$ vertices (witnessed at $k = 4$,
  $n = 25$ by `levelSet_four_one_not_iso_cycleGraph`), while its spanning cycle $\mathcal{W}_{\ell,\ell+3}$
  still yields the full Hamiltonian path of Theorem 3.10.

## Section-to-Module Mapping

| Source location (`i-GraphsPathsCycles.tex`) | Content | Lean module (`Papers/arxiv_2303_08190/`) | Main declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | $i$-sets, token slides, $\mathscr{I}(G)$, frozen tokens, realizability, $\mathscr{I}(K_n) \cong K_n$ | [`Basic.lean`](Papers/arxiv_2303_08190/Basic.lean) | `IndepDomSet`, `SlideEdge`, `iGraph`, `iGraph_adj_iff_symmDiff`, `IsFrozenToken`, `IsIGraphRealizable`, `iGraphIso`, `iGraph_completeGraph_iso` |
| Section 2.2 & 3.2 definitions | Half-lattice graph $\mathfrak{L}_k$ and bracelet graph $\mathfrak{B}_k$ | [`Basic.lean`](Papers/arxiv_2303_08190/Basic.lean) | `halfLatticeSet`, `halfLatticeGraph`, `card_halfLatticeSet`, `isBraceletPair`, `BraceletVertex`, `braceletGraph`, `card_braceletVertex`, `braceletGraph_degree_two_or_four` |
| Section 2.1 (Lemma 2.1) | $i(P_n) = i(C_n) = \lceil n / 3 \rceil$ and sorted gap characterizations | [`IndepDomNumbers.lean`](Papers/arxiv_2303_08190/IndepDomNumbers.lean) | `canonicalIndepDomSet`, `indepDominationNumber_pathGraph`, `indepDominationNumber_pathGraph_ceil`, `indepDominationNumber_cycleGraph`, `indepDominationNumber_cycleGraph_ceil`, `sortedVals`, `isIndepDominatingSet_pathGraph_iff_sortedVals`, `isIndepDominatingSet_cycleGraph_iff_sortedVals` |
| Section 2.1–2.2 (Lemma 2.2, Theorem 2.3, Figures 1–3) | Path gap bijection, $\lvert V(\mathscr{I}(P_n))\rvert$, classification of $\mathscr{I}(P_n)$, $P_{10}$ checks | [`Paths.lean`](Papers/arxiv_2303_08190/Paths.lean) | `pathGaps`, `smallGapSet`, `indepDomSetPathEquivGapSeq`, `card_indepDomSet_pathGraph`, `iGraph_pathGraph_adj_iff_smallGapSet`, `iGraph_pathGraph_classification`, `p10SetA_frozen_five`, `p10SetA_adj_p10SetB`, `p10SetC_degree_four` |
| Section 3.1–3.2 (Lemma 3.1, Lemma 3.2, Figures 4–5) | Cycle three-class decomposition, generating function, $\lvert V(\mathscr{I}(C_n))\rvert$, $\mathscr{I}(C_n)$ for $n \not\equiv 1 \pmod 3$, $C_5$ & $C_8$ checks | [`CyclesCount.lean`](Papers/arxiv_2303_08190/CyclesCount.lean) | `cycleGaps`, `indepDomSetCycleEquivGapSum`, `cycleGF_eq`, `card_indepDomSet_cycleGraph_eq_gapGF_coeff`, `card_indepDomSet_cycleGraph`, `iGraph_cycleGraph_nonOne_classification`, `c5Set13_degree_two`, `c8Set136_frozen_six`, `c8Set136_degree_two` |
| Section 3.2 (Lemma 3.3, Observation 3.4, Lemma 3.5, Lemma 3.6, Figures 6–10) | Doubly-dominated vertices, $\mathscr{I}(C_{3k+1}) \cong \mathfrak{B}_k$, degrees and neighbors ($2 \le k$), $C_4$ counterexamples, $C_{13}$ & $\mathfrak{B}_2\dots\mathfrak{B}_5$ checks | [`CyclesBracelet.lean`](Papers/arxiv_2303_08190/CyclesBracelet.lean) | `doublyDomVertices`, `indepDomSetCycleEquivBracelet`, `obs_i_2ver_common_neighbor`, `obs_i_2ver`, `cycleModOneIGraphIsoBracelet`, `iGraph_cycleGraph_mod_one_iso_bracelet`, `iGraph_cycleGraph_mod_one_degree_two_or_four`, `iGraph_cycleGraph_mod_one_adj_type1`, `iGraph_cycleGraph_mod_one_adj_type2`, `cycleGraph_four_type1_counterexample`, `cycleGraph_thirteen_fig_adj` |
| Section 3.2–3.3 (Theorems 3.7–3.9, Figures 7 & 9) | Full classification of $\mathscr{I}(C_n)$, Hamiltonicity trichotomy, $C_7$ & $C_{13}$ Hamiltonian cycles, non-Hamiltonicity for $n = 6k+1 \ge 19$ | [`Hamiltonicity.lean`](Papers/arxiv_2303_08190/Hamiltonicity.lean) | `iGraph_cycleGraph_classification`, `not_hasHamiltonianPath_of_bipartition`, `iGraph_cycleGraph_hamiltonian_classification`, `iGraph_cycleGraph_seven_isHamiltonian`, `iGraph_cycleGraph_thirteen_isHamiltonian`, `type1_type2a_induced_two_regular`, `type2b_neighbors_all_type2`, `iGraph_cycleGraph_mod_six_one_not_isHamiltonian`, `iGraph_cycleGraph_isHamiltonian_iff` |
| Section 3.4 (Theorem 3.10, Figure 11) | Cycle decomposition $\mathcal{H}_{\ell,\ell+3}$, spliced Hamilton path in $\mathscr{I}(C_{6k+1})$ ($k \ge 3$), full traceability equivalence, $C_{19}$ check, $C_{25}$ induced-subgraph note | [`Traceability.lean`](Papers/arxiv_2303_08190/Traceability.lean) | `levelSet`, `levelLength`, `wStep`, `levelSet_biUnion_eq_univ`, `levelWalk`, `braceletGraph_two_mul_hasHamiltonianPath`, `iGraph_cycleGraph_mod_six_one_hasHamiltonianPath`, `iGraph_cycleGraph_hasHamiltonianPath_iff`, `iGraph_cycleGraph_nineteen_hasHamiltonianPath`, `levelSet_four_one_not_iso_cycleGraph` |

## Formalization Notes

All references below are to the compiled source `i-GraphsPathsCycles.tex` (`arXiv:2303.08190`, submitted `2023-03-14`).

### 1. Degree and Neighbor Formula for $\mathfrak{B}_k$ and $\mathscr{I}(C_{3k+1})$ at $k = 1$ ($C_4$)

#### Source Locations
- **Section 3.2, definition of $\mathfrak{B}_k$, Item 1** (`i-GraphsPathsCycles.tex`, lines 678–686, following $k \ge 1$ on line 587 and $s \in \{0, \dots, k-1\}$ on line 671): asserts that whenever $j - \ell \equiv 2$ or $-2 \pmod{3k+1}$, the neighbors of $\{j, \ell\}$ in $\mathfrak{B}_k$ are $\{j, \ell+3\}$ and $\{j-3, \ell\}$ and that $\{j, \ell\}$ has degree $2$ in $\mathfrak{B}_k$.
- **Lemma 3.5** (`i-GraphsPathsCycles.tex`, lines 1056–1058, proof lines 1061–1085): asserts that *"Each vertex of $\mathscr{I}(C_{3k+1})$ has degree $2$ or $4$."* (under the standing hypothesis $k \ge 1$ of Lemma 3.3, line 1036).
- **Lemma 3.6(i)** (`i-GraphsPathsCycles.tex`, lines 1099–1101): asserts that for an $i$-set $X = \langle j, j+2 \rangle$ of $C_{3k+1}$, the neighbors of $X$ in $\mathscr{I}(C_{3k+1})$ are $\langle j, j+5 \rangle$ and $\langle j-3, j+2 \rangle$.
- **Observation 3.4** (`i-GraphsPathsCycles.tex`, lines 1048–1052): states that each $i$-set $X$ of $C_{3k+1}$ contains two pairs $v_{j-1}, v_{j+1}$ and $v_{\ell-1}, v_{\ell+1}$ with common neighbors in $C_{3k+1} - X$; the subsequent proof of Lemma 3.5 (line 1066) assumes these two pairs are distinct subsets of $X$.

#### Statement Discrepancy
When $k = 1$, $3k + 1 = 4$ and $C_4$ has two $i$-sets, $\{v_0, v_2\}$ and $\{v_1, v_3\}$. Every token in either $i$-set is frozen because both remaining vertices of $C_4$ are adjacent to both tokens. Consequently:
1. $\mathscr{I}(C_4) \cong \mathfrak{B}_1 \cong \overline{K_2}$ (as noted later in the proof of Theorem 3.8, line 1149), so every vertex of $\mathfrak{B}_1$ and $\mathscr{I}(C_4)$ has degree $0$, rather than $2$ or $4$.
2. For $j = 0$, the vertex $X_0 = \{v_1, v_3\}$ corresponds to $\{0, 2\}$ in $\mathfrak{B}_1$, whereas $\{0, 5\} = \{0, 1\}$ and $\{-3, 2\} = \{1, 2\}$ (modulo $4$) are not valid bracelet pairs of $\mathfrak{B}_1$ (whose pairs all satisfy $b - a \equiv 2 \pmod 4$, since $s \in \{0\}$).
3. In Observation 3.4 at $k = 1$, the two doubly-dominated vertices of $C_4 - \{v_1, v_3\}$ are $v_0$ and $v_2$ (distinct vertices), and each has two neighbors in $\{v_1, v_3\}$, but their neighbor pairs $\{v_3, v_1\}$ and $\{v_1, v_3\}$ coincide as vertex subsets.

#### Formal Counterexamples and Amended Statements
In `Papers/arxiv_2303_08190/CyclesBracelet.lean` and `Papers/arxiv_2303_08190/Basic.lean`:
- **Counterexamples at $k = 1$**:
  - `braceletGraph_one_iso_bot` proves `Nonempty (braceletGraph 1 ≃g (⊥ : SimpleGraph (Fin 2)))`.
  - `iGraph_cycleGraph_four_degree_zero` proves `(iGraph (cycleGraph 4)).degree X = 0` for every $X \in V(\mathscr{I}(C_4))$.
  - `cycleGraph_four_type1_counterexample` constructs $X_0 = \{v_1, v_3\}$ satisfying `(cycleModOneIGraphIsoBracelet le_rfl X₀).1 = s(0, 0 + 2)`, and proves `¬ isBraceletPair 1 s(0, 5)`, `¬ isBraceletPair 1 s(-3, 2)`, and `(iGraph (cycleGraph 4)).degree X₀ = 0`.
- **Amended statements ($2 \le k$)**:
  - `braceletGraph_adj_type1`, `braceletGraph_degree_type1`, and `braceletGraph_degree_two_or_four` (`Basic.lean`) hold under `2 ≤ k` (while `braceletGraph_adj_type2` and `braceletGraph_degree_type2` hold under `2 ≤ k`, since Type 2 vertices only exist for `3 ≤ k`).
  - `obs_i_2ver_common_neighbor` (`CyclesBracelet.lean`) holds for all `1 ≤ k`; `obs_i_2ver` adds `2 ≤ k` to conclude `{j - 1, j + 1} ≠ {l - 1, l + 1}`.
  - `iGraph_cycleGraph_mod_one_degree_two_or_four` and `iGraph_cycleGraph_mod_one_adj_type1` (`CyclesBracelet.lean`) are proved under `2 ≤ k`; `iGraph_cycleGraph_mod_one_adj_type2` holds for all `1 ≤ k` because non-Type-1 membership automatically forces `3 ≤ k`.

### 2. Innermost Induced Subgraph $\mathcal{H}_{6k'-4, 6k'-1}$ in the Proof of Theorem 3.10

#### Source Locations
- **Proof of Theorem 3.10** (`i-GraphsPathsCycles.tex`, lines 1536–1576 and 1625–1629): defines $\mathcal{H}_{\ell, \ell+3}$ as the subgraph of $\mathscr{I}(C_{6k+1})$ *induced by* the vertices $\langle j, j+\ell \rangle$ and $\langle j, j+\ell+3 \rangle$ ($j \in \{0, \dots, 6k\}$) and concludes in Case 3.2 and the summary bullet for even $k = 2k'$ that $\mathcal{H}_{6k'-4, 6k'-1} \cong C_{24k'+2}$.

#### Proof-Internal Discrepancy and Resolution
When $k = 2k'$ is even ($k \ge 4$, i.e. $k' \ge 2$), the innermost level has $\ell = 6k' - 4$ and $\ell + 3 = 6k' - 1$. Because $(12k' + 1) - (6k' + 2) = 6k' - 1$, every vertex $\langle j, j + (6k'-1) \rangle$ of $\mathcal{H}_{6k'-4, 6k'-1}$ is adjacent not only to its two distance-$(6k'-4)$ neighbors on the spanning cycle $\mathcal{W}_{6k'-4, 6k'-1}$, but also to $\langle j, j + (6k'+2) \rangle = \langle j + (6k'+2), j + (6k'+2) + (6k'-1) \rangle$ and $\langle j - 3, j + (6k'-1) \rangle = \langle j + (6k'-1), j + (6k'-1) + (6k'-1) \rangle$, both of which also belong to $V(\mathcal{H}_{6k'-4, 6k'-1})$. Hence every distance-$(6k'-1)$ vertex has degree $4$ in the *induced* subgraph $\mathcal{H}_{6k'-4, 6k'-1}$, so the induced subgraph is not isomorphic to $C_{24k'+2}$.

- **Formal witness** (`Papers/arxiv_2303_08190/Traceability.lean`): `levelSet_four_one_not_iso_cycleGraph` proves for the smallest even case $k = 4$ ($C_{25}$, $\ell = 8$) that `¬ Nonempty (((braceletGraph (2 * 4)).induce (levelSet 4 1 : Set _)) ≃g cycleGraph 50)` by exhibiting the four distinct neighbors of $\langle 0, 11 \rangle$ inside `levelSet 4 1`.
- **Impact on Theorem 3.10**: None. Replacing the induced subgraph $\mathcal{H}_{\ell, \ell+3}$ by the $2$-regular spanning cycle $\mathcal{W}_{\ell, \ell+3}$ of length $2(6k+1)$ (or $6k+1$ for the final level of odd $k$) leaves the splicing construction and Theorem 3.10 (`iGraph_cycleGraph_mod_six_one_hasHamiltonianPath`) completely intact.

### 3. Minor Typographical Notes in Proofs

These typographical slips appear only inside narrative proofs and do not affect any theorem statement:
- **Line 239** (`i-GraphsPathsCycles.tex`): writes *"by $2$ ($2 \le i \le t-2$)"* just before displaying $1 + 2(t-2) + 1$, where the index range is $2 \le i \le t-1$ (as stated on line 182).
- **Proof of Lemma 3.5 (line 1080)**: writes *"tokens on $v_{j-1}$ and $v_{\ell-1}$ can slide counterclockwise to $v_{j-2}$ and $v_{\ell-1}$, respectively"*, where the second target vertex is $v_{\ell-2}$.
- **Proof of Theorem 3.9 (line 1413)**: writes *"any $i$-set $\langle j, j+5 \rangle$, $j \in \{0, \dots, 3k\}$"*, where the cycle $C_{6k+1}$ has $6k + 1$ Type 2a sets indexed by $j \in \{0, \dots, 6k\}$ (matching line 1427).
