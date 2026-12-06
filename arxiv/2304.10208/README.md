# A Note on the 1-2-3 Theorem for Infinite Graphs (`arXiv:2304.10208v1`)

Lean 4 formalization of Marcin Stawiski's preprint *"A note on the 1-2-3 Theorem for infinite graphs"* (`arXiv:2304.10208v1`, version `arXiv:2304.10208v1`), extending the 1-2-3 theorem and total list-weighting choosability theorems to arbitrary (finite or infinite, possibly non-locally-finite and uncountable) simple graphs.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` (`arXiv:2304.10208v1`, version `arXiv:2304.10208v1`, Marcin Stawiski, *A note on the 1-2-3 Theorem for infinite graphs*). Formal Lean counterexamples on canonical `SimpleGraph` carriers (proved in Lean under standard Lean axioms) are in `Papers/arxiv_2304_10208/Errata.lean`, and the repaired proofs and deductions are in `General.lean` and `Applications.lean`.

### 1. Vertex-Splitting Step in the Proof of Theorem `\ref{thm:general}` (`main.tex`, lines 103–108)

- **Source passage**: In the proof of `\label{thm:general}`, each infinite-degree vertex $v$ in a component $H$ of $G'$ is split into degree-$1$ vertices $\{v_i\}$ (one per neighbor $u_i$ of $v$), inheriting $L'(v_i) = L(v)$, to obtain a locally finite graph $H'$. Lines 106–107 then claim that every component $F$ of $H'$ not isomorphic to $K_2$ admits an $L'_F$-weighting by Lemma `\ref{lem}`.
- **Note**: Splitting an infinite-degree vertex can produce a non-$K_2$ component $F$ of $H'$ whose inherited lists admit no $L'_F$-weighting at all (violating both the conclusion and the finite-subgraph hypothesis of Lemma `\ref{lem}`), even when $(G, L)$ satisfies all hypotheses of Theorem `\ref{thm:general}`.
- **Counterexample (`Errata.lean`)**: Let `splitCounterexampleGraph` (`Fin 3 ⊕ ℕ`) consist of a triangle on $\{v, u_1, u_2\}$ (`Sum.inl 0`, `Sum.inl 1`, `Sum.inl 2`) together with infinitely many pendant leaves $w_n$ (`Sum.inr n`) attached to $v$, and take the $3$-bounded list assignment $L_V(v) = \{3\}$, $L_V(u_1) = \{2\}$, $L_V(u_2) = \{1, 2\}$, $L_V(w_n) = \{1\}$, and $L_E(e) = \{1\}$.
  - `hasNoIsolatedEdge_splitCounterexampleGraph`, `isWeightListBound_splitCounterexampleGraph`, and `splitCounterexampleGraph_forall_induce_ne_k2` verify that every hypothesis of Theorem `\ref{thm:general}` holds (and `hasInfTotalListWeighting_splitCounterexampleGraph` verifies the theorem's conclusion holds).
  - Splitting $v$ produces the connected path component $F = P_4$ (`splitComponentP4`: $v_1 - u_1 - u_2 - v_2$) with inherited lists `splitComponentLV` ($0 \mapsto \{3\}, 1 \mapsto \{2\}, 2 \mapsto \{1,2\}, 3 \mapsto \{3\}$) and `splitComponentLE` ($\equiv \{1\}$). `not_nonempty_splitComponentP4_iso_k2` confirms $F \not\cong K_2$, yet `not_hasTotalListWeighting_splitComponentP4` proves that $F$ admits no $L'_F$-weighting because every choice forces $s(0) = 3 + 1 = 4 = 2 + 1 + 1 = s(1)$.
- **Formalization**: The statement of Theorem `\ref{thm:general}` itself remains valid and is proved directly in `Papers/arxiv_2304_10208/General.lean` (`thm_general`, `thm_general_of_bound`) by Tychonoff compactness over the product of finite list fibers, restricting the closed constraint family to edges whose two endpoints both have finite degree.

### 2. Disconnected Induced Subgraphs With Isolated Edges in Section 3 (`main.tex`, lines 114 and 124)

- **Source passage**:
  - Line 114 states that Theorem `\ref{thm}` follows from Theorem `\ref{thm:general}` (with $L_V(v) = \{1\}$ and $L_E(e) = \{1, 2, 3\}$) because the assumptions of Theorem `\ref{thm:general}` are satisfied by Theorem `\ref{thm:Keusch}`.
  - Line 124 states that Theorem `\ref{thm:list}` follows from Theorem `\ref{thm:general}` because its hypotheses are satisfied by Theorem `\ref{thm:list}` (also a typographical self-reference intended for Theorem `\ref{thm:listfinite}`).
- **Note**: Theorem `\ref{thm:general}` requires *every* finite induced subgraph $H$ of $G$ not isomorphic to $K_2$ to admit an $L_H$-weighting, whereas Theorems `\ref{thm:Keusch}` and `\ref{thm:listfinite}` only apply to finite graphs *without isolated edges*. A disconnected finite induced subgraph not isomorphic to $K_2$ can still contain an isolated edge.
- **Counterexample (`Errata.lean`)**: For $G = P_4$ (`SimpleGraph.pathGraph 4`), `hasNoIsolatedEdge_pathGraph_four` shows $G$ has no isolated edge, yet for $S = \{0, 1, 3\}$ the induced subgraph $H = G[S] \cong K_2 \sqcup K_1$ satisfies `not_nonempty_induce_pathGraph_four_iso_k2` ($H \not\cong K_2$) while containing an isolated edge (`not_hasNoIsolatedEdge_induce_pathGraph_four`) and failing both $3$-edge-weighting (`not_hasVertexColoringWeighting_induce_pathGraph_four`) and $(1, 5)$-total-list-weighting (`not_hasTotalListWeighting_induce_pathGraph_four_one_five`).
- **Formalization**: Sharpen Theorem `\ref{thm:general}` to require weightings only on finite induced subgraphs *without isolated edges* (`thm_general_of_hasNoIsolatedEdge` and `thm_general_of_hasNoIsolatedEdge_of_bound` in `General.lean`), proved via the one-step isolated-edge augmentation lemma `exists_finite_superset_hasNoIsolatedEdge`. `Applications.lean` deduces `thm_infinite_one_two_three`, `thm_list_one_five`, and `thm_list_one_five_of_bound` from `thm_general_of_hasNoIsolatedEdge`.

### 3. Isolated Edges in the Section 3 Deduction of Theorem `\ref{thm:list1}` (`main.tex`, line 130)

- **Source passage**: Line 130 states that Theorem `\ref{thm:list1}` follows from Theorem `\ref{thm:general}` because the assumptions of Theorem `\ref{thm:general}` are satisfied by Theorem `\ref{thm:listfinite1}`.
- **Note**: Theorem `\ref{thm:list1}` applies to *arbitrary* graphs $G$ (including graphs with isolated edges / $K_2$ components), whereas Theorem `\ref{thm:general}` assumes $G$ has *no isolated edge*.
- **Counterexample (`Errata.lean`)**: `erratum_k2_satisfies_list1_hypotheses_not_general` proves that $K_2$ satisfies the $(2, 3)$ list-size hypotheses of `\ref{thm:list1}` with lists $\{1, 2\}$ and $\{1, 2, 3\}$ while failing `HasNoIsolatedEdge`.
- **Formalization**: Decompose $G$ into its connected components (`thm_list_two_three` and `thm_list_two_three_of_bound` in `Applications.lean`): weight $K_2$ components directly via `(2, 3)`-choosability of $K_2$ (`PaperLib.SimpleGraph.isTotalListChoosable_top_fin_two_nat`), apply `thm_general_of_hasNoIsolatedEdge` together with `thm_listfinite1` to every non-$K_2$ component (which has no isolated edges), and glue the component weightings.

## Source & Attribution

- **Title**: *A note on the 1-2-3 Theorem for infinite graphs*
- **Author(s)**: Marcin Stawiski
- **Copyright**: Copyright © 2023 Marcin Stawiski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.10208 (`arXiv:2304.10208v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- **Proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - Finite total-weighting and total-weight list-choosability foundations (`PaperLib.Combinatorics.SimpleGraph.TotalListWeighting`), base-case / hypothesis-sharpness witnesses on $K_2$ and $K_3$, and Wong–Zhu's finite `(2, 3)`-choosability theorem (`PaperLib.SimpleGraph.wong_zhu_two_three_choosable`, `PaperLib.SimpleGraph.isTotalListChoosable_two_three_nat` in `PaperLib.Combinatorics.SimpleGraph.EdgeWeightingPillar` — T.-L. Wong and X. Zhu, *Every graph is $(2,3)$-choosable*, *Combinatorica* **36** (2016), 121–127).
  - All cardinal weighted-degree evaluations, infinitary `k`-weighting and `L`-weighting definitions, componentwise decomposition, and Section 1 sanity witnesses (`Papers/arxiv_2304_10208/Defs.lean`).
  - Both Section 2 compactness extension arguments in `Papers/arxiv_2304_10208/General.lean`: sequential König compactness on closed metric balls $B(v, k + 2)$ for locally finite graphs (`lem_locallyFinite`, `lem_locallyFinite_of_hasNoIsolatedEdge`) and Tychonoff product compactness over discrete finite list fibers combined with isolated-edge-free finite superset augmentation (`exists_finite_superset_hasNoIsolatedEdge`) for arbitrary graphs (`thm_general`, `thm_general_of_bound`, `thm_general_of_hasNoIsolatedEdge`, `thm_general_of_hasNoIsolatedEdge_of_bound`).
  - The infinitary `(2, 3)`-list-choosability theorem (`thm_list_two_three`, `thm_list_two_three_of_bound`) in `Papers/arxiv_2304_10208/Applications.lean`.
  - All formal counterexamples in `Papers/arxiv_2304_10208/Errata.lean`.
- **External finite `@[megatheorem]` pillars (imported from `PaperLib.Combinatorics.SimpleGraph.EdgeWeightingPillar`)**:
  - `PaperLib.SimpleGraph.keusch_one_two_three` — R. Keusch, *A solution to the 1-2-3 conjecture*, *J. Combin. Theory Ser. B* **166** (2024), 183–202 (cited in the 2023 source preprint as `arXiv:2303.02611`).
  - `PaperLib.SimpleGraph.zhu_one_five_choosable` — X. Zhu, *Every nice graph is $(1,5)$-choosable*, *J. Combin. Theory Ser. B* **157** (2022), 524–551.
  - In `Applications.lean`, `thm_keusch` and `thm_infinite_one_two_three` rely on `PaperLib.SimpleGraph.keusch_one_two_three`, and `thm_listfinite`, `thm_listfinite_real`, `thm_list_one_five`, and `thm_list_one_five_of_bound` rely on `PaperLib.SimpleGraph.zhu_one_five_choosable`.

## Modules & Source Correspondence

| Source section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| Finite total weightings & choosability | `PaperLib.Combinatorics.SimpleGraph.TotalListWeighting` | `SimpleGraph.TotalWeighting`, `SimpleGraph.HasTotalListWeighting`, `SimpleGraph.IsTotalListChoosable`, `SimpleGraph.restrictVertexLists`, `SimpleGraph.restrictEdgeLists` |
| Finite external pillars & sharpness | `PaperLib.Combinatorics.SimpleGraph.EdgeWeightingPillar` | `PaperLib.SimpleGraph.keusch_one_two_three`, `PaperLib.SimpleGraph.zhu_one_five_choosable`, `PaperLib.SimpleGraph.wong_zhu_two_three_choosable` |
| Section 1 (cardinal degrees, infinitary `k`- and `L`-weightings) | `Papers/arxiv_2304_10208/Defs.lean` | `cardinalEdgeWeightedDegree`, `cardinalWeightedDegree`, `HasInfVertexColoringWeighting`, `IsPositiveWeightLists`, `IsWeightListBound`, `HasInfTotalListWeighting` |
| Section 2 | `Papers/arxiv_2304_10208/General.lean` | `exists_finite_superset_hasNoIsolatedEdge`, `lem_locallyFinite`, `lem_locallyFinite_of_hasNoIsolatedEdge`, `thm_general`, `thm_general_of_bound`, `thm_general_of_hasNoIsolatedEdge` |
| Sections 1 & 3 | `Papers/arxiv_2304_10208/Applications.lean` | `thm_keusch`, `thm_infinite_one_two_three`, `thm_listfinite`, `thm_list_one_five`, `thm_list_one_five_of_bound`, `thm_listfinite1`, `thm_list_two_three`, `thm_list_two_three_of_bound`, `mixedDegreeGraph` |
| Formalization & proof notes | `Papers/arxiv_2304_10208/Errata.lean` | `splitCounterexampleGraph`, `not_hasTotalListWeighting_splitComponentP4`, `not_hasNoIsolatedEdge_induce_pathGraph_four`, `erratum_k2_satisfies_list1_hypotheses_not_general` |

## Non-Vacuity & Intended-Domain Witness

`Papers/arxiv_2304_10208/Applications.lean` constructs `mixedDegreeGraph` on `Option ℕ ⊕ Option ℝ`, a connected non-locally-finite graph containing finite-degree leaves (degree $1$), a countably infinite hub (`#N = ℵ₀`), and an adjacent uncountable hub (`#N = #ℝ > ℵ₀`). It is proved in Lean that `mixedDegreeGraph` satisfies `thm_infinite_one_two_three`, `thm_list_one_five_of_bound`, and `thm_list_two_three_of_bound`, and that under every positive total weighting the two adjacent hubs receive distinct cardinal weighted degrees (`cardinalWeightedDegree_inl_none_ne_inr_none`).
