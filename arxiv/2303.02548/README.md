# Dynamic Cycles in Edge-Colored Multigraphs (`arXiv:2303.02548`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hortensia Galeana-Sánchez and Carlos Vilchis-Alfaro, *"Dynamic cycles in edge-colored multigraphs"* (`arXiv:2303.02548`), inside `namespace Papers.arxiv_2303_02548` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Hortensia Galeana-Sánchez and Carlos Vilchis-Alfaro, *"Dynamic cycles in edge-colored multigraphs"*, `arXiv:2303.02548` (`main.tex`).

All counterexamples and amended statements below are formalized and verified under standard Lean axioms in `namespace Papers.arxiv_2303_02548`.

---

### 1. Observation 1 and Downstream Section 3 $H$-Colored Results (`main.tex` lines 186–357)

#### Source statements

In `main.tex` line 186, for an $H$-colored loopless multigraph $G$ (where $H$ is a graph possibly with loops), the edge bundle $E_{uv}$ is defined to be a *dynamic edge set* iff there exist $e, f \in E_{uv}$ whose $H$-neighborhoods $N_H(c(e))$ and $N_H(c(f))$ are distinct and incomparable under inclusion (`IsDynamicEdgeSet`). Line 188 then states:

> **Observation 1.** If $G_u$ is a complete $k_u$-partite graph, for some $k_u \ge 2$, then $E_{uv}$ is a dynamic edge set if and only if there exist $e$ and $f$ in $E_{uv}$ in different sets of the partition of $V(G_u)$.

Observation 1 is subsequently invoked to deduce edge-color $H$-adjacency from `IsDynamicEdgeSet` throughout Section 3: Proposition 3 (`main.tex:190-192`), Corollary 4 (`main.tex:207-209`), Theorem 5 (`main.tex:212-214`) and Corollary 6 (`main.tex:227-229`), Theorem 7 for $k_u \ge 3$ (`main.tex:231-233`), Theorem 8 (`main.tex:272-274`), Theorem 9(a)–(b) (`main.tex:283-291`), Theorems 10–11 (`main.tex:342-348`), Corollary 12 (`main.tex:350-352`), and Corollary 13 (`main.tex:355-357`).

#### Discrepancy and compiling counterexamples (`Papers/arxiv_2303_02548/Counterexamples.lean`)

In `auxGraph G H c u` ($G_u$), two distinct incident edges $e \ne f$ lie in different parts of the complete $k_u$-partite graph $G_u$ iff $c(e)$ and $c(f)$ are adjacent in $H$ (`IsAdjDynamicEdgeSet`). When $H$ is not a loopless complete multipartite graph, `IsDynamicEdgeSet` and `IsAdjDynamicEdgeSet` can diverge in both directions even when $G$ is finite, nonempty, and loopless and every $G_u$ is complete $k_u$-partite:

1. **Failure of $(\Leftarrow)$ when $H$ has loops (`Counterexample 1`)**: Let `ceObs1LoopH` on `Fin 2` have edge $0 \sim 1$ and loop $0 \sim 0$ (no loop at $1$), and let `ceObs1LoopG` have two parallel edges between $0$ and $1$ colored $0$ and $1$ (`ceObs1LoopC`). Every auxiliary graph `auxGraph ceObs1LoopG ceObs1LoopH ceObs1LoopC u` is complete bipartite (`ceObs1Loop_auxGraph_isCompleteKPartite`), and the two parallel edges lie in different parts (`ceObs1Loop_edges_in_different_parts`), yet $N_H(1) = \{0\} \subseteq \{0, 1\} = N_H(0)$, so `¬ IsDynamicEdgeSet ceObs1LoopG ceObs1LoopH ceObs1LoopC 0 1` (`ceObs1Loop_not_isDynamicEdgeSet`).
2. **Failure of $(\Rightarrow)$ and $k_u \ge 2$ results for loopless $H$ (`Counterexample 2`)**: Let `ceH6` be the loopless $6$-vertex graph with edges $\{0\text{--}2, 1\text{--}3, 0\text{--}4, 1\text{--}4, 2\text{--}4, 0\text{--}5, 1\text{--}5, 3\text{--}5\}$, and let `ceG7` be the $7$-vertex complete biparallel loopless multigraph partitioned into $A = \{0, 1, 2, 3, 4\}$ and $B = \{5, 6\}$, where intra-part parallel pairs receive colors $\{0, 1\}$ and cross-part parallel pairs receive colors $\{4, 5\}$ (`ceC7`). Every vertex auxiliary graph is complete $2$-partite (`ceG7_auxGraph_isCompleteKPartite`), and every pair $u \ne v$ satisfies `IsDynamicEdgeSet` (`ceG7_isDynamicEdgeSet`), giving `dynamicDegree = 6` everywhere (`ceG7_dynamicDegree`) and connected `dynamicGraph = ⊤` (`ceG7_dynamicGraph_eq_top`, `ceG7_dynamicGraph_connected`). However, $0$ and $1$ are non-adjacent in `ceH6`, giving a counterexample to the forward direction of Observation 1 (`ceG7_refutes_obs1_mp`), walk/path lifting along $(0, 1, 2)$ (`ceG7_not_exists_isHWalk_012`), existence of dynamic $H$-cycles of length $> 4$ or spanning dynamic $H$-cycles (`ceG7_isDynamicHCycle_length_le_four`, `ceG7_not_exists_spanning_dynamicHCycle`), and existence of spanning closed dynamic $H$-trails (`ceG7_not_exists_spanning_dynamicHTrail`).
3. **Failure of $k_u \ge 3$ results for loopless $H$ (`Counterexample 3`)**: Similarly, `(ceG10, ceH12, ceC10)` is a $10$-vertex complete biparallel loopless multigraph colored by a loopless $12$-vertex graph `ceH12` such that every vertex auxiliary graph is complete $3$-partite (`ceG10_auxGraph_isCompleteKPartite`) and `dynamicDegree = 9` at every vertex (`ceG10_dynamicDegree`), yet every dynamic $H$-cycle has length $\le 5$ (`ceG10_isDynamicHCycle_length_le_five`) and every dynamic $H$-path has length $\le 6$ (`ceG10_isDynamicHPath_length_le_six`), giving a counterexample to the verbatim $k_u \ge 3$ Theorem 7, Theorem 9(b), and Corollary 13 statements (`ceG10_refutes_k3_theorems`).

#### Formalization

1. **Adjacent-color formulation (`*_adjDynamic`)**: Replacing `IsDynamicEdgeSet` by `IsAdjDynamicEdgeSet` ($E_{uv}$ contains distinct parallel edges $e \ne f$ with $c(e)$ adjacent to $c(f)$ in $H$) validates Observation 1 (`obs1_adjDynamic`) and every Section 3 theorem for **arbitrary** `H : LoopedGraph C` without restricting loops or unused colors.
2. **Loopless complete-multipartite $H$ (`*_loopless_completeMultipartite`)**: When `H.loopSet = ∅` and `H.toSimpleGraph.IsCompleteMultipartite`, `IsDynamicEdgeSet` and `IsAdjDynamicEdgeSet` are equivalent (`isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite`), so Observation 1 (`obs1_of_loopless_completeMultipartite`) and all Section 3 theorems hold verbatim in terms of `IsDynamicEdgeSet`, `dynamicDegree`, and `dynamicGraph`. In particular, for $c$-edge-colored multigraphs ($H = K_c$), Corollaries 14–15 and Theorem 16 (`main.tex:361-390`) hold without modification (`ProperlyColoredCycles.lean`).

---

### 2. Example Cycle $C$ in Figure 1 (`main.tex:178`)

#### Source statement

Referring to Figure 1 (`main.tex:101-168`, where $V(H) = \{B, R, G\}$ has edges $BR$ and $GR$), `main.tex:178` states that
$$C = (v_4, e_9, v_5, e_{14}, e_{13}, v_6, e_{15}, v_7, e_{11}, v_4)$$
is a dynamic $H$-cycle with one change.

#### Discrepancy and repair (`Papers/arxiv_2303_02548/ExamplesAndSharpness.lean`)

In Figure 1, the first edge $e_9 \in E_{v_4 v_5}$ has color $B$ and the last edge $e_{11} \in E_{v_4 v_7}$ has color $G$. Because $B$ and $G$ are not adjacent in $H = K_{1,2}$, $C$ (`fig1C`) is an open dynamic $H$-walk of length $4$ with $1$ change, but fails the wrap-around $H$-adjacency condition `H.Adj (c e_{11}) (c e_9)` required of a closed dynamic $H$-walk and dynamic $H$-cycle (`fig1_C_discrepancy`). More generally, every dynamic $H$-cycle of length $> 2$ in `fig1G` visiting any of $\{v_5, v_6, v_7\}$ has length $4$ and requires at least $2$ changes (`fig1_changes_ge_two_of_dynamicHCycle_right_lobe`, `fig1_no_le_one_change_dynamicHCycle_right_lobe`). Appending the parallel red edge $e_{12}$ on the closing step $(v_7, v_4)$ yields the $2$-change dynamic $H$-cycle `fig1CRepaired` (`fig1_C_repaired_isDynamicHCycle`), analogous to the $2$-change dynamic $H$-cycle $P$ in the Figure 1 caption (`fig1_P_isDynamicHCycle`).

## Source & Attribution

- **Title**: *Dynamic cycles in edge-colored multigraphs*
- **Author(s)**: Hortensia Galeana-Sánchez, Carlos Vilchis-Alfaro
- **Copyright**: Copyright © 2024 Hortensia Galeana-Sánchez, Carlos Vilchis-Alfaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.02548 (`arXiv:2303.02548v1`); DOI: https://doi.org/10.1007/s00373-024-02868-4; *Graphs and Combinatorics* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, corollaries, claims, sharpness families, and example constructions introduced and proved by Galeana-Sánchez and Vilchis-Alfaro in `main.tex` are formalized on canonical shared carriers (`Graph V E` for loopless multigraphs, `LoopedGraph C` for color transition graphs possibly with loops, and `SimpleGraph` / `SimpleGraph.IsCompleteMultipartite` for auxiliary and dynamic graphs) and verified solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom megatheorems or conditional hypotheses. The two prior-literature theorems quoted with attribution in Section 1 (Theorem 1 of Grossman–Häggkvist and Yeo at `main.tex:65-67`, and Theorem 2 of Abouelaoualim et al. at `main.tex:72-78`) appear only as historical motivation and are not used in any proof; the infinite-family strict improvement over Theorem 2(b) announced in Section 1 (`main.tex:99`) is formalized in full in `ColorDegreeSharpness.lean`.

As documented with compiling counterexamples in `## Formalization Notes` and `Counterexamples.lean`, the neighborhood-incomparability formulation of a dynamic edge set (`IsDynamicEdgeSet`, `main.tex:186`) agrees with having two parallel edges in distinct parts of a complete $k_u$-partite auxiliary graph $G_u$ (`IsAdjDynamicEdgeSet`) when $H$ is loopless and complete multipartite (including $H = K_c$ for properly colored walks and $H = K_{1,2}$ in Figure 1), whereas general color graphs $H$ admit counterexamples to Observation 1 and its downstream $H$-colored results. Every $H$-colored theorem in Section 3 is therefore proved both:

1. for **arbitrary** `H : LoopedGraph C` (including graphs with loops) using `IsAdjDynamicEdgeSet`, `adjDynamicDegree`, and `adjDynamicGraph`; and
2. for the **verbatim** `IsDynamicEdgeSet`, `dynamicDegree`, and `dynamicGraph` definitions whenever `H.loopSet = ∅` and `H.toSimpleGraph.IsCompleteMultipartite`.

For $c$-edge-colored multigraphs (`ProperlyColoredCycles.lean`), $H = \mathrm{toLoopedGraph}\,(⊤ : \mathrm{SimpleGraph}\ C)$ satisfies both conditions automatically, so the properly colored Hamiltonian cycle corollaries (Corollaries 14–15) and color-degree theorem (Theorem 16) hold directly for `IsDynamicEdgeSet` and `dynamicDegree`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2303_02548/Basic.lean` | `DynamicWalk`, dynamic $H$-walks/trails/paths/cycles and lane-change counts, $0$-change $H$-walks on `Graph.Walk`, vertex auxiliary graph `auxGraph`, `IsCompleteKPartite`, `IsDynamicEdgeSet` and `IsAdjDynamicEdgeSet`, dynamic degrees and dynamic graphs, Observation 1 (`obs1_adjDynamic`, `obs1_of_loopless_completeMultipartite`), and color degrees `colorDegree`. |
| `Papers/arxiv_2303_02548/WalkLifting.lean` | Walk-lifting Proposition 3 (`main.tex:190-192`), path-to-cycle Corollary 4 (`main.tex:207-209`), minimum-dynamic-degree cycle Theorem 5 (`main.tex:212-214`), complete-multigraph Hamiltonian dynamic $H$-cycle Corollary 6 (`main.tex:227-229`), $(2d, d + 1)$ $H$-path/$H$-cycle Theorem 7 for $k_u \ge 3$ (`main.tex:231-233`), and dynamic Euler trail Theorem 8 (`main.tex:272-274`). |
| `Papers/arxiv_2303_02548/HamiltonianDynamic.lean` | Ore's Hamiltonian-connectedness theorem on finite simple graphs (`exists_isHamiltonian_walk_between_of_ore`), cyclic walk traversal helpers (`walkUp`, `walkDown`), and Dynamic Ore Theorem 9(a) (`main.tex:283-286`). |
| `Papers/arxiv_2303_02548/DynamicOreCycles.lean` | Dynamic Ore Theorem 9(b) (`main.tex:288-289`) proving existence of spanning $0$-change $H$-cycles when every $G_u$ is complete $k_u$-partite ($k_u \ge 2$) and some vertex satisfies $k_{x_0} \ge 3$. |
| `Papers/arxiv_2303_02548/DynamicOrePaths.lean` | Ore-type Theorems 10–11 (`main.tex:342-348`) for spanning $H$-paths and Hamiltonian-connected $H$-paths, together with Corollary 12 (`main.tex:350-352`) and Corollary 13 (`main.tex:355-357`). |
| `Papers/arxiv_2303_02548/ProperlyColoredCycles.lean` | Reduction of $c$-edge-colored multigraphs to $H = K_c$, monochromatic and parallel-free walk characterizations, Ore- and Dirac-type properly colored Hamiltonian cycle Corollaries 14–15 (`main.tex:361-367`), parallel-edge deletion invariance of `colorDegree`, `dynamicDegree_dirac_colorDegree_claim`, and Theorem 16 (`properlyColoredHamiltonianCycle_of_colorDegree`, `_fin`, `main.tex:373-390`). |
| `Papers/arxiv_2303_02548/ColorDegreeSharpness.lean` | Infinite family `evenColorDegreeGraph m c` on $n = 2m$ vertices ($m \ge 2$, $c \ge 3$) with no monochromatic parallel edges, multiplicity $\le c - 1$, and $\delta_i(x) = m = n/2$ everywhere, admitting properly colored Hamiltonian cycles while violating $2 \delta_i(x) \ge n + 1$. |
| `Papers/arxiv_2303_02548/ExamplesAndSharpness.lean` | Figure 1 (`main.tex:101-168`) multigraph `fig1G` and color graph `fig1H = K_{1,2}`, walks `fig1P`, `fig1T`, `fig1C`, and `fig1CRepaired`, right-lobe $\ge 2$-change lower bound, and cut-vertex bowtie sharpness families `minDegree_dynamicHCycle_length_sharp` and `dynamicOre_part_b_threshold_sharp`. |
| `Papers/arxiv_2303_02548/Counterexamples.lean` | Compiling finite counterexamples (`ceObs1LoopG`, `ceG7`, `ceG10`) demonstrating the necessity of `IsAdjDynamicEdgeSet` or loopless complete-multipartite $H$ for Observation 1 and its downstream Section 3 results. |
| `## Formalization Notes` | Formalization notes and statement discrepancies with exact references to `main.tex` and compiling counterexamples. |
