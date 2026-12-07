# Formalization of `arXiv:2312.03563v6`

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alan Frieze and Aditya Raut's paper on the chromatic and list chromatic numbers of the square $G_2 = G_{n, c/n}^2$ of a sparse Erdős–Rényi random graph (`arXiv:2312.03563v6`, 2023-12-06; compiled TeX title: *List chromatic number of the square of a sparse random graph*).

## Formalization Notes

Source: Alan Frieze and Aditya Raut, *A note on the chromatic number of the square of a sparse random graph* (compiled TeX title: *List chromatic number of the square of a sparse random graph*), `arXiv:2312.03563v6` (`main.tex`).

Two intermediate proof details in Section 2 of `arXiv:2312.03563v6` are documented below under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Both are localized to intermediate density/coloring steps and leave both Corollary 9 (`Papers.arxiv_2312_03563.holdsWhp_isChoosable_induce_compl_wEpsSet`) and Theorem 1 (`Papers.arxiv_2312_03563.holdsWhp_main_th1`) intact.

### 1. Lemma 8 (`main.tex:604-606` & `main.tex:736-751`): Omitted `S ∩ V_ε = ∅` Hypothesis and `0 < c < 1` Regime

- **Compiled statement (`main.tex:604-606`)**: Lemma 8 states that w.h.p. $A_2(S) \le (2c + 1/2)\varepsilon \Delta |S|$ for all vertex subsets $S$ with $|S| \le n / (10 c k_0)$, without restricting $S$ to avoid the high-degree set $V_\varepsilon(G)$. However, Equation (9) in the proof (`main.tex:740`) restricts the sum to vertices $v \in S$ satisfying $d(v) \le \varepsilon \Delta$.
- **Counterexample**: Without $S \cap V_\varepsilon(G) = \emptyset$, taking $S = \{v_0\} \cup N_G(v_0)$ for a vertex $v_0$ of maximum degree $\Delta$ yields $|S| = \Delta + 1 = O(\log n) \le s_0$ and
  $$A_2(S) \ge \frac{\Delta(\Delta + 1)}{2} > (2c + 1/2)\varepsilon \Delta (\Delta + 1)$$
  with high probability for every $c > 0$. This is formalized in `Papers.arxiv_2312_03563.tendsto_unrestricted_lem5_false_one`.
- **Additional `0 < c < 1` proof adjustment (`main.tex:744`)**: The edge-count bound on `main.tex:744` uses exponent $2s$ for the threshold $e(S) \ge 2cs$, which holds as written for $c \ge 1$ and is adapted for $0 < c < 1$ via a smaller threshold.
- **Formalization**: `Papers.arxiv_2312_03563.holdsWhp_typeTwoWeight_le` restores the implicit hypothesis `Disjoint S (vEpsSet G)` ($S \cap V_\varepsilon(G) = \emptyset$) and establishes the bound for all $c > 0$ (splitting $0 < c < 1$ via $e_G(S) \le (1 + c/2)|S|$ in `Papers.arxiv_2312_03563.holdsWhp_inducedEdgeCount_le_one_add_half_c` and a constant degree threshold $K = \lceil 12/c \rceil + 1$). Because Equation (4) (`main.tex:610-613`) and Corollary 9 apply Lemma 8 only to sets $S \subseteq [n] \setminus W_\varepsilon(G)$, and $V_\varepsilon(G) \subseteq W_\varepsilon(G)$, the hypothesis holds automatically in every downstream application.

### 2. Corollary 9 (`main.tex:615-620`): Factor of `2` in the Hereditary Edge-Density Induction Lemma

- **Compiled statement and proof (`main.tex:615-620`)**: Corollary 9 states that $[n] \setminus W_\varepsilon$ is $((6 + 2c)\varepsilon \Delta + 1)$-list-colorable. Corollary 9 itself holds verbatim w.h.p. for all $c > 0$. However, the general induction lemma stated inside the paper's proof—claiming that if every subset $S \subseteq V$ induces at most $r|S|$ edges then $V$ has a vertex of degree at most $r$ and is therefore $(r + 1)$-list-colorable—misses a factor of $2$.
- **Counterexample to the general induction lemma**: By the handshaking identity $\sum_{v \in V} d_V(v) = 2 e(V) \le 2 r |V|$, an average-degree argument guarantees a vertex of degree at most $\lfloor 2r \rfloor$ rather than $\lfloor r \rfloor$. For $r = 1$, every subset $S$ of the triangle $K_3$ satisfies $e_{K_3}(S) \le |S|$ (`Papers.arxiv_2312_03563.hereditary_edge_bound_completeGraph_fin3`), yet $K_3$ is not $2$-choosable (`Papers.arxiv_2312_03563.not_isChoosable_two_completeGraph_fin3`).
- **Formalization**: `Papers.arxiv_2312_03563.isChoosable_of_hereditary_edge_bound` proves the sharp general bound $(\lfloor 2r \rfloor + 1)$-choosability. To establish Corollary 9 with the paper's exact bound, `Papers.arxiv_2312_03563.holdsWhp_inducedEdgeCount_graphSquare_disjoint_wEpsSet_le_three` tightens the induced square-edge density on $S \subseteq [n] \setminus W_\varepsilon(G)$ to $e_{G^2}(S) \le 3\varepsilon \Delta |S|$ (using $\binom{k}{2}$ with Abel summation on Lemma 7(a) for Type 1, $\binom{d_S(v)}{2}$ for Type 2, and $e_G(S) \le \frac{5}{4}|S|$ for all $c > 0$ on $|S| \le s_0$), so applying `isChoosable_of_hereditary_edge_bound` with $r = (3 + c)\varepsilon \Delta$ yields `Papers.arxiv_2312_03563.holdsWhp_isChoosable_induce_compl_wEpsSet`, proving that $G^2[[n] \setminus W_\varepsilon(G)]$ is $(\lfloor (6 + 2c)\varepsilon \Delta \rfloor + 1)$-choosable w.h.p.

## Source & Attribution

- **Title**: *A note on the chromatic number of the square of a sparse random graph*
- **Author(s)**: Alan Frieze, Aditya Raut
- **Copyright**: Copyright © 2023 Alan Frieze, Aditya Raut (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03563 (`arXiv:2312.03563v6`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, asymptotic parameters, structural lemmas, corollaries, three-step greedy list-coloring proof, and Theorem 1 of `main.tex` for every constant $c > 0$, together with Warnke's typical bounded differences inequality (Theorem 10).
- **Source notes**: Lemma 8 omits `Disjoint S (vEpsSet G)` in its statement (restored in `Papers.arxiv_2312_03563.holdsWhp_typeTwoWeight_le`), and the general hereditary edge-density induction step inside the proof of Corollary 9 misses a factor of $2$ (while Corollary 9 itself holds verbatim as stated w.h.p.); both are documented in `## Formalization Notes`, and neither affects Theorem 1.
- **Informal prose remarks**: Remark 1 (`main.tex:241-243`, informally discussing $p \le \omega/n$ with $c = o(\log\log n)$) and Section 4 (`main.tex:753-754`, open remarks on whether $\chi(G_2) = \Delta + 1$ w.h.p. and on $np \to \infty$ or higher powers) contain only non-theorem discussion and open questions in the source paper.

## Module Map

- `Papers/arxiv_2312_03563/Defs.lean`: Sparse random graph measure `sparseGnp`, `HoldsWhp`, `graphSquare`, classical-decidability-free graph invariants (`deg`, `maxDeg`, `degIn`, `squareNbrCountIn`, `inducedEdgeCount`, `totalEdgeCount`), asymptotic scales ($\theta, \varepsilon, \Delta_1, q, k_0, s_0$), $V_\alpha$, $W_\alpha$, $L_m$, Figure 3 Type-1/Type-2 decomposition, deterministic lower bound $\Delta(G) + 1 \le \chi(G^2) \le \chi_\ell(G^2)$, three-step greedy list-coloring engine, and sharp hereditary edge-density list coloring (`isChoosable_of_hereditary_edge_bound` + $K_3$ counterexample).
- `Papers/arxiv_2312_03563/Warnke.lean`: Inductive and finite-product proofs of Warnke's typical bounded differences inequality (Theorem 10), necessity counterexamples, and a heterogeneous nontrivial witness.
- `Papers/arxiv_2312_03563/MaxDegree.lean`: Frieze–Karoński upper and lower concentration bounds on $\Delta(G_{n, c/n})$, power bounds in Equation (1), and $\Delta \sim \log n / \log\log n$.
- `Papers/arxiv_2312_03563/SquareEdgeCount.lean`: Global square-edge bound Lemma 6 (proved via Chebyshev's inequality on edges and $2$-paths alongside the standalone `Warnke.lean` inequality), large-set bound in Equation (2), and small-set $G$-edge density bounds (Equation (3), $e_G(S) \le \frac{5}{4}|S|$ for all $c > 0$, and the $c \ge 1$ / $0 < c \le 1$ regimes).
- `Papers/arxiv_2312_03563/HighDegreeNeighborhood.lean`: High-degree separation Lemma 2, small connected good-tuple exclusion Lemma 3, and square-neighborhood degree bounds Corollary 4 and Corollary 5.
- `Papers/arxiv_2312_03563/ExternalNeighbors.lean`: External common-neighbor union bound and Lemma 7(a) interval bound for $k > k_0$.
- `Papers/arxiv_2312_03563/TypeOneSum.lean`: Lemma 7(b) small-degree bound ($2 \le k \le k_0$), dyadic summation completing Lemma 7, and Abel summation pair bound `holdsWhp_typeOnePairSum_le`.
- `Papers/arxiv_2312_03563/LowDegreeColoring.lean`: Amended Lemma 8, w.h.p. counterexample `tendsto_unrestricted_lem5_false_one` without $S \cap V_\varepsilon = \emptyset$, Equation (4), tightened bound `holdsWhp_inducedEdgeCount_graphSquare_disjoint_wEpsSet_le_three`, and exact Corollary 9.
- `Papers/arxiv_2312_03563/MainTheorem.lean`: Section 3 greedy list coloring of $G^2$ with $\lfloor q \rfloor$ colors, Theorem 1, asymptotic equivalence projections, and concrete non-vacuity witnesses (`P4` under `sparseGnp 1 4`).
