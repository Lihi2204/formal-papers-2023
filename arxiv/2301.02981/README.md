# Toughness and Normalized Laplacian Eigenvalues of Graphs (`arXiv:2301.02981v1`)

Lean 4 formalization under standard Lean axioms of *"Toughness and normalized Laplacian
eigenvalues of graphs"* by Xueyi Huang, Kinkar Chandra Das, and Shunlai Zhu (`arXiv:2301.02981v1`).

## Source & Attribution

- **Title**: *Toughness and normalized Laplacian eigenvalues of graphs*
- **Author(s)**: Xueyi Huang, Kinkar Chandra Das, Shunlai Zhu
- **Copyright**: Copyright © 2023 Xueyi Huang, Kinkar Chandra Das, Shunlai Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.02981 (`arXiv:2301.02981v1`, submitted 2023-01-08); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every theorem, corollary, preliminary lemma, and proof claim in `arXiv:2301.02981v1` is formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over finite simple graphs
`SimpleGraph V`, with zero external axioms and zero unproven assumptions:

1. **Normalized-Laplacian toughness bound and Brouwer's regular-graph bound (Theorem 1.1)**:
   For every connected graph $G$ on $n \ge 2$ vertices with maximum degree $\Delta$, minimum degree
   $\delta$, and normalized Laplacian spectral shift
   $\xi = \max\{|1 - \xi_1^G|, |1 - \xi_{n-1}^G|\}$,
   $$\tau_G \ge \max\left\{\frac{1}{\Delta},\; \frac{\Delta + \delta}{\Delta n},\;
     \frac{\delta(\xi + 1)}{\Delta \xi} - 2\right\},$$
   proved unconditionally in `EReal` (`toughness_ge_max_degree_normLap_bounds`, with
   $\tau_{K_n} = \infty$) and in `ℝ` for non-complete graphs
   (`realToughness_ge_max_degree_normLap_bounds`). Specializing to $d$-regular graphs recovers
   Gu's resolution of Brouwer's toughness conjecture $\tau_G \ge d / \lambda - 1$
   (`toughness_ge_brouwer_bound_of_isRegularOfDegree`).
2. **Gu–Haemers Laplacian toughness bounds, extremal characterizations, and algebraic connectivity
   (Theorems 1.2–1.3 and Corollary 1.1)**:
   Proves both Gu–Haemers bounds
   $$\tau_G \ge \frac{\mu_1^G \mu_{n-1}^G}{n(\mu_1^G - \delta)}
     \quad\text{and}\quad
     \tau_G \ge \frac{\mu_{n-1}^G}{\mu_1^G - \mu_{n-1}^G}$$
   (the second for $G \not\cong K_n$) and proves that equality holds in each bound if and only if
   $1 \le \delta \le n - 2$ and $G \cong H \vee (n - \delta) K_1$ for a graph $H$ of order $\delta$
   satisfying $\mu_{\delta - 1}^H \ge 2\delta - n$
   (`toughness_eq_gu_haemers_first_iff`, `toughness_eq_gu_haemers_second_iff`,
   `toughness_eq_gu_haemers_bounds_iff`). Deduces the algebraic-connectivity upper bound
   $$\mu_{n-1}^G \le \frac{\tau_G}{\tau_G + 1}\,\mu_1^G$$
   and its extremal characterization both in finite real form (`G ≠ ⊤`) and unconditionally via the
   continuous extension `tauRatio (G.toughness)`.
3. **Complete preliminary infrastructure (Lemmas 2.1–2.8)**:
   Proves the Brouwer–Haemers / Gu subset-sum lemma, Chung's irregular expander mixing inequality
   (including graphs with isolated vertices when $G \ne \bot$), the O–Shi–Taoqiu degree-sum
   independence bound, the normalized-Laplacian spectral-shift independence bound, the
   Godsil–Newman / Lu–Liu–Tian Laplacian independence bound together with its
   $(\delta, \mu_1^G - \delta)$-semiregular bipartite equality characterization, Fiedler's
   vertex-connectivity bound $\mu_{n-1}^G \le \kappa_G$, the Kirkland–Molitierno–Neumann–Shader
   complete-join characterization of $\mu_{n-1}^G = \kappa_G$, the full Laplacian spectrum of
   complete graph joins $G \vee H$, and the separated vertex-cut cardinality bounds.

Two statement discrepancies in `arXiv:2301.02981v1` — the omitted zero-crossing-edge condition
$e_{X, Y} = 0$ in Lemma 2.8 and the complete-graph boundary case $G \cong K_n$ in Equation (2),
Theorem 1.3, and Corollary 1.1 — are documented with verified counterexamples and repairs under
[Formalization Notes](#formalization-notes) below.

## Module Layout

All paper-specific public declarations reside in `namespace Papers.arxiv_2301_02981` and are
re-exported by `Papers/arxiv_2301_02981.lean`:

| Module | Paper Coverage | Main Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2301_02981/Defs.lean` | Section 1 definitions; Lemma 2.1 (`lem:sum`) | `compCount`, `compVerts`, `IsDisconnectCut`, `SimpleGraph.toughness`, `realToughness`, `tauRatio`, `normLapEigenvalues`, `normLapSpectralShift`, `bipartiteCutGraph`, `exists_subset_sum_eq` |
| `Papers/arxiv_2301_02981/LaplacianJoin.lean` | Lemma 2.7 (`lem:LaplacianJoin`); join degree & connectivity identities | `multiset_lapMatrixEigenvalues_join`, `multiset_ascLapEigenvalue_join`, `maxLapEigenvalue_join`, `algebraicConnectivity_join_eq_card_iff_of_not_connected`, `minDegree_join_bot` |
| `Papers/arxiv_2301_02981/ExpanderAndIndependence.lean` | Lemmas 2.2 (`lem:ExpanderMixing`), 2.3 (`lem:Independent1`), 2.4 (`lem:Independent`), 2.5 (`lem:Independent2`) | `irregular_expander_mixing`, `irregular_expander_mixing_diag`, `indepNum_le_card_mul_maxDegree_div`, `indepNum_le_two_mul_edges_mul_shift_div`, `indepNum_le_card_mul_maxLap_sub_minDegree_div`, `bipartiteCutGraph_semiregular_of_indepSet_card_eq` |
| `Papers/arxiv_2301_02981/JoinAndCutBounds.lean` | Fiedler's bound; Lemmas 2.6 (`lem:AlgebraicConnectivity`) & 2.8 (`lem:DisjointSets`); Theorem 1.2 (`thm:toughness`) | `algebraicConnectivity_le_of_vertexConnectivity_eq`, `kmns_join_of_algebraicConnectivity_eq_vertexConnectivity`, `kmns_algebraicConnectivity_and_vertexConnectivity_of_join`, `disjoint_cut_card_bounds`, `toughness_ge_gu_haemers_first`, `toughness_ge_gu_haemers_second` |
| `Papers/arxiv_2301_02981/MainTheorem1.lean` | Section 3 Claim 1 (`claim:1`); Theorem 1.1 (`thm:Main1`); Brouwer's $d$-regular bound | `exists_component_bipartition_ge_compCount`, `toughness_ge_max_degree_normLap_bounds`, `realToughness_ge_max_degree_normLap_bounds`, `toughness_ge_brouwer_bound_of_isRegularOfDegree`, `cycleGraph_four_toughness_witness` |
| `Papers/arxiv_2301_02981/MainTheorem2.lean` | Theorem 1.3 (`thm:Main2`); Corollary 1.1; concrete extremal witnesses | `toughness_eq_gu_haemers_first_iff`, `toughness_eq_gu_haemers_second_iff`, `toughness_eq_gu_haemers_bounds_iff`, `algebraicConnectivity_le_realToughness_div_add_one_mul_maxLap`, `algebraicConnectivity_eq_realToughness_div_add_one_mul_maxLap_iff`, `algebraicConnectivity_eq_tauRatio_toughness_mul_maxLap_iff` |
| `Papers/arxiv_2301_02981/ErrataCounterexamples.lean` | Counterexamples and boundary witnesses | `disjointSetsCounterexampleGraph`, `disjointSets_literal_counterexample`, `completeGraph_fin_three_boundary_witness` |

## Formalization Notes

1. **Omitted zero-crossing-edge hypothesis in Lemma 2.8 (`\label{lem:DisjointSets}`, `main.tex:236-242`, `arXiv:2301.02981v1`)**:
   - Lemma 2.8 states that if $G$ is a graph of order $n$, $S$ is a vertex cut set of $G$, and
     $V_G \setminus S = X \cup Y$ with $X \cap Y = \emptyset$ and $|X| \le |Y|$, then
     $$|X| \le \frac{\mu_1^G - \mu_{n-1}^G}{2 \mu_1^G} \cdot n
       \quad\text{and}\quad
       |S| \ge \frac{2 \mu_{n-1}^G}{\mu_1^G - \mu_{n-1}^G} \cdot |X|,$$
     with equality in each bound only if $|X| = |Y|$. The stated version omits the separation
     condition $e_{X, Y} = 0$ requiring that no edges of $G$ cross between $X$ and $Y$ (which is
     assumed in the cited results of Gu–Haemers [14, Lemma 2.3] and Gu–Liu [15, Lemma 2.2] and
     holds automatically in Section 3, `main.tex:381`, where $X$ and $Y$ partition the connected
     components of $G - S$).
   - **Verified counterexamples**:
     - `Papers.arxiv_2301_02981.disjointSets_literal_counterexample`
       (`Papers/arxiv_2301_02981/ErrataCounterexamples.lean`): on the 7-vertex connected
       non-complete graph `disjointSetsCounterexampleGraph` with cut $S = \{0\}$ ($\omega_{G-S}=2$)
       and partition $X = \{1,2,4\}$, $Y = \{3,5,6\}$, exact rational $LDL^\top$ certificates
       verify $\mu_1^G < 28/5$ and $\mu_6^G > 4/5$, refuting both stated inequalities
       simultaneously.
     - `Papers.arxiv_2301_02981.not_disjoint_cut_card_bounds_without_interedges_empty`
       (`Papers/arxiv_2301_02981/JoinAndCutBounds.lean`): refutes both inequalities on the
       regular connected 5-dimensional hypercube $Q_5 = P_2^{\Box 5}$ (`boxPower 5 (pathGraph 2)`).
   - **Sharp repair**: `Papers.arxiv_2301_02981.disjoint_cut_card_bounds`
     (`Papers/arxiv_2301_02981/JoinAndCutBounds.lean`) adds the separation hypothesis
     `G.interedges X Y = ∅` and proves both cardinality inequalities together with their
     `X.card = Y.card` necessary equality conditions, supporting all downstream proofs in
     `JoinAndCutBounds.lean` and `MainTheorem2.lean`.

2. **Complete-graph boundary case $G \cong K_n$ in Equation (2), Theorem 1.3, and Corollary 1.1 (`main.tex:137-159`, `arXiv:2301.02981v1`)**:
   - Under the paper's convention $\tau_{K_n} = \infty$ (`main.tex:116`), complete graphs $K_n$
     ($n \ge 2$) satisfy $\mu_1^{K_n} = \mu_{n-1}^{K_n} = n$, so the denominator
     $\mu_1^G - \mu_{n-1}^G$ in Equation `\eqref{equ:1-2}` vanishes unless $G \not\cong K_n$ is
     assumed. Moreover, in Corollary 1.1, interpreting $\tau_G / (\tau_G + 1)$ at
     $\tau_{K_n} = \infty$ via its continuous limit $1$ (`tauRatio ⊤ = 1`) yields equality
     $\mu_{n-1}^{K_n} = n = 1 \cdot \mu_1^{K_n}$ even though $\delta_{K_n} = n - 1 > n - 2$ places
     $K_n$ outside the stated extremal family $H \vee (n - \delta) K_1$ with $1 \le \delta \le n - 2$.
   - **Verified boundary witness**: `Papers.arxiv_2301_02981.completeGraph_fin_three_boundary_witness`
     (`Papers/arxiv_2301_02981/ErrataCounterexamples.lean`) certifies all of these properties on $K_3$.
   - **Sharp repair**: Equation `\eqref{equ:1-1}` and its equality characterization
     (`toughness_ge_gu_haemers_first`, `toughness_eq_gu_haemers_first_iff`) are proved
     unconditionally for all nontrivial connected graphs; Equation `\eqref{equ:1-2}` and its
     equality characterization (`toughness_ge_gu_haemers_second`,
     `toughness_eq_gu_haemers_second_iff`) are proved under the explicit hypothesis `G ≠ ⊤`; and
     Corollary 1.1 is proved both in finite real form under `G ≠ ⊤`
     (`algebraicConnectivity_le_realToughness_div_add_one_mul_maxLap`,
     `algebraicConnectivity_eq_realToughness_div_add_one_mul_maxLap_iff`) and unconditionally via
     `tauRatio G.toughness` (`algebraicConnectivity_le_tauRatio_toughness_mul_maxLap`,
     `algebraicConnectivity_eq_tauRatio_toughness_mul_maxLap_iff`, whose equality characterization
     explicitly records `G = ⊤ ∨ (...)`).

## Concrete Witnesses

- `cycleGraph_four_toughness_witness` (`MainTheorem1.lean`): 2-regular 4-cycle $C_4$ satisfying all
  hypotheses of Theorem 1.1 and the regular-graph specialization with $\xi = 1$, $\lambda = 2$, and
  $\tau_{C_4} = 1 \ge 1 / 2$.
- `starGraph_fin_one_fin_two_extremal_witness` (`MainTheorem2.lean`): 3-vertex path/star
  $K_1 \vee 2 K_1$ ($\delta = 1$, $n = 3$) attaining all three extremal equalities in Theorem 1.3
  and Corollary 1.1.
- `splitGraph_fin_two_fin_two_extremal_witness` (`MainTheorem2.lean`): 4-vertex split graph
  $K_2 \vee 2 K_1$ ($\delta = 2$, $n = 4$, connected left factor $H = K_2$) attaining all three
  extremal equalities with $\tau = 1$ and $\mu_3 = 2$.
- `completeBipartite_fin_two_fin_three_extremal_witness` (`MainTheorem2.lean`): 5-vertex complete
  bipartite graph $2 K_1 \vee 3 K_1 = K_{2,3}$ ($\delta = 2$, $n = 5$, disconnected left factor
  $H = 2 K_1$ with $\mu_1^H = 0 \ge 2 \cdot 2 - 5 = -1$) attaining all three extremal equalities
  with $\tau = 2 / 3$.
