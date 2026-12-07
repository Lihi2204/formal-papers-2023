# Generalized Stepwise Transmission Irregular Graphs (`arXiv:2306.05699`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Generalized stepwise transmission irregular graphs* by Yaser Alizadeh, Sandi Klavžar, and Zohre Molaee (`arXiv:2306.05699`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing *Generalized stepwise transmission irregular graphs* (`arXiv:2306.05699`, `main.tex`).

### 1. Theorem 2.1(i): Twin-Freeness vs. True-Twin-Freeness

- **Source location**: `main.tex`, Section 2, lines 181, 186, and 194 (Theorem 2.1(i)).
- **Source statement**: Line 181 defines vertices $u$ and $v$ of $G$ to be *twins* if for every $w \in V(G) \setminus \{u, v\}$, $uw \in E(G)$ if and only if $vw \in E(G)$, explicitly noting: *"Note that in our definition of twin vertices we put no condition whether $u$ and $v$ are adjacent."* Theorem 2.1(i) then states that every $k$-STI graph ($k \ge 1$) is a bipartite, twin-free graph.
- **Note**: In the proof (line 194), showing $\mathrm{Tr}_G(u) = \mathrm{Tr}_G(v)$ for twins $u$ and $v$ contradicts $\lvert \mathrm{Tr}_G(u) - \mathrm{Tr}_G(v) \rvert = k \ge 1$ only when $uv \in E(G)$ (adjacent, or *true*, twins). Non-adjacent (*false*) twins share the same distance profile and therefore have equal transmissions without forming an edge of $G$, so they do not violate the $k$-STI condition.
- **Formalized counterexamples (all standing paper hypotheses satisfied)**:
  Every complete bipartite graph $K_{p,q}$ with $p > q \ge 1$ is connected, finite, simple, bipartite, and $(p-q)$-STI (`isKSTI_completeBipartiteGraph`), yet any two vertices in the size-$p$ part (when $p \ge 2$) or size-$q$ part (when $q \ge 2$) are non-adjacent false twins:
  - $K_{3,2}$ is a $1$-STI graph that is not twin-free (`Papers.arxiv_2306_05699.completeBipartiteGraph_three_two_isKSTI_and_not_isTwinFree` in `Properties.lean`).
  - $K_{4,2}$ is a $2$-STI graph that is not twin-free (`Papers.arxiv_2306_05699.completeBipartiteGraph_four_two_isKSTI_and_not_isTwinFree` in `Properties.lean`).
  - Likewise, $P_3 \cong K_{2,1}$ ($1$-STI) and $K_{1,3} \cong K_{3,1}$ ($2$-STI) contain false twins in their larger bipartition classes.
- **Formalization**: Replace unrestricted twin-freeness (`IsTwinFree`) in Theorem 2.1(i) with true-twin-freeness (`IsTrueTwinFree`, forbidding adjacent twins `SimpleGraph.IsTrueTwin`). This sharp conclusion holds for every $k$-STI graph and is proved in `Papers.arxiv_2306_05699.not_isTrueTwin_of_isKSTI` (`Basic.lean`) and `Papers.arxiv_2306_05699.IsKSTI.isTrueTwinFree` (`Properties.lean`).

## Source & Attribution

- **Title**: *Generalized stepwise transmission irregular graphs*
- **Author(s)**: Yaser Alizadeh, Sandi Klavžar, Zohre Molaee
- **Copyright**: Copyright © 2023 Yaser Alizadeh, Sandi Klavžar, Zohre Molaee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.05699 (`arXiv:2306.05699v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, lemma, proposition, theorem, corollary, and figure witness from `main.tex` is formalized and proved inside `namespace Papers.arxiv_2306_05699` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms, conjectures, or unproved hypotheses.

Two source details are handled explicitly:

1. **Theorem 2.1(i) (`IsTrueTwinFree`)**: In the source paper, twin vertices are defined without requiring adjacency, under which false twins in $K_{3,2}$ and $K_{4,2}$ have equal transmission without forming an edge. The formalization proves `IsKSTI.isTrueTwinFree` (no adjacent twins) and verifies the $K_{3,2}$ and $K_{4,2}$ counterexamples to unrestricted twin-freeness; see `## Formalization Notes`.
2. **Proposition 4.4 ($G_{n,r}$)**: The definition of $G_{n,r}$ refers to the vertex $v_{n-r} \in \{v_1, \dots, v_n\}$, which carries the natural vertex-index condition $1 \le n - r$ (equivalently $r \le n - 1$).

## Module Map & Result Correspondence

| Module | Source Items | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2306_05699`](Papers/arxiv_2306_05699/) | Top-level umbrella | Re-exports all 6 paper modules |
| [`Basic.lean`](Papers/arxiv_2306_05699/Basic.lean) | Defs of $I(e)$, $k$-STI, twin-free; Thm 1.1; Fig. 1; Sec. 2 $K_{p,q}$ | `transmissionImbalance`, `IsKSTI`, `IsGeneralizedSTI`, `IsTwinFree`, `IsTrueTwinFree`, `entringer_transmission_sub_eq`, `entringer_transmissionImbalance`, `isKSTI_completeBipartiteGraph`, `fig1TwoSTIGraph`, `isKSTI_fig1TwoSTIGraph`, `fig1ThreeSTIGraph`, `isKSTI_fig1ThreeSTIGraph` |
| [`Properties.lean`](Papers/arxiv_2306_05699/Properties.lean) | Thm 2.1(i)–(iv); Thm 2.2; Cor. 2.3 | `IsKSTI.isBipartite`, `IsKSTI.isTrueTwinFree`, `completeBipartiteGraph_three_two_isKSTI_and_not_isTwinFree`, `completeBipartiteGraph_four_two_isKSTI_and_not_isTwinFree`, `IsKSTI.even_card_add`, `IsKSTI.card_mod_two`, `IsKSTI.not_isBridge_of_two_le_minDegree`, `IsKSTI.isEdgeConnected_two`, `IsKSTI.isVertexConnected_two_or_iso`, `isKSTI_pathGraph_three`, `isKSTI_completeBipartiteGraph_one_three`, `IsKSTI.le_card_sub_two`, `IsKSTI.eq_card_sub_two_iff`, `maxOrder_bound_and_eq`, `IsTree.isKSTI_iff` |
| [`Diameter.lean`](Papers/arxiv_2306_05699/Diameter.lean) | Thm 2.4 | `IsKSTI.two_le_diam_of_five_le_card`, `IsKSTI.diam_le_of_five_le_card`, `IsKSTI.diam_eq_two_iff`, `diameter_bounds_and_eq` |
| [`CartesianProduct.lean`](Papers/arxiv_2306_05699/CartesianProduct.lean) | Eq. (1); Thm 3.1 | `dist_boxProd`, `transmission_boxProd`, `isKSTI_boxProd_iff` |
| [`GluedFamilies.lean`](Papers/arxiv_2306_05699/GluedFamilies.lean) | Prop. 4.1; Fig. 2; $2C_4(0)$ witness; Prop. 4.4; Fig. 5 | `IsTransmissionRegular`, `isTransmissionRegular_cycleGraph`, `transmission_onePointUnionPower_mk`, `isKSTI_onePointUnionPower`, `isKSTI_onePointUnionPower_cycleGraph`, `isKSTI_two_cycleGraph_four`, `two_cycleGraph_four_card_and_diam`, `gnrGraph`, `isKSTI_gnrGraph` |
| [`CycleChainFamilies.lean`](Papers/arxiv_2306_05699/CycleChainFamilies.lean) | Prop. 4.2 & Fig. 3 ($\Gamma_{p,q}$); Prop. 4.3 & Fig. 4 ($H_{p,q}$) | `gammaGraph`, `isKSTI_gammaGraph`, `hpqGraph`, `isKSTI_hpqGraph` |
