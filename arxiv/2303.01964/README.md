# On the Maximum Number of Connected Induced Subgraphs of a Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2303.01964v1` by Audace A. V. Dossou-Olory, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or conditional
hypotheses.

## Formalization Notes

### 1. Boundary Case $b = n - 2$ in the Definition of $J_{n, b}$ and Theorem 2.5

- **Source location**: `main.tex`, Section 2, lines 306–319
  (definition of $J_{n, b}$, Theorem 2.5, and its proof), `arXiv:2303.01964v1`.
- **Source statement**: For positive integers $b, n$, line 306 defines $J_{n, b}$ for $b < n - 2$
  by identifying one vertex of $K_{n - b}$ with the central vertex of $S_{b + 1}$, and for
  $b = n - 2$ by inserting one vertex into an edge of $S_{n - 1}$. Theorem 2.5 states that for a
  graph $G \neq J_{n, b}$ of order $n$ with $b$ bridges, $\eta(G) < \eta(J_{n, b})$ (characterizing
  the unique extremal graph maximizing $\eta(G)$ in the class of order-$n$ graphs with $b$ bridges;
  see lines 70, 97, and 316–319).
- **Discrepancy note**:
  1. In the proof of Theorem 2.5 (lines 316–318), repeated application of Lemma 1 with $M = uv$
     reduces connected graphs with $b$ bridges to graphs in which every bridge is a pendant edge,
     and then invokes the characterization of connected order-$n$ graphs with $b$ pendant vertices
     from [4, 6]. For **pendant vertices** on connected graphs of order $n \ge 4$, $J_{n, n - 2}$
     (`Papers.arxiv_2303_01964.subdividedStarGraph n`) indeed has $n - 2$ pendant vertices and
     uniquely maximizes $\eta(G)$
     (`Papers.arxiv_2303_01964.connectedInducedSubgraphCount_lt_subdividedStarGraph_of_pendantVertexCount`).
  2. For **bridges**, however, inserting one vertex into an edge of $S_{n - 1}$ produces a tree of
     order $n$, whose central edge between the two non-pendant vertices is an additional bridge.
     Consequently, for every $n \ge 3$, $J_{n, n - 2}$ has $n - 1$ bridges rather than $n - 2$
     bridges (`Papers.arxiv_2303_01964.bridgeCount_subdividedStarGraph`), so $J_{n, n - 2}$ does
     not belong to the class of order-$n$ graphs with $n - 2$ bridges. Moreover, no connected
     simple graph of order $n \ge 3$ has $n - 2$ bridges
     (`Papers.arxiv_2303_01964.bridgeCount_ne_sub_two_of_connected`; see also
     `Papers.arxiv_2303_01964.exists_nonPendantBridge_of_pendantVertexCount_eq_sub_two`).
  3. Meanwhile, at $b = n - 1$ ($n \ge 2$, trees), the clique-star formula ($K_1$ identified with
     the center of $S_n$, i.e. $S_n$) is omitted from line 306 even though trees of order $n$ have
     $n - 1$ bridges.
- **Concrete Lean counterexample (`n = 5, b = 3 = n - 2`)**:
  In `Papers/arxiv_2303_01964/BridgeExtremal.lean` (`namespace Papers.arxiv_2303_01964`):
  - `bridgeCount_subdividedStarGraph_five : bridgeCount (subdividedStarGraph 5) = 4` and
    `bridgeCount_subdividedStarGraph_five_ne_three : bridgeCount (subdividedStarGraph 5) ≠ 5 - 2`
    verify on `SimpleGraph (Fin 5)` ($n = 5 > 2$, $b = 3 > 0$, $b = n - 2$) that $J_{5, 3}$ has $4$
    bridges rather than $3$.
  - `not_bridgeCount_eq_three_of_connected_fin_five` verifies that no connected simple graph on
    `Fin 5` has $3$ bridges.
- **Amended statements proved in `Papers/arxiv_2303_01964/BridgeExtremal.lean`**:
  - **Main regime $b < n - 2$ and tree regime $b = n - 1$ ($n \ge 2$)**:
    `connectedInducedSubgraphCount_lt_cliqueStarGraph_of_bridgeCount` proves that
    `cliqueStarGraph n b` (which has order $n$ and $b$ bridges by `bridgeCount_cliqueStarGraph`)
    uniquely maximizes $\eta(G)$ over all simple graphs of order $n$ with $b$ bridges whenever
    $b + 2 < n$ or ($2 \le n$ and $b = n - 1$).
  - **Boundary regime $b = n - 2$ ($n \ge 3$)**:
    Over all simple graphs of order $n \ge 3$ with $n - 2$ bridges (all of which are disconnected
    two-component forests), `starDisjointSingleton n` ($S_{n - 1} \sqcup K_1$) has order $n$ and
    $n - 2$ bridges (`bridgeCount_starDisjointSingleton`) and uniquely maximizes $\eta(G)$ within
    the class (`connectedInducedSubgraphCount_lt_starDisjointSingleton_of_bridgeCount_eq_sub_two`,
    instantiated non-degenerately on `pathThreeDisjointEdgeFive` = $P_3 \sqcup K_2$ at $n = 5$). In
    addition, because $2^{n - 2} + n - 1 < 3 \cdot 2^{n - 3} + n$, every simple graph $G$ of order
    $n \ge 3$ with $n - 2$ bridges also satisfies the strict numerical inequality
    $\eta(G) < \eta(J_{n, n - 2})$
    (`connectedInducedSubgraphCount_lt_subdividedStarGraph_of_bridgeCount_eq_sub_two`).

## Source & Attribution

- **Title**: *On the maximum number of connected induced subgraphs of a graph*
- **Author(s)**: Audace A. V. Dossou-Olory
- **Copyright**: Copyright © 2023 Audace A. V. Dossou-Olory (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.01964 (`arXiv:2303.01964v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a finite simple graph $G$, let $\eta(G)$ (`connectedInducedSubgraphCount G`) denote the number
of vertex subsets $S \subseteq V(G)$ whose induced subgraph $G[S]$ is connected, and let
$\eta(G)_u$ (`connectedInducedSubgraphCountAt G u`) denote the number of connected induced
subgraphs containing $u \in V(G)$. All declarations live in `namespace Papers.arxiv_2303_01964`
and state every graph invariant on upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.induce`, `SimpleGraph.minDegree`,
`SimpleGraph.indepNum`, `SimpleGraph.vertexCoverNum`, `SimpleGraph.chromaticNumber`,
`SimpleGraph.turanGraph`, `SimpleGraph.starGraph`, `SimpleGraph.IsBridge`,
`SimpleGraph.vertexConnectivity`, `SimpleGraph.edgeConnectivity`, and `SimpleGraph.glue`).

Every proposition, lemma, and theorem of `arXiv:2303.01964v1` is formalized under standard Lean
axioms:

1. **Minimum degree (`Proposition 2.1`, )**: Among simple graphs of order $n$
   and minimum degree $\delta$, $G_{n, \delta}$ (`extremalMinDegGraph n δ`) uniquely maximizes
   $\eta(G)$ (`connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_minDegree`).
2. **Independence number and vertex cover number (`Proposition 2.2`)**: Among simple graphs of
   order $n$ and independence number $\alpha$ (respectively vertex cover number $\beta$),
   $H_{n, \alpha} = K_{n - \alpha} \vee \overline{K_\alpha}$ (`splitCompleteGraph n α`,
   respectively `splitCompleteGraph n (n - β)`) uniquely maximizes $\eta(G)$
   (`connectedInducedSubgraphCount_lt_splitCompleteGraph_of_indepNum`,
   `connectedInducedSubgraphCount_lt_splitCompleteGraph_of_vertexCoverNum`), proved via Gallai's
   identity $\alpha(G) + \beta(G) = |V(G)|$ (`indepNum_add_vertexCoverNum`).
3. **Vertex connectivity and edge connectivity (`Theorem 2.3`, )**: Among
   simple graphs of order $n$ and vertex connectivity $c$ (respectively edge connectivity
   $e < n - 1$), $G_{n, c}$ (respectively $G_{n, e}$) uniquely maximizes $\eta(G)$
   (`connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_vertexConnectivity`,
   `connectedInducedSubgraphCount_lt_extremalMinDegGraph_of_edgeConnectivity`).
4. **Chromatic number (`Theorem 2.4`)**: Among simple graphs of order $n$ and chromatic number $l$,
   the Turán graph $T_{n, l}$ (`SimpleGraph.turanGraph n l`) uniquely maximizes $\eta(G)$
   (`connectedInducedSubgraphCount_lt_turanGraph_of_chromaticNumber`).
5. **Single-branch gluing inequality (`Lemma 1`, , Figure 1)**: Given finite
   simple graphs $L, M, R$ with $L, R$ nontrivial and connected, $l \in V(L)$, $r \in V(R)$, and
   $u \ne v$ in $V(M)$, re-gluing both $L$ and $R$ at $u$ ($G'$) or both at $v$ ($G''$) strictly
   increases $\eta$ over gluing $L$ at $u$ and $R$ at $v$ ($G$)
   (`singleBranch_connectedInducedSubgraphCount_gt`).
6. **Number of bridges (`Theorem 2.5`)**:
   - For $b < n - 2$ (and also for trees $b = n - 1$, $n \ge 2$), the clique-star graph $J_{n, b}$
     (`cliqueStarGraph n b`, isomorphic via `cliqueStarGraphIsoGlue` to $K_{n - b}$ glued at one
     vertex to $S_{b + 1}$) has $b$ bridges (`bridgeCount_cliqueStarGraph`) and uniquely maximizes
     $\eta(G)$ among all simple graphs of order $n$ with $b$ bridges
     (`connectedInducedSubgraphCount_lt_cliqueStarGraph_of_bridgeCount`).
   - At the boundary parameter $b = n - 2$ ($n \ge 3$), the subdivided star $J_{n, n - 2}$
     (`subdividedStarGraph n`, which uniquely maximizes $\eta$ for $n - 2$ pendant vertices on
     connected graphs when $n \ge 4$) is a tree with $n - 1$ bridges rather than $n - 2$ bridges,
     and no connected graph of order $n \ge 3$ has $n - 2$ bridges
     (`bridgeCount_ne_sub_two_of_connected`). Over all simple graphs of order $n \ge 3$ with
     $n - 2$ bridges, $S_{n - 1} \sqcup K_1$ (`starDisjointSingleton n`) uniquely maximizes
     $\eta(G)$ within the class
     (`connectedInducedSubgraphCount_lt_starDisjointSingleton_of_bridgeCount_eq_sub_two`), and
     every such graph also satisfies $\eta(G) < \eta(J_{n, n - 2})$
     (`connectedInducedSubgraphCount_lt_subdividedStarGraph_of_bridgeCount_eq_sub_two`); see
     `## Formalization Notes`.

## Module Overview

| Module | Source correspondence (`arXiv:2303.01964v1`) | Contents |
|:--- |:--- |:--- |
| `ConnectedInducedSubgraphs.lean` | Section 1; Section 2 preliminaries | Invariants $\eta(G)$ (`connectedInducedSubgraphCount`) and $\eta(G)_u$ (`connectedInducedSubgraphCountAt`), isomorphism and induced-subgraph transport, vertex-deletion split, strict spanning-subgraph monotonicity, closed forms on $K_n$, $\overline{K_n}$, $S_n$, and disconnected upper bound |
| `DegreeConnectivity.lean` | Section 1 (lines 79–84); Proposition 2.1; Theorem 2.3 | Extremal graph $G_{n, d}$ (`extremalMinDegGraph`), component-increase characterizations of vertex and edge connectivity, unique maximization for minimum degree, vertex connectivity, and edge connectivity, and joint $C_4$ witness |
| `IndependenceColoring.lean` | Section 1 (lines 79–87); Proposition 2.2; Theorem 2.4 | Gallai's identity, split complete graph $H_{n, \alpha}$ (`splitCompleteGraph`), complete multipartite count identity, dyadic convexity, and unique maximization for independence, vertex cover, and chromatic numbers |
| `PendantFamilies.lean` | Section 2 (lines 304–306) | Pendant vertices (`pendantVertexSet`, `pendantVertexCount`), pendant edges (`IsPendantEdge`), canonical families `cliqueStarGraph` (gluing isomorphism `cliqueStarGraphIsoGlue`), `subdividedStarGraph`, and `starDisjointSingleton`, and exact $\eta$-counts |
| `PendantExtremal.lean` | Section 2 (lines 317–318, $b < n - 2$ and $b = n - 1$) | Core-attachment supergraphs and unique maximization of $\eta(G)$ over connected graphs of order $n$ with $b$ pendant vertices (`connectedInducedSubgraphCount_lt_cliqueStarGraph_of_pendantVertexCount`) |
| `PendantDoubleStar.lean` | Section 2 (lines 306, 317–318, $b = n - 2$) | Double-star classification at $b = n - 2$ pendant vertices, unique maximization by `subdividedStarGraph`, existence of a non-pendant bridge (`exists_nonPendantBridge_of_pendantVertexCount_eq_sub_two`), and `Fin 6` witness |
| `SingleBranch.lean` | Section 2, Lemma 1 (, lines 196–299, Figure 1) | Single-branch glued graphs via `SimpleGraph.glue`, unified two-point attachment count formula, strict inequality $\eta(G') > \eta(G) \lor \eta(G'') > \eta(G)$, and concrete witness |
| `BridgeFamilies.lean` | Section 1 (line 83); Section 2 (lines 304–319) | `bridgeSet` and `bridgeCount`, component-increase bridge characterization, bridge-cut decomposition, tree/connected bridge bounds, impossibility of $n - 2$ bridges on connected graphs, and exact bridge counts of extremal families |
| `BridgeExtremal.lean` | Section 2, Theorem 2.5 (lines 310–319) | $M = K_2$ pendantization step, unique maximization of $\eta(G)$ for $b < n - 2$ and $b = n - 1$ bridges (`cliqueStarGraph`), boundary $b = n - 2$ within-class maximizer (`starDisjointSingleton`) and inequality against `subdividedStarGraph`, and `Fin 5` witnesses |
