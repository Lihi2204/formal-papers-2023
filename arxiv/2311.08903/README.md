# Cost Sharing under Private Costs and Connection Control on Directed Acyclic Graphs

Lean 4 formalization of *Cost Sharing under Private Costs and Connection Control on Directed Acyclic Graphs* by Tianyi Zhang, Dengji Zhao, Junyu Zhang, and Sizhe Gu (`arXiv:2311.08903`).

## Scope & Summary

This package formalizes the full model (Definitions 3.1–3.7 and 5.1), all three mechanisms (Algorithms 1–3), and all 14 compiled theorems (Theorems 4.1–4.8 and 5.3–5.8 under `acmart` section-shared numbering) of `arXiv:2311.08903` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms:

- **10 theorems proved faithfully:** all four theorems for the Shapley value based mechanism (Theorems 4.1–4.4), all four theorems for the Bird rule based mechanism (Theorems 4.5–4.8), and budget balance and positiveness for the shortest path based mechanism (Theorems 5.4 and 5.6).
- **4 key theorems in Section 5.1 refuted:** truthfulness (Theorem 5.3, failing on both the contractor side and the node side), individual rationality (Theorem 5.5), ranking (Theorem 5.7), and symmetry (Theorem 5.8) do **not** hold for Algorithm 3 on connected valid DAGs with strictly positive weights. Each claim is refuted unconditionally by a concrete 3-node, 2-contractor DAG counterexample proved to hold for every valid descending-depth ordering and every shortest-path tie-breaking rule.

## Source & Attribution

- **Title**: *Cost Sharing under Private Costs and Connection Control on Directed Acyclic Graphs*
- **Author(s)**: Tianyi Zhang, Dengji Zhao, Junyu Zhang, Sizhe Gu
- **Copyright**: Copyright © 2023 Tianyi Zhang, Dengji Zhao, Junyu Zhang, Sizhe Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.08903 (`arXiv:2311.08903`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2311_08903` | Top-level barrel re-exporting all six submodules. |
| `Papers.arxiv_2311_08903.Model` | Directed walks, DAGs (`Relation.Acyclic`), DAG minimum spanning arborescences (`minConnectCost_reachableNodes_eq_mstCostOfGraph`), report profiles, Definitions 3.1–3.7, second-price MST selection, and non-vacuity witness `connectedReportProfile_nonempty`. |
| `Papers.arxiv_2311_08903.ShapleyMechanism` | Cooperative cost-sharing game (`Cslib.GameTheory.CostSharingGame` and `shapleyValue`), Algorithm 1 (`shapleyMechanism`), and Theorems 4.1–4.4. |
| `Papers.arxiv_2311_08903.BirdMechanism` | Algorithm 2 (`birdMechanism`) and Theorems 4.5–4.8. |
| `Papers.arxiv_2311_08903.ShortestPathMechanism` | Node depth (Definition 5.1), Algorithm 3 (`shortestPathMechanismWith` and `shortestPathMechanism`), spanning guarantee, and Theorems 5.4 and 5.6. |
| `Papers.arxiv_2311_08903.ShortestPathRefutations` | Disproofs of Theorem 5.5 (individual rationality) and Theorem 5.3 (both contractor-side and node-side truthfulness) for Algorithm 3. |
| `Papers.arxiv_2311_08903.RankingSymmetryRefutations` | Disproofs of Theorem 5.7 (ranking) and Theorem 5.8 (symmetry) for Algorithm 3. |

## Formalized Results

### Definitions & Algorithms

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2311_08903.*`) |
| :--- | :--- |
| Definition 3.1 (`main.tex:127-129`) — Cost sharing mechanism | `CostSharingMechanism`, `CostSharingMechanism.contractorUtility` |
| Definition 3.2 (`main.tex:145-147`) — Truthfulness | `SatisfiesNodeTruthfulness`, `SatisfiesContractorTruthfulness`, `SatisfiesTruthfulness` |
| Definition 3.3 (`main.tex:151-153`) — Individual rationality (IR) | `SatisfiesIR` |
| Definition 3.4 (`main.tex:156-158`) — Budget balance (BB) | `SatisfiesBB` |
| Definition 3.5 (`main.tex:162-164`) — Ranking | `SatisfiesRanking` |
| Definition 3.6 (`main.tex:167-169`) — Positiveness | `SatisfiesPositiveness` |
| Definition 3.7 (`main.tex:172-174`) — Symmetry | `SatisfiesSymmetry` |
| Algorithm 1 (, `main.tex:197-232`) | `coalitionGame`, `shapleyMechanism` |
| Algorithm 2 (, `main.tex:306-333`) | `birdMechanism` |
| Definition 5.1 (`main.tex:394-396`) — Path length and node depth | `DirWalk.length`, `nodeDepth` |
| Algorithm 3 (, `main.tex:404-440`) | `spLoop`, `shortestPathMechanismWith`, `shortestPathMechanism` |

### Theorems

| Paper Theorem (`main.tex`) | Status | Lean Declaration (`Papers.arxiv_2311_08903.*`) |
| :--- | :--- | :--- |
| Theorem 4.1 (`main.tex:236-238`) — Shapley not truthful | Proved | `shapleyMechanism_not_truthful` |
| Theorem 4.2 (`main.tex:274-276`) — Shapley budget balance | Proved | `shapleyMechanism_budgetBalance` |
| Theorem 4.3 (`main.tex:281-283`) — Shapley positiveness | Proved | `shapleyMechanism_positiveness` |
| Theorem 4.4 (, `main.tex:288-291`) — Shapley IR | Proved | `shapleyMechanism_ir` (plus `shapleyMechanism_contractorTruthful`) |
| Theorem 4.5 (`main.tex:337-339`) — Bird not truthful | Proved | `birdMechanism_not_truthful` |
| Theorem 4.6 (`main.tex:360-362`) — Bird budget balance | Proved | `birdMechanism_budgetBalance` |
| Theorem 4.7 (`main.tex:367-369`) — Bird positiveness | Proved | `birdMechanism_positiveness` |
| Theorem 4.8 (`main.tex:375-377`) — Bird IR | Proved | `birdMechanism_ir` (plus `birdMechanism_contractorTruthful`) |
| Theorem 5.3 (`main.tex:495-497`) — Shortest path truthfulness | Refuted | `shortestPathMechanism_not_truthful`, `shortestPathMechanismWith_not_truthful`, `shortestPathMechanism_not_contractorTruthful`, `shortestPathMechanism_not_nodeTruthful` |
| Theorem 5.4 (`main.tex:541-543`) — Shortest path budget balance | Proved | `shortestPathMechanism_budgetBalance`, `shortestPathMechanismWith_budgetBalance` |
| Theorem 5.5 (`main.tex:549-551`) — Shortest path IR | Refuted | `shortestPathMechanism_not_ir`, `shortestPathMechanismWith_not_ir` |
| Theorem 5.6 (`main.tex:558-560`) — Shortest path positiveness | Proved | `shortestPathMechanism_positiveness`, `shortestPathMechanismWith_positiveness` |
| Theorem 5.7 (, `main.tex:566-569`) — Shortest path ranking | Refuted | `shortestPathMechanism_not_ranking`, `shortestPathMechanismWith_not_ranking` |
| Theorem 5.8 (`main.tex:577-579`) — Shortest path symmetry | Refuted | `shortestPathMechanism_not_symmetry`, `shortestPathMechanismWith_not_symmetry` |

## Refuted Key Results

All four refuted claims below are disproved under all standing model hypotheses (`ConnectedReportProfile`, strictly positive integer edge weights, two contractors, unique MSTs, and unique shortest paths), quantified universally over all valid descending-depth orderings and all valid shortest-path selectors, paired with the standing-hypothesis non-vacuity witness `Papers.arxiv_2311_08903.connectedReportProfile_nonempty`:

- **Theorem 5.3 (main.tex:495, arXiv:2311.08903)** (truthfulness of Algorithm 3): refuted by `Papers.arxiv_2311_08903.shortestPathMechanism_not_truthful` and `Papers.arxiv_2311_08903.shortestPathMechanismWith_not_truthful` (with both components individually refuted by `Papers.arxiv_2311_08903.shortestPathMechanism_not_contractorTruthful`, `Papers.arxiv_2311_08903.shortestPathMechanismWith_not_contractorTruthful`, `Papers.arxiv_2311_08903.shortestPathMechanism_not_nodeTruthful`, and `Papers.arxiv_2311_08903.shortestPathMechanismWith_not_nodeTruthful`).
- **Theorem 5.5 (main.tex:549, arXiv:2311.08903)** (individual rationality of Algorithm 3): refuted by `Papers.arxiv_2311_08903.shortestPathMechanism_not_ir` and `Papers.arxiv_2311_08903.shortestPathMechanismWith_not_ir`.
- **Theorem 5.7 (main.tex:566, arXiv:2311.08903)** (, ranking of Algorithm 3): refuted by `Papers.arxiv_2311_08903.shortestPathMechanism_not_ranking` and `Papers.arxiv_2311_08903.shortestPathMechanismWith_not_ranking`.
- **Theorem 5.8 (main.tex:577, arXiv:2311.08903)** (symmetry of Algorithm 3): refuted by `Papers.arxiv_2311_08903.shortestPathMechanism_not_symmetry` and `Papers.arxiv_2311_08903.shortestPathMechanismWith_not_symmetry`.

Downstream results not formalized (depend on refuted Theorem 5.3 / Theorem 5.5 / Theorem 5.7 / Theorem 5.8): None (the four refuted claims are terminal results in Section 5.1).

## Formalization Notes

1. **Initialization of $S_1$ in Algorithm 3 (`main.tex:427`, `arXiv:2311.08903`).** Line 12 of Algorithm 3 writes $S_1 = \emptyset$, whereas the surrounding definition (`main.tex:398`: "$S_i$ denote the set consisting of the source $s$, the nodes with the depths larger than $i$ and the nodes on their shortest paths") and Example 5.2 (, `main.tex:474`: "For node $G$, we get $S_G = \{s\}$") initialize $S_1 = \{s\}$. The formalization initializes `spInitState.visited := {none}`, matching `main.tex:398` and Example 5.2.

2. **Individual rationality of Algorithm 3 (Theorem 5.5, `main.tex:549-551`, `arXiv:2311.08903`).** Line 22 of Algorithm 3 (`main.tex:437`) sets $f(\theta') = A$ (the union of chosen shortest paths), rather than the winning contractor's minimum spanning tree. The proof sketch (`main.tex:553-555`) assumes the winning contractor incurs cost $c^{mst}_{j^*}$, but in general the selected edge set $A$ can cost strictly more than $c^{mst}_{j^*}$ (as already occurs in Example 5.2 at `main.tex:474-485`, where $c^{mst}_a = 40 < 41 = B = \mathrm{cost}(f(\theta'))$). On the 3-node, 2-contractor DAG in `ShortestPathRefutations.lean` with edges $(s, 0), (s, 1), (0, 2), (1, 2)$ and weights $(2, 8, 12, 10)$ for contractor 0 and $(2, 8, 12, 11)$ for contractor 1, we have $c^{mst}_0 = 20 < 21 = c^{mst}_1$, so contractor 0 wins with payment $21$, while node 2's shortest path from $s$ is $s \to 0 \to 2$ (cost 14) followed by $(s, 1)$ (cost 8), giving $\mathrm{cost}(f(\theta')) = 22 > 21$ and utility $u_0(\theta') = -1 < 0$. This is formalized in `Papers.arxiv_2311_08903.shortestPathMechanismWith_not_ir` and `Papers.arxiv_2311_08903.shortestPathMechanism_not_ir`.

3. **Truthfulness of Algorithm 3 (Theorem 5.3, `main.tex:495-497`, `arXiv:2311.08903`).** Both components of Definition 3.2 fail for Algorithm 3 (giving the combined disproofs `Papers.arxiv_2311_08903.shortestPathMechanism_not_truthful` and `Papers.arxiv_2311_08903.shortestPathMechanismWith_not_truthful`):
   - *Contractor truthfulness*: on the same 3-node DAG used for IR, contractor 0 obtains utility $-1$ when reporting truthfully, but can report uniform weight $100$ on every edge so that contractor 1 wins ($21 < 300$), raising contractor 0's utility to $0 > -1$ (`Papers.arxiv_2311_08903.shortestPathMechanism_not_contractorTruthful` and `Papers.arxiv_2311_08903.shortestPathMechanismWith_not_contractorTruthful`).
   - *Node truthfulness*: the proof sketch (`main.tex:513-539`) argues that cutting an outgoing edge from node $i$ cannot decrease $x_i$, overlooking that a node $i$ of larger depth can cut an outgoing edge $(i, j)$ to a shallower node $j$ without affecting $d(i, S_i)$ or $c^{mst}_{k^*}$ while increasing $d(j, S_j)$ and thus enlarging the normalizing denominator $B = \sum_v d(v, S_v)$. On the 3-node, 2-contractor DAG in `ShortestPathRefutations.lean` with edges $(s, 0), (0, 2), (2, 1), (s, 1)$ and weights $(1, 1, 1, 10)$ for contractor 0 and $(100, 100, 1000, 100)$ for contractor 1, node 2 (depth 2) pays $x_2 = \frac{2}{3}\cdot 300 = 200$ truthfully, whereas cutting $(2, 1)$ keeps all nodes connected and $c^{mst}_1 = 300$ unchanged, raises $d(1, S_1)$ from $1$ to $10$ (so $B$ rises from $3$ to $12$), and lowers node 2's share to $x_2 = \frac{2}{12}\cdot 300 = 50 < 200$ (`Papers.arxiv_2311_08903.shortestPathMechanism_not_nodeTruthful` and `Papers.arxiv_2311_08903.shortestPathMechanismWith_not_nodeTruthful`).

4. **Ranking (Theorem 5.7, , `main.tex:566-569`) and symmetry (Theorem 5.8, `main.tex:577-579`) of Algorithm 3 (`arXiv:2311.08903`).** Both properties constrain only the incoming edges (parents) of two nodes $i, j$ and not their outgoing edges. In Algorithm 3, however, a deeper descendant $w$ of $j$ is processed before $j$, placing $j$ into $S_j$ so that $d(j, S_j) = 0$ and $x_j = 0$, whereas a sibling $i$ with no deeper descendants pays strictly positively. On the 3-node, 2-contractor DAG in `RankingSymmetryRefutations.lean` with edges $(s, 0), (s, 1), (1, 2)$, contractor 0 weights $(c_0, 2, 1)$, and contractor 1 weights $(10 c_0, 20, 10)$, nodes $0$ and $1$ share the exact parent set $\{s\}$: taking $c_0 = 1 < 2$ gives $x_0 = 10 > 0 = x_1$ (refuting ranking in `Papers.arxiv_2311_08903.shortestPathMechanism_not_ranking` and `Papers.arxiv_2311_08903.shortestPathMechanismWith_not_ranking`), and taking $c_0 = 2$ gives $x_0 = 20 \neq 0 = x_1$ (refuting symmetry in `Papers.arxiv_2311_08903.shortestPathMechanism_not_symmetry` and `Papers.arxiv_2311_08903.shortestPathMechanismWith_not_symmetry`).
