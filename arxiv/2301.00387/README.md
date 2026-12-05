# Formalization of *Exactly Hittable Interval Graphs* (`arXiv:2301.00387`)

This package formalizes S.M. Dhannya, N.S. Narayanaswamy, and K.K. Nisha, *Exactly Hittable Interval Graphs* (`arXiv:2301.00387`, DOI `10.46298/dmtcs.10762`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero megatheorem axioms, and zero conjecture axioms.

**Scope summary:** All sound definitions and true results of the paper — including **Theorem 3 (`thm:EHIHeqEHIG`)**, the recognition algorithm **`isEHIG`** (`sec:algoEHIG`, **Lemma 6**), **Lemma 7 (`lem:PropEH`)**, **Theorem 4 (`thm:Hierarchy`)**, **Observation 1 (`obs:UGEHH`)**, the Gilmore–Hoffman characterization (**Theorem 5 (`thm:linord`)**), twin-deduplication invariance (**Observation (`obs:imp1`)**), **Lemma 1 (`lem:canonEqIntGraph`)**, **Lemma 2 (`lem:necFbIntGraph`)**, **Observation (`obs:lastclique`)**, **Observation (`obs:minCCindSet`)**, **Lemma 3 (`lem:forbonefour`)**, and **Observation (`obs:ccatleast2`)** — are proved unconditionally under standard Lean axioms. Conversely, **Theorem 2 (`thm:EHInterGraphs`)** (the $\mathcal{F}$-free sufficiency direction and biconditional characterization) and four intermediate Section 3 claims (**Algorithm 1 (`algo:constructP`)** progress/termination, **Lemma 4 (`lem:forbtwofive`)**, **Lemma 5 (`claim:forbgeneral`)**, and **Claim 1** at `main.tex:521-523`) do not hold even for finite, connected, twin-free, $\mathcal{F}$-free interval graphs; each is disproved by an explicit, compiling counterexample theorem under standard Lean axioms in `Counterexamples.lean` (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Exactly Hittable Interval Graphs*
- **Author(s)**: S.M. Dhannya, N.S. Narayanaswamy, K.K. Nisha
- **Copyright**: Copyright © 2023 S.M. Dhannya, N.S. Narayanaswamy, K.K. Nisha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.00387 (`arXiv:2301.00387`); DOI: https://doi.org/10.46298/dmtcs.10762
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

1. **Theorem 2 (`thm:EHInterGraphs`, `main.tex:104-106`, `arXiv:2301.00387`)**: Disproved by `Papers.arxiv_2301_00387.not_thm_EHInterGraphs` and `Papers.arxiv_2301_00387.not_thm_EHInterGraphs_connected_twinFree` via the 9-vertex connected, twin-free, $\mathcal{F}$-free interval graph `G_9` (`[0,0], [0,1], [0,4], [1,2], [1,5], [2,3], [3,4], [4,5], [5,5]`), which admits no ordered clique partition and hence no exactly hittable interval representation over any linear order.
2. **Algorithm 1 (`algo:constructP`, `main.tex:339-369`, `arXiv:2301.00387`)**: Loop-progress/termination assumption disproved by `Papers.arxiv_2301_00387.not_algo1_always_advances` on the 6-vertex connected, twin-free, $\mathcal{F}$-free `EHIG` `G_6` (`[0,0], [0,2], [1,1], [1,3], [2,2], [3,3]`), where every valid initialization gives `r₁ = 2 < 3`, `r₁' = 1`, and every candidate in `Q_{r₁} \ Q_{r₁'}` terminates again at `Q_{r₁}`.
3. **Lemma 4 (`lem:forbtwofive`, `main.tex:396-398`, `arXiv:2301.00387`) and Lemma 5 (`claim:forbgeneral`, `main.tex:455-457`, `arXiv:2301.00387`)**: Disproved by `Papers.arxiv_2301_00387.not_lem_forbtwofive` and `Papers.arxiv_2301_00387.not_claim_forbgeneral` on the 6-vertex connected, twin-free, $\mathcal{F}$-free `EHIG` double star `S_{2,2}` (`[0,0], [0,2], [1,1], [2,4], [3,3], [4,4]`), on which Algorithm 1 terminates cleanly in one step with path `P = [1, 3]` and both `|C(N[1])| = 3` and `|C(N[3])| = 3`.
4. **Claim 1 (`main.tex:521-523`, `arXiv:2301.00387`, $|K_{i-1} \cap K_i \cap K_{i+1}| \le 1$)**: Disproved by `Papers.arxiv_2301_00387.not_claim_triple_inter_le_one` on the 7-vertex connected, twin-free, $\mathcal{F}$-free `EHIG` `G_7` (`[0,0], [0,1], [0,2], [1,4], [2,4], [3,3], [4,4]`), on which Algorithm 1 terminates cleanly with ordered clique cover `K = [Q_0, Q_2, Q_3, Q_4]` satisfying `3, 4 ∈ K_1 ∩ K_2 ∩ K_3` (`|K_1 ∩ K_2 ∩ K_3| = 2 > 1`).

**Downstream results not formalized (depend on refuted `thm:EHInterGraphs`, `algo:constructP`, `lem:forbtwofive`, `claim:forbgeneral`, and the triple-intersection `Claim 1`)**: The unnumbered Section 3 construction of the disjoint clique partition $\mathcal{B} = \{B_1, \dots, B_{\alpha'}\}$ and its associated hitting-point derivation (`main.tex:528-616`), which relies directly on the refuted `|C(N[v])| = 3` uniqueness and triple-intersection claims to prove the false $\mathcal{F}$-free $\Rightarrow$ `EHIG` implication of Theorem 2. By contrast, **Theorem 3 (`thm:EHIHeqEHIG`)**, the recognition algorithm **`isEHIG`** (**Lemma 6**), **Lemma 7 (`lem:PropEH`)**, and **Theorem 4 (`thm:Hierarchy`)** are mathematically true independently of Theorem 2 and are proved unconditionally in this formalization.

## Formalization Notes

- **Theorem 2 (`thm:EHInterGraphs`, `main.tex:104-106`, `arXiv:2301.00387`)**: While the forward direction ($\text{EHIG} \Rightarrow \mathcal{F}\text{-free}$, `lem:necFbIntGraph`) holds unconditionally (`Papers.arxiv_2301_00387.lem_necFbIntGraph`, strengthened to arbitrary linear orders in `Papers.arxiv_2301_00387.not_linearOrder_eh_of_containsForbiddenStructure`), the converse does not hold. In `Papers.arxiv_2301_00387.counterexampleG9`, every vertex's open neighborhood is covered by at most 3 cliques and the whole graph is covered by 4 cliques (`{0,1,2}`, `{3,4,5}`, `{6,7}`, `{8}`), so no induced path on $k \ge 1$ vertices has an independent set of size $k + 3$ in its open neighborhood. Nevertheless, any ordered clique partition assigns adjacent vertices `2` and `4` either the same index $c$ (forcing the 4-element independent set `{0, 3, 6, 8}` into the 3 indices $\{c-1, c, c+1\}$) or consecutive indices $\{c, c+1\}$ (forcing the 3-element independent set `{1, 5, 7}` of common neighbors into $\{c, c+1\}$). Thus `G_9` admits no exactly hittable interval representation (`Papers.arxiv_2301_00387.not_thm_EHInterGraphs`, `Papers.arxiv_2301_00387.not_thm_EHInterGraphs_connected_twinFree`, `Papers.arxiv_2301_00387.counterexampleG9_not_linearOrder_eh`).
- **Algorithm 1 (`algo:constructP`, `main.tex:339-369`, `arXiv:2301.00387`)**: In the while loop (`main.tex:355-364`), selecting $v_i \in Q_r^{i-1} \setminus Q_{r'}^{i-1}$ of maximum right endpoint need not strictly advance $Q_r^i$ past $Q_r^{i-1}$. On `Papers.arxiv_2301_00387.counterexampleG6`, the unique vertex reaching $Q_3$ from $Q_2$ (vertex `3`) also belongs to $Q_1 = Q_{r'}^1$, leaving only vertex `4` in $Q_2 \setminus Q_1$, whose right endpoint is still $Q_2$ (`Papers.arxiv_2301_00387.not_algo1_always_advances`, `Papers.arxiv_2301_00387.algo1_stalls_on_G6`).
- **Lemma 4 (`lem:forbtwofive`, `main.tex:396-398`) and Lemma 5 (`claim:forbgeneral`, `main.tex:455-457`, `arXiv:2301.00387`)**: In the proof of `lem:forbtwofive` (`main.tex:439`), the unique vertices of the five cliques in $C(N[v_i]) \cup C(N[v_{i+1}])$ need not lie outside $\{v_i, v_{i+1}\}$ and need not form an independent set of size 5 in $N(P)$: on `Papers.arxiv_2301_00387.doubleStarS22`, the shared middle clique $Q_2 = \{1, 3\}$ consists precisely of the two path vertices `v_1 = 1` and `v_2 = 3`, so $N(\{1, 3\}) = \{0, 2, 4, 5\}$ has independence number $4 < 2 + 3 = 5$ even though $|C(N[1])| = |C(N[3])| = 3$ (`Papers.arxiv_2301_00387.not_lem_forbtwofive`, `Papers.arxiv_2301_00387.not_claim_forbgeneral`).
- **Claim 1 (`main.tex:521-523`, `arXiv:2301.00387`)**: Even when Algorithm 1 terminates cleanly with $|C(N[v_1])| = 2$, three consecutive cliques of $\mathcal{K}$ can share two distinct vertices (`Papers.arxiv_2301_00387.not_claim_triple_inter_le_one` on `counterexampleG7`).
- **Proof of Lemma 3 (`lem:forbonefour`, `main.tex:386-393`)**: The source proof argues that picking one unique vertex from each clique in $C(N[v])$ yields an independent set; however, unique vertices of non-adjacent cliques in $C(N[v])$ can still be adjacent via an omitted intermediate clique. The statement itself is true and is proved directly via greedy minimum-right-endpoint clique-cover / independent-set duality on $N[v]$ (`Papers.arxiv_2301_00387.lem_closedNeighborhood_cliqueCover_le_three`).
- **Direct proof of Theorem 3 (`thm:EHIHeqEHIG`, `main.tex:120-122`)**: Rather than routing through the refuted Section 3 path construction, we prove `Papers.arxiv_2301_00387.thm_ehig_iff_canonical_eh` directly for every finite interval graph and every valid maximal-clique ordering `Q`: first characterizing `EHIG` via ordered clique partitions (`Papers.arxiv_2301_00387.ehig_iff_hasOrderedCliquePartition`), then minimizing total clique-index variation on minimum-size witnessed partitions to achieve strict monotonicity (`Papers.arxiv_2301_00387.exists_strictMono_min_witnessedPartition`), maximizing the vertex-block weight sum so every block is hit identically by one of the four point types of `H_G`, and lifting across connected components.
- **Section 3.1 algorithm `isEHIG` (`main.tex:628-640`)**: We prove both the equivalence between exact hittability and MMSC feasibility at multiplicity 1 (`Papers.arxiv_2301_00387.isExactlyHittable_iff_hasMMSCBound_one`) and the soundness/completeness of a computable dynamic-programming exact-hitting-set decider (`Papers.arxiv_2301_00387.decideExactHittingSet`, `Papers.arxiv_2301_00387.lem_isEHIG_iff`), keeping the entire formalization self-contained under standard Lean axioms.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2301_00387.Defs` | Hypergraph hitting sets, discrete & linear-order interval models, proper interval graphs, `EHIG`, forbidden family $\mathcal{F}$, maximal-clique orderings, twin-freeness, clique covers, and `OrderedCliquePartition`. |
| `Papers.arxiv_2301_00387.Preliminaries` | Observation 1 (`obs:UGEHH`) for general graphs and connected chordal graphs (reusing `PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree` and `SubtreeModel`), Gilmore–Hoffman (**Theorem 5 (`thm:linord`)**), twin reduction (`obs:imp1`), and `EHIG ↔ HasOrderedCliquePartition`. |
| `Papers.arxiv_2301_00387.CanonicalModel` | Section 2 gadget construction `canonicalIntervalModel` ($H_G$), **Lemma 1 (`lem:canonEqIntGraph`)**, twin-free endpoint injectivity, and exact hit-set formulas for zero, bridge, left-wing, and right-wing points. |
| `Papers.arxiv_2301_00387.MonotonePartition` | Minimum-size witnessed partitions, betweenness lemma, un-crossing swap, and existence of strictly monotone clique witnesses (`exists_strictMono_min_witnessedPartition`). |
| `Papers.arxiv_2301_00387.CanonicalEquiv` | Right-shift weight maximization, connected-component lifting, and unconditional proof of **Theorem 3 (`thm:EHIHeqEHIG`)**. |
| `Papers.arxiv_2301_00387.ForbiddenAndAlgorithm` | **Lemma 2 (`lem:necFbIntGraph`)**, `obs:lastclique`, `obs:minCCindSet`, **Lemma 3 (`lem:forbonefour`)**, `obs:ccatleast2`, MMSC equivalence, computable `decideExactHittingSet` / `isEHIG` (**Lemma 6**), **Lemma 7 (`lem:PropEH`)**, and **Theorem 4 (`thm:Hierarchy`)**. |
| `Papers.arxiv_2301_00387.Counterexamples` | Faithful Algorithm 1 specification, disproofs of **Theorem 2 (`thm:EHInterGraphs`)** (`G_9`), Algorithm 1 progress (`G_6`), **Lemma 4 (`lem:forbtwofive`)** & **Lemma 5 (`claim:forbgeneral`)** (`S_{2,2}`), and **Claim 1** (`G_7`), plus non-degenerate joint non-vacuity witnesses. |
| `Papers.arxiv_2301_00387` | Top-level entrypoint re-exporting all seven submodules. |

## Paper-to-Lean Statement Mapping

| Source item (`main.tex`) | Status | Lean declaration(s) (`Papers.arxiv_2301_00387.*`) |
| :--- | :--- | :--- |
| Observation 1 (`obs:UGEHH`, L45–48, L250–255) | Proved | `obs_simpleGraph_exactlyHittable_hypergraph`, `obs_connected_chordal_exactlyHittable_subtreeModel` |
| Definition 1 (`def:forbidPattern`, L54–56) | Formalized | `InForbiddenFamily`, `ContainsForbiddenStructure` |
| Theorem 2 (`thm:EHInterGraphs`, L104–106) | Refuted | `not_thm_EHInterGraphs`, `not_thm_EHInterGraphs_connected_twinFree` (forward direction proved in `lem_necFbIntGraph`) |
| Theorem 3 (`thm:EHIHeqEHIG`, L120–122) | Proved | `thm_ehig_iff_canonical_eh` |
| Theorem 4 (`thm:Hierarchy`, L128–130) | Proved | `thm_hierarchy` |
| Definition 2 (interval hypergraph & proper interval graph, L139–141) | Formalized | `IsIntervalHypergraph`, `IsProperIntervalHypergraph`, `IsProperIntervalGraph` |
| Theorem 5 (`thm:linord`, Gilmore–Hoffman, L146–149) | Proved | `gilmore_hoffman_clique_ordering`, `isIntervalGraph_iff_exists_cliqueOrdering` |
| Observation (`obs:imp1`, twin reduction, L156–158) | Proved | `twin_deduplication_preserves_ehig` |
| Lemma 1 (`lem:canonEqIntGraph`, L190–196) | Proved | `canonicalIntervalModel`, `lem_canonical_intersectionGraph_iso`, `canonical_left_injective`, `canonical_right_injective` |
| Lemma 2 (`lem:necFbIntGraph`, L261–266) | Proved | `lem_necFbIntGraph`, `not_hasOrderedCliquePartition_of_containsForbiddenStructure`, `not_linearOrder_eh_of_containsForbiddenStructure` |
| Observation (`obs:lastclique`, L275–282) | Proved | `obs_lastclique`, `rightCliqueIdx_mem_of_isMaximalCliqueCoverOf`, `leftCliqueIdx_mem_of_isMaximalCliqueCoverOf` |
| Algorithm 1 (`algo:constructP`, L339–369) | Spec + Stalling disproof | `IsAlgo1Init`, `IsAlgo1Step`, `algo1_stalls_on_G6`, `not_algo1_always_advances` |
| Observation (`obs:minCCindSet`, L378–380) | Proved | `obs_minCliqueCover_unique_vertex`, `minMaximalCliqueCoverOf_unique_vertex` |
| Lemma 3 (`lem:forbonefour`, L386–393) | Proved | `lem_closedNeighborhood_cliqueCover_le_three` |
| Lemma 4 (`lem:forbtwofive`, L396–398) | Refuted | `not_lem_forbtwofive` |
| Observation (`obs:ccatleast2`, L442–452) | Proved | `obs_cliqueCover_ge_two_of_lt` |
| Lemma 5 (`claim:forbgeneral`, L455–457) | Refuted | `not_claim_forbgeneral` |
| Claim 1 (`\|K_{i-1} ∩ K_i ∩ K_{i+1}\| ≤ 1`, L521–523) | Refuted | `not_claim_triple_inter_le_one` |
| Lemma 6 (`isEHIG` correctness, §3.1, L635–640) | Proved | `isExactlyHittable_iff_hasMMSCBound_one`, `decideExactHittingSet`, `decideExactHittingSet_eq_true_iff`, `isEHIG`, `lem_isEHIG_iff` |
| Lemma 7 (`lem:PropEH`, L644–652) | Proved | `properIntervalGraph_is_ehig`, `starGraph_three_is_ehig`, `starGraph_three_not_proper`, `lem_proper_strictly_contained_ehig` |

## Upstream Reuse

- `Mathlib.Combinatorics.Hypergraph.Basic` (`Hypergraph`)
- `Mathlib.Combinatorics.SimpleGraph.Clique` (`SimpleGraph.IsClique`, `SimpleGraph.IsIndepSet`, `SimpleGraph.maximalCliquesFinset`)
- `Mathlib.Combinatorics.SimpleGraph.Paths` / `SimpleGraph.Connectivity.Connected` (`SimpleGraph.pathGraph`, `SimpleGraph.Connected`, `SimpleGraph.Walk.IsCycle`)
- `PaperLib.Combinatorics.SimpleGraph.Chordal.Defs` (`SimpleGraph.IsChordal`)
- `PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree` (`SimpleGraph.IsChordal.exists_isJunctionTree`)
- `PaperLib.Combinatorics.SimpleGraph.SubtreeModel` (`SimpleGraph.IsSubtreeModel`)
