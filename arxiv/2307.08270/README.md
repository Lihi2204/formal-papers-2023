# Extending the Primal-Dual 2-Approximation Algorithm Beyond Uncrossable Set Families

Lean 4 (`v4.36.0`) formalization of Zeev Nutov, *"Extending the primal-dual 2-approximation algorithm beyond uncrossable set families"* (`arXiv:2307.08270`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Extending the primal-dual 2-approximation algorithm beyond uncrossable set families*
- **Author(s)**: Zeev Nutov
- **Copyright**: Copyright © 2023 Zeev Nutov
- **Source**: https://arxiv.org/abs/2307.08270 (`arXiv:2307.08270`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies the **Set Family Edge Cover** problem: given a finite graph $G = (V, E)$ with non-negative edge costs $c : E \to \mathbb{R}_{\ge 0}$ and a set family $\mathcal{F} \subseteq 2^V$, find a minimum-cost edge subset $I \subseteq E$ covering $\mathcal{F}$ (meaning $d_I(S) \ge 1$ for every $S \in \mathcal{F}$).

Extending the classic primal-dual $2$-approximation algorithm of Williamson, Goemans, Mihail, and Vazirani (1995) from *uncrossable* families to *semi-uncrossable* families — those satisfying that for all $A, B \in \mathcal{F}$, either $A \cap B \in \mathcal{F}$ or both $A \setminus B, B \setminus A \in \mathcal{F}$ — the paper establishes:

1. **Theorem 1**: The two-phase primal-dual algorithm (Phase 1 dual ascent on inclusion-minimal residual cores, followed by Phase 2 reverse-delete pruning) computes an $\mathcal{F}$-cover $I \subseteq E$ and a feasible dual solution $y$ to `(D)` with $c(I) \le 2 \sum_{S \in \mathcal{F}} y_S \le 2\,\mathrm{opt}_P \le 2\,c(I^*)$ for every semi-uncrossable family $\mathcal{F}$ and every feasible cover $I^*$.
2. **Theorem 2**: Sufficient conditions under which the union $\mathcal{A} \cup \mathcal{B}$ of two semi-uncrossable families remains semi-uncrossable — namely when (i) one family is monotone, or (ii) one family is proper (symmetric and disjointness compliable) and the other is disjointness compliable — together with sharpness examples (Examples 1–4 and Table 1).
3. **Applications and Table 2**: Exact cut-family characterizations and primal-dual $2$-approximation consequences for six network design problems (`Steiner Forest`, `T-Join`, `(T, k)-Constrained Forest`, `k-Constrained Forest`, `Generalized Point-To-Point Connection`, `Steiner Network Augmentation`) plus `Shortest st-Path`, Observations (A)–(E), and all entries of Table 2.

## Module Structure

All declarations live in `namespace Papers.arxiv_2307_08270` and are exported through the root module `Papers.arxiv_2307_08270` (`Papers/arxiv_2307_08270.lean`):

- `Papers/arxiv_2307_08270/Defs.lean`: Edge incidence (`coversEdge`), cuts and cut degrees (`edgeCut`, `cutDegree`) with submodularity and posimodularity, covers and inclusion-minimal covers (`IsCover`, `IsMinimalCover`), residual families (`residual`), inclusion-minimal cores (`cores`), laminar families (`IsLaminar`), witness sets and families (`IsWitnessSet`, `IsWitnessFamily`), the seven set-family classes (`IsMonotone`, `IsSymmetric`, `IsDisjointnessCompliable`, `IsProper`, `IsUncrossable`, `IsSemiUncrossable`, `IsPliable`), hierarchy implications, and Observation (A).
- `Papers/arxiv_2307_08270/Combinations.lean`: Theorem 2, Observation (B), closure of proper and monotone families under union, Examples 1–4 (`example1_fin4`, `example2_fin8`, `example3_fin4`, `example4_fin4`), and Table 1 sharpness theorems.
- `Papers/arxiv_2307_08270/Uncrossing.lean`: Corollary 1 (residual closure for semi-uncrossable and pliable families), Lemma 1 (core-vs-member dichotomy and pairwise disjointness of cores, plus the pliable remark and counterexample `pliable_core_not_subset_or_disjoint_example`), and Lemma 3 (`exists_laminar_witnessFamily`, plus the compiling witness `witnessFamily_minCardSum_not_laminar`).
- `Papers/arxiv_2307_08270/CoreDegreeBound.lean`: Lemma 4 (`sum_cutDegree_le_two_card_sub_one_of_laminar`) via laminar-forest charging and Lemma 2 (`sum_cutDegree_cores_le`, `sum_cutDegree_cores_le_two_card`).
- `Papers/arxiv_2307_08270/PrimalDual.lean`: LP relaxation `(P)` and dual `(D)` (`primalObj`, `dualObj`, `IsPrimalFeasible`, `IsDualFeasible`), weak LP duality (`dualObj_le_primalObj`, `dualObj_le_coverCost`), Phase 2 reverse-delete (`reverseDelete` and prefix minimality invariant `reverseDelete_prefix_isMinimalCover`), Phase 1 dual ascent (`primalDualRun`), Theorem 1 (`primalDual_two_approx_edges`, `theorem_main`), and joint non-vacuity witness (`theorem_main_nonvacuous`).
- `Papers/arxiv_2307_08270/Applications.lean`: Connected-component cut bridge (`componentFinset`), undirected Menger local edge-connectivity bridge (`edgeConn`, `le_edgeConn_iff_exists_edgeDisjoint_paths`, `le_edgeConn_iff_forall_cutDegree`), all six application families plus `Shortest st-Path` with exact graph-theoretic cover equivalences, Observations (C)–(E), complete Table 2 verification (including the `5`-vertex witness `tkCF_union_tkCF_not_semiUncrossable`), and the capstone combined `Steiner Forest` + `(T, k)-CF` $2$-approximation theorem (`steinerForest_union_tkCF_two_approx`).

## Upstream Reuse

- `TauCeti.Data.Finset.Laminar` (`Finset.NestedOrDisjoint`, `.symm`, `.inter`): used directly to define `IsLaminar` and prove laminar uncrossing lemmas.
- `TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity` (`SimpleGraph.edgeReachability`, `SimpleGraph.isEdgeReachable_iff_le_edgeReachability`, `SimpleGraph.edgeReachability_eq_top_iff`, `SimpleGraph.edgeReachability_comm`, `SimpleGraph.edgeReachability_self`): used directly to define undirected local edge connectivity `edgeConn` for `Steiner Network Augmentation`.
- `CslibFrontier.Algorithms.Lean.MaxFlow.Menger` (`Cslib.Algorithms.Lean.MaxFlow.isEdgeReachable_iff_exists_edgeDisjoint`) and `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity` (`SimpleGraph.not_reachable_deleteEdges_of_forall_adj`): used to bridge `edgeConn` to both pairwise edge-disjoint paths (Menger's theorem) and minimum `u`–`v` cuts.

## Source-to-Lean Correspondence

All declarations below live in `namespace Papers.arxiv_2307_08270`.

| Source Item (`main.tex`) | Lean Declaration | Module |
|---|---|---|
| Edge cover, cut degree $d_I(S)$, minimal cover (`main.tex:127-138`) | `coversEdge`, `edgeCut`, `cutDegree`, `IsCover`, `IsMinimalCover` | `Defs.lean` |
| Residual family $\mathcal{F}^I$, $\mathcal{F}$-cores $\mathcal{C}(\mathcal{F})$ (`main.tex:143, 660, 670`) | `residual`, `cores` | `Defs.lean` |
| Laminar family, witness set/family (`main.tex:750-758`) | `IsLaminar`, `IsWitnessSet`, `IsWitnessFamily` | `Defs.lean` |
| Monotone, symmetric, disjointness compliable, proper, uncrossable, semi-uncrossable, pliable (`main.tex:148-178, 196-204, 260-261`) | `IsMonotone`, `IsSymmetric`, `IsDisjointnessCompliable`, `IsProper`, `IsUncrossable`, `IsSemiUncrossable`, `IsPliable` | `Defs.lean` |
| Symmetric $\cap$ semi-uncrossable $\Rightarrow$ uncrossable / Obs. (A) (`main.tex:208-218, 575`) | `isUncrossable_of_isSymmetric_of_isSemiUncrossable` | `Defs.lean` |
| Theorem 1 (`main.tex:243-245`) | `theorem_main`, `primalDual_two_approx_edges` | `PrimalDual.lean` |
| Theorem 2 (`main.tex:295-304`) | `theorem_comb`, `isSemiUncrossable_union_of_monotone`, `isSemiUncrossable_union_of_proper_disjointness` | `Combinations.lean` |
| Table 1 (`main.tex:382-407`) | `theorem_comb`, `isUncrossable_union_of_monotone`, `isUncrossable_union_of_proper`, `table1_disj_disj_not_semiUncrossable`, `table1_proper_symm_not_semiUncrossable`, `table1_monotone_proper_not_uncrossable` | `Combinations.lean` |
| Example 1 (`main.tex:230-239`) | `example1_properties`, `example1_fin4` | `Combinations.lean` |
| Example 2 (`main.tex:328-338`) | `example2_properties`, `example2_fin8` | `Combinations.lean` |
| Example 3 (`main.tex:343-348`) | `example3_fin4` | `Combinations.lean` |
| Example 4 (`main.tex:352-358`) | `example4_fin4` | `Combinations.lean` |
| Six network design problems + `SP` (`main.tex:472-533`) | `steinerForestFamily`, `tJoinFamily`, `tkConstrainedForestFamily`, `kConstrainedForestFamily`, `generalizedP2PFamily`, `snaFamily`, `shortestPathFamily` (+ `isCover_*_iff` & class lemmas) | `Applications.lean` |
| Table 2 (`main.tex:542-570`) | `table2_proper_union_isUncrossable`, `kCF_union_kCF_isUncrossable`, `kCF_union_semiUncrossable`, `steinerForest_union_tkCF_isSemiUncrossable`, `tJoin_union_tkCF_isSemiUncrossable`, `generalizedP2P_union_tkCF_isSemiUncrossable`, `shortestPath_union_tkCF_isSemiUncrossable`, `kCF_union_sna_isSemiUncrossable`, `kCF_union_tkCF_isSemiUncrossable`, `table2_plus_sharpness_not_uncrossable`, `table2_sna_column_not_semiUncrossable`, `tkCF_union_tkCF_not_semiUncrossable` | `Applications.lean` |
| Observations (B), (C), (D), (E) (`main.tex:573-610`) | `isMonotone_union`, `isUncrossable_union_of_monotone`, `shortestPathFamily_eq_*`, `observation_D`, `observation_E` | `Combinations.lean`, `Applications.lean` |
| Combined `SF` + `(T, k)-CF` 2-approximation (`main.tex:117-119, 474-500`) | `steinerForest_union_tkCF_two_approx` | `Applications.lean` |
| Corollary 1 (`main.tex:665-667`) | `isSemiUncrossable_residual`, `isPliable_residual` | `Uncrossing.lean` |
| Lemma 1 + pliable remark (`main.tex:673-679`) | `core_subset_or_disjoint_of_isSemiUncrossable`, `cores_pairwise_disjoint_of_isSemiUncrossable`, `cores_pairwise_disjoint_of_isPliable`, `pliable_core_not_subset_or_disjoint_example` | `Uncrossing.lean` |
| Lemma 3 (`main.tex:761-764`) | `exists_laminar_witnessFamily` | `Uncrossing.lean` |
| Lemma 4 (`main.tex:823-832`) | `sum_cutDegree_le_two_card_sub_one_of_laminar` | `CoreDegreeBound.lean` |
| Lemma 2 (`main.tex:741-747`) | `sum_cutDegree_cores_le`, `sum_cutDegree_cores_le_two_card` | `CoreDegreeBound.lean` |
| LP `(P)`, dual `(D)`, weak duality (`main.tex:682-711`) | `primalObj`, `dualObj`, `IsPrimalFeasible`, `IsDualFeasible`, `dualObj_le_primalObj`, `dualObj_le_coverCost` | `PrimalDual.lean` |

## Formalization Notes

1. **Table 1 `(m, m)` entry (`main.tex:383-384, 395`, `arXiv:2307.08270`)**: Table 1 marks the combination of two monotone families `(m, m)` with `+`, and the caption explains that `+` denotes a semi-uncrossable family that is *"not uncrossable in general"* (with lines 383–384 likewise stating that only `(d,s; d,s)` guarantees uncrossability). In fact, the union of two monotone families is always monotone and therefore always uncrossable — matching the paper's own Observation (B) (`main.tex:577`) and Table 2 entry `(k-CF, k-CF) = +^*` (`main.tex:553`). This is formalized unconditionally in `Papers.arxiv_2307_08270.isMonotone_union` and `Papers.arxiv_2307_08270.isUncrossable_union_of_monotone`.
2. **Proof potential in Lemma 3 (`main.tex:777-778, 799-804`, `arXiv:2307.08270`)**: The statement of Lemma 3 — that every inclusion-minimal cover $I$ of a semi-uncrossable family $\mathcal{F}$ admits a laminar witness family $\mathcal{L}$ — holds unconditionally and is proved in `Papers.arxiv_2307_08270.exists_laminar_witnessFamily`. In the source proof, Case (c) assumes $A \setminus B, B \setminus A \in \mathcal{F}$ when $A \cup B \notin \mathcal{F}$ and concludes that choosing $\mathcal{L}$ to minimize $\sum_{S \in \mathcal{L}} |S|$ forces $\mathcal{L}$ to be laminar. For semi-uncrossable (non-uncrossable) families, $A \cap B \in \mathcal{F}$ can occur with $B \setminus A \notin \mathcal{F}$, and a witness family minimizing $\sum_{S \in \mathcal{L}} |S|$ need not be laminar. A concrete 5-vertex witness is formalized in `Papers.arxiv_2307_08270.witnessFamily_minCardSum_not_laminar` (with $A = \{0, 2, 3, 4\}$, $B = \{0, 1\}$, $\mathcal{F} = \{A, B, \{0\}, \{2, 3, 4\}\}$, and $I = \{\{0, 1\}, \{0, 2\}\}$, where $\{A, B\}$ uniquely minimizes $\sum |S|$ at $6$ yet crosses, while the laminar witness family $\{A, \{2, 3, 4\}\}$ has cardinality sum $7$). Our proof of `exists_laminar_witnessFamily` establishes the full lemma by induction on $|I|$ using residual families $\mathcal{F}^{\{e\}}$ and inner induction on the number of sets in the recursive laminar family that cross the new witness set.
