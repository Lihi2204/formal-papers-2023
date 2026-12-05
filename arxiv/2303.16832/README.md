# Uniting General-Graph and Geometric-Based Radio Networks via Independence Number Parametrization

Lean 4 (`v4.36.0`) formalization of Peter Davies, *Uniting General-Graph and Geometric-Based Radio Networks via Independence Number Parametrization* (`arXiv:2303.16832`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Uniting General-Graph and Geometric-Based Radio Networks via Independence Number Parametrization*
- **Author(s)**: Peter Davies
- **Copyright**: \Copyright{Peter Davies}
- **Source**: https://arxiv.org/abs/2303.16832 (`arXiv:2303.16832`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled definitions, algorithms, claims, lemmas, theorems, and corollaries in `main.tex` (`arXiv:2303.16832`), including:

1. **Growth-bounded and geometric graph classes (Section 1.3)**: polynomial growth-boundedness (`IsGrowthBounded`, `IsPolyGrowthBounded`), `α = poly(D)` (`indepNum_le_of_isGrowthBounded`), and proofs that unit disk graphs, quasi unit disk graphs, unit ball and quasi unit ball graphs in doubling metric spaces, and undirected geometric radio networks are all polynomially growth-bounded.
2. **General-graph Radio MIS in $O(\log^3 n)$ rounds (Section 4)**: the synchronous radio network model without collision detection (`RadioProtocol`, `radioDeliver`), Bar-Yehuda–Goldreich–Itai `Decay` (`Claim clm:decay`), `EstimateEffectiveDegree` (`Algorithm alg:EED`, `Lemma lem:EED`), and the radio adaptation of Ghaffari's MIS algorithm (`Algorithm alg:RMIS`, `Lemma lem:manygolden`, `Lemma lem:goldengood`, and the Section 4 MIS theorem).
3. **MIS-centered exponential and truncated-geometric clustering (Sections 2–3)**: continuous exponential and discrete truncated-geometric Miller–Peng–Xu clustering restricted to MIS centers (`Lemma lem:edist`, `Lemma lem:cl:goodj`, `Lemma cl:goodj-cond`, `Theorem thm:oldcprop`, `Theorem thm:cprop`).
4. **Distributed `Compete(S)`, Broadcasting, Leader Election, and Growth-Bounded Corollaries (Sections 2–3 & Appendix A)**: distributed `Partition(β, MIS)`, Haeupler–Wajc / Ghaffari–Haeupler–Khabbazian gathering-tree schedules, `Intra-Cluster Propagation` (`Algorithms alg:ICP` and `alg:ICP-B`), the full `Compete(S)` pipeline (`Algorithms alg:CC` and `alg:C-B`) with pipelining induction (`Theorem thm:compete`), single-source broadcasting (`Theorem thm:broadcasting`), randomized leader election (`Algorithm alg:LE`, `Theorem thm:leader-election`), and $O(D + \log^{O(1)} n)$ corollaries across all growth-bounded and geometric graph classes (`Corollary cor:leader-election`).

## Module Map

| Module | Summary |
| :--- | :--- |
| `GraphClasses.lean` | Growth-bounded graphs, doubling metric spaces, and all five geometric graph classes (Section 1.3). |
| `RadioModel.lean` | Radio network model without collision detection, protocol combinators, and `Decay` (`Claim clm:decay`). |
| `EstimateEffectiveDegree.lean` | `EstimateEffectiveDegree` protocol (`Algorithm alg:EED`) and concentration proof (`Lemma lem:EED`). |
| `RadioMISCore.lean` | `radioIterate`, `iterBind`, `radioMISProtocol` (`Algorithm alg:RMIS`), `Lemma lem:manygolden`, and `Lemma lem:goldengood`. |
| `RadioMIS.lean` | Full $O(\log^3 n)$-round general-graph Radio MIS theorem (Section 4). |
| `Clustering.lean` | Continuous exponential MPX clustering on MIS centers (`Lemma lem:edist`, `Lemma lem:cl:goodj`, `Lemma cl:goodj-cond`, `Theorem thm:oldcprop`, `Theorem thm:cprop`). |
| `DiscreteClustering.lean` | Truncated-geometric MPX clustering, `HasClusterGap`, and interior ball closure. |
| `LocalizedClustering.lean` | Localized truncated-geometric distance expectation and `thm_cprop_geom_of_mis`. |
| `RadioPrimitives.lean` | Single-round local sampling, uniform bit IDs, `Decay` helpers, and bit-scan carry primitive. |
| `DistributedPartition.lean` | Distributed 4-stage `Partition(β, MIS)` with boundary detection and interior BFS layers. |
| `ScheduleDefs.lean` | Gathering-tree schedule types, `ScheduleGood`, and peeling invariants. |
| `SchedulePeel.lean` | Peeling epochs and rank decomposition for gathering-tree construction. |
| `ScheduleBuild.lean` | Full distributed schedule builder `buildScheduleProtocol` and high-probability correctness. |
| `IntraClusterDefs.lean` | Message ordering, downward ICP protocol, and local reachability invariants. |
| `IntraClusterProp.lean` | Upward ICP, full `Intra-Cluster Propagation` (`Algorithm alg:ICP`), and background ICP (`Algorithm alg:ICP-B`). |
| `SmallDiamMax.lean` | $O(D \log^4 n)$-round maximum-dissemination protocol for the small-diameter / large-$|S|$ regime. |
| `CompeteCore.lean` | Inverse-scale weights, weighted walk distance `distW`, $|S|$-pipelining induction, and radio causal isolation. |
| `CompeteParams.lean` | Parameter schedule `mkCompeteParams`, `LargeDiamRegime`, and asymptotic inequalities. |
| `CompeteCombinators.lean` | Parallel repetition, supermartingale drift bound, lazy query evaluation coupling, and 2-stutter causal isolation. |
| `CompeteSeqIndex.lean` | Sequential scale indexing and `partAndSchedProtocol`. |
| `CompeteClusterPool.lean` | Coarse `distW` bound and fine/background clustering pool concentration. |
| `CompetePrecomp.lean` | Full 4-stage precomputation pipeline (`competePrecompProtocol`) in $\le D$ rounds. |
| `CompeteLoopDefs.lean` | Multiplexed fine/background ICP main loop (`competeLoopProtocol`), trace semantics, and `AllICPOk`. |
| `CompeteLoop.lean` | High-probability trace correctness (`competeLoop_trace_correct_whp`). |
| `CompeteSpread.lean` | Lazy walk-advance spread automaton and Stage 3 high-probability guarantee (`seqSpreadGood_whp`). |
| `CompeteSimulation.lean` | Deterministic simulation bridging `AllICPOk` + `SeqSpreadGood` into `UnblockedWalkSpreadProp`. |
| `CompeteProtocol.lean` | Complete large-diameter and unified `Compete(S)` protocol (`exists_competeProtocol_whp`). |
| `Compete.lean` | Headline `thm_compete`, `thm_broadcasting`, `Algorithm alg:LE` (`thm_leaderElection`), `cor_leaderElection_growthBounded`, geometric corollaries, and `P_4` unit-disk non-vacuity witness. |

## Statement Correspondence

All declarations live in `namespace Papers.arxiv_2303_16832`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1.3 (`sec:classes`, lines 130–148): growth-bounded & geometric graph classes | `IsGrowthBounded`, `IsPolyGrowthBounded`, `indepNum_le_of_isGrowthBounded`, `log_indepNum_div_log_diam_le_of_isGrowthBounded`, `isGrowthBounded_of_isUnitDiskGraph`, `isGrowthBounded_of_isQuasiUnitDiskGraph`, `isGrowthBounded_of_isUnitBallGraph`, `isGrowthBounded_of_isQuasiUnitBallGraph`, `isGrowthBounded_of_isUndirectedGeometricRadioNetwork` | `GraphClasses.lean` |
| Theorem `thm:oldcprop` (line 217) | `thm_oldcprop_exp` | `Clustering.lean` |
| Algorithm `alg:CC` (line 248) & Algorithm `alg:C-B` (line 685) | `competePrecompProtocol`, `competeLoopProtocol`, `competeLargeDiamProtocol` | `CompetePrecomp.lean`, `CompeteLoopDefs.lean`, `CompeteProtocol.lean` |
| Theorem `thm:cprop` (line 266) | `thm_cprop_exp`, `thm_cprop_geom`, `thm_cprop_geom_of_mis` | `Clustering.lean`, `DiscreteClustering.lean`, `LocalizedClustering.lean` |
| Lemma `lem:edist` (line 278) | `expected_clusterDist_exp_le_five`, `expected_geomClusterDist_le`, `expected_geomClusterDist_le_of_mis` | `Clustering.lean`, `DiscreteClustering.lean`, `LocalizedClustering.lean` |
| Lemma `lem:cl:goodj` (line 291) | `clusterS_le_of_goodj` | `Clustering.lean` |
| Lemma `cl:goodj-cond` (line 366) | `badScale_card_lt`, `badScale_card_lt_div64` | `Clustering.lean` |
| Theorem `thm:compete` (line 396) | `thm_compete`, `exists_competeProtocol_whp`, `competeLargeDiamProtocol_correct_whp` | `Compete.lean`, `CompeteProtocol.lean` |
| Theorem `thm:broadcasting` (line 405) | `thm_broadcasting` | `Compete.lean` |
| Algorithm `alg:LE` (line 414) & Theorem `thm:leader-election` (line 424) | `leSampleProtocol`, `leaderElectionProtocol`, `thm_leaderElection` | `Compete.lean` |
| Corollary `cor:leader-election` (lines 435–440) | `cor_broadcasting_growthBounded`, `cor_leaderElection_growthBounded`, `cor_broadcasting_leaderElection_unitDiskGraph`, `cor_broadcasting_leaderElection_quasiUnitDiskGraph`, `cor_broadcasting_leaderElection_unitBallGraph`, `cor_broadcasting_leaderElection_quasiUnitBallGraph`, `cor_broadcasting_leaderElection_undirectedGeometricRadioNetwork` | `Compete.lean` |
| Algorithm `alg:decay` (line 470) & Claim `clm:decay` (line 480) | `decayProtocol`, `decayProtocol_informs_neighbors_whp` | `RadioModel.lean` |
| Algorithm `alg:EED` (line 486) & Lemma `lem:EED` (line 498) | `eedProtocol`, `eedProtocol_high_whp`, `eedProtocol_low_whp`, `eedProtocol_all_nodes_whp` | `EstimateEffectiveDegree.lean` |
| Algorithm `alg:RMIS` (line 559), Lemma `lem:manygolden` (line 596), Lemma `lem:goldengood` (line 625) | `radioMISProtocol`, `many_golden_rounds`, `golden_round_removal_prob_ge`, `nextRoundGolden_removal_prob_ge` | `RadioMISCore.lean` |
| Section 4 Theorem (line 643): $O(\log^3 n)$ Radio MIS | `radioMIS_correct_whp`, `exists_radioMIS_O_log_cube` | `RadioMIS.lean` |
| Algorithm `alg:ICP` (line 699) & Algorithm `alg:ICP-B` (line 711) | `icpProtocol`, `icpProtocol_correct_whp`, `icpBackgroundProtocol`, `icpBackgroundProtocol_sound_mono` | `IntraClusterProp.lean` |
| Concrete joint non-vacuity witness | `path4Graph`, `path4Pos`, `witness_path4_nonvacuous` | `Compete.lean` |
