# Maximum Flow on Highly Dynamic Graphs (`arXiv:2311.07016`)

Lean 4 formalization of Juntong Luo, Scott Sallinen, and Matei Ripeanu, *"Maximum Flow on Highly Dynamic Graphs"* (`arXiv:2311.07016`).

All formal mathematical definitions, vertex-local invariants, four-phase global relabeling properties, and the shared-nothing asynchronous message-passing push-relabel protocol from Sections 2–4 are formalized in `namespace Papers.arxiv_2311_07016` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing the canonical `Cslib.Algorithms.Lean.MaxFlow` network, flow, preflow, and static push-relabel infrastructure from `CslibFrontier`. Section 5 of the paper presents empirical performance benchmarks on dynamic graph workloads and contains no mathematical theorems.

## Source & Attribution

- **Title**: *Maximum Flow on Highly Dynamic Graphs*
- **Author(s)**: Juntong Luo, Scott Sallinen, Matei Ripeanu
- **Copyright**: Copyright © 2023 Juntong Luo, Scott Sallinen, Matei Ripeanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.07016 (`arXiv:2311.07016`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2311_07016.lean`](Papers/arxiv_2311_07016/): Public umbrella re-exporting all submodules.
- [`Papers/arxiv_2311_07016/Defs.lean`](Papers/arxiv_2311_07016/Defs.lean): Skew-symmetric dynamic preflows (`DynamicPreflow`), residual capacities (`resCap`), excesses (`excess`), vertex-local invariants (`Invariant1a`, `Invariant1b`, `Invariant2a`, `Invariant2b`, `VertexLocalInvariants`, `NegHeightInvariant`), ignored edges (`IsIgnoredEdge`, `effectiveNetwork`), and bridges to `Cslib.Algorithms.Lean.MaxFlow`.
- [`Papers/arxiv_2311_07016/Invariants.lean`](Papers/arxiv_2311_07016/Invariants.lean): Global maximum-flow and minimum-cut correctness from vertex-local invariants, irrelevant-edge invariance, capacity-decrease forced flow return, disconnected-subgraph excess conservation and height bounds, and preservation under local push, lift, and height-restoration operations.
- [`Papers/arxiv_2311_07016/GlobalRelabel.lean`](Papers/arxiv_2311_07016/GlobalRelabel.lean): Residual shortest-path distance bounds (`resDist`), four-phase positive and negative global relabeling (`globalRelabelPos`, `globalRelabelNeg`), optimality and disconnected-component `⊤`-identification, and Section 4.6 height optimizations.
- [`Papers/arxiv_2311_07016/AsyncProtocol.lean`](Papers/arxiv_2311_07016/AsyncProtocol.lean): Shared-nothing FIFO message-passing operational semantics for Algorithms 1–10 (`VertexState`, `Message`, `AsyncConfig`, `AsyncStep`, `AsyncReachable`), the global protocol invariant (`AsyncInv`), preservation under all protocol transitions (`asyncInv_step`, `asyncInv_reachable`), and the quiescence maximum-flow theorem (`quiescent_isMaxFlow`).
- [`Papers/arxiv_2311_07016/Witnesses.lean`](Papers/arxiv_2311_07016/Witnesses.lean): Concrete, non-degenerate 3- and 4-vertex witnesses exercising vertex-local optimality, disconnected negative global relabeling, a complete dynamic asynchronous execution trace ending in a quiescent maximum flow, and Algorithm 10 disambiguation witnesses.

## Source-to-Lean Correspondence

| Paper section (`main.tex`) | Mathematical claim / construct | Lean declaration(s) in `Papers.arxiv_2311_07016` |
| :--- | :--- | :--- |
| §2.1 (`main.tex:129–140`) | Normal vertices; flow value equals net flow leaving `s` and net flow entering `t` | `IsNormal`, `flow_value_eq_netIn_sink` |
| §2.2 (`main.tex:147–152`) | Residual capacity, skew-symmetric flow updates, augmenting-path max-flow characterization | `DynamicPreflow`, `DynamicPreflow.resCap`, `DynamicPreflow.addFlow`, `maxFlow_iff_no_augmentingPath` |
| §2.3 (`main.tex:160–173`) | Static push-relabel correctness and $O(\lvert V\rvert^2 \lvert E\rvert)$ / $O(\lvert V\rvert^3)$ operation bound (via `CslibFrontier`) | `static_pushRelabel_correct`, `static_pushRelabel_ops_bound` |
| §4.1 (`main.tex:222–240`) | Vertex-local invariants 1a, 1b, 2a, 2b imply valid flow, no augmenting path, maximum flow, and matching min cut | `VertexLocalInvariants`, `not_resReachable_source_sink_of_invariants`, `no_augmentingPath_of_vertexLocalInvariants`, `isMaxFlow_of_vertexLocalInvariants`, `exists_minCut_of_vertexLocalInvariants`, `isMaxFlow_of_nat_vertexLocalInvariants` |
| §4.2, §4.6 (`main.tex:244,478–479`) | Projected vertex count $N_p \ge N_{\max} \ge \lvert V\rvert$ preserves Invariant 2a | `projected_vertex_count_invariant2a` |
| §4.2 (`main.tex:252`) | Capacity decrease with $c_f(v,w) < 0$ restored by forced return flow $-c_f(v,w)$ from $w$ to $v$ | `capacity_decrease_forced_return` |
| §4.2 (`main.tex:256–260`) | Negative height invariant $h_-$, disconnected-component zero net excess, reachability of deficit, and positive-height bound $< \lvert V\rvert$ | `NegHeightInvariant`, `sum_excess_eq_zero_of_disconnected`, `exists_neg_excess_resReachable_in_disconnected`, `height_lt_card_of_disconnected_pos_excess` |
| §4.3–4.4 (`main.tex:264–297`) | Shared-nothing vertex properties (Alg. 1) and FIFO message format (Alg. 2) | `VertexType`, `VertexState`, `MessagePayload`, `Message`, `AsyncConfig` |
| §4.5 (`main.tex:305–367`) | Local `push` (Alg. 3), `liftPos`/`liftNeg` (Alg. 4) with residual-capacity existence, `restoreHeightInvariant` (Alg. 6) | `exists_pos_resCap_out_of_excess_pos`, `exists_pos_resCap_in_of_excess_neg`, `pushPos_preserves_invariants`, `pushNeg_preserves_invariants`, `liftPos_preserves_invariant2b`, `liftNeg_preserves_negHeightInvariant`, `restoreHeight_restores_local` |
| §4.5 (`main.tex:397,408–409`) | Ignoring self-loops, edges into `s`, and edges out of `t` leaves cuts and max-flow values unchanged | `IsIgnoredEdge`, `effectiveNetwork`, `cutCapacity_effectiveNetwork`, `maxFlow_value_eq_of_agree_relevant`, `isMaxFlow_liftFlowFromEffective` |
| §4.5 (`main.tex:305–468`) | Distributed asynchronous transitions (Algs. 3–10), global invariant `AsyncInv`, source saturation excess, and quiescent max-flow correctness | `AsyncStep`, `AsyncReachable`, `AsyncInv`, `source_excess_ge_resCapOut`, `asyncInv_init`, `asyncInv_step`, `asyncInv_reachable`, `IsQuiescent`, `quiescent_isMaxFlow` |
| §2.3, §4.6 (`main.tex:166,482`) | Heights never overestimate residual shortest-path distance | `resDist`, `height_le_add_resDist`, `height_le_resDist_sink`, `height_le_source_add_resDist`, `negHeight_le_length_from_source` |
| §4.6, §4.2 (`main.tex:260,488–495`) | Four-phase global relabeling (relabel-up to $\infty$ + relabel-down), optimality, and $h_-(v) = \infty$ on disconnected subgraphs | `globalRelabelPos`, `globalRelabelPos_spec`, `globalRelabelPos_optimal`, `globalRelabelNeg`, `globalRelabelNeg_invariant`, `globalRelabelNeg_optimal`, `globalRelabelNeg_eq_top_of_disconnected` |
| §4.6 (`main.tex:475–476,497–498`) | Initial height $\infty$ avoids pulling flow; skipping height sends on saturated edges preserves local checks | `initialHeight_top_no_pull`, `skip_unneeded_heights` |
| Concrete witnesses | Non-degenerate 3- and 4-vertex executions and Algorithm 10 disambiguations | `witness_vertexLocalInvariants_diamond`, `witness_disconnected_globalRelabelNeg`, `witness_async_dynamic_maxFlow`, `alg10_send_to_source_breaks_asyncInv`, `alg10_unguarded_zero_height_breaks_asyncInv` |

## Upstream Reuse

The formalization directly builds on `CslibFrontier`'s `Cslib.Algorithms.Lean.MaxFlow` (`Network`, `Network.Flow`, `Network.Preflow`, `Network.IsAugmentingPath`, `Network.IsCut`, `Network.IsMaxFlow`, `Network.IsMinCut`, `Network.Flow.isMaxFlow_iff_not_exists_augmentingPath`, `Network.Flow.isMaxFlow_iff_exists_cut_value_eq`, `PushRelabel`, `pushRelabel_correct`, and `PushRelabel.length_le`) and `Mathlib` (`ENat`, `Finset`, `Fintype`).

## Formalization Notes

During formalization of Algorithm 10 (`onMessageReceived`, `main.tex:438–468` in `arXiv:2311.07016`), two pseudocode lines diverge from the invariants and prose specification in Sections 4.1–4.2 and require alignment for `AsyncInv` and Invariant 2a to hold unconditionally:

1. **Forced reverse-flow target (`main.tex:459` vs. `main.tex:252` in `arXiv:2311.07016`)**: When a capacity decrease causes `v.ResCapIn[m.SenderId] < 0`, lines 456–458 update `v.ResCapOut[m.SenderId]` and `v.ResCapIn[m.SenderId]` by `flow := -v.ResCapIn[m.SenderId]`, but line 459 prints `v.send(s, flow)` (targeting the source `s`) instead of `v.send(m.SenderId, flow)` as described in Section 4.2 (`main.tex:252`: *"forcing $w$ to send $-c_f(v,w)$ units of flow to $v$"*). Sending to `s` when `m.SenderId ≠ s` breaks cross-vertex residual capacity consistency on `(m.SenderId, v)`. We formalize the prose-consistent handler `execForceReturn` targeting `m.SenderId` (proved invariant-preserving in `asyncInv_step` and exercised in `witness_async_dynamic_maxFlow`), and verify the discrepancy in `Papers.arxiv_2311_07016.alg10_send_to_source_breaks_asyncInv` under standard Lean axioms.
2. **Normal-vertex guard on negative-excess positive-height reset (`main.tex:463–464` vs. `main.tex:166,230,358,493` in `arXiv:2311.07016`)**: Lines 463–464 print `if v.Excess < 0 and v.HeightPos > 0: v.HeightPos = 0` without checking `v.Type == Normal`. Because `onEdgeChanged` (`main.tex:417–418`) adds `delta` to `s.Excess` on outgoing edge changes, decreasing the capacity of a saturated source-incident edge leaves the source transiently with `s.Excess < 0` and `s.HeightPos ≥ |V| > 0`; executing the unguarded reset on `s` sets `h(s) = 0`, violating Invariant 2a (`h(s) ≥ |V|`). We guard the reset with `v.vType = .normal` in `execZeroHeightIfDeficit` (consistent with fixed terminal heights in `main.tex:166,230,358,493`), and verify the discrepancy in `Papers.arxiv_2311_07016.alg10_unguarded_zero_height_breaks_asyncInv` under standard Lean axioms.

Two minor typographical identifier mismatches in the source listings are also harmonized with the surrounding prose without altering mathematical content: `v.Excess += amount` at `main.tex:452` refers to `m.Flow` per `main.tex:432`, and `ResCapInt` at `main.tex:325` refers to `ResCapIn` (`main.tex:284,331`).
