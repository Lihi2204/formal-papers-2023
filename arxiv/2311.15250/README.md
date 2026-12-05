# Rely/Guarantee, Refinement and the ABA Problem: Part 1 (`arXiv:2311.15250`)

Lean 4 formalization of Nisansala P. Yatapanage, *"Rely/Guarantee, Refinement and the ABA Problem: Part 1"* (`arXiv:2311.15250`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Rely/Guarantee, Refinement and the ABA Problem: Part 1*
- **Author(s)**: Nisansala P. Yatapanage
- **Copyright**: Copyright © 2023 Nisansala P. Yatapanage (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.15250 (`arXiv:2311.15250`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The formalization captures every VDM specification, rely/guarantee condition, retrieve function, concrete execution trace, and formal observation across Sections 1–3 of `main.tex` inside `namespace Papers.arxiv_2311_15250`, building directly on canonical concurrency carriers from `CslibFrontier`:

- `CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic` (`Event`, `History`, `SeqSpec`, `SeqSpec.ofMachine`, `IsLinearizable`)
- `CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Nonblocking` (`History.append_pending_inv_extension`, `History.linearize_pending_in_extension`, `History.flush_resp_from_extension`)
- `CslibFrontier.Computability.Distributed.ConcurrentObjects.TreiberStack` (`StackOp`, `StackResp`, `stackStep`, `stackSeqSpec`, `StackNode`, `TreiberFreshNodeState`, `treiberFreshNodeSystem`, `treiberFreshNode_isLinearizable`, `treiberFreshNode_isLockFree`, `treiberFreshNode_cas_fail_witnesses_intervening_cas`)

## Module Structure

- `Papers/arxiv_2311_15250.lean` — Top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2311_15250/RelyGuarantee.lean` — Section 1 & general rely/guarantee framework:
  - `RGSpec`, `InterferenceCompatible`, `RGTrace`, `RGTrace.Satisfies`, `RGTrace.possibleValues`, `RGTrace.progOnly_satisfies_guar`, `RGTrace.envOnly_satisfies_rely`, `RGTrace.parallel_compose_satisfies`.
  - Flagged single-effect guarantee pattern (`FlaggedState`, `flaggedGuar`, `flaggedRely`, `flaggedGuar_refl`, `flaggedGuar_trans`, `RGTrace.flagged_atMostOne_change`, `RGTrace.flagged_endToEnd_obstruction`).
  - Rely/guarantee-to-linearizability bridge theorem (`fixedLP_isLinearizable`) proving that any concurrent system whose processes follow a single flagged linearization step refining a sequential state machine yields linearizable histories under `Cslib.Distributed.ConcurrentObjects.IsLinearizable`.
- `Papers/arxiv_2311_15250/TreiberStack.lean` — Section 2 (The Treiber Stack):
  - Direct recall of upstream fresh-node (garbage-collected) Treiber stack linearizability, lock-freedom, and `CAS`-contention theorems (`treiberFreshNode_linearizable`, `treiberFreshNode_lockFree`, `treiberFreshNode_cas_fail_intervening_cas`).
  - Abstract sequential stack `Σ₀`, `push₀`, `pop₀` (`StackState₀`, `push₀Post`, `pop₀Post`) and exact agreement with `stackStep`.
  - Analysis of initial attempts (`relyPush₁_not_transitive`, `relyPush₁_rejects_push₀`, `relyPush₁_rejects_two_pops`, `postPush₁_allows_extra_changes`, `guarPop₁Unflagged_rejects_fig2a`, `guarPop₁Unflagged_not_transitive`, `guarPop₁Unflagged_allows_two_pops_with_env`).
  - Flagged `pop₁` and `push₁` (`guarPop₁`, `guarPush₁`, reflexivity/transitivity, `guarPop₁_rejects_fig2a`, at-most-one-effect theorems, end-to-end refinement obstructions, linearization-step refinement, `treiberFixedLP_isLinearizable`, and concrete `treiberFreshNodeStep` guarantee-satisfaction theorems).
  - Fig. 2(a) no-CAS non-linearizability (`fig2a_state_not_sequential_outcome`, `fig2a_history_not_linearizable`), Fig. 2(b) valid CAS retry execution (`fig2b_trace_reachable_and_linearizable`), and an explicit non-GC recycled-node ABA counterexample (`aba_recycled_cas_violates_guarPop₁`).
- `Papers/arxiv_2311_15250/HerlihyWingQueue.lean` — Section 3 (The Herlihy–Wing Queue):
  - Abstract FIFO queue `Σ₀`, `enq₀`, `deq₀` (`QueueState₀`, `enq₀Post`, `deq₀Post`) and canonical partial sequential specification `hwQueueSeqSpec`.
  - Concrete finite-array operational semantics of Fig. 3 (`HWPhase`, `HWExecState`, `HWExecStep`, `HWExecReachable`) and reachability + linearizability of the paper's non-fixed linearization point execution (`hw_nonfixed_lp_trace_reachable_and_linearizable`, witnessed by `[enq(2), enq(1), deq() → 2]`).
  - Concrete VDM state `Σ₁`, `inv-Σ₁`, `noChange` (`HWState₁`, `invHWState₁`, `noChange`).
  - Literal `deq₁` (`relyDeq₁Literal`, `guarDeq₁Literal`, `guarDeq₁Literal_rejects_index0_skip`, `guarDeq₁Literal_allows_index1_deq`), counterexamples (`guarDeq₁Literal_not_transitive`, `guarDeq₁Literal_last_not_transitive`, `enq_write_violates_relyDeq₁Literal`), and transitive repair (`guarDeq₁Repaired`, `guarDeq₁Repaired_refl`, `guarDeq₁Repaired_trans`, `hwDeqSteps_satisfy_guarDeq₁Repaired`, `deq₁Repaired_atMostOne_dequeue`).
  - Helper `first` (`firstSlot`, `firstSlot_spec`) and retrieve function `retr-deq` (`retrDeqRaw`, `retrDeq`, `retrDeqRaw_not_tail_example`, `retrDeq_example_AB_index0`, `retrDeq_example_AB_index1`, `retrDeq_example_ABC_index1`, `retrDeq_linearizationStep_refines_deq₀`, `deq₁_endToEnd_not_refines_deq₀`).
  - Literal `enq₁` (`HWEnqState`, `relyEnq₁`, `guarEnq₁Literal`), counterexamples (`hwEnqReserve_violates_guarEnq₁Literal`, `guarEnq₁Literal_not_transitive`), transitive repair (`guarEnq₁Repaired`, `guarEnq₁Repaired_refl`, `guarEnq₁Repaired_trans`, `hwEnqSteps_satisfy_guarEnq₁Repaired`), interference compatibility (`guarDeq₁Repaired_preserves_relyEnq₁`, `guarEnq₁Repaired_preserves_other_relyEnq₁`), and the slot-3/slot-4 end-to-end refinement obstruction (`enq₁_endToEnd_not_refines_enq₀`).

## Formalization Notes

During formalization of the VDM specifications in `main.tex` (`arXiv:2311.15250`), four subtle statement discrepancies were identified and resolved with explicit counterexample theorems (on the literal printed formulas) alongside sharp repairs that preserve the paper's intended semantics and verify all downstream properties:

1. **Unflagged `guar-pop₁` and transitivity (`main.tex:1445-1448`, Section 2.2.1):**
   The prose at `main.tex:1448` notes that requiring guarantee conditions to hold across a sequence of program steps prevents two removals within one sequence, before introducing the local `flag` to prevent two removals separated by environment steps. As a binary relation on `Σ₀`, the unflagged formula `list' = list ∨ (list' = tl list ∧ x' = hd list)` is not itself transitive (`Papers.arxiv_2311_15250.guarPop₁Unflagged_not_transitive`), whereas the flagged version `guarPop₁` (`main.tex:1462-1463`) is genuinely reflexive and transitive (`guarPop₁_refl`, `guarPop₁_trans`).

2. **Transitivity of literal `guar-deq₁` and `rely-deq₁` interference (`main.tex:1634-1639`, Section 3.1):**
   - In the literal printed `guar` of `deq₁` (`main.tex:1635-1639`), Clause 1 (`flag = true → flag' = true ∧ noChange(σ, σ')`) does not constrain `index' = index`, allowing a dequeue at slot 0 (`flag: false → true`) followed by a `noChange` step advancing `index` to 1 to compose to a step violating Clauses 3 and 5 (`Papers.arxiv_2311_15250.guarDeq₁Literal_not_transitive`). Additionally, `last' = last` is not required when `flag = false`, which allows `last` to toggle and break transitivity of Clause 2 (`Papers.arxiv_2311_15250.guarDeq₁Literal_last_not_transitive`). Strengthening `guarDeq₁Literal` with `n' = n ∧ last' = last ∧ (flag = true → index' = index)` yields `guarDeq₁Repaired`, which is reflexive and transitive on `Σ₁` (`guarDeq₁Repaired_refl`, `guarDeq₁Repaired_trans`) and satisfied by every step of Fig. 3's `deq` (`hwDeqSteps_satisfy_guarDeq₁Repaired`).
   - The printed `rely` of `deq₁` (`main.tex:1634`: `flag = false ∧ index ≠ nil → q'(index) = q(index)`) is identical to `enq₁`'s rely (`main.tex:1684`) and is violated whenever a concurrent `enq` writes into `q[index]` while `deq` scans that slot (`Papers.arxiv_2311_15250.enq_write_violates_relyDeq₁Literal`). Because Fig. 3's `swap(q[index], x)` is atomic, `deq₁` only requires `relyDeq₁Repaired` (preserving local `flag`, `index`, and `n` while permitting arbitrary concurrent updates to `q` and `last`).

3. **Null-filtering in `retr-deq` and syntax of `first` (`main.tex:1657-1677`, Section 3.1):**
   - At `main.tex:1659` and `main.tex:1671`, `first` is written with `s` instead of `q` and omits its third parameter `n` in the recursive call `first(q, x+1)`. The formalization passes `q` and `n` explicitly (`firstSlot`, `firstSlot_spec`).
   - At `main.tex:1677`, the illustrative transition from `[A, B, C]` to `[A, -, C]` at `index = 1` writes the retrieved post-state as `[-, A, C]` and notes that transitioning from `[B, A, C]` to `[-, A, C]` satisfies `list' = tl list`. Retaining `null` in the retrieved sequence leaves length 3 rather than length 2 (`Papers.arxiv_2311_15250.retrDeqRaw_not_tail_example`). Filtering `null` entries in `retrDeq : HWState₁ Val → List Val` (matching the declared codomain `Σ₀ = seqof Val` at `main.tex:1658`) yields `[B, A, C] ↦ [A, C] = tl [B, A, C]` (`retrDeq_example_ABC_index1`) and establishes the general linearization-step refinement theorem `retrDeq_linearizationStep_refines_deq₀`.

4. **Slot-reservation step and `setInd` transitivity in literal `guar-enq₁` (`main.tex:1685-1693, 1701`, Section 3.1):**
   - In literal `guarEnq₁Literal` (`main.tex:1685-1693`), Clause 5 (`setInd = false → ...`) is conjoined with Clause 3 (`last' ≠ last → ...`) and only provides two disjuncts: writing `q'(last) = v ∧ flag' = true ∧ last' = last + 1` or `noChange`. Consequently, the first atomic step of Fig. 3's `enq(v)` (`<index = last; last = last + 1>` with `flag' = false` and `q' = q`) cannot satisfy literal `guarEnq₁Literal` (`Papers.arxiv_2311_15250.hwEnqReserve_violates_guarEnq₁Literal`), even though `main.tex:1701` remarks that Clause 3 was intended to cover setting `index` without adding an item.
   - Furthermore, Clause 4 (`setInd = true → ...`) does not constrain `setInd' = true`, allowing a stuttering step to reset `setInd` to `false` and break transitivity (`Papers.arxiv_2311_15250.guarEnq₁Literal_not_transitive`).
   - Adding the missing reserve-only disjunct to Clause 5 together with `n' = n`, `setInd` monotonicity, and `flag = true → index' = index ∧ setInd' = setInd` yields `guarEnq₁Repaired`, which is reflexive and transitive on valid `Σ₁` states (`guarEnq₁Repaired_refl`, `guarEnq₁Repaired_trans`), satisfied by both steps of Fig. 3's `enq(v)` and their composition (`hwEnqSteps_satisfy_guarEnq₁Repaired`), and compatible with `relyEnq₁` under concurrent `deq₁` and disjoint `enq₁` steps (`guarDeq₁Repaired_preserves_relyEnq₁`, `guarEnq₁Repaired_preserves_other_relyEnq₁`).
