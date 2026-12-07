# View-Based Axiomatic Reasoning for PSO (Extended Version)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *View-Based Axiomatic Reasoning for PSO (Extended Version)* by Lara Bargmann and Heike Wehrheim (`arXiv:2301.07967`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *View-Based Axiomatic Reasoning for PSO (Extended Version)*
- **Author(s)**: Lara Bargmann, Heike Wehrheim
- **Copyright**: Copyright © 2023 Lara Bargmann, Heike Wehrheim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.07967 (`arXiv:2301.07967v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, theorems, corollaries, and the Section 5 Message Passing with fence proof outline from `main.tex` (`arXiv:2301.07967`).

- **Upstream library reuse**: `TransitionSystem` extends `Cslib.LTS` (using `Cslib.LTS.MTr` for multi-step executions); `IsForwardSimulation` builds directly on `Cslib.LTS.IsSimulation` and proves trace inclusion via `Cslib.LTS.IsSimulation.traces_subset`; domain guards use `Relation.dom` (`Cslib.Foundations.Relation.Domain`); and standard set, order, finset, and countability infrastructure is imported from `Mathlib`.
- **Standing conventions**: Consistent with Section 2.1 (`main.tex:142`) and `I_{PSO}` (`main.tex:271`), initial states of both `tsPSO` and `tsPP` initialize shared memory to `0` (`s(x) = 0`) and all write buffers to empty (`not_traceEquiv_literal_ppInit` records that omitting `s(x) = 0` from `I_{PP}` at `main.tex:586` would break trace equivalence). In Figure 10 (`main.tex:692`), the global initial assertion uses `[x = 0]_2 ∩ [y = 0]_2` (correcting the repeated `[x = 0]_2` print typo).

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2301_07967.Defs` | Program syntax, operational semantics (`LocalStep`, `ParStep`, `CombinedStep`, `LiftedMemStep`), `TransitionSystem`, `wlp` properties (Fig. 5), `vps` (`def:beta`), view-based assertions (`def:assertions`), axiom hierarchy (`Core`, `SharedVars`, `Fences`, `MsgPassing`), forward/backward simulations, and PSO/PPSO transition systems (`tsPSO`, `tsPP`, `tsPPWf`). |
| `Papers.arxiv_2301_07967.Axioms` | Properties of `vps`, `β`-stability of all view-based assertions, Lemmas `lem:overapprox`, `lem:fencestable`, and `lem:readstable`, derived Section 5 reasoning rules, and `eq:subs-rd`. |
| `Papers.arxiv_2301_07967.Simulation` | Forward/backward simulation soundness, reachability invariants and Lemma `lem:bsim`, Theorems `th:fsim` and `th:bsim`, Corollary `cor:treq` (`TraceEquiv` between `tsPSO`, `tsPP`, and `tsPPWf`), and counterexample witnesses for `main.tex:586, 631`. |
| `Papers.arxiv_2301_07967.PPSO` | Flush-reordering lemmas and proof of Theorem `th:psoaxioms` (`ppso_satisfies_fences`, `ppso_not_satisfies_msgPassing`, `pso_axioms_theorem`). |
| `Papers.arxiv_2301_07967.PPSOCounterexamples` | Compiling counterexample witnesses showing that the literal Figure 9 `interf_{PP}` violates **SV1** and **RW1** on reachable states, and raw `tsPP` violates **C2** on unreachable duplicate-timestamp states. |
| `Papers.arxiv_2301_07967.Example` | Owicki–Gries Hoare triples and proof outlines (`def:correct`), operational soundness (`validProofOutline_sound`), worked interference triple (`main.tex:743-783`), Lemma `th:proofoutline` (Fig. 10), end-to-end MP-with-fence correctness on PPSO and PSO, MP-without-fence weak outcome (`r₁ = 1 ∧ r₂ = 0`) on PSO, and concrete non-degenerate joint non-vacuity witnesses. |

## Formalized Results

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2301_07967` |
| :--- | :--- |
| §2.1–2.3 Program & PSO semantics (`fig:locprosem`, `fig:psosem`, `main.tex:114-325`) | `Act`, `BasicCom`, `Com`, `LocalStep`, `ParStep`, `CombinedStep`, `LiftedMemStep`, `PSOState`, `PSOInit`, `PSOFlushStep`, `flPSO`, `PSOActStep`, `tsPSO` |
| Fig. 2 MP without fence weak outcome (`fig:mp`, `main.tex:276-296, 328-331`) | `mpNoFenceProg`, `mpNoFence_weak_outcome_on_pso` |
| Fig. 5 `wlp` properties (`fig:wlp`, `main.tex:336-352`) | `wlp`, `dis`, `relImage`, `wlp_univ`, `wlp_anti_mono`, `wlp_comp`, `relImage_wlp_subset`, `wlp_inter`, `wlp_iInter`, `wlp_union_subset` |
| Definition `def:beta` (`main.tex:397-402`) | `IsVpsCandidate`, `vps`, `BetaStable`, `vps_isVpsCandidate`, `le_vps_of_isVpsCandidate`, `vps_refl`, `vps_trans` |
| Definition `def:assertions` & `eq:subs-rd` (`main.tex:419-424, 553`) | `impossibleVal`, `definiteVal`, `maxView`, `syncedVal`, `condObs`, `betaStable_{impossibleVal,definiteVal,maxView,syncedVal,condObs}`, `local_subs_rd` |
| Figs. 6–7 Axiom hierarchy (`main.tex:430-532`) | `SatisfiesCore`, `SatisfiesSharedVars`, `SatisfiesMP`, `SatisfiesMsgPassing`, `SatisfiesFNC`, `SatisfiesFences` |
| Lemma `lem:overapprox` (`main.tex:460-462`) | `wlp_T_of_wlp_interf` |
| Lemma `lem:fencestable` (`main.tex:486-488`) | `wlp_T_fence_of_betaStable` |
| Lemma `lem:readstable` (`main.tex:506-508`) | `wlp_T_rd_of_betaStable` |
| §4.1 Prophetic PSO (`fig:ppsem`, `main.tex:565-589`) | `PPState`, `PPInit`, `ppVal`, `fresh`, `nextFlush`, `PPFlushStep`, `flPP`, `PPActStep`, `tsPP`, `PPWellFormed`, `PPWfState`, `tsPPWf` |
| Definitions `def:fsim`, `def:bsim` (`main.tex:595-610`) | `IsForwardSimulation`, `IsBackwardSimulation`, `traces_subset_of_forwardSimulation`, `traces_subset_of_backwardSimulation` |
| Theorem `th:fsim` (`main.tex:612-614`) | `forwardRel`, `forwardRel_isForwardSimulation`, `exists_forwardSimulation_pp_pso`, `exists_forwardSimulation_ppWf_pso` |
| Lemma `lem:bsim` (`main.tex:625-627`) | `ppWellFormed_of_reachable`, `reachable_pp_last_timestamp_fresh` |
| Theorem `th:bsim` (`main.tex:629-631`) | `backwardRel`, `backwardRel_isBackwardSimulation`, `exists_backwardSimulation_pso_pp` |
| Corollary `cor:treq` (`main.tex:634-636`) | `traceEquiv_pso_pp`, `traceEquiv_pso_pp_unrestricted`, `traceEquiv_pp_ppWf`, `traceEquiv_pso_ppWf`, `pso_mtr_to_ppWf_mtr` |
| Fig. 9 & Theorem `th:psoaxioms` (`main.tex:641-674, 892-976`) | `maxTS`, `vmaxPP`, `vmaxPPWf`, `interfPP`, `interfPPWf`, `flPP_le_vps`, `flPPWf_le_vps`, `ppso_satisfies_fences`, `ppso_not_satisfies_msgPassing`, `pso_axioms_theorem` |
| Definition `def:correct` (`main.tex:680-685`) | `HoareTriple`, `ThreadOutline`, `ConcurrentOutline`, `ThreadOutline.LocallyCorrect`, `ConcurrentOutline.GloballyCorrect`, `ConcurrentOutline.Valid`, `validProofOutline_sound` |
| Fig. 10, worked triple & Lemma `th:proofoutline` (`main.tex:688-783`) | `mpFenceOutline`, `mpFenceProg`, `mpFenceInitAssert_subset_pre`, `mpFence_worked_interference`, `mpFence_proofOutline_valid`, `mpFence_valid_on_ppso`, `mpFence_correct_on_ppso`, `mpFence_correct_on_pso` |
| Non-vacuity witnesses | `nonvacuity_fences_ppso`, `nonvacuity_mpFence_ppso` |

## Formalization Notes

The following remarks document minor technical adjustments needed when formalizing the proofs in `arXiv:2301.07967` verbatim in Lean 4; each discrepancy is accompanied by a compiling witness under standard Lean axioms and a sharp repair preserving all downstream results.

1. **Timestamp-ordering guard in the backward-simulation relation `B` (`main.tex:629-631`)**:
   In Definition `def:bsim` (`main.tex:603-609`), condition (2) quantifies universally over all states `σ₂' ∈ Σ_{PP}` without a reachability restriction, while the literal relation `B(σ₁, σ₂) ↔ σ₁.s = σ₂.s ∧ ∀ t x, σ₁.wb^{t,x} = (σ₂.wb^{t,x}).val` (`main.tex:631`) does not constrain timestamps on unreachable `Σ_{PP}` states. On an unreachable state whose write buffer contains decreasing timestamps, reversing a `PSO-Write` step violates the strict-monotonicity requirement of `fresh` in `PP-Write`, as verified by `Papers.arxiv_2301_07967.not_backwardSimulation_literal_B`. Conjoining the timestamp well-formedness invariant `PPBackwardWF σ₂` (strictly increasing per buffer, disjoint across buffers, bounded below in `ℚ`, satisfied by every reachable state via `ppWellFormed_of_reachable`) yields the repaired relation `backwardRel`, which is a total backward simulation (`backwardRel_isBackwardSimulation`, `exists_backwardSimulation_pso_pp`) for `[Countable Tid] [Countable VarG]` and yields `traceEquiv_pso_pp_unrestricted` for arbitrary `Tid` and `VarG`.

2. **Interference relation `interf_{PP}` and well-formed state space for Theorem `th:psoaxioms` (`main.tex:653, 907-942`)**:
   - Figure 9 (`main.tex:653`) defines `interf_{PP}(t, wr(x, v)) = T_{PP}(t, wr(x, v)) ⨾ FL_{PP}`, and the Appendix A.2 proof sketches for **SV1** and **RW1** (`main.tex:924-942`) treat `T_{PP}(t, a_r)` as pure flushing. When `a_r` performs a read after flushing an intervening buffered write to `x` whose value overwrites `v`, commuting `interf_{PP}` past `T_{PP}(t, a_r)` can fail even from reachable initial-zero states: `Papers.arxiv_2301_07967.not_sv1_interfPPLiteral_reachable` (for **SV1**) and `Papers.arxiv_2301_07967.not_rw1_interfPPLiteral_reachable` (for **RW1**) exhibit concrete reachable counterexamples.
   - Additionally, on the unguarded raw state space `Σ_{PP}` (`main.tex:586`), unreachable states carrying duplicate minimum timestamps across distinct buffers block `nextFlush` permanently and violate **C2**, as verified by `Papers.arxiv_2301_07967.not_c2_raw_pp`.
   - **Repair**: Restricting to the trace-equivalent well-formed subsystem `tsPPWf` (`traceEquiv_pso_ppWf`) while keeping `vmaxPP` verbatim and defining `interfPP t (wr x v) σ σ'` to allow either no change (`σ' = σ`), a single `PP-Write` step (`PPActStep σ t (wr x v) σ'`), or a direct shared-memory overwrite of `x` to `v` leaving all buffers unchanged (`σ'.wb = σ.wb ∧ σ'.s = Function.update σ.s x v`) satisfies all fourteen axioms of `Core`, `SharedVars`, and `Fences` (`ppso_satisfies_fences`), fails `MsgPassing` for every nonempty compatible `sync` (`ppso_not_satisfies_msgPassing`), and establishes Theorem `th:psoaxioms` (`pso_axioms_theorem`) and all Section 5 applications (`mpFence_valid_on_ppso`, `mpFence_correct_on_ppso`, `mpFence_correct_on_pso`).
