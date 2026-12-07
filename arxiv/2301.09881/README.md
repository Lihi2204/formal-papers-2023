# Fever: Optimal Responsive View Synchronisation (`arXiv:2301.09881`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Andrew Lewis-Pye and Ittai Abraham, *"Fever: Optimal Responsive View
Synchronisation"* (`arXiv:2301.09881`), proving the core view-synchronisation invariants, worst-case
and optimistic-responsiveness complexity bounds, random-leader expectation bounds, and bounded
clock-drift analysis under standard Lean axioms. All declarations live inside
`namespace Papers.arxiv_2301_09881` across the modules in `Papers/arxiv_2301_09881/`.

Six subtle boundary conditions in the preprint's statements and pseudocode (detailed with compiling
counterexample theorems and sharp repaired theorems in [Formalization Notes](#formalization-notes))
are clarified so that every theorem holds unconditionally in the formalized continuous-time partial
synchrony model.

## Source & Attribution

- **Title**: *Fever: Optimal Responsive View Synchronisation*
- **Author(s)**: Andrew Lewis-Pye, Ittai Abraham
- **Copyright**: Copyright (c) 2023 Andrew Lewis-Pye and Ittai Abraham
- **Source**: https://arxiv.org/abs/2301.09881 (`arXiv:2301.09881v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2301_09881/Defs.lean` | `FeverParams`, `PartialClockSync`, `RawTrace` (closed-form local clocks, views, reach times, word counters), `FeverExecution`, and `tView` |
| `Papers/arxiv_2301_09881/CoreLemmas.lean` | View monotonicity, Lemmas 1–4, Definition 1 (`tView`), epoch sequentiality, and view-synchronisation liveness |
| `Papers/arxiv_2301_09881/Complexity.lean` | `HasStartedByGST`, `tStar`, Lemma 5 (word complexity and latency), and Theorem 1 (`f = 0`, general `f`, `f = t`) |
| `Papers/arxiv_2301_09881/Responsiveness.lean` | Section 5.1 responsiveness and word complexity between consecutive honest leaders (`section5_1_consecutive_honest_leaders` and `section5_1_consecutive_honest_leaders_from_tp`) |
| `Papers/arxiv_2301_09881/ScheduledExecution.lean` | `RawTrace.scheduledFeverWordCount` and `ScheduledFeverExecution` generalizing Fever executions to arbitrary epoch leader schedules `leadFn : ℕ → Fin P.n` |
| `Papers/arxiv_2301_09881/DriftingTrace.lean` | Section 5.2 continuous-time drifting hardware clock trace `DriftingTrace` (`viewMsgSent/Recv`, `vcSent/Recv`, `qcProd/Recv`, `hwClock`) and `DriftingFeverExecution` deriving `spread_evolution` |
| `Papers/arxiv_2301_09881/DriftingExecution.lean` | Derived Section 5.2 `DriftingFeverExecution.sync_restore` and `partialClockSync_forever` theorems (without any assumed quiescence field) |
| `Papers/arxiv_2301_09881/Extensions.lean` | Table 1 static oblivious random-permutation leader expectations (`permLead3`, `ObliviousRandomLeaderExecutions`, `expected_random_leader_latency`, `expected_random_leader_word_complexity`), Section 5.2 re-exports (`DriftingTrace`, `DriftingFeverExecution`), `atomic_clock_drift_budget_drift`, and backwards-compatibility wrapper `BoundedDriftModel` |
| `Papers/arxiv_2301_09881/Witnesses.lean` | Concrete non-degenerate executions (`f = 1`, `f = 0` with `δ ≪ Δ`, and `BoundedDriftModel`) proving joint non-vacuity of the main Theorem 1 and drift hypotheses |
| `Papers/arxiv_2301_09881/WitnessesExtensions.lean` | Concrete `f = 1` witnesses (`randomLeaderWitness` on `params4` and `driftingFeverWitness` on `params6` with populated QCs, `u = 1/2`, and asymmetric drift `1 - ρ` vs `1 + ρ`) proving joint non-vacuity of `ObliviousRandomLeaderExecutions` and `DriftingFeverExecution` |
| `Papers/arxiv_2301_09881/CounterexamplesFast.lean` | Counterexample witnesses for the fast-quorum race (Lemma 4 / Condition 2) and the `f = 0` pre-startup latency gap |
| `Papers/arxiv_2301_09881/CounterexamplesBurst.lean` | Counterexample witness showing unbounded Fever words in `(GST + Δ, t*]` |
| `Papers/arxiv_2301_09881/CounterexamplesSec51.lean` | Counterexample witness showing unbounded Fever words in `(tp, tp']` when the first honest QC is delayed near `GST` |
| `Papers/arxiv_2301_09881/CounterexamplesSec52.lean` | Counterexample witness showing failure of synchrony restoration in synchronous intervals `[t_i, t_i + ℓ]` when `Γ = 2Δ` (`main.tex:526, 530`) |
| `Papers/arxiv_2301_09881/CounterexamplesAlg1.lean` | `Alg1GuardedExecution` and counterexample witness for Algorithm 1's `v' ≥ v` view-certificate guard |

## Mapping to `main.tex`

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2301_09881` | Notes |
| :--- | :--- | :--- |
| Section 2 setup & partial clock sync (L253–295) | `FeverParams`, `PartialClockSync`, `RawTrace`, `FeverExecution` | Continuous-time (`ℝ`) partial synchrony with `n > 3t`, `k ≥ 3`, `x ≥ 2`, `Γ = xΔ`, unknown `0 ≤ f ≤ t` and `0 < δ ≤ Δ` |
| View synchronisation Condition (1) (L301) | `FeverExecution.view_monotonicity` | Monotone views for every correct processor |
| View synchronisation Condition (2) (L302) | `FeverExecution.view_sync_liveness` | Sharp post-GST synchronization & QC completion (see Note 1) |
| Complexity measures `t*` (L310) | `FeverExecution.tStar`, `RawTrace.feverWordCount` | Least post-GST honest-leader QC production time `t* > GST` |
| Section 3 & Algorithm 1 (L319–405) | `RawTrace.clock`, `RawTrace.view`, `FeverExecution` | Follows Section 3 prose for VC formation (see Note 2) |
| Lemma 1 (L418–441) | `FeverExecution.lemma1_partial_clock_sync` | `(†_{Γ, t})` holds at all times `t ≥ 0` |
| Lemma 2 (L443–454) | `FeverExecution.lemma2_first_initial_view`, `lemma2_clock_le`, `lemma2_no_higher_view`, `lemma2_exists_enter` | First entry into views `≥ v` for initial `v` |
| Definition 1 & epoch sequentiality (L456–462) | `FeverExecution.tView`, `tView_strict_mono`, `qc_epoch_sequential`, `firstQCTime_epoch_lt` | Strict monotonicity of `t(v)` and sequential QCs within each epoch |
| Lemma 3 (L466–472) | `FeverExecution.lemma3_next_initial_view_time`, `lemma3_eq_rhs` | Exact formula for `t(v + k)` as minimum over `t(v) + kΓ` and `s_j + (k - 1 - j)Γ` |
| Lemma 4 (L479–484) | `FeverExecution.lemma4_honest_leader_qcs` | Sharp multi-view QC existence for `[v, v + k - 2)` (see Note 1) |
| Lemma 5 (L486–493) | `FeverExecution.lemma5_word_complexity`, `lemma5_word_complexity_of_pre_gst_vc`, `lemma5_latency_pos_faults`, `lemma5_latency_zero_faults`, `lemma5_latency` | `≤ (f + 6)n` words in `(GST + 2δ, t*]` and `t* - GST ≤ 3kxΔf + (3x + 6)δ` under `HasStartedByGST` (see Notes 3 & 4) |
| Theorem 1 (L164–172) | `FeverExecution.theorem1_fever`, `theorem1_f_zero`, `theorem1_f_eq_t` | Combined `O(fn + n)` words and `O(Δf + δ)` latency, with `f = 0` and `f = t` specializations |
| Table 1 random-leader expectation (L206–237, L495) | `sum_leadingByzCount_eq`, `expectedLeadingByz_lt_half`, `ScheduledFeverExecution`, `permLead3`, `ObliviousRandomLeaderExecutions`, `expected_random_leader_latency`, `expected_random_leader_word_complexity` | Exact combinatorial expectation `f / (n - f + 1) < 1 / 2` coupled to `ScheduledFeverExecution` traces via 3 random permutations + round-robin fallback (`permLead3`) under a `σ`-independent GST epoch `eCur ∈ [n, 2n)`, proving `𝔼[t* - GST] < 3kΓ = O(Δ)` and `𝔼[words in (GST + 2Δ, t*]] < 8n = O(n)` (see Note 7) |
| Section 5.1 consecutive honest leaders (L500–506) | `FeverExecution.section5_1_consecutive_honest_leaders`, `section5_1_consecutive_honest_leaders_from_tp`, `counterexample_section5_1_tp_window` | `O(f*n + n)` words in `(tp + δ, tp']` unconditionally (and in `(tp, tp']` when every correct processor reaches view `≥ v` by `tp` and every earlier honest initial view `u < v` broadcasts its VC by `tp`) and `O(f*Δ + δ)` latency between consecutive honest-leader epochs (see Note 5) |
| Section 5.2 bounded clock drift (L508–535) | `DriftingTrace`, `DriftingFeverExecution`, `DriftingFeverExecution.spread_evolution`, `sync_restore`, `partialClockSync_forever`, `atomic_clock_drift_budget_drift`, `counterexample_section5_2_sync_restore_gamma_eq_two_delta` | Derives clock-spread evolution and synchrony restoration as theorems from continuous-time drifting hardware clocks, VC/QC formation & delivery rules, and minimum QC latency `u > 0` under `(1 + ρ)/(1 - ρ) * Γ + (1 + ρ) * (x_vc + 3) * Δ < k * Γ`, proving `(†_{Γ, τ})` for all `τ ≥ 0` (see Note 6; `BoundedDriftModel` retained as compatibility wrapper) |

Section 6's `Question 1` (`main.tex:545–547`) is an open research question rather than a claimed
result, and the Appendix (`main.tex:703–714`) provides informal background discussion of Cogsworth
and Naor–Keidar; neither contains formal theorems to prove. Joint non-vacuity of the formalized
hypotheses is established on concrete `n = 4, t = 1` executions in `Witnesses.lean` and
`WitnessesExtensions.lean` (`nonvacuity_theorem1_byzantine`, `nonvacuity_theorem1_optimistic`,
`nonvacuity_bounded_drift`, `nonvacuity_random_leader`, and `nonvacuity_drifting_fever`).

## Formalization Notes

During formalization of `arXiv:2301.09881`, six subtle edge cases in the compiled TeX
(`main.tex`) were identified and resolved with sharp repaired
statements and compiling counterexample theorems (each verified under standard Lean axioms on valid
`n = 4, t = 1` executions):

1. **Fast-quorum progression in Lemma 4 (`main.tex:479–484`) and Condition (2) (`main.tex:302`)**:
   Lemma 4 states that every correct processor sees QCs for all views in `[v, v + k - 2)` before
   entering view `v + k`, and Condition (2) requires every correct processor to remain in `v` until
   receiving a QC for `v` or until `t + Γ`. However, once `n - t` fast correct processors form QCs
   rapidly (within `O(δ)` time) and advance to view `v + k`, their view messages can generate a VC
   for `v + k` that delivers to a slower correct processor before the QC for `v` arrives (and before
   `t(v) + Γ`). Additionally, when `x = 2` and `δ = Δ`, the arithmetic bound
   `t(v) + Γ + 2δ + (j + 1)Γ` equals `t(v) + kΓ` at the boundary `j = k - 3` (using `≤` rather
   than strict `<` on `firstQCTime` vs `t(v + k)`), and the proof at `main.tex:483` writes
   `j ∈ [0, v + k - 2)` where `v + j` with `j ∈ [0, k - 2)` is intended.
   - **Counterexample**: `Papers.arxiv_2301_09881.counterexample_lemma4_fast_quorum` constructs a
     valid `f = 0, GST = 0` execution in which, for every initial view `v`, all four correct
     processors enter view `v + k` strictly before processor `3` receives a QC for view `v` and
     strictly before `t(v) + Γ`.
   - **Repaired statements**: `FeverExecution.lemma4_honest_leader_qcs` proves that for every
     `j < k - 2`, the honest leader produces a QC for `v + j` with `firstQCTime` at most
     `t(v) + Γ + 2δ + (j + 1)Γ` and at most `min(t(v + k), t(v) + kΓ)`, and every correct processor
     receives it by `t(v) + Γ + 2δ + (j + 1)Γ + δ`; `FeverExecution.view_sync_liveness` establishes
     the corresponding post-GST view-completion and QC-delivery guarantee.

2. **Algorithm 1 `v' ≥ v` guard (`main.tex:393`) vs. Section 3 prose (`main.tex:332`)**:
   Line 393 of Algorithm 1 guards VC formation with `If p == lead(v') for v' ≥ v then`, whereas the
   protocol specification in Section 3 (`main.tex:332`) forms a VC whenever `lead(v')` receives
   `t + 1` distinct `view v'` messages without checking `v' ≥ v`. With the literal `v' ≥ v` guard,
   an honest leader whose local view advances past `v'` before delayed pre-GST `view v'` messages
   arrive drops those messages and never forms the VC, breaking `O(δ)` latency even when `f = 0` and
   `Γ ≤ GST`.
   - **Counterexample**: `Papers.arxiv_2301_09881.counterexample_alg1_view_guard_latency` (on
     `Alg1GuardedExecution`) shows that for every `0 < δ ≤ Δ`, a valid `f = 0` execution with
     `Γ ≤ GST` obeying the `v' ≥ v` guard produces post-GST QCs starting at view `6`, yet produces
     no QC before `GST + Γ = GST + 2Δ`.
   - **Repaired model**: `FeverExecution.hvc_form` follows the unguarded Section 3 prose
     (`main.tex:332`), under which Theorem 1 and Lemma 5 hold in full.

3. **Word-complexity measurement window `(GST + Δ, t*]` (`main.tex:310, 490`)**:
   The proof of Lemma 5 (`main.tex:490`) notes that `lead(v₀)` broadcasts a VC for `v₀` before `GST`
   so all correct processors reach at least `v₀` by `GST + Δ`. However, if `t + 1` pre-GST `view v₀`
   messages are delayed until after `GST`, `lead(v₀)` may only receive them by `GST + δ` and its VC
   may only arrive by `GST + 2δ` (at most `GST + 2Δ`). During `(GST + Δ, GST + 2Δ]`, slower correct
   processors can still send arbitrarily many `view` messages for intermediate initial views `< v₀`.
   - **Counterexample**: `Papers.arxiv_2301_09881.counterexample_word_complexity_gst_plus_delta`
     shows that for every `M : ℕ`, there exists a valid `f = 0` execution satisfying
     `HasStartedByGST` in which at least `M` Fever words are sent strictly inside `(GST + Δ, t*]`.
   - **Repaired statements**: `FeverExecution.lemma5_word_complexity` proves the exact `(f + 6)n`
     word bound over `(GST + 2δ, t*]` (hence also `(GST + 2Δ, t*]`) unconditionally; additionally,
     `FeverExecution.lemma5_word_complexity_of_pre_gst_vc` recovers the exact `(f + 6)n` bound over
     `(GST + δ, t*]` (and `(GST + Δ, t*]`) whenever pre-GST honest initial views have already
     broadcast their VCs by `GST`.

4. **Startup assumption for `f = 0` latency (`main.tex:492`)**:
   When `f = 0`, the latency proof at `main.tex:492` relies on at least `t + 1` correct processors
   having already entered non-negative views (`clock ≥ 0`) by `GST`. Under partial initial clock
   synchronisation `(†_{Γ, 0})` alone, if `GST = 0` and one correct processor starts at clock `0`
   while the remaining `n - 1` correct processors start at clock `-Γ`, the latter do not enter view
   `0` until global time `Γ = 2Δ`, preventing any QC before `GST + Γ` regardless of how small `δ`
   is. (In the same paragraph at `main.tex:492`, "`lead(v₀)` will produce a QC for view `v`" refers
   to the active view `w ∈ [v₀, v)` rather than `v` itself.)
   - **Counterexample**: `Papers.arxiv_2301_09881.counterexample_f_zero_latency_before_startup`
     constructs, for every `0 < δ ≤ Δ`, a valid `f = 0` execution with `GST = 0` satisfying
     `(†_{Γ, 0})` whose latency satisfies `t* - GST ≥ Γ = 2Δ`.
   - **Repaired statements**: `FeverExecution.lemma5_latency_zero_faults`, `lemma5_latency`, and
     `theorem1_fever` make explicit the standard startup hypothesis `FeverExecution.HasStartedByGST`
     (at least `t + 1` correct processors have `clock ≥ 0` at `GST`), which is implied automatically
     by either `Γ ≤ GST` (`hasStartedByGST_of_Γ_le_gst`) or synchronized initial clocks
     (`hasStartedByGST_of_sync_start`).

5. **Section 5.1 word-complexity window `(tp, tp']` near `GST` (`main.tex:504–505`)**:
   Section 5.1 (`main.tex:504–505`) states the `O(f*n + n)` word bound over `(tp, tp']` starting
   at the time `tp` when honest `lead(v)` produces the QC for initial view `v` (`t(v) ≥ GST`).
   When `t(v) = GST` (or even `t(v) > GST` when a fast quorum of `n - t` correct processors enters
   `v` and forms `QC(v)` at `tp < t(v) + δ` while a slower correct processor lags below `v` until
   after `tp`), slow correct processors can still remain in views `< v` during `(tp, tp + δ]` and
   send arbitrarily many `view` messages for earlier initial views `< v`. In particular, merely having
   `t + 1` correct processors reach `v` or `lead(v)` broadcast `VC(v)` strictly before `tp` is not
   enough to bound `(tp, tp']`.
   - **Counterexample**: `Papers.arxiv_2301_09881.counterexample_section5_1_tp_window` constructs,
     for every `M : ℕ`, a valid `f = 0` execution (`tpWindowTrace`) with `t(v) = GST`, honest
     `lead(v)` broadcasting `VC(v)` strictly before `tp` and `t + 1` correct processors entering `v`
     strictly before `tp`, honest `lead(v)` producing a QC for `v` at `tp`, and honest
     `lead(v + k)` producing the next QC at `tp'`, in which at least `M` Fever words are sent
     strictly inside `(tp, tp']`.
   - **Repaired statements**: `FeverExecution.section5_1_consecutive_honest_leaders` proves the
     sharp `(f* + 4)n` word bound over `(tp + δ, tp']` unconditionally once the QC from `tp` has
     propagated (in time `≤ δ`), and `FeverExecution.section5_1_consecutive_honest_leaders_from_tp`
     establishes the exact `(tp, tp']` bound under both explicit hypotheses `hall_at_tp` (every
     correct processor has reached at least view `v` by `tp`) and `hpre_vc_tp` (every earlier
     honest initial view `u < v` has already broadcast its VC by `tp`)—which hold, for example,
     when `VC(v)` and every earlier honest initial `VC(u)` (`u < v`) were sent by `tp - δ` with
     `tp ≥ GST + δ`.

6. **Section 5.2 synchrony restoration under `Γ = 2Δ` (`main.tex:514, 526, 530`)**:
   Section 5.2 (`main.tex:514, 526`) fixes `k = 3`, `Γ = 2Δ` (`x = 2`), and synchronous interval
   length `ℓ = 3(t + 3)Γ`, and claims (`main.tex:530`) that every synchronous interval `(t_i, t_i + ℓ)`
   restores `(†_{Δ, τ})`. However, if an earlier Byzantine leader sends a QC asymmetrically during an
   asynchronous period so that one fast correct processor leads the remaining `n - t - 1` correct
   processors by `Γ - u` (`< Γ`, e.g., `1.99 < 2`), then during subsequent synchronous intervals the
   fast processor can enter and exit views `3m + 2` in `u < x_vc * Δ` seconds before a `n - t` quorum
   remains in the view for `x_vc * Δ`, preventing any view-completion QC from resetting the clock
   offset even with zero clock drift (`ρ = 0`).
   - **Counterexample**: `Papers.arxiv_2301_09881.counterexample_section5_2_sync_restore_gamma_eq_two_delta`
     constructs a valid `DriftingFeverExecution params4` (`n = 4, t = 1, k = 3, Δ = 1, Γ = 2Δ = 2`)
     with `ρ = 0`, `u = 1 / 100`, `x_vc = 2`, `ℓ = 24 ≥ 3(t + 3)Γ`, and `tMax = 48` in which
     `(†_{Γ, τ})` holds for all `τ ≥ 0`, yet `(†_{(1 + ρ)Δ, τ})` fails for every `τ ≥ 42.01`,
     including throughout every synchronous interval `[t_i, t_i + ℓ]` for `i ≥ 1`.
   - **Repaired statements**: `DriftingFeverExecution.sync_restore` and `partialClockSync_forever`
     derive synchrony restoration to `syncRestoredSpread P ρ x_vc := max ((1 + ρ)Δ) ((2ρ / (1 - ρ))Γ + (1 + ρ)(x_vc + 3)Δ)`
     and global `(†_{Γ, τ})` preservation as **theorems** from Fever's trace-level certificate and
     view-completion rules under the sharp spacing condition
     `(1 + ρ) / (1 - ρ) * Γ + (1 + ρ) * (x_vc + 3) * Δ < k * Γ` (e.g., `x = 6`, `Γ = 6Δ`, `k = 3`,
     `x_vc = 2`, verified in `atomic_clock_drift_budget_drift` and `nonvacuity_drifting_fever`) and
     interval length `ℓ ≥ ((t + 1)k + 1)Γ / (1 - ρ) + (x_vc + 3)Δ`.

7. **Table 1 / Section 4.1 random-leader schedule & GST epoch model (`main.tex:203–237, 495`)**:
   In the formalization of `ObliviousRandomLeaderExecutions` (`Extensions.lean`), three modeling
   choices are made explicit in the theorem signatures and structure fields:
   - `permLead3 σ` models successive random leader permutations using three independent uniform
     permutations `σ : Fin 3 → Equiv.Perm (Fin P.n)` across epochs `[0, 3n)`, followed by a
     deterministic round-robin fallback for `e ≥ 3n` (which covers every relevant epoch `e₀ < eCur < e₁`
     since `|B| ≤ t < n / 3`).
   - `ObliviousRandomLeaderExecutions.hgst_epoch` restricts the family to a single `σ`-independent
     epoch `eCur ∈ [n, 2n)` reached by the maximum-clock correct processor at `GST` across all `σ`
     (which holds, for instance, under pre-GST network partition or `σ`-independent pre-GST clock
     progression; when pre-GST messages/QCs depend on `σ`, the epoch reached at `GST` varies with
     `σ`).
   - `expected_random_leader_word_complexity` measures expected Fever protocol words over the
     `(GST + 2Δ, t*]` window (aligned with Note 3's `(GST + 2δ, t*]` / `(GST + 2Δ, t*]` repair).

## Building & Verification

```bash
lake build
```
