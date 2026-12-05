# Fever: Optimal Responsive View Synchronisation (`arXiv:2301.09881`)

A Lean 4 formalization of Andrew Lewis-Pye and Ittai Abraham, *"Fever: Optimal Responsive View
Synchronisation"* (`arXiv:2301.09881`), proving the core view-synchronisation invariants, worst-case
and optimistic-responsiveness complexity bounds, random-leader expectation bounds, and bounded
clock-drift analysis under standard Lean axioms. All declarations live inside
`namespace Papers.arxiv_2301_09881` and are exported via `Papers/arxiv_2301_09881.lean`.

Four subtle boundary conditions in the preprint's statements and pseudocode (detailed with compiling
counterexample theorems and sharp repaired theorems in [Formalization Notes](#formalization-notes))
are clarified so that every theorem holds unconditionally in the formalized continuous-time partial
synchrony model.

## Source & Attribution

- **Title**: *Fever: Optimal Responsive View Synchronisation*
- **Author(s)**: Andrew Lewis-Pye, Ittai Abraham
- **Copyright**: Copyright (c) 2023 Andrew Lewis-Pye and Ittai Abraham
- **Source**: https://arxiv.org/abs/2301.09881 (`arXiv:2301.09881`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2301_09881.lean` | Root export importing all nine submodules |
| `Papers/arxiv_2301_09881/Defs.lean` | `FeverParams`, `PartialClockSync`, `RawTrace` (closed-form local clocks, views, reach times, word counters), `FeverExecution`, and `tView` |
| `Papers/arxiv_2301_09881/CoreLemmas.lean` | View monotonicity, Lemmas 1–4, Definition 1 (`tView`), epoch sequentiality, and view-synchronisation liveness |
| `Papers/arxiv_2301_09881/Complexity.lean` | `HasStartedByGST`, `tStar`, Lemma 5 (word complexity and latency), and Theorem 1 (`f = 0`, general `f`, `f = t`) |
| `Papers/arxiv_2301_09881/Responsiveness.lean` | Section 5.1 responsiveness and word complexity between consecutive honest leaders |
| `Papers/arxiv_2301_09881/Extensions.lean` | Table 1 static oblivious random-permutation leader expectation and Section 5.2 bounded clock-drift / atomic-clock analysis |
| `Papers/arxiv_2301_09881/Witnesses.lean` | Concrete non-degenerate executions (`f = 1`, `f = 0` with `δ ≪ Δ`, and bounded-drift model) proving joint non-vacuity of all main hypotheses |
| `Papers/arxiv_2301_09881/CounterexamplesFast.lean` | Counterexample witnesses for the fast-quorum race (Lemma 4 / Condition 2) and the `f = 0` pre-startup latency gap |
| `Papers/arxiv_2301_09881/CounterexamplesBurst.lean` | Counterexample witness showing unbounded Fever words in `(GST + Δ, t*]` |
| `Papers/arxiv_2301_09881/CounterexamplesAlg1.lean` | `Alg1GuardedExecution` and counterexample witness for Algorithm 1's `v' ≥ v` view-certificate guard |

## Mapping to `main.tex`

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2301_09881` | Notes |
| :--- | :--- | :--- |
| Section 2 setup & partial clock sync (L253–295) | `FeverParams`, `PartialClockSync`, `RawTrace`, `FeverExecution` | Continuous-time (`ℝ`) partial synchrony with `n > 3t`, `k ≥ 3`, `x ≥ 2`, `Γ = xΔ`, unknown `0 ≤ f ≤ t` and `0 < δ ≤ Δ` |
| View synchronisation Condition (1) (L301) | `FeverExecution.view_monotonicity` | Monotone views for every correct processor |
| View synchronisation Condition (2) (L302) | `FeverExecution.view_sync_liveness` | Sharp post-GST synchronization & QC completion (see Note 1) |
| Complexity measures `t*` (L310) | `FeverExecution.tStar`, `RawTrace.feverWordCount` | Least post-GST honest-leader QC production time `t* > GST` |
| Section 3 & Algorithm 1 (L319–405) | `RawTrace.clock`, `RawTrace.view`, `FeverExecution` | Follows Section 3 prose for VC formation (see Note 2) |
| Lemma 1 (`\label{lem1}`, L418–441) | `FeverExecution.lemma1_partial_clock_sync` | `(†_{Γ, t})` holds at all times `t ≥ 0` |
| Lemma 2 (`\label{lem2}`, L443–454) | `FeverExecution.lemma2_first_initial_view`, `lemma2_clock_le`, `lemma2_no_higher_view`, `lemma2_exists_enter` | First entry into views `≥ v` for initial `v` |
| Definition 1 & epoch sequentiality (L456–462) | `FeverExecution.tView`, `tView_strict_mono`, `qc_epoch_sequential`, `firstQCTime_epoch_lt` | Strict monotonicity of `t(v)` and sequential QCs within each epoch |
| Lemma 3 (`\label{lem3}`, L466–472) | `FeverExecution.lemma3_next_initial_view_time`, `lemma3_eq_rhs` | Exact formula for `t(v + k)` as minimum over `t(v) + kΓ` and `s_j + (k - 1 - j)Γ` |
| Lemma 4 (`\label{lem4}`, L479–484) | `FeverExecution.lemma4_honest_leader_qcs` | Sharp multi-view QC existence for `[v, v + k - 2)` (see Note 1) |
| Lemma 5 (`\label{lem5}`, L486–493) | `FeverExecution.lemma5_word_complexity`, `lemma5_word_complexity_of_pre_gst_vc`, `lemma5_latency_pos_faults`, `lemma5_latency_zero_faults`, `lemma5_latency` | `≤ (f + 6)n` words in `(GST + 2δ, t*]` and `t* - GST ≤ 3kxΔf + (3x + 6)δ` under `HasStartedByGST` (see Notes 3 & 4) |
| Theorem 1 (`\label{t1}`, L164–172) | `FeverExecution.theorem1_fever`, `theorem1_f_zero`, `theorem1_f_eq_t` | Combined `O(fn + n)` words and `O(Δf + δ)` latency, with `f = 0` and `f = t` specializations |
| Table 1 random-leader expectation (L206–237, L495) | `sum_leadingByzCount_eq`, `expectedLeadingByz_eq`, `expectedLeadingByz_lt_half`, `expected_random_leader_bounds` | Exact expectation `f / (n - f + 1) < 1 / 2` over uniform leader permutations, yielding `O(Δ)` expected latency and `O(n)` expected word complexity |
| Section 5.1 consecutive honest leaders (L500–506) | `FeverExecution.section5_1_consecutive_honest_leaders` | `O(f*n + n)` words and `O(f*Δ + δ)` latency between consecutive post-GST honest-leader epochs |
| Section 5.2 bounded clock drift (L508–535) | `BoundedDriftModel`, `BoundedDriftModel.partialClockSync_forever`, `atomic_clock_drift_budget` | Indefinite preservation of `(†_{Γ, t})` across oscillating synchronous/asynchronous intervals and atomic-clock `> 5 × 10^5`-year drift budget |

Section 6's `Question 1` (`main.tex:545–547`) is an open research question rather than a claimed
result, and the Appendix (`main.tex:703–714`) provides informal background discussion of Cogsworth
and Naor–Keidar; neither contains formal theorems to prove. Joint non-vacuity of the formalized
hypotheses is established on concrete `n = 4, t = 1` executions in `Witnesses.lean`
(`nonvacuity_theorem1_byzantine`, `nonvacuity_theorem1_optimistic`, and
`nonvacuity_bounded_drift`).

## Formalization Notes

During formalization of `arXiv:2301.09881`, four subtle edge cases in the compiled TeX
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

## Building & Verification

```bash
lake build
```
