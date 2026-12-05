# Automatic and Incremental Repair for Speculative Information Leaks (`arXiv:2305.10092`)

Lean 4 formalization of Joachim Bard, Swen Jacobs, and Yakir Vizel,
*"Automatic and Incremental Repair for Speculative Information Leaks"* (`arXiv:2305.10092v1`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Automatic and Incremental Repair for Speculative Information Leaks*
- **Author(s)**: Joachim Bard, Swen Jacobs, Yakir Vizel
- **Copyright**: Copyright © 2023 Joachim Bard, Swen Jacobs, Yakir Vizel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.10092 (`arXiv:2305.10092v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All 12 numbered definitions, remarks, algorithms, lemmas, and theorems in
`main.tex` (plus the Section 4.2 fence-placement heuristics and
the Figure 1 Spectre v1 motivating example) are formalized inside `namespace Papers.arxiv_2305_10092`
on top of `Cslib`'s labeled transition system library
(`Cslib.Foundations.Semantics.LTS.{Basic, Execution, OmegaExecution, HasTau, Simulation}`).
Both bounded (`k : ℕ`) and unbounded (`k = ⊤`) speculation windows are treated uniformly via
`k : WithTop ℕ`.

### Modules

- [`Papers/arxiv_2305_10092.lean`](Papers/arxiv_2305_10092/): umbrella module re-exporting the
  formalization.
- [`TransitionSystem.lean`](Papers/arxiv_2305_10092/TransitionSystem.lean): transition systems over `Cslib.LTS`, finite and
  infinite executions, safety/unsafety, inductive invariants, and the rule-based SPACER/PDR
  procedure (Algorithm 1, `alg:spacer`) with full invariant preservation and soundness.
- [`ProgramSemantics.lean`](Papers/arxiv_2305_10092/ProgramSemantics.lean): low-level programs with dependently sorted
  variables, standard transition semantics `M`, Remark 1 (`cor:tr_inst`), threat models, and
  Constant-Time Security (Definition 1, `def:security`).
- [`SpeculativeSemantics.lean`](Papers/arxiv_2305_10092/SpeculativeSemantics.lean): speculative execution semantics `M̂`
  with fence variables and speculation bound `k : WithTop ℕ`, Lemma 1 (`lemma:simulation`),
  Lemma 2 (`lemma:gspec`), Speculative Constant-Time Security, and Lemma 3 (`lemma:soundness`).
- [`Repair.lean`](Papers/arxiv_2305_10092/Repair.lean): speculative split points and non-speculative prefixes / speculative
  suffixes (Definition 2), fence insertion `M̂_i` (Definition 3), Lemma 4 (`lemma:repair`),
  Lemma 5 (`lemma:refinement`), and fence-independent `(X, spec)` PDR frame preservation across
  `AddFence`.
- [`CureSpec.lean`](Papers/arxiv_2305_10092/CureSpec.lean): the incremental repair procedure `CureSpec` (Algorithm 2,
  `alg:spacer_repair`), Theorem 1 (`thm:correctness`) and its security corollary, unconditional
  SPACER rule-calculus completeness for safe systems, and the Section 4.2 after-branch and
  before-memory placement heuristics.
- [`Examples.lean`](Papers/arxiv_2305_10092/Examples.lean): the Figure 1 Spectre v1 motivating example (safe and
  constant-time secure in `M`, unsafe and leaking in unfenced `M̂`, safe and speculative
  constant-time secure after fencing `readA`), constructive joint non-vacuity of Theorem 1 and
  both Section 4.2 heuristics, and compiling counterexamples supporting the notes below.

## Paper-to-Lean Mapping

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2305_10092` | Notes |
| :--- | :--- | :--- |
| Figure 1 (`fig:spec_fence_semantics`, `main.tex:245-289`) | `spectreProgram`, `spectreProgram_constant_time_secure`, `spectreProgram_unfenced_unsafe`, `spectreProgram_unfenced_not_spec_ct`, `spectreProgram_fenced_safe`, `spectreProgram_fenced_spec_ct` | Concrete Spectre v1 example; also witnesses sharpness of the safety hypothesis in Lemma 3. |
| Algorithm 1 (`alg:spacer`, `main.tex:472-536`) | `SpacerState`, `SpacerInvariant`, `SpacerStep`, `SpacerInvariant.init`, `SpacerInvariant.step`, `SpacerInvariant.rtc_step`, `SpacerInvariant.safe_sound`, `SpacerInvariant.cex_sound` | All 10 rule-calculus transitions, full invariant maintenance, and soundness of `SAFE` / `CEX`. |
| Remark 1 (`cor:tr_inst`, `main.tex:596-604`) | `Program.ExecutesIn`, `Program.IsAssertionViolationAt`, `Program.remark_tr_inst_step`, `Program.remark_tr_inst_assertion_violation` | Unique active instruction per non-`⊥` step and reaching `pc = ⊥` via a failing `assert`. |
| Definition 1 (`def:security`, `main.tex:651-658`) | `ThreatModel`, `LowEquiv`, `StateIndistinguishable`, `Program.IsConstantTimeSecure`, `Program.IsConstantTimeSecure.omega`, `Program.IsConstantTimeSecure.mono_vinst` | Finite and `ωSequence` Constant-Time Security plus monotonicity in `VInst`. |
| Lemma 1 (`lemma:simulation`, `main.tex:792-797`) | `simRel`, `simRel_init`, `lemma_simulation`, `lemma_simulation_strong_of_empty` | Weak simulation (`Cslib.LTS.IsSimulation` into `(specLTS P vinst k).saturate`); strong 1-step simulation when `vinst = ∅`. |
| Lemma 2 (`lemma:gspec`, `main.tex:799-809`) | `lemma_gspec` | Every counterexample of `M̂` when `M` is SAFE (`hsafeM`) starts with `spec = 0`, ends with `spec > 0`, and has a unique transition from `spec = 0` to `spec > 0`. |
| Lemma 3 (`lemma:soundness`, `main.tex:811-818`) | `IsVulnerableExec`, `SpecMemIndistinguishable`, `IsSpecConstantTimeSecure`, `IsSpecConstantTimeSecure.omega`, `lemma_soundness` | Constant-Time Security of `M` + safety of `M̂` implies Speculative Constant-Time Security of `M̂`. |
| Algorithm 2 (`alg:spacer_repair`, `main.tex:873-913`) | `CureSpecState`, `CureSpecInvariant`, `CureSpecStep`, `CureSpecInvariant.init`, `CureSpecInvariant.step`, `CureSpecInvariant.rtc_step`, `CureSpecInvariant.safe_sound` | Incremental SPACER + `AddFence` loop over the fence-independent `(X, spec)` frame state. |
| Definition 2 (`main.tex:921-928`) | `IsSpeculativeSplitPoint`, `nonSpecPrefix`, `specSuffix`, `exists_unique_speculativeSplitPoint`, `nonSpecPrefix_spec_zero`, `specSuffix_spec_pos` | Unique split of a counterexample into non-speculative prefix `π_ns` (`spec = 0`) and speculative suffix `π_s` (`spec > 0`). |
| Definition 3 (`main.tex:936-943`) | `specInit`, `specInit_addFence_self`, `specInit_addFence_ne` | Inserting a fence at `i` updates `B` to `insert i B` (`fence_i = true`). |
| Lemma 4 (`lemma:repair`, `main.tex:952-960`) | `InSpecSuffix`, `lemma_repair`, `exists_inSpecSuffix_of_bad`, `specTS_safe_of_all_fenced` | Inserting a fence at any instruction `i ∈ π_s` eliminates the counterexample `π` (no execution of `M̂_i` projects to `π` on `(X, spec)`). |
| Theorem 1 (`thm:correctness`, `main.tex:981-990`) | `thm_correctness_restricted`, `thm_correctness`, `thm_correctness_security`, `cureSpec_addFence_count_le`, `spacer_terminates_on_safe`, `thm_correctness_joint_nonvacuity` | Finite termination, safety, and Speculative Constant-Time Security of `CureSpec` (under non-speculative safety `hsafeM`), with an explicit constructive joint non-vacuity witness. |
| Lemma 5 (`lemma:refinement`, `main.tex:994-999`) | `refinementRel`, `refinementRel_init`, `lemma_refinement`, `lemma_refinement_reachability`, `spacerInvariant_addFence`, `liftSafeInductiveInvariant` | Weak simulation `M̂_i ≤_sim M̂`, step-bounded reachability inclusion, and incremental PDR frame preservation across `AddFence`. |
| Section 4.2 Heuristics (`sec:extensions`, `main.tex:1026-1055`) | `afterBranchTargets`, `exists_afterBranch_inSpecSuffix`, `exists_beforeMemory_inSpecSuffix`, `specTS_safe_of_afterBranch_fenced`, `specTS_safe_of_beforeMemory_fenced`, `thm_correctness_afterBranch`, `thm_correctness_beforeMemory` | Completeness and correctness of the *after-branch* (under `hsafeM` and `0 < k`) and *before-memory* (under `hsafeM` and `hnoAssert`) fence-placement heuristics. |

## Formalization Notes

During formalization of `arXiv:2305.10092`, two small discrepancies in the symbolic formulas of
`main.tex` and two implicit hypotheses required explicit clarification so that the main theorems
hold verbatim, together with two standard notation/typography clarifications:

1. **Fence guard on the auxiliary assertion transition `τ̂_{a_i}` (`main.tex:773` vs. Figure 1(c),
   `main.tex:279-280`, and Theorem 1, `main.tex:981-990`):**
   Equation `main.tex:773` writes the assertion transition for `i ∈ VInst` as
   `τ̂_{a_i}(X̂, X̂') := pc = a_i → ((spec = 0 ? pc' = i : pc' = ⊥) ∧ id(X̂ \ {pc}))` without
   checking `fence_i ∧ spec > 0`. By contrast, Figure 1(c) (`main.tex:279-280`) places
   `assume(!(fence3 && spec))` immediately before `assert(!spec)`, and Section 4.2
   (`main.tex:1049-1050`) notes that placing a fence immediately before a vulnerable memory
   instruction prevents speculative leakage. Without the fence guard in `τ̂_{a_i}`, a conditional
   branch jumping directly to a vulnerable memory instruction `2 ∈ VInst` can enter `a_2` with
   `spec = 1` and immediately transition to `pc = ⊥` even when every instruction is fenced
   (`B = Set.univ`), violating Theorem 1 and the before-memory heuristic.
   - **Witness (literal unfenced formula):** `Papers.arxiv_2305_10092.unfenced_assert_counterexample`
     proves under standard Lean axioms that on the 3-location constant-time-secure program
     `directBranchProgram`, `specTSUnfenced` is `UNSAFE` for every speculation bound `k > 1` and
     every fence set `B : Set (Fin 3)` (including `B = Set.univ`).
   - **Repair used throughout:** `specLTS` / `specTS` include the fence stuttering guard
     `fence_i = true ∧ 0 < spec` at `pc = .check i` matching Figure 1(c), under which
     `directBranch_repaired_safe`, Lemma 4 (`lemma_repair`), Lemma 5 (`lemma_refinement`),
     Theorem 1 (`thm_correctness`), and `thm_correctness_beforeMemory` all hold unconditionally.

2. **Incremental PDR frame state across `AddFence` (`main.tex:869, 889, 905-907`):**
   Algorithm 2 initializes `F_0 = Init̂` (`main.tex:889`), where `Init̂` asserts `¬fence_i` for
   inactive fences `i ∉ B`, and `AddFence` (`main.tex:869, 905-907`) mutates `Init̂` to `Init̂_i`
   (setting `fence_i = true`) while leaving `F_0, …, F_N, F_∞` unchanged. Over full `SpecState`
   (including the fence valuation `ℱ`), `Init̂_i` and `Init̂` are disjoint whenever `i ∉ B`, so
   the SPACER invariant `Init̂_i → F_0` cannot be preserved on full `SpecState` without adjusting
   `F_0` or projecting out the constant fence variables.
   - **Witness (literal full-state `F_0 = Init̂`):**
     `Papers.arxiv_2305_10092.literal_init_frame_broken_by_addFence` (and its concrete
     instantiation `spectre_literal_init_frame_broken` on `spectreProgram`) prove under standard
     Lean axioms that `specInit P (insert i B)` and `specInit P B` are disjoint whenever `i ∉ B`,
     breaking `∀ s, specInit P (insert i B) s → specInit P B s`.
   - **Repair used throughout:** Algorithm 2 (`CureSpecState`, `CureSpecStep`) maintains the
     incremental SPACER frames over the fence-independent `(X, spec)` state projection
     `CoreSpecState` (`coreSpecTS`). Because the fence variables `ℱ` are fixed along every
     execution and `coreSpecTS` is equivalent to `specTS` for safety (`coreSpecTS_isSafe_iff`,
     `coreSpecTS_isUnsafe_iff`), `spacerInvariant_addFence` proves that all SPACER invariants
     (`Init → F_0`, `F_0 → Init`, monotonicity, relative inductiveness, frame safety, and `F_∞`
     inductiveness) are preserved verbatim across `AddFence`, and any resulting invariant lifts
     directly back to `specTS` via `liftSafeInductiveInvariant`.

3. **Non-speculative safety hypothesis `hsafeM` in Lemma 2, Theorem 1, and Section 4.2 heuristics
   (`main.tex:799-809, 981-990, 1026-1055`):**
   Because bad states in both `M` and `M̂` are defined by `pc = ⊥`, if the original program `M`
   already violates an assertion under standard (non-speculative) execution, then `M̂` can reach
   `pc = ⊥` with `spec = 0`. In that case, Lemma 2's conclusion that every counterexample ends
   with `spec > 0` fails, and no fence insertion (which only blocks transitions when `spec > 0`)
   can eliminate the non-speculative counterexample. The formalization therefore makes the
   non-speculative safety hypothesis `hsafeM : P.toTransitionSystem.IsSafe Program.bad` explicit
   in Lemma 2 (`lemma_gspec`), Theorem 1 (`thm_correctness`, `thm_correctness_restricted`,
   `thm_correctness_security`), and the Section 4.2 heuristics (`thm_correctness_afterBranch`,
   `thm_correctness_beforeMemory`, and their supporting lemmas).

4. **Absence of original `assert` instructions `hnoAssert` in the before-memory heuristic
   (`main.tex:1026-1055`):**
   The Section 4.2 *before-memory* heuristic restricts candidate fence positions to instructions in
   `VInst`. If the original program `P` contains an `assert` instruction outside `VInst` that holds
   under standard execution (`hsafeM`) but can fail along a misspeculated path, then reaching
   `pc = ⊥` via that `assert` does not execute any instruction in `VInst` and cannot be prevented
   by fencing `VInst` alone. Matching the paper's setting where `assert` is introduced solely to
   encode `assert(spec = 0)` checks before `VInst`, `exists_beforeMemory_inSpecSuffix`,
   `specTS_safe_of_beforeMemory_fenced`, and `thm_correctness_beforeMemory` explicitly include the
   hypothesis `hnoAssert : ∀ i, ¬ (P.instr i).isAssert`.

5. **Weak simulation for Lemmas 1 and 5 (`main.tex:792-797, 994-999`):**
   Because `M̂` introduces an auxiliary assertion check `a_i` before each `i ∈ VInst` and active
   fences introduce stuttering self-loops at `spec > 0`, a single transition of `M` corresponds to
   one or two transitions of `M̂` (step + assertion check), and a transition of `M̂_i` corresponds
   to either a matching step or a fence stutter in `M̂`. Lemmas 1 and 5 are therefore formalized
   as weak simulations (`Cslib.LTS.IsSimulation` into `.saturate`, absorbing `.tau` assertion-pass
   and fence-stutter steps), alongside the strong 1-step simulation
   `lemma_simulation_strong_of_empty` (when `VInst = ∅`) and step-bounded reachability inclusion
   `lemma_refinement_reachability`.

6. **Index typography in Algorithm 1 `MaxIndSubset` (`main.tex:520-522`):**
   Lines 520–522 of `main.tex` contain minor index typos (`j > N`, `F_∞ ← F_i`, and
   `∀ k ≥ j · F_j ← F_∞`) for the standard PDR invariant-detection rule. `SpacerStep.maxIndSubset`
   formalizes the intended rule (`j < N`, `F_{j+1} → F_j`, setting `F_∞ := F_j` and
   `F_k := F_j` for all `k ≥ j`), under which `SpacerInvariant.step` and `SpacerInvariant.safe_sound`
   hold.

## Building

```bash
lake build
```
