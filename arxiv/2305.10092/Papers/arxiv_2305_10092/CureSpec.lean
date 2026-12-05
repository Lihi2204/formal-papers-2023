module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Bard, Swen Jacobs, Yakir Vizel,
   "Automatic and Incremental Repair for Speculative Information Leaks", arXiv:2305.10092,
   https://arxiv.org/abs/2305.10092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2305_10092.Repair

/-!
# The `CureSpec` Repair Algorithm, Correctness Theorem, and Heuristics

This module formalizes Algorithm 2 (`alg:spacer_repair`, `main.tex:873-913`), Theorem 1
(`thm:correctness`, `main.tex:981-991`), and Section 4.2 (`sec:extensions`, `main.tex:1026-1053`)
of Bard, Jacobs, and Vizel, "Automatic and Incremental Repair for Speculative Information Leaks"
(`arXiv:2305.10092`).

## Main definitions

- `CureSpecState`, `CureSpecState.init`, `CureSpecInvariant`, `CureSpecStep`: the rule-based
  incremental repair algorithm `CureSpec` (Algorithm 2, `alg:spacer_repair`).
- `afterBranchTargets`: candidate fence positions for the after-branch placement heuristic
  (Section 4.2, `main.tex:1036`).

## Main results

- `CureSpecInvariant.init`, `CureSpecInvariant.step`, `CureSpecInvariant.rtc_step`,
  `CureSpecInvariant.safe_sound`: preservation of incremental PDR invariants and soundness of
  the final safe inductive invariant certificate.
- `cureSpec_addFence_card_lt`, `cureSpec_addFence_count_le`: every `AddFence` step strictly
  enlarges `ℒ`, bounding the number of repair rounds by `|P| - |B₀|` (`main.tex:1296`).
- `thm_correctness_restricted`, `thm_correctness` (Theorem 1, `thm:correctness`,
  `main.tex:981-990`), `thm_correctness_security`: termination and correctness of `CureSpec`.
- `spacer_terminates_on_safe`, `spacer_terminates_from_init`: unconditional semantic
  completeness of the SPACER rule calculus on safe systems and from the initial state.
- `exists_afterBranch_inSpecSuffix`, `exists_beforeMemory_inSpecSuffix`,
  `specTS_safe_of_afterBranch_fenced`, `specTS_safe_of_beforeMemory_fenced`,
  `thm_correctness_afterBranch`, `thm_correctness_beforeMemory`: soundness and correctness of
  the after-branch and before-memory fence placement and activation heuristics (Section 4.2).
-/

public section

namespace Papers.arxiv_2305_10092

universe u v w z

/-!
## Algorithm 2 (`CureSpec`) and Theorem 1 (`thm:correctness`, `main.tex:873-990`)
-/

/-- Mutable state of `CureSpec` (Algorithm 2, `alg:spacer_repair`, `main.tex:879-891`):
the accumulated finite set `fences` (`ℒ`) of activated fences, the incremental SPACER state over
`CoreSpecState`, and the currently detected leaking execution `leakTrace` (`π`). -/
@[ext]
structure CureSpecState (Var : Type u) (SortOf : Var → Type v) (Loc : Type w) :
    Type (max u v w) where
  /-- Accumulated set of activated fences `ℒ`. -/
  fences : Finset Loc
  /-- Incremental SPACER solver state (`𝒬, N, F_0, …, F_∞, Reach`). -/
  spacer : SpacerState (CoreSpecState Var SortOf Loc)
  /-- Currently stored leaking execution `π` (`none` represents `⟨⟩`). -/
  leakTrace : Option (List (SpecState Var SortOf Loc))

/-- Initial state of `CureSpec` (`main.tex:888-891`) with initial fence set `B₀` (typically `∅`). -/
def CureSpecState.init {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (vinst : Set Loc) (k : WithTop ℕ) (B₀ : Finset Loc) :
    CureSpecState Var SortOf Loc where
  fences := B₀
  spacer := SpacerState.init (coreSpecTS P vinst k (B₀ : Set Loc))
  leakTrace := none

/-- Invariant maintained by `CureSpec` across all SPACER, `SpecLeak`, and `AddFence` transitions. -/
structure CureSpecInvariant {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (vinst : Set Loc) (k : WithTop ℕ)
    (st : CureSpecState Var SortOf Loc) : Prop where
  /-- The underlying SPACER state satisfies `SpacerInvariant` for the current fence set. -/
  spacer_inv : SpacerInvariant (coreSpecTS P vinst k (st.fences : Set Loc)) coreSpecBad st.spacer
  /-- Any stored trace `π` is a genuine leaking execution of the current speculative system. -/
  leak_valid : ∀ π, st.leakTrace = some π →
    ∃ hex : (specTS P vinst k (st.fences : Set Loc)).IsExecution π,
      specBad (π.getLast hex.ne_nil)

/-- Single-step transition relation of `CureSpec` (Algorithm 2, `alg:spacer_repair`,
`main.tex:893-910`), optionally restricting added fences to a candidate placement set
`allowed : Set Loc` (taking `allowed = Set.univ` for full `CureSpec`, `afterBranchTargets P` for
after-branch, or `vinst` for before-memory). -/
inductive CureSpecStep {Var : Type u} {SortOf : Var → Type v} {Loc : Type w} [DecidableEq Loc]
    (P : Program Var SortOf Loc) (vinst : Set Loc) (k : WithTop ℕ) (allowed : Set Loc) :
    CureSpecState Var SortOf Loc → CureSpecState Var SortOf Loc → Prop where
  /-- Any non-terminating rule of SPACER (Algorithm 1, excluding `Cex`). -/
  | spacerStep {st : CureSpecState Var SortOf Loc}
      {sp' : SpacerState (CoreSpecState Var SortOf Loc)}
      (hstep : SpacerStep (coreSpecTS P vinst k (st.fences : Set Loc)) coreSpecBad st.spacer sp') :
      CureSpecStep P vinst k allowed st { st with spacer := sp' }
  /-- **SpecLeak** (`main.tex:895-901`): when `𝒬` intersects `Reach`, extract and store a
      leaking execution `π` reaching `Bad̂`. -/
  | specLeak {st : CureSpecState Var SortOf Loc} {π : List (SpecState Var SortOf Loc)}
      (hcex : st.spacer.CanReturnCex)
      (hex : (specTS P vinst k (st.fences : Set Loc)).IsExecution π)
      (hbad : specBad (π.getLast hex.ne_nil)) :
      CureSpecStep P vinst k allowed st { st with leakTrace := some π }
  /-- **AddFence** (`main.tex:902-907`): given a stored leaking execution `π` with speculative
      split point `split` and an instruction `i ∈ π^{split}` in `allowed`, add `fence_i` to `ℒ`,
      reset `𝒬 ← ∅`, `Reach ← Init`, `π ← ⟨⟩`, and retain `N`, `F_0, …`, and `F_∞` unchanged. -/
  | addFence {st : CureSpecState Var SortOf Loc} {π : List (SpecState Var SortOf Loc)}
      {split : ℕ} {i : Loc}
      (htrace : st.leakTrace = some π)
      (hsplit : IsSpeculativeSplitPoint π split)
      (hi : InSpecSuffix i π split)
      (hallow : i ∈ allowed) :
      CureSpecStep P vinst k allowed st
        { fences := insert i st.fences
          spacer := { st.spacer with queue := ∅, reach := coreSpecInit P }
          leakTrace := none }

/-- The initial state of `CureSpec` satisfies `CureSpecInvariant`. -/
theorem CureSpecInvariant.init {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    (P : Program Var SortOf Loc) (vinst : Set Loc) (k : WithTop ℕ) (B₀ : Finset Loc) :
    CureSpecInvariant P vinst k (CureSpecState.init P vinst k B₀) where
  spacer_inv := SpacerInvariant.init (coreSpecTS P vinst k (B₀ : Set Loc)) coreSpecBad
  leak_valid _ h := by cases h

/-- Every rule of `CureSpec` preserves `CureSpecInvariant` (including incremental frame reuse
across `AddFence`). -/
theorem CureSpecInvariant.step {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    [DecidableEq Loc] {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ}
    {allowed : Set Loc} {st st' : CureSpecState Var SortOf Loc}
    (hinv : CureSpecInvariant P vinst k st)
    (hstep : CureSpecStep P vinst k allowed st st') :
    CureSpecInvariant P vinst k st' := by
  cases hstep with
  | spacerStep hsp =>
    exact ⟨hinv.spacer_inv.step hsp, hinv.leak_valid⟩
  | specLeak _ hex hbad =>
    refine ⟨hinv.spacer_inv, fun π' h ↦ ?_⟩
    cases h
    exact ⟨hex, hbad⟩
  | @addFence π split i htrace hsplit hi _ =>
    have hsub : (st.fences : Set Loc) ⊆ ((insert i st.fences : Finset Loc) : Set Loc) := by
      intro l hl
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hl))
    exact ⟨spacerInvariant_addFence hsub hinv.spacer_inv, fun _ h ↦ by cases h⟩

/-- Multi-step `CureSpec` runs preserve `CureSpecInvariant`. -/
theorem CureSpecInvariant.rtc_step {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    [DecidableEq Loc] {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ}
    {allowed : Set Loc} {st st' : CureSpecState Var SortOf Loc}
    (hinv : CureSpecInvariant P vinst k st)
    (hsteps : Relation.ReflTransGen (CureSpecStep P vinst k allowed) st st') :
    CureSpecInvariant P vinst k st' := by
  induction hsteps with
  | refl => exact hinv
  | tail _ hstep ih => exact ih.step hstep

/-- Soundness of `CureSpec`'s `Safe` return rule: `st.spacer.inv` lifts to a safe inductive
invariant certifying that `⟨M̂_ℒ, Bad̂⟩` is SAFE (`main.tex:986-990`). -/
theorem CureSpecInvariant.safe_sound {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ}
    {st : CureSpecState Var SortOf Loc} (hinv : CureSpecInvariant P vinst k st)
    (hsafe : st.spacer.CanReturnSafe coreSpecBad) :
    (specTS P vinst k (st.fences : Set Loc)).IsSafeInductiveInvariant specBad
      (fun s ↦ (∀ l, s.fences l = true ↔ l ∈ (st.fences : Set Loc)) ∧ st.spacer.inv s.toCore) ∧
    (specTS P vinst k (st.fences : Set Loc)).IsSafe specBad := by
  obtain ⟨hsi, _⟩ := hinv.spacer_inv.safe_sound hsafe
  have hlift := liftSafeInductiveInvariant hsi
  exact ⟨hlift, TransitionSystem.safe_of_safeInductiveInvariant hlift⟩

/-- Progress of `AddFence`: under `CureSpecInvariant`, any `AddFence` step adds a strictly new
fence (`i ∉ st.fences`), strictly increasing `st.fences.card` (`main.tex:991, 1296`). -/
theorem cureSpec_addFence_card_lt {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    [DecidableEq Loc] {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ}
    {st : CureSpecState Var SortOf Loc} {π : List (SpecState Var SortOf Loc)}
    {split : ℕ} {i : Loc}
    (hinv : CureSpecInvariant P vinst k st)
    (htrace : st.leakTrace = some π)
    (hsplit : IsSpeculativeSplitPoint π split)
    (hi : InSpecSuffix i π split) :
    i ∉ st.fences ∧ st.fences.card < (insert i st.fences).card := by
  obtain ⟨hex, hbad⟩ := hinv.leak_valid π htrace
  have hnotmem : i ∉ (st.fences : Set Loc) := (lemma_repair hex hbad hsplit hi).1
  have hnotmem' : i ∉ st.fences := fun h ↦ hnotmem (Finset.mem_coe.mpr h)
  exact ⟨hnotmem', by rw [Finset.card_insert_of_notMem hnotmem']; omega⟩

/-- Finite bound on `AddFence` applications (`main.tex:1296`): in any `CureSpec` run of `m` steps
represented by a sequence of states `run : Fin (m + 1) → CureSpecState`, the number of `AddFence`
steps is at most `Fintype.card Loc - (run 0).fences.card`. -/
theorem cureSpec_addFence_count_le {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    [DecidableEq Loc] [Fintype Loc] {P : Program Var SortOf Loc} {vinst : Set Loc}
    {k : WithTop ℕ} {allowed : Set Loc} {m : ℕ}
    (run : Fin (m + 1) → CureSpecState Var SortOf Loc)
    (hinv0 : CureSpecInvariant P vinst k (run 0))
    (hsteps : ∀ t : Fin m, CureSpecStep P vinst k allowed (run t.castSucc) (run t.succ)) :
    (Finset.univ.filter fun t : Fin m ↦
        (run t.castSucc).fences.card < (run t.succ).fences.card).card ≤
      Fintype.card Loc - (run 0).fences.card := by
  have hinv_all : ∀ t : Fin (m + 1), CureSpecInvariant P vinst k (run t) := by
    intro ⟨t, ht⟩
    induction t with
    | zero => exact hinv0
    | succ t ih => exact (ih (by omega)).step (hsteps ⟨t, by omega⟩)
  have hmono_step : ∀ {st st' : CureSpecState Var SortOf Loc},
      CureSpecInvariant P vinst k st → CureSpecStep P vinst k allowed st st' →
      st.fences.card ≤ st'.fences.card := by
    intro st st' hinv hst
    cases hst with
    | spacerStep _ => exact le_rfl
    | specLeak _ _ _ => exact le_rfl
    | addFence htrace hsplit hi _ =>
      exact le_of_lt (cureSpec_addFence_card_lt hinv htrace hsplit hi).2
  have hmono : ∀ t : Fin m, (run t.castSucc).fences.card ≤ (run t.succ).fences.card :=
    fun t ↦ hmono_step (hinv_all t.castSucc) (hsteps t)
  have hdiff : ∀ (n : ℕ) (r : Fin (n + 1) → CureSpecState Var SortOf Loc),
      (∀ t : Fin n, (r t.castSucc).fences.card ≤ (r t.succ).fences.card) →
      (Finset.univ.filter fun t : Fin n ↦
        (r t.castSucc).fences.card < (r t.succ).fences.card).card + (r 0).fences.card ≤
      (r (Fin.last n)).fences.card := by
    intro n
    induction n with
    | zero =>
      intro r _
      simp
    | succ n ih =>
      intro r hm
      have hih := ih (fun i ↦ r i.castSucc) (fun t ↦ hm t.castSucc)
      let S := Finset.univ.filter fun t : Fin (n + 1) ↦
        (r t.castSucc).fences.card < (r t.succ).fences.card
      let S' := Finset.univ.filter fun t : Fin n ↦
        (r t.castSucc.castSucc).fences.card < (r t.succ.castSucc).fences.card
      have hih' : S'.card + (r 0).fences.card ≤ (r (Fin.last n).castSucc).fences.card := by
        simpa only [S', Fin.castSucc_zero] using hih
      have hcard_split : S.card ≤ S'.card +
          (if (r (Fin.last n).castSucc).fences.card < (r (Fin.last (n + 1))).fences.card
            then 1 else 0) := by
        have hsub : S ⊆ insert (Fin.last n) (S'.map Fin.castSuccEmb) := by
          intro t ht
          rw [Finset.mem_insert, Finset.mem_map]
          revert ht
          refine Fin.lastCases (fun _ ↦ Or.inl rfl) (fun j ht ↦ Or.inr ⟨j, ?_, rfl⟩) t
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact ht
        by_cases hlast : (r (Fin.last n).castSucc).fences.card < (r (Fin.last (n + 1))).fences.card
        · simp only [hlast, ↓reduceIte]
          calc S.card ≤ (insert (Fin.last n) (S'.map Fin.castSuccEmb)).card :=
                Finset.card_le_card hsub
            _ ≤ (S'.map Fin.castSuccEmb).card + 1 := Finset.card_insert_le _ _
            _ = S'.card + 1 := by rw [Finset.card_map]
        · simp only [hlast, ↓reduceIte, Nat.add_zero]
          have hsub' : S ⊆ S'.map Fin.castSuccEmb := by
            intro t ht
            rcases Finset.mem_insert.mp (hsub ht) with rfl | hm'
            · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              exact absurd ht hlast
            · exact hm'
          calc S.card ≤ (S'.map Fin.castSuccEmb).card := Finset.card_le_card hsub'
            _ = S'.card := Finset.card_map _
      have hlast_le := hm (Fin.last n)
      change (r (Fin.last n).castSucc).fences.card ≤ (r (Fin.last (n + 1))).fences.card at hlast_le
      change S.card + (r 0).fences.card ≤ (r (Fin.last (n + 1))).fences.card
      split_ifs at hcard_split with hlt <;> omega
  have hbd := hdiff m run hmono
  have hcard_max : (run (Fin.last m)).fences.card ≤ Fintype.card Loc :=
    Finset.card_le_univ _
  omega

/-- General termination and correctness theorem for `CureSpec` parameterized by a candidate fence
placement set `allowed : Set Loc` (specializes to full `CureSpec` in Theorem 1 and to both
Section 4.2 heuristics: after-branch and before-memory). -/
theorem thm_correctness_restricted {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    [DecidableEq Loc] [Finite Loc]
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {allowed : Set Loc}
    (B₀ : Finset Loc)
    (hProgress : ∀ (B : Finset Loc) (π : List (SpecState Var SortOf Loc)),
      (hex : (specTS P vinst k (B : Set Loc)).IsExecution π) →
      specBad (π.getLast hex.ne_nil) →
      ∃ split i, IsSpeculativeSplitPoint π split ∧ InSpecSuffix i π split ∧ i ∈ allowed)
    (hSpacerTerm : ∀ (B : Finset Loc) (sp : SpacerState (CoreSpecState Var SortOf Loc)),
      SpacerInvariant (coreSpecTS P vinst k (B : Set Loc)) coreSpecBad sp →
      ∃ sp', Relation.ReflTransGen
        (SpacerStep (coreSpecTS P vinst k (B : Set Loc)) coreSpecBad) sp sp' ∧
        (sp'.CanReturnSafe coreSpecBad ∨ sp'.CanReturnCex)) :
    ∃ st_final : CureSpecState Var SortOf Loc,
      Relation.ReflTransGen (CureSpecStep P vinst k allowed)
        (CureSpecState.init P vinst k B₀) st_final ∧
      B₀ ⊆ st_final.fences ∧
      st_final.spacer.CanReturnSafe coreSpecBad ∧
      (specTS P vinst k (st_final.fences : Set Loc)).IsSafeInductiveInvariant specBad
        (fun s ↦ (∀ l, s.fences l = true ↔ l ∈ (st_final.fences : Set Loc)) ∧
          st_final.spacer.inv s.toCore) ∧
      (specTS P vinst k (st_final.fences : Set Loc)).IsSafe specBad := by
  let _ : Fintype Loc := Fintype.ofFinite Loc
  have hliftSteps : ∀ {B : Finset Loc} {lt : Option (List (SpecState Var SortOf Loc))}
      {sp sp' : SpacerState (CoreSpecState Var SortOf Loc)},
      Relation.ReflTransGen (SpacerStep (coreSpecTS P vinst k (B : Set Loc)) coreSpecBad) sp sp' →
      Relation.ReflTransGen (CureSpecStep P vinst k allowed) ⟨B, sp, lt⟩ ⟨B, sp', lt⟩ := by
    intro B lt sp sp' h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (.spacerStep hstep)
  suffices hrec : ∀ (rem : ℕ) (st : CureSpecState Var SortOf Loc),
      CureSpecInvariant P vinst k st →
      Fintype.card Loc - st.fences.card ≤ rem →
      ∃ st_final,
        Relation.ReflTransGen (CureSpecStep P vinst k allowed) st st_final ∧
        st.fences ⊆ st_final.fences ∧
        st_final.spacer.CanReturnSafe coreSpecBad ∧
        (specTS P vinst k (st_final.fences : Set Loc)).IsSafeInductiveInvariant specBad
          (fun s ↦ (∀ l, s.fences l = true ↔ l ∈ (st_final.fences : Set Loc)) ∧
            st_final.spacer.inv s.toCore) ∧
        (specTS P vinst k (st_final.fences : Set Loc)).IsSafe specBad by
    exact hrec (Fintype.card Loc - B₀.card) (CureSpecState.init P vinst k B₀)
      (CureSpecInvariant.init P vinst k B₀) le_rfl
  intro rem
  induction rem with
  | zero =>
    intro st hinv hrem
    obtain ⟨sp', hsteps, hterm⟩ := hSpacerTerm st.fences st.spacer hinv.spacer_inv
    have hrun : Relation.ReflTransGen (CureSpecStep P vinst k allowed) st
        { st with spacer := sp' } := hliftSteps hsteps
    have hinv' := hinv.rtc_step hrun
    rcases hterm with hsafe | hcex
    · obtain ⟨hsi, hs⟩ := hinv'.safe_sound hsafe
      exact ⟨{ st with spacer := sp' }, hrun, Finset.Subset.refl _, hsafe, hsi, hs⟩
    · exfalso
      have hunsafe_spec := coreSpecTS_isUnsafe_iff.mp (hinv'.spacer_inv.cex_sound hcex)
      rcases TransitionSystem.isUnsafe_iff_exists_counterexample.mp hunsafe_spec with ⟨_, hcex'⟩
      rcases TransitionSystem.hasCounterexample_iff.mp hcex' with ⟨π, hex, _, hbad⟩
      obtain ⟨split, i, hsplit, hi, _⟩ := hProgress st.fences π hex hbad
      have hnotmem : i ∉ st.fences := fun h ↦
        (lemma_repair hex hbad hsplit hi).1 (Finset.mem_coe.mpr h)
      have hcard_ins : (insert i st.fences).card = st.fences.card + 1 :=
        Finset.card_insert_of_notMem hnotmem
      have hcard_le : (insert i st.fences).card ≤ Fintype.card Loc :=
        Finset.card_le_univ (insert i st.fences)
      omega
  | succ rem ih =>
    intro st hinv hrem
    obtain ⟨sp', hsteps, hterm⟩ := hSpacerTerm st.fences st.spacer hinv.spacer_inv
    have hrun : Relation.ReflTransGen (CureSpecStep P vinst k allowed) st
        { st with spacer := sp' } := hliftSteps hsteps
    have hinv' := hinv.rtc_step hrun
    rcases hterm with hsafe | hcex
    · obtain ⟨hsi, hs⟩ := hinv'.safe_sound hsafe
      exact ⟨{ st with spacer := sp' }, hrun, Finset.Subset.refl _, hsafe, hsi, hs⟩
    · have hunsafe_spec := coreSpecTS_isUnsafe_iff.mp (hinv'.spacer_inv.cex_sound hcex)
      rcases TransitionSystem.isUnsafe_iff_exists_counterexample.mp hunsafe_spec with ⟨_, hcex'⟩
      rcases TransitionSystem.hasCounterexample_iff.mp hcex' with ⟨π, hex, _, hbad⟩
      obtain ⟨split, i, hsplit, hi, hallow⟩ := hProgress st.fences π hex hbad
      let st_leak : CureSpecState Var SortOf Loc :=
        { fences := st.fences, spacer := sp', leakTrace := some π }
      have hstep_leak : CureSpecStep P vinst k allowed { st with spacer := sp' } st_leak :=
        .specLeak hcex hex hbad
      let st_next : CureSpecState Var SortOf Loc :=
        { fences := insert i st.fences
          spacer := { sp' with queue := ∅, reach := coreSpecInit P }
          leakTrace := none }
      have hstep_fence : CureSpecStep P vinst k allowed st_leak st_next :=
        .addFence rfl hsplit hi hallow
      have hrun2 : Relation.ReflTransGen (CureSpecStep P vinst k allowed) st st_next :=
        (hrun.tail hstep_leak).tail hstep_fence
      have hinv_leak := hinv'.step hstep_leak
      have hinv_next := hinv_leak.step hstep_fence
      have hcard_lt : st.fences.card < (insert i st.fences).card :=
        (cureSpec_addFence_card_lt hinv_leak rfl hsplit hi).2
      have hcard_max : (insert i st.fences).card ≤ Fintype.card Loc := Finset.card_le_univ _
      obtain ⟨st_final, hrun_tail, hsub_tail, hsafe, hsi, hs⟩ :=
        ih st_next hinv_next (by dsimp [st_next]; omega)
      refine ⟨st_final, hrun2.trans hrun_tail, ?_, hsafe, hsi, hs⟩
      exact (Finset.subset_insert i st.fences).trans hsub_tail

/-- **Theorem 1 (`thm:correctness`, `main.tex:981-990`)**: on input `⟨M̂, Bad̂⟩` for a
non-speculatively safe program `P` (assuming Algorithm 1 / SPACER terminates on each intermediate
safety problem, `main.tex:1297`), `CureSpec` terminates and returns a fence set
`ℒ = st_final.fences` and safe inductive invariant `F_∞` witnessing that `⟨M̂_ℒ, Bad̂⟩` is SAFE. -/
theorem thm_correctness {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    [DecidableEq Loc] [Finite Loc]
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ}
    (B₀ : Finset Loc)
    (hsafeM : P.toTransitionSystem.IsSafe Program.bad)
    (hSpacerTerm : ∀ (B : Finset Loc) (sp : SpacerState (CoreSpecState Var SortOf Loc)),
      SpacerInvariant (coreSpecTS P vinst k (B : Set Loc)) coreSpecBad sp →
      ∃ sp', Relation.ReflTransGen
        (SpacerStep (coreSpecTS P vinst k (B : Set Loc)) coreSpecBad) sp sp' ∧
        (sp'.CanReturnSafe coreSpecBad ∨ sp'.CanReturnCex)) :
    ∃ st_final : CureSpecState Var SortOf Loc,
      Relation.ReflTransGen (CureSpecStep P vinst k Set.univ)
        (CureSpecState.init P vinst k B₀) st_final ∧
      B₀ ⊆ st_final.fences ∧
      st_final.spacer.CanReturnSafe coreSpecBad ∧
      (specTS P vinst k (st_final.fences : Set Loc)).IsSafeInductiveInvariant specBad
        (fun s ↦ (∀ l, s.fences l = true ↔ l ∈ (st_final.fences : Set Loc)) ∧
          st_final.spacer.inv s.toCore) ∧
      (specTS P vinst k (st_final.fences : Set Loc)).IsSafe specBad := by
  refine thm_correctness_restricted B₀ ?_ hSpacerTerm
  intro B π hex hbad
  obtain ⟨split, hsplit, _⟩ := exists_unique_speculativeSplitPoint hsafeM hex hbad
  obtain ⟨i, hi⟩ := exists_inSpecSuffix_of_bad hsafeM hex hbad hsplit
  exact ⟨split, i, hsplit, hi, Set.mem_univ i⟩

/-- Corollary combining Theorem 1 (`thm:correctness`) and Lemma 3 (`lemma:soundness`): if `M` is
both SAFE and Constant-Time Secure, then the repaired program returned by `CureSpec` is
Speculative Constant-Time Secure. -/
theorem thm_correctness_security {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}
    {Obs : Type z} [DecidableEq Loc] [Finite Loc]
    {P : Program Var SortOf Loc} {H : Set Var} {tm : ThreatModel Var SortOf Loc Obs}
    {k : WithTop ℕ} (hk : 0 < k) (B₀ : Finset Loc)
    (hsafeM : P.toTransitionSystem.IsSafe Program.bad)
    (hct : P.IsConstantTimeSecure H tm)
    (hSpacerTerm : ∀ (B : Finset Loc) (sp : SpacerState (CoreSpecState Var SortOf Loc)),
      SpacerInvariant (coreSpecTS P tm.vinst k (B : Set Loc)) coreSpecBad sp →
      ∃ sp', Relation.ReflTransGen
        (SpacerStep (coreSpecTS P tm.vinst k (B : Set Loc)) coreSpecBad) sp sp' ∧
        (sp'.CanReturnSafe coreSpecBad ∨ sp'.CanReturnCex)) :
    ∃ st_final : CureSpecState Var SortOf Loc,
      Relation.ReflTransGen (CureSpecStep P tm.vinst k Set.univ)
        (CureSpecState.init P tm.vinst k B₀) st_final ∧
      (specTS P tm.vinst k (st_final.fences : Set Loc)).IsSafe specBad ∧
      IsSpecConstantTimeSecure P H tm k (st_final.fences : Set Loc) := by
  obtain ⟨st_final, hrun, _, _, _, hsafe⟩ := thm_correctness B₀ hsafeM hSpacerTerm
  exact ⟨st_final, hrun, hsafe, lemma_soundness hk hct hsafe⟩

/-!
## Unconditional Semantic Completeness of the SPACER Rule Calculus
-/

/-- On any SAFE transition system `⟨M, bad⟩`, any valid SPACER state reaches
`CanReturnSafe` in 2 SPACER steps (`Push` with `M.Reachable` followed by `MaxIndSubset`). -/
theorem spacer_terminates_on_safe {State : Type u} {M : TransitionSystem State}
    {bad : State → Prop} (hsafe : M.IsSafe bad)
    {sp : SpacerState State} (hinv : SpacerInvariant M bad sp) :
    ∃ sp', Relation.ReflTransGen (SpacerStep M bad) sp sp' ∧
      sp'.CanReturnSafe bad := by
  rcases hinv.tail_stab with ⟨K, hK1, hKeq⟩
  let sp1 : SpacerState State :=
    { sp with
        frames := fun m s ↦ if m ≤ K + 1 then sp.frames m s ∧ M.Reachable s else sp.frames m s }
  have hstep1 : SpacerStep M bad sp sp1 :=
    .push hK1 (ψ := fun _ ↦ True) (fun _ _ ↦ Or.inr trivial)
      (fun s hr ↦ hinv.reach_le_reachable s hr)
      (fun s s' hr _ htr ↦ hr.step htr)
  have hsub : ∀ s, sp1.frames (K + 1) s → sp1.frames K s := by
    intro s hs
    simp only [sp1, le_refl, ↓reduceIte, Nat.le_succ] at hs ⊢
    rw [hKeq (K + 1) (Nat.le_succ K)] at hs
    exact hs
  have hstep2 : SpacerStep M bad sp1
      { sp1 with
          inv := sp1.frames K
          frames := fun m ↦ if K ≤ m then sp1.frames K else sp1.frames m } :=
    .maxIndSubset hsub
  refine ⟨_, (Relation.ReflTransGen.single hstep1).tail hstep2, ?_⟩
  rw [SpacerState.canReturnSafe_iff]
  intro s hs
  simp only [sp1, Nat.le_succ, ↓reduceIte] at hs
  exact TransitionSystem.isSafe_iff_forall_reachable.mp hsafe s hs.2

/-- From the initial SPACER state `SpacerState.init M`, the SPACER rule calculus unconditionally
reaches either `CanReturnSafe` (if `M` is SAFE) or `CanReturnCex` (if `M` is UNSAFE). -/
theorem spacer_terminates_from_init {State : Type u} (M : TransitionSystem State)
    (bad : State → Prop) :
    ∃ sp', Relation.ReflTransGen (SpacerStep M bad) (SpacerState.init M) sp' ∧
      (sp'.CanReturnSafe bad ∨ sp'.CanReturnCex) := by
  classical
  by_cases hsafe : M.IsSafe bad
  · obtain ⟨sp', hrun, hs⟩ := spacer_terminates_on_safe hsafe (SpacerInvariant.init M bad)
    exact ⟨sp', hrun, Or.inl hs⟩
  · have hunsafe : ∃ n, M.HasCounterexample bad n :=
      TransitionSystem.isUnsafe_iff_exists_counterexample.mp
        (TransitionSystem.isUnsafe_iff_not_isSafe.mpr hsafe)
    let n := Nat.find hunsafe
    have hn_cex : M.HasCounterexample bad n := Nat.find_spec hunsafe
    have hn_min : ∀ m < n, ¬ M.HasCounterexample bad m := fun m hm ↦ Nat.find_min hunsafe hm
    have hno_bad_lt : ∀ m < n, ∀ s, M.ReachableIn m s → ¬ bad s := by
      intro m hm s hr hbad
      have hex_le : ∀ {j : ℕ} {x : State}, M.ReachableIn j x →
          ∃ r ≤ j, ∃ (π : List State) (hex : M.IsExecution π),
            π.length = r + 1 ∧ π.getLast hex.ne_nil = x := by
        intro j x hrx
        induction hrx with
        | @init s hi => exact ⟨0, le_rfl, [s], TransitionSystem.isExecution_singleton hi, rfl, rfl⟩
        | mono _ ih =>
          rcases ih with ⟨r, hrle, π, hex, hlen, hlst⟩
          exact ⟨r, by omega, π, hex, hlen, hlst⟩
        | @step j a b _ htr ih =>
          rcases ih with ⟨r, hrle, π, hex, hlen, hlst⟩
          have hpath' := hex.isPath.append (M.isPath_singleton b) (by simpa [hlst] using htr)
          have hne' : π ++ [b] ≠ [] := by simp
          have hex' := TransitionSystem.IsExecution.mk hne'
            (by rw [List.head_append_of_ne_nil hex.ne_nil]; exact hex.head_init) hpath'
          exact ⟨r + 1, by omega, π ++ [b], hex', by simp [hlen], by simp⟩
      obtain ⟨r, hrle, π, hex, hlen, hlst⟩ := hex_le hr
      exact hn_min r (by omega)
        (TransitionSystem.hasCounterexample_iff.mpr ⟨π, hex, hlen, hlst.symm ▸ hbad⟩)
    have hunfold : ∀ l ≤ n, ∃ sp,
        Relation.ReflTransGen (SpacerStep M bad) (SpacerState.init M) sp ∧
        sp.level = l ∧
        sp.reach = M.init ∧
        (∀ s, sp.frames 0 s → M.ReachableIn 0 s) ∧
        (∀ j, j < l → ∀ s, sp.frames j s → M.ReachableIn j s) := by
      intro l
      induction l with
      | zero =>
        intro _
        exact ⟨SpacerState.init M, .refl, SpacerState.level_init M, SpacerState.reach_init M,
          fun s h ↦ .init (by rwa [SpacerState.frames_init_zero] at h), fun _ h ↦ by omega⟩
      | succ l ih =>
        intro hl
        obtain ⟨sp, hrun, hlev, hreach, hf0, htight⟩ := ih (by omega)
        cases l with
        | zero =>
          have hn_pos : 0 < n := by omega
          have hf0_safe : ∀ s, sp.frames sp.level s → ¬ bad s := fun s hs ↦
            hno_bad_lt 0 hn_pos s (hf0 s (hlev ▸ hs))
          exact ⟨{ sp with level := sp.level + 1 }, hrun.tail (.unfold hf0_safe),
            by simp [hlev], hreach, hf0, fun j hj s hs ↦ by
              have hj0 : j = 0 := by omega
              subst hj0; exact hf0 s hs⟩
        | succ l' =>
          let sp1 : SpacerState State :=
            { sp with queue := insert (fun _ ↦ False, sp.level) sp.queue }
          have hstep1 : SpacerStep M bad sp sp1 := .candidate (fun _ h ↦ False.elim h)
          have hq : (fun _ ↦ False, l' + 1) ∈ sp1.queue := by
            simp only [sp1, hlev, Set.mem_insert_iff, true_or]
          let sp2 : SpacerState State :=
            { sp1 with frames := fun k s ↦
                if k ≤ l' + 1 then sp1.frames k s ∧ M.ReachableIn (l' + 1) s else sp1.frames k s }
          have hstep2 : SpacerStep M bad sp1 sp2 :=
            .newLemma (j := l') (by dsimp [sp1]; omega) hq (fun _ _ h ↦ h)
              (fun s hs ↦ by
                have hi : M.init s := hreach ▸ hs
                exact (TransitionSystem.ReachableIn.init hi).le_mono (Nat.zero_le _))
              (fun s s' _ hfl htr ↦ (htight l' (Nat.lt_succ_self l') s hfl).step htr)
          have hsafe_l : ∀ s, sp2.frames sp2.level s → ¬ bad s := by
            intro s hs
            have hlev2 : sp2.level = l' + 1 := hlev
            rw [hlev2] at hs
            simp only [sp2, le_refl, ↓reduceIte] at hs
            exact hno_bad_lt (l' + 1) (by omega) s hs.2
          refine ⟨{ sp2 with level := sp2.level + 1 },
            ((hrun.tail hstep1).tail hstep2).tail (.unfold hsafe_l),
            by dsimp [sp2, sp1]; omega, hreach, ?_, ?_⟩
          · intro s hs
            simp only [sp2, sp1, Nat.zero_le, ↓reduceIte] at hs
            exact hf0 s hs.1
          · intro j hj s hs
            by_cases hlt : j < l' + 1
            · simp only [sp2, sp1, (by omega : j ≤ l' + 1), ↓reduceIte] at hs
              exact htight j hlt s hs.1
            · have heq : j = l' + 1 := by omega
              subst heq
              simp only [sp2, sp1, le_refl, ↓reduceIte] at hs
              exact hs.2
    obtain ⟨sp, hrun, hlev, hreach, _, _⟩ := hunfold n le_rfl
    have hinv_sp := (SpacerInvariant.init M bad).rtc_step hrun
    rcases TransitionSystem.hasCounterexample_iff.mp hn_cex with ⟨π, hex, hlen, hbad⟩
    change π.length = n + 1 at hlen
    have hpath := (TransitionSystem.isPath_iff_index.mp hex.isPath).2
    have hreach_idx : ∀ (t : ℕ) (ht : t < π.length), M.ReachableIn t π[t] := by
      intro t
      induction t with
      | zero =>
        intro ht
        have hi := hex.head_init
        rw [List.head_eq_getElem] at hi
        exact .init hi
      | succ t ih =>
        intro ht
        exact (ih (by omega)).step (hpath t ht)
    have hlast_eq : π[n]'(by omega) = π.getLast hex.ne_nil := by
      rw [List.getLast_eq_getElem]
      congr 1; omega
    let sp_cand : SpacerState State :=
      { sp with queue := insert (fun s ↦ s = π[n]'(by omega), sp.level) sp.queue }
    have hstep_cand : SpacerStep M bad sp sp_cand := by
      refine .candidate (fun s hs ↦ ?_)
      subst hs
      refine ⟨?_, ?_⟩
      · rw [hlev]
        exact hinv_sp.frame_overapprox (hreach_idx n (by omega))
      · rwa [hlast_eq]
    have hwalk : ∀ d ≤ n, ∃ sp_d,
        Relation.ReflTransGen (SpacerStep M bad) sp_cand sp_d ∧
        sp_d.frames = sp.frames ∧
        sp_d.reach = sp.reach ∧
        (fun s ↦ s = π[n - d]'(by omega), n - d) ∈ sp_d.queue := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨sp_cand, .refl, rfl, rfl, ?_⟩
        simp only [sp_cand, Nat.sub_zero, hlev, Set.mem_insert_iff, true_or]
      | succ d ih =>
        intro hd
        obtain ⟨sp_d, hrun_d, hfr_d, hrc_d, hq_d⟩ := ih (by omega)
        have hidx : n - d = (n - (d + 1)) + 1 := by omega
        have hq_d' : (fun s ↦ s = π[(n - (d + 1)) + 1]'(by omega), (n - (d + 1)) + 1) ∈
            sp_d.queue := by
          simpa only [hidx] using hq_d
        let sp_next : SpacerState State :=
          { sp_d with
              queue := insert (fun s ↦ s = π[n - (d + 1)]'(by omega), n - (d + 1)) sp_d.queue }
        have hstep_pred : SpacerStep M bad sp_d sp_next := by
          refine .predecessor hq_d' (m₁ := fun s ↦ s = π[(n - (d + 1)) + 1]'(by omega))
            (fun _ h ↦ h) ⟨π[n - (d + 1)]'(by omega), π[(n - (d + 1)) + 1]'(by omega), rfl, rfl⟩ ?_
          rintro s₀ s₁ rfl rfl
          refine ⟨?_, hpath (n - (d + 1)) (by omega), rfl⟩
          rw [hfr_d]
          exact hinv_sp.frame_overapprox (hreach_idx (n - (d + 1)) (by omega))
        exact ⟨sp_next, hrun_d.tail hstep_pred, hfr_d, hrc_d, Set.mem_insert _ _⟩
    obtain ⟨sp_end, hrun_w, _, hrc_end, hq_end⟩ := hwalk n le_rfl
    refine ⟨sp_end, (hrun.tail hstep_cand).trans hrun_w, Or.inr ?_⟩
    rw [SpacerState.canReturnCex_iff]
    refine ⟨fun s ↦ s = π[0]'(by omega), 0, π[0]'(by omega), ?_, rfl, ?_⟩
    · simpa only [Nat.sub_self] using hq_end
    · rw [hrc_end, hreach]
      have hi := hex.head_init
      rwa [List.head_eq_getElem] at hi

/-!
## Section 4.2: Fence Placement & Activation Heuristics (`sec:extensions`, `main.tex:1026-1053`)
-/

section Heuristics

variable {Var : Type u} {SortOf : Var → Type v} {Loc : Type w}

/-- Option (i) (`main.tex:1036`): the *after-branch* candidate fence set consists of all branch
targets immediately following conditional instructions `c ∈ C`. -/
def afterBranchTargets (P : Program Var SortOf Loc) : Set Loc :=
  { l : Loc | ∃ (c : Loc) (cond : Valuation Var SortOf → Prop)
      (t e : Valuation Var SortOf → Loc),
      P.instr c = .condBranch cond t e ∧ ∃ v, t v = l ∨ e v = l }

/-- **After-branch progress (`main.tex:1036, 1046-1048`)**:
at the speculative split point `split` of any leaking execution `π`, the state `π[split]` is an
after-branch target in `π^{split}`. -/
theorem exists_afterBranch_inSpecSuffix
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc}
    (hk : 0 < k)
    {π : List (SpecState Var SortOf Loc)} (hex : (specTS P vinst k B).IsExecution π)
    (hbad : specBad (π.getLast hex.ne_nil))
    {split : ℕ} (hsplit : IsSpeculativeSplitPoint π split) :
    ∃ i ∈ afterBranchTargets P, InSpecSuffix i π split := by
  rcases isSpeculativeSplitPoint_iff.mp hsplit with ⟨hs_pos, hs_lt, hs0, hs1⟩
  have hstep := (TransitionSystem.isPath_iff_index.mp hex.isPath).2 (split - 1) (by omega)
  have hidx : split - 1 + 1 = split := by omega
  simp only [hidx] at hstep
  have hlast_bot : (π[π.length - 1]'(by omega)).pc = .bot := by
    rw [← List.getLast_eq_getElem hex.ne_nil]
    exact hbad
  rcases hstep with ⟨μ, hμ⟩
  rcases hμ with ⟨hle, _, _⟩ | ⟨_, hbody⟩
  · exfalso
    exact not_lt_of_ge hle (by simpa [hs0] using hk)
  · cases hpc : (π[split - 1]'(by omega)).pc with
    | bot =>
      simp only [hpc] at hbody
      have hsp' : (π[split]'hs_lt).spec = 0 := by rw [hbody.2]; exact hs0
      omega
    | check m =>
      simp only [hpc] at hbody
      rcases hbody with ⟨_, hpos, _, _⟩ | ⟨_, _, heq⟩ | ⟨_, hpos, _, _⟩
      · omega
      · have hsp' : (π[split]'hs_lt).spec = 0 := by rw [heq]; exact hs0
        omega
      · omega
    | inst c =>
      simp only [hpc] at hbody
      rcases hbody with ⟨_, hpos, _, _⟩ | ⟨_, _, hst⟩
      · omega
      · cases hc : P.instr c with
        | condBranch cond t e =>
          rw [specInstStep_condBranch hc] at hst
          have hgoal : ∀ {l : Loc},
              (t (π[split - 1]'(by omega)).vars = l ∨ e (π[split - 1]'(by omega)).vars = l) →
              SpecPC.IsRedirect vinst l (π[split]'hs_lt).pc →
              ∃ i ∈ afterBranchTargets P, InSpecSuffix i π split := by
            intro l hl hred
            have hne_bot : (π[split]'hs_lt).pc ≠ .bot := SpecPC.ne_bot_of_isRedirect hred
            have hlt_succ : split + 1 < π.length := by
              by_contra hge
              have heq : split = π.length - 1 := by omega
              exact hne_bot (by simpa only [heq] using hlast_bot)
            refine ⟨l, ⟨c, cond, t, e, hc, (π[split - 1]'(by omega)).vars, hl⟩,
              inSpecSuffix_iff.mpr ⟨split, hlt_succ, le_rfl, ?_⟩⟩
            rcases hred with ⟨_, hchk⟩ | ⟨_, hinst⟩
            · exact Or.inr hchk
            · exact Or.inl hinst
          rcases hst.2.2 with ⟨hred, _⟩ | ⟨hred, _⟩
          · exact hgoal (Or.inl rfl) hred
          · exact hgoal (Or.inr rfl) hred
        | uncond upd nxt =>
          rw [specInstStep_uncond hc] at hst
          have h := hst.2.2.2
          simp only [hs0, lt_self_iff_false, ↓reduceIte] at h
          omega
        | assume cond nxt =>
          rw [specInstStep_assume hc] at hst
          have h := hst.2.2.1
          simp only [hs0, lt_self_iff_false, ↓reduceIte] at h
          omega
        | assert cond nxt =>
          rw [specInstStep_assert hc] at hst
          have h := hst.2.2.1
          simp only [hs0, lt_self_iff_false, ↓reduceIte] at h
          omega

/-- **Before-memory progress & closest-to-bad activation (`main.tex:1037, 1049-1050`)**:
when `P` contains no original `assert` instructions, the last non-`⊥` step before `⊥` in any
leaking execution `π` is the assertion check `a_i` of a vulnerable instruction `i ∈ vinst`
inside `π^{split}`. -/
theorem exists_beforeMemory_inSpecSuffix
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc}
    (hsafeM : P.toTransitionSystem.IsSafe Program.bad)
    (hnoAssert : ∀ i : Loc, ¬ (P.instr i).isAssert)
    {π : List (SpecState Var SortOf Loc)} (hex : (specTS P vinst k B).IsExecution π)
    (hbad : specBad (π.getLast hex.ne_nil))
    {split : ℕ} (hsplit : IsSpeculativeSplitPoint π split) :
    ∃ i ∈ vinst, InSpecSuffix i π split := by
  have hpath := (TransitionSystem.isPath_iff_index.mp hex.isPath).2
  have hpos_len : 0 < π.length := List.length_pos_iff_ne_nil.mpr hex.ne_nil
  have hlast_bot : (π[π.length - 1]'(by omega)).pc = .bot := by
    rw [← List.getLast_eq_getElem hex.ne_nil]
    exact hbad
  classical
  have hex_bot : ∃ r : ℕ, ∃ hr : r < π.length, π[r].pc = .bot :=
    ⟨π.length - 1, by omega, hlast_bot⟩
  let r := Nat.find hex_bot
  rcases Nat.find_spec hex_bot with ⟨hr_lt, hr_bot⟩
  change r < π.length at hr_lt
  change π[r].pc = .bot at hr_bot
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hsp0 : (π[0]'hpos_len).spec = 0 := (lemma_gspec hsafeM hex hbad).1
    have hreachM := specTS_reachable_toProgramState_of_spec_zero
      (hex.mem_reachable hr_lt) (by simpa only [hr0] using hsp0)
    have hbadM : Program.bad π[r].toProgramState := by
      simp [hr_bot]
    exact (TransitionSystem.isSafe_iff_forall_reachable.mp hsafeM) _ hreachM hbadM
  have hprev_ne_bot : (π[r - 1]'(by omega)).pc ≠ .bot := fun hbot ↦
    Nat.find_min hex_bot (by omega : r - 1 < r) ⟨by omega, hbot⟩
  have hstep := hpath (r - 1) (by omega)
  have hidx : r - 1 + 1 = r := by omega
  simp only [hidx] at hstep
  rcases hstep with ⟨μ, hμ⟩
  rcases hμ with ⟨_, _, heq⟩ | ⟨_, hbody⟩
  · exact absurd (heq.symm ▸ hr_bot) hprev_ne_bot
  · cases hpc : (π[r - 1]'(by omega)).pc with
    | bot => exact absurd hpc hprev_ne_bot
    | inst m =>
      simp only [hpc] at hbody
      rcases hbody with ⟨_, _, _, heq⟩ | ⟨_, _, hst⟩
      · exact absurd (heq.symm ▸ hr_bot) hprev_ne_bot
      · cases hm : P.instr m with
        | condBranch cond t e =>
          rw [specInstStep_condBranch hm] at hst
          rcases hst.2.2 with ⟨hred, _⟩ | ⟨hred, _⟩ <;>
            exact absurd hr_bot (SpecPC.ne_bot_of_isRedirect hred)
        | uncond upd nxt =>
          rw [specInstStep_uncond hm] at hst
          exact absurd hr_bot (SpecPC.ne_bot_of_isRedirect hst.2.2.1)
        | assume cond nxt =>
          rw [specInstStep_assume hm] at hst
          rcases hst.2.2.2 with ⟨_, hred⟩ | ⟨_, hred⟩ <;>
            exact absurd hr_bot (SpecPC.ne_bot_of_isRedirect hred)
        | assert cond nxt =>
          exact absurd (by simp [hm]) (hnoAssert m)
    | check i =>
      simp only [hpc] at hbody
      rcases hbody with ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, hpos_prev, _, _⟩
      · exact absurd (heq.symm ▸ hr_bot) hprev_ne_bot
      · rw [heq] at hr_bot; cases hr_bot
      · have hi_vinst : i ∈ vinst :=
          specTS_mem_vinst_of_check_reachable (hex.mem_reachable (by omega)) hpc
        have hsplit_le : split ≤ r - 1 := by
          by_contra hlt
          have hpre := nonSpecPrefix_spec_zero hex.isPath hsplit (t := r - 1) (by
            simp only [nonSpecPrefix_length]; omega)
          simp only [nonSpecPrefix_getElem] at hpre
          omega
        exact ⟨i, hi_vinst, inSpecSuffix_iff.mpr ⟨r - 1, by omega, hsplit_le, Or.inr hpc⟩⟩

/-- Fencing all after-branch targets makes `M̂` SAFE (`main.tex:1036, 1040`). -/
theorem specTS_safe_of_afterBranch_fenced
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc}
    (hk : 0 < k) (hsafeM : P.toTransitionSystem.IsSafe Program.bad)
    (hB : afterBranchTargets P ⊆ B) :
    (specTS P vinst k B).IsSafe specBad := by
  rw [TransitionSystem.isSafe_iff_no_counterexample]
  intro n hcex
  rcases TransitionSystem.hasCounterexample_iff.mp hcex with ⟨π, hex, _, hbad⟩
  obtain ⟨split, hsplit, _⟩ := exists_unique_speculativeSplitPoint hsafeM hex hbad
  obtain ⟨i, hi_ab, hi_suf⟩ := exists_afterBranch_inSpecSuffix hk hex hbad hsplit
  exact (lemma_repair hex hbad hsplit hi_suf).1 (hB hi_ab)

/-- Fencing all vulnerable memory instructions `VInst` makes `M̂` SAFE when `P` has no original
`assert` instructions (`main.tex:1037, 1040`). -/
theorem specTS_safe_of_beforeMemory_fenced
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ} {B : Set Loc}
    (hsafeM : P.toTransitionSystem.IsSafe Program.bad)
    (hnoAssert : ∀ i : Loc, ¬ (P.instr i).isAssert)
    (hB : vinst ⊆ B) :
    (specTS P vinst k B).IsSafe specBad := by
  rw [TransitionSystem.isSafe_iff_no_counterexample]
  intro n hcex
  rcases TransitionSystem.hasCounterexample_iff.mp hcex with ⟨π, hex, _, hbad⟩
  obtain ⟨split, hsplit, _⟩ := exists_unique_speculativeSplitPoint hsafeM hex hbad
  obtain ⟨i, hi_vm, hi_suf⟩ := exists_beforeMemory_inSpecSuffix hsafeM hnoAssert hex hbad hsplit
  exact (lemma_repair hex hbad hsplit hi_suf).1 (hB hi_vm)

/-- Section 4.2 (`main.tex:1036, 1040`): `CureSpec` restricted to *after-branch* fences
preserves Theorem 1 (`thm:correctness`). -/
theorem thm_correctness_afterBranch [DecidableEq Loc] [Finite Loc]
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ}
    (hk : 0 < k) (B₀ : Finset Loc)
    (hsafeM : P.toTransitionSystem.IsSafe Program.bad)
    (hSpacerTerm : ∀ (B : Finset Loc) (sp : SpacerState (CoreSpecState Var SortOf Loc)),
      SpacerInvariant (coreSpecTS P vinst k (B : Set Loc)) coreSpecBad sp →
      ∃ sp', Relation.ReflTransGen
        (SpacerStep (coreSpecTS P vinst k (B : Set Loc)) coreSpecBad) sp sp' ∧
        (sp'.CanReturnSafe coreSpecBad ∨ sp'.CanReturnCex)) :
    ∃ st_final : CureSpecState Var SortOf Loc,
      Relation.ReflTransGen (CureSpecStep P vinst k (afterBranchTargets P))
        (CureSpecState.init P vinst k B₀) st_final ∧
      B₀ ⊆ st_final.fences ∧
      st_final.spacer.CanReturnSafe coreSpecBad ∧
      (specTS P vinst k (st_final.fences : Set Loc)).IsSafe specBad := by
  obtain ⟨st_final, hrun, hsub, hsafe_ret, _, hsafe⟩ :=
    thm_correctness_restricted (allowed := afterBranchTargets P) B₀ (fun B π hex hbad ↦ by
      obtain ⟨split, hsplit, _⟩ := exists_unique_speculativeSplitPoint hsafeM hex hbad
      obtain ⟨i, hi_ab, hi_suf⟩ := exists_afterBranch_inSpecSuffix hk hex hbad hsplit
      exact ⟨split, i, hsplit, hi_suf, hi_ab⟩) hSpacerTerm
  exact ⟨st_final, hrun, hsub, hsafe_ret, hsafe⟩

/-- Section 4.2 (`main.tex:1037, 1040`): `CureSpec` restricted to *before-memory* fences (`VInst`)
preserves Theorem 1 (`thm:correctness`) when `P` has no original `assert` instructions. -/
theorem thm_correctness_beforeMemory [DecidableEq Loc] [Finite Loc]
    {P : Program Var SortOf Loc} {vinst : Set Loc} {k : WithTop ℕ}
    (B₀ : Finset Loc)
    (hsafeM : P.toTransitionSystem.IsSafe Program.bad)
    (hnoAssert : ∀ i : Loc, ¬ (P.instr i).isAssert)
    (hSpacerTerm : ∀ (B : Finset Loc) (sp : SpacerState (CoreSpecState Var SortOf Loc)),
      SpacerInvariant (coreSpecTS P vinst k (B : Set Loc)) coreSpecBad sp →
      ∃ sp', Relation.ReflTransGen
        (SpacerStep (coreSpecTS P vinst k (B : Set Loc)) coreSpecBad) sp sp' ∧
        (sp'.CanReturnSafe coreSpecBad ∨ sp'.CanReturnCex)) :
    ∃ st_final : CureSpecState Var SortOf Loc,
      Relation.ReflTransGen (CureSpecStep P vinst k vinst)
        (CureSpecState.init P vinst k B₀) st_final ∧
      B₀ ⊆ st_final.fences ∧
      st_final.spacer.CanReturnSafe coreSpecBad ∧
      (specTS P vinst k (st_final.fences : Set Loc)).IsSafe specBad := by
  obtain ⟨st_final, hrun, hsub, hsafe_ret, _, hsafe⟩ :=
    thm_correctness_restricted (allowed := vinst) B₀ (fun B π hex hbad ↦ by
      obtain ⟨split, hsplit, _⟩ := exists_unique_speculativeSplitPoint hsafeM hex hbad
      obtain ⟨i, hi_vm, hi_suf⟩ :=
        exists_beforeMemory_inSpecSuffix hsafeM hnoAssert hex hbad hsplit
      exact ⟨split, i, hsplit, hi_suf, hi_vm⟩) hSpacerTerm
  exact ⟨st_final, hrun, hsub, hsafe_ret, hsafe⟩

end Heuristics

end Papers.arxiv_2305_10092
