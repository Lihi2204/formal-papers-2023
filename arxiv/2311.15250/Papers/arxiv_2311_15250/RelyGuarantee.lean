module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nisansala P. Yatapanage, "Rely/Guarantee,
   Refinement and the ABA Problem: Part 1", arXiv:2311.15250, https://arxiv.org/abs/2311.15250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Nonblocking

/-!
# Rely/Guarantee Specifications, Flagged Guarantees, and Linearizability Bridge

This module formalizes the foundational rely/guarantee framework discussed in Section 1
(`main.tex:1328-1339`), Section 2.2 (`main.tex:1429-1482`), and Section 5 (`main.tex:1735-1739`)
of Nisansala P. Yatapanage, *"Rely/Guarantee, Refinement and the ABA Problem: Part 1"*
(`arXiv:2311.15250`).

## Main definitions

* `Papers.arxiv_2311_15250.RGSpec`: rely/guarantee specification `(pre, rely, guar, post)` over
  a state space `σ`.
* `Papers.arxiv_2311_15250.InterferenceCompatible`: Jones's parallel-composition interference
  compatibility condition (`guar₁ ⊆ rely₂` and `guar₂ ⊆ rely₁`).
* `Papers.arxiv_2311_15250.RGTrace`, `Papers.arxiv_2311_15250.RGTrace.Satisfies`,
  `Papers.arxiv_2311_15250.RGTrace.possibleValues`: interleaved program/environment execution
  traces, rely/guarantee satisfaction, and Jones's possible-values operator (`main.tex:1429`).
* `Papers.arxiv_2311_15250.FlaggedState`, `Papers.arxiv_2311_15250.flaggedGuar`,
  `Papers.arxiv_2311_15250.flaggedRely`: the local-flag guarantee pattern introduced in
  Section 2.2.1 (`main.tex:1452-1480`) to ensure at most one abstract effect per operation.
* `Papers.arxiv_2311_15250.FixedLPState`, `Papers.arxiv_2311_15250.FixedLPStep`,
  `Papers.arxiv_2311_15250.FixedLPReachable`: multi-process execution model for operations with
  a single flagged linearization step refining a sequential machine `step`.

## Main results

* `Papers.arxiv_2311_15250.RGTrace.progOnly_satisfies_guar` and
  `Papers.arxiv_2311_15250.RGTrace.envOnly_satisfies_rely`: transitive rely/guarantee relations
  lift from single steps to contiguous sequences of program or environment steps
  (`main.tex:1329`).
* `Papers.arxiv_2311_15250.flaggedGuar_refl` and `Papers.arxiv_2311_15250.flaggedGuar_trans`:
  the flagged single-effect guarantee is always reflexive and transitive.
* `Papers.arxiv_2311_15250.RGTrace.flagged_atMostOne_change`: under `flaggedGuar effect` and
  local-flag-preserving environment steps, at most one program step changes the shared state,
  flipping `flag` from `false` to `true` and satisfying `effect`.
* `Papers.arxiv_2311_15250.RGTrace.flagged_endToEnd_obstruction`: under unconstrained shared
  environment interference, end-to-end initial/final states need not satisfy `effect` even when
  the linearization step does (`main.tex:1467-1469`).
* `Papers.arxiv_2311_15250.fixedLP_isLinearizable`: every reachable history of a concurrent
  system whose processes satisfy a flagged single-linearization-step guarantee is linearizable
  with respect to `Cslib.Distributed.ConcurrentObjects.SeqSpec.ofMachine`.
-/

public section

namespace Papers.arxiv_2311_15250

open Cslib.Distributed.ConcurrentObjects

universe u v w

/-! ### Rely/Guarantee specifications and trace semantics -/

/-- A VDM-style rely/guarantee specification `(pre, rely, guar, post)` over state space `σ`
(`main.tex:1329`). -/
@[ext]
structure RGSpec (σ : Type u) where
  /-- Precondition required of the initial state. -/
  pre : σ → Prop
  /-- Rely relation describing interference tolerated from the environment. -/
  rely : σ → σ → Prop
  /-- Guarantee relation ensured by the process across its steps. -/
  guar : σ → σ → Prop
  /-- Postcondition relating initial and final states. -/
  post : σ → σ → Prop

/-- Jones's parallel-composition interference compatibility (`main.tex:1329`): the guarantee of each
process satisfies the rely of the other. -/
@[expose]
def InterferenceCompatible {σ : Type u} (S₁ S₂ : RGSpec σ) : Prop :=
  (∀ s s', S₁.guar s s' → S₂.rely s s') ∧ (∀ s s', S₂.guar s s' → S₁.rely s s')

/-- Symmetry of parallel-composition interference compatibility. -/
theorem InterferenceCompatible.symm {σ : Type u} {S₁ S₂ : RGSpec σ}
    (h : InterferenceCompatible S₁ S₂) : InterferenceCompatible S₂ S₁ :=
  ⟨h.2, h.1⟩

/-- Label distinguishing a program step of the operation under consideration from an environment
step performed by concurrent processes. -/
inductive StepKind where
  /-- A step executed by the specified process itself. -/
  | prog
  /-- A step executed by the concurrent environment. -/
  | env
  deriving @[expose] DecidableEq

/-- A finite interleaved execution trace starting at `init` and executing a list of labeled
transitions `(kind, nextState)`. -/
@[ext]
structure RGTrace (σ : Type u) where
  /-- Initial state of the trace. -/
  init : σ
  /-- Sequence of labeled steps `(kind, stateAfterStep)`. -/
  steps : List (StepKind × σ)

namespace RGTrace

variable {σ : Type u}

/-- Empty (zero-step) trace starting at `s`. -/
@[expose]
def single (s : σ) : RGTrace σ := ⟨s, []⟩

/-- Sequence of all states visited by a trace, starting with `init`. -/
@[expose]
def states (tr : RGTrace σ) : List σ :=
  tr.init :: tr.steps.map Prod.snd

/-- Final state of a trace. -/
@[expose]
def final (tr : RGTrace σ) : σ :=
  tr.steps.foldl (fun _ p => p.2) tr.init

/-- State immediately before step `i` (`0 ≤ i ≤ tr.steps.length`). -/
@[expose]
def stateAt (tr : RGTrace σ) (i : ℕ) : σ :=
  (tr.states[i]?).getD tr.final

/-- Append one labeled step `(k, s')` to the end of a trace. -/
@[expose]
def snoc (tr : RGTrace σ) (k : StepKind) (s' : σ) : RGTrace σ :=
  ⟨tr.init, tr.steps ++ [(k, s')]⟩

@[simp]
theorem states_length (tr : RGTrace σ) : tr.states.length = tr.steps.length + 1 := by
  simp only [states, List.length_cons, List.length_map]

@[simp]
theorem final_single (s : σ) : (single s).final = s := rfl

@[simp]
theorem final_snoc (tr : RGTrace σ) (k : StepKind) (s' : σ) :
    (tr.snoc k s').final = s' := by
  simp only [snoc, final, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[simp]
theorem stateAt_zero (tr : RGTrace σ) : tr.stateAt 0 = tr.init := rfl

private theorem stateAt_length_go (s : σ) (steps : List (StepKind × σ)) :
    ((s :: steps.map Prod.snd)[steps.length]?).getD (steps.foldl (fun _ p => p.2) s) =
      steps.foldl (fun _ p => p.2) s := by
  induction steps generalizing s with
  | nil => rfl
  | cons a t ih =>
    simpa only [List.length_cons, List.map_cons, List.getElem?_cons_succ, List.foldl_cons] using
      ih a.2

/-- The last state index `tr.steps.length` agrees with `tr.final`. -/
theorem stateAt_length (tr : RGTrace σ) : tr.stateAt tr.steps.length = tr.final :=
  stateAt_length_go tr.init tr.steps

/-- State immediately after step `i` (`i < tr.steps.length`) equals `(tr.steps[i]).2`. -/
theorem stateAt_succ (tr : RGTrace σ) {i : ℕ} (hi : i < tr.steps.length) :
    tr.stateAt (i + 1) = (tr.steps[i]'hi).2 := by
  simp only [stateAt, states, List.getElem?_cons_succ, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

/-- Auxiliary recursion threading the previous state through `steps`. -/
@[expose]
def transitionsGo (prev : σ) : List (StepKind × σ) → List (σ × StepKind × σ)
  | [] => []
  | (k, s') :: rest => (prev, k, s') :: transitionsGo s' rest

/-- Step-wise transition list `(s_before, kind, s_after)` extracted from a trace. -/
@[expose]
def transitions (tr : RGTrace σ) : List (σ × StepKind × σ) :=
  transitionsGo tr.init tr.steps

private theorem transitionsGo_append (s₀ : σ) (l₁ l₂ : List (StepKind × σ)) :
    transitionsGo s₀ (l₁ ++ l₂) =
      transitionsGo s₀ l₁ ++ transitionsGo (l₁.foldl (fun _ p => p.2) s₀) l₂ := by
  induction l₁ generalizing s₀ with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, transitionsGo, List.foldl_cons, ih]

/-- Appending one step to a trace appends `(tr.final, k, s')` to `tr.transitions`. -/
theorem transitions_snoc (tr : RGTrace σ) (k : StepKind) (s' : σ) :
    (tr.snoc k s').transitions = tr.transitions ++ [(tr.final, k, s')] := by
  simp only [snoc, transitions, final, transitionsGo_append, transitionsGo]

/-- Every step in `tr` satisfies `S.guar` (if `prog`) or `S.rely` (if `env`). -/
@[expose]
def Satisfies (S : RGSpec σ) (tr : RGTrace σ) : Prop :=
  ∀ t ∈ tr.transitions,
    match t.2.1 with
    | .prog => S.guar t.1 t.2.2
    | .env => S.rely t.1 t.2.2

/-- A zero-step trace trivially satisfies every rely/guarantee specification. -/
theorem satisfies_single (S : RGSpec σ) (s : σ) : (single s).Satisfies S := by
  intro t ht
  exact False.elim (List.not_mem_nil ht)

/-- Extending a trace by one valid program step preserves `Satisfies S`. -/
theorem satisfies_snoc_prog {S : RGSpec σ} {tr : RGTrace σ} {s' : σ}
    (htr : tr.Satisfies S) (hstep : S.guar tr.final s') :
    (tr.snoc .prog s').Satisfies S := by
  intro t ht
  rw [transitions_snoc, List.mem_append, List.mem_singleton] at ht
  rcases ht with hm | rfl
  · exact htr t hm
  · exact hstep

/-- Extending a trace by one valid environment step preserves `Satisfies S`. -/
theorem satisfies_snoc_env {S : RGSpec σ} {tr : RGTrace σ} {s' : σ}
    (htr : tr.Satisfies S) (hstep : S.rely tr.final s') :
    (tr.snoc .env s').Satisfies S := by
  intro t ht
  rw [transitions_snoc, List.mem_append, List.mem_singleton] at ht
  rcases ht with hm | rfl
  · exact htr t hm
  · exact hstep

/-- All steps of a trace have kind `k`. -/
@[expose]
def AllKind (k : StepKind) (tr : RGTrace σ) : Prop :=
  ∀ p ∈ tr.steps, p.1 = k

/-- An empty trace vacuously satisfies `AllKind k`. -/
theorem allKind_single (k : StepKind) (s : σ) : (single s).AllKind k := by
  intro _ hp
  exact False.elim (List.not_mem_nil hp)

/-- Appending a step of kind `k` preserves `AllKind k`. -/
theorem allKind_snoc {k : StepKind} {tr : RGTrace σ} (h : tr.AllKind k) (s' : σ) :
    (tr.snoc k s').AllKind k := by
  intro p hp
  rw [snoc, List.mem_append, List.mem_singleton] at hp
  rcases hp with hm | rfl
  · exact h p hm
  · rfl

private theorem progOnly_go {R : σ → σ → Prop} (hrefl : ∀ s, R s s)
    (htrans : ∀ ⦃a b c⦄, R a b → R b c → R a c) (k : StepKind) :
    ∀ (s : σ) (steps : List (StepKind × σ)),
      (∀ p ∈ steps, p.1 = k) →
      (∀ t ∈ transitionsGo s steps, t.2.1 = k → R t.1 t.2.2) →
      R s (steps.foldl (fun _ p => p.2) s)
  | s, [], _, _ => hrefl s
  | s, (k', s') :: rest, hall, hsat => by
    have hk : k' = k := hall (k', s') List.mem_cons_self
    have hfirst : R s s' := hsat (s, k', s') List.mem_cons_self hk
    have hrest : R s' (rest.foldl (fun _ p => p.2) s') :=
      progOnly_go hrefl htrans k s' rest
        (fun p hp => hall p (List.mem_cons_of_mem _ hp))
        (fun t ht htk => hsat t (List.mem_cons_of_mem _ ht) htk)
    exact htrans hfirst hrest

/-- **Transitivity lifting for program-step sequences (`main.tex:1329`)**: if `S.guar` is reflexive
and transitive, any contiguous sequence of program steps satisfies `S.guar` between its initial
and final states. -/
theorem progOnly_satisfies_guar {S : RGSpec σ} (hrefl : ∀ s, S.guar s s)
    (htrans : ∀ ⦃a b c⦄, S.guar a b → S.guar b c → S.guar a c) {tr : RGTrace σ}
    (hkind : tr.AllKind .prog) (hsat : tr.Satisfies S) :
    S.guar tr.init tr.final :=
  progOnly_go hrefl htrans .prog tr.init tr.steps hkind fun t ht htk => by
    have h := hsat t ht
    rw [htk] at h
    exact h

/-- **Transitivity lifting for environment-step sequences (`main.tex:1329`)**: if `S.rely` is
reflexive and transitive, any contiguous sequence of environment steps satisfies `S.rely` between
its initial and final states. -/
theorem envOnly_satisfies_rely {S : RGSpec σ} (hrefl : ∀ s, S.rely s s)
    (htrans : ∀ ⦃a b c⦄, S.rely a b → S.rely b c → S.rely a c) {tr : RGTrace σ}
    (hkind : tr.AllKind .env) (hsat : tr.Satisfies S) :
    S.rely tr.init tr.final :=
  progOnly_go hrefl htrans .env tr.init tr.steps hkind fun t ht htk => by
    have h := hsat t ht
    rw [htk] at h
    exact h

/-- **Jones's possible-values set (`main.tex:1429`)**: the set of all states held during the
execution of trace `tr`. -/
@[expose]
def possibleValues (tr : RGTrace σ) : Set σ :=
  { s | s ∈ tr.states }

/-- The initial state always belongs to `tr.possibleValues`. -/
theorem init_mem_possibleValues (tr : RGTrace σ) : tr.init ∈ tr.possibleValues :=
  List.mem_cons_self

/-- Extending a trace preserves membership in `possibleValues`. -/
theorem mem_possibleValues_snoc {tr : RGTrace σ} {s : σ} (hm : s ∈ tr.possibleValues)
    (k : StepKind) (s' : σ) : s ∈ (tr.snoc k s').possibleValues := by
  simp only [possibleValues, states, snoc, Set.mem_ofPred_eq, List.mem_cons, List.map_append,
    List.mem_append] at hm ⊢
  rcases hm with rfl | hrest
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hrest)

/-- The newly reached state of `tr.snoc k s'` belongs to its `possibleValues`. -/
theorem snoc_mem_possibleValues (tr : RGTrace σ) (k : StepKind) (s' : σ) :
    s' ∈ (tr.snoc k s').possibleValues := by
  simp only [possibleValues, states, snoc, Set.mem_ofPred_eq, List.mem_cons, List.map_append,
    List.map_cons, List.map_nil, List.mem_append, true_or, or_true]

/-- Flipping perspective between two concurrently executing processes (`prog ↔ env`). -/
@[expose]
def flipKind : StepKind → StepKind
  | .prog => .env
  | .env => .prog

/-- View a two-process interleaved trace from the second process's perspective. -/
@[expose]
def dual (tr : RGTrace σ) : RGTrace σ :=
  ⟨tr.init, tr.steps.map fun p => (flipKind p.1, p.2)⟩

private theorem transitions_dual_go (s : σ) (steps : List (StepKind × σ)) :
    transitionsGo s (steps.map fun p => (flipKind p.1, p.2)) =
      (transitionsGo s steps).map fun t => (t.1, flipKind t.2.1, t.2.2) := by
  induction steps generalizing s with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, transitionsGo, ih]

/-- **Parallel composition soundness (`main.tex:1329`)**: if `S₁` and `S₂` are interference-
compatible and every step of process 1 (labeled `prog`) satisfies `S₁.guar` while every step of
process 2 (labeled `env`) satisfies `S₂.guar`, then `tr` satisfies `S₁` and `tr.dual` satisfies
`S₂`. -/
theorem parallel_compose_satisfies {S₁ S₂ : RGSpec σ}
    (hcompat : InterferenceCompatible S₁ S₂) {tr : RGTrace σ}
    (hsteps : ∀ t ∈ tr.transitions,
      match t.2.1 with
      | .prog => S₁.guar t.1 t.2.2
      | .env => S₂.guar t.1 t.2.2) :
    tr.Satisfies S₁ ∧ tr.dual.Satisfies S₂ := by
  constructor
  · intro t ht
    have h := hsteps t ht
    cases hk : t.2.1 with
    | prog => simpa only [hk] using h
    | env =>
      rw [hk] at h
      exact hcompat.2 t.1 t.2.2 h
  · intro t ht
    simp only [dual, transitions, transitions_dual_go, List.mem_map] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := ht
    have h := hsteps t₀ ht₀
    cases hk : t₀.2.1 with
    | prog =>
      rw [hk] at h
      exact hcompat.1 t₀.1 t₀.2.2 h
    | env =>
      simpa only [hk, flipKind] using h

end RGTrace

/-! ### Flagged single-effect rely/guarantee pattern (`main.tex:1452-1480`) -/

/-- State combining a shared component `shared` with a process-local Boolean `flag` recording
whether the operation has already executed its linearization step (`main.tex:1452`). -/
@[ext]
structure FlaggedState (Shared : Type u) where
  /-- Shared data-structure state visible to all concurrent processes. -/
  shared : Shared
  /-- Local Boolean flag: `false` before the linearization step, `true` after. -/
  flag : Bool
  deriving @[expose] DecidableEq

/-- The flagged guarantee relation generalizing `pop₁` (`main.tex:1462-1463`) and `push₁`
(`main.tex:1477-1478`): any change to `shared` must satisfy `effect` and flip `flag` from `false`
to `true`, while any stuttering step on `shared` preserves `flag`. -/
@[expose]
def flaggedGuar {Shared : Type u} (effect : Shared → Shared → Prop)
    (s s' : FlaggedState Shared) : Prop :=
  (s'.shared ≠ s.shared → effect s.shared s'.shared ∧ s'.flag = true ∧ s.flag = false) ∧
    (s'.shared = s.shared → s'.flag = s.flag)

/-- Environment rely relation for a flagged operation with unconstrained shared interference
(`rely true` on shared state while preserving the process's local `flag`, `main.tex:1461`). -/
@[expose]
def flaggedRely {Shared : Type u} (s s' : FlaggedState Shared) : Prop :=
  s'.flag = s.flag

/-- The flagged guarantee relation is always reflexive (`main.tex:1450`). -/
theorem flaggedGuar_refl {Shared : Type u} (effect : Shared → Shared → Prop)
    (s : FlaggedState Shared) : flaggedGuar effect s s :=
  ⟨fun hne => absurd rfl hne, fun _ => rfl⟩

/-- The flagged guarantee relation is always transitive (`main.tex:1329, 1452`). -/
theorem flaggedGuar_trans {Shared : Type u} (effect : Shared → Shared → Prop)
    {s₀ s₁ s₂ : FlaggedState Shared}
    (h₀₁ : flaggedGuar effect s₀ s₁) (h₁₂ : flaggedGuar effect s₁ s₂) :
    flaggedGuar effect s₀ s₂ := by
  obtain ⟨hc₀₁, hs₀₁⟩ := h₀₁
  obtain ⟨hc₁₂, hs₁₂⟩ := h₁₂
  by_cases h01 : s₁.shared = s₀.shared
  · have hf01 : s₁.flag = s₀.flag := hs₀₁ h01
    constructor
    · intro hne
      have hne' : s₂.shared ≠ s₁.shared := by rwa [h01]
      obtain ⟨heff, hf2, hf1⟩ := hc₁₂ hne'
      exact ⟨h01 ▸ heff, hf2, hf01 ▸ hf1⟩
    · intro heq
      have heq' : s₂.shared = s₁.shared := by rwa [h01]
      exact (hs₁₂ heq').trans hf01
  · obtain ⟨heff01, hf1, hf0⟩ := hc₀₁ h01
    by_cases h12 : s₂.shared = s₁.shared
    · have hf2 : s₂.flag = true := (hs₁₂ h12).trans hf1
      constructor
      · intro _
        exact ⟨h12.symm ▸ heff01, hf2, hf0⟩
      · intro h02
        exact absurd (h12.symm.trans h02) h01
    · obtain ⟨_, _, hf1_false⟩ := hc₁₂ h12
      exact absurd (hf1.symm.trans hf1_false) Bool.noConfusion

/-- Any transition satisfying `flaggedGuar effect` makes `flag` monotone (`false ≤ true`). -/
theorem flaggedGuar_flag_mono {Shared : Type u} {effect : Shared → Shared → Prop}
    {s s' : FlaggedState Shared} (hg : flaggedGuar effect s s') (hf : s.flag = true) :
    s'.flag = true ∧ s'.shared = s.shared := by
  by_cases heq : s'.shared = s.shared
  · exact ⟨(hg.2 heq).trans hf, heq⟩
  · exact absurd (hf.symm.trans (hg.1 heq).2.2) Bool.noConfusion

/-- Construct the canonical flagged `RGSpec` for an abstract `effect`. -/
@[expose]
def flaggedSpec {Shared : Type u} (effect : Shared → Shared → Prop) :
    RGSpec (FlaggedState Shared) where
  pre := fun _ => True
  rely := flaggedRely
  guar := flaggedGuar effect
  post := fun _ _ => True

private theorem flagged_no_change_when_true {Shared : Type u} {effect : Shared → Shared → Prop} :
    ∀ (s : FlaggedState Shared) (steps : List (StepKind × FlaggedState Shared)),
      s.flag = true →
      (∀ t ∈ RGTrace.transitionsGo s steps,
        match t.2.1 with
        | .prog => flaggedGuar effect t.1 t.2.2
        | .env => flaggedRely t.1 t.2.2) →
      ∀ t ∈ RGTrace.transitionsGo s steps,
        t.1.flag = true ∧ t.2.2.flag = true ∧ (t.2.1 = .prog → t.2.2.shared = t.1.shared)
  | _, [], _, _, _, ht => False.elim (List.not_mem_nil ht)
  | s, (k, s') :: rest, htrue, hsat, t, ht => by
    have hfirst := hsat (s, k, s') List.mem_cons_self
    have ⟨hf', hsh⟩ : s'.flag = true ∧ (k = .prog → s'.shared = s.shared) := by
      cases k with
      | prog =>
        obtain ⟨hf', hsh⟩ := flaggedGuar_flag_mono hfirst htrue
        exact ⟨hf', fun _ => hsh⟩
      | env =>
        exact ⟨hfirst.trans htrue, fun h => absurd h StepKind.noConfusion⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨htrue, hf', hsh⟩
    · exact flagged_no_change_when_true s' rest hf'
        (fun u hu => hsat u (List.mem_cons_of_mem _ hu)) t ht'

private theorem flagged_count_changes_le_one_go {Shared : Type u}
    {effect : Shared → Shared → Prop} :
    ∀ (s : FlaggedState Shared) (steps : List (StepKind × FlaggedState Shared)),
      (∀ t ∈ RGTrace.transitionsGo s steps,
        match t.2.1 with
        | .prog => flaggedGuar effect t.1 t.2.2
        | .env => flaggedRely t.1 t.2.2) →
      ∀ i j : ℕ, (hi : i < (RGTrace.transitionsGo s steps).length) →
        (hj : j < (RGTrace.transitionsGo s steps).length) →
        let ti := (RGTrace.transitionsGo s steps)[i]'hi
        let tj := (RGTrace.transitionsGo s steps)[j]'hj
        ti.2.1 = .prog → ti.2.2.shared ≠ ti.1.shared →
        tj.2.1 = .prog → tj.2.2.shared ≠ tj.1.shared →
        i = j
  | _, [], _, _, _, hi, _, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | s, (k, s') :: rest, hsat, i, j, hi, hj, hki, hni, hkj, hnj => by
    have hsat_rest : ∀ t ∈ RGTrace.transitionsGo s' rest,
        match t.2.1 with
        | .prog => flaggedGuar effect t.1 t.2.2
        | .env => flaggedRely t.1 t.2.2 :=
      fun t ht => hsat t (List.mem_cons_of_mem _ ht)
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have hfirst := hsat (s, k, s') List.mem_cons_self
        have hk : k = .prog := hki
        subst hk
        have hf' : s'.flag = true := (hfirst.1 hni).2.1
        have hmem : (RGTrace.transitionsGo s' rest)[j']'(Nat.lt_of_succ_lt_succ hj) ∈
            RGTrace.transitionsGo s' rest := List.getElem_mem _
        have hst := (flagged_no_change_when_true s' rest hf' hsat_rest _ hmem).2.2 hkj
        exact absurd hst hnj
    | succ i' =>
      cases j with
      | zero =>
        have hfirst := hsat (s, k, s') List.mem_cons_self
        have hk : k = .prog := hkj
        subst hk
        have hf' : s'.flag = true := (hfirst.1 hnj).2.1
        have hmem : (RGTrace.transitionsGo s' rest)[i']'(Nat.lt_of_succ_lt_succ hi) ∈
            RGTrace.transitionsGo s' rest := List.getElem_mem _
        have hst := (flagged_no_change_when_true s' rest hf' hsat_rest _ hmem).2.2 hki
        exact absurd hst hni
      | succ j' =>
        exact congrArg Nat.succ (flagged_count_changes_le_one_go s' rest hsat_rest i' j'
          (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hki hni hkj hnj)

/-- **At-most-one linearization step theorem (`main.tex:1452-1465`)**: in any interleaved trace
satisfying `flaggedSpec effect`, at most one program step modifies `shared`; at that step, `flag`
flips from `false` to `true` and `effect` holds on the pre- and post-step shared states. -/
theorem RGTrace.flagged_atMostOne_change {Shared : Type u}
    {effect : Shared → Shared → Prop} {tr : RGTrace (FlaggedState Shared)}
    (hsat : tr.Satisfies (flaggedSpec effect)) :
    (∀ i j : ℕ, (hi : i < tr.transitions.length) → (hj : j < tr.transitions.length) →
      (tr.transitions[i]'hi).2.1 = .prog →
      (tr.transitions[i]'hi).2.2.shared ≠ (tr.transitions[i]'hi).1.shared →
      (tr.transitions[j]'hj).2.1 = .prog →
      (tr.transitions[j]'hj).2.2.shared ≠ (tr.transitions[j]'hj).1.shared →
      i = j) ∧
    (∀ t ∈ tr.transitions, t.2.1 = .prog → t.2.2.shared ≠ t.1.shared →
      effect t.1.shared t.2.2.shared ∧ t.1.flag = false ∧ t.2.2.flag = true) := by
  refine ⟨flagged_count_changes_le_one_go tr.init tr.steps hsat, fun t ht hprog hne => ?_⟩
  have h := hsat t ht
  rw [hprog] at h
  obtain ⟨heff, hf', hf⟩ := h.1 hne
  exact ⟨heff, hf, hf'⟩

/-- **End-to-end refinement obstruction (`main.tex:1467-1469`)**: whenever `effect` holds on some
pair `(s₀, s₁)` with `s₁ ≠ s₀` and fails on `(s₀, s₂)`, there exists a trace satisfying
`flaggedSpec effect` that executes its unique linearization step `(s₀ → s₁)` (flipping `flag` from
`false` to `true`) yet ends in state `s₂`, so end-to-end `(init.shared, final.shared)` violates
`effect`. -/
theorem RGTrace.flagged_endToEnd_obstruction {Shared : Type u}
    {effect : Shared → Shared → Prop} {s₀ s₁ s₂ : Shared}
    (hne : s₁ ≠ s₀) (heff : effect s₀ s₁) (hbad : ¬ effect s₀ s₂) :
    ∃ tr : RGTrace (FlaggedState Shared),
      tr.init = ⟨s₀, false⟩ ∧
      tr.final = ⟨s₂, true⟩ ∧
      tr.Satisfies (flaggedSpec effect) ∧
      ¬ effect tr.init.shared tr.final.shared := by
  let tr : RGTrace (FlaggedState Shared) :=
    ((RGTrace.single ⟨s₀, false⟩).snoc .prog ⟨s₁, true⟩).snoc .env ⟨s₂, true⟩
  refine ⟨tr, rfl, rfl, ?_, hbad⟩
  refine RGTrace.satisfies_snoc_env
    (RGTrace.satisfies_snoc_prog (RGTrace.satisfies_single _ _) ?_) rfl
  exact ⟨fun _ => ⟨heff, rfl, rfl⟩, fun heq => absurd heq hne⟩

/-! ### Rely/Guarantee-to-Linearizability bridge for fixed linearization points -/

/-- Local execution phase of a process under a flagged single-linearization-point protocol
(`main.tex:1452-1469`). -/
inductive FixedLPPhase (Op : Type v) (Resp : Type w) where
  /-- Process has no active operation. -/
  | idle
  /-- Process invoked `op` and has not yet executed its linearization step (`flag = false`). -/
  | pending (op : Op)
  /-- Process executed its unique linearization step (`flag = true`) with abstract result `res`,
  and may stutter until emitting its response. -/
  | linearized (op : Op) (res : Resp)
  deriving @[expose] DecidableEq

/-- Local `flag` view of a `FixedLPPhase`: `true` iff the operation has linearized. -/
@[expose]
def FixedLPPhase.flag {Op : Type v} {Resp : Type w} : FixedLPPhase Op Resp → Bool
  | .linearized _ _ => true
  | _ => false

/-- Global configuration of a concurrent system whose processes follow a flagged
single-linearization-point rely/guarantee discipline over shared state `Shared`. -/
@[ext]
structure FixedLPState (P : Type u) (Shared : Type u) (Op : Type v) (Resp : Type w) where
  /-- Shared abstract state. -/
  shared : Shared
  /-- Per-process local phase (encoding `flag` and pending operation/response). -/
  threads : P → FixedLPPhase Op Resp
  /-- External invocation/response history on the single concurrent object (`Obj = Unit`). -/
  history : History P (fun _ : Unit => Op) (fun _ : Unit => Resp)

/-- Initial idle configuration of a fixed-linearization-point rely/guarantee system. -/
@[expose]
def FixedLPState.init (P : Type u) {Shared : Type u} (s₀ : Shared) (Op : Type v) (Resp : Type w) :
    FixedLPState P Shared Op Resp where
  shared := s₀
  threads := fun _ => .idle
  history := []

/-- Single-step relation of a fixed-linearization-point rely/guarantee system refining sequential
state machine `step : Shared → Op → Shared × Resp`:
* `invoke`: an idle process `p` invokes `op` (`flag = false`), leaving `shared` unchanged;
* `stutter`: an active process `p` takes a stuttering step (`shared' = shared`, `flag' = flag`);
* `linearize`: a pending process `p` (`flag = false`) atomically updates `shared` via `step` and
  flips `flag` to `true`, recording the response `res`;
* `respond`: a linearized process `p` (`flag = true`) emits `.resp p () res` and returns to `idle`,
  leaving `shared` unchanged. -/
inductive FixedLPStep {P Shared : Type u} {Op : Type v} {Resp : Type w} [DecidableEq P]
    (step : Shared → Op → Shared × Resp) :
    FixedLPState P Shared Op Resp → FixedLPState P Shared Op Resp → Prop where
  /-- Process `p` invokes `op` from `idle`. -/
  | invoke (s : FixedLPState P Shared Op Resp) (p : P) (op : Op)
      (hidle : s.threads p = .idle) :
      FixedLPStep step s
        { s with
          threads := Function.update s.threads p (.pending op)
          history := s.history ++ [.inv p () op] }
  /-- Process `p` takes an internal stuttering step leaving `shared`, `threads`, and `history`
  unchanged. -/
  | stutter (s : FixedLPState P Shared Op Resp) (p : P) :
      FixedLPStep step s s
  /-- Process `p` executes its unique linearization step, refining `step s.shared op` and flipping
  its local flag from `false` to `true`. -/
  | linearize (s : FixedLPState P Shared Op Resp) (p : P) (op : Op)
      (hpend : s.threads p = .pending op) :
      FixedLPStep step s
        { s with
          shared := (step s.shared op).1
          threads := Function.update s.threads p (.linearized op (step s.shared op).2) }
  /-- Process `p` emits its response after linearizing and returns to `idle`. -/
  | respond (s : FixedLPState P Shared Op Resp) (p : P) (op : Op) (res : Resp)
      (hlin : s.threads p = .linearized op res) :
      FixedLPStep step s
        { s with
          threads := Function.update s.threads p .idle
          history := s.history ++ [.resp p () res] }

/-- Reachable configurations from `FixedLPState.init P s₀ Op Resp`. -/
inductive FixedLPReachable {P Shared : Type u} {Op : Type v} {Resp : Type w} [DecidableEq P]
    (s₀ : Shared) (step : Shared → Op → Shared × Resp) :
    FixedLPState P Shared Op Resp → Prop where
  /-- Initial state is reachable. -/
  | init : FixedLPReachable s₀ step (FixedLPState.init P s₀ Op Resp)
  /-- Closure under `FixedLPStep`. -/
  | step {s s'} : FixedLPReachable s₀ step s → FixedLPStep step s s' → FixedLPReachable s₀ step s'

/-- When a linearization step changes `shared` (`(step s.shared op).1 ≠ s.shared`), it satisfies
`flaggedGuar` for `p`'s operation effect, while any step by another process `q ≠ p` satisfies
`flaggedRely` for `p` (`main.tex:1461-1478`). -/
theorem fixedLPStep_satisfies_flaggedRG {P Shared : Type u} {Op : Type v} {Resp : Type w}
    [DecidableEq P] {step : Shared → Op → Shared × Resp}
    {s : FixedLPState P Shared Op Resp} (p : P) (op : Op)
    (hpend : s.threads p = .pending op) (hchg : (step s.shared op).1 ≠ s.shared) :
    flaggedGuar (fun a b => b = (step a op).1)
      ⟨s.shared, (s.threads p).flag⟩
      ⟨(step s.shared op).1,
        (Function.update s.threads p (.linearized op (step s.shared op).2) p).flag⟩ ∧
    (∀ (q : P), q ≠ p → ∀ (op' : Op),
      flaggedRely ⟨s.shared, (s.threads p).flag⟩
        ⟨(step s.shared op').1,
          (Function.update s.threads q (.linearized op' (step s.shared op').2) p).flag⟩) := by
  constructor
  · simp only [hpend, Function.update_self, FixedLPPhase.flag]
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun heq => absurd heq hchg⟩
  · intro q hq _
    simp only [flaggedRely, Function.update_of_ne (Ne.symm hq)]

private def EvalCalls {P Shared : Type u} {Op : Type v} {Resp : Type w}
    (step : Shared → Op → Shared × Resp) :
    Shared → List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)) → Shared → Prop
  | st, [], st' => st' = st
  | st, c :: cs, st' =>
    (step st c.op).2 = c.res ∧ EvalCalls step (step st c.op).1 cs st'

private theorem evalCalls_snoc {P Shared : Type u} {Op : Type v} {Resp : Type w}
    {step : Shared → Op → Shared × Resp} {s₀ s₁ : Shared}
    {cs : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))}
    {p : P} {op : Op} (heval : EvalCalls step s₀ cs s₁) :
    EvalCalls step s₀ (cs ++ [⟨p, (), op, (step s₁ op).2⟩]) (step s₁ op).1 := by
  induction cs generalizing s₀ with
  | nil =>
    subst heval
    exact ⟨rfl, rfl⟩
  | cons c rest ih =>
    exact ⟨heval.1, ih heval.2⟩

private theorem evalCalls_mem_evalMachine {P Shared : Type u} {Op : Type v} {Resp : Type w}
    {step : Shared → Op → Shared × Resp} {s₀ s₁ : Shared}
    {cs : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))}
    (heval : EvalCalls step s₀ cs s₁) :
    SeqSpec.evalMachine () step s₀ (cs.flatMap OpCall.toEvents) := by
  induction cs generalizing s₀ with
  | nil => trivial
  | cons c rest ih =>
    rcases c with ⟨p, ⟨⟩, op, res⟩
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append]
    exact ⟨rfl, rfl, rfl, heval.1, ih heval.2⟩

private def FixedLPProcMatch {P Shared : Type u} {Op : Type v} {Resp : Type w} [DecidableEq P]
    (s : FixedLPState P Shared Op Resp)
    (R : History P (fun _ : Unit => Op) (fun _ : Unit => Resp)) (q : P) : Prop :=
  match s.threads q with
  | .idle =>
    History.procSubhistory R q = [] ∧
      ∃ cs : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)),
        History.procSubhistory s.history q = cs.flatMap OpCall.toEvents
  | .pending op =>
    History.procSubhistory R q = [] ∧
      ∃ cs : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)),
        History.procSubhistory s.history q = cs.flatMap OpCall.toEvents ++ [.inv q () op]
  | .linearized op res =>
    History.procSubhistory R q = [.resp q () res] ∧
      ∃ cs : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)),
        History.procSubhistory s.history q = cs.flatMap OpCall.toEvents ++ [.inv q () op]

private theorem wellFormed_of_fixedLPProcMatch {P Shared : Type u} {Op : Type v} {Resp : Type w}
    [DecidableEq P] {s : FixedLPState P Shared Op Resp}
    {R : History P (fun _ : Unit => Op) (fun _ : Unit => Resp)}
    (hpm : ∀ q, FixedLPProcMatch s R q) : History.WellFormed (s.history ++ R) := by
  intro q
  rw [History.procSubhistory_append]
  have hq := hpm q
  cases hth : s.threads q with
  | idle =>
    simp only [FixedLPProcMatch, hth] at hq
    obtain ⟨hR, cs, hH⟩ := hq
    rw [hH, hR, List.append_nil]
    exact History.isSequential_flatMap_toEvents cs
  | pending op =>
    simp only [FixedLPProcMatch, hth] at hq
    obtain ⟨hR, cs, hH⟩ := hq
    rw [hH, hR, List.append_nil]
    exact History.isSequential_flatMap_toEvents_append_inv cs q () op
  | linearized op res =>
    simp only [FixedLPProcMatch, hth] at hq
    obtain ⟨hR, cs, hH⟩ := hq
    rw [hH, hR, List.append_assoc]
    have hseq := History.isSequential_flatMap_toEvents (cs ++ [⟨q, (), op, res⟩])
    simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      OpCall.toEvents, List.cons_append, List.nil_append] using hseq

private def FixedLPInv {P Shared : Type u} {Op : Type v} {Resp : Type w} [DecidableEq P]
    (s₀ : Shared) (step : Shared → Op → Shared × Resp)
    (s : FixedLPState P Shared Op Resp) : Prop :=
  ∃ (R : History P (fun _ : Unit => Op) (fun _ : Unit => Resp))
    (calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))),
      EvalCalls step s₀ calls s.shared ∧
      History.IsRespList R ∧
      (∀ q, FixedLPProcMatch s R q) ∧
      History.Equivalent (History.complete (s.history ++ R)) (calls.flatMap OpCall.toEvents) ∧
      (∀ e₀ e₁, History.IsCompletedOp (s.history ++ R) e₀ →
        History.IsCompletedOp (s.history ++ R) e₁ →
        History.prec s.history e₀ e₁ → History.prec (calls.flatMap OpCall.toEvents) e₀ e₁)

private theorem fixedLPInv_init {P Shared : Type u} {Op : Type v} {Resp : Type w} [DecidableEq P]
    (s₀ : Shared) (step : Shared → Op → Shared × Resp) :
    FixedLPInv s₀ step (FixedLPState.init P s₀ Op Resp) :=
  ⟨[], [], rfl, fun _ hm => False.elim (List.not_mem_nil hm), fun _ => ⟨rfl, [], rfl⟩,
    fun _ => rfl, fun _ _ _ _ ⟨_, _, hr, _, _⟩ => by
      simp only [FixedLPState.init, History.respPos, History.nthProcPos, List.nthFilterPos] at hr
      cases hr⟩

private theorem fixedLPInv_step {P Shared : Type u} {Op : Type v} {Resp : Type w} [DecidableEq P]
    {s₀ : Shared} {step : Shared → Op → Shared × Resp} {s s' : FixedLPState P Shared Op Resp}
    (hinv : FixedLPInv s₀ step s) (hstep : FixedLPStep step s s') :
    FixedLPInv s₀ step s' := by
  obtain ⟨R, calls, heval, hR, hpm, heqS, hprecS⟩ := hinv
  have hwf := wellFormed_of_fixedLPProcMatch hpm
  cases hstep with
  | invoke p op hidle =>
    have hp := hpm p
    simp only [FixedLPProcMatch, hidle] at hp
    obtain ⟨hRp, cs, hHp⟩ := hp
    obtain ⟨_, heq', hprec'⟩ :=
      History.append_pending_inv_extension op hwf heqS hprecS hHp hRp
    refine ⟨R, calls, heval, hR, fun q => ?_, heq', hprec'⟩
    by_cases hqp : q = p
    · subst hqp
      simp only [FixedLPProcMatch, Function.update_self, History.procSubhistory_append,
        History.procSubhistory_cons, Event.proc_inv, ↓reduceIte, History.procSubhistory_nil]
      exact ⟨hRp, cs, by rw [hHp]⟩
    · have hq := hpm q
      have hH : History.procSubhistory (s.history ++ [.inv p () op]) q =
          History.procSubhistory s.history q := by
        simp only [History.procSubhistory_append, History.procSubhistory_cons, Event.proc_inv,
          Ne.symm hqp, ↓reduceIte, History.procSubhistory_nil, List.append_nil]
      simpa only [FixedLPProcMatch, Function.update_of_ne hqp, hH] using hq
  | stutter _ =>
    exact ⟨R, calls, heval, hR, hpm, heqS, hprecS⟩
  | linearize p op hpend =>
    have hp := hpm p
    simp only [FixedLPProcMatch, hpend] at hp
    obtain ⟨hRp, cs, hHp⟩ := hp
    have hseqS := History.isSequential_flatMap_toEvents calls
    obtain ⟨hR₁, _, _, heq₁, hprec₁⟩ :=
      History.linearize_pending_in_extension (step s.shared op).2 hR hwf hseqS heqS hprecS hHp hRp
    let newCall : OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp) :=
      ⟨p, (), op, (step s.shared op).2⟩
    have hflat : (calls ++ [newCall]).flatMap OpCall.toEvents =
        calls.flatMap OpCall.toEvents ++ [.inv p () op, .resp p () (step s.shared op).2] := by
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        OpCall.toEvents, newCall]
    refine ⟨R ++ [.resp p () (step s.shared op).2], calls ++ [newCall],
      evalCalls_snoc heval, hR₁, fun q => ?_, hflat ▸ heq₁, fun e₀ e₁ hc₀ hc₁ hp' =>
        hflat ▸ hprec₁ e₀ e₁ hc₀ hc₁ hp'⟩
    by_cases hqp : q = p
    · subst hqp
      simp only [FixedLPProcMatch, Function.update_self, History.procSubhistory_append, hRp,
        List.nil_append, History.procSubhistory_cons, Event.proc_resp, ↓reduceIte,
        History.procSubhistory_nil, true_and]
      exact ⟨cs, hHp⟩
    · have hq := hpm q
      have hRq : History.procSubhistory (R ++ [.resp p () (step s.shared op).2]) q =
          History.procSubhistory R q := by
        simp only [History.procSubhistory_append, History.procSubhistory_cons, Event.proc_resp,
          Ne.symm hqp, ↓reduceIte, History.procSubhistory_nil, List.append_nil]
      simpa only [FixedLPProcMatch, Function.update_of_ne hqp, hRq] using hq
  | respond p op res hlin =>
    have hp := hpm p
    simp only [FixedLPProcMatch, hlin] at hp
    obtain ⟨hRp, cs, hHp⟩ := hp
    obtain ⟨hR', _, _, heq', hprec'⟩ :=
      History.flush_resp_from_extension hR hwf heqS hprecS hRp
    refine ⟨R.filter fun e => decide (e.proc ≠ p), calls, heval, hR', fun q => ?_, heq', hprec'⟩
    by_cases hqp : q = p
    · subst hqp
      simp only [FixedLPProcMatch, Function.update_self]
      refine ⟨by simp +contextual [History.procSubhistory, List.filter_filter],
        cs ++ [⟨q, (), op, res⟩], ?_⟩
      simp only [History.procSubhistory_append, hHp, History.procSubhistory_cons, Event.proc_resp,
        ↓reduceIte, History.procSubhistory_nil, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, OpCall.toEvents, List.append_assoc, List.cons_append,
        List.nil_append]
    · have hq := hpm q
      have hH : History.procSubhistory (s.history ++ [.resp p () res]) q =
          History.procSubhistory s.history q := by
        simp only [History.procSubhistory_append, History.procSubhistory_cons, Event.proc_resp,
          Ne.symm hqp, ↓reduceIte, History.procSubhistory_nil, List.append_nil]
      have hRq : History.procSubhistory (R.filter fun e => decide (e.proc ≠ p)) q =
          History.procSubhistory R q := by
        simp only [History.procSubhistory, List.filter_filter]
        exact List.filter_congr fun e _ => by
          by_cases h : e.proc = q <;> simp [h, hqp]
      simpa only [FixedLPProcMatch, Function.update_of_ne hqp, hH, hRq] using hq

/-- **Rely/Guarantee-to-Linearizability bridge theorem (`main.tex:1335, 1386, 1469, 1737-1739`)**:
every reachable configuration `s` of a fixed-linearization-point concurrent system refining
sequential machine `(s₀, step)` has a linearizable concurrent history with respect to
`Cslib.Distributed.ConcurrentObjects.SeqSpec.ofMachine () s₀ step`. -/
theorem fixedLP_isLinearizable {P Shared : Type u} {Op : Type v} {Resp : Type w} [DecidableEq P]
    {s₀ : Shared} {step : Shared → Op → Shared × Resp} {s : FixedLPState P Shared Op Resp}
    (hreach : FixedLPReachable s₀ step s) :
    IsLinearizable (fun _ : Unit => SeqSpec.ofMachine () s₀ step) s.history := by
  have hinv : FixedLPInv s₀ step s := by
    induction hreach with
    | init => exact fixedLPInv_init s₀ step
    | step _ hstep ih => exact fixedLPInv_step ih hstep
  obtain ⟨R, calls, heval, hR, hpm, heqS, hprecS⟩ := hinv
  refine ⟨s.history ++ R, ⟨R, hR, rfl, wellFormed_of_fixedLPProcMatch hpm⟩,
    calls.flatMap OpCall.toEvents, History.isSequential_flatMap_toEvents calls, ?_, heqS, hprecS⟩
  rintro ⟨⟩
  have hobj : History.objSubhistory (calls.flatMap OpCall.toEvents) () =
      calls.flatMap OpCall.toEvents := by
    rw [History.objSubhistory_eq_self_of_forall_obj]
    intro _ _
    rfl
  rw [hobj, SeqSpec.mem_ofMachine_allowed]
  exact evalCalls_mem_evalMachine heval

/-- Concrete non-degenerate joint non-vacuity witness for `RelyGuarantee`: two concurrent
processes on `List ℕ` execute a `push` and `pop` in `FixedLPReachable`, producing a nontrivial
linearizable history. -/
theorem relyGuarantee_nonvacuity_witness :
    ∃ s : FixedLPState Bool (List ℕ) (Option ℕ) (Option ℕ),
      FixedLPReachable ([] : List ℕ)
        (fun stk op =>
          match op with
          | some v => (v :: stk, none)
          | none => match stk with
            | [] => ([], none)
            | v :: rest => (rest, some v)) s ∧
      s.history = [.inv false () (some 42), .inv true () none,
        .resp false () none, .resp true () (some 42)] := by
  let step : List ℕ → Option ℕ → List ℕ × Option ℕ := fun stk op =>
    match op with
    | some v => (v :: stk, none)
    | none => match stk with
      | [] => ([], none)
      | v :: rest => (rest, some v)
  have h0 : FixedLPReachable ([] : List ℕ) step
      (FixedLPState.init Bool ([] : List ℕ) (Option ℕ) (Option ℕ)) := .init
  have h1 := FixedLPReachable.step h0 (FixedLPStep.invoke _ false (some 42) rfl)
  have h2 := FixedLPReachable.step h1 (FixedLPStep.invoke _ true none rfl)
  have h3 := FixedLPReachable.step h2 (FixedLPStep.linearize _ false (some 42) rfl)
  have h4 := FixedLPReachable.step h3 (FixedLPStep.linearize _ true none rfl)
  have h5 := FixedLPReachable.step h4 (FixedLPStep.respond _ false (some 42) none rfl)
  have h6 := FixedLPReachable.step h5 (FixedLPStep.respond _ true none (some 42) rfl)
  exact ⟨_, h6, rfl⟩

end Papers.arxiv_2311_15250
