module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Kožár, Zbyněk Křivka, Alexander
   Meduna, "Final Sentential Forms", arXiv:2309.08719, https://arxiv.org/abs/2309.08719, DOI:
   https://doi.org/10.4204/EPTCS.388.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08719.Defs

import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card

/-!
# Normal Form for Left-Extended Queue Grammars

This module proves Lemma 2 (`Lemma:2`, `main.tex:330-338`) and the strengthened two-phase
derivation structure (Claim 2, `main.tex:416-451`) of Kožár, Křivka, and Meduna,
*"Final Sentential Forms"* (`arXiv:2309.08719`).

## Main definitions

* `Papers.arxiv_2309_08719.Phase1Rule`, `Phase2Rule`, `StrongQueueGrammar`: a
  two-phase, non-erasing-Phase-1 left-extended queue grammar normal form.
* `Papers.arxiv_2309_08719.StrongQueueGrammar.toLeftExtended`: embedding into
  `LeftExtendedQueueGrammar`.
* `Papers.arxiv_2309_08719.StrongQueueGrammar.ValidRun`: explicit two-phase witness
  matching the rule-sequence characterization of Claim 2.
* `Papers.arxiv_2309_08719.toStrongQueueGrammar`: ghost-symbol transformation converting any
  `LeftExtendedQueueGrammar` into an equivalent `StrongQueueGrammar`.

## Main results

* `Papers.arxiv_2309_08719.language_toStrongQueueGrammar`: $L(Q') = L(H)$ for the ghost-symbol
  normal form.
* `Papers.arxiv_2309_08719.lemma2_leftExtendedQueueGrammar_normalForm`: Lemma 2
  (`main.tex:330-333`).
* `Papers.arxiv_2309_08719.claim2_queue_derivation_form`: exact two-phase derivation
  characterization (`ValidRun`) of $L(Q)$ for any `StrongQueueGrammar` (`main.tex:416-446`).
-/

public section

namespace Papers.arxiv_2309_08719

open Language

/-! ### Strong two-phase normal form for left-extended queue grammars -/

/-- A Phase-1 rule of a `StrongQueueGrammar`: pops a nonterminal in a Phase-1 state, appends a
nonempty word of nonterminals, and enters either a Phase-1 or Phase-2 state. -/
@[ext]
structure Phase1Rule (NT U1 U2 : Type*) where
  /-- Popped nonterminal. -/
  popNT : NT
  /-- Source Phase-1 state. -/
  fromState : U1
  /-- Nonempty pushed nonterminal string. -/
  pushNTs : List NT
  /-- Target state (Phase 1 or Phase 2). -/
  toState : U1 ⊕ U2
deriving DecidableEq

/-- A Phase-2 rule of a `StrongQueueGrammar`: pops a nonterminal in a Phase-2 state, appends a
terminal string, and enters either a Phase-2 state (`some q`) or the unique final state
(`none`). -/
@[ext]
structure Phase2Rule (T NT U2 : Type*) where
  /-- Popped nonterminal. -/
  popNT : NT
  /-- Source Phase-2 state. -/
  fromState : U2
  /-- Pushed terminal string. -/
  pushTerm : List T
  /-- Target Phase-2 state, or `none` for acceptance. -/
  toState : Option U2
deriving DecidableEq

/-- A left-extended queue grammar in strong two-phase normal form: Phase 1 pushes only nonempty
nonterminal words and transitions from `U1` into `U1 ⊕ U2`; Phase 2 pushes only terminal words
and transitions from `U2` into `U2 ∪ {accept}`. -/
structure StrongQueueGrammar (T : Type*) where
  /-- Nonterminal alphabet $V - T$. -/
  NT : Type
  /-- Phase-1 non-final states. -/
  U1 : Type
  /-- Phase-2 non-final states. -/
  U2 : Type
  /-- Initial nonterminal $a_0 \in V - T$. -/
  initSym : NT
  /-- Initial Phase-1 state $q_0 \in U_1$. -/
  initState : U1
  /-- Finite set of Phase-1 rules. -/
  phase1Rules : Finset (Phase1Rule NT U1 U2)
  /-- Every Phase-1 rule pushes a nonempty string of nonterminals (preventing queue underflow). -/
  phase1_nonempty : ∀ r ∈ phase1Rules, r.pushNTs ≠ []
  /-- Finite set of Phase-2 rules. -/
  phase2Rules : Finset (Phase2Rule T NT U2)

namespace StrongQueueGrammar

variable {T : Type*}

/-- Convert a Phase-1 rule into a `QueueRule` over state type `Option (SQ.U1 ⊕ SQ.U2)`. -/
def Phase1Rule.toQueueRule (SQ : StrongQueueGrammar T) (r : Phase1Rule SQ.NT SQ.U1 SQ.U2) :
    QueueRule T SQ.NT (Option (SQ.U1 ⊕ SQ.U2)) where
  popSym := .nonterminal r.popNT
  fromState := some (.inl r.fromState)
  pushWord := r.pushNTs.map Symbol.nonterminal
  toState := some r.toState

@[simp]
theorem Phase1Rule.toQueueRule_popSym (SQ : StrongQueueGrammar T)
    (r : Phase1Rule SQ.NT SQ.U1 SQ.U2) :
    (Phase1Rule.toQueueRule SQ r).popSym = .nonterminal r.popNT := by rfl

@[simp]
theorem Phase1Rule.toQueueRule_fromState (SQ : StrongQueueGrammar T)
    (r : Phase1Rule SQ.NT SQ.U1 SQ.U2) :
    (Phase1Rule.toQueueRule SQ r).fromState = some (.inl r.fromState) := by rfl

@[simp]
theorem Phase1Rule.toQueueRule_pushWord (SQ : StrongQueueGrammar T)
    (r : Phase1Rule SQ.NT SQ.U1 SQ.U2) :
    (Phase1Rule.toQueueRule SQ r).pushWord = r.pushNTs.map Symbol.nonterminal := by rfl

@[simp]
theorem Phase1Rule.toQueueRule_toState (SQ : StrongQueueGrammar T)
    (r : Phase1Rule SQ.NT SQ.U1 SQ.U2) :
    (Phase1Rule.toQueueRule SQ r).toState = some r.toState := by rfl

/-- Convert a Phase-2 rule into a `QueueRule` over state type `Option (SQ.U1 ⊕ SQ.U2)`. -/
def Phase2Rule.toQueueRule (SQ : StrongQueueGrammar T) (r : Phase2Rule T SQ.NT SQ.U2) :
    QueueRule T SQ.NT (Option (SQ.U1 ⊕ SQ.U2)) where
  popSym := .nonterminal r.popNT
  fromState := some (.inr r.fromState)
  pushWord := r.pushTerm.map Symbol.terminal
  toState := r.toState.map Sum.inr

@[simp]
theorem Phase2Rule.toQueueRule_popSym (SQ : StrongQueueGrammar T)
    (r : Phase2Rule T SQ.NT SQ.U2) :
    (Phase2Rule.toQueueRule SQ r).popSym = .nonterminal r.popNT := by rfl

@[simp]
theorem Phase2Rule.toQueueRule_fromState (SQ : StrongQueueGrammar T)
    (r : Phase2Rule T SQ.NT SQ.U2) :
    (Phase2Rule.toQueueRule SQ r).fromState = some (.inr r.fromState) := by rfl

@[simp]
theorem Phase2Rule.toQueueRule_pushWord (SQ : StrongQueueGrammar T)
    (r : Phase2Rule T SQ.NT SQ.U2) :
    (Phase2Rule.toQueueRule SQ r).pushWord = r.pushTerm.map Symbol.terminal := by rfl

@[simp]
theorem Phase2Rule.toQueueRule_toState (SQ : StrongQueueGrammar T)
    (r : Phase2Rule T SQ.NT SQ.U2) :
    (Phase2Rule.toQueueRule SQ r).toState = r.toState.map Sum.inr := by rfl

/-- The combined rule set of `SQ.toLeftExtended`. -/
noncomputable def toLeftExtendedRules (SQ : StrongQueueGrammar T) :
    Finset (QueueRule T SQ.NT (Option (SQ.U1 ⊕ SQ.U2))) := by
  classical
  exact SQ.phase1Rules.image (Phase1Rule.toQueueRule SQ) ∪
        SQ.phase2Rules.image (Phase2Rule.toQueueRule SQ)

/-- Every rule of `SQ.toLeftExtendedRules` originates from a non-final state. -/
theorem toLeftExtendedRules_from_notMem (SQ : StrongQueueGrammar T) :
    ∀ r ∈ SQ.toLeftExtendedRules, r.fromState ∉ ({none} : Set (Option (SQ.U1 ⊕ SQ.U2))) := by
  classical
  intro r hr
  dsimp only [toLeftExtendedRules] at hr
  simp only [Finset.mem_union, Finset.mem_image] at hr
  rcases hr with ⟨r₁, -, rfl⟩ | ⟨r₂, -, rfl⟩ <;> simp

/-- The underlying `LeftExtendedQueueGrammar` of a `StrongQueueGrammar`. -/
noncomputable abbrev toLeftExtended (SQ : StrongQueueGrammar T) :
    LeftExtendedQueueGrammar T :=
  { NT := SQ.NT
    State := Option (SQ.U1 ⊕ SQ.U2)
    finalStates := {none}
    initSym := SQ.initSym
    initState := some (.inl SQ.initState)
    initState_notMem := by simp
    rules := SQ.toLeftExtendedRules
    rules_from_notMem := SQ.toLeftExtendedRules_from_notMem }

private theorem mem_toLeftExtended_rules_iff (SQ : StrongQueueGrammar T)
    (r : QueueRule T SQ.NT (Option (SQ.U1 ⊕ SQ.U2))) :
    r ∈ SQ.toLeftExtended.rules ↔
      (∃ r₁ ∈ SQ.phase1Rules, Phase1Rule.toQueueRule SQ r₁ = r) ∨
      (∃ r₂ ∈ SQ.phase2Rules, Phase2Rule.toQueueRule SQ r₂ = r) := by
  classical
  change r ∈ SQ.phase1Rules.image (Phase1Rule.toQueueRule SQ) ∪
      SQ.phase2Rules.image (Phase2Rule.toQueueRule SQ) ↔ _
  simp only [Finset.mem_union, Finset.mem_image]

/-- Every `StrongQueueGrammar` satisfies the Lemma 2 normal-form condition (`main.tex:332`). -/
theorem isLemma2NormalForm (SQ : StrongQueueGrammar T) :
    SQ.toLeftExtended.IsLemma2NormalForm := by
  rw [LeftExtendedQueueGrammar.isLemma2NormalForm_iff]
  intro r hr
  rcases (mem_toLeftExtended_rules_iff SQ r).mp hr with ⟨r₁, -, rfl⟩ | ⟨r₂, -, rfl⟩
  · exact ⟨⟨r₁.popNT, rfl⟩, by change some (Sum.inl r₁.fromState) ∉ ({none} : Set _); simp,
      Or.inl ⟨r₁.pushNTs, rfl⟩⟩
  · exact ⟨⟨r₂.popNT, rfl⟩, by change some (Sum.inr r₂.fromState) ∉ ({none} : Set _); simp,
      Or.inr ⟨r₂.pushTerm, rfl⟩⟩

/-! ### Exact two-phase rule-sequence characterization (Claim 2) -/

/-- State-chaining predicate for a sequence of Phase-1 rules starting at `q₀` and ending at
`qEnd : U2`. -/
def Phase1Chain (SQ : StrongQueueGrammar T) :
    List (Phase1Rule SQ.NT SQ.U1 SQ.U2) → SQ.U1 → SQ.U2 → Prop
  | [], _, _ => False
  | [r], q₀, qEnd => r ∈ SQ.phase1Rules ∧ r.fromState = q₀ ∧ r.toState = .inr qEnd
  | r :: rs, q₀, qEnd =>
    r ∈ SQ.phase1Rules ∧ r.fromState = q₀ ∧
    ∃ q₁ : SQ.U1, r.toState = .inl q₁ ∧ Phase1Chain SQ rs q₁ qEnd

/-- State-chaining predicate for a sequence of Phase-2 rules starting at `q₀ : U2` and ending in
the final state `none`. -/
def Phase2Chain (SQ : StrongQueueGrammar T) :
    List (Phase2Rule T SQ.NT SQ.U2) → SQ.U2 → Prop
  | [], _ => False
  | [r], q₀ => r ∈ SQ.phase2Rules ∧ r.fromState = q₀ ∧ r.toState = none
  | r :: rs, q₀ =>
    r ∈ SQ.phase2Rules ∧ r.fromState = q₀ ∧
    ∃ q₁ : SQ.U2, r.toState = some q₁ ∧ Phase2Chain SQ rs q₁

@[simp]
theorem phase1Chain_nil (SQ : StrongQueueGrammar T) (q₀ : SQ.U1) (qEnd : SQ.U2) :
    SQ.Phase1Chain [] q₀ qEnd ↔ False := by
  rfl

theorem phase1Chain_singleton (SQ : StrongQueueGrammar T) (r : Phase1Rule SQ.NT SQ.U1 SQ.U2)
    (q₀ : SQ.U1) (qEnd : SQ.U2) :
    SQ.Phase1Chain [r] q₀ qEnd ↔ r ∈ SQ.phase1Rules ∧ r.fromState = q₀ ∧ r.toState = .inr qEnd := by
  rfl

theorem phase1Chain_cons_cons (SQ : StrongQueueGrammar T) (r₁ r₂ : Phase1Rule SQ.NT SQ.U1 SQ.U2)
    (rs : List (Phase1Rule SQ.NT SQ.U1 SQ.U2)) (q₀ : SQ.U1) (qEnd : SQ.U2) :
    SQ.Phase1Chain (r₁ :: r₂ :: rs) q₀ qEnd ↔
      r₁ ∈ SQ.phase1Rules ∧ r₁.fromState = q₀ ∧
      ∃ q₁ : SQ.U1, r₁.toState = .inl q₁ ∧ SQ.Phase1Chain (r₂ :: rs) q₁ qEnd := by
  rfl

@[simp]
theorem phase2Chain_nil (SQ : StrongQueueGrammar T) (q₀ : SQ.U2) :
    SQ.Phase2Chain [] q₀ ↔ False := by
  rfl

theorem phase2Chain_singleton (SQ : StrongQueueGrammar T) (r : Phase2Rule T SQ.NT SQ.U2)
    (q₀ : SQ.U2) :
    SQ.Phase2Chain [r] q₀ ↔ r ∈ SQ.phase2Rules ∧ r.fromState = q₀ ∧ r.toState = none := by
  rfl

theorem phase2Chain_cons_cons (SQ : StrongQueueGrammar T) (r₁ r₂ : Phase2Rule T SQ.NT SQ.U2)
    (rs : List (Phase2Rule T SQ.NT SQ.U2)) (q₀ : SQ.U2) :
    SQ.Phase2Chain (r₁ :: r₂ :: rs) q₀ ↔
      r₁ ∈ SQ.phase2Rules ∧ r₁.fromState = q₀ ∧
      ∃ q₁ : SQ.U2, r₁.toState = some q₁ ∧ SQ.Phase2Chain (r₂ :: rs) q₁ := by
  rfl

/-- A valid two-phase rule sequence for `SQ` producing terminal word `h`: Phase 1 starts with
`r₀` popping `SQ.initSym` from `SQ.initState` and chains through `rs₁` into `qMid : U2`; Phase 2
chains through `rs₂` from `qMid` to `none`; the pushed nonterminals of Phase 1 match the
popped nonterminals of `rs₁.tail ++ rs₂`; and the pushed terminals of Phase 2 concatenate to
`h`. -/
structure ValidRun (SQ : StrongQueueGrammar T) (h : List T) where
  /-- First Phase-1 rule (popping `SQ.initSym` from `SQ.initState`). -/
  firstRule : Phase1Rule SQ.NT SQ.U1 SQ.U2
  /-- Remaining Phase-1 rules. -/
  restPhase1 : List (Phase1Rule SQ.NT SQ.U1 SQ.U2)
  /-- Phase-2 rules (nonempty). -/
  phase2 : List (Phase2Rule T SQ.NT SQ.U2)
  /-- Phase-2 entry state $q_{k+1} \in U_2$. -/
  midState : SQ.U2
  /-- First rule pops the initial symbol `SQ.initSym`. -/
  first_pop : firstRule.popNT = SQ.initSym
  /-- Phase-1 rules form a valid chain from `SQ.initState` to `midState`. -/
  phase1_chain : SQ.Phase1Chain (firstRule :: restPhase1) SQ.initState midState
  /-- Phase-2 rules form a valid chain from `midState` to acceptance. -/
  phase2_chain : SQ.Phase2Chain phase2 midState
  /-- Exact FIFO queue equation: pushed nonterminals equal popped nonterminals after step 0. -/
  queue_eq : ((firstRule :: restPhase1).map (·.pushNTs)).flatten =
    restPhase1.map (·.popNT) ++ phase2.map (·.popNT)
  /-- Terminal output equals `h`. -/
  output_eq : (phase2.map (·.pushTerm)).flatten = h

private theorem phase1_exec_from_chain (SQ : StrongQueueGrammar T)
    (rs : List (Phase1Rule SQ.NT SQ.U1 SQ.U2)) (q₀ : SQ.U1) (qMid : SQ.U2)
    (hchain : SQ.Phase1Chain rs q₀ qMid) :
    ∀ (hist : List (Symbol T SQ.NT)) (pref rem : List SQ.NT),
      pref ++ (rs.map (·.pushNTs)).flatten = rs.map (·.popNT) ++ rem →
      pref ≠ [] →
      ∃ hist', SQ.toLeftExtended.Derives
        ⟨hist, pref.map Symbol.nonterminal, some (.inl q₀)⟩
        ⟨hist', rem.map Symbol.nonterminal, some (.inr qMid)⟩ := by
  induction rs generalizing q₀ with
  | nil => cases hchain
  | cons r rs ih =>
    cases rs with
    | nil =>
      rcases hchain with ⟨hr, hfrom, hto⟩
      intro hist pref rem hEq hne
      cases pref with
      | nil => exact absurd rfl hne
      | cons a pref' =>
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨ha, htail⟩
        subst ha
        have hstep : SQ.toLeftExtended.Step
            ⟨hist, (r.popNT :: pref').map Symbol.nonterminal, some (.inl q₀)⟩
            ⟨hist ++ [.nonterminal r.popNT],
              (pref' ++ r.pushNTs).map Symbol.nonterminal, some (.inr qMid)⟩ := by
          rw [LeftExtendedQueueGrammar.step_iff]
          refine ⟨Phase1Rule.toQueueRule SQ r,
            (mem_toLeftExtended_rules_iff SQ _).mpr (Or.inl ⟨r, hr, rfl⟩),
            pref'.map Symbol.nonterminal, rfl, ?_, ?_⟩
          · rw [Phase1Rule.toQueueRule_fromState, hfrom]
          · rw [Phase1Rule.toQueueRule_popSym, Phase1Rule.toQueueRule_pushWord,
              Phase1Rule.toQueueRule_toState, hto, List.map_append]
        rw [htail] at hstep
        exact ⟨hist ++ [.nonterminal r.popNT], LeftExtendedQueueGrammar.Derives.single hstep⟩
    | cons r' rs' =>
      rcases hchain with ⟨hr, hfrom, q₁, hto, hchain'⟩
      intro hist pref rem hEq hne
      cases pref with
      | nil => exact absurd rfl hne
      | cons a pref' =>
        simp only [List.map_cons, List.flatten_cons, List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨ha, htail⟩
        subst ha
        have hstep : SQ.toLeftExtended.Step
            ⟨hist, (r.popNT :: pref').map Symbol.nonterminal, some (.inl q₀)⟩
            ⟨hist ++ [.nonterminal r.popNT],
              (pref' ++ r.pushNTs).map Symbol.nonterminal, some (.inl q₁)⟩ := by
          rw [LeftExtendedQueueGrammar.step_iff]
          refine ⟨Phase1Rule.toQueueRule SQ r,
            (mem_toLeftExtended_rules_iff SQ _).mpr (Or.inl ⟨r, hr, rfl⟩),
            pref'.map Symbol.nonterminal, rfl, ?_, ?_⟩
          · rw [Phase1Rule.toQueueRule_fromState, hfrom]
          · rw [Phase1Rule.toQueueRule_popSym, Phase1Rule.toQueueRule_pushWord,
              Phase1Rule.toQueueRule_toState, hto, List.map_append]
        have hne' : pref' ++ r.pushNTs ≠ [] := by
          intro hemp
          exact SQ.phase1_nonempty r hr (List.append_eq_nil_iff.mp hemp).2
        have hEq' : (pref' ++ r.pushNTs) ++ ((r' :: rs').map (·.pushNTs)).flatten =
            (r' :: rs').map (·.popNT) ++ rem := by
          simpa [List.append_assoc] using htail
        obtain ⟨hist', hrest⟩ := ih q₁ hchain' (hist ++ [.nonterminal r.popNT]) (pref' ++ r.pushNTs)
          rem hEq' hne'
        exact ⟨hist', (LeftExtendedQueueGrammar.Derives.single hstep).trans hrest⟩

private theorem phase2_exec_from_chain (SQ : StrongQueueGrammar T)
    (rs : List (Phase2Rule T SQ.NT SQ.U2)) (q₀ : SQ.U2) (hchain : SQ.Phase2Chain rs q₀) :
    ∀ (hist : List (Symbol T SQ.NT)) (out : List T),
      ∃ hist', SQ.toLeftExtended.Derives
        ⟨hist, (rs.map (·.popNT)).map Symbol.nonterminal ++ out.map Symbol.terminal,
          some (.inr q₀)⟩
        ⟨hist', (out ++ (rs.map (·.pushTerm)).flatten).map Symbol.terminal, none⟩ := by
  induction rs generalizing q₀ with
  | nil => cases hchain
  | cons r rs ih =>
    cases rs with
    | nil =>
      rcases hchain with ⟨hr, hfrom, hto⟩
      intro hist out
      have hstep : SQ.toLeftExtended.Step
          ⟨hist, ([r.popNT]).map Symbol.nonterminal ++ out.map Symbol.terminal, some (.inr q₀)⟩
          ⟨hist ++ [.nonterminal r.popNT], (out ++ r.pushTerm).map Symbol.terminal, none⟩ := by
        rw [LeftExtendedQueueGrammar.step_iff]
        refine ⟨Phase2Rule.toQueueRule SQ r,
          (mem_toLeftExtended_rules_iff SQ _).mpr (Or.inr ⟨r, hr, rfl⟩),
          out.map Symbol.terminal, rfl, ?_, ?_⟩
        · rw [Phase2Rule.toQueueRule_fromState, hfrom]
        · rw [Phase2Rule.toQueueRule_popSym, Phase2Rule.toQueueRule_pushWord,
            Phase2Rule.toQueueRule_toState, hto, List.map_append]
          rfl
      refine ⟨hist ++ [.nonterminal r.popNT], ?_⟩
      simpa using LeftExtendedQueueGrammar.Derives.single hstep
    | cons r' rs' =>
      rcases hchain with ⟨hr, hfrom, q₁, hto, hchain'⟩
      intro hist out
      have hstep : SQ.toLeftExtended.Step
          ⟨hist, (r.popNT :: (r' :: rs').map (·.popNT)).map Symbol.nonterminal ++
              out.map Symbol.terminal, some (.inr q₀)⟩
          ⟨hist ++ [.nonterminal r.popNT],
            ((r' :: rs').map (·.popNT)).map Symbol.nonterminal ++
              (out ++ r.pushTerm).map Symbol.terminal, some (.inr q₁)⟩ := by
        rw [LeftExtendedQueueGrammar.step_iff]
        refine ⟨Phase2Rule.toQueueRule SQ r,
          (mem_toLeftExtended_rules_iff SQ _).mpr (Or.inr ⟨r, hr, rfl⟩),
          ((r' :: rs').map (·.popNT)).map Symbol.nonterminal ++ out.map Symbol.terminal,
          rfl, ?_, ?_⟩
        · rw [Phase2Rule.toQueueRule_fromState, hfrom]
        · rw [Phase2Rule.toQueueRule_popSym, Phase2Rule.toQueueRule_pushWord,
            Phase2Rule.toQueueRule_toState, hto, List.map_append, List.append_assoc]
          rfl
      obtain ⟨hist', hrest⟩ := ih q₁ hchain' (hist ++ [.nonterminal r.popNT]) (out ++ r.pushTerm)
      refine ⟨hist', (LeftExtendedQueueGrammar.Derives.single hstep).trans ?_⟩
      simpa [List.append_assoc] using hrest

/-- Every `ValidRun` witnesses membership in `SQ.toLeftExtended.language`. -/
theorem mem_language_of_validRun (SQ : StrongQueueGrammar T) {h : List T} (run : SQ.ValidRun h) :
    h ∈ SQ.toLeftExtended.language := by
  have hEq : [SQ.initSym] ++ ((run.firstRule :: run.restPhase1).map (·.pushNTs)).flatten =
      (run.firstRule :: run.restPhase1).map (·.popNT) ++ run.phase2.map (·.popNT) := by
    rw [run.queue_eq]
    simp [run.first_pop]
  obtain ⟨hist₁, hd₁⟩ := SQ.phase1_exec_from_chain
    (run.firstRule :: run.restPhase1) SQ.initState run.midState run.phase1_chain
    [] [SQ.initSym] (run.phase2.map (·.popNT)) hEq (by simp)
  obtain ⟨hist₂, hd₂⟩ := SQ.phase2_exec_from_chain
    run.phase2 run.midState run.phase2_chain hist₁ []
  rw [LeftExtendedQueueGrammar.mem_language_iff]
  refine ⟨hist₂, none, rfl, ?_⟩
  have hinit : SQ.toLeftExtended.initCfg =
      ⟨[], ([SQ.initSym]).map Symbol.nonterminal, some (.inl SQ.initState)⟩ := by
    ext <;> simp [toLeftExtended]
  rw [hinit]
  refine hd₁.trans ?_
  simpa [run.output_eq] using hd₂

private theorem phase2_extract_chain (SQ : StrongQueueGrammar T)
    {c₁ c₂ : LeftExtendedQueueCfg T SQ.NT (Option (SQ.U1 ⊕ SQ.U2))}
    (hd : SQ.toLeftExtended.Derives c₁ c₂) :
    ∀ (q₀ : SQ.U2) (nts : List SQ.NT) (out h : List T),
      c₁.queue = nts.map Symbol.nonterminal ++ out.map Symbol.terminal →
      c₁.state = some (.inr q₀) →
      c₂.queue = h.map Symbol.terminal →
      c₂.state = none →
      ∃ rs : List (Phase2Rule T SQ.NT SQ.U2),
        SQ.Phase2Chain rs q₀ ∧
        nts = rs.map (·.popNT) ∧
        out ++ (rs.map (·.pushTerm)).flatten = h := by
  induction hd using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro q₀ _ _ _ _ hs _ hfin
    rw [hs] at hfin; simp at hfin
  | @head c a hstep hrest ih =>
    intro q₀ nts out h hq hs hq₂ hfin
    rw [LeftExtendedQueueGrammar.step_iff] at hstep
    rcases hstep with ⟨r, hr, rest, hcr, hcs, rfl⟩
    rw [hs] at hcs
    rcases (mem_toLeftExtended_rules_iff SQ r).mp hr with ⟨r₁, -, rfl⟩ | ⟨r₂, hr₂, rfl⟩
    · simp at hcs
    · simp only [Phase2Rule.toQueueRule_fromState, Option.some.injEq, Sum.inr.injEq] at hcs
      subst hcs
      cases nts with
      | nil =>
        simp only [List.map_nil, List.nil_append] at hq
        rw [hq] at hcr
        cases out with
        | nil => cases hcr
        | cons t out' => simp at hcr
      | cons a₀ nts' =>
        simp only [List.map_cons, List.cons_append, Phase2Rule.toQueueRule_popSym] at hq hcr
        rw [hq, List.cons.injEq, Symbol.nonterminal.injEq] at hcr
        rcases hcr with ⟨ha₀, rfl⟩
        subst ha₀
        cases hto : r₂.toState with
        | none =>
          have hno : ∀ c', ¬ SQ.toLeftExtended.Step
              ⟨c.history ++ [.nonterminal r₂.popNT],
                (nts'.map Symbol.nonterminal ++ out.map Symbol.terminal) ++
                  r₂.pushTerm.map Symbol.terminal, none⟩ c' := by
            intro c' hst
            rw [LeftExtendedQueueGrammar.step_iff] at hst
            rcases hst with ⟨r', hr', -, -, hfrom', -⟩
            exact SQ.toLeftExtended.rules_from_notMem r' hr' hfrom'.symm
          have heq : (⟨c.history ++ [.nonterminal r₂.popNT],
              (nts'.map Symbol.nonterminal ++ out.map Symbol.terminal) ++
                r₂.pushTerm.map Symbol.terminal, none⟩ :
              LeftExtendedQueueCfg T SQ.NT (Option (SQ.U1 ⊕ SQ.U2))) = c₂ := by
            rcases Relation.ReflTransGen.cases_head hrest with hEq | ⟨d, hdstep, -⟩
            · simpa [hto] using hEq
            · exfalso
              apply hno d
              simpa [hto] using hdstep
          have hqeq : nts'.map Symbol.nonterminal ++ (out ++ r₂.pushTerm).map Symbol.terminal =
              h.map Symbol.terminal := by
            have := congrArg LeftExtendedQueueCfg.queue heq
            simpa [List.map_append, List.append_assoc, hq₂] using this
          have hnts' : nts' = [] := by
            cases nts' with
            | nil => rfl
            | cons b bs =>
              have hmem : Symbol.nonterminal b ∈ h.map (Symbol.terminal (N := SQ.NT)) := by
                rw [← hqeq]; simp
              simp at hmem
          subst hnts'
          simp only [List.map_nil, List.nil_append] at hqeq
          have hout : out ++ r₂.pushTerm = h :=
            List.map_injective_iff.mpr (fun _ _ e => Symbol.terminal.inj e) hqeq
          exact ⟨[r₂], ⟨hr₂, rfl, hto⟩, rfl, by simpa using hout⟩
        | some q₁ =>
          have hrest' := ih q₁ nts' (out ++ r₂.pushTerm) h
            (by simp [List.map_append, List.append_assoc])
            (by simp [hto]) hq₂ hfin
          rcases hrest' with ⟨rs, hchain, hnts_eq, hout_eq⟩
          cases rs with
          | nil => cases hchain
          | cons r₃ rs₃ =>
            refine ⟨r₂ :: r₃ :: rs₃, ⟨hr₂, rfl, q₁, hto, hchain⟩,
              by simp [hnts_eq], by simpa [List.append_assoc] using hout_eq⟩

private theorem phase1_extract_chain (SQ : StrongQueueGrammar T)
    {c₁ c₂ : LeftExtendedQueueCfg T SQ.NT (Option (SQ.U1 ⊕ SQ.U2))}
    (hd : SQ.toLeftExtended.Derives c₁ c₂) :
    ∀ (q₀ : SQ.U1) (nts : List SQ.NT) (h : List T),
      c₁.queue = nts.map Symbol.nonterminal →
      c₁.state = some (.inl q₀) →
      c₂.queue = h.map Symbol.terminal →
      c₂.state = none →
      ∃ (rs₁ : List (Phase1Rule SQ.NT SQ.U1 SQ.U2))
        (rs₂ : List (Phase2Rule T SQ.NT SQ.U2))
        (qMid : SQ.U2),
        SQ.Phase1Chain rs₁ q₀ qMid ∧
        SQ.Phase2Chain rs₂ qMid ∧
        nts ++ (rs₁.map (·.pushNTs)).flatten = rs₁.map (·.popNT) ++ rs₂.map (·.popNT) ∧
        (rs₂.map (·.pushTerm)).flatten = h := by
  induction hd using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro q₀ _ _ _ hs _ hfin
    rw [hs] at hfin; simp at hfin
  | @head c a hstep hrest ih =>
    intro q₀ nts h hq hs hq₂ hfin
    rw [LeftExtendedQueueGrammar.step_iff] at hstep
    rcases hstep with ⟨r, hr, rest, hcr, hcs, rfl⟩
    rw [hs] at hcs
    rcases (mem_toLeftExtended_rules_iff SQ r).mp hr with ⟨r₁, hr₁, rfl⟩ | ⟨r₂, -, rfl⟩
    · simp only [Phase1Rule.toQueueRule_fromState, Option.some.injEq, Sum.inl.injEq] at hcs
      subst hcs
      cases nts with
      | nil => rw [hq] at hcr; cases hcr
      | cons a₀ nts' =>
        simp only [List.map_cons, Phase1Rule.toQueueRule_popSym] at hq hcr
        rw [hq, List.cons.injEq, Symbol.nonterminal.injEq] at hcr
        rcases hcr with ⟨ha₀, rfl⟩
        subst ha₀
        cases hto : r₁.toState with
        | inl q₁ =>
          obtain ⟨rs₁, rs₂, qMid, hc₁, hc₂, hqeq, hout⟩ :=
            ih q₁ (nts' ++ r₁.pushNTs) h
              (by simp [List.map_append])
              (by simp [hto]) hq₂ hfin
          cases rs₁ with
          | nil => cases hc₁
          | cons r' rs' =>
            refine ⟨r₁ :: r' :: rs', rs₂, qMid, ⟨hr₁, rfl, q₁, hto, hc₁⟩, hc₂, ?_, hout⟩
            simpa [List.append_assoc] using hqeq
        | inr qMid =>
          obtain ⟨rs₂, hc₂, hnts_eq, hout⟩ :=
            SQ.phase2_extract_chain hrest qMid (nts' ++ r₁.pushNTs) [] h
              (by simp [List.map_append])
              (by simp [hto]) hq₂ hfin
          refine ⟨[r₁], rs₂, qMid, ⟨hr₁, rfl, hto⟩, hc₂, ?_, by simpa using hout⟩
          simp [hnts_eq]
    · simp at hcs

/-- Claim 2 (`claim:2`, `main.tex:416-451`) on `StrongQueueGrammar`: a terminal word $h$ belongs
to $L(Q)$ if and only if it is witnessed by a two-phase `ValidRun`. -/
theorem claim2_queue_derivation_form (SQ : StrongQueueGrammar T) {h : List T} :
    h ∈ SQ.toLeftExtended.language ↔ Nonempty (SQ.ValidRun h) := by
  constructor
  · intro hm
    rw [LeftExtendedQueueGrammar.mem_language_iff] at hm
    rcases hm with ⟨w, f, hf, hd⟩
    have hf' : f = none := hf
    subst hf'
    obtain ⟨rs₁, rs₂, qMid, hc₁, hc₂, hqeq, hout⟩ :=
      SQ.phase1_extract_chain hd SQ.initState [SQ.initSym] h
        (by simp [toLeftExtended]) (by simp [toLeftExtended]) rfl rfl
    cases rs₁ with
    | nil => cases hc₁
    | cons r₀ rs₁' =>
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at hqeq
      rcases hqeq with ⟨hpop, htail⟩
      exact ⟨{
        firstRule := r₀
        restPhase1 := rs₁'
        phase2 := rs₂
        midState := qMid
        first_pop := hpop.symm
        phase1_chain := hc₁
        phase2_chain := hc₂
        queue_eq := htail
        output_eq := hout }⟩
  · rintro ⟨run⟩
    exact SQ.mem_language_of_validRun run

end StrongQueueGrammar

/-! ### Converting any left-extended queue grammar into strong normal form (Lemma 2) -/

private noncomputable def activeQueueSyms {T : Type*} (H : LeftExtendedQueueGrammar T) :
    Finset (Symbol T H.NT) := by
  classical
  exact insert (.nonterminal H.initSym)
    (H.rules.image (·.popSym) ∪ H.rules.biUnion (fun r => r.pushWord.toFinset))

private noncomputable def activeQueueStates {T : Type*} (H : LeftExtendedQueueGrammar T) :
    Finset H.State := by
  classical
  exact insert H.initState (H.rules.image (·.fromState) ∪ H.rules.image (·.toState))

private theorem queue_reachable_mem_active {T : Type*} {H : LeftExtendedQueueGrammar T}
    {c : LeftExtendedQueueCfg T H.NT H.State} (hd : H.Derives H.initCfg c) :
    (∀ s ∈ c.queue, s ∈ activeQueueSyms H) ∧ c.state ∈ activeQueueStates H := by
  classical
  induction hd with
  | refl =>
    refine ⟨fun s hs => ?_, by simp [activeQueueStates]⟩
    simp only [LeftExtendedQueueGrammar.initCfg_queue, List.mem_singleton] at hs
    subst hs; simp [activeQueueSyms]
  | tail _ hstep ih =>
    rw [LeftExtendedQueueGrammar.step_iff] at hstep
    rcases hstep with ⟨r, hr, rest, hq, -, rfl⟩
    refine ⟨fun s hs => ?_, ?_⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact ih.1 s (hq ▸ List.mem_cons_of_mem _ hs)
      · simp only [activeQueueSyms, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
          List.mem_toFinset]
        exact Or.inr (Or.inr ⟨r, hr, hs⟩)
    · simp only [activeQueueStates, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr ⟨r, hr, rfl⟩)

/-- Ghost-symbol transformation converting an arbitrary `LeftExtendedQueueGrammar` into an
equivalent `StrongQueueGrammar` (implying Lemma 2, `main.tex:330-333`). -/
noncomputable def toStrongQueueGrammar {T : Type*} (H : LeftExtendedQueueGrammar T) :
    StrongQueueGrammar T := by
  classical
  let S : Finset (Symbol T H.NT) := activeQueueSyms H
  let e : ↥S ≃ Fin S.card := S.equivFin
  let idxOf : ∀ s : Symbol T H.NT, s ∈ S → Fin S.card := fun s hs => e ⟨s, hs⟩
  let symOf : Fin S.card → Symbol T H.NT := fun k => (e.symm k).1
  let enc : ∀ w : List (Symbol T H.NT), (∀ s ∈ w, s ∈ S) → List (Option (Fin S.card)) :=
    fun w hw =>
      if w.isEmpty then [none]
      else w.pmap (fun s hs => some (idxOf s hs)) hw
  let simRules : Finset (Phase1Rule (Option (Fin S.card)) H.State Unit) :=
    H.rules.attach.image fun ⟨r, hr⟩ =>
      let popK : Fin S.card := idxOf r.popSym (by
        simp only [S, activeQueueSyms, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inl ⟨r, hr, rfl⟩))
      let pushW : List (Option (Fin S.card)) := enc r.pushWord (fun s hs => by
        simp only [S, activeQueueSyms, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
          List.mem_toFinset]
        exact Or.inr (Or.inr ⟨r, hr, hs⟩))
      let dst : H.State ⊕ Unit := if r.toState ∈ H.finalStates then .inr () else .inl r.toState
      ⟨some popK, r.fromState, pushW, dst⟩
  let ghostRules : Finset (Phase1Rule (Option (Fin S.card)) H.State Unit) :=
    ((activeQueueStates H).filter (· ∉ H.finalStates)).image fun b =>
      ⟨none, b, [none], .inl b⟩
  let termFlush : Finset (Phase2Rule T (Option (Fin S.card)) Unit) :=
    (Finset.univ : Finset (Fin S.card)).biUnion fun k =>
      match symOf k with
      | .terminal t => {⟨some k, (), [t], some ()⟩, ⟨some k, (), [t], none⟩}
      | .nonterminal _ => ∅
  let ghostFlush : Finset (Phase2Rule T (Option (Fin S.card)) Unit) :=
    {⟨none, (), [], some ()⟩, ⟨none, (), [], none⟩}
  let initK : Fin S.card := idxOf (.nonterminal H.initSym) (by simp [S, activeQueueSyms])
  exact
    { NT := Option (Fin S.card)
      U1 := H.State
      U2 := Unit
      initSym := some initK
      initState := H.initState
      phase1Rules := simRules ∪ ghostRules
      phase1_nonempty := by
        intro r hr
        rcases Finset.mem_union.mp hr with hr | hr
        · simp only [simRules, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists] at hr
          rcases hr with ⟨rH, hrH, rfl⟩
          dsimp only [enc]
          split_ifs with hemp
          · simp
          · intro hnil
            have hlen := congrArg List.length hnil
            simp only [List.length_pmap, List.length_nil, List.length_eq_zero_iff] at hlen
            simp [hlen] at hemp
        · simp only [ghostRules, Finset.mem_image, Finset.mem_filter] at hr
          rcases hr with ⟨b, -, rfl⟩
          simp
      phase2Rules := termFlush ∪ ghostFlush }

/-- Language preservation for `toStrongQueueGrammar`: $L(Q') = L(H)$. -/
theorem language_toStrongQueueGrammar {T : Type*} (H : LeftExtendedQueueGrammar T) :
    (toStrongQueueGrammar H).toLeftExtended.language = H.language := by
  classical
  let S : Finset (Symbol T H.NT) := activeQueueSyms H
  let e : ↥S ≃ Fin S.card := S.equivFin
  let idxOf : ∀ s : Symbol T H.NT, s ∈ S → Fin S.card := fun s hs => e ⟨s, hs⟩
  let symOf : Fin S.card → Symbol T H.NT := fun k => (e.symm k).1
  have hsymOf_idxOf : ∀ (s : Symbol T H.NT) (hs : s ∈ S), symOf (idxOf s hs) = s := by
    intro s hs; simp [symOf, idxOf]
  let enc : ∀ w : List (Symbol T H.NT), (∀ s ∈ w, s ∈ S) → List (Option (Fin S.card)) :=
    fun w hw =>
      if w.isEmpty then [none]
      else w.pmap (fun s hs => some (idxOf s hs)) hw
  let simRules : Finset (Phase1Rule (Option (Fin S.card)) H.State Unit) :=
    H.rules.attach.image fun ⟨r, hr⟩ =>
      let popK : Fin S.card := idxOf r.popSym (by
        simp only [S, activeQueueSyms, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inl ⟨r, hr, rfl⟩))
      let pushW : List (Option (Fin S.card)) := enc r.pushWord (fun s hs => by
        simp only [S, activeQueueSyms, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
          List.mem_toFinset]
        exact Or.inr (Or.inr ⟨r, hr, hs⟩))
      let dst : H.State ⊕ Unit := if r.toState ∈ H.finalStates then .inr () else .inl r.toState
      ⟨some popK, r.fromState, pushW, dst⟩
  let ghostRules : Finset (Phase1Rule (Option (Fin S.card)) H.State Unit) :=
    ((activeQueueStates H).filter (· ∉ H.finalStates)).image fun b =>
      ⟨none, b, [none], .inl b⟩
  let termFlush : Finset (Phase2Rule T (Option (Fin S.card)) Unit) :=
    (Finset.univ : Finset (Fin S.card)).biUnion fun k =>
      match symOf k with
      | .terminal t => {⟨some k, (), [t], some ()⟩, ⟨some k, (), [t], none⟩}
      | .nonterminal _ => ∅
  let ghostFlush : Finset (Phase2Rule T (Option (Fin S.card)) Unit) :=
    {⟨none, (), [], some ()⟩, ⟨none, (), [], none⟩}
  let initK : Fin S.card := idxOf (.nonterminal H.initSym) (by simp [S, activeQueueSyms])
  let SQ : StrongQueueGrammar T :=
    { NT := Option (Fin S.card)
      U1 := H.State
      U2 := Unit
      initSym := some initK
      initState := H.initState
      phase1Rules := simRules ∪ ghostRules
      phase1_nonempty := (toStrongQueueGrammar H).phase1_nonempty
      phase2Rules := termFlush ∪ ghostFlush }
  change SQ.toLeftExtended.language = H.language
  let eraseGhost : List (Option (Fin S.card)) → List (Symbol T H.NT) :=
    List.filterMap fun
      | none => none
      | some k => some (symOf k)
  have herase_append : ∀ xs ys : List (Option (Fin S.card)),
      eraseGhost (xs ++ ys) = eraseGhost xs ++ eraseGhost ys := fun xs ys =>
    List.filterMap_append
  have herase_enc : ∀ (w : List (Symbol T H.NT)) (hw : ∀ s ∈ w, s ∈ S),
      eraseGhost (enc w hw) = w := by
    intro w hw
    dsimp only [enc]
    split_ifs with hemp
    · cases w with
      | nil => rfl
      | cons _ _ => simp at hemp
    · clear hemp
      induction w with
      | nil => rfl
      | cons a ws ih =>
        have h1 : symOf (idxOf a (hw a List.mem_cons_self)) = a := hsymOf_idxOf a _
        simp only [List.pmap, eraseGhost, List.filterMap_cons, h1]
        congr 1
        exact ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
  have hghost_rotate : ∀ (k : ℕ) (b : H.State) (hbA : b ∈ activeQueueStates H)
      (hbF : b ∉ H.finalStates) (hist : List (Symbol T (Option (Fin S.card))))
      (rest : List (Option (Fin S.card))),
      ∃ hist', SQ.toLeftExtended.Derives
        ⟨hist, (List.replicate k none ++ rest).map Symbol.nonterminal, some (.inl b)⟩
        ⟨hist', (rest ++ List.replicate k none).map Symbol.nonterminal, some (.inl b)⟩ := by
    intro k
    induction k with
    | zero =>
      intro b _ _ hist rest
      exact ⟨hist, by simpa using LeftExtendedQueueGrammar.Derives.refl _⟩
    | succ k ih =>
      intro b hbA hbF hist rest
      let rG : Phase1Rule (Option (Fin S.card)) H.State Unit := ⟨none, b, [none], .inl b⟩
      have hrG : rG ∈ SQ.phase1Rules := by
        dsimp only [SQ]
        refine Finset.mem_union_right _ ?_
        simp only [ghostRules, Finset.mem_image, Finset.mem_filter]
        exact ⟨b, ⟨hbA, hbF⟩, rfl⟩
      have hstep : SQ.toLeftExtended.Step
          ⟨hist, (List.replicate (k + 1) none ++ rest).map Symbol.nonterminal, some (.inl b)⟩
          ⟨hist ++ [.nonterminal none],
            ((List.replicate k none ++ rest) ++ [none]).map Symbol.nonterminal,
            some (.inl b)⟩ := by
        rw [LeftExtendedQueueGrammar.step_iff]
        refine ⟨StrongQueueGrammar.Phase1Rule.toQueueRule SQ rG,
          (StrongQueueGrammar.mem_toLeftExtended_rules_iff SQ _).mpr (Or.inl ⟨rG, hrG, rfl⟩),
          (List.replicate k none ++ rest).map Symbol.nonterminal, ?_, rfl, ?_⟩
        · rw [List.replicate_succ]; rfl
        · rw [StrongQueueGrammar.Phase1Rule.toQueueRule_popSym,
            StrongQueueGrammar.Phase1Rule.toQueueRule_pushWord,
            StrongQueueGrammar.Phase1Rule.toQueueRule_toState, List.map_append]
      obtain ⟨hist', htail⟩ := ih b hbA hbF (hist ++ [.nonterminal none]) (rest ++ [none])
      refine ⟨hist', (LeftExtendedQueueGrammar.Derives.single hstep).trans ?_⟩
      rw [List.replicate_succ]
      simpa [List.append_assoc] using htail
  have hflush_all : ∀ (nts : List (Option (Fin S.card))) (v : List T)
      (hist : List (Symbol T (Option (Fin S.card)))) (out : List T),
      nts ≠ [] → eraseGhost nts = v.map Symbol.terminal →
      ∃ hist', SQ.toLeftExtended.Derives
        ⟨hist, nts.map Symbol.nonterminal ++ out.map Symbol.terminal, some (.inr ())⟩
        ⟨hist', (out ++ v).map Symbol.terminal, none⟩ := by
    intro nts
    induction nts with
    | nil => intro _ _ _ hne; exact absurd rfl hne
    | cons x nts ih =>
      intro v hist out _ hev
      cases x with
      | none =>
        have hev' : eraseGhost nts = v.map Symbol.terminal := by simpa [eraseGhost] using hev
        cases nts with
        | nil =>
          have hv : v = [] := by
            cases v with
            | nil => rfl
            | cons _ _ => simp [eraseGhost] at hev'
          subst hv
          let rF : Phase2Rule T (Option (Fin S.card)) Unit := ⟨none, (), [], none⟩
          have hrF : rF ∈ SQ.phase2Rules := by
            dsimp only [SQ]
            refine Finset.mem_union_right _ ?_
            simp [ghostFlush, rF]
          have hstep : SQ.toLeftExtended.Step
              ⟨hist, [none].map Symbol.nonterminal ++ out.map Symbol.terminal, some (.inr ())⟩
              ⟨hist ++ [.nonterminal none], out.map Symbol.terminal, none⟩ := by
            rw [LeftExtendedQueueGrammar.step_iff]
            refine ⟨StrongQueueGrammar.Phase2Rule.toQueueRule SQ rF,
              (StrongQueueGrammar.mem_toLeftExtended_rules_iff SQ _).mpr (Or.inr ⟨rF, hrF, rfl⟩),
              out.map Symbol.terminal, rfl, rfl, ?_⟩
            rw [StrongQueueGrammar.Phase2Rule.toQueueRule_popSym,
              StrongQueueGrammar.Phase2Rule.toQueueRule_pushWord,
              StrongQueueGrammar.Phase2Rule.toQueueRule_toState]
            simp [rF]
          refine ⟨hist ++ [.nonterminal none], ?_⟩
          simpa using LeftExtendedQueueGrammar.Derives.single hstep
        | cons x' nts' =>
          let rF : Phase2Rule T (Option (Fin S.card)) Unit := ⟨none, (), [], some ()⟩
          have hrF : rF ∈ SQ.phase2Rules := by
            dsimp only [SQ]
            refine Finset.mem_union_right _ ?_
            simp [ghostFlush, rF]
          have hstep : SQ.toLeftExtended.Step
              ⟨hist, (none :: x' :: nts').map Symbol.nonterminal ++ out.map Symbol.terminal,
                some (.inr ())⟩
              ⟨hist ++ [.nonterminal none],
                (x' :: nts').map Symbol.nonterminal ++ out.map Symbol.terminal,
                some (.inr ())⟩ := by
            rw [LeftExtendedQueueGrammar.step_iff]
            refine ⟨StrongQueueGrammar.Phase2Rule.toQueueRule SQ rF,
              (StrongQueueGrammar.mem_toLeftExtended_rules_iff SQ _).mpr (Or.inr ⟨rF, hrF, rfl⟩),
              (x' :: nts').map Symbol.nonterminal ++ out.map Symbol.terminal,
              rfl, rfl, ?_⟩
            rw [StrongQueueGrammar.Phase2Rule.toQueueRule_popSym,
              StrongQueueGrammar.Phase2Rule.toQueueRule_pushWord,
              StrongQueueGrammar.Phase2Rule.toQueueRule_toState]
            simp [rF]
          obtain ⟨hist', htail⟩ := ih v (hist ++ [.nonterminal none]) out (by simp) hev'
          exact ⟨hist', (LeftExtendedQueueGrammar.Derives.single hstep).trans htail⟩
      | some k =>
        simp only [eraseGhost, List.filterMap_cons] at hev
        cases v with
        | nil => simp at hev
        | cons t v' =>
          simp only [List.map_cons, List.cons.injEq] at hev
          rcases hev with ⟨hk, hev'⟩
          cases nts with
          | nil =>
            have hv' : v' = [] := by
              cases v' with
              | nil => rfl
              | cons _ _ => simp at hev'
            subst hv'
            let rF : Phase2Rule T (Option (Fin S.card)) Unit := ⟨some k, (), [t], none⟩
            have hrF : rF ∈ SQ.phase2Rules := by
              dsimp only [SQ]
              refine Finset.mem_union_left _ ?_
              simp only [termFlush, Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact ⟨k, by rw [hk]; simp [rF]⟩
            have hstep : SQ.toLeftExtended.Step
                ⟨hist, [some k].map Symbol.nonterminal ++ out.map Symbol.terminal, some (.inr ())⟩
                ⟨hist ++ [.nonterminal (some k)], (out ++ [t]).map Symbol.terminal, none⟩ := by
              rw [LeftExtendedQueueGrammar.step_iff]
              refine ⟨StrongQueueGrammar.Phase2Rule.toQueueRule SQ rF,
                (StrongQueueGrammar.mem_toLeftExtended_rules_iff SQ _).mpr (Or.inr ⟨rF, hrF, rfl⟩),
                out.map Symbol.terminal, rfl, rfl, ?_⟩
              rw [StrongQueueGrammar.Phase2Rule.toQueueRule_popSym,
                StrongQueueGrammar.Phase2Rule.toQueueRule_pushWord,
                StrongQueueGrammar.Phase2Rule.toQueueRule_toState, List.map_append]
              rfl
            refine ⟨hist ++ [.nonterminal (some k)], ?_⟩
            simpa using LeftExtendedQueueGrammar.Derives.single hstep
          | cons x' nts' =>
            let rF : Phase2Rule T (Option (Fin S.card)) Unit := ⟨some k, (), [t], some ()⟩
            have hrF : rF ∈ SQ.phase2Rules := by
              dsimp only [SQ]
              refine Finset.mem_union_left _ ?_
              simp only [termFlush, Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact ⟨k, by rw [hk]; simp [rF]⟩
            have hstep : SQ.toLeftExtended.Step
                ⟨hist, (some k :: x' :: nts').map Symbol.nonterminal ++ out.map Symbol.terminal,
                  some (.inr ())⟩
                ⟨hist ++ [.nonterminal (some k)],
                  (x' :: nts').map Symbol.nonterminal ++ (out ++ [t]).map Symbol.terminal,
                  some (.inr ())⟩ := by
              rw [LeftExtendedQueueGrammar.step_iff]
              refine ⟨StrongQueueGrammar.Phase2Rule.toQueueRule SQ rF,
                (StrongQueueGrammar.mem_toLeftExtended_rules_iff SQ _).mpr (Or.inr ⟨rF, hrF, rfl⟩),
                (x' :: nts').map Symbol.nonterminal ++ out.map Symbol.terminal, rfl, rfl, ?_⟩
              rw [StrongQueueGrammar.Phase2Rule.toQueueRule_popSym,
                StrongQueueGrammar.Phase2Rule.toQueueRule_pushWord,
                StrongQueueGrammar.Phase2Rule.toQueueRule_toState, List.map_append,
                List.append_assoc]
              rfl
            obtain ⟨hist', htail⟩ := ih v' (hist ++ [.nonterminal (some k)]) (out ++ [t])
              (by simp) hev'
            refine ⟨hist', (LeftExtendedQueueGrammar.Derives.single hstep).trans ?_⟩
            simpa [List.append_assoc] using htail
  have hsound : ∀ c : LeftExtendedQueueCfg T (Option (Fin S.card)) (Option (H.State ⊕ Unit)),
      SQ.toLeftExtended.Derives SQ.toLeftExtended.initCfg c →
      match c.state with
      | some (.inl b) =>
        ∃ (nts : List (Option (Fin S.card))) (wH : List (Symbol T H.NT)),
          c.queue = nts.map Symbol.nonterminal ∧
          H.Derives H.initCfg ⟨wH, eraseGhost nts, b⟩
      | some (.inr ()) =>
        ∃ (nts : List (Option (Fin S.card))) (out : List T) (wH : List (Symbol T H.NT))
          (fH : H.State),
          c.queue = nts.map Symbol.nonterminal ++ out.map Symbol.terminal ∧
          fH ∈ H.finalStates ∧
          H.Derives H.initCfg ⟨wH, out.map Symbol.terminal ++ eraseGhost nts, fH⟩
      | none =>
        ∃ (nts : List (Option (Fin S.card))) (out : List T) (wH : List (Symbol T H.NT))
          (fH : H.State),
          c.queue = nts.map Symbol.nonterminal ++ out.map Symbol.terminal ∧
          fH ∈ H.finalStates ∧
          H.Derives H.initCfg ⟨wH, out.map Symbol.terminal ++ eraseGhost nts, fH⟩ := by
    intro c hd
    induction hd with
    | refl =>
      rw [LeftExtendedQueueGrammar.initCfg_state]
      refine ⟨[some initK], [], by simp [SQ], ?_⟩
      have h1 : eraseGhost [some initK] = [.nonterminal H.initSym] := by
        simp only [eraseGhost, List.filterMap_cons, List.filterMap_nil, initK]
        congr 1
        exact hsymOf_idxOf _ _
      have hinitH : (⟨[], [.nonterminal H.initSym], H.initState⟩ :
          LeftExtendedQueueCfg T H.NT H.State) = H.initCfg := by
        ext <;> simp
      rw [h1, hinitH]
    | @tail c₁ c₂ _ hstep ih =>
      rw [LeftExtendedQueueGrammar.step_iff] at hstep
      rcases hstep with ⟨r, hr, rest, hq, hs, rfl⟩
      rcases (StrongQueueGrammar.mem_toLeftExtended_rules_iff SQ r).mp hr with
        ⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩
      · simp only [StrongQueueGrammar.Phase1Rule.toQueueRule_fromState,
          StrongQueueGrammar.Phase1Rule.toQueueRule_popSym,
          StrongQueueGrammar.Phase1Rule.toQueueRule_pushWord,
          StrongQueueGrammar.Phase1Rule.toQueueRule_toState] at hq hs ⊢
        rw [hs] at ih
        rcases ih with ⟨nts, wH, hqnts, hderH⟩
        cases nts with
        | nil => rw [hqnts] at hq; cases hq
        | cons x nts' =>
          rw [hqnts] at hq
          simp only [List.map_cons, List.cons.injEq, Symbol.nonterminal.injEq] at hq
          rcases hq with ⟨hx, rfl⟩
          subst hx
          rcases Finset.mem_union.mp hr₁ with hr₁ | hr₁
          · simp only [simRules, Finset.mem_image, Finset.mem_attach, true_and,
              Subtype.exists] at hr₁
            rcases hr₁ with ⟨rH, hrH, hEq₁⟩
            cases hEq₁
            have hpop_mem : rH.popSym ∈ S := by
              simp only [S, activeQueueSyms, Finset.mem_insert, Finset.mem_union,
                Finset.mem_image]
              exact Or.inr (Or.inl ⟨rH, hrH, rfl⟩)
            have hpush_mem : ∀ s ∈ rH.pushWord, s ∈ S := by
              intro s hs
              simp only [S, activeQueueSyms, Finset.mem_insert, Finset.mem_union,
                Finset.mem_biUnion, List.mem_toFinset]
              exact Or.inr (Or.inr ⟨rH, hrH, hs⟩)
            have hpop : symOf (idxOf rH.popSym hpop_mem) = rH.popSym := hsymOf_idxOf _ _
            have hstepH :
                H.Step ⟨wH, eraseGhost (some (idxOf rH.popSym hpop_mem) :: nts'), rH.fromState⟩
                ⟨wH ++ [rH.popSym], eraseGhost nts' ++ rH.pushWord, rH.toState⟩ := by
              rw [LeftExtendedQueueGrammar.step_iff]
              exact ⟨rH, hrH, eraseGhost nts', by simp [eraseGhost, hpop], rfl, rfl⟩
            have hderH' := hderH.trans (LeftExtendedQueueGrammar.Derives.single hstepH)
            have hpush : eraseGhost (nts' ++ enc rH.pushWord hpush_mem) =
                eraseGhost nts' ++ rH.pushWord := by
              rw [herase_append, herase_enc]
            dsimp only
            split_ifs with hfin
            · refine ⟨nts' ++ enc rH.pushWord hpush_mem, [], wH ++ [rH.popSym], rH.toState,
                by simp [List.map_append], hfin, ?_⟩
              simpa [hpush] using hderH'
            · refine ⟨nts' ++ enc rH.pushWord hpush_mem, wH ++ [rH.popSym],
                by simp [List.map_append], ?_⟩
              simpa [hpush] using hderH'
          · simp only [ghostRules, Finset.mem_image, Finset.mem_filter] at hr₁
            rcases hr₁ with ⟨b, -, hEq₁⟩
            cases hEq₁
            refine ⟨nts' ++ [none], wH, by simp [List.map_append], ?_⟩
            simpa [eraseGhost, herase_append] using hderH
      · simp only [StrongQueueGrammar.Phase2Rule.toQueueRule_fromState,
          StrongQueueGrammar.Phase2Rule.toQueueRule_popSym,
          StrongQueueGrammar.Phase2Rule.toQueueRule_pushWord,
          StrongQueueGrammar.Phase2Rule.toQueueRule_toState] at hq hs ⊢
        rw [hs] at ih
        rcases ih with ⟨nts, out, wH, fH, hqnts, hfH, hderH⟩
        cases nts with
        | nil =>
          rw [hqnts] at hq
          cases out with
          | nil => cases hq
          | cons t out' => simp at hq
        | cons x nts' =>
          rw [hqnts] at hq
          simp only [List.map_cons, List.cons_append, List.cons.injEq, Symbol.nonterminal.injEq]
            at hq
          rcases hq with ⟨hx, rfl⟩
          subst hx
          rcases Finset.mem_union.mp hr₂ with hr₂ | hr₂
          · simp only [termFlush, Finset.mem_biUnion, Finset.mem_univ, true_and] at hr₂
            rcases hr₂ with ⟨k, hr₂k⟩
            cases hsk : symOf k with
            | nonterminal _ => rw [hsk] at hr₂k; simp at hr₂k
            | terminal t =>
              rw [hsk] at hr₂k
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr₂k
              rcases hr₂k with rfl | rfl
              · refine ⟨nts', out ++ [t], wH, fH,
                  by simp [List.map_append, List.append_assoc], hfH, ?_⟩
                simpa [eraseGhost, hsk, List.map_append, List.append_assoc] using hderH
              · refine ⟨nts', out ++ [t], wH, fH,
                  by simp [List.map_append, List.append_assoc], hfH, ?_⟩
                simpa [eraseGhost, hsk, List.map_append, List.append_assoc] using hderH
          · simp only [ghostFlush, Finset.mem_insert, Finset.mem_singleton] at hr₂
            rcases hr₂ with rfl | rfl
            · refine ⟨nts', out, wH, fH, by simp, hfH, ?_⟩
              simpa [eraseGhost] using hderH
            · refine ⟨nts', out, wH, fH, by simp, hfH, ?_⟩
              simpa [eraseGhost] using hderH
  have hcomp : ∀ c : LeftExtendedQueueCfg T H.NT H.State,
      H.Derives H.initCfg c →
      ∃ (nts : List (Option (Fin S.card))) (hist : List (Symbol T (Option (Fin S.card)))),
        nts ≠ [] ∧ eraseGhost nts = c.queue ∧
        SQ.toLeftExtended.Derives SQ.toLeftExtended.initCfg
          ⟨hist, nts.map Symbol.nonterminal,
            if c.state ∈ H.finalStates then some (.inr ()) else some (.inl c.state)⟩ := by
    intro c hd
    induction hd with
    | refl =>
      refine ⟨[some initK], [], by simp, ?_, ?_⟩
      · simp only [eraseGhost, List.filterMap_cons, List.filterMap_nil, initK,
          LeftExtendedQueueGrammar.initCfg_queue]
        congr 1
        exact hsymOf_idxOf _ _
      · simp only [LeftExtendedQueueGrammar.initCfg_state, H.initState_notMem, ↓reduceIte]
        have hinit : (⟨[], ([some initK]).map Symbol.nonterminal, some (.inl H.initState)⟩ :
            LeftExtendedQueueCfg T (Option (Fin S.card)) (Option (H.State ⊕ Unit))) =
            SQ.toLeftExtended.initCfg := by
          ext <;> simp [SQ]
        rw [hinit]
    | @tail c₁ c₂ hd₁ hstep ih =>
      rcases ih with ⟨nts, hist, hne, herase, hderSQ⟩
      rw [LeftExtendedQueueGrammar.step_iff] at hstep
      rcases hstep with ⟨r, hr, rest, hq, hs, rfl⟩
      have hc₁_notFin : c₁.state ∉ H.finalStates := hs ▸ H.rules_from_notMem r hr
      simp only [hc₁_notFin, ↓reduceIte] at hderSQ
      have hact := queue_reachable_mem_active hd₁
      have hsplit : ∃ (g : ℕ) (k : Fin S.card) (nts' : List (Option (Fin S.card))),
          nts = List.replicate g none ++ (some k :: nts') ∧ symOf k = r.popSym ∧
          eraseGhost nts' = rest := by
        clear hderSQ hne hact
        induction nts with
        | nil => rw [hq] at herase; simp [eraseGhost] at herase
        | cons x xs ihx =>
          cases x with
          | none =>
            obtain ⟨g, k, nts', hxs, hk, hrest⟩ := ihx (by simpa [eraseGhost] using herase)
            exact ⟨g + 1, k, nts', by simp [hxs, List.replicate_succ], hk, hrest⟩
          | some k =>
            simp only [eraseGhost, List.filterMap_cons, hq, List.cons.injEq] at herase
            exact ⟨0, k, xs, rfl, herase.1, herase.2⟩
      obtain ⟨g, k, nts', rfl, hk, hrest_eq⟩ := hsplit
      obtain ⟨hist₁, hrot⟩ := hghost_rotate g c₁.state hact.2 hc₁_notFin hist (some k :: nts')
      have hk_eq : k = idxOf r.popSym (by
          simp only [S, activeQueueSyms, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
          exact Or.inr (Or.inl ⟨r, hr, rfl⟩)) := by
        apply e.symm.injective
        apply Subtype.ext
        exact hk.trans (hsymOf_idxOf _ _).symm
      let pushW : List (Option (Fin S.card)) := enc r.pushWord (fun s hs => by
        simp only [S, activeQueueSyms, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
          List.mem_toFinset]
        exact Or.inr (Or.inr ⟨r, hr, hs⟩))
      let dst : H.State ⊕ Unit := if r.toState ∈ H.finalStates then .inr () else .inl r.toState
      let rS : Phase1Rule (Option (Fin S.card)) H.State Unit := ⟨some k, r.fromState, pushW, dst⟩
      have hrS : rS ∈ SQ.phase1Rules := by
        dsimp only [SQ]
        refine Finset.mem_union_left _ ?_
        simp only [simRules, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨r, hr, by simp [rS, hk_eq, pushW, dst]⟩
      have hpush_ne : pushW ≠ [] := by
        dsimp only [pushW, enc]
        split_ifs with hemp
        · simp
        · intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_pmap, List.length_nil, List.length_eq_zero_iff] at hlen
          simp [hlen] at hemp
      have hstepSQ : SQ.toLeftExtended.Step
          ⟨hist₁, ((some k :: nts') ++ List.replicate g none).map Symbol.nonterminal,
            some (.inl c₁.state)⟩
          ⟨hist₁ ++ [.nonterminal (some k)],
            ((nts' ++ List.replicate g none) ++ pushW).map Symbol.nonterminal, some dst⟩ := by
        rw [LeftExtendedQueueGrammar.step_iff]
        refine ⟨StrongQueueGrammar.Phase1Rule.toQueueRule SQ rS,
          (StrongQueueGrammar.mem_toLeftExtended_rules_iff SQ _).mpr (Or.inl ⟨rS, hrS, rfl⟩),
          (nts' ++ List.replicate g none).map Symbol.nonterminal,
          by simp [List.map_append]; rfl, ?_, ?_⟩
        · rw [StrongQueueGrammar.Phase1Rule.toQueueRule_fromState, hs]
        · rw [StrongQueueGrammar.Phase1Rule.toQueueRule_popSym,
            StrongQueueGrammar.Phase1Rule.toQueueRule_pushWord,
            StrongQueueGrammar.Phase1Rule.toQueueRule_toState, List.map_append]
      refine ⟨(nts' ++ List.replicate g none) ++ pushW, hist₁ ++ [.nonterminal (some k)],
        fun hemp => hpush_ne (List.append_eq_nil_iff.mp hemp).2, ?_, ?_⟩
      · rw [herase_append, herase_append, hrest_eq, herase_enc]
        have hrep : eraseGhost (List.replicate g none) = [] := by
          induction g with
          | zero => rfl
          | succ g _ => simp [List.replicate_succ, eraseGhost]
        simp [hrep]
      · have hdst : some dst =
            if r.toState ∈ H.finalStates then some (.inr ()) else some (.inl r.toState) := by
          dsimp only [dst]; split_ifs <;> rfl
        rw [← hdst]
        exact (hderSQ.trans hrot).trans (LeftExtendedQueueGrammar.Derives.single hstepSQ)
  ext v
  rw [LeftExtendedQueueGrammar.mem_language_iff, LeftExtendedQueueGrammar.mem_language_iff]
  constructor
  · rintro ⟨w, f, hf, hd⟩
    have hf' : f = none := hf
    subst hf'
    have hinv := hsound ⟨w, v.map Symbol.terminal, none⟩ hd
    dsimp only at hinv
    rcases hinv with ⟨nts, out, wH, fH, hq, hfH, hderH⟩
    have hnts : nts = [] := by
      cases nts with
      | nil => rfl
      | cons x xs =>
        have hmem : Symbol.nonterminal x ∈ v.map (Symbol.terminal (N := Option (Fin S.card))) := by
          rw [hq]; simp
        simp at hmem
    subst hnts
    simp only [List.map_nil, List.nil_append] at hq
    have hv : v = out := List.map_injective_iff.mpr (fun _ _ e => Symbol.terminal.inj e) hq
    subst hv
    exact ⟨wH, fH, hfH, by simpa [eraseGhost] using hderH⟩
  · rintro ⟨wH, fH, hfH, hderH⟩
    obtain ⟨nts, hist, hne, herase, hderSQ⟩ := hcomp ⟨wH, v.map Symbol.terminal, fH⟩ hderH
    simp only [hfH, ↓reduceIte] at hderSQ
    obtain ⟨hist', hfl⟩ := hflush_all nts v hist [] hne herase
    exact ⟨hist', none, rfl, hderSQ.trans (by simpa using hfl)⟩

/-- Lemma 2 (`Lemma:2`, `main.tex:330-338`): every left-extended queue grammar $H$ is equivalent
to a left-extended queue grammar $Q$ in Lemma-2 normal form. -/
theorem lemma2_leftExtendedQueueGrammar_normalForm {T : Type*} (H : LeftExtendedQueueGrammar T) :
    ∃ Q : LeftExtendedQueueGrammar T, Q.language = H.language ∧ Q.IsLemma2NormalForm :=
  ⟨(toStrongQueueGrammar H).toLeftExtended,
    language_toStrongQueueGrammar H,
    (toStrongQueueGrammar H).isLemma2NormalForm⟩

end Papers.arxiv_2309_08719
