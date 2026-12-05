module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "State-deterministic Finite
   Automata with Translucent Letters and Finite Automata with Nondeterministically Translucent
   Letters", arXiv:2309.02759, https://arxiv.org/abs/2309.02759, DOI:
   https://doi.org/10.4204/EPTCS.386.14. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Languages.DeterministicContextFree
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Subsingleton

/-!
# Core Definitions for Finite Automata with (Nondeterministically) Translucent Letters

This module formalizes the core automaton models and language classes from Benedek Nagy,
*"State-deterministic Finite Automata with Translucent Letters and Finite Automata with
Nondeterministically Translucent Letters"* (`arXiv:2309.02759`, `main.tex`, Sections 2–4).

## Main definitions

* `Papers.arxiv_2309_02759.FAwntl`: a finite automaton with nondeterministically translucent
  letters `(Q, Σ, τ, I, F, δ)` (Section 4; specializing to NFAwtl, DFAwtl, SFAwtl, and DFAwntl).
* `Papers.arxiv_2309_02759.FAwntl.IsDisjoint`, `IsDeterministic`, `IsStateDeterministic`,
  `IsNFAwtl`, `IsDFAwtl`, `IsSFAwtl`, `IsDFAwntl`: structural predicates classifying the five
  automaton classes studied in the paper.
* `Papers.arxiv_2309_02759.FAwntl.Step`, `AcceptsFrom`, `language`: configuration transitions
  and accepted languages.
* `Papers.arxiv_2309_02759.IsNFAwntlLanguage`, `IsDFAwntlLanguage`, `IsNFAwtlLanguage`,
  `IsDFAwtlLanguage`, `IsSFAwtlLanguage`: language families accepted by finite-state automata in
  each class.
* `Papers.arxiv_2309_02759.LetterEquiv`, `IsSemilinear`: letter equivalence (`List.Perm`) and
  semi-linearity (Section 2).
* `Papers.arxiv_2309_02759.IsLinearGrammar`, `IsLinearContextFree`, `IsOneTurnDPDA`,
  `IsDetLinear`, `TwoHeadDir`, `TwoHeadDFA`, `IsTwoDetLin`: canonical formal-language classes
  for the hierarchy theorem (Theorem 1, `main.tex:517-520`).

## Main results

* `Papers.arxiv_2309_02759.FAwntl.step_deterministic`: single-step determinism for DFAwtl.
* `Papers.arxiv_2309_02759.FAwntl.acceptsFrom_step_iff`: invariance of acceptance across a
  DFAwtl step.
* `Papers.arxiv_2309_02759.isDFAwtlLanguage_of_isRegular`: every regular language is accepted
  by a DFAwtl.
* `Papers.arxiv_2309_02759.proposition_inclusions`: Proposition (`main.tex:469-471`) giving the
  inclusions among NFAwtl, DFAwtl, DFAwntl, and NFAwntl (both at the automaton and language levels).
-/

public section

namespace Papers.arxiv_2309_02759

open Cslib.Automata

/-! ### Finite automata with (nondeterministically) translucent letters -/

/-- A finite state automaton with nondeterministically translucent letters (NFAwntl) over state
type `Q` and input alphabet `α` (`main.tex:383-390`). The endmarker `$` is implicit because
halting at the end of the tape is captured by `∀ x ∈ w, x ∈ A.tau q` (`main.tex:217`). -/
@[ext]
structure FAwntl (Q α : Type*) where
  /-- Translucency mapping `τ : Q → Set α`. -/
  tau : Q → Set α
  /-- Set of initial states `I ⊆ Q`. -/
  initial : Set Q
  /-- Set of final (accepting) states `F ⊆ Q`. -/
  accept : Set Q
  /-- Transition relation `δ : Q → α → Set Q`. -/
  delta : Q → α → Set Q

namespace FAwntl

variable {Q Q' α : Type*}

/-- The disjointness condition defining NFAwtl (`main.tex:186`): translucent letters in a state
have no defined transitions from that state. -/
def IsDisjoint (A : FAwntl Q α) : Prop :=
  ∀ q a, a ∈ A.tau q → A.delta q a = ∅

/-- Characterization of `FAwntl.IsDisjoint`. -/
theorem isDisjoint_iff {A : FAwntl Q α} :
    A.IsDisjoint ↔ ∀ q a, a ∈ A.tau q → A.delta q a = ∅ :=
  Iff.rfl

/-- Transition determinism (`main.tex:190-191`, `main.tex:390`): unique initial state and at most
one target state per `(q, a)`. -/
def IsDeterministic (A : FAwntl Q α) : Prop :=
  (∃! q₀, q₀ ∈ A.initial) ∧ ∀ q a, (A.delta q a).Subsingleton

/-- Characterization of `FAwntl.IsDeterministic`. -/
theorem isDeterministic_iff {A : FAwntl Q α} :
    A.IsDeterministic ↔ (∃! q₀, q₀ ∈ A.initial) ∧ ∀ q a, (A.delta q a).Subsingleton :=
  Iff.rfl

/-- State-determinism (`main.tex:256-260`, `main.tex:268`, `main.tex:334`): unique initial state
and all outgoing transitions from a given state `q` target the same next state. -/
def IsStateDeterministic (A : FAwntl Q α) : Prop :=
  (∃! q₀, q₀ ∈ A.initial) ∧ ∀ q a b p₁ p₂, p₁ ∈ A.delta q a → p₂ ∈ A.delta q b → p₁ = p₂

/-- Characterization of `FAwntl.IsStateDeterministic`. -/
theorem isStateDeterministic_iff {A : FAwntl Q α} :
    A.IsStateDeterministic ↔
      (∃! q₀, q₀ ∈ A.initial) ∧ ∀ q a b p₁ p₂, p₁ ∈ A.delta q a → p₂ ∈ A.delta q b → p₁ = p₂ :=
  Iff.rfl

/-- An `FAwntl` is an NFAwtl when its translucency and transition sets are disjoint
(`main.tex:177-186`). -/
def IsNFAwtl (A : FAwntl Q α) : Prop :=
  A.IsDisjoint

/-- Characterization of `FAwntl.IsNFAwtl`. -/
theorem isNFAwtl_iff {A : FAwntl Q α} : A.IsNFAwtl ↔ A.IsDisjoint :=
  Iff.rfl

/-- An `FAwntl` is a DFAwntl when it has a unique initial state and deterministic transition
mapping (`main.tex:383-390`). -/
def IsDFAwntl (A : FAwntl Q α) : Prop :=
  A.IsDeterministic

/-- Characterization of `FAwntl.IsDFAwntl`. -/
theorem isDFAwntl_iff {A : FAwntl Q α} : A.IsDFAwntl ↔ A.IsDeterministic :=
  Iff.rfl

/-- An `FAwntl` is a DFAwtl when it is both disjoint (NFAwtl) and deterministic
(`main.tex:189-191`). -/
def IsDFAwtl (A : FAwntl Q α) : Prop :=
  A.IsDisjoint ∧ A.IsDeterministic

/-- Characterization of `FAwntl.IsDFAwtl`. -/
theorem isDFAwtl_iff {A : FAwntl Q α} : A.IsDFAwtl ↔ A.IsDisjoint ∧ A.IsDeterministic :=
  Iff.rfl

/-- An `FAwntl` is a state-deterministic FAwtl (SFAwtl) when it is disjoint and
state-deterministic (`main.tex:265-272`). -/
def IsSFAwtl (A : FAwntl Q α) : Prop :=
  A.IsDisjoint ∧ A.IsStateDeterministic

/-- Characterization of `FAwntl.IsSFAwtl`. -/
theorem isSFAwtl_iff {A : FAwntl Q α} : A.IsSFAwtl ↔ A.IsDisjoint ∧ A.IsStateDeterministic :=
  Iff.rfl

/-- Every state-deterministic automaton is deterministic. -/
theorem IsStateDeterministic.isDeterministic {A : FAwntl Q α} (h : A.IsStateDeterministic) :
    A.IsDeterministic :=
  ⟨h.1, fun q a _ hp₁ _ hp₂ ↦ h.2 q a a _ _ hp₁ hp₂⟩

/-- Every SFAwtl is a DFAwtl (`main.tex:334`). -/
theorem IsSFAwtl.isDFAwtl {A : FAwntl Q α} (h : A.IsSFAwtl) : A.IsDFAwtl :=
  ⟨h.1, h.2.isDeterministic⟩

/-- Every DFAwtl is an NFAwtl. -/
theorem IsDFAwtl.isNFAwtl {A : FAwntl Q α} (h : A.IsDFAwtl) : A.IsNFAwtl :=
  h.1

/-- Every DFAwtl is a DFAwntl (`main.tex:470`). -/
theorem IsDFAwtl.isDFAwntl {A : FAwntl Q α} (h : A.IsDFAwtl) : A.IsDFAwntl :=
  h.2

/-- One computation step of `A` (`main.tex:393-397`, specializing to `main.tex:197-205` under
`IsDisjoint`): from `(q, u ++ b :: v)` where every letter of `u` is translucent at `q` and
`p ∈ δ(q, b)`, erase `b` and move to `(p, u ++ v)`. -/
def Step (A : FAwntl Q α) (c₁ c₂ : Q × List α) : Prop :=
  ∃ (u v : List α) (b : α),
    (∀ x ∈ u, x ∈ A.tau c₁.1) ∧
    c₂.1 ∈ A.delta c₁.1 b ∧
    c₁.2 = u ++ b :: v ∧
    c₂.2 = u ++ v

/-- Characterization of `FAwntl.Step`. -/
theorem step_iff {A : FAwntl Q α} {c₁ c₂ : Q × List α} :
    A.Step c₁ c₂ ↔
      ∃ (u v : List α) (b : α),
        (∀ x ∈ u, x ∈ A.tau c₁.1) ∧
        c₂.1 ∈ A.delta c₁.1 b ∧
        c₁.2 = u ++ b :: v ∧
        c₂.2 = u ++ v :=
  Iff.rfl

/-- Reflexive-transitive closure of `A.Step`. -/
abbrev Steps (A : FAwntl Q α) : (Q × List α) → (Q × List α) → Prop :=
  Relation.ReflTransGen A.Step

/-- A configuration `(q, w)` is halting and accepting when `q ∈ F` and every remaining letter
of `w` is translucent in `q` (`main.tex:208-211`, `main.tex:402-404`). -/
def IsAcceptingConfig (A : FAwntl Q α) (c : Q × List α) : Prop :=
  c.1 ∈ A.accept ∧ ∀ x ∈ c.2, x ∈ A.tau c.1

/-- Characterization of `FAwntl.IsAcceptingConfig`. -/
theorem isAcceptingConfig_iff {A : FAwntl Q α} {c : Q × List α} :
    A.IsAcceptingConfig c ↔ c.1 ∈ A.accept ∧ ∀ x ∈ c.2, x ∈ A.tau c.1 :=
  Iff.rfl

/-- `A` accepts `w` starting from state `q` if some finite run from `(q, w)` reaches an
accepting configuration (`main.tex:212-215`, `main.tex:408-409`). -/
def AcceptsFrom (A : FAwntl Q α) (q : Q) (w : List α) : Prop :=
  ∃ c, A.Steps (q, w) c ∧ A.IsAcceptingConfig c

/-- Characterization of `FAwntl.AcceptsFrom`. -/
theorem acceptsFrom_iff {A : FAwntl Q α} {q : Q} {w : List α} :
    A.AcceptsFrom q w ↔ ∃ c, A.Steps (q, w) c ∧ A.IsAcceptingConfig c :=
  Iff.rfl

/-- The language accepted by `A` (`main.tex:216`, `main.tex:410`). -/
def language (A : FAwntl Q α) : Language α :=
  { w | ∃ q₀ ∈ A.initial, A.AcceptsFrom q₀ w }

/-- Membership characterization for `A.language`. -/
theorem mem_language_iff {A : FAwntl Q α} {w : List α} :
    w ∈ A.language ↔ ∃ q₀ ∈ A.initial, A.AcceptsFrom q₀ w :=
  Iff.rfl

/-- Stepping decreases the length of the tape by 1. -/
theorem Step.length_eq {A : FAwntl Q α} {c₁ c₂ : Q × List α} (h : A.Step c₁ c₂) :
    c₁.2.length = c₂.2.length + 1 := by
  rcases h with ⟨u, v, b, -, -, h1, h2⟩
  simp [h1, h2, Nat.add_assoc]

/-- No step is possible from an empty tape. -/
theorem not_step_nil (A : FAwntl Q α) (q : Q) (c : Q × List α) : ¬ A.Step (q, []) c := by
  rintro ⟨u, v, b, -, -, h1, -⟩
  have hlen := congrArg List.length h1
  simp at hlen

/-- In a disjoint automaton (NFAwtl), any letter read by a step is non-translucent. -/
theorem not_mem_tau_of_mem_delta {A : FAwntl Q α} (hd : A.IsDisjoint) {q q' : Q} {b : α}
    (hδ : q' ∈ A.delta q b) : b ∉ A.tau q := by
  intro hτ
  have h := hd q b hτ
  simp [h] at hδ

/-- In a disjoint automaton (NFAwtl), `Step` reads the unique first non-translucent letter. -/
theorem step_iff_first_visible {A : FAwntl Q α} (hd : A.IsDisjoint) {q q' : Q} {w w' : List α} :
    A.Step (q, w) (q', w') ↔
      ∃ (u v : List α) (b : α),
        (∀ x ∈ u, x ∈ A.tau q) ∧ b ∉ A.tau q ∧
        q' ∈ A.delta q b ∧ w = u ++ b :: v ∧ w' = u ++ v := by
  constructor
  · rintro ⟨u, v, b, hu, hδ, hw, hw'⟩
    exact ⟨u, v, b, hu, not_mem_tau_of_mem_delta hd hδ, hδ, hw, hw'⟩
  · rintro ⟨u, v, b, hu, -, hδ, hw, hw'⟩
    exact ⟨u, v, b, hu, hδ, hw, hw'⟩

/-- In a disjoint automaton (NFAwtl), no step can be taken when all remaining letters are
translucent. -/
theorem not_step_of_forall_mem_tau {A : FAwntl Q α} (hd : A.IsDisjoint) {q : Q} {w : List α}
    (hw : ∀ x ∈ w, x ∈ A.tau q) (c : Q × List α) : ¬ A.Step (q, w) c := by
  rintro ⟨u, v, b, -, hδ, h1, -⟩
  change w = u ++ b :: v at h1
  have hb : b ∈ A.tau q := hw b (h1 ▸ List.mem_append_right u List.mem_cons_self)
  have hempty := hd q b hb
  simp [hempty] at hδ

/-- Splitting a list at its first element outside a set `S` is unique. -/
theorem split_first_not_mem_unique {S : Set α} {u₁ v₁ u₂ v₂ : List α} {b₁ b₂ : α}
    (hu₁ : ∀ x ∈ u₁, x ∈ S) (hb₁ : b₁ ∉ S)
    (hu₂ : ∀ x ∈ u₂, x ∈ S) (hb₂ : b₂ ∉ S)
    (heq : u₁ ++ b₁ :: v₁ = u₂ ++ b₂ :: v₂) :
    u₁ = u₂ ∧ b₁ = b₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.1, heq.2⟩
    | cons a u₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ hu₂ a List.mem_cons_self) hb₁
  | cons a u₁' ih =>
    cases u₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ hu₁ a List.mem_cons_self) hb₂
    | cons a' u₂' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨rfl, rfl, rfl⟩ := ih
        (fun x hx ↦ hu₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hu₂ x (List.mem_cons_of_mem _ hx))
        htail
      exact ⟨rfl, rfl, rfl⟩

/-- Single-step determinism for DFAwtl: every configuration has at most one successor. -/
theorem step_deterministic {A : FAwntl Q α} (hd : A.IsDisjoint) (hdet : A.IsDeterministic)
    {c c₁ c₂ : Q × List α} (h₁ : A.Step c c₁) (h₂ : A.Step c c₂) : c₁ = c₂ := by
  rcases c with ⟨q, w⟩
  rcases c₁ with ⟨q₁, w₁⟩
  rcases c₂ with ⟨q₂, w₂⟩
  rw [step_iff_first_visible hd] at h₁ h₂
  rcases h₁ with ⟨u₁, v₁, b₁, hu₁, hb₁, hδ₁, hw₁, rfl⟩
  rcases h₂ with ⟨u₂, v₂, b₂, hu₂, hb₂, hδ₂, hw₂, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := split_first_not_mem_unique hu₁ hb₁ hu₂ hb₂ (hw₁.symm.trans hw₂)
  have hq : q₁ = q₂ := hdet.2 q b₁ hδ₁ hδ₂
  exact Prod.ext hq rfl

/-- If `(q, w)` is already an accepting configuration, `A` accepts `w` from `q`. -/
theorem acceptsFrom_of_isAcceptingConfig {A : FAwntl Q α} {q : Q} {w : List α}
    (hq : q ∈ A.accept) (hw : ∀ x ∈ w, x ∈ A.tau q) : A.AcceptsFrom q w :=
  ⟨(q, w), .refl, hq, hw⟩

/-- Prepending a computation step preserves acceptance. -/
theorem AcceptsFrom.of_step {A : FAwntl Q α} {q q' : Q} {w w' : List α}
    (hstep : A.Step (q, w) (q', w')) (hacc : A.AcceptsFrom q' w') : A.AcceptsFrom q w := by
  rcases hacc with ⟨c, hsteps, hc⟩
  exact ⟨c, .head hstep hsteps, hc⟩

/-- Prepending multiple computation steps preserves acceptance. -/
theorem AcceptsFrom.of_steps {A : FAwntl Q α} {q q' : Q} {w w' : List α}
    (hsteps : A.Steps (q, w) (q', w')) (hacc : A.AcceptsFrom q' w') : A.AcceptsFrom q w := by
  rcases hacc with ⟨c, hsteps', hc⟩
  exact ⟨c, hsteps.trans hsteps', hc⟩

/-- Characterization of acceptance from a configuration with empty tape. -/
theorem acceptsFrom_nil_iff {A : FAwntl Q α} {q : Q} :
    A.AcceptsFrom q [] ↔ q ∈ A.accept := by
  constructor
  · rintro ⟨c, hsteps, hq, -⟩
    rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨c', hstep, -⟩
    · exact hq
    · exact absurd hstep (not_step_nil A q c')
  · intro hq
    exact acceptsFrom_of_isAcceptingConfig hq (by simp)

/-- Characterization of empty-word acceptance (`main.tex:214-215`). -/
theorem mem_language_nil_iff {A : FAwntl Q α} :
    [] ∈ A.language ↔ ∃ q₀ ∈ A.initial, q₀ ∈ A.accept := by
  simp only [mem_language_iff, acceptsFrom_nil_iff]

/-- In a disjoint automaton (NFAwtl), if all letters of `w` are translucent in `q`, then
`A.AcceptsFrom q w ↔ q ∈ A.accept`. -/
theorem acceptsFrom_of_forall_mem_tau_iff {A : FAwntl Q α} (hd : A.IsDisjoint) {q : Q}
    {w : List α} (hw : ∀ x ∈ w, x ∈ A.tau q) :
    A.AcceptsFrom q w ↔ q ∈ A.accept := by
  constructor
  · rintro ⟨c, hsteps, hacc⟩
    rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨c', hstep, -⟩
    · exact hacc.1
    · exact absurd hstep (not_step_of_forall_mem_tau hd hw c')
  · intro hq
    exact acceptsFrom_of_isAcceptingConfig hq hw

/-- If `(q, w)` has a non-translucent letter, acceptance must start with a step. -/
theorem acceptsFrom_iff_exists_step {A : FAwntl Q α} {q : Q} {w : List α}
    (hvis : ∃ x ∈ w, x ∉ A.tau q) :
    A.AcceptsFrom q w ↔ ∃ q' w', A.Step (q, w) (q', w') ∧ A.AcceptsFrom q' w' := by
  constructor
  · rintro ⟨c, hsteps, hacc⟩
    rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨⟨q', w'⟩, hstep, hrest⟩
    · rcases hvis with ⟨x, hx, hnx⟩
      exact absurd (hacc.2 x hx) hnx
    · exact ⟨q', w', hstep, ⟨c, hrest, hacc⟩⟩
  · rintro ⟨q', w', hstep, hacc⟩
    exact hacc.of_step hstep

/-- In a DFAwtl, acceptance is invariant across any single computation step. -/
theorem acceptsFrom_step_iff {A : FAwntl Q α} (hd : A.IsDisjoint) (hdet : A.IsDeterministic)
    {q q' : Q} {w w' : List α} (hstep : A.Step (q, w) (q', w')) :
    A.AcceptsFrom q w ↔ A.AcceptsFrom q' w' := by
  constructor
  · intro hacc
    rcases (step_iff_first_visible hd).mp hstep with ⟨u, v, b, -, hb, -, hw, -⟩
    have hvis : ∃ x ∈ w, x ∉ A.tau q := ⟨b, by simp [hw], hb⟩
    obtain ⟨q₁, w₁, hstep₁, hacc₁⟩ := (acceptsFrom_iff_exists_step hvis).mp hacc
    have heq := step_deterministic hd hdet hstep hstep₁
    cases heq
    exact hacc₁
  · exact AcceptsFrom.of_step hstep

/-- In a DFAwtl, acceptance is invariant across any sequence of computation steps. -/
theorem acceptsFrom_steps_iff {A : FAwntl Q α} (hd : A.IsDisjoint) (hdet : A.IsDeterministic)
    {q q' : Q} {w w' : List α} (hsteps : A.Steps (q, w) (q', w')) :
    A.AcceptsFrom q w ↔ A.AcceptsFrom q' w' := by
  have haux : ∀ c₁ c₂ : Q × List α, A.Steps c₁ c₂ →
      (A.AcceptsFrom c₁.1 c₁.2 ↔ A.AcceptsFrom c₂.1 c₂.2) := by
    intro c₁ c₂ h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hstep ih => exact ih.trans (acceptsFrom_step_iff hd hdet hstep)
  exact haux (q, w) (q', w') hsteps

/-- In an automaton with a unique initial state `q₀`, acceptance is `A.AcceptsFrom q₀ w`. -/
theorem mem_language_of_unique_initial {A : FAwntl Q α} {q₀ : Q}
    (hq₀ : q₀ ∈ A.initial) (huniq : ∀ q, q ∈ A.initial → q = q₀) {w : List α} :
    w ∈ A.language ↔ A.AcceptsFrom q₀ w := by
  constructor
  · rintro ⟨q, hq, hacc⟩
    rwa [huniq q hq] at hacc
  · intro hacc
    exact ⟨q₀, hq₀, hacc⟩

/-- Reindex the state space of an `FAwntl` along an equivalence `e : Q ≃ Q'`. -/
def reindex (A : FAwntl Q α) (e : Q ≃ Q') : FAwntl Q' α where
  tau q' := A.tau (e.symm q')
  initial := e.symm ⁻¹' A.initial
  accept := e.symm ⁻¹' A.accept
  delta q' a := e.symm ⁻¹' (A.delta (e.symm q') a)

/-- Reindexing preserves `IsDisjoint`. -/
theorem IsDisjoint.reindex {A : FAwntl Q α} (h : A.IsDisjoint) (e : Q ≃ Q') :
    (A.reindex e).IsDisjoint := by
  intro q' a ha
  ext p'
  have hempty := h (e.symm q') a ha
  simp [FAwntl.reindex, hempty]

/-- Reindexing preserves `IsDeterministic`. -/
theorem IsDeterministic.reindex {A : FAwntl Q α} (h : A.IsDeterministic) (e : Q ≃ Q') :
    (A.reindex e).IsDeterministic := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with ⟨q₀, hq₀, huniq⟩
    refine ⟨e q₀, by simpa [FAwntl.reindex] using hq₀, fun q' hq' ↦ ?_⟩
    have := huniq (e.symm q') hq'
    simpa [this] using (e.apply_symm_apply q').symm
  · intro q' a p₁ hp₁ p₂ hp₂
    have heq := h.2 (e.symm q') a hp₁ hp₂
    exact e.symm.injective heq

/-- Reindexing preserves `IsStateDeterministic`. -/
theorem IsStateDeterministic.reindex {A : FAwntl Q α} (h : A.IsStateDeterministic) (e : Q ≃ Q') :
    (A.reindex e).IsStateDeterministic := by
  refine ⟨(h.isDeterministic.reindex e).1, ?_⟩
  intro q' a b p₁ p₂ hp₁ hp₂
  exact e.symm.injective (h.2 (e.symm q') a b (e.symm p₁) (e.symm p₂) hp₁ hp₂)

/-- Reindexing commutes with `Step`. -/
theorem step_reindex_iff (A : FAwntl Q α) (e : Q ≃ Q') {q₁ q₂ : Q} {w₁ w₂ : List α} :
    (A.reindex e).Step (e q₁, w₁) (e q₂, w₂) ↔ A.Step (q₁, w₁) (q₂, w₂) := by
  simp [Step, reindex]

/-- Reindexing preserves the accepted language. -/
theorem language_reindex (A : FAwntl Q α) (e : Q ≃ Q') : (A.reindex e).language = A.language := by
  ext w
  constructor
  · rintro ⟨q₀', hq₀', ⟨q', w'⟩, hsteps, hacc, htau⟩
    refine ⟨e.symm q₀', hq₀', (e.symm q', w'), ?_, hacc, htau⟩
    have hlift : ∀ c₁ c₂ : Q' × List α, (A.reindex e).Steps c₁ c₂ →
        A.Steps (e.symm c₁.1, c₁.2) (e.symm c₂.1, c₂.2) := by
      intro c₁ c₂ h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        refine ih.tail ?_
        rcases hstep with ⟨u, v, b, hu, hδ, h1, h2⟩
        exact ⟨u, v, b, hu, hδ, h1, h2⟩
    exact hlift _ _ hsteps
  · rintro ⟨q₀, hq₀, ⟨q, w'⟩, hsteps, hacc, htau⟩
    refine ⟨e q₀, by simpa [reindex] using hq₀, (e q, w'), ?_,
      by simpa [reindex] using hacc, by simpa [reindex] using htau⟩
    have hlift : ∀ c₁ c₂ : Q × List α, A.Steps c₁ c₂ →
        (A.reindex e).Steps (e c₁.1, c₁.2) (e c₂.1, c₂.2) := by
      intro c₁ c₂ h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        refine ih.tail ?_
        exact (step_reindex_iff A e).mpr hstep
    exact hlift _ _ hsteps

/-- Embed a Mathlib `DFA` as a `FAwntl` with empty translucency sets (`main.tex:219-223`). -/
def ofDFA (M : DFA α Q) : FAwntl Q α where
  tau _ := ∅
  initial := {M.start}
  accept := M.accept
  delta q a := {M.step q a}

/-- `FAwntl.ofDFA M` is disjoint (an NFAwtl). -/
theorem ofDFA_isDisjoint (M : DFA α Q) : (ofDFA M).IsDisjoint := by
  intro q a ha
  exact False.elim ha

/-- `FAwntl.ofDFA M` is deterministic (a DFAwtl). -/
theorem ofDFA_isDeterministic (M : DFA α Q) : (ofDFA M).IsDeterministic := by
  refine ⟨⟨M.start, Set.mem_singleton _, fun q hq ↦ hq⟩, ?_⟩
  intro q a
  exact Set.subsingleton_singleton

/-- `FAwntl.ofDFA M` is a DFAwtl. -/
theorem ofDFA_isDFAwtl (M : DFA α Q) : (ofDFA M).IsDFAwtl :=
  ⟨ofDFA_isDisjoint M, ofDFA_isDeterministic M⟩

/-- Acceptance from a state in `FAwntl.ofDFA M` coincides with `M.evalFrom q w ∈ M.accept`. -/
theorem ofDFA_acceptsFrom_iff (M : DFA α Q) (q : Q) (w : List α) :
    (ofDFA M).AcceptsFrom q w ↔ M.evalFrom q w ∈ M.accept := by
  induction w generalizing q with
  | nil =>
    simp [acceptsFrom_nil_iff, ofDFA, DFA.evalFrom_nil]
  | cons a v ih =>
    have hstep : (ofDFA M).Step (q, a :: v) (M.step q a, v) :=
      ⟨[], v, a, by simp, Set.mem_singleton _, rfl, rfl⟩
    rw [acceptsFrom_step_iff (ofDFA_isDisjoint M) (ofDFA_isDeterministic M) hstep,
      ih (M.step q a), DFA.evalFrom_cons]

/-- `FAwntl.ofDFA M` accepts the exact same language as `M` (`main.tex:222-223`). -/
theorem language_ofDFA (M : DFA α Q) : (ofDFA M).language = M.accepts := by
  ext w
  rw [mem_language_of_unique_initial (q₀ := M.start) (Set.mem_singleton _) (fun _ h ↦ h),
    ofDFA_acceptsFrom_iff, DFA.mem_accepts, DFA.eval]

end FAwntl

/-! ### Language classes for translucent-letter automata -/

section LanguageClasses

variable {α : Type*}

/-- A language is accepted by an NFAwntl if some finite-state `FAwntl` accepts it. -/
def IsNFAwntlLanguage (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : FAwntl Q α), A.language = L

/-- Characterization of `IsNFAwntlLanguage`. -/
theorem isNFAwntlLanguage_iff {L : Language α} :
    IsNFAwntlLanguage L ↔ ∃ (Q : Type) (_ : Finite Q) (A : FAwntl Q α), A.language = L :=
  Iff.rfl

/-- A language is accepted by a DFAwntl if some finite-state deterministic `FAwntl` accepts it. -/
def IsDFAwntlLanguage (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : FAwntl Q α), A.IsDFAwntl ∧ A.language = L

/-- Characterization of `IsDFAwntlLanguage`. -/
theorem isDFAwntlLanguage_iff {L : Language α} :
    IsDFAwntlLanguage L ↔
      ∃ (Q : Type) (_ : Finite Q) (A : FAwntl Q α), A.IsDFAwntl ∧ A.language = L :=
  Iff.rfl

/-- A language is accepted by an NFAwtl if some finite-state disjoint `FAwntl` accepts it. -/
def IsNFAwtlLanguage (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : FAwntl Q α), A.IsNFAwtl ∧ A.language = L

/-- Characterization of `IsNFAwtlLanguage`. -/
theorem isNFAwtlLanguage_iff {L : Language α} :
    IsNFAwtlLanguage L ↔
      ∃ (Q : Type) (_ : Finite Q) (A : FAwntl Q α), A.IsNFAwtl ∧ A.language = L :=
  Iff.rfl

/-- A language is accepted by a DFAwtl if some finite-state disjoint deterministic `FAwntl`
accepts it. -/
def IsDFAwtlLanguage (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : FAwntl Q α), A.IsDFAwtl ∧ A.language = L

/-- Characterization of `IsDFAwtlLanguage`. -/
theorem isDFAwtlLanguage_iff {L : Language α} :
    IsDFAwtlLanguage L ↔
      ∃ (Q : Type) (_ : Finite Q) (A : FAwntl Q α), A.IsDFAwtl ∧ A.language = L :=
  Iff.rfl

/-- A language is accepted by an SFAwtl if some finite-state state-deterministic disjoint `FAwntl`
accepts it. -/
def IsSFAwtlLanguage (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : FAwntl Q α), A.IsSFAwtl ∧ A.language = L

/-- Characterization of `IsSFAwtlLanguage`. -/
theorem isSFAwtlLanguage_iff {L : Language α} :
    IsSFAwtlLanguage L ↔
      ∃ (Q : Type) (_ : Finite Q) (A : FAwntl Q α), A.IsSFAwtl ∧ A.language = L :=
  Iff.rfl

/-- Every SFAwtl language is a DFAwtl language (`main.tex:334`). -/
theorem isDFAwtlLanguage_of_isSFAwtlLanguage {L : Language α} (h : IsSFAwtlLanguage L) :
    IsDFAwtlLanguage L := by
  rcases h with ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, hQ, A, hA.isDFAwtl, rfl⟩

/-- Every DFAwtl language is an NFAwtl language. -/
theorem isNFAwtlLanguage_of_isDFAwtlLanguage {L : Language α} (h : IsDFAwtlLanguage L) :
    IsNFAwtlLanguage L := by
  rcases h with ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, hQ, A, hA.isNFAwtl, rfl⟩

/-- Every NFAwtl language is an NFAwntl language (`main.tex:470`). -/
theorem isNFAwntlLanguage_of_isNFAwtlLanguage {L : Language α} (h : IsNFAwtlLanguage L) :
    IsNFAwntlLanguage L := by
  rcases h with ⟨Q, hQ, A, -, rfl⟩
  exact ⟨Q, hQ, A, rfl⟩

/-- Every DFAwtl language is a DFAwntl language (`main.tex:470`). -/
theorem isDFAwntlLanguage_of_isDFAwtlLanguage {L : Language α} (h : IsDFAwtlLanguage L) :
    IsDFAwntlLanguage L := by
  rcases h with ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, hQ, A, hA.isDFAwntl, rfl⟩

/-- Every DFAwntl language is an NFAwntl language (`main.tex:470`). -/
theorem isNFAwntlLanguage_of_isDFAwntlLanguage {L : Language α} (h : IsDFAwntlLanguage L) :
    IsNFAwntlLanguage L := by
  rcases h with ⟨Q, hQ, A, -, rfl⟩
  exact ⟨Q, hQ, A, rfl⟩

/-- Proposition (`main.tex:469-471`): every NFAwtl is an NFAwntl, every DFAwtl is a DFAwntl, and
every DFAwntl is an NFAwntl, both at the automaton level and at the language-class level. -/
theorem proposition_inclusions (L : Language α) :
    (IsNFAwtlLanguage L → IsNFAwntlLanguage L) ∧
    (IsDFAwtlLanguage L → IsDFAwntlLanguage L) ∧
    (IsDFAwntlLanguage L → IsNFAwntlLanguage L) :=
  ⟨isNFAwntlLanguage_of_isNFAwtlLanguage,
   isDFAwntlLanguage_of_isDFAwtlLanguage,
   isNFAwntlLanguage_of_isDFAwntlLanguage⟩

/-- Every regular language is accepted by a DFAwtl (`main.tex:223`). -/
theorem isDFAwtlLanguage_of_isRegular {L : Language α} (h : L.IsRegular) :
    IsDFAwtlLanguage L := by
  rcases h with ⟨σ, hσ, M, rfl⟩
  exact ⟨σ, Fintype.finite hσ, FAwntl.ofDFA M, FAwntl.ofDFA_isDFAwtl M, FAwntl.language_ofDFA M⟩

/-- Every regular language is accepted by a DFAwntl (`main.tex:518`). -/
theorem isDFAwntlLanguage_of_isRegular {L : Language α} (h : L.IsRegular) :
    IsDFAwntlLanguage L :=
  isDFAwntlLanguage_of_isDFAwtlLanguage (isDFAwtlLanguage_of_isRegular h)

/-- Every regular language is accepted by an NFAwntl (`main.tex:518`). -/
theorem isNFAwntlLanguage_of_isRegular {L : Language α} (h : L.IsRegular) :
    IsNFAwntlLanguage L :=
  isNFAwntlLanguage_of_isDFAwntlLanguage (isDFAwntlLanguage_of_isRegular h)

end LanguageClasses

/-! ### Letter equivalence and semi-linearity -/

section Semilinear

variable {α : Type*}

/-- Two languages `L₁` and `L₂` are letter equivalent if every word in one is a permutation of
some word in the other (`main.tex:138`). -/
def LetterEquiv (L₁ L₂ : Language α) : Prop :=
  (∀ x ∈ L₁, ∃ y ∈ L₂, List.Perm x y) ∧ (∀ x ∈ L₂, ∃ y ∈ L₁, List.Perm x y)

/-- Characterization of `LetterEquiv`. -/
theorem letterEquiv_iff {L₁ L₂ : Language α} :
    LetterEquiv L₁ L₂ ↔
      (∀ x ∈ L₁, ∃ y ∈ L₂, List.Perm x y) ∧ (∀ x ∈ L₂, ∃ y ∈ L₁, List.Perm x y) :=
  Iff.rfl

/-- Letter equivalence is reflexive. -/
theorem LetterEquiv.refl (L : Language α) : LetterEquiv L L :=
  ⟨fun x hx ↦ ⟨x, hx, List.Perm.refl _⟩, fun x hx ↦ ⟨x, hx, List.Perm.refl _⟩⟩

/-- Letter equivalence is symmetric. -/
theorem LetterEquiv.symm {L₁ L₂ : Language α} (h : LetterEquiv L₁ L₂) : LetterEquiv L₂ L₁ :=
  ⟨h.2, h.1⟩

/-- Letter equivalence is transitive. -/
theorem LetterEquiv.trans {L₁ L₂ L₃ : Language α}
    (h₁₂ : LetterEquiv L₁ L₂) (h₂₃ : LetterEquiv L₂ L₃) : LetterEquiv L₁ L₃ :=
  ⟨fun x hx ↦ let ⟨y, hy, hxy⟩ := h₁₂.1 x hx; let ⟨z, hz, hyz⟩ := h₂₃.1 y hy;
      ⟨z, hz, hxy.trans hyz⟩,
   fun z hz ↦ let ⟨y, hy, hzy⟩ := h₂₃.2 z hz; let ⟨x, hx, hyx⟩ := h₁₂.2 y hy;
      ⟨x, hx, hzy.trans hyx⟩⟩

/-- A language is semi-linear if it is letter equivalent to some regular language
(`main.tex:138-139`). -/
def IsSemilinear (L : Language α) : Prop :=
  ∃ R : Language α, R.IsRegular ∧ LetterEquiv L R

/-- Characterization of `IsSemilinear`. -/
theorem isSemilinear_iff {L : Language α} :
    IsSemilinear L ↔ ∃ R : Language α, R.IsRegular ∧ LetterEquiv L R :=
  Iff.rfl

end Semilinear

/-! ### Classical formal-language classes for Theorem 1 (`main.tex:517-520`) -/

section ClassicalClasses

variable {α : Type*}

/-- A context-free grammar is linear if every production right-hand side contains at most one
nonterminal (`main.tex:106`, `main.tex:519`). -/
def IsLinearGrammar (g : ContextFreeGrammar α) : Prop :=
  ∀ r ∈ g.rules,
    (r.output.filter (fun s ↦ match s with | .nonterminal _ => true | .terminal _ => false)).length
      ≤ 1

/-- Characterization of `IsLinearGrammar`. -/
theorem isLinearGrammar_iff {g : ContextFreeGrammar α} :
    IsLinearGrammar g ↔
      ∀ r ∈ g.rules,
        (r.output.filter
          (fun s ↦ match s with | .nonterminal _ => true | .terminal _ => false)).length ≤ 1 :=
  Iff.rfl

/-- The class of linear context-free languages (`main.tex:519`). -/
def IsLinearContextFree (L : Language α) : Prop :=
  ∃ g : ContextFreeGrammar α, IsLinearGrammar g ∧ g.language = L

/-- Characterization of `IsLinearContextFree`. -/
theorem isLinearContextFree_iff {L : Language α} :
    IsLinearContextFree L ↔ ∃ g : ContextFreeGrammar α, IsLinearGrammar g ∧ g.language = L :=
  Iff.rfl

/-- Every linear context-free language is context-free. -/
theorem isContextFree_of_isLinearContextFree {L : Language α} (h : IsLinearContextFree L) :
    L.IsContextFree := by
  rcases h with ⟨g, -, rfl⟩
  exact ⟨g, rfl⟩

/-- A `Cslib.Automata.DPDA` is one-turn if along every run from an initial configuration, once
the stack height strictly decreases, it never strictly increases again (`main.tex:108`). -/
def IsOneTurnDPDA {State Γ : Type*} (M : DPDA State α Γ) : Prop :=
  ∀ (w : List α) (c₁ c₂ c₃ : DPDA.Config State α Γ),
    Relation.ReflTransGen M.Step (M.initial w) c₁ →
    Relation.ReflTransGen M.Step c₁ c₂ →
    Relation.ReflTransGen M.Step c₂ c₃ →
    c₂.stack.length < c₁.stack.length →
    c₂.stack.length < c₃.stack.length → False

/-- Characterization of `IsOneTurnDPDA`. -/
theorem isOneTurnDPDA_iff {State Γ : Type*} {M : DPDA State α Γ} :
    IsOneTurnDPDA M ↔
      ∀ (w : List α) (c₁ c₂ c₃ : DPDA.Config State α Γ),
        Relation.ReflTransGen M.Step (M.initial w) c₁ →
        Relation.ReflTransGen M.Step c₁ c₂ →
        Relation.ReflTransGen M.Step c₂ c₃ →
        c₂.stack.length < c₁.stack.length →
        c₂.stack.length < c₃.stack.length → False :=
  Iff.rfl

/-- The class `detLIN` of languages accepted by deterministic one-turn pushdown automata
(`main.tex:108`, `main.tex:515`, `main.tex:519`). -/
def IsDetLinear (L : Language α) : Prop :=
  Finite α ∧
    ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : DPDA State α Γ),
      IsOneTurnDPDA M ∧ Cslib.Automata.Acceptor.language M = L

/-- Characterization of `IsDetLinear`. -/
theorem isDetLinear_iff {L : Language α} :
    IsDetLinear L ↔
      Finite α ∧
        ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : DPDA State α Γ),
          IsOneTurnDPDA M ∧ Cslib.Automata.Acceptor.language M = L :=
  Iff.rfl

/-- Every deterministic linear language (`detLIN`) is deterministic context-free. -/
theorem isDeterministicContextFree_of_isDetLinear {L : Language α} (h : IsDetLinear L) :
    Cslib.Language.IsDeterministicContextFree L := by
  rcases h with ⟨hfin, State, Γ, hS, hΓ, M, -, rfl⟩
  exact ⟨hfin, State, Γ, hS, hΓ, M, rfl⟩

/-- Direction specifying which end of the remaining tape a deterministic 2-head finite automaton
consumes in a given state (`main.tex:108`, `main.tex:515`). -/
inductive TwoHeadDir : Type
  /-- Consume the leftmost symbol of the remaining input. -/
  | left
  /-- Consume the rightmost symbol of the remaining input. -/
  | right
  deriving DecidableEq, Repr

/-- A deterministic 2-head finite automaton (defining `2detLIN`, `main.tex:108`, `main.tex:515`):
in each state, one designated head reads and consumes a symbol from either the left or right
extreme of the remaining word until the heads meet (remaining word is empty). -/
@[ext]
structure TwoHeadDFA (Q α : Type*) where
  /-- Initial control state. -/
  start : Q
  /-- Accepting control states (checked when the remaining word is empty). -/
  accept : Set Q
  /-- Which extreme (`left` or `right`) is consumed from each state. -/
  dir : Q → TwoHeadDir
  /-- Partial deterministic transition function. -/
  step : Q → α → Option Q

namespace TwoHeadDFA

variable {Q : Type*}

/-- One computation step of a `TwoHeadDFA`. -/
def Step (M : TwoHeadDFA Q α) (c₁ c₂ : Q × List α) : Prop :=
  (M.dir c₁.1 = .left ∧ ∃ a, c₁.2 = a :: c₂.2 ∧ M.step c₁.1 a = some c₂.1) ∨
  (M.dir c₁.1 = .right ∧ ∃ a, c₁.2 = c₂.2 ++ [a] ∧ M.step c₁.1 a = some c₂.1)

/-- Characterization of `TwoHeadDFA.Step`. -/
theorem step_iff {M : TwoHeadDFA Q α} {c₁ c₂ : Q × List α} :
    M.Step c₁ c₂ ↔
      (M.dir c₁.1 = .left ∧ ∃ a, c₁.2 = a :: c₂.2 ∧ M.step c₁.1 a = some c₂.1) ∨
      (M.dir c₁.1 = .right ∧ ∃ a, c₁.2 = c₂.2 ++ [a] ∧ M.step c₁.1 a = some c₂.1) :=
  Iff.rfl

/-- Acceptance of `w` from state `q` in a `TwoHeadDFA`. -/
def AcceptsFrom (M : TwoHeadDFA Q α) (q : Q) (w : List α) : Prop :=
  ∃ q' ∈ M.accept, Relation.ReflTransGen M.Step (q, w) (q', [])

/-- Characterization of `TwoHeadDFA.AcceptsFrom`. -/
theorem acceptsFrom_iff {M : TwoHeadDFA Q α} {q : Q} {w : List α} :
    M.AcceptsFrom q w ↔ ∃ q' ∈ M.accept, Relation.ReflTransGen M.Step (q, w) (q', []) :=
  Iff.rfl

/-- The language accepted by a `TwoHeadDFA`. -/
def language (M : TwoHeadDFA Q α) : Language α :=
  { w | M.AcceptsFrom M.start w }

/-- Membership characterization for `TwoHeadDFA.language`. -/
theorem mem_language_iff {M : TwoHeadDFA Q α} {w : List α} :
    w ∈ M.language ↔ M.AcceptsFrom M.start w :=
  Iff.rfl

/-- Single-step determinism for `TwoHeadDFA`. -/
theorem step_deterministic (M : TwoHeadDFA Q α) {c c₁ c₂ : Q × List α}
    (h₁ : M.Step c c₁) (h₂ : M.Step c c₂) : c₁ = c₂ := by
  rcases c with ⟨q, w⟩
  rcases c₁ with ⟨q₁, w₁⟩
  rcases c₂ with ⟨q₂, w₂⟩
  rcases h₁ with ⟨hdir₁, a₁, hw₁, hs₁⟩ | ⟨hdir₁, a₁, hw₁, hs₁⟩ <;>
    rcases h₂ with ⟨hdir₂, a₂, hw₂, hs₂⟩ | ⟨hdir₂, a₂, hw₂, hs₂⟩
  · have hw := hw₁.symm.trans hw₂
    injection hw with ha hw'
    subst ha hw'
    have hq := Option.some.inj (hs₁.symm.trans hs₂)
    exact Prod.ext hq rfl
  · exact absurd (hdir₁.symm.trans hdir₂) (by decide)
  · exact absurd (hdir₁.symm.trans hdir₂) (by decide)
  · have hw := hw₁.symm.trans hw₂
    have ⟨hw', ha'⟩ : w₁ = w₂ ∧ a₁ = a₂ := by
      have h := List.append_inj' hw rfl
      exact ⟨h.1, List.singleton_injective h.2⟩
    subst ha' hw'
    have hq := Option.some.inj (hs₁.symm.trans hs₂)
    exact Prod.ext hq rfl

end TwoHeadDFA

/-- The class `2detLIN` of languages accepted by deterministic 2-head finite automata
(`main.tex:108`, `main.tex:515`, `main.tex:519`). -/
def IsTwoDetLin (L : Language α) : Prop :=
  Finite α ∧ ∃ (Q : Type) (_ : Finite Q) (M : TwoHeadDFA Q α), M.language = L

/-- Characterization of `IsTwoDetLin`. -/
theorem isTwoDetLin_iff {L : Language α} :
    IsTwoDetLin L ↔
      Finite α ∧ ∃ (Q : Type) (_ : Finite Q) (M : TwoHeadDFA Q α), M.language = L :=
  Iff.rfl

end ClassicalClasses

end Papers.arxiv_2309_02759
