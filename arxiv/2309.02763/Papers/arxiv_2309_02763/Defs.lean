module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Once-Marking and Always-Marking 1-Limited Automata", arXiv:2309.02763,
   https://arxiv.org/abs/2309.02763, DOI: https://doi.org/10.4204/EPTCS.386.17. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Card

/-!
# Core Definitions for Once-Marking and Always-Marking 1-Limited Automata

This module defines the automata models and witness languages used in Giovanni Pighizzini and
Luca Prigioniero, *"Once-Marking and Always-Marking 1-Limited Automata"* (`arXiv:2309.02763`,
Section 2 `sec:prel` and Section 3 `sec:variant`).

## Main definitions

- `Dir`, `TapeSym`, `MarkedSym`: head movement directions, end-marked tape symbols, and marked
  input symbols `Σ ∪ Σ•`.
- `PartialDFA`: partial (incomplete) one-way deterministic finite automata, with bridges to
  Mathlib's complete `DFA` and `NFA`.
- `TwoWayNFA`: end-marked two-way nondeterministic finite automata (`2NFA`), with determinism
  (`2DFA`) and single-start `NFA` embedding.
- `OneLimitedAutomaton`: general `1`-limited automata (`1-LA`) with cell freezing after first
  visit, plus determinism, sweeping, and first-sweep nondeterminism predicates.
- `IsOnceMarking`, `MarksUniqueCellOnAccept`, `NoFrozenMarkBeforeMark`: once-marking `1`-limited
  automata (`OM-1-LA`, Definition 1 `def:once-marking`).
- `IsAlwaysMarking`: always-marking `1`-limited automata (`AM-1-LA`, Definition 2
  `def:always-marking`).
- `langK`, `langJ`: witness languages `K_n` and `J_n` over `{a, b}` (`Bool`), with
  `langJ_eq_reverse_langK`.
-/

public section

namespace Papers.arxiv_2309_02763

/-! ### Head Directions, Tape Symbols, and Marked Symbols -/

/-- Head movement direction on a two-way tape (`-1` for `left`, `+1` for `right`). -/
inductive Dir : Type
  /-- Move the tape head one cell to the left (`-1`). -/
  | left
  /-- Move the tape head one cell to the right (`+1`). -/
  | right
  deriving DecidableEq, Repr, Inhabited

instance : Fintype Dir where
  elems := {.left, .right}
  complete := by
    intro d
    cases d <;> simp

/-- Apply a head movement direction to a tape position index. -/
@[expose]
def Dir.stepPos (pos : ℕ) : Dir → ℕ
  | .left => pos - 1
  | .right => pos + 1

@[simp]
lemma Dir.stepPos_left (pos : ℕ) : Dir.left.stepPos pos = pos - 1 := rfl

@[simp]
lemma Dir.stepPos_right (pos : ℕ) : Dir.right.stepPos pos = pos + 1 := rfl

/-- Tape symbols over a writable work alphabet `Γ`, extended with distinct left (`⊳`) and
right (`⊲`) end-markers. -/
inductive TapeSym (Γ : Type*) : Type _
  /-- The left end-marker `⊳`, located at tape position `0`. -/
  | lend
  /-- A non-end-marker work or input symbol. -/
  | sym (a : Γ)
  /-- The right end-marker `⊲`, located at tape position `|w| + 1`. -/
  | rend
  deriving DecidableEq, Repr

instance {Γ : Type*} : Inhabited (TapeSym Γ) := ⟨.lend⟩

/-- Equivalence between `TapeSym Γ` and `Option (Option Γ)` for cardinality computations. -/
def tapeSymEquiv (Γ : Type*) : TapeSym Γ ≃ Option (Option Γ) where
  toFun
    | .lend => none
    | .sym a => some (some a)
    | .rend => some none
  invFun
    | none => .lend
    | some (some a) => .sym a
    | some none => .rend
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (_ | _ | a) <;> rfl

instance {Γ : Type*} [Fintype Γ] : Fintype (TapeSym Γ) :=
  Fintype.ofEquiv (Option (Option Γ)) (tapeSymEquiv Γ).symm

/-- Marked work alphabet `Σ ∪ Σ•` used by once-marking and always-marking `1`-limited automata. -/
inductive MarkedSym (α : Type*) : Type _
  /-- An unmarked input symbol `σ ∈ Σ`. -/
  | unmarked (a : α)
  /-- The marked version `σ• ∈ Σ•` of an input symbol `σ ∈ Σ`. -/
  | marked (a : α)
  deriving DecidableEq, Repr

instance {α : Type*} [Inhabited α] : Inhabited (MarkedSym α) := ⟨.unmarked default⟩

/-- Equivalence between `MarkedSym α` and `α ⊕ α`. -/
def markedSymEquiv (α : Type*) : MarkedSym α ≃ α ⊕ α where
  toFun
    | .unmarked a => Sum.inl a
    | .marked a => Sum.inr a
  invFun
    | Sum.inl a => .unmarked a
    | Sum.inr a => .marked a
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (a | a) <;> rfl

instance {α : Type*} [Fintype α] : Fintype (MarkedSym α) :=
  Fintype.ofEquiv (α ⊕ α) (markedSymEquiv α).symm

/-- Underlying input symbol of a `MarkedSym`. -/
@[expose]
def MarkedSym.unmark {α : Type*} : MarkedSym α → α
  | .unmarked a => a
  | .marked a => a

/-- Whether a `MarkedSym` is marked. -/
@[expose]
def MarkedSym.isMarked {α : Type*} : MarkedSym α → Bool
  | .unmarked _ => false
  | .marked _ => true

/-- Canonical embedding of input symbols `α` as unmarked symbols in `MarkedSym α`. -/
@[expose]
def MarkedSym.ofInput {α : Type*} : α ↪ MarkedSym α where
  toFun := MarkedSym.unmarked
  inj' _ _ h := by cases h; rfl

@[simp]
lemma MarkedSym.ofInput_apply {α : Type*} (a : α) :
    MarkedSym.ofInput a = MarkedSym.unmarked a := rfl

@[simp]
lemma MarkedSym.unmark_unmarked {α : Type*} (a : α) :
    (MarkedSym.unmarked a).unmark = a := rfl

@[simp]
lemma MarkedSym.unmark_marked {α : Type*} (a : α) :
    (MarkedSym.marked a).unmark = a := rfl

/-! ### Partial One-Way Deterministic Finite Automata -/

/-- A partial (possibly incomplete) one-way deterministic finite automaton (`1DFA` with
`#δ(q, σ) ≤ 1`, matching Section 2 of `arXiv:2309.02763`). -/
@[ext]
structure PartialDFA (α : Type*) (Q : Type*) where
  /-- Partial transition function `δ : Q × Σ → Option Q`. -/
  step : Q → α → Option Q
  /-- Initial state `q_I`. -/
  start : Q
  /-- Set of accepting states `F`. -/
  accept : Set Q

namespace PartialDFA

variable {α Q : Type*}

/-- Evaluate a `PartialDFA` from an optional state over a word. -/
def evalFrom (M : PartialDFA α Q) : Option Q → List α → Option Q
  | none, _ => none
  | some q, [] => some q
  | some q, a :: w => M.evalFrom (M.step q a) w

@[simp]
lemma evalFrom_none (M : PartialDFA α Q) (w : List α) : M.evalFrom none w = none := by
  cases w <;> rfl

@[simp]
lemma evalFrom_nil (M : PartialDFA α Q) (q : Q) : M.evalFrom (some q) [] = some q := by
  rfl

@[simp]
lemma evalFrom_cons (M : PartialDFA α Q) (q : Q) (a : α) (w : List α) :
    M.evalFrom (some q) (a :: w) = M.evalFrom (M.step q a) w := by
  rfl

/-- Multi-step evaluation distributes over word concatenation. -/
lemma evalFrom_append (M : PartialDFA α Q) (s : Option Q) (u v : List α) :
    M.evalFrom s (u ++ v) = M.evalFrom (M.evalFrom s u) v := by
  induction u generalizing s with
  | nil =>
    cases s <;> simp
  | cons a u ih =>
    cases s with
    | none => simp
    | some q => exact ih (M.step q a)

/-- Evaluate a `PartialDFA` starting from its initial state. -/
def eval (M : PartialDFA α Q) (w : List α) : Option Q :=
  M.evalFrom (some M.start) w

@[simp]
lemma eval_nil (M : PartialDFA α Q) : M.eval [] = some M.start := by
  rfl

/-- Evaluation on `u ++ v` factors through evaluation on `u`. -/
lemma eval_append (M : PartialDFA α Q) (u v : List α) :
    M.eval (u ++ v) = M.evalFrom (M.eval u) v := by
  exact M.evalFrom_append (some M.start) u v

/-- Language accepted by a `PartialDFA`. -/
def accepts (M : PartialDFA α Q) : Language α :=
  { w | ∃ q ∈ M.accept, M.eval w = some q }

/-- Membership characterization for `PartialDFA.accepts`. -/
lemma mem_accepts_iff (M : PartialDFA α Q) (w : List α) :
    w ∈ M.accepts ↔ ∃ q ∈ M.accept, M.eval w = some q := by
  rfl

/-- Convert a complete Mathlib `DFA` to a `PartialDFA` with the same state set. -/
def ofDFA (M : DFA α Q) : PartialDFA α Q where
  step q a := some (M.step q a)
  start := M.start
  accept := M.accept

/-- `evalFrom` on `ofDFA M` wraps `DFA.evalFrom` in `Option.some`. -/
lemma evalFrom_ofDFA (M : DFA α Q) (q : Q) (w : List α) :
    (ofDFA M).evalFrom (some q) w = some (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

/-- `PartialDFA.ofDFA` preserves the accepted language. -/
theorem accepts_ofDFA (M : DFA α Q) : (ofDFA M).accepts = M.accepts := by
  ext w
  rw [mem_accepts_iff, eval, evalFrom_ofDFA, DFA.mem_accepts, DFA.eval]
  simp [ofDFA]

/-- Convert a `PartialDFA` to a Mathlib `NFA` with the same state set and a single start state. -/
def toNFA (M : PartialDFA α Q) : NFA α Q where
  step q a := { q' | M.step q a = some q' }
  start := {M.start}
  accept := M.accept

/-- Evaluating `M.toNFA` from `{q}` yields `{q'}` iff `M.evalFrom (some q) w = some q'`. -/
lemma evalFrom_toNFA_singleton (M : PartialDFA α Q) (q : Q) (w : List α) :
    M.toNFA.evalFrom {q} w = { q' | M.evalFrom (some q) w = some q' } := by
  induction w generalizing q with
  | nil =>
    ext q'
    simp [eq_comm]
  | cons a w ih =>
    rw [NFA.evalFrom_cons, evalFrom_cons]
    cases h : M.step q a with
    | none =>
      have hstep : M.toNFA.stepSet {q} a = ∅ := by
        ext r
        simp [toNFA, h]
      rw [hstep, evalFrom_none]
      ext r
      constructor
      · intro hr
        rw [NFA.mem_evalFrom_iff_exists] at hr
        rcases hr with ⟨t, ht, _⟩
        exact False.elim ht
      · intro hr
        cases hr
    | some q1 =>
      have hstep : M.toNFA.stepSet {q} a = {q1} := by
        ext r
        simp [toNFA, h, eq_comm]
      rw [hstep]
      exact ih q1

/-- `PartialDFA.toNFA` preserves the accepted language. -/
theorem accepts_toNFA (M : PartialDFA α Q) : M.toNFA.accepts = M.accepts := by
  ext w
  rw [NFA.mem_accepts, mem_accepts_iff]
  change (∃ s ∈ M.accept, s ∈ M.toNFA.evalFrom {M.start} w) ↔ _
  rw [evalFrom_toNFA_singleton]
  rfl

/-- Complete a `PartialDFA` into a Mathlib `DFA` by adding one dead sink state `none`. -/
def toDFA (M : PartialDFA α Q) : DFA α (Option Q) where
  step
    | none, _ => none
    | some q, a => M.step q a
  start := some M.start
  accept := some '' M.accept

/-- `evalFrom` on `M.toDFA` agrees identically with `M.evalFrom`. -/
lemma evalFrom_toDFA (M : PartialDFA α Q) (s : Option Q) (w : List α) :
    M.toDFA.evalFrom s w = M.evalFrom s w := by
  induction w generalizing s with
  | nil =>
    cases s <;> simp
  | cons a w ih =>
    cases s with
    | none =>
      rw [DFA.evalFrom_cons, evalFrom_none]
      change M.toDFA.evalFrom none w = none
      rw [ih none, evalFrom_none]
    | some q =>
      rw [DFA.evalFrom_cons, evalFrom_cons]
      exact ih (M.step q a)

/-- `PartialDFA.toDFA` preserves the accepted language. -/
theorem accepts_toDFA (M : PartialDFA α Q) : M.toDFA.accepts = M.accepts := by
  ext w
  rw [DFA.mem_accepts, DFA.eval, evalFrom_toDFA, mem_accepts_iff]
  simp only [toDFA, Set.mem_image, eval]
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, h.symm⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, h.symm⟩

end PartialDFA

/-! ### Two-Way Finite Automata (`2NFA` / `2DFA`) -/

/-- An end-marked two-way nondeterministic finite automaton (`2NFA`), following Section 2
(`sec:prel`) of `arXiv:2309.02763`. On input `w`, cell `0` holds `⊳`, cells `1..|w|` hold `w`,
cell `|w|+1` holds `⊲`, the head starts at cell `1` in `start`, cannot move left past `⊳`, and
accepts upon moving right past `⊲` into a state in `accept`. -/
@[ext]
structure TwoWayNFA (Q : Type*) (α : Type*) where
  /-- Transition relation `δ : Q × (Σ ∪ {⊳, ⊲}) → 2^{Q × {-1, +1}}`. -/
  step : Q → TapeSym α → Set (Q × Dir)
  /-- Initial state `q_I`. -/
  start : Q
  /-- Set of final (accepting) states `F`. -/
  accept : Set Q

namespace TwoWayNFA

variable {Q α : Type*}

/-- A `TwoWayNFA` is deterministic (`2DFA`) when every `(q, σ)` has at most one transition. -/
def IsDeterministic (M : TwoWayNFA Q α) : Prop :=
  ∀ q s, (M.step q s).Subsingleton

/-- Characterization of `TwoWayNFA.IsDeterministic`. -/
lemma isDeterministic_iff (M : TwoWayNFA Q α) :
    M.IsDeterministic ↔ ∀ q s, (M.step q s).Subsingleton := by
  rfl

/-- A configuration `(q, i)` of a `TwoWayNFA` on input `w`, where `0` is `⊳`, `1..|w|` are input
cells, `|w|+1` is `⊲`, and `|w|+2` is the halted position past `⊲`. -/
@[ext]
structure Cfg (Q : Type*) {α : Type*} (w : List α) where
  /-- Current control state. -/
  state : Q
  /-- Current tape head position (`0`..`|w|+2`). -/
  pos : Fin (w.length + 3)

/-- Initial configuration `(q_I, 1)` of a `TwoWayNFA` on input `w`. -/
def initCfg (M : TwoWayNFA Q α) (w : List α) : Cfg Q w :=
  ⟨M.start, ⟨1, by omega⟩⟩

@[simp]
lemma initCfg_state (M : TwoWayNFA Q α) (w : List α) : (M.initCfg w).state = M.start := by
  rfl

@[simp]
lemma initCfg_pos (M : TwoWayNFA Q α) (w : List α) : (M.initCfg w).pos.val = 1 := by
  rfl

/-- Characterization of `TwoWayNFA.initCfg` as an explicit pair. -/
lemma initCfg_eq (M : TwoWayNFA Q α) (w : List α) :
    M.initCfg w = ⟨M.start, ⟨1, by omega⟩⟩ := by
  rfl

/-- Whether a configuration has exited past the right end-marker in a final state. -/
def IsAcceptingCfg (M : TwoWayNFA Q α) {w : List α} (c : Cfg Q w) : Prop :=
  c.pos.val = w.length + 2 ∧ c.state ∈ M.accept

/-- Characterization of `TwoWayNFA.IsAcceptingCfg`. -/
lemma isAcceptingCfg_iff (M : TwoWayNFA Q α) {w : List α} (c : Cfg Q w) :
    M.IsAcceptingCfg c ↔ c.pos.val = w.length + 2 ∧ c.state ∈ M.accept := by
  rfl

/-- Read the tape symbol at position `pos` on input `w` (`none` once halted past `⊲`). -/
def readTape (w : List α) (pos : Fin (w.length + 3)) : Option (TapeSym α) :=
  if h0 : pos.val = 0 then
    some .lend
  else if h1 : pos.val ≤ w.length then
    some (.sym w[pos.val - 1])
  else if h2 : pos.val = w.length + 1 then
    some .rend
  else
    none

/-- Single computation step of a `TwoWayNFA` on input `w`. -/
def Step (M : TwoWayNFA Q α) (w : List α) (c c' : Cfg Q w) : Prop :=
  if h0 : c.pos.val = 0 then
    (c'.state, Dir.right) ∈ M.step c.state .lend ∧ c'.pos.val = 1
  else if h1 : c.pos.val ≤ w.length then
    ∃ d, (c'.state, d) ∈ M.step c.state (.sym w[c.pos.val - 1]) ∧
      c'.pos.val = d.stepPos c.pos.val
  else if h2 : c.pos.val = w.length + 1 then
    ∃ d, (c'.state, d) ∈ M.step c.state .rend ∧
      c'.pos.val = d.stepPos c.pos.val
  else
    False

/-- Characterization of a `TwoWayNFA` step at the left end-marker `⊳`. -/
lemma step_lend_iff (M : TwoWayNFA Q α) {w : List α} {c c' : Cfg Q w} (h0 : c.pos.val = 0) :
    M.Step w c c' ↔ (c'.state, Dir.right) ∈ M.step c.state .lend ∧ c'.pos.val = 1 := by
  simp [Step, h0]

/-- Characterization of a `TwoWayNFA` step on an interior input cell. -/
lemma step_cell_iff (M : TwoWayNFA Q α) {w : List α} {c c' : Cfg Q w}
    (hpos : 1 ≤ c.pos.val) (hle : c.pos.val ≤ w.length) :
    M.Step w c c' ↔
      ∃ d, (c'.state, d) ∈ M.step c.state (.sym w[c.pos.val - 1]) ∧
        c'.pos.val = d.stepPos c.pos.val := by
  have h0 : c.pos.val ≠ 0 := by omega
  simp [Step, h0, hle]

/-- Characterization of a `TwoWayNFA` step at the right end-marker `⊲`. -/
lemma step_rend_iff (M : TwoWayNFA Q α) {w : List α} {c c' : Cfg Q w}
    (h : c.pos.val = w.length + 1) :
    M.Step w c c' ↔
      ∃ d, (c'.state, d) ∈ M.step c.state .rend ∧ c'.pos.val = d.stepPos c.pos.val := by
  simp [Step, h]

/-- No step is possible once a `TwoWayNFA` has passed the right end-marker. -/
lemma not_step_halted (M : TwoWayNFA Q α) {w : List α} {c c' : Cfg Q w}
    (h : c.pos.val = w.length + 2) : ¬ M.Step w c c' := by
  have h0 : c.pos.val ≠ 0 := by omega
  have h1 : ¬ c.pos.val ≤ w.length := by omega
  have h2 : c.pos.val ≠ w.length + 1 := by omega
  simp [Step, h0, h1, h2]

/-- Determinism of `TwoWayNFA.Step` for deterministic two-way automata. -/
lemma IsDeterministic.step_unique {M : TwoWayNFA Q α} (hdet : M.IsDeterministic)
    {w : List α} {c c₁ c₂ : Cfg Q w} (h₁ : M.Step w c c₁) (h₂ : M.Step w c c₂) :
    c₁ = c₂ := by
  by_cases h0 : c.pos.val = 0
  · rw [step_lend_iff M h0] at h₁ h₂
    have heq := hdet c.state .lend h₁.1 h₂.1
    ext
    · exact congrArg Prod.fst heq
    · exact h₁.2.trans h₂.2.symm
  · by_cases h1 : c.pos.val ≤ w.length
    · rw [step_cell_iff M (by omega) h1] at h₁ h₂
      rcases h₁ with ⟨d₁, htr₁, hp₁⟩
      rcases h₂ with ⟨d₂, htr₂, hp₂⟩
      have heq := hdet c.state (.sym w[c.pos.val - 1]) htr₁ htr₂
      have hd : d₁ = d₂ := congrArg Prod.snd heq
      ext
      · exact congrArg Prod.fst heq
      · rw [hp₁, hp₂, hd]
    · by_cases h2 : c.pos.val = w.length + 1
      · rw [step_rend_iff M h2] at h₁ h₂
        rcases h₁ with ⟨d₁, htr₁, hp₁⟩
        rcases h₂ with ⟨d₂, htr₂, hp₂⟩
        have heq := hdet c.state .rend htr₁ htr₂
        have hd : d₁ = d₂ := congrArg Prod.snd heq
        ext
        · exact congrArg Prod.fst heq
        · rw [hp₁, hp₂, hd]
      · exact False.elim (not_step_halted M (by omega) h₁)

/-- Reachability of configurations of a `TwoWayNFA` on input `w`. -/
def Reachable (M : TwoWayNFA Q α) (w : List α) (c : Cfg Q w) : Prop :=
  Relation.ReflTransGen (M.Step w) (M.initCfg w) c

/-- Characterization of `TwoWayNFA.Reachable`. -/
lemma reachable_iff (M : TwoWayNFA Q α) (w : List α) (c : Cfg Q w) :
    M.Reachable w c ↔ Relation.ReflTransGen (M.Step w) (M.initCfg w) c := by
  rfl

/-- Whether a `TwoWayNFA` accepts an input word `w`. -/
def Accepts (M : TwoWayNFA Q α) (w : List α) : Prop :=
  ∃ c, M.Reachable w c ∧ M.IsAcceptingCfg c

/-- Characterization of `TwoWayNFA.Accepts`. -/
lemma accepts_iff (M : TwoWayNFA Q α) (w : List α) :
    M.Accepts w ↔ ∃ c, M.Reachable w c ∧ M.IsAcceptingCfg c := by
  rfl

/-- The formal language accepted by a `TwoWayNFA`. -/
def language (M : TwoWayNFA Q α) : Language α :=
  { w | M.Accepts w }

/-- Membership characterization for `TwoWayNFA.language`. -/
lemma mem_language_iff (M : TwoWayNFA Q α) (w : List α) :
    w ∈ M.language ↔ M.Accepts w := by
  rfl

/-- Embed a single-start Mathlib `NFA` into a `TwoWayNFA` with the exact same state set. -/
def ofSingleStartNFA (N : NFA α Q) (q₀ : Q) : TwoWayNFA Q α where
  step q
    | .lend => ∅
    | .sym a => { p | p.1 ∈ N.step q a ∧ p.2 = Dir.right }
    | .rend => { p | p.1 = q ∧ q ∈ N.accept ∧ p.2 = Dir.right }
  start := q₀
  accept := N.accept

private lemma ofSingleStartNFA_step_pos_lt (N : NFA α Q) (q₀ : Q) (w : List α)
    {c₁ c₂ : Cfg Q w} (hs : (ofSingleStartNFA N q₀).Step w c₁ c₂) :
    c₁.pos.val < c₂.pos.val := by
  by_cases h0 : c₁.pos.val = 0
  · rw [step_lend_iff _ h0] at hs; simp [ofSingleStartNFA] at hs
  · by_cases h1 : c₁.pos.val ≤ w.length
    · rw [step_cell_iff _ (by omega) h1] at hs
      rcases hs with ⟨d, ⟨_, rfl⟩, hp⟩; simp at hp; omega
    · by_cases h2 : c₁.pos.val = w.length + 1
      · rw [step_rend_iff _ h2] at hs
        rcases hs with ⟨d, ⟨_, _, rfl⟩, hp⟩; simp at hp; omega
      · exact False.elim (not_step_halted _ (by omega) hs)

private lemma ofSingleStartNFA_step_pos_eq (N : NFA α Q) (q₀ : Q) (w : List α)
    {c₁ c₂ : Cfg Q w} (hs : (ofSingleStartNFA N q₀).Step w c₁ c₂) :
    c₂.pos.val = c₁.pos.val + 1 := by
  by_cases h0 : c₁.pos.val = 0
  · rw [step_lend_iff _ h0] at hs; simp [ofSingleStartNFA] at hs
  · by_cases h1 : c₁.pos.val ≤ w.length
    · rw [step_cell_iff _ (by omega) h1] at hs
      rcases hs with ⟨d, ⟨_, rfl⟩, hp⟩; exact hp
    · by_cases h2 : c₁.pos.val = w.length + 1
      · rw [step_rend_iff _ h2] at hs
        rcases hs with ⟨d, ⟨_, _, rfl⟩, hp⟩; exact hp
      · exact False.elim (not_step_halted _ (by omega) hs)

private lemma ofSingleStartNFA_reach_prefix (N : NFA α Q) (q₀ : Q) (w : List α) :
    ∀ k (hk : k ≤ w.length) (q : Q),
      Relation.ReflTransGen ((ofSingleStartNFA N q₀).Step w)
        ((ofSingleStartNFA N q₀).initCfg w) ⟨q, ⟨k + 1, by omega⟩⟩ ↔
      q ∈ N.evalFrom {q₀} (w.take k) := by
  intro k
  induction k with
  | zero =>
    intro _ q
    simp only [Nat.zero_add, List.take_zero, NFA.evalFrom_nil, Set.mem_singleton_iff]
    constructor
    · intro hr
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hstep hrest =>
        have hmono : ∀ a b, Relation.ReflTransGen ((ofSingleStartNFA N q₀).Step w) a b →
            a.pos.val ≤ b.pos.val := by
          intro a b hr'
          induction hr' with
          | refl => exact le_rfl
          | tail _ hs ih =>
            exact le_trans ih (Nat.le_of_lt (ofSingleStartNFA_step_pos_lt N q₀ w hs))
        have h1 := ofSingleStartNFA_step_pos_lt N q₀ w hstep
        have h2 := hmono _ _ hrest
        simp [initCfg] at h1 h2
        omega
    · rintro rfl
      exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro hk q
    have htake : w.take (k + 1) = w.take k ++ [w[k]] := List.take_succ_eq_append_getElem (by omega)
    rw [htake, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
    constructor
    · intro hr
      rcases Relation.ReflTransGen.cases_tail hr with heq | ⟨c_prev, hpre, hstep⟩
      · have hp := congrArg (fun c => c.pos.val) heq
        simp [initCfg] at hp
      · have hpos_step := ofSingleStartNFA_step_pos_eq N q₀ w hstep
        have hc_prev : c_prev = ⟨c_prev.state, ⟨k + 1, by omega⟩⟩ := by
          ext
          · rfl
          · simp only at hpos_step ⊢; omega
        rw [hc_prev] at hpre hstep
        rw [step_cell_iff _ (by simp) (by simp; omega)] at hstep
        rcases hstep with ⟨d, ⟨htr, rfl⟩, -⟩
        exact ⟨c_prev.state, (ih (by omega) c_prev.state).mp hpre, by simpa using htr⟩
    · rintro ⟨p, hp, htr⟩
      have hpre := (ih (by omega) p).mpr hp
      refine Relation.ReflTransGen.tail hpre ?_
      rw [step_cell_iff _ (by simp) (by simp; omega)]
      refine ⟨Dir.right, ⟨by simpa [ofSingleStartNFA] using htr, rfl⟩, by simp⟩

/-- A single-start `NFA` embeds into a `TwoWayNFA` on the same state set with the same language. -/
theorem language_ofSingleStartNFA (N : NFA α Q) (q₀ : Q) (hstart : N.start = {q₀}) :
    (ofSingleStartNFA N q₀).language = N.accepts := by
  ext w
  rw [mem_language_iff, Accepts, NFA.mem_accepts]
  change (∃ c, _) ↔ ∃ s ∈ N.accept, s ∈ N.evalFrom N.start w
  rw [hstart]
  constructor
  · rintro ⟨c, hreach, hpos, hacc⟩
    rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨c_prev, hpre, hstep⟩
    · have hp := congrArg (fun x => x.pos.val) heq
      simp [initCfg] at hp
      omega
    · have hprev_pos := ofSingleStartNFA_step_pos_eq N q₀ w hstep
      have hc_prev : c_prev = ⟨c_prev.state, ⟨w.length + 1, by omega⟩⟩ := by
        ext
        · rfl
        · dsimp; omega
      rw [hc_prev] at hpre hstep
      rw [step_rend_iff _ (by simp)] at hstep
      rcases hstep with ⟨d, ⟨_, hacc', _⟩, -⟩
      have hmem_eval := (ofSingleStartNFA_reach_prefix N q₀ w w.length le_rfl c_prev.state).mp hpre
      rw [List.take_length] at hmem_eval
      exact ⟨c_prev.state, hacc', hmem_eval⟩
  · rintro ⟨q, hacc, hmem⟩
    have hpre :
        Relation.ReflTransGen ((ofSingleStartNFA N q₀).Step w)
          ((ofSingleStartNFA N q₀).initCfg w) ⟨q, ⟨w.length + 1, by omega⟩⟩ := by
      have h := (ofSingleStartNFA_reach_prefix N q₀ w w.length le_rfl q).mpr
      rw [List.take_length] at h
      exact h hmem
    refine ⟨⟨q, ⟨w.length + 2, by omega⟩⟩, Relation.ReflTransGen.tail hpre ?_, rfl, hacc⟩
    rw [step_rend_iff _ (by simp)]
    exact ⟨Dir.right, ⟨rfl, hacc, rfl⟩, by simp⟩

end TwoWayNFA

/-! ### `1`-Limited Automata (`1-LA`), Once-Marking (`OM-1-LA`), and Always-Marking (`AM-1-LA`) -/

/-- A `1`-limited automaton (`1-LA`), following Section 2 (`sec:prel`) of `arXiv:2309.02763`.
Here `Γ` is the writable work alphabet (excluding `⊳, ⊲`), with `ofInput : α ↪ Γ` embedding the
input alphabet `α` into `Γ`. The full tape alphabet is `TapeSym Γ`, and each input tape cell may
only be modified during its first visit, after which it is frozen. -/
@[ext]
structure OneLimitedAutomaton (Q : Type*) (α : Type*) (Γ : Type*) where
  /-- Embedding of input symbols `α` into the writable work alphabet `Γ`. -/
  ofInput : α ↪ Γ
  /-- Transition function `δ : Q × (Γ ∪ {⊳, ⊲}) → 2^{Q × Γ × {-1, +1}}`. -/
  step : Q → TapeSym Γ → Set (Q × Γ × Dir)
  /-- Initial state `q_I`. -/
  start : Q
  /-- Set of final (accepting) states `F`. -/
  accept : Set Q

namespace OneLimitedAutomaton

variable {Q α Γ : Type*}

/-- A `1-LA` is deterministic (`D-1-LA`) whenever `#δ(q, σ) ≤ 1` for every `(q, σ)`. -/
def IsDeterministic (M : OneLimitedAutomaton Q α Γ) : Prop :=
  ∀ q s, (M.step q s).Subsingleton

/-- Characterization of `OneLimitedAutomaton.IsDeterministic`. -/
lemma isDeterministic_iff (M : OneLimitedAutomaton Q α Γ) :
    M.IsDeterministic ↔ ∀ q s, (M.step q s).Subsingleton := by
  rfl

/-- A configuration of a `1-LA` on input `w`: control state, head position (`0` is `⊳`, `1..|w|`
are input cells, `|w|+1` is `⊲`, `|w|+2` is halted past `⊲`), current tape contents, and which
input cells have already been visited (frozen). -/
@[ext]
structure Cfg (Q : Type*) (Γ : Type*) {α : Type*} (w : List α) where
  /-- Current control state. -/
  state : Q
  /-- Current head position. -/
  pos : Fin (w.length + 3)
  /-- Current symbols written in input cells `1..|w|`. -/
  tape : Fin w.length → Γ
  /-- Whether each input cell has been visited (and hence frozen). -/
  visited : Fin w.length → Bool

/-- Initial configuration of a `1-LA` on input `w`: state `q_I`, head on cell `1`, tape storing
`w` via `ofInput`, no cell visited yet. -/
def initCfg (M : OneLimitedAutomaton Q α Γ) (w : List α) : Cfg Q Γ w where
  state := M.start
  pos := ⟨1, by omega⟩
  tape := fun i => M.ofInput w[i]
  visited := fun _ => false

@[simp]
lemma initCfg_state (M : OneLimitedAutomaton Q α Γ) (w : List α) :
    (M.initCfg w).state = M.start := by
  rfl

@[simp]
lemma initCfg_pos (M : OneLimitedAutomaton Q α Γ) (w : List α) :
    (M.initCfg w).pos.val = 1 := by
  rfl

@[simp]
lemma initCfg_tape (M : OneLimitedAutomaton Q α Γ) (w : List α) (i : Fin w.length) :
    (M.initCfg w).tape i = M.ofInput w[i] := by
  rfl

@[simp]
lemma initCfg_visited (M : OneLimitedAutomaton Q α Γ) (w : List α) (i : Fin w.length) :
    (M.initCfg w).visited i = false := by
  rfl

/-- Accepting configuration: head has passed the right end-marker in a final state. -/
def IsAcceptingCfg (M : OneLimitedAutomaton Q α Γ) {w : List α} (c : Cfg Q Γ w) : Prop :=
  c.pos.val = w.length + 2 ∧ c.state ∈ M.accept

/-- Characterization of `OneLimitedAutomaton.IsAcceptingCfg`. -/
lemma isAcceptingCfg_iff (M : OneLimitedAutomaton Q α Γ) {w : List α} (c : Cfg Q Γ w) :
    M.IsAcceptingCfg c ↔ c.pos.val = w.length + 2 ∧ c.state ∈ M.accept := by
  rfl

/-- Read the tape symbol at the current head position (`none` once halted past `⊲`). -/
def readSym {w : List α} (c : Cfg Q Γ w) : Option (TapeSym Γ) :=
  if h0 : c.pos.val = 0 then
    some .lend
  else if h1 : c.pos.val ≤ w.length then
    some (.sym (c.tape ⟨c.pos.val - 1, by omega⟩))
  else if h2 : c.pos.val = w.length + 1 then
    some .rend
  else
    none

/-- Single computation step of a `1-LA` on input `w`. Replacing symbols modifies a cell only on
its first visit (`visited i = false`); end-markers and previously visited cells remain unchanged. -/
def Step (M : OneLimitedAutomaton Q α Γ) (w : List α) (c c' : Cfg Q Γ w) : Prop :=
  if h0 : c.pos.val = 0 then
    ∃ γ', (c'.state, γ', Dir.right) ∈ M.step c.state .lend ∧
      c'.pos.val = 1 ∧ c'.tape = c.tape ∧ c'.visited = c.visited
  else if h1 : c.pos.val ≤ w.length then
    let i : Fin w.length := ⟨c.pos.val - 1, by omega⟩
    ∃ γ' d, (c'.state, γ', d) ∈ M.step c.state (.sym (c.tape i)) ∧
      c'.pos.val = d.stepPos c.pos.val ∧
      c'.tape = (if c.visited i then c.tape else Function.update c.tape i γ') ∧
      c'.visited = Function.update c.visited i true
  else if h2 : c.pos.val = w.length + 1 then
    ∃ γ' d, (c'.state, γ', d) ∈ M.step c.state .rend ∧
      c'.pos.val = d.stepPos c.pos.val ∧ c'.tape = c.tape ∧ c'.visited = c.visited
  else
    False

/-- Characterization of a `1-LA` step at the left end-marker `⊳`. -/
lemma step_lend_iff (M : OneLimitedAutomaton Q α Γ) {w : List α} {c c' : Cfg Q Γ w}
    (h0 : c.pos.val = 0) :
    M.Step w c c' ↔
      ∃ γ', (c'.state, γ', Dir.right) ∈ M.step c.state .lend ∧
        c'.pos.val = 1 ∧ c'.tape = c.tape ∧ c'.visited = c.visited := by
  simp [Step, h0]

/-- Characterization of a `1-LA` step on an interior input cell. -/
lemma step_cell_iff (M : OneLimitedAutomaton Q α Γ) {w : List α} {c c' : Cfg Q Γ w}
    (hpos : 1 ≤ c.pos.val) (hle : c.pos.val ≤ w.length) :
    M.Step w c c' ↔
      let i : Fin w.length := ⟨c.pos.val - 1, by omega⟩
      ∃ γ' d, (c'.state, γ', d) ∈ M.step c.state (.sym (c.tape i)) ∧
        c'.pos.val = d.stepPos c.pos.val ∧
        c'.tape = (if c.visited i then c.tape else Function.update c.tape i γ') ∧
        c'.visited = Function.update c.visited i true := by
  have h0 : c.pos.val ≠ 0 := by omega
  simp [Step, h0, hle]

/-- Characterization of a `1-LA` step at the right end-marker `⊲`. -/
lemma step_rend_iff (M : OneLimitedAutomaton Q α Γ) {w : List α} {c c' : Cfg Q Γ w}
    (h : c.pos.val = w.length + 1) :
    M.Step w c c' ↔
      ∃ γ' d, (c'.state, γ', d) ∈ M.step c.state .rend ∧
        c'.pos.val = d.stepPos c.pos.val ∧ c'.tape = c.tape ∧ c'.visited = c.visited := by
  simp [Step, h]

/-- No step is possible once a `1-LA` has passed the right end-marker. -/
lemma not_step_halted (M : OneLimitedAutomaton Q α Γ) {w : List α} {c c' : Cfg Q Γ w}
    (h : c.pos.val = w.length + 2) : ¬ M.Step w c c' := by
  have h0 : c.pos.val ≠ 0 := by omega
  have h1 : ¬ c.pos.val ≤ w.length := by omega
  have h2 : c.pos.val ≠ w.length + 1 := by omega
  simp [Step, h0, h1, h2]

/-- Determinism of `OneLimitedAutomaton.Step` for deterministic `1`-limited automata. -/
lemma IsDeterministic.step_unique {M : OneLimitedAutomaton Q α Γ} (hdet : M.IsDeterministic)
    {w : List α} {c c₁ c₂ : Cfg Q Γ w} (h₁ : M.Step w c c₁) (h₂ : M.Step w c c₂) :
    c₁ = c₂ := by
  by_cases h0 : c.pos.val = 0
  · rw [step_lend_iff M h0] at h₁ h₂
    rcases h₁ with ⟨γ₁, htr₁, hp₁, ht₁, hv₁⟩
    rcases h₂ with ⟨γ₂, htr₂, hp₂, ht₂, hv₂⟩
    have heq := hdet c.state .lend htr₁ htr₂
    ext
    · exact congrArg Prod.fst heq
    · exact hp₁.trans hp₂.symm
    · exact congrFun (ht₁.trans ht₂.symm) _
    · exact congrFun (hv₁.trans hv₂.symm) _
  · by_cases h1 : c.pos.val ≤ w.length
    · rw [step_cell_iff M (by omega) h1] at h₁ h₂
      rcases h₁ with ⟨γ₁, d₁, htr₁, hp₁, ht₁, hv₁⟩
      rcases h₂ with ⟨γ₂, d₂, htr₂, hp₂, ht₂, hv₂⟩
      have heq := hdet c.state (.sym (c.tape ⟨c.pos.val - 1, by omega⟩)) htr₁ htr₂
      have hst : c₁.state = c₂.state := congrArg Prod.fst heq
      have hγ : γ₁ = γ₂ := congrArg (fun x => x.2.1) heq
      have hd : d₁ = d₂ := congrArg (fun x => x.2.2) heq
      ext
      · exact hst
      · rw [hp₁, hp₂, hd]
      · rw [ht₁, ht₂]
        subst hγ
        rfl
      · rw [hv₁, hv₂]
    · by_cases h2 : c.pos.val = w.length + 1
      · rw [step_rend_iff M h2] at h₁ h₂
        rcases h₁ with ⟨γ₁, d₁, htr₁, hp₁, ht₁, hv₁⟩
        rcases h₂ with ⟨γ₂, d₂, htr₂, hp₂, ht₂, hv₂⟩
        have heq := hdet c.state .rend htr₁ htr₂
        have hd : d₁ = d₂ := congrArg (fun x => x.2.2) heq
        ext
        · exact congrArg Prod.fst heq
        · rw [hp₁, hp₂, hd]
        · exact congrFun (ht₁.trans ht₂.symm) _
        · exact congrFun (hv₁.trans hv₂.symm) _
      · exact False.elim (not_step_halted M (by omega) h₁)

/-- Reachability of configurations of a `1-LA` on input `w`. -/
def Reachable (M : OneLimitedAutomaton Q α Γ) (w : List α) (c : Cfg Q Γ w) : Prop :=
  Relation.ReflTransGen (M.Step w) (M.initCfg w) c

/-- Characterization of `OneLimitedAutomaton.Reachable`. -/
lemma reachable_iff (M : OneLimitedAutomaton Q α Γ) (w : List α) (c : Cfg Q Γ w) :
    M.Reachable w c ↔ Relation.ReflTransGen (M.Step w) (M.initCfg w) c := by
  rfl

/-- Whether a `1-LA` accepts an input word `w`. -/
def Accepts (M : OneLimitedAutomaton Q α Γ) (w : List α) : Prop :=
  ∃ c, M.Reachable w c ∧ M.IsAcceptingCfg c

/-- Characterization of `OneLimitedAutomaton.Accepts`. -/
lemma accepts_iff (M : OneLimitedAutomaton Q α Γ) (w : List α) :
    M.Accepts w ↔ ∃ c, M.Reachable w c ∧ M.IsAcceptingCfg c := by
  rfl

/-- The formal language accepted by a `1-LA`. -/
def language (M : OneLimitedAutomaton Q α Γ) : Language α :=
  { w | M.Accepts w }

/-- Membership characterization for `OneLimitedAutomaton.language`. -/
lemma mem_language_iff (M : OneLimitedAutomaton Q α Γ) (w : List α) :
    w ∈ M.language ↔ M.Accepts w := by
  rfl

/-- In any single step of a `1-LA`, already-visited cells remain visited and unchanged. -/
lemma step_visited_mono (M : OneLimitedAutomaton Q α Γ) {w : List α} {c c' : Cfg Q Γ w}
    (h : M.Step w c c') {i : Fin w.length} (hv : c.visited i = true) :
    c'.visited i = true ∧ c'.tape i = c.tape i := by
  by_cases h0 : c.pos.val = 0
  · rw [step_lend_iff M h0] at h
    rcases h with ⟨_, _, _, ht, hv'⟩
    rw [ht, hv']; exact ⟨hv, rfl⟩
  · by_cases h1 : c.pos.val ≤ w.length
    · rw [step_cell_iff M (by omega) h1] at h
      rcases h with ⟨γ', d, _, _, ht, hv'⟩
      by_cases hi : i = ⟨c.pos.val - 1, by omega⟩
      · subst hi
        rw [ht, hv', hv]
        simp
      · rw [ht, hv']
        split_ifs
        · simp [Function.update_of_ne hi, hv]
        · simp [Function.update_of_ne hi, hv]
    · by_cases h2 : c.pos.val = w.length + 1
      · rw [step_rend_iff M h2] at h
        rcases h with ⟨_, _, _, _, ht, hv'⟩
        rw [ht, hv']; exact ⟨hv, rfl⟩
      · exact False.elim (not_step_halted M (by omega) h)

/-- An unvisited cell still holds its original input symbol in any reachable configuration. -/
lemma tape_eq_of_not_visited (M : OneLimitedAutomaton Q α Γ) {w : List α} {c : Cfg Q Γ w}
    (hr : M.Reachable w c) {i : Fin w.length} (hv : c.visited i = false) :
    c.tape i = M.ofInput w[i] := by
  induction hr with
  | refl => rfl
  | tail hpre hstep ih =>
    rename_i c₁ c₂
    by_cases hv₁ : c₁.visited i = true
    · have := (M.step_visited_mono hstep hv₁).1
      rw [this] at hv
      exact absurd hv (by decide)
    · have hv₁' : c₁.visited i = false := Bool.eq_false_iff.mpr hv₁
      have hsame : c₂.tape i = c₁.tape i := by
        by_cases h0 : c₁.pos.val = 0
        · rw [step_lend_iff M h0] at hstep
          rcases hstep with ⟨_, _, _, ht, _⟩; rw [ht]
        · by_cases h1 : c₁.pos.val ≤ w.length
          · rw [step_cell_iff M (by omega) h1] at hstep
            rcases hstep with ⟨γ', d, _, _, ht, hv'⟩
            have hne : i ≠ ⟨c₁.pos.val - 1, by omega⟩ := by
              intro heq
              rw [hv', heq, Function.update_self] at hv
              exact absurd hv (by decide)
            rw [ht]
            split_ifs
            · rfl
            · exact Function.update_of_ne hne _ _
          · by_cases h2 : c₁.pos.val = w.length + 1
            · rw [step_rend_iff M h2] at hstep
              rcases hstep with ⟨_, _, _, _, ht, _⟩; rw [ht]
            · exact False.elim (not_step_halted M (by omega) hstep)
      exact hsame.trans (ih hv₁')

/-- Along any reachable configuration, the set of visited cells is a prefix `{0, ..., r - 1}`
containing every cell strictly to the left of the current head position. -/
lemma visited_prefix_invariant (M : OneLimitedAutomaton Q α Γ) {w : List α} {c : Cfg Q Γ w}
    (hr : M.Reachable w c) :
    (∀ i : Fin w.length, i.val + 1 < c.pos.val → c.visited i = true) ∧
    (∀ i j : Fin w.length, i.val < j.val → c.visited j = true → c.visited i = true) := by
  induction hr with
  | refl =>
    constructor
    · intro i hi; simp [initCfg] at hi
    · intro i j _ hj; simp [initCfg] at hj
  | tail hpre hstep ih =>
    rename_i c₁ c₂
    rcases ih with ⟨hleft, hdown⟩
    by_cases h0 : c₁.pos.val = 0
    · rw [step_lend_iff M h0] at hstep
      rcases hstep with ⟨_, _, hp, _, hv⟩
      rw [hv]
      refine ⟨fun i hi => by omega, hdown⟩
    · by_cases h1 : c₁.pos.val ≤ w.length
      · rw [step_cell_iff M (by omega) h1] at hstep
        rcases hstep with ⟨γ', d, _, hp, _, hv⟩
        let k : Fin w.length := ⟨c₁.pos.val - 1, by omega⟩
        have hstep_le : c₂.pos.val ≤ c₁.pos.val + 1 := by
          cases d <;> simp at hp <;> omega
        constructor
        · intro i hi
          rw [hv]
          by_cases hik : i = k
          · rw [hik, Function.update_self]
          · rw [Function.update_of_ne hik]
            exact hleft i (by
              have : i.val ≠ c₁.pos.val - 1 := fun h => hik (Fin.ext h)
              omega)
        · intro i j hij hj
          rw [hv] at hj ⊢
          by_cases hjk : j = k
          · subst hjk
            have hi_ne : i ≠ k := Fin.ne_of_lt hij
            rw [Function.update_of_ne hi_ne]
            exact hleft i (by simp [k] at hij; omega)
          · rw [Function.update_of_ne hjk] at hj
            by_cases hik : i = k
            · rw [hik, Function.update_self]
            · rw [Function.update_of_ne hik]
              exact hdown i j hij hj
      · by_cases h2 : c₁.pos.val = w.length + 1
        · rw [step_rend_iff M h2] at hstep
          rcases hstep with ⟨_, d, _, hp, _, hv⟩
          rw [hv]
          refine ⟨fun i _ => hleft i (by omega), hdown⟩
        · exact False.elim (not_step_halted M (by omega) hstep)

/-- A `1-LA` is *sweeping* if the head changes direction only at the end-markers `⊳` and `⊲`. -/
def IsSweeping (M : OneLimitedAutomaton Q α Γ) : Prop :=
  ∀ (w : List α) (c₀ c₁ c₂ : Cfg Q Γ w),
    M.Reachable w c₀ → M.Step w c₀ c₁ → M.Step w c₁ c₂ →
    1 ≤ c₁.pos.val → c₁.pos.val ≤ w.length →
    (c₁.pos.val < c₂.pos.val ↔ c₀.pos.val < c₁.pos.val)

/-- Characterization of `OneLimitedAutomaton.IsSweeping`. -/
lemma isSweeping_iff (M : OneLimitedAutomaton Q α Γ) :
    M.IsSweeping ↔
      ∀ (w : List α) (c₀ c₁ c₂ : Cfg Q Γ w),
        M.Reachable w c₀ → M.Step w c₀ c₁ → M.Step w c₁ c₂ →
        1 ≤ c₁.pos.val → c₁.pos.val ≤ w.length →
        (c₁.pos.val < c₂.pos.val ↔ c₀.pos.val < c₁.pos.val) := by
  rfl

/-- A `1-LA` uses nondeterministic transitions only in the first visit to tape cells. -/
def IsDetAfterFirstVisit (M : OneLimitedAutomaton Q α Γ) : Prop :=
  ∀ (w : List α) (c : Cfg Q Γ w), M.Reachable w c →
    (c.pos.val = 0 → (M.step c.state .lend).Subsingleton) ∧
    (∀ (h1 : 1 ≤ c.pos.val) (h2 : c.pos.val ≤ w.length),
      c.visited ⟨c.pos.val - 1, by omega⟩ = true →
      (M.step c.state (.sym (c.tape ⟨c.pos.val - 1, by omega⟩))).Subsingleton) ∧
    (c.pos.val = w.length + 1 → (M.step c.state .rend).Subsingleton)

/-- Characterization of `OneLimitedAutomaton.IsDetAfterFirstVisit`. -/
lemma isDetAfterFirstVisit_iff (M : OneLimitedAutomaton Q α Γ) :
    M.IsDetAfterFirstVisit ↔
      ∀ (w : List α) (c : Cfg Q Γ w), M.Reachable w c →
        (c.pos.val = 0 → (M.step c.state .lend).Subsingleton) ∧
        (∀ (h1 : 1 ≤ c.pos.val) (h2 : c.pos.val ≤ w.length),
          c.visited ⟨c.pos.val - 1, by omega⟩ = true →
          (M.step c.state (.sym (c.tape ⟨c.pos.val - 1, by omega⟩))).Subsingleton) ∧
        (c.pos.val = w.length + 1 → (M.step c.state .rend).Subsingleton) := by
  rfl

/-- A `1-LA` uses nondeterministic transitions only during its first traversal of the tape
(before reaching the right end-marker `⊲` for the first time). -/
def IsDetAfterFirstSweep (M : OneLimitedAutomaton Q α Γ) : Prop :=
  ∀ (w : List α) (c₁ c₂ : Cfg Q Γ w),
    M.Reachable w c₁ → c₁.pos.val = w.length + 1 →
    Relation.ReflTransGen (M.Step w) c₁ c₂ →
    ∀ c₃ c₄, M.Step w c₂ c₃ → M.Step w c₂ c₄ → c₃ = c₄

/-- Characterization of `OneLimitedAutomaton.IsDetAfterFirstSweep`. -/
lemma isDetAfterFirstSweep_iff (M : OneLimitedAutomaton Q α Γ) :
    M.IsDetAfterFirstSweep ↔
      ∀ (w : List α) (c₁ c₂ : Cfg Q Γ w),
        M.Reachable w c₁ → c₁.pos.val = w.length + 1 →
        Relation.ReflTransGen (M.Step w) c₁ c₂ →
        ∀ c₃ c₄, M.Step w c₂ c₃ → M.Step w c₂ c₄ → c₃ = c₄ := by
  rfl

/-- Set of input tape cells whose content in `c` differs from the original input `w`. -/
def modifiedCells (M : OneLimitedAutomaton Q α Γ) {w : List α} (c : Cfg Q Γ w) :
    Set (Fin w.length) :=
  { i | c.tape i ≠ M.ofInput w[i] }

/-- A `1-LA` over `MarkedSym α` is *once marking* (`OM-1-LA`, Definition 1 `def:once-marking`
of `arXiv:2309.02763`) if in every computation each tape cell either keeps its input symbol `σ`
or is replaced by `σ•`, and at most one tape cell is ever marked. -/
def IsOnceMarking (M : OneLimitedAutomaton Q α (MarkedSym α)) : Prop :=
  M.ofInput = MarkedSym.ofInput ∧
  ∀ (w : List α) (c : Cfg Q (MarkedSym α) w), M.Reachable w c →
    (∀ i : Fin w.length, c.tape i = .unmarked w[i] ∨ c.tape i = .marked w[i]) ∧
    { i : Fin w.length | c.tape i = .marked w[i] }.Subsingleton

/-- Characterization of `OneLimitedAutomaton.IsOnceMarking`. -/
lemma isOnceMarking_iff (M : OneLimitedAutomaton Q α (MarkedSym α)) :
    M.IsOnceMarking ↔
      M.ofInput = MarkedSym.ofInput ∧
      ∀ (w : List α) (c : Cfg Q (MarkedSym α) w), M.Reachable w c →
        (∀ i : Fin w.length, c.tape i = .unmarked w[i] ∨ c.tape i = .marked w[i]) ∧
        { i : Fin w.length | c.tape i = .marked w[i] }.Subsingleton := by
  rfl

/-- Every accepting computation of `M` marks a unique tape cell while leaving all remaining cells
unchanged (cf. Theorem 1 `th:Kn` and Definition 1 `def:once-marking`). -/
def MarksUniqueCellOnAccept (M : OneLimitedAutomaton Q α (MarkedSym α)) : Prop :=
  ∀ (w : List α) (c : Cfg Q (MarkedSym α) w), M.Reachable w c → M.IsAcceptingCfg c →
    (∃! i : Fin w.length, c.tape i = .marked w[i]) ∧
    (∀ i : Fin w.length, c.tape i = .unmarked w[i] ∨ c.tape i = .marked w[i])

/-- Characterization of `OneLimitedAutomaton.MarksUniqueCellOnAccept`. -/
lemma marksUniqueCellOnAccept_iff (M : OneLimitedAutomaton Q α (MarkedSym α)) :
    M.MarksUniqueCellOnAccept ↔
      ∀ (w : List α) (c : Cfg Q (MarkedSym α) w), M.Reachable w c → M.IsAcceptingCfg c →
        (∃! i : Fin w.length, c.tape i = .marked w[i]) ∧
        (∀ i : Fin w.length, c.tape i = .unmarked w[i] ∨ c.tape i = .marked w[i]) := by
  rfl

/-- Clean-marking condition for a `1-LA` over `MarkedSym α`: before any cell has been marked,
a marking transition `σ ↦ σ•` is never executed on an already-visited (frozen) cell. -/
def NoFrozenMarkBeforeMark (M : OneLimitedAutomaton Q α (MarkedSym α)) : Prop :=
  ∀ (w : List α) (c : Cfg Q (MarkedSym α) w), M.Reachable w c →
    (∀ j : Fin w.length, c.tape j = .unmarked w[j]) →
    ∀ (h1 : 1 ≤ c.pos.val) (h2 : c.pos.val ≤ w.length) (q' : Q) (d : Dir),
      (q', .marked w[c.pos.val - 1], d) ∈ M.step c.state (.sym (.unmarked w[c.pos.val - 1])) →
      c.visited ⟨c.pos.val - 1, by omega⟩ = false

/-- Characterization of `OneLimitedAutomaton.NoFrozenMarkBeforeMark`. -/
lemma noFrozenMarkBeforeMark_iff (M : OneLimitedAutomaton Q α (MarkedSym α)) :
    M.NoFrozenMarkBeforeMark ↔
      ∀ (w : List α) (c : Cfg Q (MarkedSym α) w), M.Reachable w c →
        (∀ j : Fin w.length, c.tape j = .unmarked w[j]) →
        ∀ (h1 : 1 ≤ c.pos.val) (h2 : c.pos.val ≤ w.length) (q' : Q) (d : Dir),
          (q', .marked w[c.pos.val - 1], d) ∈ M.step c.state (.sym (.unmarked w[c.pos.val - 1])) →
          c.visited ⟨c.pos.val - 1, by omega⟩ = false := by
  rfl

/-- A `1-LA` over `MarkedSym α` is *always marking* (`AM-1-LA`, Definition 2 `def:always-marking`
of `arXiv:2309.02763`) if every transition on an unmarked input symbol `σ` replaces it with
its marked version `σ•`. -/
def IsAlwaysMarking (M : OneLimitedAutomaton Q α (MarkedSym α)) : Prop :=
  M.ofInput = MarkedSym.ofInput ∧
  ∀ (q : Q) (a : α) (q' : Q) (γ' : MarkedSym α) (d : Dir),
    (q', γ', d) ∈ M.step q (.sym (.unmarked a)) → γ' = .marked a

/-- Characterization of `OneLimitedAutomaton.IsAlwaysMarking`. -/
lemma isAlwaysMarking_iff (M : OneLimitedAutomaton Q α (MarkedSym α)) :
    M.IsAlwaysMarking ↔
      M.ofInput = MarkedSym.ofInput ∧
      ∀ (q : Q) (a : α) (q' : Q) (γ' : MarkedSym α) (d : Dir),
        (q', γ', d) ∈ M.step q (.sym (.unmarked a)) → γ' = .marked a := by
  rfl

/-- An always-marking `1-LA` embeds input symbols via `MarkedSym.ofInput`. -/
lemma IsAlwaysMarking.ofInput_eq {M : OneLimitedAutomaton Q α (MarkedSym α)}
    (ham : M.IsAlwaysMarking) : M.ofInput = MarkedSym.ofInput :=
  ham.1

/-- Every transition of an always-marking `1-LA` on an unmarked input symbol marks it. -/
lemma IsAlwaysMarking.step_unmarked {M : OneLimitedAutomaton Q α (MarkedSym α)}
    (ham : M.IsAlwaysMarking) {q : Q} {a : α} {q' : Q} {γ' : MarkedSym α} {d : Dir}
    (h : (q', γ', d) ∈ M.step q (.sym (.unmarked a))) : γ' = .marked a :=
  ham.2 q a q' γ' d h

/-- In every reachable configuration of an always-marking `1-LA`, a cell holds `σ•` if and only
if it has been visited, and `σ` otherwise. -/
lemma IsAlwaysMarking.tape_eq_visited {M : OneLimitedAutomaton Q α (MarkedSym α)}
    (ham : M.IsAlwaysMarking) {w : List α} {c : Cfg Q (MarkedSym α) w}
    (hr : M.Reachable w c) (i : Fin w.length) :
    c.tape i = if c.visited i then .marked w[i] else .unmarked w[i] := by
  induction hr with
  | refl =>
    simp [initCfg, ham.1]
  | tail hpre hstep ih =>
    rename_i c₁ c₂
    by_cases h0 : c₁.pos.val = 0
    · rw [step_lend_iff M h0] at hstep
      rcases hstep with ⟨_, _, _, ht, hv⟩
      rw [ht, hv]; exact ih
    · by_cases h1 : c₁.pos.val ≤ w.length
      · rw [step_cell_iff M (by omega) h1] at hstep
        rcases hstep with ⟨γ', d, htr, _, ht, hv⟩
        set k : Fin w.length := ⟨c₁.pos.val - 1, by omega⟩
        by_cases hik : i = k
        · rw [ht, hv, hik, Function.update_self]
          simp only [ite_true]
          cases hvk : c₁.visited k
          · simp only [Bool.false_eq_true, ite_false, Function.update_self]
            have ht1 : c₁.tape k = .unmarked w[k] := by
              have hi := ih
              rw [hik, hvk] at hi
              simpa using hi
            rw [ht1] at htr
            exact ham.2 _ _ _ _ _ htr
          · simp only [ite_true]
            have hi := ih
            rw [hik, hvk] at hi
            simpa using hi
        · rw [ht, hv, Function.update_of_ne hik]
          cases hvk : c₁.visited k
          · simp only [Bool.false_eq_true, ite_false, Function.update_of_ne hik]
            exact ih
          · simp only [ite_true]
            exact ih
      · by_cases h2 : c₁.pos.val = w.length + 1
        · rw [step_rend_iff M h2] at hstep
          rcases hstep with ⟨_, _, _, _, ht, hv⟩
          rw [ht, hv]; exact ih
        · exact False.elim (not_step_halted M (by omega) hstep)

end OneLimitedAutomaton

/-! ### Witness Languages `K_n` and `J_n` -/

/-- The witness language `K_n` over `{a, b}` (`Bool`, Section 3 of `arXiv:2309.02763`):
`K_n = { x₁ ··· x_k · x | k > 0, x₁, ..., x_k, x ∈ {a, b}^n, ∃ j ∈ {1, ..., k}, x_j = x }`. -/
def langK (n : ℕ) : Language Bool :=
  { w | ∃ (xs : List (List Bool)) (x : List Bool),
      0 < xs.length ∧ (∀ y ∈ xs, y.length = n) ∧ x.length = n ∧
      x ∈ xs ∧ w = xs.flatten ++ x }

/-- The witness language `J_n` over `{a, b}` (`Bool`, Section 3 of `arXiv:2309.02763`):
`J_n = { x · x₁ ··· x_k | k > 0, x₁, ..., x_k, x ∈ {a, b}^n, ∃ j ∈ {1, ..., k}, x_j = x }`. -/
def langJ (n : ℕ) : Language Bool :=
  { w | ∃ (x : List Bool) (xs : List (List Bool)),
      0 < xs.length ∧ x.length = n ∧ (∀ y ∈ xs, y.length = n) ∧
      x ∈ xs ∧ w = x ++ xs.flatten }

/-- Membership characterization for `langK`. -/
lemma mem_langK_iff (n : ℕ) (w : List Bool) :
    w ∈ langK n ↔ ∃ (xs : List (List Bool)) (x : List Bool),
      0 < xs.length ∧ (∀ y ∈ xs, y.length = n) ∧ x.length = n ∧
      x ∈ xs ∧ w = xs.flatten ++ x := by
  rfl

/-- Membership characterization for `langJ`. -/
lemma mem_langJ_iff (n : ℕ) (w : List Bool) :
    w ∈ langJ n ↔ ∃ (x : List Bool) (xs : List (List Bool)),
      0 < xs.length ∧ x.length = n ∧ (∀ y ∈ xs, y.length = n) ∧
      x ∈ xs ∧ w = x ++ xs.flatten := by
  rfl

private lemma flatten_reverse_map_reverse (xs : List (List Bool)) :
    (xs.reverse.map List.reverse).flatten = xs.flatten.reverse := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.reverse_append, ih]

/-- `J_n` is the reversal of `K_n` (`main.tex:653`). -/
theorem langJ_eq_reverse_langK (n : ℕ) : langJ n = (langK n).reverse := by
  ext w
  rw [mem_langJ_iff, Language.mem_reverse, mem_langK_iff]
  constructor
  · rintro ⟨x, xs, hpos, hxlen, hslen, hmem, rfl⟩
    refine ⟨xs.reverse.map List.reverse, x.reverse, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hpos
    · intro y hy
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      rw [List.length_reverse]
      exact hslen z (List.mem_reverse.mp hz)
    · simpa using hxlen
    · exact List.mem_map.mpr ⟨x, List.mem_reverse.mpr hmem, rfl⟩
    · rw [List.reverse_append, flatten_reverse_map_reverse]
  · rintro ⟨xs, x, hpos, hslen, hxlen, hmem, hrev⟩
    refine ⟨x.reverse, xs.reverse.map List.reverse, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hpos
    · simpa using hxlen
    · intro y hy
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      rw [List.length_reverse]
      exact hslen z (List.mem_reverse.mp hz)
    · exact List.mem_map.mpr ⟨x, List.mem_reverse.mpr hmem, rfl⟩
    · have h := congrArg List.reverse hrev
      rw [List.reverse_reverse, List.reverse_append, ← flatten_reverse_map_reverse] at h
      exact h

end Papers.arxiv_2309_02763
