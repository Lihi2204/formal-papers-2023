module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josu Oca, Montserrat Hermo, Alexander
   Bolotov, "A Correct Algorithm for Identifying Independent Variable Sets in Reactive Systems",
   arXiv:2307.00540, https://arxiv.org/abs/2307.00540. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Data.Set.Image
public import Mathlib.Order.SetNotation
import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Linear Temporal Logic, Reactive Strategies, and Trace Models

This module formalizes the LTL syntax and trace semantics, reactive system strategies,
realisability, and environment-indexed trace model sets from Section 2 of Oca, Hermo, and
Bolotov (`arXiv:2307.00540`).

## Main definitions

- `Papers.arxiv_2307_00540.LTLFormula`: Full Linear Temporal Logic formulae over an arbitrary
  atomic proposition type, with derived Boolean and temporal connectives (`top`, `or`, `imp`,
  `iff`, `eventually`, `always`, `release`, `conjList`) and variable renaming `map`.
- `Papers.arxiv_2307_00540.Trace`: Infinite traces over a variable type via `Cslib.ωSequence`.
- `Papers.arxiv_2307_00540.Sat`: Standard LTL trace satisfaction relation `α ⊨ φ`.
- `Papers.arxiv_2307_00540.ExtVar`: Disjoint union `E ∪ S ∪ S'` of environment, system, and
  primed system variables.
- `Papers.arxiv_2307_00540.Strategy`, `IsWinningStrategy`, `IsRealisable`: Definitions 1–2
  (winning strategies and realisability).
- `Papers.arxiv_2307_00540.CorrespondsTo`, `modelsForEnv`, `models`: Definitions 3–5
  (environment-indexed traces and model sets `Σ^E_φ`, `Σ_φ`).

## Main results

- `Papers.arxiv_2307_00540.sat_map`: Functoriality of LTL satisfaction under variable renaming.
- `Papers.arxiv_2307_00540.modelsForEnv_disjoint`: Remark 1 (`Σ^E_φ ∩ Σ^{E'}_φ = ∅` for
  `E ≠ E'`).
- `Papers.arxiv_2307_00540.mem_models_iff`: Characterization of `Σ_φ` as `{α | Sat α φ}`.
-/

public section

namespace Papers.arxiv_2307_00540

universe u v w

/-- Linear Temporal Logic (LTL) formulae over an arbitrary atomic proposition type `α`. -/
inductive LTLFormula (α : Type u) : Type u where
  | atom (a : α)
  | bot
  | neg (φ : LTLFormula α)
  | and (φ ψ : LTLFormula α)
  | next (φ : LTLFormula α)
  | untilOp (φ ψ : LTLFormula α)
  deriving DecidableEq

namespace LTLFormula

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Logical truth `⊤ := ¬⊥`. -/
@[expose] def top : LTLFormula α := .neg .bot

/-- Logical disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)`. -/
@[expose] def or (φ ψ : LTLFormula α) : LTLFormula α := .neg (.and (.neg φ) (.neg ψ))

/-- Logical implication `φ → ψ := ¬φ ∨ ψ`. -/
@[expose] def imp (φ ψ : LTLFormula α) : LTLFormula α := .or (.neg φ) ψ

/-- Logical biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def iff (φ ψ : LTLFormula α) : LTLFormula α := .and (.imp φ ψ) (.imp ψ φ)

/-- Temporal eventually `◇ φ := ⊤ U φ`. -/
@[expose] def eventually (φ : LTLFormula α) : LTLFormula α := .untilOp .top φ

/-- Temporal always `□ φ := ¬ ◇ ¬ φ`. -/
@[expose] def always (φ : LTLFormula α) : LTLFormula α := .neg (.eventually (.neg φ))

/-- Temporal release `φ R ψ := ¬(¬φ U ¬ψ)`. -/
@[expose] def release (φ ψ : LTLFormula α) : LTLFormula α := .neg (.untilOp (.neg φ) (.neg ψ))

/-- Finite conjunction of a list of LTL formulae. -/
@[expose] def conjList : List (LTLFormula α) → LTLFormula α
  | [] => .top
  | φ :: l => .and φ (conjList l)

/-- Syntactic size (number of AST nodes) of an LTL formula. -/
@[expose] def size : LTLFormula α → ℕ
  | .atom _ => 1
  | .bot => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .next φ => φ.size + 1
  | .untilOp φ ψ => φ.size + ψ.size + 1

@[simp]
theorem size_atom (a : α) : (LTLFormula.atom a).size = 1 := rfl

@[simp]
theorem size_bot : (LTLFormula.bot : LTLFormula α).size = 1 := rfl

@[simp]
theorem size_neg (φ : LTLFormula α) : φ.neg.size = φ.size + 1 := rfl

@[simp]
theorem size_and (φ ψ : LTLFormula α) : (φ.and ψ).size = φ.size + ψ.size + 1 := rfl

@[simp]
theorem size_next (φ : LTLFormula α) : φ.next.size = φ.size + 1 := rfl

@[simp]
theorem size_untilOp (φ ψ : LTLFormula α) : (φ.untilOp ψ).size = φ.size + ψ.size + 1 := rfl

/-- Functorial variable renaming on LTL formulae. -/
@[expose] def map (f : α → β) : LTLFormula α → LTLFormula β
  | .atom a => .atom (f a)
  | .bot => .bot
  | .neg φ => .neg (φ.map f)
  | .and φ ψ => .and (φ.map f) (ψ.map f)
  | .next φ => .next (φ.map f)
  | .untilOp φ ψ => .untilOp (φ.map f) (ψ.map f)

@[simp]
theorem size_map (f : α → β) (φ : LTLFormula α) : (φ.map f).size = φ.size := by
  induction φ <;> simp [map, size, *]

@[simp]
theorem map_id (φ : LTLFormula α) : φ.map id = φ := by
  induction φ <;> simp [map, *]

theorem map_comp (g : β → γ) (f : α → β) (φ : LTLFormula α) :
    (φ.map f).map g = φ.map (g ∘ f) := by
  induction φ <;> simp [map, *]

@[simp]
theorem map_top (f : α → β) : (LTLFormula.top : LTLFormula α).map f = .top := rfl

@[simp]
theorem map_or (f : α → β) (φ ψ : LTLFormula α) :
    (φ.or ψ).map f = (φ.map f).or (ψ.map f) := rfl

@[simp]
theorem map_imp (f : α → β) (φ ψ : LTLFormula α) :
    (φ.imp ψ).map f = (φ.map f).imp (ψ.map f) := rfl

@[simp]
theorem map_iff (f : α → β) (φ ψ : LTLFormula α) :
    (φ.iff ψ).map f = (φ.map f).iff (ψ.map f) := rfl

@[simp]
theorem map_eventually (f : α → β) (φ : LTLFormula α) :
    φ.eventually.map f = (φ.map f).eventually := rfl

@[simp]
theorem map_always (f : α → β) (φ : LTLFormula α) :
    φ.always.map f = (φ.map f).always := rfl

@[simp]
theorem map_release (f : α → β) (φ ψ : LTLFormula α) :
    (φ.release ψ).map f = (φ.map f).release (ψ.map f) := rfl

@[simp]
theorem map_conjList (f : α → β) (l : List (LTLFormula α)) :
    (conjList l).map f = conjList (l.map (map f)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [conjList, map, ih]

end LTLFormula

/-- An infinite trace over atomic propositions `α`, modelled via `Cslib.ωSequence`. -/
abbrev Trace (α : Type u) : Type u := Cslib.ωSequence (Set α)

/-- Standard LTL satisfaction relation `Sat α φ` (`α ⊨ φ`). -/
def Sat {α : Type u} : Trace α → LTLFormula α → Prop
  | tr, .atom a => a ∈ tr 0
  | _, .bot => False
  | tr, .neg φ => ¬ Sat tr φ
  | tr, .and φ ψ => Sat tr φ ∧ Sat tr ψ
  | tr, .next φ => Sat (tr.drop 1) φ
  | tr, .untilOp φ ψ => ∃ k : ℕ, Sat (tr.drop k) ψ ∧ ∀ j < k, Sat (tr.drop j) φ

@[simp]
theorem sat_atom {α : Type u} (tr : Trace α) (a : α) :
    Sat tr (.atom a) ↔ a ∈ tr 0 := by rfl

@[simp]
theorem sat_bot {α : Type u} (tr : Trace α) :
    Sat tr .bot ↔ False := by rfl

@[simp]
theorem sat_neg {α : Type u} (tr : Trace α) (φ : LTLFormula α) :
    Sat tr (.neg φ) ↔ ¬ Sat tr φ := by rfl

@[simp]
theorem sat_and {α : Type u} (tr : Trace α) (φ ψ : LTLFormula α) :
    Sat tr (.and φ ψ) ↔ Sat tr φ ∧ Sat tr ψ := by rfl

@[simp]
theorem sat_next {α : Type u} (tr : Trace α) (φ : LTLFormula α) :
    Sat tr (.next φ) ↔ Sat (tr.drop 1) φ := by rfl

theorem sat_untilOp_iff {α : Type u} (tr : Trace α) (φ ψ : LTLFormula α) :
    Sat tr (.untilOp φ ψ) ↔ ∃ k : ℕ, Sat (tr.drop k) ψ ∧ ∀ j < k, Sat (tr.drop j) φ := by rfl

@[simp]
theorem sat_top {α : Type u} (tr : Trace α) : Sat tr .top := by
  intro h; exact h

@[simp]
theorem sat_or {α : Type u} (tr : Trace α) (φ ψ : LTLFormula α) :
    Sat tr (φ.or ψ) ↔ Sat tr φ ∨ Sat tr ψ := by
  simp only [LTLFormula.or, sat_neg, sat_and]
  tauto

@[simp]
theorem sat_imp {α : Type u} (tr : Trace α) (φ ψ : LTLFormula α) :
    Sat tr (φ.imp ψ) ↔ (Sat tr φ → Sat tr ψ) := by
  simp only [LTLFormula.imp, sat_or, sat_neg]
  tauto

@[simp]
theorem sat_iff {α : Type u} (tr : Trace α) (φ ψ : LTLFormula α) :
    Sat tr (φ.iff ψ) ↔ (Sat tr φ ↔ Sat tr ψ) := by
  simp only [LTLFormula.iff, sat_and, sat_imp]
  tauto

theorem sat_eventually_iff {α : Type u} (tr : Trace α) (φ : LTLFormula α) :
    Sat tr φ.eventually ↔ ∃ k : ℕ, Sat (tr.drop k) φ := by
  simp [LTLFormula.eventually, sat_untilOp_iff]

theorem sat_always_iff {α : Type u} (tr : Trace α) (φ : LTLFormula α) :
    Sat tr φ.always ↔ ∀ k : ℕ, Sat (tr.drop k) φ := by
  simp [LTLFormula.always, sat_eventually_iff]

theorem sat_release_iff {α : Type u} (tr : Trace α) (φ ψ : LTLFormula α) :
    Sat tr (φ.release ψ) ↔ ∀ k : ℕ, (∀ j < k, ¬ Sat (tr.drop j) φ) → Sat (tr.drop k) ψ := by
  simp only [LTLFormula.release, sat_neg, sat_untilOp_iff]
  push Not
  constructor
  · intro h k hj
    by_contra hψ
    obtain ⟨j, hjlt, hφ⟩ := h k hψ
    exact hj j hjlt hφ
  · intro h k hψ
    by_contra hno
    push Not at hno
    exact hψ (h k hno)

theorem sat_conjList_iff {α : Type u} (tr : Trace α) (l : List (LTLFormula α)) :
    Sat tr (LTLFormula.conjList l) ↔ ∀ φ ∈ l, Sat tr φ := by
  induction l with
  | nil => simp [LTLFormula.conjList]
  | cons φ l ih => simp [LTLFormula.conjList, ih]

/-- Functoriality of LTL trace satisfaction under variable renaming. -/
theorem sat_map {α : Type u} {β : Type v} (f : α → β) (tr : Trace β) (φ : LTLFormula α) :
    Sat tr (φ.map f) ↔ Sat (tr.map (f ⁻¹' ·)) φ := by
  induction φ generalizing tr with
  | atom a =>
    simp [LTLFormula.map, Cslib.ωSequence.get_map]
  | bot =>
    simp [LTLFormula.map]
  | neg φ ih =>
    simp [LTLFormula.map, ih]
  | and φ ψ ihφ ihψ =>
    simp [LTLFormula.map, ihφ, ihψ]
  | next φ ih =>
    have hdrop : (tr.drop 1).map (f ⁻¹' ·) = (tr.map (f ⁻¹' ·)).drop 1 := by
      ext i; rfl
    simp only [LTLFormula.map, sat_next, ih, hdrop]
  | untilOp φ ψ ihφ ihψ =>
    have hdrop : ∀ n, (tr.drop n).map (f ⁻¹' ·) = (tr.map (f ⁻¹' ·)).drop n := by
      intro n; ext i; rfl
    simp only [LTLFormula.map, sat_untilOp_iff]
    constructor
    · rintro ⟨k, hk, hj⟩
      exact ⟨k, by simpa [hdrop] using (ihψ (tr.drop k)).mp hk,
        fun j hjk => by simpa [hdrop] using (ihφ (tr.drop j)).mp (hj j hjk)⟩
    · rintro ⟨k, hk, hj⟩
      exact ⟨k, (ihψ (tr.drop k)).mpr (by simpa [hdrop] using hk),
        fun j hjk => (ihφ (tr.drop j)).mpr (by simpa [hdrop] using hj j hjk)⟩

/-- Extended variable universe `E ∪ S ∪ S'` with environment variables, system variables, and
primed copies of system variables. -/
inductive ExtVar (E : Type u) (S : Type v) : Type (max u v) where
  | env (e : E)
  | sys (s : S)
  | primed (s : S)
  deriving DecidableEq

/-- An infinite environment play `E = E_0 · E_1 · ⋯ ∈ (2^ℰ)^ω`. -/
abbrev EnvPlay (E : Type u) : Type u := Trace E

/-- An infinite trace over unprimed variables `ℰ ∪ 𝒮`. -/
abbrev SystemTrace (E : Type u) (S : Type v) : Type (max u v) := Trace (E ⊕ S)

/-- An infinite trace over extended variables `ℰ ∪ 𝒮 ∪ 𝒮'`. -/
abbrev ExtTrace (E : Type u) (S : Type v) : Type (max u v) := Trace (ExtVar E S)

/-- System strategy `σ : (2^ℰ)* → 2^𝒮` (Definition 1). -/
abbrev Strategy (E : Type u) (S : Type v) : Type (max u v) := List (Set E) → Set S

/-- The trace `σ^E` induced by a strategy `σ` on an environment play `env`, where
`(σ^E)_i = E_i ∪ σ(E_0 · ⋯ · E_i)` (Definition 1). -/
def Strategy.trace {E : Type u} {S : Type v} (σ : Strategy E S) (env : EnvPlay E) :
    SystemTrace E S :=
  ⟨fun i => Sum.inl '' env i ∪ Sum.inr '' σ (env.take (i + 1))⟩

@[simp]
theorem Strategy.mem_trace_inl_iff {E : Type u} {S : Type v} (σ : Strategy E S)
    (env : EnvPlay E) (i : ℕ) (e : E) :
    Sum.inl e ∈ σ.trace env i ↔ e ∈ env i := by
  simp [Strategy.trace]

@[simp]
theorem Strategy.mem_trace_inr_iff {E : Type u} {S : Type v} (σ : Strategy E S)
    (env : EnvPlay E) (i : ℕ) (s : S) :
    Sum.inr s ∈ σ.trace env i ↔ s ∈ σ (env.take (i + 1)) := by
  simp [Strategy.trace]

/-- A winning strategy `σ` for an LTL specification `φ` (Definition 1, `def:winstr`). -/
def IsWinningStrategy {E : Type u} {S : Type v} (φ : LTLFormula (E ⊕ S))
    (σ : Strategy E S) : Prop :=
  ∀ env : EnvPlay E, Sat (σ.trace env) φ

theorem isWinningStrategy_iff {E : Type u} {S : Type v} {φ : LTLFormula (E ⊕ S)}
    {σ : Strategy E S} :
    IsWinningStrategy φ σ ↔ ∀ env : EnvPlay E, Sat (σ.trace env) φ := by rfl

/-- Realisability of an LTL specification (Definition 2). -/
def IsRealisable {E : Type u} {S : Type v} (φ : LTLFormula (E ⊕ S)) : Prop :=
  ∃ σ : Strategy E S, IsWinningStrategy φ σ

theorem isRealisable_iff {E : Type u} {S : Type v} {φ : LTLFormula (E ⊕ S)} :
    IsRealisable φ ↔ ∃ σ : Strategy E S, IsWinningStrategy φ σ := by rfl

/-- Environment variables true in a state `s ⊆ ℰ ∪ 𝒮`, denoted `ℰ(α_i)` (Definition 3). -/
def envAt {E : Type u} {S : Type v} (s : Set (E ⊕ S)) : Set E := Sum.inl ⁻¹' s

/-- System variables true in a state `s ⊆ ℰ ∪ 𝒮`, denoted `𝒮(α_i)` (Definition 3). -/
def sysAt {E : Type u} {S : Type v} (s : Set (E ⊕ S)) : Set S := Sum.inr ⁻¹' s

@[simp]
theorem mem_envAt_iff {E : Type u} {S : Type v} (s : Set (E ⊕ S)) (e : E) :
    e ∈ envAt s ↔ Sum.inl e ∈ s := by rfl

@[simp]
theorem mem_sysAt_iff {E : Type u} {S : Type v} (s : Set (E ⊕ S)) (x : S) :
    x ∈ sysAt s ↔ Sum.inr x ∈ s := by rfl

/-- The environment play extracted from a trace `α`. -/
def envPlayOf {E : Type u} {S : Type v} (α : SystemTrace E S) : EnvPlay E :=
  α.map envAt

@[simp]
theorem envPlayOf_apply {E : Type u} {S : Type v} (α : SystemTrace E S) (i : ℕ) :
    envPlayOf α i = envAt (α i) := by rfl

/-- Trace `α` corresponds to environment play `env` when `α_i ∩ ℰ = E_i` for all `i`
(Definition 3). -/
def CorrespondsTo {E : Type u} {S : Type v} (env : EnvPlay E) (α : SystemTrace E S) : Prop :=
  envPlayOf α = env

theorem correspondsTo_eq_iff {E : Type u} {S : Type v} (env : EnvPlay E) (α : SystemTrace E S) :
    CorrespondsTo env α ↔ envPlayOf α = env := by rfl

theorem correspondsTo_iff {E : Type u} {S : Type v} (env : EnvPlay E) (α : SystemTrace E S) :
    CorrespondsTo env α ↔ ∀ i : ℕ, envAt (α i) = env i := by
  constructor
  · intro h i
    exact congrArg (fun t => t i) h
  · intro h
    apply Cslib.ωSequence.ext
    exact h

theorem correspondsTo_self {E : Type u} {S : Type v} (α : SystemTrace E S) :
    CorrespondsTo (envPlayOf α) α := by rfl

theorem Strategy.correspondsTo_trace {E : Type u} {S : Type v} (σ : Strategy E S)
    (env : EnvPlay E) : CorrespondsTo env (σ.trace env) := by
  rw [correspondsTo_iff]
  intro i
  ext e
  simp

/-- The set `Σ^E_φ` of traces corresponding to `env` that model `φ` (Definition 4). -/
def modelsForEnv {E : Type u} {S : Type v} (φ : LTLFormula (E ⊕ S)) (env : EnvPlay E) :
    Set (SystemTrace E S) :=
  {α | CorrespondsTo env α ∧ Sat α φ}

theorem mem_modelsForEnv_iff {E : Type u} {S : Type v} {φ : LTLFormula (E ⊕ S)}
    {env : EnvPlay E} {α : SystemTrace E S} :
    α ∈ modelsForEnv φ env ↔ CorrespondsTo env α ∧ Sat α φ := by rfl

/-- Remark 1 (`remark:one`): For any distinct environment plays `E ≠ E'`,
`Σ^E_φ ∩ Σ^{E'}_φ = ∅`. -/
theorem modelsForEnv_disjoint {E : Type u} {S : Type v} (φ : LTLFormula (E ⊕ S))
    {env₁ env₂ : EnvPlay E} (hne : env₁ ≠ env₂) :
    modelsForEnv φ env₁ ∩ modelsForEnv φ env₂ = ∅ := by
  ext α
  simp only [Set.mem_inter_iff, mem_modelsForEnv_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩
  exact hne (h₁.symm.trans h₂)

/-- The set `Σ_φ = ⋃_{E ∈ (2^ℰ)^ω} Σ^E_φ` of all traces modelling `φ`
(Definition 5, `def:correct:one`). -/
def models {E : Type u} {S : Type v} (φ : LTLFormula (E ⊕ S)) : Set (SystemTrace E S) :=
  ⋃ env : EnvPlay E, modelsForEnv φ env

theorem models_eq_iUnion {E : Type u} {S : Type v} (φ : LTLFormula (E ⊕ S)) :
    models φ = ⋃ env : EnvPlay E, modelsForEnv φ env := by rfl

theorem mem_models_iff {E : Type u} {S : Type v} {φ : LTLFormula (E ⊕ S)}
    {α : SystemTrace E S} :
    α ∈ models φ ↔ Sat α φ := by
  simp only [models, Set.mem_iUnion, mem_modelsForEnv_iff]
  exact ⟨fun ⟨_, _, hsat⟩ => hsat, fun hsat => ⟨envPlayOf α, correspondsTo_self α, hsat⟩⟩

theorem modelsForEnv_subset_models {E : Type u} {S : Type v} (φ : LTLFormula (E ⊕ S))
    (env : EnvPlay E) : modelsForEnv φ env ⊆ models φ :=
  Set.subset_iUnion (modelsForEnv φ) env

end Papers.arxiv_2307_00540
