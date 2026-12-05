module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Zsolt Fazekas, Shinnosuke Seki,
   "Freezing 1-Tag Systems with States", arXiv:2309.02753, https://arxiv.org/abs/2309.02753,
   DOI: https://doi.org/10.4204/EPTCS.386.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Freezing 1-Tag Systems with States: Core Definitions

This module defines freezing 1-tag systems with states (Fr1TASS) following Section 2
(`main.tex:87-110`) of Fazekas and Seki, *Freezing 1-Tag Systems with States* (`arXiv:2309.02753`).

## Main definitions

* `Papers.arxiv_2309_02753.Fr1TASS`: A deterministic freezing 1-tag system with states
  `(α, Γ, Q, q_0, F, δ)`, equipped with a linear order `ord` on `Γ`, an embedding
  `embed : α ↪ Γ`, and the AS-mode empty-word flag `acceptEmpty` (`main.tex:109`).
* `Papers.arxiv_2309_02753.Fr1TASS.Config`: Machine configuration `(q, w) ∈ Q × Γ*`.
* `Papers.arxiv_2309_02753.Fr1TASS.Step`, `Fr1TASS.Steps`, `Fr1TASS.run`: Single-step,
  reflexive-transitive closure, and `n`-step deterministic execution semantics.
* `Papers.arxiv_2309_02753.Fr1TASS.langAS`, `Fr1TASS.langET`: Languages accepted in
  accepting-state (AS) mode and empty-tape (ET) mode.
* `Papers.arxiv_2309_02753.IsFr1TASSLang`, `IsFr1TASSETLang`: Language classes recognized by
  finite Fr1TASS in AS and ET modes.
* `Papers.arxiv_2309_02753.Fr1TASS.NonErasing`, `Fr1TASS.NoAux`: Non-erasing and
  no-auxiliary-symbol restrictions.

## Main results

* `Fr1TASS.step_deterministic`: Determinism of single-step transitions.
* `Fr1TASS.steps_iff_exists_run`: Equivalence between `→_M^*` and `n`-step execution.
* `Fr1TASS.length_le_of_step`, `Fr1TASS.length_eq_of_step_nonErasing`: Length monotonicity and
  length invariance for non-erasing systems.
* `Fr1TASS.nil_mem_langET`: Every Fr1TASS accepts the empty word in ET mode.

## References

* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

/-- A freezing 1-tag system with states (Fr1TASS) `(α, Γ, Q, q_0, F, δ)` (`main.tex:94-110`).

The partial deterministic transition function `delta q a` either halts (`none`), erases the
head symbol `a` (`some (q', none)`), or appends a single symbol `b` (`some (q', some b)`)
satisfying the freezing constraint `b ≤ a` under `ord`. The flag `acceptEmpty` encodes the
special `λ`-transition from `start` to an accepting state used only in AS mode on the empty
input word (`main.tex:109`). -/
@[ext]
structure Fr1TASS (α Γ Q : Type*) where
  /-- Total order on the tape alphabet governing the freezing property. -/
  ord : LinearOrder Γ
  /-- Inclusion of the input alphabet into the tape alphabet. -/
  embed : α ↪ Γ
  /-- Initial control state `q_0`. -/
  start : Q
  /-- Set of accepting states `F` (used in AS mode). -/
  accept : Set Q
  /-- Partial deterministic transition function `δ : Q × Γ ⇀ Q × (Γ ∪ {λ})`. -/
  delta : Q → Γ → Option (Q × Option Γ)
  /-- Freezing condition: every rewritten symbol satisfies `b ≤ a` under `ord`. -/
  freezing : ∀ q a q' b, delta q a = some (q', some b) → ord.le b a
  /-- Special transition accepting the empty word in AS mode (`main.tex:109`). -/
  acceptEmpty : Bool := false

namespace Fr1TASS

/-- A configuration `(q, w) ∈ Q × Γ*` of a Fr1TASS (`main.tex:98`). -/
@[ext]
structure Config (Q Γ : Type*) where
  /-- Current control state. -/
  state : Q
  /-- Current cyclic tape contents, with the head symbol at the front. -/
  tape : List Γ

variable {α Γ Q : Type*}

/-- Deterministic single-step transition function on configurations. Halts (`none`) when the tape
is empty or when `delta` is undefined on `(c.state, a)`. -/
@[expose] def step? (M : Fr1TASS α Γ Q) (c : Config Q Γ) : Option (Config Q Γ) :=
  match c.tape with
  | [] => none
  | a :: rest =>
    match M.delta c.state a with
    | none => none
    | some (q', none) => some ⟨q', rest⟩
    | some (q', some b) => some ⟨q', rest ++ [b]⟩

/-- One-step transition relation `→_M` (`main.tex:99-100`). -/
@[expose] def Step (M : Fr1TASS α Γ Q) (c d : Config Q Γ) : Prop :=
  M.step? c = some d

/-- Reflexive-transitive closure `→_M^*` of the step relation (`main.tex:101`). -/
abbrev Steps (M : Fr1TASS α Γ Q) (c d : Config Q Γ) : Prop :=
  Relation.ReflTransGen M.Step c d

/-- Execute `n` deterministic steps starting from configuration `c`. -/
@[expose] def run (M : Fr1TASS α Γ Q) : ℕ → Config Q Γ → Option (Config Q Γ)
  | 0, c => some c
  | n + 1, c => (M.step? c).bind (M.run n)

/-- Initial configuration `(q_0, w)` on an input word `w ∈ α*`. -/
@[expose] def initial (M : Fr1TASS α Γ Q) (w : List α) : Config Q Γ :=
  ⟨M.start, w.map M.embed⟩

/-- A Fr1TASS is non-erasing if no transition outputs the empty word (`main.tex:113`). -/
def NonErasing (M : Fr1TASS α Γ Q) : Prop :=
  ∀ q a q', M.delta q a ≠ some (q', none)

/-- A Fr1TASS has no auxiliary symbols (`Σ = Γ`) if every tape symbol lies in the image of the
input alphabet embedding (`main.tex:661`). -/
def NoAux (M : Fr1TASS α Γ Q) : Prop :=
  Function.Surjective M.embed

/-- Acceptance in accepting-state (AS) mode (`main.tex:108-109`): either `w = []` and the special
empty-word transition is enabled, or `(q_0, w) →_M^* (q_f, v)` for some `q_f ∈ F`. -/
def AcceptsAS (M : Fr1TASS α Γ Q) (w : List α) : Prop :=
  (w = [] ∧ M.acceptEmpty = true) ∨
    ∃ qf ∈ M.accept, ∃ v : List Γ, M.Steps (M.initial w) ⟨qf, v⟩

/-- Acceptance in empty-tape (ET) mode (`main.tex:108`): `(q_0, w) →_M^* (q, λ)` for some
`q ∈ Q`. -/
def AcceptsET (M : Fr1TASS α Γ Q) (w : List α) : Prop :=
  ∃ q : Q, M.Steps (M.initial w) ⟨q, []⟩

/-- The language `L(M)_{AS}` accepted by `M` in accepting-state mode. -/
def langAS (M : Fr1TASS α Γ Q) : Language α :=
  { w | M.AcceptsAS w }

/-- The language `L(M)_{ET}` accepted by `M` in empty-tape mode. -/
def langET (M : Fr1TASS α Γ Q) : Language α :=
  { w | M.AcceptsET w }

@[simp]
theorem mem_langAS {M : Fr1TASS α Γ Q} {w : List α} : w ∈ M.langAS ↔ M.AcceptsAS w :=
  Iff.rfl

@[simp]
theorem mem_langET {M : Fr1TASS α Γ Q} {w : List α} : w ∈ M.langET ↔ M.AcceptsET w :=
  Iff.rfl

theorem nonErasing_iff {M : Fr1TASS α Γ Q} :
    M.NonErasing ↔ ∀ q a q', M.delta q a ≠ some (q', none) :=
  Iff.rfl

theorem noAux_iff {M : Fr1TASS α Γ Q} :
    M.NoAux ↔ Function.Surjective M.embed :=
  Iff.rfl

theorem acceptsAS_iff {M : Fr1TASS α Γ Q} {w : List α} :
    M.AcceptsAS w ↔
      (w = [] ∧ M.acceptEmpty = true) ∨
        ∃ qf ∈ M.accept, ∃ v : List Γ, M.Steps (M.initial w) ⟨qf, v⟩ :=
  Iff.rfl

theorem acceptsET_iff {M : Fr1TASS α Γ Q} {w : List α} :
    M.AcceptsET w ↔ ∃ q : Q, M.Steps (M.initial w) ⟨q, []⟩ :=
  Iff.rfl

theorem initial_eq (M : Fr1TASS α Γ Q) (w : List α) :
    M.initial w = ⟨M.start, w.map M.embed⟩ :=
  rfl

theorem initial_state (M : Fr1TASS α Γ Q) (w : List α) :
    (M.initial w).state = M.start :=
  rfl

theorem initial_tape (M : Fr1TASS α Γ Q) (w : List α) :
    (M.initial w).tape = w.map M.embed :=
  rfl

theorem step_iff (M : Fr1TASS α Γ Q) (c d : Config Q Γ) :
    M.Step c d ↔ M.step? c = some d :=
  Iff.rfl

theorem step?_cons (M : Fr1TASS α Γ Q) (q : Q) (a : Γ) (rest : List Γ) :
    M.step? ⟨q, a :: rest⟩ =
      match M.delta q a with
      | none => none
      | some (q', none) => some ⟨q', rest⟩
      | some (q', some b) => some ⟨q', rest ++ [b]⟩ :=
  rfl

@[simp]
theorem step?_nil (M : Fr1TASS α Γ Q) (q : Q) : M.step? ⟨q, []⟩ = none :=
  rfl

theorem step?_cons_none {M : Fr1TASS α Γ Q} {q : Q} {a : Γ} {rest : List Γ}
    (h : M.delta q a = none) : M.step? ⟨q, a :: rest⟩ = none := by
  simp [step?, h]

theorem step?_cons_erase {M : Fr1TASS α Γ Q} {q q' : Q} {a : Γ} {rest : List Γ}
    (h : M.delta q a = some (q', none)) : M.step? ⟨q, a :: rest⟩ = some ⟨q', rest⟩ := by
  simp [step?, h]

theorem step?_cons_write {M : Fr1TASS α Γ Q} {q q' : Q} {a b : Γ} {rest : List Γ}
    (h : M.delta q a = some (q', some b)) :
    M.step? ⟨q, a :: rest⟩ = some ⟨q', rest ++ [b]⟩ := by
  simp [step?, h]

theorem step_of_erase {M : Fr1TASS α Γ Q} {q q' : Q} {a : Γ} {rest : List Γ}
    (h : M.delta q a = some (q', none)) : M.Step ⟨q, a :: rest⟩ ⟨q', rest⟩ :=
  step?_cons_erase h

theorem step_of_write {M : Fr1TASS α Γ Q} {q q' : Q} {a b : Γ} {rest : List Γ}
    (h : M.delta q a = some (q', some b)) : M.Step ⟨q, a :: rest⟩ ⟨q', rest ++ [b]⟩ :=
  step?_cons_write h

theorem not_step_nil (M : Fr1TASS α Γ Q) (q : Q) (d : Config Q Γ) : ¬ M.Step ⟨q, []⟩ d := by
  simp [Step]

theorem steps_nil_iff {M : Fr1TASS α Γ Q} {q : Q} {d : Config Q Γ} :
    M.Steps ⟨q, []⟩ d ↔ d = ⟨q, []⟩ := by
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => exact absurd hstep (not_step_nil M q _)
  · rintro rfl
    exact .refl

/-- Determinism of the one-step relation. -/
theorem step_deterministic {M : Fr1TASS α Γ Q} {c d e : Config Q Γ}
    (hd : M.Step c d) (he : M.Step c e) : d = e :=
  Option.some.inj (hd.symm.trans he)

@[simp]
theorem run_zero (M : Fr1TASS α Γ Q) (c : Config Q Γ) : M.run 0 c = some c :=
  rfl

theorem run_succ (M : Fr1TASS α Γ Q) (n : ℕ) (c : Config Q Γ) :
    M.run (n + 1) c = (M.step? c).bind (M.run n) :=
  rfl

theorem run_add (M : Fr1TASS α Γ Q) (m n : ℕ) (c : Config Q Γ) :
    M.run (m + n) c = (M.run m c).bind (M.run n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add, run_succ, run_succ]
    cases h : M.step? c with
    | none => rfl
    | some c' => simpa using ih c'

theorem run_succ' (M : Fr1TASS α Γ Q) (n : ℕ) (c : Config Q Γ) :
    M.run (n + 1) c = (M.run n c).bind M.step? := by
  simpa [run, Option.bind_eq_bind] using run_add M n 1 c

theorem steps_of_run {M : Fr1TASS α Γ Q} {n : ℕ} {c d : Config Q Γ}
    (h : M.run n c = some d) : M.Steps c d := by
  induction n generalizing c with
  | zero =>
    simp only [run_zero, Option.some.injEq] at h
    exact h ▸ .refl
  | succ n ih =>
    rw [run_succ] at h
    cases hs : M.step? c with
    | none => simp [hs] at h
    | some c' =>
      simp only [hs, Option.bind_some] at h
      exact .head hs (ih h)

theorem exists_run_of_steps {M : Fr1TASS α Γ Q} {c d : Config Q Γ}
    (h : M.Steps c d) : ∃ n, M.run n c = some d := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hstep _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by simp [run_succ, Step] at *; simp [hstep, hn]⟩

/-- `Steps` coincides with reachability in some finite number of deterministic steps `run`. -/
theorem steps_iff_exists_run {M : Fr1TASS α Γ Q} {c d : Config Q Γ} :
    M.Steps c d ↔ ∃ n, M.run n c = some d :=
  ⟨exists_run_of_steps, fun ⟨_, h⟩ => steps_of_run h⟩

/-- If `M.run m c = some d` and `n ≤ m`, then `M.run n c` is defined (`isSome`). -/
theorem run_isSome_of_le {M : Fr1TASS α Γ Q} {m n : ℕ} {c d : Config Q Γ}
    (h : M.run m c = some d) (hle : n ≤ m) : (M.run n c).isSome := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [run_add] at h
  cases hn : M.run n c with
  | none => simp [hn] at h
  | some _ => rfl

/-- If `M.run m c = some d` and `M.run n c = some e` with `n ≤ m`, then `M.Steps e d`. -/
theorem steps_of_run_le {M : Fr1TASS α Γ Q} {m n : ℕ} {c d e : Config Q Γ}
    (hm : M.run m c = some d) (hn : M.run n c = some e) (hle : n ≤ m) :
    M.Steps e d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [run_add, hn, Option.bind_some] at hm
  exact steps_of_run hm

/-- Single steps never increase tape length. -/
theorem length_le_of_step {M : Fr1TASS α Γ Q} {c d : Config Q Γ}
    (h : M.Step c d) : d.tape.length ≤ c.tape.length := by
  rcases c with ⟨q, tape⟩
  cases tape with
  | nil => exact absurd h (not_step_nil M q d)
  | cons a rest =>
    simp only [Step, step?] at h
    cases hd : M.delta q a with
    | none => simp [hd] at h
    | some p =>
      rcases p with ⟨q', ob⟩
      cases ob with
      | none =>
        simp only [hd, Option.some.injEq] at h
        subst h
        simp
      | some b =>
        simp only [hd, Option.some.injEq] at h
        subst h
        simp

/-- Multi-step runs never increase tape length. -/
theorem length_le_of_steps {M : Fr1TASS α Γ Q} {c d : Config Q Γ}
    (h : M.Steps c d) : d.tape.length ≤ c.tape.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (length_le_of_step hstep).trans ih

/-- Non-erasing single steps preserve tape length. -/
theorem length_eq_of_step_nonErasing {M : Fr1TASS α Γ Q} (hne : M.NonErasing)
    {c d : Config Q Γ} (h : M.Step c d) : d.tape.length = c.tape.length := by
  rcases c with ⟨q, tape⟩
  cases tape with
  | nil => exact absurd h (not_step_nil M q d)
  | cons a rest =>
    simp only [Step, step?] at h
    cases hd : M.delta q a with
    | none => simp [hd] at h
    | some p =>
      rcases p with ⟨q', ob⟩
      cases ob with
      | none => exact absurd hd (hne q a q')
      | some b =>
        simp only [hd, Option.some.injEq] at h
        subst h
        simp

/-- Non-erasing multi-step runs preserve tape length. -/
theorem length_eq_of_steps_nonErasing {M : Fr1TASS α Γ Q} (hne : M.NonErasing)
    {c d : Config Q Γ} (h : M.Steps c d) : d.tape.length = c.tape.length := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (length_eq_of_step_nonErasing hne hstep).trans ih

/-- In AS mode on a non-empty word, acceptance is purely reachability of an accepting state. -/
theorem acceptsAS_of_ne_nil {M : Fr1TASS α Γ Q} {w : List α} (hw : w ≠ []) :
    M.AcceptsAS w ↔ ∃ qf ∈ M.accept, ∃ v : List Γ, M.Steps (M.initial w) ⟨qf, v⟩ := by
  simp [AcceptsAS, hw]

/-- In AS mode on the empty word, acceptance holds iff `acceptEmpty = true` or `start ∈ accept`. -/
theorem acceptsAS_nil_iff (M : Fr1TASS α Γ Q) :
    M.AcceptsAS [] ↔ M.acceptEmpty = true ∨ M.start ∈ M.accept := by
  constructor
  · rintro (⟨_, h⟩ | ⟨qf, hqf, v, hsteps⟩)
    · exact Or.inl h
    · simp only [initial, List.map_nil, steps_nil_iff, Config.mk.injEq] at hsteps
      rcases hsteps with ⟨rfl, _⟩
      exact Or.inr hqf
  · rintro (h | h)
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨M.start, h, [], .refl⟩

/-- If `M.start ∈ M.accept`, then `M` accepts every word in AS mode (`main.tex:109`). -/
theorem langAS_eq_top_of_start_mem_accept {M : Fr1TASS α Γ Q} (h : M.start ∈ M.accept) :
    M.langAS = ⊤ := by
  refine Language.ext fun w => iff_of_true ?_ trivial
  exact Or.inr ⟨M.start, h, w.map M.embed, .refl⟩

/-- Every Fr1TASS accepts the empty word `[]` in ET mode (`main.tex:108, 668`). -/
theorem nil_mem_langET (M : Fr1TASS α Γ Q) : ([] : List α) ∈ M.langET :=
  ⟨M.start, .refl⟩

/-- If `M` is non-erasing, its empty-tape language is `{[]} = 1`. -/
theorem langET_eq_one_of_nonErasing {M : Fr1TASS α Γ Q} (hne : M.NonErasing) :
    M.langET = 1 := by
  refine Language.ext fun w => ?_
  simp only [mem_langET, acceptsET_iff, Language.mem_one]
  constructor
  · rintro ⟨q, hsteps⟩
    have hlen := length_eq_of_steps_nonErasing hne hsteps
    simp only [initial, List.length_map, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero hlen.symm
  · rintro rfl
    exact M.nil_mem_langET

/-- Any Fr1TASS whose tape alphabet equals its finite input alphabet has no auxiliary symbols. -/
theorem noAux_of_finite [Finite α] (M : Fr1TASS α α Q) : M.NoAux :=
  Finite.surjective_of_injective M.embed.injective

/-- For a machine with no auxiliary symbols, `M.embed` is bijective. -/
theorem embed_bijective_of_noAux {M : Fr1TASS α Γ Q} (h : M.NoAux) :
    Function.Bijective M.embed :=
  ⟨M.embed.injective, h⟩

end Fr1TASS

/-- The class of languages accepted by finite Fr1TASS in accepting-state (AS) mode. -/
def IsFr1TASSLang.{u} {α : Type u} (L : Language α) : Prop :=
  ∃ (Γ Q : Type u) (_ : Finite Γ) (_ : Finite Q) (M : Fr1TASS α Γ Q), M.langAS = L

/-- The class of languages accepted by finite Fr1TASS in empty-tape (ET) mode. -/
def IsFr1TASSETLang.{u} {α : Type u} (L : Language α) : Prop :=
  ∃ (Γ Q : Type u) (_ : Finite Γ) (_ : Finite Q) (M : Fr1TASS α Γ Q), M.langET = L

theorem isFr1TASSLang_iff.{u} {α : Type u} {L : Language α} :
    IsFr1TASSLang L ↔
      ∃ (Γ Q : Type u) (_ : Finite Γ) (_ : Finite Q) (M : Fr1TASS α Γ Q), M.langAS = L :=
  Iff.rfl

theorem isFr1TASSETLang_iff.{u} {α : Type u} {L : Language α} :
    IsFr1TASSETLang L ↔
      ∃ (Γ Q : Type u) (_ : Finite Γ) (_ : Finite Q) (M : Fr1TASS α Γ Q), M.langET = L :=
  Iff.rfl

/-- Every Fr1TASS-acceptable language lives over a finite input alphabet (inherited from `Γ`). -/
theorem finite_of_isFr1TASSLang {α : Type*} {L : Language α} (h : IsFr1TASSLang L) :
    Finite α := by
  obtain ⟨Γ, _, _, _, M, _⟩ := h
  exact Finite.of_injective M.embed M.embed.injective

/-- Every ET-mode Fr1TASS language contains the empty word. -/
theorem nil_mem_of_isFr1TASSETLang {α : Type*} {L : Language α} (h : IsFr1TASSETLang L) :
    ([] : List α) ∈ L := by
  obtain ⟨_, _, _, _, M, rfl⟩ := h
  exact M.nil_mem_langET

end Papers.arxiv_2309_02753
