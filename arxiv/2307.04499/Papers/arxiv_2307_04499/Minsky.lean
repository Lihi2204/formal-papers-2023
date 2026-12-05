module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, Mathieu Lehaut, "First order
   synthesis for data words revisited", arXiv:2307.04499, https://arxiv.org/abs/2307.04499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.RE

import Mathlib.Logic.Relation

/-!
# Two-counter Minsky machines and three-counter programs

Formalizes two-counter Minsky machines matching Section 4 of `arXiv:2307.04499`
(`main.tex:673-676`), deterministic simulation (`det_sim_halts_iff`), and deterministic
three-counter programs (`CM3Prog`) used as the intermediate compilation layer for proving
undecidability of two-counter Minsky machine halting.

## Main definitions

* `MinskyOp`, `MinskyTrans`, `MinskyMachine`, `MinskyConfig`: two-counter Minsky machines.
* `MinskyStep`, `MinskyMachine.Halts`, `MinskyMachine.Valid`: operational semantics and halting.
* `MinskyMachine.ValidRun`: explicit transition trace witnessing a halting run.
* `CM3Instr`, `CM3Prog`, `cm3Step`, `cm3IsHalt`, `cm3ProgValid`: three-counter programs.

## Main results

* `MinskyMachine.halts_iff_exists_validRun`: halting iff a valid halting transition trace exists.
* `det_sim_halts_iff`: deterministic step-by-step halting simulation principle.
-/

public section

namespace Papers.arxiv_2307_04499

/-! ### Two-counter Minsky machines -/

/-- Counter operation of a two-counter Minsky machine transition (`false` = `c₀`, `true` = `c₁`). -/
inductive MinskyOp : Type
  /-- Increment counter `c`. -/
  | inc (c : Bool) : MinskyOp
  /-- Decrement counter `c` (requires counter `c > 0`). -/
  | dec (c : Bool) : MinskyOp
  /-- Zero test on counter `c` (requires counter `c = 0`). -/
  | zero (c : Bool) : MinskyOp
  deriving DecidableEq

/-- A transition `(src, op, dst)` of a two-counter Minsky machine. -/
structure MinskyTrans : Type where
  /-- Source state index. -/
  src : ℕ
  /-- Counter operation performed by the transition. -/
  op : MinskyOp
  /-- Target state index. -/
  dst : ℕ
  deriving DecidableEq

/-- A two-counter Minsky machine with states `0, ..., numStates - 1`, initial state `initState`,
halting state `haltState`, and finite transition list `trans`. -/
structure MinskyMachine : Type where
  /-- Number of control states. -/
  numStates : ℕ
  /-- Initial control state. -/
  initState : ℕ
  /-- Halting control state. -/
  haltState : ℕ
  /-- Finite list of transitions. -/
  trans : List MinskyTrans
  deriving DecidableEq

/-- Encoding equivalence for `MinskyOp`. -/
def minskyOpEquiv : MinskyOp ≃ Bool × (Bool ⊕ Unit) where
  toFun
    | .inc c => (c, .inl false)
    | .dec c => (c, .inl true)
    | .zero c => (c, .inr ())
  invFun
    | (c, .inl false) => .inc c
    | (c, .inl true) => .dec c
    | (c, .inr ()) => .zero c
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨c, b | ⟨⟩⟩
    · cases b <;> rfl
    · rfl

/-- `Primcodable` instance for `MinskyOp`. -/
instance instPrimcodableMinskyOp : Primcodable MinskyOp :=
  Primcodable.ofEquiv _ minskyOpEquiv

/-- Encoding equivalence for `MinskyTrans`. -/
def minskyTransEquiv : MinskyTrans ≃ (ℕ × MinskyOp) × ℕ where
  toFun t := ((t.src, t.op), t.dst)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `MinskyTrans`. -/
instance instPrimcodableMinskyTrans : Primcodable MinskyTrans :=
  Primcodable.ofEquiv _ minskyTransEquiv

/-- Encoding equivalence for `MinskyMachine`. -/
def minskyMachineEquiv : MinskyMachine ≃ ((ℕ × ℕ) × ℕ) × List MinskyTrans where
  toFun M := (((M.numStates, M.initState), M.haltState), M.trans)
  invFun p := ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `MinskyMachine`. -/
instance instPrimcodableMinskyMachine : Primcodable MinskyMachine :=
  Primcodable.ofEquiv _ minskyMachineEquiv

/-- A configuration `(q, v₀, v₁)` of a two-counter Minsky machine. -/
abbrev MinskyConfig : Type := ℕ × ℕ × ℕ

/-- One-step transition relation `c --t--> c'` of a two-counter Minsky machine. -/
def MinskyStep (M : MinskyMachine) (t : MinskyTrans) (c c' : MinskyConfig) : Prop :=
  t ∈ M.trans ∧ c.1 = t.src ∧ c'.1 = t.dst ∧
    match t.op with
    | .inc false => c'.2.1 = c.2.1 + 1 ∧ c'.2.2 = c.2.2
    | .inc true => c'.2.1 = c.2.1 ∧ c'.2.2 = c.2.2 + 1
    | .dec false => c.2.1 = c'.2.1 + 1 ∧ c'.2.2 = c.2.2
    | .dec true => c.2.1 = c'.2.1 ∧ c.2.2 = c'.2.2 + 1
    | .zero false => c.2.1 = 0 ∧ c'.2.1 = 0 ∧ c'.2.2 = c.2.2
    | .zero true => c.2.2 = 0 ∧ c'.2.1 = c.2.1 ∧ c'.2.2 = 0

/-- Characterization of `MinskyStep`. -/
theorem minskyStep_iff (M : MinskyMachine) (t : MinskyTrans) (c c' : MinskyConfig) :
    MinskyStep M t c c' ↔
      t ∈ M.trans ∧ c.1 = t.src ∧ c'.1 = t.dst ∧
        match t.op with
        | .inc false => c'.2.1 = c.2.1 + 1 ∧ c'.2.2 = c.2.2
        | .inc true => c'.2.1 = c.2.1 ∧ c'.2.2 = c.2.2 + 1
        | .dec false => c.2.1 = c'.2.1 + 1 ∧ c'.2.2 = c.2.2
        | .dec true => c.2.1 = c'.2.1 ∧ c.2.2 = c'.2.2 + 1
        | .zero false => c.2.1 = 0 ∧ c'.2.1 = 0 ∧ c'.2.2 = c.2.2
        | .zero true => c.2.2 = 0 ∧ c'.2.1 = c.2.1 ∧ c'.2.2 = 0 := by rfl

/-- Well-formedness predicate for a Minsky machine: valid state bounds, distinct initial and
halting states, and no transitions leaving the halting state. -/
def MinskyMachine.Valid (M : MinskyMachine) : Prop :=
  M.initState < M.numStates ∧ M.haltState < M.numStates ∧ M.initState ≠ M.haltState ∧
    ∀ t ∈ M.trans, t.src < M.numStates ∧ t.dst < M.numStates ∧ t.src ≠ M.haltState

/-- Characterization of `MinskyMachine.Valid`. -/
theorem MinskyMachine.valid_iff (M : MinskyMachine) :
    M.Valid ↔
      M.initState < M.numStates ∧ M.haltState < M.numStates ∧ M.initState ≠ M.haltState ∧
        ∀ t ∈ M.trans, t.src < M.numStates ∧ t.dst < M.numStates ∧ t.src ≠ M.haltState := by rfl

/-- Halting predicate: there exists a finite run from `(M.initState, 0, 0)` reaching
`(M.haltState, v₀, v₁)` for some `v₀, v₁ : ℕ`. -/
def MinskyMachine.Halts (M : MinskyMachine) : Prop :=
  ∃ v₀ v₁ : ℕ,
    Relation.ReflTransGen (fun c c' => ∃ t, MinskyStep M t c c')
      (M.initState, 0, 0) (M.haltState, v₀, v₁)

/-- Characterization of `MinskyMachine.Halts`. -/
theorem MinskyMachine.halts_iff (M : MinskyMachine) :
    M.Halts ↔ ∃ v₀ v₁ : ℕ,
      Relation.ReflTransGen (fun c c' => ∃ t, MinskyStep M t c c')
        (M.initState, 0, 0) (M.haltState, v₀, v₁) := by rfl

/-- Execution of an explicit transition sequence `ts` from `c` to `c'`. -/
def MinskyMachine.RunFrom (M : MinskyMachine) :
    MinskyConfig → List MinskyTrans → MinskyConfig → Prop
  | c, [], c' => c = c'
  | c, t :: ts, c' => ∃ c₁, MinskyStep M t c c₁ ∧ M.RunFrom c₁ ts c'

@[simp]
theorem MinskyMachine.runFrom_nil (M : MinskyMachine) (c c' : MinskyConfig) :
    M.RunFrom c [] c' ↔ c = c' := by rfl

@[simp]
theorem MinskyMachine.runFrom_cons (M : MinskyMachine) (c c' : MinskyConfig)
    (t : MinskyTrans) (ts : List MinskyTrans) :
    M.RunFrom c (t :: ts) c' ↔ ∃ c₁, MinskyStep M t c c₁ ∧ M.RunFrom c₁ ts c' := by rfl

theorem MinskyMachine.runFrom_append (M : MinskyMachine) {c₁ c₂ c₃ : MinskyConfig}
    {ts₁ ts₂ : List MinskyTrans} (h1 : M.RunFrom c₁ ts₁ c₂) (h2 : M.RunFrom c₂ ts₂ c₃) :
    M.RunFrom c₁ (ts₁ ++ ts₂) c₃ := by
  induction ts₁ generalizing c₁ with
  | nil => cases h1; exact h2
  | cons t ts ih =>
    obtain ⟨cm, hstep, hrest⟩ := h1
    exact ⟨cm, hstep, ih hrest⟩

/-- A valid halting transition trace of `M`. -/
def MinskyMachine.ValidRun (M : MinskyMachine) (ts : List MinskyTrans) : Prop :=
  ∃ v₀ v₁ : ℕ, M.RunFrom (M.initState, 0, 0) ts (M.haltState, v₀, v₁)

/-- Characterization of `MinskyMachine.ValidRun`. -/
theorem MinskyMachine.validRun_iff (M : MinskyMachine) (ts : List MinskyTrans) :
    M.ValidRun ts ↔ ∃ v₀ v₁ : ℕ, M.RunFrom (M.initState, 0, 0) ts (M.haltState, v₀, v₁) := by rfl

/-- `M.Halts` holds iff there exists a valid halting transition trace `ts`. -/
theorem MinskyMachine.halts_iff_exists_validRun (M : MinskyMachine) :
    M.Halts ↔ ∃ ts : List MinskyTrans, M.ValidRun ts := by
  have hiff : ∀ c c' : MinskyConfig,
      Relation.ReflTransGen (fun x y => ∃ t, MinskyStep M t x y) c c' ↔
        ∃ ts, M.RunFrom c ts c' := by
    intro c c'
    constructor
    · intro h
      induction h with
      | refl => exact ⟨[], rfl⟩
      | tail _ hstep ih =>
        obtain ⟨ts, hts⟩ := ih
        obtain ⟨t, ht⟩ := hstep
        exact ⟨ts ++ [t], M.runFrom_append hts ⟨_, ht, rfl⟩⟩
    · rintro ⟨ts, hts⟩
      induction ts generalizing c with
      | nil => cases hts; exact Relation.ReflTransGen.refl
      | cons t ts ih =>
        obtain ⟨c₁, hstep, hrest⟩ := hts
        exact Relation.ReflTransGen.head ⟨t, hstep⟩ (ih c₁ hrest)
  constructor
  · rintro ⟨v₀, v₁, h⟩
    obtain ⟨ts, hts⟩ := (hiff _ _).mp h
    exact ⟨ts, v₀, v₁, hts⟩
  · rintro ⟨ts, v₀, v₁, hts⟩
    exact ⟨v₀, v₁, (hiff _ _).mpr ⟨ts, hts⟩⟩

/-! ### Deterministic simulation framework -/

/-- Exact `k`-step iteration of a deterministic partial step function `f`. -/
@[expose] def detSteps {α : Type*} (f : α → Option α) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ a', f a = some a' ∧ detSteps f k a' b

@[simp]
theorem detSteps_zero {α : Type*} (f : α → Option α) (a b : α) :
    detSteps f 0 a b ↔ a = b := by rfl

@[simp]
theorem detSteps_succ {α : Type*} (f : α → Option α) (k : ℕ) (a b : α) :
    detSteps f (k + 1) a b ↔ ∃ a', f a = some a' ∧ detSteps f k a' b := by rfl

theorem detSteps_add {α : Type*} {f : α → Option α} {k₁ k₂ : ℕ} {a b c : α}
    (h1 : detSteps f k₁ a b) (h2 : detSteps f k₂ b c) :
    detSteps f (k₁ + k₂) a c := by
  induction k₁ generalizing a with
  | zero => cases h1; simpa using h2
  | succ k₁ ih =>
    obtain ⟨a', hs, hr⟩ := h1
    rw [Nat.succ_add]
    exact ⟨a', hs, ih hr⟩

theorem detSteps_unique {α : Type*} {f : α → Option α} {k : ℕ} {a b₁ b₂ : α}
    (h1 : detSteps f k a b₁) (h2 : detSteps f k a b₂) : b₁ = b₂ := by
  induction k generalizing a with
  | zero => exact h1.symm.trans h2
  | succ k ih =>
    obtain ⟨a₁, hs₁, hr₁⟩ := h1
    obtain ⟨a₂, hs₂, hr₂⟩ := h2
    rw [hs₁, Option.some.injEq] at hs₂
    subst hs₂
    exact ih hr₁ hr₂

theorem detSteps_split {α : Type*} {f : α → Option α} {k₁ k₂ : ℕ} {a c : α}
    (h : detSteps f (k₁ + k₂) a c) :
    ∃ b, detSteps f k₁ a b ∧ detSteps f k₂ b c := by
  induction k₁ generalizing a with
  | zero => exact ⟨a, rfl, by simpa using h⟩
  | succ k₁ ih =>
    rw [Nat.succ_add] at h
    obtain ⟨a', hs, hr⟩ := h
    obtain ⟨b, h1, h2⟩ := ih hr
    exact ⟨b, ⟨a', hs, h1⟩, h2⟩

theorem detSteps_add_inv {α : Type*} {f : α → Option α} {P : α → Prop}
    {m₁ m₂ : ℕ} {a b c : α}
    (h1 : detSteps f m₁ a b) (_h2 : detSteps f m₂ b c)
    (hi1 : ∀ j < m₁, ∀ x, detSteps f j a x → P x)
    (hi2 : ∀ j < m₂, ∀ x, detSteps f j b x → P x) :
    ∀ j < m₁ + m₂, ∀ x, detSteps f j a x → P x := by
  intro j hj x hst
  by_cases hlt : j < m₁
  · exact hi1 j hlt x hst
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    rw [hr] at hst
    obtain ⟨mid, ha, hb⟩ := detSteps_split hst
    have hmid : mid = b := detSteps_unique ha h1
    subst hmid
    exact hi2 r (by omega) x hb

/-- Core deterministic simulation theorem: if `enc` simulates each `f`-step by a nonempty `g`-path
avoiding `isHalt` at intermediate configurations, and maps halting `f`-states to `isHalt` states,
then `f` halts from `a₀` iff `g` reaches `isHalt` from `enc a₀`. -/
theorem det_sim_halts_iff {α β : Type*}
    (f : α → Option α) (g : β → Option β) (enc : α → β) (isHalt : β → Prop)
    (hhalt : ∀ a, f a = none → isHalt (enc a))
    (hstep : ∀ a a', f a = some a' →
      ∃ m > 0, detSteps g m (enc a) (enc a') ∧
        ∀ j < m, ∀ b, detSteps g j (enc a) b → ¬ isHalt b)
    (a₀ : α) :
    (∃ k a, detSteps f k a₀ a ∧ f a = none) ↔
    (∃ k b, detSteps g k (enc a₀) b ∧ isHalt b) := by
  constructor
  · rintro ⟨k, a, hst, hnone⟩
    induction k generalizing a₀ with
    | zero =>
      cases hst
      exact ⟨0, enc a, rfl, hhalt a hnone⟩
    | succ k ih =>
      obtain ⟨a₁, hf, hrest⟩ := hst
      obtain ⟨m, _, hm, _⟩ := hstep a₀ a₁ hf
      obtain ⟨k', b, hk', hb⟩ := ih a₁ hrest
      exact ⟨m + k', b, detSteps_add hm hk', hb⟩
  · rintro ⟨k, b, hst, hb⟩
    suffices ∀ n, ∀ a b, detSteps g n (enc a) b → isHalt b →
        ∃ k' ah, detSteps f k' a ah ∧ f ah = none from this k a₀ b hst hb
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hgn hbh
      cases hfa : f a with
      | none => exact ⟨0, a, rfl, hfa⟩
      | some a' =>
        obtain ⟨m, hmpos, hgm, hnohalt⟩ := hstep a a' hfa
        by_cases hlt : n < m
        · exact absurd hbh (hnohalt n hlt b hgn)
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
          rw [hr] at hgn
          obtain ⟨mid, h1, h2⟩ := detSteps_split hgn
          have hmid : mid = enc a' := detSteps_unique h1 hgm
          subst hmid
          have hrlt : r < n := by omega
          obtain ⟨k', ah, hfk, hnone⟩ := ih r hrlt a' b h2 hbh
          exact ⟨k' + 1, ah, ⟨a', hfa, hfk⟩, hnone⟩

/-! ### Deterministic three-counter programs (`CM3Prog`) -/

/-- Instruction of a deterministic three-counter program. -/
inductive CM3Instr : Type
  /-- Halt execution. -/
  | halt : CM3Instr
  /-- Increment counter `c` and jump to `next`. -/
  | inc (c : Fin 3) (next : ℕ) : CM3Instr
  /-- Decrement counter `c` and jump to `onDec` if positive, else jump to `onZero`. -/
  | branch (c : Fin 3) (onDec : ℕ) (onZero : ℕ) : CM3Instr
  deriving DecidableEq

/-- A deterministic three-counter program (indexed list of instructions). -/
abbrev CM3Prog : Type := List CM3Instr

/-- A configuration `(q, c₀, c₁, c₂)` of a three-counter program. -/
abbrev CM3Cfg : Type := ℕ × ℕ × ℕ × ℕ

/-- Encoding equivalence for `CM3Instr`. -/
def cm3InstrEquiv : CM3Instr ≃ Unit ⊕ (Fin 3 × ℕ) ⊕ (Fin 3 × ℕ × ℕ) where
  toFun
    | .halt => .inl ()
    | .inc c next => .inr (.inl (c, next))
    | .branch c onDec onZero => .inr (.inr (c, onDec, onZero))
  invFun
    | .inl () => .halt
    | .inr (.inl (c, next)) => .inc c next
    | .inr (.inr (c, onDec, onZero)) => .branch c onDec onZero
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨c, next⟩ | ⟨c, d, z⟩ <;> rfl

/-- `Primcodable` instance for `CM3Instr`. -/
instance instPrimcodableCM3Instr : Primcodable CM3Instr :=
  Primcodable.ofEquiv _ cm3InstrEquiv

/-- Read counter `c` of a three-counter configuration. -/
def cm3Get (cfg : CM3Cfg) : Fin 3 → ℕ
  | ⟨0, _⟩ => cfg.2.1
  | ⟨1, _⟩ => cfg.2.2.1
  | ⟨2, _⟩ => cfg.2.2.2

/-- Update control state `q` and counter `c` of a three-counter configuration. -/
def cm3Set (cfg : CM3Cfg) (q : ℕ) (c : Fin 3) (v : ℕ) : CM3Cfg :=
  match c with
  | ⟨0, _⟩ => (q, v, cfg.2.2.1, cfg.2.2.2)
  | ⟨1, _⟩ => (q, cfg.2.1, v, cfg.2.2.2)
  | ⟨2, _⟩ => (q, cfg.2.1, cfg.2.2.1, v)

/-- One-step deterministic transition of a three-counter program. -/
def cm3Step (P : CM3Prog) (cfg : CM3Cfg) : Option CM3Cfg :=
  match P[cfg.1]? with
  | some .halt => none
  | some (.inc c next) => some (cm3Set cfg next c (cm3Get cfg c + 1))
  | some (.branch c onDec onZero) =>
    match cm3Get cfg c with
    | 0 => some (onZero, cfg.2.1, cfg.2.2.1, cfg.2.2.2)
    | v + 1 => some (cm3Set cfg onDec c v)
  | none => none

/-- Halting predicate for a three-counter configuration. -/
def cm3IsHalt (P : CM3Prog) (cfg : CM3Cfg) : Prop :=
  P[cfg.1]? = some .halt

/-- Characterization of `cm3Step`. -/
theorem cm3Step_eq (P : CM3Prog) (cfg : CM3Cfg) :
    cm3Step P cfg =
      match P[cfg.1]? with
      | some .halt => none
      | some (.inc c next) => some (cm3Set cfg next c (cm3Get cfg c + 1))
      | some (.branch c onDec onZero) =>
        match cm3Get cfg c with
        | 0 => some (onZero, cfg.2.1, cfg.2.2.1, cfg.2.2.2)
        | v + 1 => some (cm3Set cfg onDec c v)
      | none => none := by rfl

/-- Characterization of `cm3IsHalt`. -/
theorem cm3IsHalt_iff (P : CM3Prog) (cfg : CM3Cfg) :
    cm3IsHalt P cfg ↔ P[cfg.1]? = some .halt := by rfl

/-- Characterization of `cm3Get` on counter 0. -/
theorem cm3Get_zero (cfg : CM3Cfg) : cm3Get cfg 0 = cfg.2.1 := by rfl

/-- Characterization of `cm3Get` on counter 1. -/
theorem cm3Get_one (cfg : CM3Cfg) : cm3Get cfg 1 = cfg.2.2.1 := by rfl

/-- Characterization of `cm3Get` on counter 2. -/
theorem cm3Get_two (cfg : CM3Cfg) : cm3Get cfg 2 = cfg.2.2.2 := by rfl

/-- Characterization of `cm3Set` on counter 0. -/
theorem cm3Set_zero (cfg : CM3Cfg) (q v : ℕ) :
    cm3Set cfg q 0 v = (q, v, cfg.2.2.1, cfg.2.2.2) := by rfl

/-- Characterization of `cm3Set` on counter 1. -/
theorem cm3Set_one (cfg : CM3Cfg) (q v : ℕ) :
    cm3Set cfg q 1 v = (q, cfg.2.1, v, cfg.2.2.2) := by rfl

/-- Characterization of `cm3Set` on counter 2. -/
theorem cm3Set_two (cfg : CM3Cfg) (q v : ℕ) :
    cm3Set cfg q 2 v = (q, cfg.2.1, cfg.2.2.1, v) := by rfl

/-- Updating any counter sets the control state to `q`. -/
theorem cm3Set_fst (cfg : CM3Cfg) (q : ℕ) (c : Fin 3) (v : ℕ) :
    (cm3Set cfg q c v).1 = q := by
  rcases c with ⟨_ | _ | _ | _, hc⟩
  · rfl
  · rfl
  · rfl
  · omega

/-- Well-formedness of a `CM3Prog`: non-empty and all jump targets are in-bounds. -/
def cm3ProgValid (P : CM3Prog) : Prop :=
  0 < P.length ∧
  ∀ q < P.length,
    match P[q]?.getD .halt with
    | .halt => True
    | .inc _ next => next < P.length
    | .branch _ onDec onZero => onDec < P.length ∧ onZero < P.length

/-- Characterization of `cm3ProgValid`. -/
theorem cm3ProgValid_iff (P : CM3Prog) :
    cm3ProgValid P ↔
      0 < P.length ∧
      ∀ q < P.length,
        match P[q]?.getD .halt with
        | .halt => True
        | .inc _ next => next < P.length
        | .branch _ onDec onZero => onDec < P.length ∧ onZero < P.length := by rfl


/-- Primitive recursiveness of `MinskyOp.inc`. -/
theorem MinskyOp.primrec_inc {α : Type*} [Primcodable α] {fc : α → Bool} (hc : Primrec fc) :
    Primrec fun a => MinskyOp.inc (fc a) :=
  (Primrec.of_equiv_symm (e := minskyOpEquiv)).comp
    (Primrec.pair hc (Primrec.const (.inl false : Bool ⊕ Unit)))

/-- Primitive recursiveness of `MinskyOp.dec`. -/
theorem MinskyOp.primrec_dec {α : Type*} [Primcodable α] {fc : α → Bool} (hc : Primrec fc) :
    Primrec fun a => MinskyOp.dec (fc a) :=
  (Primrec.of_equiv_symm (e := minskyOpEquiv)).comp
    (Primrec.pair hc (Primrec.const (.inl true : Bool ⊕ Unit)))

/-- Primitive recursiveness of `MinskyOp.zero`. -/
theorem MinskyOp.primrec_zero {α : Type*} [Primcodable α] {fc : α → Bool} (hc : Primrec fc) :
    Primrec fun a => MinskyOp.zero (fc a) :=
  (Primrec.of_equiv_symm (e := minskyOpEquiv)).comp
    (Primrec.pair hc (Primrec.const (.inr () : Bool ⊕ Unit)))

/-- Primitive recursiveness of `MinskyTrans.mk`. -/
theorem MinskyTrans.primrec_mk {α : Type*} [Primcodable α]
    {fs fd : α → ℕ} {fo : α → MinskyOp}
    (hs : Primrec fs) (ho : Primrec fo) (hd : Primrec fd) :
    Primrec fun a => MinskyTrans.mk (fs a) (fo a) (fd a) :=
  (Primrec.of_equiv_symm (e := minskyTransEquiv)).comp (Primrec.pair (Primrec.pair hs ho) hd)

/-- Primitive recursiveness of `MinskyMachine.mk`. -/
theorem MinskyMachine.primrec_mk {α : Type*} [Primcodable α]
    {fn hi hh : α → ℕ} {ht : α → List MinskyTrans}
    (hfn : Primrec fn) (hhi : Primrec hi) (hhh : Primrec hh) (hht : Primrec ht) :
    Primrec fun a => MinskyMachine.mk (fn a) (hi a) (hh a) (ht a) :=
  (Primrec.of_equiv_symm (e := minskyMachineEquiv)).comp
    (Primrec.pair (Primrec.pair (Primrec.pair hfn hhi) hhh) hht)

/-- Primitive recursiveness of `MinskyMachine.numStates`. -/
theorem MinskyMachine.primrec_numStates : Primrec MinskyMachine.numStates :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
    (Primrec.of_equiv (e := minskyMachineEquiv))))

/-- Primitive recursiveness of `MinskyMachine.initState`. -/
theorem MinskyMachine.primrec_initState : Primrec MinskyMachine.initState :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
    (Primrec.of_equiv (e := minskyMachineEquiv))))

/-- Primitive recursiveness of `MinskyMachine.haltState`. -/
theorem MinskyMachine.primrec_haltState : Primrec MinskyMachine.haltState :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := minskyMachineEquiv)))

/-- Primitive recursiveness of `MinskyMachine.trans`. -/
theorem MinskyMachine.primrec_trans : Primrec MinskyMachine.trans :=
  Primrec.snd.comp (Primrec.of_equiv (e := minskyMachineEquiv))

/-- Primitive recursiveness of `MinskyTrans.src`. -/
theorem MinskyTrans.primrec_src : Primrec MinskyTrans.src :=
  Primrec.fst.comp (Primrec.fst.comp (Primrec.of_equiv (e := minskyTransEquiv)))

/-- Primitive recursiveness of `MinskyTrans.op`. -/
theorem MinskyTrans.primrec_op : Primrec MinskyTrans.op :=
  Primrec.snd.comp (Primrec.fst.comp (Primrec.of_equiv (e := minskyTransEquiv)))

/-- Primitive recursiveness of `MinskyTrans.dst`. -/
theorem MinskyTrans.primrec_dst : Primrec MinskyTrans.dst :=
  Primrec.snd.comp (Primrec.of_equiv (e := minskyTransEquiv))

/-- Primitive recursiveness of `CM3Instr.inc`. -/
theorem CM3Instr.primrec_inc {α : Type*} [Primcodable α] {fc : α → Fin 3} {fn : α → ℕ}
    (hc : Primrec fc) (hn : Primrec fn) : Primrec fun a => CM3Instr.inc (fc a) (fn a) :=
  (Primrec.of_equiv_symm (e := cm3InstrEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInl.comp (Primrec.pair hc hn)))

/-- Primitive recursiveness of `CM3Instr.branch`. -/
theorem CM3Instr.primrec_branch {α : Type*} [Primcodable α]
    {fc : α → Fin 3} {fd fz : α → ℕ} (hc : Primrec fc) (hd : Primrec fd) (hz : Primrec fz) :
    Primrec fun a => CM3Instr.branch (fc a) (fd a) (fz a) :=
  (Primrec.of_equiv_symm (e := cm3InstrEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.pair hc (Primrec.pair hd hz))))

/-- Primitive recursiveness of pattern matching on `CM3Instr`. -/
theorem CM3Instr.primrec_casesOn {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → CM3Instr} {zh : α → β} {zi : α → Fin 3 × ℕ → β} {zb : α → Fin 3 × ℕ × ℕ → β}
    (hf : Primrec f) (hh : Primrec zh) (hi : Primrec₂ zi) (hb : Primrec₂ zb) :
    Primrec fun a => match f a with
      | .halt => zh a
      | .inc c next => zi a (c, next)
      | .branch c onDec onZero => zb a (c, onDec, onZero) := by
  have hright : Primrec₂ fun (p : α × (Unit ⊕ (Fin 3 × ℕ) ⊕ (Fin 3 × ℕ × ℕ)))
      (r : (Fin 3 × ℕ) ⊕ (Fin 3 × ℕ × ℕ)) =>
      Sum.casesOn (motive := fun _ => β) r (fun x => zi p.1 x) (fun y => zb p.1 y) := by
    change Primrec fun q : (α × (Unit ⊕ (Fin 3 × ℕ) ⊕ (Fin 3 × ℕ × ℕ))) ×
        ((Fin 3 × ℕ) ⊕ (Fin 3 × ℕ × ℕ)) =>
      Sum.casesOn (motive := fun _ => β) q.2 (fun x => zi q.1.1 x) (fun y => zb q.1.1 y)
    exact Primrec.sumCasesOn Primrec.snd
      (hi.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
      (hb.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
  have hsum : Primrec fun p : α × (Unit ⊕ (Fin 3 × ℕ) ⊕ (Fin 3 × ℕ × ℕ)) =>
      match cm3InstrEquiv.symm p.2 with
      | .halt => zh p.1
      | .inc c next => zi p.1 (c, next)
      | .branch c onDec onZero => zb p.1 (c, onDec, onZero) := by
    refine (Primrec.sumCasesOn (f := fun p : α × (Unit ⊕ (Fin 3 × ℕ) ⊕ (Fin 3 × ℕ × ℕ)) => p.2)
      Primrec.snd (hh.comp (Primrec.fst.comp Primrec.fst)).to₂ hright).of_eq fun p => ?_
    rcases p with ⟨a, ⟨⟩ | ⟨c, n⟩ | ⟨c, d, z⟩⟩ <;> rfl
  exact (hsum.comp
    (Primrec.pair Primrec.id ((Primrec.of_equiv (e := cm3InstrEquiv)).comp hf))).of_eq
    fun a => by cases f a <;> rfl

end Papers.arxiv_2307_04499
