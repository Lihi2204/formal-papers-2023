module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andoni Rodríguez, Cesar Sanchez, "From
   Realizability Modulo Theories to Synthesis Modulo Theories Part 1: Dynamic approach",
   arXiv:2310.07904, https://arxiv.org/abs/2310.07904. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.DA.Basic
public import Papers.arxiv_2310_07904.LTL

/-!
# Reactive Games, Mealy Controllers, and LTL Realizability

Causal reactive strategies, deterministic Mealy controllers extending `Cslib.Automata.DA`, and
reactive realizability / synthesis for general LTL, Boolean LTL, and first-order `LTL_T`,
following Sections 1–3 of `arXiv:2310.07904` (`main.tex`).

## Main definitions

* `Papers.arxiv_2310_07904.ReactiveStrategy`: causal Mealy reactive strategy mapping strict
  past environment inputs and the current environment input to a system output.
* `Papers.arxiv_2310_07904.MealyMachine`: state-based deterministic Mealy controller extending
  `Cslib.Automata.DA`.
* `Papers.arxiv_2310_07904.IsRealizable`, `Papers.arxiv_2310_07904.boolAtomEval`,
  `Papers.arxiv_2310_07904.IsBoolRealizable`,
  `Papers.arxiv_2310_07904.LTLTFormula.IsRealizable`: reactive realizability predicates.

## Main results

* `Papers.arxiv_2310_07904.ReactiveStrategy.play_snd_congr`: causality of reactive strategies.
* `Papers.arxiv_2310_07904.MealyMachine.toStrategy_play_eq`,
  `Papers.arxiv_2310_07904.ReactiveStrategy.toMealy_play_eq`: exact play equivalence between
  causal reactive strategies and deterministic Mealy controllers.
* `Papers.arxiv_2310_07904.isRealizable_iff_exists_mealy`: a specification is realizable by a
  causal reactive strategy if and only if it is realized by a deterministic Mealy controller.
-/

public section

namespace Papers.arxiv_2310_07904

open Cslib FirstOrder

universe u v w u₁ u₂ u₃

/-- A causal (Mealy) reactive strategy for the system against an environment playing values in `E`:
at timestep `t`, given the strict history `env.take t : List E` and the current environment input
`env t : E`, the strategy selects a system output in `S`. -/
@[ext]
structure ReactiveStrategy (E : Type u) (S : Type v) : Type (max u v) where
  /-- Reaction function from strict past environment inputs and current input to system output. -/
  react : List E → E → S

namespace ReactiveStrategy

variable {E : Type u} {S : Type v}

/-- The infinite play induced by a system strategy `ρ` against an environment trace `env`. -/
def play (ρ : ReactiveStrategy E S) (env : ωSequence E) : ωSequence (E × S) :=
  ⟨fun t ↦ (env t, ρ.react (env.take t) (env t))⟩

/-- Evaluation of a strategy play at timestep `t`. -/
theorem play_apply (ρ : ReactiveStrategy E S) (env : ωSequence E) (t : ℕ) :
    ρ.play env t = (env t, ρ.react (env.take t) (env t)) := by rfl

@[simp]
theorem play_fst (ρ : ReactiveStrategy E S) (env : ωSequence E) (t : ℕ) :
    (ρ.play env t).1 = env t := by rfl

@[simp]
theorem play_snd (ρ : ReactiveStrategy E S) (env : ωSequence E) (t : ℕ) :
    (ρ.play env t).2 = ρ.react (env.take t) (env t) := by rfl

/-- Causality: if two environment traces agree up through timestep `t`, then a reactive strategy
produces the exact same system output at timestep `t`. -/
theorem play_snd_congr (ρ : ReactiveStrategy E S) {env₁ env₂ : ωSequence E} {t : ℕ}
    (h : ∀ j ≤ t, env₁ j = env₂ j) :
    (ρ.play env₁ t).2 = (ρ.play env₂ t).2 := by
  have htake : env₁.take t = env₂.take t := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      have hlt : i < t := by simpa using hi₁
      simp [ωSequence.take_get, h i (Nat.le_of_lt hlt)]
  simp only [play_snd, htake, h t le_rfl]

/-- A memoryless reactive strategy depending only on the current environment input. -/
def memoryless (f : E → S) : ReactiveStrategy E S where
  react _ e := f e

/-- Play of a memoryless reactive strategy at timestep `t`. -/
theorem memoryless_play_snd (f : E → S) (env : ωSequence E) (t : ℕ) :
    (memoryless f).play env t = (env t, f (env t)) := by rfl

/-- A constant reactive strategy always emitting `s : S`. -/
def const (s : S) : ReactiveStrategy E S :=
  memoryless (fun _ ↦ s)

/-- Play of a constant reactive strategy at timestep `t`. -/
theorem const_play (s : S) (env : ωSequence E) (t : ℕ) :
    (const s).play env t = (env t, s) := by rfl

end ReactiveStrategy

/-- A deterministic Mealy controller with state space `State`, input alphabet `InSym`, and output
alphabet `OutSym`, extending `Cslib.Automata.DA`. -/
@[ext]
structure MealyMachine (State : Type w) (InSym : Type u) (OutSym : Type v) :
    Type (max u v w) extends Automata.DA State InSym where
  /-- Output emitted upon reading an input symbol from the current state. -/
  out : State → InSym → OutSym

namespace MealyMachine

variable {Q : Type w} {E : Type u} {S : Type v}

/-- Output sequence produced by a Mealy controller `M` on an infinite input sequence `env`. -/
def outSeq (M : MealyMachine Q E S) (env : ωSequence E) : ωSequence S :=
  ⟨fun t ↦ M.out (M.run env t) (env t)⟩

/-- Infinite input-output play produced by a Mealy controller `M` on `env`. -/
def play (M : MealyMachine Q E S) (env : ωSequence E) : ωSequence (E × S) :=
  ⟨fun t ↦ (env t, M.out (M.run env t) (env t))⟩

@[simp]
theorem outSeq_apply (M : MealyMachine Q E S) (env : ωSequence E) (t : ℕ) :
    M.outSeq env t = M.out (M.run env t) (env t) := by rfl

/-- Evaluation of a Mealy controller play at timestep `t`. -/
theorem play_apply (M : MealyMachine Q E S) (env : ωSequence E) (t : ℕ) :
    M.play env t = (env t, M.out (M.run env t) (env t)) := by rfl

@[simp]
theorem play_fst (M : MealyMachine Q E S) (env : ωSequence E) (t : ℕ) :
    (M.play env t).1 = env t := by rfl

@[simp]
theorem play_snd (M : MealyMachine Q E S) (env : ωSequence E) (t : ℕ) :
    (M.play env t).2 = M.out (M.run env t) (env t) := by rfl

/-- The causal reactive strategy induced by a deterministic Mealy controller `M`. -/
def toStrategy (M : MealyMachine Q E S) : ReactiveStrategy E S where
  react hist e := M.out (M.mtr M.start hist) e

/-- Every Mealy controller induces the exact same infinite plays as its causal reactive strategy. -/
theorem toStrategy_play_eq (M : MealyMachine Q E S) (env : ωSequence E) :
    M.toStrategy.play env = M.play env := by
  ext t
  · rfl
  · simp only [ReactiveStrategy.play_snd, toStrategy, play_snd]
    have htake : env.take t = env.extract 0 t := by
      simp [ωSequence.extract_eq_drop_take]
    rw [htake, Automata.DA.mtr_extract_eq_run]

/-- Memoryless one-state Mealy controller implementing `f : E → S`. -/
def memoryless (f : E → S) : MealyMachine PUnit E S where
  start := PUnit.unit
  tr _ _ := PUnit.unit
  out _ e := f e

/-- Play of a memoryless Mealy controller at timestep `t`. -/
theorem memoryless_play (f : E → S) (env : ωSequence E) (t : ℕ) :
    (memoryless f).play env t = (env t, f (env t)) := by rfl

/-- Constant one-state Mealy controller always emitting `s : S`. -/
def const (s : S) : MealyMachine PUnit E S :=
  memoryless (fun _ ↦ s)

/-- Play of a constant Mealy controller at timestep `t`. -/
theorem const_play (s : S) (env : ωSequence E) (t : ℕ) :
    (const s).play env t = (env t, s) := by rfl

end MealyMachine

/-- Canonical Mealy controller realization of any causal reactive strategy `ρ`, using the list of
past environment inputs as state. -/
def ReactiveStrategy.toMealy {E : Type u} {S : Type v} (ρ : ReactiveStrategy E S) :
    MealyMachine (List E) E S where
  start := []
  tr hist e := hist ++ [e]
  out hist e := ρ.react hist e

@[simp]
theorem ReactiveStrategy.toMealy_out {E : Type u} {S : Type v} (ρ : ReactiveStrategy E S)
    (hist : List E) (e : E) :
    ρ.toMealy.out hist e = ρ.react hist e := by rfl

/-- The state of `ρ.toMealy` at timestep `t` is the prefix `env.take t`. -/
theorem ReactiveStrategy.toMealy_run_eq_take {E : Type u} {S : Type v}
    (ρ : ReactiveStrategy E S) (env : ωSequence E) (t : ℕ) :
    ρ.toMealy.run env t = env.take t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Automata.DA.run_succ, ih]
    change env.take t ++ [env t] = env.take (t + 1)
    exact ωSequence.concat_take_get

/-- `ρ.toMealy` produces the exact same infinite plays as `ρ`. -/
theorem ReactiveStrategy.toMealy_play_eq {E : Type u} {S : Type v}
    (ρ : ReactiveStrategy E S) (env : ωSequence E) :
    ρ.toMealy.play env = ρ.play env := by
  ext t
  · rfl
  · simp only [MealyMachine.play_snd, ReactiveStrategy.play_snd, toMealy_run_eq_take]
    rfl

section Realizability

variable {E : Type u} {S : Type v} {Q : Type w} {Atom : Type u₁}

/-- A reactive strategy `ρ` realizes `φ` under `eval` if every play induced by `ρ` against any
environment trace satisfies `φ`. -/
def ReactiveStrategy.Realizes (eval : E × S → Atom → Prop) (ρ : ReactiveStrategy E S)
    (φ : LTLFormula Atom) : Prop :=
  ∀ env : ωSequence E, LTLFormula.Satisfies eval (ρ.play env) φ

/-- A deterministic Mealy controller `M` realizes `φ` under `eval` if every play it induces
against any environment trace satisfies `φ`. -/
def MealyMachine.Realizes (eval : E × S → Atom → Prop) (M : MealyMachine Q E S)
    (φ : LTLFormula Atom) : Prop :=
  ∀ env : ωSequence E, LTLFormula.Satisfies eval (M.play env) φ

/-- An LTL specification `φ` is realizable under `eval` if there exists a causal reactive strategy
realizing `φ`. -/
def IsRealizable (eval : E × S → Atom → Prop) (φ : LTLFormula Atom) : Prop :=
  ∃ ρ : ReactiveStrategy E S, ρ.Realizes eval φ

/-- Characterization of `ReactiveStrategy.Realizes`. -/
theorem ReactiveStrategy.realizes_iff (eval : E × S → Atom → Prop) (ρ : ReactiveStrategy E S)
    (φ : LTLFormula Atom) :
    ρ.Realizes eval φ ↔ ∀ env : ωSequence E, LTLFormula.Satisfies eval (ρ.play env) φ := by rfl

/-- Characterization of `MealyMachine.Realizes`. -/
theorem MealyMachine.realizes_iff (eval : E × S → Atom → Prop) (M : MealyMachine Q E S)
    (φ : LTLFormula Atom) :
    M.Realizes eval φ ↔ ∀ env : ωSequence E, LTLFormula.Satisfies eval (M.play env) φ := by rfl

/-- Characterization of `IsRealizable`. -/
theorem isRealizable_iff (eval : E × S → Atom → Prop) (φ : LTLFormula Atom) :
    IsRealizable eval φ ↔ ∃ ρ : ReactiveStrategy E S, ρ.Realizes eval φ := by rfl

/-- A Mealy controller realizes `φ` if and only if its induced reactive strategy does. -/
theorem MealyMachine.realizes_iff_toStrategy (eval : E × S → Atom → Prop)
    (M : MealyMachine Q E S) (φ : LTLFormula Atom) :
    M.Realizes eval φ ↔ M.toStrategy.Realizes eval φ := by
  simp only [MealyMachine.Realizes, ReactiveStrategy.Realizes, M.toStrategy_play_eq]

/-- Any Mealy controller realizing `φ` witnesses realizability of `φ`. -/
theorem isRealizable_of_mealy {eval : E × S → Atom → Prop} {M : MealyMachine Q E S}
    {φ : LTLFormula Atom} (hM : M.Realizes eval φ) : IsRealizable eval φ :=
  ⟨M.toStrategy, (M.realizes_iff_toStrategy eval φ).mp hM⟩

/-- Equivalence between realizability by a causal reactive strategy and realizability by a
deterministic Mealy controller. -/
theorem isRealizable_iff_exists_mealy (eval : E × S → Atom → Prop) (φ : LTLFormula Atom) :
    IsRealizable eval φ ↔ ∃ (Q : Type u) (M : MealyMachine Q E S), M.Realizes eval φ := by
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨List E, ρ.toMealy, fun env ↦ ?_⟩
    rw [ρ.toMealy_play_eq]
    exact hρ env
  · rintro ⟨_, M, hM⟩
    exact isRealizable_of_mealy hM

/-- Standard Boolean valuation evaluator for propositional reactive LTL over environment Boolean
variables `EnvVar` and system Boolean variables `SysVar`. -/
def boolAtomEval {EnvVar : Type u} {SysVar : Type v}
    (p : (EnvVar → Bool) × (SysVar → Bool)) : EnvVar ⊕ SysVar → Prop
  | .inl e => p.1 e = true
  | .inr s => p.2 s = true

@[simp]
theorem boolAtomEval_inl {EnvVar : Type u} {SysVar : Type v}
    (p : (EnvVar → Bool) × (SysVar → Bool)) (k : EnvVar) :
    boolAtomEval p (.inl k) ↔ p.1 k = true := by rfl

@[simp]
theorem boolAtomEval_inr {EnvVar : Type u} {SysVar : Type v}
    (p : (EnvVar → Bool) × (SysVar → Bool)) (i : SysVar) :
    boolAtomEval p (.inr i) ↔ p.2 i = true := by rfl

/-- Reactive realizability for purely Boolean LTL specifications. -/
def IsBoolRealizable {EnvVar : Type u} {SysVar : Type v}
    (φ : LTLFormula (EnvVar ⊕ SysVar)) : Prop :=
  IsRealizable boolAtomEval φ

/-- Characterization of `IsBoolRealizable`. -/
theorem isBoolRealizable_iff {EnvVar : Type u} {SysVar : Type v}
    (φ : LTLFormula (EnvVar ⊕ SysVar)) :
    IsBoolRealizable φ ↔ IsRealizable boolAtomEval φ := by rfl

end Realizability

section FirstOrderRealizability

/-- A causal strategy `ρ` realizes an `LTL_T` specification `φ` over an `L.Structure M`. -/
def LTLTFormula.Realizes {L : FirstOrder.Language.{u₁, u₂}} {X : Type u} {Y : Type v}
    (M : Type u₃) [L.Structure M] (ρ : ReactiveStrategy (X → M) (Y → M))
    (φ : LTLTFormula L X Y) : Prop :=
  ρ.Realizes (foAtomEval M) φ

/-- Characterization of `LTLTFormula.Realizes`. -/
theorem LTLTFormula.realizes_iff {L : FirstOrder.Language.{u₁, u₂}} {X : Type u} {Y : Type v}
    (M : Type u₃) [L.Structure M] (ρ : ReactiveStrategy (X → M) (Y → M))
    (φ : LTLTFormula L X Y) :
    LTLTFormula.Realizes M ρ φ ↔
      ∀ env : ωSequence (X → M), LTLTFormula.Satisfies M (ρ.play env) φ := by
  simp only [Realizes, ReactiveStrategy.realizes_iff, LTLTFormula.satisfies_iff]

/-- A Mealy controller `ctrl` realizes an `LTL_T` specification `φ` over an `L.Structure M`. -/
def LTLTFormula.MealyRealizes {L : FirstOrder.Language.{u₁, u₂}} {X : Type u} {Y : Type v}
    {Q : Type w} (M : Type u₃) [L.Structure M] (ctrl : MealyMachine Q (X → M) (Y → M))
    (φ : LTLTFormula L X Y) : Prop :=
  ctrl.Realizes (foAtomEval M) φ

/-- Characterization of `LTLTFormula.MealyRealizes`. -/
theorem LTLTFormula.mealyRealizes_iff {L : FirstOrder.Language.{u₁, u₂}} {X : Type u} {Y : Type v}
    {Q : Type w} (M : Type u₃) [L.Structure M] (ctrl : MealyMachine Q (X → M) (Y → M))
    (φ : LTLTFormula L X Y) :
    LTLTFormula.MealyRealizes M ctrl φ ↔
      ∀ env : ωSequence (X → M), LTLTFormula.Satisfies M (ctrl.play env) φ := by
  simp only [MealyRealizes, MealyMachine.realizes_iff, LTLTFormula.satisfies_iff]

/-- Realizability of an `LTL_T` specification `φ` in a first-order `L.Structure M`. -/
def LTLTFormula.IsRealizable {L : FirstOrder.Language.{u₁, u₂}} {X : Type u} {Y : Type v}
    (M : Type u₃) [L.Structure M] (φ : LTLTFormula L X Y) : Prop :=
  Papers.arxiv_2310_07904.IsRealizable (foAtomEval M) φ

/-- Characterization of `LTLTFormula.IsRealizable`. -/
theorem LTLTFormula.isRealizable_iff {L : FirstOrder.Language.{u₁, u₂}} {X : Type u} {Y : Type v}
    (M : Type u₃) [L.Structure M] (φ : LTLTFormula L X Y) :
    LTLTFormula.IsRealizable M φ ↔
      ∃ ρ : ReactiveStrategy (X → M) (Y → M), LTLTFormula.Realizes M ρ φ := by rfl

/-- A Mealy controller realizing `φ` in `M` witnesses `LTLTFormula.IsRealizable M φ`. -/
theorem LTLTFormula.isRealizable_of_mealy {L : FirstOrder.Language.{u₁, u₂}} {X : Type u}
    {Y : Type v} {Q : Type w} {M : Type u₃} [L.Structure M]
    {ctrl : MealyMachine Q (X → M) (Y → M)} {φ : LTLTFormula L X Y}
    (hctrl : LTLTFormula.MealyRealizes M ctrl φ) :
    LTLTFormula.IsRealizable M φ :=
  Papers.arxiv_2310_07904.isRealizable_of_mealy hctrl

/-- An `LTL_T` specification is realizable in `M` if and only if some Mealy controller realizes
it in `M`. -/
theorem LTLTFormula.isRealizable_iff_exists_mealy {L : FirstOrder.Language.{u₁, u₂}} {X : Type u}
    {Y : Type v} (M : Type u₃) [L.Structure M] (φ : LTLTFormula L X Y) :
    LTLTFormula.IsRealizable M φ ↔
      ∃ (Q : Type (max u u₃)) (ctrl : MealyMachine Q (X → M) (Y → M)),
        LTLTFormula.MealyRealizes M ctrl φ :=
  Papers.arxiv_2310_07904.isRealizable_iff_exists_mealy (foAtomEval M) φ

end FirstOrderRealizability

end Papers.arxiv_2310_07904
