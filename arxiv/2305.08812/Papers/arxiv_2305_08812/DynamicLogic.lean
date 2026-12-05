module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Strauss, Stefan Mitsch, "Slow Down,
   Move Over: A Case Study in Formal Verification, Refinement, and Testing of the
   Responsibility-Sensitive Safety Model for Self-Driving Cars", arXiv:2305.08812,
   https://arxiv.org/abs/2305.08812. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Relation

import Mathlib.Data.Set.Basic

/-!
# Differential Dynamic Logic, Differential Refinement Logic, and ModelPlex Foundations

This module defines the syntax and Kripke semantics of differential dynamic logic (`dL`),
differential refinement logic (`dRL`), and the ModelPlex runtime monitor soundness principle
used in Megan Strauss and Stefan Mitsch, *"Slow Down, Move Over: A Case Study in Formal
Verification, Refinement, and Testing of the Responsibility-Sensitive Safety Model for
Self-Driving Cars"* (`arXiv:2305.08812`, Sections 2.2--2.4).

Continuous evolutions `{x' = f(x) & Q}` are given their standard mathematical ODE semantics
via `HasDerivWithinAt` on closed intervals `[0, r]`, and hybrid program transitions are packaged
into a `Cslib.LTS`.

## Main definitions

- `Papers.arxiv_2305_08812.State`: real-valued variable assignments `V → ℝ`.
- `Papers.arxiv_2305_08812.Term`, `Papers.arxiv_2305_08812.Formula`,
  `Papers.arxiv_2305_08812.HP`: `dL` terms, formulas, and hybrid programs.
- `Papers.arxiv_2305_08812.evalTerm`, `Papers.arxiv_2305_08812.evalFormula`,
  `Papers.arxiv_2305_08812.evalHP`: Kripke semantics of `dL`.
- `Papers.arxiv_2305_08812.dLLTS`: `Cslib.LTS` transition system for hybrid programs.
- `Papers.arxiv_2305_08812.HP.Refines`, `Papers.arxiv_2305_08812.HP.RefinesUnder`:
  global and contextual `dRL` refinement relations.

## Main results

- `Papers.arxiv_2305_08812.loop_invariant_rule`: the `dL` loop invariant (`LI`) rule.
- `Papers.arxiv_2305_08812.safety_transfer_under`: `dRL` safety transfer (`[β]P → [α]P`).
- `Papers.arxiv_2305_08812.modelPlex_safety_transfer`: offline-to-online ModelPlex soundness.
- `Papers.arxiv_2305_08812.modelPlex_monitorSpec_iff`: characterization of reachability by
  the diamond monitor specification `⟨α⟩(⋀_{x ∈ BV} x = x⁺)`.
-/

public section

namespace Papers.arxiv_2305_08812

universe u

/-- A `dL` state assigning a real number to each variable in `V`. -/
abbrev State (V : Type u) : Type u := V → ℝ

/-- Binary comparison operators in `dL` and Python formulas (`<, ≤, =, ≠, ≥, >`). -/
inductive CmpOp where
  /-- Strict less-than (`<`). -/
  | lt : CmpOp
  /-- Less-than-or-equal (`≤`). -/
  | le : CmpOp
  /-- Equality (`=`). -/
  | eq : CmpOp
  /-- Disequality (`≠`). -/
  | ne : CmpOp
  /-- Greater-than-or-equal (`≥`). -/
  | ge : CmpOp
  /-- Strict greater-than (`>`). -/
  | gt : CmpOp
  deriving DecidableEq, Repr

/-- Real-valued semantics of a comparison operator. -/
def CmpOp.eval : CmpOp → ℝ → ℝ → Prop
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .ge, a, b => a ≥ b
  | .gt, a, b => a > b

@[simp]
theorem CmpOp.eval_lt (a b : ℝ) : CmpOp.lt.eval a b ↔ a < b := by rfl

@[simp]
theorem CmpOp.eval_le (a b : ℝ) : CmpOp.le.eval a b ↔ a ≤ b := by rfl

@[simp]
theorem CmpOp.eval_eq (a b : ℝ) : CmpOp.eq.eval a b ↔ a = b := by rfl

@[simp]
theorem CmpOp.eval_ne (a b : ℝ) : CmpOp.ne.eval a b ↔ a ≠ b := by rfl

@[simp]
theorem CmpOp.eval_ge (a b : ℝ) : CmpOp.ge.eval a b ↔ a ≥ b := by rfl

@[simp]
theorem CmpOp.eval_gt (a b : ℝ) : CmpOp.gt.eval a b ↔ a > b := by rfl

/-- Arithmetic terms of differential dynamic logic (`dL`), supporting real literals, variables,
field operations, real exponentiation, and interpreted `min`, `max`, and `abs`. -/
inductive Term (V : Type u) : Type u where
  /-- Real number literal. -/
  | lit : ℝ → Term V
  /-- Variable lookup. -/
  | var : V → Term V
  /-- Unary negation. -/
  | neg : Term V → Term V
  /-- Addition. -/
  | add : Term V → Term V → Term V
  /-- Subtraction. -/
  | sub : Term V → Term V → Term V
  /-- Multiplication. -/
  | mul : Term V → Term V → Term V
  /-- Division. -/
  | div : Term V → Term V → Term V
  /-- Real exponentiation (`a ^ b`). -/
  | pow : Term V → Term V → Term V
  /-- Minimum of two terms. -/
  | min : Term V → Term V → Term V
  /-- Maximum of two terms. -/
  | max : Term V → Term V → Term V
  /-- Absolute value. -/
  | abs : Term V → Term V

/-- Value `ω⟦θ⟧` of a `dL` term `θ` in state `ω`. -/
noncomputable def evalTerm {V : Type u} (ω : State V) : Term V → ℝ
  | .lit r => r
  | .var x => ω x
  | .neg e => -evalTerm ω e
  | .add e₁ e₂ => evalTerm ω e₁ + evalTerm ω e₂
  | .sub e₁ e₂ => evalTerm ω e₁ - evalTerm ω e₂
  | .mul e₁ e₂ => evalTerm ω e₁ * evalTerm ω e₂
  | .div e₁ e₂ => evalTerm ω e₁ / evalTerm ω e₂
  | .pow e₁ e₂ => Real.rpow (evalTerm ω e₁) (evalTerm ω e₂)
  | .min e₁ e₂ => Min.min (evalTerm ω e₁) (evalTerm ω e₂)
  | .max e₁ e₂ => Max.max (evalTerm ω e₁) (evalTerm ω e₂)
  | .abs e => |evalTerm ω e|

@[simp]
theorem evalTerm_lit {V : Type u} (ω : State V) (r : ℝ) :
    evalTerm ω (.lit r) = r := by rfl

@[simp]
theorem evalTerm_var {V : Type u} (ω : State V) (x : V) :
    evalTerm ω (.var x) = ω x := by rfl

@[simp]
theorem evalTerm_neg {V : Type u} (ω : State V) (e : Term V) :
    evalTerm ω (.neg e) = -evalTerm ω e := by rfl

@[simp]
theorem evalTerm_add {V : Type u} (ω : State V) (e₁ e₂ : Term V) :
    evalTerm ω (.add e₁ e₂) = evalTerm ω e₁ + evalTerm ω e₂ := by rfl

@[simp]
theorem evalTerm_sub {V : Type u} (ω : State V) (e₁ e₂ : Term V) :
    evalTerm ω (.sub e₁ e₂) = evalTerm ω e₁ - evalTerm ω e₂ := by rfl

@[simp]
theorem evalTerm_mul {V : Type u} (ω : State V) (e₁ e₂ : Term V) :
    evalTerm ω (.mul e₁ e₂) = evalTerm ω e₁ * evalTerm ω e₂ := by rfl

@[simp]
theorem evalTerm_div {V : Type u} (ω : State V) (e₁ e₂ : Term V) :
    evalTerm ω (.div e₁ e₂) = evalTerm ω e₁ / evalTerm ω e₂ := by rfl

@[simp]
theorem evalTerm_pow {V : Type u} (ω : State V) (e₁ e₂ : Term V) :
    evalTerm ω (.pow e₁ e₂) = Real.rpow (evalTerm ω e₁) (evalTerm ω e₂) := by rfl

@[simp]
theorem evalTerm_min {V : Type u} (ω : State V) (e₁ e₂ : Term V) :
    evalTerm ω (.min e₁ e₂) = Min.min (evalTerm ω e₁) (evalTerm ω e₂) := by rfl

@[simp]
theorem evalTerm_max {V : Type u} (ω : State V) (e₁ e₂ : Term V) :
    evalTerm ω (.max e₁ e₂) = Max.max (evalTerm ω e₁) (evalTerm ω e₂) := by rfl

@[simp]
theorem evalTerm_abs {V : Type u} (ω : State V) (e : Term V) :
    evalTerm ω (.abs e) = |evalTerm ω e| := by rfl

mutual

/-- Formulas of differential dynamic logic (`dL`). -/
inductive Formula (V : Type u) : Type u where
  /-- Logical truth (`⊤`). -/
  | top : Formula V
  /-- Logical falsity (`⊥`). -/
  | bot : Formula V
  /-- Atomic real comparison `f ∼ g`. -/
  | cmp : CmpOp → Term V → Term V → Formula V
  /-- Negation (`¬P`). -/
  | not : Formula V → Formula V
  /-- Conjunction (`P ∧ Q`). -/
  | and : Formula V → Formula V → Formula V
  /-- Disjunction (`P ∨ Q`). -/
  | or : Formula V → Formula V → Formula V
  /-- Implication (`P → Q`). -/
  | imp : Formula V → Formula V → Formula V
  /-- Bi-implication (`P ↔ Q`). -/
  | iff : Formula V → Formula V → Formula V
  /-- Universal quantification (`∀ x, P`). -/
  | forall_ : V → Formula V → Formula V
  /-- Existential quantification (`∃ x, P`). -/
  | exists_ : V → Formula V → Formula V
  /-- Box modality (`[α]P`): `P` holds in all states reachable via `α`. -/
  | box : HP V → Formula V → Formula V
  /-- Diamond modality (`⟨α⟩P`): `P` holds in some state reachable via `α`. -/
  | dia : HP V → Formula V → Formula V

/-- Hybrid programs (`HP`) of differential dynamic logic (`dL`). -/
inductive HP (V : Type u) : Type u where
  /-- Discrete deterministic assignment `x := θ`. -/
  | assign : V → Term V → HP V
  /-- Discrete nondeterministic assignment `x := *`. -/
  | nondetAssign : V → HP V
  /-- State test `?P`. -/
  | test : Formula V → HP V
  /-- Continuous ODE evolution `{x' = rhs x & dom}` where variables with `rhs x = none` remain
  constant along the trajectory. -/
  | ode : (V → Option (Term V)) → Formula V → HP V
  /-- Sequential composition `α ; β`. -/
  | seq : HP V → HP V → HP V
  /-- Nondeterministic choice `α ∪ β`. -/
  | choice : HP V → HP V → HP V
  /-- Nondeterministic finite repetition `α*`. -/
  | star : HP V → HP V

end

mutual

/-- Truth relation `ω ⊨ P` of a `dL` formula `P` at state `ω`. -/
def evalFormula {V : Type u} : Formula V → State V → Prop
  | .top => fun _ ↦ True
  | .bot => fun _ ↦ False
  | .cmp op e₁ e₂ => fun ω ↦ op.eval (evalTerm ω e₁) (evalTerm ω e₂)
  | .not p => fun ω ↦ ¬ evalFormula p ω
  | .and p q => fun ω ↦ evalFormula p ω ∧ evalFormula q ω
  | .or p q => fun ω ↦ evalFormula p ω ∨ evalFormula q ω
  | .imp p q => fun ω ↦ evalFormula p ω → evalFormula q ω
  | .iff p q => fun ω ↦ evalFormula p ω ↔ evalFormula q ω
  | .forall_ x p => fun ω ↦ ∀ ν : State V, (∀ y, y ≠ x → ν y = ω y) → evalFormula p ν
  | .exists_ x p => fun ω ↦ ∃ ν : State V, (∀ y, y ≠ x → ν y = ω y) ∧ evalFormula p ν
  | .box α p => fun ω ↦ ∀ ν, evalHP α ω ν → evalFormula p ν
  | .dia α p => fun ω ↦ ∃ ν, evalHP α ω ν ∧ evalFormula p ν

/-- Transition semantics `(ω, ν) ∈ ⟦α⟧` of a `dL` hybrid program `α`. -/
def evalHP {V : Type u} : HP V → State V → State V → Prop
  | .assign x e => fun ω ν ↦ ν x = evalTerm ω e ∧ ∀ y, y ≠ x → ν y = ω y
  | .nondetAssign x => fun ω ν ↦ ∀ y, y ≠ x → ν y = ω y
  | .test p => fun ω ν ↦ ω = ν ∧ evalFormula p ω
  | .ode rhs dom => fun ω ν ↦
      ∃ (r : ℝ) (φ : ℝ → State V),
        0 ≤ r ∧ φ 0 = ω ∧ φ r = ν ∧
        (∀ τ ∈ Set.Icc 0 r, evalFormula dom (φ τ)) ∧
        (∀ x, match rhs x with
          | some e =>
            ∀ τ ∈ Set.Icc 0 r,
              HasDerivWithinAt (fun s ↦ φ s x) (evalTerm (φ τ) e) (Set.Icc 0 r) τ
          | none => ∀ τ ∈ Set.Icc 0 r, φ τ x = ω x)
  | .seq α β => fun ω ν ↦ ∃ μ, evalHP α ω μ ∧ evalHP β μ ν
  | .choice α β => fun ω ν ↦ evalHP α ω ν ∨ evalHP β ω ν
  | .star α => Relation.ReflTransGen (evalHP α)

end

section EvalAPI

variable {V : Type u}

@[simp]
theorem evalFormula_top (ω : State V) : evalFormula .top ω ↔ True := by
  simp [evalFormula]

@[simp]
theorem evalFormula_bot (ω : State V) : evalFormula .bot ω ↔ False := by
  simp [evalFormula]

@[simp]
theorem evalFormula_cmp (op : CmpOp) (e₁ e₂ : Term V) (ω : State V) :
    evalFormula (.cmp op e₁ e₂) ω ↔ op.eval (evalTerm ω e₁) (evalTerm ω e₂) := by
  simp [evalFormula]

@[simp]
theorem evalFormula_not (p : Formula V) (ω : State V) :
    evalFormula (.not p) ω ↔ ¬ evalFormula p ω := by
  simp [evalFormula]

/-- Characterization of conjunction evaluation. -/
theorem evalFormula_and (p q : Formula V) (ω : State V) :
    evalFormula (.and p q) ω ↔ evalFormula p ω ∧ evalFormula q ω := by
  simp [evalFormula]

/-- Characterization of disjunction evaluation. -/
theorem evalFormula_or (p q : Formula V) (ω : State V) :
    evalFormula (.or p q) ω ↔ evalFormula p ω ∨ evalFormula q ω := by
  simp [evalFormula]

@[simp]
theorem evalFormula_imp (p q : Formula V) (ω : State V) :
    evalFormula (.imp p q) ω ↔ (evalFormula p ω → evalFormula q ω) := by
  simp [evalFormula]

/-- Characterization of bi-implication evaluation. -/
theorem evalFormula_iff (p q : Formula V) (ω : State V) :
    evalFormula (.iff p q) ω ↔ (evalFormula p ω ↔ evalFormula q ω) := by
  simp [evalFormula]

/-- Characterization of universal quantifier evaluation. -/
theorem evalFormula_forall (x : V) (p : Formula V) (ω : State V) :
    evalFormula (.forall_ x p) ω ↔
      ∀ ν : State V, (∀ y, y ≠ x → ν y = ω y) → evalFormula p ν := by
  simp [evalFormula]

/-- Characterization of existential quantifier evaluation. -/
theorem evalFormula_exists (x : V) (p : Formula V) (ω : State V) :
    evalFormula (.exists_ x p) ω ↔
      ∃ ν : State V, (∀ y, y ≠ x → ν y = ω y) ∧ evalFormula p ν := by
  simp [evalFormula]

/-- Characterization of box modality `[α]P`. -/
theorem evalFormula_box (α : HP V) (p : Formula V) (ω : State V) :
    evalFormula (.box α p) ω ↔ ∀ ν, evalHP α ω ν → evalFormula p ν := by
  simp [evalFormula]

/-- Characterization of diamond modality `⟨α⟩P`. -/
theorem evalFormula_dia (α : HP V) (p : Formula V) (ω : State V) :
    evalFormula (.dia α p) ω ↔ ∃ ν, evalHP α ω ν ∧ evalFormula p ν := by
  simp [evalFormula]

/-- Characterization of deterministic assignment `x := e`. -/
theorem evalHP_assign (x : V) (e : Term V) (ω ν : State V) :
    evalHP (.assign x e) ω ν ↔ ν x = evalTerm ω e ∧ ∀ y, y ≠ x → ν y = ω y := by
  simp [evalHP]

/-- Deterministic assignment coincides with `Function.update` when `DecidableEq V` holds. -/
theorem evalHP_assign_eq_update [DecidableEq V] (x : V) (e : Term V) (ω ν : State V) :
    evalHP (.assign x e) ω ν ↔ ν = Function.update ω x (evalTerm ω e) := by
  rw [evalHP_assign]
  constructor
  · rintro ⟨hx, hne⟩
    funext y
    by_cases hy : y = x
    · subst hy
      simp [hx]
    · simp [Function.update_of_ne hy, hne y hy]
  · rintro rfl
    refine ⟨by simp, fun y hy ↦ by simp [Function.update_of_ne hy]⟩

/-- Characterization of nondeterministic assignment `x := *`. -/
theorem evalHP_nondetAssign (x : V) (ω ν : State V) :
    evalHP (.nondetAssign x) ω ν ↔ ∀ y, y ≠ x → ν y = ω y := by
  simp [evalHP]

/-- Nondeterministic assignment coincides with updating `x` to an arbitrary real value. -/
theorem evalHP_nondetAssign_iff_update [DecidableEq V] (x : V) (ω ν : State V) :
    evalHP (.nondetAssign x) ω ν ↔ ∃ u : ℝ, ν = Function.update ω x u := by
  rw [evalHP_nondetAssign]
  constructor
  · intro h
    refine ⟨ν x, ?_⟩
    funext y
    by_cases hy : y = x
    · subst hy
      simp
    · simp [Function.update_of_ne hy, h y hy]
  · rintro ⟨u, rfl⟩ y hy
    simp [Function.update_of_ne hy]

/-- Characterization of state test `?P`. -/
theorem evalHP_test (p : Formula V) (ω ν : State V) :
    evalHP (.test p) ω ν ↔ ω = ν ∧ evalFormula p ω := by
  simp [evalHP]

/-- Characterization of continuous evolution `{rhs & dom}`. -/
theorem evalHP_ode (rhs : V → Option (Term V)) (dom : Formula V) (ω ν : State V) :
    evalHP (.ode rhs dom) ω ν ↔
      ∃ (r : ℝ) (φ : ℝ → State V),
        0 ≤ r ∧ φ 0 = ω ∧ φ r = ν ∧
        (∀ τ ∈ Set.Icc 0 r, evalFormula dom (φ τ)) ∧
        (∀ x, match rhs x with
          | some e =>
            ∀ τ ∈ Set.Icc 0 r,
              HasDerivWithinAt (fun s ↦ φ s x) (evalTerm (φ τ) e) (Set.Icc 0 r) τ
          | none => ∀ τ ∈ Set.Icc 0 r, φ τ x = ω x) := by
  simp only [evalHP]
  rfl

/-- Characterization of sequential composition `α ; β`. -/
theorem evalHP_seq (α β : HP V) (ω ν : State V) :
    evalHP (.seq α β) ω ν ↔ ∃ μ, evalHP α ω μ ∧ evalHP β μ ν := by
  simp only [evalHP]

/-- Characterization of nondeterministic choice `α ∪ β`. -/
theorem evalHP_choice (α β : HP V) (ω ν : State V) :
    evalHP (.choice α β) ω ν ↔ evalHP α ω ν ∨ evalHP β ω ν := by
  simp only [evalHP]

/-- Characterization of nondeterministic repetition `α*`. -/
theorem evalHP_star (α : HP V) (ω ν : State V) :
    evalHP (.star α) ω ν ↔ Relation.ReflTransGen (evalHP α) ω ν := by
  simp only [evalHP]

/-- Zero iterations of `α*` reach the starting state. -/
theorem evalHP_star_refl (α : HP V) (ω : State V) :
    evalHP (.star α) ω ω := by
  rw [evalHP_star]

/-- One iteration of `α` is reachable by `α*`. -/
theorem evalHP_star_single {α : HP V} {ω ν : State V} (h : evalHP α ω ν) :
    evalHP (.star α) ω ν := by
  rw [evalHP_star]
  exact Relation.ReflTransGen.single h

/-- Prepending one `α` transition to an `α*` run yields an `α*` run. -/
theorem evalHP_star_head {α : HP V} {ω μ ν : State V}
    (h₁ : evalHP α ω μ) (h₂ : evalHP (.star α) μ ν) :
    evalHP (.star α) ω ν := by
  rw [evalHP_star] at h₂ ⊢
  exact Relation.ReflTransGen.head h₁ h₂

/-- Appending one `α` transition to an `α*` run yields an `α*` run. -/
theorem evalHP_star_tail {α : HP V} {ω μ ν : State V}
    (h₁ : evalHP (.star α) ω μ) (h₂ : evalHP α μ ν) :
    evalHP (.star α) ω ν := by
  rw [evalHP_star] at h₁ ⊢
  exact Relation.ReflTransGen.tail h₁ h₂

/-- Concatenating two `α*` runs yields an `α*` run. -/
theorem evalHP_star_trans {α : HP V} {ω μ ν : State V}
    (h₁ : evalHP (.star α) ω μ) (h₂ : evalHP (.star α) μ ν) :
    evalHP (.star α) ω ν := by
  rw [evalHP_star] at h₁ h₂ ⊢
  exact Relation.ReflTransGen.trans h₁ h₂

/-- `Cslib.LTS` packaging of the `dL` hybrid-program transition relation. -/
def dLLTS (V : Type u) : Cslib.LTS (State V) (HP V) where
  Tr ω α ν := evalHP α ω ν

@[simp]
theorem dLLTS_tr_iff (ω ν : State V) (α : HP V) :
    (dLLTS V).Tr ω α ν ↔ evalHP α ω ν := by rfl

/-- Validity `⊨ φ` of a `dL` formula: truth in all states. -/
def Formula.Valid (φ : Formula V) : Prop :=
  ∀ ω : State V, evalFormula φ ω

/-- Characterization of formula validity. -/
theorem Formula.valid_iff (φ : Formula V) :
    φ.Valid ↔ ∀ ω : State V, evalFormula φ ω := by rfl

/-- Applying a valid formula to a concrete state. -/
theorem Formula.Valid.eval {φ : Formula V} (h : φ.Valid) (ω : State V) :
    evalFormula φ ω := h ω

/-- The `dL` loop invariant (`LI`) rule (Strauss & Mitsch, `arXiv:2305.08812`, proof of
Theorem 1): if `Γ → J`, `J → P`, and `J → [α]J`, then `⊨ Γ → [α*]P`. -/
theorem loop_invariant_rule {Γ J P : Formula V} {α : HP V}
    (hInit : ∀ ω, evalFormula Γ ω → evalFormula J ω)
    (hPost : ∀ ω, evalFormula J ω → evalFormula P ω)
    (hStep : ∀ ω, evalFormula J ω → evalFormula (.box α J) ω) :
    Formula.Valid (.imp Γ (.box (.star α) P)) := by
  intro ω
  rw [evalFormula_imp, evalFormula_box]
  intro hΓ ν hstar
  rw [evalHP_star] at hstar
  apply hPost
  have hJ : evalFormula J ω := hInit ω hΓ
  induction hstar with
  | refl => exact hJ
  | tail _ hlast ih =>
    have hbox := hStep _ ih
    rw [evalFormula_box] at hbox
    exact hbox _ hlast

end EvalAPI

section RefinementAndModelPlex

variable {V : Type u}

/-- Global differential refinement logic (`dRL`) refinement `α ≤ β`: every transition reachable
by `α` is also reachable by `β`. -/
def HP.Refines (α β : HP V) : Prop :=
  ∀ ω ν, evalHP α ω ν → evalHP β ω ν

/-- Contextual `dRL` refinement `Γ ⊢ α ≤ β`: from every state satisfying `Γ`, every transition
reachable by `α` is also reachable by `β`. -/
def HP.RefinesUnder (Γ : Formula V) (α β : HP V) : Prop :=
  ∀ ω ν, evalFormula Γ ω → evalHP α ω ν → evalHP β ω ν

/-- Applying a global refinement to a concrete transition. -/
theorem HP.Refines.eval {α β : HP V} (h : HP.Refines α β) {ω ν : State V}
    (hα : evalHP α ω ν) : evalHP β ω ν := h ω ν hα

/-- Applying a contextual refinement to a concrete transition. -/
theorem HP.RefinesUnder.eval {Γ : Formula V} {α β : HP V} (h : HP.RefinesUnder Γ α β)
    {ω ν : State V} (hΓ : evalFormula Γ ω) (hα : evalHP α ω ν) : evalHP β ω ν :=
  h ω ν hΓ hα

/-- Constructing a contextual refinement pointwise. -/
theorem HP.refinesUnder_intro {Γ : Formula V} {α β : HP V}
    (h : ∀ ω ν, evalFormula Γ ω → evalHP α ω ν → evalHP β ω ν) :
    HP.RefinesUnder Γ α β := h

/-- Global refinement implies contextual refinement under any assumption `Γ`. -/
theorem HP.Refines.toRefinesUnder {α β : HP V} (h : HP.Refines α β) (Γ : Formula V) :
    HP.RefinesUnder Γ α β :=
  fun ω ν _ hα ↦ h ω ν hα

/-- Contextual refinement is reflexive. -/
theorem refinesUnder_refl (Γ : Formula V) (α : HP V) :
    HP.RefinesUnder Γ α α :=
  fun _ _ _ h ↦ h

/-- Contextual refinement is transitive. -/
theorem refinesUnder_trans {Γ : Formula V} {α β γ : HP V}
    (h₁ : HP.RefinesUnder Γ α β) (h₂ : HP.RefinesUnder Γ β γ) :
    HP.RefinesUnder Γ α γ :=
  fun ω ν hΓ hα ↦ h₂ ω ν hΓ (h₁ ω ν hΓ hα)

/-- Strengthening assumptions preserves contextual refinement. -/
theorem refinesUnder_weaken {Γ Δ : Formula V} {α β : HP V}
    (himp : ∀ ω, evalFormula Δ ω → evalFormula Γ ω)
    (h : HP.RefinesUnder Γ α β) :
    HP.RefinesUnder Δ α β :=
  fun ω ν hΔ hα ↦ h ω ν (himp ω hΔ) hα

/-- `dRL` safety transfer under assumptions `Γ`: if `Γ ⊢ α ≤ β`, then `[β]P → [α]P` holds at
every state satisfying `Γ`. -/
theorem safety_transfer_under {Γ P : Formula V} {α β : HP V}
    (href : HP.RefinesUnder Γ α β) :
    ∀ ω, evalFormula Γ ω → evalFormula (.box β P) ω → evalFormula (.box α P) ω := by
  intro ω hΓ hbox
  rw [evalFormula_box] at hbox ⊢
  exact fun ν hα ↦ hbox ν (href ω ν hΓ hα)

/-- Global `dRL` safety transfer (`[β]P → [α]P`, Strauss & Mitsch, `arXiv:2305.08812`, Fig. 1 and
Section 2.3). -/
theorem safety_transfer {P : Formula V} {α β : HP V} (href : HP.Refines α β) :
    Formula.Valid (.imp (.box β P) (.box α P)) := by
  intro ω
  rw [evalFormula_imp, evalFormula_box, evalFormula_box]
  exact fun hbox ν hα ↦ hbox ν (href ω ν hα)

/-- `dRL` assignment-to-nondeterministic-assignment rule (`x := θ ≤ x := *`). -/
theorem refines_assign_nondetAssign (x : V) (θ : Term V) :
    HP.Refines (.assign x θ) (.nondetAssign x) := by
  intro ω ν h
  rw [evalHP_assign] at h
  rw [evalHP_nondetAssign]
  exact h.2

/-- `dRL` sequential composition refinement rule (`;`). -/
theorem refinesUnder_seq {Γ Δ : Formula V} {α₁ α₂ β₁ β₂ : HP V}
    (h₁ : HP.RefinesUnder Γ α₁ β₁)
    (hinv : ∀ ω, evalFormula Γ ω → evalFormula (.box α₁ Δ) ω)
    (h₂ : HP.RefinesUnder Δ α₂ β₂) :
    HP.RefinesUnder Γ (.seq α₁ α₂) (.seq β₁ β₂) := by
  intro ω ν hΓ hseq
  rw [evalHP_seq] at hseq ⊢
  rcases hseq with ⟨μ, hα₁, hα₂⟩
  have hbox := hinv ω hΓ
  rw [evalFormula_box] at hbox
  exact ⟨μ, h₁ ω μ hΓ hα₁, h₂ μ ν (hbox μ hα₁) hα₂⟩

/-- `dRL` test introduction rule under an assumption `P`: if `Γ → P`, then `Γ ⊢ ?⊤ ≤ ?P`. -/
theorem refinesUnder_test_of_imp {Γ P : Formula V}
    (h : ∀ ω, evalFormula Γ ω → evalFormula P ω) :
    HP.RefinesUnder Γ (.test .top) (.test P) := by
  intro ω ν hΓ htest
  rw [evalHP_test] at htest ⊢
  exact ⟨htest.1, h ω hΓ⟩

/-- `dRL` right-test attachment rule: if `α` establishes `P` from `Γ`, then
`Γ ⊢ α ≤ α ; ?P`. -/
theorem refinesUnder_seq_test_right {Γ P : Formula V} {α : HP V}
    (hpost : ∀ ω, evalFormula Γ ω → evalFormula (.box α P) ω) :
    HP.RefinesUnder Γ α (.seq α (.test P)) := by
  intro ω ν hΓ hα
  rw [evalHP_seq]
  have hbox := hpost ω hΓ
  rw [evalFormula_box] at hbox
  refine ⟨ν, hα, ?_⟩
  rw [evalHP_test]
  exact ⟨rfl, hbox ν hα⟩

/-- `dRL` nondeterministic choice refinement congruence (`∪`). -/
theorem refinesUnder_choice {Γ : Formula V} {α₁ α₂ β₁ β₂ : HP V}
    (h₁ : HP.RefinesUnder Γ α₁ β₁) (h₂ : HP.RefinesUnder Γ α₂ β₂) :
    HP.RefinesUnder Γ (.choice α₁ α₂) (.choice β₁ β₂) := by
  intro ω ν hΓ hα
  rw [evalHP_choice] at hα ⊢
  rcases hα with h | h
  · exact Or.inl (h₁ ω ν hΓ h)
  · exact Or.inr (h₂ ω ν hΓ h)

/-- `dRL` loop refinement rule (`*`): if `Γ` is an invariant of `α` and `Γ ⊢ α ≤ β`, then
`Γ ⊢ α* ≤ β*`. -/
theorem refinesUnder_star {Γ : Formula V} {α β : HP V}
    (hinv : ∀ ω, evalFormula Γ ω → evalFormula (.box α Γ) ω)
    (href : HP.RefinesUnder Γ α β) :
    HP.RefinesUnder Γ (.star α) (.star β) := by
  intro ω ν hΓ hstar
  rw [evalHP_star] at hstar ⊢
  have haux : Relation.ReflTransGen (evalHP β) ω ν ∧ evalFormula Γ ν := by
    induction hstar with
    | refl => exact ⟨Relation.ReflTransGen.refl, hΓ⟩
    | tail _ hstep ih =>
      have hbox := hinv _ ih.2
      rw [evalFormula_box] at hbox
      exact ⟨Relation.ReflTransGen.tail ih.1 (href _ _ ih.2 hstep), hbox _ hstep⟩
  exact haux.1

/-- ModelPlex runtime safety transfer (Section 2.4): given an offline safety proof `⊨ A → [α]P`,
an initial state `ω ⊨ A`, and a runtime transition `(ω, ν) ∈ ⟦α⟧`, the post-state satisfies
`ν ⊨ P`. -/
theorem modelPlex_safety_transfer {A P : Formula V} {α : HP V}
    (hsafe : Formula.Valid (.imp A (.box α P)))
    {ω ν : State V} (hA : evalFormula A ω) (htr : evalHP α ω ν) :
    evalFormula P ν := by
  have h := hsafe ω
  rw [evalFormula_imp, evalFormula_box] at h
  exact h hA ν htr

/-- Formula enforcing agreement with a target post-state `ν` on a list of bound variables `bv`. -/
def agreeOnFormula (ν : State V) : List V → Formula V
  | [] => .top
  | x :: xs => .and (.cmp .eq (.var x) (.lit (ν x))) (agreeOnFormula ν xs)

/-- `agreeOnFormula ν bv` holds at `μ` iff `μ` agrees with `ν` on every variable in `bv`. -/
theorem evalFormula_agreeOnFormula (μ ν : State V) (bv : List V) :
    evalFormula (agreeOnFormula ν bv) μ ↔ ∀ x ∈ bv, μ x = ν x := by
  induction bv with
  | nil => simp [agreeOnFormula]
  | cons x xs ih =>
    simp only [agreeOnFormula, evalFormula_and, evalFormula_cmp, CmpOp.eval_eq,
      evalTerm_var, evalTerm_lit, ih, List.mem_cons, forall_eq_or_imp]

/-- ModelPlex monitor specification equivalence (Section 2.4): if every transition of `α` leaves
variables outside `bv` unchanged, then `(ω, ν) ∈ ⟦α⟧` holds iff the states agree off `bv` and
`ω ⊨ ⟨α⟩(⋀_{x ∈ bv} x = ν(x))`. -/
theorem modelPlex_monitorSpec_iff {α : HP V} {bv : List V}
    (hframe : ∀ ω μ, evalHP α ω μ → ∀ y, y ∉ bv → μ y = ω y)
    (ω ν : State V) :
    evalHP α ω ν ↔
      (∀ y, y ∉ bv → ν y = ω y) ∧ evalFormula (.dia α (agreeOnFormula ν bv)) ω := by
  rw [evalFormula_dia]
  constructor
  · intro htr
    refine ⟨hframe ω ν htr, ν, htr, ?_⟩
    rw [evalFormula_agreeOnFormula]
    intro _ _
    rfl
  · rintro ⟨hoff, μ, htr, hagree⟩
    rw [evalFormula_agreeOnFormula] at hagree
    have hμν : μ = ν := by
      funext y
      classical
      by_cases hy : y ∈ bv
      · exact hagree y hy
      · rw [hframe ω μ htr y hy, hoff y hy]
    rwa [← hμν]

end RefinementAndModelPlex

end Papers.arxiv_2305_08812
