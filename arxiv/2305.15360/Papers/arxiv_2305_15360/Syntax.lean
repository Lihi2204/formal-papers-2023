module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Lifschitz, "On Program Completion,
   with an Application to the Sum and Product Puzzle", arXiv:2305.15360,
   https://arxiv.org/abs/2305.15360. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Order.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-!
# Regular Programs and Two-Sorted First-Order Formulas

This module formalizes Section 2 ("Review: rules and formulas") and the Herbrand interpretation
construction $S^\uparrow$ of Section 3.4 of Vladimir Lifschitz, *On Program Completion, with an
Application to the Sum and Product Puzzle* (`arXiv:2305.15360`).

## Main definitions

* `Papers.arxiv_2305_15360.GenVar`, `IntVar`: disjoint countably infinite sets of general and
  integer variables.
* `Papers.arxiv_2305_15360.PrecomputedTerm`, `IsPrecomputedOrder`: numerals and symbolic
  constants equipped with a total order preserving the integer order and keeping numerals convex.
* `Papers.arxiv_2305_15360.RegularTerm`, `RegularArg`, `RegularAtom`, `RegularComparison`,
  `BodyElem`, `RuleHead`, `RegularRule`, `RegularProgram`: syntax of regular rules and programs.
* `Papers.arxiv_2305_15360.RegularRule.criticalVars`, `bodyCriticalVars`, `headCriticalVars`:
  critical variables occurring in the scope of arithmetic operations or interval comparisons.
* `Papers.arxiv_2305_15360.IntTerm`, `GenTerm`, `Formula`: two-sorted first-order syntax over
  the signature $\sigma_\Pi$ with sort `general` and subsort `integer`.
* `Papers.arxiv_2305_15360.TwoSortedStructure`, `Valuation`, `Satisfies`, `IsLogicallyValid`,
  `LogicallyEquiv`, `herbrandStructure`: semantics of two-sorted formulas and the Herbrand
  interpretation $S^\uparrow$.
-/

public section

namespace Papers.arxiv_2305_15360

universe u v w

/-! ### Variables and Operators -/

/-- General variables (ranging over both symbolic constants and numerals). -/
@[ext]
structure GenVar : Type where
  /-- Index identifying the general variable. -/
  idx : ℕ
  deriving DecidableEq, Repr

/-- Integer variables (ranging over the integer subsort). -/
@[ext]
structure IntVar : Type where
  /-- Index identifying the integer variable. -/
  idx : ℕ
  deriving DecidableEq, Repr

/-- Binary arithmetic function symbols `+`, `-`, `×`. -/
inductive ArithOp : Type
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Regular comparison symbols `=`, `≠`, `<`, `>`, `≤`, `≥`. -/
inductive CmpOp : Type
  | eq
  | ne
  | lt
  | gt
  | le
  | ge
  deriving DecidableEq, Repr

/-- Non-equality comparison predicate constants `≠`, `<`, `>`, `≤`, `≥` of $\sigma_\Pi$. -/
inductive CmpPred : Type
  | ne
  | lt
  | gt
  | le
  | ge
  deriving DecidableEq, Repr

/-- Interpret a binary arithmetic operation on integers. -/
@[expose]
def ArithOp.eval : ArithOp → ℤ → ℤ → ℤ
  | .add, m, n => m + n
  | .sub, m, n => m - n
  | .mul, m, n => m * n

/-- Interpret a comparison symbol on a linearly ordered type. -/
@[expose]
def CmpOp.eval {α : Type*} [LinearOrder α] : CmpOp → α → α → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .gt, a, b => a > b
  | .le, a, b => a ≤ b
  | .ge, a, b => a ≥ b

/-- Interpret a non-equality comparison predicate constant on a linearly ordered type. -/
@[expose]
def CmpPred.eval {α : Type*} [LinearOrder α] : CmpPred → α → α → Prop
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .gt, a, b => a > b
  | .le, a, b => a ≤ b
  | .ge, a, b => a ≥ b

/-! ### Precomputed Terms and Total Order -/

/-- Precomputed terms: numerals (`num n` representing $\overline{n}$) and symbolic constants. -/
inductive PrecomputedTerm (Sym : Type u) : Type u
  | num : ℤ → PrecomputedTerm Sym
  | sym : Sym → PrecomputedTerm Sym
  deriving DecidableEq, Repr

/-- The two axioms from Section 2.1 on the total order on precomputed terms:
1. $\overline{m} < \overline{n} \iff m < n$;
2. every precomputed term strictly between two numerals is a numeral. -/
class IsPrecomputedOrder (Sym : Type u) [LinearOrder (PrecomputedTerm Sym)] : Prop where
  /-- Numeral ordering agrees with integer ordering. -/
  num_lt_num_iff : ∀ m n : ℤ,
    (PrecomputedTerm.num m : PrecomputedTerm Sym) < .num n ↔ m < n
  /-- Numerals form an order-convex subset of precomputed terms. -/
  isNum_of_num_lt_lt_num : ∀ (m n : ℤ) (t : PrecomputedTerm Sym),
    .num m < t → t < .num n → ∃ k : ℤ, t = .num k

/-- Numeral non-strict ordering agrees with integer ordering under `IsPrecomputedOrder`. -/
theorem IsPrecomputedOrder.num_le_num_iff {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)]
    [IsPrecomputedOrder Sym] (m n : ℤ) :
    (PrecomputedTerm.num m : PrecomputedTerm Sym) ≤ .num n ↔ m ≤ n := by
  rw [← not_lt, ← not_lt, IsPrecomputedOrder.num_lt_num_iff]

/-- The embedding of integers into precomputed terms as numerals. -/
@[expose]
def PrecomputedTerm.numEmbedding (Sym : Type u) : ℤ ↪ PrecomputedTerm Sym where
  toFun := .num
  inj' _ _ h := PrecomputedTerm.num.inj h

/-- Standard total order on `PrecomputedTerm Sym` when `Sym` is linearly ordered, placing all
numerals before all symbolic constants (as in Gringo). -/
@[expose]
def PrecomputedTerm.stdLE {Sym : Type u} [LinearOrder Sym] :
    PrecomputedTerm Sym → PrecomputedTerm Sym → Prop
  | .num m, .num n => m ≤ n
  | .num _, .sym _ => True
  | .sym _, .num _ => False
  | .sym a, .sym b => a ≤ b

/-- Strict order corresponding to `PrecomputedTerm.stdLE`. -/
@[expose]
def PrecomputedTerm.stdLT {Sym : Type u} [LinearOrder Sym] :
    PrecomputedTerm Sym → PrecomputedTerm Sym → Prop
  | .num m, .num n => m < n
  | .num _, .sym _ => True
  | .sym _, .num _ => False
  | .sym a, .sym b => a < b

/-- Decidability of `PrecomputedTerm.stdLE`. -/
@[instance_reducible]
def PrecomputedTerm.decidableStdLE {Sym : Type u} [LinearOrder Sym] :
    DecidableRel (PrecomputedTerm.stdLE (Sym := Sym))
  | .num m, .num n => inferInstanceAs (Decidable (m ≤ n))
  | .num _, .sym _ => isTrue trivial
  | .sym _, .num _ => isFalse id
  | .sym a, .sym b => inferInstanceAs (Decidable (a ≤ b))

/-- Decidability of `PrecomputedTerm.stdLT`. -/
@[instance_reducible]
def PrecomputedTerm.decidableStdLT {Sym : Type u} [LinearOrder Sym] :
    DecidableRel (PrecomputedTerm.stdLT (Sym := Sym))
  | .num m, .num n => inferInstanceAs (Decidable (m < n))
  | .num _, .sym _ => isTrue trivial
  | .sym _, .num _ => isFalse id
  | .sym a, .sym b => inferInstanceAs (Decidable (a < b))

/-- Canonical linear order on `PrecomputedTerm Sym` when `Sym` is linearly ordered. -/
instance PrecomputedTerm.instLinearOrder {Sym : Type u} [LinearOrder Sym] :
    LinearOrder (PrecomputedTerm Sym) where
  le := PrecomputedTerm.stdLE
  lt := PrecomputedTerm.stdLT
  le_refl x := by
    cases x with
    | num m => exact le_refl m
    | sym a => exact le_refl a
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z
    · exact le_trans hxy hyz
    · trivial
    · exact False.elim hyz
    · trivial
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · exact le_trans hxy hyz
  lt_iff_le_not_ge x y := by
    cases x <;> cases y
    · exact lt_iff_le_not_ge
    · simp [PrecomputedTerm.stdLT, PrecomputedTerm.stdLE]
    · simp [PrecomputedTerm.stdLT, PrecomputedTerm.stdLE]
    · exact lt_iff_le_not_ge
  le_antisymm x y hxy hyx := by
    cases x <;> cases y
    · exact congrArg PrecomputedTerm.num (le_antisymm hxy hyx)
    · exact False.elim hyx
    · exact False.elim hxy
    · exact congrArg PrecomputedTerm.sym (le_antisymm hxy hyx)
  le_total x y := by
    cases x <;> cases y
    · exact le_total _ _
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact le_total _ _
  toDecidableLE := PrecomputedTerm.decidableStdLE
  toDecidableLT := PrecomputedTerm.decidableStdLT
  toDecidableEq := fun x y => by
    cases x <;> cases y
    · exact decidable_of_iff _ ⟨fun h => congrArg PrecomputedTerm.num h, PrecomputedTerm.num.inj⟩
    · exact isFalse (by intro h; cases h)
    · exact isFalse (by intro h; cases h)
    · exact decidable_of_iff _ ⟨fun h => congrArg PrecomputedTerm.sym h, PrecomputedTerm.sym.inj⟩

/-- The canonical linear order on `PrecomputedTerm Sym` satisfies `IsPrecomputedOrder`. -/
instance instIsPrecomputedOrder {Sym : Type u} [LinearOrder Sym] :
    IsPrecomputedOrder Sym where
  num_lt_num_iff _ _ := Iff.rfl
  isNum_of_num_lt_lt_num _ _ t _ h2 := by
    cases t with
    | num k => exact ⟨k, rfl⟩
    | sym _ => exact False.elim h2

/-! ### Predicate Symbols and Ground Atoms -/

/-- A predicate symbol `p/n`, consisting of a symbolic constant and an arity. -/
@[ext]
structure PredSym (Sym : Type u) : Type u where
  /-- Predicate name (a symbolic constant). -/
  name : Sym
  /-- Arity (a nonnegative integer). -/
  arity : ℕ
  deriving DecidableEq, Repr

/-- A ground atom `p(t₁, ..., tₙ)` whose arguments are precomputed terms. -/
@[ext]
structure GroundAtom (Sym : Type u) : Type u where
  /-- Predicate name. -/
  pred : Sym
  /-- Tuple of precomputed term arguments. -/
  args : List (PrecomputedTerm Sym)
  deriving DecidableEq, Repr

/-- The predicate symbol `p/n` of a ground atom. -/
@[expose]
def GroundAtom.predSym {Sym : Type u} (a : GroundAtom Sym) : PredSym Sym :=
  ⟨a.pred, a.args.length⟩

/-! ### Regular Rules and Regular Programs (Section 2.1) -/

/-- Regular terms formed from numerals and general variables using `+`, `-`, `×`. -/
inductive RegularTerm : Type
  | num : ℤ → RegularTerm
  | var : GenVar → RegularTerm
  | binOp : ArithOp → RegularTerm → RegularTerm → RegularTerm
  deriving DecidableEq, Repr

/-- An argument of a regular atom or comparison: either a symbolic constant or a regular term. -/
inductive RegularArg (Sym : Type u) : Type u
  | sym : Sym → RegularArg Sym
  | term : RegularTerm → RegularArg Sym
  deriving DecidableEq, Repr

/-- A regular atom `p(t₁, ..., tₙ)`. -/
@[ext]
structure RegularAtom (Sym : Type u) : Type u where
  /-- Predicate name (a symbolic constant). -/
  pred : Sym
  /-- Tuple of symbolic constants and regular terms. -/
  args : List (RegularArg Sym)
  deriving DecidableEq, Repr

/-- The predicate symbol `p/n` of a regular atom. -/
@[expose]
def RegularAtom.predSym {Sym : Type u} (a : RegularAtom Sym) : PredSym Sym :=
  ⟨a.pred, a.args.length⟩

/-- Regular comparisons: `t₁ ≺ t₂` or an interval comparison `t₁ = t₂ .. t₃`. -/
inductive RegularComparison (Sym : Type u) : Type u
  | cmp : CmpOp → RegularArg Sym → RegularArg Sym → RegularComparison Sym
  | interval : RegularTerm → RegularTerm → RegularTerm → RegularComparison Sym
  deriving DecidableEq, Repr

/-- Conjunctive elements allowed in the body of a regular rule. -/
inductive BodyElem (Sym : Type u) : Type u
  | posAtom : RegularAtom Sym → BodyElem Sym
  | negAtom : RegularAtom Sym → BodyElem Sym
  | comp : RegularComparison Sym → BodyElem Sym
  deriving DecidableEq, Repr

/-- Head of a regular rule: basic atom, choice atom `{p(t)}`, or empty (constraint). -/
inductive RuleHead (Sym : Type u) : Type u
  | basic : RegularAtom Sym → RuleHead Sym
  | choice : RegularAtom Sym → RuleHead Sym
  | constraint : RuleHead Sym
  deriving DecidableEq, Repr

/-- A regular rule `Head ← Body`. -/
@[ext]
structure RegularRule (Sym : Type u) : Type u where
  /-- Head of the rule. -/
  head : RuleHead Sym
  /-- Body conjunction as a list of body elements. -/
  body : List (BodyElem Sym)
  deriving DecidableEq, Repr

/-- A regular program is a finite collection of regular rules. -/
abbrev RegularProgram (Sym : Type u) : Type u := List (RegularRule Sym)

/-! ### Variable Occurrences, Critical Variables, and Herbrand Base -/

/-- General variables occurring in a regular term. -/
@[expose]
def RegularTerm.vars : RegularTerm → List GenVar
  | .num _ => []
  | .var x => [x]
  | .binOp _ t₁ t₂ => t₁.vars ++ t₂.vars

/-- General variables occurring in a regular term within the scope of an arithmetic operation. -/
@[expose]
def RegularTerm.arithVars : RegularTerm → List GenVar
  | .num _ => []
  | .var _ => []
  | .binOp _ t₁ t₂ => t₁.vars ++ t₂.vars

/-- Every arithmetic-scoped variable of a regular term occurs in the term. -/
theorem RegularTerm.mem_vars_of_mem_arithVars {t : RegularTerm} {x : GenVar}
    (hx : x ∈ t.arithVars) : x ∈ t.vars := by
  cases t with
  | num _ => cases hx
  | var _ => cases hx
  | binOp _ _ _ => exact hx

/-- General variables occurring in a regular argument. -/
@[expose]
def RegularArg.vars {Sym : Type u} : RegularArg Sym → List GenVar
  | .sym _ => []
  | .term t => t.vars

/-- General variables occurring in a regular argument within the scope of an arithmetic
operation. -/
@[expose]
def RegularArg.arithVars {Sym : Type u} : RegularArg Sym → List GenVar
  | .sym _ => []
  | .term t => t.arithVars

/-- Every arithmetic-scoped variable of a regular argument occurs in the argument. -/
theorem RegularArg.mem_vars_of_mem_arithVars {Sym : Type u} {a : RegularArg Sym} {x : GenVar}
    (hx : x ∈ a.arithVars) : x ∈ a.vars := by
  cases a with
  | sym _ => cases hx
  | term t => exact RegularTerm.mem_vars_of_mem_arithVars hx

/-- General variables occurring in a regular atom. -/
@[expose]
def RegularAtom.vars {Sym : Type u} (a : RegularAtom Sym) : List GenVar :=
  a.args.flatMap RegularArg.vars

/-- General variables occurring in a regular atom within the scope of an arithmetic operation. -/
@[expose]
def RegularAtom.arithVars {Sym : Type u} (a : RegularAtom Sym) : List GenVar :=
  a.args.flatMap RegularArg.arithVars

/-- General variables occurring in a regular comparison. -/
@[expose]
def RegularComparison.vars {Sym : Type u} : RegularComparison Sym → List GenVar
  | .cmp _ a₁ a₂ => a₁.vars ++ a₂.vars
  | .interval t₁ t₂ t₃ => t₁.vars ++ t₂.vars ++ t₃.vars

/-- General variables occurring critically in a regular comparison (in the scope of an arithmetic
operation or anywhere in an interval comparison). -/
@[expose]
def RegularComparison.criticalVars {Sym : Type u} : RegularComparison Sym → List GenVar
  | .cmp _ a₁ a₂ => a₁.arithVars ++ a₂.arithVars
  | .interval t₁ t₂ t₃ => t₁.vars ++ t₂.vars ++ t₃.vars

/-- General variables occurring in a body element. -/
@[expose]
def BodyElem.vars {Sym : Type u} : BodyElem Sym → List GenVar
  | .posAtom a => a.vars
  | .negAtom a => a.vars
  | .comp c => c.vars

/-- General variables occurring critically in a body element. -/
@[expose]
def BodyElem.criticalVars {Sym : Type u} : BodyElem Sym → List GenVar
  | .posAtom a => a.arithVars
  | .negAtom a => a.arithVars
  | .comp c => c.criticalVars

/-- General variables occurring in a rule head. -/
@[expose]
def RuleHead.vars {Sym : Type u} : RuleHead Sym → List GenVar
  | .basic a => a.vars
  | .choice a => a.vars
  | .constraint => []

/-- General variables occurring critically in a rule head (in the scope of an arithmetic
operation). -/
@[expose]
def RuleHead.criticalVars {Sym : Type u} : RuleHead Sym → List GenVar
  | .basic a => a.arithVars
  | .choice a => a.arithVars
  | .constraint => []

/-- General variables occurring in a regular rule. -/
@[expose]
def RegularRule.vars {Sym : Type u} (R : RegularRule Sym) : List GenVar :=
  (R.head.vars ++ R.body.flatMap BodyElem.vars).dedup

/-- Critical variables occurring critically in the body of a regular rule. -/
@[expose]
def RegularRule.bodyCriticalVars {Sym : Type u} (R : RegularRule Sym) : List GenVar :=
  (R.body.flatMap BodyElem.criticalVars).dedup

/-- Critical variables occurring critically in the head of a regular rule. -/
@[expose]
def RegularRule.headCriticalVars {Sym : Type u} (R : RegularRule Sym) : List GenVar :=
  R.head.criticalVars.dedup

/-- All critical variables of a regular rule (Section 3.1): general variables with at least one
occurrence in `R` in the scope of an arithmetic operation or in an interval comparison. -/
@[expose]
def RegularRule.criticalVars {Sym : Type u} (R : RegularRule Sym) : List GenVar :=
  (R.head.criticalVars ++ R.body.flatMap BodyElem.criticalVars).dedup

/-- Every body-critical variable of `R` is a critical variable of `R`. -/
theorem RegularRule.mem_criticalVars_of_mem_bodyCriticalVars {Sym : Type u}
    {R : RegularRule Sym} {x : GenVar} (hx : x ∈ R.bodyCriticalVars) :
    x ∈ R.criticalVars := by
  simp only [RegularRule.bodyCriticalVars, RegularRule.criticalVars, List.mem_dedup,
    List.mem_append] at hx ⊢
  exact Or.inr hx

/-- Every head-critical variable of `R` is a critical variable of `R`. -/
theorem RegularRule.mem_criticalVars_of_mem_headCriticalVars {Sym : Type u}
    {R : RegularRule Sym} {x : GenVar} (hx : x ∈ R.headCriticalVars) :
    x ∈ R.criticalVars := by
  simp only [RegularRule.headCriticalVars, RegularRule.criticalVars, List.mem_dedup,
    List.mem_append] at hx ⊢
  exact Or.inl hx

/-- Every critical variable of `R` occurs in `R`. -/
theorem RegularRule.mem_vars_of_mem_criticalVars {Sym : Type u} {R : RegularRule Sym}
    {x : GenVar} (hx : x ∈ R.criticalVars) : x ∈ R.vars := by
  simp only [RegularRule.criticalVars, RegularRule.vars, List.mem_dedup,
    List.mem_append, List.mem_flatMap] at hx ⊢
  rcases hx with hh | ⟨b, hb, hxb⟩
  · left
    cases h : R.head with
    | basic a =>
      rw [h] at hh
      simp only [RuleHead.criticalVars, RegularAtom.arithVars, List.mem_flatMap] at hh
      rcases hh with ⟨arg, harg, hxarg⟩
      simp only [RuleHead.vars, RegularAtom.vars, List.mem_flatMap]
      exact ⟨arg, harg, RegularArg.mem_vars_of_mem_arithVars hxarg⟩
    | choice a =>
      rw [h] at hh
      simp only [RuleHead.criticalVars, RegularAtom.arithVars, List.mem_flatMap] at hh
      rcases hh with ⟨arg, harg, hxarg⟩
      simp only [RuleHead.vars, RegularAtom.vars, List.mem_flatMap]
      exact ⟨arg, harg, RegularArg.mem_vars_of_mem_arithVars hxarg⟩
    | constraint =>
      rw [h] at hh
      cases hh
  · right
    refine ⟨b, hb, ?_⟩
    cases b with
    | posAtom a =>
      simp only [BodyElem.criticalVars, RegularAtom.arithVars, List.mem_flatMap] at hxb
      rcases hxb with ⟨arg, harg, hxarg⟩
      simp only [BodyElem.vars, RegularAtom.vars, List.mem_flatMap]
      exact ⟨arg, harg, RegularArg.mem_vars_of_mem_arithVars hxarg⟩
    | negAtom a =>
      simp only [BodyElem.criticalVars, RegularAtom.arithVars, List.mem_flatMap] at hxb
      rcases hxb with ⟨arg, harg, hxarg⟩
      simp only [BodyElem.vars, RegularAtom.vars, List.mem_flatMap]
      exact ⟨arg, harg, RegularArg.mem_vars_of_mem_arithVars hxarg⟩
    | comp c =>
      cases c with
      | cmp _ a₁ a₂ =>
        simp only [BodyElem.criticalVars, RegularComparison.criticalVars, List.mem_append] at hxb
        simp only [BodyElem.vars, RegularComparison.vars, List.mem_append]
        rcases hxb with h1 | h2
        · exact Or.inl (RegularArg.mem_vars_of_mem_arithVars h1)
        · exact Or.inr (RegularArg.mem_vars_of_mem_arithVars h2)
      | interval t₁ t₂ t₃ =>
        exact hxb

/-- All general variables occurring in a regular program. -/
@[expose]
def RegularProgram.vars {Sym : Type u} (prog : RegularProgram Sym) : List GenVar :=
  (prog.flatMap RegularRule.vars).dedup

/-- Predicate symbols occurring in a body element. -/
@[expose]
def BodyElem.predSyms {Sym : Type u} : BodyElem Sym → List (PredSym Sym)
  | .posAtom a => [a.predSym]
  | .negAtom a => [a.predSym]
  | .comp _ => []

/-- Predicate symbols occurring in a rule head. -/
@[expose]
def RuleHead.predSyms {Sym : Type u} : RuleHead Sym → List (PredSym Sym)
  | .basic a => [a.predSym]
  | .choice a => [a.predSym]
  | .constraint => []

/-- Predicate symbols occurring in a regular rule. -/
@[expose]
def RegularRule.predSyms {Sym : Type u} (R : RegularRule Sym) : List (PredSym Sym) :=
  R.head.predSyms ++ R.body.flatMap BodyElem.predSyms

/-- Predicate symbols occurring in a regular program (Section 2.2). -/
@[expose]
def RegularProgram.predSyms {Sym : Type u} (prog : RegularProgram Sym) : List (PredSym Sym) :=
  prog.flatMap RegularRule.predSyms

/-- The Herbrand base of a regular program $\Pi$ (Section 3.4): all ground atoms `p(t₁, ..., tₙ)`
such that `p/n` occurs in $\Pi$. -/
@[expose]
def RegularProgram.herbrandBase {Sym : Type u} (prog : RegularProgram Sym) :
    Set (GroundAtom Sym) :=
  {a | a.predSym ∈ prog.predSyms}

/-- A predicate symbol occurs in `prog` iff it belongs to `prog.predSyms`. -/
@[expose]
def RegularProgram.OccursIn {Sym : Type u} (ps : PredSym Sym) (prog : RegularProgram Sym) : Prop :=
  ps ∈ prog.predSyms

/-- Maximum index plus one of a list of general variables (strictly fresh bound). -/
@[expose]
def freshGenVarIdx (vs : List GenVar) : ℕ :=
  vs.foldl (fun acc v => max acc (v.idx + 1)) 0

private theorem le_foldl_max (acc : ℕ) (vs : List GenVar) :
    acc ≤ vs.foldl (fun a v => max a (v.idx + 1)) acc := by
  induction vs generalizing acc with
  | nil => exact le_refl acc
  | cons v vs ih =>
    exact le_trans (le_max_left acc (v.idx + 1)) (ih (max acc (v.idx + 1)))

private theorem lt_foldl_max_of_mem (acc : ℕ) {vs : List GenVar} {v : GenVar} (hv : v ∈ vs) :
    v.idx < vs.foldl (fun a w => max a (w.idx + 1)) acc := by
  induction vs generalizing acc with
  | nil => cases hv
  | cons w ws ih =>
    rcases List.mem_cons.mp hv with rfl | hws
    · exact Nat.lt_of_succ_le (le_trans (le_max_right acc (v.idx + 1)) (le_foldl_max _ ws))
    · exact ih (max acc (w.idx + 1)) hws

/-- Any general variable with index at least `freshGenVarIdx vs` does not occur in `vs`. -/
theorem not_mem_of_freshGenVarIdx_le {vs : List GenVar} {x : GenVar}
    (hx : freshGenVarIdx vs ≤ x.idx) : x ∉ vs := by
  intro hmem
  exact Nat.not_lt_of_ge hx (lt_foldl_max_of_mem 0 hmem)

/-- A canonical list of `n` pairwise distinct general variables starting at index `base`. -/
@[expose]
def genVarBlock (base n : ℕ) : List GenVar :=
  (List.range n).map (fun k => ⟨base + k⟩)

/-- Length of `genVarBlock base n`. -/
@[simp]
theorem length_genVarBlock (base n : ℕ) : (genVarBlock base n).length = n := by
  simp [genVarBlock]

/-- Elements of `genVarBlock base n` are pairwise distinct. -/
theorem nodup_genVarBlock (base n : ℕ) : (genVarBlock base n).Nodup := by
  unfold genVarBlock
  refine List.Nodup.map ?_ List.nodup_range
  intro a b h
  have h' : base + a = base + b := congrArg GenVar.idx h
  omega

/-- Every variable in `genVarBlock (freshGenVarIdx vs) n` is absent from `vs`. -/
theorem not_mem_of_mem_genVarBlock_fresh {vs : List GenVar} {n : ℕ} {x : GenVar}
    (hx : x ∈ genVarBlock (freshGenVarIdx vs) n) : x ∉ vs := by
  simp only [genVarBlock, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨k, _, rfl⟩
  exact not_mem_of_freshGenVarIdx_le (Nat.le_add_right _ _)

/-! ### Two-Sorted First-Order Syntax (Section 2.2) -/

/-- Terms of sort `integer` over $\sigma_\Pi$: numerals, integer variables, and `+`, `-`, `×`. -/
inductive IntTerm : Type
  | num : ℤ → IntTerm
  | var : IntVar → IntTerm
  | binOp : ArithOp → IntTerm → IntTerm → IntTerm
  deriving DecidableEq, Repr

/-- Terms of sort `general` over $\sigma_\Pi$: integer terms (subsort inclusion), symbolic
constants, and general variables. -/
inductive GenTerm (Sym : Type u) : Type u
  | ofInt : IntTerm → GenTerm Sym
  | sym : Sym → GenTerm Sym
  | var : GenVar → GenTerm Sym
  deriving DecidableEq, Repr

/-- Two-sorted first-order formulas over $\sigma_\Pi$. -/
inductive Formula (Sym : Type u) : Type u
  | truth : Formula Sym
  | falsum : Formula Sym
  | atom : Sym → List (GenTerm Sym) → Formula Sym
  | eq : GenTerm Sym → GenTerm Sym → Formula Sym
  | cmp : CmpPred → GenTerm Sym → GenTerm Sym → Formula Sym
  | neg : Formula Sym → Formula Sym
  | conj : Formula Sym → Formula Sym → Formula Sym
  | disj : Formula Sym → Formula Sym → Formula Sym
  | imp : Formula Sym → Formula Sym → Formula Sym
  | iff : Formula Sym → Formula Sym → Formula Sym
  | forallGen : GenVar → Formula Sym → Formula Sym
  | existsGen : GenVar → Formula Sym → Formula Sym
  | forallInt : IntVar → Formula Sym → Formula Sym
  | existsInt : IntVar → Formula Sym → Formula Sym
  deriving DecidableEq, Repr

/-- Translate a comparison operator `CmpOp` on two general terms into an atomic formula. -/
@[expose]
def Formula.ofCmpOp {Sym : Type u} : CmpOp → GenTerm Sym → GenTerm Sym → Formula Sym
  | .eq, t₁, t₂ => .eq t₁ t₂
  | .ne, t₁, t₂ => .cmp .ne t₁ t₂
  | .lt, t₁, t₂ => .cmp .lt t₁ t₂
  | .gt, t₁, t₂ => .cmp .gt t₁ t₂
  | .le, t₁, t₂ => .cmp .le t₁ t₂
  | .ge, t₁, t₂ => .cmp .ge t₁ t₂

/-- Finite conjunction of a list of formulas. -/
@[expose]
def Formula.bigAnd {Sym : Type u} : List (Formula Sym) → Formula Sym
  | [] => .truth
  | φ :: φs => .conj φ (bigAnd φs)

/-- Finite disjunction of a list of formulas. -/
@[expose]
def Formula.bigOr {Sym : Type u} : List (Formula Sym) → Formula Sym
  | [] => .falsum
  | φ :: φs => .disj φ (bigOr φs)

/-- Componentwise equality of two lists of general terms (Section 2.2). -/
@[expose]
def Formula.tupleEq {Sym : Type u} (ts us : List (GenTerm Sym)) : Formula Sym :=
  bigAnd ((ts.zip us).map fun p => .eq p.1 p.2)

/-- Universal quantification over a list of general variables. -/
@[expose]
def Formula.forallGens {Sym : Type u} (xs : List GenVar) (φ : Formula Sym) : Formula Sym :=
  xs.foldr Formula.forallGen φ

/-- Existential quantification over a list of general variables. -/
@[expose]
def Formula.existsGens {Sym : Type u} (xs : List GenVar) (φ : Formula Sym) : Formula Sym :=
  xs.foldr Formula.existsGen φ

/-- Universal quantification over a list of integer variables. -/
@[expose]
def Formula.forallInts {Sym : Type u} (is : List IntVar) (φ : Formula Sym) : Formula Sym :=
  is.foldr Formula.forallInt φ

/-- Existential quantification over a list of integer variables. -/
@[expose]
def Formula.existsInts {Sym : Type u} (is : List IntVar) (φ : Formula Sym) : Formula Sym :=
  is.foldr Formula.existsInt φ

/-- Integer variables occurring in an integer term. -/
@[expose]
def IntTerm.intVars : IntTerm → List IntVar
  | .num _ => []
  | .var i => [i]
  | .binOp _ t₁ t₂ => t₁.intVars ++ t₂.intVars

/-- General variables occurring in a general term. -/
@[expose]
def GenTerm.genVars {Sym : Type u} : GenTerm Sym → List GenVar
  | .ofInt _ => []
  | .sym _ => []
  | .var x => [x]

/-- Integer variables occurring in a general term. -/
@[expose]
def GenTerm.intVars {Sym : Type u} : GenTerm Sym → List IntVar
  | .ofInt t => t.intVars
  | .sym _ => []
  | .var _ => []

/-- Free general variables of a formula. -/
@[expose]
def Formula.freeGenVars {Sym : Type u} : Formula Sym → List GenVar
  | .truth => []
  | .falsum => []
  | .atom _ ts => ts.flatMap GenTerm.genVars
  | .eq t₁ t₂ => t₁.genVars ++ t₂.genVars
  | .cmp _ t₁ t₂ => t₁.genVars ++ t₂.genVars
  | .neg φ => φ.freeGenVars
  | .conj φ ψ => φ.freeGenVars ++ ψ.freeGenVars
  | .disj φ ψ => φ.freeGenVars ++ ψ.freeGenVars
  | .imp φ ψ => φ.freeGenVars ++ ψ.freeGenVars
  | .iff φ ψ => φ.freeGenVars ++ ψ.freeGenVars
  | .forallGen x φ => φ.freeGenVars.filter (· != x)
  | .existsGen x φ => φ.freeGenVars.filter (· != x)
  | .forallInt _ φ => φ.freeGenVars
  | .existsInt _ φ => φ.freeGenVars

/-- Free integer variables of a formula. -/
@[expose]
def Formula.freeIntVars {Sym : Type u} : Formula Sym → List IntVar
  | .truth => []
  | .falsum => []
  | .atom _ ts => ts.flatMap GenTerm.intVars
  | .eq t₁ t₂ => t₁.intVars ++ t₂.intVars
  | .cmp _ t₁ t₂ => t₁.intVars ++ t₂.intVars
  | .neg φ => φ.freeIntVars
  | .conj φ ψ => φ.freeIntVars ++ ψ.freeIntVars
  | .disj φ ψ => φ.freeIntVars ++ ψ.freeIntVars
  | .imp φ ψ => φ.freeIntVars ++ ψ.freeIntVars
  | .iff φ ψ => φ.freeIntVars ++ ψ.freeIntVars
  | .forallGen _ φ => φ.freeIntVars
  | .existsGen _ φ => φ.freeIntVars
  | .forallInt i φ => φ.freeIntVars.filter (· != i)
  | .existsInt i φ => φ.freeIntVars.filter (· != i)

/-- A formula is over the signature $\sigma_\Pi$ if every predicate atom occurring in it has its
predicate symbol in `prog`. -/
@[expose]
def Formula.OverSig {Sym : Type u} (prog : RegularProgram Sym) : Formula Sym → Prop
  | .truth => True
  | .falsum => True
  | .atom p ts => ⟨p, ts.length⟩ ∈ prog.predSyms
  | .eq _ _ => True
  | .cmp _ _ _ => True
  | .neg φ => φ.OverSig prog
  | .conj φ ψ => φ.OverSig prog ∧ ψ.OverSig prog
  | .disj φ ψ => φ.OverSig prog ∧ ψ.OverSig prog
  | .imp φ ψ => φ.OverSig prog ∧ ψ.OverSig prog
  | .iff φ ψ => φ.OverSig prog ∧ ψ.OverSig prog
  | .forallGen _ φ => φ.OverSig prog
  | .existsGen _ φ => φ.OverSig prog
  | .forallInt _ φ => φ.OverSig prog
  | .existsInt _ φ => φ.OverSig prog

/-! ### Constructor and Membership API Lemmas -/

@[simp] theorem ArithOp.eval_add (m n : ℤ) : ArithOp.eval .add m n = m + n := rfl
@[simp] theorem ArithOp.eval_sub (m n : ℤ) : ArithOp.eval .sub m n = m - n := rfl
@[simp] theorem ArithOp.eval_mul (m n : ℤ) : ArithOp.eval .mul m n = m * n := rfl

@[simp] theorem CmpOp.eval_eq {α : Type*} [LinearOrder α] (a b : α) :
    CmpOp.eval .eq a b ↔ a = b := Iff.rfl
@[simp] theorem CmpOp.eval_ne {α : Type*} [LinearOrder α] (a b : α) :
    CmpOp.eval .ne a b ↔ a ≠ b := Iff.rfl
@[simp] theorem CmpOp.eval_lt {α : Type*} [LinearOrder α] (a b : α) :
    CmpOp.eval .lt a b ↔ a < b := Iff.rfl
@[simp] theorem CmpOp.eval_gt {α : Type*} [LinearOrder α] (a b : α) :
    CmpOp.eval .gt a b ↔ a > b := Iff.rfl
@[simp] theorem CmpOp.eval_le {α : Type*} [LinearOrder α] (a b : α) :
    CmpOp.eval .le a b ↔ a ≤ b := Iff.rfl
@[simp] theorem CmpOp.eval_ge {α : Type*} [LinearOrder α] (a b : α) :
    CmpOp.eval .ge a b ↔ a ≥ b := Iff.rfl

@[simp] theorem CmpPred.eval_ne {α : Type*} [LinearOrder α] (a b : α) :
    CmpPred.eval .ne a b ↔ a ≠ b := Iff.rfl
@[simp] theorem CmpPred.eval_lt {α : Type*} [LinearOrder α] (a b : α) :
    CmpPred.eval .lt a b ↔ a < b := Iff.rfl
@[simp] theorem CmpPred.eval_gt {α : Type*} [LinearOrder α] (a b : α) :
    CmpPred.eval .gt a b ↔ a > b := Iff.rfl
@[simp] theorem CmpPred.eval_le {α : Type*} [LinearOrder α] (a b : α) :
    CmpPred.eval .le a b ↔ a ≤ b := Iff.rfl
@[simp] theorem CmpPred.eval_ge {α : Type*} [LinearOrder α] (a b : α) :
    CmpPred.eval .ge a b ↔ a ≥ b := Iff.rfl

@[simp] theorem GroundAtom.predSym_mk {Sym : Type u} (p : Sym) (args : List (PrecomputedTerm Sym)) :
    (GroundAtom.mk p args).predSym = ⟨p, args.length⟩ := rfl

@[simp] theorem RegularAtom.predSym_mk {Sym : Type u} (p : Sym) (args : List (RegularArg Sym)) :
    (RegularAtom.mk p args).predSym = ⟨p, args.length⟩ := rfl

@[simp] theorem RegularTerm.vars_num (n : ℤ) : (RegularTerm.num n).vars = [] := rfl
@[simp] theorem RegularTerm.vars_var (x : GenVar) : (RegularTerm.var x).vars = [x] := rfl
@[simp] theorem RegularTerm.vars_binOp (op : ArithOp) (t₁ t₂ : RegularTerm) :
    (RegularTerm.binOp op t₁ t₂).vars = t₁.vars ++ t₂.vars := rfl

@[simp] theorem RegularTerm.arithVars_num (n : ℤ) : (RegularTerm.num n).arithVars = [] := rfl
@[simp] theorem RegularTerm.arithVars_var (x : GenVar) : (RegularTerm.var x).arithVars = [] := rfl
@[simp] theorem RegularTerm.arithVars_binOp (op : ArithOp) (t₁ t₂ : RegularTerm) :
    (RegularTerm.binOp op t₁ t₂).arithVars = t₁.vars ++ t₂.vars := rfl

@[simp] theorem RegularArg.vars_sym {Sym : Type u} (c : Sym) :
    (RegularArg.sym c).vars = [] := rfl
@[simp] theorem RegularArg.vars_term {Sym : Type u} (t : RegularTerm) :
    (RegularArg.term (Sym := Sym) t).vars = t.vars := rfl

@[simp] theorem RegularArg.arithVars_sym {Sym : Type u} (c : Sym) :
    (RegularArg.sym c).arithVars = [] := rfl
@[simp] theorem RegularArg.arithVars_term {Sym : Type u} (t : RegularTerm) :
    (RegularArg.term (Sym := Sym) t).arithVars = t.arithVars := rfl

@[simp] theorem RegularAtom.vars_mk {Sym : Type u} (p : Sym) (args : List (RegularArg Sym)) :
    (RegularAtom.mk p args).vars = args.flatMap RegularArg.vars := rfl
@[simp] theorem RegularAtom.arithVars_mk {Sym : Type u} (p : Sym) (args : List (RegularArg Sym)) :
    (RegularAtom.mk p args).arithVars = args.flatMap RegularArg.arithVars := rfl

theorem RegularAtom.mem_vars_iff {Sym : Type u} {a : RegularAtom Sym} {x : GenVar} :
    x ∈ a.vars ↔ ∃ arg ∈ a.args, x ∈ arg.vars := by
  simp [RegularAtom.vars]

theorem RegularAtom.mem_arithVars_iff {Sym : Type u} {a : RegularAtom Sym} {x : GenVar} :
    x ∈ a.arithVars ↔ ∃ arg ∈ a.args, x ∈ arg.arithVars := by
  simp [RegularAtom.arithVars]

@[simp] theorem RegularComparison.vars_cmp {Sym : Type u} (op : CmpOp)
    (a₁ a₂ : RegularArg Sym) :
    (RegularComparison.cmp op a₁ a₂).vars = a₁.vars ++ a₂.vars := rfl
@[simp] theorem RegularComparison.vars_interval {Sym : Type u} (t₁ t₂ t₃ : RegularTerm) :
    (RegularComparison.interval (Sym := Sym) t₁ t₂ t₃).vars =
      t₁.vars ++ t₂.vars ++ t₃.vars := rfl

@[simp] theorem RegularComparison.criticalVars_cmp {Sym : Type u} (op : CmpOp)
    (a₁ a₂ : RegularArg Sym) :
    (RegularComparison.cmp op a₁ a₂).criticalVars = a₁.arithVars ++ a₂.arithVars := rfl
@[simp] theorem RegularComparison.criticalVars_interval {Sym : Type u} (t₁ t₂ t₃ : RegularTerm) :
    (RegularComparison.interval (Sym := Sym) t₁ t₂ t₃).criticalVars =
      t₁.vars ++ t₂.vars ++ t₃.vars := rfl

@[simp] theorem BodyElem.vars_posAtom {Sym : Type u} (a : RegularAtom Sym) :
    (BodyElem.posAtom a).vars = a.vars := rfl
@[simp] theorem BodyElem.vars_negAtom {Sym : Type u} (a : RegularAtom Sym) :
    (BodyElem.negAtom a).vars = a.vars := rfl
@[simp] theorem BodyElem.vars_comp {Sym : Type u} (c : RegularComparison Sym) :
    (BodyElem.comp c).vars = c.vars := rfl

@[simp] theorem BodyElem.criticalVars_posAtom {Sym : Type u} (a : RegularAtom Sym) :
    (BodyElem.posAtom a).criticalVars = a.arithVars := rfl
@[simp] theorem BodyElem.criticalVars_negAtom {Sym : Type u} (a : RegularAtom Sym) :
    (BodyElem.negAtom a).criticalVars = a.arithVars := rfl
@[simp] theorem BodyElem.criticalVars_comp {Sym : Type u} (c : RegularComparison Sym) :
    (BodyElem.comp c).criticalVars = c.criticalVars := rfl

@[simp] theorem BodyElem.predSyms_posAtom {Sym : Type u} (a : RegularAtom Sym) :
    (BodyElem.posAtom a).predSyms = [a.predSym] := rfl
@[simp] theorem BodyElem.predSyms_negAtom {Sym : Type u} (a : RegularAtom Sym) :
    (BodyElem.negAtom a).predSyms = [a.predSym] := rfl
@[simp] theorem BodyElem.predSyms_comp {Sym : Type u} (c : RegularComparison Sym) :
    (BodyElem.comp c).predSyms = [] := rfl

@[simp] theorem RuleHead.vars_basic {Sym : Type u} (a : RegularAtom Sym) :
    (RuleHead.basic a).vars = a.vars := rfl
@[simp] theorem RuleHead.vars_choice {Sym : Type u} (a : RegularAtom Sym) :
    (RuleHead.choice a).vars = a.vars := rfl
@[simp] theorem RuleHead.vars_constraint {Sym : Type u} :
    (RuleHead.constraint (Sym := Sym)).vars = [] := rfl

@[simp] theorem RuleHead.criticalVars_basic {Sym : Type u} (a : RegularAtom Sym) :
    (RuleHead.basic a).criticalVars = a.arithVars := rfl
@[simp] theorem RuleHead.criticalVars_choice {Sym : Type u} (a : RegularAtom Sym) :
    (RuleHead.choice a).criticalVars = a.arithVars := rfl
@[simp] theorem RuleHead.criticalVars_constraint {Sym : Type u} :
    (RuleHead.constraint (Sym := Sym)).criticalVars = [] := rfl

@[simp] theorem RuleHead.predSyms_basic {Sym : Type u} (a : RegularAtom Sym) :
    (RuleHead.basic a).predSyms = [a.predSym] := rfl
@[simp] theorem RuleHead.predSyms_choice {Sym : Type u} (a : RegularAtom Sym) :
    (RuleHead.choice a).predSyms = [a.predSym] := rfl
@[simp] theorem RuleHead.predSyms_constraint {Sym : Type u} :
    (RuleHead.constraint (Sym := Sym)).predSyms = [] := rfl

@[simp] theorem RegularRule.vars_mk {Sym : Type u} (h : RuleHead Sym) (b : List (BodyElem Sym)) :
    (RegularRule.mk h b).vars = (h.vars ++ b.flatMap BodyElem.vars).dedup := rfl
@[simp] theorem RegularRule.bodyCriticalVars_mk {Sym : Type u} (h : RuleHead Sym)
    (b : List (BodyElem Sym)) :
    (RegularRule.mk h b).bodyCriticalVars = (b.flatMap BodyElem.criticalVars).dedup := rfl
@[simp] theorem RegularRule.headCriticalVars_mk {Sym : Type u} (h : RuleHead Sym)
    (b : List (BodyElem Sym)) :
    (RegularRule.mk h b).headCriticalVars = h.criticalVars.dedup := rfl
@[simp] theorem RegularRule.criticalVars_mk {Sym : Type u} (h : RuleHead Sym)
    (b : List (BodyElem Sym)) :
    (RegularRule.mk h b).criticalVars =
      (h.criticalVars ++ b.flatMap BodyElem.criticalVars).dedup := rfl
@[simp] theorem RegularRule.predSyms_mk {Sym : Type u} (h : RuleHead Sym)
    (b : List (BodyElem Sym)) :
    (RegularRule.mk h b).predSyms = h.predSyms ++ b.flatMap BodyElem.predSyms := rfl

theorem RegularRule.mem_vars_iff {Sym : Type u} {R : RegularRule Sym} {x : GenVar} :
    x ∈ R.vars ↔ x ∈ R.head.vars ∨ ∃ b ∈ R.body, x ∈ b.vars := by
  simp [RegularRule.vars]

theorem RegularRule.mem_bodyCriticalVars_iff {Sym : Type u} {R : RegularRule Sym} {x : GenVar} :
    x ∈ R.bodyCriticalVars ↔ ∃ b ∈ R.body, x ∈ b.criticalVars := by
  simp [RegularRule.bodyCriticalVars]

theorem RegularRule.mem_criticalVars_iff {Sym : Type u} {R : RegularRule Sym} {x : GenVar} :
    x ∈ R.criticalVars ↔ x ∈ R.head.criticalVars ∨ ∃ b ∈ R.body, x ∈ b.criticalVars := by
  simp [RegularRule.criticalVars]

theorem RegularRule.nodup_vars {Sym : Type u} (R : RegularRule Sym) : R.vars.Nodup :=
  List.nodup_dedup _

theorem RegularRule.nodup_criticalVars {Sym : Type u} (R : RegularRule Sym) :
    R.criticalVars.Nodup :=
  List.nodup_dedup _

theorem RegularRule.nodup_bodyCriticalVars {Sym : Type u} (R : RegularRule Sym) :
    R.bodyCriticalVars.Nodup :=
  List.nodup_dedup _

theorem RegularRule.criticalVars_eq_bodyCriticalVars_of_constraint {Sym : Type u}
    {R : RegularRule Sym} (hR : R.head = .constraint) :
    R.criticalVars = R.bodyCriticalVars := by
  simp [RegularRule.criticalVars, RegularRule.bodyCriticalVars, hR]

theorem RegularRule.mem_predSyms_iff {Sym : Type u} {R : RegularRule Sym} {ps : PredSym Sym} :
    ps ∈ R.predSyms ↔ ps ∈ R.head.predSyms ∨ ∃ b ∈ R.body, ps ∈ b.predSyms := by
  simp [RegularRule.predSyms]

@[simp] theorem RegularProgram.vars_nil {Sym : Type u} :
    RegularProgram.vars ([] : RegularProgram Sym) = [] := rfl

@[simp] theorem RegularProgram.vars_cons {Sym : Type u} (R : RegularRule Sym)
    (prog : RegularProgram Sym) :
    RegularProgram.vars (R :: prog) = (R.vars ++ prog.flatMap RegularRule.vars).dedup := rfl

theorem RegularProgram.mem_vars_iff {Sym : Type u} {prog : RegularProgram Sym} {x : GenVar} :
    x ∈ prog.vars ↔ ∃ R ∈ prog, x ∈ R.vars := by
  simp [RegularProgram.vars]

@[simp] theorem RegularProgram.predSyms_nil {Sym : Type u} :
    RegularProgram.predSyms ([] : RegularProgram Sym) = [] := rfl

@[simp] theorem RegularProgram.predSyms_cons {Sym : Type u} (R : RegularRule Sym)
    (prog : RegularProgram Sym) :
    RegularProgram.predSyms (R :: prog) = R.predSyms ++ prog.predSyms := rfl

theorem RegularProgram.mem_predSyms_iff {Sym : Type u} {prog : RegularProgram Sym}
    {ps : PredSym Sym} :
    ps ∈ prog.predSyms ↔ ∃ R ∈ prog, ps ∈ R.predSyms := by
  simp [RegularProgram.predSyms]

theorem RegularProgram.mem_herbrandBase_iff {Sym : Type u} {prog : RegularProgram Sym}
    {a : GroundAtom Sym} :
    a ∈ prog.herbrandBase ↔ a.predSym ∈ prog.predSyms :=
  Iff.rfl

@[simp] theorem freshGenVarIdx_nil : freshGenVarIdx [] = 0 := rfl

private theorem foldl_max_gen_eq (acc : ℕ) (vs : List GenVar) :
    vs.foldl (fun a v => max a (v.idx + 1)) acc = max acc (freshGenVarIdx vs) := by
  induction vs generalizing acc with
  | nil => simp [freshGenVarIdx]
  | cons v vs ih =>
    simp only [freshGenVarIdx, List.foldl_cons, max_eq_right (Nat.zero_le _)]
    rw [ih, ih (v.idx + 1), max_assoc]

@[simp] theorem freshGenVarIdx_cons (v : GenVar) (vs : List GenVar) :
    freshGenVarIdx (v :: vs) = max (v.idx + 1) (freshGenVarIdx vs) := by
  simp only [freshGenVarIdx, List.foldl_cons, max_eq_right (Nat.zero_le _)]
  exact foldl_max_gen_eq (v.idx + 1) vs

@[simp] theorem Formula.ofCmpOp_eq {Sym : Type u} (t₁ t₂ : GenTerm Sym) :
    Formula.ofCmpOp .eq t₁ t₂ = .eq t₁ t₂ := rfl
@[simp] theorem Formula.ofCmpOp_ne {Sym : Type u} (t₁ t₂ : GenTerm Sym) :
    Formula.ofCmpOp .ne t₁ t₂ = .cmp .ne t₁ t₂ := rfl
@[simp] theorem Formula.ofCmpOp_lt {Sym : Type u} (t₁ t₂ : GenTerm Sym) :
    Formula.ofCmpOp .lt t₁ t₂ = .cmp .lt t₁ t₂ := rfl
@[simp] theorem Formula.ofCmpOp_gt {Sym : Type u} (t₁ t₂ : GenTerm Sym) :
    Formula.ofCmpOp .gt t₁ t₂ = .cmp .gt t₁ t₂ := rfl
@[simp] theorem Formula.ofCmpOp_le {Sym : Type u} (t₁ t₂ : GenTerm Sym) :
    Formula.ofCmpOp .le t₁ t₂ = .cmp .le t₁ t₂ := rfl
@[simp] theorem Formula.ofCmpOp_ge {Sym : Type u} (t₁ t₂ : GenTerm Sym) :
    Formula.ofCmpOp .ge t₁ t₂ = .cmp .ge t₁ t₂ := rfl

@[simp] theorem Formula.bigAnd_nil {Sym : Type u} :
    Formula.bigAnd ([] : List (Formula Sym)) = .truth := rfl
@[simp] theorem Formula.bigAnd_cons {Sym : Type u} (φ : Formula Sym) (φs : List (Formula Sym)) :
    Formula.bigAnd (φ :: φs) = .conj φ (Formula.bigAnd φs) := rfl

@[simp] theorem Formula.bigOr_nil {Sym : Type u} :
    Formula.bigOr ([] : List (Formula Sym)) = .falsum := rfl
@[simp] theorem Formula.bigOr_cons {Sym : Type u} (φ : Formula Sym) (φs : List (Formula Sym)) :
    Formula.bigOr (φ :: φs) = .disj φ (Formula.bigOr φs) := rfl

@[simp] theorem Formula.tupleEq_nil_left {Sym : Type u} (us : List (GenTerm Sym)) :
    Formula.tupleEq [] us = .truth := rfl
@[simp] theorem Formula.tupleEq_nil_right {Sym : Type u} (ts : List (GenTerm Sym)) :
    Formula.tupleEq ts [] = .truth := by
  cases ts <;> rfl
@[simp] theorem Formula.tupleEq_cons_cons {Sym : Type u} (t u : GenTerm Sym)
    (ts us : List (GenTerm Sym)) :
    Formula.tupleEq (t :: ts) (u :: us) = .conj (.eq t u) (Formula.tupleEq ts us) := rfl

@[simp] theorem Formula.forallGens_nil {Sym : Type u} (φ : Formula Sym) :
    Formula.forallGens [] φ = φ := rfl
@[simp] theorem Formula.forallGens_cons {Sym : Type u} (x : GenVar) (xs : List GenVar)
    (φ : Formula Sym) :
    Formula.forallGens (x :: xs) φ = .forallGen x (Formula.forallGens xs φ) := rfl

@[simp] theorem Formula.existsGens_nil {Sym : Type u} (φ : Formula Sym) :
    Formula.existsGens [] φ = φ := rfl
@[simp] theorem Formula.existsGens_cons {Sym : Type u} (x : GenVar) (xs : List GenVar)
    (φ : Formula Sym) :
    Formula.existsGens (x :: xs) φ = .existsGen x (Formula.existsGens xs φ) := rfl

@[simp] theorem Formula.forallInts_nil {Sym : Type u} (φ : Formula Sym) :
    Formula.forallInts [] φ = φ := rfl
@[simp] theorem Formula.forallInts_cons {Sym : Type u} (i : IntVar) (is : List IntVar)
    (φ : Formula Sym) :
    Formula.forallInts (i :: is) φ = .forallInt i (Formula.forallInts is φ) := rfl

@[simp] theorem Formula.existsInts_nil {Sym : Type u} (φ : Formula Sym) :
    Formula.existsInts [] φ = φ := rfl
@[simp] theorem Formula.existsInts_cons {Sym : Type u} (i : IntVar) (is : List IntVar)
    (φ : Formula Sym) :
    Formula.existsInts (i :: is) φ = .existsInt i (Formula.existsInts is φ) := rfl

@[simp] theorem IntTerm.intVars_num (n : ℤ) : (IntTerm.num n).intVars = [] := rfl
@[simp] theorem IntTerm.intVars_var (i : IntVar) : (IntTerm.var i).intVars = [i] := rfl
@[simp] theorem IntTerm.intVars_binOp (op : ArithOp) (t₁ t₂ : IntTerm) :
    (IntTerm.binOp op t₁ t₂).intVars = t₁.intVars ++ t₂.intVars := rfl

@[simp] theorem GenTerm.genVars_ofInt {Sym : Type u} (t : IntTerm) :
    (GenTerm.ofInt (Sym := Sym) t).genVars = [] := rfl
@[simp] theorem GenTerm.genVars_sym {Sym : Type u} (c : Sym) :
    (GenTerm.sym c).genVars = [] := rfl
@[simp] theorem GenTerm.genVars_var {Sym : Type u} (x : GenVar) :
    (GenTerm.var (Sym := Sym) x).genVars = [x] := rfl

@[simp] theorem GenTerm.intVars_ofInt {Sym : Type u} (t : IntTerm) :
    (GenTerm.ofInt (Sym := Sym) t).intVars = t.intVars := rfl
@[simp] theorem GenTerm.intVars_sym {Sym : Type u} (c : Sym) :
    (GenTerm.sym c).intVars = [] := rfl
@[simp] theorem GenTerm.intVars_var {Sym : Type u} (x : GenVar) :
    (GenTerm.var (Sym := Sym) x).intVars = [] := rfl

@[simp] theorem Formula.freeGenVars_truth {Sym : Type u} :
    (Formula.truth (Sym := Sym)).freeGenVars = [] := rfl
@[simp] theorem Formula.freeGenVars_falsum {Sym : Type u} :
    (Formula.falsum (Sym := Sym)).freeGenVars = [] := rfl
@[simp] theorem Formula.freeGenVars_atom {Sym : Type u} (p : Sym) (ts : List (GenTerm Sym)) :
    (Formula.atom p ts).freeGenVars = ts.flatMap GenTerm.genVars := rfl
@[simp] theorem Formula.freeGenVars_eq {Sym : Type u} (t₁ t₂ : GenTerm Sym) :
    (Formula.eq t₁ t₂).freeGenVars = t₁.genVars ++ t₂.genVars := rfl
@[simp] theorem Formula.freeGenVars_cmp {Sym : Type u} (op : CmpPred) (t₁ t₂ : GenTerm Sym) :
    (Formula.cmp op t₁ t₂).freeGenVars = t₁.genVars ++ t₂.genVars := rfl
@[simp] theorem Formula.freeGenVars_neg {Sym : Type u} (φ : Formula Sym) :
    (Formula.neg φ).freeGenVars = φ.freeGenVars := rfl
@[simp] theorem Formula.freeGenVars_conj {Sym : Type u} (φ ψ : Formula Sym) :
    (Formula.conj φ ψ).freeGenVars = φ.freeGenVars ++ ψ.freeGenVars := rfl
@[simp] theorem Formula.freeGenVars_disj {Sym : Type u} (φ ψ : Formula Sym) :
    (Formula.disj φ ψ).freeGenVars = φ.freeGenVars ++ ψ.freeGenVars := rfl
@[simp] theorem Formula.freeGenVars_imp {Sym : Type u} (φ ψ : Formula Sym) :
    (Formula.imp φ ψ).freeGenVars = φ.freeGenVars ++ ψ.freeGenVars := rfl
@[simp] theorem Formula.freeGenVars_iff {Sym : Type u} (φ ψ : Formula Sym) :
    (Formula.iff φ ψ).freeGenVars = φ.freeGenVars ++ ψ.freeGenVars := rfl
@[simp] theorem Formula.freeGenVars_forallGen {Sym : Type u} (x : GenVar) (φ : Formula Sym) :
    (Formula.forallGen x φ).freeGenVars = φ.freeGenVars.filter (· != x) := rfl
@[simp] theorem Formula.freeGenVars_existsGen {Sym : Type u} (x : GenVar) (φ : Formula Sym) :
    (Formula.existsGen x φ).freeGenVars = φ.freeGenVars.filter (· != x) := rfl
@[simp] theorem Formula.freeGenVars_forallInt {Sym : Type u} (i : IntVar) (φ : Formula Sym) :
    (Formula.forallInt i φ).freeGenVars = φ.freeGenVars := rfl
@[simp] theorem Formula.freeGenVars_existsInt {Sym : Type u} (i : IntVar) (φ : Formula Sym) :
    (Formula.existsInt i φ).freeGenVars = φ.freeGenVars := rfl

@[simp] theorem Formula.freeIntVars_truth {Sym : Type u} :
    (Formula.truth (Sym := Sym)).freeIntVars = [] := rfl
@[simp] theorem Formula.freeIntVars_falsum {Sym : Type u} :
    (Formula.falsum (Sym := Sym)).freeIntVars = [] := rfl
@[simp] theorem Formula.freeIntVars_atom {Sym : Type u} (p : Sym) (ts : List (GenTerm Sym)) :
    (Formula.atom p ts).freeIntVars = ts.flatMap GenTerm.intVars := rfl
@[simp] theorem Formula.freeIntVars_eq {Sym : Type u} (t₁ t₂ : GenTerm Sym) :
    (Formula.eq t₁ t₂).freeIntVars = t₁.intVars ++ t₂.intVars := rfl
@[simp] theorem Formula.freeIntVars_cmp {Sym : Type u} (op : CmpPred) (t₁ t₂ : GenTerm Sym) :
    (Formula.cmp op t₁ t₂).freeIntVars = t₁.intVars ++ t₂.intVars := rfl
@[simp] theorem Formula.freeIntVars_neg {Sym : Type u} (φ : Formula Sym) :
    (Formula.neg φ).freeIntVars = φ.freeIntVars := rfl
@[simp] theorem Formula.freeIntVars_conj {Sym : Type u} (φ ψ : Formula Sym) :
    (Formula.conj φ ψ).freeIntVars = φ.freeIntVars ++ ψ.freeIntVars := rfl
@[simp] theorem Formula.freeIntVars_disj {Sym : Type u} (φ ψ : Formula Sym) :
    (Formula.disj φ ψ).freeIntVars = φ.freeIntVars ++ ψ.freeIntVars := rfl
@[simp] theorem Formula.freeIntVars_imp {Sym : Type u} (φ ψ : Formula Sym) :
    (Formula.imp φ ψ).freeIntVars = φ.freeIntVars ++ ψ.freeIntVars := rfl
@[simp] theorem Formula.freeIntVars_iff {Sym : Type u} (φ ψ : Formula Sym) :
    (Formula.iff φ ψ).freeIntVars = φ.freeIntVars ++ ψ.freeIntVars := rfl
@[simp] theorem Formula.freeIntVars_forallGen {Sym : Type u} (x : GenVar) (φ : Formula Sym) :
    (Formula.forallGen x φ).freeIntVars = φ.freeIntVars := rfl
@[simp] theorem Formula.freeIntVars_existsGen {Sym : Type u} (x : GenVar) (φ : Formula Sym) :
    (Formula.existsGen x φ).freeIntVars = φ.freeIntVars := rfl
@[simp] theorem Formula.freeIntVars_forallInt {Sym : Type u} (i : IntVar) (φ : Formula Sym) :
    (Formula.forallInt i φ).freeIntVars = φ.freeIntVars.filter (· != i) := rfl
@[simp] theorem Formula.freeIntVars_existsInt {Sym : Type u} (i : IntVar) (φ : Formula Sym) :
    (Formula.existsInt i φ).freeIntVars = φ.freeIntVars.filter (· != i) := rfl

/-- `existsGens` over a concatenated list decomposes into nested `existsGens`. -/
theorem existsGens_append {Sym : Type u} (xs ys : List GenVar) (φ : Formula Sym) :
    Formula.existsGens (xs ++ ys) φ = Formula.existsGens xs (Formula.existsGens ys φ) := by
  simp [Formula.existsGens, List.foldr_append]

/-- `existsInts` over a concatenated list decomposes into nested `existsInts`. -/
theorem existsInts_append {Sym : Type u} (is js : List IntVar) (φ : Formula Sym) :
    Formula.existsInts (is ++ js) φ = Formula.existsInts is (Formula.existsInts js φ) := by
  simp [Formula.existsInts, List.foldr_append]

end Papers.arxiv_2305_15360
