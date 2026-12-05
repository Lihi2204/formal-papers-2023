module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Zhao, Ziyan An, Meiyi Ma, Taylor
   Johnson, "EduSAT: A Pedagogical Tool for Theory and Applications of Boolean Satisfiability",
   arXiv:2308.07890, https://arxiv.org/abs/2308.07890. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CSP
public import Papers.arxiv_2308_07890.DPLL
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Integer-Arithmetic SMT, SAT-to-CSP Reduction, Backtracking, and Min-Conflicts

Formalizes EduSAT's integer-arithmetic SMT language and solver architecture from Sections 2 and
2.2 (`main.tex:74, 82`) of `arXiv:2308.07890`:

* Integer arithmetic expressions with `+`, `-`, `×`, and floor division `//` (guarded against
  division by zero via `Option ℤ`), and comparison atoms `>`, `<`, `≤`, `≥`, `=` (`main.tex:74`).
* Boolean abstraction of arithmetic atoms into a propositional SAT skeleton and substitution of
  SAT realizations into a canonical `Cslib.Logic.PL.CSP` instance (`main.tex:82`).
* Sound and complete finite-domain recursive backtracking CSP and SMT solvers over a
  user-specified finite integer search space (`main.tex:74, 82`).
* Min-conflicts local search: soundness, single-step conflict non-increase, equivalence between
  variable-local and global conflict minimization, bounded-iteration incompleteness via Hamming
  distance, and strict local-minimum trapping (`main.tex:82`).

All theorems are proved under standard Lean axioms on canonical `Cslib.Logic.PL.CSP` and
`Cslib.Logic.PL.CNF` carriers.

## Main definitions

* `Papers.arxiv_2308_07890.ArithExpr`, `Papers.arxiv_2308_07890.ArithRel`,
  `Papers.arxiv_2308_07890.ArithAtom`, `Papers.arxiv_2308_07890.SMTFormula`: EduSAT's
  integer SMT syntax and division-safe `Option` semantics (`main.tex:74`).
* `Papers.arxiv_2308_07890.SMTFormula.toSkeletonCNF`,
  `Papers.arxiv_2308_07890.SMTFormula.inducedCSP`, `Papers.arxiv_2308_07890.smtCSPSem`:
  propositional abstraction and induced `Cslib.Logic.PL.CSP` encoding (`main.tex:82`).
* `Papers.arxiv_2308_07890.cspBacktrack`, `Papers.arxiv_2308_07890.smtSolveBacktrack`:
  finite-domain recursive backtracking CSP and SMT solvers (`main.tex:74, 82`).
* `Papers.arxiv_2308_07890.conflictCount`, `Papers.arxiv_2308_07890.minConflictsStep`,
  `Papers.arxiv_2308_07890.minConflicts`: min-conflicts CSP local search (`main.tex:82`).

## Main results

* `Papers.arxiv_2308_07890.smt_eval?_eq_some_true_iff_exists_boolModel_csp`: exact equivalence
  between SMT satisfaction and existence of a SAT skeleton model whose induced
  `Cslib.Logic.PL.CSP` is satisfied.
* `Papers.arxiv_2308_07890.cspBacktrack_isSome_iff`,
  `Papers.arxiv_2308_07890.smtSolveBacktrack_isSome_iff`: soundness and completeness of
  finite-domain backtracking CSP and SMT solving.
* `Papers.arxiv_2308_07890.minConflicts_sound`,
  `Papers.arxiv_2308_07890.minConflictsStep_conflictCount_le`: soundness and monotone conflict
  non-increase of min-conflicts.
* `Papers.arxiv_2308_07890.minConflicts_none_of_lt_hamming`,
  `Papers.arxiv_2308_07890.minConflicts_trapped_in_strict_local_minimum`: rigorous
  incompleteness theorems matching `main.tex:82`.
-/

public section

namespace Papers.arxiv_2308_07890

open Cslib.Logic.PL

/-! ### EduSAT integer-arithmetic SMT syntax and division-safe semantics (`main.tex:74`) -/

/-- Integer arithmetic expressions over variables `V` with `+`, `-`, `×`, and integer division `//`
(`main.tex:74`). -/
inductive ArithExpr (V : Type*) : Type _
  /-- An integer constant. -/
  | const (c : ℤ)
  /-- An integer variable. -/
  | var (v : V)
  /-- Integer addition `+`. -/
  | add (e₁ e₂ : ArithExpr V)
  /-- Integer subtraction `-`. -/
  | sub (e₁ e₂ : ArithExpr V)
  /-- Integer multiplication `×`. -/
  | mul (e₁ e₂ : ArithExpr V)
  /-- Integer floor division `//` (returns `none` on division by zero). -/
  | fdiv (e₁ e₂ : ArithExpr V)
  deriving DecidableEq, Repr

namespace ArithExpr

variable {V : Type*}

/-- Division-safe evaluation of an arithmetic expression under `ρ : V → ℤ`, using floor division
`Int.fdiv` for `//` and returning `none` if a divisor evaluates to `0`. -/
def eval? (ρ : V → ℤ) : ArithExpr V → Option ℤ
  | .const c => some c
  | .var v => some (ρ v)
  | .add e₁ e₂ =>
    match e₁.eval? ρ, e₂.eval? ρ with
    | some a, some b => some (a + b)
    | _, _ => none
  | .sub e₁ e₂ =>
    match e₁.eval? ρ, e₂.eval? ρ with
    | some a, some b => some (a - b)
    | _, _ => none
  | .mul e₁ e₂ =>
    match e₁.eval? ρ, e₂.eval? ρ with
    | some a, some b => some (a * b)
    | _, _ => none
  | .fdiv e₁ e₂ =>
    match e₁.eval? ρ, e₂.eval? ρ with
    | some a, some b => if b = 0 then none else some (Int.fdiv a b)
    | _, _ => none

/-- Evaluating a constant expression returns `some c`. -/
@[simp] theorem eval?_const (ρ : V → ℤ) (c : ℤ) : (const c).eval? ρ = some c := by
  simp [eval?]

/-- Evaluating a variable expression returns `some (ρ v)`. -/
@[simp] theorem eval?_var (ρ : V → ℤ) (v : V) : (var v).eval? ρ = some (ρ v) := by
  simp [eval?]

/-- Evaluating `sub e₁ e₂` when both sub-expressions succeed. -/
theorem eval?_sub_of_some {ρ : V → ℤ} {e₁ e₂ : ArithExpr V} {a b : ℤ}
    (h₁ : e₁.eval? ρ = some a) (h₂ : e₂.eval? ρ = some b) :
    (sub e₁ e₂).eval? ρ = some (a - b) := by
  simp [eval?, h₁, h₂]

/-- All variable occurrences in an arithmetic expression. -/
def vars : ArithExpr V → List V
  | .const _ => []
  | .var v => [v]
  | .add e₁ e₂ => e₁.vars ++ e₂.vars
  | .sub e₁ e₂ => e₁.vars ++ e₂.vars
  | .mul e₁ e₂ => e₁.vars ++ e₂.vars
  | .fdiv e₁ e₂ => e₁.vars ++ e₂.vars

/-- Evaluation of an arithmetic expression depends only on its occurring variables. -/
theorem eval?_congr {e : ArithExpr V} {ρ τ : V → ℤ} (h : ∀ v ∈ e.vars, ρ v = τ v) :
    e.eval? ρ = e.eval? τ := by
  induction e with
  | const c => rfl
  | var v =>
    simp only [eval?_var]
    exact congrArg some (h v (by simp [vars]))
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [eval?]
    rw [ih₁ fun v hv => h v (List.mem_append_left _ hv),
      ih₂ fun v hv => h v (List.mem_append_right _ hv)]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [eval?]
    rw [ih₁ fun v hv => h v (List.mem_append_left _ hv),
      ih₂ fun v hv => h v (List.mem_append_right _ hv)]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [eval?]
    rw [ih₁ fun v hv => h v (List.mem_append_left _ hv),
      ih₂ fun v hv => h v (List.mem_append_right _ hv)]
  | fdiv e₁ e₂ ih₁ ih₂ =>
    simp only [eval?]
    rw [ih₁ fun v hv => h v (List.mem_append_left _ hv),
      ih₂ fun v hv => h v (List.mem_append_right _ hv)]

end ArithExpr

/-- The five integer comparison operators supported by EduSAT (`main.tex:74`):
`>`, `<`, `≤`, `≥`, `=`. -/
inductive ArithRel : Type
  /-- Strict greater-than (`>`). -/
  | gt
  /-- Strict less-than (`<`). -/
  | lt
  /-- Less-than-or-equal (`≤`). -/
  | le
  /-- Greater-than-or-equal (`≥`). -/
  | ge
  /-- Integer equality (`=`). -/
  | eq
  deriving DecidableEq, Repr

/-- Boolean semantics of `ArithRel` on integers. -/
def ArithRel.eval : ArithRel → ℤ → ℤ → Bool
  | .gt, a, b => decide (a > b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => decide (a = b)

/-- Evaluating `ArithRel.eq` checks integer equality. -/
@[simp] theorem ArithRel.eval_eq (a b : ℤ) : ArithRel.eq.eval a b = decide (a = b) := by
  simp [ArithRel.eval]

/-- An atomic integer comparison predicate `lhs ∼ rhs` (`main.tex:74`). -/
@[ext]
structure ArithAtom (V : Type*) : Type _ where
  /-- Comparison operator. -/
  rel : ArithRel
  /-- Left-hand arithmetic expression. -/
  lhs : ArithExpr V
  /-- Right-hand arithmetic expression. -/
  rhs : ArithExpr V
  deriving DecidableEq, Repr

namespace ArithAtom

variable {V : Type*}

/-- Division-safe Boolean evaluation of an arithmetic atom. -/
def eval? (ρ : V → ℤ) (a : ArithAtom V) : Option Bool :=
  match a.lhs.eval? ρ, a.rhs.eval? ρ with
  | some x, some y => some (a.rel.eval x y)
  | _, _ => none

/-- Evaluation of an equality atom when both sides succeed. -/
theorem eval?_eq_of_some {ρ : V → ℤ} {e₁ e₂ : ArithExpr V} {x y : ℤ}
    (h₁ : e₁.eval? ρ = some x) (h₂ : e₂.eval? ρ = some y) :
    (ArithAtom.mk .eq e₁ e₂).eval? ρ = some (decide (x = y)) := by
  simp [eval?, h₁, h₂]

/-- All variable occurrences in an arithmetic atom. -/
def vars (a : ArithAtom V) : List V :=
  a.lhs.vars ++ a.rhs.vars

/-- Atom evaluation depends only on the variables occurring in the atom. -/
theorem eval?_congr {a : ArithAtom V} {ρ τ : V → ℤ} (h : ∀ v ∈ a.vars, ρ v = τ v) :
    a.eval? ρ = a.eval? τ := by
  simp only [eval?]
  rw [ArithExpr.eval?_congr fun v hv => h v (List.mem_append_left _ hv),
    ArithExpr.eval?_congr fun v hv => h v (List.mem_append_right _ hv)]

end ArithAtom

/-- EduSAT's quantifier-free integer-arithmetic SMT formulas (`main.tex:74`). -/
inductive SMTFormula (V : Type*) : Type _
  /-- Boolean constant. -/
  | const (b : Bool)
  /-- Atomic integer comparison. -/
  | atom (a : ArithAtom V)
  /-- Logical negation. -/
  | not (φ : SMTFormula V)
  /-- Logical conjunction. -/
  | and (φ₁ φ₂ : SMTFormula V)
  /-- Logical disjunction. -/
  | or (φ₁ φ₂ : SMTFormula V)
  deriving DecidableEq, Repr

namespace SMTFormula

variable {V : Type*}

/-- Strict division-safe evaluation of an SMT formula: returns `none` if any occurring atom
divides by zero, and otherwise `some b`. -/
def eval? (ρ : V → ℤ) : SMTFormula V → Option Bool
  | .const b => some b
  | .atom a => a.eval? ρ
  | .not φ => (φ.eval? ρ).map (!·)
  | .and φ₁ φ₂ =>
    match φ₁.eval? ρ, φ₂.eval? ρ with
    | some b₁, some b₂ => some (b₁ && b₂)
    | _, _ => none
  | .or φ₁ φ₂ =>
    match φ₁.eval? ρ, φ₂.eval? ρ with
    | some b₁, some b₂ => some (b₁ || b₂)
    | _, _ => none

/-- Evaluating a constant SMT formula returns `some b`. -/
@[simp] theorem eval?_const (ρ : V → ℤ) (b : Bool) : (const b).eval? ρ = some b := by
  simp [eval?]

/-- Evaluating an atomic SMT formula evaluates its arithmetic atom. -/
@[simp] theorem eval?_atom (ρ : V → ℤ) (a : ArithAtom V) : (atom a).eval? ρ = a.eval? ρ := by
  simp [eval?]

/-- Evaluation of a negated SMT formula equals `some true` iff the inner formula equals
`some false`. -/
theorem eval?_not_eq_some_true_iff (ρ : V → ℤ) (φ : SMTFormula V) :
    (not φ).eval? ρ = some true ↔ φ.eval? ρ = some false := by
  simp only [eval?]
  cases φ.eval? ρ with
  | none => simp
  | some b => cases b <;> simp

/-- Evaluation of a conjunction equals `some true` iff both conjuncts equal `some true`. -/
theorem eval?_and_eq_some_true_iff (ρ : V → ℤ) (φ₁ φ₂ : SMTFormula V) :
    (and φ₁ φ₂).eval? ρ = some true ↔ φ₁.eval? ρ = some true ∧ φ₂.eval? ρ = some true := by
  simp only [eval?]
  cases φ₁.eval? ρ <;> cases φ₂.eval? ρ <;> simp

/-- Conjunction of a list of SMT formulas. -/
def bigAnd : List (SMTFormula V) → SMTFormula V
  | [] => .const true
  | φ :: φs => .and φ (bigAnd φs)

/-- `bigAnd` evaluates to `some true` iff every formula in the list evaluates to `some true`. -/
theorem eval?_bigAnd_eq_some_true_iff (ρ : V → ℤ) (φs : List (SMTFormula V)) :
    (bigAnd φs).eval? ρ = some true ↔ ∀ φ ∈ φs, φ.eval? ρ = some true := by
  induction φs with
  | nil => simp [bigAnd]
  | cons φ φs ih =>
    simp only [bigAnd, eval?_and_eq_some_true_iff, List.forall_mem_cons, ih]

/-- All arithmetic atoms occurring in an SMT formula. -/
def atoms : SMTFormula V → List (ArithAtom V)
  | .const _ => []
  | .atom a => [a]
  | .not φ => φ.atoms
  | .and φ₁ φ₂ => φ₁.atoms ++ φ₂.atoms
  | .or φ₁ φ₂ => φ₁.atoms ++ φ₂.atoms

/-- All integer variables occurring in an SMT formula. -/
def vars : SMTFormula V → List V
  | .const _ => []
  | .atom a => a.vars
  | .not φ => φ.vars
  | .and φ₁ φ₂ => φ₁.vars ++ φ₂.vars
  | .or φ₁ φ₂ => φ₁.vars ++ φ₂.vars

/-- Every variable occurring in an atom of `φ` occurs in `φ.vars`. -/
theorem mem_vars_of_mem_atoms {φ : SMTFormula V} {a : ArithAtom V} (ha : a ∈ φ.atoms)
    {v : V} (hv : v ∈ a.vars) : v ∈ φ.vars := by
  induction φ with
  | const _ => cases ha
  | atom a' =>
    simp only [atoms, List.mem_singleton] at ha
    subst ha
    exact hv
  | not φ ih => exact ih ha
  | and φ₁ φ₂ ih₁ ih₂ =>
    rcases List.mem_append.mp ha with h₁ | h₂
    · exact List.mem_append_left _ (ih₁ h₁)
    · exact List.mem_append_right _ (ih₂ h₂)
  | or φ₁ φ₂ ih₁ ih₂ =>
    rcases List.mem_append.mp ha with h₁ | h₂
    · exact List.mem_append_left _ (ih₁ h₁)
    · exact List.mem_append_right _ (ih₂ h₂)

/-- SMT formula evaluation depends only on its occurring variables. -/
theorem eval?_congr {φ : SMTFormula V} {ρ τ : V → ℤ} (h : ∀ v ∈ φ.vars, ρ v = τ v) :
    φ.eval? ρ = φ.eval? τ := by
  induction φ with
  | const _ => rfl
  | atom a => exact ArithAtom.eval?_congr h
  | not φ ih =>
    simp only [eval?]
    rw [ih h]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval?]
    rw [ih₁ fun v hv => h v (List.mem_append_left _ hv),
      ih₂ fun v hv => h v (List.mem_append_right _ hv)]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval?]
    rw [ih₁ fun v hv => h v (List.mem_append_left _ hv),
      ih₂ fun v hv => h v (List.mem_append_right _ hv)]

/-- Satisfiability of an SMT formula over a user-specified finite integer domain `dom` on
variable list `vs` (`main.tex:74`). -/
def SatisfiableIn (dom : List ℤ) (vs : List V) (φ : SMTFormula V) : Prop :=
  ∃ ρ : V → ℤ, (∀ v ∈ vs, ρ v ∈ dom) ∧ φ.eval? ρ = some true

/-- Characterization of `SMTFormula.SatisfiableIn`. -/
theorem satisfiableIn_iff (dom : List ℤ) (vs : List V) (φ : SMTFormula V) :
    φ.SatisfiableIn dom vs ↔ ∃ ρ : V → ℤ, (∀ v ∈ vs, ρ v ∈ dom) ∧ φ.eval? ρ = some true :=
  Iff.rfl

/-! ### Boolean abstraction and SAT-to-CSP reduction (`main.tex:82`) -/

/-- Abstract each arithmetic atom of an SMT formula as a propositional variable, producing a
Boolean logic tree (`main.tex:82`). -/
def toBoolExpr : SMTFormula V → BoolExpr (ArithAtom V)
  | .const b => .const b
  | .atom a => .var a
  | .not φ => .not φ.toBoolExpr
  | .and φ₁ φ₂ => .and φ₁.toBoolExpr φ₂.toBoolExpr
  | .or φ₁ φ₂ => .or φ₁.toBoolExpr φ₂.toBoolExpr

/-- The variables of the Boolean skeleton `φ.toBoolExpr` are exactly `φ.atoms`. -/
theorem vars_toBoolExpr (φ : SMTFormula V) : φ.toBoolExpr.vars = φ.atoms := by
  induction φ with
  | const _ => simp [toBoolExpr, atoms]
  | atom a => simp [toBoolExpr, atoms]
  | not φ ih => simpa [toBoolExpr, atoms] using ih
  | and φ₁ φ₂ ih₁ ih₂ => simp [toBoolExpr, atoms, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ => simp [toBoolExpr, atoms, ih₁, ih₂]

/-- Propositional CNF skeleton obtained from an SMT formula (`main.tex:82`). -/
def toSkeletonCNF (φ : SMTFormula V) : CNF (ArithAtom V) :=
  φ.toBoolExpr.toCNF

/-- Look up the value assigned to `v` in a parallel `(scope, vals)` pair. -/
def evalFromScope [DecidableEq V] : List V → List ℤ → V → ℤ
  | [], _, _ => 0
  | _, [], _ => 0
  | u :: us, z :: zs, v => if v = u then z else evalFromScope us zs v

/-- Looking up any variable `v ∈ scope` in `(scope, scope.map ρ)` recovers `ρ v`. -/
theorem evalFromScope_map [DecidableEq V] (scope : List V) (ρ : V → ℤ) {v : V} (hv : v ∈ scope) :
    evalFromScope scope (scope.map ρ) v = ρ v := by
  induction scope with
  | nil => cases hv
  | cons u us ih =>
    simp only [List.map_cons, evalFromScope]
    by_cases hvu : v = u
    · subst hvu; simp
    · simp only [hvu, ↓reduceIte]
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact absurd rfl hvu
      · exact ih hv'

/-- Canonical CSP relation semantics for EduSAT's signed arithmetic atoms `(a, target)`: checks
that `a` evaluates to `some target` on the scope assignment. -/
def smtCSPSem [DecidableEq V] : (ArithAtom V × Bool) → List ℤ → Bool
  | (a, target), vals => a.eval? (evalFromScope a.vars vals) == some target

/-- The canonical `Cslib.Logic.PL.CSP` instance induced by substituting a Boolean realization
`σ : ArithAtom V → Bool` into the arithmetic atoms of `φ` (`main.tex:82`). -/
def inducedCSP (φ : SMTFormula V) (σ : ArithAtom V → Bool) :
    CSP (ArithAtom V × Bool) V :=
  φ.atoms.map fun a => ⟨(a, σ a), a.vars⟩

/-- Every variable occurring in `φ.inducedCSP σ` occurs in `φ.vars`. -/
theorem mem_vars_of_mem_inducedCSP_vars {φ : SMTFormula V} {σ : ArithAtom V → Bool} {v : V}
    (hv : v ∈ (φ.inducedCSP σ).vars) : v ∈ φ.vars := by
  simp only [CSP.vars, inducedCSP, List.mem_flatMap, List.mem_map] at hv
  obtain ⟨c, ⟨a, ha, rfl⟩, hvc⟩ := hv
  exact mem_vars_of_mem_atoms ha hvc

/-- Evaluating `φ.inducedCSP σ` checks that every atom `a ∈ φ.atoms` evaluates to `some (σ a)`. -/
theorem eval_inducedCSP_eq_true_iff [DecidableEq V] (φ : SMTFormula V)
    (σ : ArithAtom V → Bool) (ρ : V → ℤ) :
    (φ.inducedCSP σ).eval smtCSPSem ρ = true ↔ ∀ a ∈ φ.atoms, a.eval? ρ = some (σ a) := by
  simp only [CSP.eval, inducedCSP, List.all_map, List.all_eq_true, Function.comp_apply,
    Constraint.eval, smtCSPSem, beq_iff_eq]
  constructor
  · intro h a ha
    have hcongr : a.eval? (evalFromScope a.vars (a.vars.map ρ)) = a.eval? ρ :=
      ArithAtom.eval?_congr fun v hv => evalFromScope_map a.vars ρ hv
    rw [← hcongr]
    exact h a ha
  · intro h a ha
    have hcongr : a.eval? (evalFromScope a.vars (a.vars.map ρ)) = a.eval? ρ :=
      ArithAtom.eval?_congr fun v hv => evalFromScope_map a.vars ρ hv
    rw [hcongr]
    exact h a ha

private theorem eval?_eq_some_toBoolExpr_of_atoms {φ : SMTFormula V} {ρ : V → ℤ}
    {σ : ArithAtom V → Bool} (h : ∀ a ∈ φ.atoms, a.eval? ρ = some (σ a)) :
    φ.eval? ρ = some (φ.toBoolExpr.eval σ) := by
  induction φ with
  | const b => simp [eval?, toBoolExpr]
  | atom a =>
    simpa [eval?, toBoolExpr] using h a (by simp [atoms])
  | not φ ih =>
    simp only [eval?, toBoolExpr, BoolExpr.eval_not]
    rw [ih h]
    rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval?, toBoolExpr, BoolExpr.eval_and]
    rw [ih₁ fun a ha => h a (List.mem_append_left _ ha),
      ih₂ fun a ha => h a (List.mem_append_right _ ha)]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval?, toBoolExpr, BoolExpr.eval_or]
    rw [ih₁ fun a ha => h a (List.mem_append_left _ ha),
      ih₂ fun a ha => h a (List.mem_append_right _ ha)]

private theorem isSome_atom_of_eval?_eq_some {φ : SMTFormula V} {ρ : V → ℤ} {b : Bool}
    (h : φ.eval? ρ = some b) : ∀ a ∈ φ.atoms, ∃ c : Bool, a.eval? ρ = some c := by
  induction φ generalizing b with
  | const _ => intro _ ha; cases ha
  | atom a' =>
    intro a ha
    simp only [atoms, List.mem_singleton] at ha
    subst ha
    exact ⟨b, h⟩
  | not φ ih =>
    simp only [eval?] at h
    cases hφ : φ.eval? ρ with
    | none => simp [hφ] at h
    | some c => exact ih hφ
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval?] at h
    cases h₁ : φ₁.eval? ρ <;> cases h₂ : φ₂.eval? ρ <;> simp [h₁, h₂] at h
    intro a ha
    rcases List.mem_append.mp ha with ha₁ | ha₂
    · exact ih₁ h₁ a ha₁
    · exact ih₂ h₂ a ha₂
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval?] at h
    cases h₁ : φ₁.eval? ρ <;> cases h₂ : φ₂.eval? ρ <;> simp [h₁, h₂] at h
    intro a ha
    rcases List.mem_append.mp ha with ha₁ | ha₂
    · exact ih₁ h₁ a ha₁
    · exact ih₂ h₂ a ha₂

/-- **EduSAT SAT-to-CSP SMT Reduction Equivalence** (`main.tex:82`): an integer valuation `ρ`
satisfies `φ` iff there exists a Boolean model `σ` of the propositional CNF skeleton
`φ.toSkeletonCNF` such that `ρ` satisfies the induced `Cslib.Logic.PL.CSP` instance
`φ.inducedCSP σ`. -/
theorem eval?_eq_some_true_iff_exists_boolModel_csp [DecidableEq V] (φ : SMTFormula V)
    (ρ : V → ℤ) :
    φ.eval? ρ = some true ↔
      ∃ σ : ArithAtom V → Bool,
        φ.toSkeletonCNF.eval σ = true ∧ (φ.inducedCSP σ).eval smtCSPSem ρ = true := by
  constructor
  · intro hφ
    let σ : ArithAtom V → Bool := fun a => (a.eval? ρ).getD false
    have hatoms : ∀ a ∈ φ.atoms, a.eval? ρ = some (σ a) := by
      intro a ha
      obtain ⟨c, hc⟩ := isSome_atom_of_eval?_eq_some hφ a ha
      simp [σ, hc]
    have heval := eval?_eq_some_toBoolExpr_of_atoms hatoms
    rw [hφ, Option.some.injEq] at heval
    refine ⟨σ, ?_, (eval_inducedCSP_eq_true_iff φ σ ρ).mpr hatoms⟩
    rw [toSkeletonCNF, BoolExpr.eval_toCNF, ← heval]
  · rintro ⟨σ, hsat, hcsp⟩
    have hatoms := (eval_inducedCSP_eq_true_iff φ σ ρ).mp hcsp
    rw [eval?_eq_some_toBoolExpr_of_atoms hatoms]
    rw [toSkeletonCNF, BoolExpr.eval_toCNF] at hsat
    rw [hsat]

/-- Finite-domain version of the SAT-to-CSP SMT reduction equivalence (`main.tex:74, 82`). -/
theorem satisfiableIn_iff_exists_boolModel_csp [DecidableEq V] (dom : List ℤ) (vs : List V)
    (φ : SMTFormula V) :
    φ.SatisfiableIn dom vs ↔
      ∃ σ : ArithAtom V → Bool, φ.toSkeletonCNF.eval σ = true ∧
        ∃ ρ : V → ℤ, (∀ v ∈ vs, ρ v ∈ dom) ∧ (φ.inducedCSP σ).eval smtCSPSem ρ = true := by
  constructor
  · rintro ⟨ρ, hdom, hφ⟩
    obtain ⟨σ, hsat, hcsp⟩ := (eval?_eq_some_true_iff_exists_boolModel_csp φ ρ).mp hφ
    exact ⟨σ, hsat, ρ, hdom, hcsp⟩
  · rintro ⟨σ, hsat, ρ, hdom, hcsp⟩
    exact ⟨ρ, hdom, (eval?_eq_some_true_iff_exists_boolModel_csp φ ρ).mpr ⟨σ, hsat, hcsp⟩⟩

end SMTFormula

/-! ### Finite-domain recursive backtracking CSP & SMT solvers (`main.tex:74, 82`) -/

section CSPBacktracking

variable {Rel V D : Type*} [DecidableEq V]

/-- Exhaustive recursive backtracking CSP solver over a user-specified finite domain `dom`
(`main.tex:74, 82`). -/
def cspBacktrack (sem : Rel → List D → Bool) (F : CSP Rel V) (dom : List D) :
    List V → (V → D) → Option (V → D)
  | [], ρ => if F.eval sem ρ then some ρ else none
  | v :: vs, ρ => dom.findSome? fun d => cspBacktrack sem F dom vs (Function.update ρ v d)

/-- Soundness of `cspBacktrack`: any returned assignment lies in `dom` on `vs`, agrees with `ρ₀`
outside `vs`, and satisfies all constraints of `F`. -/
theorem cspBacktrack_sound {sem : Rel → List D → Bool} {F : CSP Rel V} {dom : List D} :
    ∀ (vs : List V) (ρ₀ ρ : V → D),
      cspBacktrack sem F dom vs ρ₀ = some ρ →
        F.eval sem ρ = true ∧ (∀ v ∈ vs, ρ v ∈ dom) ∧ (∀ v ∉ vs, ρ v = ρ₀ v)
  | [], ρ₀, ρ, h => by
    simp only [cspBacktrack] at h
    by_cases hev : F.eval sem ρ₀ = true
    · simp only [hev, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨hev, (fun _ hv => by cases hv), fun _ _ => rfl⟩
    · simp only [hev, ↓reduceIte, reduceCtorEq] at h
  | v :: vs, ρ₀, ρ, h => by
    simp only [cspBacktrack] at h
    obtain ⟨d, hd, hrec⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨hsat, hdom, hout⟩ := cspBacktrack_sound vs (Function.update ρ₀ v d) ρ hrec
    refine ⟨hsat, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · by_cases hv_vs : u ∈ vs
        · exact hdom u hv_vs
        · rw [hout u hv_vs, Function.update_self]
          exact hd
      · exact hdom u hu'
    · intro u hu
      have huv : u ≠ v := fun heq => hu (heq ▸ List.mem_cons_self)
      have huvs : u ∉ vs := fun hmem => hu (List.mem_cons_of_mem v hmem)
      rw [hout u huvs, Function.update_of_ne huv]

private theorem cspBacktrack_complete {sem : Rel → List D → Bool} {F : CSP Rel V} {dom : List D} :
    ∀ (vs : List V) (ρ₀ τ : V → D),
      vs.Nodup → (∀ v ∈ vs, τ v ∈ dom) → (∀ v ∈ F.vars, v ∉ vs → ρ₀ v = τ v) →
      F.eval sem τ = true → (cspBacktrack sem F dom vs ρ₀).isSome
  | [], ρ₀, τ, _, _, hag, hsat => by
    have hev : F.eval sem ρ₀ = true := by
      rw [CSP.eval_congr fun v hv => hag v hv List.not_mem_nil, hsat]
    simp [cspBacktrack, hev]
  | v :: vs, ρ₀, τ, hnd, hdom, hag, hsat => by
    obtain ⟨hv_not_vs, hnd_vs⟩ := List.nodup_cons.mp hnd
    have htv : τ v ∈ dom := hdom v List.mem_cons_self
    have ih := cspBacktrack_complete vs (Function.update ρ₀ v (τ v)) τ hnd_vs
      (fun u hu => hdom u (List.mem_cons_of_mem v hu))
      (fun u hu huvs => by
        by_cases huv : u = v
        · subst huv; simp
        · rw [Function.update_of_ne huv]
          exact hag u hu (by simp [huv, huvs]))
      hsat
    obtain ⟨ρ, hρ⟩ := Option.isSome_iff_exists.mp ih
    rw [Option.isSome_iff_exists]
    cases hfind : cspBacktrack sem F dom (v :: vs) ρ₀ with
    | some sol => exact ⟨sol, rfl⟩
    | none =>
      exfalso
      simp only [cspBacktrack] at hfind
      have hnone := List.findSome?_eq_none_iff.mp hfind (τ v) htv
      rw [hρ] at hnone
      cases hnone

/-- **Soundness and completeness of recursive backtracking CSP solving** (`main.tex:74, 82`):
over any duplicate-free variable list `vs` covering `F.vars` and finite domain `dom`,
`cspBacktrack` succeeds iff `F` has a solution in `dom`. -/
theorem cspBacktrack_isSome_iff {sem : Rel → List D → Bool} {F : CSP Rel V} {dom : List D}
    {vs : List V} (hnd : vs.Nodup) (hvars : ∀ v ∈ F.vars, v ∈ vs) (ρ₀ : V → D) :
    (cspBacktrack sem F dom vs ρ₀).isSome ↔
      ∃ ρ : V → D, (∀ v ∈ vs, ρ v ∈ dom) ∧ F.eval sem ρ = true := by
  constructor
  · intro h
    obtain ⟨ρ, hρ⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hsat, hdom, _⟩ := cspBacktrack_sound vs ρ₀ ρ hρ
    exact ⟨ρ, hdom, hsat⟩
  · rintro ⟨τ, hdom, hsat⟩
    exact cspBacktrack_complete vs ρ₀ τ hnd hdom (fun v hv hnot => absurd (hvars v hv) hnot) hsat

/-- End-to-end EduSAT finite-domain SMT solver: enumerates Boolean skeleton models via
`dpllAllModels` and solves each induced `Cslib.Logic.PL.CSP` via `cspBacktrack`
(`main.tex:74, 82`). -/
def smtSolveBacktrack (dom : List ℤ) (vs : List V) (φ : SMTFormula V) : Option (V → ℤ) :=
  let atomList := φ.atoms.eraseDups
  (dpllAllModels atomList φ.toSkeletonCNF).findSome? fun σ =>
    cspBacktrack SMTFormula.smtCSPSem (φ.inducedCSP σ) dom vs (fun _ => 0)

/-- Soundness of `smtSolveBacktrack` (`main.tex:74, 82`): any assignment returned lies in the
user-specified finite domain `dom` and satisfies `φ`. -/
theorem smtSolveBacktrack_sound {dom : List ℤ} {vs : List V} {φ : SMTFormula V} {ρ : V → ℤ}
    (h : smtSolveBacktrack dom vs φ = some ρ) :
    (∀ v ∈ vs, ρ v ∈ dom) ∧ φ.eval? ρ = some true := by
  simp only [smtSolveBacktrack] at h
  obtain ⟨σ, hσ, hcsp⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hsat_csp, hdom, _⟩ := cspBacktrack_sound vs (fun _ => 0) ρ hcsp
  have hsat_bool := dpllAllModels_sound hσ
  exact ⟨hdom, (SMTFormula.eval?_eq_some_true_iff_exists_boolModel_csp φ ρ).mpr
    ⟨σ, hsat_bool, hsat_csp⟩⟩

/-- **Soundness and completeness of EduSAT's finite-domain SMT backtracking solver**
(`main.tex:74, 82`): succeeds iff `φ` is satisfiable inside the finite domain `dom`. -/
theorem smtSolveBacktrack_isSome_iff {dom : List ℤ} {vs : List V} {φ : SMTFormula V}
    (hnd : vs.Nodup) (hvars : ∀ v ∈ φ.vars, v ∈ vs) :
    (smtSolveBacktrack dom vs φ).isSome ↔ φ.SatisfiableIn dom vs := by
  constructor
  · intro h
    obtain ⟨ρ, hρ⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hdom, hsat⟩ := smtSolveBacktrack_sound hρ
    exact ⟨ρ, hdom, hsat⟩
  · intro hsat
    obtain ⟨σ, hbool, ρ, hdom, hcsp⟩ :=
      (SMTFormula.satisfiableIn_iff_exists_boolModel_csp dom vs φ).mp hsat
    have hnd_atoms : φ.atoms.eraseDups.Nodup := List.nodup_eraseDups _
    have hcov_atoms : ∀ a ∈ φ.toSkeletonCNF.vars, a ∈ φ.atoms.eraseDups := by
      intro a ha
      rw [List.mem_eraseDups, ← SMTFormula.vars_toBoolExpr]
      exact BoolExpr.mem_vars_of_mem_toCNF_vars ha
    obtain ⟨τ, hτ, hag⟩ := (dpllAllModels_complete hnd_atoms hcov_atoms σ).mpr hbool
    have hcsp_τ : (φ.inducedCSP τ).eval SMTFormula.smtCSPSem ρ = true := by
      rw [SMTFormula.eval_inducedCSP_eq_true_iff] at hcsp ⊢
      intro a ha
      have ha_eq : τ a = σ a := hag.apply (List.mem_eraseDups.mpr ha)
      rw [ha_eq]
      exact hcsp a ha
    have hvars_csp : ∀ v ∈ (φ.inducedCSP τ).vars, v ∈ vs := fun v hv =>
      hvars v (SMTFormula.mem_vars_of_mem_inducedCSP_vars hv)
    have hbt_some :=
      (cspBacktrack_isSome_iff hnd hvars_csp (fun _ => 0)).mpr ⟨ρ, hdom, hcsp_τ⟩
    obtain ⟨sol, hsol⟩ := Option.isSome_iff_exists.mp hbt_some
    cases hres : smtSolveBacktrack dom vs φ with
    | some _ => rfl
    | none =>
      exfalso
      simp only [smtSolveBacktrack] at hres
      have hnone := List.findSome?_eq_none_iff.mp hres τ hτ
      rw [hsol] at hnone
      cases hnone

end CSPBacktracking

/-! ### Min-conflicts local search: soundness, monotonicity, and incompleteness (`main.tex:82`) -/

section MinConflicts

variable {Rel V D : Type*}

/-- Total number of constraints in `F` violated by assignment `ρ`. -/
def conflictCount (sem : Rel → List D → Bool) (F : CSP Rel V) (ρ : V → D) : ℕ :=
  F.countP fun c => !c.eval sem ρ

/-- A CSP assignment has zero conflicts iff it satisfies every constraint. -/
theorem conflictCount_eq_zero_iff (sem : Rel → List D → Bool) (F : CSP Rel V) (ρ : V → D) :
    conflictCount sem F ρ = 0 ↔ F.eval sem ρ = true := by
  simp [conflictCount, CSP.eval, List.countP_eq_zero]

section WithDecidableEq

variable [DecidableEq V]

/-- Number of constraints mentioning variable `v` that are violated by `ρ`. -/
def varConflictCount (sem : Rel → List D → Bool) (F : CSP Rel V) (ρ : V → D) (v : V) : ℕ :=
  F.countP fun c => decide (v ∈ c.scope) && !c.eval sem ρ

/-- Decomposition of total conflict count into conflicts involving `v` and conflicts not
involving `v`. -/
theorem conflictCount_eq_varConflictCount_add (sem : Rel → List D → Bool) (F : CSP Rel V)
    (ρ : V → D) (v : V) :
    conflictCount sem F ρ =
      varConflictCount sem F ρ v +
        F.countP (fun c => !decide (v ∈ c.scope) && !c.eval sem ρ) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [conflictCount, varConflictCount, List.countP_cons] at ih ⊢
    by_cases hv : v ∈ c.scope <;> cases hc : c.eval sem ρ <;> simp [hv] <;> omega

/-- Minimizing conflicts associated with `v` is equivalent to minimizing total conflicts when
updating only variable `v` (`main.tex:82`). -/
theorem conflictCount_update_le_iff_varConflictCount (sem : Rel → List D → Bool) (F : CSP Rel V)
    (ρ : V → D) (v : V) (d₁ d₂ : D) :
    conflictCount sem F (Function.update ρ v d₁) ≤
        conflictCount sem F (Function.update ρ v d₂) ↔
      varConflictCount sem F (Function.update ρ v d₁) v ≤
        varConflictCount sem F (Function.update ρ v d₂) v := by
  have hindep :
      F.countP (fun c => !decide (v ∈ c.scope) && !c.eval sem (Function.update ρ v d₁)) =
      F.countP (fun c => !decide (v ∈ c.scope) && !c.eval sem (Function.update ρ v d₂)) := by
    induction F with
    | nil => rfl
    | cons c F ih =>
      simp only [List.countP_cons]
      rw [ih]
      by_cases hv : v ∈ c.scope
      · simp [hv]
      · have heq : c.eval sem (Function.update ρ v d₁) =
            c.eval sem (Function.update ρ v d₂) :=
          Constraint.eval_congr fun u hu => by
            have huv : u ≠ v := fun h => hv (h ▸ hu)
            simp [Function.update_of_ne huv]
        simp [hv, heq]
  rw [conflictCount_eq_varConflictCount_add sem F (Function.update ρ v d₁) v,
    conflictCount_eq_varConflictCount_add sem F (Function.update ρ v d₂) v, hindep]
  omega

/-- Conflicting variables from `vs` under assignment `ρ`. -/
def conflictingVars (sem : Rel → List D → Bool) (F : CSP Rel V) (vs : List V) (ρ : V → D) :
    List V :=
  vs.filter fun v => decide (0 < varConflictCount sem F ρ v)

/-- Deterministic minimizer over a list starting from `best`. -/
def argminBy (f : D → ℕ) (best : D) : List D → D
  | [] => best
  | d :: ds => if f d < f best then argminBy f d ds else argminBy f best ds

/-- `argminBy` never exceeds the score of its initial candidate `best`. -/
theorem argminBy_le_init (f : D → ℕ) : ∀ (best : D) (ds : List D), f (argminBy f best ds) ≤ f best
  | _, [] => le_rfl
  | best, d :: ds => by
    simp only [argminBy]
    split_ifs with hlt
    · exact (argminBy_le_init f d ds).trans (le_of_lt hlt)
    · exact argminBy_le_init f best ds

/-- `argminBy` achieves a score at most `f d` for every `d ∈ ds`. -/
theorem argminBy_le_mem (f : D → ℕ) :
    ∀ (best : D) (ds : List D) {d : D}, d ∈ ds → f (argminBy f best ds) ≤ f d
  | best, [], d, hd => by cases hd
  | best, d₀ :: ds, d, hd => by
    simp only [argminBy]
    rcases List.mem_cons.mp hd with rfl | hd'
    · split_ifs with hlt
      · exact argminBy_le_init f d ds
      · exact (argminBy_le_init f best ds).trans (Nat.le_of_not_lt hlt)
    · split_ifs with hlt
      · exact argminBy_le_mem f d₀ ds hd'
      · exact argminBy_le_mem f best ds hd'

/-- `argminBy` stays inside any predicate `P` satisfied by `best` and all elements of `ds`. -/
theorem argminBy_mem {f : D → ℕ} {P : D → Prop} :
    ∀ (best : D) (ds : List D), P best → (∀ d ∈ ds, P d) → P (argminBy f best ds)
  | best, [], hb, _ => hb
  | best, d :: ds, hb, hds => by
    simp only [argminBy]
    split_ifs
    · exact argminBy_mem d ds (hds d List.mem_cons_self)
        fun u hu => hds u (List.mem_cons_of_mem d hu)
    · exact argminBy_mem best ds hb fun u hu => hds u (List.mem_cons_of_mem d hu)

/-- Best value in `dom` for variable `v` minimizing conflict count (`main.tex:82`). -/
def bestDomValue (sem : Rel → List D → Bool) (F : CSP Rel V) (dom : List D) (v : V) (ρ : V → D) :
    D :=
  match dom with
  | [] => ρ v
  | d₀ :: ds => argminBy (fun d => conflictCount sem F (Function.update ρ v d)) d₀ ds

/-- Single min-conflicts repair step on variable `v`. -/
def minConflictsStep (sem : Rel → List D → Bool) (F : CSP Rel V) (dom : List D) (v : V)
    (ρ : V → D) : V → D :=
  Function.update ρ v (bestDomValue sem F dom v ρ)

/-- Single min-conflicts step preserves membership in `dom` whenever `dom` is nonempty. -/
theorem bestDomValue_mem {sem : Rel → List D → Bool} {F : CSP Rel V} {dom : List D}
    (hdom : dom ≠ []) (v : V) (ρ : V → D) :
    bestDomValue sem F dom v ρ ∈ dom := by
  cases dom with
  | nil => exact absurd rfl hdom
  | cons d₀ ds =>
    exact argminBy_mem d₀ ds List.mem_cons_self fun u hu => List.mem_cons_of_mem d₀ hu

/-- **Monotone conflict non-increase** (`main.tex:82`): whenever `ρ v ∈ dom`, updating `v` via
`minConflictsStep` never increases the total number of violated constraints. -/
theorem minConflictsStep_conflictCount_le (sem : Rel → List D → Bool) (F : CSP Rel V)
    (dom : List D) (v : V) (ρ : V → D) (hv : ρ v ∈ dom) :
    conflictCount sem F (minConflictsStep sem F dom v ρ) ≤ conflictCount sem F ρ := by
  cases dom with
  | nil => cases hv
  | cons d₀ ds =>
    simp only [minConflictsStep, bestDomValue]
    rcases List.mem_cons.mp hv with heq | hmem
    · have hle := argminBy_le_init (fun d => conflictCount sem F (Function.update ρ v d)) d₀ ds
      simpa [← heq] using hle
    · have hle :=
        argminBy_le_mem (fun d => conflictCount sem F (Function.update ρ v d)) d₀ ds hmem
      simpa using hle

/-- **Min-conflicts local search** (`main.tex:82`), parameterized by a variable-selection
schedule `pick : ℕ → List V → Option V` choosing a conflicting variable at each step and a
maximum iteration budget `maxIter : ℕ`. -/
def minConflicts (sem : Rel → List D → Bool) (F : CSP Rel V) (vs : List V) (dom : List D)
    (pick : ℕ → List V → Option V) : ℕ → (V → D) → Option (V → D)
  | 0, ρ => if F.eval sem ρ then some ρ else none
  | iter + 1, ρ =>
    if F.eval sem ρ then some ρ
    else match pick iter (conflictingVars sem F vs ρ) with
      | none => none
      | some v => minConflicts sem F vs dom pick iter (minConflictsStep sem F dom v ρ)

/-- **Soundness of min-conflicts** (`main.tex:82`): whenever `minConflicts` returns `some ρ`,
`ρ` satisfies all constraints of `F` (zero conflicts) and remains within `dom` on `vs`. -/
theorem minConflicts_sound {sem : Rel → List D → Bool} {F : CSP Rel V} {vs : List V}
    {dom : List D} {pick : ℕ → List V → Option V} :
    ∀ (maxIter : ℕ) (ρ₀ ρ : V → D),
      (∀ v ∈ vs, ρ₀ v ∈ dom) →
      minConflicts sem F vs dom pick maxIter ρ₀ = some ρ →
        F.eval sem ρ = true ∧ ∀ v ∈ vs, ρ v ∈ dom
  | 0, ρ₀, ρ, hdom, h => by
    simp only [minConflicts] at h
    by_cases hev : F.eval sem ρ₀ = true
    · simp only [hev, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨hev, hdom⟩
    · simp only [hev, ↓reduceIte, reduceCtorEq] at h
  | iter + 1, ρ₀, ρ, hdom, h => by
    simp only [minConflicts] at h
    by_cases hev : F.eval sem ρ₀ = true
    · simp only [hev, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨hev, hdom⟩
    · simp only [hev] at h
      cases hpick : pick iter (conflictingVars sem F vs ρ₀) with
      | none => simp [hpick] at h
      | some v =>
        simp only [hpick] at h
        have hdom' : ∀ u ∈ vs, minConflictsStep sem F dom v ρ₀ u ∈ dom := by
          intro u hu
          by_cases huv : u = v
          · subst huv
            simp only [minConflictsStep, Function.update_self]
            cases dom with
            | nil => exact absurd (hdom u hu) List.not_mem_nil
            | cons d₀ ds => exact bestDomValue_mem (List.cons_ne_nil d₀ ds) u ρ₀
          · simp only [minConflictsStep, Function.update_of_ne huv]
            exact hdom u hu
        exact minConflicts_sound iter (minConflictsStep sem F dom v ρ₀) ρ hdom' h

/-- Hamming distance between two assignments on a variable list `vs`. -/
def hammingOn [DecidableEq D] (vs : List V) (ρ τ : V → D) : ℕ :=
  vs.countP fun v => decide (ρ v ≠ τ v)

private theorem hammingOn_update_ge [DecidableEq D] (vs : List V) (hnd : vs.Nodup)
    (ρ τ : V → D) (v : V) (d : D) :
    hammingOn vs ρ τ ≤ hammingOn vs (Function.update ρ v d) τ + 1 := by
  induction vs with
  | nil => simp [hammingOn]
  | cons u us ih =>
    obtain ⟨hu_not_us, hnd_us⟩ := List.nodup_cons.mp hnd
    simp only [hammingOn, List.countP_cons]
    by_cases huv : u = v
    · subst huv
      have hrest :
          us.countP (fun w => decide (Function.update ρ u d w ≠ τ w)) =
          us.countP (fun w => decide (ρ w ≠ τ w)) := by
        apply List.countP_congr
        intro w hw
        have hwu : w ≠ u := fun h => hu_not_us (h ▸ hw)
        simp [Function.update_of_ne hwu]
      rw [hrest]
      by_cases h1 : ρ u ≠ τ u <;> by_cases h2 : d ≠ τ u <;> simp [h1, h2]; omega
    · have hih := ih hnd_us
      simp only [hammingOn] at hih
      rw [Function.update_of_ne huv]
      by_cases h1 : ρ u ≠ τ u <;> simp [h1] <;> omega

/-- Each min-conflicts iteration moves Hamming distance by at most `1`, so any solution returned
within `maxIter` iterations lies within Hamming distance `maxIter` of `ρ₀`. -/
theorem hammingOn_le_of_minConflicts_eq_some [DecidableEq D] {sem : Rel → List D → Bool}
    {F : CSP Rel V} {vs : List V} {dom : List D} {pick : ℕ → List V → Option V} (hnd : vs.Nodup) :
    ∀ (maxIter : ℕ) (ρ₀ ρ : V → D),
      minConflicts sem F vs dom pick maxIter ρ₀ = some ρ → hammingOn vs ρ₀ ρ ≤ maxIter
  | 0, ρ₀, ρ, h => by
    simp only [minConflicts] at h
    by_cases hev : F.eval sem ρ₀ = true
    · simp only [hev, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [hammingOn]
    · simp only [hev, ↓reduceIte, reduceCtorEq] at h
  | iter + 1, ρ₀, ρ, h => by
    simp only [minConflicts] at h
    by_cases hev : F.eval sem ρ₀ = true
    · simp only [hev, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [hammingOn]
    · simp only [hev] at h
      cases hpick : pick iter (conflictingVars sem F vs ρ₀) with
      | none => simp [hpick] at h
      | some v =>
        simp only [hpick] at h
        have hih :=
          hammingOn_le_of_minConflicts_eq_some hnd iter (minConflictsStep sem F dom v ρ₀) ρ h
        have hstep :=
          hammingOn_update_ge vs hnd ρ₀ ρ v (bestDomValue sem F dom v ρ₀)
        exact hstep.trans (Nat.add_le_add_right hih 1)

/-- **Bounded-iteration incompleteness of min-conflicts** (`main.tex:82`): if every satisfying
assignment lies at Hamming distance strictly greater than `maxIter` from `ρ₀`, then
`minConflicts` returns `none` for every variable-selection schedule `pick`. -/
theorem minConflicts_none_of_lt_hamming [DecidableEq D] {sem : Rel → List D → Bool}
    {F : CSP Rel V} {vs : List V} {dom : List D} (pick : ℕ → List V → Option V)
    (hnd : vs.Nodup) (maxIter : ℕ) (ρ₀ : V → D)
    (hdom : ∀ v ∈ vs, ρ₀ v ∈ dom)
    (hfar : ∀ τ : V → D, F.eval sem τ = true → maxIter < hammingOn vs ρ₀ τ) :
    minConflicts sem F vs dom pick maxIter ρ₀ = none := by
  cases h : minConflicts sem F vs dom pick maxIter ρ₀ with
  | none => rfl
  | some ρ =>
    exfalso
    have hsat := (minConflicts_sound maxIter ρ₀ ρ hdom h).1
    have hle := hammingOn_le_of_minConflicts_eq_some hnd maxIter ρ₀ ρ h
    exact absurd hle (Nat.not_le_of_gt (hfar ρ hsat))

/-- **Strict local-minimum trapping witness** (`main.tex:82`): a concrete satisfiable 3-variable
binary CSP (`x₀ = x₁`, `x₁ = x₂`, `x₂ = x₀`, `x₀ ∨ x₁ ∨ x₂`) where `(0, 0, 0)` has `1` conflict
and flipping any single variable raises conflicts to `2`; hence `minConflicts` returns `none` for
**every** iteration bound `maxIter` and **every** choice schedule `pick`. -/
theorem minConflicts_trapped_in_strict_local_minimum :
    let sem : Bool → List Bool → Bool := fun isOr vals =>
      if isOr then vals.any id else match vals with | [a, b] => a == b | _ => true
    let F : CSP Bool (Fin 3) :=
      [⟨false, [0, 1]⟩, ⟨false, [1, 2]⟩, ⟨false, [2, 0]⟩, ⟨true, [0, 1, 2]⟩]
    let dom : List Bool := [false, true]
    let vs : List (Fin 3) := [0, 1, 2]
    let ρ₀ : Fin 3 → Bool := fun _ => false
    F.Satisfiable sem ∧
      ∀ (pick : ℕ → List (Fin 3) → Option (Fin 3)) (maxIter : ℕ),
        minConflicts sem F vs dom pick maxIter ρ₀ = none := by
  intro sem F dom vs ρ₀
  refine ⟨⟨fun _ => true, by decide⟩, ?_⟩
  have hstep : ∀ v : Fin 3, minConflictsStep sem F dom v ρ₀ = ρ₀ := by
    intro v
    fin_cases v <;> funext i <;> fin_cases i <;> decide
  intro pick maxIter
  induction maxIter with
  | zero =>
    have hfalse : F.eval sem ρ₀ = false := by decide
    simp [minConflicts, hfalse]
  | succ iter ih =>
    have hfalse : F.eval sem ρ₀ = false := by decide
    simp only [minConflicts, hfalse, Bool.false_eq_true, ↓reduceIte]
    cases pick iter (conflictingVars sem F vs ρ₀) with
    | none => rfl
    | some v =>
      dsimp only
      rw [hstep v]
      exact ih

end WithDecidableEq

end MinConflicts

end Papers.arxiv_2308_07890
