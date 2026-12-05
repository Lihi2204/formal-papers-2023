module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Li, Shaowei Cai, "Local Search For
   SMT On Linear and Multilinear Real Arithmetic", arXiv:2303.06676,
   https://arxiv.org/abs/2303.06676. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basic Definitions for SMT(RA) Local Search (`arXiv:2303.06676`, Section 2)

Formalizes the syntax, semantics, local-search operations, cost/make/score functions, and
symbolic infinitesimal endpoint order from Section 2 of Bohan Li and Shaowei Cai,
*Local Search For SMT On Linear and Multilinear Real Arithmetic* (`arXiv:2303.06676`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2303_06676.IsLinearPoly`, `IsMultilinearPoly`: linear and multilinear
  rational polynomials over `MvPolynomial X ℚ` (`main.tex:124-130`).
* `Papers.arxiv_2303_06676.Atom`, `Literal`, `Clause`, `Formula`, `Assignment`: SMT(RA)
  atomic constraints, literals, clauses, CNF formulas, and complete assignments
  (`main.tex:132-158`).
* `Papers.arxiv_2303_06676.unweightedCost`, `weightedCost`, `make`, `weightedMake`,
  `score`, `literalScore`, `IsDecreasing`: local-search cost, make value, and scoring functions
  (`main.tex:165-187`).
* `Papers.arxiv_2303_06676.InfSign`, `InfBound`, `lowerRay`, `upperRay`: lexicographically
  ordered symbolic endpoints `r - δ < r < r + δ` encoding open and closed real rays without
  nonstandard infinitesimals (`main.tex:150, 222-223`).

## Main results

* `Papers.arxiv_2303_06676.isLinearPoly_imp_isMultilinearPoly`: every linear polynomial is
  multilinear.
* `Papers.arxiv_2303_06676.weightedCost_eq_zero_iff`: under positive clause weights, weighted
  cost vanishes if and only if the assignment satisfies the formula.
* `Papers.arxiv_2303_06676.score_eq_weightedMake_sub_weightedBreak`: repaired local-search
  score decomposes as `weightedMake - weightedBreak` and is positive iff cost strictly decreases.
* `Papers.arxiv_2303_06676.score_literal_discrepancy`: counterexample showing that the literal
  expression `cost(α') - cost(α)` at `main.tex:180` assigns negative score `-1` to a cost-reducing
  solution move and positive score `+1` to a cost-increasing move.
-/

public section

namespace Papers.arxiv_2303_06676

/-! ### Polynomials and SMT(RA) Syntax & Semantics (`main.tex:123-159`) -/

/-- Real evaluation of a rational multivariate polynomial under a real variable assignment
`α : X → ℝ` (`main.tex:128, 154`). -/
noncomputable def evalReal {X : Type*} (α : X → ℝ) (p : MvPolynomial X ℚ) : ℝ :=
  MvPolynomial.eval₂ (Rat.castHom ℝ) α p

/-- A polynomial has no constant term when its `0`-monomial coefficient vanishes, matching
monomials `x₁^{e₁}⋯x_m^{e_m}` with `m > 0` (`main.tex:124, 128`). -/
def HasNoConstTerm {X : Type*} (p : MvPolynomial X ℚ) : Prop :=
  p.coeff 0 = 0

/-- A polynomial is linear if its total degree is at most `1` (`main.tex:126, 129`). -/
def IsLinearPoly {X : Type*} (p : MvPolynomial X ℚ) : Prop :=
  p.totalDegree ≤ 1

/-- Characterization of `IsLinearPoly`. -/
theorem isLinearPoly_iff {X : Type*} {p : MvPolynomial X ℚ} :
    IsLinearPoly p ↔ p.totalDegree ≤ 1 := by
  unfold IsLinearPoly
  rfl

/-- A polynomial is multilinear if every variable has degree at most `1` (`main.tex:130`). -/
def IsMultilinearPoly {X : Type*} (p : MvPolynomial X ℚ) : Prop :=
  ∀ x : X, p.degreeOf x ≤ 1

/-- Characterization of `IsMultilinearPoly`. -/
theorem isMultilinearPoly_iff {X : Type*} {p : MvPolynomial X ℚ} :
    IsMultilinearPoly p ↔ ∀ x : X, p.degreeOf x ≤ 1 := by
  unfold IsMultilinearPoly
  rfl

/-- Degree bound for a single variable in a multilinear polynomial. -/
theorem IsMultilinearPoly.degreeOf_le_one {X : Type*} {p : MvPolynomial X ℚ}
    (hp : IsMultilinearPoly p) (x : X) : p.degreeOf x ≤ 1 :=
  hp x

/-- Every linear polynomial is multilinear (`main.tex:129-130`). -/
theorem isLinearPoly_imp_isMultilinearPoly {X : Type*} {p : MvPolynomial X ℚ}
    (hp : IsLinearPoly p) : IsMultilinearPoly p :=
  fun x ↦ le_trans (MvPolynomial.degreeOf_le_totalDegree p x) hp

/-- Real evaluation maps zero to zero. -/
@[simp]
theorem evalReal_zero {X : Type*} (α : X → ℝ) :
    evalReal α (0 : MvPolynomial X ℚ) = 0 := by
  simp [evalReal]

/-- Real evaluation maps constants to their real casts. -/
@[simp]
theorem evalReal_C {X : Type*} (α : X → ℝ) (q : ℚ) :
    evalReal α (MvPolynomial.C q) = (q : ℝ) := by
  simp [evalReal]

/-- Real evaluation maps a variable `X x` to `α x`. -/
@[simp]
theorem evalReal_X {X : Type*} (α : X → ℝ) (x : X) :
    evalReal α (MvPolynomial.X x) = α x := by
  simp [evalReal]

/-- Real evaluation preserves addition. -/
@[simp]
theorem evalReal_add {X : Type*} (α : X → ℝ) (p q : MvPolynomial X ℚ) :
    evalReal α (p + q) = evalReal α p + evalReal α q := by
  simp [evalReal]

/-- Real evaluation preserves subtraction. -/
@[simp]
theorem evalReal_sub {X : Type*} (α : X → ℝ) (p q : MvPolynomial X ℚ) :
    evalReal α (p - q) = evalReal α p - evalReal α q := by
  unfold evalReal
  exact map_sub (MvPolynomial.eval₂Hom (Rat.castHom ℝ) α) p q

/-- Real evaluation preserves negation. -/
@[simp]
theorem evalReal_neg {X : Type*} (α : X → ℝ) (p : MvPolynomial X ℚ) :
    evalReal α (-p) = -evalReal α p := by
  unfold evalReal
  exact map_neg (MvPolynomial.eval₂Hom (Rat.castHom ℝ) α) p

/-- Real evaluation preserves multiplication. -/
@[simp]
theorem evalReal_mul {X : Type*} (α : X → ℝ) (p q : MvPolynomial X ℚ) :
    evalReal α (p * q) = evalReal α p * evalReal α q := by
  simp [evalReal]

/-- Real evaluation of a rational polynomial on a rational assignment equals the cast of its
rational evaluation. -/
theorem evalReal_comp_ratCast {X : Type*} (α : X → ℚ) (p : MvPolynomial X ℚ) :
    evalReal (fun x ↦ (α x : ℝ)) p = ((MvPolynomial.eval α p : ℚ) : ℝ) := by
  unfold evalReal
  have h := MvPolynomial.hom_eval₂ p (RingHom.id ℚ) (Rat.castHom ℝ) α
  exact h.symm

/-- Real evaluation of a monomial equals the cast coefficient times the product of powers. -/
@[simp]
theorem evalReal_monomial {X : Type*} (α : X → ℝ) (m : X →₀ ℕ) (q : ℚ) :
    evalReal α (MvPolynomial.monomial m q) = (q : ℝ) * m.prod (fun x e ↦ α x ^ e) := by
  simp [evalReal, MvPolynomial.eval₂_monomial]

/-- Real evaluation preserves finite sums. -/
@[simp]
theorem evalReal_sum {X ι : Type*} (α : X → ℝ) (s : Finset ι) (f : ι → MvPolynomial X ℚ) :
    evalReal α (∑ i ∈ s, f i) = ∑ i ∈ s, evalReal α (f i) := by
  unfold evalReal
  exact map_sum (MvPolynomial.eval₂Hom (Rat.castHom ℝ) α) f s

/-- Real evaluation depends only on variables in `p.vars`. -/
theorem evalReal_congr_vars {X : Type*} {α β : X → ℝ} {p : MvPolynomial X ℚ}
    (h : ∀ x ∈ p.vars, α x = β x) : evalReal α p = evalReal β p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [evalReal_sum, evalReal_monomial, Finsupp.prod]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hmem : x ∈ p.vars := by
    rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
    exact ⟨m, MvPolynomial.mem_support_iff.mp hm, hx⟩
  rw [h x hmem]

/-- Comparison operator `⋈ ∈ {=, ≤, <, ≥, >}` for SMT(RA) atomic constraints
(Definition 1, `main.tex:132-134`). -/
inductive RelOp where
  /-- Equality `=`. -/
  | eq
  /-- Less than or equal `≤`. -/
  | le
  /-- Strict less than `<`. -/
  | lt
  /-- Greater than or equal `≥`. -/
  | ge
  /-- Strict greater than `>`. -/
  | gt
  deriving DecidableEq, Repr

/-- Semantics of a comparison operator on real numbers (`main.tex:133`). -/
def RelOp.eval : RelOp → ℝ → ℝ → Prop
  | .eq, a, b => a = b
  | .le, a, b => a ≤ b
  | .lt, a, b => a < b
  | .ge, a, b => a ≥ b
  | .gt, a, b => a > b

/-- `RelOp.eval` on equality. -/
@[simp] theorem RelOp.eval_eq (a b : ℝ) : RelOp.eval .eq a b ↔ a = b := Iff.rfl

/-- `RelOp.eval` on `≤`. -/
@[simp] theorem RelOp.eval_le (a b : ℝ) : RelOp.eval .le a b ↔ a ≤ b := Iff.rfl

/-- `RelOp.eval` on `<`. -/
@[simp] theorem RelOp.eval_lt (a b : ℝ) : RelOp.eval .lt a b ↔ a < b := Iff.rfl

/-- `RelOp.eval` on `≥`. -/
@[simp] theorem RelOp.eval_ge (a b : ℝ) : RelOp.eval .ge a b ↔ a ≥ b := Iff.rfl

/-- `RelOp.eval` on `>`. -/
@[simp] theorem RelOp.eval_gt (a b : ℝ) : RelOp.eval .gt a b ↔ a > b := Iff.rfl

/-- Atomic constraint `∑ᵢ aᵢ mᵢ ⋈ k` of real arithmetic (Definition 1, `main.tex:132-134`). -/
@[ext]
structure Atom (X : Type*) where
  /-- Left-hand rational multivariate polynomial `∑ᵢ aᵢ mᵢ`. -/
  poly : MvPolynomial X ℚ
  /-- Comparison relation `⋈ ∈ {=, ≤, <, ≥, >}`. -/
  op : RelOp
  /-- Rational right-hand threshold `k`. -/
  rhs : ℚ

/-- Truth of an atomic constraint under a real assignment `α : X → ℝ` (`main.tex:133, 156`). -/
def Atom.Holds {X : Type*} (α : X → ℝ) (a : Atom X) : Prop :=
  a.op.eval (evalReal α a.poly) (a.rhs : ℝ)

/-- Characterization of `Atom.Holds`. -/
theorem Atom.holds_iff {X : Type*} (α : X → ℝ) (a : Atom X) :
    a.Holds α ↔ a.op.eval (evalReal α a.poly) (a.rhs : ℝ) := Iff.rfl

/-- An atomic constraint is linear if its polynomial is linear (`main.tex:129, 137`). -/
def Atom.IsLinear {X : Type*} (a : Atom X) : Prop :=
  IsLinearPoly a.poly

/-- Characterization of `Atom.IsLinear`. -/
theorem Atom.isLinear_iff {X : Type*} {a : Atom X} : a.IsLinear ↔ IsLinearPoly a.poly := by
  unfold Atom.IsLinear
  rfl

/-- An atomic constraint is multilinear if its polynomial is multilinear (`main.tex:130, 138`). -/
def Atom.IsMultilinear {X : Type*} (a : Atom X) : Prop :=
  IsMultilinearPoly a.poly

/-- Characterization of `Atom.IsMultilinear`. -/
theorem Atom.isMultilinear_iff {X : Type*} {a : Atom X} :
    a.IsMultilinear ↔ IsMultilinearPoly a.poly := by
  unfold Atom.IsMultilinear
  rfl

/-- An atomic constraint is an inequality if its relation is not `=` (`main.tex:208`). -/
def Atom.IsInequality {X : Type*} (a : Atom X) : Prop :=
  a.op ≠ .eq

/-- Characterization of `Atom.IsInequality`. -/
theorem Atom.isInequality_iff {X : Type*} {a : Atom X} : a.IsInequality ↔ a.op ≠ .eq := by
  unfold Atom.IsInequality
  rfl

/-- Complete assignment mapping real variables `X → ℝ` and propositional variables `P → Bool`
(`main.tex:154-155`). -/
@[ext]
structure Assignment (X P : Type*) where
  /-- Values assigned to real-valued variables `X`. -/
  realVal : X → ℝ
  /-- Truth values assigned to propositional variables `P`. -/
  boolVal : P → Bool

/-- Updating a single real variable `x` to value `v` (`op(x, v)`, `main.tex:169`). -/
def Assignment.updateReal {X P : Type*} [DecidableEq X]
    (α : Assignment X P) (x : X) (v : ℝ) : Assignment X P where
  realVal := Function.update α.realVal x v
  boolVal := α.boolVal

/-- Updating a single propositional variable `p` to value `b` (`main.tex:169, 172`). -/
def Assignment.updateBool {X P : Type*} [DecidableEq P]
    (α : Assignment X P) (p : P) (b : Bool) : Assignment X P where
  realVal := α.realVal
  boolVal := Function.update α.boolVal p b

/-- Reading the full real assignment after updating `x` to `v`. -/
theorem Assignment.updateReal_realVal {X P : Type*} [DecidableEq X]
    (α : Assignment X P) (x : X) (v : ℝ) :
    (α.updateReal x v).realVal = Function.update α.realVal x v := by
  simp [Assignment.updateReal]

/-- Reading the real value at `x` after updating `x` to `v` yields `v`. -/
@[simp]
theorem Assignment.updateReal_realVal_self {X P : Type*} [DecidableEq X]
    (α : Assignment X P) (x : X) (v : ℝ) :
    (α.updateReal x v).realVal x = v := by
  simp [Assignment.updateReal]

/-- Reading the real value at `y ≠ x` is unchanged by updating `x`. -/
@[simp]
theorem Assignment.updateReal_realVal_ne {X P : Type*} [DecidableEq X]
    (α : Assignment X P) {x y : X} (h : y ≠ x) (v : ℝ) :
    (α.updateReal x v).realVal y = α.realVal y := by
  simp [Assignment.updateReal, h]

/-- Updating a real variable preserves all Boolean assignments. -/
@[simp]
theorem Assignment.updateReal_boolVal {X P : Type*} [DecidableEq X]
    (α : Assignment X P) (x : X) (v : ℝ) :
    (α.updateReal x v).boolVal = α.boolVal := by
  simp [Assignment.updateReal]

/-- Updating a real variable to its current value leaves the assignment unchanged. -/
@[simp]
theorem Assignment.updateReal_self {X P : Type*} [DecidableEq X]
    (α : Assignment X P) (x : X) :
    α.updateReal x (α.realVal x) = α := by
  ext y
  · simp [Assignment.updateReal]
  · simp [Assignment.updateReal]

/-- An SMT(RA) literal: a propositional variable, an arithmetic atomic constraint, or the
negation of either (`main.tex:152`). `sign = true` is positive; `sign = false` is negated. -/
inductive Literal (X P : Type*) where
  /-- Propositional literal `(p, true)` for `p`, `(p, false)` for `¬p`. -/
  | prop (p : P) (sign : Bool)
  /-- Arithmetic literal `(a, true)` for `a`, `(a, false)` for `¬a`. -/
  | arith (atom : Atom X) (sign : Bool)

/-- Logical negation of an SMT(RA) literal (`main.tex:152`). -/
def Literal.negate {X P : Type*} : Literal X P → Literal X P
  | .prop p s => .prop p (!s)
  | .arith a s => .arith a (!s)

/-- Evaluation of an SMT(RA) literal under a complete assignment (`main.tex:156`). -/
def Literal.Holds {X P : Type*} (α : Assignment X P) : Literal X P → Prop
  | .prop p s => α.boolVal p = s
  | .arith a true => a.Holds α.realVal
  | .arith a false => ¬ a.Holds α.realVal

/-- Evaluation of a propositional literal. -/
@[simp]
theorem Literal.holds_prop {X P : Type*} (α : Assignment X P) (p : P) (s : Bool) :
    (Literal.prop p s).Holds α ↔ α.boolVal p = s := Iff.rfl

/-- Evaluation of a positive arithmetic literal. -/
@[simp]
theorem Literal.holds_arith_true {X P : Type*} (α : Assignment X P) (a : Atom X) :
    (Literal.arith a true).Holds α ↔ a.Holds α.realVal := Iff.rfl

/-- Evaluation of a negated arithmetic literal. -/
@[simp]
theorem Literal.holds_arith_false {X P : Type*} (α : Assignment X P) (a : Atom X) :
    (Literal.arith a false).Holds α ↔ ¬ a.Holds α.realVal := Iff.rfl

/-- A literal holds after negation if and only if it did not hold before. -/
theorem Literal.holds_negate_iff {X P : Type*} (α : Assignment X P) (l : Literal X P) :
    l.negate.Holds α ↔ ¬ l.Holds α := by
  cases l with
  | prop p s =>
    cases s <;> cases h : α.boolVal p <;> simp [Literal.negate, Literal.Holds, h]
  | arith a s =>
    cases s <;> simp [Literal.negate, Literal.Holds]

/-- A real variable `x` appears in a literal if it is an arithmetic literal whose polynomial
contains `x` (`main.tex:217`). -/
def Literal.containsRealVar {X P : Type*} (x : X) : Literal X P → Prop
  | .prop _ _ => False
  | .arith a _ => x ∈ a.poly.vars

/-- Propositional literals contain no real variables. -/
@[simp]
theorem Literal.containsRealVar_prop {X P : Type*} (x : X) (p : P) (s : Bool) :
    (Literal.prop p s : Literal X P).containsRealVar x ↔ False := by
  unfold Literal.containsRealVar
  rfl

/-- Arithmetic literals contain `x` iff `x ∈ a.poly.vars`. -/
@[simp]
theorem Literal.containsRealVar_arith {X P : Type*} (x : X) (a : Atom X) (s : Bool) :
    (Literal.arith a s : Literal X P).containsRealVar x ↔ x ∈ a.poly.vars := by
  unfold Literal.containsRealVar
  rfl

/-- A literal is a linear arithmetic or propositional literal (`main.tex:137`). -/
def Literal.IsLinear {X P : Type*} : Literal X P → Prop
  | .prop _ _ => True
  | .arith a _ => a.IsLinear

/-- `Literal.IsLinear` on a propositional literal. -/
@[simp]
theorem Literal.isLinear_prop {X P : Type*} (p : P) (s : Bool) :
    (Literal.prop p s : Literal X P).IsLinear ↔ True := by
  unfold Literal.IsLinear; rfl

/-- `Literal.IsLinear` on an arithmetic literal. -/
@[simp]
theorem Literal.isLinear_arith {X P : Type*} (a : Atom X) (s : Bool) :
    (Literal.arith a s : Literal X P).IsLinear ↔ a.IsLinear := by
  unfold Literal.IsLinear; rfl

/-- A literal is a multilinear arithmetic or propositional literal (`main.tex:138`). -/
def Literal.IsMultilinear {X P : Type*} : Literal X P → Prop
  | .prop _ _ => True
  | .arith a _ => a.IsMultilinear

/-- `Literal.IsMultilinear` on a propositional literal. -/
@[simp]
theorem Literal.isMultilinear_prop {X P : Type*} (p : P) (s : Bool) :
    (Literal.prop p s : Literal X P).IsMultilinear ↔ True := by
  unfold Literal.IsMultilinear; rfl

/-- `Literal.IsMultilinear` on an arithmetic literal. -/
@[simp]
theorem Literal.isMultilinear_arith {X P : Type*} (a : Atom X) (s : Bool) :
    (Literal.arith a s : Literal X P).IsMultilinear ↔ a.IsMultilinear := by
  unfold Literal.IsMultilinear; rfl

/-- A literal is non-equality (either propositional, an inequality, or a negated equality),
so its satisfying domain in any single variable decomposes into rays rather than singletons. -/
def Literal.IsRayLiteral {X P : Type*} : Literal X P → Prop
  | .prop _ _ => True
  | .arith a true => a.IsInequality
  | .arith _ false => True

/-- `Literal.IsRayLiteral` on a propositional literal. -/
@[simp]
theorem Literal.isRayLiteral_prop {X P : Type*} (p : P) (s : Bool) :
    (Literal.prop p s : Literal X P).IsRayLiteral ↔ True := by
  unfold Literal.IsRayLiteral; rfl

/-- `Literal.IsRayLiteral` on a positive arithmetic literal. -/
@[simp]
theorem Literal.isRayLiteral_arith_true {X P : Type*} (a : Atom X) :
    (Literal.arith a true : Literal X P).IsRayLiteral ↔ a.IsInequality := by
  unfold Literal.IsRayLiteral; rfl

/-- `Literal.IsRayLiteral` on a negated arithmetic literal. -/
@[simp]
theorem Literal.isRayLiteral_arith_false {X P : Type*} (a : Atom X) :
    (Literal.arith a false : Literal X P).IsRayLiteral ↔ True := by
  unfold Literal.IsRayLiteral; rfl

/-- A literal is a Boolean (propositional) literal (`main.tex:385`). -/
def Literal.isBool {X P : Type*} : Literal X P → Bool
  | .prop _ _ => true
  | .arith _ _ => false

/-- `isBool` is `true` on propositional literals. -/
@[simp]
theorem Literal.isBool_prop {X P : Type*} (p : P) (s : Bool) :
    (Literal.prop p s : Literal X P).isBool = true := by
  unfold Literal.isBool
  rfl

/-- `isBool` is `false` on arithmetic literals. -/
@[simp]
theorem Literal.isBool_arith {X P : Type*} (a : Atom X) (s : Bool) :
    (Literal.arith a s : Literal X P).isBool = false := by
  unfold Literal.isBool
  rfl

/-- An SMT(RA) clause is a finite disjunction of literals (`main.tex:153`). -/
abbrev Clause (X P : Type*) := List (Literal X P)

/-- An SMT(RA) CNF formula is a finite conjunction of clauses (`main.tex:153`). -/
abbrev Formula (X P : Type*) := List (Clause X P)

/-- A clause is satisfied under `α` iff at least one of its literals is true (`main.tex:157`). -/
def Clause.Holds {X P : Type*} (α : Assignment X P) (c : Clause X P) : Prop :=
  ∃ l ∈ c, l.Holds α

/-- Characterization of clause satisfaction. -/
theorem Clause.holds_iff {X P : Type*} (α : Assignment X P) (c : Clause X P) :
    c.Holds α ↔ ∃ l ∈ c, l.Holds α := Iff.rfl

/-- The empty clause is never satisfied. -/
@[simp]
theorem Clause.holds_nil {X P : Type*} (α : Assignment X P) :
    ¬ Clause.Holds α ([] : Clause X P) := by
  simp [Clause.Holds]

/-- A non-empty clause holds iff its head literal holds or its tail holds. -/
theorem Clause.holds_cons {X P : Type*} (α : Assignment X P) (l : Literal X P)
    (c : Clause X P) : Clause.Holds α (l :: c) ↔ l.Holds α ∨ c.Holds α := by
  simp [Clause.Holds]

/-- A CNF formula is satisfied under `α` (`α` is a solution) iff every clause is satisfied
(`main.tex:158`). -/
def Formula.Holds {X P : Type*} (α : Assignment X P) (F : Formula X P) : Prop :=
  ∀ c ∈ F, c.Holds α

/-- Characterization of formula satisfaction. -/
theorem Formula.holds_iff {X P : Type*} (α : Assignment X P) (F : Formula X P) :
    F.Holds α ↔ ∀ c ∈ F, c.Holds α := Iff.rfl

/-- Every literal in a clause is linear (`main.tex:137`). -/
def Clause.IsLinear {X P : Type*} (c : Clause X P) : Prop :=
  ∀ l ∈ c, l.IsLinear

/-- Characterization of `Clause.IsLinear`. -/
theorem Clause.isLinear_iff {X P : Type*} {c : Clause X P} :
    c.IsLinear ↔ ∀ l ∈ c, l.IsLinear := by
  unfold Clause.IsLinear; rfl

/-- Every literal in a clause is multilinear (`main.tex:138`). -/
def Clause.IsMultilinear {X P : Type*} (c : Clause X P) : Prop :=
  ∀ l ∈ c, l.IsMultilinear

/-- Characterization of `Clause.IsMultilinear`. -/
theorem Clause.isMultilinear_iff {X P : Type*} {c : Clause X P} :
    c.IsMultilinear ↔ ∀ l ∈ c, l.IsMultilinear := by
  unfold Clause.IsMultilinear; rfl

/-- Every literal in a clause is a ray literal (no positive equalities). -/
def Clause.IsRayClause {X P : Type*} (c : Clause X P) : Prop :=
  ∀ l ∈ c, l.IsRayLiteral

/-- Characterization of `Clause.IsRayClause`. -/
theorem Clause.isRayClause_iff {X P : Type*} {c : Clause X P} :
    c.IsRayClause ↔ ∀ l ∈ c, l.IsRayLiteral := by
  unfold Clause.IsRayClause; rfl

/-- A formula is an SMT(LRA) formula if every literal in every clause is linear (`main.tex:137`). -/
def Formula.IsLRA {X P : Type*} (F : Formula X P) : Prop :=
  ∀ c ∈ F, c.IsLinear

/-- Characterization of `Formula.IsLRA`. -/
theorem Formula.isLRA_iff {X P : Type*} {F : Formula X P} :
    F.IsLRA ↔ ∀ c ∈ F, c.IsLinear := by
  unfold Formula.IsLRA; rfl

/-- A formula is an SMT(MRA) formula if every literal in every clause is multilinear
(`main.tex:138`). -/
def Formula.IsMRA {X P : Type*} (F : Formula X P) : Prop :=
  ∀ c ∈ F, c.IsMultilinear

/-- Characterization of `Formula.IsMRA`. -/
theorem Formula.isMRA_iff {X P : Type*} {F : Formula X P} :
    F.IsMRA ↔ ∀ c ∈ F, c.IsMultilinear := by
  unfold Formula.IsMRA; rfl

/-- A formula has no positive equality literals in any clause. -/
def Formula.IsRayFormula {X P : Type*} (F : Formula X P) : Prop :=
  ∀ c ∈ F, c.IsRayClause

/-- Characterization of `Formula.IsRayFormula`. -/
theorem Formula.isRayFormula_iff {X P : Type*} {F : Formula X P} :
    F.IsRayFormula ↔ ∀ c ∈ F, c.IsRayClause := by
  unfold Formula.IsRayFormula; rfl

/-- Every SMT(LRA) formula is an SMT(MRA) formula (`main.tex:129-130, 137-138`). -/
theorem Formula.isLRA_imp_isMRA {X P : Type*} {F : Formula X P} (hF : F.IsLRA) : F.IsMRA := by
  intro c hc l hl
  have hlin := hF c hc l hl
  cases l with
  | prop _ _ => trivial
  | arith a _ => exact isLinearPoly_imp_isMultilinearPoly hlin

/-- Embedding a propositional CNF from `Cslib.Logic.PL.CNF` into an SMT(RA) formula
(`main.tex:405`). -/
def ofPropositionalCNF {X P : Type*} (φ : Cslib.Logic.PL.CNF P) : Formula X P :=
  φ.map (fun c ↦ c.map (fun l ↦ Literal.prop l.1 l.2))

/-- Propositional satisfaction in `Cslib.Logic.PL.CNF` agrees with SMT(RA) formula satisfaction
under `ofPropositionalCNF` (`main.tex:405`). -/
theorem holds_ofPropositionalCNF_iff {X P : Type*} (α : Assignment X P)
    (φ : Cslib.Logic.PL.CNF P) :
    (ofPropositionalCNF (X := X) φ).Holds α ↔ φ.eval α.boolVal = true := by
  rw [Cslib.Logic.PL.CNF.eval_eq_true_iff]
  unfold Formula.Holds ofPropositionalCNF
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun c _ ↦ ?_
  rw [Cslib.Logic.PL.Clause.eval_eq_true_iff]
  unfold Clause.Holds
  constructor
  · rintro ⟨l, hl, hhold⟩
    rcases List.mem_map.mp hl with ⟨pl, hpl, rfl⟩
    exact ⟨pl, hpl, hhold⟩
  · rintro ⟨pl, hpl, hhold⟩
    exact ⟨Literal.prop pl.1 pl.2, List.mem_map.mpr ⟨pl, hpl, rfl⟩, hhold⟩

/-! ### Local Search Operations, Cost, Make Value, and Score (`main.tex:160-187`) -/

/-- A real-variable local-search operation `op(x, v)` assigning `x` to `v : ℝ`
(`main.tex:169`). -/
@[ext]
structure RealOp (X : Type*) where
  /-- Real variable to modify. -/
  var : X
  /-- New real value assigned to `var`. -/
  val : ℝ

/-- A rational-valued real-variable local-search operation `op(x, q)` assigning `x` to `q : ℚ`
(used in candidate generation and tie-breaking, `main.tex:327, 364`). -/
@[ext]
structure RatRealOp (X : Type*) where
  /-- Real variable to modify. -/
  var : X
  /-- New rational value assigned to `var`. -/
  val : ℚ

/-- Coercion from a rational local-search operation to a real local-search operation. -/
def RatRealOp.toRealOp {X : Type*} (op : RatRealOp X) : RealOp X where
  var := op.var
  val := (op.val : ℝ)

/-- Variable component of `RatRealOp.toRealOp`. -/
@[simp]
theorem RatRealOp.toRealOp_var {X : Type*} (op : RatRealOp X) :
    op.toRealOp.var = op.var := by
  simp [RatRealOp.toRealOp]

/-- Real value component of `RatRealOp.toRealOp`. -/
@[simp]
theorem RatRealOp.toRealOp_val {X : Type*} (op : RatRealOp X) :
    op.toRealOp.val = (op.val : ℝ) := by
  simp [RatRealOp.toRealOp]

/-- Applying a real local-search operation to a complete assignment (`main.tex:169`). -/
def applyRealOp {X P : Type*} [DecidableEq X] (α : Assignment X P) (op : RealOp X) :
    Assignment X P :=
  α.updateReal op.var op.val

/-- `applyRealOp` updates `op.var` to `op.val`. -/
theorem applyRealOp_eq {X P : Type*} [DecidableEq X] (α : Assignment X P) (op : RealOp X) :
    applyRealOp α op = α.updateReal op.var op.val := by
  unfold applyRealOp
  rfl

/-- Positive clause-weight invariant for dynamic local search (PAWS keeps every weight `≥ 1`,
`main.tex:165, 400`). -/
def ValidWeights {X P : Type*} (F : Formula X P) (w : Fin F.length → ℕ) : Prop :=
  ∀ i : Fin F.length, 1 ≤ w i

/-- Characterization of `ValidWeights`. -/
theorem validWeights_iff {X P : Type*} {F : Formula X P} {w : Fin F.length → ℕ} :
    ValidWeights F w ↔ ∀ i : Fin F.length, 1 ≤ w i := by
  unfold ValidWeights; rfl

/-- Weighted cost of an assignment: total weight of all falsified clauses (`main.tex:165`). -/
noncomputable def weightedCost {X P : Type*} (F : Formula X P) (w : Fin F.length → ℕ)
    (α : Assignment X P) : ℕ := by
  classical
  exact ∑ i : Fin F.length, if F[i.val].Holds α then 0 else w i

/-- Weighted cost depends only on weights of falsified clauses. -/
theorem weightedCost_congr_falsified {X P : Type*} {F : Formula X P} {w₁ w₂ : Fin F.length → ℕ}
    {α : Assignment X P} (h : ∀ i : Fin F.length, ¬ F[i.val].Holds α → w₁ i = w₂ i) :
    weightedCost F w₁ α = weightedCost F w₂ α := by
  classical
  unfold weightedCost
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hs : F[i.val].Holds α
  · simp [hs]
  · simp [hs, h i hs]

/-- Weighted cost is additive in the clause-weight vector. -/
theorem weightedCost_add_weights {X P : Type*} (F : Formula X P) (w₁ w₂ : Fin F.length → ℕ)
    (α : Assignment X P) :
    weightedCost F (fun i ↦ w₁ i + w₂ i) α = weightedCost F w₁ α + weightedCost F w₂ α := by
  classical
  unfold weightedCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hs : F[i.val].Holds α <;> simp [hs]

/-- Unweighted cost of an assignment: number of falsified clauses (`main.tex:165`). -/
noncomputable def unweightedCost {X P : Type*} (F : Formula X P) (α : Assignment X P) : ℕ :=
  weightedCost F (fun _ ↦ 1) α

/-- `unweightedCost` is `weightedCost` with unit weights. -/
theorem unweightedCost_eq_weightedCost {X P : Type*} (F : Formula X P) (α : Assignment X P) :
    unweightedCost F α = weightedCost F (fun _ ↦ 1) α := by
  unfold unweightedCost
  rfl

/-- Under positive clause weights, `weightedCost` is zero iff the assignment satisfies `F`. -/
theorem weightedCost_eq_zero_iff {X P : Type*} {F : Formula X P} {w : Fin F.length → ℕ}
    (hw : ValidWeights F w) (α : Assignment X P) :
    weightedCost F w α = 0 ↔ F.Holds α := by
  classical
  unfold weightedCost Formula.Holds
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h c hc
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi := h ⟨i, hi_lt⟩ (Finset.mem_univ _)
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hi
    have hpos := hw ⟨i, hi_lt⟩
    omega
  · intro h i _
    have hi : F[i.val].Holds α := h F[i.val] (List.getElem_mem _)
    simp [hi]

/-- Unweighted cost vanishes iff the assignment satisfies `F`. -/
theorem unweightedCost_eq_zero_iff {X P : Type*} (F : Formula X P) (α : Assignment X P) :
    unweightedCost F α = 0 ↔ F.Holds α :=
  weightedCost_eq_zero_iff (fun _ ↦ le_rfl) α

/-- Weighted make value of a real operation: total weight of falsified clauses that become
satisfied after applying `op` (Definition 3, `main.tex:185-187`). -/
noncomputable def weightedMake {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) (op : RealOp X) : ℕ := by
  classical
  exact ∑ i : Fin F.length,
    if ¬ F[i.val].Holds α ∧ F[i.val].Holds (applyRealOp α op) then w i else 0

/-- Unweighted make value `make(op)`: number of falsified clauses that become satisfied after
applying `op` (Definition 3, `main.tex:185-187`). -/
noncomputable def make {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P)
    (op : RealOp X) : ℕ :=
  weightedMake F (fun _ ↦ 1) α op

/-- `make` on the empty formula is `0`. -/
@[simp]
theorem make_nil {X P : Type*} [DecidableEq X] (α : Assignment X P) (op : RealOp X) :
    make ([] : Formula X P) α op = 0 := by
  classical
  simp [make, weightedMake]

/-- `make` on `c :: F` increments by `1` when `c` transitions from falsified to satisfied. -/
theorem make_cons_of_made {X P : Type*} [DecidableEq X] {c : Clause X P} {F : Formula X P}
    {α : Assignment X P} {op : RealOp X} (hf : ¬ c.Holds α)
    (hsat : c.Holds (applyRealOp α op)) :
    make (c :: F) α op = 1 + make F α op := by
  classical
  unfold make weightedMake
  let f : Fin (F.length + 1) → ℕ := fun i ↦
    if ¬ (c :: F)[i.val].Holds α ∧ (c :: F)[i.val].Holds (applyRealOp α op) then 1 else 0
  change (∑ i : Fin (F.length + 1), f i) = _
  rw [Fin.sum_univ_succ]
  simp [f, hf, hsat]

/-- `make` on `c :: F` is unchanged when `c` does not transition from falsified to satisfied. -/
theorem make_cons_of_not_made {X P : Type*} [DecidableEq X] {c : Clause X P} {F : Formula X P}
    {α : Assignment X P} {op : RealOp X}
    (h : ¬ (¬ c.Holds α ∧ c.Holds (applyRealOp α op))) :
    make (c :: F) α op = make F α op := by
  classical
  unfold make weightedMake
  let f : Fin (F.length + 1) → ℕ := fun i ↦
    if ¬ (c :: F)[i.val].Holds α ∧ (c :: F)[i.val].Holds (applyRealOp α op) then 1 else 0
  change (∑ i : Fin (F.length + 1), f i) = _
  rw [Fin.sum_univ_succ]
  simp [f, h]

/-- `make` on a single-clause formula `[c]` equals `1` if `c` is falsified under `α` and
satisfied under `applyRealOp α op`. -/
theorem make_singleton_eq_one {X P : Type*} [DecidableEq X] {c : Clause X P}
    {α : Assignment X P} {op : RealOp X} (hf : ¬ c.Holds α)
    (hsat : c.Holds (applyRealOp α op)) :
    make [c] α op = 1 := by
  rw [make_cons_of_made hf hsat, make_nil]

/-- `make` on a single-clause formula `[c]` equals `0` if `c` is not satisfied under
`applyRealOp α op`. -/
theorem make_singleton_eq_zero {X P : Type*} [DecidableEq X] {c : Clause X P}
    {α : Assignment X P} {op : RealOp X} (hnsat : ¬ c.Holds (applyRealOp α op)) :
    make [c] α op = 0 := by
  rw [make_cons_of_not_made (fun h ↦ hnsat h.2), make_nil]

/-- Two operations that satisfy the exact same falsified clauses have equal `make` value. -/
theorem make_eq_of_iff {X P : Type*} [DecidableEq X] {F : Formula X P} {α : Assignment X P}
    {op₁ op₂ : RealOp X}
    (h : ∀ i : Fin F.length, ¬ F[i.val].Holds α →
      (F[i.val].Holds (applyRealOp α op₁) ↔ F[i.val].Holds (applyRealOp α op₂))) :
    make F α op₁ = make F α op₂ := by
  classical
  unfold make weightedMake
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hf : F[i.val].Holds α
  · simp [hf]
  · simp [hf, h i hf]

/-- If every falsified clause satisfied by `op₁` is also satisfied by `op₂`, then
`make(op₁) ≤ make(op₂)`. -/
theorem make_le_of_imp {X P : Type*} [DecidableEq X] {F : Formula X P} {α : Assignment X P}
    {op₁ op₂ : RealOp X}
    (h : ∀ i : Fin F.length, ¬ F[i.val].Holds α →
      F[i.val].Holds (applyRealOp α op₁) → F[i.val].Holds (applyRealOp α op₂)) :
    make F α op₁ ≤ make F α op₂ := by
  classical
  unfold make weightedMake
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h1 : ¬ F[i.val].Holds α ∧ F[i.val].Holds (applyRealOp α op₁)
  · have h2 : ¬ F[i.val].Holds α ∧ F[i.val].Holds (applyRealOp α op₂) :=
      ⟨h1.1, h i h1.1 h1.2⟩
    simp [h1, h2]
  · simp [h1]

/-- Strict inequality on `make`: if `op₂` satisfies every falsified clause that `op₁` satisfies
plus at least one extra falsified clause, then `make(op₁) < make(op₂)`. -/
theorem make_lt_of_imp_and_exists {X P : Type*} [DecidableEq X] {F : Formula X P}
    {α : Assignment X P} {op₁ op₂ : RealOp X}
    (himp : ∀ i : Fin F.length, ¬ F[i.val].Holds α →
      F[i.val].Holds (applyRealOp α op₁) → F[i.val].Holds (applyRealOp α op₂))
    (hex : ∃ i : Fin F.length, ¬ F[i.val].Holds α ∧
      ¬ F[i.val].Holds (applyRealOp α op₁) ∧ F[i.val].Holds (applyRealOp α op₂)) :
    make F α op₁ < make F α op₂ := by
  classical
  unfold make weightedMake
  rcases hex with ⟨i₀, hf₀, hn1, h2⟩
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · by_cases h1 : ¬ F[i.val].Holds α ∧ F[i.val].Holds (applyRealOp α op₁)
    · have h2' : ¬ F[i.val].Holds α ∧ F[i.val].Holds (applyRealOp α op₂) :=
        ⟨h1.1, himp i h1.1 h1.2⟩
      simp [h1, h2']
    · simp [h1]
  · simp [hf₀, hn1, h2]

/-- Weighted break value of a real operation: total weight of satisfied clauses that become
falsified after applying `op`. -/
noncomputable def weightedBreak {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) (op : RealOp X) : ℕ := by
  classical
  exact ∑ i : Fin F.length,
    if F[i.val].Holds α ∧ ¬ F[i.val].Holds (applyRealOp α op) then w i else 0

/-- Repaired local-search score `score(op) = cost(α) - cost(α')` (`main.tex:180-181`, see
`score_literal_discrepancy` and `README.md` `## Formalization Notes`). Positive score means
the operation strictly decreases cost. -/
noncomputable def score {X P : Type*} [DecidableEq X] (F : Formula X P) (w : Fin F.length → ℕ)
    (α : Assignment X P) (op : RealOp X) : ℤ :=
  (weightedCost F w α : ℤ) - (weightedCost F w (applyRealOp α op) : ℤ)

/-- Difference formula for `score`. -/
theorem score_eq_sub {X P : Type*} [DecidableEq X] (F : Formula X P) (w : Fin F.length → ℕ)
    (α : Assignment X P) (op : RealOp X) :
    score F w α op = (weightedCost F w α : ℤ) - (weightedCost F w (applyRealOp α op) : ℤ) := by
  unfold score; rfl

/-- Literal formula `cost(α') - cost(α)` printed at `main.tex:180` (with inverted sign relative
to `decreasing` at `main.tex:181` and greatest-score selection at `main.tex:364`). -/
noncomputable def literalScore {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) (op : RealOp X) : ℤ :=
  (weightedCost F w (applyRealOp α op) : ℤ) - (weightedCost F w α : ℤ)

/-- An operation is decreasing if its repaired score is strictly positive (`main.tex:181`). -/
def IsDecreasing {X P : Type*} [DecidableEq X] (F : Formula X P) (w : Fin F.length → ℕ)
    (α : Assignment X P) (op : RealOp X) : Prop :=
  0 < score F w α op

/-- Characterization of `IsDecreasing` via positivity of `score`. -/
theorem isDecreasing_iff_score_pos {X P : Type*} [DecidableEq X] (F : Formula X P)
    (w : Fin F.length → ℕ) (α : Assignment X P) (op : RealOp X) :
    IsDecreasing F w α op ↔ 0 < score F w α op := by
  unfold IsDecreasing; rfl

/-- An operation is decreasing iff it strictly lowers `weightedCost`. -/
theorem isDecreasing_iff {X P : Type*} [DecidableEq X] (F : Formula X P) (w : Fin F.length → ℕ)
    (α : Assignment X P) (op : RealOp X) :
    IsDecreasing F w α op ↔ weightedCost F w (applyRealOp α op) < weightedCost F w α := by
  unfold IsDecreasing score
  omega

/-- Fundamental local-search decomposition: `score(op) = weightedMake(op) - weightedBreak(op)`. -/
theorem score_eq_weightedMake_sub_weightedBreak {X P : Type*} [DecidableEq X]
    (F : Formula X P) (w : Fin F.length → ℕ) (α : Assignment X P) (op : RealOp X) :
    score F w α op =
      (weightedMake F w α op : ℤ) - (weightedBreak F w α op : ℤ) := by
  classical
  unfold score weightedCost weightedMake weightedBreak
  push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : F[i.val].Holds α <;> by_cases h2 : F[i.val].Holds (applyRealOp α op) <;>
    simp [h1, h2]

/-- If `make(op) > 0`, at least one previously falsified clause becomes satisfied under `op`. -/
theorem make_pos_iff {X P : Type*} [DecidableEq X] (F : Formula X P) (α : Assignment X P)
    (op : RealOp X) :
    0 < make F α op ↔
      ∃ i : Fin F.length, ¬ F[i.val].Holds α ∧ F[i.val].Holds (applyRealOp α op) := by
  classical
  unfold make weightedMake
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · rintro ⟨i, _, hi⟩
    by_cases h : ¬ F[i.val].Holds α ∧ F[i.val].Holds (applyRealOp α op)
    · exact ⟨i, h⟩
    · simp [h] at hi
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, by simp [hi]⟩

/-- Counterexample for the sign discrepancy at `main.tex:180-181`: on the single-clause LRA
formula `(x ≥ 1)` with unit weights, moving `x` from `0` to `1` reduces cost from `1` to `0`
(solving the formula) yet has `literalScore = -1 < 0`, whereas moving `x` from `1` to `0`
increases cost from `0` to `1` yet has `literalScore = 1 > 0`. -/
theorem score_literal_discrepancy :
    let F : Formula Unit Empty := [[Literal.arith ⟨MvPolynomial.X (), .ge, 1⟩ true]]
    let w : Fin F.length → ℕ := fun _ ↦ 1
    let α₀ : Assignment Unit Empty := ⟨fun _ ↦ 0, Empty.elim⟩
    let α₁ : Assignment Unit Empty := ⟨fun _ ↦ 1, Empty.elim⟩
    weightedCost F w α₀ = 1 ∧
      weightedCost F w α₁ = 0 ∧
      literalScore F w α₀ ⟨(), 1⟩ = -1 ∧
      score F w α₀ ⟨(), 1⟩ = 1 ∧
      literalScore F w α₁ ⟨(), 0⟩ = 1 := by
  classical
  intro F w α₀ α₁
  have h0 : weightedCost F w α₀ = 1 := by
    simp [F, w, α₀, weightedCost, Clause.Holds, Literal.Holds, Atom.Holds, RelOp.eval, evalReal]
  have h1 : weightedCost F w α₁ = 0 := by
    simp [F, w, α₁, weightedCost, Clause.Holds, Literal.Holds, Atom.Holds, RelOp.eval, evalReal]
  have happ0 : applyRealOp α₀ ⟨(), 1⟩ = α₁ := by
    ext x
    · simp [applyRealOp, Assignment.updateReal, α₀, α₁]
    · exact Empty.elim x
  have happ1 : applyRealOp α₁ ⟨(), 0⟩ = α₀ := by
    ext x
    · simp [applyRealOp, Assignment.updateReal, α₀, α₁]
    · exact Empty.elim x
  refine ⟨h0, h1, ?_, ?_, ?_⟩
  · unfold literalScore; rw [happ0, h0, h1]; rfl
  · unfold score; rw [happ0, h0, h1]; rfl
  · unfold literalScore; rw [happ1, h0, h1]; rfl

/-! ### Symbolic Infinitesimal Endpoints (`main.tex:150, 222-223`) -/

/-- Infinitesimal sign offset `-δ < 0 < +δ` distinguishing open and closed real interval
endpoints (`main.tex:150, 223`). -/
inductive InfSign where
  /-- Negative infinitesimal `-δ` (open upper bound `(-∞, u)`). -/
  | neg
  /-- Zero offset `0` (closed real endpoint). -/
  | zero
  /-- Positive infinitesimal `+δ` (open lower bound `(l, ∞)`). -/
  | pos
  deriving DecidableEq, Repr

/-- Order-preserving embedding of `InfSign` into `ℤ`: `neg ↦ -1`, `zero ↦ 0`, `pos ↦ 1`. -/
def InfSign.toInt : InfSign → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

/-- Injectivity of `InfSign.toInt`. -/
theorem InfSign.toInt_injective : Function.Injective InfSign.toInt := by
  intro a b h
  cases a <;> cases b <;> simp [InfSign.toInt] at h ⊢

instance : LinearOrder InfSign :=
  LinearOrder.lift' InfSign.toInt InfSign.toInt_injective

/-- Order characterization of `InfSign` via `toInt`. -/
theorem InfSign.le_iff {a b : InfSign} : a ≤ b ↔ a.toInt ≤ b.toInt := Iff.rfl

/-- Strict order characterization of `InfSign` via `toInt`. -/
theorem InfSign.lt_iff {a b : InfSign} : a < b ↔ a.toInt < b.toInt := Iff.rfl

/-- `neg` is strictly less than `zero`. -/
@[simp]
theorem InfSign.neg_lt_zero : InfSign.neg < InfSign.zero := by decide

/-- `zero` is strictly less than `pos`. -/
@[simp]
theorem InfSign.zero_lt_pos : InfSign.zero < InfSign.pos := by decide

/-- `neg` is strictly less than `pos`. -/
@[simp]
theorem InfSign.neg_lt_pos : InfSign.neg < InfSign.pos := by decide

/-- Symbolic endpoint `val + sign * δ` in the lexicographic order on `ℝ ×ₗ InfSign`
(`main.tex:150, 222-223`). -/
@[ext]
structure InfBound where
  /-- Real numeric coordinate of the endpoint. -/
  val : ℝ
  /-- Infinitesimal offset `-δ`, `0`, or `+δ`. -/
  sign : InfSign

/-- Embedding of `InfBound` into `ℝ ×ₗ InfSign`. -/
def InfBound.toLex (b : InfBound) : ℝ ×ₗ InfSign :=
  _root_.toLex (b.val, b.sign)

/-- Injectivity of `InfBound.toLex`. -/
theorem InfBound.toLex_injective : Function.Injective InfBound.toLex := by
  intro a b h
  simp only [InfBound.toLex, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact InfBound.ext h.1 h.2

noncomputable instance : LinearOrder InfBound :=
  LinearOrder.lift' InfBound.toLex InfBound.toLex_injective

/-- Canonical embedding of a real number `r` as the exact symbolic endpoint `(r, 0)`. -/
def InfBound.ofReal (r : ℝ) : InfBound :=
  ⟨r, .zero⟩

/-- Numeric value of `InfBound.ofReal r`. -/
@[simp]
theorem InfBound.ofReal_val (r : ℝ) : (InfBound.ofReal r).val = r := by
  simp [InfBound.ofReal]

/-- Sign offset of `InfBound.ofReal r`. -/
@[simp]
theorem InfBound.ofReal_sign (r : ℝ) : (InfBound.ofReal r).sign = .zero := by
  simp [InfBound.ofReal]

/-- Strict order on `InfBound`: lexicographic in `(val, sign)`. -/
theorem InfBound.lt_iff {a b : InfBound} :
    a < b ↔ a.val < b.val ∨ (a.val = b.val ∧ a.sign < b.sign) := by
  change a.toLex < b.toLex ↔ _
  simp [InfBound.toLex, Prod.Lex.lt_iff]

/-- Non-strict order on `InfBound`: lexicographic in `(val, sign)`. -/
theorem InfBound.le_iff {a b : InfBound} :
    a ≤ b ↔ a.val < b.val ∨ (a.val = b.val ∧ a.sign ≤ b.sign) := by
  change a.toLex ≤ b.toLex ↔ _
  simp [InfBound.toLex, Prod.Lex.le_iff]

/-- `InfBound.ofReal` strictly preserves order. -/
theorem InfBound.ofReal_lt_ofReal {r s : ℝ} :
    InfBound.ofReal r < InfBound.ofReal s ↔ r < s := by
  rw [InfBound.lt_iff]
  simp [InfBound.ofReal]

/-- `InfBound.ofReal` preserves non-strict order. -/
theorem InfBound.ofReal_le_ofReal {r s : ℝ} :
    InfBound.ofReal r ≤ InfBound.ofReal s ↔ r ≤ s := by
  rw [InfBound.le_iff]
  simp [InfBound.ofReal, le_iff_lt_or_eq]

/-- A symbolic bound is a valid upper bound (`u` or `u - δ`, i.e., `sign ≠ .pos`). -/
def InfBound.IsUpperBound (b : InfBound) : Prop :=
  b.sign ≠ .pos

/-- A symbolic bound is a valid lower bound (`l` or `l + δ`, i.e., `sign ≠ .neg`). -/
def InfBound.IsLowerBound (b : InfBound) : Prop :=
  b.sign ≠ .neg

/-- Closed endpoint `(u, 0)` is a valid upper bound. -/
@[simp]
theorem InfBound.isUpperBound_zero (u : ℝ) : (⟨u, .zero⟩ : InfBound).IsUpperBound := by
  simp [InfBound.IsUpperBound]

/-- Open endpoint `(u, -δ)` is a valid upper bound. -/
@[simp]
theorem InfBound.isUpperBound_neg (u : ℝ) : (⟨u, .neg⟩ : InfBound).IsUpperBound := by
  simp [InfBound.IsUpperBound]

/-- Closed endpoint `(l, 0)` is a valid lower bound. -/
@[simp]
theorem InfBound.isLowerBound_zero (l : ℝ) : (⟨l, .zero⟩ : InfBound).IsLowerBound := by
  simp [InfBound.IsLowerBound]

/-- Open endpoint `(l, +δ)` is a valid lower bound. -/
@[simp]
theorem InfBound.isLowerBound_pos (l : ℝ) : (⟨l, .pos⟩ : InfBound).IsLowerBound := by
  simp [InfBound.IsLowerBound]

/-- Real lower ray `{v : ℝ | ofReal v ≤ u}`: equals `(-∞, u.val]` when `u.sign = 0` and
`(-∞, u.val)` when `u.sign = -δ` (`main.tex:222-223`). -/
def lowerRay (u : InfBound) : Set ℝ :=
  {v : ℝ | InfBound.ofReal v ≤ u}

/-- Real upper ray `{v : ℝ | l ≤ ofReal v}`: equals `[l.val, ∞)` when `l.sign = 0` and
`(l.val, ∞)` when `l.sign = +δ` (`main.tex:222-223`). -/
def upperRay (l : InfBound) : Set ℝ :=
  {v : ℝ | l ≤ InfBound.ofReal v}

/-- Membership characterization of `lowerRay`. -/
theorem mem_lowerRay_iff {u : InfBound} {v : ℝ} :
    v ∈ lowerRay u ↔ InfBound.ofReal v ≤ u := Iff.rfl

/-- Membership characterization of `upperRay`. -/
theorem mem_upperRay_iff {l : InfBound} {v : ℝ} :
    v ∈ upperRay l ↔ l ≤ InfBound.ofReal v := Iff.rfl

/-- Exact description of `lowerRay` for closed endpoints `(u, 0)`. -/
theorem lowerRay_zero (u : ℝ) : lowerRay ⟨u, .zero⟩ = Set.Iic u := by
  ext v
  simp only [lowerRay, Set.mem_ofPred_eq, Set.mem_Iic]
  rw [InfBound.le_iff]
  simp [InfBound.ofReal, le_iff_lt_or_eq]

/-- Exact description of `lowerRay` for open endpoints `(u, -δ)`. -/
theorem lowerRay_neg (u : ℝ) : lowerRay ⟨u, .neg⟩ = Set.Iio u := by
  ext v
  simp only [lowerRay, Set.mem_ofPred_eq, InfBound.ofReal, InfBound.le_iff, Set.mem_Iio]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h
    · exfalso; exact (not_le_of_gt InfSign.neg_lt_zero) h
  · intro h; exact Or.inl h

/-- Exact description of `upperRay` for closed endpoints `(l, 0)`. -/
theorem upperRay_zero (l : ℝ) : upperRay ⟨l, .zero⟩ = Set.Ici l := by
  ext v
  simp only [upperRay, Set.mem_ofPred_eq, Set.mem_Ici]
  rw [InfBound.le_iff]
  simp [InfBound.ofReal, le_iff_lt_or_eq]

/-- Exact description of `upperRay` for open endpoints `(l, +δ)`. -/
theorem upperRay_pos (l : ℝ) : upperRay ⟨l, .pos⟩ = Set.Ioi l := by
  ext v
  simp only [upperRay, Set.mem_ofPred_eq, InfBound.ofReal, InfBound.le_iff, Set.mem_Ioi]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h
    · exfalso; exact (not_le_of_gt InfSign.zero_lt_pos) h
  · intro h; exact Or.inl h

/-- Monotonicity of `lowerRay` in the symbolic bound order. -/
theorem lowerRay_mono {u₁ u₂ : InfBound} (h : u₁ ≤ u₂) : lowerRay u₁ ⊆ lowerRay u₂ :=
  fun _ hv ↦ le_trans hv h

/-- Antitonicity of `upperRay` in the symbolic bound order. -/
theorem upperRay_anti {l₁ l₂ : InfBound} (h : l₁ ≤ l₂) : upperRay l₂ ⊆ upperRay l₁ :=
  fun _ hv ↦ le_trans h hv

/-- Union of two lower rays is the lower ray of their maximum. -/
theorem lowerRay_union (u₁ u₂ : InfBound) :
    lowerRay u₁ ∪ lowerRay u₂ = lowerRay (max u₁ u₂) := by
  ext v
  simp [lowerRay, le_max_iff]

/-- Union of two upper rays is the upper ray of their minimum. -/
theorem upperRay_union (l₁ l₂ : InfBound) :
    upperRay l₁ ∪ upperRay l₂ = upperRay (min l₁ l₂) := by
  ext v
  simp [upperRay, min_le_iff]

/-- Strict separation of two valid upper bounds guarantees a real number in `(u₁, u₂]`. -/
theorem exists_mem_upperInterval {u₁ u₂ : InfBound} (hu₁ : u₁.IsUpperBound) (hu₂ : u₂.IsUpperBound)
    (hlt : u₁ < u₂) : ∃ v : ℝ, u₁ < InfBound.ofReal v ∧ InfBound.ofReal v ≤ u₂ := by
  rw [InfBound.lt_iff] at hlt
  rcases hlt with hval | ⟨hval, hsign⟩
  · refine ⟨(u₁.val + u₂.val) / 2, ?_, ?_⟩
    · rw [InfBound.lt_iff]; left; simp [InfBound.ofReal]; linarith
    · rw [InfBound.le_iff]; left; simp [InfBound.ofReal]; linarith
  · have hs1 : u₁.sign = .neg := by
      cases hs : u₁.sign with
      | neg => rfl
      | zero =>
        cases hs2 : u₂.sign with
        | neg => rw [hs, hs2] at hsign; exact absurd hsign (by decide)
        | zero => rw [hs, hs2] at hsign; exact absurd hsign (by decide)
        | pos => exact absurd hs2 hu₂
      | pos => exact absurd hs hu₁
    have hs2 : u₂.sign = .zero := by
      cases hs2 : u₂.sign with
      | neg => rw [hs1, hs2] at hsign; exact absurd hsign (by decide)
      | zero => rfl
      | pos => exact absurd hs2 hu₂
    refine ⟨u₂.val, ?_, ?_⟩
    · rw [InfBound.lt_iff]; right; exact ⟨hval, by simp [InfBound.ofReal, hs1]⟩
    · rw [InfBound.le_iff]; right; exact ⟨rfl, by simp [InfBound.ofReal, hs2]⟩

/-- Strict separation of two valid lower bounds guarantees a real number in `[l₂, l₁)`. -/
theorem exists_mem_lowerInterval {l₂ l₁ : InfBound} (hl₂ : l₂.IsLowerBound) (hl₁ : l₁.IsLowerBound)
    (hlt : l₂ < l₁) : ∃ v : ℝ, l₂ ≤ InfBound.ofReal v ∧ InfBound.ofReal v < l₁ := by
  rw [InfBound.lt_iff] at hlt
  rcases hlt with hval | ⟨hval, hsign⟩
  · refine ⟨(l₂.val + l₁.val) / 2, ?_, ?_⟩
    · rw [InfBound.le_iff]; left; simp [InfBound.ofReal]; linarith
    · rw [InfBound.lt_iff]; left; simp [InfBound.ofReal]; linarith
  · have hs2 : l₂.sign = .zero := by
      cases hs : l₂.sign with
      | neg => exact absurd hs hl₂
      | zero => rfl
      | pos =>
        cases hs1 : l₁.sign with
        | neg => exact absurd hs1 hl₁
        | zero => rw [hs, hs1] at hsign; exact absurd hsign (by decide)
        | pos => rw [hs, hs1] at hsign; exact absurd hsign (by decide)
    have hs1 : l₁.sign = .pos := by
      cases hs1 : l₁.sign with
      | neg => exact absurd hs1 hl₁
      | zero => rw [hs2, hs1] at hsign; exact absurd hsign (by decide)
      | pos => rfl
    refine ⟨l₂.val, ?_, ?_⟩
    · rw [InfBound.le_iff]; right; exact ⟨rfl, by simp [InfBound.ofReal, hs2]⟩
    · rw [InfBound.lt_iff]; right; exact ⟨hval, by simp [InfBound.ofReal, hs1]⟩

end Papers.arxiv_2303_06676
