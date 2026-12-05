module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.Defs
public import Papers.arxiv_2311_04031.Encodings
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2311_04031.QE.PresburgerQE
import Papers.arxiv_2311_04031.QE.RealQE

/-!
# Monadic Decomposability Definitions and LIA/LRA Characterizations

This module defines quantifier-free LIA, LRA, and LIRA formulas, their encodings and monadic
decomposability predicates (`main.tex:1815-1824`), shared rational-representative and finite-index
machinery, and the finite-index and Ramsey-clique characterizations for LIA and LRA
(`main.tex:1846-1853`; Libkin 2003 Lemma 4):

* `Papers.arxiv_2311_04031.isMonadicDecomposableLIA_iff`
* `Papers.arxiv_2311_04031.not_isMonadicDecomposableLIA_iff`
* `Papers.arxiv_2311_04031.isMonadicDecomposableLRA_iff`
* `Papers.arxiv_2311_04031.not_isMonadicDecomposableLRA_iff`
-/

public section

namespace Papers.arxiv_2311_04031

open Turing.MultiTapeTM

/-! ### Part 1: Input Types, Monadic Atoms, and Coordinate Equivalences -/

/-- A quantifier-free LIA or LRA formula `φ(x_0, …, x_{numVars - 1})`. -/
@[ext]
structure QFLinFormula where
  /-- Number of free variables. -/
  numVars : ℕ
  /-- Quantifier-free body over variables `0 .. numVars - 1`. -/
  body : BoolFormula LinAtom
  deriving DecidableEq, Repr

/-- Semantics of a quantifier-free linear formula over a ring `R` (`ℤ` or `ℝ`). -/
@[expose] def QFLinFormula.Eval (R : Type*) [Ring R] [LT R]
    (φ : QFLinFormula) (x : Fin φ.numVars → R) : Prop :=
  φ.body.eval (LinAtom.eval (extendFin x))

/-- Semantic characterization of `QFLinFormula.Eval`. -/
theorem QFLinFormula.eval_iff (R : Type*) [Ring R] [LT R]
    (φ : QFLinFormula) (x : Fin φ.numVars → R) :
    φ.Eval R x ↔ φ.body.eval (LinAtom.eval (extendFin x)) := Iff.rfl

/-- Polynomial-time-compatible encoding of `QFLinFormula` (`numVars` in unary). -/
@[expose] def encQFLinFormula : QFLinFormula ↪ List Bool :=
  ⟨fun φ => encPair encUnary (encBoolFormula encLinAtom) (φ.numVars, φ.body), by
    intro a b h
    have hp := (encPair encUnary (encBoolFormula encLinAtom)).injective h
    exact QFLinFormula.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

/-- A quantifier-free two-sorted LIRA formula `φ(x_0, …, x_{sorts.length - 1})`. -/
@[ext]
structure QFLIRAFormula where
  /-- Sort mask for free variables (`true` = integer, `false` = real). -/
  sorts : List Bool
  /-- Quantifier-free body over variables `0 .. sorts.length - 1`. -/
  body : BoolFormula LIRAAtom
  deriving DecidableEq, Repr

/-- Semantics of a quantifier-free LIRA formula over `ℝ` or `ℚ`. -/
@[expose] def QFLIRAFormula.Eval (R : Type*) [Ring R] [LinearOrder R] [FloorRing R]
    (φ : QFLIRAFormula) (x : Fin φ.sorts.length → R) : Prop :=
  φ.body.eval (LIRAAtom.eval (extendFin x))

/-- Semantic characterization of `QFLIRAFormula.Eval`. -/
theorem QFLIRAFormula.eval_iff (R : Type*) [Ring R] [LinearOrder R] [FloorRing R]
    (φ : QFLIRAFormula) (x : Fin φ.sorts.length → R) :
    φ.Eval R x ↔ φ.body.eval (LIRAAtom.eval (extendFin x)) := Iff.rfl

/-- Polynomial-time-compatible encoding of `QFLIRAFormula`. -/
@[expose] def encQFLIRAFormula : QFLIRAFormula ↪ List Bool :=
  ⟨fun φ => encPair (encList encBool) (encBoolFormula encLIRAAtom) (φ.sorts, φ.body), by
    intro a b h
    have hp := (encPair (encList encBool) (encBoolFormula encLIRAAtom)).injective h
    exact QFLIRAFormula.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

/-- Domain of a single variable of sort `isInt` (`true` = integer-valued real, `false` = real). -/
abbrev SortDom (isInt : Bool) : Type :=
  { r : ℝ // isInt = true → (⌊r⌋ : ℝ) = r }

/-- A linear expression is *monadic* if all occurring variables coincide (`≤ 1` variable). -/
@[expose] def LinExpr.IsMonadic (e : LinExpr) : Prop :=
  ∃ v : ℕ, ∀ p ∈ e.terms, p.2 = v

/-- Underlying linear expression of a `LinAtom`. -/
@[expose] def LinAtom.expr : LinAtom → LinExpr
  | .lt e => e
  | .eq e => e

@[simp] theorem LinAtom.expr_lt (e : LinExpr) : (LinAtom.lt e).expr = e := rfl
@[simp] theorem LinAtom.expr_eq (e : LinExpr) : (LinAtom.eq e).expr = e := rfl

/-- A `LinAtom` is *monadic* if its expression mentions at most one variable (`main.tex:1816`). -/
@[expose] def LinAtom.IsMonadic (a : LinAtom) : Prop :=
  a.expr.IsMonadic

/-- Underlying linear expression of a `LIAModAtom`. -/
@[expose] def LIAModAtom.expr : LIAModAtom → LinExpr
  | .lt e => e
  | .eq e => e
  | .dvd _ e => e

@[simp] theorem LIAModAtom.expr_lt (e : LinExpr) : (LIAModAtom.lt e).expr = e := rfl
@[simp] theorem LIAModAtom.expr_eq (e : LinExpr) : (LIAModAtom.eq e).expr = e := rfl
@[simp] theorem LIAModAtom.expr_dvd (m : ℕ) (e : LinExpr) : (LIAModAtom.dvd m e).expr = e := rfl

/-- A `LIAModAtom` is *monadic* if its expression mentions at most one variable
(`main.tex:1816`). -/
@[expose] def LIAModAtom.IsMonadic (a : LIAModAtom) : Prop :=
  a.expr.IsMonadic

/-- List of variable indices occurring in a `LIRATerm`. -/
@[expose] def LIRATerm.vars : LIRATerm → List ℕ
  | .const _ => []
  | .var v => [v]
  | .add t₁ t₂ => t₁.vars ++ t₂.vars
  | .neg t => t.vars
  | .floor t => t.vars

@[simp] theorem LIRATerm.vars_const (c : ℤ) : (LIRATerm.const c).vars = [] := rfl
@[simp] theorem LIRATerm.vars_var (v : ℕ) : (LIRATerm.var v).vars = [v] := rfl
@[simp] theorem LIRATerm.vars_add (t₁ t₂ : LIRATerm) :
    (LIRATerm.add t₁ t₂).vars = t₁.vars ++ t₂.vars := rfl
@[simp] theorem LIRATerm.vars_neg (t : LIRATerm) : (LIRATerm.neg t).vars = t.vars := rfl
@[simp] theorem LIRATerm.vars_floor (t : LIRATerm) : (LIRATerm.floor t).vars = t.vars := rfl

/-- Atomic formulas of LIRA enriched with integer-multiple divisibility predicates
`⟨ℝ; ⌊·⌋, +, <, 0, 1, (≡_e)_{e > 0}⟩` (analogous to `LIAModAtom` for LIA). -/
inductive LIRAModAtom where
  /-- Strict inequality `t₁ < t₂`. -/
  | lt (t₁ t₂ : LIRATerm)
  /-- Equality `t₁ = t₂`. -/
  | eq (t₁ t₂ : LIRATerm)
  /-- Divisibility `(modulusPred + 1) ∣ t` (meaning `t = (modulusPred + 1) * k` for `k : ℤ`). -/
  | dvd (modulusPred : ℕ) (t : LIRATerm)
  deriving DecidableEq, Repr

/-- Semantics of a `LIRAModAtom` over `ℝ`. -/
@[expose] def LIRAModAtom.eval (val : ℕ → ℝ) : LIRAModAtom → Prop
  | .lt t₁ t₂ => t₁.eval val < t₂.eval val
  | .eq t₁ t₂ => t₁.eval val = t₂.eval val
  | .dvd m t => ∃ k : ℤ, (((m + 1 : ℕ) : ℤ) * k : ℝ) = t.eval val

@[simp] theorem LIRAModAtom.eval_lt (val : ℕ → ℝ) (t₁ t₂ : LIRATerm) :
    (LIRAModAtom.lt t₁ t₂).eval val ↔ t₁.eval val < t₂.eval val := Iff.rfl
@[simp] theorem LIRAModAtom.eval_eq (val : ℕ → ℝ) (t₁ t₂ : LIRATerm) :
    (LIRAModAtom.eq t₁ t₂).eval val ↔ t₁.eval val = t₂.eval val := Iff.rfl
@[simp] theorem LIRAModAtom.eval_dvd (val : ℕ → ℝ) (m : ℕ) (t : LIRATerm) :
    (LIRAModAtom.dvd m t).eval val ↔ ∃ k : ℤ, (((m + 1 : ℕ) : ℤ) * k : ℝ) = t.eval val := Iff.rfl

/-- List of variable indices occurring in a `LIRAModAtom`. -/
@[expose] def LIRAModAtom.vars : LIRAModAtom → List ℕ
  | .lt t₁ t₂ => t₁.vars ++ t₂.vars
  | .eq t₁ t₂ => t₁.vars ++ t₂.vars
  | .dvd _ t => t.vars

@[simp] theorem LIRAModAtom.vars_lt (t₁ t₂ : LIRATerm) :
    (LIRAModAtom.lt t₁ t₂).vars = t₁.vars ++ t₂.vars := rfl
@[simp] theorem LIRAModAtom.vars_eq (t₁ t₂ : LIRATerm) :
    (LIRAModAtom.eq t₁ t₂).vars = t₁.vars ++ t₂.vars := rfl
@[simp] theorem LIRAModAtom.vars_dvd (m : ℕ) (t : LIRATerm) :
    (LIRAModAtom.dvd m t).vars = t.vars := rfl

/-- A `LIRAModAtom` is *monadic* if it mentions at most one variable (`main.tex:1816`). -/
@[expose] def LIRAModAtom.IsMonadic (a : LIRAModAtom) : Prop :=
  ∃ v : ℕ, ∀ u ∈ a.vars, u = v

/-- Free variable indices of a `FOFormula LIRAAtom`. -/
@[expose] def FOFormula.freeVarsLIRA : FOFormula LIRAAtom → List ℕ
  | .qf φ => φ.atoms.flatMap fun a => match a with
      | .lt t₁ t₂ => t₁.vars ++ t₂.vars
      | .eq t₁ t₂ => t₁.vars ++ t₂.vars
  | .not φ => φ.freeVarsLIRA
  | .and φ ψ => φ.freeVarsLIRA ++ ψ.freeVarsLIRA
  | .or φ ψ => φ.freeVarsLIRA ++ ψ.freeVarsLIRA
  | .ex v φ => φ.freeVarsLIRA.filter (· != v)
  | .all v φ => φ.freeVarsLIRA.filter (· != v)

@[simp] theorem FOFormula.freeVarsLIRA_qf (φ : BoolFormula LIRAAtom) :
    (FOFormula.qf φ).freeVarsLIRA = φ.atoms.flatMap fun a => match a with
      | .lt t₁ t₂ => t₁.vars ++ t₂.vars
      | .eq t₁ t₂ => t₁.vars ++ t₂.vars := rfl
@[simp] theorem FOFormula.freeVarsLIRA_not (φ : FOFormula LIRAAtom) :
    (FOFormula.not φ).freeVarsLIRA = φ.freeVarsLIRA := rfl
@[simp] theorem FOFormula.freeVarsLIRA_and (φ ψ : FOFormula LIRAAtom) :
    (FOFormula.and φ ψ).freeVarsLIRA = φ.freeVarsLIRA ++ ψ.freeVarsLIRA := rfl
@[simp] theorem FOFormula.freeVarsLIRA_or (φ ψ : FOFormula LIRAAtom) :
    (FOFormula.or φ ψ).freeVarsLIRA = φ.freeVarsLIRA ++ ψ.freeVarsLIRA := rfl
@[simp] theorem FOFormula.freeVarsLIRA_ex (v : ℕ) (φ : FOFormula LIRAAtom) :
    (FOFormula.ex v φ).freeVarsLIRA = φ.freeVarsLIRA.filter (· != v) := rfl
@[simp] theorem FOFormula.freeVarsLIRA_all (v : ℕ) (φ : FOFormula LIRAAtom) :
    (FOFormula.all v φ).freeVarsLIRA = φ.freeVarsLIRA.filter (· != v) := rfl

/-- A quantifier-free LIA formula is *monadically decomposable* iff it is equivalent over `ℤ` to a
Boolean combination of monadic Presburger atoms (`⟨ℤ; +, <, 0, 1, (≡_e)_{e > 0}⟩`). -/
@[expose] def IsMonadicDecomposableLIA (φ : QFLinFormula) : Prop :=
  ∃ ψ : BoolFormula LIAModAtom,
    (∀ a ∈ ψ.atoms, a.IsMonadic) ∧
    ∀ x : Fin φ.numVars → ℤ, φ.Eval ℤ x ↔ ψ.eval (LIAModAtom.eval (extendFin x))

/-- A quantifier-free LRA formula is *monadically decomposable* iff it is equivalent over `ℝ` to a
Boolean combination of monadic LRA atoms (`⟨ℝ; +, <, 0, 1⟩`). -/
@[expose] def IsMonadicDecomposableLRA (φ : QFLinFormula) : Prop :=
  ∃ ψ : BoolFormula LinAtom,
    (∀ a ∈ ψ.atoms, a.IsMonadic) ∧
    ∀ x : Fin φ.numVars → ℝ, φ.Eval ℝ x ↔ ψ.eval (LinAtom.eval (extendFin x))

/-- A quantifier-free LIRA formula is *monadically decomposable* iff it is equivalent over
sort-respecting real tuples to a Boolean combination of monadic LIRA atoms
(`⟨ℝ; ⌊·⌋, +, <, 0, 1, (≡_e)_{e > 0}⟩`). -/
@[expose] def IsMonadicDecomposableLIRA (φ : QFLIRAFormula) : Prop :=
  ∃ ψ : BoolFormula LIRAModAtom,
    (∀ a ∈ ψ.atoms, a.IsMonadic) ∧
    ∀ x : Fin φ.sorts.length → ℝ, RespectsSorts φ.sorts x →
      (φ.Eval ℝ x ↔ ψ.eval (LIRAModAtom.eval (extendFin x)))

/-- Equivalent first-order formulation of LIRA monadic decomposability: equivalence to a Boolean
combination of unary (at most one free variable) first-order LIRA formulas
(`⟨ℝ; ⌊·⌋, +, <, 0, 1⟩`). -/
@[expose] def IsUnaryFODecomposableLIRA (φ : QFLIRAFormula) : Prop :=
  ∃ ψ : BoolFormula (FOFormula LIRAAtom),
    (∀ θ ∈ ψ.atoms, ∃ v : ℕ, ∀ u ∈ θ.freeVarsLIRA, u = v) ∧
    ∀ x : Fin φ.sorts.length → ℝ, RespectsSorts φ.sorts x →
      (φ.Eval ℝ x ↔ ψ.eval (fun θ => θ.eval LIRAAtom.eval (extendFin x)))

/-- Coordinate indistinguishability relation `~_{φ, x_i}` for LIA / LRA (`main.tex:1847-1848`). -/
@[expose] def equivAtLin (R : Type*) [Ring R] [LT R]
    (φ : QFLinFormula) (i : Fin φ.numVars) (a b : R) : Prop :=
  ∀ x : Fin φ.numVars → R,
    φ.Eval R (Function.update x i a) ↔ φ.Eval R (Function.update x i b)

/-- Characterization of `equivAtLin`. -/
theorem equivAtLin_iff (R : Type*) [Ring R] [LT R]
    (φ : QFLinFormula) (i : Fin φ.numVars) (a b : R) :
    equivAtLin R φ i a b ↔
      ∀ x : Fin φ.numVars → R,
        φ.Eval R (Function.update x i a) ↔ φ.Eval R (Function.update x i b) := Iff.rfl

/-- `Setoid` induced by `equivAtLin R φ i`. -/
@[expose] def equivAtLinSetoid (R : Type*) [Ring R] [LT R]
    (φ : QFLinFormula) (i : Fin φ.numVars) : Setoid R where
  r := equivAtLin R φ i
  iseqv := ⟨fun _ _ => Iff.rfl, fun h x => (h x).symm, fun h1 h2 x => (h1 x).trans (h2 x)⟩

/-- Coordinate indistinguishability relation `~_{φ, x_i}` for two-sorted LIRA
(`main.tex:1847-1848`). -/
@[expose] def equivAtLIRA (φ : QFLIRAFormula) (i : Fin φ.sorts.length)
    (a b : SortDom φ.sorts[i.val]) : Prop :=
  ∀ x : Fin φ.sorts.length → ℝ, RespectsSorts φ.sorts x →
    (φ.Eval ℝ (Function.update x i a.1) ↔ φ.Eval ℝ (Function.update x i b.1))

/-- Characterization of `equivAtLIRA`. -/
theorem equivAtLIRA_iff (φ : QFLIRAFormula) (i : Fin φ.sorts.length)
    (a b : SortDom φ.sorts[i.val]) :
    equivAtLIRA φ i a b ↔
      ∀ x : Fin φ.sorts.length → ℝ, RespectsSorts φ.sorts x →
        (φ.Eval ℝ (Function.update x i a.1) ↔ φ.Eval ℝ (Function.update x i b.1)) := Iff.rfl

/-- `Setoid` induced by `equivAtLIRA φ i`. -/
@[expose] def equivAtLIRASetoid (φ : QFLIRAFormula) (i : Fin φ.sorts.length) :
    Setoid (SortDom φ.sorts[i.val]) where
  r := equivAtLIRA φ i
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h x hx => (h x hx).symm,
    fun h1 h2 x hx => (h1 x hx).trans (h2 x hx)⟩

/-! ### Part 2: General Equivalence-Class, Congruence, and Finite-Index Helpers -/

/-- A setoid quotient is infinite iff the negation of its equivalence relation has an infinite
clique (`main.tex:1851-1852`). -/
theorem not_finite_quotient_iff_hasInfiniteClique {α : Type*} (s : Setoid α) :
    ¬Finite (Quotient s) ↔ HasInfiniteClique (fun a b : α => ¬s.r a b) := by
  classical
  constructor
  · intro hnot
    have hinf : Infinite (Quotient s) := not_finite_iff_infinite.mp hnot
    let e : ℕ ↪ Quotient s := Infinite.natEmbedding (Quotient s)
    refine ⟨fun n => (e n).out, ?_, fun i j hij hrel => ?_⟩
    · intro i j heq
      have hq : Quotient.mk s (e i).out = Quotient.mk s (e j).out := congrArg (Quotient.mk s) heq
      rw [Quotient.out_eq, Quotient.out_eq] at hq
      exact e.injective hq
    · have hq : Quotient.mk s (e i).out = Quotient.mk s (e j).out := Quotient.sound hrel
      rw [Quotient.out_eq, Quotient.out_eq] at hq
      exact (Nat.ne_of_lt hij) (e.injective hq)
  · rintro ⟨f, _, hcl⟩ hfin
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => Quotient.mk s (f n))
    have hr : s.r (f i) (f j) := Quotient.exact heq
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hcl hlt hr
    · exact hcl hlt (s.symm hr)

private theorem linExpr_eval_congr_var {R : Type*} [Ring R] {e : LinExpr} {v : ℕ}
    (hv : ∀ p ∈ e.terms, p.2 = v) {val₁ val₂ : ℕ → R} (hval : val₁ v = val₂ v) :
    e.eval val₁ = e.eval val₂ := by
  rcases e with ⟨c, terms⟩
  simp only [LinExpr.eval_eq_const_add_sum]
  congr 1
  induction terms with
  | nil => rfl
  | cons p rest ih =>
    have hp : p.2 = v := hv p (by simp)
    have hrest : ∀ q ∈ rest, q.2 = v := fun q hq => hv q (by simp [hq])
    simp only [List.map_cons, List.sum_cons, hp, hval, ih hrest]

/-- Congruence of `LIRATerm.eval` on occurring variables. -/
theorem liraTerm_eval_congr_vars {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    {t : LIRATerm} {val₁ val₂ : ℕ → R} (h : ∀ u ∈ t.vars, val₁ u = val₂ u) :
    t.eval val₁ = t.eval val₂ := by
  induction t with
  | const _ => rfl
  | var v => exact h v (by simp [LIRATerm.vars])
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [LIRATerm.eval_add,       ]
    rw [ih₁ (fun u hu => h u (by simp [LIRATerm.vars, hu])),
      ih₂ (fun u hu => h u (by simp [LIRATerm.vars, hu]))]
  | neg t ih =>
    simp only [LIRATerm.eval_neg,
      ih (fun u hu => h u hu)]
  | floor t ih =>
    simp only [      LIRATerm.eval_floor, ih (fun u hu => h u hu)]

/-- Congruence of `LIRAModAtom.eval` on occurring variables. -/
theorem liraModAtom_eval_congr_vars {a : LIRAModAtom} {val₁ val₂ : ℕ → ℝ}
    (h : ∀ u ∈ a.vars, val₁ u = val₂ u) :
    a.eval val₁ ↔ a.eval val₂ := by
  cases a with
  | lt t₁ t₂ =>
    simp only [LIRAModAtom.eval]
    rw [liraTerm_eval_congr_vars (fun u hu => h u (by simp [LIRAModAtom.vars, hu])),
      liraTerm_eval_congr_vars (fun u hu => h u (by simp [LIRAModAtom.vars, hu]))]
  | eq t₁ t₂ =>
    simp only [LIRAModAtom.eval]
    rw [liraTerm_eval_congr_vars (fun u hu => h u (by simp [LIRAModAtom.vars, hu])),
      liraTerm_eval_congr_vars (fun u hu => h u (by simp [LIRAModAtom.vars, hu]))]
  | dvd m t =>
    simp only [LIRAModAtom.eval]
    rw [liraTerm_eval_congr_vars (fun u hu => h u hu)]

/-- Congruence of `FOFormula.eval LIRAAtom.eval` on free variables. -/
theorem foLIRA_eval_congr_freeVars {θ : FOFormula LIRAAtom} {val₁ val₂ : ℕ → ℝ}
    (h : ∀ u ∈ θ.freeVarsLIRA, val₁ u = val₂ u) :
    θ.eval LIRAAtom.eval val₁ ↔ θ.eval LIRAAtom.eval val₂ := by
  induction θ generalizing val₁ val₂ with
  | qf φ =>
    refine BoolFormula.eval_congr_atoms fun a ha => ?_
    cases a with
    | lt t₁ t₂ =>
      simp only [LIRAAtom.eval_lt]
      rw [liraTerm_eval_congr_vars (fun u hu => h u
          (List.mem_flatMap.mpr ⟨.lt t₁ t₂, ha, by simp [hu]⟩)),
        liraTerm_eval_congr_vars (fun u hu => h u
          (List.mem_flatMap.mpr ⟨.lt t₁ t₂, ha, by simp [hu]⟩))]
    | eq t₁ t₂ =>
      simp only [LIRAAtom.eval_eq]
      rw [liraTerm_eval_congr_vars (fun u hu => h u
          (List.mem_flatMap.mpr ⟨.eq t₁ t₂, ha, by simp [hu]⟩)),
        liraTerm_eval_congr_vars (fun u hu => h u
          (List.mem_flatMap.mpr ⟨.eq t₁ t₂, ha, by simp [hu]⟩))]
  | not φ ih =>
    exact not_congr (ih h)
  | and φ ψ ih₁ ih₂ =>
    exact and_congr (ih₁ fun u hu => h u (by simp [FOFormula.freeVarsLIRA, hu]))
      (ih₂ fun u hu => h u (by simp [FOFormula.freeVarsLIRA, hu]))
  | or φ ψ ih₁ ih₂ =>
    exact or_congr (ih₁ fun u hu => h u (by simp [FOFormula.freeVarsLIRA, hu]))
      (ih₂ fun u hu => h u (by simp [FOFormula.freeVarsLIRA, hu]))
  | ex v φ ih =>
    exact exists_congr fun d => ih fun u hu => by
      by_cases huv : u = v
      · subst huv; simp
      · simp only [Function.update_of_ne huv]
        exact h u (List.mem_filter.mpr ⟨hu, by simp [huv]⟩)
  | all v φ ih =>
    exact forall_congr' fun d => ih fun u hu => by
      by_cases huv : u = v
      · subst huv; simp
      · simp only [Function.update_of_ne huv]
        exact h u (List.mem_filter.mpr ⟨hu, by simp [huv]⟩)

/-- A finite Boolean signature separating equivalence classes implies finiteness of the quotient. -/
theorem finite_quotient_of_fin_sig {α : Type*} {s : Setoid α} {k : ℕ}
    (sig : α → Fin k → Bool) (hinj : ∀ a b, sig a = sig b → s.r a b) :
    Finite (Quotient s) := by
  refine Finite.of_injective (fun q : Quotient s => sig q.out) ?_
  intro q₁ q₂ h
  have hr : s.r q₁.out q₂.out := hinj _ _ h
  have hq : Quotient.mk s q₁.out = Quotient.mk s q₂.out := Quotient.sound hr
  rwa [Quotient.out_eq, Quotient.out_eq] at hq

/-- Updating coordinate `i` by an element of `SortDom sorts[i]` preserves `RespectsSorts`. -/
theorem respectsSorts_update {sorts : List Bool} {x : Fin sorts.length → ℝ}
    (hx : RespectsSorts sorts x) (i : Fin sorts.length) (a : SortDom sorts[i.val]) :
    RespectsSorts sorts (Function.update x i a.1) := by
  intro j hj
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact a.2 hj
  · simp only [Function.update_of_ne hji]; exact hx j hj

private theorem equivAtLin_congr {R : Type*} [Ring R] [LT R] (φ : QFLinFormula)
    {x y : Fin φ.numVars → R} (h : ∀ i, equivAtLin R φ i (x i) (y i)) :
    φ.Eval R x ↔ φ.Eval R y := by
  have hstep : ∀ k ≤ φ.numVars,
      φ.Eval R x ↔ φ.Eval R (fun i : Fin φ.numVars => if i.val < k then y i else x i) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < φ.numVars := by omega
      let i₀ : Fin φ.numVars := ⟨k, hklt⟩
      let m : Fin φ.numVars → R := fun i => if i.val < k then y i else x i
      have h1 : Function.update m i₀ (x i₀) = m := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp [m, i₀]
        · simp [Function.update_of_ne hj]
      have h2 : Function.update m i₀ (y i₀) =
          fun i : Fin φ.numVars => if i.val < k + 1 then y i else x i := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp [i₀]
        · have hne : j.val ≠ k := fun h' => hj (Fin.ext h')
          simp only [Function.update_of_ne hj, m]
          by_cases hlt : j.val < k
          · have hlt' : j.val < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬(j.val < k + 1) := by omega
            simp [hlt, hlt']
      have heq := h i₀ m
      rw [h1, h2] at heq
      exact (ih (by omega)).trans heq
  simpa using hstep φ.numVars (le_refl _)

/-- Coordinatewise `equivAtLIRA` implies equal truth values for `QFLIRAFormula.Eval`. -/
theorem equivAtLIRA_congr (φ : QFLIRAFormula) {x y : Fin φ.sorts.length → ℝ}
    (hx : RespectsSorts φ.sorts x) (hy : RespectsSorts φ.sorts y)
    (h : ∀ i, equivAtLIRA φ i ⟨x i, hx i⟩ ⟨y i, hy i⟩) :
    φ.Eval ℝ x ↔ φ.Eval ℝ y := by
  have hstep : ∀ k ≤ φ.sorts.length,
      φ.Eval ℝ x ↔ φ.Eval ℝ (fun i : Fin φ.sorts.length => if i.val < k then y i else x i) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < φ.sorts.length := by omega
      let i₀ : Fin φ.sorts.length := ⟨k, hklt⟩
      let m : Fin φ.sorts.length → ℝ := fun i => if i.val < k then y i else x i
      have hm : RespectsSorts φ.sorts m := by
        intro j hj
        dsimp only [m]
        split_ifs
        · exact hy j hj
        · exact hx j hj
      have h1 : Function.update m i₀ (x i₀) = m := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp [m, i₀]
        · simp [Function.update_of_ne hj]
      have h2 : Function.update m i₀ (y i₀) =
          fun i : Fin φ.sorts.length => if i.val < k + 1 then y i else x i := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp [i₀]
        · have hne : j.val ≠ k := fun h' => hj (Fin.ext h')
          simp only [Function.update_of_ne hj, m]
          by_cases hlt : j.val < k
          · have hlt' : j.val < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬(j.val < k + 1) := by omega
            simp [hlt, hlt']
      have heq := h i₀ m hm
      rw [h1, h2] at heq
      exact (ih (by omega)).trans heq
  simpa using hstep φ.sorts.length (le_refl _)

/-- Every atom occurring in `BoolFormula.conjList l` occurs in some member of `l`. -/
theorem atoms_conjList_subset {α : Type} (l : List (BoolFormula α)) {a : α}
    (ha : a ∈ (BoolFormula.conjList l).atoms) : ∃ ψ ∈ l, a ∈ ψ.atoms := by
  induction l with
  | nil => simp at ha
  | cons φ rest ih =>
    cases rest with
    | nil => exact ⟨φ, by simp, ha⟩
    | cons ψ rest' =>
      simp only [        BoolFormula.conjList_cons_cons,           BoolFormula.atoms_and,
        List.mem_append] at ha
      rcases ha with h | h
      · exact ⟨φ, by simp, h⟩
      · obtain ⟨χ, hχ, haχ⟩ := ih h
        exact ⟨χ, by simp [hχ], haχ⟩

/-- Every atom occurring in `BoolFormula.disjList l` occurs in some member of `l`. -/
theorem atoms_disjList_subset {α : Type} (l : List (BoolFormula α)) {a : α}
    (ha : a ∈ (BoolFormula.disjList l).atoms) : ∃ ψ ∈ l, a ∈ ψ.atoms := by
  induction l with
  | nil => simp at ha
  | cons φ rest ih =>
    cases rest with
    | nil => exact ⟨φ, by simp, ha⟩
    | cons ψ rest' =>
      simp only [        BoolFormula.disjList_cons_cons,           BoolFormula.atoms_or,
            List.mem_append] at ha
      rcases ha with h | h
      · exact ⟨φ, by simp, h⟩
      · obtain ⟨χ, hχ, haχ⟩ := ih h
        exact ⟨χ, by simp [hχ], haχ⟩

/-! ### Part 3: Binary Linear Formula Evaluation & Rational Representative Lemma -/

/-- Two-variable valuation assigning `x` to variable `0`, `y` to variable `1`, and `0` elsewhere. -/
@[expose] def evalTwo {R : Type*} [Zero R] (x y : R) : ℕ → R :=
  fun k => if k = 0 then x else if k = 1 then y else 0

@[simp] theorem evalTwo_zero {R : Type*} [Zero R] (x y : R) : evalTwo x y 0 = x := rfl
@[simp] theorem evalTwo_one {R : Type*} [Zero R] (x y : R) : evalTwo x y 1 = y := rfl
@[simp] theorem evalTwo_of_ge {R : Type*} [Zero R] (x y : R) {k : ℕ} (h : 2 ≤ k) :
    evalTwo x y k = 0 := by
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  simp [evalTwo, h0, h1]

/-- Evaluation of a `LinExpr` at `evalTwo x y` depends only on `const`, `coeff 0`, and `coeff 1`. -/
theorem linExpr_eval_evalTwo {R : Type*} [CommRing R] (e : LinExpr) (x y : R) :
    e.eval (evalTwo x y) = (e.const : R) + (e.coeff 0 : R) * x + (e.coeff 1 : R) * y := by
  rcases e with ⟨c, terms⟩
  simp only [LinExpr.eval_eq_const_add_sum, LinExpr.coeff_eq_sum_filter]
  suffices h : (terms.map fun p => (p.1 : R) * evalTwo x y p.2).sum =
      (((terms.filter fun p => p.2 == 0).map Prod.fst).sum : ℤ) * x +
      (((terms.filter fun p => p.2 == 1).map Prod.fst).sum : ℤ) * y by
    rw [h]; ring
  induction terms with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨a, v⟩
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    by_cases hv0 : v = 0
    · subst hv0; simp [evalTwo]; ring
    · by_cases hv1 : v = 1
      · subst hv1; simp [evalTwo]; ring
      · have hb0 : (v == 0) = false := beq_false_of_ne hv0
        have hb1 : (v == 1) = false := beq_false_of_ne hv1
        simp [evalTwo, hv0, hv1, hb0, hb1]

private theorem linExpr_shift_evalTwo {R : Type*} [CommRing R] (e : LinExpr) (s : ℤ) (x y : R) :
    (⟨e.const - e.coeff 0 * s - e.coeff 1 * s,
      [(e.coeff 0, 0), (e.coeff 1, 1)]⟩ : LinExpr).eval (evalTwo x y) =
      e.eval (evalTwo (x - (s : R)) (y - (s : R))) := by
  rw [linExpr_eval_evalTwo e (x - (s : R)) (y - (s : R))]
  simp only [LinExpr.eval_eq_const_add_sum, evalTwo, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil,
    add_zero, ↓reduceIte, Nat.one_ne_zero]
  push_cast; ring

/-- Shift both arguments `(x, y)` of a binary `LinAtom` by an integer offset `-s`. -/
@[expose] def shiftBinLinAtom (s : ℤ) : LinAtom → LinAtom
  | .lt e => .lt ⟨e.const - e.coeff 0 * s - e.coeff 1 * s, [(e.coeff 0, 0), (e.coeff 1, 1)]⟩
  | .eq e => .eq ⟨e.const - e.coeff 0 * s - e.coeff 1 * s, [(e.coeff 0, 0), (e.coeff 1, 1)]⟩

/-- Semantics of `shiftBinLinAtom`. -/
theorem eval_shiftBinLinAtom {R : Type*} [CommRing R] [LT R] (s : ℤ) (a : LinAtom) (x y : R) :
    (shiftBinLinAtom s a).eval (evalTwo x y) ↔ a.eval (evalTwo (x - (s : R)) (y - (s : R))) := by
  cases a with
  | lt e => simp only [shiftBinLinAtom, LinAtom.eval_lt, linExpr_shift_evalTwo]
  | eq e => simp only [shiftBinLinAtom, LinAtom.eval_eq, linExpr_shift_evalTwo]

private theorem irrational_lin_zero {a : ℝ} (hirr : ∀ q : ℚ, (q : ℝ) ≠ a)
    {c p q : ℤ} (h : (c : ℝ) + ((p : ℝ) + (q : ℝ)) * a = 0) :
    p + q = 0 ∧ c = 0 := by
  by_cases hpq : p + q = 0
  · refine ⟨hpq, ?_⟩
    have h0 : (p : ℝ) + (q : ℝ) = 0 := by exact_mod_cast hpq
    rw [h0, zero_mul, add_zero] at h
    exact_mod_cast h
  · exfalso
    have hne : (p : ℝ) + (q : ℝ) ≠ 0 := by exact_mod_cast hpq
    let r : ℚ := (-c : ℚ) / ((p + q : ℤ) : ℚ)
    have hrat : (r : ℝ) = a := by
      simp only [r]
      push_cast
      rw [div_eq_iff hne]
      linarith
    exact hirr r hrat

private theorem exists_delta_linExpr_const_sign {a : ℝ} (hirr : ∀ q : ℚ, (q : ℝ) ≠ a)
    (e : LinExpr) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x₁ y₁ x₂ y₂ : ℝ,
        |x₁ - a| < δ → |y₁ - a| < δ → x₁ < y₁ →
        |x₂ - a| < δ → |y₂ - a| < δ → x₂ < y₂ →
        (e.eval (evalTwo x₁ y₁) < 0 ↔ e.eval (evalTwo x₂ y₂) < 0) ∧
        (e.eval (evalTwo x₁ y₁) = 0 ↔ e.eval (evalTwo x₂ y₂) = 0) := by
  set c : ℤ := e.const
  set p : ℤ := e.coeff 0
  set q : ℤ := e.coeff 1
  set v₀ : ℝ := (c : ℝ) + ((p : ℝ) + (q : ℝ)) * a
  by_cases hv : v₀ = 0
  · obtain ⟨hpq, hc⟩ := irrational_lin_zero hirr hv
    refine ⟨1, zero_lt_one, fun x₁ y₁ x₂ y₂ _ _ hlt₁ _ _ hlt₂ => ?_⟩
    have hq_eq : (q : ℝ) = -(p : ℝ) := by
      have : (p : ℝ) + (q : ℝ) = 0 := by exact_mod_cast hpq
      linarith
    have hc_eq : (c : ℝ) = 0 := by exact_mod_cast hc
    have he1 : e.eval (evalTwo x₁ y₁) = (p : ℝ) * (x₁ - y₁) := by
      rw [linExpr_eval_evalTwo]; dsimp only [c, p, q] at hc_eq hq_eq; rw [hc_eq, hq_eq]; ring
    have he2 : e.eval (evalTwo x₂ y₂) = (p : ℝ) * (x₂ - y₂) := by
      rw [linExpr_eval_evalTwo]; dsimp only [c, p, q] at hc_eq hq_eq; rw [hc_eq, hq_eq]; ring
    rw [he1, he2]
    have hd1 : x₁ - y₁ < 0 := sub_neg.mpr hlt₁
    have hd2 : x₂ - y₂ < 0 := sub_neg.mpr hlt₂
    constructor
    · constructor <;> intro h <;> nlinarith
    · constructor <;> intro h <;> nlinarith
  · set M : ℝ := |(p : ℝ)| + |(q : ℝ)| + 1
    have hM : 0 < M := by positivity
    have hδ : 0 < |v₀| / M := div_pos (abs_pos.mpr hv) hM
    refine ⟨|v₀| / M, hδ, fun x₁ y₁ x₂ y₂ hx₁ hy₁ _ hx₂ hy₂ _ => ?_⟩
    have hbound : ∀ x y : ℝ, |x - a| < |v₀| / M → |y - a| < |v₀| / M →
        |e.eval (evalTwo x y) - v₀| < |v₀| := by
      intro x y hx hy
      have hdiff : e.eval (evalTwo x y) - v₀ = (p : ℝ) * (x - a) + (q : ℝ) * (y - a) := by
        rw [linExpr_eval_evalTwo]; dsimp only [v₀, c, p, q]; ring
      rw [hdiff]
      have h1 : |(p : ℝ) * (x - a) + (q : ℝ) * (y - a)| ≤
          |(p : ℝ)| * |x - a| + |(q : ℝ)| * |y - a| := by
        calc |(p : ℝ) * (x - a) + (q : ℝ) * (y - a)|
            ≤ |(p : ℝ) * (x - a)| + |(q : ℝ) * (y - a)| := abs_add_le _ _
          _ = |(p : ℝ)| * |x - a| + |(q : ℝ)| * |y - a| := by rw [abs_mul, abs_mul]
      have h2 : |(p : ℝ)| * |x - a| ≤ |(p : ℝ)| * (|v₀| / M) :=
        mul_le_mul_of_nonneg_left (le_of_lt hx) (abs_nonneg _)
      have h3 : |(q : ℝ)| * |y - a| ≤ |(q : ℝ)| * (|v₀| / M) :=
        mul_le_mul_of_nonneg_left (le_of_lt hy) (abs_nonneg _)
      have h4 : (|(p : ℝ)| + |(q : ℝ)|) * (|v₀| / M) < M * (|v₀| / M) := by
        apply mul_lt_mul_of_pos_right _ hδ
        dsimp only [M]; linarith
      have h5 : M * (|v₀| / M) = |v₀| := mul_div_cancel₀ _ (ne_of_gt hM)
      linarith
    have hb1 := hbound x₁ y₁ hx₁ hy₁
    have hb2 := hbound x₂ y₂ hx₂ hy₂
    rw [abs_lt] at hb1 hb2
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · have habs : |v₀| = -v₀ := abs_of_neg hneg
      rw [habs] at hb1 hb2
      constructor <;> constructor <;> intro h <;> linarith
    · have habs : |v₀| = v₀ := abs_of_pos hpos
      rw [habs] at hb1 hb2
      constructor <;> constructor <;> intro h <;> linarith

private theorem exists_delta_boolFormula_const {a : ℝ} (hirr : ∀ q : ℚ, (q : ℝ) ≠ a)
    (ψ : BoolFormula LinAtom) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x₁ y₁ x₂ y₂ : ℝ,
        |x₁ - a| < δ → |y₁ - a| < δ → x₁ < y₁ →
        |x₂ - a| < δ → |y₂ - a| < δ → x₂ < y₂ →
        (ψ.eval (LinAtom.eval (evalTwo x₁ y₁)) ↔ ψ.eval (LinAtom.eval (evalTwo x₂ y₂))) := by
  induction ψ with
  | atom at' =>
    cases at' with
    | lt e =>
      obtain ⟨δ, hδ, h⟩ := exists_delta_linExpr_const_sign hirr e
      exact ⟨δ, hδ, fun x₁ y₁ x₂ y₂ hx₁ hy₁ h1 hx₂ hy₂ h2 =>
        (h x₁ y₁ x₂ y₂ hx₁ hy₁ h1 hx₂ hy₂ h2).1⟩
    | eq e =>
      obtain ⟨δ, hδ, h⟩ := exists_delta_linExpr_const_sign hirr e
      exact ⟨δ, hδ, fun x₁ y₁ x₂ y₂ hx₁ hy₁ h1 hx₂ hy₂ h2 =>
        (h x₁ y₁ x₂ y₂ hx₁ hy₁ h1 hx₂ hy₂ h2).2⟩
  | tt => exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | ff => exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | not φ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    exact ⟨δ, hδ, fun x₁ y₁ x₂ y₂ hx₁ hy₁ h1 hx₂ hy₂ h2 =>
      not_congr (h x₁ y₁ x₂ y₂ hx₁ hy₁ h1 hx₂ hy₂ h2)⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih₁
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih₂
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x₁ y₁ x₂ y₂ hx₁ hy₁ h1 hx₂ hy₂ h2 =>
      and_congr (h₁ _ _ _ _ (lt_of_lt_of_le hx₁ (min_le_left _ _))
          (lt_of_lt_of_le hy₁ (min_le_left _ _)) h1
          (lt_of_lt_of_le hx₂ (min_le_left _ _))
          (lt_of_lt_of_le hy₂ (min_le_left _ _)) h2)
        (h₂ _ _ _ _ (lt_of_lt_of_le hx₁ (min_le_right _ _))
          (lt_of_lt_of_le hy₁ (min_le_right _ _)) h1
          (lt_of_lt_of_le hx₂ (min_le_right _ _))
          (lt_of_lt_of_le hy₂ (min_le_right _ _)) h2)⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih₁
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih₂
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x₁ y₁ x₂ y₂ hx₁ hy₁ h1 hx₂ hy₂ h2 =>
      or_congr (h₁ _ _ _ _ (lt_of_lt_of_le hx₁ (min_le_left _ _))
          (lt_of_lt_of_le hy₁ (min_le_left _ _)) h1
          (lt_of_lt_of_le hx₂ (min_le_left _ _))
          (lt_of_lt_of_le hy₂ (min_le_left _ _)) h2)
        (h₂ _ _ _ _ (lt_of_lt_of_le hx₁ (min_le_right _ _))
          (lt_of_lt_of_le hy₁ (min_le_right _ _)) h1
          (lt_of_lt_of_le hx₂ (min_le_right _ _))
          (lt_of_lt_of_le hy₂ (min_le_right _ _)) h2)⟩

/-- Shared rational-representative lemma for both LRA and LIRA: if an equivalence relation `s` on
`ℝ` has finite quotient and coincides locally near an irrational point `a` with a quantifier-free
binary `BoolFormula LinAtom`, then `[a]` contains a rational representative. -/
theorem exists_rat_equiv_of_local_qf_lin (s : Setoid ℝ) (hfin : Finite (Quotient s))
    (a : ℝ) (hirr : ∀ q : ℚ, (q : ℝ) ≠ a)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (ψ : BoolFormula LinAtom)
    (hloc : ∀ x y : ℝ, |x - a| < δ₀ → |y - a| < δ₀ →
      (s.r x y ↔ ψ.eval (LinAtom.eval (evalTwo x y)))) :
    ∃ q : ℚ, s.r a (q : ℝ) := by
  obtain ⟨δ₁, hδ₁, hconst⟩ := exists_delta_boolFormula_const hirr ψ
  set δ : ℝ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  obtain ⟨q, haq, hqδ⟩ := exists_rat_btwn (show a < a + δ by linarith)
  by_cases hrel : s.r a (q : ℝ)
  · exact ⟨q, hrel⟩
  · exfalso
    let seq : ℕ → ℝ := fun n => a + δ * (1 - 1 / ((n : ℝ) + 2))
    have hseq_mem : ∀ n : ℕ, |seq n - a| < δ := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hn
      have h2 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one hn]; linarith
      have hsub : seq n - a = δ * (1 - 1 / ((n : ℝ) + 2)) := by dsimp [seq]; ring
      rw [hsub, abs_of_pos (mul_pos hδ (by linarith))]
      nlinarith
    have hseq_mono : ∀ ⦃m n : ℕ⦄, m < n → seq m < seq n := by
      intro m n hmn
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hlt : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast (by omega : m + 2 < n + 2)
      have hdiv : 1 / ((n : ℝ) + 2) < 1 / ((m : ℝ) + 2) :=
        div_lt_div_of_pos_left zero_lt_one hm hlt
      dsimp only [seq]; nlinarith
    have hnot_fin : ¬Finite (Quotient s) := by
      rw [not_finite_quotient_iff_hasInfiniteClique]
      refine ⟨seq, ?_, fun m n hmn => ?_⟩
      · intro m n heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact (ne_of_lt (hseq_mono h)) heq
        · exact (ne_of_gt (hseq_mono h)) heq
      · have ha0 : |a - a| < δ := by simpa using hδ
        have hq0 : |(q : ℝ) - a| < δ := by
          rw [abs_of_pos (by linarith)]; linarith
        have h1 := hloc a (q : ℝ) (lt_of_lt_of_le ha0 (min_le_left _ _))
          (lt_of_lt_of_le hq0 (min_le_left _ _))
        have h2 := hloc (seq m) (seq n) (lt_of_lt_of_le (hseq_mem m) (min_le_left _ _))
          (lt_of_lt_of_le (hseq_mem n) (min_le_left _ _))
        have h3 := hconst a (q : ℝ) (seq m) (seq n)
          (lt_of_lt_of_le ha0 (min_le_right _ _))
          (lt_of_lt_of_le hq0 (min_le_right _ _)) haq
          (lt_of_lt_of_le (hseq_mem m) (min_le_right _ _))
          (lt_of_lt_of_le (hseq_mem n) (min_le_right _ _)) (hseq_mono hmn)
        intro hsr
        exact hrel (h1.mpr (h3.mpr (h2.mp hsr)))
    exact hnot_fin hfin

/-! ### Part 4: Iterated Existential Quantifier Elimination Helpers -/

/-- Iterated Cooper quantifier elimination over variables `start, …, start + n - 1`. -/
def elimExistsBlockLIA (start : ℕ) : ℕ → BoolFormula LIAModAtom → BoolFormula LIAModAtom
  | 0, φ => φ
  | k + 1, φ => PresburgerQE.elimExistsQF (start + k) (elimExistsBlockLIA start k φ)

/-- Semantics of `elimExistsBlockLIA`. -/
theorem eval_elimExistsBlockLIA_iff (start n : ℕ) (φ : BoolFormula LIAModAtom)
    (base : ℕ → ℤ) :
    (elimExistsBlockLIA start n φ).eval (LIAModAtom.eval base) ↔
      ∃ w : Fin n → ℤ, φ.eval (LIAModAtom.eval
        (fun v => if h : start ≤ v ∧ v < start + n then w ⟨v - start, by omega⟩ else base v)) := by
  induction n generalizing base with
  | zero =>
    simp only [elimExistsBlockLIA]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      convert h using 2
      funext v
      simp
    · rintro ⟨_, h⟩
      convert h using 2
      funext v
      simp
  | succ k ih =>
    simp only [elimExistsBlockLIA, PresburgerQE.eval_elimExistsQF_iff, ih]
    constructor
    · rintro ⟨d, w, hw⟩
      refine ⟨fun j => if h : j.val < k then w ⟨j.val, h⟩ else d, ?_⟩
      convert hw using 2
      funext v
      by_cases hv1 : start ≤ v ∧ v < start + k
      · have hv2 : start ≤ v ∧ v < start + (k + 1) := by omega
        have hlt : v - start < k := by omega
        simp [hv1, hv2, hlt]
      · by_cases hv2 : v = start + k
        · subst hv2
          have h1 : start ≤ start + k ∧ start + k < start + (k + 1) := by omega
          simp [h1]
        · have h1 : ¬(start ≤ v ∧ v < start + (k + 1)) := by omega
          simp [hv1, h1, Function.update_of_ne hv2]
    · rintro ⟨w, hw⟩
      refine ⟨w ⟨k, Nat.lt_succ_self k⟩, fun j => w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
      convert hw using 2
      funext v
      by_cases hv1 : start ≤ v ∧ v < start + k
      · have hv2 : start ≤ v ∧ v < start + (k + 1) := by omega
        simp [hv1, hv2]
      · by_cases hv2 : v = start + k
        · subst hv2
          have h1 : start ≤ start + k ∧ start + k < start + (k + 1) := by omega
          simp [h1]
        · have h1 : ¬(start ≤ v ∧ v < start + (k + 1)) := by omega
          simp [hv1, h1, Function.update_of_ne hv2]

/-- Iterated Fourier–Motzkin quantifier elimination over variables `start, …, start + n - 1`. -/
def elimExistsBlockLRA (start : ℕ) : ℕ → BoolFormula LinAtom → BoolFormula LinAtom
  | 0, φ => φ
  | k + 1, φ => RealQE.elimExistsQF (start + k) (elimExistsBlockLRA start k φ)

/-- Semantics of `elimExistsBlockLRA`. -/
theorem eval_elimExistsBlockLRA_iff (start n : ℕ) (φ : BoolFormula LinAtom)
    (base : ℕ → ℝ) :
    (elimExistsBlockLRA start n φ).eval (LinAtom.eval base) ↔
      ∃ w : Fin n → ℝ, φ.eval (LinAtom.eval
        (fun v => if h : start ≤ v ∧ v < start + n then w ⟨v - start, by omega⟩ else base v)) := by
  induction n generalizing base with
  | zero =>
    simp only [elimExistsBlockLRA]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      convert h using 2
      funext v
      simp
    · rintro ⟨_, h⟩
      convert h using 2
      funext v
      simp
  | succ k ih =>
    simp only [elimExistsBlockLRA, RealQE.eval_elimExistsQF_iff, ih]
    constructor
    · rintro ⟨d, w, hw⟩
      refine ⟨fun j => if h : j.val < k then w ⟨j.val, h⟩ else d, ?_⟩
      convert hw using 2
      funext v
      by_cases hv1 : start ≤ v ∧ v < start + k
      · have hv2 : start ≤ v ∧ v < start + (k + 1) := by omega
        have hlt : v - start < k := by omega
        simp [hv1, hv2, hlt]
      · by_cases hv2 : v = start + k
        · subst hv2
          have h1 : start ≤ start + k ∧ start + k < start + (k + 1) := by omega
          simp [h1]
        · have h1 : ¬(start ≤ v ∧ v < start + (k + 1)) := by omega
          simp [hv1, h1, Function.update_of_ne hv2]
    · rintro ⟨w, hw⟩
      refine ⟨w ⟨k, Nat.lt_succ_self k⟩, fun j => w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
      convert hw using 2
      funext v
      by_cases hv1 : start ≤ v ∧ v < start + k
      · have hv2 : start ≤ v ∧ v < start + (k + 1) := by omega
        simp [hv1, hv2]
      · by_cases hv2 : v = start + k
        · subst hv2
          have h1 : start ≤ start + k ∧ start + k < start + (k + 1) := by omega
          simp [h1]
        · have h1 : ¬(start ≤ v ∧ v < start + (k + 1)) := by omega
          simp [hv1, h1, Function.update_of_ne hv2]

/-- Coordinate renaming placing coordinate `iVal` at `slot ∈ {0, 1}`, remaining coordinates `v < n`
at `2 + v`, and out-of-range variables at the dummy slot `2 + n`. -/
@[expose] def coordRen (n iVal slot : ℕ) (v : ℕ) : ℕ :=
  if v = iVal then slot else if v < n then 2 + v else 2 + n

/-- Explicit branch formula for `coordRen`. -/
theorem coordRen_eq (n iVal slot v : ℕ) :
    coordRen n iVal slot v = if v = iVal then slot else if v < n then 2 + v else 2 + n := rfl

/-- Semantics of `coordRen`. -/
theorem eval_coordRen_eq {R : Type*} [Zero R] {n : ℕ} (i : Fin n) (a b : R)
    (w : Fin n → R) (slot : ℕ) (hslot : slot = 0 ∨ slot = 1) :
    ((fun v => if h : 2 ≤ v ∧ v < 2 + n then w ⟨v - 2, by omega⟩ else evalTwo a b v) ∘
      coordRen n i.val slot) =
      extendFin (Function.update w i (if slot = 0 then a else b)) := by
  funext v
  simp only [Function.comp_def, coordRen]
  by_cases hvi : v = i.val
  · subst hvi
    have hlt : i.val < n := i.isLt
    rcases hslot with rfl | rfl
    · simp [evalTwo, hlt]
    · simp [evalTwo, hlt]
  · by_cases hvn : v < n
    · have h1 : 2 ≤ 2 + v ∧ 2 + v < 2 + n := by omega
      have hne : (⟨v, hvn⟩ : Fin n) ≠ i := fun h => hvi (congrArg Fin.val h)
      rw [extendFin_of_lt _ hvn, Function.update_of_ne hne]
      simp only [hvi, ↓reduceIte, hvn, h1]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · have h3 : ¬(2 + n = 1) := by omega
      rw [extendFin_of_ge _ (Nat.not_lt.mp hvn)]
      simp [hvi, hvn, evalTwo, h3]

/-! ### Part 5: Finite-Index Characterization for LIA (`main.tex:1851`) -/

private def substTwoIntExpr (vTarget : ℕ) (c : ℤ) (e : LinExpr) : LinExpr :=
  ⟨e.const + e.coeff 1 * c, [(e.coeff 0, vTarget)]⟩

private theorem substTwoIntExpr_isMonadic (vTarget : ℕ) (c : ℤ) (e : LinExpr) :
    (substTwoIntExpr vTarget c e).IsMonadic :=
  ⟨vTarget, fun p hp => by simp only [substTwoIntExpr, List.mem_singleton] at hp; rw [hp]⟩

private theorem eval_substTwoIntExpr (vTarget : ℕ) (c : ℤ) (e : LinExpr) (val : ℕ → ℤ) :
    (substTwoIntExpr vTarget c e).eval val = e.eval (evalTwo (val vTarget) c) := by
  rw [linExpr_eval_evalTwo]
  simp only [substTwoIntExpr, LinExpr.eval_eq_const_add_sum, List.map_singleton, List.sum_singleton,
    Int.cast_id]
  ring

private def substTwoIntAtom (vTarget : ℕ) (c : ℤ) : LIAModAtom → LIAModAtom
  | .lt e => .lt (substTwoIntExpr vTarget c e)
  | .eq e => .eq (substTwoIntExpr vTarget c e)
  | .dvd m e => .dvd m (substTwoIntExpr vTarget c e)

private theorem substTwoIntAtom_isMonadic (vTarget : ℕ) (c : ℤ) (a : LIAModAtom) :
    (substTwoIntAtom vTarget c a).IsMonadic := by
  cases a <;> exact substTwoIntExpr_isMonadic vTarget c _

private theorem eval_substTwoIntAtom (vTarget : ℕ) (c : ℤ) (a : LIAModAtom) (val : ℕ → ℤ) :
    (substTwoIntAtom vTarget c a).eval val ↔ a.eval (evalTwo (val vTarget) c) := by
  cases a <;> simp [substTwoIntAtom, eval_substTwoIntExpr]

private theorem exists_monadic_class_lia (φ : QFLinFormula) (i : Fin φ.numVars) (c : ℤ) :
    ∃ χ : BoolFormula LIAModAtom,
      (∀ a ∈ χ.atoms, a.IsMonadic) ∧
      ∀ x : Fin φ.numVars → ℤ,
        χ.eval (LIAModAtom.eval (extendFin x)) ↔ equivAtLin ℤ φ i (x i) c := by
  let δBody : BoolFormula LIAModAtom :=
    (BoolFormula.not (.iff (φ.body.map (LinAtom.rename (coordRen φ.numVars i.val 0)))
                           (φ.body.map (LinAtom.rename (coordRen φ.numVars i.val 1))))).map
      LIAModAtom.ofLinAtom
  let eqBin : BoolFormula LIAModAtom := .not (elimExistsBlockLIA 2 φ.numVars δBody)
  have heqBin : ∀ a b : ℤ, eqBin.eval (LIAModAtom.eval (evalTwo a b)) ↔ equivAtLin ℤ φ i a b := by
    intro a b
    simp only [eqBin,       BoolFormula.eval_not, eval_elimExistsBlockLIA_iff,
        not_exists]
    refine forall_congr' fun w => ?_
    simp only [δBody, BoolFormula.eval_map,       BoolFormula.eval_not,
      BoolFormula.eval_iff,
      not_not, QFLinFormula.Eval]
    have hc : ∀ (slot : ℕ), slot = 0 ∨ slot = 1 →
        ((LIAModAtom.eval (fun v => if h : 2 ≤ v ∧ v < 2 + φ.numVars then w ⟨v - 2, by omega⟩
          else evalTwo a b v) ∘ LIAModAtom.ofLinAtom) ∘
          LinAtom.rename (coordRen φ.numVars i.val slot)) =
          LinAtom.eval (extendFin (Function.update w i (if slot = 0 then a else b))) := by
      intro slot hslot
      funext at'
      simp only [Function.comp_def, LIAModAtom.eval_ofLinAtom, LinAtom.eval_rename]
      change at'.eval (((fun v => if h : 2 ≤ v ∧ v < 2 + φ.numVars then w ⟨v - 2, by omega⟩
        else evalTwo a b v) ∘ coordRen φ.numVars i.val slot)) = _
      rw [eval_coordRen_eq i a b w slot hslot]
    rw [hc 0 (Or.inl rfl), hc 1 (Or.inr rfl)]
    simp
  refine ⟨eqBin.map (substTwoIntAtom i.val c), ?_, fun x => ?_⟩
  · intro a ha
    have hmap : ∀ (f : LIAModAtom → LIAModAtom) (ψ : BoolFormula LIAModAtom),
        ∀ a ∈ (ψ.map f).atoms, ∃ b ∈ ψ.atoms, f b = a := by
      intro f ψ
      induction ψ with
      | atom b => intro a ha; simp only [BoolFormula.map_atom,           BoolFormula.atoms_atom,
        List.mem_singleton] at ha; exact ⟨b, by simp, ha.symm⟩
      | tt => intro a ha; simp at ha
      | ff => intro a ha; simp at ha
      | not ψ ih => exact ih
      | and ψ₁ ψ₂ ih₁ ih₂ =>
        intro a ha
        simp only [          BoolFormula.map_and,               BoolFormula.atoms_and,
          List.mem_append] at ha
        rcases ha with h | h
        · obtain ⟨b, hb, rfl⟩ := ih₁ a h; exact ⟨b, by simp [hb], rfl⟩
        · obtain ⟨b, hb, rfl⟩ := ih₂ a h; exact ⟨b, by simp [hb], rfl⟩
      | or ψ₁ ψ₂ ih₁ ih₂ =>
        intro a ha
        simp only [          BoolFormula.map_or,               BoolFormula.atoms_or,
                List.mem_append] at ha
        rcases ha with h | h
        · obtain ⟨b, hb, rfl⟩ := ih₁ a h; exact ⟨b, by simp [hb], rfl⟩
        · obtain ⟨b, hb, rfl⟩ := ih₂ a h; exact ⟨b, by simp [hb], rfl⟩
    obtain ⟨b, _, rfl⟩ := hmap _ _ a ha
    exact substTwoIntAtom_isMonadic i.val c b
  · rw [BoolFormula.eval_map]
    have hcongr : eqBin.eval (LIAModAtom.eval (extendFin x) ∘ substTwoIntAtom i.val c) ↔
        eqBin.eval (LIAModAtom.eval (evalTwo (x i) c)) := by
      refine BoolFormula.eval_congr_atoms fun a _ => ?_
      simp only [Function.comp_def, eval_substTwoIntAtom, extendFin_of_lt x i.isLt]
    exact hcongr.trans (heqBin (x i) c)

/-- **Finite-Index Characterization for LIA** (`main.tex:1851`; Libkin 2003 Lemma 4):
a quantifier-free Presburger formula `φ` is monadically decomposable iff each coordinate equivalence
`~_{φ, x_i}` has finitely many equivalence classes. -/
theorem isMonadicDecomposableLIA_iff (φ : QFLinFormula) :
    IsMonadicDecomposableLIA φ ↔
      ∀ i : Fin φ.numVars, Finite (Quotient (equivAtLinSetoid ℤ φ i)) := by
  classical
  constructor
  · rintro ⟨ψ, hmon, hequiv⟩ i
    let sig : ℤ → Fin ψ.atoms.length → Bool := fun a k =>
      decide ((ψ.atoms[k.val]).eval (Function.update (fun _ => (0 : ℤ)) i.val a))
    refine finite_quotient_of_fin_sig sig fun a b hsig x => ?_
    rw [hequiv, hequiv]
    refine BoolFormula.eval_congr_atoms fun atom hatom => ?_
    obtain ⟨v, hv⟩ := hmon atom hatom
    have hcongr_val : ∀ (val₁ val₂ : ℕ → ℤ), val₁ v = val₂ v →
        (atom.eval val₁ ↔ atom.eval val₂) := by
      intro val₁ val₂ hvv
      cases atom with
      | lt e =>
        simp only [LIAModAtom.eval_lt]
        rw [linExpr_eval_congr_var (by simpa [LIAModAtom.expr] using hv) hvv]
      | eq e =>
        simp only [LIAModAtom.eval_eq]
        rw [linExpr_eval_congr_var (by simpa [LIAModAtom.expr] using hv) hvv]
      | dvd m e =>
        simp only [LIAModAtom.eval_dvd]
        rw [linExpr_eval_congr_var (by simpa [LIAModAtom.expr] using hv) hvv]
    by_cases hvi : v = i.val
    · subst hvi
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hatom
      have hkf : sig a ⟨k, hk⟩ = sig b ⟨k, hk⟩ := congrFun hsig ⟨k, hk⟩
      simp only [sig, decide_eq_decide] at hkf
      have ha1 : extendFin (Function.update x i a) i.val =
          Function.update (fun _ => (0 : ℤ)) i.val a i.val := by
        simp
      have hb1 : extendFin (Function.update x i b) i.val =
          Function.update (fun _ => (0 : ℤ)) i.val b i.val := by
        simp
      exact (hcongr_val _ _ ha1).trans (hkf.trans (hcongr_val _ _ hb1).symm)
    · apply hcongr_val
      by_cases hvn : v < φ.numVars
      · have hne : (⟨v, hvn⟩ : Fin φ.numVars) ≠ i := fun h => hvi (congrArg Fin.val h)
        simp [extendFin_of_lt _ hvn, Function.update_of_ne hne]
      · simp [extendFin_of_ge _ (not_lt.mp hvn)]
  · intro hfin
    have : ∀ i : Fin φ.numVars, Finite (Quotient (equivAtLinSetoid ℤ φ i)) := hfin
    let Tuple := ∀ i : Fin φ.numVars, Quotient (equivAtLinSetoid ℤ φ i)
    let _instFT : Fintype Tuple := Fintype.ofFinite Tuple
    let classF : ∀ i : Fin φ.numVars, Quotient (equivAtLinSetoid ℤ φ i) →
        BoolFormula LIAModAtom :=
      fun i c => Classical.choose (exists_monadic_class_lia φ i c.out)
    have hclassSpec : ∀ i c, (∀ a ∈ (classF i c).atoms, a.IsMonadic) ∧
        ∀ x : Fin φ.numVars → ℤ, (classF i c).eval (LIAModAtom.eval (extendFin x)) ↔
          equivAtLin ℤ φ i (x i) c.out :=
      fun i c => Classical.choose_spec (exists_monadic_class_lia φ i c.out)
    let satTuples : List Tuple :=
      (Finset.univ.filter fun t : Tuple => φ.Eval ℤ (fun i => (t i).out)).toList
    let ψ : BoolFormula LIAModAtom :=
      BoolFormula.disjList (satTuples.map fun t =>
        BoolFormula.conjList ((List.finRange φ.numVars).map fun i => classF i (t i)))
    refine ⟨ψ, ?_, fun x => ?_⟩
    · intro a ha
      obtain ⟨χ₁, hχ₁, ha₁⟩ := atoms_disjList_subset _ ha
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hχ₁
      obtain ⟨χ₂, hχ₂, ha₂⟩ := atoms_conjList_subset _ ha₁
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hχ₂
      exact (hclassSpec i (t i)).1 a ha₂
    · simp only [ψ, BoolFormula.eval_disjList, List.mem_map]
      constructor
      · intro hx
        let t : Tuple := fun i => Quotient.mk (equivAtLinSetoid ℤ φ i) (x i)
        have hrel : ∀ i, equivAtLin ℤ φ i (x i) (t i).out := fun i =>
          Quotient.exact (Quotient.out_eq (t i)).symm
        have htsat : φ.Eval ℤ (fun i => (t i).out) := (equivAtLin_congr φ hrel).mp hx
        have htmem : t ∈ satTuples := by
          simp only [satTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
          exact htsat
        refine ⟨_, ⟨t, htmem, rfl⟩, ?_⟩
        simp only [BoolFormula.eval_conjList, List.mem_map]
        rintro _ ⟨i, _, rfl⟩
        exact ((hclassSpec i (t i)).2 x).mpr (hrel i)
      · rintro ⟨_, ⟨t, htmem, rfl⟩, hconj⟩
        simp only [satTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and] at htmem
        simp only [BoolFormula.eval_conjList, List.mem_map] at hconj
        have hrel : ∀ i, equivAtLin ℤ φ i (x i) (t i).out := fun i =>
          ((hclassSpec i (t i)).2 x).mp (hconj _ ⟨i, List.mem_finRange i, rfl⟩)
        exact (equivAtLin_congr φ hrel).mpr htmem

/-- **Ramsey Characterization of LIA Monadic Non-Decomposability** (`main.tex:1851-1852`). -/
theorem not_isMonadicDecomposableLIA_iff (φ : QFLinFormula) :
    ¬IsMonadicDecomposableLIA φ ↔
      ∃ i : Fin φ.numVars, HasInfiniteClique (fun a b : ℤ => ¬equivAtLin ℤ φ i a b) := by
  rw [isMonadicDecomposableLIA_iff, not_forall]
  refine exists_congr fun i => not_finite_quotient_iff_hasInfiniteClique (equivAtLinSetoid ℤ φ i)

/-! ### Part 6: Finite-Index Characterization for LRA (`main.tex:1851`) -/

private def substTwoRatExpr (vTarget : ℕ) (q : ℚ) (e : LinExpr) : LinExpr :=
  ⟨(q.den : ℤ) * e.const + e.coeff 1 * q.num, [((q.den : ℤ) * e.coeff 0, vTarget)]⟩

private theorem substTwoRatExpr_isMonadic (vTarget : ℕ) (q : ℚ) (e : LinExpr) :
    (substTwoRatExpr vTarget q e).IsMonadic :=
  ⟨vTarget, fun p hp => by simp only [substTwoRatExpr, List.mem_singleton] at hp; rw [hp]⟩

private theorem eval_substTwoRatExpr (vTarget : ℕ) (q : ℚ) (e : LinExpr) (val : ℕ → ℝ) :
    (substTwoRatExpr vTarget q e).eval val =
      (q.den : ℝ) * e.eval (evalTwo (val vTarget) (q : ℝ)) := by
  rw [linExpr_eval_evalTwo]
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  simp only [substTwoRatExpr, LinExpr.eval_eq_const_add_sum, List.map_singleton, List.sum_singleton]
  rw [hq]
  push_cast
  field_simp [hden]
  ring

private def substTwoRatAtom (vTarget : ℕ) (q : ℚ) : LinAtom → LinAtom
  | .lt e => .lt (substTwoRatExpr vTarget q e)
  | .eq e => .eq (substTwoRatExpr vTarget q e)

private theorem substTwoRatAtom_isMonadic (vTarget : ℕ) (q : ℚ) (a : LinAtom) :
    (substTwoRatAtom vTarget q a).IsMonadic := by
  cases a <;> exact substTwoRatExpr_isMonadic vTarget q _

private theorem eval_substTwoRatAtom (vTarget : ℕ) (q : ℚ) (a : LinAtom) (val : ℕ → ℝ) :
    (substTwoRatAtom vTarget q a).eval val ↔ a.eval (evalTwo (val vTarget) (q : ℝ)) := by
  have hden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  cases a with
  | lt e =>
    simp only [substTwoRatAtom, LinAtom.eval_lt, eval_substTwoRatExpr]
    constructor <;> intro h <;> nlinarith
  | eq e =>
    simp only [substTwoRatAtom, LinAtom.eval_eq, eval_substTwoRatExpr, mul_eq_zero,
      ne_of_gt hden, false_or]

private theorem exists_qf_bin_lra (φ : QFLinFormula) (i : Fin φ.numVars) :
    ∃ eqBin : BoolFormula LinAtom,
      ∀ a b : ℝ, eqBin.eval (LinAtom.eval (evalTwo a b)) ↔ equivAtLin ℝ φ i a b := by
  let δBody : BoolFormula LinAtom :=
    .not (.iff (φ.body.map (LinAtom.rename (coordRen φ.numVars i.val 0)))
               (φ.body.map (LinAtom.rename (coordRen φ.numVars i.val 1))))
  refine ⟨.not (elimExistsBlockLRA 2 φ.numVars δBody), fun a b => ?_⟩
  simp only [BoolFormula.eval_not,
    eval_elimExistsBlockLRA_iff, not_exists]
  refine forall_congr' fun w => ?_
  simp only [δBody, BoolFormula.eval_map,     BoolFormula.eval_not,       BoolFormula.eval_iff,
    not_not, QFLinFormula.Eval]
  have hc : ∀ (slot : ℕ), slot = 0 ∨ slot = 1 →
      (LinAtom.eval (fun v => if h : 2 ≤ v ∧ v < 2 + φ.numVars then w ⟨v - 2, by omega⟩
        else evalTwo a b v) ∘ LinAtom.rename (coordRen φ.numVars i.val slot)) =
        LinAtom.eval (extendFin (Function.update w i (if slot = 0 then a else b))) := by
    intro slot hslot
    funext at'
    simp only [Function.comp_def, LinAtom.eval_rename]
    change at'.eval (((fun v => if h : 2 ≤ v ∧ v < 2 + φ.numVars then w ⟨v - 2, by omega⟩
      else evalTwo a b v) ∘ coordRen φ.numVars i.val slot)) = _
    rw [eval_coordRen_eq i a b w slot hslot]
  rw [hc 0 (Or.inl rfl), hc 1 (Or.inr rfl)]
  simp

private theorem exists_monadic_class_lra (φ : QFLinFormula) (i : Fin φ.numVars) (q : ℚ) :
    ∃ χ : BoolFormula LinAtom,
      (∀ a ∈ χ.atoms, a.IsMonadic) ∧
      ∀ x : Fin φ.numVars → ℝ,
        χ.eval (LinAtom.eval (extendFin x)) ↔ equivAtLin ℝ φ i (x i) (q : ℝ) := by
  obtain ⟨eqBin, heqBin⟩ := exists_qf_bin_lra φ i
  refine ⟨eqBin.map (substTwoRatAtom i.val q), ?_, fun x => ?_⟩
  · intro a ha
    have hmap : ∀ (f : LinAtom → LinAtom) (ψ : BoolFormula LinAtom),
        ∀ a ∈ (ψ.map f).atoms, ∃ b ∈ ψ.atoms, f b = a := by
      intro f ψ
      induction ψ with
      | atom b => intro a ha; simp only [BoolFormula.map_atom,           BoolFormula.atoms_atom,
        List.mem_singleton] at ha; exact ⟨b, by simp, ha.symm⟩
      | tt => intro a ha; simp at ha
      | ff => intro a ha; simp at ha
      | not ψ ih => exact ih
      | and ψ₁ ψ₂ ih₁ ih₂ =>
        intro a ha
        simp only [          BoolFormula.map_and,               BoolFormula.atoms_and,
          List.mem_append] at ha
        rcases ha with h | h
        · obtain ⟨b, hb, rfl⟩ := ih₁ a h; exact ⟨b, by simp [hb], rfl⟩
        · obtain ⟨b, hb, rfl⟩ := ih₂ a h; exact ⟨b, by simp [hb], rfl⟩
      | or ψ₁ ψ₂ ih₁ ih₂ =>
        intro a ha
        simp only [          BoolFormula.map_or,               BoolFormula.atoms_or,
                List.mem_append] at ha
        rcases ha with h | h
        · obtain ⟨b, hb, rfl⟩ := ih₁ a h; exact ⟨b, by simp [hb], rfl⟩
        · obtain ⟨b, hb, rfl⟩ := ih₂ a h; exact ⟨b, by simp [hb], rfl⟩
    obtain ⟨b, _, rfl⟩ := hmap _ _ a ha
    exact substTwoRatAtom_isMonadic i.val q b
  · rw [BoolFormula.eval_map]
    have hcongr : eqBin.eval (LinAtom.eval (extendFin x) ∘ substTwoRatAtom i.val q) ↔
        eqBin.eval (LinAtom.eval (evalTwo (x i) (q : ℝ))) := by
      refine BoolFormula.eval_congr_atoms fun a _ => ?_
      simp only [Function.comp_def, eval_substTwoRatAtom, extendFin_of_lt x i.isLt]
    exact hcongr.trans (heqBin (x i) (q : ℝ))

/-- **Finite-Index Characterization for LRA** (`main.tex:1851`; Libkin 2003 Lemma 4):
a quantifier-free LRA formula `φ` is monadically decomposable iff each coordinate equivalence
`~_{φ, x_i}` has finitely many equivalence classes. -/
theorem isMonadicDecomposableLRA_iff (φ : QFLinFormula) :
    IsMonadicDecomposableLRA φ ↔
      ∀ i : Fin φ.numVars, Finite (Quotient (equivAtLinSetoid ℝ φ i)) := by
  classical
  constructor
  · rintro ⟨ψ, hmon, hequiv⟩ i
    let sig : ℝ → Fin ψ.atoms.length → Bool := fun a k =>
      decide ((ψ.atoms[k.val]).eval (Function.update (fun _ => (0 : ℝ)) i.val a))
    refine finite_quotient_of_fin_sig sig fun a b hsig x => ?_
    rw [hequiv, hequiv]
    refine BoolFormula.eval_congr_atoms fun atom hatom => ?_
    obtain ⟨v, hv⟩ := hmon atom hatom
    have hcongr_val : ∀ (val₁ val₂ : ℕ → ℝ), val₁ v = val₂ v →
        (atom.eval val₁ ↔ atom.eval val₂) := by
      intro val₁ val₂ hvv
      cases atom with
      | lt e =>
        simp only [LinAtom.eval_lt]
        rw [linExpr_eval_congr_var (by simpa [LinAtom.expr] using hv) hvv]
      | eq e =>
        simp only [LinAtom.eval_eq]
        rw [linExpr_eval_congr_var (by simpa [LinAtom.expr] using hv) hvv]
    by_cases hvi : v = i.val
    · subst hvi
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hatom
      have hkf : sig a ⟨k, hk⟩ = sig b ⟨k, hk⟩ := congrFun hsig ⟨k, hk⟩
      simp only [sig, decide_eq_decide] at hkf
      have ha1 : extendFin (Function.update x i a) i.val =
          Function.update (fun _ => (0 : ℝ)) i.val a i.val := by
        simp
      have hb1 : extendFin (Function.update x i b) i.val =
          Function.update (fun _ => (0 : ℝ)) i.val b i.val := by
        simp
      exact (hcongr_val _ _ ha1).trans (hkf.trans (hcongr_val _ _ hb1).symm)
    · apply hcongr_val
      by_cases hvn : v < φ.numVars
      · have hne : (⟨v, hvn⟩ : Fin φ.numVars) ≠ i := fun h => hvi (congrArg Fin.val h)
        simp [extendFin_of_lt _ hvn, Function.update_of_ne hne]
      · simp [extendFin_of_ge _ (not_lt.mp hvn)]
  · intro hfin
    have : ∀ i : Fin φ.numVars, Finite (Quotient (equivAtLinSetoid ℝ φ i)) := hfin
    let Tuple := ∀ i : Fin φ.numVars, Quotient (equivAtLinSetoid ℝ φ i)
    let _instFT : Fintype Tuple := Fintype.ofFinite Tuple
    have hrat_rep : ∀ (i : Fin φ.numVars) (c : Quotient (equivAtLinSetoid ℝ φ i)),
        ∃ q : ℚ, Quotient.mk (equivAtLinSetoid ℝ φ i) (q : ℝ) = c := by
      intro i c
      by_cases hq : ∃ q : ℚ, (q : ℝ) = c.out
      · obtain ⟨q, hq⟩ := hq
        exact ⟨q, by rw [hq, Quotient.out_eq]⟩
      · push Not at hq
        obtain ⟨eqBin, heqBin⟩ := exists_qf_bin_lra φ i
        obtain ⟨q, hrel⟩ := exists_rat_equiv_of_local_qf_lin (equivAtLinSetoid ℝ φ i) (hfin i)
          c.out hq zero_lt_one eqBin fun x y _ _ => (heqBin x y).symm
        exact ⟨q, (Quotient.sound hrel).symm.trans (Quotient.out_eq c)⟩
    let repQ : ∀ i : Fin φ.numVars, Quotient (equivAtLinSetoid ℝ φ i) → ℚ :=
      fun i c => Classical.choose (hrat_rep i c)
    have hrepQ : ∀ i c, Quotient.mk (equivAtLinSetoid ℝ φ i) ((repQ i c : ℚ) : ℝ) = c :=
      fun i c => Classical.choose_spec (hrat_rep i c)
    let classF : ∀ i : Fin φ.numVars, Quotient (equivAtLinSetoid ℝ φ i) → BoolFormula LinAtom :=
      fun i c => Classical.choose (exists_monadic_class_lra φ i (repQ i c))
    have hclassSpec : ∀ i c, (∀ a ∈ (classF i c).atoms, a.IsMonadic) ∧
        ∀ x : Fin φ.numVars → ℝ, (classF i c).eval (LinAtom.eval (extendFin x)) ↔
          equivAtLin ℝ φ i (x i) ((repQ i c : ℚ) : ℝ) :=
      fun i c => Classical.choose_spec (exists_monadic_class_lra φ i (repQ i c))
    let satTuples : List Tuple :=
      (Finset.univ.filter fun t : Tuple => φ.Eval ℝ (fun i => ((repQ i (t i) : ℚ) : ℝ))).toList
    let ψ : BoolFormula LinAtom :=
      BoolFormula.disjList (satTuples.map fun t =>
        BoolFormula.conjList ((List.finRange φ.numVars).map fun i => classF i (t i)))
    refine ⟨ψ, ?_, fun x => ?_⟩
    · intro a ha
      obtain ⟨χ₁, hχ₁, ha₁⟩ := atoms_disjList_subset _ ha
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hχ₁
      obtain ⟨χ₂, hχ₂, ha₂⟩ := atoms_conjList_subset _ ha₁
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hχ₂
      exact (hclassSpec i (t i)).1 a ha₂
    · simp only [ψ, BoolFormula.eval_disjList, List.mem_map]
      constructor
      · intro hx
        let t : Tuple := fun i => Quotient.mk (equivAtLinSetoid ℝ φ i) (x i)
        have hrel : ∀ i, equivAtLin ℝ φ i (x i) ((repQ i (t i) : ℚ) : ℝ) := fun i =>
          Quotient.exact (hrepQ i (t i)).symm
        have htsat : φ.Eval ℝ (fun i => ((repQ i (t i) : ℚ) : ℝ)) :=
          (equivAtLin_congr φ hrel).mp hx
        have htmem : t ∈ satTuples := by
          simp only [satTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
          exact htsat
        refine ⟨_, ⟨t, htmem, rfl⟩, ?_⟩
        simp only [BoolFormula.eval_conjList, List.mem_map]
        rintro _ ⟨i, _, rfl⟩
        exact ((hclassSpec i (t i)).2 x).mpr (hrel i)
      · rintro ⟨_, ⟨t, htmem, rfl⟩, hconj⟩
        simp only [satTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and] at htmem
        simp only [BoolFormula.eval_conjList, List.mem_map] at hconj
        have hrel : ∀ i, equivAtLin ℝ φ i (x i) ((repQ i (t i) : ℚ) : ℝ) := fun i =>
          ((hclassSpec i (t i)).2 x).mp (hconj _ ⟨i, List.mem_finRange i, rfl⟩)
        exact (equivAtLin_congr φ hrel).mpr htmem

/-- **Ramsey Characterization of LRA Monadic Non-Decomposability** (`main.tex:1851-1852`). -/
theorem not_isMonadicDecomposableLRA_iff (φ : QFLinFormula) :
    ¬IsMonadicDecomposableLRA φ ↔
      ∃ i : Fin φ.numVars, HasInfiniteClique (fun a b : ℝ => ¬equivAtLin ℝ φ i a b) := by
  rw [isMonadicDecomposableLRA_iff, not_forall]
  refine exists_congr fun i => not_finite_quotient_iff_hasInfiniteClique (equivAtLinSetoid ℝ φ i)

end Papers.arxiv_2311_04031
