module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04565.LukasiewiczTriangle

import Mathlib.Tactic.Linarith

/-!
# Constraint Tableaux `𝒯(Ł²_△)` and Completeness for `Ł²_△` and `Ł_△`

This module formalizes the linear arithmetic constraint tableaux calculus `𝒯(Ł²_△)` for the
two-valuation paraconsistent expansion `Ł²_△` of infinite-valued Łukasiewicz logic with the Baaz
`△` operator, proving soundness and completeness for both `Ł²_△`-validity and `Ł_△`-validity in
standard Lean axioms.

## Main declarations

- Constraint tableau syntax and linear inequality translation `τ`: `TableauTerm`,
  `TableauTerm.eval`, `TableauTerm.maxVar`, `LabelledForm`, `LabelledForm.SatisfiedBy`,
  `NumConstraint`, `NumConstraint.SatisfiedBy`, `TableauBranch`, `TableauBranch.SatisfiedBy`,
  `TableauBranch.HasSolution`, `TableauBranch.IsClosed`.
- Expansion rules and derivation trees of `𝒯(Ł²_△)`: `TableauUnaryStep`, `TableauBinaryStep`,
  `TableauTree`, `TableauTree.AllBranchesClosed`, `initialTableauBranch`, `HasTableauProof`.
- Soundness and completeness: `luk2TriValid_of_hasTableauProof`, `hasTableauProof_of_luk2TriValid`,
  `luk2TriValid_iff_hasTableauProof`, `lukTriValid_iff_hasTableauProof`,
  `lukTriFullValid_iff_hasTableauProof`.

## Source correspondence

Formalizes `main.tex` lines 424–479:

- `\label{def:L2triangleconstrainttableaux}` (lines 424–468): `TableauTerm`, `LabelledForm`,
  `NumConstraint`, `TableauBranch`, `TableauBranch.SatisfiedBy`, `TableauBranch.HasSolution`,
  `TableauBranch.IsClosed`, the 16 tableau rules (`TableauUnaryStep`, `TableauBinaryStep`),
  `TableauTree`, `initialTableauBranch`, and `HasTableauProof`.
- `\label{theorem:tableauxcompleteness}` (lines 473–479): `luk2TriValid_of_hasTableauProof`,
  `hasTableauProof_of_luk2TriValid`, `luk2TriValid_iff_hasTableauProof`,
  `lukTriValid_iff_hasTableauProof`, and `lukTriFullValid_iff_hasTableauProof`.

-/

@[expose] public section

namespace Papers.arxiv_2303_04565

/-! ### Section 1: Constraint Tableau Terms, Branches, and Expansion Rules -/

/-- Linear arithmetic label terms generated in `𝒯(Ł²_△)` constraint tableaux. -/
inductive TableauTerm : Type where
  /-- Tableau real variable `c_k` indexed by `k : ℕ`. -/
  | var : ℕ → TableauTerm
  /-- Constant `0`. -/
  | zero : TableauTerm
  /-- Constant `1`. -/
  | one : TableauTerm
  /-- Complement `1 - i`. -/
  | oneSub : TableauTerm → TableauTerm
  /-- Sum `i + j`. -/
  | add : TableauTerm → TableauTerm → TableauTerm
  /-- Implication offset `1 - i + j`. -/
  | oneSubAdd : TableauTerm → TableauTerm → TableauTerm
  deriving DecidableEq, Repr

namespace TableauTerm

/-- Evaluation of a `TableauTerm` under a variable assignment `y : ℕ → ℝ`. -/
def eval (y : ℕ → ℝ) : TableauTerm → ℝ
  | .var k => y k
  | .zero => 0
  | .one => 1
  | .oneSub i => 1 - i.eval y
  | .add i j => i.eval y + j.eval y
  | .oneSubAdd i j => 1 - i.eval y + j.eval y

@[simp, grind =] theorem eval_var (y : ℕ → ℝ) (k : ℕ) : (var k).eval y = y k := rfl
@[simp, grind =] theorem eval_zero (y : ℕ → ℝ) : zero.eval y = 0 := rfl
@[simp, grind =] theorem eval_one (y : ℕ → ℝ) : one.eval y = 1 := rfl
@[simp, grind =] theorem eval_oneSub (y : ℕ → ℝ) (i : TableauTerm) :
    (oneSub i).eval y = 1 - i.eval y := rfl
@[simp, grind =] theorem eval_add (y : ℕ → ℝ) (i j : TableauTerm) :
    (add i j).eval y = i.eval y + j.eval y := rfl
@[simp, grind =] theorem eval_oneSubAdd (y : ℕ → ℝ) (i j : TableauTerm) :
    (oneSubAdd i j).eval y = 1 - i.eval y + j.eval y := rfl

/-- Largest variable index occurring in a `TableauTerm` (`0` for constants). -/
def maxVar : TableauTerm → ℕ
  | .var k => k
  | .zero | .one => 0
  | .oneSub i => i.maxVar
  | .add i j | .oneSubAdd i j => max i.maxVar j.maxVar

theorem eval_congr {y y' : ℕ → ℝ} :
    ∀ (t : TableauTerm), (∀ k ≤ t.maxVar, y k = y' k) → t.eval y = t.eval y'
  | .var k, h => h k le_rfl
  | .zero, _ | .one, _ => rfl
  | .oneSub i, h => congrArg (1 - ·) (eval_congr i h)
  | .add i j, h =>
    congrArg₂ (· + ·) (eval_congr i fun k hk ↦ h k (hk.trans (le_max_left _ _)))
      (eval_congr j fun k hk ↦ h k (hk.trans (le_max_right _ _)))
  | .oneSubAdd i j, h =>
    congrArg₂ (fun a b ↦ 1 - a + b) (eval_congr i fun k hk ↦ h k (hk.trans (le_max_left _ _)))
      (eval_congr j fun k hk ↦ h k (hk.trans (le_max_right _ _)))

end TableauTerm

/-- Labelled formulas `φ ⩽₁ i`, `φ ⩽₂ i`, `φ ⩾₁ i`, and `φ ⩾₂ i` on a tableau branch. -/
inductive LabelledForm (V : Type*) : Type _ where
  /-- Truth-support upper bound `φ ⩽₁ i`. -/
  | le1 : Luk2TriForm V → TableauTerm → LabelledForm V
  /-- Falsity-support upper bound `φ ⩽₂ i`. -/
  | le2 : Luk2TriForm V → TableauTerm → LabelledForm V
  /-- Truth-support lower bound `φ ⩾₁ i`. -/
  | ge1 : Luk2TriForm V → TableauTerm → LabelledForm V
  /-- Falsity-support lower bound `φ ⩾₂ i`. -/
  | ge2 : Luk2TriForm V → TableauTerm → LabelledForm V
  deriving DecidableEq, Repr

namespace LabelledForm

/-- Underlying formula of a `LabelledForm`. -/
def form {V : Type*} : LabelledForm V → Luk2TriForm V
  | .le1 φ _ | .le2 φ _ | .ge1 φ _ | .ge2 φ _ => φ
/-- Underlying `TableauTerm` label of a `LabelledForm`. -/
def term {V : Type*} : LabelledForm V → TableauTerm
  | .le1 _ i | .le2 _ i | .ge1 _ i | .ge2 _ i => i
/-- Linear inequality translation `τ` of a `LabelledForm`. -/
def SatisfiedBy {V : Type*} (xL xR : Luk2TriForm V → ℝ) (y : ℕ → ℝ) : LabelledForm V → Prop
  | .le1 ψ i => xL ψ ≤ i.eval y
  | .le2 ψ i => xR ψ ≤ i.eval y
  | .ge1 ψ i => i.eval y ≤ xL ψ
  | .ge2 ψ i => i.eval y ≤ xR ψ

section SatSimp
variable {V : Type*} (xL xR : Luk2TriForm V → ℝ) (y : ℕ → ℝ) (ψ : Luk2TriForm V) (i : TableauTerm)
@[simp, grind =] theorem satisfiedBy_le1 : (le1 ψ i).SatisfiedBy xL xR y ↔ xL ψ ≤ i.eval y := .rfl
@[simp, grind =] theorem satisfiedBy_le2 : (le2 ψ i).SatisfiedBy xL xR y ↔ xR ψ ≤ i.eval y := .rfl
@[simp, grind =] theorem satisfiedBy_ge1 : (ge1 ψ i).SatisfiedBy xL xR y ↔ i.eval y ≤ xL ψ := .rfl
@[simp, grind =] theorem satisfiedBy_ge2 : (ge2 ψ i).SatisfiedBy xL xR y ↔ i.eval y ≤ xR ψ := .rfl
end SatSimp

theorem satisfiedBy_congr {V : Type*} {xL xR : Luk2TriForm V → ℝ} {y y' : ℕ → ℝ} :
    ∀ (lf : LabelledForm V), (∀ k ≤ lf.term.maxVar, y k = y' k) →
      (lf.SatisfiedBy xL xR y ↔ lf.SatisfiedBy xL xR y')
  | .le1 _ i, h => by rw [satisfiedBy_le1, satisfiedBy_le1, TableauTerm.eval_congr i h]
  | .le2 _ i, h => by rw [satisfiedBy_le2, satisfiedBy_le2, TableauTerm.eval_congr i h]
  | .ge1 _ i, h => by rw [satisfiedBy_ge1, satisfiedBy_ge1, TableauTerm.eval_congr i h]
  | .ge2 _ i, h => by rw [satisfiedBy_ge2, satisfiedBy_ge2, TableauTerm.eval_congr i h]

end LabelledForm

/-- Numerical constraints `i ≤ j` and `i < j` on a tableau branch. -/
inductive NumConstraint : Type where
  /-- Non-strict linear inequality `i ≤ j`. -/
  | le : TableauTerm → TableauTerm → NumConstraint
  /-- Strict linear inequality `i < j`. -/
  | lt : TableauTerm → TableauTerm → NumConstraint
  deriving DecidableEq, Repr

namespace NumConstraint

/-- Largest variable index occurring in a `NumConstraint`. -/
def maxVar : NumConstraint → ℕ | .le i j | .lt i j => max i.maxVar j.maxVar
/-- Satisfaction of a `NumConstraint` under `y : ℕ → ℝ`. -/
def SatisfiedBy (y : ℕ → ℝ) : NumConstraint → Prop
  | .le i j => i.eval y ≤ j.eval y
  | .lt i j => i.eval y < j.eval y

@[simp, grind =] theorem satisfiedBy_le (y : ℕ → ℝ) (i j : TableauTerm) :
    (le i j).SatisfiedBy y ↔ i.eval y ≤ j.eval y := Iff.rfl
@[simp, grind =] theorem satisfiedBy_lt (y : ℕ → ℝ) (i j : TableauTerm) :
    (lt i j).SatisfiedBy y ↔ i.eval y < j.eval y := Iff.rfl

theorem satisfiedBy_congr {y y' : ℕ → ℝ} :
    ∀ (nc : NumConstraint), (∀ k ≤ nc.maxVar, y k = y' k) → (nc.SatisfiedBy y ↔ nc.SatisfiedBy y')
  | .le i j, h => by
    rw [satisfiedBy_le, satisfiedBy_le,
      TableauTerm.eval_congr i fun k hk ↦ h k (hk.trans (le_max_left _ _)),
      TableauTerm.eval_congr j fun k hk ↦ h k (hk.trans (le_max_right _ _))]
  | .lt i j, h => by
    rw [satisfiedBy_lt, satisfiedBy_lt,
      TableauTerm.eval_congr i fun k hk ↦ h k (hk.trans (le_max_left _ _)),
      TableauTerm.eval_congr j fun k hk ↦ h k (hk.trans (le_max_right _ _))]

end NumConstraint

/-- A branch in `𝒯(Ł²_△)` consisting of labelled formulas and numerical constraints. -/
structure TableauBranch (V : Type*) : Type _ where
  /-- Labelled formulas accumulated on the branch. -/
  labelled : List (LabelledForm V)
  /-- Numerical constraints accumulated on the branch. -/
  numConstraints : List NumConstraint
  deriving DecidableEq, Repr

namespace TableauBranch

private lemma foldr_max_le {α : Type*} (f : α → ℕ) {x : α} :
    ∀ (l : List α), x ∈ l → f x ≤ l.foldr (fun a m ↦ max (f a) m) 0
  | [], h => by cases h
  | _ :: tl, h => (List.mem_cons.mp h).elim (fun h1 ↦ h1 ▸ le_max_left _ _)
      fun h2 ↦ (foldr_max_le f tl h2).trans (le_max_right _ _)

/-- Largest variable index occurring anywhere in `B`. -/
def maxVar {V : Type*} (B : TableauBranch V) : ℕ :=
  max (B.labelled.foldr (fun lf m ↦ max lf.term.maxVar m) 0)
    (B.numConstraints.foldr (fun nc m ↦ max nc.maxVar m) 0)

theorem term_maxVar_le {V : Type*} {B : TableauBranch V} {lf : LabelledForm V}
    (hlf : lf ∈ B.labelled) : lf.term.maxVar ≤ B.maxVar :=
  (foldr_max_le (fun x : LabelledForm V ↦ x.term.maxVar) B.labelled hlf).trans (le_max_left _ _)

theorem numConstraint_maxVar_le {V : Type*} {B : TableauBranch V} {nc : NumConstraint}
    (hnc : nc ∈ B.numConstraints) : nc.maxVar ≤ B.maxVar :=
  (foldr_max_le NumConstraint.maxVar B.numConstraints hnc).trans (le_max_right _ _)

/-- Translation `τ` satisfaction of a branch `B` by `[0, 1]`-valued assignments `(xL, xR, y)`. -/
def SatisfiedBy {V : Type*} (B : TableauBranch V) (xL xR : Luk2TriForm V → ℝ) (y : ℕ → ℝ) :
    Prop :=
  (∀ ψ, xL ψ ∈ Set.Icc (0 : ℝ) 1 ∧ xR ψ ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k, y k ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ lf ∈ B.labelled, lf.SatisfiedBy xL xR y) ∧ (∀ nc ∈ B.numConstraints, nc.SatisfiedBy y)

theorem satisfiedBy_def {V : Type*} (B : TableauBranch V) (xL xR : Luk2TriForm V → ℝ) (y : ℕ → ℝ) :
    B.SatisfiedBy xL xR y ↔
      (∀ ψ, xL ψ ∈ Set.Icc (0 : ℝ) 1 ∧ xR ψ ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ k, y k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ lf ∈ B.labelled, lf.SatisfiedBy xL xR y) ∧
        (∀ nc ∈ B.numConstraints, nc.SatisfiedBy y) := Iff.rfl

/-- A branch `B` is open (`HasSolution`) if its `τ`-inequality system has a `[0, 1]`-solution. -/
def HasSolution {V : Type*} (B : TableauBranch V) : Prop := ∃ xL xR y, B.SatisfiedBy xL xR y
theorem hasSolution_def {V : Type*} (B : TableauBranch V) :
    B.HasSolution ↔ ∃ xL xR y, B.SatisfiedBy xL xR y := Iff.rfl
/-- A branch `B` is closed if its `τ`-inequality system has no `[0, 1]`-solution. -/
def IsClosed {V : Type*} (B : TableauBranch V) : Prop := ¬ B.HasSolution
theorem isClosed_def {V : Type*} (B : TableauBranch V) : B.IsClosed ↔ ¬ B.HasSolution := Iff.rfl
/-- Extend a branch `B` with extra labelled formulas and numerical constraints. -/
def extend {V : Type*} (B : TableauBranch V) (lfs : List (LabelledForm V))
    (ncs : List NumConstraint) : TableauBranch V := ⟨lfs ++ B.labelled, ncs ++ B.numConstraints⟩

end TableauBranch

/-- Single-branch (unary) expansion rules of `𝒯(Ł²_△)` (`¬`, `~`, `→ ⩽₂`, and `→ ⩾₁`). -/
inductive TableauUnaryStep {V : Type*} (B : TableauBranch V) : TableauBranch V → Type _ where
  /-- Rule `¬ ⩽₁`: from `¬φ ⩽₁ i`, add `φ ⩽₂ i`. -/
  | negLe1 (φ i) (h : .le1 (.neg φ) i ∈ B.labelled) : TableauUnaryStep B (B.extend [.le2 φ i] [])
  /-- Rule `¬ ⩽₂`: from `¬φ ⩽₂ i`, add `φ ⩽₁ i`. -/
  | negLe2 (φ i) (h : .le2 (.neg φ) i ∈ B.labelled) : TableauUnaryStep B (B.extend [.le1 φ i] [])
  /-- Rule `¬ ⩾₁`: from `¬φ ⩾₁ i`, add `φ ⩾₂ i`. -/
  | negGe1 (φ i) (h : .ge1 (.neg φ) i ∈ B.labelled) : TableauUnaryStep B (B.extend [.ge2 φ i] [])
  /-- Rule `¬ ⩾₂`: from `¬φ ⩾₂ i`, add `φ ⩾₁ i`. -/
  | negGe2 (φ i) (h : .ge2 (.neg φ) i ∈ B.labelled) : TableauUnaryStep B (B.extend [.ge1 φ i] [])
  /-- Rule `~ ⩽₁`: from `~φ ⩽₁ i`, add `φ ⩾₁ 1 - i`. -/
  | simLe1 (φ i) (h : .le1 (.sim φ) i ∈ B.labelled) :
      TableauUnaryStep B (B.extend [.ge1 φ (.oneSub i)] [])
  /-- Rule `~ ⩽₂`: from `~φ ⩽₂ i`, add `φ ⩾₂ 1 - i`. -/
  | simLe2 (φ i) (h : .le2 (.sim φ) i ∈ B.labelled) :
      TableauUnaryStep B (B.extend [.ge2 φ (.oneSub i)] [])
  /-- Rule `~ ⩾₁`: from `~φ ⩾₁ i`, add `φ ⩽₁ 1 - i`. -/
  | simGe1 (φ i) (h : .ge1 (.sim φ) i ∈ B.labelled) :
      TableauUnaryStep B (B.extend [.le1 φ (.oneSub i)] [])
  /-- Rule `~ ⩾₂`: from `~φ ⩾₂ i`, add `φ ⩽₂ 1 - i`. -/
  | simGe2 (φ i) (h : .ge2 (.sim φ) i ∈ B.labelled) :
      TableauUnaryStep B (B.extend [.le2 φ (.oneSub i)] [])
  /-- Rule `→ ⩽₂`: from `φ₁ → φ₂ ⩽₂ i` and fresh `j`, add `φ₁ ⩾₂ j` and `φ₂ ⩽₂ i + j`. -/
  | impLe2 (φ₁ φ₂ i) (j : ℕ) (h : .le2 (.imp φ₁ φ₂) i ∈ B.labelled) (hf : B.maxVar < j) :
      TableauUnaryStep B (B.extend [.ge2 φ₁ (.var j), .le2 φ₂ (.add i (.var j))] [])
  /-- Rule `→ ⩾₁`: from `φ₁ → φ₂ ⩾₁ i` and fresh `j`, add `φ₁ ⩽₁ 1 - i + j` and `φ₂ ⩾₁ j`. -/
  | impGe1 (φ₁ φ₂ i) (j : ℕ) (h : .ge1 (.imp φ₁ φ₂) i ∈ B.labelled) (hf : B.maxVar < j) :
      TableauUnaryStep B (B.extend [.le1 φ₁ (.oneSubAdd i (.var j)), .ge1 φ₂ (.var j)] [])

/-- Two-branch (binary) expansion rules of `𝒯(Ł²_△)` (4 `△` rules, `→ ⩽₁`, `→ ⩾₂`). -/
inductive TableauBinaryStep {V : Type*} (B : TableauBranch V) :
    TableauBranch V → TableauBranch V → Type _ where
  /-- Rule `△ ⩾₁`: from `△φ ⩾₁ i` and fresh `j`, branch into `i ≤ 0` or `φ ⩾₁ j, 1 ≤ j`. -/
  | triGe1 (φ i) (j : ℕ) (h : .ge1 (.tri φ) i ∈ B.labelled) (hf : B.maxVar < j) :
      TableauBinaryStep B (B.extend [] [.le i .zero])
        (B.extend [.ge1 φ (.var j)] [.le .one (.var j)])
  /-- Rule `△ ⩽₁`: from `△φ ⩽₁ i` and fresh `j`, branch into `1 ≤ i` or `φ ⩽₁ j, j < 1`. -/
  | triLe1 (φ i) (j : ℕ) (h : .le1 (.tri φ) i ∈ B.labelled) (hf : B.maxVar < j) :
      TableauBinaryStep B (B.extend [] [.le .one i])
        (B.extend [.le1 φ (.var j)] [.lt (.var j) .one])
  /-- Rule `△ ⩽₂`: from `△φ ⩽₂ i` and fresh `j`, branch into `1 ≤ i` or `φ ⩽₂ j, j ≤ 0`. -/
  | triLe2 (φ i) (j : ℕ) (h : .le2 (.tri φ) i ∈ B.labelled) (hf : B.maxVar < j) :
      TableauBinaryStep B (B.extend [] [.le .one i])
        (B.extend [.le2 φ (.var j)] [.le (.var j) .zero])
  /-- Rule `△ ⩾₂`: from `△φ ⩾₂ i` and fresh `j`, branch into `i ≤ 0` or `φ ⩾₂ j, 0 < j`. -/
  | triGe2 (φ i) (j : ℕ) (h : .ge2 (.tri φ) i ∈ B.labelled) (hf : B.maxVar < j) :
      TableauBinaryStep B (B.extend [] [.le i .zero])
        (B.extend [.ge2 φ (.var j)] [.lt .zero (.var j)])
  /-- Rule `→ ⩽₁`: from `φ₁ → φ₂ ⩽₁ i` and fresh `j`, branch into `1 ≤ i` or
  `φ₁ ⩾₁ 1 - i + j, φ₂ ⩽₁ j, j ≤ i`. -/
  | impLe1 (φ₁ φ₂ i) (j : ℕ) (h : .le1 (.imp φ₁ φ₂) i ∈ B.labelled) (hf : B.maxVar < j) :
      TableauBinaryStep B (B.extend [] [.le .one i])
        (B.extend [.ge1 φ₁ (.oneSubAdd i (.var j)), .le1 φ₂ (.var j)] [.le (.var j) i])
  /-- Rule `→ ⩾₂`: from `φ₁ → φ₂ ⩾₂ i` and fresh `j`, branch into `i ≤ 0` or
  `φ₁ ⩽₂ j, φ₂ ⩾₂ i + j, j ≤ 1 - i`. -/
  | impGe2 (φ₁ φ₂ i) (j : ℕ) (h : .ge2 (.imp φ₁ φ₂) i ∈ B.labelled) (hf : B.maxVar < j) :
      TableauBinaryStep B (B.extend [] [.le i .zero])
        (B.extend [.le2 φ₁ (.var j), .ge2 φ₂ (.add i (.var j))] [.le (.var j) (.oneSub i)])

/-- Finite derivation trees in the constraint tableau calculus `𝒯(Ł²_△)`. -/
inductive TableauTree (V : Type*) : TableauBranch V → Type _ where
  /-- Unexpanded leaf branch. -/
  | leaf (B : TableauBranch V) : TableauTree V B
  /-- Application of a unary rule extending `B` to `B'`. -/
  | unary {B B' : TableauBranch V} (step : TableauUnaryStep B B') (sub : TableauTree V B') :
      TableauTree V B
  /-- Application of a binary rule splitting `B` into `B₁` and `B₂`. -/
  | binary {B B₁ B₂ : TableauBranch V} (step : TableauBinaryStep B B₁ B₂)
      (left : TableauTree V B₁) (right : TableauTree V B₂) : TableauTree V B

/-- Predicate stating that every leaf branch of a `TableauTree` is closed. -/
def TableauTree.AllBranchesClosed {V : Type*} : {B : TableauBranch V} → TableauTree V B → Prop
  | B, .leaf _ => B.IsClosed
  | _, .unary _ sub => sub.AllBranchesClosed
  | _, .binary _ left right => left.AllBranchesClosed ∧ right.AllBranchesClosed

@[simp, grind =] theorem TableauTree.allBranchesClosed_leaf {V : Type*} (B : TableauBranch V) :
    (TableauTree.leaf B).AllBranchesClosed ↔ B.IsClosed := Iff.rfl
@[simp, grind =] theorem TableauTree.allBranchesClosed_unary {V : Type*} {B B' : TableauBranch V}
    (step : TableauUnaryStep B B') (sub : TableauTree V B') :
    (TableauTree.unary step sub).AllBranchesClosed ↔ sub.AllBranchesClosed := Iff.rfl
@[simp, grind =] theorem TableauTree.allBranchesClosed_binary {V : Type*}
    {B B₁ B₂ : TableauBranch V} (step : TableauBinaryStep B B₁ B₂)
    (left : TableauTree V B₁) (right : TableauTree V B₂) :
    (TableauTree.binary step left right).AllBranchesClosed ↔
      left.AllBranchesClosed ∧ right.AllBranchesClosed := Iff.rfl

/-- Initial tableau branch `{φ ⩽₁ c₀, c₀ < 1}` for refuting `Ł²_△`-validity of `φ`. -/
def initialTableauBranch {V : Type*} (φ : Luk2TriForm V) : TableauBranch V :=
  ⟨[.le1 φ (.var 0)], [.lt (.var 0) .one]⟩
theorem initialTableauBranch_def {V : Type*} (φ : Luk2TriForm V) :
    initialTableauBranch φ = ⟨[.le1 φ (.var 0)], [.lt (.var 0) .one]⟩ := rfl
/-- Existence of a closed `𝒯(Ł²_△)` constraint tableau starting from `initialTableauBranch φ`. -/
def HasTableauProof {V : Type*} (φ : Luk2TriForm V) : Prop :=
  ∃ T : TableauTree V (initialTableauBranch φ), T.AllBranchesClosed
theorem hasTableauProof_def {V : Type*} (φ : Luk2TriForm V) :
    HasTableauProof φ ↔ ∃ T : TableauTree V (initialTableauBranch φ), T.AllBranchesClosed :=
  Iff.rfl

/-! ### Section 2: Soundness and Completeness of `𝒯(Ł²_△)` -/

private def SemanticBranchSat {V : Type*} (B : TableauBranch V) : Prop :=
  ∃ (v₁ v₂ : V → ℝ) (y : ℕ → ℝ), (∀ p, v₁ p ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ p, v₂ p ∈ Set.Icc (0 : ℝ) 1) ∧
    B.SatisfiedBy (fun ψ ↦ ψ.eval₁ v₁ v₂) (fun ψ ↦ ψ.eval₂ v₁ v₂) y

private lemma extend_semanticSat {V : Type*} {B : TableauBranch V} {v₁ v₂ : V → ℝ} {y : ℕ → ℝ}
    (hv₁ : ∀ p, v₁ p ∈ Set.Icc (0 : ℝ) 1) (hv₂ : ∀ p, v₂ p ∈ Set.Icc (0 : ℝ) 1)
    (hsat : B.SatisfiedBy (fun ψ ↦ ψ.eval₁ v₁ v₂) (fun ψ ↦ ψ.eval₂ v₁ v₂) y)
    {lfs : List (LabelledForm V)} {ncs : List NumConstraint}
    (hlfs : ∀ lf ∈ lfs, lf.SatisfiedBy (fun ψ ↦ ψ.eval₁ v₁ v₂) (fun ψ ↦ ψ.eval₂ v₁ v₂) y)
    (hncs : ∀ nc ∈ ncs, nc.SatisfiedBy y) : SemanticBranchSat (B.extend lfs ncs) :=
  ⟨v₁, v₂, y, hv₁, hv₂, hsat.1, hsat.2.1,
    fun lf h ↦ (List.mem_append.mp h).elim (hlfs lf) (hsat.2.2.1 lf),
    fun nc h ↦ (List.mem_append.mp h).elim (hncs nc) (hsat.2.2.2 nc)⟩

private lemma extend_fresh_semanticSat {V : Type*} {B : TableauBranch V} {v₁ v₂ : V → ℝ}
    {y : ℕ → ℝ} (hv₁ : ∀ p, v₁ p ∈ Set.Icc (0 : ℝ) 1) (hv₂ : ∀ p, v₂ p ∈ Set.Icc (0 : ℝ) 1)
    (hsat : B.SatisfiedBy (fun ψ ↦ ψ.eval₁ v₁ v₂) (fun ψ ↦ ψ.eval₂ v₁ v₂) y)
    {j : ℕ} (hfresh : B.maxVar < j) {val : ℝ} (hval : val ∈ Set.Icc (0 : ℝ) 1)
    {lfs : List (LabelledForm V)} {ncs : List NumConstraint}
    (hlfs : ∀ lf ∈ lfs, lf.SatisfiedBy (fun ψ ↦ ψ.eval₁ v₁ v₂) (fun ψ ↦ ψ.eval₂ v₁ v₂)
      (fun k ↦ if k = j then val else y k))
    (hncs : ∀ nc ∈ ncs, nc.SatisfiedBy (fun k ↦ if k = j then val else y k)) :
    SemanticBranchSat (B.extend lfs ncs) := by
  let y' : ℕ → ℝ := fun k ↦ if k = j then val else y k
  have hag : ∀ m ≤ B.maxVar, ∀ k ≤ m, y' k = y k := fun m hm k hk ↦ by
    dsimp only [y']; split_ifs with hkj
    · omega
    · rfl
  refine extend_semanticSat hv₁ hv₂ ⟨hsat.1, fun k ↦ ?_, fun lf hlf ↦ ?_, fun nc hnc ↦ ?_⟩ hlfs hncs
  · split_ifs; exacts [hval, hsat.2.1 k]
  · exact (lf.satisfiedBy_congr (hag _ (B.term_maxVar_le hlf))).mpr (hsat.2.2.1 lf hlf)
  · exact (nc.satisfiedBy_congr (hag _ (B.numConstraint_maxVar_le hnc))).mpr (hsat.2.2.2 nc hnc)

private lemma eval_update_fresh {B_max : ℕ} {i : TableauTerm} (hi : i.maxVar ≤ B_max)
    {j : ℕ} (hfresh : B_max < j) (y : ℕ → ℝ) (val : ℝ) :
    i.eval (fun k ↦ if k = j then val else y k) = i.eval y := by
  refine i.eval_congr fun k hk ↦ ?_
  split_ifs with hkj
  · omega
  · rfl

private lemma unaryStep_preserves_semanticSat {V : Type*} {B B' : TableauBranch V}
    (step : TableauUnaryStep B B') (h : SemanticBranchSat B) : SemanticBranchSat B' := by
  rcases h with ⟨v₁, v₂, y, hv₁, hv₂, hsat⟩; have hlf := hsat.2.2.1
  have ext1 {lf} (hl : lf.SatisfiedBy (fun ψ ↦ ψ.eval₁ v₁ v₂) (fun ψ ↦ ψ.eval₂ v₁ v₂) y) :
      SemanticBranchSat (B.extend [lf] []) :=
    extend_semanticSat hv₁ hv₂ hsat (List.forall_mem_singleton.mpr hl) (by simp)
  cases step with
  | negLe1 _ i hm => exact ext1 (hlf (.le1 _ i) hm)
  | negLe2 _ i hm => exact ext1 (hlf (.le2 _ i) hm)
  | negGe1 _ i hm => exact ext1 (hlf (.ge1 _ i) hm)
  | negGe2 _ i hm => exact ext1 (hlf (.ge2 _ i) hm)
  | simLe1 φ i hm =>
    have hi : 1 - φ.eval₁ v₁ v₂ ≤ i.eval y := by
      simpa only [LabelledForm.satisfiedBy_le1, Luk2TriForm.eval₁_sim, lukSim_def] using hlf _ hm
    exact extend_semanticSat hv₁ hv₂ hsat (by simp; linarith) (by simp)
  | simLe2 φ i hm =>
    have hi : 1 - φ.eval₂ v₁ v₂ ≤ i.eval y := by
      simpa only [LabelledForm.satisfiedBy_le2, Luk2TriForm.eval₂_sim, lukSim_def] using hlf _ hm
    exact extend_semanticSat hv₁ hv₂ hsat (by simp; linarith) (by simp)
  | simGe1 φ i hm =>
    have hi : i.eval y ≤ 1 - φ.eval₁ v₁ v₂ := by
      simpa only [LabelledForm.satisfiedBy_ge1, Luk2TriForm.eval₁_sim, lukSim_def] using hlf _ hm
    exact extend_semanticSat hv₁ hv₂ hsat (by simp; linarith) (by simp)
  | simGe2 φ i hm =>
    have hi : i.eval y ≤ 1 - φ.eval₂ v₁ v₂ := by
      simpa only [LabelledForm.satisfiedBy_ge2, Luk2TriForm.eval₂_sim, lukSim_def] using hlf _ hm
    exact extend_semanticSat hv₁ hv₂ hsat (by simp; linarith) (by simp)
  | impLe2 φ₁ φ₂ i j hm hf =>
    have hraw : max 0 (φ₂.eval₂ v₁ v₂ - φ₁.eval₂ v₁ v₂) ≤ i.eval y := by
      simpa only [LabelledForm.satisfiedBy_le2, Luk2TriForm.eval₂_imp, lukSub_def] using hlf _ hm
    have hi : φ₂.eval₂ v₁ v₂ - φ₁.eval₂ v₁ v₂ ≤ i.eval y := (le_max_right _ _).trans hraw
    have hieq : i.eval (fun k ↦ if k = j then φ₁.eval₂ v₁ v₂ else y k) = i.eval y :=
      eval_update_fresh (B.term_maxVar_le hm) hf y _
    exact extend_fresh_semanticSat hv₁ hv₂ hsat hf (hsat.1 φ₁).2 (by simp [hieq]; linarith)
      (by simp)
  | impGe1 φ₁ φ₂ i j hm hf =>
    have hraw : i.eval y ≤ min 1 (1 - φ₁.eval₁ v₁ v₂ + φ₂.eval₁ v₁ v₂) := by
      simpa only [LabelledForm.satisfiedBy_ge1, Luk2TriForm.eval₁_imp, lukImp_def] using hlf _ hm
    have hi : i.eval y ≤ 1 - φ₁.eval₁ v₁ v₂ + φ₂.eval₁ v₁ v₂ := hraw.trans (min_le_right _ _)
    have hieq : i.eval (fun k ↦ if k = j then φ₂.eval₁ v₁ v₂ else y k) = i.eval y :=
      eval_update_fresh (B.term_maxVar_le hm) hf y _
    exact extend_fresh_semanticSat hv₁ hv₂ hsat hf (hsat.1 φ₂).1 (by simp [hieq]; linarith)
      (by simp)

private lemma binaryStep_preserves_semanticSat {V : Type*} {B B₁ B₂ : TableauBranch V}
    (step : TableauBinaryStep B B₁ B₂) (h : SemanticBranchSat B) :
    SemanticBranchSat B₁ ∨ SemanticBranchSat B₂ := by
  rcases h with ⟨v₁, v₂, y, hv₁, hv₂, hsat⟩; have hlf := hsat.2.2.1
  cases step with
  | triGe1 φ i j hm hf =>
    have hi : i.eval y ≤ lukTri (φ.eval₁ v₁ v₂) := hlf _ hm
    by_cases hφ1 : φ.eval₁ v₁ v₂ = 1
    · exact Or.inr (extend_fresh_semanticSat hv₁ hv₂ hsat hf ⟨by norm_num, le_rfl⟩
        (by simp [hφ1]) (by simp))
    · rw [lukTri_of_ne_one hφ1] at hi
      exact Or.inl (extend_semanticSat hv₁ hv₂ hsat (by simp) (by simp [hi]))
  | triLe1 φ i j hm hf =>
    have hi : lukTri (φ.eval₁ v₁ v₂) ≤ i.eval y := hlf _ hm
    by_cases hφ1 : φ.eval₁ v₁ v₂ = 1
    · rw [hφ1, lukTri_one] at hi
      exact Or.inl (extend_semanticSat hv₁ hv₂ hsat (by simp) (by simp [hi]))
    · exact Or.inr (extend_fresh_semanticSat hv₁ hv₂ hsat hf (hsat.1 φ).1
        (by simp) (by simp [lt_of_le_of_ne (hsat.1 φ).1.2 hφ1]))
  | triLe2 φ i j hm hf =>
    have hi : lukDualTri (φ.eval₂ v₁ v₂) ≤ i.eval y := hlf _ hm
    by_cases hφ0 : φ.eval₂ v₁ v₂ = 0
    · exact Or.inr (extend_fresh_semanticSat hv₁ hv₂ hsat hf ⟨le_rfl, by norm_num⟩
        (by simp [hφ0]) (by simp))
    · rw [lukDualTri_of_ne_zero hφ0] at hi
      exact Or.inl (extend_semanticSat hv₁ hv₂ hsat (by simp) (by simp [hi]))
  | triGe2 φ i j hm hf =>
    have hi : i.eval y ≤ lukDualTri (φ.eval₂ v₁ v₂) := hlf _ hm
    by_cases hφ0 : φ.eval₂ v₁ v₂ = 0
    · rw [hφ0, lukDualTri_zero] at hi
      exact Or.inl (extend_semanticSat hv₁ hv₂ hsat (by simp) (by simp [hi]))
    · exact Or.inr (extend_fresh_semanticSat hv₁ hv₂ hsat hf (hsat.1 φ).2
        (by simp) (by simp [lt_of_le_of_ne (hsat.1 φ).2.1 (Ne.symm hφ0)]))
  | impLe1 φ₁ φ₂ i j hm hf =>
    have hi : min 1 (1 - φ₁.eval₁ v₁ v₂ + φ₂.eval₁ v₁ v₂) ≤ i.eval y := by
      simpa only [LabelledForm.satisfiedBy_le1, Luk2TriForm.eval₁_imp, lukImp_def] using hlf _ hm
    rcases le_or_gt 1 (i.eval y) with h1i | hilt1
    · exact Or.inl (extend_semanticSat hv₁ hv₂ hsat (by simp) (by simp [h1i]))
    · have hlin : 1 - φ₁.eval₁ v₁ v₂ + φ₂.eval₁ v₁ v₂ ≤ i.eval y := by
        rcases le_total 1 (1 - φ₁.eval₁ v₁ v₂ + φ₂.eval₁ v₁ v₂) with h | h
        · rw [min_eq_left h] at hi; linarith
        · rwa [min_eq_right h] at hi
      have hieq : i.eval (fun k ↦ if k = j then φ₂.eval₁ v₁ v₂ else y k) = i.eval y :=
        eval_update_fresh (B.term_maxVar_le hm) hf y _
      exact Or.inr (extend_fresh_semanticSat hv₁ hv₂ hsat hf (hsat.1 φ₂).1
        (by simp [hieq]; linarith) (by simp [hieq]; linarith [(hsat.1 φ₁).1.2]))
  | impGe2 φ₁ φ₂ i j hm hf =>
    have hi : i.eval y ≤ max 0 (φ₂.eval₂ v₁ v₂ - φ₁.eval₂ v₁ v₂) := by
      simpa only [LabelledForm.satisfiedBy_ge2, Luk2TriForm.eval₂_imp, lukSub_def] using hlf _ hm
    rcases le_or_gt (i.eval y) 0 with hi0 | hipos
    · exact Or.inl (extend_semanticSat hv₁ hv₂ hsat (by simp) (by simp [hi0]))
    · have hlin : i.eval y ≤ φ₂.eval₂ v₁ v₂ - φ₁.eval₂ v₁ v₂ := by
        rcases le_total 0 (φ₂.eval₂ v₁ v₂ - φ₁.eval₂ v₁ v₂) with h | h
        · rwa [max_eq_right h] at hi
        · rw [max_eq_left h] at hi; linarith
      have hieq : i.eval (fun k ↦ if k = j then φ₁.eval₂ v₁ v₂ else y k) = i.eval y :=
        eval_update_fresh (B.term_maxVar_le hm) hf y _
      exact Or.inr (extend_fresh_semanticSat hv₁ hv₂ hsat hf (hsat.1 φ₁).2
        (by simp [hieq]; linarith) (by simp [hieq]; linarith [(hsat.1 φ₂).2.2]))

private lemma tableauTree_not_closed_of_semanticSat {V : Type*} :
    ∀ {B : TableauBranch V} (T : TableauTree V B), SemanticBranchSat B → ¬ T.AllBranchesClosed
  | _, .leaf _, ⟨_, _, y, _, _, hsat⟩, hcl => hcl ⟨_, _, y, hsat⟩
  | _, .unary step sub, hsat, hcl =>
    tableauTree_not_closed_of_semanticSat sub (unaryStep_preserves_semanticSat step hsat) hcl
  | _, .binary step left right, hsat, hcl =>
    (binaryStep_preserves_semanticSat step hsat).elim
      (fun h1 ↦ tableauTree_not_closed_of_semanticSat left h1 hcl.1)
      (fun h2 ↦ tableauTree_not_closed_of_semanticSat right h2 hcl.2)

/-- Soundness of `𝒯(Ł²_△)` constraint tableaux: every tableau-provable formula is `Ł²_△`-valid. -/
theorem luk2TriValid_of_hasTableauProof {V : Type*} {φ : Luk2TriForm V}
    (hproof : HasTableauProof φ) : Luk2TriValid φ := by
  rw [luk2TriValid_iff_forall_eval₁_eq_one]; intro v₁ v₂ hv₁ hv₂
  rcases hproof with ⟨T, hclosed⟩; by_contra hne1
  have hmem := (Luk2TriForm.eval_mem_Icc hv₁ hv₂ φ).1
  exact tableauTree_not_closed_of_semanticSat T
    ⟨v₁, v₂, fun _ ↦ φ.eval₁ v₁ v₂, hv₁, hv₂,
      fun ψ ↦ Luk2TriForm.eval_mem_Icc hv₁ hv₂ ψ, fun _ ↦ hmem,
      by simp [initialTableauBranch_def],
      by simp [initialTableauBranch_def, lt_of_le_of_ne hmem.2 hne1]⟩ hclosed

private def DecomposedOn {V : Type*} (B : TableauBranch V) : LabelledForm V → Prop
  | .le1 (.var _) _ | .le2 (.var _) _ | .ge1 (.var _) _ | .ge2 (.var _) _ => True
  | .le1 (.neg φ) i => .le2 φ i ∈ B.labelled
  | .le2 (.neg φ) i => .le1 φ i ∈ B.labelled
  | .ge1 (.neg φ) i => .ge2 φ i ∈ B.labelled
  | .ge2 (.neg φ) i => .ge1 φ i ∈ B.labelled
  | .le1 (.sim φ) i => .ge1 φ (.oneSub i) ∈ B.labelled
  | .le2 (.sim φ) i => .ge2 φ (.oneSub i) ∈ B.labelled
  | .ge1 (.sim φ) i => .le1 φ (.oneSub i) ∈ B.labelled
  | .ge2 (.sim φ) i => .le2 φ (.oneSub i) ∈ B.labelled
  | .ge1 (.tri φ) i => .le i .zero ∈ B.numConstraints ∨
      ∃ j, .ge1 φ (.var j) ∈ B.labelled ∧ .le .one (.var j) ∈ B.numConstraints
  | .le1 (.tri φ) i => .le .one i ∈ B.numConstraints ∨
      ∃ j, .le1 φ (.var j) ∈ B.labelled ∧ .lt (.var j) .one ∈ B.numConstraints
  | .le2 (.tri φ) i => .le .one i ∈ B.numConstraints ∨
      ∃ j, .le2 φ (.var j) ∈ B.labelled ∧ .le (.var j) .zero ∈ B.numConstraints
  | .ge2 (.tri φ) i => .le i .zero ∈ B.numConstraints ∨
      ∃ j, .ge2 φ (.var j) ∈ B.labelled ∧ .lt .zero (.var j) ∈ B.numConstraints
  | .le1 (.imp φ₁ φ₂) i => .le .one i ∈ B.numConstraints ∨
      ∃ j, .ge1 φ₁ (.oneSubAdd i (.var j)) ∈ B.labelled ∧
        .le1 φ₂ (.var j) ∈ B.labelled ∧ .le (.var j) i ∈ B.numConstraints
  | .le2 (.imp φ₁ φ₂) i =>
      ∃ j, .ge2 φ₁ (.var j) ∈ B.labelled ∧ .le2 φ₂ (.add i (.var j)) ∈ B.labelled
  | .ge1 (.imp φ₁ φ₂) i =>
      ∃ j, .le1 φ₁ (.oneSubAdd i (.var j)) ∈ B.labelled ∧ .ge1 φ₂ (.var j) ∈ B.labelled
  | .ge2 (.imp φ₁ φ₂) i => .le i .zero ∈ B.numConstraints ∨
      ∃ j, .le2 φ₁ (.var j) ∈ B.labelled ∧ .ge2 φ₂ (.add i (.var j)) ∈ B.labelled ∧
        .le (.var j) (.oneSub i) ∈ B.numConstraints

private lemma decomposedOn_extend {V : Type*} {B : TableauBranch V} {lfs : List (LabelledForm V)}
    {ncs : List NumConstraint} {lf : LabelledForm V} (h : DecomposedOn B lf) :
    DecomposedOn (B.extend lfs ncs) lf := by
  rcases lf with ⟨f, i⟩ | ⟨f, i⟩ | ⟨f, i⟩ | ⟨f, i⟩ <;> cases f
  · exact trivial
  · exact List.mem_append_right _ h
  · exact List.mem_append_right _ h
  · exact h.elim (Or.inl ∘ List.mem_append_right _)
      fun ⟨j, a, b⟩ ↦ Or.inr ⟨j, List.mem_append_right _ a, List.mem_append_right _ b⟩
  · exact h.elim (Or.inl ∘ List.mem_append_right _) fun ⟨j, a, b, c⟩ ↦
      Or.inr ⟨j, List.mem_append_right _ a, List.mem_append_right _ b, List.mem_append_right _ c⟩
  · exact trivial
  · exact List.mem_append_right _ h
  · exact List.mem_append_right _ h
  · exact h.elim (Or.inl ∘ List.mem_append_right _)
      fun ⟨j, a, b⟩ ↦ Or.inr ⟨j, List.mem_append_right _ a, List.mem_append_right _ b⟩
  · exact let ⟨j, a, b⟩ := h; ⟨j, List.mem_append_right _ a, List.mem_append_right _ b⟩
  · exact trivial
  · exact List.mem_append_right _ h
  · exact List.mem_append_right _ h
  · exact h.elim (Or.inl ∘ List.mem_append_right _)
      fun ⟨j, a, b⟩ ↦ Or.inr ⟨j, List.mem_append_right _ a, List.mem_append_right _ b⟩
  · exact let ⟨j, a, b⟩ := h; ⟨j, List.mem_append_right _ a, List.mem_append_right _ b⟩
  · exact trivial
  · exact List.mem_append_right _ h
  · exact List.mem_append_right _ h
  · exact h.elim (Or.inl ∘ List.mem_append_right _)
      fun ⟨j, a, b⟩ ↦ Or.inr ⟨j, List.mem_append_right _ a, List.mem_append_right _ b⟩
  · exact h.elim (Or.inl ∘ List.mem_append_right _) fun ⟨j, a, b, c⟩ ↦
      Or.inr ⟨j, List.mem_append_right _ a, List.mem_append_right _ b, List.mem_append_right _ c⟩

private def IsSaturatedBranch {V : Type*} (B : TableauBranch V) : Prop :=
  ∀ lf ∈ B.labelled, DecomposedOn B lf
private def AllLeavesSaturated {V : Type*} : {B : TableauBranch V} → TableauTree V B → Prop
  | B, .leaf _ => IsSaturatedBranch B
  | _, .unary _ sub => AllLeavesSaturated sub
  | _, .binary _ left right => AllLeavesSaturated left ∧ AllLeavesSaturated right
private def pendingWeight {V : Type*} : List (LabelledForm V) → ℕ
  | [] => 0
  | lf :: tl => 3 ^ lf.form.size + pendingWeight tl

private lemma pow3_add_lt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    3 ^ a + 3 ^ b < 3 ^ (a + b + 1) := by
  have h1 : 3 ^ a ≤ 3 ^ (a + b) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 3 ^ b ≤ 3 ^ (a + b) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 0 < 3 ^ (a + b) := Nat.pow_pos (by decide)
  have h4 : 3 ^ (a + b + 1) = 3 * 3 ^ (a + b) := by rw [Nat.pow_succ]; omega
  omega

private def BranchPendingInv {V : Type*} (B : TableauBranch V)
    (pending : List (LabelledForm V)) : Prop :=
  (∀ x ∈ pending, x ∈ B.labelled) ∧ (∀ lf ∈ B.labelled, lf ∈ pending ∨ DecomposedOn B lf)

private lemma branchPendingInv_extend {V : Type*} {B : TableauBranch V} {hd : LabelledForm V}
    {tl lfs : List (LabelledForm V)} {ncs : List NumConstraint}
    (hinv : BranchPendingInv B (hd :: tl)) (hhd_dec : DecomposedOn (B.extend lfs ncs) hd) :
    BranchPendingInv (B.extend lfs ncs) (lfs ++ tl) :=
  ⟨fun x hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left _)
      fun htl ↦ List.mem_append_right _ (hinv.1 x (List.mem_cons_of_mem _ htl)),
    fun lf hlf ↦ (List.mem_append.mp hlf).elim (Or.inl ∘ List.mem_append_left _) fun hold ↦
      (hinv.2 lf hold).elim
        (fun hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ Or.inr hhd_dec)
          (Or.inl ∘ List.mem_append_right _))
        (Or.inr ∘ decomposedOn_extend)⟩

private def expandStep {V : Type*} (B : TableauBranch V) (hd : LabelledForm V)
    (hhd : hd ∈ B.labelled) :
    PLift (DecomposedOn B hd) ⊕
      (Σ B' lfs, TableauUnaryStep B B' × PLift (B' = B.extend lfs [] ∧
        DecomposedOn B' hd ∧ pendingWeight lfs < 3 ^ hd.form.size)) ⊕
      (Σ B₁ B₂ lfs ncs₁ ncs₂, TableauBinaryStep B B₁ B₂ ×
        PLift (B₁ = B.extend [] ncs₁ ∧ B₂ = B.extend lfs ncs₂ ∧
          DecomposedOn B₁ hd ∧ DecomposedOn B₂ hd ∧ pendingWeight lfs < 3 ^ hd.form.size)) := by
  let j := B.maxVar + 1; have hj : B.maxVar < j := Nat.lt_succ_self _
  have h1 (φ : Luk2TriForm V) (lf : LabelledForm V) (hlf : lf.form = φ) :
      pendingWeight [lf] < 3 ^ (φ.size + 1) := by
    have : 3 ^ φ.size < 3 ^ (φ.size + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    dsimp [pendingWeight]; rw [hlf]; omega
  have h2 (φ₁ φ₂ : Luk2TriForm V) (lf₁ lf₂ : LabelledForm V) (e1 : lf₁.form = φ₁)
      (e2 : lf₂.form = φ₂) : pendingWeight [lf₁, lf₂] < 3 ^ (φ₁.size + φ₂.size + 1) := by
    have := pow3_add_lt φ₁.size_pos φ₂.size_pos
    dsimp [pendingWeight]; rw [e1, e2]; omega
  rcases hd with ⟨f, i⟩ | ⟨f, i⟩ | ⟨f, i⟩ | ⟨f, i⟩ <;> cases f
  · exact Sum.inl ⟨trivial⟩
  · exact Sum.inr (Sum.inl ⟨_, [_], .negLe1 _ i hhd, ⟨⟨rfl, List.mem_cons_self .., h1 _ _ rfl⟩⟩⟩)
  · exact Sum.inr (Sum.inl ⟨_, [_], .simLe1 _ i hhd, ⟨⟨rfl, List.mem_cons_self .., h1 _ _ rfl⟩⟩⟩)
  · exact Sum.inr (Sum.inr ⟨_, _, [_], [_], [_], .triLe1 _ i j hhd hj, ⟨⟨rfl, rfl,
      Or.inl (List.mem_cons_self ..),
      Or.inr ⟨j, List.mem_cons_self .., List.mem_cons_self ..⟩, h1 _ _ rfl⟩⟩⟩)
  · exact Sum.inr (Sum.inr ⟨_, _, [_, _], [_], [_], .impLe1 _ _ i j hhd hj, ⟨⟨rfl, rfl,
      Or.inl (List.mem_cons_self ..), Or.inr ⟨j, List.mem_cons_self ..,
        List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_self ..⟩,
      h2 _ _ _ _ rfl rfl⟩⟩⟩)
  · exact Sum.inl ⟨trivial⟩
  · exact Sum.inr (Sum.inl ⟨_, [_], .negLe2 _ i hhd, ⟨⟨rfl, List.mem_cons_self .., h1 _ _ rfl⟩⟩⟩)
  · exact Sum.inr (Sum.inl ⟨_, [_], .simLe2 _ i hhd, ⟨⟨rfl, List.mem_cons_self .., h1 _ _ rfl⟩⟩⟩)
  · exact Sum.inr (Sum.inr ⟨_, _, [_], [_], [_], .triLe2 _ i j hhd hj, ⟨⟨rfl, rfl,
      Or.inl (List.mem_cons_self ..),
      Or.inr ⟨j, List.mem_cons_self .., List.mem_cons_self ..⟩, h1 _ _ rfl⟩⟩⟩)
  · exact Sum.inr (Sum.inl ⟨_, [_, _], .impLe2 _ _ i j hhd hj, ⟨⟨rfl,
      ⟨j, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩,
      h2 _ _ _ _ rfl rfl⟩⟩⟩)
  · exact Sum.inl ⟨trivial⟩
  · exact Sum.inr (Sum.inl ⟨_, [_], .negGe1 _ i hhd, ⟨⟨rfl, List.mem_cons_self .., h1 _ _ rfl⟩⟩⟩)
  · exact Sum.inr (Sum.inl ⟨_, [_], .simGe1 _ i hhd, ⟨⟨rfl, List.mem_cons_self .., h1 _ _ rfl⟩⟩⟩)
  · exact Sum.inr (Sum.inr ⟨_, _, [_], [_], [_], .triGe1 _ i j hhd hj, ⟨⟨rfl, rfl,
      Or.inl (List.mem_cons_self ..),
      Or.inr ⟨j, List.mem_cons_self .., List.mem_cons_self ..⟩, h1 _ _ rfl⟩⟩⟩)
  · exact Sum.inr (Sum.inl ⟨_, [_, _], .impGe1 _ _ i j hhd hj, ⟨⟨rfl,
      ⟨j, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩,
      h2 _ _ _ _ rfl rfl⟩⟩⟩)
  · exact Sum.inl ⟨trivial⟩
  · exact Sum.inr (Sum.inl ⟨_, [_], .negGe2 _ i hhd, ⟨⟨rfl, List.mem_cons_self .., h1 _ _ rfl⟩⟩⟩)
  · exact Sum.inr (Sum.inl ⟨_, [_], .simGe2 _ i hhd, ⟨⟨rfl, List.mem_cons_self .., h1 _ _ rfl⟩⟩⟩)
  · exact Sum.inr (Sum.inr ⟨_, _, [_], [_], [_], .triGe2 _ i j hhd hj, ⟨⟨rfl, rfl,
      Or.inl (List.mem_cons_self ..),
      Or.inr ⟨j, List.mem_cons_self .., List.mem_cons_self ..⟩, h1 _ _ rfl⟩⟩⟩)
  · exact Sum.inr (Sum.inr ⟨_, _, [_, _], [_], [_], .impGe2 _ _ i j hhd hj, ⟨⟨rfl, rfl,
      Or.inl (List.mem_cons_self ..), Or.inr ⟨j, List.mem_cons_self ..,
        List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_self ..⟩,
      h2 _ _ _ _ rfl rfl⟩⟩⟩)

private lemma pendingWeight_append {V : Type*} (l₁ l₂ : List (LabelledForm V)) :
    pendingWeight (l₁ ++ l₂) = pendingWeight l₁ + pendingWeight l₂ := by
  induction l₁ with
  | nil => simp [pendingWeight]
  | cons _ _ ih => simp [pendingWeight, ih, Nat.add_assoc]

private lemma exists_saturated_tableauTree {V : Type*} (B₀ : TableauBranch V) :
    ∃ T : TableauTree V B₀, AllLeavesSaturated T := by
  suffices h : ∀ (w : ℕ) (pending : List (LabelledForm V)) (B : TableauBranch V),
      pendingWeight pending ≤ w → BranchPendingInv B pending →
      ∃ T : TableauTree V B, AllLeavesSaturated T from
    h (pendingWeight B₀.labelled) B₀.labelled B₀ le_rfl ⟨fun _ hx ↦ hx, fun _ hx ↦ Or.inl hx⟩
  intro w; induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro pending B hw hinv; cases pending with
    | nil => exact ⟨.leaf B, fun lf hlf ↦ (hinv.2 lf hlf).elim (fun h ↦ by cases h) id⟩
    | cons hd tl =>
      have hpow : 0 < 3 ^ hd.form.size := Nat.pow_pos (by decide)
      have hwtl : pendingWeight tl < w := by dsimp [pendingWeight] at hw; omega
      rcases expandStep B hd (hinv.1 hd (List.mem_cons_self ..)) with
        ⟨⟨hdec⟩⟩ | ⟨B', lfs, step, ⟨rfl, hdec, hlt⟩⟩ |
          ⟨B₁, B₂, lfs, ncs₁, ncs₂, step, ⟨rfl, rfl, hdec1, hdec2, hlt⟩⟩
      · exact ih _ hwtl tl B le_rfl ⟨fun x hx ↦ hinv.1 x (List.mem_cons_of_mem _ hx),
          fun lf hlf ↦ (hinv.2 lf hlf).elim
            (fun hp ↦ (List.mem_cons.mp hp).elim (fun e ↦ e ▸ Or.inr hdec) Or.inl) Or.inr⟩
      · have hw' : pendingWeight (lfs ++ tl) < w := by
          rw [pendingWeight_append]; dsimp [pendingWeight] at hw; omega
        obtain ⟨T, hT⟩ := ih _ hw' (lfs ++ tl) _ le_rfl (branchPendingInv_extend hinv hdec)
        exact ⟨.unary step T, hT⟩
      · have hw' : pendingWeight (lfs ++ tl) < w := by
          rw [pendingWeight_append]; dsimp [pendingWeight] at hw; omega
        obtain ⟨T₁, hT₁⟩ := ih _ hwtl ([] ++ tl) _ le_rfl (branchPendingInv_extend hinv hdec1)
        obtain ⟨T₂, hT₂⟩ := ih _ hw' (lfs ++ tl) _ le_rfl (branchPendingInv_extend hinv hdec2)
        exact ⟨.binary step T₁ T₂, hT₁, hT₂⟩

private lemma semanticBranchSat_of_saturated_open {V : Type*} {B : TableauBranch V}
    (hsat_br : IsSaturatedBranch B) (hopen : B.HasSolution) : SemanticBranchSat B := by
  rcases hopen with ⟨xL, xR, y, hxIcc, hyIcc, hlf_sat, hnc_sat⟩
  let v₁ : V → ℝ := fun p ↦ xL (.var p); let v₂ : V → ℝ := fun p ↦ xR (.var p)
  have hv₁ : ∀ p, v₁ p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ (hxIcc (.var p)).1
  have hv₂ : ∀ p, v₂ p ∈ Set.Icc (0 : ℝ) 1 := fun p ↦ (hxIcc (.var p)).2
  have hmain : ∀ (s : ℕ) (lf : LabelledForm V), lf.form.size ≤ s → lf ∈ B.labelled →
      lf.SatisfiedBy (fun ψ ↦ ψ.eval₁ v₁ v₂) (fun ψ ↦ ψ.eval₂ v₁ v₂) y := by
    intro s; induction s with
    | zero => intro lf hs; exact absurd hs (Nat.not_le_of_gt lf.form.size_pos)
    | succ s ih =>
      intro lf hs hmem; have hdec := hsat_br lf hmem
      rcases lf with ⟨f, i⟩ | ⟨f, i⟩ | ⟨f, i⟩ | ⟨f, i⟩
      · cases f with
        | var _ => exact hlf_sat _ hmem
        | neg φ => exact ih (.le2 φ i) (by simpa [LabelledForm.form] using hs) hdec
        | sim φ =>
          have hsub := ih (.ge1 φ (.oneSub i)) (by simpa [LabelledForm.form] using hs) hdec
          simp only [LabelledForm.satisfiedBy_le1, LabelledForm.satisfiedBy_ge1,
            Luk2TriForm.eval₁_sim, lukSim_def, TableauTerm.eval_oneSub] at hsub ⊢; linarith
        | tri φ =>
          rcases hdec with h1 | ⟨j, hj1, hj2⟩
          · exact (lukTri_mem_Icc _).2.trans (hnc_sat _ h1)
          · have hφ := ih (.le1 φ (.var j)) (by simpa [LabelledForm.form] using hs) hj1
            have hjlt : y j < 1 := hnc_sat _ hj2
            have hne1 : φ.eval₁ v₁ v₂ ≠ 1 := by
              simp only [LabelledForm.satisfiedBy_le1, TableauTerm.eval_var] at hφ; linarith
            simp [lukTri_of_ne_one hne1, (hxIcc (.tri φ)).1.1.trans (hlf_sat _ hmem)]
        | imp φ₁ φ₂ =>
          rcases hdec with h1 | ⟨j, hj1, hj2, _⟩
          · rw [LabelledForm.satisfiedBy_le1, Luk2TriForm.eval₁_imp, lukImp_def]
            exact (min_le_left 1 _).trans (hnc_sat _ h1)
          · dsimp [LabelledForm.form] at hs
            have h1 := ih (.ge1 φ₁ (.oneSubAdd i (.var j)))
              (by dsimp [LabelledForm.form]; omega) hj1
            have h2 := ih (.le1 φ₂ (.var j)) (by dsimp [LabelledForm.form]; omega) hj2
            simp only [LabelledForm.satisfiedBy_le1, LabelledForm.satisfiedBy_ge1,
              TableauTerm.eval_oneSubAdd, TableauTerm.eval_var,
              Luk2TriForm.eval₁_imp, lukImp_def] at h1 h2 ⊢
            exact (min_le_right 1 _).trans (by linarith)
      · cases f with
        | var _ => exact hlf_sat _ hmem
        | neg φ => exact ih (.le1 φ i) (by simpa [LabelledForm.form] using hs) hdec
        | sim φ =>
          have hsub := ih (.ge2 φ (.oneSub i)) (by simpa [LabelledForm.form] using hs) hdec
          simp only [LabelledForm.satisfiedBy_le2, LabelledForm.satisfiedBy_ge2,
            Luk2TriForm.eval₂_sim, lukSim_def, TableauTerm.eval_oneSub] at hsub ⊢; linarith
        | tri φ =>
          rcases hdec with h1 | ⟨j, hj1, hj2⟩
          · exact (lukDualTri_mem_Icc _).2.trans (hnc_sat _ h1)
          · have hφ := ih (.le2 φ (.var j)) (by simpa [LabelledForm.form] using hs) hj1
            have hφ0 : φ.eval₂ v₁ v₂ = 0 :=
              le_antisymm (hφ.trans (hnc_sat _ hj2)) (Luk2TriForm.eval_mem_Icc hv₁ hv₂ φ).2.1
            simp [hφ0, (hxIcc (.tri φ)).2.1.trans (hlf_sat _ hmem)]
        | imp φ₁ φ₂ =>
          rcases hdec with ⟨j, hj1, hj2⟩; dsimp [LabelledForm.form] at hs
          have h1 := ih (.ge2 φ₁ (.var j)) (by dsimp [LabelledForm.form]; omega) hj1
          have h2 := ih (.le2 φ₂ (.add i (.var j))) (by dsimp [LabelledForm.form]; omega) hj2
          simp only [LabelledForm.satisfiedBy_le2, LabelledForm.satisfiedBy_ge2,
            TableauTerm.eval_var, TableauTerm.eval_add,
            Luk2TriForm.eval₂_imp, lukSub_def] at h1 h2 ⊢
          exact max_le ((hxIcc (.imp φ₁ φ₂)).2.1.trans (hlf_sat _ hmem)) (by linarith)
      · cases f with
        | var _ => exact hlf_sat _ hmem
        | neg φ => exact ih (.ge2 φ i) (by simpa [LabelledForm.form] using hs) hdec
        | sim φ =>
          have hsub := ih (.le1 φ (.oneSub i)) (by simpa [LabelledForm.form] using hs) hdec
          simp only [LabelledForm.satisfiedBy_ge1, LabelledForm.satisfiedBy_le1,
            Luk2TriForm.eval₁_sim, lukSim_def, TableauTerm.eval_oneSub] at hsub ⊢; linarith
        | tri φ =>
          rcases hdec with h0 | ⟨j, hj1, hj2⟩
          · exact (hnc_sat _ h0).trans (lukTri_mem_Icc _).1
          · have hφ := ih (.ge1 φ (.var j)) (by simpa [LabelledForm.form] using hs) hj1
            have hφ1 : φ.eval₁ v₁ v₂ = 1 :=
              le_antisymm (Luk2TriForm.eval_mem_Icc hv₁ hv₂ φ).1.2 ((hnc_sat _ hj2).trans hφ)
            simp [hφ1, (hlf_sat _ hmem).trans (hxIcc (.tri φ)).1.2]
        | imp φ₁ φ₂ =>
          rcases hdec with ⟨j, hj1, hj2⟩; dsimp [LabelledForm.form] at hs
          have h1 := ih (.le1 φ₁ (.oneSubAdd i (.var j))) (by dsimp [LabelledForm.form]; omega) hj1
          have h2 := ih (.ge1 φ₂ (.var j)) (by dsimp [LabelledForm.form]; omega) hj2
          simp only [LabelledForm.satisfiedBy_ge1, LabelledForm.satisfiedBy_le1,
            TableauTerm.eval_oneSubAdd, TableauTerm.eval_var,
            Luk2TriForm.eval₁_imp, lukImp_def] at h1 h2 ⊢
          exact le_min ((hlf_sat _ hmem).trans (hxIcc (.imp φ₁ φ₂)).1.2) (by linarith)
      · cases f with
        | var _ => exact hlf_sat _ hmem
        | neg φ => exact ih (.ge1 φ i) (by simpa [LabelledForm.form] using hs) hdec
        | sim φ =>
          have hsub := ih (.le2 φ (.oneSub i)) (by simpa [LabelledForm.form] using hs) hdec
          simp only [LabelledForm.satisfiedBy_ge2, LabelledForm.satisfiedBy_le2,
            Luk2TriForm.eval₂_sim, lukSim_def, TableauTerm.eval_oneSub] at hsub ⊢; linarith
        | tri φ =>
          rcases hdec with h0 | ⟨j, hj1, hj2⟩
          · exact (hnc_sat _ h0).trans (lukDualTri_mem_Icc _).1
          · have hφ := ih (.ge2 φ (.var j)) (by simpa [LabelledForm.form] using hs) hj1
            have hjpos : 0 < y j := hnc_sat _ hj2
            have hne0 : φ.eval₂ v₁ v₂ ≠ 0 := by
              simp only [LabelledForm.satisfiedBy_ge2, TableauTerm.eval_var] at hφ; linarith
            simp [lukDualTri_of_ne_zero hne0, (hlf_sat _ hmem).trans (hxIcc (.tri φ)).2.2]
        | imp φ₁ φ₂ =>
          rcases hdec with h0 | ⟨j, hj1, hj2, _⟩
          · rw [LabelledForm.satisfiedBy_ge2, Luk2TriForm.eval₂_imp, lukSub_def]
            exact (hnc_sat _ h0).trans (le_max_left 0 _)
          · dsimp [LabelledForm.form] at hs
            have h1 := ih (.le2 φ₁ (.var j)) (by dsimp [LabelledForm.form]; omega) hj1
            have h2 := ih (.ge2 φ₂ (.add i (.var j))) (by dsimp [LabelledForm.form]; omega) hj2
            simp only [LabelledForm.satisfiedBy_ge2, LabelledForm.satisfiedBy_le2,
              TableauTerm.eval_var, TableauTerm.eval_add,
              Luk2TriForm.eval₂_imp, lukSub_def] at h1 h2 ⊢
            exact (by linarith : i.eval y ≤ φ₂.eval₂ v₁ v₂ - φ₁.eval₂ v₁ v₂).trans
              (le_max_right 0 _)
  exact ⟨v₁, v₂, y, hv₁, hv₂, fun ψ ↦ Luk2TriForm.eval_mem_Icc hv₁ hv₂ ψ, hyIcc,
    fun lf hmem ↦ hmain lf.form.size lf le_rfl hmem, hnc_sat⟩

private lemma semanticSat_of_extend {V : Type*} {B : TableauBranch V} {lfs : List (LabelledForm V)}
    {ncs : List NumConstraint} (h : SemanticBranchSat (B.extend lfs ncs)) : SemanticBranchSat B :=
  let ⟨v₁, v₂, y, hv₁, hv₂, hs⟩ := h
  ⟨v₁, v₂, y, hv₁, hv₂, hs.1, hs.2.1, fun lf m ↦ hs.2.2.1 lf (List.mem_append_right _ m),
    fun nc m ↦ hs.2.2.2 nc (List.mem_append_right _ m)⟩

private lemma semanticSat_of_not_closed_saturated {V : Type*} :
    ∀ {B : TableauBranch V} (T : TableauTree V B),
      AllLeavesSaturated T → ¬ T.AllBranchesClosed → SemanticBranchSat B
  | B, .leaf _, hsat, hnot_cl => by
    rw [TableauTree.allBranchesClosed_leaf, TableauBranch.isClosed_def, not_not] at hnot_cl
    exact semanticBranchSat_of_saturated_open hsat hnot_cl
  | _, .unary step sub, hsat, hnot_cl => by
    have hsub := semanticSat_of_not_closed_saturated sub hsat hnot_cl
    cases step <;> exact semanticSat_of_extend hsub
  | _, .binary step left right, hsat, hnot_cl => by
    rw [TableauTree.allBranchesClosed_binary, not_and_or] at hnot_cl
    rcases hnot_cl with h1 | h2
    · have hsub := semanticSat_of_not_closed_saturated left hsat.1 h1
      cases step <;> exact semanticSat_of_extend hsub
    · have hsub := semanticSat_of_not_closed_saturated right hsat.2 h2
      cases step <;> exact semanticSat_of_extend hsub

/-- Completeness of `𝒯(Ł²_△)` constraint tableaux: every `Ł²_△`-valid formula has a closed
tableau proof. -/
theorem hasTableauProof_of_luk2TriValid {V : Type*} {φ : Luk2TriForm V}
    (hvalid : Luk2TriValid φ) : HasTableauProof φ := by
  obtain ⟨T, hsat⟩ := exists_saturated_tableauTree (initialTableauBranch φ)
  refine ⟨T, ?_⟩
  by_contra hnot_cl
  obtain ⟨v₁, v₂, y, hv₁, hv₂, _, _, hlf, hnc⟩ :=
    semanticSat_of_not_closed_saturated T hsat hnot_cl
  have hle : φ.eval₁ v₁ v₂ ≤ y 0 := hlf _ (List.mem_singleton.mpr rfl)
  have hlt : y 0 < 1 := hnc _ (List.mem_singleton.mpr rfl)
  have heq1 := (luk2TriValid_iff_forall_eval₁_eq_one φ).mp hvalid v₁ v₂ hv₁ hv₂
  linarith

/-- Soundness and completeness of `𝒯(Ł²_△)` constraint tableaux for `Ł²_△`-validity. -/
theorem luk2TriValid_iff_hasTableauProof {V : Type*} (φ : Luk2TriForm V) :
    Luk2TriValid φ ↔ HasTableauProof φ :=
  ⟨hasTableauProof_of_luk2TriValid, luk2TriValid_of_hasTableauProof⟩

/-- Soundness and completeness of `𝒯(Ł²_△)` constraint tableaux for compact `Ł_△`-validity. -/
theorem lukTriValid_iff_hasTableauProof {V : Type*} (φ : LukTriForm V) :
    LukTriValid φ ↔ HasTableauProof φ.toLuk2 :=
  (lukTriValid_iff_luk2TriValid φ).trans (luk2TriValid_iff_hasTableauProof φ.toLuk2)

/-- Soundness and completeness of `𝒯(Ł²_△)` constraint tableaux for full-language `Ł_△`-validity. -/
theorem lukTriFullValid_iff_hasTableauProof {V : Type*} (φ : LukTriFullForm V) :
    LukTriFullValid φ ↔ HasTableauProof φ.toLuk2 :=
  (lukTriFullValid_iff_luk2TriValid φ).trans (luk2TriValid_iff_hasTableauProof φ.toLuk2)

end Papers.arxiv_2303_04565
