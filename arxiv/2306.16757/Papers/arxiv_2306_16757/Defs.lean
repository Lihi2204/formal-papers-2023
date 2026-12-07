module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bär, Jasper Nalbach, Erika Ábrahám,
   Christopher W. Brown, "Exploiting Strict Constraints in the Cylindrical Algebraic Covering",
   arXiv:2306.16757, https://arxiv.org/abs/2306.16757. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.SignInvariant
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Constructions.SumProd
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Preliminaries for Cylindrical Algebraic Covering with Strict Constraints

This module formalizes the foundational definitions from Section 2 (`sec:preliminaries`,
`main.tex:355-381`) of Bär, Nalbach, Ábrahám, and Brown, *Exploiting Strict Constraints in the
Cylindrical Algebraic Covering* (`arXiv:2306.16757`):

* quantifier-free non-linear real-algebraic (QFNRA) polynomial constraints `p ∼ 0` over
  `ℚ[x₁, …, xₙ]`, strict relations `<, >, ≠`, and Boolean formulas `Formula n`;
* coordinate projections `S ↓ⱼ`, vertical cylinders `S × ℝ`, and Euclidean closed `ε`-balls;
* cells (non-empty connected subsets of `ℝⁱ`), sign-invariance (`TauCeti.SignInvariant`),
  truth-invariance, partial unsatisfiability (`IsUnsat`), and maximal sign-invariant cells
  `S(P, s)`.

We reuse `TauCeti.SignInvariant`, `TauCeti.IsSemialgebraic`, and Tarski–Seidenberg projection
closure (`TauCeti.HasSemialgebraicProjections ℝ`) from `TauCeti.Geometry.RealAlgebraic`.
-/

public section

open Set Topology MvPolynomial

namespace Papers.arxiv_2306_16757

/-! ### QFNRA constraints and formulas -/

/-- Comparison relations `∼ ∈ {<, ≤, =, ≠, ≥, >}` appearing in QFNRA constraints
(`main.tex:360`). -/
inductive ConstraintRel : Type
  /-- Strict less-than (`<`). -/
  | lt
  /-- Weak less-than-or-equal (`≤`). -/
  | le
  /-- Equality (`=`). -/
  | eq
  /-- Disequality (`≠`). -/
  | ne
  /-- Weak greater-than-or-equal (`≥`). -/
  | ge
  /-- Strict greater-than (`>`). -/
  | gt
  deriving DecidableEq, Repr

namespace ConstraintRel

/-- Evaluation of `r ∼ 0` for a real number `r` (`main.tex:360`). -/
def Holds (rel : ConstraintRel) (r : ℝ) : Prop :=
  match rel with
  | .lt => r < 0
  | .le => r ≤ 0
  | .eq => r = 0
  | .ne => r ≠ 0
  | .ge => 0 ≤ r
  | .gt => 0 < r

/-- A comparison relation is strict iff it belongs to `{<, >, ≠}` (`main.tex:360`). -/
def IsStrict (rel : ConstraintRel) : Prop :=
  rel = .lt ∨ rel = .gt ∨ rel = .ne

@[simp] theorem holds_lt (r : ℝ) : Holds .lt r ↔ r < 0 := Iff.rfl
@[simp] theorem holds_le (r : ℝ) : Holds .le r ↔ r ≤ 0 := Iff.rfl
@[simp] theorem holds_eq (r : ℝ) : Holds .eq r ↔ r = 0 := Iff.rfl
@[simp] theorem holds_ne (r : ℝ) : Holds .ne r ↔ r ≠ 0 := Iff.rfl
@[simp] theorem holds_ge (r : ℝ) : Holds .ge r ↔ 0 ≤ r := Iff.rfl
@[simp] theorem holds_gt (r : ℝ) : Holds .gt r ↔ 0 < r := Iff.rfl

@[simp] theorem isStrict_lt : IsStrict .lt := Or.inl rfl
@[simp] theorem isStrict_gt : IsStrict .gt := Or.inr (Or.inl rfl)
@[simp] theorem isStrict_ne : IsStrict .ne := Or.inr (Or.inr rfl)
@[simp] theorem not_isStrict_le : ¬ IsStrict .le := by rintro (h | h | h) <;> cases h
@[simp] theorem not_isStrict_eq : ¬ IsStrict .eq := by rintro (h | h | h) <;> cases h
@[simp] theorem not_isStrict_ge : ¬ IsStrict .ge := by rintro (h | h | h) <;> cases h

instance instDecidableIsStrict (rel : ConstraintRel) : Decidable rel.IsStrict := by
  cases rel with
  | lt => exact isTrue isStrict_lt
  | gt => exact isTrue isStrict_gt
  | ne => exact isTrue isStrict_ne
  | le => exact isFalse not_isStrict_le
  | eq => exact isFalse not_isStrict_eq
  | ge => exact isFalse not_isStrict_ge

/-- The satisfaction set `{r : ℝ | rel.Holds r}` of a strict relation is open. -/
theorem isOpen_setOf_holds {rel : ConstraintRel} (h : rel.IsStrict) :
    IsOpen {r : ℝ | rel.Holds r} := by
  rcases h with rfl | rfl | rfl
  · exact isOpen_gt' 0
  · exact isOpen_lt' 0
  · exact isOpen_ne

/-- The violation set `{r : ℝ | ¬ rel.Holds r}` of a strict relation is closed. -/
theorem isClosed_setOf_not_holds {rel : ConstraintRel} (h : rel.IsStrict) :
    IsClosed {r : ℝ | ¬ rel.Holds r} :=
  (isOpen_setOf_holds h).isClosed_compl

/-- A relation `rel` depends only on the sign of its real argument. -/
theorem holds_iff_of_sign_eq (rel : ConstraintRel) {r₁ r₂ : ℝ}
    (h : SignType.sign r₁ = SignType.sign r₂) : rel.Holds r₁ ↔ rel.Holds r₂ := by
  have hlt : r₁ < 0 ↔ r₂ < 0 := by
    rw [← sign_eq_neg_one_iff (a := r₁), h, sign_eq_neg_one_iff]
  have heq : r₁ = 0 ↔ r₂ = 0 := by
    rw [← sign_eq_zero_iff (a := r₁), h, sign_eq_zero_iff]
  have hgt : 0 < r₁ ↔ 0 < r₂ := by
    rw [← sign_eq_one_iff (a := r₁), h, sign_eq_one_iff]
  cases rel with
  | lt => exact hlt
  | le => simpa only [holds_le, ← not_lt] using hgt.not
  | eq => exact heq
  | ne => exact heq.not
  | ge => simpa only [holds_ge, ← not_lt] using hlt.not
  | gt => exact hgt

end ConstraintRel

/-- Evaluation of a rational polynomial `p ∈ ℚ[x₁, …, xᵢ]` at a real point `s ∈ ℝⁱ`
(`main.tex:358`). -/
noncomputable def evalRat {i : ℕ} (s : Fin i → ℝ) (p : MvPolynomial (Fin i) ℚ) : ℝ :=
  MvPolynomial.eval₂ (Rat.castHom ℝ) s p

/-- Evaluating a rational polynomial at `s` agrees with `MvPolynomial.eval₂ (Rat.castHom ℝ)`. -/
theorem evalRat_eq_eval₂ {i : ℕ} (s : Fin i → ℝ) (p : MvPolynomial (Fin i) ℚ) :
    evalRat s p = MvPolynomial.eval₂ (Rat.castHom ℝ) s p := by
  unfold evalRat
  rfl

/-- Evaluating a rational polynomial at `s` agrees with evaluating its real image at `s`. -/
theorem evalRat_eq_eval_map {i : ℕ} (s : Fin i → ℝ) (p : MvPolynomial (Fin i) ℚ) :
    evalRat s p = MvPolynomial.eval s (MvPolynomial.map (Rat.castHom ℝ) p) := by
  rw [evalRat, MvPolynomial.eval_map]

@[simp]
theorem evalRat_X {i : ℕ} (s : Fin i → ℝ) (k : Fin i) :
    evalRat s (X k) = s k := by
  simp only [evalRat, eval₂_X]

@[simp]
theorem evalRat_C {i : ℕ} (s : Fin i → ℝ) (q : ℚ) :
    evalRat s (C q) = (q : ℝ) := by
  simp only [evalRat, eval₂_C, Rat.coe_castHom]

@[simp]
theorem evalRat_zero {i : ℕ} (s : Fin i → ℝ) : evalRat s 0 = 0 := by
  simp only [evalRat_eq_eval_map, map_zero]

@[simp]
theorem evalRat_one {i : ℕ} (s : Fin i → ℝ) : evalRat s 1 = 1 := by
  simp only [evalRat_eq_eval_map, map_one]

@[simp]
theorem evalRat_add {i : ℕ} (s : Fin i → ℝ) (p q : MvPolynomial (Fin i) ℚ) :
    evalRat s (p + q) = evalRat s p + evalRat s q := by
  simp only [evalRat_eq_eval_map, map_add]

@[simp]
theorem evalRat_sub {i : ℕ} (s : Fin i → ℝ) (p q : MvPolynomial (Fin i) ℚ) :
    evalRat s (p - q) = evalRat s p - evalRat s q := by
  simp only [evalRat_eq_eval_map, map_sub]

@[simp]
theorem evalRat_neg {i : ℕ} (s : Fin i → ℝ) (p : MvPolynomial (Fin i) ℚ) :
    evalRat s (-p) = -evalRat s p := by
  simp only [evalRat_eq_eval_map, map_neg]

@[simp]
theorem evalRat_mul {i : ℕ} (s : Fin i → ℝ) (p q : MvPolynomial (Fin i) ℚ) :
    evalRat s (p * q) = evalRat s p * evalRat s q := by
  simp only [evalRat_eq_eval_map, map_mul]

@[simp]
theorem evalRat_pow {i : ℕ} (s : Fin i → ℝ) (p : MvPolynomial (Fin i) ℚ) (k : ℕ) :
    evalRat s (p ^ k) = evalRat s p ^ k := by
  simp only [evalRat_eq_eval_map, map_pow]

@[simp]
theorem evalRat_ofNat {i : ℕ} (s : Fin i → ℝ) (n : ℕ) [n.AtLeastTwo] :
    evalRat s (OfNat.ofNat n) = OfNat.ofNat n := by
  simp only [evalRat_eq_eval_map, map_ofNat]

/-- Evaluation of a rational multivariate polynomial is continuous on `ℝⁱ`. -/
@[fun_prop]
theorem continuous_evalRat {i : ℕ} (p : MvPolynomial (Fin i) ℚ) :
    Continuous (fun s : Fin i → ℝ ↦ evalRat s p) := by
  simpa only [evalRat_eq_eval_map] using MvPolynomial.continuous_eval (p.map (Rat.castHom ℝ))

/-- The real variety `{s ∈ ℝⁱ | p(s) = 0}` of a polynomial `p ∈ ℚ[x₁, …, xᵢ]`
(`main.tex:358`). -/
def variety {i : ℕ} (p : MvPolynomial (Fin i) ℚ) : Set (Fin i → ℝ) :=
  {s | evalRat s p = 0}

/-- Membership in the variety of `p`. -/
@[simp]
theorem mem_variety {i : ℕ} {p : MvPolynomial (Fin i) ℚ} {s : Fin i → ℝ} :
    s ∈ variety p ↔ evalRat s p = 0 := Iff.rfl

/-- Every polynomial variety is closed. -/
theorem isClosed_variety {i : ℕ} (p : MvPolynomial (Fin i) ℚ) : IsClosed (variety p) :=
  isClosed_eq (continuous_evalRat p) continuous_const

/-- Every polynomial variety is semialgebraic in the sense of `TauCeti.IsSemialgebraic`. -/
theorem isSemialgebraic_variety {i : ℕ} (p : MvPolynomial (Fin i) ℚ) :
    TauCeti.IsSemialgebraic (variety p) := by
  simpa only [variety, evalRat_eq_eval_map] using
    TauCeti.isSemialgebraic_eval_eq_zero (p.map (Rat.castHom ℝ))

/-- A QFNRA polynomial constraint `p ∼ 0` with `p ∈ ℚ[x₁, …, xₙ]` (`main.tex:360`). -/
@[ext]
structure Constraint (n : ℕ) where
  /-- The defining rational polynomial `p ∈ ℚ[x₁, …, xₙ]`. -/
  poly : MvPolynomial (Fin n) ℚ
  /-- The comparison operator `∼ ∈ {<, ≤, =, ≠, ≥, >}`. -/
  rel : ConstraintRel

namespace Constraint

/-- Satisfaction of a constraint `p ∼ 0` at a real assignment `s ∈ ℝⁿ` (`main.tex:360`). -/
def Holds {n : ℕ} (c : Constraint n) (s : Fin n → ℝ) : Prop :=
  c.rel.Holds (evalRat s c.poly)

/-- Satisfaction of a constraint `p ∼ 0` reduces to `c.rel.Holds (evalRat s c.poly)`. -/
theorem holds_iff {n : ℕ} (c : Constraint n) (s : Fin n → ℝ) :
    c.Holds s ↔ c.rel.Holds (evalRat s c.poly) := by rfl

/-- A constraint `p ∼ 0` is strict iff `∼ ∈ {<, >, ≠}` (`main.tex:360`). -/
def IsStrict {n : ℕ} (c : Constraint n) : Prop :=
  c.rel.IsStrict

/-- A constraint is strict iff its comparison relation is strict. -/
theorem isStrict_iff {n : ℕ} (c : Constraint n) :
    c.IsStrict ↔ c.rel.IsStrict := by rfl

/-- The solution set `{s ∈ ℝⁿ | c.Holds s}` of a constraint. -/
def solutionSet {n : ℕ} (c : Constraint n) : Set (Fin n → ℝ) :=
  {s | c.Holds s}

@[simp]
theorem mem_solutionSet {n : ℕ} {c : Constraint n} {s : Fin n → ℝ} :
    s ∈ c.solutionSet ↔ c.Holds s := Iff.rfl

/-- The solution set of a strict constraint is open in `ℝⁿ`. -/
theorem isOpen_solutionSet_of_isStrict {n : ℕ} {c : Constraint n} (hc : c.IsStrict) :
    IsOpen c.solutionSet :=
  (ConstraintRel.isOpen_setOf_holds hc).preimage (continuous_evalRat c.poly)

/-- The violation set `{s ∈ ℝⁿ | ¬ c.Holds s}` of a strict constraint is closed in `ℝⁿ`
(`main.tex:551`). -/
theorem isClosed_compl_solutionSet_of_isStrict {n : ℕ} {c : Constraint n} (hc : c.IsStrict) :
    IsClosed c.solutionSetᶜ :=
  (isOpen_solutionSet_of_isStrict hc).isClosed_compl

/-- If every point of `S` violates a strict constraint `c`, then every point of `closure S`
also violates `c` (`main.tex:551`). -/
theorem not_holds_of_mem_closure {n : ℕ} {c : Constraint n} (hc : c.IsStrict)
    {S : Set (Fin n → ℝ)} (hS : ∀ s ∈ S, ¬ c.Holds s) :
    ∀ s ∈ closure S, ¬ c.Holds s :=
  closure_minimal (s := S) (t := c.solutionSetᶜ) hS (isClosed_compl_solutionSet_of_isStrict hc)

/-- Every QFNRA constraint defines a `TauCeti.IsSemialgebraic` set. -/
theorem isSemialgebraic_solutionSet {n : ℕ} (c : Constraint n) :
    TauCeti.IsSemialgebraic c.solutionSet := by
  have heq : c.solutionSet = {s | c.rel.Holds (eval s (c.poly.map (Rat.castHom ℝ)))} := by
    ext s
    simp only [solutionSet, Holds, mem_ofPred_eq, evalRat_eq_eval_map]
  rw [heq]
  set q := c.poly.map (Rat.castHom ℝ)
  cases c.rel with
  | lt =>
    simpa only [ConstraintRel.holds_lt, map_zero] using TauCeti.isSemialgebraic_eval_lt q 0
  | le =>
    simpa only [ConstraintRel.holds_le, map_zero] using TauCeti.isSemialgebraic_eval_le q 0
  | eq =>
    simpa only [ConstraintRel.holds_eq] using TauCeti.isSemialgebraic_eval_eq_zero q
  | ne =>
    simpa only [ConstraintRel.holds_ne] using TauCeti.isSemialgebraic_eval_ne_zero q
  | ge =>
    simpa only [ConstraintRel.holds_ge, map_zero] using TauCeti.isSemialgebraic_eval_le 0 q
  | gt =>
    simpa only [ConstraintRel.holds_gt] using TauCeti.isSemialgebraic_eval_pos q

end Constraint

/-- A QFNRA formula in variables `x₁, …, xₙ`: a Boolean combination of polynomial constraints
(`main.tex:362`). -/
inductive Formula (n : ℕ) : Type
  /-- Atomic polynomial constraint `p ∼ 0`. -/
  | atom (c : Constraint n)
  /-- Logical truth (`True`). -/
  | top
  /-- Logical falsehood (`False`). -/
  | bot
  /-- Logical negation (`¬ φ`). -/
  | not (φ : Formula n)
  /-- Logical conjunction (`φ ∧ ψ`). -/
  | and (φ ψ : Formula n)
  /-- Logical disjunction (`φ ∨ ψ`). -/
  | or (φ ψ : Formula n)

namespace Formula

/-- Truth evaluation of a QFNRA formula at `s ∈ ℝⁿ` (`main.tex:362`). -/
def Holds {n : ℕ} : Formula n → (Fin n → ℝ) → Prop
  | .atom c, s => c.Holds s
  | .top, _ => True
  | .bot, _ => False
  | .not φ, s => ¬ φ.Holds s
  | .and φ ψ, s => φ.Holds s ∧ ψ.Holds s
  | .or φ ψ, s => φ.Holds s ∨ ψ.Holds s

@[simp] theorem holds_atom {n : ℕ} (c : Constraint n) (s : Fin n → ℝ) :
    (Formula.atom c).Holds s ↔ c.Holds s := by rfl
@[simp] theorem holds_top {n : ℕ} (s : Fin n → ℝ) : (Formula.top : Formula n).Holds s ↔ True :=
  Iff.rfl
@[simp] theorem holds_bot {n : ℕ} (s : Fin n → ℝ) : (Formula.bot : Formula n).Holds s ↔ False :=
  Iff.rfl
@[simp] theorem holds_not {n : ℕ} (φ : Formula n) (s : Fin n → ℝ) :
    (Formula.not φ).Holds s ↔ ¬ φ.Holds s := Iff.rfl
@[simp] theorem holds_and {n : ℕ} (φ ψ : Formula n) (s : Fin n → ℝ) :
    (Formula.and φ ψ).Holds s ↔ φ.Holds s ∧ ψ.Holds s := Iff.rfl
@[simp] theorem holds_or {n : ℕ} (φ ψ : Formula n) (s : Fin n → ℝ) :
    (Formula.or φ ψ).Holds s ↔ φ.Holds s ∨ ψ.Holds s := Iff.rfl

/-- The solution set `{s ∈ ℝⁿ | φ.Holds s}` of a QFNRA formula (`main.tex:373`). -/
def solutionSet {n : ℕ} (φ : Formula n) : Set (Fin n → ℝ) :=
  {s | φ.Holds s}

@[simp]
theorem mem_solutionSet {n : ℕ} {φ : Formula n} {s : Fin n → ℝ} :
    s ∈ φ.solutionSet ↔ φ.Holds s := Iff.rfl

/-- Every QFNRA formula has a `TauCeti.IsSemialgebraic` solution set. -/
theorem isSemialgebraic_solutionSet {n : ℕ} (φ : Formula n) :
    TauCeti.IsSemialgebraic φ.solutionSet := by
  induction φ with
  | atom c => exact c.isSemialgebraic_solutionSet
  | top =>
    have h : (Formula.top : Formula n).solutionSet = univ := by ext s; simp
    rw [h]
    exact TauCeti.isSemialgebraic_univ
  | bot =>
    have h : (Formula.bot : Formula n).solutionSet = ∅ := by ext s; simp
    rw [h]
    exact TauCeti.isSemialgebraic_empty
  | not φ ih =>
    have h : (Formula.not φ).solutionSet = φ.solutionSetᶜ := by ext s; simp
    rw [h]
    exact ih.compl
  | and φ ψ ihφ ihψ =>
    have h : (Formula.and φ ψ).solutionSet = φ.solutionSet ∩ ψ.solutionSet := by ext s; simp
    rw [h]
    exact ihφ.inter ihψ
  | or φ ψ ihφ ihψ =>
    have h : (Formula.or φ ψ).solutionSet = φ.solutionSet ∪ ψ.solutionSet := by ext s; simp
    rw [h]
    exact ihφ.union ihψ

/-- A formula contains only strict constraints and no negations (`main.tex:502`). -/
def IsPositiveStrict {n : ℕ} : Formula n → Prop
  | .atom c => c.IsStrict
  | .top => True
  | .bot => True
  | .not _ => False
  | .and φ ψ => φ.IsPositiveStrict ∧ ψ.IsPositiveStrict
  | .or φ ψ => φ.IsPositiveStrict ∧ ψ.IsPositiveStrict

/-- A negation-free formula with only strict constraints has an open solution set
(`main.tex:341, 502`). -/
theorem isOpen_solutionSet_of_isPositiveStrict {n : ℕ} {φ : Formula n}
    (hφ : φ.IsPositiveStrict) : IsOpen φ.solutionSet := by
  induction φ with
  | atom c => exact c.isOpen_solutionSet_of_isStrict hφ
  | top =>
    have h : (Formula.top : Formula n).solutionSet = univ := by ext s; simp
    rw [h]
    exact isOpen_univ
  | bot =>
    have h : (Formula.bot : Formula n).solutionSet = ∅ := by ext s; simp
    rw [h]
    exact isOpen_empty
  | not _ => exact hφ.elim
  | and φ ψ ihφ ihψ =>
    have h : (Formula.and φ ψ).solutionSet = φ.solutionSet ∩ ψ.solutionSet := by ext s; simp
    rw [h]
    exact (ihφ hφ.1).inter (ihψ hφ.2)
  | or φ ψ ihφ ihψ =>
    have h : (Formula.or φ ψ).solutionSet = φ.solutionSet ∪ ψ.solutionSet := by ext s; simp
    rw [h]
    exact (ihφ hφ.1).union (ihψ hφ.2)

/-- Lift a constraint in variables `x₁, …, xᵢ` (`i ≤ n`) to a constraint in `x₁, …, xₙ`. -/
noncomputable def liftConstraint {i n : ℕ} (hi : i ≤ n) (c : Constraint i) : Constraint n :=
  ⟨MvPolynomial.rename (Fin.castLE hi) c.poly, c.rel⟩

/-- Lift a formula in variables `x₁, …, xᵢ` (`i ≤ n`) to a formula in `x₁, …, xₙ`
(`main.tex:362`). -/
noncomputable def lift {i n : ℕ} (hi : i ≤ n) : Formula i → Formula n
  | .atom c => .atom (liftConstraint hi c)
  | .top => .top
  | .bot => .bot
  | .not φ => .not (φ.lift hi)
  | .and φ ψ => .and (φ.lift hi) (ψ.lift hi)
  | .or φ ψ => .or (φ.lift hi) (ψ.lift hi)

end Formula

/-- A set `S ⊆ ℝⁱ` is `ℚ`-semialgebraic if it is the solution set of a QFNRA formula
(`main.tex:373`). -/
def IsQSemialgebraic {i : ℕ} (S : Set (Fin i → ℝ)) : Prop :=
  ∃ φ : Formula i, S = φ.solutionSet

/-- Characterization of `IsQSemialgebraic` (`main.tex:373`). -/
theorem isQSemialgebraic_iff {i : ℕ} {S : Set (Fin i → ℝ)} :
    IsQSemialgebraic S ↔ ∃ φ : Formula i, S = φ.solutionSet := Iff.rfl

/-- Every `ℚ`-semialgebraic set is semialgebraic in the sense of `TauCeti.IsSemialgebraic`. -/
theorem IsQSemialgebraic.isSemialgebraic {i : ℕ} {S : Set (Fin i → ℝ)}
    (hS : IsQSemialgebraic S) : TauCeti.IsSemialgebraic S := by
  rcases hS with ⟨φ, rfl⟩
  exact φ.isSemialgebraic_solutionSet

/-- The empty set is `ℚ`-semialgebraic. -/
@[simp]
theorem isQSemialgebraic_empty (i : ℕ) : IsQSemialgebraic (∅ : Set (Fin i → ℝ)) :=
  ⟨.bot, by ext s; simp⟩

/-- The whole space `ℝⁱ` is `ℚ`-semialgebraic. -/
@[simp]
theorem isQSemialgebraic_univ (i : ℕ) : IsQSemialgebraic (univ : Set (Fin i → ℝ)) :=
  ⟨.top, by ext s; simp⟩

/-- The complement of a `ℚ`-semialgebraic set is `ℚ`-semialgebraic. -/
theorem IsQSemialgebraic.compl {i : ℕ} {S : Set (Fin i → ℝ)} (hS : IsQSemialgebraic S) :
    IsQSemialgebraic Sᶜ := by
  rcases hS with ⟨φ, rfl⟩
  exact ⟨.not φ, by ext s; simp⟩

/-- The union of two `ℚ`-semialgebraic sets is `ℚ`-semialgebraic. -/
theorem IsQSemialgebraic.union {i : ℕ} {S T : Set (Fin i → ℝ)} (hS : IsQSemialgebraic S)
    (hT : IsQSemialgebraic T) : IsQSemialgebraic (S ∪ T) := by
  rcases hS with ⟨φ, rfl⟩
  rcases hT with ⟨ψ, rfl⟩
  exact ⟨.or φ ψ, by ext s; simp⟩

/-- The intersection of two `ℚ`-semialgebraic sets is `ℚ`-semialgebraic. -/
theorem IsQSemialgebraic.inter {i : ℕ} {S T : Set (Fin i → ℝ)} (hS : IsQSemialgebraic S)
    (hT : IsQSemialgebraic T) : IsQSemialgebraic (S ∩ T) := by
  rcases hS with ⟨φ, rfl⟩
  rcases hT with ⟨ψ, rfl⟩
  exact ⟨.and φ ψ, by ext s; simp⟩

/-- The difference of two `ℚ`-semialgebraic sets is `ℚ`-semialgebraic. -/
theorem IsQSemialgebraic.sdiff {i : ℕ} {S T : Set (Fin i → ℝ)} (hS : IsQSemialgebraic S)
    (hT : IsQSemialgebraic T) : IsQSemialgebraic (S \ T) :=
  hS.inter hT.compl

/-- A finite union of `ℚ`-semialgebraic sets is `ℚ`-semialgebraic. -/
theorem IsQSemialgebraic.biUnion {i : ℕ} {ι : Type*} {A : Set ι} (hA : A.Finite)
    {S : ι → Set (Fin i → ℝ)} (hS : ∀ a ∈ A, IsQSemialgebraic (S a)) :
    IsQSemialgebraic (⋃ a ∈ A, S a) := by
  classical
  have hmem : ∀ B : Finset ι, (∀ a ∈ B, IsQSemialgebraic (S a)) →
      IsQSemialgebraic (⋃ a ∈ B, S a) := by
    intro B hB
    induction B using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, isQSemialgebraic_empty]
    | @insert a B ha ih =>
      rw [Finset.set_biUnion_insert]
      exact (hB a (Finset.mem_insert_self a B)).union
        (ih fun b hb ↦ hB b (Finset.mem_insert_of_mem hb))
  simpa only [Finset.mem_coe, Set.Finite.mem_toFinset] using
    hmem hA.toFinset fun a ha ↦ hS a (hA.mem_toFinset.1 ha)

/-- A finite intersection of `ℚ`-semialgebraic sets is `ℚ`-semialgebraic. -/
theorem IsQSemialgebraic.biInter {i : ℕ} {ι : Type*} {A : Set ι} (hA : A.Finite)
    {S : ι → Set (Fin i → ℝ)} (hS : ∀ a ∈ A, IsQSemialgebraic (S a)) :
    IsQSemialgebraic (⋂ a ∈ A, S a) := by
  have hcomp : (⋂ a ∈ A, S a) = (⋃ a ∈ A, (S a)ᶜ)ᶜ := by
    ext x
    simp only [mem_iInter, mem_compl_iff, mem_iUnion, not_exists, not_not]
  rw [hcomp]
  exact (IsQSemialgebraic.biUnion hA fun a ha ↦ (hS a ha).compl).compl

/-- A union of finitely many `ℚ`-semialgebraic sets is `ℚ`-semialgebraic. -/
theorem IsQSemialgebraic.iUnion {i : ℕ} {ι : Type*} [Finite ι] {S : ι → Set (Fin i → ℝ)}
    (hS : ∀ a, IsQSemialgebraic (S a)) : IsQSemialgebraic (⋃ a, S a) := by
  simpa only [mem_univ, iUnion_true] using IsQSemialgebraic.biUnion finite_univ fun a _ ↦ hS a

/-- An intersection of finitely many `ℚ`-semialgebraic sets is `ℚ`-semialgebraic. -/
theorem IsQSemialgebraic.iInter {i : ℕ} {ι : Type*} [Finite ι] {S : ι → Set (Fin i → ℝ)}
    (hS : ∀ a, IsQSemialgebraic (S a)) : IsQSemialgebraic (⋂ a, S a) := by
  simpa only [mem_univ, iInter_true] using IsQSemialgebraic.biInter finite_univ fun a _ ↦ hS a

/-- The zero set of a rational polynomial is `ℚ`-semialgebraic. -/
theorem isQSemialgebraic_evalRat_eq_zero {i : ℕ} (p : MvPolynomial (Fin i) ℚ) :
    IsQSemialgebraic {x : Fin i → ℝ | evalRat x p = 0} :=
  ⟨.atom ⟨p, .eq⟩, by ext x; simp [Constraint.Holds]⟩

/-- The non-zero set of a rational polynomial is `ℚ`-semialgebraic. -/
theorem isQSemialgebraic_evalRat_ne_zero {i : ℕ} (p : MvPolynomial (Fin i) ℚ) :
    IsQSemialgebraic {x : Fin i → ℝ | evalRat x p ≠ 0} :=
  ⟨.atom ⟨p, .ne⟩, by ext x; simp [Constraint.Holds]⟩

/-- The positivity set of a rational polynomial is `ℚ`-semialgebraic. -/
theorem isQSemialgebraic_evalRat_pos {i : ℕ} (p : MvPolynomial (Fin i) ℚ) :
    IsQSemialgebraic {x : Fin i → ℝ | 0 < evalRat x p} :=
  ⟨.atom ⟨p, .gt⟩, by ext x; simp [Constraint.Holds]⟩

/-- The set where a rational polynomial has a prescribed sign is `ℚ`-semialgebraic. -/
theorem isQSemialgebraic_sign_evalRat_eq {i : ℕ} (p : MvPolynomial (Fin i) ℚ) (ε : SignType) :
    IsQSemialgebraic {x : Fin i → ℝ | SignType.sign (evalRat x p) = ε} := by
  cases ε with
  | zero =>
    have heq : {x : Fin i → ℝ | SignType.sign (evalRat x p) = SignType.zero} =
        {x : Fin i → ℝ | evalRat x p = 0} := by
      ext x
      exact sign_eq_zero_iff
    rw [heq]
    exact isQSemialgebraic_evalRat_eq_zero p
  | neg =>
    have heq : {x : Fin i → ℝ | SignType.sign (evalRat x p) = SignType.neg} =
        {x : Fin i → ℝ | evalRat x p < 0} := by
      ext x
      exact sign_eq_neg_one_iff
    rw [heq]
    exact ⟨.atom ⟨p, .lt⟩, by ext x; simp [Constraint.Holds]⟩
  | pos =>
    have heq : {x : Fin i → ℝ | SignType.sign (evalRat x p) = SignType.pos} =
        {x : Fin i → ℝ | 0 < evalRat x p} := by
      ext x
      exact sign_eq_one_iff
    rw [heq]
    exact isQSemialgebraic_evalRat_pos p

/-- A sign condition on finitely many rational polynomials defines a `ℚ`-semialgebraic set. -/
theorem isQSemialgebraic_setOf_sign_evalRat {i : ℕ} {ι : Type*} [Finite ι]
    (p : ι → MvPolynomial (Fin i) ℚ) (Φ : (ι → SignType) → Prop) :
    IsQSemialgebraic {x : Fin i → ℝ | Φ fun j ↦ SignType.sign (evalRat x (p j))} := by
  classical
  have heq : {x : Fin i → ℝ | Φ fun j ↦ SignType.sign (evalRat x (p j))} =
      ⋃ ε ∈ {ε : ι → SignType | Φ ε}, ⋂ j,
        {x : Fin i → ℝ | SignType.sign (evalRat x (p j)) = ε j} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
    exact ⟨fun hx ↦ ⟨_, hx, fun _ ↦ rfl⟩,
      fun ⟨ε, hε, h⟩ ↦ by rwa [show (fun j ↦ SignType.sign (evalRat x (p j))) = ε from funext h]⟩
  rw [heq]
  exact IsQSemialgebraic.biUnion (toFinite _) fun _ _ ↦
    IsQSemialgebraic.iInter fun j ↦ isQSemialgebraic_sign_evalRat_eq (p j) _

private theorem evalRat_bind₁ {m n : ℕ} (x : Fin m → ℝ)
    (f : Fin n → MvPolynomial (Fin m) ℚ) (p : MvPolynomial (Fin n) ℚ) :
    evalRat x (MvPolynomial.bind₁ f p) = evalRat (fun i ↦ evalRat x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.bind₁_C_right, evalRat_C]
  | add p q hp hq =>
    simp only [map_add, evalRat_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.bind₁_X_right, evalRat_mul, evalRat_X, hp]

/-- Substitute rational polynomials into a QFNRA formula. -/
private noncomputable def substFormula {m n : ℕ}
    (f : Fin n → MvPolynomial (Fin m) ℚ) : Formula n → Formula m
  | .atom c => .atom ⟨MvPolynomial.bind₁ f c.poly, c.rel⟩
  | .top => .top
  | .bot => .bot
  | .not φ => .not (substFormula f φ)
  | .and φ ψ => .and (substFormula f φ) (substFormula f ψ)
  | .or φ ψ => .or (substFormula f φ) (substFormula f ψ)

private theorem holds_substFormula {m n : ℕ} (f : Fin n → MvPolynomial (Fin m) ℚ)
    (φ : Formula n) (x : Fin m → ℝ) :
    (substFormula f φ).Holds x ↔ φ.Holds (fun i ↦ evalRat x (f i)) := by
  induction φ with
  | atom c =>
    simp only [substFormula, Formula.holds_atom, Constraint.holds_iff, evalRat_bind₁]
  | top => rfl
  | bot => rfl
  | not φ ih => exact ih.not
  | and φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | or φ ψ ihφ ihψ => exact or_congr ihφ ihψ

/-- The inverse image of a `ℚ`-semialgebraic set under a rational polynomial map is
`ℚ`-semialgebraic. -/
theorem IsQSemialgebraic.preimage_eval {m n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsQSemialgebraic S) (f : Fin n → MvPolynomial (Fin m) ℚ) :
    IsQSemialgebraic ((fun x i ↦ evalRat x (f i)) ⁻¹' S) := by
  rcases hS with ⟨φ, rfl⟩
  refine ⟨substFormula f φ, ?_⟩
  ext x
  simp only [mem_preimage, Formula.mem_solutionSet, holds_substFormula]

/-- The inverse image of a `ℚ`-semialgebraic set under a coordinate reindexing `x ↦ x ∘ f` is
`ℚ`-semialgebraic. -/
theorem IsQSemialgebraic.preimage_comp {m n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsQSemialgebraic S) (f : Fin n → Fin m) :
    IsQSemialgebraic ((fun x : Fin m → ℝ ↦ x ∘ f) ⁻¹' S) := by
  simpa only [Function.comp_def, evalRat_X] using hS.preimage_eval fun i ↦ X (f i)

/-- The cylinder `Fin.tail ⁻¹' S` over a `ℚ`-semialgebraic subset `S` of `ℝⁿ` is
`ℚ`-semialgebraic. -/
theorem IsQSemialgebraic.preimage_tail {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsQSemialgebraic S) :
    IsQSemialgebraic (Fin.tail ⁻¹' S : Set (Fin (n + 1) → ℝ)) :=
  hS.preimage_comp Fin.succ

/-! ### Coordinate projections, cylinders, and Euclidean topology -/

/-- Coordinate projection `ℝⁱ → ℝʲ` retaining the first `j` coordinates (`j ≤ i`,
`main.tex:374`). -/
def projCoords {i j : ℕ} (hji : j ≤ i) (s : Fin i → ℝ) : Fin j → ℝ :=
  fun k ↦ s (Fin.castLE hji k)

@[simp]
theorem projCoords_apply {i j : ℕ} (hji : j ≤ i) (s : Fin i → ℝ) (k : Fin j) :
    projCoords hji s k = s (Fin.castLE hji k) := by
  unfold projCoords
  rfl

@[simp]
theorem projCoords_refl {i : ℕ} (s : Fin i → ℝ) : projCoords (le_refl i) s = s := by
  funext k
  simp only [projCoords_apply, Fin.castLE_rfl, id_eq]

/-- `projCoords` from `m + 1` to `m` coincides with `Fin.init`. -/
theorem projCoords_le_succ {m : ℕ} (s : Fin (m + 1) → ℝ) :
    projCoords (Nat.le_succ m) s = Fin.init s := by
  funext k
  rfl

/-- Composition law for coordinate projections. -/
theorem projCoords_comp {i j k : ℕ} (hkj : k ≤ j) (hji : j ≤ i) (s : Fin i → ℝ) :
    projCoords hkj (projCoords hji s) = projCoords (hkj.trans hji) s := by
  funext l
  rfl

/-- Coordinate projection is continuous. -/
@[fun_prop]
theorem continuous_projCoords {i j : ℕ} (hji : j ≤ i) : Continuous (projCoords hji) :=
  continuous_pi fun k ↦ continuous_apply (Fin.castLE hji k)

/-- `Fin.init` is continuous on `ℝᵐ⁺¹`. -/
@[fun_prop]
theorem continuous_finInit {m : ℕ} : Continuous (Fin.init : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) :=
  continuous_pi fun k ↦ continuous_apply k.castSucc

/-- `Fin.snoc` is continuous as a map `ℝᵐ × ℝ → ℝᵐ⁺¹`. -/
@[fun_prop]
theorem continuous_finSnoc {m : ℕ} :
    Continuous (fun p : (Fin m → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2) := by
  refine continuous_pi fun k ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simpa only [Fin.snoc_last] using continuous_snd
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp continuous_fst

/-- The canonical homeomorphism `ℝᵐ × ℝ ≃ₜ ℝᵐ⁺¹` adjoining the last coordinate via
`Fin.snoc`. -/
def snocHomeomorph (m : ℕ) : ((Fin m → ℝ) × ℝ) ≃ₜ (Fin (m + 1) → ℝ) where
  toFun p := Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2
  invFun z := (Fin.init z, z (Fin.last m))
  left_inv p := by
    ext k
    · simp only [Fin.init_snoc]
    · simp only [Fin.snoc_last]
  right_inv z := Fin.snoc_init_self z
  continuous_toFun := continuous_finSnoc
  continuous_invFun := continuous_finInit.prodMk (continuous_apply (Fin.last m))

@[simp]
theorem snocHomeomorph_apply {m : ℕ} (s : Fin m → ℝ) (t : ℝ) :
    snocHomeomorph m (s, t) = Fin.snoc (α := fun _ ↦ ℝ) s t := by
  unfold snocHomeomorph
  rfl

@[simp]
theorem snocHomeomorph_symm_apply {m : ℕ} (z : Fin (m + 1) → ℝ) :
    (snocHomeomorph m).symm z = (Fin.init z, z (Fin.last m)) := by
  unfold snocHomeomorph
  rfl

/-- Evaluating a lifted polynomial at `x` equals evaluating it at `projCoords hi x`. -/
theorem evalRat_rename_castLE {i n : ℕ} (hi : i ≤ n) (x : Fin n → ℝ)
    (p : MvPolynomial (Fin i) ℚ) :
    evalRat x (MvPolynomial.rename (Fin.castLE hi) p) = evalRat (projCoords hi x) p := by
  simp only [evalRat, MvPolynomial.eval₂_rename]
  rfl

/-- Satisfaction of a lifted formula depends only on the first `i` coordinates. -/
theorem Formula.holds_lift {i n : ℕ} (hi : i ≤ n) (φ : Formula i) (x : Fin n → ℝ) :
    (φ.lift hi).Holds x ↔ φ.Holds (projCoords hi x) := by
  induction φ with
  | atom c =>
    simp only [Formula.lift, Formula.holds_atom, Constraint.Holds, Formula.liftConstraint,
      evalRat_rename_castLE]
  | top => rfl
  | bot => rfl
  | not φ ih => exact ih.not
  | and φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | or φ ψ ihφ ihψ => exact or_congr ihφ ihψ

/-- The projection `S ↓ⱼ` of a set `S ⊆ ℝⁱ` onto the first `j` coordinates (`j ≤ i`,
`main.tex:374`). -/
def projectSet {i j : ℕ} (hji : j ≤ i) (S : Set (Fin i → ℝ)) : Set (Fin j → ℝ) :=
  projCoords hji '' S

theorem projectSet_eq_image {i j : ℕ} (hji : j ≤ i) (S : Set (Fin i → ℝ)) :
    projectSet hji S = projCoords hji '' S := by
  unfold projectSet
  rfl

/-- One-step projection `S ↓ₘ` from `ℝᵐ⁺¹` to `ℝᵐ`, forgetting the last coordinate
(`main.tex:398, 454`). -/
def projectStep {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) : Set (Fin m → ℝ) :=
  Fin.init '' S

theorem projectStep_eq_image {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) :
    projectStep S = Fin.init '' S := by
  unfold projectStep
  rfl

/-- Membership in the one-step projection `projectStep S = Fin.init '' S`. -/
theorem mem_projectStep {m : ℕ} {S : Set (Fin (m + 1) → ℝ)} {y : Fin m → ℝ} :
    y ∈ projectStep S ↔ ∃ z ∈ S, Fin.init z = y := Iff.rfl

theorem projectStep_eq_projectSet {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) :
    projectStep S = projectSet (Nat.le_succ m) S := by
  ext y
  simp only [projectStep, projectSet, mem_image, projCoords_le_succ]

/-- The vertical cylinder `S × ℝ ⊆ ℝᵐ⁺¹` over a base set `S ⊆ ℝᵐ` (`main.tex:486, 561`). -/
def cylinderSet {m : ℕ} (S : Set (Fin m → ℝ)) : Set (Fin (m + 1) → ℝ) :=
  Fin.init ⁻¹' S

@[simp]
theorem mem_cylinderSet {m : ℕ} {S : Set (Fin m → ℝ)} {z : Fin (m + 1) → ℝ} :
    z ∈ cylinderSet S ↔ Fin.init z ∈ S := Iff.rfl

/-- Adjoining a last coordinate preserves cylinder membership. -/
theorem snoc_mem_cylinderSet {m : ℕ} {S : Set (Fin m → ℝ)} {s : Fin m → ℝ} {t : ℝ} :
    Fin.snoc (α := fun _ ↦ ℝ) s t ∈ cylinderSet S ↔ s ∈ S := by
  simp only [mem_cylinderSet, Fin.init_snoc]

/-- `cylinderSet S` is the image of `S ×ˢ univ` under `snocHomeomorph m`. -/
theorem cylinderSet_eq_image_snocHomeomorph {m : ℕ} (S : Set (Fin m → ℝ)) :
    cylinderSet S = snocHomeomorph m '' (S ×ˢ (univ : Set ℝ)) := by
  ext z
  simp only [mem_cylinderSet, mem_image, mem_prod, mem_univ, and_true, Prod.exists,
    snocHomeomorph_apply]
  constructor
  · intro hz
    exact ⟨Fin.init z, z (Fin.last m), hz, Fin.snoc_init_self z⟩
  · rintro ⟨s, t, hs, rfl⟩
    simpa only [Fin.init_snoc] using hs

/-- `cylinderSet S` is the preimage of `S ×ˢ univ` under `(snocHomeomorph m).symm`. -/
theorem cylinderSet_eq_preimage_snocHomeomorph_symm {m : ℕ} (S : Set (Fin m → ℝ)) :
    cylinderSet S = (snocHomeomorph m).symm ⁻¹' (S ×ˢ (univ : Set ℝ)) := by
  ext z
  simp only [mem_cylinderSet, mem_preimage, snocHomeomorph_symm_apply, mem_prod, mem_univ, and_true]

/-- Closure commutes with taking vertical cylinders: `cl(S × ℝ) = cl(S) × ℝ`. -/
theorem closure_cylinderSet {m : ℕ} (S : Set (Fin m → ℝ)) :
    closure (cylinderSet S) = cylinderSet (closure S) := by
  rw [cylinderSet_eq_image_snocHomeomorph, ← (snocHomeomorph m).image_closure,
    closure_prod_eq, closure_univ, cylinderSet_eq_image_snocHomeomorph]

/-- Interior commutes with taking vertical cylinders: `int(S × ℝ) = int(S) × ℝ`. -/
theorem interior_cylinderSet {m : ℕ} (S : Set (Fin m → ℝ)) :
    interior (cylinderSet S) = cylinderSet (interior S) := by
  rw [cylinderSet_eq_image_snocHomeomorph, ← (snocHomeomorph m).image_interior,
    interior_prod_eq, interior_univ, cylinderSet_eq_image_snocHomeomorph]

/-- Boundary commutes with taking vertical cylinders: `bound(S × ℝ) = bound(S) × ℝ`
(`main.tex:567`). -/
theorem frontier_cylinderSet {m : ℕ} (S : Set (Fin m → ℝ)) :
    frontier (cylinderSet S) = cylinderSet (frontier S) := by
  rw [frontier, closure_cylinderSet, interior_cylinderSet, frontier, cylinderSet,
    cylinderSet, cylinderSet, preimage_sdiff]

/-- Coordinate projection `projCoords hji` is an open map. -/
theorem isOpenMap_projCoords {i j : ℕ} (hji : j ≤ i) : IsOpenMap (projCoords hji) := by
  intro U hU
  let e : (Fin i → ℝ) ≃ₜ ((Fin j → ℝ) × ({k : Fin i // ¬ (k : ℕ) < j} → ℝ)) :=
    { toFun := fun x ↦ (projCoords hji x, fun k ↦ x k.1)
      invFun := fun p k ↦ if hk : (k : ℕ) < j then p.1 ⟨k, hk⟩ else p.2 ⟨k, hk⟩
      left_inv := fun x ↦ by
        funext k
        dsimp only
        by_cases hk : (k : ℕ) < j
        · rw [dite_eq_left hk]
          simp only [projCoords_apply]
          rfl
        · rw [dite_eq_right hk]
      right_inv := fun p ↦ by
        ext k
        · dsimp only
          simp only [projCoords_apply, Fin.val_castLE]
          rw [dite_eq_left k.isLt]
        · dsimp only
          rw [dite_eq_right k.2]
      continuous_toFun := (continuous_projCoords hji).prodMk
        (continuous_pi fun k ↦ continuous_apply k.1)
      continuous_invFun := continuous_pi fun k ↦ by
        by_cases hk : (k : ℕ) < j
        · have hfn : (fun p : (Fin j → ℝ) × ({k : Fin i // ¬ (k : ℕ) < j} → ℝ) ↦
              if h : (k : ℕ) < j then p.1 ⟨k, h⟩ else p.2 ⟨k, h⟩) =
              fun p ↦ p.1 ⟨k, hk⟩ := by
            funext p
            exact dite_eq_left hk
          rw [hfn]
          exact (continuous_apply (⟨k, hk⟩ : Fin j)).comp continuous_fst
        · have hfn : (fun p : (Fin j → ℝ) × ({k : Fin i // ¬ (k : ℕ) < j} → ℝ) ↦
              if h : (k : ℕ) < j then p.1 ⟨k, h⟩ else p.2 ⟨k, h⟩) =
              fun p ↦ p.2 ⟨k, hk⟩ := by
            funext p
            exact dite_eq_right hk
          rw [hfn]
          exact (continuous_apply (⟨k, hk⟩ : {k : Fin i // ¬ (k : ℕ) < j})).comp continuous_snd }
  have hcomp : projCoords hji = Prod.fst ∘ e := rfl
  rw [hcomp, image_comp]
  exact isOpenMap_fst _ (e.isOpenMap _ hU)

/-- Coordinate projection of a semialgebraic set is semialgebraic (Tarski–Seidenberg,
`main.tex:374`, reusing `TauCeti.HasSemialgebraicProjections ℝ`). -/
theorem isSemialgebraic_projectSet {i j : ℕ} (hji : j ≤ i) {S : Set (Fin i → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) : TauCeti.IsSemialgebraic (projectSet hji S) :=
  hS.image_comp (Fin.castLE hji)

/-- One-step projection of a semialgebraic set is semialgebraic. -/
theorem isSemialgebraic_projectStep {m : ℕ} {S : Set (Fin (m + 1) → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) : TauCeti.IsSemialgebraic (projectStep S) := by
  rw [projectStep_eq_projectSet]
  exact isSemialgebraic_projectSet (Nat.le_succ m) hS

/-- The closed Euclidean `ε`-ball `B_ε(s) = {s' ∈ ℝⁱ | ‖s - s'‖₂ ≤ ε}` (`main.tex:369`). -/
def epsBall {i : ℕ} (ε : ℝ) (s : Fin i → ℝ) : Set (Fin i → ℝ) :=
  {s' | dist (WithLp.toLp 2 s) (WithLp.toLp 2 s') ≤ ε}

/-- A subset of `ℝⁱ` is open in the product topology iff around every point it contains a
closed Euclidean `ε`-ball for some `ε > 0` (`main.tex:370`). -/
theorem isOpen_iff_forall_exists_epsBall {i : ℕ} {S : Set (Fin i → ℝ)} :
    IsOpen S ↔ ∀ s ∈ S, ∃ ε > 0, epsBall ε s ⊆ S := by
  let he : PiLp 2 (fun _ : Fin i ↦ ℝ) ≃ₜ (Fin i → ℝ) := PiLp.homeomorph 2 (fun _ : Fin i ↦ ℝ)
  have hopen : IsOpen S ↔ IsOpen (he ⁻¹' S) := he.isOpen_preimage.symm
  rw [hopen, Metric.isOpen_iff]
  constructor
  · intro h s hs
    have hs' : WithLp.toLp 2 s ∈ he ⁻¹' S := hs
    obtain ⟨δ, hδ, hball⟩ := h (WithLp.toLp 2 s) hs'
    refine ⟨δ / 2, half_pos hδ, fun s' hs' ↦ ?_⟩
    have hlt : WithLp.toLp 2 s' ∈ Metric.ball (WithLp.toLp 2 s) δ := by
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_le_of_lt hs' (half_lt_self hδ)
    exact hball hlt
  · intro h x hx
    obtain ⟨ε, hε, hball⟩ := h (he x) hx
    refine ⟨ε, hε, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_comm] at hy
    exact le_of_lt hy

/-! ### Cells, sign-invariance, truth-invariance, UNSAT, and maximal cells `S(P, s)` -/

/-- A *cell* in `ℝⁱ` is a non-empty, connected subset of `ℝⁱ` (`main.tex:367`). -/
def IsCell {i : ℕ} (S : Set (Fin i → ℝ)) : Prop :=
  IsConnected S

/-- Characterization of `IsCell` as connectedness (non-empty and preconnected). -/
theorem isCell_iff {i : ℕ} {S : Set (Fin i → ℝ)} : IsCell S ↔ IsConnected S := Iff.rfl

/-- Every cell is connected. -/
theorem IsCell.isConnected {i : ℕ} {S : Set (Fin i → ℝ)} (hS : IsCell S) : IsConnected S := hS

/-- Every cell is preconnected. -/
theorem IsCell.isPreconnected {i : ℕ} {S : Set (Fin i → ℝ)} (hS : IsCell S) :
    IsPreconnected S := hS.2

/-- Every cell is non-empty. -/
theorem IsCell.nonempty {i : ℕ} {S : Set (Fin i → ℝ)} (hS : IsCell S) : S.Nonempty := hS.1

/-- Any connected set is a cell. -/
theorem isCell_of_isConnected {i : ℕ} {S : Set (Fin i → ℝ)} (hS : IsConnected S) : IsCell S := hS

/-- The closure of a cell is a cell. -/
theorem IsCell.closure {i : ℕ} {S : Set (Fin i → ℝ)} (hS : IsCell S) : IsCell (closure S) :=
  IsConnected.closure hS

/-- The one-step projection of a cell is a cell. -/
theorem IsCell.projectStep {m : ℕ} {S : Set (Fin (m + 1) → ℝ)} (hS : IsCell S) :
    IsCell (projectStep S) :=
  hS.image Fin.init continuous_finInit.continuousOn

/-- The vertical cylinder over a cell is a cell. -/
theorem IsCell.cylinderSet {m : ℕ} {S : Set (Fin m → ℝ)} (hS : IsCell S) :
    IsCell (cylinderSet S) := by
  rw [cylinderSet_eq_image_snocHomeomorph]
  exact (hS.prod isConnected_univ).image _ (snocHomeomorph m).continuous.continuousOn

/-- A subset `S ⊆ ℝⁱ` is *sign-invariant* for a set of polynomials `P ⊆ ℚ[x₁, …, xᵢ]` if
every `p ∈ P` has constant sign on `S` (`main.tex:376`), reusing `TauCeti.SignInvariant`. -/
def IsSignInvariantFor {i : ℕ} (P : Set (MvPolynomial (Fin i) ℚ)) (S : Set (Fin i → ℝ)) : Prop :=
  ∀ p ∈ P, TauCeti.SignInvariant (fun s ↦ evalRat s p) S

/-- Characterization of `IsSignInvariantFor`. -/
theorem isSignInvariantFor_iff {i : ℕ} {P : Set (MvPolynomial (Fin i) ℚ)} {S : Set (Fin i → ℝ)} :
    IsSignInvariantFor P S ↔ ∀ p ∈ P, TauCeti.SignInvariant (fun s ↦ evalRat s p) S := Iff.rfl

/-- Extract sign-invariance for an individual polynomial `p ∈ P`. -/
theorem IsSignInvariantFor.signInvariant {i : ℕ} {P : Set (MvPolynomial (Fin i) ℚ)}
    {S : Set (Fin i → ℝ)} (h : IsSignInvariantFor P S) {p : MvPolynomial (Fin i) ℚ} (hp : p ∈ P) :
    TauCeti.SignInvariant (fun s ↦ evalRat s p) S := h p hp

/-- Sign-invariance passes to subsets of `P`. -/
theorem IsSignInvariantFor.anti {i : ℕ} {P Q : Set (MvPolynomial (Fin i) ℚ)}
    {S : Set (Fin i → ℝ)} (hQ : IsSignInvariantFor Q S) (hPQ : P ⊆ Q) :
    IsSignInvariantFor P S :=
  fun p hp ↦ hQ p (hPQ hp)

/-- Sign-invariance is monotone under shrinking `S`. -/
theorem IsSignInvariantFor.mono {i : ℕ} {P : Set (MvPolynomial (Fin i) ℚ)}
    {S T : Set (Fin i → ℝ)} (hT : IsSignInvariantFor P T) (hST : S ⊆ T) :
    IsSignInvariantFor P S :=
  fun p hp ↦ (hT p hp).mono hST

/-- Sign-invariance on two intersecting sets implies sign-invariance on their union. -/
theorem IsSignInvariantFor.union {i : ℕ} {P : Set (MvPolynomial (Fin i) ℚ)}
    {S T : Set (Fin i → ℝ)} (hS : IsSignInvariantFor P S) (hT : IsSignInvariantFor P T)
    (hST : (S ∩ T).Nonempty) : IsSignInvariantFor P (S ∪ T) :=
  fun p hp ↦ (hS p hp).union (hT p hp) hST

/-- A set `S ⊆ ℝⁿ` is *truth-invariant* for a formula `φ` in `n` variables if `φ` takes the
same truth value at all points of `S` (`main.tex:377`). -/
def IsTruthInvariant {n : ℕ} (φ : Formula n) (S : Set (Fin n → ℝ)) : Prop :=
  ∀ s ∈ S, ∀ s' ∈ S, (φ.Holds s ↔ φ.Holds s')

/-- Characterization of `IsTruthInvariant`. -/
theorem isTruthInvariant_iff {n : ℕ} {φ : Formula n} {S : Set (Fin n → ℝ)} :
    IsTruthInvariant φ S ↔ ∀ s ∈ S, ∀ s' ∈ S, (φ.Holds s ↔ φ.Holds s') := Iff.rfl

/-- A set `S ⊆ ℝⁱ` (`i ≤ n`) is *UNSAT* for a formula `φ(x₁, …, xₙ)` if no point `s ∈ S` can
be extended to a satisfying assignment `x ∈ ℝⁿ` of `φ` (`main.tex:377, 458, 493, 578`).
When `i = n`, this reduces directly to `∀ s ∈ S, ¬ φ.Holds s`. -/
def IsUnsat {n i : ℕ} (φ : Formula n) (hi : i ≤ n) (S : Set (Fin i → ℝ)) : Prop :=
  ∀ s ∈ S, ∀ x : Fin n → ℝ, projCoords hi x = s → ¬ φ.Holds x

/-- Characterization of `IsUnsat`. -/
theorem isUnsat_iff {n i : ℕ} {φ : Formula n} {hi : i ≤ n} {S : Set (Fin i → ℝ)} :
    IsUnsat φ hi S ↔ ∀ s ∈ S, ∀ x : Fin n → ℝ, projCoords hi x = s → ¬ φ.Holds x := Iff.rfl

/-- Elimination lemma for `IsUnsat`: if `projCoords hi x ∈ S`, then `¬ φ.Holds x`. -/
theorem IsUnsat.not_holds {n i : ℕ} {φ : Formula n} {hi : i ≤ n} {S : Set (Fin i → ℝ)}
    (hS : IsUnsat φ hi S) {x : Fin n → ℝ} (hx : projCoords hi x ∈ S) : ¬ φ.Holds x :=
  hS (projCoords hi x) hx x rfl

/-- At full dimension `i = n`, `IsUnsat φ le_rfl S` means `φ` is false at every point of `S`. -/
theorem isUnsat_full_iff {n : ℕ} {φ : Formula n} {S : Set (Fin n → ℝ)} :
    IsUnsat φ (le_refl n) S ↔ ∀ s ∈ S, ¬ φ.Holds s := by
  constructor
  · intro h s hs
    exact h s hs s (projCoords_refl s)
  · intro h s hs x hxs
    rw [projCoords_refl] at hxs
    subst hxs
    exact h x hs

/-- `IsUnsat` is downward-closed with respect to set inclusion. -/
theorem IsUnsat.mono {n i : ℕ} {φ : Formula n} {hi : i ≤ n} {S T : Set (Fin i → ℝ)}
    (hT : IsUnsat φ hi T) (hST : S ⊆ T) : IsUnsat φ hi S :=
  fun s hs x hx ↦ hT s (hST hs) x hx

/-- `IsUnsat` is preserved by indexed unions. -/
theorem isUnsat_iUnion {n i : ℕ} {ι : Type*} {φ : Formula n} {hi : i ≤ n}
    {S : ι → Set (Fin i → ℝ)} (hS : ∀ j, IsUnsat φ hi (S j)) :
    IsUnsat φ hi (⋃ j, S j) := by
  intro s hs x hx
  rcases mem_iUnion.1 hs with ⟨j, hj⟩
  exact hS j s hj x hx

/-- Lifting UNSAT from a full vertical cylinder `S × ℝ ⊆ ℝᵐ⁺¹` down to its base `S ⊆ ℝᵐ`. -/
theorem IsUnsat.of_cylinderSet {n m : ℕ} {φ : Formula n} {hi : m + 1 ≤ n}
    {S : Set (Fin m → ℝ)} (hcyl : IsUnsat φ hi (cylinderSet S)) :
    IsUnsat φ (Nat.le_of_succ_le hi) S := by
  intro s hs x hxs
  have hx_cyl : projCoords hi x ∈ cylinderSet S := by
    rw [mem_cylinderSet, ← projCoords_le_succ, projCoords_comp]
    exact hxs ▸ hs
  exact hcyl (projCoords hi x) hx_cyl x rfl

/-- If the solution set of `φ` is open in `ℝⁿ`, then the set of UNSAT partial samples in `ℝⁱ`
is closed, so closing any UNSAT set `S ⊆ ℝⁱ` preserves UNSAT (`main.tex:341, 502`). -/
theorem IsUnsat.closure_of_isOpen_solutionSet {n i : ℕ} {φ : Formula n} {hi : i ≤ n}
    (hopen : IsOpen φ.solutionSet) {S : Set (Fin i → ℝ)} (hS : IsUnsat φ hi S) :
    IsUnsat φ hi (closure S) := by
  have hU : IsOpen (projCoords hi '' φ.solutionSet) := isOpenMap_projCoords hi _ hopen
  have hsub : S ⊆ (projCoords hi '' φ.solutionSet)ᶜ := by
    rintro s hs ⟨x, hxφ, hxs⟩
    exact hS s hs x hxs hxφ
  have hcl : closure S ⊆ (projCoords hi '' φ.solutionSet)ᶜ :=
    closure_minimal hsub hU.isClosed_compl
  intro s hs x hxs hxφ
  exact hcl hs ⟨x, hxφ, hxs⟩

/-- For a negation-free formula with only strict constraints, the closure of any UNSAT set is
still UNSAT (`main.tex:341, 502`). -/
theorem IsUnsat.closure_of_isPositiveStrict {n i : ℕ} {φ : Formula n} {hi : i ≤ n}
    (hφ : φ.IsPositiveStrict) {S : Set (Fin i → ℝ)} (hS : IsUnsat φ hi S) :
    IsUnsat φ hi (closure S) :=
  hS.closure_of_isOpen_solutionSet (φ.isOpen_solutionSet_of_isPositiveStrict hφ)

/-- **Closing cells violating a strict constraint (`main.tex:551`).**
If `c` is a strict constraint in the first `i` variables implied by `φ` (for instance, a strict
conjunct of `φ`), and `S ⊆ ℝⁱ` violates `c`, then `closure S` is UNSAT for `φ`. -/
theorem isUnsat_closure_of_violates_strict_constraint {n i : ℕ} {φ : Formula n} {hi : i ≤ n}
    {c : Constraint i} (hc : c.IsStrict)
    (himp : ∀ x : Fin n → ℝ, φ.Holds x → c.Holds (projCoords hi x))
    {S : Set (Fin i → ℝ)} (hS : ∀ s ∈ S, ¬ c.Holds s) :
    IsUnsat φ hi (closure S) := by
  intro s hs x hxs hxφ
  exact c.not_holds_of_mem_closure hc hS s hs (hxs ▸ himp x hxφ)

/-- The set of points in `ℝⁱ` sharing the same sign vector as `s` on every `p ∈ P`. -/
def signClass {i : ℕ} (P : Set (MvPolynomial (Fin i) ℚ)) (s : Fin i → ℝ) : Set (Fin i → ℝ) :=
  {t | ∀ p ∈ P, SignType.sign (evalRat t p) = SignType.sign (evalRat s p)}

/-- Membership in `signClass P s`. -/
theorem mem_signClass {i : ℕ} {P : Set (MvPolynomial (Fin i) ℚ)} {s t : Fin i → ℝ} :
    t ∈ signClass P s ↔ ∀ p ∈ P, SignType.sign (evalRat t p) = SignType.sign (evalRat s p) :=
  Iff.rfl

/-- Every point belongs to its own sign class. -/
theorem mem_signClass_self {i : ℕ} (P : Set (MvPolynomial (Fin i) ℚ)) (s : Fin i → ℝ) :
    s ∈ signClass P s :=
  fun _ _ ↦ rfl

/-- The sign class of `s` with respect to a finite polynomial set `P` is semialgebraic. -/
theorem isSemialgebraic_signClass {i : ℕ} (P : Finset (MvPolynomial (Fin i) ℚ))
    (s : Fin i → ℝ) : TauCeti.IsSemialgebraic (signClass (P : Set _) s) := by
  have h : signClass (P : Set _) s =
      ⋂ p ∈ (P : Set _), {t | SignType.sign (eval t (p.map (Rat.castHom ℝ))) =
        SignType.sign (evalRat s p)} := by
    ext t
    simp only [mem_signClass, mem_iInter, mem_ofPred_eq, evalRat_eq_eval_map]
  rw [h]
  exact TauCeti.IsSemialgebraic.biInter P.finite_toSet fun p _ ↦
    TauCeti.isSemialgebraic_sign_eval_eq (p.map (Rat.castHom ℝ)) (SignType.sign (evalRat s p))

/-- The maximal sign-invariant cell `S(P, s)` containing `s` for `P ⊆ ℚ[x₁, …, xᵢ]`
(`main.tex:379`): the connected component of `s` inside `signClass P s`. -/
noncomputable def maxSignInvariantCell {i : ℕ} (P : Set (MvPolynomial (Fin i) ℚ)) (s : Fin i → ℝ) :
    Set (Fin i → ℝ) :=
  connectedComponentIn (signClass P s) s

/-- `s` always belongs to `S(P, s)`. -/
@[simp]
theorem mem_maxSignInvariantCell_self {i : ℕ} (P : Set (MvPolynomial (Fin i) ℚ))
    (s : Fin i → ℝ) : s ∈ maxSignInvariantCell P s :=
  mem_connectedComponentIn (mem_signClass_self P s)

/-- `S(P, s)` is a subset of `signClass P s`. -/
theorem maxSignInvariantCell_subset_signClass {i : ℕ} (P : Set (MvPolynomial (Fin i) ℚ))
    (s : Fin i → ℝ) : maxSignInvariantCell P s ⊆ signClass P s :=
  connectedComponentIn_subset (signClass P s) s

/-- `S(P, s)` is a cell (non-empty and connected). -/
theorem isCell_maxSignInvariantCell {i : ℕ} (P : Set (MvPolynomial (Fin i) ℚ)) (s : Fin i → ℝ) :
    IsCell (maxSignInvariantCell P s) :=
  isConnected_connectedComponentIn_iff.2 (mem_signClass_self P s)

/-- `S(P, s)` is sign-invariant for `P`. -/
theorem isSignInvariantFor_maxSignInvariantCell {i : ℕ} (P : Set (MvPolynomial (Fin i) ℚ))
    (s : Fin i → ℝ) : IsSignInvariantFor P (maxSignInvariantCell P s) := by
  intro p hp
  refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
  have hx' := maxSignInvariantCell_subset_signClass P s hx p hp
  have hy' := maxSignInvariantCell_subset_signClass P s hy p hp
  exact hx'.trans hy'.symm

/-- **Maximality of `S(P, s)` (`main.tex:379`).** Every sign-invariant cell for `P` containing
`s` is contained in `S(P, s)`. -/
theorem subset_maxSignInvariantCell {i : ℕ} {P : Set (MvPolynomial (Fin i) ℚ)} {s : Fin i → ℝ}
    {S : Set (Fin i → ℝ)} (hcell : IsCell S) (hs : s ∈ S) (hinv : IsSignInvariantFor P S) :
    S ⊆ maxSignInvariantCell P s := by
  refine hcell.isPreconnected.subset_connectedComponentIn hs fun t ht p hp ↦ ?_
  exact TauCeti.signInvariant_def.1 (hinv p hp) t ht s hs

/-- Any connected sign-invariant set for `P` that intersects `S(P, s)` is contained in `S(P, s)`. -/
theorem subset_maxSignInvariantCell_of_inter {i : ℕ} {P : Set (MvPolynomial (Fin i) ℚ)}
    {s : Fin i → ℝ} {E : Set (Fin i → ℝ)} (hE : IsCell E) (hinv : IsSignInvariantFor P E)
    (hinter : (E ∩ maxSignInvariantCell P s).Nonempty) :
    E ⊆ maxSignInvariantCell P s := by
  have hunion_cell : IsCell (E ∪ maxSignInvariantCell P s) :=
    ⟨hE.nonempty.mono subset_union_left,
      hE.isPreconnected.union' hinter (isCell_maxSignInvariantCell P s).isPreconnected⟩
  have hunion_inv : IsSignInvariantFor P (E ∪ maxSignInvariantCell P s) :=
    hinv.union (isSignInvariantFor_maxSignInvariantCell P s) hinter
  have hs : s ∈ E ∪ maxSignInvariantCell P s := Or.inr (mem_maxSignInvariantCell_self P s)
  exact subset_union_left.trans (subset_maxSignInvariantCell hunion_cell hs hunion_inv)

/-- **Uniqueness of `S(P, s)` (`main.tex:379`).** A set `T` equals `S(P, s)` iff it is a
sign-invariant cell for `P` containing `s` that contains every other such cell. -/
theorem eq_maxSignInvariantCell_iff {i : ℕ} {P : Set (MvPolynomial (Fin i) ℚ)} {s : Fin i → ℝ}
    {T : Set (Fin i → ℝ)} :
    T = maxSignInvariantCell P s ↔
      IsCell T ∧ s ∈ T ∧ IsSignInvariantFor P T ∧
        ∀ S, IsCell S → s ∈ S → IsSignInvariantFor P S → S ⊆ T := by
  constructor
  · rintro rfl
    exact ⟨isCell_maxSignInvariantCell P s, mem_maxSignInvariantCell_self P s,
      isSignInvariantFor_maxSignInvariantCell P s, fun _ h1 h2 h3 ↦
        subset_maxSignInvariantCell h1 h2 h3⟩
  · rintro ⟨hcell, hs, hinv, hmax⟩
    exact Subset.antisymm (subset_maxSignInvariantCell hcell hs hinv)
      (hmax _ (isCell_maxSignInvariantCell P s) (mem_maxSignInvariantCell_self P s)
        (isSignInvariantFor_maxSignInvariantCell P s))

/-- A point in the closure of `S(P, s)` that has the same signs as `s` on `P` already belongs to
`S(P, s)`. -/
theorem mem_maxSignInvariantCell_of_mem_closure_of_mem_signClass {i : ℕ}
    {P : Set (MvPolynomial (Fin i) ℚ)} {s t : Fin i → ℝ}
    (hcl : t ∈ closure (maxSignInvariantCell P s)) (ht : t ∈ signClass P s) :
    t ∈ maxSignInvariantCell P s := by
  have hconn : IsConnected (maxSignInvariantCell P s ∪ {t}) := by
    refine ⟨⟨s, Or.inl (mem_maxSignInvariantCell_self P s)⟩, ?_⟩
    exact (isCell_maxSignInvariantCell P s).isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 hcl))
  have hinv : IsSignInvariantFor P (maxSignInvariantCell P s ∪ {t}) := by
    intro p hp
    refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
    have hkey (z : Fin i → ℝ) (hz : z ∈ maxSignInvariantCell P s ∪ {t}) :
        SignType.sign (evalRat z p) = SignType.sign (evalRat s p) := by
      rcases hz with hz | rfl
      · exact maxSignInvariantCell_subset_signClass P s hz p hp
      · exact ht p hp
    exact (hkey x hx).trans (hkey y hy).symm
  exact subset_maxSignInvariantCell hconn (Or.inl (mem_maxSignInvariantCell_self P s)) hinv
    (Or.inr rfl)

/-- For every finite polynomial set `P`, the maximal sign-invariant cell `S(P, s)` is
semialgebraic (via `TauCeti.IsSemialgebraic.connectedComponentIn`). -/
theorem isSemialgebraic_maxSignInvariantCell {i : ℕ} (P : Finset (MvPolynomial (Fin i) ℚ))
    (s : Fin i → ℝ) : TauCeti.IsSemialgebraic (maxSignInvariantCell (P : Set _) s) :=
  (isSemialgebraic_signClass P s).connectedComponentIn s

end Papers.arxiv_2306_16757
