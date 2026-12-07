module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Zak P. Tonks, Ali K.
   Uncu, "A Poly-algorithmic Approach to Quantifier Elimination", arXiv:2302.06814,
   https://arxiv.org/abs/2302.06814. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.RealArithmetic.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Order.Basic
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import TauCeti.Geometry.RealAlgebraic.Projection.Lazard.Basic
public import TauCeti.Geometry.RealAlgebraic.SignInvariant
import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Core Definitions for Poly-Algorithmic Quantifier Elimination

Core carriers and definitions for the Lean 4 formalization of James H. Davenport, Zak P. Tonks,
and Ali K. Uncu, *"A Poly-algorithmic Approach to Quantifier Elimination"* (`arXiv:2302.06814`).

## Main definitions

- `RelOp`, `RealFormula`, `Quantifier`, `PrenexFormula`, `IQER`: quantifier-free polynomial
  relations (`=`, `≠`, `<`, `≤`, `>`, `≥`), Tarski formulas (bridged to
  `Cslib.Logic.RealArithmetic.Formula`), prenex Real Quantifier Elimination problems
  (`eq:QE`, `main.tex:186-189`), and Intermediate Quantifier Elimination Results
  (`eq:QE2`, `main.tex:192-195`).
- `TestPoint`, `IsVirtualSubstitution`: structural test-points (exact roots, infinitesimal
  offsets `± ε`, and extremal points `± ∞`) with guards and Definition 1
  (`defn:virtual-substitution`, `main.tex:232-234`).
- `IsCurtain`, `HasCurtainAt`, `HasPointCurtainAt`, `nullificationLocus`, `OnlyPointCurtains`,
  `IsExplicitCurtain`, `ContainsExplicitCurtain`, `IsImplicitCurtain`, `IsMixedCurtain`:
  curtains, point-curtains, and the explicit/implicit/mixed classification
  (Definitions 2–4, `def:implicit_explicit`, `main.tex:299-322`).
- `lazardProjectionMv`, `ecLazardProjection`: the Lazard projection `P_L` and the
  single-equational-constraint Lazard projection `P_L^{{f}}` (`thm:point-curtains`,
  `main.tex:353-354`).
-/

public section

open Filter MvPolynomial Set Topology

namespace Papers.arxiv_2302_06814

/-! ### Real polynomial formulas, Tarski formulas, QE problems, and IQERs (`eq:QE`, `eq:QE2`) -/

/-- The six order/equality relational operators `ρ ∈ {=, ≠, <, ≤, >, ≥}` appearing in Tarski
and real polynomial formulas (`main.tex:189`). -/
inductive RelOp : Type
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  deriving DecidableEq, Repr

/-- Semantics of a relational operator comparing a real value against `0`. -/
@[expose] def RelOp.Holds : RelOp → ℝ → Prop
  | .eq, r => r = 0
  | .ne, r => r ≠ 0
  | .lt, r => r < 0
  | .le, r => r ≤ 0
  | .gt, r => 0 < r
  | .ge, r => 0 ≤ r

@[simp] theorem RelOp.holds_eq (r : ℝ) : RelOp.eq.Holds r ↔ r = 0 := Iff.rfl

@[simp] theorem RelOp.holds_ne (r : ℝ) : RelOp.ne.Holds r ↔ r ≠ 0 := Iff.rfl

@[simp] theorem RelOp.holds_lt (r : ℝ) : RelOp.lt.Holds r ↔ r < 0 := Iff.rfl

@[simp] theorem RelOp.holds_le (r : ℝ) : RelOp.le.Holds r ↔ r ≤ 0 := Iff.rfl

@[simp] theorem RelOp.holds_gt (r : ℝ) : RelOp.gt.Holds r ↔ 0 < r := Iff.rfl

@[simp] theorem RelOp.holds_ge (r : ℝ) : RelOp.ge.Holds r ↔ 0 ≤ r := Iff.rfl

/-- Logical negation of a relational operator. -/
@[expose] def RelOp.negate : RelOp → RelOp
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt

/-- Negating a relational operator corresponds to logical negation of its semantics. -/
theorem RelOp.holds_negate_iff (ρ : RelOp) (r : ℝ) : ρ.negate.Holds r ↔ ¬ ρ.Holds r := by
  cases ρ <;> simp [RelOp.negate, RelOp.Holds, not_lt, not_le]

/-- Two real numbers with the same sign satisfy the exact same relational comparisons with `0`. -/
theorem RelOp.holds_iff_of_sign_eq (ρ : RelOp) {r s : ℝ}
    (h : SignType.sign r = SignType.sign s) : ρ.Holds r ↔ ρ.Holds s := by
  change (if 0 < r then (1 : SignType) else if r < 0 then -1 else 0) =
    (if 0 < s then (1 : SignType) else if s < 0 then -1 else 0) at h
  cases ρ <;> simp only [RelOp.Holds] <;> split_ifs at h <;> grind

/-- A quantifier-free Boolean combination of polynomial relations `P(x) ρ 0` in `n` real
variables (`main.tex:189`). -/
inductive RealFormula (n : ℕ) : Type
  | true : RealFormula n
  | false : RealFormula n
  | atom : MvPolynomial (Fin n) ℝ → RelOp → RealFormula n
  | not : RealFormula n → RealFormula n
  | and : RealFormula n → RealFormula n → RealFormula n
  | or : RealFormula n → RealFormula n → RealFormula n

/-- Satisfaction of a quantifier-free `RealFormula n` at `x : Fin n → ℝ`. -/
@[expose] def RealFormula.Holds {n : ℕ} : RealFormula n → (Fin n → ℝ) → Prop
  | .true, _ => True
  | .false, _ => False
  | .atom p ρ, x => ρ.Holds (MvPolynomial.eval x p)
  | .not φ, x => ¬ φ.Holds x
  | .and φ ψ, x => φ.Holds x ∧ ψ.Holds x
  | .or φ ψ, x => φ.Holds x ∨ ψ.Holds x

@[simp] theorem RealFormula.holds_true {n : ℕ} (x : Fin n → ℝ) :
    (RealFormula.true : RealFormula n).Holds x ↔ True := Iff.rfl

@[simp] theorem RealFormula.holds_false {n : ℕ} (x : Fin n → ℝ) :
    (RealFormula.false : RealFormula n).Holds x ↔ False := Iff.rfl

@[simp] theorem RealFormula.holds_atom {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (ρ : RelOp)
    (x : Fin n → ℝ) : (RealFormula.atom p ρ).Holds x ↔ ρ.Holds (MvPolynomial.eval x p) :=
  Iff.rfl

@[simp] theorem RealFormula.holds_not {n : ℕ} (φ : RealFormula n) (x : Fin n → ℝ) :
    (RealFormula.not φ).Holds x ↔ ¬ φ.Holds x := Iff.rfl

@[simp] theorem RealFormula.holds_and {n : ℕ} (φ ψ : RealFormula n) (x : Fin n → ℝ) :
    (RealFormula.and φ ψ).Holds x ↔ φ.Holds x ∧ ψ.Holds x := Iff.rfl

@[simp] theorem RealFormula.holds_or {n : ℕ} (φ ψ : RealFormula n) (x : Fin n → ℝ) :
    (RealFormula.or φ ψ).Holds x ↔ φ.Holds x ∨ ψ.Holds x := Iff.rfl

/-- The solution set `{x | φ.Holds x}` of a quantifier-free real polynomial formula. -/
def RealFormula.solutionSet {n : ℕ} (φ : RealFormula n) : Set (Fin n → ℝ) :=
  {x | φ.Holds x}

@[simp] theorem RealFormula.mem_solutionSet {n : ℕ} (φ : RealFormula n) (x : Fin n → ℝ) :
    x ∈ φ.solutionSet ↔ φ.Holds x := Iff.rfl

/-- Disjunction over a list of real formulas. -/
@[expose] def RealFormula.bigOr {n : ℕ} : List (RealFormula n) → RealFormula n
  | [] => .false
  | φ :: rest => .or φ (bigOr rest)

/-- `bigOr` on the empty list is `.false`. -/
@[simp] theorem RealFormula.bigOr_nil {n : ℕ} :
    RealFormula.bigOr ([] : List (RealFormula n)) = .false := rfl

/-- `bigOr` on a cons list is `.or φ (bigOr rest)`. -/
@[simp] theorem RealFormula.bigOr_cons {n : ℕ} (φ : RealFormula n) (rest : List (RealFormula n)) :
    RealFormula.bigOr (φ :: rest) = .or φ (RealFormula.bigOr rest) := rfl

/-- Conjunction over a list of real formulas. -/
@[expose] def RealFormula.bigAnd {n : ℕ} : List (RealFormula n) → RealFormula n
  | [] => .true
  | φ :: rest => .and φ (bigAnd rest)

/-- `bigAnd` on the empty list is `.true`. -/
@[simp] theorem RealFormula.bigAnd_nil {n : ℕ} :
    RealFormula.bigAnd ([] : List (RealFormula n)) = .true := rfl

/-- `bigAnd` on a cons list is `.and φ (bigAnd rest)`. -/
@[simp] theorem RealFormula.bigAnd_cons {n : ℕ} (φ : RealFormula n) (rest : List (RealFormula n)) :
    RealFormula.bigAnd (φ :: rest) = .and φ (RealFormula.bigAnd rest) := rfl

/-- Semantics of a list disjunction. -/
theorem RealFormula.holds_bigOr_iff {n : ℕ} (L : List (RealFormula n)) (x : Fin n → ℝ) :
    (RealFormula.bigOr L).Holds x ↔ ∃ φ ∈ L, φ.Holds x := by
  induction L with
  | nil => simp [RealFormula.bigOr]
  | cons φ rest ih => simp [RealFormula.bigOr, ih]

/-- Semantics of a list conjunction. -/
theorem RealFormula.holds_bigAnd_iff {n : ℕ} (L : List (RealFormula n)) (x : Fin n → ℝ) :
    (RealFormula.bigAnd L).Holds x ↔ ∀ φ ∈ L, φ.Holds x := by
  induction L with
  | nil => simp [RealFormula.bigAnd]
  | cons φ rest ih => simp [RealFormula.bigAnd, ih]

/-- Finite set of polynomials occurring in the atomic constraints of a `RealFormula`. -/
noncomputable def RealFormula.polys {n : ℕ} :
    RealFormula n → Finset (MvPolynomial (Fin n) ℝ)
  | .true => ∅
  | .false => ∅
  | .atom p _ => {p}
  | .not φ => φ.polys
  | .and φ ψ => by classical exact φ.polys ∪ ψ.polys
  | .or φ ψ => by classical exact φ.polys ∪ ψ.polys

@[simp] theorem RealFormula.polys_true {n : ℕ} :
    (RealFormula.true : RealFormula n).polys = ∅ := by rfl

@[simp] theorem RealFormula.polys_false {n : ℕ} :
    (RealFormula.false : RealFormula n).polys = ∅ := by rfl

@[simp] theorem RealFormula.polys_atom {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (ρ : RelOp) :
    (RealFormula.atom p ρ).polys = {p} := by rfl

@[simp] theorem RealFormula.polys_not {n : ℕ} (φ : RealFormula n) :
    (RealFormula.not φ).polys = φ.polys := by rfl

/-- Membership in `polys` of a conjunction. -/
theorem RealFormula.mem_polys_and {n : ℕ} (φ ψ : RealFormula n)
    (p : MvPolynomial (Fin n) ℝ) :
    p ∈ (RealFormula.and φ ψ).polys ↔ p ∈ φ.polys ∨ p ∈ ψ.polys := by
  classical
  simp [RealFormula.polys]

/-- Membership in `polys` of a disjunction. -/
theorem RealFormula.mem_polys_or {n : ℕ} (φ ψ : RealFormula n)
    (p : MvPolynomial (Fin n) ℝ) :
    p ∈ (RealFormula.or φ ψ).polys ↔ p ∈ φ.polys ∨ p ∈ ψ.polys := by
  classical
  simp [RealFormula.polys]

/-- Rename variables of a quantifier-free `RealFormula` along `f : Fin m → Fin n`. -/
noncomputable def RealFormula.rename {m n : ℕ} (f : Fin m → Fin n) :
    RealFormula m → RealFormula n
  | .true => .true
  | .false => .false
  | .atom p ρ => .atom (MvPolynomial.rename f p) ρ
  | .not φ => .not (φ.rename f)
  | .and φ ψ => .and (φ.rename f) (ψ.rename f)
  | .or φ ψ => .or (φ.rename f) (ψ.rename f)

/-- Semantics of `RealFormula.rename`: evaluating `φ.rename f` at `x` equals evaluating `φ` at
`x ∘ f`. -/
@[simp] theorem RealFormula.holds_rename {m n : ℕ} (f : Fin m → Fin n)
    (φ : RealFormula m) (x : Fin n → ℝ) :
    (φ.rename f).Holds x ↔ φ.Holds (x ∘ f) := by
  induction φ with
  | true => rfl
  | false => rfl
  | atom p ρ =>
    simp [RealFormula.rename, MvPolynomial.eval_rename]
  | not φ ih =>
    simpa [RealFormula.rename] using not_congr ih
  | and φ ψ ih₁ ih₂ =>
    simpa [RealFormula.rename] using and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ =>
    simpa [RealFormula.rename] using or_congr ih₁ ih₂

/-- Polynomials appearing in `φ.rename f` are precisely `MvPolynomial.rename f p` for
`p ∈ φ.polys`. -/
theorem RealFormula.mem_polys_rename {m n : ℕ} (f : Fin m → Fin n)
    (φ : RealFormula m) (q : MvPolynomial (Fin n) ℝ) :
    q ∈ (φ.rename f).polys ↔ ∃ p ∈ φ.polys, MvPolynomial.rename f p = q := by
  induction φ with
  | true | false => simp [RealFormula.rename]
  | atom p ρ =>
    simp [RealFormula.rename, eq_comm]
  | not φ ih =>
    simpa [RealFormula.rename] using ih
  | and φ ψ ih₁ ih₂ =>
    simp only [RealFormula.rename, RealFormula.mem_polys_and, ih₁, ih₂]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨p, Or.inl hp, rfl⟩
      · exact ⟨p, Or.inr hp, rfl⟩
    · rintro ⟨p, hp | hp, rfl⟩
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr ⟨p, hp, rfl⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [RealFormula.rename, RealFormula.mem_polys_or, ih₁, ih₂]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨p, Or.inl hp, rfl⟩
      · exact ⟨p, Or.inr hp, rfl⟩
    · rintro ⟨p, hp | hp, rfl⟩
      · exact Or.inl ⟨p, hp, rfl⟩
      · exact Or.inr ⟨p, hp, rfl⟩

/-- Predicate asserting that all polynomials appearing in a `RealFormula` have integer
coefficients, i.e., that it is a *Tarski formula* (`main.tex:189`). -/
def RealFormula.IsTarski {n : ℕ} (φ : RealFormula n) : Prop :=
  ∀ p ∈ φ.polys, ∃ q : MvPolynomial (Fin n) ℤ,
    MvPolynomial.map (Int.castRingHom ℝ) q = p

/-- Unfolding characterization of `RealFormula.IsTarski`. -/
theorem RealFormula.isTarski_iff {n : ℕ} {φ : RealFormula n} :
    φ.IsTarski ↔
      ∀ p ∈ φ.polys, ∃ q : MvPolynomial (Fin n) ℤ,
        MvPolynomial.map (Int.castRingHom ℝ) q = p := Iff.rfl

/-- Translate a `Cslib.Logic.RealArithmetic.Formula` directly into a `RealFormula` with
integer-coefficient polynomials. -/
noncomputable def RealFormula.ofCslib {n : ℕ} :
    Cslib.Logic.RealArithmetic.Formula n → RealFormula n
  | .false => .false
  | .eqZero t => .atom (MvPolynomial.map (Int.castRingHom ℝ) t.toPolynomial) .eq
  | .ltZero t => .atom (MvPolynomial.map (Int.castRingHom ℝ) t.toPolynomial) .lt
  | .not p => .not (ofCslib p)
  | .and p q => .and (ofCslib p) (ofCslib q)
  | .or p q => .or (ofCslib p) (ofCslib q)

/-- Every formula imported from `Cslib.Logic.RealArithmetic.Formula` is a Tarski formula. -/
theorem RealFormula.isTarski_ofCslib {n : ℕ} (φ : Cslib.Logic.RealArithmetic.Formula n) :
    (RealFormula.ofCslib φ).IsTarski := by
  intro p hp
  induction φ with
  | false => simp [RealFormula.ofCslib] at hp
  | eqZero t =>
    simp only [RealFormula.ofCslib, polys_atom, Finset.mem_singleton] at hp
    exact ⟨t.toPolynomial, hp.symm⟩
  | ltZero t =>
    simp only [RealFormula.ofCslib, polys_atom, Finset.mem_singleton] at hp
    exact ⟨t.toPolynomial, hp.symm⟩
  | not f ih => exact ih hp
  | and f g ihf ihg =>
    rcases (mem_polys_and _ _ _).mp hp with h | h
    · exact ihf h
    · exact ihg h
  | or f g ihf ihg =>
    rcases (mem_polys_or _ _ _).mp hp with h | h
    · exact ihf h
    · exact ihg h

/-- `RealFormula.ofCslib` preserves exact solution sets. -/
theorem RealFormula.solutionSet_ofCslib {n : ℕ} (φ : Cslib.Logic.RealArithmetic.Formula n) :
    (RealFormula.ofCslib φ).solutionSet = φ.solutionSet := by
  ext x
  induction φ with
  | false => simp [RealFormula.ofCslib, RealFormula.solutionSet,
      Cslib.Logic.RealArithmetic.Formula.solutionSet]
  | eqZero t =>
    simp [RealFormula.ofCslib, RealFormula.solutionSet,
      Cslib.Logic.RealArithmetic.Formula.solutionSet, MvPolynomial.eval_map,
      Cslib.Logic.RealArithmetic.Term.eval_toPolynomial]
  | ltZero t =>
    simp [RealFormula.ofCslib, RealFormula.solutionSet,
      Cslib.Logic.RealArithmetic.Formula.solutionSet, MvPolynomial.eval_map,
      Cslib.Logic.RealArithmetic.Term.eval_toPolynomial]
  | not f ih =>
    simpa [RealFormula.ofCslib, RealFormula.solutionSet,
      Cslib.Logic.RealArithmetic.Formula.solutionSet] using not_congr ih
  | and f g ihf ihg =>
    simpa [RealFormula.ofCslib, RealFormula.solutionSet,
      Cslib.Logic.RealArithmetic.Formula.solutionSet] using and_congr ihf ihg
  | or f g ihf ihg =>
    simpa [RealFormula.ofCslib, RealFormula.solutionSet,
      Cslib.Logic.RealArithmetic.Formula.solutionSet] using or_congr ihf ihg

/-- A first-order quantifier symbol `Q ∈ {∃, ∀}` (`main.tex:184`). -/
inductive Quantifier : Type
  | exists_
  | forall_
  deriving DecidableEq, Repr

/-- Apply a single quantifier symbol to a unary predicate over `ℝ`. -/
@[expose] def Quantifier.apply : Quantifier → (ℝ → Prop) → Prop
  | .exists_, P => ∃ x : ℝ, P x
  | .forall_, P => ∀ x : ℝ, P x

/-- Applying `.exists_` quantifies existentially over `ℝ`. -/
@[simp] theorem Quantifier.apply_exists (P : ℝ → Prop) :
    Quantifier.exists_.apply P ↔ ∃ x : ℝ, P x := Iff.rfl

/-- Applying `.forall_` quantifies universally over `ℝ`. -/
@[simp] theorem Quantifier.apply_forall (P : ℝ → Prop) :
    Quantifier.forall_.apply P ↔ ∀ x : ℝ, P x := Iff.rfl

/-- Dual quantifier (`∃ ↔ ∀`). -/
@[expose] def Quantifier.dual : Quantifier → Quantifier
  | .exists_ => .forall_
  | .forall_ => .exists_

/-- Canonical Boolean connective `B` for a quantifier symbol: disjunction for `∃`,
conjunction for `∀` (`eqn:vts-termination`, `main.tex:375`). -/
@[expose] def Quantifier.canonicalBool : Quantifier → Prop → Prop → Prop
  | .exists_, P, Q => P ∨ Q
  | .forall_, P, Q => P ∧ Q

/-- Canonical Boolean connective for `.exists_` is disjunction. -/
@[simp] theorem Quantifier.canonicalBool_exists (P Q : Prop) :
    Quantifier.exists_.canonicalBool P Q ↔ (P ∨ Q) := Iff.rfl

/-- Canonical Boolean connective for `.forall_` is conjunction. -/
@[simp] theorem Quantifier.canonicalBool_forall (P Q : Prop) :
    Quantifier.forall_.canonicalBool P Q ↔ (P ∧ Q) := Iff.rfl

/-- Canonical finite-list Boolean reduction for a quantifier symbol. -/
@[expose] def Quantifier.canonicalList {n : ℕ} :
    Quantifier → List (RealFormula n) → RealFormula n
  | .exists_, L => RealFormula.bigOr L
  | .forall_, L => RealFormula.bigAnd L

/-- Canonical list reduction for `.exists_` is `RealFormula.bigOr`. -/
@[simp] theorem Quantifier.canonicalList_exists {n : ℕ} (L : List (RealFormula n)) :
    Quantifier.exists_.canonicalList L = RealFormula.bigOr L := rfl

/-- Canonical list reduction for `.forall_` is `RealFormula.bigAnd`. -/
@[simp] theorem Quantifier.canonicalList_forall {n : ℕ} (L : List (RealFormula n)) :
    Quantifier.forall_.canonicalList L = RealFormula.bigAnd L := rfl

/-- A prenex Real Quantifier Elimination problem with `n₀` free variables and `m` quantified
variables `Q₁ x₁ … Qₘ xₘ Φ(y, x)` (`eq:QE`, `main.tex:186-189`). Quantifiers are listed
outermost-first (`i = 0` outermost, `i = m - 1` innermost). -/
structure PrenexFormula (n₀ m : ℕ) : Type where
  /-- The sequence of `m` quantifiers (outermost first). -/
  quantifiers : Fin m → Quantifier
  /-- The quantifier-free matrix `Φ(y, x)` in `n₀ + m` variables. -/
  matrix : RealFormula (n₀ + m)

/-- Inductive semantics of a sequence of `m` quantifiers acting on a predicate on
`Fin (n₀ + m) → ℝ`, quantifying coordinates `n₀, …, n₀ + m - 1` outermost-first. -/
@[expose] def evalQuantifiers :
    {n₀ m : ℕ} → (Fin m → Quantifier) → ((Fin (n₀ + m) → ℝ) → Prop) → (Fin n₀ → ℝ) → Prop
  | _, 0, _, P, y => P y
  | n₀, m + 1, Q, P, y =>
    evalQuantifiers (n₀ := n₀) (m := m) (Fin.init Q)
      (fun z ↦ (Q (Fin.last m)).apply (fun x ↦ P (Fin.snoc z x))) y

/-- `evalQuantifiers` with zero quantifiers evaluates the matrix directly. -/
@[simp] theorem evalQuantifiers_zero {n₀ : ℕ} (Q : Fin 0 → Quantifier)
    (P : (Fin n₀ → ℝ) → Prop) (y : Fin n₀ → ℝ) :
    evalQuantifiers Q P y ↔ P y := Iff.rfl

/-- `evalQuantifiers` peels off the innermost quantifier `Q (Fin.last m)`. -/
@[simp] theorem evalQuantifiers_succ {n₀ m : ℕ} (Q : Fin (m + 1) → Quantifier)
    (P : (Fin (n₀ + (m + 1)) → ℝ) → Prop) (y : Fin n₀ → ℝ) :
    evalQuantifiers Q P y ↔
      evalQuantifiers (Fin.init Q)
        (fun z ↦ (Q (Fin.last m)).apply (fun x ↦ P (Fin.snoc z x))) y := Iff.rfl

/-- Satisfaction of a `PrenexFormula n₀ m` at free-variable assignment `y : Fin n₀ → ℝ`. -/
def PrenexFormula.Holds {n₀ m : ℕ} (Φ : PrenexFormula n₀ m) (y : Fin n₀ → ℝ) : Prop :=
  evalQuantifiers Φ.quantifiers Φ.matrix.Holds y

/-- Characterization of `PrenexFormula.Holds`. -/
theorem PrenexFormula.holds_iff {n₀ m : ℕ} (Φ : PrenexFormula n₀ m) (y : Fin n₀ → ℝ) :
    Φ.Holds y ↔ evalQuantifiers Φ.quantifiers Φ.matrix.Holds y := Iff.rfl

/-- Real Quantifier Elimination solution (`main.tex:189`): a quantifier-free formula `Ψ` in the
`n₀` free variables that is equivalent to `Φ` at every real assignment `y`. -/
def IsQESolution {n₀ m : ℕ} (Φ : PrenexFormula n₀ m) (Ψ : RealFormula n₀) : Prop :=
  ∀ y : Fin n₀ → ℝ, Ψ.Holds y ↔ Φ.Holds y

/-- Characterization of `IsQESolution`. -/
theorem isQESolution_iff {n₀ m : ℕ} (Φ : PrenexFormula n₀ m) (Ψ : RealFormula n₀) :
    IsQESolution Φ Ψ ↔ ∀ y : Fin n₀ → ℝ, Ψ.Holds y ↔ Φ.Holds y := Iff.rfl

/-- An Intermediate Quantifier Elimination Result (`IQER`, `eq:QE2`, `main.tex:192-195`): a
partial elimination leaving `m' ≤ m` quantifiers in the same prefix order. -/
structure IQER (n₀ m : ℕ) : Type where
  /-- Number of remaining quantified variables (`remaining ≤ m`). -/
  remaining : ℕ
  /-- Bound ensuring at most `m` quantified variables remain. -/
  remaining_le : remaining ≤ m
  /-- The partially eliminated prenex formula with `remaining` quantifiers. -/
  formula : PrenexFormula n₀ remaining

/-! ### Virtual Term Substitution (`defn:virtual-substitution`, `main.tex:220-238`) -/

/-- A structural test-point for Virtual Term Substitution (`main.tex:220-234`) in `n` parameter
variables, consisting of a quantifier-free guard `γ(y)` and a filter-valued substitution
semantics `pointFilter a : Filter ℝ` representing exact roots (`pure r`), infinitesimal offsets
(`𝓝[>] r`, `𝓝[<] r`), or extremal points (`atTop`, `atBot`). -/
structure TestPoint (n : ℕ) : Type where
  /-- Quantifier-free guard condition `γ(y)` under which the test-point is relevant. -/
  guard : RealFormula n
  /-- Filter semantics on `ℝ` for each parameter assignment `a ∈ ℝⁿ`. -/
  pointFilter : (Fin n → ℝ) → Filter ℝ

/-- Exact real root test-point `t(y)` with guard `γ(y)`. -/
def TestPoint.exact {n : ℕ} (γ : RealFormula n) (t : (Fin n → ℝ) → ℝ) : TestPoint n where
  guard := γ
  pointFilter := fun a ↦ pure (t a)

@[simp] theorem TestPoint.exact_guard {n : ℕ} (γ : RealFormula n) (t : (Fin n → ℝ) → ℝ) :
    (TestPoint.exact γ t).guard = γ := by rfl

@[simp] theorem TestPoint.exact_pointFilter {n : ℕ} (γ : RealFormula n) (t : (Fin n → ℝ) → ℝ)
    (a : Fin n → ℝ) : (TestPoint.exact γ t).pointFilter a = pure (t a) := by rfl

/-- Right-infinitesimal test-point `t(y) + ε` (`main.tex:224`). -/
def TestPoint.plusEps {n : ℕ} (γ : RealFormula n) (t : (Fin n → ℝ) → ℝ) : TestPoint n where
  guard := γ
  pointFilter := fun a ↦ 𝓝[>] (t a)

@[simp] theorem TestPoint.plusEps_guard {n : ℕ} (γ : RealFormula n) (t : (Fin n → ℝ) → ℝ) :
    (TestPoint.plusEps γ t).guard = γ := by rfl

@[simp] theorem TestPoint.plusEps_pointFilter {n : ℕ} (γ : RealFormula n) (t : (Fin n → ℝ) → ℝ)
    (a : Fin n → ℝ) : (TestPoint.plusEps γ t).pointFilter a = 𝓝[>] (t a) := by rfl

/-- Left-infinitesimal test-point `t(y) - ε` (`main.tex:224`). -/
def TestPoint.minusEps {n : ℕ} (γ : RealFormula n) (t : (Fin n → ℝ) → ℝ) :
    TestPoint n where
  guard := γ
  pointFilter := fun a ↦ 𝓝[<] (t a)

@[simp] theorem TestPoint.minusEps_guard {n : ℕ} (γ : RealFormula n) (t : (Fin n → ℝ) → ℝ) :
    (TestPoint.minusEps γ t).guard = γ := by rfl

@[simp] theorem TestPoint.minusEps_pointFilter {n : ℕ} (γ : RealFormula n) (t : (Fin n → ℝ) → ℝ)
    (a : Fin n → ℝ) : (TestPoint.minusEps γ t).pointFilter a = 𝓝[<] (t a) := by rfl

/-- Positive infinity test-point `+∞` (`main.tex:221-223`). -/
def TestPoint.posInf {n : ℕ} (γ : RealFormula n := .true) : TestPoint n where
  guard := γ
  pointFilter := fun _ ↦ atTop

@[simp] theorem TestPoint.posInf_guard {n : ℕ} (γ : RealFormula n) :
    (TestPoint.posInf γ).guard = γ := by rfl

@[simp] theorem TestPoint.posInf_pointFilter {n : ℕ} (γ : RealFormula n) (a : Fin n → ℝ) :
    (TestPoint.posInf γ).pointFilter a = atTop := by rfl

/-- Negative infinity test-point `-∞` (`main.tex:221-223`). -/
def TestPoint.negInf {n : ℕ} (γ : RealFormula n := .true) : TestPoint n where
  guard := γ
  pointFilter := fun _ ↦ atBot

@[simp] theorem TestPoint.negInf_guard {n : ℕ} (γ : RealFormula n) :
    (TestPoint.negInf γ).guard = γ := by rfl

@[simp] theorem TestPoint.negInf_pointFilter {n : ℕ} (γ : RealFormula n) (a : Fin n → ℝ) :
    (TestPoint.negInf γ).pointFilter a = atBot := by rfl

/-- **Definition 1 (`defn:virtual-substitution`, `main.tex:232-234`, after Košta 2016 §2.3)**:
A quantifier-free formula `F : RealFormula n` is a valid virtual term substitution `Φ[x // t]`
of a structural test-point `t` for the last variable `x` into `Φ : RealFormula (n + 1)` if for
every parameter tuple `a ∈ ℝⁿ` satisfying `t.guard`, `F` holds at `a` iff `Φ(a, ·)` holds
eventually along `t.pointFilter a` (for an exact root `t = TestPoint.exact γ r`, this reduces
literally to `F.Holds a ↔ Φ.Holds (Fin.snoc a (r a))`). -/
def IsVirtualSubstitution {n : ℕ} (Φ : RealFormula (n + 1)) (t : TestPoint n)
    (F : RealFormula n) : Prop :=
  ∀ a : Fin n → ℝ, t.guard.Holds a → (F.Holds a ↔ ∀ᶠ x in t.pointFilter a, Φ.Holds (Fin.snoc a x))

/-- Characterization of `IsVirtualSubstitution`. -/
theorem isVirtualSubstitution_iff {n : ℕ} (Φ : RealFormula (n + 1)) (t : TestPoint n)
    (F : RealFormula n) :
    IsVirtualSubstitution Φ t F ↔
      ∀ a : Fin n → ℝ, t.guard.Holds a →
        (F.Holds a ↔ ∀ᶠ x in t.pointFilter a, Φ.Holds (Fin.snoc a x)) := by rfl

/-- Specialization of Definition 1 (`defn:virtual-substitution`) to an exact algebraic
test-point `r : (Fin n → ℝ) → ℝ`: under the guard `γ`, `F` holds at `a` iff `Φ(a, r a)` holds. -/
theorem isVirtualSubstitution_exact_iff {n : ℕ} (Φ : RealFormula (n + 1))
    (γ : RealFormula n) (r : (Fin n → ℝ) → ℝ) (F : RealFormula n) :
    IsVirtualSubstitution Φ (TestPoint.exact γ r) F ↔
      ∀ a : Fin n → ℝ, γ.Holds a → (F.Holds a ↔ Φ.Holds (Fin.snoc a (r a))) := by
  simp [IsVirtualSubstitution, TestPoint.exact]

/-! ### Curtains and equational-constraint Lazard projection (`main.tex:299-354`) -/

/-- The equivalence viewing `f ∈ ℝ[x₁, …, xₙ, x_{n+1}]` as a univariate polynomial in the
last variable `x_{n+1}` with coefficients in `ℝ[x₁, …, xₙ]`. -/
noncomputable def lastVarEquiv (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin n) ℝ) :=
  (MvPolynomial.renameEquiv ℝ finSuccEquivLast).trans (MvPolynomial.optionEquivLeft ℝ (Fin n))

/-- Bridge between `lastVarEquiv` and `optionEquivLeft ∘ rename finSuccEquivLast`. -/
theorem lastVarEquiv_eq {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) :
    lastVarEquiv n f =
      MvPolynomial.optionEquivLeft ℝ (Fin n) (MvPolynomial.rename finSuccEquivLast f) :=
  by rfl

/-- Inverse bridge for `(lastVarEquiv n).symm`. -/
theorem lastVarEquiv_symm_eq {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ)) :
    (lastVarEquiv n).symm p =
      MvPolynomial.rename finSuccEquivLast.symm ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm p) :=
  by rfl

/-- `lastVarEquiv` sends a base variable `X i.castSucc` to the constant polynomial `C (X i)`. -/
@[simp] theorem lastVarEquiv_X_castSucc {n : ℕ} (i : Fin n) :
    lastVarEquiv n (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  simp [lastVarEquiv]

/-- `lastVarEquiv` sends the last variable `X (Fin.last n)` to `Polynomial.X`. -/
@[simp] theorem lastVarEquiv_X_last {n : ℕ} :
    lastVarEquiv n (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
  simp [lastVarEquiv]

/-- `lastVarEquiv` sends a scalar `C r` to `Polynomial.C (C r)`. -/
@[simp] theorem lastVarEquiv_C {n : ℕ} (r : ℝ) :
    lastVarEquiv n (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  simp [lastVarEquiv]

/-- Evaluating `lastVarEquiv n f` at base point `α : Fin n → ℝ` and fiber coordinate `β : ℝ`
recovers `MvPolynomial.eval (Fin.snoc α β) f`. -/
theorem eval_map_lastVarEquiv {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (α : Fin n → ℝ) (β : ℝ) :
    ((lastVarEquiv n f).map (MvPolynomial.eval α)).eval β =
      MvPolynomial.eval (Fin.snoc α β) f := by
  simpa [lastVarEquiv] using
    MvPolynomial.polynomial_eval_map_optionEquivLeft_rename_finSuccEquivLast α β f

/-- Embed a base polynomial `g ∈ ℝ[x₁, …, xₙ]` into `ℝ[x₁, …, xₙ, x_{n+1}]` independently of
the last coordinate `x_{n+1}`. -/
noncomputable def liftBasePoly {n : ℕ} (g : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.rename Fin.castSucc g

/-- `liftBasePoly` maps into constant polynomials under `lastVarEquiv`. -/
@[simp] theorem lastVarEquiv_liftBasePoly {n : ℕ} (g : MvPolynomial (Fin n) ℝ) :
    lastVarEquiv n (liftBasePoly g) = Polynomial.C g := by
  induction g using MvPolynomial.induction_on with
  | C r => simp [liftBasePoly, lastVarEquiv]
  | add p q ihp ihq =>
    have hadd : liftBasePoly (p + q) = liftBasePoly p + liftBasePoly q := by
      simp [liftBasePoly]
    rw [hadd, map_add, ihp, ihq, map_add]
  | mul_X p i ih =>
    have hmul : liftBasePoly (p * MvPolynomial.X i) =
        liftBasePoly p * MvPolynomial.X i.castSucc := by
      simp [liftBasePoly]
    rw [hmul, map_mul, ih, lastVarEquiv_X_castSucc, ← map_mul]

/-- Evaluating `liftBasePoly g` at `(α, y)` depends only on `α`. -/
@[simp] theorem eval_liftBasePoly_snoc {n : ℕ} (g : MvPolynomial (Fin n) ℝ)
    (α : Fin n → ℝ) (y : ℝ) :
    MvPolynomial.eval (Fin.snoc α y) (liftBasePoly g) = MvPolynomial.eval α g := by
  simp [liftBasePoly, MvPolynomial.eval_rename, Function.comp_def]

@[simp] theorem liftBasePoly_X {n : ℕ} (i : Fin n) :
    liftBasePoly (MvPolynomial.X i) = MvPolynomial.X i.castSucc := by
  simp [liftBasePoly]

@[simp] theorem liftBasePoly_C {n : ℕ} (r : ℝ) :
    liftBasePoly (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) = MvPolynomial.C r := by
  simp [liftBasePoly]

@[simp] theorem liftBasePoly_one {n : ℕ} :
    liftBasePoly (1 : MvPolynomial (Fin n) ℝ) = 1 := by
  simp [liftBasePoly]

@[simp] theorem liftBasePoly_sub {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    liftBasePoly (p - q) = liftBasePoly p - liftBasePoly q := by
  simp [liftBasePoly]

@[simp] theorem liftBasePoly_mul {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    liftBasePoly (p * q) = liftBasePoly p * liftBasePoly q := by
  simp [liftBasePoly]

/-- Real zero set (hypersurface / variety) `V_f = {x ∈ ℝⁿ | f(x) = 0}` of a polynomial `f`. -/
def zeroSet {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | MvPolynomial.eval x f = 0}

@[simp] theorem mem_zeroSet {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    x ∈ zeroSet f ↔ MvPolynomial.eval x f = 0 := Iff.rfl

/-- **Definition 2 (`main.tex:299-303`, after Nair 2021 Definition 43)**:
A subset (variety) `C ⊆ ℝ^{n+1}` is a *curtain* if whenever `(x, x_{n+1}) ∈ C`, then
`(x, y) ∈ C` for all `y ∈ ℝ`. -/
def IsCurtain {n : ℕ} (C : Set (Fin (n + 1) → ℝ)) : Prop :=
  ∀ (x : Fin n → ℝ) (x_last y : ℝ), Fin.snoc x x_last ∈ C → Fin.snoc x y ∈ C

/-- Characterization of `IsCurtain`. -/
theorem isCurtain_iff {n : ℕ} (C : Set (Fin (n + 1) → ℝ)) :
    IsCurtain C ↔
      ∀ (x : Fin n → ℝ) (x_last y : ℝ), Fin.snoc x x_last ∈ C → Fin.snoc x y ∈ C := Iff.rfl

/-- **Definition 3 (`main.tex:307-312`, after Nair 2021 Definition 44)**:
A polynomial `f ∈ ℝ[x₁, …, x_{n+1}]` (or its variety `V_f`) *has a curtain at* foot
`S ⊆ ℝⁿ` if `f(α, y) = 0` for all `α ∈ S` and all `y ∈ ℝ`. -/
def HasCurtainAt {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∀ α ∈ S, ∀ y : ℝ, MvPolynomial.eval (Fin.snoc α y) f = 0

/-- Characterization of `HasCurtainAt`. -/
theorem hasCurtainAt_iff {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) (S : Set (Fin n → ℝ)) :
    HasCurtainAt f S ↔ ∀ α ∈ S, ∀ y : ℝ, MvPolynomial.eval (Fin.snoc α y) f = 0 := Iff.rfl

/-- **Definition 3 (`main.tex:311`)**: `f` has a *point-curtain* at `α ∈ ℝⁿ` if `f` has a
curtain whose foot is the singleton `{α}`. -/
def HasPointCurtainAt {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) (α : Fin n → ℝ) : Prop :=
  HasCurtainAt f {α}

/-- Characterization of `HasPointCurtainAt`. -/
theorem hasPointCurtainAt_iff {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) (α : Fin n → ℝ) :
    HasPointCurtainAt f α ↔ ∀ y : ℝ, MvPolynomial.eval (Fin.snoc α y) f = 0 := by
  simp [HasPointCurtainAt, HasCurtainAt]

/-- The nullification locus (maximal curtain foot) of `f ∈ ℝ[x₁, …, x_{n+1}]` in `ℝⁿ`: the
set of base points `α` over which `f(α, ·)` vanishes identically. -/
def nullificationLocus {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) : Set (Fin n → ℝ) :=
  {α | ∀ y : ℝ, MvPolynomial.eval (Fin.snoc α y) f = 0}

@[simp] theorem mem_nullificationLocus {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (α : Fin n → ℝ) :
    α ∈ nullificationLocus f ↔ ∀ y : ℝ, MvPolynomial.eval (Fin.snoc α y) f = 0 := Iff.rfl

/-- `f` has an isolated point-curtain at `α` if `α` lies in `nullificationLocus f` and every
connected subset of `nullificationLocus f` containing `α` is contained in `{α}`. -/
def HasIsolatedPointCurtainAt {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (α : Fin n → ℝ) : Prop :=
  HasPointCurtainAt f α ∧
    ∀ S : Set (Fin n → ℝ), IsConnected S → α ∈ S → HasCurtainAt f S → S ⊆ {α}

/-- Characterization of `HasIsolatedPointCurtainAt`. -/
theorem hasIsolatedPointCurtainAt_iff {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (α : Fin n → ℝ) :
    HasIsolatedPointCurtainAt f α ↔
      HasPointCurtainAt f α ∧
        ∀ S : Set (Fin n → ℝ), IsConnected S → α ∈ S → HasCurtainAt f S → S ⊆ {α} := Iff.rfl

/-- All level-`n` curtains of `f` are point-curtains (`main.tex:356`): every connected subset
of `nullificationLocus f` is a subsingleton (no positive-dimensional curtain exists). -/
def OnlyPointCurtains {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) : Prop :=
  ∀ S : Set (Fin n → ℝ), IsConnected S → HasCurtainAt f S → S.Subsingleton

/-- Characterization of `OnlyPointCurtains`. -/
theorem onlyPointCurtains_iff {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) :
    OnlyPointCurtains f ↔
      ∀ S : Set (Fin n → ℝ), IsConnected S → HasCurtainAt f S → S.Subsingleton := Iff.rfl

/-- **Definition 4 (`def:implicit_explicit`, `main.tex:317-319`, cf. Nair 2021 Def. 45)**:
`f` has an *explicit curtain* with foot `S` if `f = g · h` for some `g ∈ ℝ[x₁, …, xₙ]`
whose real zero set `V_g` is nonempty and equals `S`. -/
def IsExplicitCurtain {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (S : Set (Fin n → ℝ)) : Prop :=
  S.Nonempty ∧ ∃ (g : MvPolynomial (Fin n) ℝ) (h : MvPolynomial (Fin (n + 1)) ℝ),
    f = liftBasePoly g * h ∧ zeroSet g = S

/-- Characterization of `IsExplicitCurtain`. -/
theorem isExplicitCurtain_iff {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (S : Set (Fin n → ℝ)) :
    IsExplicitCurtain f S ↔
      S.Nonempty ∧ ∃ (g : MvPolynomial (Fin n) ℝ) (h : MvPolynomial (Fin (n + 1)) ℝ),
        f = liftBasePoly g * h ∧ zeroSet g = S := Iff.rfl

/-- A curtain of `f` with foot `S` *contains an explicit curtain* if there is an explicit
curtain of `f` with nonempty foot `T ⊆ S` (`main.tex:320`). -/
def ContainsExplicitCurtain {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (S : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (Fin n → ℝ), T ⊆ S ∧ IsExplicitCurtain f T

/-- Characterization of `ContainsExplicitCurtain`. -/
theorem containsExplicitCurtain_iff {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (S : Set (Fin n → ℝ)) :
    ContainsExplicitCurtain f S ↔
      ∃ T : Set (Fin n → ℝ), T ⊆ S ∧ IsExplicitCurtain f T := Iff.rfl

/-- **Definition 4 (`def:implicit_explicit`, `main.tex:320`)**: a curtain of `f` with foot `S`
is *implicit* if it is nonempty and does not set-theoretically contain any explicit curtain of
`f`. -/
def IsImplicitCurtain {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (S : Set (Fin n → ℝ)) : Prop :=
  S.Nonempty ∧ HasCurtainAt f S ∧ ¬ ContainsExplicitCurtain f S

/-- Characterization of `IsImplicitCurtain`. -/
theorem isImplicitCurtain_iff {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (S : Set (Fin n → ℝ)) :
    IsImplicitCurtain f S ↔
      S.Nonempty ∧ HasCurtainAt f S ∧ ¬ ContainsExplicitCurtain f S := Iff.rfl

/-- **Definition 4 (`def:implicit_explicit`, `main.tex:320`)**: a curtain of `f` with foot `S`
is *mixed* if it contains an explicit curtain of `f` but is not itself an explicit curtain. -/
def IsMixedCurtain {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (S : Set (Fin n → ℝ)) : Prop :=
  HasCurtainAt f S ∧ ContainsExplicitCurtain f S ∧ ¬ IsExplicitCurtain f S

/-- Characterization of `IsMixedCurtain`. -/
theorem isMixedCurtain_iff {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (S : Set (Fin n → ℝ)) :
    IsMixedCurtain f S ↔
      HasCurtainAt f S ∧ ContainsExplicitCurtain f S ∧ ¬ IsExplicitCurtain f S := Iff.rfl

/-- Canonical `NormalizedGCDMonoid` structure on `MvPolynomial (Fin n) ℝ` obtained from its
unique factorization monoid structure, used to evaluate `Finset.lazardProjection` without
requiring an uninferred `[NormalizedGCDMonoid]` typeclass binder at call sites. -/
@[instance_reducible]
noncomputable def mvPolyNormalizedGCDMonoid (n : ℕ) :
    NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := by
  classical
  exact @UniqueFactorizationMonoid.toNormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) _ _
    UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid

/-- The Lazard projection `Finset.lazardProjection` specialized to `MvPolynomial (Fin n) ℝ`
via `mvPolyNormalizedGCDMonoid n`. Note that `leadingCoeff`, `trailingCoeff`, `discr`, and
`resultant` are independent of the `NormalizedGCDMonoid` choice, while `content` is unique up to
nonzero real scalar units (hence has identical Lazard valuation under any choice). -/
noncomputable def lazardProjectionMv {n : ℕ}
    (F B : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) :
    Finset (MvPolynomial (Fin n) ℝ) :=
  @Finset.lazardProjection _ _ (mvPolyNormalizedGCDMonoid n) F B

/-- `lazardProjectionMv` agrees with `Finset.lazardProjection` under
`mvPolyNormalizedGCDMonoid n`. -/
theorem mem_lazardProjectionMv {n : ℕ}
    {F B : Finset (Polynomial (MvPolynomial (Fin n) ℝ))} {q : MvPolynomial (Fin n) ℝ} :
    q ∈ lazardProjectionMv F B ↔
      q ∈ @Finset.lazardProjection _ _ (mvPolyNormalizedGCDMonoid n) F B := Iff.rfl

/-- **Single-equational-constraint Lazard projection** `P_L^{{f}}` (`thm:point-curtains`,
`main.tex:353`): for a univariate-in-`x_{n+1}` equational constraint `f`, an irreducible basis
`E` of `{f}`, and a finite problem polynomial family `A`, the union of the Lazard projection
`P_L({f}, E)` with all resultants `res_{x_{n+1}}(e, g)` for `e ∈ E` and `g ∈ A`.
When `f` is irreducible with `E = {f}`, this is literally
`P_L({f}) ∪ {res_{x_{n+1}}(f, g) | g ∈ A}`. -/
noncomputable def ecLazardProjection {n : ℕ}
    (f : Polynomial (MvPolynomial (Fin n) ℝ))
    (E A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) :
    Finset (MvPolynomial (Fin n) ℝ) := by
  classical
  exact lazardProjectionMv {f} E ∪ (E ×ˢ A).image (fun p ↦ p.1.resultant p.2)

/-- Membership characterization of `ecLazardProjection`. -/
theorem mem_ecLazardProjection {n : ℕ}
    {f : Polynomial (MvPolynomial (Fin n) ℝ)}
    {E A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    {q : MvPolynomial (Fin n) ℝ} :
    q ∈ ecLazardProjection f E A ↔
      q ∈ lazardProjectionMv {f} E ∨
        ∃ e ∈ E, ∃ g ∈ A, e.resultant g = q := by
  classical
  simp only [ecLazardProjection, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro (h | ⟨e, g, ⟨he, hg⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, g, hg, rfl⟩
  · rintro (h | ⟨e, he, g, hg, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, g, ⟨he, hg⟩, rfl⟩

/-- `P_L({f}, E)` is a subset of `ecLazardProjection f E A`. -/
theorem lazardProjection_subset_ecLazardProjection {n : ℕ}
    (f : Polynomial (MvPolynomial (Fin n) ℝ))
    (E A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) :
    lazardProjectionMv {f} E ⊆ ecLazardProjection f E A := by
  intro q hq
  exact mem_ecLazardProjection.mpr (Or.inl hq)

/-- Every resultant `res(e, g)` with `e ∈ E` and `g ∈ A` belongs to `ecLazardProjection f E A`. -/
theorem resultant_mem_ecLazardProjection {n : ℕ}
    {f : Polynomial (MvPolynomial (Fin n) ℝ)}
    {E A : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    {e g : Polynomial (MvPolynomial (Fin n) ℝ)} (he : e ∈ E) (hg : g ∈ A) :
    e.resultant g ∈ ecLazardProjection f E A :=
  mem_ecLazardProjection.mpr (Or.inr ⟨e, he, g, hg, rfl⟩)

/-- A CAD `𝒞` of `ℝⁿ` is *truth-invariant* for a predicate `P` if every cell `E ∈ 𝒞` is either
contained in `{x | P x}` or disjoint from `{x | P x}`. -/
def TruthInvariantOn {n : ℕ} (P : (Fin n → ℝ) → Prop) (E : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, (P x ↔ P y)

/-- Characterization of `TruthInvariantOn`. -/
theorem truthInvariantOn_iff {n : ℕ} (P : (Fin n → ℝ) → Prop) (E : Set (Fin n → ℝ)) :
    TruthInvariantOn P E ↔ ∀ x ∈ E, ∀ y ∈ E, (P x ↔ P y) := Iff.rfl

/-- Applying `TruthInvariantOn` to two points of the cell. -/
theorem TruthInvariantOn.iff_of_mem {n : ℕ} {P : (Fin n → ℝ) → Prop} {E : Set (Fin n → ℝ)}
    (h : TruthInvariantOn P E) {x y : Fin n → ℝ} (hx : x ∈ E) (hy : y ∈ E) :
    P x ↔ P y := h x hx y hy

/-- A sign-invariant cell for all polynomials in a formula `φ` is truth-invariant for `φ`. -/
theorem truthInvariantOn_of_signInvariant_polys {n : ℕ} (φ : RealFormula n)
    {E : Set (Fin n → ℝ)}
    (hsign : ∀ p ∈ φ.polys, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x p) E) :
    TruthInvariantOn φ.Holds E := by
  induction φ with
  | true => intro _ _ _ _; rfl
  | false => intro _ _ _ _; rfl
  | atom p ρ =>
    intro x hx y hy
    have h := (TauCeti.signInvariant_def.mp (hsign p (by simp))) x hx y hy
    exact ρ.holds_iff_of_sign_eq h
  | not f ih =>
    intro x hx y hy
    exact not_congr (ih hsign x hx y hy)
  | and f g ihf ihg =>
    intro x hx y hy
    refine and_congr ?_ ?_
    · exact ihf (fun p hp ↦ hsign p ((RealFormula.mem_polys_and f g p).mpr (Or.inl hp))) x hx y hy
    · exact ihg (fun p hp ↦ hsign p ((RealFormula.mem_polys_and f g p).mpr (Or.inr hp))) x hx y hy
  | or f g ihf ihg =>
    intro x hx y hy
    refine or_congr ?_ ?_
    · exact ihf (fun p hp ↦ hsign p ((RealFormula.mem_polys_or f g p).mpr (Or.inl hp))) x hx y hy
    · exact ihg (fun p hp ↦ hsign p ((RealFormula.mem_polys_or f g p).mpr (Or.inr hp))) x hx y hy

end Papers.arxiv_2302_06814
