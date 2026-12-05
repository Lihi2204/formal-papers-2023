module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali K. Uncu, James H. Davenport, Matthew
   England, "SMT-Solving Induction Proofs of Inequalities", arXiv:2307.16761,
   https://arxiv.org/abs/2307.16761. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.RealArithmetic.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.SignInvariant
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# QF_NRA Polynomial Constraints and CAD Sample-Point Semantics

Formalizes Section 1.1 (`eq:exists_statement`, `main.tex:108-125`) of Uncu, Davenport, and England,
*"SMT-Solving Induction Proofs of Inequalities"* (`arXiv:2307.16761`).

## Main definitions

* `Papers.arxiv_2307_16761.ComparisonOp`: the six real comparison relations
  `{>, <, ≥, ≤, =, ≠}` used in `QF_NRA` atoms.
* `Papers.arxiv_2307_16761.PolyAtom`: a polynomial comparison atom `p(x) σ 0` with
  `p ∈ R[x₁, ..., xₖ]`.
* `Papers.arxiv_2307_16761.PolySystem.solutionSet` and
  `Papers.arxiv_2307_16761.PolySystem.Satisfiable`: real solution sets and existential
  satisfiability of conjunctive `QF_NRA` queries (`eq:exists_statement`).
* `Papers.arxiv_2307_16761.ComparisonOp.toFormula` and
  `Papers.arxiv_2307_16761.conjFormula`: faithful translation into
  `Cslib.Logic.RealArithmetic.Formula`.

## Main results

* `Papers.arxiv_2307_16761.PolySystem.isSemialgebraic_solutionSet`: every conjunctive `QF_NRA`
  system defines a semialgebraic subset of `ℝᵏ`.
* `Papers.arxiv_2307_16761.PolySystem.cad_cell_subset_or_disjoint_polySystem`: every cell of a
  sign-invariant cylindrical algebraic decomposition lies inside or outside the solution set
  (`main.tex:120`).
* `Papers.arxiv_2307_16761.PolySystem.exists_finite_cad_sample_satisfiable_iff`: satisfiability
  of a `QF_NRA` conjunction reduces to checking finitely many CAD cell sample points
  (`main.tex:120`).
-/

public section

namespace Papers.arxiv_2307_16761

open Set MvPolynomial

/-- The six comparison relations `σ ∈ {>, <, ≥, ≤, =, ≠}` appearing in `QF_NRA` atoms
(`main.tex:110`). -/
inductive ComparisonOp where
  | gt
  | lt
  | ge
  | le
  | eq
  | ne
  deriving DecidableEq, Repr

namespace ComparisonOp

/-- Interpret a comparison relation `σ` between two elements of an ordered type. -/
def eval {R : Type*} [LT R] [LE R] : ComparisonOp → R → R → Prop
  | .gt, a, b => a > b
  | .lt, a, b => a < b
  | .ge, a, b => a ≥ b
  | .le, a, b => a ≤ b
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b

@[simp] theorem eval_gt {R : Type*} [LT R] [LE R] (a b : R) :
    eval .gt a b ↔ a > b := Iff.rfl

@[simp] theorem eval_lt {R : Type*} [LT R] [LE R] (a b : R) :
    eval .lt a b ↔ a < b := Iff.rfl

@[simp] theorem eval_ge {R : Type*} [LT R] [LE R] (a b : R) :
    eval .ge a b ↔ a ≥ b := Iff.rfl

@[simp] theorem eval_le {R : Type*} [LT R] [LE R] (a b : R) :
    eval .le a b ↔ a ≤ b := Iff.rfl

@[simp] theorem eval_eq {R : Type*} [LT R] [LE R] (a b : R) :
    eval .eq a b ↔ a = b := Iff.rfl

@[simp] theorem eval_ne {R : Type*} [LT R] [LE R] (a b : R) :
    eval .ne a b ↔ a ≠ b := Iff.rfl

/-- Reversing the arguments of a comparison relation (`a σ b` vs `b σ' a`). -/
def flip : ComparisonOp → ComparisonOp
  | .gt => .lt
  | .lt => .gt
  | .ge => .le
  | .le => .ge
  | .eq => .eq
  | .ne => .ne

@[simp] theorem flip_gt : flip .gt = .lt := by rfl
@[simp] theorem flip_lt : flip .lt = .gt := by rfl
@[simp] theorem flip_ge : flip .ge = .le := by rfl
@[simp] theorem flip_le : flip .le = .ge := by rfl
@[simp] theorem flip_eq : flip .eq = .eq := by rfl
@[simp] theorem flip_ne : flip .ne = .ne := by rfl

@[simp] theorem flip_flip (σ : ComparisonOp) : σ.flip.flip = σ := by
  cases σ <;> rfl

/-- Evaluating a flipped comparison reverses the order of operands. -/
theorem eval_flip_iff {R : Type*} [LT R] [LE R] (σ : ComparisonOp) (a b : R) :
    σ.flip.eval a b ↔ σ.eval b a := by
  cases σ <;> simp [eval, flip, eq_comm]

/-- Whether a comparison relation `σ` is an equality or disequality (`=`, `≠`). -/
def isEqOrNe : ComparisonOp → Prop
  | .eq => True
  | .ne => True
  | _ => False

/-- Characterization of `ComparisonOp.isEqOrNe`. -/
theorem isEqOrNe_iff (σ : ComparisonOp) : σ.isEqOrNe ↔ σ = .eq ∨ σ = .ne := by
  cases σ <;> simp [isEqOrNe]

/-- Predicate on `SignType` characterizing `a σ 0` purely in terms of `SignType.sign a`. -/
def holdsSign : ComparisonOp → SignType → Prop
  | .gt, s => s = SignType.pos
  | .lt, s => s = SignType.neg
  | .ge, s => s ≠ SignType.neg
  | .le, s => s ≠ SignType.pos
  | .eq, s => s = SignType.zero
  | .ne, s => s ≠ SignType.zero

/-- Any comparison `a σ 0` in a linearly ordered type with zero is completely determined by
`SignType.sign a`. -/
theorem eval_zero_iff_holdsSign {R : Type*} [Zero R] [LinearOrder R]
    (σ : ComparisonOp) (a : R) :
    σ.eval a 0 ↔ σ.holdsSign (SignType.sign a) := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · have hs : SignType.sign a = SignType.neg := sign_neg h
    rw [hs]
    cases σ <;> simp [eval, holdsSign, h, h.le, h.ne, not_lt.mpr h.le, not_le.mpr h]
  · have hs : SignType.sign (0 : R) = SignType.zero := sign_zero
    rw [hs]
    cases σ <;> simp [eval, holdsSign]
  · have hs : SignType.sign a = SignType.pos := sign_pos h
    rw [hs]
    cases σ <;> simp [eval, holdsSign, h, h.le, h.ne', not_lt.mpr h.le, not_le.mpr h]

/-- Translating `a σ b` to `(a - b) σ 0` in a strictly ordered additive group. -/
theorem eval_iff_sub_zero {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (σ : ComparisonOp) (a b : R) :
    σ.eval a b ↔ σ.eval (a - b) 0 := by
  cases σ with
  | gt => simp only [eval_gt, gt_iff_lt, sub_pos]
  | lt => simp only [eval_lt, sub_neg]
  | ge => simp only [eval_ge, ge_iff_le, sub_nonneg]
  | le => simp only [eval_le, sub_nonpos]
  | eq => simp only [eval_eq, sub_eq_zero]
  | ne => simp only [eval_ne, ne_eq, sub_eq_zero]

/-- Multiplying a comparison against zero by a strictly positive scalar preserves truth. -/
theorem eval_mul_pos_iff {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (σ : ComparisonOp) {a c : R} (hc : 0 < c) :
    σ.eval (a * c) 0 ↔ σ.eval a 0 := by
  cases σ with
  | gt => simp only [eval_gt, gt_iff_lt, mul_pos_iff_of_pos_right hc]
  | lt => simp only [eval_lt, mul_neg_iff, hc.not_gt, hc, and_true, and_false, false_or]
  | ge => simp only [eval_ge, ge_iff_le, mul_nonneg_iff_of_pos_right hc]
  | le => simp only [eval_le, mul_nonpos_iff, hc.le, hc.not_ge, and_true, and_false, false_or]
  | eq => simp only [eval_eq, mul_eq_zero, hc.ne', or_false]
  | ne => simp only [eval_ne, ne_eq, mul_eq_zero, hc.ne', or_false]

/-- Multiplying a comparison against zero by a strictly negative scalar reverses the comparison
direction (`a * c σ 0 ↔ 0 σ a`). -/
theorem eval_mul_neg_iff {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (σ : ComparisonOp) {a c : R} (hc : c < 0) :
    σ.eval (a * c) 0 ↔ σ.eval 0 a := by
  have hneg : 0 < -c := neg_pos.mpr hc
  cases σ with
  | gt =>
    simp only [eval_gt, gt_iff_lt]
    constructor
    · intro h
      have : 0 < (-a) * (-c) := by simpa only [neg_mul_neg] using h
      exact neg_pos.mp ((mul_pos_iff_of_pos_right hneg).mp this)
    · intro h
      have : 0 < (-a) * (-c) := mul_pos (neg_pos.mpr h) hneg
      simpa only [neg_mul_neg] using this
  | lt =>
    simp only [eval_lt]
    constructor
    · intro h
      have : 0 < a * (-c) := by linarith
      exact (mul_pos_iff_of_pos_right hneg).mp this
    · intro h
      nlinarith
  | ge =>
    simp only [eval_ge, ge_iff_le]
    constructor
    · intro h
      have : 0 ≤ (-a) * (-c) := by simpa only [neg_mul_neg] using h
      exact neg_nonneg.mp ((mul_nonneg_iff_of_pos_right hneg).mp this)
    · intro h
      have : 0 ≤ (-a) * (-c) := mul_nonneg (neg_nonneg.mpr h) hneg.le
      simpa only [neg_mul_neg] using this
  | le =>
    simp only [eval_le]
    constructor
    · intro h
      have : 0 ≤ a * (-c) := by linarith
      exact (mul_nonneg_iff_of_pos_right hneg).mp this
    · intro h
      nlinarith
  | eq => simp only [eval_eq, mul_eq_zero, hc.ne, or_false, eq_comm]
  | ne => simp only [eval_ne, ne_eq, mul_eq_zero, hc.ne, or_false, eq_comm]

/-- Encode a `ComparisonOp` on a `Cslib.Logic.RealArithmetic.Term` into a
`Cslib.Logic.RealArithmetic.Formula`. -/
def toFormula {k : ℕ} (σ : ComparisonOp) (t : Cslib.Logic.RealArithmetic.Term k) :
    Cslib.Logic.RealArithmetic.Formula k :=
  match σ with
  | .gt => .not (.or (.ltZero t) (.eqZero t))
  | .lt => .ltZero t
  | .ge => .not (.ltZero t)
  | .le => .or (.ltZero t) (.eqZero t)
  | .eq => .eqZero t
  | .ne => .not (.eqZero t)

/-- The `Cslib.Logic.RealArithmetic.Formula` encoding of `t σ 0` has the exact real solution set
`{x | σ.eval (t.eval x) 0}`. -/
theorem solutionSet_toFormula {k : ℕ} (σ : ComparisonOp)
    (t : Cslib.Logic.RealArithmetic.Term k) :
    (σ.toFormula t).solutionSet = {x | σ.eval (t.eval x) 0} := by
  ext x
  cases σ with
  | gt =>
    simp only [toFormula, Cslib.Logic.RealArithmetic.Formula.solutionSet, mem_compl_iff,
      mem_union, mem_ofPred_eq, eval_gt, gt_iff_lt, not_or, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
  | lt =>
    simp only [toFormula, Cslib.Logic.RealArithmetic.Formula.solutionSet, mem_ofPred_eq, eval_lt]
  | ge =>
    simp only [toFormula, Cslib.Logic.RealArithmetic.Formula.solutionSet, mem_compl_iff,
      mem_ofPred_eq, eval_ge, not_lt]
  | le =>
    simp only [toFormula, Cslib.Logic.RealArithmetic.Formula.solutionSet, mem_union,
      mem_ofPred_eq, eval_le, le_iff_lt_or_eq]
  | eq =>
    simp only [toFormula, Cslib.Logic.RealArithmetic.Formula.solutionSet, mem_ofPred_eq, eval_eq]
  | ne =>
    simp only [toFormula, Cslib.Logic.RealArithmetic.Formula.solutionSet, mem_compl_iff,
      mem_ofPred_eq, eval_ne]

end ComparisonOp

/-- Finite conjunction of `Cslib.Logic.RealArithmetic.Formula` formulas (`eq:exists_statement`). -/
def conjFormula {k : ℕ} :
    List (Cslib.Logic.RealArithmetic.Formula k) → Cslib.Logic.RealArithmetic.Formula k
  | [] => .not .false
  | f :: fs => .and f (conjFormula fs)

/-- A point satisfies `conjFormula fs` iff it satisfies every formula in `fs`. -/
theorem solutionSet_conjFormula {k : ℕ} (fs : List (Cslib.Logic.RealArithmetic.Formula k)) :
    (conjFormula fs).solutionSet = {x | ∀ f ∈ fs, x ∈ f.solutionSet} := by
  induction fs with
  | nil =>
    ext x
    simp [conjFormula, Cslib.Logic.RealArithmetic.Formula.solutionSet]
  | cons f fs ih =>
    ext x
    simp only [conjFormula, Cslib.Logic.RealArithmetic.Formula.solutionSet, mem_inter_iff, ih,
      mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]

/-- A `QF_NRA` polynomial comparison atom `p(x₁, ..., xₖ) σ 0` (`main.tex:110`). -/
@[ext]
structure PolyAtom (k : ℕ) (R : Type*) [CommSemiring R] where
  /-- The polynomial `p(x₁, ..., xₖ) ∈ R[x₁, ..., xₖ]`. -/
  poly : MvPolynomial (Fin k) R
  /-- The comparison relation `σ ∈ {>, <, ≥, ≤, =, ≠}`. -/
  op : ComparisonOp

namespace PolyAtom

/-- Evaluate a polynomial atom `p σ 0` over an ordered coefficient ring `K`. -/
def holds {k : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (a : PolyAtom k K) (x : Fin k → K) : Prop :=
  a.op.eval (MvPolynomial.eval x a.poly) 0

/-- Characterization of `PolyAtom.holds`. -/
theorem holds_iff {k : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (a : PolyAtom k K) (x : Fin k → K) :
    a.holds x ↔ a.op.eval (MvPolynomial.eval x a.poly) 0 := Iff.rfl

@[simp] theorem holds_mk {k : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (p : MvPolynomial (Fin k) K) (σ : ComparisonOp) (x : Fin k → K) :
    (PolyAtom.mk p σ).holds x ↔ σ.eval (MvPolynomial.eval x p) 0 := Iff.rfl

/-- Embed a rational polynomial atom into a real polynomial atom via `ℚ →+* ℝ`. -/
noncomputable def toRealAtom {k : ℕ} (a : PolyAtom k ℚ) : PolyAtom k ℝ where
  poly := MvPolynomial.map (Rat.castHom ℝ) a.poly
  op := a.op

/-- Evaluate a rational `QF_NRA` atom (`p ∈ ℚ[x₁, ..., xₖ]`, `main.tex:110`) at `x ∈ ℝᵏ`. -/
def holdsReal {k : ℕ} (a : PolyAtom k ℚ) (x : Fin k → ℝ) : Prop :=
  a.op.eval (MvPolynomial.eval₂ (Rat.castHom ℝ) x a.poly) 0

/-- Real evaluation of a rational atom coincides with evaluation of its embedded real atom. -/
theorem holdsReal_iff_toRealAtom {k : ℕ} (a : PolyAtom k ℚ) (x : Fin k → ℝ) :
    a.holdsReal x ↔ a.toRealAtom.holds x := by
  simp only [holdsReal, holds, toRealAtom, MvPolynomial.eval_map]

/-- The real solution set `{x ∈ ℝᵏ | p(x) σ 0}` of a real polynomial atom is semialgebraic. -/
theorem isSemialgebraic_setOf_holds {k : ℕ} (a : PolyAtom k ℝ) :
    TauCeti.IsSemialgebraic {x : Fin k → ℝ | a.holds x} := by
  have h : {x : Fin k → ℝ | a.holds x} =
      {x : Fin k → ℝ |
        (fun s : Unit → SignType ↦ a.op.holdsSign (s ()))
          (fun _ : Unit ↦ SignType.sign (MvPolynomial.eval x a.poly))} := by
    ext x
    exact a.op.eval_zero_iff_holdsSign (MvPolynomial.eval x a.poly)
  rw [h]
  exact TauCeti.isSemialgebraic_setOf_sign_eval (fun _ : Unit ↦ a.poly)
    (fun s : Unit → SignType ↦ a.op.holdsSign (s ()))

end PolyAtom

namespace PolySystem

/-- The solution set in `ℝᵏ` of a conjunctive `QF_NRA` polynomial system
`p₁(x) σ₁ 0 ∧ ... ∧ pₙ(x) σₙ 0` (`eq:exists_statement`, `main.tex:113-116`). -/
def solutionSet {k n : ℕ} (S : Fin n → PolyAtom k ℝ) : Set (Fin k → ℝ) :=
  {x | ∀ i, (S i).holds x}

/-- Membership in `PolySystem.solutionSet`. -/
theorem mem_solutionSet_iff {k n : ℕ} (S : Fin n → PolyAtom k ℝ) (x : Fin k → ℝ) :
    x ∈ solutionSet S ↔ ∀ i, (S i).holds x := Iff.rfl

/-- Existential satisfiability of a conjunctive real `QF_NRA` system (`eq:exists_statement`). -/
def Satisfiable {k n : ℕ} (S : Fin n → PolyAtom k ℝ) : Prop :=
  (solutionSet S).Nonempty

/-- Characterization of `PolySystem.Satisfiable`. -/
theorem satisfiable_iff {k n : ℕ} (S : Fin n → PolyAtom k ℝ) :
    Satisfiable S ↔ (solutionSet S).Nonempty := Iff.rfl

/-- The solution set in `ℝᵏ` of a conjunctive rational `QF_NRA` system
(`pᵢ ∈ ℚ[x₁, ..., xₖ]`, `main.tex:110-116`). -/
def solutionSetRat {k n : ℕ} (S : Fin n → PolyAtom k ℚ) : Set (Fin k → ℝ) :=
  {x | ∀ i, (S i).holdsReal x}

/-- Existential satisfiability in `ℝᵏ` of a conjunctive rational `QF_NRA` system
(`eq:exists_statement`, `main.tex:113-116`). -/
def SatisfiableRat {k n : ℕ} (S : Fin n → PolyAtom k ℚ) : Prop :=
  (solutionSetRat S).Nonempty

/-- A rational `QF_NRA` system has the same solution set as its real-embedded system. -/
theorem solutionSetRat_eq_solutionSet {k n : ℕ} (S : Fin n → PolyAtom k ℚ) :
    solutionSetRat S = solutionSet (fun i ↦ (S i).toRealAtom) := by
  ext x
  simp only [solutionSetRat, solutionSet, mem_ofPred_eq, PolyAtom.holdsReal_iff_toRealAtom]

/-- Satisfiability of a rational `QF_NRA` system coincides with satisfiability of its real
embedding. -/
theorem satisfiableRat_iff_satisfiable {k n : ℕ} (S : Fin n → PolyAtom k ℚ) :
    SatisfiableRat S ↔ Satisfiable (fun i ↦ (S i).toRealAtom) := by
  simp only [SatisfiableRat, Satisfiable, solutionSetRat_eq_solutionSet]

/-- Every conjunctive `QF_NRA` system defines a semialgebraic subset of `ℝᵏ`. -/
theorem isSemialgebraic_solutionSet {k n : ℕ} (S : Fin n → PolyAtom k ℝ) :
    TauCeti.IsSemialgebraic (solutionSet S) := by
  have h : solutionSet S = ⋂ i : Fin n, {x : Fin k → ℝ | (S i).holds x} := by
    ext x
    simp [solutionSet]
  rw [h]
  exact TauCeti.IsSemialgebraic.iInter fun i ↦ (S i).isSemialgebraic_setOf_holds

/-- Every rational `QF_NRA` system defines a semialgebraic subset of `ℝᵏ`. -/
theorem isSemialgebraic_solutionSetRat {k n : ℕ} (S : Fin n → PolyAtom k ℚ) :
    TauCeti.IsSemialgebraic (solutionSetRat S) := by
  rw [solutionSetRat_eq_solutionSet]
  exact isSemialgebraic_solutionSet _

/-- **CAD cell invariance for `QF_NRA` systems** (`main.tex:120`): given any cylindrical algebraic
decomposition `𝒞` of `ℝᵏ` sign-invariant for the polynomials `(S i).poly` of a conjunctive
`QF_NRA` system `S`, every cell `E ∈ 𝒞` is either entirely contained in or disjoint from
`solutionSet S`, and `solutionSet S` is the union of the cells it contains. -/
theorem cad_cell_subset_or_disjoint_polySystem {k n : ℕ} (S : Fin n → PolyAtom k ℝ)
    {𝒞 : Set (Set (Fin k → ℝ))} (h𝒞 : TauCeti.IsCAD k 𝒞)
    (hsign : ∀ i : Fin n, ∀ E ∈ 𝒞,
      TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x (S i).poly) E) :
    (∀ E ∈ 𝒞, E ⊆ solutionSet S ∨ Disjoint E (solutionSet S)) ∧
      ⋃₀ {E ∈ 𝒞 | E ⊆ solutionSet S} = solutionSet S := by
  have hsol : solutionSet S =
      {x : Fin k → ℝ |
        (fun s : Fin n → SignType ↦ ∀ i, (S i).op.holdsSign (s i))
          (fun i ↦ SignType.sign (MvPolynomial.eval x (S i).poly))} := by
    ext x
    simp only [solutionSet, mem_ofPred_eq, PolyAtom.holds, ComparisonOp.eval_zero_iff_holdsSign]
  have hdisj : ∀ E ∈ 𝒞, E ⊆ solutionSet S ∨ Disjoint E (solutionSet S) := by
    intro E hE
    rw [hsol]
    exact TauCeti.subset_or_disjoint_setOf_sign (fun i ↦ hsign i E hE)
      (fun s : Fin n → SignType ↦ ∀ i, (S i).op.holdsSign (s i))
  exact ⟨hdisj, h𝒞.sUnion_sep_subset hdisj⟩

/-- **CAD finite sample-point completeness for `QF_NRA` satisfiability** (`main.tex:120`):
given any CAD `𝒞` of `ℝᵏ` sign-invariant for the polynomials of `S`, there exists a finite set
`T ⊆ ℝᵏ` containing one sample point per cell of `𝒞` such that `S` is satisfiable in `ℝᵏ` iff
some sample point in `T` satisfies `S`. -/
theorem exists_finite_cad_sample_satisfiable_iff {k n : ℕ} (S : Fin n → PolyAtom k ℝ)
    {𝒞 : Set (Set (Fin k → ℝ))} (h𝒞 : TauCeti.IsCAD k 𝒞)
    (hsign : ∀ i : Fin n, ∀ E ∈ 𝒞,
      TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x (S i).poly) E) :
    ∃ T : Set (Fin k → ℝ), T.Finite ∧
      (∀ E ∈ 𝒞, ∃ x, E ∩ T = {x}) ∧
      (Satisfiable S ↔ ∃ x ∈ T, x ∈ solutionSet S) := by
  obtain ⟨T, hTfin, hTcell, hTimg⟩ := h𝒞.exists_finite_image_sign_eval_eq hsign
  refine ⟨T, hTfin, hTcell, ⟨?_, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩⟩
  rintro ⟨y, hy⟩
  have hmem : (fun i ↦ SignType.sign (MvPolynomial.eval y (S i).poly)) ∈
      (fun x i ↦ SignType.sign (MvPolynomial.eval x (S i).poly)) '' T := by
    rw [hTimg]
    exact ⟨y, rfl⟩
  obtain ⟨x, hxT, hxeq⟩ := hmem
  refine ⟨x, hxT, fun i ↦ ?_⟩
  have hi : SignType.sign (MvPolynomial.eval x (S i).poly) =
      SignType.sign (MvPolynomial.eval y (S i).poly) := congr_fun hxeq i
  have hyi : (S i).holds y := hy i
  rw [PolyAtom.holds, ComparisonOp.eval_zero_iff_holdsSign] at hyi ⊢
  rwa [hi]

/-- **CAD finite sample-point completeness for rational `QF_NRA` systems**
(`eq:exists_statement`, `main.tex:110-120`). -/
theorem exists_finite_cad_sample_satisfiableRat_iff {k n : ℕ} (S : Fin n → PolyAtom k ℚ)
    {𝒞 : Set (Set (Fin k → ℝ))} (h𝒞 : TauCeti.IsCAD k 𝒞)
    (hsign : ∀ i : Fin n, ∀ E ∈ 𝒞,
      TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x (S i).toRealAtom.poly) E) :
    ∃ T : Set (Fin k → ℝ), T.Finite ∧
      (∀ E ∈ 𝒞, ∃ x, E ∩ T = {x}) ∧
      (SatisfiableRat S ↔ ∃ x ∈ T, x ∈ solutionSetRat S) := by
  rw [satisfiableRat_iff_satisfiable, solutionSetRat_eq_solutionSet]
  exact exists_finite_cad_sample_satisfiable_iff (fun i ↦ (S i).toRealAtom) h𝒞 hsign

/-- Non-degenerate witness: the nonlinear rational `QF_NRA` system
`x₀² + x₁² - 5 = 0 ∧ x₀ - x₁ > 0` is satisfiable at `(2, 1)`. -/
theorem witness_nonlinear_qfnra_satisfiable :
    let S : Fin 2 → PolyAtom 2 ℚ :=
      ![⟨X 0 ^ 2 + X 1 ^ 2 - C 5, .eq⟩, ⟨X 0 - X 1, .gt⟩]
    PolySystem.SatisfiableRat S := by
  refine ⟨![2, 1], fun i ↦ ?_⟩
  fin_cases i
  · simp [PolyAtom.holdsReal]
    norm_num
  · simp [PolyAtom.holdsReal]

/-- Non-degenerate CAD witness (`main.tex:120`): the 5-cell cylindrical algebraic decomposition
`(-∞, -1), {-1}, (-1, 1), {1}, (1, ∞)` of `ℝ¹` is a genuine `TauCeti.IsCAD` that is
sign-invariant for the nonlinear quadratic `QF_NRA` system `x₀² - 1 < 0` (witnessing joint
non-vacuity of `cad_cell_subset_or_disjoint_polySystem` and
`exists_finite_cad_sample_satisfiable_iff`). -/
theorem witness_quadratic_cad_signInvariant :
    let S : Fin 1 → PolyAtom 1 ℝ := ![⟨X 0 ^ 2 - 1, .lt⟩]
    ∃ 𝒞 : Set (Set (Fin 1 → ℝ)), TauCeti.IsCAD 1 𝒞 ∧
      (∀ i : Fin 1, ∀ E ∈ 𝒞,
        TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x (S i).poly) E) ∧
      Satisfiable S := by
  let c : Fin 2 → ℝ := ![-1, 1]
  have hc : StrictMono c := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [c] at hab ⊢
  let θ : Fin 2 → ↑(univ : Set (Fin 0 → ℝ)) → ℝ := fun i _ ↦ c i
  let 𝒞 := TauCeti.stackCells (univ : Set (Fin 0 → ℝ)) θ
  refine ⟨𝒞, TauCeti.isCAD_stackCells_const hc, ?_, ⟨![0], fun i ↦ ?_⟩⟩
  · intro i E hE
    rw [Fin.eq_zero i, TauCeti.signInvariant_def]
    have hθmono : ∀ u : ↑(univ : Set (Fin 0 → ℝ)), Monotone fun k ↦ θ k u :=
      fun _ ↦ hc.monotone
    rcases (TauCeti.mem_stackCells (C := (univ : Set (Fin 0 → ℝ))) (θ := θ)).mp hE with
      ⟨idx, rfl⟩ | ⟨j, rfl⟩
    · intro x hx y hy
      rw [TauCeti.mem_image_cylinder] at hx hy
      have hx0 : x 0 = c idx := (TauCeti.mem_sectionSet.mp hx.2).symm
      have hy0 : y 0 = c idx := (TauCeti.mem_sectionSet.mp hy.2).symm
      fin_cases idx <;> simp [c] at hx0 hy0 <;> simp [hx0, hy0]
    · intro x hx y hy
      rw [TauCeti.mem_image_cylinder] at hx hy
      have hx' := (TauCeti.mem_sectorSet_iff_of_monotone hθmono).mp hx.2
      have hy' := (TauCeti.mem_sectorSet_iff_of_monotone hθmono).mp hy.2
      fin_cases j
      · have hxl : x 0 < -1 := by simpa [θ, c] using hx'.2 0 rfl
        have hyl : y 0 < -1 := by simpa [θ, c] using hy'.2 0 rfl
        have hxp : 0 < x 0 ^ 2 - 1 := by nlinarith
        have hyp : 0 < y 0 ^ 2 - 1 := by nlinarith
        simp [sign_pos hxp, sign_pos hyp]
      · have hx1 : -1 < x 0 := by simpa [θ, c] using hx'.1 0 rfl
        have hx2 : x 0 < 1 := by simpa [θ, c] using hx'.2 1 rfl
        have hy1 : -1 < y 0 := by simpa [θ, c] using hy'.1 0 rfl
        have hy2 : y 0 < 1 := by simpa [θ, c] using hy'.2 1 rfl
        have hxn : x 0 ^ 2 - 1 < 0 := by nlinarith
        have hyn : y 0 ^ 2 - 1 < 0 := by nlinarith
        simp [sign_neg hxn, sign_neg hyn]
      · have hxg : 1 < x 0 := by simpa [θ, c] using hx'.1 1 rfl
        have hyg : 1 < y 0 := by simpa [θ, c] using hy'.1 1 rfl
        have hxp : 0 < x 0 ^ 2 - 1 := by nlinarith
        have hyp : 0 < y 0 ^ 2 - 1 := by nlinarith
        simp [sign_pos hxp, sign_pos hyp]
  · rw [Fin.eq_zero i]
    simp [PolyAtom.holds]

end PolySystem

end Papers.arxiv_2307_16761
