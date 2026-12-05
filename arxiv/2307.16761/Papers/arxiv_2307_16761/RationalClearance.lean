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

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2307_16761.QFNRA
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational Function Constraints and Denominator Clearance

Formalizes Section 3 (`eq:rat_func`, `eq:BDC`, `eq:DDC`, `main.tex:260-293`) and the benchmark
encoding equivalence in Section 4.1 (`main.tex:302`) of Uncu, Davenport, and England,
*"SMT-Solving Induction Proofs of Inequalities"* (`arXiv:2307.16761`).

## Main definitions

* `Papers.arxiv_2307_16761.RationalAtom`: a zero-normalized rational constraint
  `f(x) / g(x) σ 0` with non-pole semantics `g(x) ≠ 0` (`eq:rat_func`, `main.tex:270`).
* `Papers.arxiv_2307_16761.RationalPairAtom`: a general rational comparison
  `P(x) / Q(x) σ F(x) / G(x)` (`main.tex:267`).
* `Papers.arxiv_2307_16761.RationalAtom.holdsBDC`: Basic Denominator Clearance
  `f(x) * g(x) σ 0 ∧ g(x) ≠ 0` (`eq:BDC`, `main.tex:281`).
* `Papers.arxiv_2307_16761.RationalAtom.holdsDDC` and
  `Papers.arxiv_2307_16761.RationalAtom.holdsDDCBranch`: Disjunctive Denominator Clearance
  `(g(x) > 0 ∧ f(x) σ 0) ∨ (g(x) < 0 ∧ 0 σ f(x))` (`eq:DDC`, `main.tex:288`).

## Main results

* `Papers.arxiv_2307_16761.div_pair_comparison_iff_sub_div`: reduction of
  `P/Q σ F/G` to `(PG - FQ)/(QG) σ 0` preserving poles (`eq:rat_func`).
* `Papers.arxiv_2307_16761.div_zero_eq_ne_iff`: equality/disequality clearance (`main.tex:276`).
* `Papers.arxiv_2307_16761.div_zero_iff_bdc`: Basic Denominator Clearance equivalence (`eq:BDC`).
* `Papers.arxiv_2307_16761.div_zero_iff_ddc`: Disjunctive Denominator Clearance equivalence
  (`eq:DDC`).
* `Papers.arxiv_2307_16761.RationalAtom.bdc_totalDegree_eq`: degree growth
  `deg(f * g) = deg(f) + deg(g)` under BDC (`main.tex:283`).
* `Papers.arxiv_2307_16761.RationalSystem.solutionSet_eq_ddcDNF` and
  `Papers.arxiv_2307_16761.RationalSystem.ddcDNF_branch_count`: exact `2^n`-branch DNF
  decomposition of `n` rational constraints (`main.tex:290`).
* `Papers.arxiv_2307_16761.gcd_cancellation_drops_pole`: formalization note demonstrating that
  cancelling common polynomial factors to reach `gcd(f, g) = 1` (`main.tex:272`) can drop poles
  of `Q` or `G`.
-/

public section

namespace Papers.arxiv_2307_16761

open Set MvPolynomial

/-! ### Field-Level Denominator Clearance Equivalences -/

section FieldLevel

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Reduction to zero (`eq:rat_func`, `main.tex:267-271`)**:
over any linearly ordered field (such as `ℚ` or `ℝ`, per `main.tex:267` Footnote 1),
`Q ≠ 0 ∧ G ≠ 0 ∧ P / Q σ F / G` is equivalent to `Q * G ≠ 0 ∧ (P * G - F * Q) / (Q * G) σ 0`. -/
theorem div_pair_comparison_iff_sub_div (σ : ComparisonOp) (p q f g : K) :
    (q ≠ 0 ∧ g ≠ 0 ∧ σ.eval (p / q) (f / g)) ↔
      (q * g ≠ 0 ∧ σ.eval ((p * g - f * q) / (q * g)) 0) := by
  constructor
  · rintro ⟨hq, hg, h⟩
    have hqg : q * g ≠ 0 := mul_ne_zero hq hg
    refine ⟨hqg, ?_⟩
    rw [ComparisonOp.eval_iff_sub_zero] at h
    have hsub : p / q - f / g = (p * g - f * q) / (q * g) := by
      field_simp [hq, hg]
    rwa [← hsub]
  · rintro ⟨hqg, h⟩
    have hq : q ≠ 0 := left_ne_zero_of_mul hqg
    have hg : g ≠ 0 := right_ne_zero_of_mul hqg
    refine ⟨hq, hg, ?_⟩
    rw [ComparisonOp.eval_iff_sub_zero]
    have hsub : p / q - f / g = (p * g - f * q) / (q * g) := by
      field_simp [hq, hg]
    rwa [hsub]

omit [IsStrictOrderedRing K] in
/-- **Equality and disequality clearance (`main.tex:274-277`)**:
for `σ ∈ {=, ≠}`, `g ≠ 0 ∧ f / g σ 0` is equivalent to `f σ 0 ∧ g ≠ 0`. -/
theorem div_zero_eq_ne_iff {σ : ComparisonOp} (hσ : σ.isEqOrNe) (f g : K) :
    (g ≠ 0 ∧ σ.eval (f / g) 0) ↔ (σ.eval f 0 ∧ g ≠ 0) := by
  rw [ComparisonOp.isEqOrNe_iff] at hσ
  rcases hσ with rfl | rfl
  · simp only [ComparisonOp.eval_eq, div_eq_zero_iff]
    constructor
    · rintro ⟨hg, hf | hg0⟩
      · exact ⟨hf, hg⟩
      · exact (hg hg0).elim
    · rintro ⟨hf, hg⟩
      exact ⟨hg, Or.inl hf⟩
  · simp only [ComparisonOp.eval_ne, ne_eq, div_eq_zero_iff, not_or]
    tauto

/-- **Basic Denominator Clearance (`eq:BDC`, `main.tex:278-282`)**:
for every `σ ∈ {>, <, ≥, ≤, =, ≠}`, multiplying by `g² > 0` yields
`(g ≠ 0 ∧ f / g σ 0) ↔ (f * g σ 0 ∧ g ≠ 0)`. -/
theorem div_zero_iff_bdc (σ : ComparisonOp) (f g : K) :
    (g ≠ 0 ∧ σ.eval (f / g) 0) ↔ (σ.eval (f * g) 0 ∧ g ≠ 0) := by
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨?_, hg⟩
    have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
    have hmul : (f / g) * g ^ 2 = f * g := by
      field_simp [hg]
    rw [← hmul]
    exact (ComparisonOp.eval_mul_pos_iff σ hg2).mpr h
  · rintro ⟨h, hg⟩
    refine ⟨hg, ?_⟩
    have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
    have hmul : (f / g) * g ^ 2 = f * g := by
      field_simp [hg]
    rw [← hmul] at h
    exact (ComparisonOp.eval_mul_pos_iff σ hg2).mp h

/-- **Disjunctive Denominator Clearance (`eq:DDC`, `main.tex:285-289`)**:
for every `σ ∈ {>, <, ≥, ≤, =, ≠}`, splitting on the sign of `g` yields
`(g ≠ 0 ∧ f / g σ 0) ↔ ((g > 0 ∧ f σ 0) ∨ (g < 0 ∧ 0 σ f))`. -/
theorem div_zero_iff_ddc (σ : ComparisonOp) (f g : K) :
    (g ≠ 0 ∧ σ.eval (f / g) 0) ↔
      ((g > 0 ∧ σ.eval f 0) ∨ (g < 0 ∧ σ.eval 0 f)) := by
  rcases lt_trichotomy g 0 with hlt | rfl | hgt
  · have hinv : g⁻¹ < 0 := inv_lt_zero.mpr hlt
    have hne : g ≠ 0 := hlt.ne
    have hnotgt : ¬(g > 0) := not_lt.mpr hlt.le
    rw [div_eq_mul_inv, ComparisonOp.eval_mul_neg_iff σ hinv]
    simp only [hne, hlt, hnotgt, true_and, false_and, false_or, ne_eq, not_false_eq_true]
  · simp
  · have hinv : 0 < g⁻¹ := inv_pos.mpr hgt
    have hne : g ≠ 0 := hgt.ne'
    have hnotlt : ¬(g < 0) := not_lt.mpr hgt.le
    rw [div_eq_mul_inv, ComparisonOp.eval_mul_pos_iff σ hinv]
    simp only [hne, hgt, hnotlt, true_and, false_and, or_false, ne_eq, not_false_eq_true]

/-- Pointwise equivalence between Basic Denominator Clearance (`eq:BDC`) and Disjunctive
Denominator Clearance (`eq:DDC`). -/
theorem bdc_iff_ddc (σ : ComparisonOp) (f g : K) :
    (σ.eval (f * g) 0 ∧ g ≠ 0) ↔
      ((g > 0 ∧ σ.eval f 0) ∨ (g < 0 ∧ σ.eval 0 f)) :=
  (div_zero_iff_bdc σ f g).symm.trans (div_zero_iff_ddc σ f g)

end FieldLevel

/-! ### Multivariate Rational Atoms and Systems -/

/-- A zero-normalized multivariate rational constraint `f(x) / g(x) σ 0` with non-pole semantics
`g(x) ≠ 0` (`eq:rat_func`, `main.tex:270`). -/
@[ext]
structure RationalAtom (k : ℕ) (R : Type*) [CommSemiring R] where
  /-- Numerator polynomial `f(x) ∈ R[x₁, ..., xₖ]`. -/
  num : MvPolynomial (Fin k) R
  /-- Denominator polynomial `g(x) ∈ R[x₁, ..., xₖ]`. -/
  den : MvPolynomial (Fin k) R
  /-- Comparison relation `σ ∈ {>, <, ≥, ≤, =, ≠}`. -/
  op : ComparisonOp

/-- A general multivariate rational comparison `P(x) / Q(x) σ F(x) / G(x)` (`main.tex:267`). -/
@[ext]
structure RationalPairAtom (k : ℕ) (R : Type*) [CommSemiring R] where
  /-- Left-hand numerator `P(x)`. -/
  lhsNum : MvPolynomial (Fin k) R
  /-- Left-hand denominator `Q(x)`. -/
  lhsDen : MvPolynomial (Fin k) R
  /-- Right-hand numerator `F(x)`. -/
  rhsNum : MvPolynomial (Fin k) R
  /-- Right-hand denominator `G(x)`. -/
  rhsDen : MvPolynomial (Fin k) R
  /-- Comparison relation `σ`. -/
  op : ComparisonOp

namespace RationalAtom

/-- Evaluate a rational constraint `f(x) / g(x) σ 0` over an ordered field `K`, enforcing
`g(x) ≠ 0` so poles are excluded (`main.tex:278, 388`). -/
def holds {k : ℕ} {K : Type*} [Field K] [LinearOrder K]
    (a : RationalAtom k K) (x : Fin k → K) : Prop :=
  MvPolynomial.eval x a.den ≠ 0 ∧
    a.op.eval (MvPolynomial.eval x a.num / MvPolynomial.eval x a.den) 0

/-- Embed a rational-coefficient rational atom into a real-coefficient rational atom. -/
noncomputable def toRealAtom {k : ℕ} (a : RationalAtom k ℚ) : RationalAtom k ℝ where
  num := MvPolynomial.map (Rat.castHom ℝ) a.num
  den := MvPolynomial.map (Rat.castHom ℝ) a.den
  op := a.op

/-- Real evaluation of a rational-coefficient rational constraint (`main.tex:267`). -/
def holdsReal {k : ℕ} (a : RationalAtom k ℚ) (x : Fin k → ℝ) : Prop :=
  MvPolynomial.eval₂ (Rat.castHom ℝ) x a.den ≠ 0 ∧
    a.op.eval
      (MvPolynomial.eval₂ (Rat.castHom ℝ) x a.num /
        MvPolynomial.eval₂ (Rat.castHom ℝ) x a.den) 0

/-- Real evaluation of a rational-coefficient atom coincides with evaluation of its real
embedding. -/
theorem holdsReal_iff_toRealAtom {k : ℕ} (a : RationalAtom k ℚ) (x : Fin k → ℝ) :
    a.holdsReal x ↔ a.toRealAtom.holds x := by
  simp only [holdsReal, holds, toRealAtom, MvPolynomial.eval_map]

/-- Basic Denominator Clearance (`eq:BDC`, `main.tex:281`): `f(x) * g(x) σ 0 ∧ g(x) ≠ 0`. -/
def holdsBDC {k : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (a : RationalAtom k K) (x : Fin k → K) : Prop :=
  a.op.eval (MvPolynomial.eval x (a.num * a.den)) 0 ∧ MvPolynomial.eval x a.den ≠ 0

/-- The two polynomial atoms generated by Basic Denominator Clearance (`eq:BDC`):
`f * g σ 0` and `g ≠ 0`. -/
noncomputable def bdcAtoms {k : ℕ} {R : Type*} [CommSemiring R]
    (a : RationalAtom k R) : Fin 2 → PolyAtom k R :=
  ![⟨a.num * a.den, a.op⟩, ⟨a.den, .ne⟩]

/-- Disjunctive Denominator Clearance (`eq:DDC`, `main.tex:288`):
`(g(x) > 0 ∧ f(x) σ 0) ∨ (g(x) < 0 ∧ 0 σ f(x))`. -/
def holdsDDC {k : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (a : RationalAtom k K) (x : Fin k → K) : Prop :=
  (MvPolynomial.eval x a.den > 0 ∧ a.op.eval (MvPolynomial.eval x a.num) 0) ∨
    (MvPolynomial.eval x a.den < 0 ∧ a.op.eval 0 (MvPolynomial.eval x a.num))

/-- One sign-branch of Disjunctive Denominator Clearance (`true` for `g > 0`, `false` for
`g < 0`). -/
def holdsDDCBranch {k : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (a : RationalAtom k K) (posDen : Bool) (x : Fin k → K) : Prop :=
  if posDen then
    MvPolynomial.eval x a.den > 0 ∧ a.op.eval (MvPolynomial.eval x a.num) 0
  else
    MvPolynomial.eval x a.den < 0 ∧ a.op.eval 0 (MvPolynomial.eval x a.num)

/-- The two polynomial atoms on branch `posDen` of Disjunctive Denominator Clearance. -/
def ddcBranchAtoms {k : ℕ} {R : Type*} [CommSemiring R]
    (a : RationalAtom k R) (posDen : Bool) : Fin 2 → PolyAtom k R :=
  if posDen then
    ![⟨a.den, .gt⟩, ⟨a.num, a.op⟩]
  else
    ![⟨a.den, .lt⟩, ⟨a.num, a.op.flip⟩]

/-- **Polynomial Basic Denominator Clearance equivalence (`eq:BDC`, `main.tex:278-282`)**. -/
theorem holds_iff_holdsBDC {k : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : RationalAtom k K) (x : Fin k → K) :
    a.holds x ↔ a.holdsBDC x := by
  simpa only [holds, holdsBDC, map_mul] using
    div_zero_iff_bdc a.op (MvPolynomial.eval x a.num) (MvPolynomial.eval x a.den)

/-- `holdsBDC` is equivalent to satisfying both polynomial atoms in `bdcAtoms`. -/
theorem holdsBDC_iff_bdcAtoms {k : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (a : RationalAtom k K) (x : Fin k → K) :
    a.holdsBDC x ↔ ∀ j : Fin 2, (a.bdcAtoms j).holds x := by
  rw [Fin.forall_fin_two]
  simp only [holdsBDC, bdcAtoms, Matrix.cons_val_zero, Matrix.cons_val_one, PolyAtom.holds_mk,
    ComparisonOp.eval_ne]

/-- **Polynomial Disjunctive Denominator Clearance equivalence (`eq:DDC`, `main.tex:285-289`)**. -/
theorem holds_iff_holdsDDC {k : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : RationalAtom k K) (x : Fin k → K) :
    a.holds x ↔ a.holdsDDC x :=
  div_zero_iff_ddc a.op (MvPolynomial.eval x a.num) (MvPolynomial.eval x a.den)

/-- `holdsDDC` holds iff at least one of the two boolean sign branches holds. -/
theorem holdsDDC_iff_exists_branch {k : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (a : RationalAtom k K) (x : Fin k → K) :
    a.holdsDDC x ↔ ∃ b : Bool, a.holdsDDCBranch b x := by
  constructor
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · rintro ⟨_ | _, h⟩
    · exact Or.inr h
    · exact Or.inl h

/-- Each DDC branch is equivalent to satisfying its two polynomial atoms (with unmultiplied
`f` and `g`, avoiding degree growth). -/
theorem holdsDDCBranch_iff_atoms {k : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (a : RationalAtom k K) (b : Bool) (x : Fin k → K) :
    a.holdsDDCBranch b x ↔ ∀ j : Fin 2, (a.ddcBranchAtoms b j).holds x := by
  rw [Fin.forall_fin_two]
  cases b with
  | true =>
    simp only [holdsDDCBranch, ddcBranchAtoms, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      PolyAtom.holds_mk, ComparisonOp.eval_gt]
  | false =>
    simp only [holdsDDCBranch, ddcBranchAtoms, Bool.false_eq_true, ite_false, Matrix.cons_val_zero,
      Matrix.cons_val_one, PolyAtom.holds_mk, ComparisonOp.eval_lt, ComparisonOp.eval_flip_iff]

/-- **Degree growth under BDC (`main.tex:283`)**: for nonzero numerator `f` and denominator `g`
over an integral domain, the total degree of the BDC product `f * g` is `deg(f) + deg(g)`. -/
theorem bdc_totalDegree_eq {k : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (a : RationalAtom k R) (hf : a.num ≠ 0) (hg : a.den ≠ 0) :
    (a.num * a.den).totalDegree = a.num.totalDegree + a.den.totalDegree :=
  MvPolynomial.totalDegree_mul_of_isDomain hf hg

/-- When both `f` and `g` are non-constant (`totalDegree > 0`), BDC strictly increases the maximum
polynomial degree compared to DDC's unmultiplied polynomials `f` and `g` (`main.tex:283, 290`). -/
theorem bdc_totalDegree_gt_max {k : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (a : RationalAtom k R) (hf : 0 < a.num.totalDegree) (hg : 0 < a.den.totalDegree) :
    max a.num.totalDegree a.den.totalDegree < (a.num * a.den).totalDegree := by
  have hf0 : a.num ≠ 0 := by
    intro h
    simp [h] at hf
  have hg0 : a.den ≠ 0 := by
    intro h
    simp [h] at hg
  rw [bdc_totalDegree_eq a hf0 hg0]
  omega

end RationalAtom

namespace RationalPairAtom

/-- Evaluate `P(x) / Q(x) σ F(x) / G(x)` with non-pole semantics `Q(x) ≠ 0 ∧ G(x) ≠ 0`. -/
def holds {k : ℕ} {K : Type*} [Field K] [LinearOrder K]
    (a : RationalPairAtom k K) (x : Fin k → K) : Prop :=
  MvPolynomial.eval x a.lhsDen ≠ 0 ∧ MvPolynomial.eval x a.rhsDen ≠ 0 ∧
    a.op.eval
      (MvPolynomial.eval x a.lhsNum / MvPolynomial.eval x a.lhsDen)
      (MvPolynomial.eval x a.rhsNum / MvPolynomial.eval x a.rhsDen)

/-- Zero-normalized form `(P * G - F * Q) / (Q * G) σ 0` (`eq:rat_func`, `main.tex:270`) without
cancelling factors that could drop poles. -/
noncomputable def toZeroForm {k : ℕ} {R : Type*} [CommRing R]
    (a : RationalPairAtom k R) : RationalAtom k R where
  num := a.lhsNum * a.rhsDen - a.rhsNum * a.lhsDen
  den := a.lhsDen * a.rhsDen
  op := a.op

/-- Exact equivalence between `P/Q σ F/G` and `(PG - FQ)/(QG) σ 0` (`eq:rat_func`). -/
theorem holds_iff_toZeroForm {k : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : RationalPairAtom k K) (x : Fin k → K) :
    a.holds x ↔ a.toZeroForm.holds x := by
  simpa only [holds, RationalAtom.holds, toZeroForm, map_sub, map_mul] using
    div_pair_comparison_iff_sub_div a.op
      (MvPolynomial.eval x a.lhsNum) (MvPolynomial.eval x a.lhsDen)
      (MvPolynomial.eval x a.rhsNum) (MvPolynomial.eval x a.rhsDen)

end RationalPairAtom

/-! ### Conjunctive Systems of `n` Rational Constraints and `2^n`-Branch DNF -/

namespace RationalSystem

/-- Real solution set of a conjunctive system of `n` rational constraints. -/
def solutionSet {k n : ℕ} (S : Fin n → RationalAtom k ℝ) : Set (Fin k → ℝ) :=
  {x | ∀ i, (S i).holds x}

/-- Real solution set of the Basic Denominator Clearance (`eq:BDC`) encoding of `S`. -/
def bdcSolutionSet {k n : ℕ} (S : Fin n → RationalAtom k ℝ) : Set (Fin k → ℝ) :=
  {x | ∀ i, (S i).holdsBDC x}

/-- Real solution set of the Disjunctive Denominator Clearance (`eq:DDC`) encoding of `S`. -/
def ddcSolutionSet {k n : ℕ} (S : Fin n → RationalAtom k ℝ) : Set (Fin k → ℝ) :=
  {x | ∀ i, (S i).holdsDDC x}

/-- Solution set of a single sign-assignment branch `s : Fin n → Bool` of the `2^n`-way DNF
expansion of `S` (`main.tex:290`). -/
def ddcDNFBranch {k n : ℕ} (S : Fin n → RationalAtom k ℝ) (s : Fin n → Bool) :
    Set (Fin k → ℝ) :=
  {x | ∀ i, (S i).holdsDDCBranch (s i) x}

/-- Exact equivalence between a rational system and its BDC polynomial system (`eq:BDC`,
`main.tex:302`). -/
theorem solutionSet_eq_bdcSolutionSet {k n : ℕ} (S : Fin n → RationalAtom k ℝ) :
    solutionSet S = bdcSolutionSet S := by
  ext x
  simp only [solutionSet, bdcSolutionSet, mem_ofPred_eq, RationalAtom.holds_iff_holdsBDC]

/-- Exact equivalence between a rational system and its DDC polynomial system (`eq:DDC`,
`main.tex:302`). -/
theorem solutionSet_eq_ddcSolutionSet {k n : ℕ} (S : Fin n → RationalAtom k ℝ) :
    solutionSet S = ddcSolutionSet S := by
  ext x
  simp only [solutionSet, ddcSolutionSet, mem_ofPred_eq, RationalAtom.holds_iff_holdsDDC]

/-- **Exact `2^n`-way DNF decomposition (`main.tex:290`)**: a conjunction of `n` rational
constraints equals the union over all `2^n` sign assignments `s : Fin n → Bool` of purely
polynomial conjunctive branches `ddcDNFBranch S s`. -/
theorem solutionSet_eq_ddcDNF {k n : ℕ} (S : Fin n → RationalAtom k ℝ) :
    solutionSet S = ⋃ s : Fin n → Bool, ddcDNFBranch S s := by
  rw [solutionSet_eq_ddcSolutionSet]
  ext x
  simp only [ddcSolutionSet, ddcDNFBranch, mem_ofPred_eq, mem_iUnion,
    RationalAtom.holdsDDC_iff_exists_branch]
  exact Classical.skolem

/-- The number of conjunctive branches in the DDC DNF expansion of `n` rational constraints is
exactly `2^n` (`main.tex:290`). -/
theorem ddcDNF_branch_count (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

/-- Equisatisfiability of original rational constraints, BDC, DDC, and the `2^n`-way DNF
(`main.tex:278-290, 302`). -/
theorem satisfiable_equivalences {k n : ℕ} (S : Fin n → RationalAtom k ℝ) :
    ((solutionSet S).Nonempty ↔ (bdcSolutionSet S).Nonempty) ∧
    ((solutionSet S).Nonempty ↔ (ddcSolutionSet S).Nonempty) ∧
    ((solutionSet S).Nonempty ↔ ∃ s : Fin n → Bool, (ddcDNFBranch S s).Nonempty) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [solutionSet_eq_bdcSolutionSet]
  · rw [solutionSet_eq_ddcSolutionSet]
  · rw [solutionSet_eq_ddcDNF, Set.nonempty_iUnion]

/-- Flatten the BDC polynomial atoms of `n` rational constraints into a `PolySystem` of `2 * n`
polynomial atoms (`eq:exists_statement`). -/
noncomputable def toBDCPolySystem {k n : ℕ} (S : Fin n → RationalAtom k ℝ) :
    Fin (n + n) → PolyAtom k ℝ :=
  fun idx ↦
    if h : idx.1 < n then
      (S ⟨idx.1, h⟩).bdcAtoms 0
    else
      (S ⟨idx.1 - n, by omega⟩).bdcAtoms 1

/-- The rational system's solution set equals the `PolySystem` solution set of its flattened
`2 * n`-atom BDC polynomial system. -/
theorem solutionSet_eq_toBDCPolySystem {k n : ℕ} (S : Fin n → RationalAtom k ℝ) :
    solutionSet S = PolySystem.solutionSet (toBDCPolySystem S) := by
  rw [solutionSet_eq_bdcSolutionSet]
  ext x
  simp only [bdcSolutionSet, mem_ofPred_eq, PolySystem.mem_solutionSet_iff,
    RationalAtom.holdsBDC_iff_bdcAtoms]
  constructor
  · intro h idx
    simp only [toBDCPolySystem]
    split_ifs with hlt
    · exact h ⟨idx.1, hlt⟩ 0
    · exact h ⟨idx.1 - n, by omega⟩ 1
  · intro h i j
    fin_cases j
    · have hi := h ⟨i.1, by omega⟩
      simpa [toBDCPolySystem, i.2] using hi
    · have hi := h ⟨i.1 + n, by omega⟩
      have hnot : ¬(i.1 + n < n) := by omega
      have hsub : i.1 + n - n = i.1 := by omega
      simpa [toBDCPolySystem, hnot, hsub] using hi

/-- Every finite conjunction of rational constraints defines a semialgebraic subset of `ℝᵏ`. -/
theorem isSemialgebraic_solutionSet {k n : ℕ} (S : Fin n → RationalAtom k ℝ) :
    TauCeti.IsSemialgebraic (solutionSet S) := by
  rw [solutionSet_eq_toBDCPolySystem]
  exact PolySystem.isSemialgebraic_solutionSet (toBDCPolySystem S)

/-- **CAD finite sample-point completeness for rational-function `QF_NRA` systems**
(`main.tex:120, 278-282`): given any CAD `𝒞` sign-invariant for the BDC polynomials of `S`,
there exists a finite sample set `T` (one point per cell of `𝒞`) witnessing satisfiability iff
some `x ∈ T` satisfies `S`. -/
theorem exists_finite_cad_sample_satisfiable_iff {k n : ℕ} (S : Fin n → RationalAtom k ℝ)
    {𝒞 : Set (Set (Fin k → ℝ))} (h𝒞 : TauCeti.IsCAD k 𝒞)
    (hsign : ∀ i : Fin (n + n), ∀ E ∈ 𝒞,
      TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x (toBDCPolySystem S i).poly) E) :
    ∃ T : Set (Fin k → ℝ), T.Finite ∧
      (∀ E ∈ 𝒞, ∃ x, E ∩ T = {x}) ∧
      ((solutionSet S).Nonempty ↔ ∃ x ∈ T, x ∈ solutionSet S) := by
  rw [solutionSet_eq_toBDCPolySystem, ← PolySystem.satisfiable_iff]
  exact PolySystem.exists_finite_cad_sample_satisfiable_iff (toBDCPolySystem S) h𝒞 hsign

end RationalSystem

/-! ### Formalization Note Counterexample and Non-Degenerate Witness -/

/-- **Formalization note counterexample (`main.tex:270-272, 278`)**:
for coprime pairs `P = 1, Q = X₀` and `F = 1 - X₀, G = X₀` in `ℝ[x₀]`, we have
`P * G - F * Q = X₀²` and `Q * G = X₀²`. Cancelling the common factor `X₀²` to reach lowest terms
`f = 1, g = 1` (`gcd(f, g) = 1`) yields a constraint satisfied at `x₀ = 0`, whereas the original
comparison `P/Q > F/G` has a pole at `x₀ = 0` (`Q(0) = G(0) = 0`). -/
theorem gcd_cancellation_drops_pole :
    let P : MvPolynomial (Fin 1) ℝ := 1
    let Q : MvPolynomial (Fin 1) ℝ := X 0
    let F : MvPolynomial (Fin 1) ℝ := 1 - X 0
    let G : MvPolynomial (Fin 1) ℝ := X 0
    let orig : RationalPairAtom 1 ℝ := ⟨P, Q, F, G, .gt⟩
    let reduced : RationalAtom 1 ℝ := ⟨1, 1, .gt⟩
    IsCoprime P Q ∧ IsCoprime F G ∧
      P * G - F * Q = X 0 ^ 2 ∧ Q * G = X 0 ^ 2 ∧
      reduced.holds ![0] ∧ ¬orig.holds ![0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCoprime_one_left
  · exact ⟨1, 1, by ring⟩
  · ring
  · ring
  · simp [RationalAtom.holds]
  · simp [RationalPairAtom.holds]

/-- Non-degenerate witness on `(x₀² - 2) / (x₁ - 1) > 0`: satisfied on the positive-denominator
branch at `(2, 2)`, satisfied on the negative-denominator branch at `(0, 0)`, and excluded at the
pole `(2, 1)`. -/
theorem witness_rational_atom_branches_and_pole :
    let a : RationalAtom 2 ℝ := ⟨X 0 ^ 2 - C 2, X 1 - 1, .gt⟩
    a.holds ![2, 2] ∧ a.holdsDDCBranch true ![2, 2] ∧
      a.holds ![0, 0] ∧ a.holdsDDCBranch false ![0, 0] ∧
      ¬a.holds ![2, 1] ∧ ¬a.holdsBDC ![2, 1] ∧ ¬a.holdsDDC ![2, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp; norm_num, by simp; norm_num⟩
  · refine ⟨by simp, by simp; norm_num⟩
  · refine ⟨by simp, by simp⟩
  · refine ⟨by simp, by simp⟩
  · simp [RationalAtom.holds]
  · simp [RationalAtom.holdsBDC]
  · simp [RationalAtom.holdsDDC]

end Papers.arxiv_2307_16761
