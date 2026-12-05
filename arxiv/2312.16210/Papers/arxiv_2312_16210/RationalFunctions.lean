module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Matthew England, Scott
   McCallum, Ali K. Uncu, "Iterated Resultants and Rational Functions in Real Quantifier
   Elimination", arXiv:2312.16210 (v1), https://arxiv.org/abs/2312.16210, DOI:
   https://doi.org/10.1007/s11786-025-00606-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
public import TauCeti.ModelTheory.Order

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Functions as Input in Real Quantifier Elimination

This module formalizes Section 6 of Davenport, England, McCallum, and
Uncu, *Iterated Resultants and Rational Functions in Real Quantifier Elimination*
(`arXiv:2312.16210v1`).

Real Quantifier Elimination (QE) and Cylindrical Algebraic Decomposition (CAD) operate on
polynomial constraints, whereas applications frequently supply rational-function constraints
`f(x, y) / g(x, y) σ 0` with `σ ∈ {=, ≠, >, <, ≤, ≥}`. We formalize:

1. **Subsection 6.1**: Chris Brown's example `∀ x, 1 / x^2 ≥ 0`,
   showing that the naive procedure replacing a rational atom `A` with denominator `D` by
   `Ā ∧ D ≠ 0` turns both the true restricted universal statement and its formal existential
   negation simultaneously into `False`.
2. **Subsections 6.2 & 6.3**: Restricted-domain existential quantification
   `∃ y ∈ {z : g(x, z) ≠ 0}, f(x, y)/g(x, y) σ 0` and its exact equivalence for all six relation
   operators `σ` with both product-clearing (`g ≠ 0 ∧ f g σ 0`) and sign-splitting
   (`(g > 0 ∧ f σ 0) ∨ (g < 0 ∧ 0 σ f)`).
3. **Subsections 6.4 & 6.5**: Restricted-domain universal quantification
   `∀ y ∈ {z : g(x, z) ≠ 0}, f(x, y)/g(x, y) σ 0`, De Morgan quantifier duality, unconditional
   implication/disjunction reductions (`g = 0 ∨ ...`), the universal product-clearing and
   sign-splitting equivalences, and the resolution of `∀ x, 1 / x^2 ≥ 0`.
4. **General multi-quantifier formulas & Real QE**: Inductive syntax `RationalFormula` with
   arbitrary Boolean connectives and restricted-domain existential/universal quantifiers, both
   recursive polynomial translations (`toPolyMul` and `toPolySign`) into `PolyFormula`, exact
   semantic preservation, and deduction via `TauCeti.IsSemialgebraic` and
   `TauCeti.exists_isQF_realize_iff` that every `RationalFormula` defines a semialgebraic subset
   of `ℝ^m` and admits an equivalent quantifier-free first-order polynomial formula over `ℝ`.

## Main declarations

* `Papers.arxiv_2312_16210.RelOp`: the six relation operators `=`, `≠`, `>`, `<`, `≤`, `≥`.
* `Papers.arxiv_2312_16210.existsRationalConstraint`, `forallRationalConstraint`:
  restricted-domain existential and universal rational constraints guarding division by zero.
* `Papers.arxiv_2312_16210.sec6Example_naive_procedure_inconsistent`: Subsection 6.1 refutation
  of naive `Ā ∧ D ≠ 0` preprocessing under universal quantification.
* `Papers.arxiv_2312_16210.existsRationalConstraint_iff_mul`,
  `existsRationalConstraint_iff_sign_split`: Equations (6.1) and (6.2).
* `Papers.arxiv_2312_16210.forallRationalConstraint_iff_mul`,
  `forallRationalConstraint_iff_sign_split`: Equations (6.3) and (6.4).
* `Papers.arxiv_2312_16210.RationalFormula`, `PolyFormula`, `RationalFormula.toPolyMul`,
  `RationalFormula.toPolySign`, `RationalFormula.isSemialgebraic_setOf_realize`,
  `RationalFormula.exists_isQF_realize_iff`: general multi-quantifier rational formula translation
  and real quantifier elimination.

## Source correspondence

* `arXiv:2312.16210v1`, Section 6.1:
  `sec6Example_restricted_forall`–`sec6Example_naive_procedure_inconsistent`.
* `arXiv:2312.16210v1`, Sections 6.2–6.3:
  `existsRationalConstraint_iff_conj`–`existsRationalConstraint_iff_sign_split`.
* `arXiv:2312.16210v1`, Sections 6.4–6.5 (Equations 6.3–6.4):
  `forallRationalConstraint_iff_imp`–`sec6Example_resolved_summary`.
* `arXiv:2312.16210v1`, Section 6 (lines 670, 703, general quantifier structure):
  `RationalFormula`–`RationalFormula.exists_isQF_realize_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16210

open FirstOrder FirstOrder.Language MvPolynomial TauCeti

/-- Scoped `FirstOrder.Language.Ring.CompatibleRing` instance for `ℝ` used in first-order
polynomial translation. -/
scoped instance instRealCompatibleRing : Ring.CompatibleRing ℝ :=
  Ring.compatibleRingOfRing ℝ

/-- Scoped `FirstOrder.Language.order.Structure` instance for `ℝ` used in first-order polynomial
translation. -/
scoped instance instRealOrderStructure : Language.order.Structure ℝ :=
  Language.orderStructure ℝ

/-! ### Six real relation operators (`=`, `≠`, `>`, `<`, `≤`, `≥`) -/

/-- The six comparison relation operators `{=, ≠, >, <, ≤, ≥}` appearing in atomic polynomial and
rational constraints. -/
inductive RelOp : Type
  | eq : RelOp
  | ne : RelOp
  | gt : RelOp
  | lt : RelOp
  | le : RelOp
  | ge : RelOp
  deriving DecidableEq

/-- Semantics of a relation operator `σ_op : RelOp` on `ℝ`. -/
def RelOp.eval : RelOp → ℝ → ℝ → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .gt, a, b => a > b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .ge, a, b => a ≥ b

@[simp] theorem RelOp.eval_eq (a b : ℝ) : RelOp.eq.eval a b ↔ a = b := by rfl
@[simp] theorem RelOp.eval_ne (a b : ℝ) : RelOp.ne.eval a b ↔ a ≠ b := by rfl
@[simp] theorem RelOp.eval_gt (a b : ℝ) : RelOp.gt.eval a b ↔ a > b := by rfl
@[simp] theorem RelOp.eval_lt (a b : ℝ) : RelOp.lt.eval a b ↔ a < b := by rfl
@[simp] theorem RelOp.eval_le (a b : ℝ) : RelOp.le.eval a b ↔ a ≤ b := by rfl
@[simp] theorem RelOp.eval_ge (a b : ℝ) : RelOp.ge.eval a b ↔ a ≥ b := by rfl

/-- Logical negation operator on `RelOp`. -/
def RelOp.neg : RelOp → RelOp
  | .eq => .ne
  | .ne => .eq
  | .gt => .le
  | .lt => .ge
  | .le => .gt
  | .ge => .lt

@[simp] theorem RelOp.neg_eq : RelOp.eq.neg = .ne := by rfl
@[simp] theorem RelOp.neg_ne : RelOp.ne.neg = .eq := by rfl
@[simp] theorem RelOp.neg_gt : RelOp.gt.neg = .le := by rfl
@[simp] theorem RelOp.neg_lt : RelOp.lt.neg = .ge := by rfl
@[simp] theorem RelOp.neg_le : RelOp.le.neg = .gt := by rfl
@[simp] theorem RelOp.neg_ge : RelOp.ge.neg = .lt := by rfl

@[simp]
theorem RelOp.neg_neg (r : RelOp) : r.neg.neg = r := by
  cases r <;> rfl

/-- Negating the evaluation of `r : RelOp` on `ℝ` is equivalent to evaluating `r.neg`. -/
theorem RelOp.not_eval_iff (r : RelOp) (a b : ℝ) :
    ¬ r.eval a b ↔ r.neg.eval a b := by
  cases r <;> simp [not_lt, not_le]

/-- Clearing a nonzero real denominator `b ≠ 0` via multiplication by `b^2 > 0`: `a / b` and
`a * b` satisfy the exact same relation `σ_op` relative to `0`. -/
theorem RelOp.eval_div_zero_iff_mul_zero {a b : ℝ} (hb : b ≠ 0) (σ_op : RelOp) :
    σ_op.eval (a / b) 0 ↔ σ_op.eval (a * b) 0 := by
  have ha : a = a / b * b := (div_mul_cancel₀ a hb).symm
  have hab : a * b = a / b * b ^ 2 := by linear_combination b * ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  cases σ_op with
  | eq =>
    simp only [eval_eq, div_eq_zero_iff, mul_eq_zero, hb, or_false]
  | ne =>
    simp only [eval_ne, ne_eq, div_eq_zero_iff, mul_eq_zero, hb, or_false]
  | gt =>
    simp only [eval_gt, gt_iff_lt, hab]
    exact ⟨fun h ↦ mul_pos h hb2, fun h ↦ by nlinarith⟩
  | lt =>
    simp only [eval_lt, hab]
    exact ⟨fun h ↦ mul_neg_of_neg_of_pos h hb2, fun h ↦ by nlinarith⟩
  | le =>
    simp only [eval_le, hab]
    exact ⟨fun h ↦ mul_nonpos_of_nonpos_of_nonneg h (le_of_lt hb2), fun h ↦ by nlinarith⟩
  | ge =>
    simp only [eval_ge, ge_iff_le, hab]
    exact ⟨fun h ↦ mul_nonneg h (le_of_lt hb2), fun h ↦ by nlinarith⟩

/-- Clearing a real denominator by splitting on the strict sign of `b`: `b ≠ 0 ∧ (a / b) σ_op 0`
is equivalent to `(b > 0 ∧ a σ_op 0) ∨ (b < 0 ∧ 0 σ_op a)`. -/
theorem RelOp.eval_div_zero_iff_sign_split {a b : ℝ} (σ_op : RelOp) :
    (b ≠ 0 ∧ σ_op.eval (a / b) 0) ↔
      (b > 0 ∧ σ_op.eval a 0) ∨ (b < 0 ∧ σ_op.eval 0 a) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hbne : b ≠ 0 := ne_of_lt hb
    have hnpos : ¬ b > 0 := not_lt.2 (le_of_lt hb)
    have hiff : σ_op.eval (a * b) 0 ↔ σ_op.eval 0 a := by
      cases σ_op with
      | eq => simp [hbne, eq_comm]
      | ne => simp [hbne, eq_comm]
      | gt =>
        simp only [eval_gt, gt_iff_lt]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos_of_neg_of_neg h hb⟩
      | lt =>
        simp only [eval_lt]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg h hb⟩
      | le =>
        simp only [eval_le]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos h (le_of_lt hb)⟩
      | ge =>
        simp only [eval_ge, ge_iff_le]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonneg_of_nonpos_of_nonpos h (le_of_lt hb)⟩
    simp [hbne, hnpos, hb, σ_op.eval_div_zero_iff_mul_zero hbne, hiff]
  · simp
  · have hbne : b ≠ 0 := ne_of_gt hb
    have hnneg : ¬ b < 0 := not_lt.2 (le_of_lt hb)
    have hiff : σ_op.eval (a * b) 0 ↔ σ_op.eval a 0 := by
      cases σ_op with
      | eq => simp [hbne]
      | ne => simp [hbne]
      | gt =>
        simp only [eval_gt, gt_iff_lt]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos h hb⟩
      | lt =>
        simp only [eval_lt]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos h hb⟩
      | le =>
        simp only [eval_le]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonpos_of_nonneg h (le_of_lt hb)⟩
      | ge =>
        simp only [eval_ge, ge_iff_le]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonneg h (le_of_lt hb)⟩
    simp [hbne, hb, hnneg, σ_op.eval_div_zero_iff_mul_zero hbne, hiff]

/-! ### Restricted-domain single-quantifier rational constraints -/

/-- Restricted-domain existentially quantified rational constraint
`∃ y ∈ {z ∈ ℝ : g(x, z) ≠ 0}, (f(x, y) / g(x, y)) σ_op 0` guarding against division by zero. -/
def existsRationalConstraint {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ y ∈ {z : ℝ | MvPolynomial.eval (Sum.elim x (fun _ ↦ z)) g ≠ 0},
    σ_op.eval (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f /
      MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g) 0

/-- Restricted-domain universally quantified rational constraint
`∀ y ∈ {z ∈ ℝ : g(x, z) ≠ 0}, (f(x, y) / g(x, y)) σ_op 0` guarding against division by zero. -/
def forallRationalConstraint {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ y ∈ {z : ℝ | MvPolynomial.eval (Sum.elim x (fun _ ↦ z)) g ≠ 0},
    σ_op.eval (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f /
      MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g) 0

theorem existsRationalConstraint_def {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) :
    existsRationalConstraint σ_op f g x =
      ∃ y ∈ {z : ℝ | MvPolynomial.eval (Sum.elim x (fun _ ↦ z)) g ≠ 0},
        σ_op.eval (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f /
          MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g) 0 := by rfl

theorem forallRationalConstraint_def {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) :
    forallRationalConstraint σ_op f g x =
      ∀ y ∈ {z : ℝ | MvPolynomial.eval (Sum.elim x (fun _ ↦ z)) g ≠ 0},
        σ_op.eval (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f /
          MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g) 0 := by rfl

/-- De Morgan quantifier duality: negating a restricted-domain universal rational constraint
yields the restricted-domain existential rational constraint for the negated operator. -/
theorem not_forallRationalConstraint_iff {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) :
    ¬ forallRationalConstraint σ_op f g x ↔ existsRationalConstraint σ_op.neg f g x := by
  simp only [forallRationalConstraint, existsRationalConstraint, Set.mem_ofPred_eq, not_forall]
  constructor
  · rintro ⟨y, hy, hnot⟩
    exact ⟨y, hy, (σ_op.not_eval_iff _ _).1 hnot⟩
  · rintro ⟨y, hy, hneg⟩
    exact ⟨y, hy, (σ_op.not_eval_iff _ _).2 hneg⟩

/-- De Morgan quantifier duality: negating a restricted-domain existential rational constraint
yields the restricted-domain universal rational constraint for the negated relation operator. -/
theorem not_existsRationalConstraint_iff {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) :
    ¬ existsRationalConstraint σ_op f g x ↔ forallRationalConstraint σ_op.neg f g x := by
  simp only [existsRationalConstraint, forallRationalConstraint, Set.mem_ofPred_eq, not_exists,
    not_and]
  constructor
  · intro h y hy
    exact (σ_op.not_eval_iff _ _).1 (h y hy)
  · intro h y hy
    exact (σ_op.not_eval_iff _ _).2 (h y hy)

/-! ### Subsection 6.1: The problem with supposing non-zero denominators -/

/-- Subsection 6.1: On its domain `{z ∈ ℝ : z^2 ≠ 0}`, the universal
rational inequality `∀ x, 1 / x^2 ≥ 0` holds. -/
theorem sec6Example_restricted_forall :
    ∀ x ∈ {z : ℝ | z ^ 2 ≠ 0}, (1 / x ^ 2 : ℝ) ≥ 0 := by
  intro x _
  positivity

/-- The `1 / x^2 ≥ 0` benchmark expressed via `forallRationalConstraint` (`n = 0`, `f = 1`,
`g = X^2`) holds. -/
theorem sec6Example_forallRationalConstraint :
    forallRationalConstraint RelOp.ge 1 (X (Sum.inr ()) ^ 2) ![] := by
  intro x _
  simp only [map_one, map_pow, eval_X, Sum.elim_inr, RelOp.eval_ge, ge_iff_le]
  positivity

/-- Subsection 6.1: Applying the naive `Ā ∧ D ≠ 0` translation directly inside `∀ x` produces
`∀ x : ℝ, x^2 ≠ 0 ∧ 1 ≥ 0`, which is false (witnessed at `x = 0`). -/
theorem sec6Example_naive_forall_false :
    ¬ (∀ x : ℝ, x ^ 2 ≠ 0 ∧ (1 : ℝ) ≥ 0) := by
  intro h
  exact (h 0).1 (by norm_num)

/-- Subsection 6.1: Applying the same naive `Ā ∧ D ≠ 0` translation to the formal negation
`∃ x, 1 / x^2 < 0` produces `∃ x : ℝ, x^2 ≠ 0 ∧ 1 < 0`, which is also false. -/
theorem sec6Example_naive_exists_neg_false :
    ¬ (∃ x : ℝ, x ^ 2 ≠ 0 ∧ (1 : ℝ) < 0) := by
  rintro ⟨_, _, h⟩
  linarith

/-- Subsection 6.1 summary: While the restricted-domain universal
statement `∀ x ∈ {z : z^2 ≠ 0}, 1 / x^2 ≥ 0` is true, the naive conjunction rule `A ↦ Ā ∧ D ≠ 0`
maps both the statement and its formal negation simultaneously to `False`. -/
theorem sec6Example_naive_procedure_inconsistent :
    (∀ x ∈ {z : ℝ | z ^ 2 ≠ 0}, (1 / x ^ 2 : ℝ) ≥ 0) ∧
    ¬ (∀ x : ℝ, x ^ 2 ≠ 0 ∧ (1 : ℝ) ≥ 0) ∧
    ¬ (∃ x : ℝ, x ^ 2 ≠ 0 ∧ (1 : ℝ) < 0) :=
  ⟨sec6Example_restricted_forall, sec6Example_naive_forall_false,
    sec6Example_naive_exists_neg_false⟩

/-! ### Subsections 6.2 & 6.3: Existential quantification and denominators -/

/-- Subsection 6.3 (lines 722–727): Restricted-domain existential quantification over
`{z : g(x, z) ≠ 0}` is equivalent to unconditional existential quantification of the conjunction
`g(x, y) ≠ 0 ∧ (f(x, y) / g(x, y)) σ_op 0`. -/
theorem existsRationalConstraint_iff_conj {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) :
    existsRationalConstraint σ_op f g x ↔
      ∃ y : ℝ, MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g ≠ 0 ∧
        σ_op.eval (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f /
          MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g) 0 := by
  simp [existsRationalConstraint]

/-- **Equation (6.1)**: For all six relation operators `σ_op : RelOp`, the
restricted-domain existential rational constraint is equivalent to
`∃ y : ℝ, g(x, y) ≠ 0 ∧ (f(x, y) * g(x, y)) σ_op 0`. -/
theorem existsRationalConstraint_iff_mul {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) :
    existsRationalConstraint σ_op f g x ↔
      ∃ y : ℝ, MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g ≠ 0 ∧
        σ_op.eval (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f *
          MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g) 0 := by
  rw [existsRationalConstraint_iff_conj]
  refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
  exact σ_op.eval_div_zero_iff_mul_zero hy

/-- **Equation (6.2)**: For all six relation operators `σ_op : RelOp`, the
restricted-domain existential rational constraint is equivalent to
`∃ y : ℝ, (g(x, y) > 0 ∧ f(x, y) σ_op 0) ∨ (g(x, y) < 0 ∧ 0 σ_op f(x, y))`. -/
theorem existsRationalConstraint_iff_sign_split {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) :
    existsRationalConstraint σ_op f g x ↔
      ∃ y : ℝ,
        (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g > 0 ∧
          σ_op.eval (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f) 0) ∨
        (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g < 0 ∧
          σ_op.eval 0 (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f)) := by
  rw [existsRationalConstraint_iff_conj]
  exact exists_congr fun _ ↦ σ_op.eval_div_zero_iff_sign_split

/-! ### Subsections 6.4 & 6.5: Universal quantification, denominators, and resolution -/

/-- Subsection 6.4 (line 744): Restricted-domain universal quantification is equivalent to
unconditional universal quantification of the implication `g(x, y) ≠ 0 → (f / g) σ_op 0`. -/
theorem forallRationalConstraint_iff_imp {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) :
    forallRationalConstraint σ_op f g x ↔
      ∀ y : ℝ, MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g ≠ 0 →
        σ_op.eval (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f /
          MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g) 0 := by
  simp [forallRationalConstraint]

/-- Subsection 6.4 (line 745): Rewriting the implication `g(x, y) ≠ 0 → ...` as the disjunction
`¬ (g(x, y) ≠ 0) ∨ (f / g) σ_op 0`. -/
theorem forallRationalConstraint_iff_not_ne_or {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) :
    forallRationalConstraint σ_op f g x ↔
      ∀ y : ℝ, ¬ (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g ≠ 0) ∨
        σ_op.eval (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f /
          MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g) 0 := by
  rw [forallRationalConstraint_iff_imp]
  exact forall_congr' fun _ ↦ imp_iff_not_or

/-- Subsection 6.4 (line 746): Rewriting `¬ (g(x, y) ≠ 0)` as `g(x, y) = 0`. -/
theorem forallRationalConstraint_iff_eq_zero_or {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) :
    forallRationalConstraint σ_op f g x ↔
      ∀ y : ℝ, MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g = 0 ∨
        σ_op.eval (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f /
          MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g) 0 := by
  rw [forallRationalConstraint_iff_not_ne_or]
  simp only [not_ne_iff]

/-- **Equation (6.3)** (line 750): Universal product-clearing equivalence for all six relation
operators `σ_op : RelOp`. -/
theorem forallRationalConstraint_iff_mul {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) :
    forallRationalConstraint σ_op f g x ↔
      ∀ y : ℝ, MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g = 0 ∨
        σ_op.eval (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f *
          MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g) 0 := by
  rw [forallRationalConstraint_iff_imp]
  refine forall_congr' fun y ↦ ?_
  by_cases hy : MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g = 0
  · simp [hy]
  · simp [hy, σ_op.eval_div_zero_iff_mul_zero hy]

/-- **Equation (6.4)** (lines 754–756): Universal sign-splitting equivalence for all six relation
operators `σ_op : RelOp`. -/
theorem forallRationalConstraint_iff_sign_split {n : ℕ} (σ_op : RelOp)
    (f g : MvPolynomial (Fin n ⊕ Unit) ℝ) (x : Fin n → ℝ) :
    forallRationalConstraint σ_op f g x ↔
      ∀ y : ℝ, MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g = 0 ∨
        (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g > 0 ∧
          σ_op.eval (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f) 0) ∨
        (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g < 0 ∧
          σ_op.eval 0 (MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f)) := by
  rw [forallRationalConstraint_iff_imp]
  refine forall_congr' fun y ↦ ?_
  by_cases hy : MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g = 0
  · simp [hy]
  · simpa [hy] using σ_op.eval_div_zero_iff_sign_split
      (a := MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) f)
      (b := MvPolynomial.eval (Sum.elim x (fun _ ↦ y)) g)

/-- Subsection 6.5 (lines 763–778): Both universal polynomial translations of `∀ x, 1 / x^2 ≥ 0`
(`∀ x : ℝ, x^2 = 0 ∨ x^2 ≥ 0` and `∀ x : ℝ, x^2 = 0 ∨ (x^2 > 0 ∧ 1 ≥ 0)`) hold, whereas the
existential polynomial translation of its negation (`∃ x : ℝ, x^2 ≠ 0 ∧ x^2 < 0`) is false. -/
theorem sec6Example_resolved_summary :
    (∀ x : ℝ, x ^ 2 = 0 ∨ x ^ 2 ≥ 0) ∧
    (∀ x : ℝ, x ^ 2 = 0 ∨ (x ^ 2 > 0 ∧ (1 : ℝ) ≥ 0)) ∧
    ¬ (∃ x : ℝ, x ^ 2 ≠ 0 ∧ x ^ 2 < 0) := by
  refine ⟨fun x ↦ Or.inr (sq_nonneg x), fun x ↦ ?_, ?_⟩
  · by_cases hx : x ^ 2 = 0
    · exact Or.inl hx
    · exact Or.inr ⟨lt_of_le_of_ne (sq_nonneg x) (Ne.symm hx), by norm_num⟩
  · rintro ⟨x, _, hlt⟩
    linarith [sq_nonneg x]

/-! ### General multi-quantifier rational formulas, polynomial translations, and Real QE -/

/-- First-order formulas with `m` free real variables built from rational-function atoms
`(f / g) σ_op 0` (guarded by `g ≠ 0`), Boolean connectives, and restricted-domain existential and
universal quantifiers ranging over `{y ∈ ℝ : g(x, y) ≠ 0}`. -/
inductive RationalFormula : ℕ → Type
  | atom {m : ℕ} (σ_op : RelOp) (f g : MvPolynomial (Fin m) ℝ) : RationalFormula m
  | not {m : ℕ} (φ : RationalFormula m) : RationalFormula m
  | and {m : ℕ} (φ ψ : RationalFormula m) : RationalFormula m
  | or {m : ℕ} (φ ψ : RationalFormula m) : RationalFormula m
  | imp {m : ℕ} (φ ψ : RationalFormula m) : RationalFormula m
  | existsDom {m : ℕ} (g : MvPolynomial (Fin (m + 1)) ℝ)
      (φ : RationalFormula (m + 1)) : RationalFormula m
  | forallDom {m : ℕ} (g : MvPolynomial (Fin (m + 1)) ℝ)
      (φ : RationalFormula (m + 1)) : RationalFormula m

/-- Real semantics of a `RationalFormula` with restricted-domain quantification and guarded
division. -/
def RationalFormula.Realize : ∀ {m : ℕ}, RationalFormula m → (Fin m → ℝ) → Prop
  | _, .atom σ_op f g, x =>
    MvPolynomial.eval x g ≠ 0 ∧ σ_op.eval (MvPolynomial.eval x f / MvPolynomial.eval x g) 0
  | _, .not φ, x => ¬ φ.Realize x
  | _, .and φ ψ, x => φ.Realize x ∧ ψ.Realize x
  | _, .or φ ψ, x => φ.Realize x ∨ ψ.Realize x
  | _, .imp φ ψ, x => φ.Realize x → ψ.Realize x
  | _, .existsDom g φ, x =>
    ∃ y ∈ {z : ℝ | MvPolynomial.eval (Fin.snoc x z) g ≠ 0}, φ.Realize (Fin.snoc x y)
  | _, .forallDom g φ, x =>
    ∀ y ∈ {z : ℝ | MvPolynomial.eval (Fin.snoc x z) g ≠ 0}, φ.Realize (Fin.snoc x y)

@[simp]
theorem RationalFormula.realize_atom {m : ℕ} (σ_op : RelOp) (f g : MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) :
    (RationalFormula.atom σ_op f g).Realize x ↔
      MvPolynomial.eval x g ≠ 0 ∧ σ_op.eval (MvPolynomial.eval x f / MvPolynomial.eval x g) 0 :=
  by rfl

@[simp]
theorem RationalFormula.realize_not {m : ℕ} (φ : RationalFormula m) (x : Fin m → ℝ) :
    φ.not.Realize x ↔ ¬ φ.Realize x := by rfl

@[simp]
theorem RationalFormula.realize_and {m : ℕ} (φ ψ : RationalFormula m) (x : Fin m → ℝ) :
    (φ.and ψ).Realize x ↔ φ.Realize x ∧ ψ.Realize x := by rfl

@[simp]
theorem RationalFormula.realize_or {m : ℕ} (φ ψ : RationalFormula m) (x : Fin m → ℝ) :
    (φ.or ψ).Realize x ↔ φ.Realize x ∨ ψ.Realize x := by rfl

@[simp]
theorem RationalFormula.realize_imp {m : ℕ} (φ ψ : RationalFormula m) (x : Fin m → ℝ) :
    (φ.imp ψ).Realize x ↔ (φ.Realize x → ψ.Realize x) := by rfl

@[simp]
theorem RationalFormula.realize_existsDom {m : ℕ} (g : MvPolynomial (Fin (m + 1)) ℝ)
    (φ : RationalFormula (m + 1)) (x : Fin m → ℝ) :
    (RationalFormula.existsDom g φ).Realize x ↔
      ∃ y ∈ {z : ℝ | MvPolynomial.eval (Fin.snoc x z) g ≠ 0}, φ.Realize (Fin.snoc x y) :=
  by rfl

@[simp]
theorem RationalFormula.realize_forallDom {m : ℕ} (g : MvPolynomial (Fin (m + 1)) ℝ)
    (φ : RationalFormula (m + 1)) (x : Fin m → ℝ) :
    (RationalFormula.forallDom g φ).Realize x ↔
      ∀ y ∈ {z : ℝ | MvPolynomial.eval (Fin.snoc x z) g ≠ 0}, φ.Realize (Fin.snoc x y) :=
  by rfl

/-- Pure polynomial first-order formulas with `m` real variables and unrestricted quantifiers. -/
inductive PolyFormula : ℕ → Type
  | polyAtom {m : ℕ} (σ_op : RelOp) (p : MvPolynomial (Fin m) ℝ) : PolyFormula m
  | not {m : ℕ} (φ : PolyFormula m) : PolyFormula m
  | and {m : ℕ} (φ ψ : PolyFormula m) : PolyFormula m
  | or {m : ℕ} (φ ψ : PolyFormula m) : PolyFormula m
  | imp {m : ℕ} (φ ψ : PolyFormula m) : PolyFormula m
  | ex {m : ℕ} (φ : PolyFormula (m + 1)) : PolyFormula m
  | all {m : ℕ} (φ : PolyFormula (m + 1)) : PolyFormula m

/-- Standard unrestricted `ℝ`-semantics of a `PolyFormula`. -/
def PolyFormula.Realize : ∀ {m : ℕ}, PolyFormula m → (Fin m → ℝ) → Prop
  | _, .polyAtom σ_op p, x => σ_op.eval (MvPolynomial.eval x p) 0
  | _, .not φ, x => ¬ φ.Realize x
  | _, .and φ ψ, x => φ.Realize x ∧ ψ.Realize x
  | _, .or φ ψ, x => φ.Realize x ∨ ψ.Realize x
  | _, .imp φ ψ, x => φ.Realize x → ψ.Realize x
  | _, .ex φ, x => ∃ y : ℝ, φ.Realize (Fin.snoc x y)
  | _, .all φ, x => ∀ y : ℝ, φ.Realize (Fin.snoc x y)

@[simp]
theorem PolyFormula.realize_polyAtom {m : ℕ} (σ_op : RelOp) (p : MvPolynomial (Fin m) ℝ)
    (x : Fin m → ℝ) :
    (PolyFormula.polyAtom σ_op p).Realize x ↔ σ_op.eval (MvPolynomial.eval x p) 0 := by rfl

@[simp]
theorem PolyFormula.realize_not {m : ℕ} (φ : PolyFormula m) (x : Fin m → ℝ) :
    φ.not.Realize x ↔ ¬ φ.Realize x := by rfl

@[simp]
theorem PolyFormula.realize_and {m : ℕ} (φ ψ : PolyFormula m) (x : Fin m → ℝ) :
    (φ.and ψ).Realize x ↔ φ.Realize x ∧ ψ.Realize x := by rfl

@[simp]
theorem PolyFormula.realize_or {m : ℕ} (φ ψ : PolyFormula m) (x : Fin m → ℝ) :
    (φ.or ψ).Realize x ↔ φ.Realize x ∨ ψ.Realize x := by rfl

@[simp]
theorem PolyFormula.realize_imp {m : ℕ} (φ ψ : PolyFormula m) (x : Fin m → ℝ) :
    (φ.imp ψ).Realize x ↔ (φ.Realize x → ψ.Realize x) := by rfl

@[simp]
theorem PolyFormula.realize_ex {m : ℕ} (φ : PolyFormula (m + 1)) (x : Fin m → ℝ) :
    φ.ex.Realize x ↔ ∃ y : ℝ, φ.Realize (Fin.snoc x y) := by rfl

@[simp]
theorem PolyFormula.realize_all {m : ℕ} (φ : PolyFormula (m + 1)) (x : Fin m → ℝ) :
    φ.all.Realize x ↔ ∀ y : ℝ, φ.Realize (Fin.snoc x y) := by rfl

/-- Recursive product-clearing polynomial translation (`f * g` clearing, generalizing Equations
6.1 and 6.3 to arbitrary quantifier alternation structure). -/
noncomputable def RationalFormula.toPolyMul : ∀ {m : ℕ}, RationalFormula m → PolyFormula m
  | _, .atom σ_op f g => .and (.polyAtom .ne g) (.polyAtom σ_op (f * g))
  | _, .not φ => .not φ.toPolyMul
  | _, .and φ ψ => .and φ.toPolyMul ψ.toPolyMul
  | _, .or φ ψ => .or φ.toPolyMul ψ.toPolyMul
  | _, .imp φ ψ => .imp φ.toPolyMul ψ.toPolyMul
  | _, .existsDom g φ => .ex (.and (.polyAtom .ne g) φ.toPolyMul)
  | _, .forallDom g φ => .all (.or (.polyAtom .eq g) φ.toPolyMul)

/-- Recursive sign-splitting polynomial translation (splitting on `g > 0` vs `g < 0`, generalizing
Equations 6.2 and 6.4 to arbitrary quantifier alternation structure). -/
noncomputable def RationalFormula.toPolySign : ∀ {m : ℕ}, RationalFormula m → PolyFormula m
  | _, .atom σ_op f g =>
    .or (.and (.polyAtom .gt g) (.polyAtom σ_op f))
      (.and (.polyAtom .lt g) (.polyAtom σ_op (-f)))
  | _, .not φ => .not φ.toPolySign
  | _, .and φ ψ => .and φ.toPolySign ψ.toPolySign
  | _, .or φ ψ => .or φ.toPolySign ψ.toPolySign
  | _, .imp φ ψ => .imp φ.toPolySign ψ.toPolySign
  | _, .existsDom g φ => .ex (.and (.polyAtom .ne g) φ.toPolySign)
  | _, .forallDom g φ => .all (.or (.polyAtom .eq g) φ.toPolySign)

private lemma eval_neg_zero_iff (σ_op : RelOp) (a : ℝ) :
    σ_op.eval (-a) 0 ↔ σ_op.eval 0 a := by
  cases σ_op with
  | eq => simp [eq_comm]
  | ne => simp [eq_comm]
  | gt => simp
  | lt => simp
  | le => simp
  | ge => simp

/-- Exact semantic preservation of the recursive product-clearing translation `toPolyMul` for any
quantifier structure. -/
theorem RationalFormula.toPolyMul_realize_iff {m : ℕ} (φ : RationalFormula m) (x : Fin m → ℝ) :
    φ.toPolyMul.Realize x ↔ φ.Realize x := by
  induction φ with
  | atom σ_op f g =>
    simp only [toPolyMul, PolyFormula.realize_and, PolyFormula.realize_polyAtom, RelOp.eval_ne,
      map_mul, realize_atom]
    exact and_congr_right fun hg ↦ (σ_op.eval_div_zero_iff_mul_zero hg).symm
  | not φ ih => simp [toPolyMul, ih]
  | and φ ψ ihφ ihψ => simp [toPolyMul, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [toPolyMul, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp [toPolyMul, ihφ, ihψ]
  | existsDom g φ ih =>
    simp only [toPolyMul, PolyFormula.realize_ex, PolyFormula.realize_and,
      PolyFormula.realize_polyAtom, RelOp.eval_ne, realize_existsDom, Set.mem_ofPred_eq]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ ih (Fin.snoc x y)
  | forallDom g φ ih =>
    simp only [toPolyMul, PolyFormula.realize_all, PolyFormula.realize_or,
      PolyFormula.realize_polyAtom, RelOp.eval_eq, realize_forallDom, Set.mem_ofPred_eq]
    refine forall_congr' fun y ↦ ?_
    rw [ih (Fin.snoc x y)]
    by_cases hg : MvPolynomial.eval (Fin.snoc x y) g = 0 <;> simp [hg]

/-- Exact semantic preservation of the recursive sign-splitting translation `toPolySign` for any
quantifier structure. -/
theorem RationalFormula.toPolySign_realize_iff {m : ℕ} (φ : RationalFormula m) (x : Fin m → ℝ) :
    φ.toPolySign.Realize x ↔ φ.Realize x := by
  induction φ with
  | atom σ_op f g =>
    simp only [toPolySign, PolyFormula.realize_or, PolyFormula.realize_and,
      PolyFormula.realize_polyAtom, RelOp.eval_gt, RelOp.eval_lt, map_neg, eval_neg_zero_iff,
      realize_atom]
    exact σ_op.eval_div_zero_iff_sign_split.symm
  | not φ ih => simp [toPolySign, ih]
  | and φ ψ ihφ ihψ => simp [toPolySign, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [toPolySign, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp [toPolySign, ihφ, ihψ]
  | existsDom g φ ih =>
    simp only [toPolySign, PolyFormula.realize_ex, PolyFormula.realize_and,
      PolyFormula.realize_polyAtom, RelOp.eval_ne, realize_existsDom, Set.mem_ofPred_eq]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ ih (Fin.snoc x y)
  | forallDom g φ ih =>
    simp only [toPolySign, PolyFormula.realize_all, PolyFormula.realize_or,
      PolyFormula.realize_polyAtom, RelOp.eval_eq, realize_forallDom, Set.mem_ofPred_eq]
    refine forall_congr' fun y ↦ ?_
    rw [ih (Fin.snoc x y)]
    by_cases hg : MvPolynomial.eval (Fin.snoc x y) g = 0 <;> simp [hg]

/-- Every `PolyFormula` translates to an equivalent `BoundedFormula` over the first-order language
of ordered rings `Language.ring.sum Language.order` with real parameters. -/
theorem PolyFormula.exists_boundedFormula_realize_iff {m : ℕ} (ψ : PolyFormula m) :
    ∃ θ : (Language.ring.sum Language.order).BoundedFormula ℝ m,
      ∀ x : Fin m → ℝ, θ.Realize id x ↔ ψ.Realize x := by
  induction ψ with
  | @polyAtom m σ_op p =>
    obtain ⟨t, ht⟩ := p.exists_term_realize_eq_eval (L := Language.order)
    obtain ⟨z, hz⟩ := (0 : MvPolynomial (Fin m) ℝ).exists_term_realize_eq_eval
      (L := Language.order)
    cases σ_op with
    | eq =>
      refine ⟨t.bdEqual z, fun x ↦ ?_⟩
      simp [ht x, hz x]
    | ne =>
      refine ⟨(t.bdEqual z).not, fun x ↦ ?_⟩
      simp [ht x, hz x]
    | le =>
      refine ⟨Language.leSymb.boundedFormula₂ t z, fun x ↦ ?_⟩
      simp [ht x, hz x]
    | ge =>
      refine ⟨Language.leSymb.boundedFormula₂ z t, fun x ↦ ?_⟩
      simp [ht x, hz x]
    | gt =>
      refine ⟨(Language.leSymb.boundedFormula₂ t z).not, fun x ↦ ?_⟩
      simp [ht x, hz x]
    | lt =>
      refine ⟨(Language.leSymb.boundedFormula₂ z t).not, fun x ↦ ?_⟩
      simp [ht x, hz x]
  | not ψ ih =>
    obtain ⟨θ, hθ⟩ := ih
    exact ⟨θ.not, fun x ↦ by simp [hθ x]⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨θ₁, hθ₁⟩ := ih₁
    obtain ⟨θ₂, hθ₂⟩ := ih₂
    exact ⟨θ₁ ⊓ θ₂, fun x ↦ by simp [hθ₁ x, hθ₂ x]⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨θ₁, hθ₁⟩ := ih₁
    obtain ⟨θ₂, hθ₂⟩ := ih₂
    exact ⟨θ₁ ⊔ θ₂, fun x ↦ by simp [hθ₁ x, hθ₂ x]⟩
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨θ₁, hθ₁⟩ := ih₁
    obtain ⟨θ₂, hθ₂⟩ := ih₂
    exact ⟨θ₁.imp θ₂, fun x ↦ by simp [hθ₁ x, hθ₂ x]⟩
  | ex ψ ih =>
    obtain ⟨θ, hθ⟩ := ih
    exact ⟨θ.ex, fun x ↦ by simp [hθ]⟩
  | all ψ ih =>
    obtain ⟨θ, hθ⟩ := ih
    exact ⟨θ.all, fun x ↦ by simp [hθ]⟩

/-- The solution set `{x ∈ ℝ^m : φ.Realize x}` of any multi-quantifier `RationalFormula` is
semialgebraic (`TauCeti.IsSemialgebraic`). -/
theorem RationalFormula.isSemialgebraic_setOf_realize {m : ℕ} (φ : RationalFormula m) :
    IsSemialgebraic {x : Fin m → ℝ | φ.Realize x} := by
  obtain ⟨θ, hθ⟩ := φ.toPolyMul.exists_boundedFormula_realize_iff
  convert θ.toFormula.isSemialgebraic_setOf_realize_sumElim (id : ℝ → ℝ) using 1
  ext x
  simp only [Set.mem_ofPred_eq, BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  rw [hθ x, φ.toPolyMul_realize_iff x]

/-- **Real Quantifier Elimination for Rational-Function Formulas**: Every `RationalFormula` in
`m` free real variables with arbitrary restricted-domain quantifier alternations is equivalent
over `ℝ` to a quantifier-free first-order polynomial formula in `Language.ring.sum Language.order`
with real parameters. -/
theorem RationalFormula.exists_isQF_realize_iff {m : ℕ} (φ : RationalFormula m) :
    ∃ ψ : (Language.ring.sum Language.order).Formula (ℝ ⊕ Fin m),
      ψ.IsQF ∧ ∀ x : Fin m → ℝ, φ.Realize x ↔ ψ.Realize (Sum.elim id x) := by
  obtain ⟨θ, hθ⟩ := φ.toPolyMul.exists_boundedFormula_realize_iff
  obtain ⟨ψ, hψQF, hψ⟩ := TauCeti.exists_isQF_realize_iff θ.toFormula
  refine ⟨ψ, hψQF, fun x ↦ ?_⟩
  rw [← φ.toPolyMul_realize_iff x, ← hθ x, ← hψ x, BoundedFormula.realize_toFormula,
    Sum.elim_comp_inl, Sum.elim_comp_inr]

end Papers.arxiv_2312_16210
