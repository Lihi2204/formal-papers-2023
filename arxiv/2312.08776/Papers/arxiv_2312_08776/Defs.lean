module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunjing Ge, "Approximate Integer Solution
   Counts over Linear Arithmetic Constraints", arXiv:2312.08776,
   https://arxiv.org/abs/2312.08776. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Arithmetic Constraints, Polytopes, and Lattice Points

This module formalizes the foundational definitions from Section 2.1 (Notations and Preliminaries,
`main.tex:202-236`) of Cunjing Ge, *"Approximate Integer Solution Counts over Linear Arithmetic
Constraints"* (`arXiv:2312.08776`).

## Main definitions

* `Papers.arxiv_2312_08776.ConstraintOp`: comparison operators `<, ≤, >, ≥, =` (Definition 1).
* `Papers.arxiv_2312_08776.LinearConstraint`: a linear constraint `a₁x₁ + ... + aₙxₙ op b`
  (Definition 1, `main.tex:204-207`).
* `Papers.arxiv_2312_08776.LinearSystem`: a finite system `A x ≤ b` cutting out an
  `n`-dimensional polytope `P = {x ∈ ℝⁿ : A x ≤ b}` (Definition 2, `main.tex:214-217`).
* `Papers.arxiv_2312_08776.halfSpace`, `unitCube`, `roundingCell`, `roundVec`,
  `euclideanBall`: geometric notations from Definition 3 (`main.tex:227-236`) and rounding from
  Section 3.1 (`main.tex:328-329`).
* `Papers.arxiv_2312_08776.latticePoints`, `latticeCount`: integer solutions `P ∩ ℤⁿ` and their
  cardinality `|P ∩ ℤⁿ|` (`main.tex:219-222`).

## Main results

* `Papers.arxiv_2312_08776.exists_linearSystem_eq_latticePoints`: any finite family of
  integer-coefficient linear constraints (over `<, ≤, >, ≥, =`) has the same integer solutions as
  a `≤`-system `A x ≤ b` (`main.tex:209`).
* `Papers.arxiv_2312_08776.LinearSystem.isHPolytope_of_isBounded` and
  `LinearSystem.isPolytope_of_isBounded`: every bounded `LinearSystem.polytope` is a compact
  convex polytope in the sense of `Cslib.Polyhedra.IsHPolytope` / `Cslib.Polyhedra.IsPolytope`.
* `Papers.arxiv_2312_08776.latticePoints_finite_of_isBounded`: bounded sets in `ℝⁿ` contain
  finitely many lattice points.
* `Papers.arxiv_2312_08776.volume_unitCube`, `volume_roundingCell`,
  `pairwise_disjoint_roundingCell`, `roundVec_eq_iff`: exact Lebesgue measure and tiling
  properties of unit cubes and rounding cells.
-/

public section

namespace Papers.arxiv_2312_08776

open MeasureTheory Set Finset
open scoped Matrix

/-- Comparison operators for linear arithmetic constraints: `<`, `≤`, `>`, `≥`, `=`
(Definition 1, `main.tex:204-207`). -/
inductive ConstraintOp : Type
  | lt
  | le
  | gt
  | ge
  | eq
  deriving DecidableEq, Repr

/-- Evaluation of a comparison operator on real numbers. -/
def ConstraintOp.eval : ConstraintOp → ℝ → ℝ → Prop
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => a > b
  | .ge, a, b => a ≥ b
  | .eq, a, b => a = b

/-- A linear constraint `a₁ x₁ + ... + aₙ xₙ op b` over `n` real variables
(Definition 1, `main.tex:204-207`). -/
@[ext]
structure LinearConstraint (n : ℕ) : Type where
  /-- Coefficient vector `(a₁, ..., aₙ)`. -/
  coeffs : Fin n → ℝ
  /-- Comparison operator in `{<, ≤, >, ≥, =}`. -/
  op : ConstraintOp
  /-- Constant right-hand side `b`. -/
  rhs : ℝ

/-- Satisfaction of a linear constraint by a point `x ∈ ℝⁿ`. -/
def LinearConstraint.Satisfies {n : ℕ} (c : LinearConstraint n) (x : Fin n → ℝ) : Prop :=
  c.op.eval (dotProduct c.coeffs x) c.rhs

/-- Integrality of all coefficients and the right-hand side of a linear constraint. -/
def LinearConstraint.IsIntegral {n : ℕ} (c : LinearConstraint n) : Prop :=
  (∀ j : Fin n, ∃ k : ℤ, c.coeffs j = k) ∧ ∃ k : ℤ, c.rhs = k

/-- Canonical embedding `ℤⁿ → ℝⁿ` sending each integer coordinate to its real cast. -/
@[expose] def intCastVec {n : ℕ} (p : Fin n → ℤ) : Fin n → ℝ :=
  fun j ↦ (p j : ℝ)

theorem intCastVec_apply {n : ℕ} (p : Fin n → ℤ) (j : Fin n) :
    intCastVec p j = (p j : ℝ) :=
  rfl

theorem intCastVec_injective {n : ℕ} : Function.Injective (intCastVec (n := n)) := by
  intro p q h
  ext j
  exact Int.cast_injective (congrFun h j)

/-- A closed half-space `h = {x ∈ ℝⁿ : a · x ≤ b}` (Definition 3, `main.tex:230-231`). -/
def halfSpace {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) :=
  {x | dotProduct a x ≤ b}

theorem mem_halfSpace {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {x : Fin n → ℝ} :
    x ∈ halfSpace a b ↔ dotProduct a x ≤ b :=
  Iff.rfl

/-- An affine linear functional `x ↦ a · x - b` associated with a half-space. -/
noncomputable def halfSpaceAffine {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
  ({ toFun := fun x ↦ dotProduct a x
     map_add' := fun x y ↦ dotProduct_add a x y
     map_smul' := fun r x ↦ dotProduct_smul r a x } : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap -
    AffineMap.const ℝ (Fin n → ℝ) b

theorem halfSpaceAffine_apply {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    halfSpaceAffine a b x = dotProduct a x - b := by
  simp [halfSpaceAffine]

theorem mem_halfSpace_iff_affine_le_zero {n : ℕ} {a : Fin n → ℝ} {b : ℝ} {x : Fin n → ℝ} :
    x ∈ halfSpace a b ↔ halfSpaceAffine a b x ≤ 0 := by
  rw [mem_halfSpace, halfSpaceAffine_apply, sub_nonpos]

theorem isClosed_halfSpace {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : IsClosed (halfSpace a b) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ dotProduct a x) := by
    unfold dotProduct
    fun_prop
  exact isClosed_le hcont continuous_const

@[measurability]
theorem measurableSet_halfSpace {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    MeasurableSet (halfSpace a b) :=
  (isClosed_halfSpace a b).measurableSet

theorem convex_halfSpace {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : Convex ℝ (halfSpace a b) := by
  intro x hx y hy s t hs ht hst
  rw [mem_halfSpace] at hx hy ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hsx : s * dotProduct a x ≤ s * b := mul_le_mul_of_nonneg_left hx hs
  have hty : t * dotProduct a y ≤ t * b := mul_le_mul_of_nonneg_left hy ht
  linarith [show s * b + t * b = b by rw [← add_mul, hst, one_mul]]

/-- A finite system of `m` linear inequalities `A x ≤ b` in `ℝⁿ`
(Definition 2, `main.tex:214-217`). -/
@[ext]
structure LinearSystem (m n : ℕ) : Type where
  /-- The `m × n` constraint matrix `A = (A₁, ..., Aₘ)ᵀ`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- The right-hand-side threshold vector `b ∈ ℝᵐ`. -/
  b : Fin m → ℝ

/-- The `i`-th half-space `hᵢ = {x ∈ ℝⁿ : Aᵢ · x ≤ bᵢ}` of a linear system
(Definition 3, `main.tex:230-231`). -/
def LinearSystem.facetHalfSpace {m n : ℕ} (S : LinearSystem m n) (i : Fin m) : Set (Fin n → ℝ) :=
  halfSpace (S.A i) (S.b i)

/-- The polytope `P = {x ∈ ℝⁿ : A x ≤ b}` defined by a linear system
(Definition 2, `main.tex:214-217`). -/
def LinearSystem.polytope {m n : ℕ} (S : LinearSystem m n) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin m, (S.A *ᵥ x) i ≤ S.b i}

theorem LinearSystem.mem_polytope {m n : ℕ} {S : LinearSystem m n} {x : Fin n → ℝ} :
    x ∈ S.polytope ↔ ∀ i : Fin m, dotProduct (S.A i) x ≤ S.b i := by
  simp [LinearSystem.polytope, Matrix.mulVec]

/-- Characterization `P = h₁ ∩ ... ∩ hₘ` (Definition 3, `main.tex:231`). -/
theorem LinearSystem.polytope_eq_iInter_halfSpace {m n : ℕ} (S : LinearSystem m n) :
    S.polytope = ⋂ i : Fin m, S.facetHalfSpace i := by
  ext x
  simp [LinearSystem.mem_polytope, LinearSystem.facetHalfSpace, mem_halfSpace]

theorem LinearSystem.isClosed_polytope {m n : ℕ} (S : LinearSystem m n) :
    IsClosed S.polytope := by
  rw [S.polytope_eq_iInter_halfSpace]
  exact isClosed_iInter fun i ↦ isClosed_halfSpace (S.A i) (S.b i)

@[measurability]
theorem LinearSystem.measurableSet_polytope {m n : ℕ} (S : LinearSystem m n) :
    MeasurableSet S.polytope :=
  S.isClosed_polytope.measurableSet

theorem LinearSystem.convex_polytope {m n : ℕ} (S : LinearSystem m n) :
    Convex ℝ S.polytope := by
  rw [S.polytope_eq_iInter_halfSpace]
  exact convex_iInter fun i ↦ convex_halfSpace (S.A i) (S.b i)

/-- Every bounded polytope `P = {x ∈ ℝⁿ : A x ≤ b}` is a bounded H-polytope in the sense of
`Cslib.Polyhedra.IsHPolytope`. -/
theorem LinearSystem.isHPolytope_of_isBounded {m n : ℕ} (S : LinearSystem m n)
    (hB : Bornology.IsBounded S.polytope) : Cslib.Polyhedra.IsHPolytope S.polytope := by
  refine ⟨hB, Set.range fun i : Fin m ↦ halfSpaceAffine (S.A i) (S.b i), Set.finite_range _, ?_⟩
  ext x
  simp only [LinearSystem.mem_polytope, Set.mem_ofPred_eq, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, halfSpaceAffine_apply, sub_nonpos]

/-- By the Weyl–Minkowski theorem (`Cslib.Polyhedra.isHPolytope_iff_isVPolytope`), every bounded
`LinearSystem.polytope` is a compact convex V-polytope (`Cslib.Polyhedra.IsPolytope`). -/
theorem LinearSystem.isPolytope_of_isBounded {m n : ℕ} (S : LinearSystem m n)
    (hB : Bornology.IsBounded S.polytope) : Cslib.Polyhedra.IsPolytope S.polytope :=
  (Cslib.Polyhedra.isHPolytope_iff_isVPolytope (E := Fin n → ℝ)).mp
    (S.isHPolytope_of_isBounded hB)

theorem LinearSystem.isCompact_of_isBounded {m n : ℕ} (S : LinearSystem m n)
    (hB : Bornology.IsBounded S.polytope) : IsCompact S.polytope :=
  (S.isPolytope_of_isBounded hB).isCompact

theorem LinearSystem.volume_lt_top_of_isBounded {m n : ℕ} (S : LinearSystem m n)
    (hB : Bornology.IsBounded S.polytope) : volume S.polytope < ⊤ :=
  (S.isCompact_of_isBounded hB).measure_lt_top

/-- Integer lattice points inside a set `P ⊆ ℝⁿ`, modeling `P ∩ ℤⁿ` (`main.tex:219-222`). -/
def latticePoints {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℤ) :=
  {p | intCastVec p ∈ P}

theorem mem_latticePoints {n : ℕ} {P : Set (Fin n → ℝ)} {p : Fin n → ℤ} :
    p ∈ latticePoints P ↔ intCastVec p ∈ P :=
  Iff.rfl

@[gcongr]
theorem latticePoints_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (h : P ⊆ Q) :
    latticePoints P ⊆ latticePoints Q :=
  fun _ hp ↦ h hp

theorem latticePoints_inter {n : ℕ} (P Q : Set (Fin n → ℝ)) :
    latticePoints (P ∩ Q) = latticePoints P ∩ latticePoints Q := by
  ext p
  rfl

/-- Number of integer lattice points `|P ∩ ℤⁿ|` inside `P ⊆ ℝⁿ` (`main.tex:222`). -/
noncomputable def latticeCount {n : ℕ} (P : Set (Fin n → ℝ)) : ℕ :=
  (latticePoints P).ncard

/-- Any bounded subset of `ℝⁿ` contains only finitely many integer lattice points. -/
theorem latticePoints_finite_of_isBounded {n : ℕ} {P : Set (Fin n → ℝ)}
    (hB : Bornology.IsBounded P) : (latticePoints P).Finite := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  let B : ℤ := ⌈max R 0⌉
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-B) B
  refine (box.finite_toSet).subset fun p hp ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro j
  have hmem : intCastVec p ∈ Metric.closedBall (0 : Fin n → ℝ) R := hR hp
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hj : |(p j : ℝ)| ≤ R := (norm_le_pi_norm (intCastVec p) j).trans hmem
  have hj' : |(p j : ℝ)| ≤ max R 0 := hj.trans (le_max_left R 0)
  have hle : (p j : ℝ) ≤ B := (le_abs_self _).trans (hj'.trans (Int.le_ceil _))
  have hge : (-B : ℝ) ≤ (p j : ℝ) := by
    have := (neg_le_abs (p j : ℝ)).trans (by linarith [hj', Int.le_ceil (max R 0)])
    linarith [neg_le.mp (neg_le_of_abs_le hj'), Int.le_ceil (max R 0)]
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast hge, by exact_mod_cast hle⟩

theorem latticeCount_mono {n : ℕ} {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q)
    (hQ : (latticePoints Q).Finite) : latticeCount P ≤ latticeCount Q :=
  Set.ncard_le_ncard (latticePoints_mono hPQ) hQ

theorem latticeCount_pos_of_nonempty {n : ℕ} {P : Set (Fin n → ℝ)}
    (hfin : (latticePoints P).Finite) (hne : (latticePoints P).Nonempty) :
    0 < latticeCount P :=
  Set.ncard_pos hfin |>.mpr hne

theorem latticeCount_eq_toFinset_card {n : ℕ} {P : Set (Fin n → ℝ)}
    (hfin : (latticePoints P).Finite) : latticeCount P = hfin.toFinset.card :=
  Set.ncard_eq_toFinset_card _ hfin

theorem latticeCount_eq_card_finset {n : ℕ} {P : Set (Fin n → ℝ)} {S : Finset (Fin n → ℤ)}
    (h : latticePoints P = S) : latticeCount P = S.card := by
  rw [latticeCount, h, Set.ncard_coe_finset]

/-- Auxiliary conversion of one integer linear constraint into 1 or 2 `≤`-constraints. -/
private def constraintToLePairs {n : ℕ} (c : LinearConstraint n) : List ((Fin n → ℝ) × ℝ) :=
  match c.op with
  | .le => [(c.coeffs, c.rhs)]
  | .lt => [(c.coeffs, c.rhs - 1)]
  | .ge => [(-c.coeffs, -c.rhs)]
  | .gt => [(-c.coeffs, -c.rhs - 1)]
  | .eq => [(c.coeffs, c.rhs), (-c.coeffs, -c.rhs)]

private theorem dotProduct_intCastVec_eq_int {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ j : Fin n, ∃ k : ℤ, a j = k) (p : Fin n → ℤ) :
    ∃ z : ℤ, dotProduct a (intCastVec p) = z := by
  choose f hf using ha
  refine ⟨∑ j : Fin n, f j * p j, ?_⟩
  simp [dotProduct, intCastVec, hf]

private theorem satisfies_iff_constraintToLePairs {n : ℕ} {c : LinearConstraint n}
    (hc : c.IsIntegral) (p : Fin n → ℤ) :
    c.Satisfies (intCastVec p) ↔
      ∀ ab ∈ constraintToLePairs c, intCastVec p ∈ halfSpace ab.1 ab.2 := by
  obtain ⟨z, hz⟩ := dotProduct_intCastVec_eq_int hc.1 p
  obtain ⟨b, hb⟩ := hc.2
  cases h : c.op with
  | le =>
    simp [LinearConstraint.Satisfies, ConstraintOp.eval, constraintToLePairs, h, mem_halfSpace]
  | lt =>
    simp only [LinearConstraint.Satisfies, ConstraintOp.eval, constraintToLePairs, h,
      List.mem_singleton, forall_eq, mem_halfSpace, hz, hb]
    have hlt : (z : ℝ) < (b : ℝ) ↔ z < b := Int.cast_lt
    have hle : (z : ℝ) ≤ (b : ℝ) - 1 ↔ z ≤ b - 1 := by exact_mod_cast Iff.rfl
    rw [hlt, hle]
    omega
  | ge =>
    simp only [LinearConstraint.Satisfies, ConstraintOp.eval, constraintToLePairs, h,
      List.mem_singleton, forall_eq, mem_halfSpace, neg_dotProduct, neg_le_neg_iff]
  | gt =>
    simp only [LinearConstraint.Satisfies, ConstraintOp.eval, constraintToLePairs, h,
      List.mem_singleton, forall_eq, mem_halfSpace, neg_dotProduct, hz, hb]
    have hgt : (z : ℝ) > (b : ℝ) ↔ b < z := Int.cast_lt
    have hle : -(z : ℝ) ≤ -(b : ℝ) - 1 ↔ -z ≤ -b - 1 := by exact_mod_cast Iff.rfl
    rw [hgt, hle]
    omega
  | eq =>
    simp only [LinearConstraint.Satisfies, ConstraintOp.eval, constraintToLePairs, h,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, mem_halfSpace,
      neg_dotProduct, neg_le_neg_iff]
    exact le_antisymm_iff

/-- Without loss of generality (`main.tex:209`), any finite list of integer linear constraints
using `<, ≤, >, ≥, =` has the exact same integer solutions as a `≤`-system `A x ≤ b`. -/
theorem exists_linearSystem_eq_latticePoints {n : ℕ} (cs : List (LinearConstraint n))
    (hcs : ∀ c ∈ cs, c.IsIntegral) :
    ∃ (m : ℕ) (S : LinearSystem m n),
      latticePoints S.polytope = {p : Fin n → ℤ | ∀ c ∈ cs, c.Satisfies (intCastVec p)} := by
  let pairs := cs.flatMap constraintToLePairs
  refine ⟨pairs.length,
    ⟨Matrix.of fun i j ↦ (pairs.get i).1 j, fun i ↦ (pairs.get i).2⟩, ?_⟩
  ext p
  simp only [mem_latticePoints, LinearSystem.mem_polytope, Set.mem_ofPred_eq]
  constructor
  · intro h c hc
    rw [satisfies_iff_constraintToLePairs (hcs c hc) p]
    intro ab hab
    have hmem : ab ∈ pairs := List.mem_flatMap.mpr ⟨c, hc, hab⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hrow : Matrix.of (fun i j ↦ (pairs.get i).1 j) i = (pairs.get i).1 := by
      ext j
      rfl
    rw [mem_halfSpace, ← hi, ← hrow]
    exact h i
  · intro h i
    have hmem : pairs.get i ∈ pairs := List.get_mem pairs i
    obtain ⟨c, hc, hab⟩ := List.mem_flatMap.mp hmem
    have hsat := (satisfies_iff_constraintToLePairs (hcs c hc) p).mp (h c hc) _ hab
    have hrow : Matrix.of (fun i j ↦ (pairs.get i).1 j) i = (pairs.get i).1 := by
      ext j
      rfl
    rw [hrow]
    exact hsat

/-- The closed unit cube `C(x) = ∏ⱼ [xⱼ - 1/2, xⱼ + 1/2]` centered at `x ∈ ℝⁿ`
(Definition 3, `main.tex:233`, and `main.tex:386`). -/
noncomputable def unitCube {n : ℕ} (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun j ↦ Set.Icc (x j - 1 / 2) (x j + 1 / 2)

theorem mem_unitCube {n : ℕ} {x y : Fin n → ℝ} :
    y ∈ unitCube x ↔ ∀ j : Fin n, x j - 1 / 2 ≤ y j ∧ y j ≤ x j + 1 / 2 := by
  simp only [unitCube, Set.mem_univ_pi, Set.mem_Icc]

theorem isClosed_unitCube {n : ℕ} (x : Fin n → ℝ) : IsClosed (unitCube x) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

theorem isCompact_unitCube {n : ℕ} (x : Fin n → ℝ) : IsCompact (unitCube x) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

@[measurability]
theorem measurableSet_unitCube {n : ℕ} (x : Fin n → ℝ) : MeasurableSet (unitCube x) :=
  (isClosed_unitCube x).measurableSet

@[simp]
theorem volume_unitCube {n : ℕ} (x : Fin n → ℝ) : volume (unitCube x) = 1 := by
  rw [unitCube, volume_pi_pi]
  simp only [Real.volume_Icc]
  have hsub : ∀ j : Fin n, x j + 1 / 2 - (x j - 1 / 2) = 1 := fun j ↦ by ring
  simp_rw [hsub]
  simp

/-- Coordinatewise nearest-integer rounding `[x] = ([x₁], ..., [xₙ])` (`main.tex:328-329`). -/
noncomputable def roundVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℤ :=
  fun j ↦ round (x j)

@[simp]
theorem roundVec_intCastVec {n : ℕ} (p : Fin n → ℤ) : roundVec (intCastVec p) = p := by
  ext j
  simp [roundVec, intCastVec]

/-- The half-open rounding cell `{y ∈ ℝⁿ : [y] = p} = ∏ⱼ [pⱼ - 1/2, pⱼ + 1/2)` centered at an
integer lattice point `p ∈ ℤⁿ`. -/
noncomputable def roundingCell {n : ℕ} (p : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun j ↦ Set.Ico ((p j : ℝ) - 1 / 2) ((p j : ℝ) + 1 / 2)

theorem mem_roundingCell {n : ℕ} {p : Fin n → ℤ} {y : Fin n → ℝ} :
    y ∈ roundingCell p ↔ ∀ j : Fin n, (p j : ℝ) - 1 / 2 ≤ y j ∧ y j < (p j : ℝ) + 1 / 2 := by
  simp only [roundingCell, Set.mem_univ_pi, Set.mem_Ico]

theorem roundVec_eq_iff {n : ℕ} {y : Fin n → ℝ} {p : Fin n → ℤ} :
    roundVec y = p ↔ y ∈ roundingCell p := by
  simp only [roundVec, funext_iff, round_eq_iff, roundingCell, mem_univ_pi, Set.mem_Ico]

theorem preimage_roundVec_singleton {n : ℕ} (p : Fin n → ℤ) :
    roundVec ⁻¹' {p} = roundingCell p := by
  ext y
  exact roundVec_eq_iff

theorem roundingCell_subset_unitCube {n : ℕ} (p : Fin n → ℤ) :
    roundingCell p ⊆ unitCube (intCastVec p) := by
  intro y hy
  rw [mem_unitCube]
  intro j
  have hj := (mem_roundingCell.mp hy) j
  exact ⟨hj.1, hj.2.le⟩

@[measurability]
theorem measurableSet_roundingCell {n : ℕ} (p : Fin n → ℤ) :
    MeasurableSet (roundingCell p) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

@[simp]
theorem volume_roundingCell {n : ℕ} (p : Fin n → ℤ) : volume (roundingCell p) = 1 := by
  rw [roundingCell, volume_pi_pi]
  simp only [Real.volume_Ico]
  have hsub : ∀ j : Fin n, ((p j : ℝ) + 1 / 2) - ((p j : ℝ) - 1 / 2) = 1 := fun j ↦ by ring
  simp_rw [hsub]
  simp

theorem pairwise_disjoint_roundingCell {n : ℕ} :
    Pairwise (Function.onFun Disjoint (roundingCell (n := n))) := by
  intro p q hpq
  rw [Function.onFun, Set.disjoint_left]
  intro y hyp hyq
  have hp : roundVec y = p := roundVec_eq_iff.mpr hyp
  have hq : roundVec y = q := roundVec_eq_iff.mpr hyq
  exact hpq (hp.symm.trans hq)

/-- The open Euclidean ball `B(x, r)` centered at `x ∈ ℝⁿ` of radius `r`
(Definition 3, `main.tex:234`). -/
def euclideanBall {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {y | dist (WithLp.toLp 2 y) (WithLp.toLp 2 x) < r}

theorem mem_euclideanBall {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} :
    y ∈ euclideanBall x r ↔ dist (WithLp.toLp 2 y) (WithLp.toLp 2 x) < r :=
  Iff.rfl

end Papers.arxiv_2312_08776

end
