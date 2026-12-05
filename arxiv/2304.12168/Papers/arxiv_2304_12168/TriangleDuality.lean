module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chun Lau and Bahman Kalantari,
"On the Performance of a Novel Class of Linear System Solvers and Comparison with
State-of-The-Art Algorithms", arXiv:2304.12168 (v1), https://arxiv.org/abs/2304.12168.
Original paper copyright (c) 2023 Chun Lau and Bahman Kalantari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2304_12168.ApproxSolutions

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Triangle Algorithm Pivots, Segment Projection, and Distance Duality

This module formalizes Definition 6, Proposition 2, and Theorem 4 of Section 4.1 (`\label{sec2.1}`,
*"Technical Foundation of TA"*) of Chun Lau and Bahman Kalantari, *"On the Performance of a Novel
Class of Linear System Solvers and Comparison with State-of-The-Art Algorithms"*
(`arXiv:2304.12168v1`), under standard Lean axioms:

1. **Ellipsoid pivots, strict pivots, and witnesses (`IsEllipsoidPivot`, `IsEllipsoidWitness`,
   `IsStrictEllipsoidPivot`, `IsStrictPivotWitness`)**: distance and inner-product characterizations
   over `ellipsoid A ρ`, separating-hyperplane characterizations of witnesses, obtuse-angle geometry
   (`π / 2 ≤ InnerProductGeometry.angle (b' - b) (v - b)`), and `2 × 2` separation witnesses.
2. **Line-segment projection step (`taStepAlpha`, `taNextIterate`)**: closed-form step size
   `α = ⟪b - b', v - b'⟫_ℝ / ‖v - b'‖ ^ 2 ∈ (0, 1]` for strict pivots, ellipsoid and segment
   invariance, unique nearest-point optimality on `segment ℝ b' v`, and exact squared residual
   decrease `‖b - b''‖ ^ 2 = ‖b - b'‖ ^ 2 - ⟪b - b', v - b'⟫_ℝ ^ 2 / ‖v - b'‖ ^ 2`.
3. **Distance Duality and Hilbert-projection witness bounds**: equivalences of `b ∈ ellipsoid A ρ`
   with universal existence of pivots and strict pivots for `0 ≤ ρ`, equivalences of
   `b ∉ ellipsoid A ρ` with existence of ellipsoid and strict-pivot witnesses, and the two-sided
   witness distance bound `δ_ρ ≤ ‖b - b'‖ < 2 δ_ρ` (`δ_ρ = Metric.infDist b (ellipsoid A ρ)`).

## Main declarations

- `Papers.arxiv_2304_12168.IsEllipsoidPivot`, `Papers.arxiv_2304_12168.IsEllipsoidWitness`,
  `Papers.arxiv_2304_12168.IsStrictEllipsoidPivot`,
  `Papers.arxiv_2304_12168.IsStrictEllipsoidPivot.pi_div_two_le_angle`,
  `Papers.arxiv_2304_12168.IsStrictPivotWitness`.
- `Papers.arxiv_2304_12168.taStepAlpha`, `Papers.arxiv_2304_12168.taNextIterate`,
  `Papers.arxiv_2304_12168.IsStrictEllipsoidPivot.taStepAlpha_mem_Ioc`,
  `Papers.arxiv_2304_12168.IsStrictEllipsoidPivot.taNextIterate_mem_ellipsoid`,
  `Papers.arxiv_2304_12168.norm_sub_taNextIterate_le_of_mem_segment`,
  `Papers.arxiv_2304_12168.norm_sub_taNextIterate_sq_of_ne`.
- `Papers.arxiv_2304_12168.mem_ellipsoid_iff_forall_exists_strictPivot`,
  `Papers.arxiv_2304_12168.mem_ellipsoid_iff_forall_exists_pivot`,
  `Papers.arxiv_2304_12168.not_mem_ellipsoid_iff_exists_witness`,
  `Papers.arxiv_2304_12168.not_mem_ellipsoid_iff_exists_strictPivotWitness`,
  `Papers.arxiv_2304_12168.IsEllipsoidWitness.infDist_le_norm_sub`,
  `Papers.arxiv_2304_12168.IsEllipsoidWitness.norm_sub_lt_two_mul_infDist`.

## Source correspondence

- `main.tex` (`arXiv:2304.12168v1`), Section `\label{sec2.1}`:
  - Definition 6 (`\label{defpTA}`, eqs. 20–21, lines 567–577): `IsEllipsoidPivot`,
    `isEllipsoidPivot_iff_inner`, `IsEllipsoidWitness`, `IsStrictEllipsoidPivot`,
    `IsStrictEllipsoidPivot.pi_div_two_le_angle`, `IsStrictPivotWitness`.
  - Proposition 2 (`\label{prop1TA}`, eq. 22, lines 581–585): `taStepAlpha`, `taNextIterate`,
    `IsStrictEllipsoidPivot.taStepAlpha_mem_Ioc`,
    `IsStrictEllipsoidPivot.taNextIterate_mem_segment`,
    `IsStrictEllipsoidPivot.taNextIterate_mem_ellipsoid`,
    `norm_sub_taNextIterate_le_of_mem_segment`,
    `IsStrictEllipsoidPivot.norm_sub_taNextIterate_sq`,
    `IsStrictEllipsoidPivot.norm_sub_taNextIterate_lt`.
  - Theorem 4 (`\label{thm1TA}`, lines 589–591): `mem_ellipsoid_iff_forall_exists_strictPivot`,
    `mem_ellipsoid_iff_forall_exists_pivot`, `not_mem_ellipsoid_iff_exists_witness`,
    `not_mem_ellipsoid_iff_exists_strictPivotWitness`, `IsEllipsoidWitness.infDist_le_norm_sub`,
    `IsEllipsoidWitness.norm_sub_lt_two_mul_infDist`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12168

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace

/-! ### Ellipsoid pivots, strict pivots, and witnesses -/

section PivotDefs
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A vector `v : EuclideanSpace ℝ m` is a *pivot* for `b` at iterate `b'` over `ellipsoid A ρ` if
`v ∈ ellipsoid A ρ` and `‖b - v‖ ≤ ‖b' - v‖`. -/
def IsEllipsoidPivot (A : Matrix m n ℝ) (ρ : ℝ) (b b' v : EuclideanSpace ℝ m) : Prop :=
  v ∈ ellipsoid A ρ ∧ ‖b - v‖ ≤ ‖b' - v‖
/-- Definitional unfolding of `IsEllipsoidPivot`. -/
theorem isEllipsoidPivot_def (A : Matrix m n ℝ) (ρ : ℝ) (b b' v : EuclideanSpace ℝ m) :
    IsEllipsoidPivot A ρ b b' v ↔ v ∈ ellipsoid A ρ ∧ ‖b - v‖ ≤ ‖b' - v‖ := Iff.rfl
@[simp, grind =]
theorem isEllipsoidPivot_iff {A : Matrix m n ℝ} {ρ : ℝ} {b b' v : EuclideanSpace ℝ m} :
    IsEllipsoidPivot A ρ b b' v ↔ v ∈ ellipsoid A ρ ∧ ‖b - v‖ ≤ ‖b' - v‖ := Iff.rfl
/-- Every ellipsoid pivot belongs to `ellipsoid A ρ`. -/
theorem IsEllipsoidPivot.mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ} {b b' v : EuclideanSpace ℝ m}
    (h : IsEllipsoidPivot A ρ b b' v) : v ∈ ellipsoid A ρ := h.1
/-- Distance inequality `‖b - v‖ ≤ ‖b' - v‖` for an ellipsoid pivot `v`. -/
theorem IsEllipsoidPivot.norm_sub_le {A : Matrix m n ℝ} {ρ : ℝ} {b b' v : EuclideanSpace ℝ m}
    (h : IsEllipsoidPivot A ρ b b' v) : ‖b - v‖ ≤ ‖b' - v‖ := h.2
/-- Existence of an ellipsoid pivot implies `0 ≤ ρ`. -/
theorem IsEllipsoidPivot.radius_nonneg {A : Matrix m n ℝ} {ρ : ℝ} {b b' v : EuclideanSpace ℝ m}
    (h : IsEllipsoidPivot A ρ b b' v) : 0 ≤ ρ := by
  obtain ⟨x, hx, _⟩ := mem_ellipsoid_iff.mp h.1
  exact (norm_nonneg x).trans hx
/-- When `b ∈ ellipsoid A ρ`, `b` itself is a pivot at every `b'`. -/
theorem isEllipsoidPivot_self {A : Matrix m n ℝ} {ρ : ℝ} {b : EuclideanSpace ℝ m}
    (hb : b ∈ ellipsoid A ρ) (b' : EuclideanSpace ℝ m) :
    IsEllipsoidPivot A ρ b b' b := ⟨hb, by simp⟩

private lemma norm_sub_le_norm_sub_iff_inner_aux (b b' v : EuclideanSpace ℝ m) :
    ‖b - v‖ ≤ ‖b' - v‖ ↔ (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖b'‖ ^ 2) ≤ ⟪b - b', v⟫_ℝ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
    inner_sub_left]
  constructor <;> intro h <;> linarith

/-- Inner-product characterization of an ellipsoid pivot: `‖b - v‖ ≤ ‖b' - v‖` holds if and only if
`(1 / 2) * (‖b‖ ^ 2 - ‖b'‖ ^ 2) ≤ ⟪b - b', v⟫_ℝ`. -/
@[grind =]
theorem isEllipsoidPivot_iff_inner {A : Matrix m n ℝ} {ρ : ℝ} {b b' v : EuclideanSpace ℝ m} :
    IsEllipsoidPivot A ρ b b' v ↔
      v ∈ ellipsoid A ρ ∧ (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖b'‖ ^ 2) ≤ ⟪b - b', v⟫_ℝ := by
  rw [isEllipsoidPivot_iff, norm_sub_le_norm_sub_iff_inner_aux]
/-- Coordinate dot-product characterization of `IsEllipsoidPivot`. -/
theorem isEllipsoidPivot_iff_dotProduct {A : Matrix m n ℝ} {ρ : ℝ} {b b' v : EuclideanSpace ℝ m} :
    IsEllipsoidPivot A ρ b b' v ↔
      v ∈ ellipsoid A ρ ∧ (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖b'‖ ^ 2) ≤ (b - b').ofLp ⬝ᵥ v.ofLp := by
  rw [isEllipsoidPivot_iff_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]

/-- An iterate `b' : EuclideanSpace ℝ m` is a *`b`-witness* (or *ellipsoid witness*) over
`ellipsoid A ρ` if `b' ∈ ellipsoid A ρ`, `b' ≠ b`, and no pivot exists in `ellipsoid A ρ`. -/
def IsEllipsoidWitness (A : Matrix m n ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ m) : Prop :=
  b' ∈ ellipsoid A ρ ∧ b' ≠ b ∧ ¬ ∃ v, IsEllipsoidPivot A ρ b b' v
/-- Definitional unfolding of `IsEllipsoidWitness`. -/
theorem isEllipsoidWitness_def (A : Matrix m n ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ m) :
    IsEllipsoidWitness A ρ b b' ↔
      b' ∈ ellipsoid A ρ ∧ b' ≠ b ∧ ¬ ∃ v, IsEllipsoidPivot A ρ b b' v := Iff.rfl
@[simp, grind =]
theorem isEllipsoidWitness_iff {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m} :
    IsEllipsoidWitness A ρ b b' ↔
      b' ∈ ellipsoid A ρ ∧ b' ≠ b ∧ ¬ ∃ v, IsEllipsoidPivot A ρ b b' v := Iff.rfl
/-- Every ellipsoid witness belongs to `ellipsoid A ρ`. -/
theorem IsEllipsoidWitness.mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m}
    (h : IsEllipsoidWitness A ρ b b') : b' ∈ ellipsoid A ρ := h.1
/-- Every ellipsoid witness for `b` is distinct from `b`. -/
theorem IsEllipsoidWitness.ne {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m}
    (h : IsEllipsoidWitness A ρ b b') : b' ≠ b := h.2.1
/-- An ellipsoid witness admits no pivot in `ellipsoid A ρ`. -/
theorem IsEllipsoidWitness.not_exists_pivot {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m}
    (h : IsEllipsoidWitness A ρ b b') : ¬ ∃ v, IsEllipsoidPivot A ρ b b' v := h.2.2
/-- Existence of an ellipsoid witness implies `0 ≤ ρ`. -/
theorem IsEllipsoidWitness.radius_nonneg {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m}
    (h : IsEllipsoidWitness A ρ b b') : 0 ≤ ρ := by
  obtain ⟨x, hx, _⟩ := mem_ellipsoid_iff.mp h.1
  exact (norm_nonneg x).trans hx
/-- Distance characterization of an ellipsoid witness: `b' ∈ ellipsoid A ρ`, `b' ≠ b`, and every
`v ∈ ellipsoid A ρ` satisfies `‖b' - v‖ < ‖b - v‖`. -/
theorem isEllipsoidWitness_iff_forall_lt {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m} :
    IsEllipsoidWitness A ρ b b' ↔
      b' ∈ ellipsoid A ρ ∧ b' ≠ b ∧ ∀ v ∈ ellipsoid A ρ, ‖b' - v‖ < ‖b - v‖ := by
  rw [isEllipsoidWitness_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [isEllipsoidPivot_iff, not_exists, not_and, not_le]
/-- Every `v ∈ ellipsoid A ρ` is strictly closer to an ellipsoid witness `b'` than to `b`. -/
theorem IsEllipsoidWitness.norm_sub_lt {A : Matrix m n ℝ} {ρ : ℝ} {b b' v : EuclideanSpace ℝ m}
    (h : IsEllipsoidWitness A ρ b b') (hv : v ∈ ellipsoid A ρ) : ‖b' - v‖ < ‖b - v‖ :=
  (isEllipsoidWitness_iff_forall_lt.mp h).2.2 v hv
/-- Separating-hyperplane characterization of an ellipsoid witness: `b' ∈ ellipsoid A ρ`, `b' ≠ b`,
and every `v ∈ ellipsoid A ρ` satisfies `⟪b - b', v⟫_ℝ < (1 / 2) * (‖b‖ ^ 2 - ‖b'‖ ^ 2)`. -/
theorem isEllipsoidWitness_iff_forall_inner_lt {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} :
    IsEllipsoidWitness A ρ b b' ↔
      b' ∈ ellipsoid A ρ ∧ b' ≠ b ∧
        ∀ v ∈ ellipsoid A ρ, ⟪b - b', v⟫_ℝ < (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖b'‖ ^ 2) := by
  rw [isEllipsoidWitness_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [isEllipsoidPivot_iff_inner, not_exists, not_and, not_le]
/-- Separating-hyperplane inequality for an ellipsoid witness `b'` at any `v ∈ ellipsoid A ρ`. -/
theorem IsEllipsoidWitness.inner_lt {A : Matrix m n ℝ} {ρ : ℝ} {b b' v : EuclideanSpace ℝ m}
    (h : IsEllipsoidWitness A ρ b b') (hv : v ∈ ellipsoid A ρ) :
    ⟪b - b', v⟫_ℝ < (1 / 2 : ℝ) * (‖b‖ ^ 2 - ‖b'‖ ^ 2) :=
  (isEllipsoidWitness_iff_forall_inner_lt.mp h).2.2 v hv
/-- Existence of an ellipsoid witness certifies `b ∉ ellipsoid A ρ`. -/
theorem IsEllipsoidWitness.not_mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (h : IsEllipsoidWitness A ρ b b') : b ∉ ellipsoid A ρ :=
  fun hb ↦ h.not_exists_pivot ⟨b, isEllipsoidPivot_self hb b'⟩

/-- A point `v : EuclideanSpace ℝ m` is a *strict pivot* for `b` at iterate `b'` over
`ellipsoid A ρ` if `v ∈ ellipsoid A ρ` and `0 ≤ ⟪b - b', v - b⟫_ℝ`. -/
def IsStrictEllipsoidPivot (A : Matrix m n ℝ) (ρ : ℝ) (b b' v : EuclideanSpace ℝ m) : Prop :=
  v ∈ ellipsoid A ρ ∧ 0 ≤ ⟪b - b', v - b⟫_ℝ
/-- Definitional unfolding of `IsStrictEllipsoidPivot`. -/
theorem isStrictEllipsoidPivot_def (A : Matrix m n ℝ) (ρ : ℝ) (b b' v : EuclideanSpace ℝ m) :
    IsStrictEllipsoidPivot A ρ b b' v ↔ v ∈ ellipsoid A ρ ∧ 0 ≤ ⟪b - b', v - b⟫_ℝ := Iff.rfl
@[simp, grind =]
theorem isStrictEllipsoidPivot_iff {A : Matrix m n ℝ} {ρ : ℝ} {b b' v : EuclideanSpace ℝ m} :
    IsStrictEllipsoidPivot A ρ b b' v ↔ v ∈ ellipsoid A ρ ∧ 0 ≤ ⟪b - b', v - b⟫_ℝ := Iff.rfl
/-- Every strict ellipsoid pivot belongs to `ellipsoid A ρ`. -/
theorem IsStrictEllipsoidPivot.mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) :
    v ∈ ellipsoid A ρ := h.1
/-- Defining inner-product inequality `0 ≤ ⟪b - b', v - b⟫_ℝ` of a strict ellipsoid pivot. -/
theorem IsStrictEllipsoidPivot.inner_nonneg {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) :
    0 ≤ ⟪b - b', v - b⟫_ℝ := h.2
/-- Existence of a strict ellipsoid pivot implies `0 ≤ ρ`. -/
theorem IsStrictEllipsoidPivot.radius_nonneg {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) : 0 ≤ ρ := by
  obtain ⟨x, hx, _⟩ := mem_ellipsoid_iff.mp h.1
  exact (norm_nonneg x).trans hx
/-- Equivalent inner-product form of `IsStrictEllipsoidPivot`: `v ∈ ellipsoid A ρ` and
`⟪b - b', b⟫_ℝ ≤ ⟪b - b', v⟫_ℝ`. -/
@[grind =]
theorem isStrictEllipsoidPivot_iff_inner_le {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} :
    IsStrictEllipsoidPivot A ρ b b' v ↔ v ∈ ellipsoid A ρ ∧ ⟪b - b', b⟫_ℝ ≤ ⟪b - b', v⟫_ℝ := by
  rw [isStrictEllipsoidPivot_iff, inner_sub_right, sub_nonneg]
/-- When `b ∈ ellipsoid A ρ`, `b` itself is a strict pivot at every `b'`. -/
theorem isStrictEllipsoidPivot_self {A : Matrix m n ℝ} {ρ : ℝ} {b : EuclideanSpace ℝ m}
    (hb : b ∈ ellipsoid A ρ) (b' : EuclideanSpace ℝ m) :
    IsStrictEllipsoidPivot A ρ b b' b := ⟨hb, by simp⟩

private lemma norm_sub_sq_eq_add_two_inner (b b' v : EuclideanSpace ℝ m) :
    ‖b' - v‖ ^ 2 = ‖b - v‖ ^ 2 + ‖b - b'‖ ^ 2 + 2 * ⟪b - b', v - b⟫_ℝ := by
  have hdecomp : b' - v = -((b - b') + (v - b)) := by abel
  rw [hdecomp, norm_neg, norm_add_sq_real, norm_sub_rev v b]; ring

/-- Every strict ellipsoid pivot is an ellipsoid pivot (`‖b - v‖ ≤ ‖b' - v‖`). -/
theorem IsStrictEllipsoidPivot.isEllipsoidPivot {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) :
    IsEllipsoidPivot A ρ b b' v := by
  refine ⟨h.1, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  linarith [norm_sub_sq_eq_add_two_inner b b' v, sq_nonneg ‖b - b'‖, h.2]
/-- At any iterate `b' ≠ b`, a strict ellipsoid pivot `v` satisfies the strict distance inequality
`‖b - v‖ < ‖b' - v‖`. -/
theorem IsStrictEllipsoidPivot.norm_sub_lt {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) (hne : b' ≠ b) :
    ‖b - v‖ < ‖b' - v‖ := by
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hpos : 0 < ‖b - b'‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm)
  linarith [norm_sub_sq_eq_add_two_inner b b' v, h.2]
/-- At any iterate `b' ≠ b`, a strict ellipsoid pivot `v` is distinct from `b'`. -/
theorem IsStrictEllipsoidPivot.ne_iterate {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) (hne : b' ≠ b) :
    v ≠ b' := by
  rintro rfl; exact (norm_nonneg (b - v)).not_gt (by simpa using h.norm_sub_lt hne)
/-- Lower bound `‖b - b'‖ ^ 2 ≤ ⟪b - b', v - b'⟫_ℝ` for any strict ellipsoid pivot `v`. -/
theorem IsStrictEllipsoidPivot.norm_sub_sq_le_inner {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) :
    ‖b - b'‖ ^ 2 ≤ ⟪b - b', v - b'⟫_ℝ := by
  have hv : v - b' = (v - b) + (b - b') := by abel
  rw [hv, inner_add_right, real_inner_self_eq_norm_sq]; linarith [h.2]
/-- Obtuse-angle inner-product inequality `⟪b' - b, v - b⟫_ℝ ≤ 0` for a strict ellipsoid pivot. -/
theorem IsStrictEllipsoidPivot.inner_sub_nonpos {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) :
    ⟪b' - b, v - b⟫_ℝ ≤ 0 := by
  have hneg : b' - b = -(b - b') := by abel
  rw [hneg, inner_neg_left]; linarith [h.2]
/-- Obtuse-angle property of a strict ellipsoid pivot: the unoriented Euclidean angle between
`b' - b` and `v - b` is at least `π / 2`. -/
theorem IsStrictEllipsoidPivot.pi_div_two_le_angle {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) :
    Real.pi / 2 ≤ InnerProductGeometry.angle (b' - b) (v - b) :=
  InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mp h.inner_sub_nonpos

/-- An iterate `b' : EuclideanSpace ℝ m` is a *strict-pivot witness* over `ellipsoid A ρ` if
`b' ∈ ellipsoid A ρ`, `b' ≠ b`, and no strict pivot exists in `ellipsoid A ρ`. -/
def IsStrictPivotWitness (A : Matrix m n ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ m) : Prop :=
  b' ∈ ellipsoid A ρ ∧ b' ≠ b ∧ ¬ ∃ v, IsStrictEllipsoidPivot A ρ b b' v
/-- Definitional unfolding of `IsStrictPivotWitness`. -/
theorem isStrictPivotWitness_def (A : Matrix m n ℝ) (ρ : ℝ) (b b' : EuclideanSpace ℝ m) :
    IsStrictPivotWitness A ρ b b' ↔
      b' ∈ ellipsoid A ρ ∧ b' ≠ b ∧ ¬ ∃ v, IsStrictEllipsoidPivot A ρ b b' v := Iff.rfl
@[simp, grind =]
theorem isStrictPivotWitness_iff {A : Matrix m n ℝ} {ρ : ℝ} {b b' : EuclideanSpace ℝ m} :
    IsStrictPivotWitness A ρ b b' ↔
      b' ∈ ellipsoid A ρ ∧ b' ≠ b ∧ ¬ ∃ v, IsStrictEllipsoidPivot A ρ b b' v := Iff.rfl
/-- Every strict-pivot witness belongs to `ellipsoid A ρ`. -/
theorem IsStrictPivotWitness.mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (h : IsStrictPivotWitness A ρ b b') : b' ∈ ellipsoid A ρ := h.1
/-- Every strict-pivot witness for `b` is distinct from `b`. -/
theorem IsStrictPivotWitness.ne {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (h : IsStrictPivotWitness A ρ b b') : b' ≠ b := h.2.1
/-- A strict-pivot witness admits no strict pivot in `ellipsoid A ρ`. -/
theorem IsStrictPivotWitness.not_exists_strictPivot {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (h : IsStrictPivotWitness A ρ b b') :
    ¬ ∃ v, IsStrictEllipsoidPivot A ρ b b' v := h.2.2
/-- Existence of a strict-pivot witness implies `0 ≤ ρ`. -/
theorem IsStrictPivotWitness.radius_nonneg {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (h : IsStrictPivotWitness A ρ b b') : 0 ≤ ρ := by
  obtain ⟨x, hx, _⟩ := mem_ellipsoid_iff.mp h.1
  exact (norm_nonneg x).trans hx
/-- Separating-hyperplane characterization of a strict-pivot witness: `b' ∈ ellipsoid A ρ`,
`b' ≠ b`, and every `v ∈ ellipsoid A ρ` satisfies `⟪b - b', v⟫_ℝ < ⟪b - b', b⟫_ℝ`. -/
theorem isStrictPivotWitness_iff_forall_inner_lt {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} :
    IsStrictPivotWitness A ρ b b' ↔
      b' ∈ ellipsoid A ρ ∧ b' ≠ b ∧ ∀ v ∈ ellipsoid A ρ, ⟪b - b', v⟫_ℝ < ⟪b - b', b⟫_ℝ := by
  rw [isStrictPivotWitness_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [isStrictEllipsoidPivot_iff_inner_le, not_exists, not_and, not_le]
/-- Every `v ∈ ellipsoid A ρ` satisfies `⟪b - b', v⟫_ℝ < ⟪b - b', b⟫_ℝ` when `b'` is a strict-pivot
witness. -/
theorem IsStrictPivotWitness.inner_lt {A : Matrix m n ℝ} {ρ : ℝ} {b b' v : EuclideanSpace ℝ m}
    (h : IsStrictPivotWitness A ρ b b') (hv : v ∈ ellipsoid A ρ) :
    ⟪b - b', v⟫_ℝ < ⟪b - b', b⟫_ℝ :=
  (isStrictPivotWitness_iff_forall_inner_lt.mp h).2.2 v hv
/-- Existence of a strict-pivot witness certifies `b ∉ ellipsoid A ρ`. -/
theorem IsStrictPivotWitness.not_mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (h : IsStrictPivotWitness A ρ b b') : b ∉ ellipsoid A ρ :=
  fun hb ↦ h.not_exists_strictPivot ⟨b, isStrictEllipsoidPivot_self hb b'⟩
/-- Every ellipsoid witness is a strict-pivot witness. -/
theorem IsEllipsoidWitness.isStrictPivotWitness {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (h : IsEllipsoidWitness A ρ b b') :
    IsStrictPivotWitness A ρ b b' :=
  ⟨h.1, h.2.1, fun ⟨v, hv⟩ ↦ h.not_exists_pivot ⟨v, hv.isEllipsoidPivot⟩⟩

end PivotDefs

section PivotFinTwoWitnesses

private lemma norm_sq_toLp_fin_two (u v : ℝ) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_fin_two_eq {u v r : ℝ} (hr : 0 ≤ r) (h : u ^ 2 + v ^ 2 = r ^ 2) :
    ‖(WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  have hsq := (norm_sq_toLp_fin_two u v).trans h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![u, v] : EuclideanSpace ℝ (Fin 2))]

private lemma inner_toLp_fin_two (u₁ v₁ u₂ v₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![u₁, v₁] : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![u₂, v₂]⟫_ℝ =
      u₁ * u₂ + v₁ * v₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma sub_toLp_fin_two (u₁ v₁ u₂ v₂ : ℝ) :
    (WithLp.toLp 2 ![u₁, v₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![u₂, v₂] =
      WithLp.toLp 2 ![u₁ - u₂, v₁ - v₂] :=
  WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp)

/-- Positive and negative `Fin 2` witnesses for `IsStrictEllipsoidPivot` and
`IsEllipsoidPivot`, including a pivot that is not a strict pivot. -/
theorem exists_isEllipsoidPivot_and_strict_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ) (b b' vStrict vOrd vNon : EuclideanSpace ℝ (Fin 2)),
      0 < ρ ∧ b' ∈ ellipsoid A ρ ∧ b' ≠ b ∧
        IsStrictEllipsoidPivot A ρ b b' vStrict ∧
        (IsEllipsoidPivot A ρ b b' vOrd ∧ ¬ IsStrictEllipsoidPivot A ρ b b' vOrd) ∧
        (vNon ∈ ellipsoid A ρ ∧ ¬ IsEllipsoidPivot A ρ b b' vNon) := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let b' : EuclideanSpace ℝ (Fin 2) := 0
  let vStrict : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let vOrd : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
  let vNon : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have h1 : ∀ w : EuclideanSpace ℝ (Fin 2), (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w = w :=
    fun w ↦ by simp [toEuclideanLin]
  have hb_norm : ‖b‖ = 2 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  have hvS_mem : vStrict ∈ ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 3 :=
    ⟨vStrict, by change ‖b‖ ≤ 3; rw [hb_norm]; norm_num, h1 vStrict⟩
  have hvO_norm : ‖vOrd‖ = 3 / 2 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  have hvO_mem : vOrd ∈ ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 3 :=
    ⟨vOrd, by rw [hvO_norm]; norm_num, h1 vOrd⟩
  have hvN_norm : ‖vNon‖ = 1 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  have hvN_mem : vNon ∈ ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 3 :=
    ⟨vNon, by rw [hvN_norm]; norm_num, h1 vNon⟩
  refine ⟨1, 3, b, b', vStrict, vOrd, vNon, by norm_num, zero_mem_ellipsoid 1 (by norm_num), ?_,
    isStrictEllipsoidPivot_self hvS_mem b', ⟨?_, ?_⟩, ⟨hvN_mem, ?_⟩⟩
  · intro h
    have h0 : (0 : ℝ) = 2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h
    norm_num at h0
  · rw [isEllipsoidPivot_iff_inner]
    refine ⟨hvO_mem, ?_⟩
    have hinner : ⟪b - b', vOrd⟫_ℝ = 3 := by
      rw [sub_zero]; exact (inner_toLp_fin_two 2 0 (3 / 2) 0).trans (by norm_num)
    rw [hinner, hb_norm]; simp [b']; norm_num
  · rw [isStrictEllipsoidPivot_iff]
    rintro ⟨_, hge⟩
    have hsub : vOrd - b = WithLp.toLp 2 ![-1 / 2, 0] :=
      (sub_toLp_fin_two (3 / 2) 0 2 0).trans
        (WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> norm_num))
    have hinner : ⟪b - b', vOrd - b⟫_ℝ = -1 := by
      rw [sub_zero, hsub]; exact (inner_toLp_fin_two 2 0 (-1 / 2) 0).trans (by norm_num)
    linarith
  · rw [isEllipsoidPivot_iff_inner]
    rintro ⟨_, hge⟩
    have hinner : ⟪b - b', vNon⟫_ℝ = -2 := by
      rw [sub_zero]; exact (inner_toLp_fin_two 2 0 (-1) 0).trans (by norm_num)
    rw [hinner, hb_norm] at hge; simp [b'] at hge; linarith

/-- Positive and negative `Fin 2` witnesses for `IsEllipsoidWitness`. -/
theorem exists_isEllipsoidWitness_and_not_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (ρ₁ ρ₂ : ℝ) (b b' : EuclideanSpace ℝ (Fin 2)),
      0 < ρ₁ ∧ 0 < ρ₂ ∧ IsEllipsoidWitness A ρ₁ b b' ∧
        b' ∈ ellipsoid A ρ₂ ∧ b' ≠ b ∧ ¬ IsEllipsoidWitness A ρ₂ b b' := by
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let b' : EuclideanSpace ℝ (Fin 2) := 0
  have hb_norm : ‖b‖ = 2 := norm_toLp_fin_two_eq (by norm_num) (by norm_num)
  have hne : b' ≠ b := fun h ↦ by
    have h0 : (0 : ℝ) = 2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h
    norm_num at h0
  have h1 : ∀ w : EuclideanSpace ℝ (Fin 2), (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin w = w :=
    fun w ↦ by simp [toEuclideanLin]
  refine ⟨1, 1 / 2, 3, b, b', by norm_num, by norm_num, ?_,
    zero_mem_ellipsoid 1 (by norm_num), hne, ?_⟩
  · rw [isEllipsoidWitness_iff_forall_inner_lt]
    refine ⟨zero_mem_ellipsoid 1 (by norm_num), hne, fun v hv ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_ellipsoid_iff.mp hv
    rw [h1, sub_zero, hb_norm]
    have hcs : ⟪b, x⟫_ℝ ≤ ‖b‖ * ‖x‖ := real_inner_le_norm b x
    rw [hb_norm] at hcs
    have hb'_norm : ‖b'‖ = 0 := by simp [b']
    rw [hb'_norm]; linarith
  · intro hw
    exact hw.not_mem_ellipsoid ⟨b, by rw [hb_norm]; norm_num, h1 b⟩

end PivotFinTwoWitnesses

/-! ### Line-segment projection step and residual decrease -/

section StepSegment
variable {m : Type*} [Fintype m]

/-- The Triangle Algorithm step size `α = ⟪b - b', v - b'⟫_ℝ / ‖v - b'‖ ^ 2` projecting `b` onto
the affine line through `b'` and `v`. -/
noncomputable def taStepAlpha (b b' v : EuclideanSpace ℝ m) : ℝ :=
  ⟪b - b', v - b'⟫_ℝ / ‖v - b'‖ ^ 2
/-- Definitional expansion of `taStepAlpha`. -/
theorem taStepAlpha_def (b b' v : EuclideanSpace ℝ m) :
    taStepAlpha b b' v = ⟪b - b', v - b'⟫_ℝ / ‖v - b'‖ ^ 2 := rfl

/-- The next Triangle Algorithm iterate `b'' = (1 - α) • b' + α • v` along `b'` and `v`. -/
noncomputable def taNextIterate (b b' v : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  (1 - taStepAlpha b b' v) • b' + taStepAlpha b b' v • v
/-- Definitional expansion of `taNextIterate`. -/
theorem taNextIterate_def (b b' v : EuclideanSpace ℝ m) :
    taNextIterate b b' v = (1 - taStepAlpha b b' v) • b' + taStepAlpha b b' v • v := rfl
/-- Difference-vector form `taNextIterate b b' v = b' + taStepAlpha b b' v • (v - b')`. -/
theorem taNextIterate_eq_add_smul_sub (b b' v : EuclideanSpace ℝ m) :
    taNextIterate b b' v = b' + taStepAlpha b b' v • (v - b') := by
  rw [taNextIterate_def, sub_smul, one_smul, smul_sub]; abel
/-- Residual orthogonality `⟪b - taNextIterate b b' v, v - b'⟫_ℝ = 0` whenever `v ≠ b'`. -/
theorem inner_sub_taNextIterate_eq_zero {b b' v : EuclideanSpace ℝ m} (hv : v ≠ b') :
    ⟪b - taNextIterate b b' v, v - b'⟫_ℝ = 0 := by
  have hsub : b - taNextIterate b b' v = (b - b') - taStepAlpha b b' v • (v - b') := by
    rw [taNextIterate_eq_add_smul_sub]; abel
  have hne : ‖v - b'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_pos_iff.mpr hv).ne'
  rw [hsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    taStepAlpha_def, div_mul_cancel₀ _ hne, sub_self]

/-- Exact Pythagorean identity along the affine line `w = (1 - t) • b' + t • v` for `v ≠ b'`:
`‖b - w‖ ^ 2 = ‖b - taNextIterate b b' v‖ ^ 2 + ‖taNextIterate b b' v - w‖ ^ 2`. -/
theorem norm_sub_affine_sq_eq_taNextIterate {b b' v : EuclideanSpace ℝ m} (hv : v ≠ b') (t : ℝ) :
    let w := (1 - t) • b' + t • v
    ‖b - w‖ ^ 2 = ‖b - taNextIterate b b' v‖ ^ 2 + ‖taNextIterate b b' v - w‖ ^ 2 := by
  intro w
  have hw : w = b' + t • (v - b') := by dsimp [w]; rw [sub_smul, one_smul, smul_sub]; abel
  have hdiff : taNextIterate b b' v - w = (taStepAlpha b b' v - t) • (v - b') := by
    rw [taNextIterate_eq_add_smul_sub, hw, sub_smul]; abel
  have hsplit : b - w = (b - taNextIterate b b' v) + (taNextIterate b b' v - w) := by abel
  have horth : ⟪b - taNextIterate b b' v, taNextIterate b b' v - w⟫_ℝ = 0 := by
    rw [hdiff, inner_smul_right, inner_sub_taNextIterate_eq_zero hv, mul_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Exact squared-residual decrease formula whenever `v ≠ b'`:
`‖b - taNextIterate b b' v‖ ^ 2 = ‖b - b'‖ ^ 2 - ⟪b - b', v - b'⟫_ℝ ^ 2 / ‖v - b'‖ ^ 2`. -/
theorem norm_sub_taNextIterate_sq_of_ne {b b' v : EuclideanSpace ℝ m} (hv : v ≠ b') :
    ‖b - taNextIterate b b' v‖ ^ 2 =
      ‖b - b'‖ ^ 2 - ⟪b - b', v - b'⟫_ℝ ^ 2 / ‖v - b'‖ ^ 2 := by
  have h0 := norm_sub_affine_sq_eq_taNextIterate (b := b) hv 0
  dsimp at h0; rw [sub_zero, one_smul, zero_smul, add_zero] at h0
  have hstep : ‖taNextIterate b b' v - b'‖ ^ 2 = ⟪b - b', v - b'⟫_ℝ ^ 2 / ‖v - b'‖ ^ 2 := by
    have hne : ‖v - b'‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_pos_iff.mpr hv).ne'
    rw [taNextIterate_eq_add_smul_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, taStepAlpha_def, div_pow, div_mul_eq_mul_div, sq (‖v - b'‖ ^ 2),
      mul_div_mul_right _ _ hne]
  linarith

/-- Nearest-point optimality of `taNextIterate b b' v` on `segment ℝ b' v` whenever `v ≠ b'`:
every `w ∈ segment ℝ b' v` satisfies `‖b - taNextIterate b b' v‖ ≤ ‖b - w‖`. -/
theorem norm_sub_taNextIterate_le_of_mem_segment {b b' v w : EuclideanSpace ℝ m} (hv : v ≠ b')
    (hw : w ∈ segment ℝ b' v) :
    ‖b - taNextIterate b b' v‖ ≤ ‖b - w‖ := by
  obtain ⟨a, t, _, _, hat, rfl⟩ := hw
  have ha : a = 1 - t := by linarith
  subst ha
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hpyth := norm_sub_affine_sq_eq_taNextIterate (b := b) hv t
  dsimp at hpyth
  linarith [sq_nonneg ‖taNextIterate b b' v - ((1 - t) • b' + t • v)‖]
/-- Uniqueness of nearest-point optimality on `segment ℝ b' v`: for `v ≠ b'` and
`w ∈ segment ℝ b' v`, `‖b - w‖ = ‖b - taNextIterate b b' v‖` holds if and only if
`w = taNextIterate b b' v`. -/
theorem norm_sub_eq_norm_sub_taNextIterate_iff {b b' v w : EuclideanSpace ℝ m} (hv : v ≠ b')
    (hw : w ∈ segment ℝ b' v) :
    ‖b - w‖ = ‖b - taNextIterate b b' v‖ ↔ w = taNextIterate b b' v := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨a, t, _, _, hat, rfl⟩ := hw
  have ha : a = 1 - t := by linarith
  subst ha
  have hpyth := norm_sub_affine_sq_eq_taNextIterate (b := b) hv t
  dsimp at hpyth
  have hsq : ‖taNextIterate b b' v - ((1 - t) • b' + t • v)‖ ^ 2 = 0 := by
    rw [heq] at hpyth; linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm

end StepSegment

section StepStrictPivot
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Strict-pivot step-size bounds**: if `b' ≠ b` and `v` is a strict ellipsoid pivot at `b'`,
then `0 < taStepAlpha b b' v` and `taStepAlpha b b' v ≤ 1`. -/
theorem IsStrictEllipsoidPivot.taStepAlpha_mem_Ioc {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) (hne : b' ≠ b) :
    taStepAlpha b b' v ∈ Set.Ioc 0 1 := by
  have hv_ne : v ≠ b' := h.ne_iterate hne
  have hden_pos : 0 < ‖v - b'‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hv_ne)
  have hnum_pos : 0 < ⟪b - b', v - b'⟫_ℝ :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm)) h.norm_sub_sq_le_inner
  have hnum_le : ⟪b - b', v - b'⟫_ℝ ≤ ‖v - b'‖ ^ 2 := by
    have hid : ‖v - b'‖ ^ 2 - ⟪b - b', v - b'⟫_ℝ = ‖v - b‖ ^ 2 + ⟪b - b', v - b⟫_ℝ := by
      have hv_split : v - b' = (v - b) + (b - b') := by abel
      rw [← real_inner_self_eq_norm_sq (v - b'), ← inner_sub_left,
        show (v - b') - (b - b') = v - b by abel, hv_split, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_comm (v - b) (b - b')]
    linarith [sq_nonneg ‖v - b‖, h.inner_nonneg]
  rw [Set.mem_Ioc, taStepAlpha_def]
  exact ⟨div_pos hnum_pos hden_pos, (div_le_one hden_pos).mpr hnum_le⟩
/-- Positivity `0 < taStepAlpha b b' v` for a strict ellipsoid pivot at `b' ≠ b`. -/
theorem IsStrictEllipsoidPivot.taStepAlpha_pos {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) (hne : b' ≠ b) :
    0 < taStepAlpha b b' v := (h.taStepAlpha_mem_Ioc hne).1
/-- Upper bound `taStepAlpha b b' v ≤ 1` for a strict ellipsoid pivot at `b' ≠ b`. -/
theorem IsStrictEllipsoidPivot.taStepAlpha_le_one {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) (hne : b' ≠ b) :
    taStepAlpha b b' v ≤ 1 := (h.taStepAlpha_mem_Ioc hne).2
/-- **Segment membership of the next iterate**: for `b' ≠ b` and a strict ellipsoid pivot `v`,
`taNextIterate b b' v` lies in `segment ℝ b' v`. -/
theorem IsStrictEllipsoidPivot.taNextIterate_mem_segment {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) (hne : b' ≠ b) :
    taNextIterate b b' v ∈ segment ℝ b' v := by
  obtain ⟨hpos, hle⟩ := h.taStepAlpha_mem_Ioc hne
  exact ⟨1 - taStepAlpha b b' v, taStepAlpha b b' v, by linarith, hpos.le, sub_add_cancel _ _,
    (taNextIterate_def b b' v).symm⟩
/-- **Ellipsoid invariance of the next iterate**: if `b' ∈ ellipsoid A ρ`, `b' ≠ b`, and `v` is a
strict ellipsoid pivot at `b'`, then `taNextIterate b b' v ∈ ellipsoid A ρ`. -/
theorem IsStrictEllipsoidPivot.taNextIterate_mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v)
    (hb' : b' ∈ ellipsoid A ρ) (hne : b' ≠ b) :
    taNextIterate b b' v ∈ ellipsoid A ρ :=
  (convex_ellipsoid A ρ).segment_subset hb' h.mem_ellipsoid (h.taNextIterate_mem_segment hne)
/-- **Squared-residual decrease for a strict pivot**: if `b' ≠ b` and `v` is a strict ellipsoid
pivot, `‖b - taNextIterate b b' v‖ ^ 2 = ‖b - b'‖ ^ 2 - ⟪b - b', v - b'⟫_ℝ ^ 2 / ‖v - b'‖ ^ 2`. -/
theorem IsStrictEllipsoidPivot.norm_sub_taNextIterate_sq {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) (hne : b' ≠ b) :
    ‖b - taNextIterate b b' v‖ ^ 2 =
      ‖b - b'‖ ^ 2 - ⟪b - b', v - b'⟫_ℝ ^ 2 / ‖v - b'‖ ^ 2 :=
  norm_sub_taNextIterate_sq_of_ne (h.ne_iterate hne)
/-- **Strict residual decrease**: if `b' ≠ b` and `v` is a strict ellipsoid pivot, then
`‖b - taNextIterate b b' v‖ < ‖b - b'‖`. -/
theorem IsStrictEllipsoidPivot.norm_sub_taNextIterate_lt {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} (h : IsStrictEllipsoidPivot A ρ b b' v) (hne : b' ≠ b) :
    ‖b - taNextIterate b b' v‖ < ‖b - b'‖ := by
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [h.norm_sub_taNextIterate_sq hne]
  have hden : 0 < ‖v - b'‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr (h.ne_iterate hne))
  have hnum : 0 < ⟪b - b', v - b'⟫_ℝ ^ 2 :=
    sq_pos_of_pos (lt_of_lt_of_le (sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm))
      h.norm_sub_sq_le_inner)
  linarith [div_pos hnum hden]
/-- Linear image compatibility for primal iterate updates: if `A x' = b'` and `A x_v = v`, then
`A ((1 - α) • x' + α • x_v) = taNextIterate b b' v`. -/
theorem toEuclideanLin_taStepAlpha_combo (A : Matrix m n ℝ) (b b' v : EuclideanSpace ℝ m)
    (x' x_v : EuclideanSpace ℝ n) (hb' : A.toEuclideanLin x' = b')
    (hv : A.toEuclideanLin x_v = v) :
    A.toEuclideanLin ((1 - taStepAlpha b b' v) • x' + taStepAlpha b b' v • x_v) =
      taNextIterate b b' v := by
  rw [map_add, map_smul, map_smul, hb', hv, taNextIterate_def]
/-- Norm preservation `‖(1 - α) • x' + α • x_v‖ ≤ ρ` for the primal convex-combination update at a
strict ellipsoid pivot. -/
theorem IsStrictEllipsoidPivot.norm_taStepAlpha_combo_le {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' v : EuclideanSpace ℝ m} {x' x_v : EuclideanSpace ℝ n}
    (h : IsStrictEllipsoidPivot A ρ b b' v) (hne : b' ≠ b)
    (hx' : ‖x'‖ ≤ ρ) (hxv : ‖x_v‖ ≤ ρ) :
    ‖(1 - taStepAlpha b b' v) • x' + taStepAlpha b b' v • x_v‖ ≤ ρ := by
  obtain ⟨hpos, hle⟩ := h.taStepAlpha_mem_Ioc hne
  have hmem : (1 - taStepAlpha b b' v) • x' + taStepAlpha b b' v • x_v ∈
      Metric.closedBall (0 : EuclideanSpace ℝ n) ρ :=
    (convex_closedBall 0 ρ) (by simpa using hx') (by simpa using hxv)
      (by linarith) hpos.le (sub_add_cancel _ _)
  simpa using hmem
/-- Diameter bound on `ellipsoid A ρ`: any two points `y, z ∈ ellipsoid A ρ` satisfy
`‖y - z‖ ≤ 2 * ‖A.toEuclideanLin.toContinuousLinearMap‖ * ρ`. -/
theorem norm_sub_le_two_mul_opNorm_mul_of_mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {y z : EuclideanSpace ℝ m} (hy : y ∈ ellipsoid A ρ) (hz : z ∈ ellipsoid A ρ) :
    ‖y - z‖ ≤ 2 * ‖A.toEuclideanLin.toContinuousLinearMap‖ * ρ := by
  calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ρ +
          ‖A.toEuclideanLin.toContinuousLinearMap‖ * ρ :=
          add_le_add (norm_le_opNorm_mul_of_mem_ellipsoid hy)
            (norm_le_opNorm_mul_of_mem_ellipsoid hz)
    _ = 2 * ‖A.toEuclideanLin.toContinuousLinearMap‖ * ρ := by ring

open scoped Matrix.Norms.L2Operator in
/-- Spectral `L2Operator` diameter bound on `ellipsoid A ρ`: any `y, z ∈ ellipsoid A ρ` satisfy
`‖y - z‖ ≤ 2 * ‖A‖ * ρ`. -/
theorem norm_sub_le_two_mul_l2_opNorm_mul_of_mem_ellipsoid {A : Matrix m n ℝ} {ρ : ℝ}
    {y z : EuclideanSpace ℝ m} (hy : y ∈ ellipsoid A ρ) (hz : z ∈ ellipsoid A ρ) :
    ‖y - z‖ ≤ 2 * ‖A‖ * ρ := by
  rw [l2_opNorm_def]; exact norm_sub_le_two_mul_opNorm_mul_of_mem_ellipsoid hy hz

end StepStrictPivot

/-! ### Distance Duality and Hilbert-projection witness bounds -/

section DistanceDuality
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Hilbert projection onto `ellipsoid A ρ`**: for `0 ≤ ρ` and any `b : EuclideanSpace ℝ m`, there
exists `bStar ∈ ellipsoid A ρ` attaining `Metric.infDist b (ellipsoid A ρ)` and satisfying the
variational inequality `∀ v ∈ ellipsoid A ρ, ⟪b - bStar, v - bStar⟫_ℝ ≤ 0`. -/
theorem exists_mem_ellipsoid_norm_sub_eq_infDist (A : Matrix m n ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (b : EuclideanSpace ℝ m) :
    ∃ bStar ∈ ellipsoid A ρ,
      ‖b - bStar‖ = Metric.infDist b (ellipsoid A ρ) ∧
        ∀ v ∈ ellipsoid A ρ, ⟪b - bStar, v - bStar⟫_ℝ ≤ 0 := by
  have hne : (ellipsoid A ρ).Nonempty := ⟨0, zero_mem_ellipsoid A hρ⟩
  obtain ⟨bStar, hbStar, hdist⟩ := (isCompact_ellipsoid A ρ).exists_infDist_eq_dist hne b
  have hiInf : ‖b - bStar‖ = ⨅ w : ellipsoid A ρ, ‖b - w‖ := by
    rw [← dist_eq_norm, ← hdist, Metric.infDist_eq_iInf]; simp only [dist_eq_norm]
  exact ⟨bStar, hbStar, by rw [← dist_eq_norm, hdist],
    (norm_eq_iInf_iff_real_inner_le_zero (convex_ellipsoid A ρ) hbStar).mp hiInf⟩
/-- Positivity of `Metric.infDist b (ellipsoid A ρ)` characterizes `b ∉ ellipsoid A ρ` when
`0 ≤ ρ`. -/
theorem infDist_ellipsoid_pos_iff (A : Matrix m n ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (b : EuclideanSpace ℝ m) :
    0 < Metric.infDist b (ellipsoid A ρ) ↔ b ∉ ellipsoid A ρ := by
  refine ⟨fun hpos hb ↦ (Metric.infDist_zero_of_mem hb ▸ hpos).false, fun hb ↦ ?_⟩
  obtain ⟨bStar, hbStar, hdist, _⟩ := exists_mem_ellipsoid_norm_sub_eq_infDist A hρ b
  rw [← hdist, norm_sub_pos_iff]; exact fun h ↦ hb (h ▸ hbStar)
/-- If `b ∉ ellipsoid A ρ` (`0 ≤ ρ`), the metric projection `bStar` of `b` onto `ellipsoid A ρ` is
an ellipsoid witness (`IsEllipsoidWitness`). -/
theorem exists_witness_and_norm_sub_eq_infDist {A : Matrix m n ℝ} {ρ : ℝ}
    {b : EuclideanSpace ℝ m} (hρ : 0 ≤ ρ) (hb : b ∉ ellipsoid A ρ) :
    ∃ bStar, IsEllipsoidWitness A ρ b bStar ∧ ‖b - bStar‖ = Metric.infDist b (ellipsoid A ρ) := by
  obtain ⟨bStar, hbStar, hdist, hvar⟩ := exists_mem_ellipsoid_norm_sub_eq_infDist A hρ b
  have hne : bStar ≠ b := fun h ↦ hb (h ▸ hbStar)
  refine ⟨bStar, isEllipsoidWitness_iff_forall_lt.mpr ⟨hbStar, hne, fun v hv ↦ ?_⟩, hdist⟩
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsplit : b - v = (b - bStar) - (v - bStar) := by abel
  have hid : ‖b - v‖ ^ 2 = ‖b - bStar‖ ^ 2 - 2 * ⟪b - bStar, v - bStar⟫_ℝ + ‖bStar - v‖ ^ 2 := by
    rw [hsplit, norm_sub_sq_real, norm_sub_rev v bStar]
  have hpos : 0 < ‖b - bStar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne.symm)
  linarith [hvar v hv]

/-- **Distance Duality (witness form)**: for `0 ≤ ρ`, `b ∉ ellipsoid A ρ` if and only if there
exists an ellipsoid witness `b'`. -/
theorem not_mem_ellipsoid_iff_exists_witness {A : Matrix m n ℝ} {ρ : ℝ}
    {b : EuclideanSpace ℝ m} (hρ : 0 ≤ ρ) :
    b ∉ ellipsoid A ρ ↔ ∃ b', IsEllipsoidWitness A ρ b b' :=
  ⟨fun hb ↦ let ⟨bStar, hw, _⟩ := exists_witness_and_norm_sub_eq_infDist hρ hb; ⟨bStar, hw⟩,
    fun ⟨_, hw⟩ ↦ hw.not_mem_ellipsoid⟩
/-- **Distance Duality (strict-pivot witness form)**: for `0 ≤ ρ`, `b ∉ ellipsoid A ρ` if and only
if there exists a strict-pivot witness `b'`. -/
theorem not_mem_ellipsoid_iff_exists_strictPivotWitness {A : Matrix m n ℝ} {ρ : ℝ}
    {b : EuclideanSpace ℝ m} (hρ : 0 ≤ ρ) :
    b ∉ ellipsoid A ρ ↔ ∃ b', IsStrictPivotWitness A ρ b b' :=
  ⟨fun hb ↦ let ⟨bStar, hw⟩ := (not_mem_ellipsoid_iff_exists_witness hρ).mp hb
    ⟨bStar, hw.isStrictPivotWitness⟩,
    fun ⟨_, hw⟩ ↦ hw.not_mem_ellipsoid⟩
/-- **Distance Duality (strict-pivot form)**: for `0 ≤ ρ`, `b ∈ ellipsoid A ρ` if and only if every
`b' ∈ ellipsoid A ρ` with `b' ≠ b` admits a strict ellipsoid pivot. -/
theorem mem_ellipsoid_iff_forall_exists_strictPivot {A : Matrix m n ℝ} {ρ : ℝ}
    {b : EuclideanSpace ℝ m} (hρ : 0 ≤ ρ) :
    b ∈ ellipsoid A ρ ↔
      ∀ b' ∈ ellipsoid A ρ, b' ≠ b → ∃ v, IsStrictEllipsoidPivot A ρ b b' v := by
  refine ⟨fun hb b' _ _ ↦ ⟨b, isStrictEllipsoidPivot_self hb b'⟩, fun hall ↦ ?_⟩
  by_contra hb
  obtain ⟨b', hw⟩ := (not_mem_ellipsoid_iff_exists_strictPivotWitness hρ).mp hb
  exact hw.not_exists_strictPivot (hall b' hw.mem_ellipsoid hw.ne)
/-- **Distance Duality (ordinary-pivot form)**: for `0 ≤ ρ`, `b ∈ ellipsoid A ρ` if and only if
every `b' ∈ ellipsoid A ρ` with `b' ≠ b` admits an ellipsoid pivot. -/
theorem mem_ellipsoid_iff_forall_exists_pivot {A : Matrix m n ℝ} {ρ : ℝ}
    {b : EuclideanSpace ℝ m} (hρ : 0 ≤ ρ) :
    b ∈ ellipsoid A ρ ↔
      ∀ b' ∈ ellipsoid A ρ, b' ≠ b → ∃ v, IsEllipsoidPivot A ρ b b' v := by
  refine ⟨fun hb b' _ _ ↦ ⟨b, isEllipsoidPivot_self hb b'⟩, fun hall ↦ ?_⟩
  by_contra hb
  obtain ⟨b', hw⟩ := (not_mem_ellipsoid_iff_exists_witness hρ).mp hb
  exact hw.not_exists_pivot (hall b' hw.mem_ellipsoid hw.ne)
/-- Lower witness distance bound: every ellipsoid witness `b'` satisfies
`Metric.infDist b (ellipsoid A ρ) ≤ ‖b - b'‖`. -/
theorem IsEllipsoidWitness.infDist_le_norm_sub {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (h : IsEllipsoidWitness A ρ b b') :
    Metric.infDist b (ellipsoid A ρ) ≤ ‖b - b'‖ := by
  simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := b) h.mem_ellipsoid
/-- Strict upper witness distance bound: every ellipsoid witness `b'` satisfies
`‖b - b'‖ < 2 * Metric.infDist b (ellipsoid A ρ)`. -/
theorem IsEllipsoidWitness.norm_sub_lt_two_mul_infDist {A : Matrix m n ℝ} {ρ : ℝ}
    {b b' : EuclideanSpace ℝ m} (h : IsEllipsoidWitness A ρ b b') :
    ‖b - b'‖ < 2 * Metric.infDist b (ellipsoid A ρ) := by
  obtain ⟨bStar, hbStar, hdist, _⟩ := exists_mem_ellipsoid_norm_sub_eq_infDist A h.radius_nonneg b
  have hlt : ‖b' - bStar‖ < ‖b - bStar‖ := h.norm_sub_lt hbStar
  calc ‖b - b'‖ = ‖(b - bStar) + (bStar - b')‖ := by congr 1; abel
    _ ≤ ‖b - bStar‖ + ‖bStar - b'‖ := norm_add_le _ _
    _ = ‖b - bStar‖ + ‖b' - bStar‖ := by rw [norm_sub_rev bStar b']
    _ < 2 * Metric.infDist b (ellipsoid A ρ) := by linarith

end DistanceDuality

end Papers.arxiv_2304_12168
