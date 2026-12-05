module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Bursics, Péter Komjáth, "A coloring
   of the plane without monochromatic right triangles", arXiv:2302.12215 (v1),
   https://arxiv.org/abs/2302.12215. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12215.PlaneGeometry
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Circumcenter

import PaperLib.Geometry.Euclidean.AnnulusTrilateration
import Mathlib.Geometry.Euclidean.Angle.Sphere

/-!
# Right Triangles, Perpendicular Lines, Thales Circles, and Circumcircles

Euclidean triangle and circle geometry on `EuclideanSpace ℝ (Fin 2)` supporting the
Bursics--Komjáth coloring construction (`arXiv:2302.12215v1`,
`main.tex`): right-angled triples, perpendicular lines,
unique perpendiculars through a point, Thales circles, antipodal points, and circumcircles of
non-collinear triples.

## Main declarations

* `Papers.arxiv_2302_12215.IsRightTriangle`, `Papers.arxiv_2302_12215.isRightTriangle_def`,
  `Papers.arxiv_2302_12215.isRightTriangle_iff`,
  `Papers.arxiv_2302_12215.isRightTriangle_iff_angle`,
  `Papers.arxiv_2302_12215.IsRightTriangle.symm`,
  `Papers.arxiv_2302_12215.IsRightTriangle.ne_hypotenuse`,
  `Papers.arxiv_2302_12215.IsRightTriangle.not_collinear`: right-angled triples with right angle
  at the middle vertex.
* `Papers.arxiv_2302_12215.ArePerpLines`, `Papers.arxiv_2302_12215.arePerpLines_def`,
  `Papers.arxiv_2302_12215.arePerpLines_iff`,
  `Papers.arxiv_2302_12215.ArePerpLines.symm`,
  `Papers.arxiv_2302_12215.ArePerpLines.isPlanarLine_left`,
  `Papers.arxiv_2302_12215.ArePerpLines.isPlanarLine_right`,
  `Papers.arxiv_2302_12215.arePerpLines_rulerLine_iff`,
  `Papers.arxiv_2302_12215.ArePerpLines.ne`,
  `Papers.arxiv_2302_12215.ArePerpLines.existsUnique_inter`,
  `Papers.arxiv_2302_12215.arePerpLines_of_isRightTriangle`,
  `Papers.arxiv_2302_12215.perpLineThrough`,
  `Papers.arxiv_2302_12215.perpLineThrough_def`,
  `Papers.arxiv_2302_12215.mem_perpLineThrough_self`,
  `Papers.arxiv_2302_12215.isPlanarLine_perpLineThrough`,
  `Papers.arxiv_2302_12215.arePerpLines_perpLineThrough`,
  `Papers.arxiv_2302_12215.eq_perpLineThrough_of_arePerpLines`: perpendicular lines and unique
  perpendiculars through a point.
* `Papers.arxiv_2302_12215.thalesCircle`, `Papers.arxiv_2302_12215.thalesCircle_def`,
  `Papers.arxiv_2302_12215.left_mem_thalesCircle`,
  `Papers.arxiv_2302_12215.right_mem_thalesCircle`,
  `Papers.arxiv_2302_12215.isPlanarCircle_thalesCircle`,
  `Papers.arxiv_2302_12215.isRightTriangle_iff_mem_thalesCircle`,
  `Papers.arxiv_2302_12215.AreAntipodalOn`, `Papers.arxiv_2302_12215.areAntipodalOn_def`,
  `Papers.arxiv_2302_12215.areAntipodalOn_iff`,
  `Papers.arxiv_2302_12215.AreAntipodalOn.isPlanarCircle`,
  `Papers.arxiv_2302_12215.AreAntipodalOn.symm`,
  `Papers.arxiv_2302_12215.AreAntipodalOn.ne`,
  `Papers.arxiv_2302_12215.AreAntipodalOn.left_mem`,
  `Papers.arxiv_2302_12215.AreAntipodalOn.right_mem`,
  `Papers.arxiv_2302_12215.AreAntipodalOn.eq_thalesCircle`,
  `Papers.arxiv_2302_12215.areAntipodalOn_thalesCircle`,
  `Papers.arxiv_2302_12215.antipodalPoint`, `Papers.arxiv_2302_12215.antipodalPoint_def`,
  `Papers.arxiv_2302_12215.areAntipodalOn_antipodalPoint`,
  `Papers.arxiv_2302_12215.AreAntipodalOn.eq_antipodalPoint`,
  `Papers.arxiv_2302_12215.antipodalPoint_mem_of_mem`,
  `Papers.arxiv_2302_12215.thales_rightAngle_of_areAntipodalOn`,
  `Papers.arxiv_2302_12215.arePerpLines_of_antipodalOn`,
  `Papers.arxiv_2302_12215.areAntipodalOn_of_mem_circle_of_isRightTriangle`: Thales circles,
  antipodal pairs, and right-angle characterizations.
* `Papers.arxiv_2302_12215.circumcircleOfTriple`,
  `Papers.arxiv_2302_12215.circumcircleOfTriple_def`,
  `Papers.arxiv_2302_12215.isPlanarCircle_circumcircleOfTriple`,
  `Papers.arxiv_2302_12215.mem_circumcircleOfTriple`,
  `Papers.arxiv_2302_12215.eq_circumcircleOfTriple_of_mem`,
  `Papers.arxiv_2302_12215.not_collinear_of_mem_circle`: circumcircles of non-collinear triples.

## Source correspondence

* Source paper: Balázs Bursics and Péter Komjáth, *A coloring of the plane without monochromatic
  right triangles*, `arXiv:2302.12215v1` (`main.tex`):
  - Elementary closure operations (1)--(5) and Claims 1, 4, and 7: Thales circles
    (`thalesCircle`), circumcircles (`circumcircleOfTriple`), antipodal points (`AreAntipodalOn`,
    `antipodalPoint`), perpendicular lines (`ArePerpLines`, `perpLineThrough`), and Thales
    right-angle / converse (`thales_rightAngle_of_areAntipodalOn`, `arePerpLines_of_antipodalOn`,
    `areAntipodalOn_of_mem_circle_of_isRightTriangle`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_12215

open EuclideanGeometry Metric Set
open scoped Real InnerProductSpace

/-! ### Right triangles -/

section RightTriangles

/-- `IsRightTriangle x y z` holds when `x, y, z` form a non-degenerate right-angled triangle
with the right angle at `y`. -/
def IsRightTriangle (x y z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  x ≠ y ∧ z ≠ y ∧ inner ℝ (x - y) (z - y) = 0

/-- Definitional unfolding of `IsRightTriangle`. -/
lemma isRightTriangle_def (x y z : EuclideanSpace ℝ (Fin 2)) :
    IsRightTriangle x y z ↔ x ≠ y ∧ z ≠ y ∧ inner ℝ (x - y) (z - y) = 0 := by
  rfl

/-- Characterization of `IsRightTriangle`. -/
@[simp, grind =]
lemma isRightTriangle_iff {x y z : EuclideanSpace ℝ (Fin 2)} :
    IsRightTriangle x y z ↔ x ≠ y ∧ z ≠ y ∧ inner ℝ (x - y) (z - y) = 0 := by
  rfl

/-- Angle characterization of `IsRightTriangle`. -/
theorem isRightTriangle_iff_angle {x y z : EuclideanSpace ℝ (Fin 2)} :
    IsRightTriangle x y z ↔ x ≠ y ∧ z ≠ y ∧ ∠ x y z = π / 2 := by
  rw [isRightTriangle_iff, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]

/-- Symmetry of `IsRightTriangle` in the two legs. -/
lemma IsRightTriangle.symm {x y z : EuclideanSpace ℝ (Fin 2)} (h : IsRightTriangle x y z) :
    IsRightTriangle z y x := by
  rw [isRightTriangle_iff] at h ⊢
  exact ⟨h.2.1, h.1, by rw [real_inner_comm]; exact h.2.2⟩

/-- The non-right vertices of a right triangle are distinct. -/
lemma IsRightTriangle.ne_hypotenuse {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : IsRightTriangle x y z) : x ≠ z := by
  rw [isRightTriangle_iff] at h
  intro hxz
  subst hxz
  have hzero : inner ℝ (x - y) (x - y) = 0 := h.2.2
  rw [inner_self_eq_zero, sub_eq_zero] at hzero
  exact h.1 hzero

/-- The three vertices of a right triangle are non-collinear. -/
theorem IsRightTriangle.not_collinear {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : IsRightTriangle x y z) :
    ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isRightTriangle_iff] at h
  have hlag := planarCross_sq_add_inner_sq (x - y) (z - y)
  rw [h.2.2] at hlag
  have hpos : 0 < ‖x - y‖ ^ 2 * ‖z - y‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.1)))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.2.1)))
  have hcross : planarCross (x - y) (z - y) ≠ 0 := by
    intro hc
    rw [hc] at hlag
    linarith
  rw [Set.insert_comm x y]
  exact (planarCross_ne_zero_iff_not_collinear y x z).mp hcross

end RightTriangles

/-! ### Perpendicular lines -/

section PerpLines

/-- `ArePerpLines L₁ L₂` holds when `L₁` and `L₂` are planar lines with orthogonal direction
vectors. -/
def ArePerpLines (L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsPlanarLine L₁ ∧ IsPlanarLine L₂ ∧
    ∀ a₁ ∈ L₁, ∀ b₁ ∈ L₁, ∀ a₂ ∈ L₂, ∀ b₂ ∈ L₂, inner ℝ (a₁ - b₁) (a₂ - b₂) = 0

/-- Definitional unfolding of `ArePerpLines`. -/
lemma arePerpLines_def (L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    ArePerpLines L₁ L₂ ↔
      IsPlanarLine L₁ ∧ IsPlanarLine L₂ ∧
        ∀ a₁ ∈ L₁, ∀ b₁ ∈ L₁, ∀ a₂ ∈ L₂, ∀ b₂ ∈ L₂, inner ℝ (a₁ - b₁) (a₂ - b₂) = 0 := by
  rfl

/-- Characterization of `ArePerpLines`. -/
@[simp, grind =]
lemma arePerpLines_iff {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))} :
    ArePerpLines L₁ L₂ ↔
      IsPlanarLine L₁ ∧ IsPlanarLine L₂ ∧
        ∀ a₁ ∈ L₁, ∀ b₁ ∈ L₁, ∀ a₂ ∈ L₂, ∀ b₂ ∈ L₂, inner ℝ (a₁ - b₁) (a₂ - b₂) = 0 := by
  rfl

/-- Symmetry of `ArePerpLines`. -/
lemma ArePerpLines.symm {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))} (h : ArePerpLines L₁ L₂) :
    ArePerpLines L₂ L₁ := by
  rw [arePerpLines_iff] at h ⊢
  exact ⟨h.2.1, h.1, fun a₂ ha₂ b₂ hb₂ a₁ ha₁ b₁ hb₁ ↦ by
    rw [real_inner_comm]; exact h.2.2 a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂⟩

/-- The first argument of `ArePerpLines` is a planar line. -/
lemma ArePerpLines.isPlanarLine_left {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : ArePerpLines L₁ L₂) : IsPlanarLine L₁ :=
  (arePerpLines_iff.mp h).1

/-- The second argument of `ArePerpLines` is a planar line. -/
lemma ArePerpLines.isPlanarLine_right {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : ArePerpLines L₁ L₂) : IsPlanarLine L₂ :=
  (arePerpLines_iff.mp h).2.1

/-- Perpendicularity of two ruler lines in terms of the inner product of their direction vectors. -/
theorem arePerpLines_rulerLine_iff {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : p₁ ≠ q₁) (h₂ : p₂ ≠ q₂) :
    ArePerpLines (rulerLine p₁ q₁) (rulerLine p₂ q₂) ↔ inner ℝ (p₁ - q₁) (p₂ - q₂) = 0 := by
  constructor
  · intro h
    exact (arePerpLines_iff.mp h).2.2 p₁ (left_mem_rulerLine p₁ q₁) q₁ (right_mem_rulerLine p₁ q₁)
      p₂ (left_mem_rulerLine p₂ q₂) q₂ (right_mem_rulerLine p₂ q₂)
  · intro hinner
    refine arePerpLines_iff.mpr ⟨isPlanarLine_rulerLine h₁, isPlanarLine_rulerLine h₂, ?_⟩
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂
    obtain ⟨s₁, rfl⟩ := (mem_rulerLine_iff h₁).mp ha₁
    obtain ⟨t₁, rfl⟩ := (mem_rulerLine_iff h₁).mp hb₁
    obtain ⟨s₂, rfl⟩ := (mem_rulerLine_iff h₂).mp ha₂
    obtain ⟨t₂, rfl⟩ := (mem_rulerLine_iff h₂).mp hb₂
    have hd₁ : AffineMap.lineMap p₁ q₁ s₁ - AffineMap.lineMap p₁ q₁ t₁ =
        (t₁ - s₁) • (p₁ - q₁) := by
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      module
    have hd₂ : AffineMap.lineMap p₂ q₂ s₂ - AffineMap.lineMap p₂ q₂ t₂ =
        (t₂ - s₂) • (p₂ - q₂) := by
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
      module
    rw [hd₁, hd₂, real_inner_smul_left, real_inner_smul_right, hinner, mul_zero, mul_zero]

/-- Two perpendicular planar lines are distinct. -/
theorem ArePerpLines.ne {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))} (h : ArePerpLines L₁ L₂) :
    L₁ ≠ L₂ := by
  intro heq
  subst heq
  obtain ⟨p, hp, q, hq, hpq⟩ := h.isPlanarLine_left.exists_ne_mem
  have hzero := (arePerpLines_iff.mp h).2.2 p hp q hq p hp q hq
  rw [inner_self_eq_zero, sub_eq_zero] at hzero
  exact hpq hzero

/-- Two perpendicular planar lines intersect in a unique point. -/
theorem ArePerpLines.existsUnique_inter {L₁ L₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : ArePerpLines L₁ L₂) : ∃! x : EuclideanSpace ℝ (Fin 2), x ∈ L₁ ∩ L₂ := by
  have h' := arePerpLines_iff.mp h
  obtain ⟨p₁, q₁, h₁, rfl⟩ := isPlanarLine_iff.mp h'.1
  obtain ⟨p₂, q₂, h₂, rfl⟩ := isPlanarLine_iff.mp h'.2.1
  have hinner : inner ℝ (q₁ - p₁) (q₂ - p₂) = 0 :=
    h'.2.2 q₁ (right_mem_rulerLine p₁ q₁) p₁ (left_mem_rulerLine p₁ q₁)
      q₂ (right_mem_rulerLine p₂ q₂) p₂ (left_mem_rulerLine p₂ q₂)
  have hinner_rev : inner ℝ (q₂ - p₂) (q₁ - p₁) = 0 := by
    rw [real_inner_comm]
    exact hinner
  set v₁ : EuclideanSpace ℝ (Fin 2) := q₁ - p₁
  set v₂ : EuclideanSpace ℝ (Fin 2) := q₂ - p₂
  have hv₁ : v₁ ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hv₂ : v₂ ≠ 0 := sub_ne_zero.mpr h₂.symm
  have hn₁ : ‖v₁‖ ≠ 0 := norm_ne_zero_iff.mpr hv₁
  have hn₂ : ‖v₂‖ ≠ 0 := norm_ne_zero_iff.mpr hv₂
  set t₁ : ℝ := inner ℝ (p₂ - p₁) v₁ / ‖v₁‖ ^ 2
  set t₂ : ℝ := -(inner ℝ (p₂ - p₁) v₂) / ‖v₂‖ ^ 2
  set x : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap p₁ q₁ t₁
  set x' : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap p₂ q₂ t₂
  set w : EuclideanSpace ℝ (Fin 2) := x - x'
  have hw_eq : w = (p₁ - p₂) + t₁ • v₁ - t₂ • v₂ := by
    simp only [w, x, x', v₁, v₂, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    module
  have hw₁ : inner ℝ w v₁ = 0 := by
    rw [hw_eq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hinner_rev, mul_zero, sub_zero]
    have hneg : inner ℝ (p₁ - p₂) v₁ = -inner ℝ (p₂ - p₁) v₁ := by
      rw [← neg_sub p₂ p₁, inner_neg_left]
    rw [hneg]
    dsimp [t₁]
    field_simp [hn₁]
    ring
  have hw₂ : inner ℝ w v₂ = 0 := by
    rw [hw_eq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hinner, mul_zero, add_zero, real_inner_self_eq_norm_sq]
    have hneg : inner ℝ (p₁ - p₂) v₂ = -inner ℝ (p₂ - p₁) v₂ := by
      rw [← neg_sub p₂ p₁, inner_neg_left]
    rw [hneg]
    dsimp [t₂]
    field_simp [hn₂]
    ring
  set u₁ : EuclideanSpace ℝ (Fin 2) := ‖v₁‖⁻¹ • v₁
  set u₂ : EuclideanSpace ℝ (Fin 2) := ‖v₂‖⁻¹ • v₂
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₁)), inv_mul_cancel₀ hn₁]
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₂)), inv_mul_cancel₀ hn₂]
  have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
    simp [u₁, u₂, real_inner_smul_left, real_inner_smul_right, hinner]
  have hwu₁ : inner ℝ w u₁ = 0 := by simp [u₁, real_inner_smul_right, hw₁]
  have hwu₂ : inner ℝ w u₂ = 0 := by simp [u₂, real_inner_smul_right, hw₂]
  have hgram := unit_gramian_norm_sq_mul_one_sub_inner_sq hu₁ hu₂ w
  rw [hu₁₂, hwu₁, hwu₂] at hgram
  have hwnorm : ‖w‖ = 0 := by nlinarith
  have hxx' : x = x' := sub_eq_zero.mp (norm_eq_zero.mp hwnorm)
  refine ⟨x, ⟨(mem_rulerLine_iff h₁).mpr ⟨t₁, rfl⟩, ?_⟩, ?_⟩
  · rw [hxx']
    exact (mem_rulerLine_iff h₂).mpr ⟨t₂, rfl⟩
  · intro y hy
    have hzero := h'.2.2 y hy.1 x ((mem_rulerLine_iff h₁).mpr ⟨t₁, rfl⟩)
      y hy.2 x (hxx' ▸ (mem_rulerLine_iff h₂).mpr ⟨t₂, rfl⟩)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- The legs of a right triangle span perpendicular lines. -/
theorem arePerpLines_of_isRightTriangle {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : IsRightTriangle x y z) :
    ArePerpLines (rulerLine x y) (rulerLine y z) := by
  rw [isRightTriangle_iff] at h
  refine (arePerpLines_rulerLine_iff h.1 h.2.1.symm).mpr ?_
  rw [← neg_sub z y, inner_neg_right, h.2.2, neg_zero]

/-- The line perpendicular to `L` passing through `x`. -/
noncomputable def perpLineThrough (L : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∀ a ∈ L, ∀ b ∈ L, inner ℝ (a - b) (y - x) = 0}

/-- Definitional unfolding of `perpLineThrough`. -/
lemma perpLineThrough_def (L : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    perpLineThrough L x = {y | ∀ a ∈ L, ∀ b ∈ L, inner ℝ (a - b) (y - x) = 0} := by
  rfl

/-- Membership characterization for `perpLineThrough`. -/
@[grind =]
lemma mem_perpLineThrough_iff {L : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ perpLineThrough L x ↔ ∀ a ∈ L, ∀ b ∈ L, inner ℝ (a - b) (y - x) = 0 := by
  rfl

/-- Any point `x` lies on `perpLineThrough L x`. -/
@[simp]
lemma mem_perpLineThrough_self (L : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : x ∈ perpLineThrough L x := by
  simp [perpLineThrough_def]

private lemma perpLineThrough_rulerLine {p q x : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    perpLineThrough (rulerLine p q) x = rulerLine x (x + rot90 (q - p)) := by
  set v : EuclideanSpace ℝ (Fin 2) := q - p
  have hv : v ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hrot : rot90 v ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_rot90, norm_ne_zero_iff]
    exact hv
  have hxq : x ≠ x + rot90 v := fun h ↦ hrot (by simpa using h.symm)
  ext y
  constructor
  · intro hy
    have hinner : inner ℝ v (y - x) = 0 :=
      (mem_perpLineThrough_iff.mp hy) q (right_mem_rulerLine p q) p (left_mem_rulerLine p q)
    set u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hyu : inner ℝ (y - x) u = 0 := by
      rw [real_inner_comm, real_inner_smul_left, hinner, mul_zero]
    have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (y - x)
    rw [hyu, zero_smul, zero_add] at hdecomp
    have hrot_u : rot90 u = ‖v‖⁻¹ • rot90 v := rot90_smul ‖v‖⁻¹ v
    have hdecomp' : y - x = (inner ℝ (y - x) (rot90 u) * ‖v‖⁻¹) • rot90 v := by
      calc y - x = inner ℝ (y - x) (rot90 u) • rot90 u := hdecomp
        _ = inner ℝ (y - x) (rot90 u) • (‖v‖⁻¹ • rot90 v) := by rw [hrot_u]
        _ = (inner ℝ (y - x) (rot90 u) * ‖v‖⁻¹) • rot90 v := smul_smul _ _ _
    rw [mem_rulerLine_iff hxq]
    refine ⟨inner ℝ (y - x) (rot90 u) * ‖v‖⁻¹, ?_⟩
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_sub_cancel_left]
    rw [← hdecomp']
    abel
  · intro hy
    rw [mem_perpLineThrough_iff]
    intro a ha b hb
    obtain ⟨t, rfl⟩ := (mem_rulerLine_iff hxq).mp hy
    obtain ⟨s₁, rfl⟩ := (mem_rulerLine_iff hpq).mp ha
    obtain ⟨s₂, rfl⟩ := (mem_rulerLine_iff hpq).mp hb
    have hab : AffineMap.lineMap p q s₁ - AffineMap.lineMap p q s₂ = (s₁ - s₂) • v := by
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, v]
      module
    have hyx : AffineMap.lineMap x (x + rot90 v) t - x = t • rot90 v := by
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_sub_cancel_left]
      module
    rw [hab, hyx, real_inner_smul_left, real_inner_smul_right, inner_self_rot90, mul_zero,
      mul_zero]

/-- For a planar line `L`, `perpLineThrough L x` is a planar line. -/
theorem isPlanarLine_perpLineThrough {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsPlanarLine L)
    (x : EuclideanSpace ℝ (Fin 2)) : IsPlanarLine (perpLineThrough L x) := by
  obtain ⟨p, q, hpq, rfl⟩ := isPlanarLine_iff.mp hL
  rw [perpLineThrough_rulerLine hpq]
  have hrot : rot90 (q - p) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_rot90, norm_ne_zero_iff]
    exact sub_ne_zero.mpr hpq.symm
  exact isPlanarLine_rulerLine fun h ↦ hrot (by simpa using h.symm)

/-- For a planar line `L`, `perpLineThrough L x` is perpendicular to `L`. -/
theorem arePerpLines_perpLineThrough {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsPlanarLine L)
    (x : EuclideanSpace ℝ (Fin 2)) : ArePerpLines L (perpLineThrough L x) := by
  refine arePerpLines_iff.mpr ⟨hL, isPlanarLine_perpLineThrough hL x,
    fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ ↦ ?_⟩
  rw [mem_perpLineThrough_iff] at ha₂ hb₂
  rw [show a₂ - b₂ = (a₂ - x) - (b₂ - x) by abel, inner_sub_right,
    ha₂ a₁ ha₁ b₁ hb₁, hb₂ a₁ ha₁ b₁ hb₁, sub_zero]

/-- Any line perpendicular to `L` and passing through `x` equals `perpLineThrough L x`. -/
theorem eq_perpLineThrough_of_arePerpLines {L L' : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (h : ArePerpLines L L') (hx : x ∈ L') :
    L' = perpLineThrough L x := by
  have hsub : L' ⊆ perpLineThrough L x := fun y hy ↦
    mem_perpLineThrough_iff.mpr fun a ha b hb ↦ (arePerpLines_iff.mp h).2.2 a ha b hb y hy x hx
  obtain ⟨u, hu, v, hv, huv⟩ := h.isPlanarLine_right.exists_ne_mem
  have hex : ∃ z ∈ L', z ≠ x := by
    by_cases hux : u = x
    · exact ⟨v, hv, fun hvx ↦ huv (hux.trans hvx.symm)⟩
    · exact ⟨u, hu, hux⟩
  obtain ⟨z, hz, hzx⟩ := hex
  have hL' : L' = rulerLine x z :=
    h.isPlanarLine_right.eq_rulerLine_of_mem_of_mem_of_ne hzx.symm hx hz
  have hperp : perpLineThrough L x = rulerLine x z :=
    (isPlanarLine_perpLineThrough h.isPlanarLine_left x).eq_rulerLine_of_mem_of_mem_of_ne
      hzx.symm (mem_perpLineThrough_self L x) (hsub hz)
  exact hL'.trans hperp.symm

end PerpLines

/-! ### Thales circles and antipodal points -/

section ThalesAndAntipodal

/-- The Thales circle having diameter endpoints `x` and `y`. -/
noncomputable def thalesCircle (x y : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ((Sphere.ofDiameter x y : Sphere (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `thalesCircle`. -/
lemma thalesCircle_def (x y : EuclideanSpace ℝ (Fin 2)) :
    thalesCircle x y =
      ((Sphere.ofDiameter x y : Sphere (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- The first endpoint lies on `thalesCircle x y`. -/
@[simp]
lemma left_mem_thalesCircle (x y : EuclideanSpace ℝ (Fin 2)) : x ∈ thalesCircle x y :=
  (Sphere.isDiameter_ofDiameter x y).left_mem

/-- The second endpoint lies on `thalesCircle x y`. -/
@[simp]
lemma right_mem_thalesCircle (x y : EuclideanSpace ℝ (Fin 2)) : y ∈ thalesCircle x y :=
  (Sphere.isDiameter_ofDiameter x y).right_mem

/-- For distinct `x ≠ y`, `thalesCircle x y` is a planar circle. -/
lemma isPlanarCircle_thalesCircle {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    IsPlanarCircle (thalesCircle x y) :=
  isPlanarCircle_sphere ((Sphere.isDiameter_ofDiameter x y).left_ne_right_iff_radius_pos.mp hxy)

/-- Thales' theorem: `x, y, z` form a right triangle at `y` if and only if `y` differs from
`x` and `z` and lies on `thalesCircle x z`. -/
theorem isRightTriangle_iff_mem_thalesCircle {x y z : EuclideanSpace ℝ (Fin 2)} :
    IsRightTriangle x y z ↔ x ≠ y ∧ z ≠ y ∧ y ∈ thalesCircle x z := by
  rw [isRightTriangle_iff_angle, thalesCircle_def, Sphere.mem_coe,
    Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter]

/-- `AreAntipodalOn C x y` holds when `C` is a positive-radius planar circle on which `x` and `y`
form a diameter. -/
def AreAntipodalOn (C : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ s : Sphere (EuclideanSpace ℝ (Fin 2)),
    0 < s.radius ∧ C = (s : Set (EuclideanSpace ℝ (Fin 2))) ∧ s.IsDiameter x y

/-- Definitional unfolding of `AreAntipodalOn`. -/
lemma areAntipodalOn_def (C : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    AreAntipodalOn C x y ↔
      ∃ s : Sphere (EuclideanSpace ℝ (Fin 2)),
        0 < s.radius ∧ C = (s : Set (EuclideanSpace ℝ (Fin 2))) ∧ s.IsDiameter x y := by
  rfl

/-- Characterization of `AreAntipodalOn`. -/
@[simp, grind =]
lemma areAntipodalOn_iff {C : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} :
    AreAntipodalOn C x y ↔
      ∃ s : Sphere (EuclideanSpace ℝ (Fin 2)),
        0 < s.radius ∧ C = (s : Set (EuclideanSpace ℝ (Fin 2))) ∧ s.IsDiameter x y := by
  rfl

/-- If `x` and `y` are antipodal on `C`, then `C` is a planar circle. -/
lemma AreAntipodalOn.isPlanarCircle {C : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : AreAntipodalOn C x y) : IsPlanarCircle C :=
  let ⟨s, hs, hC, _⟩ := areAntipodalOn_iff.mp h
  isPlanarCircle_iff.mpr ⟨s, hs, hC⟩

/-- Symmetry of `AreAntipodalOn` in its two points. -/
lemma AreAntipodalOn.symm {C : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : AreAntipodalOn C x y) : AreAntipodalOn C y x :=
  let ⟨s, hs, hC, hd⟩ := areAntipodalOn_iff.mp h
  areAntipodalOn_iff.mpr ⟨s, hs, hC, hd.symm⟩

/-- Antipodal points on a planar circle are distinct. -/
lemma AreAntipodalOn.ne {C : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : AreAntipodalOn C x y) : x ≠ y := by
  obtain ⟨s, hs, _, hd⟩ := areAntipodalOn_iff.mp h
  exact hd.left_ne_right_iff_radius_pos.mpr hs

/-- The first antipodal point lies on the circle. -/
lemma AreAntipodalOn.left_mem {C : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : AreAntipodalOn C x y) : x ∈ C := by
  obtain ⟨s, _, rfl, hd⟩ := areAntipodalOn_iff.mp h
  exact hd.left_mem

/-- The second antipodal point lies on the circle. -/
lemma AreAntipodalOn.right_mem {C : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : AreAntipodalOn C x y) : y ∈ C := by
  obtain ⟨s, _, rfl, hd⟩ := areAntipodalOn_iff.mp h
  exact hd.right_mem

/-- A circle with antipodal points `x` and `y` equals `thalesCircle x y`. -/
theorem AreAntipodalOn.eq_thalesCircle {C : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : AreAntipodalOn C x y) :
    C = thalesCircle x y := by
  obtain ⟨s, _, rfl, hd⟩ := areAntipodalOn_iff.mp h
  rw [thalesCircle_def, hd.ofDiameter_eq]

/-- Distinct points `x ≠ y` are antipodal on `thalesCircle x y`. -/
theorem areAntipodalOn_thalesCircle {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    AreAntipodalOn (thalesCircle x y) x y :=
  areAntipodalOn_iff.mpr
    ⟨Sphere.ofDiameter x y,
      (Sphere.isDiameter_ofDiameter x y).left_ne_right_iff_radius_pos.mp hxy,
      thalesCircle_def x y,
      Sphere.isDiameter_ofDiameter x y⟩

/-- The point antipodal to `x` across the center of `sphereOfCircle C`. -/
noncomputable def antipodalPoint (C : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Equiv.pointReflection (sphereOfCircle C).center x

/-- Definitional unfolding of `antipodalPoint`. -/
lemma antipodalPoint_def (C : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    antipodalPoint C x = Equiv.pointReflection (sphereOfCircle C).center x := by
  rfl

/-- For `x` on a planar circle `C`, `x` and `antipodalPoint C x` are antipodal on `C`. -/
theorem areAntipodalOn_antipodalPoint {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPlanarCircle C) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ C) :
    AreAntipodalOn C x (antipodalPoint C x) := by
  refine areAntipodalOn_iff.mpr
    ⟨sphereOfCircle C, sphereOfCircle_radius_pos hC, (coe_sphereOfCircle hC).symm, ?_⟩
  exact Sphere.isDiameter_iff_left_mem_and_pointReflection_center_left.mpr
    ⟨(mem_sphereOfCircle_iff hC).mpr hx, rfl⟩

/-- If `x` and `y` are antipodal on `C`, then `y = antipodalPoint C x`. -/
theorem AreAntipodalOn.eq_antipodalPoint {C : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : AreAntipodalOn C x y) :
    y = antipodalPoint C x := by
  obtain ⟨s, hs, hC, hd⟩ := areAntipodalOn_iff.mp h
  rw [antipodalPoint_def, sphereOfCircle_eq hs hC, hd.pointReflection_center_left]

/-- For `x` on a planar circle `C`, `antipodalPoint C x` also lies on `C`. -/
lemma antipodalPoint_mem_of_mem {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPlanarCircle C)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ C) : antipodalPoint C x ∈ C :=
  (areAntipodalOn_antipodalPoint hC hx).right_mem

/-- Thales' theorem for antipodal endpoints: if `x` and `z` are antipodal on `C` and `y ∈ C`
differs from `x` and `z`, then `x, y, z` form a right triangle at `y`. -/
theorem thales_rightAngle_of_areAntipodalOn {C : Set (EuclideanSpace ℝ (Fin 2))}
    {x y z : EuclideanSpace ℝ (Fin 2)} (h : AreAntipodalOn C x z) (hy : y ∈ C) (hyx : y ≠ x)
    (hyz : y ≠ z) : IsRightTriangle x y z := by
  rw [h.eq_thalesCircle] at hy
  exact isRightTriangle_iff_mem_thalesCircle.mpr ⟨hyx.symm, hyz.symm, hy⟩

/-- Chords from a point `y ∈ C` to antipodal points `x` and `z` on `C` span perpendicular lines. -/
theorem arePerpLines_of_antipodalOn {C : Set (EuclideanSpace ℝ (Fin 2))}
    {x y z : EuclideanSpace ℝ (Fin 2)} (h : AreAntipodalOn C x z) (hy : y ∈ C) (hyx : y ≠ x)
    (hyz : y ≠ z) : ArePerpLines (rulerLine x y) (rulerLine y z) :=
  arePerpLines_of_isRightTriangle (thales_rightAngle_of_areAntipodalOn h hy hyx hyz)

/-- Converse of Thales' theorem on a planar circle: if three points `x, y, z ∈ C` form a right
triangle at `y`, then `x` and `z` are antipodal on `C`. -/
theorem areAntipodalOn_of_mem_circle_of_isRightTriangle {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPlanarCircle C) {x y z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ C) (hy : y ∈ C)
    (hz : z ∈ C) (h : IsRightTriangle x y z) : AreAntipodalOn C x z := by
  have hx' : x ∈ sphereOfCircle C := (mem_sphereOfCircle_iff hC).mpr hx
  have hy' : y ∈ sphereOfCircle C := (mem_sphereOfCircle_iff hC).mpr hy
  have hz' : z ∈ sphereOfCircle C := (mem_sphereOfCircle_iff hC).mpr hz
  have hrt := isRightTriangle_iff.mp h
  have hangle : ∠ x y z = π / 2 := (isRightTriangle_iff_angle.mp h).2.2
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    ⟨finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)⟩
  have hd : (sphereOfCircle C).IsDiameter x z :=
    Sphere.isDiameter_of_angle_eq_pi_div_two hx' hy' hz' hrt.1 hrt.2.1.symm hangle
  exact areAntipodalOn_iff.mpr
    ⟨sphereOfCircle C, sphereOfCircle_radius_pos hC, (coe_sphereOfCircle hC).symm, hd⟩

end ThalesAndAntipodal

/-! ### Circumcircles of non-collinear triples -/

section Circumcircles

/-- The set of points lying on a circle passing through `x`, `y`, and `z` (the unique circumcircle
when `{x, y, z}` is non-collinear). -/
noncomputable def circumcircleOfTriple (x y z : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ c : EuclideanSpace ℝ (Fin 2), ∃ r : ℝ,
    dist x c = r ∧ dist y c = r ∧ dist z c = r ∧ dist p c = r}

/-- Definitional unfolding of `circumcircleOfTriple`. -/
lemma circumcircleOfTriple_def (x y z : EuclideanSpace ℝ (Fin 2)) :
    circumcircleOfTriple x y z =
      {p | ∃ c : EuclideanSpace ℝ (Fin 2), ∃ r : ℝ,
        dist x c = r ∧ dist y c = r ∧ dist z c = r ∧ dist p c = r} := by
  rfl

private lemma ne_of_not_collinear_triple {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hind : AffineIndependent ℝ ![x, y, z] := affineIndependent_iff_not_collinear_set.mpr h
  refine ⟨hind.injective.ne (by decide : (0 : Fin 3) ≠ 1),
    hind.injective.ne (by decide : (0 : Fin 3) ≠ 2),
    hind.injective.ne (by decide : (1 : Fin 3) ≠ 2)⟩

private lemma circumcircleOfTriple_eq_circumsphere {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨![x, y, z], affineIndependent_iff_not_collinear_set.mpr h⟩
    circumcircleOfTriple x y z = (t.circumsphere : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro t
  obtain ⟨hxy, hxz, hyz⟩ := ne_of_not_collinear_triple h
  ext p
  rw [circumcircleOfTriple_def]
  constructor
  · rintro ⟨c, r, hx, hy, hz, hp⟩
    let s : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨c, r⟩
    have hxs : x ∈ s := Sphere.mem_coe.mp (Metric.mem_sphere.mpr hx)
    have hys : y ∈ s := Sphere.mem_coe.mp (Metric.mem_sphere.mpr hy)
    have hzs : z ∈ s := Sphere.mem_coe.mp (Metric.mem_sphere.mpr hz)
    have hps : p ∈ s := Sphere.mem_coe.mp (Metric.mem_sphere.mpr hp)
    have hxt : x ∈ t.circumsphere := t.mem_circumsphere 0
    have hyt : y ∈ t.circumsphere := t.mem_circumsphere 1
    have hzt : z ∈ t.circumsphere := t.mem_circumsphere 2
    have heq : s = t.circumsphere := by
      by_contra hne
      have hdisj := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hne hxy hxs hys hzs hxt hyt hzt
      exact hdisj.elim hxz.symm hyz.symm
    exact Sphere.mem_coe.mpr (heq ▸ hps)
  · intro hp
    refine ⟨t.circumcenter, t.circumradius,
      t.dist_circumcenter_eq_circumradius 0,
      t.dist_circumcenter_eq_circumradius 1,
      t.dist_circumcenter_eq_circumradius 2, ?_⟩
    exact Metric.mem_sphere.mp (Sphere.mem_coe.mp hp)

/-- The circumcircle of three non-collinear planar points is a planar circle. -/
theorem isPlanarCircle_circumcircleOfTriple {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsPlanarCircle (circumcircleOfTriple x y z) := by
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![x, y, z], affineIndependent_iff_not_collinear_set.mpr h⟩
  rw [circumcircleOfTriple_eq_circumsphere h]
  exact isPlanarCircle_sphere t.circumradius_pos

/-- All three vertices of a non-collinear triple lie on its circumcircle. -/
theorem mem_circumcircleOfTriple {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    x ∈ circumcircleOfTriple x y z ∧ y ∈ circumcircleOfTriple x y z ∧
      z ∈ circumcircleOfTriple x y z := by
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![x, y, z], affineIndependent_iff_not_collinear_set.mpr h⟩
  rw [circumcircleOfTriple_eq_circumsphere h]
  exact ⟨t.mem_circumsphere 0, t.mem_circumsphere 1, t.mem_circumsphere 2⟩

/-- Any three distinct points on a planar circle are non-collinear. -/
theorem not_collinear_of_mem_circle {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPlanarCircle C)
    {x y z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨s, _, rfl⟩ := isPlanarCircle_iff.mp hC
  exact affineIndependent_iff_not_collinear_set.mp
    ((Sphere.cospherical s).affineIndependent_of_mem_of_ne hx hy hz hxy hxz hyz)

/-- A planar circle containing three distinct points `x, y, z` equals
`circumcircleOfTriple x y z`. -/
theorem eq_circumcircleOfTriple_of_mem {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPlanarCircle C)
    {x y z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    C = circumcircleOfTriple x y z := by
  have hnc := not_collinear_of_mem_circle hC hx hy hz hxy hyz hxz
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![x, y, z], affineIndependent_iff_not_collinear_set.mpr hnc⟩
  rw [circumcircleOfTriple_eq_circumsphere hnc]
  obtain ⟨s, _, rfl⟩ := isPlanarCircle_iff.mp hC
  have hxt : x ∈ t.circumsphere := t.mem_circumsphere 0
  have hyt : y ∈ t.circumsphere := t.mem_circumsphere 1
  have hzt : z ∈ t.circumsphere := t.mem_circumsphere 2
  have heq : s = t.circumsphere := by
    by_contra hne
    have hdisj := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) hne hxy hx hy hz hxt hyt hzt
    exact hdisj.elim hxz.symm hyz.symm
  rw [heq]

end Circumcircles

end Papers.arxiv_2302_12215
