module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuele Santoprete, "Some Polynomial
   Conditions of Cyclic Quadrilaterals, Tilted Kites and Other Quadrilaterals",
   arXiv:2302.10071, https://arxiv.org/abs/2302.10071. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.OrientedArea
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Planar Four-Point Configurations, Convex Hull Classification, and Concyclic Determinant

This module formalizes the planar geometry preliminaries for four-point configurations in
`EuclideanSpace ℝ (Fin 2)` from Manuele Santoprete, *"Some Polynomial Conditions of Cyclic
Quadrilaterals, Tilted Kites and Other Quadrilaterals"* (`arXiv:2302.10071`):

* **Four-point configuration predicates and signed triangle determinants**: `PairwiseDistinct4`,
  `triDet` (identified with the homogeneous `3 × 3` matrix determinant, `Polygon.homogTriangleDet`,
  `EuclideanGeometry.stdPlaneOrientation.areaForm`, and collinearity), `hullN`, `hullM`,
  `IsConcave4`, `IsConvex4`, `IsDegenerate4`, `HasConvexHullTri`, `HasConvexHullQuad`, and
  `OrderedSequentially4`, together with bridges showing `HasConvexHullQuad → IsConvex4` and
  `HasConvexHullTri → IsConcave4 ∧ ¬ IsConvex4`.
* **Convex hull sign classification**: barycentric coordinate formulas for a fourth point relative
  to a nondegenerate triangle, interior and closed triangle convex-hull sign characterizations,
  the complete 7+1 sign-pattern classification tables for `0 < triDet A B C` and
  `triDet A B C < 0`, unconditional non-concavity `¬ IsConcave4 A B C D`, nondegenerate
  convexity and sequential-order characterizations, and explicit `3`-collinear and `4`-collinear
  counterexamples documenting why non-degeneracy is required for the literal `IsConvex4`
  statement.
* **Concyclic determinant criterion**: `concyclicDet` (the `4 × 4` determinant in `(x^2 + y^2,
  x, y, 1)`) vanishes if and only if the four points are either cospherical or collinear.
* **Planar reflection and affine-isometry helpers**: signed-area negation and exact squared
  distance-difference identities relating `hullN` and `hullM` to reflections across diagonals,
  plus affine-map scaling and orientation-preserving coordinate alignment.

## Main declarations

* `PairwiseDistinct4`, `triDet`, `hullN`, `hullM`, `IsConcave4`, `IsConvex4`, `IsDegenerate4`,
  `HasConvexHullTri`, `HasConvexHullQuad`, `OrderedSequentially4`.
* `triDet_eq_matrix_det`, `triDet_eq_homogTriangleDet`, `triDet_eq_areaForm`,
  `triDet_eq_zero_iff_collinear`, `all_triDet_eq_zero_iff_collinear`, `triDet_affine_identity`,
  `hasConvexHullQuad_iff_triDet_pos`, `HasConvexHullQuad.isConvex4`, `HasConvexHullTri.isConcave4`.
* `triDet_smul_eq_barycentric`, `triDet_barycentric_sum`, `mem_convexHull_tri_iff_of_pos`,
  `mem_interior_convexHull_tri_iff_of_pos`, `thm_hulls_table_pos`, `not_sign_pos_neg_neg_pos`,
  `thm_hulls_table_neg`, `not_sign_neg_pos_pos_neg`, `not_isConcave4_iff`,
  `isConvex4_iff_not_isConcave4_of_not_isDegenerate4`, `isConvex4_iff_of_not_isDegenerate4`,
  `isConvex4_and_orderedSequentially4_iff_of_not_isDegenerate4`.
* `three_collinear_hullN_nonneg_hullM_nonneg_not_isConvex4`,
  `four_collinear_hullN_zero_hullM_zero_not_isConvex4_not_orderedSequentially4`.
* `concyclicDet`, `concyclicDet_eq_cofactor`, `concyclicDet_eq_zero_iff`.
* `triDet_reflection_pair`, `four_mul_triDet_mul_triDet_eq_dist_sq_mul_sub`,
  `triDet_reflection_mid`, `hullN_reflection_mid`, `hullM_reflection_mid`,
  `four_mul_hullN_eq_dist_sq_mul_sub`, `four_mul_hullM_eq_dist_sq_mul_sub`,
  `reflection_pair_eq_self_iff_triDet_eq_zero`, `dist_reflection_ac_eq_iff_hullN_eq_zero`,
  `dist_reflection_bd_eq_iff_hullM_eq_zero`, `triDet_map_affineMap`,
  `exists_orientationPreserving_isometry_pair`.

## Source correspondence

* `cyclic-reorganized.tex` (`arXiv:2302.10071`, Section 2):
  - Configuration predicates and `Δ` determinants (lines 134–179).
  - Convex hull classification theorem (lines 180–219).
  - Concyclic determinant theorem (lines 223–253).
  - Diagonal reflection and isometry helpers supporting Sections 3–4
    (lines 373–468, 662–748, 821–870).

## Formalization Notes

* Under the literal definition of `IsConvex4` (no point contained in the convex hull of the other
  three) and `OrderedSequentially4`, the convex-hull equivalence needs non-degeneracy
  (`¬ IsDegenerate4`): `three_collinear_hullN_nonneg_hullM_nonneg_not_isConvex4` and
  `four_collinear_hullN_zero_hullM_zero_not_isConvex4_not_orderedSequentially4` give explicit
  pairwise-distinct planar configurations satisfying `0 ≤ hullN ∧ 0 ≤ hullM` that fail `IsConvex4`
  (and `OrderedSequentially4`). Without non-degeneracy, `(0 ≤ hullN ∧ 0 ≤ hullM) ∨ (hullN ≤ 0 ∧
  hullM ≤ 0)` characterizes non-concavity `¬ IsConcave4`.
-/

@[expose] public section

open EuclideanGeometry Module Set
open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2302_10071

/-! ### Section 1: Four-Point Predicates and Signed Triangle Determinants -/

section PairwiseDistinct

variable {α : Type*}

/-- Four points `A, B, C, D` are pairwise distinct. -/
def PairwiseDistinct4 (A B C D : α) : Prop :=
  A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D

/-- Definitional unfolding of `PairwiseDistinct4`. -/
theorem pairwiseDistinct4_def (A B C D : α) :
    PairwiseDistinct4 A B C D ↔ A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D := Iff.rfl

/-- Characterization of `PairwiseDistinct4` as the six pairwise disequalities. -/
@[simp, grind =]
theorem pairwiseDistinct4_iff {A B C D : α} :
    PairwiseDistinct4 A B C D ↔ A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D := Iff.rfl

/-- In `PairwiseDistinct4 A B C D`, `A ≠ B`. -/
theorem PairwiseDistinct4.ne_ab {A B C D : α} (h : PairwiseDistinct4 A B C D) : A ≠ B := h.1
/-- In `PairwiseDistinct4 A B C D`, `A ≠ C`. -/
theorem PairwiseDistinct4.ne_ac {A B C D : α} (h : PairwiseDistinct4 A B C D) : A ≠ C := h.2.1
/-- In `PairwiseDistinct4 A B C D`, `A ≠ D`. -/
theorem PairwiseDistinct4.ne_ad {A B C D : α} (h : PairwiseDistinct4 A B C D) : A ≠ D := h.2.2.1
/-- In `PairwiseDistinct4 A B C D`, `B ≠ C`. -/
theorem PairwiseDistinct4.ne_bc {A B C D : α} (h : PairwiseDistinct4 A B C D) : B ≠ C := h.2.2.2.1
/-- In `PairwiseDistinct4 A B C D`, `B ≠ D`. -/
theorem PairwiseDistinct4.ne_bd {A B C D : α} (h : PairwiseDistinct4 A B C D) : B ≠ D := h.2.2.2.2.1
/-- In `PairwiseDistinct4 A B C D`, `C ≠ D`. -/
theorem PairwiseDistinct4.ne_cd {A B C D : α} (h : PairwiseDistinct4 A B C D) : C ≠ D := h.2.2.2.2.2

section Metric

variable [MetricSpace α]

/-- Strict positivity `0 < dist A B` from `PairwiseDistinct4 A B C D`. -/
theorem PairwiseDistinct4.dist_ab_pos {A B C D : α} (h : PairwiseDistinct4 A B C D) :
    0 < dist A B := dist_pos.mpr h.ne_ab
/-- Strict positivity `0 < dist A C` from `PairwiseDistinct4 A B C D`. -/
theorem PairwiseDistinct4.dist_ac_pos {A B C D : α} (h : PairwiseDistinct4 A B C D) :
    0 < dist A C := dist_pos.mpr h.ne_ac
/-- Strict positivity `0 < dist A D` from `PairwiseDistinct4 A B C D`. -/
theorem PairwiseDistinct4.dist_ad_pos {A B C D : α} (h : PairwiseDistinct4 A B C D) :
    0 < dist A D := dist_pos.mpr h.ne_ad
/-- Strict positivity `0 < dist B C` from `PairwiseDistinct4 A B C D`. -/
theorem PairwiseDistinct4.dist_bc_pos {A B C D : α} (h : PairwiseDistinct4 A B C D) :
    0 < dist B C := dist_pos.mpr h.ne_bc
/-- Strict positivity `0 < dist B D` from `PairwiseDistinct4 A B C D`. -/
theorem PairwiseDistinct4.dist_bd_pos {A B C D : α} (h : PairwiseDistinct4 A B C D) :
    0 < dist B D := dist_pos.mpr h.ne_bd
/-- Strict positivity `0 < dist C D` from `PairwiseDistinct4 A B C D`. -/
theorem PairwiseDistinct4.dist_cd_pos {A B C D : α} (h : PairwiseDistinct4 A B C D) :
    0 < dist C D := dist_pos.mpr h.ne_cd
/-- Strict positivity `0 < dist D A` from `PairwiseDistinct4 A B C D`. -/
theorem PairwiseDistinct4.dist_da_pos {A B C D : α} (h : PairwiseDistinct4 A B C D) :
    0 < dist D A := dist_pos.mpr h.ne_ad.symm

end Metric

end PairwiseDistinct

section TriDet

/-- Twice the signed area determinant `(B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)`
of planar triangle `A B C` in `EuclideanSpace ℝ (Fin 2)`. -/
def triDet (A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

/-- Definitional unfolding of `triDet`. -/
theorem triDet_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    triDet A B C = (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) := rfl

/-- `triDet A B C` equals the `3 × 3` homogeneous determinant
`det ![![A 0, A 1, 1], ![B 0, B 1, 1], ![C 0, C 1, 1]]`. -/
theorem triDet_eq_matrix_det (A B C : EuclideanSpace ℝ (Fin 2)) :
    triDet A B C = Matrix.det (Matrix.of ![![A 0, A 1, 1], ![B 0, B 1, 1], ![C 0, C 1, 1]]) := by
  rw [triDet_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `triDet A B C` agrees with `Polygon.homogTriangleDet` on lifted planar coordinates. -/
theorem triDet_eq_homogTriangleDet (A B C : EuclideanSpace ℝ (Fin 2)) :
    triDet A B C = Polygon.homogTriangleDet ![A 0, A 1, 1] ![B 0, B 1, 1] ![C 0, C 1, 1] := by
  rw [triDet_def, Polygon.homogTriangleDet_eq_poly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `triDet A B C` equals `EuclideanGeometry.stdPlaneOrientation.areaForm (B -ᵥ A) (C -ᵥ A)`. -/
theorem triDet_eq_areaForm (A B C : EuclideanSpace ℝ (Fin 2)) :
    triDet A B C = stdPlaneOrientation.areaForm (B -ᵥ A) (C -ᵥ A) := by
  rw [triDet_def, stdPlaneOrientation_areaForm_apply]; rfl

/-- `triDet A B C` equals twice the signed area of the `3`-gon `![A, B, C]`. -/
theorem triDet_eq_two_mul_signedArea (A B C : EuclideanSpace ℝ (Fin 2)) :
    triDet A B C = 2 * (Polygon.mk ![A, B, C]).signedArea stdPlaneOrientation := by
  rw [triDet_eq_areaForm, Polygon.signedArea_three]
  change stdPlaneOrientation.areaForm (B -ᵥ A) (C -ᵥ A) =
    2 * (2⁻¹ * stdPlaneOrientation.areaForm (B -ᵥ A) (C -ᵥ A))
  ring

/-- Cyclic permutation invariance `triDet B C A = triDet A B C`. -/
theorem triDet_cycle (A B C : EuclideanSpace ℝ (Fin 2)) : triDet B C A = triDet A B C := by
  rw [triDet_def, triDet_def]; ring
/-- Second cyclic permutation invariance `triDet C A B = triDet A B C`. -/
theorem triDet_cycle' (A B C : EuclideanSpace ℝ (Fin 2)) : triDet C A B = triDet A B C := by
  rw [triDet_def, triDet_def]; ring
/-- Swapping the first two vertices negates `triDet`. -/
theorem triDet_swap_left (A B C : EuclideanSpace ℝ (Fin 2)) : triDet B A C = -triDet A B C := by
  rw [triDet_def, triDet_def]; ring
/-- Swapping the last two vertices negates `triDet`. -/
theorem triDet_swap_right (A B C : EuclideanSpace ℝ (Fin 2)) : triDet A C B = -triDet A B C := by
  rw [triDet_def, triDet_def]; ring
/-- Swapping the first and third vertices negates `triDet`. -/
theorem triDet_swap_outer (A B C : EuclideanSpace ℝ (Fin 2)) : triDet C B A = -triDet A B C := by
  rw [triDet_def, triDet_def]; ring
/-- `triDet` vanishes when the first two vertices coincide. -/
@[simp, grind =] theorem triDet_self_left (A B : EuclideanSpace ℝ (Fin 2)) : triDet A A B = 0 := by
  rw [triDet_def]; ring
/-- `triDet` vanishes when the last two vertices coincide. -/
@[simp, grind =] theorem triDet_self_right (A B : EuclideanSpace ℝ (Fin 2)) : triDet A B B = 0 := by
  rw [triDet_def]; ring
/-- `triDet` vanishes when the first and third vertices coincide. -/
@[simp, grind =] theorem triDet_self_outer (A B : EuclideanSpace ℝ (Fin 2)) : triDet A B A = 0 := by
  rw [triDet_def]; ring

/-- Four-point alternating coboundary identity for `triDet`. -/
theorem triDet_affine_identity (A B C D : EuclideanSpace ℝ (Fin 2)) :
    triDet A B C - triDet A B D + triDet A C D - triDet B C D = 0 := by
  simp only [triDet_def]; ring

/-- Nonzero `triDet A B C` characterizes affine independence of `![A, B, C]`. -/
theorem triDet_ne_zero_iff_affineIndependent (A B C : EuclideanSpace ℝ (Fin 2)) :
    triDet A B C ≠ 0 ↔ AffineIndependent ℝ ![A, B, C] := by
  rw [triDet_eq_areaForm, stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]

/-- Vanishing `triDet A B C` characterizes collinearity of `{A, B, C}`. -/
theorem triDet_eq_zero_iff_collinear (A B C : EuclideanSpace ℝ (Fin 2)) :
    triDet A B C = 0 ↔ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_not_affineIndependent_set, ← triDet_ne_zero_iff_affineIndependent, not_not]

end TriDet

section ConfigurationPredicates

/-- Product invariant `N = triDet A B C * triDet A C D`. -/
def hullN (A B C D : EuclideanSpace ℝ (Fin 2)) : ℝ := triDet A B C * triDet A C D

/-- Definitional unfolding of `hullN`. -/
theorem hullN_def (A B C D : EuclideanSpace ℝ (Fin 2)) :
    hullN A B C D = triDet A B C * triDet A C D := rfl

/-- Product invariant `M = triDet A B D * triDet B C D`. -/
def hullM (A B C D : EuclideanSpace ℝ (Fin 2)) : ℝ := triDet A B D * triDet B C D

/-- Definitional unfolding of `hullM`. -/
theorem hullM_def (A B C D : EuclideanSpace ℝ (Fin 2)) :
    hullM A B C D = triDet A B D * triDet B C D := rfl

private lemma set_tri_comm (x y z : EuclideanSpace ℝ (Fin 2)) :
    ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) = {x, z, y} := by
  ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- A four-point configuration is concave if one point lies strictly inside the convex hull of
the other three. -/
def IsConcave4 (A B C D : EuclideanSpace ℝ (Fin 2)) : Prop :=
  D ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
  C ∈ interior (convexHull ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
  A ∈ interior (convexHull ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
  B ∈ interior (convexHull ℝ ({A, C, D} : Set (EuclideanSpace ℝ (Fin 2))))

/-- Definitional unfolding of `IsConcave4`. -/
theorem isConcave4_def (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsConcave4 A B C D ↔
      D ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      C ∈ interior (convexHull ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      A ∈ interior (convexHull ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      B ∈ interior (convexHull ℝ ({A, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) := Iff.rfl

/-- Characterization of `IsConcave4`. -/
@[grind =]
theorem isConcave4_iff {A B C D : EuclideanSpace ℝ (Fin 2)} :
    IsConcave4 A B C D ↔
      D ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      C ∈ interior (convexHull ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      A ∈ interior (convexHull ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      B ∈ interior (convexHull ℝ ({A, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) := Iff.rfl

/-- `IsConcave4` is invariant under swapping the first two vertices. -/
theorem isConcave4_swap12 (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsConcave4 A B C D ↔ IsConcave4 B A C D := by
  simp only [isConcave4_def, Set.insert_comm A B]; tauto

/-- `IsConcave4` is invariant under swapping the middle two vertices. -/
theorem isConcave4_swap23 (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsConcave4 A B C D ↔ IsConcave4 A C B D := by
  simp only [isConcave4_def, set_tri_comm A B C, Set.insert_comm B C]; tauto

/-- `IsConcave4` is invariant under swapping the last two vertices. -/
theorem isConcave4_swap34 (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsConcave4 A B C D ↔ IsConcave4 A B D C := by
  simp only [isConcave4_def, set_tri_comm B C D, set_tri_comm A C D]; tauto

/-- A four-point configuration is convex if no point lies in the closed convex hull of the other
three. -/
def IsConvex4 (A B C D : EuclideanSpace ℝ (Fin 2)) : Prop :=
  D ∉ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
  C ∉ convexHull ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
  A ∉ convexHull ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
  B ∉ convexHull ℝ ({A, C, D} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `IsConvex4`. -/
theorem isConvex4_def (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsConvex4 A B C D ↔
      D ∉ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      C ∉ convexHull ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      A ∉ convexHull ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      B ∉ convexHull ℝ ({A, C, D} : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- Characterization of `IsConvex4`. -/
@[grind =]
theorem isConvex4_iff {A B C D : EuclideanSpace ℝ (Fin 2)} :
    IsConvex4 A B C D ↔
      D ∉ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      C ∉ convexHull ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      A ∉ convexHull ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      B ∉ convexHull ℝ ({A, C, D} : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- `IsConvex4` is invariant under swapping the first two vertices. -/
theorem isConvex4_swap12 (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsConvex4 A B C D ↔ IsConvex4 B A C D := by
  simp only [isConvex4_def, Set.insert_comm A B]; tauto

/-- `IsConvex4` is invariant under swapping the middle two vertices. -/
theorem isConvex4_swap23 (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsConvex4 A B C D ↔ IsConvex4 A C B D := by
  simp only [isConvex4_def, set_tri_comm A B C, Set.insert_comm B C]; tauto

/-- `IsConvex4` is invariant under swapping the last two vertices. -/
theorem isConvex4_swap34 (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsConvex4 A B C D ↔ IsConvex4 A B D C := by
  simp only [isConvex4_def, set_tri_comm B C D, set_tri_comm A C D]; tauto

/-- Every convex four-point configuration is not concave. -/
theorem IsConvex4.not_isConcave4 {A B C D : EuclideanSpace ℝ (Fin 2)} (h : IsConvex4 A B C D) :
    ¬ IsConcave4 A B C D := by
  rw [isConvex4_def] at h
  rw [isConcave4_def]
  rintro (hd | hc | ha | hb)
  · exact h.1 (interior_subset hd)
  · exact h.2.1 (interior_subset hc)
  · exact h.2.2.1 (interior_subset ha)
  · exact h.2.2.2 (interior_subset hb)

/-- A four-point configuration is degenerate if some three of its points are collinear. -/
def IsDegenerate4 (A B C D : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∨
  Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))) ∨
  Collinear ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∨
  Collinear ℝ ({A, C, D} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `IsDegenerate4`. -/
theorem isDegenerate4_def (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsDegenerate4 A B C D ↔
      Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∨
      Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))) ∨
      Collinear ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∨
      Collinear ℝ ({A, C, D} : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- Characterization of `IsDegenerate4` in terms of vanishing `triDet`. -/
@[grind =]
theorem isDegenerate4_iff_triDet_eq_zero {A B C D : EuclideanSpace ℝ (Fin 2)} :
    IsDegenerate4 A B C D ↔
      triDet A B C = 0 ∨ triDet A B D = 0 ∨ triDet B C D = 0 ∨ triDet A C D = 0 := by
  simp only [isDegenerate4_def, triDet_eq_zero_iff_collinear]

/-- Non-degeneracy of four points holds iff all four `triDet` determinants are nonzero. -/
@[grind =]
theorem not_isDegenerate4_iff_triDet_ne_zero {A B C D : EuclideanSpace ℝ (Fin 2)} :
    ¬ IsDegenerate4 A B C D ↔
      triDet A B C ≠ 0 ∧ triDet A B D ≠ 0 ∧ triDet B C D ≠ 0 ∧ triDet A C D ≠ 0 := by
  rw [isDegenerate4_iff_triDet_eq_zero]; tauto

/-- All four triangle determinants vanish if and only if the four points are collinear (so their
convex hull lies in a line or a point). -/
theorem all_triDet_eq_zero_iff_collinear (A B C D : EuclideanSpace ℝ (Fin 2)) :
    (triDet A B C = 0 ∧ triDet A B D = 0 ∧ triDet B C D = 0 ∧ triDet A C D = 0) ↔
      Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
  constructor
  · rintro ⟨hABC, hABD, -, hACD⟩
    by_cases hab : A = B
    · subst hab
      have hset : ({A, A, C, D} : Set (EuclideanSpace ℝ (Fin 2))) = {A, C, D} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]; exact (triDet_eq_zero_iff_collinear A C D).mp hACD
    · have hC : C ∈ line[ℝ, A, B] :=
        ((triDet_eq_zero_iff_collinear A B C).mp hABC).mem_affineSpan_of_mem_of_ne
          (by simp) (by simp) (by simp) hab
      have hD : D ∈ line[ℝ, A, B] :=
        ((triDet_eq_zero_iff_collinear A B D).mp hABD).mem_affineSpan_of_mem_of_ne
          (by simp) (by simp) (by simp) hab
      exact (collinear_insert_insert_of_mem_affineSpan_pair hC hD).subset (by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
  · intro hcol
    refine ⟨(triDet_eq_zero_iff_collinear A B C).mpr (hcol.subset ?_),
      (triDet_eq_zero_iff_collinear A B D).mpr (hcol.subset ?_),
      (triDet_eq_zero_iff_collinear B C D).mpr (hcol.subset ?_),
      (triDet_eq_zero_iff_collinear A C D).mpr (hcol.subset ?_)⟩ <;>
      · intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto

/-- Every non-degenerate four-point configuration is pairwise distinct. -/
theorem not_isDegenerate4_pairwiseDistinct4 {A B C D : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ IsDegenerate4 A B C D) : PairwiseDistinct4 A B C D := by
  rw [not_isDegenerate4_iff_triDet_ne_zero] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h

/-- `IsDegenerate4` is invariant under swapping the first two vertices. -/
theorem isDegenerate4_swap12 (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsDegenerate4 A B C D ↔ IsDegenerate4 B A C D := by
  rw [isDegenerate4_iff_triDet_eq_zero, isDegenerate4_iff_triDet_eq_zero,
    triDet_swap_left A B C, triDet_swap_left A B D, neg_eq_zero, neg_eq_zero]
  tauto

/-- `IsDegenerate4` is invariant under swapping the middle two vertices. -/
theorem isDegenerate4_swap23 (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsDegenerate4 A B C D ↔ IsDegenerate4 A C B D := by
  rw [isDegenerate4_iff_triDet_eq_zero, isDegenerate4_iff_triDet_eq_zero,
    triDet_swap_right A B C, triDet_swap_left B C D, neg_eq_zero, neg_eq_zero]
  tauto

/-- `IsDegenerate4` is invariant under swapping the last two vertices. -/
theorem isDegenerate4_swap34 (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsDegenerate4 A B C D ↔ IsDegenerate4 A B D C := by
  rw [isDegenerate4_iff_triDet_eq_zero, isDegenerate4_iff_triDet_eq_zero,
    triDet_swap_right B C D, triDet_swap_right A C D, neg_eq_zero, neg_eq_zero]
  tauto

/-- The convex hull of four points is the counterclockwise triangle `P Q R` with `S` strictly
inside its interior. -/
def HasConvexHullTri (P Q R S : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < triDet P Q R ∧
    S ∈ interior (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))))

/-- Definitional unfolding of `HasConvexHullTri`. -/
theorem hasConvexHullTri_def (P Q R S : EuclideanSpace ℝ (Fin 2)) :
    HasConvexHullTri P Q R S ↔
      0 < triDet P Q R ∧
        S ∈ interior (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) := Iff.rfl

/-- Characterization of `HasConvexHullTri`. -/
@[grind =]
theorem hasConvexHullTri_iff {P Q R S : EuclideanSpace ℝ (Fin 2)} :
    HasConvexHullTri P Q R S ↔
      0 < triDet P Q R ∧
        S ∈ interior (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) := Iff.rfl

/-- The convex hull of four points is the counterclockwise convex quadrilateral `P Q R S`. -/
def HasConvexHullQuad (P Q R S : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (Polygon.mk ![P, Q, R, S]).IsStrictlyPosConvex stdPlaneOrientation

/-- Definitional unfolding of `HasConvexHullQuad`. -/
theorem hasConvexHullQuad_def (P Q R S : EuclideanSpace ℝ (Fin 2)) :
    HasConvexHullQuad P Q R S ↔
      (Polygon.mk ![P, Q, R, S]).IsStrictlyPosConvex stdPlaneOrientation := Iff.rfl

/-- Characterization of `HasConvexHullQuad P Q R S` as positivity of the four signed triangle
determinants `triDet P Q R`, `triDet P Q S`, `triDet Q R S`, and `triDet P R S`. -/
@[simp, grind =]
theorem hasConvexHullQuad_iff_triDet_pos {P Q R S : EuclideanSpace ℝ (Fin 2)} :
    HasConvexHullQuad P Q R S ↔
      0 < triDet P Q R ∧ 0 < triDet P Q S ∧ 0 < triDet Q R S ∧ 0 < triDet P R S := by
  rw [hasConvexHullQuad_def, Polygon.isStrictlyPosConvex_iff]
  simp only [Nat.reduceLeDiff, true_and, Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
  simp_rw [← triDet_eq_areaForm]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h 0 2 (by decide) (by decide)
    · simpa using h 0 3 (by decide) (by decide)
    · simpa using h 1 3 (by decide) (by decide)
    · have h20 : 0 < triDet R S P := by simpa using h 2 0 (by decide) (by decide)
      linarith [triDet_cycle P R S]
  · rintro ⟨h1, h2, h3, h4⟩ i k hki hkr
    fin_cases i <;> fin_cases k
    all_goals first
      | exact absurd (by decide) hki | exact absurd (by decide) hkr
      | simpa using h1 | simpa using h2 | simpa using h3
      | simpa [triDet_cycle] using h1 | simpa [triDet_cycle] using h3
      | simpa [triDet_cycle'] using h2 | simpa [triDet_cycle] using h4

/-- Four points are ordered sequentially if they traverse a convex quadrilateral boundary in
counterclockwise (`A B C D`) or clockwise (`A D C B`) order. -/
def OrderedSequentially4 (A B C D : EuclideanSpace ℝ (Fin 2)) : Prop :=
  HasConvexHullQuad A B C D ∨ HasConvexHullQuad A D C B

/-- Definitional unfolding of `OrderedSequentially4`. -/
theorem orderedSequentially4_def (A B C D : EuclideanSpace ℝ (Fin 2)) :
    OrderedSequentially4 A B C D ↔ HasConvexHullQuad A B C D ∨ HasConvexHullQuad A D C B := Iff.rfl

/-- Characterization of `OrderedSequentially4`. -/
@[grind =]
theorem orderedSequentially4_iff {A B C D : EuclideanSpace ℝ (Fin 2)} :
    OrderedSequentially4 A B C D ↔ HasConvexHullQuad A B C D ∨ HasConvexHullQuad A D C B := Iff.rfl

end ConfigurationPredicates

/-! ### Section 2: Barycentric Coordinates and Convex Hull Classification -/

section Barycentric

/-- Barycentric sum identity `triDet B C D - triDet A C D + triDet A B D = triDet A B C`. -/
theorem triDet_barycentric_sum (A B C D : EuclideanSpace ℝ (Fin 2)) :
    triDet B C D - triDet A C D + triDet A B D = triDet A B C := by
  linarith [triDet_affine_identity A B C D]

/-- Barycentric vector identity expressing `triDet A B C • D` as a linear combination of
`A, B, C`. -/
theorem triDet_smul_eq_barycentric (A B C D : EuclideanSpace ℝ (Fin 2)) :
    triDet A B C • D = triDet B C D • A + (-triDet A C D) • B + triDet A B D • C := by
  ext i
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        triDet_def]
      ring

private noncomputable def triAffineBasis {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < triDet P Q R) : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  let haff : AffineIndependent ℝ ![P, Q, R] :=
    (triDet_ne_zero_iff_affineIndependent P Q R).mp hpos.ne'
  let hspan : affineSpan ℝ (Set.range ![P, Q, R]) = ⊤ := by
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨P, subset_affineSpan ℝ _ (Set.mem_range_self 0)⟩, direction_affineSpan]
    exact haff.vectorSpan_eq_top_of_card_eq_finrank_add_one
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  ⟨![P, Q, R], haff, hspan⟩

private lemma triAffineBasis_coord {P Q R : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < triDet P Q R)
    (X : EuclideanSpace ℝ (Fin 2)) :
    (triAffineBasis hpos).coord 0 X = triDet X Q R / triDet P Q R ∧
    (triAffineBasis hpos).coord 1 X = triDet P X R / triDet P Q R ∧
    (triAffineBasis hpos).coord 2 X = triDet P Q X / triDet P Q R := by
  have hne : triDet P Q R ≠ 0 := hpos.ne'
  let b := triAffineBasis hpos
  let w : Fin 3 → ℝ :=
    ![triDet X Q R / triDet P Q R, triDet P X R / triDet P Q R, triDet P Q X / triDet P Q R]
  have hc1 : triDet X Q R = triDet Q R X := (triDet_cycle X Q R).symm
  have hc2 : triDet P X R = -triDet P R X := by linarith [triDet_swap_right P X R]
  have hw_sum : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    dsimp [w]
    have hsum : triDet X Q R + triDet P X R + triDet P Q X = triDet P Q R := by
      linarith [triDet_barycentric_sum P Q R X, hc1, hc2]
    rw [← add_div, ← add_div, hsum, div_self hne]
  have hw_comb : Finset.univ.affineCombination ℝ b w = X := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three]
    apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) hne
    have hvec := triDet_smul_eq_barycentric P Q R X
    have hb0 : b 0 = P := rfl
    have hb1 : b 1 = Q := rfl
    have hb2 : b 2 = R := rfl
    rw [hb0, hb1, hb2]
    dsimp [w]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_div_cancel₀ _ hne,
      mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne, hc1, hc2]
    exact hvec.symm
  have hc : ∀ i : Fin 3, b.coord i X = w i := fun i ↦ by
    rw [← hw_comb, b.coord_apply_combination_of_mem (Finset.mem_univ i) hw_sum]
  exact ⟨hc 0, hc 1, hc 2⟩

private lemma range_tri_eq (P Q R : EuclideanSpace ℝ (Fin 2)) :
    Set.range ![P, Q, R] = ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- When `0 < triDet P Q R`, `X ∈ convexHull ℝ {P, Q, R}` iff all three signed area ratios
`triDet X Q R`, `triDet P X R`, and `triDet P Q X` are nonnegative. -/
theorem mem_convexHull_tri_iff_of_pos {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < triDet P Q R) (X : EuclideanSpace ℝ (Fin 2)) :
    X ∈ convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 ≤ triDet X Q R ∧ 0 ≤ triDet P X R ∧ 0 ≤ triDet P Q X := by
  let b := triAffineBasis hpos
  have hrange : Set.range b = ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) := range_tri_eq P Q R
  rw [← hrange, b.convexHull_eq_nonneg_coord]
  simp only [mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  obtain ⟨h0, h1, h2⟩ := triAffineBasis_coord hpos X
  change (0 ≤ b.coord 0 X ∧ 0 ≤ b.coord 1 X ∧ 0 ≤ b.coord 2 X) ↔ _
  rw [h0, h1, h2, le_div_iff₀ hpos, le_div_iff₀ hpos, le_div_iff₀ hpos, zero_mul]

/-- When `0 < triDet P Q R`, `X ∈ interior (convexHull ℝ {P, Q, R})` iff `triDet X Q R`,
`triDet P X R`, and `triDet P Q X` are all strictly positive. -/
theorem mem_interior_convexHull_tri_iff_of_pos {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < triDet P Q R) (X : EuclideanSpace ℝ (Fin 2)) :
    X ∈ interior (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      0 < triDet X Q R ∧ 0 < triDet P X R ∧ 0 < triDet P Q X := by
  let b := triAffineBasis hpos
  have hrange : Set.range b = ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) := range_tri_eq P Q R
  rw [← hrange, b.interior_convexHull]
  simp only [mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  obtain ⟨h0, h1, h2⟩ := triAffineBasis_coord hpos X
  change (0 < b.coord 0 X ∧ 0 < b.coord 1 X ∧ 0 < b.coord 2 X) ↔ _
  rw [h0, h1, h2, div_pos_iff_of_pos_right hpos, div_pos_iff_of_pos_right hpos,
    div_pos_iff_of_pos_right hpos]

/-- When `triDet P Q R < 0`, `X ∈ interior (convexHull ℝ {P, Q, R})` iff `triDet X Q R`,
`triDet P X R`, and `triDet P Q X` are all strictly negative. -/
theorem mem_interior_convexHull_tri_iff_of_neg {P Q R : EuclideanSpace ℝ (Fin 2)}
    (hneg : triDet P Q R < 0) (X : EuclideanSpace ℝ (Fin 2)) :
    X ∈ interior (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) ↔
      triDet X Q R < 0 ∧ triDet P X R < 0 ∧ triDet P Q X < 0 := by
  have hpos : 0 < triDet P R Q := by rw [triDet_swap_right]; linarith
  rw [set_tri_comm P Q R, mem_interior_convexHull_tri_iff_of_pos hpos]
  rw [triDet_swap_right X Q R, triDet_swap_right P Q X, triDet_swap_right P X R]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- A collinear triple of planar points has empty interior of its convex hull. -/
theorem not_mem_interior_convexHull_of_triDet_eq_zero {P Q R : EuclideanSpace ℝ (Fin 2)}
    (h0 : triDet P Q R = 0) (X : EuclideanSpace ℝ (Fin 2)) :
    X ∉ interior (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro hx
  have htop : affineSpan ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior ⟨X, hx⟩
  have hcol : Collinear ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (triDet_eq_zero_iff_collinear P Q R).mp h0
  have hfin : finrank ℝ (vectorSpan ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) ≤ 1 :=
    have : FiniteDimensional ℝ (vectorSpan ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) :=
      hcol.finiteDimensional_vectorSpan
    hcol.finrank_le_one
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin] at hfin
  omega

/-- Barycentric sign characterization of `HasConvexHullTri`. -/
theorem hasConvexHullTri_iff_triDet_pos {P Q R S : EuclideanSpace ℝ (Fin 2)} :
    HasConvexHullTri P Q R S ↔
      0 < triDet P Q R ∧ 0 < triDet S Q R ∧ 0 < triDet P S R ∧ 0 < triDet P Q S := by
  rw [hasConvexHullTri_def]
  constructor
  · rintro ⟨hpos, hint⟩
    exact ⟨hpos, (mem_interior_convexHull_tri_iff_of_pos hpos S).mp hint⟩
  · rintro ⟨hpos, h1, h2, h3⟩
    exact ⟨hpos, (mem_interior_convexHull_tri_iff_of_pos hpos S).mpr ⟨h1, h2, h3⟩⟩

end Barycentric

section HullBridges

/-- A counterclockwise convex quadrilateral `P Q R S` is convex in the sense of `IsConvex4`. -/
theorem HasConvexHullQuad.isConvex4 {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (h : HasConvexHullQuad P Q R S) : IsConvex4 P Q R S := by
  rw [hasConvexHullQuad_iff_triDet_pos] at h
  obtain ⟨hPQR, hPQS, hQRS, hPRS⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_convexHull_tri_iff_of_pos hPQR S]
    rintro ⟨-, hPSR, -⟩; linarith [triDet_swap_right P R S]
  · rw [mem_convexHull_tri_iff_of_pos hPQS R]
    rintro ⟨hRQS, -, -⟩; linarith [triDet_swap_left Q R S]
  · rw [mem_convexHull_tri_iff_of_pos hQRS P]
    rintro ⟨-, hQPS, -⟩; linarith [triDet_swap_left P Q S]
  · rw [mem_convexHull_tri_iff_of_pos hPRS Q]
    rintro ⟨-, -, hPRQ⟩; linarith [triDet_swap_right P Q R]

/-- A counterclockwise convex quadrilateral `P Q R S` is not concave. -/
theorem HasConvexHullQuad.not_isConcave4 {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (h : HasConvexHullQuad P Q R S) : ¬ IsConcave4 P Q R S :=
  h.isConvex4.not_isConcave4

/-- A counterclockwise convex quadrilateral `P Q R S` is non-degenerate. -/
theorem HasConvexHullQuad.not_isDegenerate4 {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (h : HasConvexHullQuad P Q R S) : ¬ IsDegenerate4 P Q R S := by
  rw [hasConvexHullQuad_iff_triDet_pos] at h
  rw [not_isDegenerate4_iff_triDet_ne_zero]
  exact ⟨h.1.ne', h.2.1.ne', h.2.2.1.ne', h.2.2.2.ne'⟩

/-- A counterclockwise convex quadrilateral `P Q R S` has pairwise distinct vertices. -/
theorem HasConvexHullQuad.pairwiseDistinct4 {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (h : HasConvexHullQuad P Q R S) : PairwiseDistinct4 P Q R S :=
  not_isDegenerate4_pairwiseDistinct4 h.not_isDegenerate4

/-- A concave configuration `HasConvexHullTri P Q R S` satisfies `IsConcave4 P Q R S`. -/
theorem HasConvexHullTri.isConcave4 {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (h : HasConvexHullTri P Q R S) : IsConcave4 P Q R S :=
  Or.inl h.2

/-- A concave configuration `HasConvexHullTri P Q R S` fails `IsConvex4 P Q R S`. -/
theorem HasConvexHullTri.not_isConvex4 {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (h : HasConvexHullTri P Q R S) : ¬ IsConvex4 P Q R S :=
  fun hc ↦ hc.not_isConcave4 h.isConcave4

/-- A concave configuration `HasConvexHullTri P Q R S` is non-degenerate. -/
theorem HasConvexHullTri.not_isDegenerate4 {P Q R S : EuclideanSpace ℝ (Fin 2)}
    (h : HasConvexHullTri P Q R S) : ¬ IsDegenerate4 P Q R S := by
  rw [hasConvexHullTri_iff_triDet_pos] at h
  rw [not_isDegenerate4_iff_triDet_ne_zero]
  refine ⟨h.1.ne', h.2.2.2.ne', ?_, ?_⟩
  · intro h0; linarith [triDet_cycle S Q R]
  · intro h0; linarith [triDet_swap_right P R S]

/-- Every sequentially ordered four-point configuration is convex (`IsConvex4`). -/
theorem OrderedSequentially4.isConvex4 {A B C D : EuclideanSpace ℝ (Fin 2)}
    (h : OrderedSequentially4 A B C D) : IsConvex4 A B C D := by
  rcases h with h1 | h2
  · exact h1.isConvex4
  · rw [isConvex4_swap23, isConvex4_swap34, isConvex4_swap23]; exact h2.isConvex4

/-- Every sequentially ordered four-point configuration is non-degenerate. -/
theorem OrderedSequentially4.not_isDegenerate4 {A B C D : EuclideanSpace ℝ (Fin 2)}
    (h : OrderedSequentially4 A B C D) : ¬ IsDegenerate4 A B C D := by
  rcases h with h1 | h2
  · exact h1.not_isDegenerate4
  · rw [isDegenerate4_swap23, isDegenerate4_swap34, isDegenerate4_swap23]
    exact h2.not_isDegenerate4

/-- Every concave four-point configuration `IsConcave4 A B C D` is non-degenerate. -/
theorem IsConcave4.not_isDegenerate4 {A B C D : EuclideanSpace ℝ (Fin 2)}
    (h : IsConcave4 A B C D) : ¬ IsDegenerate4 A B C D := by
  have htri : ∀ P Q R S : EuclideanSpace ℝ (Fin 2),
      S ∈ interior (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) →
        triDet P Q R ≠ 0 ∧ triDet P Q S ≠ 0 ∧ triDet Q R S ≠ 0 ∧ triDet P R S ≠ 0 := by
    intro P Q R S hS
    rcases lt_trichotomy (triDet P Q R) 0 with hlt | heq | hgt
    · obtain ⟨h1, h2, h3⟩ := (mem_interior_convexHull_tri_iff_of_neg hlt S).mp hS
      exact ⟨hlt.ne, h3.ne, fun h0 ↦ by linarith [triDet_cycle S Q R],
        fun h0 ↦ by linarith [triDet_swap_right P R S]⟩
    · exact absurd hS (not_mem_interior_convexHull_of_triDet_eq_zero heq S)
    · obtain ⟨h1, h2, h3⟩ := (mem_interior_convexHull_tri_iff_of_pos hgt S).mp hS
      exact ⟨hgt.ne', h3.ne', fun h0 ↦ by linarith [triDet_cycle S Q R],
        fun h0 ↦ by linarith [triDet_swap_right P R S]⟩
  rw [not_isDegenerate4_iff_triDet_ne_zero]
  rw [isConcave4_def] at h
  rcases h with hD | hC | hA | hB
  · exact htri A B C D hD
  · obtain ⟨h1, h2, h3, h4⟩ := htri A B D C hC
    exact ⟨h2, h1, fun h0 ↦ h3 (by linarith [triDet_swap_right B C D]),
      fun h0 ↦ h4 (by linarith [triDet_swap_right A C D])⟩
  · obtain ⟨h1, h2, h3, h4⟩ := htri B C D A hA
    exact ⟨fun h0 ↦ h2 (by linarith [triDet_cycle A B C]),
      fun h0 ↦ h4 (by linarith [triDet_cycle A B D]), h1,
      fun h0 ↦ h3 (by linarith [triDet_cycle A C D])⟩
  · obtain ⟨h1, h2, h3, h4⟩ := htri A C D B hB
    exact ⟨fun h0 ↦ h2 (by linarith [triDet_swap_right A B C]),
      fun h0 ↦ h4 (by linarith [triDet_swap_right A B D]),
      fun h0 ↦ h3 (by linarith [triDet_cycle B C D]), h1⟩

end HullBridges

section Theorem4Hulls

/-- Sign pattern `(+, -, -, +)` is impossible by the four-point determinant identity. -/
theorem not_sign_pos_neg_neg_pos (A B C D : EuclideanSpace ℝ (Fin 2)) :
    ¬ (0 < triDet A B C ∧ triDet A B D < 0 ∧ triDet B C D < 0 ∧ 0 < triDet A C D) := by
  rintro ⟨h1, h2, h3, h4⟩
  linarith [triDet_affine_identity A B C D]

/-- Sign pattern `(-, +, +, -)` is impossible by the four-point determinant identity. -/
theorem not_sign_neg_pos_pos_neg (A B C D : EuclideanSpace ℝ (Fin 2)) :
    ¬ (triDet A B C < 0 ∧ 0 < triDet A B D ∧ 0 < triDet B C D ∧ triDet A C D < 0) := by
  rintro ⟨h1, h2, h3, h4⟩
  linarith [triDet_affine_identity A B C D]

/-- **Table 1 (positive `triDet A B C`)**: when `0 < triDet A B C` and all other `triDet`s are
nonzero, the sign pattern falls into one of exactly seven realizable convex hull cases. -/
theorem thm_hulls_table_pos {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hABC : 0 < triDet A B C) (hABD : triDet A B D ≠ 0)
    (hBCD : triDet B C D ≠ 0) (hACD : triDet A C D ≠ 0) :
    (0 < triDet A B D ∧ 0 < triDet B C D ∧ 0 < triDet A C D ∧ HasConvexHullQuad A B C D) ∨
    (0 < triDet A B D ∧ triDet B C D < 0 ∧ triDet A C D < 0 ∧ HasConvexHullQuad A B D C) ∨
    (triDet A B D < 0 ∧ 0 < triDet B C D ∧ triDet A C D < 0 ∧ HasConvexHullQuad A D B C) ∨
    (0 < triDet A B D ∧ 0 < triDet B C D ∧ triDet A C D < 0 ∧ HasConvexHullTri A B C D) ∨
    (0 < triDet A B D ∧ triDet B C D < 0 ∧ 0 < triDet A C D ∧ HasConvexHullTri A B D C) ∨
    (triDet A B D < 0 ∧ 0 < triDet B C D ∧ 0 < triDet A C D ∧ HasConvexHullTri B C D A) ∨
    (triDet A B D < 0 ∧ triDet B C D < 0 ∧ triDet A C D < 0 ∧ HasConvexHullTri C A D B) := by
  rcases hABD.lt_or_gt with hABD_n | hABD_p <;>
    rcases hBCD.lt_or_gt with hBCD_n | hBCD_p <;>
    rcases hACD.lt_or_gt with hACD_n | hACD_p
  · right; right; right; right; right; right
    refine ⟨hABD_n, hBCD_n, hACD_n, hasConvexHullTri_iff_triDet_pos.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · linarith [triDet_cycle C A D, triDet_swap_right A C D]
    · linarith [triDet_cycle' B A D, triDet_swap_left A B D]
    · linarith [triDet_cycle C B D, triDet_swap_left B C D]
    · linarith [triDet_cycle' A B C]
  · exact absurd ⟨hABC, hABD_n, hBCD_n, hACD_p⟩ (not_sign_pos_neg_neg_pos A B C D)
  · right; right; left
    refine ⟨hABD_n, hBCD_p, hACD_n, hasConvexHullQuad_iff_triDet_pos.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · linarith [triDet_swap_right A B D]
    · linarith [triDet_swap_right A C D]
    · linarith [triDet_cycle' B C D]
    · exact hABC
  · right; right; right; right; right; left
    refine ⟨hABD_n, hBCD_p, hACD_p, hasConvexHullTri_iff_triDet_pos.mpr ⟨hBCD_p, hACD_p, ?_, ?_⟩⟩
    · linarith [triDet_swap_left A B D]
    · linarith [triDet_cycle A B C]
  · right; left
    refine ⟨hABD_p, hBCD_n, hACD_n, hasConvexHullQuad_iff_triDet_pos.mpr ⟨hABD_p, hABC, ?_, ?_⟩⟩
    · linarith [triDet_swap_right B C D]
    · linarith [triDet_swap_right A C D]
  · right; right; right; right; left
    refine ⟨hABD_p, hBCD_n, hACD_p, hasConvexHullTri_iff_triDet_pos.mpr ⟨hABD_p, ?_, hACD_p, hABC⟩⟩
    linarith [triDet_swap_left B C D]
  · right; right; right; left
    refine ⟨hABD_p, hBCD_p, hACD_n, hasConvexHullTri_iff_triDet_pos.mpr ⟨hABC, ?_, ?_, hABD_p⟩⟩
    · linarith [triDet_cycle' B C D]
    · linarith [triDet_swap_right A C D]
  · left
    exact ⟨hABD_p, hBCD_p, hACD_p,
      hasConvexHullQuad_iff_triDet_pos.mpr ⟨hABC, hABD_p, hBCD_p, hACD_p⟩⟩

/-- **Table 2 (negative `triDet A B C`)**: when `triDet A B C < 0` and all other `triDet`s are
nonzero, the sign pattern falls into one of exactly seven realizable convex hull cases. -/
theorem thm_hulls_table_neg {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hABC : triDet A B C < 0) (hABD : triDet A B D ≠ 0)
    (hBCD : triDet B C D ≠ 0) (hACD : triDet A C D ≠ 0) :
    (triDet A B D < 0 ∧ triDet B C D < 0 ∧ triDet A C D < 0 ∧ HasConvexHullQuad A D C B) ∨
    (triDet A B D < 0 ∧ 0 < triDet B C D ∧ 0 < triDet A C D ∧ HasConvexHullQuad A C D B) ∨
    (0 < triDet A B D ∧ triDet B C D < 0 ∧ 0 < triDet A C D ∧ HasConvexHullQuad A C B D) ∨
    (triDet A B D < 0 ∧ triDet B C D < 0 ∧ 0 < triDet A C D ∧ HasConvexHullTri A C B D) ∨
    (triDet A B D < 0 ∧ 0 < triDet B C D ∧ triDet A C D < 0 ∧ HasConvexHullTri A D B C) ∨
    (0 < triDet A B D ∧ triDet B C D < 0 ∧ triDet A C D < 0 ∧ HasConvexHullTri B D C A) ∨
    (0 < triDet A B D ∧ 0 < triDet B C D ∧ 0 < triDet A C D ∧ HasConvexHullTri C D A B) := by
  rcases hABD.lt_or_gt with hABD_n | hABD_p <;>
    rcases hBCD.lt_or_gt with hBCD_n | hBCD_p <;>
    rcases hACD.lt_or_gt with hACD_n | hACD_p
  · left
    refine ⟨hABD_n, hBCD_n, hACD_n, hasConvexHullQuad_iff_triDet_pos.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · linarith [triDet_swap_right A C D]
    · linarith [triDet_swap_right A B D]
    · linarith [triDet_swap_outer B C D]
    · linarith [triDet_swap_right A B C]
  · right; right; right; left
    refine ⟨hABD_n, hBCD_n, hACD_p, hasConvexHullTri_iff_triDet_pos.mpr ⟨?_, ?_, ?_, hACD_p⟩⟩
    · linarith [triDet_swap_right A B C]
    · linarith [triDet_swap_outer B C D]
    · linarith [triDet_swap_right A B D]
  · right; right; right; right; left
    refine ⟨hABD_n, hBCD_p, hACD_n, hasConvexHullTri_iff_triDet_pos.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · linarith [triDet_swap_right A B D]
    · linarith [triDet_cycle B C D]
    · linarith [triDet_swap_right A B C]
    · linarith [triDet_swap_right A C D]
  · right; left
    refine ⟨hABD_n, hBCD_p, hACD_p, hasConvexHullQuad_iff_triDet_pos.mpr ⟨hACD_p, ?_, ?_, ?_⟩⟩
    · linarith [triDet_swap_right A B C]
    · linarith [triDet_cycle B C D]
    · linarith [triDet_swap_right A B D]
  · right; right; right; right; right; left
    refine ⟨hABD_p, hBCD_n, hACD_n, hasConvexHullTri_iff_triDet_pos.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · linarith [triDet_swap_right B C D]
    · linarith [triDet_swap_right A C D]
    · linarith [triDet_swap_left A B C]
    · linarith [triDet_cycle A B D]
  · right; right; left
    refine ⟨hABD_p, hBCD_n, hACD_p, hasConvexHullQuad_iff_triDet_pos.mpr ⟨?_, hACD_p, ?_, hABD_p⟩⟩
    · linarith [triDet_swap_right A B C]
    · linarith [triDet_swap_left B C D]
  · exact absurd ⟨hABC, hABD_p, hBCD_p, hACD_n⟩ (not_sign_neg_pos_pos_neg A B C D)
  · right; right; right; right; right; right
    refine ⟨hABD_p, hBCD_p, hACD_p, hasConvexHullTri_iff_triDet_pos.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · linarith [triDet_cycle A C D]
    · linarith [triDet_cycle A B D]
    · linarith [triDet_swap_outer A B C]
    · linarith [triDet_cycle B C D]

private lemma classify_nondegenerate4 {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hnd : ¬ IsDegenerate4 A B C D) :
    (IsConvex4 A B C D ∧
      ((0 ≤ hullN A B C D ∧ 0 ≤ hullM A B C D) ∨
        (hullN A B C D ≤ 0 ∧ hullM A B C D ≤ 0))) ∨
    (IsConcave4 A B C D ∧
      ((hullN A B C D < 0 ∧ 0 < hullM A B C D) ∨
        (0 < hullN A B C D ∧ hullM A B C D < 0))) := by
  rw [not_isDegenerate4_iff_triDet_ne_zero] at hnd
  obtain ⟨hABC, hABD, hBCD, hACD⟩ := hnd
  rcases hABC.lt_or_gt with hABC_n | hABC_p
  · rcases thm_hulls_table_neg hABC_n hABD hBCD hACD with
      ⟨h1, h2, h3, hq⟩ | ⟨h1, h2, h3, hq⟩ | ⟨h1, h2, h3, hq⟩ |
      ⟨h1, h2, h3, ht⟩ | ⟨h1, h2, h3, ht⟩ | ⟨h1, h2, h3, ht⟩ | ⟨h1, h2, h3, ht⟩
    · refine Or.inl ⟨?_, Or.inl ⟨(mul_pos_of_neg_of_neg hABC_n h3).le,
        (mul_pos_of_neg_of_neg h1 h2).le⟩⟩
      rw [isConvex4_swap23, isConvex4_swap34, isConvex4_swap23]; exact hq.isConvex4
    · refine Or.inl ⟨?_, Or.inr ⟨(mul_neg_of_neg_of_pos hABC_n h3).le,
        (mul_neg_of_neg_of_pos h1 h2).le⟩⟩
      rw [isConvex4_swap23, isConvex4_swap34]; exact hq.isConvex4
    · refine Or.inl ⟨?_, Or.inr ⟨(mul_neg_of_neg_of_pos hABC_n h3).le,
        (mul_neg_of_pos_of_neg h1 h2).le⟩⟩
      rw [isConvex4_swap23]; exact hq.isConvex4
    · refine Or.inr ⟨?_, Or.inl ⟨mul_neg_of_neg_of_pos hABC_n h3, mul_pos_of_neg_of_neg h1 h2⟩⟩
      rw [isConcave4_swap23]; exact ht.isConcave4
    · refine Or.inr ⟨?_, Or.inr ⟨mul_pos_of_neg_of_neg hABC_n h3, mul_neg_of_neg_of_pos h1 h2⟩⟩
      rw [isConcave4_swap34, isConcave4_swap23]; exact ht.isConcave4
    · refine Or.inr ⟨?_, Or.inr ⟨mul_pos_of_neg_of_neg hABC_n h3, mul_neg_of_pos_of_neg h1 h2⟩⟩
      rw [isConcave4_swap12, isConcave4_swap23, isConcave4_swap34, isConcave4_swap23]
      exact ht.isConcave4
    · refine Or.inr ⟨?_, Or.inl ⟨mul_neg_of_neg_of_pos hABC_n h3, mul_pos h1 h2⟩⟩
      rw [isConcave4_swap23, isConcave4_swap12, isConcave4_swap34, isConcave4_swap23]
      exact ht.isConcave4
  · rcases thm_hulls_table_pos hABC_p hABD hBCD hACD with
      ⟨h1, h2, h3, hq⟩ | ⟨h1, h2, h3, hq⟩ | ⟨h1, h2, h3, hq⟩ |
      ⟨h1, h2, h3, ht⟩ | ⟨h1, h2, h3, ht⟩ | ⟨h1, h2, h3, ht⟩ | ⟨h1, h2, h3, ht⟩
    · exact Or.inl ⟨hq.isConvex4, Or.inl ⟨(mul_pos hABC_p h3).le, (mul_pos h1 h2).le⟩⟩
    · refine Or.inl ⟨?_, Or.inr ⟨(mul_neg_of_pos_of_neg hABC_p h3).le,
        (mul_neg_of_pos_of_neg h1 h2).le⟩⟩
      rw [isConvex4_swap34]; exact hq.isConvex4
    · refine Or.inl ⟨?_, Or.inr ⟨(mul_neg_of_pos_of_neg hABC_p h3).le,
        (mul_neg_of_neg_of_pos h1 h2).le⟩⟩
      rw [isConvex4_swap34, isConvex4_swap23]; exact hq.isConvex4
    · exact Or.inr ⟨ht.isConcave4, Or.inl ⟨mul_neg_of_pos_of_neg hABC_p h3, mul_pos h1 h2⟩⟩
    · refine Or.inr ⟨?_, Or.inr ⟨mul_pos hABC_p h3, mul_neg_of_pos_of_neg h1 h2⟩⟩
      rw [isConcave4_swap34]; exact ht.isConcave4
    · refine Or.inr ⟨?_, Or.inr ⟨mul_pos hABC_p h3, mul_neg_of_neg_of_pos h1 h2⟩⟩
      rw [isConcave4_swap12, isConcave4_swap23, isConcave4_swap34]; exact ht.isConcave4
    · refine Or.inr ⟨?_, Or.inl ⟨mul_neg_of_pos_of_neg hABC_p h3, mul_pos_of_neg_of_neg h1 h2⟩⟩
      rw [isConcave4_swap23, isConcave4_swap12, isConcave4_swap34]; exact ht.isConcave4

/-- **Unconditional non-concavity criterion**: four arbitrary planar points are non-concave iff
either `0 ≤ hullN ∧ 0 ≤ hullM` or `hullN ≤ 0 ∧ hullM ≤ 0`. -/
theorem not_isConcave4_iff (A B C D : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsConcave4 A B C D ↔
      (0 ≤ hullN A B C D ∧ 0 ≤ hullM A B C D) ∨ (hullN A B C D ≤ 0 ∧ hullM A B C D ≤ 0) := by
  by_cases hdeg : IsDegenerate4 A B C D
  · have hnc : ¬ IsConcave4 A B C D := fun hc ↦ hc.not_isDegenerate4 hdeg
    have hzero : hullN A B C D = 0 ∨ hullM A B C D = 0 := by
      rw [isDegenerate4_iff_triDet_eq_zero] at hdeg
      rcases hdeg with h1 | h2 | h3 | h4
      · exact Or.inl (by simp [hullN_def, h1])
      · exact Or.inr (by simp [hullM_def, h2])
      · exact Or.inr (by simp [hullM_def, h3])
      · exact Or.inl (by simp [hullN_def, h4])
    refine ⟨fun _ ↦ ?_, fun _ ↦ hnc⟩
    rcases hzero with hN | hM
    · rcases le_total 0 (hullM A B C D) with hMp | hMn
      · exact Or.inl ⟨hN.ge, hMp⟩
      · exact Or.inr ⟨hN.le, hMn⟩
    · rcases le_total 0 (hullN A B C D) with hNp | hNn
      · exact Or.inl ⟨hNp, hM.ge⟩
      · exact Or.inr ⟨hNn, hM.le⟩
  · rcases classify_nondegenerate4 hdeg with ⟨hc, hsign⟩ | ⟨hconc, hsign⟩
    · exact iff_of_true hc.not_isConcave4 hsign
    · refine iff_of_false (not_not.mpr hconc) ?_
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rintro (⟨hN, hM⟩ | ⟨hN, hM⟩) <;> linarith

/-- For a non-degenerate four-point configuration, `IsConvex4 A B C D ↔ ¬ IsConcave4 A B C D`. -/
theorem isConvex4_iff_not_isConcave4_of_not_isDegenerate4
    {A B C D : EuclideanSpace ℝ (Fin 2)} (hnd : ¬ IsDegenerate4 A B C D) :
    IsConvex4 A B C D ↔ ¬ IsConcave4 A B C D := by
  rcases classify_nondegenerate4 hnd with ⟨hc, _⟩ | ⟨hconc, _⟩
  · exact iff_of_true hc hc.not_isConcave4
  · exact iff_of_false (fun hc ↦ hc.not_isConcave4 hconc) (not_not.mpr hconc)

/-- For a non-degenerate four-point configuration, convexity `IsConvex4 A B C D` holds iff
`(0 ≤ hullN ∧ 0 ≤ hullM) ∨ (hullN ≤ 0 ∧ hullM ≤ 0)`. -/
theorem isConvex4_iff_of_not_isDegenerate4
    {A B C D : EuclideanSpace ℝ (Fin 2)} (hnd : ¬ IsDegenerate4 A B C D) :
    IsConvex4 A B C D ↔
      (0 ≤ hullN A B C D ∧ 0 ≤ hullM A B C D) ∨ (hullN A B C D ≤ 0 ∧ hullM A B C D ≤ 0) :=
  (isConvex4_iff_not_isConcave4_of_not_isDegenerate4 hnd).trans (not_isConcave4_iff A B C D)

/-- For a non-degenerate four-point configuration,
`IsConvex4 A B C D ∧ OrderedSequentially4 A B C D` holds iff
`0 ≤ hullN A B C D ∧ 0 ≤ hullM A B C D`. -/
theorem isConvex4_and_orderedSequentially4_iff_of_not_isDegenerate4
    {A B C D : EuclideanSpace ℝ (Fin 2)} (hnd : ¬ IsDegenerate4 A B C D) :
    (IsConvex4 A B C D ∧ OrderedSequentially4 A B C D) ↔
      (0 ≤ hullN A B C D ∧ 0 ≤ hullM A B C D) := by
  rw [not_isDegenerate4_iff_triDet_ne_zero] at hnd
  obtain ⟨hABC, hABD, hBCD, hACD⟩ := hnd
  constructor
  · rintro ⟨-, hord⟩
    rcases hord with h1 | h2
    · rw [hasConvexHullQuad_iff_triDet_pos] at h1
      exact ⟨(mul_pos h1.1 h1.2.2.2).le, (mul_pos h1.2.1 h1.2.2.1).le⟩
    · rw [hasConvexHullQuad_iff_triDet_pos] at h2
      have e1 : triDet A D C = -triDet A C D := triDet_swap_right A C D
      have e2 : triDet A D B = -triDet A B D := triDet_swap_right A B D
      have e3 : triDet D C B = -triDet B C D := triDet_swap_outer B C D
      have e4 : triDet A C B = -triDet A B C := triDet_swap_right A B C
      exact ⟨(mul_pos_of_neg_of_neg (by linarith) (by linarith)).le,
        (mul_pos_of_neg_of_neg (by linarith) (by linarith)).le⟩
  · rintro ⟨hN, hM⟩
    have hN_pos : 0 < hullN A B C D :=
      hN.lt_of_ne' (by rw [hullN_def]; exact mul_ne_zero hABC hACD)
    have hM_pos : 0 < hullM A B C D :=
      hM.lt_of_ne' (by rw [hullM_def]; exact mul_ne_zero hABD hBCD)
    have hord : OrderedSequentially4 A B C D := by
      rcases hABC.lt_or_gt with hABC_n | hABC_p
      · rcases thm_hulls_table_neg hABC_n hABD hBCD hACD with
          ⟨_, _, _, hq⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ |
          ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩
        · exact Or.inr hq
        all_goals exfalso; first
          | (rw [hullN_def] at hN_pos; linarith [mul_neg_of_neg_of_pos hABC_n h3])
          | (rw [hullM_def] at hM_pos; linarith [mul_neg_of_neg_of_pos h1 h2])
          | (rw [hullM_def] at hM_pos; linarith [mul_neg_of_pos_of_neg h1 h2])
      · rcases thm_hulls_table_pos hABC_p hABD hBCD hACD with
          ⟨_, _, _, hq⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ |
          ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩
        · exact Or.inl hq
        all_goals exfalso; first
          | (rw [hullN_def] at hN_pos; linarith [mul_neg_of_pos_of_neg hABC_p h3])
          | (rw [hullM_def] at hM_pos; linarith [mul_neg_of_pos_of_neg h1 h2])
          | (rw [hullM_def] at hM_pos; linarith [mul_neg_of_neg_of_pos h1 h2])
    exact ⟨hord.isConvex4, hord⟩

private lemma ne_of_coord0 {x y : EuclideanSpace ℝ (Fin 2)} (h : x 0 ≠ y 0) : x ≠ y :=
  fun heq ↦ h (congrArg (fun z ↦ z 0) heq)

private lemma ne_of_coord1 {x y : EuclideanSpace ℝ (Fin 2)} (h : x 1 ≠ y 1) : x ≠ y :=
  fun heq ↦ h (congrArg (fun z ↦ z 1) heq)

private lemma midpoint_seg_fin_two (a b : ℝ) :
    (!₂[(a + b) / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      segment ℝ (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) !₂[b, 0] := by
  refine ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Three-collinear erratum counterexample: the pairwise-distinct points
`A = (0, 0), B = (1, 0), C = (2, 0), D = (0, 1)` satisfy `0 ≤ hullN` and `0 ≤ hullM`, yet `B`
lies in `convexHull ℝ {A, C, D}`, so `¬ IsConvex4 A B C D`. -/
theorem three_collinear_hullN_nonneg_hullM_nonneg_not_isConvex4 :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    PairwiseDistinct4 A B C D ∧ 0 ≤ hullN A B C D ∧ 0 ≤ hullM A B C D ∧ ¬ IsConvex4 A B C D := by
  intro A B C D
  refine ⟨⟨ne_of_coord0 (by norm_num [A, B]), ne_of_coord0 (by norm_num [A, C]),
    ne_of_coord1 (by norm_num [A, D]), ne_of_coord0 (by norm_num [B, C]),
    ne_of_coord0 (by norm_num [B, D]), ne_of_coord0 (by norm_num [C, D])⟩, ?_, ?_, ?_⟩
  · rw [hullN_def, triDet_def]
    simp only [A, B, C, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [hullM_def, triDet_def, triDet_def]
    simp only [A, B, C, D, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · intro hc
    have hseg : B ∈ segment ℝ A C := by simpa [A, B, C] using midpoint_seg_fin_two 0 2
    exact hc.2.2.2 (segment_subset_convexHull (by simp) (by simp) hseg)

/-- Four-collinear erratum counterexample: the pairwise-distinct points
`A = (0, 0), B = (2, 0), C = (1, 0), D = (3, 0)` satisfy `hullN = 0` and `hullM = 0`, yet `C`
lies in `convexHull ℝ {A, B, D}`, so `¬ IsConvex4 A B C D` and `¬ OrderedSequentially4 A B C D`. -/
theorem four_collinear_hullN_zero_hullM_zero_not_isConvex4_not_orderedSequentially4 :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let D : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
    PairwiseDistinct4 A B C D ∧ hullN A B C D = 0 ∧ hullM A B C D = 0 ∧
      ¬ IsConvex4 A B C D ∧ ¬ OrderedSequentially4 A B C D := by
  intro A B C D
  refine ⟨⟨ne_of_coord0 (by norm_num [A, B]), ne_of_coord0 (by norm_num [A, C]),
    ne_of_coord0 (by norm_num [A, D]), ne_of_coord0 (by norm_num [B, C]),
    ne_of_coord0 (by norm_num [B, D]), ne_of_coord0 (by norm_num [C, D])⟩, ?_, ?_, ?_, ?_⟩
  · rw [hullN_def, triDet_def]
    simp only [A, B, C, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [hullM_def, triDet_def]
    simp only [A, B, D, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · intro hc
    have hseg : C ∈ segment ℝ A B := by simpa [A, B, C] using midpoint_seg_fin_two 0 2
    exact hc.2.1 (segment_subset_convexHull (by simp) (by simp) hseg)
  · rintro (h1 | h2)
    · rw [hasConvexHullQuad_iff_triDet_pos] at h1
      have h0 : triDet A B C = 0 := by
        simp only [triDet_def, A, B, C, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
      linarith [h1.1]
    · rw [hasConvexHullQuad_iff_triDet_pos] at h2
      have h0 : triDet A D C = 0 := by
        simp only [triDet_def, A, D, C, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
      linarith [h2.1]

end Theorem4Hulls

/-! ### Section 3: Concyclic Determinant Criterion -/

section ConcyclicDet

/-- The `4 × 4` concyclicity determinant for four points `A, B, C, D` in
`EuclideanSpace ℝ (Fin 2)`. -/
def concyclicDet (A B C D : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Matrix.det (Matrix.of ![
    ![A 0 ^ 2 + A 1 ^ 2, A 0, A 1, 1],
    ![B 0 ^ 2 + B 1 ^ 2, B 0, B 1, 1],
    ![C 0 ^ 2 + C 1 ^ 2, C 0, C 1, 1],
    ![D 0 ^ 2 + D 1 ^ 2, D 0, D 1, 1]])

/-- Definitional unfolding of `concyclicDet`. -/
theorem concyclicDet_def (A B C D : EuclideanSpace ℝ (Fin 2)) :
    concyclicDet A B C D = Matrix.det (Matrix.of ![
      ![A 0 ^ 2 + A 1 ^ 2, A 0, A 1, 1],
      ![B 0 ^ 2 + B 1 ^ 2, B 0, B 1, 1],
      ![C 0 ^ 2 + C 1 ^ 2, C 0, C 1, 1],
      ![D 0 ^ 2 + D 1 ^ 2, D 0, D 1, 1]]) := rfl

/-- Cofactor expansion of `concyclicDet` along the quadratic column. -/
theorem concyclicDet_eq_cofactor (A B C D : EuclideanSpace ℝ (Fin 2)) :
    concyclicDet A B C D =
      (A 0 ^ 2 + A 1 ^ 2) * triDet B C D - (B 0 ^ 2 + B 1 ^ 2) * triDet A C D +
        (C 0 ^ 2 + C 1 ^ 2) * triDet A B D - (D 0 ^ 2 + D 1 ^ 2) * triDet A B C := by
  rw [concyclicDet_def, Matrix.det_succ_column _ 0, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.isValue, zero_add, pow_zero, one_mul,
    Matrix.of_apply, Matrix.cons_val_zero, neg_mul, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, show (2 : ℕ) = 1 + 1 from rfl, pow_succ, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove, Fin.lt_def, triDet_def]
  norm_num; ring

private def concyclicBeta (B C D : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Matrix.det (Matrix.of ![![B 0 ^ 2 + B 1 ^ 2, B 1, 1],
    ![C 0 ^ 2 + C 1 ^ 2, C 1, 1], ![D 0 ^ 2 + D 1 ^ 2, D 1, 1]])

private def concyclicGamma (B C D : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Matrix.det (Matrix.of ![![B 0 ^ 2 + B 1 ^ 2, B 0, 1],
    ![C 0 ^ 2 + C 1 ^ 2, C 0, 1], ![D 0 ^ 2 + D 1 ^ 2, D 0, 1]])

private def concyclicDelta (B C D : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Matrix.det (Matrix.of ![![B 0 ^ 2 + B 1 ^ 2, B 0, B 1],
    ![C 0 ^ 2 + C 1 ^ 2, C 0, C 1], ![D 0 ^ 2 + D 1 ^ 2, D 0, D 1]])

private lemma concyclicDet_eq_quad (P B C D : EuclideanSpace ℝ (Fin 2)) :
    concyclicDet P B C D =
      triDet B C D * (P 0 ^ 2 + P 1 ^ 2) +
        concyclicBeta B C D * P 0 + concyclicGamma B C D * P 1 + concyclicDelta B C D := by
  rw [concyclicDet_eq_cofactor, concyclicBeta, concyclicGamma, concyclicDelta,
    Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    triDet_def]
  ring

private lemma concyclic_discriminant (B C D : EuclideanSpace ℝ (Fin 2)) :
    concyclicBeta B C D ^ 2 + concyclicGamma B C D ^ 2 -
        4 * triDet B C D * concyclicDelta B C D =
      dist B C ^ 2 * dist C D ^ 2 * dist D B ^ 2 := by
  have hdist : ∀ X Y : EuclideanSpace ℝ (Fin 2),
      dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := fun X Y ↦ by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [PiLp.sub_apply]
  rw [hdist B C, hdist C D, hdist D B, concyclicBeta, concyclicGamma, concyclicDelta,
    Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    triDet_def]
  ring

private lemma cospherical_or_collinear_three (X Y Z : EuclideanSpace ℝ (Fin 2)) :
    Cospherical ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))) ∨
      Collinear ℝ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  by_cases h0 : triDet X Y Z = 0
  · exact Or.inr ((triDet_eq_zero_iff_collinear X Y Z).mp h0)
  · have hind : AffineIndependent ℝ ![X, Y, Z] :=
      (triDet_ne_zero_iff_affineIndependent X Y Z).mp h0
    let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![X, Y, Z], hind⟩
    have hc : t.toPolygon.IsCospherical := t.toPolygon_isCospherical
    rw [Polygon.isCospherical_iff, Polygon.vertexSet_def] at hc
    change Cospherical (Set.range ![X, Y, Z]) at hc
    rw [range_tri_eq] at hc
    exact Or.inl hc

/-- **Concyclic determinant criterion**: `concyclicDet A B C D = 0` if and only if the four points
`A, B, C, D` lie on a circle (`EuclideanGeometry.Cospherical`) or on a straight line
(`Collinear ℝ`). -/
theorem concyclicDet_eq_zero_iff (A B C D : EuclideanSpace ℝ (Fin 2)) :
    concyclicDet A B C D = 0 ↔
      Cospherical ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) ∨
      Collinear ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
  constructor
  · intro hdet
    let α := triDet B C D; let β := concyclicBeta B C D
    let γ := concyclicGamma B C D; let δ := concyclicDelta B C D
    have hP : ∀ P ∈ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))),
        α * (P 0 ^ 2 + P 1 ^ 2) + β * P 0 + γ * P 1 + δ = 0 := by
      intro P hP; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · rwa [← concyclicDet_eq_quad]
      all_goals rw [← concyclicDet_eq_quad, concyclicDet_eq_cofactor]; simp only [triDet_def]; ring
    by_cases hα : α = 0
    · by_cases hdup : B = C ∨ B = D ∨ C = D
      · rcases hdup with rfl | rfl | rfl
        · rw [Set.insert_idem]; exact cospherical_or_collinear_three A B D
        · rw [Set.insert_comm B C, Set.pair_eq_singleton, Set.pair_comm]
          exact cospherical_or_collinear_three A B C
        · rw [Set.pair_eq_singleton]; exact cospherical_or_collinear_three A B C
      · push Not at hdup
        obtain ⟨hBC, hBD, hCD⟩ := hdup
        have hdisc : β ^ 2 + γ ^ 2 = dist B C ^ 2 * dist C D ^ 2 * dist D B ^ 2 := by
          have hd := concyclic_discriminant B C D
          change β ^ 2 + γ ^ 2 - 4 * α * δ = _ at hd
          rw [hα, mul_zero, zero_mul, sub_zero] at hd; exact hd
        have hpos : 0 < β ^ 2 + γ ^ 2 := by
          rw [hdisc]
          exact mul_pos (mul_pos (pow_pos (dist_pos.mpr hBC) 2) (pow_pos (dist_pos.mpr hCD) 2))
            (pow_pos (dist_pos.mpr hBD.symm) 2)
        have hne : β ≠ 0 ∨ γ ≠ 0 := by
          by_contra h0; push Not at h0; rw [h0.1, h0.2] at hpos; norm_num at hpos
        have hline : ∀ P ∈ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))),
            β * P 0 + γ * P 1 + δ = 0 := fun P hPm ↦ by
          have hq := hP P hPm; rw [hα, zero_mul, zero_add] at hq; exact hq
        right
        let v : EuclideanSpace ℝ (Fin 2) := !₂[-γ, β]
        rw [collinear_iff_of_mem (Set.mem_insert_of_mem A (Set.mem_insert B _))]
        refine ⟨v, fun P hPm ↦ ?_⟩
        have hPline : β * P 0 + γ * P 1 + δ = 0 := hline P hPm
        have hBline : β * B 0 + γ * B 1 + δ = 0 := hline B (by simp)
        rcases hne with hβ | hγ
        · refine ⟨(P 1 - B 1) / β, ?_⟩
          ext i; fin_cases i
          · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              v, Matrix.cons_val_zero]; field_simp; linarith
          · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              v, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
        · refine ⟨-(P 0 - B 0) / γ, ?_⟩
          ext i; fin_cases i
          · simp only [Fin.zero_eta, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              v, Matrix.cons_val_zero]; field_simp; ring
          · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              v, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; linarith
    · left
      let c : EuclideanSpace ℝ (Fin 2) := !₂[-β / (2 * α), -γ / (2 * α)]
      refine ⟨c, dist B c, fun P hPm ↦ ?_⟩
      have hsq : ∀ Q ∈ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))),
          (4 * α ^ 2) * dist Q c ^ 2 = β ^ 2 + γ ^ 2 - 4 * α * δ := fun Q hQm ↦ by
        have hq := hP Q hQm
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, c, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hmul : (4 * α ^ 2) * ((Q 0 - -β / (2 * α)) ^ 2 + (Q 1 - -γ / (2 * α)) ^ 2) =
            (2 * α * Q 0 + β) ^ 2 + (2 * α * Q 1 + γ) ^ 2 := by field_simp; ring
        rw [hmul]; linear_combination 4 * α * hq
      have heq : (4 * α ^ 2) * dist P c ^ 2 = (4 * α ^ 2) * dist B c ^ 2 :=
        (hsq P hPm).trans (hsq B (by simp)).symm
      have h4α : 4 * α ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (mul_left_cancel₀ h4α heq)
  · rintro (hc | hcol)
    · obtain ⟨c, r, hr⟩ := hc
      have hsq : ∀ P ∈ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))),
          P 0 ^ 2 + P 1 ^ 2 =
            2 * c 0 * P 0 + 2 * c 1 * P 1 + (r ^ 2 - c 0 ^ 2 - c 1 ^ 2) := fun P hPm ↦ by
        have hd2 : dist P c ^ 2 = r ^ 2 := by rw [hr P hPm]
        rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hd2
        simp only [PiLp.sub_apply] at hd2; linarith
      rw [concyclicDet_eq_cofactor, hsq A (by simp), hsq B (by simp), hsq C (by simp),
        hsq D (by simp), triDet_def, triDet_def, triDet_def, triDet_def]
      ring
    · obtain ⟨h1, h2, h3, h4⟩ := (all_triDet_eq_zero_iff_collinear A B C D).mpr hcol
      rw [concyclicDet_eq_cofactor, h1, h2, h3, h4]
      ring

end ConcyclicDet

/-! ### Section 4: Planar Reflection and Affine-Isometry Helpers -/

section ReflectionHelpers

private lemma reflection_affineSpan_pair_vsub (p q x : EuclideanSpace ℝ (Fin 2)) :
    reflection (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) x -ᵥ p =
      (2 * (⟪p -ᵥ q, x -ᵥ p⟫ / ‖p -ᵥ q‖ ^ 2)) • (p -ᵥ q) - (x -ᵥ p) := by
  let L := affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))
  have hne : Nonempty L := ⟨⟨p, left_mem_affineSpan_pair ℝ p q⟩⟩
  rw [reflection_apply_of_mem L x (left_mem_affineSpan_pair ℝ p q), vadd_vsub,
    Submodule.reflection_apply]
  have hstar : L.direction.starProjection (x -ᵥ p) =
      (⟪p -ᵥ q, x -ᵥ p⟫ / ‖p -ᵥ q‖ ^ 2) • (p -ᵥ q) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact L.direction.smul_mem _
        (AffineSubspace.vsub_mem_direction (left_mem_affineSpan_pair ℝ p q)
          (right_mem_affineSpan_pair ℝ p q))
    · intro w hw
      have hdir : L.direction = ℝ ∙ (p -ᵥ q) := by
        dsimp [L]; rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub]
      rw [hdir, Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hn : ‖p -ᵥ q‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hpq)
        rw [real_inner_comm (x -ᵥ p) (p -ᵥ q)]; field_simp; ring
  rw [hstar, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]; simp

/-- Reflecting `x` across the line through `p` and `q` negates `triDet p q x`. -/
theorem triDet_reflection_pair (p q x : EuclideanSpace ℝ (Fin 2)) :
    triDet p q (reflection
      (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) x) = -triDet p q x := by
  rw [triDet_eq_areaForm, triDet_eq_areaForm, reflection_affineSpan_pair_vsub]
  have hqp : q -ᵥ p = -(p -ᵥ q) := (neg_vsub_eq_vsub_rev p q).symm
  rw [hqp, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, map_sub, map_smul,
    stdPlaneOrientation.areaForm_apply_self, smul_zero, zero_sub, neg_neg]

/-- Exact squared distance-difference identity for reflection across the line `p q`. -/
theorem four_mul_triDet_mul_triDet_eq_dist_sq_mul_sub
    (p q x y : EuclideanSpace ℝ (Fin 2)) :
    4 * triDet p q x * triDet p q y =
      dist p q ^ 2 *
        (dist (reflection
          (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) x) y ^ 2 -
          dist x y ^ 2) := by
  by_cases hpq : p = q
  · subst hpq; simp [triDet_self_left, dist_self]
  let u := p -ᵥ q
  have hu : u ≠ 0 := vsub_ne_zero.mpr hpq
  have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  let a := x -ᵥ p; let b := y -ᵥ p; let c : ℝ := 2 * (⟪u, a⟫ / ‖u‖ ^ 2)
  have hrefl : reflection
      (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) x -ᵥ y = c • u - a - b := by
    rw [← vsub_sub_vsub_cancel_right _ y p, reflection_affineSpan_pair_vsub]
  have hdx : dist x y ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := by
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) x y, ← vsub_sub_vsub_cancel_right x y p,
      norm_sub_sq_real]
  have hdr : dist (reflection
      (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) x) y ^ 2 =
      c ^ 2 * ‖u‖ ^ 2 - 2 * c * ⟪u, a + b⟫ + (‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2) := by
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) _ y, hrefl, sub_sub, norm_sub_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, RCLike.conj_to_real,
      norm_add_sq_real]
    ring
  have hzero : c ^ 2 * ‖u‖ ^ 2 - 2 * c * ⟪u, a⟫ = 0 := by dsimp [c]; field_simp; ring
  have hdiff : dist (reflection
      (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) x) y ^ 2 - dist x y ^ 2 =
      4 * ⟪a, b⟫ - 2 * c * ⟪u, b⟫ := by rw [hdr, hdx, inner_add_right]; linarith
  have hgram : ⟪u, a⟫ * ⟪u, b⟫ +
      stdPlaneOrientation.areaForm u a * stdPlaneOrientation.areaForm u b = ‖u‖ ^ 2 * ⟪a, b⟫ :=
    stdPlaneOrientation.inner_mul_inner_add_areaForm_mul_areaForm u a b
  have hdetx : triDet p q x = -stdPlaneOrientation.areaForm u a := by
    rw [triDet_eq_areaForm, show q -ᵥ p = -u from (neg_vsub_eq_vsub_rev p q).symm,
      map_neg, LinearMap.neg_apply]
  have hdety : triDet p q y = -stdPlaneOrientation.areaForm u b := by
    rw [triDet_eq_areaForm, show q -ᵥ p = -u from (neg_vsub_eq_vsub_rev p q).symm,
      map_neg, LinearMap.neg_apply]
  have hdist_u : dist p q ^ 2 = ‖u‖ ^ 2 := by
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) p q]
  rw [hdist_u, hdiff, hdetx, hdety]; dsimp [c]; field_simp; linarith [hgram]

/-- Reflecting the middle vertex `B` across the line `A C` negates `triDet A B C`. -/
theorem triDet_reflection_mid (A B C : EuclideanSpace ℝ (Fin 2)) :
    triDet A (reflection
      (affineSpan ℝ ({A, C} : Set (EuclideanSpace ℝ (Fin 2)))) B) C = -triDet A B C := by
  linarith [triDet_swap_right A (reflection
    (affineSpan ℝ ({A, C} : Set (EuclideanSpace ℝ (Fin 2)))) B) C,
    triDet_reflection_pair A C B, triDet_swap_right A B C]

/-- Reflecting `B` across the diagonal `A C` negates `hullN A B C D`. -/
theorem hullN_reflection_mid (A B C D : EuclideanSpace ℝ (Fin 2)) :
    hullN A (reflection
      (affineSpan ℝ ({A, C} : Set (EuclideanSpace ℝ (Fin 2)))) B) C D = -hullN A B C D := by
  rw [hullN_def, hullN_def, triDet_reflection_mid]; ring

/-- Reflecting `C` across the diagonal `B D` negates `hullM A B C D`. -/
theorem hullM_reflection_mid (A B C D : EuclideanSpace ℝ (Fin 2)) :
    hullM A B (reflection
      (affineSpan ℝ ({B, D} : Set (EuclideanSpace ℝ (Fin 2)))) C) D = -hullM A B C D := by
  rw [hullM_def, hullM_def, triDet_reflection_mid]; ring

/-- Exact identity relating `hullN A B C D` to `dist B D ^ 2 - dist B' D ^ 2`, where `B'` is the
reflection of `B` across the line `A C`. -/
theorem four_mul_hullN_eq_dist_sq_mul_sub (A B C D : EuclideanSpace ℝ (Fin 2)) :
    4 * hullN A B C D =
      dist A C ^ 2 *
        (dist B D ^ 2 -
          dist (reflection
            (affineSpan ℝ ({A, C} : Set (EuclideanSpace ℝ (Fin 2)))) B) D ^ 2) := by
  have h := four_mul_triDet_mul_triDet_eq_dist_sq_mul_sub A C B D
  rw [triDet_swap_right A B C, hullN_def] at *
  linarith

/-- Exact identity relating `hullM A B C D` to `dist A C ^ 2 - dist A C' ^ 2`, where `C'` is the
reflection of `C` across the line `B D`. -/
theorem four_mul_hullM_eq_dist_sq_mul_sub (A B C D : EuclideanSpace ℝ (Fin 2)) :
    4 * hullM A B C D =
      dist B D ^ 2 *
        (dist A C ^ 2 -
          dist A (reflection
            (affineSpan ℝ ({B, D} : Set (EuclideanSpace ℝ (Fin 2)))) C) ^ 2) := by
  have h := four_mul_triDet_mul_triDet_eq_dist_sq_mul_sub B D C A
  rw [triDet_swap_right B C D, triDet_cycle A B D, dist_comm _ A, dist_comm C A] at h
  rw [hullM_def]; linarith

/-- For distinct points `p ≠ q`, `x` equals its reflection across the line `p q` iff
`triDet p q x = 0`. -/
theorem reflection_pair_eq_self_iff_triDet_eq_zero {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reflection (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) x = x ↔
      triDet p q x = 0 := by
  have hne : Nonempty (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨⟨p, left_mem_affineSpan_pair ℝ p q⟩⟩
  rw [reflection_eq_self_iff, triDet_eq_zero_iff_collinear]
  constructor
  · intro hx
    have hset : ({x, p, q} : Set (EuclideanSpace ℝ (Fin 2))) = {p, q, x} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hset ▸ collinear_insert_of_mem_affineSpan_pair hx
  · intro hcol; by_contra hnx
    have hind := affineIndependent_of_ne_of_mem_of_mem_of_notMem hpq
      (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q) hnx
    exact (collinear_iff_not_affineIndependent_set.mp hcol) hind

/-- When `A ≠ C`, reflecting `B` across `A C` preserves the distance to `D` iff
`hullN A B C D = 0`. -/
theorem dist_reflection_ac_eq_iff_hullN_eq_zero {A C : EuclideanSpace ℝ (Fin 2)} (hac : A ≠ C)
    (B D : EuclideanSpace ℝ (Fin 2)) :
    dist (reflection
      (affineSpan ℝ ({A, C} : Set (EuclideanSpace ℝ (Fin 2)))) B) D = dist B D ↔
      hullN A B C D = 0 := by
  have hmul := four_mul_hullN_eq_dist_sq_mul_sub A B C D
  have hpos : dist A C ^ 2 ≠ 0 := pow_ne_zero 2 (dist_pos.mpr hac).ne'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
  constructor
  · intro heq; rw [heq, sub_self, mul_zero] at hmul; linarith
  · intro h0; rw [h0, mul_zero, eq_comm, mul_eq_zero] at hmul
    rcases hmul with h | h
    · exact absurd h hpos
    · linarith

/-- When `B ≠ D`, reflecting `C` across `B D` preserves the distance to `A` iff
`hullM A B C D = 0`. -/
theorem dist_reflection_bd_eq_iff_hullM_eq_zero {B D : EuclideanSpace ℝ (Fin 2)} (hbd : B ≠ D)
    (A C : EuclideanSpace ℝ (Fin 2)) :
    dist A (reflection
      (affineSpan ℝ ({B, D} : Set (EuclideanSpace ℝ (Fin 2)))) C) = dist A C ↔
      hullM A B C D = 0 := by
  have hmul := four_mul_hullM_eq_dist_sq_mul_sub A B C D
  have hpos : dist B D ^ 2 ≠ 0 := pow_ne_zero 2 (dist_pos.mpr hbd).ne'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
  constructor
  · intro heq; rw [heq, sub_self, mul_zero] at hmul; linarith
  · intro h0; rw [h0, mul_zero, eq_comm, mul_eq_zero] at hmul
    rcases hmul with h | h
    · exact absurd h hpos
    · linarith

/-- Any affine endomorphism of `EuclideanSpace ℝ (Fin 2)` scales `triDet` by `LinearMap.det`. -/
theorem triDet_map_affineMap (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (A B C : EuclideanSpace ℝ (Fin 2)) :
    triDet (f A) (f B) (f C) = LinearMap.det f.linear * triDet A B C := by
  rw [triDet_eq_areaForm, triDet_eq_areaForm, ← f.linear_apply_vsub, ← f.linear_apply_vsub]
  exact stdPlaneOrientation.areaForm_comp_linearMap f.linear (B -ᵥ A) (C -ᵥ A)

/-- Coordinate alignment: given distinct points `p ≠ q` in `EuclideanSpace ℝ (Fin 2)`, there is
an orientation-preserving affine isometry equivalence mapping `p` to `0`, `q` to `(dist p q, 0)`,
and preserving `triDet`. -/
theorem exists_orientationPreserving_isometry_pair {p q : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      e p = 0 ∧ e q = !₂[dist p q, 0] ∧
      ∀ X Y Z : EuclideanSpace ℝ (Fin 2), triDet (e X) (e Y) (e Z) = triDet X Y Z := by
  let r : ℝ := dist p q; have hr : 0 < r := dist_pos.mpr hpq
  let d : EuclideanSpace ℝ (Fin 2) := q -ᵥ p; let u0 : ℝ := d 0 / r; let u1 : ℝ := d 1 / r
  have hd_sq : d 0 ^ 2 + d 1 ^ 2 = r ^ 2 := by
    have hnr : ‖d‖ ^ 2 = r ^ 2 := by
      rw [← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) q p, dist_comm]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hnr; exact hnr
  have hu_sq : u0 ^ 2 + u1 ^ 2 = 1 := by dsimp [u0, u1]; field_simp; exact hd_sq
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ !₂[u0 * v 0 + u1 * v 1, -u1 * v 0 + u0 * v 1]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;>
          · simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one]; ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;>
          · simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
              RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring }
  let e0 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearEquiv :=
        { L with
          invFun := fun w ↦ !₂[u0 * w 0 - u1 * w 1, u1 * w 0 + u0 * w 1]
          left_inv := fun v ↦ by
            ext i; fin_cases i <;>
              · simp only [Fin.zero_eta, Fin.mk_one, L, Matrix.cons_val_zero, Matrix.cons_val_one]
                first | linear_combination v 0 * hu_sq | linear_combination v 1 * hu_sq
          right_inv := fun w ↦ by
            ext i; fin_cases i <;>
              · simp only [Fin.zero_eta, Fin.mk_one, L, Matrix.cons_val_zero, Matrix.cons_val_one]
                first | linear_combination w 0 * hu_sq | linear_combination w 1 * hu_sq }
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, L,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu_sq }
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineIsometryEquiv.vaddConst ℝ p).symm.trans e0.toAffineIsometryEquiv
  have he_apply : ∀ X : EuclideanSpace ℝ (Fin 2), e X = L (X -ᵥ p) := fun _ ↦ rfl
  refine ⟨e, ?_, ?_, ?_⟩
  · simp [e]
  · ext i; fin_cases i
    · rw [he_apply]; simp only [Fin.zero_eta, L, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero]
      dsimp [u0, u1, d] at hd_sq ⊢; field_simp; linarith [hd_sq]
    · rw [he_apply]; simp only [Fin.mk_one, L, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [u0, u1, d]; field_simp; ring
  · intro X Y Z
    rw [triDet_def, he_apply, he_apply, he_apply]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      vsub_eq_sub, PiLp.sub_apply]
    rw [triDet_def]
    linear_combination ((Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)) * hu_sq

end ReflectionHelpers

end Papers.arxiv_2302_10071
