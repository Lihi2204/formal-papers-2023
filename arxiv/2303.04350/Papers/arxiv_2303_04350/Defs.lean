module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.Geometry.Polygon.Simple

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Core Planar Geometry and Covering Path Definitions for `arXiv:2303.04350`

This module defines the planar geometry and covering-path primitives studied in Ahmad Biniaz,
*"Improved Bounds for Covering Paths and Trees in the Plane"* (`arXiv:2303.04350`), over the
canonical Euclidean plane `EuclideanSpace ℝ (Fin 2)`:

* **Planar coordinates, orientation, slopes, and isometries**: `mkPt`, `cross2`, `orient2`,
  `slope`, `InGeneralPosition`, `DistinctX`, planar rotations `rot2`, reflections `reflectX` and
  `reflectY`, and generic rotation into `DistinctX` (`exists_rot2_distinctX`).
* **Noncrossing covering paths and cycles**: `SegmentsNoncrossing`, `PolygonalPath`,
  `PolygonalPath.IsNoncrossing`, `PolygonalPath.Covers`, `PolygonalPath.IsSpanning`,
  `PolygonalPath.relInterior`, `PolygonalPath.concat`, `PolygonalPath.subdivideLast`,
  `PolygonalPath.subdivideFirst`, `coveringPathNumber` ($\pi(n)$), and `IsCoveringCycle`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Planar Points, Orientation, Slopes, and General Position -/

section PlanarBasics

/-- Construct a point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- First coordinate of `mkPt x y`. -/
@[simp]
theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := by rfl

/-- Second coordinate of `mkPt x y`. -/
@[simp]
theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := by rfl

/-- Coordinate extensionality in `EuclideanSpace ℝ (Fin 2)`. -/
theorem pt_ext_iff {p q : EuclideanSpace ℝ (Fin 2)} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i
  fin_cases i
  exacts [h0, h1]

/-- Coordinate extensionality helper in `EuclideanSpace ℝ (Fin 2)`. -/
theorem pt_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q :=
  pt_ext_iff.mpr ⟨h0, h1⟩

/-- Every point `p : EuclideanSpace ℝ (Fin 2)` equals `mkPt (p 0) (p 1)`. -/
@[simp]
theorem mkPt_eta (p : EuclideanSpace ℝ (Fin 2)) : mkPt (p 0) (p 1) = p :=
  pt_ext (mkPt_zero _ _) (mkPt_one _ _)

/-- Injectivity of `mkPt`. -/
theorem mkPt_inj {x₁ y₁ x₂ y₂ : ℝ} : mkPt x₁ y₁ = mkPt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  rw [pt_ext_iff, mkPt_zero, mkPt_zero, mkPt_one, mkPt_one]

/-- Two-dimensional determinant (signed cross product) `u 0 * v 1 - u 1 * v 0`. -/
def cross2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Formula for `cross2`. -/
theorem cross2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2 u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Antisymmetry of `cross2`. -/
theorem cross2_swap (u v : EuclideanSpace ℝ (Fin 2)) : cross2 u v = -cross2 v u := by
  simp only [cross2_eq]
  ring

/-- `cross2` with self is zero. -/
@[simp]
theorem cross2_self (u : EuclideanSpace ℝ (Fin 2)) : cross2 u u = 0 := by
  simp only [cross2_eq]
  ring

/-- Additivity of `cross2` in the second argument. -/
theorem cross2_add_right (u v w : EuclideanSpace ℝ (Fin 2)) :
    cross2 u (v + w) = cross2 u v + cross2 u w := by
  simp only [cross2_eq, PiLp.add_apply]
  ring

/-- Additivity of `cross2` in the first argument. -/
theorem cross2_add_left (u v w : EuclideanSpace ℝ (Fin 2)) :
    cross2 (u + v) w = cross2 u w + cross2 v w := by
  simp only [cross2_eq, PiLp.add_apply]
  ring

/-- Scalar linearity of `cross2` in the second argument. -/
theorem cross2_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2 u (c • v) = c * cross2 u v := by
  simp only [cross2_eq, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Scalar linearity of `cross2` in the first argument. -/
theorem cross2_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2 (c • u) v = c * cross2 u v := by
  simp only [cross2_eq, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Signed orientation `cross2 (b - a) (c - a)` of an ordered triple `(a, b, c)` in `ℝ²`.
Positive iff `c` lies strictly to the left of the directed line from `a` to `b`. -/
def orient2 (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  cross2 (b - a) (c - a)

/-- Explicit formula for `orient2`. -/
theorem orient2_eq (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2 a b c = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
  simp only [orient2, cross2_eq, PiLp.sub_apply]

/-- Swapping the last two arguments negates `orient2`. -/
theorem orient2_swap_bc (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2 a c b = -orient2 a b c := by
  simp only [orient2_eq]; ring

/-- Swapping the first two arguments negates `orient2`. -/
theorem orient2_swap_ab (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2 b a c = -orient2 a b c := by
  simp only [orient2_eq]; ring

/-- Cyclic permutation invariance of `orient2`. -/
theorem orient2_cycle (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2 b c a = orient2 a b c := by
  simp only [orient2_eq]; ring

/-- `orient2` vanishes when the first two arguments coincide. -/
@[simp]
theorem orient2_self_left (a c : EuclideanSpace ℝ (Fin 2)) : orient2 a a c = 0 := by
  simp only [orient2_eq]; ring

/-- `orient2` vanishes when the first and third arguments coincide. -/
@[simp]
theorem orient2_self_outer (a b : EuclideanSpace ℝ (Fin 2)) : orient2 a b a = 0 := by
  simp only [orient2_eq]; ring

/-- `orient2` vanishes when the second and third arguments coincide. -/
@[simp]
theorem orient2_self_right (a b : EuclideanSpace ℝ (Fin 2)) : orient2 a b b = 0 := by
  simp only [orient2_eq]; ring

/-- Linear-combination formula for `orient2` along a third point. -/
theorem orient2_lineMap_right (a b u v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    orient2 a b (AffineMap.lineMap u v t) =
      (1 - t) * orient2 a b u + t * orient2 a b v := by
  simp only [orient2_eq, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Collinearity of three planar points is equivalent to vanishing of `orient2`. -/
theorem collinear_triple_iff_orient2_eq_zero (a b c : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔ orient2 a b c = 0 := by
  rw [collinear_iff_of_mem (Set.mem_insert a _)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨t₁, ht₁⟩ := hv b (Set.mem_insert_of_mem a (Set.mem_insert b _))
    obtain ⟨t₂, ht₂⟩ := hv c (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl))
    have hb : b - a = t₁ • v := by rw [ht₁, vadd_eq_add, add_sub_cancel_right]
    have hc : c - a = t₂ • v := by rw [ht₂, vadd_eq_add, add_sub_cancel_right]
    rw [orient2, hb, hc, cross2_smul_left, cross2_smul_right, cross2_self, mul_zero, mul_zero]
  · intro h
    by_cases hab : b = a
    · refine ⟨c - a, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hpa | hpb | hpc
      · exact ⟨0, by simp [hpa]⟩
      · exact ⟨0, by simp [hpb, hab]⟩
      · exact ⟨1, by simp [hpc]⟩
    · refine ⟨b - a, fun p hp ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hpa | hpb | hpc
      · exact ⟨0, by simp [hpa]⟩
      · exact ⟨1, by simp [hpb]⟩
      · rw [hpc]
        rw [orient2_eq] at h
        by_cases hx : b 0 - a 0 ≠ 0
        · refine ⟨(c 0 - a 0) / (b 0 - a 0), pt_ext ?_ ?_⟩
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hx]
            ring
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hx]
            linarith
        · push Not at hx
          have hy : b 1 - a 1 ≠ 0 := by
            intro hy0
            exact hab (pt_ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy0))
          have hcx : c 0 - a 0 = 0 := by
            have hmul : (b 1 - a 1) * (c 0 - a 0) = 0 := by
              rw [hx, zero_mul, zero_sub, neg_eq_zero] at h
              exact h
            exact (mul_eq_zero.mp hmul).resolve_left hy
          refine ⟨(c 1 - a 1) / (b 1 - a 1), pt_ext ?_ ?_⟩
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            rw [hx, mul_zero, zero_add]
            linarith
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hy]
            ring

/-- Slope `(b 1 - a 1) / (b 0 - a 0)` between two planar points (totalized to `0` when vertical;
geometric lemmas guard with `a 0 ≠ b 0` or `a 0 < b 0`). -/
noncomputable def slope (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 1 - a 1) / (b 0 - a 0)

/-- Explicit formula for `slope`. -/
theorem slope_eq (a b : EuclideanSpace ℝ (Fin 2)) :
    slope a b = (b 1 - a 1) / (b 0 - a 0) := by rfl

/-- Symmetry of `slope`. -/
theorem slope_comm (a b : EuclideanSpace ℝ (Fin 2)) : slope a b = slope b a := by
  simp only [slope_eq]
  rw [← neg_div_neg_eq (b 1 - a 1) (b 0 - a 0)]
  ring_nf

/-- Relation between `orient2 a b c` and the slopes `slope a b` and `slope b c`. -/
theorem orient2_eq_mul_slope_sub {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 ≠ b 0) (hbc : b 0 ≠ c 0) :
    orient2 a b c = (b 0 - a 0) * (c 0 - b 0) * (slope b c - slope a b) := by
  have h1 : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
  have h2 : c 0 - b 0 ≠ 0 := sub_ne_zero.mpr hbc.symm
  simp only [orient2_eq, slope_eq]
  field_simp [h1, h2]
  ring

/-- When `a 0 < b 0 < c 0`, `0 < orient2 a b c` iff `slope a b < slope b c`. -/
theorem orient2_pos_iff_slope_lt {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    0 < orient2 a b c ↔ slope a b < slope b c := by
  rw [orient2_eq_mul_slope_sub hab.ne hbc.ne,
    mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc)), sub_pos]

/-- When `a 0 < b 0 < c 0`, `orient2 a b c < 0` iff `slope b c < slope a b`. -/
theorem orient2_neg_iff_slope_lt {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    orient2 a b c < 0 ↔ slope b c < slope a b := by
  rw [orient2_eq_mul_slope_sub hab.ne hbc.ne]
  have hpos : 0 < (b 0 - a 0) * (c 0 - b 0) := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc)
  constructor <;> intro h <;> nlinarith

/-- A finite planar point set `P` is in **general position** if no three distinct points of `P`
are collinear (`main.tex:165-166`). -/
def InGeneralPosition (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Characterization of `InGeneralPosition` via nonvanishing of `orient2`. -/
theorem inGeneralPosition_iff_orient2_ne_zero {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    InGeneralPosition P ↔
      ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → orient2 a b c ≠ 0 := by
  simp only [InGeneralPosition, collinear_triple_iff_orient2_eq_zero]

/-- Hereditary property of `InGeneralPosition` under subsets. -/
theorem InGeneralPosition.subset {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQ : InGeneralPosition Q) (hPQ : P ⊆ Q) : InGeneralPosition P :=
  fun a ha b hb c hc hab hac hbc ↦ hQ a (hPQ ha) b (hPQ hb) c (hPQ hc) hab hac hbc

/-- Eliminator for `InGeneralPosition`. -/
theorem InGeneralPosition.not_collinear {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : InGeneralPosition P) {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
  hP a ha b hb c hc hab hac hbc

/-- No two distinct points of `P` share the same `x`-coordinate. -/
def DistinctX (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a 0 ≠ b 0

/-- Characterization of `DistinctX`. -/
theorem distinctX_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    DistinctX P ↔ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → a 0 ≠ b 0 := by rfl

/-- Eliminator for `DistinctX`. -/
theorem DistinctX.ne_x {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : DistinctX P)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) : a 0 ≠ b 0 :=
  hP a ha b hb hab

/-- Hereditary property of `DistinctX` under subsets. -/
theorem DistinctX.subset {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQ : DistinctX Q) (hPQ : P ⊆ Q) : DistinctX P :=
  fun a ha b hb hab ↦ hQ a (hPQ ha) b (hPQ hb) hab

/-! ### Planar Rotations and Reflections -/

private lemma norm_mkPt_eq {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h : a ^ 2 + b ^ 2 = p 0 ^ 2 + p 1 ^ 2) : ‖mkPt a b‖ = ‖p‖ := by
  have hsq : ‖mkPt a b‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [mkPt_zero, mkPt_one, Real.norm_eq_abs, sq_abs]
    exact h
  nlinarith [norm_nonneg p, norm_nonneg (mkPt a b)]

/-- Counterclockwise rotation of `EuclideanSpace ℝ (Fin 2)` by angle `θ`. -/
noncomputable def rot2 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := mkPt (Real.cos θ * p 0 - Real.sin θ * p 1) (Real.sin θ * p 0 + Real.cos θ * p 1)
  invFun p := mkPt (Real.cos θ * p 0 + Real.sin θ * p 1) (-Real.sin θ * p 0 + Real.cos θ * p 1)
  map_add' p q := by
    apply pt_ext <;> simp only [mkPt_zero, mkPt_one, PiLp.add_apply] <;> ring
  map_smul' c p := by
    apply pt_ext <;> simp only [mkPt_zero, mkPt_one, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> ring
  left_inv p := by
    have hc := Real.cos_sq_add_sin_sq θ
    apply pt_ext <;> simp only [mkPt_zero, mkPt_one]
    · linear_combination p 0 * hc
    · linear_combination p 1 * hc
  right_inv p := by
    have hc := Real.cos_sq_add_sin_sq θ
    apply pt_ext <;> simp only [mkPt_zero, mkPt_one]
    · linear_combination p 0 * hc
    · linear_combination p 1 * hc
  norm_map' p := norm_mkPt_eq (by linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.cos_sq_add_sin_sq θ)

/-- First coordinate of `rot2 θ p`. -/
@[simp]
theorem rot2_apply_zero (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ p 0 = Real.cos θ * p 0 - Real.sin θ * p 1 := by rfl

/-- Second coordinate of `rot2 θ p`. -/
@[simp]
theorem rot2_apply_one (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ p 1 = Real.sin θ * p 0 + Real.cos θ * p 1 := by rfl

/-- `rot2 θ` preserves `orient2`. -/
theorem orient2_rot2 (θ : ℝ) (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2 (rot2 θ a) (rot2 θ b) (rot2 θ c) = orient2 a b c := by
  simp only [orient2_eq, rot2_apply_zero, rot2_apply_one]
  linear_combination ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) *
    Real.cos_sq_add_sin_sq θ

/-- Reflection across the `x`-axis `(x, y) ↦ (x, -y)`. -/
noncomputable def reflectY : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := mkPt (p 0) (-p 1)
  invFun p := mkPt (p 0) (-p 1)
  map_add' p q := by apply pt_ext <;> simp only [mkPt_zero, mkPt_one, PiLp.add_apply]; ring
  map_smul' c p := by
    apply pt_ext <;> simp only [mkPt_zero, mkPt_one, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring
  left_inv p := by apply pt_ext <;> simp
  right_inv p := by apply pt_ext <;> simp
  norm_map' p := norm_mkPt_eq (by ring)

/-- First coordinate of `reflectY p`. -/
@[simp]
theorem reflectY_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : reflectY p 0 = p 0 := by rfl

/-- Second coordinate of `reflectY p`. -/
@[simp]
theorem reflectY_apply_one (p : EuclideanSpace ℝ (Fin 2)) : reflectY p 1 = -p 1 := by rfl

/-- `reflectY` is involutive. -/
@[simp]
theorem reflectY_reflectY (p : EuclideanSpace ℝ (Fin 2)) : reflectY (reflectY p) = p :=
  reflectY.left_inv p

/-- `reflectY` negates `orient2`. -/
theorem orient2_reflectY (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2 (reflectY a) (reflectY b) (reflectY c) = -orient2 a b c := by
  simp only [orient2_eq, reflectY_apply_zero, reflectY_apply_one]; ring

/-- Reflection across the `y`-axis `(x, y) ↦ (-x, y)`. -/
noncomputable def reflectX : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := mkPt (-p 0) (p 1)
  invFun p := mkPt (-p 0) (p 1)
  map_add' p q := by apply pt_ext <;> simp only [mkPt_zero, mkPt_one, PiLp.add_apply]; ring
  map_smul' c p := by
    apply pt_ext <;> simp only [mkPt_zero, mkPt_one, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring
  left_inv p := by apply pt_ext <;> simp
  right_inv p := by apply pt_ext <;> simp
  norm_map' p := norm_mkPt_eq (by ring)

/-- First coordinate of `reflectX p`. -/
@[simp]
theorem reflectX_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : reflectX p 0 = -p 0 := by rfl

/-- Second coordinate of `reflectX p`. -/
@[simp]
theorem reflectX_apply_one (p : EuclideanSpace ℝ (Fin 2)) : reflectX p 1 = p 1 := by rfl

/-- `reflectX` is involutive. -/
@[simp]
theorem reflectX_reflectX (p : EuclideanSpace ℝ (Fin 2)) : reflectX (reflectX p) = p :=
  reflectX.left_inv p

/-- `reflectX` negates `orient2`. -/
theorem orient2_reflectX (a b c : EuclideanSpace ℝ (Fin 2)) :
    orient2 (reflectX a) (reflectX b) (reflectX c) = -orient2 a b c := by
  simp only [orient2_eq, reflectX_apply_zero, reflectX_apply_one]; ring

/-- Any linear isometry equivalence preserves `InGeneralPosition`. -/
theorem inGeneralPosition_image_equiv [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : InGeneralPosition P) :
    InGeneralPosition (P.image e) := by
  intro a ha b hb c hc hab hac hbc hcol
  rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
  rcases Finset.mem_image.mp hc with ⟨c', hc', rfl⟩
  rw [collinear_iff_of_mem (Set.mem_insert (e a') _)] at hcol
  rcases hcol with ⟨v, hv⟩
  have hcol' : Collinear ℝ ({a', b', c'} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [collinear_iff_of_mem (Set.mem_insert a' _)]
    refine ⟨e.symm v, fun p hp ↦ ?_⟩
    have hep : e p ∈ ({e a', e b', e c'} : Set (EuclideanSpace ℝ (Fin 2))) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    obtain ⟨r, hr⟩ := hv (e p) hep
    refine ⟨r, ?_⟩
    have := congrArg e.symm hr
    simpa [vadd_eq_add] using this
  exact hP a' ha' b' hb' c' hc' (fun h ↦ hab (congrArg e h)) (fun h ↦ hac (congrArg e h))
    (fun h ↦ hbc (congrArg e h)) hcol'

/-- Any finite planar point set can be rotated by some angle `θ ∈ (-π / 2, π / 2)` so that
no two points share the same `x`-coordinate. -/
theorem exists_rot2_distinctX [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), DistinctX (P.image (rot2 θ)) := by
  let bad : Finset ℝ :=
    P.offDiag.image (fun pq ↦ Real.arctan ((pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)))
  have hinf : (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) \ (bad : Set ℝ)).Infinite :=
    (Set.Ioo_infinite (by linarith [Real.pi_pos])).sdiff bad.finite_toSet
  obtain ⟨θ, hθ_mem, hθ_not_bad⟩ := hinf.nonempty
  refine ⟨θ, hθ_mem, fun u hu v hv huv hx ↦ ?_⟩
  rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_mem
  have hdiff : Real.cos θ * (a 0 - b 0) = Real.sin θ * (a 1 - b 1) := by
    simp only [rot2_apply_zero] at hx
    linarith
  have hy_ne : a 1 - b 1 ≠ 0 := by
    intro hy0
    rw [hy0, mul_zero] at hdiff
    have hx0 : a 0 = b 0 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcos_pos.ne')
    exact huv (congrArg (rot2 θ) (pt_ext hx0 (sub_eq_zero.mp hy0)))
  have htan : Real.tan θ = (a 0 - b 0) / (a 1 - b 1) := by
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_pos.ne' hy_ne]
    linarith
  exact hθ_not_bad (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, fun h ↦ huv (congrArg (rot2 θ) h)⟩,
      Real.arctan_eq_of_tan_eq htan hθ_mem⟩))

end PlanarBasics

/-! ### Noncrossing Segments, Covering Paths, and Covering Cycles -/

section CoveringPaths

/-- Two closed planar segments are **noncrossing** if every point in their intersection is a
common endpoint of both segments. -/
def SegmentsNoncrossing (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ ⊆ ({u₁, v₁} : Set _) ∩ {u₂, v₂}

/-- Unfolding characterization of `SegmentsNoncrossing`. -/
theorem segmentsNoncrossing_iff {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)} :
    SegmentsNoncrossing u₁ v₁ u₂ v₂ ↔
      segment ℝ u₁ v₁ ∩ segment ℝ u₂ v₂ ⊆ ({u₁, v₁} : Set _) ∩ {u₂, v₂} := by rfl

/-- Symmetry of `SegmentsNoncrossing`. -/
theorem SegmentsNoncrossing.symm {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) : SegmentsNoncrossing u₂ v₂ u₁ v₁ := by
  rw [segmentsNoncrossing_iff, Set.inter_comm, Set.inter_comm ({u₂, v₂} : Set _)]
  exact h

/-- Reversing the first segment preserves `SegmentsNoncrossing`. -/
theorem SegmentsNoncrossing.swap_left {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) : SegmentsNoncrossing v₁ u₁ u₂ v₂ := by
  rw [segmentsNoncrossing_iff, segment_symm, Set.pair_comm v₁ u₁]
  exact h

/-- Reversing the second segment preserves `SegmentsNoncrossing`. -/
theorem SegmentsNoncrossing.swap_right {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) : SegmentsNoncrossing u₁ v₁ v₂ u₂ :=
  h.symm.swap_left.symm

/-- Any injective affine map preserves `SegmentsNoncrossing`. -/
theorem SegmentsNoncrossing.map_affine {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hf : Function.Injective f) (h : SegmentsNoncrossing u₁ v₁ u₂ v₂) :
    SegmentsNoncrossing (f u₁) (f v₁) (f u₂) (f v₂) := by
  intro x ⟨hx₁, hx₂⟩
  rw [← image_segment] at hx₁ hx₂
  rcases hx₁ with ⟨p, hp₁, rfl⟩
  rcases hx₂ with ⟨q, hq₂, hfq⟩
  have hpq : q = p := hf hfq
  subst hpq
  have hmem := h ⟨hp₁, hq₂⟩
  refine ⟨?_, ?_⟩
  · rcases hmem.1 with rfl | rfl <;> simp
  · rcases hmem.2 with rfl | rfl <;> simp

/-- Disjoint segments are noncrossing. -/
theorem segmentsNoncrossing_of_disjoint {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : Disjoint (segment ℝ u₁ v₁) (segment ℝ u₂ v₂)) :
    SegmentsNoncrossing u₁ v₁ u₂ v₂ :=
  fun _ hx ↦ (Set.disjoint_left.mp h hx.1 hx.2).elim

/-- Two segments sharing an endpoint `u` whose remaining endpoints are not collinear with `u`
meet only at `{u}` and are noncrossing. -/
theorem segmentsNoncrossing_of_orient2_ne_zero_shared {u v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (h : orient2 u v₁ v₂ ≠ 0) :
    segment ℝ u v₁ ∩ segment ℝ u v₂ = {u} ∧ SegmentsNoncrossing u v₁ u v₂ := by
  have heq : segment ℝ u v₁ ∩ segment ℝ u v₂ = {u} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a₁, b₁, _, _, hab₁, rfl⟩, ⟨a₂, b₂, _, _, hab₂, hp₂⟩⟩
      have hv : b₁ • (v₁ - u) = b₂ • (v₂ - u) := by
        have h1 : a₁ • u + b₁ • v₁ - u = b₁ • (v₁ - u) := by
          rw [show a₁ = 1 - b₁ by linarith]; module
        have h2 : a₂ • u + b₂ • v₂ - u = b₂ • (v₂ - u) := by
          rw [show a₂ = 1 - b₂ by linarith]; module
        rw [← h1, ← h2, hp₂]
      have hcr : b₁ * orient2 u v₁ v₂ = 0 := by
        calc
          b₁ * orient2 u v₁ v₂ = cross2 (b₁ • (v₁ - u)) (v₂ - u) := by
            rw [orient2, cross2_smul_left]
          _ = cross2 (b₂ • (v₂ - u)) (v₂ - u) := by rw [hv]
          _ = b₂ * cross2 (v₂ - u) (v₂ - u) := cross2_smul_left _ _ _
          _ = 0 := by simp
      have hb₁ : b₁ = 0 := (mul_eq_zero.mp hcr).resolve_right h
      rw [show a₁ = 1 by linarith, hb₁, one_smul, zero_smul, add_zero]
    · intro hp
      rw [hp]
      exact ⟨left_mem_segment ℝ u v₁, left_mem_segment ℝ u v₂⟩
  refine ⟨heq, fun p hp ↦ ?_⟩
  rw [heq, Set.mem_singleton_iff] at hp
  simp [hp]

/-- Two segments strictly separated by a linear functional are disjoint and noncrossing. -/
theorem segmentsNoncrossing_of_linear_lt {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (h : max (f u₁) (f v₁) < min (f u₂) (f v₂)) :
    Disjoint (segment ℝ u₁ v₁) (segment ℝ u₂ v₂) ∧ SegmentsNoncrossing u₁ v₁ u₂ v₂ := by
  have hdisj : Disjoint (segment ℝ u₁ v₁) (segment ℝ u₂ v₂) := by
    rw [Set.disjoint_left]
    rintro p ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hab₂, hp₂⟩
    have hf₁ : f (a₁ • u₁ + b₁ • v₁) ≤ max (f u₁) (f v₁) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact Convex.combo_le_max (f u₁) (f v₁) ha₁ hb₁ hab₁
    have hf₂ : min (f u₂) (f v₂) ≤ f (a₂ • u₂ + b₂ • v₂) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact Convex.min_le_combo (f u₂) (f v₂) ha₂ hb₂ hab₂
    have hfeq : f (a₁ • u₁ + b₁ • v₁) = f (a₂ • u₂ + b₂ • v₂) := congrArg f hp₂.symm
    linarith
  exact ⟨hdisj, segmentsNoncrossing_of_disjoint hdisj⟩

/-- Two segments sharing an endpoint `u` on weakly opposite sides of a linear functional level set
(`f v₁ < f u ≤ f v₂`) meet only at `{u}` and are noncrossing. -/
theorem segmentsNoncrossing_of_linear_lt_le_shared {u v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (hv₁ : f v₁ < f u) (hv₂ : f u ≤ f v₂) :
    segment ℝ u v₁ ∩ segment ℝ u v₂ = {u} ∧ SegmentsNoncrossing u v₁ u v₂ := by
  have heq : segment ℝ u v₁ ∩ segment ℝ u v₂ = {u} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a₁, b₁, _, hb₁, hab₁, rfl⟩, ⟨a₂, b₂, _, hb₂, hab₂, hp₂⟩⟩
      have hf₁ : f (a₁ • u + b₁ • v₁) = f u - b₁ * (f u - f v₁) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          show a₁ = 1 - b₁ by linarith]
        ring
      have hf₂ : f (a₂ • u + b₂ • v₂) = f u + b₂ * (f v₂ - f u) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          show a₂ = 1 - b₂ by linarith]
        ring
      have hfeq : f (a₁ • u + b₁ • v₁) = f (a₂ • u + b₂ • v₂) := congrArg f hp₂.symm
      have hpos : 0 < f u - f v₁ := sub_pos.mpr hv₁
      have hb₁_zero : b₁ = 0 :=
        (mul_eq_zero.mp (le_antisymm (by nlinarith [mul_nonneg hb₂ (sub_nonneg.mpr hv₂)])
          (mul_nonneg hb₁ hpos.le))).resolve_right hpos.ne'
      rw [show a₁ = 1 by linarith, hb₁_zero, one_smul, zero_smul, add_zero]
    · intro hp
      rw [hp]
      exact ⟨left_mem_segment ℝ u v₁, left_mem_segment ℝ u v₂⟩
  refine ⟨heq, fun p hp ↦ ?_⟩
  rw [heq, Set.mem_singleton_iff] at hp
  simp [hp]

/-- A straight-line polygonal path with `m` edges (`m + 1` vertices) in `ℝ²`. -/
@[ext]
structure PolygonalPath (m : ℕ) where
  /-- Ordered vertices of the polygonal path. -/
  verts : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)

namespace PolygonalPath

/-- Starting endpoint of a polygonal path. -/
def startPt {m : ℕ} (δ : PolygonalPath m) : EuclideanSpace ℝ (Fin 2) :=
  δ.verts 0

/-- Explicit formula for `startPt`. -/
theorem startPt_eq {m : ℕ} (δ : PolygonalPath m) : δ.startPt = δ.verts 0 := by rfl

/-- Ending endpoint of a polygonal path. -/
def endPt {m : ℕ} (δ : PolygonalPath m) : EuclideanSpace ℝ (Fin 2) :=
  δ.verts (Fin.last m)

/-- Explicit formula for `endPt`. -/
theorem endPt_eq {m : ℕ} (δ : PolygonalPath m) : δ.endPt = δ.verts (Fin.last m) := by rfl

/-- Closed straight-line segment of the `i`-th edge of a polygonal path. -/
def edgeSet {m : ℕ} (δ : PolygonalPath m) (i : Fin m) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (δ.verts i.castSucc) (δ.verts i.succ)

/-- Explicit formula for `edgeSet`. -/
theorem edgeSet_eq {m : ℕ} (δ : PolygonalPath m) (i : Fin m) :
    δ.edgeSet i = segment ℝ (δ.verts i.castSucc) (δ.verts i.succ) := by rfl

/-- Geometric point set covered by a polygonal path (union of its vertices and edges). -/
def pointSet {m : ℕ} (δ : PolygonalPath m) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range δ.verts ∪ ⋃ i : Fin m, δ.edgeSet i

/-- Membership characterization for `PolygonalPath.pointSet`. -/
theorem mem_pointSet_iff {m : ℕ} (δ : PolygonalPath m) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ δ.pointSet ↔
      (∃ i : Fin (m + 1), δ.verts i = x) ∨
        ∃ i : Fin m, x ∈ segment ℝ (δ.verts i.castSucc) (δ.verts i.succ) := by
  simp [pointSet, edgeSet]

/-- Every vertex of a polygonal path lies in its `pointSet`. -/
theorem vert_mem_pointSet {m : ℕ} (δ : PolygonalPath m) (i : Fin (m + 1)) :
    δ.verts i ∈ δ.pointSet :=
  Or.inl ⟨i, rfl⟩

/-- Every edge segment of a polygonal path is contained in its `pointSet`. -/
theorem edgeSet_subset_pointSet {m : ℕ} (δ : PolygonalPath m) (i : Fin m) :
    δ.edgeSet i ⊆ δ.pointSet :=
  fun _ hx ↦ Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩)

/-- Relative interior of a polygonal path: all points of the path other than its two endpoints. -/
def relInterior {m : ℕ} (δ : PolygonalPath m) : Set (EuclideanSpace ℝ (Fin 2)) :=
  δ.pointSet \ {δ.startPt, δ.endPt}

/-- Explicit formula for `relInterior`. -/
theorem relInterior_eq {m : ℕ} (δ : PolygonalPath m) :
    δ.relInterior = δ.pointSet \ {δ.startPt, δ.endPt} := by rfl

/-- Membership characterization for `PolygonalPath.relInterior`. -/
theorem mem_relInterior_iff {m : ℕ} (δ : PolygonalPath m) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ δ.relInterior ↔ x ∈ δ.pointSet ∧ x ≠ δ.startPt ∧ x ≠ δ.endPt := by
  simp [relInterior]

/-- A polygonal path is **noncrossing** if its vertices are distinct and every pair of distinct
edges meets only at a common endpoint (`main.tex:104`). -/
def IsNoncrossing {m : ℕ} (δ : PolygonalPath m) : Prop :=
  Function.Injective δ.verts ∧
    ∀ i j : Fin m, i ≠ j →
      SegmentsNoncrossing (δ.verts i.castSucc) (δ.verts i.succ)
        (δ.verts j.castSucc) (δ.verts j.succ)

/-- Characterization of `PolygonalPath.IsNoncrossing`. -/
theorem isNoncrossing_iff {m : ℕ} (δ : PolygonalPath m) :
    δ.IsNoncrossing ↔
      Function.Injective δ.verts ∧
        ∀ i j : Fin m, i ≠ j →
          SegmentsNoncrossing (δ.verts i.castSucc) (δ.verts i.succ)
            (δ.verts j.castSucc) (δ.verts j.succ) := by rfl

/-- A polygonal path **covers** a finite point set `P` if every point of `P` lies at a vertex or
on an edge of the path (`main.tex:104`). -/
def Covers {m : ℕ} (δ : PolygonalPath m) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ δ.pointSet

/-- Characterization of `PolygonalPath.Covers`. -/
theorem covers_iff {m : ℕ} (δ : PolygonalPath m) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    δ.Covers P ↔ (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ δ.pointSet := by rfl

/-- A polygonal path is a **spanning path** for `P` if its vertex set equals `P`
(`main.tex:104`). -/
def IsSpanning {m : ℕ} (δ : PolygonalPath m) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Set.range δ.verts = (P : Set (EuclideanSpace ℝ (Fin 2)))

/-- Characterization of `PolygonalPath.IsSpanning`. -/
theorem isSpanning_iff {m : ℕ} (δ : PolygonalPath m) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    δ.IsSpanning P ↔ Set.range δ.verts = (P : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

/-- Cast a `PolygonalPath m₁` along an equality `h : m₁ = m₂`. -/
def cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (δ : PolygonalPath m₁) : PolygonalPath m₂ :=
  ⟨fun i ↦ δ.verts (Fin.cast (by omega) i)⟩

/-- Vertices of `δ.cast h`. -/
@[simp]
theorem cast_verts {m₁ m₂ : ℕ} (h : m₁ = m₂) (δ : PolygonalPath m₁) (i : Fin (m₂ + 1)) :
    (δ.cast h).verts i = δ.verts (Fin.cast (by omega) i) := by rfl

/-- Starting endpoint of `δ.cast h`. -/
@[simp]
theorem cast_startPt {m₁ m₂ : ℕ} (h : m₁ = m₂) (δ : PolygonalPath m₁) :
    (δ.cast h).startPt = δ.startPt := by subst h; rfl

/-- Ending endpoint of `δ.cast h`. -/
@[simp]
theorem cast_endPt {m₁ m₂ : ℕ} (h : m₁ = m₂) (δ : PolygonalPath m₁) :
    (δ.cast h).endPt = δ.endPt := by subst h; rfl

/-- Point set of `δ.cast h`. -/
@[simp]
theorem pointSet_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (δ : PolygonalPath m₁) :
    (δ.cast h).pointSet = δ.pointSet := by subst h; rfl

/-- Vertex range of `δ.cast h`. -/
@[simp]
theorem range_verts_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (δ : PolygonalPath m₁) :
    Set.range (δ.cast h).verts = Set.range δ.verts := by subst h; rfl

/-- `δ.cast h` preserves `IsNoncrossing`. -/
theorem IsNoncrossing.cast {m₁ m₂ : ℕ} (h : m₁ = m₂) {δ : PolygonalPath m₁}
    (hnc : δ.IsNoncrossing) : (δ.cast h).IsNoncrossing := by subst h; exact hnc

/-- Every spanning path for `P` is a covering path for `P`. -/
theorem IsSpanning.covers {m : ℕ} {δ : PolygonalPath m}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (h : δ.IsSpanning P) : δ.Covers P :=
  fun _ hp ↦ Or.inl (h ▸ hp)

/-- Reversing the vertex order of a polygonal path. -/
def reverse {m : ℕ} (δ : PolygonalPath m) : PolygonalPath m :=
  ⟨fun i ↦ δ.verts i.rev⟩

/-- Vertices of `δ.reverse`. -/
@[simp]
theorem reverse_verts {m : ℕ} (δ : PolygonalPath m) (i : Fin (m + 1)) :
    δ.reverse.verts i = δ.verts i.rev := by rfl

/-- Vertex range of `δ.reverse` equals that of `δ`. -/
@[simp]
theorem range_verts_reverse {m : ℕ} (δ : PolygonalPath m) :
    Set.range δ.reverse.verts = Set.range δ.verts := by
  ext x; simp only [Set.mem_range, reverse_verts]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i.rev, h⟩, fun ⟨i, h⟩ ↦ ⟨i.rev, by simpa using h⟩⟩

/-- Starting endpoint of `δ.reverse` is `δ.endPt`. -/
@[simp]
theorem reverse_startPt {m : ℕ} (δ : PolygonalPath m) : δ.reverse.startPt = δ.endPt := by
  simp [reverse, startPt, endPt]

/-- Ending endpoint of `δ.reverse` is `δ.startPt`. -/
@[simp]
theorem reverse_endPt {m : ℕ} (δ : PolygonalPath m) : δ.reverse.endPt = δ.startPt := by
  simp [reverse, startPt, endPt]

/-- Mapping a polygonal path by a function `f : ℝ² → ℝ²`. -/
def map {m : ℕ} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ : PolygonalPath m) : PolygonalPath m :=
  ⟨f ∘ δ.verts⟩

/-- Vertices of `δ.map f`. -/
@[simp]
theorem map_verts {m : ℕ} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ : PolygonalPath m) (i : Fin (m + 1)) : (δ.map f).verts i = f (δ.verts i) := by rfl

/-- Vertex range of `δ.map f`. -/
@[simp]
theorem range_verts_map {m : ℕ} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ : PolygonalPath m) : Set.range (δ.map f).verts = f '' Set.range δ.verts := by
  ext x; simp [map]

/-- Starting endpoint of `δ.map f`. -/
@[simp]
theorem map_startPt {m : ℕ} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ : PolygonalPath m) : (δ.map f).startPt = f δ.startPt := by rfl

/-- Ending endpoint of `δ.map f`. -/
@[simp]
theorem map_endPt {m : ℕ} (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (δ : PolygonalPath m) : (δ.map f).endPt = f δ.endPt := by rfl

/-- Point set of an affine image of a polygonal path. -/
theorem pointSet_map_affine {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (δ : PolygonalPath m) :
    (δ.map f).pointSet = f '' δ.pointSet := by
  ext x
  simp only [pointSet, map, edgeSet, Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_image,
    Function.comp_apply]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, hx⟩)
    · exact ⟨δ.verts i, Or.inl ⟨i, rfl⟩, rfl⟩
    · rw [← image_segment] at hx
      rcases hx with ⟨p, hp, rfl⟩
      exact ⟨p, Or.inr ⟨i, hp⟩, rfl⟩
  · rintro ⟨p, (⟨i, rfl⟩ | ⟨i, hp⟩), rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, by rw [← image_segment]; exact Set.mem_image_of_mem f hp⟩

/-- An injective affine map preserves `IsNoncrossing` for polygonal paths. -/
theorem IsNoncrossing.map_affine {m : ℕ} {δ : PolygonalPath m}
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hf : Function.Injective f) (h : δ.IsNoncrossing) : (δ.map f).IsNoncrossing :=
  ⟨hf.comp h.1, fun i j hij ↦ (h.2 i j hij).map_affine f hf⟩

/-- Reversing a polygonal path preserves its point set. -/
theorem pointSet_reverse {m : ℕ} (δ : PolygonalPath m) : δ.reverse.pointSet = δ.pointSet := by
  have h1 : ∀ k : Fin m, k.castSucc.rev = k.rev.succ := fun k ↦ Fin.ext (by simp; omega)
  have h2 : ∀ k : Fin m, k.succ.rev = k.rev.castSucc := fun k ↦ Fin.ext (by simp)
  ext x
  simp only [pointSet, reverse, edgeSet, Set.mem_union, Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, hx⟩)
    · exact Or.inl ⟨i.rev, rfl⟩
    · exact Or.inr ⟨i.rev, by rw [h1, h2, segment_symm] at hx; exact hx⟩
  · rintro (⟨i, rfl⟩ | ⟨i, hx⟩)
    · exact Or.inl ⟨i.rev, by simp⟩
    · refine Or.inr ⟨i.rev, ?_⟩
      rw [h1, h2, Fin.rev_rev, segment_symm]
      exact hx

/-- Reversing a polygonal path preserves `IsNoncrossing`. -/
theorem IsNoncrossing.reverse {m : ℕ} {δ : PolygonalPath m} (h : δ.IsNoncrossing) :
    δ.reverse.IsNoncrossing := by
  have h1 : ∀ k : Fin m, k.castSucc.rev = k.rev.succ := fun k ↦ Fin.ext (by simp; omega)
  have h2 : ∀ k : Fin m, k.succ.rev = k.rev.castSucc := fun k ↦ Fin.ext (by simp)
  refine ⟨h.1.comp Fin.rev_injective, fun i j hij ↦ ?_⟩
  simp only [PolygonalPath.reverse, h1, h2]
  exact (h.2 i.rev j.rev (fun heq ↦ hij (Fin.rev_injective heq))).swap_left.swap_right

/-- Concatenation `δ₁ ⊕ δ₂` of two polygonal paths when `δ₁.endPt = δ₂.startPt`
(`main.tex:163`). -/
def concat {m₁ m₂ : ℕ} (δ₁ : PolygonalPath m₁) (δ₂ : PolygonalPath m₂) :
    PolygonalPath (m₁ + m₂) where
  verts i :=
    if h : i.1 ≤ m₁ then δ₁.verts ⟨i.1, by omega⟩
    else δ₂.verts ⟨i.1 - m₁, by omega⟩

/-- Vertices in the left prefix of `δ₁.concat δ₂`. -/
theorem concat_verts_le {m₁ m₂ : ℕ} (δ₁ : PolygonalPath m₁) (δ₂ : PolygonalPath m₂)
    (i : Fin (m₁ + m₂ + 1)) (hi : i.1 ≤ m₁) :
    (δ₁.concat δ₂).verts i = δ₁.verts ⟨i.1, by omega⟩ := by
  simp [concat, hi]

/-- Vertices in the right suffix of `δ₁.concat δ₂`. -/
theorem concat_verts_ge {m₁ m₂ : ℕ} (δ₁ : PolygonalPath m₁) (δ₂ : PolygonalPath m₂)
    (hjoin : δ₁.endPt = δ₂.startPt) (i : Fin (m₁ + m₂ + 1)) (hi : m₁ ≤ i.1) :
    (δ₁.concat δ₂).verts i = δ₂.verts ⟨i.1 - m₁, by omega⟩ := by
  simp only [concat]
  split_ifs with h
  · have hEq : i.1 = m₁ := by omega
    have h1 : (⟨i.1, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ := Fin.ext (by simp [hEq])
    have h2 : (⟨i.1 - m₁, by omega⟩ : Fin (m₂ + 1)) = 0 := Fin.ext (by simp [hEq])
    rw [h1, h2]
    exact hjoin
  · rfl

/-- Starting endpoint of `δ₁.concat δ₂`. -/
@[simp]
theorem concat_startPt {m₁ m₂ : ℕ} (δ₁ : PolygonalPath m₁) (δ₂ : PolygonalPath m₂) :
    (δ₁.concat δ₂).startPt = δ₁.startPt := by
  simp [concat, startPt]

/-- Ending endpoint of `δ₁.concat δ₂` when `δ₁.endPt = δ₂.startPt`. -/
@[simp]
theorem concat_endPt {m₁ m₂ : ℕ} (δ₁ : PolygonalPath m₁) (δ₂ : PolygonalPath m₂)
    (hjoin : δ₁.endPt = δ₂.startPt) :
    (δ₁.concat δ₂).endPt = δ₂.endPt := by
  rw [endPt, concat_verts_ge δ₁ δ₂ hjoin (Fin.last (m₁ + m₂)) (by simp)]
  congr 1
  exact Fin.ext (by simp)

/-- Vertex range of `δ₁.concat δ₂` equals the union of vertex ranges when
`δ₁.endPt = δ₂.startPt`. -/
theorem range_verts_concat {m₁ m₂ : ℕ} (δ₁ : PolygonalPath m₁) (δ₂ : PolygonalPath m₂)
    (hjoin : δ₁.endPt = δ₂.startPt) :
    Set.range (δ₁.concat δ₂).verts = Set.range δ₁.verts ∪ Set.range δ₂.verts := by
  ext x
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 ≤ m₁
    · rw [concat_verts_le _ _ _ hi]; exact Or.inl ⟨_, rfl⟩
    · rw [concat_verts_ge _ _ hjoin _ (by omega)]; exact Or.inr ⟨_, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨i.1, by omega⟩, concat_verts_le _ _ _ (Nat.lt_succ_iff.mp i.2)⟩
    · refine ⟨⟨m₁ + i.1, by omega⟩, ?_⟩
      rw [concat_verts_ge _ _ hjoin _ (by simp)]
      congr 1; exact Fin.ext (by simp)

/-- Point set of `δ₁.concat δ₂` equals `δ₁.pointSet ∪ δ₂.pointSet` when `δ₁.endPt = δ₂.startPt`. -/
theorem pointSet_concat {m₁ m₂ : ℕ} (δ₁ : PolygonalPath m₁) (δ₂ : PolygonalPath m₂)
    (hjoin : δ₁.endPt = δ₂.startPt) :
    (δ₁.concat δ₂).pointSet = δ₁.pointSet ∪ δ₂.pointSet := by
  have he1 : ∀ (k : Fin (m₁ + m₂)) (hk : k.1 < m₁),
      (δ₁.concat δ₂).verts k.castSucc = δ₁.verts (⟨k.1, hk⟩ : Fin m₁).castSucc ∧
      (δ₁.concat δ₂).verts k.succ = δ₁.verts (⟨k.1, hk⟩ : Fin m₁).succ := fun k hk ↦
    ⟨concat_verts_le _ _ _ (by simp; omega), concat_verts_le _ _ _ (by simp; omega)⟩
  have he2 : ∀ (k : Fin (m₁ + m₂)) (hk : m₁ ≤ k.1),
      (δ₁.concat δ₂).verts k.castSucc = δ₂.verts (⟨k.1 - m₁, by omega⟩ : Fin m₂).castSucc ∧
      (δ₁.concat δ₂).verts k.succ = δ₂.verts (⟨k.1 - m₁, by omega⟩ : Fin m₂).succ := by
    intro k hk
    refine ⟨concat_verts_ge _ _ hjoin _ (by simp; omega), ?_⟩
    rw [concat_verts_ge _ _ hjoin _ (by simp; omega)]
    congr 1; exact Fin.ext (by simp; omega)
  ext x
  simp only [pointSet, edgeSet, Set.mem_union, Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, hx⟩)
    · by_cases hi : i.1 ≤ m₁
      · rw [concat_verts_le _ _ _ hi]; exact Or.inl (Or.inl ⟨_, rfl⟩)
      · rw [concat_verts_ge _ _ hjoin _ (by omega)]; exact Or.inr (Or.inl ⟨_, rfl⟩)
    · by_cases hi : i.1 < m₁
      · rw [(he1 i hi).1, (he1 i hi).2] at hx
        exact Or.inl (Or.inr ⟨⟨i.1, hi⟩, hx⟩)
      · rw [(he2 i (by omega)).1, (he2 i (by omega)).2] at hx
        exact Or.inr (Or.inr ⟨⟨i.1 - m₁, by omega⟩, hx⟩)
  · rintro ((⟨i, rfl⟩ | ⟨i, hx⟩) | (⟨i, rfl⟩ | ⟨i, hx⟩))
    · exact Or.inl ⟨⟨i.1, by omega⟩, concat_verts_le _ _ _ (Nat.lt_succ_iff.mp i.2)⟩
    · refine Or.inr ⟨⟨i.1, by omega⟩, ?_⟩
      rw [(he1 ⟨i.1, by omega⟩ i.2).1, (he1 ⟨i.1, by omega⟩ i.2).2]
      exact hx
    · refine Or.inl ⟨⟨m₁ + i.1, by omega⟩, ?_⟩
      rw [concat_verts_ge _ _ hjoin _ (by simp)]
      congr 1; exact Fin.ext (by simp)
    · refine Or.inr ⟨⟨m₁ + i.1, by omega⟩, ?_⟩
      rw [(he2 ⟨m₁ + i.1, by omega⟩ (by simp)).1, (he2 ⟨m₁ + i.1, by omega⟩ (by simp)).2]
      have hi : (⟨m₁ + i.1 - m₁, by omega⟩ : Fin m₂) = i := Fin.ext (by simp)
      rwa [hi]

/-- Concatenating two noncrossing paths whose point sets meet only at their shared join point
produces a noncrossing path. -/
theorem IsNoncrossing.concat {m₁ m₂ : ℕ} {δ₁ : PolygonalPath m₁} {δ₂ : PolygonalPath m₂}
    (h₁ : δ₁.IsNoncrossing) (h₂ : δ₂.IsNoncrossing) (hjoin : δ₁.endPt = δ₂.startPt)
    (hinter : δ₁.pointSet ∩ δ₂.pointSet ⊆ {δ₁.endPt}) :
    (δ₁.concat δ₂).IsNoncrossing := by
  have hcross : ∀ (a : Fin m₁) (b : Fin m₂),
      SegmentsNoncrossing (δ₁.verts a.castSucc) (δ₁.verts a.succ)
        (δ₂.verts b.castSucc) (δ₂.verts b.succ) := by
    intro a b x ⟨hx₁, hx₂⟩
    have hxe : x = δ₁.endPt :=
      Set.mem_singleton_iff.mp (hinter ⟨Or.inr (Set.mem_iUnion.mpr ⟨a, hx₁⟩),
        Or.inr (Set.mem_iUnion.mpr ⟨b, hx₂⟩)⟩)
    subst hxe
    have hleft : δ₁.endPt ∈ ({δ₁.verts a.castSucc, δ₁.verts a.succ} : Set _) := by
      by_cases hlast : a.1 + 1 = m₁
      · exact Or.inr (congrArg δ₁.verts (Fin.ext (by simp [Fin.val_last, hlast])))
      · exfalso
        have hne : a ≠ ⟨m₁ - 1, by omega⟩ := fun he ↦ by
          have := congrArg Fin.val he; dsimp only at this; omega
        have hrend : δ₁.endPt ∈ segment ℝ (δ₁.verts (⟨m₁ - 1, by omega⟩ : Fin m₁).castSucc)
            (δ₁.verts (⟨m₁ - 1, by omega⟩ : Fin m₁).succ) := by
          have hs : (⟨m₁ - 1, by omega⟩ : Fin m₁).succ = Fin.last m₁ :=
            Fin.ext (by simp [Fin.val_last]; omega)
          rw [hs]; exact right_mem_segment ℝ _ _
        rcases (h₁.2 a ⟨m₁ - 1, by omega⟩ hne ⟨hx₁, hrend⟩).1 with h0 | h0
        · have := congrArg Fin.val (h₁.1 h0); simp [Fin.val_last] at this; omega
        · have := congrArg Fin.val (h₁.1 h0); simp [Fin.val_last] at this; omega
    have hright : δ₁.endPt ∈ ({δ₂.verts b.castSucc, δ₂.verts b.succ} : Set _) := by
      rw [hjoin]
      by_cases hzero : b.1 = 0
      · exact Or.inl (congrArg δ₂.verts (Fin.ext (by simp [hzero])))
      · exfalso
        have hne : b ≠ ⟨0, by omega⟩ := fun he ↦ by
          have := congrArg Fin.val he; simp at this; omega
        have hlstart : δ₂.startPt ∈ segment ℝ (δ₂.verts (⟨0, by omega⟩ : Fin m₂).castSucc)
            (δ₂.verts (⟨0, by omega⟩ : Fin m₂).succ) := left_mem_segment ℝ _ _
        rcases (h₂.2 b ⟨0, by omega⟩ hne ⟨hjoin ▸ hx₂, hlstart⟩).1 with h0 | h0
        · have := congrArg Fin.val (h₂.1 h0); simp at this; omega
        · have := congrArg Fin.val (h₂.1 h0); simp at this
    exact ⟨hleft, hright⟩
  constructor
  · intro i j hij
    by_cases hi : i.1 < m₁ <;> by_cases hj : j.1 < m₁
    · rw [concat_verts_le _ _ _ (by omega), concat_verts_le _ _ _ (by omega)] at hij
      exact Fin.ext (by simpa using congrArg Fin.val (h₁.1 hij))
    · rw [concat_verts_le _ _ _ (by omega), concat_verts_ge _ _ hjoin _ (by omega)] at hij
      have hEq : δ₁.verts ⟨i.1, by omega⟩ = δ₁.verts (Fin.last m₁) :=
        Set.mem_singleton_iff.mp (hinter ⟨Or.inl ⟨_, rfl⟩, Or.inl ⟨_, hij.symm⟩⟩)
      have := congrArg Fin.val (h₁.1 hEq); simp [Fin.val_last] at this; omega
    · rw [concat_verts_ge _ _ hjoin _ (by omega), concat_verts_le _ _ _ (by omega)] at hij
      have hEq : δ₁.verts ⟨j.1, by omega⟩ = δ₁.verts (Fin.last m₁) :=
        Set.mem_singleton_iff.mp (hinter ⟨Or.inl ⟨_, rfl⟩, Or.inl ⟨_, hij⟩⟩)
      have := congrArg Fin.val (h₁.1 hEq); simp [Fin.val_last] at this; omega
    · rw [concat_verts_ge _ _ hjoin _ (by omega), concat_verts_ge _ _ hjoin _ (by omega)] at hij
      have := congrArg Fin.val (h₂.1 hij); dsimp only at this
      exact Fin.ext (by omega)
  · intro i j hij
    have he1 : ∀ (k : Fin (m₁ + m₂)) (hk : k.1 < m₁),
        (δ₁.concat δ₂).verts k.castSucc = δ₁.verts (⟨k.1, hk⟩ : Fin m₁).castSucc ∧
        (δ₁.concat δ₂).verts k.succ = δ₁.verts (⟨k.1, hk⟩ : Fin m₁).succ := fun k hk ↦
      ⟨concat_verts_le _ _ _ (by simp; omega), concat_verts_le _ _ _ (by simp; omega)⟩
    have he2 : ∀ (k : Fin (m₁ + m₂)) (hk : m₁ ≤ k.1),
        (δ₁.concat δ₂).verts k.castSucc = δ₂.verts (⟨k.1 - m₁, by omega⟩ : Fin m₂).castSucc ∧
        (δ₁.concat δ₂).verts k.succ = δ₂.verts (⟨k.1 - m₁, by omega⟩ : Fin m₂).succ := by
      intro k hk
      refine ⟨concat_verts_ge _ _ hjoin _ (by simp; omega), ?_⟩
      rw [concat_verts_ge _ _ hjoin _ (by simp; omega)]
      congr 1; exact Fin.ext (by simp; omega)
    by_cases hi : i.1 < m₁ <;> by_cases hj : j.1 < m₁
    · rw [(he1 i hi).1, (he1 i hi).2, (he1 j hj).1, (he1 j hj).2]
      exact h₁.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · rw [(he1 i hi).1, (he1 i hi).2, (he2 j (by omega)).1, (he2 j (by omega)).2]
      exact hcross ⟨i.1, hi⟩ ⟨j.1 - m₁, by omega⟩
    · rw [(he2 i (by omega)).1, (he2 i (by omega)).2, (he1 j hj).1, (he1 j hj).2]
      exact (hcross ⟨j.1, hj⟩ ⟨i.1 - m₁, by omega⟩).symm
    · rw [(he2 i (by omega)).1, (he2 i (by omega)).2, (he2 j (by omega)).1, (he2 j (by omega)).2]
      exact h₂.2 ⟨i.1 - m₁, by omega⟩ ⟨j.1 - m₁, by omega⟩ (fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; exact hij (Fin.ext (by omega)))

/-- Single-edge polygonal path from `p` to `q`. -/
def edgePath (p q : EuclideanSpace ℝ (Fin 2)) : PolygonalPath 1 :=
  ⟨![p, q]⟩

/-- Starting endpoint of `edgePath p q`. -/
@[simp]
theorem edgePath_startPt (p q : EuclideanSpace ℝ (Fin 2)) : (edgePath p q).startPt = p := by rfl

/-- Ending endpoint of `edgePath p q`. -/
@[simp]
theorem edgePath_endPt (p q : EuclideanSpace ℝ (Fin 2)) : (edgePath p q).endPt = q := by rfl

/-- Vertex range of `edgePath p q` is `{p, q}`. -/
@[simp]
theorem range_verts_edgePath (p q : EuclideanSpace ℝ (Fin 2)) :
    Set.range (edgePath p q).verts = {p, q} := by
  ext x
  simp only [edgePath, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Point set of `edgePath p q` is `segment ℝ p q`. -/
theorem pointSet_edgePath (p q : EuclideanSpace ℝ (Fin 2)) :
    (edgePath p q).pointSet = segment ℝ p q := by
  ext x
  simp only [pointSet, edgePath, edgeSet, Set.mem_union, Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, hx⟩)
    · fin_cases i
      · exact left_mem_segment ℝ p q
      · exact right_mem_segment ℝ p q
    · fin_cases i; exact hx
  · intro hx; exact Or.inr ⟨0, hx⟩

/-- `edgePath p q` is noncrossing iff `p ≠ q`. -/
theorem isNoncrossing_edgePath_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    (edgePath p q).IsNoncrossing ↔ p ≠ q := by
  constructor
  · intro h hpq; exact (by decide : (0 : Fin 2) ≠ 1) (h.1 hpq)
  · intro hpq
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hpq hij).elim
    · exact (hpq hij.symm).elim
    · rfl

/-- Zero-edge polygonal path consisting of a single vertex `p`. -/
def singletonPath (p : EuclideanSpace ℝ (Fin 2)) : PolygonalPath 0 :=
  ⟨fun _ ↦ p⟩

/-- `singletonPath p` is noncrossing. -/
theorem isNoncrossing_singletonPath (p : EuclideanSpace ℝ (Fin 2)) :
    (singletonPath p).IsNoncrossing :=
  ⟨fun i j _ ↦ Fin.ext (by omega), fun i ↦ i.elim0⟩

/-- Point set of `singletonPath p` is `{p}`. -/
@[simp]
theorem pointSet_singletonPath (p : EuclideanSpace ℝ (Fin 2)) :
    (singletonPath p).pointSet = {p} := by
  ext x; simp [pointSet, singletonPath]

/-- Starting endpoint of `singletonPath p`. -/
@[simp]
theorem singletonPath_startPt (p : EuclideanSpace ℝ (Fin 2)) :
    (singletonPath p).startPt = p := by rfl

/-- Ending endpoint of `singletonPath p`. -/
@[simp]
theorem singletonPath_endPt (p : EuclideanSpace ℝ (Fin 2)) :
    (singletonPath p).endPt = p := by rfl

/-- Prefix path obtained by dropping the last edge of `δ : PolygonalPath (m + 1)`. -/
def init {m : ℕ} (δ : PolygonalPath (m + 1)) : PolygonalPath m :=
  ⟨fun i ↦ δ.verts i.castSucc⟩

/-- Vertices of `δ.init`. -/
@[simp]
theorem init_verts {m : ℕ} (δ : PolygonalPath (m + 1)) (i : Fin (m + 1)) :
    δ.init.verts i = δ.verts i.castSucc := by rfl

/-- Starting endpoint of `δ.init`. -/
@[simp]
theorem init_startPt {m : ℕ} (δ : PolygonalPath (m + 1)) : δ.init.startPt = δ.startPt := by rfl

/-- Ending endpoint of `δ.init` is the penultimate vertex of `δ`. -/
@[simp]
theorem init_endPt {m : ℕ} (δ : PolygonalPath (m + 1)) :
    δ.init.endPt = δ.verts (Fin.last m).castSucc := by rfl

/-- Vertex range of `δ.init` is a subset of the vertex range of `δ`. -/
theorem range_verts_init_subset {m : ℕ} (δ : PolygonalPath (m + 1)) :
    Set.range δ.init.verts ⊆ Set.range δ.verts := by
  rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩

/-- `δ.pointSet` equals `δ.init.pointSet ∪ segment ℝ δ.init.endPt δ.endPt`. -/
theorem pointSet_init_union_last {m : ℕ} (δ : PolygonalPath (m + 1)) :
    δ.pointSet = δ.init.pointSet ∪ segment ℝ δ.init.endPt δ.endPt := by
  ext x
  simp only [pointSet, edgeSet, init, endPt, Set.mem_union, Set.mem_range,
    Set.mem_iUnion]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, hx⟩)
    · refine Fin.lastCases ?_ (fun j ↦ Or.inl (Or.inl ⟨j, rfl⟩)) i
      exact Or.inr (right_mem_segment ℝ _ _)
    · revert hx
      refine Fin.lastCases (fun hx ↦ Or.inr hx) (fun j hx ↦ Or.inl (Or.inr ⟨j, hx⟩)) i
  · rintro ((⟨j, rfl⟩ | ⟨j, hx⟩) | hx)
    · exact Or.inl ⟨j.castSucc, rfl⟩
    · exact Or.inr ⟨j.castSucc, hx⟩
    · exact Or.inr ⟨Fin.last m, hx⟩

/-- Dropping the last edge preserves `IsNoncrossing`. -/
theorem IsNoncrossing.init {m : ℕ} {δ : PolygonalPath (m + 1)} (h : δ.IsNoncrossing) :
    δ.init.IsNoncrossing :=
  ⟨fun _ _ hij ↦ Fin.castSucc_injective _ (h.1 hij),
    fun i j hij ↦ h.2 i.castSucc j.castSucc (fun hEq ↦ hij (Fin.castSucc_injective _ hEq))⟩

/-- Subdividing the last edge of a polygonal path at its midpoint produces a path with `m + 2`
edges via `δ.init.concat ((edgePath u mid).concat (edgePath mid v))`. -/
noncomputable def subdivideLast {m : ℕ} (δ : PolygonalPath (m + 1)) : PolygonalPath (m + 2) :=
  let u := δ.verts (Fin.last m).castSucc
  let v := δ.verts (Fin.last (m + 1))
  let mid := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  δ.init.concat ((edgePath u mid).concat (edgePath mid v))

/-- Starting endpoint of `δ.subdivideLast`. -/
@[simp]
theorem subdivideLast_startPt {m : ℕ} (δ : PolygonalPath (m + 1)) :
    δ.subdivideLast.startPt = δ.startPt := by
  dsimp only [subdivideLast]
  rw [concat_startPt]; rfl

/-- Ending endpoint of `δ.subdivideLast`. -/
@[simp]
theorem subdivideLast_endPt {m : ℕ} (δ : PolygonalPath (m + 1)) :
    δ.subdivideLast.endPt = δ.endPt := by
  let u := δ.verts (Fin.last m).castSucc
  let v := δ.verts (Fin.last (m + 1))
  let mid := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  change (δ.init.concat ((edgePath u mid).concat (edgePath mid v))).endPt = δ.endPt
  rw [concat_endPt δ.init ((edgePath u mid).concat (edgePath mid v)) (by simp [init, endPt, u]),
    concat_endPt (edgePath u mid) (edgePath mid v) rfl, edgePath_endPt, endPt]

private lemma segment_midpoint_union (u v : EuclideanSpace ℝ (Fin 2)) :
    let mid := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    segment ℝ u mid ∪ segment ℝ mid v = segment ℝ u v := by
  intro mid
  have hmid_seg : mid ∈ segment ℝ u v :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  ext x; simp only [Set.mem_union]
  constructor
  · rintro (hx | hx)
    · exact (convex_segment u v).segment_subset (left_mem_segment ℝ u v) hmid_seg hx
    · exact (convex_segment u v).segment_subset hmid_seg (right_mem_segment ℝ u v) hx
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    by_cases hle : b ≤ 1 / 2
    · refine Or.inl ⟨1 - 2 * b, 2 * b, by linarith, by linarith, by ring, ?_⟩
      dsimp only [mid]; rw [show a = 1 - b by linarith]; module
    · refine Or.inr ⟨2 * a, 1 - 2 * a, by linarith, by linarith, by ring, ?_⟩
      dsimp only [mid]; rw [show b = 1 - a by linarith]; module

/-- Point set of `δ.subdivideLast` equals `δ.pointSet`. -/
theorem pointSet_subdivideLast {m : ℕ} (δ : PolygonalPath (m + 1)) :
    δ.subdivideLast.pointSet = δ.pointSet := by
  let u := δ.verts (Fin.last m).castSucc
  let v := δ.verts (Fin.last (m + 1))
  let mid := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  change (δ.init.concat ((edgePath u mid).concat (edgePath mid v))).pointSet = δ.pointSet
  rw [pointSet_concat δ.init ((edgePath u mid).concat (edgePath mid v)) (by simp [init, endPt, u]),
    pointSet_concat (edgePath u mid) (edgePath mid v) rfl, pointSet_edgePath, pointSet_edgePath,
    segment_midpoint_union u v]
  ext x
  simp only [pointSet, init, edgeSet, Set.mem_union, Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨i, hx⟩) | hx)
    · exact Or.inl ⟨i.castSucc, rfl⟩
    · exact Or.inr ⟨i.castSucc, hx⟩
    · exact Or.inr ⟨Fin.last m, hx⟩
  · rintro (⟨i, rfl⟩ | ⟨i, hx⟩)
    · refine Fin.lastCases ?_ (fun j ↦ Or.inl (Or.inl ⟨j, rfl⟩)) i
      exact Or.inr (right_mem_segment ℝ u v)
    · refine Fin.lastCases ?_ (fun j hj ↦ Or.inl (Or.inr ⟨j, hj⟩)) i hx
      intro hlast; exact Or.inr hlast

/-- `δ.subdivideLast` preserves `IsNoncrossing`. -/
theorem IsNoncrossing.subdivideLast {m : ℕ} {δ : PolygonalPath (m + 1)}
    (h : δ.IsNoncrossing) : δ.subdivideLast.IsNoncrossing := by
  let u := δ.verts (Fin.last m).castSucc
  let v := δ.verts (Fin.last (m + 1))
  let mid := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  have huv : u ≠ v := fun heq ↦ by
    have := congrArg Fin.val (h.1 heq); simp at this
  have hmid_ne_u : mid ≠ u := fun heq ↦ huv <| by
    have hsub : (1 / 2 : ℝ) • (v - u) = 0 := by
      calc (1 / 2 : ℝ) • (v - u) = mid - u := by dsimp only [mid]; module
        _ = 0 := sub_eq_zero.mpr heq
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by norm_num))).symm
  have hmid_ne_v : mid ≠ v := fun heq ↦ huv <| by
    have hsub : (1 / 2 : ℝ) • (u - v) = 0 := by
      calc (1 / 2 : ℝ) • (u - v) = mid - v := by dsimp only [mid]; module
        _ = 0 := sub_eq_zero.mpr heq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  have hmid_inter : segment ℝ u mid ∩ segment ℝ mid v = {mid} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a₁, b₁, _, hb₁, hab₁, rfl⟩, ⟨a₂, b₂, _, hb₂, hab₂, hp₂⟩⟩
      have hvec : (1 / 2 * b₁ - 1 / 2 * (1 + b₂)) • (v - u) = 0 := by
        have h1 : a₁ • u + b₁ • mid - u = (1 / 2 * b₁) • (v - u) := by
          dsimp only [mid]; rw [show a₁ = 1 - b₁ by linarith]; module
        have h2 : a₂ • mid + b₂ • v - u = (1 / 2 * (1 + b₂)) • (v - u) := by
          dsimp only [mid]; rw [show a₂ = 1 - b₂ by linarith]; module
        have hdiff : (a₁ • u + b₁ • mid - u) - (a₂ • mid + b₂ • v - u) = 0 := by
          rw [hp₂, sub_self]
        rwa [h1, h2, ← sub_smul] at hdiff
      have hscal : 1 / 2 * b₁ - 1 / 2 * (1 + b₂) = 0 :=
        (smul_eq_zero.mp hvec).resolve_right (sub_ne_zero.mpr huv.symm)
      have hb₁1 : b₁ = 1 := by linarith
      rw [show a₁ = 0 by linarith, hb₁1, zero_smul, one_smul, zero_add]
    · intro hp; rw [hp]; exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  have hsplit_nc : ((edgePath u mid).concat (edgePath mid v)).IsNoncrossing := by
    refine IsNoncrossing.concat (isNoncrossing_edgePath_iff.mpr hmid_ne_u.symm)
      (isNoncrossing_edgePath_iff.mpr hmid_ne_v) rfl ?_
    rw [pointSet_edgePath, pointSet_edgePath, hmid_inter, edgePath_endPt]
  have hinit_nc : δ.init.IsNoncrossing :=
    ⟨h.1.comp (Fin.castSucc_injective _), fun i j hij ↦
      h.2 i.castSucc j.castSucc (fun heq ↦ hij (Fin.castSucc_injective _ heq))⟩
  have hsplit_pts : ((edgePath u mid).concat (edgePath mid v)).pointSet = segment ℝ u v := by
    rw [pointSet_concat (edgePath u mid) (edgePath mid v) rfl, pointSet_edgePath,
      pointSet_edgePath, segment_midpoint_union u v]
  refine IsNoncrossing.concat hinit_nc hsplit_nc (by simp) ?_
  rw [hsplit_pts]
  intro x ⟨hx_init, hx_seg⟩
  change x = u
  simp only [pointSet, edgeSet, init_verts, Set.mem_union, Set.mem_range, Set.mem_iUnion] at hx_init
  rcases hx_init with ⟨i, rfl⟩ | ⟨i, hxi⟩
  · by_cases him : i = Fin.last m
    · rw [him]
    · have hi_lt : i.1 < m :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun he ↦ him (Fin.ext he))
      let e : Fin (m + 1) := ⟨i.1, by omega⟩
      have he_ne : e ≠ Fin.last m := fun he ↦ by
        have := congrArg Fin.val he; simp [e] at this; omega
      have hx_e : δ.verts i.castSucc ∈ segment ℝ (δ.verts e.castSucc) (δ.verts e.succ) :=
        left_mem_segment ℝ _ _
      rcases (h.2 e (Fin.last m) he_ne ⟨hx_e, hx_seg⟩).2 with h0 | h1
      · exact h0
      · exfalso; have := congrArg Fin.val (h.1 h1); simp at this; omega
  · have hi_ne : i.castSucc ≠ Fin.last m := Fin.castSucc_lt_last i |>.ne
    rcases (h.2 i.castSucc (Fin.last m) hi_ne ⟨hxi, hx_seg⟩).2 with h0 | h1
    · exact h0
    · exfalso
      rcases (h.2 i.castSucc (Fin.last m) hi_ne ⟨hxi, hx_seg⟩).1 with h2 | h2
      · have := congrArg Fin.val (h.1 (h2.symm.trans h1)); simp at this; omega
      · have := congrArg Fin.val (h.1 (h2.symm.trans h1)); simp at this; omega

/-- Subdividing the first edge of a polygonal path at its midpoint produces a path with `m + 2`
edges preserving the last edge when `1 ≤ m`. -/
noncomputable def subdivideFirst {m : ℕ} (δ : PolygonalPath (m + 1)) : PolygonalPath (m + 2) :=
  δ.reverse.subdivideLast.reverse

/-- Starting endpoint of `δ.subdivideFirst`. -/
@[simp]
theorem subdivideFirst_startPt {m : ℕ} (δ : PolygonalPath (m + 1)) :
    δ.subdivideFirst.startPt = δ.startPt := by
  simp [subdivideFirst]

/-- Ending endpoint of `δ.subdivideFirst`. -/
@[simp]
theorem subdivideFirst_endPt {m : ℕ} (δ : PolygonalPath (m + 1)) :
    δ.subdivideFirst.endPt = δ.endPt := by
  simp [subdivideFirst]

/-- Point set of `δ.subdivideFirst` equals `δ.pointSet`. -/
theorem pointSet_subdivideFirst {m : ℕ} (δ : PolygonalPath (m + 1)) :
    δ.subdivideFirst.pointSet = δ.pointSet := by
  rw [subdivideFirst, pointSet_reverse, pointSet_subdivideLast, pointSet_reverse]

/-- `δ.subdivideFirst` preserves `IsNoncrossing`. -/
theorem IsNoncrossing.subdivideFirst {m : ℕ} {δ : PolygonalPath (m + 1)}
    (h : δ.IsNoncrossing) : δ.subdivideFirst.IsNoncrossing :=
  h.reverse.subdivideLast.reverse

/-- Any noncrossing polygonal path with `1 ≤ m₁ ≤ m₂` edges can be subdivided to a noncrossing
polygonal path with `m₂` edges, the same endpoints, and the same point set. -/
theorem exists_subdivide_eq {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂)
    (δ : PolygonalPath m₁) (hnc : δ.IsNoncrossing) :
    ∃ δ' : PolygonalPath m₂, δ'.IsNoncrossing ∧ δ'.startPt = δ.startPt ∧
      δ'.endPt = δ.endPt ∧ δ'.pointSet = δ.pointSet := by
  induction hle with
  | refl => exact ⟨δ, hnc, rfl, rfl, rfl⟩
  | @step k hk ih =>
    obtain ⟨δk, hnc_k, hs_k, he_k, hp_k⟩ := ih
    have hk_ne : k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by omega) hk)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    exact ⟨δk.subdivideFirst, hnc_k.subdivideFirst, by simpa using hs_k, by simpa using he_k,
      by rw [pointSet_subdivideFirst, hp_k]⟩

end PolygonalPath

/-- The **covering path number** $\pi(n)$: the minimum number `k` such that every planar set of
`n` points can be covered by a noncrossing polygonal path with at most `k` edges
(`main.tex:71, 110`). -/
noncomputable def coveringPathNumber (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
    ∃ m ≤ k, ∃ δ : PolygonalPath m, δ.IsNoncrossing ∧ δ.Covers P}

/-- Upper-bound introduction rule for `coveringPathNumber`. -/
theorem coveringPathNumber_le_of_forall {n k : ℕ}
    (h : ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
      ∃ m ≤ k, ∃ δ : PolygonalPath m, δ.IsNoncrossing ∧ δ.Covers P) :
    coveringPathNumber n ≤ k :=
  Nat.sInf_le h

/-- A simple polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) m` **covers** a point set `P`
as a noncrossing covering cycle (`main.tex:137, 330-334`) if every point of `P` lies on its
boundary. -/
def IsCoveringCycle {m : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  poly.IsSimple ℝ ∧ (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ poly.boundary ℝ

/-- Characterization of `IsCoveringCycle`. -/
theorem isCoveringCycle_iff {m : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) m)
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCoveringCycle poly P ↔
      poly.IsSimple ℝ ∧ (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ poly.boundary ℝ := by rfl

end CoveringPaths

end Papers.arxiv_2303_04350
