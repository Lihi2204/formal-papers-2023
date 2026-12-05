module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.Reflection

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Planar Extreme-Polygon Extraction and Cyclic-Interval Jumping

Formalization of the 2D rotation helpers, convex-hull extreme-polygon extraction (`V` strictly
positively convex with `V.hull ℝ = convexHull ℝ A`), and the cyclic-interval jumping lemma
(`exists_supporting_line_split_of_not_all_mem`) from Shiu-Yuen Cheng and Zhongzi Wang,
*Distributions of points on non-extensible closed curves in $\mathbb{R}^3$ realizing maximum
energies* (`arXiv:2306.10488`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».rot90`, `Papers.«arxiv-2306.10488».rot90_norm`,
  `Papers.«arxiv-2306.10488».inner_rot90`, `Papers.«arxiv-2306.10488».areaForm_rot90`,
  `Papers.«arxiv-2306.10488».convex_sublevel_inner`.
* `Papers.«arxiv-2306.10488».exists_strictlyPosConvex_extremePolygon`,
  `Papers.«arxiv-2306.10488».exists_strictlyPosConvex_extremePolygon_of_polygon`.
* `Papers.«arxiv-2306.10488».exists_supporting_line_split_of_not_all_mem`.

## Source correspondence

* Section 3 (`Cheng-Wang_4.tex`, lines 366–409, 448–502): planar convex hull boundary polygon,
  consecutive boundary ordering, and the separating supporting-line argument behind Proposition
  `\label{convex2}` Parts (i)–(iii).

-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Planar Rotation and Half-Space Convexity Helpers -/

section PlanarHelpers

/-- Counterclockwise `90`-degree rotation `(x, y) ↦ (-y, x)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-(v 1)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 + v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 1

/-- Definitional unfolding of `rot90`. -/
theorem rot90_def (v : EuclideanSpace ℝ (Fin 2)) :
    rot90 v =
      (-(v 1)) • EuclideanSpace.basisFun (Fin 2) ℝ 0 + v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 1 :=
  by rfl

/-- `rot90` preserves Euclidean norm. -/
theorem rot90_norm (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [rot90_def, EuclideanSpace.basisFun_apply]
  ring

/-- Inner product with `rot90 v` equals the standard plane area form `areaForm v x`. -/
theorem inner_rot90 (x v : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, rot90 v⟫ = EuclideanGeometry.stdPlaneOrientation.areaForm v x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  simp [rot90_def, EuclideanSpace.basisFun_apply]
  ring

/-- `areaForm v (rot90 v) = ‖v‖ ^ 2`. -/
theorem areaForm_rot90 (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm v (rot90 v) = ‖v‖ ^ 2 := by
  rw [← inner_rot90, real_inner_self_eq_norm_sq, rot90_norm]

/-- Every closed affine half-space `{x | ⟪x - p₀, w⟫ ≤ 0}` is convex. -/
theorem convex_sublevel_inner {d : ℕ} (p₀ w : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ⟪x - p₀, w⟫ ≤ 0} := by
  intro x hx y hy a b ha hb hab
  change ⟪a • x + b • y - p₀, w⟫ ≤ 0
  have hsub : a • x + b • y - p₀ = a • (x - p₀) + b • (y - p₀) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  rw [hsub, inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
    starRingEnd_apply, star_trivial]
  nlinarith [show ⟪x - p₀, w⟫ ≤ 0 from hx, show ⟪y - p₀, w⟫ ≤ 0 from hy]

end PlanarHelpers

/-! ### Section 2: Extreme Polygon Extraction -/

section ExtremePolygon

private lemma areaForm_cramer (a b z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm a b • z =
      EuclideanGeometry.stdPlaneOrientation.areaForm z b • a +
        EuclideanGeometry.stdPlaneOrientation.areaForm a z • b := by
  ext j; fin_cases j <;> simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply] <;> ring

private lemma areaForm_sub_sub_eq (O u v w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm (v - u) (w - u) =
      EuclideanGeometry.stdPlaneOrientation.areaForm (u - O) (v - O) -
        (EuclideanGeometry.stdPlaneOrientation.areaForm (w - O) (v - O) +
          EuclideanGeometry.stdPlaneOrientation.areaForm (u - O) (w - O)) := by
  simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]; ring

private noncomputable def toComplex2 (v : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨v 0, v 1⟩

private lemma toComplex2_ne_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    toComplex2 v ≠ 0 ↔ v ≠ 0 := by
  constructor <;> intro h h0
  · apply h; exact Complex.ext (by simp [toComplex2, h0]) (by simp [toComplex2, h0])
  · apply h; ext j; fin_cases j
    · simpa [toComplex2] using congrArg Complex.re h0
    · simpa [toComplex2] using congrArg Complex.im h0

private lemma areaForm_eq_norm_mul_sin_arg_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm u v =
      ‖toComplex2 u‖ * ‖toComplex2 v‖ *
        Real.sin (Complex.arg (toComplex2 v) - Complex.arg (toComplex2 u)) := by
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, Real.sin_sub]
  have hu0 : u 0 = ‖toComplex2 u‖ * Real.cos (Complex.arg (toComplex2 u)) :=
    (Complex.norm_mul_cos_arg (toComplex2 u)).symm
  have hu1 : u 1 = ‖toComplex2 u‖ * Real.sin (Complex.arg (toComplex2 u)) :=
    (Complex.norm_mul_sin_arg (toComplex2 u)).symm
  have hv0 : v 0 = ‖toComplex2 v‖ * Real.cos (Complex.arg (toComplex2 v)) :=
    (Complex.norm_mul_cos_arg (toComplex2 v)).symm
  have hv1 : v 1 = ‖toComplex2 v‖ * Real.sin (Complex.arg (toComplex2 v)) :=
    (Complex.norm_mul_sin_arg (toComplex2 v)).symm
  rw [hu0, hu1, hv0, hv1]; ring

private lemma not_mem_extremePoints_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {K : Set E} {x : E} (hx : x ∈ interior K) :
    x ∉ K.extremePoints ℝ := by
  intro hex
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let v : E := (r / (2 * ‖u‖)) • u
  have hv_norm : ‖v‖ = r / 2 := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hu)))]
    field_simp [norm_ne_zero_iff.mpr hu]
  have h1 : x + v ∈ K := interior_subset (hr_sub (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith))
  have h2 : x - v ∈ K := interior_subset (hr_sub (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]; linarith))
  have hmid : x ∈ openSegment ℝ (x + v) (x - v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have heq : x + v = x := (mem_extremePoints.mp hex).2 _ h1 _ h2 hmid |>.1
  have hv0 : v = 0 := add_left_cancel (heq.trans (add_zero x).symm)
  rw [hv0, norm_zero] at hv_norm
  linarith

private lemma extreme_cramer_eq {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K)
    {O a b w : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ K) (ha : a ∈ K) (hb : b ∈ K.extremePoints ℝ)
    (hw : w ∈ K) {D c₁ c₂ : ℝ} (hD : 0 < D) (hc1 : c₁ ≤ 0) (hsum : D ≤ c₁ + c₂)
    (heq : D • (w - O) = c₁ • (a - O) + c₂ • (b - O)) : w = b := by
  have hc2_ge : D ≤ c₂ := by linarith
  have hc2_pos : 0 < c₂ := lt_of_lt_of_le hD hc2_ge
  rcases eq_or_lt_of_le hc2_ge with rfl | hc2_gt
  · have hc1_0 : c₁ = 0 := by linarith
    rw [hc1_0, zero_smul, zero_add] at heq
    exact sub_left_inj.mp (smul_right_injective _ hD.ne' heq)
  · let r := c₂ - D
    have hr_pos : 0 < r := sub_pos.mpr hc2_gt
    let x := ((-c₁) / r) • a + ((c₂ + c₁ - D) / r) • O
    have hx_mem : x ∈ K := hK ha hO (div_nonneg (by linarith) hr_pos.le)
      (div_nonneg (by linarith) hr_pos.le)
      (by rw [← add_div]; dsimp only [r]; field_simp [hr_pos.ne']; ring)
    have hseg : b ∈ openSegment ℝ w x := by
      refine ⟨D / c₂, r / c₂, div_pos hD hc2_pos, div_pos hr_pos hc2_pos,
        by rw [← add_div]; dsimp only [r]; field_simp [hc2_pos.ne']; ring, ?_⟩
      have hlin : c₂ • b = D • w + (-c₁) • a + (c₂ + c₁ - D) • O := by
        have : D • w - D • O = c₁ • a - c₁ • O + (c₂ • b - c₂ • O) := by
          simpa [smul_sub] using heq
        linear_combination (norm := module) -this
      have hrx : r • x = (-c₁) • a + (c₂ + c₁ - D) • O := by
        dsimp only [x]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hr_pos.ne',
          mul_div_cancel₀ _ hr_pos.ne']
      apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) hc2_pos.ne'
      change c₂ • ((D / c₂) • w + (r / c₂) • x) = c₂ • b
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc2_pos.ne',
        mul_div_cancel₀ _ hc2_pos.ne', hrx, hlin, add_assoc]
    exact ((mem_extremePoints.mp hb).2 _ hw _ hx_mem hseg).1

private lemma card_extremePoints_ge_three {E_fin : Finset (EuclideanSpace ℝ (Fin 2))}
    {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ interior (convexHull ℝ (E_fin : Set (EuclideanSpace ℝ (Fin 2))))) :
    3 ≤ E_fin.card := by
  by_contra hlt
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior O hO
  have hball : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 →
      O + (r / 2) • w ∈ convexHull ℝ (E_fin : Set (EuclideanSpace ℝ (Fin 2))) := fun w hw ↦
    interior_subset (hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr_pos), hw, mul_one]; linarith))
  rcases Nat.le_succ_iff.mp (show E_fin.card ≤ 2 by omega) with hle1 | hcard2
  · have hsub : (E_fin : Set (EuclideanSpace ℝ (Fin 2))).Subsingleton := fun a ha b hb ↦
      Finset.card_le_one.mp hle1 a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb)
    have hconv_sub : convexHull ℝ (E_fin : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (E_fin : Set (EuclideanSpace ℝ (Fin 2))) :=
      convexHull_min Subset.rfl fun x hx y hy a b _ _ hab ↦ by
        rw [hsub hy hx, ← add_smul, hab, one_smul]; exact hx
    have heq : O + (r / 2) • EuclideanSpace.basisFun (Fin 2) ℝ 0 = O :=
      hsub (hconv_sub (hball _ ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0)))
        (hconv_sub (interior_subset hO))
    have h0 := congrArg norm (add_left_cancel (heq.trans (add_zero O).symm))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos),
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, mul_one, norm_zero] at h0
    linarith
  · obtain ⟨p, q, hpq, hEq⟩ := Finset.card_eq_two.mp hcard2
    let v := q - p
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hK_le : ∀ x ∈ convexHull ℝ (E_fin : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪x - p, rot90 v⟫ ≤ 0 := by
      refine convexHull_min (t := {x | ⟪x - p, rot90 v⟫ ≤ 0}) ?_ (convex_sublevel_inner p (rot90 v))
      intro x hx
      rw [Finset.mem_coe, hEq, Finset.mem_insert, Finset.mem_singleton] at hx
      change ⟪x - p, rot90 v⟫ ≤ 0
      rw [inner_rot90]
      rcases hx with rfl | rfl <;>
        simp [v, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
      ring_nf; exact le_rfl
    have hK_ge : ∀ x ∈ convexHull ℝ (E_fin : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪x - p, -rot90 v⟫ ≤ 0 := by
      refine convexHull_min (t := {x | ⟪x - p, -rot90 v⟫ ≤ 0}) ?_
        (convex_sublevel_inner p (-rot90 v))
      intro x hx
      rw [Finset.mem_coe, hEq, Finset.mem_insert, Finset.mem_singleton] at hx
      change ⟪x - p, -rot90 v⟫ ≤ 0
      rw [inner_neg_right, inner_rot90]
      rcases hx with rfl | rfl <;>
        simp [v, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
      ring_nf; exact le_rfl
    have hO_eq : ⟪O - p, rot90 v⟫ = 0 :=
      le_antisymm (hK_le O (interior_subset hO))
        (by have := hK_ge O (interior_subset hO); rw [inner_neg_right] at this; linarith)
    let w := ‖v‖⁻¹ • rot90 v
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne)),
        rot90_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hstep := hK_le (O + (r / 2) • w) (hball w hw_norm)
    rw [show O + (r / 2) • w - p = (O - p) + (r / 2) • w by abel, inner_add_left, hO_eq, zero_add,
      inner_smul_left, starRingEnd_apply, star_trivial, inner_rot90, map_smul, smul_eq_mul,
      areaForm_rot90, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hv_ne)] at hstep
    linarith [mul_pos (half_pos hr_pos) (norm_pos_iff.mpr hv_ne)]

private lemma sin_neg_of_Ioo_neg_pi_zero {x : ℝ} (h1 : -Real.pi < x) (h2 : x < 0) :
    Real.sin x < 0 := by
  have h := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -x) (by linarith : -x < Real.pi)
  rw [Real.sin_neg] at h; linarith

private lemma sin_neg_of_Ioo_pi_two_pi {x : ℝ} (h1 : Real.pi < x) (h2 : x < 2 * Real.pi) :
    Real.sin x < 0 := by
  have h := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < x - Real.pi)
    (by linarith : x - Real.pi < Real.pi)
  rw [Real.sin_sub_pi] at h; linarith

private lemma sin_nonpos_of_Ico_pi_two_pi {x : ℝ} (h1 : Real.pi ≤ x) (h2 : x < 2 * Real.pi) :
    Real.sin x ≤ 0 := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · simp
  · exact (sin_neg_of_Ioo_pi_two_pi hlt h2).le

private lemma arg_lt_sub_pi_of_sin_pos_of_lt {a b : ℝ} (hab : a < b)
    (hsin : 0 < Real.sin (a - b)) : a < b - Real.pi := by
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hgt
  · rw [show a - b = -Real.pi by linarith, Real.sin_neg, Real.sin_pi, neg_zero] at hsin
    exact lt_irrefl 0 hsin
  · exact (sin_neg_of_Ioo_neg_pi_zero (by linarith) (by linarith)).not_gt hsin

/-- Every finite point set in `ℝ²` whose convex hull has nonempty interior has a strictly
positively convex extreme polygon `V : Polygon (EuclideanSpace ℝ (Fin 2)) m` (`3 ≤ m`) whose
vertices lie in `A` and whose convex hull equals `convexHull ℝ A`. -/
theorem exists_strictlyPosConvex_extremePolygon (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hInt : (interior (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))))).Nonempty) :
    ∃ (m : ℕ) (V : Polygon (EuclideanSpace ℝ (Fin 2)) m),
      V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∧
      V.hull ℝ = convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ r : Fin m, V r ∈ A := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨O, hO⟩ := hInt
  change O ∈ interior K at hO
  have hK_comp : IsCompact K := A.finite_toSet.isCompact.convexHull
  have hE_sub : K.extremePoints ℝ ⊆ (A : Set (EuclideanSpace ℝ (Fin 2))) :=
    extremePoints_convexHull_subset
  have hE_fin : (K.extremePoints ℝ).Finite := A.finite_toSet.subset hE_sub
  let E_fin : Finset (EuclideanSpace ℝ (Fin 2)) := hE_fin.toFinset
  have hE_coe : (E_fin : Set (EuclideanSpace ℝ (Fin 2))) = K.extremePoints ℝ :=
    hE_fin.coe_toFinset
  have hK_eq_hull_E : convexHull ℝ (E_fin : Set (EuclideanSpace ℝ (Fin 2))) = K := by
    have hcl := closure_convexHull_extremePoints hK_comp (convex_convexHull ℝ _)
    rwa [← hE_coe, E_fin.finite_toSet.isCompact.convexHull.isClosed.closure_eq] at hcl
  have hcard3 : 3 ≤ E_fin.card := card_extremePoints_ge_three (hK_eq_hull_E.symm ▸ hO)
  have hO_not_ext : O ∉ E_fin := fun h ↦
    not_mem_extremePoints_of_mem_interior hO (hE_coe ▸ Finset.mem_coe.mpr h)
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Complex.arg (toComplex2 (x - O))
  have hθ_inj : Set.InjOn θ (E_fin : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx y hy hxy
    have hx_ext : x ∈ K.extremePoints ℝ := hE_coe ▸ hx
    have hy_ext : y ∈ K.extremePoints ℝ := hE_coe ▸ hy
    have hnx : 0 < ‖toComplex2 (x - O)‖ := norm_pos_iff.mpr ((toComplex2_ne_zero_iff _).mpr
      (sub_ne_zero.mpr fun h ↦ hO_not_ext (h ▸ Finset.mem_coe.mp hx)))
    have hny : 0 < ‖toComplex2 (y - O)‖ := norm_pos_iff.mpr ((toComplex2_ne_zero_iff _).mpr
      (sub_ne_zero.mpr fun h ↦ hO_not_ext (h ▸ Finset.mem_coe.mp hy)))
    let c : ℝ := ‖toComplex2 (x - O)‖ / ‖toComplex2 (y - O)‖
    have hc_pos : 0 < c := div_pos hnx hny
    have hray : x - O = c • (y - O) := by
      have harg : Complex.arg (toComplex2 (x - O)) = Complex.arg (toComplex2 (y - O)) := hxy
      ext j; fin_cases j
      · have h1 := (Complex.norm_mul_cos_arg (toComplex2 (x - O))).symm
        have h2 := (Complex.norm_mul_cos_arg (toComplex2 (y - O))).symm
        change (x - O) 0 = _ at h1; change (y - O) 0 = _ at h2
        simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
        rw [h1, h2, harg]; dsimp only [c]
        field_simp [hny.ne']
      · have h1 := (Complex.norm_mul_sin_arg (toComplex2 (x - O))).symm
        have h2 := (Complex.norm_mul_sin_arg (toComplex2 (y - O))).symm
        change (x - O) 1 = _ at h1; change (y - O) 1 = _ at h2
        simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
        rw [h1, h2, harg]; dsimp only [c]
        field_simp [hny.ne']
    rcases lt_trichotomy c 1 with hlt | heq | hgt
    · have hseg : x ∈ openSegment ℝ O y :=
        ⟨1 - c, c, by linarith, hc_pos, by ring,
          by rw [show x = O + c • (y - O) from eq_add_of_sub_eq' hray]; module⟩
      exact ((mem_extremePoints.mp hx_ext).2 _ (interior_subset hO) _ hy_ext.1 hseg).2.symm
    · rw [heq, one_smul] at hray; exact sub_left_inj.mp hray
    · have hseg : y ∈ openSegment ℝ O x :=
        ⟨1 - c⁻¹, c⁻¹, by have : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt; linarith,
          inv_pos.mpr hc_pos, by ring, by
            rw [show y = O + c⁻¹ • (x - O) from eq_add_of_sub_eq'
              (by rw [hray, inv_smul_smul₀ hc_pos.ne'])]; module⟩
      exact ((mem_extremePoints.mp hy_ext).2 _ (interior_subset hO) _ hx_ext.1 hseg).2
  let S_ang : Finset ℝ := E_fin.image θ
  have hS_card : S_ang.card = E_fin.card := Finset.card_image_of_injOn hθ_inj
  let m : ℕ := E_fin.card
  let emb : Fin m ↪o ℝ := S_ang.orderEmbOfFin hS_card
  have hex_v : ∀ r : Fin m, ∃ v ∈ E_fin, θ v = emb r := fun r ↦
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem S_ang hS_card r)
  let V : Polygon (EuclideanSpace ℝ (Fin 2)) m := ⟨fun r ↦ (hex_v r).choose⟩
  have hV_mem_E : ∀ r : Fin m, V r ∈ E_fin := fun r ↦ (hex_v r).choose_spec.1
  have hV_θ : ∀ r : Fin m, θ (V r) = emb r := fun r ↦ (hex_v r).choose_spec.2
  have hV_inj : Function.Injective V := fun r₁ r₂ h ↦ emb.injective (by rw [← hV_θ, ← hV_θ, h])
  have hV_range : Set.range V = (E_fin : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; constructor
    · rintro ⟨r, rfl⟩; exact Finset.mem_coe.mpr (hV_mem_E r)
    · intro hx
      obtain ⟨r, hr_eq⟩ : θ x ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem θ (Finset.mem_coe.mp hx))
      exact ⟨r, hθ_inj (Finset.mem_coe.mpr (hV_mem_E r)) hx (by rw [hV_θ r, hr_eq])⟩
  have hV_hull : V.hull ℝ = K := by
    rw [Polygon.hull_def, Polygon.vertexSet_def, hV_range, hK_eq_hull_E]
  have hV_ne_O : ∀ r : Fin m, V r - O ≠ 0 := fun r h ↦
    hO_not_ext (sub_eq_zero.mp h ▸ hV_mem_E r)
  have hV_strict : ∀ i j : Fin m, i < j → θ (V i) < θ (V j) := fun i j hij ↦ by
    rw [hV_θ i, hV_θ j]; exact emb.strictMono hij
  have hθ_lo : ∀ r : Fin m, -Real.pi < θ (V r) := fun r ↦ Complex.neg_pi_lt_arg _
  have hθ_hi : ∀ r : Fin m, θ (V r) ≤ Real.pi := fun r ↦ Complex.arg_le_pi _
  have hgap : ∀ i : Fin m,
      0 < EuclideanGeometry.stdPlaneOrientation.areaForm (V i - O) (V (finRotate m i) - O) := by
    intro i
    let u := V i; let v := V (finRotate m i)
    let Δ : ℝ := if i.val + 1 < m then θ v - θ u else θ v + 2 * Real.pi - θ u
    have hsin_eq : Real.sin (θ v - θ u) = Real.sin Δ := by
      dsimp only [Δ]; split_ifs
      · rfl
      · rw [show θ v + 2 * Real.pi - θ u = (θ v - θ u) + 2 * Real.pi by ring,
          Real.sin_add_two_pi]
    have hΔ_pos : 0 < Δ := by
      dsimp only [Δ]; split_ifs with hlt
      · linarith [hV_strict i (finRotate m i)
          (by rw [Fin.lt_def, Fin.coe_finRotate_of_add_one_lt hlt]; omega)]
      · linarith [hθ_lo (finRotate m i), hθ_hi i]
    have hΔ_lt_2pi : Δ < 2 * Real.pi := by
      dsimp only [Δ]; split_ifs with hlt
      · linarith [hθ_lo i, hθ_hi (finRotate m i)]
      · have hrot : finRotate m i = ⟨0, by omega⟩ :=
          Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [show i.val + 1 = m by omega])
        linarith [hV_strict (finRotate m i) i (by rw [hrot, Fin.lt_def]; change 0 < i.val; omega)]
    have hΔ_lt_pi : Δ < Real.pi := by
      by_contra hge; push Not at hge
      have hall_le : ∀ k : Fin m, ⟪V k - O, rot90 (u - O)⟫ ≤ 0 := fun k ↦ by
        rw [inner_rot90, areaForm_eq_norm_mul_sin_arg_sub]
        refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
        change Real.sin (θ (V k) - θ u) ≤ 0
        by_cases hki : k = i
        · simp [hki, u]
        by_cases hkv : k = finRotate m i
        · rw [hkv]; change Real.sin (θ v - θ u) ≤ 0; rw [hsin_eq]
          exact sin_nonpos_of_Ico_pi_two_pi hge hΔ_lt_2pi
        · dsimp only [Δ] at hge; split_ifs at hge with hlt
          · have hrot_val : (finRotate m i : ℕ) = i.val + 1 := Fin.coe_finRotate_of_add_one_lt hlt
            rcases lt_or_gt_of_ne hki with hk_lt | hk_gt
            · have := hV_strict k i hk_lt
              have : θ u ≤ 0 := by linarith [hθ_hi (finRotate m i)]
              exact (sin_neg_of_Ioo_neg_pi_zero (by linarith [hθ_lo k]) (by linarith)).le
            · have hfv_lt : finRotate m i < k := by
                rw [Fin.lt_def, hrot_val]; have := Fin.lt_def.mp hk_gt
                have : k.val ≠ i.val + 1 := fun h ↦ hkv (Fin.ext (by omega)); omega
              have := hV_strict (finRotate m i) k hfv_lt
              exact (sin_neg_of_Ioo_pi_two_pi (by linarith)
                (by linarith [hθ_lo i, hθ_hi k])).le
          · have hrot : finRotate m i = ⟨0, by omega⟩ :=
              Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [show i.val + 1 = m by omega])
            have h1 := hV_strict (finRotate m i) k (by
              rw [hrot, Fin.lt_def]; change 0 < k.val
              have : k.val ≠ 0 := fun h ↦ hkv (by rw [hrot]; exact Fin.ext h); omega)
            have h2 := hV_strict k i (by
              rw [Fin.lt_def]; have : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
              have := k.isLt; omega)
            exact (sin_neg_of_Ioo_neg_pi_zero (by linarith) (by linarith)).le
      have hK_le : ∀ x ∈ K, ⟪x - O, rot90 (u - O)⟫ ≤ 0 := by
        rw [← hK_eq_hull_E, ← hV_range]
        refine convexHull_min (t := {x | ⟪x - O, rot90 (u - O)⟫ ≤ 0}) ?_
          (convex_sublevel_inner O (rot90 (u - O)))
        rintro _ ⟨k, rfl⟩; exact hall_le k
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior O hO
      let dvec := u - O; have hd_ne : dvec ≠ 0 := hV_ne_O i
      have hstep_mem : O + (r / (2 * ‖dvec‖)) • rot90 dvec ∈ K := interior_subset (hr_sub (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hd_ne))), rot90_norm]
        have : r / (2 * ‖dvec‖) * ‖dvec‖ = r / 2 := by field_simp [norm_ne_zero_iff.mpr hd_ne]
        linarith))
      have hle0 := hK_le _ hstep_mem
      rw [add_sub_cancel_left, inner_smul_left, starRingEnd_apply, star_trivial, inner_rot90,
        areaForm_rot90] at hle0
      linarith [mul_pos (div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hd_ne)))
        (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))]
    rw [areaForm_eq_norm_mul_sin_arg_sub]
    refine mul_pos (mul_pos (norm_pos_iff.mpr ((toComplex2_ne_zero_iff _).mpr (hV_ne_O i)))
      (norm_pos_iff.mpr ((toComplex2_ne_zero_iff _).mpr (hV_ne_O (finRotate m i))))) ?_
    change 0 < Real.sin (θ v - θ u); rw [hsin_eq]
    exact Real.sin_pos_of_pos_of_lt_pi hΔ_pos hΔ_lt_pi
  refine ⟨m, V, ?_, hV_hull, fun r ↦
    Finset.mem_coe.mp (hE_sub (hE_coe ▸ Finset.mem_coe.mpr (hV_mem_E r)))⟩
  rw [Polygon.isStrictlyPosConvex_iff]
  refine ⟨hcard3, fun i k hki hkv ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  let u := V i; let v := V (finRotate m i); let w := V k
  set D := EuclideanGeometry.stdPlaneOrientation.areaForm (u - O) (v - O)
  set c₁ := EuclideanGeometry.stdPlaneOrientation.areaForm (w - O) (v - O)
  set c₂ := EuclideanGeometry.stdPlaneOrientation.areaForm (u - O) (w - O)
  have hD_pos : 0 < D := hgap i
  by_contra hle0; push Not at hle0
  have hsum_ge : D ≤ c₁ + c₂ := by linarith [areaForm_sub_sub_eq O u v w]
  have hcramer : D • (w - O) = c₁ • (u - O) + c₂ • (v - O) :=
    areaForm_cramer (u - O) (v - O) (w - O)
  have hu_ext : u ∈ K.extremePoints ℝ := hE_coe ▸ Finset.mem_coe.mpr (hV_mem_E i)
  have hv_ext : v ∈ K.extremePoints ℝ := hE_coe ▸ Finset.mem_coe.mpr (hV_mem_E (finRotate m i))
  have hw_mem : w ∈ K := (hE_coe ▸ Finset.mem_coe.mpr (hV_mem_E k)).1
  by_cases hc1 : c₁ ≤ 0
  · exact hkv (hV_inj (extreme_cramer_eq (convex_convexHull ℝ _) (interior_subset hO) hu_ext.1
      hv_ext hw_mem hD_pos hc1 hsum_ge hcramer))
  · push Not at hc1
    by_cases hc2 : c₂ ≤ 0
    · exact hki (hV_inj (extreme_cramer_eq (convex_convexHull ℝ _) (interior_subset hO) hv_ext.1
        hu_ext hw_mem hD_pos hc2 (show D ≤ c₂ + c₁ by linarith) (by rw [add_comm]; exact hcramer)))
    · push Not at hc2
      have hsin_pos : ∀ r₁ r₂ : Fin m,
          0 < EuclideanGeometry.stdPlaneOrientation.areaForm (V r₁ - O) (V r₂ - O) →
          0 < Real.sin (θ (V r₂) - θ (V r₁)) := fun r₁ r₂ hpos ↦
        pos_of_mul_pos_right ((areaForm_eq_norm_mul_sin_arg_sub _ _) ▸ hpos)
          (mul_pos (norm_pos_iff.mpr ((toComplex2_ne_zero_iff _).mpr (hV_ne_O r₁)))
            (norm_pos_iff.mpr ((toComplex2_ne_zero_iff _).mpr (hV_ne_O r₂)))).le
      have hsin1 : 0 < Real.sin (θ v - θ w) := hsin_pos k (finRotate m i) hc1
      have hsin2 : 0 < Real.sin (θ w - θ u) := hsin_pos i k hc2
      have hsinD : 0 < Real.sin (θ v - θ u) := hsin_pos i (finRotate m i) hD_pos
      by_cases hlt : i.val + 1 < m
      · have hrot_val : (finRotate m i : ℕ) = i.val + 1 := Fin.coe_finRotate_of_add_one_lt hlt
        have huv : θ u < θ v := hV_strict i (finRotate m i) (by rw [Fin.lt_def, hrot_val]; omega)
        have hdiff_lt_pi : θ v - θ u < Real.pi := by
          by_contra hge; push Not at hge
          exact (sin_nonpos_of_Ico_pi_two_pi hge
            (by linarith [hθ_lo i, hθ_hi (finRotate m i)])).not_gt hsinD
        rcases lt_or_gt_of_ne hki with hk_lt | hk_gt
        · have h1 := arg_lt_sub_pi_of_sin_pos_of_lt (hV_strict k i hk_lt) hsin2
          exact (sin_neg_of_Ioo_pi_two_pi (by linarith)
            (by linarith [hθ_lo k, hθ_hi (finRotate m i)])).not_gt hsin1
        · have hfv_lt : finRotate m i < k := by
            rw [Fin.lt_def, hrot_val]; have := Fin.lt_def.mp hk_gt
            have : k.val ≠ i.val + 1 := fun h ↦ hkv (Fin.ext (by omega)); omega
          have h1 := arg_lt_sub_pi_of_sin_pos_of_lt (hV_strict (finRotate m i) k hfv_lt) hsin1
          exact (sin_neg_of_Ioo_pi_two_pi (by linarith)
            (by linarith [hθ_lo i, hθ_hi k])).not_gt hsin2
      · have hrot : finRotate m i = ⟨0, by omega⟩ :=
          Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [show i.val + 1 = m by omega])
        have h1 := arg_lt_sub_pi_of_sin_pos_of_lt (hV_strict (finRotate m i) k (by
          rw [hrot, Fin.lt_def]; change 0 < k.val
          have : k.val ≠ 0 := fun h ↦ hkv (by rw [hrot]; exact Fin.ext h); omega)) hsin1
        have h2 := arg_lt_sub_pi_of_sin_pos_of_lt (hV_strict k i (by
          rw [Fin.lt_def]; have : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
          have := k.isLt; omega)) hsin2
        linarith [hθ_lo (finRotate m i), hθ_hi i]

/-- Polygon specialization of `exists_strictlyPosConvex_extremePolygon`: every planar polygon whose
convex hull has nonempty interior has a strictly positively convex extreme polygon with the same
convex hull and vertex subset contained in `Set.range q`. -/
theorem exists_strictlyPosConvex_extremePolygon_of_polygon {n : ℕ}
    (q : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (hInt : (interior (q.hull ℝ)).Nonempty) :
    ∃ (m : ℕ) (V : Polygon (EuclideanSpace ℝ (Fin 2)) m),
      V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∧
      V.hull ℝ = q.hull ℝ ∧
      ∀ r : Fin m, V r ∈ Set.range q := by
  classical
  let A : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image q
  have hA : (A : Set (EuclideanSpace ℝ (Fin 2))) = Set.range q := by ext x; simp [A]
  have hIntA : (interior (convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := by
    rwa [hA, ← Polygon.vertexSet_def, ← Polygon.hull_def]
  obtain ⟨m, V, hV, hV_hull, hV_mem⟩ := exists_strictlyPosConvex_extremePolygon A hIntA
  refine ⟨m, V, hV, ?_, fun r ↦ hA ▸ Finset.mem_coe.mpr (hV_mem r)⟩
  rwa [hA, ← Polygon.vertexSet_def, ← Polygon.hull_def] at hV_hull

end ExtremePolygon

/-! ### Section 3: Cyclic-Interval Jumping Lemma -/

section CyclicJumping

private lemma exists_crossing_step {D : ℕ} (f : ℕ → ℕ) (c : ℕ) (h0 : f 0 < c) (hD : c < f D)
    (hne : ∀ t ≤ D, f t ≠ c) : ∃ t < D, f t < c ∧ c < f (t + 1) := by
  induction D with
  | zero => omega
  | succ D ih =>
    rcases lt_or_gt_of_ne (hne D (Nat.le_succ D)) with hlt | hgt
    · exact ⟨D, Nat.lt_succ_self D, hlt, hD⟩
    · obtain ⟨t, ht, h1, h2⟩ := ih hgt (fun s hs ↦ hne s (Nat.le_succ_of_le hs))
      exact ⟨t, Nat.lt_succ_of_lt ht, h1, h2⟩

/-- Cyclic-interval jumping lemma in `ℝ²`: if `S = {i | P i}` has 2D convex hull with nonempty
interior and some index `j₀` lies outside `S`, then there exists a supporting line
`{x | ⟪x - p₀, w⟫ = 0}` (`‖w‖ = 1`) of `q '' S` containing two vertices `q a` and
`q ((finRotate n)^[k] a)` (`a, (finRotate n)^[k] a ∈ S`, `1 ≤ k < n`) whose two open cyclic arcs
separate a strictly interior point `q ((finRotate n)^[s₁] a)` (`∈ S`) from `j₀`. -/
theorem exists_supporting_line_split_of_not_all_mem {n : ℕ}
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) (P : Fin n → Prop)
    (hInt : (interior (convexHull ℝ (q '' {i : Fin n | P i}))).Nonempty)
    {j₀ : Fin n} (hj₀ : ¬ P j₀) :
    ∃ (p₀ w : EuclideanSpace ℝ (Fin 2)) (a : Fin n) (k : ℕ),
      ‖w‖ = 1 ∧ 1 ≤ k ∧ k < n ∧
      (∀ i : Fin n, P i → ⟪q i - p₀, w⟫ ≤ 0) ∧
      P a ∧ ⟪q a - p₀, w⟫ = 0 ∧
      P ((finRotate n)^[k] a) ∧ ⟪q ((finRotate n)^[k] a) - p₀, w⟫ = 0 ∧
      (∃ s₁ : ℕ, 0 < s₁ ∧ s₁ < k ∧ P ((finRotate n)^[s₁] a) ∧
        ⟪q ((finRotate n)^[s₁] a) - p₀, w⟫ < 0) ∧
      (∃ s₂ : ℕ, k < s₂ ∧ s₂ < n ∧ (finRotate n)^[s₂] a = j₀) := by
  classical
  let A : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.univ.filter P).image q
  have hA : (A : Set (EuclideanSpace ℝ (Fin 2))) = q '' {i : Fin n | P i} := by ext x; simp [A]
  obtain ⟨m, V, hV, hV_hull, hV_mem⟩ := exists_strictlyPosConvex_extremePolygon A (hA.symm ▸ hInt)
  have hm3 : 3 ≤ m := hV.three_le
  have hV_inj : Function.Injective V := hV.injective
  let idx : ℕ → Fin n := fun t ↦ (finRotate n)^[t + 1] j₀
  have hex_t : ∀ r : Fin m, ∃ t < n - 1, P (idx t) ∧ q (idx t) = V r := fun r ↦ by
    obtain ⟨i, hiS, hqi⟩ := Finset.mem_image.mp (hV_mem r)
    have hPi : P i := (Finset.mem_filter.mp hiS).2
    obtain ⟨d, hd_lt, hd_eq, hd0⟩ := exists_finRotate_offset j₀ i
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h ↦ hj₀ (hd0.mp h ▸ hPi)
    refine ⟨d - 1, by omega, ?_, ?_⟩
    · rwa [show idx (d - 1) = i by dsimp only [idx]; rw [show d - 1 + 1 = d by omega, hd_eq]]
    · rwa [show idx (d - 1) = i by dsimp only [idx]; rw [show d - 1 + 1 = d by omega, hd_eq]]
  let τ : Fin m → ℕ := fun r ↦ (hex_t r).choose
  have hτ_lt : ∀ r : Fin m, τ r < n - 1 := fun r ↦ (hex_t r).choose_spec.1
  have hτ_P : ∀ r : Fin m, P (idx (τ r)) := fun r ↦ (hex_t r).choose_spec.2.1
  have hτ_q : ∀ r : Fin m, q (idx (τ r)) = V r := fun r ↦ (hex_t r).choose_spec.2.2
  have hτ_inj : Function.Injective τ := fun r₁ r₂ h ↦ hV_inj (by rw [← hτ_q r₁, ← hτ_q r₂, h])
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨r_min, _, hr_min⟩ := Finset.exists_min_image Finset.univ τ huniv_ne
  obtain ⟨r_max, _, hr_max⟩ := Finset.exists_max_image Finset.univ τ huniv_ne
  have hmin_ne_max : r_min ≠ r_max := fun heq ↦ by
    have hconst : ∀ r : Fin m, τ r = τ r_min := fun r ↦
      le_antisymm (heq ▸ hr_max r (Finset.mem_univ r)) (hr_min r (Finset.mem_univ r))
    have := congrArg Fin.val (hτ_inj ((hconst ⟨0, by omega⟩).trans (hconst ⟨1, by omega⟩).symm))
    norm_num at this
  obtain ⟨r_c, hrc_min, hrc_max⟩ : ∃ r_c : Fin m, r_c ≠ r_min ∧ r_c ≠ r_max := by
    have hcard : 0 < ((Finset.univ.erase r_min).erase r_max).card := by
      have hmem : r_max ∈ Finset.univ.erase r_min :=
        Finset.mem_erase.mpr ⟨hmin_ne_max.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin]; omega
    obtain ⟨r_c, hrc⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_erase, Finset.mem_erase] at hrc
    exact ⟨r_c, hrc.2.1, hrc.1⟩
  have hτ_rc_gt : τ r_min < τ r_c :=
    lt_of_le_of_ne (hr_min r_c (Finset.mem_univ _)) fun h ↦ hrc_min (hτ_inj h.symm)
  have hτ_rc_lt : τ r_c < τ r_max :=
    lt_of_le_of_ne (hr_max r_c (Finset.mem_univ _)) fun h ↦ hrc_max (hτ_inj h)
  obtain ⟨L_fwd, hL_lt, hrot_L, hL0⟩ := exists_finRotate_offset r_min r_max
  have hL_pos : 0 < L_fwd := Nat.pos_of_ne_zero fun h ↦ hmin_ne_max (hL0.mp h)
  have hex_edge : ∃ e : Fin m, e ≠ r_c ∧ finRotate m e ≠ r_c ∧
      ((τ e < τ r_c ∧ τ r_c < τ (finRotate m e)) ∨
        (τ (finRotate m e) < τ r_c ∧ τ r_c < τ e)) := by
    by_cases hc_fwd : ∃ t ≤ L_fwd, (finRotate m)^[t] r_min = r_c
    · obtain ⟨t_c, ht_c_le, ht_c_eq⟩ := hc_fwd
      have hpath : ∀ t ≤ m - L_fwd, (finRotate m)^[m - t] r_min ≠ r_c := fun t ht heq ↦ by
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
        · have : (finRotate m)^[m] r_min = r_min := by
            ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt r_min.isLt]
          exact hrc_min (heq.symm.trans (by simpa using this))
        · have hmod : (r_min.val + (m - t)) % m = (r_min.val + t_c) % m := by
            simpa [finRotate_iterate_val_eq_mod] using congrArg Fin.val (heq.trans ht_c_eq.symm)
          have hstep : ∀ s : ℕ, s < m → (r_min.val + s) % m =
              if r_min.val + s < m then r_min.val + s else r_min.val + s - m := fun s hs ↦ by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hstep (m - t) (by omega), hstep t_c (by omega)] at hmod
          have htc_lt : t_c < L_fwd := lt_of_le_of_ne ht_c_le fun h ↦
            hrc_max (ht_c_eq.symm.trans (h ▸ hrot_L))
          split_ifs at hmod <;> omega
      have h0_eq : (finRotate m)^[m - 0] r_min = r_min := by
        ext; rw [finRotate_iterate_val_eq_mod, Nat.sub_zero, Nat.add_mod_right,
          Nat.mod_eq_of_lt r_min.isLt]
      have hD_eq : (finRotate m)^[m - (m - L_fwd)] r_min = r_max := by
        rw [Nat.sub_sub_self hL_lt.le, hrot_L]
      obtain ⟨t, ht_lt, h1, h2⟩ := exists_crossing_step
        (fun s ↦ τ ((finRotate m)^[m - s] r_min)) (τ r_c)
        (by rw [h0_eq]; exact hτ_rc_gt) (by rw [hD_eq]; exact hτ_rc_lt)
        (fun s hs h ↦ hpath s hs (hτ_inj h))
      let e := (finRotate m)^[m - (t + 1)] r_min
      have hrot_e : finRotate m e = (finRotate m)^[m - t] r_min := by
        dsimp only [e]
        rw [← Function.iterate_succ_apply' (finRotate m) (m - (t + 1)) r_min,
          show (m - (t + 1)).succ = m - t by omega]
      exact ⟨e, hpath (t + 1) (by omega), hrot_e.symm ▸ hpath t (by omega),
        Or.inr (hrot_e ▸ ⟨h1, h2⟩)⟩
    · push Not at hc_fwd
      obtain ⟨t, ht_lt, h1, h2⟩ := exists_crossing_step
        (fun s ↦ τ ((finRotate m)^[s] r_min)) (τ r_c) hτ_rc_gt (by rw [hrot_L]; exact hτ_rc_lt)
        (fun s hs h ↦ hc_fwd s hs (hτ_inj h))
      let e := (finRotate m)^[t] r_min
      have hrot_e : finRotate m e = (finRotate m)^[t + 1] r_min := by
        dsimp only [e]; rw [← Function.iterate_succ_apply' (finRotate m) t r_min]
      exact ⟨e, hc_fwd t ht_lt.le, hrot_e.symm ▸ hc_fwd (t + 1) (by omega),
        Or.inl (hrot_e ▸ ⟨h1, h2⟩)⟩
  obtain ⟨e, he_ne, hfe_ne, hcross⟩ := hex_edge
  let v_e : EuclideanSpace ℝ (Fin 2) := V.edgeVec e
  have hve_ne : v_e ≠ 0 := by
    dsimp only [v_e]; rw [Polygon.edgeVec_def, vsub_eq_sub]
    exact sub_ne_zero.mpr (hV.isWeaklyPosConvex.hasNondegenerateEdges e).symm
  let w : EuclideanSpace ℝ (Fin 2) := (-(‖v_e‖⁻¹)) • rot90 v_e
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hve_ne)),
      rot90_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hve_ne)]
  have hinner_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪x - V e, w⟫ = -(‖v_e‖⁻¹ * EuclideanGeometry.stdPlaneOrientation.areaForm v_e (x - V e)) :=
    fun x ↦ by rw [inner_smul_right, inner_rot90]; ring
  have hle_S : ∀ i : Fin n, P i → ⟪q i - V e, w⟫ ≤ 0 := fun i hPi ↦ by
    rw [hinner_eq]
    have hmem : q i ∈ V.hull ℝ := by rw [hV_hull, hA]; exact subset_convexHull ℝ _ ⟨i, hPi, rfl⟩
    have hhp := Set.mem_iInter.mp
      (Polygon.hull_subset_iInter_closedEdgeHalfPlane hV.isWeaklyPosConvex hmem) e
    rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hhp
    linarith [mul_nonneg (inv_nonneg.mpr (norm_nonneg v_e)) hhp]
  have hzero_e : ⟪V e - V e, w⟫ = 0 := by simp
  have hzero_fe : ⟪V (finRotate m e) - V e, w⟫ = 0 := by
    rw [hinner_eq, show V (finRotate m e) - V e = v_e by
      dsimp only [v_e]; rw [Polygon.edgeVec_def, vsub_eq_sub],
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply]; ring
  have hneg_rc : ⟪V r_c - V e, w⟫ < 0 := by
    rw [hinner_eq]
    have hopen := (Polygon.isStrictlyPosConvex_iff.mp hV).2 e r_c he_ne.symm hfe_ne.symm
    rw [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] at hopen
    linarith [mul_pos (inv_pos.mpr (norm_pos_iff.mpr hve_ne)) hopen]
  have hfinish : ∀ r₁ r₂ : Fin m, τ r₁ < τ r_c → τ r_c < τ r₂ →
      ⟪V r₁ - V e, w⟫ = 0 → ⟪V r₂ - V e, w⟫ = 0 →
      ∃ (p₀ w' : EuclideanSpace ℝ (Fin 2)) (a : Fin n) (k : ℕ),
        ‖w'‖ = 1 ∧ 1 ≤ k ∧ k < n ∧
        (∀ i : Fin n, P i → ⟪q i - p₀, w'⟫ ≤ 0) ∧
        P a ∧ ⟪q a - p₀, w'⟫ = 0 ∧
        P ((finRotate n)^[k] a) ∧ ⟪q ((finRotate n)^[k] a) - p₀, w'⟫ = 0 ∧
        (∃ s₁ : ℕ, 0 < s₁ ∧ s₁ < k ∧ P ((finRotate n)^[s₁] a) ∧
          ⟪q ((finRotate n)^[s₁] a) - p₀, w'⟫ < 0) ∧
        (∃ s₂ : ℕ, k < s₂ ∧ s₂ < n ∧ (finRotate n)^[s₂] a = j₀) :=
    fun r₁ r₂ h1 h2 hz1 hz2 ↦ by
      have hr2_lt : τ r₂ < n - 1 := hτ_lt r₂
      let a : Fin n := idx (τ r₁); let k : ℕ := τ r₂ - τ r₁
      have hrot_add : ∀ s : ℕ, (finRotate n)^[s] a = (finRotate n)^[s + (τ r₁ + 1)] j₀ :=
        fun s ↦ by dsimp only [a, idx]; rw [← Function.iterate_add_apply]
      have hrot_k : (finRotate n)^[k] a = idx (τ r₂) := by
        rw [hrot_add]; dsimp only [idx]; rw [show k + (τ r₁ + 1) = τ r₂ + 1 by omega]
      have hrot_s1 : (finRotate n)^[τ r_c - τ r₁] a = idx (τ r_c) := by
        rw [hrot_add]; dsimp only [idx]; rw [show (τ r_c - τ r₁) + (τ r₁ + 1) = τ r_c + 1 by omega]
      have hrot_s2 : (finRotate n)^[n - (τ r₁ + 1)] a = j₀ := by
        rw [hrot_add, show n - (τ r₁ + 1) + (τ r₁ + 1) = n by omega]
        ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
      exact ⟨V e, w, a, k, hw_norm, by omega, by omega, hle_S, hτ_P r₁,
        by rw [hτ_q r₁]; exact hz1, hrot_k.symm ▸ hτ_P r₂,
        by rw [hrot_k, hτ_q r₂]; exact hz2,
        ⟨τ r_c - τ r₁, by omega, by omega, hrot_s1.symm ▸ hτ_P r_c,
          by rw [hrot_s1, hτ_q r_c]; exact hneg_rc⟩,
        ⟨n - (τ r₁ + 1), by omega, by omega, hrot_s2⟩⟩
  rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hfinish e (finRotate m e) h1 h2 hzero_e hzero_fe
  · exact hfinish (finRotate m e) e h1 h2 hzero_fe hzero_e

end CyclicJumping

end Papers.arxiv_2306_10488
