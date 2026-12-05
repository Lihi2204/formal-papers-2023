module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos G. Horváth, "Elementary Constructions
   of conic sections", arXiv:2310.08919 (v1), https://arxiv.org/abs/2310.08919v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08919.Defs
public import Papers.arxiv_2310_08919.QuadraticConicDefs
import PaperLib.Geometry.Euclidean.ProjectiveConic

/-!
# Pascal's Theorem on Hexagons Inscribed into a Conic

This module formalizes Subsection 5.1 (*Pascal's theorem on hexagons inscribed into a conic*) of
Ákos G. Horváth, *Elementary Constructions of conic sections*, `arXiv:2310.08919v1`:

1. Van Yzeren's elementary Euclidean similarity proof of Pascal's hexagon theorem for a circle
   (`van_yzeren_pascal_circle`, `fig:centralprojectofcircle`), establishing the three side
   parallelisms `RQ ∥ A₁A₄`, `RP₂ ∥ A₄P₁`, and `P₂Q ∥ P₁A₁`, the central similarity at `P₃`
   mapping `(Q, R, P₂) ↦ (A₁, A₄, P₁)`, and collinearity of `P₁, P₂, P₃`.
2. Central projection of a hexagon inscribed in a circular cone section onto a plane `β` meeting
   the base plane `α` along the Pascal line `m` (`pascal_cone_central_projection`,
   `fig:centralprojectofcircle`).
3. Isometric realization of every canonical ellipse, parabola, and hyperbola as an affine plane
   slice of a right circular cone `x^2 + y^2 = k^2 z^2` (`k > 0`) (`circularCone`,
   `IsIsometricCircularConeSlice`, `cone_slice_realizes_ellipse`, `cone_slice_realizes_parabola`,
   `cone_slice_realizes_hyperbola`, `cone_slice_realizes_conic`).
4. General Pascal's theorem for any non-degenerate planar quadratic conic
   (`pascal_quadratic_conic`), together with non-vacuity witnesses
   (`van_yzeren_pascal_circle_nonvacuous`, `pascal_cone_central_projection_nonvacuous`,
   `pascal_quadratic_conic_nonvacuous`).

## Main declarations

* `Papers.arxiv_2310_08919.van_yzeren_pascal_circle`: van Yzeren's auxiliary-circle proof of
  Pascal's theorem for a circle (`hardconicconstructions_basic.tex`, line 249,
  `fig:centralprojectofcircle`).
* `Papers.arxiv_2310_08919.pascal_cone_central_projection`: preservation of opposite-side
  intersections on the intersection line `m = α ⊓ β` under central projection from the cone apex
  `O` (`hardconicconstructions_basic.tex`, line 249, `fig:centralprojectofcircle`).
* `Papers.arxiv_2310_08919.circularCone`,
  `Papers.arxiv_2310_08919.IsIsometricCircularConeSlice`,
  `Papers.arxiv_2310_08919.cone_slice_realizes_conic`: isometric realization of every canonical
  ellipse, parabola, and hyperbola as a plane slice of a right circular cone
  (`hardconicconstructions_basic.tex`, line 249).
* `Papers.arxiv_2310_08919.pascal_quadratic_conic`: Pascal's theorem for any non-degenerate
  quadratic conic `q : QuadraticConic` (`hardconicconstructions_basic.tex`, line 249).
* `Papers.arxiv_2310_08919.van_yzeren_pascal_circle_nonvacuous`,
  `Papers.arxiv_2310_08919.pascal_cone_central_projection_nonvacuous`,
  `Papers.arxiv_2310_08919.pascal_quadratic_conic_nonvacuous`: unconditional non-degenerate
  witness theorems.

## Source correspondence

* Subsection 5.1 (`hardconicconstructions_basic.tex`, lines 247–256, `fig:centralprojectofcircle`).

## Formalization notes

* In `hardconicconstructions_basic.tex:249` (`arXiv:2310.08919v1`), the text momentarily writes
  that the auxiliary circle through `A₃, A₆, P₂` intersects `P₃A₆` and `P₃A₄` in "`R` and `Q`,
  respectively", whereas `fig:centralprojectofcircle` and the immediately following two sentences
  consistently assign `Q ∈ P₃A₆` (mapped to `A₁` by the homothety at `P₃`) and `R ∈ P₃A₄` (mapped
  to `A₄`). We follow the consistent assignment of the figure and proof.
-/

namespace Papers.arxiv_2310_08919

open scoped RealInnerProductSpace

public section

/-! ### Part 1: Van Yzeren's Circle Proof of Pascal's Theorem -/

private noncomputable def det2 (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private noncomputable def dot2 (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

private lemma det2_self (u : Plane) : det2 u u = 0 := by
  unfold det2; ring

private lemma det2_antisymm (u v : Plane) : det2 u v = -det2 v u := by
  unfold det2; ring

private lemma det2_smul_left (c : ℝ) (u v : Plane) : det2 (c • u) v = c * det2 u v := by
  unfold det2; simp; ring

private lemma det2_smul_right (c : ℝ) (u v : Plane) : det2 u (c • v) = c * det2 u v := by
  unfold det2; simp; ring

private lemma dot2_smul_left (c : ℝ) (u v : Plane) : dot2 (c • u) v = c * dot2 u v := by
  unfold dot2; simp; ring

private lemma dot2_smul_right (c : ℝ) (u v : Plane) : dot2 u (c • v) = c * dot2 u v := by
  unfold dot2; simp; ring

private lemma dot2_sq_add_det2_sq (u v : Plane) :
    dot2 u v ^ 2 + det2 u v ^ 2 = (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
  unfold dot2 det2; ring

private lemma plane_ne_zero_iff_coord_sq_ne_zero {u : Plane} :
    u ≠ 0 ↔ u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
  constructor
  · intro hu hsq
    apply hu
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact plane_ext h0 h1
  · intro hsq hu
    apply hsq
    simp [hu]

private lemma mem_lineThrough_dir_iff {A B v : Plane} (hAB : A ≠ B) :
    v ∈ (lineThrough A B).direction ↔ det2 v (B - A) = 0 := by
  rw [lineThrough_def, direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    have hsub : A - B = -(1 : ℝ) • (B - A) := by module
    rw [vsub_eq_sub, hsub]
    unfold det2; simp; ring
  · intro hdet
    have hne : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
    have hsq : (B - A) 0 ^ 2 + (B - A) 1 ^ 2 ≠ 0 := plane_ne_zero_iff_coord_sq_ne_zero.mp hne
    simp only [PiLp.sub_apply] at hsq
    refine ⟨-dot2 v (B - A) / ((B - A) 0 ^ 2 + (B - A) 1 ^ 2), ?_⟩
    apply plane_ext
    · simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      unfold det2 at hdet
      unfold dot2
      simp only [PiLp.sub_apply] at hdet ⊢
      rw [div_mul_eq_mul_div, div_eq_iff hsq]
      linear_combination -(B 1 - A 1) * hdet
    · simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      unfold det2 at hdet
      unfold dot2
      simp only [PiLp.sub_apply] at hdet ⊢
      rw [div_mul_eq_mul_div, div_eq_iff hsq]
      linear_combination (B 0 - A 0) * hdet

private lemma det2_eq_zero_iff_exists_smul {u v : Plane} (hv : v ≠ 0) :
    det2 u v = 0 ↔ ∃ c : ℝ, u = c • v := by
  have h0v : (0 : Plane) ≠ v := hv.symm
  have hmem := mem_lineThrough_dir_iff h0v (v := u)
  rw [sub_zero, lineThrough_def, direction_affineSpan, vectorSpan_pair, vsub_eq_sub, zero_sub,
    Submodule.mem_span_singleton] at hmem
  constructor
  · intro h
    rcases hmem.mpr h with ⟨c, hc⟩
    exact ⟨-c, by rw [← hc]; module⟩
  · rintro ⟨c, rfl⟩
    exact hmem.mp ⟨-c, by module⟩

private lemma mem_lineThrough_of_det2_eq_zero {A B P : Plane} (hAB : A ≠ B)
    (hdet : det2 (P - A) (B - A) = 0) : P ∈ lineThrough A B := by
  have hdir : P - A ∈ (lineThrough A B).direction := (mem_lineThrough_dir_iff hAB).mpr hdet
  have hvadd : (P - A) +ᵥ A ∈ lineThrough A B :=
    AffineSubspace.vadd_mem_of_mem_direction hdir (left_mem_lineThrough A B)
  simpa [vadd_eq_add] using hvadd

private lemma lineThrough_comm (A B : Plane) : lineThrough A B = lineThrough B A := by
  rw [lineThrough_def, lineThrough_def, Set.pair_comm]

private lemma det2_sub_eq_zero_of_mem_lineThrough {A B P : Plane} (hP : P ∈ lineThrough A B) :
    det2 (P - A) (B - A) = 0 := by
  rcases mem_lineThrough_iff.mp hP with ⟨t, rfl⟩
  have hsub : AffineMap.lineMap A B t - A = t • (B - A) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    abel
  rw [hsub, det2_smul_left, det2_self, mul_zero]

private lemma det2_sub_right_eq_zero_of_mem_lineThrough {A B P : Plane}
    (hP : P ∈ lineThrough A B) :
    det2 (P - B) (A - B) = 0 := by
  rcases mem_lineThrough_iff.mp hP with ⟨t, rfl⟩
  have hsub : AffineMap.lineMap A B t - B = (1 - t) • (A - B) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  rw [hsub, det2_smul_left, det2_self, mul_zero]

private lemma det2_line_trans {A B P X : Plane} (hAB : A ≠ B) (hPB : P ≠ B)
    (hP : P ∈ lineThrough A B) (hX : X ∈ lineThrough P B) :
    det2 (X - B) (A - B) = 0 := by
  obtain ⟨t, ht⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr hAB)).mp
    (det2_sub_right_eq_zero_of_mem_lineThrough hP)
  obtain ⟨s, hs⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr hPB)).mp
    (det2_sub_right_eq_zero_of_mem_lineThrough hX)
  rw [hs, ht, smul_smul, det2_smul_left, det2_self, mul_zero]

private lemma det2_line_trans_left {A B P X : Plane} (hAB : A ≠ B) (hPA : P ≠ A) (hPB : P ≠ B)
    (hP : P ∈ lineThrough A B) (hX : X ∈ lineThrough P B) :
    det2 (X - A) (B - A) = 0 := by
  have hP' : P ∈ lineThrough B A := by rwa [lineThrough_comm]
  have hX' : X ∈ lineThrough P A := by
    have hPB_dir : det2 (B - P) (A - P) = 0 := by
      obtain ⟨t, ht⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr hAB.symm)).mp
        (det2_sub_eq_zero_of_mem_lineThrough hP)
      have ht1 : 1 - t ≠ 0 := by
        intro h1; apply hPB
        have ht_one : t = 1 := by linarith
        have : P - A = (1 : ℝ) • (B - A) := by rw [ht, ht_one]
        simpa using this
      have hBP : B - P = (1 - t) • (B - A) := by
        have : B - P = (B - A) - (P - A) := by abel
        rw [this, ht]; module
      have hAP : A - P = (-t) • (B - A) := by
        have : A - P = -(P - A) := by abel
        rw [this, ht]; module
      rw [hBP, hAP, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
    have hXP_dir : det2 (X - P) (B - P) = 0 := det2_sub_eq_zero_of_mem_lineThrough hX
    obtain ⟨s, hs⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr hPB.symm)).mp hXP_dir
    obtain ⟨r, hr⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr hPA.symm)).mp hPB_dir
    exact mem_lineThrough_of_det2_eq_zero hPA (by
      rw [hs, hr, smul_smul, det2_smul_left, det2_self, mul_zero])
  exact det2_line_trans hAB.symm hPA hP' hX'

private lemma not_collinear_three_on_sphere {S : EuclideanGeometry.Sphere Plane}
    {X Y Z : Plane} (hX : X ∈ S) (hY : Y ∈ S) (hZ : Z ∈ S)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    Z ∉ lineThrough X Y := by
  intro hmem
  rcases mem_lineThrough_iff.mp hmem with ⟨t, rfl⟩
  have hXsq : (X 0 - S.center 0) ^ 2 + (X 1 - S.center 1) ^ 2 = S.radius ^ 2 := by
    rw [← dist_sq_plane_eq, EuclideanGeometry.mem_sphere.mp hX]
  have hYsq : (Y 0 - S.center 0) ^ 2 + (Y 1 - S.center 1) ^ 2 = S.radius ^ 2 := by
    rw [← dist_sq_plane_eq, EuclideanGeometry.mem_sphere.mp hY]
  have hZsq : ((AffineMap.lineMap X Y t) 0 - S.center 0) ^ 2 +
      ((AffineMap.lineMap X Y t) 1 - S.center 1) ^ 2 = S.radius ^ 2 := by
    rw [← dist_sq_plane_eq, EuclideanGeometry.mem_sphere.mp hZ]
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hZsq
  have hquad : (t ^ 2 - t) * ((Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2) = 0 := by
    linear_combination hZsq - (1 - t) * hXsq - t * hYsq
  have hne : (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2 ≠ 0 :=
    plane_ne_zero_iff_coord_sq_ne_zero.mp (sub_ne_zero.mpr hXY.symm)
  rcases mul_eq_zero.mp hquad with ht | hzero
  · have ht01 : t = 0 ∨ t = 1 := by
      have : t * (t - 1) = 0 := by linear_combination ht
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases ht01 with rfl | rfl
    · apply hXZ; simp
    · apply hYZ; simp
  · exact hne hzero

private lemma circle_inscribed_angle_tan_eq {u v w z : Plane} {R2 : ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 = R2) (hv : v 0 ^ 2 + v 1 ^ 2 = R2)
    (hw : w 0 ^ 2 + w 1 ^ 2 = R2) (hz : z 0 ^ 2 + z 1 ^ 2 = R2)
    (hR2 : R2 ≠ 0) :
    det2 (u - w) (v - w) * dot2 (u - z) (v - z) =
      dot2 (u - w) (v - w) * det2 (u - z) (v - z) := by
  set a1 := dot2 (u - w) (v - w)
  set b1 := det2 (u - w) (v - w)
  set a2 := dot2 (u - z) (v - z)
  set b2 := det2 (u - z) (v - z)
  have h1_0 : a1 * u 0 - b1 * u 1 = a1 * v 0 + b1 * v 1 := by
    dsimp [a1, b1]; unfold dot2 det2; simp only [PiLp.sub_apply]
    linear_combination (v 0 - w 0) * hu - (u 0 - w 0) * hv + (u 0 - v 0) * hw
  have h1_1 : a1 * u 1 + b1 * u 0 = a1 * v 1 - b1 * v 0 := by
    dsimp [a1, b1]; unfold dot2 det2; simp only [PiLp.sub_apply]
    linear_combination (v 1 - w 1) * hu - (u 1 - w 1) * hv + (u 1 - v 1) * hw
  have h2_0 : a2 * u 0 - b2 * u 1 = a2 * v 0 + b2 * v 1 := by
    dsimp [a2, b2]; unfold dot2 det2; simp only [PiLp.sub_apply]
    linear_combination (v 0 - z 0) * hu - (u 0 - z 0) * hv + (u 0 - v 0) * hz
  have h2_1 : a2 * u 1 + b2 * u 0 = a2 * v 1 - b2 * v 0 := by
    dsimp [a2, b2]; unfold dot2 det2; simp only [PiLp.sub_apply]
    linear_combination (v 1 - z 1) * hu - (u 1 - z 1) * hv + (u 1 - v 1) * hz
  have hA : (a1 * u 0 - b1 * u 1) * (a2 * u 1 + b2 * u 0) -
      (a1 * u 1 + b1 * u 0) * (a2 * u 0 - b2 * u 1) =
      -(b1 * a2 - a1 * b2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
  have hB : (a1 * v 0 + b1 * v 1) * (a2 * v 1 - b2 * v 0) -
      (a1 * v 1 - b1 * v 0) * (a2 * v 0 + b2 * v 1) =
      (b1 * a2 - a1 * b2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
  rw [h1_0, h2_1, h1_1, h2_0, hB, hu, hv] at hA
  have hmul : 2 * (b1 * a2 - a1 * b2) * R2 = 0 := by linarith
  have hsub : b1 * a2 - a1 * b2 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hR2)).resolve_left two_ne_zero
  exact sub_eq_zero.mp hsub

private lemma sphere_inscribed_angle_tan_eq {S : EuclideanGeometry.Sphere Plane}
    (hS : 0 < S.radius) {U V W Z : Plane}
    (hU : U ∈ S) (hV : V ∈ S) (hW : W ∈ S) (hZ : Z ∈ S) :
    det2 (U - W) (V - W) * dot2 (U - Z) (V - Z) =
      dot2 (U - W) (V - W) * det2 (U - Z) (V - Z) := by
  have hu : (U - S.center) 0 ^ 2 + (U - S.center) 1 ^ 2 = S.radius ^ 2 := by
    simp only [PiLp.sub_apply]
    rw [← dist_sq_plane_eq, EuclideanGeometry.mem_sphere.mp hU]
  have hv : (V - S.center) 0 ^ 2 + (V - S.center) 1 ^ 2 = S.radius ^ 2 := by
    simp only [PiLp.sub_apply]
    rw [← dist_sq_plane_eq, EuclideanGeometry.mem_sphere.mp hV]
  have hw : (W - S.center) 0 ^ 2 + (W - S.center) 1 ^ 2 = S.radius ^ 2 := by
    simp only [PiLp.sub_apply]
    rw [← dist_sq_plane_eq, EuclideanGeometry.mem_sphere.mp hW]
  have hz : (Z - S.center) 0 ^ 2 + (Z - S.center) 1 ^ 2 = S.radius ^ 2 := by
    simp only [PiLp.sub_apply]
    rw [← dist_sq_plane_eq, EuclideanGeometry.mem_sphere.mp hZ]
  have h1 : U - W = (U - S.center) - (W - S.center) := by abel
  have h2 : V - W = (V - S.center) - (W - S.center) := by abel
  have h3 : U - Z = (U - S.center) - (Z - S.center) := by abel
  have h4 : V - Z = (V - S.center) - (Z - S.center) := by abel
  rw [h1, h2, h3, h4]
  exact circle_inscribed_angle_tan_eq hu hv hw hz (pow_ne_zero 2 hS.ne')

private lemma parallel_from_equal_tan {a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : Plane}
    (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hb₁' : b₁' ≠ 0) (ha₂' : a₂' ≠ 0) (hb₂' : b₂' ≠ 0)
    (htan : det2 a₁ b₁ * dot2 a₂ b₂ = dot2 a₁ b₁ * det2 a₂ b₂)
    (htan' : det2 a₁' b₁' * dot2 a₂' b₂' = dot2 a₁' b₁' * det2 a₂' b₂')
    (hpar_b : det2 b₁' b₁ = 0)
    (hpar_a2 : det2 a₂' a₂ = 0)
    (hpar_b2 : det2 b₂' b₂ = 0) :
    det2 a₁ a₁' = 0 := by
  obtain ⟨kb, hkb_eq⟩ := (det2_eq_zero_iff_exists_smul hb₁).mp hpar_b
  obtain ⟨ka2, hka2_eq⟩ := (det2_eq_zero_iff_exists_smul ha₂).mp hpar_a2
  obtain ⟨kb2, hkb2_eq⟩ := (det2_eq_zero_iff_exists_smul hb₂).mp hpar_b2
  have hkb : kb ≠ 0 := by rintro rfl; exact hb₁' (by simpa using hkb_eq)
  have hka2 : ka2 ≠ 0 := by rintro rfl; exact ha₂' (by simpa using hka2_eq)
  have hkb2 : kb2 ≠ 0 := by rintro rfl; exact hb₂' (by simpa using hkb2_eq)
  have htan2 : det2 a₁' b₁ * dot2 a₂ b₂ = dot2 a₁' b₁ * det2 a₂ b₂ := by
    rw [hkb_eq, hka2_eq, hkb2_eq] at htan'
    simp only [det2_smul_left, det2_smul_right, dot2_smul_left, dot2_smul_right] at htan'
    have hmul : (kb * (ka2 * kb2)) *
        (det2 a₁' b₁ * dot2 a₂ b₂ - dot2 a₁' b₁ * det2 a₂ b₂) = 0 := by
      linear_combination htan'
    have hcoeff : kb * (ka2 * kb2) ≠ 0 := mul_ne_zero hkb (mul_ne_zero hka2 hkb2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoeff)
  have hdiff : (det2 a₁ b₁ * dot2 a₁' b₁ - dot2 a₁ b₁ * det2 a₁' b₁) *
      (dot2 a₂ b₂ ^ 2 + det2 a₂ b₂ ^ 2) = 0 := by
    linear_combination
      (dot2 a₂ b₂ * dot2 a₁' b₁ + det2 a₂ b₂ * det2 a₁' b₁) * htan -
      (dot2 a₂ b₂ * dot2 a₁ b₁ + det2 a₂ b₂ * det2 a₁ b₁) * htan2
  have hnorm2 : dot2 a₂ b₂ ^ 2 + det2 a₂ b₂ ^ 2 ≠ 0 := by
    rw [dot2_sq_add_det2_sq]
    exact mul_ne_zero (plane_ne_zero_iff_coord_sq_ne_zero.mp ha₂)
      (plane_ne_zero_iff_coord_sq_ne_zero.mp hb₂)
  have hrot : det2 a₁ b₁ * dot2 a₁' b₁ - dot2 a₁ b₁ * det2 a₁' b₁ = 0 :=
    (mul_eq_zero.mp hdiff).resolve_right hnorm2
  have hnorm1 : (b₁ 0 ^ 2 + b₁ 1 ^ 2) * det2 a₁ a₁' = 0 := by
    unfold det2 at hrot ⊢
    unfold dot2 at hrot
    linear_combination hrot
  exact (mul_eq_zero.mp hnorm1).resolve_left (plane_ne_zero_iff_coord_sq_ne_zero.mp hb₁)

/-- Van Yzeren's elementary Euclidean similarity proof of Pascal's hexagon theorem for a circle
(`hardconicconstructions_basic.tex`, line 249, `fig:centralprojectofcircle`).
For an inscribed hexagon `A₁A₂A₃A₄A₅A₆` in a circle `S` with opposite-side intersections
`P₁ = A₁A₂ ∩ A₄A₅`, `P₂ = A₂A₃ ∩ A₅A₆`, `P₃ = A₃A₄ ∩ A₆A₁`, and the auxiliary circle `S'`
through `A₃, A₆, P₂` meeting `P₃A₆` at `Q ≠ A₆` and `P₃A₄` at `R ≠ A₃`, we have:
1. `RQ ∥ A₁A₄`, `RP₂ ∥ A₄P₁`, and `P₂Q ∥ P₁A₁`;
2. the central similarity (homothety) centered at `P₃` mapping `Q ↦ A₁` also maps `R ↦ A₄` and
   `P₂ ↦ P₁`;
3. `P₁, P₂, P₃` are collinear. -/
theorem van_yzeren_pascal_circle
    {S S' : EuclideanGeometry.Sphere Plane} (hS : 0 < S.radius) (hS' : 0 < S'.radius)
    {A₁ A₂ A₃ A₄ A₅ A₆ P₁ P₂ P₃ Q R : Plane}
    (hA₁ : A₁ ∈ S) (hA₂ : A₂ ∈ S) (hA₃ : A₃ ∈ S)
    (hA₄ : A₄ ∈ S) (hA₅ : A₅ ∈ S) (hA₆ : A₆ ∈ S)
    (hdistinct : [A₁, A₂, A₃, A₄, A₅, A₆].Pairwise (· ≠ ·))
    (hP₁_12 : P₁ ∈ lineThrough A₁ A₂) (hP₁_45 : P₁ ∈ lineThrough A₄ A₅)
    (hP₂_23 : P₂ ∈ lineThrough A₂ A₃) (hP₂_56 : P₂ ∈ lineThrough A₅ A₆)
    (hP₃_34 : P₃ ∈ lineThrough A₃ A₄) (hP₃_61 : P₃ ∈ lineThrough A₆ A₁)
    (hA₃' : A₃ ∈ S') (hA₆' : A₆ ∈ S') (hP₂' : P₂ ∈ S')
    (hQ' : Q ∈ S') (hQ_line : Q ∈ lineThrough P₃ A₆) (hQA₆ : Q ≠ A₆)
    (hR' : R ∈ S') (hR_line : R ∈ lineThrough P₃ A₄) (hRA₃ : R ≠ A₃)
    (hP₃Q : P₃ ≠ Q) (hP₃R : P₃ ≠ R) (hP₃A₁ : P₃ ≠ A₁) (hP₃A₄ : P₃ ≠ A₄)
    (hP₁A₁ : P₁ ≠ A₁) (hP₁A₄ : P₁ ≠ A₄) :
    (Q - R ∈ (lineThrough A₁ A₄).direction ∧
      R - P₂ ∈ (lineThrough A₄ P₁).direction ∧
      P₂ - Q ∈ (lineThrough P₁ A₁).direction) ∧
    (∃ lam : ℝ, lam ≠ 0 ∧
      AffineMap.homothety P₃ lam Q = A₁ ∧
      AffineMap.homothety P₃ lam R = A₄ ∧
      AffineMap.homothety P₃ lam P₂ = P₁) ∧
    Collinear ℝ ({P₁, P₂, P₃} : Set Plane) := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hdistinct
  rcases hdistinct with ⟨⟨h₁₂, h₁₃, h₁₄, _, h₁₆⟩,
    ⟨h₂₃, h₂₄, _, h₂₆⟩, ⟨h₃₄, h₃₅, h₃₆⟩, ⟨h₄₅, h₄₆⟩, ⟨h₅₆, -⟩⟩
  have hP₃A₆ : P₃ ≠ A₆ := by
    intro h; rw [h] at hP₃_34
    exact not_collinear_three_on_sphere hA₃ hA₄ hA₆ h₃₄ h₃₆ h₄₆ hP₃_34
  have hP₃A₃ : P₃ ≠ A₃ := by
    intro h; rw [h] at hP₃_61
    exact not_collinear_three_on_sphere hA₆ hA₁ hA₃ h₁₆.symm h₃₆.symm h₁₃ hP₃_61
  have hP₂A₆ : P₂ ≠ A₆ := by
    intro h; rw [h] at hP₂_23
    exact not_collinear_three_on_sphere hA₂ hA₃ hA₆ h₂₃ h₂₆ h₃₆ hP₂_23
  have hP₂A₃ : P₂ ≠ A₃ := by
    intro h; rw [h] at hP₂_56
    exact not_collinear_three_on_sphere hA₅ hA₆ hA₃ h₅₆ h₃₅.symm h₃₆.symm hP₂_56
  -- Line collinearities for auxiliary points Q, R, P₂, P₁
  have hQ_A₁A₆ : det2 (A₆ - Q) (A₁ - A₆) = 0 := by
    have hP₃_16 : P₃ ∈ lineThrough A₁ A₆ := by rwa [lineThrough_comm]
    have h1 : det2 (Q - A₆) (A₁ - A₆) = 0 :=
      det2_line_trans h₁₆ hP₃A₆ hP₃_16 hQ_line
    have hsub : A₆ - Q = -(1 : ℝ) • (Q - A₆) := by module
    rw [hsub, det2_smul_left, h1, mul_zero]
  have hQ_A₆A₁ : det2 (A₆ - A₁) (A₆ - Q) = 0 := by
    have hsub : A₆ - A₁ = -(1 : ℝ) • (A₁ - A₆) := by module
    rw [det2_antisymm, hsub, det2_smul_right, hQ_A₁A₆, mul_zero, neg_zero]
  have hR_A₄A₃ : det2 (R - A₃) (A₄ - A₃) = 0 :=
    det2_line_trans_left h₃₄ hP₃A₃ hP₃A₄ hP₃_34 hR_line
  have hR_A₃A₄ : det2 (A₄ - A₃) (R - A₃) = 0 := by
    rw [det2_antisymm, hR_A₄A₃, neg_zero]
  have hA₃R_A₃A₄ : det2 (A₃ - R) (A₃ - A₄) = 0 := by
    have h1 : A₃ - R = -(1 : ℝ) • (R - A₃) := by module
    have h2 : A₃ - A₄ = -(1 : ℝ) • (A₄ - A₃) := by module
    rw [h1, h2, det2_smul_left, det2_smul_right, hR_A₄A₃, mul_zero, mul_zero]
  have hA₃A₄_A₃R : det2 (A₃ - A₄) (A₃ - R) = 0 := by
    rw [det2_antisymm, hA₃R_A₃A₄, neg_zero]
  have hP₂_A₅A₆ : det2 (P₂ - A₆) (A₅ - A₆) = 0 :=
    det2_sub_right_eq_zero_of_mem_lineThrough hP₂_56
  have hP₂_A₆A₅ : det2 (A₅ - A₆) (P₂ - A₆) = 0 := by
    rw [det2_antisymm, hP₂_A₅A₆, neg_zero]
  have hP₂_A₂A₃ : det2 (P₂ - A₃) (A₂ - A₃) = 0 :=
    det2_sub_right_eq_zero_of_mem_lineThrough hP₂_23
  have hP₂_A₃A₂ : det2 (A₂ - A₃) (P₂ - A₃) = 0 := by
    rw [det2_antisymm, hP₂_A₂A₃, neg_zero]
  have hP₁_A₄A₅ : det2 (P₁ - A₄) (A₅ - A₄) = 0 :=
    det2_sub_eq_zero_of_mem_lineThrough hP₁_45
  have hP₁_A₁A₂ : det2 (A₁ - P₁) (A₂ - A₁) = 0 := by
    have h1 : det2 (P₁ - A₁) (A₂ - A₁) = 0 :=
      det2_sub_eq_zero_of_mem_lineThrough hP₁_12
    have hsub : A₁ - P₁ = -(1 : ℝ) • (P₁ - A₁) := by module
    rw [hsub, det2_smul_left, h1, mul_zero]
  -- 1. Three side parallelisms via inscribed angles in S' and S
  have hRQ_par : det2 (R - Q) (A₄ - A₁) = 0 :=
    parallel_from_equal_tan
      (sub_ne_zero.mpr hQA₆.symm) (sub_ne_zero.mpr hRA₃) (sub_ne_zero.mpr h₃₆.symm)
      (sub_ne_zero.mpr h₁₆.symm) (sub_ne_zero.mpr h₃₄.symm) (sub_ne_zero.mpr h₃₆.symm)
      (sphere_inscribed_angle_tan_eq hS' hR' hA₆' hQ' hA₃')
      (sphere_inscribed_angle_tan_eq hS hA₄ hA₆ hA₁ hA₃)
      hQ_A₆A₁ hR_A₃A₄ (det2_self _)
  have hRP₂_par : det2 (P₂ - R) (A₅ - A₄) = 0 :=
    parallel_from_equal_tan
      (sub_ne_zero.mpr hRA₃.symm) (sub_ne_zero.mpr hP₂A₆) (sub_ne_zero.mpr h₃₆)
      (sub_ne_zero.mpr h₃₄) (sub_ne_zero.mpr h₅₆) (sub_ne_zero.mpr h₃₆)
      (sphere_inscribed_angle_tan_eq hS' hP₂' hA₃' hR' hA₆')
      (sphere_inscribed_angle_tan_eq hS hA₅ hA₃ hA₄ hA₆)
      hA₃A₄_A₃R hP₂_A₆A₅ (det2_self _)
  have hP₂Q_par : det2 (P₂ - Q) (A₂ - A₁) = 0 :=
    parallel_from_equal_tan
      (sub_ne_zero.mpr hQA₆.symm) (sub_ne_zero.mpr hP₂A₃) (sub_ne_zero.mpr h₃₆.symm)
      (sub_ne_zero.mpr h₁₆.symm) (sub_ne_zero.mpr h₂₃) (sub_ne_zero.mpr h₃₆.symm)
      (sphere_inscribed_angle_tan_eq hS' hP₂' hA₆' hQ' hA₃')
      (sphere_inscribed_angle_tan_eq hS hA₂ hA₆ hA₁ hA₃)
      hQ_A₆A₁ hP₂_A₃A₂ (det2_self _)
  have hdir_QR : Q - R ∈ (lineThrough A₁ A₄).direction := by
    rw [mem_lineThrough_dir_iff h₁₄]
    have hsub : Q - R = -(1 : ℝ) • (R - Q) := by module
    rw [hsub, det2_smul_left, hRQ_par, mul_zero]
  have hdir_RP₂ : R - P₂ ∈ (lineThrough A₄ P₁).direction := by
    rw [mem_lineThrough_dir_iff hP₁A₄.symm]
    obtain ⟨c, hc⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr h₄₅.symm)).mp hP₁_A₄A₅
    have hsub : R - P₂ = -(1 : ℝ) • (P₂ - R) := by module
    rw [hc, hsub, det2_smul_left, det2_smul_right, hRP₂_par, mul_zero, mul_zero]
  have hdir_P₂Q : P₂ - Q ∈ (lineThrough P₁ A₁).direction := by
    rw [mem_lineThrough_dir_iff hP₁A₁]
    obtain ⟨c, hc⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr h₁₂.symm)).mp hP₁_A₁A₂
    rw [hc, det2_smul_right, hP₂Q_par, mul_zero]
  -- 2. Central similarity centered at P₃ sending (Q, R, P₂) ↦ (A₁, A₄, P₁)
  have hdet_QA₁ : det2 (A₁ - P₃) (Q - P₃) = 0 := by
    have h1 : det2 (Q - P₃) (A₆ - P₃) = 0 := det2_sub_eq_zero_of_mem_lineThrough hQ_line
    have h2 : det2 (A₁ - P₃) (A₆ - P₃) = 0 := by
      have h0 : det2 (P₃ - A₆) (A₁ - A₆) = 0 := det2_sub_eq_zero_of_mem_lineThrough hP₃_61
      have : A₁ - P₃ = (A₁ - A₆) - (P₃ - A₆) := by abel
      rw [this]
      unfold det2 at h0 ⊢
      simp only [PiLp.sub_apply] at h0 ⊢
      linear_combination h0
    obtain ⟨c1, hc1⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr hP₃A₆.symm)).mp h1
    obtain ⟨c2, hc2⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr hP₃A₆.symm)).mp h2
    rw [hc1, hc2, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
  have hdet_RA₄ : det2 (A₄ - P₃) (R - P₃) = 0 := by
    have h1 : det2 (R - P₃) (A₄ - P₃) = 0 := det2_sub_eq_zero_of_mem_lineThrough hR_line
    rw [det2_antisymm, h1, neg_zero]
  obtain ⟨lam, hlam_eq⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr hP₃Q.symm)).mp hdet_QA₁
  obtain ⟨mu, hmu_eq⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr hP₃R.symm)).mp hdet_RA₄
  have hlam : lam ≠ 0 := by
    rintro rfl
    exact hP₃A₁ (sub_eq_zero.mp (by simpa using hlam_eq)).symm
  have hlam_mu : lam = mu := by
    have hdiff_eq : A₁ - A₄ = lam • (Q - R) + (lam - mu) • (R - P₃) := by
      have : A₁ - A₄ = (A₁ - P₃) - (A₄ - P₃) := by abel
      rw [this, hlam_eq, hmu_eq]
      module
    have hpar_diff : det2 (A₁ - A₄) (Q - R) = 0 := by
      have h1 : A₁ - A₄ = -(1 : ℝ) • (A₄ - A₁) := by module
      have h2 : Q - R = -(1 : ℝ) • (R - Q) := by module
      rw [h1, h2, det2_smul_left, det2_smul_right, det2_antisymm, hRQ_par]
      ring
    rw [hdiff_eq] at hpar_diff
    have hlin : (lam - mu) * det2 (R - P₃) (Q - R) = 0 := by
      unfold det2 at hpar_diff ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hpar_diff
      linear_combination hpar_diff
    rcases mul_eq_zero.mp hlin with hsub0 | hcol_P₃QR
    · exact sub_eq_zero.mp hsub0
    · exfalso
      have hRP₃_QR : det2 (R - P₃) (Q - P₃) = 0 := by
        have : Q - P₃ = (Q - R) + (R - P₃) := by abel
        rw [this]
        unfold det2 at hcol_P₃QR ⊢
        simp only [PiLp.add_apply] at hcol_P₃QR ⊢
        linear_combination hcol_P₃QR
      obtain ⟨cQR, hcQR⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr hP₃Q.symm)).mp hRP₃_QR
      have hA₄_16 : A₄ ∈ lineThrough A₁ A₆ := by
        apply mem_lineThrough_of_det2_eq_zero h₁₆
        have hQP₃_16 : det2 (Q - P₃) (A₆ - A₁) = 0 := by
          have : Q - P₃ = (Q - A₆) - (P₃ - A₆) := by abel
          have hP₃_16 : det2 (P₃ - A₆) (A₆ - A₁) = 0 := by
            have htmp := det2_sub_eq_zero_of_mem_lineThrough hP₃_61
            have : A₁ - A₆ = -(1 : ℝ) • (A₆ - A₁) := by module
            rw [this, det2_smul_right] at htmp
            linarith
          rw [this]
          unfold det2 at hQ_A₁A₆ hP₃_16 ⊢
          simp only [PiLp.sub_apply] at hQ_A₁A₆ hP₃_16 ⊢
          linear_combination hQ_A₁A₆ - hP₃_16
        have hA₄P₃_16 : det2 (A₄ - P₃) (A₆ - A₁) = 0 := by
          rw [hmu_eq, hcQR, smul_smul, det2_smul_left, hQP₃_16, mul_zero]
        have hP₃A₁_16 : det2 (P₃ - A₁) (A₆ - A₁) = 0 := by
          rw [lineThrough_comm] at hP₃_61
          exact det2_sub_eq_zero_of_mem_lineThrough hP₃_61
        have : A₄ - A₁ = (A₄ - P₃) + (P₃ - A₁) := by abel
        rw [this]
        unfold det2 at hA₄P₃_16 hP₃A₁_16 ⊢
        simp only [PiLp.add_apply] at hA₄P₃_16 hP₃A₁_16 ⊢
        linear_combination hA₄P₃_16 + hP₃A₁_16
      exact not_collinear_three_on_sphere hA₁ hA₆ hA₄ h₁₆ h₁₄ h₄₆.symm hA₄_16
  subst hlam_mu
  have hhomQ : AffineMap.homothety P₃ lam Q = A₁ := by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, ← hlam_eq]
    abel
  have hhomR : AffineMap.homothety P₃ lam R = A₄ := by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, ← hmu_eq]
    abel
  set P₁' : Plane := AffineMap.homothety P₃ lam P₂
  have hP₁'_eq : P₁' = P₁ := by
    have hP₁'_A₄ : P₁' - A₄ = lam • (P₂ - R) := by
      have : P₁' - A₄ = (P₁' - P₃) - (A₄ - P₃) := by abel
      rw [this, show P₁' - P₃ = lam • (P₂ - P₃) by
        simp [P₁', AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add], hmu_eq]
      module
    have hP₁'_A₁ : P₁' - A₁ = lam • (P₂ - Q) := by
      have : P₁' - A₁ = (P₁' - P₃) - (A₁ - P₃) := by abel
      rw [this, show P₁' - P₃ = lam • (P₂ - P₃) by
        simp [P₁', AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add], hlam_eq]
      module
    have hdet1 : det2 (P₁' - P₁) (A₄ - P₁) = 0 := by
      have hdir1 : det2 (R - P₂) (P₁ - A₄) = 0 := (mem_lineThrough_dir_iff hP₁A₄.symm).mp hdir_RP₂
      have h1 : det2 (P₁' - A₄) (A₄ - P₁) = 0 := by
        rw [hP₁'_A₄, det2_smul_left]
        have : P₂ - R = -(1 : ℝ) • (R - P₂) := by module
        have : A₄ - P₁ = -(1 : ℝ) • (P₁ - A₄) := by module
        rw [‹P₂ - R = _›, ‹A₄ - P₁ = _›, det2_smul_left, det2_smul_right, hdir1]
        ring
      have : P₁' - P₁ = (P₁' - A₄) + (A₄ - P₁) := by abel
      rw [this]
      unfold det2 at h1 ⊢
      simp only [PiLp.add_apply] at h1 ⊢
      linear_combination h1
    have hdet2 : det2 (P₁' - P₁) (A₁ - P₁) = 0 := by
      have hdir2 : det2 (P₂ - Q) (A₁ - P₁) = 0 := (mem_lineThrough_dir_iff hP₁A₁).mp hdir_P₂Q
      have h1 : det2 (P₁' - A₁) (A₁ - P₁) = 0 := by
        rw [hP₁'_A₁, det2_smul_left, hdir2, mul_zero]
      have : P₁' - P₁ = (P₁' - A₁) + (A₁ - P₁) := by abel
      rw [this]
      unfold det2 at h1 ⊢
      simp only [PiLp.add_apply] at h1 ⊢
      linear_combination h1
    by_contra hne
    obtain ⟨c1, hc1⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr hP₁A₄.symm)).mp hdet1
    obtain ⟨c2, hc2⟩ := (det2_eq_zero_iff_exists_smul (sub_ne_zero.mpr hP₁A₁.symm)).mp hdet2
    have hc1_0 : c1 ≠ 0 := by rintro rfl; exact hne (sub_eq_zero.mp (by simpa using hc1))
    have hc2_0 : c2 ≠ 0 := by rintro rfl; exact hne (sub_eq_zero.mp (by simpa using hc2))
    have hA₄_12 : A₄ ∈ lineThrough A₁ A₂ := by
      apply mem_lineThrough_of_det2_eq_zero h₁₂
      have hA₄P₁_12 : det2 (A₄ - P₁) (A₂ - A₁) = 0 := by
        have hstep : c1 • (A₄ - P₁) = c2 • (A₁ - P₁) := hc1.symm.trans hc2
        have hdet_eq : det2 (c1 • (A₄ - P₁)) (A₂ - A₁) = det2 (c2 • (A₁ - P₁)) (A₂ - A₁) :=
          congrArg (fun x ↦ det2 x (A₂ - A₁)) hstep
        rw [det2_smul_left, det2_smul_left, hP₁_A₁A₂, mul_zero] at hdet_eq
        exact (mul_eq_zero.mp hdet_eq).resolve_left hc1_0
      have : A₄ - A₁ = (A₄ - P₁) - (A₁ - P₁) := by abel
      rw [this]
      unfold det2 at hA₄P₁_12 hP₁_A₁A₂ ⊢
      simp only [PiLp.sub_apply] at hA₄P₁_12 hP₁_A₁A₂ ⊢
      linear_combination hA₄P₁_12 - hP₁_A₁A₂
    exact not_collinear_three_on_sphere hA₁ hA₂ hA₄ h₁₂ h₁₄ h₂₄ hA₄_12
  have hcol : Collinear ℝ ({P₁, P₂, P₃} : Set Plane) := by
    have hmem : P₁ ∈ line[ℝ, P₃, P₂] := by
      rw [← hP₁'_eq]
      change AffineMap.homothety P₃ lam P₂ ∈ affineSpan ℝ ({P₃, P₂} : Set Plane)
      rw [AffineMap.homothety_eq_lineMap]
      exact AffineMap.lineMap_mem_affineSpan_pair lam P₃ P₂
    have h132 := collinear_insert_of_mem_affineSpan_pair hmem
    rwa [Set.pair_comm P₂ P₃]
  exact ⟨⟨hdir_QR, hdir_RP₂, hdir_P₂Q⟩, ⟨lam, hlam, hhomQ, hhomR, hP₁'_eq⟩, hcol⟩

/-! ### Part 2: Central Projection on a Cone Between Two Intersecting Planes -/

private lemma mem_affineSpan_pair_of_generator_proj
    {O A₁ A₂ C₁ C₂ P : Space3} {β : AffineSubspace ℝ Space3}
    (hOβ : O ∉ β) (hC₁ : C₁ ∈ β) (hC₂ : C₂ ∈ β) (hPβ : P ∈ β)
    (hgen₁ : C₁ ∈ affineSpan ℝ ({O, A₁} : Set Space3)) (hC₁O : C₁ ≠ O)
    (hgen₂ : C₂ ∈ affineSpan ℝ ({O, A₂} : Set Space3)) (hC₂O : C₂ ≠ O)
    (hP12 : P ∈ affineSpan ℝ ({A₁, A₂} : Set Space3)) :
    P ∈ affineSpan ℝ ({C₁, C₂} : Set Space3) := by
  have hmem_line : ∀ (X Y Z : Space3), Z ∈ affineSpan ℝ ({X, Y} : Set Space3) →
      ∃ t : ℝ, Z = AffineMap.lineMap X Y t := by
    intro X Y Z hZ
    have hle : affineSpan ℝ ({X, Y} : Set Space3) ≤ AffineSubspace.mk' X (ℝ ∙ (Y -ᵥ X)) := by
      refine affineSpan_le.mpr ?_
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hwX | hwY
      · rw [hwX]; exact AffineSubspace.self_mem_mk' _ _
      · rw [hwY]; exact AffineSubspace.mem_mk'.mpr (Submodule.mem_span_singleton_self _)
    rcases Submodule.mem_span_singleton.mp (AffineSubspace.mem_mk'.mp (hle hZ)) with ⟨t, ht⟩
    exact ⟨t, by rw [AffineMap.lineMap_apply, ht, vsub_vadd]⟩
  obtain ⟨t₁, ht₁⟩ := hmem_line _ _ _ hgen₁
  obtain ⟨t₂, ht₂⟩ := hmem_line _ _ _ hgen₂
  obtain ⟨s, hs⟩ := hmem_line _ _ _ hP12
  have ht₁_ne : t₁ ≠ 0 := by
    rintro rfl; apply hC₁O; simp [ht₁]
  have ht₂_ne : t₂ ≠ 0 := by
    rintro rfl; apply hC₂O; simp [ht₂]
  have hC₁_sub : C₁ - O = t₁ • (A₁ - O) := by
    rw [ht₁, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; abel
  have hC₂_sub : C₂ - O = t₂ • (A₂ - O) := by
    rw [ht₂, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; abel
  have hP_sub : P - O = ((1 - s) / t₁) • (C₁ - O) + (s / t₂) • (C₂ - O) := by
    have hPs : P - O = (1 - s) • (A₁ - O) + s • (A₂ - O) := by
      rw [hs, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
    rw [hPs, hC₁_sub, hC₂_sub, smul_smul, smul_smul,
      div_mul_cancel₀ _ ht₁_ne, div_mul_cancel₀ _ ht₂_ne]
  set u := (1 - s) / t₁
  set v := s / t₂
  have hsum : u + v = 1 := by
    by_contra hne
    have hvec : (u + v - 1) • (C₁ - O) = (P - C₁) - v • (C₂ - C₁) := by
      have : P - C₁ = (P - O) - (C₁ - O) := by abel
      rw [this, hP_sub]
      module
    have hdir : (u + v - 1) • (C₁ - O) ∈ β.direction := by
      rw [hvec]
      exact Submodule.sub_mem _ (AffineSubspace.vsub_mem_direction hPβ hC₁)
        (Submodule.smul_mem _ v (AffineSubspace.vsub_mem_direction hC₂ hC₁))
    have hC₁O_dir : C₁ - O ∈ β.direction := by
      have hinv := Submodule.smul_mem β.direction (u + v - 1)⁻¹ hdir
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hinv
      exact hinv
    have hO_mem : O ∈ β := by
      have : O = -(C₁ - O) +ᵥ C₁ := by simp [vadd_eq_add]
      rw [this]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.neg_mem _ hC₁O_dir) hC₁
    exact hOβ hO_mem
  have hP_eq : P = AffineMap.lineMap C₁ C₂ v := by
    have : P = O + (P - O) := by abel
    rw [this, hP_sub, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have hu : u = 1 - v := by linarith
    rw [hu]
    module
  rw [hP_eq]
  exact AffineMap.lineMap_mem_affineSpan_pair v C₁ C₂

/-- Central projection of a hexagon `A₁…A₆` in plane `α` from cone apex `O` onto plane `β`
(`hardconicconstructions_basic.tex`, line 249, `fig:centralprojectofcircle`).
If `m = α ⊓ β` is a line (`finrank = 1`) containing the opposite-side intersections
`P₁, P₂, P₃` of `A₁…A₆`, and `Cᵢ ∈ OAᵢ ∩ β`, then the opposite sides of `C₁…C₆` meet at the
same points `P₁, P₂, P₃` on the Pascal line `m`. -/
theorem pascal_cone_central_projection
    {O : Space3} {α β : AffineSubspace ℝ Space3}
    (hOβ : O ∉ β)
    (hm : Module.finrank ℝ (α ⊓ β).direction = 1)
    {A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ P₁ P₂ P₃ : Space3}
    (hC₁ : C₁ ∈ β) (hC₂ : C₂ ∈ β) (hC₃ : C₃ ∈ β)
    (hC₄ : C₄ ∈ β) (hC₅ : C₅ ∈ β) (hC₆ : C₆ ∈ β)
    (hgen₁ : C₁ ∈ affineSpan ℝ ({O, A₁} : Set Space3)) (hC₁O : C₁ ≠ O)
    (hgen₂ : C₂ ∈ affineSpan ℝ ({O, A₂} : Set Space3)) (hC₂O : C₂ ≠ O)
    (hgen₃ : C₃ ∈ affineSpan ℝ ({O, A₃} : Set Space3)) (hC₃O : C₃ ≠ O)
    (hgen₄ : C₄ ∈ affineSpan ℝ ({O, A₄} : Set Space3)) (hC₄O : C₄ ≠ O)
    (hgen₅ : C₅ ∈ affineSpan ℝ ({O, A₅} : Set Space3)) (hC₅O : C₅ ≠ O)
    (hgen₆ : C₆ ∈ affineSpan ℝ ({O, A₆} : Set Space3)) (hC₆O : C₆ ≠ O)
    (hP₁m : P₁ ∈ α ⊓ β) (hP₂m : P₂ ∈ α ⊓ β) (hP₃m : P₃ ∈ α ⊓ β)
    (hP₁_12 : P₁ ∈ affineSpan ℝ ({A₁, A₂} : Set Space3))
    (hP₁_45 : P₁ ∈ affineSpan ℝ ({A₄, A₅} : Set Space3))
    (hP₂_23 : P₂ ∈ affineSpan ℝ ({A₂, A₃} : Set Space3))
    (hP₂_56 : P₂ ∈ affineSpan ℝ ({A₅, A₆} : Set Space3))
    (hP₃_34 : P₃ ∈ affineSpan ℝ ({A₃, A₄} : Set Space3))
    (hP₃_61 : P₃ ∈ affineSpan ℝ ({A₆, A₁} : Set Space3)) :
    (P₁ ∈ affineSpan ℝ ({C₁, C₂} : Set Space3) ∧ P₁ ∈ affineSpan ℝ ({C₄, C₅} : Set Space3)) ∧
    (P₂ ∈ affineSpan ℝ ({C₂, C₃} : Set Space3) ∧ P₂ ∈ affineSpan ℝ ({C₅, C₆} : Set Space3)) ∧
    (P₃ ∈ affineSpan ℝ ({C₃, C₄} : Set Space3) ∧ P₃ ∈ affineSpan ℝ ({C₆, C₁} : Set Space3)) ∧
    Collinear ℝ ({P₁, P₂, P₃} : Set Space3) := by
  have hP₁β : P₁ ∈ β := hP₁m.2
  have hP₂β : P₂ ∈ β := hP₂m.2
  have hP₃β : P₃ ∈ β := hP₃m.2
  refine ⟨⟨mem_affineSpan_pair_of_generator_proj hOβ hC₁ hC₂ hP₁β hgen₁ hC₁O hgen₂ hC₂O hP₁_12,
      mem_affineSpan_pair_of_generator_proj hOβ hC₄ hC₅ hP₁β hgen₄ hC₄O hgen₅ hC₅O hP₁_45⟩,
    ⟨mem_affineSpan_pair_of_generator_proj hOβ hC₂ hC₃ hP₂β hgen₂ hC₂O hgen₃ hC₃O hP₂_23,
      mem_affineSpan_pair_of_generator_proj hOβ hC₅ hC₆ hP₂β hgen₅ hC₅O hgen₆ hC₆O hP₂_56⟩,
    ⟨mem_affineSpan_pair_of_generator_proj hOβ hC₃ hC₄ hP₃β hgen₃ hC₃O hgen₄ hC₄O hP₃_34,
      mem_affineSpan_pair_of_generator_proj hOβ hC₆ hC₁ hP₃β hgen₆ hC₆O hgen₁ hC₁O hP₃_61⟩,
    ?_⟩
  have hsub : ({P₁, P₂, P₃} : Set Space3) ⊆ (α ⊓ β : AffineSubspace ℝ Space3) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hle : vectorSpan ℝ ({P₁, P₂, P₃} : Set Space3) ≤ (α ⊓ β).direction := by
    rw [← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.mpr hsub)
  have hfin : Module.finrank ℝ (vectorSpan ℝ ({P₁, P₂, P₃} : Set Space3)) ≤ 1 := by
    calc Module.finrank ℝ (vectorSpan ℝ ({P₁, P₂, P₃} : Set Space3))
      _ ≤ Module.finrank ℝ (α ⊓ β).direction := Submodule.finrank_mono hle
      _ = 1 := hm
  exact collinear_iff_finrank_le_one.mpr hfin

/-! ### Part 3: Realization of Canonical Conic Sections as Cone Slices -/

/-- Right circular cone `{p : Space3 | p 0 ^ 2 + p 1 ^ 2 = k ^ 2 * p 2 ^ 2}` with apex `0` and
slope parameter `k`. -/
def circularCone (k : ℝ) : Set Space3 :=
  {p | p 0 ^ 2 + p 1 ^ 2 = k ^ 2 * p 2 ^ 2}

theorem circularCone_def (k : ℝ) :
    circularCone k = {p : Space3 | p 0 ^ 2 + p 1 ^ 2 = k ^ 2 * p 2 ^ 2} := by
  unfold circularCone; rfl

@[simp]
theorem mem_circularCone_iff {k : ℝ} {p : Space3} :
    p ∈ circularCone k ↔ p 0 ^ 2 + p 1 ^ 2 = k ^ 2 * p 2 ^ 2 := by
  unfold circularCone; rfl

/-- Predicate asserting that `S : Set Plane` is realized as an affine-isometric plane slice of
a right circular cone `circularCone k` (`0 < k`) by a plane in `Space3` not passing through the
apex `0`. -/
def IsIsometricCircularConeSlice (S : Set Plane) : Prop :=
  ∃ (k : ℝ) (φ : Plane →ᵃ[ℝ] Space3),
    0 < k ∧ (∀ P Q : Plane, dist (φ P) (φ Q) = dist P Q) ∧
      (0 : Space3) ∉ AffineSubspace.map φ ⊤ ∧
      ∀ P : Plane, φ P ∈ circularCone k ↔ P ∈ S

theorem isIsometricCircularConeSlice_def (S : Set Plane) :
    IsIsometricCircularConeSlice S ↔
      ∃ (k : ℝ) (φ : Plane →ᵃ[ℝ] Space3),
        0 < k ∧ (∀ P Q : Plane, dist (φ P) (φ Q) = dist P Q) ∧
          (0 : Space3) ∉ AffineSubspace.map φ ⊤ ∧
          ∀ P : Plane, φ P ∈ circularCone k ↔ P ∈ S := by
  unfold IsIsometricCircularConeSlice; rfl

private noncomputable def affineEmbed3 (p₀ e₁ e₂ : Space3) : Plane →ᵃ[ℝ] Space3 where
  toFun P := p₀ + P 0 • e₁ + P 1 • e₂
  linear :=
    { toFun := fun v ↦ v 0 • e₁ + v 1 • e₂
      map_add' := fun v w ↦ by simp only [PiLp.add_apply]; module
      map_smul' := fun r v ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  map_vadd' P v := by
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply]
    module

private lemma dist_affineEmbed3_eq_of_orthonormal {p₀ e₁ e₂ : Space3}
    (h1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1)
    (h2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 = 1)
    (h12 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 = 0)
    (P Q : Plane) :
    dist (affineEmbed3 p₀ e₁ e₂ P) (affineEmbed3 p₀ e₁ e₂ Q) = dist P Q := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖affineEmbed3 p₀ e₁ e₂ P - affineEmbed3 p₀ e₁ e₂ Q‖ ^ 2 = ‖P - Q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, norm_sq_plane_eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      affineEmbed3, AffineMap.coe_mk, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    linear_combination (P 0 - Q 0) ^ 2 * h1 + (P 1 - Q 1) ^ 2 * h2 +
      2 * (P 0 - Q 0) * (P 1 - Q 1) * h12
  nlinarith [norm_nonneg (affineEmbed3 p₀ e₁ e₂ P - affineEmbed3 p₀ e₁ e₂ Q), norm_nonneg (P - Q)]

/-- Every canonical ellipse `x^2 / a^2 + y^2 / b^2 = 1` (`0 < b ≤ a`) is realized as an
affine-isometric plane slice of a right circular cone (`k = 1`). -/
theorem cone_slice_realizes_ellipse {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    IsIsometricCircularConeSlice {P : Plane | (P 0) ^ 2 / a ^ 2 + (P 1) ^ 2 / b ^ 2 = 1} := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
  have hnum1 : 0 ≤ (a ^ 2 + b ^ 2) / (2 * a ^ 2) := by positivity
  have hnum2 : 0 ≤ (a ^ 2 - b ^ 2) / (2 * a ^ 2) := by
    have : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
    positivity
  set c := Real.sqrt ((a ^ 2 + b ^ 2) / (2 * a ^ 2))
  set s := Real.sqrt ((a ^ 2 - b ^ 2) / (2 * a ^ 2))
  have hc2 : c ^ 2 = (a ^ 2 + b ^ 2) / (2 * a ^ 2) := Real.sq_sqrt hnum1
  have hs2 : s ^ 2 = (a ^ 2 - b ^ 2) / (2 * a ^ 2) := Real.sq_sqrt hnum2
  let p₀ : Space3 := mkSpace3 (a * s) 0 (a * c)
  let e₁ : Space3 := mkSpace3 c 0 s
  let e₂ : Space3 := mkSpace3 0 1 0
  refine ⟨1, affineEmbed3 p₀ e₁ e₂, one_pos, ?_, ?_, ?_⟩
  · refine dist_affineEmbed3_eq_of_orthonormal ?_ ?_ ?_
    · simp only [e₁, mkSpace3_apply_zero, mkSpace3_apply_one, mkSpace3_apply_two]
      rw [hc2, hs2]; field_simp [ha2]; ring
    · simp [e₂]
    · simp [e₁, e₂]
  · intro h0
    rw [AffineSubspace.mem_map] at h0
    rcases h0 with ⟨P, -, hP⟩
    have h0eq := congrArg (fun q : Space3 ↦ s * q 0 - c * q 2) hP
    simp only [affineEmbed3, AffineMap.coe_mk, p₀, e₁, e₂, PiLp.add_apply, PiLp.smul_apply,
      mkSpace3_apply_zero, mkSpace3_apply_two, smul_eq_mul, PiLp.zero_apply] at h0eq
    have hdiff : s ^ 2 - c ^ 2 = -b ^ 2 / a ^ 2 := by
      rw [hs2, hc2]; field_simp [ha2]; ring
    have hval : a * (s ^ 2 - c ^ 2) = 0 := by linear_combination h0eq
    rw [hdiff] at hval
    have hb2_zero : b ^ 2 = 0 := by
      field_simp [ha.ne'] at hval
      linarith
    exact hb2 hb2_zero
  · intro P
    simp only [mem_circularCone_iff, one_pow, one_mul, Set.mem_ofPred_eq, affineEmbed3,
      AffineMap.coe_mk, p₀, e₁, e₂, PiLp.add_apply, PiLp.smul_apply, mkSpace3_apply_zero,
      mkSpace3_apply_one, mkSpace3_apply_two, smul_eq_mul]
    have hrel : (a * s + P 0 * c) ^ 2 + P 1 ^ 2 - (a * c + P 0 * s) ^ 2 =
        b ^ 2 * ((P 0) ^ 2 / a ^ 2 + (P 1) ^ 2 / b ^ 2 - 1) := by
      have hid : (a * s + P 0 * c) ^ 2 + P 1 ^ 2 - (a * c + P 0 * s) ^ 2 =
          (c ^ 2 - s ^ 2) * (P 0) ^ 2 + (P 1) ^ 2 + a ^ 2 * (s ^ 2 - c ^ 2) := by ring
      rw [hid, hc2, hs2]
      field_simp [ha2, hb2]
      ring
    constructor
    · intro hcone
      have h0 : b ^ 2 * ((P 0) ^ 2 / a ^ 2 + (P 1) ^ 2 / b ^ 2 - 1) = 0 := by
        linarith [hcone, hrel]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hb2)
    · intro hell
      have hell0 : (P 0) ^ 2 / a ^ 2 + (P 1) ^ 2 / b ^ 2 - 1 = 0 := sub_eq_zero.mpr hell
      rw [hell0, mul_zero] at hrel
      linarith

/-- Every canonical parabola `y^2 = 4 * p * x` (`0 < p`) is realized as an affine-isometric plane
slice of a right circular cone (`k = 1`). -/
theorem cone_slice_realizes_parabola {p : ℝ} (hp : 0 < p) :
    IsIsometricCircularConeSlice {P : Plane | (P 1) ^ 2 = 4 * p * P 0} := by
  set r2 := Real.sqrt 2
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_ne : r2 ≠ 0 := by
    intro h; rw [h] at hr2_sq; norm_num at hr2_sq
  let p₀ : Space3 := mkSpace3 (-r2 * p) 0 (r2 * p)
  let e₁ : Space3 := mkSpace3 (1 / r2) 0 (1 / r2)
  let e₂ : Space3 := mkSpace3 0 1 0
  refine ⟨1, affineEmbed3 p₀ e₁ e₂, one_pos, ?_, ?_, ?_⟩
  · refine dist_affineEmbed3_eq_of_orthonormal ?_ ?_ ?_
    · simp only [e₁, mkSpace3_apply_zero, mkSpace3_apply_one, mkSpace3_apply_two]
      field_simp [hr2_ne]; linarith
    · simp [e₂]
    · simp [e₁, e₂]
  · intro h0
    rw [AffineSubspace.mem_map] at h0
    rcases h0 with ⟨P, -, hP⟩
    have h0eq := congrArg (fun q : Space3 ↦ q 0 - q 2) hP
    simp only [affineEmbed3, AffineMap.coe_mk, p₀, e₁, e₂, PiLp.add_apply, PiLp.smul_apply,
      mkSpace3_apply_zero, mkSpace3_apply_two, smul_eq_mul, PiLp.zero_apply] at h0eq
    have : -2 * r2 * p = 0 := by linear_combination h0eq
    exact mul_ne_zero (mul_ne_zero (by norm_num) hr2_ne) hp.ne' this
  · intro P
    simp only [mem_circularCone_iff, one_pow, one_mul, Set.mem_ofPred_eq, affineEmbed3,
      AffineMap.coe_mk, p₀, e₁, e₂, PiLp.add_apply, PiLp.smul_apply, mkSpace3_apply_zero,
      mkSpace3_apply_one, mkSpace3_apply_two, smul_eq_mul]
    have hrel : (-r2 * p + P 0 * (1 / r2)) ^ 2 + P 1 ^ 2 - (r2 * p + P 0 * (1 / r2)) ^ 2 =
        (P 1) ^ 2 - 4 * p * P 0 := by
      have hid : (-r2 * p + P 0 * (1 / r2)) ^ 2 + P 1 ^ 2 - (r2 * p + P 0 * (1 / r2)) ^ 2 =
          (P 1) ^ 2 - 4 * p * P 0 * (r2 * (1 / r2)) := by ring
      have hone : r2 * (1 / r2) = 1 := mul_one_div_cancel hr2_ne
      rw [hid, hone, mul_one]
    constructor
    · intro hcone; linarith [hcone, hrel]
    · intro hpar; linarith [hpar, hrel]

/-- Every canonical hyperbola `x^2 / a^2 - y^2 / b^2 = 1` (`0 < a`, `0 < b`) is realized as an
affine-isometric plane slice of the right circular cone `circularCone (b / a)` via the isometric
embedding `(x, y) ↦ (b, y, x)`. -/
theorem cone_slice_realizes_hyperbola {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsIsometricCircularConeSlice {P : Plane | (P 0) ^ 2 / a ^ 2 - (P 1) ^ 2 / b ^ 2 = 1} := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
  let p₀ : Space3 := mkSpace3 b 0 0
  let e₁ : Space3 := mkSpace3 0 0 1
  let e₂ : Space3 := mkSpace3 0 1 0
  refine ⟨b / a, affineEmbed3 p₀ e₁ e₂, div_pos hb ha, ?_, ?_, ?_⟩
  · exact dist_affineEmbed3_eq_of_orthonormal (by simp [e₁]) (by simp [e₂]) (by simp [e₁, e₂])
  · intro h0
    rw [AffineSubspace.mem_map] at h0
    rcases h0 with ⟨P, -, hP⟩
    have h0eq := congrArg (fun q : Space3 ↦ q 0) hP
    simp only [affineEmbed3, AffineMap.coe_mk, p₀, e₁, e₂, PiLp.add_apply, PiLp.smul_apply,
      mkSpace3_apply_zero, smul_eq_mul, mul_zero, add_zero, PiLp.zero_apply] at h0eq
    exact hb.ne' h0eq
  · intro P
    simp only [mem_circularCone_iff, Set.mem_ofPred_eq, affineEmbed3, AffineMap.coe_mk,
      p₀, e₁, e₂, PiLp.add_apply, PiLp.smul_apply, mkSpace3_apply_zero, mkSpace3_apply_one,
      mkSpace3_apply_two, smul_eq_mul]
    have hrel : (b + P 0 * 0 + P 1 * 0) ^ 2 + (0 + P 0 * 0 + P 1 * 1) ^ 2 -
        (b / a) ^ 2 * (0 + P 0 * 1 + P 1 * 0) ^ 2 =
        -b ^ 2 * ((P 0) ^ 2 / a ^ 2 - (P 1) ^ 2 / b ^ 2 - 1) := by
      field_simp [ha2, hb2]; ring
    constructor
    · intro hcone
      have h0 : -b ^ 2 * ((P 0) ^ 2 / a ^ 2 - (P 1) ^ 2 / b ^ 2 - 1) = 0 := by
        linarith [hcone, hrel]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hb2))
    · intro hhyp
      have hhyp0 : (P 0) ^ 2 / a ^ 2 - (P 1) ^ 2 / b ^ 2 - 1 = 0 := sub_eq_zero.mpr hhyp
      rw [hhyp0, mul_zero] at hrel
      linarith

/-- Every canonical ellipse, parabola, and hyperbola is realized as an affine-isometric plane
slice of a right circular cone (`hardconicconstructions_basic.tex`, line 249). -/
theorem cone_slice_realizes_conic :
    (∀ {a b : ℝ}, 0 < b → b ≤ a →
      IsIsometricCircularConeSlice {P : Plane | (P 0) ^ 2 / a ^ 2 + (P 1) ^ 2 / b ^ 2 = 1}) ∧
    (∀ {p : ℝ}, 0 < p →
      IsIsometricCircularConeSlice {P : Plane | (P 1) ^ 2 = 4 * p * P 0}) ∧
    (∀ {a b : ℝ}, 0 < a → 0 < b →
      IsIsometricCircularConeSlice {P : Plane | (P 0) ^ 2 / a ^ 2 - (P 1) ^ 2 / b ^ 2 = 1}) :=
  ⟨fun hb hba ↦ cone_slice_realizes_ellipse hb hba,
   fun hp ↦ cone_slice_realizes_parabola hp,
   fun ha hb ↦ cone_slice_realizes_hyperbola ha hb⟩

/-! ### Part 4: Pascal's Theorem for General Non-Degenerate Quadratic Conics -/

private noncomputable def quadraticProjMatrix (q : QuadraticConic) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2 * q.A, q.B, q.D], ![q.B, 2 * q.C, q.E], ![q.D, q.E, 2 * q.F]]

private lemma quadraticProjMatrix_isSymm (q : QuadraticConic) :
    (quadraticProjMatrix q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quadraticProjMatrix]

private lemma quadraticProjMatrix_det (q : QuadraticConic) :
    (quadraticProjMatrix q).det = 2 * q.det3 := by
  simp [quadraticProjMatrix, Matrix.det_fin_three, QuadraticConic.det3_apply]
  ring

private lemma isOnConic_quadraticProjMatrix_iff (q : QuadraticConic) (P : Plane) :
    EuclideanGeometry.IsOnConic (quadraticProjMatrix q) (EuclideanGeometry.affineToProj P) ↔
      P ∈ q.locus := by
  rw [EuclideanGeometry.isOnConic_iff, QuadraticConic.mem_locus_iff, QuadraticConic.eval_apply]
  have hdot : dotProduct (EuclideanGeometry.affineToProj P)
      ((quadraticProjMatrix q).mulVec (EuclideanGeometry.affineToProj P)) =
      2 * (q.A * (P 0) ^ 2 + q.B * (P 0) * (P 1) + q.C * (P 1) ^ 2 +
        q.D * (P 0) + q.E * (P 1) + q.F) := by
    simp [quadraticProjMatrix, EuclideanGeometry.affineToProj_def, dotProduct,
      Matrix.mulVec, Fin.sum_univ_three]
    ring
  rw [hdot]
  constructor
  · intro h; linarith
  · intro h; linarith

private lemma dotProduct_cross_affineToProj_eq_zero {A B P : Plane}
    (hP : P ∈ lineThrough A B) :
    dotProduct (crossProduct (EuclideanGeometry.affineToProj A) (EuclideanGeometry.affineToProj B))
      (EuclideanGeometry.affineToProj P) = 0 := by
  rcases mem_lineThrough_iff.mp hP with ⟨t, rfl⟩
  simp [EuclideanGeometry.affineToProj_def, AffineMap.lineMap_apply, vadd_eq_add,
    vsub_eq_sub, dotProduct, crossProduct, Fin.sum_univ_three]
  ring

private lemma cross_lines_eq_smul_affineToProj {l₁ l₂ : Fin 3 → ℝ} {P : Plane}
    (h₁ : dotProduct l₁ (EuclideanGeometry.affineToProj P) = 0)
    (h₂ : dotProduct l₂ (EuclideanGeometry.affineToProj P) = 0) :
    crossProduct l₁ l₂ = ((crossProduct l₁ l₂) 2) • EuclideanGeometry.affineToProj P := by
  rw [EuclideanGeometry.dotProduct_affineToProj] at h₁ h₂
  ext i
  fin_cases i
  · simp [crossProduct, EuclideanGeometry.affineToProj_def]
    linear_combination l₁ 1 * h₂ - l₂ 1 * h₁
  · simp [crossProduct, EuclideanGeometry.affineToProj_def]
    linear_combination -l₁ 0 * h₂ + l₂ 0 * h₁
  · simp [EuclideanGeometry.affineToProj_two]

private lemma not_collinear_three_on_nondegenerate_conic {q : QuadraticConic}
    (hq : q.IsNonDegenerate) {X Y Z : Plane}
    (hX : X ∈ q.locus) (hY : Y ∈ q.locus) (hZ : Z ∈ q.locus)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    Z ∉ lineThrough X Y := by
  intro hmem
  rcases mem_lineThrough_iff.mp hmem with ⟨t, rfl⟩
  have hX0 : q.eval X = 0 := QuadraticConic.mem_locus_iff.mp hX
  have hY0 : q.eval Y = 0 := QuadraticConic.mem_locus_iff.mp hY
  have hZ0 : q.eval (AffineMap.lineMap X Y t) = 0 := QuadraticConic.mem_locus_iff.mp hZ
  simp only [QuadraticConic.eval_apply, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hX0 hY0 hZ0
  have ht0 : t ≠ 0 := by rintro rfl; apply hXZ; simp
  have ht1 : t ≠ 1 := by rintro rfl; apply hYZ; simp
  set dx := Y 0 - X 0
  set dy := Y 1 - X 1
  set Q2 := q.A * dx ^ 2 + q.B * dx * dy + q.C * dy ^ 2
  set L1 := (2 * q.A * X 0 + q.B * X 1 + q.D) * dx + (q.B * X 0 + 2 * q.C * X 1 + q.E) * dy
  have h1 : Q2 + L1 = 0 := by
    dsimp [Q2, L1, dx, dy]
    linear_combination hY0 - hX0
  have ht_eq : t ^ 2 * Q2 + t * L1 = 0 := by
    dsimp [Q2, L1, dx, dy]
    linear_combination hZ0 - hX0
  have hQ2 : Q2 = 0 := by
    have : (t * (t - 1)) * Q2 = 0 := by linear_combination ht_eq - t * h1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ht0 (sub_ne_zero.mpr ht1))
  have hL1 : L1 = 0 := by linarith
  let M := quadraticProjMatrix q
  let u : Fin 3 → ℝ := ![X 0, X 1, 1]
  let w : Fin 3 → ℝ := ![dx, dy, 0]
  have huMu : dotProduct u (M.mulVec u) = 0 := by
    simp [M, u, quadraticProjMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    linear_combination 2 * hX0
  have hwMw : dotProduct w (M.mulVec w) = 0 := by
    simp [M, w, quadraticProjMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    dsimp [Q2] at hQ2
    linear_combination 2 * hQ2
  have huMw : dotProduct u (M.mulVec w) = 0 := by
    simp [M, u, w, quadraticProjMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    dsimp [L1] at hL1
    linear_combination hL1
  have hwMu : dotProduct w (M.mulVec u) = 0 := by
    simp [M, u, w, quadraticProjMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    dsimp [L1] at hL1
    linear_combination hL1
  have hdet_zero_of_basis : ∀ z : Fin 3 → ℝ, Matrix.det ![u, w, z] ≠ 0 → M.det = 0 := by
    intro z hz
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![u, w, z]
    let N : Matrix (Fin 3) (Fin 3) ℝ := B * M * B.transpose
    have hN00 : N 0 0 = 0 := by
      have : N 0 0 = dotProduct u (M.mulVec u) := by
        simp [N, B, dotProduct, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_three]
      rw [this, huMu]
    have hN01 : N 0 1 = 0 := by
      have : N 0 1 = dotProduct u (M.mulVec w) := by
        simp [N, B, dotProduct, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_three]
      rw [this, huMw]
    have hN10 : N 1 0 = 0 := by
      have : N 1 0 = dotProduct w (M.mulVec u) := by
        simp [N, B, dotProduct, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_three]
      rw [this, hwMu]
    have hN11 : N 1 1 = 0 := by
      have : N 1 1 = dotProduct w (M.mulVec w) := by
        simp [N, B, dotProduct, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_three]
      rw [this, hwMw]
    have hNdet : N.det = 0 := by
      rw [Matrix.det_fin_three, hN00, hN01, hN10, hN11]
      ring
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hNdet
    have hBdet : B.det ≠ 0 := hz
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hNdet).resolve_right hBdet)).resolve_left hBdet
  have hM0 : M.det = 0 := by
    by_cases hdx : dx = 0
    · have hdy : dy ≠ 0 := by
        intro hdy; apply hXY
        exact plane_ext (sub_eq_zero.mp hdx).symm (sub_eq_zero.mp hdy).symm
      refine hdet_zero_of_basis ![1, 0, 0] ?_
      change (Matrix.of ![u, w, ![1, 0, 0]]).det ≠ 0
      rw [Matrix.det_fin_three]
      simpa [u, w] using hdy
    · refine hdet_zero_of_basis ![0, 1, 0] ?_
      change (Matrix.of ![u, w, ![0, 1, 0]]).det ≠ 0
      rw [Matrix.det_fin_three]
      simpa [u, w] using hdx
  have hdet3_0 : q.det3 = 0 := by
    have h2 := quadraticProjMatrix_det q
    rw [hM0] at h2
    linarith
  exact (QuadraticConic.isNonDegenerate_iff q).mp hq hdet3_0

private lemma cross_coord_two_ne_zero_of_conic_chords {q : QuadraticConic}
    (hq : q.IsNonDegenerate) {A B C D P : Plane}
    (hA : A ∈ q.locus) (hB : B ∈ q.locus) (hC : C ∈ q.locus)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hCD : C ≠ D)
    (hP1 : P ∈ lineThrough A B) (hP2 : P ∈ lineThrough C D) :
    (crossProduct
      (crossProduct (EuclideanGeometry.affineToProj A) (EuclideanGeometry.affineToProj B))
      (crossProduct (EuclideanGeometry.affineToProj C) (EuclideanGeometry.affineToProj D))) 2 ≠
        0 := by
  intro h0
  set l₁ := crossProduct (EuclideanGeometry.affineToProj A) (EuclideanGeometry.affineToProj B)
  set l₂ := crossProduct (EuclideanGeometry.affineToProj C) (EuclideanGeometry.affineToProj D)
  have hcross0 : crossProduct l₁ l₂ = 0 := by
    rw [cross_lines_eq_smul_affineToProj (dotProduct_cross_affineToProj_eq_zero hP1)
      (dotProduct_cross_affineToProj_eq_zero hP2), h0, zero_smul]
  have hc0 : l₁ 1 * l₂ 2 - l₁ 2 * l₂ 1 = 0 := by
    have h := congrArg (fun v : Fin 3 → ℝ ↦ v 0) hcross0
    simpa [crossProduct] using h
  have hc1 : l₁ 2 * l₂ 0 - l₁ 0 * l₂ 2 = 0 := by
    have h := congrArg (fun v : Fin 3 → ℝ ↦ v 1) hcross0
    simpa [crossProduct] using h
  have hc2 : l₁ 0 * l₂ 1 - l₁ 1 * l₂ 0 = 0 := by
    have h := congrArg (fun v : Fin 3 → ℝ ↦ v 2) hcross0
    simpa [crossProduct] using h
  have hl₂_ne : l₂ 0 ≠ 0 ∨ l₂ 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hC0 : C 1 - D 1 = 0 := by
      have h' := h.1
      simpa [l₂, crossProduct, EuclideanGeometry.affineToProj_def] using h'
    have hC1 : D 0 - C 0 = 0 := by
      have h' := h.2
      simpa [l₂, crossProduct, EuclideanGeometry.affineToProj_def] using h'
    apply hCD
    exact plane_ext (sub_eq_zero.mp hC1).symm (sub_eq_zero.mp hC0)
  have hC_on_l₂ : dotProduct l₂ (EuclideanGeometry.affineToProj C) = 0 :=
    dotProduct_cross_affineToProj_eq_zero (left_mem_lineThrough C D)
  have hC_on_l₁ : dotProduct l₁ (EuclideanGeometry.affineToProj C) = 0 := by
    rcases hl₂_ne with h20 | h21
    · have hk : l₂ 0 * dotProduct l₁ (EuclideanGeometry.affineToProj C) = 0 := by
        have hstep : l₂ 0 * dotProduct l₁ (EuclideanGeometry.affineToProj C) =
            dotProduct l₂ (EuclideanGeometry.affineToProj C) * l₁ 0 := by
          simp [dotProduct, Fin.sum_univ_three, EuclideanGeometry.affineToProj_def]
          linear_combination hc1 - (C 1) * hc2
        rw [hstep, hC_on_l₂, zero_mul]
      exact (mul_eq_zero.mp hk).resolve_left h20
    · have hk : l₂ 1 * dotProduct l₁ (EuclideanGeometry.affineToProj C) = 0 := by
        have hstep : l₂ 1 * dotProduct l₁ (EuclideanGeometry.affineToProj C) =
            dotProduct l₂ (EuclideanGeometry.affineToProj C) * l₁ 1 := by
          simp [dotProduct, Fin.sum_univ_three, EuclideanGeometry.affineToProj_def]
          linear_combination -hc0 + (C 0) * hc2
        rw [hstep, hC_on_l₂, zero_mul]
      exact (mul_eq_zero.mp hk).resolve_left h21
  have hdetC : det2 (C - A) (B - A) = 0 := by
    simp [l₁, crossProduct, dotProduct, Fin.sum_univ_three,
      EuclideanGeometry.affineToProj_def] at hC_on_l₁
    unfold det2
    simp only [PiLp.sub_apply]
    linear_combination -hC_on_l₁
  have hC_mem : C ∈ lineThrough A B := mem_lineThrough_of_det2_eq_zero hAB hdetC
  exact not_collinear_three_on_nondegenerate_conic hq hA hB hC hAB hAC hBC hC_mem

/-- Pascal's theorem for any non-degenerate quadratic conic `q : QuadraticConic`
(`hardconicconstructions_basic.tex`, line 249): for six pairwise distinct points
`A₁, …, A₆ ∈ q.locus`, the three intersections `P₁, P₂, P₃` of opposite sides are collinear. -/
theorem pascal_quadratic_conic
    {q : QuadraticConic} (hq : q.IsNonDegenerate)
    {A₁ A₂ A₃ A₄ A₅ A₆ P₁ P₂ P₃ : Plane}
    (hA₁ : A₁ ∈ q.locus) (hA₂ : A₂ ∈ q.locus) (hA₃ : A₃ ∈ q.locus)
    (hA₄ : A₄ ∈ q.locus) (hA₅ : A₅ ∈ q.locus) (hA₆ : A₆ ∈ q.locus)
    (hdistinct : [A₁, A₂, A₃, A₄, A₅, A₆].Pairwise (· ≠ ·))
    (hP₁_12 : P₁ ∈ lineThrough A₁ A₂) (hP₁_45 : P₁ ∈ lineThrough A₄ A₅)
    (hP₂_23 : P₂ ∈ lineThrough A₂ A₃) (hP₂_56 : P₂ ∈ lineThrough A₅ A₆)
    (hP₃_34 : P₃ ∈ lineThrough A₃ A₄) (hP₃_61 : P₃ ∈ lineThrough A₆ A₁) :
    Collinear ℝ ({P₁, P₂, P₃} : Set Plane) := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hdistinct
  rcases hdistinct with ⟨⟨h₁₂, h₁₃, h₁₄, h₁₅, h₁₆⟩,
    ⟨h₂₃, h₂₄, h₂₅, h₂₆⟩, ⟨h₃₄, h₃₅, h₃₆⟩, ⟨h₄₅, h₄₆⟩, ⟨h₅₆, -⟩⟩
  set p₁ := EuclideanGeometry.affineToProj A₁
  set p₂ := EuclideanGeometry.affineToProj A₂
  set p₃ := EuclideanGeometry.affineToProj A₃
  set p₄ := EuclideanGeometry.affineToProj A₄
  set p₅ := EuclideanGeometry.affineToProj A₅
  set p₆ := EuclideanGeometry.affineToProj A₆
  have hMdet : (quadraticProjMatrix q).det ≠ 0 := by
    rw [quadraticProjMatrix_det]
    exact mul_ne_zero two_ne_zero ((QuadraticConic.isNonDegenerate_iff q).mp hq)
  have hpas : Matrix.det ![crossProduct (crossProduct p₁ p₂) (crossProduct p₄ p₅),
      crossProduct (crossProduct p₂ p₃) (crossProduct p₅ p₆),
      crossProduct (crossProduct p₃ p₄) (crossProduct p₆ p₁)] = 0 :=
    EuclideanGeometry.pascal_theorem two_ne_zero
      (quadraticProjMatrix_isSymm q)
      hMdet
      ((isOnConic_quadraticProjMatrix_iff q A₁).mpr hA₁)
      ((isOnConic_quadraticProjMatrix_iff q A₂).mpr hA₂)
      ((isOnConic_quadraticProjMatrix_iff q A₃).mpr hA₃)
      ((isOnConic_quadraticProjMatrix_iff q A₄).mpr hA₄)
      ((isOnConic_quadraticProjMatrix_iff q A₅).mpr hA₅)
      ((isOnConic_quadraticProjMatrix_iff q A₆).mpr hA₆)
  set c₁ := (crossProduct (crossProduct p₁ p₂) (crossProduct p₄ p₅)) 2
  set c₂ := (crossProduct (crossProduct p₂ p₃) (crossProduct p₅ p₆)) 2
  set c₃ := (crossProduct (crossProduct p₃ p₄) (crossProduct p₆ p₁)) 2
  have hc₁ : c₁ ≠ 0 :=
    cross_coord_two_ne_zero_of_conic_chords hq hA₁ hA₂ hA₄ h₁₂ h₁₄ h₂₄ h₄₅ hP₁_12 hP₁_45
  have hc₂ : c₂ ≠ 0 :=
    cross_coord_two_ne_zero_of_conic_chords hq hA₂ hA₃ hA₅ h₂₃ h₂₅ h₃₅ h₅₆ hP₂_23 hP₂_56
  have hc₃ : c₃ ≠ 0 :=
    cross_coord_two_ne_zero_of_conic_chords hq hA₃ hA₄ hA₆ h₃₄ h₃₆ h₄₆ h₁₆.symm
      hP₃_34 hP₃_61
  have hrow₁ : crossProduct (crossProduct p₁ p₂) (crossProduct p₄ p₅) =
      c₁ • EuclideanGeometry.affineToProj P₁ :=
    cross_lines_eq_smul_affineToProj (dotProduct_cross_affineToProj_eq_zero hP₁_12)
      (dotProduct_cross_affineToProj_eq_zero hP₁_45)
  have hrow₂ : crossProduct (crossProduct p₂ p₃) (crossProduct p₅ p₆) =
      c₂ • EuclideanGeometry.affineToProj P₂ :=
    cross_lines_eq_smul_affineToProj (dotProduct_cross_affineToProj_eq_zero hP₂_23)
      (dotProduct_cross_affineToProj_eq_zero hP₂_56)
  have hrow₃ : crossProduct (crossProduct p₃ p₄) (crossProduct p₆ p₁) =
      c₃ • EuclideanGeometry.affineToProj P₃ :=
    cross_lines_eq_smul_affineToProj (dotProduct_cross_affineToProj_eq_zero hP₃_34)
      (dotProduct_cross_affineToProj_eq_zero hP₃_61)
  rw [hrow₁, hrow₂, hrow₃] at hpas
  have hdet_scaled : (c₁ * c₂ * c₃) *
      Matrix.det ![EuclideanGeometry.affineToProj P₁,
        EuclideanGeometry.affineToProj P₂, EuclideanGeometry.affineToProj P₃] = 0 := by
    change (c₁ * c₂ * c₃) * (Matrix.of ![EuclideanGeometry.affineToProj P₁,
      EuclideanGeometry.affineToProj P₂, EuclideanGeometry.affineToProj P₃]).det = 0
    change (Matrix.of ![c₁ • EuclideanGeometry.affineToProj P₁,
      c₂ • EuclideanGeometry.affineToProj P₂,
      c₃ • EuclideanGeometry.affineToProj P₃]).det = 0 at hpas
    rw [← hpas, Matrix.det_fin_three, Matrix.det_fin_three]
    simp
    ring
  have hdet0 : Matrix.det ![EuclideanGeometry.affineToProj P₁,
      EuclideanGeometry.affineToProj P₂, EuclideanGeometry.affineToProj P₃] = 0 :=
    (mul_eq_zero.mp hdet_scaled).resolve_left (mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃)
  exact (EuclideanGeometry.affineToProj_det_eq_zero_iff_collinear P₁ P₂ P₃).mp hdet0

/-! ### Part 5: Non-Vacuity Witnesses -/

/-- Unconditional non-degenerate witness showing that the hypotheses of `van_yzeren_pascal_circle`
are jointly satisfiable on the unit circle `S = ⟨(0, 0), 1⟩` with auxiliary circle
`S' = ⟨(7/5, 1/5), 1⟩`. -/
theorem van_yzeren_pascal_circle_nonvacuous :
    ∃ (S S' : EuclideanGeometry.Sphere Plane)
      (A₁ A₂ A₃ A₄ A₅ A₆ P₁ P₂ P₃ Q R : Plane),
      0 < S.radius ∧ 0 < S'.radius ∧
      A₁ ∈ S ∧ A₂ ∈ S ∧ A₃ ∈ S ∧ A₄ ∈ S ∧ A₅ ∈ S ∧ A₆ ∈ S ∧
      [A₁, A₂, A₃, A₄, A₅, A₆].Pairwise (· ≠ ·) ∧
      P₁ ∈ lineThrough A₁ A₂ ∧ P₁ ∈ lineThrough A₄ A₅ ∧
      P₂ ∈ lineThrough A₂ A₃ ∧ P₂ ∈ lineThrough A₅ A₆ ∧
      P₃ ∈ lineThrough A₃ A₄ ∧ P₃ ∈ lineThrough A₆ A₁ ∧
      A₃ ∈ S' ∧ A₆ ∈ S' ∧ P₂ ∈ S' ∧
      Q ∈ S' ∧ Q ∈ lineThrough P₃ A₆ ∧ Q ≠ A₆ ∧
      R ∈ S' ∧ R ∈ lineThrough P₃ A₄ ∧ R ≠ A₃ ∧
      P₃ ≠ Q ∧ P₃ ≠ R ∧ P₃ ≠ A₁ ∧ P₃ ≠ A₄ ∧
      P₁ ≠ A₁ ∧ P₁ ≠ A₄ := by
  let S : EuclideanGeometry.Sphere Plane := ⟨mkPlane 0 0, 1⟩
  let S' : EuclideanGeometry.Sphere Plane := ⟨mkPlane (7 / 5) (1 / 5), 1⟩
  let A₁ : Plane := mkPlane (-3 / 5) (4 / 5)
  let A₂ : Plane := mkPlane 0 1
  let A₃ : Plane := mkPlane (3 / 5) (4 / 5)
  let A₄ : Plane := mkPlane (-4 / 5) (-3 / 5)
  let A₅ : Plane := mkPlane 0 (-1)
  let A₆ : Plane := mkPlane (4 / 5) (-3 / 5)
  let P₁ : Plane := mkPlane (-12 / 5) (1 / 5)
  let P₂ : Plane := mkPlane (12 / 5) (1 / 5)
  let P₃ : Plane := mkPlane 0 (1 / 5)
  let Q : Plane := mkPlane (3 / 5) (-2 / 5)
  let R : Plane := mkPlane (4 / 5) 1
  have hmemS : ∀ X : Plane, dist X (mkPlane 0 0) ^ 2 = 1 → X ∈ S := by
    intro X hX
    rw [EuclideanGeometry.mem_sphere]
    have hnn : 0 ≤ dist X (mkPlane 0 0) := dist_nonneg
    nlinarith
  have hmemS' : ∀ X : Plane, dist X (mkPlane (7 / 5) (1 / 5)) ^ 2 = 1 → X ∈ S' := by
    intro X hX
    rw [EuclideanGeometry.mem_sphere]
    have hnn : 0 ≤ dist X (mkPlane (7 / 5) (1 / 5)) := dist_nonneg
    nlinarith
  have hneq : ∀ x₁ y₁ x₂ y₂ : ℝ, x₁ ≠ x₂ ∨ y₁ ≠ y₂ → mkPlane x₁ y₁ ≠ mkPlane x₂ y₂ := by
    intro x₁ y₁ x₂ y₂ h hEq
    rcases h with hx | hy
    · exact hx (by simpa using congrArg (fun P : Plane ↦ P 0) hEq)
    · exact hy (by simpa using congrArg (fun P : Plane ↦ P 1) hEq)
  refine ⟨S, S', A₁, A₂, A₃, A₄, A₅, A₆, P₁, P₂, P₃, Q, R,
    by norm_num [S], by norm_num [S'],
    hmemS _ (by rw [dist_sq_plane_eq]; norm_num [A₁]),
    hmemS _ (by rw [dist_sq_plane_eq]; norm_num [A₂]),
    hmemS _ (by rw [dist_sq_plane_eq]; norm_num [A₃]),
    hmemS _ (by rw [dist_sq_plane_eq]; norm_num [A₄]),
    hmemS _ (by rw [dist_sq_plane_eq]; norm_num [A₅]),
    hmemS _ (by rw [dist_sq_plane_eq]; norm_num [A₆]),
    ?_,
    mem_lineThrough_iff.mpr ⟨-3, by ext <;> simp [P₁, A₁, A₂, AffineMap.lineMap_apply] <;>
    norm_num⟩,
    mem_lineThrough_iff.mpr ⟨-2, by ext <;> simp [P₁, A₄, A₅, AffineMap.lineMap_apply] <;>
    norm_num⟩,
    mem_lineThrough_iff.mpr ⟨4, by ext <;> simp [P₂, A₂, A₃, AffineMap.lineMap_apply] <;> norm_num⟩,
    mem_lineThrough_iff.mpr ⟨3, by ext <;> simp [P₂, A₅, A₆, AffineMap.lineMap_apply] <;> norm_num⟩,
    mem_lineThrough_iff.mpr ⟨3 / 7, by ext <;> simp [P₃, A₃, A₄, AffineMap.lineMap_apply] <;>
    norm_num⟩,
    mem_lineThrough_iff.mpr ⟨4 / 7, by ext <;> simp [P₃, A₆, A₁, AffineMap.lineMap_apply] <;>
    norm_num⟩,
    hmemS' _ (by rw [dist_sq_plane_eq]; norm_num [A₃]),
    hmemS' _ (by rw [dist_sq_plane_eq]; norm_num [A₆]),
    hmemS' _ (by rw [dist_sq_plane_eq]; norm_num [P₂]),
    hmemS' _ (by rw [dist_sq_plane_eq]; norm_num [Q]),
    mem_lineThrough_iff.mpr ⟨3 / 4, by ext <;> simp [Q, P₃, A₆, AffineMap.lineMap_apply] <;>
    norm_num⟩,
    hneq _ _ _ _ (Or.inl (by norm_num)),
    hmemS' _ (by rw [dist_sq_plane_eq]; norm_num [R]),
    mem_lineThrough_iff.mpr ⟨-1, by ext <;> simp [R, P₃, A₄, AffineMap.lineMap_apply] <;> norm_num⟩,
    hneq _ _ _ _ (Or.inl (by norm_num)),
    hneq _ _ _ _ (Or.inl (by norm_num)),
    hneq _ _ _ _ (Or.inl (by norm_num)),
    hneq _ _ _ _ (Or.inl (by norm_num)),
    hneq _ _ _ _ (Or.inl (by norm_num)),
    hneq _ _ _ _ (Or.inl (by norm_num)),
    hneq _ _ _ _ (Or.inl (by norm_num))⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  refine ⟨⟨hneq _ _ _ _ (Or.inl (by norm_num)), hneq _ _ _ _ (Or.inl (by norm_num)),
      hneq _ _ _ _ (Or.inl (by norm_num)), hneq _ _ _ _ (Or.inl (by norm_num)),
      hneq _ _ _ _ (Or.inl (by norm_num))⟩,
    ⟨hneq _ _ _ _ (Or.inl (by norm_num)), hneq _ _ _ _ (Or.inl (by norm_num)),
      hneq _ _ _ _ (Or.inr (by norm_num)), hneq _ _ _ _ (Or.inl (by norm_num))⟩,
    ⟨hneq _ _ _ _ (Or.inl (by norm_num)), hneq _ _ _ _ (Or.inl (by norm_num)),
      hneq _ _ _ _ (Or.inl (by norm_num))⟩,
    ⟨hneq _ _ _ _ (Or.inl (by norm_num)), hneq _ _ _ _ (Or.inl (by norm_num))⟩,
    ⟨hneq _ _ _ _ (Or.inl (by norm_num)), fun _ h ↦ False.elim h⟩⟩

/-- Unconditional non-degenerate witness showing that the hypotheses of
`pascal_cone_central_projection` are jointly satisfiable in `Space3` with apex `O = (0, 0, 0)`,
base plane `α = {p | p 2 = 1}`, and tilted plane `β = {p | p 1 + 2 * p 2 = 11 / 5}`. -/
theorem pascal_cone_central_projection_nonvacuous :
    ∃ (O : Space3) (α β : AffineSubspace ℝ Space3)
      (A₁ A₂ A₃ A₄ A₅ A₆ C₁ C₂ C₃ C₄ C₅ C₆ P₁ P₂ P₃ : Space3),
      O ∉ β ∧
      Module.finrank ℝ (α ⊓ β).direction = 1 ∧
      C₁ ∈ β ∧ C₂ ∈ β ∧ C₃ ∈ β ∧ C₄ ∈ β ∧ C₅ ∈ β ∧ C₆ ∈ β ∧
      C₁ ∈ affineSpan ℝ ({O, A₁} : Set Space3) ∧ C₁ ≠ O ∧
      C₂ ∈ affineSpan ℝ ({O, A₂} : Set Space3) ∧ C₂ ≠ O ∧
      C₃ ∈ affineSpan ℝ ({O, A₃} : Set Space3) ∧ C₃ ≠ O ∧
      C₄ ∈ affineSpan ℝ ({O, A₄} : Set Space3) ∧ C₄ ≠ O ∧
      C₅ ∈ affineSpan ℝ ({O, A₅} : Set Space3) ∧ C₅ ≠ O ∧
      C₆ ∈ affineSpan ℝ ({O, A₆} : Set Space3) ∧ C₆ ≠ O ∧
      P₁ ∈ α ⊓ β ∧ P₂ ∈ α ⊓ β ∧ P₃ ∈ α ⊓ β ∧
      P₁ ∈ affineSpan ℝ ({A₁, A₂} : Set Space3) ∧
      P₁ ∈ affineSpan ℝ ({A₄, A₅} : Set Space3) ∧
      P₂ ∈ affineSpan ℝ ({A₂, A₃} : Set Space3) ∧
      P₂ ∈ affineSpan ℝ ({A₅, A₆} : Set Space3) ∧
      P₃ ∈ affineSpan ℝ ({A₃, A₄} : Set Space3) ∧
      P₃ ∈ affineSpan ℝ ({A₆, A₁} : Set Space3) ∧
      P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ := by
  let fα : Space3 →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let fβ : Space3 →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 1 + 2 * v 2
      map_add' := fun v w ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r v ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let p₀ : Space3 := mkSpace3 0 (1 / 5) 1
  let α : AffineSubspace ℝ Space3 := AffineSubspace.mk' p₀ (LinearMap.ker fα)
  let β : AffineSubspace ℝ Space3 := AffineSubspace.mk' p₀ (LinearMap.ker fβ)
  have hmemα : ∀ q : Space3, q ∈ α ↔ q 2 = 1 := fun q ↦ by
    change (q - p₀) 2 = 0 ↔ q 2 = 1
    simp [p₀, sub_eq_zero]
  have hmemβ : ∀ q : Space3, q ∈ β ↔ q 1 + 2 * q 2 = 11 / 5 := fun q ↦ by
    change (q - p₀) 1 + 2 * (q - p₀) 2 = 0 ↔ q 1 + 2 * q 2 = 11 / 5
    simp only [PiLp.sub_apply, p₀, mkSpace3_apply_one, mkSpace3_apply_two]
    constructor <;> intro h <;> linarith
  have hp₀m : p₀ ∈ α ⊓ β :=
    ⟨(hmemα p₀).mpr (by simp [p₀]), (hmemβ p₀).mpr (by simp [p₀]; norm_num)⟩
  have hdir : (α ⊓ β).direction = ℝ ∙ mkSpace3 1 0 0 := by
    ext v; rw [Submodule.mem_span_singleton]
    constructor
    · intro hv
      have hm := AffineSubspace.vadd_mem_of_mem_direction hv hp₀m
      have h2 : (v +ᵥ p₀) 2 = 1 := (hmemα _).mp hm.1
      have h12 : (v +ᵥ p₀) 1 + 2 * (v +ᵥ p₀) 2 = 11 / 5 := (hmemβ _).mp hm.2
      simp only [vadd_eq_add, PiLp.add_apply, p₀, mkSpace3_apply_one, mkSpace3_apply_two] at h2 h12
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp [mkSpace3_apply_zero, mkSpace3_apply_one, mkSpace3_apply_two] <;>
        linarith
    · rintro ⟨t, rfl⟩
      have hv : t • mkSpace3 1 0 0 +ᵥ p₀ ∈ α ⊓ β :=
        ⟨(hmemα _).mpr (by simp [p₀, vadd_eq_add]),
         (hmemβ _).mpr (by simp [p₀, vadd_eq_add]; norm_num)⟩
      simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vsub_mem_direction hv hp₀m
  have hfin : Module.finrank ℝ (α ⊓ β).direction = 1 := by
    rw [hdir]
    exact finrank_span_singleton (fun h ↦ by simpa using congrArg (fun q : Space3 ↦ q 0) h)
  let A₁ : Space3 := mkSpace3 (-3 / 5) (4 / 5) 1
  let A₂ : Space3 := mkSpace3 0 1 1
  let A₃ : Space3 := mkSpace3 (3 / 5) (4 / 5) 1
  let A₄ : Space3 := mkSpace3 (-4 / 5) (-3 / 5) 1
  let A₅ : Space3 := mkSpace3 0 (-1) 1
  let A₆ : Space3 := mkSpace3 (4 / 5) (-3 / 5) 1
  let C₁ : Space3 := (11 / 14 : ℝ) • A₁
  let C₂ : Space3 := (11 / 15 : ℝ) • A₂
  let C₃ : Space3 := (11 / 14 : ℝ) • A₃
  let C₄ : Space3 := (11 / 7 : ℝ) • A₄
  let C₅ : Space3 := (11 / 5 : ℝ) • A₅
  let C₆ : Space3 := (11 / 7 : ℝ) • A₆
  let P₁ : Space3 := mkSpace3 (-12 / 5) (1 / 5) 1
  let P₂ : Space3 := mkSpace3 (12 / 5) (1 / 5) 1
  let P₃ : Space3 := mkSpace3 0 (1 / 5) 1
  have hgen : ∀ (t : ℝ) (A : Space3), t • A ∈ affineSpan ℝ ({(0 : Space3), A} : Set Space3) := by
    intro t A
    have hEq : t • A = AffineMap.lineMap (0 : Space3) A t := by
      simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    rw [hEq]; exact AffineMap.lineMap_mem_affineSpan_pair t (0 : Space3) A
  have hne0 : ∀ (t : ℝ) (A : Space3), t ≠ 0 → A 2 = 1 → t • A ≠ (0 : Space3) := by
    intro t A ht hA hEq
    have h2 := congrArg (fun q : Space3 ↦ q 2) hEq
    simp only [PiLp.smul_apply, smul_eq_mul, hA, mul_one, PiLp.zero_apply] at h2
    exact ht h2
  have hspan : ∀ (X Y P : Space3) (t : ℝ), P = AffineMap.lineMap X Y t →
      P ∈ affineSpan ℝ ({X, Y} : Set Space3) :=
    fun X Y P t hEq ↦ hEq ▸ AffineMap.lineMap_mem_affineSpan_pair t X Y
  have hneP : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ, x₁ ≠ x₂ → mkSpace3 x₁ y₁ z₁ ≠ mkSpace3 x₂ y₂ z₂ :=
    fun _ _ _ _ _ _ h hEq ↦ h (by simpa using congrArg (fun q : Space3 ↦ q 0) hEq)
  refine ⟨0, α, β, A₁, A₂, A₃, A₄, A₅, A₆, C₁, C₂, C₃, C₄, C₅, C₆, P₁, P₂, P₃,
    by rw [hmemβ]; norm_num, hfin,
    (hmemβ _).mpr (by simp [C₁, A₁]; norm_num), (hmemβ _).mpr (by simp [C₂, A₂]; norm_num),
    (hmemβ _).mpr (by simp [C₃, A₃]; norm_num), (hmemβ _).mpr (by simp [C₄, A₄]; norm_num),
    (hmemβ _).mpr (by simp [C₅, A₅]; norm_num), (hmemβ _).mpr (by simp [C₆, A₆]; norm_num),
    hgen _ _, hne0 _ _ (by norm_num) (by simp [A₁]),
    hgen _ _, hne0 _ _ (by norm_num) (by simp [A₂]),
    hgen _ _, hne0 _ _ (by norm_num) (by simp [A₃]),
    hgen _ _, hne0 _ _ (by norm_num) (by simp [A₄]),
    hgen _ _, hne0 _ _ (by norm_num) (by simp [A₅]),
    hgen _ _, hne0 _ _ (by norm_num) (by simp [A₆]),
    ⟨(hmemα _).mpr (by simp [P₁]), (hmemβ _).mpr (by simp [P₁]; norm_num)⟩,
    ⟨(hmemα _).mpr (by simp [P₂]), (hmemβ _).mpr (by simp [P₂]; norm_num)⟩,
    ⟨(hmemα _).mpr (by simp [P₃]), (hmemβ _).mpr (by simp [P₃]; norm_num)⟩,
    hspan _ _ _ (-3) (by ext i; fin_cases i <;> simp [P₁, A₁, A₂, AffineMap.lineMap_apply] <;>
      norm_num),
    hspan _ _ _ (-2) (by ext i; fin_cases i <;> simp [P₁, A₄, A₅, AffineMap.lineMap_apply] <;>
      norm_num),
    hspan _ _ _ 4 (by ext i; fin_cases i <;> simp [P₂, A₂, A₃, AffineMap.lineMap_apply] <;>
      norm_num),
    hspan _ _ _ 3 (by ext i; fin_cases i <;> simp [P₂, A₅, A₆, AffineMap.lineMap_apply] <;>
      norm_num),
    hspan _ _ _ (3 / 7) (by ext i; fin_cases i <;> simp [P₃, A₃, A₄, AffineMap.lineMap_apply] <;>
      norm_num),
    hspan _ _ _ (4 / 7) (by ext i; fin_cases i <;> simp [P₃, A₆, A₁, AffineMap.lineMap_apply] <;>
      norm_num),
    hneP _ _ _ _ _ _ (by norm_num), hneP _ _ _ _ _ _ (by norm_num),
    hneP _ _ _ _ _ _ (by norm_num)⟩

/-- Unconditional non-degenerate witness showing that the hypotheses of `pascal_quadratic_conic`
are jointly satisfiable on a non-degenerate circle. -/
theorem pascal_quadratic_conic_nonvacuous :
    ∃ (q : QuadraticConic) (A₁ A₂ A₃ A₄ A₅ A₆ P₁ P₂ P₃ : Plane),
      q.IsNonDegenerate ∧
      A₁ ∈ q.locus ∧ A₂ ∈ q.locus ∧ A₃ ∈ q.locus ∧
      A₄ ∈ q.locus ∧ A₅ ∈ q.locus ∧ A₆ ∈ q.locus ∧
      [A₁, A₂, A₃, A₄, A₅, A₆].Pairwise (· ≠ ·) ∧
      P₁ ∈ lineThrough A₁ A₂ ∧ P₁ ∈ lineThrough A₄ A₅ ∧
      P₂ ∈ lineThrough A₂ A₃ ∧ P₂ ∈ lineThrough A₅ A₆ ∧
      P₃ ∈ lineThrough A₃ A₄ ∧ P₃ ∈ lineThrough A₆ A₁ := by
  obtain ⟨S, _, A₁, A₂, A₃, A₄, A₅, A₆, P₁, P₂, P₃, _, _, hS, _,
    hA₁, hA₂, hA₃, hA₄, hA₅, hA₆, hdist, hP₁12, hP₁45, hP₂23, hP₂56, hP₃34, hP₃61, _⟩ :=
    van_yzeren_pascal_circle_nonvacuous
  let q : QuadraticConic :=
    ⟨1, 0, 1, -2 * S.center 0, -2 * S.center 1,
      S.center 0 ^ 2 + S.center 1 ^ 2 - S.radius ^ 2⟩
  have hmem : ∀ X : Plane, X ∈ S → X ∈ q.locus := by
    intro X hX
    rw [QuadraticConic.mem_locus_iff, QuadraticConic.eval_apply]
    have hsq : (X 0 - S.center 0) ^ 2 + (X 1 - S.center 1) ^ 2 = S.radius ^ 2 := by
      rw [← dist_sq_plane_eq, EuclideanGeometry.mem_sphere.mp hX]
    dsimp [q]; linarith
  have hnd : q.IsNonDegenerate := by
    rw [QuadraticConic.isNonDegenerate_iff, QuadraticConic.det3_apply]
    dsimp [q]; intro h; nlinarith [sq_pos_of_pos hS]
  exact ⟨q, A₁, A₂, A₃, A₄, A₅, A₆, P₁, P₂, P₃, hnd,
    hmem _ hA₁, hmem _ hA₂, hmem _ hA₃, hmem _ hA₄, hmem _ hA₅, hmem _ hA₆,
    hdist, hP₁12, hP₁45, hP₂23, hP₂56, hP₃34, hP₃61⟩

end

end Papers.arxiv_2310_08919
