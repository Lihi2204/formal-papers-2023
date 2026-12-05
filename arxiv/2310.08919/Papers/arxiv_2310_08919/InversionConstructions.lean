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
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Power
public import Mathlib.Geometry.Euclidean.Sphere.PolePolar
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
import Mathlib.Geometry.Euclidean.Projection

/-!
# Circle Inversion and Apollonius Reductions for Conic Constructions

This module formalizes Section 3 ("Inversion in action") of Ákos G. Horváth,
*Elementary Constructions of conic sections*, `arXiv:2310.08919v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_08919.invertCircle`, `Papers.arxiv_2310_08919.invertLine`: explicit
  images of circles not passing through the inversion center and of lines not passing through the
  inversion center.
* `Papers.arxiv_2310_08919.inversion_circle_through_center_eq_perpBisector`,
  `Papers.arxiv_2310_08919.inversion_circle_not_through_center`,
  `Papers.arxiv_2310_08919.areTangentCircles_focus_iff_invertCircle_isTangent`,
  `Papers.arxiv_2310_08919.leadingLineConic_iff_invertLine_isTangent`: circle-line and
  circle-circle inversion and tangency preservation.
* `Papers.arxiv_2310_08919.conic_from_focus_and_three_points_circle`,
  `Papers.arxiv_2310_08919.conic_from_focus_and_three_points_line`: reduction of constructing a
  conic from one focus and three points to Apollonius's three-line problem (Subsection 3.1).
* `Papers.arxiv_2310_08919.inversion_contact_point_circle`,
  `Papers.arxiv_2310_08919.inversion_contact_point_line`: constructive contact-point inversion
  correspondence recovering the exact circle-circle or circle-line tangency point as the inverse
  image of the inverted contact point on the perpendicular bisector (Subsection 3.1).

## Source correspondence

* Section 3 (`hardconicconstructions_basic.tex`, line 127):
  `inversion_circle_through_center_eq_perpBisector`, `inversion_circle_not_through_center`,
  `areTangentCircles_focus_iff_invertCircle_isTangent`.
* Subsection 3.1 (`hardconicconstructions_basic.tex`, lines 129–139, `fig:threepoints`):
  `conic_from_focus_and_three_points_circle`, `conic_from_focus_and_three_points_line`,
  `inversion_contact_point_circle`, `inversion_contact_point_line`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2310_08919

open scoped RealInnerProductSpace

public section

/-! ### 1. Circle and Line Inversion Properties -/

/-- Image circle under inversion centered at `F` of radius `r` of a circle `c` not passing
through `F`. -/
noncomputable def invertCircle (F : Plane) (r : ℝ) (c : EuclideanGeometry.Sphere Plane) :
    EuclideanGeometry.Sphere Plane where
  center := F + (r ^ 2 / (dist c.center F ^ 2 - c.radius ^ 2)) • (c.center - F)
  radius := r ^ 2 * c.radius / |dist c.center F ^ 2 - c.radius ^ 2|

@[simp]
theorem invertCircle_center (F : Plane) (r : ℝ) (c : EuclideanGeometry.Sphere Plane) :
    (invertCircle F r c).center =
      F + (r ^ 2 / (dist c.center F ^ 2 - c.radius ^ 2)) • (c.center - F) := by
  unfold invertCircle; rfl

@[simp]
theorem invertCircle_radius (F : Plane) (r : ℝ) (c : EuclideanGeometry.Sphere Plane) :
    (invertCircle F r c).radius =
      r ^ 2 * c.radius / |dist c.center F ^ 2 - c.radius ^ 2| := by
  unfold invertCircle; rfl

/-- Image circle through `F` under inversion centered at `F` of radius `r` of a line `d` not
passing through `F`. -/
noncomputable def invertLine (F : Plane) (r : ℝ) (d : AffineSubspace ℝ Plane) [Nonempty d]
    [d.direction.HasOrthogonalProjection] : EuclideanGeometry.Sphere Plane :=
  let F' := EuclideanGeometry.reflection d F
  ⟨EuclideanGeometry.inversion F r F', dist (EuclideanGeometry.inversion F r F') F⟩

@[simp]
theorem invertLine_center (F : Plane) (r : ℝ) (d : AffineSubspace ℝ Plane) [Nonempty d]
    [d.direction.HasOrthogonalProjection] :
    (invertLine F r d).center =
      EuclideanGeometry.inversion F r (EuclideanGeometry.reflection d F) := by
  unfold invertLine; rfl

@[simp]
theorem invertLine_radius (F : Plane) (r : ℝ) (d : AffineSubspace ℝ Plane) [Nonempty d]
    [d.direction.HasOrthogonalProjection] :
    (invertLine F r d).radius =
      dist (EuclideanGeometry.inversion F r (EuclideanGeometry.reflection d F)) F := by
  unfold invertLine; rfl

/-- Inversion centered at `F` maps a circle passing through `F` onto `F` union the
perpendicular bisector of `F` and the inverted center. -/
theorem inversion_circle_through_center_eq_perpBisector {F y : Plane} {r : ℝ}
    (hr : r ≠ 0) (hy : y ≠ F) :
    EuclideanGeometry.inversion F r ''
        ((⟨y, dist y F⟩ : EuclideanGeometry.Sphere Plane) : Set Plane) =
      insert F
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r y) : Set Plane) := by
  rw [EuclideanGeometry.Sphere.coe_mk]
  exact EuclideanGeometry.image_inversion_sphere_dist_center hr hy

private theorem dist_sq_ne_radius_sq {F : Plane} {c : EuclideanGeometry.Sphere Plane}
    (hc : 0 ≤ c.radius) (hF : dist c.center F ≠ c.radius) :
    dist c.center F ^ 2 - c.radius ^ 2 ≠ 0 := by
  intro h0
  exact hF ((sq_eq_sq₀ dist_nonneg hc).mp (sub_eq_zero.mp h0))

private theorem dist_sq_sub_radius_sq_invertCircle {F P : Plane} {r : ℝ}
    {c : EuclideanGeometry.Sphere Plane} (hP : P ≠ F) (hF : dist c.center F ≠ c.radius)
    (hc : 0 ≤ c.radius) :
    dist (EuclideanGeometry.inversion F r P) (invertCircle F r c).center ^ 2 -
        (invertCircle F r c).radius ^ 2 =
      (r ^ 4 / (dist P F ^ 2 * (dist c.center F ^ 2 - c.radius ^ 2))) *
        (dist P c.center ^ 2 - c.radius ^ 2) := by
  have hden := dist_sq_ne_radius_sq hc hF
  have hPF : dist P F ≠ 0 := dist_ne_zero.mpr hP
  set α : ℝ := r ^ 2 / dist P F ^ 2
  set β : ℝ := r ^ 2 / (dist c.center F ^ 2 - c.radius ^ 2)
  have hdiff :
      EuclideanGeometry.inversion F r P - (invertCircle F r c).center =
        α • (P - F) - β • (c.center - F) := by
    rw [EuclideanGeometry.inversion_def, invertCircle_center]
    have hα : (r / dist P F) ^ 2 = α := by simp [α, div_pow]
    change (r / dist P F) ^ 2 • (P - F) + F - (F + β • (c.center - F)) =
      α • (P - F) - β • (c.center - F)
    rw [hα]
    abel
  have hnorm :
      dist (EuclideanGeometry.inversion F r P) (invertCircle F r c).center ^ 2 =
        ‖α • (P - F) - β • (c.center - F)‖ ^ 2 := by
    rw [dist_eq_norm, hdiff]
  have hinner :
      2 * ⟪P - F, c.center - F⟫ = dist P F ^ 2 + dist c.center F ^ 2 - dist P c.center ^ 2 := by
    have hsub : (P - F) - (c.center - F) = P - c.center := by abel
    have hsq := norm_sub_sq_real (P - F) (c.center - F)
    rw [hsub, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at hsq
    linarith
  have hexp :
      ‖α • (P - F) - β • (c.center - F)‖ ^ 2 =
        α ^ 2 * dist P F ^ 2 - α * β * (2 * ⟪P - F, c.center - F⟫) +
          β ^ 2 * dist c.center F ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, ← dist_eq_norm, ← dist_eq_norm]
    have h1 : (|α| * dist P F) ^ 2 = α ^ 2 * dist P F ^ 2 := by
      rw [mul_pow, sq_abs]
    have h2 : (|β| * dist c.center F) ^ 2 = β ^ 2 * dist c.center F ^ 2 := by
      rw [mul_pow, sq_abs]
    linarith
  have hrad :
      (invertCircle F r c).radius ^ 2 = β ^ 2 * c.radius ^ 2 := by
    rw [invertCircle_radius, div_pow, mul_pow, sq_abs]
    simp only [β, div_pow]
    ring
  rw [hnorm, hexp, hinner, hrad]
  simp only [α, β]
  field_simp [hPF, hden]
  ring

/-- Membership equivalence for inversion of a circle not passing through `F`. -/
theorem mem_invertCircle_iff {F P : Plane} {r : ℝ} {c : EuclideanGeometry.Sphere Plane}
    (hr : r ≠ 0) (hc : 0 ≤ c.radius) (hF : dist c.center F ≠ c.radius) (hP : P ≠ F) :
    EuclideanGeometry.inversion F r P ∈ invertCircle F r c ↔ P ∈ c := by
  have hden := dist_sq_ne_radius_sq hc hF
  have hfac : r ^ 4 / (dist P F ^ 2 * (dist c.center F ^ 2 - c.radius ^ 2)) ≠ 0 :=
    div_ne_zero (pow_ne_zero 4 hr) (mul_ne_zero (pow_ne_zero 2 (dist_ne_zero.mpr hP)) hden)
  have hid := dist_sq_sub_radius_sq_invertCircle (r := r) hP hF hc
  rw [EuclideanGeometry.mem_sphere, EuclideanGeometry.mem_sphere]
  have hr' : 0 ≤ (invertCircle F r c).radius := by
    rw [invertCircle_radius]
    positivity
  constructor
  · intro hmem
    rw [hmem, sub_self, zero_eq_mul] at hid
    rcases hid with h0 | h0
    · exact absurd h0 hfac
    · exact (sq_eq_sq₀ dist_nonneg hc).mp (sub_eq_zero.mp h0)
  · intro hmem
    rw [hmem, sub_self, mul_zero, sub_eq_zero] at hid
    exact (sq_eq_sq₀ dist_nonneg hr').mp hid

/-- Inversion centered at `F` (`r ≠ 0`) maps a circle `c` not passing through `F` onto
`invertCircle F r c`. -/
theorem inversion_circle_not_through_center {F : Plane} {r : ℝ}
    {c : EuclideanGeometry.Sphere Plane} (hr : r ≠ 0) (hc : 0 ≤ c.radius)
    (hF : dist c.center F ≠ c.radius) :
    EuclideanGeometry.inversion F r '' (c : Set Plane) =
      (invertCircle F r c : Set Plane) := by
  ext Q
  simp only [Set.mem_image, EuclideanGeometry.Sphere.mem_coe]
  constructor
  · rintro ⟨P, hPc, rfl⟩
    have hPF : P ≠ F := by
      intro hPF
      rw [hPF, EuclideanGeometry.mem_sphere, dist_comm] at hPc
      exact hF hPc
    exact (mem_invertCircle_iff hr hc hF hPF).mpr hPc
  · intro hQ
    have hQF : Q ≠ F := by
      intro hQF
      rw [hQF, EuclideanGeometry.mem_sphere, dist_comm, invertCircle_center, invertCircle_radius,
        dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
        abs_pow, sq_abs, ← dist_eq_norm, mul_div_right_comm] at hQ
      have hden : |dist c.center F ^ 2 - c.radius ^ 2| ≠ 0 :=
        abs_ne_zero.mpr (dist_sq_ne_radius_sq hc hF)
      have hfac : r ^ 2 / |dist c.center F ^ 2 - c.radius ^ 2| ≠ 0 :=
        div_ne_zero (pow_ne_zero 2 hr) hden
      exact hF (mul_left_cancel₀ hfac hQ)
    refine ⟨EuclideanGeometry.inversion F r Q, ?_, EuclideanGeometry.inversion_inversion F hr Q⟩
    have hinvQF : EuclideanGeometry.inversion F r Q ≠ F := by
      rwa [ne_eq, EuclideanGeometry.inversion_eq_center hr]
    refine (mem_invertCircle_iff hr hc hF hinvQF).mp ?_
    rwa [EuclideanGeometry.inversion_inversion F hr Q]

/-- Inverting twice with center `F` and radius `r ≠ 0` recovers `c` when `0 ≤ c.radius` and
`dist c.center F ≠ c.radius`. -/
theorem invertCircle_invertCircle {F : Plane} {r : ℝ} {c : EuclideanGeometry.Sphere Plane}
    (hr : r ≠ 0) (hc : 0 ≤ c.radius) (hF : dist c.center F ≠ c.radius) :
    invertCircle F r (invertCircle F r c) = c := by
  have hden := dist_sq_ne_radius_sq hc hF
  have hF' : dist (invertCircle F r c).center F ≠ (invertCircle F r c).radius := by
    rw [invertCircle_center, invertCircle_radius, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_div, abs_pow, sq_abs, ← dist_eq_norm,
      mul_div_right_comm, ne_eq]
    intro h
    have hfac : r ^ 2 / |dist c.center F ^ 2 - c.radius ^ 2| ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 hr) (abs_ne_zero.mpr hden)
    exact hF (mul_left_cancel₀ hfac h)
  have hr' : 0 ≤ (invertCircle F r c).radius := by
    rw [invertCircle_radius]
    positivity
  set s₁ := invertCircle F r (invertCircle F r c)
  have himg : (s₁ : Set Plane) = (c : Set Plane) := by
    dsimp [s₁]
    rw [← inversion_circle_not_through_center hr hr' hF',
      ← inversion_circle_not_through_center hr hc hF, ← Set.image_comp]
    have hcomp : EuclideanGeometry.inversion F r ∘ EuclideanGeometry.inversion F r = id :=
      funext (EuclideanGeometry.inversion_inversion F hr)
    rw [hcomp, Set.image_id]
  have hcen : s₁.center = c.center := by
    rcases eq_or_lt_of_le hc with hc0 | hcpos
    · have hrad1 : s₁.radius = 0 := by
        dsimp [s₁]
        rw [invertCircle_radius, invertCircle_radius, ← hc0]
        simp
      have hmem0 : c.center ∈ (c : Set Plane) := by
        rw [EuclideanGeometry.Sphere.mem_coe, EuclideanGeometry.mem_sphere, dist_self, ← hc0]
      have hmem1 : c.center ∈ s₁ := by
        change c.center ∈ (s₁ : Set Plane)
        rw [himg]
        exact hmem0
      have hd0 : dist c.center s₁.center = 0 := by
        rw [EuclideanGeometry.mem_sphere.mp hmem1, hrad1]
      exact (dist_eq_zero.mp hd0).symm
    · have hmem_orth : ∀ v : Plane, ‖v‖ = c.radius → ⟪s₁.center - c.center, v⟫ = 0 := by
        intro v hv
        have hp1 : c.center + v ∈ (s₁ : Set Plane) := by
          rw [himg, EuclideanGeometry.Sphere.mem_coe, EuclideanGeometry.mem_sphere, dist_eq_norm,
            add_sub_cancel_left, hv]
        have hp2 : c.center - v ∈ (s₁ : Set Plane) := by
          rw [himg, EuclideanGeometry.Sphere.mem_coe, EuclideanGeometry.mem_sphere, dist_eq_norm]
          have : c.center - v - c.center = -v := by abel
          rw [this, norm_neg, hv]
        have hd1 : ‖(c.center - s₁.center) + v‖ ^ 2 = s₁.radius ^ 2 := by
          have : (c.center - s₁.center) + v = (c.center + v) - s₁.center := by abel
          rw [this, ← dist_eq_norm, EuclideanGeometry.mem_sphere.mp hp1]
        have hd2 : ‖(c.center - s₁.center) - v‖ ^ 2 = s₁.radius ^ 2 := by
          have : (c.center - s₁.center) - v = (c.center - v) - s₁.center := by abel
          rw [this, ← dist_eq_norm, EuclideanGeometry.mem_sphere.mp hp2]
        rw [norm_add_sq_real] at hd1
        rw [norm_sub_sq_real] at hd2
        have hneg : ⟪s₁.center - c.center, v⟫ = -⟪c.center - s₁.center, v⟫ := by
          have : s₁.center - c.center = -(c.center - s₁.center) := by abel
          rw [this, inner_neg_left]
        linarith
      have h0 : (s₁.center - c.center) 0 = 0 := by
        have hv : ‖mkPlane c.radius 0‖ = c.radius := by
          rw [← sq_eq_sq₀ (norm_nonneg _) hcpos.le, norm_sq_plane_eq]
          simp
        have h := hmem_orth (mkPlane c.radius 0) hv
        rw [inner_plane_eq] at h
        simp only [mkPlane_apply_zero, mkPlane_apply_one, mul_zero, add_zero, mul_eq_zero] at h
        exact h.resolve_right hcpos.ne'
      have h1 : (s₁.center - c.center) 1 = 0 := by
        have hv : ‖mkPlane 0 c.radius‖ = c.radius := by
          rw [← sq_eq_sq₀ (norm_nonneg _) hcpos.le, norm_sq_plane_eq]
          simp
        have h := hmem_orth (mkPlane 0 c.radius) hv
        rw [inner_plane_eq] at h
        simp only [mkPlane_apply_zero, mkPlane_apply_one, mul_zero, zero_add, mul_eq_zero] at h
        exact h.resolve_right hcpos.ne'
      have hsub0 : s₁.center - c.center = 0 := by
        apply plane_ext
        · simp [h0]
        · simp [h1]
      exact sub_eq_zero.mp hsub0
  have hrad_eq : s₁.radius = c.radius := by
    obtain ⟨p₁, hp₁⟩ := EuclideanGeometry.Sphere.nonempty_iff.mpr hc
    have hp₁' : p₁ ∈ s₁ := by
      change p₁ ∈ (s₁ : Set Plane)
      rw [himg]
      exact hp₁
    rw [← EuclideanGeometry.mem_sphere.mp hp₁', ← Metric.mem_sphere.mp hp₁, hcen]
  rcases s₁ with ⟨c1, r1⟩
  rcases c with ⟨c0, r0⟩
  simp only [EuclideanGeometry.Sphere.mk.injEq] at hcen hrad_eq ⊢
  exact ⟨hcen, hrad_eq⟩

private theorem infDist_eq_dist_affineProj {l : AffineSubspace ℝ Plane} [Nonempty l] (X : Plane) :
    Metric.infDist X l = dist X (affineProj l X) := by
  apply le_antisymm
  · exact Metric.infDist_le_dist_of_mem (affineProj_mem l X)
  · rw [Metric.le_infDist ⟨affineProj l X, affineProj_mem l X⟩]
    intro y hy
    have hdir : y - affineProj l X ∈ l.direction :=
      AffineSubspace.vsub_mem_direction hy (affineProj_mem l X)
    have horth : X - affineProj l X ∈ l.directionᗮ :=
      sub_affineProj_mem_orthogonal l X
    have hinner : ⟪X - affineProj l X, y - affineProj l X⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal l.direction (X - affineProj l X)).mp horth
        (y - affineProj l X) hdir
    have hsub : X - y = (X - affineProj l X) - (y - affineProj l X) := by abel
    have hpyth : dist X y ^ 2 = dist X (affineProj l X) ^ 2 + dist y (affineProj l X) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hsub, norm_sub_sq_real, hinner]
      ring
    have hsq : dist X (affineProj l X) ^ 2 ≤ dist X y ^ 2 := by
      nlinarith [sq_nonneg (dist y (affineProj l X))]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq

private theorem infDist_perpBisector {a b : Plane} (hab : a ≠ b) (X : Plane) :
    Metric.infDist X (AffineSubspace.perpBisector a b) =
      |⟪X - midpoint ℝ a b, b - a⟫| / dist a b := by
  rw [infDist_eq_dist_affineProj]
  set l := AffineSubspace.perpBisector a b
  set q := affineProj l X
  have hq : q ∈ l := affineProj_mem l X
  have hm : midpoint ℝ a b ∈ l := AffineSubspace.midpoint_mem_perpBisector a b
  have hqm : q - midpoint ℝ a b ∈ l.direction := AffineSubspace.vsub_mem_direction hq hm
  rw [AffineSubspace.direction_perpBisector, Submodule.mem_orthogonal] at hqm
  have horth1 : ⟪q - midpoint ℝ a b, b - a⟫ = 0 := by
    rw [real_inner_comm]
    exact hqm (b - a) (Submodule.mem_span_singleton_self _)
  have hXq : X - q ∈ l.directionᗮ := sub_affineProj_mem_orthogonal l X
  rw [AffineSubspace.direction_perpBisector, Submodule.orthogonal_orthogonal,
    Submodule.mem_span_singleton] at hXq
  rcases hXq with ⟨t, ht⟩
  have hdecomp : X - midpoint ℝ a b = (X - q) + (q - midpoint ℝ a b) := by abel
  have hinner : ⟪X - midpoint ℝ a b, b - a⟫ = t * dist a b ^ 2 := by
    rw [hdecomp, inner_add_left, horth1, add_zero]
    change ⟪X - q, b -ᵥ a⟫ = t * dist a b ^ 2
    rw [← ht, real_inner_smul_left, real_inner_self_eq_norm_sq, vsub_eq_sub, ← dist_eq_norm,
      dist_comm]
  have hdist : dist X q = |t| * dist a b := by
    rw [dist_eq_norm, ← ht, norm_smul, Real.norm_eq_abs]
    change |t| * ‖b -ᵥ a‖ = |t| * dist a b
    rw [vsub_eq_sub, ← dist_eq_norm, dist_comm]
  have hab_pos : 0 < dist a b := dist_pos.mpr hab
  rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg (dist a b)), sq, ← mul_assoc,
    mul_div_cancel_right₀ _ hab_pos.ne', hdist]

/-- Inversion centered at `F` transforms tangency between a leading circle `L` (`F ∉ L`) and a
circle `⟨P, dist P F⟩` through `F` into tangency between `invertCircle F r L` and the inverted
line `perpBisector F (inversion F r P)`. -/
theorem areTangentCircles_focus_iff_invertCircle_isTangent {F P : Plane} {r : ℝ}
    {L : EuclideanGeometry.Sphere Plane} (hr : r ≠ 0) (hP : P ≠ F)
    (hL : 0 < L.radius) (hF : F ∉ L) :
    AreTangentCircles ⟨P, dist P F⟩ L ↔
      (invertCircle F r L).IsTangent
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P)) := by
  have hFL : dist L.center F ≠ L.radius := by
    intro h
    rw [dist_comm, ← EuclideanGeometry.mem_sphere] at h
    exact hF h
  have hden := dist_sq_ne_radius_sq hL.le hFL
  set P' := EuclideanGeometry.inversion F r P
  have hP'F : P' ≠ F := by
    rwa [ne_eq, EuclideanGeometry.inversion_eq_center hr]
  rw [← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent, infDist_perpBisector hP'F.symm]
  set α : ℝ := r ^ 2 / dist P F ^ 2
  set β : ℝ := r ^ 2 / (dist L.center F ^ 2 - L.radius ^ 2)
  have hα_pos : 0 < α := div_pos (sq_pos_of_ne_zero hr) (sq_pos_of_ne_zero (dist_ne_zero.mpr hP))
  have hβ_ne : β ≠ 0 := div_ne_zero (sq_pos_of_ne_zero hr).ne' hden
  have hP'sub : P' - F = α • (P - F) := by
    dsimp [P']
    rw [EuclideanGeometry.inversion_def]
    change (r / dist P F) ^ 2 • (P - F) + F - F = α • (P - F)
    simp [α, div_pow]
  have hdistP'F : dist P' F = α * dist P F := by
    rw [dist_eq_norm, hP'sub, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, ← dist_eq_norm]
  have hmid : midpoint ℝ F P' = F + (1 / 2 : ℝ) • (P' - F) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hinner_mid :
      2 * ⟪(invertCircle F r L).center - midpoint ℝ F P', P' - F⟫ =
        α * β * (dist P F ^ 2 + L.radius ^ 2 - dist P L.center ^ 2) := by
    have hLsub : (invertCircle F r L).center - midpoint ℝ F P' =
        β • (L.center - F) - (1 / 2 : ℝ) • (P' - F) := by
      rw [invertCircle_center, hmid]
      abel
    have hself : ⟪P - F, P - F⟫ = dist P F ^ 2 := by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
    rw [hLsub, hP'sub, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, hself]
    have h2in :
        2 * ⟪L.center - F, P - F⟫ = dist L.center F ^ 2 + dist P F ^ 2 - dist P L.center ^ 2 := by
      have hsub : (L.center - F) - (P - F) = L.center - P := by abel
      have hsq := norm_sub_sq_real (L.center - F) (P - F)
      rw [hsub, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm L.center P] at hsq
      linarith
    have hαPF : α * dist P F ^ 2 = r ^ 2 :=
      div_mul_cancel₀ _ (pow_ne_zero 2 (dist_ne_zero.mpr hP))
    have hβden : β * (dist L.center F ^ 2 - L.radius ^ 2) = r ^ 2 :=
      div_mul_cancel₀ _ hden
    calc
      2 * (β * (α * ⟪L.center - F, P - F⟫) - 1 / 2 * (α * (α * dist P F ^ 2)))
          = α * β * (2 * ⟪L.center - F, P - F⟫) - α * (α * dist P F ^ 2) := by ring
      _ = α * β * (dist L.center F ^ 2 + dist P F ^ 2 - dist P L.center ^ 2) - α * r ^ 2 := by
          rw [h2in, hαPF]
      _ = α * (β * (dist L.center F ^ 2 - L.radius ^ 2) - r ^ 2) +
            α * β * (dist P F ^ 2 + L.radius ^ 2 - dist P L.center ^ 2) := by ring
      _ = α * β * (dist P F ^ 2 + L.radius ^ 2 - dist P L.center ^ 2) := by
          rw [hβden, sub_self, mul_zero, zero_add]
  have hinf :
      |⟪(invertCircle F r L).center - midpoint ℝ F P', P' - F⟫| / dist F P' =
        (|β| / (2 * dist P F)) * |dist P F ^ 2 + L.radius ^ 2 - dist P L.center ^ 2| := by
    rw [dist_comm F P', hdistP'F]
    have habs2 :
        2 * |⟪(invertCircle F r L).center - midpoint ℝ F P', P' - F⟫| =
          α * |β| * |dist P F ^ 2 + L.radius ^ 2 - dist P L.center ^ 2| := by
      have h := congrArg abs hinner_mid
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul,
        abs_of_pos hα_pos] at h
      exact h
    have hPF_pos : 0 < dist P F := dist_pos.mpr hP
    field_simp [hα_pos.ne', hPF_pos.ne']
    linarith
  rw [hinf, invertCircle_radius]
  have hβ_abs_pos : 0 < |β| := abs_pos.mpr hβ_ne
  have hPF_pos : 0 < dist P F := dist_pos.mpr hP
  have hrad_eq :
      r ^ 2 * L.radius / |dist L.center F ^ 2 - L.radius ^ 2| = |β| * L.radius := by
    simp only [β, abs_div, abs_pow, sq_abs]
    ring
  rw [hrad_eq]
  have hstep1 :
      (|β| / (2 * dist P F)) * |dist P F ^ 2 + L.radius ^ 2 - dist P L.center ^ 2| =
        |β| * L.radius ↔
      |dist P F ^ 2 + L.radius ^ 2 - dist P L.center ^ 2| = 2 * dist P F * L.radius := by
    constructor
    · intro h
      have hmul := congrArg (· * (2 * dist P F)) h
      field_simp [hPF_pos.ne', hβ_abs_pos.ne'] at hmul
      exact hmul
    · intro h
      rw [h]
      field_simp [hPF_pos.ne']
  rw [hstep1, areTangentCircles_iff, EuclideanGeometry.Sphere.isExtTangent_iff_dist_center,
    EuclideanGeometry.Sphere.isIntTangent_iff_dist_center,
    EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
  simp only [dist_nonneg, hL.le, and_true]
  constructor
  · rintro (h | h | h)
    · rw [h]
      have :
          dist P F ^ 2 + L.radius ^ 2 - (dist P F + L.radius) ^ 2 =
            -(2 * dist P F * L.radius) := by
        ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    · rw [h]
      have :
          dist P F ^ 2 + L.radius ^ 2 - (L.radius - dist P F) ^ 2 =
            2 * dist P F * L.radius := by
        ring
      rw [this, abs_of_nonneg (by positivity)]
    · rw [dist_comm L.center P] at h
      rw [h]
      have :
          dist P F ^ 2 + L.radius ^ 2 - (dist P F - L.radius) ^ 2 =
            2 * dist P F * L.radius := by
        ring
      rw [this, abs_of_nonneg (by positivity)]
  · intro h
    have hsq : (dist P F ^ 2 + L.radius ^ 2 - dist P L.center ^ 2) ^ 2 =
        (2 * dist P F * L.radius) ^ 2 := by
      rw [← sq_abs, h]
    have hfac :
        (dist P L.center - (dist P F + L.radius)) *
          (dist P L.center + (dist P F + L.radius)) *
          ((dist P L.center - (L.radius - dist P F)) *
            (dist P L.center - (dist P F - L.radius))) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exact Or.inl (sub_eq_zero.mp h1a)
      · exfalso
        linarith [dist_nonneg (x := P) (y := L.center), dist_nonneg (x := P) (y := F), hL]
    · rcases mul_eq_zero.mp h2 with h2a | h2b
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2a))
      · rw [dist_comm L.center P]
        exact Or.inr (Or.inr (sub_eq_zero.mp h2b))

/-- Inversion centered at `F` transforms tangency between a directrix line `d` (`F ∉ d`) and a
circle `⟨P, dist P F⟩` through `F` into tangency between `invertLine F r d` and the inverted
line `perpBisector F (inversion F r P)`. -/
theorem leadingLineConic_iff_invertLine_isTangent {F P : Plane} {r : ℝ}
    {d : AffineSubspace ℝ Plane} (hd : IsLine d) (hr : r ≠ 0) (hP : P ≠ F) (hF : F ∉ d) :
    have : Nonempty d := hd.nonempty.to_subtype
    P ∈ leadingLineConicLocus d F ↔
      (invertLine F r d).IsTangent
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P)) := by
  dsimp only
  have : Nonempty d := hd.nonempty.to_subtype
  have : Nonempty (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P)) :=
    ⟨midpoint ℝ F (EuclideanGeometry.inversion F r P),
      AffineSubspace.midpoint_mem_perpBisector _ _⟩
  set F' := EuclideanGeometry.reflection d F
  have hF'F : F' ≠ F := fun h ↦ hF ((EuclideanGeometry.reflection_eq_self_iff F).mp h)
  have hP'F : EuclideanGeometry.inversion F r P ≠ F := by
    rwa [ne_eq, EuclideanGeometry.inversion_eq_center hr]
  have hd_eq : d = AffineSubspace.perpBisector F F' := by
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ hd.nonempty
      (EuclideanGeometry.le_perpBisector_self_reflection d F)
    apply Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (EuclideanGeometry.le_perpBisector_self_reflection d F))
    rw [AffineSubspace.direction_perpBisector]
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (F' -ᵥ F))
    have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
    have hspan : Module.finrank ℝ (ℝ ∙ (F' -ᵥ F)) = 1 :=
      finrank_span_singleton (vsub_ne_zero.mpr hF'F)
    rw [isLine_iff] at hd
    linarith
  rw [mem_leadingLineConicLocus_iff, ← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent,
    ← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent]
  have hinf_d : Metric.infDist P d = Metric.infDist P (AffineSubspace.perpBisector F F') :=
    congrArg (fun s : AffineSubspace ℝ Plane ↦ Metric.infDist P s) hd_eq
  rw [hinf_d, infDist_perpBisector hF'F.symm, infDist_perpBisector hP'F.symm, invertLine_center,
    invertLine_radius]
  set α : ℝ := r ^ 2 / dist P F ^ 2
  set β : ℝ := r ^ 2 / dist F' F ^ 2
  have hα_pos : 0 < α := div_pos (sq_pos_of_ne_zero hr) (sq_pos_of_ne_zero (dist_ne_zero.mpr hP))
  have hβ_pos : 0 < β :=
    div_pos (sq_pos_of_ne_zero hr) (sq_pos_of_ne_zero (dist_ne_zero.mpr hF'F))
  have hP'sub : EuclideanGeometry.inversion F r P - F = α • (P - F) := by
    rw [EuclideanGeometry.inversion_def]
    change (r / dist P F) ^ 2 • (P - F) + F - F = α • (P - F)
    simp [α, div_pow]
  have hF''sub : EuclideanGeometry.inversion F r F' - F = β • (F' - F) := by
    rw [EuclideanGeometry.inversion_def]
    change (r / dist F' F) ^ 2 • (F' - F) + F - F = β • (F' - F)
    simp [β, div_pow]
  have hmidP' : midpoint ℝ F (EuclideanGeometry.inversion F r P) =
      F + (1 / 2 : ℝ) • (EuclideanGeometry.inversion F r P - F) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have hmidF' : midpoint ℝ F F' = F + (1 / 2 : ℝ) • (F' - F) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have hdistP'F : dist F (EuclideanGeometry.inversion F r P) = α * dist P F := by
    rw [dist_comm, dist_eq_norm, hP'sub, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos,
      ← dist_eq_norm]
  have hdistF''F : dist (EuclideanGeometry.inversion F r F') F = β * dist F' F := by
    rw [dist_eq_norm, hF''sub, norm_smul, Real.norm_eq_abs, abs_of_pos hβ_pos, ← dist_eq_norm]
  have h1 :
      |⟪P - midpoint ℝ F F', F' - F⟫| / dist F F' =
        |⟪P - F, F' - F⟫ - (1 / 2 : ℝ) * dist F' F ^ 2| / dist F' F := by
    have hsub : P - midpoint ℝ F F' = (P - F) - (1 / 2 : ℝ) • (F' - F) := by
      rw [hmidF']; abel
    rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← dist_eq_norm,
      dist_comm F F']
  have h2 :
      |⟪EuclideanGeometry.inversion F r F' -
            midpoint ℝ F (EuclideanGeometry.inversion F r P),
          EuclideanGeometry.inversion F r P - F⟫| /
        dist F (EuclideanGeometry.inversion F r P) =
      (β / dist P F) * |⟪P - F, F' - F⟫ - (1 / 2 : ℝ) * dist F' F ^ 2| := by
    have hsub :
        EuclideanGeometry.inversion F r F' -
            midpoint ℝ F (EuclideanGeometry.inversion F r P) =
          β • (F' - F) - (1 / 2 : ℝ) • (α • (P - F)) := by
      rw [hmidP']
      calc
        EuclideanGeometry.inversion F r F' -
            (F + (1 / 2 : ℝ) • (EuclideanGeometry.inversion F r P - F))
            = (EuclideanGeometry.inversion F r F' - F) -
                (1 / 2 : ℝ) • (EuclideanGeometry.inversion F r P - F) := by abel
        _ = β • (F' - F) - (1 / 2 : ℝ) • (α • (P - F)) := by rw [hF''sub, hP'sub]
    have hself : ⟪P - F, P - F⟫ = dist P F ^ 2 := by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
    rw [hsub, hP'sub, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, hself,
      hdistP'F, real_inner_comm (F' - F) (P - F)]
    have hαPF : α * dist P F ^ 2 = r ^ 2 :=
      div_mul_cancel₀ _ (pow_ne_zero 2 (dist_ne_zero.mpr hP))
    have hβFF : β * dist F' F ^ 2 = r ^ 2 :=
      div_mul_cancel₀ _ (pow_ne_zero 2 (dist_ne_zero.mpr hF'F))
    have hrew :
        β * (α * ⟪P - F, F' - F⟫) - 1 / 2 * (α * (α * dist P F ^ 2)) =
          α * β * (⟪P - F, F' - F⟫ - (1 / 2 : ℝ) * dist F' F ^ 2) := by
      calc
        β * (α * ⟪P - F, F' - F⟫) - 1 / 2 * (α * (α * dist P F ^ 2))
            = α * β * ⟪P - F, F' - F⟫ - 1 / 2 * α * r ^ 2 := by rw [hαPF]; ring
        _ = α * β * ⟪P - F, F' - F⟫ - 1 / 2 * α * (β * dist F' F ^ 2) := by rw [hβFF]
        _ = α * β * (⟪P - F, F' - F⟫ - (1 / 2 : ℝ) * dist F' F ^ 2) := by ring
    rw [real_inner_comm (P - F) (F' - F), hrew, abs_mul, abs_of_pos (mul_pos hα_pos hβ_pos)]
    have hPF_pos : 0 < dist P F := dist_pos.mpr hP
    field_simp [hα_pos.ne', hPF_pos.ne']
  rw [h1, h2, hdistF''F]
  have hPF_pos : 0 < dist P F := dist_pos.mpr hP
  have hFF_pos : 0 < dist F' F := dist_pos.mpr hF'F
  set A : ℝ := |⟪P - F, F' - F⟫ - (1 / 2 : ℝ) * dist F' F ^ 2|
  dsimp only
  constructor
  · intro h
    rw [div_eq_iff hFF_pos.ne'] at h
    rw [h]
    calc
      β / dist P F * (dist P F * dist F' F)
          = (β / dist P F * dist P F) * dist F' F := by ring
      _ = β * dist F' F := by rw [div_mul_cancel₀ _ hPF_pos.ne']
  · intro h
    rw [div_eq_iff hFF_pos.ne']
    have hmul : β * A = β * (dist P F * dist F' F) := by
      calc
        β * A = (β / dist P F * dist P F) * A := by rw [div_mul_cancel₀ _ hPF_pos.ne']
        _ = (β / dist P F * A) * dist P F := by ring
        _ = (β * dist F' F) * dist P F := by rw [h]
        _ = β * (dist P F * dist F' F) := by ring
    exact mul_left_cancel₀ hβ_pos.ne' hmul

/-! ### 2. Subsection 3.1: Conic Section from Focus and Three Points -/

/-- **Subsection 3.1 (Central conic case)**: Given focus `F` and three points `P₁, P₂, P₃ ≠ F`,
a circle `L` (`0 < L.radius`, `F ∉ L`) is a leading circle for a conic through `P₁, P₂, P₃` if
and only if its inverted image `invertCircle F r L` is tangent to the three inverted lines
`ℓᵢ = perpBisector F (inversion F r Pᵢ)`. -/
theorem conic_from_focus_and_three_points_circle {F P₁ P₂ P₃ : Plane} {r : ℝ}
    {L : EuclideanGeometry.Sphere Plane} (hr : r ≠ 0)
    (h₁ : P₁ ≠ F) (h₂ : P₂ ≠ F) (h₃ : P₃ ≠ F) (hL : 0 < L.radius) (hF : F ∉ L) :
    (P₁ ∈ leadingCircleConicLocus L F ∧
      P₂ ∈ leadingCircleConicLocus L F ∧
      P₃ ∈ leadingCircleConicLocus L F) ↔
      (invertCircle F r L).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₁)) ∧
        (invertCircle F r L).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₂)) ∧
        (invertCircle F r L).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₃)) := by
  simp only [mem_leadingCircleConicLocus_iff,
    areTangentCircles_focus_iff_invertCircle_isTangent hr h₁ hL hF,
    areTangentCircles_focus_iff_invertCircle_isTangent hr h₂ hL hF,
    areTangentCircles_focus_iff_invertCircle_isTangent hr h₃ hL hF]

/-- **Subsection 3.1 (Parabola case)**: Given focus `F` and three points `P₁, P₂, P₃ ≠ F`,
a line `d` (`IsLine d`, `F ∉ d`) is a directrix for a parabola through `P₁, P₂, P₃` if and
only if its inverted circle `invertLine F r d` passes through `F` and is tangent to the three
inverted lines `ℓᵢ = perpBisector F (inversion F r Pᵢ)`. -/
theorem conic_from_focus_and_three_points_line {F P₁ P₂ P₃ : Plane} {r : ℝ}
    {d : AffineSubspace ℝ Plane} (hd : IsLine d) (hr : r ≠ 0)
    (h₁ : P₁ ≠ F) (h₂ : P₂ ≠ F) (h₃ : P₃ ≠ F) (hF : F ∉ d) :
    have : Nonempty d := hd.nonempty.to_subtype
    (P₁ ∈ leadingLineConicLocus d F ∧
      P₂ ∈ leadingLineConicLocus d F ∧
      P₃ ∈ leadingLineConicLocus d F) ↔
      F ∈ invertLine F r d ∧
        (invertLine F r d).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₁)) ∧
        (invertLine F r d).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₂)) ∧
        (invertLine F r d).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₃)) := by
  dsimp only
  have : Nonempty d := hd.nonempty.to_subtype
  have hFin : F ∈ invertLine F r d := by
    rw [EuclideanGeometry.mem_sphere, invertLine_center, invertLine_radius, dist_comm]
  have hiff₁ : P₁ ∈ leadingLineConicLocus d F ↔
      (invertLine F r d).IsTangent
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₁)) :=
    leadingLineConic_iff_invertLine_isTangent hd hr h₁ hF
  have hiff₂ : P₂ ∈ leadingLineConicLocus d F ↔
      (invertLine F r d).IsTangent
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₂)) :=
    leadingLineConic_iff_invertLine_isTangent hd hr h₂ hF
  have hiff₃ : P₃ ∈ leadingLineConicLocus d F ↔
      (invertLine F r d).IsTangent
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P₃)) :=
    leadingLineConic_iff_invertLine_isTangent hd hr h₃ hF
  rw [hiff₁, hiff₂, hiff₃]
  exact ⟨fun h ↦ ⟨hFin, h⟩, fun ⟨_, h⟩ ↦ h⟩


/-! ### 3. Contact-Point Inversion Correspondence -/

private lemma isTangentAt_of_isTangent_of_mem {s : EuclideanGeometry.Sphere Plane}
    {as : AffineSubspace ℝ Plane} {p : Plane} (htan : s.IsTangent as) (hs : p ∈ s)
    (has : p ∈ as) : s.IsTangentAt p as := by
  obtain ⟨q, hq⟩ := htan
  rwa [hq.eq_of_mem_of_mem hs has]

private lemma collinear_center_self_inversion (F T : Plane) (r : ℝ) :
    Collinear ℝ ({F, T, EuclideanGeometry.inversion F r T} : Set Plane) := by
  refine collinear_triple_of_mem_affineSpan_pair
    (left_mem_affineSpan_pair ℝ F T) (right_mem_affineSpan_pair ℝ F T) ?_
  rw [EuclideanGeometry.inversion_def]
  dsimp only
  rw [← AffineMap.lineMap_apply]
  exact AffineMap.lineMap_mem_affineSpan_pair ((r / dist T F) ^ 2) F T

private lemma mem_sphere_of_mem_perpBisector_inversion {F P T : Plane} {r : ℝ}
    (hr : r ≠ 0) (hP : P ≠ F)
    (hmem : T ∈ AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P)) :
    EuclideanGeometry.inversion F r T ∈ (⟨P, dist P F⟩ : EuclideanGeometry.Sphere Plane) := by
  have himg := inversion_circle_through_center_eq_perpBisector hr hP
  have hT_in : T ∈ EuclideanGeometry.inversion F r ''
      ((⟨P, dist P F⟩ : EuclideanGeometry.Sphere Plane) : Set Plane) := by
    rw [himg]
    exact Set.mem_insert_of_mem F hmem
  rcases hT_in with ⟨Q, hQ, rfl⟩
  rwa [EuclideanGeometry.inversion_inversion F hr Q]

private lemma isTangentAt_circle_of_areTangentCircles
    {s₁ s₂ : EuclideanGeometry.Sphere Plane} {p : Plane}
    (htan : AreTangentCircles s₁ s₂) (h1 : p ∈ s₁) (h2 : p ∈ s₂) :
    s₁.IsExtTangentAt s₂ p ∨ s₁.IsIntTangentAt s₂ p ∨ s₂.IsIntTangentAt s₁ p := by
  rw [areTangentCircles_iff] at htan
  have hd1 : dist s₁.center p = s₁.radius := by
    rw [dist_comm]
    exact EuclideanGeometry.mem_sphere.mp h1
  have hd2 : dist s₂.center p = s₂.radius := by
    rw [dist_comm]
    exact EuclideanGeometry.mem_sphere.mp h2
  rcases htan with hext | hint1 | hint2
  · left
    refine ⟨h1, h2, dist_add_dist_eq_iff.mp ?_⟩
    rw [hext.dist_center, hd1, dist_comm p s₂.center, hd2]
  · right; left
    refine ⟨h1, h2, dist_add_dist_eq_iff.mp ?_⟩
    rw [dist_comm s₂.center s₁.center, hint1.dist_center, hd1, hd2, sub_add_cancel]
  · right; right
    refine ⟨h2, h1, dist_add_dist_eq_iff.mp ?_⟩
    rw [dist_comm s₁.center s₂.center, hint2.dist_center, hd2, hd1, sub_add_cancel]

private lemma line_eq_perpBisector_reflection {F : Plane} {d : AffineSubspace ℝ Plane}
    (hd : IsLine d) (hF : F ∉ d) :
    have : Nonempty d := hd.nonempty.to_subtype
    d = AffineSubspace.perpBisector F (EuclideanGeometry.reflection d F) := by
  have : Nonempty d := hd.nonempty.to_subtype
  have hF'F : EuclideanGeometry.reflection d F ≠ F :=
    fun h ↦ hF ((EuclideanGeometry.reflection_eq_self_iff F).mp h)
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_ hd.nonempty
    (EuclideanGeometry.le_perpBisector_self_reflection d F)
  apply Submodule.eq_of_le_of_finrank_eq
    (AffineSubspace.direction_le (EuclideanGeometry.le_perpBisector_self_reflection d F))
  rw [AffineSubspace.direction_perpBisector]
  have hsum :=
    Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (EuclideanGeometry.reflection d F -ᵥ F))
  have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hspan : Module.finrank ℝ (ℝ ∙ (EuclideanGeometry.reflection d F -ᵥ F)) = 1 :=
    finrank_span_singleton (vsub_ne_zero.mpr hF'F)
  rw [isLine_iff] at hd
  linarith

/-- Contact-point inversion correspondence for a leading circle: if `T` is the point of tangency
between `invertCircle F r L` and the inverted line `perpBisector F (inversion F r P)`, then
`T ≠ F`, its inverse image `T' = inversion F r T` lies on both `L` and `⟨P, dist P F⟩`, is
collinear with `F` and `T`, and is the point of circle-circle tangency between `⟨P, dist P F⟩`
and `L`. -/
theorem inversion_contact_point_circle {F P T : Plane} {r : ℝ}
    {L : EuclideanGeometry.Sphere Plane} (hr : r ≠ 0) (hP : P ≠ F) (hL : 0 < L.radius)
    (hF : F ∉ L)
    (hT : (invertCircle F r L).IsTangentAt T
      (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P))) :
    T ≠ F ∧
      EuclideanGeometry.inversion F r T ∈ L ∧
      EuclideanGeometry.inversion F r T ∈ (⟨P, dist P F⟩ : EuclideanGeometry.Sphere Plane) ∧
      Collinear ℝ ({F, T, EuclideanGeometry.inversion F r T} : Set Plane) ∧
      ((⟨P, dist P F⟩ : EuclideanGeometry.Sphere Plane).IsExtTangentAt L
          (EuclideanGeometry.inversion F r T) ∨
        (⟨P, dist P F⟩ : EuclideanGeometry.Sphere Plane).IsIntTangentAt L
          (EuclideanGeometry.inversion F r T) ∨
        L.IsIntTangentAt ⟨P, dist P F⟩ (EuclideanGeometry.inversion F r T)) := by
  have hFL : dist L.center F ≠ L.radius := by
    intro h
    rw [dist_comm, ← EuclideanGeometry.mem_sphere] at h
    exact hF h
  have hT_img : T ∈ EuclideanGeometry.inversion F r '' (L : Set Plane) := by
    rw [inversion_circle_not_through_center hr hL.le hFL]
    exact hT.mem_sphere
  rcases hT_img with ⟨Q, hQL, hQT⟩
  have hinvT : EuclideanGeometry.inversion F r T = Q := by
    rw [← hQT, EuclideanGeometry.inversion_inversion F hr Q]
  have hT'L : EuclideanGeometry.inversion F r T ∈ L := by
    rwa [hinvT]
  have hTF : T ≠ F := by
    intro h
    have hQF : Q = F := (EuclideanGeometry.inversion_eq_center hr).mp (hQT.trans h)
    exact hF (hQF ▸ hQL)
  have hT'P : EuclideanGeometry.inversion F r T ∈
      (⟨P, dist P F⟩ : EuclideanGeometry.Sphere Plane) :=
    mem_sphere_of_mem_perpBisector_inversion hr hP hT.mem_space
  have htan : AreTangentCircles ⟨P, dist P F⟩ L :=
    (areTangentCircles_focus_iff_invertCircle_isTangent hr hP hL hF).mpr hT.isTangent
  exact ⟨hTF, hT'L, hT'P, collinear_center_self_inversion F T r,
    isTangentAt_circle_of_areTangentCircles htan hT'P hT'L⟩

/-- Contact-point inversion correspondence for a leading line (directrix): if `T ≠ F` is the
point of tangency between `invertLine F r d` and the inverted line
`perpBisector F (inversion F r P)`, then its inverse image `T' = inversion F r T` lies on both
`d` and `⟨P, dist P F⟩`, is collinear with `F` and `T`, and is the point of tangency of
`⟨P, dist P F⟩` with `d`. -/
theorem inversion_contact_point_line {F P T : Plane} {r : ℝ}
    {d : AffineSubspace ℝ Plane} (hd : IsLine d) (hr : r ≠ 0) (hP : P ≠ F) (hF : F ∉ d)
    (hTF : T ≠ F)
    (hT : have : Nonempty d := hd.nonempty.to_subtype
      (invertLine F r d).IsTangentAt T
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r P))) :
    EuclideanGeometry.inversion F r T ∈ d ∧
      EuclideanGeometry.inversion F r T ∈ (⟨P, dist P F⟩ : EuclideanGeometry.Sphere Plane) ∧
      Collinear ℝ ({F, T, EuclideanGeometry.inversion F r T} : Set Plane) ∧
      (⟨P, dist P F⟩ : EuclideanGeometry.Sphere Plane).IsTangentAt
        (EuclideanGeometry.inversion F r T) d := by
  dsimp only at hT
  have : Nonempty d := hd.nonempty.to_subtype
  set F' := EuclideanGeometry.reflection d F
  have hF'F : F' ≠ F := fun h ↦ hF ((EuclideanGeometry.reflection_eq_self_iff F).mp h)
  have hd_eq : d = AffineSubspace.perpBisector F F' := line_eq_perpBisector_reflection hd hF
  set y := EuclideanGeometry.inversion F r F'
  have hyF : y ≠ F := by rwa [ne_eq, EuclideanGeometry.inversion_eq_center hr]
  have hT_sphere : T ∈ (⟨y, dist y F⟩ : EuclideanGeometry.Sphere Plane) := by
    have hmem := hT.mem_sphere
    rw [EuclideanGeometry.mem_sphere, invertLine_center, invertLine_radius] at hmem
    exact EuclideanGeometry.mem_sphere.mpr hmem
  have himg := inversion_circle_through_center_eq_perpBisector hr hyF
  have hT'_ins : EuclideanGeometry.inversion F r T ∈
      insert F (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F r y) : Set Plane) := by
    rw [← himg]
    exact ⟨T, hT_sphere, rfl⟩
  have hT'F : EuclideanGeometry.inversion F r T ≠ F := by
    rwa [ne_eq, EuclideanGeometry.inversion_eq_center hr]
  have hT'd : EuclideanGeometry.inversion F r T ∈ d := by
    rw [Set.mem_insert_iff] at hT'_ins
    have hpb := hT'_ins.resolve_left hT'F
    rwa [EuclideanGeometry.inversion_inversion F hr F', ← hd_eq] at hpb
  have hT'P : EuclideanGeometry.inversion F r T ∈
      (⟨P, dist P F⟩ : EuclideanGeometry.Sphere Plane) :=
    mem_sphere_of_mem_perpBisector_inversion hr hP hT.mem_space
  have htan : (⟨P, dist P F⟩ : EuclideanGeometry.Sphere Plane).IsTangent d := by
    have hloc : P ∈ leadingLineConicLocus d F :=
      (leadingLineConic_iff_invertLine_isTangent hd hr hP hF).mpr hT.isTangent
    rwa [mem_leadingLineConicLocus_iff] at hloc
  exact ⟨hT'd, hT'P, collinear_center_self_inversion F T r,
    isTangentAt_of_isTangent_of_mem htan hT'P hT'd⟩


/-! ### 4. Non-vacuity Witnesses -/

private lemma dist_mkPlane_eq {x₁ y₁ x₂ y₂ r : ℝ} (hr : 0 ≤ r)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    dist (mkPlane x₁ y₁) (mkPlane x₂ y₂) = r := by
  refine (sq_eq_sq₀ dist_nonneg hr).mp ?_; rw [dist_sq_plane_eq]; simpa using h

private lemma vertLine_isLine (a : ℝ) : IsLine (lineThrough (mkPlane a 0) (mkPlane a 1)) :=
  lineThrough_isLine (fun h ↦ by have := congrArg (fun p : Plane ↦ p 1) h; norm_num at this)

private lemma mem_vertLine_iff (a : ℝ) (X : Plane) :
    X ∈ lineThrough (mkPlane a 0) (mkPlane a 1) ↔ X 0 = a := by
  rw [mem_lineThrough_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by rw [h]; simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add],
    fun h0 ↦ ⟨X 1, by ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h0]⟩⟩

private lemma affineProj_vertLine (a x y : ℝ) :
    have : Nonempty (lineThrough (mkPlane a 0) (mkPlane a 1)) :=
      (vertLine_isLine a).nonempty.to_subtype
    affineProj (lineThrough (mkPlane a 0) (mkPlane a 1)) (mkPlane x y) = mkPlane a y := by
  have : Nonempty (lineThrough (mkPlane a 0) (mkPlane a 1)) :=
    (vertLine_isLine a).nonempty.to_subtype
  have hbase : mkPlane a y ∈ lineThrough (mkPlane a 0) (mkPlane a 1) :=
    (mem_vertLine_iff a _).mpr (by simp)
  have horth : mkPlane (x - a) 0 ∈ (lineThrough (mkPlane a 0) (mkPlane a 1)).directionᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    have hw0 : w 0 = 0 := by
      have h := (mem_vertLine_iff a _).mp
        (AffineSubspace.vadd_mem_of_mem_direction hw (left_mem_lineThrough _ _))
      simp only [vadd_eq_add, PiLp.add_apply, mkPlane_apply_zero] at h; linarith
    rw [inner_plane_eq, hw0]; simp
  have hsplit : mkPlane x y = mkPlane a y + mkPlane (x - a) 0 := by ext <;> simp
  rw [hsplit]; exact affineProj_add_orthogonal hbase horth


/-- Concrete rational non-vacuity witness for `conic_from_focus_and_three_points_circle` on the
ellipse with focus `F = (3, 0)`, leading circle `L = ⟨(-3, 0), 10⟩`, and points `(5, 0)`,
`(-5, 0)`, `(0, 4)`. -/
theorem conic_from_focus_and_three_points_circle_nonvacuous :
    let F := mkPlane 3 0; let P₁ := mkPlane 5 0; let P₂ := mkPlane (-5) 0; let P₃ := mkPlane 0 4
    let L : EuclideanGeometry.Sphere Plane := ⟨mkPlane (-3) 0, 10⟩
    (1 : ℝ) ≠ 0 ∧ P₁ ≠ F ∧ P₂ ≠ F ∧ P₃ ≠ F ∧ 0 < L.radius ∧ F ∉ L ∧
      (invertCircle F 1 L).IsTangent
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P₁)) ∧
      (invertCircle F 1 L).IsTangent
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P₂)) ∧
      (invertCircle F 1 L).IsTangent
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P₃)) := by
  intro F P₁ P₂ P₃ L
  have h₁ : P₁ ≠ F := fun h ↦ by have := congrArg (fun p : Plane ↦ p 0) h; norm_num [P₁, F] at this
  have h₂ : P₂ ≠ F := fun h ↦ by have := congrArg (fun p : Plane ↦ p 0) h; norm_num [P₂, F] at this
  have h₃ : P₃ ≠ F := fun h ↦ by have := congrArg (fun p : Plane ↦ p 0) h; norm_num [P₃, F] at this
  have hL : 0 < L.radius := by norm_num [L]
  have hF : F ∉ L := by
    rw [EuclideanGeometry.mem_sphere, dist_mkPlane_eq (r := 6) (by norm_num) (by norm_num)]
    norm_num [L]
  have hmem : ∀ P : Plane, dist P F + dist P L.center = 10 → P ∈ leadingCircleConicLocus L F := by
    intro P hsum
    rw [mem_leadingCircleConicLocus_iff, areTangentCircles_iff]; right; left
    rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]; exact ⟨by linarith, dist_nonneg,
      hL.le⟩
  have hm₁ : P₁ ∈ leadingCircleConicLocus L F := hmem P₁ (by
    rw [dist_mkPlane_eq (r := 2) (by norm_num) (by norm_num),
      dist_mkPlane_eq (r := 8) (by norm_num) (by norm_num)]; norm_num)
  have hm₂ : P₂ ∈ leadingCircleConicLocus L F := hmem P₂ (by
    rw [dist_mkPlane_eq (r := 8) (by norm_num) (by norm_num),
      dist_mkPlane_eq (r := 2) (by norm_num) (by norm_num)]; norm_num)
  have hm₃ : P₃ ∈ leadingCircleConicLocus L F := hmem P₃ (by
    rw [dist_mkPlane_eq (r := 5) (by norm_num) (by norm_num),
      dist_mkPlane_eq (r := 5) (by norm_num) (by norm_num)]; norm_num)
  have hres := (conic_from_focus_and_three_points_circle one_ne_zero h₁ h₂ h₃ hL hF).mp
    ⟨hm₁, hm₂, hm₃⟩
  exact ⟨one_ne_zero, h₁, h₂, h₃, hL, hF, hres.1, hres.2.1, hres.2.2⟩

/-- Concrete rational non-vacuity witness for `conic_from_focus_and_three_points_line` on the
parabola `y² = 4x` with focus `F = (1, 0)`, directrix `x = -1`, and points `(0, 0)`, `(1, 2)`,
`(1, -2)`. -/
theorem conic_from_focus_and_three_points_line_nonvacuous :
    let F := mkPlane 1 0; let P₁ := mkPlane 0 0; let P₂ := mkPlane 1 2; let P₃ := mkPlane 1 (-2)
    let d := lineThrough (mkPlane (-1) 0) (mkPlane (-1) 1)
    ∃ (hd : IsLine d),
      have : Nonempty d := hd.nonempty.to_subtype
      (1 : ℝ) ≠ 0 ∧ P₁ ≠ F ∧ P₂ ≠ F ∧ P₃ ≠ F ∧ F ∉ d ∧ F ∈ invertLine F 1 d ∧
        (invertLine F 1 d).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P₁)) ∧
        (invertLine F 1 d).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P₂)) ∧
        (invertLine F 1 d).IsTangent
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P₃)) := by
  intro F P₁ P₂ P₃ d
  refine ⟨vertLine_isLine (-1), ?_⟩
  have : Nonempty d := (vertLine_isLine (-1)).nonempty.to_subtype
  have h₁ : P₁ ≠ F := fun h ↦ by have := congrArg (fun p : Plane ↦ p 0) h; norm_num [P₁, F] at this
  have h₂ : P₂ ≠ F := fun h ↦ by have := congrArg (fun p : Plane ↦ p 1) h; norm_num [P₂, F] at this
  have h₃ : P₃ ≠ F := fun h ↦ by have := congrArg (fun p : Plane ↦ p 1) h; norm_num [P₃, F] at this
  have hF : F ∉ d := by rw [mem_vertLine_iff]; norm_num [F]
  have hpar : ∀ x y r : ℝ, 0 ≤ r → (x - 1) ^ 2 + y ^ 2 = r ^ 2 → (x + 1) ^ 2 = r ^ 2 →
      mkPlane x y ∈ leadingLineConicLocus d F := by
    intro x y r hr0 h1 h2
    rw [mem_leadingLineConicLocus_iff, ← EuclideanGeometry.Sphere.infDist_eq_radius_iff_isTangent,
      infDist_eq_dist_affineProj, affineProj_vertLine (-1) x y]
    dsimp only; rw [dist_mkPlane_eq hr0 (by linarith), dist_mkPlane_eq hr0 (by linarith)]
  have hres := (conic_from_focus_and_three_points_line (vertLine_isLine (-1)) one_ne_zero
    h₁ h₂ h₃ hF).mp ⟨hpar 0 0 1 (by norm_num) (by norm_num) (by norm_num),
      hpar 1 2 2 (by norm_num) (by norm_num) (by norm_num),
      hpar 1 (-2) 2 (by norm_num) (by norm_num) (by norm_num)⟩
  exact ⟨one_ne_zero, h₁, h₂, h₃, hF, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- Concrete rational non-vacuity witness for `inversion_contact_point_circle` on the ellipse
with focus `F = (3, 0)`, leading circle `L = ⟨(-3, 0), 10⟩`, point `P = (5, 0)`, and inverted
contact point `T = (13/4, 0)`. -/
theorem inversion_contact_point_circle_nonvacuous :
    let F := mkPlane 3 0; let P := mkPlane 5 0; let T := mkPlane (13 / 4) 0
    let L : EuclideanGeometry.Sphere Plane := ⟨mkPlane (-3) 0, 10⟩
    (1 : ℝ) ≠ 0 ∧ P ≠ F ∧ 0 < L.radius ∧ F ∉ L ∧
      (invertCircle F 1 L).IsTangentAt T
        (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P)) := by
  intro F P T L
  obtain ⟨hr, hP, _, _, hL, hF, htan, _, _⟩ := conic_from_focus_and_three_points_circle_nonvacuous
  have hFL : dist L.center F ≠ L.radius := by
    intro h
    rw [dist_comm, ← EuclideanGeometry.mem_sphere] at h
    exact hF h
  have hT'_eq : EuclideanGeometry.inversion F 1 (mkPlane 7 0) = T := by
    rw [EuclideanGeometry.inversion_def]
    dsimp only [F, T]
    rw [dist_mkPlane_eq (r := 4) (by norm_num) (by norm_num)]
    apply plane_ext <;>
      simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, mkPlane_apply_zero, mkPlane_apply_one] <;>
      norm_num
  have hT'F : mkPlane 7 0 ≠ F := fun h ↦ by
    have := congrArg (fun p : Plane ↦ p 0) h; norm_num [F] at this
  have hT'L : mkPlane 7 0 ∈ L := by
    rw [EuclideanGeometry.mem_sphere]
    exact dist_mkPlane_eq (r := 10) (by norm_num) (by norm_num)
  have hTs : T ∈ invertCircle F 1 L := by
    rw [← hT'_eq]
    exact (mem_invertCircle_iff hr hL.le hFL hT'F).mpr hT'L
  have hP'_eq : EuclideanGeometry.inversion F 1 P = mkPlane (7 / 2) 0 := by
    rw [EuclideanGeometry.inversion_def]
    dsimp only [F, P]
    rw [dist_mkPlane_eq (r := 2) (by norm_num) (by norm_num)]
    apply plane_ext <;>
      simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, mkPlane_apply_zero, mkPlane_apply_one] <;>
      norm_num
  have hT_mid : T = midpoint ℝ F (EuclideanGeometry.inversion F 1 P) := by
    rw [hP'_eq, midpoint_eq_smul_add, invOf_eq_inv]
    apply plane_ext <;>
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, F, T,
        mkPlane_apply_zero, mkPlane_apply_one] <;>
      norm_num
  have hTpb : T ∈ AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P) := by
    rw [hT_mid]
    exact AffineSubspace.midpoint_mem_perpBisector _ _
  exact ⟨hr, hP, hL, hF, isTangentAt_of_isTangent_of_mem htan hTs hTpb⟩

/-- Concrete rational non-vacuity witness for `inversion_contact_point_line` on the parabola
`y² = 4x` with focus `F = (1, 0)`, directrix `x = -1`, point `P = (0, 0)`, and inverted contact
point `T = (1/2, 0)`. -/
theorem inversion_contact_point_line_nonvacuous :
    let F := mkPlane 1 0; let P := mkPlane 0 0; let T := mkPlane (1 / 2) 0
    let d := lineThrough (mkPlane (-1) 0) (mkPlane (-1) 1)
    ∃ (hd : IsLine d),
      have : Nonempty d := hd.nonempty.to_subtype
      (1 : ℝ) ≠ 0 ∧ P ≠ F ∧ F ∉ d ∧ T ≠ F ∧
        (invertLine F 1 d).IsTangentAt T
          (AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P)) := by
  intro F P T d
  obtain ⟨hd, hr, hP, _, _, hF, _, htan, _, _⟩ := conic_from_focus_and_three_points_line_nonvacuous
  refine ⟨hd, ?_⟩
  have : Nonempty d := hd.nonempty.to_subtype
  have hTF : T ≠ F := fun h ↦ by
    have := congrArg (fun p : Plane ↦ p 0) h; norm_num [T, F] at this
  have hT'_eq : EuclideanGeometry.inversion F 1 (mkPlane (-1) 0) = T := by
    rw [EuclideanGeometry.inversion_def]
    dsimp only [F, T]
    rw [dist_mkPlane_eq (r := 2) (by norm_num) (by norm_num)]
    apply plane_ext <;>
      simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, mkPlane_apply_zero, mkPlane_apply_one] <;>
      norm_num
  set F' := EuclideanGeometry.reflection d F
  have hF'F : F' ≠ F := fun h ↦ hF ((EuclideanGeometry.reflection_eq_self_iff F).mp h)
  have hd_eq : d = AffineSubspace.perpBisector F F' := line_eq_perpBisector_reflection hd hF
  set y := EuclideanGeometry.inversion F 1 F'
  have hyF : y ≠ F := by rwa [ne_eq, EuclideanGeometry.inversion_eq_center hr]
  have himg := inversion_circle_through_center_eq_perpBisector hr hyF
  have hmem_d : mkPlane (-1) 0 ∈ d := left_mem_lineThrough _ _
  have hmem_img : mkPlane (-1) 0 ∈ EuclideanGeometry.inversion F 1 ''
      ((⟨y, dist y F⟩ : EuclideanGeometry.Sphere Plane) : Set Plane) := by
    rw [himg, EuclideanGeometry.inversion_inversion F hr F', ← hd_eq]
    exact Set.mem_insert_of_mem F hmem_d
  rcases hmem_img with ⟨Q, hQ, hQT'⟩
  have hQ_eq : Q = T := by
    rw [← hT'_eq, ← hQT', EuclideanGeometry.inversion_inversion F hr Q]
  have hTs : T ∈ invertLine F 1 d := by
    rw [← hQ_eq]
    rw [EuclideanGeometry.mem_sphere, invertLine_center, invertLine_radius]
    exact EuclideanGeometry.mem_sphere.mp hQ
  have hP'_eq : EuclideanGeometry.inversion F 1 P = mkPlane 0 0 := by
    rw [EuclideanGeometry.inversion_def]
    dsimp only [F, P]
    rw [dist_mkPlane_eq (r := 1) (by norm_num) (by norm_num)]
    apply plane_ext <;>
      simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, mkPlane_apply_zero, mkPlane_apply_one] <;>
      norm_num
  have hT_mid : T = midpoint ℝ F (EuclideanGeometry.inversion F 1 P) := by
    rw [hP'_eq, midpoint_eq_smul_add, invOf_eq_inv]
    apply plane_ext <;>
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, F, T,
        mkPlane_apply_zero, mkPlane_apply_one] <;>
      norm_num
  have hTpb : T ∈ AffineSubspace.perpBisector F (EuclideanGeometry.inversion F 1 P) := by
    rw [hT_mid]
    exact AffineSubspace.midpoint_mem_perpBisector _ _
  exact ⟨hr, hP, hF, hTF, isTangentAt_of_isTangent_of_mem htan hTs hTpb⟩


end

end Papers.arxiv_2310_08919
