module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub N. Aliyev, "Geometric Properties of
   Planar and Spherical Interception Curves", arXiv:2305.07873 (v1),
   https://arxiv.org/abs/2305.07873, DOI: https://doi.org/10.3390/axioms12070704. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07873.PlanarCurve
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

/-!
# Planar Interception Curve: Theorems 1 and 2

Formalization of Theorems 1 and 2 from Section 2 of Yagub N. Aliyev,
*Geometric Properties of Planar and Spherical Interception Curves* (`arXiv:2305.07873v1`).

## Main definitions

* `Papers.«arxiv-2305.07873».tangentCircleP`, `Papers.«arxiv-2305.07873».tangentCircleQ` — the
  circles through `O(0, 0)` tangent to `UT` at `P` and to `x = 1` at `Q`.

## Main results

* `Papers.«arxiv-2305.07873».theorem1_segment_formulas`, `theorem1_part1`, `theorem1_part2`,
  `theorem1_part3`, `theorem1_part4` — Theorem 1 on the tangent-intercept segments
  `|UP|`, `|OU|`, `|TQ|`, `|PT|` and angle relation `sin ∠QPT = |OP| * sin² ∠TQP`.
* `Papers.«arxiv-2305.07873».tangentCircleP_spec`, `tangentCircleQ_spec`, `theorem2_radii_eq` —
  Theorem 2 proving existence, uniqueness, and equality of radii of the two tangent circles.
* `Papers.«arxiv-2305.07873».planarTangent_intercepts_spec`,
  `planarTangent_intercepts_unique` — coordinate/line-incidence specification, uniqueness, and
  ray positivity for `Q`, `U`, `T`, and `F`.
* `Papers.«arxiv-2305.07873».theorem1_and_2_of_cartesian_curve`,
  `theorem1_and_2_of_geometric_intercepts` — Theorems 1 and 2 stated directly for a
  differentiable Cartesian curve `y : ℝ → ℝ` and for arbitrary geometric intercept points `U, Q, T`.
* `Papers.«arxiv-2305.07873».planar_theorems1_and_2_curve_witness` — instantiation of Theorems 1
  and 2 along the genuine parametric interception curve `(planarParamX p, planarParamY p)`.
-/

open scoped EuclideanGeometry Real

public section

namespace Papers.arxiv_2305_07873

private lemma sin_innerAngle_eq_sqrt (u v : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (InnerProductGeometry.angle u v) =
      Real.sqrt (1 - Real.cos (InnerProductGeometry.angle u v) ^ 2) := by
  have hnonneg : 0 ≤ Real.sin (InnerProductGeometry.angle u v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg u v) (InnerProductGeometry.angle_le_pi u v)
  have hsq : Real.sin (InnerProductGeometry.angle u v) ^ 2 =
      1 - Real.cos (InnerProductGeometry.angle u v) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)]
  rw [← hsq, Real.sqrt_sq hnonneg]

/-! ### Theorem 1: Planar Tangent-Intercept and Angle Identities -/

/-- Exact formulas for `|UP|`, `|OU|`, `|TQ|`, and `|PT|` from the proof of Theorem 1. -/
lemma theorem1_segment_formulas {x y p : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hode : SatisfiesCartesianInterceptionODE x y p) :
    dist (planarTangentU x y p) (planePt x y) = x * Real.sqrt (1 + p ^ 2) ∧
    dist origin2 (planarTangentU x y p) = p * x - y ∧
    dist (planarTangentT x y p) (planarRayQ x y) = (1 - x) * (p - y / x) ∧
    dist (planePt x y) (planarTangentT x y p) = (1 - x) * Real.sqrt (1 + p ^ 2) := by
  have h1p : 0 < 1 + p ^ 2 := by positivity
  have hpxy : 0 < p * x - y := by
    rw [← hode]
    positivity
  have hUP : dist (planarTangentU x y p) (planePt x y) = x * Real.sqrt (1 + p ^ 2) := by
    rw [planarTangentU_def, dist_planePt]
    have hsq : (0 - x) ^ 2 + (y - x * p - y) ^ 2 = x ^ 2 * (1 + p ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx0.le]
  have hOU : dist origin2 (planarTangentU x y p) = p * x - y := by
    rw [origin2_def, planarTangentU_def, dist_planePt]
    have hsq : (0 - 0) ^ 2 + (0 - (y - x * p)) ^ 2 = (p * x - y) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hpxy.le]
  have hTQ : dist (planarTangentT x y p) (planarRayQ x y) = (1 - x) * (p - y / x) := by
    rw [planarTangentT_def, planarRayQ_def, dist_planePt]
    have hdiff : y + (1 - x) * p - y / x = (1 - x) * (p - y / x) := by
      field_simp [hx0.ne']
      ring
    have hnonneg : 0 ≤ (1 - x) * (p - y / x) := by
      have hp_gt : y / x < p := by
        rw [div_lt_iff₀ hx0]
        linarith
      exact mul_nonneg (sub_nonneg.mpr hx1.le) (sub_nonneg.mpr hp_gt.le)
    have hsq : (1 - 1) ^ 2 + (y + (1 - x) * p - y / x) ^ 2 =
        ((1 - x) * (p - y / x)) ^ 2 := by
      rw [hdiff]
      ring
    rw [hsq, Real.sqrt_sq hnonneg]
  have hPT : dist (planePt x y) (planarTangentT x y p) = (1 - x) * Real.sqrt (1 + p ^ 2) := by
    rw [planarTangentT_def, dist_planePt]
    have hsq : (x - 1) ^ 2 + (y - (y + (1 - x) * p)) ^ 2 = (1 - x) ^ 2 * (1 + p ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hx1.le)]
  exact ⟨hUP, hOU, hTQ, hPT⟩

/-- **Theorem 1, part 1**: `|UP| = |OU| + |TQ|`. -/
theorem theorem1_part1 {x y p : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hode : SatisfiesCartesianInterceptionODE x y p) :
    dist (planarTangentU x y p) (planePt x y) =
      dist origin2 (planarTangentU x y p) +
        dist (planarTangentT x y p) (planarRayQ x y) := by
  obtain ⟨hUP, hOU, hTQ, _⟩ := theorem1_segment_formulas hx0 hx1 hode
  rw [hUP, hOU, hTQ]
  have h1 : (1 - x) * (p - y / x) = (p * x - y) * (1 - x) / x := by
    field_simp [hx0.ne']
  rw [h1, ← hode]
  field_simp [hx0.ne']
  ring

/-- **Theorem 1, part 2**: `(1 - x) * |UP| = |TQ|`. -/
theorem theorem1_part2 {x y p : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hode : SatisfiesCartesianInterceptionODE x y p) :
    (1 - x) * dist (planarTangentU x y p) (planePt x y) =
      dist (planarTangentT x y p) (planarRayQ x y) := by
  obtain ⟨hUP, _, hTQ, _⟩ := theorem1_segment_formulas hx0 hx1 hode
  rw [hUP, hTQ]
  have h1 : (1 - x) * (p - y / x) = (1 - x) * ((p * x - y) / x) := by
    field_simp [hx0.ne']
  rw [h1, ← hode]
  field_simp [hx0.ne']

/-- **Theorem 1, part 3**: `x * |PT| = |TQ|`. -/
theorem theorem1_part3 {x y p : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hode : SatisfiesCartesianInterceptionODE x y p) :
    x * dist (planePt x y) (planarTangentT x y p) =
      dist (planarTangentT x y p) (planarRayQ x y) := by
  obtain ⟨_, _, hTQ, hPT⟩ := theorem1_segment_formulas hx0 hx1 hode
  rw [hPT, hTQ]
  have h1 : (1 - x) * (p - y / x) = (1 - x) * ((p * x - y) / x) := by
    field_simp [hx0.ne']
  rw [h1, ← hode]
  field_simp [hx0.ne']

/-- **Theorem 1, part 4**: `sin ∠QPT = |OP| * sin² ∠TQP`. -/
theorem theorem1_part4 {x y p : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hode : SatisfiesCartesianInterceptionODE x y p) :
    Real.sin (∠ (planarRayQ x y) (planePt x y) (planarTangentT x y p)) =
      dist origin2 (planePt x y) *
        Real.sin (∠ (planarTangentT x y p) (planarRayQ x y) (planePt x y)) ^ 2 := by
  have hOP : dist origin2 (planePt x y) = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [origin2_def, dist_planePt]
    ring_nf
  have hxy : 0 < x ^ 2 + y ^ 2 := by positivity
  have h1p : 0 < 1 + p ^ 2 := by positivity
  have hsin_TQP : Real.sin (∠ (planarTangentT x y p) (planarRayQ x y) (planePt x y)) =
      x / Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [EuclideanGeometry.angle, sin_innerAngle_eq_sqrt]
    have hcos : Real.cos (InnerProductGeometry.angle
        (planarTangentT x y p -ᵥ planarRayQ x y) (planePt x y -ᵥ planarRayQ x y)) =
        -y / Real.sqrt (x ^ 2 + y ^ 2) := by
      rw [InnerProductGeometry.cos_angle]
      rw [planarTangentT_def, planarRayQ_def, planePt_sub_planePt, planePt_sub_planePt,
        inner_planePt, norm_planePt, norm_planePt]
      have hdiff1 : y + (1 - x) * p - y / x = (1 - x) * (p - y / x) := by
        field_simp [hx0.ne']
        ring
      have hp_gt : y / x < p := (div_lt_iff₀ hx0).mpr (by
        have : 0 < p * x - y := by rw [← hode]; positivity
        linarith)
      have hTQ_pos : 0 < (1 - x) * (p - y / x) :=
        mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hp_gt)
      have hn1 : Real.sqrt ((1 - 1) ^ 2 + (y + (1 - x) * p - y / x) ^ 2) =
          (1 - x) * (p - y / x) := by
        have hsq : (1 - 1) ^ 2 + (y + (1 - x) * p - y / x) ^ 2 =
            ((1 - x) * (p - y / x)) ^ 2 := by
          rw [hdiff1]
          ring
        rw [hsq, Real.sqrt_sq hTQ_pos.le]
      have hn2 : Real.sqrt ((x - 1) ^ 2 + (y - y / x) ^ 2) =
          (1 - x) / x * Real.sqrt (x ^ 2 + y ^ 2) := by
        have hsq : (x - 1) ^ 2 + (y - y / x) ^ 2 =
            ((1 - x) / x) ^ 2 * (x ^ 2 + y ^ 2) := by
          field_simp [hx0.ne']
          ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hx1.le) hx0.le)]
      rw [hn1, hn2, hdiff1]
      have hnum : (1 - 1) * (x - 1) + (1 - x) * (p - y / x) * (y - y / x) =
          -(1 - x) * (p - y / x) * ((1 - x) / x) * y := by
        field_simp [hx0.ne']
        ring
      rw [hnum]
      have hxpy : x * p - y ≠ 0 := by
        have : 0 < p * x - y := by rw [← hode]; positivity
        linarith
      field_simp [hx0.ne', hxpy, (sub_pos.mpr hx1).ne', (Real.sqrt_pos.mpr hxy).ne']
    rw [hcos]
    have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hxy.le
    have hid : 1 - (-y / Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 = (x / Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by
      field_simp [hxy.ne', (Real.sqrt_pos.mpr hxy).ne']
      rw [hsq]
      ring
    rw [hid, Real.sqrt_sq (div_nonneg hx0.le (Real.sqrt_nonneg _))]
  have hsin_QPT : Real.sin (∠ (planarRayQ x y) (planePt x y) (planarTangentT x y p)) =
      x ^ 2 / Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [EuclideanGeometry.angle, sin_innerAngle_eq_sqrt]
    have hcos : Real.cos (InnerProductGeometry.angle
        (planarRayQ x y -ᵥ planePt x y) (planarTangentT x y p -ᵥ planePt x y)) =
        (x + p * y) / (Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (1 + p ^ 2)) := by
      rw [InnerProductGeometry.cos_angle]
      rw [planarRayQ_def, planarTangentT_def, planePt_sub_planePt, planePt_sub_planePt,
        inner_planePt, norm_planePt, norm_planePt]
      have hn1 : Real.sqrt ((1 - x) ^ 2 + (y / x - y) ^ 2) =
          (1 - x) / x * Real.sqrt (x ^ 2 + y ^ 2) := by
        have hsq : (1 - x) ^ 2 + (y / x - y) ^ 2 =
            ((1 - x) / x) ^ 2 * (x ^ 2 + y ^ 2) := by
          field_simp [hx0.ne']
        rw [hsq, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hx1.le) hx0.le)]
      have hn2 : Real.sqrt ((1 - x) ^ 2 + (y + (1 - x) * p - y) ^ 2) =
          (1 - x) * Real.sqrt (1 + p ^ 2) := by
        have hsq : (1 - x) ^ 2 + (y + (1 - x) * p - y) ^ 2 =
            (1 - x) ^ 2 * (1 + p ^ 2) := by ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hx1.le)]
      rw [hn1, hn2]
      have hnum : (1 - x) * (1 - x) + (y / x - y) * (y + (1 - x) * p - y) =
          (1 - x) * ((1 - x) / x) * (x + p * y) := by
        field_simp [hx0.ne']
        ring
      rw [hnum]
      field_simp [hx0.ne', (sub_pos.mpr hx1).ne',
        (Real.sqrt_pos.mpr hxy).ne', (Real.sqrt_pos.mpr h1p).ne']
    rw [hcos]
    have hsq1 : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hxy.le
    have hsq2 : Real.sqrt (1 + p ^ 2) ^ 2 = 1 + p ^ 2 := Real.sq_sqrt h1p.le
    have hode_sq : x ^ 4 * (1 + p ^ 2) = (p * x - y) ^ 2 := by
      have h := congrArg (· ^ 2) hode
      rw [mul_pow, Real.sq_sqrt h1p.le] at h
      linarith
    have hid : 1 - ((x + p * y) / (Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (1 + p ^ 2))) ^ 2 =
        (x ^ 2 / Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 := by
      field_simp [hxy.ne', h1p.ne', (Real.sqrt_pos.mpr hxy).ne', (Real.sqrt_pos.mpr h1p).ne']
      rw [hsq1, hsq2]
      ring_nf at hode_sq ⊢
      linarith
    rw [hid, Real.sqrt_sq (div_nonneg (sq_nonneg x) (Real.sqrt_nonneg _))]
  rw [hsin_QPT, hOP, hsin_TQP]
  field_simp [hxy.ne', (Real.sqrt_pos.mpr hxy).ne']

/-! ### Theorem 2: Equality of Tangent Circle Radii -/

/-- The circle through `O(0, 0)` tangent to the line `UT` at `P(x, y)`. -/
@[expose] noncomputable def tangentCircleP (x y p : ℝ) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) where
  center := planePt
    (x - (x ^ 2 + y ^ 2) * p / (2 * (p * x - y)))
    (y + (x ^ 2 + y ^ 2) / (2 * (p * x - y)))
  radius := (x ^ 2 + y ^ 2) / (2 * x ^ 2)

/-- The circle through `O(0, 0)` tangent to the line `AT` (`x = 1`) at `Q(1, y/x)`. -/
@[expose] noncomputable def tangentCircleQ (x y : ℝ) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) where
  center := planePt (1 - (x ^ 2 + y ^ 2) / (2 * x ^ 2)) (y / x)
  radius := (x ^ 2 + y ^ 2) / (2 * x ^ 2)

lemma tangentCircleP_def (x y p : ℝ) :
    tangentCircleP x y p =
      ⟨planePt
        (x - (x ^ 2 + y ^ 2) * p / (2 * (p * x - y)))
        (y + (x ^ 2 + y ^ 2) / (2 * (p * x - y))),
      (x ^ 2 + y ^ 2) / (2 * x ^ 2)⟩ :=
  rfl

lemma tangentCircleP_center (x y p : ℝ) :
    (tangentCircleP x y p).center =
      planePt
        (x - (x ^ 2 + y ^ 2) * p / (2 * (p * x - y)))
        (y + (x ^ 2 + y ^ 2) / (2 * (p * x - y))) :=
  rfl

lemma tangentCircleP_radius (x y p : ℝ) :
    (tangentCircleP x y p).radius = (x ^ 2 + y ^ 2) / (2 * x ^ 2) := rfl

lemma tangentCircleQ_def (x y : ℝ) :
    tangentCircleQ x y =
      ⟨planePt (1 - (x ^ 2 + y ^ 2) / (2 * x ^ 2)) (y / x),
        (x ^ 2 + y ^ 2) / (2 * x ^ 2)⟩ :=
  rfl

lemma tangentCircleQ_center (x y : ℝ) :
    (tangentCircleQ x y).center = planePt (1 - (x ^ 2 + y ^ 2) / (2 * x ^ 2)) (y / x) := rfl

lemma tangentCircleQ_radius (x y : ℝ) :
    (tangentCircleQ x y).radius = (x ^ 2 + y ^ 2) / (2 * x ^ 2) := rfl

/-- `tangentCircleP` passes through `O` and `P` and is orthogonal to the tangent direction `T -ᵥ U`
at `P`, uniquely determining its center and radius. -/
theorem tangentCircleP_spec {x y p : ℝ} (hx0 : 0 < x)
    (hode : SatisfiesCartesianInterceptionODE x y p) :
    origin2 ∈ tangentCircleP x y p ∧
    planePt x y ∈ tangentCircleP x y p ∧
    inner ℝ (planePt x y -ᵥ (tangentCircleP x y p).center)
      (planarTangentT x y p -ᵥ planarTangentU x y p) = 0 ∧
    ∀ C : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      origin2 ∈ C → planePt x y ∈ C →
      inner ℝ (planePt x y -ᵥ C.center) (planarTangentT x y p -ᵥ planarTangentU x y p) = 0 →
      C = tangentCircleP x y p := by
  have h1p : 0 < 1 + p ^ 2 := by positivity
  have hpxy : 0 < p * x - y := by rw [← hode]; positivity
  have hxpy : x * p - y ≠ 0 := by linarith
  have hode_sq : x ^ 4 * (1 + p ^ 2) = (p * x - y) ^ 2 := by
    have h := congrArg (· ^ 2) hode
    rw [mul_pow, Real.sq_sqrt h1p.le] at h
    linarith
  have hr_pos : 0 < (x ^ 2 + y ^ 2) / (2 * x ^ 2) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [EuclideanGeometry.mem_sphere, origin2_def]
    unfold tangentCircleP
    rw [dist_planePt]
    have hsq : (0 - (x - (x ^ 2 + y ^ 2) * p / (2 * (p * x - y)))) ^ 2 +
        (0 - (y + (x ^ 2 + y ^ 2) / (2 * (p * x - y)))) ^ 2 =
        ((x ^ 2 + y ^ 2) / (2 * x ^ 2)) ^ 2 := by
      field_simp [hx0.ne', hpxy.ne', hxpy]
      linear_combination (x ^ 2 + y ^ 2) ^ 2 * hode_sq
    rw [hsq, Real.sqrt_sq hr_pos.le]
  · rw [EuclideanGeometry.mem_sphere]
    unfold tangentCircleP
    rw [dist_planePt]
    have hsq : (x - (x - (x ^ 2 + y ^ 2) * p / (2 * (p * x - y)))) ^ 2 +
        (y - (y + (x ^ 2 + y ^ 2) / (2 * (p * x - y)))) ^ 2 =
        ((x ^ 2 + y ^ 2) / (2 * x ^ 2)) ^ 2 := by
      field_simp [hx0.ne', hpxy.ne', hxpy]
      linear_combination (x ^ 2 + y ^ 2) ^ 2 * hode_sq
    rw [hsq, Real.sqrt_sq hr_pos.le]
  · unfold tangentCircleP
    rw [planarTangentT_def, planarTangentU_def, planePt_sub_planePt, planePt_sub_planePt,
      inner_planePt]
    field_simp [hpxy.ne', hxpy]
    ring
  · intro C hO hP htan
    rw [EuclideanGeometry.mem_sphere] at hO hP
    set cx := C.center 0
    set cy := C.center 1
    have hC_eq : C.center = planePt cx cy := by
      ext i
      fin_cases i <;> rfl
    rw [hC_eq] at hO hP htan
    change dist (planePt 0 0) (planePt cx cy) = C.radius at hO
    change inner ℝ (planePt x y -ᵥ planePt cx cy)
      (planePt 1 (y + (1 - x) * p) -ᵥ planePt 0 (y - x * p)) = 0 at htan
    rw [dist_planePt] at hO hP
    rw [planePt_sub_planePt, planePt_sub_planePt, inner_planePt] at htan
    have hO_sq : cx ^ 2 + cy ^ 2 = C.radius ^ 2 := by
      have h := congrArg (· ^ 2) hO
      rw [Real.sq_sqrt (by positivity)] at h
      linarith
    have hP_sq : (x - cx) ^ 2 + (y - cy) ^ 2 = C.radius ^ 2 := by
      have h := congrArg (· ^ 2) hP
      rw [Real.sq_sqrt (by positivity)] at h
      linarith
    have hbis : 2 * x * cx + 2 * y * cy = x ^ 2 + y ^ 2 := by linarith
    have hperp : (x - cx) + p * (y - cy) = 0 := by linarith
    have hcx : cx = x - (x ^ 2 + y ^ 2) * p / (2 * (p * x - y)) := by
      field_simp [hpxy.ne', hxpy]
      linear_combination p * hbis + 2 * y * hperp
    have hcy : cy = y + (x ^ 2 + y ^ 2) / (2 * (p * x - y)) := by
      field_simp [hpxy.ne', hxpy]
      linear_combination -hbis - 2 * x * hperp
    have hrad : C.radius = (x ^ 2 + y ^ 2) / (2 * x ^ 2) := by
      have h := hP
      rw [hcx, hcy] at h
      have hsq : (x - (x - (x ^ 2 + y ^ 2) * p / (2 * (p * x - y)))) ^ 2 +
          (y - (y + (x ^ 2 + y ^ 2) / (2 * (p * x - y)))) ^ 2 =
          ((x ^ 2 + y ^ 2) / (2 * x ^ 2)) ^ 2 := by
        field_simp [hx0.ne', hpxy.ne', hxpy]
        linear_combination (x ^ 2 + y ^ 2) ^ 2 * hode_sq
      rw [hsq, Real.sqrt_sq hr_pos.le] at h
      exact h.symm
    ext
    · rw [hC_eq, hcx, hcy]
      rfl
    · exact hrad

/-- `tangentCircleQ` passes through `O` and `Q` and is orthogonal to `x = 1` at `Q`, uniquely
determining its center and radius. -/
theorem tangentCircleQ_spec {x y p : ℝ} (hx0 : 0 < x) (hy : 0 < y)
    (hode : SatisfiesCartesianInterceptionODE x y p) :
    origin2 ∈ tangentCircleQ x y ∧
    planarRayQ x y ∈ tangentCircleQ x y ∧
    inner ℝ (planarRayQ x y -ᵥ (tangentCircleQ x y).center)
      (planarTangentT x y p -ᵥ anchorA) = 0 ∧
    ∀ C : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      origin2 ∈ C → planarRayQ x y ∈ C →
      inner ℝ (planarRayQ x y -ᵥ C.center) (planarTangentT x y p -ᵥ anchorA) = 0 →
      C = tangentCircleQ x y := by
  have h1p : 0 < 1 + p ^ 2 := by positivity
  have hpxy : 0 < p * x - y := by rw [← hode]; positivity
  have hT_ne_A : y + (1 - x) * p ≠ 0 := by
    have hp : 0 < p := by nlinarith
    by_cases hx1 : x ≤ 1
    · have : 0 ≤ (1 - x) * p := mul_nonneg (sub_nonneg.mpr hx1) hp.le
      linarith
    · push Not at hx1
      intro h0
      have hy_eq : y = (x - 1) * p := by linarith
      have hode' : x ^ 2 * Real.sqrt (1 + p ^ 2) = p := by
        have h := hode
        rw [hy_eq, SatisfiesCartesianInterceptionODE_def] at h
        linarith
      have hsqrt_gt : p < Real.sqrt (1 + p ^ 2) := by
        calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp.le).symm
          _ < Real.sqrt (1 + p ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg p) (by linarith)
      have hx2_gt : 1 < x ^ 2 := one_lt_pow₀ hx1 (by decide)
      nlinarith [Real.sqrt_pos.mpr h1p]
  have hr_pos : 0 < (x ^ 2 + y ^ 2) / (2 * x ^ 2) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [EuclideanGeometry.mem_sphere, origin2_def]
    unfold tangentCircleQ
    rw [dist_planePt]
    have hsq : (0 - (1 - (x ^ 2 + y ^ 2) / (2 * x ^ 2))) ^ 2 + (0 - y / x) ^ 2 =
        ((x ^ 2 + y ^ 2) / (2 * x ^ 2)) ^ 2 := by
      field_simp [hx0.ne']
      ring
    rw [hsq, Real.sqrt_sq hr_pos.le]
  · rw [EuclideanGeometry.mem_sphere, planarRayQ_def]
    unfold tangentCircleQ
    rw [dist_planePt]
    have hsq : (1 - (1 - (x ^ 2 + y ^ 2) / (2 * x ^ 2))) ^ 2 + (y / x - y / x) ^ 2 =
        ((x ^ 2 + y ^ 2) / (2 * x ^ 2)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hr_pos.le]
  · unfold tangentCircleQ
    rw [planarRayQ_def, planarTangentT_def, anchorA_def, planePt_sub_planePt,
      planePt_sub_planePt, inner_planePt]
    ring
  · intro C hO hQ htan
    rw [EuclideanGeometry.mem_sphere] at hO hQ
    set cx := C.center 0
    set cy := C.center 1
    have hC_eq : C.center = planePt cx cy := by
      ext i
      fin_cases i <;> rfl
    rw [hC_eq] at hO hQ htan
    change dist (planePt 0 0) (planePt cx cy) = C.radius at hO
    change dist (planePt 1 (y / x)) (planePt cx cy) = C.radius at hQ
    change inner ℝ (planePt 1 (y / x) -ᵥ planePt cx cy)
      (planePt 1 (y + (1 - x) * p) -ᵥ planePt 1 0) = 0 at htan
    rw [dist_planePt] at hO hQ
    rw [planePt_sub_planePt, planePt_sub_planePt, inner_planePt] at htan
    have hO_sq : cx ^ 2 + cy ^ 2 = C.radius ^ 2 := by
      have h := congrArg (· ^ 2) hO
      rw [Real.sq_sqrt (by positivity)] at h
      linarith
    have hQ_sq : (1 - cx) ^ 2 + (y / x - cy) ^ 2 = C.radius ^ 2 := by
      have h := congrArg (· ^ 2) hQ
      rw [Real.sq_sqrt (by positivity)] at h
      linarith
    have hperp : (y / x - cy) * (y + (1 - x) * p) = 0 := by linarith
    have hcy : cy = y / x := by
      have := (mul_eq_zero.mp hperp).resolve_right hT_ne_A
      linarith
    have hcx : cx = 1 - (x ^ 2 + y ^ 2) / (2 * x ^ 2) := by
      rw [hcy] at hO_sq hQ_sq
      have hlin : 2 * cx = 1 - (y / x) ^ 2 := by
        ring_nf at hO_sq hQ_sq ⊢
        linarith
      field_simp [hx0.ne'] at hlin ⊢
      ring_nf at hlin ⊢
      linarith
    have hrad : C.radius = (x ^ 2 + y ^ 2) / (2 * x ^ 2) := by
      have h := hQ
      rw [hcx, hcy] at h
      have hsq : (1 - (1 - (x ^ 2 + y ^ 2) / (2 * x ^ 2))) ^ 2 + (y / x - y / x) ^ 2 =
          ((x ^ 2 + y ^ 2) / (2 * x ^ 2)) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq hr_pos.le] at h
      exact h.symm
    ext
    · rw [hC_eq, hcx, hcy]
      rfl
    · exact hrad

/-- **Theorem 2**: The circle through `O` tangent to line `UT` at `P` and the circle through `O`
tangent to line `AT` (`x = 1`) at `Q` have equal radii. -/
theorem theorem2_radii_eq {x y p : ℝ} (hx0 : 0 < x) (hy : 0 < y)
    (hode : SatisfiesCartesianInterceptionODE x y p)
    {C₁ C₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (hO₁ : origin2 ∈ C₁) (hP₁ : planePt x y ∈ C₁)
    (htan₁ : inner ℝ (planePt x y -ᵥ C₁.center)
      (planarTangentT x y p -ᵥ planarTangentU x y p) = 0)
    (hO₂ : origin2 ∈ C₂) (hQ₂ : planarRayQ x y ∈ C₂)
    (htan₂ : inner ℝ (planarRayQ x y -ᵥ C₂.center)
      (planarTangentT x y p -ᵥ anchorA) = 0) :
    C₁.radius = C₂.radius := by
  have h1 := (tangentCircleP_spec hx0 hode).2.2.2 C₁ hO₁ hP₁ htan₁
  have h2 := (tangentCircleQ_spec hx0 hy hode).2.2.2 C₂ hO₂ hQ₂ htan₂
  rw [h1, h2]
  rfl

/-- `tangentCircleP` is tangent to line `UT` at `P(x, y)` in the canonical sense of
`EuclideanGeometry.Sphere.IsTangentAt`. -/
theorem tangentCircleP_isTangentAt {x y p : ℝ} (hx0 : 0 < x)
    (hode : SatisfiesCartesianInterceptionODE x y p) :
    (tangentCircleP x y p).IsTangentAt (planePt x y)
      line[ℝ, planarTangentU x y p, planarTangentT x y p] := by
  obtain ⟨_, hP, htan, _⟩ := tangentCircleP_spec hx0 hode
  have hangle : ∠ (planarTangentU x y p) (planePt x y) (tangentCircleP x y p).center =
      Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    have hsub : planarTangentU x y p -ᵥ planePt x y =
        (-x) • (planarTangentT x y p -ᵥ planarTangentU x y p) := by
      rw [planarTangentU_def, planarTangentT_def, planePt_sub_planePt, planePt_sub_planePt]
      ext i
      fin_cases i
      · change 0 - x = (-x) * (1 - 0); ring
      · change (y - x * p) - y = (-x) * (y + (1 - x) * p - (y - x * p)); ring
    have hrev : (tangentCircleP x y p).center -ᵥ planePt x y =
        -(planePt x y -ᵥ (tangentCircleP x y p).center) :=
      (neg_vsub_eq_vsub_rev _ _).symm
    rw [hsub, hrev, real_inner_smul_left, inner_neg_right, real_inner_comm, htan, neg_zero,
      mul_zero]
  have htanPU := EuclideanGeometry.Sphere.IsTangentAt_of_angle_eq_pi_div_two hangle hP
  have hmemP : planePt x y ∈ line[ℝ, planarTangentU x y p, planarTangentT x y p] := by
    have hline : AffineMap.lineMap (planarTangentU x y p) (planarTangentT x y p) x =
        planePt x y := by
      rw [AffineMap.lineMap_apply_module]
      ext i
      fin_cases i
      · change (1 - x) * 0 + x * 1 = x; ring
      · change (1 - x) * (y - x * p) + x * (y + (1 - x) * p) = y; ring
    rw [← hline]
    exact AffineMap.lineMap_mem_affineSpan_pair x _ _
  have hmemT : planarTangentT x y p ∈ line[ℝ, planePt x y, planarTangentU x y p] := by
    have hline : AffineMap.lineMap (planarTangentU x y p) (planePt x y) x⁻¹ =
        planarTangentT x y p := by
      rw [AffineMap.lineMap_apply_module]
      ext i
      fin_cases i
      · change (1 - x⁻¹) * 0 + x⁻¹ * x = 1; rw [mul_zero, zero_add, inv_mul_cancel₀ hx0.ne']
      · change (1 - x⁻¹) * (y - x * p) + x⁻¹ * y = y + (1 - x) * p
        field_simp [hx0.ne']; ring
    rw [← hline, Set.pair_comm]
    exact AffineMap.lineMap_mem_affineSpan_pair x⁻¹ _ _
  have hle : line[ℝ, planarTangentU x y p, planarTangentT x y p] ≤
      (tangentCircleP x y p).orthRadius (planePt x y) := by
    rw [affineSpan_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨htanPU.le_orthRadius (right_mem_affineSpan_pair ℝ _ _), htanPU.le_orthRadius hmemT⟩
  exact ⟨hP, hmemP, hle⟩

/-- `tangentCircleQ` is tangent to line `AT` (`x = 1`) at `Q(1, y / x)` in the canonical sense of
`EuclideanGeometry.Sphere.IsTangentAt`. -/
theorem tangentCircleQ_isTangentAt {x y p : ℝ} (hx0 : 0 < x) (hy : 0 < y)
    (hode : SatisfiesCartesianInterceptionODE x y p) :
    (tangentCircleQ x y).IsTangentAt (planarRayQ x y)
      line[ℝ, anchorA, planarTangentT x y p] := by
  obtain ⟨_, hQ, _, _⟩ := tangentCircleQ_spec hx0 hy hode
  have h1p : 0 < 1 + p ^ 2 := by positivity
  have hpxy : 0 < p * x - y := by rw [← hode]; positivity
  have hT_ne_A : y + (1 - x) * p ≠ 0 := by
    have hp : 0 < p := by nlinarith
    by_cases hx1 : x ≤ 1
    · have : 0 ≤ (1 - x) * p := mul_nonneg (sub_nonneg.mpr hx1) hp.le
      linarith
    · push Not at hx1
      intro h0
      have hy_eq : y = (x - 1) * p := by linarith
      have hode' : x ^ 2 * Real.sqrt (1 + p ^ 2) = p := by
        have h := hode; rw [hy_eq, SatisfiesCartesianInterceptionODE_def] at h; linarith
      have hsqrt_gt : p < Real.sqrt (1 + p ^ 2) := by
        calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp.le).symm
          _ < Real.sqrt (1 + p ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg p) (by linarith)
      have hx2_gt : 1 < x ^ 2 := one_lt_pow₀ hx1 (by decide)
      nlinarith [Real.sqrt_pos.mpr h1p]
  have hangle : ∠ anchorA (planarRayQ x y) (tangentCircleQ x y).center = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    rw [anchorA_def, planarRayQ_def, tangentCircleQ_center, planePt_sub_planePt,
      planePt_sub_planePt, inner_planePt]
    ring
  have htanQA := EuclideanGeometry.Sphere.IsTangentAt_of_angle_eq_pi_div_two hangle hQ
  have hmemQ : planarRayQ x y ∈ line[ℝ, anchorA, planarTangentT x y p] := by
    have hline : AffineMap.lineMap anchorA (planarTangentT x y p)
        ((y / x) / (y + (1 - x) * p)) = planarRayQ x y := by
      rw [AffineMap.lineMap_apply_module]
      ext i
      fin_cases i
      · change (1 - y / x / (y + (1 - x) * p)) * 1 + y / x / (y + (1 - x) * p) * 1 = 1; ring
      · change (1 - y / x / (y + (1 - x) * p)) * 0 +
            y / x / (y + (1 - x) * p) * (y + (1 - x) * p) = y / x
        rw [mul_zero, zero_add, div_mul_cancel₀ _ hT_ne_A]
    rw [← hline]
    exact AffineMap.lineMap_mem_affineSpan_pair ((y / x) / (y + (1 - x) * p)) _ _
  have hmemT : planarTangentT x y p ∈ line[ℝ, planarRayQ x y, anchorA] := by
    have hyx : y / x ≠ 0 := div_ne_zero hy.ne' hx0.ne'
    have hline : AffineMap.lineMap anchorA (planarRayQ x y) ((y + (1 - x) * p) / (y / x)) =
        planarTangentT x y p := by
      rw [AffineMap.lineMap_apply_module]
      ext i
      fin_cases i
      · change (1 - (y + (1 - x) * p) / (y / x)) * 1 +
            (y + (1 - x) * p) / (y / x) * 1 = 1; ring
      · change (1 - (y + (1 - x) * p) / (y / x)) * 0 +
            (y + (1 - x) * p) / (y / x) * (y / x) = y + (1 - x) * p
        rw [mul_zero, zero_add, div_mul_cancel₀ _ hyx]
    rw [← hline, Set.pair_comm]
    exact AffineMap.lineMap_mem_affineSpan_pair ((y + (1 - x) * p) / (y / x)) _ _
  have hle : line[ℝ, anchorA, planarTangentT x y p] ≤
      (tangentCircleQ x y).orthRadius (planarRayQ x y) := by
    rw [affineSpan_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨htanQA.le_orthRadius (right_mem_affineSpan_pair ℝ _ _), htanQA.le_orthRadius hmemT⟩
  exact ⟨hQ, hmemQ, hle⟩

/-- **Theorem 2 (`IsTangentAt` form)**: Any circle through `O` tangent to line `UT` at `P` and any
circle through `O` tangent to line `AT` (`x = 1`) at `Q` have equal radii. -/
theorem theorem2_radii_eq_isTangentAt {x y p : ℝ} (hx0 : 0 < x) (hy : 0 < y)
    (hode : SatisfiesCartesianInterceptionODE x y p)
    {C₁ C₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (hO₁ : origin2 ∈ C₁)
    (hT₁ : C₁.IsTangentAt (planePt x y)
      line[ℝ, planarTangentU x y p, planarTangentT x y p])
    (hO₂ : origin2 ∈ C₂)
    (hT₂ : C₂.IsTangentAt (planarRayQ x y)
      line[ℝ, anchorA, planarTangentT x y p]) :
    C₁.radius = C₂.radius := by
  have hU₁ : inner ℝ (planePt x y -ᵥ C₁.center)
      (planarTangentU x y p -ᵥ planePt x y) = 0 :=
    hT₁.inner_right_eq_zero_of_mem (left_mem_affineSpan_pair ℝ _ _)
  have hV₁ : inner ℝ (planePt x y -ᵥ C₁.center)
      (planarTangentT x y p -ᵥ planePt x y) = 0 :=
    hT₁.inner_right_eq_zero_of_mem (right_mem_affineSpan_pair ℝ _ _)
  have htan₁ : inner ℝ (planePt x y -ᵥ C₁.center)
      (planarTangentT x y p -ᵥ planarTangentU x y p) = 0 := by
    rw [← vsub_sub_vsub_cancel_right (planarTangentT x y p) (planarTangentU x y p) (planePt x y),
      inner_sub_right, hV₁, hU₁, sub_zero]
  have hA₂ : inner ℝ (planarRayQ x y -ᵥ C₂.center)
      (anchorA -ᵥ planarRayQ x y) = 0 :=
    hT₂.inner_right_eq_zero_of_mem (left_mem_affineSpan_pair ℝ _ _)
  have hV₂ : inner ℝ (planarRayQ x y -ᵥ C₂.center)
      (planarTangentT x y p -ᵥ planarRayQ x y) = 0 :=
    hT₂.inner_right_eq_zero_of_mem (right_mem_affineSpan_pair ℝ _ _)
  have htan₂ : inner ℝ (planarRayQ x y -ᵥ C₂.center)
      (planarTangentT x y p -ᵥ anchorA) = 0 := by
    rw [← vsub_sub_vsub_cancel_right (planarTangentT x y p) anchorA (planarRayQ x y),
      inner_sub_right, hV₂, hA₂, sub_zero]
  exact theorem2_radii_eq hx0 hy hode hO₁ hT₁.mem_sphere htan₁ hO₂ hT₂.mem_sphere htan₂

/-- Exact coordinate/line-incidence specification for `Q`, `U`, `T`, and `F`:
`Q` lies on `x = 1` and ray `OP`, `U` lies on the `y`-axis and tangent line at `P`,
`T` lies on `x = 1` and tangent line at `P`, and when `p ≠ 0`, `F` lies on the
`x`-axis and tangent line at `P`. -/
theorem planarTangent_intercepts_spec {x y p : ℝ} (hx0 : 0 < x) :
    (planarRayQ x y) 0 = 1 ∧ (planarRayQ x y) 1 * x = y * (planarRayQ x y) 0 ∧
    (planarTangentU x y p) 0 = 0 ∧
      (planarTangentU x y p) 1 - y = p * ((planarTangentU x y p) 0 - x) ∧
    (planarTangentT x y p) 0 = 1 ∧
      (planarTangentT x y p) 1 - y = p * ((planarTangentT x y p) 0 - x) ∧
    (p ≠ 0 → (planarTangentF x y p) 1 = 0 ∧
      (planarTangentF x y p) 1 - y = p * ((planarTangentF x y p) 0 - x)) := by
  rw [planarRayQ_def, planarTangentU_def, planarTangentT_def, planarTangentF_def]
  simp only [planePt_apply_zero, planePt_apply_one, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hx0.ne']
  · ring
  · ring
  · intro hp
    field_simp [hp]
    ring

/-- Uniqueness of `Q`, `U`, `T`, and `F` from their line-incidence equations, together with
positivity of the ray parameter `x⁻¹ > 0` expressing `Q -ᵥ O = x⁻¹ • (P -ᵥ O)`. -/
theorem planarTangent_intercepts_unique {x y p : ℝ} (hx0 : 0 < x) :
    (∀ Q' : EuclideanSpace ℝ (Fin 2),
      Q' 0 = 1 ∧ Q' 1 * x = y * Q' 0 → Q' = planarRayQ x y) ∧
    (planarRayQ x y -ᵥ origin2 = x⁻¹ • (planePt x y -ᵥ origin2) ∧ 0 < x⁻¹) ∧
    (∀ U' : EuclideanSpace ℝ (Fin 2),
      U' 0 = 0 ∧ U' 1 - y = p * (U' 0 - x) → U' = planarTangentU x y p) ∧
    (∀ T' : EuclideanSpace ℝ (Fin 2),
      T' 0 = 1 ∧ T' 1 - y = p * (T' 0 - x) → T' = planarTangentT x y p) ∧
    (p ≠ 0 → ∀ F' : EuclideanSpace ℝ (Fin 2),
      F' 1 = 0 ∧ F' 1 - y = p * (F' 0 - x) → F' = planarTangentF x y p) := by
  refine ⟨?_, ⟨?_, inv_pos.mpr hx0⟩, ?_, ?_, ?_⟩
  · rintro Q' ⟨h0, h1⟩
    rw [h0, mul_one] at h1
    have hQ1 : Q' 1 = y / x := (eq_div_iff hx0.ne').mpr h1
    ext i
    fin_cases i
    · exact h0
    · exact hQ1
  · ext i
    fin_cases i
    · simp [planarRayQ_def, origin2_def, inv_mul_cancel₀ hx0.ne']
    · simp [planarRayQ_def, origin2_def, div_eq_inv_mul]
  · rintro U' ⟨h0, h1⟩
    rw [h0, zero_sub] at h1
    have hU1 : U' 1 = y - x * p := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact hU1
  · rintro T' ⟨h0, h1⟩
    rw [h0] at h1
    have hT1 : T' 1 = y + (1 - x) * p := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact hT1
  · intro hp F' ⟨h1, h2⟩
    rw [h1, zero_sub] at h2
    have hsub : F' 0 - x = -(y / p) := by
      field_simp [hp]
      linarith
    have hF0 : F' 0 = x - y / p := by linarith
    ext i
    fin_cases i
    · exact hF0
    · exact h1

/-- Theorems 1 and 2 stated directly for a differentiable Cartesian curve `y : ℝ → ℝ`
satisfying `HasDerivAt y p x` and `SatisfiesCartesianInterceptionODE x (y x) (deriv y x)`. -/
theorem theorem1_and_2_of_cartesian_curve (y : ℝ → ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy : 0 < y x) {p : ℝ} (hderiv : HasDerivAt y p x)
    (hode : SatisfiesCartesianInterceptionODE x (y x) (deriv y x)) :
    dist (planarTangentU x (y x) p) (planePt x (y x)) =
      dist origin2 (planarTangentU x (y x) p) +
        dist (planarTangentT x (y x) p) (planarRayQ x (y x)) ∧
    (1 - x) * dist (planarTangentU x (y x) p) (planePt x (y x)) =
      dist (planarTangentT x (y x) p) (planarRayQ x (y x)) ∧
    x * dist (planePt x (y x)) (planarTangentT x (y x) p) =
      dist (planarTangentT x (y x) p) (planarRayQ x (y x)) ∧
    Real.sin (∠ (planarRayQ x (y x)) (planePt x (y x)) (planarTangentT x (y x) p)) =
      dist origin2 (planePt x (y x)) *
        Real.sin (∠ (planarTangentT x (y x) p) (planarRayQ x (y x)) (planePt x (y x))) ^ 2 ∧
    ∀ C₁ C₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      origin2 ∈ C₁ → planePt x (y x) ∈ C₁ →
      inner ℝ (planePt x (y x) -ᵥ C₁.center)
        (planarTangentT x (y x) p -ᵥ planarTangentU x (y x) p) = 0 →
      origin2 ∈ C₂ → planarRayQ x (y x) ∈ C₂ →
      inner ℝ (planarRayQ x (y x) -ᵥ C₂.center)
        (planarTangentT x (y x) p -ᵥ anchorA) = 0 →
      C₁.radius = C₂.radius := by
  have hode_p : SatisfiesCartesianInterceptionODE x (y x) p := by
    rwa [← hderiv.deriv]
  refine ⟨theorem1_part1 hx0 hx1 hode_p, theorem1_part2 hx0 hx1 hode_p,
    theorem1_part3 hx0 hx1 hode_p, theorem1_part4 hx0 hx1 hode_p, ?_⟩
  intro C₁ C₂ hO₁ hP₁ htan₁ hO₂ hQ₂ htan₂
  exact theorem2_radii_eq hx0 hy hode_p hO₁ hP₁ htan₁ hO₂ hQ₂ htan₂

/-- Theorems 1 and 2 stated directly for a differentiable Cartesian curve `y : ℝ → ℝ` and
arbitrary points `U`, `Q`, `T` satisfying the `y`-axis tangent, `x = 1` ray, and `x = 1`
tangent line-incidence equations. -/
theorem theorem1_and_2_of_geometric_intercepts (y : ℝ → ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy : 0 < y x) {p : ℝ} (hderiv : HasDerivAt y p x)
    (hode : SatisfiesCartesianInterceptionODE x (y x) (deriv y x))
    {U Q T : EuclideanSpace ℝ (Fin 2)}
    (hU0 : U 0 = 0) (hU1 : U 1 - y x = p * (U 0 - x))
    (hQ0 : Q 0 = 1) (hQ1 : Q 1 * x = y x * Q 0)
    (hT0 : T 0 = 1) (hT1 : T 1 - y x = p * (T 0 - x)) :
    dist U (planePt x (y x)) = dist origin2 U + dist T Q ∧
    (1 - x) * dist U (planePt x (y x)) = dist T Q ∧
    x * dist (planePt x (y x)) T = dist T Q ∧
    Real.sin (∠ Q (planePt x (y x)) T) =
      dist origin2 (planePt x (y x)) * Real.sin (∠ T Q (planePt x (y x))) ^ 2 ∧
    ∀ C₁ C₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      origin2 ∈ C₁ → planePt x (y x) ∈ C₁ →
      inner ℝ (planePt x (y x) -ᵥ C₁.center) (T -ᵥ U) = 0 →
      origin2 ∈ C₂ → Q ∈ C₂ →
      inner ℝ (Q -ᵥ C₂.center) (T -ᵥ anchorA) = 0 →
      C₁.radius = C₂.radius := by
  obtain ⟨hQ_uniq, _, hU_uniq, hT_uniq, _⟩ :=
    planarTangent_intercepts_unique (y := y x) (p := p) hx0
  rw [hU_uniq U ⟨hU0, hU1⟩, hQ_uniq Q ⟨hQ0, hQ1⟩, hT_uniq T ⟨hT0, hT1⟩]
  exact theorem1_and_2_of_cartesian_curve y hx0 hx1 hy hderiv hode

/-- Non-vacuity witness instantiating Theorems 1 and 2 along the genuine parametric
interception curve `(planarParamX p, planarParamY p)` for any `p > 0`. -/
theorem planar_theorems1_and_2_curve_witness {p : ℝ} (hp : 0 < p) :
    let x := planarParamX p
    let y := planarParamY p
    0 < x ∧ x < 1 ∧ 0 < y ∧ SatisfiesCartesianInterceptionODE x y p ∧
    dist (planarTangentU x y p) (planePt x y) =
      dist origin2 (planarTangentU x y p) + dist (planarTangentT x y p) (planarRayQ x y) ∧
    (1 - x) * dist (planarTangentU x y p) (planePt x y) =
      dist (planarTangentT x y p) (planarRayQ x y) ∧
    x * dist (planePt x y) (planarTangentT x y p) =
      dist (planarTangentT x y p) (planarRayQ x y) ∧
    Real.sin (∠ (planarRayQ x y) (planePt x y) (planarTangentT x y p)) =
      dist origin2 (planePt x y) *
        Real.sin (∠ (planarTangentT x y p) (planarRayQ x y) (planePt x y)) ^ 2 ∧
    (∃ C₁ C₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      origin2 ∈ C₁ ∧ planePt x y ∈ C₁ ∧
      inner ℝ (planePt x y -ᵥ C₁.center) (planarTangentT x y p -ᵥ planarTangentU x y p) = 0 ∧
      origin2 ∈ C₂ ∧ planarRayQ x y ∈ C₂ ∧
      inner ℝ (planarRayQ x y -ᵥ C₂.center) (planarTangentT x y p -ᵥ anchorA) = 0 ∧
      C₁.radius = C₂.radius) := by
  intro x y
  obtain ⟨hx0, hx1, hy⟩ := planarParam_bounds hp
  have hode := planarParam_satisfies_ODE p
  obtain ⟨hO₁, hP₁, htan₁, _⟩ := tangentCircleP_spec hx0 hode
  obtain ⟨hO₂, hQ₂, htan₂, _⟩ := tangentCircleQ_spec hx0 hy hode
  refine ⟨hx0, hx1, hy, hode,
    theorem1_part1 hx0 hx1 hode, theorem1_part2 hx0 hx1 hode,
    theorem1_part3 hx0 hx1 hode, theorem1_part4 hx0 hx1 hode,
    tangentCircleP x y p, tangentCircleQ x y, hO₁, hP₁, htan₁, hO₂, hQ₂, htan₂, rfl⟩

end Papers.arxiv_2305_07873
