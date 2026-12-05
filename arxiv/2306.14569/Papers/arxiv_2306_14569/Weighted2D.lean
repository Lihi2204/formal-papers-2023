module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamalakar Karlapalem, "Scenic Routes in
   $R^d$", arXiv:2306.14569, https://arxiv.org/abs/2306.14569. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import PaperLib.Geometry.Euclidean.ApolloniusCircle
public import Papers.arxiv_2306_14569.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scenic Routes over Weighted Points in $\mathbb{R}^d$ (Section 3)

Formalization of Section 3 of *Scenic Routes in $R^d$* (`arXiv:2306.14569`), covering:

* Equivalence of equal apparent weights `w₁ / d₁ = w₂ / d₂` and the weighted scenic equation
  `w₁ d₂ = w₂ d₁` (`paper.md:113–119`).
* The Apollonius circle/line dichotomy (`paper.md:129`), reusing
  `PaperLib.Geometry.Euclidean.ApolloniusCircle`: equal weights yield the perpendicular bisector
  hyperplane (a line in `ℝ²`), whereas unequal weights yield an Apollonius sphere (a circle in
  `ℝ²`) enclosing the smaller-weight point and excluding the larger-weight point (Figure 7a).
* Circular arc length `r · ∠ p O q` (`paper.md:132`, Figure 7b): nonnegativity, symmetry,
  triangle inequality, exact chord-length relation `dist p q = 2 r sin(α / 2)`, and chord-arc
  inequality `dist p q ≤ r · α`.
* Near-equal weights curvature limit (`paper.md:181`): as `w₁ → w₂` with `w₁ ≠ w₂`, the
  Apollonius radius diverges to `+∞`.
* Disjoint weighted scenic curves (`paper.md:187`): geometric separation criteria and an explicit
  non-degenerate planar witness requiring non-scenic connecting segments.
-/

public section

namespace Papers.arxiv_2306_14569

open scoped EuclideanGeometry Real Topology

/-! ### Section 3.1: Apparent Weight and Apollonius Dichotomy -/

/-- Away from both foci `r.pos` and `b.pos`, equality of apparent weights
`w₁ / d₁ = w₂ / d₂` is equivalent to the weighted scenic equation `w₁ d₂ = w₂ d₁`
(`paper.md:113–119`). -/
theorem apparentWeight_eq_iff_isWeightedScenicPointFor {d : ℕ}
    {r b : WeightedPoint d} {p : EuclideanSpace ℝ (Fin d)}
    (hr : p ≠ r.pos) (hb : p ≠ b.pos) :
    apparentWeight r p = apparentWeight b p ↔ IsWeightedScenicPointFor r b p := by
  have hdr : dist r.pos p ≠ 0 := dist_ne_zero.mpr hr.symm
  have hdb : dist b.pos p ≠ 0 := dist_ne_zero.mpr hb.symm
  have hmul_r := apparentWeight_mul_dist r hr
  have hmul_b := apparentWeight_mul_dist b hb
  rw [isWeightedScenicPointFor_iff, dist_comm p b.pos, dist_comm p r.pos]
  constructor
  · intro h
    calc
      r.weight * dist b.pos p = (apparentWeight r p * dist r.pos p) * dist b.pos p := by
        rw [hmul_r]
      _ = (apparentWeight b p * dist b.pos p) * dist r.pos p := by
        rw [h]; ring
      _ = b.weight * dist r.pos p := by
        rw [hmul_b]
  · intro h
    apply mul_right_cancel₀ (mul_ne_zero hdr hdb)
    calc
      apparentWeight r p * (dist r.pos p * dist b.pos p)
          = (apparentWeight r p * dist r.pos p) * dist b.pos p := by ring
      _ = r.weight * dist b.pos p := by rw [hmul_r]
      _ = b.weight * dist r.pos p := h
      _ = (apparentWeight b p * dist b.pos p) * dist r.pos p := by rw [hmul_b]
      _ = apparentWeight b p * (dist r.pos p * dist b.pos p) := by ring

/-- When `r.pos ≠ b.pos`, the red point itself is never a weighted scenic point for `(r, b)`. -/
theorem left_notMem_weightedScenicLocus {d : ℕ} {r b : WeightedPoint d}
    (hne : r.pos ≠ b.pos) : r.pos ∉ weightedScenicLocus r b := by
  rw [mem_weightedScenicLocus_iff, dist_self, mul_zero]
  exact (mul_pos r.weight_pos (dist_pos.mpr hne)).ne'

/-- When `r.pos ≠ b.pos`, the blue point itself is never a weighted scenic point for `(r, b)`. -/
theorem right_notMem_weightedScenicLocus {d : ℕ} {r b : WeightedPoint d}
    (hne : r.pos ≠ b.pos) : b.pos ∉ weightedScenicLocus r b := by
  rw [mem_weightedScenicLocus_iff, dist_self, mul_zero]
  exact (mul_pos b.weight_pos (dist_pos.mpr hne.symm)).ne

/-- Exact identification of `weightedScenicLocus r b` with `Sphere.apolloniusLocus` from
`PaperLib.Geometry.Euclidean.ApolloniusCircle` at distance ratio `r.weight / b.weight`. -/
theorem weightedScenicLocus_eq_apolloniusLocus {d : ℕ} (r b : WeightedPoint d) :
    weightedScenicLocus r b =
      EuclideanGeometry.Sphere.apolloniusLocus r.pos b.pos (r.weight / b.weight) := by
  ext p
  rw [mem_weightedScenicLocus_iff, EuclideanGeometry.Sphere.mem_apolloniusLocus_iff]
  have hb : b.weight ≠ 0 := b.weight_pos.ne'
  constructor
  · intro h
    field_simp [hb]
    linarith
  · intro h
    have hmul := congrArg (fun x : ℝ ↦ b.weight * x) h
    have hsimp : b.weight * (r.weight / b.weight * dist p b.pos) = r.weight * dist p b.pos := by
      field_simp [hb]
    linarith

/-- Equal-weight case (`paper.md:129`): when `r.weight = b.weight`, the weighted scenic path
coincides with the perpendicular bisector hyperplane `scenicBisector r.pos b.pos`. -/
theorem weightedScenicLocus_eq_scenicBisector_of_weight_eq {d : ℕ} {r b : WeightedPoint d}
    (hw : r.weight = b.weight) :
    weightedScenicLocus r b = (scenicBisector r.pos b.pos : Set (EuclideanSpace ℝ (Fin d))) := by
  ext p
  rw [mem_weightedScenicLocus_iff, SetLike.mem_coe, mem_scenicBisector_iff_dist_eq, hw,
    mul_eq_mul_left_iff]
  simp only [b.weight_pos.ne', or_false, eq_comm]

/-- Unequal-weight case (`paper.md:129`): when `r.weight ≠ b.weight`, the weighted scenic path
is the Apollonius sphere `weightedScenicCircle r b` (a circle in `ℝ²`). -/
theorem weightedScenicLocus_eq_weightedScenicCircle_of_weight_ne {d : ℕ} {r b : WeightedPoint d}
    (hw : r.weight ≠ b.weight) :
    weightedScenicLocus r b = (weightedScenicCircle r b : Set (EuclideanSpace ℝ (Fin d))) := by
  have hα0 : 0 ≤ r.weight / b.weight := div_nonneg r.weight_pos.le b.weight_pos.le
  have hα_pos : 0 < r.weight / b.weight := div_pos r.weight_pos b.weight_pos
  have hα_ne_one : r.weight / b.weight ≠ 1 := by
    intro h
    exact hw ((div_eq_one_iff_eq b.weight_pos.ne').mp h)
  have h1 : 1 - (r.weight / b.weight) ^ 2 ≠ 0 := by
    intro h
    have hfac : (1 - r.weight / b.weight) * (1 + r.weight / b.weight) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hm | hp
    · exact hα_ne_one (by linarith)
    · linarith
  rw [weightedScenicLocus_eq_apolloniusLocus, weightedScenicCircle_eq_apollonius]
  exact (EuclideanGeometry.Sphere.coe_apollonius_eq_apolloniusLocus hα0 h1).symm

/-- For distinct points of unequal weights, the Apollonius sphere has strictly positive radius. -/
theorem weightedScenicCircle_radius_pos {d : ℕ} {r b : WeightedPoint d}
    (hw : r.weight ≠ b.weight) (hne : r.pos ≠ b.pos) :
    0 < (weightedScenicCircle r b).radius := by
  have hα_pos : 0 < r.weight / b.weight := div_pos r.weight_pos b.weight_pos
  have hα_ne_one : r.weight / b.weight ≠ 1 := by
    intro h
    exact hw ((div_eq_one_iff_eq b.weight_pos.ne').mp h)
  have h1 : 1 - (r.weight / b.weight) ^ 2 ≠ 0 := by
    intro h
    have hfac : (1 - r.weight / b.weight) * (1 + r.weight / b.weight) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hm | hp
    · exact hα_ne_one (by linarith)
    · linarith
  rw [weightedScenicCircle_radius]
  exact EuclideanGeometry.Sphere.apolloniusRadius_pos hα_pos h1 hne

/-- Weighted scenic path dichotomy (`paper.md:129`): for any two distinct weighted points, the
weighted scenic locus is either the perpendicular bisector hyperplane (equal weights) or a
positive-radius Apollonius sphere (unequal weights). -/
theorem weightedScenicLocus_dichotomy {d : ℕ} {r b : WeightedPoint d} (hne : r.pos ≠ b.pos) :
    (r.weight = b.weight ∧
      weightedScenicLocus r b = (scenicBisector r.pos b.pos : Set (EuclideanSpace ℝ (Fin d)))) ∨
    (r.weight ≠ b.weight ∧
      weightedScenicLocus r b = (weightedScenicCircle r b : Set (EuclideanSpace ℝ (Fin d))) ∧
      0 < (weightedScenicCircle r b).radius) := by
  by_cases hw : r.weight = b.weight
  · exact Or.inl ⟨hw, weightedScenicLocus_eq_scenicBisector_of_weight_eq hw⟩
  · exact Or.inr ⟨hw, weightedScenicLocus_eq_weightedScenicCircle_of_weight_ne hw,
      weightedScenicCircle_radius_pos hw hne⟩

/-- When `r.weight < b.weight` and `r.pos ≠ b.pos`, the lighter-weight point `r.pos` lies strictly
inside the Apollonius ball (`paper.md:124`, Figure 7a). -/
theorem left_mem_ball_weightedScenicCircle {d : ℕ} {r b : WeightedPoint d}
    (hw : r.weight < b.weight) (hne : r.pos ≠ b.pos) :
    r.pos ∈ Metric.ball (weightedScenicCircle r b).center (weightedScenicCircle r b).radius := by
  rw [weightedScenicCircle_center, weightedScenicCircle_radius]
  exact EuclideanGeometry.Sphere.left_mem_ball_apollonius
    (div_pos r.weight_pos b.weight_pos) ((div_lt_one b.weight_pos).mpr hw) hne

/-- When `r.weight < b.weight` and `r.pos ≠ b.pos`, the heavier-weight point `b.pos` lies strictly
outside the closed Apollonius ball (`paper.md:124`, Figure 7a). -/
theorem right_notMem_closedBall_weightedScenicCircle {d : ℕ} {r b : WeightedPoint d}
    (hw : r.weight < b.weight) (hne : r.pos ≠ b.pos) :
    b.pos ∉
      Metric.closedBall (weightedScenicCircle r b).center (weightedScenicCircle r b).radius := by
  rw [weightedScenicCircle_center, weightedScenicCircle_radius]
  exact EuclideanGeometry.Sphere.right_notMem_closedBall_apollonius
    (div_nonneg r.weight_pos.le b.weight_pos.le) ((div_lt_one b.weight_pos).mpr hw) hne

/-- Every weighted scenic point lies strictly closer to the smaller-weight focus than to the
larger-weight focus (`paper.md:104, 119`). -/
theorem dist_left_lt_dist_right_of_weight_lt {d : ℕ} {r b : WeightedPoint d}
    {p : EuclideanSpace ℝ (Fin d)} (hw : r.weight < b.weight) (hne : r.pos ≠ b.pos)
    (hp : p ∈ weightedScenicLocus r b) : dist p r.pos < dist p b.pos := by
  have hpb : 0 < dist p b.pos := by
    apply dist_pos.mpr
    intro heq
    exact right_notMem_weightedScenicLocus hne (heq ▸ hp)
  have heq := (mem_weightedScenicLocus_iff).mp hp
  have hlt : r.weight * dist p b.pos < b.weight * dist p b.pos :=
    mul_lt_mul_of_pos_right hw hpb
  have hlt' : b.weight * dist p r.pos < b.weight * dist p b.pos := by linarith
  exact (mul_lt_mul_iff_right₀ b.weight_pos).mp hlt'

/-! ### Section 3.2: Circular Arc Length and Chord-Arc Geometry -/

/-- Circular arc length is nonnegative whenever the sphere radius is nonnegative. -/
theorem circularArcLength_nonneg {d : ℕ}
    {c : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))} (hr : 0 ≤ c.radius)
    (p q : EuclideanSpace ℝ (Fin d)) : 0 ≤ circularArcLength c p q := by
  rw [circularArcLength_eq_mul_angle]
  exact mul_nonneg hr (EuclideanGeometry.angle_nonneg p c.center q)

/-- Circular arc length is symmetric in its two endpoints. -/
theorem circularArcLength_symm {d : ℕ}
    (c : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d)))
    (p q : EuclideanSpace ℝ (Fin d)) :
    circularArcLength c p q = circularArcLength c q p := by
  rw [circularArcLength_eq_mul_angle, circularArcLength_eq_mul_angle, EuclideanGeometry.angle_comm]

/-- Circular arc length is bounded above by `π · r`. -/
theorem circularArcLength_le_radius_mul_pi {d : ℕ}
    {c : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))} (hr : 0 ≤ c.radius)
    (p q : EuclideanSpace ℝ (Fin d)) :
    circularArcLength c p q ≤ c.radius * Real.pi := by
  rw [circularArcLength_eq_mul_angle]
  exact mul_le_mul_of_nonneg_left (EuclideanGeometry.angle_le_pi p c.center q) hr

/-- Triangle inequality for circular arc length on a sphere (`paper.md:132`). -/
theorem circularArcLength_triangle {d : ℕ}
    {c : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))} (hr : 0 ≤ c.radius)
    (p q s : EuclideanSpace ℝ (Fin d)) :
    circularArcLength c p s ≤ circularArcLength c p q + circularArcLength c q s := by
  rw [circularArcLength_eq_mul_angle, circularArcLength_eq_mul_angle,
    circularArcLength_eq_mul_angle, ← mul_add]
  exact mul_le_mul_of_nonneg_left (EuclideanGeometry.angle_le_angle_add_angle c.center p q s) hr

/-- Exact chord-length formula on a circle/sphere: for `p, q ∈ c`,
`dist p q = 2 * c.radius * sin (∠ p c.center q / 2)`. -/
theorem dist_eq_two_mul_radius_mul_sin_half_angle {d : ℕ}
    {c : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ c) (hq : q ∈ c) :
    dist p q = 2 * c.radius * Real.sin (∠ p c.center q / 2) := by
  have hr : 0 ≤ c.radius := c.radius_nonneg_of_mem hp
  have hpc : dist p c.center = c.radius := EuclideanGeometry.mem_sphere.mp hp
  have hqc : dist q c.center = c.radius := EuclideanGeometry.mem_sphere.mp hq
  have hθ0 : 0 ≤ ∠ p c.center q := EuclideanGeometry.angle_nonneg p c.center q
  have hθπ : ∠ p c.center q ≤ Real.pi := EuclideanGeometry.angle_le_pi p c.center q
  have hsin_nonneg : 0 ≤ Real.sin (∠ p c.center q / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos : Real.cos (∠ p c.center q) = 1 - 2 * Real.sin (∠ p c.center q / 2) ^ 2 := by
    have hsplit : ∠ p c.center q = ∠ p c.center q / 2 + ∠ p c.center q / 2 := by ring
    conv_lhs => rw [hsplit]
    rw [Real.cos_add]
    have hpyth := Real.sin_sq_add_cos_sq (∠ p c.center q / 2)
    nlinarith
  have hlaw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      p c.center q
  rw [hpc, hqc, hcos] at hlaw
  have hsq : dist p q ^ 2 = (2 * c.radius * Real.sin (∠ p c.center q / 2)) ^ 2 := by
    nlinarith
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (mul_nonneg (by positivity) hr) hsin_nonneg)).mp hsq

/-- Chord-arc inequality (`paper.md:132`): the Euclidean chord length between two points on a
scenic circle never exceeds the circular arc length `r · α`. -/
theorem dist_le_circularArcLength {d : ℕ}
    {c : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ c) (hq : q ∈ c) :
    dist p q ≤ circularArcLength c p q := by
  have hr : 0 ≤ c.radius := c.radius_nonneg_of_mem hp
  have hθ0 : 0 ≤ ∠ p c.center q / 2 :=
    div_nonneg (EuclideanGeometry.angle_nonneg p c.center q) (by positivity)
  rw [dist_eq_two_mul_radius_mul_sin_half_angle hp hq, circularArcLength_eq_mul_angle]
  have hsin : Real.sin (∠ p c.center q / 2) ≤ ∠ p c.center q / 2 := Real.sin_le hθ0
  nlinarith

/-- On a positive-radius scenic circle, the circular arc length vanishes iff the endpoints
coincide. -/
theorem circularArcLength_eq_zero_iff {d : ℕ}
    {c : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ c) (hq : q ∈ c) (hr : 0 < c.radius) :
    circularArcLength c p q = 0 ↔ p = q := by
  constructor
  · intro h0
    have hle := dist_le_circularArcLength hp hq
    rw [h0] at hle
    exact dist_le_zero.mp hle
  · rintro rfl
    have hpne : p ≠ c.center := by
      intro h
      rw [EuclideanGeometry.mem_sphere, h, dist_self] at hp
      linarith
    rw [circularArcLength_eq_mul_angle, EuclideanGeometry.angle_self_of_ne hpne, mul_zero]

/-! ### Section 3.3: Near-Equal Weights Limit and Disjoint Weighted Curves -/

/-- Near-equal weights curvature limit (`paper.md:181`, Pyramids of Giza remark): for distinct
points `r ≠ b` and fixed `w₂ > 0`, as `w₁ → w₂` with `w₁ ≠ w₂`, the Apollonius circle radius
diverges to `+∞` (so the circular arc approaches a straight line). -/
theorem tendsto_apolloniusRadius_atTop_near_equal_weights {d : ℕ}
    {r b : EuclideanSpace ℝ (Fin d)} (hne : r ≠ b) {w₂ : ℝ} (hw₂ : 0 < w₂) :
    Filter.Tendsto
      (fun w₁ : ℝ ↦ EuclideanGeometry.Sphere.apolloniusRadius r b (w₁ / w₂))
      (𝓝[≠] w₂) Filter.atTop := by
  have hdist : 0 < dist r b := dist_pos.mpr hne
  have hnum : Filter.Tendsto (fun w₁ : ℝ ↦ |w₁ / w₂| * dist r b) (𝓝[≠] w₂) (𝓝 (dist r b)) := by
    have hcont : Continuous (fun w₁ : ℝ ↦ |w₁ / w₂| * dist r b) := by fun_prop
    have hval : |w₂ / w₂| * dist r b = dist r b := by
      rw [div_self hw₂.ne', abs_one, one_mul]
    have ht : Filter.Tendsto (fun w₁ : ℝ ↦ |w₁ / w₂| * dist r b) (𝓝[≠] w₂)
        (𝓝 (|w₂ / w₂| * dist r b)) :=
      (hcont.continuousAt (x := w₂)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [hval] at ht
  have hden : Filter.Tendsto (fun w₁ : ℝ ↦ |1 - (w₁ / w₂) ^ 2|) (𝓝[≠] w₂) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun w₁ : ℝ ↦ |1 - (w₁ / w₂) ^ 2|) := by fun_prop
      have hval : |1 - (w₂ / w₂) ^ 2| = 0 := by
        rw [div_self hw₂.ne', one_pow, sub_self, abs_zero]
      have ht : Filter.Tendsto (fun w₁ : ℝ ↦ |1 - (w₁ / w₂) ^ 2|) (𝓝[≠] w₂)
          (𝓝 (|1 - (w₂ / w₂) ^ 2|)) :=
        (hcont.continuousAt (x := w₂)).tendsto.mono_left nhdsWithin_le_nhds
      rwa [hval] at ht
    · have hpos_nhds : Set.Ioi (0 : ℝ) ∈ 𝓝 w₂ := Ioi_mem_nhds hw₂
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hpos_nhds] with w₁ hw₁_ne hw₁_pos
      simp only [Set.mem_Ioi, abs_pos, sub_ne_zero]
      intro hsq
      have hratio_pos : 0 < w₁ / w₂ := div_pos hw₁_pos hw₂
      have hfac : (1 - w₁ / w₂) * (1 + w₁ / w₂) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hm | hp
      · exact hw₁_ne ((div_eq_one_iff_eq hw₂.ne').mp (by linarith))
      · linarith
  have hinv : Filter.Tendsto (fun w₁ : ℝ ↦ |1 - (w₁ / w₂) ^ 2|⁻¹) (𝓝[≠] w₂) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  have hprod : Filter.Tendsto
      (fun w₁ : ℝ ↦ (|w₁ / w₂| * dist r b) * |1 - (w₁ / w₂) ^ 2|⁻¹)
      (𝓝[≠] w₂) Filter.atTop :=
    Filter.Tendsto.pos_mul_atTop hdist hnum hinv
  refine hprod.congr (fun w₁ ↦ ?_)
  rw [EuclideanGeometry.Sphere.apolloniusRadius_def, ← div_eq_mul_inv]

/-- Two spheres whose centers are separated by more than the sum of their radii are disjoint. -/
theorem disjoint_spheres_of_dist_gt_add {d : ℕ}
    {c₁ c₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    (h : c₁.radius + c₂.radius < dist c₁.center c₂.center) :
    Disjoint (c₁ : Set (EuclideanSpace ℝ (Fin d))) (c₂ : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have h1 : dist c₁.center p = c₁.radius := EuclideanGeometry.mem_sphere'.mp hp₁
  have h2 : dist p c₂.center = c₂.radius := EuclideanGeometry.mem_sphere.mp hp₂
  have htri := dist_triangle c₁.center p c₂.center
  linarith

/-- Two spheres with `dist c₁.center c₂.center < |c₁.radius - c₂.radius|` (one strictly nested
inside the other) are disjoint. -/
theorem disjoint_spheres_of_dist_lt_abs_sub {d : ℕ}
    {c₁ c₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d))}
    (h : dist c₁.center c₂.center < |c₁.radius - c₂.radius|) :
    Disjoint (c₁ : Set (EuclideanSpace ℝ (Fin d))) (c₂ : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have h1 : dist p c₁.center = c₁.radius := EuclideanGeometry.mem_sphere.mp hp₁
  have h2 : dist p c₂.center = c₂.radius := EuclideanGeometry.mem_sphere.mp hp₂
  have htri₁ := dist_triangle p c₁.center c₂.center
  have htri₂ := dist_triangle p c₂.center c₁.center
  rw [dist_comm c₂.center c₁.center] at htri₂
  rcases le_or_gt c₂.radius c₁.radius with hle | hlt
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
    linarith
  · rw [abs_of_neg (sub_neg.mpr hlt)] at h
    linarith

/-- Concrete non-degenerate planar witness (`paper.md:187`): there exist two distinct weighted
red-blue pairs in `ℝ²` whose weighted scenic curves are positive-radius circles that do not
intersect, demonstrating that non-scenic connecting segments are needed in general. -/
theorem exists_disjoint_weightedScenicLoci_2D :
    ∃ (r₁ b₁ r₂ b₂ : WeightedPoint 2),
      r₁.pos ≠ b₁.pos ∧ r₂.pos ≠ b₂.pos ∧
      r₁.weight ≠ b₁.weight ∧ r₂.weight ≠ b₂.weight ∧
      0 < (weightedScenicCircle r₁ b₁).radius ∧
      0 < (weightedScenicCircle r₂ b₂).radius ∧
      Disjoint (weightedScenicLocus r₁ b₁) (weightedScenicLocus r₂ b₂) := by
  let p_r₁ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let p_b₁ : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), 0]
  let p_r₂ : EuclideanSpace ℝ (Fin 2) := !₂[(10 : ℝ), 0]
  let p_b₂ : EuclideanSpace ℝ (Fin 2) := !₂[(13 : ℝ), 0]
  let r₁ : WeightedPoint 2 := ⟨p_r₁, 1, by norm_num⟩
  let b₁ : WeightedPoint 2 := ⟨p_b₁, 2, by norm_num⟩
  let r₂ : WeightedPoint 2 := ⟨p_r₂, 1, by norm_num⟩
  let b₂ : WeightedPoint 2 := ⟨p_b₂, 2, by norm_num⟩
  have hne₁ : r₁.pos ≠ b₁.pos := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [r₁, b₁, p_r₁, p_b₁] at h0
  have hne₂ : r₂.pos ≠ b₂.pos := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [r₂, b₂, p_r₂, p_b₂] at h0
  have hw₁ : r₁.weight ≠ b₁.weight := by norm_num [r₁, b₁]
  have hw₂ : r₂.weight ≠ b₂.weight := by norm_num [r₂, b₂]
  refine ⟨r₁, b₁, r₂, b₂, hne₁, hne₂, hw₁, hw₂,
    weightedScenicCircle_radius_pos hw₁ hne₁,
    weightedScenicCircle_radius_pos hw₂ hne₂, ?_⟩
  rw [weightedScenicLocus_eq_weightedScenicCircle_of_weight_ne hw₁,
    weightedScenicLocus_eq_weightedScenicCircle_of_weight_ne hw₂]
  apply disjoint_spheres_of_dist_gt_add
  have hd₁ : dist p_r₁ p_b₁ = 3 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    norm_num [p_r₁, p_b₁, Real.dist_eq]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd₂ : dist p_r₂ p_b₂ = 3 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    norm_num [p_r₂, p_b₂, Real.dist_eq]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad₁ : (weightedScenicCircle r₁ b₁).radius = 2 := by
    rw [weightedScenicCircle_radius, EuclideanGeometry.Sphere.apolloniusRadius_def]
    simp only [r₁, b₁, hd₁]
    norm_num
  have hrad₂ : (weightedScenicCircle r₂ b₂).radius = 2 := by
    rw [weightedScenicCircle_radius, EuclideanGeometry.Sphere.apolloniusRadius_def]
    simp only [r₂, b₂, hd₂]
    norm_num
  have hc₁0 : (weightedScenicCircle r₁ b₁).center 0 = -1 := by
    rw [weightedScenicCircle_center, EuclideanGeometry.Sphere.apolloniusCenter_def]
    simp only [r₁, b₁, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, p_r₁, p_b₁]
    norm_num
  have hc₂0 : (weightedScenicCircle r₂ b₂).center 0 = 9 := by
    rw [weightedScenicCircle_center, EuclideanGeometry.Sphere.apolloniusCenter_def]
    simp only [r₂, b₂, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, p_r₂, p_b₂]
    norm_num
  have hdist_c :
      10 ≤ dist (weightedScenicCircle r₁ b₁).center (weightedScenicCircle r₂ b₂).center := by
    have hcoord := PiLp.norm_apply_le (p := 2)
      ((weightedScenicCircle r₁ b₁).center - (weightedScenicCircle r₂ b₂).center) 0
    rw [dist_eq_norm]
    rw [PiLp.sub_apply, hc₁0, hc₂0, Real.norm_eq_abs] at hcoord
    norm_num at hcoord
    exact hcoord
  linarith

end Papers.arxiv_2306_14569
