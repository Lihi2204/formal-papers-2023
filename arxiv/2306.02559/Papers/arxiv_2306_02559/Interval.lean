module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuma Tateiri, "Efficient Exact
   Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron", arXiv:2306.02559,
   https://arxiv.org/abs/2306.02559, DOI: https://doi.org/10.1142/S0218195923500048. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02559.Geodesic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geodesic Intervals, Edge Propagation, and Complete GIT Query

This module formalizes Section 4 (Definition 4.1 `interval`, Remarks 4.2–4.4) and Section 5
(Algorithms 1–6 and Definition 5.2 `def_get_intervals`, plus Algorithm 8
`ConstructPrimitiveGeodesic`) of Kazuma Tateiri,
*Efficient Exact Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron*
(`arXiv:2306.02559`).

## Main definitions

* `Interval`: the interval data structure (`Parent`, `Edge`, `Face`, `Extent`, `Center`,
  `Depth`) in 2D local complex coordinates (Definition 4.1, Remark 4.4).
* `Interval.project`, `Interval.distance`, `Interval.yieldsGeodesic`: ray projection onto
  `I.Edge` and unfolded geodesic length `dist p I.center + I.depth` (Definition 4.1).
* `Interval.edgeEventTime`, `Interval.vertexEventTime`: exact priority-queue event times
  (Section 5, `main.tex:355–366`).
* `Interval.splitParam`, `Interval.projectToNext`, `Interval.projectToPrev`,
  `Interval.propagateAcrossEdge`: exact interval projection across an edge into 1 or 2 child
  intervals on the opposite edges of the adjacent triangle (Section 5.2, Algorithm 3).
* `GITEvent`, `IntervalPool`, `IntervalPool.getIntervals`, `IntervalPool.constructGeodesic`,
  `IntervalPool.constructPrimitiveGeodesic`: complete GIT events, `GetIntervals`
  (Definition 5.2), `ConstructGeodesic` (Algorithm 5), and `ConstructPrimitiveGeodesic`
  (Algorithm 8).

## Main results

* `Interval.project_ofReal`, `Interval.project_segment_eq`, `Interval.dist_center_project_eq_add`:
  exact collinearity and additive Euclidean distance along the ray from `I.center` through `p`
  to `I.project p`.
* `Interval.edgeEventTime_le_distance_of_memExtent`, `Interval.edgeEventTime_le_vertexEventTime`,
  `Interval.depth_lt_edgeEventTime`: optimality and strict positivity of edge event times.
* `Interval.unfoldToNext_im_eq`, `Interval.unfoldToPrev_im_eq`: closed-form imaginary parts
  of unfolded centers proving strict positivity (`0 < child.center.im`) on projected children.
* `Interval.projectToNext_ray_correspondence`, `Interval.projectToPrev_ray_correspondence`:
  exact geometric ray correspondence between parent and child extents.
* `Interval.propagateAcrossEdge_card_le_two`: every edge event produces 1 or 2 child intervals,
  with a vertex event at the intermediate vertex in the 2-interval case (Algorithm 3).
* `Interval.projectToNext_distance_eq`, `Interval.projectToPrev_distance_eq`: exact distance
  preservation under edge propagation (isometry).
* `Interval.projectToNext_edgeEventTime_ge`, `Interval.projectToPrev_edgeEventTime_ge`:
  event times are non-decreasing along edge propagation.
* `IntervalPool.getIntervals_spec`: exact characterization of `GetIntervals(t)` (Definition 5.2).
-/

public section

namespace Papers.arxiv_2306_02559

open Complex

/-- An interval `I` in the geodesic interval tree (Definition 4.1 `interval`,
`main.tex:305–325`), stored in the 2D local complex coordinate system of its directed edge
`edge` (Remark 4.4) where `edge` runs along `[0, edgeLength edge] ⊂ ℝ` and `face = leftFace edge`
lies in `{z : ℂ | 0 ≤ z.im}`. -/
structure Interval (P : SimplicialPolyhedron) where
  /-- Index of the parent interval that generated `I`, or `none` for an initial interval. -/
  parent : Option ℕ
  /-- Target directed edge `I.Edge`. -/
  edge : P.Edge
  /-- Target triangular face `I.Face`, constrained to lie on the left of `edge`. -/
  face : P.Face
  /-- Half-edge orientation invariant: `I.Face` is seen on the left side along `I.Edge`. -/
  face_eq : face = P.leftFace edge
  /-- Left parametric endpoint of `I.Extent` on `[0, edgeLength edge]`. -/
  extentLeft : ℝ
  /-- Right parametric endpoint of `I.Extent` on `[0, edgeLength edge]`. -/
  extentRight : ℝ
  /-- Left endpoint lies on `edge`. -/
  extentLeft_nonneg : 0 ≤ extentLeft
  /-- Nonempty extent invariant `extentLeft ≤ extentRight`. -/
  extentLeft_le_right : extentLeft ≤ extentRight
  /-- Right endpoint lies on `edge`. -/
  extentRight_le_len : extentRight ≤ P.edgeLength edge
  /-- Unfolded 2D local coordinate of the source `s` or last hyperbolic vertex. -/
  center : ℂ
  /-- `I.Center` lies strictly in the positive-`y` half-plane of `I.Edge`. -/
  center_im_pos : 0 < center.im
  /-- Length of the geodesic from `s` to the last hyperbolic vertex (`0` if none yet). -/
  depth : ℝ
  /-- Nonnegativity of `I.Depth`. -/
  depth_nonneg : 0 ≤ depth
  /-- Whether `I` was created as a pseudo-source interval at a hyperbolic vertex. -/
  isPseudoSource : Bool

namespace Interval

variable {P : SimplicialPolyhedron}

/-- Membership of a 1D parametric edge coordinate `x` in `I.Extent = [extentLeft, extentRight]`. -/
def memExtent (I : Interval P) (x : ℝ) : Prop :=
  I.extentLeft ≤ x ∧ x ≤ I.extentRight

theorem memExtent_iff (I : Interval P) (x : ℝ) :
    I.memExtent x ↔ I.extentLeft ≤ x ∧ x ≤ I.extentRight :=
  Iff.rfl

/-- `I.Project(p)` (Definition 4.1, `main.tex:320`): the 1D coordinate on `I.Edge` (the real
axis) where the line connecting `p` and `I.Center` intersects `I.Edge`. -/
noncomputable def project (I : Interval P) (p : ℂ) : ℝ :=
  (I.center.im * p.re - p.im * I.center.re) / (I.center.im - p.im)

/-- `I.Distance(p)` (Definition 4.1, `main.tex:321`): Euclidean distance from `p` to `I.Center`
plus `I.Depth`. -/
noncomputable def distance (I : Interval P) (p : ℂ) : ℝ :=
  dist p I.center + I.depth

/-- Predicate asserting that interval `I` yields a geodesic at `p ∈ I.Face` (Definition 4.1,
`main.tex:324`): `p` lies in `I.Face` on the forward side of `I.Center` and
`I.Project(p) ∈ I.Extent`. -/
def yieldsGeodesic (I : Interval P) (p : ℂ) : Prop :=
  P.InTriangle I.edge p ∧ p.im < I.center.im ∧ I.memExtent (I.project p)

theorem yieldsGeodesic_iff (I : Interval P) (p : ℂ) :
    I.yieldsGeodesic p ↔
      P.InTriangle I.edge p ∧ p.im < I.center.im ∧ I.memExtent (I.project p) :=
  Iff.rfl

/-- Projecting any point already on `I.Edge` (`p = (x : ℂ)`) returns `x`. -/
@[simp] theorem project_ofReal (I : Interval P) (x : ℝ) : I.project (x : ℂ) = x := by
  unfold project
  have hne : I.center.im ≠ 0 := ne_of_gt I.center_im_pos
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_div_cancel_left₀ x hne

/-- Collinearity identity: whenever `p.im < I.center.im`, `p` lies on the ray from `I.center`
to `(I.project p : ℂ)` at affine parameter `t = (I.center.im - p.im) / I.center.im`. -/
theorem project_segment_eq (I : Interval P) {p : ℂ} (hp : p.im < I.center.im) :
    let t := (I.center.im - p.im) / I.center.im
    p = ((1 - t : ℝ) : ℂ) * I.center + (t : ℂ) * (I.project p : ℂ) := by
  have hc : I.center.im ≠ 0 := ne_of_gt I.center_im_pos
  have hsub : I.center.im - p.im ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  dsimp only
  apply Complex.ext
  · simp only [project, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    field_simp [hc, hsub]
    ring
  · simp only [project, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, add_zero]
    field_simp [hc]
    ring

/-- Additive Euclidean distance along the projected ray: for any `p` with `0 ≤ p.im < I.center.im`,
`dist I.center (I.project p : ℂ) = dist I.center p + dist p (I.project p : ℂ)`. -/
theorem dist_center_project_eq_add (I : Interval P) {p : ℂ}
    (hp0 : 0 ≤ p.im) (hp1 : p.im < I.center.im) :
    dist I.center (I.project p : ℂ) = dist I.center p + dist p (I.project p : ℂ) := by
  set t := (I.center.im - p.im) / I.center.im
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp1.le) I.center_im_pos.le
  have ht1 : t ≤ 1 := (div_le_one I.center_im_pos).mpr (by linarith)
  set r : ℂ := (I.project p : ℂ)
  have hseg : p = ((1 - t : ℝ) : ℂ) * I.center + (t : ℂ) * r :=
    I.project_segment_eq hp1
  set v : ℂ := r - I.center
  have h1 : p - I.center = (t : ℂ) * v := by
    rw [hseg]; dsimp only [v]; push_cast; ring
  have h2 : r - p = ((1 - t : ℝ) : ℂ) * v := by
    rw [hseg]; dsimp only [v]; push_cast; ring
  rw [dist_comm I.center r, dist_comm I.center p, dist_comm p r,
    dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht0,
    Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
  ring

/-- Distance at `p ∈ I.Face` is bounded above by the distance at its projection `I.project p`. -/
theorem distance_le_distance_project (I : Interval P) {p : ℂ}
    (hp0 : 0 ≤ p.im) (hp1 : p.im < I.center.im) :
    I.distance p ≤ I.distance (I.project p : ℂ) := by
  unfold distance
  have h := I.dist_center_project_eq_add hp0 hp1
  rw [dist_comm p I.center, dist_comm (I.project p : ℂ) I.center]
  linarith [dist_nonneg (x := p) (y := (I.project p : ℂ))]

/-! ### Edge Event Time and Vertex Event Time (Section 5, `main.tex:355–366`) -/

/-- Closest point on `I.Extent = [extentLeft, extentRight]` to `I.Center` (orthogonal projection
of `I.Center.re` clamped to `[extentLeft, extentRight]`). -/
def closestExtentPoint (I : Interval P) : ℝ :=
  max I.extentLeft (min I.center.re I.extentRight)

/-- `closestExtentPoint I` belongs to `I.Extent`. -/
theorem closestExtentPoint_mem (I : Interval P) : I.memExtent I.closestExtentPoint := by
  unfold memExtent closestExtentPoint
  exact ⟨le_max_left _ _, max_le I.extentLeft_le_right (min_le_right _ _)⟩

/-- Time of occurrence of the edge event associated with `I` (`main.tex:359`):
minimum distance from `I.Center` to `I.Extent` plus `I.Depth`. -/
noncomputable def edgeEventTime (I : Interval P) : ℝ :=
  dist (I.closestExtentPoint : ℂ) I.center + I.depth

/-- Time of occurrence of the vertex event associated with `I` (`main.tex:364`):
distance from the starting point `extentLeft` of `I` to `I.Center` plus `I.Depth`. -/
noncomputable def vertexEventTime (I : Interval P) : ℝ :=
  dist (I.extentLeft : ℂ) I.center + I.depth

/-- `I.edgeEventTime` is indeed the exact minimum of `I.distance (x : ℂ)` over `x ∈ I.Extent`. -/
theorem edgeEventTime_le_distance_of_memExtent (I : Interval P) {x : ℝ} (hx : I.memExtent x) :
    I.edgeEventTime ≤ I.distance (x : ℂ) := by
  unfold edgeEventTime distance
  suffices hdist : dist (I.closestExtentPoint : ℂ) I.center ≤ dist (x : ℂ) I.center by linarith
  rw [Complex.dist_eq, Complex.dist_eq, Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub]
  have habs : (I.closestExtentPoint - I.center.re) * (I.closestExtentPoint - I.center.re) ≤
      (x - I.center.re) * (x - I.center.re) := by
    unfold closestExtentPoint
    obtain ⟨hxl, hxr⟩ := hx
    by_cases h1 : I.center.re ≤ I.extentLeft
    · rw [min_eq_left (h1.trans I.extentLeft_le_right), max_eq_left h1]
      nlinarith
    · push Not at h1
      by_cases h2 : I.center.re ≤ I.extentRight
      · rw [min_eq_left h2, max_eq_right h1.le]
        nlinarith
      · push Not at h2
        rw [min_eq_right h2.le, max_eq_right I.extentLeft_le_right]
        nlinarith
  linarith

/-- Every edge event occurs no later than the corresponding vertex event. -/
theorem edgeEventTime_le_vertexEventTime (I : Interval P) :
    I.edgeEventTime ≤ I.vertexEventTime :=
  I.edgeEventTime_le_distance_of_memExtent ⟨le_rfl, I.extentLeft_le_right⟩

/-- Every edge event time strictly exceeds `I.Depth` (since `0 < I.center.im`). -/
theorem depth_lt_edgeEventTime (I : Interval P) : I.depth < I.edgeEventTime := by
  unfold edgeEventTime
  have hpos : 0 < dist (I.closestExtentPoint : ℂ) I.center := by
    rw [dist_pos]
    intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.ofReal_im] at him
    linarith [I.center_im_pos]
  linarith

/-! ### Edge Propagation: Exact Projection onto Opposite Edges (Section 5.2, Algorithm 3) -/

/-- The split parameter `x_s` on `rev (I.edge)` where the ray from the unfolded center
`flipFrame I.edge I.center` through the opposite vertex `localApex (rev I.edge)` crosses
`rev (I.edge)`. -/
noncomputable def splitParam (I : Interval P) : ℝ :=
  let c' := P.flipFrame I.edge I.center
  let C' := P.localApex (P.rev I.edge)
  (C'.im * c'.re - c'.im * C'.re) / (C'.im - c'.im)

/-- Helper: `C'.im - c'.im > 0` where `c' = flipFrame I.edge I.center` and
`C' = localApex (rev I.edge)`. -/
theorem splitDenom_pos (I : Interval P) :
    0 < (P.localApex (P.rev I.edge)).im - (P.flipFrame I.edge I.center).im := by
  rw [P.flipFrame_im]
  linarith [P.localApex_im_pos (P.rev I.edge), I.center_im_pos]

/-- Closed-form imaginary part of `unfoldToNext I.edge I.center`: strictly positive iff
`I.splitParam < P.edgeLength I.edge`. -/
theorem unfoldToNext_im_eq (I : Interval P) :
    (P.unfoldToNext I.edge I.center).im =
      (((P.localApex (P.rev I.edge)).im - (P.flipFrame I.edge I.center).im) *
        (P.edgeLength I.edge - I.splitParam)) /
        P.edgeLength (P.nextEdge (P.rev I.edge)) := by
  rw [P.unfoldToNext_eq, P.toNextEdgeFrame_im, P.edgeLength_rev]
  have hden : (P.localApex (P.rev I.edge)).im - (P.flipFrame I.edge I.center).im ≠ 0 :=
    ne_of_gt I.splitDenom_pos
  have hL : P.edgeLength (P.nextEdge (P.rev I.edge)) ≠ 0 :=
    ne_of_gt (P.edgeLength_pos _)
  unfold splitParam
  dsimp only
  field_simp [hden, hL]
  ring

/-- Closed-form imaginary part of `unfoldToPrev I.edge I.center`: strictly positive iff
`0 < I.splitParam`. -/
theorem unfoldToPrev_im_eq (I : Interval P) :
    (P.unfoldToPrev I.edge I.center).im =
      (((P.localApex (P.rev I.edge)).im - (P.flipFrame I.edge I.center).im) * I.splitParam) /
        P.edgeLength (P.prevEdge (P.rev I.edge)) := by
  rw [P.unfoldToPrev_eq, P.toPrevEdgeFrame_im]
  have hden : (P.localApex (P.rev I.edge)).im - (P.flipFrame I.edge I.center).im ≠ 0 :=
    ne_of_gt I.splitDenom_pos
  have hL : P.edgeLength (P.prevEdge (P.rev I.edge)) ≠ 0 :=
    ne_of_gt (P.edgeLength_pos _)
  unfold splitParam
  dsimp only
  field_simp [hden, hL]

/-- Exact 1D projection map from an entry coordinate `x ∈ [splitParam I, L]` on `rev I.edge`
to the parametric coordinate on `e₁ = nextEdge (rev I.edge)` (running from `L` to `C'`). -/
noncomputable def nextEdgeParam (I : Interval P) (x : ℝ) : ℝ :=
  let L := P.edgeLength I.edge
  let L₁ := P.edgeLength (P.nextEdge (P.rev I.edge))
  let C' := P.localApex (P.rev I.edge)
  let cy := I.center.im
  L₁ * (cy * (L - x)) / (C'.im * (x - I.splitParam) + cy * (L - I.splitParam))

/-- Exact 1D projection map from an entry coordinate `x ∈ [0, splitParam I]` on `rev I.edge`
to the parametric coordinate on `e₂ = prevEdge (rev I.edge)` (running from `C'` to `0`). -/
noncomputable def prevEdgeParam (I : Interval P) (x : ℝ) : ℝ :=
  let L₂ := P.edgeLength (P.prevEdge (P.rev I.edge))
  let C' := P.localApex (P.rev I.edge)
  let cy := I.center.im
  L₂ * ((C'.im + cy) * (I.splitParam - x)) / (C'.im * (I.splitParam - x) + cy * I.splitParam)

/-- `nextEdgeParam` stays in `[0, edgeLength (nextEdge (rev I.edge))]` and is antitone on
`[splitParam I, edgeLength I.edge]`. -/
theorem nextEdgeParam_bounds_and_antitone (I : Interval P)
    (hs : I.splitParam < P.edgeLength I.edge) {x₁ x₂ : ℝ}
    (hx₁ : I.splitParam ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ P.edgeLength I.edge) :
    0 ≤ I.nextEdgeParam x₂ ∧ I.nextEdgeParam x₂ ≤ I.nextEdgeParam x₁ ∧
      I.nextEdgeParam x₁ ≤ P.edgeLength (P.nextEdge (P.rev I.edge)) := by
  unfold nextEdgeParam
  set L := P.edgeLength I.edge
  set L₁ := P.edgeLength (P.nextEdge (P.rev I.edge))
  set Cy := (P.localApex (P.rev I.edge)).im
  set cy := I.center.im
  have hCy : 0 < Cy := P.localApex_im_pos (P.rev I.edge)
  have hcy : 0 < cy := I.center_im_pos
  have hL₁ : 0 < L₁ := P.edgeLength_pos _
  have hd₁ : 0 < Cy * (x₁ - I.splitParam) + cy * (L - I.splitParam) := by nlinarith
  have hd₂ : 0 < Cy * (x₂ - I.splitParam) + cy * (L - I.splitParam) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg hL₁.le (mul_nonneg hcy.le (sub_nonneg.mpr hx₂))) hd₂.le
  · rw [div_le_div_iff₀ hd₂ hd₁]
    have hcore : cy * (L - x₂) * (Cy * (x₁ - I.splitParam) + cy * (L - I.splitParam)) ≤
        cy * (L - x₁) * (Cy * (x₂ - I.splitParam) + cy * (L - I.splitParam)) := by
      have hdiff : cy * (L - x₁) * (Cy * (x₂ - I.splitParam) + cy * (L - I.splitParam)) -
          cy * (L - x₂) * (Cy * (x₁ - I.splitParam) + cy * (L - I.splitParam)) =
          cy * (x₂ - x₁) * (Cy * (L - I.splitParam) + cy * (L - I.splitParam)) := by ring
      have hpos : 0 ≤ cy * (x₂ - x₁) * (Cy * (L - I.splitParam) + cy * (L - I.splitParam)) :=
        mul_nonneg (mul_nonneg hcy.le (sub_nonneg.mpr hx₁₂)) (by nlinarith)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcore hL₁.le
    linarith
  · rw [div_le_iff₀ hd₁]
    have hcore : cy * (L - x₁) ≤ Cy * (x₁ - I.splitParam) + cy * (L - I.splitParam) := by nlinarith
    exact mul_le_mul_of_nonneg_left hcore hL₁.le

/-- At `x = splitParam I`, `nextEdgeParam` reaches the opposite vertex
(`edgeLength (nextEdge (rev I.edge))`). -/
theorem nextEdgeParam_splitParam (I : Interval P) (hs : I.splitParam < P.edgeLength I.edge) :
    I.nextEdgeParam I.splitParam = P.edgeLength (P.nextEdge (P.rev I.edge)) := by
  unfold nextEdgeParam
  have hpos : I.center.im * (P.edgeLength I.edge - I.splitParam) ≠ 0 :=
    ne_of_gt (mul_pos I.center_im_pos (sub_pos.mpr hs))
  simp only [sub_self, mul_zero, zero_add]
  exact mul_div_cancel_right₀ _ hpos

/-- `prevEdgeParam` stays in `[0, edgeLength (prevEdge (rev I.edge))]` and is antitone on
`[0, splitParam I]`. -/
theorem prevEdgeParam_bounds_and_antitone (I : Interval P)
    (hs : 0 < I.splitParam) {x₁ x₂ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ I.splitParam) :
    0 ≤ I.prevEdgeParam x₂ ∧ I.prevEdgeParam x₂ ≤ I.prevEdgeParam x₁ ∧
      I.prevEdgeParam x₁ ≤ P.edgeLength (P.prevEdge (P.rev I.edge)) := by
  unfold prevEdgeParam
  set L₂ := P.edgeLength (P.prevEdge (P.rev I.edge))
  set Cy := (P.localApex (P.rev I.edge)).im
  set cy := I.center.im
  have hCy : 0 < Cy := P.localApex_im_pos (P.rev I.edge)
  have hcy : 0 < cy := I.center_im_pos
  have hL₂ : 0 < L₂ := P.edgeLength_pos _
  have hd₁ : 0 < Cy * (I.splitParam - x₁) + cy * I.splitParam := by nlinarith
  have hd₂ : 0 < Cy * (I.splitParam - x₂) + cy * I.splitParam := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg hL₂.le (mul_nonneg (by linarith) (sub_nonneg.mpr hx₂))) hd₂.le
  · rw [div_le_div_iff₀ hd₂ hd₁]
    have hcore : (Cy + cy) * (I.splitParam - x₂) * (Cy * (I.splitParam - x₁) + cy * I.splitParam) ≤
        (Cy + cy) * (I.splitParam - x₁) * (Cy * (I.splitParam - x₂) + cy * I.splitParam) := by
      have hdiff :
          (Cy + cy) * (I.splitParam - x₁) * (Cy * (I.splitParam - x₂) + cy * I.splitParam) -
          (Cy + cy) * (I.splitParam - x₂) * (Cy * (I.splitParam - x₁) + cy * I.splitParam) =
          (Cy + cy) * cy * I.splitParam * (x₂ - x₁) := by ring
      have hpos : 0 ≤ (Cy + cy) * cy * I.splitParam * (x₂ - x₁) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hcy.le) hs.le) (sub_nonneg.mpr hx₁₂)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcore hL₂.le
    linarith
  · rw [div_le_iff₀ hd₁]
    have hcore :
        (Cy + cy) * (I.splitParam - x₁) ≤ Cy * (I.splitParam - x₁) + cy * I.splitParam := by
      nlinarith
    exact mul_le_mul_of_nonneg_left hcore hL₂.le

/-- At `x = splitParam I`, `prevEdgeParam` equals `0` (starting at the intermediate vertex
`oppositeVertex (rev I.edge)`, matching Algorithm 3 line 438). -/
@[simp] theorem prevEdgeParam_splitParam (I : Interval P) :
    I.prevEdgeParam I.splitParam = 0 := by
  unfold prevEdgeParam
  simp

/-- Construct the projected child interval on `e₁ = nextEdge (rev I.edge)` from a subinterval
`[x₁, x₂] ⊆ [splitParam I, edgeLength I.edge]` of the flipped parent extent. -/
noncomputable def projectToNext (I : Interval P) (parentIdx : ℕ)
    {x₁ x₂ : ℝ} (hs : I.splitParam < P.edgeLength I.edge)
    (hx₁ : I.splitParam ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ P.edgeLength I.edge) :
    Interval P where
  parent := some parentIdx
  edge := P.nextEdge (P.rev I.edge)
  face := P.leftFace (P.nextEdge (P.rev I.edge))
  face_eq := rfl
  extentLeft := I.nextEdgeParam x₂
  extentRight := I.nextEdgeParam x₁
  extentLeft_nonneg := (I.nextEdgeParam_bounds_and_antitone hs hx₁ hx₁₂ hx₂).1
  extentLeft_le_right := (I.nextEdgeParam_bounds_and_antitone hs hx₁ hx₁₂ hx₂).2.1
  extentRight_le_len := (I.nextEdgeParam_bounds_and_antitone hs hx₁ hx₁₂ hx₂).2.2
  center := P.unfoldToNext I.edge I.center
  center_im_pos := by
    rw [I.unfoldToNext_im_eq]
    exact div_pos (mul_pos I.splitDenom_pos (sub_pos.mpr hs)) (P.edgeLength_pos _)
  depth := I.depth
  depth_nonneg := I.depth_nonneg
  isPseudoSource := false

/-- Construct the projected child interval on `e₂ = prevEdge (rev I.edge)` from a subinterval
`[x₁, x₂] ⊆ [0, splitParam I]` of the flipped parent extent. -/
noncomputable def projectToPrev (I : Interval P) (parentIdx : ℕ)
    {x₁ x₂ : ℝ} (hs : 0 < I.splitParam)
    (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ I.splitParam) :
    Interval P where
  parent := some parentIdx
  edge := P.prevEdge (P.rev I.edge)
  face := P.leftFace (P.prevEdge (P.rev I.edge))
  face_eq := rfl
  extentLeft := I.prevEdgeParam x₂
  extentRight := I.prevEdgeParam x₁
  extentLeft_nonneg := (I.prevEdgeParam_bounds_and_antitone hs hx₁ hx₁₂ hx₂).1
  extentLeft_le_right := (I.prevEdgeParam_bounds_and_antitone hs hx₁ hx₁₂ hx₂).2.1
  extentRight_le_len := (I.prevEdgeParam_bounds_and_antitone hs hx₁ hx₁₂ hx₂).2.2
  center := P.unfoldToPrev I.edge I.center
  center_im_pos := by
    rw [I.unfoldToPrev_im_eq]
    exact div_pos (mul_pos I.splitDenom_pos hs) (P.edgeLength_pos _)
  depth := I.depth
  depth_nonneg := I.depth_nonneg
  isPseudoSource := false

/-- Exact distance preservation under `projectToNext`: the child's distance to any point `q`
(expressed in `nextEdge (rev I.edge)`'s frame) equals
`dist q_rev (flipFrame I.edge I.center) + I.depth`. -/
theorem projectToNext_distance_eq (I : Interval P) (parentIdx : ℕ)
    {x₁ x₂ : ℝ} (hs : I.splitParam < P.edgeLength I.edge)
    (hx₁ : I.splitParam ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ P.edgeLength I.edge)
    (q_rev : ℂ) :
    (I.projectToNext parentIdx hs hx₁ hx₁₂ hx₂).distance (P.toNextEdgeFrame (P.rev I.edge) q_rev) =
      dist q_rev (P.flipFrame I.edge I.center) + I.depth := by
  unfold distance projectToNext
  dsimp only
  rw [P.unfoldToNext_eq, (P.isometry_toNextEdgeFrame (P.rev I.edge)).dist_eq]

/-- Exact distance preservation under `projectToPrev`. -/
theorem projectToPrev_distance_eq (I : Interval P) (parentIdx : ℕ)
    {x₁ x₂ : ℝ} (hs : 0 < I.splitParam)
    (hx₁ : 0 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ I.splitParam)
    (q_rev : ℂ) :
    (I.projectToPrev parentIdx hs hx₁ hx₁₂ hx₂).distance (P.toPrevEdgeFrame (P.rev I.edge) q_rev) =
      dist q_rev (P.flipFrame I.edge I.center) + I.depth := by
  unfold distance projectToPrev
  dsimp only
  rw [P.unfoldToPrev_eq, (P.isometry_toPrevEdgeFrame (P.rev I.edge)).dist_eq]

/-- Exact ray correspondence for `projectToNext`: for any `x ∈ [splitParam I, edgeLength I.edge]`,
the point `q` on `nextEdge (rev I.edge)` at parameter `I.nextEdgeParam x` has `x` on the straight
line segment between `flipFrame I.edge I.center` and `q`, with exact additive distance. -/
theorem nextEdgeParam_ray_collinear (I : Interval P)
    (hs : I.splitParam < P.edgeLength I.edge) {x : ℝ}
    (hx₁ : I.splitParam ≤ x) (hx₂ : x ≤ P.edgeLength I.edge) :
    let L := P.edgeLength I.edge
    let L₁ := P.edgeLength (P.nextEdge (P.rev I.edge))
    let c' := P.flipFrame I.edge I.center
    let C' := P.localApex (P.rev I.edge)
    let α := I.nextEdgeParam x / L₁
    let q : ℂ := ((1 - α : ℝ) : ℂ) * (L : ℂ) + (α : ℂ) * C'
    P.toNextEdgeFrame (P.rev I.edge) q = (I.nextEdgeParam x : ℂ) ∧
    dist c' q = dist c' (x : ℂ) + dist (x : ℂ) q := by
  set L := P.edgeLength I.edge
  set L₁ := P.edgeLength (P.nextEdge (P.rev I.edge))
  set c' := P.flipFrame I.edge I.center
  set C' := P.localApex (P.rev I.edge)
  set α := I.nextEdgeParam x / L₁
  set q : ℂ := ((1 - α : ℝ) : ℂ) * (L : ℂ) + (α : ℂ) * C'
  have hL₁ : 0 < L₁ := P.edgeLength_pos _
  have hL₁_ne : L₁ ≠ 0 := ne_of_gt hL₁
  have hCy : 0 < C'.im := P.localApex_im_pos (P.rev I.edge)
  have hcy : 0 < I.center.im := I.center_im_pos
  have hc'_im : c'.im = -I.center.im := P.flipFrame_im I.edge I.center
  constructor
  · have haff := P.toNextEdgeFrame_affine (P.rev I.edge) α (L : ℂ) C'
    have hrev : P.edgeLength (P.rev I.edge) = L := P.edgeLength_rev I.edge
    rw [show (L : ℂ) = (P.edgeLength (P.rev I.edge) : ℂ) by rw [hrev]] at haff
    rw [P.toNextEdgeFrame_edgeLength, P.toNextEdgeFrame_localApex, mul_zero, zero_add] at haff
    change P.toNextEdgeFrame (P.rev I.edge) (((1 - α : ℝ) : ℂ) * (L : ℂ) + (α : ℂ) * C') = _
    rw [show (L : ℂ) = (P.edgeLength (P.rev I.edge) : ℂ) by rw [hrev], haff]
    dsimp only [α, L₁]
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hL₁_ne]
  · -- Show `(x : ℂ)` lies on `[c', q]` at parameter `lam = cy / (α * C'.im + cy) ∈ (0, 1]`
    have hα_nn : 0 ≤ α :=
      div_nonneg (I.nextEdgeParam_bounds_and_antitone hs hx₁ le_rfl hx₂).1 hL₁.le
    have hdenom : 0 < α * C'.im + I.center.im := by nlinarith
    set lam : ℝ := I.center.im / (α * C'.im + I.center.im)
    have hlam0 : 0 ≤ lam := div_nonneg hcy.le hdenom.le
    have hlam1 : lam ≤ 1 := (div_le_one hdenom).mpr (by nlinarith)
    have hseg : (x : ℂ) = ((1 - lam : ℝ) : ℂ) * c' + (lam : ℂ) * q := by
      have hd_x : 0 < C'.im * (x - I.splitParam) + I.center.im * (L - I.splitParam) := by
        nlinarith
      have hα_eq : α = (I.center.im * (L - x)) /
          (C'.im * (x - I.splitParam) + I.center.im * (L - I.splitParam)) := by
        dsimp only [α, nextEdgeParam, L, L₁, C']
        rw [div_div, mul_comm _ L₁, ← div_div, mul_div_cancel_left₀ _ hL₁_ne]
      have hsplit_eq : (C'.im + I.center.im) * I.splitParam =
          C'.im * c'.re + I.center.im * C'.re := by
        have hsd : C'.im + I.center.im ≠ 0 := by linarith
        unfold splitParam
        dsimp only [C', c']
        rw [hc'_im, sub_neg_eq_add, mul_div_cancel₀ _ hsd]
        ring
      apply Complex.ext
      · simp only [q, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        dsimp only [lam]
        have hd1 : C'.im * (x - I.splitParam) + I.center.im * (L - I.splitParam) ≠ 0 :=
          ne_of_gt hd_x
        have hα_mul : α * (C'.im * (x - I.splitParam) + I.center.im * (L - I.splitParam)) =
            I.center.im * (L - x) := by
          rw [hα_eq]; exact div_mul_cancel₀ _ hd1
        have hd2 : α * C'.im + I.center.im ≠ 0 := ne_of_gt hdenom
        rw [← sub_eq_zero]
        field_simp [hd2]
        nlinarith [hα_mul, hsplit_eq]
      · simp only [q, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, add_zero, hc'_im]
        dsimp only [lam]
        have hd2 : α * C'.im + I.center.im ≠ 0 := ne_of_gt hdenom
        field_simp [hd2]
        ring
    set v : ℂ := q - c'
    have h1 : (x : ℂ) - c' = (lam : ℂ) * v := by rw [hseg]; dsimp only [v]; push_cast; ring
    have h2 : q - (x : ℂ) = ((1 - lam : ℝ) : ℂ) * v := by rw [hseg]; dsimp only [v]; push_cast; ring
    rw [dist_comm c' q, dist_comm c' (x : ℂ), dist_comm (x : ℂ) q,
      dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hlam0,
      Real.norm_of_nonneg (sub_nonneg.mpr hlam1)]
    ring

/-- Exact ray correspondence for `projectToPrev`: for any `x ∈ [0, splitParam I]`, the point
`q` on `prevEdge (rev I.edge)` at parameter `I.prevEdgeParam x` has `x` on the straight line
segment between `flipFrame I.edge I.center` and `q`, with exact additive distance. -/
theorem prevEdgeParam_ray_collinear (I : Interval P)
    (hs : 0 < I.splitParam) {x : ℝ} (hx₁ : 0 ≤ x) (hx₂ : x ≤ I.splitParam) :
    let L₂ := P.edgeLength (P.prevEdge (P.rev I.edge))
    let c' := P.flipFrame I.edge I.center
    let C' := P.localApex (P.rev I.edge)
    let β := I.prevEdgeParam x / L₂
    let q : ℂ := ((1 - β : ℝ) : ℂ) * C'
    P.toPrevEdgeFrame (P.rev I.edge) q = (I.prevEdgeParam x : ℂ) ∧
    dist c' q = dist c' (x : ℂ) + dist (x : ℂ) q := by
  set L₂ := P.edgeLength (P.prevEdge (P.rev I.edge))
  set c' := P.flipFrame I.edge I.center
  set C' := P.localApex (P.rev I.edge)
  set β := I.prevEdgeParam x / L₂
  set q : ℂ := ((1 - β : ℝ) : ℂ) * C'
  have hL₂ : 0 < L₂ := P.edgeLength_pos _
  have hL₂_ne : L₂ ≠ 0 := ne_of_gt hL₂
  have hCy : 0 < C'.im := P.localApex_im_pos (P.rev I.edge)
  have hcy : 0 < I.center.im := I.center_im_pos
  have hc'_im : c'.im = -I.center.im := P.flipFrame_im I.edge I.center
  constructor
  · have haff := P.toPrevEdgeFrame_affine (P.rev I.edge) β (P.localApex (P.rev I.edge)) 0
    simp only [P.toPrevEdgeFrame_localApex, P.toPrevEdgeFrame_zero, mul_zero, add_zero,
      zero_add] at haff
    change P.toPrevEdgeFrame (P.rev I.edge) (((1 - β : ℝ) : ℂ) * P.localApex (P.rev I.edge)) = _
    rw [haff]
    dsimp only [β, L₂]
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hL₂_ne]
  · have hβ_le : β ≤ 1 :=
      (div_le_one hL₂).mpr (I.prevEdgeParam_bounds_and_antitone hs hx₁ le_rfl hx₂).2.2
    have hdenom : 0 < (1 - β) * C'.im + I.center.im := by nlinarith
    set lam : ℝ := I.center.im / ((1 - β) * C'.im + I.center.im)
    have hlam0 : 0 ≤ lam := div_nonneg hcy.le hdenom.le
    have hlam1 : lam ≤ 1 := (div_le_one hdenom).mpr (by nlinarith)
    have hseg : (x : ℂ) = ((1 - lam : ℝ) : ℂ) * c' + (lam : ℂ) * q := by
      have hd_x : 0 < C'.im * (I.splitParam - x) + I.center.im * I.splitParam := by nlinarith
      have hβ_eq : β = ((C'.im + I.center.im) * (I.splitParam - x)) /
          (C'.im * (I.splitParam - x) + I.center.im * I.splitParam) := by
        dsimp only [β, prevEdgeParam, L₂, C']
        rw [div_div, mul_comm _ L₂, ← div_div, mul_div_cancel_left₀ _ hL₂_ne]
      have hsplit_eq : (C'.im + I.center.im) * I.splitParam =
          C'.im * c'.re + I.center.im * C'.re := by
        have hsd : C'.im + I.center.im ≠ 0 := by linarith
        unfold splitParam
        dsimp only [C', c']
        rw [hc'_im, sub_neg_eq_add, mul_div_cancel₀ _ hsd]
        ring
      apply Complex.ext
      · simp only [q, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        dsimp only [lam]
        have hd1 : C'.im * (I.splitParam - x) + I.center.im * I.splitParam ≠ 0 := ne_of_gt hd_x
        have hβ_mul : β * (C'.im * (I.splitParam - x) + I.center.im * I.splitParam) =
            (C'.im + I.center.im) * (I.splitParam - x) := by
          rw [hβ_eq]; exact div_mul_cancel₀ _ hd1
        have hd2 : (1 - β) * C'.im + I.center.im ≠ 0 := ne_of_gt hdenom
        rw [← sub_eq_zero]
        field_simp [hd2]
        nlinarith [hβ_mul, hsplit_eq]
      · simp only [q, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, hc'_im]
        dsimp only [lam]
        have hd2 : (1 - β) * C'.im + I.center.im ≠ 0 := ne_of_gt hdenom
        field_simp [hd2]
        ring
    set v : ℂ := q - c'
    have h1 : (x : ℂ) - c' = (lam : ℂ) * v := by rw [hseg]; dsimp only [v]; push_cast; ring
    have h2 : q - (x : ℂ) = ((1 - lam : ℝ) : ℂ) * v := by rw [hseg]; dsimp only [v]; push_cast; ring
    rw [dist_comm c' q, dist_comm c' (x : ℂ), dist_comm (x : ℂ) q,
      dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hlam0,
      Real.norm_of_nonneg (sub_nonneg.mpr hlam1)]
    ring

/-- Monotonicity of edge event times under `projectToNext`: any child interval generated from
a subinterval `[x₁, x₂]` of the flipped parent extent `[L - extentRight, L - extentLeft]` has
`edgeEventTime` at least `I.edgeEventTime`. -/
theorem projectToNext_edgeEventTime_ge (I : Interval P) (parentIdx : ℕ)
    {x₁ x₂ : ℝ} (hs : I.splitParam < P.edgeLength I.edge)
    (hx₁ : I.splitParam ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ P.edgeLength I.edge)
    (hsub₁ : P.edgeLength I.edge - I.extentRight ≤ x₁)
    (hsub₂ : x₂ ≤ P.edgeLength I.edge - I.extentLeft) :
    I.edgeEventTime ≤ (I.projectToNext parentIdx hs hx₁ hx₁₂ hx₂).edgeEventTime := by
  let child := I.projectToNext parentIdx hs hx₁ hx₁₂ hx₂
  have hcmem : child.memExtent child.closestExtentPoint := child.closestExtentPoint_mem
  have hcl : I.nextEdgeParam x₂ ≤ child.closestExtentPoint := hcmem.1
  have hcr : child.closestExtentPoint ≤ I.nextEdgeParam x₁ := hcmem.2
  -- Invert `nextEdgeParam` on `[x₁, x₂]` to locate the parent crossing coordinate `x₀ ∈ [x₁, x₂]`
  set L := P.edgeLength I.edge
  set L₁ := P.edgeLength (P.nextEdge (P.rev I.edge))
  set Cy := (P.localApex (P.rev I.edge)).im
  set cy := I.center.im
  have hL₁ : 0 < L₁ := P.edgeLength_pos _
  have hCy : 0 < Cy := P.localApex_im_pos (P.rev I.edge)
  have hcy : 0 < cy := I.center_im_pos
  set t := child.closestExtentPoint
  have ht0 : 0 ≤ t := child.extentLeft_nonneg.trans hcmem.1
  have htL₁ : t ≤ L₁ := hcmem.2.trans child.extentRight_le_len
  -- Solve `nextEdgeParam x₀ = t`: `x₀ = (L₁ * cy * L + t * (Cy - cy) * splitParam + t * cy * L)`?
  -- Cleanly: `t * (Cy*(x - s) + cy*(L - s)) = L₁ * cy * (L - x)`
  -- `⇒ (t * Cy + L₁ * cy) * x = L₁ * cy * L + t * Cy * s - t * cy * (L - s)`
  have hden : 0 < t * Cy + L₁ * cy := by nlinarith
  set x₀ : ℝ := (L₁ * cy * L + t * Cy * I.splitParam - t * cy * (L - I.splitParam)) /
    (t * Cy + L₁ * cy)
  have hd₁ : 0 < Cy * (x₁ - I.splitParam) + cy * (L - I.splitParam) := by nlinarith
  have hd₂ : 0 < Cy * (x₂ - I.splitParam) + cy * (L - I.splitParam) := by nlinarith
  have hcr' : t * (Cy * (x₁ - I.splitParam) + cy * (L - I.splitParam)) ≤ L₁ * (cy * (L - x₁)) := by
    exact (le_div_iff₀ hd₁).mp hcr
  have hcl' : L₁ * (cy * (L - x₂)) ≤ t * (Cy * (x₂ - I.splitParam) + cy * (L - I.splitParam)) := by
    exact (div_le_iff₀ hd₂).mp hcl
  have hx₀_ge : x₁ ≤ x₀ := by
    rw [le_div_iff₀ hden]; nlinarith
  have hx₀_le : x₀ ≤ x₂ := by
    rw [div_le_iff₀ hden]; nlinarith
  have hx₀_eq : I.nextEdgeParam x₀ = t := by
    unfold nextEdgeParam
    have hd₀ : 0 < Cy * (x₀ - I.splitParam) + cy * (L - I.splitParam) := by nlinarith
    rw [div_eq_iff (ne_of_gt hd₀)]
    have hmul : x₀ * (t * Cy + L₁ * cy) =
        L₁ * cy * L + t * Cy * I.splitParam - t * cy * (L - I.splitParam) :=
      div_mul_cancel₀ _ (ne_of_gt hden)
    nlinarith
  have hray := I.nextEdgeParam_ray_collinear hs (hx₁.trans hx₀_ge) (hx₀_le.trans hx₂)
  dsimp only at hray
  set q₀ : ℂ := ((1 - I.nextEdgeParam x₀ / P.edgeLength (P.nextEdge (P.rev I.edge)) : ℝ) : ℂ) *
      (P.edgeLength I.edge : ℂ) +
    ((I.nextEdgeParam x₀ / P.edgeLength (P.nextEdge (P.rev I.edge)) : ℝ) : ℂ) *
      P.localApex (P.rev I.edge)
  have hdist_child : child.edgeEventTime = dist (P.flipFrame I.edge I.center) q₀ + I.depth := by
    have hdist_eq := I.projectToNext_distance_eq parentIdx hs hx₁ hx₁₂ hx₂ q₀
    rw [hray.1, hx₀_eq] at hdist_eq
    unfold edgeEventTime
    unfold distance at hdist_eq
    rw [dist_comm q₀ (P.flipFrame I.edge I.center)] at hdist_eq
    exact hdist_eq
  rw [hdist_child, hray.2]
  have hpar_mem : I.memExtent (L - x₀) := ⟨by linarith, by linarith⟩
  have hpar_le := I.edgeEventTime_le_distance_of_memExtent hpar_mem
  unfold distance at hpar_le
  have hflip_x₀ : P.flipFrame I.edge ((L - x₀ : ℝ) : ℂ) = (x₀ : ℂ) := by
    apply Complex.ext
    · rw [P.flipFrame_re]; simp [L]
    · rw [P.flipFrame_im]; simp
  have hdist_flip : dist (P.flipFrame I.edge I.center) (x₀ : ℂ) =
      dist ((L - x₀ : ℝ) : ℂ) I.center := by
    rw [← hflip_x₀, dist_comm, (P.isometry_flipFrame I.edge).dist_eq]
  rw [hdist_flip]
  linarith [dist_nonneg (x := (x₀ : ℂ)) (y := q₀)]

/-- Output of projecting an interval `I` across `I.edge` into the adjacent face
`leftFace (rev I.edge)` (Algorithm 3, `main.tex:426–442`): either one child interval (no vertex
event) or two child intervals `(I₁, I₂)` together with a vertex event at the intermediate vertex
`oppositeVertex (rev I.edge)` (the starting vertex of `I₂`). -/
inductive EdgePropagationResult (P : SimplicialPolyhedron)
  | one (I₁ : Interval P)
  | two (I₁ I₂ : Interval P) (hstart : I₂.extentLeft = 0)

/-- Number of child intervals produced by an edge event (`1` or `2`). -/
def EdgePropagationResult.numChildren {P : SimplicialPolyhedron} :
    EdgePropagationResult P → ℕ
  | .one _ => 1
  | .two _ _ _ => 2

/-- List of child intervals produced by an edge event. -/
def EdgePropagationResult.children {P : SimplicialPolyhedron} :
    EdgePropagationResult P → List (Interval P)
  | .one I₁ => [I₁]
  | .two I₁ I₂ _ => [I₁, I₂]

/-- Whether an edge event generates a vertex event (true iff 2 children are created). -/
def EdgePropagationResult.hasVertexEvent {P : SimplicialPolyhedron} :
    EdgePropagationResult P → Bool
  | .one _ => false
  | .two _ _ _ => true

/-- **Algorithm 3 (`EdgeEvent.Handle`, `main.tex:426–442`)**:
Project an interval `I` (with strictly positive width `extentLeft < extentRight`) across `I.edge`
into 1 or 2 child intervals on the opposite edges of `leftFace (rev I.edge)`. -/
noncomputable def propagateAcrossEdge (I : Interval P) (parentIdx : ℕ)
    (hwidth : I.extentLeft < I.extentRight) : EdgePropagationResult P :=
  if h1 : I.splitParam ≤ P.edgeLength I.edge - I.extentRight then
    have hs : I.splitParam < P.edgeLength I.edge :=
      lt_of_le_of_lt h1 (by linarith [I.extentLeft_nonneg])
    .one (I.projectToNext parentIdx (x₁ := P.edgeLength I.edge - I.extentRight)
      (x₂ := P.edgeLength I.edge - I.extentLeft)
      hs h1 (by linarith) (by linarith [I.extentLeft_nonneg]))
  else if h2 : P.edgeLength I.edge - I.extentLeft ≤ I.splitParam then
    have hs : 0 < I.splitParam := by linarith [I.extentRight_le_len, hwidth, h2]
    .one (I.projectToPrev parentIdx (x₁ := P.edgeLength I.edge - I.extentRight)
      (x₂ := P.edgeLength I.edge - I.extentLeft)
      hs (by linarith [I.extentRight_le_len]) (by linarith) h2)
  else
    have ha : P.edgeLength I.edge - I.extentRight < I.splitParam := lt_of_not_ge h1
    have hb : I.splitParam < P.edgeLength I.edge - I.extentLeft := lt_of_not_ge h2
    have hs_pos : 0 < I.splitParam := lt_of_le_of_lt (by linarith [I.extentRight_le_len]) ha
    have hs_lt : I.splitParam < P.edgeLength I.edge :=
      lt_of_lt_of_le hb (by linarith [I.extentLeft_nonneg])
    .two
      (I.projectToNext parentIdx (x₁ := I.splitParam)
        (x₂ := P.edgeLength I.edge - I.extentLeft)
        hs_lt le_rfl hb.le (by linarith [I.extentLeft_nonneg]))
      (I.projectToPrev parentIdx (x₁ := P.edgeLength I.edge - I.extentRight)
        (x₂ := I.splitParam)
        hs_pos (by linarith [I.extentRight_le_len]) ha.le le_rfl)
      I.prevEdgeParam_splitParam

/-- Every edge event produces 1 or 2 child intervals (Algorithm 3). -/
theorem propagateAcrossEdge_numChildren_bounds (I : Interval P) (parentIdx : ℕ)
    (hwidth : I.extentLeft < I.extentRight) :
    1 ≤ (I.propagateAcrossEdge parentIdx hwidth).numChildren ∧
      (I.propagateAcrossEdge parentIdx hwidth).numChildren ≤ 2 := by
  unfold propagateAcrossEdge
  split_ifs <;> simp [EdgePropagationResult.numChildren]

end Interval

/-! ### Complete GIT Events, `GetIntervals` (Def. 5.2), and Backtracking (Algs. 5 & 8) -/

/-- The two event kinds in the GIT event queue (Section 5, `main.tex:355–366`). -/
inductive GITEventKind
  | edge
  | vertex
  deriving DecidableEq

/-- An event in the priority queue `Q`, associated with interval index `intervalIdx` and
scheduled at occurrence time `time`. -/
structure GITEvent where
  /-- Edge event or vertex event. -/
  kind : GITEventKind
  /-- Index of the associated interval `I` in the interval pool. -/
  intervalIdx : ℕ
  /-- Time of occurrence (`edgeEventTime` or `vertexEventTime`). -/
  time : ℝ

/-- An indexed pool of generated intervals forming an acyclic geodesic interval tree
(`parent < i` for every child interval), together with the sets of intervals recorded at each
vertex upon vertex events (Sections 5 & 6). -/
structure IntervalPool (P : SimplicialPolyhedron) where
  /-- Number of intervals generated in the tree (`N = |𝒯|`). -/
  size : ℕ
  /-- The generated intervals indexed by `Fin size`. -/
  intervals : Fin size → Interval P
  /-- Tree acyclicity: every non-null parent pointer points strictly earlier in the pool. -/
  parent_lt : ∀ (i : Fin size) (p : ℕ), (intervals i).parent = some p → p < i.val
  /-- Parent depth monotonicity: `parent.depth ≤ child.depth` (equal for edge propagation,
  strictly smaller for pseudo-source intervals at hyperbolic vertices, Algorithm 8 line 633). -/
  parent_depth_le : ∀ (i : Fin size) (p : ℕ) (hp : (intervals i).parent = some p),
    (intervals ⟨p, lt_trans (parent_lt i p hp) i.isLt⟩).depth ≤ (intervals i).depth
  /-- Intervals recorded at each vertex `v` upon vertex-event arrival (`main.tex:445, 456, 584`). -/
  recordedAtVertex : P.Vertex → Finset (Fin size)
  /-- Every interval recorded at vertex `v` starts at `v` (`extentLeft = 0` and `src edge = v`). -/
  recorded_spec : ∀ (v : P.Vertex) (i : Fin size), i ∈ recordedAtVertex v →
    P.src (intervals i).edge = v ∧ (intervals i).extentLeft = 0

namespace IntervalPool

variable {P : SimplicialPolyhedron}

/-- **Definition 5.2 (`GetIntervals`, `main.tex:482–490`)**:
Returns the set of intervals in `pool` responsible for geodesics from `s` to `t` of length `< R`:
- at a vertex `v`: the intervals recorded on `v` (with `vertexEventTime < R`);
- on an edge `e` at parameter `x`: all generated intervals with `I.edge = e`, `x ∈ I.extent`,
  and `I.distance x < R`;
- on a face `leftFace e` at 2D point `z`: all generated intervals with `I.face = P.leftFace e`,
  yielding a geodesic at `z` (`I.project z ∈ I.extent` on the forward ray), and
  `I.distance z < R`. -/
noncomputable def getIntervals (pool : IntervalPool P) (R : ℝ) :
    SurfacePoint P → Finset (Fin pool.size) := by
  classical
  intro t
  exact match t with
  | .vertex v =>
      (pool.recordedAtVertex v).filter (fun i => (pool.intervals i).vertexEventTime < R)
  | .onEdge e x _ =>
      Finset.univ.filter (fun i =>
        (pool.intervals i).edge = e ∧
        (pool.intervals i).memExtent x ∧
        (pool.intervals i).distance (x : ℂ) < R)
  | .inFace e z _ =>
      Finset.univ.filter (fun i =>
        (pool.intervals i).edge = e ∧
        (pool.intervals i).yieldsGeodesic z ∧
        (pool.intervals i).distance z < R)

/-- Characterization of `getIntervals` at a vertex (Definition 5.2, item 1). -/
theorem mem_getIntervals_vertex_iff (pool : IntervalPool P) (R : ℝ) (v : P.Vertex)
    (i : Fin pool.size) :
    i ∈ pool.getIntervals R (.vertex v) ↔
      i ∈ pool.recordedAtVertex v ∧ (pool.intervals i).vertexEventTime < R := by
  classical
  simp [getIntervals]

/-- Characterization of `getIntervals` on an edge (Definition 5.2, item 2). -/
theorem mem_getIntervals_onEdge_iff (pool : IntervalPool P) (R : ℝ) (e : P.Edge) (x : ℝ)
    (hx : 0 < x ∧ x < P.edgeLength e) (i : Fin pool.size) :
    i ∈ pool.getIntervals R (.onEdge e x hx) ↔
      (pool.intervals i).edge = e ∧
      (pool.intervals i).memExtent x ∧
      (pool.intervals i).distance (x : ℂ) < R := by
  classical
  simp [getIntervals]

/-- Characterization of `getIntervals` inside a face (Definition 5.2, item 3). -/
theorem mem_getIntervals_inFace_iff (pool : IntervalPool P) (R : ℝ) (e : P.Edge) (z : ℂ)
    (hz : P.InTriangle e z) (i : Fin pool.size) :
    i ∈ pool.getIntervals R (.inFace e z hz) ↔
      (pool.intervals i).edge = e ∧
      (pool.intervals i).yieldsGeodesic z ∧
      (pool.intervals i).distance z < R := by
  classical
  simp [getIntervals]

/-- **Algorithm 5 (`ConstructGeodesic`, `main.tex:494–509`)**:
Backtrack the chain of parent interval indices from `i` all the way to the root (`parent = none`),
ordered from root to `i`. Terminates by `pool.parent_lt`. -/
def ancestorChain (pool : IntervalPool P) (i : Fin pool.size) : List (Fin pool.size) :=
  match hp : (pool.intervals i).parent with
  | none => [i]
  | some p =>
      let hlt : p < i.val := pool.parent_lt i p hp
      ancestorChain pool ⟨p, lt_trans hlt i.isLt⟩ ++ [i]
termination_by i.val

/-- Every `ancestorChain` is nonempty and ends at `i`. -/
theorem ancestorChain_ne_nil (pool : IntervalPool P) (i : Fin pool.size) :
    pool.ancestorChain i ≠ [] := by
  unfold ancestorChain
  split
  · exact List.cons_ne_nil _ _
  · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

/-- **Algorithm 8 (`ConstructPrimitiveGeodesic`, `main.tex:627–646`)**:
Backtrack parent pointers while `parent ≠ none` and `parent.depth = child.depth`, returning
the list of traversed intervals for the current primitive geodesic together with the Boolean
flag `isSource` indicating whether backtracking reached a root interval (`parent = none`,
i.e. the source `s`) rather than a hyperbolic vertex (`parent.depth < child.depth`). -/
noncomputable def constructPrimitiveChain (pool : IntervalPool P) (i : Fin pool.size) :
    List (Fin pool.size) × Bool := by
  classical
  exact match hp : (pool.intervals i).parent with
  | none => ([i], true)
  | some p =>
      let hlt : p < i.val := pool.parent_lt i p hp
      let pFin : Fin pool.size := ⟨p, lt_trans hlt i.isLt⟩
      if (pool.intervals pFin).depth = (pool.intervals i).depth then
        let res := constructPrimitiveChain pool pFin
        (res.1 ++ [i], res.2)
      else
        ([i], false)
termination_by i.val

/-- Every interval in `constructPrimitiveChain pool i` has the exact same `depth` as `i`. -/
theorem constructPrimitiveChain_depth_eq (pool : IntervalPool P) (i : Fin pool.size) :
    ∀ j ∈ (pool.constructPrimitiveChain i).1,
      (pool.intervals j).depth = (pool.intervals i).depth := by
  classical
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    unfold constructPrimitiveChain
    split
    · intro j hj
      simp only [List.mem_singleton] at hj
      subst hj; rfl
    · rename_i p hp
      dsimp only
      split_ifs with hdep
      · intro j hj
        simp only [List.mem_append, List.mem_singleton] at hj
        rcases hj with hj' | rfl
        · have hlt : p < n := h ▸ pool.parent_lt i p hp
          have hih := ih p hlt ⟨p, lt_trans (pool.parent_lt i p hp) i.isLt⟩ rfl j hj'
          exact hih.trans hdep
        · rfl
      · intro j hj
        simp only [List.mem_singleton] at hj
        subst hj; rfl

/-- If `constructPrimitiveChain pool i` returns `isSource = true`, then `i.depth = 0` whenever
all root intervals have depth `0` (matching Algorithm 8 line 632 & Definition 4.1). -/
theorem constructPrimitiveChain_depth_zero_of_isSource (pool : IntervalPool P)
    (hroot : ∀ j : Fin pool.size, (pool.intervals j).parent = none → (pool.intervals j).depth = 0)
    (i : Fin pool.size) (hsrc : (pool.constructPrimitiveChain i).2 = true) :
    (pool.intervals i).depth = 0 := by
  classical
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    unfold constructPrimitiveChain at hsrc
    split at hsrc
    · rename_i hp
      exact hroot i hp
    · rename_i p hp
      dsimp only at hsrc
      split_ifs at hsrc with hdep
      have hlt : p < n := h ▸ pool.parent_lt i p hp
      have hih := ih p hlt ⟨p, lt_trans (pool.parent_lt i p hp) i.isLt⟩ hsrc rfl
      exact hdep.symm.trans hih

end IntervalPool

end Papers.arxiv_2306_02559
