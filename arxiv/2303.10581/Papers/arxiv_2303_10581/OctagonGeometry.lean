module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Carrasco, Héctor Ferrada, Cristóbal
   A. Navarro, Nancy Hitschfeld, "An Evaluation of GPU Filters for Accelerating the 2D Convex
   Hull", arXiv:2303.10581, https://arxiv.org/abs/2303.10581. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_10581/README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2303_10581.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Octagon Geometry and Convex Hull Preservation (`arXiv:2303.10581`, Section 3.1–3.3)

Geometric correctness of the eight-vertex bounding-box Manhattan octagon filter from Sections 3.1–
3.3 of Carrasco, Ferrada, Navarro, and Hitschfeld (*"An Evaluation of GPU Filters for Accelerating
the 2D Convex Hull"*, `arXiv:2303.10581`, `main.tex:240–270`).

## Main results

* `Papers.arxiv_2303_10581.IsManhattanOctagon.octScore_max` and
  `isManhattanOctagon_iff_octScore_max`: equivalence between minimizing Manhattan distance to the
  four bounding-box corners and maximizing the four diagonal linear functionals `±x ± y`.
* `Papers.arxiv_2303_10581.IsManhattanOctagon.cross2D_edge_nonneg`: for every point set `S` and
  any tie-breaking choice of the eight octagon vertices, `(right, c₁, top, c₂, left, c₃, down, c₄)`
  forms a weakly convex counterclockwise octagon.
* `Papers.arxiv_2303_10581.IsManhattanOctagon.mem_convexHull_iff_inOctagonHalfPlanes`: exact
  half-plane characterization of membership in the closed octagon for every point in the bounding
  box (covering both non-degenerate and collinear/degenerate configurations).
* `Papers.arxiv_2303_10581.IsManhattanOctagon.strictlyInOctagon_subset_interior_convexHull`,
  `not_mem_frontier_convexHull_of_strictlyInOctagon`,
  `not_mem_extremePoints_convexHull_of_discarded`: every point discarded by the octagon filter is
  guaranteed not to be an extreme point of `convexHull ℝ S` (and strictly interior points do not
  belong to `frontier (convexHull ℝ S)`).
* `Papers.arxiv_2303_10581.IsManhattanOctagon.convexHull_candidates_eq` and
  `convexHull_strictCandidates_eq`: retaining the candidate points preserves `convexHull ℝ S` and
  `(convexHull ℝ S).extremePoints ℝ` unconditionally.

## References

* R. Carrasco, H. Ferrada, C. A. Navarro, N. Hitschfeld, *"An Evaluation of GPU Filters for
  Accelerating the 2D Convex Hull"*, `arXiv:2303.10581`, 2023.
-/

public section

namespace Papers.arxiv_2303_10581

/-! ### Manhattan Distance to Bounding-Box Corners as Linear Functionals -/

/-- For any point inside `boundingBoxOf oct`, Manhattan distance to the top-right corner equals
`(xMax + yMax) - (p 0 + p 1)`. -/
theorem manhattanDist_topRightCorner_of_mem_boundingBox
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ boundingBoxOf oct) :
    manhattanDist p (topRightCorner oct) = (oct 0 0 + oct 2 1) - (p 0 + p 1) := by
  rw [mem_boundingBoxOf_iff] at hp
  rw [manhattanDist_eq_abs_add_abs, topRightCorner_zero, topRightCorner_one,
    abs_of_nonpos (by linarith : p 0 - oct 0 0 ≤ 0),
    abs_of_nonpos (by linarith : p 1 - oct 2 1 ≤ 0)]
  ring

/-- For any point inside `boundingBoxOf oct`, Manhattan distance to the top-left corner equals
`(yMax - xMin) - (-p 0 + p 1)`. -/
theorem manhattanDist_topLeftCorner_of_mem_boundingBox
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ boundingBoxOf oct) :
    manhattanDist p (topLeftCorner oct) = (oct 2 1 - oct 4 0) - (-p 0 + p 1) := by
  rw [mem_boundingBoxOf_iff] at hp
  rw [manhattanDist_eq_abs_add_abs, topLeftCorner_zero, topLeftCorner_one,
    abs_of_nonneg (by linarith : 0 ≤ p 0 - oct 4 0),
    abs_of_nonpos (by linarith : p 1 - oct 2 1 ≤ 0)]
  ring

/-- For any point inside `boundingBoxOf oct`, Manhattan distance to the bottom-left corner equals
`(-xMin - yMin) - (-p 0 - p 1)`. -/
theorem manhattanDist_bottomLeftCorner_of_mem_boundingBox
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ boundingBoxOf oct) :
    manhattanDist p (bottomLeftCorner oct) = (-oct 4 0 - oct 6 1) - (-p 0 - p 1) := by
  rw [mem_boundingBoxOf_iff] at hp
  rw [manhattanDist_eq_abs_add_abs, bottomLeftCorner_zero, bottomLeftCorner_one,
    abs_of_nonneg (by linarith : 0 ≤ p 0 - oct 4 0),
    abs_of_nonneg (by linarith : 0 ≤ p 1 - oct 6 1)]
  ring

/-- For any point inside `boundingBoxOf oct`, Manhattan distance to the bottom-right corner equals
`(xMax - yMin) - (p 0 - p 1)`. -/
theorem manhattanDist_bottomRightCorner_of_mem_boundingBox
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ boundingBoxOf oct) :
    manhattanDist p (bottomRightCorner oct) = (oct 0 0 - oct 6 1) - (p 0 - p 1) := by
  rw [mem_boundingBoxOf_iff] at hp
  rw [manhattanDist_eq_abs_add_abs, bottomRightCorner_zero, bottomRightCorner_one,
    abs_of_nonpos (by linarith : p 0 - oct 0 0 ≤ 0),
    abs_of_nonneg (by linarith : 0 ≤ p 1 - oct 6 1)]
  ring

/-- Every vertex `oct k` of a Manhattan octagon maximizes the `k`-th supporting linear functional
`octScore k` over `S` (Section 3.1). -/
theorem IsManhattanOctagon.octScore_max {S : Set (EuclideanSpace ℝ (Fin 2))}
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} (h : IsManhattanOctagon S oct)
    (k : Fin 8) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) :
    octScore k p ≤ octScore k (oct k) := by
  have hpbox := h.mem_boundingBoxOf hp
  match k with
  | 0 => rw [octScore_zero, octScore_zero]; exact h.right_max p hp
  | 1 =>
    rw [octScore_one, octScore_one]
    have h1 := h.c1_min p hp
    rw [manhattanDist_topRightCorner_of_mem_boundingBox (h.mem_boundingBoxOf (h.vertices_mem 1)),
      manhattanDist_topRightCorner_of_mem_boundingBox hpbox] at h1
    linarith
  | 2 => rw [octScore_two, octScore_two]; exact h.top_max p hp
  | 3 =>
    rw [octScore_three, octScore_three]
    have h2 := h.c2_min p hp
    rw [manhattanDist_topLeftCorner_of_mem_boundingBox (h.mem_boundingBoxOf (h.vertices_mem 3)),
      manhattanDist_topLeftCorner_of_mem_boundingBox hpbox] at h2
    linarith
  | 4 => rw [octScore_four, octScore_four]; linarith [h.left_min p hp]
  | 5 =>
    rw [octScore_five, octScore_five]
    have h3 := h.c3_min p hp
    rw [manhattanDist_bottomLeftCorner_of_mem_boundingBox (h.mem_boundingBoxOf (h.vertices_mem 5)),
      manhattanDist_bottomLeftCorner_of_mem_boundingBox hpbox] at h3
    linarith
  | 6 => rw [octScore_six, octScore_six]; linarith [h.down_min p hp]
  | 7 =>
    rw [octScore_seven, octScore_seven]
    have h4 := h.c4_min p hp
    rw [manhattanDist_bottomRightCorner_of_mem_boundingBox (h.mem_boundingBoxOf (h.vertices_mem 7)),
      manhattanDist_bottomRightCorner_of_mem_boundingBox hpbox] at h4
    linarith

/-- Characterization of `IsManhattanOctagon` via the eight supporting linear functionals
`octScore k`. -/
theorem isManhattanOctagon_iff_octScore_max {S : Set (EuclideanSpace ℝ (Fin 2))}
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} :
    IsManhattanOctagon S oct ↔
      (∀ k : Fin 8, oct k ∈ S) ∧ (∀ k : Fin 8, ∀ p ∈ S, octScore k p ≤ octScore k (oct k)) := by
  constructor
  · intro h
    exact ⟨h.vertices_mem, fun k _ hp ↦ h.octScore_max k hp⟩
  · rintro ⟨hmem, hmax⟩
    have hright : ∀ p ∈ S, p 0 ≤ oct 0 0 := fun p hp ↦ by simpa using hmax 0 p hp
    have htop : ∀ p ∈ S, p 1 ≤ oct 2 1 := fun p hp ↦ by simpa using hmax 2 p hp
    have hleft : ∀ p ∈ S, oct 4 0 ≤ p 0 := fun p hp ↦ by
      have := hmax 4 p hp; simp only [octScore_four] at this; linarith
    have hdown : ∀ p ∈ S, oct 6 1 ≤ p 1 := fun p hp ↦ by
      have := hmax 6 p hp; simp only [octScore_six] at this; linarith
    have hbox : ∀ p ∈ S, p ∈ boundingBoxOf oct := fun p hp ↦
      (mem_boundingBoxOf_iff oct p).mpr ⟨hleft p hp, hright p hp, hdown p hp, htop p hp⟩
    refine ⟨hmem, hright, htop, hleft, hdown, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [manhattanDist_topRightCorner_of_mem_boundingBox (hbox _ (hmem 1)),
        manhattanDist_topRightCorner_of_mem_boundingBox (hbox p hp)]
      have := hmax 1 p hp; simp only [octScore_one] at this; linarith
    · intro p hp
      rw [manhattanDist_topLeftCorner_of_mem_boundingBox (hbox _ (hmem 3)),
        manhattanDist_topLeftCorner_of_mem_boundingBox (hbox p hp)]
      have := hmax 3 p hp; simp only [octScore_three] at this; linarith
    · intro p hp
      rw [manhattanDist_bottomLeftCorner_of_mem_boundingBox (hbox _ (hmem 5)),
        manhattanDist_bottomLeftCorner_of_mem_boundingBox (hbox p hp)]
      have := hmax 5 p hp; simp only [octScore_five] at this; linarith
    · intro p hp
      rw [manhattanDist_bottomRightCorner_of_mem_boundingBox (hbox _ (hmem 7)),
        manhattanDist_bottomRightCorner_of_mem_boundingBox (hbox p hp)]
      have := hmax 7 p hp; simp only [octScore_seven] at this; linarith

/-! ### Convex Counterclockwise Orientation of the Eight-Vertex Octagon -/

private def rot270 (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint (p 1) (-p 0)

private theorem rot270_zero (p : EuclideanSpace ℝ (Fin 2)) : rot270 p 0 = p 1 := by
  simp [rot270]

private theorem rot270_one (p : EuclideanSpace ℝ (Fin 2)) : rot270 p 1 = -p 0 := by
  simp [rot270]

private theorem cross2D_rot270 (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2D (rot270 u) (rot270 v) = cross2D u v := by
  simp only [cross2D_eq_det, rot270_zero, rot270_one]
  ring

private theorem rot270_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    rot270 (u - v) = rot270 u - rot270 v := by
  apply point_ext
  · simp only [rot270_zero, PiLp.sub_apply]
  · simp only [rot270_one, PiLp.sub_apply]; ring

private theorem octScore_rot270 (k : Fin 8) (p : EuclideanSpace ℝ (Fin 2)) :
    octScore k (rot270 p) = octScore (k + 2) p := by
  match k with
  | 0 => simp [rot270_zero]
  | 1 => simp [rot270_zero, rot270_one]; ring
  | 2 => simp [rot270_one]
  | 3 => simp [rot270_zero, rot270_one]; ring
  | 4 => simp [rot270_zero]
  | 5 => simp [rot270_zero, rot270_one]; ring
  | 6 => simp [rot270_one]
  | 7 => simp [rot270_zero, rot270_one]; ring

private theorem isManhattanOctagon_rot270 {S : Set (EuclideanSpace ℝ (Fin 2))}
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} (h : IsManhattanOctagon S oct) :
    IsManhattanOctagon (rot270 '' S) ⟨fun k ↦ rot270 (oct (k + 2))⟩ := by
  rw [isManhattanOctagon_iff_octScore_max]
  refine ⟨fun k ↦ ⟨oct (k + 2), h.vertices_mem (k + 2), rfl⟩, ?_⟩
  rintro k _ ⟨p, hp, rfl⟩
  change octScore k (rot270 p) ≤ octScore k (rot270 (oct (k + 2)))
  rw [octScore_rot270, octScore_rot270]
  exact h.octScore_max (k + 2) hp

private theorem cross_nonneg_of_ab {a b α β c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hc : c = a * β + b * α - a * b) (hor : a ≤ α ∨ b ≤ β) : 0 ≤ c := by
  rcases hor with h | h <;> nlinarith

private theorem cross2D_edge_zero_nonneg {S : Set (EuclideanSpace ℝ (Fin 2))}
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} (h : IsManhattanOctagon S oct) (j : Fin 8) :
    0 ≤ cross2D (oct 1 - oct 0) (oct j - oct 0) := by
  have hm := fun k l ↦ h.octScore_max k (h.vertices_mem l)
  set a := oct 0 0 - oct 1 0
  set b := (oct 1 0 + oct 1 1) - (oct 0 0 + oct 0 1)
  set α := oct 0 0 - oct j 0
  set β := (oct 1 0 + oct 1 1) - (oct j 0 + oct j 1)
  have ha : 0 ≤ a := by have := hm 0 1; simp only [octScore_zero] at this; linarith
  have hb : 0 ≤ b := by have := hm 1 0; simp only [octScore_one] at this; linarith
  have hα : 0 ≤ α := by have := hm 0 j; simp only [octScore_zero] at this; linarith
  have hβ : 0 ≤ β := by have := hm 1 j; simp only [octScore_one] at this; linarith
  have hc : cross2D (oct 1 - oct 0) (oct j - oct 0) = a * β + b * α - a * b := by
    simp only [cross2D_eq_det, PiLp.sub_apply, a, b, α, β]
    ring
  refine cross_nonneg_of_ab ha hb hα hβ hc ?_
  dsimp only [a, b, α, β]
  match j with
  | 0 => right; linarith
  | 1 => left; linarith
  | 2 =>
    left
    have h21 := hm 2 1; have h12 := hm 1 2
    simp only [octScore_two, octScore_one] at h21 h12; linarith
  | 3 =>
    left
    have h31 := hm 3 1; have h13 := hm 1 3
    simp only [octScore_three, octScore_one] at h31 h13; linarith
  | 4 =>
    left
    have h41 := hm 4 1; simp only [octScore_four] at h41; linarith
  | 5 =>
    right
    have h50 := hm 5 0; simp only [octScore_five] at h50; linarith
  | 6 =>
    right
    have h60 := hm 6 0; have h06 := hm 0 6
    simp only [octScore_six, octScore_zero] at h60 h06; linarith
  | 7 =>
    right
    have h70 := hm 7 0; have h07 := hm 0 7
    simp only [octScore_seven, octScore_zero] at h70 h07; linarith

private theorem cross2D_edge_one_nonneg {S : Set (EuclideanSpace ℝ (Fin 2))}
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} (h : IsManhattanOctagon S oct) (j : Fin 8) :
    0 ≤ cross2D (oct 2 - oct 1) (oct j - oct 1) := by
  have hm := fun k l ↦ h.octScore_max k (h.vertices_mem l)
  set a := oct 2 1 - oct 1 1
  set b := (oct 1 0 + oct 1 1) - (oct 2 0 + oct 2 1)
  set α := oct 2 1 - oct j 1
  set β := (oct 1 0 + oct 1 1) - (oct j 0 + oct j 1)
  have ha : 0 ≤ a := by have := hm 2 1; simp only [octScore_two] at this; linarith
  have hb : 0 ≤ b := by have := hm 1 2; simp only [octScore_one] at this; linarith
  have hα : 0 ≤ α := by have := hm 2 j; simp only [octScore_two] at this; linarith
  have hβ : 0 ≤ β := by have := hm 1 j; simp only [octScore_one] at this; linarith
  have hc : cross2D (oct 2 - oct 1) (oct j - oct 1) = a * β + b * α - a * b := by
    simp only [cross2D_eq_det, PiLp.sub_apply, a, b, α, β]
    ring
  refine cross_nonneg_of_ab ha hb hα hβ hc ?_
  dsimp only [a, b, α, β]
  match j with
  | 0 =>
    left
    have h01 := hm 0 1; have h10 := hm 1 0
    simp only [octScore_zero, octScore_one] at h01 h10; linarith
  | 1 => left; linarith
  | 2 => right; linarith
  | 3 =>
    right
    have h32 := hm 3 2; have h23 := hm 2 3
    simp only [octScore_three, octScore_two] at h32 h23; linarith
  | 4 =>
    right
    have h42 := hm 4 2; have h24 := hm 2 4
    simp only [octScore_four, octScore_two] at h42 h24; linarith
  | 5 =>
    right
    have h52 := hm 5 2; simp only [octScore_five] at h52; linarith
  | 6 =>
    left
    have h61 := hm 6 1; simp only [octScore_six] at h61; linarith
  | 7 =>
    left
    have h71 := hm 7 1; have h17 := hm 1 7
    simp only [octScore_seven, octScore_one] at h71 h17; linarith

private theorem cross2D_edge_shift_two {S : Set (EuclideanSpace ℝ (Fin 2))}
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} (h : IsManhattanOctagon S oct)
    {k : Fin 8}
    (hk : ∀ {T : Set (EuclideanSpace ℝ (Fin 2))} {P : Polygon (EuclideanSpace ℝ (Fin 2)) 8},
      IsManhattanOctagon T P → ∀ m : Fin 8, 0 ≤ cross2D (P (k + 1) - P k) (P m - P k))
    (j : Fin 8) :
    0 ≤ cross2D (oct (k + 2 + 1) - oct (k + 2)) (oct j - oct (k + 2)) := by
  have h1 := hk (isManhattanOctagon_rot270 h) (j - 2)
  change 0 ≤ cross2D (rot270 (oct (k + 1 + 2)) - rot270 (oct (k + 2)))
    (rot270 (oct (j - 2 + 2)) - rot270 (oct (k + 2))) at h1
  rw [← rot270_sub, ← rot270_sub, cross2D_rot270, sub_add_cancel] at h1
  have hk1 : k + 1 + 2 = k + 2 + 1 := add_right_comm k 1 2
  rwa [hk1] at h1

/-- **Counterclockwise Convexity of the Eight-Vertex Octagon**: for any `IsManhattanOctagon S oct`
(regardless of tie-breaking or degeneracy), every vertex `oct j` lies on the left (nonnegative
cross-product) side of every directed edge `oct k → oct (k + 1)`. -/
theorem IsManhattanOctagon.cross2D_edge_nonneg {S : Set (EuclideanSpace ℝ (Fin 2))}
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} (h : IsManhattanOctagon S oct) (k j : Fin 8) :
    0 ≤ cross2D (oct (k + 1) - oct k) (oct j - oct k) := by
  have h2 : ∀ {T : Set (EuclideanSpace ℝ (Fin 2))} {P : Polygon (EuclideanSpace ℝ (Fin 2)) 8},
      IsManhattanOctagon T P → ∀ m : Fin 8, 0 ≤ cross2D (P 3 - P 2) (P m - P 2) :=
    fun hP m ↦ cross2D_edge_shift_two hP (k := 0) (fun h' ↦ cross2D_edge_zero_nonneg h') m
  have h3 : ∀ {T : Set (EuclideanSpace ℝ (Fin 2))} {P : Polygon (EuclideanSpace ℝ (Fin 2)) 8},
      IsManhattanOctagon T P → ∀ m : Fin 8, 0 ≤ cross2D (P 4 - P 3) (P m - P 3) :=
    fun hP m ↦ cross2D_edge_shift_two hP (k := 1) (fun h' ↦ cross2D_edge_one_nonneg h') m
  have h4 : ∀ {T : Set (EuclideanSpace ℝ (Fin 2))} {P : Polygon (EuclideanSpace ℝ (Fin 2)) 8},
      IsManhattanOctagon T P → ∀ m : Fin 8, 0 ≤ cross2D (P 5 - P 4) (P m - P 4) :=
    fun hP m ↦ cross2D_edge_shift_two hP (k := 2) h2 m
  have h5 : ∀ {T : Set (EuclideanSpace ℝ (Fin 2))} {P : Polygon (EuclideanSpace ℝ (Fin 2)) 8},
      IsManhattanOctagon T P → ∀ m : Fin 8, 0 ≤ cross2D (P 6 - P 5) (P m - P 5) :=
    fun hP m ↦ cross2D_edge_shift_two hP (k := 3) h3 m
  have h6 : ∀ {T : Set (EuclideanSpace ℝ (Fin 2))} {P : Polygon (EuclideanSpace ℝ (Fin 2)) 8},
      IsManhattanOctagon T P → ∀ m : Fin 8, 0 ≤ cross2D (P 7 - P 6) (P m - P 6) :=
    fun hP m ↦ cross2D_edge_shift_two hP (k := 4) h4 m
  have h7 : ∀ {T : Set (EuclideanSpace ℝ (Fin 2))} {P : Polygon (EuclideanSpace ℝ (Fin 2)) 8},
      IsManhattanOctagon T P → ∀ m : Fin 8, 0 ≤ cross2D (P 0 - P 7) (P m - P 7) :=
    fun hP m ↦ cross2D_edge_shift_two hP (k := 5) h5 m
  match k with
  | 0 => exact cross2D_edge_zero_nonneg h j
  | 1 => exact cross2D_edge_one_nonneg h j
  | 2 => exact h2 h j
  | 3 => exact h3 h j
  | 4 => exact h4 h j
  | 5 => exact h5 h j
  | 6 => exact h6 h j
  | 7 => exact h7 h j

/-! ### Exact Half-Plane Characterization of the Closed Octagon -/

/-- The closed half-plane intersection `inOctagonHalfPlanes oct` is convex. -/
theorem convex_inOctagonHalfPlanes (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) :
    Convex ℝ {p | inOctagonHalfPlanes oct p} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq, inOctagonHalfPlanes_iff] at hp hq ⊢
  intro k
  have hsub : a • p + b • q - oct k = a • (p - oct k) + b • (q - oct k) := by
    apply point_ext
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc a * p 0 + b * q 0 - oct k 0
          = a * p 0 + b * q 0 - (a + b) * oct k 0 := by rw [hab, one_mul]
        _ = a * (p 0 - oct k 0) + b * (q 0 - oct k 0) := by ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc a * p 1 + b * q 1 - oct k 1
          = a * p 1 + b * q 1 - (a + b) * oct k 1 := by rw [hab, one_mul]
        _ = a * (p 1 - oct k 1) + b * (q 1 - oct k 1) := by ring
  rw [hsub, cross2D_add_right, cross2D_smul_right, cross2D_smul_right]
  exact add_nonneg (mul_nonneg ha (hp k)) (mul_nonneg hb (hq k))

private theorem exists_sign_change_fin8 {s : Fin 8 → ℝ} (hsum : ∑ k : Fin 8, s k = 0)
    (hne : ∃ k : Fin 8, s k ≠ 0) : ∃ k : Fin 8, 0 ≤ s k ∧ s (k + 1) < 0 := by
  by_contra hno
  push Not at hno
  by_cases hpos : ∃ k : Fin 8, 0 ≤ s k
  · obtain ⟨k₀, hk₀⟩ := hpos
    have hstep : ∀ n : ℕ, 0 ≤ s (k₀ + Fin.ofNat 8 n) := by
      intro n
      induction n with
      | zero => simpa using hk₀
      | succ m ih =>
        have hcast : k₀ + Fin.ofNat 8 (m + 1) = (k₀ + Fin.ofNat 8 m) + 1 := by
          ext; simp [Fin.val_add]; omega
        rw [hcast]
        exact hno _ ih
    have hall : ∀ k : Fin 8, 0 ≤ s k := by
      intro k
      have hk : k₀ + Fin.ofNat 8 (k - k₀).val = k := by
        ext; simp [Fin.val_add, Fin.val_sub]; omega
      rw [← hk]
      exact hstep (k - k₀).val
    obtain ⟨k, hsk⟩ := hne
    have hgt : 0 < s k := lt_of_le_of_ne (hall k) hsk.symm
    have hsum_pos : 0 < ∑ i : Fin 8, s i :=
      Finset.sum_pos' (fun i _ ↦ hall i) ⟨k, Finset.mem_univ k, hgt⟩
    linarith
  · push Not at hpos
    have hsum_neg : ∑ i : Fin 8, s i < 0 :=
      Finset.sum_neg (fun i _ ↦ hpos i) Finset.univ_nonempty
    linarith

private theorem sum_apply_coord {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c :=
  map_sum (EuclideanSpace.proj c) f s

private theorem cross2D_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    ∑ i ∈ s, cross2D (f i) v = cross2D (∑ i ∈ s, f i) v := by
  rw [cross2D_eq_det, sum_apply_coord, sum_apply_coord]
  simp only [cross2D_eq_det, Finset.sum_sub_distrib, ← Finset.sum_mul]

private theorem mem_convexHull_of_noncollinear {S : Set (EuclideanSpace ℝ (Fin 2))}
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} (h : IsManhattanOctagon S oct)
    (hnc : ∃ a b c : Fin 8, cross2D (oct b - oct a) (oct c - oct a) ≠ 0)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : inOctagonHalfPlanes oct p) :
    p ∈ convexHull ℝ (Set.range oct.vertices) := by
  have hp' := inOctagonHalfPlanes_iff oct p |>.mp hp
  let q : EuclideanSpace ℝ (Fin 2) := (Finset.univ : Finset (Fin 8)).centerMass (fun _ ↦ (1 : ℝ))
    oct.vertices
  have hq_mem : q ∈ convexHull ℝ (Set.range oct.vertices) :=
    Finset.centerMass_mem_convexHull (t := Finset.univ)
      (fun _ _ ↦ by norm_num) (by norm_num) (fun i _ ↦ ⟨i, rfl⟩)
  have hq_eq : q = ((8 : ℝ)⁻¹) • ∑ i : Fin 8, oct i := by
    simp only [q, Finset.centerMass, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, one_smul]
    norm_num
  have hq_edge_pos : ∀ k : Fin 8, oct (k + 1) ≠ oct k →
      0 < cross2D (oct (k + 1) - oct k) (q - oct k) := by
    intro k hne
    have hsum_cross : cross2D (oct (k + 1) - oct k) (q - oct k) =
        (8 : ℝ)⁻¹ * ∑ j : Fin 8, cross2D (oct (k + 1) - oct k) (oct j - oct k) := by
      have hsub : q - oct k = ((8 : ℝ)⁻¹) • ∑ j : Fin 8, (oct j - oct k) := by
        apply point_ext
        · simp only [hq_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            sum_apply_coord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        · simp only [hq_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            sum_apply_coord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
      rw [hsub, cross2D_smul_right, ← cross2DRightLin_apply, map_sum]
      simp_rw [cross2DRightLin_apply]
    rw [hsum_cross]
    refine mul_pos (by norm_num) ?_
    by_contra hle
    push Not at hle
    have hall_zero : ∀ j : Fin 8, cross2D (oct (k + 1) - oct k) (oct j - oct k) = 0 := by
      intro j
      have hge := h.cross2D_edge_nonneg k j
      have hsum_ge : cross2D (oct (k + 1) - oct k) (oct j - oct k) ≤
          ∑ i : Fin 8, cross2D (oct (k + 1) - oct k) (oct i - oct k) :=
        Finset.single_le_sum (fun i _ ↦ h.cross2D_edge_nonneg k i) (Finset.mem_univ j)
      linarith
    obtain ⟨a, b, c, habc⟩ := hnc
    set u := oct (k + 1) - oct k
    have hu : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hne (sub_eq_zero.mp (point_ext h0.1 h0.2))
    have ha0 := hall_zero a; have hb0 := hall_zero b; have hc0 := hall_zero c
    simp only [cross2D_eq_det, PiLp.sub_apply] at ha0 hb0 hc0 habc
    rcases hu with hu0 | hu1
    · apply habc
      have hzero : u 0 * u 0 * ((oct b 0 - oct a 0) * (oct c 1 - oct a 1) -
          (oct b 1 - oct a 1) * (oct c 0 - oct a 0)) = 0 := by
        simp only [u, PiLp.sub_apply] at ha0 hb0 hc0 ⊢
        linear_combination ((oct b 0 - oct a 0) * (oct (k + 1) 0 - oct k 0)) * hc0 -
          ((oct c 0 - oct a 0) * (oct (k + 1) 0 - oct k 0)) * hb0 -
          ((oct b 0 - oct c 0) * (oct (k + 1) 0 - oct k 0)) * ha0
      exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hu0 hu0)
    · apply habc
      have hzero : u 1 * u 1 * ((oct b 0 - oct a 0) * (oct c 1 - oct a 1) -
          (oct b 1 - oct a 1) * (oct c 0 - oct a 0)) = 0 := by
        simp only [u, PiLp.sub_apply] at ha0 hb0 hc0 ⊢
        linear_combination ((oct b 1 - oct a 1) * (oct (k + 1) 1 - oct k 1)) * hc0 -
          ((oct c 1 - oct a 1) * (oct (k + 1) 1 - oct k 1)) * hb0 -
          ((oct b 1 - oct c 1) * (oct (k + 1) 1 - oct k 1)) * ha0
      exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hu1 hu1)
  let s : Fin 8 → ℝ := fun k ↦ cross2D (oct k - q) (p - q)
  have hsum_s : ∑ k : Fin 8, s k = 0 := by
    have hsum_vec : ∑ k : Fin 8, (oct k - q) = 0 := by
      apply point_ext
      · simp only [sum_apply_coord, PiLp.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq_eq, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply]
        ring
      · simp only [sum_apply_coord, PiLp.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq_eq, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply]
        ring
    change ∑ k : Fin 8, cross2D (oct k - q) (p - q) = 0
    rw [cross2D_sum_left, hsum_vec, cross2D_zero_left]
  by_cases hs0 : ∀ k : Fin 8, s k = 0
  · have hex_ne : ∃ k : Fin 8, oct (k + 1) ≠ oct k := by
      obtain ⟨a, b, c, habc⟩ := hnc
      by_contra hall
      push Not at hall
      have hstep : ∀ n : ℕ, oct (Fin.ofNat 8 n) = oct 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ m ih =>
          have hcast : Fin.ofNat 8 (m + 1) = Fin.ofNat 8 m + 1 := by
            ext; simp [Fin.val_add]
          rw [hcast, hall _, ih]
      have heq : ∀ i : Fin 8, oct i = oct 0 := fun i ↦ by simpa using hstep i.val
      apply habc
      rw [heq a, heq b, heq c, sub_self, cross2D_zero_left]
    obtain ⟨k, hkne⟩ := hex_ne
    have hD : 0 < cross2D (oct k - q) (oct (k + 1) - q) := by
      have hident : cross2D (oct k - q) (oct (k + 1) - q) =
          cross2D (oct (k + 1) - oct k) (q - oct k) := by
        simp only [cross2D_eq_det, PiLp.sub_apply]; ring
      rw [hident]
      exact hq_edge_pos k hkne
    have hsk := hs0 k; have hsk1 := hs0 (k + 1)
    simp only [s, cross2D_eq_det, PiLp.sub_apply] at hsk hsk1 hD
    have hpq0 : p 0 = q 0 := by
      have hmul : ((oct k 0 - q 0) * (oct (k + 1) 1 - q 1) -
          (oct k 1 - q 1) * (oct (k + 1) 0 - q 0)) * (p 0 - q 0) = 0 := by
        linear_combination (oct (k + 1) 0 - q 0) * hsk - (oct k 0 - q 0) * hsk1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hD))
    have hpq1 : p 1 = q 1 := by
      have hmul : ((oct k 0 - q 0) * (oct (k + 1) 1 - q 1) -
          (oct k 1 - q 1) * (oct (k + 1) 0 - q 0)) * (p 1 - q 1) = 0 := by
        linear_combination (oct (k + 1) 1 - q 1) * hsk - (oct k 1 - q 1) * hsk1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hD))
    rw [point_ext hpq0 hpq1]
    exact hq_mem
  · push Not at hs0
    obtain ⟨k, hsk, hsk1⟩ := exists_sign_change_fin8 hsum_s hs0
    have hkne : oct (k + 1) ≠ oct k := by
      intro heq
      have hseq : s (k + 1) = s k := by simp only [s, heq]
      linarith
    set D := cross2D (oct (k + 1) - oct k) (q - oct k)
    have hD : 0 < D := hq_edge_pos k hkne
    set w₀ := cross2D (oct (k + 1) - oct k) (p - oct k) / D
    set w₁ := (-s (k + 1)) / D
    set w₂ := s k / D
    have hw₀ : 0 ≤ w₀ := div_nonneg (hp' k) (le_of_lt hD)
    have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) (le_of_lt hD)
    have hw₂ : 0 ≤ w₂ := div_nonneg hsk (le_of_lt hD)
    have hw_sum : w₀ + w₁ + w₂ = 1 := by
      have hnum : cross2D (oct (k + 1) - oct k) (p - oct k) + (-s (k + 1)) + s k = D := by
        simp only [s, D, cross2D_eq_det, PiLp.sub_apply]; ring
      dsimp only [w₀, w₁, w₂]
      rw [← add_div, ← add_div, hnum, div_self (ne_of_gt hD)]
    have hp_comb : w₀ • q + w₁ • oct k + w₂ • oct (k + 1) = p := by
      apply point_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w₀, w₁, w₂]
        have hDne : D ≠ 0 := ne_of_gt hD
        field_simp [hDne]
        simp only [s, D, cross2D_eq_det, PiLp.sub_apply]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w₀, w₁, w₂]
        have hDne : D ≠ 0 := ne_of_gt hD
        field_simp [hDne]
        simp only [s, D, cross2D_eq_det, PiLp.sub_apply]
        ring
    have hconv : Convex ℝ (convexHull ℝ (Set.range oct.vertices)) := convex_convexHull ℝ _
    have hvk : oct k ∈ convexHull ℝ (Set.range oct.vertices) :=
      subset_convexHull ℝ (Set.range oct.vertices) ⟨k, rfl⟩
    have hvk1 : oct (k + 1) ∈ convexHull ℝ (Set.range oct.vertices) :=
      subset_convexHull ℝ (Set.range oct.vertices) ⟨k + 1, rfl⟩
    rw [← hp_comb]
    by_cases hw01 : w₀ + w₁ = 0
    · have hw0z : w₀ = 0 := by linarith
      have hw1z : w₁ = 0 := by linarith
      have hw2o : w₂ = 1 := by linarith
      simpa [hw0z, hw1z, hw2o] using hvk1
    · have hw01_pos : 0 < w₀ + w₁ := lt_of_le_of_ne (add_nonneg hw₀ hw₁) (Ne.symm hw01)
      have hmid : (w₀ / (w₀ + w₁)) • q + (w₁ / (w₀ + w₁)) • oct k ∈
          convexHull ℝ (Set.range oct.vertices) :=
        hconv hq_mem hvk (div_nonneg hw₀ (le_of_lt hw01_pos))
          (div_nonneg hw₁ (le_of_lt hw01_pos)) (by field_simp)
      have hcomb2 : (w₀ + w₁) • ((w₀ / (w₀ + w₁)) • q + (w₁ / (w₀ + w₁)) • oct k) +
          w₂ • oct (k + 1) = w₀ • q + w₁ • oct k + w₂ • oct (k + 1) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw01, mul_div_cancel₀ _ hw01]
      rw [← hcomb2]
      exact hconv hmid hvk1 (le_of_lt hw01_pos) hw₂ hw_sum

private theorem mem_convexHull_of_collinear {S : Set (EuclideanSpace ℝ (Fin 2))}
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} (h : IsManhattanOctagon S oct)
    (hcol : ∀ a b c : Fin 8, cross2D (oct b - oct a) (oct c - oct a) = 0)
    {p : EuclideanSpace ℝ (Fin 2)} (hpbox : p ∈ boundingBoxOf oct)
    (hp : inOctagonHalfPlanes oct p) :
    p ∈ convexHull ℝ (Set.range oct.vertices) := by
  have hp' := (inOctagonHalfPlanes_iff oct p).mp hp
  rw [mem_boundingBoxOf_iff] at hpbox
  obtain ⟨hxl, hxr, hyd, hyt⟩ := hpbox
  by_cases hx : oct 4 0 < oct 0 0
  · have hdx_ne : oct 0 0 - oct 4 0 ≠ 0 := by linarith
    have hscale : ∀ k : Fin 8,
        cross2D (oct (k + 1) - oct k) (p - oct k) =
          ((oct (k + 1) 0 - oct k 0) / (oct 0 0 - oct 4 0)) *
            cross2D (oct 0 - oct 4) (p - oct 4) := by
      intro k
      have hk0 := hcol 4 0 k; have hk1 := hcol 4 0 (k + 1)
      simp only [cross2D_eq_det, PiLp.sub_apply] at hk0 hk1 ⊢
      field_simp [hdx_ne]
      linear_combination (p 0 - oct (k + 1) 0) * hk0 + (oct k 0 - p 0) * hk1
    have hsum_bot : ∑ k : Fin 4, (oct (k.natAdd 4 + 1) 0 - oct (k.natAdd 4) 0) =
        oct 0 0 - oct 4 0 := by
      simp [Fin.sum_univ_four]; ring
    have hex_bot : ∃ k : Fin 4, 0 < oct (k.natAdd 4 + 1) 0 - oct (k.natAdd 4) 0 := by
      by_contra hall
      push Not at hall
      have hle : ∑ k : Fin 4, (oct (k.natAdd 4 + 1) 0 - oct (k.natAdd 4) 0) ≤ 0 :=
        Finset.sum_nonpos fun k _ ↦ hall k
      linarith
    have hsum_top : ∑ k : Fin 4, (oct (k.castAdd 4 + 1) 0 - oct (k.castAdd 4) 0) =
        oct 4 0 - oct 0 0 := by
      simp [Fin.sum_univ_four]; ring
    have hex_top : ∃ k : Fin 4, oct (k.castAdd 4 + 1) 0 - oct (k.castAdd 4) 0 < 0 := by
      by_contra hall
      push Not at hall
      have hge : 0 ≤ ∑ k : Fin 4, (oct (k.castAdd 4 + 1) 0 - oct (k.castAdd 4) 0) :=
        Finset.sum_nonneg fun k _ ↦ hall k
      linarith
    obtain ⟨kb, hkb⟩ := hex_bot
    obtain ⟨kt, hkt⟩ := hex_top
    have hge0 : 0 ≤ cross2D (oct 0 - oct 4) (p - oct 4) := by
      have h1 := hp' (kb.natAdd 4)
      rw [hscale (kb.natAdd 4)] at h1
      have hpos : 0 < (oct (kb.natAdd 4 + 1) 0 - oct (kb.natAdd 4) 0) / (oct 0 0 - oct 4 0) :=
        div_pos hkb (by linarith)
      exact nonneg_of_mul_nonneg_right h1 hpos
    have hle0 : cross2D (oct 0 - oct 4) (p - oct 4) ≤ 0 := by
      have h1 := hp' (kt.castAdd 4)
      rw [hscale (kt.castAdd 4)] at h1
      have hneg : (oct (kt.castAdd 4 + 1) 0 - oct (kt.castAdd 4) 0) /
          (oct 0 0 - oct 4 0) < 0 := div_neg_of_neg_of_pos hkt (by linarith)
      nlinarith
    have hcross0 : cross2D (oct 0 - oct 4) (p - oct 4) = 0 := le_antisymm hle0 hge0
    set t := (p 0 - oct 4 0) / (oct 0 0 - oct 4 0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hp_eq : (1 - t) • oct 4 + t • oct 0 = p := by
      apply point_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        field_simp [hdx_ne]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
        simp only [cross2D_eq_det, PiLp.sub_apply] at hcross0
        field_simp [hdx_ne]; linarith
    rw [← hp_eq]
    exact convex_convexHull ℝ (Set.range oct.vertices)
      (subset_convexHull ℝ (Set.range oct.vertices) ⟨4, rfl⟩)
      (subset_convexHull ℝ (Set.range oct.vertices) ⟨0, rfl⟩)
      (by linarith) ht0 (by ring)
  · have hxeq : oct 4 0 = oct 0 0 := le_antisymm (by linarith) (not_lt.mp hx)
    by_cases hy : oct 6 1 < oct 2 1
    · have hpx : p 0 = oct 6 0 := by
        have h6x := h.mem_boundingBoxOf (h.vertices_mem 6)
        rw [mem_boundingBoxOf_iff] at h6x
        linarith
      have h2x : oct 2 0 = oct 6 0 := by
        have h2b := h.mem_boundingBoxOf (h.vertices_mem 2)
        have h6b := h.mem_boundingBoxOf (h.vertices_mem 6)
        rw [mem_boundingBoxOf_iff] at h2b h6b
        linarith
      have hdy_ne : oct 2 1 - oct 6 1 ≠ 0 := by linarith
      set t := (p 1 - oct 6 1) / (oct 2 1 - oct 6 1)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hp_eq : (1 - t) • oct 6 + t • oct 2 = p := by
        apply point_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h2x, hpx]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
          field_simp [hdy_ne]; ring
      rw [← hp_eq]
      exact convex_convexHull ℝ (Set.range oct.vertices)
        (subset_convexHull ℝ (Set.range oct.vertices) ⟨6, rfl⟩)
        (subset_convexHull ℝ (Set.range oct.vertices) ⟨2, rfl⟩)
        (by linarith) ht0 (by ring)
    · have hyeq : oct 6 1 = oct 2 1 := le_antisymm (by linarith) (not_lt.mp hy)
      have h0b := h.mem_boundingBoxOf (h.vertices_mem 0)
      rw [mem_boundingBoxOf_iff] at h0b
      have hpeq : p = oct 0 := point_ext (by linarith) (by linarith)
      rw [hpeq]
      exact subset_convexHull ℝ (Set.range oct.vertices) ⟨0, rfl⟩

/-- **Exact Half-Plane Characterization of the Octagon (Section 3.2)**: for every point `p` in the
bounding box of `oct` (in particular, every `p ∈ S`), `p` lies in the closed convex octagon
`convexHull ℝ (Set.range oct.vertices)` if and only if all eight counterclockwise edge cross
products are nonnegative (`inOctagonHalfPlanes oct p`). -/
theorem IsManhattanOctagon.mem_convexHull_iff_inOctagonHalfPlanes
    {S : Set (EuclideanSpace ℝ (Fin 2))} {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (h : IsManhattanOctagon S oct) {p : EuclideanSpace ℝ (Fin 2)} (hpbox : p ∈ boundingBoxOf oct) :
    p ∈ convexHull ℝ (Set.range oct.vertices) ↔ inOctagonHalfPlanes oct p := by
  constructor
  · intro hp
    have hsub : convexHull ℝ (Set.range oct.vertices) ⊆ {q | inOctagonHalfPlanes oct q} := by
      refine convexHull_min ?_ (convex_inOctagonHalfPlanes oct)
      rintro _ ⟨j, rfl⟩
      exact (inOctagonHalfPlanes_iff oct (oct j)).mpr fun k ↦ h.cross2D_edge_nonneg k j
    exact hsub hp
  · intro hp
    by_cases hnc : ∃ a b c : Fin 8, cross2D (oct b - oct a) (oct c - oct a) ≠ 0
    · exact mem_convexHull_of_noncollinear h hnc hp
    · push Not at hnc
      exact mem_convexHull_of_collinear h hnc hpbox hp

/-! ### Strict Interior Exclusion & Exact Convex Hull Preservation (Sections 3.1–3.3) -/

/-- Any point strictly on the left of all eight octagon edges lies in the convex hull of the
octagon vertices (even without an a priori bounding-box hypothesis). -/
theorem IsManhattanOctagon.strictlyInOctagon_subset_convexHull
    {S : Set (EuclideanSpace ℝ (Fin 2))} {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (h : IsManhattanOctagon S oct) :
    {p | strictlyInOctagonHalfPlanes oct p} ⊆ convexHull ℝ (Set.range oct.vertices) := by
  intro p hp
  have hp' := (strictlyInOctagonHalfPlanes_iff oct p).mp hp
  have hnc : ∃ a b c : Fin 8, cross2D (oct b - oct a) (oct c - oct a) ≠ 0 := by
    by_contra hcol
    push Not at hcol
    have hsum_zero : ∑ k : Fin 8, cross2D (oct (k + 1) - oct k) (p - oct k) = 0 := by
      have hterm : ∀ k : Fin 8, cross2D (oct (k + 1) - oct k) (p - oct k) =
          cross2D (oct (k + 1) - oct k) (p - oct 0) := by
        intro k
        have hcolk : cross2D (oct (k + 1) - oct k) (oct k - oct 0) = 0 := by
          have := hcol k (k + 1) 0
          simp only [cross2D_eq_det, PiLp.sub_apply] at this ⊢
          linarith
        have hsplit : p - oct k = (p - oct 0) - (oct k - oct 0) := by abel
        rw [hsplit, cross2D_sub_right, hcolk, sub_zero]
      simp_rw [hterm]
      have htelescope : ∑ k : Fin 8, (oct (k + 1) - oct k) = 0 := by
        simp [Fin.sum_univ_eight]; abel
      rw [cross2D_sum_left, htelescope, cross2D_zero_left]
    have hsum_pos : 0 < ∑ k : Fin 8, cross2D (oct (k + 1) - oct k) (p - oct k) :=
      Finset.sum_pos (fun k _ ↦ hp' k) Finset.univ_nonempty
    linarith
  exact mem_convexHull_of_noncollinear h hnc
    ((inOctagonHalfPlanes_iff oct p).mpr fun k ↦ le_of_lt (hp' k))

/-- The set of points strictly inside all eight octagon half-planes is open in `ℝ²`. -/
theorem isOpen_strictlyInOctagonHalfPlanes (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) :
    IsOpen {p | strictlyInOctagonHalfPlanes oct p} := by
  have heq : {p | strictlyInOctagonHalfPlanes oct p} =
      ⋂ k : Fin 8, {p | 0 < cross2D (oct (k + 1) - oct k) (p - oct k)} := by
    ext p; simp [strictlyInOctagonHalfPlanes_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun k ↦ ?_
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
      cross2D (oct (k + 1) - oct k) (p - oct k) := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    simp only [cross2D_eq_det, PiLp.sub_apply]
    exact (continuous_const.mul (h1.sub continuous_const)).sub
      (continuous_const.mul (h0.sub continuous_const))
  exact isOpen_lt continuous_const hcont

/-- **Strict Interior Containment (Section 3.1, `main.tex:242`)**: every point strictly inside the
eight-vertex octagon lies in `interior (convexHull ℝ S)`. -/
theorem IsManhattanOctagon.strictlyInOctagon_subset_interior_convexHull
    {S : Set (EuclideanSpace ℝ (Fin 2))} {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (h : IsManhattanOctagon S oct) :
    {p | strictlyInOctagonHalfPlanes oct p} ⊆ interior (convexHull ℝ S) := by
  have hsub : {p | strictlyInOctagonHalfPlanes oct p} ⊆ convexHull ℝ S :=
    h.strictlyInOctagon_subset_convexHull.trans
      (convexHull_mono (by rintro _ ⟨k, rfl⟩; exact h.vertices_mem k))
  exact interior_maximal hsub (isOpen_strictlyInOctagonHalfPlanes oct)

/-- No point strictly inside the octagon belongs to the boundary `frontier (convexHull ℝ S)`
(Section 3.1, `main.tex:242`). -/
theorem IsManhattanOctagon.not_mem_frontier_convexHull_of_strictlyInOctagon
    {S : Set (EuclideanSpace ℝ (Fin 2))} {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (h : IsManhattanOctagon S oct) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : strictlyInOctagonHalfPlanes oct p) :
    p ∉ frontier (convexHull ℝ S) := by
  intro hfr
  exact hfr.2 (h.strictlyInOctagon_subset_interior_convexHull hp)

/-- No interior point of any subset of `ℝ²` can be an extreme point of that set. -/
theorem not_mem_extremePoints_of_mem_interior {A : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ interior A) :
    p ∉ A.extremePoints ℝ := by
  intro hext
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  set v : EuclideanSpace ℝ (Fin 2) := mkPoint (ε / 2) 0
  have hv_norm : ‖v‖ = ε / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v, mkPoint_zero, mkPoint_one, Real.norm_eq_abs, abs_zero, sq, mul_zero, add_zero]
    rw [Real.sqrt_mul_self (by positivity), abs_of_pos (by positivity)]
  have hx_mem : p + v ∈ A :=
    interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith))
  have hy_mem : p - v ∈ A :=
    interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]; linarith))
  have hseg : p ∈ openSegment ℝ (p + v) (p - v) := by
    refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
    apply point_ext <;> simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring
  have heq := (mem_extremePoints.mp hext).2 (p + v) hx_mem (p - v) hy_mem hseg
  have hv0 : v 0 = 0 := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq.1
    simp only [PiLp.add_apply] at this
    linarith
  simp only [v, mkPoint_zero] at hv0
  linarith

/-- **Key Exclusion Theorem (Section 3.1, `main.tex:242`)**: every point strictly inside the
eight-vertex octagon is guaranteed not to be an extreme point of `convexHull ℝ S`. -/
theorem IsManhattanOctagon.not_mem_extremePoints_convexHull_of_strictlyInOctagon
    {S : Set (EuclideanSpace ℝ (Fin 2))} {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (h : IsManhattanOctagon S oct) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : strictlyInOctagonHalfPlanes oct p) :
    p ∉ (convexHull ℝ S).extremePoints ℝ :=
  not_mem_extremePoints_of_mem_interior (h.strictlyInOctagon_subset_interior_convexHull hp)

/-- **Closed-Octagon Exclusion Theorem (Sections 3.1–3.3, `main.tex:242, 269`)**: every input point
`p ∈ S` discarded by the candidate filter (`¬ isCandidate oct p`) is guaranteed not to be an
extreme point of `convexHull ℝ S`. -/
theorem IsManhattanOctagon.not_mem_extremePoints_convexHull_of_discarded
    {S : Set (EuclideanSpace ℝ (Fin 2))} {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (h : IsManhattanOctagon S oct) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S)
    (hdisc : ¬ isCandidate oct p) :
    p ∉ (convexHull ℝ S).extremePoints ℝ := by
  rw [isCandidate_iff, not_or, not_exists, not_not] at hdisc
  obtain ⟨hnotv, hhalf⟩ := hdisc
  have hp_oct : p ∈ convexHull ℝ (Set.range oct.vertices) :=
    (h.mem_convexHull_iff_inOctagonHalfPlanes (h.mem_boundingBoxOf hp)).mpr hhalf
  have hnot_ext_oct : p ∉ (convexHull ℝ (Set.range oct.vertices)).extremePoints ℝ := by
    intro hext
    obtain ⟨k, hk⟩ := extremePoints_convexHull_subset hext
    exact hnotv k hk.symm
  intro hextS
  have hsub : convexHull ℝ (Set.range oct.vertices) ⊆ convexHull ℝ S :=
    convexHull_mono (by rintro _ ⟨k, rfl⟩; exact h.vertices_mem k)
  exact hnot_ext_oct (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hp_oct, hextS⟩)

/-- Every extreme point of `convexHull ℝ S` is retained as a candidate by the octagon filter. -/
theorem IsManhattanOctagon.extremePoints_subset_candidates
    {S : Set (EuclideanSpace ℝ (Fin 2))} {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (h : IsManhattanOctagon S oct) :
    (convexHull ℝ S).extremePoints ℝ ⊆ {p ∈ S | isCandidate oct p} := by
  intro p hp
  have hpS : p ∈ S := extremePoints_convexHull_subset hp
  refine ⟨hpS, ?_⟩
  by_contra hdisc
  exact h.not_mem_extremePoints_convexHull_of_discarded hpS hdisc hp

/-- **Convex Hull Preservation Theorem (Sections 3.1–3.3, `main.tex:242, 269`)**: filtering `S` to
the candidate set `{p ∈ S | isCandidate oct p}` preserves `convexHull ℝ S` exactly. -/
theorem IsManhattanOctagon.convexHull_candidates_eq
    {S : Set (EuclideanSpace ℝ (Fin 2))} {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (h : IsManhattanOctagon S oct) :
    convexHull ℝ {p ∈ S | isCandidate oct p} = convexHull ℝ S := by
  apply Set.Subset.antisymm
  · exact convexHull_mono (fun _ hp ↦ hp.1)
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro p hp
    by_cases hc : isCandidate oct p
    · exact subset_convexHull ℝ _ ⟨hp, hc⟩
    · have hhalf : inOctagonHalfPlanes oct p := by
        rw [isCandidate_iff, not_or, not_not] at hc
        exact hc.2
      have hp_oct : p ∈ convexHull ℝ (Set.range oct.vertices) :=
        (h.mem_convexHull_iff_inOctagonHalfPlanes (h.mem_boundingBoxOf hp)).mpr hhalf
      have hv_sub : Set.range oct.vertices ⊆ {q ∈ S | isCandidate oct q} := by
        rintro _ ⟨k, rfl⟩
        exact ⟨h.vertices_mem k, isCandidate_vertex oct k⟩
      exact convexHull_mono hv_sub hp_oct

/-- Extreme-point preservation corollary for the candidate filter. -/
theorem IsManhattanOctagon.extremePoints_convexHull_candidates_eq
    {S : Set (EuclideanSpace ℝ (Fin 2))} {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (h : IsManhattanOctagon S oct) :
    (convexHull ℝ {p ∈ S | isCandidate oct p}).extremePoints ℝ =
      (convexHull ℝ S).extremePoints ℝ := by
  rw [h.convexHull_candidates_eq]

/-- **Strict-Interior Filter Convex Hull Preservation**: retaining all points not strictly inside
the octagon also preserves `convexHull ℝ S` exactly. -/
theorem IsManhattanOctagon.convexHull_strictCandidates_eq
    {S : Set (EuclideanSpace ℝ (Fin 2))} {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    (h : IsManhattanOctagon S oct) :
    convexHull ℝ {p ∈ S | isStrictCandidate oct p} = convexHull ℝ S := by
  apply Set.Subset.antisymm
  · exact convexHull_mono (fun _ hp ↦ hp.1)
  · rw [← h.convexHull_candidates_eq]
    exact convexHull_mono (fun _ hp ↦ ⟨hp.1, isCandidate_imp_isStrictCandidate hp.2⟩)

end Papers.arxiv_2303_10581
