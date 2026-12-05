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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Polygon.Basic
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for GPU 2D Convex Hull Filtering (`arXiv:2303.10581`)

Core definitions and basic semantic API for the eight-vertex Manhattan-distance polygon filter,
exclusive-scan and segmented-scan array compaction, and the four GPU filtering variants studied in
Roberto Carrasco, Héctor Ferrada, Cristóbal A. Navarro, and Nancy Hitschfeld, *"An Evaluation of
GPU Filters for Accelerating the 2D Convex Hull"* (`arXiv:2303.10581`, Sections 3–4, Algorithm 1).

## Main definitions

* `Papers.arxiv_2303_10581.mkPoint`: construct a 2D Euclidean point in
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2303_10581.manhattanDist`: Manhattan (`ℓ₁`) distance on
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2303_10581.cross2D`: 2D signed cross product (oriented area determinant).
* `Papers.arxiv_2303_10581.IsManhattanOctagon`: specification of the eight-vertex bounding-box
  octagon from Section 3.1 (four axis extremes and four Manhattan-closest corner points).
* `Papers.arxiv_2303_10581.findingPolygon`: Stage 1 reduction selecting the eight octagon
  vertices.
* `Papers.arxiv_2303_10581.inOctagonHalfPlanes`, `isCandidate`, `isStrictCandidate`,
  `buildingFilter`: Stage 2a point-in-octagon classification and bit-vector filter construction.
* `Papers.arxiv_2303_10581.exclusiveScan`, `selectedCount`, `segmentedScan`, `segmentTotal`,
  `globalScan`: exclusive prefix sum (via `TauCeti.prefixSum`) and two-level segmented/global scan.
* `Papers.arxiv_2303_10581.proposedFilterCompact`, `thrustScanCompact`, `thrustCopyCompact`,
  `cubFlaggedCompact`: the four compaction variants of Section 4 (`proposed-filter`, `thrust-scan`,
  `thrust-copy`, `cub-flagged`).

## Main results

* `Papers.arxiv_2303_10581.manhattanDist_eq_piLp_one_dist`, `dist_le_manhattanDist`,
  `manhattanDist_le_sqrt_two_mul_dist`: metric properties and Euclidean equivalence of the
  Manhattan distance.
* `Papers.arxiv_2303_10581.findingPolygon_isManhattanOctagon`: Stage 1 (`findingPolygon`)
  satisfies the exact `IsManhattanOctagon` specification for every nonempty finite point array.

## References

* R. Carrasco, H. Ferrada, C. A. Navarro, N. Hitschfeld, *"An Evaluation of GPU Filters for
  Accelerating the 2D Convex Hull"*, `arXiv:2303.10581`, 2023.
-/

public section

namespace Papers.arxiv_2303_10581

/-! ### 2D Euclidean Points, Manhattan Distance, and Signed Cross Product -/

/-- Construct a point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def mkPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPoint_zero (x y : ℝ) : mkPoint x y 0 = x := by
  rfl

@[simp]
theorem mkPoint_one (x y : ℝ) : mkPoint x y 1 = y := by
  rfl

/-- Coordinatewise extensionality for `EuclideanSpace ℝ (Fin 2)`. -/
theorem point_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Every point `p : EuclideanSpace ℝ (Fin 2)` equals `mkPoint (p 0) (p 1)`. -/
@[simp]
theorem mkPoint_eta (p : EuclideanSpace ℝ (Fin 2)) : mkPoint (p 0) (p 1) = p :=
  point_ext (mkPoint_zero _ _) (mkPoint_one _ _)

/-- Manhattan (`ℓ₁`) distance between two points in the Euclidean plane (Section 3.1). -/
def manhattanDist (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |p 0 - q 0| + |p 1 - q 1|

/-- Explicit coordinate expansion of `manhattanDist`. -/
theorem manhattanDist_eq_abs_add_abs (p q : EuclideanSpace ℝ (Fin 2)) :
    manhattanDist p q = |p 0 - q 0| + |p 1 - q 1| := by
  rfl

/-- Manhattan distance is nonnegative. -/
theorem manhattanDist_nonneg (p q : EuclideanSpace ℝ (Fin 2)) : 0 ≤ manhattanDist p q := by
  rw [manhattanDist_eq_abs_add_abs]
  positivity

/-- Manhattan distance from a point to itself is zero. -/
@[simp]
theorem manhattanDist_self (p : EuclideanSpace ℝ (Fin 2)) : manhattanDist p p = 0 := by
  simp [manhattanDist_eq_abs_add_abs]

/-- Manhattan distance is symmetric. -/
theorem manhattanDist_symm (p q : EuclideanSpace ℝ (Fin 2)) :
    manhattanDist p q = manhattanDist q p := by
  simp only [manhattanDist_eq_abs_add_abs, abs_sub_comm]

/-- Manhattan distance satisfies the triangle inequality. -/
theorem manhattanDist_triangle (p q r : EuclideanSpace ℝ (Fin 2)) :
    manhattanDist p r ≤ manhattanDist p q + manhattanDist q r := by
  rw [manhattanDist_eq_abs_add_abs, manhattanDist_eq_abs_add_abs, manhattanDist_eq_abs_add_abs]
  have h0 : |p 0 - r 0| ≤ |p 0 - q 0| + |q 0 - r 0| := abs_sub_le (p 0) (q 0) (r 0)
  have h1 : |p 1 - r 1| ≤ |p 1 - q 1| + |q 1 - r 1| := abs_sub_le (p 1) (q 1) (r 1)
  linarith

/-- Manhattan distance vanishes if and only if the two points coincide. -/
theorem manhattanDist_eq_zero_iff (p q : EuclideanSpace ℝ (Fin 2)) :
    manhattanDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    rw [manhattanDist_eq_abs_add_abs] at h
    have h0 : |p 0 - q 0| = 0 := by linarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]
    have h1 : |p 1 - q 1| = 0 := by linarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]
    exact point_ext (sub_eq_zero.mp (abs_eq_zero.mp h0)) (sub_eq_zero.mp (abs_eq_zero.mp h1))
  · rintro rfl
    exact manhattanDist_self p

/-- `manhattanDist` coincides with the `PiLp 1` (`ℓ₁`) metric distance on `Fin 2 → ℝ`. -/
theorem manhattanDist_eq_piLp_one_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    manhattanDist p q = dist (WithLp.toLp 1 p.ofLp) (WithLp.toLp 1 q.ofLp) := by
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]
  simp only [manhattanDist_eq_abs_add_abs, Real.dist_eq]

/-- The Euclidean distance is bounded above by the Manhattan distance. -/
theorem dist_le_manhattanDist (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ≤ manhattanDist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hnn : 0 ≤ manhattanDist p q := manhattanDist_nonneg p q
  refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
  simp only [manhattanDist_eq_abs_add_abs, Real.dist_eq]
  have h0 : 0 ≤ |p 0 - q 0| := abs_nonneg _
  have h1 : 0 ≤ |p 1 - q 1| := abs_nonneg _
  nlinarith [sq_abs (p 0 - q 0), sq_abs (p 1 - q 1)]

/-- The Manhattan distance is at most `√2` times the Euclidean distance. -/
theorem manhattanDist_le_sqrt_two_mul_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    manhattanDist p q ≤ Real.sqrt 2 * dist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine Real.le_sqrt_of_sq_le ?_
  simp only [manhattanDist_eq_abs_add_abs, Real.dist_eq]
  nlinarith [sq_nonneg (|p 0 - q 0| - |p 1 - q 1|), sq_abs (p 0 - q 0), sq_abs (p 1 - q 1)]

/-- The 2D signed cross product `u₀ v₁ - u₁ v₀` (oriented parallelogram area). -/
def cross2D (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Explicit coordinate formula for `cross2D`. -/
theorem cross2D_eq_det (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2D u v = u 0 * v 1 - u 1 * v 0 := by
  rfl

@[simp]
theorem cross2D_self (u : EuclideanSpace ℝ (Fin 2)) : cross2D u u = 0 := by
  rw [cross2D_eq_det]
  ring

theorem cross2D_antisymm (u v : EuclideanSpace ℝ (Fin 2)) : cross2D u v = -cross2D v u := by
  rw [cross2D_eq_det, cross2D_eq_det]
  ring

@[simp]
theorem cross2D_zero_left (v : EuclideanSpace ℝ (Fin 2)) : cross2D 0 v = 0 := by
  simp [cross2D_eq_det]

@[simp]
theorem cross2D_zero_right (u : EuclideanSpace ℝ (Fin 2)) : cross2D u 0 = 0 := by
  simp [cross2D_eq_det]

theorem cross2D_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    cross2D (u₁ + u₂) v = cross2D u₁ v + cross2D u₂ v := by
  simp only [cross2D_eq_det, PiLp.add_apply]
  ring

theorem cross2D_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    cross2D u (v₁ + v₂) = cross2D u v₁ + cross2D u v₂ := by
  simp only [cross2D_eq_det, PiLp.add_apply]
  ring

theorem cross2D_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    cross2D (u₁ - u₂) v = cross2D u₁ v - cross2D u₂ v := by
  simp only [cross2D_eq_det, PiLp.sub_apply]
  ring

theorem cross2D_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    cross2D u (v₁ - v₂) = cross2D u v₁ - cross2D u v₂ := by
  simp only [cross2D_eq_det, PiLp.sub_apply]
  ring

theorem cross2D_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2D (c • u) v = c * cross2D u v := by
  simp only [cross2D_eq_det, PiLp.smul_apply, smul_eq_mul]
  ring

theorem cross2D_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2D u (c • v) = c * cross2D u v := by
  simp only [cross2D_eq_det, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The 2D cross product is linear in its second argument. -/
def cross2DRightLin (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun := cross2D u
  map_add' := cross2D_add_right u
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact cross2D_smul_right c u v

theorem cross2DRightLin_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2DRightLin u v = cross2D u v := by
  rfl

/-! ### Stage 1: Eight-Vertex Bounding-Box Manhattan Octagon (Section 3.1) -/

/-- The eight counterclockwise supporting directions of the bounding-box octagon:
`(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)`. -/
def octDir : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => mkPoint 1 0
  | 1 => mkPoint 1 1
  | 2 => mkPoint 0 1
  | 3 => mkPoint (-1) 1
  | 4 => mkPoint (-1) 0
  | 5 => mkPoint (-1) (-1)
  | 6 => mkPoint 0 (-1)
  | 7 => mkPoint 1 (-1)

/-- The linear functional `p ↦ ⟪octDir k, p⟫` corresponding to the `k`-th octagon vertex. -/
def octScore (k : Fin 8) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  octDir k 0 * p 0 + octDir k 1 * p 1

@[simp]
theorem octScore_zero (p : EuclideanSpace ℝ (Fin 2)) : octScore 0 p = p 0 := by
  simp [octScore, octDir]

@[simp]
theorem octScore_one (p : EuclideanSpace ℝ (Fin 2)) : octScore 1 p = p 0 + p 1 := by
  simp [octScore, octDir]

@[simp]
theorem octScore_two (p : EuclideanSpace ℝ (Fin 2)) : octScore 2 p = p 1 := by
  simp [octScore, octDir]

@[simp]
theorem octScore_three (p : EuclideanSpace ℝ (Fin 2)) : octScore 3 p = -p 0 + p 1 := by
  simp [octScore, octDir]

@[simp]
theorem octScore_four (p : EuclideanSpace ℝ (Fin 2)) : octScore 4 p = -p 0 := by
  simp [octScore, octDir]

@[simp]
theorem octScore_five (p : EuclideanSpace ℝ (Fin 2)) : octScore 5 p = -p 0 - p 1 := by
  simp [octScore, octDir]
  ring

@[simp]
theorem octScore_six (p : EuclideanSpace ℝ (Fin 2)) : octScore 6 p = -p 1 := by
  simp [octScore, octDir]

@[simp]
theorem octScore_seven (p : EuclideanSpace ℝ (Fin 2)) : octScore 7 p = p 0 - p 1 := by
  simp [octScore, octDir]
  ring

/-- The top-right bounding-box corner `(right.x, top.y)` determined by `oct` (Section 3.1). -/
def topRightCorner (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint (oct 0 0) (oct 2 1)

/-- The top-left bounding-box corner `(left.x, top.y)` determined by `oct` (Section 3.1). -/
def topLeftCorner (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint (oct 4 0) (oct 2 1)

/-- The bottom-left bounding-box corner `(left.x, down.y)` determined by `oct` (Section 3.1). -/
def bottomLeftCorner (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint (oct 4 0) (oct 6 1)

/-- The bottom-right bounding-box corner `(right.x, down.y)` determined by `oct` (Section 3.1). -/
def bottomRightCorner (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint (oct 0 0) (oct 6 1)

@[simp]
theorem topRightCorner_zero (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) :
    topRightCorner oct 0 = oct 0 0 := by
  rfl

@[simp]
theorem topRightCorner_one (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) :
    topRightCorner oct 1 = oct 2 1 := by
  rfl

@[simp]
theorem topLeftCorner_zero (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) :
    topLeftCorner oct 0 = oct 4 0 := by
  rfl

@[simp]
theorem topLeftCorner_one (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) :
    topLeftCorner oct 1 = oct 2 1 := by
  rfl

@[simp]
theorem bottomLeftCorner_zero (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) :
    bottomLeftCorner oct 0 = oct 4 0 := by
  rfl

@[simp]
theorem bottomLeftCorner_one (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) :
    bottomLeftCorner oct 1 = oct 6 1 := by
  rfl

@[simp]
theorem bottomRightCorner_zero (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) :
    bottomRightCorner oct 0 = oct 0 0 := by
  rfl

@[simp]
theorem bottomRightCorner_one (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) :
    bottomRightCorner oct 1 = oct 6 1 := by
  rfl

/-- The axis-aligned bounding box `[left.x, right.x] × [down.y, top.y]` of `oct`. -/
def boundingBoxOf (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | oct 4 0 ≤ p 0 ∧ p 0 ≤ oct 0 0 ∧ oct 6 1 ≤ p 1 ∧ p 1 ≤ oct 2 1}

theorem mem_boundingBoxOf_iff (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8)
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ boundingBoxOf oct ↔ oct 4 0 ≤ p 0 ∧ p 0 ≤ oct 0 0 ∧ oct 6 1 ≤ p 1 ∧ p 1 ≤ oct 2 1 := by
  rfl

/-- Specification of the eight-vertex polygon constructed in Section 3.1 (`main.tex:242`):
vertices `(oct 0, ..., oct 7) = (right, c₁, top, c₂, left, c₃, down, c₄)` in counterclockwise order
where `right`, `top`, `left`, `down` are the four axis-extreme points of `S` and `c₁, c₂, c₃, c₄`
minimize Manhattan distance to the four bounding-box corners. -/
structure IsManhattanOctagon (S : Set (EuclideanSpace ℝ (Fin 2)))
    (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) : Prop where
  /-- Every octagon vertex belongs to `S`. -/
  vertices_mem : ∀ k : Fin 8, oct k ∈ S
  /-- `oct 0` is a rightmost point of `S`. -/
  right_max : ∀ p ∈ S, p 0 ≤ oct 0 0
  /-- `oct 2` is an uppermost point of `S`. -/
  top_max : ∀ p ∈ S, p 1 ≤ oct 2 1
  /-- `oct 4` is a leftmost point of `S`. -/
  left_min : ∀ p ∈ S, oct 4 0 ≤ p 0
  /-- `oct 6` is a lowestmost point of `S`. -/
  down_min : ∀ p ∈ S, oct 6 1 ≤ p 1
  /-- `oct 1` minimizes Manhattan distance to the top-right bounding-box corner. -/
  c1_min : ∀ p ∈ S, manhattanDist (oct 1) (topRightCorner oct) ≤
    manhattanDist p (topRightCorner oct)
  /-- `oct 3` minimizes Manhattan distance to the top-left bounding-box corner. -/
  c2_min : ∀ p ∈ S, manhattanDist (oct 3) (topLeftCorner oct) ≤
    manhattanDist p (topLeftCorner oct)
  /-- `oct 5` minimizes Manhattan distance to the bottom-left bounding-box corner. -/
  c3_min : ∀ p ∈ S, manhattanDist (oct 5) (bottomLeftCorner oct) ≤
    manhattanDist p (bottomLeftCorner oct)
  /-- `oct 7` minimizes Manhattan distance to the bottom-right bounding-box corner. -/
  c4_min : ∀ p ∈ S, manhattanDist (oct 7) (bottomRightCorner oct) ≤
    manhattanDist p (bottomRightCorner oct)

/-- Every point of `S` lies inside `boundingBoxOf oct`. -/
theorem IsManhattanOctagon.mem_boundingBoxOf {S : Set (EuclideanSpace ℝ (Fin 2))}
    {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8} (h : IsManhattanOctagon S oct)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) : p ∈ boundingBoxOf oct :=
  ⟨h.left_min p hp, h.right_max p hp, h.down_min p hp, h.top_max p hp⟩

/-- Pick the point maximizing `score` between `a` and `b` (favoring `a` on ties). -/
noncomputable def pickMaxBy (score : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := by
  classical
  exact if score b ≤ score a then a else b

/-- Pick the point minimizing `score` between `a` and `b` (favoring `a` on ties). -/
noncomputable def pickMinBy (score : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := by
  classical
  exact if score a ≤ score b then a else b

theorem pickMaxBy_mem (score : EuclideanSpace ℝ (Fin 2) → ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    pickMaxBy score a b = a ∨ pickMaxBy score a b = b := by
  classical
  unfold pickMaxBy
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem le_score_pickMaxBy_left (score : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) : score a ≤ score (pickMaxBy score a b) := by
  classical
  unfold pickMaxBy
  split_ifs with h
  · exact le_rfl
  · linarith

theorem le_score_pickMaxBy_right (score : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) : score b ≤ score (pickMaxBy score a b) := by
  classical
  unfold pickMaxBy
  split_ifs with h
  · exact h
  · exact le_rfl

theorem pickMinBy_mem (score : EuclideanSpace ℝ (Fin 2) → ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    pickMinBy score a b = a ∨ pickMinBy score a b = b := by
  classical
  unfold pickMinBy
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem score_pickMinBy_le_left (score : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) : score (pickMinBy score a b) ≤ score a := by
  classical
  unfold pickMinBy
  split_ifs with h
  · exact le_rfl
  · linarith

theorem score_pickMinBy_le_right (score : EuclideanSpace ℝ (Fin 2) → ℝ)
    (a b : EuclideanSpace ℝ (Fin 2)) : score (pickMinBy score a b) ≤ score b := by
  classical
  unfold pickMinBy
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Reduce a nonempty array of points by a binary selection operator. -/
def reducePoints {n : ℕ} (op : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2)) (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (hn : 0 < n) :
    EuclideanSpace ℝ (Fin 2) :=
  (List.finRange n).foldl (fun acc i ↦ op acc (pts i)) (pts ⟨0, hn⟩)

private theorem foldl_mem_range {n : ℕ}
    (op : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hop : ∀ a b, op a b = a ∨ op a b = b) (pts : Fin n → EuclideanSpace ℝ (Fin 2))
    (l : List (Fin n)) (init : EuclideanSpace ℝ (Fin 2)) (hinit : init ∈ Set.range pts) :
    l.foldl (fun acc i ↦ op acc (pts i)) init ∈ Set.range pts := by
  induction l generalizing init with
  | nil => exact hinit
  | cons i tl ih =>
    apply ih
    dsimp only
    rcases hop init (pts i) with h | h
    · rw [h]; exact hinit
    · rw [h]; exact ⟨i, rfl⟩

private theorem foldl_pickMaxBy_ge {n : ℕ} (score : EuclideanSpace ℝ (Fin 2) → ℝ)
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (l : List (Fin n))
    (init : EuclideanSpace ℝ (Fin 2)) :
    score init ≤ score (l.foldl (fun acc i ↦ pickMaxBy score acc (pts i)) init) ∧
      ∀ i ∈ l, score (pts i) ≤ score (l.foldl (fun acc j ↦ pickMaxBy score acc (pts j)) init) := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | cons i tl ih =>
    obtain ⟨h1, h2⟩ := ih (pickMaxBy score init (pts i))
    refine ⟨(le_score_pickMaxBy_left score init (pts i)).trans h1, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact (le_score_pickMaxBy_right score init (pts j)).trans h1
    · exact h2 j hj'

private theorem foldl_pickMinBy_le {n : ℕ} (score : EuclideanSpace ℝ (Fin 2) → ℝ)
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (l : List (Fin n))
    (init : EuclideanSpace ℝ (Fin 2)) :
    score (l.foldl (fun acc i ↦ pickMinBy score acc (pts i)) init) ≤ score init ∧
      ∀ i ∈ l, score (l.foldl (fun acc j ↦ pickMinBy score acc (pts j)) init) ≤ score (pts i) := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | cons i tl ih =>
    obtain ⟨h1, h2⟩ := ih (pickMinBy score init (pts i))
    refine ⟨h1.trans (score_pickMinBy_le_left score init (pts i)), ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact h1.trans (score_pickMinBy_le_right score init (pts j))
    · exact h2 j hj'

/-- Stage 1 (`findingPolygon` in Algorithm 1, `main.tex:287`): compute the four axis-extreme points
and then the four points minimizing Manhattan distance to the four bounding-box corners. -/
noncomputable def findingPolygon {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (hn : 0 < n) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 8 :=
  let right := reducePoints (pickMaxBy fun p ↦ p 0) pts hn
  let top := reducePoints (pickMaxBy fun p ↦ p 1) pts hn
  let left := reducePoints (pickMinBy fun p ↦ p 0) pts hn
  let down := reducePoints (pickMinBy fun p ↦ p 1) pts hn
  let tr := mkPoint (right 0) (top 1)
  let tl := mkPoint (left 0) (top 1)
  let bl := mkPoint (left 0) (down 1)
  let br := mkPoint (right 0) (down 1)
  let c1 := reducePoints (pickMinBy fun p ↦ manhattanDist p tr) pts hn
  let c2 := reducePoints (pickMinBy fun p ↦ manhattanDist p tl) pts hn
  let c3 := reducePoints (pickMinBy fun p ↦ manhattanDist p bl) pts hn
  let c4 := reducePoints (pickMinBy fun p ↦ manhattanDist p br) pts hn
  ⟨![right, c1, top, c2, left, c3, down, c4]⟩

/-- Stage 1 (`findingPolygon`) satisfies the exact `IsManhattanOctagon` specification for every
nonempty finite array of planar points (Section 3.1, Algorithm 1). -/
theorem findingPolygon_isManhattanOctagon {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2))
    (hn : 0 < n) : IsManhattanOctagon (Set.range pts) (findingPolygon pts hn) := by
  have hmem0 : pts ⟨0, hn⟩ ∈ Set.range pts := ⟨⟨0, hn⟩, rfl⟩
  have hmax : ∀ (score : EuclideanSpace ℝ (Fin 2) → ℝ),
      reducePoints (pickMaxBy score) pts hn ∈ Set.range pts ∧
        ∀ p ∈ Set.range pts, score p ≤ score (reducePoints (pickMaxBy score) pts hn) := by
    intro score
    refine ⟨foldl_mem_range _ (pickMaxBy_mem score) pts _ _ hmem0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (foldl_pickMaxBy_ge score pts (List.finRange n) (pts ⟨0, hn⟩)).2 i (List.mem_finRange i)
  have hmin : ∀ (score : EuclideanSpace ℝ (Fin 2) → ℝ),
      reducePoints (pickMinBy score) pts hn ∈ Set.range pts ∧
        ∀ p ∈ Set.range pts, score (reducePoints (pickMinBy score) pts hn) ≤ score p := by
    intro score
    refine ⟨foldl_mem_range _ (pickMinBy_mem score) pts _ _ hmem0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (foldl_pickMinBy_le score pts (List.finRange n) (pts ⟨0, hn⟩)).2 i (List.mem_finRange i)
  constructor
  · intro k
    fin_cases k
    · exact (hmax fun p ↦ p 0).1
    · exact (hmin _).1
    · exact (hmax fun p ↦ p 1).1
    · exact (hmin _).1
    · exact (hmin fun p ↦ p 0).1
    · exact (hmin _).1
    · exact (hmin fun p ↦ p 1).1
    · exact (hmin _).1
  · exact (hmax fun p ↦ p 0).2
  · exact (hmax fun p ↦ p 1).2
  · exact (hmin fun p ↦ p 0).2
  · exact (hmin fun p ↦ p 1).2
  · exact (hmin fun p ↦ manhattanDist p (topRightCorner (findingPolygon pts hn))).2
  · exact (hmin fun p ↦ manhattanDist p (topLeftCorner (findingPolygon pts hn))).2
  · exact (hmin fun p ↦ manhattanDist p (bottomLeftCorner (findingPolygon pts hn))).2
  · exact (hmin fun p ↦ manhattanDist p (bottomRightCorner (findingPolygon pts hn))).2

/-! ### Stage 2a: Point-in-Octagon Classification & Filter Bit Vector (Section 3.2) -/

/-- Closed half-plane test for the counterclockwise octagon: `p` lies on the left (nonnegative
cross-product) side of all eight directed edges `oct k → oct (k + 1)`. -/
def inOctagonHalfPlanes (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ k : Fin 8, 0 ≤ cross2D (oct (k + 1) - oct k) (p - oct k)

theorem inOctagonHalfPlanes_iff (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8)
    (p : EuclideanSpace ℝ (Fin 2)) :
    inOctagonHalfPlanes oct p ↔ ∀ k : Fin 8, 0 ≤ cross2D (oct (k + 1) - oct k) (p - oct k) := by
  rfl

/-- Strict interior half-plane test for the counterclockwise octagon: `p` lies strictly on the left
side of all eight directed edges `oct k → oct (k + 1)`. -/
def strictlyInOctagonHalfPlanes (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ k : Fin 8, 0 < cross2D (oct (k + 1) - oct k) (p - oct k)

theorem strictlyInOctagonHalfPlanes_iff (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8)
    (p : EuclideanSpace ℝ (Fin 2)) :
    strictlyInOctagonHalfPlanes oct p ↔
      ∀ k : Fin 8, 0 < cross2D (oct (k + 1) - oct k) (p - oct k) := by
  rfl

/-- Candidate predicate for Stage 2a (Figure 1, Sections 3.2–3.3, `main.tex:263, 269`): a point is
retained as a convex-hull candidate iff it is one of the eight octagon vertices (red/green points)
or lies outside the closed octagon (black points); all other points inside the octagon (gray
points) are discarded. -/
def isCandidate (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ k : Fin 8, p = oct k) ∨ ¬ inOctagonHalfPlanes oct p

theorem isCandidate_iff (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8)
    (p : EuclideanSpace ℝ (Fin 2)) :
    isCandidate oct p ↔ (∃ k : Fin 8, p = oct k) ∨ ¬ inOctagonHalfPlanes oct p := by
  rfl

/-- Every octagon vertex is always retained as a candidate. -/
theorem isCandidate_vertex (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) (k : Fin 8) :
    isCandidate oct (oct k) :=
  Or.inl ⟨k, rfl⟩

/-- Strict-interior candidate predicate: retains every point not strictly inside the octagon. -/
def isStrictCandidate (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ¬ strictlyInOctagonHalfPlanes oct p

theorem isStrictCandidate_iff (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8)
    (p : EuclideanSpace ℝ (Fin 2)) :
    isStrictCandidate oct p ↔ ¬ strictlyInOctagonHalfPlanes oct p := by
  rfl

/-- Every candidate under `isCandidate` is also a candidate under `isStrictCandidate`. -/
theorem isCandidate_imp_isStrictCandidate {oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8}
    {p : EuclideanSpace ℝ (Fin 2)} (h : isCandidate oct p) : isStrictCandidate oct p := by
  intro hstrict
  rcases h with ⟨k, rfl⟩ | hout
  · have hk := hstrict k
    simp only [sub_self, cross2D_zero_right, lt_self_iff_false] at hk
  · exact hout fun k ↦ le_of_lt (hstrict k)

/-- Stage 2a (`buildingFilter` in Algorithm 1, `main.tex:288`): produce the `n`-bit candidate flag
vector marking candidate points as `true` (`1`) and discarded interior points as `false` (`0`). -/
noncomputable def buildingFilter {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2))
    (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) : Fin n → Bool := fun i ↦ by
  classical
  exact if isCandidate oct (pts i) then true else false

/-- Strict-interior variant of `buildingFilter`. -/
noncomputable def buildingStrictFilter {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2))
    (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) : Fin n → Bool := fun i ↦ by
  classical
  exact if isStrictCandidate oct (pts i) then true else false

theorem buildingFilter_eq_true_iff {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2))
    (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) (i : Fin n) :
    buildingFilter pts oct i = true ↔ isCandidate oct (pts i) := by
  classical
  unfold buildingFilter
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hf ↦ (by cases hf), fun hc ↦ absurd hc h⟩

theorem buildingStrictFilter_eq_true_iff {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2))
    (oct : Polygon (EuclideanSpace ℝ (Fin 2)) 8) (i : Fin n) :
    buildingStrictFilter pts oct i = true ↔ isStrictCandidate oct (pts i) := by
  classical
  unfold buildingStrictFilter
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hf ↦ (by cases hf), fun hc ↦ absurd hc h⟩

/-! ### Stage 2b: Exclusive Scan, Segmented Scan, and the Four Compaction Variants (Section 4) -/

/-- Convert a Boolean filter flag to a `0`/`1` natural number bit. -/
def flagBit {n : ℕ} (flag : Fin n → Bool) (i : Fin n) : ℕ :=
  if flag i then 1 else 0

@[simp]
theorem flagBit_eq_one_of_true {n : ℕ} {flag : Fin n → Bool} {i : Fin n} (h : flag i = true) :
    flagBit flag i = 1 := by
  simp [flagBit, h]

@[simp]
theorem flagBit_eq_zero_of_false {n : ℕ} {flag : Fin n → Bool} {i : Fin n} (h : flag i = false) :
    flagBit flag i = 0 := by
  simp [flagBit, h]

theorem flagBit_le_one {n : ℕ} (flag : Fin n → Bool) (i : Fin n) : flagBit flag i ≤ 1 := by
  unfold flagBit
  split_ifs <;> omega

/-- Exclusive prefix sum (scan) of the filter bit vector, built directly on `TauCeti.prefixSum`
(Section 4.1.1 & Variant #2 `thrust-scan`, `main.tex:306, 335`). -/
def exclusiveScan {n : ℕ} (flag : Fin n → Bool) (i : Fin n) : ℕ :=
  TauCeti.prefixSum i.val (flagBit flag)

theorem exclusiveScan_eq_prefixSum {n : ℕ} (flag : Fin n → Bool) (i : Fin n) :
    exclusiveScan flag i = TauCeti.prefixSum i.val (flagBit flag) := by
  rfl

/-- Total number `n' ≤ n` of retained candidate points (`d_num_selected_out`,
`main.tex:242, 357`). -/
def selectedCount {n : ℕ} (flag : Fin n → Bool) : ℕ :=
  TauCeti.prefixSum n (flagBit flag)

theorem selectedCount_eq_prefixSum {n : ℕ} (flag : Fin n → Bool) :
    selectedCount flag = TauCeti.prefixSum n (flagBit flag) := by
  rfl

/-- Number of segments of size `segSize` covering an array of length `n`. -/
def numSegments (n segSize : ℕ) : ℕ :=
  (n + segSize - 1) / segSize

theorem numSegments_eq (n segSize : ℕ) : numSegments n segSize = (n + segSize - 1) / segSize := by
  rfl

/-- Segmented exclusive scan (`segment[pos]` in Variant #1 `proposed-filter`, `main.tex:323–325`):
exclusive sum of flags within the segment of `pos` of length `segSize`. -/
def segmentedScan {n : ℕ} (flag : Fin n → Bool) (segSize : ℕ) (pos : Fin n) : ℕ :=
  ∑ j : Fin n with (pos.val / segSize) * segSize ≤ j.val ∧ j.val < pos.val, flagBit flag j

theorem segmentedScan_eq_sum {n : ℕ} (flag : Fin n → Bool) (segSize : ℕ) (pos : Fin n) :
    segmentedScan flag segSize pos =
      ∑ j : Fin n with (pos.val / segSize) * segSize ≤ j.val ∧ j.val < pos.val,
        flagBit flag j := by
  rfl

/-- Total number of `1`-flags inside segment `q` of length `segSize`. -/
def segmentTotal {n : ℕ} (flag : Fin n → Bool) (segSize q : ℕ) : ℕ :=
  ∑ j : Fin n with q * segSize ≤ j.val ∧ j.val < (q + 1) * segSize, flagBit flag j

theorem segmentTotal_eq_sum {n : ℕ} (flag : Fin n → Bool) (segSize q : ℕ) :
    segmentTotal flag segSize q =
      ∑ j : Fin n with q * segSize ≤ j.val ∧ j.val < (q + 1) * segSize, flagBit flag j := by
  rfl

/-- Global exclusive scan across segment totals (`global[q]` in Variant #1 `proposed-filter`,
`main.tex:324–325`). -/
def globalScan {n : ℕ} (flag : Fin n → Bool) (segSize q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range q, segmentTotal flag segSize k

theorem globalScan_eq_sum {n : ℕ} (flag : Fin n → Bool) (segSize q : ℕ) :
    globalScan flag segSize q = ∑ k ∈ Finset.range q, segmentTotal flag segSize k := by
  rfl

/-- Combined two-level scatter destination address `segment[pos] + global[pos / segSize]` from
Variant #1 `proposed-filter` (`main.tex:325`). -/
def segmentedGlobalAddr {n : ℕ} (flag : Fin n → Bool) (segSize : ℕ) (pos : Fin n) : ℕ :=
  segmentedScan flag segSize pos + globalScan flag segSize (pos.val / segSize)

theorem segmentedGlobalAddr_eq_add {n : ℕ} (flag : Fin n → Bool) (segSize : ℕ) (pos : Fin n) :
    segmentedGlobalAddr flag segSize pos =
      segmentedScan flag segSize pos + globalScan flag segSize (pos.val / segSize) := by
  rfl

/-- Parallel scatter compaction kernel: writes each selected element `pts i` (`flag i = true`) to
position `addr i` in an output array of length `m`. -/
def scatterCompact {α : Type*} {n m : ℕ} (pts : Fin n → α) (flag : Fin n → Bool)
    (addr : Fin n → ℕ) (default : α) : Fin m → α :=
  (List.finRange n).foldl
    (fun acc i ↦
      if flag i then
        if h : addr i < m then Function.update acc ⟨addr i, h⟩ (pts i) else acc
      else acc)
    (fun _ ↦ default)

/-- Congruence of `scatterCompact` in the destination address map `addr`. -/
theorem scatterCompact_congr_addr {α : Type*} {n m : ℕ} (pts : Fin n → α) (flag : Fin n → Bool)
    {addr₁ addr₂ : Fin n → ℕ} (haddr : ∀ i, flag i = true → addr₁ i = addr₂ i) (default : α) :
    scatterCompact pts flag addr₁ default =
      (scatterCompact pts flag addr₂ default : Fin m → α) := by
  unfold scatterCompact
  have hstep : ∀ (acc : Fin m → α) (i : Fin n),
      (if flag i then
          if h : addr₁ i < m then Function.update acc ⟨addr₁ i, h⟩ (pts i) else acc
        else acc) =
      (if flag i then
          if h : addr₂ i < m then Function.update acc ⟨addr₂ i, h⟩ (pts i) else acc
        else acc) := by
    intro acc i
    cases hfi : flag i
    · rfl
    · simp only [ite_true]
      rw [haddr i hfi]
  congr 1
  funext acc i
  exact hstep acc i

private theorem foldl_scatter_apply_of_all_eq {α : Type*} {n m : ℕ} (pts : Fin n → α)
    (flag : Fin n → Bool) (addr : Fin n → ℕ) (k : Fin m) (v : α) :
    ∀ (l : List (Fin n)) (init : Fin m → α),
      (∀ j ∈ l, flag j = true → addr j = k.val → pts j = v) →
      (init k = v ∨ ∃ i ∈ l, flag i = true ∧ addr i = k.val) →
      (l.foldl
        (fun acc j ↦
          if flag j then
            if h : addr j < m then Function.update acc ⟨addr j, h⟩ (pts j) else acc
          else acc)
        init) k = v := by
  intro l
  induction l with
  | nil =>
    intro init _ h
    rcases h with hinit | ⟨_, hm, _⟩
    · exact hinit
    · cases hm
  | cons a tl ih =>
    intro init hall hdisj
    rw [List.foldl_cons]
    refine ih _ (fun j hj ↦ hall j (List.mem_cons_of_mem a hj)) ?_
    by_cases hhit : flag a = true ∧ addr a = k.val
    · left
      obtain ⟨hfa, haa⟩ := hhit
      have hlt : addr a < m := haa ▸ k.isLt
      have hfin : (⟨addr a, hlt⟩ : Fin m) = k := Fin.ext haa
      simp only [hfa, ite_true, hlt, dite_true, hfin, Function.update_self]
      exact hall a List.mem_cons_self hfa haa
    · rcases hdisj with hinit | ⟨i, hi, hfi, hai⟩
      · left
        cases hfa : flag a
        · exact hinit
        · simp only [ite_true]
          split_ifs with hlt
          · have hneq : (⟨addr a, hlt⟩ : Fin m) ≠ k := by
              intro heq
              exact hhit ⟨hfa, congrArg Fin.val heq⟩
            rw [Function.update_of_ne hneq.symm]
            exact hinit
          · exact hinit
      · rcases List.mem_cons.mp hi with rfl | hitl
        · exact absurd ⟨hfi, hai⟩ hhit
        · exact Or.inr ⟨i, hitl, hfi, hai⟩

/-- If `i` is the unique selected index writing to slot `k`, then `scatterCompact` stores `pts i`
at position `k` (independently of `default`). -/
theorem scatterCompact_apply_eq {α : Type*} {n m : ℕ} (pts : Fin n → α) (flag : Fin n → Bool)
    (addr : Fin n → ℕ) (default : α) {i : Fin n} {k : Fin m}
    (hfi : flag i = true) (hai : addr i = k.val)
    (huniq : ∀ j : Fin n, flag j = true → addr j = k.val → j = i) :
    scatterCompact pts flag addr default k = pts i := by
  unfold scatterCompact
  exact foldl_scatter_apply_of_all_eq pts flag addr k (pts i) (List.finRange n) (fun _ ↦ default)
    (fun j _ hfj haj ↦ by rw [huniq j hfj haj])
    (Or.inr ⟨i, List.mem_finRange i, hfi, hai⟩)

/-- Variant #1 (`proposed-filter`, Section 4.1.1, `main.tex:300–327`): segmented tensor-core scan +
global CUDA scan + parallel scatter compaction. -/
def proposedFilterCompact {α : Type*} {n : ℕ} (pts : Fin n → α) (flag : Fin n → Bool)
    (segSize : ℕ) (default : α) : Fin (selectedCount flag) → α :=
  scatterCompact pts flag (segmentedGlobalAddr flag segSize) default

theorem proposedFilterCompact_eq_scatter {α : Type*} {n : ℕ} (pts : Fin n → α)
    (flag : Fin n → Bool) (segSize : ℕ) (default : α) :
    proposedFilterCompact pts flag segSize default =
      scatterCompact pts flag (segmentedGlobalAddr flag segSize) default := by
  rfl

/-- Variant #2 (`thrust-scan`, Section 4.2.1, `main.tex:334–335`): global exclusive scan +
parallel scatter compaction. -/
def thrustScanCompact {α : Type*} {n : ℕ} (pts : Fin n → α) (flag : Fin n → Bool)
    (default : α) : Fin (selectedCount flag) → α :=
  scatterCompact pts flag (exclusiveScan flag) default

theorem thrustScanCompact_eq_scatter {α : Type*} {n : ℕ} (pts : Fin n → α)
    (flag : Fin n → Bool) (default : α) :
    thrustScanCompact pts flag default =
      scatterCompact pts flag (exclusiveScan flag) default := by
  rfl

/-- Variant #3 (`thrust-copy`, Section 4.2.2, `main.tex:337–338`): order-preserving `copy_if`
compaction of elements marked `true`. -/
def thrustCopyCompact {α : Type*} {n : ℕ} (pts : Fin n → α) (flag : Fin n → Bool) : List α :=
  ((List.finRange n).filter flag).map pts

theorem thrustCopyCompact_eq_map_filter {α : Type*} {n : ℕ} (pts : Fin n → α)
    (flag : Fin n → Bool) :
    thrustCopyCompact pts flag = ((List.finRange n).filter flag).map pts := by
  rfl

/-- Output bundle for Variant #4 (`cub-flagged`, Section 4.3.1, `main.tex:356–357`): compact
sequence `out` (`d_out`) paired with selected item count `numSelected` (`d_num_selected_out`). -/
@[ext]
structure CubFlaggedResult (α : Type*) where
  /-- Compacted sequence of selected items (`d_out`). -/
  out : List α
  /-- Number of selected items (`d_num_selected_out`). -/
  numSelected : ℕ

/-- Variant #4 (`cub-flagged`, Section 4.3.1, `main.tex:356–357`): `DeviceSelect::Flagged`
compaction returning both `d_out` and `d_num_selected_out`. -/
def cubFlaggedCompact {α : Type*} {n : ℕ} (pts : Fin n → α) (flag : Fin n → Bool) :
    CubFlaggedResult α :=
  ⟨((List.finRange n).filter flag).map pts, selectedCount flag⟩

@[simp]
theorem cubFlaggedCompact_out {α : Type*} {n : ℕ} (pts : Fin n → α) (flag : Fin n → Bool) :
    (cubFlaggedCompact pts flag).out = thrustCopyCompact pts flag := by
  rfl

@[simp]
theorem cubFlaggedCompact_numSelected {α : Type*} {n : ℕ} (pts : Fin n → α)
    (flag : Fin n → Bool) :
    (cubFlaggedCompact pts flag).numSelected = selectedCount flag := by
  rfl

/-- Full preprocessing pipeline of Algorithm 1 (`main.tex:281–293`) returning the compacted list of
convex-hull candidate points. -/
noncomputable def filterPipeline {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (hn : 0 < n) :
    List (EuclideanSpace ℝ (Fin 2)) :=
  let oct := findingPolygon pts hn
  let flags := buildingFilter pts oct
  thrustCopyCompact pts flags

theorem filterPipeline_eq {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (hn : 0 < n) :
    filterPipeline pts hn =
      thrustCopyCompact pts (buildingFilter pts (findingPolygon pts hn)) := by
  rfl

end Papers.arxiv_2303_10581
