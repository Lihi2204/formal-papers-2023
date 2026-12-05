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

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2306_02559.AngleReduction
public import Papers.arxiv_2306_02559.Polyhedron
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Face Unfolding, Polyhedral Geodesics, Lemma 2.4, and Primitive Decomposition

This module formalizes Section 2 (Definition 2.3 `def_geodesics`, Lemma 2.4, Definition 2.7
primitive geodesics, and Definition 2.9 `problem_def`) together with the 2D complex local
coordinate frames and isometric face unfolding of Section 4 (Remark 4.4) of Kazuma Tateiri,
*Efficient Exact Enumeration of Single-Source Geodesics on a Non-Convex Polyhedron*
(`arXiv:2306.02559`).

## Main definitions

* `SimplicialPolyhedron.localApex`: 2D complex coordinates of `oppositeVertex e` in the local
  frame of directed edge `e` (Remark 4.4).
* `SimplicialPolyhedron.flipFrame`, `toNextEdgeFrame`, `toPrevEdgeFrame`, `unfoldToNext`,
  `unfoldToPrev`, `unfoldChain`: orientation-preserving 2D rigid motions unfolding adjacent
  triangular faces across an edge sequence `ℰ = (e₁, …, e_k)`.
* `SurfacePoint`: points on a simplicial polyhedron (vertices, edge points, face points).
* `StraightUnfoldedSegment`: straight geodesic segments across an unfolded edge sequence
  (Definition 2.3(1)).
* `VertexTransit`: vertex traversal with both side angles `≥ π` (Definition 2.3(2)).
* `Geodesic`: locally shortest paths on `P` (Definition 2.3 `def_geodesics`).
* `Geodesic.IsPrimitive`: primitive geodesics passing through no hyperbolic vertices
  (Definition 2.7).
* `BoundedGeodesics`: the target query set `G_{st}^R` of geodesics from `s` to `t` of length
  strictly less than `R` (Definition 2.9 `problem_def`).

## Main results

* `SimplicialPolyhedron.localApex_im_pos`, `dist_zero_localApex`, `dist_edgeLength_localApex`:
  congruence of the 2D local complex triangle with the 3D Euclidean triangle in `ℝ³`.
* `SimplicialPolyhedron.isometry_flipFrame`, `isometry_toNextEdgeFrame`,
  `isometry_toPrevEdgeFrame`, `isometry_unfoldChain`: face unfolding preserves Euclidean
  distances.
* `geodesic_not_pass_through_spherical`: **Lemma 2.4** — a geodesic never passes through any
  spherical vertex.
* `Geodesic.passesThroughVertex_euclidean_of_isPrimitive`: every interior vertex of a
  primitive geodesic is Euclidean.
* `Geodesic.decomposePrimitive`: every geodesic decomposes into primitive geodesics joined
  at hyperbolic vertices, with lengths summing to the total geodesic length.
-/

public section

namespace Papers.arxiv_2306_02559

open Complex EuclideanGeometry

namespace SimplicialPolyhedron

variable (P : SimplicialPolyhedron)

/-! ### Local 2D Complex Coordinates on a Face (Remark 4.4) -/

/-- The 2D complex coordinate of `oppositeVertex e` in the local coordinate system defined by
directed edge `e` (origin at `src e`, positive real axis along `e`, face `leftFace e` in the
upper half-plane `{z : ℂ | 0 ≤ z.im}`, matching Remark 4.4). -/
noncomputable def localApex (e : P.Edge) : ℂ :=
  (P.edgeLength (P.prevEdge e) : ℂ) *
    (Real.cos (P.cornerAngle (P.leftCorner e)) +
      Real.sin (P.cornerAngle (P.leftCorner e)) * Complex.I)

/-- The imaginary part of `localApex e` is strictly positive (Remark 4.4: interior of
`leftFace e` has strictly positive `y`-coordinate). -/
theorem localApex_im_pos (e : P.Edge) : 0 < (P.localApex e).im := by
  unfold localApex
  have hlen : 0 < P.edgeLength (P.prevEdge e) := P.edgeLength_pos (P.prevEdge e)
  have hsin : 0 < Real.sin (P.cornerAngle (P.leftCorner e)) :=
    Real.sin_pos_of_pos_of_lt_pi (P.cornerAngle_pos _) (P.cornerAngle_lt_pi _)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_mul, zero_add]
  exact mul_pos hlen hsin

/-- Distance from `0` (`src e`) to `localApex e` (`oppositeVertex e`) equals
`edgeLength (prevEdge e)`. -/
theorem dist_zero_localApex (e : P.Edge) :
    dist (0 : ℂ) (P.localApex e) = P.edgeLength (P.prevEdge e) := by
  rw [dist_zero_left]
  unfold localApex
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.edgeLength_nonneg _)]
  have hunit : ‖(Real.cos (P.cornerAngle (P.leftCorner e)) : ℂ) +
      (Real.sin (P.cornerAngle (P.leftCorner e)) : ℂ) * Complex.I‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  rw [hunit, mul_one]

/-- Distance from `(edgeLength e : ℂ)` (`tgt e`) to `localApex e` (`oppositeVertex e`) equals
`edgeLength (nextEdge e)` (by the Law of Cosines in `ℝ³`). -/
theorem dist_edgeLength_localApex (e : P.Edge) :
    dist (P.edgeLength e : ℂ) (P.localApex e) = P.edgeLength (P.nextEdge e) := by
  have hnn1 : 0 ≤ dist (P.edgeLength e : ℂ) (P.localApex e) := dist_nonneg
  have hnn2 : 0 ≤ P.edgeLength (P.nextEdge e) := P.edgeLength_nonneg _
  suffices hsq :
      dist (P.edgeLength e : ℂ) (P.localApex e) * dist (P.edgeLength e : ℂ) (P.localApex e) =
        P.edgeLength (P.nextEdge e) * P.edgeLength (P.nextEdge e) by
    nlinarith
  have hdist_sq : dist (P.edgeLength e : ℂ) (P.localApex e) *
      dist (P.edgeLength e : ℂ) (P.localApex e) =
      Complex.normSq ((P.edgeLength e : ℂ) - P.localApex e) := by
    rw [Complex.dist_eq, Complex.norm_def, Real.mul_self_sqrt (Complex.normSq_nonneg _)]
  rw [hdist_sq]
  set θ := P.cornerAngle (P.leftCorner e)
  set a := P.edgeLength e
  set b := P.edgeLength (P.prevEdge e)
  have hnsq : Complex.normSq ((a : ℂ) - P.localApex e) =
      a * a + b * b - 2 * a * b * Real.cos θ := by
    unfold localApex
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul, zero_add, zero_sub]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith [sq (Real.cos θ), sq (Real.sin θ)]
  rw [hnsq]
  have hcos :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (P.pos (P.oppositeVertex e)) (P.pos (P.src e)) (P.pos (P.tgt e))
  have hθ : θ = ∠ (P.pos (P.oppositeVertex e)) (P.pos (P.src e)) (P.pos (P.tgt e)) :=
    P.cornerAngle_leftCorner_eq e
  have hdb : dist (P.pos (P.oppositeVertex e)) (P.pos (P.src e)) = b :=
    (P.edgeLength_prevEdge_eq_dist e).symm
  have hda : dist (P.pos (P.tgt e)) (P.pos (P.src e)) = a := by
    rw [dist_comm, ← P.edgeLength_eq_dist e]
  have hdc : dist (P.pos (P.oppositeVertex e)) (P.pos (P.tgt e)) = P.edgeLength (P.nextEdge e) := by
    rw [dist_comm, ← P.edgeLength_nextEdge_eq_dist e]
  rw [hθ, ← hdb, ← hda, ← hdc]
  linarith

/-- Membership of a 2D local point `z : ℂ` in the closed triangle `leftFace e` with vertices
`0`, `(edgeLength e : ℂ)`, and `localApex e`. -/
def InTriangle (e : P.Edge) (z : ℂ) : Prop :=
  ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    z = (v : ℂ) * (P.edgeLength e : ℂ) + (w : ℂ) * P.localApex e

/-- Every point of `InTriangle e` lies in the upper half-plane `0 ≤ z.im`. -/
theorem inTriangle_im_nonneg {e : P.Edge} {z : ℂ} (hz : P.InTriangle e z) : 0 ≤ z.im := by
  obtain ⟨_, _, w, _, _, hw, _, rfl⟩ := hz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, add_zero, zero_add]
  exact mul_nonneg hw (P.localApex_im_pos e).le

/-- The origin `0` (`src e`) lies in `InTriangle e`. -/
theorem zero_mem_inTriangle (e : P.Edge) : P.InTriangle e 0 :=
  ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩

/-- The endpoint `(edgeLength e : ℂ)` (`tgt e`) lies in `InTriangle e`. -/
theorem edgeLength_mem_inTriangle (e : P.Edge) : P.InTriangle e (P.edgeLength e : ℂ) :=
  ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp⟩

/-- The apex `localApex e` (`oppositeVertex e`) lies in `InTriangle e`. -/
theorem localApex_mem_inTriangle (e : P.Edge) : P.InTriangle e (P.localApex e) :=
  ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩

/-- Any point on the edge segment `[0, edgeLength e]` lies in `InTriangle e`. -/
theorem ofReal_mem_inTriangle {e : P.Edge} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ P.edgeLength e) :
    P.InTriangle e (t : ℂ) := by
  have hlen : 0 < P.edgeLength e := P.edgeLength_pos e
  refine ⟨1 - t / P.edgeLength e, t / P.edgeLength e, 0,
    sub_nonneg.mpr ((div_le_one hlen).mpr ht1), div_nonneg ht0 hlen.le, le_rfl, by ring, ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_div]
  have hne : (P.edgeLength e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlen)
  field_simp [hne]

/-! ### Orientation-Preserving 2D Rigid Unfolding Transforms (Remark 4.4, Section 5.2) -/

/-- Flip across directed edge `e` into the local frame of `rev e`: maps `0 ↦ edgeLength e`,
`edgeLength e ↦ 0`, and reflects the upper half-plane `{Im ≥ 0}` to `{Im ≤ 0}` by a 180°
rotation around the midpoint of `e`. -/
noncomputable def flipFrame (e : P.Edge) (z : ℂ) : ℂ :=
  (P.edgeLength e : ℂ) - z

/-- Unit direction vector of `nextEdge e` in `e`'s local complex frame. -/
noncomputable def nextEdgeDir (e : P.Edge) : ℂ :=
  (P.localApex e - (P.edgeLength e : ℂ)) / (P.edgeLength (P.nextEdge e) : ℂ)

/-- Unit direction vector of `prevEdge e` in `e`'s local complex frame. -/
noncomputable def prevEdgeDir (e : P.Edge) : ℂ :=
  (-P.localApex e) / (P.edgeLength (P.prevEdge e) : ℂ)

/-- `nextEdgeDir e` has unit modulus. -/
theorem norm_nextEdgeDir (e : P.Edge) : ‖P.nextEdgeDir e‖ = 1 := by
  unfold nextEdgeDir
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (P.edgeLength_nonneg _)]
  have hdist : ‖P.localApex e - (P.edgeLength e : ℂ)‖ = P.edgeLength (P.nextEdge e) := by
    rw [← dist_eq_norm, dist_comm]
    exact P.dist_edgeLength_localApex e
  rw [hdist, div_self (ne_of_gt (P.edgeLength_pos _))]

/-- `prevEdgeDir e` has unit modulus. -/
theorem norm_prevEdgeDir (e : P.Edge) : ‖P.prevEdgeDir e‖ = 1 := by
  unfold prevEdgeDir
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (P.edgeLength_nonneg _)]
  have hdist : ‖P.localApex e‖ = P.edgeLength (P.prevEdge e) := by
    rw [← dist_zero_left]
    exact P.dist_zero_localApex e
  rw [hdist, div_self (ne_of_gt (P.edgeLength_pos _))]

/-- Rigid coordinate change within `leftFace e` from `e`'s frame to `nextEdge e`'s frame
(2D rotation + translation via complex multiplication and subtraction, Remark 4.4). -/
noncomputable def toNextEdgeFrame (e : P.Edge) (z : ℂ) : ℂ :=
  star (P.nextEdgeDir e) * (z - (P.edgeLength e : ℂ))

/-- Rigid coordinate change within `leftFace e` from `e`'s frame to `prevEdge e`'s frame. -/
noncomputable def toPrevEdgeFrame (e : P.Edge) (z : ℂ) : ℂ :=
  star (P.prevEdgeDir e) * (z - P.localApex e)

/-- Unfolding transformation crossing `e` into `leftFace (rev e)` expressed in the local frame
of `nextEdge (rev e)`. -/
noncomputable def unfoldToNext (e : P.Edge) (z : ℂ) : ℂ :=
  P.toNextEdgeFrame (P.rev e) (P.flipFrame e z)

/-- Unfolding transformation crossing `e` into `leftFace (rev e)` expressed in the local frame
of `prevEdge (rev e)`. -/
noncomputable def unfoldToPrev (e : P.Edge) (z : ℂ) : ℂ :=
  P.toPrevEdgeFrame (P.rev e) (P.flipFrame e z)

/-- `flipFrame e` is a Euclidean isometry on `ℂ`. -/
theorem isometry_flipFrame (e : P.Edge) : Isometry (P.flipFrame e) := by
  rw [isometry_iff_dist_eq]
  intro z w
  unfold flipFrame
  rw [dist_eq_norm, dist_eq_norm]
  have : ((P.edgeLength e : ℂ) - z) - ((P.edgeLength e : ℂ) - w) = -(z - w) := by ring
  rw [this, norm_neg]

/-- `toNextEdgeFrame e` is a Euclidean isometry on `ℂ`. -/
theorem isometry_toNextEdgeFrame (e : P.Edge) : Isometry (P.toNextEdgeFrame e) := by
  rw [isometry_iff_dist_eq]
  intro z w
  unfold toNextEdgeFrame
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_star, P.norm_nextEdgeDir, one_mul]
  congr 1; ring

/-- `toPrevEdgeFrame e` is a Euclidean isometry on `ℂ`. -/
theorem isometry_toPrevEdgeFrame (e : P.Edge) : Isometry (P.toPrevEdgeFrame e) := by
  rw [isometry_iff_dist_eq]
  intro z w
  unfold toPrevEdgeFrame
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_star, P.norm_prevEdgeDir, one_mul]
  congr 1; ring

/-- `unfoldToNext e` is a Euclidean isometry on `ℂ`. -/
theorem isometry_unfoldToNext (e : P.Edge) : Isometry (P.unfoldToNext e) :=
  (P.isometry_toNextEdgeFrame (P.rev e)).comp (P.isometry_flipFrame e)

/-- `unfoldToPrev e` is a Euclidean isometry on `ℂ`. -/
theorem isometry_unfoldToPrev (e : P.Edge) : Isometry (P.unfoldToPrev e) :=
  (P.isometry_toPrevEdgeFrame (P.rev e)).comp (P.isometry_flipFrame e)

/-- `toNextEdgeFrame e` sends `tgt e` to `0`. -/
@[simp] theorem toNextEdgeFrame_edgeLength (e : P.Edge) :
    P.toNextEdgeFrame e (P.edgeLength e : ℂ) = 0 := by
  unfold toNextEdgeFrame; simp

/-- `toNextEdgeFrame e` sends `localApex e` to `(edgeLength (nextEdge e) : ℂ)`. -/
@[simp] theorem toNextEdgeFrame_localApex (e : P.Edge) :
    P.toNextEdgeFrame e (P.localApex e) = (P.edgeLength (P.nextEdge e) : ℂ) := by
  unfold toNextEdgeFrame nextEdgeDir
  have hlen : (P.edgeLength (P.nextEdge e) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (P.edgeLength_pos _))
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
    Complex.conj_mul']
  have hnorm : ‖P.localApex e - (P.edgeLength e : ℂ)‖ = P.edgeLength (P.nextEdge e) := by
    rw [← dist_eq_norm, dist_comm]
    exact P.dist_edgeLength_localApex e
  rw [hnorm, sq]
  exact mul_div_cancel_left₀ _ hlen

/-- `toNextEdgeFrame e` sends `0` (`src e`) into the strict upper half-plane. -/
theorem toNextEdgeFrame_zero_im_pos (e : P.Edge) : 0 < (P.toNextEdgeFrame e 0).im := by
  unfold toNextEdgeFrame nextEdgeDir
  have hlen_e : 0 < P.edgeLength e := P.edgeLength_pos e
  have hlen_n : 0 < P.edgeLength (P.nextEdge e) := P.edgeLength_pos (P.nextEdge e)
  have hapex : 0 < (P.localApex e).im := P.localApex_im_pos e
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, zero_sub, div_mul_eq_mul_div,
    Complex.div_ofReal_im]
  apply div_pos _ hlen_n
  simp only [map_sub, Complex.conj_ofReal, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, sub_zero, neg_zero, mul_zero, zero_add]
  nlinarith

/-- `toPrevEdgeFrame e` sends `localApex e` to `0`. -/
@[simp] theorem toPrevEdgeFrame_localApex (e : P.Edge) :
    P.toPrevEdgeFrame e (P.localApex e) = 0 := by
  unfold toPrevEdgeFrame; simp

/-- `toPrevEdgeFrame e` sends `0` to `(edgeLength (prevEdge e) : ℂ)`. -/
@[simp] theorem toPrevEdgeFrame_zero (e : P.Edge) :
    P.toPrevEdgeFrame e 0 = (P.edgeLength (P.prevEdge e) : ℂ) := by
  unfold toPrevEdgeFrame prevEdgeDir
  have hlen : (P.edgeLength (P.prevEdge e) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (P.edgeLength_pos _))
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, zero_sub, div_mul_eq_mul_div,
    map_neg, neg_mul_neg, Complex.conj_mul']
  have hnorm : ‖P.localApex e‖ = P.edgeLength (P.prevEdge e) := by
    rw [← dist_zero_left]; exact P.dist_zero_localApex e
  rw [hnorm, sq]
  exact mul_div_cancel_left₀ _ hlen

/-- `toPrevEdgeFrame e` sends `(edgeLength e : ℂ)` into the strict upper half-plane. -/
theorem toPrevEdgeFrame_edgeLength_im_pos (e : P.Edge) :
    0 < (P.toPrevEdgeFrame e (P.edgeLength e : ℂ)).im := by
  unfold toPrevEdgeFrame prevEdgeDir
  have hlen_e : 0 < P.edgeLength e := P.edgeLength_pos e
  have hlen_p : 0 < P.edgeLength (P.prevEdge e) := P.edgeLength_pos (P.prevEdge e)
  have hapex : 0 < (P.localApex e).im := P.localApex_im_pos e
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
    Complex.div_ofReal_im]
  apply div_pos _ hlen_p
  simp only [map_neg, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_sub]
  nlinarith

/-- Real part of `flipFrame e z`. -/
@[simp] theorem flipFrame_re (e : P.Edge) (z : ℂ) :
    (P.flipFrame e z).re = P.edgeLength e - z.re := by
  unfold flipFrame; simp

/-- Imaginary part of `flipFrame e z`. -/
@[simp] theorem flipFrame_im (e : P.Edge) (z : ℂ) :
    (P.flipFrame e z).im = -z.im := by
  unfold flipFrame; simp

/-- `unfoldToNext` equals `toNextEdgeFrame (rev e)` composed with `flipFrame e`. -/
theorem unfoldToNext_eq (e : P.Edge) (z : ℂ) :
    P.unfoldToNext e z = P.toNextEdgeFrame (P.rev e) (P.flipFrame e z) := by rfl

/-- `unfoldToPrev` equals `toPrevEdgeFrame (rev e)` composed with `flipFrame e`. -/
theorem unfoldToPrev_eq (e : P.Edge) (z : ℂ) :
    P.unfoldToPrev e z = P.toPrevEdgeFrame (P.rev e) (P.flipFrame e z) := by rfl

/-- Exact imaginary part of `toNextEdgeFrame e z`. -/
theorem toNextEdgeFrame_im (e : P.Edge) (z : ℂ) :
    (P.toNextEdgeFrame e z).im =
      (((P.localApex e).re - P.edgeLength e) * z.im -
        (P.localApex e).im * (z.re - P.edgeLength e)) / P.edgeLength (P.nextEdge e) := by
  unfold toNextEdgeFrame nextEdgeDir
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
    Complex.div_ofReal_im]
  congr 1
  simp only [map_sub, Complex.conj_ofReal, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

/-- Exact imaginary part of `toPrevEdgeFrame e z`. -/
theorem toPrevEdgeFrame_im (e : P.Edge) (z : ℂ) :
    (P.toPrevEdgeFrame e z).im =
      ((P.localApex e).im * z.re - (P.localApex e).re * z.im) / P.edgeLength (P.prevEdge e) := by
  unfold toPrevEdgeFrame prevEdgeDir
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
    Complex.div_ofReal_im]
  congr 1
  simp only [map_neg, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

/-- `toNextEdgeFrame e` preserves affine combinations `((1 - t) : ℂ) * z + (t : ℂ) * w`. -/
theorem toNextEdgeFrame_affine (e : P.Edge) (t : ℝ) (z w : ℂ) :
    P.toNextEdgeFrame e (((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w) =
      ((1 - t : ℝ) : ℂ) * P.toNextEdgeFrame e z + (t : ℂ) * P.toNextEdgeFrame e w := by
  unfold toNextEdgeFrame
  push_cast
  ring

/-- `toPrevEdgeFrame e` preserves affine combinations `((1 - t) : ℂ) * z + (t : ℂ) * w`. -/
theorem toPrevEdgeFrame_affine (e : P.Edge) (t : ℝ) (z w : ℂ) :
    P.toPrevEdgeFrame e (((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w) =
      ((1 - t : ℝ) : ℂ) * P.toPrevEdgeFrame e z + (t : ℂ) * P.toPrevEdgeFrame e w := by
  unfold toPrevEdgeFrame
  push_cast
  ring

/-- One step of unfolding across a directed edge `e` onto either opposite edge (`next` or
`prev`) of the adjacent triangle `leftFace (rev e)`. -/
inductive UnfoldSide
  | next
  | prev
  deriving DecidableEq

/-- The target opposite edge of an unfolding step across `e`. -/
noncomputable def stepTarget (e : P.Edge) : UnfoldSide → P.Edge
  | .next => P.nextEdge (P.rev e)
  | .prev => P.prevEdge (P.rev e)

/-- The 2D rigid unfolding transformation across `e` for a chosen `UnfoldSide`. -/
noncomputable def stepTransform (e : P.Edge) : UnfoldSide → ℂ → ℂ
  | .next => P.unfoldToNext e
  | .prev => P.unfoldToPrev e

/-- Every single unfolding step is a Euclidean isometry. -/
theorem isometry_stepTransform (e : P.Edge) (s : UnfoldSide) :
    Isometry (P.stepTransform e s) := by
  cases s with
  | next => exact P.isometry_unfoldToNext e
  | prev => exact P.isometry_unfoldToPrev e

/-- Sequence of unfolding steps starting from directed edge `e`, returning the final directed
edge and the composed 2D Euclidean unfolding map. -/
@[expose] noncomputable def unfoldChainEdge : P.Edge → List UnfoldSide → P.Edge
  | e, [] => e
  | e, s :: ss => unfoldChainEdge (P.stepTarget e s) ss

/-- Composed 2D unfolding transformation along a sequence of unfolding steps. -/
noncomputable def unfoldChain : P.Edge → List UnfoldSide → ℂ → ℂ
  | _, [], z => z
  | e, s :: ss, z => unfoldChain (P.stepTarget e s) ss (P.stepTransform e s z)

/-- Unfolding along any edge sequence is a Euclidean isometry on `ℂ` (preserving all segment
lengths and straight lines). -/
theorem isometry_unfoldChain (e : P.Edge) (ss : List UnfoldSide) :
    Isometry (P.unfoldChain e ss) := by
  induction ss generalizing e with
  | nil =>
    have h : P.unfoldChain e [] = id := rfl
    rw [h]
    exact isometry_id
  | cons s ss ih =>
    have h : P.unfoldChain e (s :: ss) =
        P.unfoldChain (P.stepTarget e s) ss ∘ P.stepTransform e s := rfl
    rw [h]
    exact (ih (P.stepTarget e s)).comp (P.isometry_stepTransform e s)

end SimplicialPolyhedron

/-! ### Surface Points, Geodesics (Def. 2.3), Lemma 2.4, and Primitive Geodesics (Def. 2.7) -/

/-- A point on the simplicial polyhedral surface `P`: a vertex, an interior point on a
directed edge, or a point in a triangular face expressed in local 2D coordinates. -/
inductive SurfacePoint (P : SimplicialPolyhedron)
  | vertex (v : P.Vertex)
  | onEdge (e : P.Edge) (t : ℝ) (ht : 0 < t ∧ t < P.edgeLength e)
  | inFace (e : P.Edge) (z : ℂ) (hz : P.InTriangle e z)

/-- The 2D coordinate of a `SurfacePoint` located in `leftFace e`. -/
def SurfacePoint.HasLocalCoord {P : SimplicialPolyhedron} (e : P.Edge) (z : ℂ) :
    SurfacePoint P → Prop
  | .vertex v =>
      (v = P.src e ∧ z = 0) ∨
      (v = P.tgt e ∧ z = (P.edgeLength e : ℂ)) ∨
      (v = P.oppositeVertex e ∧ z = P.localApex e)
  | .onEdge e' t _ =>
      (e' = e ∧ z = (t : ℂ)) ∨
      (e' = P.rev e ∧ z = ((P.edgeLength e - t) : ℂ))
  | .inFace e' z' _ => e' = e ∧ z = z'

/-- A straight unfolded segment across an edge sequence `ℰ` (Definition 2.3(1)):
starts at `startPoint` in `leftFace startEdge`, unfolds across the edge sequence `sides` to
`endEdge`, and forms a Euclidean line segment in the unfolded plane crossing each intermediate
edge in its interior. -/
structure StraightUnfoldedSegment (P : SimplicialPolyhedron) where
  /-- Initial reference directed edge whose left face contains the start point. -/
  startEdge : P.Edge
  /-- Local 2D coordinate of the start point in `startEdge`'s frame. -/
  startCoord : ℂ
  /-- The start point lies in the closed triangle `leftFace startEdge`. -/
  startCoord_mem : P.InTriangle startEdge startCoord
  /-- The surface point at the start of the segment. -/
  startPoint : SurfacePoint P
  /-- Consistency of `startPoint` and `startCoord`. -/
  startPoint_coord : startPoint.HasLocalCoord startEdge startCoord
  /-- Sequence of edges crossed by the segment. -/
  sides : List SimplicialPolyhedron.UnfoldSide
  /-- Local 2D coordinate of the end point in the final edge's frame. -/
  endCoord : ℂ
  /-- The end point lies in the closed final triangle. -/
  endCoord_mem : P.InTriangle (P.unfoldChainEdge startEdge sides) endCoord
  /-- The surface point at the end of the segment. -/
  endPoint : SurfacePoint P
  /-- Consistency of `endPoint` and `endCoord`. -/
  endPoint_coord : endPoint.HasLocalCoord (P.unfoldChainEdge startEdge sides) endCoord
  /-- Crossing parameters along the unfolded straight segment: for each step `k`, the point at
  parameter `λ_k ∈ (0, 1)` lies strictly inside the `k`-th crossed edge, with strictly
  increasing parameters along the segment. -/
  crossingParams : List ℝ
  /-- One crossing parameter per crossed edge. -/
  crossingParams_length : crossingParams.length = sides.length
  /-- Crossing parameters are strictly increasing inside `(0, 1)`. -/
  crossingParams_ordered :
    (∀ t ∈ crossingParams, 0 < t ∧ t < 1) ∧ crossingParams.Pairwise (· < ·)
  /-- At each crossed edge, the unfolded straight segment intersects that edge strictly inside
  `(0, edgeLength)`. -/
  crosses_edges : ∀ (k : Fin sides.length),
    let e_k := P.unfoldChainEdge startEdge (sides.take k.val)
    let p_k := P.unfoldChain startEdge (sides.take k.val) startCoord
    let uStart := P.unfoldChain startEdge sides startCoord
    let q_end := (1 - crossingParams.get ⟨k.val, by rw [crossingParams_length]; exact k.isLt⟩) •
      uStart + crossingParams.get ⟨k.val, by rw [crossingParams_length]; exact k.isLt⟩ • endCoord
    ∃ x : ℝ, 0 < x ∧ x < P.edgeLength e_k ∧
      P.unfoldChain e_k (sides.drop k.val) (x : ℂ) = q_end ∧
      dist p_k (x : ℂ) =
        crossingParams.get ⟨k.val, by rw [crossingParams_length]; exact k.isLt⟩ *
          dist uStart endCoord

/-- The Euclidean length of a straight unfolded segment equals the distance between its
unfolded endpoints (Definition 2.3(1), Section 4). -/
noncomputable def StraightUnfoldedSegment.length {P : SimplicialPolyhedron}
    (seg : StraightUnfoldedSegment P) : ℝ :=
  dist (P.unfoldChain seg.startEdge seg.sides seg.startCoord) seg.endCoord

/-- The length of every straight unfolded segment is nonnegative. -/
theorem StraightUnfoldedSegment.length_nonneg {P : SimplicialPolyhedron}
    (seg : StraightUnfoldedSegment P) : 0 ≤ seg.length :=
  dist_nonneg

/-- A vertex `src e` has local coordinate `0` in `e`'s frame. -/
theorem SurfacePoint.hasLocalCoord_vertex_src {P : SimplicialPolyhedron} (e : P.Edge) :
    (SurfacePoint.vertex (P.src e)).HasLocalCoord e 0 :=
  Or.inl ⟨rfl, rfl⟩

/-- A vertex `tgt e` has local coordinate `(edgeLength e : ℂ)` in `e`'s frame. -/
theorem SurfacePoint.hasLocalCoord_vertex_tgt {P : SimplicialPolyhedron} (e : P.Edge) :
    (SurfacePoint.vertex (P.tgt e)).HasLocalCoord e (P.edgeLength e : ℂ) :=
  Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- A single-face straight segment between two points in `leftFace e` crosses zero edges
and has length equal to their Euclidean distance in `e`'s local 2D frame. -/
@[expose] def StraightUnfoldedSegment.inSingleFace {P : SimplicialPolyhedron} (e : P.Edge)
    {s t : SurfacePoint P} {z₁ z₂ : ℂ}
    (hz₁ : P.InTriangle e z₁) (hs : s.HasLocalCoord e z₁)
    (hz₂ : P.InTriangle e z₂) (ht : t.HasLocalCoord e z₂) :
    StraightUnfoldedSegment P where
  startEdge := e
  startCoord := z₁
  startCoord_mem := hz₁
  startPoint := s
  startPoint_coord := hs
  sides := []
  endCoord := z₂
  endCoord_mem := hz₂
  endPoint := t
  endPoint_coord := ht
  crossingParams := []
  crossingParams_length := rfl
  crossingParams_ordered := ⟨by simp, List.Pairwise.nil⟩
  crosses_edges := fun k => Fin.elim0 k

/-- The length of a single-face straight segment equals `dist z₁ z₂`. -/
theorem StraightUnfoldedSegment.length_inSingleFace {P : SimplicialPolyhedron} (e : P.Edge)
    {s t : SurfacePoint P} {z₁ z₂ : ℂ}
    (hz₁ : P.InTriangle e z₁) (hs : s.HasLocalCoord e z₁)
    (hz₂ : P.InTriangle e z₂) (ht : t.HasLocalCoord e z₂) :
    (StraightUnfoldedSegment.inSingleFace e hz₁ hs hz₂ ht).length = dist z₁ z₂ := by
  rfl

/-- A geodesic vertex traversal at an interior vertex `v` (Definition 2.3(2), Figure 2):
both side angles `leftAngle` and `rightAngle` made by the geodesic at `v` (measured along the
incident faces) are at least `π` and sum to the total angle `τ(v)`. -/
structure VertexTransit (P : SimplicialPolyhedron) where
  /-- The interior vertex traversed by the geodesic. -/
  vertex : P.Vertex
  /-- Incoming direction angle at `vertex` (relative to the fixed reference edge `e_v`). -/
  incomingAngle : ℝ
  /-- Outgoing direction angle at `vertex` (relative to `e_v`). -/
  outgoingAngle : ℝ
  /-- Angle on one side of the geodesic at `vertex`. -/
  leftAngle : ℝ
  /-- Angle on the other side of the geodesic at `vertex`. -/
  rightAngle : ℝ
  /-- Definition 2.3(2): angle on the left side is at least `π`. -/
  leftAngle_ge_pi : Real.pi ≤ leftAngle
  /-- Definition 2.3(2): angle on the right side is at least `π`. -/
  rightAngle_ge_pi : Real.pi ≤ rightAngle
  /-- The two side angles partition the total angle `τ(v)` around `vertex`. -/
  angle_sum_eq : leftAngle + rightAngle = P.totalAngle vertex
  /-- Angular relation between incoming and outgoing directions modulo `τ(v)`. -/
  angle_diff_mod : ∃ k : ℤ, outgoingAngle + k * P.totalAngle vertex = incomingAngle + leftAngle

/-- Every `VertexTransit` satisfies circular angle connectability `Connectable (τ v) α_in α_out`. -/
theorem VertexTransit.connectable {P : SimplicialPolyhedron} (tr : VertexTransit P) :
    Connectable (P.totalAngle tr.vertex) tr.incomingAngle tr.outgoingAngle := by
  rw [connectable_iff_side_angles]
  exact ⟨tr.leftAngle, tr.rightAngle, tr.leftAngle_ge_pi, tr.rightAngle_ge_pi,
    tr.angle_sum_eq, tr.angle_diff_mod⟩

/-- A vertex traversed by a geodesic has total angle `τ(v) ≥ 2π`. -/
theorem VertexTransit.two_pi_le_totalAngle {P : SimplicialPolyhedron} (tr : VertexTransit P) :
    2 * Real.pi ≤ P.totalAngle tr.vertex := by
  linarith [tr.leftAngle_ge_pi, tr.rightAngle_ge_pi, tr.angle_sum_eq]

/-- A geodesic on a simplicial polyhedron `P` from `s` to `t` (Definition 2.3 `def_geodesics`,
`main.tex:126–144`): a nonempty chain of straight unfolded segments joined at interior
vertices satisfying the `≥ π` both-sides angle condition. -/
inductive Geodesic (P : SimplicialPolyhedron) : SurfacePoint P → SurfacePoint P → Type
  | single (seg : StraightUnfoldedSegment P) : Geodesic P seg.startPoint seg.endPoint
  | cons (seg : StraightUnfoldedSegment P) (tr : VertexTransit P)
      {t : SurfacePoint P} (rest : Geodesic P (SurfacePoint.vertex tr.vertex) t)
      (hseg_end : seg.endPoint = SurfacePoint.vertex tr.vertex) :
      Geodesic P seg.startPoint t

/-- Total length of a geodesic (sum of Euclidean lengths of its unfolded segments). -/
noncomputable def Geodesic.length {P : SimplicialPolyhedron} {s t : SurfacePoint P} :
    Geodesic P s t → ℝ
  | .single seg => seg.length
  | .cons seg _ rest _ => seg.length + rest.length

@[simp]
theorem Geodesic.length_single {P : SimplicialPolyhedron} (seg : StraightUnfoldedSegment P) :
    (Geodesic.single seg).length = seg.length := by rfl

@[simp]
theorem Geodesic.length_cons {P : SimplicialPolyhedron} (seg : StraightUnfoldedSegment P)
    (tr : VertexTransit P) {t : SurfacePoint P}
    (rest : Geodesic P (SurfacePoint.vertex tr.vertex) t)
    (hseg_end : seg.endPoint = SurfacePoint.vertex tr.vertex) :
    (Geodesic.cons seg tr rest hseg_end).length = seg.length + rest.length := by rfl

/-- Every geodesic has nonnegative total length. -/
theorem Geodesic.length_nonneg {P : SimplicialPolyhedron} {s t : SurfacePoint P}
    (γ : Geodesic P s t) : 0 ≤ γ.length := by
  induction γ with
  | single seg => exact seg.length_nonneg
  | cons seg _ _ _ ih => exact add_nonneg seg.length_nonneg ih

/-- The list of interior vertices traversed by a geodesic `γ`. -/
def Geodesic.interiorVertices {P : SimplicialPolyhedron} {s t : SurfacePoint P} :
    Geodesic P s t → List P.Vertex
  | .single _ => []
  | .cons _ tr rest _ => tr.vertex :: rest.interiorVertices

/-- Predicate asserting that geodesic `γ` passes through vertex `v` as an interior vertex. -/
def Geodesic.PassesThroughVertex {P : SimplicialPolyhedron} {s t : SurfacePoint P}
    (γ : Geodesic P s t) (v : P.Vertex) : Prop :=
  v ∈ γ.interiorVertices

theorem Geodesic.passesThroughVertex_cons_head {P : SimplicialPolyhedron}
    (seg : StraightUnfoldedSegment P) (tr : VertexTransit P) {t : SurfacePoint P}
    (rest : Geodesic P (SurfacePoint.vertex tr.vertex) t)
    (hseg_end : seg.endPoint = SurfacePoint.vertex tr.vertex) :
    (Geodesic.cons seg tr rest hseg_end).PassesThroughVertex tr.vertex :=
  List.mem_cons_self ..

/-- **Lemma 2.4 (`main.tex:177–182`)**: A geodesic never passes through any spherical vertex. -/
theorem geodesic_not_pass_through_spherical {P : SimplicialPolyhedron} {s t : SurfacePoint P}
    (γ : Geodesic P s t) {v : P.Vertex} (hv : γ.PassesThroughVertex v) : ¬ P.IsSpherical v := by
  induction γ with
  | single _ =>
    simp [Geodesic.PassesThroughVertex, Geodesic.interiorVertices] at hv
  | cons _ tr rest _ ih =>
    simp only [Geodesic.PassesThroughVertex, Geodesic.interiorVertices, List.mem_cons] at hv
    rcases hv with rfl | hv_rest
    · intro hsph
      have hge := tr.two_pi_le_totalAngle
      rw [SimplicialPolyhedron.isSpherical_iff] at hsph
      linarith
    · exact ih hv_rest

/-- **Definition 2.7 (`main.tex:209–211`)**: A geodesic passing through no hyperbolic vertices
is called a *primitive geodesic*. (Its endpoints may still be hyperbolic vertices, Remark 2.8.) -/
def Geodesic.IsPrimitive {P : SimplicialPolyhedron} {s t : SurfacePoint P}
    (γ : Geodesic P s t) : Prop :=
  ∀ v : P.Vertex, γ.PassesThroughVertex v → ¬ P.IsHyperbolic v

/-- Every single straight unfolded segment is a primitive geodesic. -/
theorem Geodesic.isPrimitive_single {P : SimplicialPolyhedron}
    (seg : StraightUnfoldedSegment P) : (Geodesic.single seg).IsPrimitive := by
  intro v hv
  simp [Geodesic.PassesThroughVertex, Geodesic.interiorVertices] at hv

/-- Every interior vertex traversed by a primitive geodesic must be Euclidean (combining
Lemma 2.4 and Definition 2.7). -/
theorem Geodesic.passesThroughVertex_euclidean_of_isPrimitive {P : SimplicialPolyhedron}
    {s t : SurfacePoint P} {γ : Geodesic P s t} (hprim : γ.IsPrimitive) {v : P.Vertex}
    (hv : γ.PassesThroughVertex v) : P.IsEuclidean v := by
  have hnotSph := geodesic_not_pass_through_spherical γ hv
  have hnotHyp := hprim v hv
  rcases P.vertex_classification_trichotomy v with ⟨hs, _, _⟩ | ⟨_, he, _⟩ | ⟨_, _, hh⟩
  · exact absurd hs hnotSph
  · exact he
  · exact absurd hh hnotHyp

/-- A decomposition of a geodesic from `s` to `t` into a nonempty sequence of primitive
geodesics meeting at hyperbolic vertices (`main.tex:207, 265`). -/
inductive PrimitiveChain (P : SimplicialPolyhedron) : SurfacePoint P → SurfacePoint P → Type
  | single {s t : SurfacePoint P} (g : Geodesic P s t) (hprim : g.IsPrimitive) :
      PrimitiveChain P s t
  | cons {s t : SurfacePoint P} (v : P.Vertex) (hhyp : P.IsHyperbolic v)
      (g : Geodesic P s (SurfacePoint.vertex v)) (hprim : g.IsPrimitive)
      (rest : PrimitiveChain P (SurfacePoint.vertex v) t) :
      PrimitiveChain P s t

/-- Total length of a `PrimitiveChain` (sum of lengths of its primitive geodesics). -/
noncomputable def PrimitiveChain.length {P : SimplicialPolyhedron} {s t : SurfacePoint P} :
    PrimitiveChain P s t → ℝ
  | .single g _ => g.length
  | .cons _ _ g _ rest => g.length + rest.length

/-- Helper: transport the target endpoint of a geodesic along an equality. -/
private def Geodesic.castEnd {P : SimplicialPolyhedron} {s t₁ t₂ : SurfacePoint P}
    (h : t₁ = t₂) (γ : Geodesic P s t₁) : Geodesic P s t₂ :=
  h ▸ γ

private theorem Geodesic.length_castEnd {P : SimplicialPolyhedron} {s t₁ t₂ : SurfacePoint P}
    (h : t₁ = t₂) (γ : Geodesic P s t₁) : (γ.castEnd h).length = γ.length := by
  subst h; rfl

private theorem Geodesic.isPrimitive_castEnd {P : SimplicialPolyhedron} {s t₁ t₂ : SurfacePoint P}
    (h : t₁ = t₂) {γ : Geodesic P s t₁} (hp : γ.IsPrimitive) : (γ.castEnd h).IsPrimitive := by
  subst h; exact hp

/-- **Primitive Geodesic Decomposition (`main.tex:207, 265`)**:
Every geodesic `γ` from `s` to `t` on `P` decomposes into a `PrimitiveChain` of primitive
geodesics meeting consecutively at hyperbolic vertices, with exact length preservation. -/
theorem Geodesic.decomposePrimitive {P : SimplicialPolyhedron} {s t : SurfacePoint P}
    (γ : Geodesic P s t) :
    ∃ c : PrimitiveChain P s t, c.length = γ.length := by
  classical
  induction γ with
  | single seg =>
    exact ⟨.single (.single seg) (Geodesic.isPrimitive_single seg), rfl⟩
  | cons seg tr rest hseg_end ih =>
    obtain ⟨c, hc⟩ := ih
    by_cases hhyp : P.IsHyperbolic tr.vertex
    · let seg' : Geodesic P seg.startPoint (SurfacePoint.vertex tr.vertex) :=
        (Geodesic.single seg).castEnd hseg_end
      have hprim' : seg'.IsPrimitive :=
        Geodesic.isPrimitive_castEnd hseg_end (Geodesic.isPrimitive_single seg)
      have hlen' : seg'.length = seg.length := Geodesic.length_castEnd hseg_end _
      refine ⟨.cons tr.vertex hhyp seg' hprim' c, ?_⟩
      simp only [PrimitiveChain.length, Geodesic.length, hlen', hc]
    · cases c with
      | single g₀ hprim₀ =>
        let g' := Geodesic.cons seg tr g₀ hseg_end
        have hprim' : g'.IsPrimitive := by
          intro v hv
          simp only [g', Geodesic.PassesThroughVertex, Geodesic.interiorVertices,
            List.mem_cons] at hv
          rcases hv with rfl | hv'
          · exact hhyp
          · exact hprim₀ v hv'
        refine ⟨.single g' hprim', ?_⟩
        simp only [PrimitiveChain.length, g', Geodesic.length] at hc ⊢
        linarith
      | cons v hv g₀ hprim₀ rest' =>
        let g' := Geodesic.cons seg tr g₀ hseg_end
        have hprim' : g'.IsPrimitive := by
          intro w hw
          simp only [g', Geodesic.PassesThroughVertex, Geodesic.interiorVertices,
            List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact hhyp
          · exact hprim₀ w hw'
        refine ⟨.cons v hv g' hprim' rest', ?_⟩
        simp only [PrimitiveChain.length, g', Geodesic.length] at hc ⊢
        linarith

/-- **Definition 2.9 (`problem_def`, `main.tex:231–235`)**:
For a simplicial polyhedron `P`, source `s`, target `t`, and length bound `R`, `BoundedGeodesics`
is the set `G_{st}^R` of all geodesics from `s` to `t` whose length is strictly less than `R`. -/
def BoundedGeodesics (P : SimplicialPolyhedron) (s t : SurfacePoint P) (R : ℝ) :
    Set (Geodesic P s t) :=
  { γ | γ.length < R }

/-- Membership characterization for `BoundedGeodesics`. -/
theorem mem_boundedGeodesics_iff {P : SimplicialPolyhedron} {s t : SurfacePoint P} {R : ℝ}
    {γ : Geodesic P s t} :
    γ ∈ BoundedGeodesics P s t R ↔ γ.length < R :=
  Iff.rfl

/-- `BoundedGeodesics` is monotone in the length upper bound `R`. -/
theorem boundedGeodesics_mono {P : SimplicialPolyhedron} {s t : SurfacePoint P} {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) : BoundedGeodesics P s t R₁ ⊆ BoundedGeodesics P s t R₂ :=
  fun _ hl => lt_of_lt_of_le hl hR

/-- If `R ≤ 0`, no geodesic has length strictly less than `R`. -/
theorem boundedGeodesics_eq_empty_of_nonpos {P : SimplicialPolyhedron}
    {s t : SurfacePoint P} {R : ℝ} (hR : R ≤ 0) : BoundedGeodesics P s t R = ∅ := by
  ext γ
  simp only [Set.mem_empty_iff_false, iff_false, mem_boundedGeodesics_iff]
  intro hl
  linarith [γ.length_nonneg]

end Papers.arxiv_2306_02559
