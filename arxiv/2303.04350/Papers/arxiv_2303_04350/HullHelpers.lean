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

public import Papers.arxiv_2303_04350.ConvexPath

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Halfplanes, Line Intersections, Convex Hull Chains, and 5-Point Classification

Shared elementary planar geometry machinery used across the covering path, covering tree, and
rainbow polygon constructions of `arXiv:2303.04350`:

* **Halfplanes and vertical strips**: `lineFunc`, `vStrip`, `aboveHalfplane`, `belowHalfplane`,
  and `mem_frontier_of_closed_halfspace`.
* **Exact line intersections**: `lineInter`, collinearity on segments ordered by `x`, and slope
  comparison identities.
* **Upper and lower convex hull chains**: `exists_upperHullChain` and `exists_lowerHullChain`
  built via greedy gift-wrapping (valid even in the presence of collinearities).
* **5-point general-position classification**: `five_point_hull_cases` classifying any 5-point
  general-position configuration `{l, p₁, p₂, p₃, r}` in a vertical strip into:
  (1) a 3-vertex triangle hull with interior star center `x`,
  (2) a 4-cup or 4-cap `(l, b, c, r)` with `a` in the interior cone of `lineInter l b c r`, or
  (3) a split convex quadrilateral `(l, b, r, c)` with `b` below `ℓ(l, r)`, `c` above `ℓ(l, r)`,
      and `a` strictly inside the quadrilateral.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Halfplanes, Vertical Strips, and Polyhedral Frontiers -/

section Halfplanes

/-- The real linear functional `p ↦ (v 0 - u 0) * p 1 - (v 1 - u 1) * p 0` associated with the
directed line from `u` to `v`. -/
noncomputable def lineFunc (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  (v 0 - u 0) • (EuclideanSpace.proj (1 : Fin 2)).toLinearMap -
    (v 1 - u 1) • (EuclideanSpace.proj (0 : Fin 2)).toLinearMap

/-- Evaluation of `lineFunc u v`. -/
@[simp]
theorem lineFunc_apply (u v p : EuclideanSpace ℝ (Fin 2)) :
    lineFunc u v p = (v 0 - u 0) * p 1 - (v 1 - u 1) * p 0 := by
  simp [lineFunc]

/-- `orient2 u v p` equals `lineFunc u v p - lineFunc u v u`. -/
theorem orient2_eq_lineFunc_sub (u v p : EuclideanSpace ℝ (Fin 2)) :
    orient2 u v p = lineFunc u v p - lineFunc u v u := by
  simp only [orient2_eq, lineFunc_apply]
  ring

/-- When `u ≠ v`, `lineFunc u v` takes a strictly positive value at the left normal vector. -/
theorem exists_lineFunc_pos {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) :
    ∃ d : EuclideanSpace ℝ (Fin 2), 0 < lineFunc u v d := by
  refine ⟨mkPt (-(v 1 - u 1)) (v 0 - u 0), ?_⟩
  simp only [lineFunc_apply, mkPt_zero, mkPt_one]
  by_contra hle
  have h0 : v 0 - u 0 = 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  have h1 : v 1 - u 1 = 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  exact huv (pt_ext (sub_eq_zero.mp h0).symm (sub_eq_zero.mp h1).symm)

/-- Closed vertical strip `{p | a ≤ p 0 ∧ p 0 ≤ b}`. -/
@[expose]
def vStrip (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | a ≤ p 0 ∧ p 0 ≤ b}

/-- Membership characterization for `vStrip`. -/
theorem mem_vStrip_iff {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ vStrip a b ↔ a ≤ p 0 ∧ p 0 ≤ b := by rfl

/-- `vStrip a b` is convex. -/
theorem convex_vStrip (a b : ℝ) : Convex ℝ (vStrip a b) := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ s t hs ht hst
  have ha : s * a + t * a = a := by linear_combination a * hst
  have hb : s * b + t * b = b := by linear_combination b * hst
  refine ⟨?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · linarith [mul_le_mul_of_nonneg_left hx1 hs, mul_le_mul_of_nonneg_left hy1 ht]
  · linarith [mul_le_mul_of_nonneg_left hx2 hs, mul_le_mul_of_nonneg_left hy2 ht]

/-- `vStrip a b` is closed. -/
theorem isClosed_vStrip (a b : ℝ) : IsClosed (vStrip a b) := by
  have heq : vStrip a b = (EuclideanSpace.proj (0 : Fin 2) ⁻¹' Set.Ici a) ∩
      (EuclideanSpace.proj (0 : Fin 2) ⁻¹' Set.Iic b) := by
    ext p; simp [vStrip]
  rw [heq]
  exact (isClosed_Ici.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isClosed_Iic.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous)

/-- Closed halfplane `{p | 0 ≤ orient2 u v p}` on or to the left of directed line `u → v`. -/
@[expose]
def aboveHalfplane (u v : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ orient2 u v p}

/-- Membership characterization for `aboveHalfplane`. -/
theorem mem_aboveHalfplane_iff {u v p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ aboveHalfplane u v ↔ 0 ≤ orient2 u v p := by rfl

/-- Closed halfplane `{p | orient2 u v p ≤ 0}` on or to the right of directed line `u → v`. -/
@[expose]
def belowHalfplane (u v : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | orient2 u v p ≤ 0}

/-- Membership characterization for `belowHalfplane`. -/
theorem mem_belowHalfplane_iff {u v p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ belowHalfplane u v ↔ orient2 u v p ≤ 0 := by rfl

/-- `aboveHalfplane u v` is convex. -/
theorem convex_aboveHalfplane (u v : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (aboveHalfplane u v) := by
  have heq : aboveHalfplane u v = {p | lineFunc u v u ≤ lineFunc u v p} := by
    ext p; simp only [aboveHalfplane, Set.mem_ofPred_eq, orient2_eq_lineFunc_sub, sub_nonneg]
  rw [heq]
  exact convex_halfSpace_ge (lineFunc u v).isLinear _

/-- `belowHalfplane u v` is convex. -/
theorem convex_belowHalfplane (u v : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (belowHalfplane u v) := by
  have heq : belowHalfplane u v = {p | lineFunc u v p ≤ lineFunc u v u} := by
    ext p; simp only [belowHalfplane, Set.mem_ofPred_eq, orient2_eq_lineFunc_sub, sub_nonpos]
  rw [heq]
  exact convex_halfSpace_le (lineFunc u v).isLinear _

/-- `aboveHalfplane u v` is closed. -/
theorem isClosed_aboveHalfplane (u v : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (aboveHalfplane u v) := by
  have heq : aboveHalfplane u v = lineFunc u v ⁻¹' Set.Ici (lineFunc u v u) := by
    ext p; simp only [aboveHalfplane, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici,
      orient2_eq_lineFunc_sub, sub_nonneg]
  rw [heq]
  exact isClosed_Ici.preimage (lineFunc u v).continuous_of_finiteDimensional

/-- `belowHalfplane u v` is closed. -/
theorem isClosed_belowHalfplane (u v : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (belowHalfplane u v) := by
  have heq : belowHalfplane u v = lineFunc u v ⁻¹' Set.Iic (lineFunc u v u) := by
    ext p; simp only [belowHalfplane, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic,
      orient2_eq_lineFunc_sub, sub_nonpos]
  rw [heq]
  exact isClosed_Iic.preimage (lineFunc u v).continuous_of_finiteDimensional

/-- A point `p` of a closed set `C ⊆ {z | c ≤ L z}` satisfying `L p = c` (with `L ≠ 0`) lies on
`frontier C`. -/
theorem mem_frontier_of_closed_ge {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsClosed C)
    {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ} {c : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hpC : p ∈ C) (hsub : C ⊆ {z | c ≤ L z}) (hLp : L p = c)
    (hd : ∃ d : EuclideanSpace ℝ (Fin 2), 0 < L d) : p ∈ frontier C := by
  refine ⟨hC.closure_eq.symm ▸ hpC, fun hint ↦ ?_⟩
  obtain ⟨d, hLd⟩ := hd
  have hball := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  obtain ⟨ε, hε, hball⟩ := hball
  have hd_ne : d ≠ 0 := fun h ↦ by rw [h, map_zero] at hLd; exact hLd.ne' rfl
  have hnorm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let t : ℝ := ε / (2 * ‖d‖)
  have ht_pos : 0 < t := div_pos hε (by positivity)
  let y := p - t • d
  have hy_ball : y ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, show y - p = -(t • d) by simp [y], norm_neg, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have : t * ‖d‖ = ε / 2 := by dsimp only [t]; field_simp [hnorm_pos.ne']
    rw [this]; linarith
  have hy_ge : c ≤ L y := hsub (hball hy_ball)
  have hy_val : L y = c - t * L d := by simp only [y, map_sub, map_smul, smul_eq_mul, hLp]
  linarith [mul_pos ht_pos hLd]

/-- A point `p` of a closed set `C ⊆ {z | L z ≤ c}` satisfying `L p = c` (with `L ≠ 0`) lies on
`frontier C`. -/
theorem mem_frontier_of_closed_le {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsClosed C)
    {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ} {c : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hpC : p ∈ C) (hsub : C ⊆ {z | L z ≤ c}) (hLp : L p = c)
    (hd : ∃ d : EuclideanSpace ℝ (Fin 2), 0 < L d) : p ∈ frontier C := by
  obtain ⟨d, hLd⟩ := hd
  exact mem_frontier_of_closed_ge hC (L := -L) (c := -c) hpC
    (fun z hz ↦ by
      simp only [Set.mem_ofPred_eq, LinearMap.neg_apply, neg_le_neg_iff]
      exact hsub hz)
    (by simp [hLp]) ⟨-d, by simp [hLd]⟩

end Halfplanes

/-! ### Line Intersections and Collinear Segments -/

section LineIntersections

/-- Intersection of the affine lines `ℓ(a, b)` and `ℓ(c, d)` (valid whenever
`cross2 (b - a) (d - c) ≠ 0`). -/
noncomputable def lineInter (a b c d : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  a + (cross2 (c - a) (d - c) / cross2 (b - a) (d - c)) • (b - a)

/-- Explicit representation of `lineInter a b c d` along `ℓ(a, b)`. -/
theorem lineInter_eq_left (a b c d : EuclideanSpace ℝ (Fin 2)) :
    lineInter a b c d = a + (cross2 (c - a) (d - c) / cross2 (b - a) (d - c)) • (b - a) := by rfl

/-- `lineInter a b c d` lies on `ℓ(a, b)`. -/
theorem orient2_lineInter_left (a b c d : EuclideanSpace ℝ (Fin 2)) :
    orient2 a b (lineInter a b c d) = 0 := by
  simp only [lineInter, orient2_eq, cross2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

/-- Explicit representation of `lineInter a b c d` along `ℓ(c, d)`. -/
theorem lineInter_eq_right {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hD : cross2 (b - a) (d - c) ≠ 0) :
    lineInter a b c d = c + (cross2 (c - a) (b - a) / cross2 (b - a) (d - c)) • (d - c) := by
  have hD' : (b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0) ≠ 0 := by
    simpa [cross2_eq, PiLp.sub_apply] using hD
  apply pt_ext <;>
    (simp only [lineInter, cross2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul];
     apply mul_left_cancel₀ hD';
     rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_comm _ (_ / _), mul_comm _ (_ / _),
       div_mul_cancel₀ _ hD', div_mul_cancel₀ _ hD'];
     ring)

/-- `lineInter a b c d` lies on `ℓ(c, d)` whenever `cross2 (b - a) (d - c) ≠ 0`. -/
theorem orient2_lineInter_right {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hD : cross2 (b - a) (d - c) ≠ 0) :
    orient2 c d (lineInter a b c d) = 0 := by
  rw [lineInter_eq_right hD]
  simp only [orient2_eq, cross2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- Uniqueness of the intersection point of two non-parallel lines. -/
theorem lineInter_unique {a b c d p : EuclideanSpace ℝ (Fin 2)}
    (hD : cross2 (b - a) (d - c) ≠ 0)
    (h1 : orient2 a b p = 0) (h2 : orient2 c d p = 0) :
    p = lineInter a b c d := by
  rw [orient2_eq] at h1 h2
  have hD' : (b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0) ≠ 0 := by
    simpa [cross2_eq, PiLp.sub_apply] using hD
  apply pt_ext
  · simp only [lineInter, cross2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    apply mul_left_cancel₀ hD'
    rw [mul_add, ← mul_assoc, mul_comm _ (_ / _), div_mul_cancel₀ _ hD']
    linear_combination (d 0 - c 0) * h1 - (b 0 - a 0) * h2
  · simp only [lineInter, cross2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    apply mul_left_cancel₀ hD'
    rw [mul_add, ← mul_assoc, mul_comm _ (_ / _), div_mul_cancel₀ _ hD']
    linear_combination (d 1 - c 1) * h1 - (b 1 - a 1) * h2

/-- Relation between `cross2 (b - a) (d - c)` and `slope c d - slope a b`. -/
theorem cross2_sub_eq_mul_slope_sub {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 ≠ b 0) (hcd : c 0 ≠ d 0) :
    cross2 (b - a) (d - c) = (b 0 - a 0) * (d 0 - c 0) * (slope c d - slope a b) := by
  have h1 : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
  have h2 : d 0 - c 0 ≠ 0 := sub_ne_zero.mpr hcd.symm
  simp only [cross2_eq, slope_eq, PiLp.sub_apply]
  field_simp [h1, h2]

/-- Three collinear points ordered strictly by `x`-coordinate place the middle point in the
open segment between the outer points. -/
theorem mem_openSegment_of_orient2_zero {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hor : orient2 a c b = 0) :
    b ∈ openSegment ℝ a c := by
  have hac : 0 < c 0 - a 0 := by linarith
  let t : ℝ := (b 0 - a 0) / (c 0 - a 0)
  have ht_pos : 0 < t := div_pos (by linarith) hac
  have ht_lt1 : t < 1 := (div_lt_one hac).mpr (by linarith)
  refine ⟨1 - t, t, by linarith, ht_pos, by ring, pt_ext ?_ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
    field_simp [hac.ne']
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
    rw [orient2_eq] at hor
    field_simp [hac.ne']
    linarith

/-- Three collinear points with `a 0 ≤ b 0 ≤ c 0` and `a 0 < c 0` place `b` in `segment ℝ a c`. -/
theorem mem_segment_of_orient2_zero {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 ≤ b 0) (hbc : b 0 ≤ c 0) (hac : a 0 < c 0) (hor : orient2 a c b = 0) :
    b ∈ segment ℝ a c := by
  rcases eq_or_lt_of_le hab with h1 | h1
  · have hy : b 1 = a 1 := by
      rw [orient2_eq, ← h1] at hor
      have hne : c 0 - a 0 ≠ 0 := sub_ne_zero.mpr hac.ne'
      have hmul : (c 0 - a 0) * (b 1 - a 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
    rw [pt_ext h1.symm hy]
    exact left_mem_segment ℝ a c
  · rcases eq_or_lt_of_le hbc with h2 | h2
    · have hy : b 1 = c 1 := by
        rw [orient2_eq, h2] at hor
        have hne : c 0 - a 0 ≠ 0 := sub_ne_zero.mpr hac.ne'
        have hmul : (c 0 - a 0) * (b 1 - c 1) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
      rw [pt_ext h2 hy]
      exact right_mem_segment ℝ a c
    · exact openSegment_subset_segment ℝ a c (mem_openSegment_of_orient2_zero h1 h2 hor)

/-- When `a 0 < b 0 < c 0 < d 0` and `slope a b < slope b c < slope c d` (a 4-cup),
`x = lineInter a b c d` satisfies `b 0 < x 0 < c 0`, `b ∈ openSegment ℝ a x`, and
`c ∈ openSegment ℝ x d`. -/
theorem lineInter_four_cup {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (hs1 : slope a b < slope b c) (hs2 : slope b c < slope c d) :
    let x := lineInter a b c d
    b 0 < x 0 ∧ x 0 < c 0 ∧ b ∈ openSegment ℝ a x ∧ c ∈ openSegment ℝ x d := by
  have hD_pos : 0 < cross2 (b - a) (d - c) := by
    rw [cross2_sub_eq_mul_slope_sub hab.ne hcd.ne]
    exact mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)) (sub_pos.mpr (hs1.trans hs2))
  have h1 : 0 < orient2 a b c := (orient2_pos_iff_slope_lt hab hbc).mpr hs1
  have h2 : 0 < orient2 b c d := (orient2_pos_iff_slope_lt hbc hcd).mpr hs2
  have hnum_gt_D : cross2 (b - a) (d - c) < cross2 (c - a) (d - c) := by
    have hdiff : cross2 (c - a) (d - c) - cross2 (b - a) (d - c) = orient2 b c d := by
      simp only [cross2_eq, orient2_eq, PiLp.sub_apply]; ring
    linarith
  have ht1_gt1 : 1 < cross2 (c - a) (d - c) / cross2 (b - a) (d - c) :=
    (one_lt_div hD_pos).mpr hnum_gt_D
  have hnum2_neg : cross2 (c - a) (b - a) < 0 := by
    have : cross2 (c - a) (b - a) = -orient2 a b c := by
      simp only [cross2_eq, orient2_eq, PiLp.sub_apply]; ring
    linarith
  have ht2_neg : cross2 (c - a) (b - a) / cross2 (b - a) (d - c) < 0 :=
    div_neg_of_neg_of_pos hnum2_neg hD_pos
  have hx_left : b 0 < (lineInter a b c d) 0 := by
    simp only [lineInter, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    nlinarith
  have hx_right : (lineInter a b c d) 0 < c 0 := by
    rw [lineInter_eq_right hD_pos.ne']
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    nlinarith
  refine ⟨hx_left, hx_right, ?_, ?_⟩
  · refine mem_openSegment_of_orient2_zero hab hx_left ?_
    have h0 := orient2_lineInter_left a b c d
    rw [orient2_swap_bc, neg_eq_zero] at h0
    exact h0
  · refine mem_openSegment_of_orient2_zero hx_right hcd ?_
    have h0 := orient2_lineInter_right hD_pos.ne'
    rw [orient2_eq] at h0 ⊢
    linarith

end LineIntersections

/-! ### Greedy Upper and Lower Convex Hull Chains -/

section HullChains

/-- Auxiliary step: given a finite `P` with `DistinctX P` and rightmost point `r`, build the
strictly `x`-increasing greedy upper hull chain from any `u ∈ P` to `r`. -/
private lemma upperHullChain_from {P : Finset (EuclideanSpace ℝ (Fin 2))} (hdx : DistinctX P)
    {r : EuclideanSpace ℝ (Fin 2)} (hrP : r ∈ P) (hrmax : ∀ q ∈ P, q 0 ≤ r 0) :
    ∀ (m : ℕ) (u : EuclideanSpace ℝ (Fin 2)), u ∈ P →
      (P.filter (fun w ↦ u 0 < w 0)).card = m →
      ∃ (k : ℕ) (ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)),
        ch 0 = u ∧ ch (Fin.last k) = r ∧
        (∀ i, ch i ∈ P) ∧
        StrictMono (fun i ↦ (ch i) 0) ∧
        IsCapSeq ch ∧
        (∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P → u 0 ≤ q 0 →
          orient2 (ch i.castSucc) (ch i.succ) q ≤ 0) ∧
        (∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P → u 0 ≤ q 0 →
          orient2 (ch i.castSucc) (ch i.succ) q = 0 →
          (ch i.castSucc) 0 ≤ q 0 ∧ q 0 ≤ (ch i.succ) 0) ∧
        (∀ hk : 0 < k, ∀ q ∈ P, u 0 < q 0 →
          slope u q ≤ slope u (ch ⟨1, by omega⟩) ∧
          (slope u q = slope u (ch ⟨1, by omega⟩) → q 0 ≤ (ch ⟨1, by omega⟩) 0)) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u huP hcard
    let R := P.filter (fun w ↦ u 0 < w 0)
    by_cases hR : R.Nonempty
    · obtain ⟨v₀, hv₀R, hv₀max⟩ := Finset.exists_max_image R (fun w ↦ slope u w) hR
      let bestSlope : ℝ := slope u v₀
      let S := R.filter (fun w ↦ slope u w = bestSlope)
      have hSne : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨hv₀R, rfl⟩⟩
      obtain ⟨v, hvS, hvxmax⟩ := Finset.exists_max_image S (fun w ↦ w 0) hSne
      have hvR : v ∈ R := (Finset.mem_filter.mp hvS).1
      have hvP : v ∈ P := (Finset.mem_filter.mp hvR).1
      have huv_x : u 0 < v 0 := (Finset.mem_filter.mp hvR).2
      have hv_sl : slope u v = bestSlope := (Finset.mem_filter.mp hvS).2
      have hv_best : ∀ q ∈ P, u 0 < q 0 →
          slope u q ≤ slope u v ∧ (slope u q = slope u v → q 0 ≤ v 0) := by
        intro q hqP hqgt
        have hqR : q ∈ R := Finset.mem_filter.mpr ⟨hqP, hqgt⟩
        refine ⟨hv_sl.symm ▸ hv₀max q hqR, fun heq ↦ ?_⟩
        exact hvxmax q (Finset.mem_filter.mpr ⟨hqR, heq.trans hv_sl⟩)
      let R' := P.filter (fun w ↦ v 0 < w 0)
      have hR'_lt : R'.card < m := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
        · have hw' := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨hw'.1, huv_x.trans hw'.2⟩
        · have hvR' := hsub hvR
          exact lt_irrefl (v 0) (Finset.mem_filter.mp hvR').2
      obtain ⟨k', ch', hch'_0, hch'_last, hch'_P, hch'_mono, hch'_cap, hch'_below, hch'_col,
        hch'_first⟩ := ih R'.card hR'_lt v hvP rfl
      -- Check strict slope decrease if `k' > 0`.
      have hsl_drop : ∀ hk' : 0 < k',
          slope v (ch' ⟨1, by omega⟩) < slope u v := by
        intro hk'
        let w := ch' ⟨1, by omega⟩
        have hwP : w ∈ P := hch'_P ⟨1, by omega⟩
        have hvw_x : v 0 < w 0 := by
          rw [← hch'_0]
          exact hch'_mono (show (0 : Fin (k' + 1)) < ⟨1, by omega⟩ by simp [Fin.lt_def])
        have huw_x : u 0 < w 0 := huv_x.trans hvw_x
        have hle := (hv_best w hwP huw_x).1
        have hne : slope u w ≠ slope u v := fun heq ↦
          not_le_of_gt hvw_x ((hv_best w hwP huw_x).2 heq)
        have hlt : slope u w < slope u v := lt_of_le_of_ne hle hne
        have hor : orient2 u v w < 0 := by
          have h1 : 0 < v 0 - u 0 := sub_pos.mpr huv_x
          have h2 : 0 < w 0 - u 0 := sub_pos.mpr huw_x
          simp only [slope_eq] at hlt
          rw [div_lt_div_iff₀ h2 h1] at hlt
          rw [orient2_eq]
          linarith
        exact (orient2_neg_iff_slope_lt huv_x hvw_x).mp hor
      let ch : Fin (k' + 2) → EuclideanSpace ℝ (Fin 2) :=
        Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin 2)) u ch'
      have hch_succ : ∀ i : Fin (k' + 1), ch i.succ = ch' i := fun i ↦ by simp [ch]
      have hch_mono : StrictMono (fun i ↦ (ch i) 0) := by
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun hij ↦ (lt_irrefl _ hij).elim) (fun j' _ ↦ ?_) j
          dsimp only [ch]
          rw [Fin.cons_zero, Fin.cons_succ]
          by_cases hj0 : j' = 0
          · rw [hj0, hch'_0]; exact huv_x
          · exact huv_x.trans (hch'_0 ▸ hch'_mono (Fin.pos_of_ne_zero hj0))
        · refine Fin.cases (fun hij ↦ (Nat.not_lt_zero _ hij).elim) (fun j' hij ↦ ?_) j
          dsimp only [ch]
          rw [Fin.cons_succ, Fin.cons_succ]
          exact hch'_mono (Fin.succ_lt_succ_iff.mp hij)
      have hch_cap : IsCapSeq ch := by
        rw [isCapSeq_iff]
        refine ⟨hch_mono, fun i hi ↦ ?_⟩
        by_cases hi0 : i = 0
        · subst hi0
          have hk' : 0 < k' := by omega
          have h0 : ch ⟨0, by omega⟩ = u := rfl
          have h1 : ch ⟨1, by omega⟩ = v := by
            have : (⟨1, by omega⟩ : Fin (k' + 2)) = (0 : Fin (k' + 1)).succ := rfl
            rw [this, hch_succ, hch'_0]
          have h2 : ch ⟨2, hi⟩ = ch' ⟨1, by omega⟩ := by
            have : (⟨2, hi⟩ : Fin (k' + 2)) = (⟨1, by omega⟩ : Fin (k' + 1)).succ := rfl
            rw [this, hch_succ]
          rw [h0, h1, h2]
          exact hsl_drop hk'
        · have hspec := hch'_cap.slope_lt (i - 1) (by omega)
          have e0 : ch ⟨i, by omega⟩ = ch' ⟨i - 1, by omega⟩ := by
            have : (⟨i, by omega⟩ : Fin (k' + 2)) = (⟨i - 1, by omega⟩ : Fin (k' + 1)).succ :=
              Fin.ext (by simp; omega)
            rw [this, hch_succ]
          have e1 : ch ⟨i + 1, by omega⟩ = ch' ⟨i - 1 + 1, by omega⟩ := by
            have : (⟨i + 1, by omega⟩ : Fin (k' + 2)) =
                (⟨i - 1 + 1, by omega⟩ : Fin (k' + 1)).succ := Fin.ext (by simp; omega)
            rw [this, hch_succ]
          have e2 : ch ⟨i + 2, hi⟩ = ch' ⟨i - 1 + 2, by omega⟩ := by
            have : (⟨i + 2, hi⟩ : Fin (k' + 2)) =
                (⟨i - 1 + 2, by omega⟩ : Fin (k' + 1)).succ := Fin.ext (by simp; omega)
            rw [this, hch_succ]
          rw [e0, e1, e2]
          exact hspec
      -- Helper: for any edge `j` of `ch'`, `slope (ch' j.castSucc) (ch' j.succ) < slope u v`.
      have hch'_sl_lt : ∀ j : Fin k',
          slope (ch' j.castSucc) (ch' j.succ) < slope u v := by
        intro j
        have hk' : 0 < k' := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
        have hstep : ∀ n : ℕ, (hn : n < k') →
            slope (ch' ⟨n, by omega⟩) (ch' ⟨n + 1, by omega⟩) ≤
              slope (ch' ⟨0, by omega⟩) (ch' ⟨1, by omega⟩) := by
          intro n
          induction n with
          | zero => intro _; exact le_rfl
          | succ n ihn =>
            intro hn
            have hdec := hch'_cap.slope_lt n (by omega)
            exact hdec.le.trans (ihn (by omega))
        have hle := hstep j.1 j.2
        have h0eq : (⟨0, by omega⟩ : Fin (k' + 1)) = 0 := rfl
        rw [h0eq, hch'_0] at hle
        exact hle.trans_lt (hsl_drop hk')
      -- Helper: any `q ∈ P` with `u 0 ≤ q 0 < v 0` lies strictly below every edge of `ch'`.
      have hleft_strict_below : ∀ (j : Fin k') (q : EuclideanSpace ℝ (Fin 2)),
          q ∈ P → u 0 ≤ q 0 → q 0 < v 0 →
          orient2 (ch' j.castSucc) (ch' j.succ) q < 0 := by
        intro j q hqP hqu hqv
        have hq_le_uv : orient2 u v q ≤ 0 := by
          rcases eq_or_lt_of_le hqu with hEq | hgt
          · have hqu_eq : q = u := by
              by_contra hne; exact hdx.ne_x hqP huP hne hEq.symm
            rw [hqu_eq, orient2_self_outer]
          · have hsl := (hv_best q hqP hgt).1
            have h1 : 0 < q 0 - u 0 := sub_pos.mpr hgt
            have h2 : 0 < v 0 - u 0 := sub_pos.mpr huv_x
            simp only [slope_eq] at hsl
            rw [div_le_div_iff₀ h1 h2] at hsl
            rw [orient2_eq]; linarith
        have hv_le_j : orient2 (ch' j.castSucc) (ch' j.succ) v ≤ 0 :=
          hch'_below j v hvP le_rfl
        have hje_x : (ch' j.castSucc) 0 < (ch' j.succ) 0 := hch'_mono Fin.castSucc_lt_succ
        have hv_le_jc : v 0 ≤ (ch' j.castSucc) 0 := by
          rw [← hch'_0]
          by_cases hj0 : j.castSucc = 0
          · rw [hj0]
          · exact (hch'_mono (Fin.pos_of_ne_zero hj0)).le
        have hqv_pos : 0 < v 0 - q 0 := sub_pos.mpr hqv
        have hj_pos : 0 < (ch' j.succ) 0 - (ch' j.castSucc) 0 := sub_pos.mpr hje_x
        have huv_pos : 0 < v 0 - u 0 := sub_pos.mpr huv_x
        have hsl_lt : slope (ch' j.castSucc) (ch' j.succ) < slope u v := hch'_sl_lt j
        have hq_ineq : q 1 ≤ v 1 - slope u v * (v 0 - q 0) := by
          rw [orient2_eq] at hq_le_uv
          simp only [slope_eq]
          rw [le_sub_iff_add_le, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ huv_pos]
          linarith
        have hv_ineq : v 1 ≤ (ch' j.castSucc) 1 +
            slope (ch' j.castSucc) (ch' j.succ) * (v 0 - (ch' j.castSucc) 0) := by
          rw [orient2_eq] at hv_le_j
          simp only [slope_eq]
          rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hj_pos]
          linarith
        have hq_strict : q 1 < (ch' j.castSucc) 1 +
            slope (ch' j.castSucc) (ch' j.succ) * (q 0 - (ch' j.castSucc) 0) := by
          nlinarith
        rw [orient2_eq]
        simp only [slope_eq] at hq_strict
        have hmul : ((ch' j.succ) 0 - (ch' j.castSucc) 0) * (q 1 - (ch' j.castSucc) 1) <
            ((ch' j.succ) 1 - (ch' j.castSucc) 1) * (q 0 - (ch' j.castSucc) 0) := by
          have : q 1 - (ch' j.castSucc) 1 <
              ((ch' j.succ) 1 - (ch' j.castSucc) 1) * (q 0 - (ch' j.castSucc) 0) /
                ((ch' j.succ) 0 - (ch' j.castSucc) 0) := by
            rw [← div_mul_eq_mul_div]; linarith
          rwa [lt_div_iff₀ hj_pos, mul_comm] at this
        linarith
      refine ⟨k' + 1, ch, rfl, ?_, ?_, hch_mono, hch_cap, ?_, ?_, ?_⟩
      · change ch (Fin.last k').succ = r
        rw [hch_succ, hch'_last]
      · intro i
        exact Fin.cases huP hch'_P i
      · intro i q hqP hqu
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have h0 : ch (0 : Fin (k' + 1)).castSucc = u := rfl
          have h1 : ch (0 : Fin (k' + 1)).succ = v := hch'_0
          rw [h0, h1]
          rcases eq_or_lt_of_le hqu with hEq | hgt
          · have : q = u := by by_contra hne; exact hdx.ne_x hqP huP hne hEq.symm
            rw [this, orient2_self_outer]
          · have hsl := (hv_best q hqP hgt).1
            have h1' : 0 < q 0 - u 0 := sub_pos.mpr hgt
            have h2' : 0 < v 0 - u 0 := sub_pos.mpr huv_x
            simp only [slope_eq] at hsl
            rw [div_le_div_iff₀ h1' h2'] at hsl
            rw [orient2_eq]; linarith
        · have h0 : ch j.succ.castSucc = ch' j.castSucc := hch_succ j.castSucc
          have h1 : ch j.succ.succ = ch' j.succ := hch_succ j.succ
          rw [h0, h1]
          by_cases hqv : v 0 ≤ q 0
          · exact hch'_below j q hqP hqv
          · exact (hleft_strict_below j q hqP hqu (lt_of_not_ge hqv)).le
      · intro i q hqP hqu
        refine Fin.cases (fun hor ↦ ?_) (fun j hor ↦ ?_) i
        · have h0 : ch (0 : Fin (k' + 1)).castSucc = u := rfl
          have h1 : ch (0 : Fin (k' + 1)).succ = v := hch'_0
          rw [h0, h1] at hor ⊢
          refine ⟨hqu, ?_⟩
          rcases eq_or_lt_of_le hqu with hEq | hgt
          · linarith
          · have hsl_eq : slope u q = slope u v := by
              rw [orient2_eq] at hor
              have h1' : 0 < q 0 - u 0 := sub_pos.mpr hgt
              have h2' : 0 < v 0 - u 0 := sub_pos.mpr huv_x
              simp only [slope_eq]
              rw [div_eq_div_iff h1'.ne' h2'.ne']
              linarith
            exact (hv_best q hqP hgt).2 hsl_eq
        · have h0 : ch j.succ.castSucc = ch' j.castSucc := hch_succ j.castSucc
          have h1 : ch j.succ.succ = ch' j.succ := hch_succ j.succ
          rw [h0, h1] at hor ⊢
          by_cases hqv : v 0 ≤ q 0
          · exact hch'_col j q hqP hqv hor
          · exact ((hleft_strict_below j q hqP hqu (lt_of_not_ge hqv)).ne hor).elim
      · intro _ q hqP hqgt
        have h1 : ch ⟨1, by omega⟩ = v := by
          have : (⟨1, by omega⟩ : Fin (k' + 2)) = (0 : Fin (k' + 1)).succ := rfl
          rw [this, hch_succ, hch'_0]
        rw [h1]
        exact hv_best q hqP hqgt
    · -- `R = ∅`, so `u = r`.
      have hur : u = r := by
        by_contra hne
        have hlt : u 0 < r 0 := lt_of_le_of_ne (hrmax u huP) (hdx.ne_x huP hrP hne)
        exact hR ⟨r, Finset.mem_filter.mpr ⟨hrP, hlt⟩⟩
      subst hur
      exact ⟨0, fun _ ↦ u, rfl, rfl, fun _ ↦ huP,
        fun i j hij ↦ (hij.ne (Fin.ext (by omega))).elim,
        isCapSeq_iff.mpr ⟨fun i j hij ↦ (hij.ne (Fin.ext (by omega))).elim, fun _ hi ↦ by omega⟩,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun hk ↦ by omega⟩

/-- **Upper convex hull chain** of a finite planar point set `P` with distinct `x`-coordinates
and `2 ≤ P.card`, leftmost point `l` and rightmost point `r`. -/
theorem exists_upperHullChain {P : Finset (EuclideanSpace ℝ (Fin 2))} (hdx : DistinctX P)
    {l r : EuclideanSpace ℝ (Fin 2)} (hlP : l ∈ P) (hrP : r ∈ P) (hlr : l 0 < r 0)
    (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0) :
    ∃ (k : ℕ) (ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)),
      1 ≤ k ∧ ch 0 = l ∧ ch (Fin.last k) = r ∧
      (∀ i, ch i ∈ P) ∧
      StrictMono (fun i ↦ (ch i) 0) ∧
      IsCapSeq ch ∧
      (∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P →
        orient2 (ch i.castSucc) (ch i.succ) q ≤ 0) ∧
      (∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P →
        orient2 (ch i.castSucc) (ch i.succ) q = 0 →
        (ch i.castSucc) 0 ≤ q 0 ∧ q 0 ≤ (ch i.succ) 0) ∧
      (∀ hk : 1 ≤ k, ∀ q ∈ P, l 0 < q 0 →
        slope l q ≤ slope l (ch ⟨1, by omega⟩) ∧
        (slope l q = slope l (ch ⟨1, by omega⟩) → q 0 ≤ (ch ⟨1, by omega⟩) 0)) := by
  classical
  obtain ⟨k, ch, h0, hlast, hP, hmono, hcap, hbelow, hcol, hfirst⟩ :=
    upperHullChain_from hdx hrP hrmax (P.filter (fun w ↦ l 0 < w 0)).card l hlP rfl
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have heq : l = r := h0.symm.trans hlast
    rw [heq] at hlr
    exact lt_irrefl _ hlr
  exact ⟨k, ch, hk1, h0, hlast, hP, hmono, hcap,
    fun i q hqP ↦ hbelow i q hqP (hlmin q hqP),
    fun i q hqP hor ↦ hcol i q hqP (hlmin q hqP) hor,
    fun _ q hqP hqgt ↦ hfirst (by omega) q hqP hqgt⟩

/-- **Lower convex hull chain** of a finite planar point set `P` with distinct `x`-coordinates
and `l 0 < r 0`, obtained by vertical reflection of `exists_upperHullChain`. -/
theorem exists_lowerHullChain {P : Finset (EuclideanSpace ℝ (Fin 2))} (hdx : DistinctX P)
    {l r : EuclideanSpace ℝ (Fin 2)} (hlP : l ∈ P) (hrP : r ∈ P) (hlr : l 0 < r 0)
    (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0) :
    ∃ (k : ℕ) (ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)),
      1 ≤ k ∧ ch 0 = l ∧ ch (Fin.last k) = r ∧
      (∀ i, ch i ∈ P) ∧
      StrictMono (fun i ↦ (ch i) 0) ∧
      IsCupSeq ch ∧
      (∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P →
        0 ≤ orient2 (ch i.castSucc) (ch i.succ) q) ∧
      (∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P →
        orient2 (ch i.castSucc) (ch i.succ) q = 0 →
        (ch i.castSucc) 0 ≤ q 0 ∧ q 0 ≤ (ch i.succ) 0) ∧
      (∀ hk : 1 ≤ k, ∀ q ∈ P, l 0 < q 0 →
        slope l (ch ⟨1, by omega⟩) ≤ slope l q ∧
        (slope l q = slope l (ch ⟨1, by omega⟩) → q 0 ≤ (ch ⟨1, by omega⟩) 0)) := by
  classical
  let P' := P.image reflectY
  have hdx' : DistinctX P' := by
    rw [distinctX_iff]
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    simp only [reflectY_apply_zero]
    exact hdx.ne_x ha' hb' (fun h ↦ hab (congrArg reflectY h))
  obtain ⟨k, ch', hk1, h0', hlast', hP', hmono', hcap', hbelow', hcol', hfirst'⟩ :=
    exists_upperHullChain hdx' (Finset.mem_image_of_mem reflectY hlP)
      (Finset.mem_image_of_mem reflectY hrP) (by simpa using hlr)
      (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩; simpa using hlmin q' hq')
      (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩; simpa using hrmax q' hq')
  let ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦ reflectY (ch' i)
  have hsl_neg : ∀ a b : EuclideanSpace ℝ (Fin 2), slope (reflectY a) (reflectY b) = -slope a b :=
    fun a b ↦ by
      simp only [slope_eq, reflectY_apply_zero, reflectY_apply_one]
      rw [show -b 1 - -a 1 = -(b 1 - a 1) by ring, neg_div]
  refine ⟨k, ch, hk1, by simp [ch, h0'], by simp [ch, hlast'], fun i ↦ ?_,
    fun i j hij ↦ by simpa [ch] using hmono' hij, ?_, ?_, ?_, ?_⟩
  · rcases Finset.mem_image.mp (hP' i) with ⟨q, hq, hqeq⟩
    simpa [ch, ← hqeq] using hq
  · exact (isCupSeq_reflectY_iff ch').mpr hcap'
  · intro i q hqP
    have h := hbelow' i (reflectY q) (Finset.mem_image_of_mem reflectY hqP)
    have hor : orient2 (ch i.castSucc) (ch i.succ) q =
        -orient2 (ch' i.castSucc) (ch' i.succ) (reflectY q) := by
      have := orient2_reflectY (ch' i.castSucc) (ch' i.succ) (reflectY q)
      simpa [ch] using this
    linarith
  · intro i q hqP hor
    have hor' : orient2 (ch' i.castSucc) (ch' i.succ) (reflectY q) = 0 := by
      have := orient2_reflectY (ch' i.castSucc) (ch' i.succ) (reflectY q)
      have hor2 : orient2 (ch i.castSucc) (ch i.succ) q =
          -orient2 (ch' i.castSucc) (ch' i.succ) (reflectY q) := by simpa [ch] using this
      linarith
    simpa [ch] using hcol' i (reflectY q) (Finset.mem_image_of_mem reflectY hqP) hor'
  · intro hk q hqP hqgt
    have hf := hfirst' hk (reflectY q) (Finset.mem_image_of_mem reflectY hqP) (by simpa using hqgt)
    have hsl1 : slope (reflectY l) (reflectY q) = -slope l q := hsl_neg l q
    have hsl2 : slope (reflectY l) (ch' ⟨1, by omega⟩) = -slope l (ch ⟨1, by omega⟩) := by
      have := hsl_neg (reflectY l) (ch' ⟨1, by omega⟩)
      simp only [reflectY_reflectY] at this
      linarith
    refine ⟨by linarith [hf.1], fun heq ↦ by simpa [ch] using hf.2 (by linarith)⟩

end HullChains

end Papers.arxiv_2303_04350
