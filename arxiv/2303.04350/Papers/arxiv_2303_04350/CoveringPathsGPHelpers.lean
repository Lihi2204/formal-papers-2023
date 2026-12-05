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

public import Papers.arxiv_2303_04350.HullHelpers

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General-Position 5-Cup Cut Machinery for Lemma 2 (`arXiv:2303.04350`)

This module provides the shared geometry helpers (`lineInterHull`, halfplane/strip interior
strictness, `twoEdgePath`, extremal 5-cup selection, empty wedge at `p₃`, and separating tilt)
and proves `gp_lemma2_five_cup_cut`, covering Case (i) and Case (ii.1) of the general-position
proof of **Lemma 2 (`\label{27-lemma}`, `main.tex:196-274`)**.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Finite Set of Pairwise Line Intersections and Isometry Equivariance -/

section LineInterHull

/-- Finite closure of a point set `S` under all non-parallel pairwise line intersections
`lineInter a b c d` for `a, b, c, d ∈ S`. -/
def lineInterHull (S : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (S : Set (EuclideanSpace ℝ (Fin 2))) ∪
    {p | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      cross2 (b - a) (d - c) ≠ 0 ∧ p = lineInter a b c d}

/-- Every point of `S` belongs to `lineInterHull S`. -/
theorem subset_lineInterHull (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ lineInterHull S :=
  Set.subset_union_left

/-- Any non-parallel line intersection of four points of `S` belongs to `lineInterHull S`. -/
theorem lineInter_mem_lineInterHull {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {a b c d : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hD : cross2 (b - a) (d - c) ≠ 0) :
    lineInter a b c d ∈ lineInterHull S :=
  Or.inr ⟨a, ha, b, hb, c, hc, d, hd, hD, rfl⟩

/-- Monotonicity of `lineInterHull` under subset inclusion. -/
theorem lineInterHull_mono {S T : Finset (EuclideanSpace ℝ (Fin 2))} (h : S ⊆ T) :
    lineInterHull S ⊆ lineInterHull T := by
  rintro p (hp | ⟨a, ha, b, hb, c, hc, d, hd, hD, rfl⟩)
  · exact Or.inl (h hp)
  · exact Or.inr ⟨a, h ha, b, h hb, c, h hc, d, h hd, hD, rfl⟩

/-- `lineInterHull S` is finite for every finite set `S`. -/
theorem finite_lineInterHull (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (lineInterHull S).Finite := by
  classical
  refine S.finite_toSet.union ?_
  let quad : Finset ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
    (S ×ˢ S) ×ˢ (S ×ˢ S)
  refine (quad.image (fun t ↦ lineInter t.1.1 t.1.2 t.2.1 t.2.2)).finite_toSet.subset ?_
  rintro p ⟨a, ha, b, hb, c, hc, d, hd, _, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨((a, b), (c, d)), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
      Finset.mem_product.mpr ⟨hc, hd⟩⟩, rfl⟩)

/-- `rot2 θ` commutes with `lineInter`. -/
theorem rot2_lineInter (θ : ℝ) (a b c d : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ (lineInter a b c d) = lineInter (rot2 θ a) (rot2 θ b) (rot2 θ c) (rot2 θ d) := by
  have hcr : ∀ u v : EuclideanSpace ℝ (Fin 2), cross2 (rot2 θ u) (rot2 θ v) = cross2 u v := by
    intro u v
    simp only [cross2_eq, rot2_apply_zero, rot2_apply_one]
    linear_combination (u 0 * v 1 - u 1 * v 0) * Real.cos_sq_add_sin_sq θ
  simp only [lineInter_eq_left, map_add, map_smul, ← map_sub, hcr]

/-- `reflectY` commutes with `lineInter`. -/
theorem reflectY_lineInter (a b c d : EuclideanSpace ℝ (Fin 2)) :
    reflectY (lineInter a b c d) =
      lineInter (reflectY a) (reflectY b) (reflectY c) (reflectY d) := by
  have hcr : ∀ u v : EuclideanSpace ℝ (Fin 2),
      cross2 (reflectY u) (reflectY v) = -cross2 u v := by
    intro u v; simp only [cross2_eq, reflectY_apply_zero, reflectY_apply_one]; ring
  simp only [lineInter_eq_left, map_add, map_smul, ← map_sub, hcr, neg_div_neg_eq]

/-- `reflectX` commutes with `lineInter`. -/
theorem reflectX_lineInter (a b c d : EuclideanSpace ℝ (Fin 2)) :
    reflectX (lineInter a b c d) =
      lineInter (reflectX a) (reflectX b) (reflectX c) (reflectX d) := by
  have hcr : ∀ u v : EuclideanSpace ℝ (Fin 2),
      cross2 (reflectX u) (reflectX v) = -cross2 u v := by
    intro u v; simp only [cross2_eq, reflectX_apply_zero, reflectX_apply_one]; ring
  simp only [lineInter_eq_left, map_add, map_smul, ← map_sub, hcr, neg_div_neg_eq]

private lemma image_lineInterHull_of_linear [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hinter : ∀ a b c d, f (lineInter a b c d) = lineInter (f a) (f b) (f c) (f d))
    (hcr : ∀ u v, cross2 (f u) (f v) ≠ 0 ↔ cross2 u v ≠ 0)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    f '' lineInterHull S = lineInterHull (S.image f) := by
  ext p
  simp only [Set.mem_image]
  constructor
  · rintro ⟨z, hz | ⟨a, ha, b, hb, c, hc, d, hd, hD, rfl⟩, rfl⟩
    · exact Or.inl (Finset.mem_image_of_mem _ hz)
    · refine Or.inr ⟨f a, Finset.mem_image_of_mem _ ha, f b, Finset.mem_image_of_mem _ hb,
        f c, Finset.mem_image_of_mem _ hc, f d, Finset.mem_image_of_mem _ hd, ?_,
        hinter a b c d⟩
      rw [← map_sub, ← map_sub, hcr]; exact hD
  · rintro (hp | ⟨a', ha', b', hb', c', hc', d', hd', hD', rfl⟩)
    · rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
      exact ⟨z, Or.inl hz, rfl⟩
    · rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
      rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
      refine ⟨lineInter a b c d, Or.inr ⟨a, ha, b, hb, c, hc, d, hd, ?_, rfl⟩, hinter a b c d⟩
      rwa [← map_sub, ← map_sub, hcr] at hD'

/-- Image of `lineInterHull S` under `rot2 θ` equals `lineInterHull (S.image (rot2 θ))`. -/
theorem image_rot2_lineInterHull [DecidableEq (EuclideanSpace ℝ (Fin 2))] (θ : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    rot2 θ '' lineInterHull S = lineInterHull (S.image (rot2 θ)) :=
  image_lineInterHull_of_linear (rot2 θ) (rot2_lineInter θ) (fun u v ↦ by
    have hcr : cross2 (rot2 θ u) (rot2 θ v) = cross2 u v := by
      simp only [cross2_eq, rot2_apply_zero, rot2_apply_one]
      linear_combination (u 0 * v 1 - u 1 * v 0) * Real.cos_sq_add_sin_sq θ
    rw [hcr]) S

/-- Image of `lineInterHull S` under `reflectY`. -/
theorem image_reflectY_lineInterHull [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    reflectY '' lineInterHull S = lineInterHull (S.image reflectY) :=
  image_lineInterHull_of_linear reflectY reflectY_lineInter (fun u v ↦ by
    have hcr : cross2 (reflectY u) (reflectY v) = -cross2 u v := by
      simp only [cross2_eq, reflectY_apply_zero, reflectY_apply_one]; ring
    rw [hcr, neg_ne_zero]) S

/-- Image of `lineInterHull S` under `reflectX`. -/
theorem image_reflectX_lineInterHull [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    reflectX '' lineInterHull S = lineInterHull (S.image reflectX) :=
  image_lineInterHull_of_linear reflectX reflectX_lineInter (fun u v ↦ by
    have hcr : cross2 (reflectX u) (reflectX v) = -cross2 u v := by
      simp only [cross2_eq, reflectX_apply_zero, reflectX_apply_one]; ring
    rw [hcr, neg_ne_zero]) S

end LineInterHull

/-! ### Reusable Halfplane, Strip, and Segment Strictness Helpers -/

section HalfplaneInteriorHelpers

/-- Any interior point of `aboveHalfplane a b` (with `a ≠ b`) satisfies `0 < orient2 a b z`. -/
theorem interior_aboveHalfplane_pos {a b z : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hz : z ∈ interior (aboveHalfplane a b)) : 0 < orient2 a b z := by
  have hge : 0 ≤ orient2 a b z := mem_aboveHalfplane_iff.mp (interior_subset hz)
  refine lt_of_le_of_ne hge (fun h0 ↦ ?_)
  have hfr := mem_frontier_of_closed_ge (isClosed_aboveHalfplane a b) (L := lineFunc a b)
    (c := lineFunc a b a) (mem_aboveHalfplane_iff.mpr hge)
    (fun w hw ↦ by
      rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub] at hw
      exact Set.mem_ofPred_eq.mpr (by linarith))
    (by rw [orient2_eq_lineFunc_sub] at h0; linarith)
    (exists_lineFunc_pos hab)
  exact hfr.2 hz

/-- Any interior point of `belowHalfplane a b` (with `a ≠ b`) satisfies `orient2 a b z < 0`. -/
theorem interior_belowHalfplane_neg {a b z : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hz : z ∈ interior (belowHalfplane a b)) : orient2 a b z < 0 := by
  have hle : orient2 a b z ≤ 0 := mem_belowHalfplane_iff.mp (interior_subset hz)
  refine lt_of_le_of_ne hle (fun h0 ↦ ?_)
  have hfr := mem_frontier_of_closed_le (isClosed_belowHalfplane a b) (L := lineFunc a b)
    (c := lineFunc a b a) (mem_belowHalfplane_iff.mpr hle)
    (fun w hw ↦ by
      rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub] at hw
      exact Set.mem_ofPred_eq.mpr (by linarith))
    (by rw [orient2_eq_lineFunc_sub] at h0; linarith)
    (exists_lineFunc_pos hab)
  exact hfr.2 hz

/-- Any interior point of `vStrip a b` satisfies `a < z 0 ∧ z 0 < b`. -/
theorem interior_vStrip_bounds {a b : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ interior (vStrip a b)) : a < z 0 ∧ z 0 < b := by
  have hmem : a ≤ z 0 ∧ z 0 ≤ b := mem_vStrip_iff.mp (interior_subset hz)
  refine ⟨lt_of_le_of_ne hmem.1 (fun h0 ↦ ?_), lt_of_le_of_ne hmem.2 (fun h0 ↦ ?_)⟩
  · exact (mem_frontier_of_closed_ge (isClosed_vStrip a b)
      (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap) (c := a) (mem_vStrip_iff.mpr hmem)
      (fun w hw ↦ Set.mem_ofPred_eq.mpr (mem_vStrip_iff.mp hw).1)
      h0.symm ⟨mkPt 1 0, by simp⟩).2 hz
  · exact (mem_frontier_of_closed_le (isClosed_vStrip a b)
      (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap) (c := b) (mem_vStrip_iff.mpr hmem)
      (fun w hw ↦ Set.mem_ofPred_eq.mpr (mem_vStrip_iff.mp hw).2)
      h0 ⟨mkPt 1 0, by simp⟩).2 hz

/-- Any interior point of `{w | c ≤ L w}` (for nonzero `L`) satisfies `c < L z`. -/
theorem interior_halfSpace_ge_gt {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ} {c : ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hd : ∃ d, 0 < L d)
    (hz : z ∈ interior {w | c ≤ L w}) : c < L z := by
  have hge : c ≤ L z := interior_subset hz
  refine lt_of_le_of_ne hge (fun h0 ↦ ?_)
  exact (mem_frontier_of_closed_ge (isClosed_Ici.preimage L.continuous_of_finiteDimensional)
    (L := L) (c := c) (Set.mem_ofPred_eq.mpr hge) (fun _ hw ↦ hw) h0.symm hd).2 hz

/-- Any point on `segment ℝ p q` with `orient2 a b p = 0` and `orient2 a b q = 0` has
`orient2 a b z = 0`. -/
theorem orient2_eq_zero_of_mem_segment {a b p q z : EuclideanSpace ℝ (Fin 2)}
    (hp : orient2 a b p = 0) (hq : orient2 a b q = 0) (hz : z ∈ segment ℝ p q) :
    orient2 a b z = 0 := by
  rcases hz with ⟨s, t, _, _, hst, rfl⟩
  rw [orient2_eq_lineFunc_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [orient2_eq_lineFunc_sub] at hp hq
  linear_combination s * hp + t * hq + lineFunc a b a * hst

/-- Strict positivity of `orient2 a b` on `openSegment ℝ p q` when `0 ≤ orient2 a b p` and
`0 < orient2 a b q`. -/
theorem orient2_pos_of_mem_openSegment {a b p q z : EuclideanSpace ℝ (Fin 2)}
    (hp : 0 ≤ orient2 a b p) (hq : 0 < orient2 a b q) (hz : z ∈ openSegment ℝ p q) :
    0 < orient2 a b z := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  rw [orient2_eq_lineFunc_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [orient2_eq_lineFunc_sub] at hp hq
  have hcomb : s * lineFunc a b p + t * lineFunc a b q - lineFunc a b a =
      s * (lineFunc a b p - lineFunc a b a) + t * (lineFunc a b q - lineFunc a b a) := by
    linear_combination lineFunc a b a * hst
  linarith [mul_nonneg hs.le hp, mul_pos ht hq]

/-- Strict negativity of `orient2 a b` on `openSegment ℝ p q` when `orient2 a b p ≤ 0` and
`orient2 a b q < 0`. -/
theorem orient2_neg_of_mem_openSegment {a b p q z : EuclideanSpace ℝ (Fin 2)}
    (hp : orient2 a b p ≤ 0) (hq : orient2 a b q < 0) (hz : z ∈ openSegment ℝ p q) :
    orient2 a b z < 0 := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  rw [orient2_eq_lineFunc_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [orient2_eq_lineFunc_sub] at hp hq
  have hcomb : s * lineFunc a b p + t * lineFunc a b q - lineFunc a b a =
      s * (lineFunc a b p - lineFunc a b a) + t * (lineFunc a b q - lineFunc a b a) := by
    linear_combination lineFunc a b a * hst
  linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hp, mul_neg_of_pos_of_neg ht hq]

/-- `x`-coordinate bounds on `segment ℝ a b` when `a 0 ≤ b 0`. -/
theorem x_bounds_of_mem_segment {a b z : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 ≤ b 0) (hz : z ∈ segment ℝ a b) : a 0 ≤ z 0 ∧ z 0 ≤ b 0 :=
  mem_vStrip_iff.mp ((convex_vStrip (a 0) (b 0)).segment_subset
    (mem_vStrip_iff.mpr ⟨le_rfl, hab⟩) (mem_vStrip_iff.mpr ⟨hab, le_rfl⟩) hz)

/-- Strict `x`-coordinate bounds on `openSegment ℝ a b` when `a 0 < b 0`. -/
theorem x_lt_of_mem_openSegment {a b z : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 < b 0) (hz : z ∈ openSegment ℝ a b) : a 0 < z 0 ∧ z 0 < b 0 := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : s * a 0 + t * b 0 - a 0 = t * (b 0 - a 0) := by linear_combination a 0 * hst
  have h2 : b 0 - (s * a 0 + t * b 0) = s * (b 0 - a 0) := by linear_combination -b 0 * hst
  exact ⟨by linarith [mul_pos ht (sub_pos.mpr hab)], by linarith [mul_pos hs (sub_pos.mpr hab)]⟩

/-- A path obtained from `convex_lemma_general` has `relInterior ⊆ interior C ∪ openSegment ℝ p q`
unconditionally (even when `P = ∅`). -/
theorem relInterior_subset_interior_union_openSegment {C : Set (EuclideanSpace ℝ (Fin 2))}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    {δ : PolygonalPath (P.card + 1)} (hs : δ.startPt = p) (he : δ.endPt = q)
    (hrel : P.Nonempty ∨ openSegment ℝ p q ⊆ interior C → δ.relInterior ⊆ interior C) :
    δ.relInterior ⊆ interior C ∪ openSegment ℝ p q := by
  rcases Finset.eq_empty_or_nonempty P with rfl | hne
  · intro z hz
    rw [PolygonalPath.mem_relInterior_iff, PolygonalPath.mem_pointSet_iff, hs, he] at hz
    have hcard0 : (∅ : Finset (EuclideanSpace ℝ (Fin 2))).card = 0 := Finset.card_empty
    have h0 : δ.verts 0 = p := (PolygonalPath.startPt_eq δ).symm.trans hs
    have h1 : δ.verts (Fin.last _) = q := (PolygonalPath.endPt_eq δ).symm.trans he
    rcases hz with ⟨⟨i, rfl⟩ | ⟨i, hseg⟩, hzp, hzq⟩
    · rcases i with ⟨k, hk⟩
      rw [hcard0] at hk
      interval_cases k
      · exact (hzp h0).elim
      · exact (hzq (by convert h1 using 2; exact Fin.ext (by simp))).elim
    · have hi0 : i.1 = 0 := by have hlt := i.2; simp only [Finset.card_empty] at hlt; omega
      have hc0 : i.castSucc = 0 := Fin.ext hi0
      have hs0 : i.succ = Fin.last _ := Fin.ext (by rw [Fin.val_succ, hi0]; simp)
      rw [hc0, hs0, h0, h1] at hseg
      have hpq : p ≠ q := by
        intro h; subst h
        rw [segment_same, Set.mem_singleton_iff] at hseg
        exact hzp hseg
      refine Or.inr ?_
      rw [openSegment_eq_segment_sdiff hpq]
      exact ⟨hseg, by simp [hzp, hzq]⟩
  · exact fun z hz ↦ Or.inl (hrel (Or.inl hne) hz)

/-- The penultimate vertex of a spanning path from `p` to `q` over `insert p (insert q P)` belongs
to `insert p P` (and its second vertex belongs to `insert q P`). -/
theorem spanning_second_and_penult {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} {δ : PolygonalPath (P.card + 1)}
    (hnc : δ.IsNoncrossing) (hsp : δ.IsSpanning (insert p (insert q P)))
    (hs : δ.startPt = p) (he : δ.endPt = q) :
    δ.verts ⟨1, by omega⟩ ∈ insert q P ∧
      δ.verts (Fin.last P.card).castSucc ∈ insert p P := by
  have hmem : ∀ i : Fin (P.card + 2), δ.verts i ∈ insert p (insert q P) := fun i ↦ by
    have : δ.verts i ∈ Set.range δ.verts := ⟨i, rfl⟩
    rwa [(PolygonalPath.isSpanning_iff _ _).mp hsp, Finset.mem_coe] at this
  have hinj := ((PolygonalPath.isNoncrossing_iff _).mp hnc).1
  have h0 : δ.verts 0 = p := (PolygonalPath.startPt_eq δ).symm.trans hs
  have h1 : δ.verts (Fin.last (P.card + 1)) = q := (PolygonalPath.endPt_eq δ).symm.trans he
  constructor
  · have h2 := hmem ⟨1, by omega⟩
    simp only [Finset.mem_insert] at h2 ⊢
    rcases h2 with h | h | h
    · exfalso
      have heq : (⟨1, by omega⟩ : Fin (P.card + 2)) = 0 := hinj (h.trans h0.symm)
      have := congrArg Fin.val heq; simp at this
    · exact Or.inl h
    · exact Or.inr h
  · have h2 := hmem (Fin.last P.card).castSucc
    simp only [Finset.mem_insert] at h2 ⊢
    rcases h2 with h | h | h
    · exact Or.inl h
    · exfalso
      have heq : (Fin.last P.card).castSucc = Fin.last (P.card + 1) := hinj (h.trans h1.symm)
      have := congrArg Fin.val heq; simp at this
    · exact Or.inr h

/-- Concatenating `δ₁ : PolygonalPath (m₁ + 1)` and `δ₂ : PolygonalPath (m₂ + 1)` preserves vertex
`1` of `δ₁` and the penultimate vertex of `δ₂`. -/
theorem concat_verts_second_penult {m₁ m₂ : ℕ} (δ₁ : PolygonalPath (m₁ + 1))
    (δ₂ : PolygonalPath (m₂ + 1)) (hjoin : δ₁.endPt = δ₂.startPt) :
    (δ₁.concat δ₂).verts ⟨1, by omega⟩ = δ₁.verts ⟨1, by omega⟩ ∧
      (δ₁.concat δ₂).verts (Fin.last (m₁ + 1 + m₂)).castSucc =
        δ₂.verts (Fin.last m₂).castSucc := by
  constructor
  · exact PolygonalPath.concat_verts_le δ₁ δ₂ ⟨1, by omega⟩ (by simp)
  · rw [PolygonalPath.concat_verts_ge δ₁ δ₂ hjoin (Fin.last (m₁ + 1 + m₂)).castSucc (by simp)]
    congr 1; exact Fin.ext (by simp)

/-- Two-edge path `(a, c, b)`. -/
def twoEdgePath (a c b : EuclideanSpace ℝ (Fin 2)) : PolygonalPath 2 :=
  (PolygonalPath.edgePath a c).concat (PolygonalPath.edgePath c b)

/-- Start point of `twoEdgePath a c b`. -/
@[simp]
theorem twoEdgePath_startPt (a c b : EuclideanSpace ℝ (Fin 2)) :
    (twoEdgePath a c b).startPt = a := by
  rw [twoEdgePath, PolygonalPath.concat_startPt, PolygonalPath.edgePath_startPt]

/-- End point of `twoEdgePath a c b`. -/
@[simp]
theorem twoEdgePath_endPt (a c b : EuclideanSpace ℝ (Fin 2)) :
    (twoEdgePath a c b).endPt = b := by
  have hjoin : (PolygonalPath.edgePath a c).endPt = (PolygonalPath.edgePath c b).startPt := by simp
  rw [twoEdgePath, PolygonalPath.concat_endPt _ _ hjoin, PolygonalPath.edgePath_endPt]

/-- Middle vertex of `twoEdgePath a c b`. -/
@[simp]
theorem twoEdgePath_verts_one (a c b : EuclideanSpace ℝ (Fin 2)) :
    (twoEdgePath a c b).verts 1 = c := by
  change (twoEdgePath a c b).verts ⟨1, by omega⟩ = c
  have hjoin : (PolygonalPath.edgePath a c).endPt = (PolygonalPath.edgePath c b).startPt := by simp
  rw [twoEdgePath, (concat_verts_second_penult (PolygonalPath.edgePath a c)
    (PolygonalPath.edgePath c b) hjoin).1]
  exact (PolygonalPath.endPt_eq (PolygonalPath.edgePath a c)).symm.trans
    (PolygonalPath.edgePath_endPt a c)

/-- Point set of `twoEdgePath a c b`. -/
theorem pointSet_twoEdgePath (a c b : EuclideanSpace ℝ (Fin 2)) :
    (twoEdgePath a c b).pointSet = segment ℝ a c ∪ segment ℝ c b := by
  have hjoin : (PolygonalPath.edgePath a c).endPt = (PolygonalPath.edgePath c b).startPt := by simp
  rw [twoEdgePath, PolygonalPath.pointSet_concat _ _ hjoin,
    PolygonalPath.pointSet_edgePath, PolygonalPath.pointSet_edgePath]

/-- Vertex range of `twoEdgePath a c b`. -/
theorem range_verts_twoEdgePath (a c b : EuclideanSpace ℝ (Fin 2)) :
    Set.range (twoEdgePath a c b).verts = {a, c, b} := by
  have hjoin : (PolygonalPath.edgePath a c).endPt = (PolygonalPath.edgePath c b).startPt := by simp
  rw [twoEdgePath, PolygonalPath.range_verts_concat _ _ hjoin,
    PolygonalPath.range_verts_edgePath, PolygonalPath.range_verts_edgePath]
  ext x; simp; tauto

/-- `twoEdgePath a c b` is noncrossing whenever `orient2 a c b ≠ 0`. -/
theorem isNoncrossing_twoEdgePath {a c b : EuclideanSpace ℝ (Fin 2)} (hor : orient2 a c b ≠ 0) :
    (twoEdgePath a c b).IsNoncrossing := by
  have hac : a ≠ c := fun h ↦ hor (by rw [h, orient2_self_left])
  have hcb : c ≠ b := fun h ↦ hor (by rw [h, orient2_self_right])
  have hjoin : (PolygonalPath.edgePath a c).endPt = (PolygonalPath.edgePath c b).startPt := by simp
  refine (PolygonalPath.isNoncrossing_edgePath_iff.mpr hac).concat
    (PolygonalPath.isNoncrossing_edgePath_iff.mpr hcb) hjoin ?_
  rw [PolygonalPath.pointSet_edgePath, PolygonalPath.pointSet_edgePath,
    PolygonalPath.edgePath_endPt, segment_symm ℝ a c]
  have hor' : orient2 c a b ≠ 0 := fun h ↦ hor (by rw [orient2_swap_ab] at h; linarith)
  rw [(segmentsNoncrossing_of_orient2_ne_zero_shared hor').1]

end HalfplaneInteriorHelpers

/-! ### Extremal 5-Cup, Empty Wedge at `p₃`, and Separating Tilt -/

section FiveCupHelpers

/-- Summary of basic orientation and slope inequalities for a 5-cup `p : Fin 5 → ℝ²`. -/
theorem five_cup_orient2_bounds {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} (hcup : IsCupSeq p) :
    0 < orient2 (p 0) (p 1) (p 3) ∧
    0 < orient2 (p 0) (p 1) (p 4) ∧
    0 < orient2 (p 3) (p 4) (p 0) ∧
    slope (p 0) (p 1) < slope (p 1) (p 3) ∧
    slope (p 1) (p 3) < slope (p 2) (p 3) := by
  have h01 : (p 0) 0 < (p 1) 0 := hcup.strictMono_x (by decide : (0 : Fin 5) < 1)
  have h12 : (p 1) 0 < (p 2) 0 := hcup.strictMono_x (by decide : (1 : Fin 5) < 2)
  have h23 : (p 2) 0 < (p 3) 0 := hcup.strictMono_x (by decide : (2 : Fin 5) < 3)
  have h34 : (p 3) 0 < (p 4) 0 := hcup.strictMono_x (by decide : (3 : Fin 5) < 4)
  have hs01 : slope (p 0) (p 1) < slope (p 1) (p 2) := hcup.slope_lt 0 (by omega)
  have hs12 : slope (p 1) (p 2) < slope (p 2) (p 3) := hcup.slope_lt 1 (by omega)
  have hs23 : slope (p 2) (p 3) < slope (p 3) (p 4) := hcup.slope_lt 2 (by omega)
  have d01 : 0 < (p 1) 0 - (p 0) 0 := sub_pos.mpr h01
  have d12 : 0 < (p 2) 0 - (p 1) 0 := sub_pos.mpr h12
  have d23 : 0 < (p 3) 0 - (p 2) 0 := sub_pos.mpr h23
  have d34 : 0 < (p 4) 0 - (p 3) 0 := sub_pos.mpr h34
  have d13 : 0 < (p 3) 0 - (p 1) 0 := sub_pos.mpr (h12.trans h23)
  have d14 : 0 < (p 4) 0 - (p 1) 0 := sub_pos.mpr (h12.trans (h23.trans h34))
  have d03 : 0 < (p 3) 0 - (p 0) 0 := sub_pos.mpr (h01.trans (h12.trans h23))
  have hsl_12_13 : slope (p 1) (p 2) < slope (p 1) (p 3) := by
    simp only [slope_eq] at hs12 ⊢
    rw [div_lt_div_iff₀ d12 d23] at hs12
    exact (div_lt_div_iff₀ d12 d13).mpr (by nlinarith)
  have hsl_13_23 : slope (p 1) (p 3) < slope (p 2) (p 3) := by
    simp only [slope_eq] at hs12 ⊢
    rw [div_lt_div_iff₀ d12 d23] at hs12
    exact (div_lt_div_iff₀ d13 d23).mpr (by nlinarith)
  have hsl_01_13 : slope (p 0) (p 1) < slope (p 1) (p 3) := hs01.trans hsl_12_13
  have hsl_13_14 : slope (p 1) (p 3) < slope (p 1) (p 4) := by
    have hlt : slope (p 1) (p 3) < slope (p 3) (p 4) := hsl_13_23.trans hs23
    simp only [slope_eq] at hlt ⊢
    rw [div_lt_div_iff₀ d13 d34] at hlt
    exact (div_lt_div_iff₀ d13 d14).mpr (by nlinarith)
  have hsl_01_14 : slope (p 0) (p 1) < slope (p 1) (p 4) := hsl_01_13.trans hsl_13_14
  have hsl_03_34 : slope (p 0) (p 3) < slope (p 3) (p 4) := by
    have ha : slope (p 0) (p 1) < slope (p 3) (p 4) := hs01.trans (hs12.trans hs23)
    have hb : slope (p 1) (p 2) < slope (p 3) (p 4) := hs12.trans hs23
    simp only [slope_eq] at ha hb hs23 ⊢
    rw [div_lt_div_iff₀ d01 d34] at ha
    rw [div_lt_div_iff₀ d12 d34] at hb
    rw [div_lt_div_iff₀ d23 d34] at hs23
    exact (div_lt_div_iff₀ d03 d34).mpr (by linarith)
  refine ⟨(orient2_pos_iff_slope_lt h01 (h12.trans h23)).mpr hsl_01_13,
    (orient2_pos_iff_slope_lt h01 (h12.trans (h23.trans h34))).mpr hsl_01_14, ?_,
    hsl_01_13, hsl_13_23⟩
  have h := (orient2_pos_iff_slope_lt (h01.trans (h12.trans h23)) h34).mpr hsl_03_34
  rwa [← orient2_cycle] at h

/-- For a 5-cup `p : Fin 5 → ℝ²` in `P'`, choosing `p₀` leftmost and then `p₄` rightmost guarantees
the regions `E₁` (left of `p₀`, above `ℓ(p₀, p₁)`) and `E₂` (right of `p₄`, above `ℓ(p₃, p₄)`)
contain no points of `P'`. -/
theorem exists_extremal_five_cup {P' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcup_ex : ∃ p : Fin 5 → EuclideanSpace ℝ (Fin 2),
      Set.range p ⊆ (P' : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsCupSeq p) :
    ∃ p : Fin 5 → EuclideanSpace ℝ (Fin 2),
      Set.range p ⊆ (P' : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsCupSeq p ∧
      (∀ q ∈ P', q 0 < (p 0) 0 → orient2 (p 0) (p 1) q ≤ 0) ∧
      (∀ q ∈ P', (p 4) 0 < q 0 → orient2 (p 3) (p 4) q ≤ 0) := by
  classical
  let L : Finset (EuclideanSpace ℝ (Fin 2)) :=
    P'.filter (fun x ↦ ∃ p : Fin 5 → EuclideanSpace ℝ (Fin 2),
      Set.range p ⊆ (P' : Set _) ∧ IsCupSeq p ∧ p 0 = x)
  have hLne : L.Nonempty := by
    rcases hcup_ex with ⟨p, hpP, hpcup⟩
    exact ⟨p 0, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hpP (Set.mem_range_self 0)),
      p, hpP, hpcup, rfl⟩⟩
  obtain ⟨x₀, hx₀L, hx₀min⟩ := Finset.exists_min_image L (fun w ↦ w 0) hLne
  let R : Finset (EuclideanSpace ℝ (Fin 2)) :=
    P'.filter (fun y ↦ ∃ p : Fin 5 → EuclideanSpace ℝ (Fin 2),
      Set.range p ⊆ (P' : Set _) ∧ IsCupSeq p ∧ p 0 = x₀ ∧ p 4 = y)
  have hRne : R.Nonempty := by
    obtain ⟨p, hpP, hpcup, hp0⟩ := (Finset.mem_filter.mp hx₀L).2
    exact ⟨p 4, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hpP (Set.mem_range_self 4)),
      p, hpP, hpcup, hp0, rfl⟩⟩
  obtain ⟨y₀, hy₀R, hy₀max⟩ := Finset.exists_max_image R (fun w ↦ w 0) hRne
  obtain ⟨p, hpP, hpcup, hp0, hp4⟩ := (Finset.mem_filter.mp hy₀R).2
  refine ⟨p, hpP, hpcup, fun q hqP hqlt ↦ ?_, fun q hqP hqgt ↦ ?_⟩
  · by_contra hpos
    push Not at hpos
    have h01 : (p 0) 0 < (p 1) 0 := hpcup.strictMono_x (by decide : (0 : Fin 5) < 1)
    have hsl : slope q (p 0) < slope (p 0) (p 1) := by
      have hcy : 0 < orient2 q (p 0) (p 1) := by rw [← orient2_cycle]; exact hpos
      exact (orient2_pos_iff_slope_lt hqlt h01).mp hcy
    let p' : Fin 5 → EuclideanSpace ℝ (Fin 2) := ![q, p 0, p 1, p 2, p 3]
    have hp'P : Set.range p' ⊆ (P' : Set _) := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hqP
      · exact hpP (Set.mem_range_self 0)
      · exact hpP (Set.mem_range_self 1)
      · exact hpP (Set.mem_range_self 2)
      · exact hpP (Set.mem_range_self 3)
    have hp'cup : IsCupSeq p' := by
      rw [isCupSeq_iff]
      refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
      · rcases i with ⟨i, hi'⟩; rcases j with ⟨j, hj'⟩
        have hlt : i < j := hij
        interval_cases i <;> interval_cases j <;> try omega
        · exact hqlt
        · exact hqlt.trans (hpcup.strictMono_x (by decide : (0 : Fin 5) < 1))
        · exact hqlt.trans (hpcup.strictMono_x (by decide : (0 : Fin 5) < 2))
        · exact hqlt.trans (hpcup.strictMono_x (by decide : (0 : Fin 5) < 3))
        · exact hpcup.strictMono_x (by decide : (0 : Fin 5) < 1)
        · exact hpcup.strictMono_x (by decide : (0 : Fin 5) < 2)
        · exact hpcup.strictMono_x (by decide : (0 : Fin 5) < 3)
        · exact hpcup.strictMono_x (by decide : (1 : Fin 5) < 2)
        · exact hpcup.strictMono_x (by decide : (1 : Fin 5) < 3)
        · exact hpcup.strictMono_x (by decide : (2 : Fin 5) < 3)
      · have hi3 : i < 3 := by omega
        interval_cases i
        · simpa [p'] using hsl
        · simpa [p'] using hpcup.slope_lt 0 (by omega)
        · simpa [p'] using hpcup.slope_lt 1 (by omega)
    have hqL : q ∈ L := Finset.mem_filter.mpr ⟨hqP, p', hp'P, hp'cup, rfl⟩
    have hle := hx₀min q hqL
    linarith [hp0 ▸ hqlt]
  · by_contra hpos
    push Not at hpos
    have h34 : (p 3) 0 < (p 4) 0 := hpcup.strictMono_x (by decide : (3 : Fin 5) < 4)
    have h3q : (p 3) 0 < q 0 := h34.trans hqgt
    have hsl34_q : slope (p 3) (p 4) < slope (p 3) q := by
      have h1 : 0 < (p 4) 0 - (p 3) 0 := sub_pos.mpr h34
      have h2 : 0 < q 0 - (p 3) 0 := sub_pos.mpr h3q
      rw [orient2_eq] at hpos
      simp only [slope_eq]; rw [div_lt_div_iff₀ h1 h2]; linarith
    have hsl23_q : slope (p 2) (p 3) < slope (p 3) q :=
      (hpcup.slope_lt 2 (by omega)).trans hsl34_q
    let p' : Fin 5 → EuclideanSpace ℝ (Fin 2) := ![p 0, p 1, p 2, p 3, q]
    have hp'P : Set.range p' ⊆ (P' : Set _) := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hpP (Set.mem_range_self 0)
      · exact hpP (Set.mem_range_self 1)
      · exact hpP (Set.mem_range_self 2)
      · exact hpP (Set.mem_range_self 3)
      · exact hqP
    have hp'cup : IsCupSeq p' := by
      rw [isCupSeq_iff]
      refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
      · rcases i with ⟨i, hi'⟩; rcases j with ⟨j, hj'⟩
        have hlt : i < j := hij
        interval_cases i <;> interval_cases j <;> try omega
        · exact hpcup.strictMono_x (by decide : (0 : Fin 5) < 1)
        · exact hpcup.strictMono_x (by decide : (0 : Fin 5) < 2)
        · exact hpcup.strictMono_x (by decide : (0 : Fin 5) < 3)
        · exact (hpcup.strictMono_x (by decide : (0 : Fin 5) < 4)).trans hqgt
        · exact hpcup.strictMono_x (by decide : (1 : Fin 5) < 2)
        · exact hpcup.strictMono_x (by decide : (1 : Fin 5) < 3)
        · exact (hpcup.strictMono_x (by decide : (1 : Fin 5) < 4)).trans hqgt
        · exact hpcup.strictMono_x (by decide : (2 : Fin 5) < 3)
        · exact (hpcup.strictMono_x (by decide : (2 : Fin 5) < 4)).trans hqgt
        · exact h3q
      · have hi3 : i < 3 := by omega
        interval_cases i
        · simpa [p'] using hpcup.slope_lt 0 (by omega)
        · simpa [p'] using hpcup.slope_lt 1 (by omega)
        · simpa [p'] using hsl23_q
    have hqR : q ∈ R := Finset.mem_filter.mpr ⟨hqP, p', hp'P, hp'cup, hp0, rfl⟩
    have hle := hy₀max q hqR
    linarith [hp4 ▸ hqgt]

/-- Rotating the ray `p₃ → c` clockwise around `p₃` produces `p'₃ ∈ P'` and
`c' = lineInter p₀ p₁ p₃ p'₃` with `p₁ 0 < c' 0 < c 0 < p₃ 0`, `p₁ ∈ openSegment ℝ p₀ c'`,
`p'₃ ∈ openSegment ℝ c' p₃`, and no point of `P'` strictly above `ℓ(p₀, p₁)` and `ℓ(p₃, p₄)`
lying below `ℓ(c', p₃)`. -/
theorem exists_empty_wedge_p3 {P' : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P') (hdx : DistinctX P')
    {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} (hpP : Set.range p ⊆ (P' : Set _)) (hcup : IsCupSeq p) :
    ∃ (p3' c c' : EuclideanSpace ℝ (Fin 2)),
      p3' ∈ P' ∧ c = lineInter (p 0) (p 1) (p 3) (p 4) ∧
      c' = lineInter (p 0) (p 1) (p 3) p3' ∧
      cross2 (p 1 - p 0) (p 4 - p 3) ≠ 0 ∧
      cross2 (p 1 - p 0) (p3' - p 3) ≠ 0 ∧
      (p 1) 0 < c' 0 ∧ c' 0 < c 0 ∧ c 0 < (p 3) 0 ∧
      (p 1) 0 < p3' 0 ∧ p3' 0 < (p 3) 0 ∧
      p 1 ∈ openSegment ℝ (p 0) c' ∧
      p3' ∈ openSegment ℝ c' (p 3) ∧
      0 < orient2 (p 0) (p 1) p3' ∧
      0 < orient2 (p 3) (p 4) p3' ∧
      (∀ q ∈ P', 0 < orient2 (p 0) (p 1) q → 0 < orient2 (p 3) (p 4) q →
        q ≠ p3' → 0 < orient2 c' (p 3) q) := by
  classical
  have h01 : (p 0) 0 < (p 1) 0 := hcup.strictMono_x (by decide : (0 : Fin 5) < 1)
  have h12 : (p 1) 0 < (p 2) 0 := hcup.strictMono_x (by decide : (1 : Fin 5) < 2)
  have h23 : (p 2) 0 < (p 3) 0 := hcup.strictMono_x (by decide : (2 : Fin 5) < 3)
  have h34 : (p 3) 0 < (p 4) 0 := hcup.strictMono_x (by decide : (3 : Fin 5) < 4)
  have hs01 : slope (p 0) (p 1) < slope (p 1) (p 2) := hcup.slope_lt 0 (by omega)
  have hs12 : slope (p 1) (p 2) < slope (p 2) (p 3) := hcup.slope_lt 1 (by omega)
  have hs23 : slope (p 2) (p 3) < slope (p 3) (p 4) := hcup.slope_lt 2 (by omega)
  obtain ⟨_, _, _, hsl_01_13, hsl_13_23⟩ := five_cup_orient2_bounds hcup
  let c := lineInter (p 0) (p 1) (p 3) (p 4)
  have hD_c : 0 < cross2 (p 1 - p 0) (p 4 - p 3) := by
    rw [cross2_sub_eq_mul_slope_sub h01.ne h34.ne]
    exact mul_pos (mul_pos (sub_pos.mpr h01) (sub_pos.mpr h34))
      (sub_pos.mpr (hs01.trans (hs12.trans hs23)))
  let W : Finset (EuclideanSpace ℝ (Fin 2)) :=
    P'.filter (fun q ↦ 0 < orient2 (p 0) (p 1) q ∧ 0 < orient2 (p 3) (p 4) q ∧ q 0 < (p 3) 0)
  have hp2_W : p 2 ∈ W := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hpP (Set.mem_range_self 2)),
      (orient2_pos_iff_slope_lt h01 h12).mpr hs01, ?_, h23⟩
    have := (orient2_pos_iff_slope_lt h23 h34).mpr hs23
    rwa [← orient2_cycle] at this
  obtain ⟨p3', hp3'W, hp3'max⟩ := Finset.exists_max_image W (fun q ↦ slope q (p 3)) ⟨p 2, hp2_W⟩
  obtain ⟨hp3'P, hp3'_ab12, hp3'_ab45, hp3'_lt3⟩ := Finset.mem_filter.mp hp3'W
  have hsl_lt_34 : slope p3' (p 3) < slope (p 3) (p 4) := by
    have hcy : 0 < orient2 p3' (p 3) (p 4) := by rw [← orient2_cycle]; exact hp3'_ab45
    exact (orient2_pos_iff_slope_lt hp3'_lt3 h34).mp hcy
  have hsl_ge_p2 : slope (p 2) (p 3) ≤ slope p3' (p 3) := hp3'max (p 2) hp2_W
  have hsl_gt_01 : slope (p 0) (p 1) < slope p3' (p 3) :=
    (hs01.trans hs12).trans_le hsl_ge_p2
  have hp1_lt_p3' : (p 1) 0 < p3' 0 := by
    by_contra hle; push Not at hle
    have h1 : 0 < (p 3) 0 - p3' 0 := sub_pos.mpr hp3'_lt3
    have h2 : 0 < (p 3) 0 - (p 1) 0 := sub_pos.mpr (h12.trans h23)
    have h3 : 0 < (p 1) 0 - (p 0) 0 := sub_pos.mpr h01
    have hsl_lt : slope (p 1) (p 3) < slope p3' (p 3) := hsl_13_23.trans_le hsl_ge_p2
    have hA : ((p 3) 1 - (p 1) 1) * ((p 3) 0 - p3' 0) <
        ((p 3) 1 - p3' 1) * ((p 3) 0 - (p 1) 0) := by
      simp only [slope_eq] at hsl_lt; exact (div_lt_div_iff₀ h2 h1).mp hsl_lt
    have hB : ((p 1) 1 - (p 0) 1) * ((p 3) 0 - (p 1) 0) <
        ((p 3) 1 - (p 1) 1) * ((p 1) 0 - (p 0) 0) := by
      simp only [slope_eq] at hsl_01_13; exact (div_lt_div_iff₀ h3 h2).mp hsl_01_13
    rw [orient2_eq] at hp3'_ab12
    have hdiff : (p3' 1 - (p 1) 1) * ((p 3) 0 - (p 1) 0) <
        ((p 3) 1 - (p 1) 1) * (p3' 0 - (p 1) 0) := by nlinarith
    have hdiff2 : ((p 1) 1 - (p 0) 1) * (p3' 0 - (p 1) 0) <
        (p3' 1 - (p 1) 1) * ((p 1) 0 - (p 0) 0) := by linarith
    nlinarith
  let c' := lineInter (p 0) (p 1) (p 3) p3'
  have hD_c' : cross2 (p 1 - p 0) (p3' - p 3) ≠ 0 := by
    rw [cross2_sub_eq_mul_slope_sub h01.ne hp3'_lt3.ne', slope_comm (p 3) p3']
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h01.ne') (sub_ne_zero.mpr hp3'_lt3.ne))
      (sub_ne_zero.mpr hsl_gt_01.ne')
  have hsl_1_p3' : slope (p 0) (p 1) < slope (p 1) p3' :=
    (orient2_pos_iff_slope_lt h01 hp1_lt_p3').mp hp3'_ab12
  have hsl_p3'_lt : slope (p 1) p3' < slope p3' (p 3) := by
    have h1 : 0 < p3' 0 - (p 1) 0 := sub_pos.mpr hp1_lt_p3'
    have h2 : 0 < (p 3) 0 - p3' 0 := sub_pos.mpr hp3'_lt3
    have h3 : 0 < (p 3) 0 - (p 1) 0 := sub_pos.mpr (h12.trans h23)
    have hlt : slope (p 1) (p 3) < slope p3' (p 3) := hsl_13_23.trans_le hsl_ge_p2
    simp only [slope_eq] at hlt ⊢
    rw [div_lt_div_iff₀ h3 h2] at hlt
    exact (div_lt_div_iff₀ h1 h2).mpr (by nlinarith)
  have hc'_eq : c' = lineInter (p 0) (p 1) p3' (p 3) := by
    have hD2 : cross2 (p 1 - p 0) (p 3 - p3') ≠ 0 := by
      have : cross2 (p 1 - p 0) (p 3 - p3') = -cross2 (p 1 - p 0) (p3' - p 3) := by
        simp only [cross2_eq, PiLp.sub_apply]; ring
      rw [this]; exact neg_ne_zero.mpr hD_c'
    refine lineInter_unique hD2 (orient2_lineInter_left _ _ _ _) ?_
    have h0 := orient2_lineInter_right hD_c'
    rwa [orient2_swap_ab, neg_eq_zero] at h0
  obtain ⟨hp1_c', hc'_p3', hp1_seg, hp3'_seg⟩ :=
    hc'_eq ▸ lineInter_four_cup h01 hp1_lt_p3' hp3'_lt3 hsl_1_p3' hsl_p3'_lt
  have hc_lt_p3 : c 0 < (p 3) 0 := by
    have h13 : (p 1) 0 < (p 3) 0 := h12.trans h23
    exact (lineInter_four_cup h01 h13 h34 hsl_01_13 (hsl_13_23.trans hs23)).2.1
  have hc'_lt_p3 : c' 0 < (p 3) 0 := hc'_p3'.trans hp3'_lt3
  have hsl_c'3 : slope c' (p 3) = slope p3' (p 3) := by
    have hc'_on3 : orient2 p3' (p 3) c' = 0 := by
      have h0 := orient2_lineInter_right hD_c'; rwa [orient2_swap_ab, neg_eq_zero] at h0
    have h1 : 0 < (p 3) 0 - c' 0 := sub_pos.mpr hc'_lt_p3
    have h2 : 0 < (p 3) 0 - p3' 0 := sub_pos.mpr hp3'_lt3
    rw [orient2_eq] at hc'_on3
    simp only [slope_eq]; rw [div_eq_div_iff h1.ne' h2.ne']; linarith
  have hc'_lt_c : c' 0 < c 0 := by
    have hc'_on : orient2 (p 0) (p 1) c' = 0 := orient2_lineInter_left _ _ _ _
    have hc_on : orient2 (p 0) (p 1) c = 0 := orient2_lineInter_left _ _ _ _
    have hc_on3 : orient2 (p 3) (p 4) c = 0 := orient2_lineInter_right hD_c.ne'
    have hc'_ab45 : 0 < orient2 (p 3) (p 4) c' := by
      rw [orient2_cycle]
      exact (orient2_pos_iff_slope_lt hc'_lt_p3 h34).mpr (hsl_c'3 ▸ hsl_lt_34)
    have hrel : ((p 1) 0 - (p 0) 0) * (orient2 (p 3) (p 4) c' - orient2 (p 3) (p 4) c) =
        -(c' 0 - c 0) * cross2 (p 1 - p 0) (p 4 - p 3) := by
      rw [orient2_eq] at hc'_on hc_on
      simp only [orient2_eq, cross2_eq, PiLp.sub_apply]
      linear_combination ((p 4) 0 - (p 3) 0) * (hc'_on - hc_on)
    rw [hc_on3, sub_zero] at hrel
    have h01_pos : 0 < (p 1) 0 - (p 0) 0 := sub_pos.mpr h01
    nlinarith
  refine ⟨p3', c, c', hp3'P, rfl, rfl, hD_c.ne', hD_c', hp1_c', hc'_lt_c, hc_lt_p3,
    hp1_lt_p3', hp3'_lt3, hp1_seg, hp3'_seg, hp3'_ab12, hp3'_ab45, fun q hqP hq12 hq45 hqne ↦ ?_⟩
  have hq_ne3 : q ≠ p 3 := fun h ↦ by rw [h, orient2_self_outer] at hq45; exact lt_irrefl 0 hq45
  have hgen_or := inGeneralPosition_iff_orient2_ne_zero.mp hgen
  rcases lt_or_gt_of_ne (hdx.ne_x hqP (Finset.mem_coe.mp (hpP (Set.mem_range_self 3))) hq_ne3) with
    hq_lt3 | hq_gt3
  · have hqW : q ∈ W := Finset.mem_filter.mpr ⟨hqP, hq12, hq45, hq_lt3⟩
    have hle : slope q (p 3) ≤ slope p3' (p 3) := hp3'max q hqW
    have hne : slope q (p 3) ≠ slope p3' (p 3) := by
      intro hEq
      have hor0 : orient2 q p3' (p 3) = 0 := by
        have h1 : 0 < (p 3) 0 - q 0 := sub_pos.mpr hq_lt3
        have h2 : 0 < (p 3) 0 - p3' 0 := sub_pos.mpr hp3'_lt3
        simp only [slope_eq] at hEq; rw [div_eq_div_iff h1.ne' h2.ne'] at hEq
        rw [orient2_eq]; linarith
      exact hgen_or q hqP p3' hp3'P (p 3) (Finset.mem_coe.mp (hpP (Set.mem_range_self 3)))
        hqne hq_ne3 (fun h ↦ hp3'_lt3.ne (congrArg (· 0) h)) hor0
    have hlt : slope q (p 3) < slope c' (p 3) := hsl_c'3.symm ▸ lt_of_le_of_ne hle hne
    have h1 : 0 < (p 3) 0 - q 0 := sub_pos.mpr hq_lt3
    have h2 : 0 < (p 3) 0 - c' 0 := sub_pos.mpr hc'_lt_p3
    simp only [slope_eq] at hlt; rw [div_lt_div_iff₀ h1 h2] at hlt
    rw [orient2_eq]; linarith
  · have hsl_q : slope (p 3) (p 4) < slope (p 3) q := by
      have h1 : 0 < (p 4) 0 - (p 3) 0 := sub_pos.mpr h34
      have h2 : 0 < q 0 - (p 3) 0 := sub_pos.mpr hq_gt3
      rw [orient2_eq] at hq45
      simp only [slope_eq]; rw [div_lt_div_iff₀ h1 h2]; linarith
    exact (orient2_pos_iff_slope_lt hc'_lt_p3 hq_gt3).mpr (hsl_c'3.symm ▸ hsl_lt_34.trans hsl_q)

/-- Existence of a separating tilt `u : ℝ` through `c = lineInter p₀ p₁ p₃ p₄` such that
`F_u(z) = (z 0 - c 0) + u * (z 1 - c 1)` avoids all points of `P`, keeps `l, p₀, p₁, c'` strictly
negative and `p₃, p₄, r` strictly positive, and keeps `1 + u * slope p₀ p₁ > 0` and
`1 + u * slope p₃ p₄ > 0`. -/
theorem exists_good_split_slope {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {l r p0 p1 p3 p4 c c' : EuclideanSpace ℝ (Fin 2)}
    (hc_notP : c ∉ P) (hlc : l 0 < c 0) (hp0c : p0 0 < c 0) (hp1c : p1 0 < c 0)
    (hc'c : c' 0 < c 0) (hcp3 : c 0 < p3 0) (hcp4 : c 0 < p4 0) (hcr : c 0 < r 0) :
    ∃ u : ℝ,
      1 + u * slope p0 p1 > 0 ∧ 1 + u * slope p3 p4 > 0 ∧
      (∀ q ∈ P, (q 0 - c 0) + u * (q 1 - c 1) ≠ 0) ∧
      (l 0 - c 0) + u * (l 1 - c 1) < 0 ∧
      (p0 0 - c 0) + u * (p0 1 - c 1) < 0 ∧
      (p1 0 - c 0) + u * (p1 1 - c 1) < 0 ∧
      (c' 0 - c 0) + u * (c' 1 - c 1) < 0 ∧
      0 < (p3 0 - c 0) + u * (p3 1 - c 1) ∧
      0 < (p4 0 - c 0) + u * (p4 1 - c 1) ∧
      0 < (r 0 - c 0) + u * (r 1 - c 1) := by
  classical
  let M : ℝ := 1 + |slope p0 p1| + |slope p3 p4| + |l 1 - c 1| + |p0 1 - c 1| + |p1 1 - c 1| +
    |c' 1 - c 1| + |p3 1 - c 1| + |p4 1 - c 1| + |r 1 - c 1|
  have hM_pos : 0 < M := by
    have : 0 ≤ |slope p0 p1| + |slope p3 p4| + |l 1 - c 1| + |p0 1 - c 1| + |p1 1 - c 1| +
        |c' 1 - c 1| + |p3 1 - c 1| + |p4 1 - c 1| + |r 1 - c 1| := by positivity
    linarith
  let δ : ℝ := min (min (min (c 0 - l 0) (c 0 - p0 0)) (min (c 0 - p1 0) (c 0 - c' 0)))
    (min (min (p3 0 - c 0) (p4 0 - c 0)) (r 0 - c 0))
  have hδ_pos : 0 < δ := by
    simp only [δ, lt_min_iff]
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩
  let eps : ℝ := min (1 / (2 * M)) (δ / (2 * M))
  have heps_pos : 0 < eps :=
    lt_min (div_pos one_pos (by positivity)) (div_pos hδ_pos (by positivity))
  let bad : Finset ℝ := P.image (fun q ↦ -(q 0 - c 0) / (q 1 - c 1))
  have hinf : (Set.Ioo (-eps) eps \ (bad : Set ℝ)).Infinite :=
    (Set.Ioo_infinite (by linarith)).sdiff bad.finite_toSet
  obtain ⟨u, hu_mem, hu_not_bad⟩ := hinf.nonempty
  have hu_abs : |u| < eps := abs_lt.mpr hu_mem
  have huM1 : |u| * M < 1 / 2 := by
    have h1 := hu_abs.trans_le (min_le_left _ _)
    have h2 := mul_lt_mul_of_pos_right h1 hM_pos
    have hs : 1 / (2 * M) * M = 1 / 2 := by field_simp [hM_pos.ne']
    rwa [hs] at h2
  have huM2 : |u| * M < δ / 2 := by
    have h1 := hu_abs.trans_le (min_le_right _ _)
    have h2 := mul_lt_mul_of_pos_right h1 hM_pos
    have hs : δ / (2 * M) * M = δ / 2 := by field_simp [hM_pos.ne']
    rwa [hs] at h2
  have hmul_lt : ∀ t : ℝ, |t| ≤ M → |u * t| < 1 / 2 ∧ |u * t| < δ / 2 := by
    intro t ht
    rw [abs_mul]
    have hle : |u| * |t| ≤ |u| * M := mul_le_mul_of_nonneg_left ht (abs_nonneg u)
    exact ⟨hle.trans_lt huM1, hle.trans_lt huM2⟩
  have hM_ge : ∀ a : ℝ, a ∈ [|slope p0 p1|, |slope p3 p4|, |l 1 - c 1|, |p0 1 - c 1|,
      |p1 1 - c 1|, |c' 1 - c 1|, |p3 1 - c 1|, |p4 1 - c 1|, |r 1 - c 1|] → a ≤ M := by
    intro a ha
    have hnn : 0 ≤ |slope p0 p1| ∧ 0 ≤ |slope p3 p4| ∧ 0 ≤ |l 1 - c 1| ∧ 0 ≤ |p0 1 - c 1| ∧
        0 ≤ |p1 1 - c 1| ∧ 0 ≤ |c' 1 - c 1| ∧ 0 ≤ |p3 1 - c 1| ∧ 0 ≤ |p4 1 - c 1| ∧
        0 ≤ |r 1 - c 1| :=
      ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _,
        abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have hδ_l : δ ≤ c 0 - l 0 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ_p0 : δ ≤ c 0 - p0 0 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ_p1 : δ ≤ c 0 - p1 0 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_c' : δ ≤ c 0 - c' 0 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ_p3 : δ ≤ p3 0 - c 0 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ_p4 : δ ≤ p4 0 - c 0 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ_r : δ ≤ r 0 - c 0 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨u, ?_, ?_, fun q hqP hEq ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (abs_lt.mp (hmul_lt (slope p0 p1) (hM_ge _ (by simp))).1).1; linarith
  · have := (abs_lt.mp (hmul_lt (slope p3 p4) (hM_ge _ (by simp))).1).1; linarith
  · by_cases hy : q 1 - c 1 = 0
    · rw [hy, mul_zero, add_zero] at hEq
      exact hc_notP (pt_ext (sub_eq_zero.mp hEq) (sub_eq_zero.mp hy) ▸ hqP)
    · have hu_eq : u = -(q 0 - c 0) / (q 1 - c 1) := by rw [eq_div_iff hy]; linarith
      exact hu_not_bad (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hqP, hu_eq.symm⟩))
  · have := (abs_lt.mp (hmul_lt (l 1 - c 1) (hM_ge _ (by simp))).2).2; linarith
  · have := (abs_lt.mp (hmul_lt (p0 1 - c 1) (hM_ge _ (by simp))).2).2; linarith
  · have := (abs_lt.mp (hmul_lt (p1 1 - c 1) (hM_ge _ (by simp))).2).2; linarith
  · have := (abs_lt.mp (hmul_lt (c' 1 - c 1) (hM_ge _ (by simp))).2).2; linarith
  · have := (abs_lt.mp (hmul_lt (p3 1 - c 1) (hM_ge _ (by simp))).2).1; linarith
  · have := (abs_lt.mp (hmul_lt (p4 1 - c 1) (hM_ge _ (by simp))).2).1; linarith
  · have := (abs_lt.mp (hmul_lt (r 1 - c 1) (hM_ge _ (by simp))).2).1; linarith

end FiveCupHelpers


end Papers.arxiv_2303_04350
