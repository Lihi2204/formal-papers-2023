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

public import Papers.arxiv_2303_04350.TreePolygonCore

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simplicity of the Offset Polygon (`arXiv:2303.04350`, Section 4)

This module proves that the quantitative offset polygon `offsetPoly CT P` around a corner tour
`CT` of a noncrossing geometric tree `T` is a simple planar polygon (`offsetPoly_isSimple`).
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

/-! ### Simplicity of `offsetPoly` -/

section Simplicity

/-- Two distinct edges of `offsetPoly CT P` whose underlying chains share a non-leaf vertex `v`
can intersect within `< G.d_vert / 2` of `T.pos v` only when consecutive and only at their shared
miter vertex. -/
private lemma offsetPoly_inter_at_nonleaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R)
    {i j : Fin m} (hij : i ≠ j) {v : V} (hv_notLeaf : ¬ IsLeafVertex T v)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ Finset.Icc 1 (CT.chainLen i))
    (hr₂ : r₂ ∈ Finset.Icc 1 (CT.chainLen j))
    (hv₁ : v ∈ s((CT.chainDart i r₁).1.1, (CT.chainDart i r₁).1.2))
    (hv₂ : v ∈ s((CT.chainDart j r₂).1.1, (CT.chainDart j r₂).1.2))
    {z : EuclideanSpace ℝ (Fin 2)}
    (hzi : z ∈ (offsetPoly CT P).edgeSet ℝ i) (hzj : z ∈ (offsetPoly CT P).edgeSet ℝ j)
    (hz_close : ‖z - T.pos v‖ < G.d_vert / 2) :
    (j = finRotate m i ∧ z = offsetPoly CT P j) ∨
    (i = finRotate m j ∧ z = offsetPoly CT P i) := by
  classical
  obtain ⟨di, hdi_v, hdi_role, hzi_w⟩ := offsetPoly_edge_mem_openWedge_of_nonleaf CT hnc hmin hs P
    hv_notLeaf hr₁ hv₁ hzi hz_close
  obtain ⟨dj, hdj_v, hdj_role, hzj_w⟩ := offsetPoly_edge_mem_openWedge_of_nonleaf CT hnc hmin hs P
    hv_notLeaf hr₂ hv₂ hzj hz_close
  have hsrc_eq : di.1.1 = dj.1.1 := by
    by_contra hne_src
    exact Set.disjoint_left.mp (openWedge_disjoint_of_ccwNext hnc (hdi_v ▸ di.2.symm)
      (hdj_v ▸ dj.2.symm) hne_src) hzi_w hzj_w
  have hd_eq : di = dj := Subtype.ext (Prod.ext hsrc_eq (hdi_v.trans hdj_v.symm))
  have hconsec_pt : ∀ (a_idx b_idx : Fin m), b_idx = finRotate m a_idx →
      CT.vert b_idx = v →
      z ∈ (offsetPoly CT P).edgeSet ℝ a_idx → z ∈ (offsetPoly CT P).edgeSet ℝ b_idx →
      z = offsetPoly CT P b_idx := by
    intro a_idx b_idx hba_idx hvb hza hzb
    set p := offsetPoly CT P b_idx
    set pa := offsetPoly CT P a_idx
    set pc := offsetPoly CT P (finRotate m b_idx)
    have hza' : z ∈ segment ℝ p pa := by
      rw [Polygon.edgeSet, affineSegment_eq_segment, ← hba_idx, segment_symm] at hza; exact hza
    have hzb' : z ∈ segment ℝ p pc := by
      rw [Polygon.edgeSet, affineSegment_eq_segment] at hzb; exact hzb
    set d_in := unitDir (T.pos v) (T.pos (CT.dart b_idx).1.1)
    set d_out := CT.chainDir b_idx
    have hdin_eq : d_in = -CT.chainDir a_idx := by
      have h1 := CT.chainDart_unitDir a_idx (CT.chainLen_pos a_idx) le_rfl
      rw [CornerTour.chainDart_eq, CT.chain_end a_idx, ← hba_idx] at h1
      change unitDir (T.pos v) (T.pos (CT.dart b_idx).1.1) = -CT.chainDir a_idx
      rw [← hvb, show CT.vert b_idx = (CT.dart b_idx).1.2 from rfl, unitDir_symm, h1]
    set La := ‖T.pos (CT.vert a_idx) - T.pos v‖
    set Lc := ‖T.pos (CT.vert (finRotate m b_idx)) - T.pos v‖
    have hLa_ge : G.d_vert ≤ La := G.hvert (CT.vert a_idx) v
      (fun h ↦ (CT.chain_endpoints_dir hnc a_idx).1 (by rw [← hba_idx, hvb, ← h]))
    have hLc_ge : G.d_vert ≤ Lc := G.hvert (CT.vert (finRotate m b_idx)) v
      (fun h ↦ (CT.chain_endpoints_dir hnc b_idx).1 (by rw [hvb, ← h]))
    have hdisp_a : T.pos (CT.vert a_idx) - T.pos v = La • d_in := by
      have h1 := sub_eq_norm_smul_unitDir (T.pos (CT.vert a_idx)) (T.pos v)
      have hdir : unitDir (T.pos (CT.vert a_idx)) (T.pos v) = CT.chainDir a_idx := by
        rw [← hvb, hba_idx]; exact (CT.chain_endpoints_dir hnc a_idx).2
      rw [hdir] at h1
      have h2 : T.pos (CT.vert a_idx) - T.pos v = -(T.pos v - T.pos (CT.vert a_idx)) := by abel
      rw [h2, h1, hdin_eq, smul_neg, norm_sub_rev]
    have hdisp_c : T.pos (CT.vert (finRotate m b_idx)) - T.pos v = Lc • d_out := by
      have h1 := sub_eq_norm_smul_unitDir (T.pos (CT.vert b_idx))
        (T.pos (CT.vert (finRotate m b_idx)))
      rw [(CT.chain_endpoints_dir hnc b_idx).2, hvb] at h1
      exact h1
    set err_a := (pa - T.pos (CT.vert a_idx)) - (p - T.pos v)
    set err_c := (pc - T.pos (CT.vert (finRotate m b_idx))) - (p - T.pos v)
    have herr_a : ‖err_a‖ < 4 * P.δ := by
      have h1 := offsetPoly_vert_dist_lt_two_delta CT hnc P a_idx
      have h2 : ‖p - T.pos v‖ < 2 * P.δ := hvb ▸ offsetPoly_vert_dist_lt_two_delta CT hnc P b_idx
      linarith [norm_sub_le (pa - T.pos (CT.vert a_idx)) (p - T.pos v)]
    have herr_c : ‖err_c‖ < 4 * P.δ := by
      have h1 := offsetPoly_vert_dist_lt_two_delta CT hnc P (finRotate m b_idx)
      have h2 : ‖p - T.pos v‖ < 2 * P.δ := hvb ▸ offsetPoly_vert_dist_lt_two_delta CT hnc P b_idx
      linarith [norm_sub_le (pc - T.pos (CT.vert (finRotate m b_idx))) (p - T.pos v)]
    have hpa_eq : pa - p = La • d_in + err_a := by rw [← hdisp_a]; dsimp only [err_a]; abel
    have hpc_eq : pc - p = Lc • d_out + err_c := by rw [← hdisp_c]; dsimp only [err_c]; abel
    have hexp : cross2 (pa - p) (pc - p) =
        La * Lc * cross2 d_in d_out + La * cross2 d_in err_c +
        Lc * cross2 err_a d_out + cross2 err_a err_c := by
      rw [hpa_eq, hpc_eq]; simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hdin_n : ‖d_in‖ = 1 := by rw [hdin_eq, norm_neg]; exact CT.norm_chainDir hnc a_idx
    have hdout_n : ‖d_out‖ = 1 := CT.norm_chainDir hnc b_idx
    have hmain_ge : La * Lc * G.s_sin ≤ |La * Lc * cross2 d_in d_out| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hsin_b : G.s_sin ≤ |cross2 d_in d_out| := by
        have := G.hsin b_idx (hvb.symm ▸ hv_notLeaf)
        simpa only [d_in, d_out, hvb] using this
      exact mul_le_mul_of_nonneg_left hsin_b (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have herr_bound : |La * cross2 d_in err_c + Lc * cross2 err_a d_out + cross2 err_a err_c| <
        La * Lc * G.s_sin := by
      have h1 : |La * cross2 d_in err_c| ≤ La * (4 * P.δ) := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        calc La * |cross2 d_in err_c|
            ≤ La * (‖d_in‖ * ‖err_c‖) := mul_le_mul_of_nonneg_left (cross2_le_norm_mul_norm _ _)
                (norm_nonneg _)
          _ ≤ La * (1 * (4 * P.δ)) := by
              rw [hdin_n]; nlinarith [norm_nonneg (T.pos (CT.vert a_idx) - T.pos v)]
          _ = La * (4 * P.δ) := by ring
      have h2 : |Lc * cross2 err_a d_out| ≤ Lc * (4 * P.δ) := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        calc Lc * |cross2 err_a d_out|
            ≤ Lc * (‖err_a‖ * ‖d_out‖) := mul_le_mul_of_nonneg_left (cross2_le_norm_mul_norm _ _)
                (norm_nonneg _)
          _ ≤ Lc * ((4 * P.δ) * 1) := by
              rw [hdout_n]; nlinarith [norm_nonneg (T.pos (CT.vert (finRotate m b_idx)) - T.pos v)]
          _ = Lc * (4 * P.δ) := by ring
      have h3 : |cross2 err_a err_c| < (4 * P.δ) * (4 * P.δ) := by
        calc |cross2 err_a err_c| ≤ ‖err_a‖ * ‖err_c‖ := cross2_le_norm_mul_norm _ _
          _ < (4 * P.δ) * (4 * P.δ) := mul_lt_mul'' herr_a herr_c (norm_nonneg _) (norm_nonneg _)
      have htri : |La * cross2 d_in err_c + Lc * cross2 err_a d_out + cross2 err_a err_c| <
          (La + Lc) * (4 * P.δ) + (4 * P.δ) * (4 * P.δ) := by
        have ht1 := abs_add_le (La * cross2 d_in err_c + Lc * cross2 err_a d_out)
          (cross2 err_a err_c)
        have ht2 := abs_add_le (La * cross2 d_in err_c) (Lc * cross2 err_a d_out)
        linarith
      have ha_term : La * (4 * P.δ) ≤ La * Lc * G.s_sin / 4 := by
        have : 4 * P.δ ≤ Lc * G.s_sin / 4 := by nlinarith [P.hδ_sin, hLc_ge, G.hs_sin]
        nlinarith [norm_nonneg (T.pos (CT.vert a_idx) - T.pos v)]
      have hc_term : Lc * (4 * P.δ) ≤ La * Lc * G.s_sin / 4 := by
        have : 4 * P.δ ≤ La * G.s_sin / 4 := by nlinarith [P.hδ_sin, hLa_ge, G.hs_sin]
        nlinarith [norm_nonneg (T.pos (CT.vert (finRotate m b_idx)) - T.pos v)]
      have hsq_term : (4 * P.δ) * (4 * P.δ) ≤ La * Lc * G.s_sin / 4 := by
        have h1' : 4 * P.δ ≤ G.d_vert * G.s_sin / 4 := by linarith [P.hδ_sin]
        have h2' : G.d_vert * G.s_sin / 4 ≤ La / 4 := by nlinarith [hLa_ge, G.hs_sin_le, G.hd_vert]
        have h3' : G.d_vert * G.s_sin / 4 ≤ Lc * G.s_sin / 4 := by nlinarith [hLc_ge, G.hs_sin]
        nlinarith [P.hδ_pos, G.hd_vert, G.hs_sin]
      have hprod_pos : 0 < La * Lc * G.s_sin :=
        mul_pos (mul_pos (lt_of_lt_of_le G.hd_vert hLa_ge) (lt_of_lt_of_le G.hd_vert hLc_ge))
          G.hs_sin
      linarith
    have hcr_ne : cross2 (pa - p) (pc - p) ≠ 0 := by
      intro h0; rw [hexp] at h0
      have heq_neg : La * Lc * cross2 d_in d_out =
          -(La * cross2 d_in err_c + Lc * cross2 err_a d_out + cross2 err_a err_c) := by linarith
      have habs : |La * Lc * cross2 d_in d_out| =
          |La * cross2 d_in err_c + Lc * cross2 err_a d_out + cross2 err_a err_c| := by
        rw [heq_neg, abs_neg]
      linarith
    exact segment_inter_eq_left_of_cross2_ne_zero hcr_ne ⟨hza', hzb'⟩
  rcases hdi_role with h1 | h1 | ⟨r₀, hr₀1, hr₀2, h1⟩
  · rcases hdj_role with h2 | h2 | ⟨r₀', hr₀1', hr₀2', h2⟩
    · exact (hij (CT.dart_injective (h1.symm.trans (hd_eq.trans h2)))).elim
    · have hi_eq : i = finRotate m j := CT.dart_injective (h1.symm.trans (hd_eq.trans h2))
      have hvi : CT.vert i = v := by rw [CornerTour.vert_eq, ← h1]; exact hdi_v
      exact Or.inr ⟨hi_eq, hconsec_pt j i hi_eq hvi hzj hzi⟩
    · exfalso
      have hstr : IsStraightCorner T (CT.chainDart j r₀') := CT.chain_mid_straight j r₀' hr₀1' hr₀2'
      rw [← h2, ← hd_eq, h1] at hstr
      exact (isCornerDart_iff T _).mp (CT.dart_isCorner i) hstr
  · rcases hdj_role with h2 | h2 | ⟨r₀', hr₀1', hr₀2', h2⟩
    · have hj_eq : j = finRotate m i := (CT.dart_injective (h1.symm.trans (hd_eq.trans h2))).symm
      have hvj : CT.vert j = v := by rw [CornerTour.vert_eq, ← h2]; exact hdj_v
      exact Or.inl ⟨hj_eq, hconsec_pt i j hj_eq hvj hzi hzj⟩
    · exact (hij ((finRotate m).injective
        (CT.dart_injective (h1.symm.trans (hd_eq.trans h2))))).elim
    · exfalso
      have hstr : IsStraightCorner T (CT.chainDart j r₀') := CT.chain_mid_straight j r₀' hr₀1' hr₀2'
      rw [← h2, ← hd_eq, h1] at hstr
      exact (isCornerDart_iff T _).mp (CT.dart_isCorner (finRotate m i)) hstr
  · rcases hdj_role with h2 | h2 | ⟨r₀', hr₀1', hr₀2', h2⟩
    · exfalso
      have hstr : IsStraightCorner T (CT.chainDart i r₀) := CT.chain_mid_straight i r₀ hr₀1 hr₀2
      rw [← h1, hd_eq, h2] at hstr
      exact (isCornerDart_iff T _).mp (CT.dart_isCorner j) hstr
    · exfalso
      have hstr : IsStraightCorner T (CT.chainDart i r₀) := CT.chain_mid_straight i r₀ hr₀1 hr₀2
      rw [← h1, hd_eq, h2] at hstr
      exact (isCornerDart_iff T _).mp (CT.dart_isCorner (finRotate m j)) hstr
    · exfalso
      have huniq := (CT.dart_mem_unique_chain di).unique
        (y₁ := ⟨i, ⟨r₀, hr₀1, hr₀2.le⟩⟩) (y₂ := ⟨j, ⟨r₀', hr₀1', hr₀2'.le⟩⟩)
        h1.symm (h2.symm.trans hd_eq.symm)
      exact hij (congrArg Sigma.fst huniq)

/-- Two consecutive offset edges meeting at a leaf vertex `CT.vert b_idx` intersect only at
`offsetPoly CT P b_idx`. -/
private lemma offsetPoly_consec_leaf_inter {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R)
    {a_idx b_idx : Fin m} (hba : b_idx = finRotate m a_idx)
    (hleaf : IsLeafVertex T (CT.vert b_idx))
    {z : EuclideanSpace ℝ (Fin 2)}
    (hza : z ∈ (offsetPoly CT P).edgeSet ℝ a_idx)
    (hzb : z ∈ (offsetPoly CT P).edgeSet ℝ b_idx) :
    z = offsetPoly CT P b_idx := by
  classical
  set p := offsetPoly CT P b_idx
  set pa := offsetPoly CT P a_idx
  set pc := offsetPoly CT P (finRotate m b_idx)
  have hza' : z ∈ segment ℝ p pa := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, ← hba, segment_symm] at hza; exact hza
  have hzb' : z ∈ segment ℝ p pc := by
    rw [Polygon.edgeSet, affineSegment_eq_segment] at hzb; exact hzb
  set v := T.pos (CT.vert b_idx)
  set u := CT.chainDir b_idx
  set n := CT.rightNormal b_idx
  have hu_n : ‖u‖ = 1 := CT.norm_chainDir hnc b_idx
  have hprev : (finRotate m).symm b_idx = a_idx := by rw [hba, Equiv.symm_apply_apply]
  have hua : CT.chainDir a_idx = -u := by
    have h1 := CT.chainDart_unitDir a_idx (CT.chainLen_pos a_idx) le_rfl
    rw [CornerTour.chainDart_eq, CT.chain_end a_idx, ← hba] at h1
    have hnx := nextDart_at_leaf hnc (d := CT.dart b_idx) hleaf
    have h2 : u = unitDir v (T.pos (CT.dart b_idx).1.1) := by
      change unitDir (T.pos (CT.vert b_idx)) (T.pos (nextDart T (CT.dart b_idx)).1.2) = _
      rw [hnx]
    rw [h2, ← h1, show v = T.pos (CT.dart b_idx).1.2 from rfl, unitDir_symm]
  have hna : CT.rightNormal a_idx = -n := by
    change -rot90 (CT.chainDir a_idx) = -(-rot90 u)
    rw [hua, rot90_neg]
  -- Compute cross2 in orthonormal basis `(u, n)`: `cross2 w₁ w₂ = -(⟨w₁, u⟩ * ⟨w₂, n⟩ - ⟨w₁, n⟩ *
  -- ⟨w₂, u⟩)`.
  have hcross_onb : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2),
      cross2 w₁ w₂ = -(inner ℝ w₁ u * inner ℝ w₂ n - inner ℝ w₁ n * inner ℝ w₂ u) := by
    intro w₁ w₂
    have hun2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq u
      rw [hu_n, one_pow, Fin.sum_univ_two] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq.symm
    have hn0 : n 0 = u 1 := by
      change (-rot90 u) 0 = u 1; rw [PiLp.neg_apply, rot90_zero, neg_neg]
    have hn1 : n 1 = -u 0 := by
      change (-rot90 u) 1 = -u 0; rw [PiLp.neg_apply, rot90_one]
    simp only [cross2_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, hn0, hn1]
    linear_combination (w₁ 1 * w₂ 0 - w₁ 0 * w₂ 1) * hun2
  -- Extract coordinates `(dx_a, dh_a)` of `pa - p` and `(dx_c, dh_c)` of `pc - p` in `(u, n)`!
  have hcb := offsetPoly_chain_endpoints_coords CT hnc hmin hs P b_idx
  have hca := offsetPoly_chain_endpoints_coords CT hnc hmin hs P a_idx
  have hcb0 := hcb.1; simp only [hleaf, hprev, ↓reduceIte] at hcb0
  have hca1 := hca.2; rw [← hba] at hca1; simp only [hleaf, ↓reduceIte] at hca1
  set La := ‖v - T.pos (CT.vert a_idx)‖
  set Lb := ‖T.pos (CT.vert (finRotate m b_idx)) - v‖
  have hLa_ge : G.d_vert ≤ La := G.hvert (CT.vert b_idx) (CT.vert a_idx)
    (fun h ↦ (CT.chain_endpoints_dir hnc a_idx).1 (by rw [← hba, ← h]))
  have hLb_ge : G.d_vert ≤ Lb := G.hvert (CT.vert (finRotate m b_idx)) (CT.vert b_idx)
    (fun h ↦ (CT.chain_endpoints_dir hnc b_idx).1 (congrArg T.pos h.symm))
  have hδ_lt_dv : 4 * P.δ < G.d_vert := by
    have : 0 ≤ Real.sqrt (2 / G.c_gap) := Real.sqrt_nonneg _
    nlinarith [P.hδ_ray, P.hδ_pos]
  -- Coordinates of `pc - v` along `u`:
  have hxc_ge : Lb - P.δ / 4 ≤ inner ℝ (pc - v) u := by
    have hcb1 := hcb.2
    by_cases hlc : IsLeafVertex T (CT.vert (finRotate m b_idx))
    · simp only [hlc, ↓reduceIte] at hcb1; linarith [hcb1.1, P.hδ_pos]
    · simp only [hlc, ↓reduceIte] at hcb1; linarith [(abs_le.mp hcb1.1).1]
  -- Coordinates of `pa - v` along `u` and `n`:
  have hva_disp : T.pos (CT.vert a_idx) - v = La • u := by
    have h1 := sub_eq_norm_smul_unitDir (T.pos (CT.vert a_idx)) v
    have hdir : unitDir (T.pos (CT.vert a_idx)) v = -u := by
      change unitDir (T.pos (CT.vert a_idx)) (T.pos (CT.vert b_idx)) = -u
      rw [← hua, hba]; exact (CT.chain_endpoints_dir hnc a_idx).2
    rw [hdir, smul_neg] at h1
    have h2 : T.pos (CT.vert a_idx) - v = -(v - T.pos (CT.vert a_idx)) := by abel
    rw [h2, h1, neg_neg]
  have hxa_ge : La - P.δ / 4 ≤ inner ℝ (pa - v) u := by
    have hca0 := hca.1
    have hsplit : pa - v = (pa - T.pos (CT.vert a_idx)) + La • u := by rw [← hva_disp]; abel
    rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow,
      mul_one]
    have hneg_u : inner ℝ (pa - T.pos (CT.vert a_idx)) u =
        -inner ℝ (pa - T.pos (CT.vert a_idx)) (CT.chainDir a_idx) := by
      rw [hua, inner_neg_right, neg_neg]
    rw [hneg_u]
    by_cases hla : IsLeafVertex T (CT.vert a_idx)
    · simp only [hla, ↓reduceIte] at hca0; linarith [hca0.1, P.hδ_pos]
    · simp only [hla, ↓reduceIte] at hca0; linarith [(abs_le.mp hca0.1).2]
  have hdxa_pos : 0 < inner ℝ (pa - p) u := by
    have : pa - p = (pa - v) - (p - v) := by abel
    rw [this, inner_sub_left, hcb0.1]; linarith [P.hδ_pos]
  have hdxc_pos : 0 < inner ℝ (pc - p) u := by
    have : pc - p = (pc - v) - (p - v) := by abel
    rw [this, inner_sub_left, hcb0.1]; linarith [P.hδ_pos]
  -- Compute `inner (pa - v) n` and `inner (pc - v) n` and check `dx_a * dh_c - dh_a * dx_c > 0`!
  have hva_n : inner ℝ (pa - v) n =
    -inner ℝ (pa - T.pos (CT.vert a_idx)) (CT.rightNormal a_idx) := by
    have hsplit : pa - v = (pa - T.pos (CT.vert a_idx)) + La • u := by rw [← hva_disp]; abel
    have hun : inner ℝ u n = 0 := by
      rw [show n = -rot90 u from rfl, inner_neg_right, inner_self_rot90, neg_zero]
    rw [hsplit, inner_add_left, real_inner_smul_left, hun, mul_zero, add_zero, hna,
      inner_neg_right, neg_neg]
  have hcr_pos : 0 < inner ℝ (pa - p) u * inner ℝ (pc - p) n -
      inner ℝ (pa - p) n * inner ℝ (pc - p) u := by
    have hda : inner ℝ (pa - p) n = inner ℝ (pa - v) n - inner ℝ (p - v) n := by
      have : pa - p = (pa - v) - (p - v) := by abel
      rw [this, inner_sub_left]
    have hdc : inner ℝ (pc - p) n = inner ℝ (pc - v) n - inner ℝ (p - v) n := by
      have : pc - p = (pc - v) - (p - v) := by abel
      rw [this, inner_sub_left]
    rw [hda, hdc]
    by_cases hLb : IsLeafToLeafChain CT b_idx
    · have hLb' := (isLeafToLeafChain_iff CT b_idx).mp hLb
      have hnotLa : ¬ IsLeafToLeafChain CT a_idx := fun hLa ↦
        let hLa' := (isLeafToLeafChain_iff CT a_idx).mp hLa
        CT.not_both_adjacent_leafToLeaf hnc hmin hs a_idx
          ⟨hLa'.1, hba ▸ hLa'.2, hba ▸ hLb'.2⟩
      have hnot_la : ¬ IsLeafVertex T (CT.vert a_idx) := fun hla ↦
        hnotLa ((isLeafToLeafChain_iff CT a_idx).mpr ⟨hla, hba ▸ hleaf⟩)
      have hca0 := hca.1; simp only [hnot_la, ↓reduceIte] at hca0
      have hcb1 := hcb.2; simp only [hLb'.2, hLb, ↓reduceIte] at hcb1
      have hp_n := hcb0.2; simp only [hLb, ↓reduceIte] at hp_n
      rw [hva_n, hca0.2, hcb1.2, hp_n, sub_self, mul_zero, zero_sub]
      nlinarith [P.hε_pos, P.hη_pos]
    · by_cases hLa : IsLeafToLeafChain CT a_idx
      · have hLa' := (isLeafToLeafChain_iff CT a_idx).mp hLa
        have hnot_lc : ¬ IsLeafVertex T (CT.vert (finRotate m b_idx)) := fun hlc ↦
          hLb ((isLeafToLeafChain_iff CT b_idx).mpr ⟨hleaf, hlc⟩)
        have hca0 := hca.1; simp only [hLa'.1, hLa, ↓reduceIte] at hca0
        have hcb1 := hcb.2; simp only [hnot_lc, ↓reduceIte] at hcb1
        have hp_n := hcb0.2; simp only [hLb, hLa, ↓reduceIte] at hp_n
        rw [hva_n, hca0.2, hcb1.2, hp_n, sub_self, zero_mul, sub_zero]
        nlinarith [P.hε_pos, P.hη_pos]
      · have hnot_la : ¬ IsLeafVertex T (CT.vert a_idx) := fun hla ↦
          hLa ((isLeafToLeafChain_iff CT a_idx).mpr ⟨hla, hba ▸ hleaf⟩)
        have hnot_lc : ¬ IsLeafVertex T (CT.vert (finRotate m b_idx)) := fun hlc ↦
          hLb ((isLeafToLeafChain_iff CT b_idx).mpr ⟨hleaf, hlc⟩)
        have hca0 := hca.1; simp only [hnot_la, ↓reduceIte] at hca0
        have hcb1 := hcb.2; simp only [hnot_lc, ↓reduceIte] at hcb1
        have hp_n := hcb0.2; simp only [hLb, hLa, ↓reduceIte] at hp_n
        rw [hva_n, hca0.2, hcb1.2, hp_n]
        nlinarith [P.hε_pos]
  have hcr_ne : cross2 (pa - p) (pc - p) ≠ 0 := by rw [hcross_onb]; linarith
  exact segment_inter_eq_left_of_cross2_ne_zero hcr_ne ⟨hza', hzb'⟩

/-- The offset polygon `offsetPoly CT P` is a simple planar polygon. -/
theorem offsetPoly_isSimple {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) (hnc : T.IsNoncrossing) (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {R : ℝ} (P : OffsetParams G R) :
    (offsetPoly CT P).IsSimple ℝ := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  refine ⟨?_, ?_⟩
  · -- Nondegenerate edges:
    intro i hEq
    have hdv := G.hvert (CT.vert (finRotate m i)) (CT.vert i)
      (fun h ↦ (CT.chain_endpoints_dir hnc i).1 (congrArg T.pos h.symm))
    have h1 := offsetPoly_vert_dist_lt_two_delta CT hnc P i
    have h2 := offsetPoly_vert_dist_lt_two_delta CT hnc P (finRotate m i)
    have htri : ‖T.pos (CT.vert (finRotate m i)) - T.pos (CT.vert i)‖ ≤
        ‖offsetPoly CT P i - T.pos (CT.vert i)‖ +
        ‖offsetPoly CT P (finRotate m i) - T.pos (CT.vert (finRotate m i))‖ := by
      have : T.pos (CT.vert (finRotate m i)) - T.pos (CT.vert i) =
          (offsetPoly CT P i - T.pos (CT.vert i)) -
          (offsetPoly CT P (finRotate m i) - T.pos (CT.vert (finRotate m i))) := by
        rw [hEq]; abel
      rw [this]; linarith [norm_sub_le (offsetPoly CT P i - T.pos (CT.vert i))
        (offsetPoly CT P (finRotate m i) - T.pos (CT.vert (finRotate m i)))]
    have h4δ : 4 * P.δ < G.d_vert := by
      have : 0 ≤ Real.sqrt (2 / G.c_gap) := Real.sqrt_nonneg _
      nlinarith [P.hδ_ray, P.hδ_pos]
    linarith
  · -- Edge intersections:
    intro i j z hij hzi hzj
    obtain ⟨y₁, hy₁, hzy₁⟩ :=
      mem_closedThickening_iff.mp (offsetPoly_edge_subset_thickening CT hnc P i hzi)
    obtain ⟨y₂, hy₂, hzy₂⟩ :=
      mem_closedThickening_iff.mp (offsetPoly_edge_subset_thickening CT hnc P j hzj)
    rw [CT.chainSeg_eq_biUnion hnc i] at hy₁
    rw [CT.chainSeg_eq_biUnion hnc j] at hy₂
    simp only [Set.mem_iUnion, exists_prop] at hy₁ hy₂
    obtain ⟨r₁, hr₁, hy₁_r⟩ := hy₁
    obtain ⟨r₂, hr₂, hy₂_r⟩ := hy₂
    set dr₁ := CT.chainDart i r₁
    set dr₂ := CT.chainDart j r₂
    set e₁ := s(dr₁.1.1, dr₁.1.2)
    set e₂ := s(dr₂.1.1, dr₂.1.2)
    have hy₁₂ : ‖y₁ - y₂‖ ≤ 4 * P.δ := by
      have : y₁ - y₂ = (z - y₂) - (z - y₁) := by abel
      rw [this]; linarith [norm_sub_le (z - y₂) (z - y₁)]
    by_cases hdisj : ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)
    · exfalso
      have hsep := G.hsep e₁ ((SimpleGraph.mem_edgeSet ..).mpr dr₁.2)
        e₂ ((SimpleGraph.mem_edgeSet ..).mpr dr₂.2) hdisj
        y₁ (by simpa [e₁, GeometricTree.sym2Segment_mk] using hy₁_r)
        y₂ (by simpa [e₂, GeometricTree.sym2Segment_mk] using hy₂_r)
      linarith [P.hδ_sep, P.hδ_pos]
    · by_cases heq_e : e₁ = e₂
      · -- Case B: same undirected edge `e₁ = e₂`!
        have hdr_ne : dr₁ ≠ dr₂ := fun hEq ↦ by
          have huniq := (CT.dart_mem_unique_chain dr₁).unique
            (y₁ := ⟨i, ⟨r₁, (Finset.mem_Icc.mp hr₁).1, (Finset.mem_Icc.mp hr₁).2⟩⟩)
            (y₂ := ⟨j, ⟨r₂, (Finset.mem_Icc.mp hr₂).1, (Finset.mem_Icc.mp hr₂).2⟩⟩)
            rfl hEq.symm
          exact hij (congrArg Sigma.fst huniq)
        have hrev : dr₂.1.1 = dr₁.1.2 ∧ dr₂.1.2 = dr₁.1.1 := by
          rcases Sym2.eq_iff.mp heq_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (hdr_ne (Subtype.ext (Prod.ext h1 h2))).elim
          · exact ⟨h2.symm, h1.symm⟩
        have hdir_opp : CT.chainDir j = -CT.chainDir i := by
          have h1 := CT.chainDart_unitDir i (Finset.mem_Icc.mp hr₁).1 (Finset.mem_Icc.mp hr₁).2
          have h2 := CT.chainDart_unitDir j (Finset.mem_Icc.mp hr₂).1 (Finset.mem_Icc.mp hr₂).2
          rw [← h2, hrev.1, hrev.2, unitDir_symm, h1]
        have hnorm_opp : CT.rightNormal j = -CT.rightNormal i := by
          rw [CornerTour.rightNormal_eq, CornerTour.rightNormal_eq, hdir_opp, rot90_neg, neg_neg]
        -- Show `inner (z - a_j) n_j = -inner (z - a_i) n_i`, so they cannot both be `> 0`!
        have hht_opp : inner ℝ (z - T.pos (CT.vert j)) (CT.rightNormal j) =
            -inner ℝ (z - T.pos (CT.vert i)) (CT.rightNormal i) := by
          have hmid_i : T.pos dr₁.1.2 ∈ CT.chainSeg i := by
            rw [CT.chainSeg_eq_biUnion hnc i]
            exact Set.mem_iUnion₂.mpr ⟨r₁, hr₁, right_mem_segment ℝ _ _⟩
          have hmid_j : T.pos dr₁.1.2 ∈ CT.chainSeg j := by
            rw [CT.chainSeg_eq_biUnion hnc j, ← hrev.1]
            exact Set.mem_iUnion₂.mpr ⟨r₂, hr₂, left_mem_segment ℝ _ _⟩
          have hzero_n : ∀ (k : Fin m), T.pos dr₁.1.2 ∈ CT.chainSeg k →
              inner ℝ (T.pos dr₁.1.2 - T.pos (CT.vert k)) (CT.rightNormal k) = 0 := by
            intro k hk
            rcases hk with ⟨s₁, t₁, _, _, hst₁, hEq⟩
            have hba : T.pos (CT.vert (finRotate m k)) - T.pos (CT.vert k) =
                ‖T.pos (CT.vert (finRotate m k)) - T.pos (CT.vert k)‖ • CT.chainDir k := by
              have h := sub_eq_norm_smul_unitDir (T.pos (CT.vert k))
                (T.pos (CT.vert (finRotate m k)))
              rwa [(CT.chain_endpoints_dir hnc k).2] at h
            have hdisp : T.pos dr₁.1.2 - T.pos (CT.vert k) =
                (t₁ * ‖T.pos (CT.vert (finRotate m k)) - T.pos (CT.vert k)‖) • CT.chainDir k := by
              rw [← hEq, ← smul_smul, ← hba]
              have hs₁' : s₁ = 1 - t₁ := by linarith
              rw [hs₁']; module
            have hun : inner ℝ (CT.chainDir k) (CT.rightNormal k) = 0 := by
              rw [CornerTour.rightNormal_eq, inner_neg_right, inner_self_rot90, neg_zero]
            rw [hdisp, real_inner_smul_left, hun, mul_zero]
          have h1 : inner ℝ (z - T.pos (CT.vert i)) (CT.rightNormal i) =
              inner ℝ (z - T.pos dr₁.1.2) (CT.rightNormal i) := by
            have : z - T.pos (CT.vert i) =
              (z - T.pos dr₁.1.2) + (T.pos dr₁.1.2 - T.pos (CT.vert i)) := by
              abel
            rw [this, inner_add_left, hzero_n i hmid_i, add_zero]
          have h2 : inner ℝ (z - T.pos (CT.vert j)) (CT.rightNormal j) =
              inner ℝ (z - T.pos dr₁.1.2) (CT.rightNormal j) := by
            have : z - T.pos (CT.vert j) =
              (z - T.pos dr₁.1.2) + (T.pos dr₁.1.2 - T.pos (CT.vert j)) := by
              abel
            rw [this, inner_add_left, hzero_n j hmid_j, add_zero]
          rw [h1, h2, hnorm_opp, inner_neg_right]
        -- Helper: if `‖z - T.pos (CT.vert k_L)‖ < 2 * P.δ` for a leaf `k_L`, then ANY chain `q`
        -- with `z ∈ edgeSet q` must be `k_L` or `(finRotate m).symm k_L`!
        have hleaf_chains : ∀ (k_L q : Fin m), IsLeafVertex T (CT.vert k_L) →
            ‖z - T.pos (CT.vert k_L)‖ < 2 * P.δ → z ∈ (offsetPoly CT P).edgeSet ℝ q →
            q = k_L ∨ q = (finRotate m).symm k_L := by
          intro k_L q hleaf hdist hzq
          obtain ⟨yq, hyq, hzyq⟩ :=
            mem_closedThickening_iff.mp (offsetPoly_edge_subset_thickening CT hnc P q hzq)
          rw [CT.chainSeg_eq_biUnion hnc q] at hyq
          simp only [Set.mem_iUnion, exists_prop] at hyq
          obtain ⟨rq, hrq, hyq_r⟩ := hyq
          set dq := CT.chainDart q rq
          set eq := s(dq.1.1, dq.1.2)
          set dL := CT.dart k_L
          set eL := s(dL.1.1, dL.1.2)
          have hye_dist : ‖yq - T.pos (CT.vert k_L)‖ < 4 * P.δ := by
            have : yq - T.pos (CT.vert k_L) = (z - T.pos (CT.vert k_L)) - (z - yq) := by abel
            rw [this]; linarith [norm_sub_le (z - T.pos (CT.vert k_L)) (z - yq)]
          have heq_eq_eL : eq = eL := by
            by_contra hne_e
            by_cases hdisj_e : ∀ v : V, ¬(v ∈ eq ∧ v ∈ eL)
            · have hsep := G.hsep eq ((SimpleGraph.mem_edgeSet ..).mpr dq.2)
                eL ((SimpleGraph.mem_edgeSet ..).mpr dL.2) hdisj_e
                yq (by simpa [eq, GeometricTree.sym2Segment_mk] using hyq_r)
                (T.pos (CT.vert k_L)) (by
                  simp only [eL, GeometricTree.sym2Segment_mk]
                  exact right_mem_segment ℝ (T.pos dL.1.1) (T.pos dL.1.2))
              linarith [P.hδ_sep, P.hδ_pos]
            · push Not at hdisj_e
              obtain ⟨w, hwq, hwL⟩ := hdisj_e
              have hw_eq : w = dL.1.1 := by
                rcases Sym2.mem_iff.mp hwL with rfl | hvl
                · rfl
                · exfalso
                  obtain ⟨w₀, _, huniq⟩ := (isLeafVertex_iff T _).mp hleaf
                  rcases Sym2.mem_iff.mp hwq with h1 | h1
                  · have h1' : dq.1.1 = CT.vert k_L := h1.symm.trans hvl
                    have h2 : dq.1.2 = dL.1.1 :=
                      (huniq _ (h1' ▸ dq.2)).trans (huniq _ dL.2.symm).symm
                    exact hne_e (by simp only [eq, eL, ← h1, hvl, h2, Sym2.eq_swap])
                  · have h1' : dq.1.2 = CT.vert k_L := h1.symm.trans hvl
                    have h2 : dq.1.1 = dL.1.1 :=
                      (huniq _ (h1' ▸ dq.2.symm)).trans (huniq _ dL.2.symm).symm
                    exact hne_e (by simp only [eq, eL, ← h1, hvl, h2])
              subst hw_eq
              obtain ⟨wq, hwwq, hyq_seg, heq_eq⟩ : ∃ wq : V, T.graph.Adj dL.1.1 wq ∧
                  yq ∈ segment ℝ (T.pos dL.1.1) (T.pos wq) ∧ eq = s(dL.1.1, wq) := by
                rcases Sym2.mem_iff.mp hwq with h1 | h1
                · exact ⟨dq.1.2, h1 ▸ dq.2, h1 ▸ hyq_r, by simp only [eq, ← h1]⟩
                · exact ⟨dq.1.1, h1 ▸ dq.2.symm,
                    by rwa [segment_symm, h1],
                    by simp only [eq, ← h1, Sym2.eq_swap]⟩
              have hwq_ne : wq ≠ dL.1.2 := fun h ↦ hne_e (heq_eq.trans (h ▸ rfl))
              have ⟨t₂, ht₂, hyq_ray⟩ :
                  ∃ t₂ : ℝ, 0 ≤ t₂ ∧
                    yq = T.pos dL.1.1 + t₂ • unitDir (T.pos dL.1.1) (T.pos wq) := by
                rcases hyq_seg with ⟨s₂, t₂, _, ht₂, hst₂, rfl⟩
                refine ⟨t₂ * ‖T.pos wq - T.pos dL.1.1‖, mul_nonneg ht₂ (norm_nonneg _), ?_⟩
                have : s₂ = 1 - t₂ := by linarith
                rw [this, ← smul_smul, ← sub_eq_norm_smul_unitDir]; module
              have hvL_ray : T.pos dL.1.2 =
                  T.pos dL.1.1 + ‖T.pos dL.1.2 - T.pos dL.1.1‖ •
                    unitDir (T.pos dL.1.1) (T.pos dL.1.2) := by
                rw [← sub_eq_norm_smul_unitDir]; abel
              have hu1_n : ‖unitDir (T.pos dL.1.1) (T.pos dL.1.2)‖ = 1 :=
                norm_unitDir (fun h ↦ dL.2.ne (hnc_raw.2.1 h))
              have hu2_n : ‖unitDir (T.pos dL.1.1) (T.pos wq)‖ = 1 :=
                norm_unitDir (fun h ↦ hwwq.ne (hnc_raw.2.1 h))
              have hud_ne : unitDir (T.pos dL.1.1) (T.pos dL.1.2) ≠
                  unitDir (T.pos dL.1.1) (T.pos wq) := fun h ↦
                hwq_ne.symm (noncrossing_dirAngle_inj hnc dL.2 hwwq
                  ((unitDir_eq_iff_dirAngle_eq (fun h' ↦ dL.2.ne (hnc_raw.2.1 h'))
                    (fun h' ↦ hwwq.ne (hnc_raw.2.1 h'))).mp h))
              have hle := norm_sub_le_of_close_two_rays (v := T.pos dL.1.1) (z := T.pos dL.1.2)
                (r := 4 * P.δ) hu1_n hu2_n hud_ne (norm_nonneg _) ht₂
                (by linarith [P.hδ_pos])
                (by rw [← hvL_ray, sub_self, norm_zero]; linarith [P.hδ_pos])
                (by rw [← hyq_ray, norm_sub_rev]; exact hye_dist.le)
              have hgap_v := G.hgap dL.1.1 dL.1.2 wq dL.2 hwwq hwq_ne.symm
              have hsq_le : Real.sqrt (2 / (1 - inner ℝ (unitDir (T.pos dL.1.1) (T.pos dL.1.2))
                  (unitDir (T.pos dL.1.1) (T.pos wq)))) ≤ Real.sqrt (2 / G.c_gap) :=
                Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) G.hc_gap hgap_v)
              have h1 : (1 + 2 * Real.sqrt (2 / (1 - inner ℝ (unitDir (T.pos dL.1.1) (T.pos dL.1.2))
                  (unitDir (T.pos dL.1.1) (T.pos wq))))) * (4 * P.δ) ≤
                  (1 + 2 * Real.sqrt (2 / G.c_gap)) * (4 * P.δ) :=
                mul_le_mul_of_nonneg_right (by linarith) (by linarith [P.hδ_pos])
              have hdv := G.hvert dL.1.2 dL.1.1 dL.2.ne'
              linarith [P.hδ_ray, P.hδ_pos]
          -- Extract the unique 2 chains containing `eL`!
          have hmem_vL : CT.vert k_L ∈ eq := heq_eq_eL ▸ Sym2.mem_mk_right dL.1.1 dL.1.2
          have hdq_cases : dq = CT.chainDart k_L 1 ∨
              dq = CT.chainDart ((finRotate m).symm k_L)
                (CT.chainLen ((finRotate m).symm k_L)) := by
            have h1_eq : CT.chainDart k_L 1 = ⟨(dL.1.2, dL.1.1), dL.2.symm⟩ := by
              rw [CornerTour.chainDart_eq, Function.iterate_one]; exact nextDart_at_leaf hnc hleaf
            have h2_eq : CT.chainDart ((finRotate m).symm k_L)
                (CT.chainLen ((finRotate m).symm k_L)) = dL := by
              rw [CornerTour.chainDart_eq, CT.chain_end, Equiv.apply_symm_apply]
            rcases Sym2.eq_iff.mp heq_eq_eL with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (h2_eq.symm ▸ Subtype.ext (Prod.ext h1 h2))
            · exact Or.inl (h1_eq.symm ▸ Subtype.ext (Prod.ext h1 h2))
          rcases hdq_cases with h1 | h2
          · left
            have huniq := (CT.dart_mem_unique_chain dq).unique
              (y₁ := ⟨q, ⟨rq, (Finset.mem_Icc.mp hrq).1, (Finset.mem_Icc.mp hrq).2⟩⟩)
              (y₂ := ⟨k_L, ⟨1, le_rfl, CT.chainLen_pos k_L⟩⟩) rfl h1.symm
            exact congrArg Sigma.fst huniq
          · right
            have huniq := (CT.dart_mem_unique_chain dq).unique
              (y₁ := ⟨q, ⟨rq, (Finset.mem_Icc.mp hrq).1, (Finset.mem_Icc.mp hrq).2⟩⟩)
              (y₂ := ⟨(finRotate m).symm k_L, ⟨CT.chainLen ((finRotate m).symm k_L),
                CT.chainLen_pos _, le_rfl⟩⟩) rfl h2.symm
            exact congrArg Sigma.fst huniq
        have hresolve_leaf : ∀ k_L : Fin m, IsLeafVertex T (CT.vert k_L) →
            ‖z - T.pos (CT.vert k_L)‖ < 2 * P.δ →
            (j = finRotate m i ∧ z = offsetPoly CT P j) ∨
            (i = finRotate m j ∧ z = offsetPoly CT P i) := by
          intro k_L hleaf hdist
          rcases hleaf_chains k_L i hleaf hdist hzi with hi_k | hi_prev <;>
          rcases hleaf_chains k_L j hleaf hdist hzj with hj_k | hj_prev
          · exact (hij (hi_k.trans hj_k.symm)).elim
          · have hi_eq : i = finRotate m j := by rw [hi_k, hj_prev, Equiv.apply_symm_apply]
            exact Or.inr ⟨hi_eq,
              offsetPoly_consec_leaf_inter CT hnc hmin hs P hi_eq (hi_k ▸ hleaf) hzj hzi⟩
          · have hj_eq : j = finRotate m i := by rw [hj_k, hi_prev, Equiv.apply_symm_apply]
            exact Or.inl ⟨hj_eq,
              offsetPoly_consec_leaf_inter CT hnc hmin hs P hj_eq (hj_k ▸ hleaf) hzi hzj⟩
          · exact (hij (hi_prev.trans hj_prev.symm)).elim
        rcases offsetPoly_edge_height_or_leaf CT hnc hmin hs P i hzi with
          hi_pos | ⟨hl0, _, _, hdist⟩ | ⟨hl1, _, _, hdist⟩
        · rcases offsetPoly_edge_height_or_leaf CT hnc hmin hs P j hzj with
            hj_pos | ⟨hl0, _, _, hdist⟩ | ⟨hl1, _, _, hdist⟩
          · linarith
          · exact hresolve_leaf j hl0 hdist
          · exact hresolve_leaf (finRotate m j) hl1 hdist
        · exact hresolve_leaf i hl0 hdist
        · exact hresolve_leaf (finRotate m i) hl1 hdist
      · -- Case C: `e₁ ≠ e₂`, sharing a common vertex `v` (necessarily non-leaf)!
        push Not at hdisj
        obtain ⟨v, hv₁, hv₂⟩ := hdisj
        have ⟨w₁, hvw₁, hy₁_seg, he₁_eq⟩ : ∃ w₁ : V, T.graph.Adj v w₁ ∧
            y₁ ∈ segment ℝ (T.pos v) (T.pos w₁) ∧ e₁ = s(v, w₁) := by
          rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
          · exact ⟨dr₁.1.2, dr₁.2, hy₁_r, rfl⟩
          · exact ⟨dr₁.1.1, dr₁.2.symm, by rwa [segment_symm], Sym2.eq_swap⟩
        have ⟨w₂, hvw₂, hy₂_seg, he₂_eq⟩ : ∃ w₂ : V, T.graph.Adj v w₂ ∧
            y₂ ∈ segment ℝ (T.pos v) (T.pos w₂) ∧ e₂ = s(v, w₂) := by
          rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
          · exact ⟨dr₂.1.2, dr₂.2, hy₂_r, rfl⟩
          · exact ⟨dr₂.1.1, dr₂.2.symm, by rwa [segment_symm], Sym2.eq_swap⟩
        have hw_ne : w₁ ≠ w₂ := fun h ↦ heq_e (he₁_eq.trans (h ▸ he₂_eq.symm))
        have hv_notLeaf : ¬ IsLeafVertex T v := fun hlv ↦ by
          obtain ⟨w₀, _, huniq⟩ := (isLeafVertex_iff T v).mp hlv
          exact hw_ne ((huniq w₁ hvw₁).trans (huniq w₂ hvw₂).symm)
        have ⟨t₁, ht₁, hy₁_ray⟩ :
            ∃ t₁ : ℝ, 0 ≤ t₁ ∧ y₁ = T.pos v + t₁ • unitDir (T.pos v) (T.pos w₁) := by
          rcases hy₁_seg with ⟨s₁, t₁, _, ht₁, hst₁, rfl⟩
          refine ⟨t₁ * ‖T.pos w₁ - T.pos v‖, mul_nonneg ht₁ (norm_nonneg _), ?_⟩
          have : s₁ = 1 - t₁ := by linarith
          rw [this, ← smul_smul, ← sub_eq_norm_smul_unitDir]; module
        have ⟨t₂, ht₂, hy₂_ray⟩ :
            ∃ t₂ : ℝ, 0 ≤ t₂ ∧ y₂ = T.pos v + t₂ • unitDir (T.pos v) (T.pos w₂) := by
          rcases hy₂_seg with ⟨s₂, t₂, _, ht₂, hst₂, rfl⟩
          refine ⟨t₂ * ‖T.pos w₂ - T.pos v‖, mul_nonneg ht₂ (norm_nonneg _), ?_⟩
          have : s₂ = 1 - t₂ := by linarith
          rw [this, ← smul_smul, ← sub_eq_norm_smul_unitDir]; module
        have hu1_n : ‖unitDir (T.pos v) (T.pos w₁)‖ = 1 :=
          norm_unitDir (fun h ↦ hvw₁.ne (hnc_raw.2.1 h))
        have hu2_n : ‖unitDir (T.pos v) (T.pos w₂)‖ = 1 :=
          norm_unitDir (fun h ↦ hvw₂.ne (hnc_raw.2.1 h))
        have hud_ne : unitDir (T.pos v) (T.pos w₁) ≠ unitDir (T.pos v) (T.pos w₂) := fun h ↦
          hw_ne (noncrossing_dirAngle_inj hnc hvw₁ hvw₂
            ((unitDir_eq_iff_dirAngle_eq (fun h' ↦ hvw₁.ne (hnc_raw.2.1 h'))
              (fun h' ↦ hvw₂.ne (hnc_raw.2.1 h'))).mp h))
        have hz_close : ‖z - T.pos v‖ < G.d_vert / 2 := by
          have hle := norm_sub_le_of_close_two_rays (v := T.pos v) (z := z) (r := 2 * P.δ)
            hu1_n hu2_n hud_ne ht₁ ht₂
            (by linarith [P.hδ_pos]) (by rwa [← hy₁_ray]) (by rwa [← hy₂_ray])
          have hgap_v := G.hgap v w₁ w₂ hvw₁ hvw₂ hw_ne
          have hsq_le : Real.sqrt (2 / (1 - inner ℝ (unitDir (T.pos v) (T.pos w₁))
              (unitDir (T.pos v) (T.pos w₂)))) ≤ Real.sqrt (2 / G.c_gap) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) G.hc_gap hgap_v)
          have h1 : (1 + 2 * Real.sqrt (2 / (1 - inner ℝ (unitDir (T.pos v) (T.pos w₁))
              (unitDir (T.pos v) (T.pos w₂))))) * (2 * P.δ) ≤
              (1 + 2 * Real.sqrt (2 / G.c_gap)) * (2 * P.δ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith [P.hδ_pos])
          linarith [P.hδ_ray, P.hδ_pos]
        exact offsetPoly_inter_at_nonleaf CT hnc hmin hs P hij hv_notLeaf hr₁ hr₂ hv₁ hv₂ hzi hzj
          hz_close

end Simplicity

end Papers.arxiv_2303_04350
