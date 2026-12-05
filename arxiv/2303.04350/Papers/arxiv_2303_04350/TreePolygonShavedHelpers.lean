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

public import Papers.arxiv_2303_04350.TreePolygon
public import Papers.arxiv_2303_04350.TreePolygonShavedSimple

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Geometry and Leg-Height Helpers for the Shaved Polygon (`arXiv:2303.04350`, Section 4)

This module supplies shared geometric lemmas for the enclosure and avoidance proofs of
`shavedPoly CT SP`:

* `cross2_pos_of_mem_openWedge`: strictly convex open wedges have positive cross products against
  both bounding rays.
* `norm_sub_le_of_close_adj_edges`: distance bound to a shared tree vertex for a point close to
  two distinct incident edges.
* `cross2_leg_ne_zero_of_not_mem`: any tree edge leaving a non-leaf vertex on a leg `p ∈ B` to a
  neighbor off `segment p.1 p.2` is non-collinear with `u_p`.
* `exists_leg_edge_mem`: every point on a leg segment `segment p.1 p.2` lies on a tree edge whose
  endpoints both lie on `segment p.1 p.2`.
* `shavedPoly_edge_mem_near_leaf`: any edge of `shavedPoly CT SP` within `< 2 * SP.P.δ` of a leaf
  `CT.vert k_L` is one of the two incident chains `k_L` or `(finRotate m).symm k_L`.
* `shavedPoly_return_leg_height_gt`, `shavedPoly_fwd_leg_leaf_height_pos`, and
  `shavedPoly_fwd_leg_avoidF_height_neg`: height separations along return and final shaved chains.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

/-! ### Convex Wedge, Adjacent-Edge Distance, and Leg Helpers -/

section BasicShavedHelpers

/-- For unit vectors `d_a, d_b` forming a strictly convex wedge (`0 < cross2 d_a d_b`), every
point `z ∈ OpenWedge v d_a d_b` satisfies `0 < cross2 d_a (z - v)` and `0 < cross2 (z - v) d_b`. -/
theorem cross2_pos_of_mem_openWedge {v z d_a d_b : EuclideanSpace ℝ (Fin 2)}
    (ha : ‖d_a‖ = 1) (hb : ‖d_b‖ = 1) (hcv : 0 < cross2 d_a d_b)
    (hz : z ∈ OpenWedge v d_a d_b) :
    0 < cross2 d_a (z - v) ∧ 0 < cross2 (z - v) d_b := by
  have hab_ne : d_a ≠ d_b := fun h ↦ hcv.ne' (h ▸ cross2_self d_b)
  have hba_neg : cross2 d_b d_a < 0 := by rw [cross2_symm d_b d_a]; linarith
  have hdisj : Disjoint (OpenWedge v d_a d_b) (OpenWedge v d_b d_a) := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    rw [mem_openWedge_iff] at hw1 hw2
    rw [isCCWBetween_iff] at hw1 hw2
    rcases hw1.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2 | h2⟩ <;>
    rcases hw2.2 with ⟨h4, h5, h6⟩ | ⟨h4, h5 | h5⟩ <;> linarith
  have hz_ne : z ≠ v := ((mem_openWedge_iff ..).mp hz).1
  have hzv_pos : 0 < ‖z - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  set dz := unitDir v z
  have hdz_n : ‖dz‖ = 1 := norm_unitDir hz_ne.symm
  have hda0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_a := fun h ↦ by
    rw [← h, norm_zero] at ha; norm_num at ha
  have hdb0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_b := fun h ↦ by
    rw [← h, norm_zero] at hb; norm_num at hb
  have hdz0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ dz := fun h ↦ by
    rw [← h, norm_zero] at hdz_n; norm_num at hdz_n
  have h1a : unitDir 0 d_a = d_a := by rw [unitDir_eq, sub_zero, ha, inv_one, one_smul]
  have h1b : unitDir 0 d_b = d_b := by rw [unitDir_eq, sub_zero, hb, inv_one, one_smul]
  have h1z : unitDir 0 dz = dz := by rw [unitDir_eq, sub_zero, hdz_n, inv_one, one_smul]
  have hz_dir_ne_a : dz ≠ d_a := by
    intro hEq
    have h1 := ((mem_openWedge_iff ..).mp hz).2
    rw [dirAngle_eq_arg_unitDir hz_ne.symm, show unitDir v z = d_a from hEq, isCCWBetween_iff] at h1
    rcases h1 with ⟨_, hlt, _⟩ | ⟨_, hlt | hlt⟩ <;> linarith
  have hz_dir_ne_b : dz ≠ d_b := by
    intro hEq
    have h1 := ((mem_openWedge_iff ..).mp hz).2
    rw [dirAngle_eq_arg_unitDir hz_ne.symm, show unitDir v z = d_b from hEq, isCCWBetween_iff] at h1
    rcases h1 with ⟨_, _, hlt⟩ | ⟨_, hlt | hlt⟩ <;> linarith
  constructor
  · by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | h0
    · have hmem : z ∈ OpenWedge v d_b d_a :=
        mem_openWedge_of_cross2_out hb ha hab_ne.symm
          (by rw [cross2_symm (z - v) d_a]; linarith) (fun h ↦ by linarith)
      exact Set.disjoint_left.mp hdisj hz hmem
    · have hcr0 : cross2 (unitDir 0 d_a) (unitDir 0 dz) = 0 := by
        rw [h1a, h1z, show dz = unitDir v z from rfl, unitDir_eq, cross2_eq]
        simp only [PiLp.smul_apply, smul_eq_mul]
        have h' : d_a 0 * (z - v) 1 - d_a 1 * (z - v) 0 = 0 := by simpa [cross2_eq] using h0
        linear_combination ‖z - v‖⁻¹ * h'
      rcases (cross2_unitDir_eq_zero_iff hda0 hdz0).mp hcr0 with hEq | hOpp
      · rw [h1a, h1z] at hEq; exact hz_dir_ne_a hEq
      · rw [h1a, h1z] at hOpp
        have hcr_b : 0 < cross2 d_b (z - v) := by
          rw [sub_eq_norm_smul_unitDir v z, show unitDir v z = -d_a from hOpp, smul_neg]
          have : cross2 d_b (-(‖z - v‖ • d_a)) = ‖z - v‖ * cross2 d_a d_b := by
            simp only [cross2_eq, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [this]; exact mul_pos hzv_pos hcv
        have hmem : z ∈ OpenWedge v d_b d_a :=
          mem_openWedge_of_cross2_in hb ha hab_ne.symm hcr_b (fun h ↦ by linarith)
        exact Set.disjoint_left.mp hdisj hz hmem
  · by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | h0
    · have hmem : z ∈ OpenWedge v d_b d_a :=
        mem_openWedge_of_cross2_in hb ha hab_ne.symm
          (by rw [cross2_symm d_b (z - v)]; linarith) (fun h ↦ by linarith)
      exact Set.disjoint_left.mp hdisj hz hmem
    · have hcr0 : cross2 (unitDir 0 d_b) (unitDir 0 dz) = 0 := by
        rw [h1b, h1z, show dz = unitDir v z from rfl, unitDir_eq, cross2_eq]
        simp only [PiLp.smul_apply, smul_eq_mul]
        have h' : (z - v) 0 * d_b 1 - (z - v) 1 * d_b 0 = 0 := by simpa [cross2_eq] using h0
        linear_combination -(‖z - v‖⁻¹ * h')
      rcases (cross2_unitDir_eq_zero_iff hdb0 hdz0).mp hcr0 with hEq | hOpp
      · rw [h1b, h1z] at hEq; exact hz_dir_ne_b hEq
      · rw [h1b, h1z] at hOpp
        have hcr_a : 0 < cross2 (z - v) d_a := by
          rw [sub_eq_norm_smul_unitDir v z, show unitDir v z = -d_b from hOpp, smul_neg]
          have : cross2 (-(‖z - v‖ • d_b)) d_a = ‖z - v‖ * cross2 d_a d_b := by
            simp only [cross2_eq, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [this]; exact mul_pos hzv_pos hcv
        have hmem : z ∈ OpenWedge v d_b d_a :=
          mem_openWedge_of_cross2_out hb ha hab_ne.symm hcr_a (fun h ↦ by linarith)
        exact Set.disjoint_left.mp hdisj hz hmem

/-- If `z` lies within `≤ r` of points `y₁ ∈ segment (T.pos v) (T.pos w₁)` and
`y₂ ∈ segment (T.pos v) (T.pos w₂)` on two distinct edges incident to `v`, then
`‖z - T.pos v‖ ≤ (1 + 2 * Real.sqrt (2 / G.c_gap)) * r`. -/
theorem norm_sub_le_of_close_adj_edges {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} {CT : CornerTour T m} (hnc : T.IsNoncrossing)
    (G : TreeGeomConsts T CT) {v w₁ w₂ : V} (hw₁ : T.graph.Adj v w₁) (hw₂ : T.graph.Adj v w₂)
    (hne : w₁ ≠ w₂) {z y₁ y₂ : EuclideanSpace ℝ (Fin 2)}
    (hy₁ : y₁ ∈ segment ℝ (T.pos v) (T.pos w₁)) (hy₂ : y₂ ∈ segment ℝ (T.pos v) (T.pos w₂))
    {r : ℝ} (hr : 0 ≤ r) (hz₁ : ‖z - y₁‖ ≤ r) (hz₂ : ‖z - y₂‖ ≤ r) :
    ‖z - T.pos v‖ ≤ (1 + 2 * Real.sqrt (2 / G.c_gap)) * r := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  obtain ⟨t₁, ht₁, hy₁_ray⟩ :
      ∃ t₁ : ℝ, 0 ≤ t₁ ∧ y₁ = T.pos v + t₁ • unitDir (T.pos v) (T.pos w₁) := by
    rcases hy₁ with ⟨s₁, t₁, _, ht₁, hst₁, rfl⟩
    refine ⟨t₁ * ‖T.pos w₁ - T.pos v‖, mul_nonneg ht₁ (norm_nonneg _), ?_⟩
    rw [show s₁ = 1 - t₁ by linarith, ← smul_smul, ← sub_eq_norm_smul_unitDir]; module
  obtain ⟨t₂, ht₂, hy₂_ray⟩ :
      ∃ t₂ : ℝ, 0 ≤ t₂ ∧ y₂ = T.pos v + t₂ • unitDir (T.pos v) (T.pos w₂) := by
    rcases hy₂ with ⟨s₂, t₂, _, ht₂, hst₂, rfl⟩
    refine ⟨t₂ * ‖T.pos w₂ - T.pos v‖, mul_nonneg ht₂ (norm_nonneg _), ?_⟩
    rw [show s₂ = 1 - t₂ by linarith, ← smul_smul, ← sub_eq_norm_smul_unitDir]; module
  have hu1_n : ‖unitDir (T.pos v) (T.pos w₁)‖ = 1 :=
    norm_unitDir (fun h ↦ hw₁.ne (hnc_raw.2.1 h))
  have hu2_n : ‖unitDir (T.pos v) (T.pos w₂)‖ = 1 :=
    norm_unitDir (fun h ↦ hw₂.ne (hnc_raw.2.1 h))
  have hud_ne : unitDir (T.pos v) (T.pos w₁) ≠ unitDir (T.pos v) (T.pos w₂) := fun h ↦
    hne (noncrossing_dirAngle_inj hnc hw₁ hw₂
      ((unitDir_eq_iff_dirAngle_eq (fun h' ↦ hw₁.ne (hnc_raw.2.1 h'))
        (fun h' ↦ hw₂.ne (hnc_raw.2.1 h'))).mp h))
  have hle := norm_sub_le_of_close_two_rays (v := T.pos v) (z := z) (r := r)
    hu1_n hu2_n hud_ne ht₁ ht₂ hr (hy₁_ray ▸ hz₁) (hy₂_ray ▸ hz₂)
  have hgap_v := G.hgap v w₁ w₂ hw₁ hw₂ hne
  have hsq_le : Real.sqrt (2 / (1 - inner ℝ (unitDir (T.pos v) (T.pos w₁))
      (unitDir (T.pos v) (T.pos w₂)))) ≤ Real.sqrt (2 / G.c_gap) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) G.hc_gap hgap_v)
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) hr)

/-- Any tree edge `x—y` leaving a non-leaf vertex `x` on a leg `p ∈ B` to a neighbor `y` off
`segment ℝ (T.pos p.1) (T.pos p.2)` is non-collinear with `unitDir (T.pos p.1) (T.pos p.2)`. -/
theorem cross2_leg_ne_zero_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {p : V × V} (hp : p ∈ B) {x y : V}
    (hxy : T.graph.Adj x y) (hx_nl : ¬ IsLeafVertex T x)
    (hx_leg : T.pos x ∈ segment ℝ (T.pos p.1) (T.pos p.2))
    (hy_not_leg : T.pos y ∉ segment ℝ (T.pos p.1) (T.pos p.2)) :
    cross2 (unitDir (T.pos p.1) (T.pos p.2)) (unitDir (T.pos x) (T.pos y)) ≠ 0 := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  obtain ⟨hp_ne, ⟨w_l, hpl, huniq_l⟩, _, _⟩ := spec.hB_struct p hp
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  set d_xy := unitDir (T.pos x) (T.pos y)
  have hu_n : ‖u_p‖ = 1 := norm_unitDir hp_pos_ne
  have hd_n : ‖d_xy‖ = 1 := norm_unitDir (fun h ↦ hxy.ne (hnc_raw.2.1 h))
  have hup0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ u_p := fun h ↦ by
    rw [← h, norm_zero] at hu_n; norm_num at hu_n
  have hxy0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_xy := fun h ↦ by
    rw [← h, norm_zero] at hd_n; norm_num at hd_n
  have h1u : unitDir 0 u_p = u_p := by rw [unitDir_eq, sub_zero, hu_n, inv_one, one_smul]
  have h2u : unitDir 0 d_xy = d_xy := by rw [unitDir_eq, sub_zero, hd_n, inv_one, one_smul]
  intro h0
  rw [← h1u, ← h2u] at h0
  have hLp_pos : 0 < ‖T.pos p.2 - T.pos p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)
  have hdw_pos : 0 < ‖T.pos y - T.pos x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hxy.ne' (hnc_raw.2.1 h)))
  rcases (cross2_unitDir_eq_zero_iff hup0 hxy0).mp h0 with hEq | hOpp
  · rw [h1u, h2u] at hEq
    have hx_ne2 : x ≠ p.2 := fun h ↦
      hx_nl (h.symm ▸ (isLeafVertex_iff T p.2).mpr ⟨w_l, hpl, huniq_l⟩)
    rcases hx_leg with ⟨sv, tv, hsv, htv, hsvtv, hv_eq⟩
    set lam := ‖T.pos y - T.pos x‖ / ‖T.pos p.2 - T.pos p.1‖
    have hlam_pos : 0 < lam := div_pos hdw_pos hLp_pos
    have hw_expr : T.pos y = (sv - lam) • T.pos p.1 + (tv + lam) • T.pos p.2 := by
      have h2 : T.pos y - T.pos x = lam • (T.pos p.2 - T.pos p.1) := by
        conv_lhs => rw [sub_eq_norm_smul_unitDir (T.pos x) (T.pos y)]
        conv_rhs => rw [sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos p.2)]
        rw [show unitDir (T.pos x) (T.pos y) = u_p from hEq, smul_smul]
        congr 1; dsimp only [lam]; field_simp [hLp_pos.ne']
      have h3 : T.pos y = T.pos x + (T.pos y - T.pos x) := by abel
      rw [h3, h2, ← hv_eq]; module
    have hlam_le : lam ≤ sv := by
      by_contra hgt; push Not at hgt
      have hsv_pos : 0 < sv := by
        rcases eq_or_lt_of_le hsv with rfl | hp'
        · exfalso; have : tv = 1 := by linarith
          subst this; simp only [zero_smul, one_smul, zero_add] at hv_eq
          exact hx_ne2 (hnc_raw.2.1 hv_eq.symm)
        · exact hp'
      have hp2_op : T.pos p.2 ∈ openSegment ℝ (T.pos x) (T.pos y) := by
        refine ⟨1 - sv / lam, sv / lam, by rw [sub_pos, div_lt_one hlam_pos]; exact hgt,
          div_pos hsv_pos hlam_pos, by ring, ?_⟩
        rw [← hv_eq, hw_expr]
        have hinv : (sv / lam) * lam = sv := div_mul_cancel₀ sv hlam_pos.ne'
        rw [show tv = 1 - sv by linarith]
        apply pt_ext <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (T.pos p.2 _ - T.pos p.1 _) * hinv
      exact noncrossing_pos_notMem_openSegment hnc hxy hp2_op
    exact hy_not_leg ⟨sv - lam, tv + lam, by linarith, by linarith, by linarith, hw_expr.symm⟩
  · rw [h1u, h2u] at hOpp
    by_cases hx1 : x = p.1
    · subst hx1
      have hcol : orient2 (T.pos p.1) (T.pos p.2) (T.pos y) = 0 := by
        have hcr : cross2 (T.pos p.2 - T.pos p.1) (T.pos y - T.pos p.1) = 0 := by
          rw [sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos p.2),
            sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos y),
            show unitDir (T.pos p.1) (T.pos y) = -u_p from hOpp]
          simp [cross2_eq]; ring
        simpa only [orient2_eq, cross2_eq, PiLp.sub_apply] using hcr
      exact spec.hB_noncol p hp y hxy hy_not_leg hcol
    · rcases hx_leg with ⟨sv, tv, hsv, htv, hsvtv, hv_eq⟩
      set lam := ‖T.pos y - T.pos x‖ / ‖T.pos p.2 - T.pos p.1‖
      have hlam_pos : 0 < lam := div_pos hdw_pos hLp_pos
      have hw_expr : T.pos y = (sv + lam) • T.pos p.1 + (tv - lam) • T.pos p.2 := by
        have h2 : T.pos y - T.pos x = lam • (T.pos p.1 - T.pos p.2) := by
          conv_lhs => rw [sub_eq_norm_smul_unitDir (T.pos x) (T.pos y)]
          conv_rhs => rw [sub_eq_norm_smul_unitDir (T.pos p.2) (T.pos p.1)]
          rw [show unitDir (T.pos x) (T.pos y) = -u_p from hOpp, unitDir_symm, smul_smul,
            norm_sub_rev (T.pos p.1) (T.pos p.2)]
          congr 1; exact (div_mul_cancel₀ ‖T.pos y - T.pos x‖ hLp_pos.ne').symm
        have h3 : T.pos y = T.pos x + (T.pos y - T.pos x) := by abel
        rw [h3, h2, ← hv_eq]; module
      have hlam_le : lam ≤ tv := by
        by_contra hgt; push Not at hgt
        have htv_pos : 0 < tv := by
          rcases eq_or_lt_of_le htv with rfl | hp'
          · exfalso; have : sv = 1 := by linarith
            subst this; simp only [one_smul, zero_smul, add_zero] at hv_eq
            exact hx1 (hnc_raw.2.1 hv_eq.symm)
          · exact hp'
        have hp1_op : T.pos p.1 ∈ openSegment ℝ (T.pos x) (T.pos y) := by
          refine ⟨1 - tv / lam, tv / lam, by rw [sub_pos, div_lt_one hlam_pos]; exact hgt,
            div_pos htv_pos hlam_pos, by ring, ?_⟩
          rw [← hv_eq, hw_expr]
          have hinv : (tv / lam) * lam = tv := div_mul_cancel₀ tv hlam_pos.ne'
          rw [show sv = 1 - tv by linarith]
          apply pt_ext <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination (T.pos p.1 _ - T.pos p.2 _) * hinv
        exact noncrossing_pos_notMem_openSegment hnc hxy hp1_op
      exact hy_not_leg ⟨sv + lam, tv - lam, by linarith, by linarith, by linarith, hw_expr.symm⟩

/-- Every point `y ∈ segment ℝ (T.pos p.1) (T.pos p.2)` on a leg `p ∈ B` lies on a tree edge
`a—b` whose endpoints both lie on `segment ℝ (T.pos p.1) (T.pos p.2)`. -/
theorem exists_leg_edge_mem {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {p : V × V} (hp : p ∈ B)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ segment ℝ (T.pos p.1) (T.pos p.2)) :
    ∃ a b : V, T.graph.Adj a b ∧
      T.pos a ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
      T.pos b ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
      y ∈ segment ℝ (T.pos a) (T.pos b) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  obtain ⟨hp_ne, ⟨w_l, hpl, huniq_l⟩, _, hseg_sub⟩ := spec.hB_struct p hp
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  have hu_n : ‖u_p‖ = 1 := norm_unitDir hp_pos_ne
  set L_p := ‖T.pos p.2 - T.pos p.1‖
  have hLp_pos : 0 < L_p := norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)
  have hcoord : ∀ z ∈ segment ℝ (T.pos p.1) (T.pos p.2),
      z = T.pos p.1 + inner ℝ (z - T.pos p.1) u_p • u_p ∧
      0 ≤ inner ℝ (z - T.pos p.1) u_p ∧ inner ℝ (z - T.pos p.1) u_p ≤ L_p := by
    rintro z ⟨s, t, hs, ht, hst, rfl⟩
    have hdisp : s • T.pos p.1 + t • T.pos p.2 - T.pos p.1 = (t * L_p) • u_p := by
      have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
      rw [← smul_smul, ← hba, show s = 1 - t by linarith]; module
    have hsc : inner ℝ (s • T.pos p.1 + t • T.pos p.2 - T.pos p.1) u_p = t * L_p := by
      rw [hdisp, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one]
    rw [hsc]
    refine ⟨by rw [← hdisp]; abel, mul_nonneg ht hLp_pos.le, by nlinarith⟩
  by_cases hyp2 : y = T.pos p.2
  · let i_l := legLeafCorner CT hnc spec p hp
    have hvi : CT.vert i_l = p.2 := legLeafCorner_vert CT hnc spec hp
    have hsub := (leg_leaf_chains_spec CT hnc spec hp hvi).2.2.2.1
    have hsrc_mem : T.pos (CT.chainDart i_l 1).1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
      rw [CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]
      change T.pos (CT.vert i_l) ∈ _; rw [hvi]; exact right_mem_segment ℝ _ _
    have hdst_mem : T.pos (CT.chainDart i_l 1).1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
      have hseg_sub' : segment ℝ (T.pos (CT.chainDart i_l 1).1.1)
          (T.pos (CT.chainDart i_l 1).1.2) ⊆ CT.chainSeg i_l := by
        rw [CT.chainSeg_eq_biUnion hnc i_l]
        exact fun z hz ↦ Set.mem_iUnion₂.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, CT.chainLen_pos _⟩, hz⟩
      exact hsub (hseg_sub' (right_mem_segment ℝ _ _))
    refine ⟨(CT.chainDart i_l 1).1.1, (CT.chainDart i_l 1).1.2, (CT.chainDart i_l 1).2,
      hsrc_mem, hdst_mem, ?_⟩
    rw [hyp2, ← hvi, show CT.vert i_l = (CT.chainDart i_l 1).1.1 by
      rw [CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]; rfl]
    exact left_mem_segment ℝ _ _
  · set sy := inner ℝ (y - T.pos p.1) u_p
    have hy_c := hcoord y hy
    have hsy_lt : sy < L_p := by
      refine lt_of_le_of_ne hy_c.2.2 fun hEq ↦ hyp2 ?_
      have h1 := hy_c.1
      rw [show inner ℝ (y - T.pos p.1) u_p = L_p from hEq,
        show L_p • u_p = T.pos p.2 - T.pos p.1 from (sub_eq_norm_smul_unitDir _ _).symm] at h1
      rw [h1]; abel
    let Sle : Finset V := Finset.univ.filter fun v ↦
      T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧ inner ℝ (T.pos v - T.pos p.1) u_p ≤ sy
    have hp1_mem : p.1 ∈ Sle := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, left_mem_segment ℝ _ _, by rw [sub_self, inner_zero_left]; exact hy_c.2.1⟩
    obtain ⟨vL, hvL_mem, hvL_max⟩ :=
      Finset.exists_max_image Sle (fun v ↦ inner ℝ (T.pos v - T.pos p.1) u_p) ⟨p.1, hp1_mem⟩
    have hvL_leg : T.pos vL ∈ segment ℝ (T.pos p.1) (T.pos p.2) :=
      (Finset.mem_filter.mp hvL_mem).2.1
    have hvL_le : inner ℝ (T.pos vL - T.pos p.1) u_p ≤ sy := (Finset.mem_filter.mp hvL_mem).2.2
    have hvL_ne2 : vL ≠ p.2 := fun hEq ↦ by
      rw [hEq, sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos p.2), real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one] at hvL_le
      linarith
    obtain ⟨w, hvw, hw_dir⟩ := exists_leg_nbr_toward hnc hp_ne hseg_sub hvL_leg hvL_ne2
    have hw_leg : T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
      rcases hvL_leg with ⟨sv, tv, hsv, htv, hsvtv, hv_eq⟩
      have hdw_pos : 0 < ‖T.pos w - T.pos vL‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hvw.ne' (hnc_raw.2.1 h)))
      set lam := ‖T.pos w - T.pos vL‖ / L_p
      have hlam_pos : 0 < lam := div_pos hdw_pos hLp_pos
      have hw_expr : T.pos w = (sv - lam) • T.pos p.1 + (tv + lam) • T.pos p.2 := by
        have h2 : T.pos w - T.pos vL = lam • (T.pos p.2 - T.pos p.1) := by
          conv_lhs => rw [sub_eq_norm_smul_unitDir (T.pos vL) (T.pos w)]
          conv_rhs => rw [sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos p.2)]
          rw [hw_dir, smul_smul]; congr 1
          exact (div_mul_cancel₀ ‖T.pos w - T.pos vL‖ hLp_pos.ne').symm
        have h3 : T.pos w = T.pos vL + (T.pos w - T.pos vL) := by abel
        rw [h3, h2, ← hv_eq]; module
      have hlam_le : lam ≤ sv := by
        by_contra hgt; push Not at hgt
        have hsv_pos : 0 < sv := by
          rcases eq_or_lt_of_le hsv with rfl | hp'
          · exfalso; have : tv = 1 := by linarith
            subst this; simp only [zero_smul, one_smul, zero_add] at hv_eq
            exact hvL_ne2 (hnc_raw.2.1 hv_eq.symm)
          · exact hp'
        have hp2_op : T.pos p.2 ∈ openSegment ℝ (T.pos vL) (T.pos w) := by
          refine ⟨1 - sv / lam, sv / lam, by rw [sub_pos, div_lt_one hlam_pos]; exact hgt,
            div_pos hsv_pos hlam_pos, by ring, ?_⟩
          rw [← hv_eq, hw_expr]
          have hinv : (sv / lam) * lam = sv := div_mul_cancel₀ sv hlam_pos.ne'
          rw [show tv = 1 - sv by linarith]
          apply pt_ext <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination (T.pos p.2 _ - T.pos p.1 _) * hinv
        exact noncrossing_pos_notMem_openSegment hnc hvw hp2_op
      exact ⟨sv - lam, tv + lam, by linarith, by linarith, by linarith, hw_expr.symm⟩
    have hdw_pos : 0 < ‖T.pos w - T.pos vL‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hvw.ne' (hnc_raw.2.1 h)))
    have hsw_eq : inner ℝ (T.pos w - T.pos p.1) u_p =
        inner ℝ (T.pos vL - T.pos p.1) u_p + ‖T.pos w - T.pos vL‖ := by
      have hsplit : T.pos w - T.pos p.1 = (T.pos vL - T.pos p.1) + (T.pos w - T.pos vL) := by abel
      rw [hsplit, inner_add_left]
      conv_lhs => rhs; rw [sub_eq_norm_smul_unitDir (T.pos vL) (T.pos w)]
      rw [hw_dir, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one]
    have hsy_lt_w : sy < inner ℝ (T.pos w - T.pos p.1) u_p := by
      by_contra hle; push Not at hle
      have hw_sle : w ∈ Sle := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_leg, hle⟩
      linarith [hvL_max w hw_sle]
    refine ⟨vL, w, hvw, hvL_leg, hw_leg, ?_⟩
    set svL := inner ℝ (T.pos vL - T.pos p.1) u_p
    set sw := inner ℝ (T.pos w - T.pos p.1) u_p
    have hden_pos : 0 < sw - svL := by linarith
    refine ⟨(sw - sy) / (sw - svL), (sy - svL) / (sw - svL),
      div_nonneg (by linarith) hden_pos.le, div_nonneg (by linarith) hden_pos.le,
      by field_simp [hden_pos.ne']; ring, ?_⟩
    rw [(hcoord (T.pos vL) hvL_leg).1, (hcoord (T.pos w) hw_leg).1, hy_c.1]
    have h1 : (sw - sy) / (sw - svL) + (sy - svL) / (sw - svL) = 1 := by
      field_simp [hden_pos.ne']; ring
    have h2 : (sw - sy) / (sw - svL) * svL + (sy - svL) / (sw - svL) * sw = sy := by
      field_simp [hden_pos.ne']; ring
    apply pt_ext <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (T.pos p.1 _) * h1 + u_p _ * h2

/-- Any edge `q` of `shavedPoly CT SP` coming within `< 2 * SP.P.δ` of a leaf vertex `CT.vert k_L`
must be one of the two incident chains `k_L` or `(finRotate m).symm k_L`. -/
theorem shavedPoly_edge_mem_near_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {hnc : T.IsNoncrossing}
    {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {k_L q : Fin m}
    (hleaf : IsLeafVertex T (CT.vert k_L)) {z : EuclideanSpace ℝ (Fin 2)}
    (hdist : ‖z - T.pos (CT.vert k_L)‖ < 2 * SP.P.δ)
    (hzq : z ∈ (shavedPoly CT SP).edgeSet ℝ q) :
    q = k_L ∨ q = (finRotate m).symm k_L := by
  classical
  obtain ⟨yq, hyq, hzyq⟩ :=
    mem_closedThickening_iff.mp (shavedPoly_edge_subset_thickening CT SP q hzq)
  rw [CT.chainSeg_eq_biUnion hnc q] at hyq
  simp only [Set.mem_iUnion, exists_prop] at hyq
  obtain ⟨rq, hrq, hyq_r⟩ := hyq
  set dq := CT.chainDart q rq
  set eq := s(dq.1.1, dq.1.2)
  set dL := CT.dart k_L
  set eL := s(dL.1.1, dL.1.2)
  have hye_dist : ‖yq - T.pos (CT.vert k_L)‖ < 4 * SP.P.δ := by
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
      linarith [SP.P.hδ_sep, SP.P.hδ_pos]
    · push Not at hdisj_e; obtain ⟨w, hwq, hwL⟩ := hdisj_e
      have hw_eq : w = dL.1.1 := by
        rcases Sym2.mem_iff.mp hwL with rfl | hvl
        · rfl
        · exfalso; obtain ⟨w₀, _, huniq⟩ := (isLeafVertex_iff T _).mp hleaf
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
        · exact ⟨dq.1.1, h1 ▸ dq.2.symm, by rwa [segment_symm, h1],
            by simp only [eq, ← h1, Sym2.eq_swap]⟩
      have hwq_ne : wq ≠ CT.vert k_L := fun hEq ↦ hne_e (heq_eq.trans (by rw [hEq]; rfl))
      have hle := norm_sub_le_of_close_adj_edges hnc G dL.2 hwwq hwq_ne.symm
        (z := T.pos (CT.vert k_L)) (right_mem_segment ℝ _ _) hyq_seg
        (r := 4 * SP.P.δ) (by linarith [SP.P.hδ_pos])
        (by
          have h0 : T.pos (CT.vert k_L) - T.pos dL.1.2 = 0 := sub_self _
          rw [h0, norm_zero]; linarith [SP.P.hδ_pos])
        (by rw [norm_sub_rev]; exact hye_dist.le)
      have hdv := G.hvert (CT.vert k_L) dL.1.1 dL.2.ne'
      linarith only [hle, hdv, SP.P.hδ_ray, SP.P.hδ_pos]
  have h1 : dq = dL ∨ dq = nextDart T dL := by
    have hmem1 : dq.1.1 ∈ eL := heq_eq_eL ▸ Sym2.mem_mk_left _ _
    have hmem2 : dq.1.2 ∈ eL := heq_eq_eL ▸ Sym2.mem_mk_right _ _
    have hnx := nextDart_at_leaf hnc hleaf
    rcases Sym2.mem_iff.mp hmem1 with h1 | h1 <;> rcases Sym2.mem_iff.mp hmem2 with h2 | h2
    · exact (dq.2.ne (h1.trans h2.symm)).elim
    · exact Or.inl (Subtype.ext (Prod.ext h1 h2))
    · exact Or.inr (Subtype.ext (by rw [hnx]; exact Prod.ext h1 h2))
    · exact (dq.2.ne (h1.trans h2.symm)).elim
  have hrq' := Finset.mem_Icc.mp hrq
  rcases h1 with h1 | h1
  · right
    have hend : CT.chainDart ((finRotate m).symm k_L) (CT.chainLen ((finRotate m).symm k_L)) =
      dL := by
      rw [CornerTour.chainDart_eq, CT.chain_end, Equiv.apply_symm_apply]
    have huniq := (CT.dart_mem_unique_chain dL).unique
      (y₁ := ⟨q, ⟨rq, hrq'.1, hrq'.2⟩⟩)
      (y₂ := ⟨(finRotate m).symm k_L, ⟨CT.chainLen _, CT.chainLen_pos _, le_rfl⟩⟩) h1 hend
    exact congrArg Sigma.fst huniq
  · left
    have hstart : CT.chainDart k_L 1 = nextDart T dL := by
      rw [CornerTour.chainDart_eq, Function.iterate_one]
    have huniq := (CT.dart_mem_unique_chain (nextDart T dL)).unique
      (y₁ := ⟨q, ⟨rq, hrq'.1, hrq'.2⟩⟩)
      (y₂ := ⟨k_L, ⟨1, le_rfl, CT.chainLen_pos k_L⟩⟩) h1 hstart
    exact congrArg Sigma.fst huniq

end BasicShavedHelpers

/-! ### Leg Height Separation Lemmas -/

section LegHeightBounds

/-- Along any non-shaved (return) chain `k` lying on a leg `p ∈ B`, every point `z` on
`(shavedPoly CT SP).edgeSet ℝ k` with `inner (z - T.pos p.1) u_p ≤ ‖T.pos p.2 - T.pos p.1‖`
satisfies `4 * SP.e₁ < inner (z - T.pos p.1) (rot90 u_p)`. -/
theorem shavedPoly_return_leg_height_gt {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {p : V × V} (hp : p ∈ B) {k : Fin m}
    (hsub : CT.chainSeg k ⊆ segment ℝ (T.pos p.1) (T.pos p.2))
    (hnot_sh : ¬ IsShavedChain CT B k) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (shavedPoly CT SP).edgeSet ℝ k)
    (hx_le : inner ℝ (z - T.pos p.1) (unitDir (T.pos p.1) (T.pos p.2)) ≤
      ‖T.pos p.2 - T.pos p.1‖) :
    4 * SP.e₁ < inner ℝ (z - T.pos p.1) (rot90 (unitDir (T.pos p.1) (T.pos p.2))) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  obtain ⟨hp_ne, ⟨w_l, hpl, huniq_l⟩, ⟨w₁, w₂, hw₁, hw₂, hw12⟩, hseg_sub⟩ := spec.hB_struct p hp
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  have hu_n : ‖u_p‖ = 1 := norm_unitDir hp_pos_ne
  set L_p := ‖T.pos p.2 - T.pos p.1‖
  have hdir_k : CT.chainDir k = -u_p := by
    have ha := hsub (left_mem_segment ℝ _ _)
    have hb := hsub (right_mem_segment ℝ _ _)
    have hdir_ab := (CT.chain_endpoints_dir hnc k).2
    have hcol := unitDir_of_mem_leg_segment hnc hp_ne (CT.chain_endpoints_dir hnc k).1 ha hb
    rcases hcol with h | h
    · exact (hnot_sh ⟨p, hp, hsub, hdir_ab.symm.trans h⟩).elim
    · exact hdir_ab.symm.trans h
  have hnk : CT.rightNormal k = rot90 u_p := by
    rw [CornerTour.rightNormal_eq, hdir_k, rot90_neg, neg_neg]
  have hshift_n : ∀ w : EuclideanSpace ℝ (Fin 2),
      inner ℝ (w - T.pos p.1) (rot90 u_p) = inner ℝ (w - T.pos (CT.vert k)) (CT.rightNormal k) := by
    intro w
    rw [hnk]
    have hdisp : T.pos (CT.vert k) - T.pos p.1 =
        inner ℝ (T.pos (CT.vert k) - T.pos p.1) u_p • u_p := by
      rcases hsub (left_mem_segment ℝ _ _) with ⟨s₀, t₀, _, _, hst₀, hveq⟩
      have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
      have h1 : T.pos (CT.vert k) - T.pos p.1 = (t₀ * L_p) • u_p := by
        rw [← hveq, ← smul_smul, ← hba, show s₀ = 1 - t₀ by linarith]; module
      rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one]
    have h0 : inner ℝ (T.pos (CT.vert k) - T.pos p.1) (rot90 u_p) = 0 := by
      rw [hdisp, real_inner_smul_left, inner_self_rot90, mul_zero]
    have : w - T.pos p.1 = (w - T.pos (CT.vert k)) + (T.pos (CT.vert k) - T.pos p.1) := by abel
    rw [this, inner_add_left, h0, add_zero]
  rw [hshift_n z]
  have hnl_of_leg : ∀ v : V, T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
      v ≠ p.2 → ¬ IsLeafVertex T v := by
    intro v hv_in hne2 hlf
    have hne1 : v ≠ p.1 := fun hEq ↦ by
      obtain ⟨w, _, huniq⟩ := (isLeafVertex_iff T _).mp hlf
      rw [hEq] at huniq; exact hw12 ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
    have hv_op : T.pos v ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) := by
      rw [openSegment_eq_segment_sdiff hp_pos_ne]
      exact ⟨hv_in, fun h ↦ h.elim (fun h ↦ hne1 (hnc_raw.2.1 h)) (fun h ↦ hne2 (hnc_raw.2.1 h))⟩
    exact not_isLeafVertex_of_mem_openSegment hnc hp_pos_ne hseg_sub hv_op hlf
  have hnl_end : ¬ IsLeafVertex T (CT.vert (finRotate m k)) := by
    refine hnl_of_leg _ (hsub (right_mem_segment ℝ _ _)) fun hEq ↦ ?_
    exact hnot_sh ⟨p, hp, isShavedChainFor_of_end_legLeaf CT hnc spec hp hEq⟩
  have hec := (shavedPoly_end_coords CT hmin hs SP k).2.2 hnl_end
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hz
  rcases hz with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
  have hcomb : s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) - T.pos (CT.vert k) =
      s₀ • (shavedPoly CT SP k - T.pos (CT.vert k)) +
      t₀ • (shavedPoly CT SP (finRotate m k) - T.pos (CT.vert k)) := by
    calc _ = s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) -
            (s₀ + t₀) • T.pos (CT.vert k) := by rw [hst₀, one_smul]
      _ = _ := by module
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hec.2.2 hnot_sh]
  by_cases hvs : CT.vert k = p.2
  · have hsc := (shavedPoly_start_coords CT hmin hs SP k).1 p hp hvs
    rw [hsc.2]
    have hx_ret_nn : 0 ≤ inner ℝ (s₀ • shavedPoly CT SP k +
        t₀ • shavedPoly CT SP (finRotate m k) - T.pos (CT.vert k)) (CT.chainDir k) := by
      rw [hvs, hdir_k, inner_neg_right]
      have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
      have hsplit : s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) - T.pos p.2 =
          (s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) - T.pos p.1) -
            (T.pos p.2 - T.pos p.1) := by abel
      rw [hsplit, inner_sub_left, hba, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n,
        one_pow, mul_one]
      linarith
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hsc.1] at hx_ret_nn
    have hx1_le : inner ℝ (shavedPoly CT SP (finRotate m k) - T.pos (CT.vert k)) (CT.chainDir k) ≤
        G.D_max + SP.P.δ / 4 := by
      have hD := G.hD (CT.vert (finRotate m k)) (CT.vert k)
      linarith only [(abs_le.mp hec.1).2, hD]
    have ht_lb : SP.P.δ ≤ t₀ * (G.D_max + 2 * SP.P.δ) := by
      have h1 := mul_le_mul_of_nonneg_left hx1_le ht₀
      have hs_eq : s₀ = 1 - t₀ := by linarith only [hst₀]
      rw [hs_eq] at hx_ret_nn
      nlinarith only [h1, hx_ret_nn, ht₀, SP.P.hδ_pos]
    by_contra hle; push Not at hle
    have hs_eq : s₀ = 1 - t₀ := by linarith only [hst₀]
    rw [hs_eq] at hle
    have ht_ub : t₀ * SP.P.ε ≤ 4 * SP.e₁ + SP.η_leg p := by
      nlinarith only [hle, ht₀, SP.hη_leg_pos p hp]
    have hmul1 : SP.P.δ * SP.P.ε ≤ (t₀ * SP.P.ε) * (G.D_max + 2 * SP.P.δ) := by
      have := mul_le_mul_of_nonneg_right ht_lb SP.P.hε_pos.le; linarith only [this]
    have hmul2 : (t₀ * SP.P.ε) * (G.D_max + 2 * SP.P.δ) ≤
        (4 * SP.e₁ + SP.η_leg p) * (G.D_max + 2 * SP.P.δ) :=
      mul_le_mul_of_nonneg_right ht_ub (by linarith only [G.hD_max, SP.P.hδ_pos])
    linarith only [hmul1, hmul2, SP.hη_leg_ret_mid p hp]
  · have hnl_s : ¬ IsLeafVertex T (CT.vert k) := hnl_of_leg _ (hsub (left_mem_segment ℝ _ _)) hvs
    rw [((shavedPoly_start_coords CT hmin hs SP k).2.2 hnl_s).2.2 hnot_sh, ← add_mul, hst₀, one_mul]
    have h1 := SP.he₁_sin
    have h2 : SP.P.ε * G.s_sin ≤ SP.P.ε * 1 :=
      mul_le_mul_of_nonneg_left G.hs_sin_le SP.P.hε_pos.le
    linarith only [h1, h2, SP.he₁_pos]

/-- Along the final forward shaved chain `i_f = (finRotate m).symm (legLeafCorner CT hnc spec p hp)`
ending at leaf `p.2`, any point `z` with `inner (z - T.pos p.1) u_p = L_p` satisfies
`0 < inner (z - T.pos p.1) (-rot90 u_p)`. -/
theorem shavedPoly_fwd_leg_leaf_height_pos {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {p : V × V} (hp : p ∈ B)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (shavedPoly CT SP).edgeSet ℝ ((finRotate m).symm (legLeafCorner CT hnc spec p hp)))
    (hx_eq : inner ℝ (z - T.pos p.1) (unitDir (T.pos p.1) (T.pos p.2)) =
      ‖T.pos p.2 - T.pos p.1‖) :
    0 < inner ℝ (z - T.pos p.1) (-rot90 (unitDir (T.pos p.1) (T.pos p.2))) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ (spec.hB_struct p hp).1 (hnc_raw.2.1 h)
  set i_l := legLeafCorner CT hnc spec p hp
  set i_f := (finRotate m).symm i_l
  have hvi_l : CT.vert i_l = p.2 := legLeafCorner_vert CT hnc spec hp
  have hsh_f : IsShavedChainFor CT p i_f := (leg_leaf_chains_spec CT hnc spec hp hvi_l).2.1
  have hnl_f : ¬ IsLeafVertex T (CT.vert i_f) :=
    not_isLeafVertex_of_isShavedChain CT hnc spec ⟨p, hp, hsh_f⟩
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  set n_p := -rot90 u_p
  set L_p := ‖T.pos p.2 - T.pos p.1‖
  set s_c := inner ℝ (T.pos (CT.vert i_f) - T.pos p.1) u_p
  have hu_n : ‖u_p‖ = 1 := norm_unitDir hp_pos_ne
  have hdir_f : CT.chainDir i_f = u_p := hsh_f.2
  have hnf : CT.rightNormal i_f = n_p := by rw [CornerTour.rightNormal_eq, hsh_f.2]
  have hdisp_c : T.pos (CT.vert i_f) - T.pos p.1 = s_c • u_p := by
    rcases hsh_f.1 (left_mem_segment ℝ _ _) with ⟨s₀, t₀, _, _, hst₀, hveq⟩
    have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
    have h1 : T.pos (CT.vert i_f) - T.pos p.1 = (t₀ * L_p) • u_p := by
      rw [← hveq, ← smul_smul, ← hba, show s₀ = 1 - t₀ by linarith]; module
    have h2 : s_c = t₀ * L_p := by
      dsimp only [s_c]; rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow,
        mul_one]
    rw [h1, h2]
  have hshift_n : ∀ w, inner ℝ (w - T.pos p.1) n_p = inner ℝ (w - T.pos (CT.vert i_f)) n_p := by
    intro w
    have h0 : inner ℝ (T.pos (CT.vert i_f) - T.pos p.1) n_p = 0 := by
      rw [hdisp_c, real_inner_smul_left, show n_p = -rot90 u_p from rfl, inner_neg_right,
        inner_self_rot90, neg_zero, mul_zero]
    have : w - T.pos p.1 = (w - T.pos (CT.vert i_f)) + (T.pos (CT.vert i_f) - T.pos p.1) := by abel
    rw [this, inner_add_left, h0, add_zero]
  have hshift_x : ∀ w,
      inner ℝ (w - T.pos p.1) u_p = s_c + inner ℝ (w - T.pos (CT.vert i_f)) u_p := by
    intro w
    have : w - T.pos p.1 = (T.pos (CT.vert i_f) - T.pos p.1) + (w - T.pos (CT.vert i_f)) := by abel
    rw [this, inner_add_left]
  have hsc_f := (shavedPoly_start_coords CT hmin hs SP i_f).2.2 hnl_f
  have hec_f := (shavedPoly_end_coords CT hmin hs SP i_f).1 p hp
    (by rw [Equiv.apply_symm_apply]; exact hvi_l)
  have hL_f : ‖T.pos (CT.vert (finRotate m i_f)) - T.pos (CT.vert i_f)‖ = L_p - s_c := by
    rw [Equiv.apply_symm_apply, hvi_l]
    have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
    have hdiff : T.pos p.2 - T.pos (CT.vert i_f) = (L_p - s_c) • u_p := by
      have : T.pos p.2 - T.pos (CT.vert i_f) =
          (T.pos p.2 - T.pos p.1) - (T.pos (CT.vert i_f) - T.pos p.1) := by abel
      rw [this, hba, hdisp_c]; module
    have hsc_le : s_c ≤ L_p := by
      rcases hsh_f.1 (left_mem_segment ℝ _ _) with ⟨s₀, t₀, hs₀, _, hst₀, hveq⟩
      have h1 : T.pos (CT.vert i_f) - T.pos p.1 = (t₀ * L_p) • u_p := by
        rw [← hveq, ← smul_smul, ← hba, show s₀ = 1 - t₀ by linarith]; module
      have h2 : s_c = t₀ * L_p := by
        dsimp only [s_c]; rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow,
          mul_one]
      rw [h2]; nlinarith [norm_nonneg (T.pos p.2 - T.pos p.1)]
    rw [hdiff, norm_smul, hu_n, mul_one, Real.norm_of_nonneg (by linarith)]
  set x0 := inner ℝ (shavedPoly CT SP i_f - T.pos p.1) u_p
  have hx0_le : x0 ≤ s_c + SP.P.δ / 4 := by
    dsimp only [x0]; rw [hshift_x, ← hdir_f]; linarith only [(abs_le.mp hsc_f.1).2]
  have hx1_eq : inner ℝ (shavedPoly CT SP (finRotate m i_f) - T.pos p.1) u_p = L_p + SP.P.δ := by
    rw [hshift_x, ← hdir_f, hec_f.1, hL_f]; ring
  have hh0 : inner ℝ (shavedPoly CT SP i_f - T.pos (CT.vert i_f)) n_p = -SP.e₁ := by
    rw [← hnf]; exact hsc_f.2.1 ⟨p, hp, hsh_f⟩
  have hh1 : inner ℝ (shavedPoly CT SP (finRotate m i_f) - T.pos (CT.vert i_f)) n_p =
      SP.η_leg p := by
    rw [← hnf]; exact hec_f.2
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hz
  rcases hz with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
  have hcomb_p1 : s₀ • shavedPoly CT SP i_f + t₀ • shavedPoly CT SP (finRotate m i_f) - T.pos p.1 =
      s₀ • (shavedPoly CT SP i_f - T.pos p.1) +
      t₀ • (shavedPoly CT SP (finRotate m i_f) - T.pos p.1) := by
    calc _ = s₀ • shavedPoly CT SP i_f + t₀ • shavedPoly CT SP (finRotate m i_f) -
            (s₀ + t₀) • T.pos p.1 := by rw [hst₀, one_smul]
      _ = _ := by module
  have hcomb_c : s₀ • shavedPoly CT SP i_f + t₀ • shavedPoly CT SP (finRotate m i_f) -
      T.pos (CT.vert i_f) =
      s₀ • (shavedPoly CT SP i_f - T.pos (CT.vert i_f)) +
      t₀ • (shavedPoly CT SP (finRotate m i_f) - T.pos (CT.vert i_f)) := by
    calc _ = s₀ • shavedPoly CT SP i_f + t₀ • shavedPoly CT SP (finRotate m i_f) -
            (s₀ + t₀) • T.pos (CT.vert i_f) := by rw [hst₀, one_smul]
      _ = _ := by module
  rw [hcomb_p1, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx1_eq] at hx_eq
  rw [hshift_n, hcomb_c, inner_add_left, real_inner_smul_left, real_inner_smul_left, hh0, hh1]
  have hs_eq : s₀ = 1 - t₀ := by linarith only [hst₀]
  rw [hs_eq] at hx_eq ⊢
  have ht_eq : t₀ * (L_p + SP.P.δ - x0) = L_p - x0 := by linarith only [hx_eq]
  have hdv_le : G.d_vert ≤ L_p - s_c := by
    rw [← hL_f]
    exact G.hvert (CT.vert (finRotate m i_f)) (CT.vert i_f)
      (fun h ↦ (CT.chain_endpoints_dir hnc i_f).1 (congrArg T.pos h.symm))
  have h16δ : 16 * SP.P.δ ≤ G.d_vert := by
    have h1 := SP.P.hδ_sin
    have h2 : G.d_vert * G.s_sin ≤ G.d_vert * 1 :=
      mul_le_mul_of_nonneg_left G.hs_sin_le G.hd_vert.le
    linarith only [h1, h2]
  have hden_pos : 0 < L_p + SP.P.δ - (s_c + SP.P.δ / 4) := by
    linarith only [hdv_le, h16δ, SP.P.hδ_pos]
  have hden0_pos : 0 < L_p + SP.P.δ - x0 := by linarith only [hx0_le, hden_pos]
  have hcross : (L_p - (s_c + SP.P.δ / 4)) * (L_p + SP.P.δ - x0) ≤
      (L_p - x0) * (L_p + SP.P.δ - (s_c + SP.P.δ / 4)) := by
    have : (L_p - x0) * (L_p + SP.P.δ - (s_c + SP.P.δ / 4)) -
        (L_p - (s_c + SP.P.δ / 4)) * (L_p + SP.P.δ - x0) =
        SP.P.δ * ((s_c + SP.P.δ / 4) - x0) := by ring
    nlinarith only [this, hx0_le, SP.P.hδ_pos]
  have ht_ge : L_p - (s_c + SP.P.δ / 4) ≤ t₀ * (L_p + SP.P.δ - (s_c + SP.P.δ / 4)) := by
    have hmul : (L_p - (s_c + SP.P.δ / 4)) * (L_p + SP.P.δ - x0) ≤
        (t₀ * (L_p + SP.P.δ - (s_c + SP.P.δ / 4))) * (L_p + SP.P.δ - x0) := by
      calc _ ≤ (L_p - x0) * (L_p + SP.P.δ - (s_c + SP.P.δ / 4)) := hcross
        _ = (t₀ * (L_p + SP.P.δ - x0)) * (L_p + SP.P.δ - (s_c + SP.P.δ / 4)) := by rw [← ht_eq]
        _ = _ := by ring
    exact le_of_mul_le_mul_right hmul hden0_pos
  have hencl : SP.e₁ * (L_p + SP.P.δ - (s_c + SP.P.δ / 4)) <
      (L_p - (s_c + SP.P.δ / 4)) * (SP.e₁ + SP.η_leg p) := SP.hη_leg_enclL p hp
  have hmul_e : SP.e₁ * (L_p + SP.P.δ - (s_c + SP.P.δ / 4)) <
      (t₀ * (SP.e₁ + SP.η_leg p)) * (L_p + SP.P.δ - (s_c + SP.P.δ / 4)) := by
    have h1 := mul_le_mul_of_nonneg_right ht_ge
      (show (0 : ℝ) ≤ SP.e₁ + SP.η_leg p by linarith only [SP.he₁_pos, SP.hη_leg_pos p hp])
    calc SP.e₁ * (L_p + SP.P.δ - (s_c + SP.P.δ / 4))
        < (L_p - (s_c + SP.P.δ / 4)) * (SP.e₁ + SP.η_leg p) := hencl
      _ ≤ (t₀ * (L_p + SP.P.δ - (s_c + SP.P.δ / 4))) * (SP.e₁ + SP.η_leg p) := h1
      _ = _ := by ring
  have hgt : SP.e₁ < t₀ * (SP.e₁ + SP.η_leg p) := lt_of_mul_lt_mul_right hmul_e hden_pos.le
  linarith only [hgt]

/-- Along the final forward shaved chain `i_f = (finRotate m).symm (legLeafCorner CT hnc spec p hp)`
ending at leaf `p.2`, any point `z` with `inner (z - T.pos p.1) u_p = inner (q - T.pos p.1) u_p`
(for `q ∈ F ∩ openSegment p.1 p.2`) satisfies `inner (z - T.pos p.1) (-rot90 u_p) < 0`. -/
theorem shavedPoly_fwd_leg_avoidF_height_neg {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {p : V × V} (hp : p ∈ B)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ F)
    (hq_op : q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2))
    {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (shavedPoly CT SP).edgeSet ℝ ((finRotate m).symm (legLeafCorner CT hnc spec p hp)))
    (hx_eq : inner ℝ (z - T.pos p.1) (unitDir (T.pos p.1) (T.pos p.2)) =
      inner ℝ (q - T.pos p.1) (unitDir (T.pos p.1) (T.pos p.2))) :
    inner ℝ (z - T.pos p.1) (-rot90 (unitDir (T.pos p.1) (T.pos p.2))) < 0 := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ (spec.hB_struct p hp).1 (hnc_raw.2.1 h)
  set i_l := legLeafCorner CT hnc spec p hp
  set i_f := (finRotate m).symm i_l
  have hvi_l : CT.vert i_l = p.2 := legLeafCorner_vert CT hnc spec hp
  have hsh_f : IsShavedChainFor CT p i_f := (leg_leaf_chains_spec CT hnc spec hp hvi_l).2.1
  have hnl_f : ¬ IsLeafVertex T (CT.vert i_f) :=
    not_isLeafVertex_of_isShavedChain CT hnc spec ⟨p, hp, hsh_f⟩
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  set n_p := -rot90 u_p
  set L_p := ‖T.pos p.2 - T.pos p.1‖
  set s_c := inner ℝ (T.pos (CT.vert i_f) - T.pos p.1) u_p
  set s_q := inner ℝ (q - T.pos p.1) u_p
  have hu_n : ‖u_p‖ = 1 := norm_unitDir hp_pos_ne
  have hdir_f : CT.chainDir i_f = u_p := hsh_f.2
  have hnf : CT.rightNormal i_f = n_p := by rw [CornerTour.rightNormal_eq, hsh_f.2]
  have hsq_lt_L : s_q < L_p := by
    rcases hq_op with ⟨a, b, ha, hb, hab, rfl⟩
    have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
    have h1 : a • T.pos p.1 + b • T.pos p.2 - T.pos p.1 = (b * L_p) • u_p := by
      rw [← smul_smul, ← hba, show a = 1 - b by linarith]; module
    have h2 : s_q = b * L_p := by
      dsimp only [s_q]; rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow,
        mul_one]
    have hLp_pos : 0 < L_p := norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)
    rw [h2]; nlinarith
  have hdisp_c : T.pos (CT.vert i_f) - T.pos p.1 = s_c • u_p := by
    rcases hsh_f.1 (left_mem_segment ℝ _ _) with ⟨s₀, t₀, _, _, hst₀, hveq⟩
    have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
    have h1 : T.pos (CT.vert i_f) - T.pos p.1 = (t₀ * L_p) • u_p := by
      rw [← hveq, ← smul_smul, ← hba, show s₀ = 1 - t₀ by linarith]; module
    have h2 : s_c = t₀ * L_p := by
      dsimp only [s_c]; rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow,
        mul_one]
    rw [h1, h2]
  have hshift_n : ∀ w, inner ℝ (w - T.pos p.1) n_p = inner ℝ (w - T.pos (CT.vert i_f)) n_p := by
    intro w
    have h0 : inner ℝ (T.pos (CT.vert i_f) - T.pos p.1) n_p = 0 := by
      rw [hdisp_c, real_inner_smul_left, show n_p = -rot90 u_p from rfl, inner_neg_right,
        inner_self_rot90, neg_zero, mul_zero]
    have : w - T.pos p.1 = (w - T.pos (CT.vert i_f)) + (T.pos (CT.vert i_f) - T.pos p.1) := by abel
    rw [this, inner_add_left, h0, add_zero]
  have hshift_x : ∀ w,
      inner ℝ (w - T.pos p.1) u_p = s_c + inner ℝ (w - T.pos (CT.vert i_f)) u_p := by
    intro w
    have : w - T.pos p.1 = (T.pos (CT.vert i_f) - T.pos p.1) + (w - T.pos (CT.vert i_f)) := by abel
    rw [this, inner_add_left]
  have hsc_f := (shavedPoly_start_coords CT hmin hs SP i_f).2.2 hnl_f
  have hec_f := (shavedPoly_end_coords CT hmin hs SP i_f).1 p hp
    (by rw [Equiv.apply_symm_apply]; exact hvi_l)
  have hL_f : ‖T.pos (CT.vert (finRotate m i_f)) - T.pos (CT.vert i_f)‖ = L_p - s_c := by
    rw [Equiv.apply_symm_apply, hvi_l]
    have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
    have hdiff : T.pos p.2 - T.pos (CT.vert i_f) = (L_p - s_c) • u_p := by
      have : T.pos p.2 - T.pos (CT.vert i_f) =
          (T.pos p.2 - T.pos p.1) - (T.pos (CT.vert i_f) - T.pos p.1) := by abel
      rw [this, hba, hdisp_c]; module
    have hsc_le : s_c ≤ L_p := by
      rcases hsh_f.1 (left_mem_segment ℝ _ _) with ⟨s₀, t₀, hs₀, _, hst₀, hveq⟩
      have h1 : T.pos (CT.vert i_f) - T.pos p.1 = (t₀ * L_p) • u_p := by
        rw [← hveq, ← smul_smul, ← hba, show s₀ = 1 - t₀ by linarith]; module
      have h2 : s_c = t₀ * L_p := by
        dsimp only [s_c]; rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow,
          mul_one]
      rw [h2]; nlinarith [norm_nonneg (T.pos p.2 - T.pos p.1)]
    rw [hdiff, norm_smul, hu_n, mul_one, Real.norm_of_nonneg (by linarith)]
  set x0 := inner ℝ (shavedPoly CT SP i_f - T.pos p.1) u_p
  have hx0_ge : s_c - SP.P.δ / 4 ≤ x0 := by
    dsimp only [x0]; rw [hshift_x, ← hdir_f]; linarith only [(abs_le.mp hsc_f.1).1]
  have hx0_le : x0 ≤ s_c + SP.P.δ / 4 := by
    dsimp only [x0]; rw [hshift_x, ← hdir_f]; linarith only [(abs_le.mp hsc_f.1).2]
  have hx1_eq : inner ℝ (shavedPoly CT SP (finRotate m i_f) - T.pos p.1) u_p = L_p + SP.P.δ := by
    rw [hshift_x, ← hdir_f, hec_f.1, hL_f]; ring
  have hh0 : inner ℝ (shavedPoly CT SP i_f - T.pos (CT.vert i_f)) n_p = -SP.e₁ := by
    rw [← hnf]; exact hsc_f.2.1 ⟨p, hp, hsh_f⟩
  have hh1 : inner ℝ (shavedPoly CT SP (finRotate m i_f) - T.pos (CT.vert i_f)) n_p =
      SP.η_leg p := by
    rw [← hnf]; exact hec_f.2
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hz
  rcases hz with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
  have hcomb_p1 : s₀ • shavedPoly CT SP i_f + t₀ • shavedPoly CT SP (finRotate m i_f) - T.pos p.1 =
      s₀ • (shavedPoly CT SP i_f - T.pos p.1) +
      t₀ • (shavedPoly CT SP (finRotate m i_f) - T.pos p.1) := by
    calc _ = s₀ • shavedPoly CT SP i_f + t₀ • shavedPoly CT SP (finRotate m i_f) -
            (s₀ + t₀) • T.pos p.1 := by rw [hst₀, one_smul]
      _ = _ := by module
  have hcomb_c : s₀ • shavedPoly CT SP i_f + t₀ • shavedPoly CT SP (finRotate m i_f) -
      T.pos (CT.vert i_f) =
      s₀ • (shavedPoly CT SP i_f - T.pos (CT.vert i_f)) +
      t₀ • (shavedPoly CT SP (finRotate m i_f) - T.pos (CT.vert i_f)) := by
    calc _ = s₀ • shavedPoly CT SP i_f + t₀ • shavedPoly CT SP (finRotate m i_f) -
            (s₀ + t₀) • T.pos (CT.vert i_f) := by rw [hst₀, one_smul]
      _ = _ := by module
  rw [hcomb_p1, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx1_eq] at hx_eq
  rw [hshift_n, hcomb_c, inner_add_left, real_inner_smul_left, real_inner_smul_left, hh0, hh1]
  have hs_eq : s₀ = 1 - t₀ := by linarith only [hst₀]
  rw [hs_eq] at hx_eq ⊢
  have ht_eq : t₀ * (L_p + SP.P.δ - x0) = s_q - x0 := by linarith only [hx_eq]
  have hdv_le : G.d_vert ≤ L_p - s_c := by
    rw [← hL_f]
    exact G.hvert (CT.vert (finRotate m i_f)) (CT.vert i_f)
      (fun h ↦ (CT.chain_endpoints_dir hnc i_f).1 (congrArg T.pos h.symm))
  have h16δ : 16 * SP.P.δ ≤ G.d_vert := by
    have h1 := SP.P.hδ_sin
    have h2 : G.d_vert * G.s_sin ≤ G.d_vert * 1 :=
      mul_le_mul_of_nonneg_left G.hs_sin_le G.hd_vert.le
    linarith only [h1, h2]
  have hden_pos : 0 < L_p + SP.P.δ - (s_c - SP.P.δ / 4) := by
    linarith only [hdv_le, h16δ, SP.P.hδ_pos]
  have hden0_pos : 0 < L_p + SP.P.δ - x0 := by linarith only [hx0_le, hdv_le, h16δ, SP.P.hδ_pos]
  have hcross : (s_q - x0) * (L_p + SP.P.δ - (s_c - SP.P.δ / 4)) ≤
      (s_q - (s_c - SP.P.δ / 4)) * (L_p + SP.P.δ - x0) := by
    have : (s_q - (s_c - SP.P.δ / 4)) * (L_p + SP.P.δ - x0) -
        (s_q - x0) * (L_p + SP.P.δ - (s_c - SP.P.δ / 4)) =
        (L_p + SP.P.δ - s_q) * (x0 - (s_c - SP.P.δ / 4)) := by ring
    nlinarith only [this, hx0_ge, hsq_lt_L, SP.P.hδ_pos]
  have ht_le : t₀ * (L_p + SP.P.δ - (s_c - SP.P.δ / 4)) ≤ s_q - (s_c - SP.P.δ / 4) := by
    have hmul : (t₀ * (L_p + SP.P.δ - (s_c - SP.P.δ / 4))) * (L_p + SP.P.δ - x0) ≤
        (s_q - (s_c - SP.P.δ / 4)) * (L_p + SP.P.δ - x0) := by
      calc (t₀ * (L_p + SP.P.δ - (s_c - SP.P.δ / 4))) * (L_p + SP.P.δ - x0)
          = (t₀ * (L_p + SP.P.δ - x0)) * (L_p + SP.P.δ - (s_c - SP.P.δ / 4)) := by ring
        _ = (s_q - x0) * (L_p + SP.P.δ - (s_c - SP.P.δ / 4)) := by rw [ht_eq]
        _ ≤ _ := hcross
    exact le_of_mul_le_mul_right hmul hden0_pos
  have havoid : (s_q - (s_c - SP.P.δ / 4)) * (SP.e₁ + SP.η_leg p) <
      SP.e₁ * (L_p + SP.P.δ - (s_c - SP.P.δ / 4)) := SP.hη_leg_avoidF p hp q hq hq_op
  have hmul_e : (t₀ * (SP.e₁ + SP.η_leg p)) * (L_p + SP.P.δ - (s_c - SP.P.δ / 4)) <
      SP.e₁ * (L_p + SP.P.δ - (s_c - SP.P.δ / 4)) := by
    have h1 := mul_le_mul_of_nonneg_right ht_le
      (show (0 : ℝ) ≤ SP.e₁ + SP.η_leg p by linarith only [SP.he₁_pos, SP.hη_leg_pos p hp])
    calc (t₀ * (SP.e₁ + SP.η_leg p)) * (L_p + SP.P.δ - (s_c - SP.P.δ / 4))
        = (t₀ * (L_p + SP.P.δ - (s_c - SP.P.δ / 4))) * (SP.e₁ + SP.η_leg p) := by ring
      _ ≤ (s_q - (s_c - SP.P.δ / 4)) * (SP.e₁ + SP.η_leg p) := h1
      _ < _ := havoid
  have hlt : t₀ * (SP.e₁ + SP.η_leg p) < SP.e₁ := lt_of_mul_lt_mul_right hmul_e hden_pos.le
  linarith only [hlt]

end LegHeightBounds

end Papers.arxiv_2303_04350
