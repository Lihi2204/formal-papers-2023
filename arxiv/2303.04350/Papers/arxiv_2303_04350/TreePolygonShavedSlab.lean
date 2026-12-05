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

public import Papers.arxiv_2303_04350.TreePolygonShavedLocal

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Slab Intersection Analysis for the Shaved Polygon (`arXiv:2303.04350`, Section 4)

This module rules out non-consecutive slab-vs-wedge and slab-vs-slab intersections at non-leaf
vertices on shaved legs for `shavedPoly CT SP`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

section SlabIntersections

/-- Helper: slab chain `i` vs open-wedge non-shaved chain `j` at non-leaf vertex `v` on `p ∈ B`. -/
theorem shavedPoly_slab_vs_openWedge {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {i j : Fin m} (hij : i ≠ j)
    {v : V} (hv_nl : ¬ IsLeafVertex T v) {p : V × V} (hp : p ∈ B)
    (hv_leg : T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2))
    (hnot_sh_j : ¬ IsShavedChain CT B j)
    {dj : TreeDart T} (hdj_v : dj.1.2 = v)
    (hdj_role : dj = CT.dart j ∨ dj = CT.dart (finRotate m j) ∨
      ∃ r₀, 1 ≤ r₀ ∧ r₀ < CT.chainLen j ∧ dj = CT.chainDart j r₀)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hzi : z ∈ (shavedPoly CT SP).edgeSet ℝ i) (hzj : z ∈ (shavedPoly CT SP).edgeSet ℝ j)
    (hzj_w : z ∈ OpenWedge (T.pos v) (unitDir (T.pos v) (T.pos dj.1.1))
      (unitDir (T.pos v) (T.pos (ccwNext T v dj.1.1))))
    (hzj_ht : SP.P.η ≤ inner ℝ (z - T.pos v) (CT.rightNormal j))
    (hzi_slab : |inner ℝ (z - T.pos v) (-rot90 (unitDir (T.pos p.1) (T.pos p.2)))| ≤
      SP.e₁ + SP.η_leg p)
    (hi_spec : IsShavedChainFor CT p i ∨
      (v = CT.vert i ∧ IsShavedChainFor CT p ((finRotate m).symm i) ∧
        inner ℝ (z - T.pos v) (unitDir (T.pos p.1) (T.pos p.2)) < 0) ∨
      (v = CT.vert (finRotate m i) ∧ IsShavedChainFor CT p (finRotate m i) ∧
        0 < inner ℝ (z - T.pos v) (unitDir (T.pos p.1) (T.pos p.2))))
    (hv_on_i : T.pos v ∈ CT.chainSeg i) :
    (j = finRotate m i ∧ z = shavedPoly CT SP j) ∨
    (i = finRotate m j ∧ z = shavedPoly CT SP i) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  obtain ⟨hp_ne, ⟨w_l, hpl, huniq_l⟩, _, hseg_sub⟩ := spec.hB_struct p hp
  have hv_ne2 : v ≠ p.2 :=
    fun hEq ↦ hv_nl (hEq.symm ▸ (isLeafVertex_iff T p.2).mpr ⟨w_l, hpl, huniq_l⟩)
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  set n_p := -rot90 u_p
  have hu_n : ‖u_p‖ = 1 := norm_unitDir (fun h ↦ hp_ne (hnc_raw.2.1 h))
  have hn_n : ‖n_p‖ = 1 := by rw [show n_p = -rot90 u_p from rfl, norm_neg, norm_rot90, hu_n]
  set s_c := inner ℝ (z - T.pos v) u_p
  set h_c := inner ℝ (z - T.pos v) n_p
  have hzv_norm : SP.P.η ≤ ‖z - T.pos v‖ := by
    calc SP.P.η ≤ inner ℝ (z - T.pos v) (CT.rightNormal j) := hzj_ht
      _ ≤ |inner ℝ (z - T.pos v) (CT.rightNormal j)| := le_abs_self _
      _ ≤ ‖z - T.pos v‖ * ‖CT.rightNormal j‖ := abs_real_inner_le_norm _ _
      _ = ‖z - T.pos v‖ := by rw [CT.norm_rightNormal hnc j, mul_one]
  have hdecomp : z - T.pos v = s_c • u_p + h_c • n_p := by
    have hu2 : u_p 0 ^ 2 + u_p 1 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u_p; rw [hu_n, one_pow, Fin.sum_univ_two] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h.symm
    have hn0 : n_p 0 = u_p 1 := by
      change (-rot90 u_p) 0 = u_p 1; rw [PiLp.neg_apply, rot90_zero, neg_neg]
    have hn1 : n_p 1 = -u_p 0 := by
      change (-rot90 u_p) 1 = -u_p 0; rw [PiLp.neg_apply, rot90_one]
    apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s_c, h_c,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
        hn0, hn1]
      linear_combination -(z - T.pos v) 0 * hu2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s_c, h_c,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
        hn0, hn1]
      linear_combination -(z - T.pos v) 1 * hu2
  have hh_lt_η : |h_c| ≤ SP.P.η / 16 := by
    have h1 := SP.hη_leg_eta_sin p hp
    have h2 : SP.P.η * G.s_sin ≤ SP.P.η * 1 :=
      mul_le_mul_of_nonneg_left G.hs_sin_le SP.P.hη_pos.le
    linarith [hzi_slab]
  have hs_abs_ge : 3 * SP.P.η / 4 ≤ |s_c| := by
    have htri : ‖z - T.pos v‖ ≤ |s_c| + |h_c| := by
      calc ‖z - T.pos v‖ = ‖s_c • u_p + h_c • n_p‖ := by rw [hdecomp]
        _ ≤ ‖s_c • u_p‖ + ‖h_c • n_p‖ := norm_add_le _ _
        _ = |s_c| + |h_c| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu_n, hn_n, mul_one,
              mul_one]
    linarith [SP.P.hη_pos]
  have hs_ne : s_c ≠ 0 := abs_pos.mp (by linarith [SP.P.hη_pos])
  set ua := dj.1.1
  set ub := ccwNext T v ua
  have hua_adj : T.graph.Adj v ua := hdj_v ▸ dj.2.symm
  have hub_adj : T.graph.Adj v ub := ccwNext_adj T hua_adj
  set d_a := unitDir (T.pos v) (T.pos ua)
  set d_b := unitDir (T.pos v) (T.pos ub)
  have hda_n : ‖d_a‖ = 1 := norm_unitDir (fun h ↦ hua_adj.ne (hnc_raw.2.1 h))
  have hdb_n : ‖d_b‖ = 1 := norm_unitDir (fun h ↦ hub_adj.ne (hnc_raw.2.1 h))
  have hab_ne : ua ≠ ub := fun hEq ↦ hv_nl ((ccwNext_eq_self_iff_isLeaf hnc (d := dj)).mp
    (by rw [hdj_v]; exact hEq.symm) |> fun h ↦ hdj_v ▸ h)
  have hdab_ne : d_a ≠ d_b := fun h ↦
    hab_ne (noncrossing_dirAngle_inj hnc hua_adj hub_adj
      ((unitDir_eq_iff_dirAngle_eq (fun h' ↦ hua_adj.ne (hnc_raw.2.1 h'))
        (fun h' ↦ hub_adj.ne (hnc_raw.2.1 h'))).mp h))
  have hex_fwd_nbr : ∃ w : V, T.graph.Adj v w ∧ unitDir (T.pos v) (T.pos w) = u_p :=
    exists_leg_nbr_toward hnc hp_ne hseg_sub hv_leg hv_ne2
  have hex_bwd_nbr : v ≠ p.1 → ∃ w : V, T.graph.Adj v w ∧ unitDir (T.pos v) (T.pos w) = -u_p := by
    intro hv1
    obtain ⟨w, hvw, hdir⟩ := exists_leg_nbr_toward hnc hp_ne.symm
      (by rwa [segment_symm]) (by rwa [segment_symm]) hv1
    exact ⟨w, hvw, hdir.trans (unitDir_symm _ _)⟩
  have hno_nbr_in_wedge : ∀ w : V, T.graph.Adj v w →
      T.pos v + unitDir (T.pos v) (T.pos w) ∉ OpenWedge (T.pos v) d_a d_b := by
    intro w hvw hmem
    have hda_a : Complex.arg (planeToComplex d_a) = dirAngle (T.pos v) (T.pos ua) :=
      (dirAngle_eq_arg_unitDir (fun h ↦ hua_adj.ne (hnc_raw.2.1 h))).symm
    have hda_b : Complex.arg (planeToComplex d_b) = dirAngle (T.pos v) (T.pos ub) :=
      (dirAngle_eq_arg_unitDir (fun h ↦ hub_adj.ne (hnc_raw.2.1 h))).symm
    have hdir_w : dirAngle (T.pos v) (T.pos v + unitDir (T.pos v) (T.pos w)) =
        dirAngle (T.pos v) (T.pos w) := by
      have hne_w : T.pos v ≠ T.pos w := fun h ↦ hvw.ne (hnc_raw.2.1 h)
      have hnw : ‖unitDir (T.pos v) (T.pos w)‖ = 1 := norm_unitDir hne_w
      have hne1 : T.pos v ≠ T.pos v + unitDir (T.pos v) (T.pos w) := fun h ↦ by
        have h0 : unitDir (T.pos v) (T.pos w) = 0 := by
          have : T.pos v + unitDir (T.pos v) (T.pos w) - T.pos v = 0 := by rw [← h, sub_self]
          simpa using this
        rw [h0, norm_zero] at hnw; norm_num at hnw
      rw [dirAngle_eq_arg_unitDir hne1, dirAngle_eq_arg_unitDir hne_w]
      congr 2; rw [unitDir_eq, add_sub_cancel_left, hnw, inv_one, one_smul]
    rw [mem_openWedge_iff, hda_a, hda_b, hdir_w] at hmem
    rcases (ccwNext_eq_iff hnc hua_adj hub_adj).mp rfl with ⟨hall, _⟩ | ⟨_, hno⟩
    · exact hv_nl ((isLeafVertex_iff T v).mpr ⟨ua, hua_adj, hall⟩)
    · exact hno w hvw hmem.2
  have hd_on_leg : ∀ (w : V), T.graph.Adj v w →
      (unitDir (T.pos v) (T.pos w) = u_p ∨ unitDir (T.pos v) (T.pos w) = -u_p) →
      T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
    intro w hvw hdir
    rcases hdir with hdir | hdir
    · obtain ⟨w', hvw', hdir'⟩ := hex_fwd_nbr
      have hEq : w = w' := noncrossing_dirAngle_inj hnc hvw hvw'
        ((unitDir_eq_iff_dirAngle_eq (fun h ↦ hvw.ne (hnc_raw.2.1 h))
          (fun h ↦ hvw'.ne (hnc_raw.2.1 h))).mp (hdir.trans hdir'.symm))
      -- `w` lies in direction `+u_p` from `v`, and `p.2` cannot be in `openSegment v w`!
      have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
      rcases hv_leg with ⟨sv, tv, hsv, htv, hsvtv, hv_eq⟩
      have hL_pos : 0 < ‖T.pos p.2 - T.pos p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)
      have hdw_pos : 0 < ‖T.pos w - T.pos v‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hvw.ne' (hnc_raw.2.1 h)))
      set lam := ‖T.pos w - T.pos v‖ / ‖T.pos p.2 - T.pos p.1‖
      have hlam_pos : 0 < lam := div_pos hdw_pos hL_pos
      have hw_expr : T.pos w = (sv - lam) • T.pos p.1 + (tv + lam) • T.pos p.2 := by
        have h2 : T.pos w - T.pos v = lam • (T.pos p.2 - T.pos p.1) := by
          rw [sub_eq_norm_smul_unitDir (T.pos v) (T.pos w), hdir,
            sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos p.2), smul_smul]
          congr 1; dsimp only [lam]; field_simp [hL_pos.ne']
        have h3 : T.pos w = T.pos v + (T.pos w - T.pos v) := by abel
        rw [h3, h2, ← hv_eq]; module
      have hlam_le : lam ≤ sv := by
        by_contra hgt; push Not at hgt
        have hsv_pos : 0 < sv := by
          rcases eq_or_lt_of_le hsv with rfl | hp'
          · exfalso; have : tv = 1 := by linarith
            subst this; simp only [zero_smul, one_smul, zero_add] at hv_eq
            exact hv_ne2 (hnc_raw.2.1 hv_eq.symm)
          · exact hp'
        have hp2_open : T.pos p.2 ∈ openSegment ℝ (T.pos v) (T.pos w) := by
          refine ⟨1 - sv / lam, sv / lam, by rw [sub_pos, div_lt_one hlam_pos]; exact hgt,
            div_pos hsv_pos hlam_pos, by ring, ?_⟩
          rw [← hv_eq, hw_expr]
          have hinv : (sv / lam) * lam = sv := div_mul_cancel₀ sv hlam_pos.ne'
          rw [show tv = 1 - sv by linarith]; apply pt_ext <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination (T.pos p.2 _ - T.pos p.1 _) * hinv
        exact noncrossing_pos_notMem_openSegment hnc hvw hp2_open
      exact ⟨sv - lam, tv + lam, by linarith, by linarith, by linarith, hw_expr.symm⟩
    · by_cases hv1 : v = p.1
      · subst hv1
        have hcol : orient2 (T.pos p.1) (T.pos p.2) (T.pos w) = 0 := by
          have hcr : cross2 (T.pos p.2 - T.pos p.1) (T.pos w - T.pos p.1) = 0 := by
            rw [sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos p.2),
              sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos w), hdir]; simp [cross2_eq]; ring
          simpa only [orient2_eq, cross2_eq, PiLp.sub_apply] using hcr
        by_contra hnot; exact spec.hB_noncol p hp w hvw hnot hcol
      · have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
        rcases hv_leg with ⟨sv, tv, hsv, htv, hsvtv, hv_eq⟩
        have hL_pos : 0 < ‖T.pos p.2 - T.pos p.1‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)
        have hdw_pos : 0 < ‖T.pos w - T.pos v‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hvw.ne' (hnc_raw.2.1 h)))
        set lam := ‖T.pos w - T.pos v‖ / ‖T.pos p.2 - T.pos p.1‖
        have hlam_pos : 0 < lam := div_pos hdw_pos hL_pos
        have hw_expr : T.pos w = (sv + lam) • T.pos p.1 + (tv - lam) • T.pos p.2 := by
          have h2 : T.pos w - T.pos v = (-lam) • (T.pos p.2 - T.pos p.1) := by
            rw [sub_eq_norm_smul_unitDir (T.pos v) (T.pos w), hdir, smul_neg,
              sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos p.2), smul_smul, ← neg_smul]
            congr 1; dsimp only [lam]; field_simp [hL_pos.ne']
          have h3 : T.pos w = T.pos v + (T.pos w - T.pos v) := by abel
          rw [h3, h2, ← hv_eq]; module
        have hlam_le : lam ≤ tv := by
          by_contra hgt; push Not at hgt
          have htv_pos : 0 < tv := by
            rcases eq_or_lt_of_le htv with rfl | hp'
            · exfalso; have : sv = 1 := by linarith
              subst this; simp only [one_smul, zero_smul, add_zero] at hv_eq
              exact hv1 (hnc_raw.2.1 hv_eq.symm)
            · exact hp'
          have hp1_open : T.pos p.1 ∈ openSegment ℝ (T.pos v) (T.pos w) := by
            refine ⟨1 - tv / lam, tv / lam, by rw [sub_pos, div_lt_one hlam_pos]; exact hgt,
              div_pos htv_pos hlam_pos, by ring, ?_⟩
            rw [← hv_eq, hw_expr]
            have hinv : (tv / lam) * lam = tv := div_mul_cancel₀ tv hlam_pos.ne'
            rw [show sv = 1 - tv by linarith]; apply pt_ext <;>
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              linear_combination (T.pos p.1 _ - T.pos p.2 _) * hinv
          exact noncrossing_pos_notMem_openSegment hnc hvw hp1_open
        exact ⟨sv + lam, tv - lam, by linarith, by linarith, by linarith, hw_expr.symm⟩
  have hj_dir_not_leg : CT.chainDir j ≠ u_p ∧ CT.chainDir j ≠ -u_p := by
    constructor
    · intro hEq
      have hex_r : ∃ r, 1 ≤ r ∧ r ≤ CT.chainLen j ∧
          ((CT.chainDart j r).1.1 = v ∨ (CT.chainDart j r).1.2 = v) := by
        rcases hdj_role with h1 | h1 | ⟨r₀, hr1, hr2, h1⟩
        · exact ⟨1, le_rfl, CT.chainLen_pos j, Or.inl (by
            rw [CornerTour.chainDart_eq, Function.iterate_one, nextDart_src, ← h1]; exact hdj_v)⟩
        · exact ⟨CT.chainLen j, CT.chainLen_pos j, le_rfl, Or.inr (by
            rw [CornerTour.chainDart_eq, CT.chain_end, ← h1]; exact hdj_v)⟩
        · exact ⟨r₀, hr1, hr2.le, Or.inr (h1 ▸ hdj_v)⟩
      obtain ⟨r, hr1, hr2, hvr⟩ := hex_r
      have hdr_dir := CT.chainDart_unitDir j hr1 hr2; rw [hEq] at hdr_dir
      have ha_leg : T.pos (CT.chainDart j r).1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
        rcases hvr with h1 | h1
        · exact h1 ▸ hv_leg
        · exact hd_on_leg _ (h1 ▸ (CT.chainDart j r).2.symm)
            (Or.inr (by rw [← h1, unitDir_symm, hdr_dir]))
      have hb_leg : T.pos (CT.chainDart j r).1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
        rcases hvr with h1 | h1
        · exact hd_on_leg _ (h1 ▸ (CT.chainDart j r).2) (Or.inl (h1 ▸ hdr_dir))
        · exact h1 ▸ hv_leg
      exact hnot_sh_j ⟨p, hp,
        chainSeg_subset_leg_of_dart CT hnc spec hp j r hr1 hr2 ha_leg hb_leg, hEq⟩
    · intro hEq
      have hn_opp : CT.rightNormal j = -n_p := by
        rw [CornerTour.rightNormal_eq, hEq, rot90_neg, show n_p = -rot90 u_p from rfl]
      rw [hn_opp, inner_neg_right] at hzj_ht
      linarith [(abs_le.mp hh_lt_η).1, SP.P.hη_pos]
  -- Helper for `v = p.1` and `s_c < 0`: `i` MUST be shaved starting at `p.1` with reflex corner
  -- `cross2 d_in_i u_p < 0`, so `T.pos v + (-u_p) ∈ OpenWedge v d_in_i u_p`!
  have hp1_neg_case : v = p.1 → s_c < 0 →
      T.pos v + (-u_p) ∈ OpenWedge (T.pos v) d_a d_b →
      (j = finRotate m i ∧ z = shavedPoly CT SP j) ∨
      (i = finRotate m j ∧ z = shavedPoly CT SP i) := by
    intro hv1 hs_neg hmem_neg
    have hi_sh : IsShavedChainFor CT p i ∧ CT.vert i = v := by
      rcases hi_spec with hsh_i | ⟨hvi, hsh_prev, _⟩ | ⟨_, _, hs_pos'⟩
      · exact ⟨hsh_i,
        (shaved_start_eq_p1_of_mem CT hnc spec hp hsh_i (hv1 ▸ hv_on_i)).trans hv1.symm⟩
      · exact (shaved_end_ne_p1 CT hnc spec hp hsh_prev
          (by rw [Equiv.apply_symm_apply, ← hvi, hv1])).elim
      · linarith
    set d_in_i := unitDir (T.pos v) (T.pos (CT.dart i).1.1)
    have hadj_i : T.graph.Adj v (CT.dart i).1.1 := hi_sh.2 ▸ (CT.dart i).2.symm
    have hdin_i_n : ‖d_in_i‖ = 1 :=
      norm_unitDir (fun h ↦ hadj_i.ne (hnc_raw.2.1 h))
    have hcr_i_ne : cross2 d_in_i u_p ≠ 0 := by
      have h := corner_cross2_ne_zero CT (G := G) (hi_sh.2.symm ▸ hv_nl)
      rwa [hi_sh.2, hi_sh.1.2] at h
    rcases lt_or_gt_of_ne hcr_i_ne with hci_neg | hci_pos
    · have hdin_ne_up : d_in_i ≠ u_p := fun h ↦ hci_neg.ne (h ▸ cross2_self u_p)
      have hmem_i : T.pos v + (-u_p) ∈ OpenWedge (T.pos v) d_in_i u_p := by
        refine mem_openWedge_of_cross2_in hdin_i_n hu_n hdin_ne_up ?_ (fun h ↦ by linarith)
        rw [add_sub_cancel_left]
        have : cross2 d_in_i (-u_p) = -cross2 d_in_i u_p := by
          simp only [cross2_eq, PiLp.neg_apply]; ring
        linarith
      have hsrc_eq : (CT.dart i).1.1 = ua := by
        by_contra hne_src
        have hvi' : (CT.dart i).1.2 = v := hi_sh.2
        have hccw_i : unitDir (T.pos v) (T.pos (ccwNext T v (CT.dart i).1.1)) = u_p := by
          change unitDir (T.pos v) (T.pos (ccwNext T v (CT.dart i).1.1)) =
            unitDir (T.pos p.1) (T.pos p.2)
          rw [← hi_sh.1.2, CornerTour.chainDir_eq, hi_sh.2, nextDart_dst, hvi']
        exact Set.disjoint_left.mp (openWedge_disjoint_of_ccwNext hnc hadj_i hua_adj hne_src)
          (hccw_i.symm ▸ hmem_i) hmem_neg
      have hd_eq : CT.dart i = dj := Subtype.ext (Prod.ext hsrc_eq (hi_sh.2.trans hdj_v.symm))
      rcases hdj_role with h1 | h1 | ⟨r₀, hr1, hr2, h1⟩
      · exact (hij (CT.dart_injective (hd_eq.trans h1))).elim
      · have hi_eq : i = finRotate m j := CT.dart_injective (hd_eq.trans h1)
        exact Or.inr ⟨hi_eq, shavedPoly_consec_nonleaf_inter CT SP hi_eq hv_nl hi_sh.2 hzj hzi⟩
      · exfalso
        have hstr : IsStraightCorner T (CT.chainDart j r₀) := CT.chain_mid_straight j r₀ hr1 hr2
        rw [← h1, ← hd_eq] at hstr; exact (isCornerDart_iff T _).mp (CT.dart_isCorner i) hstr
    · exfalso
      have hpos := shaved_edge_proj_pos_of_start CT hmin hs SP hp hi_sh.1 hi_sh.2 hci_pos hzi
      linarith
  by_cases hcr_a0 : cross2 u_p d_a = 0
  · have hup0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ u_p := fun h ↦ by
      rw [← h, norm_zero] at hu_n; norm_num at hu_n
    have hda0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_a := fun h ↦ by
      rw [← h, norm_zero] at hda_n; norm_num at hda_n
    have hda_pm : d_a = u_p ∨ d_a = -u_p := by
      have h1u : unitDir 0 u_p = u_p := by rw [unitDir_eq, sub_zero, hu_n, inv_one, one_smul]
      have h2u : unitDir 0 d_a = d_a := by rw [unitDir_eq, sub_zero, hda_n, inv_one, one_smul]
      rw [← h1u, ← h2u] at hcr_a0
      rcases (cross2_unitDir_eq_zero_iff hup0 hda0).mp hcr_a0 with hEq | hOpp
      · left; rwa [h1u, h2u] at hEq
      · right; rwa [h1u, h2u] at hOpp
    have hdj_eq : dj = CT.dart j := by
      rcases hdj_role with h1 | h1 | ⟨r₀, hr1, hr2, h1⟩
      · exact h1
      · exfalso
        have hdir_j : d_a = -CT.chainDir j := by
          have h2 := CT.chainDart_unitDir j (CT.chainLen_pos j) le_rfl
          rw [CornerTour.chainDart_eq, CT.chain_end j, ← h1] at h2
          rw [show d_a = unitDir (T.pos dj.1.2) (T.pos dj.1.1) from hdj_v ▸ rfl, unitDir_symm, h2]
        rcases hda_pm with h | h
        · exact hj_dir_not_leg.2 (by rw [← neg_neg (CT.chainDir j), ← hdir_j, h])
        · exact hj_dir_not_leg.1 (by rw [← neg_neg (CT.chainDir j), ← hdir_j, h, neg_neg])
      · exfalso
        have hdir_j : d_a = -CT.chainDir j := by
          have h2 := CT.chainDart_unitDir j hr1 hr2.le; rw [← h1] at h2
          rw [show d_a = unitDir (T.pos dj.1.2) (T.pos dj.1.1) from hdj_v ▸ rfl, unitDir_symm, h2]
        rcases hda_pm with h | h
        · exact hj_dir_not_leg.2 (by rw [← neg_neg (CT.chainDir j), ← hdir_j, h])
        · exact hj_dir_not_leg.1 (by rw [← neg_neg (CT.chainDir j), ← hdir_j, h, neg_neg])
    have hvj : CT.vert j = v := by rw [CornerTour.vert_eq, ← hdj_eq]; exact hdj_v
    have hdb_eq_cj : d_b = CT.chainDir j := by
      have hvj' : (CT.dart j).1.2 = v := hvj
      dsimp only [d_b, ub, ua]
      rw [CornerTour.chainDir_eq, hvj, nextDart_dst, hvj', ← hdj_eq]
    have hcr_b_ne0 : cross2 u_p d_b ≠ 0 := fun h0 ↦ by
      have hdb0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_b := fun h ↦ by
        rw [← h, norm_zero] at hdb_n; norm_num at hdb_n
      have h1u : unitDir 0 u_p = u_p := by rw [unitDir_eq, sub_zero, hu_n, inv_one, one_smul]
      have h2u : unitDir 0 d_b = d_b := by rw [unitDir_eq, sub_zero, hdb_n, inv_one, one_smul]
      rw [← h1u, ← h2u] at h0
      rcases (cross2_unitDir_eq_zero_iff hup0 hdb0).mp h0 with hEq | hOpp
      · rw [h1u, h2u, hdb_eq_cj] at hEq; exact hj_dir_not_leg.1 hEq
      · rw [h1u, h2u, hdb_eq_cj] at hOpp; exact hj_dir_not_leg.2 hOpp
    have hhzj_exp : inner ℝ (z - T.pos v) (CT.rightNormal j) =
        s_c * cross2 u_p d_b + h_c * cross2 n_p d_b := by
      have h1 : inner ℝ (z - T.pos v) (CT.rightNormal j) = cross2 (z - T.pos v) d_b := by
        rw [hdb_eq_cj, CornerTour.rightNormal_eq, inner_neg_right, inner_rot90_right, neg_neg]
      rw [h1, hdecomp]; simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hterm2_le : |h_c * cross2 n_p d_b| ≤ SP.P.η / 16 := by
      rw [abs_mul]
      have hc1 : |cross2 n_p d_b| ≤ 1 := by
        calc |cross2 n_p d_b| ≤ ‖n_p‖ * ‖d_b‖ := cross2_le_norm_mul_norm _ _
          _ = 1 := by rw [hn_n, hdb_n, mul_one]
      linarith only [mul_le_mul hh_lt_η hc1 (abs_nonneg _) (by linarith only [SP.P.hη_pos])]
    have hprod_pos : 0 < s_c * cross2 u_p d_b := by
      linarith only [hhzj_exp, hzj_ht, (abs_le.mp hterm2_le).2, SP.P.hη_pos]
    rcases hda_pm with hda_pos | hda_neg
    · rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · have hcb_neg : cross2 u_p d_b < 0 := by nlinarith
        have hmem_neg : T.pos v + (-u_p) ∈ OpenWedge (T.pos v) d_a d_b := by
          refine mem_openWedge_of_cross2_out hda_n hdb_n hdab_ne ?_
            (fun h ↦ by rw [hda_pos] at h; linarith)
          rw [add_sub_cancel_left]
          have : cross2 (-u_p) d_b = -cross2 u_p d_b := by
            simp only [cross2_eq, PiLp.neg_apply]; ring
          linarith
        by_cases hv1 : v = p.1
        · exact hp1_neg_case hv1 hs_neg hmem_neg
        · obtain ⟨w, hvw, hdir_w⟩ := hex_bwd_nbr hv1
          exact (hno_nbr_in_wedge w hvw (hdir_w.symm ▸ hmem_neg)).elim
      · exfalso
        have hcv : 0 < cross2 d_a d_b := by rw [hda_pos]; nlinarith
        have hnot_sh_prev_j : ¬ IsShavedChain CT B ((finRotate m).symm j) := by
          rintro ⟨q, hq, hsub_q, hdir_q⟩
          have hq_eq : q = p := by
            by_contra hne
            have hv_q : T.pos v ∈ segment ℝ (T.pos q.1) (T.pos q.2) := by
              have hm : T.pos (CT.vert (finRotate m ((finRotate m).symm j))) ∈
                  CT.chainSeg ((finRotate m).symm j) := right_mem_segment ℝ _ _
              rw [Equiv.apply_symm_apply, hvj] at hm; exact hsub_q hm
            exact Set.disjoint_left.mp (spec.hB_disj q hq p hp hne) hv_q hv_leg
          subst hq_eq
          have h1 := CT.chainDart_unitDir ((finRotate m).symm j) (CT.chainLen_pos _) le_rfl
          rw [CornerTour.chainDart_eq, CT.chain_end, Equiv.apply_symm_apply, hdir_q] at h1
          have hda_opp : d_a = -u_p := by
            rw [show d_a = unitDir (T.pos (CT.dart j).1.2) (T.pos (CT.dart j).1.1) from by
              rw [← hdj_eq, hdj_v], unitDir_symm, h1]
          have h0 : u_p = 0 := by
            have h2 : (2 : ℝ) • u_p = 0 := by
              rw [two_smul]
              conv_lhs => rhs; rw [← hda_pos, hda_opp]
              exact add_neg_cancel _
            exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
          rw [h0, norm_zero] at hu_n; norm_num at hu_n
        have hnotB_j : ∀ q ∈ B, CT.vert j ≠ q.2 :=
          not_legLeaf_of_not_shaved_in CT hnc spec hnot_sh_prev_j
        have hcr0 : cross2 d_a (shavedPoly CT SP j - T.pos v) = SP.P.ε := by
          rw [shavedPoly_of_unshaved CT SP hnotB_j hnot_sh_j hnot_sh_prev_j,
            offsetPoly_of_not_isLeaf CT SP.P (hvj.symm ▸ hv_nl), hvj, add_sub_cancel_left]
          have hEq1 : unitDir (T.pos v) (T.pos (CT.dart j).1.1) = d_a := by rw [← hdj_eq]
          rw [hEq1, ← hdb_eq_cj]; exact cross2_in_miterVec hda_n hdb_n hdab_ne SP.P.ε
        have hcr1 : SP.P.ε ≤ cross2 d_a (shavedPoly CT SP (finRotate m j) - T.pos v) := by
          set Lj := ‖T.pos (CT.vert (finRotate m j)) - T.pos v‖
          have hsplit : shavedPoly CT SP (finRotate m j) - T.pos v =
              Lj • d_b + (shavedPoly CT SP (finRotate m j) - T.pos (CT.vert (finRotate m j))) := by
            have hba : T.pos (CT.vert (finRotate m j)) - T.pos v = Lj • d_b := by
              conv_lhs => rw [sub_eq_norm_smul_unitDir]
              rw [← hvj, (CT.chain_endpoints_dir hnc j).2, ← hdb_eq_cj, hvj]
            rw [← hba]; abel
          rw [hsplit, ← inner_rot90_left, inner_add_right, real_inner_smul_right,
            inner_rot90_left, inner_rot90_left]
          have hL_ge : G.d_vert ≤ Lj := G.hvert (CT.vert (finRotate m j)) v
            (fun h ↦ (CT.chain_endpoints_dir hnc j).1 (by rw [hvj, ← h]))
          have hcr_ge : G.s_sin ≤ cross2 d_a d_b := by
            have := G.hsin j (hvj.symm ▸ hv_nl)
            have hEq_cr : cross2 (unitDir (T.pos (CT.vert j)) (T.pos (CT.dart j).1.1))
                (CT.chainDir j) = cross2 d_a d_b := by rw [hvj, ← hdj_eq, ← hdb_eq_cj]
            rw [hEq_cr, abs_of_pos hcv] at this; exact this
          have herr : |cross2 d_a (shavedPoly CT SP (finRotate m j) -
              T.pos (CT.vert (finRotate m j)))| < 2 * SP.P.δ := by
            calc |cross2 d_a _| ≤ ‖d_a‖ * ‖shavedPoly CT SP (finRotate m j) -
                  T.pos (CT.vert (finRotate m j))‖ := cross2_le_norm_mul_norm _ _
              _ < 1 * (2 * SP.P.δ) := by
                  rw [hda_n]; linarith [shavedPoly_vert_dist_lt_two_delta CT SP (finRotate m j)]
              _ = 2 * SP.P.δ := one_mul _
          have hε_le : SP.P.ε ≤ SP.P.δ := by
            have h1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
            nlinarith [SP.P.hε_miter, SP.P.hε_pos]
          linarith [mul_le_mul hL_ge hcr_ge G.hs_sin.le (norm_nonneg _), (abs_lt.mp herr).1,
            SP.P.hδ_sin, SP.P.hδ_pos]
        have hcrz_ge : SP.P.ε ≤ cross2 d_a (z - T.pos v) := by
          rw [Polygon.edgeSet, affineSegment_eq_segment] at hzj
          rcases hzj with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
          have hcomb : s₀ • shavedPoly CT SP j + t₀ • shavedPoly CT SP (finRotate m j) - T.pos v =
              s₀ • (shavedPoly CT SP j - T.pos v) +
              t₀ • (shavedPoly CT SP (finRotate m j) - T.pos v) := by
            calc _ = s₀ • shavedPoly CT SP j + t₀ • shavedPoly CT SP (finRotate m j) -
                    (s₀ + t₀) • T.pos v := by rw [hst₀, one_smul]
              _ = _ := by module
          rw [hcomb, ← inner_rot90_left, inner_add_right, real_inner_smul_right,
            real_inner_smul_right, inner_rot90_left, inner_rot90_left, hcr0]
          have h1 := mul_le_mul_of_nonneg_left hcr1 ht₀
          have h2 : s₀ * SP.P.ε + t₀ * SP.P.ε = SP.P.ε := by rw [← add_mul, hst₀, one_mul]
          linarith only [h1, h2]
        have hcr_eq : cross2 d_a (z - T.pos v) = -h_c := by
          rw [hda_pos, ← inner_rot90_left, real_inner_comm]
          rw [show h_c = inner ℝ (z - T.pos v) (-rot90 u_p) from rfl, inner_neg_right, neg_neg]
        linarith [(abs_le.mp hh_lt_η).1, SP.P.hη_eps, SP.P.hη_pos]
    · by_cases hi_prev : i = (finRotate m).symm j
      · have hj_eq : j = finRotate m i := by rw [hi_prev, Equiv.apply_symm_apply]
        exact Or.inl ⟨hj_eq, shavedPoly_consec_nonleaf_inter CT SP hj_eq hv_nl hvj hzi hzj⟩
      · exfalso
        have hcb_neg : cross2 u_p d_b < 0 := by
          obtain ⟨w_f, hvw_f, hwf_dir⟩ := hex_fwd_nbr
          by_contra hge; push Not at hge
          have hpos : 0 < cross2 u_p d_b := lt_of_le_of_ne hge hcr_b_ne0.symm
          have hcr_ab_neg : cross2 d_a d_b < 0 := by
            rw [hda_neg]; have : cross2 (-u_p) d_b = -cross2 u_p d_b := by
              simp only [cross2_eq, PiLp.neg_apply]; ring
            linarith
          have hmem_f : T.pos v + u_p ∈ OpenWedge (T.pos v) d_a d_b := by
            refine mem_openWedge_of_cross2_out hda_n hdb_n hdab_ne ?_ (fun h ↦ by linarith)
            rw [add_sub_cancel_left]; exact hpos
          exact hno_nbr_in_wedge w_f hvw_f (hwf_dir.symm ▸ hmem_f)
        have hs_neg : s_c < 0 := by nlinarith
        rcases hi_spec with hsh_i | ⟨hvi, hsh_prev_i, _⟩ | ⟨_, _, hs_pos'⟩
        · have hvi_eq : CT.vert i = v := by
            by_contra hne_s
            rw [CT.chainSeg_eq_biUnion hnc i] at hv_on_i
            simp only [Set.mem_iUnion, exists_prop] at hv_on_i
            obtain ⟨ri, hri, hv_seg⟩ := hv_on_i
            have hri' := Finset.mem_Icc.mp hri
            have hv_ep : v = (CT.chainDart i ri).1.1 ∨ v = (CT.chainDart i ri).1.2 := by
              by_contra hne; push Not at hne
              have hv_op : T.pos v ∈ openSegment ℝ (T.pos (CT.chainDart i ri).1.1)
                  (T.pos (CT.chainDart i ri).1.2) := by
                rw [openSegment_eq_segment_sdiff (fun h ↦ (CT.chainDart i ri).2.ne (hnc_raw.2.1 h))]
                exact ⟨hv_seg, fun h ↦ h.elim (fun h ↦ hne.1 (hnc_raw.2.1 h))
                  (fun h ↦ hne.2 (hnc_raw.2.1 h))⟩
              exact noncrossing_pos_notMem_openSegment hnc (CT.chainDart i ri).2 hv_op
            have ⟨r₀, hr01, hr02, hdr0_v⟩ : ∃ r₀, 1 ≤ r₀ ∧ r₀ ≤ CT.chainLen i ∧
                (CT.chainDart i r₀).1.2 = v := by
              rcases hv_ep with h1 | h1
              · rcases eq_or_lt_of_le hri'.1 with rfl | hgt
                · exfalso; apply hne_s; change (CT.dart i).1.2 = v
                  rw [h1, CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]
                · refine ⟨ri - 1, by omega, by omega, ?_⟩
                  have hstep : (CT.chainDart i ri).1.1 = (CT.chainDart i (ri - 1)).1.2 := by
                    rw [CornerTour.chainDart_eq, show ri = (ri - 1) + 1 by omega,
                      Function.iterate_succ_apply', nextDart_src]; rfl
                  rw [← hstep, ← h1]
              · exact ⟨ri, hri'.1, hri'.2, h1.symm⟩
            have hdir0 : unitDir (T.pos v) (T.pos (CT.chainDart i r₀).1.1) = -u_p := by
              rw [← hdr0_v, unitDir_symm, CT.chainDart_unitDir i hr01 hr02, hsh_i.2]
            have hsrc_eq : (CT.chainDart i r₀).1.1 = ua := by
              have hadj0 : T.graph.Adj v (CT.chainDart i r₀).1.1 :=
                hdr0_v ▸ (CT.chainDart i r₀).2.symm
              exact noncrossing_dirAngle_inj hnc hadj0 hua_adj
                ((unitDir_eq_iff_dirAngle_eq (fun h ↦ hadj0.ne (hnc_raw.2.1 h))
                  (fun h ↦ hua_adj.ne (hnc_raw.2.1 h))).mp (hdir0.trans hda_neg.symm))
            have hd_eq : CT.chainDart i r₀ = CT.chainDart ((finRotate m).symm j)
                (CT.chainLen ((finRotate m).symm j)) := by
              conv_rhs =>
                rw [CornerTour.chainDart_eq, CT.chain_end, Equiv.apply_symm_apply, ← hdj_eq]
              exact Subtype.ext (Prod.ext hsrc_eq (hdr0_v.trans hdj_v.symm))
            have huniq := (CT.dart_mem_unique_chain (CT.chainDart i r₀)).unique
              (y₁ := ⟨i, ⟨r₀, hr01, hr02⟩⟩)
              (y₂ := ⟨(finRotate m).symm j, ⟨CT.chainLen _, CT.chainLen_pos _,
                le_rfl⟩⟩) rfl hd_eq.symm
            exact hi_prev (congrArg Sigma.fst huniq)
          set d_in_i := unitDir (T.pos v) (T.pos (CT.dart i).1.1)
          have hadj_i : T.graph.Adj v (CT.dart i).1.1 := hvi_eq ▸ (CT.dart i).2.symm
          have hdin_i_n : ‖d_in_i‖ = 1 :=
            norm_unitDir (fun h ↦ hadj_i.ne (hnc_raw.2.1 h))
          have hcr_i_ne : cross2 d_in_i u_p ≠ 0 := by
            have h := corner_cross2_ne_zero CT (G := G) (hvi_eq.symm ▸ hv_nl)
            rwa [hvi_eq, hsh_i.2] at h
          have hci_pos : 0 < cross2 d_in_i u_p := by
            by_contra hle; push Not at hle
            have hci_neg : cross2 d_in_i u_p < 0 := lt_of_le_of_ne hle hcr_i_ne
            have hdin_ne_up : d_in_i ≠ u_p := fun h ↦ hci_neg.ne (h ▸ cross2_self u_p)
            have hmem_b : T.pos v + d_b ∈ OpenWedge (T.pos v) d_in_i u_p := by
              refine mem_openWedge_of_cross2_out hdin_i_n hu_n hdin_ne_up ?_ (fun h ↦ by linarith)
              rw [add_sub_cancel_left]; linarith [cross2_symm u_p d_b]
            have hvi_eq' : (CT.dart i).1.2 = v := hvi_eq
            have hccw_i : ccwNext T v (CT.dart i).1.1 = (nextDart T (CT.dart i)).1.2 := by
              rw [nextDart_dst, hvi_eq']
            have hadj_out_i : T.graph.Adj v (ccwNext T v (CT.dart i).1.1) := ccwNext_adj T hadj_i
            have hda_in : Complex.arg (planeToComplex d_in_i) =
                dirAngle (T.pos v) (T.pos (CT.dart i).1.1) :=
              (dirAngle_eq_arg_unitDir (fun h ↦ hadj_i.ne (hnc_raw.2.1 h))).symm
            have hda_out : Complex.arg (planeToComplex u_p) =
                dirAngle (T.pos v) (T.pos (ccwNext T v (CT.dart i).1.1)) := by
              rw [hccw_i, show u_p = unitDir (T.pos p.1) (T.pos p.2) from rfl, ← hsh_i.2,
                CornerTour.chainDir_eq, hvi_eq]
              exact (dirAngle_eq_arg_unitDir
                (fun h ↦ (hccw_i ▸ hadj_out_i).ne (hnc_raw.2.1 h))).symm
            have hda_b' : dirAngle (T.pos v) (T.pos v + d_b) = dirAngle (T.pos v) (T.pos ub) := by
              have hne1 : T.pos v ≠ T.pos v + d_b := fun h ↦ by
                have h0 : d_b = 0 := by
                  have : T.pos v + d_b - T.pos v = 0 := by rw [← h, sub_self]
                  simpa using this
                rw [h0, norm_zero] at hdb_n; norm_num at hdb_n
              rw [dirAngle_eq_arg_unitDir hne1,
                dirAngle_eq_arg_unitDir (fun h ↦ hub_adj.ne (hnc_raw.2.1 h))]
              congr 2; rw [unitDir_eq, add_sub_cancel_left, hdb_n, inv_one, one_smul]
            rw [mem_openWedge_iff, hda_in, hda_out, hda_b'] at hmem_b
            rcases (ccwNext_eq_iff hnc hadj_i hadj_out_i).mp rfl with ⟨hall, _⟩ | ⟨_, hno⟩
            · exact hv_nl ((isLeafVertex_iff T v).mpr ⟨_, hadj_i, hall⟩)
            · exact hno ub hub_adj hmem_b.2
          have hpos := shaved_edge_proj_pos_of_start CT hmin hs SP hp hsh_i hvi_eq hci_pos hzi
          linarith
        · have hdir_in_i : unitDir (T.pos v) (T.pos (CT.dart i).1.1) = -u_p := by
            have h1 := CT.chainDart_unitDir ((finRotate m).symm i) (CT.chainLen_pos _) le_rfl
            rw [CornerTour.chainDart_eq, CT.chain_end, Equiv.apply_symm_apply, hsh_prev_i.2] at h1
            rw [hvi, show CT.vert i = (CT.dart i).1.2 from rfl, unitDir_symm, h1]
          have hsrc_eq : (CT.dart i).1.1 = ua := by
            have hadj_i : T.graph.Adj v (CT.dart i).1.1 := hvi ▸ (CT.dart i).2.symm
            exact noncrossing_dirAngle_inj hnc hadj_i hua_adj
              ((unitDir_eq_iff_dirAngle_eq (fun h ↦ hadj_i.ne (hnc_raw.2.1 h))
                (fun h ↦ hua_adj.ne (hnc_raw.2.1 h))).mp (hdir_in_i.trans hda_neg.symm))
          have hsrc_j : (CT.dart i).1.1 = (CT.dart j).1.1 :=
            hsrc_eq.trans (congrArg (fun d : TreeDart T ↦ d.1.1) hdj_eq)
          have hd_eq : CT.dart i = CT.dart j :=
            Subtype.ext (Prod.ext hsrc_j (hvi.symm.trans hvj.symm))
          exact hij (CT.dart_injective hd_eq)
        · linarith
  · by_cases hcr_b0 : cross2 u_p d_b = 0
    · have hup0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ u_p := fun h ↦ by
        rw [← h, norm_zero] at hu_n; norm_num at hu_n
      have hdb0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_b := fun h ↦ by
        rw [← h, norm_zero] at hdb_n; norm_num at hdb_n
      have hdb_pm : d_b = u_p ∨ d_b = -u_p := by
        have h1u : unitDir 0 u_p = u_p := by rw [unitDir_eq, sub_zero, hu_n, inv_one, one_smul]
        have h2u : unitDir 0 d_b = d_b := by rw [unitDir_eq, sub_zero, hdb_n, inv_one, one_smul]
        rw [← h1u, ← h2u] at hcr_b0
        rcases (cross2_unitDir_eq_zero_iff hup0 hdb0).mp hcr_b0 with hEq | hOpp
        · left; rwa [h1u, h2u] at hEq
        · right; rwa [h1u, h2u] at hOpp
      have hdj_eq : dj = CT.dart (finRotate m j) := by
        rcases hdj_role with h1 | h1 | ⟨r₀, hr1, hr2, h1⟩
        · exfalso
          have hvj' : (CT.dart j).1.2 = v := h1 ▸ hdj_v
          have hdir_j : d_b = CT.chainDir j := by
            dsimp only [d_b, ub, ua]
            rw [CornerTour.chainDir_eq, show CT.vert j = v from hvj', nextDart_dst, hvj', ← h1]
          rcases hdb_pm with h | h
          · exact hj_dir_not_leg.1 (hdir_j.symm.trans h)
          · exact hj_dir_not_leg.2 (hdir_j.symm.trans h)
        · exact h1
        · exfalso
          have hstr : IsStraightCorner T (CT.chainDart j r₀) := CT.chain_mid_straight j r₀ hr1 hr2
          rw [isStraightCorner_iff, nextDart_dst, ← h1, hdj_v] at hstr
          have hdin : unitDir (T.pos v) (T.pos ua) = -CT.chainDir j := by
            dsimp only [ua]; rw [← hdj_v, unitDir_symm, h1, CT.chainDart_unitDir j hr1 hr2.le]
          have hdir_j : d_b = CT.chainDir j := by dsimp only [d_b, ub]; rw [hstr, hdin, neg_neg]
          rcases hdb_pm with h | h
          · exact hj_dir_not_leg.1 (hdir_j.symm.trans h)
          · exact hj_dir_not_leg.2 (hdir_j.symm.trans h)
      have hvj' : CT.vert (finRotate m j) = v := by rw [CornerTour.vert_eq, ← hdj_eq]; exact hdj_v
      have hda_eq_cj : d_a = -CT.chainDir j := by
        have h1 := CT.chainDart_unitDir j (CT.chainLen_pos j) le_rfl
        rw [CornerTour.chainDart_eq, CT.chain_end j, ← hdj_eq] at h1
        rw [show d_a = unitDir (T.pos dj.1.2) (T.pos dj.1.1) from hdj_v ▸ rfl, unitDir_symm, h1]
      have hhzj_exp : inner ℝ (z - T.pos v) (CT.rightNormal j) =
          s_c * cross2 d_a u_p + h_c * cross2 d_a n_p := by
        have h1 : inner ℝ (z - T.pos v) (CT.rightNormal j) = cross2 d_a (z - T.pos v) := by
          rw [hda_eq_cj, ← inner_rot90_left, rot90_neg, real_inner_comm]; rfl
        rw [h1, hdecomp]; simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hterm2_le : |h_c * cross2 d_a n_p| ≤ SP.P.η / 16 := by
        rw [abs_mul]
        have hc1 : |cross2 d_a n_p| ≤ 1 := by
          calc |cross2 d_a n_p| ≤ ‖d_a‖ * ‖n_p‖ := cross2_le_norm_mul_norm _ _
            _ = 1 := by rw [hda_n, hn_n, mul_one]
        linarith only [mul_le_mul hh_lt_η hc1 (abs_nonneg _) (by linarith only [SP.P.hη_pos])]
      have hprod_pos : 0 < s_c * cross2 d_a u_p := by
        linarith only [hhzj_exp, hzj_ht, (abs_le.mp hterm2_le).2, SP.P.hη_pos]
      rcases hdb_pm with hdb_pos | hdb_neg
      · by_cases hi_next : i = finRotate m j
        · exact Or.inr ⟨hi_next, shavedPoly_consec_nonleaf_inter CT SP hi_next hv_nl
            (hi_next ▸ hvj') hzj hzi⟩
        · exfalso
          have hsh_next_j : IsShavedChainFor CT p (finRotate m j) := by
            have hdir_nj : CT.chainDir (finRotate m j) = u_p := by
              change unitDir (T.pos (CT.vert (finRotate m j)))
                (T.pos (nextDart T (CT.dart (finRotate m j))).1.2) = u_p
              rw [hvj', ← hdj_eq, nextDart_dst, hdj_v]; exact hdb_pos
            have hsrc_nj : (CT.chainDart (finRotate m j) 1).1.1 = v := by
              rw [CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]; exact hvj'
            have hdst_nj : (CT.chainDart (finRotate m j) 1).1.2 = ub := by
              rw [CornerTour.chainDart_eq, Function.iterate_one, ← hdj_eq, nextDart_dst, hdj_v]
            refine ⟨chainSeg_subset_leg_of_dart CT hnc spec hp _ 1 le_rfl (CT.chainLen_pos _)
              (hsrc_nj ▸ hv_leg) (hdst_nj ▸ hd_on_leg ub hub_adj (Or.inl hdb_pos)), hdir_nj⟩
          rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
          · have hca_neg : cross2 d_a u_p < 0 := by nlinarith
            have hmem_neg : T.pos v + (-u_p) ∈ OpenWedge (T.pos v) d_a d_b := by
              refine mem_openWedge_of_cross2_in hda_n hdb_n hdab_ne ?_
                (fun h ↦ by rw [hdb_pos] at h; linarith)
              rw [add_sub_cancel_left]
              have : cross2 d_a (-u_p) = -cross2 d_a u_p := by
                simp only [cross2_eq, PiLp.neg_apply]; ring
              linarith
            by_cases hv1 : v = p.1
            · rcases hp1_neg_case hv1 hs_neg hmem_neg with ⟨hj_eq, _⟩ | ⟨hi_eq, _⟩
              · -- `j = finRotate m i` impossible since `v = CT.vert (finRotate m j)` and `i = p.1`!
                have hi_sh : IsShavedChainFor CT p i := by
                  rcases hi_spec with h | ⟨hvi, hprev, _⟩ | ⟨_, _, hsp⟩
                  · exact h
                  · exact (shaved_end_ne_p1 CT hnc spec hp hprev
                      (by rw [Equiv.apply_symm_apply, ← hvi, hv1])).elim
                  · linarith
                have hvi_eq : CT.vert i = v :=
                  (shaved_start_eq_p1_of_mem CT hnc spec hp hi_sh (hv1 ▸ hv_on_i)).trans hv1.symm
                have hsrc1 : (CT.chainDart i 1).1.1 = v := by
                  rw [CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]; exact hvi_eq
                have hsrc2 : (CT.chainDart (finRotate m j) 1).1.1 = v := by
                  rw [CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]; exact hvj'
                have ha1 : T.graph.Adj v (CT.chainDart i 1).1.2 := hsrc1 ▸ (CT.chainDart i 1).2
                have ha2 : T.graph.Adj v (CT.chainDart (finRotate m j) 1).1.2 :=
                  hsrc2 ▸ (CT.chainDart (finRotate m j) 1).2
                have hd1 : unitDir (T.pos v) (T.pos (CT.chainDart i 1).1.2) = u_p := by
                  rw [← hsrc1, CT.chainDart_unitDir i le_rfl (CT.chainLen_pos i), hi_sh.2]
                have hd2 : unitDir (T.pos v) (T.pos (CT.chainDart (finRotate m j) 1).1.2) =
                  u_p := by
                  rw [← hsrc2, CT.chainDart_unitDir (finRotate m j) le_rfl (CT.chainLen_pos _),
                    hsh_next_j.2]
                have hdst := noncrossing_dirAngle_inj hnc ha1 ha2
                  ((unitDir_eq_iff_dirAngle_eq (fun h ↦ ha1.ne (hnc_raw.2.1 h))
                    (fun h ↦ ha2.ne (hnc_raw.2.1 h))).mp (hd1.trans hd2.symm))
                have huniq := (CT.dart_mem_unique_chain (CT.chainDart i 1)).unique
                  (y₁ := ⟨i, ⟨1, le_rfl, CT.chainLen_pos i⟩⟩)
                  (y₂ := ⟨finRotate m j, ⟨1, le_rfl, CT.chainLen_pos _⟩⟩) rfl
                  (Subtype.ext (Prod.ext (hsrc2.trans hsrc1.symm) hdst.symm))
                exact hi_next (congrArg Sigma.fst huniq)
              · exact hi_next hi_eq
            · obtain ⟨w, hvw, hdir_w⟩ := hex_bwd_nbr hv1
              exact hno_nbr_in_wedge w hvw (hdir_w.symm ▸ hmem_neg)
          · rcases hi_spec with hsh_i | ⟨_, _, hs_neg'⟩ | ⟨hvi', hsh_next_i, _⟩
            · have hve_i : CT.vert (finRotate m i) = v := by
                by_contra hne_e
                rw [CT.chainSeg_eq_biUnion hnc i] at hv_on_i
                simp only [Set.mem_iUnion, exists_prop] at hv_on_i
                obtain ⟨ri, hri, hv_seg⟩ := hv_on_i
                have hri' := Finset.mem_Icc.mp hri
                have hv_ep : v = (CT.chainDart i ri).1.1 ∨ v = (CT.chainDart i ri).1.2 := by
                  by_contra hne; push Not at hne
                  have hv_op : T.pos v ∈ openSegment ℝ (T.pos (CT.chainDart i ri).1.1)
                      (T.pos (CT.chainDart i ri).1.2) := by
                    rw [openSegment_eq_segment_sdiff
                      (fun h ↦ (CT.chainDart i ri).2.ne (hnc_raw.2.1 h))]
                    exact ⟨hv_seg, fun h ↦ h.elim (fun h ↦ hne.1 (hnc_raw.2.1 h))
                      (fun h ↦ hne.2 (hnc_raw.2.1 h))⟩
                  exact noncrossing_pos_notMem_openSegment hnc (CT.chainDart i ri).2 hv_op
                have ⟨r₀, hr01, hr02, hdr0_v⟩ : ∃ r₀, 1 ≤ r₀ ∧ r₀ ≤ CT.chainLen i ∧
                    (CT.chainDart i r₀).1.1 = v := by
                  rcases hv_ep with h1 | h1
                  · exact ⟨ri, hri'.1, hri'.2, h1.symm⟩
                  · rcases eq_or_lt_of_le hri'.2 with hEq | hlt
                    · exfalso; apply hne_e
                      rw [h1, hEq, CornerTour.chainDart_eq, CT.chain_end i]; rfl
                    · refine ⟨ri + 1, by omega, hlt, ?_⟩
                      rw [CornerTour.chainDart_eq, Function.iterate_succ_apply', nextDart_src]
                      exact h1.symm
                have hsrc2 : (CT.chainDart (finRotate m j) 1).1.1 = v := by
                  rw [CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]; exact hvj'
                have ha1 : T.graph.Adj v (CT.chainDart i r₀).1.2 := hdr0_v ▸ (CT.chainDart i r₀).2
                have ha2 : T.graph.Adj v (CT.chainDart (finRotate m j) 1).1.2 :=
                  hsrc2 ▸ (CT.chainDart (finRotate m j) 1).2
                have hd1 : unitDir (T.pos v) (T.pos (CT.chainDart i r₀).1.2) = u_p := by
                  rw [← hdr0_v, CT.chainDart_unitDir i hr01 hr02, hsh_i.2]
                have hd2 : unitDir (T.pos v) (T.pos (CT.chainDart (finRotate m j) 1).1.2) =
                  u_p := by
                  rw [← hsrc2, CT.chainDart_unitDir (finRotate m j) le_rfl (CT.chainLen_pos _),
                    hsh_next_j.2]
                have hdst := noncrossing_dirAngle_inj hnc ha1 ha2
                  ((unitDir_eq_iff_dirAngle_eq (fun h ↦ ha1.ne (hnc_raw.2.1 h))
                    (fun h ↦ ha2.ne (hnc_raw.2.1 h))).mp (hd1.trans hd2.symm))
                have huniq := (CT.dart_mem_unique_chain (CT.chainDart i r₀)).unique
                  (y₁ := ⟨i, ⟨r₀, hr01, hr02⟩⟩)
                  (y₂ := ⟨finRotate m j, ⟨1, le_rfl, CT.chainLen_pos _⟩⟩) rfl
                  (Subtype.ext (Prod.ext (hsrc2.trans hdr0_v.symm) hdst.symm))
                exact hi_next (congrArg Sigma.fst huniq)
              have hneg := shaved_edge_proj_neg_of_end CT hmin hs SP hp hsh_i hv_nl hve_i hzi
              linarith
            · linarith
            · have hsrc1 : (CT.chainDart (finRotate m i) 1).1.1 = v := by
                rw [CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]; exact hvi'.symm
              have hsrc2 : (CT.chainDart (finRotate m j) 1).1.1 = v := by
                rw [CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]; exact hvj'
              have ha1 : T.graph.Adj v (CT.chainDart (finRotate m i) 1).1.2 :=
                hsrc1 ▸ (CT.chainDart (finRotate m i) 1).2
              have ha2 : T.graph.Adj v (CT.chainDart (finRotate m j) 1).1.2 :=
                hsrc2 ▸ (CT.chainDart (finRotate m j) 1).2
              have hd1 : unitDir (T.pos v) (T.pos (CT.chainDart (finRotate m i) 1).1.2) = u_p := by
                rw [← hsrc1, CT.chainDart_unitDir _ le_rfl (CT.chainLen_pos _), hsh_next_i.2]
              have hd2 : unitDir (T.pos v) (T.pos (CT.chainDart (finRotate m j) 1).1.2) = u_p := by
                rw [← hsrc2, CT.chainDart_unitDir _ le_rfl (CT.chainLen_pos _), hsh_next_j.2]
              have hdst := noncrossing_dirAngle_inj hnc ha1 ha2
                ((unitDir_eq_iff_dirAngle_eq (fun h ↦ ha1.ne (hnc_raw.2.1 h))
                  (fun h ↦ ha2.ne (hnc_raw.2.1 h))).mp (hd1.trans hd2.symm))
              have huniq := (CT.dart_mem_unique_chain (CT.chainDart (finRotate m i) 1)).unique
                (y₁ := ⟨finRotate m i, ⟨1, le_rfl, CT.chainLen_pos _⟩⟩)
                (y₂ := ⟨finRotate m j, ⟨1, le_rfl, CT.chainLen_pos _⟩⟩) rfl
                (Subtype.ext (Prod.ext (hsrc2.trans hsrc1.symm) hdst.symm))
              exact hij ((finRotate m).injective (congrArg Sigma.fst huniq))
      · exfalso
        rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
        · have hcv : 0 < cross2 d_a d_b := by
            rw [hdb_neg]; have : cross2 d_a (-u_p) = -cross2 d_a u_p := by
              simp only [cross2_eq, PiLp.neg_apply]; ring
            nlinarith
          have hnot_sh_next_j : ¬ IsShavedChain CT B (finRotate m j) := by
            rintro ⟨q, hq, hsub_q, hdir_q⟩
            have hq_eq : q = p := by
              by_contra hne
              exact Set.disjoint_left.mp (spec.hB_disj q hq p hp hne)
                (hvj' ▸ hsub_q (left_mem_segment ℝ _ _)) hv_leg
            subst hq_eq
            have hdir_nj : CT.chainDir (finRotate m j) = -u_p := by
              change unitDir (T.pos (CT.vert (finRotate m j)))
                (T.pos (nextDart T (CT.dart (finRotate m j))).1.2) = -u_p
              rw [hvj', ← hdj_eq, nextDart_dst, hdj_v]; exact hdb_neg
            have h0 : u_p = 0 := by
              have hq_u : CT.chainDir (finRotate m j) = u_p := hdir_q
              have h2 : (2 : ℝ) • u_p = 0 := by
                rw [two_smul]
                conv_lhs => rhs; rw [← hq_u, hdir_nj]
                exact add_neg_cancel _
              exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
            rw [h0, norm_zero] at hu_n; norm_num at hu_n
          have hnot_in_nj : ¬ IsShavedChain CT B ((finRotate m).symm (finRotate m j)) := by
            rwa [Equiv.symm_apply_apply]
          have hnotB_nj : ∀ q ∈ B, CT.vert (finRotate m j) ≠ q.2 :=
            not_legLeaf_of_not_shaved_in CT hnc spec hnot_in_nj
          have hdir_nj_eq : CT.chainDir (finRotate m j) = d_b := by
            change unitDir (T.pos (CT.vert (finRotate m j)))
              (T.pos (nextDart T (CT.dart (finRotate m j))).1.2) = d_b
            rw [hvj', ← hdj_eq, nextDart_dst, hdj_v]
          have hcr1 : cross2 (shavedPoly CT SP (finRotate m j) - T.pos v) d_b = SP.P.ε := by
            rw [shavedPoly_of_unshaved CT SP hnotB_nj hnot_sh_next_j hnot_in_nj,
              offsetPoly_of_not_isLeaf CT SP.P (hvj'.symm ▸ hv_nl), hvj', hdir_nj_eq,
              add_sub_cancel_left]
            have : unitDir (T.pos v) (T.pos (CT.dart (finRotate m j)).1.1) = d_a := by rw [← hdj_eq]
            rw [this]; exact cross2_miterVec_out hda_n hdb_n hdab_ne SP.P.ε
          have hcr0 : SP.P.ε ≤ cross2 (shavedPoly CT SP j - T.pos v) d_b := by
            set Lj := ‖T.pos v - T.pos (CT.vert j)‖
            have hsplit : shavedPoly CT SP j - T.pos v =
                Lj • d_a + (shavedPoly CT SP j - T.pos (CT.vert j)) := by
              have hba : T.pos v - T.pos (CT.vert j) = Lj • (-d_a) := by
                conv_lhs => rw [sub_eq_norm_smul_unitDir]
                rw [← hvj', (CT.chain_endpoints_dir hnc j).2, hda_eq_cj, neg_neg, hvj']
              rw [smul_neg] at hba
              have : T.pos (CT.vert j) - T.pos v = Lj • d_a := by
                have h2 : T.pos (CT.vert j) - T.pos v = -(T.pos v - T.pos (CT.vert j)) := by abel
                rw [h2, hba, neg_neg]
              rw [← this]; abel
            have hlin : cross2 (Lj • d_a + (shavedPoly CT SP j - T.pos (CT.vert j))) d_b =
                Lj * cross2 d_a d_b + cross2 (shavedPoly CT SP j - T.pos (CT.vert j)) d_b := by
              simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [hsplit, hlin]
            have hL_ge : G.d_vert ≤ Lj := G.hvert v (CT.vert j)
              (fun h ↦ (CT.chain_endpoints_dir hnc j).1 (by rw [hvj', h]))
            have hcr_ge : G.s_sin ≤ cross2 d_a d_b := by
              have := G.hsin (finRotate m j) (hvj'.symm ▸ hv_nl)
              have hEq_cr : cross2 (unitDir (T.pos (CT.vert (finRotate m j)))
                  (T.pos (CT.dart (finRotate m j)).1.1)) (CT.chainDir (finRotate m j)) =
                  cross2 d_a d_b := by rw [hvj', ← hdj_eq, hdir_nj_eq]
              rw [hEq_cr, abs_of_pos hcv] at this; exact this
            have herr : |cross2 (shavedPoly CT SP j - T.pos (CT.vert j)) d_b| < 2 * SP.P.δ := by
              calc |cross2 _ d_b| ≤ ‖shavedPoly CT SP j - T.pos (CT.vert j)‖ * ‖d_b‖ :=
                    cross2_le_norm_mul_norm _ _
                _ < (2 * SP.P.δ) * 1 := by
                    rw [hdb_n]; linarith [shavedPoly_vert_dist_lt_two_delta CT SP j]
                _ = 2 * SP.P.δ := mul_one _
            have hε_le : SP.P.ε ≤ SP.P.δ := by
              have h1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
              nlinarith [SP.P.hε_miter, SP.P.hε_pos]
            linarith [mul_le_mul hL_ge hcr_ge G.hs_sin.le (norm_nonneg _), (abs_lt.mp herr).1,
              SP.P.hδ_sin, SP.P.hδ_pos]
          have hcrz_ge : SP.P.ε ≤ cross2 (z - T.pos v) d_b := by
            rw [Polygon.edgeSet, affineSegment_eq_segment] at hzj
            rcases hzj with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
            have hcomb : s₀ • shavedPoly CT SP j + t₀ • shavedPoly CT SP (finRotate m j) - T.pos v =
                s₀ • (shavedPoly CT SP j - T.pos v) +
                t₀ • (shavedPoly CT SP (finRotate m j) - T.pos v) := by
              calc _ = s₀ • shavedPoly CT SP j + t₀ • shavedPoly CT SP (finRotate m j) -
                      (s₀ + t₀) • T.pos v := by rw [hst₀, one_smul]
                _ = _ := by module
            have hlin : cross2 (s₀ • (shavedPoly CT SP j - T.pos v) +
                t₀ • (shavedPoly CT SP (finRotate m j) - T.pos v)) d_b =
                s₀ * cross2 (shavedPoly CT SP j - T.pos v) d_b +
                t₀ * cross2 (shavedPoly CT SP (finRotate m j) - T.pos v) d_b := by
              simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            rw [hcomb, hlin, hcr1]
            have h1 := mul_le_mul_of_nonneg_left hcr0 hs₀
            have h2 : s₀ * SP.P.ε + t₀ * SP.P.ε = SP.P.ε := by rw [← add_mul, hst₀, one_mul]
            linarith only [h1, h2]
          have hcr_eq : cross2 (z - T.pos v) d_b = -h_c := by
            rw [hdb_neg, show h_c = inner ℝ (z - T.pos v) (-rot90 u_p) from rfl,
              inner_neg_right, inner_rot90_right, neg_neg]
            simp only [cross2_eq, PiLp.neg_apply]; ring
          linarith only [hcrz_ge, hcr_eq, (abs_le.mp hh_lt_η).1, SP.P.hη_eps, SP.P.hη_pos]
        · obtain ⟨w_f, hvw_f, hwf_dir⟩ := hex_fwd_nbr
          have hca_pos : 0 < cross2 d_a u_p := by nlinarith
          have hcr_ab_neg : cross2 d_a d_b < 0 := by
            rw [hdb_neg]; have : cross2 d_a (-u_p) = -cross2 d_a u_p := by
              simp only [cross2_eq, PiLp.neg_apply]; ring
            linarith
          have hmem_f : T.pos v + u_p ∈ OpenWedge (T.pos v) d_a d_b := by
            refine mem_openWedge_of_cross2_in hda_n hdb_n hdab_ne ?_ (fun h ↦ by linarith)
            rw [add_sub_cancel_left]; exact hca_pos
          exact hno_nbr_in_wedge w_f hvw_f (hwf_dir.symm ▸ hmem_f)
    · have hba : |h_c| < |s_c| * |cross2 u_p d_a| := by
        have h1 := SP.hη_leg_edge_sin p hp v ua hua_adj hv_leg hcr_a0
        have h2 : |h_c| ≤ SP.P.η * |cross2 u_p d_a| / 16 := by linarith [hzi_slab]
        have h3 : (3 * SP.P.η / 4) * |cross2 u_p d_a| ≤ |s_c| * |cross2 u_p d_a| :=
          mul_le_mul_of_nonneg_right hs_abs_ge (abs_nonneg _)
        linarith [mul_pos SP.P.hη_pos (abs_pos.mpr hcr_a0)]
      have hbb : |h_c| < |s_c| * |cross2 u_p d_b| := by
        have h1 := SP.hη_leg_edge_sin p hp v ub hub_adj hv_leg hcr_b0
        have h2 : |h_c| ≤ SP.P.η * |cross2 u_p d_b| / 16 := by linarith [hzi_slab]
        have h3 : (3 * SP.P.η / 4) * |cross2 u_p d_b| ≤ |s_c| * |cross2 u_p d_b| :=
          mul_le_mul_of_nonneg_right hs_abs_ge (abs_nonneg _)
        linarith [mul_pos SP.P.hη_pos (abs_pos.mpr hcr_b0)]
      have hray := ray_mem_openWedge_of_slab hu_n hda_n hdb_n hdab_ne hzj_w hs_ne hdecomp hba hbb
      rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · simp only [not_lt.mpr hs_neg.le, ↓reduceIte] at hray
        by_cases hv1 : v = p.1
        · exact hp1_neg_case hv1 hs_neg hray
        · obtain ⟨w, hvw, hdir_w⟩ := hex_bwd_nbr hv1
          exact (hno_nbr_in_wedge w hvw (hdir_w.symm ▸ hray)).elim
      · simp only [hs_pos, ↓reduceIte] at hray
        obtain ⟨w_f, hvw_f, hwf_dir⟩ := hex_fwd_nbr
        exact (hno_nbr_in_wedge w_f hvw_f (hwf_dir.symm ▸ hray)).elim

/-- Helper: two distinct slab edges at a non-leaf vertex `v` on leg `p ∈ B` intersect only when
consecutive (at their shared miter vertex). -/
theorem shavedPoly_slab_vs_slab {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {i j : Fin m} (hij : i ≠ j)
    {v : V} (hv_nl : ¬ IsLeafVertex T v) {p : V × V} (hp : p ∈ B)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hzi : z ∈ (shavedPoly CT SP).edgeSet ℝ i) (hzj : z ∈ (shavedPoly CT SP).edgeSet ℝ j)
    (hv_on_i : T.pos v ∈ CT.chainSeg i) (hv_on_j : T.pos v ∈ CT.chainSeg j)
    (hi_spec : IsShavedChainFor CT p i ∨
      (v = CT.vert i ∧ IsShavedChainFor CT p ((finRotate m).symm i) ∧
        inner ℝ (z - T.pos v) (unitDir (T.pos p.1) (T.pos p.2)) < 0) ∨
      (v = CT.vert (finRotate m i) ∧ IsShavedChainFor CT p (finRotate m i) ∧
        0 < inner ℝ (z - T.pos v) (unitDir (T.pos p.1) (T.pos p.2))))
    (hj_spec : IsShavedChainFor CT p j ∨
      (v = CT.vert j ∧ IsShavedChainFor CT p ((finRotate m).symm j) ∧
        inner ℝ (z - T.pos v) (unitDir (T.pos p.1) (T.pos p.2)) < 0) ∨
      (v = CT.vert (finRotate m j) ∧ IsShavedChainFor CT p (finRotate m j) ∧
        0 < inner ℝ (z - T.pos v) (unitDir (T.pos p.1) (T.pos p.2)))) :
    (j = finRotate m i ∧ z = shavedPoly CT SP j) ∨
    (i = finRotate m j ∧ z = shavedPoly CT SP i) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  have hu_n : ‖u_p‖ = 1 := norm_unitDir (fun h ↦ (spec.hB_struct p hp).1 (hnc_raw.2.1 h))
  -- Uniqueness: any two shaved chains for `p` passing through `v` that share either the incoming
  -- `-u_p` dart or the outgoing `+u_p` dart at `v` must be EQUAL!
  have hsh_in_uniq : ∀ k₁ k₂ : Fin m, IsShavedChainFor CT p k₁ → IsShavedChainFor CT p k₂ →
      T.pos v ∈ CT.chainSeg k₁ → T.pos v ∈ CT.chainSeg k₂ →
      CT.vert k₁ ≠ v → CT.vert k₂ ≠ v → k₁ = k₂ := by
    intro k₁ k₂ h1 h2 hv1 hv2 hne1 hne2
    have hfind : ∀ k : Fin m, IsShavedChainFor CT p k → T.pos v ∈ CT.chainSeg k → CT.vert k ≠ v →
        ∃ r, 1 ≤ r ∧ r ≤ CT.chainLen k ∧ (CT.chainDart k r).1.2 = v ∧
          unitDir (T.pos v) (T.pos (CT.chainDart k r).1.1) = -u_p := by
      intro k hk hvk hne_k
      rw [CT.chainSeg_eq_biUnion hnc k] at hvk
      simp only [Set.mem_iUnion, exists_prop] at hvk
      obtain ⟨r, hr, hv_seg⟩ := hvk
      have hr' := Finset.mem_Icc.mp hr
      have hv_ep : v = (CT.chainDart k r).1.1 ∨ v = (CT.chainDart k r).1.2 := by
        by_contra hne; push Not at hne
        have hv_op : T.pos v ∈ openSegment ℝ (T.pos (CT.chainDart k r).1.1)
            (T.pos (CT.chainDart k r).1.2) := by
          rw [openSegment_eq_segment_sdiff (fun h ↦ (CT.chainDart k r).2.ne (hnc_raw.2.1 h))]
          exact ⟨hv_seg, fun h ↦ h.elim (fun h ↦ hne.1 (hnc_raw.2.1 h))
            (fun h ↦ hne.2 (hnc_raw.2.1 h))⟩
        exact noncrossing_pos_notMem_openSegment hnc (CT.chainDart k r).2 hv_op
      rcases hv_ep with h1' | h1'
      · rcases eq_or_lt_of_le hr'.1 with rfl | hgt
        · exfalso; apply hne_k; change (CT.dart k).1.2 = v
          rw [h1', CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]
        · have hstep : (CT.chainDart k r).1.1 = (CT.chainDart k (r - 1)).1.2 := by
            rw [CornerTour.chainDart_eq, show r = (r - 1) + 1 by omega,
              Function.iterate_succ_apply', nextDart_src]; rfl
          have hdst : (CT.chainDart k (r - 1)).1.2 = v := hstep.symm.trans h1'.symm
          exact ⟨r - 1, by omega, by omega, hdst,
            by rw [← hdst, unitDir_symm, CT.chainDart_unitDir k (by omega) (by omega), hk.2]⟩
      · exact ⟨r, hr'.1, hr'.2, h1'.symm,
          by rw [h1', unitDir_symm, CT.chainDart_unitDir k hr'.1 hr'.2, hk.2]⟩
    obtain ⟨r₁, hr11, hr12, hv_r1, hd1⟩ := hfind k₁ h1 hv1 hne1
    obtain ⟨r₂, hr21, hr22, hv_r2, hd2⟩ := hfind k₂ h2 hv2 hne2
    have ha1 : T.graph.Adj v (CT.chainDart k₁ r₁).1.1 := hv_r1 ▸ (CT.chainDart k₁ r₁).2.symm
    have ha2 : T.graph.Adj v (CT.chainDart k₂ r₂).1.1 := hv_r2 ▸ (CT.chainDart k₂ r₂).2.symm
    have hsrc := noncrossing_dirAngle_inj hnc ha1 ha2
      ((unitDir_eq_iff_dirAngle_eq (fun h ↦ ha1.ne (hnc_raw.2.1 h))
        (fun h ↦ ha2.ne (hnc_raw.2.1 h))).mp (hd1.trans hd2.symm))
    have huniq := (CT.dart_mem_unique_chain (CT.chainDart k₁ r₁)).unique
      (y₁ := ⟨k₁, ⟨r₁, hr11, hr12⟩⟩) (y₂ := ⟨k₂, ⟨r₂, hr21, hr22⟩⟩) rfl
      (Subtype.ext (Prod.ext hsrc.symm (hv_r2.trans hv_r1.symm)))
    exact congrArg Sigma.fst huniq
  have hsh_out_uniq : ∀ k₁ k₂ : Fin m, IsShavedChainFor CT p k₁ → IsShavedChainFor CT p k₂ →
      T.pos v ∈ CT.chainSeg k₁ → T.pos v ∈ CT.chainSeg k₂ →
      CT.vert (finRotate m k₁) ≠ v → CT.vert (finRotate m k₂) ≠ v → k₁ = k₂ := by
    intro k₁ k₂ h1 h2 hv1 hv2 hne1 hne2
    have hfind : ∀ k : Fin m, IsShavedChainFor CT p k → T.pos v ∈ CT.chainSeg k →
        CT.vert (finRotate m k) ≠ v →
        ∃ r, 1 ≤ r ∧ r ≤ CT.chainLen k ∧ (CT.chainDart k r).1.1 = v ∧
          unitDir (T.pos v) (T.pos (CT.chainDart k r).1.2) = u_p := by
      intro k hk hvk hne_k
      rw [CT.chainSeg_eq_biUnion hnc k] at hvk
      simp only [Set.mem_iUnion, exists_prop] at hvk
      obtain ⟨r, hr, hv_seg⟩ := hvk
      have hr' := Finset.mem_Icc.mp hr
      have hv_ep : v = (CT.chainDart k r).1.1 ∨ v = (CT.chainDart k r).1.2 := by
        by_contra hne; push Not at hne
        have hv_op : T.pos v ∈ openSegment ℝ (T.pos (CT.chainDart k r).1.1)
            (T.pos (CT.chainDart k r).1.2) := by
          rw [openSegment_eq_segment_sdiff (fun h ↦ (CT.chainDart k r).2.ne (hnc_raw.2.1 h))]
          exact ⟨hv_seg, fun h ↦ h.elim (fun h ↦ hne.1 (hnc_raw.2.1 h))
            (fun h ↦ hne.2 (hnc_raw.2.1 h))⟩
        exact noncrossing_pos_notMem_openSegment hnc (CT.chainDart k r).2 hv_op
      rcases hv_ep with h1' | h1'
      · exact ⟨r, hr'.1, hr'.2, h1'.symm,
          by rw [h1', CT.chainDart_unitDir k hr'.1 hr'.2, hk.2]⟩
      · rcases eq_or_lt_of_le hr'.2 with hEq | hlt
        · exfalso; apply hne_k; rw [h1', hEq, CornerTour.chainDart_eq, CT.chain_end k]; rfl
        · have hsrc : (CT.chainDart k (r + 1)).1.1 = v := by
            rw [CornerTour.chainDart_eq, Function.iterate_succ_apply', nextDart_src]; exact h1'.symm
          exact ⟨r + 1, by omega, hlt, hsrc,
            by rw [← hsrc, CT.chainDart_unitDir k (by omega) hlt, hk.2]⟩
    obtain ⟨r₁, hr11, hr12, hv_r1, hd1⟩ := hfind k₁ h1 hv1 hne1
    obtain ⟨r₂, hr21, hr22, hv_r2, hd2⟩ := hfind k₂ h2 hv2 hne2
    have ha1 : T.graph.Adj v (CT.chainDart k₁ r₁).1.2 := hv_r1 ▸ (CT.chainDart k₁ r₁).2
    have ha2 : T.graph.Adj v (CT.chainDart k₂ r₂).1.2 := hv_r2 ▸ (CT.chainDart k₂ r₂).2
    have hdst := noncrossing_dirAngle_inj hnc ha1 ha2
      ((unitDir_eq_iff_dirAngle_eq (fun h ↦ ha1.ne (hnc_raw.2.1 h))
        (fun h ↦ ha2.ne (hnc_raw.2.1 h))).mp (hd1.trans hd2.symm))
    have huniq := (CT.dart_mem_unique_chain (CT.chainDart k₁ r₁)).unique
      (y₁ := ⟨k₁, ⟨r₁, hr11, hr12⟩⟩) (y₂ := ⟨k₂, ⟨r₂, hr21, hr22⟩⟩) rfl
      (Subtype.ext (Prod.ext (hv_r2.trans hv_r1.symm) hdst.symm))
    exact congrArg Sigma.fst huniq
  -- Helper: if shaved chain `k_e` ends at `v` and shaved chain `k_s` starts at `v`, then `k_s` has
  -- a convex corner `0 < cross2 d_in_s u_p`!
  have hcs_pos_of_pair : ∀ k_e k_s : Fin m, IsShavedChainFor CT p k_e → IsShavedChainFor CT p k_s →
      CT.vert (finRotate m k_e) = v → CT.vert k_s = v →
      0 < cross2 (unitDir (T.pos v) (T.pos (CT.dart k_s).1.1)) u_p := by
    intro k_e k_s hsh_e hsh_s hve hvs
    set ke' := finRotate m k_e
    set d_in_s := unitDir (T.pos v) (T.pos (CT.dart k_s).1.1)
    have hadj_s : T.graph.Adj v (CT.dart k_s).1.1 := hvs ▸ (CT.dart k_s).2.symm
    have hdin_s_n : ‖d_in_s‖ = 1 := norm_unitDir (fun h ↦ hadj_s.ne (hnc_raw.2.1 h))
    have hcr_s_ne : cross2 d_in_s u_p ≠ 0 := by
      have h := corner_cross2_ne_zero CT (G := G) (hvs.symm ▸ hv_nl); rwa [hvs, hsh_s.2] at h
    by_contra hle; push Not at hle
    have hneg : cross2 d_in_s u_p < 0 := lt_of_le_of_ne hle hcr_s_ne
    have hdin_ne : d_in_s ≠ u_p := fun h ↦ hneg.ne (h ▸ cross2_self u_p)
    have hdin_e : unitDir (T.pos v) (T.pos (CT.dart ke').1.1) = -u_p := by
      have h1 := CT.chainDart_unitDir k_e (CT.chainLen_pos k_e) le_rfl
      rw [CornerTour.chainDart_eq, CT.chain_end k_e] at h1
      rw [← hve, show CT.vert ke' = (CT.dart ke').1.2 from rfl, unitDir_symm, h1, hsh_e.2]
    have hve' : (CT.dart ke').1.2 = v := hve
    have hvs' : (CT.dart k_s).1.2 = v := hvs
    have hce_pos : 0 < cross2 (-u_p) (CT.chainDir ke') := by
      have hne0 : cross2 (-u_p) (CT.chainDir ke') ≠ 0 := by
        have h := corner_cross2_ne_zero CT (G := G) (hve.symm ▸ hv_nl); rwa [hve, hdin_e] at h
      by_contra hle'; push Not at hle'
      have hneg' : cross2 (-u_p) (CT.chainDir ke') < 0 := lt_of_le_of_ne hle' hne0
      have hv_ne2 : v ≠ p.2 := fun hEq ↦ by
        obtain ⟨_, ⟨w_l, hpl, huniq_l⟩, _, _⟩ := spec.hB_struct p hp
        exact hv_nl (hEq.symm ▸ (isLeafVertex_iff T p.2).mpr ⟨w_l, hpl, huniq_l⟩)
      obtain ⟨w_f, hvw_f, hwf_dir⟩ := exists_leg_nbr_toward hnc (spec.hB_struct p hp).1
        (spec.hB_struct p hp).2.2.2 (hve ▸ hsh_e.1 (right_mem_segment ℝ _ _)) hv_ne2
      have hmem_f : T.pos v + u_p ∈ OpenWedge (T.pos v) (-u_p) (CT.chainDir ke') := by
        have hne_d : (-u_p) ≠ CT.chainDir ke' := fun h ↦ hneg'.ne (h ▸ cross2_self _)
        refine mem_openWedge_of_cross2_out (by rw [norm_neg]; exact hu_n)
          (CT.norm_chainDir hnc ke') hne_d ?_ (fun h ↦ by linarith)
        rw [add_sub_cancel_left]
        have : cross2 (-u_p) (CT.chainDir ke') = -cross2 u_p (CT.chainDir ke') := by
          simp only [cross2_eq, PiLp.neg_apply]; ring
        linarith
      have hadj_in : T.graph.Adj v (CT.dart ke').1.1 := hve ▸ (CT.dart ke').2.symm
      have hccw_e : ccwNext T v (CT.dart ke').1.1 = (nextDart T (CT.dart ke')).1.2 := by
        rw [nextDart_dst, hve']
      have hadj_out : T.graph.Adj v (ccwNext T v (CT.dart ke').1.1) := ccwNext_adj T hadj_in
      have hda1 : Complex.arg (planeToComplex (-u_p)) =
          dirAngle (T.pos v) (T.pos (CT.dart ke').1.1) := by
        rw [← hdin_e]; exact (dirAngle_eq_arg_unitDir (fun h ↦ hadj_in.ne (hnc_raw.2.1 h))).symm
      have hda2 : Complex.arg (planeToComplex (CT.chainDir ke')) =
          dirAngle (T.pos v) (T.pos (ccwNext T v (CT.dart ke').1.1)) := by
        rw [hccw_e, CornerTour.chainDir_eq, hve]
        exact (dirAngle_eq_arg_unitDir (fun h ↦ (hccw_e ▸ hadj_out).ne (hnc_raw.2.1 h))).symm
      have hda_f : dirAngle (T.pos v) (T.pos v + u_p) = dirAngle (T.pos v) (T.pos w_f) := by
        have hne1 : T.pos v ≠ T.pos v + u_p := fun h ↦ by
          have h0 : u_p = 0 := by
            have : T.pos v + u_p - T.pos v = 0 := by rw [← h, sub_self]
            simpa using this
          rw [h0, norm_zero] at hu_n; norm_num at hu_n
        rw [dirAngle_eq_arg_unitDir hne1,
          dirAngle_eq_arg_unitDir (fun h ↦ hvw_f.ne (hnc_raw.2.1 h)), hwf_dir]
        congr 2; rw [unitDir_eq, add_sub_cancel_left, hu_n, inv_one, one_smul]
      rw [mem_openWedge_iff, hda1, hda2, hda_f] at hmem_f
      rcases (ccwNext_eq_iff hnc hadj_in hadj_out).mp rfl with ⟨hall, _⟩ | ⟨_, hno⟩
      · exact hv_nl ((isLeafVertex_iff T v).mpr ⟨_, hadj_in, hall⟩)
      · exact hno w_f hvw_f hmem_f.2
    have hmem_b : T.pos v + CT.chainDir ke' ∈ OpenWedge (T.pos v) d_in_s u_p := by
      refine mem_openWedge_of_cross2_out hdin_s_n hu_n hdin_ne ?_ (fun h ↦ by linarith)
      rw [add_sub_cancel_left]
      have : cross2 (CT.chainDir ke') u_p = cross2 (-u_p) (CT.chainDir ke') := by
        simp only [cross2_eq, PiLp.neg_apply]; ring
      linarith
    have hccw_s : ccwNext T v (CT.dart k_s).1.1 = (nextDart T (CT.dart k_s)).1.2 := by
      rw [nextDart_dst, hvs']
    have hadj_out_s : T.graph.Adj v (ccwNext T v (CT.dart k_s).1.1) := ccwNext_adj T hadj_s
    have hwb_adj : T.graph.Adj v (nextDart T (CT.dart ke')).1.2 := by
      have h := (nextDart T (CT.dart ke')).2; rwa [nextDart_src, hve'] at h
    have hda1 : Complex.arg (planeToComplex d_in_s) =
        dirAngle (T.pos v) (T.pos (CT.dart k_s).1.1) :=
      (dirAngle_eq_arg_unitDir (fun h ↦ hadj_s.ne (hnc_raw.2.1 h))).symm
    have hda2 : Complex.arg (planeToComplex u_p) =
        dirAngle (T.pos v) (T.pos (ccwNext T v (CT.dart k_s).1.1)) := by
      rw [hccw_s, show u_p = unitDir (T.pos p.1) (T.pos p.2) from rfl, ← hsh_s.2,
        CornerTour.chainDir_eq, hvs]
      exact (dirAngle_eq_arg_unitDir (fun h ↦ (hccw_s ▸ hadj_out_s).ne (hnc_raw.2.1 h))).symm
    have hda_b : dirAngle (T.pos v) (T.pos v + CT.chainDir ke') =
        dirAngle (T.pos v) (T.pos (nextDart T (CT.dart ke')).1.2) := by
      have hnc_k := CT.norm_chainDir hnc ke'
      have hne1 : T.pos v ≠ T.pos v + CT.chainDir ke' := fun h ↦ by
        have h0 : CT.chainDir ke' = 0 := by
          have : T.pos v + CT.chainDir ke' - T.pos v = 0 := by rw [← h, sub_self]
          simpa using this
        rw [h0, norm_zero] at hnc_k; norm_num at hnc_k
      rw [dirAngle_eq_arg_unitDir hne1,
        dirAngle_eq_arg_unitDir (fun h ↦ hwb_adj.ne (hnc_raw.2.1 h)), CornerTour.chainDir_eq, hve]
      congr 2; rw [unitDir_eq, add_sub_cancel_left, ← hve, ← CornerTour.chainDir_eq, hnc_k,
        inv_one, one_smul]
    rw [mem_openWedge_iff, hda1, hda2, hda_b] at hmem_b
    rcases (ccwNext_eq_iff hnc hadj_s hadj_out_s).mp rfl with ⟨hall, _⟩ | ⟨_, hno⟩
    · exact hv_nl ((isLeafVertex_iff T v).mpr ⟨_, hadj_s, hall⟩)
    · exact hno _ hwb_adj hmem_b.2
  have hsh_pair_disj : ∀ k_e k_s : Fin m, IsShavedChainFor CT p k_e → IsShavedChainFor CT p k_s →
      CT.vert (finRotate m k_e) = v → CT.vert k_s = v →
      z ∈ (shavedPoly CT SP).edgeSet ℝ k_e → z ∈ (shavedPoly CT SP).edgeSet ℝ k_s → False := by
    intro k_e k_s hsh_e hsh_s hve hvs hze hzs
    have hs_neg := shaved_edge_proj_neg_of_end CT hmin hs SP hp hsh_e hv_nl hve hze
    have hcs_pos := hcs_pos_of_pair k_e k_s hsh_e hsh_s hve hvs
    have hs_pos := shaved_edge_proj_pos_of_start CT hmin hs SP hp hsh_s hvs hcs_pos hzs
    linarith
  -- Now dispatch all 3 × 3 combinations of `hi_spec` and `hj_spec`!
  rcases hi_spec with hsh_i | ⟨hvi, hsh_pi, hsi_neg⟩ | ⟨hvi', hsh_ni, hsi_pos⟩ <;>
  rcases hj_spec with hsh_j | ⟨hvj, hsh_pj, hsj_neg⟩ | ⟨hvj', hsh_nj, hsj_pos⟩
  · -- Both `i, j` are shaved for `p` (`i ≠ j`): one ends at `v`, the other starts at `v`!
    exfalso
    by_cases hvs_i : CT.vert i = v
    · have hve_i : CT.vert (finRotate m i) ≠ v := fun h ↦
        (CT.chain_endpoints_dir hnc i).1 (by rw [hvs_i, h])
      have hve_j : CT.vert (finRotate m j) = v := by
        by_contra hne; exact hij (hsh_out_uniq i j hsh_i hsh_j hv_on_i hv_on_j hve_i hne)
      exact hsh_pair_disj j i hsh_j hsh_i hve_j hvs_i hzj hzi
    · have hvs_j : CT.vert j = v := by
        by_contra hne; exact hij (hsh_in_uniq i j hsh_i hsh_j hv_on_i hv_on_j hvs_i hne)
      have hve_j : CT.vert (finRotate m j) ≠ v := fun h ↦
        (CT.chain_endpoints_dir hnc j).1 (by rw [hvs_j, h])
      have hve_i : CT.vert (finRotate m i) = v := by
        by_contra hne; exact hij (hsh_out_uniq i j hsh_i hsh_j hv_on_i hv_on_j hne hve_j)
      exact hsh_pair_disj i j hsh_i hsh_j hve_i hvs_j hzi hzj
  · -- `i` shaved, `prev j` shaved ending at `v` (with `s < 0`):
    have hv_pj : CT.vert (finRotate m ((finRotate m).symm j)) = v := by
      rw [Equiv.apply_symm_apply]; exact hvj.symm
    have hv_pj_mem : T.pos v ∈ CT.chainSeg ((finRotate m).symm j) :=
      hv_pj ▸ right_mem_segment ℝ _ _
    have hv_pj_ne_s : CT.vert ((finRotate m).symm j) ≠ v := fun h ↦
      (CT.chain_endpoints_dir hnc _).1 (by rw [h, hv_pj])
    by_cases hvs_i : CT.vert i = v
    · exfalso
      have hci_pos := hcs_pos_of_pair ((finRotate m).symm j) i hsh_pj hsh_i hv_pj hvs_i
      have hpos := shaved_edge_proj_pos_of_start CT hmin hs SP hp hsh_i hvs_i hci_pos hzi
      linarith
    · have hi_eq : i = (finRotate m).symm j :=
        hsh_in_uniq i ((finRotate m).symm j) hsh_i hsh_pj hv_on_i hv_pj_mem hvs_i hv_pj_ne_s
      have hj_eq : j = finRotate m i := by rw [hi_eq, Equiv.apply_symm_apply]
      exact Or.inl ⟨hj_eq, shavedPoly_consec_nonleaf_inter CT SP hj_eq hv_nl hvj.symm hzi hzj⟩
  · -- `i` shaved, `next j` shaved starting at `v` (with `s > 0`):
    have hv_nj_mem : T.pos v ∈ CT.chainSeg (finRotate m j) := hvj'.symm ▸ left_mem_segment ℝ _ _
    have hv_nj_ne_e : CT.vert (finRotate m (finRotate m j)) ≠ v := fun h ↦
      (CT.chain_endpoints_dir hnc (finRotate m j)).1 (by rw [← hvj', h])
    by_cases hve_i : CT.vert (finRotate m i) = v
    · exfalso
      have hneg := shaved_edge_proj_neg_of_end CT hmin hs SP hp hsh_i hv_nl hve_i hzi
      linarith
    · have hi_eq : i = finRotate m j :=
        hsh_out_uniq i (finRotate m j) hsh_i hsh_nj hv_on_i hv_nj_mem hve_i hv_nj_ne_e
      exact Or.inr ⟨hi_eq, shavedPoly_consec_nonleaf_inter CT SP hi_eq hv_nl
        (hi_eq ▸ hvj'.symm) hzj hzi⟩
  · -- `prev i` shaved ending at `v` (`s < 0`), `j` shaved:
    have hv_pi : CT.vert (finRotate m ((finRotate m).symm i)) = v := by
      rw [Equiv.apply_symm_apply]; exact hvi.symm
    have hv_pi_mem : T.pos v ∈ CT.chainSeg ((finRotate m).symm i) :=
      hv_pi ▸ right_mem_segment ℝ _ _
    have hv_pi_ne_s : CT.vert ((finRotate m).symm i) ≠ v := fun h ↦
      (CT.chain_endpoints_dir hnc _).1 (by rw [h, hv_pi])
    by_cases hvs_j : CT.vert j = v
    · exfalso
      have hcj_pos := hcs_pos_of_pair ((finRotate m).symm i) j hsh_pi hsh_j hv_pi hvs_j
      have hpos := shaved_edge_proj_pos_of_start CT hmin hs SP hp hsh_j hvs_j hcj_pos hzj
      linarith
    · have hj_eq : j = (finRotate m).symm i :=
        hsh_in_uniq j ((finRotate m).symm i) hsh_j hsh_pi hv_on_j hv_pi_mem hvs_j hv_pi_ne_s
      have hi_eq : i = finRotate m j := by rw [hj_eq, Equiv.apply_symm_apply]
      exact Or.inr ⟨hi_eq, shavedPoly_consec_nonleaf_inter CT SP hi_eq hv_nl hvi.symm hzj hzi⟩
  · -- Both `prev i` and `prev j` are shaved ending at `v` ⇒ `i = j`!
    exfalso
    have hv_pi : CT.vert (finRotate m ((finRotate m).symm i)) = v := by
      rw [Equiv.apply_symm_apply]; exact hvi.symm
    have hv_pj : CT.vert (finRotate m ((finRotate m).symm j)) = v := by
      rw [Equiv.apply_symm_apply]; exact hvj.symm
    have hEq := hsh_in_uniq ((finRotate m).symm i) ((finRotate m).symm j) hsh_pi hsh_pj
      (hv_pi ▸ right_mem_segment ℝ _ _) (hv_pj ▸ right_mem_segment ℝ _ _)
      (fun h ↦ (CT.chain_endpoints_dir hnc _).1 (by rw [h, hv_pi]))
      (fun h ↦ (CT.chain_endpoints_dir hnc _).1 (by rw [h, hv_pj]))
    exact hij ((finRotate m).symm.injective hEq)
  · exfalso; linarith
  · -- `next i` shaved starting at `v` (`s > 0`), `j` shaved:
    have hv_ni_mem : T.pos v ∈ CT.chainSeg (finRotate m i) := hvi'.symm ▸ left_mem_segment ℝ _ _
    have hv_ni_ne_e : CT.vert (finRotate m (finRotate m i)) ≠ v := fun h ↦
      (CT.chain_endpoints_dir hnc (finRotate m i)).1 (by rw [← hvi', h])
    by_cases hve_j : CT.vert (finRotate m j) = v
    · exfalso
      have hneg := shaved_edge_proj_neg_of_end CT hmin hs SP hp hsh_j hv_nl hve_j hzj
      linarith
    · have hj_eq : j = finRotate m i :=
        hsh_out_uniq j (finRotate m i) hsh_j hsh_ni hv_on_j hv_ni_mem hve_j hv_ni_ne_e
      exact Or.inl ⟨hj_eq, shavedPoly_consec_nonleaf_inter CT SP hj_eq hv_nl
        (hj_eq ▸ hvi'.symm) hzi hzj⟩
  · exfalso; linarith
  · -- Both `next i` and `next j` are shaved starting at `v` ⇒ `i = j`!
    exfalso
    have hEq := hsh_out_uniq (finRotate m i) (finRotate m j) hsh_ni hsh_nj
      (hvi'.symm ▸ left_mem_segment ℝ _ _) (hvj'.symm ▸ left_mem_segment ℝ _ _)
      (fun h ↦ (CT.chain_endpoints_dir hnc (finRotate m i)).1 (by rw [← hvi', h]))
      (fun h ↦ (CT.chain_endpoints_dir hnc (finRotate m j)).1 (by rw [← hvj', h]))
    exact hij ((finRotate m).injective hEq)


end SlabIntersections

end Papers.arxiv_2303_04350
