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

public import Papers.arxiv_2303_04350.TreePolygonShavedCoords

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Wedge/Slab Classification for the Shaved Polygon (`arXiv:2303.04350`, Section 4)

This module classifies non-shaved edges locally at non-leaf vertices and proves consecutive-edge
intersection uniqueness for `shavedPoly CT SP`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

/-! ### Local Wedge / Slab Classification at Non-Leaf Vertices -/

section NonLeafClassification

/-- Antisymmetry of the 2D planar cross product `cross2`. -/
theorem cross2_symm (a b : EuclideanSpace ℝ (Fin 2)) : cross2 a b = -cross2 b a := by
  simp only [cross2_eq]; ring

/-- Helper: if `z = v + s • u_p + h • (-rot90 u_p)` lies in `OpenWedge v d_a d_b`
(unit `d_a ≠ d_b`),
and `|h| < |s| * |cross2 u_p d_a|` and `|h| < |s| * |cross2 u_p d_b|`, then
`v + (if 0 < s then u_p else -u_p) ∈ OpenWedge v d_a d_b`. -/
theorem ray_mem_openWedge_of_slab {v z u_p d_a d_b : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u_p‖ = 1) (ha : ‖d_a‖ = 1) (hb : ‖d_b‖ = 1) (hab : d_a ≠ d_b)
    (hz : z ∈ OpenWedge v d_a d_b) {s h : ℝ} (hs_ne : s ≠ 0)
    (hdecomp : z - v = s • u_p + h • (-rot90 u_p))
    (hba : |h| < |s| * |cross2 u_p d_a|) (hbb : |h| < |s| * |cross2 u_p d_b|) :
    v + (if 0 < s then u_p else -u_p) ∈ OpenWedge v d_a d_b := by
  set n_p := -rot90 u_p
  set e_s := if 0 < s then u_p else -u_p
  have hn_n : ‖n_p‖ = 1 := by rw [show n_p = -rot90 u_p from rfl, norm_neg, norm_rot90, hu]
  have hes_eq : s • u_p = |s| • e_s := by
    dsimp only [e_s]; split_ifs with hpos
    · rw [abs_of_pos hpos]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hs_ne), smul_neg, neg_smul, neg_neg]
  have hcr_a : cross2 d_a (z - v) = |s| * cross2 d_a e_s + h * cross2 d_a n_p := by
    rw [hdecomp, hes_eq]; simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcr_b : cross2 (z - v) d_b = |s| * cross2 e_s d_b + h * cross2 n_p d_b := by
    rw [hdecomp, hes_eq]; simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcr_ea_abs : |cross2 d_a e_s| = |cross2 u_p d_a| := by
    dsimp only [e_s]; split_ifs
    · rw [cross2_symm, abs_neg]
    · have : cross2 d_a (-u_p) = cross2 u_p d_a := by
        simp only [cross2_eq, PiLp.neg_apply]; ring
      rw [this]
  have hcr_eb_abs : |cross2 e_s d_b| = |cross2 u_p d_b| := by
    dsimp only [e_s]; split_ifs
    · rfl
    · have : cross2 (-u_p) d_b = -cross2 u_p d_b := by
        simp only [cross2_eq, PiLp.neg_apply]; ring
      rw [this, abs_neg]
  have hdom_a : |h * cross2 d_a n_p| < |(|s| * cross2 d_a e_s)| := by
    rw [abs_mul, abs_mul, abs_abs, hcr_ea_abs]
    have h1 : |cross2 d_a n_p| ≤ 1 := by
      calc |cross2 d_a n_p| ≤ ‖d_a‖ * ‖n_p‖ := cross2_le_norm_mul_norm _ _
        _ = 1 := by rw [ha, hn_n, mul_one]
    linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg h)]
  have hdom_b : |h * cross2 n_p d_b| < |(|s| * cross2 e_s d_b)| := by
    rw [abs_mul, abs_mul, abs_abs, hcr_eb_abs]
    have h1 : |cross2 n_p d_b| ≤ 1 := by
      calc |cross2 n_p d_b| ≤ ‖n_p‖ * ‖d_b‖ := cross2_le_norm_mul_norm _ _
        _ = 1 := by rw [hn_n, hb, mul_one]
    linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg h)]
  have hs_pos : 0 < |s| := abs_pos.mpr hs_ne
  have hsign_a : 0 < cross2 d_a (z - v) ↔ 0 < cross2 d_a e_s := by
    rw [hcr_a]; constructor
    · intro hpos; by_contra hle; push Not at hle
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs_pos.le hle)] at hdom_a
      linarith [(abs_lt.mp hdom_a).2]
    · intro hpos; rw [abs_of_pos (mul_pos hs_pos hpos)] at hdom_a; linarith [(abs_lt.mp hdom_a).1]
  have hsign_b : 0 < cross2 (z - v) d_b ↔ 0 < cross2 e_s d_b := by
    rw [hcr_b]; constructor
    · intro hpos; by_contra hle; push Not at hle
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs_pos.le hle)] at hdom_b
      linarith [(abs_lt.mp hdom_b).2]
    · intro hpos; rw [abs_of_pos (mul_pos hs_pos hpos)] at hdom_b; linarith [(abs_lt.mp hdom_b).1]
  have hz_ne : z ≠ v := ((mem_openWedge_iff ..).mp hz).1
  have hz_ccw : IsCCWBetween (Complex.arg (planeToComplex d_a))
      (Complex.arg (planeToComplex d_b)) (dirAngle v z) := ((mem_openWedge_iff ..).mp hz).2
  have hnot_opp : ¬ (z ∈ OpenWedge v d_b d_a) := fun h2 ↦ by
    have h1 := (mem_openWedge_iff ..).mp hz
    have h2' := (mem_openWedge_iff ..).mp h2
    rw [isCCWBetween_iff] at h1 h2'
    rcases h1.2 with ⟨_, _, _⟩ | ⟨_, h | h⟩ <;> rcases h2'.2 with ⟨_, _, _⟩ | ⟨_,
      h' | h'⟩ <;> linarith
  have hnot_eq_ray : ∀ d : EuclideanSpace ℝ (Fin 2), ‖d‖ = 1 →
      (d = d_a ∨ d = d_b) → unitDir v z ≠ d := by
    intro d _ hd hEq
    rw [dirAngle_eq_arg_unitDir hz_ne.symm, hEq] at hz_ccw
    rw [isCCWBetween_iff] at hz_ccw
    rcases hd with rfl | rfl <;> (rcases hz_ccw with ⟨_, _, _⟩ | ⟨_, h | h⟩ <;> linarith)
  have hunit_of_cr0 : ∀ d : EuclideanSpace ℝ (Fin 2), ‖d‖ = 1 → cross2 d (z - v) = 0 →
      unitDir v z = d ∨ unitDir v z = -d := by
    intro d hd h0
    have hpos_n : 0 < ‖z - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
    have hcr_u0 : cross2 d (unitDir v z) = 0 := by
      have : cross2 d (z - v) = ‖z - v‖ * cross2 d (unitDir v z) := by
        conv_lhs => rw [sub_eq_norm_smul_unitDir v z]
        simp only [cross2_eq, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h0] at this; exact (mul_eq_zero.mp this.symm).resolve_left hpos_n.ne'
    have hd0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d := fun h ↦ by
      rw [← h, norm_zero] at hd; norm_num at hd
    have hu0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ unitDir v z := fun h ↦ by
      have := norm_unitDir hz_ne.symm; rw [← h, norm_zero] at this; norm_num at this
    have h1u : unitDir 0 d = d := by rw [unitDir_eq, sub_zero, hd, inv_one, one_smul]
    have h2u : unitDir 0 (unitDir v z) = unitDir v z := by
      rw [unitDir_eq, sub_zero, norm_unitDir hz_ne.symm, inv_one, one_smul]
    rw [← h1u, ← h2u] at hcr_u0
    rcases (cross2_unitDir_eq_zero_iff hd0 hu0).mp hcr_u0 with hEq | hOpp
    · left; rwa [h1u, h2u] at hEq
    · right; rwa [h1u, h2u] at hOpp
  have hpos_n : 0 < ‖z - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)
  rcases lt_trichotomy (cross2 d_a d_b) 0 with hrefl | hstr | hcv
  · have hor : 0 < cross2 d_a (z - v) ∨ 0 < cross2 (z - v) d_b := by
      by_contra hboth; push Not at hboth
      rcases eq_or_lt_of_le hboth.1 with h0a | hlta
      · rcases hunit_of_cr0 d_a ha h0a with hu1 | hu1
        · exact hnot_eq_ray d_a ha (Or.inl rfl) hu1
        · have : cross2 (z - v) d_b = ‖z - v‖ * cross2 (unitDir v z) d_b := by
            conv_lhs => rw [sub_eq_norm_smul_unitDir v z]
            simp only [cross2_eq, PiLp.smul_apply, smul_eq_mul]; ring
          rw [this, hu1] at hboth
          have : cross2 (-d_a) d_b = -cross2 d_a d_b := by
            simp only [cross2_eq, PiLp.neg_apply]; ring
          nlinarith
      · rcases eq_or_lt_of_le hboth.2 with h0b | hltb
        · have h0b' : cross2 d_b (z - v) = 0 := by linarith [cross2_symm d_b (z - v)]
          rcases hunit_of_cr0 d_b hb h0b' with hu1 | hu1
          · exact hnot_eq_ray d_b hb (Or.inr rfl) hu1
          · have : cross2 d_a (z - v) = ‖z - v‖ * cross2 d_a (unitDir v z) := by
              conv_lhs => rw [sub_eq_norm_smul_unitDir v z]
              simp only [cross2_eq, PiLp.smul_apply, smul_eq_mul]; ring
            rw [this, hu1] at hlta
            have : cross2 d_a (-d_b) = -cross2 d_a d_b := by
              simp only [cross2_eq, PiLp.neg_apply]; ring
            nlinarith
        · exact hnot_opp (mem_openWedge_of_cross2_in hb ha hab.symm
            (by linarith [cross2_symm d_b (z - v)]) (fun _ ↦ by linarith [cross2_symm d_a (z - v)]))
    rcases hor with h1 | h2
    · refine mem_openWedge_of_cross2_in ha hb hab ?_ (fun h ↦ by linarith)
      rw [add_sub_cancel_left]; exact hsign_a.mp h1
    · refine mem_openWedge_of_cross2_out ha hb hab ?_ (fun h ↦ by linarith)
      rw [add_sub_cancel_left]; exact hsign_b.mp h2
  · have hda_pos : 0 < cross2 d_a (z - v) := by
      have hda0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_a := fun h ↦ by
        rw [← h, norm_zero] at ha; norm_num at ha
      have hdb0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_b := fun h ↦ by
        rw [← h, norm_zero] at hb; norm_num at hb
      have h1u : unitDir 0 d_a = d_a := by rw [unitDir_eq, sub_zero, ha, inv_one, one_smul]
      have h2u : unitDir 0 d_b = d_b := by rw [unitDir_eq, sub_zero, hb, inv_one, one_smul]
      have hneg : d_b = -d_a := by
        rw [← h1u, ← h2u] at hstr
        rcases (cross2_unitDir_eq_zero_iff hda0 hdb0).mp hstr with hEq | hOpp
        · rw [h1u, h2u] at hEq; exact (hab hEq.symm).elim
        · rwa [h1u, h2u] at hOpp
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h0 | hlt
      · rcases hunit_of_cr0 d_a ha h0 with hu1 | hu1
        · exact hnot_eq_ray d_a ha (Or.inl rfl) hu1
        · exact hnot_eq_ray d_b hb (Or.inr rfl) (hu1.trans hneg.symm)
      · have h1 : 0 < cross2 d_b (z - v) := by
          rw [hneg]; have : cross2 (-d_a) (z - v) = -cross2 d_a (z - v) := by
            simp only [cross2_eq, PiLp.neg_apply]; ring
          linarith
        exact hnot_opp (mem_openWedge_of_cross2_in hb ha hab.symm h1
          (fun h ↦ by linarith [cross2_symm d_a d_b]))
    refine mem_openWedge_of_cross2_in ha hb hab ?_ (fun h ↦ by linarith)
    rw [add_sub_cancel_left]; exact hsign_a.mp hda_pos
  · have hcr_ba : cross2 d_b d_a < 0 := by linarith [cross2_symm d_a d_b]
    have h1 : 0 < cross2 d_a (z - v) := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h0 | hlt
      · rcases hunit_of_cr0 d_a ha h0 with hu1 | hu1
        · exact hnot_eq_ray d_a ha (Or.inl rfl) hu1
        · have hdb_pos : 0 < cross2 d_b (z - v) := by
            have : cross2 d_b (z - v) = ‖z - v‖ * cross2 d_b (unitDir v z) := by
              conv_lhs => rw [sub_eq_norm_smul_unitDir v z]
              simp only [cross2_eq, PiLp.smul_apply, smul_eq_mul]; ring
            rw [this, hu1]
            have : cross2 d_b (-d_a) = cross2 d_a d_b := by
              simp only [cross2_eq, PiLp.neg_apply]; ring
            rw [this]; exact mul_pos hpos_n hcv
          exact hnot_opp (mem_openWedge_of_cross2_in hb ha hab.symm hdb_pos (fun h ↦ by linarith))
      · exact hnot_opp (mem_openWedge_of_cross2_out hb ha hab.symm
          (by linarith [cross2_symm d_a (z - v)]) (fun h ↦ by linarith))
    have h2 : 0 < cross2 (z - v) d_b := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h0 | hlt
      · rcases hunit_of_cr0 d_b hb (by linarith [cross2_symm d_b (z - v)]) with hu1 | hu1
        · exact hnot_eq_ray d_b hb (Or.inr rfl) hu1
        · have hda_pos : 0 < cross2 (z - v) d_a := by
            have : cross2 (z - v) d_a = ‖z - v‖ * cross2 (unitDir v z) d_a := by
              conv_lhs => rw [sub_eq_norm_smul_unitDir v z]
              simp only [cross2_eq, PiLp.smul_apply, smul_eq_mul]; ring
            rw [this, hu1]
            have : cross2 (-d_b) d_a = cross2 d_a d_b := by
              simp only [cross2_eq, PiLp.neg_apply]; ring
            rw [this]; exact mul_pos hpos_n hcv
          exact hnot_opp (mem_openWedge_of_cross2_out hb ha hab.symm hda_pos (fun h ↦ by linarith))
      · exact hnot_opp (mem_openWedge_of_cross2_in hb ha hab.symm
          (by linarith [cross2_symm d_b (z - v)]) (fun h ↦ by linarith))
    refine mem_openWedge_of_cross2_in ha hb hab ?_ (fun _ ↦ ?_)
    · rw [add_sub_cancel_left]; exact hsign_a.mp h1
    · rw [add_sub_cancel_left]; exact hsign_b.mp h2

/-- Near any non-leaf vertex `v` on a non-shaved chain `k`, every point `z` of edge `k` within
`< G.d_vert / 2` of `T.pos v` EITHER lies in `OpenWedge (T.pos v) d_a d_b` for the dart `dk` of `k`
entering `v`, OR lies in the tiny `e₁`-overshoot slab of a leg `p ∈ B` at a shaved corner of `k`. -/
theorem shavedPoly_nonshaved_edge_local {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {k : Fin m} (hnot_sh : ¬ IsShavedChain CT B k)
    {v : V} (hv_nl : ¬ IsLeafVertex T v)
    {rk : ℕ} (hrk : rk ∈ Finset.Icc 1 (CT.chainLen k))
    (hvk : v ∈ s((CT.chainDart k rk).1.1, (CT.chainDart k rk).1.2))
    {z : EuclideanSpace ℝ (Fin 2)} (hzk : z ∈ (shavedPoly CT SP).edgeSet ℝ k)
    (hz_close : ‖z - T.pos v‖ < G.d_vert / 2) :
    (∃ dk : TreeDart T, dk.1.2 = v ∧
      (dk = CT.dart k ∨ dk = CT.dart (finRotate m k) ∨
        ∃ r₀, 1 ≤ r₀ ∧ r₀ < CT.chainLen k ∧ dk = CT.chainDart k r₀) ∧
      z ∈ OpenWedge (T.pos v) (unitDir (T.pos v) (T.pos dk.1.1))
        (unitDir (T.pos v) (T.pos (ccwNext T v dk.1.1)))) ∨
    (∃ p ∈ B,
      T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
      |inner ℝ (z - T.pos v) (-rot90 (unitDir (T.pos p.1) (T.pos p.2)))| ≤ SP.e₁ ∧
      ((v = CT.vert k ∧ IsShavedChainFor CT p ((finRotate m).symm k) ∧
        inner ℝ (z - T.pos v) (unitDir (T.pos p.1) (T.pos p.2)) < 0) ∨
       (v = CT.vert (finRotate m k) ∧ IsShavedChainFor CT p (finRotate m k) ∧
        0 < inner ℝ (z - T.pos v) (unitDir (T.pos p.1) (T.pos p.2))))) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  set ak := T.pos (CT.vert k)
  set bk := T.pos (CT.vert (finRotate m k))
  set uk := CT.chainDir k
  set nk := CT.rightNormal k
  set Lk := ‖bk - ak‖
  have huk_n : ‖uk‖ = 1 := CT.norm_chainDir hnc k
  have hv_on : T.pos v ∈ CT.chainSeg k := by
    rw [CT.chainSeg_eq_biUnion hnc k]
    refine Set.mem_iUnion₂.mpr ⟨rk, hrk, ?_⟩
    rcases Sym2.mem_iff.mp hvk with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have hzv_n : SP.P.η ≤ inner ℝ (z - T.pos v) nk :=
    shavedPoly_nonshaved_height_ge_eta CT hmin hs SP hnot_sh hv_nl hv_on hzk hz_close
  have hzv_n_pos : 0 < inner ℝ (z - T.pos v) nk := lt_of_lt_of_le SP.P.hη_pos hzv_n
  have hcorner_dirs : ∀ i : Fin m, ¬ IsLeafVertex T (CT.vert i) →
      unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1) ≠ CT.chainDir i := fun i hnl hEq ↦ by
    have hcr := corner_cross2_ne_zero CT (G := G) hnl; rw [hEq, cross2_self] at hcr; exact hcr rfl
  by_cases hv_s : v = CT.vert k
  · subst hv_s
    set d_in := unitDir ak (T.pos (CT.dart k).1.1)
    have hdin_n : ‖d_in‖ = 1 := norm_unitDir (fun h ↦ (CT.dart k).2.ne' (hnc_raw.2.1 h))
    have hdir_ne : d_in ≠ uk := hcorner_dirs k hv_nl
    have hcr_out : 0 < cross2 (z - ak) uk := by
      have : cross2 (z - ak) uk = inner ℝ (z - ak) nk := by
        rw [show nk = -rot90 uk from rfl, inner_neg_right, inner_rot90_right, neg_neg]
      rw [this]; exact hzv_n_pos
    have hccw_dir : unitDir ak (T.pos (ccwNext T (CT.vert k) (CT.dart k).1.1)) = uk := by
      dsimp only [ak, uk, CornerTour.chainDir_eq]; rw [nextDart_dst]; rfl
    by_cases hcr_in_pos : 0 < cross2 d_in (z - ak) ∨ cross2 d_in uk ≤ 0
    · left; refine ⟨CT.dart k, rfl, Or.inl rfl, ?_⟩; rw [hccw_dir]
      exact mem_openWedge_of_cross2_out hdin_n huk_n hdir_ne hcr_out
        (fun hcv ↦ hcr_in_pos.resolve_right (not_le.mpr hcv))
    · push Not at hcr_in_pos; obtain ⟨hcr_z_le, hcv⟩ := hcr_in_pos
      have hcr1 : 0 < cross2 d_in (shavedPoly CT SP (finRotate m k) - ak) := by
        have hsplit : shavedPoly CT SP (finRotate m k) - ak =
            Lk • uk + (shavedPoly CT SP (finRotate m k) - bk) := by
          have hba : bk - ak = Lk • uk := by
            rw [sub_eq_norm_smul_unitDir, (CT.chain_endpoints_dir hnc k).2]
          rw [← hba]; abel
        rw [hsplit, ← inner_rot90_left, inner_add_right, real_inner_smul_right,
          inner_rot90_left, inner_rot90_left]
        have hL_ge : G.d_vert ≤ Lk := G.hvert (CT.vert (finRotate m k)) (CT.vert k)
          (fun h ↦ (CT.chain_endpoints_dir hnc k).1 (congrArg T.pos h.symm))
        have hcr_ge : G.s_sin ≤ cross2 d_in uk := by
          have := G.hsin k hv_nl; rwa [abs_of_pos hcv] at this
        have herr : |cross2 d_in (shavedPoly CT SP (finRotate m k) - bk)| < 2 * SP.P.δ := by
          calc |cross2 d_in _| ≤ ‖d_in‖ * ‖shavedPoly CT SP (finRotate m k) - bk‖ :=
                cross2_le_norm_mul_norm _ _
            _ < 1 * (2 * SP.P.δ) := by
                rw [hdin_n]; linarith [shavedPoly_vert_dist_lt_two_delta CT SP (finRotate m k)]
            _ = 2 * SP.P.δ := one_mul _
        linarith [mul_le_mul hL_ge hcr_ge G.hs_sin.le (norm_nonneg _), (abs_lt.mp herr).1,
          SP.P.hδ_sin, SP.P.hδ_pos]
      have hsh_in : IsShavedChain CT B ((finRotate m).symm k) := by
        by_contra hnot_in
        have hnotB : ∀ p ∈ B, CT.vert k ≠ p.2 := not_legLeaf_of_not_shaved_in CT hnc spec hnot_in
        have hcr0 : cross2 d_in (shavedPoly CT SP k - ak) = SP.P.ε := by
          rw [shavedPoly_of_unshaved CT SP hnotB hnot_sh hnot_in,
            offsetPoly_of_not_isLeaf CT SP.P hv_nl, add_sub_cancel_left]
          exact cross2_in_miterVec hdin_n huk_n hdir_ne SP.P.ε
        rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
        rcases hzk with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
        have hcomb : s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) - ak =
            s₀ • (shavedPoly CT SP k - ak) + t₀ • (shavedPoly CT SP (finRotate m k) - ak) := by
          calc _ = s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) -
                  (s₀ + t₀) • ak := by rw [hst₀, one_smul]
            _ = _ := by module
        rw [hcomb, ← inner_rot90_left, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, inner_rot90_left, inner_rot90_left, hcr0] at hcr_z_le
        rcases eq_or_lt_of_le hs₀ with rfl | hs_pos
        · rw [show t₀ = 1 by linarith] at hcr_z_le; linarith
        · nlinarith [SP.P.hε_pos]
      obtain ⟨p, hp, hsh_p⟩ := hsh_in
      set u_p := unitDir (T.pos p.1) (T.pos p.2)
      set n_p := -rot90 u_p
      have hd_in_eq : d_in = -u_p := by
        have h1 := CT.chainDart_unitDir ((finRotate m).symm k) (CT.chainLen_pos _) le_rfl
        rw [CornerTour.chainDart_eq, CT.chain_end, Equiv.apply_symm_apply] at h1
        rw [show d_in = unitDir (T.pos (CT.dart k).1.2) (T.pos (CT.dart k).1.1) from rfl,
          unitDir_symm, h1, hsh_p.2]
      have hh_eq : inner ℝ (z - ak) n_p = cross2 d_in (z - ak) := by
        rw [← show rot90 d_in = n_p by rw [hd_in_eq, rot90_neg], real_inner_comm, inner_rot90_left]
      have hcr0 : cross2 d_in (shavedPoly CT SP k - ak) = -SP.e₁ := by
        rw [shavedPoly_of_shaved_in CT SP hv_nl ⟨p, hp, hsh_p⟩, add_sub_cancel_left]
        exact cross2_in_miterVec2 (corner_cross2_ne_zero CT (G := G) hv_nl) (-SP.e₁) SP.P.ε
      have hh_ge : -SP.e₁ ≤ inner ℝ (z - ak) n_p := by
        rw [hh_eq]; rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
        rcases hzk with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
        have hcomb : s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) - ak =
            s₀ • (shavedPoly CT SP k - ak) + t₀ • (shavedPoly CT SP (finRotate m k) - ak) := by
          calc _ = s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) -
                  (s₀ + t₀) • ak := by rw [hst₀, one_smul]
            _ = _ := by module
        rw [hcomb, ← inner_rot90_left, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, inner_rot90_left, inner_rot90_left, hcr0]
        nlinarith [SP.he₁_pos]
      have hhv_abs : |inner ℝ (z - ak) n_p| ≤ SP.e₁ := abs_le.mpr ⟨hh_ge, by linarith⟩
      have hs_neg : inner ℝ (z - ak) u_p < 0 := by
        have hup_n : ‖u_p‖ = 1 := by
          have := CT.norm_chainDir hnc ((finRotate m).symm k); rwa [hsh_p.2] at this
        have hnp_n : ‖n_p‖ = 1 := by
          rw [show n_p = -rot90 u_p from rfl, norm_neg, norm_rot90, hup_n]
        have hdecomp : z - ak = inner ℝ (z - ak) u_p • u_p + inner ℝ (z - ak) n_p • n_p := by
          have hu2 : u_p 0 ^ 2 + u_p 1 ^ 2 = 1 := by
            have h := EuclideanSpace.norm_sq_eq u_p; rw [hup_n, one_pow, Fin.sum_univ_two] at h
            simpa only [Real.norm_eq_abs, sq_abs] using h.symm
          have hn0 : n_p 0 = u_p 1 := by
            change (-rot90 u_p) 0 = u_p 1; rw [PiLp.neg_apply, rot90_zero, neg_neg]
          have hn1 : n_p 1 = -u_p 0 := by
            change (-rot90 u_p) 1 = -u_p 0; rw [PiLp.neg_apply, rot90_one]
          apply pt_ext
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
              hn0, hn1]
            linear_combination -(z - ak) 0 * hu2
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
              hn0, hn1]
            linear_combination -(z - ak) 1 * hu2
        have hexp : inner ℝ (z - ak) nk =
            inner ℝ (z - ak) u_p * cross2 u_p uk + inner ℝ (z - ak) n_p * cross2 n_p uk := by
          have h1 : inner ℝ (z - ak) nk = cross2 (z - ak) uk := by
            rw [show nk = -rot90 uk from rfl, inner_neg_right, inner_rot90_right, neg_neg]
          rw [h1]; conv_lhs => rw [hdecomp]
          simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hcu_neg : cross2 u_p uk < 0 := by
          have : cross2 (-u_p) uk = -cross2 u_p uk := by simp only [cross2_eq, PiLp.neg_apply]; ring
          rw [hd_in_eq] at hcv; linarith
        have hterm2 : |inner ℝ (z - ak) n_p * cross2 n_p uk| ≤ SP.e₁ := by
          rw [abs_mul]
          have hc_le : |cross2 n_p uk| ≤ 1 := by
            calc |cross2 n_p uk| ≤ ‖n_p‖ * ‖uk‖ := cross2_le_norm_mul_norm _ _
              _ = 1 := by rw [hnp_n, huk_n, mul_one]
          linarith [mul_le_mul hhv_abs hc_le (abs_nonneg _) SP.he₁_pos.le]
        have he1_lt_η : SP.e₁ < SP.P.η := by
          have h1 := SP.hη_leg_eta_sin p hp
          have h2 : SP.P.η * G.s_sin ≤ SP.P.η * 1 :=
            mul_le_mul_of_nonneg_left G.hs_sin_le SP.P.hη_pos.le
          linarith [SP.hη_leg_pos p hp, SP.he₁_pos]
        have hprod_pos : 0 < inner ℝ (z - ak) u_p * cross2 u_p uk := by
          linarith [(abs_le.mp hterm2).2]
        by_contra hge; push Not at hge
        linarith [mul_nonpos_of_nonneg_of_nonpos hge hcu_neg.le]
      have hv_leg : ak ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
        have hmem : T.pos (CT.vert (finRotate m ((finRotate m).symm k))) ∈
            CT.chainSeg ((finRotate m).symm k) := right_mem_segment ℝ _ _
        rw [Equiv.apply_symm_apply] at hmem; exact hsh_p.1 hmem
      exact Or.inr ⟨p, hp, hv_leg, hhv_abs, Or.inl ⟨rfl, hsh_p, hs_neg⟩⟩
  · by_cases hv_e : v = CT.vert (finRotate m k)
    · set k' := finRotate m k
      subst hv_e
      have hdin_k' : unitDir bk (T.pos (CT.dart k').1.1) = -uk := by
        have h1 := CT.chainDart_unitDir k (CT.chainLen_pos k) le_rfl
        rw [CornerTour.chainDart_eq, CT.chain_end k] at h1
        dsimp only [bk, uk, k']; rw [← h1, unitDir_symm]; rfl
      have hdin_n : ‖unitDir bk (T.pos (CT.dart k').1.1)‖ = 1 := by
        rw [hdin_k', norm_neg]; exact huk_n
      have hdir_ne : unitDir bk (T.pos (CT.dart k').1.1) ≠ CT.chainDir k' := hcorner_dirs k' hv_nl
      have hcr_in : 0 < cross2 (unitDir bk (T.pos (CT.dart k').1.1)) (z - bk) := by
        rw [hdin_k', ← inner_rot90_left, rot90_neg, real_inner_comm]; exact hzv_n_pos
      have hccw_dir : unitDir bk (T.pos (ccwNext T (CT.vert k') (CT.dart k').1.1)) =
          CT.chainDir k' := by dsimp only [bk, CornerTour.chainDir_eq]; rw [nextDart_dst]; rfl
      by_cases hcr_out_pos : 0 < cross2 (z - bk) (CT.chainDir k') ∨
          cross2 (unitDir bk (T.pos (CT.dart k').1.1)) (CT.chainDir k') ≤ 0
      · left; refine ⟨CT.dart k', rfl, Or.inr (Or.inl rfl), ?_⟩; rw [hccw_dir]
        exact mem_openWedge_of_cross2_in hdin_n (CT.norm_chainDir hnc k') hdir_ne hcr_in
          (fun hcv ↦ hcr_out_pos.resolve_right (not_le.mpr hcv))
      · push Not at hcr_out_pos; obtain ⟨hcr_z_le, hcv⟩ := hcr_out_pos
        have hcr0 : 0 < cross2 (shavedPoly CT SP k - bk) (CT.chainDir k') := by
          have hsplit : shavedPoly CT SP k - bk = Lk • (-uk) + (shavedPoly CT SP k - ak) := by
            have hba : bk - ak = Lk • uk := by
              rw [sub_eq_norm_smul_unitDir, (CT.chain_endpoints_dir hnc k).2]
            rw [smul_neg, ← hba]; abel
          have hlin2 : cross2 (Lk • (-uk) + (shavedPoly CT SP k - ak)) (CT.chainDir k') =
              Lk * cross2 (-uk) (CT.chainDir k') +
              cross2 (shavedPoly CT SP k - ak) (CT.chainDir k') := by
            simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hsplit, hlin2, ← hdin_k']
          have hL_ge : G.d_vert ≤ Lk := G.hvert (CT.vert k') (CT.vert k)
            (fun h ↦ (CT.chain_endpoints_dir hnc k).1 (congrArg T.pos h.symm))
          have hcr_ge : G.s_sin ≤
            cross2 (unitDir bk (T.pos (CT.dart k').1.1)) (CT.chainDir k') := by
            have := G.hsin k' hv_nl; rwa [abs_of_pos hcv] at this
          have herr : |cross2 (shavedPoly CT SP k - ak) (CT.chainDir k')| < 2 * SP.P.δ := by
            calc |cross2 _ _| ≤ ‖shavedPoly CT SP k - ak‖ * ‖CT.chainDir k'‖ :=
                  cross2_le_norm_mul_norm _ _
              _ < (2 * SP.P.δ) * 1 := by
                  rw [CT.norm_chainDir hnc k']; linarith [shavedPoly_vert_dist_lt_two_delta CT SP k]
              _ = 2 * SP.P.δ := mul_one _
          linarith [mul_le_mul hL_ge hcr_ge G.hs_sin.le (norm_nonneg _), (abs_lt.mp herr).1,
            SP.P.hδ_sin, SP.P.hδ_pos]
        have hsh_out : IsShavedChain CT B k' := by
          by_contra hnot_out
          have hnot_in' : ¬ IsShavedChain CT B ((finRotate m).symm k') := by
            rwa [Equiv.symm_apply_apply]
          have hnotB : ∀ p ∈ B, CT.vert k' ≠ p.2 :=
            not_legLeaf_of_not_shaved_in CT hnc spec hnot_in'
          have hcr1 : cross2 (shavedPoly CT SP k' - bk) (CT.chainDir k') = SP.P.ε := by
            rw [shavedPoly_of_unshaved CT SP hnotB hnot_out hnot_in',
              offsetPoly_of_not_isLeaf CT SP.P hv_nl, add_sub_cancel_left]
            exact cross2_miterVec_out hdin_n (CT.norm_chainDir hnc k') hdir_ne SP.P.ε
          rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
          rcases hzk with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
          have hcomb : s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP k' - bk =
              s₀ • (shavedPoly CT SP k - bk) + t₀ • (shavedPoly CT SP k' - bk) := by
            calc _ = s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP k' - (s₀ + t₀) • bk := by
                    rw [hst₀, one_smul]
              _ = _ := by module
          have hlin : cross2 (s₀ • (shavedPoly CT SP k - bk) + t₀ • (shavedPoly CT SP k' - bk))
              (CT.chainDir k') =
              s₀ * cross2 (shavedPoly CT SP k - bk) (CT.chainDir k') +
              t₀ * cross2 (shavedPoly CT SP k' - bk) (CT.chainDir k') := by
            simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hcomb, hlin, hcr1] at hcr_z_le
          rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
          · rw [show s₀ = 1 by linarith] at hcr_z_le; linarith
          · nlinarith [SP.P.hε_pos]
        obtain ⟨p, hp, hsh_p⟩ := hsh_out
        set u_p := unitDir (T.pos p.1) (T.pos p.2)
        set n_p := -rot90 u_p
        have hh_eq : inner ℝ (z - bk) n_p = cross2 (z - bk) (CT.chainDir k') := by
          rw [show n_p = -rot90 (unitDir (T.pos p.1) (T.pos p.2)) from rfl, ← hsh_p.2]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
            star_trivial, PiLp.neg_apply, rot90_zero, rot90_one, cross2_eq]
          ring
        have hcr1 : cross2 (shavedPoly CT SP k' - bk) (CT.chainDir k') = -SP.e₁ := by
          rw [shavedPoly_of_shaved_out CT SP ⟨p, hp, hsh_p⟩, add_sub_cancel_left]
          exact cross2_miterVec2_out (corner_cross2_ne_zero CT (G := G) hv_nl) SP.P.ε (-SP.e₁)
        have hh_ge : -SP.e₁ ≤ inner ℝ (z - bk) n_p := by
          rw [hh_eq]; rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
          rcases hzk with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
          have hcomb : s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP k' - bk =
              s₀ • (shavedPoly CT SP k - bk) + t₀ • (shavedPoly CT SP k' - bk) := by
            calc _ = s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP k' - (s₀ + t₀) • bk := by
                    rw [hst₀, one_smul]
              _ = _ := by module
          have hlin : cross2 (s₀ • (shavedPoly CT SP k - bk) + t₀ • (shavedPoly CT SP k' - bk))
              (CT.chainDir k') =
              s₀ * cross2 (shavedPoly CT SP k - bk) (CT.chainDir k') +
              t₀ * cross2 (shavedPoly CT SP k' - bk) (CT.chainDir k') := by
            simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hcomb, hlin, hcr1]; nlinarith [SP.he₁_pos]
        have hhv_abs : |inner ℝ (z - bk) n_p| ≤ SP.e₁ := abs_le.mpr ⟨hh_ge, by linarith⟩
        have hs_pos : 0 < inner ℝ (z - bk) u_p := by
          have hup_n : ‖u_p‖ = 1 := by
            have := CT.norm_chainDir hnc k'; rwa [hsh_p.2] at this
          have hnp_n : ‖n_p‖ = 1 := by
            rw [show n_p = -rot90 u_p from rfl, norm_neg, norm_rot90, hup_n]
          have hdecomp : z - bk = inner ℝ (z - bk) u_p • u_p + inner ℝ (z - bk) n_p • n_p := by
            have hu2 : u_p 0 ^ 2 + u_p 1 ^ 2 = 1 := by
              have h := EuclideanSpace.norm_sq_eq u_p; rw [hup_n, one_pow, Fin.sum_univ_two] at h
              simpa only [Real.norm_eq_abs, sq_abs] using h.symm
            have hn0 : n_p 0 = u_p 1 := by
              change (-rot90 u_p) 0 = u_p 1; rw [PiLp.neg_apply, rot90_zero, neg_neg]
            have hn1 : n_p 1 = -u_p 0 := by
              change (-rot90 u_p) 1 = -u_p 0; rw [PiLp.neg_apply, rot90_one]
            apply pt_ext
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
                hn0, hn1]
              linear_combination -(z - bk) 0 * hu2
            · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
                hn0, hn1]
              linear_combination -(z - bk) 1 * hu2
          have hexp : inner ℝ (z - bk) nk =
              inner ℝ (z - bk) u_p * cross2 (-uk) u_p +
                inner ℝ (z - bk) n_p * cross2 (-uk) n_p := by
            have h1 : inner ℝ (z - bk) nk = cross2 (-uk) (z - bk) := by
              rw [← inner_rot90_left, rot90_neg, real_inner_comm]; rfl
            rw [h1]; conv_lhs => rw [hdecomp]
            simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hcu_pos : 0 < cross2 (-uk) u_p := by
            change 0 < cross2 (-uk) (unitDir (T.pos p.1) (T.pos p.2))
            rw [← hdin_k', ← hsh_p.2]; exact hcv
          have hterm2 : |inner ℝ (z - bk) n_p * cross2 (-uk) n_p| ≤ SP.e₁ := by
            rw [abs_mul]
            have hc_le : |cross2 (-uk) n_p| ≤ 1 := by
              calc |cross2 (-uk) n_p| ≤ ‖-uk‖ * ‖n_p‖ := cross2_le_norm_mul_norm _ _
                _ = 1 := by rw [norm_neg, huk_n, hnp_n, mul_one]
            linarith [mul_le_mul hhv_abs hc_le (abs_nonneg _) SP.he₁_pos.le]
          have he1_lt_η : SP.e₁ < SP.P.η := by
            have h1 := SP.hη_leg_eta_sin p hp
            have h2 : SP.P.η * G.s_sin ≤ SP.P.η * 1 :=
              mul_le_mul_of_nonneg_left G.hs_sin_le SP.P.hη_pos.le
            linarith [SP.hη_leg_pos p hp, SP.he₁_pos]
          have hprod_pos : 0 < inner ℝ (z - bk) u_p * cross2 (-uk) u_p := by
            linarith [(abs_le.mp hterm2).2]
          by_contra hle; push Not at hle
          linarith [mul_nonpos_of_nonpos_of_nonneg hle hcu_pos.le]
        exact Or.inr ⟨p, hp, hsh_p.1 (left_mem_segment ℝ _ _), hhv_abs, Or.inr ⟨rfl, hsh_p, hs_pos⟩⟩
    · left
      have hrk' := Finset.mem_Icc.mp hrk
      have ⟨r₀, hr₀_lo, hr₀_hi, hv_r₀⟩ :
          ∃ r₀ : ℕ, 1 ≤ r₀ ∧ r₀ < CT.chainLen k ∧ (CT.chainDart k r₀).1.2 = v := by
        rcases Sym2.mem_iff.mp hvk with h1 | h1
        · rcases eq_or_lt_of_le hrk'.1 with rfl | hgt
          · exfalso; apply hv_s; change v = (CT.dart k).1.2
            rw [h1, CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]
          · refine ⟨rk - 1, by omega, by omega, ?_⟩
            have hstep : (CT.chainDart k rk).1.1 = (CT.chainDart k (rk - 1)).1.2 := by
              rw [CornerTour.chainDart_eq, show rk = (rk - 1) + 1 by omega,
                Function.iterate_succ_apply', nextDart_src]; rfl
            rw [← hstep, ← h1]
        · rcases eq_or_lt_of_le hrk'.2 with hEq | hlt
          · exfalso; apply hv_e; rw [h1, hEq, CornerTour.chainDart_eq, CT.chain_end k]; rfl
          · exact ⟨rk, hrk'.1, hlt, h1.symm⟩
      set dv := CT.chainDart k r₀
      have hstr := CT.chain_mid_straight k r₀ hr₀_lo hr₀_hi
      refine ⟨dv, hv_r₀, Or.inr (Or.inr ⟨r₀, hr₀_lo, hr₀_hi, rfl⟩), ?_⟩
      have hdin_v : unitDir (T.pos v) (T.pos dv.1.1) = -uk := by
        rw [← hv_r₀, unitDir_symm, CT.chainDart_unitDir k hr₀_lo hr₀_hi.le]
      have hdout_v : unitDir (T.pos v) (T.pos (ccwNext T v dv.1.1)) = uk := by
        have hstr' : IsStraightCorner T dv := hstr
        rw [isStraightCorner_iff, nextDart_dst, hv_r₀] at hstr'
        rw [hstr', hdin_v, neg_neg]
      have hcr_in : 0 < cross2 (unitDir (T.pos v) (T.pos dv.1.1)) (z - T.pos v) := by
        rw [hdin_v, ← inner_rot90_left, rot90_neg, real_inner_comm]; exact hzv_n_pos
      have hcr_0 : cross2 (unitDir (T.pos v) (T.pos dv.1.1))
          (unitDir (T.pos v) (T.pos (ccwNext T v dv.1.1))) = 0 := by
        rw [hdin_v, hdout_v, cross2_eq]; simp only [PiLp.neg_apply]; ring
      have hne_dir : unitDir (T.pos v) (T.pos dv.1.1) ≠
          unitDir (T.pos v) (T.pos (ccwNext T v dv.1.1)) := by
        rw [hdin_v, hdout_v]; intro h
        have h0 : uk = 0 := by
          have h2 : (2 : ℝ) • uk = 0 := by
            rw [two_smul]
            conv_lhs => lhs; rw [← neg_neg uk, h]
            exact neg_add_cancel uk
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        rw [h0, norm_zero] at huk_n; norm_num at huk_n
      exact mem_openWedge_of_cross2_in (by rw [hdin_v, norm_neg]; exact huk_n)
        (by rw [hdout_v]; exact huk_n) hne_dir hcr_in (fun h ↦ by linarith)

/-- Helper: two consecutive edges of `shavedPoly CT SP` meeting at a non-leaf vertex `v` intersect
only at their shared miter vertex. -/
theorem shavedPoly_consec_nonleaf_inter {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {hnc : T.IsNoncrossing}
    {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {a_idx b_idx : Fin m}
    (hba : b_idx = finRotate m a_idx) {v : V} (hv_nl : ¬ IsLeafVertex T v)
    (hvb : CT.vert b_idx = v) {z : EuclideanSpace ℝ (Fin 2)}
    (hza : z ∈ (shavedPoly CT SP).edgeSet ℝ a_idx)
    (hzb : z ∈ (shavedPoly CT SP).edgeSet ℝ b_idx) :
    z = shavedPoly CT SP b_idx := by
  set p := shavedPoly CT SP b_idx
  set pa := shavedPoly CT SP a_idx
  set pc := shavedPoly CT SP (finRotate m b_idx)
  have hza' : z ∈ segment ℝ p pa := by
    rw [Polygon.edgeSet, affineSegment_eq_segment, ← hba, segment_symm] at hza; exact hza
  have hzb' : z ∈ segment ℝ p pc := by
    rw [Polygon.edgeSet, affineSegment_eq_segment] at hzb; exact hzb
  set d_in := unitDir (T.pos v) (T.pos (CT.dart b_idx).1.1)
  set d_out := CT.chainDir b_idx
  have hdin_eq : d_in = -CT.chainDir a_idx := by
    have h1 := CT.chainDart_unitDir a_idx (CT.chainLen_pos a_idx) le_rfl
    rw [CornerTour.chainDart_eq, CT.chain_end a_idx, ← hba] at h1
    change unitDir (T.pos v) (T.pos (CT.dart b_idx).1.1) = -CT.chainDir a_idx
    rw [← hvb, show CT.vert b_idx = (CT.dart b_idx).1.2 from rfl, unitDir_symm, h1]
  set La := ‖T.pos (CT.vert a_idx) - T.pos v‖
  set Lc := ‖T.pos (CT.vert (finRotate m b_idx)) - T.pos v‖
  have hLa_ge : G.d_vert ≤ La := G.hvert (CT.vert a_idx) v
    (fun h ↦ (CT.chain_endpoints_dir hnc a_idx).1 (by rw [← hba, hvb, ← h]))
  have hLc_ge : G.d_vert ≤ Lc := G.hvert (CT.vert (finRotate m b_idx)) v
    (fun h ↦ (CT.chain_endpoints_dir hnc b_idx).1 (by rw [hvb, ← h]))
  have hdisp_a : T.pos (CT.vert a_idx) - T.pos v = La • d_in := by
    have h1 := sub_eq_norm_smul_unitDir (T.pos (CT.vert a_idx)) (T.pos v)
    have hdir : unitDir (T.pos (CT.vert a_idx)) (T.pos v) = CT.chainDir a_idx := by
      rw [← hvb, hba]; exact (CT.chain_endpoints_dir hnc a_idx).2
    rw [hdir] at h1
    have h2 : T.pos (CT.vert a_idx) - T.pos v = -(T.pos v - T.pos (CT.vert a_idx)) := by abel
    rw [h2, h1, hdin_eq, smul_neg, norm_sub_rev]
  have hdisp_c : T.pos (CT.vert (finRotate m b_idx)) - T.pos v = Lc • d_out := by
    have h1 := sub_eq_norm_smul_unitDir (T.pos (CT.vert b_idx))
      (T.pos (CT.vert (finRotate m b_idx)))
    rw [(CT.chain_endpoints_dir hnc b_idx).2, hvb] at h1; exact h1
  set err_a := (pa - T.pos (CT.vert a_idx)) - (p - T.pos v)
  set err_c := (pc - T.pos (CT.vert (finRotate m b_idx))) - (p - T.pos v)
  have herr_a : ‖err_a‖ < 4 * SP.P.δ := by
    have h1 := shavedPoly_vert_dist_lt_two_delta CT SP a_idx
    have h2 : ‖p - T.pos v‖ < 2 * SP.P.δ := hvb ▸ shavedPoly_vert_dist_lt_two_delta CT SP b_idx
    linarith [norm_sub_le (pa - T.pos (CT.vert a_idx)) (p - T.pos v)]
  have herr_c : ‖err_c‖ < 4 * SP.P.δ := by
    have h1 := shavedPoly_vert_dist_lt_two_delta CT SP (finRotate m b_idx)
    have h2 : ‖p - T.pos v‖ < 2 * SP.P.δ := hvb ▸ shavedPoly_vert_dist_lt_two_delta CT SP b_idx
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
      have := G.hsin b_idx (hvb.symm ▸ hv_nl); simpa only [d_in, d_out, hvb] using this
    exact mul_le_mul_of_nonneg_left hsin_b (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have herr_bound : |La * cross2 d_in err_c + Lc * cross2 err_a d_out + cross2 err_a err_c| <
      La * Lc * G.s_sin := by
    have h1 : |La * cross2 d_in err_c| ≤ La * (4 * SP.P.δ) := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      calc La * |cross2 d_in err_c| ≤ La * (‖d_in‖ * ‖err_c‖) :=
              mul_le_mul_of_nonneg_left (cross2_le_norm_mul_norm _ _) (norm_nonneg _)
        _ ≤ La * (1 * (4 * SP.P.δ)) := by
              rw [hdin_n]; nlinarith [norm_nonneg (T.pos (CT.vert a_idx) - T.pos v)]
        _ = La * (4 * SP.P.δ) := by ring
    have h2 : |Lc * cross2 err_a d_out| ≤ Lc * (4 * SP.P.δ) := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      calc Lc * |cross2 err_a d_out| ≤ Lc * (‖err_a‖ * ‖d_out‖) :=
              mul_le_mul_of_nonneg_left (cross2_le_norm_mul_norm _ _) (norm_nonneg _)
        _ ≤ Lc * ((4 * SP.P.δ) * 1) := by
              rw [hdout_n]; nlinarith [norm_nonneg (T.pos (CT.vert (finRotate m b_idx)) - T.pos v)]
        _ = Lc * (4 * SP.P.δ) := by ring
    have h3 : |cross2 err_a err_c| < (4 * SP.P.δ) * (4 * SP.P.δ) := by
      calc |cross2 err_a err_c| ≤ ‖err_a‖ * ‖err_c‖ := cross2_le_norm_mul_norm _ _
        _ < (4 * SP.P.δ) * (4 * SP.P.δ) :=
            mul_lt_mul'' herr_a herr_c (norm_nonneg _) (norm_nonneg _)
    have htri : |La * cross2 d_in err_c + Lc * cross2 err_a d_out + cross2 err_a err_c| <
        (La + Lc) * (4 * SP.P.δ) + (4 * SP.P.δ) * (4 * SP.P.δ) := by
      have ht1 := abs_add_le (La * cross2 d_in err_c + Lc * cross2 err_a d_out) (cross2 err_a err_c)
      have ht2 := abs_add_le (La * cross2 d_in err_c) (Lc * cross2 err_a d_out)
      linarith
    have ha_term : La * (4 * SP.P.δ) ≤ La * Lc * G.s_sin / 4 := by
      have : 4 * SP.P.δ ≤ Lc * G.s_sin / 4 := by nlinarith [SP.P.hδ_sin, hLc_ge, G.hs_sin]
      nlinarith [norm_nonneg (T.pos (CT.vert a_idx) - T.pos v)]
    have hc_term : Lc * (4 * SP.P.δ) ≤ La * Lc * G.s_sin / 4 := by
      have : 4 * SP.P.δ ≤ La * G.s_sin / 4 := by nlinarith [SP.P.hδ_sin, hLa_ge, G.hs_sin]
      nlinarith [norm_nonneg (T.pos (CT.vert (finRotate m b_idx)) - T.pos v)]
    have hsq_term : (4 * SP.P.δ) * (4 * SP.P.δ) ≤ La * Lc * G.s_sin / 4 := by
      have h1' : 4 * SP.P.δ ≤ G.d_vert * G.s_sin / 4 := by linarith [SP.P.hδ_sin]
      have h2' : G.d_vert * G.s_sin / 4 ≤ La / 4 := by nlinarith [hLa_ge, G.hs_sin_le, G.hd_vert]
      have h3' : G.d_vert * G.s_sin / 4 ≤ Lc * G.s_sin / 4 := by nlinarith [hLc_ge, G.hs_sin]
      nlinarith [SP.P.hδ_pos, G.hd_vert, G.hs_sin]
    have hprod_pos : 0 < La * Lc * G.s_sin :=
      mul_pos (mul_pos (lt_of_lt_of_le G.hd_vert hLa_ge) (lt_of_lt_of_le G.hd_vert hLc_ge)) G.hs_sin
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

/-- Helper: two consecutive edges of `shavedPoly CT SP` meeting at a leaf vertex `CT.vert b_idx`
intersect only at `shavedPoly CT SP b_idx`. -/
theorem shavedPoly_consec_leaf_inter {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {a_idx b_idx : Fin m}
    (hba : b_idx = finRotate m a_idx) (hleaf : IsLeafVertex T (CT.vert b_idx))
    {z : EuclideanSpace ℝ (Fin 2)}
    (hza : z ∈ (shavedPoly CT SP).edgeSet ℝ a_idx)
    (hzb : z ∈ (shavedPoly CT SP).edgeSet ℝ b_idx) :
    z = shavedPoly CT SP b_idx := by
  classical
  set p := shavedPoly CT SP b_idx
  set pa := shavedPoly CT SP a_idx
  set pc := shavedPoly CT SP (finRotate m b_idx)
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
    change -rot90 (CT.chainDir a_idx) = -(-rot90 u); rw [hua, rot90_neg]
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
  set La := ‖v - T.pos (CT.vert a_idx)‖
  set Lb := ‖T.pos (CT.vert (finRotate m b_idx)) - v‖
  have hLa_ge : G.d_vert ≤ La := G.hvert (CT.vert b_idx) (CT.vert a_idx)
    (fun h ↦ (CT.chain_endpoints_dir hnc a_idx).1 (by rw [← hba, ← h]))
  have hLb_ge : G.d_vert ≤ Lb := G.hvert (CT.vert (finRotate m b_idx)) (CT.vert b_idx)
    (fun h ↦ (CT.chain_endpoints_dir hnc b_idx).1 (congrArg T.pos h.symm))
  have hδ_lt_dv : 4 * SP.P.δ < G.d_vert := by
    have : 0 ≤ Real.sqrt (2 / G.c_gap) := Real.sqrt_nonneg _
    nlinarith [SP.P.hδ_ray, SP.P.hδ_pos]
  have hva_disp : T.pos (CT.vert a_idx) - v = La • u := by
    have h1 := sub_eq_norm_smul_unitDir (T.pos (CT.vert a_idx)) v
    have hdir : unitDir (T.pos (CT.vert a_idx)) v = -u := by
      change unitDir (T.pos (CT.vert a_idx)) (T.pos (CT.vert b_idx)) = -u
      rw [← hua, hba]; exact (CT.chain_endpoints_dir hnc a_idx).2
    rw [hdir, smul_neg] at h1
    have h2 : T.pos (CT.vert a_idx) - v = -(v - T.pos (CT.vert a_idx)) := by abel
    rw [h2, h1, neg_neg]
  have hun : inner ℝ u n = 0 := by
    rw [show n = -rot90 u from rfl, inner_neg_right, inner_self_rot90, neg_zero]
  have hva_n : inner ℝ (pa - v) n =
    -inner ℝ (pa - T.pos (CT.vert a_idx)) (CT.rightNormal a_idx) := by
    have hsplit : pa - v = (pa - T.pos (CT.vert a_idx)) + La • u := by rw [← hva_disp]; abel
    rw [hsplit, inner_add_left, real_inner_smul_left, hun, mul_zero, add_zero, hna,
      inner_neg_right, neg_neg]
  have hsc_b := shavedPoly_start_coords CT hmin hs SP b_idx
  have hec_b := shavedPoly_end_coords CT hmin hs SP b_idx
  have hsc_a := shavedPoly_start_coords CT hmin hs SP a_idx
  by_cases hex : ∃ q ∈ B, CT.vert b_idx = q.2
  · obtain ⟨q, hq, hvb⟩ := hex
    have hspec := leg_leaf_chains_spec CT hnc spec hq hvb
    have hsh_a : IsShavedChain CT B a_idx := ⟨q, hq, hprev ▸ hspec.2.1⟩
    have hnot_sh_b : ¬ IsShavedChain CT B b_idx := hspec.2.2.2.2.1
    have hnl_a : ¬ IsLeafVertex T (CT.vert a_idx) :=
      not_isLeafVertex_of_isShavedChain CT hnc spec hsh_a
    have hnl_c : ¬ IsLeafVertex T (CT.vert (finRotate m b_idx)) := fun hlc ↦
      hspec.2.2.2.2.2.1 ((isLeafToLeafChain_iff CT b_idx).mpr ⟨hleaf, hlc⟩)
    have hp_c := hsc_b.1 q hq hvb
    have hca := hsc_a.2.2 hnl_a
    have hcb := hec_b.2.2 hnl_c
    have hdxa_ge : G.d_vert ≤ inner ℝ (pa - p) u := by
      have hsplit : pa - p = (pa - T.pos (CT.vert a_idx)) + La • u - (p - v) := by
        rw [← hva_disp]; abel
      rw [hsplit, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hu_n, one_pow, mul_one, hp_c.1]
      have hneg_u : inner ℝ (pa - T.pos (CT.vert a_idx)) u =
          -inner ℝ (pa - T.pos (CT.vert a_idx)) (CT.chainDir a_idx) := by
        rw [hua, inner_neg_right, neg_neg]
      rw [hneg_u]; linarith [(abs_le.mp hca.1).2, SP.P.hδ_pos]
    have hdxc_pos : 0 < inner ℝ (pc - p) u := by
      have hsplit : pc - p = (pc - v) - (p - v) := by abel
      rw [hsplit, inner_sub_left, hp_c.1]; linarith [(abs_le.mp hcb.1).1, SP.P.hδ_pos]
    have hdxc_le : inner ℝ (pc - p) u ≤ G.D_max + 2 * SP.P.δ := by
      have hsplit : pc - p = (pc - v) - (p - v) := by abel
      rw [hsplit, inner_sub_left, hp_c.1]
      linarith [(abs_le.mp hcb.1).2, G.hD (CT.vert (finRotate m b_idx)) (CT.vert b_idx),
        SP.P.hδ_pos]
    have hha : inner ℝ (pa - p) n = SP.e₁ + SP.η_leg q := by
      have : pa - p = (pa - v) - (p - v) := by abel
      rw [this, inner_sub_left, hva_n, hca.2.1 hsh_a, hp_c.2]; ring
    have hhc : inner ℝ (pc - p) n = SP.P.ε + SP.η_leg q := by
      have : pc - p = (pc - v) - (p - v) := by abel
      rw [this, inner_sub_left, hcb.2.2 hnot_sh_b, hp_c.2]; ring
    have hcr_pos : 0 < inner ℝ (pa - p) u * inner ℝ (pc - p) n -
        inner ℝ (pa - p) n * inner ℝ (pc - p) u := by
      rw [hha, hhc]
      have h1 : G.d_vert * SP.P.ε ≤ inner ℝ (pa - p) u * (SP.P.ε + SP.η_leg q) :=
        mul_le_mul hdxa_ge (by linarith [SP.hη_leg_pos q hq]) SP.P.hε_pos.le
          (by linarith [G.hd_vert])
      have h2 : (SP.e₁ + SP.η_leg q) * inner ℝ (pc - p) u ≤
          (SP.e₁ + SP.η_leg q) * (G.D_max + 2 * SP.P.δ) :=
        mul_le_mul_of_nonneg_left hdxc_le (by linarith [SP.he₁_pos, SP.hη_leg_pos q hq])
      have h3 := SP.hη_leg_ret q hq
      have hpos : 0 < SP.P.ε * G.d_vert := mul_pos SP.P.hε_pos G.hd_vert
      linarith
    have hcr_ne : cross2 (pa - p) (pc - p) ≠ 0 := by rw [hcross_onb]; linarith
    exact segment_inter_eq_left_of_cross2_ne_zero hcr_ne ⟨hza', hzb'⟩
  · have hnotB : ∀ q ∈ B, CT.vert b_idx ≠ q.2 := fun q hq hv ↦ hex ⟨q, hq, hv⟩
    have hnot_sh_a : ¬ IsShavedChain CT B a_idx := fun ⟨q, hq, hsub, _⟩ ↦ by
      have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
      have hv_in : v ∈ segment ℝ (T.pos q.1) (T.pos q.2) := by
        have hmem : T.pos (CT.vert (finRotate m a_idx)) ∈ CT.chainSeg a_idx :=
          right_mem_segment ℝ _ _
        rw [← hba] at hmem; exact hsub hmem
      obtain ⟨hq_ne, _, ⟨w₁, w₂, hw₁, hw₂, hw12⟩, hseg_sub⟩ := spec.hB_struct q hq
      have hne1 : CT.vert b_idx ≠ q.1 := fun hEq ↦ by
        obtain ⟨w, _, huniq⟩ := (isLeafVertex_iff T _).mp hleaf
        rw [hEq] at huniq; exact hw12 ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
      have hv_open : v ∈ openSegment ℝ (T.pos q.1) (T.pos q.2) := by
        rw [openSegment_eq_segment_sdiff (fun h ↦ hq_ne (hnc_raw.2.1 h))]
        exact ⟨hv_in,
          fun h ↦ h.elim (fun h ↦ hne1 (hnc_raw.2.1 h)) (fun h ↦ hnotB q hq (hnc_raw.2.1 h))⟩
      exact not_isLeafVertex_of_mem_openSegment hnc (fun h ↦ hq_ne (hnc_raw.2.1 h)) hseg_sub
        hv_open hleaf
    have hnot_sh_b : ¬ IsShavedChain CT B b_idx := fun h ↦
      not_isLeafVertex_of_isShavedChain CT hnc spec h hleaf
    have hp_eq : p = offsetPoly CT SP.P b_idx := shavedPoly_of_nonB_leaf CT SP hleaf hnotB
    have hcb := offsetPoly_chain_endpoints_coords CT hnc hmin hs SP.P b_idx
    have hca := offsetPoly_chain_endpoints_coords CT hnc hmin hs SP.P a_idx
    have hcb0 := hcb.1; simp only [hleaf, hprev, ↓reduceIte] at hcb0
    have hxp_eq : inner ℝ (p - v) u = -SP.P.δ := by rw [hp_eq]; exact hcb0.1
    have hxc_ge : Lb - SP.P.δ / 4 ≤ inner ℝ (pc - v) u := by
      by_cases hlc : IsLeafVertex T (CT.vert (finRotate m b_idx))
      · have hnotB_c : ∀ q ∈ B, CT.vert (finRotate m b_idx) ≠ q.2 := fun q hq hv ↦
          hnot_sh_b ⟨q, hq, isShavedChainFor_of_end_legLeaf CT hnc spec hq hv⟩
        rw [show pc = offsetPoly CT SP.P (finRotate m b_idx) from hec_b.2.1 hlc hnotB_c]
        have hcb1 := hcb.2; simp only [hlc, ↓reduceIte] at hcb1; linarith [hcb1.1, SP.P.hδ_pos]
      · linarith [(abs_le.mp (hec_b.2.2 hlc).1).1]
    have hxa_ge : La - SP.P.δ / 4 ≤ inner ℝ (pa - v) u := by
      have hsplit : pa - v = (pa - T.pos (CT.vert a_idx)) + La • u := by rw [← hva_disp]; abel
      rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow,
        mul_one]
      have hneg_u : inner ℝ (pa - T.pos (CT.vert a_idx)) u =
          -inner ℝ (pa - T.pos (CT.vert a_idx)) (CT.chainDir a_idx) := by
        rw [hua, inner_neg_right, neg_neg]
      rw [hneg_u]
      by_cases hla : IsLeafVertex T (CT.vert a_idx)
      · by_cases hex_a : ∃ q ∈ B, CT.vert a_idx = q.2
        · obtain ⟨q, hq, hva⟩ := hex_a; linarith [(hsc_a.1 q hq hva).1, SP.P.hδ_pos]
        · rw [show pa =
          offsetPoly CT SP.P a_idx from hsc_a.2.1 hla (fun q hq hv ↦ hex_a ⟨q, hq, hv⟩)]
          have hca0 := hca.1; simp only [hla, ↓reduceIte] at hca0; linarith [hca0.1, SP.P.hδ_pos]
      · linarith [(abs_le.mp (hsc_a.2.2 hla).1).2]
    have hdxa_pos : 0 < inner ℝ (pa - p) u := by
      have hsub : pa - p = (pa - v) - (p - v) := by abel
      rw [hsub, inner_sub_left, hxp_eq]; linarith [SP.P.hδ_pos]
    have hdxc_pos : 0 < inner ℝ (pc - p) u := by
      have hsub : pc - p = (pc - v) - (p - v) := by abel
      rw [hsub, inner_sub_left, hxp_eq]; linarith [SP.P.hδ_pos]
    have hda : inner ℝ (pa - p) n = inner ℝ (pa - v) n - inner ℝ (p - v) n := by
      have hsub : pa - p = (pa - v) - (p - v) := by abel
      rw [hsub, inner_sub_left]
    have hdc : inner ℝ (pc - p) n = inner ℝ (pc - v) n - inner ℝ (p - v) n := by
      have hsub : pc - p = (pc - v) - (p - v) := by abel
      rw [hsub, inner_sub_left]
    have hcr_pos : 0 < inner ℝ (pa - p) u * inner ℝ (pc - p) n -
        inner ℝ (pa - p) n * inner ℝ (pc - p) u := by
      rw [hda, hdc]
      by_cases hLb : IsLeafToLeafChain CT b_idx
      · have hLb' := (isLeafToLeafChain_iff CT b_idx).mp hLb
        have hnotLa : ¬ IsLeafToLeafChain CT a_idx := fun hLa ↦ by
          have hLa' := (isLeafToLeafChain_iff CT a_idx).mp hLa
          exact CT.not_both_adjacent_leafToLeaf hnc hmin hs a_idx
            ⟨hLa'.1, hba ▸ hLa'.2, hba ▸ hLb'.2⟩
        have hnot_la : ¬ IsLeafVertex T (CT.vert a_idx) := fun hla ↦
          hnotLa ((isLeafToLeafChain_iff CT a_idx).mpr ⟨hla, hba ▸ hleaf⟩)
        have hnotB_c : ∀ q ∈ B, CT.vert (finRotate m b_idx) ≠ q.2 := fun q hq hv ↦
          hnot_sh_b ⟨q, hq, isShavedChainFor_of_end_legLeaf CT hnc spec hq hv⟩
        have hcb1 := hcb.2; simp only [hLb'.2, hLb, ↓reduceIte] at hcb1
        have hp_n := hcb0.2; simp only [hLb, ↓reduceIte] at hp_n
        have hpc_n : inner ℝ (pc - v) n = SP.P.η := by
          rw [show pc = offsetPoly CT SP.P (finRotate m b_idx) from hec_b.2.1 hLb'.2 hnotB_c]
          exact hcb1.2
        have hpa_n : inner ℝ (pa - v) n = -SP.P.ε := by
          rw [hva_n, (hsc_a.2.2 hnot_la).2.2 hnot_sh_a]
        have hpv_n : inner ℝ (p - v) n = SP.P.η := by rw [hp_eq]; exact hp_n
        rw [hpa_n, hpc_n, hpv_n]
        nlinarith [SP.P.hε_pos, SP.P.hη_pos]
      · by_cases hLa : IsLeafToLeafChain CT a_idx
        · have hLa' := (isLeafToLeafChain_iff CT a_idx).mp hLa
          have hnot_lc : ¬ IsLeafVertex T (CT.vert (finRotate m b_idx)) := fun hlc ↦
            hLb ((isLeafToLeafChain_iff CT b_idx).mpr ⟨hleaf, hlc⟩)
          have hnotB_a : ∀ q ∈ B, CT.vert a_idx ≠ q.2 := fun q hq hv ↦
            (leg_leaf_chains_spec CT hnc spec hq hv).2.2.2.2.2.1 hLa
          have hca0 := hca.1; simp only [hLa'.1, hLa, ↓reduceIte] at hca0
          have hp_n := hcb0.2; simp only [hLb, hLa, ↓reduceIte] at hp_n
          have hpa_n : inner ℝ (pa - v) n = -SP.P.η := by
            rw [hva_n, show pa = offsetPoly CT SP.P a_idx from hsc_a.2.1 hLa'.1 hnotB_a, hca0.2]
          have hpc_n : inner ℝ (pc - v) n = SP.P.ε := (hec_b.2.2 hnot_lc).2.2 hnot_sh_b
          have hpv_n : inner ℝ (p - v) n = -SP.P.η := by rw [hp_eq]; exact hp_n
          rw [hpa_n, hpc_n, hpv_n]
          nlinarith [SP.P.hε_pos, SP.P.hη_pos]
        · have hnot_la : ¬ IsLeafVertex T (CT.vert a_idx) := fun hla ↦
            hLa ((isLeafToLeafChain_iff CT a_idx).mpr ⟨hla, hba ▸ hleaf⟩)
          have hnot_lc : ¬ IsLeafVertex T (CT.vert (finRotate m b_idx)) := fun hlc ↦
            hLb ((isLeafToLeafChain_iff CT b_idx).mpr ⟨hleaf, hlc⟩)
          have hp_n := hcb0.2; simp only [hLb, hLa, ↓reduceIte] at hp_n
          have hpa_n : inner ℝ (pa - v) n = -SP.P.ε := by
            rw [hva_n, (hsc_a.2.2 hnot_la).2.2 hnot_sh_a]
          have hpc_n : inner ℝ (pc - v) n = SP.P.ε := (hec_b.2.2 hnot_lc).2.2 hnot_sh_b
          have hpv_n : inner ℝ (p - v) n = 0 := by rw [hp_eq]; exact hp_n
          rw [hpa_n, hpc_n, hpv_n]
          nlinarith [SP.P.hε_pos]
    have hcr_ne : cross2 (pa - p) (pc - p) ≠ 0 := by rw [hcross_onb]; linarith
    exact segment_inter_eq_left_of_cross2_ne_zero hcr_ne ⟨hza', hzb'⟩


end NonLeafClassification

end Papers.arxiv_2303_04350
