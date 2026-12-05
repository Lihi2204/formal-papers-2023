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

public import Papers.arxiv_2303_04350.TreePolygonShavedHelpers

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Disjointness of Non-Leg Edges and Taps from the Shaved Polygon (`arXiv:2303.04350`, Section 4)

This module proves boundary disjointness for the three off-leg pieces of the shifted tree backbone
`T_core` around a shaved offset polygon `shavedPoly CT SP`:

* `shavedPoly_disjoint_pos_tap`: vertical tap at a non-leaf leg vertex leaving into the `+n_p` side.
* `shavedPoly_disjoint_neg_bridge`: horizontal bridge at a non-leaf leg vertex leaving into the
  `-n_p` side.
* `shavedPoly_notMem_boundary_of_nonLeg_edge`: any trimmed non-leg tree edge stays off
  `(shavedPoly CT SP).boundary ℝ`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

section EdgeDisjointness

/-- Helper: any edge `k` of `shavedPoly CT SP` coming within `< SP.P.η` of a tree vertex `v` with
an incident edge `v—w` must pass through `v` (`T.pos v ∈ CT.chainSeg k`). -/
private lemma vert_mem_chainSeg_of_close {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {hnc : T.IsNoncrossing}
    {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {v w : V} (hvw : T.graph.Adj v w)
    {k : Fin m} {z : EuclideanSpace ℝ (Fin 2)}
    (hzk : z ∈ (shavedPoly CT SP).edgeSet ℝ k) (hz_norm : ‖z - T.pos v‖ < SP.P.η) :
    T.pos v ∈ CT.chainSeg k := by
  classical
  have hη_lt_δ : SP.P.η < SP.P.δ / 2 := by
    have hM1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
    have hε_le : SP.P.ε ≤ SP.P.δ / 4 := by nlinarith [SP.P.hε_miter, SP.P.hε_pos]
    linarith only [SP.P.hη_eps, hε_le, SP.P.hδ_pos]
  by_contra hnot_v
  obtain ⟨yk, hyk, hzyk⟩ :=
    mem_closedThickening_iff.mp (shavedPoly_edge_subset_thickening CT SP k hzk)
  rw [CT.chainSeg_eq_biUnion hnc k] at hyk
  simp only [Set.mem_iUnion, exists_prop] at hyk
  obtain ⟨rk, hrk, hyk_r⟩ := hyk
  set dk := CT.chainDart k rk
  have hv_not_e : v ∉ s(dk.1.1, dk.1.2) := fun hmem ↦ hnot_v (by
    rw [CT.chainSeg_eq_biUnion hnc k]
    refine Set.mem_iUnion₂.mpr ⟨rk, hrk, ?_⟩
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _)
  have hvy_lt : ‖T.pos v - yk‖ < 4 * SP.P.δ := by
    have : T.pos v - yk = (z - yk) - (z - T.pos v) := by abel
    rw [this]; linarith [norm_sub_le (z - yk) (z - T.pos v), SP.P.hδ_pos]
  by_cases hdisj_e : ∀ u : V, ¬(u ∈ s(v, w) ∧ u ∈ s(dk.1.1, dk.1.2))
  · have hsep := G.hsep s(v, w) ((SimpleGraph.mem_edgeSet ..).mpr hvw)
      s(dk.1.1, dk.1.2) ((SimpleGraph.mem_edgeSet ..).mpr dk.2) hdisj_e
      (T.pos v) (by rw [GeometricTree.sym2Segment_mk]; exact left_mem_segment ℝ _ _)
      yk (by rw [GeometricTree.sym2Segment_mk]; exact hyk_r)
    linarith [SP.P.hδ_sep, SP.P.hδ_pos]
  · push Not at hdisj_e; obtain ⟨u, hu1, hu2⟩ := hdisj_e
    have huw : u = w := by
      rcases Sym2.mem_iff.mp hu1 with h | h
      · exact (hv_not_e (h ▸ hu2)).elim
      · exact h
    subst huw
    obtain ⟨wk, hwk, hyk_seg, hne_v⟩ : ∃ wk, T.graph.Adj u wk ∧
        yk ∈ segment ℝ (T.pos u) (T.pos wk) ∧ wk ≠ v := by
      rcases Sym2.mem_iff.mp hu2 with h1 | h1
      · exact ⟨dk.1.2, h1 ▸ dk.2, h1 ▸ hyk_r, fun h ↦ hv_not_e (h ▸ Sym2.mem_mk_right _ _)⟩
      · exact ⟨dk.1.1, h1 ▸ dk.2.symm, by rwa [segment_symm, h1],
          fun h ↦ hv_not_e (h ▸ Sym2.mem_mk_left _ _)⟩
    have hle := norm_sub_le_of_close_adj_edges hnc G hvw.symm hwk hne_v.symm
      (z := T.pos v) (right_mem_segment ℝ _ _) hyk_seg
      (r := 4 * SP.P.δ) (by linarith [SP.P.hδ_pos])
      (by rw [sub_self, norm_zero]; linarith [SP.P.hδ_pos]) hvy_lt.le
    have hdv := G.hvert v u hvw.ne
    linarith only [hle, hdv, SP.P.hδ_ray, SP.P.hδ_pos]

/-- Helper: if `v` lies on leg `p ∈ B` and has a neighbor `w` off `segment p.1 p.2`, then `v` is
not a leaf vertex. -/
private lemma not_isLeafVertex_of_offLeg_nbr {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {p : V × V} (hp : p ∈ B) {v w : V}
    (hvw : T.graph.Adj v w) (hv_leg : T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2))
    (hw_not_leg : T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2)) :
    ¬ IsLeafVertex T v := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  obtain ⟨hp_ne, ⟨w_l, _, huniq_l⟩, ⟨w₁, w₂, hw₁, hw₂, hw12⟩, hseg_sub⟩ := spec.hB_struct p hp
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
  intro hlf
  have hv_p2 : v = p.2 := by
    by_contra hne2
    have hne1 : v ≠ p.1 := fun hEq ↦ by
      obtain ⟨u, _, huniq⟩ := (isLeafVertex_iff T _).mp hlf
      rw [hEq] at huniq; exact hw12 ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
    have hv_op : T.pos v ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) := by
      rw [openSegment_eq_segment_sdiff hp_pos_ne]
      exact ⟨hv_leg, fun h ↦ h.elim (fun h ↦ hne1 (hnc_raw.2.1 h)) (fun h ↦ hne2 (hnc_raw.2.1 h))⟩
    exact not_isLeafVertex_of_mem_openSegment hnc hp_pos_ne hseg_sub hv_op hlf
  subst hv_p2
  let i_l := legLeafCorner CT hnc spec p hp
  have hvi : CT.vert i_l = p.2 := legLeafCorner_vert CT hnc spec hp
  have hsub := (leg_leaf_chains_spec CT hnc spec hp hvi).2.2.2.1
  have hdst_eq : (CT.chainDart i_l 1).1.2 = w := by
    have hsrc : (CT.chainDart i_l 1).1.1 = p.2 := by
      rw [CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]; exact hvi
    exact (huniq_l _ (hsrc ▸ (CT.chainDart i_l 1).2)).trans (huniq_l w hvw).symm
  have hseg_r : segment ℝ (T.pos (CT.chainDart i_l 1).1.1)
      (T.pos (CT.chainDart i_l 1).1.2) ⊆ CT.chainSeg i_l := by
    rw [CT.chainSeg_eq_biUnion hnc i_l]
    exact fun x hx ↦ Set.mem_iUnion₂.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, CT.chainLen_pos _⟩, hx⟩
  exact hw_not_leg (hsub (hseg_r (hdst_eq ▸ right_mem_segment ℝ _ _)))

/-- At a non-leaf vertex `v` on leg `p ∈ B` with a neighbor `w` strictly on the `+n_p` side
(`0 < inner (unitDir v w) (-rot90 u_p)`), the vertical tap
`segment (T.pos v) (T.pos v + 2 e₁ (-n_p))` is completely disjoint from
`(shavedPoly CT SP).boundary ℝ`. -/
theorem shavedPoly_disjoint_pos_tap {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {p : V × V} (hp : p ∈ B) {v w : V}
    (hvw : T.graph.Adj v w) (hv_leg : T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2))
    (hpos_side : 0 < inner ℝ (unitDir (T.pos v) (T.pos w))
      (-rot90 (unitDir (T.pos p.1) (T.pos p.2)))) :
    let n_p := -rot90 (unitDir (T.pos p.1) (T.pos p.2))
    Disjoint (segment ℝ (T.pos v) (T.pos v + (2 * SP.e₁) • (-n_p)))
      ((shavedPoly CT SP).boundary ℝ) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hp_ne := (spec.hB_struct p hp).1
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  set n_p := -rot90 u_p
  set d_w := unitDir (T.pos v) (T.pos w)
  have hu_n : ‖u_p‖ = 1 := norm_unitDir hp_pos_ne
  have hn_n : ‖n_p‖ = 1 := by rw [show n_p = -rot90 u_p from rfl, norm_neg, norm_rot90, hu_n]
  have hdw_n : ‖d_w‖ = 1 := norm_unitDir (fun h ↦ hvw.ne (hnc_raw.2.1 h))
  have hun : inner ℝ u_p n_p = 0 := by
    rw [show n_p = -rot90 u_p from rfl, inner_neg_right, inner_self_rot90, neg_zero]
  have hcr_dw_up : 0 < cross2 d_w u_p := by
    have : inner ℝ d_w n_p = cross2 d_w u_p := by
      rw [show n_p = -rot90 u_p from rfl]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, PiLp.neg_apply, rot90_zero, rot90_one, cross2_eq]; ring
    linarith
  have hw_not_leg : T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) := by
    intro hw_leg
    rcases unitDir_of_mem_leg_segment hnc hp_ne (fun h ↦ hvw.ne (hnc_raw.2.1 h)) hv_leg hw_leg
      with h | h
    · rw [show d_w = u_p from h, cross2_self] at hcr_dw_up; exact lt_irrefl 0 hcr_dw_up
    · have : cross2 d_w u_p = 0 := by
        rw [show d_w = -u_p from h]; simp only [cross2_eq, PiLp.neg_apply]; ring
      linarith
  have hv_nl : ¬ IsLeafVertex T v :=
    not_isLeafVertex_of_offLeg_nbr CT hnc spec hp hvw hv_leg hw_not_leg
  have h2e1_lt_η : 2 * SP.e₁ < SP.P.η := by
    have h1 := SP.hη_leg_eta_sin p hp
    have h2 : SP.P.η * G.s_sin ≤ SP.P.η * 1 :=
      mul_le_mul_of_nonneg_left G.hs_sin_le SP.P.hη_pos.le
    linarith only [h1, h2, SP.hη_leg_pos p hp, SP.he₁_pos, SP.P.hη_pos]
  have hη_lt_δ : SP.P.η < SP.P.δ / 2 := by
    have hM1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
    have hε_le : SP.P.ε ≤ SP.P.δ / 4 := by nlinarith [SP.P.hε_miter, SP.P.hε_pos]
    linarith only [SP.P.hη_eps, hε_le, SP.P.hδ_pos]
  rw [Set.disjoint_left]
  intro z hz_tap hz_bd
  rcases hz_tap with ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩
  set z := a₀ • T.pos v + b₀ • (T.pos v + (2 * SP.e₁) • (-n_p))
  have hz_eq : z = T.pos v + (b₀ * (2 * SP.e₁)) • (-n_p) := by
    dsimp only [z]
    calc _ = (a₀ + b₀) • T.pos v + (b₀ * (2 * SP.e₁)) • (-n_p) := by module
      _ = _ := by rw [hab₀, one_smul]
  have hz_norm : ‖z - T.pos v‖ < SP.P.η := by
    rw [hz_eq, add_sub_cancel_left, norm_smul, norm_neg, hn_n, mul_one,
      Real.norm_of_nonneg (mul_nonneg hb₀ (by linarith [SP.he₁_pos]))]
    nlinarith [SP.he₁_pos]
  have hz_x0 : inner ℝ (z - T.pos v) u_p = 0 := by
    rw [hz_eq, add_sub_cancel_left, real_inner_smul_left, inner_neg_left, real_inner_comm, hun,
      neg_zero, mul_zero]
  rcases Set.mem_iUnion.mp hz_bd with ⟨k, hzk⟩
  have hv_on_k : T.pos v ∈ CT.chainSeg k := vert_mem_chainSeg_of_close CT SP hvw hzk hz_norm
  by_cases hsh_k : IsShavedChain CT B k
  · obtain ⟨q, hq, hsh_q⟩ := hsh_k
    have hqp : q = p := by
      by_contra hne
      exact Set.disjoint_left.mp (spec.hB_disj q hq p hp hne) (hsh_q.1 hv_on_k) hv_leg
    rcases hqp with rfl
    by_cases hve : CT.vert (finRotate m k) = v
    · have hneg := shaved_edge_proj_neg_of_end CT hmin hs SP hp hsh_q hv_nl hve hzk
      linarith
    · by_cases hvs : CT.vert k = v
      · set d_in_k := unitDir (T.pos v) (T.pos (CT.dart k).1.1)
        have hadj_k : T.graph.Adj v (CT.dart k).1.1 := hvs ▸ (CT.dart k).2.symm
        have hdin_n : ‖d_in_k‖ = 1 := norm_unitDir (fun h ↦ hadj_k.ne (hnc_raw.2.1 h))
        have hcr_ne : cross2 d_in_k u_p ≠ 0 := by
          have h := corner_cross2_ne_zero CT (G := G) (hvs.symm ▸ hv_nl); rwa [hvs, hsh_q.2] at h
        have hck_pos : 0 < cross2 d_in_k u_p := by
          by_contra hle; push Not at hle
          have hneg : cross2 d_in_k u_p < 0 := lt_of_le_of_ne hle hcr_ne
          have hdin_ne : d_in_k ≠ u_p := fun h ↦ hneg.ne (h ▸ cross2_self u_p)
          have hmem_w : T.pos v + d_w ∈ OpenWedge (T.pos v) d_in_k u_p := by
            refine mem_openWedge_of_cross2_out hdin_n hu_n hdin_ne ?_ (fun h ↦ by linarith)
            rw [add_sub_cancel_left]; exact hcr_dw_up
          have hvs' : (CT.dart k).1.2 = v := hvs
          have hccw_k : ccwNext T v (CT.dart k).1.1 = (nextDart T (CT.dart k)).1.2 := by
            rw [nextDart_dst, hvs']
          have hadj_out : T.graph.Adj v (ccwNext T v (CT.dart k).1.1) := ccwNext_adj T hadj_k
          have hda1 : Complex.arg (planeToComplex d_in_k) =
              dirAngle (T.pos v) (T.pos (CT.dart k).1.1) :=
            (dirAngle_eq_arg_unitDir (fun h ↦ hadj_k.ne (hnc_raw.2.1 h))).symm
          have hda2 : Complex.arg (planeToComplex u_p) =
              dirAngle (T.pos v) (T.pos (ccwNext T v (CT.dart k).1.1)) := by
            rw [hccw_k, show u_p = unitDir (T.pos q.1) (T.pos q.2) from rfl, ← hsh_q.2,
              CornerTour.chainDir_eq, hvs]
            exact (dirAngle_eq_arg_unitDir (fun h ↦ (hccw_k ▸ hadj_out).ne (hnc_raw.2.1 h))).symm
          have hda_w : dirAngle (T.pos v) (T.pos v + d_w) = dirAngle (T.pos v) (T.pos w) := by
            have hne1 : T.pos v ≠ T.pos v + d_w := fun h ↦ by
              have h0 : d_w = 0 := by
                have : T.pos v + d_w - T.pos v = 0 := by rw [← h, sub_self]
                simpa using this
              rw [h0, norm_zero] at hdw_n; norm_num at hdw_n
            rw [dirAngle_eq_arg_unitDir hne1,
              dirAngle_eq_arg_unitDir (fun h ↦ hvw.ne (hnc_raw.2.1 h))]
            congr 2; rw [unitDir_eq, add_sub_cancel_left, hdw_n, inv_one, one_smul]
          rw [mem_openWedge_iff, hda1, hda2, hda_w] at hmem_w
          rcases (ccwNext_eq_iff hnc hadj_k hadj_out).mp rfl with ⟨hall, _⟩ | ⟨_, hno⟩
          · exact hv_nl ((isLeafVertex_iff T v).mpr ⟨_, hadj_k, hall⟩)
          · exact hno w hvw hmem_w.2
        have hpos := shaved_edge_proj_pos_of_start CT hmin hs SP hp hsh_q hvs hck_pos hzk
        linarith
      · rw [CT.chainSeg_eq_biUnion hnc k] at hv_on_k
        simp only [Set.mem_iUnion, exists_prop] at hv_on_k
        obtain ⟨rk, hrk, hv_seg⟩ := hv_on_k
        have hrk' := Finset.mem_Icc.mp hrk
        have hv_ep : v = (CT.chainDart k rk).1.1 ∨ v = (CT.chainDart k rk).1.2 := by
          by_contra hne; push Not at hne
          have hv_op : T.pos v ∈ openSegment ℝ (T.pos (CT.chainDart k rk).1.1)
              (T.pos (CT.chainDart k rk).1.2) := by
            rw [openSegment_eq_segment_sdiff (fun h ↦ (CT.chainDart k rk).2.ne (hnc_raw.2.1 h))]
            exact ⟨hv_seg, fun h ↦ h.elim (fun h ↦ hne.1 (hnc_raw.2.1 h))
              (fun h ↦ hne.2 (hnc_raw.2.1 h))⟩
          exact noncrossing_pos_notMem_openSegment hnc (CT.chainDart k rk).2 hv_op
        obtain ⟨r₀, hr01, hr02, hv_r0⟩ :
            ∃ r₀, 1 ≤ r₀ ∧ r₀ < CT.chainLen k ∧ (CT.chainDart k r₀).1.2 = v := by
          rcases hv_ep with h1 | h1
          · rcases eq_or_lt_of_le hrk'.1 with rfl | hgt
            · exfalso; apply hvs; change (CT.dart k).1.2 = v
              rw [h1, CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]
            · refine ⟨rk - 1, by omega, by omega, ?_⟩
              have hstep : (CT.chainDart k rk).1.1 = (CT.chainDart k (rk - 1)).1.2 := by
                rw [CornerTour.chainDart_eq, show rk = (rk - 1) + 1 by omega,
                  Function.iterate_succ_apply', nextDart_src]; rfl
              rw [← hstep, ← h1]
          · rcases eq_or_lt_of_le hrk'.2 with hEq | hlt
            · exfalso; apply hve; rw [h1, hEq, CornerTour.chainDart_eq, CT.chain_end k]; rfl
            · exact ⟨rk, hrk'.1, hlt, h1.symm⟩
        set dv := CT.chainDart k r₀
        have hstr : IsStraightCorner T dv := CT.chain_mid_straight k r₀ hr01 hr02
        have hadj_in : T.graph.Adj v dv.1.1 := hv_r0 ▸ dv.2.symm
        have hdin : unitDir (T.pos v) (T.pos dv.1.1) = -u_p := by
          rw [← hv_r0, unitDir_symm, CT.chainDart_unitDir k hr01 hr02.le, hsh_q.2]
        have hdout : unitDir (T.pos v) (T.pos (ccwNext T v dv.1.1)) = u_p := by
          rw [isStraightCorner_iff, nextDart_dst, hv_r0] at hstr
          rw [hstr, hdin, neg_neg]
        have hne_u : (-u_p) ≠ u_p := fun h ↦ by
          have h0 : u_p = 0 := by
            have h2 : (2 : ℝ) • u_p = 0 := by
              rw [two_smul]
              conv_lhs => lhs; rw [← neg_neg u_p, h]
              exact neg_add_cancel _
            exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
          rw [h0, norm_zero] at hu_n; norm_num at hu_n
        have hmem_w : T.pos v + d_w ∈ OpenWedge (T.pos v) (-u_p) u_p := by
          refine mem_openWedge_of_cross2_out (by rw [norm_neg]; exact hu_n) hu_n hne_u ?_
            (fun h ↦ by
              have : cross2 (-u_p) u_p = 0 := by simp only [cross2_eq, PiLp.neg_apply]; ring
              linarith)
          rw [add_sub_cancel_left]; exact hcr_dw_up
        have hadj_out : T.graph.Adj v (ccwNext T v dv.1.1) := ccwNext_adj T hadj_in
        have hda1 : Complex.arg (planeToComplex (-u_p)) = dirAngle (T.pos v) (T.pos dv.1.1) := by
          rw [← hdin]; exact (dirAngle_eq_arg_unitDir (fun h ↦ hadj_in.ne (hnc_raw.2.1 h))).symm
        have hda2 : Complex.arg (planeToComplex u_p) =
            dirAngle (T.pos v) (T.pos (ccwNext T v dv.1.1)) := by
          rw [← hdout]; exact (dirAngle_eq_arg_unitDir (fun h ↦ hadj_out.ne (hnc_raw.2.1 h))).symm
        have hda_w : dirAngle (T.pos v) (T.pos v + d_w) = dirAngle (T.pos v) (T.pos w) := by
          have hne1 : T.pos v ≠ T.pos v + d_w := fun h ↦ by
            have h0 : d_w = 0 := by
              have : T.pos v + d_w - T.pos v = 0 := by rw [← h, sub_self]
              simpa using this
            rw [h0, norm_zero] at hdw_n; norm_num at hdw_n
          rw [dirAngle_eq_arg_unitDir hne1,
            dirAngle_eq_arg_unitDir (fun h ↦ hvw.ne (hnc_raw.2.1 h))]
          congr 2; rw [unitDir_eq, add_sub_cancel_left, hdw_n, inv_one, one_smul]
        rw [mem_openWedge_iff, hda1, hda2, hda_w] at hmem_w
        rcases (ccwNext_eq_iff hnc hadj_in hadj_out).mp rfl with ⟨hall, _⟩ | ⟨_, hno⟩
        · exact hv_nl ((isLeafVertex_iff T v).mpr ⟨_, hadj_in, hall⟩)
        · exact hno w hvw hmem_w.2
  · have h16δ : 16 * SP.P.δ ≤ G.d_vert := by
      have h1 := SP.P.hδ_sin
      have h2 : G.d_vert * G.s_sin ≤ G.d_vert * 1 :=
        mul_le_mul_of_nonneg_left G.hs_sin_le G.hd_vert.le
      linarith only [h1, h2]
    have hz_close : ‖z - T.pos v‖ < G.d_vert / 2 := by
      linarith only [hz_norm, hη_lt_δ, h16δ, SP.P.hδ_pos]
    have hht := shavedPoly_nonshaved_height_ge_eta CT hmin hs SP hsh_k hv_nl hv_on_k hzk hz_close
    have hle : inner ℝ (z - T.pos v) (CT.rightNormal k) ≤ ‖z - T.pos v‖ := by
      have h1 := abs_real_inner_le_norm (z - T.pos v) (CT.rightNormal k)
      rw [CT.norm_rightNormal hnc k, mul_one] at h1
      exact (le_abs_self _).trans h1
    linarith

/-- At a non-leaf vertex `v` on leg `p ∈ B` with a neighbor `w` strictly on the `-n_p` side
(`0 < inner (unitDir v w) (rot90 u_p)`), the horizontal bridge
`segment (T.pos v + 2 e₁ (-n_p)) (T.pos v + t_cut • unitDir v w)`
(where `t_cut = 2 e₁ / inner (unitDir v w) (rot90 u_p)`) is completely disjoint from
`(shavedPoly CT SP).boundary ℝ`. -/
theorem shavedPoly_disjoint_neg_bridge {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {p : V × V} (hp : p ∈ B) {v w : V}
    (hvw : T.graph.Adj v w) (hv_leg : T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2))
    (hneg_side : 0 < inner ℝ (unitDir (T.pos v) (T.pos w))
      (rot90 (unitDir (T.pos p.1) (T.pos p.2)))) :
    let u_p := unitDir (T.pos p.1) (T.pos p.2)
    let n_p := -rot90 u_p
    let t_cut := (2 * SP.e₁) / inner ℝ (unitDir (T.pos v) (T.pos w)) (rot90 u_p)
    Disjoint (segment ℝ (T.pos v + (2 * SP.e₁) • (-n_p))
        (T.pos v + t_cut • unitDir (T.pos v) (T.pos w)))
      ((shavedPoly CT SP).boundary ℝ) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hp_ne := (spec.hB_struct p hp).1
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  set n_p := -rot90 u_p
  set d_w := unitDir (T.pos v) (T.pos w)
  have hu_n : ‖u_p‖ = 1 := norm_unitDir hp_pos_ne
  have hn_n : ‖n_p‖ = 1 := by rw [show n_p = -rot90 u_p from rfl, norm_neg, norm_rot90, hu_n]
  have hdw_n : ‖d_w‖ = 1 := norm_unitDir (fun h ↦ hvw.ne (hnc_raw.2.1 h))
  have hun : inner ℝ u_p n_p = 0 := by
    rw [show n_p = -rot90 u_p from rfl, inner_neg_right, inner_self_rot90, neg_zero]
  have hnn : inner ℝ n_p n_p = 1 := by rw [real_inner_self_eq_norm_sq, hn_n, one_pow]
  have hcr_eq : inner ℝ d_w (rot90 u_p) = cross2 u_p d_w := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, rot90_zero, rot90_one, cross2_eq]; ring
  have hcr_pos : 0 < cross2 u_p d_w := by linarith
  have hw_not_leg : T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) := by
    intro hw_leg
    rcases unitDir_of_mem_leg_segment hnc hp_ne (fun h ↦ hvw.ne (hnc_raw.2.1 h)) hv_leg hw_leg
      with h | h
    · rw [show d_w = u_p from h, cross2_self] at hcr_pos; exact lt_irrefl 0 hcr_pos
    · have : cross2 u_p d_w = 0 := by
        rw [show d_w = -u_p from h]; simp only [cross2_eq, PiLp.neg_apply]; ring
      linarith
  have hv_nl : ¬ IsLeafVertex T v :=
    not_isLeafVertex_of_offLeg_nbr CT hnc spec hp hvw hv_leg hw_not_leg
  set t_cut := (2 * SP.e₁) / inner ℝ d_w (rot90 u_p)
  have ht_pos : 0 < t_cut := div_pos (by linarith [SP.he₁_pos]) hneg_side
  have ht_le : t_cut ≤ SP.P.η / 8 := by
    have h1 := SP.hη_leg_edge_sin p hp v w hvw hv_leg hcr_pos.ne'
    rw [abs_of_pos hcr_pos] at h1
    dsimp only [t_cut]; rw [div_le_iff₀ hneg_side, hcr_eq]
    linarith only [h1, SP.hη_leg_pos p hp]
  have h2e1_le_t : 2 * SP.e₁ ≤ t_cut := by
    have hle1 : inner ℝ d_w (rot90 u_p) ≤ 1 := by
      have h1 := abs_real_inner_le_norm d_w (rot90 u_p)
      rw [hdw_n, norm_rot90, hu_n, mul_one] at h1
      exact (le_abs_self _).trans h1
    dsimp only [t_cut]; rw [le_div_iff₀ hneg_side]
    nlinarith [SP.he₁_pos]
  have hη_lt_δ : SP.P.η < SP.P.δ / 2 := by
    have hM1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
    have hε_le : SP.P.ε ≤ SP.P.δ / 4 := by nlinarith [SP.P.hε_miter, SP.P.hε_pos]
    linarith only [SP.P.hη_eps, hε_le, SP.P.hδ_pos]
  rw [Set.disjoint_left]
  intro z hz_br hz_bd
  rcases hz_br with ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩
  set z := a₀ • (T.pos v + (2 * SP.e₁) • (-n_p)) + b₀ • (T.pos v + t_cut • d_w)
  have hz_sub : z - T.pos v = a₀ • ((2 * SP.e₁) • (-n_p)) + b₀ • (t_cut • d_w) := by
    dsimp only [z]
    calc _ = (a₀ + b₀) • T.pos v + a₀ • ((2 * SP.e₁) • (-n_p)) + b₀ • (t_cut • d_w) - T.pos v := by
            module
      _ = _ := by rw [hab₀, one_smul]; abel
  have hz_norm : ‖z - T.pos v‖ < SP.P.η := by
    calc ‖z - T.pos v‖ ≤ ‖a₀ • ((2 * SP.e₁) • (-n_p))‖ + ‖b₀ • (t_cut • d_w)‖ := by
          rw [hz_sub]; exact norm_add_le _ _
      _ = a₀ * (2 * SP.e₁) + b₀ * t_cut := by
          rw [norm_smul, norm_smul, norm_smul, norm_smul, norm_neg, hn_n, hdw_n, mul_one, mul_one,
            Real.norm_of_nonneg ha₀, Real.norm_of_nonneg hb₀,
            Real.norm_of_nonneg (by linarith [SP.he₁_pos]), Real.norm_of_nonneg ht_pos.le]
      _ ≤ (a₀ + b₀) * t_cut := by nlinarith
      _ = t_cut := by rw [hab₀, one_mul]
      _ < SP.P.η := by linarith only [ht_le, SP.P.hη_pos]
  have hz_n : inner ℝ (z - T.pos v) n_p = -(2 * SP.e₁) := by
    have hdw_n_eq : inner ℝ d_w n_p = -inner ℝ d_w (rot90 u_p) := by
      rw [show n_p = -rot90 u_p from rfl, inner_neg_right]
    rw [hz_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, inner_neg_left, hnn, hdw_n_eq]
    have hmul : t_cut * inner ℝ d_w (rot90 u_p) = 2 * SP.e₁ := div_mul_cancel₀ _ hneg_side.ne'
    linear_combination -(2 * SP.e₁) * hab₀ - b₀ * hmul
  rcases Set.mem_iUnion.mp hz_bd with ⟨k, hzk⟩
  have hv_on_k : T.pos v ∈ CT.chainSeg k := vert_mem_chainSeg_of_close CT SP hvw hzk hz_norm
  by_cases hsh_k : IsShavedChain CT B k
  · obtain ⟨q, hq, hsh_q⟩ := hsh_k
    have hqp : q = p := by
      by_contra hne
      exact Set.disjoint_left.mp (spec.hB_disj q hq p hp hne) (hsh_q.1 hv_on_k) hv_leg
    rcases hqp with rfl
    have hlo := (shavedPoly_shaved_edge_height_bounds CT hmin hs SP hp hsh_q hzk).1
    have hshift : inner ℝ (z - T.pos (CT.vert k)) n_p = inner ℝ (z - T.pos v) n_p := by
      have h1 : T.pos v - T.pos (CT.vert k) = ‖T.pos v - T.pos (CT.vert k)‖ • u_p := by
        rcases hv_on_k with ⟨s₁, t₁, _, ht₁, hst₁, hveq⟩
        have hba : T.pos (CT.vert (finRotate m k)) - T.pos (CT.vert k) =
            ‖T.pos (CT.vert (finRotate m k)) - T.pos (CT.vert k)‖ • u_p := by
          conv_lhs => rw [sub_eq_norm_smul_unitDir]
          rw [(CT.chain_endpoints_dir hnc k).2, hsh_q.2]
        have h2 : T.pos v - T.pos (CT.vert k) =
            (t₁ * ‖T.pos (CT.vert (finRotate m k)) - T.pos (CT.vert k)‖) • u_p := by
          rw [← hveq, ← smul_smul, ← hba, show s₁ = 1 - t₁ by linarith]; module
        rw [h2, norm_smul, hu_n, mul_one,
          Real.norm_of_nonneg (mul_nonneg ht₁ (norm_nonneg _))]
      have h0 : inner ℝ (T.pos v - T.pos (CT.vert k)) n_p = 0 := by
        rw [h1, real_inner_smul_left, hun, mul_zero]
      have : z - T.pos (CT.vert k) = (z - T.pos v) + (T.pos v - T.pos (CT.vert k)) := by abel
      rw [this, inner_add_left, h0, add_zero]
    rw [hshift, hz_n] at hlo; linarith [SP.he₁_pos]
  · have h16δ : 16 * SP.P.δ ≤ G.d_vert := by
      have h1 := SP.P.hδ_sin
      have h2 : G.d_vert * G.s_sin ≤ G.d_vert * 1 :=
        mul_le_mul_of_nonneg_left G.hs_sin_le G.hd_vert.le
      linarith only [h1, h2]
    have hz_close : ‖z - T.pos v‖ < G.d_vert / 2 := by
      linarith only [hz_norm, hη_lt_δ, h16δ, SP.P.hδ_pos]
    have hht := shavedPoly_nonshaved_height_ge_eta CT hmin hs SP hsh_k hv_nl hv_on_k hzk hz_close
    have hle : inner ℝ (z - T.pos v) (CT.rightNormal k) ≤ ‖z - T.pos v‖ := by
      have h1 := abs_real_inner_le_norm (z - T.pos v) (CT.rightNormal k)
      rw [CT.norm_rightNormal hnc k, mul_one] at h1
      exact (le_abs_self _).trans h1
    linarith

/-- Any point `z` on a tree edge `u—w` NOT contained in any leg `S_p` (`p ∈ B`) that stays at
perpendicular distance `≥ 2 * SP.e₁` from any leg `S_p` on the `-n_p` side of an endpoint
`x ∈ {u, w} ∩ S_p` lies strictly off `(shavedPoly CT SP).boundary ℝ`. -/
theorem shavedPoly_notMem_boundary_of_nonLeg_edge {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {u w : V} (huw : T.graph.Adj u w)
    (hnot_leg : ∀ p ∈ B, ¬ (T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
      T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2)))
    {z : EuclideanSpace ℝ (Fin 2)} (hz_seg : z ∈ segment ℝ (T.pos u) (T.pos w))
    (hclear_u : ∀ p ∈ B, T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
      0 < inner ℝ (unitDir (T.pos u) (T.pos w)) (rot90 (unitDir (T.pos p.1) (T.pos p.2))) →
      2 * SP.e₁ ≤ inner ℝ (z - T.pos u) (rot90 (unitDir (T.pos p.1) (T.pos p.2))))
    (hclear_w : ∀ p ∈ B, T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
      0 < inner ℝ (unitDir (T.pos w) (T.pos u)) (rot90 (unitDir (T.pos p.1) (T.pos p.2))) →
      2 * SP.e₁ ≤ inner ℝ (z - T.pos w) (rot90 (unitDir (T.pos p.1) (T.pos p.2)))) :
    z ∉ (shavedPoly CT SP).boundary ℝ := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  intro hz_bd
  rcases Set.mem_iUnion.mp hz_bd with ⟨k, hzk⟩
  obtain ⟨yk, hyk, hzyk⟩ :=
    mem_closedThickening_iff.mp (shavedPoly_edge_subset_thickening CT SP k hzk)
  rw [CT.chainSeg_eq_biUnion hnc k] at hyk
  simp only [Set.mem_iUnion, exists_prop] at hyk
  obtain ⟨rk, hrk, hyk_r⟩ := hyk
  set dk := CT.chainDart k rk
  by_cases hdisj_e : ∀ v : V, ¬(v ∈ s(u, w) ∧ v ∈ s(dk.1.1, dk.1.2))
  · have hsep := G.hsep s(u, w) ((SimpleGraph.mem_edgeSet ..).mpr huw)
      s(dk.1.1, dk.1.2) ((SimpleGraph.mem_edgeSet ..).mpr dk.2) hdisj_e
      z (by rw [GeometricTree.sym2Segment_mk]; exact hz_seg)
      yk (by rw [GeometricTree.sym2Segment_mk]; exact hyk_r)
    linarith [SP.P.hδ_sep, SP.P.hδ_pos]
  · by_cases heq_e : s(u, w) = s(dk.1.1, dk.1.2)
    · have hnot_sh : ¬ IsShavedChain CT B k := by
        rintro ⟨p, hp, hsub_p, _⟩
        have hseg_r : segment ℝ (T.pos dk.1.1) (T.pos dk.1.2) ⊆ CT.chainSeg k := by
          rw [CT.chainSeg_eq_biUnion hnc k]
          exact fun x hx ↦ Set.mem_iUnion₂.mpr ⟨rk, hrk, hx⟩
        have hu_mem : T.pos u ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
          rcases Sym2.mem_iff.mp (heq_e ▸ Sym2.mem_mk_left u w) with h | h
          · exact hsub_p (hseg_r (h ▸ left_mem_segment ℝ _ _))
          · exact hsub_p (hseg_r (h ▸ right_mem_segment ℝ _ _))
        have hw_mem : T.pos w ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
          rcases Sym2.mem_iff.mp (heq_e ▸ Sym2.mem_mk_right u w) with h | h
          · exact hsub_p (hseg_r (h ▸ left_mem_segment ℝ _ _))
          · exact hsub_p (hseg_r (h ▸ right_mem_segment ℝ _ _))
        exact hnot_leg p hp ⟨hu_mem, hw_mem⟩
      have hz_on_k : z ∈ CT.chainSeg k := by
        rw [CT.chainSeg_eq_biUnion hnc k]
        refine Set.mem_iUnion₂.mpr ⟨rk, hrk, ?_⟩
        have heq_seg : segment ℝ (T.pos u) (T.pos w) = segment ℝ (T.pos dk.1.1) (T.pos dk.1.2) := by
          have := congrArg T.sym2Segment heq_e
          simpa only [GeometricTree.sym2Segment_mk] using this
        rwa [← heq_seg]
      set a := T.pos (CT.vert k)
      set b := T.pos (CT.vert (finRotate m k))
      set u_k := CT.chainDir k
      set n_k := CT.rightNormal k
      have hu_n : ‖u_k‖ = 1 := CT.norm_chainDir hnc k
      have hun : inner ℝ u_k n_k = 0 := by
        rw [show n_k = -rot90 u_k from rfl, inner_neg_right, inner_self_rot90, neg_zero]
      rcases hz_on_k with ⟨s₁, t₁, hs₁, ht₁, hst₁, hzeq⟩
      have hba : b - a = ‖b - a‖ • u_k := by
        conv_lhs => rw [sub_eq_norm_smul_unitDir]
        rw [(CT.chain_endpoints_dir hnc k).2]
      have hdisp : z - a = (t₁ * ‖b - a‖) • u_k := by
        rw [← hzeq, ← smul_smul, ← hba, show s₁ = 1 - t₁ by linarith]; module
      have hzn0 : inner ℝ (z - a) n_k = 0 := by rw [hdisp, real_inner_smul_left, hun, mul_zero]
      have hzx : inner ℝ (z - a) u_k = t₁ * ‖b - a‖ := by
        rw [hdisp, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one]
      rcases shavedPoly_nonshaved_height_or_leaf CT hmin hs SP hnot_sh hzk with
        hpos | ⟨_, _, hx_lt, _⟩ | ⟨_, _, hx_gt, _⟩
      · linarith
      · nlinarith [norm_nonneg (b - a), SP.P.hδ_pos]
      · nlinarith [norm_nonneg (b - a), SP.P.hδ_pos]
    · push Not at hdisj_e; obtain ⟨x, hx1, hx2⟩ := hdisj_e
      obtain ⟨y, hxy, hz_xy, heq_xy, hclear_x, hnot_leg_xy⟩ : ∃ y, T.graph.Adj x y ∧
          z ∈ segment ℝ (T.pos x) (T.pos y) ∧ s(u, w) = s(x, y) ∧
          (∀ p ∈ B, T.pos x ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
            0 < inner ℝ (unitDir (T.pos x) (T.pos y)) (rot90 (unitDir (T.pos p.1) (T.pos p.2))) →
            2 * SP.e₁ ≤ inner ℝ (z - T.pos x) (rot90 (unitDir (T.pos p.1) (T.pos p.2)))) ∧
          (∀ p ∈ B, ¬ (T.pos x ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
            T.pos y ∈ segment ℝ (T.pos p.1) (T.pos p.2))) := by
        rcases Sym2.mem_iff.mp hx1 with h | h
        · exact ⟨w, h ▸ huw, h ▸ hz_seg, h ▸ rfl, h ▸ hclear_u, h ▸ hnot_leg⟩
        · exact ⟨u, h ▸ huw.symm, by rwa [segment_symm, h],
            by rw [h, Sym2.eq_swap], h ▸ hclear_w,
            fun p hp h' ↦ hnot_leg p hp ⟨h'.2, h ▸ h'.1⟩⟩
      have hx_nl : ¬ IsLeafVertex T x := by
        intro hlf; obtain ⟨w₀, _, huniq⟩ := (isLeafVertex_iff T x).mp hlf
        have h1 : s(u, w) = s(x, w₀) := heq_xy.trans (by rw [huniq y hxy])
        have h2 : s(dk.1.1, dk.1.2) = s(x, w₀) := by
          rcases Sym2.mem_iff.mp hx2 with h | h
          · rw [h, huniq dk.1.2 (h ▸ dk.2)]
          · rw [h, huniq dk.1.1 (h ▸ dk.2.symm), Sym2.eq_swap]
        exact heq_e (h1.trans h2.symm)
      have hz_close : ‖z - T.pos x‖ < G.d_vert / 2 := by
        obtain ⟨wk, hwk, hyk_seg, hek⟩ : ∃ wk, T.graph.Adj x wk ∧
            yk ∈ segment ℝ (T.pos x) (T.pos wk) ∧ s(dk.1.1, dk.1.2) = s(x, wk) := by
          rcases Sym2.mem_iff.mp hx2 with h | h
          · exact ⟨dk.1.2, h ▸ dk.2, h ▸ hyk_r, by rw [h]⟩
          · exact ⟨dk.1.1, h ▸ dk.2.symm, by rwa [segment_symm, h], by rw [h, Sym2.eq_swap]⟩
        have hne_yw : y ≠ wk := fun h ↦ heq_e (heq_xy.trans (by rw [h, hek]))
        have hle := norm_sub_le_of_close_adj_edges hnc G hxy hwk hne_yw
          (z := z) hz_xy hyk_seg (r := 2 * SP.P.δ) (by linarith [SP.P.hδ_pos])
          (by rw [sub_self, norm_zero]; linarith [SP.P.hδ_pos]) hzyk
        linarith only [hle, SP.P.hδ_ray, SP.P.hδ_pos]
      set d_xy := unitDir (T.pos x) (T.pos y)
      have hdxy_n : ‖d_xy‖ = 1 := norm_unitDir (fun h ↦ hxy.ne (hnc_raw.2.1 h))
      have hz_ray : ∃ t : ℝ, 0 ≤ t ∧ z - T.pos x = t • d_xy := by
        rcases hz_xy with ⟨a₁, b₁, _, hb₁, hab₁, hzeq⟩
        have hba : T.pos y - T.pos x = ‖T.pos y - T.pos x‖ • d_xy := sub_eq_norm_smul_unitDir _ _
        refine ⟨b₁ * ‖T.pos y - T.pos x‖, mul_nonneg hb₁ (norm_nonneg _), ?_⟩
        rw [← hzeq, ← smul_smul, ← hba, show a₁ = 1 - b₁ by linarith]; module
      obtain ⟨t_z, htz_nn, hz_disp⟩ := hz_ray
      have hx_on_k : T.pos x ∈ CT.chainSeg k := by
        rw [CT.chainSeg_eq_biUnion hnc k]
        refine Set.mem_iUnion₂.mpr ⟨rk, hrk, ?_⟩
        rcases Sym2.mem_iff.mp hx2 with h | h
        · exact h ▸ left_mem_segment ℝ _ _
        · exact h ▸ right_mem_segment ℝ _ _
      by_cases hsh_k : IsShavedChain CT B k
      · obtain ⟨p, hp, hsh_p⟩ := hsh_k
        have hx_leg : T.pos x ∈ segment ℝ (T.pos p.1) (T.pos p.2) := hsh_p.1 hx_on_k
        have hy_not_leg : T.pos y ∉ segment ℝ (T.pos p.1) (T.pos p.2) :=
          fun h ↦ hnot_leg_xy p hp ⟨hx_leg, h⟩
        set u_p := unitDir (T.pos p.1) (T.pos p.2)
        set n_p := -rot90 u_p
        have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ (spec.hB_struct p hp).1 (hnc_raw.2.1 h)
        have hu_n : ‖u_p‖ = 1 := norm_unitDir hp_pos_ne
        have hun : inner ℝ u_p n_p = 0 := by
          rw [show n_p = -rot90 u_p from rfl, inner_neg_right, inner_self_rot90, neg_zero]
        have hcr_ne : cross2 u_p d_xy ≠ 0 :=
          cross2_leg_ne_zero_of_not_mem hnc spec hp hxy hx_nl hx_leg hy_not_leg
        have hcr_in : inner ℝ d_xy (rot90 u_p) = cross2 u_p d_xy := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
            star_trivial, rot90_zero, rot90_one, cross2_eq]; ring
        have hshift_n : inner ℝ (z - T.pos (CT.vert k)) n_p = inner ℝ (z - T.pos x) n_p := by
          have h1 : T.pos x - T.pos (CT.vert k) = ‖T.pos x - T.pos (CT.vert k)‖ • u_p := by
            rcases hx_on_k with ⟨s₁, t₁, _, ht₁, hst₁, hveq⟩
            have hba : T.pos (CT.vert (finRotate m k)) - T.pos (CT.vert k) =
                ‖T.pos (CT.vert (finRotate m k)) - T.pos (CT.vert k)‖ • u_p := by
              conv_lhs => rw [sub_eq_norm_smul_unitDir]
              rw [(CT.chain_endpoints_dir hnc k).2, hsh_p.2]
            have h2 : T.pos x - T.pos (CT.vert k) =
                (t₁ * ‖T.pos (CT.vert (finRotate m k)) - T.pos (CT.vert k)‖) • u_p := by
              rw [← hveq, ← smul_smul, ← hba, show s₁ = 1 - t₁ by linarith]; module
            rw [h2, norm_smul, hu_n, mul_one,
              Real.norm_of_nonneg (mul_nonneg ht₁ (norm_nonneg _))]
          have h0 : inner ℝ (T.pos x - T.pos (CT.vert k)) n_p = 0 := by
            rw [h1, real_inner_smul_left, hun, mul_zero]
          have : z - T.pos (CT.vert k) = (z - T.pos x) + (T.pos x - T.pos (CT.vert k)) := by abel
          rw [this, inner_add_left, h0, add_zero]
        have hhb := shavedPoly_shaved_edge_height_bounds CT hmin hs SP hp hsh_p hzk
        rcases lt_or_gt_of_ne hcr_ne with hcr_neg | hcr_pos
        · have hpos_n : 0 < inner ℝ d_xy n_p := by
            rw [show n_p = -rot90 u_p from rfl, inner_neg_right, hcr_in]; linarith
          have hcr_xy_up : 0 < cross2 d_xy u_p := by rw [cross2_symm d_xy u_p]; linarith
          by_cases hve : CT.vert (finRotate m k) = x
          · have hnl_k0 : ¬ IsLeafVertex T (CT.vert k) :=
              not_isLeafVertex_of_isShavedChain CT hnc spec ⟨p, hp, hsh_p⟩
            have hh0 := ((shavedPoly_start_coords CT hmin hs SP k).2.2 hnl_k0).2.1 ⟨p, hp, hsh_p⟩
            have hh1 := ((shavedPoly_end_coords CT hmin hs SP k).2.2 (hve.symm ▸ hx_nl)).2.1
              ⟨p, hp, hsh_p⟩
            have hhn_eq : inner ℝ (z - T.pos (CT.vert k)) (CT.rightNormal k) = -SP.e₁ := by
              rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
              rcases hzk with ⟨s₀, t₀, _, _, hst₀, rfl⟩
              have hcomb : s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) -
                  T.pos (CT.vert k) = s₀ • (shavedPoly CT SP k - T.pos (CT.vert k)) +
                  t₀ • (shavedPoly CT SP (finRotate m k) - T.pos (CT.vert k)) := by
                calc _ = s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) -
                        (s₀ + t₀) • T.pos (CT.vert k) := by rw [hst₀, one_smul]
                  _ = _ := by module
              rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hh0, hh1,
                ← add_mul, hst₀, one_mul]
            rw [CornerTour.rightNormal_eq, hsh_p.2, show -rot90 (unitDir (T.pos p.1) (T.pos p.2)) =
              n_p from rfl, hshift_n, hz_disp, real_inner_smul_left] at hhn_eq
            nlinarith [SP.he₁_pos]
          · by_cases hvs : CT.vert k = x
            · have htz_le : t_z ≤ SP.P.η / 16 := by
                have hhi := hhb.2.1
                rw [show -rot90 (unitDir (T.pos p.1) (T.pos p.2)) = n_p from rfl, hshift_n,
                  hz_disp, real_inner_smul_left] at hhi
                have h1 := SP.hη_leg_edge_sin p hp x y hxy hx_leg hcr_ne
                have hsin_eq : inner ℝ d_xy n_p = |cross2 u_p d_xy| := by
                  rw [show n_p = -rot90 u_p from rfl, inner_neg_right, hcr_in, abs_of_neg hcr_neg]
                rw [hsin_eq] at hhi
                have h2 : t_z * |cross2 u_p d_xy| ≤ (SP.P.η / 16) * |cross2 u_p d_xy| := by
                  linarith only [hhi, h1, SP.he₁_pos]
                exact le_of_mul_le_mul_right h2 (abs_pos.mpr hcr_ne)
              have hs_z_le : inner ℝ (z - T.pos x) u_p ≤ SP.P.η / 16 := by
                rw [hz_disp, real_inner_smul_left]
                have h1 : inner ℝ d_xy u_p ≤ 1 := by
                  have := abs_real_inner_le_norm d_xy u_p
                  rw [hdxy_n, hu_n, mul_one] at this; exact (le_abs_self _).trans this
                nlinarith [SP.P.hη_pos]
              set d_in_k := unitDir (T.pos x) (T.pos (CT.dart k).1.1)
              have hadj_k : T.graph.Adj x (CT.dart k).1.1 := hvs ▸ (CT.dart k).2.symm
              have hdin_n : ‖d_in_k‖ = 1 := norm_unitDir (fun h ↦ hadj_k.ne (hnc_raw.2.1 h))
              have hcr_k_ne : cross2 d_in_k u_p ≠ 0 := by
                have h := corner_cross2_ne_zero CT (G := G) (hvs.symm ▸ hx_nl)
                rwa [hvs, hsh_p.2] at h
              have hck_pos : 0 < cross2 d_in_k u_p := by
                by_contra hle; push Not at hle
                have hneg : cross2 d_in_k u_p < 0 := lt_of_le_of_ne hle hcr_k_ne
                have hdin_ne : d_in_k ≠ u_p := fun h ↦ hneg.ne (h ▸ cross2_self u_p)
                have hmem_y : T.pos x + d_xy ∈ OpenWedge (T.pos x) d_in_k u_p := by
                  refine mem_openWedge_of_cross2_out hdin_n hu_n hdin_ne ?_ (fun h ↦ by linarith)
                  rw [add_sub_cancel_left]; exact hcr_xy_up
                have hvs' : (CT.dart k).1.2 = x := hvs
                have hccw_k : ccwNext T x (CT.dart k).1.1 = (nextDart T (CT.dart k)).1.2 := by
                  rw [nextDart_dst, hvs']
                have hadj_out : T.graph.Adj x (ccwNext T x (CT.dart k).1.1) := ccwNext_adj T hadj_k
                have hda1 : Complex.arg (planeToComplex d_in_k) =
                    dirAngle (T.pos x) (T.pos (CT.dart k).1.1) :=
                  (dirAngle_eq_arg_unitDir (fun h ↦ hadj_k.ne (hnc_raw.2.1 h))).symm
                have hda2 : Complex.arg (planeToComplex u_p) =
                    dirAngle (T.pos x) (T.pos (ccwNext T x (CT.dart k).1.1)) := by
                  rw [hccw_k, show u_p = unitDir (T.pos p.1) (T.pos p.2) from rfl, ← hsh_p.2,
                    CornerTour.chainDir_eq, hvs]
                  exact (dirAngle_eq_arg_unitDir
                    (fun h ↦ (hccw_k ▸ hadj_out).ne (hnc_raw.2.1 h))).symm
                have hda_y : dirAngle (T.pos x) (T.pos x + d_xy) =
                  dirAngle (T.pos x) (T.pos y) := by
                  have hne1 : T.pos x ≠ T.pos x + d_xy := fun h ↦ by
                    have h0 : d_xy = 0 := by
                      have : T.pos x + d_xy - T.pos x = 0 := by rw [← h, sub_self]
                      simpa using this
                    rw [h0, norm_zero] at hdxy_n; norm_num at hdxy_n
                  rw [dirAngle_eq_arg_unitDir hne1,
                    dirAngle_eq_arg_unitDir (fun h ↦ hxy.ne (hnc_raw.2.1 h))]
                  congr 2; rw [unitDir_eq, add_sub_cancel_left, hdxy_n, inv_one, one_smul]
                rw [mem_openWedge_iff, hda1, hda2, hda_y] at hmem_y
                rcases (ccwNext_eq_iff hnc hadj_k hadj_out).mp rfl with ⟨hall, _⟩ | ⟨_, hno⟩
                · exact hx_nl ((isLeafVertex_iff T x).mpr ⟨_, hadj_k, hall⟩)
                · exact hno y hxy hmem_y.2
              have hs0_ge : 2 * SP.P.η ≤ inner ℝ (shavedPoly CT SP k - T.pos x) u_p := by
                rw [shavedPoly_of_shaved_out CT SP ⟨p, hp, hsh_p⟩, hvs, add_sub_cancel_left,
                  hsh_p.2, inner_miterVec2_out_dir hu_n]
                have hle1 : |inner ℝ d_in_k u_p| ≤ 1 := by
                  calc |inner ℝ d_in_k u_p| ≤ ‖d_in_k‖ * ‖u_p‖ := abs_real_inner_le_norm _ _
                    _ = 1 := by rw [hdin_n, hu_n, mul_one]
                have hcr_le1 : cross2 d_in_k u_p ≤ 1 := by
                  have := cross2_le_norm_mul_norm d_in_k u_p
                  rw [hdin_n, hu_n, mul_one] at this; exact (le_abs_self _).trans this
                have he1_le : SP.e₁ ≤ SP.P.ε / 2 := by
                  have h1 := SP.he₁_sin
                  have h2 : SP.P.ε * G.s_sin ≤ SP.P.ε * 1 :=
                    mul_le_mul_of_nonneg_left G.hs_sin_le SP.P.hε_pos.le
                  linarith only [h1, h2, SP.he₁_pos]
                rw [le_div_iff₀ hck_pos]
                have hnum : SP.P.ε / 2 ≤ SP.P.ε + -SP.e₁ * inner ℝ d_in_k u_p := by
                  nlinarith [(abs_le.mp hle1).2, SP.he₁_pos]
                have hη_le : 2 * SP.P.η ≤ SP.P.ε / 2 := by linarith only [SP.P.hη_eps, SP.P.hη_pos]
                change 2 * SP.P.η * cross2 d_in_k u_p ≤ SP.P.ε + -SP.e₁ * inner ℝ d_in_k u_p
                nlinarith [SP.P.hη_pos, hcr_le1, hnum, hη_le]
              have hs1_ge : 2 * SP.P.η ≤
                  inner ℝ (shavedPoly CT SP (finRotate m k) - T.pos x) u_p := by
                have hL_ge : G.d_vert ≤ ‖T.pos (CT.vert (finRotate m k)) - T.pos x‖ :=
                  G.hvert (CT.vert (finRotate m k)) x
                    (fun h ↦ (CT.chain_endpoints_dir hnc k).1 (by rw [hvs, ← h]))
                have h16δ : 16 * SP.P.δ ≤ G.d_vert := by
                  have h1 := SP.P.hδ_sin
                  have h2 : G.d_vert * G.s_sin ≤ G.d_vert * 1 :=
                    mul_le_mul_of_nonneg_left G.hs_sin_le G.hd_vert.le
                  linarith only [h1, h2]
                have hη_lt_δ : SP.P.η < SP.P.δ / 2 := by
                  have hM1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
                  have hε_le : SP.P.ε ≤ SP.P.δ / 4 := by nlinarith [SP.P.hε_miter, SP.P.hε_pos]
                  linarith only [SP.P.hη_eps, hε_le, SP.P.hδ_pos]
                have hec := shavedPoly_end_coords CT hmin hs SP k
                rw [hvs, hsh_p.2] at hec
                by_cases hl1 : IsLeafVertex T (CT.vert (finRotate m k))
                · have hv_p2 : CT.vert (finRotate m k) = p.2 := by
                    have hv_in : T.pos (CT.vert (finRotate m k)) ∈
                        segment ℝ (T.pos p.1) (T.pos p.2) := hsh_p.1 (right_mem_segment ℝ _ _)
                    have hne1 := shaved_end_ne_p1 CT hnc spec hp hsh_p
                    by_contra hne2
                    have hv_op : T.pos (CT.vert (finRotate m k)) ∈
                        openSegment ℝ (T.pos p.1) (T.pos p.2) := by
                      rw [openSegment_eq_segment_sdiff hp_pos_ne]
                      exact ⟨hv_in, fun h ↦ h.elim (fun h ↦ hne1 (hnc_raw.2.1 h))
                        (fun h ↦ hne2 (hnc_raw.2.1 h))⟩
                    exact not_isLeafVertex_of_mem_openSegment hnc hp_pos_ne
                      (spec.hB_struct p hp).2.2.2 hv_op hl1
                  linarith only [(hec.1 p hp hv_p2).1, hL_ge, h16δ, hη_lt_δ, SP.P.hδ_pos]
                · linarith only [(abs_le.mp (hec.2.2 hl1).1).1, hL_ge, h16δ, hη_lt_δ, SP.P.hδ_pos]
              have hs_z_ge : 2 * SP.P.η ≤ inner ℝ (z - T.pos x) u_p := by
                rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
                rcases hzk with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
                have hcomb : s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) -
                    T.pos x = s₀ • (shavedPoly CT SP k - T.pos x) +
                    t₀ • (shavedPoly CT SP (finRotate m k) - T.pos x) := by
                  calc _ = s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) -
                          (s₀ + t₀) • T.pos x := by rw [hst₀, one_smul]
                    _ = _ := by module
                rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
                have h1 := mul_le_mul_of_nonneg_left hs0_ge hs₀
                have h2 := mul_le_mul_of_nonneg_left hs1_ge ht₀
                have h3 : s₀ * (2 * SP.P.η) + t₀ * (2 * SP.P.η) = 2 * SP.P.η := by
                  rw [← add_mul, hst₀, one_mul]
                linarith only [h1, h2, h3]
              linarith only [hs_z_ge, hs_z_le, SP.P.hη_pos]
            · have hrk' := Finset.mem_Icc.mp hrk
              obtain ⟨r₀, hr01, hr02, hx_r0⟩ :
                  ∃ r₀, 1 ≤ r₀ ∧ r₀ < CT.chainLen k ∧ (CT.chainDart k r₀).1.2 = x := by
                rcases Sym2.mem_iff.mp hx2 with h1 | h1
                · dsimp only [dk] at h1
                  rcases eq_or_lt_of_le hrk'.1 with rfl | hgt
                  · exfalso; apply hvs; change (CT.dart k).1.2 = x
                    rw [h1, CornerTour.chainDart_eq, Function.iterate_one, nextDart_src]
                  · refine ⟨rk - 1, by omega, by omega, ?_⟩
                    have hstep : (CT.chainDart k rk).1.1 = (CT.chainDart k (rk - 1)).1.2 := by
                      rw [CornerTour.chainDart_eq, show rk = (rk - 1) + 1 by omega,
                        Function.iterate_succ_apply', nextDart_src]; rfl
                    rw [← hstep, ← h1]
                · dsimp only [dk] at h1
                  rcases eq_or_lt_of_le hrk'.2 with hEq | hlt
                  · exfalso; apply hve; rw [h1, hEq, CornerTour.chainDart_eq, CT.chain_end k]; rfl
                  · exact ⟨rk, hrk'.1, hlt, h1.symm⟩
              set dv := CT.chainDart k r₀
              have hstr : IsStraightCorner T dv := CT.chain_mid_straight k r₀ hr01 hr02
              have hadj_in : T.graph.Adj x dv.1.1 := hx_r0 ▸ dv.2.symm
              have hdin : unitDir (T.pos x) (T.pos dv.1.1) = -u_p := by
                rw [← hx_r0, unitDir_symm, CT.chainDart_unitDir k hr01 hr02.le, hsh_p.2]
              have hdout : unitDir (T.pos x) (T.pos (ccwNext T x dv.1.1)) = u_p := by
                rw [isStraightCorner_iff, nextDart_dst, hx_r0] at hstr
                rw [hstr, hdin, neg_neg]
              have hne_u : (-u_p) ≠ u_p := fun h ↦ by
                have h0 : u_p = 0 := by
                  have h2 : (2 : ℝ) • u_p = 0 := by
                    rw [two_smul]
                    conv_lhs => lhs; rw [← neg_neg u_p, h]
                    exact neg_add_cancel _
                  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
                rw [h0, norm_zero] at hu_n; norm_num at hu_n
              have hmem_y : T.pos x + d_xy ∈ OpenWedge (T.pos x) (-u_p) u_p := by
                refine mem_openWedge_of_cross2_out (by rw [norm_neg]; exact hu_n) hu_n hne_u ?_
                  (fun h ↦ by
                    have : cross2 (-u_p) u_p = 0 := by simp only [cross2_eq, PiLp.neg_apply]; ring
                    linarith)
                rw [add_sub_cancel_left]; exact hcr_xy_up
              have hadj_out : T.graph.Adj x (ccwNext T x dv.1.1) := ccwNext_adj T hadj_in
              have hda1 : Complex.arg (planeToComplex (-u_p)) =
                  dirAngle (T.pos x) (T.pos dv.1.1) := by
                rw [← hdin]
                exact (dirAngle_eq_arg_unitDir (fun h ↦ hadj_in.ne (hnc_raw.2.1 h))).symm
              have hda2 : Complex.arg (planeToComplex u_p) =
                  dirAngle (T.pos x) (T.pos (ccwNext T x dv.1.1)) := by
                rw [← hdout]
                exact (dirAngle_eq_arg_unitDir (fun h ↦ hadj_out.ne (hnc_raw.2.1 h))).symm
              have hda_y : dirAngle (T.pos x) (T.pos x + d_xy) = dirAngle (T.pos x) (T.pos y) := by
                have hne1 : T.pos x ≠ T.pos x + d_xy := fun h ↦ by
                  have h0 : d_xy = 0 := by
                    have : T.pos x + d_xy - T.pos x = 0 := by rw [← h, sub_self]
                    simpa using this
                  rw [h0, norm_zero] at hdxy_n; norm_num at hdxy_n
                rw [dirAngle_eq_arg_unitDir hne1,
                  dirAngle_eq_arg_unitDir (fun h ↦ hxy.ne (hnc_raw.2.1 h))]
                congr 2; rw [unitDir_eq, add_sub_cancel_left, hdxy_n, inv_one, one_smul]
              rw [mem_openWedge_iff, hda1, hda2, hda_y] at hmem_y
              rcases (ccwNext_eq_iff hnc hadj_in hadj_out).mp rfl with ⟨hall, _⟩ | ⟨_, hno⟩
              · exact hx_nl ((isLeafVertex_iff T x).mpr ⟨_, hadj_in, hall⟩)
              · exact hno y hxy hmem_y.2
        · have hcl := hclear_x p hp hx_leg (by linarith)
          have hlo := hhb.1
          rw [show -rot90 (unitDir (T.pos p.1) (T.pos p.2)) = n_p from rfl, hshift_n,
            show n_p = -rot90 u_p from rfl, inner_neg_right] at hlo
          linarith [SP.he₁_pos]
      · have hht_k := shavedPoly_nonshaved_height_ge_eta CT hmin hs SP hsh_k hx_nl hx_on_k
          hzk hz_close
        have htz_ge : SP.P.η ≤ t_z := by
          have hnorm : ‖z - T.pos x‖ = t_z := by
            rw [hz_disp, norm_smul, hdxy_n, mul_one, Real.norm_of_nonneg htz_nn]
          have h1 := abs_real_inner_le_norm (z - T.pos x) (CT.rightNormal k)
          rw [CT.norm_rightNormal hnc k, mul_one, hnorm] at h1
          exact hht_k.trans ((le_abs_self _).trans h1)
        have htz_pos : 0 < t_z := lt_of_lt_of_le SP.P.hη_pos htz_ge
        have hloc :=
          shavedPoly_nonshaved_edge_local CT hmin hs SP hsh_k hx_nl hrk hx2 hzk hz_close
        rcases hloc with ⟨dj, hdj_v, _, hzw⟩ | ⟨p, hp, hx_leg, hslab, _⟩
        · have hua_adj : T.graph.Adj x dj.1.1 := hdj_v ▸ dj.2.symm
          have hub_adj : T.graph.Adj x (ccwNext T x dj.1.1) := ccwNext_adj T hua_adj
          have hda1 : Complex.arg (planeToComplex (unitDir (T.pos x) (T.pos dj.1.1))) =
              dirAngle (T.pos x) (T.pos dj.1.1) :=
            (dirAngle_eq_arg_unitDir (fun h ↦ hua_adj.ne (hnc_raw.2.1 h))).symm
          have hda2 : Complex.arg (planeToComplex
                (unitDir (T.pos x) (T.pos (ccwNext T x dj.1.1)))) =
              dirAngle (T.pos x) (T.pos (ccwNext T x dj.1.1)) :=
            (dirAngle_eq_arg_unitDir (fun h ↦ hub_adj.ne (hnc_raw.2.1 h))).symm
          have hda_z : dirAngle (T.pos x) z = dirAngle (T.pos x) (T.pos y) := by
            have hz_ne : T.pos x ≠ z := fun h ↦ by
              have : t_z • d_xy = 0 := by rw [← hz_disp, ← h, sub_self]
              rcases smul_eq_zero.mp this with h0 | h0
              · linarith
              · rw [h0, norm_zero] at hdxy_n; norm_num at hdxy_n
            rw [dirAngle_eq_arg_unitDir hz_ne,
              dirAngle_eq_arg_unitDir (fun h ↦ hxy.ne (hnc_raw.2.1 h))]
            congr 2; rw [unitDir_eq, hz_disp, norm_smul, hdxy_n, mul_one,
              Real.norm_of_nonneg htz_nn, smul_smul, inv_mul_cancel₀ htz_pos.ne', one_smul]
          rw [mem_openWedge_iff, hda1, hda2, hda_z] at hzw
          rcases (ccwNext_eq_iff hnc hua_adj hub_adj).mp rfl with ⟨hall, _⟩ | ⟨_, hno⟩
          · exact hx_nl ((isLeafVertex_iff T x).mpr ⟨_, hua_adj, hall⟩)
          · exact hno y hxy hzw.2
        · set u_p := unitDir (T.pos p.1) (T.pos p.2)
          have hcr_in : inner ℝ d_xy (rot90 u_p) = cross2 u_p d_xy := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
              star_trivial, rot90_zero, rot90_one, cross2_eq]; ring
          have hy_not_leg : T.pos y ∉ segment ℝ (T.pos p.1) (T.pos p.2) :=
            fun h ↦ hnot_leg_xy p hp ⟨hx_leg, h⟩
          have hcr_ne : cross2 u_p d_xy ≠ 0 :=
            cross2_leg_ne_zero_of_not_mem hnc spec hp hxy hx_nl hx_leg hy_not_leg
          have habs_z : |inner ℝ (z - T.pos x) (-rot90 u_p)| = t_z * |cross2 u_p d_xy| := by
            rw [hz_disp, real_inner_smul_left, inner_neg_right, hcr_in, abs_mul, abs_neg,
              abs_of_nonneg htz_nn]
          have h1 := SP.hη_leg_edge_sin p hp x y hxy hx_leg hcr_ne
          have h2 : SP.P.η * |cross2 u_p d_xy| ≤ t_z * |cross2 u_p d_xy| :=
            mul_le_mul_of_nonneg_right htz_ge (abs_nonneg _)
          linarith only [hslab, habs_z, h1, h2, SP.he₁_pos, SP.hη_leg_pos p hp]

end EdgeDisjointness

end Papers.arxiv_2303_04350
