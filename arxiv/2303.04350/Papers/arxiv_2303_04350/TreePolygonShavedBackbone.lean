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
public import Papers.arxiv_2303_04350.TreePolygonShavedHelpers

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shaved Polygon Backbone Disjointness and Rightmost Enclosure (`arXiv:2303.04350`, Section 4)

This module proves boundary disjointness for the shifted leg backbones and leaf taps of the shaved
offset polygon `shavedPoly CT SP`, together with enclosure of the rightmost vertex `G.v₀`:

* `shavedPoly_disjoint_leg_backbone`: disjointness of each shifted leg backbone `S_p'` from
  `(shavedPoly CT SP).boundary ℝ`.
* `shavedPoly_disjoint_leaf_tap`: disjointness of each leaf tap at `p.2` from
  `(shavedPoly CT SP).boundary ℝ`.
* `shavedPoly_rightmost_mem_filledHull`: when the unique rightmost vertex `G.v₀` lies off every
  shaved leg segment `S_p` (`p ∈ B`) and off `(shavedPoly CT SP).boundary ℝ`, `T.pos G.v₀` lies in
  `TauCeti.filledHull ((shavedPoly CT SP).boundary ℝ)`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

/-! ### Disjointness of Leg Backbones and Leaf Taps -/

section BackboneDisjointness

/-- The shifted leg backbone `S_p' = segment (p.1 + 2 e₁ (-n_p)) (p.2 + 2 e₁ (-n_p))` is completely
disjoint from `(shavedPoly CT SP).boundary ℝ`. -/
theorem shavedPoly_disjoint_leg_backbone {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {p : V × V} (hp : p ∈ B) :
    let n_p := -rot90 (unitDir (T.pos p.1) (T.pos p.2))
    Disjoint (segment ℝ (T.pos p.1 + (2 * SP.e₁) • (-n_p)) (T.pos p.2 + (2 * SP.e₁) • (-n_p)))
      ((shavedPoly CT SP).boundary ℝ) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  obtain ⟨hp_ne, ⟨w_l, hpl, huniq_l⟩, ⟨w₁, w₂, hw₁, hw₂, hw12⟩, hseg_sub⟩ := spec.hB_struct p hp
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ hp_ne (hnc_raw.2.1 h)
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  set n_p := -rot90 u_p
  set L_p := ‖T.pos p.2 - T.pos p.1‖
  have hu_n : ‖u_p‖ = 1 := norm_unitDir hp_pos_ne
  have hn_n : ‖n_p‖ = 1 := by rw [show n_p = -rot90 u_p from rfl, norm_neg, norm_rot90, hu_n]
  have hun : inner ℝ u_p n_p = 0 := by
    rw [show n_p = -rot90 u_p from rfl, inner_neg_right, inner_self_rot90, neg_zero]
  have hnn : inner ℝ n_p n_p = 1 := by rw [real_inner_self_eq_norm_sq, hn_n, one_pow]
  have h2e1_lt_η : 2 * SP.e₁ ≤ SP.P.η / 8 := by
    have h1 := SP.hη_leg_eta_sin p hp
    have h2 : SP.P.η * G.s_sin ≤ SP.P.η * 1 :=
      mul_le_mul_of_nonneg_left G.hs_sin_le SP.P.hη_pos.le
    linarith only [h1, h2, SP.hη_leg_pos p hp]
  have hη_lt_δ : SP.P.η < SP.P.δ / 2 := by
    have hM1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
    have hε_le : SP.P.ε ≤ SP.P.δ / 4 := by nlinarith [SP.P.hε_miter, SP.P.hε_pos]
    linarith only [SP.P.hη_eps, hε_le, SP.P.hδ_pos]
  rw [Set.disjoint_left]
  intro z hz_bb hz_bd
  rcases hz_bb with ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩
  set y₀ := a₀ • T.pos p.1 + b₀ • T.pos p.2
  have hy₀_leg : y₀ ∈ segment ℝ (T.pos p.1) (T.pos p.2) := ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩
  set z := a₀ • (T.pos p.1 + (2 * SP.e₁) • (-n_p)) + b₀ • (T.pos p.2 + (2 * SP.e₁) • (-n_p))
  have hz_eq : z = y₀ + (2 * SP.e₁) • (-n_p) := by
    dsimp only [z, y₀]
    calc _ = (a₀ • T.pos p.1 + b₀ • T.pos p.2) + (a₀ + b₀) • ((2 * SP.e₁) • (-n_p)) := by module
      _ = _ := by rw [hab₀, one_smul]
  have hzy₀_norm : ‖z - y₀‖ = 2 * SP.e₁ := by
    rw [hz_eq, add_sub_cancel_left, norm_smul, norm_neg, hn_n, mul_one,
      Real.norm_of_nonneg (by linarith [SP.he₁_pos])]
  have hy₀_disp : y₀ - T.pos p.1 = (b₀ * L_p) • u_p := by
    have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
    dsimp only [y₀]; rw [← smul_smul, ← hba, show a₀ = 1 - b₀ by linarith]; module
  have hz_x : inner ℝ (z - T.pos p.1) u_p = b₀ * L_p := by
    rw [hz_eq, show y₀ + (2 * SP.e₁) • (-n_p) - T.pos p.1 =
      (y₀ - T.pos p.1) + (2 * SP.e₁) • (-n_p) by abel, hy₀_disp, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow,
      mul_one, inner_neg_left, real_inner_comm, hun, neg_zero, mul_zero, add_zero]
  have hz_x_nn : 0 ≤ inner ℝ (z - T.pos p.1) u_p := by
    rw [hz_x]; exact mul_nonneg hb₀ (norm_nonneg _)
  have hz_x_le : inner ℝ (z - T.pos p.1) u_p ≤ L_p := by
    rw [hz_x]; nlinarith [norm_nonneg (T.pos p.2 - T.pos p.1)]
  have hz_n : inner ℝ (z - T.pos p.1) n_p = -(2 * SP.e₁) := by
    rw [hz_eq, show y₀ + (2 * SP.e₁) • (-n_p) - T.pos p.1 =
      (y₀ - T.pos p.1) + (2 * SP.e₁) • (-n_p) by abel, hy₀_disp, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hun, mul_zero, zero_add, inner_neg_left, hnn]
    ring
  rcases Set.mem_iUnion.mp hz_bd with ⟨k, hzk⟩
  -- Case 1: `k` is shaved for some `q ∈ B`:
  by_cases hsh_k : IsShavedChain CT B k
  · obtain ⟨q, hq, hsh_q⟩ := hsh_k
    by_cases hqp : q = p
    · rcases hqp.symm with rfl
      have hlo := (shavedPoly_shaved_edge_height_bounds CT hmin hs SP hp hsh_q hzk).1
      have hshift : inner ℝ (z - T.pos (CT.vert k)) n_p = inner ℝ (z - T.pos p.1) n_p := by
        rcases hsh_q.1 (left_mem_segment ℝ _ _) with ⟨s₁, t₁, _, _, hst₁, hveq⟩
        have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
        have h1 : T.pos (CT.vert k) - T.pos p.1 = (t₁ * L_p) • u_p := by
          rw [← hveq, ← smul_smul, ← hba, show s₁ = 1 - t₁ by linarith]; module
        have h0 : inner ℝ (T.pos (CT.vert k) - T.pos p.1) n_p = 0 := by
          rw [h1, real_inner_smul_left, hun, mul_zero]
        have : z - T.pos (CT.vert k) = (z - T.pos p.1) - (T.pos (CT.vert k) - T.pos p.1) := by abel
        rw [this, inner_sub_left, h0, sub_zero]
      rw [hshift, hz_n] at hlo; linarith [SP.he₁_pos]
    · obtain ⟨yk, hyk, hzyk⟩ :=
        mem_closedThickening_iff.mp (shavedPoly_edge_subset_thickening CT SP k hzk)
      obtain ⟨a, b, hab, ha_p, hb_p, hy₀_ab⟩ := exists_leg_edge_mem CT hnc spec hp hy₀_leg
      rw [CT.chainSeg_eq_biUnion hnc k] at hyk
      simp only [Set.mem_iUnion, exists_prop] at hyk
      obtain ⟨rk, hrk, hyk_r⟩ := hyk
      set dk := CT.chainDart k rk
      have hdisj_e : ∀ v : V, ¬(v ∈ s(a, b) ∧ v ∈ s(dk.1.1, dk.1.2)) := by
        intro v ⟨hv1, hv2⟩
        have hv_p : T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
          rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> assumption
        have hv_q : T.pos v ∈ segment ℝ (T.pos q.1) (T.pos q.2) := by
          have hsub_rk : segment ℝ (T.pos dk.1.1) (T.pos dk.1.2) ⊆ CT.chainSeg k := by
            rw [CT.chainSeg_eq_biUnion hnc k]
            exact fun w hw ↦ Set.mem_iUnion₂.mpr ⟨rk, hrk, hw⟩
          rcases Sym2.mem_iff.mp hv2 with rfl | rfl
          · exact hsh_q.1 (hsub_rk (left_mem_segment ℝ _ _))
          · exact hsh_q.1 (hsub_rk (right_mem_segment ℝ _ _))
        exact Set.disjoint_left.mp (spec.hB_disj q hq p hp hqp) hv_q hv_p
      have hsep := G.hsep s(a, b) ((SimpleGraph.mem_edgeSet ..).mpr hab)
        s(dk.1.1, dk.1.2) ((SimpleGraph.mem_edgeSet ..).mpr dk.2) hdisj_e
        y₀ (by rw [GeometricTree.sym2Segment_mk]; exact hy₀_ab)
        yk (by rw [GeometricTree.sym2Segment_mk]; exact hyk_r)
      have htri : ‖y₀ - yk‖ ≤ ‖z - y₀‖ + ‖z - yk‖ := by
        have : y₀ - yk = (z - yk) - (z - y₀) := by abel
        rw [this]; linarith [norm_sub_le (z - yk) (z - y₀)]
      linarith [SP.P.hδ_sep, SP.P.hδ_pos]
  -- Case 2: `k` is NOT shaved:
  obtain ⟨yk, hyk, hzyk⟩ :=
    mem_closedThickening_iff.mp (shavedPoly_edge_subset_thickening CT SP k hzk)
  obtain ⟨a, b, hab, ha_p, hb_p, hy₀_ab⟩ := exists_leg_edge_mem CT hnc spec hp hy₀_leg
  rw [CT.chainSeg_eq_biUnion hnc k] at hyk
  simp only [Set.mem_iUnion, exists_prop] at hyk
  obtain ⟨rk, hrk, hyk_r⟩ := hyk
  set dk := CT.chainDart k rk
  have hy0k : ‖y₀ - yk‖ < 4 * SP.P.δ := by
    have : y₀ - yk = (z - yk) - (z - y₀) := by abel
    rw [this]; linarith [norm_sub_le (z - yk) (z - y₀), SP.P.hδ_pos]
  by_cases hdisj_e : ∀ v : V, ¬(v ∈ s(a, b) ∧ v ∈ s(dk.1.1, dk.1.2))
  · have hsep := G.hsep s(a, b) ((SimpleGraph.mem_edgeSet ..).mpr hab)
      s(dk.1.1, dk.1.2) ((SimpleGraph.mem_edgeSet ..).mpr dk.2) hdisj_e
      y₀ (by rw [GeometricTree.sym2Segment_mk]; exact hy₀_ab)
      yk (by rw [GeometricTree.sym2Segment_mk]; exact hyk_r)
    linarith [SP.P.hδ_sep, SP.P.hδ_pos]
  · by_cases heq_e : s(a, b) = s(dk.1.1, dk.1.2)
    · have ha_dk : T.pos dk.1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
        rcases Sym2.mem_iff.mp (heq_e ▸ Sym2.mem_mk_left dk.1.1 dk.1.2) with h | h <;> rwa [h]
      have hb_dk : T.pos dk.1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
        rcases Sym2.mem_iff.mp (heq_e ▸ Sym2.mem_mk_right dk.1.1 dk.1.2) with h | h <;> rwa [h]
      have hsub_k := chainSeg_subset_leg_of_dart CT hnc spec hp k rk
        (Finset.mem_Icc.mp hrk).1 (Finset.mem_Icc.mp hrk).2 ha_dk hb_dk
      have hgt := shavedPoly_return_leg_height_gt CT hmin hs SP hp hsub_k hsh_k hzk hz_x_le
      have : inner ℝ (z - T.pos p.1) (rot90 u_p) = 2 * SP.e₁ := by
        have h1 : rot90 u_p = -n_p := by rw [show n_p = -rot90 u_p from rfl, neg_neg]
        rw [h1, inner_neg_right, hz_n, neg_neg]
      linarith [SP.he₁_pos]
    · push Not at hdisj_e; obtain ⟨v, hv1, hv2⟩ := hdisj_e
      have hv_leg : T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
        rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> assumption
      have hv_nl : ¬ IsLeafVertex T v := by
        intro hlf; obtain ⟨w₀, _, huniq⟩ := (isLeafVertex_iff T v).mp hlf
        have h1 : s(a, b) = s(v, w₀) := by
          rcases Sym2.mem_iff.mp hv1 with rfl | rfl
          · rw [huniq b hab]
          · rw [huniq a hab.symm, Sym2.eq_swap]
        have h2 : s(dk.1.1, dk.1.2) = s(v, w₀) := by
          rcases Sym2.mem_iff.mp hv2 with rfl | rfl
          · rw [huniq dk.1.2 dk.2]
          · rw [huniq dk.1.1 dk.2.symm, Sym2.eq_swap]
        exact heq_e (h1.trans h2.symm)
      have hv_ne2 : v ≠ p.2 := fun hEq ↦
        hv_nl (hEq.symm ▸ (isLeafVertex_iff T p.2).mpr ⟨w_l, hpl, huniq_l⟩)
      -- Show `‖z - T.pos v‖ < G.d_vert / 2` via `norm_sub_le_of_close_adj_edges` + `SP.P.hδ_ray`:
      have hz_close : ‖z - T.pos v‖ < G.d_vert / 2 := by
        obtain ⟨wa, hwa, hy0_seg, hea⟩ : ∃ wa, T.graph.Adj v wa ∧
            y₀ ∈ segment ℝ (T.pos v) (T.pos wa) ∧ s(a, b) = s(v, wa) := by
          rcases Sym2.mem_iff.mp hv1 with h | h
          · exact ⟨b, h ▸ hab, h ▸ hy₀_ab, by rw [h]⟩
          · exact ⟨a, h ▸ hab.symm, h ▸ (segment_symm ℝ (T.pos a) (T.pos b) ▸ hy₀_ab),
              by rw [h, Sym2.eq_swap]⟩
        obtain ⟨wk, hwk, hyk_seg, hek⟩ : ∃ wk, T.graph.Adj v wk ∧
            yk ∈ segment ℝ (T.pos v) (T.pos wk) ∧ s(dk.1.1, dk.1.2) = s(v, wk) := by
          rcases Sym2.mem_iff.mp hv2 with h | h
          · exact ⟨dk.1.2, h ▸ dk.2, h ▸ hyk_r, by rw [h]⟩
          · exact ⟨dk.1.1, h ▸ dk.2.symm,
              h ▸ (segment_symm ℝ (T.pos dk.1.1) (T.pos dk.1.2) ▸ hyk_r),
              by rw [h, Sym2.eq_swap]⟩
        have hw_ne : wa ≠ wk := fun h ↦ heq_e (hea.trans (by rw [h, hek]))
        have hray := norm_sub_le_of_close_adj_edges hnc G hwa hwk hw_ne hy0_seg hyk_seg
          (r := 2 * SP.P.δ) (by linarith [SP.P.hδ_pos])
          (by linarith [hzy₀_norm, h2e1_lt_η, hη_lt_δ, SP.P.hδ_pos]) hzyk
        linarith only [hray, SP.P.hδ_ray, SP.P.hδ_pos]
      have hvn_shift : inner ℝ (z - T.pos v) n_p = -(2 * SP.e₁) := by
        rcases hv_leg with ⟨sv, tv, _, _, hst, hveq⟩
        have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
        have h1 : T.pos v - T.pos p.1 = (tv * L_p) • u_p := by
          rw [← hveq, ← smul_smul, ← hba, show sv = 1 - tv by linarith]; module
        have h0 : inner ℝ (T.pos v - T.pos p.1) n_p = 0 := by
          rw [h1, real_inner_smul_left, hun, mul_zero]
        have : z - T.pos v = (z - T.pos p.1) - (T.pos v - T.pos p.1) := by abel
        rw [this, inner_sub_left, h0, sub_zero, hz_n]
      have hloc := shavedPoly_nonshaved_edge_local CT hmin hs SP hsh_k hv_nl hrk hv2 hzk hz_close
      rcases hloc with ⟨dj, hdj_v, hdj_role, hzw⟩ | ⟨q, hq, hv_q, hslab, _⟩
      · -- OpenWedge case!
        have hv_on_k : T.pos v ∈ CT.chainSeg k := by
          rw [CT.chainSeg_eq_biUnion hnc k]
          refine Set.mem_iUnion₂.mpr ⟨rk, hrk, ?_⟩
          rcases Sym2.mem_iff.mp hv2 with rfl | rfl
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
        have hht_k := shavedPoly_nonshaved_height_ge_eta CT hmin hs SP hsh_k hv_nl hv_on_k
          hzk hz_close
        have hzv_norm : SP.P.η ≤ ‖z - T.pos v‖ :=
          hht_k.trans (by
            have h1 := abs_real_inner_le_norm (z - T.pos v) (CT.rightNormal k)
            rw [CT.norm_rightNormal hnc k, mul_one] at h1
            exact (le_abs_self _).trans h1)
        set s_c := inner ℝ (z - T.pos v) u_p
        have hdecomp : z - T.pos v = s_c • u_p + (-(2 * SP.e₁)) • n_p := by
          have hu2 : u_p 0 ^ 2 + u_p 1 ^ 2 = 1 := by
            have h := EuclideanSpace.norm_sq_eq u_p; rw [hu_n, one_pow, Fin.sum_univ_two] at h
            simpa only [Real.norm_eq_abs, sq_abs] using h.symm
          have hn0 : n_p 0 = u_p 1 := by
            change (-rot90 u_p) 0 = u_p 1; rw [PiLp.neg_apply, rot90_zero, neg_neg]
          have hn1 : n_p 1 = -u_p 0 := by
            change (-rot90 u_p) 1 = -u_p 0; rw [PiLp.neg_apply, rot90_one]
          rw [← hvn_shift]
          apply pt_ext
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s_c,
              EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
              hn0, hn1]
            linear_combination -(z - T.pos v) 0 * hu2
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s_c,
              EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
              hn0, hn1]
            linear_combination -(z - T.pos v) 1 * hu2
        have hs_abs_ge : 3 * SP.P.η / 4 ≤ |s_c| := by
          have hnorm_le : ‖z - T.pos v‖ ≤ |s_c| + 2 * SP.e₁ := by
            calc ‖z - T.pos v‖ = ‖s_c • u_p + (-(2 * SP.e₁)) • n_p‖ := by rw [hdecomp]
              _ ≤ ‖s_c • u_p‖ + ‖(-(2 * SP.e₁)) • n_p‖ := norm_add_le _ _
              _ = |s_c| + 2 * SP.e₁ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
                    abs_of_pos (show (0 : ℝ) < 2 * SP.e₁ by linarith only [SP.he₁_pos]),
                    hu_n, hn_n, mul_one, mul_one]
          linarith only [hzv_norm, hnorm_le, h2e1_lt_η, SP.P.hη_pos]
        have hs_ne : s_c ≠ 0 := abs_pos.mp (by linarith only [hs_abs_ge, SP.P.hη_pos])
        have hv1_of_sneg : s_c < 0 → v ≠ p.1 := fun hs_neg hv1 ↦ by
          dsimp only [s_c] at hs_neg; rw [hv1] at hs_neg; linarith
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
        have hex_fwd : ∃ w, T.graph.Adj v w ∧ unitDir (T.pos v) (T.pos w) = u_p :=
          exists_leg_nbr_toward hnc hp_ne hseg_sub hv_leg hv_ne2
        have hex_bwd : v ≠ p.1 → ∃ w, T.graph.Adj v w ∧ unitDir (T.pos v) (T.pos w) = -u_p := by
          intro hv1
          obtain ⟨w, hvw, hdir⟩ := exists_leg_nbr_toward hnc hp_ne.symm
            (by rwa [segment_symm]) (by rwa [segment_symm]) hv1
          exact ⟨w, hvw, hdir.trans (unitDir_symm _ _)⟩
        have hno_nbr : ∀ w, T.graph.Adj v w →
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
        have hcr_up_z : cross2 u_p (z - T.pos v) = 2 * SP.e₁ := by
          rw [hdecomp]
          have h1 : cross2 u_p n_p = -1 := by
            have hu2 : u_p 0 ^ 2 + u_p 1 ^ 2 = 1 := by
              have h := EuclideanSpace.norm_sq_eq u_p; rw [hu_n, one_pow, Fin.sum_univ_two] at h
              simpa only [Real.norm_eq_abs, sq_abs] using h.symm
            rw [cross2_eq, show n_p = -rot90 u_p from rfl, PiLp.neg_apply, PiLp.neg_apply,
              rot90_zero, rot90_one]
            linarith only [hu2]
          have : cross2 u_p (s_c • u_p + (-(2 * SP.e₁)) • n_p) =
              (-(2 * SP.e₁)) * cross2 u_p n_p := by
            simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [this, h1]; ring
        have hdir_not_leg : CT.chainDir k ≠ u_p ∧ CT.chainDir k ≠ -u_p := by
          constructor
          · intro hEq
            have ha_mem : T.pos dk.1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
              rcases Sym2.mem_iff.mp hv2 with h | h
              · exact h ▸ hv_leg
              · have hd_opp : unitDir (T.pos v) (T.pos dk.1.1) = -u_p := by
                  rw [h, unitDir_symm, CT.chainDart_unitDir k (Finset.mem_Icc.mp hrk).1
                    (Finset.mem_Icc.mp hrk).2, hEq]
                -- Backward direction from `v` along `-u_p` stays on `segment p.1 p.2`:
                have hvw : T.graph.Adj v dk.1.1 := h ▸ dk.2.symm
                by_cases hv1 : v = p.1
                · subst hv1; by_contra hnot
                  have hcol : orient2 (T.pos p.1) (T.pos p.2) (T.pos dk.1.1) = 0 := by
                    have hcr : cross2 (T.pos p.2 - T.pos p.1) (T.pos dk.1.1 - T.pos p.1) = 0 := by
                      rw [sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos p.2),
                        sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos dk.1.1), hd_opp]
                      simp [cross2_eq]; ring
                    simpa only [orient2_eq, cross2_eq, PiLp.sub_apply] using hcr
                  exact spec.hB_noncol p hp dk.1.1 hvw hnot hcol
                · rcases hv_leg with ⟨sv, tv, hsv, htv, hsvtv, hv_eq⟩
                  have hdw_pos : 0 < ‖T.pos dk.1.1 - T.pos v‖ :=
                    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h' ↦ hvw.ne' (hnc_raw.2.1 h')))
                  have hLp_pos : 0 < L_p := norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)
                  set lam := ‖T.pos dk.1.1 - T.pos v‖ / L_p
                  have hlam_pos : 0 < lam := div_pos hdw_pos hLp_pos
                  have hw_expr : T.pos dk.1.1 =
                      (sv + lam) • T.pos p.1 + (tv - lam) • T.pos p.2 := by
                    have h2 : T.pos dk.1.1 - T.pos v = lam • (T.pos p.1 - T.pos p.2) := by
                      conv_lhs => rw [sub_eq_norm_smul_unitDir (T.pos v) (T.pos dk.1.1)]
                      conv_rhs => rw [sub_eq_norm_smul_unitDir (T.pos p.2) (T.pos p.1)]
                      rw [hd_opp, unitDir_symm, smul_smul, norm_sub_rev (T.pos p.1) (T.pos p.2)]
                      congr 1; exact (div_mul_cancel₀ _ hLp_pos.ne').symm
                    have h3 : T.pos dk.1.1 = T.pos v + (T.pos dk.1.1 - T.pos v) := by abel
                    rw [h3, h2, ← hv_eq]; module
                  have hlam_le : lam ≤ tv := by
                    by_contra hgt; push Not at hgt
                    have htv_pos : 0 < tv := by
                      rcases eq_or_lt_of_le htv with rfl | hp'
                      · exfalso; have : sv = 1 := by linarith
                        subst this; simp only [one_smul, zero_smul, add_zero] at hv_eq
                        exact hv1 (hnc_raw.2.1 hv_eq.symm)
                      · exact hp'
                    have hp1_op : T.pos p.1 ∈ openSegment ℝ (T.pos v) (T.pos dk.1.1) := by
                      refine ⟨1 - tv / lam, tv / lam,
                        by rw [sub_pos, div_lt_one hlam_pos]; exact hgt,
                        div_pos htv_pos hlam_pos, by ring, ?_⟩
                      rw [← hv_eq, hw_expr]
                      have hinv : (tv / lam) * lam = tv := div_mul_cancel₀ tv hlam_pos.ne'
                      rw [show sv = 1 - tv by linarith]
                      apply pt_ext <;>
                      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                        linear_combination (T.pos p.1 _ - T.pos p.2 _) * hinv
                    exact noncrossing_pos_notMem_openSegment hnc hvw hp1_op
                  exact ⟨sv + lam, tv - lam, by linarith, by linarith, by linarith, hw_expr.symm⟩
            have hb_mem : T.pos dk.1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
              rcases Sym2.mem_iff.mp hv2 with h | h
              · have hd_fwd : unitDir (T.pos v) (T.pos dk.1.2) = u_p := by
                  rw [h, CT.chainDart_unitDir k (Finset.mem_Icc.mp hrk).1
                    (Finset.mem_Icc.mp hrk).2, hEq]
                have hvw : T.graph.Adj v dk.1.2 := h ▸ dk.2
                rcases hv_leg with ⟨sv, tv, hsv, htv, hsvtv, hv_eq⟩
                have hdw_pos : 0 < ‖T.pos dk.1.2 - T.pos v‖ :=
                  norm_pos_iff.mpr (sub_ne_zero.mpr (fun h' ↦ hvw.ne' (hnc_raw.2.1 h')))
                have hLp_pos : 0 < L_p := norm_pos_iff.mpr (sub_ne_zero.mpr hp_pos_ne.symm)
                set lam := ‖T.pos dk.1.2 - T.pos v‖ / L_p
                have hlam_pos : 0 < lam := div_pos hdw_pos hLp_pos
                have hw_expr : T.pos dk.1.2 =
                    (sv - lam) • T.pos p.1 + (tv + lam) • T.pos p.2 := by
                  have h2 : T.pos dk.1.2 - T.pos v = lam • (T.pos p.2 - T.pos p.1) := by
                    conv_lhs => rw [sub_eq_norm_smul_unitDir (T.pos v) (T.pos dk.1.2)]
                    conv_rhs => rw [sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos p.2)]
                    rw [hd_fwd, smul_smul]
                    congr 1; exact (div_mul_cancel₀ _ hLp_pos.ne').symm
                  have h3 : T.pos dk.1.2 = T.pos v + (T.pos dk.1.2 - T.pos v) := by abel
                  rw [h3, h2, ← hv_eq]; module
                have hlam_le : lam ≤ sv := by
                  by_contra hgt; push Not at hgt
                  have hsv_pos : 0 < sv := by
                    rcases eq_or_lt_of_le hsv with rfl | hp'
                    · exfalso; have : tv = 1 := by linarith
                      subst this; simp only [zero_smul, one_smul, zero_add] at hv_eq
                      exact hv_ne2 (hnc_raw.2.1 hv_eq.symm)
                    · exact hp'
                  have hp2_op : T.pos p.2 ∈ openSegment ℝ (T.pos v) (T.pos dk.1.2) := by
                    refine ⟨1 - sv / lam, sv / lam,
                      by rw [sub_pos, div_lt_one hlam_pos]; exact hgt,
                      div_pos hsv_pos hlam_pos, by ring, ?_⟩
                    rw [← hv_eq, hw_expr]
                    have hinv : (sv / lam) * lam = sv := div_mul_cancel₀ sv hlam_pos.ne'
                    rw [show tv = 1 - sv by linarith]
                    apply pt_ext <;>
                    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                      linear_combination (T.pos p.2 _ - T.pos p.1 _) * hinv
                  exact noncrossing_pos_notMem_openSegment hnc hvw hp2_op
                exact ⟨sv - lam, tv + lam, by linarith, by linarith, by linarith, hw_expr.symm⟩
              · exact h ▸ hv_leg
            exact hsh_k ⟨p, hp, chainSeg_subset_leg_of_dart CT hnc spec hp k rk
              (Finset.mem_Icc.mp hrk).1 (Finset.mem_Icc.mp hrk).2 ha_mem hb_mem, hEq⟩
          · intro hEq
            have hn_opp : CT.rightNormal k = -n_p := by
              rw [CornerTour.rightNormal_eq, hEq, rot90_neg, show n_p = -rot90 u_p from rfl]
            rw [hn_opp, inner_neg_right, hvn_shift, neg_neg] at hht_k
            linarith only [hht_k, h2e1_lt_η, SP.P.hη_pos]
        -- Dispatch `cross2 u_p d_a = 0`, `cross2 u_p d_b = 0`, or both nonzero!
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
          have hdj_eq : dj = CT.dart k := by
            rcases hdj_role with h1 | h1 | ⟨r₀, hr1, hr2, h1⟩
            · exact h1
            · exfalso
              have hdir : d_a = -CT.chainDir k := by
                have h2 := CT.chainDart_unitDir k (CT.chainLen_pos k) le_rfl
                rw [CornerTour.chainDart_eq, CT.chain_end k, ← h1] at h2
                rw [show d_a = unitDir (T.pos dj.1.2) (T.pos dj.1.1) from hdj_v ▸ rfl,
                  unitDir_symm, h2]
              rcases hda_pm with h | h
              · exact hdir_not_leg.2 (by rw [← neg_neg (CT.chainDir k), ← hdir, h])
              · exact hdir_not_leg.1 (by rw [← neg_neg (CT.chainDir k), ← hdir, h, neg_neg])
            · exfalso
              have hdir : d_a = -CT.chainDir k := by
                have h2 := CT.chainDart_unitDir k hr1 hr2.le; rw [← h1] at h2
                rw [show d_a = unitDir (T.pos dj.1.2) (T.pos dj.1.1) from hdj_v ▸ rfl,
                  unitDir_symm, h2]
              rcases hda_pm with h | h
              · exact hdir_not_leg.2 (by rw [← neg_neg (CT.chainDir k), ← hdir, h])
              · exact hdir_not_leg.1 (by rw [← neg_neg (CT.chainDir k), ← hdir, h, neg_neg])
          have hvk : CT.vert k = v := by rw [CornerTour.vert_eq, ← hdj_eq]; exact hdj_v
          have hdb_eq : d_b = CT.chainDir k := by
            have hvk' : (CT.dart k).1.2 = v := hvk
            dsimp only [d_b, ub, ua]; rw [CornerTour.chainDir_eq, hvk, nextDart_dst, hvk', ← hdj_eq]
          rcases hda_pm with hda_pos | hda_neg
          · have hhz_exp : inner ℝ (z - T.pos v) (CT.rightNormal k) =
                s_c * cross2 u_p d_b + (-(2 * SP.e₁)) * cross2 n_p d_b := by
              have h1 : inner ℝ (z - T.pos v) (CT.rightNormal k) = cross2 (z - T.pos v) d_b := by
                rw [hdb_eq, CornerTour.rightNormal_eq, inner_neg_right, inner_rot90_right, neg_neg]
              rw [h1, hdecomp]; simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            have hterm2 : |(-(2 * SP.e₁)) * cross2 n_p d_b| ≤ SP.P.η / 8 := by
              rw [abs_mul, abs_neg, abs_of_pos (by linarith [SP.he₁_pos])]
              have hc1 : |cross2 n_p d_b| ≤ 1 := by
                calc |cross2 n_p d_b| ≤ ‖n_p‖ * ‖d_b‖ := cross2_le_norm_mul_norm _ _
                  _ = 1 := by rw [hn_n, hdb_n, mul_one]
              have hm := mul_le_mul h2e1_lt_η hc1 (abs_nonneg _) (by linarith only [SP.P.hη_pos])
              linarith only [hm]
            have hprod_pos : 0 < s_c * cross2 u_p d_b := by
              linarith only [hhz_exp, hht_k, (abs_le.mp hterm2).2, SP.P.hη_pos]
            rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
            · have hcb_neg : cross2 u_p d_b < 0 := by nlinarith only [hprod_pos, hs_neg]
              have hmem_neg : T.pos v + (-u_p) ∈ OpenWedge (T.pos v) d_a d_b := by
                refine mem_openWedge_of_cross2_out hda_n hdb_n hdab_ne ?_
                  (fun h ↦ by rw [hda_pos] at h; linarith only [h, hcb_neg])
                rw [add_sub_cancel_left]
                have : cross2 (-u_p) d_b = -cross2 u_p d_b := by
                  simp only [cross2_eq, PiLp.neg_apply]; ring
                linarith only [this, hcb_neg]
              obtain ⟨w, hvw, hdir_w⟩ := hex_bwd (hv1_of_sneg hs_neg)
              exact hno_nbr w hvw (hdir_w.symm ▸ hmem_neg)
            · have hcv : 0 < cross2 d_a d_b := by rw [hda_pos]; nlinarith only [hprod_pos, hs_pos]
              have hnot_sh_prev : ¬ IsShavedChain CT B ((finRotate m).symm k) := by
                rintro ⟨q, hq, hsub_q, hdir_q⟩
                have hq_eq : q = p := by
                  by_contra hne
                  have hv_q : T.pos v ∈ segment ℝ (T.pos q.1) (T.pos q.2) := by
                    have hm : T.pos (CT.vert (finRotate m ((finRotate m).symm k))) ∈
                        CT.chainSeg ((finRotate m).symm k) := right_mem_segment ℝ _ _
                    rw [Equiv.apply_symm_apply, hvk] at hm; exact hsub_q hm
                  exact Set.disjoint_left.mp (spec.hB_disj q hq p hp hne) hv_q hv_leg
                rcases hq_eq.symm with rfl
                have h1 := CT.chainDart_unitDir ((finRotate m).symm k) (CT.chainLen_pos _) le_rfl
                rw [CornerTour.chainDart_eq, CT.chain_end, Equiv.apply_symm_apply, hdir_q] at h1
                have hda_opp : d_a = -u_p := by
                  rw [show d_a = unitDir (T.pos (CT.dart k).1.2) (T.pos (CT.dart k).1.1) from by
                    rw [← hdj_eq, hdj_v], unitDir_symm, h1]
                have h0 : u_p = 0 := by
                  have h2 : (2 : ℝ) • u_p = 0 := by
                    rw [two_smul]
                    conv_lhs => rhs; rw [← hda_pos, hda_opp]
                    exact add_neg_cancel _
                  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
                rw [h0, norm_zero] at hu_n; norm_num at hu_n
              have hnotB_k : ∀ q ∈ B, CT.vert k ≠ q.2 :=
                not_legLeaf_of_not_shaved_in CT hnc spec hnot_sh_prev
              have hcr0 : cross2 d_a (shavedPoly CT SP k - T.pos v) = SP.P.ε := by
                rw [shavedPoly_of_unshaved CT SP hnotB_k hsh_k hnot_sh_prev,
                  offsetPoly_of_not_isLeaf CT SP.P (hvk.symm ▸ hv_nl), hvk, add_sub_cancel_left]
                have : unitDir (T.pos v) (T.pos (CT.dart k).1.1) = d_a := by rw [← hdj_eq]
                rw [this, ← hdb_eq]; exact cross2_in_miterVec hda_n hdb_n hdab_ne SP.P.ε
              have hcr1 : SP.P.ε ≤ cross2 d_a (shavedPoly CT SP (finRotate m k) - T.pos v) := by
                set Lk := ‖T.pos (CT.vert (finRotate m k)) - T.pos v‖
                have hsplit : shavedPoly CT SP (finRotate m k) - T.pos v =
                    Lk • d_b +
                      (shavedPoly CT SP (finRotate m k) - T.pos (CT.vert (finRotate m k))) := by
                  have hba : T.pos (CT.vert (finRotate m k)) - T.pos v = Lk • d_b := by
                    conv_lhs => rw [sub_eq_norm_smul_unitDir]
                    rw [← hvk, (CT.chain_endpoints_dir hnc k).2, ← hdb_eq, hvk]
                  rw [← hba]; abel
                rw [hsplit, ← inner_rot90_left, inner_add_right, real_inner_smul_right,
                  inner_rot90_left, inner_rot90_left]
                have hL_ge : G.d_vert ≤ Lk := G.hvert (CT.vert (finRotate m k)) v
                  (fun h ↦ (CT.chain_endpoints_dir hnc k).1 (by rw [hvk, ← h]))
                have hcr_ge : G.s_sin ≤ cross2 d_a d_b := by
                  have := G.hsin k (hvk.symm ▸ hv_nl)
                  have hEq_cr : cross2 (unitDir (T.pos (CT.vert k)) (T.pos (CT.dart k).1.1))
                      (CT.chainDir k) = cross2 d_a d_b := by rw [hvk, ← hdj_eq, ← hdb_eq]
                  rw [hEq_cr, abs_of_pos hcv] at this; exact this
                have herr : |cross2 d_a (shavedPoly CT SP (finRotate m k) -
                    T.pos (CT.vert (finRotate m k)))| < 2 * SP.P.δ := by
                  calc |cross2 d_a _| ≤ ‖d_a‖ * ‖shavedPoly CT SP (finRotate m k) -
                        T.pos (CT.vert (finRotate m k))‖ := cross2_le_norm_mul_norm _ _
                    _ < 1 * (2 * SP.P.δ) := by
                        rw [hda_n]
                        linarith [shavedPoly_vert_dist_lt_two_delta CT SP (finRotate m k)]
                    _ = 2 * SP.P.δ := one_mul _
                have hε_le : SP.P.ε ≤ SP.P.δ := by
                  have h1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
                  have h2 := mul_le_mul_of_nonneg_right h1 SP.P.hε_pos.le
                  linarith only [h2, SP.P.hε_miter, SP.P.hδ_pos]
                have hm := mul_le_mul hL_ge hcr_ge G.hs_sin.le (norm_nonneg _)
                linarith only [hm, (abs_lt.mp herr).1, SP.P.hδ_sin, SP.P.hδ_pos, hε_le]
              have hcrz_ge : SP.P.ε ≤ cross2 d_a (z - T.pos v) := by
                rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
                rcases hzk with ⟨s₀, t₀, hs₀, ht₀, hst₀, hzeq⟩
                have hcomb : z - T.pos v = s₀ • (shavedPoly CT SP k - T.pos v) +
                    t₀ • (shavedPoly CT SP (finRotate m k) - T.pos v) := by
                  rw [← hzeq]
                  calc _ = s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) -
                          (s₀ + t₀) • T.pos v := by rw [hst₀, one_smul]
                    _ = _ := by module
                rw [hcomb, ← inner_rot90_left, inner_add_right, real_inner_smul_right,
                  real_inner_smul_right, inner_rot90_left, inner_rot90_left, hcr0]
                have h1 := mul_le_mul_of_nonneg_left hcr1 ht₀
                have h2 : s₀ * SP.P.ε + t₀ * SP.P.ε = SP.P.ε := by rw [← add_mul, hst₀, one_mul]
                linarith only [h1, h2]
              rw [hda_pos, hcr_up_z] at hcrz_ge
              linarith only [hcrz_ge, h2e1_lt_η, SP.P.hη_eps, SP.P.hη_pos]
          · -- `d_a = -u_p`: show `0 < cross2 d_a d_b`, then `cross2_pos_of_mem_openWedge`
            -- contradicts `cross2 (-u_p) (z - T.pos v) = -2 * SP.e₁ < 0`!
            have hne0 : cross2 d_a d_b ≠ 0 := by
              have h := corner_cross2_ne_zero CT (G := G) (hvk.symm ▸ hv_nl)
              rwa [hvk, ← hdj_eq, ← hdb_eq] at h
            have hcv : 0 < cross2 d_a d_b := by
              by_contra hle; push Not at hle
              have hneg : cross2 d_a d_b < 0 := lt_of_le_of_ne hle hne0
              have hmem_f : T.pos v + u_p ∈ OpenWedge (T.pos v) d_a d_b := by
                refine mem_openWedge_of_cross2_out hda_n hdb_n hdab_ne ?_ (fun h ↦ by linarith)
                rw [add_sub_cancel_left]
                rw [hda_neg] at hneg
                have : cross2 (-u_p) d_b = -cross2 u_p d_b := by
                  simp only [cross2_eq, PiLp.neg_apply]; ring
                linarith
              obtain ⟨w, hvw, hdir_w⟩ := hex_fwd
              exact hno_nbr w hvw (hdir_w.symm ▸ hmem_f)
            have hpos := (cross2_pos_of_mem_openWedge hda_n hdb_n hcv hzw).1
            rw [hda_neg] at hpos
            have : cross2 (-u_p) (z - T.pos v) = -cross2 u_p (z - T.pos v) := by
              simp only [cross2_eq, PiLp.neg_apply]; ring
            rw [this, hcr_up_z] at hpos; linarith [SP.he₁_pos]
        · by_cases hcr_b0 : cross2 u_p d_b = 0
          · have hup0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ u_p := fun h ↦ by
              rw [← h, norm_zero] at hu_n; norm_num at hu_n
            have hdb0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ d_b := fun h ↦ by
              rw [← h, norm_zero] at hdb_n; norm_num at hdb_n
            have hdb_pm : d_b = u_p ∨ d_b = -u_p := by
              have h1u : unitDir 0 u_p = u_p := by
                rw [unitDir_eq, sub_zero, hu_n, inv_one, one_smul]
              have h2u : unitDir 0 d_b = d_b := by
                rw [unitDir_eq, sub_zero, hdb_n, inv_one, one_smul]
              rw [← h1u, ← h2u] at hcr_b0
              rcases (cross2_unitDir_eq_zero_iff hup0 hdb0).mp hcr_b0 with hEq | hOpp
              · left; rwa [h1u, h2u] at hEq
              · right; rwa [h1u, h2u] at hOpp
            have hdj_eq : dj = CT.dart (finRotate m k) := by
              rcases hdj_role with h1 | h1 | ⟨r₀, hr1, hr2, h1⟩
              · exfalso
                have hvk' : (CT.dart k).1.2 = v := h1 ▸ hdj_v
                have hdir : d_b = CT.chainDir k := by
                  dsimp only [d_b, ub, ua]
                  rw [CornerTour.chainDir_eq, show CT.vert k = v from hvk', nextDart_dst, hvk',
                    ← h1]
                rcases hdb_pm with h | h
                · exact hdir_not_leg.1 (hdir.symm.trans h)
                · exact hdir_not_leg.2 (hdir.symm.trans h)
              · exact h1
              · exfalso
                have hstr : IsStraightCorner T (CT.chainDart k r₀) :=
                  CT.chain_mid_straight k r₀ hr1 hr2
                rw [isStraightCorner_iff, nextDart_dst, ← h1, hdj_v] at hstr
                have hdin : unitDir (T.pos v) (T.pos ua) = -CT.chainDir k := by
                  dsimp only [ua]; rw [← hdj_v, unitDir_symm, h1, CT.chainDart_unitDir k hr1 hr2.le]
                have hdir : d_b = CT.chainDir k := by dsimp only [d_b, ub]; rw [hstr, hdin, neg_neg]
                rcases hdb_pm with h | h
                · exact hdir_not_leg.1 (hdir.symm.trans h)
                · exact hdir_not_leg.2 (hdir.symm.trans h)
            have hvk' : CT.vert (finRotate m k) = v := by
              rw [CornerTour.vert_eq, ← hdj_eq]; exact hdj_v
            have hda_eq : d_a = -CT.chainDir k := by
              have h1 := CT.chainDart_unitDir k (CT.chainLen_pos k) le_rfl
              rw [CornerTour.chainDart_eq, CT.chain_end k, ← hdj_eq] at h1
              rw [show d_a =
                unitDir (T.pos dj.1.2) (T.pos dj.1.1) from hdj_v ▸ rfl, unitDir_symm, h1]
            have hhz_exp : inner ℝ (z - T.pos v) (CT.rightNormal k) =
                s_c * cross2 d_a u_p + (-(2 * SP.e₁)) * cross2 d_a n_p := by
              have h1 : inner ℝ (z - T.pos v) (CT.rightNormal k) = cross2 d_a (z - T.pos v) := by
                rw [hda_eq, ← inner_rot90_left, rot90_neg, real_inner_comm]; rfl
              rw [h1, hdecomp]; simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            have hterm2 : |(-(2 * SP.e₁)) * cross2 d_a n_p| ≤ SP.P.η / 8 := by
              rw [abs_mul, abs_neg, abs_of_pos (by linarith [SP.he₁_pos])]
              have hc1 : |cross2 d_a n_p| ≤ 1 := by
                calc |cross2 d_a n_p| ≤ ‖d_a‖ * ‖n_p‖ := cross2_le_norm_mul_norm _ _
                  _ = 1 := by rw [hda_n, hn_n, mul_one]
              have hm := mul_le_mul h2e1_lt_η hc1 (abs_nonneg _) (by linarith only [SP.P.hη_pos])
              linarith only [hm]
            have hprod_pos : 0 < s_c * cross2 d_a u_p := by
              linarith only [hhz_exp, hht_k, (abs_le.mp hterm2).2, SP.P.hη_pos]
            rcases hdb_pm with hdb_pos | hdb_neg
            · -- `d_b = u_p`: if `s_c < 0`, `cross2 d_a u_p < 0` ⇒ backward neighbor in wedge;
              -- if `s_c > 0`, `0 < cross2 d_a d_b` ⇒ `0 < cross2 (z - T.pos v) u_p = -2 * e₁`!
              rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
              · have hca_neg : cross2 d_a u_p < 0 := by nlinarith only [hprod_pos, hs_neg]
                have hmem_neg : T.pos v + (-u_p) ∈ OpenWedge (T.pos v) d_a d_b := by
                  refine mem_openWedge_of_cross2_in hda_n hdb_n hdab_ne ?_
                    (fun h ↦ by rw [hdb_pos] at h; linarith only [h, hca_neg])
                  rw [add_sub_cancel_left]
                  have : cross2 d_a (-u_p) = -cross2 d_a u_p := by
                    simp only [cross2_eq, PiLp.neg_apply]; ring
                  linarith only [this, hca_neg]
                obtain ⟨w, hvw, hdir_w⟩ := hex_bwd (hv1_of_sneg hs_neg)
                exact hno_nbr w hvw (hdir_w.symm ▸ hmem_neg)
              · have hcv : 0 < cross2 d_a d_b := by rw [hdb_pos]; nlinarith only [hprod_pos, hs_pos]
                have hpos := (cross2_pos_of_mem_openWedge hda_n hdb_n hcv hzw).2
                rw [hdb_pos, cross2_symm (z - T.pos v) u_p, hcr_up_z] at hpos
                linarith only [hpos, SP.he₁_pos]
            · -- `d_b = -u_p`: symmetric to `hda_pos`!
              rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
              · have hcv : 0 < cross2 d_a d_b := by
                  rw [hdb_neg]; have : cross2 d_a (-u_p) = -cross2 d_a u_p := by
                    simp only [cross2_eq, PiLp.neg_apply]; ring
                  nlinarith only [this, hprod_pos, hs_neg]
                have hnot_sh_next : ¬ IsShavedChain CT B (finRotate m k) := by
                  rintro ⟨q, hq, hsub_q, hdir_q⟩
                  have hq_eq : q = p := by
                    by_contra hne
                    exact Set.disjoint_left.mp (spec.hB_disj q hq p hp hne)
                      (hvk' ▸ hsub_q (left_mem_segment ℝ _ _)) hv_leg
                  rcases hq_eq.symm with rfl
                  have hdir_nk : CT.chainDir (finRotate m k) = -u_p := by
                    change unitDir (T.pos (CT.vert (finRotate m k)))
                      (T.pos (nextDart T (CT.dart (finRotate m k))).1.2) = -u_p
                    rw [hvk', ← hdj_eq, nextDart_dst, hdj_v]; exact hdb_neg
                  have hq_u : CT.chainDir (finRotate m k) = u_p := hdir_q
                  have h0 : u_p = 0 := by
                    have h2 : (2 : ℝ) • u_p = 0 := by
                      rw [two_smul]
                      conv_lhs => rhs; rw [← hq_u, hdir_nk]
                      exact add_neg_cancel _
                    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
                  rw [h0, norm_zero] at hu_n; norm_num at hu_n
                have hnot_in_nk : ¬ IsShavedChain CT B ((finRotate m).symm (finRotate m k)) := by
                  rwa [Equiv.symm_apply_apply]
                have hnotB_nk : ∀ q ∈ B, CT.vert (finRotate m k) ≠ q.2 :=
                  not_legLeaf_of_not_shaved_in CT hnc spec hnot_in_nk
                have hdir_nk_eq : CT.chainDir (finRotate m k) = d_b := by
                  change unitDir (T.pos (CT.vert (finRotate m k)))
                    (T.pos (nextDart T (CT.dart (finRotate m k))).1.2) = d_b
                  rw [hvk', ← hdj_eq, nextDart_dst, hdj_v]
                have hcr1 : cross2 (shavedPoly CT SP (finRotate m k) - T.pos v) d_b = SP.P.ε := by
                  rw [shavedPoly_of_unshaved CT SP hnotB_nk hnot_sh_next hnot_in_nk,
                    offsetPoly_of_not_isLeaf CT SP.P (hvk'.symm ▸ hv_nl), hvk', hdir_nk_eq,
                    add_sub_cancel_left]
                  have : unitDir (T.pos v) (T.pos (CT.dart (finRotate m k)).1.1) = d_a := by
                    rw [← hdj_eq]
                  rw [this]; exact cross2_miterVec_out hda_n hdb_n hdab_ne SP.P.ε
                have hcr0 : SP.P.ε ≤ cross2 (shavedPoly CT SP k - T.pos v) d_b := by
                  set Lk := ‖T.pos v - T.pos (CT.vert k)‖
                  have hsplit : shavedPoly CT SP k - T.pos v =
                      Lk • d_a + (shavedPoly CT SP k - T.pos (CT.vert k)) := by
                    have hba : T.pos v - T.pos (CT.vert k) = Lk • (-d_a) := by
                      conv_lhs => rw [sub_eq_norm_smul_unitDir]
                      rw [← hvk', (CT.chain_endpoints_dir hnc k).2, hda_eq, neg_neg, hvk']
                    rw [smul_neg] at hba
                    have : T.pos (CT.vert k) - T.pos v = Lk • d_a := by
                      have h2 : T.pos (CT.vert k) - T.pos v = -(T.pos v - T.pos (CT.vert k)) := by
                        abel
                      rw [h2, hba, neg_neg]
                    rw [← this]; abel
                  have hlin : cross2 (Lk • d_a + (shavedPoly CT SP k - T.pos (CT.vert k))) d_b =
                      Lk * cross2 d_a d_b +
                        cross2 (shavedPoly CT SP k - T.pos (CT.vert k)) d_b := by
                    simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                  rw [hsplit, hlin]
                  have hL_ge : G.d_vert ≤ Lk := G.hvert v (CT.vert k)
                    (fun h ↦ (CT.chain_endpoints_dir hnc k).1 (by rw [hvk', h]))
                  have hcr_ge : G.s_sin ≤ cross2 d_a d_b := by
                    have := G.hsin (finRotate m k) (hvk'.symm ▸ hv_nl)
                    have hEq_cr : cross2 (unitDir (T.pos (CT.vert (finRotate m k)))
                        (T.pos (CT.dart (finRotate m k)).1.1)) (CT.chainDir (finRotate m k)) =
                        cross2 d_a d_b := by rw [hvk', ← hdj_eq, hdir_nk_eq]
                    rw [hEq_cr, abs_of_pos hcv] at this; exact this
                  have herr : |cross2 (shavedPoly CT SP k -
                    T.pos (CT.vert k)) d_b| < 2 * SP.P.δ := by
                    calc |cross2 _ d_b| ≤ ‖shavedPoly CT SP k - T.pos (CT.vert k)‖ * ‖d_b‖ :=
                          cross2_le_norm_mul_norm _ _
                      _ < (2 * SP.P.δ) * 1 := by
                          rw [hdb_n]; linarith [shavedPoly_vert_dist_lt_two_delta CT SP k]
                      _ = 2 * SP.P.δ := mul_one _
                  have hε_le : SP.P.ε ≤ SP.P.δ := by
                    have h1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
                    have h2 := mul_le_mul_of_nonneg_right h1 SP.P.hε_pos.le
                    linarith only [h2, SP.P.hε_miter, SP.P.hδ_pos]
                  have hm := mul_le_mul hL_ge hcr_ge G.hs_sin.le (norm_nonneg _)
                  linarith only [hm, (abs_lt.mp herr).1, SP.P.hδ_sin, SP.P.hδ_pos, hε_le]
                have hcrz_ge : SP.P.ε ≤ cross2 (z - T.pos v) d_b := by
                  rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
                  rcases hzk with ⟨s₀, t₀, hs₀, ht₀, hst₀, hzeq⟩
                  have hcomb : z - T.pos v = s₀ • (shavedPoly CT SP k - T.pos v) +
                      t₀ • (shavedPoly CT SP (finRotate m k) - T.pos v) := by
                    rw [← hzeq]
                    calc _ = s₀ • shavedPoly CT SP k + t₀ • shavedPoly CT SP (finRotate m k) -
                            (s₀ + t₀) • T.pos v := by rw [hst₀, one_smul]
                      _ = _ := by module
                  have hlin : cross2 (s₀ • (shavedPoly CT SP k - T.pos v) +
                      t₀ • (shavedPoly CT SP (finRotate m k) - T.pos v)) d_b =
                      s₀ * cross2 (shavedPoly CT SP k - T.pos v) d_b +
                      t₀ * cross2 (shavedPoly CT SP (finRotate m k) - T.pos v) d_b := by
                    simp only [cross2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                  rw [hcomb, hlin, hcr1]
                  have h1 := mul_le_mul_of_nonneg_left hcr0 hs₀
                  have h2 : s₀ * SP.P.ε + t₀ * SP.P.ε = SP.P.ε := by rw [← add_mul, hst₀, one_mul]
                  linarith only [h1, h2]
                have hcr_eq : cross2 (z - T.pos v) d_b = 2 * SP.e₁ := by
                  rw [hdb_neg]
                  have : cross2 (z - T.pos v) (-u_p) = cross2 u_p (z - T.pos v) := by
                    simp only [cross2_eq, PiLp.neg_apply]; ring
                  rw [this, hcr_up_z]
                linarith only [hcrz_ge, hcr_eq, h2e1_lt_η, SP.P.hη_eps, SP.P.hη_pos]
              · obtain ⟨w_f, hvw_f, hwf_dir⟩ := hex_fwd
                have hca_pos : 0 < cross2 d_a u_p := by nlinarith only [hprod_pos, hs_pos]
                have hcr_ab_neg : cross2 d_a d_b < 0 := by
                  rw [hdb_neg]; have : cross2 d_a (-u_p) = -cross2 d_a u_p := by
                    simp only [cross2_eq, PiLp.neg_apply]; ring
                  linarith only [this, hca_pos]
                have hmem_f : T.pos v + u_p ∈ OpenWedge (T.pos v) d_a d_b := by
                  refine mem_openWedge_of_cross2_in hda_n hdb_n hdab_ne ?_
                    (fun h ↦ by linarith only [h, hcr_ab_neg])
                  rw [add_sub_cancel_left]; exact hca_pos
                exact hno_nbr w_f hvw_f (hwf_dir.symm ▸ hmem_f)
          · -- Both `cross2 u_p d_a ≠ 0` and `cross2 u_p d_b ≠ 0`:
            -- apply `ray_mem_openWedge_of_slab` (contradicts empty open wedge at `v`)
            have hba : |-(2 * SP.e₁)| < |s_c| * |cross2 u_p d_a| := by
              have h1 := SP.hη_leg_edge_sin p hp v ua hua_adj hv_leg hcr_a0
              have h2 : |-(2 * SP.e₁)| ≤ SP.P.η * |cross2 u_p d_a| / 8 := by
                rw [abs_neg, abs_of_pos (by linarith [SP.he₁_pos])]
                linarith only [h1, SP.hη_leg_pos p hp]
              have h3 : (3 * SP.P.η / 4) * |cross2 u_p d_a| ≤ |s_c| * |cross2 u_p d_a| :=
                mul_le_mul_of_nonneg_right hs_abs_ge (abs_nonneg _)
              have hpos := mul_pos SP.P.hη_pos (abs_pos.mpr hcr_a0)
              linarith only [h2, h3, hpos]
            have hbb : |-(2 * SP.e₁)| < |s_c| * |cross2 u_p d_b| := by
              have h1 := SP.hη_leg_edge_sin p hp v ub hub_adj hv_leg hcr_b0
              have h2 : |-(2 * SP.e₁)| ≤ SP.P.η * |cross2 u_p d_b| / 8 := by
                rw [abs_neg, abs_of_pos (by linarith [SP.he₁_pos])]
                linarith only [h1, SP.hη_leg_pos p hp]
              have h3 : (3 * SP.P.η / 4) * |cross2 u_p d_b| ≤ |s_c| * |cross2 u_p d_b| :=
                mul_le_mul_of_nonneg_right hs_abs_ge (abs_nonneg _)
              have hpos := mul_pos SP.P.hη_pos (abs_pos.mpr hcr_b0)
              linarith only [h2, h3, hpos]
            have hray := ray_mem_openWedge_of_slab hu_n hda_n hdb_n hdab_ne hzw hs_ne hdecomp
              hba hbb
            split_ifs at hray with hs_pos
            · obtain ⟨w, hvw, hdir_w⟩ := hex_fwd
              exact hno_nbr w hvw (hdir_w.symm ▸ hray)
            · have hs_neg : s_c < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs_ne
              obtain ⟨w, hvw, hdir_w⟩ := hex_bwd (hv1_of_sneg hs_neg)
              exact hno_nbr w hvw (hdir_w.symm ▸ hray)
      · -- Slab branch: `q = p`, so `|inner (z - T.pos v) n_p| ≤ SP.e₁`, contradicting `2 * e₁`!
        have hqp : q = p := by
          by_contra hne; exact Set.disjoint_left.mp (spec.hB_disj q hq p hp hne) hv_q hv_leg
        rcases hqp.symm with rfl
        rw [show -rot90 (unitDir (T.pos p.1) (T.pos p.2)) = n_p from rfl, hvn_shift, abs_neg,
          abs_of_pos (by linarith [SP.he₁_pos])] at hslab
        linarith [SP.he₁_pos]

/-- The leaf tap `segment (T.pos p.2) (T.pos p.2 + (2 * SP.e₁) • (-n_p))` at a `B`-leaf `p.2` is
completely disjoint from `(shavedPoly CT SP).boundary ℝ`. -/
theorem shavedPoly_disjoint_leaf_tap {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {p : V × V} (hp : p ∈ B) :
    let n_p := -rot90 (unitDir (T.pos p.1) (T.pos p.2))
    Disjoint (segment ℝ (T.pos p.2) (T.pos p.2 + (2 * SP.e₁) • (-n_p)))
      ((shavedPoly CT SP).boundary ℝ) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hp_pos_ne : T.pos p.1 ≠ T.pos p.2 := fun h ↦ (spec.hB_struct p hp).1 (hnc_raw.2.1 h)
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  set n_p := -rot90 u_p
  set L_p := ‖T.pos p.2 - T.pos p.1‖
  have hu_n : ‖u_p‖ = 1 := norm_unitDir hp_pos_ne
  have hn_n : ‖n_p‖ = 1 := by rw [show n_p = -rot90 u_p from rfl, norm_neg, norm_rot90, hu_n]
  have hun : inner ℝ u_p n_p = 0 := by
    rw [show n_p = -rot90 u_p from rfl, inner_neg_right, inner_self_rot90, neg_zero]
  have hnn : inner ℝ n_p n_p = 1 := by rw [real_inner_self_eq_norm_sq, hn_n, one_pow]
  have h2e1_lt_2δ : 2 * SP.e₁ < 2 * SP.P.δ := by
    have h1 := SP.he₁_sin
    have h2 : SP.P.ε * G.s_sin ≤ SP.P.ε * 1 :=
      mul_le_mul_of_nonneg_left G.hs_sin_le SP.P.hε_pos.le
    have hM1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
    have hε_le : SP.P.ε ≤ SP.P.δ / 4 := by nlinarith [SP.P.hε_miter, SP.P.hε_pos]
    linarith only [h1, h2, hε_le, SP.he₁_pos, SP.P.hδ_pos]
  rw [Set.disjoint_left]
  intro z hz_tap hz_bd
  rcases hz_tap with ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩
  set z := a₀ • T.pos p.2 + b₀ • (T.pos p.2 + (2 * SP.e₁) • (-n_p))
  have hz_eq : z = T.pos p.2 + (b₀ * (2 * SP.e₁)) • (-n_p) := by
    dsimp only [z]
    calc _ = (a₀ + b₀) • T.pos p.2 + (b₀ * (2 * SP.e₁)) • (-n_p) := by module
      _ = _ := by rw [hab₀, one_smul]
  have hz_dist : ‖z - T.pos p.2‖ < 2 * SP.P.δ := by
    rw [hz_eq, add_sub_cancel_left, norm_smul, norm_neg, hn_n, mul_one,
      Real.norm_of_nonneg (mul_nonneg hb₀ (by linarith [SP.he₁_pos]))]
    nlinarith [SP.he₁_pos]
  have hz_x : inner ℝ (z - T.pos p.1) u_p = L_p := by
    have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
    rw [hz_eq, show T.pos p.2 + (b₀ * (2 * SP.e₁)) • (-n_p) - T.pos p.1 =
      (T.pos p.2 - T.pos p.1) + (b₀ * (2 * SP.e₁)) • (-n_p) by abel, hba, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow,
      mul_one, inner_neg_left, real_inner_comm, hun, neg_zero, mul_zero, add_zero]
  have hz_n : inner ℝ (z - T.pos p.1) n_p = -(b₀ * (2 * SP.e₁)) := by
    have hba : T.pos p.2 - T.pos p.1 = L_p • u_p := sub_eq_norm_smul_unitDir _ _
    rw [hz_eq, show T.pos p.2 + (b₀ * (2 * SP.e₁)) • (-n_p) - T.pos p.1 =
      (T.pos p.2 - T.pos p.1) + (b₀ * (2 * SP.e₁)) • (-n_p) by abel, hba, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hun, mul_zero, zero_add, inner_neg_left, hnn]
    ring
  rcases Set.mem_iUnion.mp hz_bd with ⟨k, hzk⟩
  set i_l := legLeafCorner CT hnc spec p hp
  have hvi_l : CT.vert i_l = p.2 := legLeafCorner_vert CT hnc spec hp
  have hspec := leg_leaf_chains_spec CT hnc spec hp hvi_l
  rcases shavedPoly_edge_mem_near_leaf CT SP hspec.1 (hvi_l.symm ▸ hz_dist) hzk with rfl | rfl
  · have hgt := shavedPoly_return_leg_height_gt CT hmin hs SP hp hspec.2.2.2.1 hspec.2.2.2.2.1
      hzk hz_x.le
    have : inner ℝ (z - T.pos p.1) (rot90 u_p) = b₀ * (2 * SP.e₁) := by
      have h1 : rot90 u_p = -n_p := by rw [show n_p = -rot90 u_p from rfl, neg_neg]
      rw [h1, inner_neg_right, hz_n, neg_neg]
    nlinarith [SP.he₁_pos]
  · have hpos := shavedPoly_fwd_leg_leaf_height_pos CT hmin hs SP hp hzk hz_x
    rw [show -rot90 (unitDir (T.pos p.1) (T.pos p.2)) = n_p from rfl, hz_n] at hpos
    nlinarith [SP.he₁_pos]


end BackboneDisjointness

/-! ### Rightmost Vertex Enclosure in `TauCeti.filledHull` -/

section RightmostEnclosure

/-- When the unique rightmost vertex `G.v₀` lies off every shaved leg segment `S_p` (`p ∈ B`) and
off `(shavedPoly CT SP).boundary ℝ`, `T.pos G.v₀` lies in
`TauCeti.filledHull ((shavedPoly CT SP).boundary ℝ)`. -/
theorem shavedPoly_rightmost_mem_filledHull {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R)
    (hv₀_not_B : ∀ p ∈ B, T.pos G.v₀ ∉ segment ℝ (T.pos p.1) (T.pos p.2))
    (hv₀_not_bd : T.pos G.v₀ ∉ (shavedPoly CT SP).boundary ℝ) :
    T.pos G.v₀ ∈ TauCeti.filledHull ((shavedPoly CT SP).boundary ℝ) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  set poly := shavedPoly CT SP
  set p₀ := T.pos G.v₀
  have hM_part := ((isMinimalSegmentPartition_iff T M).mp hmin).1
  have hm_pos : 0 < m := by
    obtain ⟨e, he⟩ := (((isSegmentPartition_iff T M).mp hM_part).1 ⟨0, by omega⟩).2.2.1
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.graph.Adj u v := (SimpleGraph.mem_edgeSet ..).mp
        ((((isSegmentPartition_iff T M).mp hM_part).1 ⟨0, by omega⟩).2.1 he)
      obtain ⟨p, _, _⟩ := CT.dart_mem_unique_chain ⟨(u, v), huv⟩
      exact Fin.pos p.1
  have hcard2 : 2 ≤ Fintype.card V := by
    let i_any : Fin m := ⟨0, hm_pos⟩
    have hne := (CT.chain_endpoints_dir hnc i_any).1
    have hsub : ({CT.vert i_any, CT.vert (finRotate m i_any)} : Finset V) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h ↦ hne (congrArg T.pos h)), Finset.card_univ] at hc; exact hc
  -- Every corner at `G.v₀` agrees with `offsetPoly CT SP.P` and neither incident chain is shaved!
  have hnot_sh_at_v₀ : ∀ j : Fin m, CT.vert j = G.v₀ →
      ¬ IsShavedChain CT B j ∧ ¬ IsShavedChain CT B ((finRotate m).symm j) ∧
      poly j = offsetPoly CT SP.P j := by
    intro j hvj
    have h1 : ¬ IsShavedChain CT B j := fun ⟨p, hp, hsub, _⟩ ↦ by
      have h := hv₀_not_B p hp
      dsimp only [p₀] at h; rw [← hvj] at h
      exact h (hsub (left_mem_segment ℝ _ _))
    have h2 : ¬ IsShavedChain CT B ((finRotate m).symm j) := fun ⟨p, hp, hsub, _⟩ ↦ by
      have hm : T.pos (CT.vert (finRotate m ((finRotate m).symm j))) ∈
          CT.chainSeg ((finRotate m).symm j) := right_mem_segment ℝ _ _
      rw [Equiv.apply_symm_apply, hvj] at hm
      exact hv₀_not_B p hp (hsub hm)
    have hnotB : ∀ p ∈ B, CT.vert j ≠ p.2 := fun p hp hEq ↦ by
      have h := hv₀_not_B p hp
      dsimp only [p₀] at h; rw [← hvj, hEq] at h
      exact h (right_mem_segment ℝ _ _)
    exact ⟨h1, h2, shavedPoly_of_unshaved CT SP hnotB h1 h2⟩
  obtain ⟨i₀, hvi₀, hi₀_gt', hother_lt'⟩ := exists_unique_right_corner CT hnc SP.P hcard2
  have hi₀_spec := hnot_sh_at_v₀ i₀ hvi₀
  have hi₀_gt : p₀ 0 < (poly i₀) 0 := hi₀_spec.2.2 ▸ hi₀_gt'
  have hother_lt : ∀ j : Fin m, j ≠ i₀ → (poly j) 0 < p₀ 0 := by
    intro j hj
    by_cases hvj : CT.vert j = G.v₀
    · rw [(hnot_sh_at_v₀ j hvj).2.2]; exact hother_lt' j hj
    · have hgap := G.hx_gap (CT.vert j) hvj
      have hdist := shavedPoly_vert_dist_lt_two_delta CT SP j
      have hcoord : |(poly j - T.pos (CT.vert j)) 0| ≤ ‖poly j - T.pos (CT.vert j)‖ := by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le (poly j - T.pos (CT.vert j)) (0 : Fin 2)
      simp only [PiLp.sub_apply] at hcoord
      linarith [(abs_le.mp hcoord).2, SP.P.hδ_gapx, SP.P.hδ_pos]
  have hpoly_x_dist : ∀ j : Fin m, p₀ 0 - (poly j) 0 ≤ G.D_max + 2 * SP.P.δ := by
    intro j
    have h1 : p₀ 0 - (T.pos (CT.vert j)) 0 ≤ G.D_max := by
      have hle : |p₀ 0 - (T.pos (CT.vert j)) 0| ≤ ‖p₀ - T.pos (CT.vert j)‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
          PiLp.norm_apply_le (p₀ - T.pos (CT.vert j)) (0 : Fin 2)
      linarith [(abs_le.mp hle).2, G.hD G.v₀ (CT.vert j)]
    have h2 : |(poly j) 0 - (T.pos (CT.vert j)) 0| ≤ 2 * SP.P.δ := by
      have hle : |(poly j - T.pos (CT.vert j)) 0| ≤ ‖poly j - T.pos (CT.vert j)‖ := by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le (poly j - T.pos (CT.vert j)) (0 : Fin 2)
      simp only [PiLp.sub_apply] at hle
      linarith [shavedPoly_vert_dist_lt_two_delta CT SP j]
    linarith [(abs_le.mp h2).1]
  have hdvi₀ : (CT.dart i₀).1.2 = G.v₀ := hvi₀
  set i_prev := (finRotate m).symm i₀
  set i_next := finRotate m i₀
  have hprev_ne : i_prev ≠ i₀ := fun h ↦ by
    have h1 : finRotate m i_prev = i₀ := Equiv.apply_symm_apply _ _
    rw [h] at h1
    exact (CT.chain_endpoints_dir hnc i₀).1 (by rw [h1])
  have hnext_ne : i_next ≠ i₀ := fun h ↦
    (CT.chain_endpoints_dir hnc i₀).1 (congrArg (fun k ↦ T.pos (CT.vert k)) h.symm)
  have hx_prev : (poly i_prev) 0 < p₀ 0 := hother_lt i_prev hprev_ne
  have hx_next : (poly i_next) 0 < p₀ 0 := hother_lt i_next hnext_ne
  let t₁ : ℝ := (p₀ 0 - (poly i_prev) 0) / ((poly i₀) 0 - (poly i_prev) 0)
  have ht₁_0 : 0 < t₁ := div_pos (by linarith) (by linarith)
  have ht₁_1 : t₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let q₁ : EuclideanSpace ℝ (Fin 2) := (1 - t₁) • poly i_prev + t₁ • poly i₀
  have hq₁_x : q₁ 0 = p₀ 0 := by
    simp only [q₁, t₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hne : (poly i₀) 0 - (poly i_prev) 0 ≠ 0 := by linarith
    field_simp [hne]; ring
  have hq₁_edge : q₁ ∈ poly.edgeSet ℝ i_prev := by
    rw [Polygon.edgeSet, affineSegment_eq_segment,
      show finRotate m i_prev = i₀ from Equiv.apply_symm_apply _ _]
    exact ⟨1 - t₁, t₁, by linarith, ht₁_0.le, by ring, rfl⟩
  let t₂ : ℝ := ((poly i₀) 0 - p₀ 0) / ((poly i₀) 0 - (poly i_next) 0)
  have ht₂_0 : 0 < t₂ := div_pos (by linarith) (by linarith)
  have ht₂_1 : t₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let q₂ : EuclideanSpace ℝ (Fin 2) := (1 - t₂) • poly i₀ + t₂ • poly i_next
  have hq₂_x : q₂ 0 = p₀ 0 := by
    simp only [q₂, t₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hne : (poly i₀) 0 - (poly i_next) 0 ≠ 0 := by linarith
    field_simp [hne]; ring
  have hq₂_edge : q₂ ∈ poly.edgeSet ℝ i₀ := by
    rw [Polygon.edgeSet, affineSegment_eq_segment]
    exact ⟨1 - t₂, t₂, by linarith, ht₂_0.le, by ring, rfl⟩
  have hq₁_y : q₁ 1 < p₀ 1 := by
    set u_p := CT.chainDir i_prev
    set n_p := CT.rightNormal i_prev
    have hup_eq : u_p = -unitDir p₀ (T.pos (CT.dart i₀).1.1) := by
      have h1 := CT.chainDart_unitDir i_prev (CT.chainLen_pos i_prev) le_rfl
      rw [CornerTour.chainDart_eq, CT.chain_end i_prev, Equiv.apply_symm_apply] at h1
      rw [show u_p = CT.chainDir i_prev from rfl, ← h1, hdvi₀, unitDir_symm]
    have hnp_1 : n_p 1 < 0 := by
      have hadj : T.graph.Adj G.v₀ (CT.dart i₀).1.1 := hdvi₀ ▸ (CT.dart i₀).2.symm
      have h1 : n_p 1 = -u_p 0 := by
        change (-rot90 u_p) 1 = -u_p 0; rw [PiLp.neg_apply, rot90_one]
      rw [h1, hup_eq, PiLp.neg_apply, neg_neg]
      linarith [G.hx_slope_le _ hadj, G.hx_slope]
    have hinner_eq : inner ℝ (q₁ - p₀) n_p = (q₁ 1 - p₀ 1) * n_p 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [hq₁_x]; ring
    have hpos_inner : 0 < inner ℝ (q₁ - p₀) n_p := by
      have hshift_pt : ∀ w : EuclideanSpace ℝ (Fin 2),
          inner ℝ (w - p₀) n_p = inner ℝ (w - T.pos (CT.vert i_prev)) n_p := by
        intro w
        have hba : p₀ - T.pos (CT.vert i_prev) = ‖p₀ - T.pos (CT.vert i_prev)‖ • u_p := by
          have h := (CT.chain_endpoints_dir hnc i_prev).2
          rw [Equiv.apply_symm_apply, hvi₀] at h
          rw [show u_p = CT.chainDir i_prev from rfl, ← h, ← sub_eq_norm_smul_unitDir]
        have hun : inner ℝ u_p n_p = 0 := by
          rw [show n_p = -rot90 u_p from rfl, inner_neg_right, inner_self_rot90, neg_zero]
        have : w - T.pos (CT.vert i_prev) = (w - p₀) + (p₀ - T.pos (CT.vert i_prev)) := by abel
        rw [this, inner_add_left, hba, real_inner_smul_left, hun, mul_zero, add_zero]
      by_cases hleaf0 : IsLeafVertex T G.v₀
      · have hcomb : q₁ - p₀ = (1 - t₁) • (poly i_prev - p₀) + t₁ • (poly i₀ - p₀) := by
          dsimp only [q₁]; module
        rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hshift_pt (poly i_prev), hshift_pt (poly i₀)]
        have hcp := offsetPoly_chain_endpoints_coords CT hnc hmin hs SP.P i_prev
        by_cases hL2L : IsLeafToLeafChain CT i_prev
        · have hL2L_raw := (isLeafToLeafChain_iff CT i_prev).mp hL2L
          have hnotB_prev : ∀ p ∈ B, CT.vert i_prev ≠ p.2 := fun p hp hv ↦
            (leg_leaf_chains_spec CT hnc spec hp hv).2.2.2.2.2.1 hL2L
          have hp_prev_eq : poly i_prev = offsetPoly CT SP.P i_prev :=
            shavedPoly_of_nonB_leaf CT SP hL2L_raw.1 hnotB_prev
          have hc0 := hcp.1; simp only [hL2L_raw.1, hL2L, ↓reduceIte] at hc0
          have hc1 := hcp.2; rw [Equiv.apply_symm_apply] at hc1
          simp only [hvi₀, hleaf0, hL2L, ↓reduceIte] at hc1
          rw [hp_prev_eq, hi₀_spec.2.2, hc0.2, hc1.2]; linarith [SP.P.hη_pos]
        · have hnot_lp : ¬ IsLeafVertex T (CT.vert i_prev) := fun h ↦
            hL2L ((isLeafToLeafChain_iff CT i_prev).mpr
              ⟨h, by rw [Equiv.apply_symm_apply, hvi₀]; exact hleaf0⟩)
          have hh0 : inner ℝ (poly i_prev - T.pos (CT.vert i_prev)) n_p = SP.P.ε :=
            ((shavedPoly_start_coords CT hmin hs SP i_prev).2.2 hnot_lp).2.2 hi₀_spec.2.1
          have hc1 := hcp.2; rw [Equiv.apply_symm_apply] at hc1
          simp only [hvi₀, hleaf0, hL2L, ↓reduceIte] at hc1
          have hh1_ge : -SP.P.η ≤ inner ℝ (poly i₀ - T.pos (CT.vert i_prev)) n_p := by
            rw [hi₀_spec.2.2]
            split_ifs at hc1 with h
            · linarith only [hc1.2]
            · linarith only [hc1.2, SP.P.hη_pos]
          rw [hh0]
          have hdx_hi : 3 * SP.P.δ * G.x_slope / 4 ≤ (poly i₀) 0 - p₀ 0 := by
            rw [hi₀_spec.2.2]; exact leaf_rightmost_x_lb CT hnc SP.P hvi₀ hleaf0
          have hdx_lo : p₀ 0 - (poly i_prev) 0 ≤ G.D_max + 2 * SP.P.δ := hpoly_x_dist i_prev
          have hden_pos : 0 < (poly i₀) 0 - (poly i_prev) 0 := by linarith
          have h1mt : 1 - t₁ = ((poly i₀) 0 - p₀ 0) / ((poly i₀) 0 - (poly i_prev) 0) := by
            dsimp only [t₁]; field_simp [hden_pos.ne']; ring
          have hnum : (p₀ 0 - (poly i_prev) 0) * SP.P.η < ((poly i₀) 0 - p₀ 0) * SP.P.ε := by
            have hL : (p₀ 0 - (poly i_prev) 0) * SP.P.η ≤ 2 * (G.D_max + SP.P.δ) * SP.P.η :=
              mul_le_mul_of_nonneg_right (by linarith only [hdx_lo, G.hD_max, SP.P.hδ_pos])
                SP.P.hη_pos.le
            have hR' : 2 * (G.D_max + SP.P.δ) * SP.P.η ≤ SP.P.ε * SP.P.δ * G.x_slope / 4 := by
              linarith only [SP.P.hη_encl]
            have hR2 : 3 * SP.P.ε * SP.P.δ * G.x_slope / 4 ≤ ((poly i₀) 0 - p₀ 0) * SP.P.ε := by
              have h := mul_le_mul_of_nonneg_right hdx_hi SP.P.hε_pos.le; linarith only [h]
            have hpos_prod : 0 < SP.P.ε * SP.P.δ * G.x_slope :=
              mul_pos (mul_pos SP.P.hε_pos SP.P.hδ_pos) G.hx_slope
            linarith only [hL, hR', hR2, hpos_prod]
          have hgt : t₁ * SP.P.η < (1 - t₁) * SP.P.ε := by
            rw [h1mt]; dsimp only [t₁]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hden_pos]
            exact hnum
          have hterm : -(t₁ * SP.P.η) ≤ t₁ * inner ℝ (poly i₀ - T.pos (CT.vert i_prev)) n_p := by
            have h := mul_le_mul_of_nonneg_left hh1_ge ht₁_0.le; linarith only [h]
          linarith only [hgt, hterm]
      · rw [hshift_pt q₁]
        rcases shavedPoly_nonshaved_height_or_leaf CT hmin hs SP hi₀_spec.2.1 hq₁_edge with
          hpos | ⟨_, _, _, hdist⟩ | ⟨hl1, _, _, _⟩
        · exact hpos
        · exfalso
          have hv_ne : CT.vert i_prev ≠ G.v₀ := fun h ↦ by
            have h1 := (CT.chain_endpoints_dir hnc i_prev).1
            rw [Equiv.apply_symm_apply, hvi₀, h] at h1; exact h1 rfl
          have hgap := G.hx_gap (CT.vert i_prev) hv_ne
          have hle : |q₁ 0 - (T.pos (CT.vert i_prev)) 0| ≤ ‖q₁ - T.pos (CT.vert i_prev)‖ := by
            simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (q₁ - T.pos (CT.vert i_prev)) (0 : Fin 2)
          linarith [(abs_le.mp hle).2, hq₁_x, SP.P.hδ_gapx, SP.P.hδ_pos]
        · exfalso; rw [Equiv.apply_symm_apply, hvi₀] at hl1; exact hleaf0 hl1
    rw [hinner_eq] at hpos_inner; nlinarith
  have hq₂_y : p₀ 1 < q₂ 1 := by
    set u_n := CT.chainDir i₀
    set n_n := CT.rightNormal i₀
    have hnn_1 : 0 < n_n 1 := by
      have hadj : T.graph.Adj G.v₀ (nextDart T (CT.dart i₀)).1.2 := by
        have h := (nextDart T (CT.dart i₀)).2; rwa [nextDart_src, hdvi₀] at h
      have h1 : n_n 1 = -u_n 0 := by
        change (-rot90 u_n) 1 = -u_n 0; rw [PiLp.neg_apply, rot90_one]
      rw [h1]
      have hu0 : G.x_slope ≤ -u_n 0 := by
        simpa only [u_n, CornerTour.chainDir_eq, hvi₀] using G.hx_slope_le _ hadj
      linarith [G.hx_slope]
    have hinner_eq : inner ℝ (q₂ - p₀) n_n = (q₂ 1 - p₀ 1) * n_n 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [hq₂_x]; ring
    have hpos_inner : 0 < inner ℝ (q₂ - p₀) n_n := by
      by_cases hleaf0 : IsLeafVertex T G.v₀
      · have hcomb : q₂ - p₀ = (1 - t₂) • (poly i₀ - p₀) + t₂ • (poly i_next - p₀) := by
          dsimp only [q₂]; module
        rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have hc := offsetPoly_chain_endpoints_coords CT hnc hmin hs SP.P i₀
        by_cases hL2L : IsLeafToLeafChain CT i₀
        · have hL2L_raw := (isLeafToLeafChain_iff CT i₀).mp hL2L
          have hnotB_next : ∀ p ∈ B, CT.vert i_next ≠ p.2 := fun p hp hv ↦
            hi₀_spec.1 ⟨p, hp, isShavedChainFor_of_end_legLeaf CT hnc spec hp hv⟩
          have hp_next_eq : poly i_next = offsetPoly CT SP.P i_next :=
            shavedPoly_of_nonB_leaf CT SP hL2L_raw.2 hnotB_next
          have hc0 := hc.1; simp only [hvi₀, hleaf0, hL2L, ↓reduceIte] at hc0
          have hc1 := hc.2; simp only [hL2L_raw.2, hL2L, hvi₀, ↓reduceIte] at hc1
          rw [hi₀_spec.2.2, hp_next_eq, hc0.2, hc1.2]; linarith [SP.P.hη_pos]
        · have hnot_ln : ¬ IsLeafVertex T (CT.vert i_next) := fun h ↦
            hL2L ((isLeafToLeafChain_iff CT i₀).mpr ⟨hvi₀.symm ▸ hleaf0, h⟩)
          have hc0 := hc.1; simp only [hvi₀, hleaf0, hL2L, ↓reduceIte] at hc0
          have hh1 : inner ℝ (poly i_next - p₀) n_n = SP.P.ε := by
            have h1 := ((shavedPoly_end_coords CT hmin hs SP i₀).2.2 hnot_ln).2.2 hi₀_spec.1
            simpa only [hvi₀] using h1
          have hh0_ge : -SP.P.η ≤ inner ℝ (poly i₀ - p₀) n_n := by
            rw [hi₀_spec.2.2]
            split_ifs at hc0 with h
            · linarith only [hc0.2]
            · linarith only [hc0.2, SP.P.hη_pos]
          rw [hh1]
          have hdx_hi : 3 * SP.P.δ * G.x_slope / 4 ≤ (poly i₀) 0 - p₀ 0 := by
            rw [hi₀_spec.2.2]; exact leaf_rightmost_x_lb CT hnc SP.P hvi₀ hleaf0
          have hdx_lo : p₀ 0 - (poly i_next) 0 ≤ G.D_max + 2 * SP.P.δ := hpoly_x_dist i_next
          have hden_pos : 0 < (poly i₀) 0 - (poly i_next) 0 := by linarith only [hi₀_gt, hx_next]
          have h1mt : 1 - t₂ = (p₀ 0 - (poly i_next) 0) / ((poly i₀) 0 - (poly i_next) 0) := by
            dsimp only [t₂]; field_simp [hden_pos.ne']; ring
          have hnum : (p₀ 0 - (poly i_next) 0) * SP.P.η < ((poly i₀) 0 - p₀ 0) * SP.P.ε := by
            have hL : (p₀ 0 - (poly i_next) 0) * SP.P.η ≤ 2 * (G.D_max + SP.P.δ) * SP.P.η :=
              mul_le_mul_of_nonneg_right (by linarith only [hdx_lo, G.hD_max, SP.P.hδ_pos])
                SP.P.hη_pos.le
            have hR' : 2 * (G.D_max + SP.P.δ) * SP.P.η ≤ SP.P.ε * SP.P.δ * G.x_slope / 4 := by
              linarith only [SP.P.hη_encl]
            have hR2 : 3 * SP.P.ε * SP.P.δ * G.x_slope / 4 ≤ ((poly i₀) 0 - p₀ 0) * SP.P.ε := by
              have h := mul_le_mul_of_nonneg_right hdx_hi SP.P.hε_pos.le; linarith only [h]
            have hpos_prod : 0 < SP.P.ε * SP.P.δ * G.x_slope :=
              mul_pos (mul_pos SP.P.hε_pos SP.P.hδ_pos) G.hx_slope
            linarith only [hL, hR', hR2, hpos_prod]
          have hgt : (1 - t₂) * SP.P.η < t₂ * SP.P.ε := by
            rw [h1mt]; dsimp only [t₂]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hden_pos]
            exact hnum
          have hterm : -((1 - t₂) * SP.P.η) ≤ (1 - t₂) * inner ℝ (poly i₀ - p₀) n_n := by
            have h := mul_le_mul_of_nonneg_left hh0_ge
              (show (0 : ℝ) ≤ 1 - t₂ by linarith only [ht₂_1])
            linarith only [h]
          linarith only [hgt, hterm]
      · rcases shavedPoly_nonshaved_height_or_leaf CT hmin hs SP hi₀_spec.1 hq₂_edge with
          hpos | ⟨hl0, _, _, _⟩ | ⟨_, _, _, hdist⟩
        · simpa only [hvi₀] using hpos
        · exfalso; rw [hvi₀] at hl0; exact hleaf0 hl0
        · exfalso
          have hv_ne : CT.vert i_next ≠ G.v₀ := fun h ↦ by
            have h1 := (CT.chain_endpoints_dir hnc i₀).1
            rw [hvi₀, h] at h1; exact h1 rfl
          have hgap := G.hx_gap (CT.vert i_next) hv_ne
          have hle : |q₂ 0 - (T.pos (CT.vert i_next)) 0| ≤ ‖q₂ - T.pos (CT.vert i_next)‖ := by
            simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (q₂ - T.pos (CT.vert i_next)) (0 : Fin 2)
          linarith [(abs_le.mp hle).2, hq₂_x, SP.P.hδ_gapx, SP.P.hδ_pos]
    rw [hinner_eq] at hpos_inner; nlinarith
  let γR : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ q₁ (poly i₀) ∪ segment ℝ (poly i₀) q₂
  have hR_sub : γR ⊆ poly.boundary ℝ := by
    refine Set.union_subset ?_ ?_
    · refine Set.Subset.trans ?_ (fun z hz ↦ Set.mem_iUnion.mpr ⟨i_prev, hz⟩)
      rw [Polygon.edgeSet, affineSegment_eq_segment,
        show finRotate m i_prev = i₀ from Equiv.apply_symm_apply _ _]
      refine (convex_segment _ _).segment_subset ?_ (right_mem_segment ℝ _ _)
      rwa [Polygon.edgeSet, affineSegment_eq_segment,
        show finRotate m i_prev = i₀ from Equiv.apply_symm_apply _ _] at hq₁_edge
    · refine Set.Subset.trans ?_ (fun z hz ↦ Set.mem_iUnion.mpr ⟨i₀, hz⟩)
      rw [Polygon.edgeSet, affineSegment_eq_segment]
      refine (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) ?_
      rwa [Polygon.edgeSet, affineSegment_eq_segment] at hq₂_edge
  have hR_conn : IsPreconnected γR :=
    (convex_segment _ _).isPreconnected.union (poly i₀) (right_mem_segment ℝ _ _)
      (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
  have hR_side : ∀ z ∈ γR, p₀ 0 < z 0 ∨ z = q₁ ∨ z = q₂ := by
    rintro z (⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩)
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · right; left; have : a = 1 := by linarith
        rw [this, one_smul, zero_smul, add_zero]
      · left; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq₁_x]
        have hrel : a * p₀ 0 + b * (poly i₀) 0 - p₀ 0 = b * ((poly i₀) 0 - p₀ 0) := by
          linear_combination p₀ 0 * hab
        linarith [mul_pos hb_pos (sub_pos.mpr hi₀_gt)]
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · right; right; have : b = 1 := by linarith
        rw [this, zero_smul, one_smul, zero_add]
      · left; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq₂_x]
        have hrel : a * (poly i₀) 0 + b * p₀ 0 - p₀ 0 = a * ((poly i₀) 0 - p₀ 0) := by
          linear_combination p₀ 0 * hab
        linarith [mul_pos ha_pos (sub_pos.mpr hi₀_gt)]
  have hm_ge2 : 2 ≤ m := by
    have hsub : ({i₀, i_next} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hnext_ne.symm, Finset.card_fin] at hc; exact hc
  let walkEdge : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    poly.edgeSet ℝ ((finRotate m)^[k] i_next)
  let walkPrefix : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun r ↦
    segment ℝ q₂ (poly i_next) ∪ ⋃ k ∈ Finset.range r, walkEdge k
  have hwalk_end : (finRotate m)^[m - 2] i_next = i_prev := by
    have hpow : (finRotate m)^[m] i_prev = i_prev := by
      apply Fin.ext; rw [finRotate_iterate_val, Nat.add_mod_right, Nat.mod_eq_of_lt i_prev.2]
    have hstep2 : (finRotate m)^[2] i_prev = i_next := by
      rw [Function.iterate_succ_apply', Function.iterate_one, Equiv.apply_symm_apply]
    rw [← hstep2, ← Function.iterate_add_apply, show m - 2 + 2 = m by omega, hpow]
  have hwalk_conn : ∀ r : ℕ, r ≤ m - 2 →
      IsPreconnected (walkPrefix r) ∧ poly ((finRotate m)^[r] i_next) ∈ walkPrefix r := by
    intro r
    induction r with
    | zero =>
      intro _
      have heq : walkPrefix 0 = segment ℝ q₂ (poly i_next) := by simp [walkPrefix]
      rw [heq, Function.iterate_zero_apply]
      exact ⟨(convex_segment _ _).isPreconnected, right_mem_segment ℝ _ _⟩
    | succ r ih =>
      intro hr
      obtain ⟨hconn_r, hmem_r⟩ := ih (by omega)
      have heq : walkPrefix (r + 1) = walkPrefix r ∪ walkEdge r := by
        dsimp only [walkPrefix]; ext x
        simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range]
        constructor
        · rintro (h | ⟨k, hk, hxk⟩)
          · exact Or.inl (Or.inl h)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact Or.inl (Or.inr ⟨k, hlt, hxk⟩)
            · exact Or.inr hxk
        · rintro ((h | ⟨k, hk, hxk⟩) | hxr)
          · exact Or.inl h
          · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
          · exact Or.inr ⟨r, Nat.lt_succ_self r, hxr⟩
      rw [heq]
      have hedge_seg : walkEdge r =
          segment ℝ (poly ((finRotate m)^[r] i_next)) (poly ((finRotate m)^[r + 1] i_next)) := by
        dsimp only [walkEdge]
        rw [Polygon.edgeSet, affineSegment_eq_segment, Function.iterate_succ_apply']
      have hstart : poly ((finRotate m)^[r] i_next) ∈ walkEdge r := by
        rw [hedge_seg]; exact left_mem_segment ℝ _ _
      have hend : poly ((finRotate m)^[r + 1] i_next) ∈ walkEdge r := by
        rw [hedge_seg]; exact right_mem_segment ℝ _ _
      exact ⟨hconn_r.union _ hmem_r hstart (hedge_seg ▸ (convex_segment _ _).isPreconnected),
        Or.inr hend⟩
  let γL : Set (EuclideanSpace ℝ (Fin 2)) := walkPrefix (m - 2) ∪ segment ℝ (poly i_prev) q₁
  have hL_conn : IsPreconnected γL := by
    obtain ⟨hc, hm⟩ := hwalk_conn (m - 2) le_rfl
    rw [hwalk_end] at hm
    exact hc.union (poly i_prev) hm (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
  have hL_sub : γL ⊆ poly.boundary ℝ := by
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_
    · refine Set.Subset.trans ?_ (fun z hz ↦ Set.mem_iUnion.mpr ⟨i₀, hz⟩)
      rw [Polygon.edgeSet, affineSegment_eq_segment]
      refine (convex_segment _ _).segment_subset ?_ (right_mem_segment ℝ _ _)
      rwa [Polygon.edgeSet, affineSegment_eq_segment] at hq₂_edge
    · intro z hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      rcases hz with ⟨k, _, hzk⟩
      exact Set.mem_iUnion.mpr ⟨(finRotate m)^[k] i_next, hzk⟩
    · refine Set.Subset.trans ?_ (fun z hz ↦ Set.mem_iUnion.mpr ⟨i_prev, hz⟩)
      rw [Polygon.edgeSet, affineSegment_eq_segment,
        show finRotate m i_prev = i₀ from Equiv.apply_symm_apply _ _]
      refine (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) ?_
      rwa [Polygon.edgeSet, affineSegment_eq_segment,
        show finRotate m i_prev = i₀ from Equiv.apply_symm_apply _ _] at hq₁_edge
  have hL_side : ∀ z ∈ γL, z 0 ≤ p₀ 0 ∧ z ≠ p₀ := by
    intro z hz
    refine ⟨?_, fun hEq ↦ hv₀_not_bd (hEq ▸ hL_sub hz)⟩
    have hseg_le : ∀ a b : EuclideanSpace ℝ (Fin 2), a 0 ≤ p₀ 0 → b 0 ≤ p₀ 0 →
        z ∈ segment ℝ a b → z 0 ≤ p₀ 0 := by
      rintro a b ha hb ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hrel : s₁ * a 0 + t₁ * b 0 - p₀ 0 = s₁ * (a 0 - p₀ 0) + t₁ * (b 0 - p₀ 0) := by
        linear_combination p₀ 0 * hst₁
      linarith [mul_nonpos_of_nonneg_of_nonpos hs₁ (sub_nonpos.mpr ha),
        mul_nonpos_of_nonneg_of_nonpos ht₁ (sub_nonpos.mpr hb)]
    rcases hz with (h1 | h2) | h3
    · exact hseg_le _ _ hq₂_x.le hx_next.le h1
    · simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at h2
      rcases h2 with ⟨k, hk, hzk⟩
      have hne_start : (finRotate m)^[k] i_next ≠ i₀ := by
        intro hEq
        have hval := congrArg Fin.val hEq
        have hstep : (finRotate m)^[k] i_next = (finRotate m)^[k + 1] i₀ := by
          rw [Function.iterate_succ_apply]
        rw [hstep, finRotate_iterate_val] at hval
        have hmod : (i₀.1 + (k + 1)) % m ≠ i₀.1 := by
          by_cases hwrap : i₀.1 + (k + 1) < m
          · rw [Nat.mod_eq_of_lt hwrap]; omega
          · have h1 : i₀.1 + (k + 1) = m + (i₀.1 + (k + 1) - m) := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        exact hmod hval
      have hne_end : finRotate m ((finRotate m)^[k] i_next) ≠ i₀ := by
        intro hEq
        have h1 : (finRotate m)^[k] i_next = i_prev := by
          apply (finRotate m).injective; rw [hEq, Equiv.apply_symm_apply]
        have hval := congrArg Fin.val (h1.trans hwalk_end.symm)
        rw [finRotate_iterate_val, finRotate_iterate_val] at hval
        have hdiff : ((i_next.1 + k) % m + (m - 2 - k)) % m = (i_next.1 + (m - 2)) % m := by
          rw [Nat.mod_add_mod]; congr 1; omega
        rw [hval] at hdiff
        have hmod_lt : (i_next.1 + (m - 2)) % m < m := Nat.mod_lt _ hm_pos
        have h0 : (m - 2 - k) % m = 0 := by
          by_cases hwrap : (i_next.1 + (m - 2)) % m + (m - 2 - k) < m
          · rw [Nat.mod_eq_of_lt hwrap] at hdiff; omega
          · have h1' : (i_next.1 + (m - 2)) % m + (m - 2 - k) =
                m + ((i_next.1 + (m - 2)) % m + (m - 2 - k) - m) := by omega
            conv_lhs at hdiff => rw [h1']
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hdiff; omega
        rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      dsimp only [walkEdge] at hzk
      rw [Polygon.edgeSet, affineSegment_eq_segment] at hzk
      exact hseg_le _ _ (hother_lt _ hne_start).le (hother_lt _ hne_end).le hzk
    · exact hseg_le _ _ hx_prev.le hq₁_x.le h3
  have hK_comp : IsCompact (poly.boundary ℝ) := by
    rw [Polygon.boundary]
    exact isCompact_iUnion fun i ↦ by
      rw [Polygon.edgeSet, affineSegment_eq_segment]; exact isCompact_segment_fin2 _ _
  exact mem_filledHull_of_two_arcs hK_comp.isClosed hK_comp.isBounded hR_sub hL_sub hR_conn hL_conn
    (Or.inl (left_mem_segment ℝ _ _)) (Or.inr (right_mem_segment ℝ _ _))
    (Or.inr (right_mem_segment ℝ _ _)) (Or.inl (Or.inl (left_mem_segment ℝ _ _)))
    hq₁_x hq₁_y hq₂_x hq₂_y hR_side hL_side

end RightmostEnclosure

end Papers.arxiv_2303_04350
