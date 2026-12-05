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

public import Papers.arxiv_2303_04350.TreePolygonShavedSlab

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simplicity of the Shaved Offset Polygon (`arXiv:2303.04350`, Section 4)

This module proves that the shaved offset polygon `shavedPoly CT SP` around a corner tour `CT` of a
noncrossing geometric tree `T` with leg-shaving specification `spec : ShavedLegSpec T B K F` is a
simple planar polygon (`shavedPoly_isSimple`).
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

/-- Two distinct edges of `shavedPoly CT SP` whose underlying chains share a non-leaf vertex `v`
can intersect within `< G.d_vert / 2` of `T.pos v` only when consecutive and only at their shared
miter vertex. -/
private lemma shavedPoly_inter_at_nonleaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {i j : Fin m} (hij : i ≠ j)
    {v : V} (hv_nl : ¬ IsLeafVertex T v)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ Finset.Icc 1 (CT.chainLen i))
    (hr₂ : r₂ ∈ Finset.Icc 1 (CT.chainLen j))
    (hv₁ : v ∈ s((CT.chainDart i r₁).1.1, (CT.chainDart i r₁).1.2))
    (hv₂ : v ∈ s((CT.chainDart j r₂).1.1, (CT.chainDart j r₂).1.2))
    {z : EuclideanSpace ℝ (Fin 2)}
    (hzi : z ∈ (shavedPoly CT SP).edgeSet ℝ i) (hzj : z ∈ (shavedPoly CT SP).edgeSet ℝ j)
    (hz_close : ‖z - T.pos v‖ < G.d_vert / 2) :
    (j = finRotate m i ∧ z = shavedPoly CT SP j) ∨
    (i = finRotate m j ∧ z = shavedPoly CT SP i) := by
  classical
  have hv_on : ∀ (k : Fin m) (rk : ℕ), rk ∈ Finset.Icc 1 (CT.chainLen k) →
      v ∈ s((CT.chainDart k rk).1.1, (CT.chainDart k rk).1.2) → T.pos v ∈ CT.chainSeg k := by
    intro k rk hrk hvk
    rw [CT.chainSeg_eq_biUnion hnc k]
    refine Set.mem_iUnion₂.mpr ⟨rk, hrk, ?_⟩
    rcases Sym2.mem_iff.mp hvk with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have hv_on_i := hv_on i r₁ hr₁ hv₁
  have hv_on_j := hv_on j r₂ hr₂ hv₂
  -- Classify any edge `k` passing through `v` into either OpenWedge or Slab:
  have hclassify : ∀ (k : Fin m) (rk : ℕ), rk ∈ Finset.Icc 1 (CT.chainLen k) →
      v ∈ s((CT.chainDart k rk).1.1, (CT.chainDart k rk).1.2) →
      z ∈ (shavedPoly CT SP).edgeSet ℝ k →
      (¬ IsShavedChain CT B k ∧ SP.P.η ≤ inner ℝ (z - T.pos v) (CT.rightNormal k) ∧
        ∃ dk : TreeDart T, dk.1.2 = v ∧
          (dk = CT.dart k ∨ dk = CT.dart (finRotate m k) ∨
            ∃ r₀, 1 ≤ r₀ ∧ r₀ < CT.chainLen k ∧ dk = CT.chainDart k r₀) ∧
          z ∈ OpenWedge (T.pos v) (unitDir (T.pos v) (T.pos dk.1.1))
            (unitDir (T.pos v) (T.pos (ccwNext T v dk.1.1)))) ∨
      (∃ p ∈ B, T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
        |inner ℝ (z - T.pos v) (-rot90 (unitDir (T.pos p.1) (T.pos p.2)))| ≤ SP.e₁ + SP.η_leg p ∧
        (IsShavedChainFor CT p k ∨
          (v = CT.vert k ∧ IsShavedChainFor CT p ((finRotate m).symm k) ∧
            inner ℝ (z - T.pos v) (unitDir (T.pos p.1) (T.pos p.2)) < 0) ∨
          (v = CT.vert (finRotate m k) ∧ IsShavedChainFor CT p (finRotate m k) ∧
            0 < inner ℝ (z - T.pos v) (unitDir (T.pos p.1) (T.pos p.2))))) := by
    intro k rk hrk hvk hzk
    have hvk_seg := hv_on k rk hrk hvk
    by_cases hsh : IsShavedChain CT B k
    · obtain ⟨p, hp, hsh_p⟩ := hsh
      right
      refine ⟨p, hp, hsh_p.1 hvk_seg, ?_, Or.inl hsh_p⟩
      have hhb := (shavedPoly_shaved_edge_height_bounds CT hmin hs SP hp hsh_p hzk).2.2
      have hshift : inner ℝ (z - T.pos v) (-rot90 (unitDir (T.pos p.1) (T.pos p.2))) =
          inner ℝ (z - T.pos (CT.vert k)) (-rot90 (unitDir (T.pos p.1) (T.pos p.2))) := by
        have hvn0 : inner ℝ (T.pos v - T.pos (CT.vert k))
            (-rot90 (unitDir (T.pos p.1) (T.pos p.2))) = 0 := by
          rcases hvk_seg with ⟨s₁, t₁, _, _, hst₁, hv_eq⟩
          have hba : T.pos (CT.vert (finRotate m k)) - T.pos (CT.vert k) =
              ‖T.pos (CT.vert (finRotate m k)) - T.pos (CT.vert k)‖ •
                unitDir (T.pos p.1) (T.pos p.2) := by
            have h := sub_eq_norm_smul_unitDir (T.pos (CT.vert k)) (T.pos (CT.vert (finRotate m k)))
            rwa [(CT.chain_endpoints_dir hnc k).2, hsh_p.2] at h
          have hdisp : T.pos v - T.pos (CT.vert k) =
              (t₁ * ‖T.pos (CT.vert (finRotate m k)) - T.pos (CT.vert k)‖) •
                unitDir (T.pos p.1) (T.pos p.2) := by
            rw [← hv_eq, ← smul_smul, ← hba, show s₁ = 1 - t₁ by linarith]; module
          rw [hdisp, real_inner_smul_left, inner_neg_right, inner_self_rot90, neg_zero, mul_zero]
        have : z - T.pos v = (z - T.pos (CT.vert k)) - (T.pos v - T.pos (CT.vert k)) := by abel
        rw [this, inner_sub_left, hvn0, sub_zero]
      rwa [hshift]
    · have hht := shavedPoly_nonshaved_height_ge_eta CT hmin hs SP hsh hv_nl hvk_seg hzk hz_close
      rcases shavedPoly_nonshaved_edge_local CT hmin hs SP hsh hv_nl hrk hvk hzk hz_close with
        hW | ⟨p, hp, hv_leg, hslab, hcase⟩
      · exact Or.inl ⟨hsh, hht, hW⟩
      · exact Or.inr ⟨p, hp, hv_leg, by linarith [SP.hη_leg_pos p hp], Or.inr hcase⟩
  rcases hclassify i r₁ hr₁ hv₁ hzi with
    ⟨_, _, di, hdi_v, hdi_role, hzi_w⟩ | ⟨p, hp, hv_leg, hslab_i, hi_spec⟩ <;>
  rcases hclassify j r₂ hr₂ hv₂ hzj with
    ⟨_, _, dj, hdj_v, hdj_role, hzj_w⟩ | ⟨q, hq, hv_leg_q, hslab_j, hj_spec⟩
  · -- OpenWedge vs OpenWedge:
    have hsrc_eq : di.1.1 = dj.1.1 := by
      by_contra hne_src
      exact Set.disjoint_left.mp (openWedge_disjoint_of_ccwNext hnc (hdi_v ▸ di.2.symm)
        (hdj_v ▸ dj.2.symm) hne_src) hzi_w hzj_w
    have hd_eq : di = dj := Subtype.ext (Prod.ext hsrc_eq (hdi_v.trans hdj_v.symm))
    rcases hdi_role with h1 | h1 | ⟨r₀, hr₀1, hr₀2, h1⟩ <;>
    rcases hdj_role with h2 | h2 | ⟨r₀', hr₀1', hr₀2', h2⟩
    · exact (hij (CT.dart_injective (h1.symm.trans (hd_eq.trans h2)))).elim
    · have hi_eq : i = finRotate m j := CT.dart_injective (h1.symm.trans (hd_eq.trans h2))
      have hvi : CT.vert i = v := by rw [CornerTour.vert_eq, ← h1]; exact hdi_v
      exact Or.inr ⟨hi_eq, shavedPoly_consec_nonleaf_inter CT SP hi_eq hv_nl hvi hzj hzi⟩
    · exfalso
      have hstr : IsStraightCorner T (CT.chainDart j r₀') := CT.chain_mid_straight j r₀' hr₀1' hr₀2'
      rw [← h2, ← hd_eq, h1] at hstr; exact (isCornerDart_iff T _).mp (CT.dart_isCorner i) hstr
    · have hj_eq : j = finRotate m i := (CT.dart_injective (h1.symm.trans (hd_eq.trans h2))).symm
      have hvj : CT.vert j = v := by rw [CornerTour.vert_eq, ← h2]; exact hdj_v
      exact Or.inl ⟨hj_eq, shavedPoly_consec_nonleaf_inter CT SP hj_eq hv_nl hvj hzi hzj⟩
    · exact (hij ((finRotate m).injective
        (CT.dart_injective (h1.symm.trans (hd_eq.trans h2))))).elim
    · exfalso
      have hstr : IsStraightCorner T (CT.chainDart j r₀') := CT.chain_mid_straight j r₀' hr₀1' hr₀2'
      rw [← h2, ← hd_eq, h1] at hstr
      exact (isCornerDart_iff T _).mp (CT.dart_isCorner (finRotate m i)) hstr
    · exfalso
      have hstr : IsStraightCorner T (CT.chainDart i r₀) := CT.chain_mid_straight i r₀ hr₀1 hr₀2
      rw [← h1, hd_eq, h2] at hstr; exact (isCornerDart_iff T _).mp (CT.dart_isCorner j) hstr
    · exfalso
      have hstr : IsStraightCorner T (CT.chainDart i r₀) := CT.chain_mid_straight i r₀ hr₀1 hr₀2
      rw [← h1, hd_eq, h2] at hstr
      exact (isCornerDart_iff T _).mp (CT.dart_isCorner (finRotate m j)) hstr
    · exfalso
      have huniq := (CT.dart_mem_unique_chain di).unique
        (y₁ := ⟨i, ⟨r₀, hr₀1, hr₀2.le⟩⟩) (y₂ := ⟨j, ⟨r₀', hr₀1', hr₀2'.le⟩⟩)
        h1.symm (h2.symm.trans hd_eq.symm)
      exact hij (congrArg Sigma.fst huniq)
  · -- OpenWedge (`i`) vs Slab (`j`): swap arguments to `shavedPoly_slab_vs_openWedge`!
    rcases shavedPoly_slab_vs_openWedge CT hmin hs SP hij.symm hv_nl hq hv_leg_q ‹_› hdi_v hdi_role
      hzj hzi hzi_w ‹_› hslab_j hj_spec hv_on_j with h | h
    · exact Or.inr h
    · exact Or.inl h
  · -- Slab (`i`) vs OpenWedge (`j`):
    exact shavedPoly_slab_vs_openWedge CT hmin hs SP hij hv_nl hp hv_leg ‹_› hdj_v hdj_role
      hzi hzj hzj_w ‹_› hslab_i hi_spec hv_on_i
  · -- Slab (`i`) vs Slab (`j`): same unique leg `p = q`!
    have hpq : q = p := by
      by_contra hne; exact Set.disjoint_left.mp (spec.hB_disj q hq p hp hne) hv_leg_q hv_leg
    subst hpq
    exact shavedPoly_slab_vs_slab CT hmin hs SP hij hv_nl hp hzi hzj hv_on_i hv_on_j hi_spec hj_spec


/-! ### Main Simplicity Theorem (`shavedPoly_isSimple`) -/

section MainSimplicity

/-- The shaved offset polygon `shavedPoly CT SP` is a simple planar polygon. -/
theorem shavedPoly_isSimple {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) :
    (shavedPoly CT SP).IsSimple ℝ := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  refine ⟨?_, ?_⟩
  · -- Nondegenerate edges:
    intro i hEq
    have hdv := G.hvert (CT.vert (finRotate m i)) (CT.vert i)
      (fun h ↦ (CT.chain_endpoints_dir hnc i).1 (congrArg T.pos h.symm))
    have h1 := shavedPoly_vert_dist_lt_two_delta CT SP i
    have h2 := shavedPoly_vert_dist_lt_two_delta CT SP (finRotate m i)
    have htri : ‖T.pos (CT.vert (finRotate m i)) - T.pos (CT.vert i)‖ ≤
        ‖shavedPoly CT SP i - T.pos (CT.vert i)‖ +
        ‖shavedPoly CT SP (finRotate m i) - T.pos (CT.vert (finRotate m i))‖ := by
      have : T.pos (CT.vert (finRotate m i)) - T.pos (CT.vert i) =
          (shavedPoly CT SP i - T.pos (CT.vert i)) -
          (shavedPoly CT SP (finRotate m i) - T.pos (CT.vert (finRotate m i))) := by rw [hEq]; abel
      rw [this]; linarith [norm_sub_le (shavedPoly CT SP i - T.pos (CT.vert i))
        (shavedPoly CT SP (finRotate m i) - T.pos (CT.vert (finRotate m i)))]
    have h4δ : 4 * SP.P.δ < G.d_vert := by
      have : 0 ≤ Real.sqrt (2 / G.c_gap) := Real.sqrt_nonneg _
      nlinarith [SP.P.hδ_ray, SP.P.hδ_pos]
    linarith
  · -- Edge intersections:
    intro i j z hij hzi hzj
    obtain ⟨y₁, hy₁, hzy₁⟩ :=
      mem_closedThickening_iff.mp (shavedPoly_edge_subset_thickening CT SP i hzi)
    obtain ⟨y₂, hy₂, hzy₂⟩ :=
      mem_closedThickening_iff.mp (shavedPoly_edge_subset_thickening CT SP j hzj)
    rw [CT.chainSeg_eq_biUnion hnc i] at hy₁
    rw [CT.chainSeg_eq_biUnion hnc j] at hy₂
    simp only [Set.mem_iUnion, exists_prop] at hy₁ hy₂
    obtain ⟨r₁, hr₁, hy₁_r⟩ := hy₁
    obtain ⟨r₂, hr₂, hy₂_r⟩ := hy₂
    set dr₁ := CT.chainDart i r₁
    set dr₂ := CT.chainDart j r₂
    set e₁ := s(dr₁.1.1, dr₁.1.2)
    set e₂ := s(dr₂.1.1, dr₂.1.2)
    have hy₁₂ : ‖y₁ - y₂‖ ≤ 4 * SP.P.δ := by
      have : y₁ - y₂ = (z - y₂) - (z - y₁) := by abel
      rw [this]; linarith [norm_sub_le (z - y₂) (z - y₁)]
    by_cases hdisj : ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)
    · exfalso
      have hsep := G.hsep e₁ ((SimpleGraph.mem_edgeSet ..).mpr dr₁.2)
        e₂ ((SimpleGraph.mem_edgeSet ..).mpr dr₂.2) hdisj
        y₁ (by simpa [e₁, GeometricTree.sym2Segment_mk] using hy₁_r)
        y₂ (by simpa [e₂, GeometricTree.sym2Segment_mk] using hy₂_r)
      linarith [SP.P.hδ_sep, SP.P.hδ_pos]
    · by_cases heq_e : e₁ = e₂
      · -- Case B: same undirected edge `e₁ = e₂`!
        have hdr_ne : dr₁ ≠ dr₂ := fun hEq ↦ by
          have huniq := (CT.dart_mem_unique_chain dr₁).unique
            (y₁ := ⟨i, ⟨r₁, (Finset.mem_Icc.mp hr₁).1, (Finset.mem_Icc.mp hr₁).2⟩⟩)
            (y₂ := ⟨j, ⟨r₂, (Finset.mem_Icc.mp hr₂).1, (Finset.mem_Icc.mp hr₂).2⟩⟩) rfl hEq.symm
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
              rw [← hEq, ← smul_smul, ← hba, show s₁ = 1 - t₁ by linarith]; module
            have hun : inner ℝ (CT.chainDir k) (CT.rightNormal k) = 0 := by
              rw [CornerTour.rightNormal_eq, inner_neg_right, inner_self_rot90, neg_zero]
            rw [hdisp, real_inner_smul_left, hun, mul_zero]
          have h1 : inner ℝ (z - T.pos (CT.vert i)) (CT.rightNormal i) =
              inner ℝ (z - T.pos dr₁.1.2) (CT.rightNormal i) := by
            have : z - T.pos (CT.vert i) =
                (z - T.pos dr₁.1.2) + (T.pos dr₁.1.2 - T.pos (CT.vert i)) := by abel
            rw [this, inner_add_left, hzero_n i hmid_i, add_zero]
          have h2 : inner ℝ (z - T.pos (CT.vert j)) (CT.rightNormal j) =
              inner ℝ (z - T.pos dr₁.1.2) (CT.rightNormal j) := by
            have : z - T.pos (CT.vert j) =
                (z - T.pos dr₁.1.2) + (T.pos dr₁.1.2 - T.pos (CT.vert j)) := by abel
            rw [this, inner_add_left, hzero_n j hmid_j, add_zero]
          rw [h1, h2, hnorm_opp, inner_neg_right]
        -- Helper for a shaved forward chain `a_sh` vs opposite return chain `b_ret` on the same
        -- edge:
        have hsh_vs_ret : ∀ (a_sh b_ret : Fin m) (p : V × V) (hp : p ∈ B),
            IsShavedChainFor CT p a_sh → CT.chainDir b_ret = -CT.chainDir a_sh →
            inner ℝ (z - T.pos (CT.vert b_ret)) (CT.rightNormal b_ret) =
              -inner ℝ (z - T.pos (CT.vert a_sh)) (CT.rightNormal a_sh) →
            z ∈ (shavedPoly CT SP).edgeSet ℝ a_sh → z ∈ (shavedPoly CT SP).edgeSet ℝ b_ret →
            (∃ rb, rb ∈ Finset.Icc 1 (CT.chainLen b_ret) ∧
              T.pos (CT.chainDart b_ret rb).1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
              T.pos (CT.chainDart b_ret rb).1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2)) →
            b_ret = finRotate m a_sh ∧ z = shavedPoly CT SP b_ret := by
          intro a_sh b_ret p hp hsh_a hdir_b hht_b hza hzb ⟨rb, hrb, ha_rb, hb_rb⟩
          have hsub_b : CT.chainSeg b_ret ⊆ segment ℝ (T.pos p.1) (T.pos p.2) :=
            chainSeg_subset_leg_of_dart CT hnc spec hp b_ret rb
              (Finset.mem_Icc.mp hrb).1 (Finset.mem_Icc.mp hrb).2 ha_rb hb_rb
          have hnot_sh_b : ¬ IsShavedChain CT B b_ret := by
            rintro ⟨q, hq, hsub_q, hdir_q⟩
            have hqp : q = p := by
              by_contra hne
              exact Set.disjoint_left.mp (spec.hB_disj q hq p hp hne)
                (hsub_q (left_mem_segment ℝ _ _)) (hsub_b (left_mem_segment ℝ _ _))
            rcases hqp with rfl
            have hup_n : ‖unitDir (T.pos q.1) (T.pos q.2)‖ = 1 :=
              norm_unitDir (fun h ↦ (spec.hB_struct q hq).1 (hnc_raw.2.1 h))
            have h0 : unitDir (T.pos q.1) (T.pos q.2) = 0 := by
              have h2 : (2 : ℝ) • unitDir (T.pos q.1) (T.pos q.2) = 0 := by
                rw [two_smul]
                conv_lhs => rhs; rw [← hdir_q, hdir_b, hsh_a.2]
                exact add_neg_cancel _
              exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
            rw [h0, norm_zero] at hup_n; norm_num at hup_n
          -- Every non-`p.2` vertex on `segment p.1 p.2` is non-leaf!
          have hnl_of_leg : ∀ v : V, T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2) →
              v ≠ p.2 → ¬ IsLeafVertex T v := by
            intro v hv_in hne2 hlf
            obtain ⟨hp_ne, _, ⟨w₁, w₂, hw₁, hw₂, hw12⟩, hseg_sub⟩ := spec.hB_struct p hp
            have hne1 : v ≠ p.1 := fun hEq ↦ by
              obtain ⟨w, _, huniq⟩ := (isLeafVertex_iff T _).mp hlf
              rw [hEq] at huniq; exact hw12 ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
            have hv_op : T.pos v ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) := by
              rw [openSegment_eq_segment_sdiff (fun h ↦ hp_ne (hnc_raw.2.1 h))]
              exact ⟨hv_in,
                fun h ↦ h.elim (fun h ↦ hne1 (hnc_raw.2.1 h)) (fun h ↦ hne2 (hnc_raw.2.1 h))⟩
            exact not_isLeafVertex_of_mem_openSegment hnc (fun h ↦ hp_ne (hnc_raw.2.1 h))
              hseg_sub hv_op hlf
          have hnl_be : ¬ IsLeafVertex T (CT.vert (finRotate m b_ret)) := by
            refine hnl_of_leg _ (hsub_b (right_mem_segment ℝ _ _)) ?_
            intro hEq
            have := isShavedChainFor_of_end_legLeaf CT hnc spec hp hEq
            exact hnot_sh_b ⟨p, hp, this⟩
          by_cases hvs_b : CT.vert b_ret = p.2
          · -- `b_ret` starts at leg leaf `p.2`!
            by_cases hconsec : b_ret = finRotate m a_sh
            · exact ⟨hconsec, shavedPoly_consec_leaf_inter CT hmin hs SP hconsec
                ((leg_leaf_chains_spec CT hnc spec hp hvs_b).1) hza hzb⟩
            · -- `a_sh` does not end at `p.2`: both endpoints are non-leaves (`h_a = -e₁`),
              -- and `z` is at distance `≥ G.d_vert / 2` from `p.2`, where `b_ret` has height `>
              -- e₁`!
              exfalso
              have hne_ae : CT.vert (finRotate m a_sh) ≠ p.2 := fun hEq ↦ by
                have h1 := eq_legLeafCorner_of_vert CT hnc spec hp hvs_b
                have h2 := eq_legLeafCorner_of_vert CT hnc spec hp hEq
                exact hconsec (h1.trans h2.symm)
              have hnl_ae : ¬ IsLeafVertex T (CT.vert (finRotate m a_sh)) :=
                hnl_of_leg _ (hsh_a.1 (right_mem_segment ℝ _ _)) hne_ae
              have hnl_as : ¬ IsLeafVertex T (CT.vert a_sh) :=
                not_isLeafVertex_of_isShavedChain CT hnc spec ⟨p, hp, hsh_a⟩
              -- Height along `CT.rightNormal a_sh` is identically `-SP.e₁`, so along `b_ret` it is
              -- `+SP.e₁`!
              have hha_eq : inner ℝ (z - T.pos (CT.vert a_sh)) (CT.rightNormal a_sh) = -SP.e₁ := by
                have h0 := ((shavedPoly_start_coords CT hmin hs SP a_sh).2.2 hnl_as).2.1 ⟨p, hp,
                  hsh_a⟩
                have h1 := ((shavedPoly_end_coords CT hmin hs SP a_sh).2.2 hnl_ae).2.1 ⟨p, hp,
                  hsh_a⟩
                rw [Polygon.edgeSet, affineSegment_eq_segment] at hza
                rcases hza with ⟨s₀, t₀, _, _, hst₀, rfl⟩
                have hcomb : s₀ • shavedPoly CT SP a_sh + t₀ • shavedPoly CT SP (finRotate m a_sh) -
                    T.pos (CT.vert a_sh) = s₀ • (shavedPoly CT SP a_sh - T.pos (CT.vert a_sh)) +
                    t₀ • (shavedPoly CT SP (finRotate m a_sh) - T.pos (CT.vert a_sh)) := by
                  calc _ = s₀ • shavedPoly CT SP a_sh + t₀ • shavedPoly CT SP (finRotate m a_sh) -
                          (s₀ + t₀) • T.pos (CT.vert a_sh) := by rw [hst₀, one_smul]
                    _ = _ := by module
                rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, h0, h1,
                  ← add_mul, hst₀, one_mul]
              have hhb_eq : inner ℝ (z - T.pos (CT.vert b_ret)) (CT.rightNormal b_ret) = SP.e₁ := by
                rw [hht_b, hha_eq, neg_neg]
              -- Longitudinal distance of `z` along `CT.chainDir b_ret = -u_p` from `T.pos p.2`:
              set u_b := CT.chainDir b_ret
              have hub_n : ‖u_b‖ = 1 := CT.norm_chainDir hnc b_ret
              have hxz_ge : G.d_vert / 2 ≤ inner ℝ (z - T.pos (CT.vert b_ret)) u_b := by
                have hdv_ae : G.d_vert ≤ ‖T.pos (CT.vert (finRotate m a_sh)) - T.pos p.2‖ :=
                  G.hvert (CT.vert (finRotate m a_sh)) p.2 hne_ae
                have hdist_pt : ∀ w : EuclideanSpace ℝ (Fin 2), w ∈ CT.chainSeg a_sh →
                    G.d_vert ≤ inner ℝ (w - T.pos p.2) u_b := by
                  intro w hw
                  -- Both `w` and `CT.vert (finRotate m a_sh)` lie on `segment p.1 p.2`, with `w`
                  -- before `CT.vert (finRotate m a_sh)` along `+u_p` (hence further along `-u_p`!).
                  have hdisp_e : T.pos p.2 - T.pos (CT.vert (finRotate m a_sh)) =
                      ‖T.pos p.2 - T.pos (CT.vert (finRotate m a_sh))‖ • (-u_b) := by
                    have h := sub_eq_norm_smul_unitDir (T.pos (CT.vert (finRotate m a_sh)))
                      (T.pos p.2)
                    have hdir_e : unitDir (T.pos (CT.vert (finRotate m a_sh))) (T.pos p.2) =
                      -u_b := by
                      rcases hsh_a.1 (right_mem_segment ℝ _ _) with ⟨sa, ta, hsa, _, hsata, heq⟩
                      have hsa_pos : 0 < sa := by
                        rcases eq_or_lt_of_le hsa with rfl | hp'
                        · exfalso; have : ta = 1 := by linarith
                          subst this; simp only [zero_smul, one_smul, zero_add] at heq
                          exact hne_ae (hnc_raw.2.1 heq.symm)
                        · exact hp'
                      rw [show -u_b = unitDir (T.pos p.1) (T.pos p.2) by
                        rw [show u_b = -CT.chainDir a_sh from hdir_b, neg_neg, hsh_a.2],
                        unitDir_eq, unitDir_eq,
                        show T.pos p.2 - T.pos (CT.vert (finRotate m a_sh)) =
                          sa • (T.pos p.2 - T.pos p.1) by
                          rw [← heq, show ta = 1 - sa by linarith]; module,
                        norm_smul, Real.norm_of_nonneg hsa_pos.le, smul_smul]
                      congr 1
                      have hLp : 0 < ‖T.pos p.2 - T.pos p.1‖ :=
                        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ (spec.hB_struct p hp).1
                          (hnc_raw.2.1 h.symm)))
                      field_simp [hsa_pos.ne', hLp.ne']
                    rwa [hdir_e] at h
                  rcases hw with ⟨s₁, t₁, hs₁, _, hst₁, rfl⟩
                  have hdisp_w : T.pos (CT.vert (finRotate m a_sh)) -
                      (s₁ • T.pos (CT.vert a_sh) + t₁ • T.pos (CT.vert (finRotate m a_sh))) =
                      (s₁ * ‖T.pos (CT.vert (finRotate m a_sh)) -
                        T.pos (CT.vert a_sh)‖) • (-u_b) := by
                    have hba : T.pos (CT.vert (finRotate m a_sh)) - T.pos (CT.vert a_sh) =
                        ‖T.pos (CT.vert (finRotate m a_sh)) - T.pos (CT.vert a_sh)‖ • (-u_b) := by
                      have h := sub_eq_norm_smul_unitDir (T.pos (CT.vert a_sh))
                        (T.pos (CT.vert (finRotate m a_sh)))
                      rw [(CT.chain_endpoints_dir hnc a_sh).2,
                        show CT.chainDir a_sh = -u_b by rw [show u_b =
                          -CT.chainDir a_sh from hdir_b,
                          neg_neg]] at h
                      exact h
                    rw [← smul_smul, ← hba, show t₁ = 1 - s₁ by linarith]; module
                  have hsplit : (s₁ • T.pos (CT.vert a_sh) +
                    t₁ • T.pos (CT.vert (finRotate m a_sh))) -
                      T.pos p.2 = -(T.pos p.2 - T.pos (CT.vert (finRotate m a_sh))) -
                      (T.pos (CT.vert (finRotate m a_sh)) -
                        (s₁ • T.pos (CT.vert a_sh) + t₁ • T.pos (CT.vert (finRotate m a_sh)))) := by
                    abel
                  rw [hsplit, hdisp_e, hdisp_w, smul_neg, smul_neg, neg_neg, sub_neg_eq_add,
                    inner_add_left, real_inner_smul_left, real_inner_smul_left,
                    real_inner_self_eq_norm_sq, hub_n, one_pow, mul_one, mul_one, norm_sub_rev]
                  nlinarith [mul_nonneg hs₁ (norm_nonneg (T.pos (CT.vert (finRotate m a_sh)) -
                    T.pos (CT.vert a_sh)))]
                obtain ⟨y_a, hy_a, hzy_a⟩ :=
                  mem_closedThickening_iff.mp (shavedPoly_edge_subset_thickening CT SP a_sh hza)
                have hdiff : |inner ℝ (z - y_a) u_b| ≤ 2 * SP.P.δ := by
                  calc |inner ℝ (z - y_a) u_b| ≤ ‖z - y_a‖ * ‖u_b‖ := abs_real_inner_le_norm _ _
                    _ ≤ 2 * SP.P.δ * 1 := by rw [hub_n]; linarith
                    _ = 2 * SP.P.δ := mul_one _
                have hsplit : z - T.pos (CT.vert b_ret) = (z - y_a) + (y_a - T.pos p.2) := by
                  rw [hvs_b]; abel
                rw [hsplit, inner_add_left]
                have h16δ : 16 * SP.P.δ ≤ G.d_vert := by
                  have := SP.P.hδ_sin
                  have : G.d_vert * G.s_sin ≤ G.d_vert * 1 :=
                    mul_le_mul_of_nonneg_left G.hs_sin_le G.hd_vert.le
                  linarith
                linarith [hdist_pt y_a hy_a, (abs_le.mp hdiff).1, h16δ, SP.P.hδ_pos]
              -- Now use `z ∈ (shavedPoly CT SP).edgeSet ℝ b_ret` to get `inner (z - p.2) n_b >
              -- SP.e₁`!
              have hsc_b := (shavedPoly_start_coords CT hmin hs SP b_ret).1 p hp hvs_b
              have hec_b := (shavedPoly_end_coords CT hmin hs SP b_ret).2.2 hnl_be
              rw [Polygon.edgeSet, affineSegment_eq_segment] at hzb
              rcases hzb with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
              have hcomb : s₀ • shavedPoly CT SP b_ret + t₀ • shavedPoly CT SP (finRotate m b_ret) -
                  T.pos (CT.vert b_ret) =
                  s₀ • (shavedPoly CT SP b_ret - T.pos (CT.vert b_ret)) +
                  t₀ • (shavedPoly CT SP (finRotate m b_ret) - T.pos (CT.vert b_ret)) := by
                calc _ = s₀ • shavedPoly CT SP b_ret + t₀ • shavedPoly CT SP (finRotate m b_ret) -
                        (s₀ + t₀) • T.pos (CT.vert b_ret) := by rw [hst₀, one_smul]
                  _ = _ := by module
              rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
                hsc_b.1] at hxz_ge
              rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
                hsc_b.2, hec_b.2.2 hnot_sh_b] at hhb_eq
              have hx1_le : inner ℝ (shavedPoly CT SP (finRotate m b_ret) - T.pos (CT.vert b_ret))
                  u_b ≤ G.D_max + SP.P.δ / 4 := by
                have hL_le := G.hD (CT.vert (finRotate m b_ret)) (CT.vert b_ret)
                linarith [(abs_le.mp hec_b.1).2]
              have ht_x : G.d_vert / 2 ≤ t₀ * (G.D_max + 2 * SP.P.δ) := by
                have h1 : t₀ * inner ℝ (shavedPoly CT SP (finRotate m b_ret) -
                  T.pos (CT.vert b_ret))
                    u_b ≤ t₀ * (G.D_max + SP.P.δ / 4) := mul_le_mul_of_nonneg_left hx1_le ht₀
                have hs_eq : s₀ = 1 - t₀ := by linarith
                rw [hs_eq] at hxz_ge
                nlinarith [SP.P.hδ_pos]
              have ht_h : t₀ * (SP.P.ε + SP.η_leg p) = SP.e₁ + SP.η_leg p := by
                have hs_eq : s₀ = 1 - t₀ := by linarith
                rw [hs_eq] at hhb_eq; linarith
              have hmul1 : (G.d_vert / 2) * (SP.P.ε + SP.η_leg p) ≤
                  (SP.e₁ + SP.η_leg p) * (G.D_max + 2 * SP.P.δ) := by
                calc (G.d_vert / 2) * (SP.P.ε + SP.η_leg p)
                    ≤ t₀ * (G.D_max + 2 * SP.P.δ) * (SP.P.ε + SP.η_leg p) :=
                      mul_le_mul_of_nonneg_right ht_x
                        (by linarith only [SP.P.hε_pos, SP.hη_leg_pos p hp])
                  _ = (t₀ * (SP.P.ε + SP.η_leg p)) * (G.D_max + 2 * SP.P.δ) := by ring
                  _ = (SP.e₁ + SP.η_leg p) * (G.D_max + 2 * SP.P.δ) := by rw [ht_h]
              have hret := SP.hη_leg_ret p hp
              have hpos_ep : 0 < SP.P.ε * G.d_vert := mul_pos SP.P.hε_pos G.hd_vert
              have hpos_ηd : 0 < SP.η_leg p * G.d_vert := mul_pos (SP.hη_leg_pos p hp) G.hd_vert
              linarith
          · -- `b_ret` does not start at `p.2`: both endpoints are non-leaves ⇒ `h_b = SP.P.ε`!
            exfalso
            have hnl_bs : ¬ IsLeafVertex T (CT.vert b_ret) :=
              hnl_of_leg _ (hsub_b (left_mem_segment ℝ _ _)) hvs_b
            have hhb_eq : inner ℝ (z - T.pos (CT.vert b_ret)) (CT.rightNormal b_ret) = SP.P.ε := by
              have h0 := ((shavedPoly_start_coords CT hmin hs SP b_ret).2.2 hnl_bs).2.2 hnot_sh_b
              have h1 := ((shavedPoly_end_coords CT hmin hs SP b_ret).2.2 hnl_be).2.2 hnot_sh_b
              rw [Polygon.edgeSet, affineSegment_eq_segment] at hzb
              rcases hzb with ⟨s₀, t₀, _, _, hst₀, rfl⟩
              have hcomb : s₀ • shavedPoly CT SP b_ret + t₀ • shavedPoly CT SP (finRotate m b_ret) -
                  T.pos (CT.vert b_ret) =
                  s₀ • (shavedPoly CT SP b_ret - T.pos (CT.vert b_ret)) +
                  t₀ • (shavedPoly CT SP (finRotate m b_ret) - T.pos (CT.vert b_ret)) := by
                calc _ = s₀ • shavedPoly CT SP b_ret + t₀ • shavedPoly CT SP (finRotate m b_ret) -
                        (s₀ + t₀) • T.pos (CT.vert b_ret) := by rw [hst₀, one_smul]
                  _ = _ := by module
              rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, h0, h1,
                ← add_mul, hst₀, one_mul]
            have hha_lo := (shavedPoly_shaved_edge_height_bounds CT hmin hs SP hp hsh_a hza).1
            rw [← show CT.rightNormal a_sh = -rot90 (unitDir (T.pos p.1) (T.pos p.2)) by
              rw [CornerTour.rightNormal_eq, hsh_a.2]] at hha_lo
            have he1_lt : SP.e₁ < SP.P.ε := by
              have := SP.he₁_sin; nlinarith [G.hs_sin_le, SP.P.hε_pos, SP.he₁_pos]
            linarith
        -- Now split Case B on whether `i` or `j` is shaved!
        by_cases hsh_i : IsShavedChain CT B i
        · obtain ⟨p, hp, hsh_p⟩ := hsh_i
          have hr1_mem : T.pos dr₁.1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
              T.pos dr₁.1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
            have hseg_r1 : segment ℝ (T.pos dr₁.1.1) (T.pos dr₁.1.2) ⊆
                segment ℝ (T.pos p.1) (T.pos p.2) := by
              refine Set.Subset.trans ?_ hsh_p.1
              rw [CT.chainSeg_eq_biUnion hnc i]
              exact fun x hx ↦ Set.mem_iUnion₂.mpr ⟨r₁, hr₁, hx⟩
            exact ⟨hseg_r1 (left_mem_segment ℝ _ _), hseg_r1 (right_mem_segment ℝ _ _)⟩
          exact Or.inl (hsh_vs_ret i j p hp hsh_p hdir_opp hht_opp hzi hzj
            ⟨r₂, hr₂, hrev.1 ▸ hr1_mem.2, hrev.2 ▸ hr1_mem.1⟩)
        · by_cases hsh_j : IsShavedChain CT B j
          · obtain ⟨p, hp, hsh_p⟩ := hsh_j
            have hr2_mem : T.pos dr₂.1.1 ∈ segment ℝ (T.pos p.1) (T.pos p.2) ∧
                T.pos dr₂.1.2 ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
              have hseg_r2 : segment ℝ (T.pos dr₂.1.1) (T.pos dr₂.1.2) ⊆
                  segment ℝ (T.pos p.1) (T.pos p.2) := by
                refine Set.Subset.trans ?_ hsh_p.1
                rw [CT.chainSeg_eq_biUnion hnc j]
                exact fun x hx ↦ Set.mem_iUnion₂.mpr ⟨r₂, hr₂, hx⟩
              exact ⟨hseg_r2 (left_mem_segment ℝ _ _), hseg_r2 (right_mem_segment ℝ _ _)⟩
            exact Or.inr (hsh_vs_ret j i p hp hsh_p (by rw [hdir_opp, neg_neg]) (by linarith)
              hzj hzi ⟨r₁, hr₁, hrev.2 ▸ hr2_mem.2, hrev.1 ▸ hr2_mem.1⟩)
          · -- Neither `i` nor `j` is shaved: same `hresolve_leaf` proof as `offsetPoly_isSimple`!
            have hleaf_chains : ∀ (k_L q : Fin m), IsLeafVertex T (CT.vert k_L) →
                ‖z - T.pos (CT.vert k_L)‖ < 2 * SP.P.δ → z ∈ (shavedPoly CT SP).edgeSet ℝ q →
                q = k_L ∨ q = (finRotate m).symm k_L := by
              intro k_L q hleaf hdist hzq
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
                  have hwq_ne : wq ≠ dL.1.2 := fun h ↦ hne_e (heq_eq.trans (h ▸ rfl))
                  have ⟨t₂, ht₂, hyq_ray⟩ :
                      ∃ t₂ : ℝ, 0 ≤ t₂ ∧
                        yq = T.pos dL.1.1 + t₂ • unitDir (T.pos dL.1.1) (T.pos wq) := by
                    rcases hyq_seg with ⟨s₂, t₂, _, ht₂, hst₂, rfl⟩
                    refine ⟨t₂ * ‖T.pos wq - T.pos dL.1.1‖, mul_nonneg ht₂ (norm_nonneg _), ?_⟩
                    rw [show s₂ = 1 -
                      t₂ by linarith, ← smul_smul, ← sub_eq_norm_smul_unitDir]; module
                  have hvL_ray : T.pos dL.1.2 = T.pos dL.1.1 +
                      ‖T.pos dL.1.2 - T.pos dL.1.1‖ • unitDir (T.pos dL.1.1) (T.pos dL.1.2) := by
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
                    (r := 4 * SP.P.δ) hu1_n hu2_n hud_ne (norm_nonneg _) ht₂
                    (by linarith [SP.P.hδ_pos])
                    (by rw [← hvL_ray, sub_self, norm_zero]; linarith [SP.P.hδ_pos])
                    (by rw [← hyq_ray, norm_sub_rev]; exact hye_dist.le)
                  have hgap_v := G.hgap dL.1.1 dL.1.2 wq dL.2 hwwq hwq_ne.symm
                  have hsq_le : Real.sqrt (2 / (1 - inner ℝ (unitDir (T.pos dL.1.1) (T.pos dL.1.2))
                      (unitDir (T.pos dL.1.1) (T.pos wq)))) ≤ Real.sqrt (2 / G.c_gap) :=
                    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) G.hc_gap hgap_v)
                  have h1 := mul_le_mul_of_nonneg_right (show 1 + 2 * Real.sqrt (2 / (1 - inner ℝ
                      (unitDir (T.pos dL.1.1) (T.pos dL.1.2))
                      (unitDir (T.pos dL.1.1) (T.pos wq)))) ≤ 1 + 2 * Real.sqrt (2 / G.c_gap) by
                      linarith) (show (0 : ℝ) ≤ 4 * SP.P.δ by linarith [SP.P.hδ_pos])
                  linarith [G.hvert dL.1.2 dL.1.1 dL.2.ne', SP.P.hδ_ray, SP.P.hδ_pos]
              have hdq_cases : dq = CT.chainDart k_L 1 ∨
                  dq = CT.chainDart ((finRotate m).symm k_L)
                    (CT.chainLen ((finRotate m).symm k_L)) := by
                have h1_eq : CT.chainDart k_L 1 = ⟨(dL.1.2, dL.1.1), dL.2.symm⟩ := by
                  rw [CornerTour.chainDart_eq, Function.iterate_one]
                  exact nextDart_at_leaf hnc hleaf
                have h2_eq : CT.chainDart ((finRotate m).symm k_L)
                    (CT.chainLen ((finRotate m).symm k_L)) = dL := by
                  rw [CornerTour.chainDart_eq, CT.chain_end, Equiv.apply_symm_apply]
                rcases Sym2.eq_iff.mp heq_eq_eL with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr (h2_eq.symm ▸ Subtype.ext (Prod.ext h1 h2))
                · exact Or.inl (h1_eq.symm ▸ Subtype.ext (Prod.ext h1 h2))
              rcases hdq_cases with h1 | h2
              · left; exact congrArg Sigma.fst ((CT.dart_mem_unique_chain dq).unique
                  (y₁ := ⟨q, ⟨rq, (Finset.mem_Icc.mp hrq).1, (Finset.mem_Icc.mp hrq).2⟩⟩)
                  (y₂ := ⟨k_L, ⟨1, le_rfl, CT.chainLen_pos k_L⟩⟩) rfl h1.symm)
              · right; exact congrArg Sigma.fst ((CT.dart_mem_unique_chain dq).unique
                  (y₁ := ⟨q, ⟨rq, (Finset.mem_Icc.mp hrq).1, (Finset.mem_Icc.mp hrq).2⟩⟩)
                  (y₂ := ⟨(finRotate m).symm k_L, ⟨CT.chainLen _, CT.chainLen_pos _, le_rfl⟩⟩)
                  rfl h2.symm)
            have hresolve_leaf : ∀ k_L : Fin m, IsLeafVertex T (CT.vert k_L) →
                ‖z - T.pos (CT.vert k_L)‖ < 2 * SP.P.δ →
                (j = finRotate m i ∧ z = shavedPoly CT SP j) ∨
                (i = finRotate m j ∧ z = shavedPoly CT SP i) := by
              intro k_L hleaf hdist
              rcases hleaf_chains k_L i hleaf hdist hzi with hi_k | hi_prev <;>
              rcases hleaf_chains k_L j hleaf hdist hzj with hj_k | hj_prev
              · exact (hij (hi_k.trans hj_k.symm)).elim
              · have hi_eq : i = finRotate m j := by rw [hi_k, hj_prev, Equiv.apply_symm_apply]
                exact Or.inr ⟨hi_eq,
                  shavedPoly_consec_leaf_inter CT hmin hs SP hi_eq (hi_k ▸ hleaf) hzj hzi⟩
              · have hj_eq : j = finRotate m i := by rw [hj_k, hi_prev, Equiv.apply_symm_apply]
                exact Or.inl ⟨hj_eq,
                  shavedPoly_consec_leaf_inter CT hmin hs SP hj_eq (hj_k ▸ hleaf) hzi hzj⟩
              · exact (hij (hi_prev.trans hj_prev.symm)).elim
            rcases shavedPoly_nonshaved_height_or_leaf CT hmin hs SP hsh_i hzi with
              hi_pos | ⟨hl0, _, _, hdist⟩ | ⟨hl1, _, _, hdist⟩
            · rcases shavedPoly_nonshaved_height_or_leaf CT hmin hs SP hsh_j hzj with
                hj_pos | ⟨hl0, _, _, hdist⟩ | ⟨hl1, _, _, hdist⟩
              · linarith
              · exact hresolve_leaf j hl0 hdist
              · exact hresolve_leaf (finRotate m j) hl1 hdist
            · exact hresolve_leaf i hl0 hdist
            · exact hresolve_leaf (finRotate m i) hl1 hdist
      · -- Case C: `e₁ ≠ e₂`, sharing a common non-leaf vertex `v`!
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
        have hv_nl : ¬ IsLeafVertex T v := fun hlv ↦ by
          obtain ⟨w₀, _, huniq⟩ := (isLeafVertex_iff T v).mp hlv
          exact hw_ne ((huniq w₁ hvw₁).trans (huniq w₂ hvw₂).symm)
        have ⟨t₁, ht₁, hy₁_ray⟩ :
            ∃ t₁ : ℝ, 0 ≤ t₁ ∧ y₁ = T.pos v + t₁ • unitDir (T.pos v) (T.pos w₁) := by
          rcases hy₁_seg with ⟨s₁, t₁, _, ht₁, hst₁, rfl⟩
          refine ⟨t₁ * ‖T.pos w₁ - T.pos v‖, mul_nonneg ht₁ (norm_nonneg _), ?_⟩
          rw [show s₁ = 1 - t₁ by linarith, ← smul_smul, ← sub_eq_norm_smul_unitDir]; module
        have ⟨t₂, ht₂, hy₂_ray⟩ :
            ∃ t₂ : ℝ, 0 ≤ t₂ ∧ y₂ = T.pos v + t₂ • unitDir (T.pos v) (T.pos w₂) := by
          rcases hy₂_seg with ⟨s₂, t₂, _, ht₂, hst₂, rfl⟩
          refine ⟨t₂ * ‖T.pos w₂ - T.pos v‖, mul_nonneg ht₂ (norm_nonneg _), ?_⟩
          rw [show s₂ = 1 - t₂ by linarith, ← smul_smul, ← sub_eq_norm_smul_unitDir]; module
        have hu1_n : ‖unitDir (T.pos v) (T.pos w₁)‖ = 1 :=
          norm_unitDir (fun h ↦ hvw₁.ne (hnc_raw.2.1 h))
        have hu2_n : ‖unitDir (T.pos v) (T.pos w₂)‖ = 1 :=
          norm_unitDir (fun h ↦ hvw₂.ne (hnc_raw.2.1 h))
        have hud_ne : unitDir (T.pos v) (T.pos w₁) ≠ unitDir (T.pos v) (T.pos w₂) := fun h ↦
          hw_ne (noncrossing_dirAngle_inj hnc hvw₁ hvw₂
            ((unitDir_eq_iff_dirAngle_eq (fun h' ↦ hvw₁.ne (hnc_raw.2.1 h'))
              (fun h' ↦ hvw₂.ne (hnc_raw.2.1 h'))).mp h))
        have hz_close : ‖z - T.pos v‖ < G.d_vert / 2 := by
          have hle := norm_sub_le_of_close_two_rays (v := T.pos v) (z := z) (r := 2 * SP.P.δ)
            hu1_n hu2_n hud_ne ht₁ ht₂ (by linarith [SP.P.hδ_pos])
            (by rwa [← hy₁_ray]) (by rwa [← hy₂_ray])
          have hgap_v := G.hgap v w₁ w₂ hvw₁ hvw₂ hw_ne
          have hsq_le : Real.sqrt (2 / (1 - inner ℝ (unitDir (T.pos v) (T.pos w₁))
              (unitDir (T.pos v) (T.pos w₂)))) ≤ Real.sqrt (2 / G.c_gap) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) G.hc_gap hgap_v)
          have h1 := mul_le_mul_of_nonneg_right (show 1 + 2 * Real.sqrt (2 / (1 - inner ℝ
              (unitDir (T.pos v) (T.pos w₁)) (unitDir (T.pos v) (T.pos w₂)))) ≤
              1 + 2 * Real.sqrt (2 / G.c_gap) by linarith)
              (show (0 : ℝ) ≤ 2 * SP.P.δ by linarith [SP.P.hδ_pos])
          linarith [SP.P.hδ_ray, SP.P.hδ_pos]
        exact shavedPoly_inter_at_nonleaf CT hmin hs SP hij hv_nl hr₁ hr₂ hv₁ hv₂ hzi hzj hz_close

end MainSimplicity

end Papers.arxiv_2303_04350
