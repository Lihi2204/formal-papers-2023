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

public import Papers.arxiv_2303_04350.RainbowScanCasesBA1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covering-Tree Scan Step: Case A2-4cup (`arXiv:2303.04350`, Section 4)

This module proves `tri_interior_x_bounds` and **Case A2-4cup** (`scanStep_caseA2_4cup`,
`main.tex:520`) of the 5-point scan step for **Theorem 4 (`\label{tree-polygon-thr}`,
`main.tex:476-542`)** and **Theorem 3 (`\label{polygon-thr}`, `main.tex:465-468`)**.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

section CaseA2Cup

/-- Any point `v` strictly inside a positively oriented triangle `△ l d r` with `l 0 < d 0 < r 0`
satisfies `l 0 < v 0 < r 0`. -/
theorem tri_interior_x_bounds {l d r v : EuclideanSpace ℝ (Fin 2)}
    (hld : l 0 < d 0) (hdr : d 0 < r 0) (hΔ : 0 < orient2 l d r)
    (h1 : 0 < orient2 l d v) (h2 : 0 < orient2 d r v) (h3 : 0 < orient2 r l v) :
    l 0 < v 0 ∧ v 0 < r 0 := by
  have hsum : orient2 d r v + orient2 r l v + orient2 l d v = orient2 l d r := by
    simp only [orient2_eq]; ring
  have hbar : orient2 d r v * l 0 + orient2 r l v * d 0 + orient2 l d v * r 0 =
      orient2 l d r * v 0 := by
    simp only [orient2_eq]; ring
  have hlo : 0 < orient2 l d r * (v 0 - l 0) := by
    have hrel : orient2 l d r * (v 0 - l 0) =
        orient2 r l v * (d 0 - l 0) + orient2 l d v * (r 0 - l 0) := by
      linear_combination -hbar + l 0 * hsum
    rw [hrel]
    exact add_pos (mul_pos h3 (sub_pos.mpr hld)) (mul_pos h1 (sub_pos.mpr (hld.trans hdr)))
  have hhi : 0 < orient2 l d r * (r 0 - v 0) := by
    have hrel : orient2 l d r * (r 0 - v 0) =
        orient2 d r v * (r 0 - l 0) + orient2 r l v * (r 0 - d 0) := by
      linear_combination hbar - r 0 * hsum
    rw [hrel]
    exact add_pos (mul_pos h2 (sub_pos.mpr (hld.trans hdr))) (mul_pos h3 (sub_pos.mpr hdr))
  exact ⟨sub_pos.mp (pos_of_mul_pos_right hlo hΔ.le),
    sub_pos.mp (pos_of_mul_pos_right hhi hΔ.le)⟩

/-- **Case A2-4cup** (`main.tex:520`): given `b < c` in `{pts (m+1), pts (m+2), pts (m+3)}`
forming a 4-cup `(l, b, c, r)` (`0 < orient2 l b c` and `0 < orient2 b c r`), with third point
`a`, we set `x = ℓ(l, b) ∩ ℓ(c, r)`, shoot `x → l` leftward to `f`, attach `f—x`, `x—r`, and the
leg `x—a` (recorded in `B`), using `+3` segments and `+≤1` fork multiplicity. -/
theorem scanStep_caseA2_4cup {k : ℕ} {hk2 : 2 ≤ k}
    {P K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P)
    (hKP : K ⊆ P) (hFP : F ⊆ P) (hKF : Disjoint K F)
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} (hpts_K : ∀ i, pts i ∈ K)
    (hpts_surj : ∀ z ∈ K, ∃ i : Fin k, pts i = z)
    (hpts_mono : StrictMono (fun i ↦ (pts i) 0))
    {M_Y : ℝ} (hMY_int : ∀ i j : Fin k, 0 < i.1 → i < j →
      -M_Y < lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) ∧
      lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) < M_Y)
    {m : ℕ} {hm2 : 2 ≤ m} (hm5 : m + 5 ≤ k)
    (st : RainbowScanState hk2 K F pts M_Y m hm2 (by omega))
    {a_idx b_idx c_idx : Fin k}
    (ha_range : m + 1 ≤ a_idx.1 ∧ a_idx.1 ≤ m + 3)
    (hb_ge : m + 1 ≤ b_idx.1) (hbc : b_idx < c_idx) (hc_le : c_idx.1 ≤ m + 3)
    (hab_ne : a_idx ≠ b_idx) (hac_ne : a_idx ≠ c_idx)
    (hall3 : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 3 → j = a_idx ∨ j = b_idx ∨ j = c_idx)
    (hcup1 : 0 < orient2 (pts ⟨m, by omega⟩) (pts b_idx) (pts c_idx))
    (hcup2 : 0 < orient2 (pts b_idx) (pts c_idx) (pts ⟨m + 4, by omega⟩)) :
    Nonempty (RainbowScanState hk2 K F pts M_Y (m + 5) (by omega) hm5) := by
  classical
  set l' := pts ⟨m - 1, by omega⟩
  set l := pts ⟨m, by omega⟩
  set a := pts a_idx
  set b := pts b_idx
  set c := pts c_idx
  set r := pts ⟨m + 4, by omega⟩
  set x₀ := (pts ⟨0, by omega⟩) 0
  have hl'_eq : st.T.pos st.vl = l' := st.hvl_pos
  have hl'_lt_l : l' 0 < l 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hl_lt_a : l 0 < a 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have ha_lt_r : a 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hl_lt_b : l 0 < b 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hb_lt_c : b 0 < c 0 := hpts_mono hbc
  have hc_lt_r : c 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hl_lt_r : l 0 < r 0 := (hl_lt_b.trans hb_lt_c).trans hc_lt_r
  have hx₀_lt_l : x₀ < l 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hdiv_step : ((m + 5) - 2) / 5 = (m - 2) / 5 + 1 := by omega
  have hsl1 : slope l b < slope b c := (orient2_pos_iff_slope_lt hl_lt_b hb_lt_c).mp hcup1
  have hsl2 : slope b c < slope c r := (orient2_pos_iff_slope_lt hb_lt_c hc_lt_r).mp hcup2
  have hsl_lt : slope l b < slope c r := hsl1.trans hsl2
  set x := lineInter l b c r
  have hD_pos : 0 < cross2 (b - l) (r - c) := by
    rw [cross2_sub_eq_mul_slope_sub hl_lt_b.ne hc_lt_r.ne]
    exact mul_pos (mul_pos (sub_pos.mpr hl_lt_b) (sub_pos.mpr hc_lt_r)) (sub_pos.mpr hsl_lt)
  have hx_on_lb : orient2 l b x = 0 := orient2_lineInter_left _ _ _ _
  have hx_on_cr : orient2 c r x = 0 := orient2_lineInter_right hD_pos.ne'
  have hb_lt_x : b 0 < x 0 := by
    have hrel : (b 0 - l 0) * orient2 c r b = (x 0 - b 0) * cross2 (b - l) (r - c) := by
      rw [orient2_eq] at hx_on_lb hx_on_cr
      simp only [orient2_eq, cross2_eq, PiLp.sub_apply]
      linear_combination -(r 0 - c 0) * hx_on_lb + (b 0 - l 0) * hx_on_cr
    have hcyc : orient2 c r b = orient2 b c r := by simp only [orient2_eq]; ring
    have hprod : 0 < (x 0 - b 0) * cross2 (b - l) (r - c) :=
      hrel ▸ mul_pos (sub_pos.mpr hl_lt_b) (hcyc ▸ hcup2)
    exact sub_pos.mp (pos_of_mul_pos_left hprod hD_pos.le)
  have hx_lt_c : x 0 < c 0 := by
    have hrel : (r 0 - c 0) * orient2 l b c = (c 0 - x 0) * cross2 (b - l) (r - c) := by
      rw [orient2_eq] at hx_on_lb hx_on_cr
      simp only [orient2_eq, cross2_eq, PiLp.sub_apply]
      linear_combination (r 0 - c 0) * hx_on_lb - (b 0 - l 0) * hx_on_cr
    have hprod : 0 < (c 0 - x 0) * cross2 (b - l) (r - c) :=
      hrel ▸ mul_pos (sub_pos.mpr hc_lt_r) hcup1
    exact sub_pos.mp (pos_of_mul_pos_left hprod hD_pos.le)
  have hl_lt_x : l 0 < x 0 := hl_lt_b.trans hb_lt_x
  have hx_lt_r : x 0 < r 0 := hx_lt_c.trans hc_lt_r
  have hb_mem_lx : b ∈ segment ℝ l x := by
    have hor0 : orient2 l x b = 0 := by
      have : orient2 l x b = -orient2 l b x := by simp only [orient2_eq]; ring
      rw [this, hx_on_lb, neg_zero]
    exact mem_segment_of_orient2_zero hl_lt_b.le hb_lt_x.le hl_lt_x hor0
  have hc_mem_xr : c ∈ segment ℝ x r := by
    have hor0 : orient2 x r c = 0 := by
      have : orient2 x r c = -orient2 c r x := by simp only [orient2_eq]; ring
      rw [this, hx_on_cr, neg_zero]
    exact mem_segment_of_orient2_zero hx_lt_c.le hc_lt_r.le hx_lt_r hor0
  have hT0_le_l' : ∀ z ∈ st.T.pointSet, z 0 ≤ l' 0 := fun z hz ↦
    tree_pointSet_x_le (fun u ↦ by
      by_cases hu : u = st.vl
      · rw [hu, hl'_eq]
      · exact (st.hleft u hu).le) hz
  -- Step 1: shoot leftward ray `x → l` on `st.T` and attach `f—x` via `attachSegAtPoint_full`!
  have hdisj_xl : segment ℝ x l ∩ st.T.pointSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz_xl, hz_T⟩
    linarith [hT0_le_l' z hz_T, seg_x_gt_of_endpoints (hl'_lt_l.trans hl_lt_x) hl'_lt_l hz_xl]
  have hint_xl : -M_Y < lineInterceptAt x₀ x l ∧ lineInterceptAt x₀ x l < M_Y := by
    have h0 := hMY_int ⟨m, by omega⟩ b_idx (by dsimp only; omega) (Fin.mk_lt_mk.mpr (by omega))
    have heq : lineInterceptAt x₀ x l = lineInterceptAt x₀ b l := by
      rw [lineInterceptAt_symm hl_lt_x.ne', lineInterceptAt_symm hl_lt_b.ne']
      exact (lineInterceptAt_of_orient2_zero hl_lt_b.ne hl_lt_x.ne hx_on_lb).symm
    rwa [heq]
  rw [lineInterceptAt_eq] at hint_xl
  obtain ⟨f, hf_T, hl_open, hinter_fx, hf_lt_l, hor_xlf⟩ :=
    exists_firstHit_leftRay st.hbar hx₀_lt_l hl_lt_x hdisj_xl hint_xl.1 hint_xl.2
  have hfx_ne : f ≠ x := fun h ↦ (hf_lt_l.trans hl_lt_x).ne (congrArg (· 0) h)
  have hf_on_lb : orient2 l b f = 0 := by
    have h1 : orient2 l x f = 0 := by
      have : orient2 l x f = -orient2 x l f := by simp only [orient2_eq]; ring
      rw [this, hor_xlf, neg_zero]
    exact (orient2_eq_zero_iff_of_collinear (fun h ↦ hl_lt_b.ne (congrArg (· 0) h))
      (fun h ↦ hl_lt_x.ne (congrArg (· 0) h)) hx_on_lb).mp h1
  obtain ⟨e1, T1, M1, vx1, vf1, ι1, hnc1, hM1, hpts1, htf1, hvx1_pos, hvf1_pos, hadj_fx, hdeg_vx1,
    hι1_inj, hι1_pos, hvert1, hleaf1, hnl1, hnbr1⟩ :=
    attachSegAtPoint_full st.hnc st.hM hf_T hfx_ne hinter_fx
  have hfx_no_F : ∀ z ∈ F, z ∉ segment ℝ f x := by
    intro z hz hzf
    have hz_fx : orient2 f x z = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hzf
    have hz_lb : orient2 l b z = 0 :=
      (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hl_lt_b.ne (congrArg (· 0) h))
        hfx_ne hf_on_lb hx_on_lb).mp hz_fx
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K ⟨m, by omega⟩))
      (hKP (hpts_K b_idx)) (hFP hz) (fun h ↦ hl_lt_b.ne (congrArg (· 0) h))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m, by omega⟩) (h ▸ hz))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K b_idx) (h ▸ hz)) hz_lb
  have hray1_no_B : ∀ pb ∈ st.B, st.T.pos pb.2 ≠ f ∧
      (st.T.pos pb.1 = f → orient2 (st.T.pos pb.1) (st.T.pos pb.2) x ≠ 0) := by
    intro pb hpb
    have hpb_K : st.T.pos pb.2 ∈ K := st.hB_leafK pb hpb
    have hpb_lt : (st.T.pos pb.2) 0 < l 0 := (st.hB_xrange pb hpb).2.trans hl'_lt_l
    have hne_lb_pb : orient2 l b (st.T.pos pb.2) ≠ 0 :=
      orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K ⟨m, by omega⟩))
        (hKP (hpts_K b_idx)) (hKP hpb_K) (fun h ↦ hl_lt_b.ne (congrArg (· 0) h))
        (fun h ↦ hpb_lt.ne' (congrArg (· 0) h))
        (fun h ↦ (hpb_lt.trans hl_lt_b).ne' (congrArg (· 0) h))
    refine ⟨fun hEq ↦ hne_lb_pb (hEq ▸ hf_on_lb), fun hEq hor0 ↦ hne_lb_pb ?_⟩
    rw [hEq] at hor0
    have hor0' : orient2 f x (st.T.pos pb.2) = 0 := by
      have : orient2 f x (st.T.pos pb.2) = -orient2 f (st.T.pos pb.2) x := by
        simp only [orient2_eq]; ring
      linarith
    exact (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hl_lt_b.ne (congrArg (· 0) h))
      hfx_ne hf_on_lb hx_on_lb).mp hor0'
  have hBF1 := attachFull_preserve_BF hpts1 hι1_inj hι1_pos hvert1 hleaf1 hnl1 hnbr1 hfx_no_F
    st.hF_no_vert st.hB_struct st.hB_disj st.hB_leafK st.hB_noK st.hB_noncol st.hF_only_B
    hray1_no_B
  let B1 := st.B.image (Prod.map ι1 ι1)
  have hB1_xlt : ∀ pb ∈ B1, (T1.pos pb.1) 0 < l' 0 ∧ (T1.pos pb.2) 0 < l' 0 := by
    intro pb hpb
    rcases Finset.mem_image.mp hpb with ⟨pb0, hpb0, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, hι1_pos]
    exact st.hB_xrange pb0 hpb0
  have hleft1 : ∀ u : Fin (e1 + 1), u ≠ vx1 → (T1.pos u) 0 < (T1.pos vx1) 0 := by
    intro u hu
    rw [hvx1_pos]
    rcases hvert1 u with h1 | h2 | ⟨i0, hi0⟩
    · have hnc1_raw := (GeometricTree.isNoncrossing_iff T1).mp hnc1
      exact (hu (hnc1_raw.2.1 (h1.trans hvx1_pos.symm))).elim
    · rw [h2]; exact hf_lt_l.trans hl_lt_x
    · rw [hi0]; exact (hT0_le_l' _ (st.T.pos_mem_pointSet i0)).trans_lt (hl'_lt_l.trans hl_lt_x)
  -- Step 2: attach `x—r` at `vx1` → `T2` (`s + 2` segs, `+0` fork).
  have hinter12 : segment ℝ (T1.pos vx1) r ∩ T1.pointSet = {T1.pos vx1} :=
    seg_right_inter_tree hleft1 (hvx1_pos.symm ▸ hx_lt_r)
  have hsp2 := attachNewSegAtVertex_spec hnc1 hM1
    (fun h ↦ hx_lt_r.ne (hvx1_pos ▸ congrArg (· 0) h)) hinter12
  let T2 := T1.addLeaf vx1 r
  let M2 := attachNewSegPart M1 vx1
  have htf2 : totalForkMultiplicity T2 M2 = totalForkMultiplicity T1 M1 :=
    hsp2.2.2.2.2 (rightmost_not_in_openSegment hM1 hleft1)
  have hxr_no_F : ∀ z ∈ F, z ∉ segment ℝ (T1.pos vx1) r := by
    intro z hz hzr
    rw [hvx1_pos] at hzr
    have hz_xr : orient2 x r z = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hzr
    have hz_cr : orient2 c r z = 0 :=
      (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
        (fun h ↦ hx_lt_r.ne (congrArg (· 0) h)) hx_on_cr (orient2_self_right _ _)).mp hz_xr
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K c_idx))
      (hKP (hpts_K ⟨m + 4, by omega⟩)) (hFP hz) (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K c_idx) (h ▸ hz))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m + 4, by omega⟩) (h ▸ hz)) hz_cr
  have hBF2 := addLeaf_preserve_BF hxr_no_F hBF1.1 hBF1.2.1 hBF1.2.2.1 hBF1.2.2.2.1
    hBF1.2.2.2.2.1 hBF1.2.2.2.2.2.1 hBF1.2.2.2.2.2.2
    (fun pb hpb hEq ↦ by
      have h1 := (hB1_xlt pb hpb).2
      have h2 := congrArg (· 0) (congrArg T1.pos hEq); rw [hvx1_pos] at h2; linarith)
    (fun pb hpb hEq ↦ by
      exfalso; have h1 := (hB1_xlt pb hpb).1
      have h2 := congrArg (· 0) (congrArg T1.pos hEq); rw [hvx1_pos] at h2; linarith)
  let B2 := B1.image (Prod.map Fin.castSucc Fin.castSucc)
  have hT2_pts : T2.pointSet = st.T.pointSet ∪ segment ℝ f x ∪ segment ℝ x r := by
    rw [hsp2.2.2.1, hpts1, hvx1_pos]
  -- Step 3: attach `x—a` at `vx1.castSucc` → `T3` (`s + 3` segs, `+0` fork), and add leg to `B`!
  have hne_lb_a : orient2 l b a ≠ 0 :=
    orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K ⟨m, by omega⟩)) (hKP (hpts_K b_idx))
      (hKP (hpts_K a_idx)) (fun h ↦ hl_lt_b.ne (congrArg (· 0) h))
      (fun h ↦ hl_lt_a.ne (congrArg (· 0) h))
      (fun h ↦ hab_ne.symm (hpts_mono.injective (congrArg (· 0) h)))
  have hne_cr_a : orient2 c r a ≠ 0 :=
    orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K c_idx)) (hKP (hpts_K ⟨m + 4, by omega⟩))
      (hKP (hpts_K a_idx)) (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
      (fun h ↦ hac_ne.symm (hpts_mono.injective (congrArg (· 0) h)))
      (fun h ↦ ha_lt_r.ne' (congrArg (· 0) h))
  have hxa_ne : x ≠ a := fun h ↦ hne_lb_a (h ▸ hx_on_lb)
  have hinter23 : segment ℝ (T2.pos vx1.castSucc) a ∩ T2.pointSet = {T2.pos vx1.castSucc} := by
    simp only [GeometricTree.addLeaf_pos_castSucc, hvx1_pos, T2]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz_xa, hz_T2⟩
      rw [hT2_pts] at hz_T2
      rcases hz_T2 with (h0 | h1) | h2
      · linarith [hT0_le_l' z h0, seg_x_gt_of_endpoints (hl'_lt_l.trans hl_lt_x)
          (hl'_lt_l.trans hl_lt_a) hz_xa]
      · by_contra hzx
        have hz_lb : orient2 l b z = 0 :=
          (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hl_lt_b.ne (congrArg (· 0) h))
            hfx_ne hf_on_lb hx_on_lb).mp
            (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) h1)
        have hxa_lb : orient2 x l a = 0 := by
          have hz_xl : orient2 x l z = 0 := by
            have h := (orient2_eq_zero_iff_of_collinear (fun h ↦ hl_lt_b.ne (congrArg (· 0) h))
              (fun h ↦ hl_lt_x.ne (congrArg (· 0) h)) hx_on_lb).mpr hz_lb
            have : orient2 x l z = -orient2 l x z := by simp only [orient2_eq]; ring
            linarith
          by_contra hne
          exact ((orient2_ne_zero_of_mem_segment_ne_left hz_xa hzx).mpr hne) hz_xl
        have ha_lb : orient2 l b a = 0 := by
          have h1' : orient2 l x a = 0 := by
            have : orient2 l x a = -orient2 x l a := by simp only [orient2_eq]; ring
            linarith
          exact (orient2_eq_zero_iff_of_collinear (fun h ↦ hl_lt_b.ne (congrArg (· 0) h))
            (fun h ↦ hl_lt_x.ne (congrArg (· 0) h)) hx_on_lb).mp h1'
        exact hne_lb_a ha_lb
      · by_contra hzx
        have hz_cr : orient2 c r z = 0 :=
          (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
            (fun h ↦ hx_lt_r.ne (congrArg (· 0) h)) hx_on_cr (orient2_self_right _ _)).mp
            (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) h2)
        have hxa_xr : orient2 x r a = 0 := by
          have hz_xr : orient2 x r z = 0 :=
            (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
              (fun h ↦ hx_lt_r.ne (congrArg (· 0) h)) hx_on_cr (orient2_self_right _ _)).mpr hz_cr
          by_contra hne
          exact ((orient2_ne_zero_of_mem_segment_ne_left hz_xa hzx).mpr hne) hz_xr
        have ha_cr : orient2 c r a = 0 :=
          (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
            (fun h ↦ hx_lt_r.ne (congrArg (· 0) h)) hx_on_cr (orient2_self_right _ _)).mp hxa_xr
        exact hne_cr_a ha_cr
    · rintro rfl
      exact ⟨left_mem_segment ℝ _ _, hT2_pts ▸ Or.inr (left_mem_segment ℝ x r)⟩
  have hsp3 := attachNewSegAtVertex_spec hsp2.1 hsp2.2.1
    (by simpa [T2, hvx1_pos] using hxa_ne) hinter23
  let T3 := T2.addLeaf vx1.castSucc a
  let M3 := attachNewSegPart M2 vx1.castSucc
  -- Prove `T2.pos vx1.castSucc` (= `x`) is NOT in `openSegment` of any segment of `M2`
  -- using only `hT2_pts` and the non-collinearity `cross2 (b - l) (r - c) > 0`!
  have hvx_not_open2 : ∀ i : Fin (st.s + 2),
      T2.pos vx1.castSucc ∉ openSegment ℝ (T2.pos (M2 i).startV) (T2.pos (M2 i).endV) := by
    intro i hx_in
    simp only [GeometricTree.addLeaf_pos_castSucc, hvx1_pos, T2] at hx_in
    set A := T2.pos (M2 i).startV
    set B := T2.pos (M2 i).endV
    have hM2_raw := (isSegmentPartition_iff T2 M2).mp hsp2.2.1
    have hseg_sub : segment ℝ A B ⊆ T2.pointSet := by
      intro z hz
      rw [← (hM2_raw.1 i).2.2.2] at hz
      simp only [Set.mem_iUnion, exists_prop] at hz
      rcases hz with ⟨e₀, he₀, hze₀⟩
      induction e₀ using Sym2.ind with
      | _ u v =>
        have huv : T2.graph.Adj u v := (SimpleGraph.mem_edgeSet ..).mp ((hM2_raw.1 i).2.1 he₀)
        rw [GeometricTree.sym2Segment_mk] at hze₀
        exact T2.segment_subset_pointSet huv hze₀
    have hAB_ne : A ≠ B := fun h ↦
      (hM2_raw.1 i).1 (((GeometricTree.isNoncrossing_iff T2).mp hsp2.1).2.1 h)
    -- Every point `z ∈ T2.pointSet` with `z 0 = x 0` equals `x`, so `A 0 ≠ B 0`!
    have hT2_eqx : ∀ z ∈ T2.pointSet, z 0 = x 0 → z = x := by
      intro z hz hz0
      rw [hT2_pts] at hz
      rcases hz with (h0 | h1) | h2
      · linarith [hT0_le_l' z h0]
      · rcases h1 with ⟨s₁, t₁, hs₁, _, hst₁, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz0
        have hs0 : s₁ = 0 := by
          have : s₁ * (x 0 - f 0) = 0 := by linear_combination -hz0 + x 0 * hst₁
          exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (hf_lt_l.trans hl_lt_x).ne')
        have ht1 : t₁ = 1 := by linarith
        subst hs0; subst ht1; simp
      · rcases h2 with ⟨s₁, t₁, _, ht₁, hst₁, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz0
        have ht0 : t₁ = 0 := by
          have : t₁ * (r 0 - x 0) = 0 := by linear_combination hz0 - x 0 * hst₁
          exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hx_lt_r.ne')
        have hs1 : s₁ = 1 := by linarith
        subst ht0; subst hs1; simp
    -- Pick the endpoint `P_lo` with `P_lo 0 < x 0` and `P_hi` with `x 0 < P_hi 0`:
    have hex_pair : ∃ P_lo P_hi : EuclideanSpace ℝ (Fin 2),
        P_lo 0 < x 0 ∧ x 0 < P_hi 0 ∧ x ∈ openSegment ℝ P_lo P_hi ∧
        segment ℝ P_lo P_hi ⊆ T2.pointSet := by
      rcases hx_in with ⟨s₁, t₁, hs₁, ht₁, hst₁, hEq⟩
      have hx0 : s₁ * A 0 + t₁ * B 0 = x 0 := by
        have := congrArg (· 0) hEq
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
      rcases lt_trichotomy (A 0) (B 0) with hlt | heq | hgt
      · refine ⟨A, B, ?_, ?_, ⟨s₁, t₁, hs₁, ht₁, hst₁, hEq⟩, hseg_sub⟩
        · have : x 0 - A 0 = t₁ * (B 0 - A 0) := by linear_combination -hx0 + A 0 * hst₁
          linarith [mul_pos ht₁ (sub_pos.mpr hlt)]
        · have : B 0 - x 0 = s₁ * (B 0 - A 0) := by linear_combination hx0 - B 0 * hst₁
          linarith [mul_pos hs₁ (sub_pos.mpr hlt)]
      · exfalso
        have hAx : A 0 = x 0 := by linear_combination hx0 - A 0 * hst₁ + t₁ * heq
        have hA_eq := hT2_eqx A (hseg_sub (left_mem_segment ℝ A B)) hAx
        have hB_eq := hT2_eqx B (hseg_sub (right_mem_segment ℝ A B)) (heq.symm.trans hAx)
        exact hAB_ne (hA_eq.trans hB_eq.symm)
      · refine ⟨B, A, ?_, ?_, ⟨t₁, s₁, ht₁, hs₁, by linarith, by rw [add_comm, hEq]⟩,
          segment_symm ℝ A B ▸ hseg_sub⟩
        · have : x 0 - B 0 = s₁ * (A 0 - B 0) := by linear_combination -hx0 + B 0 * hst₁
          linarith [mul_pos hs₁ (sub_pos.mpr hgt)]
        · have : A 0 - x 0 = t₁ * (A 0 - B 0) := by linear_combination hx0 - A 0 * hst₁
          linarith [mul_pos ht₁ (sub_pos.mpr hgt)]
    obtain ⟨P_lo, P_hi, hlo_x, hx_hi, hx_open_lh, hlh_sub⟩ := hex_pair
    -- `P_hi ∈ T2.pointSet` with `x 0 < P_hi 0` MUST lie on `segment ℝ x r`!
    have hhi_xr : P_hi ∈ segment ℝ x r := by
      have hhi_T2 := hlh_sub (right_mem_segment ℝ P_lo P_hi)
      rw [hT2_pts] at hhi_T2
      rcases hhi_T2 with (h0 | h1) | h2
      · linarith [hT0_le_l' P_hi h0]
      · linarith [(x_bounds_of_mem_segment (hf_lt_l.trans hl_lt_x).le h1).2]
      · exact h2
    have hhi_on_cr : orient2 c r P_hi = 0 :=
      (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
        (fun h ↦ hx_lt_r.ne (congrArg (· 0) h)) hx_on_cr (orient2_self_right _ _)).mp
        (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hhi_xr)
    -- Pick a tiny point `z ∈ segment ℝ P_lo x ⊆ T2.pointSet` with `l' 0 < z 0 < x 0`:
    let α : ℝ := min (1 / 2) ((x 0 - l' 0) / (2 * (x 0 - P_lo 0)))
    have hα_pos : 0 < α := lt_min (by norm_num)
      (div_pos (sub_pos.mpr (hl'_lt_l.trans hl_lt_x)) (by linarith))
    have hα_le1 : α ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let z := (1 - α) • x + α • P_lo
    have hz_in_lo_x : z ∈ segment ℝ P_lo x :=
      ⟨α, 1 - α, hα_pos.le, by linarith, by ring, by dsimp only [z]; rw [add_comm]⟩
    have hz_in_T2 : z ∈ T2.pointSet :=
      hlh_sub ((convex_segment P_lo P_hi).segment_subset (left_mem_segment ℝ _ _)
        (openSegment_subset_segment ℝ _ _ hx_open_lh) hz_in_lo_x)
    have hz_lt_x : z 0 < x 0 := by
      have hz0 : z 0 = x 0 - α * (x 0 - P_lo 0) := by
        simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      linarith [mul_pos hα_pos (sub_pos.mpr hlo_x)]
    have hl'_lt_z : l' 0 < z 0 := by
      have hz0 : z 0 = x 0 - α * (x 0 - P_lo 0) := by
        simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hα_ub : α ≤ (x 0 - l' 0) / (2 * (x 0 - P_lo 0)) := min_le_right _ _
      have hmul : α * (x 0 - P_lo 0) ≤ (x 0 - l' 0) / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hα_ub (sub_pos.mpr hlo_x).le
        have h2 : (x 0 - l' 0) / (2 * (x 0 - P_lo 0)) * (x 0 - P_lo 0) = (x 0 - l' 0) / 2 := by
          have hne : x 0 - P_lo 0 ≠ 0 := (sub_pos.mpr hlo_x).ne'
          field_simp [hne]
        linarith
      linarith
    -- Since `l' 0 < z 0 < x 0`, `z` MUST lie on `segment ℝ f x`, hence on `ℓ(l, b)`!
    have hz_fx : z ∈ segment ℝ f x := by
      rw [hT2_pts] at hz_in_T2
      rcases hz_in_T2 with (h0 | h1) | h2
      · linarith [hT0_le_l' z h0]
      · exact h1
      · linarith [(x_bounds_of_mem_segment hx_lt_r.le h2).1]
    have hz_on_lb : orient2 l b z = 0 :=
      (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hl_lt_b.ne (congrArg (· 0) h))
        hfx_ne hf_on_lb hx_on_lb).mp
        (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hz_fx)
    -- AND `z` lies on `segment ℝ P_lo P_hi` along `ℓ(x, P_hi) = ℓ(c, r)`, so `orient2 c r z = 0`!
    have hz_on_cr : orient2 c r z = 0 := by
      have hlo_on_cr : orient2 c r P_lo = 0 := by
        have h1 := orient2_eq_zero_of_mem_segment (orient2_self_outer P_lo P_hi)
          (orient2_self_right P_lo P_hi) (openSegment_subset_segment ℝ _ _ hx_open_lh)
        have hx_hi_ne : x ≠ P_hi := fun h ↦ hx_hi.ne (congrArg (· 0) h)
        have h2 : orient2 x P_hi P_lo = 0 := by
          have : orient2 x P_hi P_lo = -orient2 P_lo P_hi x := by simp only [orient2_eq]; ring
          linarith
        exact (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
          hx_hi_ne hx_on_cr hhi_on_cr).mp h2
      exact orient2_eq_zero_of_mem_segment hlo_on_cr hx_on_cr hz_in_lo_x
    -- Two distinct points `z` and `x` (`z 0 < x 0`) lie on BOTH `ℓ(l, b)` and `ℓ(c, r)`,
    -- forcing `cross2 (b - l) (r - c) = 0`, contradicting `hD_pos`!
    have hcol_bad : (x 0 - z 0) * cross2 (b - l) (r - c) = 0 := by
      rw [orient2_eq] at hx_on_lb hx_on_cr hz_on_lb hz_on_cr
      simp only [cross2_eq, PiLp.sub_apply]
      linear_combination (r 0 - c 0) * hx_on_lb - (b 0 - l 0) * hx_on_cr -
        (r 0 - c 0) * hz_on_lb + (b 0 - l 0) * hz_on_cr
    linarith [mul_pos (sub_pos.mpr hz_lt_x) hD_pos]
  have htf3 : totalForkMultiplicity T3 M3 = totalForkMultiplicity T2 M2 :=
    hsp3.2.2.2.2 hvx_not_open2
  have hT3_pts : T3.pointSet = st.T.pointSet ∪ segment ℝ f x ∪ segment ℝ x r ∪ segment ℝ x a := by
    rw [hsp3.2.2.1, hT2_pts]; simp [hvx1_pos]
  let vx3 : Fin (e1 + 3) := vx1.castSucc.castSucc
  let vr3 : Fin (e1 + 3) := (Fin.last (e1 + 1)).castSucc
  let va3 : Fin (e1 + 3) := Fin.last (e1 + 2)
  let B3_old := B2.image (Prod.map Fin.castSucc Fin.castSucc)
  let B3 : Finset (Fin (e1 + 3) × Fin (e1 + 3)) := insert (vx3, va3) B3_old
  have hB2_xlt : ∀ pb ∈ B2, (T2.pos pb.1) 0 < l' 0 ∧ (T2.pos pb.2) 0 < l' 0 := by
    intro pb hpb
    rcases Finset.mem_image.mp hpb with ⟨pb1, hpb1, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc, T2]
    exact hB1_xlt pb1 hpb1
  have hB2_ne_vx : ∀ pb ∈ B2, pb.1 ≠ vx1.castSucc ∧ pb.2 ≠ vx1.castSucc := fun pb hpb ↦
    ⟨fun h ↦ by
        have h1 := (hB2_xlt pb hpb).1
        have h2 := congrArg (· 0) (congrArg T2.pos h)
        simp only [GeometricTree.addLeaf_pos_castSucc, hvx1_pos, T2] at h2; linarith,
     fun h ↦ by
        have h1 := (hB2_xlt pb hpb).2
        have h2 := congrArg (· 0) (congrArg T2.pos h)
        simp only [GeometricTree.addLeaf_pos_castSucc, hvx1_pos, T2] at h2; linarith⟩
  have hF_no_vert3 : ∀ q ∈ F, ∀ u : Fin (e1 + 3), T3.pos u ≠ q := by
    intro q hq u
    refine Fin.lastCases ?_ (fun i ↦ by simpa [T3] using hBF2.1 q hq i) u
    simp only [GeometricTree.addLeaf_pos_last, T3]
    intro hEq
    exact Finset.disjoint_left.mp hKF (hpts_K a_idx) (show a ∈ F from hEq ▸ hq)
  have hT3_vx : T3.pos vx3 = x := by simp [T3, T2, vx3, hvx1_pos]
  have hT3_vr : T3.pos vr3 = r := by simp [T3, T2, vr3]
  have hT3_va : T3.pos va3 = a := by simp [T3, va3]
  have hB3_struct : ∀ p ∈ B3, p.1 ≠ p.2 ∧
      (∃ w, T3.graph.Adj p.2 w ∧ ∀ u, T3.graph.Adj p.2 u → u = w) ∧
      (∃ w₁ w₂, T3.graph.Adj p.1 w₁ ∧ T3.graph.Adj p.1 w₂ ∧ w₁ ≠ w₂) ∧
      segment ℝ (T3.pos p.1) (T3.pos p.2) ⊆ T3.pointSet := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp_old
    · refine ⟨(Fin.castSucc_lt_last _).ne,
        ⟨vx3, (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
          fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff T2 vx1.castSucc a u).mp hu.symm⟩,
        ⟨vr3, va3,
          (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨vx1.castSucc, Fin.last _, rfl, rfl,
            (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩),
          (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
          (Fin.castSucc_lt_last _).ne⟩,
        by dsimp only; rw [hT3_vx, hT3_va, hT3_pts]; exact Set.subset_union_right⟩
    · rcases Finset.mem_image.mp hp_old with ⟨p2, hp2, rfl⟩
      obtain ⟨hne, ⟨w, hpw, huniq⟩, ⟨w₁, w₂, h1, h2, h12⟩, hsub⟩ := hBF2.2.1 p2 hp2
      refine ⟨fun h ↦ hne (Fin.castSucc_injective _ h),
        ⟨w.castSucc, (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨p2.2, w, rfl, rfl, hpw⟩),
          fun u' hu' ↦ ?_⟩,
        ⟨w₁.castSucc, w₂.castSucc,
          (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨p2.1, w₁, rfl, rfl, h1⟩),
          (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨p2.1, w₂, rfl, rfl, h2⟩),
          fun h ↦ h12 (Fin.castSucc_injective _ h)⟩,
        by simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc,
             GeometricTree.pointSet_addLeaf, T3]
           exact hsub.trans Set.subset_union_left⟩
      rw [GeometricTree.addLeaf_adj_iff] at hu'
      rcases hu' with ⟨u1, u2, hu1, rfl, hu12⟩ | ⟨hu1, _⟩ | ⟨hbad, _⟩
      · have hEq : u1 = p2.2 := Fin.castSucc_injective _ hu1.symm
        subst hEq; exact congrArg Fin.castSucc (huniq u2 hu12)
      · exact ((hB2_ne_vx p2 hp2).2 (Fin.castSucc_injective _ hu1)).elim
      · exact ((Fin.castSucc_lt_last p2.2).ne hbad).elim
  have hB3_xrange : ∀ p ∈ B3, (T3.pos p.1) 0 < r 0 ∧ (T3.pos p.2) 0 < r 0 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp_old
    · dsimp only; rw [hT3_vx, hT3_va]; exact ⟨hx_lt_r, ha_lt_r⟩
    · rcases Finset.mem_image.mp hp_old with ⟨p2, hp2, rfl⟩
      simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc, T3]
      exact ⟨(hB2_xlt p2 hp2).1.trans (hl'_lt_l.trans hl_lt_r),
        (hB2_xlt p2 hp2).2.trans (hl'_lt_l.trans hl_lt_r)⟩
  have hB3_disj : ∀ p₁ ∈ B3, ∀ p₂ ∈ B3, p₁ ≠ p₂ →
      Disjoint (segment ℝ (T3.pos p₁.1) (T3.pos p₁.2))
        (segment ℝ (T3.pos p₂.1) (T3.pos p₂.2)) := by
    have hdisj_new : ∀ p2 ∈ B2,
        Disjoint (segment ℝ x a) (segment ℝ (T2.pos p2.1) (T2.pos p2.2)) := by
      intro p2 hp2
      rw [Set.disjoint_left]
      intro z hz1 hz2
      linarith [seg_x_gt_of_endpoints (hl'_lt_l.trans hl_lt_x) (hl'_lt_l.trans hl_lt_a) hz1,
        seg_x_lt_of_endpoints (hB2_xlt p2 hp2).1 (hB2_xlt p2 hp2).2 hz2]
    intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_insert.mp hp₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hp₂ with rfl | h2
    · exact (hne rfl).elim
    · rcases Finset.mem_image.mp h2 with ⟨q2, hq2, rfl⟩
      simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc, hT3_vx, hT3_va, T3]
      exact hdisj_new q2 hq2
    · rcases Finset.mem_image.mp h1 with ⟨q1, hq1, rfl⟩
      simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc, hT3_vx, hT3_va, T3]
      exact (hdisj_new q1 hq1).symm
    · rcases Finset.mem_image.mp h1 with ⟨q1, hq1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q2, hq2, rfl⟩
      simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc, T3]
      exact hBF2.2.2.1 q1 hq1 q2 hq2 (fun h ↦ hne (h ▸ rfl))
  have hB3_leafK : ∀ p ∈ B3, T3.pos p.2 ∈ K := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp_old
    · dsimp only; rw [hT3_va]; exact hpts_K a_idx
    · rcases Finset.mem_image.mp hp_old with ⟨p2, hp2, rfl⟩
      simpa [T3] using hBF2.2.2.2.1 p2 hp2
  have hB3_noK : ∀ p ∈ B3, ∀ z ∈ K, z ∈ segment ℝ (T3.pos p.1) (T3.pos p.2) → z = T3.pos p.2 := by
    intro p hp z hz hzm
    rcases Finset.mem_insert.mp hp with rfl | hp_old
    · dsimp only at hzm ⊢; rw [hT3_vx] at hzm; rw [hT3_va] at hzm ⊢
      obtain ⟨iz, rfl⟩ := hpts_surj z hz
      have hz_gt_l : l 0 < (pts iz) 0 := seg_x_gt_of_endpoints hl_lt_x hl_lt_a hzm
      have hz_lt_r : (pts iz) 0 < r 0 := seg_x_lt_of_endpoints hx_lt_r ha_lt_r hzm
      have hiz_gt : m < iz.1 := by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (hpts_mono.monotone (show iz ≤ ⟨m, by omega⟩ from hle)) hz_gt_l
      have hiz_lt : iz.1 < m + 4 := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (hpts_mono.monotone (show ⟨m + 4, by omega⟩ ≤ iz from hge)) hz_lt_r
      rcases hall3 iz (by omega) (by omega) with rfl | rfl | rfl
      · rfl
      · exfalso
        have hor_xba : orient2 x a b = 0 :=
          orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hzm
        have hor_lba : orient2 l b a = 0 := by
          have h1 : orient2 b x a = 0 := by
            have : orient2 b x a = orient2 x a b := by simp only [orient2_eq]; ring
            linarith
          exact (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hl_lt_b.ne (congrArg (· 0) h))
            (fun h ↦ hb_lt_x.ne (congrArg (· 0) h)) (orient2_self_right _ _) hx_on_lb).mp h1
        exact hne_lb_a hor_lba
      · exfalso
        have hor_xca : orient2 x a c = 0 :=
          orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hzm
        have hor_cra : orient2 c r a = 0 := by
          have h1 : orient2 x c a = 0 := by
            have : orient2 x c a = -orient2 x a c := by simp only [orient2_eq]; ring
            linarith
          exact (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
            (fun h ↦ hx_lt_c.ne (congrArg (· 0) h)) hx_on_cr (orient2_self_outer _ _)).mp h1
        exact hne_cr_a hor_cra
    · rcases Finset.mem_image.mp hp_old with ⟨p2, hp2, rfl⟩
      simpa [T3] using hBF2.2.2.2.2.1 p2 hp2 z hz (by simpa [T3] using hzm)
  have hB3_noncol : ∀ p ∈ B3, ∀ w : Fin (e1 + 3), T3.graph.Adj p.1 w →
      T3.pos w ∉ segment ℝ (T3.pos p.1) (T3.pos p.2) →
      orient2 (T3.pos p.1) (T3.pos p.2) (T3.pos w) ≠ 0 := by
    intro p hp w hadj_pw hnot
    rcases Finset.mem_insert.mp hp with rfl | hp_old
    · dsimp only at hadj_pw hnot ⊢; rw [hT3_vx, hT3_va] at hnot ⊢
      rw [GeometricTree.addLeaf_adj_iff] at hadj_pw
      rcases hadj_pw with ⟨u1, u2, hu1, rfl, hu12⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩
      · have hu1_eq : u1 = vx1.castSucc := Fin.castSucc_injective _ hu1.symm
        subst hu1_eq
        simp only [GeometricTree.addLeaf_pos_castSucc, T3]
        rw [GeometricTree.addLeaf_adj_iff] at hu12
        rcases hu12 with ⟨v1, v2, hv1, rfl, hv12⟩ | ⟨_, rfl⟩ | ⟨hbad, _⟩
        · have hv1_eq : v1 = vx1 := Fin.castSucc_injective _ hv1.symm
          subst hv1_eq
          have hv2_eq : v2 = vf1 := hdeg_vx1 v2 hv12.symm
          subst hv2_eq
          simp only [GeometricTree.addLeaf_pos_castSucc, hvf1_pos, T2]
          intro hor0
          have hor_fxa : orient2 f x a = 0 := by
            have : orient2 f x a = orient2 x a f := by simp only [orient2_eq]; ring
            linarith
          exact hne_lb_a ((orient2_eq_zero_iff_of_collinear4
            (fun h ↦ hl_lt_b.ne (congrArg (· 0) h)) hfx_ne hf_on_lb hx_on_lb).mp hor_fxa)
        · simp only [GeometricTree.addLeaf_pos_last, T2]
          intro hor0
          have hor_xra : orient2 x r a = 0 := by
            have : orient2 x r a = -orient2 x a r := by simp only [orient2_eq]; ring
            linarith
          exact hne_cr_a ((orient2_eq_zero_iff_of_collinear4
            (fun h ↦ hc_lt_r.ne (congrArg (· 0) h)) (fun h ↦ hx_lt_r.ne (congrArg (· 0) h))
            hx_on_cr (orient2_self_right _ _)).mp hor_xra)
        · exact ((Fin.castSucc_lt_last _).ne hbad).elim
      · exact (hnot (by simp [T3, right_mem_segment])).elim
      · exact ((Fin.castSucc_lt_last _).ne hbad).elim
    · rcases Finset.mem_image.mp hp_old with ⟨p2, hp2, rfl⟩
      simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc, T3] at hnot ⊢
      rw [GeometricTree.addLeaf_adj_iff] at hadj_pw
      rcases hadj_pw with ⟨u1, u2, hu1, rfl, hu12⟩ | ⟨hu1, _⟩ | ⟨hbad, _⟩
      · have hu1_eq : u1 = p2.1 := Fin.castSucc_injective _ hu1.symm
        subst hu1_eq
        simp only [GeometricTree.addLeaf_pos_castSucc] at hnot ⊢
        exact hBF2.2.2.2.2.2.1 p2 hp2 u2 hu12 hnot
      · exact ((hB2_ne_vx p2 hp2).1 (Fin.castSucc_injective _ hu1)).elim
      · exact ((Fin.castSucc_lt_last p2.1).ne hbad).elim
  have hF_only_B3 : ∀ q ∈ F, q ∈ T3.pointSet →
      ∃ p ∈ B3, q ∈ openSegment ℝ (T3.pos p.1) (T3.pos p.2) := by
    intro q hq hqm
    rw [hsp3.2.2.1] at hqm
    rcases hqm with h_T2 | h_xa
    · obtain ⟨p2, hp2, hmem⟩ := hBF2.2.2.2.2.2.2 q hq h_T2
      exact ⟨Prod.map Fin.castSucc Fin.castSucc p2,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp2), by simpa [T3] using hmem⟩
    · refine ⟨(vx3, va3), Finset.mem_insert_self _ _, ?_⟩
      dsimp only; rw [hT3_vx, hT3_va, openSegment_eq_segment_sdiff hxa_ne]
      refine ⟨by simpa [T2, hvx1_pos] using h_xa, ?_⟩
      rintro (rfl | rfl)
      · exact hF_no_vert3 _ hq vx3 hT3_vx
      · exact hF_no_vert3 _ hq va3 hT3_va
  have hdeg_vr3 : ∀ u : Fin (e1 + 3), T3.graph.Adj u vr3 → u = vx3 := by
    intro u hu
    rw [GeometricTree.addLeaf_adj_iff] at hu
    rcases hu with ⟨u1, u2, rfl, hu2, hu12⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩
    · have hu2_eq : u2 = Fin.last (e1 + 1) := Fin.castSucc_injective _ hu2.symm
      subst hu2_eq
      exact congrArg Fin.castSucc ((GeometricTree.addLeaf_adj_last_iff T1 vx1 r u1).mp hu12)
    · exact ((Fin.castSucc_lt_last _).ne hbad).elim
    · exact ((Fin.castSucc_lt_last vx1).ne (Fin.castSucc_injective _ hbad).symm).elim
  have hleft3 : ∀ u : Fin (e1 + 3), u ≠ vr3 → (T3.pos u) 0 < r 0 := by
    intro u hu
    refine Fin.lastCases (fun _ ↦ by simpa [T3] using ha_lt_r) (fun i2 hi2 ↦ ?_) u hu
    simp only [GeometricTree.addLeaf_pos_castSucc, T3]
    refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun i1 _ ↦ ?_) i2
      (fun h ↦ hi2 (congrArg Fin.castSucc h))
    simp only [GeometricTree.addLeaf_pos_castSucc, T2]
    by_cases h1 : i1 = vx1
    · rw [h1, hvx1_pos]; exact hx_lt_r
    · exact (hleft1 i1 h1).trans (hvx1_pos.symm ▸ hx_lt_r)
  have hlast3_no_F : ∀ z ∈ F, orient2 (T3.pos vx3) (T3.pos vr3) z ≠ 0 := by
    intro z hz hor0
    rw [hT3_vx, hT3_vr] at hor0
    have hz_cr : orient2 c r z = 0 :=
      (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
        (fun h ↦ hx_lt_r.ne (congrArg (· 0) h)) hx_on_cr (orient2_self_right _ _)).mp hor0
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K c_idx))
      (hKP (hpts_K ⟨m + 4, by omega⟩)) (hFP hz) (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K c_idx) (h ▸ hz))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m + 4, by omega⟩) (h ▸ hz)) hz_cr
  exact ⟨{
    e := e1 + 2
    s := st.s + 3
    T := T3
    M := M3
    hnc := hsp3.1
    hM := hsp3.2.1
    hs := by rw [hdiv_step]; have := st.hs; omega
    ht := by rw [hdiv_step, htf3, htf2]; linarith [htf1, st.ht]
    hcov := fun i hi ↦ by
      rw [hT3_pts]
      by_cases him : i.1 < m
      · exact Or.inl (Or.inl (Or.inl (st.hcov i him)))
      · by_cases hi_eq : i.1 = m
        · have : i = ⟨m, by omega⟩ := Fin.ext hi_eq; rw [this]
          exact Or.inl (Or.inl (Or.inr (openSegment_subset_segment ℝ _ _ hl_open)))
        · by_cases hir : i.1 = m + 4
          · have : i = ⟨m + 4, by omega⟩ := Fin.ext hir; rw [this]
            exact Or.inl (Or.inr (right_mem_segment ℝ x r))
          · rcases hall3 i (by omega) (by omega) with rfl | rfl | rfl
            · exact Or.inr (right_mem_segment ℝ x a)
            · exact Or.inl (Or.inl (Or.inr ((convex_segment f x).segment_subset
                (openSegment_subset_segment ℝ _ _ hl_open) (right_mem_segment ℝ f x) hb_mem_lx)))
            · exact Or.inl (Or.inr hc_mem_xr)
    hbar := st.hbar.trans (hT3_pts ▸ Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left))
    vl := vr3
    vl' := vx3
    hvl_pos := by rw [hT3_vr]; congr 1
    hadj := (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨vx1.castSucc, Fin.last _, rfl, rfl,
      (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
    hdeg := hdeg_vr3
    hleft := hleft3
    hlast_no_F := hlast3_no_F
    hF_no_vert := hF_no_vert3
    B := B3
    hB_struct := hB3_struct
    hB_xrange := hB3_xrange
    hB_disj := hB3_disj
    hB_leafK := hB3_leafK
    hB_noK := hB3_noK
    hB_noncol := hB3_noncol
    hF_only_B := hF_only_B3 }⟩

end CaseA2Cup

end Papers.arxiv_2303_04350
