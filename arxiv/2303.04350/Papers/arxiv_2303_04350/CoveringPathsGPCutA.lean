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

public import Papers.arxiv_2303_04350.CoveringPathsGPHelpers

import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case (i) Subcases of the 5-Cup Cut for Lemma 2 (`arXiv:2303.04350`)

Proves the Case (i) subcases (`gp_lemma2_five_cup_cut_A1` and `gp_lemma2_five_cup_cut_A2`)
and region-interior helpers used by `CoveringPathsGPCut.lean`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Unified 5-Cup Cut Theorem (Case (i) and Case (ii.1) of Lemma 2) -/

section FiveCupCut

/-- Strict-inequality interior witness for the upper wedge region `C₂`. -/
theorem open_mem_C2_of_strict {p0 p1 p3 p4 c' : EuclideanSpace ℝ (Fin 2)}
    (b : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz1 : p0 0 < z 0) (hz2 : z 0 < b) (h12' : 0 < orient2 p0 p1 z)
    (h45' : 0 < orient2 p3 p4 z) (hc3' : 0 < orient2 c' p3 z) :
    z ∈ interior (vStrip (p0 0) b ∩ aboveHalfplane p0 p1 ∩
      aboveHalfplane p3 p4 ∩ aboveHalfplane c' p3) := by
  let U := {w : EuclideanSpace ℝ (Fin 2) | p0 0 < w 0} ∩ {w | w 0 < b} ∩
    {w | lineFunc p0 p1 p0 < lineFunc p0 p1 w} ∩
    {w | lineFunc p3 p4 p3 < lineFunc p3 p4 w} ∩
    {w | lineFunc c' p3 c' < lineFunc c' p3 w}
  have hUo : IsOpen U :=
    ((((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
      (isOpen_lt continuous_const (lineFunc p0 p1).continuous_of_finiteDimensional)).inter
      (isOpen_lt continuous_const (lineFunc p3 p4).continuous_of_finiteDimensional)).inter
      (isOpen_lt continuous_const (lineFunc c' p3).continuous_of_finiteDimensional)
  refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo, ⟨⟨⟨⟨hz1, hz2⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · rcases hw with ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩
    refine ⟨⟨⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
    · rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w4]
    · rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w5]
  · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at h12'; linarith
  · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at h45'; linarith
  · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hc3'; linarith

/-- Strict-inequality interior witness for the left split-wedge region `C₁`. -/
theorem open_mem_C1_half {l r p0 p1 : EuclideanSpace ℝ (Fin 2)}
    {Fu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ} {fc : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hql : l 0 < q 0) (hqr : q 0 < r 0) (hq12 : orient2 p0 p1 q < 0) (hqF : Fu q < fc) :
    q ∈ interior (vStrip (l 0) (r 0) ∩ belowHalfplane p0 p1 ∩ {z | Fu z ≤ fc}) := by
  let U := {w : EuclideanSpace ℝ (Fin 2) | l 0 < w 0} ∩ {w | w 0 < r 0} ∩
    {w | lineFunc p0 p1 w < lineFunc p0 p1 p0} ∩ {w | Fu w < fc}
  have hUo : IsOpen U :=
    (((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
      (isOpen_lt (lineFunc p0 p1).continuous_of_finiteDimensional continuous_const)).inter
      (isOpen_lt Fu.continuous_of_finiteDimensional continuous_const)
  refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo, ⟨⟨⟨hql, hqr⟩, ?_⟩, hqF⟩⟩
  · rcases hw with ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩
    refine ⟨⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩, Set.mem_ofPred_eq.mpr (le_of_lt w4)⟩
    rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
  · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hq12; linarith

/-- Strict-inequality interior witness for the right split-wedge region `C₃`. -/
theorem open_mem_C3_half {l r p3 p4 : EuclideanSpace ℝ (Fin 2)}
    {Fu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ} {fc : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hql : l 0 < q 0) (hqr : q 0 < r 0) (hq45 : orient2 p3 p4 q < 0) (hqF : fc < Fu q) :
    q ∈ interior (vStrip (l 0) (r 0) ∩ belowHalfplane p3 p4 ∩ {z | fc ≤ Fu z}) := by
  let U := {w : EuclideanSpace ℝ (Fin 2) | l 0 < w 0} ∩ {w | w 0 < r 0} ∩
    {w | lineFunc p3 p4 w < lineFunc p3 p4 p3} ∩ {w | fc < Fu w}
  have hUo : IsOpen U :=
    (((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
      (isOpen_lt (lineFunc p3 p4).continuous_of_finiteDimensional continuous_const)).inter
      (isOpen_lt continuous_const Fu.continuous_of_finiteDimensional)
  refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo, ⟨⟨⟨hql, hqr⟩, ?_⟩, hqF⟩⟩
  · rcases hw with ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩
    refine ⟨⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩, Set.mem_ofPred_eq.mpr (le_of_lt w4)⟩
    rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
  · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hq45; linarith

private lemma linear_pos_on_openSegment {Fu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    {fc : ℝ} {x y z : EuclideanSpace ℝ (Fin 2)}
    (hx : fc < Fu x) (hy : fc < Fu y) (hz : z ∈ openSegment ℝ x y) : fc < Fu z := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcomb : a * Fu x + b * Fu y - fc = a * (Fu x - fc) + b * (Fu y - fc) := by
    linear_combination fc * hab
  linarith [mul_pos ha (sub_pos.mpr hx), mul_pos hb (sub_pos.mpr hy)]

/-- Subcase A1 of `gp_lemma2_five_cup_cut`: `l` on/below `ℓ₁₂` and `r` on/below `ℓ₄₅`. -/
theorem gp_lemma2_five_cup_cut_A1 {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {l r : EuclideanSpace ℝ (Fin 2)}
    {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {p3' c c' : EuclideanSpace ℝ (Fin 2)}
    (hdx' : DistinctX ((P.erase l).erase r))
    (hp_mem : ∀ i : Fin 5, p i ∈ (P.erase l).erase r)
    (h01 : (p 0) 0 < (p 1) 0) (h12 : (p 1) 0 < (p 2) 0)
    (h23 : (p 2) 0 < (p 3) 0) (h34 : (p 3) 0 < (p 4) 0)
    (hl_p0 : l 0 < (p 0) 0) (hp4_r : (p 4) 0 < r 0)
    (hp01_ne : p 0 ≠ p 1) (hp34_ne : p 3 ≠ p 4) (hc'p3_ne : c' ≠ p 3)
    (hp1_c' : (p 1) 0 < c' 0) (hc'_lt_p3 : c' 0 < (p 3) 0)
    (hp1_seg : p 1 ∈ openSegment ℝ (p 0) c') (hp3'_seg : p3' ∈ openSegment ℝ c' (p 3))
    (hp3_ab12 : 0 < orient2 (p 0) (p 1) (p 3)) (hp4_ab12 : 0 < orient2 (p 0) (p 1) (p 4))
    (hp4_ab_c'3 : 0 < orient2 c' (p 3) (p 4))
    (hE1 : ∀ q ∈ (P.erase l).erase r, q 0 < (p 0) 0 → orient2 (p 0) (p 1) q ≤ 0)
    (hE2 : ∀ q ∈ (P.erase l).erase r, (p 4) 0 < q 0 → orient2 (p 3) (p 4) q ≤ 0)
    (hE3 : ∀ q ∈ (P.erase l).erase r, 0 < orient2 (p 0) (p 1) q →
      0 < orient2 (p 3) (p 4) q → q ≠ p3' → 0 < orient2 c' (p 3) q)
    (hc'_hull : c' ∈ lineInterHull ((P.erase l).erase r))
    (hδmid_x : ∀ z ∈ (twoEdgePath (p 0) c' (p 3)).pointSet, (p 0) 0 ≤ z 0 ∧ z 0 ≤ (p 3) 0)
    (hδmid_ab45 : ∀ z ∈ (twoEdgePath (p 0) c' (p 3)).pointSet, 0 ≤ orient2 (p 3) (p 4) z)
    (hδmid_on_12_or_c'3 : ∀ z ∈ (twoEdgePath (p 0) c' (p 3)).pointSet,
      orient2 (p 0) (p 1) z = 0 ∨ orient2 c' (p 3) z = 0)
    (hP_ge7 : 7 ≤ P.card)
    {Fu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    (hFu_dir : ∃ d : EuclideanSpace ℝ (Fin 2), 0 < Fu d)
    (hFu_p3 : Fu c < Fu (p 3)) (hFu_p4 : Fu c < Fu (p 4)) (hFu_r : Fu c < Fu r)
    {P1 P2 P3 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP1_sub : P1 ⊆ (P.erase l).erase r \ {p 0, p 1, p3', p 3, p 4})
    (hP2_sub : P2 ⊆ (P.erase l).erase r \ {p 0, p 1, p3', p 3, p 4})
    (hP3_sub : P3 ⊆ (P.erase l).erase r \ {p 0, p 1, p3', p 3, p 4})
    (hP2_spec : ∀ q ∈ P2, 0 < orient2 (p 0) (p 1) q ∧ 0 < orient2 (p 3) (p 4) q)
    (hunion : P1 ∪ P2 ∪ P3 = (P.erase l).erase r \ {p 0, p 1, p3', p 3, p 4})
    (hcard_sum : P1.card + P2.card + P3.card = P.card - 7)
    (hP3_int : (P3 : Set _) ⊆
      interior (vStrip (l 0) (r 0) ∩ belowHalfplane (p 3) (p 4) ∩ {z | Fu c ≤ Fu z}))
    (hp4_fr_C3 : p 4 ∈ frontier (vStrip (l 0) (r 0) ∩ belowHalfplane (p 3) (p 4) ∩
      {z | Fu c ≤ Fu z}))
    {δ1 : PolygonalPath (P1.card + 1)}
    (hδ1_nc : δ1.IsNoncrossing) (hδ1_sp : δ1.IsSpanning (insert l (insert (p 0) P1)))
    (hδ1_s : δ1.startPt = l) (hδ1_e : δ1.endPt = p 0)
    (hδ1_sub : δ1.pointSet ⊆ vStrip (l 0) (r 0) ∩ belowHalfplane (p 0) (p 1) ∩ {z | Fu z ≤ Fu c})
    (h1m_nc : (δ1.concat (twoEdgePath (p 0) c' (p 3))).IsNoncrossing)
    (hr_bel : orient2 (p 3) (p 4) r ≤ 0) :
    ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
      2 ≤ m ∧ m + 1 ≤ P.card - 2 ∧
      δ.IsNoncrossing ∧ δ.Covers P ∧ δ.startPt = l ∧ δ.endPt = r ∧
      δ.pointSet ⊆ vStrip (l 0) (r 0) ∧
      (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
        δ.verts i ∈ lineInterHull ((P.erase l).erase r) ∧
        ∃ q₁ ∈ (P.erase l).erase r, ∃ q₂ ∈ (P.erase l).erase r,
          q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
      δ.verts ⟨1, by omega⟩ ∈ (P.erase l).erase r ∧
      δ.verts (Fin.last m).castSucc ∈ (P.erase l).erase r := by
  let P' := (P.erase l).erase r
  let δmid := twoEdgePath (p 0) c' (p 3)
  let C3 : Set (EuclideanSpace ℝ (Fin 2)) :=
    vStrip (l 0) (r 0) ∩ belowHalfplane (p 3) (p 4) ∩ {z | Fu c ≤ Fu z}
  let C2 : Set (EuclideanSpace ℝ (Fin 2)) :=
    vStrip ((p 0) 0) ((p 4) 0) ∩ aboveHalfplane (p 0) (p 1) ∩
      aboveHalfplane (p 3) (p 4) ∩ aboveHalfplane c' (p 3)
  have hC3_conv : Convex ℝ C3 :=
    ((convex_vStrip _ _).inter (convex_belowHalfplane _ _)).inter
      (convex_halfSpace_ge Fu.isLinear (Fu c))
  have hC3_closed : IsClosed C3 :=
    ((isClosed_vStrip _ _).inter (isClosed_belowHalfplane _ _)).inter
      (isClosed_Ici.preimage Fu.continuous_of_finiteDimensional)
  have hC2_conv : Convex ℝ C2 :=
    (((convex_vStrip _ _).inter (convex_aboveHalfplane _ _)).inter
      (convex_aboveHalfplane _ _)).inter (convex_aboveHalfplane _ _)
  have hC2_closed : IsClosed C2 :=
    (((isClosed_vStrip _ _).inter (isClosed_aboveHalfplane _ _)).inter
      (isClosed_aboveHalfplane _ _)).inter (isClosed_aboveHalfplane _ _)
  have hP2_int : (P2 : Set _) ⊆ interior C2 := by
    intro q hq
    have hqrem := hP2_sub hq
    obtain ⟨hq12, hq45⟩ := hP2_spec q hq
    have hqP' : q ∈ P' := (Finset.mem_sdiff.mp hqrem).1
    have hqnot : q ∉ ({p 0, p 1, p3', p 3, p 4} : Finset _) := (Finset.mem_sdiff.mp hqrem).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot
    have hqp0 : (p 0) 0 < q 0 := by
      rcases lt_or_gt_of_ne (hdx'.ne_x hqP' (hp_mem 0) hqnot.1) with hlt | hgt
      · exfalso; linarith [hE1 q hqP' hlt]
      · exact hgt
    have hqp4 : q 0 < (p 4) 0 := by
      rcases lt_or_gt_of_ne (hdx'.ne_x hqP' (hp_mem 4) hqnot.2.2.2.2) with hlt | hgt
      · exact hlt
      · exfalso; linarith [hE2 q hqP' hgt]
    exact open_mem_C2_of_strict ((p 4) 0) hqp0 hqp4 hq12 hq45 (hE3 q hqP' hq12 hq45 hqnot.2.2.1)
  have hp3_fr_C2 : p 3 ∈ frontier C2 :=
    mem_frontier_of_closed_ge hC2_closed (L := lineFunc (p 3) (p 4))
      (c := lineFunc (p 3) (p 4) (p 3))
      ⟨⟨⟨⟨(h01.trans (h12.trans h23)).le, h34.le⟩, hp3_ab12.le⟩,
        by rw [mem_aboveHalfplane_iff, orient2_self_outer]⟩,
        by rw [mem_aboveHalfplane_iff, orient2_self_right]⟩
      (fun z hz ↦ by
        have h := hz.1.2; rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      rfl (exists_lineFunc_pos hp34_ne)
  have hp4_fr_C2 : p 4 ∈ frontier C2 :=
    mem_frontier_of_closed_le hC2_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      (c := (p 4) 0)
      ⟨⟨⟨⟨(h01.trans (h12.trans (h23.trans h34))).le, le_rfl⟩, hp4_ab12.le⟩,
        by rw [mem_aboveHalfplane_iff, orient2_self_right]⟩, hp4_ab_c'3.le⟩
      (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.1.1.2) rfl ⟨mkPt 1 0, by simp⟩
  have hr_fr_C3 : r ∈ frontier C3 :=
    mem_frontier_of_closed_le hC3_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      (c := r 0)
      ⟨⟨⟨(hl_p0.trans (h01.trans (h12.trans (h23.trans (h34.trans hp4_r))))).le, le_rfl⟩,
        hr_bel⟩, Set.mem_ofPred_eq.mpr hFu_r.le⟩
      (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.1.2) rfl ⟨mkPt 1 0, by simp⟩
  obtain ⟨δ2, hδ2_nc, hδ2_sp, hδ2_s, hδ2_e, hδ2_cl, hδ2_rel⟩ :=
    convex_lemma_general hC2_conv P2 hP2_int hp3_fr_C2 hp4_fr_C2 hp34_ne
  obtain ⟨δ3, hδ3_nc, hδ3_sp, hδ3_s, hδ3_e, hδ3_cl, hδ3_rel⟩ :=
    convex_lemma_general hC3_conv P3 hP3_int hp4_fr_C3 hr_fr_C3
      (fun h ↦ hp4_r.ne (congrArg (· 0) h))
  have hδ2_sub : δ2.pointSet ⊆ C2 := hC2_closed.closure_eq ▸ hδ2_cl
  have hδ3_sub : δ3.pointSet ⊆ C3 := hC3_closed.closure_eq ▸ hδ3_cl
  have hδ2_ri := relInterior_subset_interior_union_openSegment hδ2_s hδ2_e hδ2_rel
  have hδ3_ri := relInterior_subset_interior_union_openSegment hδ3_s hδ3_e hδ3_rel
  have h1m_join : δ1.endPt = δmid.startPt := by rw [hδ1_e, twoEdgePath_startPt]
  have h1m_2_inter : (δ1.concat δmid).pointSet ∩ δ2.pointSet ⊆ {p 3} := by
    rw [PolygonalPath.pointSet_concat _ _ h1m_join]
    intro z ⟨hz12, hz2⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzp4 : z ≠ p 4 := fun h ↦ by
      subst z
      rcases hz12 with hz1 | hzmid
      · linarith [Set.mem_ofPred_eq.mp (hδ1_sub hz1).2]
      · linarith [(hδmid_x _ hzmid).2]
    have hz2_ri := hδ2_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
      ⟨hz2, hδ2_s.symm ▸ hne, hδ2_e.symm ▸ hzp4⟩)
    rcases hz12 with hz1 | hzmid
    · rcases hz2_ri with hint | hop
      · linarith [interior_aboveHalfplane_pos hp01_ne
          (interior_mono (fun w (hw : w ∈ C2) ↦ hw.1.1.2) hint),
          mem_belowHalfplane_iff.mp (hδ1_sub hz1).1.2]
      · linarith [linear_pos_on_openSegment hFu_p3 hFu_p4 hop,
          Set.mem_ofPred_eq.mp (hδ1_sub hz1).2]
    · rcases hz2_ri with hint | hop
      · rcases hδmid_on_12_or_c'3 z hzmid with h0 | h0
        · linarith [interior_aboveHalfplane_pos hp01_ne
            (interior_mono (fun w (hw : w ∈ C2) ↦ hw.1.1.2) hint)]
        · linarith [interior_aboveHalfplane_pos hc'p3_ne
            (interior_mono (fun w (hw : w ∈ C2) ↦ hw.2) hint)]
      · linarith [(x_lt_of_mem_openSegment h34 hop).1, (hδmid_x z hzmid).2]
  let δ12 := (δ1.concat δmid).concat δ2
  have h12_join : (δ1.concat δmid).endPt = δ2.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h1m_join, twoEdgePath_endPt, hδ2_s]
  have hδ12_nc : δ12.IsNoncrossing :=
    h1m_nc.concat hδ2_nc h12_join (by
      rw [PolygonalPath.concat_endPt _ _ h1m_join, twoEdgePath_endPt]; exact h1m_2_inter)
  have h12_3_inter : δ12.pointSet ∩ δ3.pointSet ⊆ {p 4} := by
    rw [PolygonalPath.pointSet_concat _ _ h12_join, PolygonalPath.pointSet_concat _ _ h1m_join]
    intro z ⟨hz12, hz3⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzr : z ≠ r := fun h ↦ by
      subst z
      rcases hz12 with (hz1 | hzmid) | hz2
      · linarith [Set.mem_ofPred_eq.mp (hδ1_sub hz1).2]
      · linarith [(hδmid_x _ hzmid).2]
      · linarith [(hδ2_sub hz2).1.1.1.2]
    have hz3_ri := hδ3_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
      ⟨hz3, hδ3_s.symm ▸ hne, hδ3_e.symm ▸ hzr⟩)
    rcases hz12 with (hz1 | hzmid) | hz2
    · rcases hz3_ri with hint | hop
      · linarith [interior_halfSpace_ge_gt hFu_dir
          (interior_mono (fun w (hw : w ∈ C3) ↦ hw.2) hint),
          Set.mem_ofPred_eq.mp (hδ1_sub hz1).2]
      · linarith [linear_pos_on_openSegment hFu_p4 hFu_r hop,
          Set.mem_ofPred_eq.mp (hδ1_sub hz1).2]
    · rcases hz3_ri with hint | hop
      · linarith [interior_belowHalfplane_neg hp34_ne
          (interior_mono (fun w (hw : w ∈ C3) ↦ hw.1.2) hint), hδmid_ab45 z hzmid]
      · linarith [(x_lt_of_mem_openSegment hp4_r hop).1, (hδmid_x z hzmid).2]
    · rcases hz3_ri with hint | hop
      · linarith [interior_belowHalfplane_neg hp34_ne
          (interior_mono (fun w (hw : w ∈ C3) ↦ hw.1.2) hint),
          mem_aboveHalfplane_iff.mp (hδ2_sub hz2).1.2]
      · linarith [(x_lt_of_mem_openSegment hp4_r hop).1, (hδ2_sub hz2).1.1.1.2]
  let δraw := δ12.concat δ3
  have h123_join : δ12.endPt = δ3.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h12_join, hδ2_e, hδ3_s]
  have hraw_nc : δraw.IsNoncrossing :=
    hδ12_nc.concat hδ3_nc h123_join (by
      rw [PolygonalPath.concat_endPt _ _ h12_join, hδ2_e]; exact h12_3_inter)
  let m : ℕ := P.card - 3
  have hm_eq : P1.card + 1 + 2 + (P2.card + 1) + (P3.card + 1) = m + 1 := by omega
  let δ : PolygonalPath (m + 1) := δraw.cast hm_eq
  have hstart_δ : δ.startPt = l := by
    rw [PolygonalPath.cast_startPt, PolygonalPath.concat_startPt, PolygonalPath.concat_startPt,
      PolygonalPath.concat_startPt, hδ1_s]
  have hend_δ : δ.endPt = r := by
    rw [PolygonalPath.cast_endPt, PolygonalPath.concat_endPt _ _ h123_join, hδ3_e]
  refine ⟨m, δ, by omega, by omega, hraw_nc.cast hm_eq, ?_, hstart_δ, hend_δ, ?_, ?_, ?_, ?_⟩
  · rw [PolygonalPath.covers_iff, PolygonalPath.pointSet_cast,
      PolygonalPath.pointSet_concat _ _ h123_join, PolygonalPath.pointSet_concat _ _ h12_join,
      PolygonalPath.pointSet_concat _ _ h1m_join]
    intro q hqP
    by_cases hql : q = l
    · subst q; exact Or.inl (Or.inl (Or.inl (by
        rw [← hδ1_s, PolygonalPath.startPt_eq]; exact δ1.vert_mem_pointSet 0)))
    · by_cases hqr : q = r
      · subst q; exact Or.inr (by
          rw [← hδ3_e, PolygonalPath.endPt_eq]; exact δ3.vert_mem_pointSet (Fin.last _))
      · have hqP' : q ∈ P' := Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hql, hqP⟩⟩
        by_cases h5 : q ∈ ({p 0, p 1, p3', p 3, p 4} : Finset _)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h5
          rcases h5 with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr (by
              rw [pointSet_twoEdgePath]; exact Or.inl (left_mem_segment ℝ _ _))))
          · exact Or.inl (Or.inl (Or.inr (by
              rw [pointSet_twoEdgePath]
              exact Or.inl (openSegment_subset_segment ℝ _ _ hp1_seg))))
          · exact Or.inl (Or.inl (Or.inr (by
              rw [pointSet_twoEdgePath]
              exact Or.inr (openSegment_subset_segment ℝ _ _ hp3'_seg))))
          · exact Or.inl (Or.inl (Or.inr (by
              rw [pointSet_twoEdgePath]; exact Or.inr (right_mem_segment ℝ _ _))))
          · exact Or.inr (by
              rw [← hδ3_s, PolygonalPath.startPt_eq]; exact δ3.vert_mem_pointSet 0)
        · have hqrem : q ∈ P' \ {p 0, p 1, p3', p 3, p 4} := Finset.mem_sdiff.mpr ⟨hqP', h5⟩
          rw [← hunion] at hqrem; simp only [Finset.mem_union] at hqrem
          rcases hqrem with (hq1 | hq2) | hq3
          · exact Or.inl (Or.inl (Or.inl
              ((PolygonalPath.covers_iff _ _).mp hδ1_sp.covers (by simp [hq1]))))
          · exact Or.inl (Or.inr
              ((PolygonalPath.covers_iff _ _).mp hδ2_sp.covers (by simp [hq2])))
          · exact Or.inr
              ((PolygonalPath.covers_iff _ _).mp hδ3_sp.covers (by simp [hq3]))
  · rw [PolygonalPath.pointSet_cast, PolygonalPath.pointSet_concat _ _ h123_join,
      PolygonalPath.pointSet_concat _ _ h12_join, PolygonalPath.pointSet_concat _ _ h1m_join]
    refine Set.union_subset (Set.union_subset (Set.union_subset
      (fun z hz ↦ (hδ1_sub hz).1.1)
      (fun z hz ↦ ⟨hl_p0.le.trans (hδmid_x z hz).1,
        (hδmid_x z hz).2.trans (h34.trans hp4_r).le⟩))
      (fun z hz ↦ ⟨hl_p0.le.trans (hδ2_sub hz).1.1.1.1, (hδ2_sub hz).1.1.1.2.trans hp4_r.le⟩))
      (fun z hz ↦ (hδ3_sub hz).1.1)
  · intro i hi0 hil
    have hinj := ((PolygonalPath.isNoncrossing_iff _).mp (hraw_nc.cast hm_eq)).1
    have hv0 : δ.verts 0 = l := (PolygonalPath.startPt_eq δ).symm.trans hstart_δ
    have hvl : δ.verts (Fin.last (m + 1)) = r := (PolygonalPath.endPt_eq δ).symm.trans hend_δ
    have hne_l : δ.verts i ≠ l := fun h ↦ hi0 (hinj (h.trans hv0.symm))
    have hne_r : δ.verts i ≠ r := fun h ↦ hil (hinj (h.trans hvl.symm))
    have hmem_range : δ.verts i ∈ Set.range δraw.verts := by
      rw [← PolygonalPath.range_verts_cast hm_eq]; exact ⟨i, rfl⟩
    rw [PolygonalPath.range_verts_concat _ _ h123_join,
      PolygonalPath.range_verts_concat _ _ h12_join,
      PolygonalPath.range_verts_concat _ _ h1m_join,
      (PolygonalPath.isSpanning_iff _ _).mp hδ1_sp, range_verts_twoEdgePath,
      (PolygonalPath.isSpanning_iff _ _).mp hδ2_sp,
      (PolygonalPath.isSpanning_iff _ _).mp hδ3_sp] at hmem_range
    have hmem_P'_or_c' : δ.verts i ∈ P' ∨ δ.verts i = c' := by
      rcases hmem_range with ((h1 | hmid) | h2) | h3
      · simp only [Finset.mem_coe, Finset.mem_insert] at h1
        rcases h1 with h | h | h
        · exact (hne_l h).elim
        · exact Or.inl (h ▸ hp_mem 0)
        · exact Or.inl (Finset.mem_sdiff.mp (hP1_sub h)).1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
        rcases hmid with h | h | h
        · exact Or.inl (h ▸ hp_mem 0)
        · exact Or.inr h
        · exact Or.inl (h ▸ hp_mem 3)
      · simp only [Finset.mem_coe, Finset.mem_insert] at h2
        rcases h2 with h | h | h
        · exact Or.inl (h ▸ hp_mem 3)
        · exact Or.inl (h ▸ hp_mem 4)
        · exact Or.inl (Finset.mem_sdiff.mp (hP2_sub h)).1
      · simp only [Finset.mem_coe, Finset.mem_insert] at h3
        rcases h3 with h | h | h
        · exact Or.inl (h ▸ hp_mem 4)
        · exact (hne_r h).elim
        · exact Or.inl (Finset.mem_sdiff.mp (hP3_sub h)).1
    rcases hmem_P'_or_c' with hq | hc'v
    · exact ⟨subset_lineInterHull P' hq, δ.verts i, hq, δ.verts i, hq, le_rfl, le_rfl⟩
    · rw [hc'v]
      exact ⟨hc'_hull, p 1, hp_mem 1, p 3, hp_mem 3, hp1_c'.le, hc'_lt_p3.le⟩
  · have h1 : δ.verts ⟨1, by omega⟩ = δ1.verts ⟨1, by omega⟩ := by
      rw [PolygonalPath.cast_verts hm_eq]
      rw [PolygonalPath.concat_verts_le δ12 δ3 _ (by simp; omega)]
      rw [PolygonalPath.concat_verts_le (δ1.concat δmid) δ2 _ (by simp)]
      rw [PolygonalPath.concat_verts_le δ1 δmid _ (by simp)]
      rfl
    rw [h1]
    rcases Finset.mem_insert.mp (spanning_second_and_penult hδ1_nc hδ1_sp hδ1_s hδ1_e).1 with
      h | h
    · exact h ▸ hp_mem 0
    · exact (Finset.mem_sdiff.mp (hP1_sub h)).1
  · have h2 : δ.verts (Fin.last m).castSucc = δ3.verts (Fin.last P3.card).castSucc := by
      rw [PolygonalPath.cast_verts hm_eq]
      rw [PolygonalPath.concat_verts_ge δ12 δ3 h123_join _ (by simp)]
      congr 1; exact Fin.ext (by simp)
    rw [h2]
    rcases Finset.mem_insert.mp (spanning_second_and_penult hδ3_nc hδ3_sp hδ3_s hδ3_e).2 with
      h | h
    · exact h ▸ hp_mem 4
    · exact (Finset.mem_sdiff.mp (hP3_sub h)).1

/-- Subcase A2 of `gp_lemma2_five_cup_cut`: `l` on/below `ℓ₁₂` and `r` strictly above `ℓ₄₅`. -/
theorem gp_lemma2_five_cup_cut_A2 {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {l r : EuclideanSpace ℝ (Fin 2)}
    (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0)
    {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {p3' c c' : EuclideanSpace ℝ (Fin 2)}
    (hP'_sub : (P.erase l).erase r ⊆ P) (hdx' : DistinctX ((P.erase l).erase r))
    (hq_lr : ∀ q ∈ (P.erase l).erase r, l 0 < q 0 ∧ q 0 < r 0)
    (hp_mem : ∀ i : Fin 5, p i ∈ (P.erase l).erase r)
    (h01 : (p 0) 0 < (p 1) 0) (h12 : (p 1) 0 < (p 2) 0)
    (h23 : (p 2) 0 < (p 3) 0) (h34 : (p 3) 0 < (p 4) 0)
    (hl_p0 : l 0 < (p 0) 0) (hp4_r : (p 4) 0 < r 0)
    (hp01_ne : p 0 ≠ p 1) (hp34_ne : p 3 ≠ p 4) (hc'p3_ne : c' ≠ p 3)
    (hp1_c' : (p 1) 0 < c' 0) (hc'_lt_p3 : c' 0 < (p 3) 0)
    (hp1_seg : p 1 ∈ openSegment ℝ (p 0) c') (hp3'_seg : p3' ∈ openSegment ℝ c' (p 3))
    (hp4_ab12 : 0 < orient2 (p 0) (p 1) (p 4)) (hp4_ab_c'3 : 0 < orient2 c' (p 3) (p 4))
    (hE1 : ∀ q ∈ (P.erase l).erase r, q 0 < (p 0) 0 → orient2 (p 0) (p 1) q ≤ 0)
    (hE3 : ∀ q ∈ (P.erase l).erase r, 0 < orient2 (p 0) (p 1) q →
      0 < orient2 (p 3) (p 4) q → q ≠ p3' → 0 < orient2 c' (p 3) q)
    (hc'_hull : c' ∈ lineInterHull ((P.erase l).erase r))
    (hδmid_x : ∀ z ∈ (twoEdgePath (p 0) c' (p 3)).pointSet, (p 0) 0 ≤ z 0 ∧ z 0 ≤ (p 3) 0)
    (hδmid_ab45 : ∀ z ∈ (twoEdgePath (p 0) c' (p 3)).pointSet, 0 ≤ orient2 (p 3) (p 4) z)
    (hδmid_on_12_or_c'3 : ∀ z ∈ (twoEdgePath (p 0) c' (p 3)).pointSet,
      orient2 (p 0) (p 1) z = 0 ∨ orient2 c' (p 3) z = 0)
    (hP_ge7 : 7 ≤ P.card)
    {Fu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ}
    (hFu_dir : ∃ d : EuclideanSpace ℝ (Fin 2), 0 < Fu d)
    (hFu_p3 : Fu c < Fu (p 3)) (hFu_p4 : Fu c < Fu (p 4)) (hFu_r : Fu c < Fu r)
    {P1 P2 P3 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP1_sub : P1 ⊆ (P.erase l).erase r \ {p 0, p 1, p3', p 3, p 4})
    (hP2_sub : P2 ⊆ (P.erase l).erase r \ {p 0, p 1, p3', p 3, p 4})
    (hP3_sub : P3 ⊆ (P.erase l).erase r \ {p 0, p 1, p3', p 3, p 4})
    (hP2_spec : ∀ q ∈ P2, 0 < orient2 (p 0) (p 1) q ∧ 0 < orient2 (p 3) (p 4) q)
    (hunion : P1 ∪ P2 ∪ P3 = (P.erase l).erase r \ {p 0, p 1, p3', p 3, p 4})
    (hcard_sum : P1.card + P2.card + P3.card = P.card - 7)
    (hP3_int : (P3 : Set _) ⊆
      interior (vStrip (l 0) (r 0) ∩ belowHalfplane (p 3) (p 4) ∩ {z | Fu c ≤ Fu z}))
    (hp4_fr_C3 : p 4 ∈ frontier (vStrip (l 0) (r 0) ∩ belowHalfplane (p 3) (p 4) ∩
      {z | Fu c ≤ Fu z}))
    {δ1 : PolygonalPath (P1.card + 1)}
    (hδ1_nc : δ1.IsNoncrossing) (hδ1_sp : δ1.IsSpanning (insert l (insert (p 0) P1)))
    (hδ1_s : δ1.startPt = l) (hδ1_e : δ1.endPt = p 0)
    (hδ1_sub : δ1.pointSet ⊆ vStrip (l 0) (r 0) ∩ belowHalfplane (p 0) (p 1) ∩ {z | Fu z ≤ Fu c})
    (h1m_nc : (δ1.concat (twoEdgePath (p 0) c' (p 3))).IsNoncrossing)
    (hr_bel : 0 < orient2 (p 3) (p 4) r) (hr_ab12 : 0 < orient2 (p 0) (p 1) r)
    (hr_ab_c'3 : 0 < orient2 c' (p 3) r) :
    ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
      2 ≤ m ∧ m + 1 ≤ P.card - 2 ∧
      δ.IsNoncrossing ∧ δ.Covers P ∧ δ.startPt = l ∧ δ.endPt = r ∧
      δ.pointSet ⊆ vStrip (l 0) (r 0) ∧
      (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
        δ.verts i ∈ lineInterHull ((P.erase l).erase r) ∧
        ∃ q₁ ∈ (P.erase l).erase r, ∃ q₂ ∈ (P.erase l).erase r,
          q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
      δ.verts ⟨1, by omega⟩ ∈ (P.erase l).erase r ∧
      δ.verts (Fin.last m).castSucc ∈ (P.erase l).erase r := by
  let P' := (P.erase l).erase r
  let δmid := twoEdgePath (p 0) c' (p 3)
  let C3 : Set (EuclideanSpace ℝ (Fin 2)) :=
    vStrip (l 0) (r 0) ∩ belowHalfplane (p 3) (p 4) ∩ {z | Fu c ≤ Fu z}
  let C2' : Set (EuclideanSpace ℝ (Fin 2)) :=
    vStrip ((p 0) 0) (r 0) ∩ aboveHalfplane (p 0) (p 1) ∩
      aboveHalfplane (p 3) (p 4) ∩ aboveHalfplane c' (p 3)
  have hC3_conv : Convex ℝ C3 :=
    ((convex_vStrip _ _).inter (convex_belowHalfplane _ _)).inter
      (convex_halfSpace_ge Fu.isLinear (Fu c))
  have hC3_closed : IsClosed C3 :=
    ((isClosed_vStrip _ _).inter (isClosed_belowHalfplane _ _)).inter
      (isClosed_Ici.preimage Fu.continuous_of_finiteDimensional)
  have hC2'_conv : Convex ℝ C2' :=
    (((convex_vStrip _ _).inter (convex_aboveHalfplane _ _)).inter
      (convex_aboveHalfplane _ _)).inter (convex_aboveHalfplane _ _)
  have hC2'_closed : IsClosed C2' :=
    (((isClosed_vStrip _ _).inter (isClosed_aboveHalfplane _ _)).inter
      (isClosed_aboveHalfplane _ _)).inter (isClosed_aboveHalfplane _ _)
  have hP2_int : (P2 : Set _) ⊆ interior C2' := by
    intro q hq
    have hqrem := hP2_sub hq
    obtain ⟨hq12, hq45⟩ := hP2_spec q hq
    have hqP' : q ∈ P' := (Finset.mem_sdiff.mp hqrem).1
    have hqnot : q ∉ ({p 0, p 1, p3', p 3, p 4} : Finset _) := (Finset.mem_sdiff.mp hqrem).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot
    have hqp0 : (p 0) 0 < q 0 := by
      rcases lt_or_gt_of_ne (hdx'.ne_x hqP' (hp_mem 0) hqnot.1) with hlt | hgt
      · exfalso; linarith [hE1 q hqP' hlt]
      · exact hgt
    exact open_mem_C2_of_strict (r 0) hqp0 (hq_lr q hqP').2 hq12 hq45
      (hE3 q hqP' hq12 hq45 hqnot.2.2.1)
  have hp3_fr_C3 : p 3 ∈ frontier C3 :=
    mem_frontier_of_closed_le hC3_closed (L := lineFunc (p 3) (p 4))
      (c := lineFunc (p 3) (p 4) (p 3))
      ⟨⟨⟨hlmin _ (hP'_sub (hp_mem 3)), hrmax _ (hP'_sub (hp_mem 3))⟩,
        by rw [mem_belowHalfplane_iff, orient2_self_outer]⟩,
        Set.mem_ofPred_eq.mpr hFu_p3.le⟩
      (fun z hz ↦ by
        have h := hz.1.2; rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      rfl (exists_lineFunc_pos hp34_ne)
  have hp4_fr_C2' : p 4 ∈ frontier C2' :=
    mem_frontier_of_closed_ge hC2'_closed (L := lineFunc (p 3) (p 4))
      (c := lineFunc (p 3) (p 4) (p 3))
      ⟨⟨⟨⟨(h01.trans (h12.trans (h23.trans h34))).le, hp4_r.le⟩, hp4_ab12.le⟩,
        by rw [mem_aboveHalfplane_iff, orient2_self_right]⟩, hp4_ab_c'3.le⟩
      (fun z hz ↦ by
        have h := hz.1.2; rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      (by have h := orient2_self_right (p 3) (p 4); rw [orient2_eq_lineFunc_sub] at h; linarith)
      (exists_lineFunc_pos hp34_ne)
  have hr_fr_C2' : r ∈ frontier C2' :=
    mem_frontier_of_closed_le hC2'_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      (c := r 0)
      ⟨⟨⟨⟨(h01.trans (h12.trans (h23.trans (h34.trans hp4_r)))).le, le_rfl⟩,
        hr_ab12.le⟩, hr_bel.le⟩, hr_ab_c'3.le⟩
      (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.1.1.2) rfl ⟨mkPt 1 0, by simp⟩
  obtain ⟨δ3, hδ3_nc, hδ3_sp, hδ3_s, hδ3_e, hδ3_cl, hδ3_rel⟩ :=
    convex_lemma_general hC3_conv P3 hP3_int hp3_fr_C3 hp4_fr_C3 hp34_ne
  obtain ⟨δ2, hδ2_nc, hδ2_sp, hδ2_s, hδ2_e, hδ2_cl, hδ2_rel⟩ :=
    convex_lemma_general hC2'_conv P2 hP2_int hp4_fr_C2' hr_fr_C2'
      (fun h ↦ hp4_r.ne (congrArg (· 0) h))
  have hδ3_sub : δ3.pointSet ⊆ C3 := hC3_closed.closure_eq ▸ hδ3_cl
  have hδ2_sub : δ2.pointSet ⊆ C2' := hC2'_closed.closure_eq ▸ hδ2_cl
  have hδ3_ri := relInterior_subset_interior_union_openSegment hδ3_s hδ3_e hδ3_rel
  have hδ2_ri := relInterior_subset_interior_union_openSegment hδ2_s hδ2_e hδ2_rel
  have h1m_join : δ1.endPt = δmid.startPt := by rw [hδ1_e, twoEdgePath_startPt]
  have h1m_3_inter : (δ1.concat δmid).pointSet ∩ δ3.pointSet ⊆ {p 3} := by
    rw [PolygonalPath.pointSet_concat _ _ h1m_join]
    intro z ⟨hz12, hz3⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzp4 : z ≠ p 4 := fun h ↦ by
      subst z
      rcases hz12 with hz1 | hzmid
      · linarith [Set.mem_ofPred_eq.mp (hδ1_sub hz1).2]
      · linarith [(hδmid_x _ hzmid).2]
    have hz3_ri := hδ3_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
      ⟨hz3, hδ3_s.symm ▸ hne, hδ3_e.symm ▸ hzp4⟩)
    rcases hz12 with hz1 | hzmid
    · rcases hz3_ri with hint | hop
      · linarith [interior_halfSpace_ge_gt hFu_dir
          (interior_mono (fun w (hw : w ∈ C3) ↦ hw.2) hint),
          Set.mem_ofPred_eq.mp (hδ1_sub hz1).2]
      · linarith [linear_pos_on_openSegment hFu_p3 hFu_p4 hop,
          Set.mem_ofPred_eq.mp (hδ1_sub hz1).2]
    · rcases hz3_ri with hint | hop
      · linarith [interior_belowHalfplane_neg hp34_ne
          (interior_mono (fun w (hw : w ∈ C3) ↦ hw.1.2) hint), hδmid_ab45 z hzmid]
      · linarith [(x_lt_of_mem_openSegment h34 hop).1, (hδmid_x z hzmid).2]
  let δ13 := (δ1.concat δmid).concat δ3
  have h13_join : (δ1.concat δmid).endPt = δ3.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h1m_join, twoEdgePath_endPt, hδ3_s]
  have hδ13_nc : δ13.IsNoncrossing :=
    h1m_nc.concat hδ3_nc h13_join (by
      rw [PolygonalPath.concat_endPt _ _ h1m_join, twoEdgePath_endPt]; exact h1m_3_inter)
  have h13_2_inter : δ13.pointSet ∩ δ2.pointSet ⊆ {p 4} := by
    rw [PolygonalPath.pointSet_concat _ _ h13_join, PolygonalPath.pointSet_concat _ _ h1m_join]
    intro z ⟨hz13, hz2⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzr : z ≠ r := fun h ↦ by
      subst z
      rcases hz13 with (hz1 | hzmid) | hz3
      · linarith [Set.mem_ofPred_eq.mp (hδ1_sub hz1).2]
      · linarith [(hδmid_x _ hzmid).2]
      · linarith [mem_belowHalfplane_iff.mp (hδ3_sub hz3).1.2]
    have hz2_ri := hδ2_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
      ⟨hz2, hδ2_s.symm ▸ hne, hδ2_e.symm ▸ hzr⟩)
    have hstrict : 0 < orient2 (p 0) (p 1) z ∧ 0 < orient2 (p 3) (p 4) z ∧
        0 < orient2 c' (p 3) z := by
      rcases hz2_ri with hint | hop
      · exact ⟨interior_aboveHalfplane_pos hp01_ne
            (interior_mono (fun w (hw : w ∈ C2') ↦ hw.1.1.2) hint),
          interior_aboveHalfplane_pos hp34_ne
            (interior_mono (fun w (hw : w ∈ C2') ↦ hw.1.2) hint),
          interior_aboveHalfplane_pos hc'p3_ne
            (interior_mono (fun w (hw : w ∈ C2') ↦ hw.2) hint)⟩
      · exact ⟨orient2_pos_of_mem_openSegment hp4_ab12.le hr_ab12 hop,
          orient2_pos_of_mem_openSegment (orient2_self_right (p 3) (p 4)).ge hr_bel hop,
          orient2_pos_of_mem_openSegment hp4_ab_c'3.le hr_ab_c'3 hop⟩
    rcases hz13 with (hz1 | hzmid) | hz3
    · linarith [mem_belowHalfplane_iff.mp (hδ1_sub hz1).1.2, hstrict.1]
    · rcases hδmid_on_12_or_c'3 z hzmid with h0 | h0
      · linarith [hstrict.1]
      · linarith [hstrict.2.2]
    · linarith [mem_belowHalfplane_iff.mp (hδ3_sub hz3).1.2, hstrict.2.1]
  let δraw := δ13.concat δ2
  have h132_join : δ13.endPt = δ2.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h13_join, hδ3_e, hδ2_s]
  have hraw_nc : δraw.IsNoncrossing :=
    hδ13_nc.concat hδ2_nc h132_join (by
      rw [PolygonalPath.concat_endPt _ _ h13_join, hδ3_e]; exact h13_2_inter)
  let m : ℕ := P.card - 3
  have hm_eq : P1.card + 1 + 2 + (P3.card + 1) + (P2.card + 1) = m + 1 := by omega
  let δ : PolygonalPath (m + 1) := δraw.cast hm_eq
  have hstart_δ : δ.startPt = l := by
    rw [PolygonalPath.cast_startPt, PolygonalPath.concat_startPt, PolygonalPath.concat_startPt,
      PolygonalPath.concat_startPt, hδ1_s]
  have hend_δ : δ.endPt = r := by
    rw [PolygonalPath.cast_endPt, PolygonalPath.concat_endPt _ _ h132_join, hδ2_e]
  refine ⟨m, δ, by omega, by omega, hraw_nc.cast hm_eq, ?_, hstart_δ, hend_δ, ?_, ?_, ?_, ?_⟩
  · rw [PolygonalPath.covers_iff, PolygonalPath.pointSet_cast,
      PolygonalPath.pointSet_concat _ _ h132_join, PolygonalPath.pointSet_concat _ _ h13_join,
      PolygonalPath.pointSet_concat _ _ h1m_join]
    intro q hqP
    by_cases hql : q = l
    · subst q; exact Or.inl (Or.inl (Or.inl (by
        rw [← hδ1_s, PolygonalPath.startPt_eq]; exact δ1.vert_mem_pointSet 0)))
    · by_cases hqr : q = r
      · subst q; exact Or.inr (by
          rw [← hδ2_e, PolygonalPath.endPt_eq]; exact δ2.vert_mem_pointSet (Fin.last _))
      · have hqP' : q ∈ P' := Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hql, hqP⟩⟩
        by_cases h5 : q ∈ ({p 0, p 1, p3', p 3, p 4} : Finset _)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h5
          rcases h5 with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr (by
              rw [pointSet_twoEdgePath]; exact Or.inl (left_mem_segment ℝ _ _))))
          · exact Or.inl (Or.inl (Or.inr (by
              rw [pointSet_twoEdgePath]
              exact Or.inl (openSegment_subset_segment ℝ _ _ hp1_seg))))
          · exact Or.inl (Or.inl (Or.inr (by
              rw [pointSet_twoEdgePath]
              exact Or.inr (openSegment_subset_segment ℝ _ _ hp3'_seg))))
          · exact Or.inl (Or.inl (Or.inr (by
              rw [pointSet_twoEdgePath]; exact Or.inr (right_mem_segment ℝ _ _))))
          · exact Or.inr (by
              rw [← hδ2_s, PolygonalPath.startPt_eq]; exact δ2.vert_mem_pointSet 0)
        · have hqrem : q ∈ P' \ {p 0, p 1, p3', p 3, p 4} := Finset.mem_sdiff.mpr ⟨hqP', h5⟩
          rw [← hunion] at hqrem; simp only [Finset.mem_union] at hqrem
          rcases hqrem with (hq1 | hq2) | hq3
          · exact Or.inl (Or.inl (Or.inl
              ((PolygonalPath.covers_iff _ _).mp hδ1_sp.covers (by simp [hq1]))))
          · exact Or.inr
              ((PolygonalPath.covers_iff _ _).mp hδ2_sp.covers (by simp [hq2]))
          · exact Or.inl (Or.inr
              ((PolygonalPath.covers_iff _ _).mp hδ3_sp.covers (by simp [hq3])))
  · rw [PolygonalPath.pointSet_cast, PolygonalPath.pointSet_concat _ _ h132_join,
      PolygonalPath.pointSet_concat _ _ h13_join, PolygonalPath.pointSet_concat _ _ h1m_join]
    refine Set.union_subset (Set.union_subset (Set.union_subset
      (fun z hz ↦ (hδ1_sub hz).1.1)
      (fun z hz ↦ ⟨hl_p0.le.trans (hδmid_x z hz).1,
        (hδmid_x z hz).2.trans (h34.trans hp4_r).le⟩))
      (fun z hz ↦ (hδ3_sub hz).1.1))
      (fun z hz ↦ ⟨hl_p0.le.trans (hδ2_sub hz).1.1.1.1, (hδ2_sub hz).1.1.1.2⟩)
  · intro i hi0 hil
    have hinj := ((PolygonalPath.isNoncrossing_iff _).mp (hraw_nc.cast hm_eq)).1
    have hv0 : δ.verts 0 = l := (PolygonalPath.startPt_eq δ).symm.trans hstart_δ
    have hvl : δ.verts (Fin.last (m + 1)) = r := (PolygonalPath.endPt_eq δ).symm.trans hend_δ
    have hne_l : δ.verts i ≠ l := fun h ↦ hi0 (hinj (h.trans hv0.symm))
    have hne_r : δ.verts i ≠ r := fun h ↦ hil (hinj (h.trans hvl.symm))
    have hmem_range : δ.verts i ∈ Set.range δraw.verts := by
      rw [← PolygonalPath.range_verts_cast hm_eq]; exact ⟨i, rfl⟩
    rw [PolygonalPath.range_verts_concat _ _ h132_join,
      PolygonalPath.range_verts_concat _ _ h13_join,
      PolygonalPath.range_verts_concat _ _ h1m_join,
      (PolygonalPath.isSpanning_iff _ _).mp hδ1_sp, range_verts_twoEdgePath,
      (PolygonalPath.isSpanning_iff _ _).mp hδ3_sp,
      (PolygonalPath.isSpanning_iff _ _).mp hδ2_sp] at hmem_range
    have hmem_P'_or_c' : δ.verts i ∈ P' ∨ δ.verts i = c' := by
      rcases hmem_range with ((h1 | hmid) | h3) | h2
      · simp only [Finset.mem_coe, Finset.mem_insert] at h1
        rcases h1 with h | h | h
        · exact (hne_l h).elim
        · exact Or.inl (h ▸ hp_mem 0)
        · exact Or.inl (Finset.mem_sdiff.mp (hP1_sub h)).1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
        rcases hmid with h | h | h
        · exact Or.inl (h ▸ hp_mem 0)
        · exact Or.inr h
        · exact Or.inl (h ▸ hp_mem 3)
      · simp only [Finset.mem_coe, Finset.mem_insert] at h3
        rcases h3 with h | h | h
        · exact Or.inl (h ▸ hp_mem 3)
        · exact Or.inl (h ▸ hp_mem 4)
        · exact Or.inl (Finset.mem_sdiff.mp (hP3_sub h)).1
      · simp only [Finset.mem_coe, Finset.mem_insert] at h2
        rcases h2 with h | h | h
        · exact Or.inl (h ▸ hp_mem 4)
        · exact (hne_r h).elim
        · exact Or.inl (Finset.mem_sdiff.mp (hP2_sub h)).1
    rcases hmem_P'_or_c' with hq | hc'v
    · exact ⟨subset_lineInterHull P' hq, δ.verts i, hq, δ.verts i, hq, le_rfl, le_rfl⟩
    · rw [hc'v]
      exact ⟨hc'_hull, p 1, hp_mem 1, p 3, hp_mem 3, hp1_c'.le, hc'_lt_p3.le⟩
  · have h1 : δ.verts ⟨1, by omega⟩ = δ1.verts ⟨1, by omega⟩ := by
      rw [PolygonalPath.cast_verts hm_eq]
      rw [PolygonalPath.concat_verts_le δ13 δ2 _ (by simp; omega)]
      rw [PolygonalPath.concat_verts_le (δ1.concat δmid) δ3 _ (by simp)]
      rw [PolygonalPath.concat_verts_le δ1 δmid _ (by simp)]
      rfl
    rw [h1]
    rcases Finset.mem_insert.mp (spanning_second_and_penult hδ1_nc hδ1_sp hδ1_s hδ1_e).1 with
      h | h
    · exact h ▸ hp_mem 0
    · exact (Finset.mem_sdiff.mp (hP1_sub h)).1
  · have h2 : δ.verts (Fin.last m).castSucc = δ2.verts (Fin.last P2.card).castSucc := by
      rw [PolygonalPath.cast_verts hm_eq]
      rw [PolygonalPath.concat_verts_ge δ13 δ2 h132_join _ (by simp)]
      congr 1; exact Fin.ext (by simp)
    rw [h2]
    rcases Finset.mem_insert.mp (spanning_second_and_penult hδ2_nc hδ2_sp hδ2_s hδ2_e).2 with
      h | h
    · exact h ▸ hp_mem 4
    · exact (Finset.mem_sdiff.mp (hP2_sub h)).1


end FiveCupCut

end Papers.arxiv_2303_04350
