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

public import Papers.arxiv_2303_04350.CoveringPathsGPCut

import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General-Position Case of Lemma 2 (`arXiv:2303.04350`)

This module completes the general-position proof of **Lemma 2 (`\label{27-lemma}`,
`main.tex:196-274`)**: given a finite set `P` of at least `23` points with distinct `x`-coordinates
whose interior `P' = (P.erase l).erase r` is in general position, `covering_path_23_gp` constructs
a noncrossing covering path `δ` with `m + 1 ≤ |P| - 2` edges (`2 ≤ m`) from `l` to `r` inside
`vStrip (l 0) (r 0)` whose non-endpoint vertices lie in `lineInterHull (P.erase r)` and are
`x`-sandwiched by `P'`, and whose penultimate vertex belongs to `P.erase r`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Collinear Lower-Hull Edge and Four-Edge Lower-Hull Subcases -/

section CaseIIHelpers

/-- Helper for Case (ii) when `l' ∈ P'` is a lower-hull neighbor of `l` such that `l, p₀, l'` are
collinear with `l' ≠ p₀`. Then `edgePath l l' ⊕ δ₁` covers `P` in `≤ P.card - 2` edges (`≥ 3`). -/
private lemma gp_lemma2_collinear_hull_edge {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdx : DistinctX P) {l r l' p0 p1 : EuclideanSpace ℝ (Fin 2)}
    (hlP : l ∈ P) (hrP : r ∈ P) (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0)
    (hl'P' : l' ∈ (P.erase l).erase r) (hp0P' : p0 ∈ (P.erase l).erase r)
    (hp1P' : p1 ∈ (P.erase l).erase r) (hl'_ne_p0 : l' ≠ p0)
    (hp0_on : orient2 l l' p0 = 0) (hp1_pos : 0 < orient2 l l' p1)
    (hl'_above : ∀ q ∈ P, 0 ≤ orient2 l l' q)
    (hl'_col : ∀ q ∈ P, orient2 l l' q = 0 → l 0 ≤ q 0 ∧ q 0 ≤ l' 0) :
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
  classical
  let P' := (P.erase l).erase r
  have hP'_sub : P' ⊆ P := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hq_lr : ∀ q ∈ P', l 0 < q 0 ∧ q 0 < r 0 := fun q hq ↦
    ⟨lt_of_le_of_ne (hlmin q (hP'_sub hq))
      (hdx.ne_x (hP'_sub hq) hlP (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1).symm,
     lt_of_le_of_ne (hrmax q (hP'_sub hq))
      (hdx.ne_x (hP'_sub hq) hrP (Finset.mem_erase.mp hq).1)⟩
  have hl'_lr := hq_lr l' hl'P'
  have hll'_ne : l ≠ l' := fun h ↦ hl'_lr.1.ne (congrArg (· 0) h)
  have hl'r_ne : l' ≠ r := fun h ↦ hl'_lr.2.ne (congrArg (· 0) h)
  have hP'_card : P'.card + 2 = P.card := by
    have hl_er : l ∈ P.erase r := Finset.mem_erase.mpr
      ⟨fun h ↦ by linarith [h.symm ▸ hl'_lr.1, hl'_lr.2], hlP⟩
    have h1 : (P.erase r).card + 1 = P.card := Finset.card_erase_add_one hrP
    have h2 : ((P.erase r).erase l).card + 1 = (P.erase r).card := Finset.card_erase_add_one hl_er
    have hcomm : P' = (P.erase r).erase l := Finset.erase_right_comm
    rw [hcomm]; omega
  let P1 : Finset (EuclideanSpace ℝ (Fin 2)) := P'.filter (fun q ↦ 0 < orient2 l l' q)
  have hp1_P1 : p1 ∈ P1 := Finset.mem_filter.mpr ⟨hp1P', hp1_pos⟩
  have hP1_sub : P1 ⊆ P' \ {l', p0} := by
    intro q hq
    obtain ⟨hqP', hqpos⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_sdiff.mpr ⟨hqP', ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by rw [h, orient2_self_right] at hqpos; exact lt_irrefl 0 hqpos,
      fun h ↦ by rw [h] at hqpos; linarith⟩
  have hP1_card_le : P1.card + 2 ≤ P'.card := by
    have hpair_sub : ({l', p0} : Finset _) ⊆ P' := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hpair_card : ({l', p0} : Finset _).card = 2 := by
      simp [Finset.card_insert_of_notMem, hl'_ne_p0]
    have hsd : (P' \ {l', p0}).card + 2 = P'.card := by
      have h := Finset.card_sdiff_add_card_eq_card hpair_sub
      rwa [hpair_card] at h
    have hle := Finset.card_le_card hP1_sub
    omega
  have hP1_pos : 1 ≤ P1.card := Finset.card_pos.mpr ⟨p1, hp1_P1⟩
  let C : Set (EuclideanSpace ℝ (Fin 2)) := vStrip (l 0) (r 0) ∩ aboveHalfplane l l'
  have hC_conv : Convex ℝ C := (convex_vStrip _ _).inter (convex_aboveHalfplane _ _)
  have hC_closed : IsClosed C := (isClosed_vStrip _ _).inter (isClosed_aboveHalfplane _ _)
  have hP1_int : (P1 : Set _) ⊆ interior C := by
    intro q hq
    obtain ⟨hqP', hqpos⟩ := Finset.mem_filter.mp hq
    let U := {w : EuclideanSpace ℝ (Fin 2) | l 0 < w 0} ∩ {w | w 0 < r 0} ∩
      {w | lineFunc l l' l < lineFunc l l' w}
    have hUo : IsOpen U :=
      ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
        (isOpen_lt continuous_const (lineFunc l l').continuous_of_finiteDimensional)
    refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo, ⟨⟨(hq_lr q hqP').1, (hq_lr q hqP').2⟩, ?_⟩⟩
    · rcases hw with ⟨⟨w1, w2⟩, w3⟩
      refine ⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩
      rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hqpos; linarith
  have hl'_fr : l' ∈ frontier C :=
    mem_frontier_of_closed_ge hC_closed (L := lineFunc l l') (c := lineFunc l l' l)
      ⟨⟨hl'_lr.1.le, hl'_lr.2.le⟩, by rw [mem_aboveHalfplane_iff, orient2_self_right]⟩
      (fun z hz ↦ by
        have h := hz.2; rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      (by have h := orient2_self_right l l'; rw [orient2_eq_lineFunc_sub] at h; linarith)
      (exists_lineFunc_pos hll'_ne)
  have hr_fr : r ∈ frontier C :=
    mem_frontier_of_closed_le hC_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      (c := r 0)
      ⟨⟨(hl'_lr.1.trans hl'_lr.2).le, le_rfl⟩, hl'_above r hrP⟩
      (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.2) rfl ⟨mkPt 1 0, by simp⟩
  obtain ⟨δ1, hδ1_nc, hδ1_sp, hδ1_s, hδ1_e, hδ1_cl, hδ1_rel⟩ :=
    convex_lemma_general hC_conv P1 hP1_int hl'_fr hr_fr hl'r_ne
  have hδ1_sub : δ1.pointSet ⊆ C := hC_closed.closure_eq ▸ hδ1_cl
  have hδ1_ri : δ1.relInterior ⊆ interior C := hδ1_rel (Or.inl ⟨p1, hp1_P1⟩)
  let δ0 := PolygonalPath.edgePath l l'
  have hδ0_nc : δ0.IsNoncrossing := PolygonalPath.isNoncrossing_edgePath_iff.mpr hll'_ne
  have h01_inter : δ0.pointSet ∩ δ1.pointSet ⊆ {l'} := by
    rw [PolygonalPath.pointSet_edgePath]
    intro z ⟨hz0, hz1⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzr : z ≠ r := fun h ↦ by
      subst h; linarith [(x_bounds_of_mem_segment hl'_lr.1.le hz0).2, hl'_lr.2]
    have hint := hδ1_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
      ⟨hz1, hδ1_s.symm ▸ hne, hδ1_e.symm ▸ hzr⟩)
    have hpos := interior_aboveHalfplane_pos hll'_ne
      (interior_mono (fun w (hw : w ∈ C) ↦ hw.2) hint)
    have h0 := orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hz0
    linarith
  let δraw := δ0.concat δ1
  have hjoin : δ0.endPt = δ1.startPt := by rw [PolygonalPath.edgePath_endPt, hδ1_s]
  have hraw_nc : δraw.IsNoncrossing := hδ0_nc.concat hδ1_nc hjoin (by
    rw [PolygonalPath.edgePath_endPt]; exact h01_inter)
  let m : ℕ := P1.card + 1
  have hm_eq : 1 + (P1.card + 1) = m + 1 := by omega
  let δ : PolygonalPath (m + 1) := δraw.cast hm_eq
  refine ⟨m, δ, by omega, by omega, hraw_nc.cast hm_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PolygonalPath.covers_iff, PolygonalPath.pointSet_cast,
      PolygonalPath.pointSet_concat _ _ hjoin, PolygonalPath.pointSet_edgePath]
    intro q hqP
    by_cases hql : q = l
    · subst hql; exact Or.inl (left_mem_segment ℝ _ _)
    · by_cases hqr : q = r
      · subst hqr
        exact Or.inr (by rw [← hδ1_e, PolygonalPath.endPt_eq]; exact δ1.vert_mem_pointSet _)
      · have hqP' : q ∈ P' := Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hql, hqP⟩⟩
        rcases eq_or_lt_of_le (hl'_above q hqP) with h0 | hpos
        · have hb := hl'_col q hqP h0.symm
          exact Or.inl (mem_segment_of_orient2_zero hb.1 hb.2 hl'_lr.1 h0.symm)
        · have hqP1 : q ∈ P1 := Finset.mem_filter.mpr ⟨hqP', hpos⟩
          exact Or.inr ((PolygonalPath.covers_iff _ _).mp hδ1_sp.covers (by simp [hqP1]))
  · rw [PolygonalPath.cast_startPt, PolygonalPath.concat_startPt, PolygonalPath.edgePath_startPt]
  · rw [PolygonalPath.cast_endPt, PolygonalPath.concat_endPt _ _ hjoin, hδ1_e]
  · rw [PolygonalPath.pointSet_cast, PolygonalPath.pointSet_concat _ _ hjoin,
      PolygonalPath.pointSet_edgePath]
    exact Set.union_subset
      ((convex_vStrip (l 0) (r 0)).segment_subset
        ⟨le_rfl, (hl'_lr.1.trans hl'_lr.2).le⟩ ⟨hl'_lr.1.le, hl'_lr.2.le⟩)
      (fun z hz ↦ (hδ1_sub hz).1)
  · intro i hi0 hil
    have hinj := ((PolygonalPath.isNoncrossing_iff _).mp (hraw_nc.cast hm_eq)).1
    have hst_eq : δ.verts 0 = l := by
      rw [← PolygonalPath.startPt_eq, PolygonalPath.cast_startPt, PolygonalPath.concat_startPt,
        PolygonalPath.edgePath_startPt]
    have hend_eq : δ.verts (Fin.last (m + 1)) = r := by
      rw [← PolygonalPath.endPt_eq, PolygonalPath.cast_endPt,
        PolygonalPath.concat_endPt _ _ hjoin, hδ1_e]
    have hne_l : δ.verts i ≠ l := fun h ↦ hi0 (hinj (h.trans hst_eq.symm))
    have hne_r : δ.verts i ≠ r := fun h ↦ hil (hinj (h.trans hend_eq.symm))
    have hmem_range : δ.verts i ∈ Set.range δraw.verts := by
      rw [← PolygonalPath.range_verts_cast hm_eq]; exact ⟨i, rfl⟩
    rw [PolygonalPath.range_verts_concat _ _ hjoin, PolygonalPath.range_verts_edgePath,
      (PolygonalPath.isSpanning_iff _ _).mp hδ1_sp] at hmem_range
    have hqP' : δ.verts i ∈ P' := by
      rcases hmem_range with h0 | h1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
        rcases h0 with h | h
        · exact (hne_l h).elim
        · exact h ▸ hl'P'
      · simp only [Finset.mem_coe, Finset.mem_insert] at h1
        rcases h1 with h | h | h
        · exact h ▸ hl'P'
        · exact (hne_r h).elim
        · exact (Finset.mem_filter.mp h).1
    exact ⟨subset_lineInterHull P' hqP', δ.verts i, hqP', δ.verts i, hqP', le_rfl, le_rfl⟩
  · have h1 : δ.verts ⟨1, by omega⟩ = l' := by
      have hc0 := (concat_verts_second_penult δ0 δ1 hjoin).1
      rw [PolygonalPath.cast_verts]
      have hcast : Fin.cast (by omega : m + 1 + 1 = 1 + (P1.card + 1) + 1) ⟨1, by omega⟩ =
          ⟨1, by omega⟩ := Fin.ext rfl
      rw [hcast, hc0]
      exact (PolygonalPath.endPt_eq δ0).symm.trans (PolygonalPath.edgePath_endPt l l')
    rw [h1]; exact hl'P'
  · have h2 : δ.verts (Fin.last m).castSucc = δ1.verts (Fin.last P1.card).castSucc := by
      have hc0 := (concat_verts_second_penult δ0 δ1 hjoin).2
      rw [PolygonalPath.cast_verts]
      have hcast : Fin.cast (by omega : m + 1 + 1 = 1 + (P1.card + 1) + 1)
          (Fin.last m).castSucc = (Fin.last (1 + P1.card)).castSucc :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_last]; omega)
      rw [hcast]; exact hc0
    rw [h2]
    rcases Finset.mem_insert.mp (spanning_second_and_penult hδ1_nc hδ1_sp hδ1_s hδ1_e).2 with
      h | h
    · exact h ▸ hl'P'
    · exact (Finset.mem_filter.mp h).1

/-- Helper for **Case (ii.2)** (`main.tex:269-274`): when the lower hull chain
`ch : Fin (k + 1) → ℝ²` of `P` from `l` to `r` has `k ≥ 4` edges (and `P' = (P.erase l).erase r`
is in general position), `twoEdgePath q₀ c q₃ ⊕ δ₁` (with `c = lineInter q₀ q₁ q₂ q₃`) covers `P`
in `≤ P.card - 2` edges with `c ∈ lineInterHull (P.erase r)` `x`-sandwiched by `q₁, q₂ ∈ P'`. -/
private lemma gp_lemma2_lower_hull_ge4 {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdx : DistinctX P) {l r : EuclideanSpace ℝ (Fin 2)} (hlP : l ∈ P) (hrP : r ∈ P)
    (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0)
    (hgen : InGeneralPosition ((P.erase l).erase r))
    {k : ℕ} (hk4 : 4 ≤ k) {ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)}
    (hch0 : ch 0 = l) (hchlast : ch (Fin.last k) = r) (hchP : ∀ i, ch i ∈ P)
    (hch_mono : StrictMono (fun i ↦ (ch i) 0)) (hch_cup : IsCupSeq ch)
    (hch_above : ∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P →
      0 ≤ orient2 (ch i.castSucc) (ch i.succ) q)
    (hch_col : ∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P →
      orient2 (ch i.castSucc) (ch i.succ) q = 0 →
      (ch i.castSucc) 0 ≤ q 0 ∧ q 0 ≤ (ch i.succ) 0) :
    ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
      2 ≤ m ∧ m + 1 ≤ P.card - 2 ∧
      δ.IsNoncrossing ∧ δ.Covers P ∧ δ.startPt = l ∧ δ.endPt = r ∧
      δ.pointSet ⊆ vStrip (l 0) (r 0) ∧
      (∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → δ.verts i ∈ lineInterHull (P.erase r)) ∧
      (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
        ∃ q₁ ∈ (P.erase l).erase r, ∃ q₂ ∈ (P.erase l).erase r,
          q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
      δ.verts (Fin.last m).castSucc ∈ P.erase r := by
  classical
  let P' := (P.erase l).erase r
  have hP'_sub : P' ⊆ P := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hP'_sub_er : P' ⊆ P.erase r := fun q hq ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2⟩
  let q0 := ch ⟨0, by omega⟩
  let q1 := ch ⟨1, by omega⟩
  let q2 := ch ⟨2, by omega⟩
  let q3 := ch ⟨3, by omega⟩
  have hq0_eq : q0 = l := hch0
  have h01 : q0 0 < q1 0 := hch_mono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : q1 0 < q2 0 := hch_mono (Fin.mk_lt_mk.mpr (by omega))
  have h23 : q2 0 < q3 0 := hch_mono (Fin.mk_lt_mk.mpr (by omega))
  have h3r : q3 0 < r 0 :=
    hchlast ▸ hch_mono (show (⟨3, by omega⟩ : Fin (k + 1)) < Fin.last k from by
      rw [Fin.lt_def]; simp; omega)
  have hq1_P' : q1 ∈ P' := Finset.mem_erase.mpr
    ⟨fun h ↦ (h12.trans (h23.trans h3r)).ne (congrArg (· 0) h),
     Finset.mem_erase.mpr ⟨fun h ↦ h01.ne' (congrArg (· 0) (h.trans hq0_eq.symm)), hchP _⟩⟩
  have hq2_P' : q2 ∈ P' := Finset.mem_erase.mpr
    ⟨fun h ↦ (h23.trans h3r).ne (congrArg (· 0) h),
     Finset.mem_erase.mpr ⟨fun h ↦ (h01.trans h12).ne'
      (congrArg (· 0) (h.trans hq0_eq.symm)), hchP _⟩⟩
  have hq3_P' : q3 ∈ P' := Finset.mem_erase.mpr
    ⟨fun h ↦ h3r.ne (congrArg (· 0) h),
     Finset.mem_erase.mpr ⟨fun h ↦ (h01.trans (h12.trans h23)).ne'
      (congrArg (· 0) (h.trans hq0_eq.symm)), hchP _⟩⟩
  have hq0_er : q0 ∈ P.erase r := Finset.mem_erase.mpr
    ⟨fun h ↦ (h01.trans (h12.trans (h23.trans h3r))).ne (congrArg (· 0) h), hchP _⟩
  have hs01 : slope q0 q1 < slope q1 q2 := hch_cup.slope_lt 0 (by omega)
  have hs12 : slope q1 q2 < slope q2 q3 := hch_cup.slope_lt 1 (by omega)
  have hD_pos : 0 < cross2 (q1 - q0) (q3 - q2) := by
    rw [cross2_sub_eq_mul_slope_sub h01.ne h23.ne]
    exact mul_pos (mul_pos (sub_pos.mpr h01) (sub_pos.mpr h23)) (sub_pos.mpr (hs01.trans hs12))
  let c := lineInter q0 q1 q2 q3
  obtain ⟨hq1_c, hc_q2, hq1_seg, hq2_seg⟩ := lineInter_four_cup h01 h12 h23 hs01 hs12
  have hc_on01 : orient2 q0 q1 c = 0 := orient2_lineInter_left _ _ _ _
  have hc_on23 : orient2 q2 q3 c = 0 := orient2_lineInter_right hD_pos.ne'
  have hc_hull : c ∈ lineInterHull (P.erase r) :=
    lineInter_mem_lineInterHull hq0_er (hP'_sub_er hq1_P') (hP'_sub_er hq2_P')
      (hP'_sub_er hq3_P') hD_pos.ne'
  have h01_ne : q0 ≠ q1 := fun h ↦ h01.ne (congrArg (· 0) h)
  have h12_ne : q1 ≠ q2 := fun h ↦ h12.ne (congrArg (· 0) h)
  have h23_ne : q2 ≠ q3 := fun h ↦ h23.ne (congrArg (· 0) h)
  have h3r_ne : q3 ≠ r := fun h ↦ h3r.ne (congrArg (· 0) h)
  -- Check positive orientations of `q3` and `r` relative to `q0, q1, q2, q3`.
  have hq3_01 : 0 < orient2 q0 q1 q3 := by
    have d12 : 0 < q2 0 - q1 0 := sub_pos.mpr h12
    have d23 : 0 < q3 0 - q2 0 := sub_pos.mpr h23
    have d13 : 0 < q3 0 - q1 0 := sub_pos.mpr (h12.trans h23)
    have hsl : slope q0 q1 < slope q1 q3 := by
      have hs12_13 : slope q1 q2 < slope q1 q3 := by
        simp only [slope_eq] at hs12 ⊢
        rw [div_lt_div_iff₀ d12 d23] at hs12
        exact (div_lt_div_iff₀ d12 d13).mpr (by nlinarith)
      exact hs01.trans hs12_13
    exact (orient2_pos_iff_slope_lt h01 (h12.trans h23)).mpr hsl
  have hq3_12 : 0 < orient2 q1 q2 q3 := (orient2_pos_iff_slope_lt h12 h23).mpr hs12
  -- Show `slope q2 q3 < slope q3 r` by induction along the cup tail `ch 3 .. ch k = r`!
  have hcup_tail : ∀ j : ℕ, (hj : 3 < j) → (hjk : j ≤ k) →
      slope q2 q3 < slope q3 (ch ⟨j, by omega⟩) := by
    intro j hj hjk
    induction j with
    | zero => omega
    | succ n ih =>
      by_cases hn3 : n = 3
      · subst hn3
        exact hch_cup.slope_lt 2 (by omega)
      · have hn_gt : 3 < n := by omega
        have hprev := ih hn_gt (by omega)
        have hstep : slope (ch ⟨n - 1, by omega⟩) (ch ⟨n, by omega⟩) <
            slope (ch ⟨n, by omega⟩) (ch ⟨n + 1, by omega⟩) := by
          have h := hch_cup.slope_lt (n - 1) (by omega)
          have e1 : (⟨n - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨n, by omega⟩ :=
            Fin.ext (by simp; omega)
          have e2 : (⟨n - 1 + 2, by omega⟩ : Fin (k + 1)) = ⟨n + 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rwa [e1, e2] at h
        -- Also `slope q2 q3 < slope (ch (n - 1)) (ch n)` (cup slopes are strictly increasing!):
        have hmono_sl : ∀ a : ℕ, (ha : 2 ≤ a) → (hak : a + 1 ≤ k) →
            slope q2 q3 ≤ slope (ch ⟨a, by omega⟩) (ch ⟨a + 1, by omega⟩) := by
          intro a ha hak
          induction a with
          | zero => omega
          | succ m ihm =>
            by_cases hm2 : m = 1
            · subst hm2; exact le_rfl
            · have hm_ge : 2 ≤ m := by omega
              have h1 := ihm hm_ge (by omega)
              have h2 := hch_cup.slope_lt m (by omega)
              exact h1.trans h2.le
        have hlt_step : slope q2 q3 < slope (ch ⟨n, by omega⟩) (ch ⟨n + 1, by omega⟩) := by
          have h1 := hmono_sl (n - 1) (by omega) (by omega)
          have e1 : (⟨n - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨n, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [e1] at h1
          exact h1.trans_lt hstep
        have d1 : 0 < (ch ⟨n, by omega⟩) 0 - q3 0 :=
          sub_pos.mpr (hch_mono (Fin.mk_lt_mk.mpr (by omega)))
        have d2 : 0 < (ch ⟨n + 1, by omega⟩) 0 - (ch ⟨n, by omega⟩) 0 :=
          sub_pos.mpr (hch_mono (Fin.mk_lt_mk.mpr (by omega)))
        have d3 : 0 < (ch ⟨n + 1, by omega⟩) 0 - q3 0 :=
          sub_pos.mpr (hch_mono (Fin.mk_lt_mk.mpr (by omega)))
        have d23 : 0 < q3 0 - q2 0 := sub_pos.mpr h23
        simp only [slope_eq] at hprev hlt_step ⊢
        rw [div_lt_div_iff₀ d23 d1] at hprev; rw [div_lt_div_iff₀ d23 d2] at hlt_step
        exact (div_lt_div_iff₀ d23 d3).mpr (by nlinarith)
  have hsl_23_3r : slope q2 q3 < slope q3 r := by
    have h := hcup_tail k (by omega) le_rfl
    have heq : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
    rwa [heq, hchlast] at h
  have hr_23 : 0 < orient2 q2 q3 r := (orient2_pos_iff_slope_lt h23 h3r).mpr hsl_23_3r
  have hr_01 : 0 < orient2 q0 q1 r := by
    have d01 : 0 < q1 0 - q0 0 := sub_pos.mpr h01
    have d13 : 0 < q3 0 - q1 0 := sub_pos.mpr (h12.trans h23)
    have d3r : 0 < r 0 - q3 0 := sub_pos.mpr h3r
    have d1r : 0 < r 0 - q1 0 := sub_pos.mpr (h12.trans (h23.trans h3r))
    have hsl1 : slope q0 q1 < slope q1 q3 :=
      (orient2_pos_iff_slope_lt h01 (h12.trans h23)).mp hq3_01
    have hsl2 : slope q0 q1 < slope q3 r := (hs01.trans hs12).trans hsl_23_3r
    simp only [slope_eq] at hsl1 hsl2
    rw [div_lt_div_iff₀ d01 d13] at hsl1; rw [div_lt_div_iff₀ d01 d3r] at hsl2
    exact (orient2_pos_iff_slope_lt h01 (h12.trans (h23.trans h3r))).mpr
      (by simp only [slope_eq]; exact (div_lt_div_iff₀ d01 d1r).mpr (by nlinarith))
  have hmid_or : orient2 q0 c q3 ≠ 0 := by
    have d01 : 0 < q1 0 - q0 0 := sub_pos.mpr h01
    have d0c : 0 < c 0 - q0 0 := sub_pos.mpr (h01.trans hq1_c)
    have hid : (q1 0 - q0 0) * orient2 q0 c q3 = (c 0 - q0 0) * orient2 q0 q1 q3 := by
      rw [orient2_eq] at hc_on01; simp only [orient2_eq]
      linear_combination -(q3 0 - q0 0) * hc_on01
    have hpos : 0 < orient2 q0 c q3 := by nlinarith
    exact hpos.ne'
  let δmid := twoEdgePath q0 c q3
  have hδmid_nc : δmid.IsNoncrossing := isNoncrossing_twoEdgePath hmid_or
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    vStrip (l 0) (r 0) ∩ aboveHalfplane q0 q1 ∩ aboveHalfplane q1 q2 ∩ aboveHalfplane q2 q3
  have hC_conv : Convex ℝ C :=
    (((convex_vStrip _ _).inter (convex_aboveHalfplane _ _)).inter
      (convex_aboveHalfplane _ _)).inter (convex_aboveHalfplane _ _)
  have hC_closed : IsClosed C :=
    (((isClosed_vStrip _ _).inter (isClosed_aboveHalfplane _ _)).inter
      (isClosed_aboveHalfplane _ _)).inter (isClosed_aboveHalfplane _ _)
  let P1 : Finset (EuclideanSpace ℝ (Fin 2)) :=
    P'.filter (fun q ↦ 0 < orient2 q0 q1 q ∧ 0 < orient2 q1 q2 q ∧ 0 < orient2 q2 q3 q)
  have hP'_card : P'.card + 2 = P.card := by
    have hl_er : l ∈ P.erase r := Finset.mem_erase.mpr
      ⟨fun h ↦ (h01.trans (h12.trans (h23.trans h3r))).ne (congrArg (· 0) (hq0_eq.symm ▸ h)), hlP⟩
    have h1 : (P.erase r).card + 1 = P.card := Finset.card_erase_add_one hrP
    have h2 : ((P.erase r).erase l).card + 1 = (P.erase r).card := Finset.card_erase_add_one hl_er
    have hcomm : P' = (P.erase r).erase l := Finset.erase_right_comm
    rw [hcomm]; omega
  have hP1_card_le : P1.card + 3 ≤ P'.card := by
    have hsub : P1 ⊆ P' \ {q1, q2, q3} := by
      intro q hq; obtain ⟨hqP', h1, h2, h3⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_sdiff.mpr ⟨hqP', ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by rw [h, orient2_self_right] at h1; exact lt_irrefl 0 h1,
        fun h ↦ by rw [h, orient2_self_right] at h2; exact lt_irrefl 0 h2,
        fun h ↦ by rw [h, orient2_self_right] at h3; exact lt_irrefl 0 h3⟩
    have htri_sub : ({q1, q2, q3} : Finset _) ⊆ P' := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have h13_ne : q1 ≠ q3 := fun h ↦ (h12.trans h23).ne (congrArg (· 0) h)
    have htri_card : ({q1, q2, q3} : Finset _).card = 3 := by
      simp [Finset.card_insert_of_notMem, h12_ne, h13_ne, h23_ne]
    have hsd : (P' \ {q1, q2, q3}).card + 3 = P'.card := by
      rw [← htri_card]; exact Finset.card_sdiff_add_card_eq_card htri_sub
    have hle := Finset.card_le_card hsub
    omega
  have hq_lr : ∀ q ∈ P', l 0 < q 0 ∧ q 0 < r 0 := fun q hq ↦
    ⟨lt_of_le_of_ne (hlmin q (hP'_sub hq))
      (hdx.ne_x (hP'_sub hq) hlP (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1).symm,
     lt_of_le_of_ne (hrmax q (hP'_sub hq))
      (hdx.ne_x (hP'_sub hq) hrP (Finset.mem_erase.mp hq).1)⟩
  have hP1_int : (P1 : Set _) ⊆ interior C := by
    intro q hq
    obtain ⟨hqP', h1, h2, h3⟩ := Finset.mem_filter.mp hq
    let U := {w : EuclideanSpace ℝ (Fin 2) | l 0 < w 0} ∩ {w | w 0 < r 0} ∩
      {w | lineFunc q0 q1 q0 < lineFunc q0 q1 w} ∩
      {w | lineFunc q1 q2 q1 < lineFunc q1 q2 w} ∩
      {w | lineFunc q2 q3 q2 < lineFunc q2 q3 w}
    have hUo : IsOpen U :=
      ((((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
        (isOpen_lt continuous_const (lineFunc q0 q1).continuous_of_finiteDimensional)).inter
        (isOpen_lt continuous_const (lineFunc q1 q2).continuous_of_finiteDimensional)).inter
        (isOpen_lt continuous_const (lineFunc q2 q3).continuous_of_finiteDimensional)
    refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo,
      ⟨⟨⟨⟨(hq_lr q hqP').1, (hq_lr q hqP').2⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · rcases hw with ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩
      refine ⟨⟨⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
      · rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w4]
      · rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w5]
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at h1; linarith
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at h2; linarith
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at h3; linarith
  have hq3_fr : q3 ∈ frontier C :=
    mem_frontier_of_closed_ge hC_closed (L := lineFunc q2 q3) (c := lineFunc q2 q3 q2)
      ⟨⟨⟨⟨hlmin _ (hchP _), hrmax _ (hchP _)⟩, hq3_01.le⟩, hq3_12.le⟩,
        by rw [mem_aboveHalfplane_iff, orient2_self_right]⟩
      (fun z hz ↦ by
        have h := hz.2; rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      (by have h := orient2_self_right q2 q3; rw [orient2_eq_lineFunc_sub] at h; linarith)
      (exists_lineFunc_pos h23_ne)
  have hr_fr : r ∈ frontier C :=
    mem_frontier_of_closed_le hC_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      (c := r 0)
      ⟨⟨⟨⟨hlmin r hrP, le_rfl⟩, hr_01.le⟩,
        hch_above ⟨1, by omega⟩ r hrP⟩, hr_23.le⟩
      (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.1.1.2) rfl ⟨mkPt 1 0, by simp⟩
  obtain ⟨δ1, hδ1_nc, hδ1_sp, hδ1_s, hδ1_e, hδ1_cl, hδ1_rel⟩ :=
    convex_lemma_general hC_conv P1 hP1_int hq3_fr hr_fr h3r_ne
  have hδ1_sub : δ1.pointSet ⊆ C := hC_closed.closure_eq ▸ hδ1_cl
  have hδ1_ri := relInterior_subset_interior_union_openSegment hδ1_s hδ1_e hδ1_rel
  have hmid_1_inter : δmid.pointSet ∩ δ1.pointSet ⊆ {q3} := by
    rw [pointSet_twoEdgePath]
    intro z ⟨hzmid, hz1⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzr : z ≠ r := fun h ↦ by
      subst h
      rcases hzmid with hs | hs
      · linarith [(x_bounds_of_mem_segment (h01.trans hq1_c).le hs).2]
      · linarith [(x_bounds_of_mem_segment (hc_q2.trans h23).le hs).2]
    have hstrict : 0 < orient2 q0 q1 z ∧ 0 < orient2 q2 q3 z := by
      rcases hδ1_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
          ⟨hz1, hδ1_s.symm ▸ hne, hδ1_e.symm ▸ hzr⟩) with hint | hop
      · exact ⟨interior_aboveHalfplane_pos h01_ne
            (interior_mono (fun w (hw : w ∈ C) ↦ hw.1.1.2) hint),
          interior_aboveHalfplane_pos h23_ne
            (interior_mono (fun w (hw : w ∈ C) ↦ hw.2) hint)⟩
      · exact ⟨orient2_pos_of_mem_openSegment hq3_01.le hr_01 hop,
          orient2_pos_of_mem_openSegment (orient2_self_right q2 q3).ge hr_23 hop⟩
    rcases hzmid with hs | hs
    · linarith [orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) hc_on01 hs, hstrict.1]
    · linarith [orient2_eq_zero_of_mem_segment hc_on23 (orient2_self_right _ _) hs, hstrict.2]
  let δraw := δmid.concat δ1
  have hjoin : δmid.endPt = δ1.startPt := by rw [twoEdgePath_endPt, hδ1_s]
  have hraw_nc : δraw.IsNoncrossing := hδmid_nc.concat hδ1_nc hjoin (by
    rw [twoEdgePath_endPt]; exact hmid_1_inter)
  let m : ℕ := P1.card + 2
  have hm_eq : 2 + (P1.card + 1) = m + 1 := by omega
  let δ : PolygonalPath (m + 1) := δraw.cast hm_eq
  refine ⟨m, δ, by omega, by omega, hraw_nc.cast hm_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PolygonalPath.covers_iff, PolygonalPath.pointSet_cast,
      PolygonalPath.pointSet_concat _ _ hjoin, pointSet_twoEdgePath]
    intro q hqP
    by_cases hql : q = l
    · subst hql; exact Or.inl (Or.inl (hq0_eq ▸ left_mem_segment ℝ _ _))
    · by_cases hqr : q = r
      · subst hqr
        exact Or.inr (by rw [← hδ1_e, PolygonalPath.endPt_eq]; exact δ1.vert_mem_pointSet _)
      · have hqP' : q ∈ P' := Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hql, hqP⟩⟩
        have hge0 := hch_above ⟨0, by omega⟩ q hqP
        have hge1 := hch_above ⟨1, by omega⟩ q hqP
        have hge2 := hch_above ⟨2, by omega⟩ q hqP
        change 0 ≤ orient2 q0 q1 q at hge0
        change 0 ≤ orient2 q1 q2 q at hge1
        change 0 ≤ orient2 q2 q3 q at hge2
        rcases eq_or_lt_of_le hge0 with h0 | hpos0
        · have hb := hch_col ⟨0, by omega⟩ q hqP h0.symm
          change q0 0 ≤ q 0 ∧ q 0 ≤ q1 0 at hb
          have hseg01 : q ∈ segment ℝ q0 q1 := mem_segment_of_orient2_zero hb.1 hb.2 h01 h0.symm
          have hsub : segment ℝ q0 q1 ⊆ segment ℝ q0 c :=
            (convex_segment q0 c).segment_subset (left_mem_segment ℝ _ _)
              (openSegment_subset_segment ℝ _ _ hq1_seg)
          exact Or.inl (Or.inl (hsub hseg01))
        · rcases eq_or_lt_of_le hge1 with h1 | hpos1
          · have hgen_or := inGeneralPosition_iff_orient2_ne_zero.mp hgen
            by_cases hqq1 : q = q1
            · subst hqq1; exact Or.inl (Or.inl (openSegment_subset_segment ℝ _ _ hq1_seg))
            · by_cases hqq2 : q = q2
              · subst hqq2; exact Or.inl (Or.inr (openSegment_subset_segment ℝ _ _ hq2_seg))
              · exact (hgen_or q1 hq1_P' q2 hq2_P' q hqP' h12_ne (Ne.symm hqq1) (Ne.symm hqq2)
                  h1.symm).elim
          · rcases eq_or_lt_of_le hge2 with h2 | hpos2
            · have hgen_or := inGeneralPosition_iff_orient2_ne_zero.mp hgen
              by_cases hqq2 : q = q2
              · subst hqq2; exact Or.inl (Or.inr (openSegment_subset_segment ℝ _ _ hq2_seg))
              · by_cases hqq3 : q = q3
                · subst hqq3; exact Or.inl (Or.inr (right_mem_segment ℝ _ _))
                · exact (hgen_or q2 hq2_P' q3 hq3_P' q hqP' h23_ne (Ne.symm hqq2) (Ne.symm hqq3)
                    h2.symm).elim
            · have hqP1 : q ∈ P1 := Finset.mem_filter.mpr ⟨hqP', hpos0, hpos1, hpos2⟩
              exact Or.inr ((PolygonalPath.covers_iff _ _).mp hδ1_sp.covers (by simp [hqP1]))
  · rw [PolygonalPath.cast_startPt, PolygonalPath.concat_startPt, twoEdgePath_startPt, hq0_eq]
  · rw [PolygonalPath.cast_endPt, PolygonalPath.concat_endPt _ _ hjoin, hδ1_e]
  · rw [PolygonalPath.pointSet_cast, PolygonalPath.pointSet_concat _ _ hjoin, pointSet_twoEdgePath]
    refine Set.union_subset (Set.union_subset
      ((convex_vStrip (l 0) (r 0)).segment_subset
        ⟨by rw [hq0_eq], (h01.trans (h12.trans (h23.trans h3r))).le⟩
        ⟨by rw [← hq0_eq]; exact (h01.trans hq1_c).le, (hc_q2.trans (h23.trans h3r)).le⟩)
      ((convex_vStrip (l 0) (r 0)).segment_subset
        ⟨by rw [← hq0_eq]; exact (h01.trans hq1_c).le, (hc_q2.trans (h23.trans h3r)).le⟩
        ⟨by rw [← hq0_eq]; exact (h01.trans (h12.trans h23)).le, h3r.le⟩))
      (fun z hz ↦ (hδ1_sub hz).1.1.1)
  · intro i hil
    have hinj := ((PolygonalPath.isNoncrossing_iff _).mp (hraw_nc.cast hm_eq)).1
    have hend_eq : δ.verts (Fin.last (m + 1)) = r := by
      rw [← PolygonalPath.endPt_eq, PolygonalPath.cast_endPt,
        PolygonalPath.concat_endPt _ _ hjoin, hδ1_e]
    have hne_r : δ.verts i ≠ r := fun h ↦ hil (hinj (h.trans hend_eq.symm))
    have hmem_range : δ.verts i ∈ Set.range δraw.verts := by
      rw [← PolygonalPath.range_verts_cast hm_eq]; exact ⟨i, rfl⟩
    rw [PolygonalPath.range_verts_concat _ _ hjoin, range_verts_twoEdgePath,
      (PolygonalPath.isSpanning_iff _ _).mp hδ1_sp] at hmem_range
    rcases hmem_range with hmid | h1
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
      rcases hmid with h | h | h
      · exact h ▸ subset_lineInterHull _ hq0_er
      · exact h ▸ hc_hull
      · exact h ▸ subset_lineInterHull _ (hP'_sub_er hq3_P')
    · simp only [Finset.mem_coe, Finset.mem_insert] at h1
      rcases h1 with h | h | h
      · exact h ▸ subset_lineInterHull _ (hP'_sub_er hq3_P')
      · exact (hne_r h).elim
      · exact subset_lineInterHull _ (hP'_sub_er (Finset.mem_filter.mp h).1)
  · intro i hi0 hil
    have hinj := ((PolygonalPath.isNoncrossing_iff _).mp (hraw_nc.cast hm_eq)).1
    have hst_eq : δ.verts 0 = l := by
      rw [← PolygonalPath.startPt_eq, PolygonalPath.cast_startPt, PolygonalPath.concat_startPt,
        twoEdgePath_startPt, hq0_eq]
    have hend_eq : δ.verts (Fin.last (m + 1)) = r := by
      rw [← PolygonalPath.endPt_eq, PolygonalPath.cast_endPt,
        PolygonalPath.concat_endPt _ _ hjoin, hδ1_e]
    have hne_l : δ.verts i ≠ l := fun h ↦ hi0 (hinj (h.trans hst_eq.symm))
    have hne_r : δ.verts i ≠ r := fun h ↦ hil (hinj (h.trans hend_eq.symm))
    have hmem_range : δ.verts i ∈ Set.range δraw.verts := by
      rw [← PolygonalPath.range_verts_cast hm_eq]; exact ⟨i, rfl⟩
    rw [PolygonalPath.range_verts_concat _ _ hjoin, range_verts_twoEdgePath,
      (PolygonalPath.isSpanning_iff _ _).mp hδ1_sp] at hmem_range
    rcases hmem_range with hmid | h1
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
      rcases hmid with h | h | h
      · exact (hne_l (h.trans hq0_eq)).elim
      · exact h ▸ ⟨q1, hq1_P', q2, hq2_P', hq1_c.le, hc_q2.le⟩
      · exact h ▸ ⟨q3, hq3_P', q3, hq3_P', le_rfl, le_rfl⟩
    · simp only [Finset.mem_coe, Finset.mem_insert] at h1
      rcases h1 with h | h | h
      · exact h ▸ ⟨q3, hq3_P', q3, hq3_P', le_rfl, le_rfl⟩
      · exact (hne_r h).elim
      · exact ⟨δ.verts i, (Finset.mem_filter.mp h).1, δ.verts i, (Finset.mem_filter.mp h).1,
          le_rfl, le_rfl⟩
  · have h2 : δ.verts (Fin.last m).castSucc = δ1.verts (Fin.last P1.card).castSucc := by
      have hc0 := (concat_verts_second_penult δmid δ1 hjoin).2
      rw [PolygonalPath.cast_verts]
      have hcast : Fin.cast (by omega : m + 1 + 1 = 2 + (P1.card + 1) + 1)
          (Fin.last m).castSucc = (Fin.last (2 + P1.card)).castSucc :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_last]; omega)
      rw [hcast]; exact hc0
    rw [h2]
    rcases Finset.mem_insert.mp (spanning_second_and_penult hδ1_nc hδ1_sp hδ1_s hδ1_e).2 with
      h | h
    · exact hP'_sub_er (h ▸ hq3_P')
    · exact hP'_sub_er (Finset.mem_filter.mp h).1

end CaseIIHelpers

/-! ### Main General-Position Theorem for Lemma 2 -/

section GPLemma2Main

/-- **General-Position Case of Lemma 2 (`\label{27-lemma}`, `main.tex:196-274`)**:
For any `P` with `23 ≤ P.card`, `DistinctX P`, leftmost `l`, rightmost `r`, and
`InGeneralPosition ((P.erase l).erase r)`, constructs a noncrossing covering path `δ` with
`m + 1 ≤ P.card - 2` edges (`2 ≤ m`) in `vStrip (l 0) (r 0)` from `l` to `r`, with penultimate
vertex in `P.erase r`, interior vertices `x`-sandwiched by `(P.erase l).erase r`, and all
vertices other than `r` in `lineInterHull (P.erase r)`. -/
theorem covering_path_23_gp {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdx : DistinctX P) (hcard : 23 ≤ P.card)
    {l r : EuclideanSpace ℝ (Fin 2)} (hlP : l ∈ P) (hrP : r ∈ P)
    (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0)
    (hgen : InGeneralPosition ((P.erase l).erase r)) :
    ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
      2 ≤ m ∧ m + 1 ≤ P.card - 2 ∧
      δ.IsNoncrossing ∧ δ.Covers P ∧ δ.startPt = l ∧ δ.endPt = r ∧
      δ.pointSet ⊆ vStrip (l 0) (r 0) ∧
      (∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → δ.verts i ∈ lineInterHull (P.erase r)) ∧
      (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
        ∃ q₁ ∈ (P.erase l).erase r, ∃ q₂ ∈ (P.erase l).erase r,
          q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
      δ.verts (Fin.last m).castSucc ∈ P.erase r := by
  classical
  -- Core helper assuming `P'` contains a 5-cup (`reflectY` handles the 5-cap case).
  have hfive_cup : ∀ (P₀ : Finset (EuclideanSpace ℝ (Fin 2)))
      (hdx₀ : DistinctX P₀) (hcard₀ : 23 ≤ P₀.card)
      (l₀ r₀ : EuclideanSpace ℝ (Fin 2)) (hl₀ : l₀ ∈ P₀) (hr₀ : r₀ ∈ P₀)
      (hlmin₀ : ∀ q ∈ P₀, l₀ 0 ≤ q 0) (hrmax₀ : ∀ q ∈ P₀, q 0 ≤ r₀ 0)
      (hgen₀ : InGeneralPosition ((P₀.erase l₀).erase r₀)),
      (∃ p : Fin 5 → EuclideanSpace ℝ (Fin 2),
        Set.range p ⊆ (((P₀.erase l₀).erase r₀ : Finset _) : Set _) ∧ IsCupSeq p) →
      ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
        2 ≤ m ∧ m + 1 ≤ P₀.card - 2 ∧
        δ.IsNoncrossing ∧ δ.Covers P₀ ∧ δ.startPt = l₀ ∧ δ.endPt = r₀ ∧
        δ.pointSet ⊆ vStrip (l₀ 0) (r₀ 0) ∧
        (∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → δ.verts i ∈ lineInterHull (P₀.erase r₀)) ∧
        (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
          ∃ q₁ ∈ (P₀.erase l₀).erase r₀, ∃ q₂ ∈ (P₀.erase l₀).erase r₀,
            q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
        δ.verts (Fin.last m).castSucc ∈ P₀.erase r₀ := by
    intro P₀ hdx₀ hcard₀ l₀ r₀ hl₀ hr₀ hlmin₀ hrmax₀ hgen₀ hcup_ex
    let P₀' := (P₀.erase l₀).erase r₀
    have hP₀'_sub : P₀' ⊆ P₀ := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hP₀'_sub_er : P₀' ⊆ P₀.erase r₀ := fun q hq ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2⟩
    have hl₀_ne_r₀ : l₀ ≠ r₀ := by
      intro h; subst h
      have hcard1 : P₀.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        by_contra hab
        have hax : a 0 = l₀ 0 := le_antisymm (hrmax₀ a ha) (hlmin₀ a ha)
        have hbx : b 0 = l₀ 0 := le_antisymm (hrmax₀ b hb) (hlmin₀ b hb)
        exact hdx₀.ne_x ha hb hab (hax.trans hbx.symm)
      omega
    have hl₀_lt_r₀ : l₀ 0 < r₀ 0 := lt_of_le_of_ne (hlmin₀ r₀ hr₀) (hdx₀.ne_x hl₀ hr₀ hl₀_ne_r₀)
    obtain ⟨p, hpP', hcup, hE1, hE2⟩ := exists_extremal_five_cup hcup_ex
    have hp_mem : ∀ i : Fin 5, p i ∈ P₀' := fun i ↦ Finset.mem_coe.mp (hpP' (Set.mem_range_self i))
    have h01 : (p 0) 0 < (p 1) 0 := hcup.strictMono_x (by decide)
    have h12 : (p 1) 0 < (p 2) 0 := hcup.strictMono_x (by decide)
    have h23 : (p 2) 0 < (p 3) 0 := hcup.strictMono_x (by decide)
    have h34 : (p 3) 0 < (p 4) 0 := hcup.strictMono_x (by decide)
    have hq_lr : ∀ q ∈ P₀', l₀ 0 < q 0 ∧ q 0 < r₀ 0 := fun q hq ↦
      ⟨lt_of_le_of_ne (hlmin₀ q (hP₀'_sub hq))
        (hdx₀.ne_x (hP₀'_sub hq) hl₀ (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1).symm,
       lt_of_le_of_ne (hrmax₀ q (hP₀'_sub hq))
        (hdx₀.ne_x (hP₀'_sub hq) hr₀ (Finset.mem_erase.mp hq).1)⟩
    have hl_p0 : l₀ 0 < (p 0) 0 := (hq_lr _ (hp_mem 0)).1
    have hp4_r : (p 4) 0 < r₀ 0 := (hq_lr _ (hp_mem 4)).2
    -- Wrapper converting inner-cut outputs to our target conclusion.
    have wrap_cut : ∀ (res : ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
        2 ≤ m ∧ m + 1 ≤ P₀.card - 2 ∧ δ.IsNoncrossing ∧ δ.Covers P₀ ∧
        δ.startPt = l₀ ∧ δ.endPt = r₀ ∧ δ.pointSet ⊆ vStrip (l₀ 0) (r₀ 0) ∧
        (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
          δ.verts i ∈ lineInterHull P₀' ∧
          ∃ q₁ ∈ P₀', ∃ q₂ ∈ P₀', q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
        δ.verts ⟨1, by omega⟩ ∈ P₀' ∧ δ.verts (Fin.last m).castSucc ∈ P₀'),
        ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
          2 ≤ m ∧ m + 1 ≤ P₀.card - 2 ∧ δ.IsNoncrossing ∧ δ.Covers P₀ ∧
          δ.startPt = l₀ ∧ δ.endPt = r₀ ∧ δ.pointSet ⊆ vStrip (l₀ 0) (r₀ 0) ∧
          (∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → δ.verts i ∈ lineInterHull (P₀.erase r₀)) ∧
          (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
            ∃ q₁ ∈ P₀', ∃ q₂ ∈ P₀', q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
          δ.verts (Fin.last m).castSucc ∈ P₀.erase r₀ := by
      rintro ⟨m, δ, hm, hlen, hnc, hcov, hs, he, hsub, hint, _, hpen⟩
      refine ⟨m, δ, hm, hlen, hnc, hcov, hs, he, hsub, fun i hil ↦ ?_,
        fun i hi0 hil ↦ (hint i hi0 hil).2, hP₀'_sub_er hpen⟩
      by_cases hi0 : i = 0
      · subst hi0; rw [← PolygonalPath.startPt_eq, hs]
        exact subset_lineInterHull _ (Finset.mem_erase.mpr ⟨hl₀_ne_r₀, hl₀⟩)
      · exact lineInterHull_mono hP₀'_sub_er (hint i hi0 hil).1
    -- `reflectX` + `reverse` setup for mirror symmetry.
    let P₁ := P₀.image reflectX
    have hP₁'eq : ((P₁.erase (reflectX r₀)).erase (reflectX l₀)) = P₀'.image reflectX := by
      ext z; simp only [P₁, P₀', Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hzl, hzr, ⟨w, hw, rfl⟩⟩
        exact ⟨w, ⟨fun h ↦ hzr (congrArg reflectX h), fun h ↦ hzl (congrArg reflectX h), hw⟩, rfl⟩
      · rintro ⟨w, ⟨hwr, hwl, hw⟩, rfl⟩
        exact ⟨fun h ↦ hwl (reflectX.injective h), fun h ↦ hwr (reflectX.injective h), ⟨w, hw, rfl⟩⟩
    have hdx₁ : DistinctX P₁ := by
      rw [distinctX_iff]; intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      simp only [reflectX_apply_zero, ne_eq, neg_inj]
      exact hdx₀.ne_x ha' hb' (fun h ↦ hab (congrArg reflectX h))
    have hlmin₁ : ∀ q ∈ P₁, (reflectX r₀) 0 ≤ q 0 := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
      simp only [reflectX_apply_zero]; linarith [hrmax₀ w hw]
    have hrmax₁ : ∀ q ∈ P₁, q 0 ≤ (reflectX l₀) 0 := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
      simp only [reflectX_apply_zero]; linarith [hlmin₀ w hw]
    let p_rev : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i ↦ reflectX (p i.rev)
    have hp_rev_cup : IsCupSeq p_rev := (isCupSeq_reflectX_rev_iff p).mpr hcup
    have hp_rev_sub : Set.range p_rev ⊆
        (((P₁.erase (reflectX r₀)).erase (reflectX l₀) : Finset _) : Set _) := by
      rw [hP₁'eq]; rintro _ ⟨i, rfl⟩
      exact Finset.mem_image_of_mem _ (hpP' (Set.mem_range_self i.rev))
    have hE1_rev : ∀ q ∈ (P₁.erase (reflectX r₀)).erase (reflectX l₀),
        q 0 < (p_rev 0) 0 → orient2 (p_rev 0) (p_rev 1) q ≤ 0 := by
      intro q hq hqlt
      rw [hP₁'eq] at hq; rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
      have hqgt : (p 4) 0 < q' 0 := by
        have h0 : p_rev 0 = reflectX (p 4) := rfl
        rw [h0] at hqlt; simp only [reflectX_apply_zero] at hqlt; linarith
      have h1 := hE2 q' hq' hqgt
      have hrev0 : p_rev 0 = reflectX (p 4) := rfl
      have hrev1 : p_rev 1 = reflectX (p 3) := rfl
      rw [hrev0, hrev1, orient2_reflectX, orient2_swap_ab]; linarith
    have hE2_rev : ∀ q ∈ (P₁.erase (reflectX r₀)).erase (reflectX l₀),
        (p_rev 4) 0 < q 0 → orient2 (p_rev 3) (p_rev 4) q ≤ 0 := by
      intro q hq hqgt
      rw [hP₁'eq] at hq; rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
      have hqlt : q' 0 < (p 0) 0 := by
        have h4 : p_rev 4 = reflectX (p 0) := rfl
        rw [h4] at hqgt; simp only [reflectX_apply_zero] at hqgt; linarith
      have h1 := hE1 q' hq' hqlt
      have hrev3 : p_rev 3 = reflectX (p 1) := rfl
      have hrev4 : p_rev 4 = reflectX (p 0) := rfl
      rw [hrev3, hrev4, orient2_reflectX, orient2_swap_ab]; linarith
    have wrap_reflectX : (∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
        2 ≤ m ∧ m + 1 ≤ P₁.card - 2 ∧ δ.IsNoncrossing ∧ δ.Covers P₁ ∧
        δ.startPt = reflectX r₀ ∧ δ.endPt = reflectX l₀ ∧
        δ.pointSet ⊆ vStrip ((reflectX r₀) 0) ((reflectX l₀) 0) ∧
        (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
          δ.verts i ∈ lineInterHull ((P₁.erase (reflectX r₀)).erase (reflectX l₀)) ∧
          ∃ q₁ ∈ (P₁.erase (reflectX r₀)).erase (reflectX l₀),
          ∃ q₂ ∈ (P₁.erase (reflectX r₀)).erase (reflectX l₀),
            q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
        δ.verts ⟨1, by omega⟩ ∈ (P₁.erase (reflectX r₀)).erase (reflectX l₀) ∧
        δ.verts (Fin.last m).castSucc ∈ (P₁.erase (reflectX r₀)).erase (reflectX l₀)) →
        ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
          2 ≤ m ∧ m + 1 ≤ P₀.card - 2 ∧ δ.IsNoncrossing ∧ δ.Covers P₀ ∧
          δ.startPt = l₀ ∧ δ.endPt = r₀ ∧ δ.pointSet ⊆ vStrip (l₀ 0) (r₀ 0) ∧
          (∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → δ.verts i ∈ lineInterHull (P₀.erase r₀)) ∧
          (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
            ∃ q₁ ∈ P₀', ∃ q₂ ∈ P₀', q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
          δ.verts (Fin.last m).castSucc ∈ P₀.erase r₀ := by
      rintro ⟨m, δ', hm, hlen', hnc', hcov', hs', he', hsub', hint', hsec', _⟩
      let δ := (δ'.map reflectX).reverse
      have hps : δ.pointSet = reflectX '' δ'.pointSet := by
        rw [PolygonalPath.pointSet_reverse]
        exact PolygonalPath.pointSet_map_affine reflectX.toAffineEquiv.toAffineMap δ'
      have hcard_eq : P₁.card = P₀.card := Finset.card_image_of_injective _ reflectX.injective
      refine ⟨m, δ, hm, hcard_eq ▸ hlen',
        (hnc'.map_affine reflectX.toAffineEquiv.toAffineMap reflectX.injective).reverse,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [PolygonalPath.covers_iff, hps]
        intro q hq
        exact ⟨reflectX q, (PolygonalPath.covers_iff _ _).mp hcov' (Finset.mem_image_of_mem _ hq),
          reflectX_reflectX q⟩
      · simp [δ, he']
      · simp [δ, hs']
      · rw [hps]
        rintro _ ⟨z, hz, rfl⟩
        have hzv := hsub' hz
        simp only [mem_vStrip_iff, reflectX_apply_zero] at hzv ⊢
        exact ⟨by linarith, by linarith⟩
      · intro i hil
        by_cases hi0 : i = 0
        · subst hi0
          rw [← PolygonalPath.startPt_eq, PolygonalPath.reverse_startPt, PolygonalPath.map_endPt,
            he', reflectX_reflectX]
          exact subset_lineInterHull _ (Finset.mem_erase.mpr ⟨hl₀_ne_r₀, hl₀⟩)
        · have hirev0 : i.rev ≠ 0 := fun h ↦ hil (by have := congrArg Fin.rev h; simpa using this)
          have hirevl : i.rev ≠ Fin.last (m + 1) := fun h ↦
            hi0 (by have := congrArg Fin.rev h; simpa using this)
          have hv := (hint' i.rev hirev0 hirevl).1
          rw [hP₁'eq, ← image_reflectX_lineInterHull] at hv
          rcases hv with ⟨w, hw, hweq⟩
          have hveq : δ.verts i = w := by
            rw [PolygonalPath.reverse_verts, PolygonalPath.map_verts, ← hweq, reflectX_reflectX]
          rw [hveq]; exact lineInterHull_mono hP₀'_sub_er hw
      · intro i hi0 hil
        have hirev0 : i.rev ≠ 0 := fun h ↦ hil (by have := congrArg Fin.rev h; simpa using this)
        have hirevl : i.rev ≠ Fin.last (m + 1) := fun h ↦
          hi0 (by have := congrArg Fin.rev h; simpa using this)
        obtain ⟨q₁', hq₁', q₂', hq₂', hle1, hle2⟩ := (hint' i.rev hirev0 hirevl).2
        rw [hP₁'eq] at hq₁' hq₂'
        rcases Finset.mem_image.mp hq₁' with ⟨q₁, hq₁, rfl⟩
        rcases Finset.mem_image.mp hq₂' with ⟨q₂, hq₂, rfl⟩
        refine ⟨q₂, hq₂, q₁, hq₁, ?_, ?_⟩
        · rw [PolygonalPath.reverse_verts, PolygonalPath.map_verts]
          simp only [reflectX_apply_zero] at hle2 ⊢; linarith
        · rw [PolygonalPath.reverse_verts, PolygonalPath.map_verts]
          simp only [reflectX_apply_zero] at hle1 ⊢; linarith
      · have hrev : ((Fin.last m).castSucc : Fin (m + 2)).rev = ⟨1, by omega⟩ :=
          Fin.ext (by simp [Fin.val_rev])
        rw [PolygonalPath.reverse_verts, PolygonalPath.map_verts, hrev]
        rw [hP₁'eq] at hsec'
        rcases Finset.mem_image.mp hsec' with ⟨w, hw, hweq⟩
        rw [← hweq, reflectX_reflectX]; exact hP₀'_sub_er hw
    -- **Case (i)**: `l₀` on or below `ℓ₁₂`, OR `r₀` on or below `ℓ₄₅`.
    by_cases hl_bel : orient2 (p 0) (p 1) l₀ ≤ 0
    · exact wrap_cut (gp_lemma2_five_cup_cut hdx₀ hl₀ hr₀ hlmin₀ hrmax₀ hgen₀ hpP' hcup hE1 hE2
        (Or.inl hl_bel))
    · by_cases hr_bel : orient2 (p 3) (p 4) r₀ ≤ 0
      · have hl_bel_rev : orient2 (p_rev 0) (p_rev 1) (reflectX r₀) ≤ 0 := by
          have hrev0 : p_rev 0 = reflectX (p 4) := rfl
          have hrev1 : p_rev 1 = reflectX (p 3) := rfl
          rw [hrev0, hrev1, orient2_reflectX, orient2_swap_ab]; linarith
        exact wrap_reflectX (gp_lemma2_five_cup_cut hdx₁ (Finset.mem_image_of_mem _ hr₀)
          (Finset.mem_image_of_mem _ hl₀) hlmin₁ hrmax₁
          (hP₁'eq ▸ inGeneralPosition_image_equiv reflectX hgen₀)
          hp_rev_sub hp_rev_cup hE1_rev hE2_rev (Or.inl hl_bel_rev))
      · -- **Case (ii)**: BOTH `l₀` strictly above `ℓ₁₂` AND `r₀` strictly above `ℓ₄₅`.
        push Not at hl_bel hr_bel
        obtain ⟨k, ch, hk1, hch0, hchlast, hchP, hch_mono, hch_cup, hch_above, hch_col, _⟩ :=
          exists_lowerHullChain hdx₀ hl₀ hr₀ hl₀_lt_r₀ hlmin₀ hrmax₀
        -- Prove `p 2` lies strictly below `ℓ(l₀, r₀)`, so `k ≥ 2`.
        have hp2_below_lr : orient2 l₀ r₀ (p 2) < 0 := by
          have hsl_l_p0 : slope l₀ (p 0) < slope (p 0) (p 1) := by
            have hcy : 0 < orient2 l₀ (p 0) (p 1) := by rw [← orient2_cycle]; exact hl_bel
            exact (orient2_pos_iff_slope_lt hl_p0 h01).mp hcy
          have hsl_p4_r : slope (p 3) (p 4) < slope (p 4) r₀ :=
            (orient2_pos_iff_slope_lt h34 hp4_r).mp hr_bel
          have hs01 : slope (p 0) (p 1) < slope (p 1) (p 2) := hcup.slope_lt 0 (by omega)
          have hs12 : slope (p 1) (p 2) < slope (p 2) (p 3) := hcup.slope_lt 1 (by omega)
          have hs23 : slope (p 2) (p 3) < slope (p 3) (p 4) := hcup.slope_lt 2 (by omega)
          have hsl_l_p2 : slope l₀ (p 2) < slope (p 1) (p 2) := by
            have d1 : 0 < (p 0) 0 - l₀ 0 := sub_pos.mpr hl_p0
            have d2 : 0 < (p 1) 0 - (p 0) 0 := sub_pos.mpr h01
            have d3 : 0 < (p 2) 0 - (p 1) 0 := sub_pos.mpr h12
            have d4 : 0 < (p 2) 0 - l₀ 0 := sub_pos.mpr (hl_p0.trans (h01.trans h12))
            have hlt1 : slope l₀ (p 0) < slope (p 1) (p 2) := hsl_l_p0.trans hs01
            simp only [slope_eq] at hlt1 hs01 ⊢
            rw [div_lt_div_iff₀ d1 d3] at hlt1; rw [div_lt_div_iff₀ d2 d3] at hs01
            exact (div_lt_div_iff₀ d4 d3).mpr (by nlinarith)
          have hsl_p2_r : slope (p 2) (p 3) < slope (p 2) r₀ := by
            have d1 : 0 < (p 3) 0 - (p 2) 0 := sub_pos.mpr h23
            have d2 : 0 < (p 4) 0 - (p 3) 0 := sub_pos.mpr h34
            have d3 : 0 < r₀ 0 - (p 4) 0 := sub_pos.mpr hp4_r
            have d4 : 0 < r₀ 0 - (p 2) 0 := sub_pos.mpr (h23.trans (h34.trans hp4_r))
            have hlt2 : slope (p 2) (p 3) < slope (p 4) r₀ := hs23.trans hsl_p4_r
            simp only [slope_eq] at hs23 hlt2 ⊢
            rw [div_lt_div_iff₀ d1 d2] at hs23; rw [div_lt_div_iff₀ d1 d3] at hlt2
            exact (div_lt_div_iff₀ d1 d4).mpr (by nlinarith)
          have hpos := (orient2_pos_iff_slope_lt (hl_p0.trans (h01.trans h12))
            (h23.trans (h34.trans hp4_r))).mpr (hsl_l_p2.trans (hs12.trans hsl_p2_r))
          rw [orient2_swap_bc]; linarith
        have hk2 : 2 ≤ k := by
          by_contra hlt; have hk1' : k = 1 := by omega
          subst hk1'
          have h0 := hch_above 0 (p 2) (hP₀'_sub (hp_mem 2))
          have hc0 : ch (0 : Fin 1).castSucc = l₀ := hch0
          have hc1 : ch (0 : Fin 1).succ = r₀ := hchlast
          rw [hc0, hc1] at h0; linarith
        let l' := ch ⟨1, by omega⟩
        have hl'_gt : l₀ 0 < l' 0 :=
          hch0 ▸ hch_mono (show (0 : Fin (k + 1)) < ⟨1, by omega⟩ from by rw [Fin.lt_def]; simp)
        have hl'_lt : l' 0 < r₀ 0 :=
          hchlast ▸ hch_mono (show (⟨1, by omega⟩ : Fin (k + 1)) < Fin.last k from by
            rw [Fin.lt_def]; simp; omega)
        have hl'_P' : l' ∈ P₀' := Finset.mem_erase.mpr
          ⟨fun h ↦ hl'_lt.ne (congrArg (· 0) h),
           Finset.mem_erase.mpr ⟨fun h ↦ hl'_gt.ne' (congrArg (· 0) h), hchP _⟩⟩
        have hl'_above : ∀ q ∈ P₀, 0 ≤ orient2 l₀ l' q := fun q hq ↦ by
          have h := hch_above ⟨0, by omega⟩ q hq
          have e0 : ch (⟨0, by omega⟩ : Fin k).castSucc = l₀ := hch0
          have e1 : ch (⟨0, by omega⟩ : Fin k).succ = l' := rfl
          rwa [e0, e1] at h
        have hl'_col : ∀ q ∈ P₀, orient2 l₀ l' q = 0 → l₀ 0 ≤ q 0 ∧ q 0 ≤ l' 0 := fun q hq hor ↦ by
          have e0 : ch (⟨0, by omega⟩ : Fin k).castSucc = l₀ := hch0
          have e1 : ch (⟨0, by omega⟩ : Fin k).succ = l' := rfl
          have h := hch_col ⟨0, by omega⟩ q hq (by rwa [e0, e1])
          rwa [e0, e1] at h
        -- Helper: if `0 < orient2 l₀ l' (p 0)`, then `orient2 (p 0) (p 1) l' < 0`.
        have hl'_bel_of_pos : 0 < orient2 l₀ l' (p 0) → orient2 (p 0) (p 1) l' < 0 := by
          intro hp0_pos
          by_contra hge; push Not at hge
          have hne_p0 : l' ≠ p 0 := fun h ↦ by
            rw [h, orient2_self_right] at hp0_pos; exact lt_irrefl 0 hp0_pos
          rcases lt_or_gt_of_ne ((hdx₀.subset hP₀'_sub).ne_x hl'_P' (hp_mem 0) hne_p0) with
            hlt | hgt
          · have hle := hE1 l' hl'_P' hlt
            have h0 : orient2 (p 0) (p 1) l' = 0 := le_antisymm hle hge
            exact (inGeneralPosition_iff_orient2_ne_zero.mp hgen₀) (p 0) (hp_mem 0) (p 1)
              (hp_mem 1) l' hl'_P' (fun h ↦ h01.ne (congrArg (· 0) h)) hne_p0.symm
              (fun h ↦ (hlt.trans h01).ne' (congrArg (· 0) h)) h0
          · have hid : ((p 1) 0 - (p 0) 0) * orient2 l₀ l' (p 0) +
                (l' 0 - (p 0) 0) * orient2 (p 0) (p 1) l₀ +
                ((p 0) 0 - l₀ 0) * orient2 (p 0) (p 1) l' = 0 := by
              simp only [orient2_eq]; ring
            have h1 : 0 < ((p 1) 0 - (p 0) 0) * orient2 l₀ l' (p 0) :=
              mul_pos (sub_pos.mpr h01) hp0_pos
            have h2 : 0 < (l' 0 - (p 0) 0) * orient2 (p 0) (p 1) l₀ :=
              mul_pos (sub_pos.mpr hgt) hl_bel
            have h3 : 0 ≤ ((p 0) 0 - l₀ 0) * orient2 (p 0) (p 1) l' :=
              mul_nonneg (sub_pos.mpr hl_p0).le hge
            linarith
        -- 5-way dispatch!
        rcases eq_or_lt_of_le (hl'_above (p 0) (hP₀'_sub (hp_mem 0))) with hp0_on | hp0_pos
        · by_cases hl'_eq_p0 : l' = p 0
          · -- `ch 1 = p 0`. Now inspect the rightmost lower-hull neighbor `r' = ch (k - 1)`!
            let r' := ch ⟨k - 1, by omega⟩
            have hr'_gt : l₀ 0 < r' 0 :=
              hch0 ▸ hch_mono (show (0 : Fin (k + 1)) < ⟨k - 1, by omega⟩ from by
                rw [Fin.lt_def]; simp; omega)
            have hr'_lt : r' 0 < r₀ 0 :=
              hchlast ▸ hch_mono (show (⟨k - 1, by omega⟩ : Fin (k + 1)) < Fin.last k from by
                rw [Fin.lt_def]; simp; omega)
            have hr'_P' : r' ∈ P₀' := Finset.mem_erase.mpr
              ⟨fun h ↦ hr'_lt.ne (congrArg (· 0) h),
               Finset.mem_erase.mpr ⟨fun h ↦ hr'_gt.ne' (congrArg (· 0) h), hchP _⟩⟩
            have hr'_above : ∀ q ∈ P₀, 0 ≤ orient2 r' r₀ q := fun q hq ↦ by
              have h := hch_above ⟨k - 1, by omega⟩ q hq
              have e0 : ch (⟨k - 1, by omega⟩ : Fin k).castSucc = r' := rfl
              have e1 : ch (⟨k - 1, by omega⟩ : Fin k).succ = r₀ := by
                rw [← hchlast]; congr 1; exact Fin.ext (by simp [Fin.val_last]; omega)
              rwa [e0, e1] at h
            have hr'_col : ∀ q ∈ P₀, orient2 r' r₀ q = 0 → r' 0 ≤ q 0 ∧ q 0 ≤ r₀ 0 :=
              fun q hq hor ↦ by
                have e0 : ch (⟨k - 1, by omega⟩ : Fin k).castSucc = r' := rfl
                have e1 : ch (⟨k - 1, by omega⟩ : Fin k).succ = r₀ := by
                  rw [← hchlast]; congr 1; exact Fin.ext (by simp [Fin.val_last]; omega)
                have h := hch_col ⟨k - 1, by omega⟩ q hq (by rwa [e0, e1])
                rwa [e0, e1] at h
            have hr'_img_P' : reflectX r' ∈ (P₁.erase (reflectX r₀)).erase (reflectX l₀) :=
              hP₁'eq ▸ Finset.mem_image_of_mem _ hr'_P'
            have hr'_img_above : ∀ q ∈ P₁, 0 ≤ orient2 (reflectX r₀) (reflectX r') q := by
              intro q hq; rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
              rw [orient2_reflectX, orient2_swap_ab]; linarith [hr'_above w hw]
            have hr'_img_col : ∀ q ∈ P₁, orient2 (reflectX r₀) (reflectX r') q = 0 →
                (reflectX r₀) 0 ≤ q 0 ∧ q 0 ≤ (reflectX r') 0 := by
              intro q hq hor; rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
              rw [orient2_reflectX, orient2_swap_ab] at hor
              have hb := hr'_col w hw (by linarith)
              simp only [reflectX_apply_zero]; exact ⟨by linarith, by linarith⟩
            rcases eq_or_lt_of_le (hr'_above (p 4) (hP₀'_sub (hp_mem 4))) with hp4_on | hp4_pos
            · by_cases hr'_eq_p4 : r' = p 4
              · -- **Branch 5 (Case (ii.2))**: `ch 1 = p 0` AND `ch (k - 1) = p 4` ⇒ `k ≥ 4`!
                have hk4 : 4 ≤ k := by
                  by_contra hlt
                  have hcases : k = 2 ∨ k = 3 := by omega
                  rcases hcases with rfl | rfl
                  · have heq : p 0 = p 4 := hl'_eq_p0.symm.trans hr'_eq_p4
                    linarith [congrArg (· 0) heq]
                  · have h0 := hch_above ⟨1, by omega⟩ (p 2) (hP₀'_sub (hp_mem 2))
                    have e1 : ch (⟨1, by omega⟩ : Fin 3).castSucc = p 0 := hl'_eq_p0
                    have e2 : ch (⟨1, by omega⟩ : Fin 3).succ = p 4 := hr'_eq_p4
                    rw [e1, e2] at h0
                    -- `p 2` is strictly below `ℓ(p 0, p 4)` since `p` is a 5-cup!
                    have hs01 : slope (p 0) (p 1) < slope (p 1) (p 2) := hcup.slope_lt 0 (by omega)
                    have hs12 : slope (p 1) (p 2) < slope (p 2) (p 3) := hcup.slope_lt 1 (by omega)
                    have hs23 : slope (p 2) (p 3) < slope (p 3) (p 4) := hcup.slope_lt 2 (by omega)
                    have hsl_02 : slope (p 0) (p 2) < slope (p 1) (p 2) := by
                      have d1 : 0 < (p 1) 0 - (p 0) 0 := sub_pos.mpr h01
                      have d2 : 0 < (p 2) 0 - (p 1) 0 := sub_pos.mpr h12
                      have d3 : 0 < (p 2) 0 - (p 0) 0 := sub_pos.mpr (h01.trans h12)
                      simp only [slope_eq] at hs01 ⊢
                      rw [div_lt_div_iff₀ d1 d2] at hs01
                      exact (div_lt_div_iff₀ d3 d2).mpr (by nlinarith)
                    have hsl_24 : slope (p 2) (p 3) < slope (p 2) (p 4) := by
                      have d1 : 0 < (p 3) 0 - (p 2) 0 := sub_pos.mpr h23
                      have d2 : 0 < (p 4) 0 - (p 3) 0 := sub_pos.mpr h34
                      have d3 : 0 < (p 4) 0 - (p 2) 0 := sub_pos.mpr (h23.trans h34)
                      simp only [slope_eq] at hs23 ⊢
                      rw [div_lt_div_iff₀ d1 d2] at hs23
                      exact (div_lt_div_iff₀ d1 d3).mpr (by nlinarith)
                    have hpos := (orient2_pos_iff_slope_lt (h01.trans h12) (h23.trans h34)).mpr
                      (hsl_02.trans (hs12.trans hsl_24))
                    rw [orient2_swap_bc] at hpos; linarith
                exact gp_lemma2_lower_hull_ge4 hdx₀ hl₀ hr₀ hlmin₀ hrmax₀ hgen₀ hk4 hch0 hchlast
                  hchP hch_mono hch_cup hch_above hch_col
              · -- **Branch 4**: `orient2 r' r₀ (p 4) = 0 ∧ r' ≠ p 4` → `reflectX` + Branch 2!
                have hp3_pos_r' : 0 < orient2 r' r₀ (p 3) := by
                  rcases eq_or_lt_of_le (hr'_above (p 3) (hP₀'_sub (hp_mem 3))) with h0 | hpos
                  · exfalso
                    by_cases hr'3 : r' = p 3
                    · rw [hr'3, orient2_swap_bc] at hp4_on
                      have : orient2 (p 3) (p 4) r₀ = 0 := by linarith
                      linarith
                    · have hid : ((p 4) 0 - (p 3) 0) * orient2 r' r₀ (p 4) +
                          ((p 4) 0 - r' 0) * orient2 (p 3) (p 4) r₀ +
                          (r₀ 0 - (p 4) 0) * orient2 (p 3) (p 4) r' = 0 := by
                        simp only [orient2_eq]; ring
                      have hcol_34 : orient2 r' (p 4) (p 3) = 0 := by
                        have hcol_r0 : orient2 r' r₀ (p 4) = 0 := hp4_on.symm
                        have hcol_p3 : orient2 r' r₀ (p 3) = 0 := h0.symm
                        have hr'r : r₀ 0 - r' 0 ≠ 0 := sub_ne_zero.mpr hr'_lt.ne'
                        have hmul : (r₀ 0 - r' 0) * orient2 r' (p 4) (p 3) = 0 := by
                          rw [orient2_eq] at hcol_r0 hcol_p3; simp only [orient2_eq]
                          linear_combination ((p 4) 0 - r' 0) * hcol_p3 -
                            ((p 3) 0 - r' 0) * hcol_r0
                        exact (mul_eq_zero.mp hmul).resolve_left hr'r
                      exact (inGeneralPosition_iff_orient2_ne_zero.mp hgen₀) r' hr'_P' (p 4)
                        (hp_mem 4) (p 3) (hp_mem 3) hr'_eq_p4 hr'3
                        (fun h ↦ h34.ne' (congrArg (· 0) h)) hcol_34
                  · exact hpos
                exact wrap_reflectX (gp_lemma2_collinear_hull_edge hdx₁
                  (Finset.mem_image_of_mem _ hr₀) (Finset.mem_image_of_mem _ hl₀) hlmin₁ hrmax₁
                  hr'_img_P' (hP₁'eq ▸ Finset.mem_image_of_mem _ (hp_mem 4))
                  (hP₁'eq ▸ Finset.mem_image_of_mem _ (hp_mem 3))
                  (fun h ↦ hr'_eq_p4 (reflectX.injective h))
                  (by rw [orient2_reflectX, orient2_swap_ab]; linarith)
                  (by rw [orient2_reflectX, orient2_swap_ab]; linarith)
                  hr'_img_above hr'_img_col)
            · -- **Branch 3**: `0 < orient2 r' r₀ (p 4)` → `reflectX` + Case B!
              have hr'_rev_ab : 0 < orient2 (p_rev 0) (p_rev 1) (reflectX r₀) := by
                have e0 : p_rev 0 = reflectX (p 4) := rfl
                have e1 : p_rev 1 = reflectX (p 3) := rfl
                rw [e0, e1, orient2_reflectX, orient2_swap_ab]; linarith
              have hl'_rev_ab : 0 < orient2 (p_rev 3) (p_rev 4) (reflectX l₀) := by
                have e3 : p_rev 3 = reflectX (p 1) := rfl
                have e4 : p_rev 4 = reflectX (p 0) := rfl
                rw [e3, e4, orient2_reflectX, orient2_swap_ab]; linarith
              have hr'_pos_rev : 0 < orient2 (reflectX r₀) (reflectX r') (p_rev 0) := by
                have e0 : p_rev 0 = reflectX (p 4) := rfl
                rw [e0, orient2_reflectX, orient2_swap_ab]; linarith
              have hr'_bel_rev : orient2 (p_rev 0) (p_rev 1) (reflectX r') < 0 := by
                by_contra hge; push Not at hge
                have hne0 : reflectX r' ≠ p_rev 0 := fun h ↦ by
                  rw [h, orient2_self_right] at hr'_pos_rev; exact lt_irrefl 0 hr'_pos_rev
                have hrev01 : (p_rev 0) 0 < (p_rev 1) 0 := hp_rev_cup.strictMono_x (by decide)
                have hrevl0 : (reflectX r₀) 0 < (p_rev 0) 0 := by
                  have e0 : p_rev 0 = reflectX (p 4) := rfl
                  rw [e0]; simp only [reflectX_apply_zero]; linarith
                rcases lt_or_gt_of_ne ((hdx₁.subset
                    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))).ne_x hr'_img_P'
                    (Finset.mem_coe.mp (hp_rev_sub (Set.mem_range_self 0))) hne0) with hlt | hgt
                · have hle := hE1_rev (reflectX r') hr'_img_P' hlt
                  have h0 : orient2 (p_rev 0) (p_rev 1) (reflectX r') = 0 := le_antisymm hle hge
                  exact (inGeneralPosition_iff_orient2_ne_zero.mp
                    (hP₁'eq ▸ inGeneralPosition_image_equiv reflectX hgen₀))
                    (p_rev 0) (Finset.mem_coe.mp (hp_rev_sub (Set.mem_range_self 0)))
                    (p_rev 1) (Finset.mem_coe.mp (hp_rev_sub (Set.mem_range_self 1)))
                    (reflectX r') hr'_img_P'
                    (fun h ↦ hrev01.ne (congrArg (· 0) h)) hne0.symm
                    (fun h ↦ (hlt.trans hrev01).ne' (congrArg (· 0) h)) h0
                · have hid : ((p_rev 1) 0 - (p_rev 0) 0) *
                      orient2 (reflectX r₀) (reflectX r') (p_rev 0) +
                      ((reflectX r') 0 - (p_rev 0) 0) *
                        orient2 (p_rev 0) (p_rev 1) (reflectX r₀) +
                      ((p_rev 0) 0 - (reflectX r₀) 0) *
                        orient2 (p_rev 0) (p_rev 1) (reflectX r') = 0 := by
                    simp only [orient2_eq]; ring
                  have h1 : 0 < ((p_rev 1) 0 - (p_rev 0) 0) *
                      orient2 (reflectX r₀) (reflectX r') (p_rev 0) :=
                    mul_pos (sub_pos.mpr hrev01) hr'_pos_rev
                  have h2 : 0 < ((reflectX r') 0 - (p_rev 0) 0) *
                      orient2 (p_rev 0) (p_rev 1) (reflectX r₀) :=
                    mul_pos (sub_pos.mpr hgt) hr'_rev_ab
                  have h3 : 0 ≤ ((p_rev 0) 0 - (reflectX r₀) 0) *
                      orient2 (p_rev 0) (p_rev 1) (reflectX r') :=
                    mul_nonneg (sub_pos.mpr hrevl0).le hge
                  linarith
              exact wrap_reflectX (gp_lemma2_five_cup_cut hdx₁ (Finset.mem_image_of_mem _ hr₀)
                (Finset.mem_image_of_mem _ hl₀) hlmin₁ hrmax₁
                (hP₁'eq ▸ inGeneralPosition_image_equiv reflectX hgen₀)
                hp_rev_sub hp_rev_cup hE1_rev hE2_rev
                (Or.inr ⟨hr'_rev_ab, hl'_rev_ab, reflectX r', hr'_img_P', hr'_bel_rev,
                  hr'_pos_rev, hr'_img_above, hr'_img_col⟩))
          · -- **Branch 2**: `orient2 l₀ l' (p 0) = 0 ∧ l' ≠ p 0`!
            have hp1_pos_l' : 0 < orient2 l₀ l' (p 1) := by
              rcases eq_or_lt_of_le (hl'_above (p 1) (hP₀'_sub (hp_mem 1))) with h0 | hpos
              · exfalso
                by_cases hl'1 : l' = p 1
                · rw [hl'1, orient2_swap_bc, ← orient2_cycle] at hp0_on; linarith
                · have hcol_01 : orient2 l' (p 0) (p 1) = 0 := by
                    have hll' : l' 0 - l₀ 0 ≠ 0 := sub_ne_zero.mpr hl'_gt.ne'
                    have hmul : (l' 0 - l₀ 0) * orient2 l' (p 0) (p 1) = 0 := by
                      have hp0' : orient2 l₀ l' (p 0) = 0 := hp0_on.symm
                      have hp1' : orient2 l₀ l' (p 1) = 0 := h0.symm
                      rw [orient2_eq] at hp0' hp1'; simp only [orient2_eq]
                      linear_combination ((p 0) 0 - l' 0) * hp1' - ((p 1) 0 - l' 0) * hp0'
                    exact (mul_eq_zero.mp hmul).resolve_left hll'
                  exact (inGeneralPosition_iff_orient2_ne_zero.mp hgen₀) l' hl'_P' (p 0) (hp_mem 0)
                    (p 1) (hp_mem 1) hl'_eq_p0 hl'1 (fun h ↦ h01.ne (congrArg (· 0) h)) hcol_01
              · exact hpos
            exact wrap_cut (gp_lemma2_collinear_hull_edge hdx₀ hl₀ hr₀ hlmin₀ hrmax₀ hl'_P'
              (hp_mem 0) (hp_mem 1) hl'_eq_p0 hp0_on.symm hp1_pos_l' hl'_above hl'_col)
        · -- **Branch 1**: `0 < orient2 l₀ l' (p 0)` → `gp_lemma2_five_cup_cut` Case B directly!
          exact wrap_cut (gp_lemma2_five_cup_cut hdx₀ hl₀ hr₀ hlmin₀ hrmax₀ hgen₀ hpP' hcup hE1 hE2
            (Or.inr ⟨hl_bel, hr_bel, l', hl'_P', hl'_bel_of_pos hp0_pos, hp0_pos, hl'_above,
              hl'_col⟩))
  -- Apply Erdős–Szekeres to `P' = (P.erase l).erase r` (`|P'| ≥ 21`) to obtain a 5-cup or 5-cap!
  let P' := (P.erase l).erase r
  have hl_ne_r : l ≠ r := by
    intro h; subst h
    have hcard1 : P.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hab
      exact hdx.ne_x ha hb hab ((le_antisymm (hrmax a ha) (hlmin a ha)).trans
        (le_antisymm (hrmax b hb) (hlmin b hb)).symm)
    omega
  have hP'_card : 21 ≤ P'.card := by
    have hl_er : l ∈ P.erase r := Finset.mem_erase.mpr ⟨hl_ne_r, hlP⟩
    have h1 : (P.erase r).card + 1 = P.card := Finset.card_erase_add_one hrP
    have h2 : ((P.erase r).erase l).card + 1 = (P.erase r).card := Finset.card_erase_add_one hl_er
    have hcomm : P' = (P.erase r).erase l := Finset.erase_right_comm
    rw [hcomm]; omega
  have hP'_sub : P' ⊆ P := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  rcases exists_five_cup_or_cap_of_card_ge hgen (hdx.subset hP'_sub) hP'_card with hcup | hcap
  · exact hfive_cup P hdx hcard l r hlP hrP hlmin hrmax hgen hcup
  · -- Reflect vertically via `reflectY`!
    let Py := P.image reflectY
    have hPy_card : 23 ≤ Py.card := by
      rwa [Finset.card_image_of_injective _ reflectY.injective]
    have hPy'eq : ((Py.erase (reflectY l)).erase (reflectY r)) = P'.image reflectY := by
      ext z; simp only [Py, P', Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hzr, hzl, ⟨w, hw, rfl⟩⟩
        exact ⟨w, ⟨fun h ↦ hzr (congrArg reflectY h), fun h ↦ hzl (congrArg reflectY h), hw⟩, rfl⟩
      · rintro ⟨w, ⟨hwr, hwl, hw⟩, rfl⟩
        exact ⟨fun h ↦ hwr (reflectY.injective h), fun h ↦ hwl (reflectY.injective h), ⟨w, hw, rfl⟩⟩
    have hPy_er : Py.erase (reflectY r) = (P.erase r).image reflectY := by
      ext z; simp only [Py, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hzr, ⟨w, hw, rfl⟩⟩
        exact ⟨w, ⟨fun h ↦ hzr (congrArg reflectY h), hw⟩, rfl⟩
      · rintro ⟨w, ⟨hwr, hw⟩, rfl⟩
        exact ⟨fun h ↦ hwr (reflectY.injective h), ⟨w, hw, rfl⟩⟩
    have hdx_y : DistinctX Py := by
      rw [distinctX_iff]; intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      simp only [reflectY_apply_zero]
      exact hdx.ne_x ha' hb' (fun h ↦ hab (congrArg reflectY h))
    have hcup_y : ∃ p : Fin 5 → EuclideanSpace ℝ (Fin 2),
        Set.range p ⊆ (((Py.erase (reflectY l)).erase (reflectY r) : Finset _) : Set _) ∧
        IsCupSeq p := by
      rcases hcap with ⟨p, hpP', hpcap⟩
      refine ⟨fun i ↦ reflectY (p i), ?_, (isCupSeq_reflectY_iff p).mpr hpcap⟩
      rw [hPy'eq]; rintro _ ⟨i, rfl⟩; exact Finset.mem_image_of_mem _ (hpP' (Set.mem_range_self i))
    obtain ⟨m, δ', hm, hlen', hnc', hcov', hs', he', hsub', hhull', hsand', hpen'⟩ :=
      hfive_cup Py hdx_y hPy_card (reflectY l) (reflectY r) (Finset.mem_image_of_mem _ hlP)
        (Finset.mem_image_of_mem _ hrP)
        (fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
          simp only [reflectY_apply_zero]; exact hlmin w hw)
        (fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
          simp only [reflectY_apply_zero]; exact hrmax w hw)
        (hPy'eq ▸ inGeneralPosition_image_equiv reflectY hgen) hcup_y
    let δ := δ'.map reflectY
    have hps : δ.pointSet = reflectY '' δ'.pointSet :=
      PolygonalPath.pointSet_map_affine reflectY.toAffineEquiv.toAffineMap δ'
    have hcard_eq : Py.card = P.card := Finset.card_image_of_injective _ reflectY.injective
    refine ⟨m, δ, hm, hcard_eq ▸ hlen',
      hnc'.map_affine reflectY.toAffineEquiv.toAffineMap reflectY.injective, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · rw [PolygonalPath.covers_iff, hps]
      intro q hq
      exact ⟨reflectY q, (PolygonalPath.covers_iff _ _).mp hcov' (Finset.mem_image_of_mem _ hq),
        reflectY_reflectY q⟩
    · simp [δ, hs']
    · simp [δ, he']
    · rw [hps]
      rintro _ ⟨z, hz, rfl⟩
      have hzv := hsub' hz
      simp only [mem_vStrip_iff, reflectY_apply_zero] at hzv ⊢
      exact hzv
    · intro i hil
      have hv := hhull' i hil
      rw [hPy_er, ← image_reflectY_lineInterHull] at hv
      rcases hv with ⟨w, hw, hweq⟩
      have hveq : δ.verts i = w := by
        rw [PolygonalPath.map_verts, ← hweq, reflectY_reflectY]
      rwa [hveq]
    · intro i hi0 hil
      obtain ⟨q₁', hq₁', q₂', hq₂', h1, h2⟩ := hsand' i hi0 hil
      rw [hPy'eq] at hq₁' hq₂'
      rcases Finset.mem_image.mp hq₁' with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_image.mp hq₂' with ⟨q₂, hq₂, rfl⟩
      refine ⟨q₁, hq₁, q₂, hq₂, ?_, ?_⟩
      · rw [PolygonalPath.map_verts]; simp only [reflectY_apply_zero] at h1 ⊢; exact h1
      · rw [PolygonalPath.map_verts]; simp only [reflectY_apply_zero] at h2 ⊢; exact h2
    · rw [hPy_er] at hpen'
      rcases Finset.mem_image.mp hpen' with ⟨w, hw, hweq⟩
      rw [PolygonalPath.map_verts, ← hweq, reflectY_reflectY]
      exact hw

end GPLemma2Main

end Papers.arxiv_2303_04350
