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

import Papers.arxiv_2303_04350.CoveringPathsGPCutA
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unified 5-Cup Cut Theorem for Lemma 2 (`arXiv:2303.04350`)

Proves `gp_lemma2_five_cup_cut`, covering Case (i) and Case (ii.1) of the general-position
proof of **Lemma 2 (`\label{27-lemma}`, `main.tex:196-274`)**.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Unified 5-Cup Cut Theorem (Case (i) and Case (ii.1) of Lemma 2) -/

section FiveCupCut

/-- Case B (Case (ii.1)) of `gp_lemma2_five_cup_cut`: `l` above `ℓ₁₂`, `r` above `ℓ₄₅`, and
lower-hull neighbor `l' ∈ P'` strictly below `ℓ₁₂` with `0 < orient2 l l' (p 0)`. -/
private lemma gp_lemma2_five_cup_cut_B {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {l r : EuclideanSpace ℝ (Fin 2)}
    (hgen : InGeneralPosition ((P.erase l).erase r))
    {p : Fin 5 → EuclideanSpace ℝ (Fin 2)} {p3' c c' l' : EuclideanSpace ℝ (Fin 2)}
    (hdx' : DistinctX ((P.erase l).erase r))
    (hq_lr : ∀ q ∈ (P.erase l).erase r, l 0 < q 0 ∧ q 0 < r 0)
    (hp_mem : ∀ i : Fin 5, p i ∈ (P.erase l).erase r)
    (h01 : (p 0) 0 < (p 1) 0) (h12 : (p 1) 0 < (p 2) 0)
    (h23 : (p 2) 0 < (p 3) 0) (h34 : (p 3) 0 < (p 4) 0)
    (hl_p0 : l 0 < (p 0) 0) (hp4_r : (p 4) 0 < r 0)
    (hp01_ne : p 0 ≠ p 1) (hp34_ne : p 3 ≠ p 4) (hc'p3_ne : c' ≠ p 3)
    (hc_eq : c = lineInter (p 0) (p 1) (p 3) (p 4))
    (hD_c : cross2 (p 1 - p 0) (p 4 - p 3) ≠ 0) (hD_pos : 0 < cross2 (p 1 - p 0) (p 4 - p 3))
    (hp1_c' : (p 1) 0 < c' 0) (hc'_c : c' 0 < c 0) (hc'_lt_p3 : c' 0 < (p 3) 0)
    (hp1_seg : p 1 ∈ openSegment ℝ (p 0) c') (hp3'_seg : p3' ∈ openSegment ℝ c' (p 3))
    (hc'_on12 : orient2 (p 0) (p 1) c' = 0)
    (hp3'_ab12 : 0 < orient2 (p 0) (p 1) p3') (hp3_ab12 : 0 < orient2 (p 0) (p 1) (p 3))
    (hp4_ab12 : 0 < orient2 (p 0) (p 1) (p 4)) (hp4_ab_c'3 : 0 < orient2 c' (p 3) (p 4))
    (hE1 : ∀ q ∈ (P.erase l).erase r, q 0 < (p 0) 0 → orient2 (p 0) (p 1) q ≤ 0)
    (hE3 : ∀ q ∈ (P.erase l).erase r, 0 < orient2 (p 0) (p 1) q →
      0 < orient2 (p 3) (p 4) q → q ≠ p3' → 0 < orient2 c' (p 3) q)
    (hδmid_nc : (twoEdgePath (p 0) c' (p 3)).IsNoncrossing)
    (hc'_hull : c' ∈ lineInterHull ((P.erase l).erase r))
    (hδmid_x : ∀ z ∈ (twoEdgePath (p 0) c' (p 3)).pointSet, (p 0) 0 ≤ z 0 ∧ z 0 ≤ (p 3) 0)
    (hδmid_ab12 : ∀ z ∈ (twoEdgePath (p 0) c' (p 3)).pointSet, 0 ≤ orient2 (p 0) (p 1) z)
    (hδmid_ab45 : ∀ z ∈ (twoEdgePath (p 0) c' (p 3)).pointSet, 0 ≤ orient2 (p 3) (p 4) z)
    (hδmid_on_12_or_c'3 : ∀ z ∈ (twoEdgePath (p 0) c' (p 3)).pointSet,
      orient2 (p 0) (p 1) z = 0 ∨ orient2 c' (p 3) z = 0)
    (hfive_card : ({p 0, p 1, p3', p 3, p 4} : Finset _).card = 5)
    (hfive_sub : ({p 0, p 1, p3', p 3, p 4} : Finset _) ⊆ (P.erase l).erase r)
    (hP'_card : ((P.erase l).erase r).card + 2 = P.card)
    (hl_ab : 0 < orient2 (p 0) (p 1) l) (hr_ab : 0 < orient2 (p 3) (p 4) r)
    (hr_ab12 : 0 < orient2 (p 0) (p 1) r) (hr_ab_c'3 : 0 < orient2 c' (p 3) r)
    (hl'P' : l' ∈ (P.erase l).erase r) (hl'_bel : orient2 (p 0) (p 1) l' < 0)
    (hp0_ll' : 0 < orient2 l l' (p 0)) (hl'_above : ∀ q ∈ P, 0 ≤ orient2 l l' q)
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
  let δmid := twoEdgePath (p 0) c' (p 3)
  have hl'_lr := hq_lr l' hl'P'
  have hll'_ne : l ≠ l' := fun h ↦ hl'_lr.1.ne (congrArg (· 0) h)
  have hl'_ne_p0 : l' ≠ p 0 := fun h ↦ by
    rw [h, orient2_self_outer] at hl'_bel; exact lt_irrefl 0 hl'_bel
  have hl'_ne_five : l' ∉ ({p 0, p 1, p3', p 3, p 4} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hl'_ne_p0, fun h ↦ by rw [h, orient2_self_right] at hl'_bel; exact lt_irrefl 0 hl'_bel,
      fun h ↦ by linarith [h ▸ hp3'_ab12], fun h ↦ by linarith [h ▸ hp3_ab12],
      fun h ↦ by linarith [h ▸ hp4_ab12]⟩
  have hll'_pos_of_ab12 : ∀ q : EuclideanSpace ℝ (Fin 2),
      (p 0) 0 < q 0 → 0 ≤ orient2 (p 0) (p 1) q → 0 < orient2 l l' q := by
    intro q hqx hq12
    have hid : ((p 1) 0 - (p 0) 0) * orient2 l l' q =
        ((p 1) 0 - (p 0) 0) * orient2 l l' (p 0) +
        (q 0 - (p 0) 0) * (orient2 (p 0) (p 1) l - orient2 (p 0) (p 1) l') +
        (l' 0 - l 0) * orient2 (p 0) (p 1) q := by
      simp only [orient2_eq]; ring
    have d01 : 0 < (p 1) 0 - (p 0) 0 := sub_pos.mpr h01
    have h1 : 0 < ((p 1) 0 - (p 0) 0) * orient2 l l' (p 0) := mul_pos d01 hp0_ll'
    have h2 : 0 < (q 0 - (p 0) 0) * (orient2 (p 0) (p 1) l - orient2 (p 0) (p 1) l') :=
      mul_pos (sub_pos.mpr hqx) (by linarith)
    have h3 : 0 ≤ (l' 0 - l 0) * orient2 (p 0) (p 1) q :=
      mul_nonneg (sub_pos.mpr hl'_lr.1).le hq12
    exact pos_of_mul_pos_right (by linarith : 0 < ((p 1) 0 - (p 0) 0) * orient2 l l' q) d01.le
  have hc'_ll' : 0 < orient2 l l' c' := hll'_pos_of_ab12 c' (h01.trans hp1_c') hc'_on12.ge
  have hp3_ll' : 0 < orient2 l l' (p 3) :=
    hll'_pos_of_ab12 (p 3) (h01.trans (h12.trans h23)) hp3_ab12.le
  have hp4_ll' : 0 < orient2 l l' (p 4) :=
    hll'_pos_of_ab12 (p 4) (h01.trans (h12.trans (h23.trans h34))) hp4_ab12.le
  have hseg_ll'_lt_p0 : ∀ z ∈ segment ℝ l l', 0 < orient2 (p 0) (p 1) z → z 0 < (p 0) 0 := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩ hz12
    have h1 : 0 < a * orient2 (p 0) (p 1) l + b * orient2 (p 0) (p 1) l' := by
      rw [orient2_eq_lineFunc_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hz12
      rw [orient2_eq_lineFunc_sub, orient2_eq_lineFunc_sub]
      linarith [show a * lineFunc (p 0) (p 1) (p 0) + b * lineFunc (p 0) (p 1) (p 0) =
        lineFunc (p 0) (p 1) (p 0) by linear_combination lineFunc (p 0) (p 1) (p 0) * hab]
    have hident : ((p 0) 0 - l 0) * (orient2 (p 0) (p 1) l - orient2 (p 0) (p 1) l') -
        orient2 (p 0) (p 1) l * (l' 0 - l 0) = ((p 1) 0 - (p 0) 0) * orient2 l l' (p 0) := by
      simp only [orient2_eq]; ring
    have hblt : b * (orient2 (p 0) (p 1) l - orient2 (p 0) (p 1) l') < orient2 (p 0) (p 1) l := by
      rw [show a = 1 - b by linarith] at h1; linarith
    have hpos_diff : 0 < orient2 (p 0) (p 1) l - orient2 (p 0) (p 1) l' := by linarith
    have hmul : b * (l' 0 - l 0) * (orient2 (p 0) (p 1) l - orient2 (p 0) (p 1) l') <
        ((p 0) 0 - l 0) * (orient2 (p 0) (p 1) l - orient2 (p 0) (p 1) l') := by
      have hA := mul_lt_mul_of_pos_right hblt (sub_pos.mpr hl'_lr.1)
      have hB : 0 < ((p 1) 0 - (p 0) 0) * orient2 l l' (p 0) := mul_pos (sub_pos.mpr h01) hp0_ll'
      linarith
    have hblt2 : b * (l' 0 - l 0) < (p 0) 0 - l 0 := lt_of_mul_lt_mul_right hmul hpos_diff.le
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show a = 1 - b by linarith]; linarith
  let C1 : Set (EuclideanSpace ℝ (Fin 2)) :=
    vStrip (l 0) (r 0) ∩ belowHalfplane (p 0) (p 1) ∩ aboveHalfplane l l'
  let C3' : Set (EuclideanSpace ℝ (Fin 2)) :=
    vStrip (l 0) (r 0) ∩ aboveHalfplane (p 0) (p 1) ∩ belowHalfplane (p 3) (p 4)
  let C2' : Set (EuclideanSpace ℝ (Fin 2)) :=
    vStrip ((p 0) 0) (r 0) ∩ aboveHalfplane (p 0) (p 1) ∩
      aboveHalfplane (p 3) (p 4) ∩ aboveHalfplane c' (p 3)
  have hC1_conv : Convex ℝ C1 :=
    ((convex_vStrip _ _).inter (convex_belowHalfplane _ _)).inter (convex_aboveHalfplane _ _)
  have hC1_closed : IsClosed C1 :=
    ((isClosed_vStrip _ _).inter (isClosed_belowHalfplane _ _)).inter
      (isClosed_aboveHalfplane _ _)
  have hC3'_conv : Convex ℝ C3' :=
    ((convex_vStrip _ _).inter (convex_aboveHalfplane _ _)).inter (convex_belowHalfplane _ _)
  have hC3'_closed : IsClosed C3' :=
    ((isClosed_vStrip _ _).inter (isClosed_aboveHalfplane _ _)).inter
      (isClosed_belowHalfplane _ _)
  have hC2'_conv : Convex ℝ C2' :=
    (((convex_vStrip _ _).inter (convex_aboveHalfplane _ _)).inter
      (convex_aboveHalfplane _ _)).inter (convex_aboveHalfplane _ _)
  have hC2'_closed : IsClosed C2' :=
    (((isClosed_vStrip _ _).inter (isClosed_aboveHalfplane _ _)).inter
      (isClosed_aboveHalfplane _ _)).inter (isClosed_aboveHalfplane _ _)
  let P_rem := P' \ insert l' {p 0, p 1, p3', p 3, p 4}
  let P1 := P_rem.filter (fun q ↦ orient2 (p 0) (p 1) q < 0 ∧ 0 < orient2 l l' q)
  let P3 := P_rem.filter (fun q ↦ 0 < orient2 (p 0) (p 1) q ∧ orient2 (p 3) (p 4) q < 0)
  let P2 := P_rem.filter (fun q ↦ 0 < orient2 (p 0) (p 1) q ∧ 0 < orient2 (p 3) (p 4) q)
  have hdisj12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun q h1 h2 ↦
    by linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1]
  have hdisj13 : Disjoint P1 P3 := Finset.disjoint_left.mpr fun q h1 h3 ↦
    by linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h3).2.1]
  have hdisj23 : Disjoint P2 P3 := Finset.disjoint_left.mpr fun q h2 h3 ↦
    by linarith [(Finset.mem_filter.mp h2).2.2, (Finset.mem_filter.mp h3).2.2]
  have hsix_card : (insert l' {p 0, p 1, p3', p 3, p 4} : Finset _).card = 6 := by
    rw [Finset.card_insert_of_notMem hl'_ne_five, hfive_card]
  have hP_ge8 : 8 ≤ P.card := by
    have hcard_p' : P'.card + 2 = P.card := hP'_card
    have := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hl'P', hfive_sub⟩); omega
  have hcard_le : P1.card + P2.card + P3.card ≤ P.card - 8 := by
    have hcard_p' : P'.card + 2 = P.card := hP'_card
    have h1 : (P1 ∪ P2 ∪ P3).card = P1.card + P2.card + P3.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12]
    have hsub : P1 ∪ P2 ∪ P3 ⊆ P_rem := by
      intro q hq; simp only [P1, P2, P3, Finset.mem_union, Finset.mem_filter] at hq
      rcases hq with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
    have h2 : P_rem.card + 6 = P'.card := by
      rw [← hsix_card]
      exact Finset.card_sdiff_add_card_eq_card (Finset.insert_subset_iff.mpr ⟨hl'P', hfive_sub⟩)
    have hle := Finset.card_le_card hsub
    omega
  have hP1_int : (P1 : Set _) ⊆ interior C1 := by
    intro q hq
    obtain ⟨hqrem, hq12, hq_ll'⟩ := Finset.mem_filter.mp hq
    have hqP' : q ∈ P' := (Finset.mem_sdiff.mp hqrem).1
    let U := {w : EuclideanSpace ℝ (Fin 2) | l 0 < w 0} ∩ {w | w 0 < r 0} ∩
      {w | lineFunc (p 0) (p 1) w < lineFunc (p 0) (p 1) (p 0)} ∩
      {w | lineFunc l l' l < lineFunc l l' w}
    have hUo : IsOpen U :=
      (((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
        (isOpen_lt (lineFunc (p 0) (p 1)).continuous_of_finiteDimensional continuous_const)).inter
        (isOpen_lt continuous_const (lineFunc l l').continuous_of_finiteDimensional)
    refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo,
      ⟨⟨⟨(hq_lr q hqP').1, (hq_lr q hqP').2⟩, ?_⟩, ?_⟩⟩
    · rcases hw with ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩
      refine ⟨⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩, ?_⟩
      · rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
      · rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w4]
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hq12; linarith
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hq_ll'; linarith
  have hP3_int : (P3 : Set _) ⊆ interior C3' := by
    intro q hq
    obtain ⟨hqrem, hq12, hq45⟩ := Finset.mem_filter.mp hq
    have hqP' : q ∈ P' := (Finset.mem_sdiff.mp hqrem).1
    let U := {w : EuclideanSpace ℝ (Fin 2) | l 0 < w 0} ∩ {w | w 0 < r 0} ∩
      {w | lineFunc (p 0) (p 1) (p 0) < lineFunc (p 0) (p 1) w} ∩
      {w | lineFunc (p 3) (p 4) w < lineFunc (p 3) (p 4) (p 3)}
    have hUo : IsOpen U :=
      (((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
        (isOpen_lt continuous_const (lineFunc (p 0) (p 1)).continuous_of_finiteDimensional)).inter
        (isOpen_lt (lineFunc (p 3) (p 4)).continuous_of_finiteDimensional continuous_const)
    refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo,
      ⟨⟨⟨(hq_lr q hqP').1, (hq_lr q hqP').2⟩, ?_⟩, ?_⟩⟩
    · rcases hw with ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩
      refine ⟨⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩, ?_⟩
      · rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
      · rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w4]
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hq12; linarith
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hq45; linarith
  have hP2_int : (P2 : Set _) ⊆ interior C2' := by
    intro q hq
    obtain ⟨hqrem, hq12, hq45⟩ := Finset.mem_filter.mp hq
    have hqP' : q ∈ P' := (Finset.mem_sdiff.mp hqrem).1
    have hqnot := (Finset.mem_sdiff.mp hqrem).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot
    have hqp0 : (p 0) 0 < q 0 := by
      rcases lt_or_gt_of_ne (hdx'.ne_x hqP' (hp_mem 0) hqnot.2.1) with hlt | hgt
      · exfalso; linarith [hE1 q hqP' hlt]
      · exact hgt
    exact open_mem_C2_of_strict (r 0) hqp0 (hq_lr q hqP').2 hq12 hq45
      (hE3 q hqP' hq12 hq45 hqnot.2.2.2.1)
  have hl'_fr_C1 : l' ∈ frontier C1 :=
    mem_frontier_of_closed_ge hC1_closed (L := lineFunc l l') (c := lineFunc l l' l)
      ⟨⟨⟨hl'_lr.1.le, hl'_lr.2.le⟩, hl'_bel.le⟩,
        by rw [mem_aboveHalfplane_iff, orient2_self_right]⟩
      (fun z hz ↦ by
        have h := hz.2; rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      (by have h := orient2_self_right l l'; rw [orient2_eq_lineFunc_sub] at h; linarith)
      (exists_lineFunc_pos hll'_ne)
  have hp0_fr_C1 : p 0 ∈ frontier C1 :=
    mem_frontier_of_closed_le hC1_closed (L := lineFunc (p 0) (p 1))
      (c := lineFunc (p 0) (p 1) (p 0))
      ⟨⟨⟨hl_p0.le, (h01.trans (h12.trans (h23.trans (h34.trans hp4_r)))).le⟩,
        by rw [mem_belowHalfplane_iff, orient2_self_outer]⟩, hp0_ll'.le⟩
      (fun z hz ↦ by
        have h := hz.1.2; rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      rfl (exists_lineFunc_pos hp01_ne)
  have hp3_fr_C3' : p 3 ∈ frontier C3' :=
    mem_frontier_of_closed_le hC3'_closed (L := lineFunc (p 3) (p 4))
      (c := lineFunc (p 3) (p 4) (p 3))
      ⟨⟨⟨(hl_p0.trans (h01.trans (h12.trans h23))).le, (h34.trans hp4_r).le⟩, hp3_ab12.le⟩,
        by rw [mem_belowHalfplane_iff, orient2_self_outer]⟩
      (fun z hz ↦ by
        have h := hz.2; rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      rfl (exists_lineFunc_pos hp34_ne)
  have hp4_fr_C3' : p 4 ∈ frontier C3' :=
    mem_frontier_of_closed_le hC3'_closed (L := lineFunc (p 3) (p 4))
      (c := lineFunc (p 3) (p 4) (p 3))
      ⟨⟨⟨(hl_p0.trans (h01.trans (h12.trans (h23.trans h34)))).le, hp4_r.le⟩, hp4_ab12.le⟩,
        by rw [mem_belowHalfplane_iff, orient2_self_right]⟩
      (fun z hz ↦ by
        have h := hz.2; rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      (by have h := orient2_self_right (p 3) (p 4); rw [orient2_eq_lineFunc_sub] at h; linarith)
      (exists_lineFunc_pos hp34_ne)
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
        hr_ab12.le⟩, hr_ab.le⟩, hr_ab_c'3.le⟩
      (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.1.1.2) rfl ⟨mkPt 1 0, by simp⟩
  obtain ⟨δ1, hδ1_nc, hδ1_sp, hδ1_s, hδ1_e, hδ1_cl, hδ1_rel⟩ :=
    convex_lemma_general hC1_conv P1 hP1_int hl'_fr_C1 hp0_fr_C1 hl'_ne_p0
  obtain ⟨δ3, hδ3_nc, hδ3_sp, hδ3_s, hδ3_e, hδ3_cl, hδ3_rel⟩ :=
    convex_lemma_general hC3'_conv P3 hP3_int hp3_fr_C3' hp4_fr_C3' hp34_ne
  obtain ⟨δ2, hδ2_nc, hδ2_sp, hδ2_s, hδ2_e, hδ2_cl, hδ2_rel⟩ :=
    convex_lemma_general hC2'_conv P2 hP2_int hp4_fr_C2' hr_fr_C2'
      (fun h ↦ hp4_r.ne (congrArg (· 0) h))
  have hδ1_sub : δ1.pointSet ⊆ C1 := hC1_closed.closure_eq ▸ hδ1_cl
  have hδ3_sub : δ3.pointSet ⊆ C3' := hC3'_closed.closure_eq ▸ hδ3_cl
  have hδ2_sub : δ2.pointSet ⊆ C2' := hC2'_closed.closure_eq ▸ hδ2_cl
  have hδ1_ri := relInterior_subset_interior_union_openSegment hδ1_s hδ1_e hδ1_rel
  have hδ3_ri := relInterior_subset_interior_union_openSegment hδ3_s hδ3_e hδ3_rel
  have hδ2_ri := relInterior_subset_interior_union_openSegment hδ2_s hδ2_e hδ2_rel
  have hδ1_ri_strict : ∀ z ∈ δ1.relInterior,
      0 < orient2 l l' z ∧ orient2 (p 0) (p 1) z < 0 := by
    intro z hz
    rcases hδ1_ri hz with hint | hop
    · exact ⟨interior_aboveHalfplane_pos hll'_ne
          (interior_mono (fun w (hw : w ∈ C1) ↦ hw.2) hint),
        interior_belowHalfplane_neg hp01_ne
          (interior_mono (fun w (hw : w ∈ C1) ↦ hw.1.2) hint)⟩
    · exact ⟨orient2_pos_of_mem_openSegment (orient2_self_right l l').ge hp0_ll' hop,
        orient2_neg_of_mem_openSegment (orient2_self_outer (p 0) (p 1)).le hl'_bel
          (openSegment_symm ℝ l' (p 0) ▸ hop)⟩
  let δ0 := PolygonalPath.edgePath l l'
  have hδ0_nc : δ0.IsNoncrossing := PolygonalPath.isNoncrossing_edgePath_iff.mpr hll'_ne
  have h01_inter : δ0.pointSet ∩ δ1.pointSet ⊆ {l'} := by
    rw [PolygonalPath.pointSet_edgePath]
    intro z ⟨hz0, hz1⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hz_ll' : orient2 l l' z = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hz0
    have hzp0 : z ≠ p 0 := fun h ↦ by linarith [h ▸ hz_ll']
    linarith [(hδ1_ri_strict z ((PolygonalPath.mem_relInterior_iff _ _).mpr
      ⟨hz1, hδ1_s.symm ▸ hne, hδ1_e.symm ▸ hzp0⟩)).1]
  let δ01 := δ0.concat δ1
  have h01_join : δ0.endPt = δ1.startPt := by rw [PolygonalPath.edgePath_endPt, hδ1_s]
  have hδ01_nc : δ01.IsNoncrossing :=
    hδ0_nc.concat hδ1_nc h01_join (by rw [PolygonalPath.edgePath_endPt]; exact h01_inter)
  have h01_mid_inter : δ01.pointSet ∩ δmid.pointSet ⊆ {p 0} := by
    rw [PolygonalPath.pointSet_concat _ _ h01_join, PolygonalPath.pointSet_edgePath]
    intro z ⟨hz01, hzmid⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    rcases hz01 with hz0 | hz1
    · have hz_ll' : orient2 l l' z = 0 :=
        orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hz0
      rw [pointSet_twoEdgePath] at hzmid
      have hseg_pos : ∀ {x y : EuclideanSpace ℝ (Fin 2)},
          0 < orient2 l l' x → 0 < orient2 l l' y → z ∈ segment ℝ x y → 0 < orient2 l l' z := by
        rintro x y hx hy ⟨a, b, ha, hb, hab, rfl⟩
        rw [orient2_eq_lineFunc_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rw [orient2_eq_lineFunc_sub] at hx hy
        have hcomb : a * lineFunc l l' x + b * lineFunc l l' y - lineFunc l l' l =
            a * (lineFunc l l' x - lineFunc l l' l) + b * (lineFunc l l' y - lineFunc l l' l) := by
          linear_combination lineFunc l l' l * hab
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · linarith [mul_pos ha' hx, mul_nonneg hb hy.le]
      have hz_pos : 0 < orient2 l l' z :=
        hzmid.elim (hseg_pos hp0_ll' hc'_ll') (hseg_pos hc'_ll' hp3_ll')
      linarith
    · have hzl' : z ≠ l' := fun h ↦ by linarith [h ▸ hδmid_ab12 z hzmid]
      linarith [(hδ1_ri_strict z ((PolygonalPath.mem_relInterior_iff _ _).mpr
        ⟨hz1, hδ1_s.symm ▸ hzl', hδ1_e.symm ▸ hne⟩)).2, hδmid_ab12 z hzmid]
  let δ01m := δ01.concat δmid
  have h01m_join : δ01.endPt = δmid.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h01_join, hδ1_e, twoEdgePath_startPt]
  have hδ01m_nc : δ01m.IsNoncrossing :=
    hδ01_nc.concat hδmid_nc h01m_join (by
      rw [PolygonalPath.concat_endPt _ _ h01_join, hδ1_e]; exact h01_mid_inter)
  have h01m_3_inter : δ01m.pointSet ∩ δ3.pointSet ⊆ {p 3} := by
    rw [PolygonalPath.pointSet_concat _ _ h01m_join, PolygonalPath.pointSet_concat _ _ h01_join,
      PolygonalPath.pointSet_edgePath]
    intro z ⟨hz01m, hz3⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzp4 : z ≠ p 4 := fun h ↦ by
      subst z
      rcases hz01m with (hz0 | hz1) | hzmid
      · linarith [orient2_eq_zero_of_mem_segment (orient2_self_outer _ _)
          (orient2_self_right _ _) hz0, hp4_ll']
      · linarith [mem_belowHalfplane_iff.mp (hδ1_sub hz1).1.2, hp4_ab12]
      · linarith [(hδmid_x _ hzmid).2]
    have hz3_ri := hδ3_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
      ⟨hz3, hδ3_s.symm ▸ hne, hδ3_e.symm ▸ hzp4⟩)
    have hz3_ab12 : 0 < orient2 (p 0) (p 1) z := by
      rcases hz3_ri with hint | hop
      · exact interior_aboveHalfplane_pos hp01_ne
          (interior_mono (fun w (hw : w ∈ C3') ↦ hw.1.2) hint)
      · exact orient2_pos_of_mem_openSegment hp3_ab12.le hp4_ab12 hop
    rcases hz01m with (hz0 | hz1) | hzmid
    · have hz_lt_c : z 0 < c 0 :=
        (hseg_ll'_lt_p0 z hz0 hz3_ab12).trans (h01.trans (hp1_c'.trans hc'_c))
      have hc12 : orient2 (p 0) (p 1) c = 0 := hc_eq ▸ orient2_lineInter_left _ _ _ _
      have hc45 : orient2 (p 3) (p 4) c = 0 := hc_eq ▸ orient2_lineInter_right hD_c
      have hid : ((p 1) 0 - (p 0) 0) * (orient2 (p 3) (p 4) z - orient2 (p 3) (p 4) c) =
          ((p 4) 0 - (p 3) 0) * (orient2 (p 0) (p 1) z - orient2 (p 0) (p 1) c) +
          (c 0 - z 0) * cross2 (p 1 - p 0) (p 4 - p 3) := by
        simp only [orient2_eq, cross2_eq, PiLp.sub_apply]; ring
      rw [hc12, hc45, sub_zero, sub_zero] at hid
      have hz_ab45 : 0 < orient2 (p 3) (p 4) z :=
        pos_of_mul_pos_right
          (hid.symm ▸ add_pos (mul_pos (sub_pos.mpr h34) hz3_ab12)
            (mul_pos (sub_pos.mpr hz_lt_c) hD_pos))
          (sub_pos.mpr h01).le
      linarith [mem_belowHalfplane_iff.mp (hδ3_sub hz3).2]
    · linarith [mem_belowHalfplane_iff.mp (hδ1_sub hz1).1.2, hz3_ab12]
    · rcases hz3_ri with hint | hop
      · linarith [interior_belowHalfplane_neg hp34_ne
          (interior_mono (fun w (hw : w ∈ C3') ↦ hw.2) hint), hδmid_ab45 z hzmid]
      · linarith [(x_lt_of_mem_openSegment h34 hop).1, (hδmid_x z hzmid).2]
  let δ01m3 := δ01m.concat δ3
  have h01m3_join : δ01m.endPt = δ3.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h01m_join, twoEdgePath_endPt, hδ3_s]
  have hδ01m3_nc : δ01m3.IsNoncrossing :=
    hδ01m_nc.concat hδ3_nc h01m3_join (by
      rw [PolygonalPath.concat_endPt _ _ h01m_join, twoEdgePath_endPt]; exact h01m_3_inter)
  have h01m3_2_inter : δ01m3.pointSet ∩ δ2.pointSet ⊆ {p 4} := by
    rw [PolygonalPath.pointSet_concat _ _ h01m3_join,
      PolygonalPath.pointSet_concat _ _ h01m_join,
      PolygonalPath.pointSet_concat _ _ h01_join, PolygonalPath.pointSet_edgePath]
    intro z ⟨hzL, hz2⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzr : z ≠ r := fun h ↦ by
      subst z
      rcases hzL with ((hz0 | hz1) | hzmid) | hz3
      · linarith [(x_bounds_of_mem_segment hl'_lr.1.le hz0).2, hl'_lr.2]
      · linarith [mem_belowHalfplane_iff.mp (hδ1_sub hz1).1.2, hr_ab12]
      · linarith [(hδmid_x _ hzmid).2]
      · linarith [mem_belowHalfplane_iff.mp (hδ3_sub hz3).2, hr_ab]
    have hz2_ri := hδ2_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
      ⟨hz2, hδ2_s.symm ▸ hne, hδ2_e.symm ▸ hzr⟩)
    have hstrict : (p 0) 0 < z 0 ∧ 0 < orient2 (p 0) (p 1) z ∧
        0 < orient2 (p 3) (p 4) z ∧ 0 < orient2 c' (p 3) z := by
      rcases hz2_ri with hint | hop
      · exact ⟨(interior_vStrip_bounds
            (interior_mono (fun w (hw : w ∈ C2') ↦ hw.1.1.1) hint)).1,
          interior_aboveHalfplane_pos hp01_ne
            (interior_mono (fun w (hw : w ∈ C2') ↦ hw.1.1.2) hint),
          interior_aboveHalfplane_pos hp34_ne
            (interior_mono (fun w (hw : w ∈ C2') ↦ hw.1.2) hint),
          interior_aboveHalfplane_pos hc'p3_ne
            (interior_mono (fun w (hw : w ∈ C2') ↦ hw.2) hint)⟩
      · exact ⟨(h01.trans (h12.trans (h23.trans h34))).trans
            (x_lt_of_mem_openSegment hp4_r hop).1,
          orient2_pos_of_mem_openSegment hp4_ab12.le hr_ab12 hop,
          orient2_pos_of_mem_openSegment (orient2_self_right (p 3) (p 4)).ge hr_ab hop,
          orient2_pos_of_mem_openSegment hp4_ab_c'3.le hr_ab_c'3 hop⟩
    rcases hzL with ((hz0 | hz1) | hzmid) | hz3
    · linarith [hseg_ll'_lt_p0 z hz0 hstrict.2.1, hstrict.1]
    · linarith [mem_belowHalfplane_iff.mp (hδ1_sub hz1).1.2, hstrict.2.1]
    · rcases hδmid_on_12_or_c'3 z hzmid with h0 | h0
      · linarith [hstrict.2.1]
      · linarith [hstrict.2.2.2]
    · linarith [mem_belowHalfplane_iff.mp (hδ3_sub hz3).2, hstrict.2.2.1]
  let δraw := δ01m3.concat δ2
  have hraw_join : δ01m3.endPt = δ2.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h01m3_join, hδ3_e, hδ2_s]
  have hraw_nc : δraw.IsNoncrossing :=
    hδ01m3_nc.concat hδ2_nc hraw_join (by
      rw [PolygonalPath.concat_endPt _ _ h01m3_join, hδ3_e]; exact h01m3_2_inter)
  let m : ℕ := P1.card + P2.card + P3.card + 5
  have hm_eq : 1 + (P1.card + 1) + 2 + (P3.card + 1) + (P2.card + 1) = m + 1 := by omega
  let δ : PolygonalPath (m + 1) := δraw.cast hm_eq
  have hstart_δ : δ.startPt = l := by
    rw [PolygonalPath.cast_startPt, PolygonalPath.concat_startPt, PolygonalPath.concat_startPt,
      PolygonalPath.concat_startPt, PolygonalPath.concat_startPt, PolygonalPath.edgePath_startPt]
  have hend_δ : δ.endPt = r := by
    rw [PolygonalPath.cast_endPt, PolygonalPath.concat_endPt _ _ hraw_join, hδ2_e]
  refine ⟨m, δ, by omega, by omega, hraw_nc.cast hm_eq, ?_, hstart_δ, hend_δ, ?_, ?_, ?_, ?_⟩
  · rw [PolygonalPath.covers_iff, PolygonalPath.pointSet_cast,
      PolygonalPath.pointSet_concat _ _ hraw_join,
      PolygonalPath.pointSet_concat _ _ h01m3_join,
      PolygonalPath.pointSet_concat _ _ h01m_join,
      PolygonalPath.pointSet_concat _ _ h01_join, PolygonalPath.pointSet_edgePath]
    intro q hqP
    by_cases hql : q = l
    · subst q; exact Or.inl (Or.inl (Or.inl (Or.inl (left_mem_segment ℝ _ _))))
    · by_cases hqr : q = r
      · subst q; exact Or.inr (by
          rw [← hδ2_e, PolygonalPath.endPt_eq]; exact δ2.vert_mem_pointSet (Fin.last _))
      · have hqP' : q ∈ P' := Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hql, hqP⟩⟩
        by_cases h6 : q ∈ insert l' ({p 0, p 1, p3', p 3, p 4} : Finset _)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h6
          rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inl (Or.inl (right_mem_segment ℝ _ _))))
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
        · have hqrem : q ∈ P_rem := Finset.mem_sdiff.mpr ⟨hqP', h6⟩
          have hqnot : q ∉ insert l' ({p 0, p 1, p3', p 3, p 4} : Finset _) := h6
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot
          have hgen_or := inGeneralPosition_iff_orient2_ne_zero.mp hgen
          have h12_ne : orient2 (p 0) (p 1) q ≠ 0 :=
            hgen_or (p 0) (hp_mem 0) (p 1) (hp_mem 1) q hqP' hp01_ne (Ne.symm hqnot.2.1)
              (Ne.symm hqnot.2.2.1)
          have h45_ne : orient2 (p 3) (p 4) q ≠ 0 :=
            hgen_or (p 3) (hp_mem 3) (p 4) (hp_mem 4) q hqP' hp34_ne
              (Ne.symm hqnot.2.2.2.2.1) (Ne.symm hqnot.2.2.2.2.2)
          rcases lt_or_gt_of_ne h12_ne with h12' | h12'
          · rcases eq_or_lt_of_le (hl'_above q hqP) with h0 | hpos
            · have hb := hl'_col q hqP h0.symm
              exact Or.inl (Or.inl (Or.inl (Or.inl
                (mem_segment_of_orient2_zero hb.1 hb.2 hl'_lr.1 h0.symm))))
            · have hq1 : q ∈ P1 := Finset.mem_filter.mpr ⟨hqrem, h12', hpos⟩
              exact Or.inl (Or.inl (Or.inl (Or.inr
                ((PolygonalPath.covers_iff _ _).mp hδ1_sp.covers (by simp [hq1])))))
          · rcases lt_or_gt_of_ne h45_ne with h45' | h45'
            · have hq3 : q ∈ P3 := Finset.mem_filter.mpr ⟨hqrem, h12', h45'⟩
              exact Or.inl (Or.inr
                ((PolygonalPath.covers_iff _ _).mp hδ3_sp.covers (by simp [hq3])))
            · have hq2 : q ∈ P2 := Finset.mem_filter.mpr ⟨hqrem, h12', h45'⟩
              exact Or.inr ((PolygonalPath.covers_iff _ _).mp hδ2_sp.covers (by simp [hq2]))
  · rw [PolygonalPath.pointSet_cast, PolygonalPath.pointSet_concat _ _ hraw_join,
      PolygonalPath.pointSet_concat _ _ h01m3_join,
      PolygonalPath.pointSet_concat _ _ h01m_join,
      PolygonalPath.pointSet_concat _ _ h01_join, PolygonalPath.pointSet_edgePath]
    refine Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset
      ((convex_vStrip (l 0) (r 0)).segment_subset
        ⟨le_rfl, (hl_p0.trans (h01.trans (h12.trans (h23.trans (h34.trans hp4_r))))).le⟩
        ⟨hl'_lr.1.le, hl'_lr.2.le⟩)
      (fun z hz ↦ (hδ1_sub hz).1.1))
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
    rw [PolygonalPath.range_verts_concat _ _ hraw_join,
      PolygonalPath.range_verts_concat _ _ h01m3_join,
      PolygonalPath.range_verts_concat _ _ h01m_join,
      PolygonalPath.range_verts_concat _ _ h01_join, PolygonalPath.range_verts_edgePath,
      (PolygonalPath.isSpanning_iff _ _).mp hδ1_sp, range_verts_twoEdgePath,
      (PolygonalPath.isSpanning_iff _ _).mp hδ3_sp,
      (PolygonalPath.isSpanning_iff _ _).mp hδ2_sp] at hmem_range
    have hmem_P'_or_c' : δ.verts i ∈ P' ∨ δ.verts i = c' := by
      rcases hmem_range with (((h0 | h1) | hmid) | h3) | h2
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
        rcases h0 with h | h
        · exact (hne_l h).elim
        · exact Or.inl (h ▸ hl'P')
      · simp only [Finset.mem_coe, Finset.mem_insert] at h1
        rcases h1 with h | h | h
        · exact Or.inl (h ▸ hl'P')
        · exact Or.inl (h ▸ hp_mem 0)
        · exact Or.inl ((Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
        rcases hmid with h | h | h
        · exact Or.inl (h ▸ hp_mem 0)
        · exact Or.inr h
        · exact Or.inl (h ▸ hp_mem 3)
      · simp only [Finset.mem_coe, Finset.mem_insert] at h3
        rcases h3 with h | h | h
        · exact Or.inl (h ▸ hp_mem 3)
        · exact Or.inl (h ▸ hp_mem 4)
        · exact Or.inl ((Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1)
      · simp only [Finset.mem_coe, Finset.mem_insert] at h2
        rcases h2 with h | h | h
        · exact Or.inl (h ▸ hp_mem 4)
        · exact (hne_r h).elim
        · exact Or.inl ((Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1)
    rcases hmem_P'_or_c' with hq | hc'v
    · exact ⟨subset_lineInterHull P' hq, δ.verts i, hq, δ.verts i, hq, le_rfl, le_rfl⟩
    · rw [hc'v]
      exact ⟨hc'_hull, p 1, hp_mem 1, p 3, hp_mem 3, hp1_c'.le, hc'_lt_p3.le⟩
  · have h1 : δ.verts ⟨1, by omega⟩ = l' := by
      rw [PolygonalPath.cast_verts hm_eq]
      rw [PolygonalPath.concat_verts_le δ01m3 δ2 _ (by simp; omega)]
      rw [PolygonalPath.concat_verts_le δ01m δ3 _ (by simp)]
      rw [PolygonalPath.concat_verts_le δ01 δmid _ (by simp)]
      rw [PolygonalPath.concat_verts_le δ0 δ1 _ (by simp)]
      exact (PolygonalPath.endPt_eq δ0).symm.trans (PolygonalPath.edgePath_endPt l l')
    rw [h1]; exact hl'P'
  · have h2 : δ.verts (Fin.last m).castSucc = δ2.verts (Fin.last P2.card).castSucc := by
      rw [PolygonalPath.cast_verts hm_eq]
      rw [PolygonalPath.concat_verts_ge δ01m3 δ2 hraw_join _ (by simp)]
      congr 1; exact Fin.ext (by simp)
    rw [h2]
    rcases Finset.mem_insert.mp (spanning_second_and_penult hδ2_nc hδ2_sp hδ2_s hδ2_e).2 with
      h | h
    · exact h ▸ hp_mem 4
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1

/-- **Case (i) and Case (ii.1) unified core** for a 5-cup `p₀..p₄` with `E₁, E₂` empty of `P'`,
assuming either `l` lies on or below `ℓ(p₀, p₁)` OR `l` lies strictly above `ℓ(p₀, p₁)`, `r` lies
strictly above `ℓ(p₃, p₄)`, and `l' ∈ P'` is a lower-hull neighbor of `l` strictly below `ℓ(p₀, p₁)`
with `0 < orient2 l l' (p 0)`. Returns a noncrossing covering path with `m + 1 ≤ P.card - 2` edges
(`2 ≤ m`) whose interior vertices lie in `lineInterHull P'` and are `x`-sandwiched by `P'`. -/
theorem gp_lemma2_five_cup_cut {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdx : DistinctX P) {l r : EuclideanSpace ℝ (Fin 2)} (hlP : l ∈ P) (hrP : r ∈ P)
    (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0)
    (hgen : InGeneralPosition ((P.erase l).erase r))
    {p : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hpP' : Set.range p ⊆ (((P.erase l).erase r : Finset _) : Set _))
    (hcup : IsCupSeq p)
    (hE1 : ∀ q ∈ (P.erase l).erase r, q 0 < (p 0) 0 → orient2 (p 0) (p 1) q ≤ 0)
    (hE2 : ∀ q ∈ (P.erase l).erase r, (p 4) 0 < q 0 → orient2 (p 3) (p 4) q ≤ 0)
    (hl_or : orient2 (p 0) (p 1) l ≤ 0 ∨
      (0 < orient2 (p 0) (p 1) l ∧ 0 < orient2 (p 3) (p 4) r ∧
        ∃ l' ∈ (P.erase l).erase r, orient2 (p 0) (p 1) l' < 0 ∧
          0 < orient2 l l' (p 0) ∧
          (∀ q ∈ P, 0 ≤ orient2 l l' q) ∧
          (∀ q ∈ P, orient2 l l' q = 0 → l 0 ≤ q 0 ∧ q 0 ≤ l' 0))) :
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
  have hp_mem : ∀ i : Fin 5, p i ∈ P' := fun i ↦ Finset.mem_coe.mp (hpP' (Set.mem_range_self i))
  have hdx' : DistinctX P' := hdx.subset hP'_sub
  have hq_lr : ∀ q ∈ P', l 0 < q 0 ∧ q 0 < r 0 := by
    intro q hq
    have hqP : q ∈ P := hP'_sub hq
    have hql : q ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    have hqr : q ≠ r := (Finset.mem_erase.mp hq).1
    exact ⟨lt_of_le_of_ne (hlmin q hqP) (hdx.ne_x hqP hlP hql).symm,
      lt_of_le_of_ne (hrmax q hqP) (hdx.ne_x hqP hrP hqr)⟩
  have h01 : (p 0) 0 < (p 1) 0 := hcup.strictMono_x (by decide : (0 : Fin 5) < 1)
  have h12 : (p 1) 0 < (p 2) 0 := hcup.strictMono_x (by decide : (1 : Fin 5) < 2)
  have h23 : (p 2) 0 < (p 3) 0 := hcup.strictMono_x (by decide : (2 : Fin 5) < 3)
  have h34 : (p 3) 0 < (p 4) 0 := hcup.strictMono_x (by decide : (3 : Fin 5) < 4)
  have hl_p0 : l 0 < (p 0) 0 := (hq_lr _ (hp_mem 0)).1
  have hp4_r : (p 4) 0 < r 0 := (hq_lr _ (hp_mem 4)).2
  have hp01_ne : p 0 ≠ p 1 := fun h ↦ h01.ne (congrArg (· 0) h)
  have hp34_ne : p 3 ≠ p 4 := fun h ↦ h34.ne (congrArg (· 0) h)
  obtain ⟨hp3_ab12, hp4_ab12, hp0_ab45, hsl_01_13, _⟩ := five_cup_orient2_bounds hcup
  obtain ⟨p3', c, c', hp3'P', hc_eq, hc'_eq, hD_c, hD_c', hp1_c', hc'_c, hc_p3,
    hp1_p3', hp3'_p3, hp1_seg, hp3'_seg, hp3'_ab12, hp3'_ab45, hE3⟩ :=
    exists_empty_wedge_p3 hgen hdx' hpP' hcup
  have hc'_lt_p3 : c' 0 < (p 3) 0 := hc'_c.trans hc_p3
  have hc'p3_ne : c' ≠ p 3 := fun h ↦ hc'_lt_p3.ne (congrArg (· 0) h)
  have hc'_on12 : orient2 (p 0) (p 1) c' = 0 := hc'_eq ▸ orient2_lineInter_left _ _ _ _
  have hc'_on3 : orient2 (p 3) p3' c' = 0 := hc'_eq ▸ orient2_lineInter_right hD_c'
  have hsl_c'3 : slope c' (p 3) = slope p3' (p 3) := by
    have h1 : 0 < (p 3) 0 - c' 0 := sub_pos.mpr hc'_lt_p3
    have h2 : 0 < (p 3) 0 - p3' 0 := sub_pos.mpr hp3'_p3
    rw [orient2_eq] at hc'_on3
    simp only [slope_eq]; rw [div_eq_div_iff h1.ne' h2.ne']; linarith
  have hsl_c'3_lt_34 : slope c' (p 3) < slope (p 3) (p 4) := by
    have hcy : 0 < orient2 p3' (p 3) (p 4) := by rw [← orient2_cycle]; exact hp3'_ab45
    exact hsl_c'3.symm ▸ (orient2_pos_iff_slope_lt hp3'_p3 h34).mp hcy
  have hc'_ab45 : 0 < orient2 (p 3) (p 4) c' := by
    rw [orient2_cycle]
    exact (orient2_pos_iff_slope_lt hc'_lt_p3 h34).mpr hsl_c'3_lt_34
  have hp4_ab_c'3 : 0 < orient2 c' (p 3) (p 4) :=
    (orient2_pos_iff_slope_lt hc'_lt_p3 h34).mpr hsl_c'3_lt_34
  have hD_pos : 0 < cross2 (p 1 - p 0) (p 4 - p 3) := by
    rw [cross2_sub_eq_mul_slope_sub h01.ne h34.ne]
    exact mul_pos (mul_pos (sub_pos.mpr h01) (sub_pos.mpr h34))
      (sub_pos.mpr ((hcup.slope_lt 0 (by omega)).trans
        ((hcup.slope_lt 1 (by omega)).trans (hcup.slope_lt 2 (by omega)))))
  have hmid_or : orient2 (p 0) c' (p 3) ≠ 0 := by
    have h01_pos : 0 < (p 1) 0 - (p 0) 0 := sub_pos.mpr h01
    have h0c'_pos : 0 < c' 0 - (p 0) 0 := sub_pos.mpr (h01.trans hp1_c')
    have hid : ((p 1) 0 - (p 0) 0) * orient2 (p 0) c' (p 3) =
        (c' 0 - (p 0) 0) * orient2 (p 0) (p 1) (p 3) := by
      rw [orient2_eq] at hc'_on12; simp only [orient2_eq]
      linear_combination -((p 3) 0 - (p 0) 0) * hc'_on12
    exact (pos_of_mul_pos_right (hid ▸ mul_pos h0c'_pos hp3_ab12) h01_pos.le).ne'
  let δmid : PolygonalPath 2 := twoEdgePath (p 0) c' (p 3)
  have hδmid_nc : δmid.IsNoncrossing := isNoncrossing_twoEdgePath hmid_or
  have hc'_hull : c' ∈ lineInterHull P' :=
    hc'_eq ▸ lineInter_mem_lineInterHull (hp_mem 0) (hp_mem 1) (hp_mem 3) hp3'P' hD_c'
  have hδmid_x : ∀ z ∈ δmid.pointSet, (p 0) 0 ≤ z 0 ∧ z 0 ≤ (p 3) 0 := by
    intro z hz; rw [pointSet_twoEdgePath] at hz
    rcases hz with hs | hs
    · have hb := x_bounds_of_mem_segment (h01.trans hp1_c').le hs
      exact ⟨hb.1, hb.2.trans hc'_lt_p3.le⟩
    · have hb := x_bounds_of_mem_segment hc'_lt_p3.le hs
      exact ⟨(h01.trans hp1_c').le.trans hb.1, hb.2⟩
  have hδmid_ab12 : ∀ z ∈ δmid.pointSet, 0 ≤ orient2 (p 0) (p 1) z := by
    intro z hz; rw [pointSet_twoEdgePath] at hz
    rcases hz with hs | hs
    · exact (convex_aboveHalfplane _ _).segment_subset
        (by rw [mem_aboveHalfplane_iff, orient2_self_outer])
        (by rw [mem_aboveHalfplane_iff, hc'_on12]) hs
    · exact (convex_aboveHalfplane _ _).segment_subset
        (by rw [mem_aboveHalfplane_iff, hc'_on12]) hp3_ab12.le hs
  have hδmid_ab45 : ∀ z ∈ δmid.pointSet, 0 ≤ orient2 (p 3) (p 4) z := by
    intro z hz; rw [pointSet_twoEdgePath] at hz
    rcases hz with hs | hs
    · exact (convex_aboveHalfplane _ _).segment_subset hp0_ab45.le hc'_ab45.le hs
    · exact (convex_aboveHalfplane _ _).segment_subset hc'_ab45.le
        (by rw [mem_aboveHalfplane_iff, orient2_self_outer]) hs
  have hδmid_on_12_or_c'3 : ∀ z ∈ δmid.pointSet,
      orient2 (p 0) (p 1) z = 0 ∨ orient2 c' (p 3) z = 0 := by
    intro z hz; rw [pointSet_twoEdgePath] at hz
    rcases hz with hs | hs
    · exact Or.inl (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) hc'_on12 hs)
    · exact Or.inr (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _)
        (orient2_self_right _ _) hs)
  have hfive_card : ({p 0, p 1, p3', p 3, p 4} : Finset _).card = 5 := by
    have h03' : p 0 ≠ p3' := fun h ↦ (h01.trans hp1_p3').ne (congrArg (· 0) h)
    have h03 : p 0 ≠ p 3 := fun h ↦ (h01.trans (h12.trans h23)).ne (congrArg (· 0) h)
    have h04 : p 0 ≠ p 4 := fun h ↦ (h01.trans (h12.trans (h23.trans h34))).ne (congrArg (· 0) h)
    have h13' : p 1 ≠ p3' := fun h ↦ hp1_p3'.ne (congrArg (· 0) h)
    have h13 : p 1 ≠ p 3 := fun h ↦ (h12.trans h23).ne (congrArg (· 0) h)
    have h14 : p 1 ≠ p 4 := fun h ↦ (h12.trans (h23.trans h34)).ne (congrArg (· 0) h)
    have h3'3 : p3' ≠ p 3 := fun h ↦ hp3'_p3.ne (congrArg (· 0) h)
    have h3'4 : p3' ≠ p 4 := fun h ↦ (hp3'_p3.trans h34).ne (congrArg (· 0) h)
    simp [Finset.card_insert_of_notMem, hp01_ne, h03', h03, h04, h13', h13, h14, h3'3, h3'4,
      hp34_ne]
  have hfive_sub : ({p 0, p 1, p3', p 3, p 4} : Finset _) ⊆ P' := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hp_mem 0
    · exact hp_mem 1
    · exact hp3'P'
    · exact hp_mem 3
    · exact hp_mem 4
  have hP'_card : P'.card + 2 = P.card := by
    have hl_er : l ∈ P.erase r := Finset.mem_erase.mpr
      ⟨fun h ↦ by linarith [h.symm ▸ hl_p0], hlP⟩
    have h1 : (P.erase r).card + 1 = P.card := Finset.card_erase_add_one hrP
    have h2 : ((P.erase r).erase l).card + 1 = (P.erase r).card := Finset.card_erase_add_one hl_er
    have hcomm : P' = (P.erase r).erase l := Finset.erase_right_comm
    have hcard_eq : P'.card = ((P.erase r).erase l).card := congrArg Finset.card hcomm
    omega
  have hP_ge7 : 7 ≤ P.card := by
    have := Finset.card_le_card hfive_sub; omega
  have hr_above_helpers : 0 < orient2 (p 3) (p 4) r →
      0 < orient2 (p 0) (p 1) r ∧ 0 < orient2 c' (p 3) r := by
    intro hr_ab
    have hsl_r : slope (p 3) (p 4) < slope (p 3) r := by
      have h2 : 0 < (p 4) 0 - (p 3) 0 := sub_pos.mpr h34
      have h3 : 0 < r 0 - (p 3) 0 := sub_pos.mpr (h34.trans hp4_r)
      rw [orient2_eq] at hr_ab; simp only [slope_eq]; rw [div_lt_div_iff₀ h2 h3]; linarith
    have hsl_01_3r : slope (p 0) (p 1) < slope (p 3) r :=
      ((hcup.slope_lt 0 (by omega)).trans ((hcup.slope_lt 1 (by omega)).trans
        (hcup.slope_lt 2 (by omega)))).trans hsl_r
    have hsl_01_1r : slope (p 0) (p 1) < slope (p 1) r := by
      have d01 : 0 < (p 1) 0 - (p 0) 0 := sub_pos.mpr h01
      have d13 : 0 < (p 3) 0 - (p 1) 0 := sub_pos.mpr (h12.trans h23)
      have d3r : 0 < r 0 - (p 3) 0 := sub_pos.mpr (h34.trans hp4_r)
      have d1r : 0 < r 0 - (p 1) 0 := sub_pos.mpr (h12.trans (h23.trans (h34.trans hp4_r)))
      simp only [slope_eq] at hsl_01_13 hsl_01_3r ⊢
      rw [div_lt_div_iff₀ d01 d13] at hsl_01_13; rw [div_lt_div_iff₀ d01 d3r] at hsl_01_3r
      exact (div_lt_div_iff₀ d01 d1r).mpr (by nlinarith)
    exact ⟨(orient2_pos_iff_slope_lt h01 (h12.trans (h23.trans (h34.trans hp4_r)))).mpr hsl_01_1r,
      (orient2_pos_iff_slope_lt hc'_lt_p3 (h34.trans hp4_r)).mpr (hsl_c'3_lt_34.trans hsl_r)⟩
  rcases hl_or with hl_bel | ⟨hl_ab, hr_ab, l', hl'P', hl'_bel, hp0_ll', hl'_above, hl'_col⟩
  · have hc_notP : c ∉ P := by
      intro hcP
      have hcl : c ≠ l := fun h ↦ by linarith [congrArg (· 0) h]
      have hcr : c ≠ r := fun h ↦ by linarith [congrArg (· 0) h]
      have hcP' : c ∈ P' := Finset.mem_erase.mpr ⟨hcr, Finset.mem_erase.mpr ⟨hcl, hcP⟩⟩
      exact (inGeneralPosition_iff_orient2_ne_zero.mp hgen) (p 0) (hp_mem 0) (p 1) (hp_mem 1) c hcP'
        hp01_ne (fun h ↦ (by linarith : (p 0) 0 < c 0).ne (congrArg (· 0) h))
        (fun h ↦ (by linarith : (p 1) 0 < c 0).ne (congrArg (· 0) h))
        (hc_eq ▸ orient2_lineInter_left _ _ _ _)
    obtain ⟨u, hu12, hu45, huP, hu_l, hu_p0, _, _, hu_p3, hu_p4, hu_r⟩ :=
      exists_good_split_slope hc_notP
        (hl_p0.trans (h01.trans (hp1_c'.trans hc'_c)))
        (h01.trans (hp1_c'.trans hc'_c))
        (hp1_c'.trans hc'_c) hc'_c hc_p3
        (hc_p3.trans h34) (hc_p3.trans (h34.trans hp4_r))
    let Fu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 2)).toLinearMap +
        u • (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
    have hFu_sub : ∀ z : EuclideanSpace ℝ (Fin 2),
        Fu z - Fu c = (z 0 - c 0) + u * (z 1 - c 1) := fun z ↦ by simp [Fu]; ring
    have hFu_dir : ∃ d : EuclideanSpace ℝ (Fin 2), 0 < Fu d := ⟨mkPt 1 0, by simp [Fu]⟩
    have hFu_id : ∀ z : EuclideanSpace ℝ (Fin 2),
        cross2 (p 1 - p 0) (p 4 - p 3) * (Fu z - Fu c) =
          ((p 4) 0 - (p 3) 0) * (1 + u * slope (p 3) (p 4)) * orient2 (p 0) (p 1) z -
          ((p 1) 0 - (p 0) 0) * (1 + u * slope (p 0) (p 1)) * orient2 (p 3) (p 4) z := by
      intro z
      have hc12 : orient2 (p 0) (p 1) c = 0 := hc_eq ▸ orient2_lineInter_left _ _ _ _
      have hc45 : orient2 (p 3) (p 4) c = 0 := hc_eq ▸ orient2_lineInter_right hD_c
      have d01 : 0 < (p 1) 0 - (p 0) 0 := sub_pos.mpr h01
      have d34 : 0 < (p 4) 0 - (p 3) 0 := sub_pos.mpr h34
      rw [hFu_sub]
      have hcalc : cross2 (p 1 - p 0) (p 4 - p 3) * ((z 0 - c 0) + u * (z 1 - c 1)) =
          ((p 4) 0 - (p 3) 0) * (1 + u * slope (p 3) (p 4)) *
            (orient2 (p 0) (p 1) z - orient2 (p 0) (p 1) c) -
          ((p 1) 0 - (p 0) 0) * (1 + u * slope (p 0) (p 1)) *
            (orient2 (p 3) (p 4) z - orient2 (p 3) (p 4) c) := by
        simp only [cross2_eq, orient2_eq, slope_eq, PiLp.sub_apply]
        field_simp [d01.ne', d34.ne']; ring
      rwa [hc12, hc45, sub_zero, sub_zero] at hcalc
    have hFu_wedge_left : ∀ z, orient2 (p 0) (p 1) z < 0 → 0 ≤ orient2 (p 3) (p 4) z →
        Fu z < Fu c := fun z h12' h45' ↦ by
      have hid := hFu_id z
      have t1 : ((p 4) 0 - (p 3) 0) * (1 + u * slope (p 3) (p 4)) * orient2 (p 0) (p 1) z < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr h34) hu45) h12'
      have t2 : 0 ≤ ((p 1) 0 - (p 0) 0) * (1 + u * slope (p 0) (p 1)) * orient2 (p 3) (p 4) z :=
        mul_nonneg (mul_pos (sub_pos.mpr h01) hu12).le h45'
      exact sub_neg.mp (neg_of_mul_neg_right (by linarith :
        cross2 (p 1 - p 0) (p 4 - p 3) * (Fu z - Fu c) < 0) hD_pos.le)
    have hFu_wedge_right : ∀ z, 0 ≤ orient2 (p 0) (p 1) z → orient2 (p 3) (p 4) z < 0 →
        Fu c < Fu z := fun z h12' h45' ↦ by
      have hid := hFu_id z
      have t1 : 0 ≤ ((p 4) 0 - (p 3) 0) * (1 + u * slope (p 3) (p 4)) * orient2 (p 0) (p 1) z :=
        mul_nonneg (mul_pos (sub_pos.mpr h34) hu45).le h12'
      have t2 : ((p 1) 0 - (p 0) 0) * (1 + u * slope (p 0) (p 1)) * orient2 (p 3) (p 4) z < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr h01) hu12) h45'
      exact sub_pos.mp (pos_of_mul_pos_right (by linarith :
        0 < cross2 (p 1 - p 0) (p 4 - p 3) * (Fu z - Fu c)) hD_pos.le)
    let C1 : Set (EuclideanSpace ℝ (Fin 2)) :=
      vStrip (l 0) (r 0) ∩ belowHalfplane (p 0) (p 1) ∩ {z | Fu z ≤ Fu c}
    let C3 : Set (EuclideanSpace ℝ (Fin 2)) :=
      vStrip (l 0) (r 0) ∩ belowHalfplane (p 3) (p 4) ∩ {z | Fu c ≤ Fu z}
    have hC1_conv : Convex ℝ C1 :=
      ((convex_vStrip _ _).inter (convex_belowHalfplane _ _)).inter
        (convex_halfSpace_le Fu.isLinear (Fu c))
    have hC1_closed : IsClosed C1 :=
      ((isClosed_vStrip _ _).inter (isClosed_belowHalfplane _ _)).inter
        (isClosed_Iic.preimage Fu.continuous_of_finiteDimensional)
    have hC3_closed : IsClosed C3 :=
      ((isClosed_vStrip _ _).inter (isClosed_belowHalfplane _ _)).inter
        (isClosed_Ici.preimage Fu.continuous_of_finiteDimensional)
    have hl_fr_C1 : l ∈ frontier C1 :=
      mem_frontier_of_closed_ge hC1_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
        (c := l 0)
        ⟨⟨⟨le_rfl, (hl_p0.trans (h01.trans (h12.trans (h23.trans (h34.trans hp4_r))))).le⟩,
          hl_bel⟩, Set.mem_ofPred_eq.mpr (by linarith [hFu_sub l])⟩
        (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.1.1) rfl ⟨mkPt 1 0, by simp⟩
    have hp0_fr_C1 : p 0 ∈ frontier C1 :=
      mem_frontier_of_closed_le hC1_closed (L := lineFunc (p 0) (p 1))
        (c := lineFunc (p 0) (p 1) (p 0))
        ⟨⟨⟨hlmin _ (hP'_sub (hp_mem 0)), hrmax _ (hP'_sub (hp_mem 0))⟩,
          by rw [mem_belowHalfplane_iff, orient2_self_outer]⟩,
          Set.mem_ofPred_eq.mpr (by linarith [hFu_sub (p 0)])⟩
        (fun z hz ↦ by
          have h := hz.1.2; rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub] at h
          exact Set.mem_ofPred_eq.mpr (by linarith))
        rfl (exists_lineFunc_pos hp01_ne)
    have hp4_fr_C3 : p 4 ∈ frontier C3 :=
      mem_frontier_of_closed_le hC3_closed (L := lineFunc (p 3) (p 4))
        (c := lineFunc (p 3) (p 4) (p 3))
        ⟨⟨⟨hlmin _ (hP'_sub (hp_mem 4)), hrmax _ (hP'_sub (hp_mem 4))⟩,
          by rw [mem_belowHalfplane_iff, orient2_self_right]⟩,
          Set.mem_ofPred_eq.mpr (by linarith [hFu_sub (p 4)])⟩
        (fun z hz ↦ by
          have h := hz.1.2; rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub] at h
          exact Set.mem_ofPred_eq.mpr (by linarith))
        (by have h := orient2_self_right (p 3) (p 4); rw [orient2_eq_lineFunc_sub] at h; linarith)
        (exists_lineFunc_pos hp34_ne)
    let P_rem := P' \ {p 0, p 1, p3', p 3, p 4}
    let P1 := P_rem.filter (fun q ↦ Fu q < Fu c ∧ orient2 (p 0) (p 1) q < 0)
    let P3 := P_rem.filter (fun q ↦ Fu c < Fu q ∧ orient2 (p 3) (p 4) q < 0)
    let P2 := P_rem.filter (fun q ↦ 0 < orient2 (p 0) (p 1) q ∧ 0 < orient2 (p 3) (p 4) q)
    have hdisj12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun q h1 h2 ↦
      by linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.1]
    have hdisj13 : Disjoint P1 P3 := Finset.disjoint_left.mpr fun q h1 h3 ↦
      by linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h3).2.1]
    have hdisj23 : Disjoint P2 P3 := Finset.disjoint_left.mpr fun q h2 h3 ↦
      by linarith [(Finset.mem_filter.mp h2).2.2, (Finset.mem_filter.mp h3).2.2]
    have hunion : P1 ∪ P2 ∪ P3 = P_rem := by
      ext q; simp only [P1, P2, P3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hq
        have hqP' : q ∈ P' := (Finset.mem_sdiff.mp hq).1
        have hqnot : q ∉ ({p 0, p 1, p3', p 3, p 4} : Finset _) := (Finset.mem_sdiff.mp hq).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot
        have hgen_or := inGeneralPosition_iff_orient2_ne_zero.mp hgen
        have h12_ne : orient2 (p 0) (p 1) q ≠ 0 :=
          hgen_or (p 0) (hp_mem 0) (p 1) (hp_mem 1) q hqP' hp01_ne (Ne.symm hqnot.1)
            (Ne.symm hqnot.2.1)
        have h45_ne : orient2 (p 3) (p 4) q ≠ 0 :=
          hgen_or (p 3) (hp_mem 3) (p 4) (hp_mem 4) q hqP' hp34_ne (Ne.symm hqnot.2.2.2.1)
            (Ne.symm hqnot.2.2.2.2)
        have hFu_ne : Fu q ≠ Fu c := fun heq ↦
          huP q (hP'_sub hqP') (by rw [← hFu_sub, heq, sub_self])
        rcases lt_or_gt_of_ne h12_ne with h12' | h12' <;>
          rcases lt_or_gt_of_ne h45_ne with h45' | h45'
        · rcases lt_or_gt_of_ne hFu_ne with hF | hF
          · exact Or.inl (Or.inl ⟨hq, hF, h12'⟩)
          · exact Or.inr ⟨hq, hF, h45'⟩
        · exact Or.inl (Or.inl ⟨hq, hFu_wedge_left q h12' h45'.le, h12'⟩)
        · exact Or.inr ⟨hq, hFu_wedge_right q h12'.le h45', h45'⟩
        · exact Or.inl (Or.inr ⟨hq, h12', h45'⟩)
    have hcard_sum : P1.card + P2.card + P3.card = P.card - 7 := by
      have h1 : (P1 ∪ P2 ∪ P3).card = P1.card + P2.card + P3.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
          Finset.card_union_of_disjoint hdisj12]
      have h2 : P_rem.card + 5 = P'.card := by
        rw [← hfive_card]; exact Finset.card_sdiff_add_card_eq_card hfive_sub
      rw [hunion] at h1; omega
    have hP1_int : (P1 : Set _) ⊆ interior C1 := fun q hq ↦ by
      obtain ⟨hqrem, hqF, hq12⟩ := Finset.mem_filter.mp hq
      have hqP' := hq_lr q (Finset.mem_sdiff.mp hqrem).1
      exact open_mem_C1_half hqP'.1 hqP'.2 hq12 hqF
    have hP3_int : (P3 : Set _) ⊆ interior C3 := fun q hq ↦ by
      obtain ⟨hqrem, hqF, hq45⟩ := Finset.mem_filter.mp hq
      have hqP' := hq_lr q (Finset.mem_sdiff.mp hqrem).1
      exact open_mem_C3_half hqP'.1 hqP'.2 hq45 hqF
    obtain ⟨δ1, hδ1_nc, hδ1_sp, hδ1_s, hδ1_e, hδ1_cl, hδ1_rel⟩ :=
      convex_lemma_general hC1_conv P1 hP1_int hl_fr_C1 hp0_fr_C1
        (fun h ↦ hl_p0.ne (congrArg (· 0) h))
    have hδ1_sub : δ1.pointSet ⊆ C1 := hC1_closed.closure_eq ▸ hδ1_cl
    have hδ1_ri := relInterior_subset_interior_union_openSegment hδ1_s hδ1_e hδ1_rel
    have hδ1_mid_inter : δ1.pointSet ∩ δmid.pointSet ⊆ {p 0} := by
      intro z ⟨hz1, hz2⟩
      by_contra hne; rw [Set.mem_singleton_iff] at hne
      have hzl : z ≠ l := fun h ↦ by linarith [(hδmid_x z hz2).1, congrArg (· 0) h]
      rcases hδ1_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
          ⟨hz1, hδ1_s.symm ▸ hzl, hδ1_e.symm ▸ hne⟩) with hint | hop
      · linarith [interior_belowHalfplane_neg hp01_ne
          (interior_mono (fun w (hw : w ∈ C1) ↦ hw.1.2) hint), hδmid_ab12 z hz2]
      · linarith [(x_lt_of_mem_openSegment hl_p0 hop).2, (hδmid_x z hz2).1]
    have h1m_nc : (δ1.concat δmid).IsNoncrossing :=
      hδ1_nc.concat hδmid_nc (by rw [hδ1_e, twoEdgePath_startPt])
        (by rw [hδ1_e]; exact hδ1_mid_inter)
    have hFu_p3 : Fu c < Fu (p 3) := by linarith [hFu_sub (p 3)]
    have hFu_p4 : Fu c < Fu (p 4) := by linarith [hFu_sub (p 4)]
    have hFu_r : Fu c < Fu r := by linarith [hFu_sub r]
    by_cases hr_bel : orient2 (p 3) (p 4) r ≤ 0
    · exact gp_lemma2_five_cup_cut_A1 hdx' hp_mem h01 h12 h23 h34 hl_p0 hp4_r
        hp01_ne hp34_ne hc'p3_ne hp1_c' hc'_lt_p3 hp1_seg hp3'_seg hp3_ab12 hp4_ab12 hp4_ab_c'3
        hE1 hE2 hE3 hc'_hull hδmid_x hδmid_ab45 hδmid_on_12_or_c'3 hP_ge7 hFu_dir
        hFu_p3 hFu_p4 hFu_r (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) (fun q hq ↦ (Finset.mem_filter.mp hq).2) hunion hcard_sum
        hP3_int hp4_fr_C3 hδ1_nc hδ1_sp hδ1_s hδ1_e hδ1_sub h1m_nc hr_bel
    · push Not at hr_bel
      obtain ⟨hr_ab12, hr_ab_c'3⟩ := hr_above_helpers hr_bel
      exact gp_lemma2_five_cup_cut_A2 hlmin hrmax hP'_sub hdx' hq_lr hp_mem h01 h12 h23 h34
        hl_p0 hp4_r hp01_ne hp34_ne hc'p3_ne hp1_c' hc'_lt_p3 hp1_seg hp3'_seg hp4_ab12 hp4_ab_c'3
        hE1 hE3 hc'_hull hδmid_x hδmid_ab45 hδmid_on_12_or_c'3 hP_ge7 hFu_dir
        hFu_p3 hFu_p4 hFu_r (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) (fun q hq ↦ (Finset.mem_filter.mp hq).2) hunion hcard_sum
        hP3_int hp4_fr_C3 hδ1_nc hδ1_sp hδ1_s hδ1_e hδ1_sub h1m_nc hr_bel hr_ab12 hr_ab_c'3
  · obtain ⟨hr_ab12, hr_ab_c'3⟩ := hr_above_helpers hr_ab
    exact gp_lemma2_five_cup_cut_B hgen hdx' hq_lr hp_mem h01 h12 h23 h34 hl_p0 hp4_r
      hp01_ne hp34_ne hc'p3_ne hc_eq hD_c hD_pos hp1_c' hc'_c hc'_lt_p3 hp1_seg hp3'_seg
      hc'_on12 hp3'_ab12 hp3_ab12 hp4_ab12 hp4_ab_c'3 hE1 hE3 hδmid_nc hc'_hull hδmid_x
      hδmid_ab12 hδmid_ab45 hδmid_on_12_or_c'3 hfive_card hfive_sub hP'_card hl_ab hr_ab
      hr_ab12 hr_ab_c'3 hl'P' hl'_bel hp0_ll' hl'_above hl'_col

end FiveCupCut

end Papers.arxiv_2303_04350
