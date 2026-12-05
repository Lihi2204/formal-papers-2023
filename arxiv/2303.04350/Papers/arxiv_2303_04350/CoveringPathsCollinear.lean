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

public import Papers.arxiv_2303_04350.CoveringPathsColHelpers

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collinear Case of Lemma 2 (`arXiv:2303.04350`)

This module proves the supporting-cap subcase `collinear_case_supporting_cap` and the main
collinear theorem `covering_path_23_collinear` for **Lemma 2 (`\label{27-lemma}`,
`main.tex:275-287`)**.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Supporting-Cap Collinear Subcase and Main Collinear Theorem -/

section CollinearSubcases

/-- **Collinear Case (ii.1b)** (`main.tex:283`, second half): supporting upper-hull lines `ℓ(p₀, a)`
and `ℓ(p₄, b)` with `p₀ = ch (i₁ - 1)` below `ℓ(a, b)`, `p₄ ∈ P'` strictly above `ℓ(a, b)`, and
`mid ∈ P'` strictly below all hull edges `t < i₁` and `ℓ(p₄, b)`. -/
private lemma collinear_case_supporting_cap {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdx : DistinctX P) {l r a mid b p4 b_end : EuclideanSpace ℝ (Fin 2)}
    (hlP : l ∈ P) (hrP : r ∈ P) (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0)
    (haP' : a ∈ (P.erase l).erase r) (hmidP' : mid ∈ (P.erase l).erase r)
    (hbP' : b ∈ (P.erase l).erase r) (hp4P' : p4 ∈ (P.erase l).erase r)
    (hbendP' : b_end ∈ (P.erase l).erase r)
    (ham : a 0 < mid 0) (hmb : mid 0 < b 0) (hmid_on : orient2 a b mid = 0)
    (hp4_ab : 0 < orient2 a b p4) (hp4_lt_b : p4 0 < b 0)
    (hb_le_end : b 0 ≤ b_end 0) (hbend_on : orient2 p4 b b_end = 0)
    (hp4b_supp : ∀ q ∈ P, orient2 p4 b q ≤ 0)
    (hp4b_col : ∀ q ∈ (P.erase l).erase r, orient2 p4 b q = 0 → p4 0 ≤ q 0 ∧ q 0 ≤ b_end 0)
    {k : ℕ} {ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)}
    (hch0 : ch 0 = l) (hchlast : ch (Fin.last k) = r) (hchP : ∀ i, ch i ∈ P)
    (hch_mono : StrictMono (fun i ↦ (ch i) 0)) (_hch_cap : IsCapSeq ch)
    (hch_below : ∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P →
      orient2 (ch i.castSucc) (ch i.succ) q ≤ 0)
    (hch_col : ∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P →
      orient2 (ch i.castSucc) (ch i.succ) q = 0 →
      (ch i.castSucc) 0 ≤ q 0 ∧ q 0 ≤ (ch i.succ) 0)
    {i1 : ℕ} (hi1_pos : 1 ≤ i1) (hi1_lt : i1 < k)
    (hprev_lt : ∀ j : ℕ, (hj : j < i1) → orient2 a b (ch ⟨j, by omega⟩) < 0)
    (ha_on_edge : orient2 (ch ⟨i1 - 1, by omega⟩) (ch ⟨i1, by omega⟩) a = 0) :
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
  have hq_lr : ∀ q ∈ P', l 0 < q 0 ∧ q 0 < r 0 := fun q hq ↦
    ⟨lt_of_le_of_ne (hlmin q (hP'_sub hq))
      (hdx.ne_x (hP'_sub hq) hlP (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1).symm,
     lt_of_le_of_ne (hrmax q (hP'_sub hq))
      (hdx.ne_x (hP'_sub hq) hrP (Finset.mem_erase.mp hq).1)⟩
  have hab : a 0 < b 0 := ham.trans hmb
  have hla : l 0 < a 0 := (hq_lr a haP').1
  have hbr : b 0 < r 0 := (hq_lr b hbP').2
  let p0 := ch ⟨i1 - 1, by omega⟩
  let x := ch ⟨i1, by omega⟩
  have hp0_lt_x : p0 0 < x 0 := hch_mono (Fin.mk_lt_mk.mpr (by omega))
  have hp0_lt_ab : orient2 a b p0 < 0 := hprev_lt (i1 - 1) (by omega)
  have ha_in_p0x : p0 0 ≤ a 0 ∧ a 0 ≤ x 0 := by
    have h := hch_col ⟨i1 - 1, by omega⟩ a (hP'_sub haP') (by
      have e0 : ch (⟨i1 - 1, by omega⟩ : Fin k).castSucc = p0 := rfl
      have e1 : ch (⟨i1 - 1, by omega⟩ : Fin k).succ = x := by
        congr 1; exact Fin.ext (by simp; omega)
      rwa [e0, e1])
    have e0 : ch (⟨i1 - 1, by omega⟩ : Fin k).castSucc = p0 := rfl
    have e1 : ch (⟨i1 - 1, by omega⟩ : Fin k).succ = x := by congr 1; exact Fin.ext (by simp; omega)
    rwa [e0, e1] at h
  have hp0_lt_a : p0 0 < a 0 := lt_of_le_of_ne ha_in_p0x.1 (fun h ↦ by
    have heq : p0 = a := by
      by_contra hne; exact hdx.ne_x (hchP _) (hP'_sub haP') hne h
    rw [heq, orient2_self_outer] at hp0_lt_ab; exact lt_irrefl 0 hp0_lt_ab)
  have hp0a_ne : p0 ≠ a := fun h ↦ hp0_lt_a.ne (congrArg (· 0) h)
  have hp4b_ne : p4 ≠ b := fun h ↦ hp4_lt_b.ne (congrArg (· 0) h)
  -- `ℓ(p0, a) = ℓ(p0, x)`, so `orient2 p0 a q` has the same sign as `orient2 p0 x q`!
  have hp0a_scale : ∀ q : EuclideanSpace ℝ (Fin 2),
      (x 0 - p0 0) * orient2 p0 a q = (a 0 - p0 0) * orient2 p0 x q := fun q ↦
    orient2_collinear_scale hp0_lt_x.ne (orient2_self_outer p0 x) ha_on_edge
  have hp0a_below : ∀ q ∈ P, orient2 p0 a q ≤ 0 := fun q hq ↦ by
    have hle : orient2 p0 x q ≤ 0 := by
      have h := hch_below ⟨i1 - 1, by omega⟩ q hq
      have e0 : ch (⟨i1 - 1, by omega⟩ : Fin k).castSucc = p0 := rfl
      have e1 : ch (⟨i1 - 1, by omega⟩ : Fin k).succ = x := by
        congr 1; exact Fin.ext (by simp; omega)
      rwa [e0, e1] at h
    have hsc := hp0a_scale q
    by_contra hpos; push Not at hpos
    linarith only [hsc, mul_pos (sub_pos.mpr hp0_lt_x) hpos,
      mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hp0_lt_a).le hle]
  -- Show `a 0 < p4 0`:
  have ha_lt_p4 : a 0 < p4 0 := by
    by_contra hle; push Not at hle
    have hid : (b 0 - a 0) * orient2 p0 a p4 =
        (a 0 - p0 0) * orient2 a b p4 + (a 0 - p4 0) * (-orient2 a b p0) := by
      simp only [orient2_eq]; ring
    have hpos : 0 < orient2 p0 a p4 := by
      have h1 := mul_pos (sub_pos.mpr hp0_lt_a) hp4_ab
      have h2 := mul_nonneg (sub_nonneg.mpr hle) (by linarith only [hp0_lt_ab] : 0 ≤
        -orient2 a b p0)
      by_contra hle'; push Not at hle'
      linarith only [hid, h1, h2, mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hab).le hle']
    linarith only [hpos, hp0a_below p4 (hP'_sub hp4P')]
  -- Slope inequalities: `slope p4 b < slope a b < slope p0 a`.
  have hsl_ab_p0a : slope a b < slope p0 a := by
    have hcy : orient2 p0 a b < 0 := by rw [← orient2_cycle]; exact hp0_lt_ab
    exact (orient2_neg_iff_slope_lt hp0_lt_a hab).mp hcy
  have hsl_p4b_ab : slope p4 b < slope a b := by
    have d1 : 0 < b 0 - a 0 := sub_pos.mpr hab
    have d2 : 0 < b 0 - p4 0 := sub_pos.mpr hp4_lt_b
    rw [orient2_eq] at hp4_ab
    simp only [slope_eq]; rw [div_lt_div_iff₀ d2 d1]; linarith
  have hD_neg : cross2 (a - p0) (b - p4) < 0 := by
    rw [cross2_sub_eq_mul_slope_sub hp0_lt_a.ne hp4_lt_b.ne]
    exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hp0_lt_a) (sub_pos.mpr hp4_lt_b))
      (sub_neg.mpr (hsl_p4b_ab.trans hsl_ab_p0a))
  have hp0_er : p0 ∈ P.erase r := Finset.mem_erase.mpr
    ⟨fun h ↦ by
      have hlt : (ch ⟨i1 - 1, by omega⟩) 0 < (ch (Fin.last k)) 0 :=
        hch_mono (Fin.mk_lt_mk.mpr (by omega))
      rw [hchlast] at hlt
      exact hlt.ne (congrArg (· 0) h), hchP _⟩
  -- Define `c`: equals `p4` if `orient2 p0 a p4 = 0`, else `lineInter p0 a p4 b`!
  have hc_ex : ∃ c : EuclideanSpace ℝ (Fin 2), a 0 < c 0 ∧ c 0 ≤ p4 0 ∧ a ∈ openSegment ℝ p0 c ∧
      p4 ∈ segment ℝ c b ∧ orient2 p0 a c = 0 ∧ orient2 p4 b c = 0 ∧
      c ∈ lineInterHull (P.erase r) ∧ orient2 p0 c b < 0 := by
    rcases eq_or_lt_of_le (hp0a_below p4 (hP'_sub hp4P')) with h0 | hneg
    · have hor_p0p4b : orient2 p0 p4 b < 0 := by
        have h1 : slope a b < slope p0 a := hsl_ab_p0a
        have h2 : slope p4 b < slope a b := hsl_p4b_ab
        have heq_sl : slope p0 p4 = slope p0 a := by
          have d1 : 0 < p4 0 - p0 0 := sub_pos.mpr (hp0_lt_a.trans ha_lt_p4)
          have d2 : 0 < a 0 - p0 0 := sub_pos.mpr hp0_lt_a
          rw [orient2_eq] at h0; simp only [slope_eq]; rw [div_eq_div_iff d1.ne' d2.ne']; linarith
        exact (orient2_neg_iff_slope_lt (hp0_lt_a.trans ha_lt_p4) hp4_lt_b).mpr
          (heq_sl.symm ▸ h2.trans h1)
      exact ⟨p4, ha_lt_p4, le_rfl, mem_openSegment_of_orient2_zero hp0_lt_a ha_lt_p4
        (by rw [orient2_swap_bc, neg_eq_zero]; exact h0), left_mem_segment ℝ _ _, h0,
        orient2_self_outer _ _, subset_lineInterHull _ (hP'_sub_er hp4P'), hor_p0p4b⟩
    · have hsl1 : slope a p4 < slope p0 a := (orient2_neg_iff_slope_lt hp0_lt_a ha_lt_p4).mp hneg
      have hsl2 : slope p4 b < slope a p4 := by
        have h1 : 0 < orient2 a b p4 := hp4_ab
        have d1 : 0 < p4 0 - a 0 := sub_pos.mpr ha_lt_p4
        have d2 : 0 < b 0 - a 0 := sub_pos.mpr hab
        have d3 : 0 < b 0 - p4 0 := sub_pos.mpr hp4_lt_b
        rw [orient2_eq] at h1
        have hgt : slope a b < slope a p4 := by
          simp only [slope_eq]; rw [div_lt_div_iff₀ d2 d1]; linarith
        exact hsl_p4b_ab.trans hgt
      obtain ⟨ha_c, hc_p4, ha_seg, hp4_seg⟩ :=
        lineInter_four_cap hp0_lt_a ha_lt_p4 hp4_lt_b hsl1 hsl2
      have hor_p0cb : orient2 p0 (lineInter p0 a p4 b) b < 0 := by
        have hc0 := orient2_lineInter_left p0 a p4 b
        have heq_sl : slope p0 (lineInter p0 a p4 b) = slope p0 a := by
          have d1 : 0 < (lineInter p0 a p4 b) 0 - p0 0 := sub_pos.mpr (hp0_lt_a.trans ha_c)
          have d2 : 0 < a 0 - p0 0 := sub_pos.mpr hp0_lt_a
          rw [orient2_eq] at hc0; simp only [slope_eq]; rw [div_eq_div_iff d1.ne' d2.ne']; linarith
        have heq_sl2 : slope (lineInter p0 a p4 b) b = slope p4 b := by
          have hc2 := orient2_lineInter_right hD_neg.ne
          have d1 : 0 < b 0 - (lineInter p0 a p4 b) 0 := sub_pos.mpr (hc_p4.trans hp4_lt_b)
          have d2 : 0 < b 0 - p4 0 := sub_pos.mpr hp4_lt_b
          rw [orient2_eq] at hc2; simp only [slope_eq]; rw [div_eq_div_iff d1.ne' d2.ne']; linarith
        exact (orient2_neg_iff_slope_lt (hp0_lt_a.trans ha_c) (hc_p4.trans hp4_lt_b)).mpr
          (heq_sl.symm ▸ heq_sl2.symm ▸ hsl_p4b_ab.trans hsl_ab_p0a)
      exact ⟨lineInter p0 a p4 b, ha_c, hc_p4.le, ha_seg, openSegment_subset_segment ℝ _ _ hp4_seg,
        orient2_lineInter_left _ _ _ _, orient2_lineInter_right hD_neg.ne,
        lineInter_mem_lineInterHull hp0_er (hP'_sub_er haP') (hP'_sub_er hp4P') (hP'_sub_er hbP')
          hD_neg.ne, hor_p0cb⟩
  obtain ⟨c, ha_c, hc_p4, ha_seg, hp4_seg, hc_on_p0a, hc_on_p4b, hc_hull, hmid_or⟩ := hc_ex
  -- Region `C_rem` and remaining points `P_rem`:
  let H_hull : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋂ (t : Fin i1), belowHalfplane (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩)
  let C_rem : Set (EuclideanSpace ℝ (Fin 2)) :=
    vStrip (l 0) (r 0) ∩ H_hull ∩ belowHalfplane p4 b
  have hCrem_conv : Convex ℝ C_rem :=
    ((convex_vStrip _ _).inter (convex_iInter fun _ ↦ convex_belowHalfplane _ _)).inter
      (convex_belowHalfplane _ _)
  have hCrem_closed : IsClosed C_rem :=
    ((isClosed_vStrip _ _).inter (isClosed_iInter fun _ ↦ isClosed_belowHalfplane _ _)).inter
      (isClosed_belowHalfplane _ _)
  let P_rem := P'.filter (fun q ↦
    (∀ t : Fin i1, orient2 (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) q < 0) ∧
    orient2 p4 b q < 0)
  -- Show `mid ∈ P_rem` (so `P_rem.Nonempty`!).
  have hmid_rem : mid ∈ P_rem := by
    refine Finset.mem_filter.mpr ⟨hmidP', fun t ↦ ?_, ?_⟩
    · -- `mid` lies strictly below every hull edge `t < i1` because `mid` is on `ℓ(a, b)` with
      -- `a 0 < mid 0`, `orient2 p0 a mid < 0` (`p0` below `ℓ(a, b)`), and `slope (ch t) (ch (t+1))
      -- ≥
      -- slope p0 a > slope a b`!
      have hmid_p0a : orient2 p0 a mid < 0 := by
        have hid : (b 0 - a 0) * orient2 p0 a mid =
            (mid 0 - a 0) * orient2 a b p0 + (a 0 - p0 0) * orient2 a b mid := by
          simp only [orient2_eq]; ring
        rw [hmid_on, mul_zero, add_zero] at hid
        by_contra hge; push Not at hge
        linarith only [hid, mul_nonneg (sub_pos.mpr hab).le hge,
          mul_neg_of_pos_of_neg (sub_pos.mpr ham) hp0_lt_ab]
      by_cases ht_last : t.1 = i1 - 1
      · have e0 : (⟨t.1, by omega⟩ : Fin (k + 1)) = ⟨i1 - 1, by omega⟩ := Fin.ext ht_last
        have e1 : (⟨t.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨i1, by omega⟩ := Fin.ext (by simp; omega)
        rw [e0, e1]
        have hsc := hp0a_scale mid
        by_contra hge; push Not at hge
        linarith only [hsc, mul_neg_of_pos_of_neg (sub_pos.mpr hp0_lt_x) hmid_p0a,
          mul_nonneg (sub_pos.mpr hp0_lt_a).le hge]
      · have hle := hch_below ⟨t.1, by omega⟩ mid (hP'_sub hmidP')
        refine lt_of_le_of_ne hle (fun h0 ↦ ?_)
        have hbx := hch_col ⟨t.1, by omega⟩ mid (hP'_sub hmidP') h0
        have he : (⟨t.1, by omega⟩ : Fin k).succ = ⟨t.1 + 1, by omega⟩ := Fin.ext rfl
        rw [he] at hbx
        have h1 : (ch ⟨t.1 + 1, by omega⟩) 0 ≤ p0 0 :=
          hch_mono.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith only [hbx.2, h1, hp0_lt_a, ham]
    · have hid : (b 0 - a 0) * orient2 p4 b mid =
          (b 0 - mid 0) * (-orient2 a b p4) + (b 0 - p4 0) * orient2 a b mid := by
        simp only [orient2_eq]; ring
      rw [hmid_on, mul_zero, add_zero] at hid
      by_contra hge; push Not at hge
      linarith only [hid, mul_nonneg (sub_pos.mpr hab).le hge,
        mul_neg_of_pos_of_neg (sub_pos.mpr hmb) (by linarith only [hp4_ab] : -orient2 a b p4 < 0)]
  have hP'_card : P'.card + 2 = P.card := by
    have hl_er : l ∈ P.erase r := Finset.mem_erase.mpr
      ⟨fun h ↦ (hla.trans (hab.trans hbr)).ne (congrArg (· 0) h), hlP⟩
    have h1 : (P.erase r).card + 1 = P.card := Finset.card_erase_add_one hrP
    have h2 : ((P.erase r).erase l).card + 1 = (P.erase r).card := Finset.card_erase_add_one hl_er
    have hcomm : P' = (P.erase r).erase l := Finset.erase_right_comm
    rw [hcomm]; omega
  have hch_inner_P' : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hjk : j < k) → ch ⟨j, by omega⟩ ∈ P' := by
    intro j hj1 hjk
    have hgt : l 0 < (ch ⟨j, by omega⟩) 0 := by
      rw [← hch0]
      exact hch_mono (show (0 : Fin (k + 1)) < ⟨j, by omega⟩ from Fin.lt_def.mpr (by simp; omega))
    have hlt : (ch ⟨j, by omega⟩) 0 < r 0 := by
      rw [← hchlast]
      exact hch_mono (show ⟨j, by omega⟩ < Fin.last k from Fin.mk_lt_mk.mpr (by omega))
    exact Finset.mem_erase.mpr ⟨fun h ↦ hlt.ne (congrArg (· 0) h),
      Finset.mem_erase.mpr ⟨fun h ↦ hgt.ne' (congrArg (· 0) h), hchP _⟩⟩
  have hcard_le : P_rem.card + i1 + 2 ≤ P'.card := by
    let Excl : Finset (EuclideanSpace ℝ (Fin 2)) :=
      (Finset.Icc 1 (i1 - 1)).image (fun j ↦ if hj : j ≤ k then ch ⟨j, by omega⟩ else a) ∪
        {a, p4, b}
    have hExcl_sub : Excl ⊆ P' := by
      intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
        have hj' := Finset.mem_Icc.mp hj
        have hjk : j ≤ k := by omega
        simp only [hjk, ↓reduceDIte]; exact hch_inner_P' j hj'.1 (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl <;> assumption
    have hExcl_disj : Disjoint ((Finset.Icc 1 (i1 - 1)).image
        (fun j ↦ if hj : j ≤ k then ch ⟨j, by omega⟩ else a)) {a, p4, b} := by
      refine Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
      rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
      have hj' := Finset.mem_Icc.mp hj
      have hjk : j ≤ k := by omega
      simp only [hjk, ↓reduceDIte] at h2
      have hlt := hprev_lt j (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h | h | h
      · rw [h, orient2_self_outer] at hlt; exact lt_irrefl 0 hlt
      · rw [h] at hlt; linarith
      · rw [h, orient2_self_right] at hlt; exact lt_irrefl 0 hlt
    have hExcl_card : Excl.card = i1 + 2 := by
      rw [Finset.card_union_of_disjoint hExcl_disj]
      have hcard1 : ((Finset.Icc 1 (i1 - 1)).image
          (fun j ↦ if hj : j ≤ k then ch ⟨j, by omega⟩ else a)).card = i1 - 1 := by
        rw [Finset.card_image_of_injOn]
        · simp
        · intro j₁ hj₁ j₂ hj₂ hEq
          have h1 := Finset.mem_Icc.mp hj₁; have h2 := Finset.mem_Icc.mp hj₂
          have hjk1 : j₁ ≤ k := by omega
          have hjk2 : j₂ ≤ k := by omega
          simp only [hjk1, hjk2, ↓reduceDIte] at hEq
          exact congrArg Fin.val (hch_mono.injective (congrArg (· 0) hEq))
      have hcard2 : ({a, p4, b} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hp4b_ne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ ha_lt_p4.ne (congrArg (· 0) h), fun h ↦ hab.ne (congrArg (· 0) h)⟩
      omega
    have hsub : P_rem ⊆ P' \ Excl := by
      intro q hq; obtain ⟨hqP', hhull, hp4b⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_sdiff.mpr ⟨hqP', fun hE ↦ ?_⟩
      rcases Finset.mem_union.mp hE with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
        have hj' := Finset.mem_Icc.mp hj
        have hjk : j ≤ k := by omega
        simp only [hjk, ↓reduceDIte] at hhull
        have hlt := hhull ⟨j - 1, by omega⟩
        have e1 : (⟨j - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
        rw [e1, orient2_self_right] at hlt; exact lt_irrefl 0 hlt
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl
        · have hlt := hhull ⟨i1 - 1, by omega⟩
          have e1 : (⟨i1 - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨i1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [e1] at hlt; linarith
        · rw [orient2_self_outer] at hp4b; exact lt_irrefl 0 hp4b
        · rw [orient2_self_right] at hp4b; exact lt_irrefl 0 hp4b
    have hsd : (P' \ Excl).card + Excl.card = P'.card :=
      Finset.card_sdiff_add_card_eq_card hExcl_sub
    have hle := Finset.card_le_card hsub; omega
  have hPrem_int : (P_rem : Set _) ⊆ interior C_rem := by
    intro q hq; obtain ⟨hqP', hhull, hp4b⟩ := Finset.mem_filter.mp hq
    let U := {w : EuclideanSpace ℝ (Fin 2) | l 0 < w 0} ∩ {w | w 0 < r 0} ∩
      (⋂ (t : Fin i1), {w | lineFunc (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) w <
        lineFunc (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) (ch ⟨t.1, by omega⟩)}) ∩
      {w | lineFunc p4 b w < lineFunc p4 b p4}
    have hUo : IsOpen U :=
      (((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
        (isOpen_iInter_of_finite fun t ↦
          isOpen_lt (lineFunc _ _).continuous_of_finiteDimensional continuous_const)).inter
        (isOpen_lt (lineFunc p4 b).continuous_of_finiteDimensional continuous_const)
    refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo,
      ⟨⟨⟨(hq_lr q hqP').1, (hq_lr q hqP').2⟩, Set.mem_iInter.mpr fun t ↦ ?_⟩, ?_⟩⟩
    · rcases hw with ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩
      refine ⟨⟨⟨le_of_lt w1, le_of_lt w2⟩, Set.mem_iInter.mpr fun t ↦ ?_⟩, ?_⟩
      · have wt := Set.mem_iInter.mp w3 t
        rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp wt]
      · rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w4]
    · rw [Set.mem_ofPred_eq]; have ht := hhull t; rw [orient2_eq_lineFunc_sub] at ht; linarith
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hp4b; linarith
  have hbend_r : b_end 0 < r 0 := (hq_lr b_end hbendP').2
  have hb_fr : b_end ∈ frontier C_rem :=
    mem_frontier_of_closed_le hCrem_closed (L := lineFunc p4 b) (c := lineFunc p4 b p4)
      ⟨⟨⟨(hla.trans (hab.trans_le hb_le_end)).le, hbend_r.le⟩,
        Set.mem_iInter.mpr fun t ↦ hch_below ⟨t.1, by omega⟩ b_end (hP'_sub hbendP')⟩,
        by rw [mem_belowHalfplane_iff, hbend_on]⟩
      (fun z hz ↦ by
        have h := hz.2; rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      (by rw [orient2_eq_lineFunc_sub] at hbend_on; linarith)
      (exists_lineFunc_pos hp4b_ne)
  have hr_fr : r ∈ frontier C_rem :=
    mem_frontier_of_closed_le hCrem_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      (c := r 0)
      ⟨⟨⟨(hla.trans (hab.trans hbr)).le, le_rfl⟩,
        Set.mem_iInter.mpr fun t ↦ hch_below ⟨t.1, by omega⟩ r hrP⟩, hp4b_supp r hrP⟩
      (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.1.2) rfl ⟨mkPt 1 0, by simp⟩
  obtain ⟨δ_rem, hrem_nc, hrem_sp, hrem_s, hrem_e, hrem_cl, hrem_rel⟩ :=
    convex_lemma_general hCrem_conv P_rem hPrem_int hb_fr hr_fr
      (fun h ↦ hbend_r.ne (congrArg (· 0) h))
  have hrem_sub : δ_rem.pointSet ⊆ C_rem := hCrem_closed.closure_eq ▸ hrem_cl
  have hrem_ri : δ_rem.relInterior ⊆ interior C_rem := hrem_rel (Or.inl ⟨mid, hmid_rem⟩)
  let δl := hullPrefixPath ch (i1 - 1) (by omega)
  let δmid := twoEdgePath p0 c b_end
  have hmid_end_or : orient2 p0 c b_end < 0 := by
    have hc_lt_end : c 0 < b_end 0 := hc_p4.trans_lt (hp4_lt_b.trans_le hb_le_end)
    have hcb_sl : slope c b_end = slope c b := by
      have d1 : 0 < b_end 0 - c 0 := sub_pos.mpr hc_lt_end
      have d2 : 0 < b 0 - c 0 := sub_pos.mpr (hc_p4.trans_lt hp4_lt_b)
      have hor_c : orient2 c b b_end = 0 := by
        have hsc := orient2_collinear_scale hp4_lt_b.ne hc_on_p4b (orient2_self_right p4 b)
          (q := b_end)
        rw [hbend_on, mul_zero] at hsc
        exact (mul_eq_zero.mp hsc).resolve_left (sub_ne_zero.mpr hp4_lt_b.ne')
      rw [orient2_eq] at hor_c; simp only [slope_eq]; rw [div_eq_div_iff d1.ne' d2.ne']; linarith
    have hsl :=
      (orient2_neg_iff_slope_lt (hp0_lt_a.trans ha_c) (hc_p4.trans_lt hp4_lt_b)).mp hmid_or
    exact (orient2_neg_iff_slope_lt (hp0_lt_a.trans ha_c) hc_lt_end).mpr (hcb_sl.symm ▸ hsl)
  have hδl_nc : δl.IsNoncrossing := isNoncrossing_hullPrefixPath hch_mono (i1 - 1) (by omega)
  have hδmid_nc : δmid.IsNoncrossing := isNoncrossing_twoEdgePath hmid_end_or.ne
  have hδl_x_le : ∀ z ∈ δl.pointSet, z 0 ≤ p0 0 := by
    intro z hz
    rcases pointSet_hullPrefixPath_subset ch (i1 - 1) (by omega) z hz with rfl | ⟨j, hseg⟩
    · exact hch_mono.monotone (show (0 : Fin (k + 1)) ≤ ⟨i1 - 1, by omega⟩ from
        Fin.mk_le_mk.mpr (Nat.zero_le _))
    · exact (x_bounds_of_mem_segment (hch_mono (Fin.mk_lt_mk.mpr (by omega))).le hseg).2.trans
        (hch_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
  have hl_mid_inter : δl.pointSet ∩ δmid.pointSet ⊆ {p0} := by
    rw [pointSet_twoEdgePath]
    intro z ⟨hzl, hzmid⟩
    have hx_le : z 0 ≤ p0 0 := hδl_x_le z hzl
    rcases hzmid with hs | hs
    · have hp0_lt_c : p0 0 < c 0 := hp0_lt_a.trans ha_c
      have hx_ge : p0 0 ≤ z 0 := (x_bounds_of_mem_segment hp0_lt_c.le hs).1
      have hzx : z 0 = p0 0 := le_antisymm hx_le hx_ge
      rcases hs with ⟨s, t, hs', ht', hst, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hzx
      have hs_eq : s = 1 - t := by linarith only [hst]
      have hmul : t * (c 0 - p0 0) = 0 := by rw [hs_eq] at hzx; linarith only [hzx]
      have ht0 : t = 0 := (mul_eq_zero.mp hmul).resolve_right (sub_pos.mpr hp0_lt_c).ne'
      have hs1 : s = 1 := by linarith only [hst, ht0]
      simp [hs1, ht0]
    · have := (x_bounds_of_mem_segment (hc_p4.trans_lt (hp4_lt_b.trans_le hb_le_end)).le hs).1
      linarith
  let δ1 := δl.concat δmid
  have h1_join : δl.endPt = δmid.startPt := by rw [hullPrefixPath_endPt, twoEdgePath_startPt]
  have hδ1_nc : δ1.IsNoncrossing := hδl_nc.concat hδmid_nc h1_join (by
    rw [hullPrefixPath_endPt]; exact hl_mid_inter)
  have h1_rem_inter : δ1.pointSet ∩ δ_rem.pointSet ⊆ {b_end} := by
    rw [PolygonalPath.pointSet_concat _ _ h1_join, pointSet_twoEdgePath]
    intro z ⟨hz1, hzrem⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzr : z ≠ r := fun h ↦ by
      rw [h] at hz1
      rcases hz1 with hzl | (hs | hs)
      · linarith [hδl_x_le r hzl, hp0_lt_a.trans (hab.trans hbr)]
      · linarith [(x_bounds_of_mem_segment (hp0_lt_a.trans ha_c).le hs).2]
      · linarith [(x_bounds_of_mem_segment (hc_p4.trans_lt (hp4_lt_b.trans_le hb_le_end)).le hs).2]
    have hint := hrem_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
      ⟨hzrem, hrem_s.symm ▸ hne, hrem_e.symm ▸ hzr⟩)
    rcases hz1 with hzl | (hs | hs)
    · rcases pointSet_hullPrefixPath_subset ch (i1 - 1) (by omega) z hzl with rfl | ⟨j, hseg⟩
      · have hneg := interior_belowHalfplane_neg
          (fun h ↦ (hch_mono (Fin.mk_lt_mk.mpr (by omega : 0 < 1))).ne (congrArg (· 0) h))
          (interior_mono (s := C_rem) (fun w hw ↦ Set.mem_iInter.mp hw.1.2 ⟨0, by omega⟩) hint)
        have e0 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
        rw [e0, orient2_self_outer] at hneg; exact lt_irrefl 0 hneg
      · have hneg := interior_belowHalfplane_neg
          (fun h ↦ (hch_mono (Fin.mk_lt_mk.mpr (by omega : j.1 < j.1 + 1))).ne (congrArg (· 0) h))
          (interior_mono (s := C_rem) (fun w hw ↦ Set.mem_iInter.mp hw.1.2 ⟨j.1, by omega⟩) hint)
        linarith [orient2_eq_zero_of_mem_segment (orient2_self_outer _ _)
          (orient2_self_right _ _) hseg]
    · have e1 : (⟨i1 - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨i1, by omega⟩ := Fin.ext (by simp; omega)
      have hneg := interior_belowHalfplane_neg
        (fun h ↦ (hch_mono (Fin.mk_lt_mk.mpr (by omega : i1 - 1 < i1 - 1 +
          1))).ne (congrArg (· 0) h))
        (interior_mono (s := C_rem) (fun w hw ↦ Set.mem_iInter.mp hw.1.2 ⟨i1 - 1, by omega⟩) hint)
      rw [e1] at hneg
      have h0 : orient2 p0 a z = 0 :=
        orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) hc_on_p0a hs
      have hsc := hp0a_scale z
      rw [h0, mul_zero] at hsc
      exact (mul_ne_zero (sub_pos.mpr hp0_lt_a).ne' hneg.ne) hsc.symm
    · have hneg := interior_belowHalfplane_neg hp4b_ne
        (interior_mono (s := C_rem) (fun w hw ↦ hw.2) hint)
      linarith [orient2_eq_zero_of_mem_segment hc_on_p4b hbend_on hs]
  let δraw := δ1.concat δ_rem
  have hraw_join : δ1.endPt = δ_rem.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h1_join, twoEdgePath_endPt, hrem_s]
  have hraw_nc : δraw.IsNoncrossing := hδ1_nc.concat hrem_nc hraw_join (by
    rw [PolygonalPath.concat_endPt _ _ h1_join, twoEdgePath_endPt]; exact h1_rem_inter)
  let m : ℕ := i1 + P_rem.card + 1
  have hm_eq : i1 - 1 + 2 + (P_rem.card + 1) = m + 1 := by omega
  let δ : PolygonalPath (m + 1) := δraw.cast hm_eq
  refine ⟨m, δ, by omega, by omega, hraw_nc.cast hm_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PolygonalPath.covers_iff, PolygonalPath.pointSet_cast,
      PolygonalPath.pointSet_concat _ _ hraw_join, PolygonalPath.pointSet_concat _ _ h1_join,
      pointSet_twoEdgePath]
    intro q hqP
    by_cases hql : q = l
    · rw [hql]
      have hl_mem : l ∈ δl.pointSet := by
        rw [← hch0, ← hullPrefixPath_startPt ch (i1 - 1) (by omega), PolygonalPath.startPt_eq]
        exact δl.vert_mem_pointSet 0
      exact Or.inl (Or.inl hl_mem)
    · by_cases hqr : q = r
      · rw [hqr]
        have hr_mem : r ∈ δ_rem.pointSet := by
          rw [← hrem_e, PolygonalPath.endPt_eq]
          exact δ_rem.vert_mem_pointSet (Fin.last _)
        exact Or.inr hr_mem
      · have hqP' : q ∈ P' := Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hql, hqP⟩⟩
        by_cases hcond : (∀ t : Fin i1,
            orient2 (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) q < 0) ∧
            orient2 p4 b q < 0
        · exact Or.inr ((PolygonalPath.covers_iff _ _).mp hrem_sp.covers
            (by simp [P_rem, hqP', hcond]))
        · rw [not_and_or] at hcond
          rcases hcond with hnot_hull | hnot_p4b
          · push Not at hnot_hull
            rcases hnot_hull with ⟨t, ht_ge⟩
            have ht_le := hch_below ⟨t.1, by omega⟩ q hqP
            have ht0 : orient2 (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) q = 0 :=
              le_antisymm ht_le ht_ge
            have hbx := hch_col ⟨t.1, by omega⟩ q hqP ht0
            by_cases ht_last : t.1 = i1 - 1
            · have e0 : (⟨t.1, by omega⟩ : Fin (k + 1)) = ⟨i1 - 1, by omega⟩ := Fin.ext ht_last
              have e1 : (⟨t.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨i1, by omega⟩ :=
                Fin.ext (by simp; omega)
              have e0c : (⟨t.1, by omega⟩ : Fin k).castSucc = ⟨i1 - 1, by omega⟩ := Fin.ext ht_last
              have e1s : (⟨t.1, by omega⟩ : Fin k).succ = ⟨i1, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [e0, e1] at ht0
              rw [e0c, e1s] at hbx
              -- Since `q ∈ P` has `orient2 p0 x q = 0`, `orient2 p0 a q = 0` AND `q 0 ≤ c 0`!
              -- (Because `orient2 p4 b q ≤ 0` and `c` lies on `ℓ(p0, a) ∩ ℓ(p4, b)`!)
              have hq_p0a : orient2 p0 a q = 0 := by
                have hsc := hp0a_scale q; rw [ht0, mul_zero] at hsc
                exact (mul_eq_zero.mp hsc).resolve_left (sub_ne_zero.mpr hp0_lt_x.ne')
              have hq_le_c : q 0 ≤ c 0 := by
                have hq_p4b : orient2 p4 b q ≤ 0 := hp4b_supp q hqP
                have hid : (a 0 - p0 0) * (orient2 p4 b q - orient2 p4 b c) =
                    (b 0 - p4 0) * (orient2 p0 a q - orient2 p0 a c) -
                    (q 0 - c 0) * cross2 (a - p0) (b - p4) := by
                  simp only [orient2_eq, cross2_eq, PiLp.sub_apply]; ring
                rw [hc_on_p4b, hq_p0a, hc_on_p0a, sub_zero, sub_zero, mul_zero, zero_sub] at hid
                have hnonpos : (a 0 - p0 0) * orient2 p4 b q ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hp0_lt_a).le hq_p4b
                by_contra hgt; push Not at hgt
                have hpos : 0 < -((q 0 - c 0) * cross2 (a - p0) (b - p4)) := by
                  have := mul_neg_of_pos_of_neg (sub_pos.mpr hgt) hD_neg
                  linarith only [this]
                linarith only [hid, hnonpos, hpos]
              have hq_seg : q ∈ segment ℝ p0 c :=
                mem_segment_of_orient2_zero hbx.1 hq_le_c (hp0_lt_a.trans ha_c) (by
                  have hsc :=
                    orient2_collinear_scale hp0_lt_a.ne (orient2_self_outer p0 a) hc_on_p0a (q := q)
                  rw [hq_p0a, mul_zero] at hsc
                  exact (mul_eq_zero.mp hsc).resolve_left (sub_ne_zero.mpr hp0_lt_a.ne'))
              exact Or.inl (Or.inr (Or.inl hq_seg))
            · have hseg : q ∈ segment ℝ (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) :=
                mem_segment_of_orient2_zero hbx.1 hbx.2
                  (hch_mono (Fin.mk_lt_mk.mpr (by omega))) ht0
              refine Or.inl (Or.inl ((PolygonalPath.mem_pointSet_iff _ _).mpr
                (Or.inr ⟨⟨t.1, by omega⟩, ?_⟩)))
              simpa only [δl, hullPrefixPath_verts, Fin.val_castSucc, Fin.val_succ] using hseg
          · push Not at hnot_p4b
            have h0 : orient2 p4 b q = 0 := le_antisymm (hp4b_supp q hqP) hnot_p4b
            have hbx := hp4b_col q hqP' h0
            have hseg : q ∈ segment ℝ c b_end :=
              mem_segment_of_orient2_zero (hc_p4.trans hbx.1) hbx.2
                (hc_p4.trans_lt (hp4_lt_b.trans_le hb_le_end)) (by
                  have hsc := orient2_collinear_scale hp4_lt_b.ne hc_on_p4b hbend_on (q := q)
                  rw [h0, mul_zero] at hsc
                  exact (mul_eq_zero.mp hsc).resolve_left (sub_ne_zero.mpr hp4_lt_b.ne'))
            exact Or.inl (Or.inr (Or.inr hseg))
  · rw [PolygonalPath.cast_startPt, PolygonalPath.concat_startPt, PolygonalPath.concat_startPt,
      hullPrefixPath_startPt, hch0]
  · rw [PolygonalPath.cast_endPt, PolygonalPath.concat_endPt _ _ hraw_join, hrem_e]
  · rw [PolygonalPath.pointSet_cast, PolygonalPath.pointSet_concat _ _ hraw_join,
      PolygonalPath.pointSet_concat _ _ h1_join, pointSet_twoEdgePath]
    refine Set.union_subset (Set.union_subset ?_ (Set.union_subset
      ((convex_vStrip (l 0) (r 0)).segment_subset ⟨hlmin _ (hchP _), hrmax _ (hchP _)⟩
        ⟨(hla.trans ha_c).le, (hc_p4.trans_lt (hp4_lt_b.trans hbr)).le⟩)
      ((convex_vStrip (l 0) (r 0)).segment_subset
        ⟨(hla.trans ha_c).le, (hc_p4.trans_lt (hp4_lt_b.trans hbr)).le⟩
        ⟨(hla.trans (hab.trans_le hb_le_end)).le, hbend_r.le⟩)))
      (fun z hz ↦ (hrem_sub hz).1.1)
    intro z hz
    rcases pointSet_hullPrefixPath_subset ch (i1 - 1) (by omega) z hz with rfl | ⟨j, hseg⟩
    · exact ⟨hlmin _ (hchP _), hrmax _ (hchP _)⟩
    · exact (convex_vStrip (l 0) (r 0)).segment_subset ⟨hlmin _ (hchP _), hrmax _ (hchP _)⟩
        ⟨hlmin _ (hchP _), hrmax _ (hchP _)⟩ hseg
  · intro i hil
    have hinj := ((PolygonalPath.isNoncrossing_iff _).mp (hraw_nc.cast hm_eq)).1
    have hδ_end : δ.verts (Fin.last (m + 1)) = r := by
      rw [← PolygonalPath.endPt_eq, PolygonalPath.cast_endPt,
        PolygonalPath.concat_endPt _ _ hraw_join, hrem_e]
    have hne_r : δ.verts i ≠ r := fun h ↦ hil (hinj (h.trans hδ_end.symm))
    have hmem_range : δ.verts i ∈ Set.range δraw.verts := by
      rw [← PolygonalPath.range_verts_cast hm_eq]; exact ⟨i, rfl⟩
    rw [PolygonalPath.range_verts_concat _ _ hraw_join,
      PolygonalPath.range_verts_concat _ _ h1_join, range_verts_hullPrefixPath,
      range_verts_twoEdgePath, (PolygonalPath.isSpanning_iff _ _).mp hrem_sp] at hmem_range
    rcases hmem_range with (h0 | hmid) | hr'
    · rcases h0 with ⟨j, hj⟩
      rw [hj]; exact subset_lineInterHull _ (Finset.mem_erase.mpr
        ⟨fun h ↦ by
          have hlt : (ch ⟨j.1, by omega⟩) 0 < (ch (Fin.last k)) 0 :=
            hch_mono (Fin.mk_lt_mk.mpr (by omega))
          rw [hchlast] at hlt
          exact hlt.ne (congrArg (· 0) h), hchP _⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
      rcases hmid with h | h | h
      · exact h ▸ subset_lineInterHull _ hp0_er
      · exact h ▸ hc_hull
      · exact h ▸ subset_lineInterHull _ (hP'_sub_er hbendP')
    · simp only [Finset.mem_coe, Finset.mem_insert] at hr'
      rcases hr' with h | h | h
      · exact h ▸ subset_lineInterHull _ (hP'_sub_er hbendP')
      · exact (hne_r h).elim
      · exact subset_lineInterHull _ (hP'_sub_er (Finset.mem_filter.mp h).1)
  · intro i hi0 hil
    have hinj := ((PolygonalPath.isNoncrossing_iff _).mp (hraw_nc.cast hm_eq)).1
    have hδ0 : δ.verts 0 = l := by
      rw [← PolygonalPath.startPt_eq, PolygonalPath.cast_startPt, PolygonalPath.concat_startPt,
        PolygonalPath.concat_startPt, hullPrefixPath_startPt, hch0]
    have hδlast : δ.verts (Fin.last (m + 1)) = r := by
      rw [← PolygonalPath.endPt_eq, PolygonalPath.cast_endPt,
        PolygonalPath.concat_endPt _ _ hraw_join, hrem_e]
    have hne_l : δ.verts i ≠ l := fun h ↦ hi0 (hinj (h.trans hδ0.symm))
    have hne_r : δ.verts i ≠ r := fun h ↦ hil (hinj (h.trans hδlast.symm))
    have hmem_range : δ.verts i ∈ Set.range δraw.verts := by
      rw [← PolygonalPath.range_verts_cast hm_eq]; exact ⟨i, rfl⟩
    rw [PolygonalPath.range_verts_concat _ _ hraw_join,
      PolygonalPath.range_verts_concat _ _ h1_join, range_verts_hullPrefixPath,
      range_verts_twoEdgePath, (PolygonalPath.isSpanning_iff _ _).mp hrem_sp] at hmem_range
    rcases hmem_range with (h0 | hmid) | hr'
    · rcases h0 with ⟨j, hj⟩
      by_cases hj0 : j.1 = 0
      · exact (hne_l (by rw [hj]; convert hch0 using 2; exact Fin.ext hj0)).elim
      · have hq := hch_inner_P' j.1 (by omega) (by omega)
        exact ⟨δ.verts i, hj ▸ hq, δ.verts i, hj ▸ hq, le_rfl, le_rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
      rcases hmid with h | h | h
      · by_cases hi1_1 : i1 = 1
        · exact (hne_l (by rw [h]; convert hch0 using 2; exact Fin.ext (by simp; omega))).elim
        · have hq := hch_inner_P' (i1 - 1) (by omega) (by omega)
          exact ⟨δ.verts i, h ▸ hq, δ.verts i, h ▸ hq, le_rfl, le_rfl⟩
      · exact h ▸ ⟨a, haP', p4, hp4P', ha_c.le, hc_p4⟩
      · exact h ▸ ⟨b_end, hbendP', b_end, hbendP', le_rfl, le_rfl⟩
    · simp only [Finset.mem_coe, Finset.mem_insert] at hr'
      rcases hr' with h | h | h
      · exact h ▸ ⟨b_end, hbendP', b_end, hbendP', le_rfl, le_rfl⟩
      · exact (hne_r h).elim
      · exact ⟨δ.verts i, (Finset.mem_filter.mp h).1, δ.verts i, (Finset.mem_filter.mp h).1,
          le_rfl, le_rfl⟩
  · have h2 : δ.verts (Fin.last m).castSucc = δ_rem.verts (Fin.last P_rem.card).castSucc := by
      rw [PolygonalPath.cast_verts,
        PolygonalPath.concat_verts_ge _ _ hraw_join _ (by simp)]
      congr 1; exact Fin.ext (by simp)
    rw [h2]
    rcases Finset.mem_insert.mp (spanning_second_and_penult hrem_nc hrem_sp hrem_s hrem_e).2 with
      h | h
    · exact hP'_sub_er (h ▸ hbendP')
    · exact hP'_sub_er (Finset.mem_filter.mp h).1

/-- Core collinear solver assuming both endpoints `l₀, r₀` lie strictly below `ℓ(a₀, b₀)`. -/
private lemma collinear_case_both_below {P₀ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdx₀ : DistinctX P₀) (_hcard₀ : 23 ≤ P₀.card)
    {l₀ r₀ a₀ mid₀ b₀ : EuclideanSpace ℝ (Fin 2)}
    (hl₀ : l₀ ∈ P₀) (hr₀ : r₀ ∈ P₀)
    (hlmin₀ : ∀ q ∈ P₀, l₀ 0 ≤ q 0) (hrmax₀ : ∀ q ∈ P₀, q 0 ≤ r₀ 0)
    (ha₀ : a₀ ∈ (P₀.erase l₀).erase r₀) (hmid₀ : mid₀ ∈ (P₀.erase l₀).erase r₀)
    (hb₀ : b₀ ∈ (P₀.erase l₀).erase r₀)
    (ham₀ : a₀ 0 < mid₀ 0) (hmb₀ : mid₀ 0 < b₀ 0) (hmid_on₀ : orient2 a₀ b₀ mid₀ = 0)
    (hcol₀ : ∀ q ∈ (P₀.erase l₀).erase r₀, orient2 a₀ b₀ q = 0 → a₀ 0 ≤ q 0 ∧ q 0 ≤ b₀ 0)
    (hl_lt₀ : orient2 a₀ b₀ l₀ < 0) (hr_lt₀ : orient2 a₀ b₀ r₀ < 0) :
    ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
      2 ≤ m ∧ m + 1 ≤ P₀.card - 2 ∧
      δ.IsNoncrossing ∧ δ.Covers P₀ ∧ δ.startPt = l₀ ∧ δ.endPt = r₀ ∧
      δ.pointSet ⊆ vStrip (l₀ 0) (r₀ 0) ∧
      (∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → δ.verts i ∈ lineInterHull (P₀.erase r₀)) ∧
      (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
        ∃ q₁ ∈ (P₀.erase l₀).erase r₀, ∃ q₂ ∈ (P₀.erase l₀).erase r₀,
          q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
      δ.verts (Fin.last m).castSucc ∈ P₀.erase r₀ := by
  classical
  let P₀' := (P₀.erase l₀).erase r₀
  have hP₀'_sub : P₀' ⊆ P₀ := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hP₀'_sub_er : P₀' ⊆ P₀.erase r₀ := fun q hq ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2⟩
  let U := P₀'.filter (fun q ↦ 0 < orient2 a₀ b₀ q)
  by_cases hU : U.Nonempty
  · have hl₀_lt_r₀ : l₀ 0 < r₀ 0 := by
      have h1 : l₀ 0 < a₀ 0 := lt_of_le_of_ne (hlmin₀ a₀ (hP₀'_sub ha₀))
        (hdx₀.ne_x (hP₀'_sub ha₀) hl₀ (Finset.mem_erase.mp (Finset.mem_erase.mp ha₀).2).1).symm
      have h2 : b₀ 0 < r₀ 0 := lt_of_le_of_ne (hrmax₀ b₀ (hP₀'_sub hb₀))
        (hdx₀.ne_x (hP₀'_sub hb₀) hr₀ (Finset.mem_erase.mp hb₀).1)
      linarith
    have hl₀_ne_r₀ : l₀ ≠ r₀ := fun h ↦ hl₀_lt_r₀.ne (congrArg (· 0) h)
    obtain ⟨k, ch, hk1, hch0, hchlast, hchP, hch_mono, hch_cap, hch_below, hch_col, _⟩ :=
      exists_upperHullChain hdx₀ hl₀ hr₀ hl₀_lt_r₀ hlmin₀ hrmax₀
    have hex_pos : ∃ i : Fin (k + 1), 0 < orient2 a₀ b₀ (ch i) := by
      obtain ⟨u₀, hu₀U⟩ := hU
      obtain ⟨hu₀P', hu₀pos⟩ := Finset.mem_filter.mp hu₀U
      let Lidx := Finset.univ.filter (fun i : Fin (k + 1) ↦ (ch i) 0 ≤ u₀ 0)
      have h0L : (0 : Fin (k + 1)) ∈ Lidx :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch0 ▸ hlmin₀ u₀ (hP₀'_sub hu₀P')⟩
      obtain ⟨j, hjL, hjmax⟩ := Finset.exists_max_image Lidx (fun i : Fin (k + 1) ↦ i.1) ⟨0, h0L⟩
      have hj_le : (ch j) 0 ≤ u₀ 0 := (Finset.mem_filter.mp hjL).2
      have hu₀_lt_r : u₀ 0 < r₀ 0 := lt_of_le_of_ne (hrmax₀ u₀ (hP₀'_sub hu₀P'))
        (hdx₀.ne_x (hP₀'_sub hu₀P') hr₀ (Finset.mem_erase.mp hu₀P').1)
      have hj_lt_k : j.1 < k := by
        by_contra hge
        have hjeq : j = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
        rw [hjeq, hchlast] at hj_le; linarith
      have hj1_gt : u₀ 0 < (ch ⟨j.1 + 1, by omega⟩) 0 := by
        by_contra hle; push Not at hle
        have hmem : (⟨j.1 + 1, by omega⟩ : Fin (k + 1)) ∈ Lidx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have := hjmax _ hmem; dsimp only at this; omega
      by_contra hall; push Not at hall
      have h1 : orient2 a₀ b₀ (ch j) ≤ 0 := hall j
      have h2 : orient2 a₀ b₀ (ch ⟨j.1 + 1, by omega⟩) ≤ 0 := hall ⟨j.1 + 1, by omega⟩
      have hbel : orient2 (ch j) (ch ⟨j.1 + 1, by omega⟩) u₀ ≤ 0 := by
        have h := hch_below ⟨j.1, hj_lt_k⟩ u₀ (hP₀'_sub hu₀P')
        have e0 : (⟨j.1, hj_lt_k⟩ : Fin k).castSucc = j := Fin.ext rfl
        rwa [e0] at h
      have hdx_pos : 0 < (ch ⟨j.1 + 1, by omega⟩) 0 - (ch j) 0 :=
        sub_pos.mpr (hj_le.trans_lt hj1_gt)
      have hid : ((ch ⟨j.1 + 1, by omega⟩) 0 - (ch j) 0) * orient2 a₀ b₀ u₀ =
          (b₀ 0 - a₀ 0) * orient2 (ch j) (ch ⟨j.1 + 1, by omega⟩) u₀ +
          ((ch ⟨j.1 + 1, by omega⟩) 0 - u₀ 0) * orient2 a₀ b₀ (ch j) +
          (u₀ 0 - (ch j) 0) * orient2 a₀ b₀ (ch ⟨j.1 + 1, by omega⟩) := by
        simp only [orient2_eq]; ring
      have hab₀ : 0 < b₀ 0 - a₀ 0 := sub_pos.mpr (ham₀.trans hmb₀)
      have hp0 := mul_pos hdx_pos hu₀pos
      have hn1 := mul_nonpos_of_nonneg_of_nonpos hab₀.le hbel
      have hn2 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hj1_gt).le h1
      have hn3 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hj_le) h2
      linarith only [hid, hp0, hn1, hn2, hn3]
    let AboveEq := Finset.univ.filter (fun i : Fin (k + 1) ↦ 0 ≤ orient2 a₀ b₀ (ch i))
    have hAEne : AboveEq.Nonempty := by
      rcases hex_pos with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.le⟩⟩
    obtain ⟨i1, hi1AE, hi1min⟩ :=
      Finset.exists_min_image AboveEq (fun i : Fin (k + 1) ↦ i.1) hAEne
    obtain ⟨j2, hj2AE, hj2max⟩ :=
      Finset.exists_max_image AboveEq (fun i : Fin (k + 1) ↦ i.1) hAEne
    have hi1_ge0 : 0 ≤ orient2 a₀ b₀ (ch i1) := (Finset.mem_filter.mp hi1AE).2
    have hj2_ge0 : 0 ≤ orient2 a₀ b₀ (ch j2) := (Finset.mem_filter.mp hj2AE).2
    have hi1_pos : 1 ≤ i1.1 := by
      by_contra h0
      have : i1 = 0 := Fin.ext (by change i1.1 = 0; omega)
      rw [this, hch0] at hi1_ge0; linarith
    have hj2_lt : j2.1 < k := by
      by_contra hge
      have : j2 = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
      rw [this, hchlast] at hj2_ge0; linarith
    have hi1_le_j2 : i1.1 ≤ j2.1 := hi1min j2 hj2AE
    have hprev_lt : ∀ j : ℕ, (hj : j < i1.1) → orient2 a₀ b₀ (ch ⟨j, by omega⟩) < 0 := by
      intro j hj
      by_contra hge; push Not at hge
      have := hi1min ⟨j, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      dsimp only at this; omega
    have hnext_lt : ∀ j : ℕ, (hj : j2.1 < j) → (hjk : j ≤ k) →
        orient2 a₀ b₀ (ch ⟨j, by omega⟩) < 0 := by
      intro j hj hjk
      by_contra hge; push Not at hge
      have := hj2max ⟨j, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      dsimp only at this; omega
    have wrap_cross : ∀ (res : ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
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
    -- Subcase 1 (left): `0 < orient2 a₀ b₀ (ch i1) ∧ orient2 (ch (i1-1)) (ch i1) a₀ < 0`.
    by_cases hL : 0 < orient2 a₀ b₀ (ch i1) ∧
        orient2 (ch ⟨i1.1 - 1, by omega⟩) (ch i1) a₀ < 0
    · exact wrap_cross (collinear_case_hull_cross hdx₀ hl₀ hr₀ hlmin₀ hrmax₀ ha₀ hmid₀ hb₀
        ham₀ hmb₀ hmid_on₀ hcol₀ hl_lt₀ hr_lt₀ hch0 hchlast hchP hch_mono hch_cap hch_below
        hch_col hi1_pos (by omega) hprev_lt hL.1 hL.2)
    · -- Subcase 1 (right, via `reflectX`).
      by_cases hR : 0 < orient2 a₀ b₀ (ch j2) ∧
          orient2 (ch j2) (ch ⟨j2.1 + 1, by omega⟩) b₀ < 0
      · let P₁ := P₀.image reflectX
        have hP₁'eq : ((P₁.erase (reflectX r₀)).erase (reflectX l₀)) = P₀'.image reflectX := by
          ext z; simp only [P₁, P₀', Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro ⟨hzl, hzr, ⟨z', hz', rfl⟩⟩
            exact ⟨z', ⟨fun h ↦ hzr (congrArg reflectX h), fun h ↦ hzl (congrArg reflectX h),
              hz'⟩, rfl⟩
          · rintro ⟨z', ⟨hzr, hzl, hz'⟩, rfl⟩
            exact ⟨fun h ↦ hzl (reflectX.injective h), fun h ↦ hzr (reflectX.injective h), ⟨z',
              hz', rfl⟩⟩
        have hdx₁ : DistinctX P₁ := by
          rw [distinctX_iff]; intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
          simp only [reflectX_apply_zero, ne_eq, neg_inj]
          exact hdx₀.ne_x hx' hy' (fun h ↦ hxy (congrArg reflectX h))
        let ch_rev : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦ reflectX (ch i.rev)
        have hch_rev_mono : StrictMono (fun i ↦ (ch_rev i) 0) := by
          intro i j hij; simp only [ch_rev, reflectX_apply_zero]
          linarith [hch_mono (Fin.rev_lt_rev.mpr hij)]
        have hch_rev_cap : IsCapSeq ch_rev := by
          rw [isCapSeq_iff]; refine ⟨hch_rev_mono, fun i hi ↦ ?_⟩
          have h1 := hch_cap.slope_lt (k - 2 - i) (by omega)
          have hsl_rx : ∀ u v : EuclideanSpace ℝ (Fin 2),
              slope (reflectX u) (reflectX v) = -slope u v := fun u v ↦ by
            simp only [slope_eq, reflectX_apply_zero, reflectX_apply_one]
            rw [show -v 0 - -u 0 = -(v 0 - u 0) by ring, div_neg]
          have e0 : (⟨i, by omega⟩ : Fin (k + 1)).rev = ⟨k - i, by omega⟩ :=
            Fin.ext (by simp [Fin.val_rev])
          have e1 : (⟨i + 1, by omega⟩ : Fin (k + 1)).rev = ⟨k - 1 - i, by omega⟩ :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          have e2 : (⟨i + 2, hi⟩ : Fin (k + 1)).rev = ⟨k - 2 - i, by omega⟩ :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          simp only [ch_rev, e0, e1, e2, hsl_rx]
          rw [slope_comm (ch ⟨k - i, by omega⟩), slope_comm (ch ⟨k - 1 - i, by omega⟩)]
          have f1 : (⟨k - 2 - i + 1, by omega⟩ : Fin (k + 1)) = ⟨k - 1 - i, by omega⟩ :=
            Fin.ext (by simp; omega)
          have f2 : (⟨k - 2 - i + 2, by omega⟩ : Fin (k + 1)) = ⟨k - i, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [f1, f2] at h1; linarith
        have hch_rev_below : ∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P₁ →
            orient2 (ch_rev i.castSucc) (ch_rev i.succ) q ≤ 0 := by
          intro i q hq; rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
          have h := hch_below ⟨k - 1 - i.1, by omega⟩ z hz
          have e0 : i.castSucc.rev = (⟨k - 1 - i.1, by omega⟩ : Fin k).succ :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          have e1 : i.succ.rev = (⟨k - 1 - i.1, by omega⟩ : Fin k).castSucc :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          dsimp only [ch_rev]; rw [e0, e1, orient2_reflectX, orient2_swap_ab]; linarith
        have hch_rev_col : ∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P₁ →
            orient2 (ch_rev i.castSucc) (ch_rev i.succ) q = 0 →
            (ch_rev i.castSucc) 0 ≤ q 0 ∧ q 0 ≤ (ch_rev i.succ) 0 := by
          intro i q hq hor; rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
          have e0 : i.castSucc.rev = (⟨k - 1 - i.1, by omega⟩ : Fin k).succ :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          have e1 : i.succ.rev = (⟨k - 1 - i.1, by omega⟩ : Fin k).castSucc :=
            Fin.ext (by simp [Fin.val_rev]; omega)
          dsimp only [ch_rev] at hor; rw [e0, e1, orient2_reflectX, orient2_swap_ab] at hor
          have hb := hch_col ⟨k - 1 - i.1, by omega⟩ z hz (by linarith)
          simp only [ch_rev, e0, e1, reflectX_apply_zero]; exact ⟨by linarith, by linarith⟩
        have hcol_rx := collinear_case_hull_cross hdx₁ (Finset.mem_image_of_mem _ hr₀)
          (Finset.mem_image_of_mem _ hl₀)
          (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
                         simp only [reflectX_apply_zero]; linarith [hrmax₀ z hz])
          (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
                         simp only [reflectX_apply_zero]; linarith [hlmin₀ z hz])
          (hP₁'eq ▸ Finset.mem_image_of_mem _ hb₀)
          (hP₁'eq ▸ Finset.mem_image_of_mem _ hmid₀)
          (hP₁'eq ▸ Finset.mem_image_of_mem _ ha₀)
          (by simp only [reflectX_apply_zero]; linarith)
          (by simp only [reflectX_apply_zero]; linarith)
          (by rw [orient2_reflectX, orient2_swap_ab]; linarith)
          (fun q hq hor ↦ by
            rw [hP₁'eq] at hq; rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
            rw [orient2_reflectX, orient2_swap_ab] at hor
            have hb := hcol₀ z hz (by linarith)
            simp only [reflectX_apply_zero]; exact ⟨by linarith, by linarith⟩)
          (by rw [orient2_reflectX, orient2_swap_ab]; linarith)
          (by rw [orient2_reflectX, orient2_swap_ab]; linarith)
          (by simp [hchlast]) (by simp [hch0])
          (fun i ↦ Finset.mem_image_of_mem _ (hchP _))
          hch_rev_mono hch_rev_cap hch_rev_below hch_rev_col
          (i1 := k - j2.1) (by omega) (by omega)
          (fun j hj ↦ by
            have e : (⟨j, by omega⟩ : Fin (k + 1)).rev = ⟨k - j, by omega⟩ :=
              Fin.ext (by simp [Fin.val_rev])
            rw [e, orient2_reflectX, orient2_swap_ab]
            linarith [hnext_lt (k - j) (by omega) (by omega)])
          (by
            have e : (⟨k - j2.1, by omega⟩ : Fin (k + 1)).rev = j2 :=
              Fin.ext (by simp [Fin.val_rev]; omega)
            rw [e, orient2_reflectX, orient2_swap_ab]; linarith [hR.1])
          (by
            have e0 : (⟨k - j2.1 - 1, by omega⟩ : Fin (k + 1)).rev = ⟨j2.1 + 1, by omega⟩ :=
              Fin.ext (by simp [Fin.val_rev]; omega)
            have e1 : (⟨k - j2.1, by omega⟩ : Fin (k + 1)).rev = j2 :=
              Fin.ext (by simp [Fin.val_rev]; omega)
            rw [e0, e1, orient2_reflectX, orient2_swap_ab]; linarith [hR.2])
        rcases hcol_rx with ⟨m, δ', hm, hlen', hnc', hcov', hs', he', hsub', hint', hsec', _⟩
        let δ := (δ'.map reflectX.toAffineEquiv.toAffineMap).reverse
        have hcard_eq : P₁.card = P₀.card := Finset.card_image_of_injective _ reflectX.injective
        refine ⟨m, δ, hm, hcard_eq ▸ hlen',
          (hnc'.map_affine reflectX.toAffineEquiv.toAffineMap reflectX.injective).reverse,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [PolygonalPath.covers_iff, PolygonalPath.pointSet_reverse,
            PolygonalPath.pointSet_map_affine reflectX.toAffineEquiv.toAffineMap]
          intro q hq
          exact ⟨reflectX q,
            (PolygonalPath.covers_iff _ _).mp hcov' (Finset.mem_image_of_mem _ hq),
            reflectX_reflectX q⟩
        · simp [δ, he']
        · simp [δ, hs']
        · rw [PolygonalPath.pointSet_reverse,
            PolygonalPath.pointSet_map_affine reflectX.toAffineEquiv.toAffineMap]
          rintro _ ⟨z, hz, rfl⟩
          have hzv := hsub' hz
          simp only [mem_vStrip_iff, reflectX_apply_zero] at hzv ⊢
          have hrx : (reflectX.toAffineEquiv.toAffineMap z) 0 = -z 0 := reflectX_apply_zero z
          exact ⟨by linarith only [hzv.2, hrx], by linarith only [hzv.1, hrx]⟩
        · intro i hil
          by_cases hi0 : i = 0
          · subst hi0
            rw [← PolygonalPath.startPt_eq, show δ.startPt = l₀ by simp [δ, he']]
            exact subset_lineInterHull _ (Finset.mem_erase.mpr ⟨hl₀_ne_r₀, hl₀⟩)
          · have hirev0 : i.rev ≠ 0 := fun h ↦
              hil (by have := congrArg Fin.rev h; simpa using this)
            have hirevl : i.rev ≠ Fin.last (m + 1) := fun h ↦
              hi0 (by have := congrArg Fin.rev h; simpa using this)
            have hv := (hint' i.rev hirev0 hirevl).1
            rw [hP₁'eq, ← image_reflectX_lineInterHull] at hv
            rcases hv with ⟨z, hz, hzeq⟩
            have hveq : δ.verts i = z := by
              rw [show δ.verts i = reflectX (δ'.verts i.rev) from by
                simp only [δ, PolygonalPath.reverse_verts, PolygonalPath.map_verts]
                rfl, ← hzeq, reflectX_reflectX]
            rw [hveq]; exact lineInterHull_mono hP₀'_sub_er hz
        · intro i hi0 hil
          have hirev0 : i.rev ≠ 0 := fun h ↦ hil (by have := congrArg Fin.rev h; simpa using this)
          have hirevl : i.rev ≠ Fin.last (m + 1) := fun h ↦
            hi0 (by have := congrArg Fin.rev h; simpa using this)
          obtain ⟨q₁', hq₁', q₂', hq₂', h1, h2⟩ := (hint' i.rev hirev0 hirevl).2
          rw [hP₁'eq] at hq₁' hq₂'
          rcases Finset.mem_image.mp hq₁' with ⟨q₁, hq₁, rfl⟩
          rcases Finset.mem_image.mp hq₂' with ⟨q₂, hq₂, rfl⟩
          refine ⟨q₂, hq₂, q₁, hq₁, ?_, ?_⟩
          · rw [show δ.verts i = reflectX (δ'.verts i.rev) from by
              simp only [δ, PolygonalPath.reverse_verts, PolygonalPath.map_verts]; rfl]
            simp only [reflectX_apply_zero] at h2 ⊢; linarith only [h2]
          · rw [show δ.verts i = reflectX (δ'.verts i.rev) from by
              simp only [δ, PolygonalPath.reverse_verts, PolygonalPath.map_verts]; rfl]
            simp only [reflectX_apply_zero] at h1 ⊢; linarith only [h1]
        · have hrev : ((Fin.last m).castSucc : Fin (m + 2)).rev = ⟨1, by omega⟩ :=
            Fin.ext (by simp [Fin.val_rev])
          rw [show δ.verts (Fin.last m).castSucc =
              reflectX (δ'.verts ((Fin.last m).castSucc : Fin (m + 2)).rev) from by
            simp only [δ, PolygonalPath.reverse_verts, PolygonalPath.map_verts]; rfl]
          rw [hrev]; rw [hP₁'eq] at hsec'
          rcases Finset.mem_image.mp hsec' with ⟨z, hz, hzeq⟩
          rw [← hzeq, reflectX_reflectX]; exact hP₀'_sub_er hz
      · -- Subcase 2 (`collinear_case_supporting_cap`): both left and right hit `a₀` and `b₀`.
        have ha_on_edge : orient2 (ch ⟨i1.1 - 1, by omega⟩) (ch i1) a₀ = 0 := by
          have hle : orient2 (ch ⟨i1.1 - 1, by omega⟩) (ch i1) a₀ ≤ 0 := by
            have h := hch_below ⟨i1.1 - 1, by omega⟩ a₀ (hP₀'_sub ha₀)
            have e1 : (⟨i1.1 - 1, by omega⟩ : Fin k).succ = i1 := Fin.ext (by simp; omega)
            rwa [e1] at h
          rcases eq_or_lt_of_le hi1_ge0 with hi1_0 | hi1_pos'
          · have hchi1_P' : ch i1 ∈ P₀' := Finset.mem_erase.mpr
              ⟨fun h ↦ by rw [h] at hi1_0; linarith,
               Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hi1_0; linarith, hchP _⟩⟩
            have hbx := hcol₀ (ch i1) hchi1_P' hi1_0.symm
            rcases eq_or_lt_of_le hbx.1 with heq | hlt
            · have ha_eq : ch i1 = a₀ := by
                by_contra hne; exact hdx₀.ne_x (hchP _) (hP₀'_sub ha₀) hne heq.symm
              rw [ha_eq, orient2_self_right]
            · exfalso
              have hp0_lt : orient2 a₀ b₀ (ch ⟨i1.1 - 1, by omega⟩) < 0 :=
                hprev_lt (i1.1 - 1) (by omega)
              have hsc := orient2_collinear_scale (ham₀.trans hmb₀).ne (orient2_self_outer a₀ b₀)
                hi1_0.symm (q := ch ⟨i1.1 - 1, by omega⟩)
              have hrot : orient2 (ch ⟨i1.1 - 1, by omega⟩) (ch i1) a₀ =
                  -orient2 a₀ (ch i1) (ch ⟨i1.1 - 1, by omega⟩) := by
                simp only [orient2_eq]; ring
              have hpos_r := mul_pos (sub_pos.mpr hlt) (neg_pos.mpr hp0_lt)
              have hnonpos_l :=
                mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (ham₀.trans hmb₀)).le hle
              rw [hrot] at hnonpos_l
              linarith only [hsc, hpos_r, hnonpos_l]
          · have hge : 0 ≤ orient2 (ch ⟨i1.1 - 1, by omega⟩) (ch i1) a₀ := by
              by_contra hlt; push Not at hlt; exact hL ⟨hi1_pos', hlt⟩
            exact le_antisymm hle hge
        have hex_p4 : ∃ p4 ∈ P₀', ∃ b_end ∈ P₀', 0 < orient2 a₀ b₀ p4 ∧ p4 0 < b₀ 0 ∧
            b₀ 0 ≤ b_end 0 ∧ orient2 p4 b₀ b_end = 0 ∧
            (∀ q ∈ P₀, orient2 p4 b₀ q ≤ 0) ∧
            (∀ q ∈ P₀', orient2 p4 b₀ q = 0 → p4 0 ≤ q 0 ∧ q 0 ≤ b_end 0) := by
          rcases eq_or_lt_of_le hj2_ge0 with hj2_0 | hj2_pos
          · have hchj2_P' : ch j2 ∈ P₀' := Finset.mem_erase.mpr
              ⟨fun h ↦ by rw [h] at hj2_0; linarith,
               Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hj2_0; linarith, hchP _⟩⟩
            have hbx := hcol₀ (ch j2) hchj2_P' hj2_0.symm
            have hchj2_eq_b : ch j2 = b₀ := by
              rcases eq_or_lt_of_le hbx.2 with heq | hlt
              · by_contra hne; exact hdx₀.ne_x (hchP _) (hP₀'_sub hb₀) hne heq
              · exfalso
                have hqr_lt := hnext_lt (j2.1 + 1) (by omega) (by omega)
                have hle : orient2 (ch j2) (ch ⟨j2.1 + 1, by omega⟩) b₀ ≤ 0 :=
                  hch_below ⟨j2.1, hj2_lt⟩ b₀ (hP₀'_sub hb₀)
                have hsc := orient2_collinear_scale (ham₀.trans hmb₀).ne hj2_0.symm
                  (orient2_self_right a₀ b₀) (q := ch ⟨j2.1 + 1, by omega⟩)
                have hrot : orient2 (ch j2) (ch ⟨j2.1 + 1, by omega⟩) b₀ =
                    -orient2 (ch j2) b₀ (ch ⟨j2.1 + 1, by omega⟩) :=
                  orient2_swap_bc _ _ _
                have hpos_r := mul_pos (sub_pos.mpr hlt) (neg_pos.mpr hqr_lt)
                have hnonpos_l :=
                  mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (ham₀.trans hmb₀)).le hle
                rw [hrot] at hnonpos_l
                linarith only [hsc, hpos_r, hnonpos_l]
            have hj2_pos_idx : 1 ≤ j2.1 := by omega
            let p4 := ch ⟨j2.1 - 1, by omega⟩
            have hp4_lt_b : p4 0 < b₀ 0 :=
              hchj2_eq_b ▸ hch_mono (Fin.mk_lt_mk.mpr (by omega : j2.1 - 1 < j2.1))
            have hp4_ab : 0 < orient2 a₀ b₀ p4 := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with h0 | hneg
              · obtain ⟨u₀, hu₀U⟩ := hU
                obtain ⟨hu₀P', hu₀pos⟩ := Finset.mem_filter.mp hu₀U
                have hbel : orient2 p4 b₀ u₀ ≤ 0 := by
                  have h := hch_below ⟨j2.1 - 1, by omega⟩ u₀ (hP₀'_sub hu₀P')
                  have e1 : (⟨j2.1 - 1, by omega⟩ : Fin k).succ = j2 := Fin.ext (by simp; omega)
                  rwa [e1, hchj2_eq_b] at h
                have hsc :=
                  orient2_collinear_scale (ham₀.trans hmb₀).ne h0 (orient2_self_right a₀ b₀)
                    (q := u₀)
                have hpos_r := mul_pos (sub_pos.mpr hp4_lt_b) hu₀pos
                have hnonpos_l :=
                  mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (ham₀.trans hmb₀)).le hbel
                linarith only [hsc, hpos_r, hnonpos_l]
              · obtain ⟨i, hi_pos⟩ := hex_pos
                have hi_lt : i.1 < j2.1 := by
                  have hle' := hj2max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos.le⟩)
                  rcases eq_or_lt_of_le hle' with heq | hlt
                  · exfalso; have : i = j2 := Fin.ext heq; rw [this] at hi_pos; linarith
                  · exact hlt
                have hbel : orient2 p4 b₀ (ch i) ≤ 0 := by
                  have h := hch_below ⟨j2.1 - 1, by omega⟩ (ch i) (hchP i)
                  have e1 : (⟨j2.1 - 1, by omega⟩ : Fin k).succ = j2 := Fin.ext (by simp; omega)
                  rwa [e1, hchj2_eq_b] at h
                have hi_lt_b : (ch i) 0 < b₀ 0 := hchj2_eq_b ▸ hch_mono (Fin.mk_lt_mk.mpr hi_lt)
                have hid : (b₀ 0 - a₀ 0) * orient2 p4 b₀ (ch i) =
                    (b₀ 0 - p4 0) * orient2 a₀ b₀ (ch i) +
                    (b₀ 0 - (ch i) 0) * (-orient2 a₀ b₀ p4) := by
                  simp only [orient2_eq]; ring
                have hpos1 := mul_pos (sub_pos.mpr hp4_lt_b) hi_pos
                have hpos2 := mul_pos (sub_pos.mpr hi_lt_b) (neg_pos.mpr hneg)
                have hnonpos :=
                  mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (ham₀.trans hmb₀)).le hbel
                linarith only [hid, hpos1, hpos2, hnonpos]
            have hp4_P' : p4 ∈ P₀' := Finset.mem_erase.mpr
              ⟨fun h ↦ by rw [h] at hp4_ab; linarith,
               Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hp4_ab; linarith, hchP _⟩⟩
            refine ⟨p4, hp4_P', b₀, hb₀, hp4_ab, hp4_lt_b, le_rfl, orient2_self_right _ _,
              fun q hq ↦ ?_, fun q hq hor ↦ ?_⟩
            · have h := hch_below ⟨j2.1 - 1, by omega⟩ q hq
              have e1 : (⟨j2.1 - 1, by omega⟩ : Fin k).succ = j2 := Fin.ext (by simp; omega)
              rwa [e1, hchj2_eq_b] at h
            · have h := hch_col ⟨j2.1 - 1, by omega⟩ q (hP₀'_sub hq) (by
                have e1 : (⟨j2.1 - 1, by omega⟩ : Fin k).succ = j2 := Fin.ext (by simp; omega)
                rwa [e1, hchj2_eq_b])
              have e1 : (⟨j2.1 - 1, by omega⟩ : Fin k).succ = j2 := Fin.ext (by simp; omega)
              rwa [e1, hchj2_eq_b] at h
          · have hb_on : orient2 (ch j2) (ch ⟨j2.1 + 1, by omega⟩) b₀ = 0 := by
              have hle : orient2 (ch j2) (ch ⟨j2.1 + 1, by omega⟩) b₀ ≤ 0 :=
                hch_below ⟨j2.1, hj2_lt⟩ b₀ (hP₀'_sub hb₀)
              have hge : 0 ≤ orient2 (ch j2) (ch ⟨j2.1 + 1, by omega⟩) b₀ := by
                by_contra hlt; push Not at hlt; exact hR ⟨hj2_pos, hlt⟩
              exact le_antisymm hle hge
            have hb_bx := hch_col ⟨j2.1, hj2_lt⟩ b₀ (hP₀'_sub hb₀) hb_on
            have hp4_lt_b : (ch j2) 0 < b₀ 0 := lt_of_le_of_ne hb_bx.1 (fun h ↦ by
              have heq : ch j2 = b₀ := by
                by_contra hne; exact hdx₀.ne_x (hchP _) (hP₀'_sub hb₀) hne h
              rw [heq, orient2_self_right] at hj2_pos; exact lt_irrefl 0 hj2_pos)
            have hj2_lt_next : (ch j2) 0 < (ch ⟨j2.1 + 1, by omega⟩) 0 :=
              hch_mono (Fin.mk_lt_mk.mpr (by omega))
            have hsc_r : ∀ q : EuclideanSpace ℝ (Fin 2),
                ((ch ⟨j2.1 + 1, by omega⟩) 0 - (ch j2) 0) * orient2 (ch j2) b₀ q =
                  (b₀ 0 - (ch j2) 0) * orient2 (ch j2) (ch ⟨j2.1 + 1, by omega⟩) q := fun q ↦
              orient2_collinear_scale hj2_lt_next.ne (orient2_self_outer _ _) hb_on
            have hp4_P' : ch j2 ∈ P₀' := Finset.mem_erase.mpr
              ⟨fun h ↦ by rw [h] at hj2_pos; linarith,
               Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hj2_pos; linarith, hchP _⟩⟩
            let Rline := P₀'.filter (fun q ↦ orient2 (ch j2) b₀ q = 0)
            have hb_Rline : b₀ ∈ Rline := Finset.mem_filter.mpr ⟨hb₀, orient2_self_right _ _⟩
            obtain ⟨b_end, hbend_R, hbend_max⟩ :=
              Finset.exists_max_image Rline (fun w ↦ w 0) ⟨b₀, hb_Rline⟩
            obtain ⟨hbendP', hbend_on⟩ := Finset.mem_filter.mp hbend_R
            refine ⟨ch j2, hp4_P', b_end, hbendP', hj2_pos, hp4_lt_b,
              hbend_max b₀ hb_Rline, hbend_on, fun q hq ↦ ?_, fun q hq hor ↦ ?_⟩
            · have hle := hch_below ⟨j2.1, hj2_lt⟩ q hq
              have e0 : (⟨j2.1, hj2_lt⟩ : Fin k).castSucc = j2 := Fin.ext rfl
              have e1 : (⟨j2.1, hj2_lt⟩ : Fin k).succ = ⟨j2.1 + 1, by omega⟩ := Fin.ext rfl
              rw [e0, e1] at hle
              have hsc := hsc_r q
              have hnonpos := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hp4_lt_b).le hle
              by_contra hgt; push Not at hgt
              have hpos := mul_pos (sub_pos.mpr hj2_lt_next) hgt
              linarith only [hsc, hnonpos, hpos]
            · have h0 : orient2 (ch j2) (ch ⟨j2.1 + 1, by omega⟩) q = 0 := by
                have hsc := hsc_r q; rw [hor, mul_zero] at hsc
                exact (mul_eq_zero.mp hsc.symm).resolve_left (sub_ne_zero.mpr hp4_lt_b.ne')
              have hqx := hch_col ⟨j2.1, hj2_lt⟩ q (hP₀'_sub hq) h0
              exact ⟨hqx.1, hbend_max q (Finset.mem_filter.mpr ⟨hq, hor⟩)⟩
        obtain ⟨p4, hp4P', b_end, hbendP', hp4_ab, hp4_lt_b, hb_le_end, hbend_on, hp4b_supp,
          hp4b_col⟩ := hex_p4
        exact collinear_case_supporting_cap hdx₀ hl₀ hr₀ hlmin₀ hrmax₀ ha₀ hmid₀ hb₀ hp4P'
          hbendP' ham₀ hmb₀ hmid_on₀ hp4_ab hp4_lt_b hb_le_end hbend_on hp4b_supp hp4b_col
          hch0 hchlast hchP hch_mono hch_cap hch_below hch_col hi1_pos (by omega) hprev_lt
          ha_on_edge
  · have hno_ab : ∀ q ∈ P₀', orient2 a₀ b₀ q ≤ 0 := fun q hq ↦ by
      by_contra hgt; push Not at hgt; exact hU ⟨q, Finset.mem_filter.mpr ⟨hq, hgt⟩⟩
    exact collinear_case_no_above hdx₀ hl₀ hr₀ hlmin₀ hrmax₀ ha₀ hmid₀ hb₀ ham₀ hmb₀ hmid_on₀
      hcol₀ hl_lt₀ hr_lt₀ hno_ab

end CollinearSubcases

/-! ### Main Collinear Theorem for Lemma 2 -/

section CollinearMain

/-- **Collinear Case of Lemma 2 (`\label{27-lemma}`, `main.tex:278-283`)**:
Whenever `P' = (P.erase l).erase r` contains three collinear points, constructs a noncrossing
covering path `δ` with `m + 1 ≤ P.card - 2` edges (`2 ≤ m`) satisfying the same strip,
`lineInterHull`, `x`-sandwiching, and penultimate-vertex invariants as `covering_path_23_gp`. -/
theorem covering_path_23_collinear {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdx : DistinctX P) (hcard : 23 ≤ P.card)
    {l r : EuclideanSpace ℝ (Fin 2)} (hlP : l ∈ P) (hrP : r ∈ P)
    (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0)
    (hnot_gen : ¬InGeneralPosition ((P.erase l).erase r)) :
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
  have hdx' : DistinctX P' := hdx.subset hP'_sub
  -- Extract three distinct collinear points in `P'`.
  rw [inGeneralPosition_iff_orient2_ne_zero] at hnot_gen
  push Not at hnot_gen
  obtain ⟨u, huP', v, hvP', w, hwP', huv, huw, hvw, hcol_uvw⟩ := hnot_gen
  let Lcol : Finset (EuclideanSpace ℝ (Fin 2)) := P'.filter (fun q ↦ orient2 u v q = 0)
  have huL : u ∈ Lcol := Finset.mem_filter.mpr ⟨huP', orient2_self_outer u v⟩
  have hvL : v ∈ Lcol := Finset.mem_filter.mpr ⟨hvP', orient2_self_right u v⟩
  have hwL : w ∈ Lcol := Finset.mem_filter.mpr ⟨hwP', hcol_uvw⟩
  have hLcard : 3 ≤ Lcol.card := by
    have hsub : ({u, v, w} : Finset _) ⊆ Lcol := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have hc : ({u, v, w} : Finset _).card = 3 := by
      simp [Finset.card_insert_of_notMem, huv, huw, hvw]
    rw [← hc]; exact Finset.card_le_card hsub
  obtain ⟨a, haL, hamin⟩ := Finset.exists_min_image Lcol (fun q ↦ q 0) ⟨u, huL⟩
  obtain ⟨b, hbL, hbmax⟩ := Finset.exists_max_image Lcol (fun q ↦ q 0) ⟨u, huL⟩
  have haP' : a ∈ P' := (Finset.mem_filter.mp haL).1
  have hbP' : b ∈ P' := (Finset.mem_filter.mp hbL).1
  have ha_on : orient2 u v a = 0 := (Finset.mem_filter.mp haL).2
  have hb_on : orient2 u v b = 0 := (Finset.mem_filter.mp hbL).2
  have hab_ne : a ≠ b := by
    intro h; subst h
    have hle1 : Lcol.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      by_contra hxy
      exact hdx'.ne_x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
        ((le_antisymm (hbmax x hx) (hamin x hx)).trans (le_antisymm (hbmax y hy) (hamin y hy)).symm)
    omega
  have hab : a 0 < b 0 := lt_of_le_of_ne (hamin b hbL) (hdx'.ne_x haP' hbP' hab_ne)
  have hmid_ne : ((Lcol.erase a).erase b).Nonempty := by
    have hb_ea : b ∈ Lcol.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbL⟩
    have h1 : (Lcol.erase a).card + 1 = Lcol.card := Finset.card_erase_add_one haL
    have h2 : ((Lcol.erase a).erase b).card + 1 = (Lcol.erase a).card :=
      Finset.card_erase_add_one hb_ea
    exact Finset.card_pos.mp (by omega)
  obtain ⟨mid, hmid_mem⟩ := hmid_ne
  have hmid_ne_b : mid ≠ b := (Finset.mem_erase.mp hmid_mem).1
  have hmid_ne_a : mid ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hmid_mem).2).1
  have hmidL : mid ∈ Lcol := (Finset.mem_erase.mp (Finset.mem_erase.mp hmid_mem).2).2
  have hmidP' : mid ∈ P' := (Finset.mem_filter.mp hmidL).1
  have ham : a 0 < mid 0 := lt_of_le_of_ne (hamin mid hmidL) (hdx'.ne_x haP' hmidP' hmid_ne_a.symm)
  have hmb : mid 0 < b 0 := lt_of_le_of_ne (hbmax mid hmidL) (hdx'.ne_x hmidP' hbP' hmid_ne_b)
  have huv_x : u 0 ≠ v 0 := hdx'.ne_x huP' hvP' huv
  have hor_iff : ∀ q : EuclideanSpace ℝ (Fin 2), orient2 a b q = 0 ↔ orient2 u v q = 0 := by
    intro q
    have hsc := orient2_collinear_scale huv_x ha_on hb_on (q := q)
    constructor
    · intro h0; rw [h0, mul_zero] at hsc
      exact (mul_eq_zero.mp hsc.symm).resolve_left (sub_ne_zero.mpr hab.ne')
    · intro h0; rw [h0, mul_zero] at hsc
      exact (mul_eq_zero.mp hsc).resolve_left (sub_ne_zero.mpr huv_x.symm)
  have hmid_on : orient2 a b mid = 0 := (hor_iff mid).mpr (Finset.mem_filter.mp hmidL).2
  have hcol_ab : ∀ q ∈ P', orient2 a b q = 0 → a 0 ≤ q 0 ∧ q 0 ≤ b 0 := fun q hq hor ↦ by
    have hqL : q ∈ Lcol := Finset.mem_filter.mpr ⟨hq, (hor_iff q).mp hor⟩
    exact ⟨hamin q hqL, hbmax q hqL⟩
  -- Helper: vertical reflection wrapper `reflectY`.
  have wrap_reflectY : (∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
      2 ≤ m ∧ m + 1 ≤ (P.image reflectY).card - 2 ∧ δ.IsNoncrossing ∧
      δ.Covers (P.image reflectY) ∧ δ.startPt = reflectY l ∧ δ.endPt = reflectY r ∧
      δ.pointSet ⊆ vStrip ((reflectY l) 0) ((reflectY r) 0) ∧
      (∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) →
        δ.verts i ∈ lineInterHull ((P.image reflectY).erase (reflectY r))) ∧
      (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
        ∃ q₁ ∈ ((P.image reflectY).erase (reflectY l)).erase (reflectY r),
        ∃ q₂ ∈ ((P.image reflectY).erase (reflectY l)).erase (reflectY r),
          q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
      δ.verts (Fin.last m).castSucc ∈ (P.image reflectY).erase (reflectY r)) →
      ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
        2 ≤ m ∧ m + 1 ≤ P.card - 2 ∧ δ.IsNoncrossing ∧ δ.Covers P ∧
        δ.startPt = l ∧ δ.endPt = r ∧ δ.pointSet ⊆ vStrip (l 0) (r 0) ∧
        (∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → δ.verts i ∈ lineInterHull (P.erase r)) ∧
        (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
          ∃ q₁ ∈ P', ∃ q₂ ∈ P', q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
        δ.verts (Fin.last m).castSucc ∈ P.erase r := by
    rintro ⟨m, δ', hm, hlen', hnc', hcov', hs', he', hsub', hhull', hsand', hpen'⟩
    have hPy'eq : (((P.image reflectY).erase (reflectY l)).erase (reflectY r)) =
        P'.image reflectY := by
      ext z; simp only [P', Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hzr, hzl, ⟨z', hz', rfl⟩⟩
        exact ⟨z', ⟨fun h ↦ hzr (congrArg reflectY h), fun h ↦ hzl (congrArg reflectY h), hz'⟩, rfl⟩
      · rintro ⟨z', ⟨hzr, hzl, hz'⟩, rfl⟩
        exact ⟨fun h ↦ hzr (reflectY.injective h), fun h ↦ hzl (reflectY.injective h), ⟨z', hz',
          rfl⟩⟩
    have hPy_er : (P.image reflectY).erase (reflectY r) = (P.erase r).image reflectY := by
      ext z; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hzr, ⟨z', hz', rfl⟩⟩; exact ⟨z', ⟨fun h ↦ hzr (congrArg reflectY h), hz'⟩, rfl⟩
      · rintro ⟨z', ⟨hzr, hz'⟩, rfl⟩; exact ⟨fun h ↦ hzr (reflectY.injective h), ⟨z', hz', rfl⟩⟩
    let δ := δ'.map reflectY.toAffineEquiv.toAffineMap
    have hcard_eq : (P.image reflectY).card = P.card :=
      Finset.card_image_of_injective _ reflectY.injective
    refine ⟨m, δ, hm, hcard_eq ▸ hlen',
      hnc'.map_affine reflectY.toAffineEquiv.toAffineMap reflectY.injective, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · rw [PolygonalPath.covers_iff,
        PolygonalPath.pointSet_map_affine reflectY.toAffineEquiv.toAffineMap]
      intro q hq
      exact ⟨reflectY q, (PolygonalPath.covers_iff _ _).mp hcov' (Finset.mem_image_of_mem _ hq),
        reflectY_reflectY q⟩
    · simp [δ, hs']
    · simp [δ, he']
    · rw [PolygonalPath.pointSet_map_affine reflectY.toAffineEquiv.toAffineMap]
      rintro _ ⟨z, hz, rfl⟩
      have hzv := hsub' hz
      simp only [mem_vStrip_iff, reflectY_apply_zero] at hzv ⊢
      have hry : (reflectY.toAffineEquiv.toAffineMap z) 0 = z 0 := reflectY_apply_zero z
      exact ⟨by linarith only [hzv.1, hry], by linarith only [hzv.2, hry]⟩
    · intro i hil
      have hv := hhull' i hil; rw [hPy_er, ← image_reflectY_lineInterHull] at hv
      rcases hv with ⟨z, hz, hzeq⟩
      have hveq : δ.verts i = z := by
        rw [show δ.verts i = reflectY (δ'.verts i) from PolygonalPath.map_verts _ _ i,
          ← hzeq, reflectY_reflectY]
      rwa [hveq]
    · intro i hi0 hil
      obtain ⟨q₁', hq₁', q₂', hq₂', h1, h2⟩ := hsand' i hi0 hil
      rw [hPy'eq] at hq₁' hq₂'
      rcases Finset.mem_image.mp hq₁' with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_image.mp hq₂' with ⟨q₂, hq₂, rfl⟩
      rw [show δ.verts i = reflectY (δ'.verts i) from PolygonalPath.map_verts _ _ i]
      exact ⟨q₁, hq₁, q₂, hq₂, by simpa using h1, by simpa using h2⟩
    · rw [hPy_er] at hpen'; rcases Finset.mem_image.mp hpen' with ⟨z, hz, hzeq⟩
      rw [show δ.verts (Fin.last m).castSucc = reflectY (δ'.verts (Fin.last m).castSucc) from
        PolygonalPath.map_verts _ _ _, ← hzeq, reflectY_reflectY]
      exact hz
  -- Dispatch on signs of `orient2 a b l` and `orient2 a b r`!
  by_cases hl_le : orient2 a b l ≤ 0
  · by_cases hr_ge : 0 ≤ orient2 a b r
    · exact collinear_case_opposite hdx hlP hrP hlmin hrmax haP' hmidP' hbP' ham hmb hmid_on
        hcol_ab hl_le hr_ge
    · push Not at hr_ge
      rcases eq_or_lt_of_le hl_le with hl0 | hl_lt
      · -- `orient2 a b l = 0`, `orient2 a b r < 0` → `reflectY` + `collinear_case_opposite`!
        let Py := P.image reflectY
        have hPy'eq : ((Py.erase (reflectY l)).erase (reflectY r)) = P'.image reflectY := by
          ext z; simp only [Py, P', Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro ⟨hzr, hzl, ⟨z', hz', rfl⟩⟩
            exact ⟨z', ⟨fun h ↦ hzr (congrArg reflectY h), fun h ↦ hzl (congrArg reflectY h), hz'⟩,
              rfl⟩
          · rintro ⟨z', ⟨hzr, hzl, hz'⟩, rfl⟩
            exact ⟨fun h ↦ hzr (reflectY.injective h), fun h ↦ hzl (reflectY.injective h), ⟨z', hz',
              rfl⟩⟩
        have hdx_y : DistinctX Py := by
          rw [distinctX_iff]; intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
          simp only [reflectY_apply_zero]
          exact hdx.ne_x hx' hy' (fun h ↦ hxy (congrArg reflectY h))
        exact wrap_reflectY (collinear_case_opposite hdx_y (Finset.mem_image_of_mem _ hlP)
          (Finset.mem_image_of_mem _ hrP)
          (fun q hq ↦ by
            rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
            simp only [reflectY_apply_zero]; exact hlmin z hz)
          (fun q hq ↦ by
            rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
            simp only [reflectY_apply_zero]; exact hrmax z hz)
          (hPy'eq ▸ Finset.mem_image_of_mem _ haP')
          (hPy'eq ▸ Finset.mem_image_of_mem _ hmidP')
          (hPy'eq ▸ Finset.mem_image_of_mem _ hbP')
          (by simpa using ham) (by simpa using hmb)
          (by rw [orient2_reflectY, hmid_on, neg_zero])
          (fun q hq hor ↦ by
            rw [hPy'eq] at hq; rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
            rw [orient2_reflectY, neg_eq_zero] at hor
            simp only [reflectY_apply_zero]; exact hcol_ab z hz hor)
          (by rw [orient2_reflectY, hl0, neg_zero])
          (by rw [orient2_reflectY]; linarith))
      · exact collinear_case_both_below hdx hcard hlP hrP hlmin hrmax haP' hmidP' hbP' ham hmb
          hmid_on hcol_ab hl_lt hr_ge
  · push Not at hl_le
    let Py := P.image reflectY
    have hPy'eq : ((Py.erase (reflectY l)).erase (reflectY r)) = P'.image reflectY := by
      ext z; simp only [Py, P', Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hzr, hzl, ⟨z', hz', rfl⟩⟩
        exact ⟨z', ⟨fun h ↦ hzr (congrArg reflectY h), fun h ↦ hzl (congrArg reflectY h), hz'⟩, rfl⟩
      · rintro ⟨z', ⟨hzr, hzl, hz'⟩, rfl⟩
        exact ⟨fun h ↦ hzr (reflectY.injective h), fun h ↦ hzl (reflectY.injective h), ⟨z', hz',
          rfl⟩⟩
    have hdx_y : DistinctX Py := by
      rw [distinctX_iff]; intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
      simp only [reflectY_apply_zero]
      exact hdx.ne_x hx' hy' (fun h ↦ hxy (congrArg reflectY h))
    by_cases hr_le : orient2 a b r ≤ 0
    · exact wrap_reflectY (collinear_case_opposite hdx_y (Finset.mem_image_of_mem _ hlP)
        (Finset.mem_image_of_mem _ hrP)
        (fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
          simp only [reflectY_apply_zero]; exact hlmin z hz)
        (fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
          simp only [reflectY_apply_zero]; exact hrmax z hz)
        (hPy'eq ▸ Finset.mem_image_of_mem _ haP')
        (hPy'eq ▸ Finset.mem_image_of_mem _ hmidP')
        (hPy'eq ▸ Finset.mem_image_of_mem _ hbP')
        (by simpa using ham) (by simpa using hmb)
        (by rw [orient2_reflectY, hmid_on, neg_zero])
        (fun q hq hor ↦ by
          rw [hPy'eq] at hq; rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
          rw [orient2_reflectY, neg_eq_zero] at hor
          simp only [reflectY_apply_zero]; exact hcol_ab z hz hor)
        (by rw [orient2_reflectY]; linarith)
        (by rw [orient2_reflectY]; linarith))
    · push Not at hr_le
      exact wrap_reflectY (collinear_case_both_below hdx_y
        (by rwa [Finset.card_image_of_injective _ reflectY.injective])
        (Finset.mem_image_of_mem _ hlP) (Finset.mem_image_of_mem _ hrP)
        (fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
          simp only [reflectY_apply_zero]; exact hlmin z hz)
        (fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
          simp only [reflectY_apply_zero]; exact hrmax z hz)
        (hPy'eq ▸ Finset.mem_image_of_mem _ haP')
        (hPy'eq ▸ Finset.mem_image_of_mem _ hmidP')
        (hPy'eq ▸ Finset.mem_image_of_mem _ hbP')
        (by simpa using ham) (by simpa using hmb)
        (by rw [orient2_reflectY, hmid_on, neg_zero])
        (fun q hq hor ↦ by
          rw [hPy'eq] at hq; rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
          rw [orient2_reflectY, neg_eq_zero] at hor
          simp only [reflectY_apply_zero]; exact hcol_ab z hz hor)
        (by rw [orient2_reflectY]; linarith)
        (by rw [orient2_reflectY]; linarith))

end CollinearMain

end Papers.arxiv_2303_04350
