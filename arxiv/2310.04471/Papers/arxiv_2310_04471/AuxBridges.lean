/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v2), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04471.MoveItem
public import Papers.arxiv_2310_04471.InitialHeuristics.HardBfd
public import Papers.arxiv_2310_04471.InitialHeuristics.TwoByTwo

import Mathlib.Tactic.Linarith

/-!
# Auxiliary Algorithm Bridges for Hard BFD and Two-by-Two

Formalization of the Auxiliary Algorithm reductions for Section 5.4 (`alg:HardBFD`,
`sn-article.tex:229-240`) and Section 5.5 (`alg:TwoByTwo`, `sn-article.tex:274-281`) from
da Silva, Borges, and Schouery, *Fast Neighborhood Search Heuristics for the Colored Bin Packing
Problem* (`arXiv:2310.04471v2`), verified under standard Lean axioms:

1. **Hard BFD Auxiliary bridge (`HardBfdAuxBridge`)**: reduction of the paired item-insertion
   search `hardBfdPair` on temporary bins `hardBfdTempBins` to `auxMoveAlg`
   (`hardBfd_auxMoveAlg_equiv`, `hardBfd_auxMoveAlg_steps_le`).
2. **Two-by-Two Auxiliary bridge (`TwoByTwoAuxBridge`)**: reduction of the color-class two-item
   search on temporary bins `twoByTwoTempBins` to `auxMoveOverAlg` (`twoByTwo_auxMoveOver_equiv`,
   `twoByTwo_auxMoveOver_steps_le`).

## Source correspondence

- `sn-article.tex:229-240` (Section 5.4, `alg:HardBFD`): `hardBfdTempOrig`, `hardBfdTempBins`,
  `hardBfdCandItems`, `hardBfdAuxSelect`, `hardBfd_auxMoveAlg_steps_le`,
  `hardBfd_auxMoveAlg_equiv`.
- `sn-article.tex:274-281` (Section 5.5, `alg:TwoByTwo`): `twoByTwoTempItems`, `twoByTwoTempBins`,
  `twoByTwoCandItems`, `twoByTwoExclBin`, `twoByTwoAuxMoves`, `twoByTwoAuxSelect`,
  `twoByTwo_auxMoveOver_steps_le`, `twoByTwo_auxMoveOver_equiv`.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section SharedHelpers

private lemma insert_inj_of_notMem {ι : Type*} [DecidableEq ι] {Bbar S₁ : Finset ι}
    (hdisj : Disjoint Bbar S₁) {a x : ι} (ha : a ∈ S₁) (_hx : x ∉ Bbar) :
    insert a Bbar = insert x Bbar ↔ a = x :=
  ⟨fun heq ↦ (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self a Bbar)).elim id
    fun hB ↦ False.elim (Finset.disjoint_left.mp hdisj hB ha), fun heq ↦ heq ▸ rfl⟩

private lemma mergeSort_pairwise_rel {α : Type*} (r : α → α → Prop)
    (dec : ∀ a b, Decidable (r a b))
    (htrans : ∀ a b c, r a b → r b c → r a c) (htotal : ∀ a b, r a b ∨ r b a) (L : List α) :
    (L.mergeSort (fun a b ↦ @decide (r a b) (dec a b))).Pairwise r :=
  (List.pairwise_mergeSort
    (fun a b c h1 h2 ↦ (@decide_eq_true_eq (r a c) (dec a c)).mpr
      (htrans a b c ((@decide_eq_true_eq (r a b) (dec a b)).mp h1)
        ((@decide_eq_true_eq (r b c) (dec b c)).mp h2)))
    (fun a b ↦ by
      simp only [Bool.or_eq_true]
      exact (htotal a b).imp (@decide_eq_true_eq (r a b) (dec a b)).mpr
        (@decide_eq_true_eq (r b a) (dec b a)).mpr) L).imp
    fun h ↦ (@decide_eq_true_eq _ (dec _ _)).mp h

private lemma mergeSort_pairwise_ge {α : Type*} (f : α → ℝ)
    (dec : ∀ a b, Decidable (f b ≤ f a)) (L : List α) :
    (L.mergeSort (fun a b ↦ @decide (f b ≤ f a) (dec a b))).Pairwise (fun a b ↦ f b ≤ f a) :=
  mergeSort_pairwise_rel _ dec (fun _ _ _ h1 h2 ↦ le_trans h2 h1) (fun _ _ ↦ le_total _ _) L

end SharedHelpers

section HardBfdAuxBridge

variable {ι κ : Type*} [Fintype ι]

/-- Original bins fitting `i` by capacity, sorted in non-increasing residual capacity for the
Hard BFD Auxiliary Algorithm reduction. -/
noncomputable def hardBfdTempOrig [DecidableEq ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (i : ι) : List (Finset ι) := by
  classical
  exact (bins.filter fun B ↦ decide (i ∉ B ∧ inst.weight i ≤ inst.resCap B)).mergeSort
    (fun A B ↦ decide (inst.resCap B ≤ inst.resCap A))

theorem hardBfdTempOrig_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (i : ι) :
    hardBfdTempOrig inst bins i = (by
      classical
      exact (bins.filter fun B ↦ decide (i ∉ B ∧ inst.weight i ≤ inst.resCap B)).mergeSort
        (fun A B ↦ decide (inst.resCap B ≤ inst.resCap A))) := by rw [hardBfdTempOrig]

theorem hardBfdTempOrig_mem_iff [DecidableEq ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (i : ι) (B : Finset ι) :
    B ∈ hardBfdTempOrig inst bins i ↔ B ∈ bins ∧ i ∉ B ∧ inst.weight i ≤ inst.resCap B := by
  classical
  rw [hardBfdTempOrig_def, (List.mergeSort_perm _ _).mem_iff, List.mem_filter]
  simp only [decide_eq_true_eq]

theorem hardBfdTempOrig_pairwise [DecidableEq ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (i : ι) :
    (hardBfdTempOrig inst bins i).Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A) := by
  classical
  rw [hardBfdTempOrig_def]; exact mergeSort_pairwise_ge inst.resCap _ _

theorem hardBfdTempOrig_length_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (i : ι) : (hardBfdTempOrig inst bins i).length ≤ bins.length := by
  classical
  rw [hardBfdTempOrig_def, (List.mergeSort_perm _ _).length_eq]; exact List.length_filter_le _ _

/-- Temporary bins created by inserting `i` into each bin of `hardBfdTempOrig`. -/
noncomputable def hardBfdTempBins [DecidableEq ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (i : ι) : List (Finset ι) :=
  (hardBfdTempOrig inst bins i).map (insert i ·)

theorem hardBfdTempBins_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (i : ι) :
    hardBfdTempBins inst bins i = (hardBfdTempOrig inst bins i).map (insert i ·) := by
  rw [hardBfdTempBins]

@[simp]
theorem hardBfdTempBins_length [DecidableEq ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (i : ι) :
    (hardBfdTempBins inst bins i).length = (hardBfdTempOrig inst bins i).length := by
  rw [hardBfdTempBins_def, List.length_map]

theorem hardBfdTempBins_pairwise [DecidableEq ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (i : ι) :
    (hardBfdTempBins inst bins i).Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A) := by
  rw [hardBfdTempBins_def, List.pairwise_map]
  refine (hardBfdTempOrig_pairwise inst bins i).imp_of_mem fun {A B} hA hB hle ↦ ?_
  rw [resCap_moveItemBin_dst ((hardBfdTempOrig_mem_iff inst bins i A).mp hA).2.1,
    resCap_moveItemBin_dst ((hardBfdTempOrig_mem_iff inst bins i B).mp hB).2.1]; linarith

/-- When `bestFitBin inst bins i = none`, every temporary bin in `hardBfdTempBins` has
`tightColor = none`. -/
theorem hardBfdTempBins_tightColor_none [DecidableEq ι] {inst : CBPPInstance ι κ}
    {bins : List (Finset ι)} {i : ι} (hvalid : ∀ B ∈ bins, inst.IsPattern B)
    (hbf : bestFitBin inst bins i = none) :
    ∀ B' ∈ hardBfdTempBins inst bins i, B'.tightColor inst.color = none := by
  intro B' hB'; rw [hardBfdTempBins_def, List.mem_map] at hB'
  rcases hB' with ⟨B, hB_orig, rfl⟩
  obtain ⟨hB_mem, hiB, hw⟩ := (hardBfdTempOrig_mem_iff inst bins i B).mp hB_orig
  have htight : B.tightColor inst.color = some (inst.color i) :=
    (bestFitBin_eq_none_iff.mp hbf B hB_mem).elim (fun h ↦ False.elim (hiB h))
      fun h ↦ h.elim (fun hlt ↦ False.elim (not_lt_of_ge hw hlt)) id
  exact (hardBfd_temporaryBin_color (hvalid B hB_mem) hiB htight).1

/-- Candidate items `(rem.erase i).filter (c · ≠ c i)` sorted in non-increasing weight order. -/
noncomputable def hardBfdCandItems [DecidableEq ι] (inst : CBPPInstance ι κ)
    (rem : Finset ι) (i : ι) : List ι := by
  classical
  exact ((rem.erase i).filter fun j ↦ inst.color j ≠ inst.color i).toList.mergeSort
    (fun a b ↦ decide (inst.weight b ≤ inst.weight a))

theorem hardBfdCandItems_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (rem : Finset ι) (i : ι) :
    hardBfdCandItems inst rem i = (by
      classical
      exact ((rem.erase i).filter fun j ↦ inst.color j ≠ inst.color i).toList.mergeSort
        (fun a b ↦ decide (inst.weight b ≤ inst.weight a))) := by rw [hardBfdCandItems]

theorem hardBfdCandItems_mem_iff [DecidableEq ι] (inst : CBPPInstance ι κ)
    (rem : Finset ι) (i j : ι) :
    j ∈ hardBfdCandItems inst rem i ↔ j ∈ rem ∧ j ≠ i ∧ inst.color j ≠ inst.color i := by
  classical
  rw [hardBfdCandItems_def, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨hji, hj⟩, hcol⟩ ↦ ⟨hj, hji, hcol⟩, fun ⟨hj, hji, hcol⟩ ↦ ⟨⟨hji, hj⟩, hcol⟩⟩

theorem hardBfdCandItems_pairwise [DecidableEq ι] (inst : CBPPInstance ι κ)
    (rem : Finset ι) (i : ι) :
    (hardBfdCandItems inst rem i).Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a) := by
  classical
  rw [hardBfdCandItems_def]; exact mergeSort_pairwise_ge inst.weight _ _

theorem hardBfdCandItems_length_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    {rem : Finset ι} {i : ι} (hi : i ∈ rem) :
    (hardBfdCandItems inst rem i).length ≤ rem.card - 1 := by
  classical
  rw [hardBfdCandItems_def, (List.mergeSort_perm _ _).length_eq, Finset.length_toList,
    ← Finset.card_erase_of_mem hi]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Move selection from the Hard BFD Auxiliary Algorithm reduction. -/
noncomputable def hardBfdAuxSelect [DecidableEq ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (rem : Finset ι) (i : ι) : Option (ι × Finset ι) :=
  let orig := hardBfdTempOrig inst bins i
  let cands := (auxMoveAlgMoves inst (hardBfdCandItems inst rem i)
    (hardBfdTempBins inst bins i) (fun _ ↦ 0)).filterMap fun p ↦
      if h : 1 ≤ p.2 ∧ p.2 ≤ orig.length then some (p.1, orig[p.2 - 1]'(by omega)) else none
  listArgminBy? (fun p : ι × Finset ι ↦
    toLex (inst.resCap p.2 - inst.weight i - inst.weight p.1, -inst.weight p.1)) cands

theorem hardBfdAuxSelect_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (rem : Finset ι) (i : ι) :
    hardBfdAuxSelect inst bins rem i =
      let orig := hardBfdTempOrig inst bins i
      let cands := (auxMoveAlgMoves inst (hardBfdCandItems inst rem i)
        (hardBfdTempBins inst bins i) (fun _ ↦ 0)).filterMap fun p ↦
          if h : 1 ≤ p.2 ∧ p.2 ≤ orig.length then some (p.1, orig[p.2 - 1]'(by omega)) else none
      listArgminBy? (fun p : ι × Finset ι ↦
        toLex (inst.resCap p.2 - inst.weight i - inst.weight p.1, -inst.weight p.1)) cands := by
  rw [hardBfdAuxSelect]

/-- Linear step bound `≤ 4 * (rem.card - 1) + 2 * bins.length` for the Hard BFD Auxiliary
Algorithm pass. -/
theorem hardBfd_auxMoveAlg_steps_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) {rem : Finset ι} {i : ι} (hi : i ∈ rem) :
    (auxMoveAlg inst (hardBfdCandItems inst rem i)
      (hardBfdTempBins inst bins i) (fun _ ↦ 0)).totalSteps ≤
      4 * (rem.card - 1) + 2 * bins.length := by
  have h1 := auxMoveAlg_steps_le inst (hardBfdCandItems inst rem i)
    (hardBfdTempBins inst bins i) (fun _ ↦ 0)
  have hlen1 := hardBfdCandItems_length_le inst hi
  have hlen2 : (hardBfdTempBins inst bins i).length ≤ bins.length := by
    rw [hardBfdTempBins_length]; exact hardBfdTempOrig_length_le inst bins i
  omega

private lemma hardBfd_auxMoveAlg_item_spec [DecidableEq ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)} {rem : Finset ι} {i : ι}
    (hvalid : ∀ B ∈ bins, inst.IsPattern B) (hdisj : ∀ B ∈ bins, Disjoint B rem)
    (hbf : bestFitBin inst bins i = none) :
    ∀ j ∈ hardBfdCandItems inst rem i,
      let orig := hardBfdTempOrig inst bins i
      let t := auxMoveOne inst (hardBfdTempBins inst bins i) (fun _ ↦ 0) j
      (1 ≤ t ↔ ∃ B ∈ bins, i ∉ B ∧ j ∉ B ∧
        B.tightColor inst.color = some (inst.color i) ∧ inst.color j ≠ inst.color i ∧
        inst.weight j ≤ inst.resCap B - inst.weight i) ∧
      (∀ (ht1 : 1 ≤ t) (ht2 : t ≤ orig.length),
        let Bs := orig[t - 1]'(by omega)
        Bs ∈ bins ∧ i ∉ Bs ∧ j ∉ Bs ∧ Bs.tightColor inst.color = some (inst.color i) ∧
          inst.IsPattern (insert j (insert i Bs)) ∧
          ∀ B ∈ bins, i ∉ B → j ∉ B → B.tightColor inst.color = some (inst.color i) →
            inst.weight j ≤ inst.resCap B - inst.weight i →
            inst.resCap Bs - inst.weight i - inst.weight j ≤
              inst.resCap B - inst.weight i - inst.weight j) := by
  classical
  intro j hj_mem
  obtain ⟨hj_rem, hji, hcol⟩ := (hardBfdCandItems_mem_iff inst rem i j).mp hj_mem
  have hlen_to := hardBfdTempBins_length inst bins i
  have hnone_tc := hardBfdTempBins_tightColor_none hvalid hbf
  have hbf_tight : ∀ {B}, B ∈ bins → i ∉ B → inst.weight i ≤ inst.resCap B →
      B.tightColor inst.color = some (inst.color i) := fun hB hiB hw ↦
    (bestFitBin_eq_none_iff.mp hbf _ hB).elim (fun h ↦ False.elim (hiB h))
      fun h ↦ h.elim (fun hlt ↦ False.elim (not_lt_of_ge hw hlt)) id
  have hcorr := auxMoveOne_correct inst (hardBfdTempBins_pairwise inst bins i) (fun _ ↦ 0) j
  dsimp only at hcorr
  let t := auxMoveOne inst (hardBfdTempBins inst bins i) (fun _ ↦ 0) j
  have ht_orig : t ≤ (hardBfdTempOrig inst bins i).length := hlen_to ▸ hcorr.1
  have hfit_idx : ∀ {B : Finset ι}, B ∈ bins → i ∉ B →
      inst.weight j ≤ inst.resCap B - inst.weight i →
      ∃ k, ∃ hk : k < (hardBfdTempOrig inst bins i).length,
        (hardBfdTempOrig inst bins i)[k]'hk = B ∧ k + 1 ≤ t := fun {B} hB hiB hw ↦ by
    obtain ⟨k, hk, hget_k⟩ := List.getElem_of_mem ((hardBfdTempOrig_mem_iff inst bins i B).mpr
      ⟨hB, hiB, by linarith [inst.hweight_pos j]⟩)
    have hfit_k : inst.weight j ≤
        inst.resCap ((hardBfdTempBins inst bins i)[k]'(hlen_to ▸ hk)) := by
      simp only [hardBfdTempBins_def, List.getElem_map, hget_k, resCap_moveItemBin_dst hiB]
      exact hw
    have htc_k : ((hardBfdTempBins inst bins i)[k]'(hlen_to ▸ hk)).tightColor inst.color ≠
        some (inst.color j) := by rw [hnone_tc _ (List.getElem_mem _)]; simp
    exact ⟨k, hk, hget_k, hcorr.2.2.1 (k + 1) (by omega) (by omega) (by omega) hfit_k htc_k⟩
  refine ⟨⟨fun ht1 ↦ ?_, fun ⟨_, hB, hiB, _, _, _, hw⟩ ↦ ?_⟩, fun ht1 ht2 ↦ ?_⟩
  · have hfit := (hcorr.2.1 ht1).2.1
    have horig_mem := (hardBfdTempOrig_mem_iff inst bins i _).mp
      (List.getElem_mem (l := hardBfdTempOrig inst bins i) (n := t - 1) (by omega))
    have hget : (hardBfdTempBins inst bins i)[t - 1]'(by omega) =
        insert i ((hardBfdTempOrig inst bins i)[t - 1]'(by omega)) :=
      (fun (k : ℕ) (hk1 : k < (hardBfdTempBins inst bins i).length)
          (hk2 : k < (hardBfdTempOrig inst bins i).length) ↦ by
        simp only [hardBfdTempBins_def, List.getElem_map]) (t - 1) (by omega) (by omega)
    rw [hget, resCap_moveItemBin_dst horig_mem.2.1] at hfit
    exact ⟨_, horig_mem.1, horig_mem.2.1,
      Finset.disjoint_right.mp (hdisj _ horig_mem.1) hj_rem,
      hbf_tight horig_mem.1 horig_mem.2.1 horig_mem.2.2, hcol, hfit⟩
  · obtain ⟨_, _, _, hle⟩ := hfit_idx hB hiB hw; omega
  · dsimp only; let Bs := (hardBfdTempOrig inst bins i)[t - 1]'(by omega)
    have horig_mem := (hardBfdTempOrig_mem_iff inst bins i Bs).mp (List.getElem_mem _)
    have htight_s := hbf_tight horig_mem.1 horig_mem.2.1 horig_mem.2.2
    have hfit_s : inst.weight j ≤ inst.resCap Bs - inst.weight i := by
      have hfit := (hcorr.2.1 ht1).2.1
      have hget : (hardBfdTempBins inst bins i)[t - 1]'(by omega) =
          insert i ((hardBfdTempOrig inst bins i)[t - 1]'(by omega)) :=
        (fun (k : ℕ) (hk1 : k < (hardBfdTempBins inst bins i).length)
            (hk2 : k < (hardBfdTempOrig inst bins i).length) ↦ by
          simp only [hardBfdTempBins_def, List.getElem_map]) (t - 1) (by omega) (by omega)
      rwa [hget, resCap_moveItemBin_dst horig_mem.2.1] at hfit
    have hjBs : j ∉ Bs := Finset.disjoint_right.mp (hdisj Bs horig_mem.1) hj_rem
    refine ⟨horig_mem.1, horig_mem.2.1, hjBs, htight_s,
      (hardBfd_temporaryBin_color (hvalid Bs horig_mem.1) horig_mem.2.1 htight_s).2 j
        (fun hm ↦ (Finset.mem_insert.mp hm).elim hji hjBs) hcol hfit_s,
      fun B hB hiB _ _ hwB ↦ ?_⟩
    obtain ⟨k, hk, rfl, hle_t⟩ := hfit_idx hB hiB hwB
    have hres_le : inst.resCap Bs ≤ inst.resCap ((hardBfdTempOrig inst bins i)[k]'hk) := by
      by_cases heq : k = t - 1
      · exact le_of_eq (congrArg inst.resCap (by dsimp only [Bs]; congr 1; exact heq.symm))
      · exact (List.pairwise_iff_getElem.mp (hardBfdTempOrig_pairwise inst bins i))
          k (t - 1) hk (by omega) (by omega)
    linarith

/-- Hard BFD Auxiliary Algorithm equivalence: when `bins` consists of valid patterns disjoint from
`rem` and `bestFitBin inst bins i = none`, running `auxMoveAlg` on `hardBfdCandItems` and
`hardBfdTempBins` with `exclBin := 0` finds for each candidate `j` the fullest valid temporary bin
minimizing `resCap B - w i - w j` (if one exists), and `hardBfdAuxSelect` achieves the exact same
feasibility and minimum lexicographic score `(resCap B - w i - w j, -w j)` as `hardBfdPair`. -/
theorem hardBfd_auxMoveAlg_equiv [DecidableEq ι] (inst : CBPPInstance ι κ)
    {bins : List (Finset ι)} {rem : Finset ι} {i : ι}
    (hvalid : ∀ B ∈ bins, inst.IsPattern B) (hdisj : ∀ B ∈ bins, Disjoint B rem)
    (hbf : bestFitBin inst bins i = none) :
    (∀ j ∈ hardBfdCandItems inst rem i,
      let orig := hardBfdTempOrig inst bins i
      let temp := hardBfdTempBins inst bins i
      let t := auxMoveOne inst temp (fun _ ↦ 0) j
      (1 ≤ t ↔ ∃ B ∈ bins, i ∉ B ∧ j ∉ B ∧
        B.tightColor inst.color = some (inst.color i) ∧ inst.color j ≠ inst.color i ∧
        inst.weight j ≤ inst.resCap B - inst.weight i) ∧
      (∀ (ht1 : 1 ≤ t) (ht2 : t ≤ orig.length),
        let Bs := orig[t - 1]'(by omega)
        Bs ∈ bins ∧ i ∉ Bs ∧ j ∉ Bs ∧ Bs.tightColor inst.color = some (inst.color i) ∧
          inst.IsPattern (insert j (insert i Bs)) ∧
          ∀ B ∈ bins, i ∉ B → j ∉ B → B.tightColor inst.color = some (inst.color i) →
            inst.weight j ≤ inst.resCap B - inst.weight i →
            inst.resCap Bs - inst.weight i - inst.weight j ≤
              inst.resCap B - inst.weight i - inst.weight j)) ∧
    (hardBfdAuxSelect inst bins rem i = none ↔ hardBfdPair inst bins rem i = none) ∧
    (∀ j₁ B₁ j₂ B₂,
      hardBfdAuxSelect inst bins rem i = some (j₁, B₁) →
      hardBfdPair inst bins rem i = some (j₂, B₂) →
      B₁ ∈ bins ∧ j₁ ∈ rem ∧ j₁ ≠ i ∧ i ∉ B₁ ∧ j₁ ∉ B₁ ∧
        B₁.tightColor inst.color = some (inst.color i) ∧
        inst.color j₁ ≠ inst.color i ∧ inst.weight j₁ ≤ inst.resCap B₁ - inst.weight i ∧
        inst.IsPattern (insert j₁ (insert i B₁)) ∧
        (toLex (inst.resCap B₁ - inst.weight i - inst.weight j₁, -inst.weight j₁) : ℝ ×ₗ ℝ) =
          toLex (inst.resCap B₂ - inst.weight i - inst.weight j₂, -inst.weight j₂)) := by
  classical
  have hitem_spec := hardBfd_auxMoveAlg_item_spec inst hvalid hdisj hbf
  let orig := hardBfdTempOrig inst bins i; let temp := hardBfdTempBins inst bins i
  let score : ι × Finset ι → ℝ ×ₗ ℝ := fun p ↦
    toLex (inst.resCap p.2 - inst.weight i - inst.weight p.1, -inst.weight p.1)
  let cands := (auxMoveAlgMoves inst (hardBfdCandItems inst rem i) temp (fun _ ↦ 0)).filterMap
    fun p ↦ if h : 1 ≤ p.2 ∧ p.2 ≤ orig.length then some (p.1, orig[p.2 - 1]'(by omega)) else none
  let candPair := bins.flatMap fun B ↦ (rem.erase i).toList.filterMap fun j ↦
    if i ∉ B ∧ j ∉ B ∧ B.tightColor inst.color = some (inst.color i) ∧
        inst.color j ≠ inst.color i ∧ inst.weight j ≤ inst.resCap B - inst.weight i
    then some (j, B) else none
  have hcands_spec : ∀ {j : ι} {B : Finset ι}, (j, B) ∈ cands →
      B ∈ bins ∧ j ∈ rem ∧ j ≠ i ∧ i ∉ B ∧ j ∉ B ∧
      B.tightColor inst.color = some (inst.color i) ∧ inst.color j ≠ inst.color i ∧
      inst.weight j ≤ inst.resCap B - inst.weight i ∧
      inst.IsPattern (insert j (insert i B)) ∧ (j, B) ∈ candPair := by
    intro j B hm; rcases List.mem_filterMap.mp hm with ⟨p, hp, hpeq⟩
    split_ifs at hpeq with hcond; cases Option.some.inj hpeq
    have hp_mem := (auxMoveAlgMoves_mem_iff inst (hardBfdCandItems_pairwise inst rem i)
      (hardBfdTempBins_pairwise inst bins i) (fun _ ↦ 0)).mp hp
    have hsp := hitem_spec p.1 hp_mem.1; dsimp only at hsp
    have hp2_eq : p.2 = auxMoveOne inst temp (fun _ ↦ 0) p.1 := hp_mem.2.1
    obtain ⟨hB_mem, hiB, hjB, htight, hpat, _⟩ := hsp.2 (hp2_eq ▸ hcond.1) (hp2_eq ▸ hcond.2)
    have hget : orig[p.2 - 1]'(by omega) =
        orig[auxMoveOne inst temp (fun _ ↦ 0) p.1 - 1]'(by omega) := by congr 1; omega
    rw [← hget] at hB_mem hiB hjB htight hpat
    obtain ⟨hj_rem, hji, hcol⟩ := (hardBfdCandItems_mem_iff inst rem i p.1).mp hp_mem.1
    have hfit : inst.weight p.1 ≤ inst.resCap (orig[p.2 - 1]'(by omega)) - inst.weight i := by
      have hw := hpat.1
      rw [Finset.sum_insert (fun h ↦ (Finset.mem_insert.mp h).elim hji hjB),
        Finset.sum_insert hiB, CBPPInstance.resCap_apply] at *; linarith
    exact ⟨hB_mem, hj_rem, hji, hiB, hjB, htight, hcol, hfit, hpat, List.mem_flatMap.mpr
      ⟨_, hB_mem, List.mem_filterMap.mpr ⟨p.1,
        Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hji, hj_rem⟩),
        ite_eq_left ⟨hiB, hjB, htight, hcol, hfit⟩⟩⟩⟩
  have hcandPair_dom : ∀ {j : ι} {B : Finset ι}, (j, B) ∈ candPair →
      ∃ B' : Finset ι, (j, B') ∈ cands ∧ score (j, B') ≤ score (j, B) := by
    intro j B hm; rcases List.mem_flatMap.mp hm with ⟨B₀, hB₀, hfm⟩
    rcases List.mem_filterMap.mp hfm with ⟨j', hj', hjeq⟩
    split_ifs at hjeq with hcond; cases Option.some.inj hjeq
    have hj_er := Finset.mem_erase.mp (Finset.mem_toList.mp hj')
    have hj_cand := (hardBfdCandItems_mem_iff inst rem i j).mpr ⟨hj_er.2, hj_er.1, hcond.2.2.2.1⟩
    have hsp := hitem_spec j hj_cand; dsimp only at hsp
    have ht1 : 1 ≤ auxMoveOne inst temp (fun _ ↦ 0) j :=
      hsp.1.mpr ⟨B, hB₀, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2⟩
    have ht2 : auxMoveOne inst temp (fun _ ↦ 0) j ≤ orig.length :=
      (hardBfdTempBins_length inst bins i) ▸ auxMoveOne_le_length inst temp (fun _ ↦ 0) j
    have hm_aux := (auxMoveAlgMoves_mem_iff inst (hardBfdCandItems_pairwise inst rem i)
      (hardBfdTempBins_pairwise inst bins i) (fun _ ↦ 0)).mpr ⟨hj_cand, rfl, ht1⟩
    have hdom := (hsp.2 ht1 ht2).2.2.2.2.2 B hB₀ hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.2
    refine ⟨orig[auxMoveOne inst temp (fun _ ↦ 0) j - 1]'(by omega),
      List.mem_filterMap.mpr ⟨(j, auxMoveOne inst temp (fun _ ↦ 0) j), hm_aux,
        by dsimp only; rw [dite_eq_left ⟨ht1, ht2⟩]⟩, ?_⟩
    simp only [score, Prod.Lex.toLex_le_toLex]
    exact (lt_or_eq_of_le hdom).elim Or.inl fun heq ↦ Or.inr ⟨heq, le_rfl⟩
  refine ⟨hitem_spec, ?_, ?_⟩
  · change listArgminBy? score cands = none ↔ hardBfdPair inst bins rem i = none
    rw [hardBfdPair_def]
    change listArgminBy? score cands = none ↔ listArgminBy? score candPair = none
    rw [listArgminBy_eq_none_iff, listArgminBy_eq_none_iff]
    exact ⟨fun hnil ↦ List.eq_nil_iff_forall_not_mem.mpr fun ⟨j, B⟩ hp ↦ by
        obtain ⟨B', hm, _⟩ := hcandPair_dom hp; rw [hnil] at hm; simp at hm,
      fun hnil ↦ List.eq_nil_iff_forall_not_mem.mpr fun ⟨j, B⟩ hp ↦ by
        have hm := (hcands_spec hp).2.2.2.2.2.2.2.2.2; rw [hnil] at hm; simp at hm⟩
  · intro j₁ B₁ j₂ B₂ h1 h2
    have h1' : listArgminBy? score cands = some (j₁, B₁) := h1
    have h2' : listArgminBy? score candPair = some (j₂, B₂) := by
      rw [hardBfdPair_def] at h2; exact h2
    obtain ⟨hB1, hj1, hne1, hi1, hj1B, htc1, hc1, hw1, hp1, hm1_pair⟩ :=
      hcands_spec (listArgminBy_mem score h1')
    obtain ⟨B', hm1', hdom⟩ := hcandPair_dom (listArgminBy_mem score h2')
    exact ⟨hB1, hj1, hne1, hi1, hj1B, htc1, hc1, hw1, hp1, le_antisymm
      (le_trans (listArgminBy_le score h1' (j₂, B') hm1') hdom)
      (listArgminBy_le score h2' (j₁, B₁) hm1_pair)⟩

end HardBfdAuxBridge

section TwoByTwoAuxBridge

variable {ι κ : Type*} [Fintype ι]

/-- Items of `S₁` sorted in non-decreasing order of weight. -/
noncomputable def twoByTwoTempItems (inst : CBPPInstance ι κ) (S₁ : Finset ι) : List ι := by
  classical
  exact S₁.toList.mergeSort (fun a b ↦ decide (inst.weight a ≤ inst.weight b))

theorem twoByTwoTempItems_def (inst : CBPPInstance ι κ) (S₁ : Finset ι) :
    twoByTwoTempItems inst S₁ = (by
      classical
      exact S₁.toList.mergeSort (fun a b ↦ decide (inst.weight a ≤ inst.weight b))) := by
  rw [twoByTwoTempItems]

theorem twoByTwoTempItems_perm (inst : CBPPInstance ι κ) (S₁ : Finset ι) :
    (twoByTwoTempItems inst S₁).Perm S₁.toList := by
  classical
  rw [twoByTwoTempItems_def]; exact List.mergeSort_perm _ _

theorem twoByTwoTempItems_nodup (inst : CBPPInstance ι κ) (S₁ : Finset ι) :
    (twoByTwoTempItems inst S₁).Nodup :=
  (twoByTwoTempItems_perm inst S₁).nodup_iff.mpr (Finset.nodup_toList S₁)

theorem twoByTwoTempItems_mem_iff (inst : CBPPInstance ι κ) (S₁ : Finset ι) (a : ι) :
    a ∈ twoByTwoTempItems inst S₁ ↔ a ∈ S₁ := by
  rw [(twoByTwoTempItems_perm inst S₁).mem_iff, Finset.mem_toList]

@[simp]
theorem twoByTwoTempItems_length (inst : CBPPInstance ι κ) (S₁ : Finset ι) :
    (twoByTwoTempItems inst S₁).length = S₁.card := by
  rw [(twoByTwoTempItems_perm inst S₁).length_eq, Finset.length_toList]

theorem twoByTwoTempItems_pairwise (inst : CBPPInstance ι κ) (S₁ : Finset ι) :
    (twoByTwoTempItems inst S₁).Pairwise (fun a b ↦ inst.weight a ≤ inst.weight b) := by
  classical
  rw [twoByTwoTempItems_def]
  exact mergeSort_pairwise_rel (fun a b ↦ inst.weight a ≤ inst.weight b) _
    (fun _ _ _ h1 h2 ↦ le_trans h1 h2) (fun _ _ ↦ le_total _ _) _

/-- Temporary bins `insert a Bbar` for `a ∈ twoByTwoTempItems inst S₁`. -/
noncomputable def twoByTwoTempBins [DecidableEq ι] (inst : CBPPInstance ι κ)
    (Bbar S₁ : Finset ι) : List (Finset ι) := (twoByTwoTempItems inst S₁).map (insert · Bbar)

theorem twoByTwoTempBins_def [DecidableEq ι] (inst : CBPPInstance ι κ) (Bbar S₁ : Finset ι) :
    twoByTwoTempBins inst Bbar S₁ = (twoByTwoTempItems inst S₁).map (insert · Bbar) := by
  rw [twoByTwoTempBins]

@[simp]
theorem twoByTwoTempBins_length [DecidableEq ι] (inst : CBPPInstance ι κ) (Bbar S₁ : Finset ι) :
    (twoByTwoTempBins inst Bbar S₁).length = S₁.card := by
  rw [twoByTwoTempBins_def, List.length_map, twoByTwoTempItems_length]

theorem twoByTwoTempBins_pairwise [DecidableEq ι] (inst : CBPPInstance ι κ)
    {Bbar S₁ : Finset ι} (hdisj : Disjoint Bbar S₁) :
    (twoByTwoTempBins inst Bbar S₁).Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A) := by
  rw [twoByTwoTempBins_def, List.pairwise_map]
  refine (twoByTwoTempItems_pairwise inst S₁).imp_of_mem fun {a b} ha hb hle ↦ ?_
  rw [resCap_moveItemBin_dst (Finset.disjoint_right.mp hdisj
      ((twoByTwoTempItems_mem_iff inst S₁ a).mp ha)),
    resCap_moveItemBin_dst (Finset.disjoint_right.mp hdisj
      ((twoByTwoTempItems_mem_iff inst S₁ b).mp hb))]; linarith

/-- Items of `S₂` sorted in non-increasing order of weight. -/
noncomputable def twoByTwoCandItems (inst : CBPPInstance ι κ) (S₂ : Finset ι) : List ι := by
  classical
  exact S₂.toList.mergeSort (fun a b ↦ decide (inst.weight b ≤ inst.weight a))

theorem twoByTwoCandItems_def (inst : CBPPInstance ι κ) (S₂ : Finset ι) :
    twoByTwoCandItems inst S₂ = (by
      classical
      exact S₂.toList.mergeSort (fun a b ↦ decide (inst.weight b ≤ inst.weight a))) := by
  rw [twoByTwoCandItems]

theorem twoByTwoCandItems_mem_iff (inst : CBPPInstance ι κ) (S₂ : Finset ι) (b : ι) :
    b ∈ twoByTwoCandItems inst S₂ ↔ b ∈ S₂ := by
  classical
  rw [twoByTwoCandItems_def, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]

@[simp]
theorem twoByTwoCandItems_length (inst : CBPPInstance ι κ) (S₂ : Finset ι) :
    (twoByTwoCandItems inst S₂).length = S₂.card := by
  classical
  rw [twoByTwoCandItems_def, (List.mergeSort_perm _ _).length_eq, Finset.length_toList]

theorem twoByTwoCandItems_pairwise (inst : CBPPInstance ι κ) (S₂ : Finset ι) :
    (twoByTwoCandItems inst S₂).Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a) := by
  classical
  rw [twoByTwoCandItems_def]; exact mergeSort_pairwise_ge inst.weight _ _

/-- 1-based exclusion bin index of `insert b Bbar` inside `twoByTwoTempBins inst Bbar S₁` (`0`
if absent), ensuring `a ≠ b`. -/
noncomputable def twoByTwoExclBin [DecidableEq ι] (inst : CBPPInstance ι κ)
    (Bbar S₁ : Finset ι) (b : ι) : ℕ := by
  classical
  exact if insert b Bbar ∈ twoByTwoTempBins inst Bbar S₁
    then (twoByTwoTempBins inst Bbar S₁).idxOf (insert b Bbar) + 1 else 0

theorem twoByTwoExclBin_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (Bbar S₁ : Finset ι) (b : ι) :
    twoByTwoExclBin inst Bbar S₁ b = (by
      classical
      exact if insert b Bbar ∈ twoByTwoTempBins inst Bbar S₁
        then (twoByTwoTempBins inst Bbar S₁).idxOf (insert b Bbar) + 1 else 0) := by
  rw [twoByTwoExclBin]

private lemma twoByTwoExclBin_ne_iff [DecidableEq ι] (inst : CBPPInstance ι κ)
    {Bbar S₁ : Finset ι} (hdisj : Disjoint Bbar S₁) {b : ι} (hb : b ∉ Bbar)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ (twoByTwoTempItems inst S₁).length) :
    r ≠ twoByTwoExclBin inst Bbar S₁ b ↔ (twoByTwoTempItems inst S₁)[r - 1]'(by omega) ≠ b := by
  classical
  have hlen : (twoByTwoTempBins inst Bbar S₁).length = (twoByTwoTempItems inst S₁).length := by simp
  have hnodup : (twoByTwoTempBins inst Bbar S₁).Nodup := by
    rw [twoByTwoTempBins_def]
    exact (twoByTwoTempItems_nodup inst S₁).map_on fun x hx y hy heq ↦
      (insert_inj_of_notMem hdisj ((twoByTwoTempItems_mem_iff inst S₁ x).mp hx)
        (Finset.disjoint_right.mp hdisj ((twoByTwoTempItems_mem_iff inst S₁ y).mp hy))).mp heq
  have hget_m : (twoByTwoTempBins inst Bbar S₁)[r - 1]'(by omega) =
      insert ((twoByTwoTempItems inst S₁)[r - 1]'(by omega)) Bbar := by
    simp only [twoByTwoTempBins_def, List.getElem_map]
  have hmem_iff : insert b Bbar ∈ twoByTwoTempBins inst Bbar S₁ ↔ b ∈ S₁ := by
    rw [twoByTwoTempBins_def, List.mem_map]
    refine ⟨fun ⟨a, ha, heq⟩ ↦ ?_,
      fun hb1 ↦ ⟨b, (twoByTwoTempItems_mem_iff inst S₁ b).mpr hb1, rfl⟩⟩
    have ha' := (twoByTwoTempItems_mem_iff inst S₁ a).mp ha
    rw [← (insert_inj_of_notMem hdisj ha' hb).mp heq]; exact ha'
  have ha_mem :=
    (twoByTwoTempItems_mem_iff inst S₁ ((twoByTwoTempItems inst S₁)[r - 1]'(by omega))).mp
      (List.getElem_mem (l := twoByTwoTempItems inst S₁) (n := r - 1) (by omega))
  rw [twoByTwoExclBin_def]
  by_cases hb1 : b ∈ S₁
  · have hmem_t := hmem_iff.mpr hb1; rw [ite_eq_left hmem_t]
    have hidx_lt := List.idxOf_lt_length_of_mem hmem_t; have hget_idx := List.getElem_idxOf hidx_lt
    refine ⟨fun hne heq ↦ hne ?_, fun hne heq ↦ hne ?_⟩
    · have hidx_eq := (List.Nodup.getElem_inj_iff hnodup).mp
        ((hget_m.trans (congrArg (insert · Bbar) heq)).trans hget_idx.symm)
      omega
    · have hidx : r - 1 = (twoByTwoTempBins inst Bbar S₁).idxOf (insert b Bbar) := by omega
      have hbin : (twoByTwoTempBins inst Bbar S₁)[r - 1]'(by omega) = insert b Bbar := by
        simp [hidx, hget_idx]
      rw [hget_m] at hbin; exact (insert_inj_of_notMem hdisj ha_mem hb).mp hbin
  · rw [ite_eq_right (fun hm ↦ hb1 (hmem_iff.mp hm))]
    exact ⟨fun _ heq ↦ hb1 (heq ▸ ha_mem), fun _ ↦ by omega⟩

/-- Candidate pairs `(a, b) ∈ S₁ × S₂` returned by `auxMoveOverAlg`. -/
noncomputable def twoByTwoAuxMoves [DecidableEq ι] (inst : CBPPInstance ι κ)
    (Bbar S₁ S₂ : Finset ι) : List (ι × ι) :=
  let items₁ := twoByTwoTempItems inst S₁
  (auxMoveOverAlgMoves inst (twoByTwoCandItems inst S₂) (twoByTwoTempBins inst Bbar S₁)
    (twoByTwoExclBin inst Bbar S₁)).filterMap fun p ↦
      if h : 1 ≤ p.2 ∧ p.2 ≤ items₁.length then some (items₁[p.2 - 1]'(by omega), p.1) else none

theorem twoByTwoAuxMoves_def [DecidableEq ι] (inst : CBPPInstance ι κ) (Bbar S₁ S₂ : Finset ι) :
    twoByTwoAuxMoves inst Bbar S₁ S₂ =
      let items₁ := twoByTwoTempItems inst S₁
      (auxMoveOverAlgMoves inst (twoByTwoCandItems inst S₂) (twoByTwoTempBins inst Bbar S₁)
        (twoByTwoExclBin inst Bbar S₁)).filterMap fun p ↦
          if h : 1 ≤ p.2 ∧ p.2 ≤ items₁.length then
            some (items₁[p.2 - 1]'(by omega), p.1) else none := by rw [twoByTwoAuxMoves]

/-- Best two-item move `(a*, b*) ∈ S₁ × S₂` selected via `auxMoveOverAlg` and
`twoByTwoMoveScore`. -/
noncomputable def twoByTwoAuxSelect [DecidableEq ι] (inst : CBPPInstance ι κ)
    (s0Card sg0Card : ℕ) (Bbar rem S₁ S₂ : Finset ι) (g : κ) : Option (ι × ι) :=
  listArgminBy? (fun p : ι × ι ↦ twoByTwoMoveScore inst s0Card sg0Card Bbar rem g (Sum.inr p))
    (twoByTwoAuxMoves inst Bbar S₁ S₂)

theorem twoByTwoAuxSelect_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (s0Card sg0Card : ℕ) (Bbar rem S₁ S₂ : Finset ι) (g : κ) :
    twoByTwoAuxSelect inst s0Card sg0Card Bbar rem S₁ S₂ g =
      listArgminBy? (fun p : ι × ι ↦ twoByTwoMoveScore inst s0Card sg0Card Bbar rem g (Sum.inr p))
        (twoByTwoAuxMoves inst Bbar S₁ S₂) := by rw [twoByTwoAuxSelect]

/-- Linear `O(|S₁| + |S₂|)` step bound for the Two-by-Two block pass using `auxMoveOverAlg`. -/
theorem twoByTwo_auxMoveOver_steps_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    (Bbar S₁ S₂ : Finset ι) :
    (auxMoveOverAlg inst (twoByTwoCandItems inst S₂) (twoByTwoTempBins inst Bbar S₁)
      (twoByTwoExclBin inst Bbar S₁)).totalSteps ≤ 4 * S₂.card + 2 * S₁.card := by
  simpa [twoByTwoCandItems_length, twoByTwoTempBins_length] using auxMoveOverAlg_steps_le inst
    (twoByTwoCandItems inst S₂) (twoByTwoTempBins inst Bbar S₁) (twoByTwoExclBin inst Bbar S₁)

private lemma twoByTwoMoveScore_inr [DecidableEq ι] [DecidableEq κ] (inst : CBPPInstance ι κ)
    (s0Card sg0Card : ℕ) (Bbar rem : Finset ι) (g : κ) (a b : ι) :
    twoByTwoMoveScore inst s0Card sg0Card Bbar rem g (Sum.inr (a, b)) =
      twoByTwoScore inst.capacity (inst.resCap Bbar) (inst.weight a) (inst.weight b)
        ((rem.erase a).erase b).card
        (((rem.erase a).erase b).filter fun x ↦ inst.color x = g).card s0Card sg0Card := by
  classical
  change twoByTwoScore _ _ _ _ _ _ _ _ = _
  refine congrArg (fun k ↦ twoByTwoScore _ _ _ _ _ k _ _) (congrArg Finset.card ?_)
  ext x; simp

private lemma twoByTwo_auxMoveOver_item_spec [DecidableEq ι] [DecidableEq κ]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) {Bbar rem S₁ S₂ : Finset ι} {g : κ}
    (hBbar : inst.IsPattern Bbar) (hdisj : Disjoint Bbar rem)
    (hS₁ : S₁ = rem.filter (fun x ↦ inst.color x = g) ∨
      S₁ = rem.filter (fun x ↦ inst.color x ≠ g))
    (hS₂ : S₂ = rem.filter (fun x ↦ inst.color x = g) ∨
      S₂ = rem.filter (fun x ↦ inst.color x ≠ g)) :
    ∀ b ∈ S₂,
      let items₁ := twoByTwoTempItems inst S₁
      let t := auxMoveOverOne inst (twoByTwoTempBins inst Bbar S₁)
        (twoByTwoExclBin inst Bbar S₁) b
      (1 ≤ t ↔ ∃ a ∈ S₁, a ≠ b ∧ inst.IsPattern (insert b (insert a Bbar))) ∧
      (∀ (ht1 : 1 ≤ t) (ht2 : t ≤ items₁.length),
        let as := items₁[t - 1]'(by omega)
        as ∈ S₁ ∧ as ≠ b ∧ inst.IsPattern (insert b (insert as Bbar)) ∧
          ∀ a ∈ S₁, a ≠ b → inst.IsPattern (insert b (insert a Bbar)) →
            inst.weight a ≤ inst.weight as ∧
            twoByTwoMoveScore inst s0Card sg0Card Bbar rem g (Sum.inr (as, b)) ≤
              twoByTwoMoveScore inst s0Card sg0Card Bbar rem g (Sum.inr (a, b))) := by
  have hS₁_sub : S₁ ⊆ rem := by rcases hS₁ with rfl | rfl <;> exact Finset.filter_subset _ _
  have hS₂_sub : S₂ ⊆ rem := by rcases hS₂ with rfl | rfl <;> exact Finset.filter_subset _ _
  have hdisj₁ : Disjoint Bbar S₁ := hdisj.mono_right hS₁_sub
  have hlen_ti : (twoByTwoTempBins inst Bbar S₁).length = (twoByTwoTempItems inst S₁).length := by
    simp
  have hpat_iff : ∀ {a b : ι}, a ∈ S₁ → b ∈ S₂ → a ≠ b →
      (inst.IsPattern (insert b (insert a Bbar)) ↔
        inst.weight b ≤ inst.resCap (insert a Bbar) ∧
        tightColorOver (insert a Bbar) inst.color ≠ some (inst.color b)) := by
    intro a b ha hb hne
    have haB := Finset.disjoint_right.mp hdisj (hS₁_sub ha)
    have hba : b ∉ insert a Bbar := fun hm ↦
      (Finset.mem_insert.mp hm).elim hne.symm (Finset.disjoint_right.mp hdisj (hS₂_sub hb))
    rw [CBPPInstance.isPattern_iff, Finset.sum_insert hba, Finset.sum_insert haB,
      resCap_moveItemBin_dst haB, CBPPInstance.resCap_apply,
      hasNonAdjColorPerm_insert_insert_iff hBbar.2 haB hba]
    exact and_congr_left fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  intro b hb
  have hbB := Finset.disjoint_right.mp hdisj (hS₂_sub hb)
  have hcorr := auxMoveOverOne_correct inst (twoByTwoTempBins_pairwise inst hdisj₁)
    (twoByTwoExclBin inst Bbar S₁) b
  dsimp only at hcorr
  let t := auxMoveOverOne inst (twoByTwoTempBins inst Bbar S₁) (twoByTwoExclBin inst Bbar S₁) b
  have ht_i1 : t ≤ (twoByTwoTempItems inst S₁).length := hlen_ti ▸ hcorr.1
  have hfit_idx : ∀ {a : ι}, a ∈ S₁ → a ≠ b → inst.IsPattern (insert b (insert a Bbar)) →
      ∃ k, ∃ hk : k < (twoByTwoTempItems inst S₁).length,
        (twoByTwoTempItems inst S₁)[k]'hk = a ∧ k + 1 ≤ t := fun {a} ha hne hpat ↦ by
    obtain ⟨hfit, htc⟩ := (hpat_iff ha hb hne).mp hpat
    obtain ⟨k, hk, hget_k⟩ := List.getElem_of_mem ((twoByTwoTempItems_mem_iff inst S₁ a).mpr ha)
    have hne_e := (twoByTwoExclBin_ne_iff inst hdisj₁ hbB (by omega) hk).mpr (hget_k.symm ▸ hne)
    have hfit' : inst.weight b ≤ inst.resCap ((twoByTwoTempBins inst Bbar S₁)[k]'(hlen_ti ▸ hk)) :=
      by simp only [twoByTwoTempBins_def, List.getElem_map, hget_k]; exact hfit
    have htc' : tightColorOver ((twoByTwoTempBins inst Bbar S₁)[k]'(hlen_ti ▸ hk)) inst.color ≠
        some (inst.color b) := by
      simp only [twoByTwoTempBins_def, List.getElem_map, hget_k]; exact htc
    exact ⟨k, hk, hget_k, hcorr.2.2.1 (k + 1) (by omega) (by omega) hne_e hfit' htc'⟩
  have hget_fn : ∀ (k : ℕ) (hk1 : k < (twoByTwoTempBins inst Bbar S₁).length)
      (hk2 : k < (twoByTwoTempItems inst S₁).length),
      (twoByTwoTempBins inst Bbar S₁)[k]'hk1 =
        insert ((twoByTwoTempItems inst S₁)[k]'hk2) Bbar :=
    fun k hk1 hk2 ↦ by simp only [twoByTwoTempBins_def, List.getElem_map]
  refine ⟨⟨fun ht1 ↦ ?_, fun ⟨_, ha, hne, hpat⟩ ↦ ?_⟩, fun ht1 ht2 ↦ ?_⟩
  · obtain ⟨hne_e, hfit, htc⟩ := hcorr.2.1 ht1
    let as := (twoByTwoTempItems inst S₁)[t - 1]'(by omega)
    have has_S₁ := (twoByTwoTempItems_mem_iff inst S₁ as).mp (List.getElem_mem _)
    have hne_ab := (twoByTwoExclBin_ne_iff inst hdisj₁ hbB ht1 ht_i1).mp hne_e
    have hget_t : (twoByTwoTempBins inst Bbar S₁)[t - 1]'(by omega) = insert as Bbar :=
      hget_fn (t - 1) (by omega) (by omega)
    exact ⟨as, has_S₁, hne_ab, (hpat_iff has_S₁ hb hne_ab).mpr
      ⟨hget_t ▸ hfit, hget_t ▸ htc⟩⟩
  · obtain ⟨_, _, _, hle⟩ := hfit_idx ha hne hpat; omega
  · dsimp only; let as := (twoByTwoTempItems inst S₁)[t - 1]'(by omega)
    obtain ⟨hne_e, hfit_t, htc_t⟩ := hcorr.2.1 ht1
    have has_S₁ := (twoByTwoTempItems_mem_iff inst S₁ as).mp (List.getElem_mem _)
    have hne_sb := (twoByTwoExclBin_ne_iff inst hdisj₁ hbB ht1 ht2).mp hne_e
    have hget_t : (twoByTwoTempBins inst Bbar S₁)[t - 1]'(by omega) = insert as Bbar :=
      hget_fn (t - 1) (by omega) (by omega)
    have hfit_s : inst.weight b ≤ inst.resCap (insert as Bbar) := hget_t ▸ hfit_t
    have htc_s : tightColorOver (insert as Bbar) inst.color ≠ some (inst.color b) :=
      hget_t ▸ htc_t
    refine ⟨has_S₁, hne_sb, (hpat_iff has_S₁ hb hne_sb).mpr ⟨hfit_s, htc_s⟩,
      fun a ha hne_ab hpat_a ↦ ?_⟩
    obtain ⟨k, hk, rfl, hle_t⟩ := hfit_idx ha hne_ab hpat_a
    have hw_le : inst.weight ((twoByTwoTempItems inst S₁)[k]'hk) ≤ inst.weight as := by
      by_cases heq : k = t - 1
      · exact le_of_eq (congrArg inst.weight (by dsimp only [as]; congr 1))
      · exact (List.pairwise_iff_getElem.mp (twoByTwoTempItems_pairwise inst S₁))
          k (t - 1) hk (by omega) (by omega)
    refine ⟨hw_le, ?_⟩; rw [twoByTwoMoveScore_inr, twoByTwoMoveScore_inr]
    have hfit_s' : inst.weight as + inst.weight b ≤ inst.resCap Bbar := by
      rw [resCap_moveItemBin_dst (Finset.disjoint_right.mp hdisj (hS₁_sub has_S₁))] at hfit_s
      linarith
    have hfit_a' : inst.weight ((twoByTwoTempItems inst S₁)[k]'hk) + inst.weight b ≤
        inst.resCap Bbar := by
      obtain ⟨hfit_a, _⟩ := (hpat_iff ha hb hne_ab).mp hpat_a
      rw [resCap_moveItemBin_dst (Finset.disjoint_right.mp hdisj (hS₁_sub ha))] at hfit_a; linarith
    exact (twoByTwoScore_le_iff_of_colorClass inst.hcap inst.weight rem inst.color g s0Card sg0Card
      S₁ S₂ hS₁ hS₂ has_S₁ hb hne_sb ha hb hne_ab hfit_s' hfit_a').mpr (by linarith)

/-- Two-by-Two `auxMoveOverAlg` equivalence: for any valid pattern `Bbar` disjoint from `rem`
and any color-class block `(S₁, S₂)`, running `auxMoveOverAlg` on `twoByTwoCandItems inst S₂`
and `twoByTwoTempBins inst Bbar S₁` with `twoByTwoExclBin` finds for every `b ∈ S₂` the fullest
valid temporary bin `insert a_s Bbar` (`a_s ∈ S₁`, `a_s ≠ b`), and `twoByTwoAuxSelect` attains the
global minimum `twoByTwoMoveScore` across all valid `(a, b) ∈ S₁ × S₂`. -/
theorem twoByTwo_auxMoveOver_equiv [DecidableEq ι] [DecidableEq κ] (inst : CBPPInstance ι κ)
    (s0Card sg0Card : ℕ) {Bbar rem S₁ S₂ : Finset ι} {g : κ}
    (hBbar : inst.IsPattern Bbar) (hdisj : Disjoint Bbar rem)
    (hS₁ : S₁ = rem.filter (fun x ↦ inst.color x = g) ∨
      S₁ = rem.filter (fun x ↦ inst.color x ≠ g))
    (hS₂ : S₂ = rem.filter (fun x ↦ inst.color x = g) ∨
      S₂ = rem.filter (fun x ↦ inst.color x ≠ g)) :
    (∀ b ∈ S₂,
      let items₁ := twoByTwoTempItems inst S₁
      let temp := twoByTwoTempBins inst Bbar S₁
      let excl := twoByTwoExclBin inst Bbar S₁
      let t := auxMoveOverOne inst temp excl b
      (1 ≤ t ↔ ∃ a ∈ S₁, a ≠ b ∧ inst.IsPattern (insert b (insert a Bbar))) ∧
      (∀ (ht1 : 1 ≤ t) (ht2 : t ≤ items₁.length),
        let as := items₁[t - 1]'(by omega)
        as ∈ S₁ ∧ as ≠ b ∧ inst.IsPattern (insert b (insert as Bbar)) ∧
          ∀ a ∈ S₁, a ≠ b → inst.IsPattern (insert b (insert a Bbar)) →
            inst.weight a ≤ inst.weight as ∧
            twoByTwoMoveScore inst s0Card sg0Card Bbar rem g (Sum.inr (as, b)) ≤
              twoByTwoMoveScore inst s0Card sg0Card Bbar rem g (Sum.inr (a, b)))) ∧
    (twoByTwoAuxSelect inst s0Card sg0Card Bbar rem S₁ S₂ g = none ↔
      ∀ a ∈ S₁, ∀ b ∈ S₂, a ≠ b → ¬ inst.IsPattern (insert b (insert a Bbar))) ∧
    (∀ a_s b_s,
      twoByTwoAuxSelect inst s0Card sg0Card Bbar rem S₁ S₂ g = some (a_s, b_s) →
      a_s ∈ S₁ ∧ b_s ∈ S₂ ∧ a_s ≠ b_s ∧ inst.IsPattern (insert b_s (insert a_s Bbar)) ∧
        ∀ a ∈ S₁, ∀ b ∈ S₂, a ≠ b → inst.IsPattern (insert b (insert a Bbar)) →
          twoByTwoMoveScore inst s0Card sg0Card Bbar rem g (Sum.inr (a_s, b_s)) ≤
            twoByTwoMoveScore inst s0Card sg0Card Bbar rem g (Sum.inr (a, b))) := by
  have hS₁_sub : S₁ ⊆ rem := by rcases hS₁ with rfl | rfl <;> exact Finset.filter_subset _ _
  have hdisj₁ : Disjoint Bbar S₁ := hdisj.mono_right hS₁_sub
  have hitem_spec := twoByTwo_auxMoveOver_item_spec inst s0Card sg0Card hBbar hdisj hS₁ hS₂
  have hlen_ti : (twoByTwoTempBins inst Bbar S₁).length = (twoByTwoTempItems inst S₁).length := by
    simp
  have hmoves_valid : ∀ {a b : ι}, (a, b) ∈ twoByTwoAuxMoves inst Bbar S₁ S₂ →
      a ∈ S₁ ∧ b ∈ S₂ ∧ a ≠ b ∧ inst.IsPattern (insert b (insert a Bbar)) := by
    intro a b hm; rw [twoByTwoAuxMoves_def] at hm; dsimp only at hm
    rcases List.mem_filterMap.mp hm with ⟨p, hp, hpeq⟩
    split_ifs at hpeq with hcond; cases Option.some.inj hpeq
    have hp_mem := (auxMoveOverAlgMoves_mem_iff inst (twoByTwoCandItems_pairwise inst S₂)
      (twoByTwoTempBins_pairwise inst hdisj₁) (twoByTwoExclBin inst Bbar S₁)).mp hp
    have hb := (twoByTwoCandItems_mem_iff inst S₂ p.1).mp hp_mem.1
    have hsp := hitem_spec p.1 hb; dsimp only at hsp
    have hp2_eq : p.2 = auxMoveOverOne inst (twoByTwoTempBins inst Bbar S₁)
        (twoByTwoExclBin inst Bbar S₁) p.1 := hp_mem.2.1
    obtain ⟨ha, hne, hpat, _⟩ := hsp.2 (hp2_eq ▸ hcond.1) (hp2_eq ▸ hcond.2)
    have hget : (twoByTwoTempItems inst S₁)[p.2 - 1]'(by omega) =
        (twoByTwoTempItems inst S₁)[auxMoveOverOne inst (twoByTwoTempBins inst Bbar S₁)
          (twoByTwoExclBin inst Bbar S₁) p.1 - 1]'(by omega) := by congr 1; omega
    rw [← hget] at ha hne hpat; exact ⟨ha, hb, hne, hpat⟩
  have hmoves_dom : ∀ {a b : ι}, a ∈ S₁ → b ∈ S₂ → a ≠ b →
      inst.IsPattern (insert b (insert a Bbar)) →
      ∃ as : ι, (as, b) ∈ twoByTwoAuxMoves inst Bbar S₁ S₂ ∧
        twoByTwoMoveScore inst s0Card sg0Card Bbar rem g (Sum.inr (as, b)) ≤
          twoByTwoMoveScore inst s0Card sg0Card Bbar rem g (Sum.inr (a, b)) := by
    intro a b ha hb hne hpat
    have hsp := hitem_spec b hb; dsimp only at hsp
    have ht1 := hsp.1.mpr ⟨a, ha, hne, hpat⟩
    have ht2 : auxMoveOverOne inst (twoByTwoTempBins inst Bbar S₁)
        (twoByTwoExclBin inst Bbar S₁) b ≤ (twoByTwoTempItems inst S₁).length :=
      hlen_ti ▸ auxMoveOverOne_le_length inst (twoByTwoTempBins inst Bbar S₁)
        (twoByTwoExclBin inst Bbar S₁) b
    have hm_aux := (auxMoveOverAlgMoves_mem_iff inst (twoByTwoCandItems_pairwise inst S₂)
      (twoByTwoTempBins_pairwise inst hdisj₁) (twoByTwoExclBin inst Bbar S₁)).mpr
      ⟨(twoByTwoCandItems_mem_iff inst S₂ b).mpr hb, rfl, ht1⟩
    refine ⟨(twoByTwoTempItems inst S₁)[auxMoveOverOne inst (twoByTwoTempBins inst Bbar S₁)
        (twoByTwoExclBin inst Bbar S₁) b - 1]'(by omega), ?_,
      ((hsp.2 ht1 ht2).2.2.2 a ha hne hpat).2⟩
    rw [twoByTwoAuxMoves_def]
    exact List.mem_filterMap.mpr ⟨(b, auxMoveOverOne inst (twoByTwoTempBins inst Bbar S₁)
        (twoByTwoExclBin inst Bbar S₁) b), hm_aux,
      by dsimp only; rw [dite_eq_left ⟨ht1, ht2⟩]⟩
  refine ⟨hitem_spec, ?_, ?_⟩
  · rw [twoByTwoAuxSelect_def, listArgminBy_eq_none_iff]
    exact ⟨fun hnil a ha b hb hne hpat ↦ by
        obtain ⟨as, hm, _⟩ := hmoves_dom ha hb hne hpat; rw [hnil] at hm; simp at hm,
      fun hnone ↦ List.eq_nil_iff_forall_not_mem.mpr fun ⟨a, b⟩ hp ↦ by
        obtain ⟨ha, hb, hne, hpat⟩ := hmoves_valid hp; exact hnone a ha b hb hne hpat⟩
  · intro a_s b_s hsome; rw [twoByTwoAuxSelect_def] at hsome
    obtain ⟨has, hbs, hne_s, hpat_s⟩ := hmoves_valid (listArgminBy_mem _ hsome)
    refine ⟨has, hbs, hne_s, hpat_s, fun a ha b hb hne hpat ↦ ?_⟩
    obtain ⟨as', hm', hdom⟩ := hmoves_dom ha hb hne hpat
    exact le_trans (listArgminBy_le _ hsome (as', b) hm') hdom

end TwoByTwoAuxBridge

end Papers.arxiv_2310_04471
