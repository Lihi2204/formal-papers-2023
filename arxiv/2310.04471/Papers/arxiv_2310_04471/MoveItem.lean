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

public import Papers.arxiv_2310_04471.MoveNeighborhoods
public import Papers.arxiv_2310_04471.InitialHeuristics.BestFit

import Mathlib.Tactic.Linarith

/-!
# Move-Item Neighborhood

Formalization of the Section 6.2.1 Move-Item neighborhood (`sn-article.tex:308-314`) from
da Silva, Borges, and Schouery, *Fast Neighborhood Search Heuristics for the Colored Bin Packing
Problem* (`arXiv:2310.04471v2`), verified under standard Lean axioms. The Hard BFD and
Two-by-Two Auxiliary Algorithm bridges live in `AuxBridges.lean`:

1. **Move-Item neighborhood (`IsValidMoveItem`, `applyMoveItem`)**: feasibility characterization,
   residual-capacity formulas (`resCap_moveItemBin_src`, `resCap_moveItemBin_dst`),
   pattern preservation, bin count transition (`applyMoveItem_bins_length`), fixed-item residual
   dominance (`applyMoveItem_dominance_of_resCap_le`, `applyMoveItem_dominance_of_resCap_lt`),
   and exact improvement criterion (`applyMoveItem_objH_lt_iff`).
2. **Quadratic and linear-time search (`moveItemQuad`, `moveItemFast`)**: equivalence of the
   `O(n^2)` scan (`sn-article.tex:311`) and the `Θ(n)` Auxiliary Algorithm implementation
   (`sn-article.tex:313`, `moveItemFast_steps_ge`, `moveItemFast_steps_le`,
   `moveItemFast_steps_theta`, `moveItemFast_correct`, `moveItemQuad_obj_eq_moveItemFast`), plus
   best-improvement local search (`bestMoveItemPacking`).

## Source correspondence

- `sn-article.tex:308-314` (Section 6.2.1, Move-Item neighborhood): `IsValidMoveItem`,
  `applyMoveItem`, dominance and improvement criteria, `moveItemQuad`, `moveItemFast`,
  `bestMoveItemPacking`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section SharedHelpers

private lemma not_mem_binOf_of_ne {ι κ : Type*} [Fintype ι]
    {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i : ι} {B : Finset ι}
    (hB : B ∈ S.bins) (hne : B ≠ binOf S i) : i ∉ B :=
  fun hi ↦ hne (eq_binOf_of_mem hB hi)

private lemma pairwise_filterMap {α β : Type*} {R : α → α → Prop} {R' : β → β → Prop}
    (f : α → Option β) :
    ∀ {l : List α}, l.Pairwise R →
      (∀ a ∈ l, ∀ b ∈ l, R a b → ∀ a' ∈ f a, ∀ b' ∈ f b, R' a' b') →
      (l.filterMap f).Pairwise R'
  | [], _, _ => List.Pairwise.nil
  | a :: t, hp, hrel => by
    rw [List.pairwise_cons] at hp
    have htail := pairwise_filterMap f hp.2 fun u hu v hv huv u' hu' v' hv' ↦
      hrel u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv) huv u' hu' v' hv'
    cases hfa : f a with
    | none => simpa [List.filterMap_cons, hfa] using htail
    | some a' =>
      rw [List.filterMap_cons, hfa]; refine List.pairwise_cons.mpr ⟨fun b' hb' ↦ ?_, htail⟩
      rcases List.mem_filterMap.mp hb' with ⟨b, hb, hfb⟩
      exact hrel a List.mem_cons_self b (List.mem_cons_of_mem a hb) (hp.1 b hb) a' hfa b' hfb

private lemma length_filterMap_of_all_isSome {α β : Type*} (f : α → Option β) :
    ∀ {l : List α}, (∀ x ∈ l, (f x).isSome) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | a :: t, hall => by
    rcases Option.isSome_iff_exists.mp (hall a List.mem_cons_self) with ⟨a', hfa⟩
    simp only [List.filterMap_cons, hfa, List.length_cons]
    exact congrArg Nat.succ
      (length_filterMap_of_all_isSome f fun x hx ↦ hall x (List.mem_cons_of_mem a hx))

private lemma length_filterMap_of_nodup_none_at {α β : Type*} {l : List α} (hnd : l.Nodup)
    (f : α → Option β) {x₀ : α} (hx₀ : x₀ ∈ l) (hnone : f x₀ = none)
    (hsome : ∀ x ∈ l, x ≠ x₀ → (f x).isSome) :
    (l.filterMap f).length = l.length - 1 := by
  induction l with
  | nil => simp at hx₀
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx₀ with rfl | hxt
    · rw [List.filterMap_cons, hnone, List.length_cons, Nat.add_sub_cancel]
      exact length_filterMap_of_all_isSome f fun x hx ↦
        hsome x (List.mem_cons_of_mem x₀ hx) fun heq ↦ hnd.1 (heq ▸ hx)
    · rcases Option.isSome_iff_exists.mp
          (hsome a List.mem_cons_self fun heq ↦ hnd.1 (heq ▸ hxt)) with ⟨a', hfa⟩
      have iht := ih hnd.2 hxt fun x hx hne ↦ hsome x (List.mem_cons_of_mem a hx) hne
      have hpos : 1 ≤ t.length := List.length_pos_of_mem hxt
      simp only [List.filterMap_cons, hfa, List.length_cons, iht]; omega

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

private lemma filterMap_eq_map_some {α β : Type*} (f : α → Option β) :
    ∀ {L : List α} {g : α → β}, (∀ x ∈ L, f x = some (g x)) → L.filterMap f = L.map g
  | [], _, _ => rfl
  | a :: t, g, h => by
    simp only [List.filterMap_cons, h a List.mem_cons_self, List.map_cons]
    exact congrArg _ (filterMap_eq_map_some f fun x hx ↦ h x (List.mem_cons_of_mem a hx))

end SharedHelpers

section MoveItemDefinitions

variable {ι κ : Type*} [Fintype ι]

/-- Validity predicate for a Move-Item move `(i, B)` in packing `S`: `B ∈ S.bins`, `B ≠ binOf S i`,
`inst.weight i ≤ inst.resCap B`, `B` does not have tight color `inst.color i`, and
`(binOf S i).erase i` admits a non-adjacent color permutation. -/
def IsValidMoveItem [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) (B : Finset ι) : Prop :=
  B ∈ S.bins ∧ B ≠ binOf S i ∧ inst.weight i ≤ inst.resCap B ∧
  B.tightColor inst.color ≠ some (inst.color i) ∧
  ((binOf S i).erase i).HasNonAdjColorPerm inst.color

theorem isValidMoveItem_iff [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) (B : Finset ι) :
    IsValidMoveItem inst S i B ↔
      B ∈ S.bins ∧ B ≠ binOf S i ∧ inst.weight i ≤ inst.resCap B ∧
      B.tightColor inst.color ≠ some (inst.color i) ∧
      ((binOf S i).erase i).HasNonAdjColorPerm inst.color := Iff.rfl

/-- Residual capacity of the source bin `(binOf S i).erase i` after removing `i`. -/
theorem resCap_moveItemBin_src [DecidableEq ι] {inst : CBPPInstance ι κ}
    (S : CBPPPacking inst) (i : ι) :
    inst.resCap ((binOf S i).erase i) = inst.resCap (binOf S i) + inst.weight i := by
  rw [CBPPInstance.resCap_apply, CBPPInstance.resCap_apply,
    Finset.sum_erase_eq_sub (mem_binOf S i)]; ring

/-- Residual capacity of the destination bin `insert i B` when `i ∉ B`. -/
theorem resCap_moveItemBin_dst [DecidableEq ι] {inst : CBPPInstance ι κ}
    {B : Finset ι} {i : ι} (hi : i ∉ B) :
    inst.resCap (insert i B) = inst.resCap B - inst.weight i := by
  rw [CBPPInstance.resCap_apply, CBPPInstance.resCap_apply, Finset.sum_insert hi]; ring

/-- For a valid Move-Item move `(i, B)`, inserting `i` into `B` yields a valid CBPP pattern. -/
theorem IsValidMoveItem.to_isPattern_insert [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i : ι} {B : Finset ι} (h : IsValidMoveItem inst S i B) :
    inst.IsPattern (insert i B) := by
  rw [isValidMoveItem_iff] at h
  exact (isPattern_insert_iff (S.valid B h.1) (not_mem_binOf_of_ne h.1 h.2.1)).mpr
    ⟨h.2.2.1, h.2.2.2.1⟩

/-- For a valid Move-Item move `(i, B)`, removing `i` from `binOf S i` yields a valid CBPP
pattern. -/
theorem IsValidMoveItem.to_isPattern_erase [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i : ι} {B : Finset ι} (h : IsValidMoveItem inst S i B) :
    inst.IsPattern ((binOf S i).erase i) := by
  rw [isValidMoveItem_iff] at h; rw [CBPPInstance.isPattern_iff]
  refine ⟨?_, h.2.2.2.2⟩
  have hsub : ∑ x ∈ (binOf S i).erase i, inst.weight x ≤ ∑ x ∈ binOf S i, inst.weight x := by
    rw [Finset.sum_erase_eq_sub (mem_binOf S i)]; linarith [inst.hweight_pos i]
  exact hsub.trans (S.valid (binOf S i) (binOf_mem_bins S i)).1

/-- Execute a valid Move-Item move `(i, B)` on packing `S`: remove `i` from `binOf S i` (deleting
`binOf S i` when it becomes empty) and replace `B` with `insert i B`. -/
noncomputable def applyMoveItem [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) (B : Finset ι) (h : IsValidMoveItem inst S i B) : CBPPPacking inst :=
  let hv := (isValidMoveItem_iff inst S i B).mp h; let src' := (binOf S i).erase i
  let f : Finset ι → Option (Finset ι) := fun C ↦
    if C = binOf S i then (if src'.Nonempty then some src' else none)
    else if C = B then some (insert i B) else some C
  { bins := S.bins.filterMap f
    nonempty := fun C hC ↦ by
      rcases List.mem_filterMap.mp hC with ⟨C₀, hC₀, hfc⟩; dsimp only [f] at hfc
      split_ifs at hfc with hi hne hB <;> cases Option.some.inj hfc
      exacts [hne, ⟨i, Finset.mem_insert_self _ _⟩, S.nonempty C hC₀]
    pairwiseDisjoint := by
      refine pairwise_filterMap f S.pairwiseDisjoint fun C₁ hC₁ C₂ hC₂ hdisj C₁' h1 C₂' h2 ↦ ?_
      have hne12 : C₁ ≠ C₂ := fun heq ↦ by
        obtain ⟨x, hx⟩ := S.nonempty C₁ hC₁; exact Finset.disjoint_left.mp hdisj hx (heq ▸ hx)
      have hsub : ∀ C ∈ S.bins, ∀ C', f C = some C' → ∀ x ∈ C',
          (C = B ∧ x = i) ∨ (x ∈ C ∧ x ≠ i) := fun C hC C' hfc x hx ↦ by
        dsimp only [f] at hfc; split_ifs at hfc with hi hne hB <;> cases Option.some.inj hfc
        · exact Or.inr ⟨hi ▸ Finset.mem_of_mem_erase hx, Finset.ne_of_mem_erase hx⟩
        · exact (Finset.mem_insert.mp hx).elim (fun h ↦ Or.inl ⟨hB, h⟩) fun hxB ↦
            Or.inr ⟨hB ▸ hxB, fun hxi ↦ not_mem_binOf_of_ne hv.1 hv.2.1 (hxi ▸ hxB)⟩
        · exact Or.inr ⟨hx, fun hxi ↦ hi (eq_binOf_of_mem hC (hxi ▸ hx))⟩
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases hsub C₁ hC₁ C₁' h1 x hx1 with ⟨ha, rfl⟩ | ⟨hx1C, hxi1⟩ <;>
      rcases hsub C₂ hC₂ C₂' h2 x hx2 with ⟨hb, hxi2⟩ | ⟨hx2C, hxi2⟩
      exacts [hne12 (ha.trans hb.symm), hxi2 rfl, hxi1 hxi2,
        Finset.disjoint_left.mp hdisj hx1C hx2C]
    cover := fun x ↦ by
      by_cases hxi : x = i
      · subst hxi
        refine ⟨insert x B, List.mem_filterMap.mpr ⟨B, hv.1, ?_⟩, Finset.mem_insert_self _ _⟩
        dsimp only [f]; rw [ite_eq_right hv.2.1, ite_eq_left rfl]
      · by_cases hbx : binOf S x = binOf S i
        · have hxsrc : x ∈ src' := Finset.mem_erase.mpr ⟨hxi, hbx ▸ mem_binOf S x⟩
          refine ⟨src', List.mem_filterMap.mpr ⟨binOf S i, binOf_mem_bins S i, ?_⟩, hxsrc⟩
          dsimp only [f]; rw [ite_eq_left rfl, ite_eq_left ⟨x, hxsrc⟩]
        · refine ⟨if binOf S x = B then insert i B else binOf S x,
            List.mem_filterMap.mpr ⟨binOf S x, binOf_mem_bins S x,
              by dsimp only [f]; rw [ite_eq_right hbx]; split_ifs <;> rfl⟩, ?_⟩
          split_ifs with h1 <;> [exact Finset.mem_insert_of_mem (h1 ▸ mem_binOf S x);
            exact mem_binOf S x]
    valid := fun C hC ↦ by
      rcases List.mem_filterMap.mp hC with ⟨C₀, hC₀, hfc⟩; dsimp only [f] at hfc
      split_ifs at hfc with hi hne hB <;> cases Option.some.inj hfc
      exacts [h.to_isPattern_erase, h.to_isPattern_insert, S.valid C hC₀] }

theorem applyMoveItem_bins_def [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) (B : Finset ι) (h : IsValidMoveItem inst S i B) :
    (applyMoveItem inst S i B h).bins =
      S.bins.filterMap fun C ↦
        if C = binOf S i then
          if ((binOf S i).erase i).Nonempty then some ((binOf S i).erase i) else none
        else if C = B then some (insert i B) else some C := by rw [applyMoveItem]

/-- Exact bin count after `applyMoveItem`: decreases by `1` if `binOf S i` was a singleton,
otherwise stays equal to `S.bins.length`. -/
theorem applyMoveItem_bins_length [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) (B : Finset ι) (h : IsValidMoveItem inst S i B) :
    (applyMoveItem inst S i B h).bins.length =
      if (binOf S i).card = 1 then S.bins.length - 1 else S.bins.length := by
  rw [applyMoveItem_bins_def]
  have hcard : ((binOf S i).erase i).Nonempty ↔ (binOf S i).card ≠ 1 := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero,
      Finset.card_erase_of_mem (mem_binOf S i)]
    have hpos : 1 ≤ (binOf S i).card := Finset.card_pos.mpr ⟨i, mem_binOf S i⟩; omega
  by_cases h1 : (binOf S i).card = 1
  · rw [ite_eq_left h1]
    refine length_filterMap_of_nodup_none_at S.nodup _ (binOf_mem_bins S i) ?_ ?_
    · rw [ite_eq_left rfl, ite_eq_right (hcard.not.mpr (not_not.mpr h1))]
    · intro C _ hne; rw [ite_eq_right hne]; split_ifs <;> simp
  · rw [ite_eq_right h1]; have hne := hcard.mpr h1
    exact length_filterMap_of_all_isSome _ fun C _ ↦ by split_ifs <;> simp_all

end MoveItemDefinitions

section MoveItemObjectiveAndDominance

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private lemma perm_two_erase {α : Type*} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    L.Perm ([a, b] ++ (L.erase a).erase b) ∧
      a ∉ (L.erase a).erase b ∧ b ∉ (L.erase a).erase b := by
  have hb' : b ∈ L.erase a := (List.mem_erase_of_ne hab.symm).mpr hb
  exact ⟨(List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a),
    fun hm ↦ hnd.not_mem_erase (List.mem_of_mem_erase hm), (hnd.erase a).not_mem_erase⟩

private lemma perm_three_erase {α : Type*} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {a b c : α} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    L.Perm ([a, b, c] ++ ((L.erase a).erase b).erase c) ∧
      a ∉ ((L.erase a).erase b).erase c ∧
      b ∉ ((L.erase a).erase b).erase c ∧ c ∉ ((L.erase a).erase b).erase c := by
  obtain ⟨hp2, ha2, hb2⟩ := perm_two_erase hnd ha hb hab
  have hc' : c ∈ (L.erase a).erase b :=
    (List.mem_erase_of_ne hbc.symm).mpr ((List.mem_erase_of_ne hac.symm).mpr hc)
  exact ⟨hp2.trans (List.Perm.append_left [a, b] (List.perm_cons_erase hc')),
    fun h ↦ ha2 (List.mem_of_mem_erase h), fun h ↦ hb2 (List.mem_of_mem_erase h),
    ((hnd.erase a).erase b).not_mem_erase⟩

private lemma filterMap_moveItem_tail {inst : CBPPInstance ι κ} (S : CBPPPacking inst)
    (i : ι) (B : Finset ι) {L : List (Finset ι)} (h1 : binOf S i ∉ L) (h2 : B ∉ L) :
    (L.filterMap fun C ↦
      if C = binOf S i then
        if ((binOf S i).erase i).Nonempty then some ((binOf S i).erase i) else none
      else if C = B then some (insert i B) else some C) = L :=
  (filterMap_eq_map_some _ (g := id) fun C hC ↦ by
    have hs : C ≠ binOf S i := fun e ↦ h1 (e ▸ hC)
    have hd : C ≠ B := fun e ↦ h2 (e ▸ hC)
    rw [ite_eq_right hs, ite_eq_right hd]; rfl).trans (List.map_id _)

private lemma applyMoveItem_bins_perm {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i : ι} {B : Finset ι} (h : IsValidMoveItem inst S i B) {L : List (Finset ι)}
    (hp : S.bins.Perm L) :
    (applyMoveItem inst S i B h).bins.Perm (L.filterMap fun C ↦
      if C = binOf S i then
        if ((binOf S i).erase i).Nonempty then some ((binOf S i).erase i) else none
      else if C = B then some (insert i B) else some C) := by
  rw [applyMoveItem_bins_def]; exact List.Perm.filterMap _ hp

private lemma applyMoveItem_res_perm_multi {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i : ι} {B : Finset ι} (h : IsValidMoveItem inst S i B) (hne1 : (binOf S i).card ≠ 1) :
    let C := ((S.bins.erase (binOf S i)).erase B).map inst.resCap
    (S.bins.map inst.resCap).Perm ([inst.resCap (binOf S i), inst.resCap B] ++ C) ∧
    ((applyMoveItem inst S i B h).bins.map inst.resCap).Perm
      ([inst.resCap (binOf S i) + inst.weight i, inst.resCap B - inst.weight i] ++ C) := by
  dsimp only; have hv := (isValidMoveItem_iff inst S i B).mp h
  obtain ⟨hperm, hnsrc, hndst⟩ := perm_two_erase S.nodup (binOf_mem_bins S i) hv.1 hv.2.1.symm
  have hne : ((binOf S i).erase i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero,
      Finset.card_erase_of_mem (mem_binOf S i)]
    have hpos : 1 ≤ (binOf S i).card := Finset.card_pos.mpr ⟨i, mem_binOf S i⟩; omega
  refine ⟨by simpa [List.map_append] using hperm.map inst.resCap, ?_⟩
  have hp_bins := applyMoveItem_bins_perm h hperm
  rw [List.filterMap_append, filterMap_moveItem_tail S i B hnsrc hndst] at hp_bins
  have hres := (show (applyMoveItem inst S i B h).bins.Perm ([(binOf S i).erase i, insert i B] ++
    (S.bins.erase (binOf S i)).erase B) by simpa [hne, hv.2.1] using hp_bins).map inst.resCap
  rw [List.map_append, List.map_cons, List.map_cons, List.map_nil, resCap_moveItemBin_src S i,
    resCap_moveItemBin_dst (not_mem_binOf_of_ne hv.1 hv.2.1)] at hres
  exact hres

private lemma applyMoveItem_res_perm_three {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i : ι} {B₁ B₂ : Finset ι} (h₁ : IsValidMoveItem inst S i B₁)
    (h₂ : IsValidMoveItem inst S i B₂) (h12 : B₁ ≠ B₂) :
    let tail := ((S.bins.erase (binOf S i)).erase B₁).erase B₂
    let mid := if ((binOf S i).erase i).Nonempty then [(binOf S i).erase i] else []
    ((applyMoveItem inst S i B₁ h₁).bins.map inst.resCap).Perm
      ([inst.resCap B₁ - inst.weight i, inst.resCap B₂] ++ (mid ++ tail).map inst.resCap) := by
  dsimp only
  have hv₁ := (isValidMoveItem_iff inst S i B₁).mp h₁
  have hv₂ := (isValidMoveItem_iff inst S i B₂).mp h₂
  obtain ⟨hp3, hnsrc, hn1, _⟩ := perm_three_erase S.nodup
    (binOf_mem_bins S i) hv₁.1 hv₂.1 hv₁.2.1.symm hv₂.2.1.symm h12
  let tail := ((S.bins.erase (binOf S i)).erase B₁).erase B₂
  let mid := if ((binOf S i).erase i).Nonempty then [(binOf S i).erase i] else []
  have hp_b1 := applyMoveItem_bins_perm h₁ hp3
  rw [List.filterMap_append, filterMap_moveItem_tail S i B₁ hnsrc hn1] at hp_b1
  have hmid : ([binOf S i, B₁, B₂].filterMap fun C ↦
      if C = binOf S i then
        if ((binOf S i).erase i).Nonempty then some ((binOf S i).erase i) else none
      else if C = B₁ then some (insert i B₁) else some C) = mid ++ [insert i B₁, B₂] := by
    by_cases hne : ((binOf S i).erase i).Nonempty <;> simp [mid, hne, hv₁.2.1, hv₂.2.1, h12.symm]
  rw [hmid] at hp_b1
  have hp_b1' := hp_b1.trans (List.Perm.append_right tail List.perm_append_comm)
  rw [List.append_assoc] at hp_b1'
  have hres := hp_b1'.map inst.resCap
  rw [List.map_append, List.map_cons, List.map_cons, List.map_nil,
    resCap_moveItemBin_dst (not_mem_binOf_of_ne hv₁.1 hv₁.2.1)] at hres
  exact hres

private lemma applyMoveItem_res_perm_pair {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i : ι} {B₁ B₂ : Finset ι} (h₁ : IsValidMoveItem inst S i B₁)
    (h₂ : IsValidMoveItem inst S i B₂) (h12 : B₁ ≠ B₂) :
    ∃ C : List ℝ,
      ((applyMoveItem inst S i B₁ h₁).bins.map inst.resCap).Perm
        ([inst.resCap B₁ - inst.weight i, inst.resCap B₂] ++ C) ∧
      ((applyMoveItem inst S i B₂ h₂).bins.map inst.resCap).Perm
        ([inst.resCap B₁, inst.resCap B₂ - inst.weight i] ++ C) := by
  let tail := ((S.bins.erase (binOf S i)).erase B₁).erase B₂
  let mid := if ((binOf S i).erase i).Nonempty then [(binOf S i).erase i] else []
  refine ⟨(mid ++ tail).map inst.resCap, applyMoveItem_res_perm_three h₁ h₂ h12, ?_⟩
  have hswap := applyMoveItem_res_perm_three h₂ h₁ h12.symm
  rw [List.erase_comm B₂ B₁] at hswap
  exact hswap.trans (List.Perm.append_right _ (List.Perm.swap _ _ []))

/-- Fixed-item strict residual dominance: for a fixed item `i`, if `B₁` and `B₂` are both valid
Move-Item destinations with `inst.resCap B₁ < inst.resCap B₂`, then moving `i` to `B₁` strictly
improves `objH` over moving `i` to `B₂`. -/
theorem applyMoveItem_dominance_of_resCap_lt {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i : ι} {B₁ B₂ : Finset ι} (h₁ : IsValidMoveItem inst S i B₁)
    (h₂ : IsValidMoveItem inst S i B₂) (hres : inst.resCap B₁ < inst.resCap B₂) :
    objH inst (applyMoveItem inst S i B₁ h₁) < objH inst (applyMoveItem inst S i B₂ h₂) := by
  obtain ⟨C, hp₁, hp₂⟩ := applyMoveItem_res_perm_pair h₁ h₂ (fun e ↦ lt_irrefl _ (e ▸ hres))
  rw [objH_lt_iff_of_perm_append hp₁ hp₂ (by simp), lex_mergeSort_pair_iff_of_sum_eq (by ring)]
  have hw := inst.hweight_pos i
  exact lt_of_le_of_lt (min_le_left _ _) (lt_min (by linarith) (by linarith))

/-- Fixed-item weak residual dominance: for a fixed item `i`, if `B₁` and `B₂` are both valid
Move-Item destinations with `inst.resCap B₁ ≤ inst.resCap B₂`, then moving `i` to `B₁` yields an
`objH` value at most that of moving `i` to `B₂`. -/
theorem applyMoveItem_dominance_of_resCap_le {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i : ι} {B₁ B₂ : Finset ι} (h₁ : IsValidMoveItem inst S i B₁)
    (h₂ : IsValidMoveItem inst S i B₂) (hres : inst.resCap B₁ ≤ inst.resCap B₂) :
    objH inst (applyMoveItem inst S i B₁ h₁) ≤ objH inst (applyMoveItem inst S i B₂ h₂) := by
  rcases lt_or_eq_of_le hres with hlt | heq
  · exact le_of_lt (applyMoveItem_dominance_of_resCap_lt h₁ h₂ hlt)
  · by_cases h12 : B₁ = B₂
    · subst h12; exact le_rfl
    · obtain ⟨C, hp₁, hp₂⟩ := applyMoveItem_res_perm_pair h₁ h₂ h12
      have hperm := hp₁.trans
        ((List.Perm.append_right C (by rw [heq]; exact List.Perm.swap _ _ [])).trans hp₂.symm)
      have hresVec : resVec inst (applyMoveItem inst S i B₁ h₁) =
          resVec inst (applyMoveItem inst S i B₂ h₂) := by
        rw [sortedLE_eq_mergeSort_of_perm (resVec_sortedLE _ _) ((resVec_perm _ _).trans hperm),
          sortedLE_eq_mergeSort_of_perm (resVec_sortedLE _ _) (resVec_perm _ _)]
      rw [objH_def, objH_def, applyMoveItem_bins_length, applyMoveItem_bins_length, hresVec]

/-- Exact improvement criterion for Move-Item: `applyMoveItem inst S i B h` strictly improves
`objH` over `S` iff either `binOf S i` is a singleton (so the bin count drops by `1`) or
`min (resCap (binOf S i) + w_i) (resCap B - w_i) < min (resCap (binOf S i)) (resCap B)`. -/
theorem applyMoveItem_objH_lt_iff {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i : ι} {B : Finset ι} (h : IsValidMoveItem inst S i B) :
    objH inst (applyMoveItem inst S i B h) < objH inst S ↔
      (binOf S i).card = 1 ∨
        ((binOf S i).card ≠ 1 ∧
          min (inst.resCap (binOf S i) + inst.weight i) (inst.resCap B - inst.weight i) <
            min (inst.resCap (binOf S i)) (inst.resCap B)) := by
  by_cases h1 : (binOf S i).card = 1
  · refine ⟨fun _ ↦ Or.inl h1, fun _ ↦ objH_lt_of_length_lt ?_⟩
    rw [applyMoveItem_bins_length, ite_eq_left h1]
    have hpos : 1 ≤ S.bins.length := List.length_pos_of_mem (binOf_mem_bins S i); omega
  · obtain ⟨hpS, hpM⟩ := applyMoveItem_res_perm_multi h h1
    rw [objH_lt_iff_of_perm_append hpM hpS (by simp), lex_mergeSort_pair_iff_of_sum_eq (by ring)]
    simp [h1]

end MoveItemObjectiveAndDominance

section MoveItemAlgorithms

variable {ι κ : Type*} [Fintype ι]

/-- Bins of packing `S` sorted in non-increasing order of residual capacity. -/
noncomputable def resCapSortedBins (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    List (Finset ι) := by
  classical
  exact S.bins.mergeSort (fun A B ↦ decide (inst.resCap B ≤ inst.resCap A))

theorem resCapSortedBins_def (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    resCapSortedBins inst S = (by
      classical
      exact S.bins.mergeSort (fun A B ↦ decide (inst.resCap B ≤ inst.resCap A))) := by
  rw [resCapSortedBins]

theorem resCapSortedBins_perm (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (resCapSortedBins inst S).Perm S.bins := by
  classical
  rw [resCapSortedBins_def]; exact List.mergeSort_perm _ _

theorem resCapSortedBins_pairwise (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (resCapSortedBins inst S).Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A) := by
  classical
  rw [resCapSortedBins_def]; exact mergeSort_pairwise_ge inst.resCap _ _

theorem resCapSortedBins_nodup (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (resCapSortedBins inst S).Nodup := (resCapSortedBins_perm inst S).nodup_iff.mpr S.nodup

@[simp]
theorem resCapSortedBins_length (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (resCapSortedBins inst S).length = S.bins.length := (resCapSortedBins_perm inst S).length_eq

/-- All items of `ι` sorted in non-increasing order of weight. -/
noncomputable def auxItems (inst : CBPPInstance ι κ) : List ι := bfdOrder inst

theorem auxItems_def (inst : CBPPInstance ι κ) : auxItems inst = bfdOrder inst := by rw [auxItems]

theorem auxItems_perm (inst : CBPPInstance ι κ) :
    (auxItems inst).Perm (Finset.univ : Finset ι).toList := by
  rw [auxItems_def]; exact bfdOrder_perm inst

theorem auxItems_pairwise (inst : CBPPInstance ι κ) :
    (auxItems inst).Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a) := by
  rw [auxItems_def]; exact bfdOrder_pairwise inst

@[simp]
theorem auxItems_length (inst : CBPPInstance ι κ) : (auxItems inst).length = Fintype.card ι := by
  rw [(auxItems_perm inst).length_eq, Finset.length_toList, Finset.card_univ]

/-- Objective value `objH` of a candidate Move-Item pair `(i, B)`, defaulting to `objH inst S`
when invalid. -/
noncomputable def moveItemObj [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (p : ι × Finset ι) : ℕ ×ₗ List ℝ := by
  classical
  exact if h : IsValidMoveItem inst S p.1 p.2
    then objH inst (applyMoveItem inst S p.1 p.2 h) else objH inst S

theorem moveItemObj_def [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (p : ι × Finset ι) :
    moveItemObj inst S p = (by
      classical
      exact if h : IsValidMoveItem inst S p.1 p.2
        then objH inst (applyMoveItem inst S p.1 p.2 h) else objH inst S) := by rw [moveItemObj]

@[simp]
theorem moveItemObj_of_valid [DecidableEq ι] {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i : ι} {B : Finset ι} (h : IsValidMoveItem inst S i B) :
    moveItemObj inst S (i, B) = objH inst (applyMoveItem inst S i B h) := by
  classical
  rw [moveItemObj_def]; exact dite_eq_left h

/-- Inner scan of the quadratic Move-Item algorithm: iterates through `bins` sorted in
non-increasing `resCap`, stopping as soon as `inst.resCap B < inst.weight i`. -/
noncomputable def moveItemQuadScan [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i : ι) : List (Finset ι) → List (ι × Finset ι)
  | [] => []
  | B :: rest => by
    classical
    exact if inst.resCap B < inst.weight i then []
      else if IsValidMoveItem inst S i B then (i, B) :: moveItemQuadScan inst S i rest
      else moveItemQuadScan inst S i rest

@[simp]
theorem moveItemQuadScan_nil [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) : moveItemQuadScan inst S i [] = [] := by rw [moveItemQuadScan]

theorem moveItemQuadScan_cons [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) (B : Finset ι) (rest : List (Finset ι)) :
    moveItemQuadScan inst S i (B :: rest) = (by
      classical
      exact if inst.resCap B < inst.weight i then []
        else if IsValidMoveItem inst S i B then (i, B) :: moveItemQuadScan inst S i rest
        else moveItemQuadScan inst S i rest) := by rw [moveItemQuadScan]

private lemma mem_moveItemQuadScan_valid [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i : ι} :
    ∀ {L : List (Finset ι)} {p : ι × Finset ι},
      p ∈ moveItemQuadScan inst S i L → IsValidMoveItem inst S p.1 p.2
  | [], _, hp => by simp at hp
  | B :: rest, p, hp => by
    classical
    rw [moveItemQuadScan_cons] at hp; split_ifs at hp with hlt hval
    · simp at hp
    · exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hval) mem_moveItemQuadScan_valid
    · exact mem_moveItemQuadScan_valid hp

private lemma mem_moveItemQuadScan_of_valid [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i : ι} {B : Finset ι} :
    ∀ {L : List (Finset ι)}, L.Pairwise (fun A C ↦ inst.resCap C ≤ inst.resCap A) →
      B ∈ L → IsValidMoveItem inst S i B → (i, B) ∈ moveItemQuadScan inst S i L
  | [], _, hB, _ => by simp at hB
  | A :: rest, hpair, hB, hval => by
    classical
    have hcons := List.pairwise_cons.mp hpair
    have hres_A : inst.weight i ≤ inst.resCap A := (List.mem_cons.mp hB).elim
      (fun h ↦ h ▸ hval.2.2.1) fun hr ↦ le_trans hval.2.2.1 (hcons.1 B hr)
    rw [moveItemQuadScan_cons, ite_eq_right (not_lt.mpr hres_A)]
    rcases List.mem_cons.mp hB with rfl | hBrest
    · rw [ite_eq_left hval]; exact List.mem_cons_self
    · split_ifs
      · exact List.mem_cons_of_mem _ (mem_moveItemQuadScan_of_valid hcons.2 hBrest hval)
      · exact mem_moveItemQuadScan_of_valid hcons.2 hBrest hval

/-- All valid Move-Item pairs enumerated by the quadratic scan. -/
noncomputable def moveItemQuadMoves [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : List (ι × Finset ι) :=
  (Finset.univ : Finset ι).toList.flatMap fun i ↦
    moveItemQuadScan inst S i (resCapSortedBins inst S)

theorem moveItemQuadMoves_def [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    moveItemQuadMoves inst S = (Finset.univ : Finset ι).toList.flatMap fun i ↦
      moveItemQuadScan inst S i (resCapSortedBins inst S) := by rw [moveItemQuadMoves]

theorem moveItemQuadMoves_mem_iff [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i : ι) (B : Finset ι) :
    (i, B) ∈ moveItemQuadMoves inst S ↔ IsValidMoveItem inst S i B := by
  rw [moveItemQuadMoves_def, List.mem_flatMap]
  refine ⟨fun ⟨_, _, hx⟩ ↦ mem_moveItemQuadScan_valid hx, fun h ↦
    ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i),
      mem_moveItemQuadScan_of_valid (resCapSortedBins_pairwise inst S)
        ((resCapSortedBins_perm inst S).mem_iff.mpr h.1) h⟩⟩

/-- Quadratic `O(n^2)` Move-Item neighborhood algorithm. -/
noncomputable def moveItemQuad [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : Option (ι × Finset ι) :=
  listArgminBy? (moveItemObj inst S) (moveItemQuadMoves inst S)

theorem moveItemQuad_def [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    moveItemQuad inst S = listArgminBy? (moveItemObj inst S) (moveItemQuadMoves inst S) := by
  rw [moveItemQuad]

/-- Exact optimality of `moveItemQuad` across all valid Move-Item moves. -/
theorem moveItemQuad_correct [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (moveItemQuad inst S = none ↔ ∀ i B, ¬ IsValidMoveItem inst S i B) ∧
      (∀ i₀ B₀, moveItemQuad inst S = some (i₀, B₀) →
        ∃ h₀ : IsValidMoveItem inst S i₀ B₀,
          ∀ i B (h : IsValidMoveItem inst S i B),
            objH inst (applyMoveItem inst S i₀ B₀ h₀) ≤
              objH inst (applyMoveItem inst S i B h)) := by
  constructor
  · rw [moveItemQuad_def, listArgminBy_eq_none_iff]
    exact ⟨fun hnil i B hval ↦ by
        have hm := (moveItemQuadMoves_mem_iff inst S i B).mpr hval; rw [hnil] at hm; simp at hm,
      fun hnone ↦ List.eq_nil_iff_forall_not_mem.mpr fun ⟨i, B⟩ hp ↦
        hnone i B ((moveItemQuadMoves_mem_iff inst S i B).mp hp)⟩
  · intro i₀ B₀ hsome; rw [moveItemQuad_def] at hsome
    have h₀ := (moveItemQuadMoves_mem_iff inst S i₀ B₀).mp (listArgminBy_mem _ hsome)
    refine ⟨h₀, fun i B h ↦ ?_⟩
    have hle := listArgminBy_le (moveItemObj inst S) hsome (i, B)
      ((moveItemQuadMoves_mem_iff inst S i B).mpr h)
    rwa [moveItemObj_of_valid h₀, moveItemObj_of_valid h] at hle

/-- 1-based exclusion bin index of `binOf S i` inside `resCapSortedBins inst S`. -/
noncomputable def moveItemExcl (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i : ι) : ℕ := by
  classical
  exact (resCapSortedBins inst S).idxOf (binOf S i) + 1

theorem moveItemExcl_def (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i : ι) :
    moveItemExcl inst S i =
      (by classical exact (resCapSortedBins inst S).idxOf (binOf S i) + 1) := by rw [moveItemExcl]

/-- Characterization of `moveItemExcl`: it lies in `[1, (resCapSortedBins inst S).length]` and
indexes `binOf S i`. -/
theorem moveItemExcl_spec (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i : ι) :
    1 ≤ moveItemExcl inst S i ∧ moveItemExcl inst S i ≤ (resCapSortedBins inst S).length ∧
      ∀ h : moveItemExcl inst S i - 1 < (resCapSortedBins inst S).length,
        (resCapSortedBins inst S)[moveItemExcl inst S i - 1]'h = binOf S i := by
  classical
  have hlt : (resCapSortedBins inst S).idxOf (binOf S i) < (resCapSortedBins inst S).length :=
    List.idxOf_lt_length_of_mem ((resCapSortedBins_perm inst S).mem_iff.mpr (binOf_mem_bins S i))
  rw [moveItemExcl_def]
  refine ⟨by omega, by omega, fun h ↦ by convert List.getElem_idxOf hlt using 2; omega⟩

private lemma moveItemExcl_ne_iff {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i : ι}
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ (resCapSortedBins inst S).length) :
    r ≠ moveItemExcl inst S i ↔ (resCapSortedBins inst S)[r - 1]'(by omega) ≠ binOf S i := by
  have hex := moveItemExcl_spec inst S i
  refine ⟨fun hne heq ↦ hne ?_, fun hne heq ↦ hne ?_⟩
  · have hidx := (List.Nodup.getElem_inj_iff (resCapSortedBins_nodup inst S)).mp
      (heq.trans (hex.2.2 (by omega)).symm); omega
  · exact (show (resCapSortedBins inst S)[r - 1]'(by omega) =
      (resCapSortedBins inst S)[moveItemExcl inst S i - 1]'(by omega) by congr 1; omega).trans
      (hex.2.2 (by omega))

/-- Candidate valid Move-Item pairs `(i, bins[r - 1])` produced by running `auxMoveAlg` on
`auxItems inst` and `resCapSortedBins inst S`. -/
noncomputable def moveItemFastMoves (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : List (ι × Finset ι) :=
  let bins := resCapSortedBins inst S
  (auxMoveAlgMoves inst (auxItems inst) bins (moveItemExcl inst S)).filterMap fun p ↦ by
    classical
    exact if h : 1 ≤ p.2 ∧ p.2 ≤ bins.length ∧ IsRemovableItem inst S p.1 then
      some (p.1, bins[p.2 - 1]'(by omega)) else none

theorem moveItemFastMoves_def (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    moveItemFastMoves inst S =
      let bins := resCapSortedBins inst S
      (auxMoveAlgMoves inst (auxItems inst) bins (moveItemExcl inst S)).filterMap fun p ↦ by
        classical
        exact if h : 1 ≤ p.2 ∧ p.2 ≤ bins.length ∧ IsRemovableItem inst S p.1 then
          some (p.1, bins[p.2 - 1]'(by omega)) else none := by rw [moveItemFastMoves]

private lemma moveItemFastMoves_mem_valid [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i : ι} {B : Finset ι} (hm : (i, B) ∈ moveItemFastMoves inst S) :
    IsValidMoveItem inst S i B := by
  classical
  rw [moveItemFastMoves_def] at hm; dsimp only at hm
  rcases List.mem_filterMap.mp hm with ⟨p, hp, hpeq⟩
  split_ifs at hpeq with hcond; cases Option.some.inj hpeq
  have hp_mem := (auxMoveAlgMoves_mem_iff inst (auxItems_pairwise inst)
    (resCapSortedBins_pairwise inst S) (moveItemExcl inst S)).mp hp
  have hcorr := auxMoveOne_correct inst (resCapSortedBins_pairwise inst S) (moveItemExcl inst S) p.1
  dsimp only at hcorr
  have hp2_eq : p.2 = auxMoveOne inst (resCapSortedBins inst S) (moveItemExcl inst S) p.1 :=
    hp_mem.2.1
  have hv := hcorr.2.1 (hp2_eq ▸ hcond.1)
  have hget : (resCapSortedBins inst S)[p.2 - 1]'(by omega) =
      (resCapSortedBins inst S)[auxMoveOne inst (resCapSortedBins inst S)
        (moveItemExcl inst S) p.1 - 1]'(by omega) := by congr 1; omega
  rw [isValidMoveItem_iff]
  exact ⟨(resCapSortedBins_perm inst S).mem_iff.mp (List.getElem_mem _),
    (moveItemExcl_ne_iff hcond.1 hcond.2.1).mp (hp2_eq ▸ hv.1),
    hget ▸ hv.2.1, hget ▸ hv.2.2, (isRemovableItem_def inst S p.1).mp hcond.2.2⟩

private lemma moveItemFastMoves_dominates [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i : ι} {B : Finset ι} (h : IsValidMoveItem inst S i B) :
    ∃ Bs : Finset ι, (i, Bs) ∈ moveItemFastMoves inst S ∧ inst.resCap Bs ≤ inst.resCap B := by
  classical
  set bins := resCapSortedBins inst S
  have hlen : bins.length = (resCapSortedBins inst S).length := rfl
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((resCapSortedBins_perm inst S).mem_iff.mpr h.1)
  have hcorr := auxMoveOne_correct inst (resCapSortedBins_pairwise inst S) (moveItemExcl inst S) i
  dsimp only at hcorr
  have hle_t := hcorr.2.2.1 (k + 1) (by omega) (by omega)
    ((moveItemExcl_ne_iff (by omega) (by omega)).mpr h.2.1) h.2.2.1 h.2.2.2.1
  set t := auxMoveOne inst bins (moveItemExcl inst S) i
  have ht_le : t ≤ bins.length := hcorr.1; have ht1 : 1 ≤ t := by omega
  have hm_aux := (auxMoveAlgMoves_mem_iff inst (auxItems_pairwise inst)
    (resCapSortedBins_pairwise inst S) (moveItemExcl inst S)).mpr ⟨(auxItems_perm inst).mem_iff.mpr
      (Finset.mem_toList.mpr (Finset.mem_univ i)), rfl, ht1⟩
  refine ⟨bins[t - 1]'(by omega), ?_, ?_⟩
  · rw [moveItemFastMoves_def]
    exact List.mem_filterMap.mpr ⟨(i, t), hm_aux,
      by dsimp only; rw [dite_eq_left ⟨ht1, ht_le, (isRemovableItem_def inst S i).mpr h.2.2.2.2⟩]⟩
  · by_cases heq : k = t - 1
    · subst heq; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp (resCapSortedBins_pairwise inst S))
        k (t - 1) hk (by omega) (by omega)

/-- Linear-time `O(n)` Move-Item neighborhood algorithm using `auxMoveAlg`. -/
noncomputable def moveItemFast [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : Option (ι × Finset ι) :=
  listArgminBy? (moveItemObj inst S) (moveItemFastMoves inst S)

theorem moveItemFast_def [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    moveItemFast inst S = listArgminBy? (moveItemObj inst S) (moveItemFastMoves inst S) := by
  rw [moveItemFast]

/-- Operational step count of the `auxMoveAlg` pass in `moveItemFast`. -/
noncomputable def moveItemFastSteps (inst : CBPPInstance ι κ) (S : CBPPPacking inst) : ℕ :=
  (auxMoveAlg inst (auxItems inst) (resCapSortedBins inst S) (moveItemExcl inst S)).totalSteps

theorem moveItemFastSteps_def (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    moveItemFastSteps inst S = (auxMoveAlg inst (auxItems inst) (resCapSortedBins inst S)
      (moveItemExcl inst S)).totalSteps := by rw [moveItemFastSteps]

/-- Linear step bound in terms of `auxItems` and `S.bins.length` via `auxMoveAlg_steps_le`. -/
theorem moveItemFast_steps_le_aux (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    moveItemFastSteps inst S ≤ 4 * (auxItems inst).length + 2 * S.bins.length := by
  rw [moveItemFastSteps_def, ← resCapSortedBins_length inst S]
  exact auxMoveAlg_steps_le inst (auxItems inst) (resCapSortedBins inst S) (moveItemExcl inst S)

/-- Linear `O(n)` step upper bound: `moveItemFastSteps inst S ≤ 6 * Fintype.card ι`. -/
theorem moveItemFast_steps_le (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    moveItemFastSteps inst S ≤ 6 * Fintype.card ι := by
  have h1 := moveItemFast_steps_le_aux inst S
  have hlen_i := auxItems_length inst; have hlen_b := S.length_le_card; omega

/-- Matching linear `Ω(n)` step lower bound: `Fintype.card ι ≤ moveItemFastSteps inst S`. -/
theorem moveItemFast_steps_ge (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    Fintype.card ι ≤ moveItemFastSteps inst S := by
  rw [moveItemFastSteps_def]
  have h1 := auxMoveAlg_steps_ge inst (auxItems inst) (resCapSortedBins inst S)
    (moveItemExcl inst S)
  have hlen_i := auxItems_length inst
  omega

/-- Combined two-sided `Θ(n)` step bound for `moveItemFast` (`sn-article.tex:313`). -/
theorem moveItemFast_steps_theta (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    Fintype.card ι ≤ moveItemFastSteps inst S ∧
      moveItemFastSteps inst S ≤ 6 * Fintype.card ι :=
  ⟨moveItemFast_steps_ge inst S, moveItemFast_steps_le inst S⟩

/-- Exact optimality of `moveItemFast`: returns `none` iff no valid Move-Item move exists, and
otherwise returns a globally optimal valid Move-Item move minimizing `objH`. -/
theorem moveItemFast_correct [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (moveItemFast inst S = none ↔ ∀ i B, ¬ IsValidMoveItem inst S i B) ∧
      (∀ i₀ B₀, moveItemFast inst S = some (i₀, B₀) →
        ∃ h₀ : IsValidMoveItem inst S i₀ B₀,
          ∀ i B (h : IsValidMoveItem inst S i B),
            objH inst (applyMoveItem inst S i₀ B₀ h₀) ≤
              objH inst (applyMoveItem inst S i B h)) := by
  constructor
  · rw [moveItemFast_def, listArgminBy_eq_none_iff]
    exact ⟨fun hnil i B hval ↦ by
        obtain ⟨Bs, hmem, _⟩ := moveItemFastMoves_dominates hval; rw [hnil] at hmem; simp at hmem,
      fun hnone ↦ List.eq_nil_iff_forall_not_mem.mpr fun ⟨i, B⟩ hp ↦
        hnone i B (moveItemFastMoves_mem_valid hp)⟩
  · intro i₀ B₀ hsome; rw [moveItemFast_def] at hsome
    have h₀ := moveItemFastMoves_mem_valid (listArgminBy_mem _ hsome)
    refine ⟨h₀, fun i B h ↦ ?_⟩
    obtain ⟨Bs, hms, hres⟩ := moveItemFastMoves_dominates h
    have hs := moveItemFastMoves_mem_valid hms
    have hle := listArgminBy_le (moveItemObj inst S) hsome (i, Bs) hms
    rw [moveItemObj_of_valid h₀, moveItemObj_of_valid hs] at hle
    exact le_trans hle (applyMoveItem_dominance_of_resCap_le hs h hres)

/-- Objective equivalence between the `O(n^2)` quadratic scan `moveItemQuad` and the `O(n)`
Auxiliary Algorithm implementation `moveItemFast`. -/
theorem moveItemQuad_obj_eq_moveItemFast [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    Option.map (moveItemObj inst S) (moveItemQuad inst S) =
      Option.map (moveItemObj inst S) (moveItemFast inst S) := by
  have hq := moveItemQuad_correct inst S; have hf := moveItemFast_correct inst S
  cases hqc : moveItemQuad inst S with
  | none => rw [hf.1.mpr (hq.1.mp hqc)]
  | some p =>
    rcases p with ⟨i₁, B₁⟩; obtain ⟨h₁, hmin₁⟩ := hq.2 i₁ B₁ hqc
    cases hfc : moveItemFast inst S with
    | none => exact False.elim (hf.1.mp hfc i₁ B₁ h₁)
    | some q =>
      rcases q with ⟨i₂, B₂⟩; obtain ⟨h₂, hmin₂⟩ := hf.2 i₂ B₂ hfc
      simp only [Option.map_some, moveItemObj_of_valid h₁, moveItemObj_of_valid h₂]
      exact congrArg some (le_antisymm (hmin₁ i₂ B₂ h₂) (hmin₂ i₁ B₁ h₁))

/-- Best-improvement Move-Item transition: returns the optimal improving Move-Item neighbor via
`moveItemFast`, or `S` itself if no valid Move-Item move strictly improves `objH`. -/
noncomputable def bestMoveItemPacking [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : CBPPPacking inst := by
  classical
  exact match moveItemFast inst S with
    | none => S
    | some p => if h : IsValidMoveItem inst S p.1 p.2 then
        if objH inst (applyMoveItem inst S p.1 p.2 h) < objH inst S then
          applyMoveItem inst S p.1 p.2 h else S else S

theorem bestMoveItemPacking_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    bestMoveItemPacking inst S = (by
      classical
      exact match moveItemFast inst S with
        | none => S
        | some p => if h : IsValidMoveItem inst S p.1 p.2 then
            if objH inst (applyMoveItem inst S p.1 p.2 h) < objH inst S then
              applyMoveItem inst S p.1 p.2 h else S else S) := by
  classical
  rw [bestMoveItemPacking]; cases moveItemFast inst S <;> simp only

/-- `bestMoveItemPacking` never worsens the objective `objH`. -/
theorem bestMoveItemPacking_objH_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : objH inst (bestMoveItemPacking inst S) ≤ objH inst S := by
  classical
  rw [bestMoveItemPacking_def]
  cases moveItemFast inst S with
  | none => exact le_rfl
  | some p => dsimp only; split_ifs with hv hlt <;> [exact le_of_lt hlt; exact le_rfl; exact le_rfl]

/-- `bestMoveItemPacking` attains `objH` at most that of every valid Move-Item neighbor. -/
theorem bestMoveItemPacking_localOpt [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    ∀ i B (h : IsValidMoveItem inst S i B),
      objH inst (bestMoveItemPacking inst S) ≤ objH inst (applyMoveItem inst S i B h) := by
  classical
  intro i B h; have hf := moveItemFast_correct inst S; rw [bestMoveItemPacking_def]
  cases hfc : moveItemFast inst S with
  | none => exact False.elim (hf.1.mp hfc i B h)
  | some p =>
    rcases p with ⟨i₀, B₀⟩; obtain ⟨h₀, hmin⟩ := hf.2 i₀ B₀ hfc
    dsimp only; rw [dite_eq_left h₀]
    split_ifs with hlt <;> [exact hmin i B h; exact le_trans (le_of_not_gt hlt) (hmin i B h)]

/-- Improvement characterization: `bestMoveItemPacking` strictly improves `objH` iff some valid
Move-Item move strictly improves `objH`. -/
theorem moveItemFast_improving [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    objH inst (bestMoveItemPacking inst S) < objH inst S ↔
      ∃ (i : ι) (B : Finset ι) (h : IsValidMoveItem inst S i B),
        objH inst (applyMoveItem inst S i B h) < objH inst S := by
  classical
  refine ⟨fun hlt ↦ ?_, fun ⟨i, B, h, hlt⟩ ↦
    lt_of_le_of_lt (bestMoveItemPacking_localOpt inst S i B h) hlt⟩
  rw [bestMoveItemPacking_def] at hlt
  cases hfc : moveItemFast inst S with
  | none => simp [hfc] at hlt
  | some p =>
    rcases p with ⟨i₀, B₀⟩; rw [hfc] at hlt; dsimp only at hlt
    split_ifs at hlt with hv hlt'
    exacts [⟨i₀, B₀, hv, hlt'⟩, False.elim (lt_irrefl _ hlt), False.elim (lt_irrefl _ hlt)]

end MoveItemAlgorithms

end Papers.arxiv_2310_04471
