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

public import PaperLib.Optimization.Combinatorial.ColoredBinPacking

import Papers.arxiv_2310_04471.Defs

import Mathlib.Tactic.Linarith

/-!
# Best Fit and Best Fit Decreasing Heuristics for the Colored Bin Packing Problem

Formalization of common list/bin helpers and Section 5.1 of da Silva, Borges, and Schouery,
*Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem* (`arXiv:2310.04471v2`):

1. **Selection, frequency, and packing-invariant helpers**: `listArgminBy?`, `listArgmaxBy?`,
   `mostFreqColor`, `isPattern_insert_iff`, `replaceBin`, and `PackInv`.
2. **Best Fit and Best Fit Decreasing (`Section 5.1`)**: `bestFitBin`, `bestFitStep`,
   `bestFitPackingFromOrder`, `bfdOrder`, and `bfdPacking` returning a feasible `CBPPPacking`.

## Main declarations

- `Papers.arxiv_2310_04471.listArgminBy?`, `Papers.arxiv_2310_04471.listArgmaxBy?`,
  `Papers.arxiv_2310_04471.mostFreqColor`, `Papers.arxiv_2310_04471.isPattern_insert_iff`,
  `Papers.arxiv_2310_04471.replaceBin`, `Papers.arxiv_2310_04471.PackInv`.
- `Papers.arxiv_2310_04471.bestFitBin`, `Papers.arxiv_2310_04471.bestFitStep`,
  `Papers.arxiv_2310_04471.bestFitPackingFromOrder`, `Papers.arxiv_2310_04471.bfdOrder`,
  `Papers.arxiv_2310_04471.bfdPacking`.

## Source correspondence

- `sn-article.tex:190-194` (Section 5.1): `bestFitBin`, `bestFitStep`,
  `bestFitPackingFromOrder`, `bfdOrder`, `bfdPacking`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section Helpers

/-- Select a minimum-scoring element from a list, returning `none` iff the list is empty. -/
@[expose] noncomputable def listArgminBy? {α β : Type*} [LinearOrder β]
    (score : α → β) : List α → Option α
  | [] => none
  | a :: t =>
    match listArgminBy? score t with
    | none => some a
    | some b => if score b < score a then some b else some a

/-- Select a maximum-scoring element from a list, returning `none` iff the list is empty. -/
@[expose] noncomputable def listArgmaxBy? {α β : Type*} [LinearOrder β]
    (score : α → β) (L : List α) : Option α :=
  listArgminBy? (fun x ↦ OrderDual.toDual (score x)) L

/-- `listArgminBy?` on a singleton list returns its unique element. -/
@[simp]
theorem listArgminBy_singleton {α β : Type*} [LinearOrder β] (score : α → β) (a : α) :
    listArgminBy? score [a] = some a :=
  rfl

/-- `listArgminBy? score L` returns `none` iff `L` is empty. -/
theorem listArgminBy_eq_none_iff {α β : Type*} [LinearOrder β]
    (score : α → β) : ∀ L : List α, listArgminBy? score L = none ↔ L = []
  | [] => by simp [listArgminBy?]
  | a :: t => by
    simp only [listArgminBy?, List.cons_ne_nil, iff_false]
    cases listArgminBy? score t with
    | none => simp
    | some b => dsimp only; split_ifs <;> simp

/-- Any element returned by `listArgminBy? score L` belongs to `L`. -/
theorem listArgminBy_mem {α β : Type*} [LinearOrder β]
    (score : α → β) : ∀ {L : List α} {x : α}, listArgminBy? score L = some x → x ∈ L
  | [], _, h => by simp [listArgminBy?] at h
  | a :: t, x, h => by
    simp only [listArgminBy?] at h
    cases ht : listArgminBy? score t with
    | none => rw [ht] at h; cases Option.some.inj h; exact List.mem_cons_self
    | some b =>
      rw [ht] at h; dsimp only at h
      split_ifs at h
      · cases Option.some.inj h; exact List.mem_cons_of_mem a (listArgminBy_mem score ht)
      · cases Option.some.inj h; exact List.mem_cons_self

/-- Any element returned by `listArgminBy? score L` minimizes `score` across `L`. -/
theorem listArgminBy_le {α β : Type*} [LinearOrder β]
    (score : α → β) : ∀ {L : List α} {x : α}, listArgminBy? score L = some x →
      ∀ y ∈ L, score x ≤ score y
  | [], _, h, _, hy => by simp at hy
  | a :: t, x, h, y, hy => by
    simp only [listArgminBy?] at h
    cases ht : listArgminBy? score t with
    | none =>
      rw [ht] at h; cases Option.some.inj h
      have hnil := (listArgminBy_eq_none_iff score t).mp ht
      subst hnil; simp only [List.mem_singleton] at hy; subst hy; exact le_rfl
    | some b =>
      rw [ht] at h; dsimp only at h
      have ih := listArgminBy_le score ht
      split_ifs at h with hlt
      · cases Option.some.inj h
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact le_of_lt hlt
        · exact ih y hyt
      · cases Option.some.inj h
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (le_of_not_gt hlt) (ih y hyt)

/-- `listArgmaxBy? score L` returns `none` iff `L` is empty. -/
theorem listArgmaxBy_eq_none_iff {α β : Type*} [LinearOrder β]
    (score : α → β) (L : List α) : listArgmaxBy? score L = none ↔ L = [] :=
  listArgminBy_eq_none_iff _ L

/-- Any element returned by `listArgmaxBy? score L` belongs to `L`. -/
theorem listArgmaxBy_mem {α β : Type*} [LinearOrder β]
    (score : α → β) {L : List α} {x : α} (h : listArgmaxBy? score L = some x) : x ∈ L :=
  listArgminBy_mem _ h

/-- Any element returned by `listArgmaxBy? score L` maximizes `score` across `L`. -/
theorem listArgmaxBy_le {α β : Type*} [LinearOrder β]
    (score : α → β) {L : List α} {x : α} (h : listArgmaxBy? score L = some x) :
    ∀ y ∈ L, score y ≤ score x := fun y hy ↦
  OrderDual.toDual_le_toDual.mp (listArgminBy_le (fun z ↦ OrderDual.toDual (score z)) h y hy)

/-- One of the most frequent colors in a finite set `S` under `c : ι → κ` (returning `none` iff
`S = ∅`). -/
@[expose] noncomputable def mostFreqColor {ι κ : Type*} (S : Finset ι) (c : ι → κ) : Option κ := by
  classical
  exact Option.map c
    (listArgmaxBy? (fun x : ι ↦ (S.filter fun y ↦ c y = c x).card) S.toList)

/-- Definitional formula for `mostFreqColor`. -/
theorem mostFreqColor_def {ι κ : Type*} (S : Finset ι) (c : ι → κ) :
    mostFreqColor S c = (by
      classical
      exact Option.map c
        (listArgmaxBy? (fun x : ι ↦ (S.filter fun y ↦ c y = c x).card) S.toList)) :=
  rfl

/-- Characterization of `mostFreqColor S c = some g`: some item in `S` has color `g`, and every
color `h` occurs at most as often as `g` in `S`. -/
theorem mostFreqColor_spec {ι κ : Type*} [DecidableEq κ] {S : Finset ι} {c : ι → κ} {g : κ}
    (hg : mostFreqColor S c = some g) :
    (∃ x ∈ S, c x = g) ∧
      ∀ h : κ, (S.filter fun y ↦ c y = h).card ≤ (S.filter fun y ↦ c y = g).card := by
  classical
  rw [mostFreqColor_def] at hg
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hg
  refine ⟨⟨a, Finset.mem_toList.mp (listArgmaxBy_mem _ ha), rfl⟩, fun h ↦ ?_⟩
  by_cases hex : ∃ y ∈ S, c y = h
  · obtain ⟨y, hy_mem, rfl⟩ := hex
    convert listArgmaxBy_le _ ha y (Finset.mem_toList.mpr hy_mem)
  · have hzero : (S.filter fun y ↦ c y = h).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun y hy hcy ↦ hex ⟨y, hy, hcy⟩
    omega

/-- For any nonempty `S`, `mostFreqColor S c` produces `some g`. -/
theorem mostFreqColor_eq_some_of_nonempty {ι κ : Type*} {S : Finset ι} {c : ι → κ}
    (hne : S.Nonempty) : ∃ g : κ, mostFreqColor S c = some g := by
  classical
  rw [mostFreqColor_def]
  have hlist : S.toList ≠ [] := fun hnil ↦ by
    obtain ⟨x, hx⟩ := hne
    have hmem : x ∈ S.toList := Finset.mem_toList.mpr hx
    simp [hnil] at hmem
  cases hm : listArgmaxBy? (fun x : ι ↦ (S.filter fun y ↦ c y = c x).card) S.toList with
  | none => exact False.elim (hlist ((listArgmaxBy_eq_none_iff _ _).mp hm))
  | some a => exact ⟨c a, by simp⟩

/-- Pattern insertion characterization: if `inst.IsPattern B` and `i ∉ B`, then `insert i B`
is a valid pattern iff `inst.weight i ≤ inst.resCap B` and `B.tightColor inst.color ≠
some (inst.color i)`. -/
theorem isPattern_insert_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {B : Finset ι} {i : ι} (hB : inst.IsPattern B) (hi : i ∉ B) :
    inst.IsPattern (insert i B) ↔
      inst.weight i ≤ inst.resCap B ∧ B.tightColor inst.color ≠ some (inst.color i) := by
  rw [CBPPInstance.isPattern_iff, Finset.sum_insert hi, CBPPInstance.resCap_apply,
    Finset.hasNonAdjColorPerm_insert_iff hB.2 hi]
  exact ⟨fun ⟨hw, hc⟩ ↦ ⟨by linarith, hc⟩, fun ⟨hw, hc⟩ ↦ ⟨by linarith, hc⟩⟩

/-- Replace every occurrence of bin `B₀` in `bins` with `B₁`. -/
@[expose] noncomputable def replaceBin {ι : Type*} [DecidableEq ι]
    (bins : List (Finset ι)) (B₀ B₁ : Finset ι) : List (Finset ι) :=
  bins.map fun B ↦ if B = B₀ then B₁ else B

/-- Definitional formula for `replaceBin`. -/
theorem replaceBin_def {ι : Type*} [DecidableEq ι]
    (bins : List (Finset ι)) (B₀ B₁ : Finset ι) :
    replaceBin bins B₀ B₁ = bins.map fun B ↦ if B = B₀ then B₁ else B :=
  rfl

/-- Replacing a bin preserves the length of the bin list. -/
@[simp]
theorem replaceBin_length {ι : Type*} [DecidableEq ι]
    (bins : List (Finset ι)) (B₀ B₁ : Finset ι) :
    (replaceBin bins B₀ B₁).length = bins.length :=
  List.length_map _

/-- Replacing `B₀` by `B₁` in a singleton list `[B₀]` yields `[B₁]`. -/
@[simp]
theorem replaceBin_singleton {ι : Type*} [DecidableEq ι] (B₀ B₁ : Finset ι) :
    replaceBin [B₀] B₀ B₁ = [B₁] := by
  simp [replaceBin_def]

/-- Membership characterization for `replaceBin bins B₀ B₁`. -/
theorem replaceBin_mem_iff {ι : Type*} [DecidableEq ι]
    {bins : List (Finset ι)} {B₀ B₁ B : Finset ι} :
    B ∈ replaceBin bins B₀ B₁ ↔ (B = B₁ ∧ B₀ ∈ bins) ∨ (B ∈ bins ∧ B ≠ B₀) := by
  rw [replaceBin_def, List.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    by_cases hA0 : A = B₀
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hA0)]
      exact Or.inl ⟨rfl, hA0 ▸ hA⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hA0 h)]
      exact Or.inr ⟨hA, hA0⟩
  · rintro (⟨rfl, hB₀⟩ | ⟨hB, hne⟩)
    · exact ⟨B₀, hB₀, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)⟩
    · exact ⟨B, hB, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)⟩

/-- Invariant satisfied by incremental CBPP bin-packing states `(bins, rem)`: bins in `bins` are
nonempty pairwise disjoint valid patterns disjoint from `rem`, covering every item not in `rem`. -/
@[expose] def PackInv {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (rem : Finset ι) : Prop :=
  (∀ B ∈ bins, B.Nonempty) ∧ bins.Pairwise Disjoint ∧ (∀ B ∈ bins, Disjoint B rem) ∧
    (∀ x, x ∉ rem → ∃ B ∈ bins, x ∈ B) ∧ (∀ B ∈ bins, inst.IsPattern B)

/-- Characterization of `PackInv`. -/
theorem packInv_iff {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ)
    (bins : List (Finset ι)) (rem : Finset ι) :
    PackInv inst bins rem ↔
      (∀ B ∈ bins, B.Nonempty) ∧ bins.Pairwise Disjoint ∧ (∀ B ∈ bins, Disjoint B rem) ∧
        (∀ x, x ∉ rem → ∃ B ∈ bins, x ∈ B) ∧ (∀ B ∈ bins, inst.IsPattern B) :=
  Iff.rfl

/-- The empty bin list with all items remaining satisfies `PackInv`. -/
theorem packInv_empty {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ) :
    PackInv inst [] Finset.univ :=
  ⟨by simp, List.Pairwise.nil, by simp, by simp, by simp⟩

/-- Convert a complete packing state `PackInv inst bins ∅` into a feasible `CBPPPacking`. -/
@[expose] def packInvToPacking {ι κ : Type*} [Fintype ι] {inst : CBPPInstance ι κ}
    {bins : List (Finset ι)} (h : PackInv inst bins ∅) : CBPPPacking inst :=
  { bins := bins
    nonempty := h.1
    pairwiseDisjoint := h.2.1
    cover := fun i ↦ h.2.2.2.1 i (Finset.notMem_empty i)
    valid := h.2.2.2.2 }

/-- Appending a new valid nonempty bin `B₁ ⊆ rem` preserves `PackInv`. -/
theorem packInv_append {ι κ : Type*} [Fintype ι] [DecidableEq ι] {inst : CBPPInstance ι κ}
    {bins : List (Finset ι)} {rem B₁ : Finset ι} (h : PackInv inst bins rem)
    (hne : B₁.Nonempty) (hsub : B₁ ⊆ rem) (hpat : inst.IsPattern B₁) :
    PackInv inst (bins ++ [B₁]) (rem \ B₁) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    rcases List.mem_append.mp hB with hB' | hB'
    · exact h.1 B hB'
    · rw [List.mem_singleton] at hB'; exact hB' ▸ hne
  · rw [List.pairwise_append]
    exact ⟨h.2.1, List.pairwise_singleton _ _, fun B hB C hC ↦ by
      rw [List.mem_singleton] at hC; subst hC
      exact Finset.disjoint_of_subset_right hsub (h.2.2.1 B hB)⟩
  · intro B hB
    rcases List.mem_append.mp hB with hB' | hB'
    · exact Finset.disjoint_of_subset_right Finset.sdiff_subset (h.2.2.1 B hB')
    · rw [List.mem_singleton] at hB'; subst hB'; exact disjoint_sdiff_self_right
  · intro x hx
    by_cases hxB₁ : x ∈ B₁
    · exact ⟨B₁, List.mem_append.mpr (Or.inr List.mem_cons_self), hxB₁⟩
    · obtain ⟨B, hB_mem, hxB⟩ := h.2.2.2.1 x fun hm ↦ hx (Finset.mem_sdiff.mpr ⟨hm, hxB₁⟩)
      exact ⟨B, List.mem_append.mpr (Or.inl hB_mem), hxB⟩
  · intro B hB
    rcases List.mem_append.mp hB with hB' | hB'
    · exact h.2.2.2.2 B hB'
    · rw [List.mem_singleton] at hB'; exact hB' ▸ hpat

/-- Extending an existing bin `B₀ ∈ bins` by `K ⊆ rem` preserves `PackInv`. -/
theorem packInv_replace {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {bins : List (Finset ι)} {rem B₀ K : Finset ι}
    (h : PackInv inst bins rem) (hB₀ : B₀ ∈ bins) (hK : K ⊆ rem)
    (hne : (B₀ ∪ K).Nonempty) (hpat : inst.IsPattern (B₀ ∪ K)) :
    PackInv inst (replaceBin bins B₀ (B₀ ∪ K)) (rem \ K) := by
  have hK_disj : ∀ B ∈ bins, Disjoint K B := fun B hB ↦
    Finset.disjoint_of_subset_left hK (h.2.2.1 B hB).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    rw [replaceBin_mem_iff] at hB
    rcases hB with ⟨rfl, _⟩ | ⟨hB', _⟩
    · exact hne
    · exact h.1 B hB'
  · rw [replaceBin_def, List.pairwise_map]
    refine h.2.1.imp_of_mem fun {A B} hA hB hAB ↦ ?_
    have hne_AB : A ≠ B := fun heq ↦ by
      subst heq; obtain ⟨x, hx⟩ := h.1 A hA; exact Finset.disjoint_left.mp hAB hx hx
    by_cases hA0 : A = B₀ <;> by_cases hB0 : B = B₀
    · exact False.elim (hne_AB (hA0.trans hB0.symm))
    · rw [ite_eq_left_iff.mpr (fun hm ↦ False.elim (hm hA0)),
        ite_eq_right_iff.mpr (fun hm ↦ False.elim (hB0 hm))]
      rw [hA0] at hAB
      exact Finset.disjoint_union_left.mpr ⟨hAB, hK_disj B hB⟩
    · rw [ite_eq_right_iff.mpr (fun hm ↦ False.elim (hA0 hm)),
        ite_eq_left_iff.mpr (fun hm ↦ False.elim (hm hB0))]
      rw [hB0] at hAB
      exact Finset.disjoint_union_right.mpr ⟨hAB, (hK_disj A hA).symm⟩
    · rw [ite_eq_right_iff.mpr (fun hm ↦ False.elim (hA0 hm)),
        ite_eq_right_iff.mpr (fun hm ↦ False.elim (hB0 hm))]
      exact hAB
  · intro B hB
    rw [replaceBin_mem_iff] at hB
    rcases hB with ⟨rfl, _⟩ | ⟨hB', _⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset (h.2.2.1 B₀ hB₀),
         disjoint_sdiff_self_right⟩
    · exact Finset.disjoint_of_subset_right Finset.sdiff_subset (h.2.2.1 B hB')
  · intro x hx
    by_cases hxK : x ∈ K
    · exact ⟨B₀ ∪ K, replaceBin_mem_iff.mpr (Or.inl ⟨rfl, hB₀⟩), Finset.mem_union_right _ hxK⟩
    · obtain ⟨B, hB_mem, hxB⟩ := h.2.2.2.1 x fun hm ↦ hx (Finset.mem_sdiff.mpr ⟨hm, hxK⟩)
      by_cases hBB₀ : B = B₀
      · subst hBB₀
        exact ⟨B ∪ K, replaceBin_mem_iff.mpr (Or.inl ⟨rfl, hB_mem⟩), Finset.mem_union_left _ hxB⟩
      · exact ⟨B, replaceBin_mem_iff.mpr (Or.inr ⟨hB_mem, hBB₀⟩), hxB⟩
  · intro B hB
    rw [replaceBin_mem_iff] at hB
    rcases hB with ⟨rfl, _⟩ | ⟨hB', _⟩
    · exact hpat
    · exact h.2.2.2.2 B hB'

end Helpers

section Section5_1_BestFit

variable {ι κ : Type*} [Fintype ι]

/-- Select the fullest open bin `B ∈ bins` (minimizing `inst.resCap B`) into which item `i` can
be packed without violating capacity or the color constraint (`tightColor ≠ some (c i)`). -/
@[expose] noncomputable def bestFitBin (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (i : ι) : Option (Finset ι) := by
  classical
  exact listArgminBy? inst.resCap
    (bins.filter fun B ↦ decide (i ∉ B ∧ inst.weight i ≤ inst.resCap B ∧
      B.tightColor inst.color ≠ some (inst.color i)))

/-- Definitional formula for `bestFitBin`. -/
theorem bestFitBin_def (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (i : ι) :
    bestFitBin inst bins i = (by
      classical
      exact listArgminBy? inst.resCap
        (bins.filter fun B ↦ decide (i ∉ B ∧ inst.weight i ≤ inst.resCap B ∧
          B.tightColor inst.color ≠ some (inst.color i)))) :=
  rfl

/-- `bestFitBin` returns `none` iff no bin in `bins` can accommodate `i`. -/
theorem bestFitBin_eq_none_iff {inst : CBPPInstance ι κ} [DecidableEq ι]
    {bins : List (Finset ι)} {i : ι} :
    bestFitBin inst bins i = none ↔
      ∀ B ∈ bins, i ∈ B ∨ inst.resCap B < inst.weight i ∨
        B.tightColor inst.color = some (inst.color i) := by
  classical
  rw [bestFitBin_def, listArgminBy_eq_none_iff, List.filter_eq_nil_iff]
  simp only [decide_eq_true_eq, not_and, not_not]
  constructor
  · intro h B hB
    by_cases hi : i ∈ B
    · exact Or.inl hi
    · by_cases hw : inst.weight i ≤ inst.resCap B
      · exact Or.inr (Or.inr (h B hB hi hw))
      · exact Or.inr (Or.inl (lt_of_not_ge hw))
  · intro h B hB hni hw
    rcases h B hB with hi | hlt | htight
    · exact False.elim (hni hi)
    · exact False.elim (not_lt_of_ge hw hlt)
    · exact htight

/-- Any bin returned by `bestFitBin` belongs to `bins`, minimizes `resCap`, and satisfies the
capacity and color-fit conditions. -/
theorem bestFitBin_spec {inst : CBPPInstance ι κ} [DecidableEq ι]
    {bins : List (Finset ι)} {i : ι} {B₀ : Finset ι}
    (h : bestFitBin inst bins i = some B₀) :
    B₀ ∈ bins ∧ i ∉ B₀ ∧ inst.weight i ≤ inst.resCap B₀ ∧
      B₀.tightColor inst.color ≠ some (inst.color i) ∧
      ∀ B ∈ bins, i ∉ B → inst.weight i ≤ inst.resCap B →
        B.tightColor inst.color ≠ some (inst.color i) →
        inst.resCap B₀ ≤ inst.resCap B := by
  classical
  rw [bestFitBin_def] at h
  have hmem := List.mem_filter.mp (listArgminBy_mem inst.resCap h)
  have hcond := decide_eq_true_eq.mp hmem.2
  refine ⟨hmem.1, hcond.1, hcond.2.1, hcond.2.2, fun B hB hni hw htight ↦ ?_⟩
  exact listArgminBy_le inst.resCap h B
    (List.mem_filter.mpr ⟨hB, decide_eq_true ⟨hni, hw, htight⟩⟩)

/-- Single Best Fit step: insert `i` into `bestFitBin inst bins i` if found, otherwise append a
new singleton bin `{i}`. -/
@[expose] noncomputable def bestFitStep (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (i : ι) : List (Finset ι) :=
  match bestFitBin inst bins i with
  | some B₀ => replaceBin bins B₀ (insert i B₀)
  | none => bins ++ [{i}]

/-- Definitional formula for `bestFitStep`. -/
theorem bestFitStep_def (inst : CBPPInstance ι κ) [DecidableEq ι]
    (bins : List (Finset ι)) (i : ι) :
    bestFitStep inst bins i =
      match bestFitBin inst bins i with
      | some B₀ => replaceBin bins B₀ (insert i B₀)
      | none => bins ++ [{i}] :=
  rfl

/-- A single `bestFitStep` preserves `PackInv` and removes item `i` from `rem`. -/
theorem bestFitStep_packInv {inst : CBPPInstance ι κ} [DecidableEq ι]
    {bins : List (Finset ι)} {rem : Finset ι} {i : ι}
    (h : PackInv inst bins rem) (hi : i ∈ rem) :
    PackInv inst (bestFitStep inst bins i) (rem.erase i) := by
  have hrem_eq : rem.erase i = rem \ {i} := by ext x; simp [and_comm]
  rw [bestFitStep_def, hrem_eq]
  cases hfit : bestFitBin inst bins i with
  | some B₀ =>
    dsimp only
    obtain ⟨hB₀_mem, hiB₀, hw, htight, _⟩ := bestFitBin_spec hfit
    have hins_eq : insert i B₀ = B₀ ∪ {i} := by ext x; simp
    rw [hins_eq]
    exact packInv_replace h hB₀_mem (Finset.singleton_subset_iff.mpr hi)
      ⟨i, Finset.mem_union_right _ (Finset.mem_singleton_self i)⟩
      (hins_eq ▸ (isPattern_insert_iff (h.2.2.2.2 B₀ hB₀_mem) hiB₀).mpr ⟨hw, htight⟩)
  | none =>
    exact packInv_append h ⟨i, Finset.mem_singleton_self i⟩
      (Finset.singleton_subset_iff.mpr hi) (CBPPInstance.isPattern_singleton inst i)

/-- Folding `bestFitStep` over a duplicate-free list `L` covering `rem` preserves `PackInv` down
to `∅`. -/
theorem bestFitFoldl_packInv {inst : CBPPInstance ι κ} [DecidableEq ι] :
    ∀ (L : List ι) (bins : List (Finset ι)) (rem : Finset ι),
      L.Nodup → L.toFinset = rem → PackInv inst bins rem →
      PackInv inst (L.foldl (bestFitStep inst) bins) ∅
  | [], bins, rem, _, hset, hinv => by
    have : rem = ∅ := by simpa using hset.symm
    simpa [this] using hinv
  | a :: t, bins, rem, hnod, hset, hinv => by
    rw [List.nodup_cons] at hnod
    have ha : a ∈ rem := hset ▸ List.mem_toFinset.mpr List.mem_cons_self
    have ht_set : t.toFinset = rem.erase a := by
      rw [← hset]
      ext x
      simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons]
      exact ⟨fun hx ↦ ⟨fun h ↦ hnod.1 (h ▸ hx), Or.inr hx⟩,
        fun ⟨hne, h⟩ ↦ h.elim (fun h' ↦ False.elim (hne h')) id⟩
    simpa [List.foldl_cons] using bestFitFoldl_packInv t (bestFitStep inst bins a)
      (rem.erase a) hnod.2 ht_set (bestFitStep_packInv hinv ha)

/-- Folding `bestFitStep` over any permutation of `Finset.univ.toList` yields `PackInv` at `∅`. -/
theorem bestFitFoldl_packInv_univ {inst : CBPPInstance ι κ} [DecidableEq ι]
    (order : List ι) (hperm : order.Perm (Finset.univ : Finset ι).toList) :
    PackInv inst (order.foldl (bestFitStep inst) []) ∅ :=
  bestFitFoldl_packInv order [] Finset.univ (hperm.nodup_iff.mpr (Finset.nodup_toList _))
    (by ext x; simp [hperm.mem_iff]) (packInv_empty inst)

/-- Feasible CBPP packing produced by running Best Fit along an arbitrary item ordering
`order : List ι` permuting `Finset.univ.toList`. -/
@[expose] noncomputable def bestFitPackingFromOrder (inst : CBPPInstance ι κ)
    (order : List ι) (hperm : order.Perm (Finset.univ : Finset ι).toList) :
    CBPPPacking inst := by
  classical
  exact packInvToPacking (bestFitFoldl_packInv_univ order hperm)

/-- Definitional formula for the bins of `bestFitPackingFromOrder`. -/
theorem bestFitPackingFromOrder_bins (inst : CBPPInstance ι κ)
    (order : List ι) (hperm : order.Perm (Finset.univ : Finset ι).toList) :
    (bestFitPackingFromOrder inst order hperm).bins = (by
      classical exact order.foldl (bestFitStep inst) []) :=
  rfl

/-- Bin list of `bestFitPackingFromOrder` evaluated with an explicit `[DecidableEq ι]`. -/
theorem bestFitPackingFromOrder_bins_eq [d : DecidableEq ι] (inst : CBPPInstance ι κ)
    (order : List ι) (hperm : order.Perm (Finset.univ : Finset ι).toList) :
    (bestFitPackingFromOrder inst order hperm).bins = order.foldl (bestFitStep inst) [] := by
  rw [bestFitPackingFromOrder_bins]
  have hsub : (fun a b ↦ Classical.propDecidable (a = b)) = d := Subsingleton.elim _ _
  exact congrFun (congrArg (fun d' ↦ order.foldl (@bestFitStep ι κ _ inst d')) hsub) []


/-- Non-increasing weight ordering of all items in `ι`. -/
@[expose] noncomputable def bfdOrder (inst : CBPPInstance ι κ) : List ι := by
  classical
  exact (Finset.univ : Finset ι).toList.mergeSort
    (fun a b ↦ decide (inst.weight b ≤ inst.weight a))

/-- Definitional formula for `bfdOrder`. -/
theorem bfdOrder_def (inst : CBPPInstance ι κ) :
    bfdOrder inst = (by
      classical
      exact (Finset.univ : Finset ι).toList.mergeSort
        (fun a b ↦ decide (inst.weight b ≤ inst.weight a))) :=
  rfl

/-- `bfdOrder inst` is a permutation of `Finset.univ.toList`. -/
theorem bfdOrder_perm (inst : CBPPInstance ι κ) :
    (bfdOrder inst).Perm (Finset.univ : Finset ι).toList := by
  classical
  rw [bfdOrder_def]
  exact List.mergeSort_perm _ _

/-- `bfdOrder inst` is sorted in non-increasing order of item weight. -/
theorem bfdOrder_pairwise (inst : CBPPInstance ι κ) :
    (bfdOrder inst).Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a) := by
  classical
  rw [bfdOrder_def]
  have hp : ((Finset.univ : Finset ι).toList.mergeSort
      (fun a b ↦ decide (inst.weight b ≤ inst.weight a))).Pairwise
      (fun a b ↦ decide (inst.weight b ≤ inst.weight a) = true) := by
    refine List.pairwise_mergeSort ?_ ?_ _
    · intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hbc hab
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  exact hp.imp fun h ↦ decide_eq_true_eq.mp h

/-- Best Fit Decreasing (BFD) heuristic (`Section 5.1`): process items in `bfdOrder inst` using
Best Fit. -/
@[expose] noncomputable def bfdPacking (inst : CBPPInstance ι κ) : CBPPPacking inst :=
  bestFitPackingFromOrder inst (bfdOrder inst) (bfdOrder_perm inst)

/-- Definitional formula for `bfdPacking`. -/
theorem bfdPacking_def (inst : CBPPInstance ι κ) :
    bfdPacking inst = bestFitPackingFromOrder inst (bfdOrder inst) (bfdOrder_perm inst) :=
  rfl

end Section5_1_BestFit

end Papers.arxiv_2310_04471
