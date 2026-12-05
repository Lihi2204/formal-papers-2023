/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v1), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04471.SwapItems

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Swap-and-Move Moves, Tight-Color DP Table, and Start Index

Core definitions and setup for Section 6.2.4 (Algorithm 6, `alg:SwapAndMove`,
`sn-article.tex:403-462`) of da Silva, Borges, and Schouery, *Fast Neighborhood Search Heuristics
for the Colored Bin Packing Problem* (`arXiv:2310.04471v1`), verified under standard Lean axioms
(the scanning loop, `swapAndMoveAlg`, Case-1 `prev` complexity counterexample, and repaired
`O(|B_max|)` search live in `Papers.arxiv_2310_04471.SwapAndMoveSearch`):

1. **Valid Swap-and-Move moves and execution**: `IsValidSwapAndMove`, `isValidSwapAndMove_iff`,
   `IsValidSwapAndMove.toValidSwapSym`, `isValidSwapAndMove_of_isValidSwapSym`,
   `resCap_swapAndMoveBin_i`, `resCap_swapAndMoveBin_k`, `applySwapAndMove`, and exact bin-count
   change `applySwapAndMove_bins_length`.
2. **Removable items and tight-color lemmas**: `swapAndMoveRemovable`,
   `removable_color_eq_tightColor`, and `swapBin_insert_hasNonAdj_iff`.
3. **Dynamic-programming `prev` tables**: literal tight-color `swapAndMovePrevTight` from
   Algorithm 6 (`sn-article.tex:428`) and repaired color-keyed `swapAndMovePrevByColor`, with
   length, recurrence, strict-descent, and skip-invariance lemmas.
4. **Start-index search specification**: `swapAndMoveStartIdx`, `swapAndMoveStartIdx_le_length`,
   and `swapAndMoveStartIdx_spec`.

## Main declarations

- `Papers.arxiv_2310_04471.IsValidSwapAndMove`,
  `Papers.arxiv_2310_04471.applySwapAndMove`,
  `Papers.arxiv_2310_04471.applySwapAndMove_bins_length`.
- `Papers.arxiv_2310_04471.swapAndMoveRemovable`,
  `Papers.arxiv_2310_04471.removable_color_eq_tightColor`,
  `Papers.arxiv_2310_04471.swapBin_insert_hasNonAdj_iff`.
- `Papers.arxiv_2310_04471.swapAndMovePrevTight`,
  `Papers.arxiv_2310_04471.swapAndMovePrevByColor`,
  `Papers.arxiv_2310_04471.swapAndMoveStartIdx`,
  `Papers.arxiv_2310_04471.swapAndMoveStartIdx_spec`.

## Source correspondence

- `sn-article.tex:403-462` (Section 6.2.4, Algorithm 6 `\label{alg:SwapAndMove}`):
  Swap-and-Move move validity, removable-item filter, `prev` jump tables, and start index;
  the scanning loop, optimality theorem, complexity counterexample, and repaired `prevByColor`
  search are formalized in `Papers.arxiv_2310_04471.SwapAndMoveSearch`.

## Formalization Notes

In `sn-article.tex:410-412, 428`, the DP table `prev` (`swapAndMovePrevTight`) keys on
`tight(B(I'[i]))` rather than item color `c_{I'[i]}`; when non-tight bins of size `2` exist,
the scan can take linear steps. The repaired table `swapAndMovePrevByColor` keys directly on
`inst.color`, and both the counterexample and repaired `O(|B_max|)` step bound are formalized in
`Papers.arxiv_2310_04471.SwapAndMoveSearch`.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section SwapAndMoveDefinitions

variable {ι κ : Type*} [Fintype ι]

private lemma not_mem_binOf_of_ne' {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (hne : binOf S i ≠ binOf S j) : j ∉ binOf S i := by
  intro hj
  exact hne ((binOf_eq_binOf_iff S j i).mpr hj).symm

private lemma ne_of_binOf_ne' {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (hne : binOf S i ≠ binOf S j) : i ≠ j := by
  intro heq
  subst heq
  exact hne rfl

/-- Validity predicate for a Swap-and-Move triple `(i, j, k)` in packing `S`: `i`, `j`, `k` lie
in pairwise distinct bins, swapping `i` and `j` is valid (capacity and color), moving `k` into
`B'(i) = insert j ((binOf S i).erase i)` preserves capacity and color feasibility, and
`B(k) \ {k}` preserves color feasibility. -/
def IsValidSwapAndMove [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i j k : ι) : Prop :=
  binOf S i ≠ binOf S j ∧
  binOf S k ≠ binOf S i ∧
  binOf S k ≠ binOf S j ∧
  0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j - inst.weight k ∧
  0 ≤ inst.resCap (binOf S j) + inst.weight j - inst.weight i ∧
  (insert j ((binOf S i).erase i)).HasNonAdjColorPerm inst.color ∧
  (insert k (insert j ((binOf S i).erase i))).HasNonAdjColorPerm inst.color ∧
  (insert i ((binOf S j).erase j)).HasNonAdjColorPerm inst.color ∧
  ((binOf S k).erase k).HasNonAdjColorPerm inst.color

/-- Unfolding characterization of `IsValidSwapAndMove`. -/
theorem isValidSwapAndMove_iff [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i j k : ι) :
    IsValidSwapAndMove inst S i j k ↔
      binOf S i ≠ binOf S j ∧
      binOf S k ≠ binOf S i ∧
      binOf S k ≠ binOf S j ∧
      0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j - inst.weight k ∧
      0 ≤ inst.resCap (binOf S j) + inst.weight j - inst.weight i ∧
      (insert j ((binOf S i).erase i)).HasNonAdjColorPerm inst.color ∧
      (insert k (insert j ((binOf S i).erase i))).HasNonAdjColorPerm inst.color ∧
      (insert i ((binOf S j).erase j)).HasNonAdjColorPerm inst.color ∧
      ((binOf S k).erase k).HasNonAdjColorPerm inst.color := by
  rw [IsValidSwapAndMove]

/-- Every valid Swap-and-Move triple `(i, j, k)` induces a valid symmetric swap `(i, j)`. -/
theorem IsValidSwapAndMove.toValidSwapSym [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j k : ι} (h : IsValidSwapAndMove inst S i j k) :
    IsValidSwapSym inst S i j := by
  rw [isValidSwapAndMove_iff] at h
  rw [isValidSwapSym_iff]
  have hwk : 0 < inst.weight k := inst.hweight_pos k
  exact ⟨h.1, by linarith [h.2.2.2.1], h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Constructing `IsValidSwapAndMove` from a valid symmetric swap `(i, j)` and the move-`k`
conditions. -/
theorem isValidSwapAndMove_of_isValidSwapSym [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j k : ι} (hswap : IsValidSwapSym inst S i j)
    (hki : binOf S k ≠ binOf S i) (hkj : binOf S k ≠ binOf S j)
    (hcap : 0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j - inst.weight k)
    (hcolI : (insert k (insert j ((binOf S i).erase i))).HasNonAdjColorPerm inst.color)
    (hcolK : ((binOf S k).erase k).HasNonAdjColorPerm inst.color) :
    IsValidSwapAndMove inst S i j k := by
  rw [isValidSwapSym_iff] at hswap
  rw [isValidSwapAndMove_iff]
  exact ⟨hswap.1, hki, hkj, hcap, hswap.2.2.1, hswap.2.2.2.1, hcolI, hswap.2.2.2.2, hcolK⟩

private lemma isValidSwapAndMove_congr_decidable {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    (d₁ d₂ : DecidableEq ι) (i j k : ι) :
    @IsValidSwapAndMove ι κ _ d₁ inst S i j k ↔ @IsValidSwapAndMove ι κ _ d₂ inst S i j k := by
  have heq : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst heq
  rfl

private lemma sum_swapAndMoveBin_i [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j k : ι} (hij : binOf S i ≠ binOf S j)
    (hki : binOf S k ≠ binOf S i) (hkj : binOf S k ≠ binOf S j) :
    (∑ x ∈ insert k (insert j ((binOf S i).erase i)), inst.weight x) =
      (∑ x ∈ binOf S i, inst.weight x) - inst.weight i + inst.weight j + inst.weight k := by
  have hjnot : j ∉ (binOf S i).erase i := fun hm ↦
    not_mem_binOf_of_ne' hij (Finset.mem_of_mem_erase hm)
  have hknot : k ∉ insert j ((binOf S i).erase i) := by
    rw [Finset.mem_insert]
    rintro (rfl | hm)
    · exact hkj rfl
    · exact not_mem_binOf_of_ne' hki.symm (Finset.mem_of_mem_erase hm)
  rw [Finset.sum_insert hknot, Finset.sum_insert hjnot, Finset.sum_erase_eq_sub (mem_binOf S i)]
  ring

/-- Residual capacity of `B''(i) = insert k (insert j ((binOf S i).erase i))`. -/
theorem resCap_swapAndMoveBin_i [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j k : ι} (hij : binOf S i ≠ binOf S j)
    (hki : binOf S k ≠ binOf S i) (hkj : binOf S k ≠ binOf S j) :
    inst.resCap (insert k (insert j ((binOf S i).erase i))) =
      inst.resCap (binOf S i) + inst.weight i - inst.weight j - inst.weight k := by
  rw [CBPPInstance.resCap_apply, CBPPInstance.resCap_apply, sum_swapAndMoveBin_i hij hki hkj]
  ring

/-- Residual capacity of `B'(k) = (binOf S k).erase k`. -/
theorem resCap_swapAndMoveBin_k [DecidableEq ι] {inst : CBPPInstance ι κ}
    (S : CBPPPacking inst) (k : ι) :
    inst.resCap ((binOf S k).erase k) = inst.resCap (binOf S k) + inst.weight k := by
  rw [CBPPInstance.resCap_apply, CBPPInstance.resCap_apply,
    Finset.sum_erase_eq_sub (mem_binOf S k)]
  ring

private lemma pairwise_filterMap {α β : Type*} {R : α → α → Prop} {R' : β → β → Prop}
    (f : α → Option β) :
    ∀ {l : List α}, l.Pairwise R →
      (∀ a ∈ l, ∀ b ∈ l, R a b → ∀ a' ∈ f a, ∀ b' ∈ f b, R' a' b') →
      (l.filterMap f).Pairwise R'
  | [], _, _ => List.Pairwise.nil
  | a :: t, hp, hrel => by
    rw [List.pairwise_cons] at hp
    have htail : (t.filterMap f).Pairwise R' := pairwise_filterMap f hp.2
      fun u hu v hv huv u' hu' v' hv' ↦
        hrel u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv) huv u' hu' v' hv'
    cases hfa : f a with
    | none => simpa [List.filterMap_cons, hfa] using htail
    | some a' =>
      simp only [List.filterMap_cons, hfa, List.pairwise_cons]
      refine ⟨fun b' hb' ↦ ?_, htail⟩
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
    · have hlen : (t.filterMap f).length = t.length :=
        length_filterMap_of_all_isSome f fun x hx ↦
          hsome x (List.mem_cons_of_mem x₀ hx) fun heq ↦ hnd.1 (heq ▸ hx)
      simp only [List.filterMap_cons, hnone, List.length_cons, Nat.add_sub_cancel]
      exact hlen
    · have ha_ne : a ≠ x₀ := fun heq ↦ hnd.1 (heq ▸ hxt)
      rcases Option.isSome_iff_exists.mp (hsome a List.mem_cons_self ha_ne) with ⟨a', hfa⟩
      have iht := ih hnd.2 hxt fun x hx hne ↦ hsome x (List.mem_cons_of_mem a hx) hne
      have hpos : 1 ≤ t.length := List.length_pos_of_mem hxt
      simp only [List.filterMap_cons, hfa, List.length_cons, iht]
      omega

/-- Execute a valid Swap-and-Move triple `(i, j, k)` on packing `S`: replace `B(i)` with
`insert k (insert j ((binOf S i).erase i))`, replace `B(j)` with `insert i ((binOf S j).erase j)`,
and replace `B(k)` with `(binOf S k).erase k` (removing the bin if it becomes empty). -/
noncomputable def applySwapAndMove [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i j k : ι) (h : IsValidSwapAndMove inst S i j k) :
    CBPPPacking inst :=
  let hv := (isValidSwapAndMove_iff inst S i j k).mp h
  let Bi' := insert k (insert j ((binOf S i).erase i))
  let Bj' := insert i ((binOf S j).erase j)
  let Bk' := (binOf S k).erase k
  let f : Finset ι → Option (Finset ι) := fun B ↦
    if B = binOf S i then some Bi'
    else if B = binOf S j then some Bj'
    else if B = binOf S k then if Bk'.Nonempty then some Bk' else none
    else some B
  { bins := S.bins.filterMap f
    nonempty := by
      intro B hB
      rcases List.mem_filterMap.mp hB with ⟨B₀, hB₀, hfb⟩
      dsimp only [f] at hfb
      by_cases hi : B₀ = binOf S i
      · rw [ite_eq_left hi] at hfb; cases Option.some.inj hfb
        exact ⟨k, Finset.mem_insert_self _ _⟩
      · rw [ite_eq_right hi] at hfb
        by_cases hj : B₀ = binOf S j
        · rw [ite_eq_left hj] at hfb; cases Option.some.inj hfb
          exact ⟨i, Finset.mem_insert_self _ _⟩
        · rw [ite_eq_right hj] at hfb
          by_cases hk : B₀ = binOf S k
          · rw [ite_eq_left hk] at hfb
            split_ifs at hfb with hne
            cases Option.some.inj hfb; exact hne
          · rw [ite_eq_right hk] at hfb; cases Option.some.inj hfb
            exact S.nonempty B hB₀
    pairwiseDisjoint := by
      refine pairwise_filterMap f S.pairwiseDisjoint ?_
      intro B₁ hB₁ B₂ hB₂ hdisj B₁' h1 B₂' h2
      have hne12 : B₁ ≠ B₂ := by
        intro heq; subst heq
        obtain ⟨x, hx⟩ := S.nonempty B₁ hB₁
        exact Finset.disjoint_left.mp hdisj hx hx
      have hsub : ∀ B ∈ S.bins, ∀ B', f B = some B' → ∀ x ∈ B',
          (B = binOf S i ∧ (x = k ∨ x = j)) ∨
          (B = binOf S j ∧ x = i) ∨
          (x ∈ B ∧ x ≠ i ∧ x ≠ j ∧ x ≠ k) := by
        intro B _ B' hfb x hx
        dsimp only [f] at hfb
        by_cases hi : B = binOf S i
        · rw [ite_eq_left hi] at hfb; cases Option.some.inj hfb
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact Or.inl ⟨hi, Or.inl rfl⟩
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact Or.inl ⟨hi, Or.inr rfl⟩
            · refine Or.inr (Or.inr ⟨hi ▸ Finset.mem_of_mem_erase hx2,
                Finset.ne_of_mem_erase hx2, ?_, ?_⟩)
              · intro hxj; subst hxj
                exact not_mem_binOf_of_ne' hv.1 (Finset.mem_of_mem_erase hx2)
              · intro hxk; subst hxk
                exact not_mem_binOf_of_ne' hv.2.1.symm (Finset.mem_of_mem_erase hx2)
        · rw [ite_eq_right hi] at hfb
          by_cases hj : B = binOf S j
          · rw [ite_eq_left hj] at hfb; cases Option.some.inj hfb
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact Or.inr (Or.inl ⟨hj, rfl⟩)
            · refine Or.inr (Or.inr ⟨hj ▸ Finset.mem_of_mem_erase hx1, ?_,
                Finset.ne_of_mem_erase hx1, ?_⟩)
              · intro hxi; subst hxi
                exact not_mem_binOf_of_ne' hv.1.symm (Finset.mem_of_mem_erase hx1)
              · intro hxk; subst hxk
                exact not_mem_binOf_of_ne' hv.2.2.1.symm (Finset.mem_of_mem_erase hx1)
          · rw [ite_eq_right hj] at hfb
            by_cases hk : B = binOf S k
            · rw [ite_eq_left hk] at hfb
              split_ifs at hfb
              cases Option.some.inj hfb
              refine Or.inr (Or.inr ⟨hk ▸ Finset.mem_of_mem_erase hx, ?_, ?_,
                Finset.ne_of_mem_erase hx⟩)
              · intro hxi; subst hxi
                exact not_mem_binOf_of_ne' hv.2.1 (Finset.mem_of_mem_erase hx)
              · intro hxj; subst hxj
                exact not_mem_binOf_of_ne' hv.2.2.1 (Finset.mem_of_mem_erase hx)
            · rw [ite_eq_right hk] at hfb; cases Option.some.inj hfb
              refine Or.inr (Or.inr ⟨hx, ?_, ?_, ?_⟩)
              · intro hxi; subst hxi; exact hi (eq_binOf_of_mem ‹B ∈ S.bins› hx)
              · intro hxj; subst hxj; exact hj (eq_binOf_of_mem ‹B ∈ S.bins› hx)
              · intro hxk; subst hxk; exact hk (eq_binOf_of_mem ‹B ∈ S.bins› hx)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases hsub B₁ hB₁ B₁' h1 x hx1 with ⟨ha, hkj⟩ | ⟨ha, hxi1'⟩ | ⟨hx1B, hxi1, hxj1, hxk1⟩ <;>
      rcases hsub B₂ hB₂ B₂' h2 x hx2 with ⟨hb, hkj2⟩ | ⟨hb, hxi2'⟩ | ⟨hx2B, hxi2, hxj2, hxk2⟩
      · exact hne12 (ha.trans hb.symm)
      · rcases hkj with hxk | hxj
        · exact ne_of_binOf_ne' hv.2.1 (hxk ▸ hxi2')
        · exact ne_of_binOf_ne' hv.1 (hxi2'.symm.trans hxj)
      · rcases hkj with hxk | hxj
        · exact hxk2 hxk
        · exact hxj2 hxj
      · rcases hkj2 with hxk | hxj
        · exact ne_of_binOf_ne' hv.2.1 (hxk ▸ hxi1')
        · exact ne_of_binOf_ne' hv.1 (hxi1'.symm.trans hxj)
      · exact hne12 (ha.trans hb.symm)
      · exact hxi2 hxi1'
      · rcases hkj2 with hxk | hxj
        · exact hxk1 hxk
        · exact hxj1 hxj
      · exact hxi1 hxi2'
      · exact Finset.disjoint_left.mp hdisj hx1B hx2B
    cover := by
      intro x
      by_cases hxk : x = k
      · subst hxk
        refine ⟨Bi', List.mem_filterMap.mpr ⟨binOf S i, binOf_mem_bins S i, ?_⟩,
          Finset.mem_insert_self _ _⟩
        dsimp only [f]
        rw [ite_eq_left rfl]
      · by_cases hxj : x = j
        · subst hxj
          refine ⟨Bi', List.mem_filterMap.mpr ⟨binOf S i, binOf_mem_bins S i, ?_⟩,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          dsimp only [f]
          rw [ite_eq_left rfl]
        · by_cases hxi : x = i
          · subst hxi
            refine ⟨Bj', List.mem_filterMap.mpr ⟨binOf S j, binOf_mem_bins S j, ?_⟩,
              Finset.mem_insert_self _ _⟩
            dsimp only [f]
            rw [ite_eq_right hv.1.symm, ite_eq_left rfl]
          · by_cases hbk : binOf S x = binOf S k
            · have hxBk : x ∈ Bk' := Finset.mem_erase.mpr ⟨hxk, hbk ▸ mem_binOf S x⟩
              refine ⟨Bk', List.mem_filterMap.mpr ⟨binOf S k, binOf_mem_bins S k, ?_⟩, hxBk⟩
              dsimp only [f]
              rw [ite_eq_right hv.2.1, ite_eq_right hv.2.2.1, ite_eq_left rfl,
                ite_eq_left ⟨x, hxBk⟩]
            · refine ⟨if binOf S x = binOf S i then Bi'
                  else if binOf S x = binOf S j then Bj' else binOf S x,
                List.mem_filterMap.mpr ⟨binOf S x, binOf_mem_bins S x, ?_⟩, ?_⟩
              · dsimp only [f]
                by_cases h1 : binOf S x = binOf S i
                · rw [ite_eq_left h1, ite_eq_left h1]
                · rw [ite_eq_right h1, ite_eq_right h1]
                  by_cases h2 : binOf S x = binOf S j
                  · rw [ite_eq_left h2, ite_eq_left h2]
                  · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right hbk]
              · split_ifs with h1 h2
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_erase.mpr ⟨hxi, h1 ▸ mem_binOf S x⟩))
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_erase.mpr ⟨hxj, h2 ▸ mem_binOf S x⟩)
                · exact mem_binOf S x
    valid := by
      intro B hB
      rcases List.mem_filterMap.mp hB with ⟨B₀, hB₀, hfb⟩
      dsimp only [f] at hfb
      by_cases hi : B₀ = binOf S i
      · rw [ite_eq_left hi] at hfb; cases Option.some.inj hfb
        rw [CBPPInstance.isPattern_iff]
        refine ⟨?_, hv.2.2.2.2.2.2.1⟩
        have hres := resCap_swapAndMoveBin_i hv.1 hv.2.1 hv.2.2.1
        rw [CBPPInstance.resCap_apply] at hres
        linarith [hv.2.2.2.1]
      · rw [ite_eq_right hi] at hfb
        by_cases hj : B₀ = binOf S j
        · rw [ite_eq_left hj] at hfb; cases Option.some.inj hfb
          rw [CBPPInstance.isPattern_iff]
          refine ⟨?_, hv.2.2.2.2.2.2.2.1⟩
          have hres := resCap_swapBin_j hv.1
          rw [CBPPInstance.resCap_apply] at hres
          linarith [hv.2.2.2.2.1]
        · rw [ite_eq_right hj] at hfb
          by_cases hk : B₀ = binOf S k
          · rw [ite_eq_left hk] at hfb
            split_ifs at hfb
            cases Option.some.inj hfb
            rw [CBPPInstance.isPattern_iff]
            refine ⟨?_, hv.2.2.2.2.2.2.2.2⟩
            have hsub : ∑ x ∈ (binOf S k).erase k, inst.weight x ≤
                ∑ x ∈ binOf S k, inst.weight x := by
              rw [Finset.sum_erase_eq_sub (mem_binOf S k)]
              linarith [inst.hweight_pos k]
            exact hsub.trans (S.valid (binOf S k) (binOf_mem_bins S k)).1
          · rw [ite_eq_right hk] at hfb; cases Option.some.inj hfb
            exact S.valid B hB₀ }

/-- Definitional formula for the bin list of `applySwapAndMove`. -/
theorem applySwapAndMove_bins_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i j k : ι) (h : IsValidSwapAndMove inst S i j k) :
    (applySwapAndMove inst S i j k h).bins =
      S.bins.filterMap fun B ↦
        if B = binOf S i then some (insert k (insert j ((binOf S i).erase i)))
        else if B = binOf S j then some (insert i ((binOf S j).erase j))
        else if B = binOf S k then
          if ((binOf S k).erase k).Nonempty then some ((binOf S k).erase k) else none
        else some B := by
  rw [applySwapAndMove]

/-- Exact bin count after `applySwapAndMove`: decreases by `1` if `B(k)` was a singleton,
otherwise stays equal to `S.bins.length`. -/
theorem applySwapAndMove_bins_length [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i j k : ι) (h : IsValidSwapAndMove inst S i j k) :
    (applySwapAndMove inst S i j k h).bins.length =
      if (binOf S k).card = 1 then S.bins.length - 1 else S.bins.length := by
  have hv := (isValidSwapAndMove_iff inst S i j k).mp h
  rw [applySwapAndMove_bins_def]
  let f : Finset ι → Option (Finset ι) := fun B ↦
    if B = binOf S i then some (insert k (insert j ((binOf S i).erase i)))
    else if B = binOf S j then some (insert i ((binOf S j).erase j))
    else if B = binOf S k then
      if ((binOf S k).erase k).Nonempty then some ((binOf S k).erase k) else none
    else some B
  have hcard : ((binOf S k).erase k).Nonempty ↔ (binOf S k).card ≠ 1 := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero,
      Finset.card_erase_of_mem (mem_binOf S k)]
    have hpos : 1 ≤ (binOf S k).card := Finset.card_pos.mpr ⟨k, mem_binOf S k⟩
    omega
  by_cases h1 : (binOf S k).card = 1
  · rw [ite_eq_left h1]
    have hnot : ¬ ((binOf S k).erase k).Nonempty := hcard.not.mpr (not_not.mpr h1)
    refine length_filterMap_of_nodup_none_at S.nodup f (binOf_mem_bins S k) ?_ ?_
    · dsimp only [f]
      rw [ite_eq_right hv.2.1, ite_eq_right hv.2.2.1, ite_eq_left rfl, ite_eq_right hnot]
    · intro B _ _
      dsimp only [f]
      split_ifs <;> simp
  · rw [ite_eq_right h1]
    have hne : ((binOf S k).erase k).Nonempty := hcard.mpr h1
    refine length_filterMap_of_all_isSome f ?_
    intro B _
    dsimp only [f]
    split_ifs <;> simp

end SwapAndMoveDefinitions

section RemovableAndTightColor

variable {ι κ : Type*} [Fintype ι]

/-- Filter `items` to those items `x` removable from their bin `B(x)` without breaking color
feasibility (`((binOf S x).erase x).HasNonAdjColorPerm inst.color`). -/
noncomputable def swapAndMoveRemovable (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items : List ι) : List ι := by
  classical
  exact items.filter fun x ↦ decide (((binOf S x).erase x).HasNonAdjColorPerm inst.color)

/-- Definitional formula for `swapAndMoveRemovable`. -/
theorem swapAndMoveRemovable_def (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items : List ι) :
    swapAndMoveRemovable inst S items =
      (by classical exact
        items.filter fun x ↦ decide (((binOf S x).erase x).HasNonAdjColorPerm inst.color)) := by
  rw [swapAndMoveRemovable]

/-- Membership characterization of `swapAndMoveRemovable`. -/
theorem mem_swapAndMoveRemovable_iff [d : DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) (x : ι) :
    x ∈ swapAndMoveRemovable inst S items ↔
      x ∈ items ∧ ((binOf S x).erase x).HasNonAdjColorPerm inst.color := by
  rw [swapAndMoveRemovable_def]
  simp only [List.mem_filter, decide_eq_true_eq]
  have hsub : (fun a b : ι ↦ Classical.propDecidable (a = b)) = d := Subsingleton.elim _ _
  refine and_congr_right fun _ ↦ ?_
  rw [← hsub]

/-- `swapAndMoveRemovable` preserves `Pairwise` ordering. -/
theorem swapAndMoveRemovable_pairwise (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    {items : List ι} {R : ι → ι → Prop} (h : items.Pairwise R) :
    (swapAndMoveRemovable inst S items).Pairwise R := by
  rw [swapAndMoveRemovable_def]
  exact h.filter _

/-- `swapAndMoveRemovable` preserves `Nodup`. -/
theorem swapAndMoveRemovable_nodup (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    {items : List ι} (h : items.Nodup) :
    (swapAndMoveRemovable inst S items).Nodup := by
  rw [swapAndMoveRemovable_def]
  exact h.filter _

/-- Removable-item tight-color lemma: if `x` is removable from `B(x)` and `B(x)` has tight color
`some g`, then `inst.color x = g`. -/
theorem removable_color_eq_tightColor [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {x : ι} {g : κ}
    (herase : ((binOf S x).erase x).HasNonAdjColorPerm inst.color)
    (htight : (binOf S x).tightColor inst.color = some g) :
    inst.color x = g :=
  Finset.color_eq_tightColor_of_erase_hasNonAdjColorPerm (mem_binOf S x) herase htight

/-- Color feasibility of inserting `k` (`B(k) ∉ {B(i), B(j)}`) into `B'(i)` for a valid swap
`(i, j)`: `(insert k B'(i)).HasNonAdjColorPerm ↔ B'(i).tightColor ≠ some (inst.color k)`. -/
theorem swapBin_insert_hasNonAdj_iff [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j k : ι} (hswap : IsValidSwapSym inst S i j)
    (hki : binOf S k ≠ binOf S i) (hkj : binOf S k ≠ binOf S j) :
    let B' := insert j ((binOf S i).erase i)
    (insert k B').HasNonAdjColorPerm inst.color ↔
      B'.tightColor inst.color ≠ some (inst.color k) := by
  dsimp only
  rw [isValidSwapSym_iff] at hswap
  have hk_not_mem : k ∉ insert j ((binOf S i).erase i) := by
    rw [Finset.mem_insert]
    rintro (rfl | hm)
    · exact hkj rfl
    · exact not_mem_binOf_of_ne' hki.symm (Finset.mem_of_mem_erase hm)
  exact Finset.hasNonAdjColorPerm_insert_iff hswap.2.2.2.1 hk_not_mem

end RemovableAndTightColor

section SwapAndMovePrevTable

private noncomputable def runPrevAux {κ : Type*} (f : ℕ → Option κ) : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 0]
  | k + 2 => by
    classical
    let rest := runPrevAux f (k + 1)
    exact (if (f (k + 1) ≠ none ∧ f (k + 1) = f k) then rest.headD 0 else k + 1) :: rest

private noncomputable def runPrev {κ : Type*} (f : ℕ → Option κ) (n : ℕ) : List ℕ :=
  (runPrevAux f n).reverse

private lemma runPrevAux_length {κ : Type*} (f : ℕ → Option κ) :
    ∀ n : ℕ, (runPrevAux f n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [runPrevAux, List.length_cons]
    exact congrArg Nat.succ (runPrevAux_length f (k + 1))

private lemma runPrev_length {κ : Type*} (f : ℕ → Option κ) (n : ℕ) :
    (runPrev f n).length = n + 1 := by
  change (runPrevAux f n).reverse.length = n + 1
  rw [List.length_reverse, runPrevAux_length]

private lemma runPrev_prefix {κ : Type*} (f : ℕ → Option κ) :
    ∀ (m n : ℕ) (hmn : m ≤ n),
      (runPrev f n)[m]'(by rw [runPrev_length]; omega) =
        (runPrev f m)[m]'(by rw [runPrev_length]; omega)
  | 0, 0, _ => rfl
  | 1, 1, _ => rfl
  | _ + 2, 0, hmn => by omega
  | _ + 2, 1, hmn => by omega
  | m, n + 1, hmn => by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hrev : ∃ p, runPrev f (n + 1) = runPrev f n ++ [p] := by
        cases n with | zero => exact ⟨0, rfl⟩ | succ _ => exact ⟨_, List.reverse_cons⟩
      rcases hrev with ⟨p, hp⟩
      have hm_lt : m < (runPrev f n).length := by rw [runPrev_length]; omega
      have h1 : (runPrev f (n + 1))[m]'(by rw [runPrev_length]; omega) =
          (runPrev f n)[m]'hm_lt := by simp only [hp]; exact List.getElem_append_left hm_lt
      exact h1.trans (runPrev_prefix f m n (by omega))

private lemma list_headD_eq_reverse_getElem' :
    ∀ (n : ℕ) (l : List ℕ) (hl : l.length = n + 1),
      l.headD 0 = l.reverse[n]'(by rw [List.length_reverse, hl]; exact Nat.lt_succ_self n)
  | _, [], hl => by simp at hl
  | _, _ :: tl, hl => by
    have htl : tl.length = _ := Nat.succ.inj hl
    simp only [List.headD_cons, List.reverse_cons, List.getElem_append_right, List.length_reverse,
      htl, le_refl, Nat.sub_self, List.getElem_singleton]

private lemma runPrev_zero {κ : Type*} (f : ℕ → Option κ) (n : ℕ) :
    (runPrev f n)[0]'(by rw [runPrev_length]; omega) = 0 := runPrev_prefix f 0 n (Nat.zero_le _)

private lemma runPrev_one {κ : Type*} (f : ℕ → Option κ) {n : ℕ} (h1 : 1 ≤ n) :
    (runPrev f n)[1]'(by rw [runPrev_length]; omega) = 0 := runPrev_prefix f 1 n h1

private lemma runPrev_succ {κ : Type*} (f : ℕ → Option κ) {n j : ℕ}
    (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    (runPrev f n)[j]'(by rw [runPrev_length]; omega) =
      (by classical exact
        if (f (j - 1) ≠ none ∧ f (j - 1) = f (j - 2))
        then (runPrev f n)[j - 1]'(by rw [runPrev_length]; omega)
        else j - 1) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have hhead := list_headD_eq_reverse_getElem' (k + 1) _ (runPrevAux_length f (k + 1))
  have hlen : (runPrev f (k + 1)).length = k + 2 := runPrev_length f (k + 1)
  have hstep : (runPrev f (k + 2))[k + 2]'(by rw [runPrev_length]; omega) =
      if (f (k + 1) ≠ none ∧ f (k + 1) = f k)
      then (runPrevAux f (k + 1)).headD 0 else k + 1 := by
    change ((runPrevAux f (k + 2)).reverse)[k + 2]'(by
        rw [List.length_reverse, runPrevAux_length]; omega) = _
    simp only [runPrevAux, List.reverse_cons, List.getElem_append_right,
      show (runPrevAux f (k + 1)).reverse.length = k + 2 from hlen,
      le_refl, Nat.sub_self, List.getElem_singleton]
  have hp1 := (runPrev_prefix f (k + 1) n (by omega)).symm
  rw [runPrev_prefix f (k + 2) n hjn, hstep, hhead]
  change (if (f (k + 1) ≠ none ∧ f (k + 1) = f k)
      then (runPrev f (k + 1))[k + 1]'(by rw [runPrev_length]; omega) else k + 1) = _
  rw [hp1]
  have hk1 : k + 2 - 1 = k + 1 := rfl
  have hk2 : k + 2 - 2 = k := rfl
  simp only [hk1, hk2]

private lemma runPrev_lt {κ : Type*} (f : ℕ → Option κ) (n : ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (runPrev f n)[j]'(by rw [runPrev_length]; omega) < j := by
  induction j with
  | zero => omega
  | succ j' ih =>
    cases j' with
    | zero => rw [runPrev_one f hjn]; omega
    | succ m =>
      rw [runPrev_succ f (by omega) hjn]; split_ifs
      · exact lt_trans (ih (by omega) (by omega)) (Nat.lt_succ_self (m + 1))
      · omega

private lemma runPrev_ne {κ : Type*} (f : ℕ → Option κ) (n : ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) {g : κ} (hf : f (j - 1) = some g) :
    (runPrev f n)[j]'(by rw [runPrev_length]; omega) = 0 ∨
      f ((runPrev f n)[j]'(by rw [runPrev_length]; omega) - 1) ≠ some g := by
  classical
  induction j with
  | zero => omega
  | succ j' ih =>
    cases j' with
    | zero => exact Or.inl (runPrev_one f hjn)
    | succ m =>
      have hf' : f (m + 1) = some g := hf
      have hsucc := runPrev_succ f (n := n) (j := m + 2) (by omega) hjn
      change (runPrev f n)[m + 2]'(by rw [runPrev_length]; omega) =
        if (f (m + 1) ≠ none ∧ f (m + 1) = f m)
        then (runPrev f n)[m + 1]'(by rw [runPrev_length]; omega) else m + 1 at hsucc
      by_cases hcond : f (m + 1) ≠ none ∧ f (m + 1) = f m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hsucc
        rcases ih (by omega) (by omega) (hcond.2.symm.trans hf') with h0 | hne
        · exact Or.inl (hsucc.trans h0)
        · exact Or.inr (by rw [hsucc]; exact hne)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond] at hsucc
        refine Or.inr ?_; rw [hsucc, Nat.add_sub_cancel]
        exact fun hfm ↦ hcond ⟨by rw [hf']; exact Option.some_ne_none g, hf'.trans hfm.symm⟩

private lemma runPrev_skip {κ : Type*} (f : ℕ → Option κ) (n : ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) {g : κ} (hf : f (j - 1) = some g)
    {r : ℕ} (hr1 : (runPrev f n)[j]'(by rw [runPrev_length]; omega) < r) (hr2 : r ≤ j) :
    f (r - 1) = some g := by
  classical
  induction j with
  | zero => omega
  | succ j' ih =>
    cases j' with
    | zero =>
      rw [runPrev_one f hjn] at hr1
      obtain rfl : r = 1 := by omega
      exact hf
    | succ m =>
      have hf' : f (m + 1) = some g := hf
      rcases eq_or_lt_of_le hr2 with rfl | hr_lt
      · exact hf'
      · have hsucc := runPrev_succ f (n := n) (j := m + 2) (by omega) hjn
        change (runPrev f n)[m + 2]'(by rw [runPrev_length]; omega) =
          if (f (m + 1) ≠ none ∧ f (m + 1) = f m)
          then (runPrev f n)[m + 1]'(by rw [runPrev_length]; omega) else m + 1 at hsucc
        have hidx : (runPrev f n)[m + 2]'(by rw [runPrev_length]; omega) =
            (runPrev f n)[m + 1 + 1]'(by rw [runPrev_length]; omega) := rfl
        by_cases hcond : f (m + 1) ≠ none ∧ f (m + 1) = f m
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hsucc
          rw [← hidx, hsucc] at hr1
          exact ih (by omega) (by omega) (hcond.2.symm.trans hf') hr1 (by omega)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond] at hsucc
          rw [← hidx, hsucc] at hr1
          omega

variable {ι κ : Type*} [Fintype ι]

/-- Dynamic-programming jump table `prev` of length `items'.length + 1` keyed on
`(binOf S items'[l - 1]).tightColor inst.color` (with `prev[0] = prev[1] = 0`). -/
noncomputable def swapAndMovePrevTight (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items' : List ι) : List ℕ :=
  runPrev (fun k ↦ (items'[k]?).bind fun x ↦ (binOf S x).tightColor inst.color) items'.length

/-- Length of `swapAndMovePrevTight` equals `items'.length + 1`. -/
@[simp]
theorem swapAndMovePrevTight_length (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items' : List ι) :
    (swapAndMovePrevTight inst S items').length = items'.length + 1 :=
  runPrev_length _ _

/-- Base entry `prev[0] = 0` for `swapAndMovePrevTight`. -/
theorem swapAndMovePrevTight_zero (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items' : List ι) :
    (swapAndMovePrevTight inst S items')[0]'(by simp) = 0 :=
  runPrev_zero _ _

/-- Base entry `prev[1] = 0` for `swapAndMovePrevTight` when `1 ≤ items'.length`. -/
theorem swapAndMovePrevTight_one (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    {items' : List ι} (h1 : 1 ≤ items'.length) :
    (swapAndMovePrevTight inst S items')[1]'(by simp; omega) = 0 :=
  runPrev_one _ h1

/-- Dynamic-programming recurrence for `swapAndMovePrevTight` at `2 ≤ l ≤ items'.length`. -/
theorem swapAndMovePrevTight_succ (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    {items' : List ι} {l : ℕ} (hl2 : 2 ≤ l) (hll : l ≤ items'.length) :
    (swapAndMovePrevTight inst S items')[l]'(by simp; omega) =
      (by classical exact
        let t₁ := (binOf S (items'[l - 1]'(by omega))).tightColor inst.color
        let t₂ := (binOf S (items'[l - 2]'(by omega))).tightColor inst.color
        if (t₁ ≠ none ∧ t₁ = t₂)
        then (swapAndMovePrevTight inst S items')[l - 1]'(by simp; omega)
        else l - 1) := by
  classical
  have h1 : items'[l - 1]? = some (items'[l - 1]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have h2 : items'[l - 2]? = some (items'[l - 2]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  simpa only [swapAndMovePrevTight, h1, h2, Option.bind_some] using runPrev_succ
    (fun k ↦ (items'[k]?).bind fun x ↦ (binOf S x).tightColor inst.color) hl2 hll

/-- Strict descent `prev[l] < l` for every `1 ≤ l ≤ items'.length`. -/
theorem swapAndMovePrevTight_lt (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items' : List ι) {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length) :
    (swapAndMovePrevTight inst S items')[l]'(by simp; omega) < l :=
  runPrev_lt _ _ hl1 hll

/-- Tight-color separation for `swapAndMovePrevTight`. -/
theorem swapAndMovePrevTight_tight_ne (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items' : List ι) {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length) {g : κ}
    (htight : (binOf S (items'[l - 1]'(by omega))).tightColor inst.color = some g) :
    (swapAndMovePrevTight inst S items')[l]'(by simp; omega) = 0 ∨
      (binOf S (items'[(swapAndMovePrevTight inst S items')[l]'(by simp; omega) - 1]'(by
        have := swapAndMovePrevTight_lt inst S items' hl1 hll; omega))).tightColor inst.color ≠
        some g := by
  by_cases hp0 : (swapAndMovePrevTight inst S items')[l]'(by simp; omega) = 0
  · exact Or.inl hp0
  · refine Or.inr ?_
    have hget : items'[l - 1]? = some (items'[l - 1]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    rcases runPrev_ne (fun k ↦ (items'[k]?).bind fun x ↦ (binOf S x).tightColor inst.color)
        items'.length hl1 hll (by simpa [hget] using htight) with h0 | hbad
    · exact absurd h0 hp0
    · have hlt := swapAndMovePrevTight_lt inst S items' hl1 hll
      let p := (swapAndMovePrevTight inst S items')[l]'(by simp; omega)
      have hpget : items'[p - 1]? = some (items'[p - 1]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      exact fun heq ↦ hbad (by
        change items'[p - 1]?.bind (fun x ↦ (binOf S x).tightColor inst.color) = some g
        rw [hpget, Option.bind_some]; exact heq)

/-- Intermediate tight-color invariance for `swapAndMovePrevTight`. -/
theorem swapAndMovePrevTight_skip_tight (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items' : List ι) {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length) {g : κ}
    (htight : (binOf S (items'[l - 1]'(by omega))).tightColor inst.color = some g)
    {m : ℕ} (hm1 : (swapAndMovePrevTight inst S items')[l]'(by simp; omega) < m)
    (hm2 : m ≤ l) :
    (binOf S (items'[m - 1]'(by omega))).tightColor inst.color = some g := by
  have hget : items'[l - 1]? = some (items'[l - 1]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have hmget : items'[m - 1]? = some (items'[m - 1]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  simpa [hmget] using runPrev_skip
    (fun k ↦ (items'[k]?).bind fun x ↦ (binOf S x).tightColor inst.color)
    items'.length hl1 hll (by simpa [hget] using htight) hm1 hm2

/-- Repaired dynamic-programming jump table `prev` of length `items'.length + 1` keyed directly
on item color `inst.color (items'[l - 1])` (with `prev[0] = prev[1] = 0`). -/
noncomputable def swapAndMovePrevByColor (inst : CBPPInstance ι κ) (items' : List ι) : List ℕ :=
  runPrev (fun k ↦ (items'[k]?).map inst.color) items'.length

/-- Length of `swapAndMovePrevByColor` equals `items'.length + 1`. -/
@[simp]
theorem swapAndMovePrevByColor_length (inst : CBPPInstance ι κ) (items' : List ι) :
    (swapAndMovePrevByColor inst items').length = items'.length + 1 :=
  runPrev_length _ _

/-- Base entry `prev[0] = 0` for `swapAndMovePrevByColor`. -/
theorem swapAndMovePrevByColor_zero (inst : CBPPInstance ι κ) (items' : List ι) :
    (swapAndMovePrevByColor inst items')[0]'(by simp) = 0 :=
  runPrev_zero _ _

/-- Base entry `prev[1] = 0` for `swapAndMovePrevByColor` when `1 ≤ items'.length`. -/
theorem swapAndMovePrevByColor_one (inst : CBPPInstance ι κ) {items' : List ι}
    (h1 : 1 ≤ items'.length) :
    (swapAndMovePrevByColor inst items')[1]'(by simp; omega) = 0 :=
  runPrev_one _ h1

/-- Dynamic-programming recurrence for `swapAndMovePrevByColor` at `2 ≤ l ≤ items'.length`. -/
theorem swapAndMovePrevByColor_succ (inst : CBPPInstance ι κ) {items' : List ι} {l : ℕ}
    (hl2 : 2 ≤ l) (hll : l ≤ items'.length) :
    (swapAndMovePrevByColor inst items')[l]'(by simp; omega) =
      (by
        classical
        exact if inst.color (items'[l - 1]'(by omega)) = inst.color (items'[l - 2]'(by omega))
          then (swapAndMovePrevByColor inst items')[l - 1]'(by simp; omega)
          else l - 1) := by
  classical
  have h1 : items'[l - 1]? = some (items'[l - 1]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have h2 : items'[l - 2]? = some (items'[l - 2]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have hsucc := runPrev_succ (fun k ↦ (items'[k]?).map inst.color) hl2 hll
  change (swapAndMovePrevByColor inst items')[l]'(by simp; omega) =
    if ((items'[l - 1]?).map inst.color ≠ none ∧
        (items'[l - 1]?).map inst.color = (items'[l - 2]?).map inst.color)
    then (swapAndMovePrevByColor inst items')[l - 1]'(by simp; omega) else l - 1 at hsucc
  simpa only [h1, h2, Option.map_some, ne_eq, Option.some_ne_none, not_false_eq_true,
    Option.some.injEq, true_and] using hsucc

/-- Strict descent `prev[l] < l` for every `1 ≤ l ≤ items'.length`. -/
theorem swapAndMovePrevByColor_lt (inst : CBPPInstance ι κ) (items' : List ι) {l : ℕ}
    (hl1 : 1 ≤ l) (hll : l ≤ items'.length) :
    (swapAndMovePrevByColor inst items')[l]'(by simp; omega) < l :=
  runPrev_lt _ _ hl1 hll

/-- Color separation for `swapAndMovePrevByColor`: for `1 ≤ l ≤ items'.length`, either
`prev[l] = 0` or `inst.color (items'[prev[l] - 1]) ≠ inst.color (items'[l - 1])`. -/
theorem swapAndMovePrevByColor_color_ne (inst : CBPPInstance ι κ) (items' : List ι)
    {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length) :
    (swapAndMovePrevByColor inst items')[l]'(by simp; omega) = 0 ∨
      inst.color (items'[(swapAndMovePrevByColor inst items')[l]'(by simp; omega) - 1]'(by
        have := swapAndMovePrevByColor_lt inst items' hl1 hll; omega)) ≠
        inst.color (items'[l - 1]'(by omega)) := by
  by_cases hp0 : (swapAndMovePrevByColor inst items')[l]'(by simp; omega) = 0
  · exact Or.inl hp0
  · refine Or.inr ?_
    have hget : items'[l - 1]? = some (items'[l - 1]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    rcases runPrev_ne (fun k ↦ (items'[k]?).map inst.color) items'.length hl1 hll
        (g := inst.color (items'[l - 1]'(by omega))) (by simp [hget]) with h0 | hbad
    · exact absurd h0 hp0
    · have hlt := swapAndMovePrevByColor_lt inst items' hl1 hll
      let p := (swapAndMovePrevByColor inst items')[l]'(by simp; omega)
      have hpget : items'[p - 1]? = some (items'[p - 1]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      exact fun heq ↦ hbad (by
        change (items'[p - 1]?).map inst.color = some (inst.color (items'[l - 1]'(by omega)))
        rw [hpget, Option.map_some, heq])

/-- Intermediate color invariance for `swapAndMovePrevByColor`: for `1 ≤ l ≤ items'.length` and
`prev[l] < m ≤ l`, `inst.color (items'[m - 1]) = inst.color (items'[l - 1])`. -/
theorem swapAndMovePrevByColor_skip_color (inst : CBPPInstance ι κ) (items' : List ι)
    {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length)
    {m : ℕ} (hm1 : (swapAndMovePrevByColor inst items')[l]'(by simp; omega) < m) (hm2 : m ≤ l) :
    inst.color (items'[m - 1]'(by omega)) = inst.color (items'[l - 1]'(by omega)) := by
  have hget : items'[l - 1]? = some (items'[l - 1]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have hmget : items'[m - 1]? = some (items'[m - 1]'(by omega)) :=
    List.getElem?_eq_getElem (by omega)
  have hskip := runPrev_skip (fun k ↦ (items'[k]?).map inst.color) items'.length hl1 hll
    (g := inst.color (items'[l - 1]'(by omega))) (by simp [hget]) hm1 hm2
  rw [hmget, Option.map_some] at hskip
  exact Option.some.inj hskip

end SwapAndMovePrevTable

section SwapAndMoveStartIndex

variable {ι κ : Type*} [Fintype ι]

private noncomputable def swapAndMoveStartIdxAux (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items' : List ι) (i j : ι) : ℕ → ℕ
  | 0 => 0
  | n + 1 => by
    classical
    exact match items'[n]? with
      | some x =>
        if 0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j - inst.weight x then
          n + 1
        else swapAndMoveStartIdxAux inst S items' i j n
      | none => swapAndMoveStartIdxAux inst S items' i j n

/-- Greatest 1-based index `l ≤ items'.length` (`0` if none) such that adding `items'[l - 1]` to
`B'(i)` satisfies `0 ≤ resCap(B(i)) + w_i - w_j - w_{items'[l - 1]}`. -/
noncomputable def swapAndMoveStartIdx (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items' : List ι) (i j : ι) : ℕ :=
  swapAndMoveStartIdxAux inst S items' i j items'.length

private lemma swapAndMoveStartIdxAux_le (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items' : List ι) (i j : ι) :
    ∀ n : ℕ, swapAndMoveStartIdxAux inst S items' i j n ≤ n
  | 0 => le_rfl
  | n + 1 => by
    classical rw [swapAndMoveStartIdxAux]
    cases items'[n]? with
    | none => exact Nat.le_succ_of_le (swapAndMoveStartIdxAux_le _ _ _ _ _ n)
    | some _ =>
      dsimp only
      split_ifs
      · exact le_rfl
      · exact Nat.le_succ_of_le (swapAndMoveStartIdxAux_le _ _ _ _ _ n)

/-- Upper bound `swapAndMoveStartIdx inst S items' i j ≤ items'.length`. -/
theorem swapAndMoveStartIdx_le_length (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items' : List ι) (i j : ι) :
    swapAndMoveStartIdx inst S items' i j ≤ items'.length :=
  swapAndMoveStartIdxAux_le inst S items' i j items'.length

private lemma swapAndMoveStartIdxAux_spec (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items' : List ι) (i j : ι) :
    ∀ (n : ℕ) (hn : n ≤ items'.length),
      (∀ hl1 : 1 ≤ swapAndMoveStartIdxAux inst S items' i j n,
        0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
          inst.weight (items'[swapAndMoveStartIdxAux inst S items' i j n - 1]'(by
            have := swapAndMoveStartIdxAux_le inst S items' i j n; omega))) ∧
      (∀ (r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ n),
        0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
          inst.weight (items'[r - 1]'(by omega)) →
        r ≤ swapAndMoveStartIdxAux inst S items' i j n) := by
  intro n hn; induction n with
  | zero => exact ⟨fun h ↦ by simp [swapAndMoveStartIdxAux] at h, fun _ hr1 hrn _ ↦ by omega⟩
  | succ n ih =>
    classical obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hsucc : swapAndMoveStartIdxAux inst S items' i j (n + 1) =
        if 0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
            inst.weight (items'[n]'(by omega)) then n + 1
        else swapAndMoveStartIdxAux inst S items' i j n := by
      rw [swapAndMoveStartIdxAux, List.getElem?_eq_getElem (by omega)]
    by_cases hcap : 0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
        inst.weight (items'[n]'(by omega))
    · have hval : swapAndMoveStartIdxAux inst S items' i j (n + 1) = n + 1 :=
        hsucc.trans (ite_eq_left_iff.mpr fun h ↦ absurd hcap h)
      refine ⟨fun _ ↦ ?_, fun _ _ hrn _ ↦ by rw [hval]; exact hrn⟩
      have hidx : items'[swapAndMoveStartIdxAux inst S items' i j (n + 1) - 1]'(by omega) =
          items'[n]'(by omega) := by congr 1; rw [hval]; exact Nat.add_sub_cancel n 1
      rw [hidx]; exact hcap
    · have hval : swapAndMoveStartIdxAux inst S items' i j (n + 1) =
          swapAndMoveStartIdxAux inst S items' i j n :=
        hsucc.trans (ite_eq_right_iff.mpr fun h ↦ absurd h hcap)
      refine ⟨fun hl1 ↦ ?_, fun r hr1 hrn hrcap ↦ ?_⟩
      · have ih1' := ih1 (by rw [← hval]; exact hl1)
        have hle_succ : swapAndMoveStartIdxAux inst S items' i j (n + 1) ≤ items'.length :=
          le_trans (swapAndMoveStartIdxAux_le inst S items' i j (n + 1)) hn
        have hidx : items'[swapAndMoveStartIdxAux inst S items' i j (n + 1) - 1]'(by
              have := swapAndMoveStartIdxAux_le inst S items' i j (n + 1); omega) =
            items'[swapAndMoveStartIdxAux inst S items' i j n - 1]'(by
              have := swapAndMoveStartIdxAux_le inst S items' i j n; omega) := by
          congr 1; rw [hval]
        rw [hidx]; exact ih1'
      · rw [hval]; rcases Nat.le_succ_iff.mp hrn with hrn' | rfl
        · exact ih2 r hr1 hrn' hrcap
        · exact absurd hrcap hcap

/-- Exact specification of `swapAndMoveStartIdx` for weight-sorted `items'`. -/
theorem swapAndMoveStartIdx_spec (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    {items' : List ι} (hsorted : items'.Pairwise fun a b ↦ inst.weight a ≤ inst.weight b)
    (i j : ι) :
    let l := swapAndMoveStartIdx inst S items' i j
    l ≤ items'.length ∧
      (∀ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ items'.length),
        (0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
          inst.weight (items'[r - 1]'(by omega)) ↔ r ≤ l)) ∧
      (l = 0 ↔ ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ items'.length),
        inst.resCap (binOf S i) + inst.weight i - inst.weight j -
          inst.weight (items'[r - 1]'(by omega)) < 0) := by
  dsimp only
  obtain ⟨hcap, hmax⟩ := swapAndMoveStartIdxAux_spec inst S items' i j items'.length le_rfl
  have hlen := swapAndMoveStartIdx_le_length inst S items' i j
  have hiff : ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ items'.length),
      (0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
        inst.weight (items'[r - 1]'(by omega)) ↔
          r ≤ swapAndMoveStartIdx inst S items' i j) := by
    intro r hr1 hr2; refine ⟨hmax r hr1 hr2, fun hrl ↦ ?_⟩
    have hl1 : 1 ≤ swapAndMoveStartIdx inst S items' i j := by omega
    have hcap' : 0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
        inst.weight (items'[swapAndMoveStartIdx inst S items' i j - 1]'(by omega)) :=
      hcap hl1
    have hle_wt : inst.weight (items'[r - 1]'(by omega)) ≤
        inst.weight (items'[swapAndMoveStartIdx inst S items' i j - 1]'(by omega)) := by
      rcases eq_or_lt_of_le (show r - 1 ≤ swapAndMoveStartIdx inst S items' i j - 1 by omega)
          with heq | hlt_idx
      · have hitem : items'[r - 1]'(by omega) =
            items'[swapAndMoveStartIdx inst S items' i j - 1]'(by omega) := by congr 1
        rw [hitem]
      · exact (List.pairwise_iff_getElem.mp hsorted) (r - 1)
          (swapAndMoveStartIdx inst S items' i j - 1) (by omega) (by omega) hlt_idx
    linarith
  refine ⟨hlen, hiff, ⟨fun h0 r hr1 hr2 ↦ ?_, fun hneg ↦ ?_⟩⟩
  · exact lt_of_not_ge fun hc ↦ by have := (hiff r hr1 hr2).mp hc; omega
  · by_contra hne; have hl1 : 1 ≤ swapAndMoveStartIdx inst S items' i j := by omega
    exact absurd (hcap hl1) (not_le_of_gt (hneg _ hl1 hlen))

end SwapAndMoveStartIndex

end Papers.arxiv_2310_04471

