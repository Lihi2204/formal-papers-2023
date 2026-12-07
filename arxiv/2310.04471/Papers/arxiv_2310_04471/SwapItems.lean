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

public import Papers.arxiv_2310_04471.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Swap-Items Neighborhood, Lemma 2, and Tie-Breaking Erratum

Formalization of Section 6.2.2 of da Silva, Borges, and Schouery,
*Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem* (`arXiv:2310.04471v2`):

1. **Valid swap moves and execution**: `IsValidSwap` (ordered `w_i ≤ w_j`), symmetric
   `IsValidSwapSym`, and `applySwap` constructing the post-swap `CBPPPacking` while preserving
   bin count and proving exact residual-capacity formulas (`applySwap_resCap_i`,
   `applySwap_resCap_j`).
2. **Objective improvement and Lemma 2 dominance**: exact improvement criterion
   `applySwap_objH_lt_iff` and the three-case dominance theorem comparing improving swaps
   `m = (i, j)` and `o = (i, k)` under both distinct and identical target bins.
3. **Algorithms 4 and 5**: Fleszar–Hindi's `swapItemOld` (with completeness over all valid swaps)
   and Algorithm 5 (`swapItemRun`), together with `lemma_swap_correct` (Lemma 2) under
   non-decreasing weight with ties broken by non-decreasing residual capacity.
4. **Tie-breaking counterexample**: explicit 5-item witness
   `swapItem_nonincreasing_tiebreak_counterexample` refuting the literal non-increasing
   residual-capacity tie-break printed in the input line of Algorithm 5.

## Main declarations

- `Papers.arxiv_2310_04471.IsValidSwap`, `Papers.arxiv_2310_04471.IsValidSwapSym`
- `Papers.arxiv_2310_04471.applySwap`, `Papers.arxiv_2310_04471.applySwap_objH_lt_iff`
- `Papers.arxiv_2310_04471.swap_dominance_of_weight_lt`,
  `Papers.arxiv_2310_04471.swap_dominance_of_resCap_lt`,
  `Papers.arxiv_2310_04471.swap_objH_eq_of_weight_resCap_eq`
- `Papers.arxiv_2310_04471.swapItemOld`, `Papers.arxiv_2310_04471.swapItemOld_complete`
- `Papers.arxiv_2310_04471.swapItemRun`, `Papers.arxiv_2310_04471.lemma_swap_correct`
- `Papers.arxiv_2310_04471.swapItem_nonincreasing_tiebreak_counterexample`

## Source correspondence

- `sn-article.tex:315-340` (Section 6.2.2, `alg:SwapItemOld`): `IsValidSwap`, `applySwap`,
  `swapItemOld`, `swapItemOld_complete`.
- `sn-article.tex:343-397` (Section 6.2.2, `alg:SwapItem`, `lemma::swap`): `swapItemRun`,
  `applySwap_objH_lt_iff`, dominance lemmas, `lemma_swap_correct`, and
  `swapItem_nonincreasing_tiebreak_counterexample`.

## Formalization Notes

In `sn-article.tex:350` (`alg:SwapItem`, Input line), ties among equal-weight items are specified
by residual capacity in non-increasing order, contradicting the prose (`sn-article.tex:343`) and
the proof of Lemma 2 (`sn-article.tex:390-392`), which require non-decreasing residual capacity.
`swapItem_nonincreasing_tiebreak_counterexample` demonstrates that the non-increasing tie-break
misses the strictly optimal swap, while `lemma_swap_correct` proves optimality under the
non-decreasing tie-break.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section SwapDefinitions

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric validity predicate for swapping items `i` and `j` between their bins in `S`,
without assuming `w_i ≤ w_j`. -/
def IsValidSwapSym (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι) : Prop :=
  binOf S i ≠ binOf S j ∧
  0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j ∧
  0 ≤ inst.resCap (binOf S j) + inst.weight j - inst.weight i ∧
  (insert j ((binOf S i).erase i)).HasNonAdjColorPerm inst.color ∧
  (insert i ((binOf S j).erase j)).HasNonAdjColorPerm inst.color

/-- Unfolding characterization of `IsValidSwapSym`. -/
theorem isValidSwapSym_iff (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι) :
    IsValidSwapSym inst S i j ↔
      binOf S i ≠ binOf S j ∧
      0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j ∧
      0 ≤ inst.resCap (binOf S j) + inst.weight j - inst.weight i ∧
      (insert j ((binOf S i).erase i)).HasNonAdjColorPerm inst.color ∧
      (insert i ((binOf S j).erase j)).HasNonAdjColorPerm inst.color :=
  Iff.rfl

/-- `IsValidSwapSym` is symmetric in `i` and `j`. -/
theorem IsValidSwapSym.symm {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (h : IsValidSwapSym inst S i j) : IsValidSwapSym inst S j i :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

/-- Directed validity predicate for swapping items `i` and `j` with `w_i ≤ w_j`
(Section 6.2.2). -/
def IsValidSwap (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι) : Prop :=
  binOf S i ≠ binOf S j ∧
  inst.weight i ≤ inst.weight j ∧
  0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j ∧
  (insert j ((binOf S i).erase i)).HasNonAdjColorPerm inst.color ∧
  (insert i ((binOf S j).erase j)).HasNonAdjColorPerm inst.color

/-- Unfolding characterization of `IsValidSwap`. -/
theorem isValidSwap_iff (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι) :
    IsValidSwap inst S i j ↔
      binOf S i ≠ binOf S j ∧
      inst.weight i ≤ inst.weight j ∧
      0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j ∧
      (insert j ((binOf S i).erase i)).HasNonAdjColorPerm inst.color ∧
      (insert i ((binOf S j).erase j)).HasNonAdjColorPerm inst.color :=
  Iff.rfl

/-- Every directed valid swap is a symmetric valid swap. -/
theorem IsValidSwap.toSym {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (h : IsValidSwap inst S i j) : IsValidSwapSym inst S i j := by
  have hrj : 0 ≤ inst.resCap (binOf S j) :=
    inst.resCap_nonneg_of_isPattern (S.valid _ (binOf_mem_bins S j))
  exact ⟨h.1, h.2.2.1, by linarith [h.2.1], h.2.2.2.1, h.2.2.2.2⟩

/-- Every symmetric valid swap is valid in at least one weight-ordered direction. -/
theorem IsValidSwapSym.toOrdered {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (h : IsValidSwapSym inst S i j) :
    IsValidSwap inst S i j ∨ IsValidSwap inst S j i := by
  rcases le_total (inst.weight i) (inst.weight j) with hle | hle
  · exact Or.inl ⟨h.1, hle, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · exact Or.inr ⟨h.1.symm, hle, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

omit [DecidableEq ι] in
private lemma not_mem_binOf_of_ne {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (hne : binOf S i ≠ binOf S j) : j ∉ binOf S i := by
  intro hj
  exact hne ((binOf_eq_binOf_iff S j i).mpr hj).symm

omit [DecidableEq ι] in
private lemma ne_of_binOf_ne {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (hne : binOf S i ≠ binOf S j) : i ≠ j := by
  intro heq
  subst heq
  exact hne rfl

private lemma sum_swapBin {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (hne : binOf S i ≠ binOf S j) :
    (∑ x ∈ insert j ((binOf S i).erase i), inst.weight x) =
      (∑ x ∈ binOf S i, inst.weight x) - inst.weight i + inst.weight j := by
  have hjnot : j ∉ (binOf S i).erase i := fun h ↦
    not_mem_binOf_of_ne hne (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hjnot,
    Finset.sum_erase_eq_sub (mem_binOf S i)]
  ring

/-- Exact residual capacity of the bin `B(i)^m = insert j ((binOf S i).erase i)`. -/
theorem resCap_swapBin_i {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (hne : binOf S i ≠ binOf S j) :
    inst.resCap (insert j ((binOf S i).erase i)) =
      inst.resCap (binOf S i) + inst.weight i - inst.weight j := by
  rw [CBPPInstance.resCap_apply, CBPPInstance.resCap_apply, sum_swapBin hne]
  ring

/-- Exact residual capacity of the bin `B(j)^m = insert i ((binOf S j).erase j)`. -/
theorem resCap_swapBin_j {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (hne : binOf S i ≠ binOf S j) :
    inst.resCap (insert i ((binOf S j).erase j)) =
      inst.resCap (binOf S j) + inst.weight j - inst.weight i :=
  resCap_swapBin_i hne.symm

private lemma isPattern_swapBin_i {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (h : IsValidSwapSym inst S i j) :
    inst.IsPattern (insert j ((binOf S i).erase i)) := by
  rw [CBPPInstance.isPattern_iff]
  refine ⟨?_, h.2.2.2.1⟩
  have hres := resCap_swapBin_i h.1
  rw [CBPPInstance.resCap_apply] at hres
  linarith [h.2.1]

/-- Execute a symmetric valid swap `(i, j)` on packing `S`, replacing `B(i)` and `B(j)` with
their swapped counterparts. -/
noncomputable def applySwapSym (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι)
    (h : IsValidSwapSym inst S i j) : CBPPPacking inst :=
  let Bi' := insert j ((binOf S i).erase i)
  let Bj' := insert i ((binOf S j).erase j)
  let f : Finset ι → Finset ι := fun B ↦
    if B = binOf S i then Bi' else if B = binOf S j then Bj' else B
  { bins := S.bins.map f
    nonempty := by
      intro B hB
      rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      dsimp only [f]
      split_ifs
      · exact ⟨j, Finset.mem_insert_self _ _⟩
      · exact ⟨i, Finset.mem_insert_self _ _⟩
      · exact S.nonempty B₀ hB₀
    pairwiseDisjoint := by
      rw [List.pairwise_map]
      refine S.pairwiseDisjoint.imp_of_mem ?_
      intro B₁ B₂ hB₁ hB₂ hdisj
      have hne12 : B₁ ≠ B₂ := by
        intro heq
        subst heq
        obtain ⟨x, hx⟩ := S.nonempty B₁ hB₁
        exact Finset.disjoint_left.mp hdisj hx hx
      have hsub : ∀ B ∈ S.bins, ∀ x ∈ f B,
          (B = binOf S i ∧ x = j) ∨ (B = binOf S j ∧ x = i) ∨
          (x ∈ B ∧ x ≠ i ∧ x ≠ j) := by
        intro B _ x hx
        dsimp only [f] at hx
        split_ifs at hx with hi hj
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inl ⟨hi, rfl⟩
          · refine Or.inr (Or.inr ⟨hi ▸ Finset.mem_of_mem_erase hx',
              Finset.ne_of_mem_erase hx', ?_⟩)
            intro hxj
            subst hxj
            exact not_mem_binOf_of_ne h.1 (Finset.mem_of_mem_erase hx')
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inr (Or.inl ⟨hj, rfl⟩)
          · refine Or.inr (Or.inr ⟨hj ▸ Finset.mem_of_mem_erase hx', ?_,
              Finset.ne_of_mem_erase hx'⟩)
            intro hxi
            subst hxi
            exact not_mem_binOf_of_ne h.1.symm (Finset.mem_of_mem_erase hx')
        · refine Or.inr (Or.inr ⟨hx, ?_, ?_⟩)
          · intro hxi
            subst hxi
            exact hi (eq_binOf_of_mem ‹B ∈ S.bins› hx)
          · intro hxj
            subst hxj
            exact hj (eq_binOf_of_mem ‹B ∈ S.bins› hx)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases hsub B₁ hB₁ x hx₁ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨hx1B, hxi, hxj⟩ <;>
      rcases hsub B₂ hB₂ _ hx₂ with ⟨h2, heq⟩ | ⟨h2, heq⟩ | ⟨hx2B, hxi2, hxj2⟩
      · exact hne12 (h1.trans h2.symm)
      · exact ne_of_binOf_ne h.1 heq.symm
      · exact hxj2 rfl
      · exact ne_of_binOf_ne h.1 heq
      · exact hne12 (h1.trans h2.symm)
      · exact hxi2 rfl
      · exact hxj heq
      · exact hxi heq
      · exact Finset.disjoint_left.mp hdisj hx1B hx2B
    cover := by
      intro x
      by_cases hxi : x = i
      · subst hxi
        refine ⟨Bj', List.mem_map.mpr ⟨binOf S j, binOf_mem_bins S j, ?_⟩,
          Finset.mem_insert_self _ _⟩
        dsimp only [f]
        rw [ite_eq_right h.1.symm, ite_eq_left rfl]
      · by_cases hxj : x = j
        · subst hxj
          refine ⟨Bi', List.mem_map.mpr ⟨binOf S i, binOf_mem_bins S i, ?_⟩,
            Finset.mem_insert_self _ _⟩
          dsimp only [f]
          rw [ite_eq_left rfl]
        · refine ⟨f (binOf S x), List.mem_map.mpr ⟨binOf S x, binOf_mem_bins S x, rfl⟩, ?_⟩
          dsimp only [f]
          split_ifs with h1 h2
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi, h1 ▸ mem_binOf S x⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, h2 ▸ mem_binOf S x⟩)
          · exact mem_binOf S x
    valid := by
      intro B hB
      rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      dsimp only [f]
      split_ifs
      · exact isPattern_swapBin_i h
      · exact isPattern_swapBin_i h.symm
      · exact S.valid B₀ hB₀ }

/-- Execute a directed valid swap `(i, j)` (`w_i ≤ w_j`) on packing `S`. -/
noncomputable def applySwap (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι)
    (h : IsValidSwap inst S i j) : CBPPPacking inst :=
  applySwapSym inst S i j h.toSym

/-- Definitional formula for the bin list of `applySwap`. -/
theorem applySwap_bins_def (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι)
    (h : IsValidSwap inst S i j) :
    (applySwap inst S i j h).bins =
      S.bins.map fun B ↦
        if B = binOf S i then insert j ((binOf S i).erase i)
        else if B = binOf S j then insert i ((binOf S j).erase j)
        else B := by
  rw [applySwap, applySwapSym]

/-- Swapping two items preserves the number of bins. -/
@[simp]
theorem applySwap_bins_length (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι)
    (h : IsValidSwap inst S i j) :
    (applySwap inst S i j h).bins.length = S.bins.length :=
  List.length_map _

/-- Swapping `i` and `j` places `j` into `insert j ((binOf S i).erase i)`. -/
theorem applySwap_binOf_j (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι)
    (h : IsValidSwap inst S i j) :
    binOf (applySwap inst S i j h) j = insert j ((binOf S i).erase i) := by
  symm
  refine eq_binOf_of_mem ?_ (Finset.mem_insert_self _ _)
  rw [applySwap_bins_def]
  exact List.mem_map.mpr ⟨binOf S i, binOf_mem_bins S i, by simp⟩

/-- Swapping `i` and `j` places `i` into `insert i ((binOf S j).erase j)`. -/
theorem applySwap_binOf_i (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι)
    (h : IsValidSwap inst S i j) :
    binOf (applySwap inst S i j h) i = insert i ((binOf S j).erase j) := by
  symm
  refine eq_binOf_of_mem ?_ (Finset.mem_insert_self _ _)
  rw [applySwap_bins_def]
  exact List.mem_map.mpr ⟨binOf S j, binOf_mem_bins S j, by simp [h.1.symm]⟩

/-- Residual capacity of `B(i)^m` after applying swap `m = (i, j)`. -/
theorem applySwap_resCap_i (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι)
    (h : IsValidSwap inst S i j) :
    inst.resCap (binOf (applySwap inst S i j h) j) =
      inst.resCap (binOf S i) + inst.weight i - inst.weight j := by
  rw [applySwap_binOf_j, resCap_swapBin_i h.1]

/-- Residual capacity of `B(j)^m` after applying swap `m = (i, j)`. -/
theorem applySwap_resCap_j (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι)
    (h : IsValidSwap inst S i j) :
    inst.resCap (binOf (applySwap inst S i j h) i) =
      inst.resCap (binOf S j) + inst.weight j - inst.weight i := by
  rw [applySwap_binOf_i, resCap_swapBin_j h.1]

end SwapDefinitions

section SwapObjectiveAndDominance

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private lemma perm_two_erase {α : Type*} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    L.Perm ([a, b] ++ (L.erase a).erase b) ∧
      a ∉ (L.erase a).erase b ∧ b ∉ (L.erase a).erase b := by
  have hb' : b ∈ L.erase a := (List.mem_erase_of_ne hab.symm).mpr hb
  have h1 : L.Perm (a :: L.erase a) := List.perm_cons_erase ha
  have h2 : (L.erase a).Perm (b :: (L.erase a).erase b) := List.perm_cons_erase hb'
  have hnd1 : (L.erase a).Nodup := hnd.erase a
  refine ⟨h1.trans (h2.cons a), ?_, hnd1.not_mem_erase⟩
  intro hmem
  exact hnd.not_mem_erase (List.mem_of_mem_erase hmem)

private lemma perm_three_erase {α : Type*} [DecidableEq α] {L : List α}
    (hnd : L.Nodup) {a b c : α} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    L.Perm ([a, b, c] ++ ((L.erase a).erase b).erase c) ∧
      a ∉ ((L.erase a).erase b).erase c ∧
      b ∉ ((L.erase a).erase b).erase c ∧
      c ∉ ((L.erase a).erase b).erase c := by
  obtain ⟨hp2, ha2, hb2⟩ := perm_two_erase hnd ha hb hab
  have hc' : c ∈ (L.erase a).erase b :=
    (List.mem_erase_of_ne hbc.symm).mpr ((List.mem_erase_of_ne hac.symm).mpr hc)
  have h3 : ((L.erase a).erase b).Perm (c :: ((L.erase a).erase b).erase c) :=
    List.perm_cons_erase hc'
  have hnd2 : ((L.erase a).erase b).Nodup := (hnd.erase a).erase b
  refine ⟨hp2.trans (List.Perm.append_left [a, b] h3), ?_, ?_, hnd2.not_mem_erase⟩
  · intro h; exact ha2 (List.mem_of_mem_erase h)
  · intro h; exact hb2 (List.mem_of_mem_erase h)

private lemma applySwapSym_res_perm_two {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (h : IsValidSwapSym inst S i j) :
    let C := ((S.bins.erase (binOf S i)).erase (binOf S j)).map inst.resCap
    (S.bins.map inst.resCap).Perm ([inst.resCap (binOf S i), inst.resCap (binOf S j)] ++ C) ∧
    ((applySwapSym inst S i j h).bins.map inst.resCap).Perm
      ([inst.resCap (binOf S i) + inst.weight i - inst.weight j,
        inst.resCap (binOf S j) + inst.weight j - inst.weight i] ++ C) := by
  dsimp only
  obtain ⟨hperm, hni, hnj⟩ := perm_two_erase S.nodup (binOf_mem_bins S i) (binOf_mem_bins S j) h.1
  constructor
  · simpa [List.map_append] using hperm.map inst.resCap
  · let f : Finset ι → Finset ι := fun B ↦
      if B = binOf S i then insert j ((binOf S i).erase i)
      else if B = binOf S j then insert i ((binOf S j).erase j)
      else B
    have hmap : ((applySwapSym inst S i j h).bins).Perm
        ([insert j ((binOf S i).erase i), insert i ((binOf S j).erase j)] ++
          ((S.bins.erase (binOf S i)).erase (binOf S j)).map f) := by
      have hpm := hperm.map f
      simpa [applySwapSym, f, h.1.symm] using hpm
    have hfix : ((S.bins.erase (binOf S i)).erase (binOf S j)).map f =
        (S.bins.erase (binOf S i)).erase (binOf S j) := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro B hB
      have hBi : B ≠ binOf S i := fun heq ↦ hni (heq ▸ hB)
      have hBj : B ≠ binOf S j := fun heq ↦ hnj (heq ▸ hB)
      simp [f, hBi, hBj]
    rw [hfix] at hmap
    have hres := hmap.map inst.resCap
    rw [List.map_append, List.map_cons, List.map_cons,
      resCap_swapBin_i h.1, resCap_swapBin_j h.1] at hres
    exact hres

private lemma applySwap_res_perm_two {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (h : IsValidSwap inst S i j) :
    let C := ((S.bins.erase (binOf S i)).erase (binOf S j)).map inst.resCap
    (S.bins.map inst.resCap).Perm ([inst.resCap (binOf S i), inst.resCap (binOf S j)] ++ C) ∧
    ((applySwap inst S i j h).bins.map inst.resCap).Perm
      ([inst.resCap (binOf S i) + inst.weight i - inst.weight j,
        inst.resCap (binOf S j) + inst.weight j - inst.weight i] ++ C) := by
  rw [applySwap]
  exact applySwapSym_res_perm_two h.toSym

/-- Swapping two items of equal weight leaves the objective `objH` unchanged. -/
theorem applySwap_objH_eq_of_weight_eq {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i j : ι} (h : IsValidSwap inst S i j) (hw : inst.weight i = inst.weight j) :
    objH inst (applySwap inst S i j h) = objH inst S := by
  obtain ⟨hpS, hpM⟩ := applySwap_res_perm_two h
  have hperm : ((applySwap inst S i j h).bins.map inst.resCap).Perm (S.bins.map inst.resCap) := by
    refine hpM.trans ?_
    simpa [hw] using hpS.symm
  have hres : resVec inst (applySwap inst S i j h) = resVec inst S := by
    rw [sortedLE_eq_mergeSort_of_perm (resVec_sortedLE inst (applySwap inst S i j h))
      ((resVec_perm inst (applySwap inst S i j h)).trans hperm),
      sortedLE_eq_mergeSort_of_perm (resVec_sortedLE inst S) (resVec_perm inst S)]
  rw [objH_def, objH_def, applySwap_bins_length, hres]

/-- Reversing a symmetric valid swap produces the exact same `objH` value. -/
theorem applySwapSym_objH_comm {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i j : ι} (h : IsValidSwapSym inst S i j) :
    objH inst (applySwapSym inst S i j h) = objH inst (applySwapSym inst S j i h.symm) := by
  obtain ⟨hpS1, hp1⟩ := applySwapSym_res_perm_two h
  obtain ⟨hpS2, hp2⟩ := applySwapSym_res_perm_two h.symm
  have hC : ((S.bins.erase (binOf S i)).erase (binOf S j)).Perm
      ((S.bins.erase (binOf S j)).erase (binOf S i)) := by
    obtain ⟨h1, _, _⟩ := perm_two_erase S.nodup (binOf_mem_bins S i) (binOf_mem_bins S j) h.1
    obtain ⟨h2, _, _⟩ := perm_two_erase S.nodup (binOf_mem_bins S j) (binOf_mem_bins S i) h.1.symm
    have h12 : ([binOf S i, binOf S j] ++ (S.bins.erase (binOf S i)).erase (binOf S j)).Perm
        ([binOf S i, binOf S j] ++ (S.bins.erase (binOf S j)).erase (binOf S i)) :=
      h1.symm.trans (h2.trans (List.Perm.append_right _ (List.Perm.swap _ _ [])))
    exact (List.perm_append_left_iff [binOf S i, binOf S j]).mp h12
  have hperm : ((applySwapSym inst S i j h).bins.map inst.resCap).Perm
      ((applySwapSym inst S j i h.symm).bins.map inst.resCap) := by
    refine hp1.trans ?_
    refine (List.Perm.append (List.Perm.swap _ _ []) (hC.map inst.resCap)).trans hp2.symm
  have hres : resVec inst (applySwapSym inst S i j h) =
      resVec inst (applySwapSym inst S j i h.symm) := by
    rw [sortedLE_eq_mergeSort_of_perm (resVec_sortedLE _ _)
      ((resVec_perm _ _).trans hperm),
      sortedLE_eq_mergeSort_of_perm (resVec_sortedLE _ _) (resVec_perm _ _)]
  have hlen : (applySwapSym inst S i j h).bins.length =
      (applySwapSym inst S j i h.symm).bins.length := by
    simp [applySwapSym]
  rw [objH_def, objH_def, hlen, hres]

/-- Exact improvement criterion for a directed swap with `w_i < w_j` (`sn-article.tex:382`):
`H(S^m) < H(S) ↔ r_i + w_i - w_j < min r_i r_j`. -/
theorem applySwap_objH_lt_iff {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i j : ι} (h : IsValidSwap inst S i j) (hw : inst.weight i < inst.weight j) :
    objH inst (applySwap inst S i j h) < objH inst S ↔
      inst.resCap (binOf S i) + inst.weight i - inst.weight j <
        min (inst.resCap (binOf S i)) (inst.resCap (binOf S j)) := by
  obtain ⟨hpS, hpM⟩ := applySwap_res_perm_two h
  rw [objH_lt_iff_of_perm_append hpM hpS (by simp),
    lex_mergeSort_pair_iff_of_sum_eq (by ring)]
  constructor
  · intro hmin
    have hlt : min (inst.resCap (binOf S i)) (inst.resCap (binOf S j)) <
        inst.resCap (binOf S j) + inst.weight j - inst.weight i :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    by_contra hge
    have hle : min (inst.resCap (binOf S i)) (inst.resCap (binOf S j)) ≤
        min (inst.resCap (binOf S i) + inst.weight i - inst.weight j)
            (inst.resCap (binOf S j) + inst.weight j - inst.weight i) :=
      le_min (not_lt.mp hge) (le_of_lt hlt)
    exact not_lt_of_ge hle hmin
  · intro hlt
    exact lt_of_le_of_lt (min_le_left _ _) hlt

/-- Any directed valid swap that strictly improves `objH` must satisfy `w_i < w_j`. -/
theorem weight_lt_of_applySwap_objH_lt {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i j : ι} (h : IsValidSwap inst S i j)
    (himp : objH inst (applySwap inst S i j h) < objH inst S) :
    inst.weight i < inst.weight j := by
  rcases lt_or_eq_of_le h.2.1 with hlt | heq
  · exact hlt
  · exact False.elim (lt_irrefl _ (applySwap_objH_eq_of_weight_eq h heq ▸ himp))

private lemma applySwap_res_perm_three {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i j k : ι} (hj : IsValidSwap inst S i j) (hk : IsValidSwap inst S i k)
    (hjk : binOf S j ≠ binOf S k) :
    let C := (((S.bins.erase (binOf S i)).erase (binOf S j)).erase (binOf S k)).map inst.resCap
    ((applySwap inst S i j hj).bins.map inst.resCap).Perm
      ([inst.resCap (binOf S i) + inst.weight i - inst.weight j,
        inst.resCap (binOf S j) + inst.weight j - inst.weight i,
        inst.resCap (binOf S k)] ++ C) ∧
    ((applySwap inst S i k hk).bins.map inst.resCap).Perm
      ([inst.resCap (binOf S i) + inst.weight i - inst.weight k,
        inst.resCap (binOf S j),
        inst.resCap (binOf S k) + inst.weight k - inst.weight i] ++ C) := by
  dsimp only
  obtain ⟨hp3, hni, hnj, hnk⟩ := perm_three_erase S.nodup
    (binOf_mem_bins S i) (binOf_mem_bins S j) (binOf_mem_bins S k) hj.1 hk.1 hjk
  constructor
  · let f : Finset ι → Finset ι := fun B ↦
      if B = binOf S i then insert j ((binOf S i).erase i)
      else if B = binOf S j then insert i ((binOf S j).erase j)
      else B
    have hmap : ((applySwap inst S i j hj).bins).Perm
        ([insert j ((binOf S i).erase i), insert i ((binOf S j).erase j), binOf S k] ++
          (((S.bins.erase (binOf S i)).erase (binOf S j)).erase (binOf S k)).map f) := by
      have hpm := hp3.map f
      simpa [applySwap, applySwapSym, f, hj.1.symm, hk.1.symm, hjk.symm] using hpm
    have hfix : (((S.bins.erase (binOf S i)).erase (binOf S j)).erase (binOf S k)).map f =
        ((S.bins.erase (binOf S i)).erase (binOf S j)).erase (binOf S k) := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro B hB
      have hBi : B ≠ binOf S i := fun heq ↦ hni (heq ▸ hB)
      have hBj : B ≠ binOf S j := fun heq ↦ hnj (heq ▸ hB)
      simp [f, hBi, hBj]
    rw [hfix] at hmap
    have hres := hmap.map inst.resCap
    rw [List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      resCap_swapBin_i hj.1, resCap_swapBin_j hj.1] at hres
    exact hres
  · let g : Finset ι → Finset ι := fun B ↦
      if B = binOf S i then insert k ((binOf S i).erase i)
      else if B = binOf S k then insert i ((binOf S k).erase k)
      else B
    have hmap : ((applySwap inst S i k hk).bins).Perm
        ([insert k ((binOf S i).erase i), binOf S j, insert i ((binOf S k).erase k)] ++
          (((S.bins.erase (binOf S i)).erase (binOf S j)).erase (binOf S k)).map g) := by
      have hpm := hp3.map g
      simpa [applySwap, applySwapSym, g, hj.1.symm, hk.1.symm, hjk] using hpm
    have hfix : (((S.bins.erase (binOf S i)).erase (binOf S j)).erase (binOf S k)).map g =
        ((S.bins.erase (binOf S i)).erase (binOf S j)).erase (binOf S k) := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro B hB
      have hBi : B ≠ binOf S i := fun heq ↦ hni (heq ▸ hB)
      have hBk : B ≠ binOf S k := fun heq ↦ hnk (heq ▸ hB)
      simp [g, hBi, hBk]
    rw [hfix] at hmap
    have hres := hmap.map inst.resCap
    rw [List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      resCap_swapBin_i hk.1, resCap_swapBin_j hk.1] at hres
    exact hres

/-- **Lemma 2 dominance (strictly heavier partner)**: among two improving swaps `(i, j)` and
`(i, k)` from the same item `i`, if `w_j < w_k` then `(i, k)` strictly improves on `(i, j)` under
`objH` (covering both `B(j) ≠ B(k)` and `B(j) = B(k)`). -/
theorem swap_dominance_of_weight_lt {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i j k : ι} (hj : IsValidSwap inst S i j) (hk : IsValidSwap inst S i k)
    (himpj : objH inst (applySwap inst S i j hj) < objH inst S)
    (himpk : objH inst (applySwap inst S i k hk) < objH inst S)
    (hwjk : inst.weight j < inst.weight k) :
    objH inst (applySwap inst S i k hk) < objH inst (applySwap inst S i j hj) := by
  have hwij : inst.weight i < inst.weight j := weight_lt_of_applySwap_objH_lt hj himpj
  have hwik : inst.weight i < inst.weight k := weight_lt_of_applySwap_objH_lt hk himpk
  have hrj := (applySwap_objH_lt_iff hj hwij).mp himpj
  have hrk := (applySwap_objH_lt_iff hk hwik).mp himpk
  by_cases hjk : binOf S j = binOf S k
  · obtain ⟨_, hpj⟩ := applySwap_res_perm_two hj
    obtain ⟨_, hpk⟩ := applySwap_res_perm_two hk
    rw [← hjk] at hpk
    rw [objH_lt_iff_of_perm_append hpk hpj (by simp)]
    refine lex_mergeSort_of_lt_all (x := inst.resCap (binOf S i) + inst.weight i - inst.weight k)
      (by simp) (by simp) ?_
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · linarith
    · have : inst.resCap (binOf S i) + inst.weight i - inst.weight k < inst.resCap (binOf S j) :=
        hjk ▸ lt_of_lt_of_le hrk (min_le_right _ _)
      linarith
  · obtain ⟨hpj, hpk⟩ := applySwap_res_perm_three hj hk hjk
    rw [objH_lt_iff_of_perm_append hpk hpj (by simp)]
    refine lex_mergeSort_of_lt_all (x := inst.resCap (binOf S i) + inst.weight i - inst.weight k)
      (by simp) (by simp) ?_
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · linarith
    · have h1 : inst.resCap (binOf S i) + inst.weight i - inst.weight j <
          inst.resCap (binOf S j) := lt_of_lt_of_le hrj (min_le_right _ _)
      linarith
    · exact lt_of_lt_of_le hrk (min_le_right _ _)

/-- **Lemma 2 dominance (equal weight, larger target residual)**: among two improving swaps
`(i, j)` and `(i, k)` with `w_j = w_k` and `res(B(j)) < res(B(k))`, `(i, k)` strictly improves on
`(i, j)` under `objH`. -/
theorem swap_dominance_of_resCap_lt {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i j k : ι} (hj : IsValidSwap inst S i j) (hk : IsValidSwap inst S i k)
    (himpj : objH inst (applySwap inst S i j hj) < objH inst S)
    (hwjk : inst.weight j = inst.weight k)
    (hrjk : inst.resCap (binOf S j) < inst.resCap (binOf S k)) :
    objH inst (applySwap inst S i k hk) < objH inst (applySwap inst S i j hj) := by
  have hwij : inst.weight i < inst.weight j := weight_lt_of_applySwap_objH_lt hj himpj
  have hjk : binOf S j ≠ binOf S k := fun heq ↦ lt_irrefl _ (heq ▸ hrjk)
  obtain ⟨hpj, hpk⟩ := applySwap_res_perm_three hj hk hjk
  set r0 : ℝ := inst.resCap (binOf S i) + inst.weight i - inst.weight j
  have hpk' : ((applySwap inst S i k hk).bins.map inst.resCap).Perm
      ([inst.resCap (binOf S j), inst.resCap (binOf S k) + inst.weight k - inst.weight i] ++
        (r0 :: (((S.bins.erase (binOf S i)).erase (binOf S j)).erase (binOf S k)).map
          inst.resCap)) := by
    refine hpk.trans ?_
    have hsw : [r0, inst.resCap (binOf S j),
          inst.resCap (binOf S k) + inst.weight k - inst.weight i].Perm
        [inst.resCap (binOf S j), inst.resCap (binOf S k) + inst.weight k - inst.weight i, r0] := by
      exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    simpa [r0, hwjk, List.append_assoc] using List.Perm.append_right _ hsw
  have hpj' : ((applySwap inst S i j hj).bins.map inst.resCap).Perm
      ([inst.resCap (binOf S j) + inst.weight j - inst.weight i, inst.resCap (binOf S k)] ++
        (r0 :: (((S.bins.erase (binOf S i)).erase (binOf S j)).erase (binOf S k)).map
          inst.resCap)) := by
    refine hpj.trans ?_
    have hsw : [r0, inst.resCap (binOf S j) + inst.weight j - inst.weight i,
          inst.resCap (binOf S k)].Perm
        [inst.resCap (binOf S j) + inst.weight j - inst.weight i, inst.resCap (binOf S k), r0] := by
      exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    simpa [r0, List.append_assoc] using List.Perm.append_right _ hsw
  rw [objH_lt_iff_of_perm_append hpk' hpj' (by simp)]
  refine lex_mergeSort_of_lt_all (x := inst.resCap (binOf S j)) (by simp) (by simp) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · linarith
  · exact hrjk

/-- **Lemma 2 tie case**: among two valid swaps `(i, j)` and `(i, k)` with `w_j = w_k` and
`res(B(j)) = res(B(k))`, both swaps produce the exact same `objH` value. -/
theorem swap_objH_eq_of_weight_resCap_eq {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i j k : ι} (hj : IsValidSwap inst S i j) (hk : IsValidSwap inst S i k)
    (hwjk : inst.weight j = inst.weight k)
    (hrjk : inst.resCap (binOf S j) = inst.resCap (binOf S k)) :
    objH inst (applySwap inst S i k hk) = objH inst (applySwap inst S i j hj) := by
  have hperm : ((applySwap inst S i k hk).bins.map inst.resCap).Perm
      ((applySwap inst S i j hj).bins.map inst.resCap) := by
    by_cases hjk : binOf S j = binOf S k
    · obtain ⟨_, hpj⟩ := applySwap_res_perm_two hj
      obtain ⟨_, hpk⟩ := applySwap_res_perm_two hk
      rw [← hjk] at hpk
      refine hpk.trans ?_
      rw [hwjk] at hpj
      exact hpj.symm
    · obtain ⟨hpj, hpk⟩ := applySwap_res_perm_three hj hk hjk
      refine hpk.trans ?_
      have hsw : [inst.resCap (binOf S i) + inst.weight i - inst.weight k,
          inst.resCap (binOf S j),
          inst.resCap (binOf S k) + inst.weight k - inst.weight i].Perm
        [inst.resCap (binOf S i) + inst.weight i - inst.weight j,
          inst.resCap (binOf S j) + inst.weight j - inst.weight i,
          inst.resCap (binOf S k)] := by
        rw [hwjk, hrjk]
        exact List.Perm.cons _ (List.Perm.swap _ _ [])
      exact (List.Perm.append_right _ hsw).trans hpj.symm
  have hres : resVec inst (applySwap inst S i k hk) = resVec inst (applySwap inst S i j hj) := by
    rw [sortedLE_eq_mergeSort_of_perm (resVec_sortedLE _ _) ((resVec_perm _ _).trans hperm),
      sortedLE_eq_mergeSort_of_perm (resVec_sortedLE _ _) (resVec_perm _ _)]
  rw [objH_def, objH_def, applySwap_bins_length, applySwap_bins_length, hres]

end SwapObjectiveAndDominance

section SwapAlgorithms

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Predicate that `(i, j)` is a directed valid swap strictly improving `objH`. -/
def IsImprovingSwap (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι) : Prop :=
  ∃ h : IsValidSwap inst S i j, objH inst (applySwap inst S i j h) < objH inst S

/-- Unfolding characterization of `IsImprovingSwap`. -/
theorem isImprovingSwap_iff (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i j : ι) :
    IsImprovingSwap inst S i j ↔
      ∃ h : IsValidSwap inst S i j, objH inst (applySwap inst S i j h) < objH inst S :=
  Iff.rfl

/-- Objective value of a candidate pair `(i, j)`, defaulting to `objH inst S` if invalid. -/
noncomputable def swapMoveObj (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (p : ι × ι) :
    ℕ ×ₗ List ℝ := by
  classical
  exact if h : IsValidSwap inst S p.1 p.2 then objH inst (applySwap inst S p.1 p.2 h)
        else objH inst S

/-- When `h : IsValidSwap inst S i j`, `swapMoveObj` equals `objH` of the swapped packing. -/
@[simp]
theorem swapMoveObj_of_valid {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (h : IsValidSwap inst S i j) :
    swapMoveObj inst S (i, j) = objH inst (applySwap inst S i j h) := by
  classical
  simp [swapMoveObj, h]

/-- Select the move minimizing `swapMoveObj` from a list of candidate swaps. -/
noncomputable def bestSwapOfList (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    List (ι × ι) → Option (ι × ι)
  | [] => none
  | p :: ps =>
    match bestSwapOfList inst S ps with
    | none => some p
    | some q =>
      by
        classical
        exact if swapMoveObj inst S p ≤ swapMoveObj inst S q then some p else some q

private lemma bestSwapOfList_eq_none_iff (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (L : List (ι × ι)) : bestSwapOfList inst S L = none ↔ L = [] := by
  induction L with
  | nil => simp [bestSwapOfList]
  | cons p ps ih =>
    simp only [bestSwapOfList, List.cons_ne_nil, iff_false]
    cases bestSwapOfList inst S ps with
    | none => simp
    | some q =>
      classical
      dsimp only
      split_ifs <;> simp

private lemma bestSwapOfList_mem {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {L : List (ι × ι)} {p : ι × ι} (h : bestSwapOfList inst S L = some p) : p ∈ L := by
  induction L generalizing p with
  | nil => simp [bestSwapOfList] at h
  | cons a as ih =>
    simp only [bestSwapOfList] at h
    cases hb : bestSwapOfList inst S as with
    | none =>
      rw [hb] at h
      have := Option.some.inj h
      subst this
      exact List.mem_cons_self
    | some q =>
      rw [hb] at h
      classical
      dsimp only at h
      split_ifs at h
      · have := Option.some.inj h
        subst this
        exact List.mem_cons_self
      · have := Option.some.inj h
        subst this
        exact List.mem_cons_of_mem a (ih hb)

private lemma bestSwapOfList_le {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {L : List (ι × ι)} {p : ι × ι} (h : bestSwapOfList inst S L = some p) :
    ∀ q ∈ L, swapMoveObj inst S p ≤ swapMoveObj inst S q := by
  induction L generalizing p with
  | nil => simp [bestSwapOfList] at h
  | cons a as ih =>
    simp only [bestSwapOfList] at h
    cases hb : bestSwapOfList inst S as with
    | none =>
      rw [hb] at h
      have hnil : as = [] := (bestSwapOfList_eq_none_iff inst S as).mp hb
      have heq := Option.some.inj h
      subst heq; subst hnil
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact le_rfl
    | some r =>
      rw [hb] at h
      have hr := ih hb
      classical
      dsimp only at h
      split_ifs at h with hle
      · have heq := Option.some.inj h
        subst heq
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact le_rfl
        · exact hle.trans (hr q hq')
      · have heq := Option.some.inj h
        subst heq
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact le_of_lt (lt_of_not_ge hle)
        · exact hr q hq'

/-- Inner loop of Algorithm 4 (`alg:SwapItemOld`): scans items after `i`, breaking as soon as
`res(B(i)) + w_i - w_j < 0`. -/
noncomputable def swapItemOldScan (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) : List ι → List (ι × ι)
  | [] => []
  | j :: rest =>
    by
      classical
      exact if inst.resCap (binOf S i) + inst.weight i - inst.weight j < 0 then []
            else if IsValidSwap inst S i j then (i, j) :: swapItemOldScan inst S i rest
            else swapItemOldScan inst S i rest

/-- All valid moves evaluated by Algorithm 4 (`alg:SwapItemOld`). -/
noncomputable def swapItemOldMoves (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    List ι → List (ι × ι)
  | [] => []
  | i :: rest => swapItemOldScan inst S i rest ++ swapItemOldMoves inst S rest

/-- Algorithm 4 (`alg:SwapItemOld`, Fleszar & Hindi): best valid move seen. -/
noncomputable def swapItemOld (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items : List ι) : Option (ι × ι) :=
  bestSwapOfList inst S (swapItemOldMoves inst S items)

private lemma mem_swapItemOldScan_valid {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i : ι} {L : List ι} {p : ι × ι} (hp : p ∈ swapItemOldScan inst S i L) :
    IsValidSwap inst S p.1 p.2 := by
  induction L with
  | nil => simp [swapItemOldScan] at hp
  | cons j rest ih =>
    simp only [swapItemOldScan] at hp
    classical
    split_ifs at hp with hneg hval
    · simp at hp
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact hval
      · exact ih hp'
    · exact ih hp

private lemma mem_swapItemOldScan_of_valid {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i j : ι} {L : List ι} (hsorted : L.Pairwise (fun a b ↦ inst.weight a ≤ inst.weight b))
    (hjL : j ∈ L) (hval : IsValidSwap inst S i j) :
    (i, j) ∈ swapItemOldScan inst S i L := by
  induction L with
  | nil => simp at hjL
  | cons a rest ih =>
    have hcons := List.pairwise_cons.mp hsorted
    rcases List.mem_cons.mp hjL with rfl | hjrest
    · simp only [swapItemOldScan]
      classical
      rw [ite_eq_right (not_lt.mpr hval.2.2.1), ite_eq_left hval]
      exact List.mem_cons_self
    · have hwaj : inst.weight a ≤ inst.weight j := hcons.1 j hjrest
      have hge : 0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight a := by
        linarith [hval.2.2.1]
      simp only [swapItemOldScan]
      classical
      rw [ite_eq_right (not_lt.mpr hge)]
      split_ifs
      · exact List.mem_cons_of_mem _ (ih hcons.2 hjrest)
      · exact ih hcons.2 hjrest

/-- Completeness of Algorithm 4 (`alg:SwapItemOld`): when `items` is a permutation of all items
sorted by non-decreasing weight, every evaluated move is valid, and for every symmetric valid swap
`(a, b)`, at least one of `(a, b)` or `(b, a)` is evaluated by `swapItemOldMoves`. -/
theorem swapItemOld_complete {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {items : List ι} (hperm : items.Perm Finset.univ.toList)
    (hsorted : items.Pairwise (fun a b ↦ inst.weight a ≤ inst.weight b)) :
    (∀ p ∈ swapItemOldMoves inst S items, IsValidSwap inst S p.1 p.2) ∧
    (∀ a b : ι, IsValidSwapSym inst S a b →
      (a, b) ∈ swapItemOldMoves inst S items ∨ (b, a) ∈ swapItemOldMoves inst S items) := by
  constructor
  · intro p hp
    clear hperm hsorted
    induction items with
    | nil => simp [swapItemOldMoves] at hp
    | cons x rest ih =>
      simp only [swapItemOldMoves, List.mem_append] at hp
      rcases hp with h1 | h2
      · exact mem_swapItemOldScan_valid h1
      · exact ih h2
  · intro a b hab
    have hne : a ≠ b := ne_of_binOf_ne hab.1
    have ha : a ∈ items := hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ a))
    have hb : b ∈ items := hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ b))
    clear hperm
    induction items with
    | nil => simp at ha
    | cons x rest ih =>
      have hcons := List.pairwise_cons.mp hsorted
      rcases List.mem_cons.mp ha with rfl | hare
      · rcases List.mem_cons.mp hb with rfl | hbre
        · exact False.elim (hne rfl)
        · have hle : inst.weight a ≤ inst.weight b := hcons.1 b hbre
          have hval : IsValidSwap inst S a b :=
            ⟨hab.1, hle, hab.2.1, hab.2.2.2.1, hab.2.2.2.2⟩
          exact Or.inl (List.mem_append_left _ (mem_swapItemOldScan_of_valid hcons.2 hbre hval))
      · rcases List.mem_cons.mp hb with rfl | hbre
        · have hle : inst.weight b ≤ inst.weight a := hcons.1 a hare
          have hval : IsValidSwap inst S b a :=
            ⟨hab.1.symm, hle, hab.2.2.1, hab.2.2.2.2, hab.2.2.2.1⟩
          exact Or.inr (List.mem_append_left _ (mem_swapItemOldScan_of_valid hcons.2 hare hval))
        · rcases ih hcons.2 hare hbre with h1 | h2
          · exact Or.inl (List.mem_append_right _ h1)
          · exact Or.inr (List.mem_append_right _ h2)

/-- Greatest 0-based index `k < items.length` such that `res(B(i)) + w_i - w_{items[k]} ≥ 0`,
matching the binary-search starting index of Algorithm 5 (`sn-article.tex:356`). -/
noncomputable def swapItemStartIdx (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items : List ι) (i : ι) : Option ℕ :=
  let rec go : ℕ → Option ℕ
    | 0 => none
    | n + 1 =>
      by
        classical
        exact if h : n < items.length then
          if 0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight (items[n]'h) then
            some n
          else go n
        else go n
  go items.length

/-- Downward `while w_i ≠ w_j` scan of Algorithm 5 (`sn-article.tex:358-369`), stopping at the
first valid improving swap `(i, items[idx])`. -/
noncomputable def swapItemScanDown (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items : List ι) (i : ι) : ℕ → Option (ι × ι)
  | 0 =>
    by
      classical
      exact if h0 : 0 < items.length then
        let j := items[0]'h0
        if inst.weight i = inst.weight j then none
        else if IsImprovingSwap inst S i j then some (i, j)
        else none
      else none
  | idx + 1 =>
    by
      classical
      exact if hidx : idx + 1 < items.length then
        let j := items[idx + 1]'hidx
        if inst.weight i = inst.weight j then none
        else if IsImprovingSwap inst S i j then some (i, j)
        else swapItemScanDown inst S items i idx
      else swapItemScanDown inst S items i idx

/-- Stored swap move (if any) computed by Algorithm 5 for a fixed item `i`. -/
noncomputable def swapItemForItem (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items : List ι) (i : ι) : Option (ι × ι) :=
  match swapItemStartIdx inst S items i with
  | none => none
  | some k => swapItemScanDown inst S items i k

/-- Algorithm 5 (`alg:SwapItem`, `sn-article.tex:348-372`): for each item `i` in `items`, scans
downward from the greatest feasible index `k` while `w_i ≠ w_j`, storing the first valid improving
swap, and returns the best stored move under `objH`. -/
noncomputable def swapItemRun (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items : List ι) : Option (ι × ι) :=
  bestSwapOfList inst S (items.filterMap (swapItemForItem inst S items))

omit [DecidableEq ι] in
private lemma swapItemStartIdx_go_spec {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {items : List ι} {i : ι} :
    ∀ (n : ℕ) (hn : n ≤ items.length),
      (∀ k, swapItemStartIdx.go inst S items i n = some k →
        ∃ hk : k < n, 0 ≤ inst.resCap (binOf S i) + inst.weight i -
          inst.weight (items[k]'(lt_of_lt_of_le hk hn)) ∧
          ∀ m (hm : m < n),
            0 ≤ inst.resCap (binOf S i) + inst.weight i -
              inst.weight (items[m]'(lt_of_lt_of_le hm hn)) → m ≤ k) ∧
      (swapItemStartIdx.go inst S items i n = none →
        ∀ m (hm : m < n),
          inst.resCap (binOf S i) + inst.weight i -
            inst.weight (items[m]'(lt_of_lt_of_le hm hn)) < 0)
  | 0, _ => ⟨fun _ h ↦ by simp [swapItemStartIdx.go] at h, fun _ _ hm ↦ by omega⟩
  | n + 1, hn => by
    have ih := swapItemStartIdx_go_spec (inst := inst) (S := S) (items := items) (i := i)
      n (Nat.le_of_succ_le hn)
    have hlt : n < items.length := hn
    simp only [swapItemStartIdx.go, hlt, dite_true]
    classical
    split_ifs with hfeas
    · refine ⟨fun k hk ↦ ?_, fun h ↦ by simp at h⟩
      have heq : k = n := (Option.some.inj hk).symm
      subst heq
      exact ⟨Nat.lt_succ_self k, hfeas, fun m hm _ ↦ Nat.lt_succ_iff.mp hm⟩
    · refine ⟨fun k hk ↦ ?_, fun hnone m hm ↦ ?_⟩
      · obtain ⟨hkn, hfk, hmax⟩ := ih.1 k hk
        refine ⟨Nat.lt_succ_of_lt hkn, hfk, fun m hm hfm ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmn | rfl
        · exact hmax m hmn hfm
        · exact False.elim (hfeas hfm)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmn | rfl
        · exact ih.2 hnone m hmn
        · exact lt_of_not_ge hfeas

private lemma swapItemScanDown_sound {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {items : List ι} {i : ι} :
    ∀ idx p, swapItemScanDown inst S items i idx = some p →
      ∃ (k : ℕ) (hk : k < items.length), k ≤ idx ∧ p = (i, items[k]'hk) ∧
        IsImprovingSwap inst S i (items[k]'hk)
  | 0, p, h => by
    simp only [swapItemScanDown] at h
    classical
    split_ifs at h with h0 hw himp
    have hp := Option.some.inj h
    exact ⟨0, h0, le_rfl, hp.symm, himp⟩
  | idx + 1, p, h => by
    simp only [swapItemScanDown] at h
    classical
    split_ifs at h with hlt hw himp
    · have hp := Option.some.inj h
      exact ⟨idx + 1, hlt, le_rfl, hp.symm, himp⟩
    · obtain ⟨k, hk, hkle, hp, hki⟩ := swapItemScanDown_sound idx p h
      exact ⟨k, hk, Nat.le_succ_of_le hkle, hp, hki⟩
    · obtain ⟨k, hk, hkle, hp, hki⟩ := swapItemScanDown_sound idx p h
      exact ⟨k, hk, Nat.le_succ_of_le hkle, hp, hki⟩

private lemma swapItemScanDown_ge_of_improving {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {items : List ι} {i : ι}
    (hsorted : items.Pairwise (fun a b ↦ inst.weight a ≤ inst.weight b)) :
    ∀ idx (hidx : idx < items.length) (m : ℕ) (hm : m ≤ idx),
      IsImprovingSwap inst S i (items[m]'(lt_of_le_of_lt hm hidx)) →
      ∃ (k : ℕ) (hk : k < items.length), m ≤ k ∧ k ≤ idx ∧
        swapItemScanDown inst S items i idx = some (i, items[k]'hk) ∧
        IsImprovingSwap inst S i (items[k]'hk)
  | 0, h0, m, hm, himp => by
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    obtain ⟨hval, hlt⟩ := himp
    have hw : inst.weight i < inst.weight (items[0]'h0) :=
      weight_lt_of_applySwap_objH_lt hval hlt
    refine ⟨0, h0, le_rfl, le_rfl, ?_, ⟨hval, hlt⟩⟩
    simp only [swapItemScanDown, h0, dite_true]
    classical
    rw [ite_eq_right (ne_of_lt hw), ite_eq_left ⟨hval, hlt⟩]
  | idx + 1, hidx, m, hm, himp => by
    obtain ⟨hvalm, hltm⟩ := himp
    have hwm : inst.weight i < inst.weight (items[m]'(lt_of_le_of_lt hm hidx)) :=
      weight_lt_of_applySwap_objH_lt hvalm hltm
    have hle : inst.weight (items[m]'(lt_of_le_of_lt hm hidx)) ≤
        inst.weight (items[idx + 1]'hidx) := by
      rcases lt_or_eq_of_le hm with hlt | heq
      · exact List.pairwise_iff_getElem.mp hsorted m (idx + 1) _ hidx hlt
      · subst heq; exact le_rfl
    have hne : inst.weight i ≠ inst.weight (items[idx + 1]'hidx) :=
      ne_of_lt (lt_of_lt_of_le hwm hle)
    simp only [swapItemScanDown, hidx, dite_true]
    classical
    rw [ite_eq_right hne]
    by_cases himp1 : IsImprovingSwap inst S i (items[idx + 1]'hidx)
    · rw [ite_eq_left himp1]
      exact ⟨idx + 1, hidx, hm, le_rfl, rfl, himp1⟩
    · rw [ite_eq_right himp1]
      have hmlt : m ≤ idx := by
        rcases Nat.le_succ_iff.mp hm with hle' | rfl
        · exact hle'
        · exact False.elim (himp1 ⟨hvalm, hltm⟩)
      obtain ⟨k, hk, hmk, hki, hscan, hki'⟩ :=
        swapItemScanDown_ge_of_improving hsorted idx (Nat.lt_of_succ_lt hidx) m hmlt ⟨hvalm, hltm⟩
      exact ⟨k, hk, hmk, Nat.le_succ_of_le hki, hscan, hki'⟩

/-- **Lemma 2 (`lemma::swap`, `sn-article.tex:374-397`)**: When `items` is a permutation of all
items sorted by non-decreasing weight with ties broken by **non-decreasing** residual capacity
`res(B(·))` (matching the prose in `sn-article.tex:343`), Algorithm 5 (`swapItemRun`) finds a
globally optimal improving swap under `objH`:
1. `swapItemRun` returns `none` iff no valid swap improves `objH`.
2. Whenever `swapItemRun` returns `some (i*, j*)`, `(i*, j*)` is a valid improving swap and for
   every valid swap `(i, j)`, `objH (applySwap i* j*) ≤ objH (applySwap i j)`. -/
theorem lemma_swap_correct {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {items : List ι} (hperm : items.Perm Finset.univ.toList)
    (hord : items.Pairwise fun a b ↦
      inst.weight a < inst.weight b ∨
      (inst.weight a = inst.weight b ∧ inst.resCap (binOf S a) ≤ inst.resCap (binOf S b))) :
    (swapItemRun inst S items = none ↔ ∀ i j : ι, ¬ IsImprovingSwap inst S i j) ∧
    (∀ i' j' : ι, swapItemRun inst S items = some (i', j') →
      ∃ h' : IsValidSwap inst S i' j',
        objH inst (applySwap inst S i' j' h') < objH inst S ∧
        ∀ i j : ι, ∀ h : IsValidSwap inst S i j,
          objH inst (applySwap inst S i' j' h') ≤ objH inst (applySwap inst S i j h)) := by
  have hsorted : items.Pairwise (fun a b ↦ inst.weight a ≤ inst.weight b) :=
    hord.imp fun h ↦ by
      rcases h with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
  have hall_mem : ∀ x : ι, x ∈ items := fun x ↦
    hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x))
  have hstored_imp : ∀ p ∈ items.filterMap (swapItemForItem inst S items),
      IsImprovingSwap inst S p.1 p.2 := by
    intro p hp
    rcases List.mem_filterMap.mp hp with ⟨i, _, hi⟩
    simp only [swapItemForItem] at hi
    cases hst : swapItemStartIdx inst S items i with
    | none => rw [hst] at hi; simp at hi
    | some k0 =>
      rw [hst] at hi
      obtain ⟨k, hk, _, rfl, himp⟩ := swapItemScanDown_sound k0 p hi
      exact himp
  have hfor_dom : ∀ i j : ι, IsImprovingSwap inst S i j →
      ∃ j0 : ι, (i, j0) ∈ items.filterMap (swapItemForItem inst S items) ∧
        swapMoveObj inst S (i, j0) ≤ swapMoveObj inst S (i, j) := by
    intro i j himp
    obtain ⟨hj, hltj⟩ := himp
    obtain ⟨m, hm, hmj⟩ := List.getElem_of_mem (hall_mem j)
    have hfeas_m : 0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight (items[m]'hm) := by
      rw [hmj]; exact hj.2.2.1
    have hspec := swapItemStartIdx_go_spec (inst := inst) (S := S) (items := items) (i := i)
      items.length le_rfl
    cases hst : swapItemStartIdx inst S items i with
    | none =>
      exact False.elim (not_lt_of_ge hfeas_m (hspec.2 hst m hm))
    | some k0 =>
      obtain ⟨hk0, _, hmax⟩ := hspec.1 k0 hst
      have hmk0 : m ≤ k0 := hmax m hm hfeas_m
      have himpm : IsImprovingSwap inst S i (items[m]'hm) := hmj.symm ▸ ⟨hj, hltj⟩
      obtain ⟨k, hk, hmk, _, hscan, himpk⟩ :=
        swapItemScanDown_ge_of_improving hsorted k0 hk0 m hmk0 himpm
      refine ⟨items[k]'hk, List.mem_filterMap.mpr ⟨i, hall_mem i, ?_⟩, ?_⟩
      · simp [swapItemForItem, hst, hscan]
      · obtain ⟨hkval, hklto⟩ := himpk
        rw [swapMoveObj_of_valid hkval, swapMoveObj_of_valid hj]
        rcases lt_or_eq_of_le hmk with hlt_mk | heq_mk
        · have hpair := List.pairwise_iff_getElem.mp hord m k hm hk hlt_mk
          rw [hmj] at hpair
          rcases hpair with hwlt | ⟨hweq, hrle⟩
          · exact le_of_lt (swap_dominance_of_weight_lt hj hkval hltj hklto hwlt)
          · rcases lt_or_eq_of_le hrle with hrlt | hreq
            · exact le_of_lt (swap_dominance_of_resCap_lt hj hkval hltj hweq hrlt)
            · exact le_of_eq (swap_objH_eq_of_weight_resCap_eq hj hkval hweq hreq)
        · have hkj : items[k]'hk = j := by rw [← hmj]; congr 1; exact heq_mk.symm
          subst hkj
          exact le_rfl
  constructor
  · rw [swapItemRun, bestSwapOfList_eq_none_iff]
    constructor
    · intro hnil i j himp
      obtain ⟨j0, hmem, _⟩ := hfor_dom i j himp
      rw [hnil] at hmem
      simp at hmem
    · intro hno
      cases hl : items.filterMap (swapItemForItem inst S items) with
      | nil => rfl
      | cons p ps =>
        have hp := hstored_imp p (hl ▸ List.mem_cons_self)
        exact False.elim (hno p.1 p.2 hp)
  · intro i' j' hrun
    have hmem' := bestSwapOfList_mem hrun
    obtain ⟨h', hlt'⟩ := hstored_imp (i', j') hmem'
    refine ⟨h', hlt', fun i j h ↦ ?_⟩
    by_cases himp : objH inst (applySwap inst S i j h) < objH inst S
    · obtain ⟨j0, hmem0, hle0⟩ := hfor_dom i j ⟨h, himp⟩
      have hbest := bestSwapOfList_le hrun (i, j0) hmem0
      have hcomb := hbest.trans hle0
      simpa [swapMoveObj_of_valid h', swapMoveObj_of_valid h] using hcomb
    · exact (le_of_lt hlt').trans (le_of_not_gt himp)

end SwapAlgorithms

section TieBreakingCounterexample

private def errWeights : Fin 5 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 6

/-- Explicit 5-item CBPP instance (`W = 12`, distinct colors, weights `[1, 5, 5, 5, 6]`) for the
Algorithm 5 tie-breaking counterexample. -/
noncomputable def swapTieBreakInst : CBPPInstance (Fin 5) ℕ where
  capacity := 12
  hcap := by norm_num
  weight := errWeights
  hweight_pos := fun i ↦ by fin_cases i <;> simp [errWeights]
  hweight_le := fun i ↦ by fin_cases i <;> simp [errWeights] <;> norm_num
  color := fun i ↦ i.1

private lemma tieBreak_cap : swapTieBreakInst.capacity = 12 := rfl
private lemma tieBreak_weight_0 : swapTieBreakInst.weight 0 = 1 := rfl
private lemma tieBreak_weight_1 : swapTieBreakInst.weight 1 = 5 := rfl
private lemma tieBreak_weight_2 : swapTieBreakInst.weight 2 = 5 := rfl
private lemma tieBreak_weight_3 : swapTieBreakInst.weight 3 = 5 := rfl
private lemma tieBreak_weight_4 : swapTieBreakInst.weight 4 = 6 := rfl
private lemma tieBreak_color (i : Fin 5) : swapTieBreakInst.color i = i.1 := rfl

private lemma distinctColor_hasNonAdj (B : Finset (Fin 5)) :
    B.HasNonAdjColorPerm swapTieBreakInst.color := by
  rw [Finset.hasNonAdjColorPerm_iff]
  intro g
  have hle1 : (B.filter fun i ↦ swapTieBreakInst.color i = g).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter, tieBreak_color] at ha hb
    exact Fin.ext (ha.2.trans hb.2.symm)
  have hsub : (B.filter fun i ↦ swapTieBreakInst.color i = g).card ≤ B.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- Initial 3-bin packing `B_0 = {0, 4}` (`r = 5`), `B_1 = {1, 2}` (`r = 2`), `B_2 = {3}`
(`r = 7`) on `swapTieBreakInst`. -/
noncomputable def swapTieBreakPacking : CBPPPacking swapTieBreakInst where
  bins := [{(0 : Fin 5), 4}, {1, 2}, {3}]
  nonempty := by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> decide
  pairwiseDisjoint := by decide
  cover := by
    intro i
    fin_cases i
    · exact ⟨{0, 4}, by simp, by decide⟩
    · exact ⟨{1, 2}, by simp, by decide⟩
    · exact ⟨{1, 2}, by simp, by decide⟩
    · exact ⟨{3}, by simp, by decide⟩
    · exact ⟨{0, 4}, by simp, by decide⟩
  valid := by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rw [CBPPInstance.isPattern_iff]
    rcases hB with rfl | rfl | rfl
    · refine ⟨?_, distinctColor_hasNonAdj _⟩
      rw [Finset.sum_pair (by decide), tieBreak_weight_0, tieBreak_weight_4, tieBreak_cap]
      norm_num
    · refine ⟨?_, distinctColor_hasNonAdj _⟩
      rw [Finset.sum_pair (by decide), tieBreak_weight_1, tieBreak_weight_2, tieBreak_cap]
      norm_num
    · refine ⟨?_, distinctColor_hasNonAdj _⟩
      rw [Finset.sum_singleton, tieBreak_weight_3, tieBreak_cap]
      norm_num

private lemma tieBreak_bins :
    swapTieBreakPacking.bins = [{(0 : Fin 5), 4}, {1, 2}, {3}] := rfl

private lemma binOf_tieBreak_0 : binOf swapTieBreakPacking 0 = {0, 4} :=
  (eq_binOf_of_mem (by rw [tieBreak_bins]; simp) (by decide)).symm

private lemma binOf_tieBreak_1 : binOf swapTieBreakPacking 1 = {1, 2} :=
  (eq_binOf_of_mem (by rw [tieBreak_bins]; simp) (by decide)).symm

private lemma binOf_tieBreak_2 : binOf swapTieBreakPacking 2 = {1, 2} :=
  (eq_binOf_of_mem (by rw [tieBreak_bins]; simp) (by decide)).symm

private lemma binOf_tieBreak_3 : binOf swapTieBreakPacking 3 = {3} :=
  (eq_binOf_of_mem (by rw [tieBreak_bins]; simp) (by decide)).symm

private lemma binOf_tieBreak_4 : binOf swapTieBreakPacking 4 = {0, 4} :=
  (eq_binOf_of_mem (by rw [tieBreak_bins]; simp) (by decide)).symm

private lemma resCap_tieBreak_B0 : swapTieBreakInst.resCap {0, 4} = 5 := by
  rw [CBPPInstance.resCap_apply, Finset.sum_pair (by decide),
    tieBreak_cap, tieBreak_weight_0, tieBreak_weight_4]
  norm_num

private lemma resCap_tieBreak_B1 : swapTieBreakInst.resCap {1, 2} = 2 := by
  rw [CBPPInstance.resCap_apply, Finset.sum_pair (by decide),
    tieBreak_cap, tieBreak_weight_1, tieBreak_weight_2]
  norm_num

private lemma resCap_tieBreak_B2 : swapTieBreakInst.resCap {3} = 7 := by
  rw [CBPPInstance.resCap_apply, Finset.sum_singleton, tieBreak_cap, tieBreak_weight_3]
  norm_num

private lemma resVec_eq_of_perm_three {S : CBPPPacking swapTieBreakInst} {a b c : ℝ}
    (hp : (S.bins.map swapTieBreakInst.resCap).Perm [a, b, c]) (hab : a ≤ b) (hbc : b ≤ c) :
    resVec swapTieBreakInst S = [a, b, c] := by
  have hs : ([a, b, c] : List ℝ).SortedLE := by
    rw [List.sortedLE_iff_pairwise]
    simp [hab, hbc, le_trans hab hbc]
  have h1 := sortedLE_eq_mergeSort_of_perm (resVec_sortedLE _ S) ((resVec_perm _ S).trans hp)
  have h2 := sortedLE_eq_mergeSort_of_perm hs (List.Perm.refl [a, b, c])
  exact h1.trans h2.symm

private lemma tieBreak_startIdx_eq_four {i : Fin 5}
    (h : 0 ≤ swapTieBreakInst.resCap (binOf swapTieBreakPacking i) +
      swapTieBreakInst.weight i - 6) :
    swapItemStartIdx swapTieBreakInst swapTieBreakPacking [0, 3, 1, 2, 4] i = some 4 := by
  have h4 : 4 < ([0, 3, 1, 2, 4] : List (Fin 5)).length := by decide
  rw [swapItemStartIdx]
  change swapItemStartIdx.go swapTieBreakInst swapTieBreakPacking [0, 3, 1, 2, 4] i 5 = some 4
  rw [swapItemStartIdx.go]
  simp only [h4, dite_true]
  split_ifs with h0
  · rfl
  · exfalso
    apply h0
    change 0 ≤ swapTieBreakInst.resCap (binOf swapTieBreakPacking i) +
      swapTieBreakInst.weight i - swapTieBreakInst.weight 4
    rw [tieBreak_weight_4]
    exact h

private lemma swapItemScanDown_step_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {items : List ι} {i : ι} {idx : ℕ} (hidx : idx + 1 < items.length)
    (hw : inst.weight i = inst.weight (items[idx + 1]'hidx)) :
    swapItemScanDown inst S items i (idx + 1) = none := by
  simp only [swapItemScanDown, hidx, dite_true]
  split_ifs <;> rfl

private lemma swapItemScanDown_step_imp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {items : List ι} {i : ι} {idx : ℕ} (hidx : idx + 1 < items.length)
    (hw : inst.weight i ≠ inst.weight (items[idx + 1]'hidx))
    (himp : IsImprovingSwap inst S i (items[idx + 1]'hidx)) :
    swapItemScanDown inst S items i (idx + 1) = some (i, items[idx + 1]'hidx) := by
  simp only [swapItemScanDown, hidx, dite_true]
  split_ifs <;> first | rfl | contradiction

private lemma swapItemScanDown_step_skip {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {items : List ι} {i : ι} {idx : ℕ} (hidx : idx + 1 < items.length)
    (hw : inst.weight i ≠ inst.weight (items[idx + 1]'hidx))
    (hnimp : ¬ IsImprovingSwap inst S i (items[idx + 1]'hidx)) :
    swapItemScanDown inst S items i (idx + 1) = swapItemScanDown inst S items i idx := by
  simp only [swapItemScanDown, hidx, dite_true]
  split_ifs <;> first | rfl | contradiction

private lemma tieBreak_resVec_167 {i j : Fin 5}
    (h : IsValidSwap swapTieBreakInst swapTieBreakPacking i j)
    (he : (swapTieBreakPacking.bins.erase (binOf swapTieBreakPacking i)).erase
      (binOf swapTieBreakPacking j) = [{(3 : Fin 5)}])
    (h1 : swapTieBreakInst.resCap (binOf swapTieBreakPacking i) +
      swapTieBreakInst.weight i - swapTieBreakInst.weight j = 1)
    (h6 : swapTieBreakInst.resCap (binOf swapTieBreakPacking j) +
      swapTieBreakInst.weight j - swapTieBreakInst.weight i = 6) :
    resVec swapTieBreakInst (applySwap swapTieBreakInst swapTieBreakPacking i j h) = [1, 6, 7] := by
  have hp := (applySwap_res_perm_two h).2
  rw [he, List.map_singleton, resCap_tieBreak_B2, h1, h6] at hp
  exact resVec_eq_of_perm_three hp (by norm_num) (by norm_num)

/-- **Tie-Breaking Discrepancy Counterexample (`sn-article.tex:350`)**: On `swapTieBreakInst` and
`swapTieBreakPacking`, the ordering `[0, 3, 1, 2, 4]` satisfies the literal input condition of
Algorithm 5 (non-decreasing weight, ties broken by **non-increasing** residual capacity).
Yet `swapItemRun` outputs a swap achieving residual vector `[1, 6, 7]`, whereas the valid swap
`(0, 3)` achieves `[1, 2, 11]`, strictly better under `objH`. -/
theorem swapItem_nonincreasing_tiebreak_counterexample :
    let items : List (Fin 5) := [0, 3, 1, 2, 4]
    items.Perm Finset.univ.toList ∧
    (items.Pairwise fun a b ↦
      swapTieBreakInst.weight a < swapTieBreakInst.weight b ∨
      (swapTieBreakInst.weight a = swapTieBreakInst.weight b ∧
        swapTieBreakInst.resCap (binOf swapTieBreakPacking b) ≤
          swapTieBreakInst.resCap (binOf swapTieBreakPacking a))) ∧
    ∃ (h03 : IsValidSwap swapTieBreakInst swapTieBreakPacking 0 3) (i' j' : Fin 5)
      (h' : IsValidSwap swapTieBreakInst swapTieBreakPacking i' j'),
      swapItemRun swapTieBreakInst swapTieBreakPacking items = some (i', j') ∧
      resVec swapTieBreakInst (applySwap swapTieBreakInst swapTieBreakPacking i' j' h') =
        [1, 6, 7] ∧
      resVec swapTieBreakInst (applySwap swapTieBreakInst swapTieBreakPacking 0 3 h03) =
        [1, 2, 11] ∧
      objH swapTieBreakInst (applySwap swapTieBreakInst swapTieBreakPacking 0 3 h03) <
        objH swapTieBreakInst (applySwap swapTieBreakInst swapTieBreakPacking i' j' h') := by
  dsimp only
  have hperm : ([0, 3, 1, 2, 4] : List (Fin 5)).Perm Finset.univ.toList := by
    have hnod : ([0, 3, 1, 2, 4] : List (Fin 5)).Nodup := by decide
    refine (List.perm_ext_iff_of_nodup hnod (Finset.nodup_toList _)).mpr ?_
    intro x
    fin_cases x <;> simp
  have hord : ([0, 3, 1, 2, 4] : List (Fin 5)).Pairwise fun a b ↦
      swapTieBreakInst.weight a < swapTieBreakInst.weight b ∨
      (swapTieBreakInst.weight a = swapTieBreakInst.weight b ∧
        swapTieBreakInst.resCap (binOf swapTieBreakPacking b) ≤
          swapTieBreakInst.resCap (binOf swapTieBreakPacking a)) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
      binOf_tieBreak_0, binOf_tieBreak_1, binOf_tieBreak_2, binOf_tieBreak_3,
      binOf_tieBreak_4, resCap_tieBreak_B0, resCap_tieBreak_B1, resCap_tieBreak_B2,
      tieBreak_weight_0, tieBreak_weight_1, tieBreak_weight_2, tieBreak_weight_3,
      tieBreak_weight_4]
    norm_num
  have h03 : IsValidSwap swapTieBreakInst swapTieBreakPacking 0 3 := by
    refine ⟨?_, ?_, ?_, distinctColor_hasNonAdj _, distinctColor_hasNonAdj _⟩
    · rw [binOf_tieBreak_0, binOf_tieBreak_3]; decide
    · rw [tieBreak_weight_0, tieBreak_weight_3]; norm_num
    · rw [binOf_tieBreak_0, resCap_tieBreak_B0, tieBreak_weight_0, tieBreak_weight_3]; norm_num
  have h02 : IsValidSwap swapTieBreakInst swapTieBreakPacking 0 2 := by
    refine ⟨?_, ?_, ?_, distinctColor_hasNonAdj _, distinctColor_hasNonAdj _⟩
    · rw [binOf_tieBreak_0, binOf_tieBreak_2]; decide
    · rw [tieBreak_weight_0, tieBreak_weight_2]; norm_num
    · rw [binOf_tieBreak_0, resCap_tieBreak_B0, tieBreak_weight_0, tieBreak_weight_2]; norm_num
  have h14 : IsValidSwap swapTieBreakInst swapTieBreakPacking 1 4 := by
    refine ⟨?_, ?_, ?_, distinctColor_hasNonAdj _, distinctColor_hasNonAdj _⟩
    · rw [binOf_tieBreak_1, binOf_tieBreak_4]; decide
    · rw [tieBreak_weight_1, tieBreak_weight_4]; norm_num
    · rw [binOf_tieBreak_1, resCap_tieBreak_B1, tieBreak_weight_1, tieBreak_weight_4]; norm_num
  have h24 : IsValidSwap swapTieBreakInst swapTieBreakPacking 2 4 := by
    refine ⟨?_, ?_, ?_, distinctColor_hasNonAdj _, distinctColor_hasNonAdj _⟩
    · rw [binOf_tieBreak_2, binOf_tieBreak_4]; decide
    · rw [tieBreak_weight_2, tieBreak_weight_4]; norm_num
    · rw [binOf_tieBreak_2, resCap_tieBreak_B1, tieBreak_weight_2, tieBreak_weight_4]; norm_num
  have hnot04 : ¬ IsImprovingSwap swapTieBreakInst swapTieBreakPacking 0 4 := by
    rintro ⟨hval, _⟩
    exact hval.1 (binOf_tieBreak_0.trans binOf_tieBreak_4.symm)
  have himp02 : IsImprovingSwap swapTieBreakInst swapTieBreakPacking 0 2 := by
    refine ⟨h02, (applySwap_objH_lt_iff h02
      (by rw [tieBreak_weight_0, tieBreak_weight_2]; norm_num)).mpr ?_⟩
    rw [binOf_tieBreak_0, binOf_tieBreak_2, resCap_tieBreak_B0, resCap_tieBreak_B1,
      tieBreak_weight_0, tieBreak_weight_2]
    norm_num
  have himp14 : IsImprovingSwap swapTieBreakInst swapTieBreakPacking 1 4 := by
    refine ⟨h14, (applySwap_objH_lt_iff h14
      (by rw [tieBreak_weight_1, tieBreak_weight_4]; norm_num)).mpr ?_⟩
    rw [binOf_tieBreak_1, binOf_tieBreak_4, resCap_tieBreak_B1, resCap_tieBreak_B0,
      tieBreak_weight_1, tieBreak_weight_4]
    norm_num
  have himp24 : IsImprovingSwap swapTieBreakInst swapTieBreakPacking 2 4 := by
    refine ⟨h24, (applySwap_objH_lt_iff h24
      (by rw [tieBreak_weight_2, tieBreak_weight_4]; norm_num)).mpr ?_⟩
    rw [binOf_tieBreak_2, binOf_tieBreak_4, resCap_tieBreak_B1, resCap_tieBreak_B0,
      tieBreak_weight_2, tieBreak_weight_4]
    norm_num
  have hnot34 : ¬ IsImprovingSwap swapTieBreakInst swapTieBreakPacking 3 4 := by
    rintro ⟨hval, hlt⟩
    have hlt' := (applySwap_objH_lt_iff hval
      (by rw [tieBreak_weight_3, tieBreak_weight_4]; norm_num)).mp hlt
    rw [binOf_tieBreak_3, binOf_tieBreak_4, resCap_tieBreak_B2, resCap_tieBreak_B0,
      tieBreak_weight_3, tieBreak_weight_4] at hlt'
    norm_num at hlt'
  have hres03 : resVec swapTieBreakInst
      (applySwap swapTieBreakInst swapTieBreakPacking 0 3 h03) = [1, 2, 11] := by
    have hp := (applySwap_res_perm_two h03).2
    have he : (swapTieBreakPacking.bins.erase (binOf swapTieBreakPacking 0)).erase
        (binOf swapTieBreakPacking 3) = [{(1 : Fin 5), 2}] := by
      rw [tieBreak_bins, binOf_tieBreak_0, binOf_tieBreak_3]; decide
    rw [he, List.map_singleton, resCap_tieBreak_B1, binOf_tieBreak_0, binOf_tieBreak_3,
      resCap_tieBreak_B0, resCap_tieBreak_B2, tieBreak_weight_0, tieBreak_weight_3] at hp
    norm_num at hp
    exact resVec_eq_of_perm_three (hp.trans (List.Perm.cons 1 (List.Perm.swap (2 : ℝ) 11 [])))
      (by norm_num) (by norm_num)
  have hres02 : resVec swapTieBreakInst
      (applySwap swapTieBreakInst swapTieBreakPacking 0 2 h02) = [1, 6, 7] :=
    tieBreak_resVec_167 h02 (by rw [tieBreak_bins, binOf_tieBreak_0, binOf_tieBreak_2]; decide)
      (by rw [binOf_tieBreak_0, resCap_tieBreak_B0, tieBreak_weight_0, tieBreak_weight_2]; norm_num)
      (by rw [binOf_tieBreak_2, resCap_tieBreak_B1, tieBreak_weight_2, tieBreak_weight_0]; norm_num)
  have hres14 : resVec swapTieBreakInst
      (applySwap swapTieBreakInst swapTieBreakPacking 1 4 h14) = [1, 6, 7] :=
    tieBreak_resVec_167 h14 (by rw [tieBreak_bins, binOf_tieBreak_1, binOf_tieBreak_4]; decide)
      (by rw [binOf_tieBreak_1, resCap_tieBreak_B1, tieBreak_weight_1, tieBreak_weight_4]; norm_num)
      (by rw [binOf_tieBreak_4, resCap_tieBreak_B0, tieBreak_weight_4, tieBreak_weight_1]; norm_num)
  have hres24 : resVec swapTieBreakInst
      (applySwap swapTieBreakInst swapTieBreakPacking 2 4 h24) = [1, 6, 7] :=
    tieBreak_resVec_167 h24 (by rw [tieBreak_bins, binOf_tieBreak_2, binOf_tieBreak_4]; decide)
      (by rw [binOf_tieBreak_2, resCap_tieBreak_B1, tieBreak_weight_2, tieBreak_weight_4]; norm_num)
      (by rw [binOf_tieBreak_4, resCap_tieBreak_B0, tieBreak_weight_4, tieBreak_weight_2]; norm_num)
  have hf0 : swapItemForItem swapTieBreakInst swapTieBreakPacking [0, 3, 1, 2, 4] 0 =
      some (0, 2) := by
    have hst := tieBreak_startIdx_eq_four (i := 0)
      (by rw [binOf_tieBreak_0, resCap_tieBreak_B0, tieBreak_weight_0]; norm_num)
    simp only [swapItemForItem, hst]
    rw [swapItemScanDown_step_skip (idx := 3) (by decide)
      (by change (1 : ℝ) ≠ 6; norm_num) hnot04]
    exact swapItemScanDown_step_imp (idx := 2) (by decide)
      (by change (1 : ℝ) ≠ 5; norm_num) himp02
  have hf3 : swapItemForItem swapTieBreakInst swapTieBreakPacking [0, 3, 1, 2, 4] 3 = none := by
    have hst := tieBreak_startIdx_eq_four (i := 3)
      (by rw [binOf_tieBreak_3, resCap_tieBreak_B2, tieBreak_weight_3]; norm_num)
    simp only [swapItemForItem, hst]
    rw [swapItemScanDown_step_skip (idx := 3) (by decide)
      (by change (5 : ℝ) ≠ 6; norm_num) hnot34]
    exact swapItemScanDown_step_eq (idx := 2) (by decide) rfl
  have hf1 : swapItemForItem swapTieBreakInst swapTieBreakPacking [0, 3, 1, 2, 4] 1 =
      some (1, 4) := by
    have hst := tieBreak_startIdx_eq_four (i := 1)
      (by rw [binOf_tieBreak_1, resCap_tieBreak_B1, tieBreak_weight_1]; norm_num)
    simp only [swapItemForItem, hst]
    exact swapItemScanDown_step_imp (idx := 3) (by decide)
      (by change (5 : ℝ) ≠ 6; norm_num) himp14
  have hf2 : swapItemForItem swapTieBreakInst swapTieBreakPacking [0, 3, 1, 2, 4] 2 =
      some (2, 4) := by
    have hst := tieBreak_startIdx_eq_four (i := 2)
      (by rw [binOf_tieBreak_2, resCap_tieBreak_B1, tieBreak_weight_2]; norm_num)
    simp only [swapItemForItem, hst]
    exact swapItemScanDown_step_imp (idx := 3) (by decide)
      (by change (5 : ℝ) ≠ 6; norm_num) himp24
  have hf4 : swapItemForItem swapTieBreakInst swapTieBreakPacking [0, 3, 1, 2, 4] 4 = none := by
    have hst := tieBreak_startIdx_eq_four (i := 4)
      (by rw [binOf_tieBreak_4, resCap_tieBreak_B0, tieBreak_weight_4]; norm_num)
    simp only [swapItemForItem, hst]
    exact swapItemScanDown_step_eq (idx := 3) (by decide) rfl
  have hrun : swapItemRun swapTieBreakInst swapTieBreakPacking [0, 3, 1, 2, 4] = some (0, 2) := by
    simp only [swapItemRun, List.filterMap_cons, List.filterMap_nil, hf0, hf3, hf1, hf2, hf4,
      bestSwapOfList]
    have hobj02 : swapMoveObj swapTieBreakInst swapTieBreakPacking (0, 2) =
        toLex (3, ([1, 6, 7] : List ℝ)) := by
      rw [swapMoveObj_of_valid h02, objH_def, applySwap_bins_length, hres02]; rfl
    have hobj14 : swapMoveObj swapTieBreakInst swapTieBreakPacking (1, 4) =
        toLex (3, ([1, 6, 7] : List ℝ)) := by
      rw [swapMoveObj_of_valid h14, objH_def, applySwap_bins_length, hres14]; rfl
    have hobj24 : swapMoveObj swapTieBreakInst swapTieBreakPacking (2, 4) =
        toLex (3, ([1, 6, 7] : List ℝ)) := by
      rw [swapMoveObj_of_valid h24, objH_def, applySwap_bins_length, hres24]; rfl
    simp [hobj02, hobj14, hobj24]
  refine ⟨hperm, hord, h03, 0, 2, h02, hrun, hres02, hres03, ?_⟩
  rw [objH_lt_iff_of_length_eq (by simp), hres03, hres02]
  exact List.Lex.cons (List.Lex.rel (by norm_num))

end TieBreakingCounterexample

end Papers.arxiv_2310_04471
