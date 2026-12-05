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

public import Papers.arxiv_2310_04471.SwapAndMove

import Mathlib.Tactic.Linarith

/-!
# Swap-and-Move Scan Algorithm, Case-1 `prev` Repair, and `O(|B_max|)` Step Bound

Formalization of the scanning loop, constrained-optimality proof, and repaired `O(|B_max|)`
color-keyed search (`prevByColor`) for Section 6.2.4 (Algorithm 6, `alg:SwapAndMove`,
`sn-article.tex:403-462`) of da Silva, Borges, and Schouery, *Fast Neighborhood Search Heuristics
for the Colored Bin Packing Problem* (`arXiv:2310.04471v1`), verified under standard Lean axioms
(the parameterized Case-1 counterexample family `nonTightPrevInst` / `nonTightPrevPacking`
resides in `SwapAndMoveErratum.lean`):

1. **Literal Algorithm 6 (`alg:SwapAndMove`)**: `swapAndMoveScan`, `swapAndMoveCandidates`,
   `swapAndMoveAlg`, `bestSwapAndMovePacking`, `swapAndMoveAlg_correct`, and
   `bestSwapAndMovePacking_improving`.
2. **Repaired `prevByColor` search and `O(|B_max|)` step bound**: `swapAndMoveCandidatesByColor`,
   `swapAndMoveAlgByColor`, `bestSwapAndMovePackingByColor`, `swapAndMoveScanByColor_fst_eq`,
   `swapAndMoveAlgByColor_correct`, `swapAndMoveAlgByColor_eq_alg`,
   `swapAndMoveScanByColor_steps_le`, and `swapAndMoveByColor_totalSteps_le`.

## Source correspondence

- `sn-article.tex:403-462` (Section 6.2.4, Algorithm 6 `\label{alg:SwapAndMove}`):
  scanning loop, optimality proof, and repaired item-color-keyed search (see
  `SwapAndMoveErratum.lean` for the Case-1 counterexample to the literal `prev` table).

## Formalization Notes

In `sn-article.tex:410-412, 428`, the DP table `prev` keys on `tight(B(I'[i]))` and skips only
runs of equal non-empty tight bin colors. When items of color `t_i` belong to non-tight bins of
size `2`, `prev[l] = l - 1` throughout that block and the scan performs linear steps, exceeding
`O(log |I'| + |B_max|)` (proved in `SwapAndMoveErratum.lean`). Keying `prev` directly by item
color (`swapAndMovePrevByColor`) restores the `O(|B_max|)` per-swap scan bound
(`swapAndMoveScanByColor_steps_le`) while returning the exact same candidate item
(`swapAndMoveScanByColor_fst_eq`).
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section SwapAndMoveAlgorithm

variable {ι κ : Type*} [Fintype ι]

private lemma list_getD_eq_getElem_nat (l : List ℕ) {i : ℕ} (h : i < l.length) :
    l.getD i 0 = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private lemma list_getElem_congr {α : Type*} {L : List α} {a b : ℕ}
    (h : a = b) (hb : b < L.length) : L[a]'(h ▸ hb) = L[b]'hb := by subst h; rfl

private noncomputable def swapAndMovePick (inst : CBPPInstance ι κ)
    (items' : List ι) (prev : List ℕ) (ti : Option κ) (l₁ : ℕ) : ℕ := by
  classical
  exact if h1 : 1 ≤ l₁ ∧ l₁ ≤ items'.length then
    if ti = some (inst.color (items'[l₁ - 1]'(by omega))) then prev.getD l₁ 0 else l₁
  else 0

private noncomputable def swapAndMoveNextIdx [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items' : List ι) (prev : List ℕ) (i j : ι)
    (ti : Option κ) (l : ℕ) : ℕ := by
  classical
  exact if hl : 1 ≤ l ∧ l ≤ items'.length then
    let x := items'[l - 1]'(by omega)
    swapAndMovePick inst items' prev ti
      (if binOf S x = binOf S i ∨ binOf S x = binOf S j then l - 1 else l)
  else 0

private noncomputable def swapAndMoveHit [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items' : List ι) (i j : ι) (r : ℕ) : Option ι := by
  classical
  exact if h : 1 ≤ r ∧ r ≤ items'.length then
    if IsValidSwapAndMove inst S i j (items'[r - 1]'(by omega)) then
      some (items'[r - 1]'(by omega))
    else none
  else none

private lemma swapAndMoveHit_eq_some_iff [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {i j : ι} {r : ℕ} {k : ι} :
    swapAndMoveHit inst S items' i j r = some k ↔ ∃ h : 1 ≤ r ∧ r ≤ items'.length,
      k = items'[r - 1]'(by omega) ∧ IsValidSwapAndMove inst S i j k := by
  classical
  rw [swapAndMoveHit]; split_ifs with hr hv
  · rw [Option.some.injEq]
    exact ⟨fun h ↦ ⟨hr, h.symm, h ▸ hv⟩, fun ⟨_, heq, _⟩ ↦ heq.symm⟩
  · exact ⟨fun h ↦ by simp at h, fun ⟨_, heq, hvk⟩ ↦ absurd (heq ▸ hvk) hv⟩
  · exact ⟨fun h ↦ by simp at h, fun ⟨hr', _⟩ ↦ absurd hr' hr⟩

private lemma swapAndMoveHit_eq_none_iff [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {i j : ι} {r : ℕ} :
    swapAndMoveHit inst S items' i j r = none ↔ ∀ h : 1 ≤ r ∧ r ≤ items'.length,
      ¬ IsValidSwapAndMove inst S i j (items'[r - 1]'(by omega)) := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact ⟨fun hn hr hv ↦ hn _ (swapAndMoveHit_eq_some_iff.mpr ⟨hr, rfl, hv⟩),
    fun hno k hk ↦ by rcases swapAndMoveHit_eq_some_iff.mp hk with ⟨hr, rfl, hv⟩; exact hno hr hv⟩

/-- Inner scanning loop of the Swap-and-Move algorithm starting at 1-based index `l`,
returning `(chosen k?, loopSteps)`. -/
noncomputable def swapAndMoveScan [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items' : List ι) (prev : List ℕ) (i j : ι)
    (ti : Option κ) (l : ℕ) : Option ι × ℕ := by
  classical
  exact if h_in : 1 ≤ l ∧ l ≤ items'.length then
    let l₂ := swapAndMoveNextIdx inst S items' prev i j ti l
    match swapAndMoveHit inst S items' i j l₂ with
    | some k => (some k, 1)
    | none => if hl : l₂ < l then
        let res := swapAndMoveScan inst S items' prev i j ti l₂
        (res.1, res.2 + 1)
      else (none, 1)
  else (none, 0)
termination_by l

/-- Out-of-range characterization of `swapAndMoveScan`. -/
theorem swapAndMoveScan_of_not_mem [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items' : List ι) (prev : List ℕ) (i j : ι) (ti : Option κ) {l : ℕ}
    (h : ¬ (1 ≤ l ∧ l ≤ items'.length)) :
    swapAndMoveScan inst S items' prev i j ti l = (none, 0) := by
  rw [swapAndMoveScan, dite_eq_right h]

/-- Base value `swapAndMoveScan ... 0 = (none, 0)`. -/
@[simp] theorem swapAndMoveScan_zero [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items' : List ι) (prev : List ℕ) (i j : ι) (ti : Option κ) :
    swapAndMoveScan inst S items' prev i j ti 0 = (none, 0) :=
  swapAndMoveScan_of_not_mem inst S items' prev i j ti (by omega)

private lemma swapAndMoveNextIdx_eq [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items' : List ι) (prev : List ℕ) (i j : ι) (ti : Option κ)
    {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length) :
    swapAndMoveNextIdx inst S items' prev i j ti l =
      (by
        classical
        exact let x := items'[l - 1]'(by omega)
          let l₁ := if binOf S x = binOf S i ∨ binOf S x = binOf S j then l - 1 else l
          if h1 : 1 ≤ l₁ ∧ l₁ ≤ items'.length then
            if ti = some (inst.color (items'[l₁ - 1]'(by omega))) then prev.getD l₁ 0 else l₁
          else 0) := by
  classical
  rw [swapAndMoveNextIdx, dite_eq_left ⟨hl1, hll⟩]; rfl

private lemma swapAndMoveNextIdx_eq_of_bin [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {prev : List ℕ} {i j : ι} {ti : Option κ}
    {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length)
    (hbin : binOf S (items'[l - 1]'(by omega)) = binOf S i ∨
      binOf S (items'[l - 1]'(by omega)) = binOf S j) :
    swapAndMoveNextIdx inst S items' prev i j ti l =
      (by
        classical
        exact if h1 : 1 ≤ l - 1 ∧ l - 1 ≤ items'.length then
          if ti = some (inst.color (items'[l - 1 - 1]'(by omega))) then
            prev.getD (l - 1) 0
          else l - 1
        else 0) := by
  classical
  rw [swapAndMoveNextIdx, dite_eq_left ⟨hl1, hll⟩]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hbin h, swapAndMovePick]

private lemma swapAndMoveNextIdx_eq_of_not_bin [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {prev : List ℕ} {i j : ι} {ti : Option κ}
    {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length)
    (hbin : ¬ (binOf S (items'[l - 1]'(by omega)) = binOf S i ∨
      binOf S (items'[l - 1]'(by omega)) = binOf S j)) :
    swapAndMoveNextIdx inst S items' prev i j ti l =
      (by
        classical
        exact if ti = some (inst.color (items'[l - 1]'(by omega))) then prev.getD l 0 else l) := by
  classical
  rw [swapAndMoveNextIdx, dite_eq_left ⟨hl1, hll⟩]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbin, swapAndMovePick, dite_eq_left ⟨hl1, hll⟩]

private lemma swapAndMoveNextIdx_eq_prev [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {prev : List ℕ} {i j : ι} {ti : Option κ}
    {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length)
    (hbi : binOf S (items'[l - 1]'(by omega)) ≠ binOf S i)
    (hbj : binOf S (items'[l - 1]'(by omega)) ≠ binOf S j)
    (hcol : ti = some (inst.color (items'[l - 1]'(by omega)))) :
    swapAndMoveNextIdx inst S items' prev i j ti l = prev.getD l 0 := by
  classical
  rw [swapAndMoveNextIdx_eq_of_not_bin hl1 hll (not_or.mpr ⟨hbi, hbj⟩),
    ite_eq_left_iff.mpr fun h ↦ absurd hcol h]

/-- One-step recurrence for `swapAndMoveScan` at an active index `1 ≤ l ≤ items'.length`. -/
theorem swapAndMoveScan_step [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (items' : List ι) (prev : List ℕ) (i j : ι) (ti : Option κ) {l : ℕ}
    (hl1 : 1 ≤ l) (hll : l ≤ items'.length) :
    swapAndMoveScan inst S items' prev i j ti l =
      (by
        classical
        exact let x := items'[l - 1]'(by omega)
          let l₁ := if binOf S x = binOf S i ∨ binOf S x = binOf S j then l - 1 else l
          let l₂ := if h1 : 1 ≤ l₁ ∧ l₁ ≤ items'.length then
            if ti = some (inst.color (items'[l₁ - 1]'(by omega))) then prev.getD l₁ 0 else l₁
            else 0
          if h2 : 1 ≤ l₂ ∧ l₂ ≤ items'.length then
            if IsValidSwapAndMove inst S i j (items'[l₂ - 1]'(by omega)) then
              (some (items'[l₂ - 1]'(by omega)), 1)
            else if l₂ < l then ((swapAndMoveScan inst S items' prev i j ti l₂).1,
               (swapAndMoveScan inst S items' prev i j ti l₂).2 + 1)
            else (none, 1)
          else if l₂ < l then ((swapAndMoveScan inst S items' prev i j ti l₂).1,
             (swapAndMoveScan inst S items' prev i j ti l₂).2 + 1)
          else (none, 1)) := by
  classical
  rw [swapAndMoveScan, dite_eq_left ⟨hl1, hll⟩, swapAndMoveNextIdx_eq inst S items' prev i j ti
    hl1 hll]; dsimp only
  set l₁ := if binOf S (items'[l - 1]'(by omega)) = binOf S i ∨
      binOf S (items'[l - 1]'(by omega)) = binOf S j then l - 1 else l
  set l₂ := if h1 : 1 ≤ l₁ ∧ l₁ ≤ items'.length then
      if ti = some (inst.color (items'[l₁ - 1]'(by omega))) then prev.getD l₁ 0 else l₁ else 0
  by_cases h2 : 1 ≤ l₂ ∧ l₂ ≤ items'.length
  · rw [dite_eq_left h2]; by_cases hv : IsValidSwapAndMove inst S i j (items'[l₂ - 1]'(by omega))
    · rw [swapAndMoveHit_eq_some_iff.mpr ⟨h2, rfl, hv⟩, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    · rw [swapAndMoveHit_eq_none_iff.mpr fun _ ↦ hv, ite_eq_right_iff.mpr fun h ↦ absurd h hv]
      dsimp only; split_ifs <;> rfl
  · rw [dite_eq_right h2, swapAndMoveHit_eq_none_iff.mpr fun h2' ↦ absurd h2' h2]
    dsimp only; split_ifs <;> rfl

private lemma swapAndMoveScan_step_hit [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {prev : List ℕ} {i j : ι} {ti : Option κ}
    {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length)
    {l₂ : ℕ} (hl₂ : l₂ = swapAndMoveNextIdx inst S items' prev i j ti l)
    (h2 : 1 ≤ l₂ ∧ l₂ ≤ items'.length)
    (hv : IsValidSwapAndMove inst S i j (items'[l₂ - 1]'(by omega))) :
    (swapAndMoveScan inst S items' prev i j ti l).2 = 1 := by
  rw [swapAndMoveScan, dite_eq_left ⟨hl1, hll⟩]; dsimp only
  rw [← hl₂, swapAndMoveHit_eq_some_iff.mpr ⟨h2, rfl, hv⟩]

private lemma swapAndMoveScan_step_skip [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {prev : List ℕ} {i j : ι} {ti : Option κ}
    {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length)
    {l₂ : ℕ} (hl₂ : l₂ = swapAndMoveNextIdx inst S items' prev i j ti l) (hlt : l₂ < l)
    (hnv : ∀ h2 : 1 ≤ l₂ ∧ l₂ ≤ items'.length,
      ¬ IsValidSwapAndMove inst S i j (items'[l₂ - 1]'(by omega))) :
    (swapAndMoveScan inst S items' prev i j ti l).2 =
      (swapAndMoveScan inst S items' prev i j ti l₂).2 + 1 := by
  rw [swapAndMoveScan, dite_eq_left ⟨hl1, hll⟩]; dsimp only
  rw [← hl₂, swapAndMoveHit_eq_none_iff.mpr hnv]; dsimp only; rw [dite_eq_left hlt]

private def PrevJumpSpec (inst : CBPPInstance ι κ) (items' : List ι) (prev : List ℕ) : Prop :=
  (∀ l : ℕ, 1 ≤ l → l ≤ items'.length → prev.getD l 0 < l) ∧
  (∀ (l m : ℕ) (hl1 : 1 ≤ l) (hll : l ≤ items'.length) (hm1 : prev.getD l 0 < m) (hm2 : m ≤ l),
    inst.color (items'[m - 1]'(by omega)) = inst.color (items'[l - 1]'(by omega)))

private lemma swapAndMovePrevTight_prevJumpSpec [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) {items' : List ι}
    (hrem : ∀ x ∈ items', ((binOf S x).erase x).HasNonAdjColorPerm inst.color) :
    PrevJumpSpec inst items' (swapAndMovePrevTight inst S items') := by
  classical
  refine ⟨fun l hl1 hll ↦ ?_, fun l m hl1 hll hm1 hm2 ↦ ?_⟩
  · rw [list_getD_eq_getElem_nat _ (by simp; omega)]; exact swapAndMovePrevTight_lt inst S _ hl1 hll
  · rw [list_getD_eq_getElem_nat _ (by simp; omega)] at hm1
    rcases eq_or_lt_of_le hl1 with rfl | hl2
    · rw [swapAndMovePrevTight_one inst S hll] at hm1; obtain rfl : m = 1 := (by omega); rfl
    · cases ht : (binOf S (items'[l - 1]'(by omega))).tightColor inst.color with
      | none =>
        have hs := swapAndMovePrevTight_succ inst S hl2 hll
        dsimp only at hs; rw [ht, ite_eq_right_iff.mpr fun h ↦ by simp at h] at hs
        rw [hs] at hm1; obtain rfl : m = l := (by omega); rfl
      | some _ =>
        have htm := swapAndMovePrevTight_skip_tight inst S items' hl1 hll ht hm1 hm2
        exact (removable_color_eq_tightColor (hrem _ (List.getElem_mem _)) htm).trans
          (removable_color_eq_tightColor (hrem _ (List.getElem_mem _)) ht).symm

private lemma swapAndMoveNextIdx_le [DecidableEq ι] {inst : CBPPInstance ι κ}
    (S : CBPPPacking inst) {items' : List ι} {prev : List ℕ} (i j : ι) (ti : Option κ)
    (hprev : PrevJumpSpec inst items' prev) {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length) :
    swapAndMoveNextIdx inst S items' prev i j ti l ≤ l := by
  classical
  by_cases hbin : binOf S (items'[l - 1]'(by omega)) = binOf S i ∨
      binOf S (items'[l - 1]'(by omega)) = binOf S j
  · rw [swapAndMoveNextIdx_eq_of_bin hl1 hll hbin]; split_ifs with h1 _
    · exact le_trans (le_of_lt (hprev.1 _ h1.1 h1.2)) (by omega)
    · omega
    · omega
  · rw [swapAndMoveNextIdx_eq_of_not_bin hl1 hll hbin]; split_ifs
    · exact le_of_lt (hprev.1 _ hl1 hll)
    · rfl

private lemma swapAndMoveNextIdx_no_skip [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {prev : List ℕ} {i j : ι} {ti : Option κ}
    (hswap : IsValidSwapSym inst S i j) (hprev : PrevJumpSpec inst items' prev)
    (hti : ti = (insert j ((binOf S i).erase i)).tightColor inst.color)
    {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length)
    {m : ℕ} (hm1 : swapAndMoveNextIdx inst S items' prev i j ti l < m) (hm2 : m ≤ l) :
    ¬ IsValidSwapAndMove inst S i j (items'[m - 1]'(by omega)) := by
  classical
  intro hv; have hvi := (isValidSwapAndMove_iff inst S i j (items'[m - 1]'(by omega))).mp hv
  have hcol_m := (swapBin_insert_hasNonAdj_iff hswap hvi.2.1 hvi.2.2.1).mp hvi.2.2.2.2.2.2.1
  by_cases hbin : binOf S (items'[l - 1]'(by omega)) = binOf S i ∨
      binOf S (items'[l - 1]'(by omega)) = binOf S j
  · rw [swapAndMoveNextIdx_eq_of_bin hl1 hll hbin] at hm1
    have hm_le : m ≤ l - 1 := by
      by_cases hml : m = l
      · subst hml; rcases hbin with hi | hj <;> [exact absurd hi hvi.2.1; exact absurd hj hvi.2.2.1]
      · omega
    by_cases h1 : 1 ≤ l - 1 ∧ l - 1 ≤ items'.length
    · rw [dite_eq_left h1] at hm1
      by_cases hcol : ti = some (inst.color (items'[l - 1 - 1]'(by omega)))
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcol h] at hm1
        exact hcol_m (hti ▸ hcol.trans (congrArg some (hprev.2 (l - 1) m h1.1 h1.2 hm1 hm_le).symm))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcol] at hm1; omega
    · rw [dite_eq_right h1] at hm1; omega
  · rw [swapAndMoveNextIdx_eq_of_not_bin hl1 hll hbin] at hm1
    by_cases hcol : ti = some (inst.color (items'[l - 1]'(by omega)))
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcol h] at hm1
      exact hcol_m (hti ▸ hcol.trans (congrArg some (hprev.2 l m hl1 hll hm1 hm2).symm))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcol] at hm1; omega

private lemma swapAndMoveNextIdx_lt_or_hit [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {prev : List ℕ} {i j : ι} {ti : Option κ}
    (hswap : IsValidSwapSym inst S i j)
    (hrem : ∀ x ∈ items', ((binOf S x).erase x).HasNonAdjColorPerm inst.color)
    (hprev : PrevJumpSpec inst items' prev)
    (hti : ti = (insert j ((binOf S i).erase i)).tightColor inst.color)
    {l : ℕ} (hl1 : 1 ≤ l) (hll : l ≤ items'.length)
    (hcap : 0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
      inst.weight (items'[l - 1]'(by omega))) :
    swapAndMoveNextIdx inst S items' prev i j ti l < l ∨
      ∃ k, swapAndMoveHit inst S items' i j (swapAndMoveNextIdx inst S items' prev i j ti l) =
        some k := by
  classical
  rcases lt_or_eq_of_le (swapAndMoveNextIdx_le S i j ti hprev hl1 hll) with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨items'[l - 1]'(by omega), ?_⟩
    rw [heq]; refine swapAndMoveHit_eq_some_iff.mpr ⟨⟨hl1, hll⟩, rfl, ?_⟩
    have hbin : ¬ (binOf S (items'[l - 1]'(by omega)) = binOf S i ∨
        binOf S (items'[l - 1]'(by omega)) = binOf S j) := fun hmem ↦ by
      rw [swapAndMoveNextIdx_eq_of_bin hl1 hll hmem] at heq
      split_ifs at heq with h1 _ <;> [have := hprev.1 _ h1.1 h1.2; skip; skip] <;> omega
    rw [swapAndMoveNextIdx_eq_of_not_bin hl1 hll hbin] at heq
    have hcol : ti ≠ some (inst.color (items'[l - 1]'(by omega))) := fun hceq ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hceq h] at heq
      have := hprev.1 l hl1 hll; omega
    have hnb := not_or.mp hbin
    exact isValidSwapAndMove_of_isValidSwapSym hswap hnb.1 hnb.2 hcap
      ((swapBin_insert_hasNonAdj_iff hswap hnb.1 hnb.2).mpr (hti ▸ hcol))
      (hrem _ (List.getElem_mem _))

private lemma swapAndMoveScan_sound [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {prev : List ℕ} {i j : ι} {ti : Option κ}
    (l : ℕ) {k : ι} (h : (swapAndMoveScan inst S items' prev i j ti l).1 = some k) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ items'.length),
      k = items'[r - 1]'(by omega) ∧ IsValidSwapAndMove inst S i j k := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases hin : 1 ≤ l ∧ l ≤ items'.length
    · rw [swapAndMoveScan, dite_eq_left hin] at h; dsimp only at h
      cases hhit : swapAndMoveHit inst S items' i j
          (swapAndMoveNextIdx inst S items' prev i j ti l) with
      | some _ =>
        rw [hhit] at h; cases Option.some.inj h
        rcases swapAndMoveHit_eq_some_iff.mp hhit with ⟨hr, heq, hv⟩; exact ⟨_, hr.1, hr.2, heq, hv⟩
      | none =>
        rw [hhit] at h; dsimp only at h
        by_cases hl : swapAndMoveNextIdx inst S items' prev i j ti l < l
        · rw [dite_eq_left hl] at h; exact ih _ hl h
        · rw [dite_eq_right hl] at h; simp at h
    · rw [swapAndMoveScan, dite_eq_right hin] at h; simp at h

private lemma swapAndMoveScan_spec_of_prevJumpSpec [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {prev : List ℕ} {i j : ι} {ti : Option κ}
    (hswap : IsValidSwapSym inst S i j)
    (hrem : ∀ x ∈ items', ((binOf S x).erase x).HasNonAdjColorPerm inst.color)
    (hprev : PrevJumpSpec inst items' prev)
    (hti : ti = (insert j ((binOf S i).erase i)).tightColor inst.color)
    (l : ℕ) (hl_le : l ≤ items'.length)
    (hcap : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ l),
      0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
        inst.weight (items'[r - 1]'(by omega))) :
    (∀ k, (swapAndMoveScan inst S items' prev i j ti l).1 = some k →
      ∃ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ l), k = items'[r - 1]'(by omega) ∧
        IsValidSwapAndMove inst S i j k ∧ ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ l),
          IsValidSwapAndMove inst S i j (items'[m - 1]'(by omega)) → m ≤ r) ∧
    (∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ l),
      IsValidSwapAndMove inst S i j (items'[m - 1]'(by omega)) →
      ∃ k, (swapAndMoveScan inst S items' prev i j ti l).1 = some k) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases hl1 : 1 ≤ l
    · set l₂ := swapAndMoveNextIdx inst S items' prev i j ti l
      have hl₂_le := swapAndMoveNextIdx_le S i j ti hprev hl1 hl_le
      cases hhit : swapAndMoveHit inst S items' i j l₂ with
      | some k' =>
        have hscan : (swapAndMoveScan inst S items' prev i j ti l).1 = some k' := by
          rw [swapAndMoveScan, dite_eq_left ⟨hl1, hl_le⟩]; simp [l₂, hhit]
        rcases swapAndMoveHit_eq_some_iff.mp hhit with ⟨hl₂_in, hk', hv'⟩
        refine ⟨fun k hk ↦ ?_, fun _ _ _ _ ↦ ⟨k', hscan⟩⟩
        rw [hscan] at hk; obtain rfl : k' = k := Option.some.inj hk
        exact ⟨l₂, hl₂_in.1, hl₂_le, hk', hv', fun m _ hm2 hvm ↦ by_contra fun hlt ↦
          swapAndMoveNextIdx_no_skip hswap hprev hti hl1 hl_le (Nat.lt_of_not_ge hlt) hm2 hvm⟩
      | none =>
        have hlt_l₂ : l₂ < l := by
          rcases swapAndMoveNextIdx_lt_or_hit hswap hrem hprev hti hl1 hl_le
              (hcap l hl1 le_rfl) with hlt | ⟨_, hk⟩
          · exact hlt
          · rw [hhit] at hk; simp at hk
        have hscan : (swapAndMoveScan inst S items' prev i j ti l).1 =
            (swapAndMoveScan inst S items' prev i j ti l₂).1 := by
          rw [swapAndMoveScan, dite_eq_left ⟨hl1, hl_le⟩]; dsimp only
          rw [show swapAndMoveHit inst S items' i j l₂ = none from hhit]
          dsimp only; rw [dite_eq_left hlt_l₂]
        have ih' := ih l₂ hlt_l₂ (le_trans hl₂_le hl_le) fun r hr1 hr2 ↦
          hcap r hr1 (le_trans hr2 hl₂_le)
        have hle_l₂ : ∀ (m : ℕ) (_ : 1 ≤ m) (hm2 : m ≤ l),
            IsValidSwapAndMove inst S i j (items'[m - 1]'(by omega)) → m ≤ l₂ := fun _ _ hm2 hvm ↦
          by_contra fun hgt ↦ swapAndMoveNextIdx_no_skip hswap hprev hti hl1 hl_le
            (Nat.lt_of_not_ge hgt) hm2 hvm
        refine ⟨fun k hk ↦ ?_, fun m hm1 hm2 hvm ↦ ?_⟩
        · rw [hscan] at hk; obtain ⟨r, hr1, hr2, hkr, hv, hmax⟩ := ih'.1 k hk
          exact ⟨r, hr1, le_trans hr2 hl₂_le, hkr, hv, fun m hm1 hm2 hvm ↦
            hmax m hm1 (hle_l₂ m hm1 hm2 hvm) hvm⟩
        · simpa only [hscan] using ih'.2 m hm1 (hle_l₂ m hm1 hm2 hvm) hvm
    · obtain rfl : l = 0 := (by omega); simp only [swapAndMoveScan_zero]
      exact ⟨fun k hk ↦ by simp at hk, fun m hm1 hm2 _ ↦ by omega⟩

private lemma swapAndMoveScan_fst_eq_of_prevJumpSpec [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {prev₁ prev₂ : List ℕ} {i j : ι} {ti : Option κ}
    (hswap : IsValidSwapSym inst S i j)
    (hrem : ∀ x ∈ items', ((binOf S x).erase x).HasNonAdjColorPerm inst.color)
    (hp₁ : PrevJumpSpec inst items' prev₁) (hp₂ : PrevJumpSpec inst items' prev₂)
    (hti : ti = (insert j ((binOf S i).erase i)).tightColor inst.color)
    (l : ℕ) (hl_le : l ≤ items'.length)
    (hcap : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ l),
      0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
        inst.weight (items'[r - 1]'(by omega))) :
    (swapAndMoveScan inst S items' prev₁ i j ti l).1 =
      (swapAndMoveScan inst S items' prev₂ i j ti l).1 := by
  have h1 := swapAndMoveScan_spec_of_prevJumpSpec hswap hrem hp₁ hti l hl_le hcap
  have h2 := swapAndMoveScan_spec_of_prevJumpSpec hswap hrem hp₂ hti l hl_le hcap
  cases hres1 : (swapAndMoveScan inst S items' prev₁ i j ti l).1 with
  | none =>
    cases hres2 : (swapAndMoveScan inst S items' prev₂ i j ti l).1 with
    | none => rfl
    | some k₂ =>
      obtain ⟨r₂, hr1, hr2, hkr₂, hv₂, _⟩ := h2.1 k₂ hres2
      obtain ⟨_, hk₁⟩ := h1.2 r₂ hr1 hr2 (hkr₂ ▸ hv₂); rw [hres1] at hk₁; simp at hk₁
  | some k₁ =>
    obtain ⟨r₁, hr1, hr2, hkr₁, hv₁, hmax₁⟩ := h1.1 k₁ hres1
    obtain ⟨k₂, hk₂⟩ := h2.2 r₁ hr1 hr2 (hkr₁ ▸ hv₁)
    obtain ⟨r₂, hr2_1, hr2_2, hkr₂, hv₂, hmax₂⟩ := h2.1 k₂ hk₂
    have heq := le_antisymm (hmax₂ r₁ hr1 hr2 (hkr₁ ▸ hv₁)) (hmax₁ r₂ hr2_1 hr2_2 (hkr₂ ▸ hv₂))
    rw [hk₂, hkr₁, hkr₂]; congr 2; exact congrArg (· - 1) heq

/-- Objective `objH` of a Swap-and-Move triple `(i, j, k)` (defaulting to `objH inst S` when
invalid). -/
noncomputable def swapAndMoveObj [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (t : ι × ι × ι) : ℕ ×ₗ List ℝ := by
  classical
  exact if h : IsValidSwapAndMove inst S t.1 t.2.1 t.2.2 then
    objH inst (applySwapAndMove inst S t.1 t.2.1 t.2.2 h) else objH inst S

/-- Definitional formula for `swapAndMoveObj`. -/
theorem swapAndMoveObj_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (t : ι × ι × ι) :
    swapAndMoveObj inst S t =
      (by
        classical
        exact if h : IsValidSwapAndMove inst S t.1 t.2.1 t.2.2 then
          objH inst (applySwapAndMove inst S t.1 t.2.1 t.2.2 h) else objH inst S) := by
  rw [swapAndMoveObj]

/-- Evaluation of `swapAndMoveObj` on a valid Swap-and-Move triple `(i, j, k)`. -/
theorem swapAndMoveObj_of_valid [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j k : ι} (h : IsValidSwapAndMove inst S i j k) :
    swapAndMoveObj inst S (i, j, k) = objH inst (applySwapAndMove inst S i j k h) := by
  classical
  rw [swapAndMoveObj, dite_eq_left h]

private noncomputable def bestSwapAndMoveOfList [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : List (ι × ι × ι) → Option (ι × ι × ι)
  | [] => none
  | t :: ts => match bestSwapAndMoveOfList inst S ts with
    | none => some t
    | some r => by
      classical exact if swapAndMoveObj inst S t ≤ swapAndMoveObj inst S r then some t else some r

private lemma bestSwapAndMoveOfList_eq_none_iff [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : ∀ L : List (ι × ι × ι), bestSwapAndMoveOfList inst S L = none ↔ L = []
  | [] => by simp [bestSwapAndMoveOfList]
  | _ :: ts => by
    simp only [bestSwapAndMoveOfList, List.cons_ne_nil, iff_false]
    cases bestSwapAndMoveOfList inst S ts <;> [simp; (classical dsimp only; split_ifs <;> simp)]

private lemma bestSwapAndMoveOfList_mem [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} :
    ∀ {L : List (ι × ι × ι)} {t : ι × ι × ι}, bestSwapAndMoveOfList inst S L = some t → t ∈ L
  | [], _, h => by simp [bestSwapAndMoveOfList] at h
  | _ :: as, t, h => by
    simp only [bestSwapAndMoveOfList] at h
    cases hb : bestSwapAndMoveOfList inst S as with
    | none => rw [hb] at h; exact (Option.some.inj h) ▸ List.mem_cons_self
    | some _ =>
      rw [hb] at h; classical dsimp only at h; split_ifs at h
      · exact (Option.some.inj h) ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (bestSwapAndMoveOfList_mem ((Option.some.inj h) ▸ hb))

private lemma bestSwapAndMoveOfList_le [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} :
    ∀ {L : List (ι × ι × ι)} {t : ι × ι × ι}, bestSwapAndMoveOfList inst S L = some t →
      ∀ q ∈ L, swapAndMoveObj inst S t ≤ swapAndMoveObj inst S q
  | [], _, h => by simp [bestSwapAndMoveOfList] at h
  | a :: as, t, h => by
    simp only [bestSwapAndMoveOfList] at h
    cases hb : bestSwapAndMoveOfList inst S as with
    | none =>
      rw [hb] at h; obtain rfl : a = t := Option.some.inj h
      rw [(bestSwapAndMoveOfList_eq_none_iff inst S as).mp hb]
      rintro q hq; rw [List.mem_singleton.mp hq]
    | some _ =>
      rw [hb] at h; have hr := bestSwapAndMoveOfList_le hb; classical dsimp only at h
      split_ifs at h with hle
      · obtain rfl : a = t := Option.some.inj h
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        exacts [le_rfl, hle.trans (hr q hq')]
      · obtain rfl : _ = t := Option.some.inj h
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        exacts [le_of_lt (lt_of_not_ge hle), hr q hq']

private noncomputable def swapAndMoveCandidatesWith [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) (prev : List ℕ) : List (ι × ι × ι) := by
  classical
  exact let items' := swapAndMoveRemovable inst S items
    items.flatMap fun i ↦ items.filterMap fun j ↦
      if IsValidSwapSym inst S i j then
        (swapAndMoveScan inst S items' prev i j
          ((insert j ((binOf S i).erase i)).tightColor inst.color)
          (swapAndMoveStartIdx inst S items' i j)).1.map fun k ↦ (i, j, k)
      else none

private lemma mem_swapAndMoveCandidatesWith_iff [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items : List ι} (hperm : items.Perm Finset.univ.toList)
    (prev : List ℕ) (t : ι × ι × ι) :
    t ∈ swapAndMoveCandidatesWith inst S items prev ↔ IsValidSwapSym inst S t.1 t.2.1 ∧
      (swapAndMoveScan inst S (swapAndMoveRemovable inst S items) prev t.1 t.2.1
        ((insert t.2.1 ((binOf S t.1).erase t.1)).tightColor inst.color)
        (swapAndMoveStartIdx inst S (swapAndMoveRemovable inst S items) t.1 t.2.1)).1 =
        some t.2.2 := by
  classical
  have hall : ∀ x : ι, x ∈ items := fun x ↦ hperm.mem_iff.mpr (by simp)
  rcases t with ⟨i, j, k⟩
  rw [swapAndMoveCandidatesWith]; simp only [List.mem_flatMap, List.mem_filterMap]
  refine ⟨fun ⟨_, _, _, _, hj⟩ ↦ ?_, fun ⟨hsw, hk⟩ ↦ ⟨i, hall i, j, hall j, ?_⟩⟩
  · split_ifs at hj with hsw
    rcases Option.map_eq_some_iff.mp hj with ⟨_, hk, hteq⟩; cases hteq; exact ⟨hsw, hk⟩
  · simp only [hsw, ite_true]; exact Option.map_eq_some_iff.mpr ⟨k, hk, rfl⟩

private lemma bestSwapAndMoveOfList_cand_scan [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items : List ι} (hperm : items.Perm Finset.univ.toList)
    {prev : List ℕ} {i j k : ι}
    (halg : bestSwapAndMoveOfList inst S (swapAndMoveCandidatesWith inst S items prev) =
      some (i, j, k)) :
    (swapAndMoveScan inst S (swapAndMoveRemovable inst S items) prev i j
      ((insert j ((binOf S i).erase i)).tightColor inst.color)
      (swapAndMoveStartIdx inst S (swapAndMoveRemovable inst S items) i j)).1 = some k :=
  ((mem_swapAndMoveCandidatesWith_iff hperm prev (i, j, k)).mp (bestSwapAndMoveOfList_mem halg)).2

private def SwapAndMoveScanOptProp [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) (prev : List ℕ) : Prop :=
  ∀ i j : ι, IsValidSwapSym inst S i j →
    let items' := swapAndMoveRemovable inst S items
    let l := swapAndMoveStartIdx inst S items' i j
    let ti := (insert j ((binOf S i).erase i)).tightColor inst.color
    ((swapAndMoveScan inst S items' prev i j ti l).1 = none ↔
      ∀ k : ι, ¬ IsValidSwapAndMove inst S i j k) ∧
    (∀ k' : ι, (swapAndMoveScan inst S items' prev i j ti l).1 = some k' →
      IsValidSwapAndMove inst S i j k' ∧
      ∀ k : ι, IsValidSwapAndMove inst S i j k → inst.weight k ≤ inst.weight k')

private lemma swapAndMoveScanOpt_with [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items : List ι} (hperm : items.Perm Finset.univ.toList)
    (hsorted : items.Pairwise fun a b ↦ inst.weight a ≤ inst.weight b)
    (prev : List ℕ) (hprev : PrevJumpSpec inst (swapAndMoveRemovable inst S items) prev) :
    SwapAndMoveScanOptProp inst S items prev := by
  classical
  rw [SwapAndMoveScanOptProp]; intro i j hswap; dsimp only
  let items' := swapAndMoveRemovable inst S items
  have hrem : ∀ x ∈ items', ((binOf S x).erase x).HasNonAdjColorPerm inst.color := fun x hx ↦
    ((mem_swapAndMoveRemovable_iff inst S items x).mp hx).2
  have hsorted' : items'.Pairwise fun a b ↦ inst.weight a ≤ inst.weight b :=
    swapAndMoveRemovable_pairwise inst S hsorted
  have hall : ∀ x : ι, x ∈ items := fun x ↦ hperm.mem_iff.mpr (by simp)
  set l := swapAndMoveStartIdx inst S items' i j
  have hst := swapAndMoveStartIdx_spec inst S hsorted' i j; have hl_le := hst.1
  have hspec := swapAndMoveScan_spec_of_prevJumpSpec hswap hrem hprev rfl l hl_le
    fun r hr1 hr2 ↦ (hst.2.1 r hr1 (le_trans hr2 hl_le)).mpr hr2
  have hmem_valid : ∀ k : ι, IsValidSwapAndMove inst S i j k →
      ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ l), k = items'[m - 1]'(by omega) := fun k hk ↦ by
    have hvk := (isValidSwapAndMove_iff inst S i j k).mp hk
    have hmemk : k ∈ items' :=
      (mem_swapAndMoveRemovable_iff inst S items k).mpr ⟨hall k, hvk.2.2.2.2.2.2.2.2⟩
    obtain ⟨idx, hidx, hkeq⟩ := List.getElem_of_mem hmemk
    have helem : items'[idx + 1 - 1]'(by omega) = k :=
      (list_getElem_congr (Nat.add_sub_cancel idx 1) hidx).trans hkeq
    exact ⟨idx + 1, by omega, (hst.2.1 (idx + 1) (by omega) hidx).mp
      (by rw [helem]; exact hvk.2.2.2.1), helem.symm⟩
  refine ⟨⟨fun hnone k hk ↦ ?_, fun hno ↦ ?_⟩, fun k' hk' ↦ ?_⟩
  · obtain ⟨m, hm1, hml, hkm⟩ := hmem_valid k hk
    obtain ⟨_, hk'⟩ := hspec.2 m hm1 hml (hkm ▸ hk); rw [hnone] at hk'; simp at hk'
  · cases hres : (swapAndMoveScan inst S items' prev i j _ l).1 with
    | none => rfl
    | some k' => obtain ⟨_, _, _, _, hv', _⟩ := hspec.1 k' hres; exact absurd hv' (hno k')
  · obtain ⟨r, hr1, hrl, hkr, hv', hmax⟩ := hspec.1 k' hk'; refine ⟨hv', fun k hk ↦ ?_⟩
    obtain ⟨m, hm1, hml, hkm⟩ := hmem_valid k hk
    have hmr := hmax m hm1 hml (hkm ▸ hk); rw [hkm, hkr]
    rcases eq_or_lt_of_le (show m - 1 ≤ r - 1 by omega) with heq | hlt_idx
    · rw [list_getElem_congr heq (by omega)]
    · exact (List.pairwise_iff_getElem.mp hsorted') (m - 1) (r - 1) (by omega) (by omega) hlt_idx

private def SwapAndMoveCorrectProp [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) (prev : List ℕ) : Prop :=
  SwapAndMoveScanOptProp inst S items prev ∧
  (bestSwapAndMoveOfList inst S (swapAndMoveCandidatesWith inst S items prev) = none ↔
    ∀ i j k : ι, ¬ IsValidSwapAndMove inst S i j k) ∧
  (∀ i' j' k' : ι,
    bestSwapAndMoveOfList inst S (swapAndMoveCandidatesWith inst S items prev) = some (i', j', k') →
    ∃ h' : IsValidSwapAndMove inst S i' j' k',
      ∀ (i j k : ι),
        (swapAndMoveScan inst S (swapAndMoveRemovable inst S items) prev i j
          ((insert j ((binOf S i).erase i)).tightColor inst.color)
          (swapAndMoveStartIdx inst S (swapAndMoveRemovable inst S items) i j)).1 = some k →
        ∃ hk : IsValidSwapAndMove inst S i j k,
          objH inst (applySwapAndMove inst S i' j' k' h') ≤
            objH inst (applySwapAndMove inst S i j k hk))

private lemma swapAndMoveAlg_correct_with [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items : List ι} (hperm : items.Perm Finset.univ.toList)
    (hsorted : items.Pairwise fun a b ↦ inst.weight a ≤ inst.weight b)
    (prev : List ℕ) (hprev : PrevJumpSpec inst (swapAndMoveRemovable inst S items) prev) :
    SwapAndMoveCorrectProp inst S items prev := by
  classical
  rw [SwapAndMoveCorrectProp]; set items' := swapAndMoveRemovable inst S items
  have hscan_ij := swapAndMoveScanOpt_with hperm hsorted prev hprev
  have hscan_ij' := hscan_ij; rw [SwapAndMoveScanOptProp] at hscan_ij'
  have hcand_valid : ∀ t ∈ swapAndMoveCandidatesWith inst S items prev,
      IsValidSwapAndMove inst S t.1 t.2.1 t.2.2 := fun ⟨i, j, k⟩ ht ↦ by
    rcases (mem_swapAndMoveCandidatesWith_iff hperm prev (i, j, k)).mp ht with ⟨hsw, hk⟩
    exact ((hscan_ij' i j hsw).2 k hk).1
  refine ⟨hscan_ij, ?_, ?_⟩
  · rw [bestSwapAndMoveOfList_eq_none_iff]; refine ⟨fun hnil i j k hk ↦ ?_, fun hno ↦ ?_⟩
    · have hsw := hk.toValidSwapSym
      cases hres : (swapAndMoveScan inst S items' prev i j
          ((insert j ((binOf S i).erase i)).tightColor inst.color)
          (swapAndMoveStartIdx inst S items' i j)).1 with
      | none => exact ((hscan_ij' i j hsw).1.mp hres) k hk
      | some k' =>
        have hmem := (mem_swapAndMoveCandidatesWith_iff hperm prev (i, j, k')).mpr ⟨hsw, hres⟩
        rw [hnil] at hmem; simp at hmem
    · cases hl : swapAndMoveCandidatesWith inst S items prev with
      | nil => rfl
      | cons t _ => exact absurd (hcand_valid t (hl ▸ List.mem_cons_self)) (hno t.1 t.2.1 t.2.2)
  · intro i' j' k' halg; have hv' := hcand_valid _ (bestSwapAndMoveOfList_mem halg)
    refine ⟨hv', fun i j k hscan ↦ ?_⟩
    obtain ⟨_, _, _, _, hk⟩ := swapAndMoveScan_sound (swapAndMoveStartIdx inst S items' i j) hscan
    have hle := bestSwapAndMoveOfList_le halg (i, j, k)
      ((mem_swapAndMoveCandidatesWith_iff hperm prev (i, j, k)).mpr ⟨hk.toValidSwapSym, hscan⟩)
    rw [swapAndMoveObj_of_valid hv', swapAndMoveObj_of_valid hk] at hle; exact ⟨hk, hle⟩

private noncomputable def applyBestSwapAndMoveOpt [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (alg : Option (ι × ι × ι)) : CBPPPacking inst := by
  classical
  exact match alg with
    | none => S
    | some (i, j, k) =>
      if hv : IsValidSwapAndMove inst S i j k then
        if objH inst (applySwapAndMove inst S i j k hv) < objH inst S then
          applySwapAndMove inst S i j k hv else S
      else S

private lemma applyBestSwapAndMoveOpt_eq [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (alg : Option (ι × ι × ι)) :
    applyBestSwapAndMoveOpt inst S alg =
      (by
        classical
        exact match alg with
          | none => S
          | some (i, j, k) =>
            if hv : IsValidSwapAndMove inst S i j k then
              if objH inst (applySwapAndMove inst S i j k hv) < objH inst S then
                applySwapAndMove inst S i j k hv else S
            else S) :=
  rfl

private lemma applyBestSwapAndMoveOpt_objH_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (alg : Option (ι × ι × ι)) :
    objH inst (applyBestSwapAndMoveOpt inst S alg) ≤ objH inst S := by
  classical
  rw [applyBestSwapAndMoveOpt_eq]; cases alg with
  | none => exact le_rfl
  | some _ => dsimp only; split_ifs with _ hlt <;> [exact le_of_lt hlt; exact le_rfl; exact le_rfl]

private lemma bestSwapAndMovePacking_improving_with [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items : List ι} (hperm : items.Perm Finset.univ.toList)
    (prev : List ℕ) :
    objH inst (applyBestSwapAndMoveOpt inst S (bestSwapAndMoveOfList inst S
        (swapAndMoveCandidatesWith inst S items prev))) < objH inst S ↔
      ∃ i j k : ι,
        (swapAndMoveScan inst S (swapAndMoveRemovable inst S items) prev i j
          ((insert j ((binOf S i).erase i)).tightColor inst.color)
          (swapAndMoveStartIdx inst S (swapAndMoveRemovable inst S items) i j)).1 = some k ∧
        ∃ h : IsValidSwapAndMove inst S i j k,
          objH inst (applySwapAndMove inst S i j k h) < objH inst S := by
  classical
  rw [applyBestSwapAndMoveOpt_eq]
  cases halg : bestSwapAndMoveOfList inst S (swapAndMoveCandidatesWith inst S items prev) with
  | none =>
    simp only [lt_self_iff_false, false_iff, not_exists, not_and]; intro i j k hscan hk _
    have hmem := (mem_swapAndMoveCandidatesWith_iff hperm prev (i, j, k)).mpr
      ⟨hk.toValidSwapSym, hscan⟩
    rw [(bestSwapAndMoveOfList_eq_none_iff inst S _).mp halg] at hmem; simp at hmem
  | some t =>
    rcases t with ⟨i', j', k'⟩; have hscan' := bestSwapAndMoveOfList_cand_scan hperm halg
    obtain ⟨_, _, _, _, hv'⟩ := swapAndMoveScan_sound _ hscan'; dsimp only; rw [dite_eq_left hv']
    by_cases himp : objH inst (applySwapAndMove inst S i' j' k' hv') < objH inst S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd himp h]
      exact ⟨fun _ ↦ ⟨i', j', k', hscan', hv', himp⟩, fun _ ↦ himp⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h himp, lt_self_iff_false, false_iff]
      rintro ⟨i, j, k, hscan, hk, hlt⟩
      have hle := bestSwapAndMoveOfList_le halg (i, j, k)
        ((mem_swapAndMoveCandidatesWith_iff hperm prev (i, j, k)).mpr ⟨hk.toValidSwapSym, hscan⟩)
      rw [swapAndMoveObj_of_valid hv', swapAndMoveObj_of_valid hk] at hle
      exact himp (lt_of_le_of_lt hle hlt)

/-- Candidate triples `(i, j, k)` generated by the Swap-and-Move scan using
`swapAndMovePrevTight`. -/
noncomputable def swapAndMoveCandidates [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) : List (ι × ι × ι) :=
  swapAndMoveCandidatesWith inst S items
    (swapAndMovePrevTight inst S (swapAndMoveRemovable inst S items))

/-- Definitional formula for `swapAndMoveCandidates`. -/
theorem swapAndMoveCandidates_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) :
    swapAndMoveCandidates inst S items =
      (by
        classical
        exact let items' := swapAndMoveRemovable inst S items
          let prev := swapAndMovePrevTight inst S items'
          items.flatMap fun i ↦ items.filterMap fun j ↦
            if IsValidSwapSym inst S i j then
              let l := swapAndMoveStartIdx inst S items' i j
              let ti := (insert j ((binOf S i).erase i)).tightColor inst.color
              (swapAndMoveScan inst S items' prev i j ti l).1.map fun k ↦ (i, j, k)
            else none) := by
  rw [swapAndMoveCandidates, swapAndMoveCandidatesWith]

/-- Best Swap-and-Move triple `(i*, j*, k*)` under `objH` among all constrained candidates
stored by `swapAndMoveScan`. -/
noncomputable def swapAndMoveAlg [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) : Option (ι × ι × ι) :=
  bestSwapAndMoveOfList inst S (swapAndMoveCandidates inst S items)

/-- Packing obtained by applying the best improving move returned by `swapAndMoveAlg`, or `S`
unchanged if no improving move is returned. -/
noncomputable def bestSwapAndMovePacking [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) : CBPPPacking inst :=
  applyBestSwapAndMoveOpt inst S (swapAndMoveAlg inst S items)

/-- Definitional formula for `bestSwapAndMovePacking`. -/
theorem bestSwapAndMovePacking_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) :
    bestSwapAndMovePacking inst S items =
      (by
        classical
        exact match swapAndMoveAlg inst S items with
          | none => S
          | some (i, j, k) =>
            if hv : IsValidSwapAndMove inst S i j k then
              if objH inst (applySwapAndMove inst S i j k hv) < objH inst S then
                applySwapAndMove inst S i j k hv else S
            else S) := by
  classical
  rw [bestSwapAndMovePacking, applyBestSwapAndMoveOpt_eq]
  cases swapAndMoveAlg inst S items with
  | none => rfl
  | some p => dsimp only

/-- `bestSwapAndMovePacking` never worsens the objective `objH`. -/
theorem bestSwapAndMovePacking_objH_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) :
    objH inst (bestSwapAndMovePacking inst S items) ≤ objH inst S :=
  applyBestSwapAndMoveOpt_objH_le inst S (swapAndMoveAlg inst S items)

/-- `bestSwapAndMovePacking` strictly improves `objH` iff some constrained candidate
`(i, j, k*(i, j))` returned by `swapAndMoveScan` strictly improves `objH`. -/
theorem bestSwapAndMovePacking_improving [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items : List ι} (hperm : items.Perm Finset.univ.toList) :
    objH inst (bestSwapAndMovePacking inst S items) < objH inst S ↔
      let items' := swapAndMoveRemovable inst S items
      let prev := swapAndMovePrevTight inst S items'
      ∃ i j k : ι,
        (swapAndMoveScan inst S items' prev i j
          ((insert j ((binOf S i).erase i)).tightColor inst.color)
          (swapAndMoveStartIdx inst S items' i j)).1 = some k ∧
        ∃ h : IsValidSwapAndMove inst S i j k,
          objH inst (applySwapAndMove inst S i j k h) < objH inst S :=
  by simpa only [bestSwapAndMovePacking, swapAndMoveAlg, swapAndMoveCandidates] using
    bestSwapAndMovePacking_improving_with (S := S) hperm _

/-- **Constrained optimality of the Swap-and-Move algorithm**: when `items` is a permutation of
all items sorted by non-decreasing weight, `swapAndMoveScan` returns the heaviest valid `k*` for
each valid swap `(i, j)` (or `none` iff none exists), and `swapAndMoveAlg` returns a valid triple
minimizing `objH` among all constrained candidates `(i, j, k*(i, j))` (or `none` iff no valid
Swap-and-Move triple exists). -/
theorem swapAndMoveAlg_correct [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items : List ι} (hperm : items.Perm Finset.univ.toList)
    (hsorted : items.Pairwise fun a b ↦ inst.weight a ≤ inst.weight b) :
    let items' := swapAndMoveRemovable inst S items
    let prev := swapAndMovePrevTight inst S items'
    (∀ i j : ι, IsValidSwapSym inst S i j →
      let l := swapAndMoveStartIdx inst S items' i j
      let ti := (insert j ((binOf S i).erase i)).tightColor inst.color
      ((swapAndMoveScan inst S items' prev i j ti l).1 = none ↔
        ∀ k : ι, ¬ IsValidSwapAndMove inst S i j k) ∧
      (∀ k' : ι, (swapAndMoveScan inst S items' prev i j ti l).1 = some k' →
        IsValidSwapAndMove inst S i j k' ∧
        ∀ k : ι, IsValidSwapAndMove inst S i j k → inst.weight k ≤ inst.weight k')) ∧
    (swapAndMoveAlg inst S items = none ↔ ∀ i j k : ι, ¬ IsValidSwapAndMove inst S i j k) ∧
    (∀ i' j' k' : ι, swapAndMoveAlg inst S items = some (i', j', k') →
      ∃ h' : IsValidSwapAndMove inst S i' j' k',
        ∀ (i j k : ι),
          (swapAndMoveScan inst S items' prev i j
            ((insert j ((binOf S i).erase i)).tightColor inst.color)
            (swapAndMoveStartIdx inst S items' i j)).1 = some k →
          ∃ hk : IsValidSwapAndMove inst S i j k,
            objH inst (applySwapAndMove inst S i' j' k' h') ≤
              objH inst (applySwapAndMove inst S i j k hk)) := by
  have hrem : ∀ x ∈ swapAndMoveRemovable inst S items,
      ((binOf S x).erase x).HasNonAdjColorPerm inst.color := fun x hx ↦
    ((mem_swapAndMoveRemovable_iff inst S items x).mp hx).2
  have hcorr := swapAndMoveAlg_correct_with hperm hsorted _
    (swapAndMovePrevTight_prevJumpSpec inst S hrem)
  rw [SwapAndMoveCorrectProp, SwapAndMoveScanOptProp] at hcorr
  simpa only [swapAndMoveAlg, swapAndMoveCandidates] using hcorr

end SwapAndMoveAlgorithm

section SwapAndMoveByColor

variable {ι κ : Type*} [Fintype ι]

/-- Candidate triples `(i, j, k)` generated by the repaired Swap-and-Move scan using
`swapAndMovePrevByColor`. -/
noncomputable def swapAndMoveCandidatesByColor [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) : List (ι × ι × ι) :=
  swapAndMoveCandidatesWith inst S items
    (swapAndMovePrevByColor inst (swapAndMoveRemovable inst S items))

/-- Definitional formula for `swapAndMoveCandidatesByColor`. -/
theorem swapAndMoveCandidatesByColor_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) :
    swapAndMoveCandidatesByColor inst S items =
      (by
        classical
        exact let items' := swapAndMoveRemovable inst S items
          let prev := swapAndMovePrevByColor inst items'
          items.flatMap fun i ↦ items.filterMap fun j ↦
            if IsValidSwapSym inst S i j then
              let l := swapAndMoveStartIdx inst S items' i j
              let ti := (insert j ((binOf S i).erase i)).tightColor inst.color
              (swapAndMoveScan inst S items' prev i j ti l).1.map fun k ↦ (i, j, k)
            else none) := by
  rw [swapAndMoveCandidatesByColor, swapAndMoveCandidatesWith]

/-- Repaired Swap-and-Move algorithm returning the best candidate `(i*, j*, k*)` under `objH`
using `swapAndMovePrevByColor`. -/
noncomputable def swapAndMoveAlgByColor [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) : Option (ι × ι × ι) :=
  bestSwapAndMoveOfList inst S (swapAndMoveCandidatesByColor inst S items)

/-- Packing obtained by applying the best improving move returned by `swapAndMoveAlgByColor`, or
`S` unchanged if no improving move is returned. -/
noncomputable def bestSwapAndMovePackingByColor [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) : CBPPPacking inst :=
  applyBestSwapAndMoveOpt inst S (swapAndMoveAlgByColor inst S items)

/-- Definitional formula for `bestSwapAndMovePackingByColor`. -/
theorem bestSwapAndMovePackingByColor_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) :
    bestSwapAndMovePackingByColor inst S items =
      (by
        classical
        exact match swapAndMoveAlgByColor inst S items with
          | none => S
          | some (i, j, k) =>
            if hv : IsValidSwapAndMove inst S i j k then
              if objH inst (applySwapAndMove inst S i j k hv) < objH inst S then
                applySwapAndMove inst S i j k hv else S
            else S) := by
  classical
  rw [bestSwapAndMovePackingByColor, applyBestSwapAndMoveOpt_eq]
  cases swapAndMoveAlgByColor inst S items with
  | none => rfl
  | some p => dsimp only

/-- `bestSwapAndMovePackingByColor` never worsens the objective `objH`. -/
theorem bestSwapAndMovePackingByColor_objH_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) :
    objH inst (bestSwapAndMovePackingByColor inst S items) ≤ objH inst S :=
  applyBestSwapAndMoveOpt_objH_le inst S (swapAndMoveAlgByColor inst S items)

/-- `bestSwapAndMovePackingByColor` strictly improves `objH` iff some constrained candidate
`(i, j, k*(i, j))` returned by `swapAndMoveScan` with `swapAndMovePrevByColor` strictly
improves `objH`. -/
theorem bestSwapAndMovePackingByColor_improving [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items : List ι} (hperm : items.Perm Finset.univ.toList) :
    objH inst (bestSwapAndMovePackingByColor inst S items) < objH inst S ↔
      let items' := swapAndMoveRemovable inst S items
      let prev := swapAndMovePrevByColor inst items'
      ∃ i j k : ι,
        (swapAndMoveScan inst S items' prev i j
          ((insert j ((binOf S i).erase i)).tightColor inst.color)
          (swapAndMoveStartIdx inst S items' i j)).1 = some k ∧
        ∃ h : IsValidSwapAndMove inst S i j k,
          objH inst (applySwapAndMove inst S i j k h) < objH inst S :=
  by simpa only [bestSwapAndMovePackingByColor, swapAndMoveAlgByColor,
    swapAndMoveCandidatesByColor] using bestSwapAndMovePacking_improving_with (S := S) hperm _

private lemma swapAndMovePrevByColor_prevJumpSpec (inst : CBPPInstance ι κ) (items' : List ι) :
    PrevJumpSpec inst items' (swapAndMovePrevByColor inst items') := by
  refine ⟨fun _ hl1 hll ↦ ?_, fun _ _ hl1 hll hm1 hm2 ↦ ?_⟩
  · rw [list_getD_eq_getElem_nat _ (by simp; omega)]; exact swapAndMovePrevByColor_lt inst _ hl1 hll
  · rw [list_getD_eq_getElem_nat _ (by simp; omega)] at hm1
    exact swapAndMovePrevByColor_skip_color inst items' hl1 hll hm1 hm2

/-- Equivalence of scan item selection between `swapAndMovePrevByColor` and
`swapAndMovePrevTight`. -/
theorem swapAndMoveScanByColor_fst_eq [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {i j : ι} {ti : Option κ} {l : ℕ}
    (hswap : IsValidSwapSym inst S i j)
    (hrem : ∀ x ∈ items', ((binOf S x).erase x).HasNonAdjColorPerm inst.color)
    (hti : ti = (insert j ((binOf S i).erase i)).tightColor inst.color)
    (hl : l ≤ items'.length)
    (hcap : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ l),
      0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
        inst.weight (items'[r - 1]'(by omega))) :
    (swapAndMoveScan inst S items' (swapAndMovePrevByColor inst items') i j ti l).1 =
      (swapAndMoveScan inst S items' (swapAndMovePrevTight inst S items') i j ti l).1 :=
  swapAndMoveScan_fst_eq_of_prevJumpSpec hswap hrem (swapAndMovePrevByColor_prevJumpSpec inst _)
    (swapAndMovePrevTight_prevJumpSpec inst S hrem) hti l hl hcap

/-- **Constrained optimality of `swapAndMoveAlgByColor`**: when `items` is a permutation of all
items sorted by non-decreasing weight, `swapAndMoveScan` with `swapAndMovePrevByColor` returns
the heaviest valid `k*` for each valid swap `(i, j)`, and `swapAndMoveAlgByColor` minimizes
`objH` among all constrained candidates. -/
theorem swapAndMoveAlgByColor_correct [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items : List ι} (hperm : items.Perm Finset.univ.toList)
    (hsorted : items.Pairwise fun a b ↦ inst.weight a ≤ inst.weight b) :
    let items' := swapAndMoveRemovable inst S items
    let prev := swapAndMovePrevByColor inst items'
    (∀ i j : ι, IsValidSwapSym inst S i j →
      let l := swapAndMoveStartIdx inst S items' i j
      let ti := (insert j ((binOf S i).erase i)).tightColor inst.color
      ((swapAndMoveScan inst S items' prev i j ti l).1 = none ↔
        ∀ k : ι, ¬ IsValidSwapAndMove inst S i j k) ∧
      (∀ k' : ι, (swapAndMoveScan inst S items' prev i j ti l).1 = some k' →
        IsValidSwapAndMove inst S i j k' ∧
        ∀ k : ι, IsValidSwapAndMove inst S i j k → inst.weight k ≤ inst.weight k')) ∧
    (swapAndMoveAlgByColor inst S items = none ↔
      ∀ i j k : ι, ¬ IsValidSwapAndMove inst S i j k) ∧
    (∀ i' j' k' : ι, swapAndMoveAlgByColor inst S items = some (i', j', k') →
      ∃ h' : IsValidSwapAndMove inst S i' j' k',
        ∀ (i j k : ι),
          (swapAndMoveScan inst S items' prev i j
            ((insert j ((binOf S i).erase i)).tightColor inst.color)
            (swapAndMoveStartIdx inst S items' i j)).1 = some k →
          ∃ hk : IsValidSwapAndMove inst S i j k,
            objH inst (applySwapAndMove inst S i' j' k' h') ≤
              objH inst (applySwapAndMove inst S i j k hk)) := by
  have hcorr := swapAndMoveAlg_correct_with hperm hsorted
    (swapAndMovePrevByColor inst (swapAndMoveRemovable inst S items))
    (swapAndMovePrevByColor_prevJumpSpec inst _)
  rw [SwapAndMoveCorrectProp, SwapAndMoveScanOptProp] at hcorr
  simpa only [swapAndMoveAlgByColor, swapAndMoveCandidatesByColor] using hcorr

/-- Objective equivalence between `swapAndMoveAlgByColor` and `swapAndMoveAlg` on weight-sorted
permutations of all items. -/
theorem swapAndMoveAlgByColor_eq_alg [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items : List ι} (hperm : items.Perm Finset.univ.toList)
    (hsorted : items.Pairwise fun a b ↦ inst.weight a ≤ inst.weight b) :
    Option.map (swapAndMoveObj inst S) (swapAndMoveAlgByColor inst S items) =
      Option.map (swapAndMoveObj inst S) (swapAndMoveAlg inst S items) := by
  set items' := swapAndMoveRemovable inst S items
  have hrem : ∀ x ∈ items', ((binOf S x).erase x).HasNonAdjColorPerm inst.color := fun x hx ↦
    ((mem_swapAndMoveRemovable_iff inst S items x).mp hx).2
  have hsorted' := swapAndMoveRemovable_pairwise inst S hsorted
  have c1 := swapAndMoveAlg_correct (S := S) hperm hsorted
  have c2 := swapAndMoveAlgByColor_correct (S := S) hperm hsorted; dsimp only at c1 c2
  cases hbc : swapAndMoveAlgByColor inst S items with
  | none => rw [c1.2.1.mpr (c2.2.1.mp hbc)]
  | some t₂ =>
    rcases t₂ with ⟨i₂, j₂, k₂⟩; obtain ⟨h₂, hmin₂⟩ := c2.2.2 i₂ j₂ k₂ hbc
    cases htight : swapAndMoveAlg inst S items with
    | none => exact absurd h₂ (c1.2.1.mp htight i₂ j₂ k₂)
    | some t₁ =>
      rcases t₁ with ⟨i₁, j₁, k₁⟩; obtain ⟨h₁, hmin₁⟩ := c1.2.2 i₁ j₁ k₁ htight
      have hst1 := swapAndMoveStartIdx_spec inst S hsorted' i₁ j₁
      have hst2 := swapAndMoveStartIdx_spec inst S hsorted' i₂ j₂
      obtain ⟨_, hle2⟩ := hmin₂ i₁ j₁ k₁ ((swapAndMoveScanByColor_fst_eq h₁.toValidSwapSym hrem rfl
        hst1.1 fun r hr1 hr2 ↦ (hst1.2.1 r hr1 (le_trans hr2 hst1.1)).mpr hr2).trans
          (bestSwapAndMoveOfList_cand_scan hperm htight))
      obtain ⟨_, hle1⟩ := hmin₁ i₂ j₂ k₂ ((swapAndMoveScanByColor_fst_eq h₂.toValidSwapSym hrem rfl
        hst2.1 fun r hr1 hr2 ↦ (hst2.2.1 r hr1 (le_trans hr2 hst2.1)).mpr hr2).symm.trans
          (bestSwapAndMoveOfList_cand_scan hperm hbc))
      simp only [Option.map_some, swapAndMoveObj_of_valid h₂, swapAndMoveObj_of_valid h₁]
      exact congrArg some (le_antisymm hle2 hle1)

/-- Packing objective equivalence between `bestSwapAndMovePackingByColor` and
`bestSwapAndMovePacking` on weight-sorted permutations of all items. -/
theorem bestSwapAndMovePackingByColor_objH_eq [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items : List ι} (hperm : items.Perm Finset.univ.toList)
    (hsorted : items.Pairwise fun a b ↦ inst.weight a ≤ inst.weight b) :
    objH inst (bestSwapAndMovePackingByColor inst S items) =
      objH inst (bestSwapAndMovePacking inst S items) := by
  classical
  have heq := swapAndMoveAlgByColor_eq_alg (S := S) hperm hsorted
  rw [bestSwapAndMovePackingByColor_def, bestSwapAndMovePacking_def]
  cases hbc : swapAndMoveAlgByColor inst S items <;>
    cases halg : swapAndMoveAlg inst S items <;>
    simp_all only [Option.map_none, Option.map_some, reduceCtorEq]
  rename_i t₂ t₁; rcases t₁ with ⟨i₁, j₁, k₁⟩; rcases t₂ with ⟨i₂, j₂, k₂⟩
  obtain ⟨h₁, _⟩ := (swapAndMoveAlg_correct (S := S) hperm hsorted).2.2 i₁ j₁ k₁ halg
  obtain ⟨h₂, _⟩ := (swapAndMoveAlgByColor_correct (S := S) hperm hsorted).2.2 i₂ j₂ k₂ hbc
  have hobj := Option.some.inj heq
  rw [swapAndMoveObj_of_valid h₂, swapAndMoveObj_of_valid h₁] at hobj
  dsimp only; rw [dite_eq_left h₂, dite_eq_left h₁, hobj]; split_ifs <;> [exact hobj; rfl]

private noncomputable def potentialIJ [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items' : List ι) (i j : ι) (r : ℕ) : ℕ := by
  classical exact ((Finset.range r).filter fun idx ↦ ∃ h : idx < items'.length,
    binOf S (items'[idx]'h) = binOf S i ∨ binOf S (items'[idx]'h) = binOf S j).card

private lemma potentialIJ_mono [DecidableEq ι] {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {items' : List ι} {i j : ι} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    potentialIJ inst S items' i j r₁ ≤ potentialIJ inst S items' i j r₂ := by
  classical exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma potentialIJ_succ_of_mem [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {i j : ι} {l : ℕ} (hl1 : 1 ≤ l)
    (hll : l ≤ items'.length) (hbin : binOf S (items'[l - 1]'(by omega)) = binOf S i ∨
      binOf S (items'[l - 1]'(by omega)) = binOf S j) :
    potentialIJ inst S items' i j (l - 1) + 1 ≤ potentialIJ inst S items' i j l := by
  classical
  rw [potentialIJ, potentialIJ, ← Finset.card_insert_of_notMem (a := l - 1) fun hm ↦ by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega]
  refine Finset.card_le_card fun idx hidx ↦ ?_
  rcases Finset.mem_insert.mp hidx with rfl | hmem
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hbin⟩⟩
  · rcases Finset.mem_filter.mp hmem with ⟨hr, hp⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans (by omega)), hp⟩

private lemma potentialIJ_le_card_add [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} (hnd : items'.Nodup) (i j : ι) (r : ℕ) :
    potentialIJ inst S items' i j r ≤ (binOf S i).card + (binOf S j).card := by
  classical
  rw [potentialIJ]
  refine (Finset.card_le_card_of_injOn (fun idx ↦ items'.getD idx i) (fun idx hidx ↦ ?_)
    fun a ha b hb heq ↦ ?_).trans (Finset.card_union_le _ _)
  · obtain ⟨h, hbin⟩ := (Finset.mem_filter.mp hidx).2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some,
      Finset.mem_coe, Finset.mem_union]
    rcases hbin with hi | hj <;>
      [exact .inl (hi ▸ mem_binOf S _); exact .inr (hj ▸ mem_binOf S _)]
  · obtain ⟨ha', _⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb', _⟩ := (Finset.mem_filter.mp hb).2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha',
      List.getElem?_eq_getElem hb', Option.getD_some] at heq
    exact (List.Nodup.getElem_inj_iff hnd).mp heq

private lemma swapAndMoveScanByColor_steps_aux [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} {i j : ι} {ti : Option κ}
    (hswap : IsValidSwapSym inst S i j)
    (hrem : ∀ x ∈ items', ((binOf S x).erase x).HasNonAdjColorPerm inst.color)
    (hti : ti = (insert j ((binOf S i).erase i)).tightColor inst.color) :
    ∀ (l : ℕ) (hl : l ≤ items'.length),
      (∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ l),
        0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
          inst.weight (items'[r - 1]'(by omega))) →
      (swapAndMoveScan inst S items' (swapAndMovePrevByColor inst items') i j ti l).2 ≤
        2 * potentialIJ inst S items' i j l + 1 ∧
      (∀ (hl1 : 1 ≤ l), (binOf S (items'[l - 1]'(by omega)) = binOf S i ∨
          binOf S (items'[l - 1]'(by omega)) = binOf S j) →
        (swapAndMoveScan inst S items' (swapAndMovePrevByColor inst items') i j ti l).2 ≤
          2 * potentialIJ inst S items' i j l) := by
  classical
  intro l; induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl hcap
    by_cases hl1 : 1 ≤ l
    · set prev := swapAndMovePrevByColor inst items'
      set l₂ := swapAndMoveNextIdx inst S items' prev i j ti l
      have hprev := swapAndMovePrevByColor_prevJumpSpec inst items'
      have hl₂_le := swapAndMoveNextIdx_le S i j ti hprev hl1 hl
      by_cases hwin : ∃ (h2 : 1 ≤ l₂ ∧ l₂ ≤ items'.length),
          IsValidSwapAndMove inst S i j (items'[l₂ - 1]'(by omega))
      · obtain ⟨h2, hv⟩ := hwin; rw [swapAndMoveScan_step_hit hl1 hl rfl h2 hv]
        refine ⟨by omega, fun _ hbin ↦ ?_⟩
        have := potentialIJ_succ_of_mem (inst := inst) hl1 hl hbin; omega
      · have hlt : l₂ < l := by
          rcases swapAndMoveNextIdx_lt_or_hit hswap hrem hprev hti hl1 hl (hcap l hl1 le_rfl)
              with hlt | ⟨_, hk⟩
          · exact hlt
          · exfalso; rcases swapAndMoveHit_eq_some_iff.mp hk with ⟨h2, rfl, hv⟩; exact hwin ⟨h2, hv⟩
        have hscan_eq : (swapAndMoveScan inst S items' prev i j ti l).2 =
            (swapAndMoveScan inst S items' prev i j ti l₂).2 + 1 :=
          swapAndMoveScan_step_skip hl1 hl rfl hlt fun h2 hv ↦ hwin ⟨h2, hv⟩
        have ih₂ := ih l₂ hlt (le_trans hl₂_le hl) fun r hr1 hr2 ↦ hcap r hr1 (le_trans hr2 hl₂_le)
        by_cases hbin : binOf S (items'[l - 1]'(by omega)) = binOf S i ∨
            binOf S (items'[l - 1]'(by omega)) = binOf S j
        · have hl₂_le_m1 : l₂ ≤ l - 1 := by
            have hb := swapAndMoveNextIdx_eq_of_bin (prev := prev) (ti := ti) hl1 hl hbin
            change l₂ = _ at hb; rw [hb]
            split_ifs with h1 _ <;> [exact le_of_lt (hprev.1 _ h1.1 h1.2); rfl; omega]
          have hpot := le_trans (Nat.add_le_add_right (potentialIJ_mono (inst := inst) (S := S)
            (items' := items') (i := i) (j := j) hl₂_le_m1) 1)
            (potentialIJ_succ_of_mem (inst := inst) hl1 hl hbin)
          have hbound : (swapAndMoveScan inst S items' prev i j ti l).2 ≤
              2 * potentialIJ inst S items' i j l := by rw [hscan_eq]; omega
          exact ⟨le_trans hbound (Nat.le_succ _), fun _ _ ↦ hbound⟩
        · have hnb := swapAndMoveNextIdx_eq_of_not_bin (prev := prev) (ti := ti) hl1 hl hbin
          change l₂ = _ at hnb
          have hcol : ti = some (inst.color (items'[l - 1]'(by omega))) := by
            by_contra hnc; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnc] at hnb; omega
          have hpot_le := potentialIJ_mono (inst := inst) (S := S) (items' := items') (i := i)
            (j := j) (le_of_lt hlt)
          refine ⟨?_, fun _ hbad ↦ absurd hbad hbin⟩
          by_cases hl₂0 : l₂ = 0
          · rw [hscan_eq, hl₂0, swapAndMoveScan_zero]; change 0 + 1 ≤ _; omega
          · have h2 : 1 ≤ l₂ ∧ l₂ ≤ items'.length := ⟨by omega, le_trans (le_of_lt hlt) hl⟩
            have hl₂_elem : l₂ = prev[l]'(by simp [prev]; omega) :=
              (hnb.trans (ite_eq_left_iff.mpr fun h ↦ absurd hcol h)).trans
                (list_getD_eq_getElem_nat _ (by simp [prev]; omega))
            have hcol_ne : inst.color (items'[l₂ - 1]'(by omega)) ≠
                inst.color (items'[l - 1]'(by omega)) := fun heq ↦ by
              rcases swapAndMovePrevByColor_color_ne inst items' hl1 hl with h0 | hne
              · exact absurd (hl₂_elem.trans h0) hl₂0
              · apply hne; have := swapAndMovePrevByColor_lt inst items' hl1 hl
                rw [list_getElem_congr (congrArg (· - 1) hl₂_elem.symm) (by omega)]; exact heq
            have hbin₂ : binOf S (items'[l₂ - 1]'(by omega)) = binOf S i ∨
                binOf S (items'[l₂ - 1]'(by omega)) = binOf S j := by
              by_contra hnot; push Not at hnot; apply hwin
              refine ⟨h2, isValidSwapAndMove_of_isValidSwapSym hswap hnot.1 hnot.2
                (hcap l₂ h2.1 (le_of_lt hlt))
                ((swapBin_insert_hasNonAdj_iff hswap hnot.1 hnot.2).mpr fun heq ↦
                  hcol_ne (Option.some.inj (hcol.symm.trans (hti.trans heq))).symm)
                (hrem _ (List.getElem_mem _))⟩
            have hsub₂ := ih₂.2 h2.1 hbin₂; rw [hscan_eq]; omega
    · obtain rfl : l = 0 := (by omega)
      rw [swapAndMoveScan_zero]; exact ⟨by simp, fun h _ ↦ by omega⟩

/-- **Sharp per-swap `O(|B_max|)` step bound for `swapAndMoveScan` using
`swapAndMovePrevByColor`**: at most `2 * (|B(i)| + |B(j)|) + 1` scan steps per swap `(i, j)`. -/
theorem swapAndMoveScanByColor_steps_le [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items' : List ι} (hnd : items'.Nodup)
    {i j : ι} (hswap : IsValidSwapSym inst S i j)
    (hrem : ∀ x ∈ items', ((binOf S x).erase x).HasNonAdjColorPerm inst.color)
    {ti : Option κ} (hti : ti = (insert j ((binOf S i).erase i)).tightColor inst.color)
    {l : ℕ} (hl : l ≤ items'.length)
    (hcap : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ l),
      0 ≤ inst.resCap (binOf S i) + inst.weight i - inst.weight j -
        inst.weight (items'[r - 1]'(by omega))) :
    (swapAndMoveScan inst S items' (swapAndMovePrevByColor inst items') i j ti l).2 ≤
      2 * ((binOf S i).card + (binOf S j).card) + 1 := by
  have haux := (swapAndMoveScanByColor_steps_aux hswap hrem hti l hl hcap).1
  have hpot := potentialIJ_le_card_add (S := S) hnd i j l; omega

/-- Total number of `swapAndMoveScan` loop steps executed across all swaps `(i, j)` in
`swapAndMoveAlgByColor`. -/
noncomputable def swapAndMoveByColorScanSteps [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) : ℕ := by
  classical
  exact let items' := swapAndMoveRemovable inst S items
    let prev := swapAndMovePrevByColor inst items'
    (items.map fun i ↦ (items.map fun j ↦
      if IsValidSwapSym inst S i j then
        (swapAndMoveScan inst S items' prev i j
          ((insert j ((binOf S i).erase i)).tightColor inst.color)
          (swapAndMoveStartIdx inst S items' i j)).2
      else 0).sum).sum

/-- Definitional formula for `swapAndMoveByColorScanSteps`. -/
theorem swapAndMoveByColorScanSteps_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (items : List ι) :
    swapAndMoveByColorScanSteps inst S items =
      (by
        classical
        exact let items' := swapAndMoveRemovable inst S items
          let prev := swapAndMovePrevByColor inst items'
          (items.map fun i ↦ (items.map fun j ↦
            if IsValidSwapSym inst S i j then
              let l := swapAndMoveStartIdx inst S items' i j
              let ti := (insert j ((binOf S i).erase i)).tightColor inst.color
              (swapAndMoveScan inst S items' prev i j ti l).2
            else 0).sum).sum) := by
  rw [swapAndMoveByColorScanSteps]

private lemma list_sum_map_le' {α : Type*} (f : α → ℕ) (M : ℕ) :
    ∀ L : List α, (∀ x ∈ L, f x ≤ M) → (L.map f).sum ≤ L.length * M
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := list_sum_map_le' f M xs fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith

/-- **Repaired `O(n^2 * (log n + |B_max|))` scan bound**: summing `swapAndMoveScan` steps over
all pairs `(i, j)` in `swapAndMoveAlgByColor` uses at most `n^2 * (4 * Bmax + 1)` steps whenever
every bin in `S.bins` has cardinality at most `Bmax`. -/
theorem swapAndMoveByColor_totalSteps_le [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {items : List ι} (hperm : items.Perm Finset.univ.toList)
    (hsorted : items.Pairwise fun a b ↦ inst.weight a ≤ inst.weight b)
    {Bmax : ℕ} (hBmax : ∀ B ∈ S.bins, B.card ≤ Bmax) :
    swapAndMoveByColorScanSteps inst S items ≤ (Fintype.card ι) ^ 2 * (4 * Bmax + 1) := by
  classical
  rw [swapAndMoveByColorScanSteps_def]; dsimp only
  have hnd := swapAndMoveRemovable_nodup inst S (hperm.nodup_iff.mpr (Finset.nodup_toList _))
  have hrem : ∀ x ∈ swapAndMoveRemovable inst S items,
      ((binOf S x).erase x).HasNonAdjColorPerm inst.color := fun x hx ↦
    ((mem_swapAndMoveRemovable_iff inst S items x).mp hx).2
  have hsorted' := swapAndMoveRemovable_pairwise inst S hsorted
  have hlen : items.length = Fintype.card ι := hperm.length_eq.trans Finset.univ.length_toList
  refine (list_sum_map_le' _ _ items fun i _ ↦
      list_sum_map_le' _ (4 * Bmax + 1) items fun j _ ↦ ?_).trans ?_
  · split_ifs with hswap
    · have hst := swapAndMoveStartIdx_spec inst S hsorted' i j
      have hsteps := swapAndMoveScanByColor_steps_le hnd hswap hrem rfl hst.1
        fun r hr1 hr2 ↦ (hst.2.1 r hr1 (le_trans hr2 hst.1)).mpr hr2
      have := hBmax _ (binOf_mem_bins S i); have := hBmax _ (binOf_mem_bins S j); omega
    · omega
  · rw [hlen]; exact le_of_eq (by ring)

end SwapAndMoveByColor

end Papers.arxiv_2310_04471
