module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Jan
   Kretschmann, J. Carlos Mart\'inez Mori, "Parking functions, Fubini rankings, and Boolean
   intervals in the weak order of $\mathfrak{S}_n$", arXiv:2306.14734 (v2),
   https://arxiv.org/abs/2306.14734v2 (DOI: https://doi.org/10.4310/JOC.241216213152). Original
   paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14734.Defs

/-!
# Block Structure and Bradt et al. Rearrangement Theorem

This module formalizes the break-index block decomposition of unit interval parking functions,
the internal structure of blocks, and the Bradt et al. rearrangement characterization and fiber
reconstruction from Elder, Harris, Kretschmann, and Martínez Mori, *Parking functions, Fubini
rankings, and Boolean intervals in the weak order of $\mathfrak{S}_n$*
(`arxiv_v2.tex`, Section 3).

## Main declarations

- `upfBreakIndices`, `upfBlocks`, `upfBlocks_flatten`, `upfBlocks_getElem_head`,
  `upfBreakIndices_succ_eq_add_length`, `upfBreakIndices_last_add_length`,
  `upfBlocks_eq_singleton_of_length_eq_one`, `upfBlocks_eq_pair_of_length_eq_two`,
  `upfBlocks_eq_of_three_le_length`, `upfBlockIndex`.
- `isUnitIntervalParkingFunction_rearrangement_iff_filter_eq`,
  `isUnitIntervalParkingFunction_rearrangement_iff_monotone_blocks`,
  `mem_upfBlocks_upfBlockIndex`, `upfBlockIndex_eq_of_mem`, `card_filter_upfBlockIndex_eq`,
  `reconstructFromFiber_spec`, `eq_of_upfBlockIndex_eq_of_rearrangement`.

## Source correspondence

* `arxiv_v2.tex`: Section 3 (`\label{def: block structure}`, lines 415–448).
-/

public section

namespace Papers.arxiv_2306_14734

open Combinatorics

private theorem card_filter_Ico_fin {n : ℕ} (a b : ℕ) (hbn : b ≤ n) :
    (Finset.univ.filter fun s : Fin n ↦ a ≤ s.1 ∧ s.1 < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  exact Finset.card_bij (fun s _ ↦ s.1)
    (fun _ hs ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hs).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hbn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩)

private theorem comp_sort_bounds {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (i : Fin n) :
    (i : ℕ) ≤ (α (Tuple.sort α i) : ℕ) + 1 ∧ (α (Tuple.sort α i) : ℕ) ≤ (i : ℕ) := by
  refine ⟨?_, Fin.le_def.mp ((isParkingFunction_iff_comp_sort_le α).mp hα.isParkingFunction i)⟩
  have hcard :=
    (Finset.card_image_of_injective (Finset.Iic i) (Tuple.sort α).injective).symm.trans_le
      ((Finset.card_le_card (s := (Finset.Iic i).image (Tuple.sort α))
        (t := Finset.univ.filter fun k : Fin n ↦ (α k : ℕ) ≤ (α (Tuple.sort α i) : ℕ))
        fun k hk ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.le_def.mp (Tuple.monotone_sort α (Finset.mem_Iic.mp hj))⟩).trans
        (card_filter_le_le_add_two_of_isUnitIntervalParkingFunction hα _))
  rw [Fin.card_Iic] at hcard; omega

private theorem parkingOutcome_lt_iff_of_card_lt_eq {n : ℕ} {α : Fin n → Fin n}
    (hα : IsParkingFunction α) {m : ℕ}
    (hm : (Finset.univ.filter fun i : Fin n ↦ (α i : ℕ) < m).card = m) (i : Fin n) :
    (parkingOutcome hα i : ℕ) < m ↔ (α i : ℕ) < m := by
  let P := Finset.univ.filter fun k : Fin n ↦ (parkingOutcome hα k : ℕ) < m
  let A := Finset.univ.filter fun k : Fin n ↦ (α k : ℕ) < m
  have hsub : P ⊆ A := fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k,
    lt_of_le_of_lt (Fin.le_def.mp (le_parkingOutcome hα k)) (Finset.mem_filter.mp hk).2⟩
  have hmn : m ≤ n := hm.symm.trans_le ((Finset.card_le_univ A).trans_eq (Fintype.card_fin n))
  have hP_card : P.card = m := by
    rw [← Finset.card_range m]
    refine Finset.card_bij (fun k _ ↦ (parkingOutcome hα k : ℕ))
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ (parkingOutcome hα).injective (Fin.ext h)) (fun s hs ↦ ?_)
    have hsn : s < n := lt_of_lt_of_le (Finset.mem_range.mp hs) hmn
    refine ⟨(parkingOutcome hα).symm ⟨s, hsn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [(parkingOutcome hα).apply_symm_apply]; exact Finset.mem_range.mp hs
    · rw [(parkingOutcome hα).apply_symm_apply]
  have heq : P = A := Finset.eq_of_subset_of_card_le hsub (by rw [hP_card, hm])
  simpa [P, A] using show i ∈ P ↔ i ∈ A by rw [heq]

private theorem parkingOutcome_eq_of_minimal {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) {i s : Fin n} (hle : x i ≤ s)
    (hnot : ∀ j : Fin n, j < i → parkingOutcome hx j ≠ s)
    (hocc : ∀ t : Fin n, x i ≤ t → t < s → ∃ j : Fin n, j < i ∧ parkingOutcome hx j = t) :
    parkingOutcome hx i = s := by
  have hl := isLeast_parkingOutcome hx i
  refine le_antisymm (hl.2 ⟨hle, hnot⟩) (not_lt.mp fun hlt ↦ ?_)
  obtain ⟨j, hji, hj⟩ := hocc _ hl.1.1 hlt; exact hl.1.2 j hji hj

/-! ### Break indices and block structure -/

/-- Break indices of `α : Fin n → Fin n`, where `(α (Tuple.sort α i) : ℕ) = (i : ℕ)`. -/
def upfBreakIndices {n : ℕ} (α : Fin n → Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i ↦ decide ((α (Tuple.sort α i) : ℕ) = (i : ℕ))

/-- Definitional unfolding of `upfBreakIndices`. -/
theorem upfBreakIndices_def {n : ℕ} (α : Fin n → Fin n) :
    upfBreakIndices α =
      (List.finRange n).filter fun i ↦ decide ((α (Tuple.sort α i) : ℕ) = (i : ℕ)) := (rfl)

/-- `upfBreakIndices` is invariant under permuting preferences. -/
@[simp]
theorem upfBreakIndices_comp_perm {n : ℕ} (α : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    upfBreakIndices (α ∘ σ) = upfBreakIndices α := by
  rw [upfBreakIndices_def, upfBreakIndices_def]; congr 1; funext i
  have hsort := congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := α) (σ := σ)) i
  dsimp only [Function.comp_apply] at hsort
  change decide ((α (σ ((Tuple.sort (α ∘ σ)) i)) : ℕ) = i.1) = _; rw [hsort]

/-- Membership characterization for `upfBreakIndices`. -/
theorem mem_upfBreakIndices {n : ℕ} {α : Fin n → Fin n} {i : Fin n} :
    i ∈ upfBreakIndices α ↔ (α (Tuple.sort α i) : ℕ) = (i : ℕ) := by
  rw [upfBreakIndices_def]; simp

/-- `upfBreakIndices α` is strictly increasing. -/
theorem pairwise_lt_upfBreakIndices {n : ℕ} (α : Fin n → Fin n) :
    (upfBreakIndices α).Pairwise (· < ·) := by
  rw [upfBreakIndices_def]
  exact List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h)

/-- For a nonempty parking function `α`, `upfBreakIndices α` is nonempty and starts at `0`. -/
theorem upfBreakIndices_getElem_zero {n : ℕ} {α : Fin n → Fin n}
    (hα : IsParkingFunction α) (hn : 0 < n) :
    0 < (upfBreakIndices α).length ∧
      ∀ h0 : 0 < (upfBreakIndices α).length, ((upfBreakIndices α)[0]'h0 : ℕ) = 0 := by
  have hmem0 : ⟨0, hn⟩ ∈ upfBreakIndices α := mem_upfBreakIndices.mpr
    (Nat.le_zero.mp (Fin.le_def.mp ((isParkingFunction_iff_comp_sort_le α).mp hα ⟨0, hn⟩)))
  refine ⟨List.length_pos_of_ne_nil (List.ne_nil_of_mem hmem0), fun h0 ↦ ?_⟩
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem0
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact congrArg Fin.val hkeq
  · exact absurd (Fin.lt_def.mp ((List.pairwise_iff_getElem.mp
      (pairwise_lt_upfBreakIndices α)) 0 k h0 hk hk_pos)) (by rw [hkeq]; exact Nat.not_lt_zero _)

/-- Block decomposition of `α : Fin n → Fin n`, partitioning
`List.ofFn (α ∘ Tuple.sort α)` at `upfBreakIndices α`. -/
def upfBlocks {n : ℕ} (α : Fin n → Fin n) : List (List (Fin n)) :=
  let idxs := upfBreakIndices α; let xs := List.ofFn (α ∘ Tuple.sort α)
  (List.range idxs.length).map fun j ↦
    let start := if hj : j < idxs.length then (idxs[j] : ℕ) else 0
    let stop := if hj1 : j + 1 < idxs.length then (idxs[j + 1] : ℕ) else n
    (xs.take stop).drop start

/-- Definitional unfolding of `upfBlocks`. -/
theorem upfBlocks_def {n : ℕ} (α : Fin n → Fin n) :
    upfBlocks α =
      let idxs := upfBreakIndices α; let xs := List.ofFn (α ∘ Tuple.sort α)
      (List.range idxs.length).map fun j ↦
        let start := if hj : j < idxs.length then (idxs[j] : ℕ) else 0
        let stop := if hj1 : j + 1 < idxs.length then (idxs[j + 1] : ℕ) else n
        (xs.take stop).drop start := (rfl)

/-- The number of blocks in `upfBlocks α` equals `(upfBreakIndices α).length`. -/
@[simp]
theorem upfBlocks_length {n : ℕ} (α : Fin n → Fin n) :
    (upfBlocks α).length = (upfBreakIndices α).length := by rw [upfBlocks_def]; simp

/-- `upfBlocks` is invariant under permuting preferences. -/
@[simp]
theorem upfBlocks_comp_perm {n : ℕ} (α : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    upfBlocks (α ∘ σ) = upfBlocks α := by
  rw [upfBlocks_def, upfBlocks_def, upfBreakIndices_comp_perm,
    Tuple.comp_perm_comp_sort_eq_comp_sort]

private def blockStop {n : ℕ} (α : Fin n → Fin n) (j : ℕ) : ℕ :=
  if hj1 : j + 1 < (upfBreakIndices α).length then ((upfBreakIndices α)[j + 1] : ℕ) else n

private theorem upfBlocks_getElem_eq {n : ℕ} (α : Fin n → Fin n) {j : ℕ}
    (hj : j < (upfBlocks α).length) :
    (upfBlocks α)[j] = (((List.ofFn (α ∘ Tuple.sort α)).take (blockStop α j)).drop
      ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ)) := by
  simp [upfBlocks_def, upfBlocks_length α ▸ hj, blockStop]

private theorem upfBreakIndices_lt_blockStop {n : ℕ} (α : Fin n → Fin n) {j : ℕ}
    (hj : j < (upfBreakIndices α).length) :
    ((upfBreakIndices α)[j] : ℕ) < blockStop α j ∧ blockStop α j ≤ n := by
  rw [blockStop]; split_ifs with hj1
  · exact ⟨Fin.lt_def.mp ((List.pairwise_iff_getElem.mp
      (pairwise_lt_upfBreakIndices α)) j (j + 1) hj hj1 (Nat.lt_succ_self j)),
      Nat.le_of_lt ((upfBreakIndices α)[j + 1].isLt)⟩
  · exact ⟨((upfBreakIndices α)[j]).isLt, le_rfl⟩

private theorem blockStop_le_breakIndex {n : ℕ} (α : Fin n → Fin n) {j m : ℕ}
    (hj : j < (upfBreakIndices α).length) (hm : m < (upfBreakIndices α).length) (hjm : j < m) :
    blockStop α j ≤ ((upfBreakIndices α)[m]'hm : ℕ) := by
  rw [blockStop]; split_ifs with hj1
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjm) with heq | hlt
    · simp only [← heq]; exact le_rfl
    · exact Fin.le_def.mp ((List.pairwise_iff_getElem.mp
        (pairwise_lt_upfBreakIndices α)) (j + 1) m hj1 hm hlt).le
  · omega

private theorem notMem_upfBreakIndices_of_between {n : ℕ} (α : Fin n → Fin n) {j : ℕ}
    (hj : j < (upfBreakIndices α).length) {k : Fin n}
    (h1 : ((upfBreakIndices α)[j]'hj : ℕ) < k.1) (h2 : k.1 < blockStop α j) :
    k ∉ upfBreakIndices α := by
  intro hmem; obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp hmem
  have hm_val : ((upfBreakIndices α)[m]'hm : ℕ) = k.1 := congrArg Fin.val hmeq
  have hpair := List.pairwise_iff_getElem.mp (pairwise_lt_upfBreakIndices α)
  rcases lt_trichotomy m j with hlt | rfl | hgt
  · have := Fin.lt_def.mp (hpair m j hm hj hlt); omega
  · omega
  · have := blockStop_le_breakIndex α hj hm hgt; omega

/-- Every block in `upfBlocks α` is nonempty. -/
theorem ne_nil_of_mem_upfBlocks {n : ℕ} (α : Fin n → Fin n)
    {b : List (Fin n)} (hb : b ∈ upfBlocks α) : b ≠ [] := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb; rw [upfBlocks_getElem_eq α hj]
  obtain ⟨_, hle⟩ := upfBreakIndices_lt_blockStop α (upfBlocks_length α ▸ hj)
  intro hnil
  have hlen : (((List.ofFn (α ∘ Tuple.sort α)).take (blockStop α j)).drop
      ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ)).length = 0 := by
    rw [hnil, List.length_nil]
  rw [List.length_drop, List.length_take, List.length_ofFn, min_eq_left hle] at hlen; omega

/-- Flattening `upfBlocks α` recovers `List.ofFn (α ∘ Tuple.sort α)`. -/
theorem upfBlocks_flatten {n : ℕ} {α : Fin n → Fin n} (hα : IsParkingFunction α) :
    (upfBlocks α).flatten = List.ofFn (α ∘ Tuple.sort α) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [upfBlocks_def, upfBreakIndices_def]
  · obtain ⟨hpos, h0⟩ := upfBreakIndices_getElem_zero hα hn
    let idxs := upfBreakIndices α; let xs := List.ofFn (α ∘ Tuple.sort α)
    have hpref : ∀ k : ℕ, k < idxs.length →
        ((List.range (k + 1)).map fun j ↦
          let start := if hj : j < idxs.length then (idxs[j] : ℕ) else 0
          ((xs.take (blockStop α j)).drop start)).flatten = xs.take (blockStop α k) := by
      intro k; induction k with
      | zero =>
        intro hk; rw [List.range_one, List.map_singleton, List.flatten_singleton]
        simp only [hk, ↓reduceDIte, show (idxs[0]'hk : ℕ) = 0 from h0 hk, List.drop_zero]
      | succ k ih =>
        intro hk1; have hk : k < idxs.length := Nat.lt_of_succ_lt hk1
        rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, ih hk]
        simp only [hk1, ↓reduceDIte, show blockStop α k = (idxs[k + 1]'hk1 : ℕ) from by
          simp [blockStop, idxs, hk1]]
        rw [show xs.take (idxs[k + 1]'hk1 : ℕ) =
          (xs.take (blockStop α (k + 1))).take (idxs[k + 1]'hk1 : ℕ) from by
          rw [List.take_take, min_eq_left (upfBreakIndices_lt_blockStop α hk1).1.le],
          List.take_append_drop]
    have hstop : blockStop α (idxs.length - 1) = n := by
      dsimp only [blockStop]; split_ifs with h; exacts [absurd h (by dsimp [idxs]; omega), rfl]
    have heq := hpref (idxs.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one)
    rw [Nat.sub_add_cancel hpos, hstop, List.take_of_length_le (by simp [xs])] at heq
    rw [upfBlocks_def]; exact heq

private theorem upfBlocks_getElem_length {n : ℕ} (α : Fin n → Fin n) {j : ℕ}
    (hj : j < (upfBlocks α).length) :
    ((upfBlocks α)[j]).length =
      blockStop α j - ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) := by
  rw [upfBlocks_getElem_eq α hj, List.length_drop, List.length_take, List.length_ofFn,
    min_eq_left (upfBreakIndices_lt_blockStop α (upfBlocks_length α ▸ hj)).2]

/-- Upper bound `i_j + |b_j| ≤ n` for every block of `upfBlocks α`. -/
theorem upfBreakIndices_add_length_le_n {n : ℕ} {α : Fin n → Fin n} {j : ℕ}
    (hj : j < (upfBlocks α).length) :
    ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) + ((upfBlocks α)[j]).length ≤ n := by
  obtain ⟨_, hle⟩ := upfBreakIndices_lt_blockStop α (upfBlocks_length α ▸ hj)
  rw [upfBlocks_getElem_length α hj]; omega

/-- Next-break-index identity: if `j + 1 < (upfBlocks α).length`, then `i_{j + 1} = i_j + |b_j|`. -/
theorem upfBreakIndices_succ_eq_add_length {n : ℕ} {α : Fin n → Fin n} {j : ℕ}
    (hj1 : j + 1 < (upfBlocks α).length) :
    ((upfBreakIndices α)[j + 1]'(upfBlocks_length α ▸ hj1) : ℕ) =
      ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ Nat.lt_of_succ_lt hj1) : ℕ) +
      ((upfBlocks α)[j]).length := by
  have hj := Nat.lt_of_succ_lt hj1
  have hlt := (upfBreakIndices_lt_blockStop α (upfBlocks_length α ▸ hj)).1
  rw [upfBlocks_getElem_length α hj]
  have hstop : blockStop α j = ((upfBreakIndices α)[j + 1]'(upfBlocks_length α ▸ hj1) : ℕ) := by
    simp [blockStop, upfBlocks_length α ▸ hj1]
  omega

/-- Last-block identity: if `j + 1 = (upfBlocks α).length`, then `i_j + |b_j| = n`. -/
theorem upfBreakIndices_last_add_length {n : ℕ} {α : Fin n → Fin n} {j : ℕ}
    (hj : j < (upfBlocks α).length) (hlast : j + 1 = (upfBlocks α).length) :
    ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) + ((upfBlocks α)[j]).length = n := by
  have hlt := (upfBreakIndices_lt_blockStop α (upfBlocks_length α ▸ hj)).1
  rw [upfBlocks_getElem_length α hj]
  have hstop : blockStop α j = n := by
    dsimp only [blockStop]; split_ifs with h; exacts [by rw [← upfBlocks_length] at h; omega, rfl]
  omega

private theorem comp_sort_eq_sub_one_of_between {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {j : ℕ} (hj : j < (upfBreakIndices α).length)
    {k : Fin n} (h1 : ((upfBreakIndices α)[j]'hj : ℕ) < k.1) (h2 : k.1 < blockStop α j) :
    (α (Tuple.sort α k) : ℕ) = k.1 - 1 := by
  have hnot : (α (Tuple.sort α k) : ℕ) ≠ k.1 :=
    mt mem_upfBreakIndices.mpr (notMem_upfBreakIndices_of_between α hj h1 h2)
  have hb := comp_sort_bounds hα k; omega

private theorem upfBlocks_getElem_getElem {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {j t : ℕ} (hj : j < (upfBlocks α).length)
    (ht : t < ((upfBlocks α)[j]).length) :
    (((upfBlocks α)[j])[t]'ht : ℕ) =
      ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) + (t - 1) := by
  have hj' := upfBlocks_length α ▸ hj; have hlen := upfBlocks_getElem_length α hj
  have hle_n := upfBreakIndices_add_length_le_n hj
  have hid_lt : ((upfBreakIndices α)[j]'hj' : ℕ) + t < n := by omega
  have hget : ((upfBlocks α)[j])[t]'ht =
      α (Tuple.sort α ⟨((upfBreakIndices α)[j]'hj' : ℕ) + t, hid_lt⟩) := by
    simp [upfBlocks_getElem_eq α hj]
  rw [hget]; rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have heq : (⟨((upfBreakIndices α)[j]'hj' : ℕ) + 0, hid_lt⟩ : Fin n) =
        (upfBreakIndices α)[j]'hj' := Fin.ext (by simp)
    rw [heq]; simpa using mem_upfBreakIndices.mp (List.getElem_mem hj')
  · rw [comp_sort_eq_sub_one_of_between hα hj'
      (k := ⟨((upfBreakIndices α)[j]'hj' : ℕ) + t, hid_lt⟩)
      (by dsimp only; omega) (by dsimp only; omega)]
    dsimp only; omega

/-- The head (minimum) element of block `j` of `upfBlocks α` is `(upfBreakIndices α)[j]`. -/
theorem upfBlocks_getElem_head {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {j : ℕ} (hj : j < (upfBlocks α).length) :
    ((upfBlocks α)[j]).head (ne_nil_of_mem_upfBlocks α (List.getElem_mem hj)) =
      (upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) := by
  have hpos := List.length_pos_of_ne_nil (ne_nil_of_mem_upfBlocks α (List.getElem_mem hj))
  rw [List.head_eq_getElem]; exact Fin.ext (by simpa using upfBlocks_getElem_getElem hα hj hpos)

/-- Every element in block `j` of `upfBlocks α` is at least `(upfBreakIndices α)[j]`. -/
theorem upfBreakIndices_getElem_le_of_mem_upfBlocks {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {j : ℕ} (hj : j < (upfBlocks α).length)
    {x : Fin n} (hx : x ∈ (upfBlocks α)[j]) :
    (upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) ≤ x := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  exact Fin.le_def.mpr (by rw [upfBlocks_getElem_getElem hα hj ht]; exact Nat.le_add_right _ _)

/-- A block of length `1` in `upfBlocks α` has the form `[i_j]`. -/
theorem upfBlocks_eq_singleton_of_length_eq_one {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {j : ℕ} (hj : j < (upfBlocks α).length)
    (hlen : ((upfBlocks α)[j]).length = 1) :
    (upfBlocks α)[j] = [(upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj)] := by
  refine List.ext_getElem (by simpa using hlen) fun t ht₁ _ ↦ ?_
  rcases (by omega : t = 0) with rfl
  exact Fin.ext (by simpa using upfBlocks_getElem_getElem hα hj ht₁)

/-- A block of length `2` in `upfBlocks α` has the form `[i_j, i_j]`. -/
theorem upfBlocks_eq_pair_of_length_eq_two {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {j : ℕ} (hj : j < (upfBlocks α).length)
    (hlen : ((upfBlocks α)[j]).length = 2) :
    (upfBlocks α)[j] = [(upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj),
      (upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj)] := by
  refine List.ext_getElem (by simpa using hlen) fun t ht₁ _ ↦ ?_
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
    exact Fin.ext (by simpa using upfBlocks_getElem_getElem hα hj ht₁)

/-- A block of length `≥ 3` in `upfBlocks α` has the form
`[i_j, i_j, i_j + 1, ..., i_j + |b_j| - 2]`. -/
theorem upfBlocks_eq_of_three_le_length {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {j : ℕ} (hj : j < (upfBlocks α).length)
    (hlen : 3 ≤ ((upfBlocks α)[j]).length) :
    (upfBlocks α)[j] =
      let i_j : Fin n := (upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj)
      i_j :: i_j :: List.ofFn (fun t : Fin (((upfBlocks α)[j]).length - 2) ↦
        ⟨(i_j : ℕ) + 1 + t.1, by have hle := upfBreakIndices_add_length_le_n hj; omega⟩) := by
  refine List.ext_getElem (by simp; omega) fun t ht₁ _ ↦ ?_
  rcases (by omega : t ≤ 1 ∨ 2 ≤ t) with ht1 | _
  · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;>
      exact Fin.ext (by simpa using upfBlocks_getElem_getElem hα hj ht₁)
  · obtain ⟨u, rfl⟩ : ∃ u : ℕ, t = u + 2 := ⟨t - 2, by omega⟩
    refine Fin.ext ?_; rw [upfBlocks_getElem_getElem hα hj ht₁]
    simp only [List.getElem_cons_succ, List.getElem_ofFn]; omega

private theorem mem_upfBlocks_lt_blockStop {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {j : ℕ} (hj : j < (upfBlocks α).length)
    {x : Fin n} (hx : x ∈ (upfBlocks α)[j]) :
    ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) < blockStop α j := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  have hlen := upfBlocks_getElem_length α hj; rw [upfBlocks_getElem_getElem hα hj ht]
  have := (upfBreakIndices_lt_blockStop α (upfBlocks_length α ▸ hj)).1; omega

private theorem upfBlocks_disjoint {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < (upfBlocks α).length) (hj₂ : j₂ < (upfBlocks α).length)
    (hne : j₁ ≠ j₂) {x : Fin n} (hx₁ : x ∈ (upfBlocks α)[j₁])
    (hx₂ : x ∈ (upfBlocks α)[j₂]) : False := by
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this hj₂ hj₁ hne.symm hx₂ hx₁ (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have h1 := mem_upfBlocks_lt_blockStop hα hj₁ hx₁; have h2 := mem_upfBlocks_lt_blockStop hα hj₂ hx₂
  have := blockStop_le_breakIndex α (upfBlocks_length α ▸ hj₁) (upfBlocks_length α ▸ hj₂) hlt; omega

private theorem upfBlocks_pairwise_le {n : ℕ} {α : Fin n → Fin n} {j : ℕ}
    (hj : j < (upfBlocks α).length) : ((upfBlocks α)[j]).Pairwise (· ≤ ·) := by
  rw [upfBlocks_getElem_eq α hj]
  exact (List.pairwise_iff_getElem.mpr fun _ _ _ _ hab ↦ by
    simp only [List.getElem_ofFn]; exact Tuple.monotone_sort α (Fin.le_def.mpr hab.le)).take.drop

/-! ### Bradt et al. rearrangement theorem -/

private theorem pairwise_filter_ofFn_iff {n : ℕ} {β : Type*} (f : Fin n → β)
    (P : β → Prop) [DecidablePred P] (R : β → β → Prop) :
    ((List.ofFn f).filter fun x ↦ decide (P x)).Pairwise R ↔
      ∀ p q : Fin n, p < q → P (f p) → P (f q) → R (f p) (f q) := by
  rw [List.ofFn_eq_map, List.filter_map, List.pairwise_map]
  let l := (List.finRange n).filter fun i ↦ decide (P (f i))
  have hl : l.Pairwise (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h).filter _
  refine ⟨fun h p q hpq hp hq ↦ ?_, fun h ↦ hl.imp_of_mem fun {a b} ha hb hab ↦ h a b hab
    (of_decide_eq_true (List.mem_filter.mp ha).2) (of_decide_eq_true (List.mem_filter.mp hb).2)⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mpr ⟨List.mem_finRange p,
    decide_eq_true hp⟩ : p ∈ l)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mpr ⟨List.mem_finRange q,
    decide_eq_true hq⟩ : q ∈ l)
  have hij : i < j := by
    by_contra hji
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hji) with rfl | hji'
    · exact lt_irrefl _ hpq
    · exact lt_asymm hpq ((List.pairwise_iff_getElem.mp hl) j i hj hi hji')
  exact (List.pairwise_iff_getElem.mp h) i j hi hj hij

private theorem filter_ofFn_getElem {n : ℕ} {β : Type*} (f : Fin n → β)
    (P : β → Prop) [DecidablePred P] {i : Fin n} (hi : P (f i)) :
    let t := (Finset.univ.filter fun k : Fin n ↦ P (f k) ∧ k < i).card
    ∃ ht : t < ((List.ofFn f).filter fun x ↦ decide (P x)).length,
      ((List.ofFn f).filter fun x ↦ decide (P x))[t]'ht = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    intro t; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · have ht0 : t = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
        fun k hk ↦ Fin.not_lt_zero k (Finset.mem_filter.mp hk).2.2)
      refine ⟨ht0 ▸ List.length_pos_of_ne_nil (by
        rw [List.ofFn_succ, List.filter_cons, decide_eq_true hi]; exact List.cons_ne_nil _ _), ?_⟩
      simp only [ht0, List.ofFn_succ, List.filter_cons, decide_eq_true hi]; rfl
    · obtain ⟨ht', hget'⟩ := ih (fun k ↦ f k.succ) hi
      have ht_eq : t = (Finset.univ.filter fun k : Fin n ↦ P (f k.succ) ∧ k < i').card +
          if P (f 0) then 1 else 0 := by
        dsimp only [t]; rw [Fin.card_filter_univ_succ]
        by_cases h0 : P (f 0) <;> simp [h0, Fin.succ_pos, Fin.succ_lt_succ_iff]
      rw [List.ofFn_succ, List.filter_cons]; by_cases h0 : P (f 0)
      · rw [ite_eq_left (decide_eq_true h0)]
        have ht2 : t = (Finset.univ.filter fun k : Fin n ↦ P (f k.succ) ∧ k < i').card + 1 := by
          rw [ht_eq, ite_eq_left h0]
        refine ⟨by rw [ht2, List.length_cons]; exact Nat.succ_lt_succ ht', ?_⟩
        simp_rw [ht2]; exact hget'
      · rw [ite_eq_right (by simp [h0])]
        have ht2 : t = (Finset.univ.filter fun k : Fin n ↦ P (f k.succ) ∧ k < i').card := by
          rw [ht_eq, ite_eq_right h0, add_zero]
        refine ⟨by rw [ht2]; exact ht', ?_⟩
        simp_rw [ht2]; exact hget'

private theorem getElem_of_filter_ofFn_eq {n : ℕ} {β : Type*} [DecidableEq β] (σ : Fin n → β)
    {b : List β} (hfeq : (List.ofFn σ).filter (fun x ↦ decide (x ∈ b)) = b)
    {i : Fin n} (hmem : σ i ∈ b) :
    let t := (Finset.univ.filter fun r : Fin n ↦ σ r ∈ b ∧ r < i).card
    ∃ ht : t < b.length, b[t]'ht = σ i := by
  obtain ⟨ht, hget⟩ := filter_ofFn_getElem σ (· ∈ b) hmem
  have hcongr : ∀ {l₁ l₂ : List β} (h : l₁ = l₂) {k : ℕ} (hk : k < l₁.length),
      l₂[k]'(congrArg List.length h ▸ hk) = l₁[k]'hk := by rintro l _ rfl _ _; rfl
  exact ⟨congrArg List.length hfeq ▸ ht, (hcongr hfeq ht).trans hget⟩

private theorem flatten_filter_mem_eq {β : Type*} [DecidableEq β] :
    ∀ (L : List (List β)) (k : ℕ) (hk : k < L.length),
      (∀ j (hj : j < L.length), j ≠ k → ∀ x ∈ L[j]'hj, x ∉ L[k]'hk) →
      (L.flatten.filter fun x ↦ decide (x ∈ L[k]'hk)) = L[k]'hk
  | [], k, hk, _ => absurd hk (Nat.not_lt_zero k)
  | a :: rest, 0, _, hdisj => by
    have hrest : rest.flatten.filter (fun x ↦ decide (x ∈ a)) = [] := by
      rw [List.filter_flatten, List.flatten_eq_nil_iff]
      intro y hy; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      exact List.filter_eq_nil_iff.mpr fun x hx ↦
        by simpa using hdisj (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_ne_zero j) x hx
    simp [hrest]
  | a :: rest, k + 1, hk, hdisj => by
    have ha : a.filter (fun x ↦ decide (x ∈ rest[k]'(Nat.lt_of_succ_lt_succ hk))) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx ↦
        by simpa using hdisj 0 (Nat.zero_lt_succ _) (Nat.zero_ne_add_one k) x hx
    rw [List.flatten_cons, List.filter_append]
    exact (congrArg (· ++ _) ha).trans ((List.nil_append _).trans
      (flatten_filter_mem_eq rest k (Nat.lt_of_succ_lt_succ hk)
        fun j hj hne ↦ hdisj (j + 1) (Nat.succ_lt_succ hj) (by omega)))

private theorem filter_flatten_upfBlocks_eq {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {j₀ : ℕ} (hj₀ : j₀ < (upfBlocks α).length) :
    ((upfBlocks α).flatten.filter fun x ↦ decide (x ∈ (upfBlocks α)[j₀])) =
      (upfBlocks α)[j₀] :=
  flatten_filter_mem_eq (upfBlocks α) j₀ hj₀ fun _ hj hne _ hx hx₀ ↦
    upfBlocks_disjoint hα hj hj₀ hne hx hx₀

private theorem length_filter_ofFn {n : ℕ} {β : Type*} (f : Fin n → β)
    (P : β → Prop) [DecidablePred P] :
    ((List.ofFn f).filter fun x ↦ decide (P x)).length =
      (Finset.univ.filter fun i : Fin n ↦ P (f i)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
    have ih' := ih (fun i ↦ f i.succ)
    by_cases h0 : P (f 0)
    · rw [ite_eq_left (decide_eq_true h0), List.length_cons, ite_eq_left h0]; omega
    · rw [ite_eq_right (by simp [h0]), ite_eq_right h0]; exact ih'

private theorem card_filter_rearr_eq_sort {n : ℕ} {α σ : Fin n → Fin n}
    (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ) (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin n ↦ P (σ i)).card =
      (Finset.univ.filter fun k : Fin n ↦ P (α (Tuple.sort α k))).card := by
  obtain ⟨τ, rfl⟩ := hσ
  exact Finset.card_equiv (τ.trans (Tuple.sort α).symm) fun i ↦ by simp

private theorem perm_ofFn_rearrangement {n : ℕ} {α σ : Fin n → Fin n}
    (hpf : IsParkingFunction α) (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ) :
    List.Perm (List.ofFn σ) (upfBlocks α).flatten := by
  obtain ⟨τ, rfl⟩ := hσ; rw [upfBlocks_flatten hpf]
  exact (τ.ofFn_comp_perm α).trans ((Tuple.sort α).ofFn_comp_perm α).symm

private theorem filter_mem_upfBlocks_perm {n : ℕ} {α σ : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ)
    {j : ℕ} (hj : j < (upfBlocks α).length) :
    List.Perm ((List.ofFn σ).filter fun x ↦ decide (x ∈ (upfBlocks α)[j])) (upfBlocks α)[j] := by
  have h := (perm_ofFn_rearrangement hα.isParkingFunction hσ).filter
    (fun x ↦ decide (x ∈ (upfBlocks α)[j]))
  rwa [filter_flatten_upfBlocks_eq hα hj] at h

private theorem card_filter_mem_upfBlocks {n : ℕ} {α σ : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ)
    {j : ℕ} (hj : j < (upfBlocks α).length) :
    (Finset.univ.filter fun i : Fin n ↦ σ i ∈ (upfBlocks α)[j]).card =
      ((upfBlocks α)[j]).length := by
  have h1 : (Finset.univ.filter fun i : Fin n ↦ σ i ∈ (upfBlocks α)[j]).card =
      ((List.ofFn σ).filter fun x ↦ decide (x ∈ (upfBlocks α)[j])).length := by
    convert (length_filter_ofFn σ (· ∈ (upfBlocks α)[j])).symm
  rw [h1]; exact (filter_mem_upfBlocks_perm hα hσ hj).length_eq

private theorem mem_upfBlocks_iff_bounds {n : ℕ} {α σ : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ)
    {j : ℕ} (hj : j < (upfBlocks α).length) (x : Fin n) (hx : ∃ i : Fin n, σ i = x) :
    x ∈ (upfBlocks α)[j] ↔
      ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) ≤ (x : ℕ) ∧
        (x : ℕ) < blockStop α j := by
  refine ⟨mem_upfBlocks_lt_blockStop hα hj, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨b, hb, hxb⟩ :=
    List.mem_flatten.mp ((perm_ofFn_rearrangement hα.isParkingFunction hσ).mem_iff.mp
    (List.mem_ofFn.mpr ⟨i, rfl⟩))
  obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hb
  have hbds' := mem_upfBlocks_lt_blockStop hα hj' hxb
  have hj_eq : j' = j := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := blockStop_le_breakIndex α (upfBlocks_length α ▸ hj') (upfBlocks_length α ▸ hj) hlt
      omega
    · have := blockStop_le_breakIndex α (upfBlocks_length α ▸ hj) (upfBlocks_length α ▸ hj') hlt
      omega
  subst hj_eq; exact hxb

private theorem card_filter_lt_breakIndex {n : ℕ} {α σ : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ)
    {j : ℕ} (hj : j < (upfBlocks α).length) :
    let start := ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ)
    (Finset.univ.filter fun i : Fin n ↦ (σ i : ℕ) < start).card = start := by
  intro start; have hj' := upfBlocks_length α ▸ hj
  rw [card_filter_rearr_eq_sort hσ fun x : Fin n ↦ (x : ℕ) < start]
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ (α (Tuple.sort α k) : ℕ) < start) =
      Finset.univ.filter fun k : Fin n ↦ k.1 < start := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · intro hk; by_contra hk_ge
      have hmono := Fin.le_def.mp (Tuple.monotone_sort α (Fin.le_def.mpr (Nat.le_of_not_lt hk_ge)))
      have hmem : (α (Tuple.sort α ((upfBreakIndices α)[j]'hj')) : ℕ) = start :=
        mem_upfBreakIndices.mp (List.getElem_mem hj')
      dsimp only [Function.comp_apply] at hmono; omega
    · exact fun hk ↦ lt_of_le_of_lt (Fin.le_def.mp
        ((isParkingFunction_iff_comp_sort_le α).mp hα.isParkingFunction k)) hk
  rw [hfilt]; exact card_filter_Ico_fin 0 start ((upfBreakIndices α)[j]'hj').isLt.le

private theorem parkingOutcome_in_block_iff {n : ℕ} {α σ : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ)
    (hpfσ : IsParkingFunction σ) {j : ℕ} (hj : j < (upfBlocks α).length) (i : Fin n) :
    ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) ≤
        (parkingOutcome hpfσ i : ℕ) ∧ (parkingOutcome hpfσ i : ℕ) < blockStop α j ↔
      σ i ∈ (upfBlocks α)[j] := by
  have h1 := parkingOutcome_lt_iff_of_card_lt_eq hpfσ (card_filter_lt_breakIndex hα hσ hj) i
  have hstop_card : (Finset.univ.filter fun r : Fin n ↦ (σ r : ℕ) < blockStop α j).card =
      blockStop α j := by
    by_cases hj1 : j + 1 < (upfBlocks α).length
    · rw [show blockStop α j = ((upfBreakIndices α)[j + 1]'(upfBlocks_length α ▸ hj1) : ℕ) by
        simp [blockStop, upfBlocks_length α ▸ hj1]]
      exact card_filter_lt_breakIndex hα hσ hj1
    · rw [show blockStop α j = n by simp [blockStop, show ¬ j + 1 < (upfBreakIndices α).length from
        by simpa [upfBlocks_length] using hj1]]
      have hfilt : (Finset.univ.filter fun r : Fin n ↦ (σ r : ℕ) < n) = Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact (σ r).isLt
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have h2 := parkingOutcome_lt_iff_of_card_lt_eq hpfσ hstop_card i
  rw [mem_upfBlocks_iff_bounds hα hσ hj (σ i) ⟨i, rfl⟩]; omega

private theorem unique_car_of_gt_breakIndex {n : ℕ} {α σ : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ)
    {j : ℕ} (hj : j < (upfBlocks α).length) {p : Fin n} (hp : σ p ∈ (upfBlocks α)[j])
    (hgt : ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) < (σ p : ℕ)) :
    ∀ r : Fin n, σ r = σ p → r = p := by
  have hnot_brk : σ p ∉ upfBreakIndices α :=
    notMem_upfBreakIndices_of_between α (upfBlocks_length α ▸ hj) hgt
      (mem_upfBlocks_lt_blockStop hα hj hp).2
  have hle1 : (Finset.univ.filter fun k : Fin n ↦ σ k = σ p).card ≤ 1 := by
    rw [card_filter_rearr_eq_sort hσ fun x : Fin n ↦ x = σ p]
    refine (Finset.card_le_card
      (t := Finset.univ.filter fun k : Fin n ↦ k.1 = (σ p : ℕ) + 1) ?_).trans
      (Finset.card_le_one.mpr fun a ha b hb ↦
        Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    intro k hk
    have heq := (Finset.mem_filter.mp hk).2; have hb := comp_sort_bounds hα k
    have hne : k.1 ≠ (σ p : ℕ) := fun hku ↦ hnot_brk (by
      have hke : k = σ p := Fin.ext hku; rw [← hke, mem_upfBreakIndices, heq, hku])
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by have := congrArg Fin.val heq; omega⟩
  intro r hr; by_contra hrp
  have h2 : 2 ≤ (Finset.univ.filter fun k : Fin n ↦ σ k = σ p).card :=
    (Finset.card_pair hrp).symm.trans_le (Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx <;> simp_all)
  omega

private theorem card_filter_comp_sort_Ico {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {j : ℕ} (hj : j < (upfBlocks α).length)
    {m u : ℕ} (hm : ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) ≤ m)
    (hsu : ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) < u)
    (hu : u + 1 < blockStop α j) :
    (Finset.univ.filter fun k : Fin n ↦ m ≤ (α (Tuple.sort α k) : ℕ) ∧
      (α (Tuple.sort α k) : ℕ) < u).card =
      if m = ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) then u + 1 - m else u - m := by
  have hj' := upfBlocks_length α ▸ hj; let start := ((upfBreakIndices α)[j]'hj' : ℕ)
  have hstop_le := (upfBreakIndices_lt_blockStop α hj').2
  have hstart_eq : (α (Tuple.sort α ((upfBreakIndices α)[j]'hj')) : ℕ) = start :=
    mem_upfBreakIndices.mp (List.getElem_mem hj')
  let lo := if m = start then start else m + 1
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ m ≤ (α (Tuple.sort α k) : ℕ) ∧
      (α (Tuple.sort α k) : ℕ) < u) =
      Finset.univ.filter fun k : Fin n ↦ lo ≤ k.1 ∧ k.1 < u + 1 := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lo]
    rcases lt_trichotomy k.1 start with hk1 | hk1 | hk1
    · have := lt_of_le_of_lt (Fin.le_def.mp
        ((isParkingFunction_iff_comp_sort_le α).mp hα.isParkingFunction k)) hk1
      split_ifs <;> omega
    · have hk' : k = (upfBreakIndices α)[j]'hj' := Fin.ext hk1
      rw [hk', hstart_eq]; split_ifs <;> omega
    · by_cases hk2 : k.1 ≤ u
      · have := comp_sort_eq_sub_one_of_between hα hj' (k := k) hk1 (by omega)
        split_ifs <;> omega
      · have hm1 := Fin.le_def.mp (Tuple.monotone_sort α
          (Fin.le_def.mpr (by omega : u + 1 ≤ k.1) : (⟨u + 1, by omega⟩ : Fin n) ≤ k))
        have hval := comp_sort_eq_sub_one_of_between hα hj' (k := ⟨u + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)
        dsimp only [Function.comp_apply] at hm1 hval; split_ifs <;> omega
  rw [hfilt]
  by_cases hmu : m < u
  · have hlo_le : lo ≤ u + 1 := by dsimp [lo]; split_ifs <;> omega
    rw [card_filter_Ico_fin lo (u + 1) (by omega)]; dsimp [lo, start]; split_ifs <;> omega
  · have hne : m ≠ start := by omega
    rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have := (Finset.mem_filter.mp hk).2; dsimp [lo] at this; split_ifs at this <;> omega)]
    simp only [hne, start, ↓reduceIte]; omega

private theorem unitPF_rearrangement_to_monotone {n : ℕ} {α σ : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ)
    (hunit : IsUnitIntervalParkingFunction σ) :
    ∀ b ∈ upfBlocks α, ∀ p q : Fin n, p < q → σ p ∈ b → σ q ∈ b → σ p ≤ σ q := by
  intro b hb p q hpq hp hq; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb; by_contra hnot
  have hqp : σ q < σ p := lt_of_not_ge hnot; have hj' := upfBlocks_length α ▸ hj
  let start := ((upfBreakIndices α)[j]'hj' : ℕ); let u := σ p
  have hpb := mem_upfBlocks_lt_blockStop hα hj hp; have hqb := mem_upfBlocks_lt_blockStop hα hj hq
  have hstart_lt_u : start < u.1 := lt_of_le_of_lt hqb.1 (Fin.lt_def.mp hqp)
  have hu_le_stop : u.1 + 1 < blockStop α j := by
    obtain ⟨t, ht, htu⟩ := List.mem_iff_getElem.mp hp
    have htv := upfBlocks_getElem_getElem hα hj ht; have hlen := upfBlocks_getElem_length α hj
    have hlt := (upfBreakIndices_lt_blockStop α hj').1
    have htu_v : ((upfBlocks α)[j])[t].1 = u.1 := congrArg Fin.val htu; omega
  have huniq_u := unique_car_of_gt_breakIndex hα hσ hj hp hstart_lt_u
  have hpf := hunit.isParkingFunction
  have hdisp := (isUnitIntervalParkingFunction_iff_carDisplacement_le_one hpf).mp hunit
  let T_cars := Finset.univ.filter fun r : Fin n ↦ start ≤ (σ r : ℕ) ∧ (σ r : ℕ) < u.1
  let I := Finset.univ.filter fun s : Fin n ↦ start ≤ (s : ℕ) ∧ (s : ℕ) ≤ u.1
  have himg_eq : T_cars.image (parkingOutcome hpf) = I := by
    refine Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) ?_
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs; have hr' := (Finset.mem_filter.mp hr).2
      have hpb_r := (parkingOutcome_in_block_iff hα hσ hpf hj r).mpr
        ((mem_upfBlocks_iff_bounds hα hσ hj (σ r) ⟨r, rfl⟩).mpr ⟨hr'.1, by omega⟩)
      have hadd := add_carDisplacement hpf r; have hdr := hdisp r
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb_r.1, by omega⟩
    · rw [Finset.card_image_of_injective _ (parkingOutcome hpf).injective,
        card_filter_rearr_eq_sort hσ fun x : Fin n ↦ start ≤ (x : ℕ) ∧ (x : ℕ) < u.1,
        show I = Finset.univ.filter fun s : Fin n ↦ start ≤ (s : ℕ) ∧ (s : ℕ) < u.1 + 1 from by
          ext s; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        card_filter_Ico_fin start (u.1 + 1) u.isLt]
      rw [card_filter_comp_sort_Ico hα hj le_rfl hstart_lt_u hu_le_stop]
      simp only [↓reduceIte]
      dsimp only [start]
      omega
  have hu_lt_πp : u < parkingOutcome hpf p := lt_of_le_of_ne (le_parkingOutcome hpf p) fun heq ↦ by
    have hmem : parkingOutcome hpf p ∈ T_cars.image (parkingOutcome hpf) :=
      himg_eq ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hpb.1, heq ▸ le_rfl⟩ :
        parkingOutcome hpf p ∈ I)
    obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmem
    exact Nat.lt_irrefl u.1 ((Finset.mem_filter.mp ((parkingOutcome hpf).injective hreq ▸ hr)).2.2)
  let S := (Finset.Icc start u.1).filter fun m ↦
    ∀ s : Fin n, m ≤ s.1 → s.1 ≤ u.1 → (parkingOutcome hpf).symm s < p
  have hS : S.Nonempty := ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hstart_lt_u.le, le_rfl⟩,
    fun s hs1 hs2 ↦ (Fin.ext (le_antisymm hs2 hs1) : s = u) ▸
      parkingOutcome_symm_lt_of_lt hpf le_rfl hu_lt_πp⟩⟩
  let m := S.min' hS
  have hm_bds := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem S hS)).1
  have hm_occ : ∀ s : Fin n, m ≤ s.1 → s.1 ≤ u.1 → (parkingOutcome hpf).symm s < p :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  by_cases hms : m = start
  · have hq_T : q ∈ T_cars := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqb.1, Fin.lt_def.mp hqp⟩
    have hqs_I := (Finset.mem_filter.mp (himg_eq ▸ Finset.mem_image_of_mem _ hq_T)).2
    have hqp' := hm_occ (parkingOutcome hpf q) (by rw [hms]; exact hqs_I.1) hqs_I.2
    rw [(parkingOutcome hpf).symm_apply_apply] at hqp'; exact absurd (lt_trans hpq hqp')
      (lt_irrefl p)
  · have hsm : start < m := lt_of_le_of_ne hm_bds.1 (Ne.symm hms); have hm_le_u : m ≤ u.1 :=
    hm_bds.2
    let pred : Fin n := ⟨m - 1, by omega⟩
    have hp_le_pred : p ≤ (parkingOutcome hpf).symm pred := by
      by_contra hlt; push Not at hlt
      exact absurd (Finset.min'_le S (m - 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun s hs1 hs2 ↦ (eq_or_lt_of_le hs1).elim
          (fun h ↦ (Fin.ext (by dsimp [pred]; omega) : s = pred) ▸ hlt)
          fun h ↦ hm_occ s (by omega) hs2⟩)) (by omega)
    let J := Finset.univ.filter fun s : Fin n ↦ m ≤ s.1 ∧ s.1 ≤ u.1
    let C := Finset.univ.filter fun r : Fin n ↦ m ≤ (σ r : ℕ) ∧ (σ r : ℕ) < u.1
    have hJC : J.card ≤ C.card := by
      refine Finset.card_le_card_of_injOn (parkingOutcome hpf).symm (fun s hs ↦ ?_)
        (parkingOutcome hpf).symm.injective.injOn
      have hs_bds := (Finset.mem_filter.mp hs).2
      have hrp : (parkingOutcome hpf).symm s < p := hm_occ s hs_bds.1 hs_bds.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · by_contra hlt
        have hlt_symm := parkingOutcome_symm_lt_of_lt hpf
          (Fin.le_def.mpr (by dsimp [pred]; omega) : σ ((parkingOutcome hpf).symm s) ≤ pred)
          (by
            rw [(parkingOutcome hpf).apply_symm_apply]
            exact Fin.lt_def.mpr (by dsimp [pred]; omega))
        exact absurd (lt_of_le_of_lt hp_le_pred (lt_trans hlt_symm hrp)) (lt_irrefl p)
      · have hle_s : (σ ((parkingOutcome hpf).symm s) : ℕ) ≤ u.1 :=
          (Fin.le_def.mp (le_parkingOutcome hpf ((parkingOutcome hpf).symm s))).trans
            (by rw [(parkingOutcome hpf).apply_symm_apply]; exact hs_bds.2)
        exact lt_of_le_of_ne hle_s fun heq ↦
          absurd (huniq_u ((parkingOutcome hpf).symm s) (Fin.ext heq)) (Fin.ne_of_lt hrp)
    have hJ_card : J.card = u.1 + 1 - m := card_filter_Ico_fin m (u.1 + 1) u.isLt
    have hC_card : C.card = u.1 - m := by
      rw [card_filter_rearr_eq_sort hσ fun x : Fin n ↦ m ≤ (x : ℕ) ∧ (x : ℕ) < u.1]
      have hco := card_filter_comp_sort_Ico hα hj hsm.le hstart_lt_u hu_le_stop
      simp only [hms, start, ↓reduceIte] at hco; exact hco
    omega

private theorem filter_eq_to_unitPF {n : ℕ} {α σ : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ)
    (hfilt : ∀ b ∈ upfBlocks α, (List.ofFn σ).filter (fun x ↦ decide (x ∈ b)) = b) :
    IsUnitIntervalParkingFunction σ := by
  have hpfσ : IsParkingFunction σ := by
    obtain ⟨τ, rfl⟩ := hσ; exact (isParkingFunction_comp_equiv α τ).mpr hα.isParkingFunction
  refine (isUnitIntervalParkingFunction_iff_carDisplacement_le_one hpfσ).mpr ?_
  have hpos : ∀ k : ℕ, ∀ hk : k < n, ∀ (j : ℕ) (hj : j < (upfBlocks α).length),
      σ ⟨k, hk⟩ ∈ (upfBlocks α)[j] →
      (parkingOutcome hpfσ ⟨k, hk⟩ : ℕ) =
        ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) +
          (Finset.univ.filter fun r : Fin n ↦ σ r ∈ (upfBlocks α)[j] ∧ r < ⟨k, hk⟩).card := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk j hj hmem; have hj' := upfBlocks_length α ▸ hj
      let start := ((upfBreakIndices α)[j]'hj' : ℕ)
      let R := Finset.univ.filter fun r : Fin n ↦ σ r ∈ (upfBlocks α)[j] ∧ r < ⟨k, hk⟩
      let t := R.card
      have ht_lt : t < ((upfBlocks α)[j]).length := by
        rw [← card_filter_mem_upfBlocks hα hσ hj]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.1⟩, fun heq ↦ by
            have hmem_in : ⟨k, hk⟩ ∈ Finset.univ.filter fun r : Fin n ↦ σ r ∈ (upfBlocks α)[j] :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
            rw [← heq] at hmem_in
            exact Nat.lt_irrefl k (Fin.lt_def.mp (Finset.mem_filter.mp hmem_in).2.2)⟩)
      have hlen_le := upfBreakIndices_add_length_le_n hj
      have hst_le : start + t ≤ n := by dsimp [start]; omega
      let target : Fin n := ⟨start + t, by omega⟩
      let I_t := Finset.univ.filter fun s : Fin n ↦ start ≤ s.1 ∧ s.1 < start + t
      have himg_eq : R.image (parkingOutcome hpfσ) = I_t := by
        refine Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) ?_
        · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs; have hr' := (Finset.mem_filter.mp hr).2
          have hr_val := ih r.1 (Fin.lt_def.mp hr'.2) r.2 j hj (by simpa [Fin.eta] using hr'.1)
          have hlt_t : (Finset.univ.filter fun u : Fin n ↦
              σ u ∈ (upfBlocks α)[j] ∧ u < r).card < t :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1,
                lt_trans (Finset.mem_filter.mp hu).2.2 hr'.2⟩, fun heq ↦ by
              have hmr : r ∈ R := hr; rw [← heq] at hmr
              exact lt_irrefl r (Finset.mem_filter.mp hmr).2.2⟩)
          simp only [Fin.eta] at hr_val
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
        · rw [Finset.card_image_of_injective _ (parkingOutcome hpfσ).injective,
            card_filter_Ico_fin start (start + t) hst_le]; omega
      have hocc_in : ∀ s : Fin n, start ≤ s.1 → s.1 < blockStop α j →
          ((∃ r : Fin n, r < ⟨k, hk⟩ ∧ parkingOutcome hpfσ r = s) ↔ s.1 < start + t) := by
        intro s hs1 hs2; constructor
        · rintro ⟨r, hrk, rfl⟩
          have hmem_img : parkingOutcome hpfσ r ∈ R.image (parkingOutcome hpfσ) :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r,
              (parkingOutcome_in_block_iff hα hσ hpfσ hj r).mp ⟨hs1, hs2⟩, hrk⟩)
          rw [himg_eq] at hmem_img
          exact (Finset.mem_filter.mp hmem_img).2.2
        · intro hslt
          have hs_mem : s ∈ R.image (parkingOutcome hpfσ) :=
            himg_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs1, hslt⟩
          obtain ⟨r, hrR, hrs⟩ := Finset.mem_image.mp hs_mem
          exact ⟨r, (Finset.mem_filter.mp hrR).2.2, hrs⟩
      obtain ⟨ht_lt', hσk_eq⟩ := getElem_of_filter_ofFn_eq σ (hfilt _ (List.getElem_mem hj)) hmem
      have hσk_val : (σ ⟨k, hk⟩ : ℕ) = start + (t - 1) :=
        congrArg Fin.val hσk_eq.symm |>.trans (upfBlocks_getElem_getElem hα hj ht_lt')
      have hlen_j := upfBlocks_getElem_length α hj
      have hlt_stop := (upfBreakIndices_lt_blockStop α hj').1
      have htarget_lt : target.1 < blockStop α j := by dsimp [target, start]; omega
      rw [parkingOutcome_eq_of_minimal hpfσ
        (Fin.le_def.mpr (show (σ ⟨k, hk⟩ : ℕ) ≤ target.1 by dsimp [target]; omega))
        (fun r hr hreq ↦ by
          have h1 := (hocc_in target (by dsimp [target]; omega) htarget_lt).mp ⟨r, hr, hreq⟩
          dsimp [target] at h1; omega)
        (fun s hs1 hs2 ↦ by
          have := Fin.le_def.mp hs1
          exact (hocc_in s (by omega) (lt_of_lt_of_le (Fin.lt_def.mp hs2) htarget_lt.le)).mpr
            (Fin.lt_def.mp hs2))]
  intro i
  obtain ⟨b, hb, hmem⟩ :=
    List.mem_flatten.mp ((perm_ofFn_rearrangement hα.isParkingFunction hσ).mem_iff.mp
    (List.mem_ofFn.mpr ⟨i, rfl⟩))
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hpark := hpos i.1 i.2 j hj hmem
  obtain ⟨ht_lt, hσi_eq⟩ := getElem_of_filter_ofFn_eq σ (hfilt _ (List.getElem_mem hj)) hmem
  have hσi_val : (σ i : ℕ) =
      ((upfBreakIndices α)[j]'(upfBlocks_length α ▸ hj) : ℕ) +
        ((Finset.univ.filter fun r : Fin n ↦ σ r ∈ (upfBlocks α)[j] ∧ r < i).card - 1) :=
    congrArg Fin.val hσi_eq.symm |>.trans (upfBlocks_getElem_getElem hα hj ht_lt)
  simp only [Fin.eta] at hpark; rw [carDisplacement_def, hpark, hσi_val]; omega

/-- A rearrangement `σ` of a unit interval parking function `α` is itself a
unit interval parking function iff every block `b` of `upfBlocks α`
appears in `List.ofFn σ` in the exact order `b`. -/
theorem isUnitIntervalParkingFunction_rearrangement_iff_filter_eq {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {σ : Fin n → Fin n}
    (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ) :
    IsUnitIntervalParkingFunction σ ↔
      ∀ b ∈ upfBlocks α, (List.ofFn σ).filter (fun x ↦ decide (x ∈ b)) = b := by
  constructor
  · intro hunit b hb; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    exact List.Perm.eq_of_pairwise'
      ((pairwise_filter_ofFn_iff σ (· ∈ (upfBlocks α)[j]) (· ≤ ·)).mpr
        (unitPF_rearrangement_to_monotone hα hσ hunit _ (List.getElem_mem hj)))
      (upfBlocks_pairwise_le hj) (filter_mem_upfBlocks_perm hα hσ hj)
  · exact filter_eq_to_unitPF hα hσ

/-- A rearrangement `σ` of a unit interval parking function `α` is itself a
unit interval parking function iff entries of `σ` belonging to each
block of `upfBlocks α` appear in weakly increasing order. -/
theorem isUnitIntervalParkingFunction_rearrangement_iff_monotone_blocks {n : ℕ}
    {α : Fin n → Fin n} (hα : IsUnitIntervalParkingFunction α) {σ : Fin n → Fin n}
    (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ) :
    IsUnitIntervalParkingFunction σ ↔
      ∀ b ∈ upfBlocks α, ∀ p q : Fin n, p < q → σ p ∈ b → σ q ∈ b → σ p ≤ σ q := by
  rw [isUnitIntervalParkingFunction_rearrangement_iff_filter_eq hα hσ]; constructor
  · intro h b hb p q hpq hp hq; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hp1 := upfBlocks_pairwise_le (α := α) hj; rw [← h _ (List.getElem_mem hj)] at hp1
    exact (pairwise_filter_ofFn_iff σ (· ∈ (upfBlocks α)[j]) (· ≤ ·)).mp hp1 p q hpq hp hq
  · intro h b hb; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    exact List.Perm.eq_of_pairwise'
      ((pairwise_filter_ofFn_iff σ (· ∈ (upfBlocks α)[j]) (· ≤ ·)).mpr (h _ (List.getElem_mem hj)))
      (upfBlocks_pairwise_le hj) (filter_mem_upfBlocks_perm hα hσ hj)

/-! ### Block-index assignment and fiber reconstruction -/

private def upfBlockIndexSet {n : ℕ} (α : Fin n → Fin n) (x : Fin n) :
    Finset (Fin (upfBlocks α).length) :=
  Finset.univ.filter fun j ↦ ((upfBreakIndices α)[j.1]'(upfBlocks_length α ▸ j.2) : ℕ) ≤ x.1

private theorem upfBlockIndexSet_nonempty {n : ℕ} {α : Fin n → Fin n}
    (hα : IsParkingFunction α) (x : Fin n) : (upfBlockIndexSet α x).Nonempty :=
  ⟨⟨0, (upfBlocks_length α).symm ▸ (upfBreakIndices_getElem_zero hα x.pos).1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [(upfBreakIndices_getElem_zero hα x.pos).2 _]; exact Nat.zero_le _⟩⟩

/-- Index of the block in `upfBlocks α` whose break-index interval contains `x : Fin n`. -/
def upfBlockIndex {n : ℕ} {α : Fin n → Fin n} (hα : IsParkingFunction α)
    (x : Fin n) : Fin (upfBlocks α).length :=
  (upfBlockIndexSet α x).max' (upfBlockIndexSet_nonempty hα x)

private theorem upfBlockIndex_bounds {n : ℕ} {α : Fin n → Fin n}
    (hα : IsParkingFunction α) (x : Fin n) :
    let j := upfBlockIndex hα x
    ((upfBreakIndices α)[j.1]'(upfBlocks_length α ▸ j.2) : ℕ) ≤ x.1 ∧ x.1 < blockStop α j.1 := by
  let j := upfBlockIndex hα x
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem _ (upfBlockIndexSet_nonempty hα x))).2, ?_⟩
  rw [blockStop]; split_ifs with hj1
  · by_contra hge
    have hj1' : j.1 + 1 < (upfBlocks α).length := by simpa [upfBlocks_length] using hj1
    have hle := Finset.le_max' (upfBlockIndexSet α x) (⟨j.1 + 1, hj1'⟩ : Fin (upfBlocks α).length)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩)
    exact absurd (Fin.le_def.mp hle) (by change ¬ j.1 + 1 ≤ j.1; omega)
  · exact x.isLt

/-- For any rearrangement `σ` of `α`, `σ i` belongs to block `upfBlockIndex hα.isParkingFunction
(σ i)` of `upfBlocks α`. -/
theorem mem_upfBlocks_upfBlockIndex {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {σ : Fin n → Fin n}
    (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ) (i : Fin n) :
    σ i ∈ (upfBlocks α)[(upfBlockIndex hα.isParkingFunction (σ i)).1] :=
  (mem_upfBlocks_iff_bounds hα hσ _ (σ i) ⟨i, rfl⟩).mpr
    (upfBlockIndex_bounds hα.isParkingFunction (σ i))

/-- If `x ∈ (upfBlocks α)[j.1]`, then `upfBlockIndex hα.isParkingFunction x = j`. -/
theorem upfBlockIndex_eq_of_mem {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {j : Fin (upfBlocks α).length} {x : Fin n}
    (hx : x ∈ (upfBlocks α)[j.1]) : upfBlockIndex hα.isParkingFunction x = j := by
  have hb1 := mem_upfBlocks_lt_blockStop hα j.2 hx
  have hb2 := upfBlockIndex_bounds hα.isParkingFunction x
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := blockStop_le_breakIndex α
      (upfBlocks_length α ▸ (upfBlockIndex hα.isParkingFunction x).2)
      (upfBlocks_length α ▸ j.2) hlt
    omega
  · have := blockStop_le_breakIndex α (upfBlocks_length α ▸ j.2)
      (upfBlocks_length α ▸ (upfBlockIndex hα.isParkingFunction x).2) hlt; omega

private theorem mem_upfBlocks_iff_upfBlockIndex {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {σ : Fin n → Fin n}
    (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ) (j : Fin (upfBlocks α).length) (r : Fin n) :
    σ r ∈ (upfBlocks α)[j.1] ↔ upfBlockIndex hα.isParkingFunction (σ r) = j :=
  ⟨fun hx ↦ upfBlockIndex_eq_of_mem hα hx, fun hx ↦ by
    have hv : j.1 = (upfBlockIndex hα.isParkingFunction (σ r)).1 := congrArg Fin.val hx.symm
    simp_rw [hv]; exact mem_upfBlocks_upfBlockIndex hα hσ r⟩

/-- Fiber cardinality of `i ↦ upfBlockIndex hα.isParkingFunction (σ i)` for any
rearrangement `σ` of `α`. -/
theorem card_filter_upfBlockIndex_eq {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) {σ : Fin n → Fin n}
    (hσ : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ) (j : Fin (upfBlocks α).length) :
    (Finset.univ.filter fun i : Fin n ↦ upfBlockIndex hα.isParkingFunction (σ i) = j).card =
      ((upfBlocks α)[j.1]).length := by
  rw [show (Finset.univ.filter fun i : Fin n ↦ upfBlockIndex hα.isParkingFunction (σ i) = j) =
    Finset.univ.filter fun i : Fin n ↦ σ i ∈ (upfBlocks α)[j.1] from by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_upfBlocks_iff_upfBlockIndex hα hσ j i).symm]
  exact card_filter_mem_upfBlocks hα hσ j.2

/-- Reconstructs a unit interval parking function `σ` from a block-assignment
function `f : Fin n → Fin (upfBlocks α).length` matching the block lengths of `upfBlocks α`. -/
theorem reconstructFromFiber_spec {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (f : Fin n → Fin (upfBlocks α).length)
    (hf : ∀ j : Fin (upfBlocks α).length,
      (Finset.univ.filter fun i : Fin n ↦ f i = j).card = ((upfBlocks α)[j.1]).length) :
    let pos : Fin n → ℕ := fun i ↦ (Finset.univ.filter fun i' : Fin n ↦ f i' = f i ∧ i' < i).card
    have hpos_lt : ∀ i : Fin n, pos i < ((upfBlocks α)[(f i).1]).length := fun i ↦ by
      rw [← hf (f i)]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.1⟩, fun heq ↦ by
          have hi_mem : i ∈ Finset.univ.filter fun i' : Fin n ↦ f i' = f i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
          rw [← heq] at hi_mem; exact lt_irrefl i (Finset.mem_filter.mp hi_mem).2.2⟩)
    let σ : Fin n → Fin n := fun i ↦ ((upfBlocks α)[(f i).1])[pos i]'(hpos_lt i)
    IsUnitIntervalParkingFunction σ ∧ (∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ) ∧
      ∀ i : Fin n, upfBlockIndex hα.isParkingFunction (σ i) = f i := by
  intro pos hpos_lt σ
  have hmem_blk : ∀ i : Fin n, σ i ∈ (upfBlocks α)[(f i).1] := fun i ↦ List.getElem_mem _
  have hf_eq_blk : ∀ i : Fin n, upfBlockIndex hα.isParkingFunction (σ i) = f i := fun i ↦
    upfBlockIndex_eq_of_mem hα (hmem_blk i)
  have hσ_filt : ∀ j : Fin (upfBlocks α).length,
      ((List.ofFn σ).filter fun x ↦ decide (x ∈ (upfBlocks α)[j.1])) = (upfBlocks α)[j.1] := by
    intro j
    have hflt_iff : ∀ i' : Fin n, σ i' ∈ (upfBlocks α)[j.1] ↔ f i' = j := fun i' ↦
      ⟨fun hx ↦ (hf_eq_blk i').symm.trans (upfBlockIndex_eq_of_mem hα hx),
        fun hx ↦ hx ▸ hmem_blk i'⟩
    have hlen : ((List.ofFn σ).filter fun x ↦ decide (x ∈ (upfBlocks α)[j.1])).length =
        ((upfBlocks α)[j.1]).length := by
      rw [length_filter_ofFn, show (Finset.univ.filter fun i : Fin n ↦
        σ i ∈ (upfBlocks α)[j.1]) = Finset.univ.filter fun i : Fin n ↦ f i = j from by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hflt_iff], hf j]
    refine List.ext_getElem hlen fun t ht₁ ht₂ ↦ ?_
    let R := Finset.univ.filter fun i : Fin n ↦ f i = j
    let e := R.orderIsoOfFin (hf j); let i := (e ⟨t, ht₂⟩).1
    have hfi : f i = j := (Finset.mem_filter.mp (e ⟨t, ht₂⟩).2).2
    have hpos_f : (Finset.univ.filter fun i' : Fin n ↦ f i' = j ∧ i' < i).card = t := by
      refine (Finset.card_bij
        (fun i' hi' ↦ (e.symm ⟨i', Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2.1⟩⟩).1)
        (fun i' hi' ↦ Finset.mem_range.mpr (Fin.lt_def.mp ((OrderIso.lt_iff_lt e).mp
          (by simpa [i] using Subtype.mk_lt_mk.mpr (Finset.mem_filter.mp hi').2.2))))
        (fun a b _ _ hab ↦ by simpa using congrArg (fun x ↦ (e x).1) (Fin.ext hab))
        (fun u hu ↦ ⟨(e ⟨u, lt_trans (Finset.mem_range.mp hu) ht₂⟩).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (e ⟨u, lt_trans (Finset.mem_range.mp hu) ht₂⟩).2).2,
            (OrderIso.lt_iff_lt e).mpr (Fin.lt_def.mpr (Finset.mem_range.mp hu))⟩,
          by simp⟩)).trans (Finset.card_range t)
    have hflt_lt : (Finset.univ.filter fun i' : Fin n ↦ σ i' ∈ (upfBlocks α)[j.1] ∧ i' < i) =
        Finset.univ.filter fun i' : Fin n ↦ f i' = j ∧ i' < i := by
      ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hflt_iff]
    obtain ⟨_, hg_f⟩ := filter_ofFn_getElem σ (· ∈ (upfBlocks α)[j.1]) ((hflt_iff i).mpr hfi)
    have hget_f : ((List.ofFn σ).filter fun x ↦ decide (x ∈ (upfBlocks α)[j.1]))[t]'ht₁ =
        σ i := by simpa [hflt_lt, hpos_f] using hg_f
    rw [hget_f]; simp only [σ, pos, hfi, hpos_f]
  have hrearr : ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ := by
    have hcnt_blk : ∀ x : Fin n, (List.ofFn σ).count x = (upfBlocks α).flatten.count x := fun x ↦ by
      by_cases hx : ∃ j : Fin (upfBlocks α).length, x ∈ (upfBlocks α)[j.1]
      · obtain ⟨j, hxj⟩ := hx
        have hc : ∀ l : List (Fin n),
            (l.filter fun y ↦ decide (y ∈ (upfBlocks α)[j.1])).count x = l.count x :=
          fun l ↦ by rw [List.count_filter]; simp [hxj]
        rw [← hc (List.ofFn σ), hσ_filt j, ← filter_flatten_upfBlocks_eq hα j.2, hc]
      · rw [List.count_eq_zero.mpr (fun hm ↦
            let ⟨i, hi⟩ := List.mem_ofFn.mp hm; hx ⟨f i, hi ▸ hmem_blk i⟩),
          List.count_eq_zero.mpr (fun hm ↦
            let ⟨b, hb, hxb⟩ := List.mem_flatten.mp hm
            let ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hb
            hx ⟨⟨j, hj⟩, hbj ▸ hxb⟩)]
    have hperm_α : List.Perm (List.ofFn σ) (List.ofFn α) :=
      (List.perm_iff_count.mpr hcnt_blk).trans
        (perm_ofFn_rearrangement hα.isParkingFunction ⟨Equiv.refl _, rfl⟩).symm
    have hcnt : ∀ x : Fin n, (Finset.univ.filter fun i : Fin n ↦ σ i = x).card =
        (Finset.univ.filter fun i : Fin n ↦ α i = x).card := fun x ↦ by
      have hcf : ∀ g : Fin n → Fin n, (Finset.univ.filter fun i : Fin n ↦ g i = x).card =
          (List.ofFn g).count x := fun g ↦ by
        have hbeq : (fun y : Fin n ↦ y == x) = (fun y : Fin n ↦ decide (y = x)) :=
          funext fun y ↦ by by_cases h : y = x <;> simp [h]
        rw [List.count_eq_length_filter, hbeq, length_filter_ofFn]
      rw [hcf σ, hcf α, hperm_α.count_eq x]
    let g : ∀ x : Fin n, {i // σ i = x} ≃ {i // α i = x} := fun x ↦
      Fintype.equivOfCardEq (by simp only [Fintype.card_subtype]; exact hcnt x)
    refine ⟨(Equiv.sigmaFiberEquiv σ).symm.trans
      ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv α)), funext fun i ↦ ?_⟩
    have hsymm : (Equiv.sigmaFiberEquiv σ).symm i = ⟨σ i, ⟨i, rfl⟩⟩ :=
      (Equiv.symm_apply_eq _).mpr rfl
    change σ i = α ((Equiv.sigmaFiberEquiv α)
      ((Equiv.sigmaCongrRight g) ((Equiv.sigmaFiberEquiv σ).symm i)))
    rw [hsymm, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
    exact ((g (σ i) ⟨i, rfl⟩).2).symm
  exact ⟨(isUnitIntervalParkingFunction_rearrangement_iff_filter_eq hα hrearr).mpr fun b hb ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb; exact hσ_filt ⟨j, hj⟩, hrearr, hf_eq_blk⟩

/-- Two unit-parking rearrangements of `α` with the same block-index
assignment `i ↦ upfBlockIndex hα.isParkingFunction (σ i)` are equal. -/
theorem eq_of_upfBlockIndex_eq_of_rearrangement {n : ℕ} {α σ₁ σ₂ : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α)
    (hσ₁ : IsUnitIntervalParkingFunction σ₁) (hτ₁ : ∃ τ : Equiv.Perm (Fin n), σ₁ = α ∘ τ)
    (hσ₂ : IsUnitIntervalParkingFunction σ₂) (hτ₂ : ∃ τ : Equiv.Perm (Fin n), σ₂ = α ∘ τ)
    (h : ∀ i : Fin n,
      upfBlockIndex hα.isParkingFunction (σ₁ i) = upfBlockIndex hα.isParkingFunction (σ₂ i)) :
    σ₁ = σ₂ := by
  have hf1 := (isUnitIntervalParkingFunction_rearrangement_iff_filter_eq hα hτ₁).mp hσ₁
  have hf2 := (isUnitIntervalParkingFunction_rearrangement_iff_filter_eq hα hτ₂).mp hσ₂
  funext i; let j := upfBlockIndex hα.isParkingFunction (σ₁ i)
  have hm1 := mem_upfBlocks_upfBlockIndex hα hτ₁ i
  have hm2 : σ₂ i ∈ (upfBlocks α)[j.1] :=
    (mem_upfBlocks_iff_upfBlockIndex hα hτ₂ j i).mpr (h i).symm
  have hflt : (Finset.univ.filter fun r : Fin n ↦ σ₁ r ∈ (upfBlocks α)[j.1] ∧ r < i) =
      Finset.univ.filter fun r : Fin n ↦ σ₂ r ∈ (upfBlocks α)[j.1] ∧ r < i := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_upfBlocks_iff_upfBlockIndex hα hτ₁ j r,
      mem_upfBlocks_iff_upfBlockIndex hα hτ₂ j r, h r]
  obtain ⟨_, hg1⟩ := getElem_of_filter_ofFn_eq σ₁ (hf1 _ (List.getElem_mem j.2)) hm1
  obtain ⟨_, hg2⟩ := getElem_of_filter_ofFn_eq σ₂ (hf2 _ (List.getElem_mem j.2)) hm2
  rw [← hg1, ← hg2]; simp only [hflt]

end Papers.arxiv_2306_14734
