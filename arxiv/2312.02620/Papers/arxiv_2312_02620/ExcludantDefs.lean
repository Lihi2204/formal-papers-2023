module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Runqiao Li, "On the combinatorics of r-chain minimal and maximal excludants",
   arXiv:2312.02620, https://arxiv.org/abs/2312.02620v1, DOI:
   https://doi.org/10.1016/j.disc.2024.114187. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

/-!
# Minimal and Maximal $r$-Chain Excludants and Conjugate Column Multiplicities

Conjugate sorted-part and column-multiplicity formulas together with minimal and maximal $r$-chain
excludant statistics on integer partitions supporting `main.tex`
(`arXiv:2312.02620`, *On the combinatorics of $r$-chain minimal and maximal excludants*,
Bhoria--Eyyunni--Li).

## Main declarations

All declarations live in the `Papers.arxiv_2312_02620` namespace:
* Conjugate sorted parts and column-length multiplicities: `length_parts_sort_pos`,
  `getElem_zero_parts_sort`, `getElem_pred_length_parts_sort`, `length_conjugate_parts_sort`,
  `getD_conjugate_parts_sort`, `getElem_conjugate_parts_sort`,
  `card_filter_lt_parts_eq_add_count`, `card_filter_pred_lt_parts`,
  `count_conjugate_parts_eq_getD_sub`, `count_conjugate_parts_of_lt_length`,
  `count_conjugate_parts_length`, `count_conjugate_parts_card`,
  `count_conjugate_parts_of_length_lt`, `count_conjugate_parts_of_card_lt`.
* Minimal $r$-chain excludants (reusing `Nat.Partition.mex` from `FrobeniusSymbol`):
  `exists_pos_forall_Ico_notMem_parts`, `mexChain`, `mexChain_def`, `mexChain_pos`,
  `notMem_parts_of_mem_Ico_mexChain`, `exists_mem_parts_of_lt_mexChain`,
  `mexChain_le_largestPart_succ`, `mexChain_eq_iff`, `mexChain_zero_part`, `mexChain_one`,
  `pred_mexChain_mem_parts`.
* Maximal excludants and aggregate sums: `instDecidableMaexWindow`, `maex`, `maex_def`,
  `maex_le_largestPart`, `maex_lt_largestPart_of_pos`, `maex_notMem_parts_of_pos`,
  `maex_eq_zero_iff`, `maex_eq_iff`, `maex_zero`, `maexChain`, `maexChain_def`,
  `maexChain_le_largestPart`, `maexChain_lt_largestPart_of_pos`, `le_maexChain_of_pos`,
  `notMem_parts_of_maexChain_pos`, `succ_maexChain_mem_parts_of_pos`, `maexChain_eq_zero_iff`,
  `maexChain_eq_iff`, `maexChain_zero_part`, `maexChain_one`, `sigmaMex`, `sigmaMex_def`,
  `sigmaMex_zero`, `sigmaLargestPart`, `sigmaLargestPart_def`, `sigmaLargestPart_zero`,
  `sigmaMaex`, `sigmaMaex_def`, `sigmaMaex_zero`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`):
  - Section 1 (, , , lines 145--217):
    `Nat.Partition.mex`, `mexChain`, `sigmaMex`, `maex`, `maexChain`, `sigmaLargestPart`,
    `sigmaMaex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Nat.Partition
open scoped BigOperators Finset

/-! ### Section 1: Conjugate Sorted Parts and Column-Length Multiplicities -/

/-- For `0 < n`, the decreasingly sorted parts list of any partition of `n` is nonempty. -/
theorem length_parts_sort_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    0 < (p.parts.sort (· ≥ ·)).length := by
  rw [Multiset.length_sort, Multiset.card_pos_iff_exists_mem]
  exact ⟨p.largestPart, largestPart_mem_parts hn p⟩

/-- For `0 < n`, the head entry of `p.parts.sort (· ≥ ·)` equals `p.largestPart`. -/
theorem getElem_zero_parts_sort {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (p.parts.sort (· ≥ ·))[0]'(length_parts_sort_pos hn p) = p.largestPart := by
  set l := p.parts.sort (· ≥ ·)
  have hl0_mem : l[0]'(length_parts_sort_pos hn p) ∈ p.parts :=
    (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
  symm; rw [largestPart_eq_iff (p.parts_pos hl0_mem)]; refine ⟨hl0_mem, fun a ha ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr ha)
  exact (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE.getElem_ge_getElem_of_le (Nat.zero_le k)

/-- For `0 < n`, the last entry of `p.parts.sort (· ≥ ·)` equals `p.smallestPart`. -/
theorem getElem_pred_length_parts_sort {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    (p.parts.sort (· ≥ ·))[(p.parts.sort (· ≥ ·)).length - 1]'(
      Nat.sub_lt (length_parts_sort_pos hn p) Nat.one_pos) = p.smallestPart := by
  set l := p.parts.sort (· ≥ ·)
  have hlast : l.length - 1 < l.length := Nat.sub_lt (length_parts_sort_pos hn p) Nat.one_pos
  have hmem : l[l.length - 1]'hlast ∈ p.parts := (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
  symm; rw [smallestPart_eq_iff (p.parts_pos hmem)]; refine ⟨hmem, fun a ha ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (show a ∈ l from (Multiset.mem_sort (· ≥ ·)).mpr ha)
  exact (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE.getElem_ge_getElem_of_le (by omega)

/-- The length of `p.conjugate.parts.sort (· ≥ ·)` equals `p.largestPart`. -/
theorem length_conjugate_parts_sort {n : ℕ} (p : n.Partition) :
    (p.conjugate.parts.sort (· ≥ ·)).length = p.largestPart := by
  rw [Multiset.length_sort, card_conjugate_parts]

/-- Entry `j` (default `0`) of `p.conjugate.parts.sort (· ≥ ·)` counts parts of `p` above `j`. -/
theorem getD_conjugate_parts_sort {n : ℕ} (p : n.Partition) (j : ℕ) :
    (p.conjugate.parts.sort (· ≥ ·)).getD j 0 = (p.parts.filter (j < ·)).card := by
  rw [conjugate_parts_sort, YoungDiagram.getD_rowLens, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_ofPartition]

/-- In-bounds entry `j` of `p.conjugate.parts.sort (· ≥ ·)` counts parts of `p` above `j`. -/
theorem getElem_conjugate_parts_sort {n : ℕ} (p : n.Partition) {j : ℕ}
    (hj : j < (p.conjugate.parts.sort (· ≥ ·)).length) :
    (p.conjugate.parts.sort (· ≥ ·))[j] = (p.parts.filter (j < ·)).card := by
  rw [← List.getD_eq_getElem _ 0 hj, getD_conjugate_parts_sort]

/-- Column-length step difference: `(p.parts.filter (k < ·)).card` equals
`(p.parts.filter (k + 1 < ·)).card + p.parts.count (k + 1)`. -/
theorem card_filter_lt_parts_eq_add_count {n : ℕ} (p : n.Partition) (k : ℕ) :
    (p.parts.filter (k < ·)).card =
      (p.parts.filter (k + 1 < ·)).card + p.parts.count (k + 1) := by
  have hsplit := (Multiset.filter_add_not (k + 1 < ·) (p.parts.filter (k < ·))).symm
  have h1 : (p.parts.filter (k < ·)).filter (k + 1 < ·) = p.parts.filter (k + 1 < ·) := by
    rw [Multiset.filter_filter]; exact Multiset.filter_congr fun _ _ ↦ by omega
  have h2 : (p.parts.filter (k < ·)).filter (fun x ↦ ¬ k + 1 < x) =
      p.parts.filter (fun x ↦ k + 1 = x) := by
    rw [Multiset.filter_filter]; exact Multiset.filter_congr fun _ _ ↦ by omega
  calc (p.parts.filter (k < ·)).card
      = ((p.parts.filter (k < ·)).filter (k + 1 < ·) +
          (p.parts.filter (k < ·)).filter (fun x ↦ ¬ k + 1 < x)).card :=
        congrArg Multiset.card hsplit
    _ = (p.parts.filter (k + 1 < ·)).card + p.parts.count (k + 1) := by
        rw [Multiset.card_add, h1, h2, Multiset.count_eq_card_filter_eq]

/-- For `1 ≤ m`, `(p.parts.filter (m - 1 < ·)).card = (p.parts.filter (m < ·)).card +
p.parts.count m`. -/
theorem card_filter_pred_lt_parts {n : ℕ} (p : n.Partition) {m : ℕ} (hm : 1 ≤ m) :
    (p.parts.filter (m - 1 < ·)).card = (p.parts.filter (m < ·)).card + p.parts.count m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa only [Nat.add_sub_cancel] using card_filter_lt_parts_eq_add_count p k

/-- For `1 ≤ t`, `p.conjugate.parts.count t` equals the difference between entries `(t - 1)` and
`t` of `p.parts.sort (· ≥ ·)` (padded with `0`). -/
theorem count_conjugate_parts_eq_getD_sub {n : ℕ} (p : n.Partition) {t : ℕ} (ht : 1 ≤ t) :
    p.conjugate.parts.count t =
      (p.parts.sort (· ≥ ·)).getD (t - 1) 0 - (p.parts.sort (· ≥ ·)).getD t 0 := by
  have hstep := card_filter_pred_lt_parts p.conjugate ht
  have hd1 := getD_conjugate_parts_sort p.conjugate (t - 1)
  have hd2 := getD_conjugate_parts_sort p.conjugate t
  rw [conjugate_conjugate] at hd1 hd2; omega

/-- For `1 ≤ t < (p.parts.sort (· ≥ ·)).length`, `p.conjugate.parts.count t` equals the gap
between sorted entries `t - 1` and `t` of `p`. -/
theorem count_conjugate_parts_of_lt_length {n : ℕ} (p : n.Partition) {t : ℕ}
    (ht1 : 1 ≤ t) (ht : t < (p.parts.sort (· ≥ ·)).length) :
    p.conjugate.parts.count t =
      (p.parts.sort (· ≥ ·))[t - 1]'(by omega) - (p.parts.sort (· ≥ ·))[t] := by
  rw [count_conjugate_parts_eq_getD_sub p ht1, List.getD_eq_getElem _ 0 (by omega),
    List.getD_eq_getElem _ 0 ht]

/-- For `0 < n`, the multiplicity of `(p.parts.sort (· ≥ ·)).length` in `p.conjugate.parts` equals
the last sorted part of `p`. -/
theorem count_conjugate_parts_length {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    p.conjugate.parts.count (p.parts.sort (· ≥ ·)).length =
      (p.parts.sort (· ≥ ·))[(p.parts.sort (· ≥ ·)).length - 1]'(
        Nat.sub_lt (length_parts_sort_pos hn p) Nat.one_pos) := by
  have hpos := length_parts_sort_pos hn p
  rw [count_conjugate_parts_eq_getD_sub p hpos,
    List.getD_eq_getElem _ 0 (Nat.sub_lt hpos Nat.one_pos), List.getD_eq_default _ 0 le_rfl,
    Nat.sub_zero]

/-- For `0 < n`, the multiplicity of `p.parts.card` in `p.conjugate.parts` equals
`p.smallestPart`. -/
theorem count_conjugate_parts_card {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    p.conjugate.parts.count p.parts.card = p.smallestPart := by
  rw [← Multiset.length_sort (r := (· ≥ ·)) (s := p.parts), count_conjugate_parts_length hn p,
    getElem_pred_length_parts_sort hn p]

/-- For `(p.parts.sort (· ≥ ·)).length < t`, `p.conjugate.parts.count t = 0`. -/
theorem count_conjugate_parts_of_length_lt {n : ℕ} (p : n.Partition) {t : ℕ}
    (ht : (p.parts.sort (· ≥ ·)).length < t) : p.conjugate.parts.count t = 0 := by
  rw [count_conjugate_parts_eq_getD_sub p (by omega), List.getD_eq_default _ 0 (by omega),
    List.getD_eq_default _ 0 (by omega)]

/-- For `p.parts.card < t`, `p.conjugate.parts.count t = 0`. -/
theorem count_conjugate_parts_of_card_lt {n : ℕ} (p : n.Partition) {t : ℕ}
    (ht : p.parts.card < t) : p.conjugate.parts.count t = 0 :=
  count_conjugate_parts_of_length_lt p (by rwa [Multiset.length_sort])

/-! ### Section 2: Minimal $r$-Chain Excludants (`mexChain`) -/

/-- Every integer partition `p` omits `r` consecutive integers starting at `p.largestPart + 1`. -/
theorem exists_pos_forall_Ico_notMem_parts {n : ℕ} (p : n.Partition) (r : ℕ) :
    ∃ k, 0 < k ∧ ∀ m ∈ Finset.Ico k (k + r), m ∉ p.parts := by
  refine ⟨p.largestPart + 1, Nat.succ_pos _, fun m hm hmem ↦ ?_⟩
  have hle := le_largestPart_of_mem hmem; rw [Finset.mem_Ico] at hm; omega

/-- The $r$-chain minimal excludant $\mathrm{mex}(\lambda; r)$ of an integer partition `p`: the
smallest positive integer `k` such that none of `k, k + 1, ..., k + r - 1` appears in `p.parts`. -/
noncomputable def mexChain {n : ℕ} (p : n.Partition) (r : ℕ) : ℕ :=
  Nat.find (exists_pos_forall_Ico_notMem_parts p r)

/-- Definitional unfolding of `mexChain`. -/
theorem mexChain_def {n : ℕ} (p : n.Partition) (r : ℕ) :
    mexChain p r = Nat.find (exists_pos_forall_Ico_notMem_parts p r) := by rfl

/-- The $r$-chain minimal excludant `mexChain p r` is always positive. -/
theorem mexChain_pos {n : ℕ} (p : n.Partition) (r : ℕ) : 0 < mexChain p r :=
  (Nat.find_spec (exists_pos_forall_Ico_notMem_parts p r)).1

/-- Every integer in `[mexChain p r, mexChain p r + r)` is absent from `p.parts`. -/
theorem notMem_parts_of_mem_Ico_mexChain {n : ℕ} {p : n.Partition} {r m : ℕ}
    (hm : m ∈ Finset.Ico (mexChain p r) (mexChain p r + r)) : m ∉ p.parts :=
  (Nat.find_spec (exists_pos_forall_Ico_notMem_parts p r)).2 m hm

/-- Every length-`r` window starting at `0 < k < mexChain p r` meets `p.parts`. -/
theorem exists_mem_parts_of_lt_mexChain {n : ℕ} {p : n.Partition} {r k : ℕ}
    (hk0 : 0 < k) (hk : k < mexChain p r) : ∃ m ∈ Finset.Ico k (k + r), m ∈ p.parts := by
  have h := Nat.find_min (exists_pos_forall_Ico_notMem_parts p r) hk; push Not at h; exact h hk0

/-- Upper bound `mexChain p r ≤ p.largestPart + 1`. -/
theorem mexChain_le_largestPart_succ {n : ℕ} (p : n.Partition) (r : ℕ) :
    mexChain p r ≤ p.largestPart + 1 := by
  refine Nat.find_min' (exists_pos_forall_Ico_notMem_parts p r) ⟨Nat.succ_pos _, fun m hm hmem ↦ ?_⟩
  have hle := le_largestPart_of_mem hmem; rw [Finset.mem_Ico] at hm; omega

/-- Characterization of `mexChain p r = k`: `k > 0`, `[k, k + r)` is disjoint from `p.parts`, and
every interval `[j, j + r)` with `0 < j < k` meets `p.parts`. -/
theorem mexChain_eq_iff {n r k : ℕ} {p : n.Partition} :
    mexChain p r = k ↔
      0 < k ∧ (∀ m ∈ Finset.Ico k (k + r), m ∉ p.parts) ∧
        ∀ j, 0 < j → j < k → ∃ m ∈ Finset.Ico j (j + r), m ∈ p.parts := by
  refine ⟨?_, fun ⟨hk0, hdisj, hall⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨mexChain_pos p r, fun _ ↦ notMem_parts_of_mem_Ico_mexChain,
      fun _ ↦ exists_mem_parts_of_lt_mexChain⟩
  · refine le_antisymm (Nat.find_min' (exists_pos_forall_Ico_notMem_parts p r) ⟨hk0, hdisj⟩) ?_
    by_contra! hlt
    obtain ⟨m, hmI, hmp⟩ := hall (mexChain p r) (mexChain_pos p r) hlt
    exact notMem_parts_of_mem_Ico_mexChain hmI hmp

@[simp] theorem mexChain_zero_part (p : Nat.Partition 0) (r : ℕ) : mexChain p r = 1 :=
  mexChain_eq_iff.mpr ⟨Nat.one_pos, by simp, fun _ hj0 hj1 ↦ by omega⟩

@[simp] theorem mexChain_one {n : ℕ} (p : n.Partition) : mexChain p 1 = p.mex := by
  obtain ⟨hpos, hcnt0, hall⟩ := Nat.Partition.mex_eq_iff.mp (rfl : p.mex = p.mex)
  rw [mexChain_eq_iff]
  refine ⟨hpos, fun m hm ↦ ?_, fun j hj0 hj ↦
    ⟨j, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self j⟩, Multiset.count_pos.mp (hall j hj0 hj)⟩⟩
  rw [Finset.mem_Ico] at hm
  exact Multiset.count_eq_zero.mp ((by omega : m = p.mex) ▸ hcnt0)

/-- Whenever `2 ≤ mexChain p r`, the predecessor `mexChain p r - 1` occurs as a part of `p`. -/
theorem pred_mexChain_mem_parts {n r : ℕ} {p : n.Partition} (h : 2 ≤ mexChain p r) :
    mexChain p r - 1 ∈ p.parts := by
  obtain ⟨m, hmI, hmp⟩ :=
    exists_mem_parts_of_lt_mexChain (p := p) (r := r) (k := mexChain p r - 1) (by omega) (by omega)
  rw [Finset.mem_Ico] at hmI; rcases eq_or_lt_of_le hmI.1 with rfl | hgt
  · exact hmp
  · exact absurd hmp
      (notMem_parts_of_mem_Ico_mexChain (p := p) (r := r) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))

/-! ### Section 3: Maximal Excludants (`maex` and `maexChain`) and Aggregate Sums -/

/-- Scoped decidability of the missing-window predicate for `maexChain`. -/
scoped instance instDecidableMaexWindow {n : ℕ} (p : n.Partition) (r : ℕ) :
    DecidablePred fun k ↦ ∀ m ∈ Finset.Icc (k + 1 - r) k, m ∉ p.parts :=
  fun _ ↦ Finset.decidableDforallFinset

/-- The maximal excludant $\mathrm{maex}(\lambda)$ of an integer partition `p`: the largest
positive integer strictly less than `p.largestPart` absent from `p.parts`, or `0` if none exists. -/
def maex {n : ℕ} (p : n.Partition) : ℕ :=
  ((Finset.Ico 1 p.largestPart).filter (· ∉ p.parts)).max.getD 0

/-- Definitional unfolding of `maex`. -/
theorem maex_def {n : ℕ} (p : n.Partition) :
    maex p = ((Finset.Ico 1 p.largestPart).filter (· ∉ p.parts)).max.getD 0 := by rfl

/-- The $r$-chain maximal excludant $\mathrm{maex}(\lambda; r)$ of an integer partition `p`: for
`r ≥ 1`, the largest positive integer `k < p.largestPart` such that the positive integers
`k, k - 1, ..., k - r + 1` are all absent from `p.parts`, or `0` if no such `k` exists. -/
def maexChain {n : ℕ} (p : n.Partition) (r : ℕ) : ℕ :=
  ((Finset.Ico r p.largestPart).filter fun k ↦
    ∀ m ∈ Finset.Icc (k + 1 - r) k, m ∉ p.parts).max.getD 0

/-- Definitional unfolding of `maexChain`. -/
theorem maexChain_def {n : ℕ} (p : n.Partition) (r : ℕ) :
    maexChain p r =
      ((Finset.Ico r p.largestPart).filter fun k ↦
        ∀ m ∈ Finset.Icc (k + 1 - r) k, m ∉ p.parts).max.getD 0 := by rfl

private theorem maexChain_mem_filter_of_pos {n r : ℕ} {p : n.Partition} (h : 0 < maexChain p r) :
    maexChain p r ∈ (Finset.Ico r p.largestPart).filter fun k ↦
      ∀ m ∈ Finset.Icc (k + 1 - r) k, m ∉ p.parts := by
  set S := (Finset.Ico r p.largestPart).filter fun k ↦ ∀ m ∈ Finset.Icc (k + 1 - r) k, m ∉ p.parts
  rcases S.eq_empty_or_nonempty with hS | hS
  · have h0 : maexChain p r = 0 := congrArg (fun T : Finset ℕ ↦ T.max.getD 0) hS
    omega
  · have hmax : maexChain p r = S.max' hS := by rw [maexChain_def, ← Finset.coe_max' hS]; rfl
    rw [hmax]; exact Finset.max'_mem S hS

/-- Upper bound `maexChain p r ≤ p.largestPart`. -/
theorem maexChain_le_largestPart {n : ℕ} (p : n.Partition) (r : ℕ) :
    maexChain p r ≤ p.largestPart := by
  rcases Nat.eq_zero_or_pos (maexChain p r) with h0 | hpos
  · omega
  · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (maexChain_mem_filter_of_pos hpos)).1).2.le

/-- When `0 < maexChain p r`, `maexChain p r < p.largestPart`. -/
theorem maexChain_lt_largestPart_of_pos {n r : ℕ} {p : n.Partition} (h : 0 < maexChain p r) :
    maexChain p r < p.largestPart :=
  (Finset.mem_Ico.mp (Finset.mem_filter.mp (maexChain_mem_filter_of_pos h)).1).2

/-- When `0 < maexChain p r`, `r ≤ maexChain p r`. -/
theorem le_maexChain_of_pos {n r : ℕ} {p : n.Partition} (h : 0 < maexChain p r) :
    r ≤ maexChain p r :=
  (Finset.mem_Ico.mp (Finset.mem_filter.mp (maexChain_mem_filter_of_pos h)).1).1

/-- When `0 < maexChain p r`, every integer in `[maexChain p r + 1 - r, maexChain p r]` is absent
from `p.parts`. -/
theorem notMem_parts_of_maexChain_pos {n r : ℕ} {p : n.Partition} (h : 0 < maexChain p r) :
    ∀ m ∈ Finset.Icc (maexChain p r + 1 - r) (maexChain p r), m ∉ p.parts :=
  (Finset.mem_filter.mp (maexChain_mem_filter_of_pos h)).2

/-- When `0 < maexChain p r`, `maexChain p r + 1` occurs as a part of `p`. -/
theorem succ_maexChain_mem_parts_of_pos {n r : ℕ} {p : n.Partition} (h : 0 < maexChain p r) :
    maexChain p r + 1 ∈ p.parts := by
  have hlt := maexChain_lt_largestPart_of_pos h
  have hrle := le_maexChain_of_pos h
  have hnot := notMem_parts_of_maexChain_pos h
  rcases eq_or_lt_of_le (show maexChain p r + 1 ≤ p.largestPart from hlt) with heq | hlt'
  · have hn : 0 < n := by
      by_contra h0; obtain rfl : n = 0 := by omega
      rw [largestPart_zero] at hlt; omega
    exact heq ▸ largestPart_mem_parts hn p
  · by_contra habs
    set S := (Finset.Ico r p.largestPart).filter fun k ↦
      ∀ m ∈ Finset.Icc (k + 1 - r) k, m ∉ p.parts
    have hmemS : maexChain p r + 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_Ico]; refine ⟨⟨by omega, hlt'⟩, fun m hm ↦ ?_⟩
      rw [Finset.mem_Icc] at hm; rcases eq_or_lt_of_le hm.2 with rfl | hm_lt
      · exact habs
      · exact hnot m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hne : S.Nonempty := ⟨_, hmemS⟩
    have hmax : maexChain p r = S.max' hne := by rw [maexChain_def, ← Finset.coe_max' hne]; rfl
    have hle := Finset.le_max' S _ hmemS; omega

/-- For `0 < r`, `maexChain p r = 0` iff every window `Finset.Icc (k + 1 - r) k` with
`r ≤ k < p.largestPart` meets `p.parts`. -/
theorem maexChain_eq_zero_iff {n r : ℕ} (hr : 0 < r) {p : n.Partition} :
    maexChain p r = 0 ↔
      ∀ k ∈ Finset.Ico r p.largestPart, ∃ m ∈ Finset.Icc (k + 1 - r) k, m ∈ p.parts := by
  set S := (Finset.Ico r p.largestPart).filter fun k ↦
    ∀ m ∈ Finset.Icc (k + 1 - r) k, m ∉ p.parts
  constructor
  · intro h0 k hk; by_contra! hnone
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hk, hnone⟩
    have hne : S.Nonempty := ⟨k, hkS⟩
    have hmax : maexChain p r = S.max' hne := by rw [maexChain_def, ← Finset.coe_max' hne]; rfl
    have hge := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem S hne)).1).1; omega
  · intro hall
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hkS ↦ by
      obtain ⟨hk, hnone⟩ := Finset.mem_filter.mp hkS
      obtain ⟨m, hmI, hmp⟩ := hall k hk; exact hnone m hmI hmp
    exact congrArg (fun T : Finset ℕ ↦ T.max.getD 0) hS

/-- Characterization of `maexChain p r = k` for `0 < k`: `r ≤ k < p.largestPart`, `[k + 1 - r, k]`
is disjoint from `p.parts`, and every larger window `[j + 1 - r, j]` below `p.largestPart` meets
`p.parts`. -/
theorem maexChain_eq_iff {n r k : ℕ} (hk : 0 < k) {p : n.Partition} :
    maexChain p r = k ↔
      r ≤ k ∧ k < p.largestPart ∧ (∀ m ∈ Finset.Icc (k + 1 - r) k, m ∉ p.parts) ∧
        ∀ j, k < j → j < p.largestPart → ∃ m ∈ Finset.Icc (j + 1 - r) j, m ∈ p.parts := by
  set S := (Finset.Ico r p.largestPart).filter fun t ↦
    ∀ m ∈ Finset.Icc (t + 1 - r) t, m ∉ p.parts
  constructor
  · rintro rfl
    refine ⟨le_maexChain_of_pos hk, maexChain_lt_largestPart_of_pos hk,
      notMem_parts_of_maexChain_pos hk, fun j hj1 hj2 ↦ ?_⟩
    by_contra! hnone; have hle := le_maexChain_of_pos hk
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hj2⟩, hnone⟩
    have hne : S.Nonempty := ⟨j, hjS⟩
    have hmax : maexChain p r = S.max' hne := by rw [maexChain_def, ← Finset.coe_max' hne]; rfl
    have hj_le := Finset.le_max' S j hjS; omega
  · rintro ⟨hrk, hkl, hnot, hall⟩
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hrk, hkl⟩, hnot⟩
    have hne : S.Nonempty := ⟨k, hkS⟩
    have hmax : maexChain p r = S.max' hne := by rw [maexChain_def, ← Finset.coe_max' hne]; rfl
    rw [hmax]; refine le_antisymm ?_ (Finset.le_max' S k hkS)
    by_contra! hgt
    obtain ⟨hjI, hjnot⟩ := Finset.mem_filter.mp (Finset.max'_mem S hne)
    obtain ⟨m, hmI, hmp⟩ := hall (S.max' hne) hgt (Finset.mem_Ico.mp hjI).2
    exact hjnot m hmI hmp

@[simp] theorem maexChain_zero_part (p : Nat.Partition 0) (r : ℕ) : maexChain p r = 0 := by
  refine congrArg (fun T : Finset ℕ ↦ T.max.getD 0) (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro k hk; have hk' := (Finset.mem_filter.mp hk).1; rw [largestPart_zero] at hk'; simp at hk'

@[simp] theorem maexChain_one {n : ℕ} (p : n.Partition) : maexChain p 1 = maex p := by
  refine congrArg (fun T : Finset ℕ ↦ T.max.getD 0) (Finset.filter_congr fun k hk ↦ ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub, Finset.Icc_self]; simp

/-- Upper bound `maex p ≤ p.largestPart`. -/
theorem maex_le_largestPart {n : ℕ} (p : n.Partition) : maex p ≤ p.largestPart := by
  rw [← maexChain_one]; exact maexChain_le_largestPart p 1

/-- When `0 < maex p`, `maex p < p.largestPart`. -/
theorem maex_lt_largestPart_of_pos {n : ℕ} {p : n.Partition} (h : 0 < maex p) :
    maex p < p.largestPart := by
  rw [← maexChain_one] at h ⊢; exact maexChain_lt_largestPart_of_pos h

/-- When `0 < maex p`, `maex p ∉ p.parts`. -/
theorem maex_notMem_parts_of_pos {n : ℕ} {p : n.Partition} (h : 0 < maex p) :
    maex p ∉ p.parts := by
  rw [← maexChain_one] at h ⊢
  exact notMem_parts_of_maexChain_pos h (maexChain p 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

/-- `maex p = 0` iff every positive integer strictly below `p.largestPart` occurs in `p.parts`. -/
theorem maex_eq_zero_iff {n : ℕ} {p : n.Partition} :
    maex p = 0 ↔ ∀ k ∈ Finset.Ico 1 p.largestPart, k ∈ p.parts := by
  rw [← maexChain_one, maexChain_eq_zero_iff Nat.one_pos]; refine forall₂_congr fun k _ ↦ ?_
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub, Finset.Icc_self]; simp

/-- Characterization of `maex p = k` for `0 < k`: `k < p.largestPart`, `k ∉ p.parts`, and every
integer strictly between `k` and `p.largestPart` appears in `p.parts`. -/
theorem maex_eq_iff {n k : ℕ} (hk : 0 < k) {p : n.Partition} :
    maex p = k ↔
      k < p.largestPart ∧ k ∉ p.parts ∧ ∀ m, k < m → m < p.largestPart → m ∈ p.parts := by
  rw [← maexChain_one, maexChain_eq_iff hk]
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub, Finset.Icc_self]; simp only [Finset.mem_singleton, forall_eq]
  refine ⟨fun ⟨_, hkl, hnot, hall⟩ ↦ ⟨hkl, hnot, fun m hkm hml ↦ ?_⟩,
    fun ⟨hkl, hnot, hall⟩ ↦ ⟨hk, hkl, hnot, fun m hkm hml ↦
      ⟨m, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hall m hkm hml⟩⟩⟩
  obtain ⟨x, hx, hxp⟩ := hall m hkm hml
  rw [Finset.mem_Icc] at hx; exact (by omega : x = m) ▸ hxp

@[simp] theorem maex_zero (p : Nat.Partition 0) : maex p = 0 := by
  rw [← maexChain_one, maexChain_zero_part]

/-- Sum of minimal excludants $\sigma\mathrm{mex}(n) = \sum_{\lambda \in \mathcal{P}(n)}
\mathrm{mex}(\lambda)$ over all partitions of `n`. -/
noncomputable def sigmaMex (n : ℕ) : ℕ := ∑ p : n.Partition, p.mex

/-- Definitional unfolding of `sigmaMex`. -/
theorem sigmaMex_def (n : ℕ) : sigmaMex n = ∑ p : n.Partition, p.mex := by rfl

@[simp] theorem sigmaMex_zero : sigmaMex 0 = 1 := by
  have hm : (default : Nat.Partition 0).mex = 1 :=
    Nat.Partition.mex_eq_iff.mpr ⟨Nat.one_pos, by simp, fun _ _ _ ↦ by omega⟩
  rw [sigmaMex_def, Fintype.sum_unique, hm]

/-- Sum of largest parts $\sigma L(n) = \sum_{\lambda \in \mathcal{P}(n)} \ell(\lambda)$. -/
def sigmaLargestPart (n : ℕ) : ℕ := ∑ p : n.Partition, p.largestPart

/-- Definitional unfolding of `sigmaLargestPart`. -/
theorem sigmaLargestPart_def (n : ℕ) :
    sigmaLargestPart n = ∑ p : n.Partition, p.largestPart := by rfl

@[simp] theorem sigmaLargestPart_zero : sigmaLargestPart 0 = 0 := by
  rw [sigmaLargestPart_def, Fintype.sum_unique, largestPart_zero]

/-- Sum of maximal excludants $\sigma\mathrm{maex}(n) = \sum_{\lambda \in \mathcal{P}(n)}
\mathrm{maex}(\lambda)$. -/
def sigmaMaex (n : ℕ) : ℕ := ∑ p : n.Partition, maex p

/-- Definitional unfolding of `sigmaMaex`. -/
theorem sigmaMaex_def (n : ℕ) : sigmaMaex n = ∑ p : n.Partition, maex p := by rfl

@[simp] theorem sigmaMaex_zero : sigmaMaex 0 = 0 := by
  rw [sigmaMaex_def, Fintype.sum_unique, maex_zero]

end Papers.arxiv_2312_02620
