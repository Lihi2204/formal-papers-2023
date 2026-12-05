module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agastya Goel, Simon Rubinstein-Salzedo,
   "RSK-complete Cycle Decompositions", arXiv:2301.07216, https://arxiv.org/abs/2301.07216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.DecreasingSubsequence
public import PaperLib.Combinatorics.Young.DominanceKostka
public import TauCeti.GroupTheory.Perm.Partition

import TauCeti.Combinatorics.Young.LongestSubsequence
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Core Definitions, RSK Shapes, Cycle Partitions, and Sequence Paths

This module formalizes the foundational definitions and Section 2 (`sec:prelim`) RSK-shape and
cycle-type framework of Agastya Goel and Simon Rubinstein-Salzedo, *RSK-complete Cycle
Decompositions* (`arXiv:2301.07216`):

1. **Row-length addition and sequence shifting**: zero-padded coordinatewise addition
   `addRowLens` (`γ¹ + γ²`), row-wise Young diagram sum `addRows`, and uniform entry shift
   `shiftSeq` (`I^k(σ)`) with Robinson--Schensted shape invariance and decreasing-word shape.
2. **RSK shapes, 1-indexed permutation words, Schensted's theorem, and special partitions**:
   `rskShape`, `oneLineWord`, `ofOneLineWord`, Schensted's LIS/LDS equivalences on 1-indexed
   permutation words, characterization of the trivial shapes `(n)` and `(1^n)`, and hook
   `(m, 1^{n-m})` and two-column `(2^m, 1^{n-2m})` partitions.
3. **RSK-completeness, cycle partitions, cyclic/almost-cyclic permutations, and paths**:
   `cyclePartition`, `IsRSKCompleteSet`, `IsRSKCompleteCycleType`, `IsCyclicPerm`,
   `IsAlmostCyclicPerm`, conjugation criteria, `IsSeqPath`, and `IsShiftedPath`.

## Main declarations

* `Papers.arxiv_2301_07216.addRowLens`, `Papers.arxiv_2301_07216.addRows`,
  `Papers.arxiv_2301_07216.shiftSeq`,
  `Papers.arxiv_2301_07216.map_length_robinsonSchensted_fst_shiftSeq`,
  `Papers.arxiv_2301_07216.map_length_robinsonSchensted_fst_of_sortedGT`.
* `Papers.arxiv_2301_07216.rskShape`, `Papers.arxiv_2301_07216.oneLineWord`,
  `Papers.arxiv_2301_07216.ofOneLineWord`,
  `Papers.arxiv_2301_07216.exists_sortedLT_sublist_oneLineWord_iff`,
  `Papers.arxiv_2301_07216.exists_sortedGT_sublist_oneLineWord_iff`,
  `Papers.arxiv_2301_07216.rskShape_eq_indiscrete_iff`,
  `Papers.arxiv_2301_07216.rskShape_eq_ones_iff`,
  `Papers.arxiv_2301_07216.hookPartition`, `Papers.arxiv_2301_07216.twoColPartition`.
* `Papers.arxiv_2301_07216.cyclePartition`, `Papers.arxiv_2301_07216.IsRSKCompleteSet`,
  `Papers.arxiv_2301_07216.IsRSKCompleteCycleType`, `Papers.arxiv_2301_07216.IsCyclicPerm`,
  `Papers.arxiv_2301_07216.IsAlmostCyclicPerm`, `Papers.arxiv_2301_07216.IsSeqPath`,
  `Papers.arxiv_2301_07216.IsShiftedPath`.

## Source correspondence

Source file: `main.tex` (`arXiv:2301.07216`, `sec:prelim`)

* Shape addition `γ¹ + γ²`: `addRowLens`, `addRowLens_three_two_one`, `addRows`.
* Shift operator `I^k`: `shiftSeq`, `map_length_robinsonSchensted_fst_shiftSeq`.
* `Schensted’s Theorem` and trivial shapes: `rskShape`,
  `exists_sortedLT_sublist_oneLineWord_iff`, `exists_sortedGT_sublist_oneLineWord_iff`,
  `rskShape_eq_indiscrete_iff`, `rskShape_eq_ones_iff`.
* RSK-completeness, cycles, and paths: `cyclePartition`, `IsRSKCompleteSet`,
  `IsRSKCompleteCycleType`, `IsCyclicPerm`, `IsAlmostCyclicPerm`, `IsSeqPath`, `IsShiftedPath`.

## Formalization Notes

None in the definitions and basic properties formalized in this module; see
`README.md#formalization-notes` for discrepancies in later sections.
-/

public section

open scoped List Finset

namespace Papers.arxiv_2301_07216

open List Equiv.Perm YoungDiagram TauCeti Schensted

/-! ### Row-length sequence addition and shifting -/

/-- Zero-padded coordinatewise addition of two sequences of natural numbers. -/
def addRowLens : List ℕ → List ℕ → List ℕ
  | [], l₂ => l₂
  | l₁, [] => l₁
  | a :: l₁, b :: l₂ => (a + b) :: addRowLens l₁ l₂

/-- Explicit recursion formula for `addRowLens`. -/
theorem addRowLens_def (l₁ l₂ : List ℕ) :
    addRowLens l₁ l₂ = match l₁, l₂ with
      | [], l₂ => l₂ | l₁, [] => l₁ | a :: l₁, b :: l₂ => (a + b) :: addRowLens l₁ l₂ := by
  cases l₁ <;> cases l₂ <;> rfl

@[simp, grind =] theorem addRowLens_nil_left (l : List ℕ) : addRowLens [] l = l := by rfl

@[simp, grind =] theorem addRowLens_nil_right (l : List ℕ) : addRowLens l [] = l := by
  cases l <;> rfl

@[simp, grind =] theorem addRowLens_cons_cons (a b : ℕ) (l₁ l₂ : List ℕ) :
    addRowLens (a :: l₁) (b :: l₂) = (a + b) :: addRowLens l₁ l₂ := by rfl

@[simp, grind =] theorem length_addRowLens (l₁ l₂ : List ℕ) :
    (addRowLens l₁ l₂).length = max l₁.length l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons _ _ ih => cases l₂ <;> simp [ih]

@[grind =] theorem getD_addRowLens (l₁ l₂ : List ℕ) (i : ℕ) :
    (addRowLens l₁ l₂).getD i 0 = l₁.getD i 0 + l₂.getD i 0 := by
  induction l₁ generalizing l₂ i with
  | nil => simp
  | cons _ l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons _ l₂ => cases i with | zero => rfl | succ i => exact ih l₂ i

@[simp, grind =] theorem getElem?_getD_addRowLens (l₁ l₂ : List ℕ) (i : ℕ) :
    (addRowLens l₁ l₂)[i]?.getD 0 = l₁[i]?.getD 0 + l₂[i]?.getD 0 := by
  simpa only [getD_eq_getElem?_getD] using getD_addRowLens l₁ l₂ i

@[simp, grind =] theorem getElem_addRowLens (l₁ l₂ : List ℕ) (i : ℕ)
    (hi : i < (addRowLens l₁ l₂).length) : (addRowLens l₁ l₂)[i] = l₁.getD i 0 + l₂.getD i 0 := by
  rw [← getD_eq_getElem _ 0 hi, getD_addRowLens]

/-- Coordinatewise addition of row-length lists is commutative. -/
theorem addRowLens_comm (l₁ l₂ : List ℕ) : addRowLens l₁ l₂ = addRowLens l₂ l₁ :=
  List.ext_getElem (by simp [max_comm]) fun _ _ _ ↦ by
    rw [getElem_addRowLens, getElem_addRowLens, add_comm]

/-- Concrete benchmark: `[3, 2, 1] + [1, 1] = [4, 3, 1]`. -/
theorem addRowLens_three_two_one : addRowLens [3, 2, 1] [1, 1] = [4, 3, 1] := by simp

private theorem addRowLen_anti (μ ν : YoungDiagram) (n : ℕ) :
    Antitone (fun i : Fin n ↦ μ.rowLen i + ν.rowLen i) :=
  fun i j hij ↦ add_le_add (μ.rowLen_anti i j hij) (ν.rowLen_anti i j hij)

/-- Row-wise sum of two Young diagrams, adding corresponding row lengths in each row. -/
def addRows (μ ν : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (max (μ.colLen 0) (ν.colLen 0)) ↦ μ.rowLen i + ν.rowLen i)
    (addRowLen_anti μ ν _)

/-- Explicit `YoungDiagram.ofRowLensFin` formula for `addRows`. -/
theorem addRows_def (μ ν : YoungDiagram) :
    ∃ hf : Antitone (fun i : Fin (max (μ.colLen 0) (ν.colLen 0)) ↦ μ.rowLen i + ν.rowLen i),
      addRows μ ν = ofRowLensFin _ hf := ⟨addRowLen_anti μ ν _, rfl⟩

@[simp, grind =] theorem rowLen_addRows (μ ν : YoungDiagram) (i : ℕ) :
    (addRows μ ν).rowLen i = μ.rowLen i + ν.rowLen i := by
  obtain ⟨hf, hdef⟩ := addRows_def μ ν; rw [hdef]
  by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
  · exact rowLen_ofRowLensFin _ hf ⟨i, hi⟩
  · have hge := Nat.le_of_not_lt hi
    rw [rowLen_ofRowLensFin_eq_zero_of_le _ hf hge,
      rowLen_eq_zero_of_colLen_le ((le_max_left _ _).trans hge),
      rowLen_eq_zero_of_colLen_le ((le_max_right _ _).trans hge)]

@[simp, grind =] theorem colLen_zero_addRows (μ ν : YoungDiagram) :
    (addRows μ ν).colLen 0 = max (μ.colLen 0) (ν.colLen 0) := by
  obtain ⟨hf, hdef⟩ := addRows_def μ ν
  refine le_antisymm (hdef ▸ colLen_zero_ofRowLensFin_le _ hf) (max_le ?_ ?_) <;>
    exact colLen_le_of_le (le_of_forall_rowLen_le fun i ↦ by simp) 0

@[simp, grind =] theorem card_addRows (μ ν : YoungDiagram) :
    (addRows μ ν).card = μ.card + ν.card := by
  rw [card_eq_sum_range_rowLen (addRows μ ν) (by rw [colLen_zero_addRows]),
    card_eq_sum_range_rowLen μ (le_max_left _ _),
    card_eq_sum_range_rowLen ν (le_max_right _ _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ rowLen_addRows μ ν i

@[simp, grind =] theorem rowLens_addRows (μ ν : YoungDiagram) :
    (addRows μ ν).rowLens = addRowLens μ.rowLens ν.rowLens := by
  refine List.ext_getElem (by
    rw [length_rowLens, colLen_zero_addRows, length_addRowLens,
      length_rowLens, length_rowLens]) fun i hi₁ _ ↦ ?_
  rw [← getD_eq_getElem _ 0 hi₁, getD_rowLens, rowLen_addRows,
    getElem_addRowLens, getD_rowLens, getD_rowLens]

/-- Shift every entry of a natural-number word upward by `k` (`I^k(w)`). -/
def shiftSeq (k : ℕ) (w : List ℕ) : List ℕ := w.map (· + k)

/-- Explicit `List.map` formula for `shiftSeq`. -/
theorem shiftSeq_def (k : ℕ) (w : List ℕ) : shiftSeq k w = w.map (· + k) := by rfl

@[simp, grind =] theorem shiftSeq_nil (k : ℕ) : shiftSeq k ([] : List ℕ) = [] := by rfl

@[simp, grind =] theorem shiftSeq_cons (k a : ℕ) (w : List ℕ) :
    shiftSeq k (a :: w) = (a + k) :: shiftSeq k w := by rfl

@[simp, grind =] theorem shiftSeq_zero (w : List ℕ) : shiftSeq 0 w = w := by simp [shiftSeq]

/-- Shifting by `k + 1` applies a unit shift after shifting by `k`. -/
theorem shiftSeq_succ (k : ℕ) (w : List ℕ) :
    shiftSeq (k + 1) w = shiftSeq 1 (shiftSeq k w) := by
  simp [shiftSeq, Function.comp_def, Nat.add_assoc]

@[simp, grind =] theorem length_shiftSeq (k : ℕ) (w : List ℕ) :
    (shiftSeq k w).length = w.length := by simp [shiftSeq]

@[simp, grind =] theorem getElem_shiftSeq (k : ℕ) (w : List ℕ) (i : ℕ)
    (hi : i < (shiftSeq k w).length) : (shiftSeq k w)[i] = w[i]'(by simpa using hi) + k := by
  simp [shiftSeq]

@[simp, grind =] theorem shiftSeq_append (k : ℕ) (w₁ w₂ : List ℕ) :
    shiftSeq k (w₁ ++ w₂) = shiftSeq k w₁ ++ shiftSeq k w₂ := by simp [shiftSeq]

theorem mem_shiftSeq_iff {k x : ℕ} {w : List ℕ} :
    x ∈ shiftSeq k w ↔ ∃ y ∈ w, y + k = x := by simp [shiftSeq]

/-- Helper bounding the length of a list of positive natural numbers by its sum. -/
theorem length_le_sum_of_one_le : ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum
  | [], _ => le_rfl
  | x :: xs, h => by
    have := h x List.mem_cons_self
    have := length_le_sum_of_one_le fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons, List.sum_cons]; omega

/-- Helper showing a list of positive integers with sum equal to length consists solely of `1`s. -/
theorem eq_replicate_one_of_sum_eq_length :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → l.sum = l.length → l = List.replicate l.length 1
  | [], _, _ => rfl
  | x :: xs, hpos, hsum => by
    have := hpos x List.mem_cons_self
    have hxs_pos : ∀ y ∈ xs, 1 ≤ y := fun y hy ↦ hpos y (List.mem_cons_of_mem _ hy)
    have := length_le_sum_of_one_le hxs_pos
    simp only [List.sum_cons, List.length_cons] at hsum
    rw [show x = 1 by omega, List.length_cons, List.replicate_succ,
      ← eq_replicate_one_of_sum_eq_length hxs_pos (by omega)]

/-- Uniformly shifting a word by `k` preserves the row-length shape of its Robinson--Schensted
insertion tableau. -/
theorem map_length_robinsonSchensted_fst_shiftSeq (k : ℕ) (w : List ℕ) :
    (robinsonSchensted (shiftSeq k w)).1.map List.length =
      (robinsonSchensted w).1.map List.length :=
  map_length_robinsonSchensted_fst_map_of_strictMono (fun _ _ h ↦ Nat.add_lt_add_right h k) w

/-- The insertion tableau of a strictly decreasing word `w` has `w.length` rows of length `1`. -/
theorem map_length_robinsonSchensted_fst_of_sortedGT {α : Type*} [LinearOrder α] {w : List α}
    (hw : w.SortedGT) :
    (robinsonSchensted w).1.map List.length = List.replicate w.length 1 := by
  have htab := isTableauRows_robinsonSchensted_fst w
  have hge : w.length ≤ (robinsonSchensted w).1.length :=
    (exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst w w.length).mp
      ⟨w, List.Sublist.refl w, hw, rfl⟩
  have hpos : ∀ c ∈ (robinsonSchensted w).1.map List.length, 1 ≤ c := fun c hc ↦ by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact Nat.succ_le_of_lt (List.length_pos_iff.mpr fun hnil ↦ htab.nil_notMem (hnil ▸ hr))
  have hsum : ((robinsonSchensted w).1.map List.length).sum = w.length :=
    List.length_flatten ▸ (flatten_robinsonSchensted_fst_perm w).length_eq
  have hle := length_le_sum_of_one_le hpos
  have hlen : ((robinsonSchensted w).1.map List.length).length = w.length := by
    rw [List.length_map] at hle ⊢; omega
  exact hlen ▸ eq_replicate_one_of_sum_eq_length hpos (hsum.trans hlen.symm)

/-! ### RSK shapes, 1-indexed permutation words, Schensted's theorem, and special shapes -/

private theorem sortedLT_eq_of_perm {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.SortedLT → l₂.SortedLT → l₁.Perm l₂ → l₁ = l₂
  | [], l₂, _, _, hp => (List.length_eq_zero_iff.mp hp.symm.length_eq).symm
  | a :: l₁, [], _, _, hp => absurd hp.length_eq (by simp)
  | a :: l₁, b :: l₂, h₁, h₂, hp => by
    obtain ⟨ha, hl₁⟩ := List.sortedLT_cons.mp h₁; obtain ⟨hb, hl₂⟩ := List.sortedLT_cons.mp h₂
    have hab : a = b := by
      rcases List.mem_cons.mp (hp.mem_iff.mp List.mem_cons_self) with rfl | h
      · rfl
      · rcases List.mem_cons.mp (hp.symm.mem_iff.mp List.mem_cons_self) with h' | h'
        · exact h'.symm
        · exact absurd (ha b h') (lt_asymm (hb a h))
    subst hab; exact congrArg (a :: ·) (sortedLT_eq_of_perm hl₁ hl₂ hp.cons_inv)

private theorem sortedGT_eq_of_perm {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.SortedGT) (h₂ : l₂.SortedGT) (hp : l₁.Perm l₂) : l₁ = l₂ :=
  List.reverse_injective (sortedLT_eq_of_perm h₁.reverse h₂.reverse
    ((List.reverse_perm l₁).trans (hp.trans (List.reverse_perm l₂).symm)))

/-- The Robinson--Schensted--Knuth partition shape of `σ : Equiv.Perm (Fin n)`. -/
noncomputable def rskShape {n : ℕ} (σ : Equiv.Perm (Fin n)) : n.Partition := (TauCeti.rsk n σ).1

/-- Explicit `TauCeti.rsk` formula for `rskShape`. -/
theorem rskShape_def {n : ℕ} (σ : Equiv.Perm (Fin n)) : rskShape σ = (TauCeti.rsk n σ).1 := by rfl

@[simp, grind =] theorem sort_parts_rskShape {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (rskShape σ).parts.sort (· ≥ ·) =
      (robinsonSchensted (List.ofFn σ)).1.map List.length := by
  rw [← rowLens_ofPartition_eq_sort_parts, rskShape_def, rowLens_ofPartition_rsk_apply]

@[grind =] theorem rowLens_ofPartition_rskShape {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (ofPartition (rskShape σ)).rowLens =
      (robinsonSchensted (List.ofFn σ)).1.map List.length := rowLens_ofPartition_rsk_apply σ

/-- The 1-indexed one-line word `[σ(0) + 1, …, σ(n - 1) + 1]` of `σ : Equiv.Perm (Fin n)`. -/
def oneLineWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  (List.ofFn σ).map fun i ↦ i.val + 1

/-- Explicit `List.ofFn` formula for `oneLineWord`. -/
theorem oneLineWord_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    oneLineWord σ = (List.ofFn σ).map fun i ↦ i.val + 1 := by rfl

@[simp, grind =] theorem length_oneLineWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (oneLineWord σ).length = n := by simp [oneLineWord]

@[simp, grind =] theorem getElem_oneLineWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : i < (oneLineWord σ).length) :
    (oneLineWord σ)[i] = (σ ⟨i, by simpa using hi⟩).val + 1 := by simp [oneLineWord]

/-- The 1-indexed one-line word of `σ : Equiv.Perm (Fin n)` is a permutation of `[1, …, n]`. -/
theorem oneLineWord_perm_range' {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (oneLineWord σ).Perm (List.range' 1 n) := by
  have hp : (List.ofFn σ).Perm (List.finRange n) := by
    simpa [List.ofFn_eq_map] using σ.map_finRange_perm
  have hr : (List.finRange n).map (fun i : Fin n ↦ i.val + 1) = List.range' 1 n :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp [Nat.add_comm]
  exact hr ▸ hp.map (fun i : Fin n ↦ i.val + 1)

/-- The 1-indexed one-line word of a permutation has no duplicate entries. -/
theorem nodup_oneLineWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : (oneLineWord σ).Nodup :=
  (oneLineWord_perm_range' σ).nodup_iff.mpr List.nodup_range'

theorem mem_oneLineWord_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : ℕ} :
    x ∈ oneLineWord σ ↔ 1 ≤ x ∧ x ≤ n := by
  rw [(oneLineWord_perm_range' σ).mem_iff, List.mem_range']
  exact ⟨fun ⟨i, hi, heq⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩⟩

/-- A permutation is uniquely determined by its 1-indexed one-line word. -/
theorem oneLineWord_injective {n : ℕ} : Function.Injective (oneLineWord (n := n)) := by
  intro σ τ h; ext ⟨i, hi⟩
  have hget := congrArg (fun w : List ℕ ↦ w.getD i 0) h
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ (by simp [hi]),
    getElem_oneLineWord, getElem_oneLineWord] at hget
  exact Nat.add_right_cancel hget

private theorem ofOneLineWord_bounds {n : ℕ} {w : List ℕ} (hw : w.Perm (List.range' 1 n))
    (i : Fin n) : ∃ hi : i.val < w.length, 1 ≤ w[i.val]'hi ∧ w[i.val]'hi ≤ n := by
  have hi : i.val < w.length := (hw.length_eq.trans List.length_range') ▸ i.isLt
  obtain ⟨k, hk, heq⟩ := List.mem_range'.mp (hw.mem_iff.mp (List.getElem_mem hi))
  exact ⟨hi, by omega, by omega⟩

private theorem ofOneLineWord_idxOf_lt {n : ℕ} {w : List ℕ} (hw : w.Perm (List.range' 1 n))
    (j : Fin n) : w.idxOf (j.val + 1) < n := by
  have hlen : w.length = n := hw.length_eq.trans List.length_range'
  have hmem : j.val + 1 ∈ w := hw.mem_iff.mpr (List.mem_range'.mpr ⟨j.val, j.isLt, by omega⟩)
  have hlt := List.idxOf_lt_length_of_mem hmem; omega

/-- Reconstruct `Equiv.Perm (Fin n)` computably from a permutation `w` of `[1, …, n]`. -/
def ofOneLineWord {n : ℕ} (w : List ℕ) (hw : w.Perm (List.range' 1 n)) : Equiv.Perm (Fin n) where
  toFun i :=
    let hb := ofOneLineWord_bounds hw i
    ⟨w[i.val]'hb.1 - 1, by have := hb.2.1; have := hb.2.2; omega⟩
  invFun j := ⟨w.idxOf (j.val + 1), ofOneLineWord_idxOf_lt hw j⟩
  left_inv i := by
    ext; dsimp only; obtain ⟨hi, hge1, _⟩ := ofOneLineWord_bounds hw i
    rw [show w[i.val]'hi - 1 + 1 = w[i.val]'hi by omega]
    exact (hw.nodup_iff.mpr List.nodup_range').idxOf_getElem i.val hi
  right_inv j := by
    ext; dsimp only
    have hmem : j.val + 1 ∈ w := hw.mem_iff.mpr (List.mem_range'.mpr ⟨j.val, j.isLt, by omega⟩)
    have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem); omega

@[simp, grind =] theorem val_ofOneLineWord {n : ℕ} (w : List ℕ) (hw : w.Perm (List.range' 1 n))
    (i : Fin n) : ((ofOneLineWord w hw) i).val =
      w[i.val]'(by rw [hw.length_eq, List.length_range']; exact i.isLt) - 1 := by rfl

/-- Adding `1` to `((ofOneLineWord w hw) i).val` recovers `w[i]`. -/
theorem val_ofOneLineWord_apply {n : ℕ} (w : List ℕ) (hw : w.Perm (List.range' 1 n)) (i : Fin n) :
    ((ofOneLineWord w hw) i).val + 1 =
      w[i.val]'(by rw [hw.length_eq, List.length_range']; exact i.isLt) := by
  obtain ⟨_, hge1, _⟩ := ofOneLineWord_bounds hw i; rw [val_ofOneLineWord]; omega

@[simp, grind =] theorem oneLineWord_ofOneLineWord {n : ℕ} (w : List ℕ)
    (hw : w.Perm (List.range' 1 n)) : oneLineWord (ofOneLineWord w hw) = w := by
  have hlen : w.length = n := hw.length_eq.trans List.length_range'
  refine List.ext_getElem (by simp [hlen]) fun i _ hi₂ ↦ ?_
  rw [getElem_oneLineWord]; exact val_ofOneLineWord_apply w hw ⟨i, hlen ▸ hi₂⟩

@[simp, grind =] theorem ofOneLineWord_oneLineWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ofOneLineWord (oneLineWord σ) (oneLineWord_perm_range' σ) = σ :=
  oneLineWord_injective (oneLineWord_ofOneLineWord _ _)

/-- The RSK shape row lengths of `σ` coincide with the insertion-tableau row lengths of
`oneLineWord σ`. -/
theorem rowLens_ofPartition_rskShape_eq_oneLineWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (ofPartition (rskShape σ)).rowLens =
      (robinsonSchensted (oneLineWord σ)).1.map List.length := by
  rw [rowLens_ofPartition_rskShape, oneLineWord_def]
  exact (map_length_robinsonSchensted_fst_map_of_strictMono
    (f := fun i : Fin n ↦ i.val + 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1) (List.ofFn σ)).symm

/-- **Schensted's longest increasing subsequence theorem on 1-indexed permutation words**. -/
theorem exists_sortedLT_sublist_oneLineWord_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (∃ s, s <+ oneLineWord σ ∧ s.SortedLT ∧ s.length = k) ↔
      k ≤ (ofPartition (rskShape σ)).rowLen 0 := by
  have hhead : (ofPartition (rskShape σ)).rowLen 0 =
      ((robinsonSchensted (oneLineWord σ)).1.headD []).length := by
    rw [← getD_rowLens, rowLens_ofPartition_rskShape_eq_oneLineWord]
    cases (robinsonSchensted (oneLineWord σ)).1 <;> rfl
  rw [hhead]
  exact exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
    (oneLineWord σ) (nodup_oneLineWord σ) k

/-- **Schensted's longest decreasing subsequence theorem on 1-indexed permutation words**. -/
theorem exists_sortedGT_sublist_oneLineWord_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (∃ s, s <+ oneLineWord σ ∧ s.SortedGT ∧ s.length = k) ↔
      k ≤ (ofPartition (rskShape σ)).colLen 0 := by
  rw [show (ofPartition (rskShape σ)).colLen 0 =
      (robinsonSchensted (oneLineWord σ)).1.length by
    rw [← length_rowLens, rowLens_ofPartition_rskShape_eq_oneLineWord, List.length_map]]
  exact exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst (oneLineWord σ) k

/-- `σ : Equiv.Perm (Fin n)` has the single-row RSK shape `(n)` iff `σ = 1`. -/
theorem rskShape_eq_indiscrete_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rskShape σ = Nat.Partition.indiscrete n ↔ σ = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Nat.Partition.ext ?_⟩
    rw [Multiset.card_eq_zero.mp (Nat.le_zero.mp (rskShape σ).card_parts_le),
      Multiset.card_eq_zero.mp (Nat.le_zero.mp (Nat.Partition.indiscrete 0).card_parts_le)]
  · constructor
    · intro hshape
      have hrow : (ofPartition (rskShape σ)).rowLen 0 = n := by
        rw [hshape, rowLen_ofPartition, Nat.Partition.indiscrete_parts hn.ne',
          Multiset.sort_singleton]; rfl
      obtain ⟨s, hs, hsort, hlen⟩ :=
        (exists_sortedLT_sublist_ofFn_iff_le_rowLen_zero_rsk σ n).mpr (by rw [← rskShape_def, hrow])
      rw [hs.eq_of_length (by simpa using hlen)] at hsort
      have hp : (List.ofFn σ).Perm (List.finRange n) := by
        simpa [List.ofFn_eq_map] using σ.map_finRange_perm
      have hfin_sort : (List.finRange n).SortedLT :=
        (List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simpa using hij).sortedLT
      have hfn : List.ofFn σ = List.ofFn (1 : Equiv.Perm (Fin n)) :=
        (sortedLT_eq_of_perm hsort hfin_sort hp).trans
          (List.ext_getElem (by simp) fun _ _ _ ↦ by simp)
      exact Equiv.ext fun i ↦ congrFun (List.ofFn_injective hfn) i
    · rintro rfl
      have hfin : List.ofFn (1 : Equiv.Perm (Fin n)) = List.finRange n :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      have hfin_sort : (List.ofFn (1 : Equiv.Perm (Fin n))).SortedLT :=
        hfin ▸ (List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simpa using hij).sortedLT
      have hge : n ≤ (ofPartition (rskShape (1 : Equiv.Perm (Fin n)))).rowLen 0 :=
        rskShape_def 1 ▸ (exists_sortedLT_sublist_ofFn_iff_le_rowLen_zero_rsk 1 n).mp
          ⟨List.ofFn (1 : Equiv.Perm (Fin n)), List.Sublist.refl _, hfin_sort, by simp⟩
      set μ := rskShape (1 : Equiv.Perm (Fin n))
      have hsum : (μ.parts.sort (· ≥ ·)).sum = n := Nat.Partition.sum_sort_parts μ
      cases hl : μ.parts.sort (· ≥ ·) with
      | nil => rw [hl, List.sum_nil] at hsum; omega
      | cons a tl =>
        have ha : n ≤ a := by simpa [rowLen_ofPartition, hl] using hge
        have htl_len := length_le_sum_of_one_le (l := tl) fun x hx ↦
          μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (hl ▸ List.mem_cons_of_mem _ hx))
        rw [hl, List.sum_cons] at hsum
        have htl_nil : tl = [] := List.length_eq_zero_iff.mp (by omega)
        subst htl_nil; simp only [List.sum_nil, add_zero] at hsum; subst hsum
        apply Nat.Partition.sort_parts_injective; dsimp only
        rw [hl, Nat.Partition.indiscrete_parts hn.ne', Multiset.sort_singleton]

/-- `σ : Equiv.Perm (Fin n)` has the single-column RSK shape `(1^n)` iff `σ` is `i ↦ n - 1 - i`. -/
theorem rskShape_eq_ones_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rskShape σ = TauCeti.Nat.Partition.ones n ↔ ∀ i : Fin n, (σ i).val + i.val + 1 = n := by
  constructor
  · intro hshape
    have hcol : (ofPartition (rskShape σ)).colLen 0 = n := by
      rw [hshape, colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
        Multiset.card_replicate]
    obtain ⟨s, hs, hsort, hlen⟩ :=
      (exists_sortedGT_sublist_ofFn_iff_le_colLen_zero_rsk σ n).mpr (by rw [← rskShape_def, hcol])
    rw [hs.eq_of_length (by simpa using hlen)] at hsort
    have hp1 : (List.ofFn σ).Perm (List.finRange n) := by
      simpa [List.ofFn_eq_map] using σ.map_finRange_perm
    have hp2 : (List.ofFn (Fin.revPerm : Equiv.Perm (Fin n))).Perm (List.finRange n) := by
      simpa [List.ofFn_eq_map] using (Fin.revPerm : Equiv.Perm (Fin n)).map_finRange_perm
    have hrev_sort : (List.ofFn (Fin.revPerm : Equiv.Perm (Fin n))).SortedGT := by
      refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_).sortedGT
      simp only [List.getElem_ofFn, Fin.revPerm_apply, Fin.lt_def, Fin.val_rev]
      rw [List.length_ofFn] at hi hj; omega
    have hfn := List.ofFn_injective (sortedGT_eq_of_perm hsort hrev_sort (hp1.trans hp2.symm))
    intro i; rw [congrFun hfn i, Fin.revPerm_apply, Fin.val_rev]; omega
  · intro hrev
    have hsort : (List.ofFn σ).SortedGT := by
      refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_).sortedGT
      rw [List.length_ofFn] at hi hj; simp only [List.getElem_ofFn, Fin.lt_def]
      have h1 := hrev ⟨i, hi⟩; have h2 := hrev ⟨j, hj⟩; dsimp only at h1 h2; omega
    have hge : n ≤ (ofPartition (rskShape σ)).colLen 0 := by
      rw [rskShape_def, ← exists_sortedGT_sublist_ofFn_iff_le_colLen_zero_rsk]
      exact ⟨List.ofFn σ, List.Sublist.refl _, hsort, by simp⟩
    rw [colLen_zero_ofPartition, ← Multiset.length_sort (r := (· ≥ ·))] at hge
    have hpos : ∀ x ∈ (rskShape σ).parts.sort (· ≥ ·), 1 ≤ x := fun x hx ↦
      (rskShape σ).parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
    have hsum := Nat.Partition.sum_sort_parts (rskShape σ)
    have hle := length_le_sum_of_one_le hpos
    have hlen : ((rskShape σ).parts.sort (· ≥ ·)).length = n := by omega
    have hl_eq := eq_replicate_one_of_sum_eq_length hpos (hsum.trans hlen.symm)
    rw [hlen] at hl_eq; apply Nat.Partition.ext
    rw [← Multiset.sort_eq (rskShape σ).parts (· ≥ ·), hl_eq, TauCeti.Nat.Partition.ones_parts,
      Multiset.coe_replicate]

/-- The hook partition `(m, 1^{n - m})` of `n` for `1 ≤ m ≤ n`. -/
def hookPartition (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) : n.Partition where
  parts := ((m :: List.replicate (n - m) 1 : List ℕ) : Multiset ℕ)
  parts_pos {x} hx := by
    rcases List.mem_cons.mp (Multiset.mem_coe.mp hx) with rfl | hx
    · omega
    · rw [List.eq_of_mem_replicate hx]; decide
  parts_sum := by simp; omega

/-- Explicit parts formula for `hookPartition`. -/
theorem hookPartition_def (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (hookPartition m n hm hmn).parts =
      ((m :: List.replicate (n - m) 1 : List ℕ) : Multiset ℕ) := by rfl

@[simp, grind =] theorem sort_parts_hookPartition (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (hookPartition m n hm hmn).parts.sort (· ≥ ·) = m :: List.replicate (n - m) 1 := by
  rw [hookPartition_def, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (List.pairwise_cons.mpr
    ⟨fun x hx ↦ by simp [List.eq_of_mem_replicate hx, hm],
      List.pairwise_replicate.mpr (Or.inr le_rfl)⟩)

@[grind =] theorem rowLens_ofPartition_hookPartition (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (ofPartition (hookPartition m n hm hmn)).rowLens = m :: List.replicate (n - m) 1 := by
  rw [rowLens_ofPartition_eq_sort_parts, sort_parts_hookPartition]

/-- Uniqueness of the hook partition from `rowLen 0 = m` and `colLen 0 = n - m + 1`. -/
theorem eq_hookPartition_of_rowLen_zero_of_colLen_zero {m n : ℕ} {μ : n.Partition} (hm : 1 ≤ m)
    (hmn : m ≤ n) (hrow : (ofPartition μ).rowLen 0 = m)
    (hcol : (ofPartition μ).colLen 0 = n - m + 1) : μ = hookPartition m n hm hmn := by
  apply Nat.Partition.sort_parts_injective; dsimp only; rw [sort_parts_hookPartition]
  have hlen : (μ.parts.sort (· ≥ ·)).length = n - m + 1 := by
    rw [Multiset.length_sort, ← colLen_zero_ofPartition, hcol]
  have hsum := Nat.Partition.sum_sort_parts μ
  cases hl : μ.parts.sort (· ≥ ·) with
  | nil => rw [hl, List.length_nil] at hlen; omega
  | cons a tl =>
    have ha : a = m := by simpa [rowLen_ofPartition, hl] using hrow
    have htl_len : tl.length = n - m := by rw [hl, List.length_cons] at hlen; omega
    have htl_sum : tl.sum = n - m := by rw [hl, List.sum_cons, ha] at hsum; omega
    have htl_eq := eq_replicate_one_of_sum_eq_length
      (fun x hx ↦ μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (hl ▸ List.mem_cons_of_mem _ hx)))
      (htl_sum.trans htl_len.symm)
    rw [htl_len] at htl_eq; rw [ha, htl_eq]

/-- The two-column partition `(2^m, 1^{n - 2m})` of `n` for `2 * m ≤ n`. -/
def twoColPartition (m n : ℕ) (h2m : 2 * m ≤ n) : n.Partition where
  parts := ((List.replicate m 2 ++ List.replicate (n - 2 * m) 1 : List ℕ) : Multiset ℕ)
  parts_pos {x} hx := by
    rcases List.mem_append.mp (Multiset.mem_coe.mp hx) with hx | hx <;>
      · rw [List.eq_of_mem_replicate hx]; decide
  parts_sum := by simp; omega

/-- Explicit parts formula for `twoColPartition`. -/
theorem twoColPartition_def (m n : ℕ) (h2m : 2 * m ≤ n) : (twoColPartition m n h2m).parts =
    ((List.replicate m 2 ++ List.replicate (n - 2 * m) 1 : List ℕ) : Multiset ℕ) := by rfl

@[simp, grind =] theorem sort_parts_twoColPartition (m n : ℕ) (h2m : 2 * m ≤ n) :
    (twoColPartition m n h2m).parts.sort (· ≥ ·) =
      List.replicate m 2 ++ List.replicate (n - 2 * m) 1 := by
  rw [twoColPartition_def, Multiset.coe_sort]
  refine List.mergeSort_eq_self _ (List.pairwise_append.mpr
    ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), List.pairwise_replicate.mpr (Or.inr le_rfl),
      fun x hx y hy ↦ ?_⟩)
  rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]; decide

@[grind =] theorem rowLens_ofPartition_twoColPartition (m n : ℕ) (h2m : 2 * m ≤ n) :
    (ofPartition (twoColPartition m n h2m)).rowLens =
      List.replicate m 2 ++ List.replicate (n - 2 * m) 1 := by
  rw [rowLens_ofPartition_eq_sort_parts, sort_parts_twoColPartition]

private theorem eq_replicate_two_append_replicate_one :
    ∀ {l : List ℕ}, l.SortedGE → (∀ x ∈ l, 1 ≤ x) → (∀ x ∈ l, x ≤ 2) →
      l = List.replicate (l.count 2) 2 ++ List.replicate (l.count 1) 1
  | [], _, _, _ => rfl
  | x :: xs, hsort, hpos, hle2 => by
    obtain ⟨hx_all, hxs_sort⟩ := List.sortedGE_cons.mp hsort
    have := hpos x List.mem_cons_self; have := hle2 x List.mem_cons_self
    have ih := eq_replicate_two_append_replicate_one hxs_sort
      (fun y hy ↦ hpos y (List.mem_cons_of_mem _ hy))
      (fun y hy ↦ hle2 y (List.mem_cons_of_mem _ hy))
    rcases (by omega : x = 2 ∨ x = 1) with rfl | rfl
    · simp only [List.count_cons_self, List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 1),
        List.replicate_succ, List.cons_append]
      exact congrArg (2 :: ·) ih
    · have hc2 : xs.count 2 = 0 :=
        List.count_eq_zero_of_not_mem fun h2 ↦ by have := hx_all 2 h2; omega
      rw [hc2, List.replicate_zero, List.nil_append] at ih
      simp only [List.count_cons_of_ne (by decide : (1 : ℕ) ≠ 2), hc2, List.count_cons_self,
        List.replicate_zero, List.nil_append, List.replicate_succ]
      exact congrArg (1 :: ·) ih

/-- Uniqueness of the two-column partition from `rowLen 0 = 2` and `colLen 0 = n - m`. -/
theorem eq_twoColPartition_of_rowLen_zero_of_colLen_zero
    {m n : ℕ} {μ : n.Partition} (h2m : 2 * m ≤ n) (hrow : (ofPartition μ).rowLen 0 = 2)
    (hcol : (ofPartition μ).colLen 0 = n - m) : μ = twoColPartition m n h2m := by
  apply Nat.Partition.sort_parts_injective; dsimp only; rw [sort_parts_twoColPartition]
  set l := μ.parts.sort (· ≥ ·)
  have hsort : l.SortedGE := (Multiset.pairwise_sort μ.parts (· ≥ ·)).sortedGE
  have hpos : ∀ x ∈ l, 1 ≤ x := fun x hx ↦ μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hle2 : ∀ x ∈ l, x ≤ 2 := by
    cases hl : l with
    | nil => simp
    | cons a tl =>
      have ha : a = 2 := by simpa [rowLen_ofPartition, l, hl] using hrow
      obtain ⟨ha_all, -⟩ := List.sortedGE_cons.mp (hl ▸ hsort)
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact (ha_all x hx).trans ha.le
  have hrep := eq_replicate_two_append_replicate_one hsort hpos hle2
  have hlen : l.length = n - m := by
    rw [Multiset.length_sort, ← colLen_zero_ofPartition, hcol]
  have hlen' : l.count 2 + l.count 1 = n - m := by
    simpa using (congrArg List.length hrep).symm.trans hlen
  have hsum' : l.count 2 * 2 + l.count 1 = n := by
    simpa using (congrArg List.sum hrep).symm.trans (Nat.Partition.sum_sort_parts μ)
  rw [hrep, show l.count 2 = m by omega, show l.count 1 = n - 2 * m by omega]

/-! ### RSK-completeness, cycle partitions, cyclic/almost-cyclic permutations, and paths -/

/-- The full cycle-type partition of `σ : Equiv.Perm (Fin n)` as a bundled `n.Partition`. -/
def cyclePartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : n.Partition where
  parts := σ.partition.parts
  parts_pos := σ.partition.parts_pos
  parts_sum := σ.partition.parts_sum.trans (Fintype.card_fin n)

theorem cyclePartition_def {n : ℕ} (σ : Equiv.Perm (Fin n)) : cyclePartition σ =
    ⟨σ.partition.parts, σ.partition.parts_pos,
      σ.partition.parts_sum.trans (Fintype.card_fin n)⟩ := by rfl

@[simp, grind =] theorem parts_cyclePartition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (cyclePartition σ).parts = σ.partition.parts := by rfl

theorem cyclePartition_eq_iff_parts {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : n.Partition) :
    cyclePartition σ = c ↔ σ.partition.parts = c.parts := Nat.Partition.ext_iff

@[grind =] theorem count_one_parts_cyclePartition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (cyclePartition σ).parts.count 1 = n - #σ.support := by
  rw [parts_cyclePartition, count_one_parts_partition, Fintype.card_fin]

/-- A subset `S ⊆ Equiv.Perm (Fin n)` is **RSK-complete** if every non-trivial partition of `n`
(excluding `(n)` and `(1^n)`) is the RSK shape of some `σ ∈ S`. -/
def IsRSKCompleteSet {n : ℕ} (S : Set (Equiv.Perm (Fin n))) : Prop :=
  ∀ μ : n.Partition, μ ≠ Nat.Partition.indiscrete n → μ ≠ TauCeti.Nat.Partition.ones n →
    ∃ σ ∈ S, rskShape σ = μ

theorem isRSKCompleteSet_def {n : ℕ} (S : Set (Equiv.Perm (Fin n))) : IsRSKCompleteSet S =
    (∀ μ : n.Partition, μ ≠ Nat.Partition.indiscrete n → μ ≠ TauCeti.Nat.Partition.ones n →
      ∃ σ ∈ S, rskShape σ = μ) := by rfl

@[simp, grind =] theorem isRSKCompleteSet_iff {n : ℕ} {S : Set (Equiv.Perm (Fin n))} :
    IsRSKCompleteSet S ↔
      ∀ μ : n.Partition, μ ≠ Nat.Partition.indiscrete n → μ ≠ TauCeti.Nat.Partition.ones n →
        ∃ σ ∈ S, rskShape σ = μ := by rfl

/-- A cycle decomposition `c : n.Partition` is **RSK-complete** if the set of permutations in
`Equiv.Perm (Fin n)` with cycle partition `c` is RSK-complete. -/
def IsRSKCompleteCycleType {n : ℕ} (c : n.Partition) : Prop :=
  IsRSKCompleteSet {σ : Equiv.Perm (Fin n) | cyclePartition σ = c}

theorem isRSKCompleteCycleType_def {n : ℕ} (c : n.Partition) : IsRSKCompleteCycleType c =
    IsRSKCompleteSet {σ : Equiv.Perm (Fin n) | cyclePartition σ = c} := by rfl

@[simp, grind =] theorem isRSKCompleteCycleType_iff {n : ℕ} {c : n.Partition} :
    IsRSKCompleteCycleType c ↔
      ∀ μ : n.Partition, μ ≠ Nat.Partition.indiscrete n → μ ≠ TauCeti.Nat.Partition.ones n →
        ∃ σ : Equiv.Perm (Fin n), cyclePartition σ = c ∧ rskShape σ = μ := by
  simp [isRSKCompleteCycleType_def]

/-- A permutation `σ : Equiv.Perm (Fin n)` is **cyclic** if its full cycle partition is `(n)`. -/
def IsCyclicPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  cyclePartition σ = Nat.Partition.indiscrete n

theorem isCyclicPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsCyclicPerm σ = (cyclePartition σ = Nat.Partition.indiscrete n) := by rfl

@[simp, grind =] theorem isCyclicPerm_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsCyclicPerm σ ↔ cyclePartition σ = Nat.Partition.indiscrete n := by rfl

/-- For `2 ≤ n`, `σ` is cyclic iff `σ` is a single cycle with `#σ.support = n`. -/
theorem isCyclicPerm_iff_isCycle_and_card_support {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) : IsCyclicPerm σ ↔ σ.IsCycle ∧ #σ.support = n := by
  rw [isCyclicPerm_iff, cyclePartition_eq_iff_parts,
    Nat.Partition.indiscrete_parts (by omega : n ≠ 0), ← cycleType_eq_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← filter_parts_partition_eq_cycleType, h,
      Multiset.filter_eq_self.mpr fun x hx ↦ (Multiset.mem_singleton.mp hx) ▸ hn]
  · rw [parts_partition, h, Fintype.card_fin, (cycleType_eq_singleton_iff.mp h).2,
      Nat.sub_self, Multiset.replicate_zero, add_zero]

/-- Conjugation criterion for cyclicity: if `1 ≤ n` and `v : Equiv.Perm (Fin n)` orders `Fin n`
into a single `σ`-orbit `v(0) ↦ v(1) ↦ ⋯ ↦ v(n - 1) ↦ v(0)`, then `IsCyclicPerm σ`. -/
theorem isCyclicPerm_of_fin_cycle {n : ℕ} (hn : 1 ≤ n) {σ v : Equiv.Perm (Fin n)}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n), σ (v ⟨i, by omega⟩) = v ⟨i + 1, hi⟩)
    (hwrap : σ (v ⟨n - 1, by omega⟩) = v ⟨0, by omega⟩) : IsCyclicPerm σ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [isCyclicPerm_iff, cyclePartition_eq_iff_parts,
    Nat.Partition.indiscrete_parts (Nat.succ_ne_zero m)]
  have hconj : v⁻¹ * σ * v = finRotate (m + 1) := Equiv.ext fun ⟨i, hi⟩ ↦ by
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, v.symm_apply_eq]
    by_cases hilt : i < m
    · rw [finRotate_of_lt hilt]; exact hstep i (Nat.succ_lt_succ hilt)
    · have him : i = m := by omega
      subst him; rw [finRotate_last']; simpa using hwrap
  have hparts : (v⁻¹ * σ * v).partition.parts = σ.partition.parts := by
    simpa using parts_partition_conj v⁻¹ σ
  rw [← hparts, hconj, parts_partition_finRotate (Nat.succ_ne_zero m)]

/-- A permutation `σ : Equiv.Perm (Fin n)` is **almost cyclic** if `2 ≤ n` and its full cycle
partition is `(n - 1, 1)`. -/
def IsAlmostCyclicPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ hn : 2 ≤ n, cyclePartition σ = Nat.Partition.twoRow n 1 hn

theorem isAlmostCyclicPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsAlmostCyclicPerm σ = (∃ hn : 2 ≤ n, cyclePartition σ = Nat.Partition.twoRow n 1 hn) := by rfl

@[simp, grind =] theorem isAlmostCyclicPerm_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsAlmostCyclicPerm σ ↔ ∃ hn : 2 ≤ n, cyclePartition σ = Nat.Partition.twoRow n 1 hn := by rfl

/-- For `3 ≤ n`, `σ` is almost cyclic iff `σ` is a single cycle with `#σ.support = n - 1`. -/
theorem isAlmostCyclicPerm_iff_isCycle_and_card_support {n : ℕ} (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin n)) : IsAlmostCyclicPerm σ ↔ σ.IsCycle ∧ #σ.support = n - 1 := by
  have hn2 : 2 * 1 ≤ n := by omega
  rw [isAlmostCyclicPerm_iff]
  constructor
  · rintro ⟨_, hpart⟩
    rw [cyclePartition_eq_iff_parts, Nat.Partition.twoRow_parts,
      ite_eq_left (by decide : 0 < 1)] at hpart
    rw [← cycleType_eq_singleton_iff, ← filter_parts_partition_eq_cycleType, hpart,
      Multiset.insert_eq_cons, Multiset.filter_cons_of_pos _ (by omega : 2 ≤ n - 1),
      Multiset.filter_singleton, ite_eq_right (by decide : ¬ 2 ≤ 1)]; simp
  · rintro ⟨hcyc, hsupp⟩
    refine ⟨hn2, (cyclePartition_eq_iff_parts _ _).mpr ?_⟩
    rw [Nat.Partition.twoRow_parts, ite_eq_left (by decide : 0 < 1),
      parts_partition_of_isCycle hcyc, hsupp, Fintype.card_fin,
      show n - (n - 1) = 1 by omega, Multiset.replicate_one, Multiset.insert_eq_cons]

/-- Conjugation criterion for almost-cyclicity: if `2 ≤ n` and `v : Equiv.Perm (Fin n)` sends
`n - 1` to a fixed point of `σ` and `{0, …, n - 2}` to a `(n - 1)`-cycle of `σ`, then
`IsAlmostCyclicPerm σ`. -/
theorem isAlmostCyclicPerm_of_fixed_and_cycle {n : ℕ} (hn : 2 ≤ n) {σ v : Equiv.Perm (Fin n)}
    (hfix : σ (v ⟨n - 1, by omega⟩) = v ⟨n - 1, by omega⟩)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n - 1), σ (v ⟨i, by omega⟩) = v ⟨i + 1, by omega⟩)
    (hwrap : 2 < n → σ (v ⟨n - 2, by omega⟩) = v ⟨0, by omega⟩) : IsAlmostCyclicPerm σ := by
  have hn2 : 2 * 1 ≤ n := by omega
  have hparts : (v⁻¹ * σ * v).partition.parts = σ.partition.parts := by
    simpa using parts_partition_conj v⁻¹ σ
  rcases eq_or_lt_of_le hn with rfl | hgt2
  · refine ⟨hn2, (cyclePartition_eq_iff_parts _ _).mpr ?_⟩
    have h1 : (v⁻¹ * σ * v) ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, v.symm_apply_eq]; exact hfix
    have h0 : (v⁻¹ * σ * v) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
      by_contra hne
      have heq1 : (v⁻¹ * σ * v) ⟨0, by decide⟩ = ⟨1, by decide⟩ := by
        rcases hval : (v⁻¹ * σ * v) ⟨0, by decide⟩ with ⟨k, hk⟩
        have hk0 : k ≠ 0 := fun hk0 ↦ hne (by rw [hval]; subst hk0; rfl)
        exact Fin.ext (by dsimp; omega)
      exact absurd (congrArg Fin.val ((v⁻¹ * σ * v).injective (heq1.trans h1.symm))) (by decide)
    have hconj : v⁻¹ * σ * v = 1 := Equiv.ext fun ⟨i, hi⟩ ↦ by
      rcases i with _ | _ | i
      · exact h0
      · exact h1
      · omega
    rw [← hparts, hconj, parts_partition_one, Fintype.card_fin, Nat.Partition.twoRow_parts]; rfl
  · set j : Fin n := ⟨n - 2, by omega⟩
    have hconj : v⁻¹ * σ * v = Fin.cycleRange j := Equiv.ext fun ⟨i, hi⟩ ↦ by
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, v.symm_apply_eq]
      by_cases hij : n - 2 < i
      · have hi_last : i = n - 1 := by omega
        subst hi_last; rw [Fin.cycleRange_of_gt (by simp [j, Fin.lt_def]; omega)]; exact hfix
      · have hval := Fin.coe_cycleRange_of_le (i := ⟨i, hi⟩) (j := j)
          (by simp [j, Fin.le_def]; omega)
        by_cases heq : i = n - 2
        · subst heq; have hj_eq : (⟨n - 2, hi⟩ : Fin n) = j := rfl
          rw [hj_eq, ite_eq_left rfl] at hval
          have hcr : Fin.cycleRange j j = ⟨0, by omega⟩ := Fin.ext hval
          rw [hj_eq, hcr]; exact hwrap hgt2
        · rw [ite_eq_right (fun h ↦ heq (congrArg Fin.val h))] at hval
          have hcr : Fin.cycleRange j ⟨i, hi⟩ = ⟨i + 1, by omega⟩ := Fin.ext hval
          rw [hcr]; exact hstep i (by omega)
    have hct : (Fin.cycleRange j).cycleType = {n - 1} := by
      rw [Fin.cycleRange, cycleType_extendDomain, show (j : ℕ) + 1 = n - 1 by dsimp [j]; omega,
        cycleType_finRotate_of_le (by omega)]
    obtain ⟨hcyc, hsupp⟩ := cycleType_eq_singleton_iff.mp hct
    refine ⟨hn2, (cyclePartition_eq_iff_parts _ _).mpr ?_⟩
    rw [← hparts, hconj, Nat.Partition.twoRow_parts, ite_eq_left (by decide : 0 < 1),
      parts_partition_of_isCycle hcyc, hsupp, Fintype.card_fin,
      show n - (n - 1) = 1 by omega, Multiset.replicate_one, Multiset.insert_eq_cons]

/-- A sequence `w : List ℕ` of length `n` is a **path** if `w` is not a permutation of `{1, …, n}`
and some permutation `π` of `Fin w.length` satisfies `w[π(i)] = π(i + 1) + 1` for `i + 1 < n`. -/
def IsSeqPath (w : List ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin w.length),
    (∀ (i : ℕ) (hi : i + 1 < w.length), w[(π ⟨i, by omega⟩).val] = (π ⟨i + 1, hi⟩).val + 1) ∧
      ¬ w.Perm (List.range' 1 w.length)

theorem isSeqPath_def (w : List ℕ) : IsSeqPath w =
    (∃ π : Equiv.Perm (Fin w.length),
      (∀ (i : ℕ) (hi : i + 1 < w.length), w[(π ⟨i, by omega⟩).val] = (π ⟨i + 1, hi⟩).val + 1) ∧
        ¬ w.Perm (List.range' 1 w.length)) := by rfl

@[simp, grind =] theorem isSeqPath_iff {w : List ℕ} : IsSeqPath w ↔
    ∃ π : Equiv.Perm (Fin w.length),
      (∀ (i : ℕ) (hi : i + 1 < w.length), w[(π ⟨i, by omega⟩).val] = (π ⟨i + 1, hi⟩).val + 1) ∧
        ¬ w.Perm (List.range' 1 w.length) := by rfl

/-- The 1-indexed subarray `[ℓ, r]` of `w : List ℕ` is a **shifted path** if `1 ≤ ℓ ≤ r ≤ w.length`
and some permutation `π` of `Set.Icc ℓ r` satisfies `w[π(i) - 1] = π(i + 1)` for `ℓ ≤ i < r`. -/
def IsShiftedPath (w : List ℕ) (ℓ r : ℕ) : Prop :=
  1 ≤ ℓ ∧ ℓ ≤ r ∧ ∃ _ : r ≤ w.length, ∃ π : Equiv.Perm (Set.Icc ℓ r),
    ∀ (i : ℕ) (hℓ : ℓ ≤ i) (hr : i < r),
      w[(π ⟨i, ⟨hℓ, hr.le⟩⟩).val - 1]'(by have := (π ⟨i, ⟨hℓ, hr.le⟩⟩).2.2; omega) =
        (π ⟨i + 1, ⟨by omega, by omega⟩⟩).val

theorem isShiftedPath_def (w : List ℕ) (ℓ r : ℕ) : IsShiftedPath w ℓ r =
    (1 ≤ ℓ ∧ ℓ ≤ r ∧ ∃ _ : r ≤ w.length, ∃ π : Equiv.Perm (Set.Icc ℓ r),
      ∀ (i : ℕ) (hℓ : ℓ ≤ i) (hr : i < r),
        w[(π ⟨i, ⟨hℓ, hr.le⟩⟩).val - 1]'(by have := (π ⟨i, ⟨hℓ, hr.le⟩⟩).2.2; omega) =
          (π ⟨i + 1, ⟨by omega, by omega⟩⟩).val) := by rfl

@[simp, grind =] theorem isShiftedPath_iff {w : List ℕ} {ℓ r : ℕ} : IsShiftedPath w ℓ r ↔
    1 ≤ ℓ ∧ ℓ ≤ r ∧ ∃ _ : r ≤ w.length, ∃ π : Equiv.Perm (Set.Icc ℓ r),
      ∀ (i : ℕ) (hℓ : ℓ ≤ i) (hr : i < r),
        w[(π ⟨i, ⟨hℓ, hr.le⟩⟩).val - 1]'(by have := (π ⟨i, ⟨hℓ, hr.le⟩⟩).2.2; omega) =
          (π ⟨i + 1, ⟨by omega, by omega⟩⟩).val := by rfl

end Papers.arxiv_2301_07216
