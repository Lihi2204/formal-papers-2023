module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela E. Harris, Jan Kretschmann, J.
   Carlos Martínez Mori, "Lucky Cars and the Quicksort Algorithm", arXiv:2306.13065 (v1),
   https://arxiv.org/abs/2306.13065v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quicksort Algorithm, Figure 1 Trace, and Worst-Case Analysis

This module formalizes the divide-and-conquer `Quicksort` algorithm, its pivot comparison counts,
permutation and sortedness guarantees, order-embedding invariance, the explicit Figure 1 execution
trace, and the worst-case $n(n - 1)/2 = O(n^2)$ comparison bound from Pamela E. Harris, Jan
Kretschmann, and J. Carlos Martínez Mori, "Lucky Cars and the Quicksort Algorithm"
(`arXiv:2306.13065v1`).

The uniform-random average-case comparison analysis ($Q_n$, Equations (1)–(2)) and total-comparison
formulas and recurrences ($A_n$, Equations (3) and (5)) live in
`Papers.arxiv_2306_13065.QuicksortAnalysis`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PivotStrategy`, `rightmostPivot`, `firstPivot`, `rightmostPivot_def`, `rightmostPivot_apply`,
  `firstPivot_def`, `firstPivot_apply`: pivot selection rules for nonempty lists.
- `quicksortWith`, `quicksort`, `quicksort_def`, `quicksortWith_nil`, `quicksort_nil`,
  `quicksortWith_cons`, `quicksortWith_eq_of_length_eq_succ`, `quicksortWith_singleton`,
  `quicksort_singleton`: executable divide-and-conquer sorting and its unfolding API.
- `quicksortWith_perm`, `quicksort_perm`, `quicksortWith_pairwise_le`, `quicksort_pairwise_le`:
  permutation preservation and sortedness (`Pairwise (· ≤ ·)`).
- `quicksortComparisonsWith`, `quicksortComparisons`, `quicksortComparisons_def`,
  `quicksortComparisonsWith_nil`, `quicksortComparisons_nil`, `quicksortComparisonsWith_cons`,
  `quicksortComparisonsWith_eq_of_length_eq_succ`, `quicksortComparisonsWith_singleton`,
  `quicksortComparisons_singleton`, `quicksortComparisonsWith_map_of_strictMono`: exact pivot
  comparison counts and order-embedding invariance.
- `fig1Input`, `fig1Input_def`, `fig1_pass1_pivot`, `fig1_pass1_left`, `fig1_pass1_right`,
  `fig1_pass1_quicksort`, `fig1_pass2_left_quicksort`, `fig1_pass2_right_pivot`,
  `fig1_pass2_right_left`, `fig1_pass2_right_right`, `fig1_pass2_right_quicksort`,
  `fig1_quicksort_eq`, `fig1_comparisons`: explicit execution trace and comparison count verifying
  Figure 1 on `[2, 5, 3, 1, 8, 7, 6, 4]`.
- `sum_Icc_sub_eq_mul_div`, `quicksortComparisonsWith_le_worstCase`,
  `quicksortComparisons_finRange`, `quicksortComparisonsWith_firstPivot_finRange`,
  `quicksortWorstCase_bigO_footnote`, `quicksortWorstCase_isBigO_sq`: worst-case comparison bound
  $n(n - 1)/2$ and $O(n^2)$ asymptotics.

## Source correspondence

- Section 1 (Introduction, lines 76–83): `quicksortWith`, `quicksort`, `quicksortComparisonsWith`,
  `quicksortComparisons`.
- Section 1 (Figure 1, lines 87–175): `fig1Input` and `fig1_*` trace
  theorems.
- Section 1 (Worst-case analysis and Footnote 2, lines 177–180): `sum_Icc_sub_eq_mul_div`,
  `quicksortComparisonsWith_le_worstCase`, `quicksortComparisons_finRange`,
  `quicksortComparisonsWith_firstPivot_finRange`, `quicksortWorstCase_bigO_footnote`,
  `quicksortWorstCase_isBigO_sq`.
- Section 1 (Equations (1)–(3), lines 180–201) and Section 2 (Equation (5), lines 305–322): see
  `Papers.arxiv_2306_13065.QuicksortAnalysis`.

## Formalization notes

None for the definitions, figure traces, and worst-case bounds in this module. Note that the
caption of Figure 1 mentions sorting subarrays of length at most `3` by brute force, whereas the
body description recurses down to empty and singleton arrays; both produce the same sorted output
and final trace on `fig1Input`.
-/

public section

namespace Papers.arxiv_2306_13065

/-! ### Divide-and-Conquer Quicksort and Comparison Counts -/

/-- A pivot selection rule choosing an index in `Fin (m + 1)` for a list of length `m + 1`. -/
abbrev PivotStrategy : Type := (m : ℕ) → Fin (m + 1)

/-- The rightmost pivot selection strategy, choosing the last index `Fin.last m`. -/
def rightmostPivot : PivotStrategy := fun m ↦ Fin.last m

/-- The first-element pivot selection strategy, choosing index `0`. -/
def firstPivot : PivotStrategy := fun _ ↦ 0

/-- Definition lemma for `rightmostPivot`. -/
theorem rightmostPivot_def : rightmostPivot = fun m ↦ Fin.last m := by rfl

@[simp]
theorem rightmostPivot_apply (m : ℕ) : rightmostPivot m = Fin.last m := by rfl

/-- Definition lemma for `firstPivot`. -/
theorem firstPivot_def : firstPivot = fun _ ↦ 0 := by rfl

@[simp]
theorem firstPivot_apply (m : ℕ) : firstPivot m = 0 := by rfl

/-- Divide-and-conquer Quicksort parameterized by a `PivotStrategy`. -/
def quicksortWith (pivot : PivotStrategy) {α : Type*} [LinearOrder α] : List α → List α
  | [] => []
  | a :: l =>
    let xs := a :: l
    let i : Fin xs.length := (pivot l.length).cast (by simp [xs])
    let p := xs[i]
    let rest := xs.eraseIdx i
    let left := rest.filter fun x ↦ decide (x ≤ p)
    let right := rest.filter fun x ↦ decide (¬ x ≤ p)
    quicksortWith pivot left ++ p :: quicksortWith pivot right
termination_by xs => xs.length
decreasing_by
  · exact (List.length_filter_le (l := rest) _).trans_lt
      (by rw [show rest = xs.eraseIdx i from rfl, List.length_eraseIdx_of_lt i.isLt]; simp [xs])
  · exact (List.length_filter_le (l := rest) _).trans_lt
      (by rw [show rest = xs.eraseIdx i from rfl, List.length_eraseIdx_of_lt i.isLt]; simp [xs])

/-- Quicksort using the rightmost element as pivot. -/
def quicksort {α : Type*} [LinearOrder α] : List α → List α :=
  quicksortWith rightmostPivot

/-- Total number of pivot comparisons made by `quicksortWith pivot` on a list `l`. -/
def quicksortComparisonsWith (pivot : PivotStrategy) {α : Type*} [LinearOrder α] : List α → ℕ
  | [] => 0
  | a :: l =>
    let xs := a :: l
    let i : Fin xs.length := (pivot l.length).cast (by simp [xs])
    let p := xs[i]
    let rest := xs.eraseIdx i
    let left := rest.filter fun x ↦ decide (x ≤ p)
    let right := rest.filter fun x ↦ decide (¬ x ≤ p)
    l.length + quicksortComparisonsWith pivot left + quicksortComparisonsWith pivot right
termination_by xs => xs.length
decreasing_by
  · exact (List.length_filter_le (l := rest) _).trans_lt
      (by rw [show rest = xs.eraseIdx i from rfl, List.length_eraseIdx_of_lt i.isLt]; simp [xs])
  · exact (List.length_filter_le (l := rest) _).trans_lt
      (by rw [show rest = xs.eraseIdx i from rfl, List.length_eraseIdx_of_lt i.isLt]; simp [xs])

/-- Total number of pivot comparisons made by `quicksort` (rightmost pivot). -/
def quicksortComparisons {α : Type*} [LinearOrder α] : List α → ℕ :=
  quicksortComparisonsWith rightmostPivot

/-- Definition lemma for `quicksort`. -/
theorem quicksort_def {α : Type*} [LinearOrder α] (l : List α) :
    quicksort l = quicksortWith rightmostPivot l := by rfl

/-- Definition lemma for `quicksortComparisons`. -/
theorem quicksortComparisons_def {α : Type*} [LinearOrder α] (l : List α) :
    quicksortComparisons l = quicksortComparisonsWith rightmostPivot l := by rfl

@[simp] theorem quicksortWith_nil (pivot : PivotStrategy) {α : Type*} [LinearOrder α] :
    quicksortWith pivot ([] : List α) = [] := quicksortWith.eq_1 pivot

@[simp] theorem quicksort_nil {α : Type*} [LinearOrder α] :
    quicksort ([] : List α) = [] := quicksortWith_nil rightmostPivot

@[simp] theorem quicksortComparisonsWith_nil (pivot : PivotStrategy) {α : Type*} [LinearOrder α] :
    quicksortComparisonsWith pivot ([] : List α) = 0 := quicksortComparisonsWith.eq_1 pivot

@[simp] theorem quicksortComparisons_nil {α : Type*} [LinearOrder α] :
    quicksortComparisons ([] : List α) = 0 := quicksortComparisonsWith_nil rightmostPivot

/-- One recursive unfolding step of `quicksortWith` on a cons list. -/
theorem quicksortWith_cons (pivot : PivotStrategy) {α : Type*} [LinearOrder α]
    (a : α) (l : List α) :
    let xs := a :: l
    let i : Fin xs.length := (pivot l.length).cast (by simp [xs])
    let p := xs[i]
    let rest := xs.eraseIdx i
    let left := rest.filter fun x ↦ decide (x ≤ p)
    let right := rest.filter fun x ↦ decide (¬ x ≤ p)
    quicksortWith pivot xs = quicksortWith pivot left ++ p :: quicksortWith pivot right :=
  quicksortWith.eq_2 pivot a l

/-- One recursive unfolding step of `quicksortWith` on a list of length `m + 1`. -/
theorem quicksortWith_eq_of_length_eq_succ (pivot : PivotStrategy) {α : Type*} [LinearOrder α]
    {l : List α} {m : ℕ} (hm : l.length = m + 1) :
    let i : Fin l.length := (pivot m).cast hm.symm
    let p := l[i]
    let rest := l.eraseIdx i
    let left := rest.filter fun x ↦ decide (x ≤ p)
    let right := rest.filter fun x ↦ decide (¬ x ≤ p)
    quicksortWith pivot l = quicksortWith pivot left ++ p :: quicksortWith pivot right := by
  cases l with
  | nil => simp at hm
  | cons a t => have hmt : t.length = m := by simpa using hm
                subst hmt; exact quicksortWith_cons pivot a t

/-- One recursive unfolding step of `quicksortComparisonsWith` on a cons list. -/
theorem quicksortComparisonsWith_cons (pivot : PivotStrategy) {α : Type*} [LinearOrder α]
    (a : α) (l : List α) :
    let xs := a :: l
    let i : Fin xs.length := (pivot l.length).cast (by simp [xs])
    let p := xs[i]
    let rest := xs.eraseIdx i
    let left := rest.filter fun x ↦ decide (x ≤ p)
    let right := rest.filter fun x ↦ decide (¬ x ≤ p)
    quicksortComparisonsWith pivot xs =
      l.length + quicksortComparisonsWith pivot left + quicksortComparisonsWith pivot right :=
  quicksortComparisonsWith.eq_2 pivot a l

/-- One recursive unfolding step of `quicksortComparisonsWith` on a list of length `m + 1`. -/
theorem quicksortComparisonsWith_eq_of_length_eq_succ (pivot : PivotStrategy)
    {α : Type*} [LinearOrder α] {l : List α} {m : ℕ} (hm : l.length = m + 1) :
    let i : Fin l.length := (pivot m).cast hm.symm
    let p := l[i]
    let rest := l.eraseIdx i
    let left := rest.filter fun x ↦ decide (x ≤ p)
    let right := rest.filter fun x ↦ decide (¬ x ≤ p)
    quicksortComparisonsWith pivot l =
      m + quicksortComparisonsWith pivot left + quicksortComparisonsWith pivot right := by
  cases l with
  | nil => simp at hm
  | cons a t => have hmt : t.length = m := by simpa using hm
                subst hmt; exact quicksortComparisonsWith_cons pivot a t

@[simp] theorem quicksortWith_singleton (pivot : PivotStrategy) {α : Type*} [LinearOrder α]
    (x : α) : quicksortWith pivot [x] = [x] := by
  rw [quicksortWith_cons]; simp [Fin.eq_zero]

@[simp] theorem quicksort_singleton {α : Type*} [LinearOrder α] (x : α) :
    quicksort [x] = [x] := quicksortWith_singleton rightmostPivot x

@[simp] theorem quicksortComparisonsWith_singleton (pivot : PivotStrategy)
    {α : Type*} [LinearOrder α] (x : α) : quicksortComparisonsWith pivot [x] = 0 := by
  rw [quicksortComparisonsWith_cons]; simp [Fin.eq_zero]

@[simp] theorem quicksortComparisons_singleton {α : Type*} [LinearOrder α] (x : α) :
    quicksortComparisons [x] = 0 := quicksortComparisonsWith_singleton rightmostPivot x

private lemma perm_filter_append_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    l.Perm (l.filter p ++ l.filter (fun x ↦ !p x)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a with
    | false =>
      simp only [List.filter_cons, hpa, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact (ih.cons a).trans List.perm_middle.symm
    | true =>
      simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih.cons a

private lemma length_filter_add_length_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length := by
  simpa [List.length_append] using (perm_filter_append_filter_not l p).length_eq.symm

private lemma partitionLeft_length_le {α : Type*} [LinearOrder α]
    (pivot : PivotStrategy) (a : α) (t : List α) :
    let xs := a :: t
    let i : Fin xs.length := (pivot t.length).cast (by simp [xs])
    ((xs.eraseIdx i).filter fun x ↦ decide (x ≤ xs[i])).length ≤ t.length := by
  dsimp only
  set i : Fin (a :: t).length := (pivot t.length).cast (by simp)
  exact (List.length_filter_le _ _).trans_eq
    (by rw [List.length_eraseIdx_of_lt i.isLt]; simp)

private lemma partitionRight_length_le {α : Type*} [LinearOrder α]
    (pivot : PivotStrategy) (a : α) (t : List α) :
    let xs := a :: t
    let i : Fin xs.length := (pivot t.length).cast (by simp [xs])
    ((xs.eraseIdx i).filter fun x ↦ decide (¬ x ≤ xs[i])).length ≤ t.length := by
  dsimp only
  set i : Fin (a :: t).length := (pivot t.length).cast (by simp)
  exact (List.length_filter_le _ _).trans_eq
    (by rw [List.length_eraseIdx_of_lt i.isLt]; simp)

/-- `quicksortWith` produces a permutation of the input list. -/
theorem quicksortWith_perm (pivot : PivotStrategy) {α : Type*} [LinearOrder α] (l : List α) :
    (quicksortWith pivot l).Perm l := by
  suffices h : ∀ n (xs : List α), xs.length = n → (quicksortWith pivot xs).Perm xs from
    h l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen
    cases xs with
    | nil => simp
    | cons a t =>
      rw [quicksortWith_cons]
      set i : Fin (a :: t).length := (pivot t.length).cast (by simp)
      set p := (a :: t)[i]
      set rest := (a :: t).eraseIdx i
      set left := rest.filter fun x ↦ decide (x ≤ p)
      set right := rest.filter fun x ↦ decide (¬ x ≤ p)
      have hleft_lt : left.length < n :=
        Nat.lt_of_le_of_lt (partitionLeft_length_le pivot a t) (by rw [← hlen]; simp)
      have hright_lt : right.length < n :=
        Nat.lt_of_le_of_lt (partitionRight_length_le pivot a t) (by rw [← hlen]; simp)
      have hL := ih left.length hleft_lt left rfl
      have hR := ih right.length hright_lt right rfl
      have hnot : (fun x ↦ !decide (x ≤ p)) = (fun x ↦ decide (¬ x ≤ p)) :=
        funext fun x ↦ decide_not.symm
      have hpart : rest.Perm (left ++ right) := by
        simpa [left, right, hnot] using perm_filter_append_filter_not rest (fun x ↦ decide (x ≤ p))
      exact ((hL.append (hR.cons p)).trans List.perm_middle).trans
        ((hpart.symm.cons p).trans (List.getElem_cons_eraseIdx_perm i.isLt))

/-- `quicksort` produces a permutation of the input list. -/
theorem quicksort_perm {α : Type*} [LinearOrder α] (l : List α) :
    (quicksort l).Perm l := quicksortWith_perm rightmostPivot l

/-- `quicksortWith` produces a sorted list (`Pairwise (· ≤ ·)`). -/
theorem quicksortWith_pairwise_le (pivot : PivotStrategy) {α : Type*} [LinearOrder α]
    (l : List α) : (quicksortWith pivot l).Pairwise (· ≤ ·) := by
  suffices h : ∀ n (xs : List α), xs.length = n → (quicksortWith pivot xs).Pairwise (· ≤ ·) from
    h l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen
    cases xs with
    | nil => simp
    | cons a t =>
      rw [quicksortWith_cons]
      set i : Fin (a :: t).length := (pivot t.length).cast (by simp)
      set p := (a :: t)[i]
      set rest := (a :: t).eraseIdx i
      set left := rest.filter fun x ↦ decide (x ≤ p)
      set right := rest.filter fun x ↦ decide (¬ x ≤ p)
      have hleft_lt : left.length < n :=
        Nat.lt_of_le_of_lt (partitionLeft_length_le pivot a t) (by rw [← hlen]; simp)
      have hright_lt : right.length < n :=
        Nat.lt_of_le_of_lt (partitionRight_length_le pivot a t) (by rw [← hlen]; simp)
      have hL_pw := ih left.length hleft_lt left rfl
      have hR_pw := ih right.length hright_lt right rfl
      have hL_mem : ∀ x ∈ quicksortWith pivot left, x ≤ p := fun x hx ↦ by
        have hxl := (quicksortWith_perm pivot left).mem_iff.mp hx
        simpa [left] using (List.mem_filter.mp hxl).2
      have hR_mem : ∀ y ∈ quicksortWith pivot right, p ≤ y := fun y hy ↦ by
        have hyr := (quicksortWith_perm pivot right).mem_iff.mp hy
        have hnot : ¬ y ≤ p := by simpa [right] using (List.mem_filter.mp hyr).2
        exact le_of_lt (lt_of_not_ge hnot)
      rw [List.pairwise_append]
      refine ⟨hL_pw, List.pairwise_cons.mpr ⟨hR_mem, hR_pw⟩, fun x hx y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyR
      · exact hL_mem x hx
      · exact (hL_mem x hx).trans (hR_mem y hyR)

/-- `quicksort` produces a sorted list (`Pairwise (· ≤ ·)`). -/
theorem quicksort_pairwise_le {α : Type*} [LinearOrder α] (l : List α) :
    (quicksort l).Pairwise (· ≤ ·) := quicksortWith_pairwise_le rightmostPivot l

/-- Strictly monotone maps preserve the pivot comparison count of `quicksortComparisonsWith`. -/
theorem quicksortComparisonsWith_map_of_strictMono (pivot : PivotStrategy)
    {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β} (hf : StrictMono f)
    (l : List α) :
    quicksortComparisonsWith pivot (l.map f) = quicksortComparisonsWith pivot l := by
  suffices h : ∀ n (xs : List α), xs.length = n →
      quicksortComparisonsWith pivot (xs.map f) = quicksortComparisonsWith pivot xs from
    h l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen
    cases xs with
    | nil => simp
    | cons a t =>
      have hm : (List.map f (a :: t)).length = t.length + 1 := by simp
      rw [quicksortComparisonsWith_eq_of_length_eq_succ pivot hm,
        quicksortComparisonsWith_cons pivot a t]
      set i : Fin (a :: t).length := (pivot t.length).cast (by simp)
      set i' : Fin (List.map f (a :: t)).length := (pivot t.length).cast hm.symm
      have hi_val : (i' : ℕ) = (i : ℕ) := rfl
      have hp_eq : (List.map f (a :: t))[i'] = f (a :: t)[i] := by
        change (List.map f (a :: t))[(i' : ℕ)] = f ((a :: t)[(i : ℕ)])
        rw [List.getElem_map]; simp [hi_val]
      have hrest_eq : (List.map f (a :: t)).eraseIdx i' = ((a :: t).eraseIdx i).map f := by
        rw [hi_val, List.eraseIdx_map]
      have hleft_eq :
          ((List.map f (a :: t)).eraseIdx i').filter
              (fun y ↦ decide (y ≤ (List.map f (a :: t))[i'])) =
            (((a :: t).eraseIdx i).filter fun x ↦ decide (x ≤ (a :: t)[i])).map f := by
        rw [hrest_eq, hp_eq, List.filter_map]; congr 1
        refine List.filter_congr fun x _ ↦ by simp [hf.le_iff_le]
      have hright_eq :
          ((List.map f (a :: t)).eraseIdx i').filter
              (fun y ↦ decide (¬ y ≤ (List.map f (a :: t))[i'])) =
            (((a :: t).eraseIdx i).filter fun x ↦ decide (¬ x ≤ (a :: t)[i])).map f := by
        rw [hrest_eq, hp_eq, List.filter_map]; congr 1
        refine List.filter_congr fun x _ ↦ by simp [hf.lt_iff_lt]
      set left := ((a :: t).eraseIdx i).filter fun x ↦ decide (x ≤ (a :: t)[i])
      set right := ((a :: t).eraseIdx i).filter fun x ↦ decide (¬ x ≤ (a :: t)[i])
      have hleft_lt : left.length < n :=
        Nat.lt_of_le_of_lt (partitionLeft_length_le pivot a t) (by rw [← hlen]; simp)
      have hright_lt : right.length < n :=
        Nat.lt_of_le_of_lt (partitionRight_length_le pivot a t) (by rw [← hlen]; simp)
      rw [hleft_eq, hright_eq, ih left.length hleft_lt left rfl,
        ih right.length hright_lt right rfl]

/-! ### Figure 1 Execution Trace -/

/-- Eight-element sample permutation `[2, 5, 3, 1, 8, 7, 6, 4]` used to trace `quicksort`. -/
def fig1Input : List ℕ := [2, 5, 3, 1, 8, 7, 6, 4]

/-- Definition lemma for `fig1Input`. -/
theorem fig1Input_def : fig1Input = [2, 5, 3, 1, 8, 7, 6, 4] := by rfl

/-- First-pass pivot selection on `fig1Input`: rightmost index `7` selects pivot `4`. -/
theorem fig1_pass1_pivot : fig1Input[(rightmostPivot 7 : ℕ)]'(by decide) = 4 := by decide

/-- First-pass left partition of `fig1Input` around pivot `4` is `[2, 3, 1]`. -/
theorem fig1_pass1_left :
    (fig1Input.eraseIdx (rightmostPivot 7)).filter (fun x ↦ decide (x ≤ 4)) = [2, 3, 1] := by
  decide

/-- First-pass right partition of `fig1Input` around pivot `4` is `[5, 8, 7, 6]`. -/
theorem fig1_pass1_right :
    (fig1Input.eraseIdx (rightmostPivot 7)).filter (fun x ↦ decide (¬ x ≤ 4)) = [5, 8, 7, 6] := by
  decide

/-- First-pass recursive decomposition of `quicksort fig1Input`. -/
theorem fig1_pass1_quicksort :
    quicksort fig1Input = quicksort [2, 3, 1] ++ 4 :: quicksort [5, 8, 7, 6] := by
  rw [quicksort_def, fig1Input_def, quicksortWith_cons]; rfl

/-- Second-pass recursive output on the left partition `[2, 3, 1]`. -/
theorem fig1_pass2_left_quicksort : quicksort ([2, 3, 1] : List ℕ) = [1, 2, 3] := by
  have h23 : quicksortWith rightmostPivot ([2, 3] : List ℕ) = [2, 3] := by
    rw [quicksortWith_cons]
    change quicksortWith rightmostPivot [2] ++ 3 :: quicksortWith rightmostPivot [] = [2, 3]
    rw [quicksortWith_singleton, quicksortWith_nil]; rfl
  rw [quicksort_def, quicksortWith_cons]
  change quicksortWith rightmostPivot [] ++
      1 :: quicksortWith rightmostPivot [2, 3] = [1, 2, 3]
  rw [quicksortWith_nil, h23]; rfl

/-- Second-pass pivot selection on `[5, 8, 7, 6]`: rightmost index `3` selects pivot `6`. -/
theorem fig1_pass2_right_pivot :
    ([5, 8, 7, 6] : List ℕ)[(rightmostPivot 3 : ℕ)]'(by decide) = 6 := by decide

/-- Second-pass left partition of `[5, 8, 7, 6]` around pivot `6` is `[5]`. -/
theorem fig1_pass2_right_left :
    (([5, 8, 7, 6] : List ℕ).eraseIdx (rightmostPivot 3)).filter
      (fun x ↦ decide (x ≤ 6)) = [5] := by decide

/-- Second-pass right partition of `[5, 8, 7, 6]` around pivot `6` is `[8, 7]`. -/
theorem fig1_pass2_right_right :
    (([5, 8, 7, 6] : List ℕ).eraseIdx (rightmostPivot 3)).filter
      (fun x ↦ decide (¬ x ≤ 6)) = [8, 7] := by decide

/-- Second-pass recursive decomposition on `[5, 8, 7, 6]`. -/
theorem fig1_pass2_right_quicksort :
    quicksort ([5, 8, 7, 6] : List ℕ) = quicksort [5] ++ 6 :: quicksort [8, 7] := by
  rw [quicksort_def, quicksortWith_cons]; rfl

/-- Complete sorted output of `quicksort` on `fig1Input`. -/
theorem fig1_quicksort_eq : quicksort fig1Input = [1, 2, 3, 4, 5, 6, 7, 8] := by
  have h87 : quicksort ([8, 7] : List ℕ) = [7, 8] := by
    rw [quicksort_def, quicksortWith_cons]
    change quicksortWith rightmostPivot [] ++ 7 :: quicksortWith rightmostPivot [8] = [7, 8]
    rw [quicksortWith_nil, quicksortWith_singleton]; rfl
  rw [fig1_pass1_quicksort, fig1_pass2_left_quicksort, fig1_pass2_right_quicksort,
    quicksort_singleton, h87]
  rfl

/-- Exact total number of pivot comparisons made by `quicksort` on `fig1Input`. -/
theorem fig1_comparisons : quicksortComparisons fig1Input = 14 := by
  have h87 : quicksortComparisonsWith rightmostPivot ([8, 7] : List ℕ) = 1 := by
    rw [quicksortComparisonsWith_cons]
    change 1 + quicksortComparisonsWith rightmostPivot [] +
        quicksortComparisonsWith rightmostPivot [8] = 1
    rw [quicksortComparisonsWith_nil, quicksortComparisonsWith_singleton]
  have h5876 : quicksortComparisonsWith rightmostPivot ([5, 8, 7, 6] : List ℕ) = 4 := by
    rw [quicksortComparisonsWith_cons]
    change 3 + quicksortComparisonsWith rightmostPivot [5] +
        quicksortComparisonsWith rightmostPivot [8, 7] = 4
    rw [quicksortComparisonsWith_singleton, h87]
  have h23 : quicksortComparisonsWith rightmostPivot ([2, 3] : List ℕ) = 1 := by
    rw [quicksortComparisonsWith_cons]
    change 1 + quicksortComparisonsWith rightmostPivot [2] +
        quicksortComparisonsWith rightmostPivot [] = 1
    rw [quicksortComparisonsWith_singleton, quicksortComparisonsWith_nil]
  have h231 : quicksortComparisonsWith rightmostPivot ([2, 3, 1] : List ℕ) = 3 := by
    rw [quicksortComparisonsWith_cons]
    change 2 + quicksortComparisonsWith rightmostPivot [] +
        quicksortComparisonsWith rightmostPivot [2, 3] = 3
    rw [quicksortComparisonsWith_nil, h23]
  rw [quicksortComparisons_def, fig1Input_def, quicksortComparisonsWith_cons]
  change 7 + quicksortComparisonsWith rightmostPivot [2, 3, 1] +
      quicksortComparisonsWith rightmostPivot [5, 8, 7, 6] = 14
  rw [h231, h5876]

/-! ### Worst-Case Pivot Comparisons and $O(n^2)$ Bounds -/

/-- The worst-case comparison sum $\sum_{i=1}^n (n - i) = n(n - 1)/2$. -/
theorem sum_Icc_sub_eq_mul_div (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (n - i) = n * (n - 1) / 2 := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_reflect (fun j ↦ j) 1 (le_refl (n + 1))]
  simp [Nat.Ico_zero_eq_range, Finset.sum_range_id]

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · refine ⟨(2 * k + 1) * k, ?_⟩; rw [Nat.add_sub_cancel]; ring

private lemma mul_pred_add_mul_pred_le (a b : ℕ) :
    a * (a - 1) + b * (b - 1) ≤ (a + b) * (a + b - 1) := by
  cases a with
  | zero => simp
  | succ a' =>
    cases b with
    | zero => simp
    | succ b' =>
      rw [show a' + 1 + (b' + 1) - 1 = a' + b' + 1 by omega,
        Nat.add_sub_cancel, Nat.add_sub_cancel]
      nlinarith

/-- Universal worst-case upper bound: at most $n(n-1)/2$ comparisons for any pivot strategy. -/
theorem quicksortComparisonsWith_le_worstCase (pivot : PivotStrategy)
    {α : Type*} [LinearOrder α] (l : List α) :
    quicksortComparisonsWith pivot l ≤ l.length * (l.length - 1) / 2 := by
  suffices h : ∀ n (xs : List α), xs.length = n →
      quicksortComparisonsWith pivot xs ≤ n * (n - 1) / 2 from h l.length l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen
    cases xs with
    | nil => rw [← hlen]; simp
    | cons a t =>
      have hn : n = t.length + 1 := by simpa using hlen.symm
      rw [quicksortComparisonsWith_cons pivot a t]
      set i : Fin (a :: t).length := (pivot t.length).cast (by simp)
      set rest := (a :: t).eraseIdx i
      set left := rest.filter fun x ↦ decide (x ≤ (a :: t)[i])
      set right := rest.filter fun x ↦ decide (¬ x ≤ (a :: t)[i])
      have hrest_len : rest.length = t.length := by
        rw [show rest = (a :: t).eraseIdx i from rfl, List.length_eraseIdx_of_lt i.isLt]; simp
      have hnot : (fun x ↦ !decide (x ≤ (a :: t)[i])) = (fun x ↦ decide (¬ x ≤ (a :: t)[i])) :=
        funext fun x ↦ decide_not.symm
      have hsum_len : left.length + right.length = t.length := by
        have hbase := length_filter_add_length_filter_not rest (fun x ↦ decide (x ≤ (a :: t)[i]))
        rw [hnot] at hbase
        rw [hbase, hrest_len]
      have hL := ih left.length (by rw [hn]; omega) left rfl
      have hR := ih right.length (by rw [hn]; omega) right rfl
      have h2L : 2 * quicksortComparisonsWith pivot left ≤ left.length * (left.length - 1) := by
        have h := Nat.mul_le_mul_left 2 hL
        rwa [Nat.mul_div_cancel' (two_dvd_mul_pred left.length)] at h
      have h2R : 2 * quicksortComparisonsWith pivot right ≤ right.length * (right.length - 1) := by
        have h := Nat.mul_le_mul_left 2 hR
        rwa [Nat.mul_div_cancel' (two_dvd_mul_pred right.length)] at h
      have h2sum :
          2 * (t.length + quicksortComparisonsWith pivot left +
              quicksortComparisonsWith pivot right) ≤ (t.length + 1) * t.length := by
        have hmul := mul_pred_add_mul_pred_le left.length right.length
        rw [hsum_len] at hmul
        calc 2 * (t.length + quicksortComparisonsWith pivot left +
              quicksortComparisonsWith pivot right)
              = 2 * t.length + 2 * quicksortComparisonsWith pivot left +
                2 * quicksortComparisonsWith pivot right := by ring
          _ ≤ 2 * t.length + left.length * (left.length - 1) +
                right.length * (right.length - 1) := by omega
          _ ≤ 2 * t.length + t.length * (t.length - 1) := by omega
          _ = (t.length + 1) * t.length := by
            cases t with
            | nil => simp
            | cons b t' => simp only [List.length_cons, Nat.add_sub_cancel]; ring
      rw [hn]
      refine Nat.le_of_mul_le_mul_left ?_ Nat.zero_lt_two
      rw [Nat.add_sub_cancel, show (t.length + 1) * t.length = (t.length + 1) * (t.length + 1 - 1)
        from rfl, Nat.mul_div_cancel' (two_dvd_mul_pred (t.length + 1))]
      exact h2sum

private lemma eraseIdx_finRange_last (m : ℕ) :
    (List.finRange (m + 1)).eraseIdx m = (List.finRange m).map Fin.castSucc := by
  refine List.ext_getElem ?_ ?_
  · rw [List.length_eraseIdx_of_lt (by simp), List.length_map, List.length_finRange,
      List.length_finRange, Nat.add_sub_cancel]
  · intro j hj1 hj2
    rw [List.getElem_eraseIdx_of_lt hj1 (by simpa using hj2), List.getElem_map]; simp

private lemma eraseIdx_finRange_zero (m : ℕ) :
    (List.finRange (m + 1)).eraseIdx 0 = (List.finRange m).map Fin.succ := by
  refine List.ext_getElem ?_ ?_
  · rw [List.length_eraseIdx_of_lt (by simp), List.length_map, List.length_finRange,
      List.length_finRange, Nat.add_sub_cancel]
  · intro j hj1 hj2
    rw [List.getElem_eraseIdx_of_ge hj1 (Nat.zero_le j), List.getElem_map]; simp

private lemma add_mul_pred_div_two (m : ℕ) :
    m + m * (m - 1) / 2 = (m + 1) * m / 2 := by
  refine Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two ?_
  rw [Nat.mul_add, Nat.mul_div_cancel' (two_dvd_mul_pred m),
    show (m + 1) * m = (m + 1) * (m + 1 - 1) from rfl,
    Nat.mul_div_cancel' (two_dvd_mul_pred (m + 1))]
  cases m with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel]; ring

/-- Rightmost-pivot Quicksort attains the worst-case bound $n(n-1)/2$ on `List.finRange n`. -/
theorem quicksortComparisons_finRange (n : ℕ) :
    quicksortComparisons (List.finRange n) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [quicksortComparisons_def]
    have hm : (List.finRange (m + 1)).length = m + 1 := List.length_finRange
    rw [quicksortComparisonsWith_eq_of_length_eq_succ rightmostPivot hm]
    have hp : (List.finRange (m + 1))[(rightmostPivot m).cast hm.symm] = Fin.last m := by
      simp [rightmostPivot]; rfl
    have hrest : (List.finRange (m + 1)).eraseIdx (rightmostPivot m) =
        (List.finRange m).map Fin.castSucc := by simpa using eraseIdx_finRange_last m
    have hleft : ((List.finRange (m + 1)).eraseIdx (rightmostPivot m)).filter
        (fun x ↦ decide (x ≤ Fin.last m)) = (List.finRange m).map Fin.castSucc := by
      rw [hrest, List.filter_eq_self.mpr]; intro x _; simp [Fin.le_last]
    have hright : ((List.finRange (m + 1)).eraseIdx (rightmostPivot m)).filter
        (fun x ↦ decide (¬ x ≤ Fin.last m)) = [] := by
      rw [hrest, List.filter_eq_nil_iff]; intro x _; simp [Fin.le_last]
    have hp_val :
        ((List.finRange (m + 1)).eraseIdx ((rightmostPivot m).cast hm.symm : ℕ)) =
          (List.finRange (m + 1)).eraseIdx (rightmostPivot m) := rfl
    simp only [hp]
    rw [hp_val, hleft, hright,
      quicksortComparisonsWith_map_of_strictMono rightmostPivot Fin.strictMono_castSucc,
      quicksortComparisonsWith_nil, ← quicksortComparisons_def, ih]
    simpa [Nat.add_sub_cancel, add_zero] using add_mul_pred_div_two m

/-- First-element-pivot Quicksort attains the worst-case bound $n(n-1)/2$ on `List.finRange n`. -/
theorem quicksortComparisonsWith_firstPivot_finRange (n : ℕ) :
    quicksortComparisonsWith firstPivot (List.finRange n) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm : (List.finRange (m + 1)).length = m + 1 := List.length_finRange
    rw [quicksortComparisonsWith_eq_of_length_eq_succ firstPivot hm]
    have hp : (List.finRange (m + 1))[(firstPivot m).cast hm.symm] = 0 := by simp [firstPivot]
    have hrest : (List.finRange (m + 1)).eraseIdx (firstPivot m) =
        (List.finRange m).map Fin.succ := by simpa using eraseIdx_finRange_zero m
    have hleft : ((List.finRange (m + 1)).eraseIdx (firstPivot m)).filter
        (fun x ↦ decide (x ≤ (0 : Fin (m + 1)))) = [] := by
      rw [hrest, List.filter_eq_nil_iff]
      intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; simp [Fin.succ_ne_zero]
    have hright : ((List.finRange (m + 1)).eraseIdx (firstPivot m)).filter
        (fun x ↦ decide (¬ x ≤ (0 : Fin (m + 1)))) = (List.finRange m).map Fin.succ := by
      rw [hrest, List.filter_eq_self.mpr]
      intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; simp
    have hp_val :
        ((List.finRange (m + 1)).eraseIdx ((firstPivot m).cast hm.symm : ℕ)) =
          (List.finRange (m + 1)).eraseIdx (firstPivot m) := rfl
    simp only [hp]
    rw [hp_val, hleft, hright,
      quicksortComparisonsWith_map_of_strictMono firstPivot Fin.strictMono_succ,
      quicksortComparisonsWith_nil, ih]
    simpa [Nat.add_sub_cancel, add_zero] using add_mul_pred_div_two m

/-- Explicit quadratic upper bound: there exist `k : ℕ` and `C > 0` such that
`n(n - 1)/2 ≤ C · n^2` for all `n ≥ k`. -/
theorem quicksortWorstCase_bigO_footnote :
    ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, k ≤ n → ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ C * ((n ^ 2 : ℕ) : ℝ) := by
  refine ⟨0, 1 / 2, by norm_num, fun n _ ↦ ?_⟩
  have h2 : 2 * (n * (n - 1) / 2) ≤ n ^ 2 := by
    rw [Nat.mul_div_cancel' (two_dvd_mul_pred n), sq]
    exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have h2R : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

/-- Mathlib `IsBigO` formulation of the worst-case $O(n^2)$ bound. -/
theorem quicksortWorstCase_isBigO_sq :
    (fun n : ℕ ↦ ((n * (n - 1) / 2 : ℕ) : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  obtain ⟨k, C, _, hC⟩ := quicksortWorstCase_bigO_footnote
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩)
  have hnonneg : 0 ≤ ((n * (n - 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; rfl
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (sq_nonneg _), ← hsq]; exact hC n hn

end Papers.arxiv_2306_13065

