module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew T. Walter, Ankit Kumar, Panagiotis
   Manolios, "Calculational Proofs in ACL2s", arXiv:2307.12224v1,
   https://arxiv.org/abs/2307.12224v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Batteries.Data.List.Perm
public import Mathlib.Data.List.Sort

import Mathlib.Order.Basic

/-!
# Sorting Example (`qsort = isort`)

This module formalizes the sorting homework example from Section 2.1 of
Walter, Kumar, and Manolios, *Calculational Proofs in ACL2s* (`arXiv:2307.12224`,
`main.tex:341-560`, Listings `lst:isortqsortconjecture`, `lst:isortqsortdefs`,
and `lst:isortqsortproof`).

We reuse Mathlib's canonical `List.orderedInsert (· ≤ ·)`, `List.insertionSort (· ≤ ·)`,
and `List.Pairwise (· ≤ ·)` for ACL2s's `insert`, `isort`, and `orderedp`, define `less`,
`notless`, and `qsort` over any `LinearOrder α`, and prove every discovered lemma together
with the exact 6-step calculational induction step and the main theorem `qsort = isort`
under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2307.12224».less`: elements strictly smaller than a pivot (`definec less`).
* `Papers.«arxiv-2307.12224».notless`: elements greater than or equal to a pivot
  (`definec notless`).
* `Papers.«arxiv-2307.12224».qsort`: quicksort on lists (`definec qsort`).

## Main results

* `Papers.«arxiv-2307.12224».isort_ordered`: `isort-ordered` (`main.tex:405-406`).
* `Papers.«arxiv-2307.12224».isort_less`: `isort-less` (`main.tex:408-410`).
* `Papers.«arxiv-2307.12224».isort_notless`: `isort-notless` (`main.tex:412-414`).
* `Papers.«arxiv-2307.12224».app_less_notless`: `app-less-not-less` (`main.tex:416-420`).
* `Papers.«arxiv-2307.12224».qsort_eq_isort_step`: induction step (`lst:isortqsortproof`).
* `Papers.«arxiv-2307.12224».qsort_eq_isort`: `qsort=isort` (`lst:isortqsortconjecture`).
-/

public section

namespace Papers.arxiv_2307_12224

section Sorting

variable {α : Type*} [LinearOrder α]

/-- Sublist of elements of `l` strictly less than `a`, corresponding to `definec less`
in Listing `lst:isortqsortdefs` (`main.tex:373-378`). -/
def less (a : α) : List α → List α
  | [] => []
  | e :: es => if e < a then e :: less a es else less a es

@[simp]
theorem less_nil (a : α) : less a ([] : List α) = [] := by rfl

@[simp]
theorem less_cons (a e : α) (es : List α) :
    less a (e :: es) = if e < a then e :: less a es else less a es := by rfl

/-- `less a l` agrees with `List.filter` on `(· < a)`. -/
theorem less_eq_filter (a : α) (l : List α) :
    less a l = l.filter (fun e ↦ decide (e < a)) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    simp only [less_cons, List.filter_cons, ih]
    by_cases h : e < a <;> simp [h]

/-- Filtering elements `< a` does not increase list length. -/
theorem less_length_le (a : α) (l : List α) : (less a l).length ≤ l.length := by
  rw [less_eq_filter]
  exact List.length_filter_le _ l

/-- Membership characterization for `less`. -/
theorem mem_less_iff {a x : α} {l : List α} : x ∈ less a l ↔ x ∈ l ∧ x < a := by
  rw [less_eq_filter, List.mem_filter, decide_eq_true_eq]

/-- If every element of `l` is `≥ a`, then `less a l` is empty. -/
theorem less_eq_nil_of_forall_le {a : α} {l : List α} (h : ∀ y ∈ l, a ≤ y) :
    less a l = [] := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have he : ¬(e < a) := not_lt.mpr (h e (List.mem_cons_self ..))
    simp only [less_cons, he, ↓reduceIte]
    exact ih (fun y hy ↦ h y (List.mem_cons_of_mem e hy))

/-- Sublist of elements of `l` greater than or equal to `a`, corresponding to
`definec notless` in Listing `lst:isortqsortdefs` (`main.tex:380-385`). -/
def notless (a : α) : List α → List α
  | [] => []
  | e :: es => if a ≤ e then e :: notless a es else notless a es

@[simp]
theorem notless_nil (a : α) : notless a ([] : List α) = [] := by rfl

@[simp]
theorem notless_cons (a e : α) (es : List α) :
    notless a (e :: es) = if a ≤ e then e :: notless a es else notless a es := by rfl

/-- `notless a l` agrees with `List.filter` on `(a ≤ ·)`. -/
theorem notless_eq_filter (a : α) (l : List α) :
    notless a l = l.filter (fun e ↦ decide (a ≤ e)) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    simp only [notless_cons, List.filter_cons, ih]
    by_cases h : a ≤ e <;> simp [h]

/-- Filtering elements `≥ a` does not increase list length. -/
theorem notless_length_le (a : α) (l : List α) : (notless a l).length ≤ l.length := by
  rw [notless_eq_filter]
  exact List.length_filter_le _ l

/-- Membership characterization for `notless`. -/
theorem mem_notless_iff {a x : α} {l : List α} : x ∈ notless a l ↔ x ∈ l ∧ a ≤ x := by
  rw [notless_eq_filter, List.mem_filter, decide_eq_true_eq]

/-- If every element of `l` is `≥ a`, then `notless a l = l`. -/
theorem notless_eq_self_of_forall_le {a : α} {l : List α} (h : ∀ y ∈ l, a ≤ y) :
    notless a l = l := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have he : a ≤ e := h e (List.mem_cons_self ..)
    simp only [notless_cons, he, ↓reduceIte, ih (fun y hy ↦ h y (List.mem_cons_of_mem e hy))]

/-- Quicksort on lists over a linear order, corresponding to `definec qsort` in
Listing `lst:isortqsortdefs` (`main.tex:387-392`). Termination is proved on
`List.length`. -/
def qsort : List α → List α
  | [] => []
  | e :: es => qsort (less e es) ++ [e] ++ qsort (notless e es)
termination_by l => l.length
decreasing_by
  · exact Nat.lt_succ_of_le (less_length_le e es)
  · exact Nat.lt_succ_of_le (notless_length_le e es)

@[simp]
theorem qsort_nil : qsort ([] : List α) = [] := by
  rw [qsort]

@[simp]
theorem qsort_cons (e : α) (es : List α) :
    qsort (e :: es) = qsort (less e es) ++ [e] ++ qsort (notless e es) := by
  rw [qsort]

/-- Discovered lemma `isort-ordered` (`main.tex:405-406`): insertion sort produces an
ordered list. -/
theorem isort_ordered (l : List α) : List.Pairwise (· ≤ ·) (l.insertionSort (· ≤ ·)) :=
  List.pairwise_insertionSort (· ≤ ·) l

/-- Commutation of `less` with `List.orderedInsert` on ordered lists. -/
private theorem less_orderedInsert {a b : α} {l : List α} (hl : List.Pairwise (· ≤ ·) l) :
    less a (l.orderedInsert (· ≤ ·) b) =
      if b < a then (less a l).orderedInsert (· ≤ ·) b else less a l := by
  induction l with
  | nil =>
    simp only [List.orderedInsert_nil, less_cons, less_nil]
  | cons e es ih =>
    rw [List.pairwise_cons] at hl
    rcases hl with ⟨he, hes⟩
    rw [List.orderedInsert_cons]
    by_cases hbe : b ≤ e
    · by_cases hba : b < a
      · by_cases hea : e < a
        · simp only [hbe, hba, hea, ↓reduceIte, less_cons, List.orderedInsert_cons]
        · have hae : a ≤ e := le_of_not_gt hea
          have hnil : less a es = [] :=
            less_eq_nil_of_forall_le (fun y hy ↦ le_trans hae (he y hy))
          simp only [hbe, hba, hea, ↓reduceIte, less_cons, hnil, List.orderedInsert_nil]
      · simp only [hbe, hba, ↓reduceIte, less_cons]
    · have heb : e < b := lt_of_not_ge hbe
      by_cases hea : e < a
      · by_cases hba : b < a
        · simp only [hbe, hea, hba, ↓reduceIte, less_cons, ih hes, List.orderedInsert_cons]
        · simp only [hbe, hea, hba, ↓reduceIte, less_cons, ih hes]
      · have hba : ¬(b < a) := not_lt.mpr (le_trans (le_of_not_gt hea) (le_of_lt heb))
        simp only [hbe, hea, hba, ↓reduceIte, less_cons, ih hes]

/-- Discovered lemma `isort-less` (`main.tex:408-410`): insertion sort commutes with
filtering elements strictly less than `a`. -/
theorem isort_less (a : α) (l : List α) :
    (less a l).insertionSort (· ≤ ·) = less a (l.insertionSort (· ≤ ·)) := by
  induction l with
  | nil => simp
  | cons e es ih =>
    rw [less_cons, List.insertionSort_cons, less_orderedInsert (isort_ordered es)]
    by_cases hea : e < a
    · simp only [hea, ↓reduceIte, List.insertionSort_cons, ih]
    · simp only [hea, ↓reduceIte, ih]

/-- Commutation of `notless` with `List.orderedInsert` on ordered lists. -/
private theorem notless_orderedInsert {a b : α} {l : List α} (hl : List.Pairwise (· ≤ ·) l) :
    notless a (l.orderedInsert (· ≤ ·) b) =
      if a ≤ b then (notless a l).orderedInsert (· ≤ ·) b else notless a l := by
  induction l with
  | nil =>
    simp only [List.orderedInsert_nil, notless_cons, notless_nil]
  | cons e es ih =>
    rw [List.pairwise_cons] at hl
    rcases hl with ⟨he, hes⟩
    rw [List.orderedInsert_cons]
    by_cases hbe : b ≤ e
    · by_cases hab : a ≤ b
      · have hae : a ≤ e := le_trans hab hbe
        simp only [hbe, hab, hae, ↓reduceIte, notless_cons, List.orderedInsert_cons]
      · simp only [hbe, hab, ↓reduceIte, notless_cons]
    · have heb : e < b := lt_of_not_ge hbe
      by_cases hae : a ≤ e
      · have hab : a ≤ b := le_trans hae (le_of_lt heb)
        simp only [hbe, hae, hab, ↓reduceIte, notless_cons, ih hes, List.orderedInsert_cons]
      · simp only [hbe, hae, ↓reduceIte, notless_cons, ih hes]

/-- Discovered lemma `isort-notless` (`main.tex:412-414`): insertion sort commutes with
filtering elements greater than or equal to `a`. -/
theorem isort_notless (a : α) (l : List α) :
    (notless a l).insertionSort (· ≤ ·) = notless a (l.insertionSort (· ≤ ·)) := by
  induction l with
  | nil => simp
  | cons e es ih =>
    rw [notless_cons, List.insertionSort_cons, notless_orderedInsert (isort_ordered es)]
    by_cases hae : a ≤ e
    · simp only [hae, ↓reduceIte, List.insertionSort_cons, ih]
    · simp only [hae, ↓reduceIte, ih]

/-- Discovered lemma `app-less-not-less` (`main.tex:416-420`): for any ordered list `l`,
appending `less a l` to `a :: notless a l` equals `orderedInsert (· ≤ ·) a l`. -/
theorem app_less_notless (a : α) (l : List α) (hl : List.Pairwise (· ≤ ·) l) :
    less a l ++ a :: notless a l = l.orderedInsert (· ≤ ·) a := by
  induction l with
  | nil => simp
  | cons e es ih =>
    rw [List.pairwise_cons] at hl
    rcases hl with ⟨he, hes⟩
    rw [List.orderedInsert_cons]
    by_cases hae : a ≤ e
    · have hlt : ¬(e < a) := not_lt.mpr hae
      have hless : less a es = [] :=
        less_eq_nil_of_forall_le (fun y hy ↦ le_trans hae (he y hy))
      have hnotless : notless a es = es :=
        notless_eq_self_of_forall_le (fun y hy ↦ le_trans hae (he y hy))
      simp only [hae, hlt, ↓reduceIte, less_cons, notless_cons, hless, hnotless, List.nil_append]
    · have hlt : e < a := lt_of_not_ge hae
      simp only [hae, hlt, ↓reduceIte, less_cons, notless_cons, List.cons_append, ih hes]

/-- Calculational induction step from Listing `lst:isortqsortproof` (`main.tex:425-492`):
under the two quicksort induction hypotheses for `less e es` and `notless e es`,
`qsort (e :: es) = (e :: es).insertionSort (· ≤ ·)`. -/
theorem qsort_eq_isort_step (e : α) (es : List α)
    (ih_less : qsort (less e es) = (less e es).insertionSort (· ≤ ·))
    (ih_notless : qsort (notless e es) = (notless e es).insertionSort (· ≤ ·)) :
    qsort (e :: es) = (e :: es).insertionSort (· ≤ ·) := by
  calc
    qsort (e :: es)
        = qsort (less e es) ++ [e] ++ qsort (notless e es) := qsort_cons e es
    _ = (less e es).insertionSort (· ≤ ·) ++ [e] ++
          (notless e es).insertionSort (· ≤ ·) := by
        rw [ih_less, ih_notless]
    _ = less e (es.insertionSort (· ≤ ·)) ++ [e] ++
          notless e (es.insertionSort (· ≤ ·)) := by
        rw [isort_less, isort_notless]
    _ = less e (es.insertionSort (· ≤ ·)) ++
          e :: notless e (es.insertionSort (· ≤ ·)) := by
        simp only [List.append_assoc, List.singleton_append]
    _ = (es.insertionSort (· ≤ ·)).orderedInsert (· ≤ ·) e :=
        app_less_notless e (es.insertionSort (· ≤ ·)) (isort_ordered es)
    _ = (e :: es).insertionSort (· ≤ ·) := (List.insertionSort_cons (· ≤ ·) e es).symm

/-- Main sorting property `qsort=isort` (`lst:isortqsortconjecture`, `main.tex:347-348`):
quicksort and insertion sort are functionally identical on all lists over any linear order. -/
theorem qsort_eq_isort (x : List α) : qsort x = x.insertionSort (· ≤ ·) := by
  fun_induction qsort x with
  | case1 => simp
  | case2 e es ih_less ih_notless =>
    rw [← qsort_cons]
    exact qsort_eq_isort_step e es ih_less ih_notless

/-- Corollary: `qsort` produces an ordered list. -/
theorem qsort_ordered (x : List α) : List.Pairwise (· ≤ ·) (qsort x) := by
  rw [qsort_eq_isort]
  exact isort_ordered x

/-- Corollary: `qsort` returns a permutation of its input list. -/
theorem qsort_perm (x : List α) : List.Perm (qsort x) x := by
  rw [qsort_eq_isort]
  exact List.perm_insertionSort (· ≤ ·) x

/-- Concrete non-trivial witness confirming `qsort` and `insertionSort` coincide on a
non-empty unsorted list with duplicates. -/
theorem qsort_eq_isort_witness :
    qsort ([3, 1, 4, 1, 5, 9, 2, 6] : List ℕ) = [1, 1, 2, 3, 4, 5, 6, 9] ∧
      qsort ([3, 1, 4, 1, 5, 9, 2, 6] : List ℕ) =
        ([3, 1, 4, 1, 5, 9, 2, 6] : List ℕ).insertionSort (· ≤ ·) := by
  refine ⟨?_, qsort_eq_isort _⟩
  rw [qsort_eq_isort]
  simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
    List.orderedInsert_nil]

end Sorting

end Papers.arxiv_2307_12224
