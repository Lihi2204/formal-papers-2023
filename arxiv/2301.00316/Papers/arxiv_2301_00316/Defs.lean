module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Skean, Richard Ehrenborg, Jerzy W.
   Jaromczyk, "Optimization Perspectives on Shellsort", arXiv:2301.00316,
   https://arxiv.org/abs/2301.00316. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.Query.Sort.Insertion.Defs
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.NumberTheory.SmoothNumbers

import Mathlib.Data.List.OfFn

/-!
# Core Definitions for "Optimization Perspectives on Shellsort"

This module defines the mathematical objects from Oscar Skean, Richard Ehrenborg, and
Jerzy W. Jaromczyk, *"Optimization Perspectives on Shellsort"* (`arXiv:2301.00316`):

* Shellsort gap sequences, `k`-inversions, `k`-sortedness, gapped insertion-sort passes,
  and full Shellsort execution on `Fin N → α` and in the `Cslib.FreeM (Cslib.Query.LEQuery α)`
  comparison-query model (`main.tex:84`, `main.tex:108`).
* Exact inversion, exchange, and comparison counters (`main.tex:108`).
* Baseline gap sequences from Table 1 (`table:masterlist`, `main.tex:111-140`): Ciura, Tokuda,
  Pratt-23, Pratt-25, Pratt-34, and the `2.25` geometric extension (`main.tex:181`).
* Parameterized template functions `Ours-A` (`eq:formatA`, `main.tex:166`) and `Ours-B`
  (`eq:formatB`, `main.tex:168`), their Table 2 instantiations (`table:params`, `main.tex:148-151`),
  and the discrete grid-search spaces from Section 4 (`main.tex:177`).
-/

public section

namespace Papers.arxiv_2301_00316

open Cslib Cslib.Query

/-! ## Gap sequences, `k`-inversions, and `k`-sortedness (`main.tex:84`) -/

/-- A valid Shellsort gap sequence `1 = k₁ < ⋯ < kₘ < N` for an array of length `N`
(`main.tex:84`). -/
@[expose] def IsValidGapSequence (N : ℕ) (gaps : List ℕ) : Prop :=
  gaps.head? = some 1 ∧ gaps.Pairwise (· < ·) ∧ ∀ k ∈ gaps, k < N

/-- Every element of a valid gap sequence is strictly positive. -/
theorem IsValidGapSequence.pos_of_mem {N : ℕ} {gaps : List ℕ}
    (h : IsValidGapSequence N gaps) {k : ℕ} (hk : k ∈ gaps) : 0 < k := by
  rcases gaps with _ | ⟨g, gs⟩
  · simp [IsValidGapSequence] at h
  · rcases h with ⟨hhead, hpair, _⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rcases List.mem_cons.mp hk with rfl | hmem
    · exact Nat.zero_lt_one
    · have hlt : 1 < k := (List.pairwise_cons.mp hpair).1 k hmem
      omega

/-- Every valid gap sequence contains the final pass gap `1`. -/
theorem IsValidGapSequence.one_mem {N : ℕ} {gaps : List ℕ}
    (h : IsValidGapSequence N gaps) : 1 ∈ gaps := by
  rcases gaps with _ | ⟨g, gs⟩
  · simp [IsValidGapSequence] at h
  · rcases h with ⟨hhead, _, _⟩
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact List.mem_cons_self

/-- A `k`-inversion in an array `A : Fin N → α` at position `i` is a pair `(i, i + k)` with
`i + k < N` and `A (i + k) < A i` (`main.tex:84`). -/
@[expose] def IsKInversion {N : ℕ} {α : Type*} [LT α] (A : Fin N → α) (k i : ℕ) : Prop :=
  ∃ h : i + k < N, A ⟨i + k, h⟩ < A ⟨i, by omega⟩

/-- An array `A : Fin N → α` is `k`-sorted with respect to a binary relation `r` if
`r (A i) (A (i + k))` holds for every index `i` with `i + k < N`. -/
@[expose] def IsKSortedRel {N : ℕ} {α : Type*} (r : α → α → Prop) (k : ℕ) (A : Fin N → α) : Prop :=
  ∀ (i : ℕ) (h : i + k < N), r (A ⟨i, by omega⟩) (A ⟨i + k, h⟩)

/-- An array `A : Fin N → α` is `k`-sorted if it has no `k`-inversions, i.e.
`A i ≤ A (i + k)` whenever `i + k < N` (`main.tex:84`). -/
@[expose] def IsKSorted {N : ℕ} {α : Type*} [LE α] (k : ℕ) (A : Fin N → α) : Prop :=
  IsKSortedRel (· ≤ ·) k A

/-- Characterization of `IsKSorted` in terms of `IsKInversion` (`main.tex:84`). -/
theorem isKSorted_iff_not_isKInversion {N : ℕ} {α : Type*} [LinearOrder α]
    {k : ℕ} {A : Fin N → α} :
    IsKSorted k A ↔ ∀ i, ¬ IsKInversion A k i := by
  constructor
  · intro h i ⟨hi, hlt⟩
    exact not_lt_of_ge (h i hi) hlt
  · intro h i hi
    by_contra hnot
    exact h i ⟨hi, lt_of_not_ge hnot⟩

/-- An array is `1`-sorted with respect to a transitive relation `r` iff every strictly
increasing pair of indices is related by `r`. -/
theorem isKSortedRel_one_iff_forall_lt {N : ℕ} {α : Type*} {r : α → α → Prop}
    [IsTrans α r] {A : Fin N → α} :
    IsKSortedRel r 1 A ↔ ∀ i j : Fin N, i < j → r (A i) (A j) := by
  constructor
  · intro h i j hij
    obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = i.val + (d + 1) :=
      ⟨j.val - i.val - 1, by omega⟩
    induction d generalizing j with
    | zero =>
      have hji : j = ⟨i.val + 1, by omega⟩ := Fin.ext (by omega)
      rw [hji]
      exact h i.val (by omega)
    | succ d ih =>
      have hmidLt : i.val + (d + 1) < N := by omega
      let mid : Fin N := ⟨i.val + (d + 1), hmidLt⟩
      have h1 : r (A i) (A mid) := ih mid (by change i.val < i.val + (d + 1); omega) rfl
      have h2 : r (A mid) (A j) := by
        have hjm : j = ⟨mid.val + 1, by change i.val + (d + 1) + 1 < N; omega⟩ :=
          Fin.ext (by change j.val = i.val + (d + 1) + 1; omega)
        rw [hjm]
        exact h mid.val (by change i.val + (d + 1) + 1 < N; omega)
      exact IsTrans.trans _ _ _ h1 h2
  · intro h i hi
    exact h ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp)

/-- An array is `1`-sorted iff it is monotone (`main.tex:84`). -/
theorem isKSorted_one_iff_monotone {N : ℕ} {α : Type*} [Preorder α] {A : Fin N → α} :
    IsKSorted 1 A ↔ Monotone A := by
  rw [IsKSorted, isKSortedRel_one_iff_forall_lt]
  constructor
  · intro h i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact h i j hlt
    · exact le_rfl
  · intro h i j hij
    exact h (le_of_lt hij)

/-! ## Residue subarrays and gapped insertion-sort passes (`main.tex:84`) -/

/-- Number of elements in the `r`-th stride-`k` subarray `A(r), A(r+k), A(r+2k), ...`
of an array of length `N`. -/
def residueLen (N k r : ℕ) : ℕ :=
  if 0 < k ∧ r < N then (N - 1 - r) / k + 1 else 0

/-- An index `q` lies within `residueLen N k r` iff `0 < k` and `r + q * k < N`. -/
theorem lt_residueLen_iff {N k r q : ℕ} :
    q < residueLen N k r ↔ 0 < k ∧ r + q * k < N := by
  unfold residueLen
  split_ifs with h
  · rcases h with ⟨hk, hr⟩
    constructor
    · intro hq
      have hq' : q ≤ (N - 1 - r) / k := Nat.le_of_lt_succ hq
      have hmul : q * k ≤ N - 1 - r := (Nat.le_div_iff_mul_le hk).mp hq'
      exact ⟨hk, by omega⟩
    · intro ⟨_, hlt⟩
      have hmul : q * k ≤ N - 1 - r := by omega
      have hq' : q ≤ (N - 1 - r) / k := (Nat.le_div_iff_mul_le hk).mpr hmul
      exact Nat.lt_succ_of_le hq'
  · constructor
    · intro hq
      exact absurd hq (Nat.not_lt_zero _)
    · intro ⟨hk, hlt⟩
      exact absurd ⟨hk, by omega⟩ h

/-- The bound `r + q * k < N` extracted from `q < residueLen N k r`. -/
theorem add_mul_lt_of_lt_residueLen {N k r q : ℕ} (hq : q < residueLen N k r) :
    r + q * k < N :=
  (lt_residueLen_iff.mp hq).2

/-- For `0 < k` and `i < N`, the quotient `i / k` lies within `residueLen N k (i % k)`. -/
theorem div_lt_residueLen {N k : ℕ} (hk : 0 < k) (i : Fin N) :
    i.val / k < residueLen N k (i.val % k) := by
  rw [lt_residueLen_iff]
  refine ⟨hk, ?_⟩
  have hdm : i.val % k + i.val / k * k = i.val := by
    have := Nat.mod_add_div i.val k
    linarith
  omega

/-- For gap `1` and residue `0`, the subarray length is `N`. -/
@[simp] theorem residueLen_one_zero (N : ℕ) : residueLen N 1 0 = N := by
  unfold residueLen
  cases N with
  | zero => simp
  | succ n => simp

/-- If `r ≥ N`, the `r`-th residue subarray is empty. -/
theorem residueLen_eq_zero_of_le {N k r : ℕ} (hr : N ≤ r) : residueLen N k r = 0 := by
  unfold residueLen
  split_ifs with h
  · omega
  · rfl

/-- The `r`-th residue subarray `A(r), A(r + k), A(r + 2*k), ...` for gap `k`
(`main.tex:84`). -/
def kSubarray {N : ℕ} {α : Type*} (A : Fin N → α) (k r : ℕ) : List α :=
  List.ofFn fun q : Fin (residueLen N k r) ↦
    A ⟨r + q.val * k, add_mul_lt_of_lt_residueLen q.isLt⟩

/-- Length of the `r`-th stride-`k` subarray. -/
@[simp] theorem length_kSubarray {N : ℕ} {α : Type*} (A : Fin N → α) (k r : ℕ) :
    (kSubarray A k r).length = residueLen N k r := by
  simp [kSubarray]

/-- Element access into the `r`-th stride-`k` subarray. -/
@[simp] theorem getElem_kSubarray {N : ℕ} {α : Type*} (A : Fin N → α) (k r q : ℕ)
    (hq : q < (kSubarray A k r).length) :
    (kSubarray A k r)[q] =
      A ⟨r + q * k, add_mul_lt_of_lt_residueLen (by simpa [kSubarray] using hq)⟩ := by
  simp [kSubarray]

/-- One Shellsort pass of gap `k` using `List.insertionSort` with a decidable comparison
relation `r` on each of the `k` residue subarrays (`main.tex:84`). -/
def gapPassRel {N : ℕ} {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (k : ℕ) (A : Fin N → α) : Fin N → α :=
  if hk : 0 < k then
    fun i ↦
      ((kSubarray A k (i.val % k)).insertionSort r)[i.val / k]'(by
        rw [List.length_insertionSort, length_kSubarray]
        exact div_lt_residueLen hk i)
  else A

/-- One Shellsort pass of gap `k` on a linearly ordered array (`main.tex:84`). -/
@[expose] def gapPass {N : ℕ} {α : Type*} [LinearOrder α] (k : ℕ) (A : Fin N → α) : Fin N → α :=
  gapPassRel (· ≤ ·) k A

/-- `gapPass` specializes `gapPassRel` to `(· ≤ ·)`. -/
theorem gapPass_eq_rel {N : ℕ} {α : Type*} [LinearOrder α] (k : ℕ) (A : Fin N → α) :
    gapPass k A = gapPassRel (· ≤ ·) k A := by rfl

/-- Element access after a positive-gap `gapPassRel` pass. -/
theorem gapPassRel_apply {N : ℕ} {α : Type*} (r : α → α → Prop) [DecidableRel r]
    {k : ℕ} (hk : 0 < k) (A : Fin N → α) (i : Fin N) :
    gapPassRel r k A i =
      ((kSubarray A k (i.val % k)).insertionSort r)[i.val / k]'(by
        rw [List.length_insertionSort, length_kSubarray]
        exact div_lt_residueLen hk i) := by
  simp [gapPassRel, hk]

/-- Element access after a positive-gap `gapPass` pass. -/
theorem gapPass_apply {N : ℕ} {α : Type*} [LinearOrder α]
    {k : ℕ} (hk : 0 < k) (A : Fin N → α) (i : Fin N) :
    gapPass k A i =
      ((kSubarray A k (i.val % k)).insertionSort (· ≤ ·))[i.val / k]'(by
        rw [List.length_insertionSort, length_kSubarray]
        exact div_lt_residueLen hk i) :=
  gapPassRel_apply (· ≤ ·) hk A i

/-- Zero-gap pass leaves the array unchanged. -/
@[simp] theorem gapPassRel_zero {N : ℕ} {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (A : Fin N → α) : gapPassRel r 0 A = A := by
  simp [gapPassRel]

/-- Zero-gap pass leaves a linearly ordered array unchanged. -/
@[simp] theorem gapPass_zero {N : ℕ} {α : Type*} [LinearOrder α] (A : Fin N → α) :
    gapPass 0 A = A :=
  gapPassRel_zero (· ≤ ·) A

/-- Execute a descending sequence of gap passes with relation `r`. -/
def shellsortDescRel {N : ℕ} {α : Type*} (r : α → α → Prop) [DecidableRel r] :
    List ℕ → (Fin N → α) → (Fin N → α)
  | [], A => A
  | k :: ks, A => shellsortDescRel r ks (gapPassRel r k A)

/-- Descending Shellsort with empty gap list is the identity. -/
@[simp] theorem shellsortDescRel_nil {N : ℕ} {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (A : Fin N → α) : shellsortDescRel r [] A = A := by rfl

/-- Descending Shellsort recurrence on cons. -/
@[simp] theorem shellsortDescRel_cons {N : ℕ} {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (k : ℕ) (ks : List ℕ) (A : Fin N → α) :
    shellsortDescRel r (k :: ks) A = shellsortDescRel r ks (gapPassRel r k A) := by rfl

/-- Descending Shellsort distributes over list append. -/
theorem shellsortDescRel_append {N : ℕ} {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (ks₁ ks₂ : List ℕ) (A : Fin N → α) :
    shellsortDescRel r (ks₁ ++ ks₂) A = shellsortDescRel r ks₂ (shellsortDescRel r ks₁ A) := by
  induction ks₁ generalizing A with
  | nil => simp
  | cons k ks ih => simp [ih]

/-- Full Shellsort algorithm with relation `r` and ascending gap sequence `gaps`:
performs passes starting from the largest gap in `gaps` down to the smallest (`main.tex:84`). -/
@[expose] def shellsortRel {N : ℕ} {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (gaps : List ℕ) (A : Fin N → α) : Fin N → α :=
  shellsortDescRel r gaps.reverse A

/-- `shellsortRel` runs `shellsortDescRel` over the reversed gap list. -/
theorem shellsortRel_eq_desc {N : ℕ} {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (gaps : List ℕ) (A : Fin N → α) :
    shellsortRel r gaps A = shellsortDescRel r gaps.reverse A := by rfl

/-- Full Shellsort algorithm on a linearly ordered array with ascending gap sequence `gaps`
(`main.tex:84`). -/
@[expose] def shellsort {N : ℕ} {α : Type*} [LinearOrder α] (gaps : List ℕ) (A : Fin N → α) :
    Fin N → α :=
  shellsortRel (· ≤ ·) gaps A

/-- Shellsort with an empty gap sequence is the identity. -/
@[simp] theorem shellsortRel_nil {N : ℕ} {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (A : Fin N → α) : shellsortRel r [] A = A := by rfl

/-- Shellsort with an empty gap sequence is the identity on linearly ordered arrays. -/
@[simp] theorem shellsort_nil {N : ℕ} {α : Type*} [LinearOrder α] (A : Fin N → α) :
    shellsort [] A = A := by rfl

/-- Prepending the smallest gap `k` to an ascending gap list `gaps` runs `gapPassRel r k`
last (`main.tex:84`). -/
theorem shellsortRel_cons {N : ℕ} {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (k : ℕ) (gaps : List ℕ) (A : Fin N → α) :
    shellsortRel r (k :: gaps) A = gapPassRel r k (shellsortRel r gaps A) := by
  simp [shellsortRel, List.reverse_cons, shellsortDescRel_append]

/-- Prepending the smallest gap `k` to an ascending gap list `gaps` runs `gapPass k` last. -/
theorem shellsort_cons {N : ℕ} {α : Type*} [LinearOrder α]
    (k : ℕ) (gaps : List ℕ) (A : Fin N → α) :
    shellsort (k :: gaps) A = gapPass k (shellsort gaps A) :=
  shellsortRel_cons (· ≤ ·) k gaps A

/-! ## Comparison-query Shellsort (`Cslib.FreeM (LEQuery α)`) (`main.tex:84, 108`) -/

/-- Run `Cslib.Query.insertionSort` sequentially on a list of residue subarrays. -/
def sortSubarraysQ {α : Type} : List (List α) → FreeM (LEQuery α) (List (List α))
  | [] => pure []
  | s :: ss => do
    let s' ← Cslib.Query.insertionSort s
    let ss' ← sortSubarraysQ ss
    pure (s' :: ss')

/-- Query-instrumented subarray sort on the empty list. -/
@[simp] theorem sortSubarraysQ_nil {α : Type} :
    sortSubarraysQ ([] : List (List α)) = pure [] := by rfl

/-- Query-instrumented subarray sort recurrence on cons. -/
@[simp] theorem sortSubarraysQ_cons {α : Type} (s : List α) (ss : List (List α)) :
    sortSubarraysQ (s :: ss) =
      (do
        let s' ← Cslib.Query.insertionSort s
        let ss' ← sortSubarraysQ ss
        pure (s' :: ss')) := by rfl

/-- Reassemble `k` sorted residue subarrays back into a list of length `xs.length`. -/
def reassemble {α : Type*} (k : ℕ) (xs : List α) (ss : List (List α)) : List α :=
  List.ofFn fun i : Fin xs.length ↦
    match ss[i.val % k]? with
    | some sub =>
      match sub[i.val / k]? with
      | some a => a
      | none => xs[i]
    | none => xs[i]

/-- Length of a reassembled list equals the original length. -/
@[simp] theorem length_reassemble {α : Type*} (k : ℕ) (xs : List α) (ss : List (List α)) :
    (reassemble k xs ss).length = xs.length := by
  simp [reassemble]

/-- Element access into a reassembled list when all residue subarrays have the expected
lengths. -/
theorem getElem_reassemble {α : Type*} {k : ℕ} (hk : 0 < k) (xs : List α)
    (ss : List (List α)) (hlen : ss.length = k)
    (hsub : ∀ r (hr : r < k), (ss[r]'(hlen.symm ▸ hr)).length = residueLen xs.length k r)
    (i : ℕ) (hi : i < (reassemble k xs ss).length) :
    (reassemble k xs ss)[i] =
      (ss[i % k]'(hlen.symm ▸ Nat.mod_lt i hk))[i / k]'(by
        rw [hsub (i % k) (Nat.mod_lt i hk)]
        exact div_lt_residueLen hk ⟨i, by simpa using hi⟩) := by
  have hi' : i < xs.length := by simpa using hi
  have hmod : i % k < ss.length := hlen.symm ▸ Nat.mod_lt i hk
  have hdiv : i / k < (ss[i % k]'hmod).length := by
    rw [hsub (i % k) (Nat.mod_lt i hk)]
    exact div_lt_residueLen hk ⟨i, hi'⟩
  simp [reassemble, List.getElem?_eq_getElem hmod, List.getElem?_eq_getElem hdiv]

/-- Extract the list of all `k` residue subarrays from a list `xs`. -/
@[expose] def allKSubarrays {α : Type*} (k : ℕ) (xs : List α) : List (List α) :=
  List.ofFn fun r : Fin k ↦ kSubarray (fun i : Fin xs.length ↦ xs[i]) k r.val

/-- Length of `allKSubarrays k xs` is `k`. -/
@[simp] theorem length_allKSubarrays {α : Type*} (k : ℕ) (xs : List α) :
    (allKSubarrays k xs).length = k := by
  simp [allKSubarrays]

/-- Element access into `allKSubarrays k xs`. -/
@[simp] theorem getElem_allKSubarrays {α : Type*} (k : ℕ) (xs : List α)
    (r : ℕ) (hr : r < (allKSubarrays k xs).length) :
    (allKSubarrays k xs)[r] = kSubarray (fun i : Fin xs.length ↦ xs[i]) k r := by
  simp [allKSubarrays]

/-- Query-instrumented gap-`k` insertion-sort pass in `Cslib.FreeM (LEQuery α)`. -/
def gapPassQ {α : Type} (k : ℕ) (xs : List α) : FreeM (LEQuery α) (List α) :=
  if 0 < k then do
    let ss' ← sortSubarraysQ (allKSubarrays k xs)
    pure (reassemble k xs ss')
  else
    pure xs

/-- Zero-gap query pass is `pure`. -/
@[simp] theorem gapPassQ_zero {α : Type} (xs : List α) :
    gapPassQ 0 xs = pure xs := by
  simp [gapPassQ]

/-- Positive-gap query pass equation. -/
theorem gapPassQ_of_pos {α : Type} {k : ℕ} (hk : 0 < k) (xs : List α) :
    gapPassQ k xs =
      (do
        let ss' ← sortSubarraysQ (allKSubarrays k xs)
        pure (reassemble k xs ss')) := by
  simp [gapPassQ, hk]

/-- Execute a descending list of gap passes in `Cslib.FreeM (LEQuery α)`. -/
def shellsortDescQ {α : Type} : List ℕ → List α → FreeM (LEQuery α) (List α)
  | [], xs => pure xs
  | k :: ks, xs => do
    let xs' ← gapPassQ k xs
    shellsortDescQ ks xs'

/-- Descending query Shellsort on empty gap list. -/
@[simp] theorem shellsortDescQ_nil {α : Type} (xs : List α) :
    shellsortDescQ [] xs = pure xs := by rfl

/-- Descending query Shellsort recurrence on cons. -/
@[simp] theorem shellsortDescQ_cons {α : Type} (k : ℕ) (ks : List ℕ) (xs : List α) :
    shellsortDescQ (k :: ks) xs = (gapPassQ k xs >>= shellsortDescQ ks) := by rfl

/-- Query-instrumented Shellsort in `Cslib.FreeM (LEQuery α)` for an ascending gap list `gaps`
(`main.tex:84, 108`). -/
@[expose] def shellsortQ {α : Type} (gaps : List ℕ) (xs : List α) : FreeM (LEQuery α) (List α) :=
  shellsortDescQ gaps.reverse xs

/-! ## Inversion, exchange, and comparison counts (`main.tex:108`) -/

/-- Exact number of inversions `(i, j)` with `i < j` and `xs[j] < xs[i]` in a list `xs`. -/
def listInversionCount {α : Type*} [LinearOrder α] : List α → ℕ
  | [] => 0
  | a :: xs => (xs.countP fun b ↦ decide (b < a)) + listInversionCount xs

/-- Inversion count of the empty list is zero. -/
@[simp] theorem listInversionCount_nil {α : Type*} [LinearOrder α] :
    listInversionCount ([] : List α) = 0 := by rfl

/-- Inversion count recurrence on cons. -/
@[simp] theorem listInversionCount_cons {α : Type*} [LinearOrder α] (a : α) (xs : List α) :
    listInversionCount (a :: xs) =
      (xs.countP fun b ↦ decide (b < a)) + listInversionCount xs := by rfl

/-- Total number of inversions `(i, j)` with `i < j` and `A j < A i` in an array `A`. -/
@[expose] def arrayInversionCount {N : ℕ} {α : Type*} [LinearOrder α] (A : Fin N → α) : ℕ :=
  listInversionCount (List.ofFn A)

/-- Express `arrayInversionCount` via `listInversionCount (List.ofFn A)`. -/
theorem arrayInversionCount_eq_listInversionCount {N : ℕ} {α : Type*} [LinearOrder α]
    (A : Fin N → α) : arrayInversionCount A = listInversionCount (List.ofFn A) := by rfl

/-- Number of exchanges performed during a gap-`k` insertion-sort pass, equal to the sum of
inversions across the `k` residue subarrays (`main.tex:108`). -/
def gapPassExchanges {N : ℕ} {α : Type*} [LinearOrder α] (k : ℕ) (A : Fin N → α) : ℕ :=
  if 0 < k then
    ∑ r ∈ Finset.range k, listInversionCount (kSubarray A k r)
  else 0

/-- Zero-gap pass performs zero exchanges. -/
@[simp] theorem gapPassExchanges_zero {N : ℕ} {α : Type*} [LinearOrder α] (A : Fin N → α) :
    gapPassExchanges 0 A = 0 := by
  simp [gapPassExchanges]

/-- Positive-gap pass exchange formula. -/
theorem gapPassExchanges_of_pos {N : ℕ} {α : Type*} [LinearOrder α]
    {k : ℕ} (hk : 0 < k) (A : Fin N → α) :
    gapPassExchanges k A =
      ∑ r ∈ Finset.range k, listInversionCount (kSubarray A k r) := by
  simp [gapPassExchanges, hk]

/-- Total number of exchanges across a descending sequence of Shellsort passes. -/
def shellsortDescExchanges {N : ℕ} {α : Type*} [LinearOrder α] :
    List ℕ → (Fin N → α) → ℕ
  | [], _ => 0
  | k :: ks, A => gapPassExchanges k A + shellsortDescExchanges ks (gapPass k A)

/-- Empty descending pass list performs zero exchanges. -/
@[simp] theorem shellsortDescExchanges_nil {N : ℕ} {α : Type*} [LinearOrder α]
    (A : Fin N → α) : shellsortDescExchanges [] A = 0 := by rfl

/-- Descending exchange count recurrence on cons. -/
@[simp] theorem shellsortDescExchanges_cons {N : ℕ} {α : Type*} [LinearOrder α]
    (k : ℕ) (ks : List ℕ) (A : Fin N → α) :
    shellsortDescExchanges (k :: ks) A =
      gapPassExchanges k A + shellsortDescExchanges ks (gapPass k A) := by rfl

/-- Total number of exchanges performed by Shellsort with ascending gap sequence `gaps`
(`main.tex:108`). -/
@[expose] def shellsortExchanges {N : ℕ} {α : Type*} [LinearOrder α]
    (gaps : List ℕ) (A : Fin N → α) : ℕ :=
  shellsortDescExchanges gaps.reverse A

/-- Express `shellsortExchanges` via `shellsortDescExchanges` on the reversed gap list. -/
theorem shellsortExchanges_eq_desc {N : ℕ} {α : Type*} [LinearOrder α]
    (gaps : List ℕ) (A : Fin N → α) :
    shellsortExchanges gaps A = shellsortDescExchanges gaps.reverse A := by rfl

/-- Total number of comparisons performed by Shellsort with ascending gap sequence `gaps`
in the `Cslib.Query` oracle model (`main.tex:108`). -/
@[expose] def shellsortComparisons {N : ℕ} {α : Type} [LinearOrder α]
    (gaps : List ℕ) (A : Fin N → α) : ℕ :=
  (shellsortQ gaps (List.ofFn A)).countQueries
    (LEQuery.oracleOf fun a b ↦ decide (a ≤ b))

/-- Express `shellsortComparisons` via `shellsortDescQ` on the reversed gap list. -/
theorem shellsortComparisons_eq_descQ {N : ℕ} {α : Type} [LinearOrder α]
    (gaps : List ℕ) (A : Fin N → α) :
    shellsortComparisons gaps A =
      (shellsortDescQ gaps.reverse (List.ofFn A)).countQueries
        (LEQuery.oracleOf fun a b ↦ decide (a ≤ b)) := by rfl

/-! ## Baseline sequences from Table 1 (`main.tex:111-140, 181`) -/

/-- Tokuda's gap sequence `⌈((9/4)^k - 1) / (9/4 - 1)⌉` (`table:masterlist`, `main.tex:122`). -/
@[expose] def tokuda (k : ℕ) : ℕ :=
  ⌈(((9 : ℚ) / 4) ^ k - 1) / ((9 : ℚ) / 4 - 1)⌉₊

/-- Closed-form ceiling formula for `tokuda`. -/
theorem tokuda_eq_ceil (k : ℕ) :
    tokuda k = ⌈(((9 : ℚ) / 4) ^ k - 1) / ((9 : ℚ) / 4 - 1)⌉₊ := by rfl

/-- Ciura's gap sequence optimized for `N = 128` (`table:masterlist`, `main.tex:118`). -/
@[expose] def ciura128 : List ℕ := [1, 4, 9, 24, 85, 126]

/-- Ciura's gap sequence optimized for `N = 1000` (`table:masterlist`, `main.tex:119`). -/
@[expose] def ciura1000 : List ℕ := [1, 4, 10, 23, 57, 156, 409, 995]

/-- Ciura's general-purpose gap sequence (`table:masterlist`, `main.tex:120`). -/
@[expose] def ciuraLarge : List ℕ := [1, 4, 10, 23, 57, 132, 301, 701, 1750]

/-- Extend a positive integer seed `last` geometrically by factor `9 / 4 = 2.25` while `< N`
(`main.tex:181`), using `fuel` steps to guarantee structural termination. -/
@[expose] def geomStep225 : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, last, N =>
    let next := (9 * last) / 4
    if next < N ∧ last < next then
      next :: geomStep225 fuel next N
    else []

/-- Base case of `geomStep225` with zero fuel. -/
@[simp] theorem geomStep225_zero (last N : ℕ) : geomStep225 0 last N = [] := by rfl

/-- Step equation for `geomStep225`. -/
theorem geomStep225_succ (fuel last N : ℕ) :
    geomStep225 (fuel + 1) last N =
      if (9 * last) / 4 < N ∧ last < (9 * last) / 4 then
        (9 * last) / 4 :: geomStep225 fuel ((9 * last) / 4) N
      else [] := by rfl

/-- Geometric `2.25`-ratio extension of a Ciura prefix for array size `N` (`main.tex:181`). -/
@[expose] def extendGeometric225 (prefixGaps : List ℕ) (N : ℕ) : List ℕ :=
  let base := prefixGaps.filter (· < N)
  match base.getLast? with
  | none => []
  | some last => base ++ geomStep225 N last N

/-- Characterization of `extendGeometric225` in terms of the filtered prefix and its last entry. -/
theorem extendGeometric225_eq_match (prefixGaps : List ℕ) (N : ℕ) :
    extendGeometric225 prefixGaps N =
      match (prefixGaps.filter (· < N)).getLast? with
      | none => []
      | some last => prefixGaps.filter (· < N) ++ geomStep225 N last N := by rfl

/-- Set of Pratt-23 gaps `{2^p · 3^q | p, q ∈ ℕ}` (`table:masterlist`, `main.tex:130`). -/
@[expose] def pratt23Set : Set ℕ :=
  {n | ∃ p q : ℕ, n = 2 ^ p * 3 ^ q}

/-- Set of Pratt-25 gaps `{2^p · 5^q | p, q ∈ ℕ}` (`table:masterlist`, `main.tex:132`). -/
@[expose] def pratt25Set : Set ℕ :=
  {n | ∃ p q : ℕ, n = 2 ^ p * 5 ^ q}

/-- Set of Pratt-34 gaps `{3^p · 4^q | p, q ∈ ℕ}` (`table:masterlist`, `main.tex:134`). -/
@[expose] def pratt34Set : Set ℕ :=
  {n | ∃ p q : ℕ, n = 3 ^ p * 4 ^ q}

/-- Ordered Pratt-23 gap sequence `< N`, constructed directly from Mathlib's
`Nat.smoothNumbersUpTo (N - 1) 4` (`main.tex:99, 130`). -/
@[expose] def pratt23Gaps (N : ℕ) : List ℕ :=
  (Nat.smoothNumbersUpTo (N - 1) 4).sort (· ≤ ·)

/-- Express `pratt23Gaps` as the sorted `Nat.smoothNumbersUpTo (N - 1) 4` finset. -/
theorem pratt23Gaps_eq_sort (N : ℕ) :
    pratt23Gaps N = (Nat.smoothNumbersUpTo (N - 1) 4).sort (· ≤ ·) := by rfl

/-! ## Parameterized template functions and grid spaces (`main.tex:148-177`) -/

/-- Parameterized template function `Ours-A`:
`k_A(i) = ⌊(a ^ ⌊i / b⌋ * c ^ ⌊i / d⌋) ^ f + e⌋` (`eq:formatA`, `main.tex:166`). -/
@[expose] noncomputable def templateA (a b c d e f : ℝ) (i : ℕ) : ℤ :=
  ⌊(a ^ ⌊(i : ℝ) / b⌋ * c ^ ⌊(i : ℝ) / d⌋) ^ f + e⌋

/-- Evaluation equation for `templateA`. -/
theorem templateA_eq_floor (a b c d e f : ℝ) (i : ℕ) :
    templateA a b c d e f i = ⌊(a ^ ⌊(i : ℝ) / b⌋ * c ^ ⌊(i : ℝ) / d⌋) ^ f + e⌋ := by rfl

/-- Parameterized template function `Ours-B`:
`k_B(i) = ⌊a * b ^ ⌊i / c⌋ + d⌋` (`eq:formatB`, `main.tex:168`). -/
@[expose] noncomputable def templateB (a b c d : ℝ) (i : ℕ) : ℤ :=
  ⌊a * b ^ ⌊(i : ℝ) / c⌋ + d⌋

/-- Evaluation equation for `templateB`. -/
theorem templateB_eq_floor (a b c d : ℝ) (i : ℕ) :
    templateB a b c d i = ⌊a * b ^ ⌊(i : ℝ) / c⌋ + d⌋ := by rfl

/-- Optimized `Ours-A128-Comp` template function from Table 2 (`table:params`, `main.tex:148`). -/
@[expose] noncomputable def oursA128Comp (i : ℕ) : ℤ :=
  templateA (26321 / 10000) (16841 / 10000) (21570 / 10000) (7360 / 10000) 3 (7630 / 10000) i

/-- Evaluation equation for `oursA128Comp`. -/
theorem oursA128Comp_eq_templateA (i : ℕ) :
    oursA128Comp i =
      templateA (26321 / 10000) (16841 / 10000) (21570 / 10000) (7360 / 10000) 3
        (7630 / 10000) i := by rfl

/-- Optimized `Ours-A1000-Comp` template function from Table 2 (`table:params`, `main.tex:149`). -/
@[expose] noncomputable def oursA1000Comp (i : ℕ) : ℤ :=
  templateA (35789 / 10000) (26316 / 10000) (38158 / 10000) (21579 / 10000) 3 (7632 / 10000) i

/-- Evaluation equation for `oursA1000Comp`. -/
theorem oursA1000Comp_eq_templateA (i : ℕ) :
    oursA1000Comp i =
      templateA (35789 / 10000) (26316 / 10000) (38158 / 10000) (21579 / 10000) 3
        (7632 / 10000) i := by rfl

/-- Optimized `Ours-A1000-Time` template function from Table 2 (`table:params`, `main.tex:150`). -/
@[expose] noncomputable def oursA1000Time (i : ℕ) : ℤ :=
  templateA (275 / 100) (275 / 100) (37142 / 10000) (24286 / 10000) 2 (7429 / 10000) i

/-- Evaluation equation for `oursA1000Time`. -/
theorem oursA1000Time_eq_templateA (i : ℕ) :
    oursA1000Time i =
      templateA (275 / 100) (275 / 100) (37142 / 10000) (24286 / 10000) 2 (7429 / 10000) i := by
  rfl

/-- Optimized `Ours-B10000-Comp` template function from Table 2 (`table:params`, `main.tex:151`). -/
@[expose] noncomputable def oursB10000Comp (i : ℕ) : ℤ :=
  templateB (40816 / 10000) (85714 / 10000) (22449 / 10000) 0 i

/-- Evaluation equation for `oursB10000Comp`. -/
theorem oursB10000Comp_eq_templateB (i : ℕ) :
    oursB10000Comp i = templateB (40816 / 10000) (85714 / 10000) (22449 / 10000) 0 i := by rfl

/-- The `Ours-A` discrete grid-search index space: `20` linearly spaced values for each of
`(a, b, c, d, f)` and `11` integer values `e ∈ {0, ..., 10}` (`main.tex:177`). -/
abbrev GridASpace : Type :=
  (Fin 20 × Fin 20) × (Fin 20 × Fin 20) × Fin 11 × Fin 20

/-- The `Ours-B` discrete grid-search index space: `50` linearly spaced values for each of
`(a, b, c)` and `11` integer values `d ∈ {0, ..., 10}` (`main.tex:177`). -/
abbrev GridBSpace : Type :=
  Fin 50 × Fin 50 × Fin 50 × Fin 11

/-- Linearly spaced real grid of `n + 1` points from `lo` to `hi` (`main.tex:177`). -/
@[expose] def linspaceGrid (lo hi : ℚ) (n : ℕ) (idx : Fin (n + 1)) : ℚ :=
  lo + (hi - lo) * (idx.val : ℚ) / (n : ℚ)

/-- Evaluation of an `Ours-A` grid point onto real parameters in `[0.5, 5]^5 × {0, ..., 10}`
(`main.tex:177`). -/
@[expose] noncomputable def evalGridA (g : GridASpace) (i : ℕ) : ℤ :=
  let a : ℝ := (linspaceGrid (1 / 2) 5 19 g.1.1 : ℚ)
  let b : ℝ := (linspaceGrid (1 / 2) 5 19 g.1.2 : ℚ)
  let c : ℝ := (linspaceGrid (1 / 2) 5 19 g.2.1.1 : ℚ)
  let d : ℝ := (linspaceGrid (1 / 2) 5 19 g.2.1.2 : ℚ)
  let e : ℝ := (g.2.2.1.val : ℝ)
  let f : ℝ := (linspaceGrid (1 / 2) 5 19 g.2.2.2 : ℚ)
  templateA a b c d e f i

/-- Evaluation of an `Ours-B` grid point onto real parameters in `[0, 10]^3 × {0, ..., 10}`
(`main.tex:177`). -/
@[expose] noncomputable def evalGridB (g : GridBSpace) (i : ℕ) : ℤ :=
  let a : ℝ := (linspaceGrid 0 10 49 g.1 : ℚ)
  let b : ℝ := (linspaceGrid 0 10 49 g.2.1 : ℚ)
  let c : ℝ := (linspaceGrid 0 10 49 g.2.2.1 : ℚ)
  let d : ℝ := (g.2.2.2.val : ℝ)
  templateB a b c d i

/-- The `(a, b) ↔ (c, d)` parameter-swap involution on `GridASpace` (`main.tex:188`). -/
@[expose] def swapGridA (g : GridASpace) : GridASpace :=
  (g.2.1, g.1, g.2.2)

/-- First pair projection of `swapGridA`. -/
@[simp] theorem swapGridA_fst (g : GridASpace) : (swapGridA g).1 = g.2.1 := by rfl

/-- Second pair projection of `swapGridA`. -/
@[simp] theorem swapGridA_snd_fst (g : GridASpace) : (swapGridA g).2.1 = g.1 := by rfl

/-- Swapping `(a, b)` and `(c, d)` in `GridASpace` is an involution. -/
@[simp] theorem swapGridA_swapGridA (g : GridASpace) : swapGridA (swapGridA g) = g := by rfl

end Papers.arxiv_2301_00316
