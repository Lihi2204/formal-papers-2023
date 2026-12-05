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

public import Cslib.Algorithms.Lean.Query.Sort.IsSort
public import CslibFrontier.Algorithms.Lean.Sort.AdjacentTrace
public import Papers.arxiv_2301_00316.Defs

import Cslib.Algorithms.Lean.Query.Sort.Insertion.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-!
# Shellsort Correctness, `h`-Sortedness Preservation, and Cost Identities

This module proves the core algorithmic properties of Shellsort stated in Section 1 and Section 2
of Oscar Skean, Richard Ehrenborg, and Jerzy W. Jaromczyk, *"Optimization Perspectives on
Shellsort"* (`arXiv:2301.00316`, `main.tex:84, 108`):

* Every `k`-pass (`gapPass`) permutes the array and eliminates all `k`-inversions
  (`gapPass_perm`, `isKSorted_gapPass`).
* **Knuth–Pratt `h`-sortedness preservation** (`isKSorted_gapPass_of_isKSorted`): a `k`-pass
  preserves `h`-sortedness for every positive `h`.
* Full Shellsort correctness (`shellsort_perm`, `shellsort_monotone`, and `Cslib.Query.IsSort`
  for `shellsortQ`) whenever `1` appears in a positive gap sequence, and exact equivalence of the
  final `1`-pass with `List.insertionSort` (`gapPass_one_eq_insertionSort`).
* Exact identity between `Cslib.AdjacentSortTrace.compute` adjacent-exchange counts and
  `listInversionCount`, plus sharp two-sided bounds relating `shellsortExchanges` and
  `shellsortComparisons` (`Cslib.FreeM.countQueries`).
-/

public section

namespace Papers.arxiv_2301_00316

open Cslib Cslib.Query

/-! ## Private indexing and counting helpers -/

private theorem getElem_congr_list {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂)
    {i j : ℕ} (hij : i = j) (hi : i < l₁.length) (hj : j < l₂.length) :
    l₁[i]'hi = l₂[j]'hj := by
  subst hl
  subst hij
  rfl

private theorem countP_eq_sum_fin {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = ∑ q : Fin l.length, if p l[q] then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ih]
    change (∑ q : Fin l.length, if p l[q] then 1 else 0) + (if p a = true then 1 else 0) =
      ∑ q : Fin (l.length + 1), if p (a :: l)[q] then 1 else 0
    rw [Fin.sum_univ_succ]
    simp [Nat.add_comm]
    rfl

private theorem countP_eq_card_filter_fin {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = (Finset.univ.filter fun q : Fin l.length ↦ p l[q] = true).card := by
  rw [countP_eq_sum_fin, Finset.card_filter]

private def residueEquiv {N k : ℕ} (hk : 0 < k) :
    Fin N ≃ (r : Fin k) × Fin (residueLen N k r.val) where
  toFun i := ⟨⟨i.val % k, Nat.mod_lt _ hk⟩, ⟨i.val / k, div_lt_residueLen hk i⟩⟩
  invFun p := ⟨p.1.val + p.2.val * k, add_mul_lt_of_lt_residueLen p.2.isLt⟩
  left_inv i := by
    apply Fin.ext
    have hdm := Nat.mod_add_div i.val k
    simpa [Nat.mul_comm] using hdm
  right_inv p := by
    rcases p with ⟨⟨r, hr⟩, ⟨q, hq⟩⟩
    have hmod : (r + q * k) % k = r := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hdiv : (r + q * k) / k = q := by
      rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, Nat.zero_add]
    refine Sigma.ext (Fin.ext hmod) ?_
    exact (Fin.heq_ext_iff (congrArg (residueLen N k) hmod)).mpr hdiv

private theorem count_ofFn_eq_sum_kSubarray {N k : ℕ} {α : Type*} [DecidableEq α]
    (hk : 0 < k) (A : Fin N → α) (x : α) :
    (List.ofFn A).count x = ∑ r : Fin k, (kSubarray A k r.val).count x := by
  have h1 : (List.ofFn A).count x = ∑ i : Fin N, if A i = x then 1 else 0 := by
    rw [List.count_eq_countP, countP_eq_sum_fin]
    refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun i ↦ ?_
    simp [beq_iff_eq]
    rfl
  have h2 : ∀ r : Fin k, (kSubarray A k r.val).count x =
      ∑ q : Fin (residueLen N k r.val),
        if A ⟨r.val + q.val * k, add_mul_lt_of_lt_residueLen q.isLt⟩ = x then 1 else 0 := by
    intro r
    rw [List.count_eq_countP, countP_eq_sum_fin]
    refine Fintype.sum_equiv (finCongr (length_kSubarray A k r.val)) _ _ fun q ↦ ?_
    simp [beq_iff_eq]
  rw [h1]
  simp_rw [h2]
  let f : (r : Fin k) × Fin (residueLen N k r.val) → ℕ := fun p ↦
    if A ⟨p.1.val + p.2.val * k, add_mul_lt_of_lt_residueLen p.2.isLt⟩ = x then 1 else 0
  change (∑ i : Fin N, if A i = x then 1 else 0) = ∑ r : Fin k, ∑ q, f ⟨r, q⟩
  rw [← Fintype.sum_sigma]
  refine Fintype.sum_equiv (residueEquiv hk) _ _ fun i ↦ ?_
  have hdm : i.val % k + i.val / k * k = i.val := by
    simpa [Nat.mul_comm] using Nat.mod_add_div i.val k
  have hfin : (⟨i.val % k + i.val / k * k,
      add_mul_lt_of_lt_residueLen (div_lt_residueLen hk i)⟩ : Fin N) = i :=
    Fin.ext hdm
  simp [f, residueEquiv, hfin]

/-! ## Residue subarray characterization and `k`-sortedness (`main.tex:84`) -/

/-- A positive `k`-pass replaces each `r`-th residue subarray (`r < k`) by its insertion-sorted
version (`main.tex:84`). -/
theorem kSubarray_gapPassRel {N : ℕ} {α : Type*} (rel : α → α → Prop) [DecidableRel rel]
    {k r : ℕ} (hk : 0 < k) (hr : r < k) (A : Fin N → α) :
    kSubarray (gapPassRel rel k A) k r = (kSubarray A k r).insertionSort rel := by
  refine List.ext_getElem ?_ ?_
  · rw [length_kSubarray, List.length_insertionSort, length_kSubarray]
  · intro q hq₁ hq₂
    rw [getElem_kSubarray, gapPassRel_apply rel hk]
    have hmod : (r + q * k) % k = r := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hdiv : (r + q * k) / k = q := by
      rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, Nat.zero_add]
    exact getElem_congr_list (congrArg (fun m ↦ (kSubarray A k m).insertionSort rel) hmod)
      hdiv _ hq₂

/-- A positive `k`-pass on a linearly ordered array sorts every `r`-th residue subarray. -/
theorem kSubarray_gapPass {N : ℕ} {α : Type*} [LinearOrder α]
    {k r : ℕ} (hk : 0 < k) (hr : r < k) (A : Fin N → α) :
    kSubarray (gapPass k A) k r = (kSubarray A k r).insertionSort (· ≤ ·) :=
  kSubarray_gapPassRel (· ≤ ·) hk hr A

/-- The `1`-pass is identical to `List.insertionSort` on the full array (`main.tex:84`). -/
theorem gapPass_one_eq_insertionSort {N : ℕ} {α : Type*} [LinearOrder α] (A : Fin N → α) :
    List.ofFn (gapPass 1 A) = (List.ofFn A).insertionSort (· ≤ ·) := by
  have hsub : ∀ B : Fin N → α, kSubarray B 1 0 = List.ofFn B := by
    intro B
    refine List.ext_getElem (by simp) ?_
    intro q hq₁ hq₂
    simp
  rw [← hsub (gapPass 1 A), ← hsub A]
  exact kSubarray_gapPass Nat.zero_lt_one Nat.zero_lt_one A

/-- Every `gapPassRel` produces a permutation of the original array (`main.tex:84`). -/
theorem gapPassRel_perm {N : ℕ} {α : Type*} (rel : α → α → Prop) [DecidableRel rel]
    (k : ℕ) (A : Fin N → α) :
    (List.ofFn (gapPassRel rel k A)).Perm (List.ofFn A) := by
  by_cases hk : 0 < k
  · classical
    rw [List.perm_iff_count]
    intro x
    rw [count_ofFn_eq_sum_kSubarray hk (gapPassRel rel k A) x,
      count_ofFn_eq_sum_kSubarray hk A x]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [kSubarray_gapPassRel rel hk r.isLt A]
    exact (List.perm_insertionSort rel (kSubarray A k r.val)).count_eq x
  · have hk0 : k = 0 := by omega
    subst hk0
    simp

/-- Every `gapPass` produces a permutation of the original array (`main.tex:84`). -/
theorem gapPass_perm {N : ℕ} {α : Type*} [LinearOrder α] (k : ℕ) (A : Fin N → α) :
    (List.ofFn (gapPass k A)).Perm (List.ofFn A) :=
  gapPassRel_perm (· ≤ ·) k A

/-- After a positive `k`-pass with a total transitive relation `rel`, the array is
`k`-sorted (`main.tex:84`). -/
theorem isKSortedRel_gapPassRel {N : ℕ} {α : Type*} (rel : α → α → Prop)
    [DecidableRel rel] [Std.Total rel] [IsTrans α rel]
    {k : ℕ} (hk : 0 < k) (A : Fin N → α) :
    IsKSortedRel rel k (gapPassRel rel k A) := by
  intro i hi
  rw [gapPassRel_apply rel hk, gapPassRel_apply rel hk]
  have hmod : (i + k) % k = i % k := Nat.add_mod_right i k
  have hdiv : (i + k) / k = i / k + 1 := Nat.add_div_right i hk
  have hpw := List.pairwise_iff_getElem.mp
    (List.pairwise_insertionSort rel (kSubarray A k (i % k)))
  have hlt₁ : i / k < ((kSubarray A k (i % k)).insertionSort rel).length := by
    rw [List.length_insertionSort, length_kSubarray]
    exact div_lt_residueLen hk ⟨i, by omega⟩
  have hlt₂ : i / k + 1 < ((kSubarray A k (i % k)).insertionSort rel).length := by
    rw [List.length_insertionSort, length_kSubarray]
    have hdivLt := div_lt_residueLen hk ⟨i + k, hi⟩
    simpa [hmod, hdiv] using hdivLt
  have heq :
      ((kSubarray A k ((i + k) % k)).insertionSort rel)[(i + k) / k]'(by
        rw [List.length_insertionSort, length_kSubarray]
        exact div_lt_residueLen hk ⟨i + k, hi⟩) =
      ((kSubarray A k (i % k)).insertionSort rel)[i / k + 1]'hlt₂ :=
    getElem_congr_list (congrArg (fun m ↦ (kSubarray A k m).insertionSort rel) hmod)
      hdiv _ hlt₂
  rw [heq]
  exact hpw (i / k) (i / k + 1) hlt₁ hlt₂ (Nat.lt_succ_self _)

/-- After a positive `k`-pass, all `k`-inversions have been solved (`main.tex:84`). -/
theorem isKSorted_gapPass {N : ℕ} {α : Type*} [LinearOrder α]
    {k : ℕ} (hk : 0 < k) (A : Fin N → α) :
    IsKSorted k (gapPass k A) :=
  isKSortedRel_gapPassRel (· ≤ ·) hk A

/-! ## Knuth–Pratt `h`-sortedness preservation (`main.tex:101-102`) -/

/-- Performing a `k`-pass on an `h`-sorted array preserves `h`-sortedness for any total
transitive relation `rel` (`main.tex:101-102`). -/
theorem isKSortedRel_gapPassRel_of_isKSortedRel {N : ℕ} {α : Type*} (rel : α → α → Prop)
    [DecidableRel rel] [Std.Total rel] [IsTrans α rel]
    {h k : ℕ} (hk : 0 < k) {A : Fin N → α} (hA : IsKSortedRel rel h A) :
    IsKSortedRel rel h (gapPassRel rel k A) := by
  intro i hi
  rw [gapPassRel_apply rel hk, gapPassRel_apply rel hk]
  set r₁ : ℕ := i % k
  set s : ℕ := i / k
  set r₂ : ℕ := (i + h) % k
  set t : ℕ := (i + h) / k
  set X : List α := kSubarray A k r₁
  set Xs : List α := X.insertionSort rel
  set Y : List α := kSubarray A k r₂
  set Ys : List α := Y.insertionSort rel
  have hsLt : s < Xs.length := by
    rw [List.length_insertionSort, length_kSubarray]
    exact div_lt_residueLen hk ⟨i, by omega⟩
  have htLt : t < Ys.length := by
    rw [List.length_insertionSort, length_kSubarray]
    exact div_lt_residueLen hk ⟨i + h, hi⟩
  have hst : s ≤ t := Nat.div_le_div_right (Nat.le_add_right i h)
  set b : ℕ := t - s
  have htb : t = s + b := by omega
  have hrEq : r₂ + b * k = r₁ + h := by
    have h1 : r₁ + s * k = i := by
      simpa [r₁, s, Nat.mul_comm] using Nat.mod_add_div i k
    have h2 : r₂ + t * k = i + h := by
      simpa [r₂, t, Nat.mul_comm] using Nat.mod_add_div (i + h) k
    have h3 : t * k = s * k + b * k := by rw [htb, Nat.add_mul]
    linarith
  set y : α := Ys[t]'htLt
  let p : α → Bool := fun a ↦ decide (rel a y)
  have hpwY := List.pairwise_iff_getElem.mp (List.pairwise_insertionSort rel Y)
  have hpwX := List.pairwise_iff_getElem.mp (List.pairwise_insertionSort rel X)
  have hyRefl : rel y y := by
    rcases Std.Total.total (r := rel) y y with h | h <;> exact h
  -- Step 1: at least `t + 1` elements of `Ys` (hence of `Y`) satisfy `rel · y`.
  have hYsCount : t + 1 ≤ Ys.countP p := by
    rw [countP_eq_card_filter_fin]
    let f : Fin (t + 1) → Fin Ys.length := fun j ↦ ⟨j.val, by omega⟩
    have hfInj : Set.InjOn f (Finset.univ : Finset (Fin (t + 1))) := by
      intro a _ b' _ hab
      exact Fin.ext (by simpa [f] using congrArg Fin.val hab)
    have hfMaps : Set.MapsTo f (Finset.univ : Finset (Fin (t + 1)))
        (Finset.univ.filter fun q : Fin Ys.length ↦ p Ys[q] = true) := by
      intro j _
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, p,
        decide_eq_true_eq, f]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hlt | heq
      · exact hpwY j.val t (by change j.val < Ys.length; omega) htLt hlt
      · simpa [heq] using hyRefl
    have hcard := Finset.card_le_card_of_injOn f hfMaps hfInj
    simpa using hcard
  have hYCount : t + 1 ≤ Y.countP p := by
    rwa [← (List.perm_insertionSort rel Y).countP_eq p]
  -- Step 2: drop the at most `b` indices `< b` in `Y` and shift the rest by `-h` into `X`.
  let SY : Finset (Fin Y.length) := Finset.univ.filter fun q : Fin Y.length ↦ p Y[q] = true
  let SYlt : Finset (Fin Y.length) := SY.filter fun q ↦ q.val < b
  let SYge : Finset (Fin Y.length) := SY.filter fun q ↦ ¬ q.val < b
  have hSYcard : t + 1 ≤ SY.card := by
    rwa [← countP_eq_card_filter_fin]
  have hSYlt : SYlt.card ≤ b := by
    by_cases hb0 : b = 0
    · have hempty : SYlt = ∅ := by
        ext q
        simp [SYlt, hb0]
      simp [hempty, hb0]
    · have hbPos : 0 < b := Nat.pos_of_ne_zero hb0
      let g' : Fin Y.length → Fin b := fun q ↦
        if hq : q.val < b then ⟨q.val, hq⟩ else ⟨0, hbPos⟩
      have hgInj : Set.InjOn g' SYlt := by
        intro q₁ hq₁ q₂ hq₂ hEq
        have h1 : q₁.val < b := (Finset.mem_filter.mp hq₁).2
        have h2 : q₂.val < b := (Finset.mem_filter.mp hq₂).2
        simp only [g', h1, h2, ↓reduceDIte, Fin.mk.injEq] at hEq
        exact Fin.ext hEq
      have hgMaps : Set.MapsTo g' SYlt (Finset.univ : Finset (Fin b)) := by
        intro q _
        simp
      simpa using Finset.card_le_card_of_injOn g' hgMaps hgInj
  have hSYsplit : SYlt.card + SYge.card = SY.card :=
    Finset.card_filter_add_card_filter_not (s := SY) (p := fun q : Fin Y.length ↦ q.val < b)
  have hSYge : s + 1 ≤ SYge.card := by omega
  let SX : Finset (Fin X.length) := Finset.univ.filter fun q : Fin X.length ↦ p X[q] = true
  have hgeToX : ∀ q ∈ SYge, q.val - b < X.length := by
    intro q hq
    have hqb : b ≤ q.val := Nat.le_of_not_lt (Finset.mem_filter.mp hq).2
    have hqY : q.val < residueLen N k r₂ := by
      simpa [Y, length_kSubarray] using q.isLt
    have hbound : r₂ + q.val * k < N := add_mul_lt_of_lt_residueLen hqY
    change q.val - b < (kSubarray A k r₁).length
    rw [length_kSubarray A k r₁, lt_residueLen_iff]
    refine ⟨hk, ?_⟩
    have hmul : (q.val - b) * k + b * k = q.val * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hqb]
    omega
  have hSYgeLeSX : SYge.card ≤ SX.card := by
    let shift : Fin Y.length → Fin X.length := fun q ↦
      if hq : q.val - b < X.length then ⟨q.val - b, hq⟩
      else ⟨s, by simpa [Xs, List.length_insertionSort] using hsLt⟩
    have hshiftMaps : Set.MapsTo shift SYge SX := by
      intro q hq
      have hqb : b ≤ q.val := Nat.le_of_not_lt (Finset.mem_filter.mp hq).2
      have hqX : q.val - b < X.length := hgeToX q hq
      have hqRel : rel Y[q] y := by
        have hmem := (Finset.mem_filter.mp hq).1
        simpa [SY, p, decide_eq_true_eq] using (Finset.mem_filter.mp hmem).2
      simp only [Finset.mem_coe, SX, Finset.mem_filter, Finset.mem_univ, true_and, p,
        decide_eq_true_eq, shift, hqX, ↓reduceDIte]
      have hmul : (q.val - b) * k + b * k = q.val * k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hqb]
      have hidxEq : r₁ + (q.val - b) * k + h = r₂ + q.val * k := by omega
      have hYbound : r₂ + q.val * k < N :=
        add_mul_lt_of_lt_residueLen (by simpa [Y, length_kSubarray] using q.isLt)
      have hStep : rel (A ⟨r₁ + (q.val - b) * k, by omega⟩)
          (A ⟨r₁ + (q.val - b) * k + h, by omega⟩) := hA (r₁ + (q.val - b) * k) (by omega)
      have hXval : X[q.val - b]'hqX = A ⟨r₁ + (q.val - b) * k, by omega⟩ := by
        simp [X]
      have hYval : Y[q] = A ⟨r₁ + (q.val - b) * k + h, by omega⟩ := by
        have h1 : Y[q] = A ⟨r₂ + q.val * k, hYbound⟩ := by simp [Y]
        rw [h1]
        exact congrArg A (Fin.ext hidxEq.symm)
      change rel (X[q.val - b]'hqX) y
      rw [hXval]
      rw [hYval] at hqRel
      exact IsTrans.trans _ _ _ hStep hqRel
    have hshiftInj : Set.InjOn shift SYge := by
      intro q₁ hq₁ q₂ hq₂ hEq
      have h1b : b ≤ q₁.val := Nat.le_of_not_lt (Finset.mem_filter.mp hq₁).2
      have h2b : b ≤ q₂.val := Nat.le_of_not_lt (Finset.mem_filter.mp hq₂).2
      have h1X : q₁.val - b < X.length := hgeToX q₁ hq₁
      have h2X : q₂.val - b < X.length := hgeToX q₂ hq₂
      simp only [shift, h1X, h2X, ↓reduceDIte, Fin.mk.injEq] at hEq
      exact Fin.ext (by omega)
    exact Finset.card_le_card_of_injOn shift hshiftMaps hshiftInj
  have hXsCount : s + 1 ≤ Xs.countP p := by
    rw [(List.perm_insertionSort rel X).countP_eq p, countP_eq_card_filter_fin]
    exact hSYge.trans hSYgeLeSX
  -- Step 3: if `¬ rel Xs[s] y`, then every `q'` with `rel Xs[q'] y` satisfies `q' < s`.
  by_contra hNot
  have hNot' : ¬ rel (Xs[s]'hsLt) y := hNot
  let SXs : Finset (Fin Xs.length) := Finset.univ.filter fun q : Fin Xs.length ↦ p Xs[q] = true
  have hSXsLt : ∀ q ∈ SXs, q.val < s := by
    intro q hq
    have hqRel : rel Xs[q] y := by
      simpa [SXs, p, decide_eq_true_eq] using (Finset.mem_filter.mp hq).2
    by_contra hge
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt | heq
    · have hSq : rel (Xs[s]'hsLt) Xs[q] := hpwX s q.val hsLt q.isLt hlt
      exact hNot' (IsTrans.trans _ _ _ hSq hqRel)
    · have hEq : Xs[s]'hsLt = Xs[q] := getElem_congr_list rfl heq hsLt q.isLt
      exact hNot' (hEq ▸ hqRel)
  have hSXsCard : SXs.card ≤ s := by
    by_cases hs0 : s = 0
    · have hempty : SXs = ∅ := by
        ext q
        simp only [Finset.notMem_empty, iff_false]
        intro hq
        have := hSXsLt q hq
        omega
      simp [hempty, hs0]
    · have hsPos : 0 < s := Nat.pos_of_ne_zero hs0
      let proj : Fin Xs.length → Fin s := fun q ↦
        if hq : q.val < s then ⟨q.val, hq⟩ else ⟨0, hsPos⟩
      have hprojInj : Set.InjOn proj SXs := by
        intro q₁ hq₁ q₂ hq₂ hEq
        have h1 := hSXsLt q₁ hq₁
        have h2 := hSXsLt q₂ hq₂
        simp only [proj, h1, h2, ↓reduceDIte, Fin.mk.injEq] at hEq
        exact Fin.ext hEq
      have hprojMaps : Set.MapsTo proj SXs (Finset.univ : Finset (Fin s)) := by
        intro q _
        simp
      simpa using Finset.card_le_card_of_injOn proj hprojMaps hprojInj
  rw [countP_eq_card_filter_fin] at hXsCount
  change s + 1 ≤ SXs.card at hXsCount
  omega

/-- Performing a `k`-pass on an `h`-sorted linearly ordered array preserves `h`-sortedness
(`main.tex:101-102`). -/
theorem isKSorted_gapPass_of_isKSorted {N : ℕ} {α : Type*} [LinearOrder α]
    {h k : ℕ} (hk : 0 < k) {A : Fin N → α} (hA : IsKSorted h A) :
    IsKSorted h (gapPass k A) :=
  isKSortedRel_gapPassRel_of_isKSortedRel (· ≤ ·) hk hA

/-! ## Full Shellsort correctness (`main.tex:84`) -/

/-- Descending Shellsort produces a permutation of the input array. -/
theorem shellsortDescRel_perm {N : ℕ} {α : Type*} (rel : α → α → Prop) [DecidableRel rel]
    (ks : List ℕ) (A : Fin N → α) :
    (List.ofFn (shellsortDescRel rel ks A)).Perm (List.ofFn A) := by
  induction ks generalizing A with
  | nil => simp
  | cons k ks ih =>
    rw [shellsortDescRel_cons]
    exact (ih (gapPassRel rel k A)).trans (gapPassRel_perm rel k A)

/-- Shellsort produces a permutation of the input array for any gap sequence (`main.tex:84`). -/
theorem shellsortRel_perm {N : ℕ} {α : Type*} (rel : α → α → Prop) [DecidableRel rel]
    (gaps : List ℕ) (A : Fin N → α) :
    (List.ofFn (shellsortRel rel gaps A)).Perm (List.ofFn A) :=
  shellsortDescRel_perm rel gaps.reverse A

/-- Shellsort on a linearly ordered array produces a permutation of the input (`main.tex:84`). -/
theorem shellsort_perm {N : ℕ} {α : Type*} [LinearOrder α]
    (gaps : List ℕ) (A : Fin N → α) :
    (List.ofFn (shellsort gaps A)).Perm (List.ofFn A) :=
  shellsortRel_perm (· ≤ ·) gaps A

/-- Descending Shellsort with positive gaps preserves prior `h`-sortedness. -/
theorem shellsortDescRel_preserves_isKSortedRel {N : ℕ} {α : Type*} (rel : α → α → Prop)
    [DecidableRel rel] [Std.Total rel] [IsTrans α rel]
    {ks : List ℕ} (hpos : ∀ k ∈ ks, 0 < k) {h : ℕ} {A : Fin N → α}
    (hA : IsKSortedRel rel h A) :
    IsKSortedRel rel h (shellsortDescRel rel ks A) := by
  induction ks generalizing A with
  | nil => simpa using hA
  | cons k ks ih =>
    rw [shellsortDescRel_cons]
    have hk : 0 < k := hpos k List.mem_cons_self
    have hks : ∀ g ∈ ks, 0 < g := fun g hg ↦ hpos g (List.mem_cons_of_mem k hg)
    exact ih hks (isKSortedRel_gapPassRel_of_isKSortedRel rel hk hA)

/-- After descending Shellsort over positive gaps `ks`, the output is `h`-sorted for every
`h ∈ ks`. -/
theorem shellsortDescRel_isKSortedRel_of_mem {N : ℕ} {α : Type*} (rel : α → α → Prop)
    [DecidableRel rel] [Std.Total rel] [IsTrans α rel]
    {ks : List ℕ} (hpos : ∀ k ∈ ks, 0 < k) {h : ℕ} (hh : h ∈ ks) (A : Fin N → α) :
    IsKSortedRel rel h (shellsortDescRel rel ks A) := by
  induction ks generalizing A with
  | nil => simp at hh
  | cons k ks ih =>
    rw [shellsortDescRel_cons]
    have hk : 0 < k := hpos k List.mem_cons_self
    have hks : ∀ g ∈ ks, 0 < g := fun g hg ↦ hpos g (List.mem_cons_of_mem k hg)
    rcases List.mem_cons.mp hh with rfl | hmem
    · exact shellsortDescRel_preserves_isKSortedRel rel hks (isKSortedRel_gapPassRel rel hk A)
    · exact ih hks hmem (gapPassRel rel k A)

/-- After Shellsort with positive gaps `gaps`, the output is `h`-sorted for every `h ∈ gaps`. -/
theorem shellsort_isKSorted_of_mem {N : ℕ} {α : Type*} [LinearOrder α]
    {gaps : List ℕ} (hpos : ∀ k ∈ gaps, 0 < k) {h : ℕ} (hh : h ∈ gaps) (A : Fin N → α) :
    IsKSorted h (shellsort gaps A) := by
  refine shellsortDescRel_isKSortedRel_of_mem (· ≤ ·) ?_ ?_ A
  · intro k hk
    exact hpos k (List.mem_reverse.mp hk)
  · exact List.mem_reverse.mpr hh

/-- Shellsort with any valid gap sequence sorts the array in nondecreasing order
(`main.tex:84`). -/
theorem shellsort_monotone {N : ℕ} {α : Type*} [LinearOrder α]
    {gaps : List ℕ} (hgaps : IsValidGapSequence N gaps) (A : Fin N → α) :
    Monotone (shellsort gaps A) := by
  rw [← isKSorted_one_iff_monotone]
  exact shellsort_isKSorted_of_mem (fun k hk ↦ hgaps.pos_of_mem hk) hgaps.one_mem A

/-! ## Comparison-query Shellsort (`Cslib.Query.IsSort`) (`main.tex:84, 108`) -/

/-- Evaluating `sortSubarraysQ` applies `List.insertionSort` to every residue subarray. -/
theorem eval_sortSubarraysQ {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (ss : List (List α)) :
    (sortSubarraysQ ss).eval oracle =
      ss.map (fun s ↦ s.insertionSort (fun a b ↦ oracle (.le a b))) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp [ih, FreeM.eval_bind, eval_insertionSort]

/-- Query count of `sortSubarraysQ` is the sum of insertion-sort query counts across subarrays. -/
theorem countQueries_sortSubarraysQ {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (ss : List (List α)) :
    (sortSubarraysQ ss).countQueries oracle =
      (ss.map (fun s ↦ (Cslib.Query.insertionSort s).countQueries oracle)).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp [ih, FreeM.countQueries_bind]

/-- Evaluating `gapPassQ` agrees exactly with `gapPassRel` under the oracle relation. -/
theorem eval_gapPassQ {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (k : ℕ) (xs : List α) :
    (gapPassQ k xs).eval oracle =
      List.ofFn (gapPassRel (fun a b ↦ oracle (.le a b) = true) k
        (fun i : Fin xs.length ↦ xs[i])) := by
  by_cases hk : 0 < k
  · rw [gapPassQ_of_pos hk]
    simp only [FreeM.eval_bind, FreeM.eval_pure, eval_sortSubarraysQ]
    refine List.ext_getElem (by simp) ?_
    intro i hi₁ hi₂
    let sorted := (allKSubarrays k xs).map
      (fun s : List α ↦ s.insertionSort (fun a b ↦ oracle (.le a b)))
    have hlen : sorted.length = k := by
      simp [sorted]
    have hsub : ∀ r (hr : r < k),
        (sorted[r]'(hlen.symm ▸ hr)).length = residueLen xs.length k r := by
      intro r hr
      simp [sorted]
    rw [getElem_reassemble hk xs sorted hlen hsub i hi₁, List.getElem_ofFn,
      gapPassRel_apply _ hk]
    simp [sorted]
  · have hk0 : k = 0 := by omega
    subst hk0
    simp only [gapPassQ_zero, FreeM.eval_pure, gapPassRel_zero]
    refine List.ext_getElem (by simp) ?_
    intro i hi₁ hi₂
    simp

/-- Evaluating `gapPassQ` on `List.ofFn A` equals `List.ofFn (gapPassRel ... k A)`. -/
theorem eval_gapPassQ_ofFn {N : ℕ} {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (k : ℕ) (A : Fin N → α) :
    (gapPassQ k (List.ofFn A)).eval oracle =
      List.ofFn (gapPassRel (fun a b ↦ oracle (.le a b) = true) k A) := by
  rw [eval_gapPassQ]
  refine List.ext_getElem (by simp) ?_
  intro i hi₁ hi₂
  have hN : (List.ofFn A).length = N := List.length_ofFn
  have hfn : ∀ r (hr : r < k),
      kSubarray (fun j : Fin (List.ofFn A).length ↦ (List.ofFn A)[j]) k r =
        kSubarray A k r := by
    intro r _
    refine List.ext_getElem (by simp [hN]) ?_
    intro q hq₁ hq₂
    simp
  by_cases hk : 0 < k
  · simp only [List.getElem_ofFn, gapPassRel_apply _ hk]
    exact getElem_congr_list (congrArg (List.insertionSort _) (hfn (i % k) (Nat.mod_lt i hk)))
      rfl _ _
  · have hk0 : k = 0 := by omega
    subst hk0
    simp

/-- Evaluating `shellsortDescQ` on `List.ofFn A` equals `List.ofFn (shellsortDescRel ... ks A)`. -/
theorem eval_shellsortDescQ_ofFn {N : ℕ} {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (ks : List ℕ) (A : Fin N → α) :
    (shellsortDescQ ks (List.ofFn A)).eval oracle =
      List.ofFn (shellsortDescRel (fun a b ↦ oracle (.le a b) = true) ks A) := by
  induction ks generalizing A with
  | nil => simp [FreeM.eval_pure]
  | cons k ks ih =>
    simp only [shellsortDescQ_cons, FreeM.eval_bind, eval_gapPassQ_ofFn, ih, shellsortDescRel_cons]

/-- Evaluating `shellsortQ` agrees with `shellsortRel` under the oracle relation. -/
theorem eval_shellsortQ {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (gaps : List ℕ) (xs : List α) :
    (shellsortQ gaps xs).eval oracle =
      List.ofFn (shellsortRel (fun a b ↦ oracle (.le a b) = true) gaps
        (fun i : Fin xs.length ↦ xs[i])) := by
  have hxs : xs = List.ofFn (fun i : Fin xs.length ↦ xs[i]) := by
    refine List.ext_getElem (by simp) ?_
    intro i hi₁ hi₂
    simp
  conv_lhs => rw [hxs]
  exact eval_shellsortDescQ_ofFn oracle gaps.reverse (fun i : Fin xs.length ↦ xs[i])

private theorem orderedInsert_congr {α : Type*} {r₁ r₂ : α → α → Prop}
    [DecidableRel r₁] [DecidableRel r₂] (hr : ∀ a b, r₁ a b ↔ r₂ a b)
    (a : α) (l : List α) :
    l.orderedInsert r₁ a = l.orderedInsert r₂ a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.orderedInsert_cons, hr a b, ih]

private theorem insertionSort_congr {α : Type*} {r₁ r₂ : α → α → Prop}
    [DecidableRel r₁] [DecidableRel r₂] (hr : ∀ a b, r₁ a b ↔ r₂ a b) (l : List α) :
    l.insertionSort r₁ = l.insertionSort r₂ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.insertionSort_cons, ih]
    exact orderedInsert_congr hr a _

private theorem gapPassRel_congr {N : ℕ} {α : Type*} {r₁ r₂ : α → α → Prop}
    [DecidableRel r₁] [DecidableRel r₂] (hr : ∀ a b, r₁ a b ↔ r₂ a b)
    (k : ℕ) (A : Fin N → α) :
    gapPassRel r₁ k A = gapPassRel r₂ k A := by
  by_cases hk : 0 < k
  · funext i
    rw [gapPassRel_apply r₁ hk, gapPassRel_apply r₂ hk]
    exact getElem_congr_list (insertionSort_congr hr _) rfl _ _
  · have hk0 : k = 0 := by omega
    subst hk0
    simp

private theorem shellsortDescRel_congr {N : ℕ} {α : Type*} {r₁ r₂ : α → α → Prop}
    [DecidableRel r₁] [DecidableRel r₂] (hr : ∀ a b, r₁ a b ↔ r₂ a b)
    (ks : List ℕ) (A : Fin N → α) :
    shellsortDescRel r₁ ks A = shellsortDescRel r₂ ks A := by
  induction ks generalizing A with
  | nil => simp
  | cons k ks ih =>
    simp only [shellsortDescRel_cons]
    rw [gapPassRel_congr hr k A]
    exact ih _

/-- `shellsortQ gaps` satisfies `Cslib.Query.IsSort` whenever every gap in `gaps` is positive
and `1 ∈ gaps` (`main.tex:84`). -/
theorem shellsortQ_isSort {α : Type} {gaps : List ℕ}
    (hpos : ∀ k ∈ gaps, 0 < k) (h1 : 1 ∈ gaps) :
    IsSort (shellsortQ (α := α) gaps) where
  perm xs oracle := by
    rw [eval_shellsortQ]
    have hperm := shellsortRel_perm (fun a b ↦ oracle (.le a b) = true) gaps
      (fun i : Fin xs.length ↦ xs[i])
    have hxs : List.ofFn (fun i : Fin xs.length ↦ xs[i]) = xs := by
      refine List.ext_getElem (by simp) ?_
      intro i hi₁ hi₂
      simp
    rwa [hxs] at hperm
  sorted := by
    intro xs oracle rel _ _ _ horacle
    rw [eval_shellsortQ]
    have hrIff : ∀ a b : α, (oracle (.le a b) = true) ↔ rel a b := by
      intro a b
      simp [horacle]
    have h1sorted : IsKSortedRel rel 1
        (shellsortRel (fun a b ↦ oracle (.le a b) = true) gaps
          (fun i : Fin xs.length ↦ xs[i])) := by
      have hposRev : ∀ k ∈ gaps.reverse, 0 < k := fun k hk ↦ hpos k (List.mem_reverse.mp hk)
      have h1Rev : 1 ∈ gaps.reverse := List.mem_reverse.mpr h1
      have h := shellsortDescRel_isKSortedRel_of_mem rel hposRev h1Rev
        (fun i : Fin xs.length ↦ xs[i])
      rw [shellsortRel_eq_desc, shellsortDescRel_congr hrIff]
      exact h
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    exact (isKSortedRel_one_iff_forall_lt.mp h1sorted) ⟨i, hi⟩ ⟨j, hj⟩ hij

/-! ## Exact inversion, exchange, and comparison bounds (`main.tex:108`) -/

/-- `listInversionCount xs` equals the exact number of inverted index pairs `(i, j)` with
`i < j` and `xs[j] < xs[i]`. -/
theorem listInversionCount_eq_card {α : Type*} [LinearOrder α] (xs : List α) :
    listInversionCount xs =
      (Finset.univ.filter fun p : Fin xs.length × Fin xs.length ↦
        p.1 < p.2 ∧ xs[p.2] < xs[p.1]).card := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [listInversionCount_cons, ih, countP_eq_card_filter_fin]
    let S : Finset (Fin (a :: xs).length × Fin (a :: xs).length) :=
      Finset.univ.filter fun p ↦ p.1 < p.2 ∧ (a :: xs)[p.2] < (a :: xs)[p.1]
    let S0 : Finset (Fin (a :: xs).length × Fin (a :: xs).length) :=
      S.filter fun p ↦ p.1.val = 0
    let Spos : Finset (Fin (a :: xs).length × Fin (a :: xs).length) :=
      S.filter fun p ↦ ¬ p.1.val = 0
    have hsplit : S0.card + Spos.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (p := fun p ↦ p.1.val = 0)
    have hS0 : (Finset.univ.filter fun q : Fin xs.length ↦ decide (xs[q] < a) = true).card =
        S0.card := by
      refine Finset.card_bij (fun q _ ↦ (0, q.succ)) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hq
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero]
        exact ⟨⟨Fin.succ_pos q, by simpa using hq⟩, trivial⟩
      · intro q₁ _ q₂ _ hEq
        exact Fin.succ_inj.mp (congrArg Prod.snd hEq)
      · intro p hp
        rcases p with ⟨i, j⟩
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨hij, hlt⟩, hi0⟩
        have hjSub : j.val - 1 < xs.length := by
          have hjLt : j.val < xs.length + 1 := j.isLt
          omega
        refine ⟨⟨j.val - 1, hjSub⟩, ?_, ?_⟩
        · have hjEq : j = (⟨j.val - 1, hjSub⟩ : Fin xs.length).succ :=
            Fin.ext (by simp; omega)
          have hiEq : i = 0 := Fin.ext hi0
          rw [hiEq, hjEq] at hlt
          simpa using hlt
        · apply Prod.ext
          · exact Fin.ext hi0.symm
          · exact Fin.ext (by simp; omega)
    have hSpos : (Finset.univ.filter fun p : Fin xs.length × Fin xs.length ↦
        p.1 < p.2 ∧ xs[p.2] < xs[p.1]).card = Spos.card := by
      refine Finset.card_bij (fun p _ ↦ (p.1.succ, p.2.succ)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Spos, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_lt_succ_iff,
          Fin.val_succ, Nat.succ_ne_zero, not_false_eq_true]
        exact ⟨⟨hp.1, by simpa using hp.2⟩, trivial⟩
      · intro p₁ _ p₂ _ hEq
        exact Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst hEq))
          (Fin.succ_inj.mp (congrArg Prod.snd hEq))
      · intro p hp
        rcases p with ⟨i, j⟩
        simp only [Spos, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨hij, hlt⟩, hi0⟩
        have hiSub : i.val - 1 < xs.length := by
          have hiLt : i.val < xs.length + 1 := i.isLt
          omega
        have hjSub : j.val - 1 < xs.length := by
          have hjLt : j.val < xs.length + 1 := j.isLt
          omega
        let i' : Fin xs.length := ⟨i.val - 1, hiSub⟩
        let j' : Fin xs.length := ⟨j.val - 1, hjSub⟩
        have hiEq : i = i'.succ := Fin.ext (by simp [i']; omega)
        have hjEq : j = j'.succ := Fin.ext (by simp [j']; omega)
        refine ⟨(i', j'), ?_, Prod.ext hiEq.symm hjEq.symm⟩
        rw [hiEq, hjEq] at hij hlt
        simpa using And.intro (Fin.succ_lt_succ_iff.mp hij) hlt
    change (Finset.univ.filter fun q : Fin xs.length ↦ decide (xs[q] < a) = true).card +
      (Finset.univ.filter fun p : Fin xs.length × Fin xs.length ↦
        p.1 < p.2 ∧ xs[p.2] < xs[p.1]).card = S.card
    omega

/-- The number of adjacent swap requests emitted by `Cslib.AdjacentSortTrace.compute` on a list
of natural keys equals its exact inversion count (`main.tex:108`). -/
theorem adjacentSortTrace_requests_length_eq_listInversionCount (xs : List ℕ) :
    (Cslib.AdjacentSortTrace.compute xs).requests.length = listInversionCount xs := by
  induction xs with
  | nil => simp [Cslib.AdjacentSortTrace.compute]
  | cons a xs ih =>
    have hcomp : Cslib.AdjacentSortTrace.compute (a :: xs) =
        Cslib.AdjacentSortTrace.insert a (Cslib.AdjacentSortTrace.compute xs) := by
      simp [Cslib.AdjacentSortTrace.compute, List.reverse_cons, List.foldl_append]
    rw [hcomp, listInversionCount_cons]
    simp only [Cslib.AdjacentSortTrace.insert, List.length_append, List.length_map,
      List.length_range, ih, (Cslib.AdjacentSortTrace.components_compute xs).1]
    have htw :
        ((xs.insertionSort (· ≤ ·)).takeWhile (fun b ↦ decide (b < a))).length =
          xs.countP (fun b ↦ decide (b < a)) := by
      have hpw : (xs.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) :=
        List.pairwise_insertionSort (· ≤ ·) xs
      have htake : ∀ l : List ℕ, l.Pairwise (· ≤ ·) →
          (l.takeWhile (fun b ↦ decide (b < a))).length = l.countP (fun b ↦ decide (b < a)) := by
        intro l hl
        induction l with
        | nil => simp
        | cons b l ihl =>
          obtain ⟨hb, hl'⟩ := List.pairwise_cons.mp hl
          by_cases hba : b < a
          · simp [hba, ihl hl']
          · have hall : ∀ c ∈ l, ¬ c < a := fun c hc ↦
              not_lt_of_ge ((le_of_not_gt hba).trans (hb c hc))
            have hzero : l.countP (fun c ↦ decide (c < a)) = 0 := by
              rw [List.countP_eq_zero]
              intro c hc
              simpa [decide_eq_true_eq] using hall c hc
            simp [hba, hzero]
      rw [htake _ hpw]
      exact (List.perm_insertionSort (· ≤ ·) xs).countP_eq (fun b ↦ decide (b < a))
    rw [htw, Nat.add_comm]

private theorem orderedInsert_countQueries_bounds {α : Type} [LinearOrder α]
    (a : α) (ys : List α) (hys : ys.Pairwise (· ≤ ·)) :
    ys.countP (fun b ↦ decide (b < a)) ≤
      (Cslib.Query.orderedInsert a ys).countQueries
        (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) ∧
    (Cslib.Query.orderedInsert a ys).countQueries
        (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) ≤
      ys.countP (fun b ↦ decide (b < a)) + 1 := by
  induction ys with
  | nil =>
    have hnil : Cslib.Query.orderedInsert a [] = pure [a] := List.orderedInsertM_nil LEQuery.ask a
    rw [hnil]
    simp
  | cons b ys ih =>
    obtain ⟨hb, hys'⟩ := List.pairwise_cons.mp hys
    have hstep : (Cslib.Query.orderedInsert a (b :: ys)).countQueries
        (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) =
        1 + if a ≤ b then 0
            else (Cslib.Query.orderedInsert a ys).countQueries
              (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) := by
      have hcons : Cslib.Query.orderedInsert a (b :: ys) =
          (do
            if ← FreeM.lift (.le a b) then return a :: b :: ys
            else return b :: (← Cslib.Query.orderedInsert a ys)) :=
        List.orderedInsertM_cons LEQuery.ask a b ys
      rw [hcons]
      simp [FreeM.countQueries_bind, FreeM.countQueries_pure, FreeM.countQueries_lift,
        LEQuery.oracleOf_le]
    rw [hstep]
    by_cases hab : a ≤ b
    · have hzero : ys.countP (fun c ↦ decide (c < a)) = 0 := by
        rw [List.countP_eq_zero]
        intro c hc
        simpa [decide_eq_true_eq] using not_lt_of_ge (hab.trans (hb c hc))
      have hba : ¬ b < a := not_lt_of_ge hab
      simp [hab, hba, hzero]
    · have hba : b < a := lt_of_not_ge hab
      obtain ⟨hlo, hhi⟩ := ih hys'
      simp only [hab, ↓reduceIte, List.countP_cons, hba, decide_true]
      omega

/-- Exact two-sided comparison bounds for `Cslib.Query.insertionSort` in terms of the list
inversion count (`main.tex:108`). -/
theorem insertionSort_countQueries_bounds {α : Type} [LinearOrder α] (xs : List α) :
    listInversionCount xs ≤
      (Cslib.Query.insertionSort xs).countQueries
        (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) ∧
    (Cslib.Query.insertionSort xs).countQueries
        (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) ≤
      listInversionCount xs + (xs.length - 1) := by
  induction xs with
  | nil =>
    have hnil : Cslib.Query.insertionSort ([] : List α) = pure [] :=
      List.insertionSortM_nil LEQuery.ask
    rw [hnil]
    simp
  | cons a xs ih =>
    have hq : (Cslib.Query.insertionSort (a :: xs)).countQueries
        (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) =
        (Cslib.Query.insertionSort xs).countQueries
          (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) +
        (Cslib.Query.orderedInsert a (xs.insertionSort (· ≤ ·))).countQueries
          (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) := by
      have hcons : Cslib.Query.insertionSort (a :: xs) =
          (Cslib.Query.insertionSort xs >>= Cslib.Query.orderedInsert a) :=
        List.insertionSortM_cons LEQuery.ask a xs
      have h1 : (Cslib.Query.insertionSort (a :: xs)).countQueries
          (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) =
          (Cslib.Query.insertionSort xs).countQueries
            (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) +
          (Cslib.Query.orderedInsert a ((Cslib.Query.insertionSort xs).eval
            (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)))).countQueries
            (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) := by
        rw [hcons, FreeM.countQueries_bind]
      rw [h1, eval_insertionSort]
      simp [LEQuery.oracleOf_le]
    rw [hq, listInversionCount_cons]
    cases xs with
    | nil =>
      have hnil1 : Cslib.Query.insertionSort ([] : List α) = pure [] :=
        List.insertionSortM_nil LEQuery.ask
      have hnil2 : Cslib.Query.orderedInsert a [] = pure [a] :=
        List.orderedInsertM_nil LEQuery.ask a
      rw [hnil1, List.insertionSort_nil, hnil2]
      simp
    | cons b ys =>
      have hpw := List.pairwise_insertionSort (· ≤ ·) (b :: ys)
      have hperm := List.perm_insertionSort (· ≤ ·) (b :: ys)
      obtain ⟨hlo, hhi⟩ := orderedInsert_countQueries_bounds a _ hpw
      rw [hperm.countP_eq (fun c ↦ decide (c < a))] at hlo hhi
      simp only [List.length_cons] at ih ⊢
      omega

/-- Exact comparison bounds for a single gap-`k` pass in terms of `gapPassExchanges`
(`main.tex:108`). -/
theorem gapPassQ_countQueries_bounds {N : ℕ} {α : Type} [LinearOrder α]
    (k : ℕ) (A : Fin N → α) :
    gapPassExchanges k A ≤
      (gapPassQ k (List.ofFn A)).countQueries
        (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) ∧
    (gapPassQ k (List.ofFn A)).countQueries
        (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) ≤
      gapPassExchanges k A + N := by
  by_cases hk : 0 < k
  · rw [gapPassQ_of_pos hk, gapPassExchanges_of_pos hk]
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero,
      countQueries_sortSubarraysQ]
    have hsum :
        ((allKSubarrays k (List.ofFn A)).map
          (fun s ↦ (Cslib.Query.insertionSort s).countQueries
            (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)))).sum =
        ∑ r ∈ Finset.range k,
          (Cslib.Query.insertionSort (kSubarray A k r)).countQueries
            (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) := by
      change ((List.ofFn fun r : Fin k ↦
          kSubarray (fun i : Fin (List.ofFn A).length ↦ (List.ofFn A)[i]) k r.val).map
          (fun s ↦ (Cslib.Query.insertionSort s).countQueries
            (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)))).sum = _
      rw [List.map_ofFn, List.sum_ofFn]
      dsimp only [Function.comp_def]
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ (Cslib.Query.insertionSort
        (kSubarray (fun i : Fin (List.ofFn A).length ↦ (List.ofFn A)[i]) k r)).countQueries
        (LEQuery.oracleOf fun x y ↦ decide (x ≤ y))) k]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsub : kSubarray (fun i : Fin (List.ofFn A).length ↦ (List.ofFn A)[i]) k r =
          kSubarray A k r := by
        refine List.ext_getElem (by simp) ?_
        intro q hq₁ hq₂
        simp
      rw [hsub]
    rw [hsum]
    have hlenSum : ∑ r ∈ Finset.range k, (kSubarray A k r).length = N := by
      have h1 : (∑ r : Fin k, (kSubarray A k r.val).length) = N := by
        simp_rw [length_kSubarray]
        have hcard := Fintype.card_congr (residueEquiv (N := N) hk)
        simpa [Fintype.card_sigma] using hcard.symm
      rw [← Fin.sum_univ_eq_sum_range]
      exact h1
    constructor
    · refine Finset.sum_le_sum fun r _ ↦ (insertionSort_countQueries_bounds _).1
    · calc
        ∑ r ∈ Finset.range k,
            (Cslib.Query.insertionSort (kSubarray A k r)).countQueries
              (LEQuery.oracleOf fun x y ↦ decide (x ≤ y))
          ≤ ∑ r ∈ Finset.range k,
              (listInversionCount (kSubarray A k r) + (kSubarray A k r).length) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hhi := (insertionSort_countQueries_bounds (kSubarray A k r)).2
            omega
        _ = (∑ r ∈ Finset.range k, listInversionCount (kSubarray A k r)) +
              ∑ r ∈ Finset.range k, (kSubarray A k r).length := Finset.sum_add_distrib
        _ = (∑ r ∈ Finset.range k, listInversionCount (kSubarray A k r)) + N := by
            rw [hlenSum]
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [FreeM.countQueries_pure]

/-- Descending Shellsort comparison count is sandwiched between `shellsortDescExchanges` and
`shellsortDescExchanges + ks.length * N`. -/
theorem shellsortDescQ_countQueries_bounds {N : ℕ} {α : Type} [LinearOrder α]
    (ks : List ℕ) (A : Fin N → α) :
    shellsortDescExchanges ks A ≤
      (shellsortDescQ ks (List.ofFn A)).countQueries
        (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) ∧
    (shellsortDescQ ks (List.ofFn A)).countQueries
        (LEQuery.oracleOf fun x y ↦ decide (x ≤ y)) ≤
      shellsortDescExchanges ks A + ks.length * N := by
  induction ks generalizing A with
  | nil => simp [FreeM.countQueries_pure]
  | cons k ks ih =>
    simp only [shellsortDescQ_cons, shellsortDescExchanges_cons, FreeM.countQueries_bind,
      eval_gapPassQ_ofFn, List.length_cons]
    have hpass : gapPassRel (fun a b ↦ (LEQuery.oracleOf (fun x y ↦ decide (x ≤ y)) (.le a b)) =
        true) k A = gapPass k A := by
      rw [gapPass_eq_rel]
      exact gapPassRel_congr (fun a b ↦ by simp [LEQuery.oracleOf_le]) k A
    rw [hpass]
    obtain ⟨h1, h2⟩ := gapPassQ_countQueries_bounds k A
    obtain ⟨h3, h4⟩ := ih (gapPass k A)
    have hmul : (ks.length + 1) * N = N + ks.length * N := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

/-- Full Shellsort comparison count is always at least `shellsortExchanges` and at most
`shellsortExchanges + gaps.length * N` (`main.tex:108`). -/
theorem shellsortComparisons_bounds {N : ℕ} {α : Type} [LinearOrder α]
    (gaps : List ℕ) (A : Fin N → α) :
    shellsortExchanges gaps A ≤ shellsortComparisons gaps A ∧
    shellsortComparisons gaps A ≤ shellsortExchanges gaps A + gaps.length * N := by
  rw [shellsortExchanges_eq_desc, shellsortComparisons_eq_descQ]
  simpa [List.length_reverse] using shellsortDescQ_countQueries_bounds gaps.reverse A

end Papers.arxiv_2301_00316
