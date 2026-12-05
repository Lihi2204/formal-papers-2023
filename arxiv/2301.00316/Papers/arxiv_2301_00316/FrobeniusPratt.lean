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

public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.FrobeniusNumber
public import Papers.arxiv_2301_00316.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2301_00316.Shellsort

/-!
# Frobenius Inversion Bounds and Pratt-23 Worst-Case Complexity

This module formalizes the theoretical Shellsort background in Section 2 of Oscar Skean,
Richard Ehrenborg, and Jerzy W. Jaromczyk, *"Optimization Perspectives on Shellsort"*
(`arXiv:2301.00316`, `main.tex:99-102, 130`):

* Additive closure of `k`-sortedness (`isKSorted_of_mem_addSubmonoid_closure`).
* **Frobenius bound on remaining inversions** (`inversion_span_le_frobeniusNumber`) using
  Mathlib's `FrobeniusNumber`, paired with a **sharpness witness**
  (`exists_inversion_span_eq_frobeniusNumber`) showing the Frobenius number is attained.
* Inversion bound `≤ N / 2` for `2`- and `3`-sorted arrays
  (`frobeniusNumber_two_three`, `inversions_le_half_of_two_three_sorted`).
* Characterization of `pratt23Set` via Mathlib's `Nat.smoothNumbers 4`, validity and initial
  terms of `pratt23Gaps`, and **Pratt's `O(N log² N)` worst-case exchange and comparison
  bounds** (`pratt23_exchanges_le`, `pratt23_comparisons_le`).
-/

public section

namespace Papers.arxiv_2301_00316

/-! ## Additive closure and the Frobenius inversion-span theorem (`main.tex:101-102`) -/

/-- Every array is `0`-sorted. -/
theorem isKSorted_zero {N : ℕ} {α : Type*} [Preorder α] (A : Fin N → α) :
    IsKSorted 0 A := by
  intro i _
  exact le_rfl

/-- Every array of length `N` is vacuously `k`-sorted for any `k ≥ N`. -/
theorem isKSorted_of_le_gap {N k : ℕ} {α : Type*} [Preorder α] (hk : N ≤ k) (A : Fin N → α) :
    IsKSorted k A := by
  intro i hi
  omega

/-- If an array is both `d₁`-sorted and `d₂`-sorted, then it is `(d₁ + d₂)`-sorted. -/
theorem isKSorted_add {N d₁ d₂ : ℕ} {α : Type*} [Preorder α] {A : Fin N → α}
    (h₁ : IsKSorted d₁ A) (h₂ : IsKSorted d₂ A) :
    IsKSorted (d₁ + d₂) A := by
  intro i hi
  have hstep₁ : A ⟨i, by omega⟩ ≤ A ⟨i + d₁, by omega⟩ := h₁ i (by omega)
  have hstep₂ : A ⟨i + d₁, by omega⟩ ≤ A ⟨i + (d₁ + d₂), hi⟩ := by
    have heq : (⟨i + d₁ + d₂, by omega⟩ : Fin N) = ⟨i + (d₁ + d₂), hi⟩ := Fin.ext (by dsimp; omega)
    rw [← heq]
    exact h₂ (i + d₁) (by omega)
  exact hstep₁.trans hstep₂

/-- If an array is `u`-sorted for every gap `u ∈ S`, then it is `d`-sorted for every
nonnegative integer combination `d ∈ AddSubmonoid.closure S` (`main.tex:101-102`). -/
theorem isKSorted_of_mem_addSubmonoid_closure {N : ℕ} {α : Type*} [Preorder α]
    {S : Set ℕ} {A : Fin N → α} (hA : ∀ u ∈ S, IsKSorted u A)
    {d : ℕ} (hd : d ∈ AddSubmonoid.closure S) :
    IsKSorted d A := by
  refine AddSubmonoid.closure_induction (motive := fun n _ ↦ IsKSorted n A) ?_ ?_ ?_ hd
  · exact fun u hu ↦ hA u hu
  · exact isKSorted_zero A
  · exact fun _ _ _ _ hx hy ↦ isKSorted_add hx hy

/-- **Frobenius inversion-span bound** (`main.tex:101-102`): if `g` is the Frobenius number of
a gap set `S` and an array `A` is `u`-sorted for every `u ∈ S`, then every remaining inversion
`(i, j)` in `A` satisfies `j - i ≤ g`. -/
theorem inversion_span_le_frobeniusNumber {N : ℕ} {α : Type*} [LinearOrder α]
    {g : ℕ} {S : Set ℕ} (hg : FrobeniusNumber g S)
    {A : Fin N → α} (hA : ∀ u ∈ S, IsKSorted u A)
    {i j : Fin N} (hij : i < j) (hinv : A j < A i) :
    j.val - i.val ≤ g := by
  by_contra hgt
  have hmem : j.val - i.val ∈ AddSubmonoid.closure S :=
    (frobeniusNumber_iff.mp hg).2 (j.val - i.val) (Nat.lt_of_not_ge hgt)
  have hsorted : IsKSorted (j.val - i.val) A :=
    isKSorted_of_mem_addSubmonoid_closure hA hmem
  have hle : A ⟨i.val, i.isLt⟩ ≤ A ⟨i.val + (j.val - i.val), by omega⟩ :=
    hsorted i.val (by omega)
  have hjEq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
  rw [hjEq] at hle
  exact not_lt_of_ge hle hinv

/-- **Sharpness of the Frobenius bound** (`main.tex:101-102`): whenever `FrobeniusNumber g S`
and `g < N`, there exists an array `A : Fin N → ℕ` that is `u`-sorted for all `u ∈ S` and
retains an inversion `(i, j)` of exact span `j - i = g`. -/
theorem exists_inversion_span_eq_frobeniusNumber {N g : ℕ} {S : Set ℕ}
    (hg : FrobeniusNumber g S) (hgN : g < N) :
    ∃ (A : Fin N → ℕ) (i j : Fin N),
      (∀ u ∈ S, IsKSorted u A) ∧ i < j ∧ A j < A i ∧ j.val - i.val = g := by
  classical
  let A : Fin N → ℕ := fun x ↦ if x.val ∈ AddSubmonoid.closure S then 1 else 0
  have hnotMem : g ∉ AddSubmonoid.closure S := (frobeniusNumber_iff.mp hg).1
  have hgPos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    subst hg0
    exact hnotMem (zero_mem _)
  refine ⟨A, ⟨0, by omega⟩, ⟨g, hgN⟩, ?_, by simp [hgPos], ?_, by simp⟩
  · intro u hu x hx
    dsimp only [A]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (AddSubmonoid.add_mem _ h1 (AddSubmonoid.subset_closure hu)) h2
    · exact Nat.zero_le 1
    · exact le_rfl
  · dsimp only [A]
    simp [zero_mem, hnotMem]

/-! ## `2`- and `3`-sorted arrays (`main.tex:101`) -/

/-- The Frobenius number of `{2, 3}` is `1`. -/
theorem frobeniusNumber_two_three : FrobeniusNumber 1 ({2, 3} : Set ℕ) := by
  simpa using frobeniusNumber_pair (m := 2) (n := 3) (by decide) (by omega) (by omega)

/-- In a `2`- and `3`-sorted array, every inversion is an adjacent pair `(i, i + 1)`
(`main.tex:101`). -/
theorem inversion_adjacent_of_two_three_sorted {N : ℕ} {α : Type*} [LinearOrder α]
    {A : Fin N → α} (h2 : IsKSorted 2 A) (h3 : IsKSorted 3 A)
    {i j : Fin N} (hij : i < j) (hinv : A j < A i) :
    j.val = i.val + 1 := by
  have hS : ∀ u ∈ ({2, 3} : Set ℕ), IsKSorted u A := by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu'
    · exact h2
    · rcases Set.mem_singleton_iff.mp hu' with rfl
      exact h3
  have hspan := inversion_span_le_frobeniusNumber frobeniusNumber_two_three hS hij hinv
  omega

/-- A `2`- and `3`-sorted array of length `N` has at most `N / 2` inversions (`main.tex:101`). -/
theorem inversions_le_half_of_two_three_sorted {N : ℕ} {α : Type*} [LinearOrder α]
    {A : Fin N → α} (h2 : IsKSorted 2 A) (h3 : IsKSorted 3 A) :
    arrayInversionCount A ≤ N / 2 := by
  classical
  let invSet : Finset ℕ :=
    (Finset.range N).filter fun i ↦ ∃ hi : i + 1 < N, A ⟨i + 1, hi⟩ < A ⟨i, by omega⟩
  have hcardEq : arrayInversionCount A = invSet.card := by
    rw [arrayInversionCount_eq_listInversionCount, listInversionCount_eq_card]
    refine Finset.card_bij (fun p _ ↦ p.1.val) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hlt, hinv⟩
      have hlen : (List.ofFn A).length = N := List.length_ofFn
      let i : Fin N := ⟨p.1.val, by omega⟩
      let j : Fin N := ⟨p.2.val, by omega⟩
      have hij : i < j := hlt
      have hAinv : A j < A i := by simpa [i, j] using hinv
      have hadj : j.val = i.val + 1 := inversion_adjacent_of_two_three_sorted h2 h3 hij hAinv
      simp only [invSet, Finset.mem_filter, Finset.mem_range]
      refine ⟨i.isLt, by omega, ?_⟩
      have hjEq : (⟨p.1.val + 1, by omega⟩ : Fin N) = j := Fin.ext hadj.symm
      rw [hjEq]
      exact hAinv
    · intro p₁ hp₁ p₂ hp₂ hfst
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hlen : (List.ofFn A).length = N := List.length_ofFn
      have hadj₁ : p₁.2.val = p₁.1.val + 1 :=
        inversion_adjacent_of_two_three_sorted h2 h3
          (i := ⟨p₁.1.val, by omega⟩) (j := ⟨p₁.2.val, by omega⟩) hp₁.1 (by simpa using hp₁.2)
      have hadj₂ : p₂.2.val = p₂.1.val + 1 :=
        inversion_adjacent_of_two_three_sorted h2 h3
          (i := ⟨p₂.1.val, by omega⟩) (j := ⟨p₂.2.val, by omega⟩) hp₂.1 (by simpa using hp₂.2)
      exact Prod.ext (Fin.ext hfst) (Fin.ext (by omega))
    · intro i hi
      simp only [invSet, Finset.mem_filter, Finset.mem_range] at hi
      rcases hi with ⟨hiN, hi1N, hAinv⟩
      have hlen : (List.ofFn A).length = N := List.length_ofFn
      refine ⟨(⟨i, by omega⟩, ⟨i + 1, by omega⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simp, by simpa using hAinv⟩
  let shifted : Finset ℕ := invSet.image (· + 1)
  have hsub₁ : invSet ⊆ Finset.range N := Finset.filter_subset _ _
  have hsub₂ : shifted ⊆ Finset.range N := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases (Finset.mem_filter.mp hi).2 with ⟨hi1N, _⟩
    exact Finset.mem_range.mpr hi1N
  have hdisj : Disjoint invSet shifted := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₂ with ⟨y, hy, rfl⟩
    rcases (Finset.mem_filter.mp hy).2 with ⟨hy1, hAy⟩
    rcases (Finset.mem_filter.mp hx₁).2 with ⟨hy2, hAy1⟩
    have hle : A ⟨y, by omega⟩ ≤ A ⟨y + 2, by omega⟩ := h2 y (by omega)
    have hlt : A ⟨y + 2, by omega⟩ < A ⟨y, by omega⟩ := by
      have hEq : (⟨y + 1 + 1, hy2⟩ : Fin N) = ⟨y + 2, by omega⟩ := Fin.ext rfl
      rw [← hEq]
      exact lt_trans hAy1 hAy
    exact not_lt_of_ge hle hlt
  have hcardShifted : shifted.card = invSet.card :=
    Finset.card_image_of_injective invSet Nat.succ_injective
  have hunion : (invSet ∪ shifted).card ≤ N := by
    have hsub := Finset.union_subset hsub₁ hsub₂
    simpa using Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcardShifted] at hunion
  rw [hcardEq]
  omega

/-- If an array is `(2 * h)`-sorted and `(3 * h)`-sorted for `0 < h`, then a gap-`h` pass
performs at most `N / 2` exchanges (`main.tex:99, 101`). -/
theorem gapPassExchanges_le_half_of_two_three_mul_sorted {N h : ℕ} {α : Type*} [LinearOrder α]
    (hh : 0 < h) {A : Fin N → α} (h2 : IsKSorted (2 * h) A) (h3 : IsKSorted (3 * h) A) :
    gapPassExchanges h A ≤ N / 2 := by
  rw [gapPassExchanges_of_pos hh]
  have hsubBound : ∀ r ∈ Finset.range h,
      2 * listInversionCount (kSubarray A h r) ≤ residueLen N h r := by
    intro r _
    let L := residueLen N h r
    let B : Fin L → α := fun q ↦ A ⟨r + q.val * h, add_mul_lt_of_lt_residueLen q.isLt⟩
    have hB2 : IsKSorted 2 B := by
      intro q hq
      have hstep := h2 (r + q * h) (by
        have hlt := add_mul_lt_of_lt_residueLen hq
        have heq : r + (q + 2) * h = r + q * h + 2 * h := by ring
        omega)
      have heq : (⟨r + q * h + 2 * h, by
          have hlt := add_mul_lt_of_lt_residueLen hq
          have : r + (q + 2) * h = r + q * h + 2 * h := by ring
          omega⟩ : Fin N) =
        ⟨r + (q + 2) * h, add_mul_lt_of_lt_residueLen hq⟩ := Fin.ext (by ring)
      simpa [B, heq] using hstep
    have hB3 : IsKSorted 3 B := by
      intro q hq
      have hstep := h3 (r + q * h) (by
        have hlt := add_mul_lt_of_lt_residueLen hq
        have heq : r + (q + 3) * h = r + q * h + 3 * h := by ring
        omega)
      have heq : (⟨r + q * h + 3 * h, by
          have hlt := add_mul_lt_of_lt_residueLen hq
          have : r + (q + 3) * h = r + q * h + 3 * h := by ring
          omega⟩ : Fin N) =
        ⟨r + (q + 3) * h, add_mul_lt_of_lt_residueLen hq⟩ := Fin.ext (by ring)
      simpa [B, heq] using hstep
    have hinv := inversions_le_half_of_two_three_sorted hB2 hB3
    have hsubEq : kSubarray A h r = List.ofFn B :=
      List.ext_getElem (by simp [L]) (fun q _ _ ↦ by simp [B])
    rw [hsubEq]
    change 2 * arrayInversionCount B ≤ L
    omega
  have hsumLen : ∑ r ∈ Finset.range h, residueLen N h r = N := by
    let e : Fin N ≃ (r : Fin h) × Fin (residueLen N h r.val) :=
      { toFun := fun i ↦ ⟨⟨i.val % h, Nat.mod_lt _ hh⟩, ⟨i.val / h, div_lt_residueLen hh i⟩⟩
        invFun := fun p ↦ ⟨p.1.val + p.2.val * h, add_mul_lt_of_lt_residueLen p.2.isLt⟩
        left_inv := fun i ↦ Fin.ext (by
          dsimp
          simpa [Nat.mul_comm] using Nat.mod_add_div i.val h)
        right_inv := fun ⟨⟨r, hr⟩, ⟨q, hq⟩⟩ ↦ by
          have hmod : (r + q * h) % h = r := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
          have hdiv : (r + q * h) / h = q := by
            rw [Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hr, Nat.zero_add]
          refine Sigma.ext (Fin.ext hmod) ?_
          exact (Fin.heq_ext_iff (congrArg (residueLen N h) hmod)).mpr hdiv }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_sigma] at hcard
    simp only [Fintype.card_fin] at hcard
    rw [← Fin.sum_univ_eq_sum_range]
    exact hcard.symm
  have h2sum :
      2 * ∑ r ∈ Finset.range h, listInversionCount (kSubarray A h r) ≤ N := by
    calc
      2 * ∑ r ∈ Finset.range h, listInversionCount (kSubarray A h r)
        = ∑ r ∈ Finset.range h, 2 * listInversionCount (kSubarray A h r) := Finset.mul_sum ..
      _ ≤ ∑ r ∈ Finset.range h, residueLen N h r := Finset.sum_le_sum hsubBound
      _ = N := hsumLen
  omega

/-! ## Pratt-23 smooth-number characterization and `O(N log² N)` complexity (`main.tex:99, 130`) -/

/-- A natural number belongs to Mathlib's `Nat.smoothNumbers 4` iff it has the form
`2 ^ p * 3 ^ q` (`table:masterlist`, `main.tex:130`). -/
theorem mem_smoothNumbers_four_iff_pratt23Set {n : ℕ} :
    n ∈ Nat.smoothNumbers 4 ↔ n ∈ pratt23Set := by
  constructor
  · intro hn
    let h3 := (Nat.equivProdNatSmoothNumbers Nat.prime_three).symm ⟨n, hn⟩
    have h3eq : 3 ^ h3.1 * (h3.2 : ℕ) = n := by
      have hval : (Nat.equivProdNatSmoothNumbers Nat.prime_three h3 : ℕ) = n :=
        congrArg Subtype.val
          ((Nat.equivProdNatSmoothNumbers Nat.prime_three).apply_symm_apply ⟨n, hn⟩)
      rw [Nat.equivProdNatSmoothNumbers_apply'] at hval
      exact hval
    let h2 := (Nat.equivProdNatSmoothNumbers Nat.prime_two).symm h3.2
    have h2eq : 2 ^ h2.1 * (h2.2 : ℕ) = (h3.2 : ℕ) := by
      have hval : (Nat.equivProdNatSmoothNumbers Nat.prime_two h2 : ℕ) = (h3.2 : ℕ) :=
        congrArg Subtype.val ((Nat.equivProdNatSmoothNumbers Nat.prime_two).apply_symm_apply h3.2)
      rw [Nat.equivProdNatSmoothNumbers_apply'] at hval
      exact hval
    have h1 : (h2.2 : ℕ) = 1 := by
      have hsm2 : Nat.smoothNumbers 2 = {1} := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.smoothNumbers_succ (by decide),
          Nat.smoothNumbers_one]
      have hmem : (h2.2 : ℕ) ∈ ({1} : Set ℕ) := hsm2 ▸ h2.2.property
      exact Set.mem_singleton_iff.mp hmem
    refine ⟨h2.1, h3.1, ?_⟩
    rw [← h3eq, ← h2eq, h1, mul_one, mul_comm]
  · rintro ⟨p, q, rfl⟩
    have hpow : ∀ b : ℕ, 0 < b → b < 4 → ∀ e : ℕ, b ^ e ∈ Nat.smoothNumbers 4 := by
      intro b hbpos hblt e
      induction e with
      | zero =>
        rw [pow_zero]
        exact Nat.mem_smoothNumbers_of_lt Nat.zero_lt_one (by decide)
      | succ e ih =>
        rw [pow_succ]
        exact Nat.mul_mem_smoothNumbers ih (Nat.mem_smoothNumbers_of_lt hbpos hblt)
    exact Nat.mul_mem_smoothNumbers (hpow 2 (by decide) (by decide) p)
      (hpow 3 (by decide) (by decide) q)

/-- Membership characterization for `pratt23Gaps N`. -/
theorem mem_pratt23Gaps_iff {N k : ℕ} :
    k ∈ pratt23Gaps N ↔ k ≤ N - 1 ∧ k ∈ pratt23Set := by
  rw [pratt23Gaps_eq_sort, Finset.mem_sort, Nat.mem_smoothNumbersUpTo,
    mem_smoothNumbers_four_iff_pratt23Set]

/-- `pratt23Gaps N` is a valid Shellsort gap sequence for every `N ≥ 2` (`main.tex:99, 130`). -/
theorem pratt23Gaps_valid {N : ℕ} (hN : 2 ≤ N) :
    IsValidGapSequence N (pratt23Gaps N) := by
  have hpair : (pratt23Gaps N).Pairwise (· < ·) := by
    have hlt := Finset.sortedLT_sort (Nat.smoothNumbersUpTo (N - 1) 4)
    rw [pratt23Gaps_eq_sort]
    exact hlt.pairwise
  have h1mem : 1 ∈ pratt23Gaps N := by
    rw [mem_pratt23Gaps_iff]
    exact ⟨by omega, ⟨0, 0, by norm_num⟩⟩
  have hpos : ∀ k ∈ pratt23Gaps N, 1 ≤ k := by
    intro k hk
    rcases (mem_pratt23Gaps_iff.mp hk).2 with ⟨p, q, rfl⟩
    exact Nat.mul_pos (pow_pos (by decide) p) (pow_pos (by decide) q)
  have hhead : (pratt23Gaps N).head? = some 1 := by
    rcases hlist : pratt23Gaps N with _ | ⟨g, gs⟩
    · rw [hlist] at h1mem
      simp at h1mem
    · simp only [List.head?_cons, Option.some.injEq]
      rw [hlist] at hpair h1mem hpos
      have hg1 : 1 ≤ g := hpos g List.mem_cons_self
      rcases List.mem_cons.mp h1mem with h | h
      · exact h.symm
      · have hlt := (List.pairwise_cons.mp hpair).1 1 h
        omega
  refine ⟨hhead, hpair, ?_⟩
  intro k hk
  have hle := (mem_pratt23Gaps_iff.mp hk).1
  omega

/-- Exact initial terms of Pratt-23 below `10` match Table 1 (`table:masterlist`,
`main.tex:130`): `[1, 2, 3, 4, 6, 8, 9]`. -/
theorem pratt23Gaps_ten : pratt23Gaps 10 = [1, 2, 3, 4, 6, 8, 9] := by
  have hset : Nat.smoothNumbersUpTo 9 4 = {1, 2, 3, 4, 6, 8, 9} := by
    ext k
    rw [Nat.mem_smoothNumbersUpTo, mem_smoothNumbers_four_iff_pratt23Set]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, p, q, rfl⟩
      have hp : p ≤ 3 := by
        by_contra h
        have h16 : 16 ≤ 2 ^ p :=
          calc (16 : ℕ) = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
        have hq1 : 1 ≤ 3 ^ q := Nat.one_le_pow q 3 (by decide)
        nlinarith
      have hq : q ≤ 2 := by
        by_contra h
        have h27 : 27 ≤ 3 ^ q :=
          calc (27 : ℕ) = 3 ^ 3 := by norm_num
            _ ≤ 3 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
        have hp1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
        nlinarith
      interval_cases p <;> interval_cases q <;> omega
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨by decide, 0, 0, by norm_num⟩
      · exact ⟨by decide, 1, 0, by norm_num⟩
      · exact ⟨by decide, 0, 1, by norm_num⟩
      · exact ⟨by decide, 2, 0, by norm_num⟩
      · exact ⟨by decide, 1, 1, by norm_num⟩
      · exact ⟨by decide, 3, 0, by norm_num⟩
      · exact ⟨by decide, 0, 2, by norm_num⟩
  rw [pratt23Gaps_eq_sort, show (10 - 1 : ℕ) = 9 from rfl, hset]
  refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ (· ≤ ·)) (by decide) ?_
  rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)]
  intro x
  simp only [Finset.mem_sort, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
    List.not_mem_nil, or_false]

/-- The number of Pratt-23 gaps `< N` is at most `(⌊log₂ N⌋ + 1) · (⌊log₃ N⌋ + 1)`
(`main.tex:99`). -/
theorem pratt23Gaps_length_le (N : ℕ) :
    (pratt23Gaps N).length ≤ (Nat.log 2 N + 1) * (Nat.log 3 N + 1) := by
  rw [pratt23Gaps_eq_sort, Finset.length_sort]
  let box := Finset.range (Nat.log 2 N + 1) ×ˢ Finset.range (Nat.log 3 N + 1)
  have hsub : Nat.smoothNumbersUpTo (N - 1) 4 ⊆ box.image (fun pq ↦ 2 ^ pq.1 * 3 ^ pq.2) := by
    intro n hn
    rw [Nat.mem_smoothNumbersUpTo, mem_smoothNumbers_four_iff_pratt23Set] at hn
    rcases hn with ⟨hnLe, p, q, rfl⟩
    have hpos : 0 < 2 ^ p * 3 ^ q := Nat.mul_pos (pow_pos (by decide) p) (pow_pos (by decide) q)
    have hleN : 2 ^ p * 3 ^ q ≤ N := by omega
    have hpLe : 2 ^ p ≤ N :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) q)) hleN
    have hqLe : 3 ^ q ≤ N :=
      le_trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) p)) hleN
    have hpLog : p ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hpLe
    have hqLog : q ≤ Nat.log 3 N := Nat.le_log_of_pow_le (by decide) hqLe
    refine Finset.mem_image.mpr ⟨(p, q), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  calc
    (Nat.smoothNumbersUpTo (N - 1) 4).card
      ≤ (box.image (fun pq ↦ 2 ^ pq.1 * 3 ^ pq.2)).card := Finset.card_le_card hsub
    _ ≤ box.card := Finset.card_image_le
    _ = (Nat.log 2 N + 1) * (Nat.log 3 N + 1) := by simp [box]

private theorem pratt23Desc_exchanges_le {N : ℕ} {α : Type*} [LinearOrder α]
    (ks : List ℕ) (hdec : ks.Pairwise (· > ·)) (hmem : ∀ k ∈ ks, k ∈ pratt23Set)
    (A : Fin N → α) (hinv : ∀ g ∈ pratt23Set, g < N → g ∉ ks → IsKSorted g A) :
    shellsortDescExchanges ks A ≤ ks.length * (N / 2) := by
  induction ks generalizing A with
  | nil => simp
  | cons k ks ih =>
    rw [shellsortDescExchanges_cons, List.length_cons]
    obtain ⟨hkgt, hksDec⟩ := List.pairwise_cons.mp hdec
    have hkSet : k ∈ pratt23Set := hmem k List.mem_cons_self
    rcases hkSet with ⟨p, q, rfl⟩
    have hkPos : 0 < 2 ^ p * 3 ^ q :=
      Nat.mul_pos (pow_pos (by decide) p) (pow_pos (by decide) q)
    have h2kSet : 2 * (2 ^ p * 3 ^ q) ∈ pratt23Set :=
      ⟨p + 1, q, by rw [pow_succ']; ring⟩
    have h3kSet : 3 * (2 ^ p * 3 ^ q) ∈ pratt23Set :=
      ⟨p, q + 1, by rw [pow_succ']; ring⟩
    have h2kNotMem : 2 * (2 ^ p * 3 ^ q) ∉ (2 ^ p * 3 ^ q) :: ks := by
      intro hm
      rcases List.mem_cons.mp hm with hEq | hIn
      · omega
      · have hlt := hkgt _ hIn
        omega
    have h3kNotMem : 3 * (2 ^ p * 3 ^ q) ∉ (2 ^ p * 3 ^ q) :: ks := by
      intro hm
      rcases List.mem_cons.mp hm with hEq | hIn
      · omega
      · have hlt := hkgt _ hIn
        omega
    have h2sorted : IsKSorted (2 * (2 ^ p * 3 ^ q)) A := by
      by_cases hlt : 2 * (2 ^ p * 3 ^ q) < N
      · exact hinv _ h2kSet hlt h2kNotMem
      · exact isKSorted_of_le_gap (Nat.le_of_not_lt hlt) A
    have h3sorted : IsKSorted (3 * (2 ^ p * 3 ^ q)) A := by
      by_cases hlt : 3 * (2 ^ p * 3 ^ q) < N
      · exact hinv _ h3kSet hlt h3kNotMem
      · exact isKSorted_of_le_gap (Nat.le_of_not_lt hlt) A
    have hstep : gapPassExchanges (2 ^ p * 3 ^ q) A ≤ N / 2 :=
      gapPassExchanges_le_half_of_two_three_mul_sorted hkPos h2sorted h3sorted
    have hinvNext : ∀ g ∈ pratt23Set, g < N → g ∉ ks →
        IsKSorted g (gapPass (2 ^ p * 3 ^ q) A) := by
      intro g hg hgN hgNotKs
      by_cases hgk : g = 2 ^ p * 3 ^ q
      · subst hgk
        exact isKSorted_gapPass hkPos A
      · have hgNotCons : g ∉ (2 ^ p * 3 ^ q) :: ks := by
          simp [hgk, hgNotKs]
        exact isKSorted_gapPass_of_isKSorted hkPos (hinv g hg hgN hgNotCons)
    have htail := ih hksDec (fun m hm ↦ hmem m (List.mem_cons_of_mem _ hm))
      (gapPass (2 ^ p * 3 ^ q) A) hinvNext
    have hmul : (ks.length + 1) * (N / 2) = N / 2 + ks.length * (N / 2) := by ring
    omega

/-- **Pratt's worst-case exchange bound** (`main.tex:99`): Shellsort with the Pratt-23 gap
sequence performs at most `(N / 2) · (⌊log₂ N⌋ + 1) · (⌊log₃ N⌋ + 1)` exchanges on any array
of length `N`. -/
theorem pratt23_exchanges_le {N : ℕ} {α : Type*} [LinearOrder α] (A : Fin N → α) :
    shellsortExchanges (pratt23Gaps N) A ≤
      (N / 2) * ((Nat.log 2 N + 1) * (Nat.log 3 N + 1)) := by
  have hdec : (pratt23Gaps N).reverse.Pairwise (· > ·) := by
    have hlt := (Finset.sortedLT_sort (Nat.smoothNumbersUpTo (N - 1) 4)).pairwise
    rw [pratt23Gaps_eq_sort, List.pairwise_reverse]
    exact hlt
  have hmem : ∀ k ∈ (pratt23Gaps N).reverse, k ∈ pratt23Set := by
    intro k hk
    exact (mem_pratt23Gaps_iff.mp (List.mem_reverse.mp hk)).2
  have hinv : ∀ g ∈ pratt23Set, g < N → g ∉ (pratt23Gaps N).reverse → IsKSorted g A := by
    intro g hg hgN hgNot
    exfalso
    apply hgNot
    rw [List.mem_reverse, mem_pratt23Gaps_iff]
    exact ⟨by omega, hg⟩
  have h1 := pratt23Desc_exchanges_le (pratt23Gaps N).reverse hdec hmem A hinv
  have hlen : (pratt23Gaps N).reverse.length ≤ (Nat.log 2 N + 1) * (Nat.log 3 N + 1) := by
    simpa using pratt23Gaps_length_le N
  calc
    shellsortExchanges (pratt23Gaps N) A
      ≤ (pratt23Gaps N).reverse.length * (N / 2) := h1
    _ ≤ ((Nat.log 2 N + 1) * (Nat.log 3 N + 1)) * (N / 2) := Nat.mul_le_mul_right _ hlen
    _ = (N / 2) * ((Nat.log 2 N + 1) * (Nat.log 3 N + 1)) := Nat.mul_comm _ _

/-- **Pratt's worst-case comparison bound** (`main.tex:99, 108`): Shellsort with the Pratt-23
gap sequence performs at most `(N / 2 + N) · (⌊log₂ N⌋ + 1) · (⌊log₃ N⌋ + 1)` comparisons on
any array of length `N`. -/
theorem pratt23_comparisons_le {N : ℕ} {α : Type} [LinearOrder α] (A : Fin N → α) :
    shellsortComparisons (pratt23Gaps N) A ≤
      (N / 2 + N) * ((Nat.log 2 N + 1) * (Nat.log 3 N + 1)) := by
  have hcomp := (shellsortComparisons_bounds (pratt23Gaps N) A).2
  have hex := pratt23_exchanges_le A
  have hlen := pratt23Gaps_length_le N
  calc
    shellsortComparisons (pratt23Gaps N) A
      ≤ shellsortExchanges (pratt23Gaps N) A + (pratt23Gaps N).length * N := hcomp
    _ ≤ (N / 2) * ((Nat.log 2 N + 1) * (Nat.log 3 N + 1)) +
          ((Nat.log 2 N + 1) * (Nat.log 3 N + 1)) * N :=
        Nat.add_le_add hex (Nat.mul_le_mul_right N hlen)
    _ = (N / 2 + N) * ((Nat.log 2 N + 1) * (Nat.log 3 N + 1)) := by ring

end Papers.arxiv_2301_00316
