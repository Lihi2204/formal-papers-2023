module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakikat Singh, "Adaptive Search
   Optimization: Dynamic Algorithm Selection and Caching for Enhanced Database Performance",
   arXiv:2311.07826, https://arxiv.org/abs/2311.07826, DOI:
   https://doi.org/10.13140/RG.2.2.34751.69281. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Uniform Order Statistics and Pivot Decomposition

This module provides the exact finite-combinatorial probability apparatus used to prove the
`O(log log n)` expected probe complexity of interpolation search on uniformly distributed sorted
arrays in `Papers.arxiv_2311_07826.UniformInterpolation` (Section 4, Item 1 of
`arXiv:2311.07826`, `paper.md:279-281`, citing Perl–Itai–Avni 1978).

A uniformly distributed sorted array of `n` distinct keys from `{1, ..., M}` is modeled by the
uniform distribution on `uniformSubsets n M = (Finset.Icc 1 M).powersetCard n`.

## Main definitions

* `Papers.arxiv_2311_07826.uniformSubsets`: the finset of all `n`-element subsets of
  `{1, ..., M}`.
* `Papers.arxiv_2311_07826.kthElem`: the `k`-th smallest element (`1`-indexed) of a subset `S`.
* `Papers.arxiv_2311_07826.pivotJoin`: reconstructs a subset of `{1, ..., M}` from pivot `y`,
  left subset `L ⊆ {1, ..., y - 1}`, and shifted right subset `R ⊆ {1, ..., M - y}`.
* `Papers.arxiv_2311_07826.toSortedArray`, `sentineledArray`: sorted `Array ℤ` representations
  of a finite subset `S ⊆ {1, ..., M}`.

## Main results

* `sum_uniformSubsets_pivot`: exact conditional decomposition summing over `uniformSubsets n M`
  by splitting at the `k`-th order statistic `y = Y_k`.
* `sum_choose_pivot`: Chu–Vandermonde pivot identity
  `∑ y ∈ Icc 1 M, (y - 1).choose (k - 1) * (M - y).choose (n - k) = M.choose n`.
* `orderStat_first_moment`, `orderStat_second_factorial_moment`, `orderStat_variance`: exact
  mean `E[Y_k] = k (M + 1) / (n + 1)` and variance
  `Var(Y_k) = k (n + 1 - k) (M + 1) (M - n) / ((n + 1)² (n + 2))`.
* `sum_countLt_uniformSubsets`, `sum_countGt_uniformSubsets`: exact expected rank counts of
  elements strictly below and strictly above a target `x ∈ {1, ..., M}`.
-/

public section

namespace Papers.arxiv_2311_07826

open Finset

/-! ### Uniform `n`-element subsets of `{1, ..., M}` and sorted array encodings -/

/-- All `n`-element subsets of `{1, ..., M}` (modeling uniformly distributed sorted arrays of `n`
distinct integer keys in `{1, ..., M}`). -/
@[expose] def uniformSubsets (n M : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 M).powersetCard n

/-- Cardinality of `uniformSubsets n M` is `M.choose n`. -/
@[simp] theorem card_uniformSubsets (n M : ℕ) :
    (uniformSubsets n M).card = M.choose n := by
  simp [uniformSubsets, Nat.card_Icc]

/-- Membership characterization for `uniformSubsets n M`. -/
theorem mem_uniformSubsets {n M : ℕ} {S : Finset ℕ} :
    S ∈ uniformSubsets n M ↔ S ⊆ Finset.Icc 1 M ∧ S.card = n :=
  Finset.mem_powersetCard

/-- The unique `0`-element subset in `uniformSubsets 0 M` is `∅`. -/
theorem uniformSubsets_zero (M : ℕ) : uniformSubsets 0 M = {∅} := by
  ext A
  simp [uniformSubsets, Finset.powersetCard_zero]

/-- `∅` belongs to `uniformSubsets 0 M`. -/
theorem empty_mem_uniformSubsets (M : ℕ) : ∅ ∈ uniformSubsets 0 M := by
  rw [uniformSubsets_zero]
  exact Finset.mem_singleton_self ∅

/-- The sorted `Array ℤ` obtained from a finite set `S : Finset ℕ`. -/
@[expose] def toSortedArray (S : Finset ℕ) : Array ℤ :=
  ((S.sort (· ≤ ·)).map (fun a : ℕ ↦ (a : ℤ))).toArray

@[simp] theorem toSortedArray_size (S : Finset ℕ) : (toSortedArray S).size = S.card := by
  simp [toSortedArray]

/-- The `i`-th entry (`0`-indexed) of `toSortedArray S` equals the `i`-th element of `S` in
increasing order (`S.orderEmbOfFin`). -/
theorem toSortedArray_getElem (S : Finset ℕ) {n : ℕ} (hcard : S.card = n) (i : ℕ) (hi : i < n) :
    (toSortedArray S)[i]'(by simp [hcard, hi]) = (S.orderEmbOfFin hcard ⟨i, hi⟩ : ℤ) := by
  simp only [toSortedArray, List.getElem_toArray, List.getElem_map]
  rw [Finset.orderEmbOfFin_apply]
  rfl

/-- `toSortedArray S` is strictly increasing. -/
theorem toSortedArray_strictMono (S : Finset ℕ) {i j : ℕ}
    (hi : i < (toSortedArray S).size) (hj : j < (toSortedArray S).size) (hij : i < j) :
    (toSortedArray S)[i] < (toSortedArray S)[j] := by
  have hi' : i < S.card := by simpa using hi
  have hj' : j < S.card := by simpa using hj
  rw [toSortedArray_getElem S rfl i hi', toSortedArray_getElem S rfl j hj']
  exact Int.ofNat_lt.mpr ((S.orderEmbOfFin rfl).strictMono (show (⟨i, hi'⟩ : Fin S.card) <
    ⟨j, hj'⟩ from hij))

/-- Sentineled sorted array `#[0, Y₁, ..., Yₙ, M + 1]` of length `S.card + 2`. -/
@[expose] def sentineledArray (M : ℕ) (S : Finset ℕ) : Array ℤ :=
  (#[(0 : ℤ)] ++ toSortedArray S) ++ #[((M + 1 : ℕ) : ℤ)]

@[simp] theorem sentineledArray_size (M : ℕ) (S : Finset ℕ) :
    (sentineledArray M S).size = S.card + 2 := by
  simp [sentineledArray]
  omega

/-- Index `0` of `sentineledArray M S` is the sentinel `0`. -/
theorem sentineledArray_get_zero (M : ℕ) (S : Finset ℕ) :
    (sentineledArray M S)[0]'(by simp) = 0 := by
  simp [sentineledArray]

/-- Index `S.card + 1` of `sentineledArray M S` is the sentinel `M + 1`. -/
theorem sentineledArray_get_last (M : ℕ) (S : Finset ℕ) :
    (sentineledArray M S)[S.card + 1]'(by simp) = ((M + 1 : ℕ) : ℤ) := by
  simp [sentineledArray, Array.getElem_push]

/-- Index `n + 1` of `sentineledArray M S` equals `M + 1` whenever `S.card = n`. -/
theorem sentineledArray_get_last_of_card (M : ℕ) (S : Finset ℕ) {n : ℕ} (hcard : S.card = n) :
    (sentineledArray M S)[n + 1]'(by simp [hcard]) = ((M + 1 : ℕ) : ℤ) := by
  subst hcard
  exact sentineledArray_get_last M S

/-- Interior entry `k` (`1 ≤ k ≤ S.card`) of `sentineledArray M S` is the `k`-th smallest element
of `S`. -/
theorem sentineledArray_get_interior (M : ℕ) (S : Finset ℕ) {n : ℕ} (hcard : S.card = n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (sentineledArray M S)[k]'(by simp [hcard]; omega) =
      (S.orderEmbOfFin hcard ⟨k - 1, by omega⟩ : ℤ) := by
  have hk_lt : k < (#[(0 : ℤ)] ++ toSortedArray S).size := by simp [hcard]; omega
  simp only [sentineledArray]
  rw [Array.getElem_append_left hk_lt]
  have hk_ge : (#[(0 : ℤ)]).size ≤ k := by simp; omega
  rw [Array.getElem_append_right hk_ge]
  simpa using toSortedArray_getElem S hcard (k - 1) (by omega)

/-- `sentineledArray M S` is strictly increasing whenever `S ⊆ Icc 1 M`. -/
theorem sentineledArray_strictMono {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 M)
    {i j : ℕ} (hi : i < (sentineledArray M S).size) (hj : j < (sentineledArray M S).size)
    (hij : i < j) :
    (sentineledArray M S)[i] < (sentineledArray M S)[j] := by
  have hi' : i ≤ S.card + 1 := by simp at hi; omega
  have hj' : j ≤ S.card + 1 := by simp at hj; omega
  by_cases hi0 : i = 0
  · subst hi0
    rw [sentineledArray_get_zero]
    by_cases hjl : j = S.card + 1
    · subst hjl
      rw [sentineledArray_get_last]
      omega
    · rw [sentineledArray_get_interior M S rfl (by omega) (by omega)]
      have hmem := hS (S.orderEmbOfFin_mem rfl ⟨j - 1, by omega⟩)
      simp only [Finset.mem_Icc] at hmem
      omega
  · by_cases hjl : j = S.card + 1
    · subst hjl
      rw [sentineledArray_get_interior M S rfl (by omega) (by omega), sentineledArray_get_last]
      have hmem := hS (S.orderEmbOfFin_mem rfl ⟨i - 1, by omega⟩)
      simp only [Finset.mem_Icc] at hmem
      omega
    · rw [sentineledArray_get_interior M S rfl (by omega) (by omega),
        sentineledArray_get_interior M S rfl (by omega) (by omega)]
      exact Int.ofNat_lt.mpr ((S.orderEmbOfFin rfl).strictMono
        (show (⟨i - 1, by omega⟩ : Fin S.card) < ⟨j - 1, by omega⟩ from by simp; omega))

/-! ### Pivot decomposition at the `k`-th order statistic -/

/-- Reconstruct a subset of `{1, ..., M}` from a pivot `y`, a left subset `L ⊆ {1, ..., y - 1}`,
and a shifted right subset `R ⊆ {1, ..., M - y}` via `L ∪ {y} ∪ (R + y)`. -/
@[expose] def pivotJoin (y : ℕ) (L R : Finset ℕ) : Finset ℕ :=
  insert y (L ∪ R.image (· + y))

/-- `pivotJoin y L R` is an `n`-element subset of `{1, ..., M}` whenever `L` and `R` are valid
left and shifted right subsets around pivot `y`. -/
theorem pivotJoin_mem_uniformSubsets {n M k y : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hy1 : 1 ≤ y) (hyM : y ≤ M) {L R : Finset ℕ}
    (hL : L ∈ uniformSubsets (k - 1) (y - 1)) (hR : R ∈ uniformSubsets (n - k) (M - y)) :
    pivotJoin y L R ∈ uniformSubsets n M := by
  rw [mem_uniformSubsets] at hL hR ⊢
  have hL_lt : ∀ a ∈ L, a < y := fun a ha ↦ by
    have := hL.1 ha; simp only [Finset.mem_Icc] at this; omega
  have hR_gt : ∀ a ∈ R.image (· + y), y < a := fun a ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
    have := hR.1 hb; simp only [Finset.mem_Icc] at this; omega
  have hdisj : Disjoint L (R.image (· + y)) := Finset.disjoint_left.mpr fun a haL haR ↦ by
    have := hL_lt a haL; have := hR_gt a haR; omega
  have hy_not : y ∉ L ∪ R.image (· + y) := by
    intro hmem
    rcases Finset.mem_union.mp hmem with haL | haR
    · exact absurd (hL_lt y haL) (lt_irrefl y)
    · exact absurd (hR_gt y haR) (lt_irrefl y)
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [pivotJoin, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ha
    simp only [Finset.mem_Icc]
    rcases ha with rfl | haL | ⟨b, hbR, rfl⟩
    · exact ⟨hy1, hyM⟩
    · have := hL.1 haL; simp only [Finset.mem_Icc] at this; omega
    · have := hR.1 hbR; simp only [Finset.mem_Icc] at this; omega
  · rw [pivotJoin, Finset.card_insert_of_notMem hy_not, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective R (fun _ _ h ↦ by omega), hL.2, hR.2]
    omega

/-- The `k`-th smallest element (`1`-indexed) of `pivotJoin y L R` is `y`, its prefix entries
match `L`, and its suffix entries match `R` shifted by `+y`. -/
theorem pivotJoin_orderEmbOfFin {n M k y : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hy1 : 1 ≤ y) {L R : Finset ℕ}
    (hL : L ∈ uniformSubsets (k - 1) (y - 1)) (hR : R ∈ uniformSubsets (n - k) (M - y))
    (hcard : (pivotJoin y L R).card = n) :
    ((pivotJoin y L R).orderEmbOfFin hcard ⟨k - 1, by omega⟩ = y) ∧
    (∀ (i : ℕ) (hi : i < k - 1),
      (pivotJoin y L R).orderEmbOfFin hcard ⟨i, by omega⟩ =
        L.orderEmbOfFin (mem_uniformSubsets.mp hL).2 ⟨i, hi⟩) ∧
    (∀ (j : ℕ) (hj : j < n - k),
      (pivotJoin y L R).orderEmbOfFin hcard ⟨k + j, by omega⟩ =
        R.orderEmbOfFin (mem_uniformSubsets.mp hR).2 ⟨j, hj⟩ + y) := by
  have hL' := mem_uniformSubsets.mp hL
  have hR' := mem_uniformSubsets.mp hR
  let f : Fin n → ℕ := fun idx ↦
    if h1 : idx.1 < k - 1 then L.orderEmbOfFin hL'.2 ⟨idx.1, h1⟩
    else if h2 : idx.1 = k - 1 then y
    else R.orderEmbOfFin hR'.2 ⟨idx.1 - k, by omega⟩ + y
  have hL_lt : ∀ (i : Fin (k - 1)), L.orderEmbOfFin hL'.2 i < y := fun i ↦ by
    have := hL'.1 (L.orderEmbOfFin_mem hL'.2 i); simp only [Finset.mem_Icc] at this; omega
  have hR_pos : ∀ (j : Fin (n - k)), 1 ≤ R.orderEmbOfFin hR'.2 j := fun j ↦ by
    have := hR'.1 (R.orderEmbOfFin_mem hR'.2 j); simp only [Finset.mem_Icc] at this; omega
  have hf_mem : ∀ idx : Fin n, f idx ∈ pivotJoin y L R := fun idx ↦ by
    simp only [f, pivotJoin, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    split_ifs with h1 h2
    · exact Or.inr (Or.inl (L.orderEmbOfFin_mem hL'.2 ⟨idx.1, h1⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨R.orderEmbOfFin hR'.2 ⟨idx.1 - k, by omega⟩,
        R.orderEmbOfFin_mem hR'.2 ⟨idx.1 - k, by omega⟩, rfl⟩)
  have hf_mono : StrictMono f := by
    intro a b hab
    have hab' : a.1 < b.1 := hab
    simp only [f]
    split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' ha2' hb1''
    · exact (L.orderEmbOfFin hL'.2).strictMono
        (show (⟨a.1, ha1⟩ : Fin (k - 1)) < ⟨b.1, hb1⟩ from hab')
    · exact hL_lt ⟨a.1, ha1⟩
    · have := hL_lt ⟨a.1, ha1⟩; have := hR_pos ⟨b.1 - k, by omega⟩; omega
    · omega
    · omega
    · have := hR_pos ⟨b.1 - k, by omega⟩; omega
    · omega
    · omega
    · have hlt := (R.orderEmbOfFin hR'.2).strictMono
        (show (⟨a.1 - k, by omega⟩ : Fin (n - k)) < ⟨b.1 - k, by omega⟩ from by simp; omega)
      omega
  have hfeq : f = (pivotJoin y L R).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard hf_mem hf_mono
  refine ⟨?_, ?_, ?_⟩
  · rw [← hfeq]; simp [f]
  · intro i hi; rw [← hfeq]; simp [f, hi]
  · intro j hj; rw [← hfeq]
    have h1 : ¬ (k + j < k - 1) := by omega
    have h2 : ¬ (k + j = k - 1) := by omega
    simp only [f, h1, ↓reduceDIte, h2]
    have hidx : (⟨k + j - k, by omega⟩ : Fin (n - k)) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]

/-- **Pivot decomposition of sums over `uniformSubsets n M`**: for any `1 ≤ k ≤ n`, summing a
function `F` over all `n`-element subsets of `{1, ..., M}` decomposes by the `k`-th smallest
element `y ∈ {1, ..., M}`, the `(k - 1)`-element left subset `L ⊆ {1, ..., y - 1}`, and the
shifted `(n - k)`-element right subset `R ⊆ {1, ..., M - y}`. -/
theorem sum_uniformSubsets_pivot {α : Type*} [AddCommMonoid α] {n M k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (F : Finset ℕ → α) :
    ∑ S ∈ uniformSubsets n M, F S =
      ∑ y ∈ Finset.Icc 1 M,
        ∑ L ∈ uniformSubsets (k - 1) (y - 1),
          ∑ R ∈ uniformSubsets (n - k) (M - y),
            F (pivotJoin y L R) := by
  let T := (Finset.Icc 1 M).sigma fun y ↦
    uniformSubsets (k - 1) (y - 1) ×ˢ uniformSubsets (n - k) (M - y)
  have hsum_sigma :
      ∑ y ∈ Finset.Icc 1 M,
        ∑ L ∈ uniformSubsets (k - 1) (y - 1),
          ∑ R ∈ uniformSubsets (n - k) (M - y),
            F (pivotJoin y L R) =
      ∑ t ∈ T, F (pivotJoin t.1 t.2.1 t.2.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_product]
  rw [hsum_sigma]
  symm
  refine Finset.sum_bij (fun t _ ↦ pivotJoin t.1 t.2.1 t.2.2) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product] at ht
    exact pivotJoin_mem_uniformSubsets hk1 hkn ht.1.1 ht.1.2 ht.2.1 ht.2.2
  · intro t₁ ht₁ t₂ ht₂ hEq
    simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product] at ht₁ ht₂
    have hc₁ := (mem_uniformSubsets.mp
      (pivotJoin_mem_uniformSubsets hk1 hkn ht₁.1.1 ht₁.1.2 ht₁.2.1 ht₁.2.2)).2
    have hc₂ := (mem_uniformSubsets.mp
      (pivotJoin_mem_uniformSubsets hk1 hkn ht₂.1.1 ht₂.1.2 ht₂.2.1 ht₂.2.2)).2
    have hp₁ := pivotJoin_orderEmbOfFin hk1 hkn ht₁.1.1 ht₁.2.1 ht₁.2.2 hc₁
    have hp₂ := pivotJoin_orderEmbOfFin hk1 hkn ht₂.1.1 ht₂.2.1 ht₂.2.2 hc₂
    have hy : t₁.1 = t₂.1 := by
      rw [← hp₁.1, ← hp₂.1]
      simp only [hEq]
    have hL₁_lt : ∀ a ∈ t₁.2.1, a < t₁.1 := fun a ha ↦ by
      have := (mem_uniformSubsets.mp ht₁.2.1).1 ha; simp only [Finset.mem_Icc] at this; omega
    have hL₂_lt : ∀ a ∈ t₂.2.1, a < t₁.1 := fun a ha ↦ by
      have := (mem_uniformSubsets.mp ht₂.2.1).1 ha; simp only [Finset.mem_Icc] at this; omega
    have hR₁_gt : ∀ a ∈ t₁.2.2.image (· + t₁.1), t₁.1 < a := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
      have := (mem_uniformSubsets.mp ht₁.2.2).1 hb; simp only [Finset.mem_Icc] at this; omega
    have hR₂_gt : ∀ a ∈ t₂.2.2.image (· + t₂.1), t₁.1 < a := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
      have := (mem_uniformSubsets.mp ht₂.2.2).1 hb; simp only [Finset.mem_Icc] at this; omega
    have hL_eq : t₁.2.1 = t₂.2.1 := by
      ext a
      constructor
      · intro ha
        have halt := hL₁_lt a ha
        have hmem : a ∈ pivotJoin t₂.1 t₂.2.1 t₂.2.2 := by
          rw [← hEq]; simp [pivotJoin, ha]
        simp only [pivotJoin, Finset.mem_insert, Finset.mem_union] at hmem
        rcases hmem with rfl | haL | haR
        · omega
        · exact haL
        · exact absurd (hR₂_gt a haR) (by omega)
      · intro ha
        have halt := hL₂_lt a ha
        have hmem : a ∈ pivotJoin t₁.1 t₁.2.1 t₁.2.2 := by
          rw [hEq]; simp [pivotJoin, ha]
        simp only [pivotJoin, Finset.mem_insert, Finset.mem_union] at hmem
        rcases hmem with rfl | haL | haR
        · omega
        · exact haL
        · exact absurd (hR₁_gt a haR) (by omega)
    have hR_eq : t₁.2.2 = t₂.2.2 := by
      ext b
      constructor
      · intro hb
        have hbpos : 1 ≤ b := (Finset.mem_Icc.mp ((mem_uniformSubsets.mp ht₁.2.2).1 hb)).1
        have hmem : b + t₁.1 ∈ pivotJoin t₂.1 t₂.2.1 t₂.2.2 := by
          rw [← hEq]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
        simp only [pivotJoin, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hmem
        rcases hmem with heq | haL | ⟨b', hb', hadd⟩
        · omega
        · exact absurd (hL₂_lt _ haL) (by omega)
        · have : b' = b := by omega
          rwa [← this]
      · intro hb
        have hbpos : 1 ≤ b := (Finset.mem_Icc.mp ((mem_uniformSubsets.mp ht₂.2.2).1 hb)).1
        have hmem : b + t₂.1 ∈ pivotJoin t₁.1 t₁.2.1 t₁.2.2 := by
          rw [hEq]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
        simp only [pivotJoin, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hmem
        rcases hmem with heq | haL | ⟨b', hb', hadd⟩
        · omega
        · exact absurd (hL₁_lt _ haL) (by omega)
        · have : b' = b := by omega
          rwa [← this]
    cases t₁; cases t₂; dsimp at hy hL_eq hR_eq; subst hy
    congr 1; exact Prod.ext hL_eq hR_eq
  · intro S hS
    have hS' := mem_uniformSubsets.mp hS
    let y := S.orderEmbOfFin hS'.2 ⟨k - 1, by omega⟩
    have hy_mem : y ∈ S := S.orderEmbOfFin_mem hS'.2 ⟨k - 1, by omega⟩
    have hy_icc : y ∈ Finset.Icc 1 M := hS'.1 hy_mem
    have hy_bds := Finset.mem_Icc.mp hy_icc
    let L := S.filter (· < y)
    let R := (S.filter (y < ·)).image (· - y)
    have hL_card : L.card = k - 1 := by
      let emb : Fin (k - 1) ↪ ℕ :=
        ⟨fun i ↦ S.orderEmbOfFin hS'.2 ⟨i.1, by omega⟩, fun a b h ↦ by
          have := (S.orderEmbOfFin hS'.2).injective h
          ext; simpa using congrArg Fin.val this⟩
      have hL_eq : L = Finset.univ.map emb := by
        ext a
        simp only [L, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, emb]
        constructor
        · rintro ⟨haS, halt⟩
          have hmem_range : a ∈ Set.range (S.orderEmbOfFin hS'.2) := by
            rw [Finset.range_orderEmbOfFin]; exact haS
          rcases hmem_range with ⟨j, rfl⟩
          have hjlt : j.1 < k - 1 := by
            by_contra hge
            have hle : (⟨k - 1, by omega⟩ : Fin n) ≤ j := Fin.mk_le_mk.mpr (by omega)
            have := (S.orderEmbOfFin hS'.2).monotone hle
            exact not_le_of_gt halt this
          exact ⟨⟨j.1, hjlt⟩, rfl⟩
        · rintro ⟨i, rfl⟩
          refine ⟨S.orderEmbOfFin_mem hS'.2 ⟨i.1, by omega⟩, ?_⟩
          exact (S.orderEmbOfFin hS'.2).strictMono
            (show (⟨i.1, by omega⟩ : Fin n) < ⟨k - 1, by omega⟩ from i.2)
      rw [hL_eq, Finset.card_map, Finset.card_fin]
    have hR_card : R.card = n - k := by
      have hinj : Set.InjOn (· - y) (S.filter (y < ·) : Set ℕ) := fun a ha b hb h ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
        dsimp only at h
        omega
      rw [Finset.card_image_of_injOn hinj]
      let emb : Fin (n - k) ↪ ℕ :=
        ⟨fun i ↦ S.orderEmbOfFin hS'.2 ⟨k + i.1, by omega⟩, fun a b h ↦ by
          have := (S.orderEmbOfFin hS'.2).injective h
          ext; have := congrArg Fin.val this; dsimp at this; omega⟩
      have hR_eq : S.filter (y < ·) = Finset.univ.map emb := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, emb]
        constructor
        · rintro ⟨haS, hagt⟩
          have hmem_range : a ∈ Set.range (S.orderEmbOfFin hS'.2) := by
            rw [Finset.range_orderEmbOfFin]; exact haS
          rcases hmem_range with ⟨j, rfl⟩
          have hjgt : k - 1 < j.1 := by
            by_contra hle
            have hle' : j ≤ ⟨k - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
            have := (S.orderEmbOfFin hS'.2).monotone hle'
            exact not_le_of_gt hagt this
          refine ⟨⟨j.1 - k, by omega⟩, ?_⟩
          change S.orderEmbOfFin hS'.2 ⟨k + (j.1 - k), _⟩ = S.orderEmbOfFin hS'.2 j
          congr 1
          exact Fin.ext (by dsimp; omega)
        · rintro ⟨i, rfl⟩
          refine ⟨S.orderEmbOfFin_mem hS'.2 ⟨k + i.1, by omega⟩, ?_⟩
          exact (S.orderEmbOfFin hS'.2).strictMono
            (show (⟨k - 1, by omega⟩ : Fin n) < ⟨k + i.1, by omega⟩ from by
              exact Fin.mk_lt_mk.mpr (by omega))
      rw [hR_eq, Finset.card_map, Finset.card_fin]
    have hL_mem : L ∈ uniformSubsets (k - 1) (y - 1) := by
      rw [mem_uniformSubsets]
      refine ⟨fun a ha ↦ ?_, hL_card⟩
      simp only [L, Finset.mem_filter] at ha
      have haIcc := Finset.mem_Icc.mp (hS'.1 ha.1)
      exact Finset.mem_Icc.mpr ⟨haIcc.1, by omega⟩
    have hR_mem : R ∈ uniformSubsets (n - k) (M - y) := by
      rw [mem_uniformSubsets]
      refine ⟨fun b hb ↦ ?_, hR_card⟩
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      simp only [Finset.mem_filter] at ha
      have haIcc := Finset.mem_Icc.mp (hS'.1 ha.1)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨⟨y, (L, R)⟩, ?_, ?_⟩
    · simp only [T, Finset.mem_sigma, Finset.mem_product]
      exact ⟨hy_icc, hL_mem, hR_mem⟩
    · ext a
      simp only [pivotJoin, L, R, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image]
      constructor
      · rintro (rfl | ⟨haS, _⟩ | ⟨b, ⟨c, ⟨hcS, hcy⟩, rfl⟩, rfl⟩)
        · exact hy_mem
        · exact haS
        · have : c - y + y = c := by omega
          rwa [this]
      · intro haS
        rcases lt_trichotomy a y with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨haS, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨a - y, ⟨a, ⟨haS, hgt⟩, rfl⟩, by omega⟩)
  · intro _ _; rfl

/-! ### Exact Chu–Vandermonde identity and order-statistic moments -/

private theorem choose_absorption (m r : ℕ) :
    (m + 1) * m.choose r = (r + 1) * (m + 1).choose (r + 1) := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.choose_zero_succ, mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      have h1 := ih r
      have h2 := ih (r + 1)
      have hp1 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) :=
        Nat.choose_succ_succ m r
      have hp2 : (m + 1 + 1).choose (r + 1 + 1) =
          (m + 1).choose (r + 1) + (m + 1).choose (r + 1 + 1) :=
        Nat.choose_succ_succ (m + 1) (r + 1)
      calc
        (m + 1 + 1) * (m + 1).choose (r + 1)
            = (m + 1) * (m.choose r + m.choose (r + 1)) + (m + 1).choose (r + 1) := by
              rw [← hp1]; ring
        _ = (m + 1) * m.choose r + (m + 1) * m.choose (r + 1) + (m + 1).choose (r + 1) := by ring
        _ = (r + 1) * (m + 1).choose (r + 1) + (r + 1 + 1) * (m + 1).choose (r + 1 + 1) +
              (m + 1).choose (r + 1) := by rw [h1, h2]
        _ = (r + 1 + 1) * ((m + 1).choose (r + 1) + (m + 1).choose (r + 1 + 1)) := by ring
        _ = (r + 1 + 1) * (m + 1 + 1).choose (r + 1 + 1) := by rw [← hp2]

/-- **Chu–Vandermonde pivot identity**: for `1 ≤ k ≤ n`,
`∑ y ∈ Icc 1 M, (y - 1).choose (k - 1) * (M - y).choose (n - k) = M.choose n`. -/
theorem sum_choose_pivot {n M k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ y ∈ Finset.Icc 1 M, (y - 1).choose (k - 1) * (M - y).choose (n - k) = M.choose n := by
  have h := sum_uniformSubsets_pivot (M := M) hk1 hkn (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, card_uniformSubsets] at h
  rw [← h]

/-- **First moment sum of the `k`-th order statistic**:
`∑ y ∈ Icc 1 M, y * (y - 1).choose (k - 1) * (M - y).choose (n - k) = k * (M + 1).choose (n + 1)`.
-/
theorem sum_mul_choose_pivot {n M k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ y ∈ Finset.Icc 1 M, y * ((y - 1).choose (k - 1) * (M - y).choose (n - k)) =
      k * (M + 1).choose (n + 1) := by
  have hstep : ∀ y ∈ Finset.Icc 1 M,
      y * ((y - 1).choose (k - 1) * (M - y).choose (n - k)) =
        k * (y.choose k * (M - y).choose (n - k)) := by
    intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    have hch : y * (y - 1).choose (k - 1) = k * y.choose k := by
      have h1 := choose_absorption (y - 1) (k - 1)
      have hy' : y - 1 + 1 = y := by omega
      have hk' : k - 1 + 1 = k := by omega
      rw [hy', hk'] at h1
      exact h1
    calc
      y * ((y - 1).choose (k - 1) * (M - y).choose (n - k))
          = (y * (y - 1).choose (k - 1)) * (M - y).choose (n - k) := by ring
      _ = (k * y.choose k) * (M - y).choose (n - k) := by rw [hch]
      _ = k * (y.choose k * (M - y).choose (n - k)) := by ring
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  congr 1
  have hcv := sum_choose_pivot (n := n + 1) (M := M + 1) (k := k + 1) (by omega) (by omega)
  rw [← hcv]
  have hsplit : Finset.Icc 1 (M + 1) = insert 1 ((Finset.Icc 1 M).image (· + 1)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hz
      by_cases hz1 : z = 1
      · exact Or.inl hz1
      · exact Or.inr ⟨z - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · omega
      · omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  have hzero : (1 - 1).choose (k + 1 - 1) = 0 := by
    simp only [Nat.sub_self, Nat.add_sub_cancel]
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hzero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h1 : y + 1 - 1 = y := by omega
  have h2 : k + 1 - 1 = k := by omega
  have h3 : M + 1 - (y + 1) = M - y := by omega
  have h4 : n + 1 - (k + 1) = n - k := by omega
  rw [h1, h2, h3, h4]

/-- **Second factorial moment sum of the `k`-th order statistic**:
`∑ y ∈ Icc 1 M, y * (y + 1) * (y - 1).choose (k - 1) * (M - y).choose (n - k) =
  k * (k + 1) * (M + 2).choose (n + 2)`. -/
theorem sum_mul_succ_choose_pivot {n M k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ y ∈ Finset.Icc 1 M, y * (y + 1) * ((y - 1).choose (k - 1) * (M - y).choose (n - k)) =
      k * (k + 1) * (M + 2).choose (n + 2) := by
  have hstep : ∀ y ∈ Finset.Icc 1 M,
      y * (y + 1) * ((y - 1).choose (k - 1) * (M - y).choose (n - k)) =
        k * ((y + 1) * (y.choose k * (M - y).choose (n - k))) := by
    intro y hy
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    have hch : y * (y - 1).choose (k - 1) = k * y.choose k := by
      have h1 := choose_absorption (y - 1) (k - 1)
      have hy' : y - 1 + 1 = y := by omega
      have hk' : k - 1 + 1 = k := by omega
      rw [hy', hk'] at h1
      exact h1
    calc
      y * (y + 1) * ((y - 1).choose (k - 1) * (M - y).choose (n - k))
          = (y * (y - 1).choose (k - 1)) * (y + 1) * (M - y).choose (n - k) := by ring
      _ = (k * y.choose k) * (y + 1) * (M - y).choose (n - k) := by rw [hch]
      _ = k * ((y + 1) * (y.choose k * (M - y).choose (n - k))) := by ring
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  have hrec := sum_mul_choose_pivot (n := n + 1) (M := M + 1) (k := k + 1) (by omega) (by omega)
  have hsplit : Finset.Icc 1 (M + 1) = insert 1 ((Finset.Icc 1 M).image (· + 1)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hz
      by_cases hz1 : z = 1
      · exact Or.inl hz1
      · exact Or.inr ⟨z - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · omega
      · omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ by omega)] at hrec
  have hzero : (1 - 1).choose (k + 1 - 1) = 0 := by
    simp only [Nat.sub_self, Nat.add_sub_cancel]
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hzero, zero_mul, mul_zero, zero_add] at hrec
  have hmatch :
      ∑ y ∈ Finset.Icc 1 M, (y + 1) * (y.choose k * (M - y).choose (n - k)) =
      ∑ y ∈ Finset.Icc 1 M, (y + 1) * ((y + 1 - 1).choose (k + 1 - 1) *
        (M + 1 - (y + 1)).choose (n + 1 - (k + 1))) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h1 : y + 1 - 1 = y := by omega
    have h2 : k + 1 - 1 = k := by omega
    have h3 : M + 1 - (y + 1) = M - y := by omega
    have h4 : n + 1 - (k + 1) = n - k := by omega
    rw [h1, h2, h3, h4]
  rw [hmatch, hrec]
  ring

/-- Normalized pivot probability mass `P(Y_k = y)` on `{1, ..., M}`. -/
@[expose] noncomputable def pivotWeight (n M k y : ℕ) : ℝ :=
  (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) / (M.choose n : ℝ)

/-- `pivotWeight` is nonnegative. -/
theorem pivotWeight_nonneg (n M k y : ℕ) : 0 ≤ pivotWeight n M k y := by
  unfold pivotWeight
  positivity

/-- Splitting a `(1 + t)`-weighted pivot ratio into `pivotWeight n M k y + pivotWeight * t`. -/
theorem pivotWeight_mul_one_add (n M k y : ℕ) (t : ℝ) :
    (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) * (1 + t) / (M.choose n : ℝ) =
      pivotWeight n M k y + pivotWeight n M k y * t := by
  unfold pivotWeight
  ring

/-- The pivot weights sum to `1` whenever `1 ≤ k ≤ n ≤ M`. -/
theorem sum_pivotWeight {n M k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnM : n ≤ M) :
    ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y = 1 := by
  unfold pivotWeight
  rw [← Finset.sum_div]
  have hpos : (0 : ℝ) < (M.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnM)
  rw [div_eq_one_iff_eq hpos.ne']
  exact_mod_cast sum_choose_pivot hk1 hkn

/-- **Exact mean of the `k`-th order statistic**: `E[Y_k] = k * (M + 1) / (n + 1)`. -/
theorem orderStat_mean {n M k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnM : n ≤ M) :
    ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * (y : ℝ) =
      (k : ℝ) * ((M + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have hpos : (M.choose n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hnM)).ne'
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum : ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * (y : ℝ) =
      ((k * (M + 1).choose (n + 1) : ℕ) : ℝ) / (M.choose n : ℝ) := by
    unfold pivotWeight
    have hmul : ∑ y ∈ Finset.Icc 1 M,
        (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) * (y : ℝ) =
        ((∑ y ∈ Finset.Icc 1 M,
          y * ((y - 1).choose (k - 1) * (M - y).choose (n - k)) : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [show (∑ y ∈ Finset.Icc 1 M,
        (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) / (M.choose n : ℝ) * (y : ℝ)) =
        (∑ y ∈ Finset.Icc 1 M,
          (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) * (y : ℝ)) /
          (M.choose n : ℝ) by rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ ↦ by ring]
    rw [hmul, sum_mul_choose_pivot hk1 hkn]
  rw [hsum]
  have hch : ((n + 1 : ℕ) : ℝ) * ((M + 1).choose (n + 1) : ℝ) =
      ((M + 1 : ℕ) : ℝ) * (M.choose n : ℝ) := by
    exact_mod_cast (choose_absorption M n).symm
  rw [Nat.cast_mul]
  field_simp [hpos, hn1]
  linarith [congrArg (fun t ↦ (k : ℝ) * t) hch]

/-- **Exact variance of the `k`-th order statistic**:
`Var(Y_k) = k * (n + 1 - k) * (M + 1) * (M - n) / ((n + 1)² * (n + 2))`. -/
theorem orderStat_variance {n M k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnM : n ≤ M) :
    ∑ y ∈ Finset.Icc 1 M,
        pivotWeight n M k y *
          ((y : ℝ) - (k : ℝ) * ((M + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 =
      (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * ((M - n : ℕ) : ℝ) /
        (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 2 : ℕ) : ℝ)) := by
  set μ : ℝ := (k : ℝ) * ((M + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hpos : (M.choose n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hnM)).ne'
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmean : ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * (y : ℝ) = μ :=
    orderStat_mean hk1 hkn hnM
  have hw1 : ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y = 1 :=
    sum_pivotWeight hk1 hkn hnM
  have hfact : ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * ((y : ℝ) * ((y : ℝ) + 1)) =
      (k : ℝ) * ((k + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) /
        (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
    have hsum : ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * ((y : ℝ) * ((y : ℝ) + 1)) =
        ((k * (k + 1) * (M + 2).choose (n + 2) : ℕ) : ℝ) / (M.choose n : ℝ) := by
      unfold pivotWeight
      rw [show (∑ y ∈ Finset.Icc 1 M,
          (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) / (M.choose n : ℝ) *
            ((y : ℝ) * ((y : ℝ) + 1))) =
          (∑ y ∈ Finset.Icc 1 M,
            (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) *
              ((y : ℝ) * ((y : ℝ) + 1))) / (M.choose n : ℝ) by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ ↦ by ring]
      have hmul : ∑ y ∈ Finset.Icc 1 M,
          (((y - 1).choose (k - 1) * (M - y).choose (n - k) : ℕ) : ℝ) *
            ((y : ℝ) * ((y : ℝ) + 1)) =
          ((∑ y ∈ Finset.Icc 1 M,
            y * (y + 1) * ((y - 1).choose (k - 1) * (M - y).choose (n - k)) : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hmul, sum_mul_succ_choose_pivot hk1 hkn]
    rw [hsum]
    have hch1 : (n + 1) * (M + 1).choose (n + 1) = (M + 1) * M.choose n :=
      (choose_absorption M n).symm
    have hch2 : (n + 2) * (M + 2).choose (n + 2) = (M + 2) * (M + 1).choose (n + 1) :=
      (choose_absorption (M + 1) (n + 1)).symm
    have hch : ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((M + 2).choose (n + 2) : ℝ) =
        ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) * (M.choose n : ℝ) := by
      have hnat : (n + 1) * (n + 2) * (M + 2).choose (n + 2) =
          (M + 1) * (M + 2) * M.choose n := by
        calc
          (n + 1) * (n + 2) * (M + 2).choose (n + 2)
              = (n + 1) * ((n + 2) * (M + 2).choose (n + 2)) := by ring
          _ = (n + 1) * ((M + 2) * (M + 1).choose (n + 1)) := by rw [hch2]
          _ = (M + 2) * ((n + 1) * (M + 1).choose (n + 1)) := by ring
          _ = (M + 2) * ((M + 1) * M.choose n) := by rw [hch1]
          _ = (M + 1) * (M + 2) * M.choose n := by ring
      exact_mod_cast hnat
    push_cast
    field_simp [hpos, hn1, hn2]
    have hch' : ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((M + 2).choose (n + 2) : ℝ) =
        ((M : ℝ) + 1) * ((M : ℝ) + 2) * (M.choose n : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hch
    nlinarith [hch']
  have hexpand : ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * ((y : ℝ) - μ) ^ 2 =
      (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * ((y : ℝ) * ((y : ℝ) + 1))) -
        (1 + 2 * μ) * (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * (y : ℝ)) +
        μ ^ 2 * (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hexpand, hfact, hmean, hw1, mul_one]
  have hcast1 : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast2 : ((M - n : ℕ) : ℝ) = (M : ℝ) - (n : ℝ) := Nat.cast_sub hnM
  rw [hcast1, hcast2]
  simp only [μ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp [hn1, hn2]
  ring

/-! ### Exact expected rank counts -/

/-- Double-counting identity: for any subset `A ⊆ Icc 1 M`, the sum of `|S ∩ A|` over all
`n`-element subsets `S ⊆ Icc 1 M` equals `A.card * (M - 1).choose (n - 1)` when `1 ≤ n`. -/
theorem sum_card_inter_uniformSubsets {n M : ℕ} (hn1 : 1 ≤ n) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 M) :
    ∑ S ∈ uniformSubsets n M, (S ∩ A).card = A.card * (M - 1).choose (n - 1) := by
  have hstep : ∀ S ∈ uniformSubsets n M,
      (S ∩ A).card = ∑ a ∈ A, if a ∈ S then 1 else 0 := fun S _ ↦ by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext a
    simp [and_comm]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  have hinner : ∀ a ∈ A,
      (∑ S ∈ uniformSubsets n M, if a ∈ S then 1 else 0) = (M - 1).choose (n - 1) := by
    intro a ha
    rw [Finset.sum_boole, Nat.cast_id]
    have haIcc : a ∈ Finset.Icc 1 M := hA ha
    have hbij : ((uniformSubsets n M).filter (fun S ↦ a ∈ S)).card =
        (((Finset.Icc 1 M).erase a).powersetCard (n - 1)).card := by
      refine Finset.card_bij (fun S _ ↦ S.erase a) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, mem_uniformSubsets] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase a hS.1.1, ?_⟩
        rw [Finset.card_erase_of_mem hS.2, hS.1.2]
      · intro S₁ hS₁ S₂ hS₂ hEq
        simp only [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, hEq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have haT : a ∉ T := fun h ↦ (Finset.notMem_erase a _ (hT.1 h))
        refine ⟨insert a T, ?_, Finset.erase_insert haT⟩
        simp only [Finset.mem_filter, mem_uniformSubsets, Finset.mem_insert, true_or, and_true]
        refine ⟨Finset.insert_subset haIcc (hT.1.trans (Finset.erase_subset a _)), ?_⟩
        rw [Finset.card_insert_of_notMem haT, hT.2]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem haIcc, Nat.card_Icc]
    simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- Expected number of elements strictly smaller than `x` in a uniformly random `n`-element subset
of `{1, ..., M}` equals `n * (x - 1) / M`. -/
theorem expected_countLt_uniformSubsets {n M x : ℕ} (hnM : n ≤ M) (hx1 : 1 ≤ x) (hxM : x ≤ M) :
    (∑ S ∈ uniformSubsets n M, ((S.filter (· < x)).card : ℝ)) / (M.choose n : ℝ) =
      (n : ℝ) * ((x - 1 : ℕ) : ℝ) / (M : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [uniformSubsets]
  · have hn1 : 1 ≤ n := by omega
    have hM1 : 1 ≤ M := by omega
    have hMpos : (M : ℝ) ≠ 0 := by positivity
    have hpos : (M.choose n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hnM)).ne'
    have hA : Finset.Icc 1 (x - 1) ⊆ Finset.Icc 1 M := fun a ha ↦ by
      simp only [Finset.mem_Icc] at ha ⊢; omega
    have hfilt : ∀ S ∈ uniformSubsets n M,
        (S.filter (· < x)).card = (S ∩ Finset.Icc 1 (x - 1)).card := fun S hS ↦ by
      congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
      constructor
      · intro h
        have ha := Finset.mem_Icc.mp ((mem_uniformSubsets.mp hS).1 h.1)
        exact ⟨h.1, ha.1, by omega⟩
      · rintro ⟨haS, _, hax⟩; exact ⟨haS, by omega⟩
    have hsum_nat : ∑ S ∈ uniformSubsets n M, (S.filter (· < x)).card =
        (x - 1) * (M - 1).choose (n - 1) := by
      rw [Finset.sum_congr rfl hfilt, sum_card_inter_uniformSubsets hn1 hA, Nat.card_Icc]
      simp
    have hsum_real : (∑ S ∈ uniformSubsets n M, ((S.filter (· < x)).card : ℝ)) =
        (((x - 1) * (M - 1).choose (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    rw [hsum_real]
    have hch : M * (M - 1).choose (n - 1) = n * M.choose n := by
      have h1 := choose_absorption (M - 1) (n - 1)
      have hM' : M - 1 + 1 = M := by omega
      have hn' : n - 1 + 1 = n := by omega
      rw [hM', hn'] at h1
      exact h1
    have hchR : (M : ℝ) * ((M - 1).choose (n - 1) : ℝ) = (n : ℝ) * (M.choose n : ℝ) := by
      exact_mod_cast hch
    rw [Nat.cast_mul]
    field_simp [hpos, hMpos]
    linarith [congrArg (fun t ↦ ((x - 1 : ℕ) : ℝ) * t) hchR]

/-- Expected number of elements strictly larger than `x` in a uniformly random `n`-element subset
of `{1, ..., M}` equals `n * (M - x) / M`. -/
theorem expected_countGt_uniformSubsets {n M x : ℕ} (hnM : n ≤ M) (hx1 : 1 ≤ x) (hxM : x ≤ M) :
    (∑ S ∈ uniformSubsets n M, ((S.filter (x < ·)).card : ℝ)) / (M.choose n : ℝ) =
      (n : ℝ) * ((M - x : ℕ) : ℝ) / (M : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [uniformSubsets]
  · have hn1 : 1 ≤ n := by omega
    have hM1 : 1 ≤ M := by omega
    have hMpos : (M : ℝ) ≠ 0 := by positivity
    have hpos : (M.choose n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hnM)).ne'
    have hA : Finset.Icc (x + 1) M ⊆ Finset.Icc 1 M := fun a ha ↦ by
      simp only [Finset.mem_Icc] at ha ⊢; omega
    have hfilt : ∀ S ∈ uniformSubsets n M,
        (S.filter (x < ·)).card = (S ∩ Finset.Icc (x + 1) M).card := fun S hS ↦ by
      congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc]
      constructor
      · intro h
        have ha := Finset.mem_Icc.mp ((mem_uniformSubsets.mp hS).1 h.1)
        exact ⟨h.1, by omega, ha.2⟩
      · rintro ⟨haS, hax, _⟩; exact ⟨haS, by omega⟩
    have hsum_nat : ∑ S ∈ uniformSubsets n M, (S.filter (x < ·)).card =
        (M - x) * (M - 1).choose (n - 1) := by
      rw [Finset.sum_congr rfl hfilt, sum_card_inter_uniformSubsets hn1 hA, Nat.card_Icc]
      have hcard : M + 1 - (x + 1) = M - x := by omega
      rw [hcard]
    have hsum_real : (∑ S ∈ uniformSubsets n M, ((S.filter (x < ·)).card : ℝ)) =
        (((M - x) * (M - 1).choose (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    rw [hsum_real]
    have hch : M * (M - 1).choose (n - 1) = n * M.choose n := by
      have h1 := choose_absorption (M - 1) (n - 1)
      have hM' : M - 1 + 1 = M := by omega
      have hn' : n - 1 + 1 = n := by omega
      rw [hM', hn'] at h1
      exact h1
    have hchR : (M : ℝ) * ((M - 1).choose (n - 1) : ℝ) = (n : ℝ) * (M.choose n : ℝ) := by
      exact_mod_cast hch
    rw [Nat.cast_mul]
    field_simp [hpos, hMpos]
    linarith [congrArg (fun t ↦ ((M - x : ℕ) : ℝ) * t) hchR]

end Papers.arxiv_2311_07826
