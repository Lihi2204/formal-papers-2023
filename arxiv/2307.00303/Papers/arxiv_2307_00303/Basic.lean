module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Hercher and Frank Niedermeyer, "Efficient Calculation the Number of Partitions of the
Set {1, 2, ..., 3n} into Subsets {x, y, z} Satisfying x + y = z", arXiv:2307.00303,
https://arxiv.org/abs/2307.00303 (DOI: 10.1142/S2811007224500056). Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Sum-Triple Partitions and Basic Structural Criteria (`arXiv:2307.00303`)

This module defines partitions of a finite set of positive elements in a linearly ordered
cancellative additive commutative monoid (in particular `ℕ`, `ℤ`, or `ℝ`) into 3-element subsets
`{x, y, z}` satisfying `x + y = z`, together with their canonical lower and upper order-statistic
sums `S₁` and `S₂`, the necessary divisibility condition `n ≡ 0, 1 (mod 4)` for `{1, ..., 3n}`,
Nickerson sequences and their embedding into sum-triple partitions, and the fundamental sum
inequality `S₁ ≤ S₂`.

## Main declarations (in `Papers.arxiv_2307_00303`)

* `IsSumTriple`: predicate asserting that a finite set `t` has 3 elements `{x, y, z}` with
  `x + y = z`.
* `IsSumTriplePartition`: predicate asserting that every part of a `Finpartition S`
  is a sum-triple (`IsSumTriple t`).
* `sumTriplePartitions`: the `Finset` of all sum-triple `Finpartition`s of `S`, and
  `sumTriplePartitionCount`: its cardinality.
* `lowerTwoThirds`, `upperOneThird`, `lowerTwoThirdsSum`,
  `upperOneThirdSum`: the lowest `2m` and highest `m` elements of a `3m`-element finset `S`
  and their sums `S₁ = ∑_{k=1}^{2m} b_k` and `S₂ = ∑_{k=2m+1}^{3m} b_k`.
* `IsSumTriplePartition.sum_eq_two_mul_sum_maxSet`: in any sum-triple partition of
  a set of positive elements, the sum of all elements equals twice the sum of the largest elements
  of the parts.
* `IsSumTriplePartition.mod_four_eq_zero_or_one_Icc`: necessary congruence condition
  `n % 4 = 0 ∨ n % 4 = 1` for `{1, ..., 3n}` to admit a sum-triple partition.
* `IsNickersonSeq`, `IsNickersonSeq.toSumTriplePartition`,
  `nickerson_n4_witness`, `exists_sumTriplePartition_not_from_nickerson`:
  Nickerson sequences, the `n = 4` witness `1, 1, 4, 2, 3, 2, 4, 3`, the map from Nickerson
  sequences to sum-triple partitions of `{1, ..., 3n}`, and proof that the converse fails.
* `IsSumTriplePartition.lowerTwoThirdsSum_le_upperOneThirdSum`: fundamental sum
  inequality `S₁ ≤ S₂`.

## Source correspondence

* Section 1 (`arXiv:2307.00303`, `main.tex` lines 91–108):
  - Sum-triple partition definition: `IsSumTriple`, `IsSumTriplePartition`,
    `sumTriplePartitions`, `sumTriplePartitionCount`.
  - Nickerson sequence map and non-reversibility: `IsNickersonSeq`,
    `IsNickersonSeq.toSumTriplePartition`, `nickerson_n4_witness`,
    `exists_sumTriplePartition_not_from_nickerson`.
  - Necessary condition `n ≡ 0, 1 (mod 4)`:
    `IsSumTriplePartition.mod_four_eq_zero_or_one_Icc`.
* Section 2, Theorem 1 (`\label{Bedingung_1}`, `main.tex` lines 143–151):
  - `lowerTwoThirdsSum`, `upperOneThirdSum`,
    `IsSumTriplePartition.lowerTwoThirdsSum_le_upperOneThirdSum`.
-/

open Finset

namespace Papers.arxiv_2307_00303

section SumTriple

variable {α : Type*}

@[expose] public section

/-- A finite set `t` is a sum-triple if it has cardinality 3 and can be written as `{x, y, z}`
with `x + y = z`. -/
def IsSumTriple [DecidableEq α] [Add α] (t : Finset α) : Prop :=
  t.card = 3 ∧ ∃ x y z : α, t = {x, y, z} ∧ x + y = z

lemma isSumTriple_def [DecidableEq α] [Add α] (t : Finset α) :
    IsSumTriple t ↔ t.card = 3 ∧ ∃ x y z : α, t = {x, y, z} ∧ x + y = z :=
  Iff.rfl

/-- Characterization of a sum-triple in a linearly ordered cancellative additive commutative monoid
whose elements are positive: `t = {x, y, z}` with `x < y < z` and `x + y = z`. -/
lemma isSumTriple_iff_exists_lt [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]
    {t : Finset α} (hpos : ∀ a ∈ t, (0 : α) < a) :
    IsSumTriple t ↔ ∃ x y z : α, x < y ∧ y < z ∧ t = {x, y, z} ∧ x + y = z := by
  constructor
  · rintro ⟨hcard, x, y, z, rfl, hxy⟩
    have hxpos : 0 < x := hpos x (by simp)
    have hypos : 0 < y := hpos y (by simp)
    have hxz : x < z := hxy ▸ lt_add_of_pos_right x hypos
    have hyz : y < z := hxy ▸ lt_add_of_pos_left y hxpos
    have hne : x ≠ y := by
      intro h
      subst h
      have : ({x, x, z} : Finset α).card ≤ 2 := by
        calc ({x, x, z} : Finset α).card
            = ({x, z} : Finset α).card := by simp
          _ ≤ 2 := Finset.card_le_two
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x, y, z, hlt, hyz, rfl, hxy⟩
    · refine ⟨y, x, z, hgt, hxz, ?_, by rw [add_comm, hxy]⟩
      ext a
      simp [or_left_comm]
  · rintro ⟨x, y, z, hxy, hyz, rfl, hsum⟩
    have hxz : x < z := lt_trans hxy hyz
    refine ⟨?_, x, y, z, rfl, hsum⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ne_of_lt hyz]
    · simp [ne_of_lt hxy, ne_of_lt hxz]

/-- A sum-triple `{x, y, z}` has three elements, so it is nonempty. -/
lemma IsSumTriple.nonempty [DecidableEq α] [Add α] {t : Finset α} (ht : IsSumTriple t) :
    t.Nonempty :=
  Finset.card_pos.mp (by rw [ht.1]; omega)

/-- For a sum-triple `t` of positive elements, the sum of all elements of `t` is twice its
maximum element. -/
lemma IsSumTriple.sum_eq_two_mul_max' [AddCommMonoid α] [LinearOrder α]
    [IsOrderedCancelAddMonoid α] {t : Finset α} (ht : IsSumTriple t)
    (hpos : ∀ a ∈ t, (0 : α) < a) :
    ∑ a ∈ t, a = t.max' ht.nonempty + t.max' ht.nonempty := by
  rcases (isSumTriple_iff_exists_lt hpos).mp ht with ⟨x, y, z, hxy, hyz, rfl, hsum⟩
  have hxz : x < z := lt_trans hxy hyz
  have hmax : ({x, y, z} : Finset α).max' ht.nonempty = z := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact le_of_lt hxz
      · exact le_of_lt hyz
      · exact le_rfl
    · exact Finset.le_max' _ _ (by simp)
  rw [hmax]
  rw [Finset.sum_insert (by simp [ne_of_lt hxy, ne_of_lt hxz]),
    Finset.sum_insert (by simp [ne_of_lt hyz]), Finset.sum_singleton, ← add_assoc, hsum]

/-- For a sum-triple `t` of positive elements, the sum of its two non-maximal elements equals its
maximum element. -/
lemma IsSumTriple.sum_erase_max'_eq_max' [AddCommMonoid α] [LinearOrder α]
    [IsOrderedCancelAddMonoid α] {t : Finset α} (ht : IsSumTriple t)
    (hpos : ∀ a ∈ t, (0 : α) < a) :
    ∑ a ∈ t.erase (t.max' ht.nonempty), a = t.max' ht.nonempty := by
  have hsum := ht.sum_eq_two_mul_max' hpos
  have hsplit := Finset.add_sum_erase t id (Finset.max'_mem t ht.nonempty)
  simp only [id_eq] at hsplit
  rw [hsum] at hsplit
  exact add_left_cancel hsplit

/-- For a sum-triple `t`, erasing its maximum leaves a 2-element set. -/
lemma IsSumTriple.card_erase_max' [LinearOrder α] [Add α] {t : Finset α} (ht : IsSumTriple t) :
    (t.erase (t.max' ht.nonempty)).card = 2 := by
  rw [Finset.card_erase_of_mem (Finset.max'_mem t ht.nonempty), ht.1]

/-- For a sum-triple `t`, every element in `t.erase (t.max' _)` is strictly less than
`t.max' _`. -/
lemma IsSumTriple.lt_max'_of_mem_erase [LinearOrder α] [Add α] {t : Finset α} (ht : IsSumTriple t)
    {a : α} (ha : a ∈ t.erase (t.max' ht.nonempty)) :
    a < t.max' ht.nonempty :=
  lt_of_le_of_ne (Finset.le_max' t a (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)

/-- For a sum-triple `t` of positive elements, writing `x < y < z` recovers `z = t.max' _`,
`t = {x, y, z}`, and `x + y = z`. -/
lemma IsSumTriple.exists_lt_eq [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]
    {t : Finset α} (ht : IsSumTriple t) (hpos : ∀ a ∈ t, (0 : α) < a) :
    ∃ x y : α, x < y ∧ y < t.max' ht.nonempty ∧
      t = {x, y, t.max' ht.nonempty} ∧ x + y = t.max' ht.nonempty := by
  rcases (isSumTriple_iff_exists_lt hpos).mp ht with ⟨x, y, z, hxy, hyz, rfl, hsum⟩
  have hxz : x < z := lt_trans hxy hyz
  have hmax : ({x, y, z} : Finset α).max' ht.nonempty = z := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact le_of_lt hxz
      · exact le_of_lt hyz
      · exact le_rfl
    · exact Finset.le_max' _ _ (by simp)
  rw [hmax]
  exact ⟨x, y, hxy, hyz, rfl, hsum⟩

/-- Decidability of `IsSumTriple` when `α` has decidable equality and addition. -/
instance instDecidableIsSumTriple [DecidableEq α] [Add α] (t : Finset α) :
    Decidable (IsSumTriple t) := by
  refine decidable_of_iff
    (t.card = 3 ∧ ∃ x ∈ t, ∃ y ∈ t, ∃ z ∈ t, t = {x, y, z} ∧ x + y = z) ?_
  constructor
  · rintro ⟨hcard, x, _, y, _, z, _, rfl, hsum⟩
    exact ⟨hcard, x, y, z, rfl, hsum⟩
  · rintro ⟨hcard, x, y, z, rfl, hsum⟩
    exact ⟨hcard, x, by simp, y, by simp, z, by simp, rfl, hsum⟩

end

end SumTriple

section OrderStatisticSets

variable {α : Type*} [LinearOrder α]

@[expose] public section

/-- The subset of the smallest `2m` elements of `S` (when `S.card = 3 * m`). -/
def lowerTwoThirds (S : Finset α) {m : ℕ} (hcard : S.card = 3 * m) : Finset α :=
  (Finset.univ : Finset (Fin (2 * m))).image
    fun i ↦ S.orderEmbOfFin hcard ⟨i.1, by omega⟩

/-- The subset of the largest `m` elements of `S` (when `S.card = 3 * m`). -/
def upperOneThird (S : Finset α) {m : ℕ} (hcard : S.card = 3 * m) : Finset α :=
  (Finset.univ : Finset (Fin m)).image
    fun i ↦ S.orderEmbOfFin hcard ⟨2 * m + i.1, by omega⟩

lemma lowerTwoThirds_def (S : Finset α) {m : ℕ} (hcard : S.card = 3 * m) :
    lowerTwoThirds S hcard =
      (Finset.univ : Finset (Fin (2 * m))).image
        fun i ↦ S.orderEmbOfFin hcard ⟨i.1, by omega⟩ :=
  rfl

lemma upperOneThird_def (S : Finset α) {m : ℕ} (hcard : S.card = 3 * m) :
    upperOneThird S hcard =
      (Finset.univ : Finset (Fin m)).image
        fun i ↦ S.orderEmbOfFin hcard ⟨2 * m + i.1, by omega⟩ :=
  rfl

/-- `lowerTwoThirds S` is a subset of `S`. -/
lemma lowerTwoThirds_subset (S : Finset α) {m : ℕ} (hcard : S.card = 3 * m) :
    lowerTwoThirds S hcard ⊆ S := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
  exact S.orderEmbOfFin_mem hcard _

/-- `upperOneThird S` is a subset of `S`. -/
lemma upperOneThird_subset (S : Finset α) {m : ℕ} (hcard : S.card = 3 * m) :
    upperOneThird S hcard ⊆ S := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
  exact S.orderEmbOfFin_mem hcard _

/-- `lowerTwoThirds S` has cardinality `2 * m`. -/
lemma card_lowerTwoThirds (S : Finset α) {m : ℕ} (hcard : S.card = 3 * m) :
    (lowerTwoThirds S hcard).card = 2 * m := by
  rw [lowerTwoThirds_def, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have h := (S.orderEmbOfFin hcard).injective hij
    exact Fin.ext (by simpa using congrArg Fin.val h)

/-- `upperOneThird S` has cardinality `m`. -/
lemma card_upperOneThird (S : Finset α) {m : ℕ} (hcard : S.card = 3 * m) :
    (upperOneThird S hcard).card = m := by
  rw [upperOneThird_def, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have h := (S.orderEmbOfFin hcard).injective hij
    have hv : 2 * m + i.1 = 2 * m + j.1 := by simpa using congrArg Fin.val h
    exact Fin.ext (by omega)

/-- `lowerTwoThirds S` and `upperOneThird S` are disjoint. -/
lemma disjoint_lowerTwoThirds_upperOneThird (S : Finset α) {m : ℕ} (hcard : S.card = 3 * m) :
    Disjoint (lowerTwoThirds S hcard) (upperOneThird S hcard) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  rcases Finset.mem_image.mp ha₁ with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp ha₂ with ⟨j, _, hj⟩
  have h := (S.orderEmbOfFin hcard).injective hj
  have hv : 2 * m + j.1 = i.1 := by simpa using congrArg Fin.val h
  omega

/-- `lowerTwoThirds S` and `upperOneThird S` partition `S`. -/
lemma lowerTwoThirds_union_upperOneThird (S : Finset α) {m : ℕ} (hcard : S.card = 3 * m) :
    lowerTwoThirds S hcard ∪ upperOneThird S hcard = S := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.union_subset (lowerTwoThirds_subset S hcard) (upperOneThird_subset S hcard)
  · rw [Finset.card_union_of_disjoint (disjoint_lowerTwoThirds_upperOneThird S hcard),
      card_lowerTwoThirds S hcard, card_upperOneThird S hcard, hcard]
    omega

/-- Every element of `lowerTwoThirds S` is strictly less than every element of `upperOneThird S`. -/
lemma lt_of_mem_lowerTwoThirds_of_mem_upperOneThird {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) {a b : α}
    (ha : a ∈ lowerTwoThirds S hcard) (hb : b ∈ upperOneThird S hcard) :
    a < b := by
  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
  exact (S.orderEmbOfFin hcard).strictMono (by simp [Fin.lt_def]; omega)

/-- Membership in `lowerTwoThirds S` is equivalent to lying in `S` and being `≤ b_{2m}` (when
`0 < m`). -/
lemma mem_lowerTwoThirds_iff_le {S : Finset α} {m : ℕ} (hcard : S.card = 3 * m) (hm : 0 < m)
    {a : α} :
    a ∈ lowerTwoThirds S hcard ↔
      a ∈ S ∧ a ≤ S.orderEmbOfFin hcard ⟨2 * m - 1, by omega⟩ := by
  constructor
  · intro ha
    refine ⟨lowerTwoThirds_subset S hcard ha, ?_⟩
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact (S.orderEmbOfFin hcard).monotone (by simp [Fin.le_def]; omega)
  · rintro ⟨haS, hale⟩
    have hmem : a ∈ Finset.image (S.orderEmbOfFin hcard) Finset.univ := by
      rwa [Finset.image_orderEmbOfFin_univ]
    rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
    have hk : k.1 ≤ 2 * m - 1 := by
      have := (S.orderEmbOfFin hcard).le_iff_le.mp hale
      simpa [Fin.le_def] using this
    exact Finset.mem_image.mpr ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩

/-- Membership in `upperOneThird S` is equivalent to lying in `S` and being `≥ b_{2m+1}` (when
`0 < m`). -/
lemma mem_upperOneThird_iff_ge {S : Finset α} {m : ℕ} (hcard : S.card = 3 * m) (hm : 0 < m)
    {a : α} :
    a ∈ upperOneThird S hcard ↔
      a ∈ S ∧ S.orderEmbOfFin hcard ⟨2 * m, by omega⟩ ≤ a := by
  constructor
  · intro ha
    refine ⟨upperOneThird_subset S hcard ha, ?_⟩
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact (S.orderEmbOfFin hcard).monotone (by simp [Fin.le_def])
  · rintro ⟨haS, hage⟩
    have hmem : a ∈ Finset.image (S.orderEmbOfFin hcard) Finset.univ := by
      rwa [Finset.image_orderEmbOfFin_univ]
    rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
    have hk : 2 * m ≤ k.1 := by
      have := (S.orderEmbOfFin hcard).le_iff_le.mp hage
      simpa [Fin.le_def] using this
    refine Finset.mem_image.mpr ⟨⟨k.1 - 2 * m, by omega⟩, Finset.mem_univ _, ?_⟩
    congr 1
    ext
    simp [Nat.add_sub_of_le hk]

end

end OrderStatisticSets

section OrderStatisticSums

variable {α : Type*} [AddCommMonoid α] [LinearOrder α]

@[expose] public section

/-- The sum `S₁ = ∑_{k=1}^{2m} b_k` of the smallest `2m` elements of a finset `S` (where
`m = S.card / 3`), defined via its canonical sorted enumeration `S.sort`. -/
def lowerTwoThirdsSum (S : Finset α) : α :=
  (S.sort.take (2 * (S.card / 3))).sum

/-- The sum `S₂ = ∑_{k=2m+1}^{3m} b_k` of the remaining largest elements of a finset `S`
(starting after the first `2 * (S.card / 3)` elements in sorted order). -/
def upperOneThirdSum (S : Finset α) : α :=
  (S.sort.drop (2 * (S.card / 3))).sum

lemma lowerTwoThirdsSum_def (S : Finset α) :
    lowerTwoThirdsSum S = (S.sort.take (2 * (S.card / 3))).sum :=
  rfl

lemma upperOneThirdSum_def (S : Finset α) :
    upperOneThirdSum S = (S.sort.drop (2 * (S.card / 3))).sum :=
  rfl

/-- `S₁ + S₂ = ∑ a ∈ S, a` for any finset `S`. -/
@[simp]
lemma lowerTwoThirdsSum_add_upperOneThirdSum (S : Finset α) :
    lowerTwoThirdsSum S + upperOneThirdSum S = ∑ a ∈ S, a := by
  rw [lowerTwoThirdsSum_def, upperOneThirdSum_def, ← List.sum_append, List.take_append_drop,
    ← Multiset.sum_coe, Finset.sort_eq]
  exact Finset.sum_val S

/-- Formula for `lowerTwoThirdsSum S` via `orderEmbOfFin` when `S.card = 3 * m`. -/
lemma lowerTwoThirdsSum_eq_sum_orderEmbOfFin {S : Finset α} {m : ℕ} (hcard : S.card = 3 * m) :
    lowerTwoThirdsSum S =
      ∑ i : Fin (2 * m), S.orderEmbOfFin hcard ⟨i.1, by omega⟩ := by
  rw [lowerTwoThirdsSum_def, hcard, Nat.mul_div_right m (by omega)]
  have hlen : S.sort.length = 3 * m := by rw [Finset.length_sort, hcard]
  have htake : S.sort.take (2 * m) =
      (List.finRange (2 * m)).map fun i : Fin (2 * m) ↦
        S.orderEmbOfFin hcard ⟨i.1, by omega⟩ := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi₁ hi₂
      simp only [List.getElem_take, List.getElem_map, List.getElem_finRange,
        Finset.orderEmbOfFin_apply, Fin.getElem_fin, Fin.val_cast]
  rw [htake, ← Fin.sum_univ_def]

/-- Formula for `upperOneThirdSum S` via `orderEmbOfFin` when `S.card = 3 * m`. -/
lemma upperOneThirdSum_eq_sum_orderEmbOfFin {S : Finset α} {m : ℕ} (hcard : S.card = 3 * m) :
    upperOneThirdSum S =
      ∑ i : Fin m, S.orderEmbOfFin hcard ⟨2 * m + i.1, by omega⟩ := by
  rw [upperOneThirdSum_def, hcard, Nat.mul_div_right m (by omega)]
  have hlen : S.sort.length = 3 * m := by rw [Finset.length_sort, hcard]
  have hdrop : S.sort.drop (2 * m) =
      (List.finRange m).map fun i : Fin m ↦
        S.orderEmbOfFin hcard ⟨2 * m + i.1, by omega⟩ := by
    apply List.ext_getElem
    · simp [hlen]; omega
    · intro i hi₁ hi₂
      simp only [List.getElem_drop, List.getElem_map, List.getElem_finRange,
        Finset.orderEmbOfFin_apply, Fin.getElem_fin, Fin.val_cast]
  rw [hdrop, ← Fin.sum_univ_def]

/-- The sum of elements in `lowerTwoThirds S` equals `lowerTwoThirdsSum S`. -/
lemma sum_lowerTwoThirds (S : Finset α) {m : ℕ} (hcard : S.card = 3 * m) :
    ∑ a ∈ lowerTwoThirds S hcard, a = lowerTwoThirdsSum S := by
  rw [lowerTwoThirds_def, Finset.sum_image, lowerTwoThirdsSum_eq_sum_orderEmbOfFin hcard]
  intro i _ j _ hij
  have h := (S.orderEmbOfFin hcard).injective hij
  exact Fin.ext (by simpa using congrArg Fin.val h)

/-- The sum of elements in `upperOneThird S` equals `upperOneThirdSum S`. -/
lemma sum_upperOneThird (S : Finset α) {m : ℕ} (hcard : S.card = 3 * m) :
    ∑ a ∈ upperOneThird S hcard, a = upperOneThirdSum S := by
  rw [upperOneThird_def, Finset.sum_image, upperOneThirdSum_eq_sum_orderEmbOfFin hcard]
  intro i _ j _ hij
  have h := (S.orderEmbOfFin hcard).injective hij
  have hv : 2 * m + i.1 = 2 * m + j.1 := by simpa using congrArg Fin.val h
  exact Fin.ext (by omega)

end

end OrderStatisticSums

section SubsetSumComparison

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]

public section

/-- General order-statistic comparison: if `A, B` have the same cardinality and every element
of `A \ B` is strictly less than every element of `B \ A`, then `∑ A ≤ ∑ B`. -/
lemma sum_le_sum_of_lt_sdiff {A B : Finset α} (hcard : A.card = B.card)
    (hlt : ∀ a ∈ A \ B, ∀ b ∈ B \ A, a < b) :
    ∑ a ∈ A, a ≤ ∑ b ∈ B, b := by
  have hdisjA : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hdisjB : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hA : A = (A ∩ B) ∪ (A \ B) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hB : B = (A ∩ B) ∪ (B \ A) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hcard_sdiff : (A \ B).card = (B \ A).card := by
    have h1 : A.card = (A ∩ B).card + (A \ B).card := by
      conv_lhs => rw [hA]
      exact Finset.card_union_of_disjoint hdisjA
    have h2 : B.card = (A ∩ B).card + (B \ A).card := by
      conv_lhs => rw [hB]
      exact Finset.card_union_of_disjoint hdisjB
    omega
  have hsumA_split : ∑ a ∈ A, a = ∑ a ∈ A ∩ B, a + ∑ a ∈ A \ B, a := by
    conv_lhs => rw [hA]
    exact Finset.sum_union hdisjA
  have hsumB_split : ∑ b ∈ B, b = ∑ b ∈ A ∩ B, b + ∑ b ∈ B \ A, b := by
    conv_lhs => rw [hB]
    exact Finset.sum_union hdisjB
  rw [hsumA_split, hsumB_split]
  apply add_le_add_right
  set k := (A \ B).card
  have h1 : (A \ B).card = k := rfl
  have h2 : (B \ A).card = k := hcard_sdiff.symm
  have hsumA : ∑ a ∈ A \ B, a = ∑ i : Fin k, (A \ B).orderEmbOfFin h1 i := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ (A \ B) h1]
    exact Finset.sum_image fun i _ j _ hij ↦ ((A \ B).orderEmbOfFin h1).injective hij
  have hsumB : ∑ b ∈ B \ A, b = ∑ i : Fin k, (B \ A).orderEmbOfFin h2 i := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ (B \ A) h2]
    exact Finset.sum_image fun i _ j _ hij ↦ ((B \ A).orderEmbOfFin h2).injective hij
  rw [hsumA, hsumB]
  exact Finset.sum_le_sum fun i _ ↦
    le_of_lt (hlt _ ((A \ B).orderEmbOfFin_mem h1 i) _ ((B \ A).orderEmbOfFin_mem h2 i))

/-- Strict version of `sum_le_sum_of_lt_sdiff`: if `A ≠ B`, then `∑ A < ∑ B`. -/
lemma sum_lt_sum_of_lt_sdiff {A B : Finset α} (hcard : A.card = B.card)
    (hlt : ∀ a ∈ A \ B, ∀ b ∈ B \ A, a < b) (hne : A ≠ B) :
    ∑ a ∈ A, a < ∑ b ∈ B, b := by
  have hdisjA : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hdisjB : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hA : A = (A ∩ B) ∪ (A \ B) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hB : B = (A ∩ B) ∪ (B \ A) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hcard_sdiff : (A \ B).card = (B \ A).card := by
    have h1 : A.card = (A ∩ B).card + (A \ B).card := by
      conv_lhs => rw [hA]
      exact Finset.card_union_of_disjoint hdisjA
    have h2 : B.card = (A ∩ B).card + (B \ A).card := by
      conv_lhs => rw [hB]
      exact Finset.card_union_of_disjoint hdisjB
    omega
  have hne_sdiff : (A \ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.eq_of_subset_of_card_le hemp (le_of_eq hcard.symm))
  have hsumA_split : ∑ a ∈ A, a = ∑ a ∈ A ∩ B, a + ∑ a ∈ A \ B, a := by
    conv_lhs => rw [hA]
    exact Finset.sum_union hdisjA
  have hsumB_split : ∑ b ∈ B, b = ∑ b ∈ A ∩ B, b + ∑ b ∈ B \ A, b := by
    conv_lhs => rw [hB]
    exact Finset.sum_union hdisjB
  rw [hsumA_split, hsumB_split]
  apply add_lt_add_right
  set k := (A \ B).card
  have hkpos : 0 < k := Finset.card_pos.mpr hne_sdiff
  have h1 : (A \ B).card = k := rfl
  have h2 : (B \ A).card = k := hcard_sdiff.symm
  have hsumA : ∑ a ∈ A \ B, a = ∑ i : Fin k, (A \ B).orderEmbOfFin h1 i := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ (A \ B) h1]
    exact Finset.sum_image fun i _ j _ hij ↦ ((A \ B).orderEmbOfFin h1).injective hij
  have hsumB : ∑ b ∈ B \ A, b = ∑ i : Fin k, (B \ A).orderEmbOfFin h2 i := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ (B \ A) h2]
    exact Finset.sum_image fun i _ j _ hij ↦ ((B \ A).orderEmbOfFin h2).injective hij
  rw [hsumA, hsumB]
  exact Finset.sum_lt_sum
    (fun i _ ↦ le_of_lt (hlt _ ((A \ B).orderEmbOfFin_mem h1 i) _
      ((B \ A).orderEmbOfFin_mem h2 i)))
    ⟨⟨0, hkpos⟩, Finset.mem_univ _,
      hlt _ ((A \ B).orderEmbOfFin_mem h1 _) _ ((B \ A).orderEmbOfFin_mem h2 _)⟩

/-- Among all `2m`-element subsets `A ⊆ S` (where `S.card = 3 * m`), `lowerTwoThirds S` minimizes
the sum. -/
lemma lowerTwoThirdsSum_le_sum {S A : Finset α} {m : ℕ} (hcard : S.card = 3 * m)
    (hsub : A ⊆ S) (hA : A.card = 2 * m) :
    lowerTwoThirdsSum S ≤ ∑ a ∈ A, a := by
  rw [← sum_lowerTwoThirds S hcard]
  apply sum_le_sum_of_lt_sdiff
  · rw [card_lowerTwoThirds S hcard, hA]
  · intro a ha b hb
    have haL : a ∈ lowerTwoThirds S hcard := (Finset.mem_sdiff.mp ha).1
    have hbS : b ∈ S := hsub (Finset.mem_sdiff.mp hb).1
    have hbnotL : b ∉ lowerTwoThirds S hcard := (Finset.mem_sdiff.mp hb).2
    have hbU : b ∈ upperOneThird S hcard := by
      have hmem : b ∈ lowerTwoThirds S hcard ∪ upperOneThird S hcard := by
        rwa [lowerTwoThirds_union_upperOneThird S hcard]
      exact (Finset.mem_union.mp hmem).resolve_left hbnotL
    exact lt_of_mem_lowerTwoThirds_of_mem_upperOneThird hcard haL hbU

/-- Equality in `lowerTwoThirdsSum_le_sum` holds iff `A = lowerTwoThirds S hcard`. -/
lemma lowerTwoThirdsSum_eq_sum_iff {S A : Finset α} {m : ℕ} (hcard : S.card = 3 * m)
    (hsub : A ⊆ S) (hA : A.card = 2 * m) :
    lowerTwoThirdsSum S = ∑ a ∈ A, a ↔ A = lowerTwoThirds S hcard := by
  constructor
  · intro heq
    by_contra hne
    have hlt : ∑ a ∈ lowerTwoThirds S hcard, a < ∑ a ∈ A, a := by
      apply sum_lt_sum_of_lt_sdiff
      · rw [card_lowerTwoThirds S hcard, hA]
      · intro a ha b hb
        have haL : a ∈ lowerTwoThirds S hcard := (Finset.mem_sdiff.mp ha).1
        have hbS : b ∈ S := hsub (Finset.mem_sdiff.mp hb).1
        have hbnotL : b ∉ lowerTwoThirds S hcard := (Finset.mem_sdiff.mp hb).2
        have hbU : b ∈ upperOneThird S hcard := by
          have hmem : b ∈ lowerTwoThirds S hcard ∪ upperOneThird S hcard := by
            rwa [lowerTwoThirds_union_upperOneThird S hcard]
          exact (Finset.mem_union.mp hmem).resolve_left hbnotL
        exact lt_of_mem_lowerTwoThirds_of_mem_upperOneThird hcard haL hbU
      · exact Ne.symm hne
    rw [sum_lowerTwoThirds S hcard] at hlt
    exact (ne_of_lt hlt) heq
  · rintro rfl
    exact (sum_lowerTwoThirds S hcard).symm

/-- Among all `m`-element subsets `B ⊆ S` (where `S.card = 3 * m`), `upperOneThird S` maximizes
the sum. -/
lemma sum_le_upperOneThirdSum {S B : Finset α} {m : ℕ} (hcard : S.card = 3 * m)
    (hsub : B ⊆ S) (hB : B.card = m) :
    ∑ b ∈ B, b ≤ upperOneThirdSum S := by
  rw [← sum_upperOneThird S hcard]
  apply sum_le_sum_of_lt_sdiff
  · rw [hB, card_upperOneThird S hcard]
  · intro a ha b hb
    have hbU : b ∈ upperOneThird S hcard := (Finset.mem_sdiff.mp hb).1
    have haS : a ∈ S := hsub (Finset.mem_sdiff.mp ha).1
    have hanotU : a ∉ upperOneThird S hcard := (Finset.mem_sdiff.mp ha).2
    have haL : a ∈ lowerTwoThirds S hcard := by
      have hmem : a ∈ lowerTwoThirds S hcard ∪ upperOneThird S hcard := by
        rwa [lowerTwoThirds_union_upperOneThird S hcard]
      exact (Finset.mem_union.mp hmem).resolve_right hanotU
    exact lt_of_mem_lowerTwoThirds_of_mem_upperOneThird hcard haL hbU

/-- Equality in `sum_le_upperOneThirdSum` holds iff `B = upperOneThird S hcard`. -/
lemma sum_eq_upperOneThirdSum_iff {S B : Finset α} {m : ℕ} (hcard : S.card = 3 * m)
    (hsub : B ⊆ S) (hB : B.card = m) :
    ∑ b ∈ B, b = upperOneThirdSum S ↔ B = upperOneThird S hcard := by
  constructor
  · intro heq
    by_contra hne
    have hlt : ∑ b ∈ B, b < ∑ b ∈ upperOneThird S hcard, b := by
      apply sum_lt_sum_of_lt_sdiff
      · rw [hB, card_upperOneThird S hcard]
      · intro a ha b hb
        have hbU : b ∈ upperOneThird S hcard := (Finset.mem_sdiff.mp hb).1
        have haS : a ∈ S := hsub (Finset.mem_sdiff.mp ha).1
        have hanotU : a ∉ upperOneThird S hcard := (Finset.mem_sdiff.mp ha).2
        have haL : a ∈ lowerTwoThirds S hcard := by
          have hmem : a ∈ lowerTwoThirds S hcard ∪ upperOneThird S hcard := by
            rwa [lowerTwoThirds_union_upperOneThird S hcard]
          exact (Finset.mem_union.mp hmem).resolve_right hanotU
        exact lt_of_mem_lowerTwoThirds_of_mem_upperOneThird hcard haL hbU
      · exact hne
    rw [sum_upperOneThird S hcard] at hlt
    exact (ne_of_lt hlt) heq
  · rintro rfl
    exact sum_upperOneThird S hcard

end

end SubsetSumComparison

section SumTriplePartition

variable {α : Type*}

@[expose] public section

/-- A finite partition `P` of `S : Finset α` is a sum-triple partition if every part `t ∈ P.parts`
is a sum-triple `{x, y, z}` with `x + y = z`. -/
def IsSumTriplePartition [DecidableEq α] [Add α] {S : Finset α} (P : Finpartition S) : Prop :=
  ∀ t ∈ P.parts, IsSumTriple t

lemma isSumTriplePartition_def [DecidableEq α] [Add α] {S : Finset α} (P : Finpartition S) :
    IsSumTriplePartition P ↔ ∀ t ∈ P.parts, IsSumTriple t :=
  Iff.rfl

/-- Decidability of `IsSumTriplePartition` when `α` has decidable equality and
addition. -/
instance instDecidableIsSumTriplePartition [DecidableEq α] [Add α] {S : Finset α}
    (P : Finpartition S) : Decidable (IsSumTriplePartition P) := by
  unfold IsSumTriplePartition
  infer_instance

/-- The finite set of all sum-triple partitions of a finset `S`. -/
def sumTriplePartitions [DecidableEq α] [Add α] (S : Finset α) : Finset (Finpartition S) :=
  Finset.univ.filter IsSumTriplePartition

/-- The number of sum-triple partitions of a finset `S`. -/
def sumTriplePartitionCount [DecidableEq α] [Add α] (S : Finset α) : ℕ :=
  (sumTriplePartitions S).card

lemma sumTriplePartitions_def [DecidableEq α] [Add α] (S : Finset α) :
    sumTriplePartitions S = Finset.univ.filter IsSumTriplePartition :=
  rfl

lemma sumTriplePartitionCount_def [DecidableEq α] [Add α] (S : Finset α) :
    sumTriplePartitionCount S = (sumTriplePartitions S).card :=
  rfl

@[simp, grind =]
lemma mem_sumTriplePartitions [DecidableEq α] [Add α] {S : Finset α} {P : Finpartition S} :
    P ∈ sumTriplePartitions S ↔ IsSumTriplePartition P := by
  simp [sumTriplePartitions]

/-- Every sum-triple partition of `S` has cardinality of `S` equal to `3 * P.parts.card`. -/
lemma IsSumTriplePartition.card_eq_three_mul [DecidableEq α] [Add α] {S : Finset α}
    {P : Finpartition S} (hP : IsSumTriplePartition P) :
    S.card = 3 * P.parts.card := by
  rw [← P.sum_card_parts]
  have hsum : ∑ t ∈ P.parts, t.card = ∑ _t ∈ P.parts, 3 :=
    Finset.sum_congr rfl fun t ht ↦ (hP t ht).1
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- If `S.card = 3 * m` and `P` is a sum-triple partition of `S`, then `P.parts.card = m`. -/
lemma IsSumTriplePartition.card_parts_eq [DecidableEq α] [Add α] {S : Finset α} {m : ℕ}
    {P : Finpartition S} (hP : IsSumTriplePartition P) (hcard : S.card = 3 * m) :
    P.parts.card = m := by
  have h := hP.card_eq_three_mul
  omega

/-- The set of maximum elements (`z_i`) of all parts of a partition `P` of `S`. -/
def sumTripleMaxSet [LinearOrder α] {S : Finset α}
    (P : Finpartition S) : Finset α :=
  P.parts.biUnion fun t ↦ if h : t.Nonempty then {t.max' h} else ∅

/-- The set of non-maximal elements (`x_i, y_i`) of all parts of a partition `P` of `S`. -/
def sumTripleSmallSet [LinearOrder α] {S : Finset α}
    (P : Finpartition S) : Finset α :=
  P.parts.biUnion fun t ↦ if h : t.Nonempty then t.erase (t.max' h) else ∅

lemma sumTripleMaxSet_def [LinearOrder α] {S : Finset α}
    (P : Finpartition S) :
    sumTripleMaxSet P =
      P.parts.biUnion fun t ↦ if h : t.Nonempty then {t.max' h} else ∅ :=
  rfl

lemma sumTripleSmallSet_def [LinearOrder α] {S : Finset α}
    (P : Finpartition S) :
    sumTripleSmallSet P =
      P.parts.biUnion fun t ↦ if h : t.Nonempty then t.erase (t.max' h) else ∅ :=
  rfl

/-- Membership characterization for `sumTripleMaxSet P`: `a` lies in `sumTripleMaxSet P` iff it is
the maximum element of some sum-triple part of `P`. -/
lemma mem_sumTripleMaxSet_iff [LinearOrder α] [Add α] {S : Finset α}
    {P : Finpartition S} (hP : IsSumTriplePartition P) {a : α} :
    a ∈ sumTripleMaxSet P ↔
      ∃ t : Finset α, ∃ ht : t ∈ P.parts, t.max' (hP t ht).nonempty = a := by
  simp only [sumTripleMaxSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, ha⟩
    have hne := (hP t ht).nonempty
    rw [dite_eq_left_of_eq_true (eq_true hne), Finset.mem_singleton] at ha
    exact ⟨t, ht, ha.symm⟩
  · rintro ⟨t, ht, hmax⟩
    have hne := (hP t ht).nonempty
    exact ⟨t, ht, by
      rw [dite_eq_left_of_eq_true (eq_true hne), Finset.mem_singleton]
      exact hmax.symm⟩

/-- Membership characterization for `sumTripleSmallSet P`: `a` lies in `sumTripleSmallSet P` iff it
is one of the two smaller elements of some sum-triple part of `P`. -/
lemma mem_sumTripleSmallSet_iff [LinearOrder α] [Add α] {S : Finset α}
    {P : Finpartition S} (hP : IsSumTriplePartition P) {a : α} :
    a ∈ sumTripleSmallSet P ↔
      ∃ t : Finset α, ∃ ht : t ∈ P.parts, a ∈ t.erase (t.max' (hP t ht).nonempty) := by
  simp only [sumTripleSmallSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, ha⟩
    have hne := (hP t ht).nonempty
    rw [dite_eq_left_of_eq_true (eq_true hne)] at ha
    exact ⟨t, ht, ha⟩
  · rintro ⟨t, ht, ha⟩
    have hne := (hP t ht).nonempty
    exact ⟨t, ht, by rwa [dite_eq_left_of_eq_true (eq_true hne)]⟩

/-- `sumTripleMaxSet P` is a subset of `S`. -/
lemma sumTripleMaxSet_subset [LinearOrder α] {S : Finset α}
    {P : Finpartition S} : sumTripleMaxSet P ⊆ S := by
  intro a ha
  rcases Finset.mem_biUnion.mp ha with ⟨t, ht, hat⟩
  split_ifs at hat with hne
  · rw [Finset.mem_singleton] at hat
    subst hat
    exact P.le ht (Finset.max'_mem t hne)
  · simp at hat

/-- `sumTripleSmallSet P` is a subset of `S`. -/
lemma sumTripleSmallSet_subset [LinearOrder α] {S : Finset α}
    {P : Finpartition S} : sumTripleSmallSet P ⊆ S := by
  intro a ha
  rcases Finset.mem_biUnion.mp ha with ⟨t, ht, hat⟩
  split_ifs at hat with hne
  · exact P.le ht (Finset.mem_of_mem_erase hat)
  · simp at hat

/-- `sumTripleSmallSet P` and `sumTripleMaxSet P` are disjoint for any sum-triple partition `P`. -/
lemma disjoint_sumTripleSmallSet_sumTripleMaxSet [LinearOrder α] [Add α]
    {S : Finset α} {P : Finpartition S} (hP : IsSumTriplePartition P) :
    Disjoint (sumTripleSmallSet P) (sumTripleMaxSet P) := by
  rw [Finset.disjoint_left]
  intro a haS haM
  rcases (mem_sumTripleSmallSet_iff hP).mp haS with ⟨t₁, ht₁, ha₁⟩
  rcases (mem_sumTripleMaxSet_iff hP).mp haM with ⟨t₂, ht₂, ha₂⟩
  have h1 : a ∈ t₁ := Finset.mem_of_mem_erase ha₁
  have h2 : a ∈ t₂ := ha₂ ▸ Finset.max'_mem t₂ (hP t₂ ht₂).nonempty
  have heq : t₁ = t₂ := P.eq_of_mem_parts ht₁ ht₂ h1 h2
  subst heq
  exact (Finset.ne_of_mem_erase ha₁) ha₂.symm

/-- `sumTripleSmallSet P` and `sumTripleMaxSet P` partition `S` for any sum-triple partition `P`. -/
lemma sumTripleSmallSet_union_sumTripleMaxSet [LinearOrder α] [Add α]
    {S : Finset α} {P : Finpartition S} (hP : IsSumTriplePartition P) :
    sumTripleSmallSet P ∪ sumTripleMaxSet P = S := by
  apply Finset.Subset.antisymm
  · exact Finset.union_subset sumTripleSmallSet_subset sumTripleMaxSet_subset
  · intro a ha
    rcases P.exists_mem ha with ⟨t, ht, hat⟩
    have hne := (hP t ht).nonempty
    by_cases hmax : a = t.max' hne
    · exact Finset.mem_union_right _ ((mem_sumTripleMaxSet_iff hP).mpr ⟨t, ht, hmax.symm⟩)
    · exact Finset.mem_union_left _
        ((mem_sumTripleSmallSet_iff hP).mpr ⟨t, ht, Finset.mem_erase.mpr ⟨hmax, hat⟩⟩)

/-- `sumTripleMaxSet P` has cardinality `P.parts.card`. -/
lemma card_sumTripleMaxSet [LinearOrder α] [Add α] {S : Finset α}
    {P : Finpartition S} (hP : IsSumTriplePartition P) :
    (sumTripleMaxSet P).card = P.parts.card := by
  rw [sumTripleMaxSet, Finset.card_biUnion]
  · have hsum :
        ∑ t ∈ P.parts, (if h : t.Nonempty then ({t.max' h} : Finset α) else ∅).card =
          ∑ _t ∈ P.parts, 1 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [dite_eq_left_of_eq_true (eq_true (hP t ht).nonempty), Finset.card_singleton]
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
  · intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [dite_eq_left_of_eq_true (eq_true (hP t₁ ht₁).nonempty),
      dite_eq_left_of_eq_true (eq_true (hP t₂ ht₂).nonempty)]
    exact Disjoint.mono (Finset.singleton_subset_iff.mpr (Finset.max'_mem _ _))
      (Finset.singleton_subset_iff.mpr (Finset.max'_mem _ _))
      (P.disjoint ht₁ ht₂ hne)

/-- `sumTripleSmallSet P` has cardinality `2 * P.parts.card`. -/
lemma card_sumTripleSmallSet [LinearOrder α] [Add α] {S : Finset α}
    {P : Finpartition S} (hP : IsSumTriplePartition P) :
    (sumTripleSmallSet P).card = 2 * P.parts.card := by
  rw [sumTripleSmallSet, Finset.card_biUnion]
  · have hsum :
        ∑ t ∈ P.parts, (if h : t.Nonempty then t.erase (t.max' h) else ∅).card =
          ∑ _t ∈ P.parts, 2 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [dite_eq_left_of_eq_true (eq_true (hP t ht).nonempty), (hP t ht).card_erase_max']
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [dite_eq_left_of_eq_true (eq_true (hP t₁ ht₁).nonempty),
      dite_eq_left_of_eq_true (eq_true (hP t₂ ht₂).nonempty)]
    exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      (P.disjoint ht₁ ht₂ hne)

/-- In a sum-triple partition of positive elements, the sum of the non-maximal elements equals the
sum of the maximal elements (`∑ (x_i + y_i) = ∑ z_i`). -/
lemma IsSumTriplePartition.sum_smallSet_eq_sum_maxSet [AddCommMonoid α]
    [LinearOrder α] [IsOrderedCancelAddMonoid α] {S : Finset α} {P : Finpartition S}
    (hP : IsSumTriplePartition P) (hpos : ∀ a ∈ S, (0 : α) < a) :
    ∑ a ∈ sumTripleSmallSet P, a = ∑ a ∈ sumTripleMaxSet P, a := by
  rw [sumTripleSmallSet, Finset.sum_biUnion, sumTripleMaxSet, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hne := (hP t ht).nonempty
    rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_left_of_eq_true (eq_true hne),
      Finset.sum_singleton]
    exact (hP t ht).sum_erase_max'_eq_max' (fun a ha ↦ hpos a (P.le ht ha))
  · intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [dite_eq_left_of_eq_true (eq_true (hP t₁ ht₁).nonempty),
      dite_eq_left_of_eq_true (eq_true (hP t₂ ht₂).nonempty)]
    exact Disjoint.mono (Finset.singleton_subset_iff.mpr (Finset.max'_mem _ _))
      (Finset.singleton_subset_iff.mpr (Finset.max'_mem _ _))
      (P.disjoint ht₁ ht₂ hne)
  · intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [dite_eq_left_of_eq_true (eq_true (hP t₁ ht₁).nonempty),
      dite_eq_left_of_eq_true (eq_true (hP t₂ ht₂).nonempty)]
    exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      (P.disjoint ht₁ ht₂ hne)

/-- The sum of all elements in `S` equals twice the sum of the maximal elements in any sum-triple
partition of positive elements. -/
lemma IsSumTriplePartition.sum_eq_two_mul_sum_maxSet [AddCommMonoid α]
    [LinearOrder α] [IsOrderedCancelAddMonoid α] {S : Finset α} {P : Finpartition S}
    (hP : IsSumTriplePartition P) (hpos : ∀ a ∈ S, (0 : α) < a) :
    ∑ a ∈ S, a = (∑ a ∈ sumTripleMaxSet P, a) + (∑ a ∈ sumTripleMaxSet P, a) := by
  conv_lhs => rw [← sumTripleSmallSet_union_sumTripleMaxSet hP]
  rw [Finset.sum_union (disjoint_sumTripleSmallSet_sumTripleMaxSet hP),
    hP.sum_smallSet_eq_sum_maxSet hpos]

/-- If a finite set `S` of positive elements in a linearly ordered cancellative additive
commutative monoid admits a sum-triple partition, then `lowerTwoThirdsSum S ≤ upperOneThirdSum S`
(i.e. `S₁ ≤ S₂`). -/
theorem IsSumTriplePartition.lowerTwoThirdsSum_le_upperOneThirdSum
    [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α] {S : Finset α}
    {P : Finpartition S} (hP : IsSumTriplePartition P) (hpos : ∀ a ∈ S, (0 : α) < a) :
    lowerTwoThirdsSum S ≤ upperOneThirdSum S := by
  have hcard : S.card = 3 * P.parts.card := hP.card_eq_three_mul
  have h1 : lowerTwoThirdsSum S ≤ ∑ a ∈ sumTripleSmallSet P, a :=
    lowerTwoThirdsSum_le_sum hcard sumTripleSmallSet_subset (card_sumTripleSmallSet hP)
  have h2 : ∑ a ∈ sumTripleMaxSet P, a ≤ upperOneThirdSum S :=
    sum_le_upperOneThirdSum hcard sumTripleMaxSet_subset (card_sumTripleMaxSet hP)
  rw [hP.sum_smallSet_eq_sum_maxSet hpos] at h1
  exact le_trans h1 h2

/-- Necessary congruence condition for `{1, 2, ..., 3n}`: if `Finset.Icc 1 (3 * n)` admits a
sum-triple partition, then `n % 4 = 0` or `n % 4 = 1`. -/
theorem IsSumTriplePartition.mod_four_eq_zero_or_one_Icc {n : ℕ}
    {P : Finpartition (Finset.Icc 1 (3 * n))} (hP : IsSumTriplePartition P) :
    n % 4 = 0 ∨ n % 4 = 1 := by
  have hpos : ∀ a ∈ Finset.Icc 1 (3 * n), 0 < a := fun a ha ↦ by
    have := (Finset.mem_Icc.mp ha).1; omega
  have hsum := hP.sum_eq_two_mul_sum_maxSet hpos
  have hgauss : 2 * ∑ a ∈ Finset.Icc 1 (3 * n), a = 3 * n * (3 * n + 1) := by
    have h1 : ∑ a ∈ Finset.Icc 1 (3 * n), a = ∑ i ∈ Finset.range (3 * n + 1), i := by
      have hsub : Finset.range (3 * n + 1) = insert 0 (Finset.Icc 1 (3 * n)) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hsub, Finset.sum_insert (by simp), zero_add]
    rw [h1, mul_comm]
    have h2 := Finset.sum_range_id_mul_two (3 * n + 1)
    simpa [Nat.mul_comm] using h2
  have h4 : 4 ∣ 3 * n * (3 * n + 1) := ⟨∑ a ∈ sumTripleMaxSet P, a, by omega⟩
  rcases h4 with ⟨q, hq⟩
  have hmod : (3 * n * (3 * n + 1)) % 4 = 0 := by omega
  have hred : (3 * (n % 4) * (3 * (n % 4) + 1)) % 4 = 0 := by
    have h1 : 3 * n * (3 * n + 1) % 4 = (3 * (n % 4) * (3 * (n % 4) + 1)) % 4 := by
      simp [Nat.mul_mod, Nat.add_mod]
    omega
  have hn4 : n % 4 < 4 := Nat.mod_lt n (by omega)
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with
    h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rw [h] at hred; simp at hred
  · rw [h] at hred; simp at hred

end

end SumTriplePartition

section Nickerson

public section

/-- A Nickerson sequence of order `n` is a sequence `a : Fin (2 * n) → ℕ` containing every
integer `i ∈ {1, ..., n}` exactly twice, at positions `p₁ < p₂` with `p₂ - p₁ = i` (i.e.,
separated by `i - 1` other terms). -/
@[expose] def IsNickersonSeq (n : ℕ) (a : Fin (2 * n) → ℕ) : Prop :=
  (∀ k : Fin (2 * n), 1 ≤ a k ∧ a k ≤ n) ∧
  ∀ i ∈ Finset.Icc 1 n, ∃ p₁ p₂ : Fin (2 * n),
    p₁.1 + i = p₂.1 ∧ (Finset.univ.filter fun k ↦ a k = i) = {p₁, p₂}

lemma isNickersonSeq_def (n : ℕ) (a : Fin (2 * n) → ℕ) :
    IsNickersonSeq n a ↔
      (∀ k : Fin (2 * n), 1 ≤ a k ∧ a k ≤ n) ∧
      ∀ i ∈ Finset.Icc 1 n, ∃ p₁ p₂ : Fin (2 * n),
        p₁.1 + i = p₂.1 ∧ (Finset.univ.filter fun k ↦ a k = i) = {p₁, p₂} :=
  Iff.rfl

/-- Helper giving the `i`-th part `{i, p₁(i) + n + 1, p₂(i) + n + 1}` associated to a Nickerson
sequence `a`. -/
@[expose] def nickersonPart (n : ℕ) (a : Fin (2 * n) → ℕ) (i : ℕ) : Finset ℕ :=
  insert i ((Finset.univ.filter fun k : Fin (2 * n) ↦ a k = i).image fun k ↦ k.1 + 1 + n)

/-- From any Nickerson sequence `a` of order `n`, the triples `{i, p₁(i) + n + 1, p₂(i) + n + 1}`
(with 0-indexed positions `p₁, p₂ : Fin (2 * n)`, corresponding to 1-indexed positions
`p₁ + 1, p₂ + 1 ∈ {1, ..., 2n}`) form a partition of `{1, ..., 3n}`. -/
def IsNickersonSeq.toSumTriplePartition {n : ℕ} {a : Fin (2 * n) → ℕ}
    (ha : IsNickersonSeq n a) : Finpartition (Finset.Icc 1 (3 * n)) where
  parts := (Finset.Icc 1 n).image (nickersonPart n a)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro t₁ ht₁ t₂ ht₂ hne
    rcases Finset.mem_image.mp ht₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨i₂, hi₂, rfl⟩
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
    change Disjoint (nickersonPart n a i₁) (nickersonPart n a i₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [nickersonPart, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx₁ hx₂
    have hi₁_le := (Finset.mem_Icc.mp hi₁).2
    have hi₂_le := (Finset.mem_Icc.mp hi₂).2
    rcases hx₁ with rfl | ⟨k₁, hk₁, rfl⟩
    · rcases hx₂ with h | ⟨k₂, _, h⟩
      · exact hi_ne h
      · omega
    · rcases hx₂ with h | ⟨k₂, hk₂, h⟩
      · omega
      · have hk : k₁ = k₂ := Fin.ext (by omega)
        subst hk
        exact hi_ne (hk₁.symm.trans hk₂)
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨t, ⟨i, ⟨hi1, hin⟩, rfl⟩, hxt⟩
      simp only [nickersonPart, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hxt
      rcases hxt with rfl | ⟨k, _, rfl⟩
      · omega
      · have hk_lt := k.2
        omega
    · rintro ⟨hx1, hx3n⟩
      by_cases hxn : x ≤ n
      · refine ⟨nickersonPart n a x, ⟨x, ⟨hx1, hxn⟩, rfl⟩, ?_⟩
        simp [nickersonPart]
      · let k : Fin (2 * n) := ⟨x - 1 - n, by omega⟩
        have hak := ha.1 k
        refine ⟨nickersonPart n a (a k), ⟨a k, hak, rfl⟩, ?_⟩
        simp only [nickersonPart, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        right
        exact ⟨k, rfl, by dsimp [k]; omega⟩
  bot_notMem := by
    simp only [Finset.mem_image, Finset.bot_eq_empty, not_exists, not_and]
    intro i _ h
    have : i ∈ nickersonPart n a i := by simp [nickersonPart]
    rw [h] at this
    simp at this

@[simp]
theorem IsNickersonSeq.parts_toSumTriplePartition {n : ℕ} {a : Fin (2 * n) → ℕ}
    (ha : IsNickersonSeq n a) :
    ha.toSumTriplePartition.parts = (Finset.Icc 1 n).image (nickersonPart n a) := by
  rfl

/-- The partition produced from a Nickerson sequence is a sum-triple partition. -/
theorem IsNickersonSeq.toSumTriplePartition_isSumTriplePartition {n : ℕ} {a : Fin (2 * n) → ℕ}
    (ha : IsNickersonSeq n a) : IsSumTriplePartition ha.toSumTriplePartition := by
  intro t ht
  rw [ha.parts_toSumTriplePartition, Finset.mem_image] at ht
  rcases ht with ⟨i, hi, rfl⟩
  rcases ha.2 i hi with ⟨p₁, p₂, hdiff, hfilt⟩
  have hi_bounds := Finset.mem_Icc.mp hi
  have hset : nickersonPart n a i = {i, p₁.1 + 1 + n, p₂.1 + 1 + n} := by
    simp [nickersonPart, hfilt]
  rw [hset]
  refine ⟨?_, i, p₁.1 + 1 + n, p₂.1 + 1 + n, rfl, by omega⟩
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp; omega
  · simp; omega

/-- Concrete Nickerson sequence witness of order `4`: `1, 1, 4, 2, 3, 2, 4, 3`. -/
theorem nickerson_n4_witness :
    IsNickersonSeq 4 ![1, 1, 4, 2, 3, 2, 4, 3] := by
  constructor
  · intro k
    fin_cases k <;> decide
  · intro i hi
    have hi' : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      have := Finset.mem_Icc.mp hi; omega
    rcases hi' with rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by decide, by decide⟩
    · exact ⟨⟨3, by omega⟩, ⟨5, by omega⟩, by decide, by decide⟩
    · exact ⟨⟨4, by omega⟩, ⟨7, by omega⟩, by decide, by decide⟩
    · exact ⟨⟨2, by omega⟩, ⟨6, by omega⟩, by decide, by decide⟩

/-- Not every sum-triple partition of `{1, ..., 3n}` arises from a Nickerson sequence. For `n = 5`,
the partition `{{2, 4, 6}, {1, 11, 12}, {3, 10, 13}, {5, 9, 14}, {7, 8, 15}}` of `{1, ..., 15}`
contains `{7, 8, 15}`, which has no element in `{1, ..., 5}`, whereas every part produced by
`IsNickersonSeq.toSumTriplePartition` contains an element `i ∈ {1, ..., 5}`. -/
theorem exists_sumTriplePartition_not_from_nickerson :
    ∃ P : Finpartition (Finset.Icc 1 (3 * 5)),
      IsSumTriplePartition P ∧
        ∀ (a : Fin (2 * 5) → ℕ) (ha : IsNickersonSeq 5 a),
          P ≠ ha.toSumTriplePartition := by
  let parts : Finset (Finset ℕ) :=
    {{2, 4, 6}, {1, 11, 12}, {3, 10, 13}, {5, 9, 14}, {7, 8, 15}}
  let P : Finpartition (Finset.Icc 1 (3 * 5)) :=
    { parts := parts
      supIndep := by decide
      sup_parts := by decide
      bot_notMem := by decide }
  refine ⟨P, by decide, ?_⟩
  intro a ha hEq
  have hmem : ({7, 8, 15} : Finset ℕ) ∈ ha.toSumTriplePartition.parts := by
    rw [← hEq]
    decide
  rw [ha.parts_toSumTriplePartition, Finset.mem_image] at hmem
  rcases hmem with ⟨i, hi, hti⟩
  have hi_le : i ≤ 5 := (Finset.mem_Icc.mp hi).2
  have hi_in : i ∈ ({7, 8, 15} : Finset ℕ) := by
    rw [← hti]
    simp [nickersonPart]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in
  omega

end

end Nickerson

end Papers.arxiv_2307_00303
