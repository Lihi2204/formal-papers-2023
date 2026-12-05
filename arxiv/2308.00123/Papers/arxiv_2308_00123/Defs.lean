module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Bridges, William Craig, "On the
   distribution of the norm of partitions", arXiv:2308.00123, https://arxiv.org/abs/2308.00123,
   DOI: https://doi.org/10.1007/s11139-024-00969-5. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_00123/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.MaxPartProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.ModEq
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.ModEq

/-!
# Partition Norm, Maximum Norm, Uniform Moments, and Asymptotic Constants

Core combinatorial, probabilistic, and analytic definitions and baseline theorems for the study of
the multiplicative norm of integer partitions in Bridges and Craig (`arXiv:2308.00123`).

Given an integer partition `p : n.Partition`, its norm `partitionNorm p` is the product of its
parts. On the finite set `n.Partition` of cardinality `partitionCount n`, we study the maximum norm
`maxPartitionNorm n`, the uniform probability mass function `uniformPartitionPMF n`, the uniform
expectation operator `uniformExpectation n`, the `ℓ`-th norm moments `normMoment n ℓ` and
`normMomentInt n ℓ`, and the residue-dependent asymptotic constant `momentConst ℓ n₀` (together
with its integer-indexed counterpart `momentConstInt ℓ n₀`).

## Main declarations

- Partition count and divergence: `partitionCount`, `partitionCount_def`, `partitionCount_zero`,
  `partitionCount_one`, `partitionCount_two`, `partitionCount_pos`, `partitionCount_cast_pos`,
  `partitionCount_cast_ne_zero`, `tendsto_partitionCount_atTop`.
- Partition norm and sorted-parts representation: `partitionNorm`, `partitionNorm_def`,
  `partitionNorm_zero`, `partitionNorm_one`, `partitionNorm_indiscrete`, `partitionNorm_pos`,
  `partitionNorm_eq_prod_sort`, `parts_sort_sortedGE`, `parts_sort_pairwise`, `parts_sort_sum`,
  `partitionNorm_eq_toFinsupp_prod`.
- Maximum partition norm and closed forms modulo `3`: `maxPartitionNorm`, `maxPartitionNorm_def`,
  `partitionNorm_le_maxPartitionNorm`, `exists_partitionNorm_eq_maxPartitionNorm`,
  `maxPartitionNorm_eq_sSup`, `maxPartitionNorm_pos`, `maxPartitionNorm_eq_maxPartProduct`,
  `maxPartitionNorm_of_mod_three_eq_zero`, `maxPartitionNorm_of_mod_three_eq_one`,
  `maxPartitionNorm_of_mod_three_eq_two`, `maxPartitionNorm_real_eq`,
  `maxPartitionNorm_one_ne_mod_one_formula`.
- Uniform measure, expectation, and norm moments: `uniformPartitionPMF`, `uniformExpectation`,
  `uniformExpectation_eq_integral`, `normMoment`, `normMoment_eq_div`,
  `normMoment_one_sq_le_normMoment_two`, `normMomentInt`, `normMomentInt_ofNat`,
  `normMomentInt_eq_toNat`.
- Asymptotic moment constants: `NonThreePosNat`, `momentConstFactor`, `momentConst`,
  `momentConst_mod_three`, `momentConst_three`, `momentConstFactorInt`, `momentConstInt`,
  `momentConstInt_eq_momentConst`.

## Source correspondence

Source: `main.tex` (`arXiv:2308.00123`):
- Lines 165–174: `partitionCount`, `partitionNorm`, and non-increasing list bridge
  `partitionNorm_eq_prod_sort`, `parts_sort_sortedGE`, `parts_sort_sum`.
- Proposition 1.1 (, lines 179–185): `maxPartitionNorm`,
  `maxPartitionNorm_of_mod_three_eq_zero`, `maxPartitionNorm_of_mod_three_eq_one`,
  `maxPartitionNorm_of_mod_three_eq_two`, and exact real-exponent form `maxPartitionNorm_real_eq`
  (with `n = 1` boundary sharpness `maxPartitionNorm_one_ne_mod_one_formula`).
- Lines 187–190: `uniformPartitionPMF`, `uniformExpectation`, `uniformExpectation_eq_integral`,
  `normMoment`, `normMoment_eq_div`, and `normMomentInt`.
- Theorem 1.2 constant definition (, lines 199–201, and Table 1,
  , lines 213–228): `momentConstFactor`, `momentConst`, `momentConst_mod_three`,
  `momentConst_three`, `momentConstFactorInt`, and `momentConstInt`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2308_00123

/-! ### Partition count `p(n)` and partition norm `N(λ)` -/

/-- The number `p(n)` of integer partitions of `n`, defined as the cardinality of `n.Partition`. -/
def partitionCount (n : ℕ) : ℕ :=
  Fintype.card n.Partition

/-- Definitional unfolding of `partitionCount`. -/
theorem partitionCount_def (n : ℕ) : partitionCount n = Fintype.card n.Partition := by
  rw [partitionCount]

@[simp, grind =]
theorem partitionCount_zero : partitionCount 0 = 1 := by
  rw [partitionCount]
  exact Fintype.card_unique

@[simp, grind =]
theorem partitionCount_one : partitionCount 1 = 1 := by
  rw [partitionCount]
  exact Fintype.card_unique

private def twoOneOnePartition : (2 : ℕ).Partition where
  parts := {1, 1}
  parts_pos {i} hi := by
    rcases Multiset.mem_cons.mp hi with rfl | hi'
    · decide
    · rw [Multiset.mem_singleton.mp hi']; decide
  parts_sum := by
    rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]

private def twoPartitionEquivBool : (2 : ℕ).Partition ≃ Bool where
  toFun p := decide (2 ∈ p.parts)
  invFun b := cond b (Nat.Partition.indiscrete 2) twoOneOnePartition
  left_inv p := by
    apply Nat.Partition.ext
    have hsub : ∀ i ∈ p.parts, i = 1 ∨ i = 2 := fun i hi ↦ by
      have hpos := p.parts_pos hi
      have hle := Nat.Partition.le_of_mem_parts hi
      omega
    by_cases h2 : 2 ∈ p.parts
    · have hp : p.parts = {2} := by
        obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h2
        have hsum0 : s.sum = 0 := by
          have := congrArg Multiset.sum hs
          rw [p.parts_sum, Multiset.sum_cons] at this
          omega
        have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
          have hmem : a ∈ p.parts := hs ▸ Multiset.mem_cons_of_mem ha
          have hpos := p.parts_pos hmem
          have hle := Multiset.le_sum_of_mem ha
          omega
        rw [hs, hs0]
        rfl
      change (cond (decide (2 ∈ p.parts)) (Nat.Partition.indiscrete 2) twoOneOnePartition).parts =
        p.parts
      rw [decide_eq_true h2, Bool.cond_true,
        Nat.Partition.indiscrete_parts (by decide : (2 : ℕ) ≠ 0), hp]
    · have h1 : ∀ i ∈ p.parts, i = 1 := fun i hi ↦ by
        rcases hsub i hi with rfl | rfl
        · rfl
        · exact absurd hi h2
      have hrep : p.parts = Multiset.replicate p.parts.card 1 :=
        Multiset.eq_replicate_card.mpr h1
      have hcard : p.parts.card = 2 := by
        have hsum := p.parts_sum
        rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
        exact hsum
      have hp : p.parts = ({1, 1} : Multiset ℕ) := by
        rw [hrep, hcard, Multiset.replicate_succ, Multiset.replicate_one, Multiset.insert_eq_cons]
      change (cond (decide (2 ∈ p.parts)) (Nat.Partition.indiscrete 2) twoOneOnePartition).parts =
        p.parts
      rw [decide_eq_false h2, Bool.cond_false, hp]
      rfl
  right_inv b := by
    cases b
    · change decide (2 ∈ twoOneOnePartition.parts) = false
      exact decide_eq_false (by decide)
    · change decide (2 ∈ (Nat.Partition.indiscrete 2).parts) = true
      rw [Nat.Partition.indiscrete_parts (by decide : (2 : ℕ) ≠ 0)]
      decide

/-- There are exactly two integer partitions of `2`, namely `(2)` and `(1, 1)`. -/
@[simp, grind =]
theorem partitionCount_two : partitionCount 2 = 2 := by
  rw [partitionCount, Fintype.card_congr twoPartitionEquivBool, Fintype.card_bool]

/-- For every natural number `n`, the partition count `partitionCount n` is strictly positive. -/
theorem partitionCount_pos (n : ℕ) : 0 < partitionCount n := by
  rw [partitionCount]
  exact Fintype.card_pos

/-- For every natural number `n`, `partitionCount n` is nonzero. -/
theorem partitionCount_ne_zero (n : ℕ) : partitionCount n ≠ 0 :=
  (partitionCount_pos n).ne'

/-- In any strictly ordered semiring `R`, `(partitionCount n : R)` is strictly positive. -/
theorem partitionCount_cast_pos {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (n : ℕ) : (0 : R) < (partitionCount n : R) :=
  Nat.cast_pos.mpr (partitionCount_pos n)

/-- In any characteristic-zero additive monoid with one `R`, `(partitionCount n : R)` is nonzero. -/
theorem partitionCount_cast_ne_zero {R : Type*} [AddMonoidWithOne R] [CharZero R] (n : ℕ) :
    (partitionCount n : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr (partitionCount_ne_zero n)

private def twoOnePartition (n : ℕ) (k : Fin (n / 2 + 1)) : n.Partition where
  parts := Multiset.replicate k.1 2 + Multiset.replicate (n - 2 * k.1) 1
  parts_pos {i} hi := by
    rcases Multiset.mem_add.mp hi with h2 | h1
    · rw [Multiset.eq_of_mem_replicate h2]; decide
    · rw [Multiset.eq_of_mem_replicate h1]; decide
  parts_sum := by
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

private lemma twoOnePartition_injective (n : ℕ) : Function.Injective (twoOnePartition n) := by
  intro j k h
  ext
  have hc := congrArg (fun p : n.Partition ↦ p.parts.count 2) h
  simpa [twoOnePartition, Multiset.count_replicate] using hc

private lemma div_two_add_one_le_partitionCount (n : ℕ) : n / 2 + 1 ≤ partitionCount n := by
  simpa [partitionCount] using Fintype.card_le_of_injective (twoOnePartition n)
    (twoOnePartition_injective n)

/-- Elementary divergence of the partition function: `(partitionCount n : ℝ) → ∞` as `n → ∞`. -/
theorem tendsto_partitionCount_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (partitionCount n : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n : ℕ ↦ ?_)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hle : (n / 2 + 1 : ℕ) ≤ partitionCount n := div_two_add_one_le_partitionCount n
  have hcast : ((n / 2 + 1 : ℕ) : ℝ) ≤ (partitionCount n : ℝ) := by exact_mod_cast hle
  have hdiv : (n : ℝ) / 2 ≤ ((n / 2 + 1 : ℕ) : ℝ) := by
    have hn : n ≤ 2 * (n / 2 + 1) := by omega
    have hnr : (n : ℝ) ≤ ((2 * (n / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast at hnr ⊢
    linarith
  exact hdiv.trans hcast

/-- The norm `N(p)` of an integer partition `p : n.Partition`, defined as the product of its
parts. -/
def partitionNorm {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.prod

/-- Definitional unfolding of `partitionNorm`. -/
theorem partitionNorm_def {n : ℕ} (p : n.Partition) : partitionNorm p = p.parts.prod := by
  rw [partitionNorm]

@[simp, grind =]
theorem partitionNorm_mk {n : ℕ} (parts : Multiset ℕ) (hpos : ∀ {i}, i ∈ parts → 0 < i)
    (hsum : parts.sum = n) :
    partitionNorm (⟨parts, hpos, hsum⟩ : n.Partition) = parts.prod := by
  rw [partitionNorm]

@[simp, grind =]
theorem partitionNorm_zero (p : (0 : ℕ).Partition) : partitionNorm p = 1 := by
  simp [partitionNorm]

@[simp, grind =]
theorem partitionNorm_one (p : (1 : ℕ).Partition) : partitionNorm p = 1 := by
  simp [partitionNorm]

@[simp, grind =]
theorem partitionNorm_indiscrete {n : ℕ} (hn : n ≠ 0) :
    partitionNorm (Nat.Partition.indiscrete n) = n := by
  simp [partitionNorm, Nat.Partition.indiscrete_parts hn]

/-- Every integer partition `p : n.Partition` has strictly positive norm `0 < partitionNorm p`. -/
theorem partitionNorm_pos {n : ℕ} (p : n.Partition) : 0 < partitionNorm p := by
  rw [partitionNorm]
  exact Multiset.prod_pos fun a ha ↦ p.parts_pos ha

/-- Every integer partition `p : n.Partition` has nonzero norm. -/
theorem partitionNorm_ne_zero {n : ℕ} (p : n.Partition) : partitionNorm p ≠ 0 :=
  (partitionNorm_pos p).ne'

/-- Expresses `partitionNorm p` as the product of the non-increasing sorted list of parts of `p`. -/
theorem partitionNorm_eq_prod_sort {n : ℕ} (p : n.Partition) :
    partitionNorm p = (p.parts.sort (· ≥ ·)).prod := by
  rw [partitionNorm, ← Multiset.prod_coe, Multiset.sort_eq]

/-- Pairwise non-increasing property of `p.parts.sort (· ≥ ·)`. -/
theorem parts_sort_pairwise {n : ℕ} (p : n.Partition) :
    (p.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort p.parts (· ≥ ·)

/-- The parts of `p : n.Partition` sorted by `(· ≥ ·)` form a non-increasing list (`SortedGE`). -/
theorem parts_sort_sortedGE {n : ℕ} (p : n.Partition) :
    (p.parts.sort (· ≥ ·)).SortedGE :=
  List.sortedGE_iff_pairwise.mpr (parts_sort_pairwise p)

/-- The non-increasing sorted list of parts of `p : n.Partition` sums to `n`. -/
theorem parts_sort_sum {n : ℕ} (p : n.Partition) :
    (p.parts.sort (· ≥ ·)).sum = n := by
  rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]

/-- Expresses `partitionNorm p` as the multiplicity-indexed `Finsupp.prod` over `p.parts`. -/
theorem partitionNorm_eq_toFinsupp_prod {n : ℕ} (p : n.Partition) :
    partitionNorm p = p.parts.toFinsupp.prod (· ^ ·) := by
  rw [partitionNorm]
  induction p.parts using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih, ← Multiset.singleton_add, Multiset.toFinsupp_add,
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Multiset.toFinsupp_singleton, Finsupp.prod_single_index (pow_zero _), pow_one, mul_comm]

/-! ### Maximum partition norm `M_n` and closed form modulo `3` -/

/-- The maximum norm `M_n = max { N(p) : p : n.Partition }` across all partitions of `n`. -/
def maxPartitionNorm (n : ℕ) : ℕ :=
  (Finset.univ : Finset n.Partition).sup' Finset.univ_nonempty partitionNorm

/-- Definitional unfolding of `maxPartitionNorm`. -/
theorem maxPartitionNorm_def (n : ℕ) :
    maxPartitionNorm n =
      (Finset.univ : Finset n.Partition).sup' Finset.univ_nonempty partitionNorm := by
  rw [maxPartitionNorm]

/-- Every partition `p : n.Partition` satisfies `partitionNorm p ≤ maxPartitionNorm n`. -/
theorem partitionNorm_le_maxPartitionNorm {n : ℕ} (p : n.Partition) :
    partitionNorm p ≤ maxPartitionNorm n := by
  rw [maxPartitionNorm]
  exact Finset.le_sup' partitionNorm (Finset.mem_univ p)

/-- For every `n : ℕ`, some partition `p : n.Partition` attains `maxPartitionNorm n`. -/
theorem exists_partitionNorm_eq_maxPartitionNorm (n : ℕ) :
    ∃ p : n.Partition, partitionNorm p = maxPartitionNorm n := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (partitionNorm (n := n))
  exact ⟨p, by rw [maxPartitionNorm, hp]⟩

/-- `maxPartitionNorm n` agrees with the supremum `sSup (Set.range partitionNorm)`. -/
theorem maxPartitionNorm_eq_sSup (n : ℕ) :
    maxPartitionNorm n = sSup (Set.range (partitionNorm (n := n))) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_partitionNorm_eq_maxPartitionNorm n
    rw [← hp]
    exact le_csSup (Set.finite_range _).bddAbove ⟨p, rfl⟩
  · exact csSup_le (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦
      hp ▸ partitionNorm_le_maxPartitionNorm p

/-- For every `n : ℕ`, `maxPartitionNorm n` is strictly positive. -/
theorem maxPartitionNorm_pos (n : ℕ) : 0 < maxPartitionNorm n :=
  (partitionNorm_pos (default : n.Partition)).trans_le (partitionNorm_le_maxPartitionNorm default)

/-- Identification of `maxPartitionNorm n` over unordered partitions with
`Combinatorics.maxPartProduct n` over positive integer compositions. -/
theorem maxPartitionNorm_eq_maxPartProduct (n : ℕ) :
    maxPartitionNorm n = Combinatorics.maxPartProduct n := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_partitionNorm_eq_maxPartitionNorm n
    rw [← hp, partitionNorm_def, ← Multiset.prod_toList]
    have hsum : p.parts.toList.sum = n := by rw [Multiset.sum_toList, p.parts_sum]
    have hle := Combinatorics.prod_le_maxPartProduct_sum p.parts.toList
    rwa [hsum] at hle
  · obtain ⟨K, hK, hprod⟩ := Combinatorics.exists_mem_posCompositions_prod_eq_maxPartProduct n
    rcases Combinatorics.mem_posCompositions_iff.mp hK with ⟨hpos, hsum⟩
    let p : n.Partition :=
      ⟨(K : Multiset ℕ), fun {i} hi ↦ hpos i (Multiset.mem_coe.mp hi), by simpa using hsum⟩
    have hp : partitionNorm p = Combinatorics.maxPartProduct n := by
      simpa [p, partitionNorm] using hprod
    exact hp ▸ partitionNorm_le_maxPartitionNorm p

@[simp, grind =]
theorem maxPartitionNorm_zero : maxPartitionNorm 0 = 1 := by
  rw [maxPartitionNorm_eq_maxPartProduct, Combinatorics.maxPartProduct_zero]

@[simp, grind =]
theorem maxPartitionNorm_one : maxPartitionNorm 1 = 1 := by
  rw [maxPartitionNorm_eq_maxPartProduct, Combinatorics.maxPartProduct_one]

/-- Closed form of the maximum partition norm when `n % 3 = 0` (including `n = 0`):
`maxPartitionNorm n = 3 ^ (n / 3)`. -/
theorem maxPartitionNorm_of_mod_three_eq_zero {n : ℕ} (hmod : n % 3 = 0) :
    maxPartitionNorm n = 3 ^ (n / 3) := by
  rw [maxPartitionNorm_eq_maxPartProduct]
  exact Combinatorics.maxPartProduct_of_mod_three_eq_zero hmod

/-- Closed form of the maximum partition norm when `1 < n` and `n % 3 = 1`:
`maxPartitionNorm n = 4 * 3 ^ ((n - 4) / 3)`. -/
theorem maxPartitionNorm_of_mod_three_eq_one {n : ℕ} (hn : 1 < n) (hmod : n % 3 = 1) :
    maxPartitionNorm n = 4 * 3 ^ ((n - 4) / 3) := by
  rw [maxPartitionNorm_eq_maxPartProduct]
  exact Combinatorics.maxPartProduct_of_mod_three_eq_one (by omega) hmod

/-- Closed form of the maximum partition norm when `1 < n` and `n % 3 = 2`:
`maxPartitionNorm n = 2 * 3 ^ ((n - 2) / 3)`. -/
theorem maxPartitionNorm_of_mod_three_eq_two {n : ℕ} (hn : 1 < n) (hmod : n % 3 = 2) :
    maxPartitionNorm n = 2 * 3 ^ ((n - 2) / 3) := by
  rw [maxPartitionNorm_eq_maxPartProduct]
  exact Combinatorics.maxPartProduct_of_mod_three_eq_two (by omega) hmod

/-- Exact real-exponent closed form for `(maxPartitionNorm n : ℝ)` for every `n > 1` according to
the residue of `n` modulo `3`. -/
theorem maxPartitionNorm_real_eq {n : ℕ} (hn : 1 < n) :
    (maxPartitionNorm n : ℝ) =
      if n ≡ 0 [MOD 3] then (3 : ℝ) ^ ((n : ℝ) / 3)
      else if n ≡ 1 [MOD 3] then 4 * (3 : ℝ) ^ (((n : ℝ) - 4) / 3)
      else 2 * (3 : ℝ) ^ (((n : ℝ) - 2) / 3) := by
  split_ifs with h0 h1
  · have hmod : n % 3 = 0 := h0
    rw [maxPartitionNorm_of_mod_three_eq_zero hmod]
    have hdiv : (n : ℝ) / 3 = ((n / 3 : ℕ) : ℝ) := by
      have hn3 : n = 3 * (n / 3) := by omega
      have hcast : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hn3
      linarith
    rw [hdiv, Real.rpow_natCast]
    norm_cast
  · have hmod : n % 3 = 1 := h1
    rw [maxPartitionNorm_of_mod_three_eq_one hn hmod]
    have hdiv : ((n : ℝ) - 4) / 3 = (((n - 4) / 3 : ℕ) : ℝ) := by
      have hn3 : n = 3 * ((n - 4) / 3) + 4 := by omega
      have hcast : (n : ℝ) = 3 * (((n - 4) / 3 : ℕ) : ℝ) + 4 := by exact_mod_cast hn3
      linarith
    rw [hdiv, Real.rpow_natCast]
    push_cast
    rfl
  · have h0' : n % 3 ≠ 0 := h0
    have h1' : n % 3 ≠ 1 := h1
    have hmod : n % 3 = 2 := by omega
    rw [maxPartitionNorm_of_mod_three_eq_two hn hmod]
    have hdiv : ((n : ℝ) - 2) / 3 = (((n - 2) / 3 : ℕ) : ℝ) := by
      have hn3 : n = 3 * ((n - 2) / 3) + 2 := by omega
      have hcast : (n : ℝ) = 3 * (((n - 2) / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hn3
      linarith
    rw [hdiv, Real.rpow_natCast]
    push_cast
    rfl

/-- Sharpness of the `1 < n` hypothesis in `maxPartitionNorm_real_eq`: at `n = 1` (`1 ≡ 1 [MOD 3]`),
`maxPartitionNorm 1 = 1` whereas `4 * 3 ^ ((1 - 4) / 3) = 4 / 3 ≠ 1`. -/
theorem maxPartitionNorm_one_ne_mod_one_formula :
    maxPartitionNorm 1 = 1 ∧
      (4 : ℝ) * (3 : ℝ) ^ (((1 : ℝ) - 4) / 3) = 4 / 3 ∧
      (maxPartitionNorm 1 : ℝ) ≠ (4 : ℝ) * (3 : ℝ) ^ (((1 : ℝ) - 4) / 3) := by
  have hrpow : (4 : ℝ) * (3 : ℝ) ^ (((1 : ℝ) - 4) / 3) = 4 / 3 := by
    rw [show ((1 : ℝ) - 4) / 3 = -1 by ring, Real.rpow_neg_one]
    ring
  refine ⟨maxPartitionNorm_one, hrpow, ?_⟩
  rw [maxPartitionNorm_one, hrpow]
  norm_num

/-! ### Uniform probability measure, expectation `E_n`, and norm moments `E_n(N^ℓ)` -/

/-- The uniform probability mass function on the finite type `n.Partition` of partitions of `n`. -/
noncomputable def uniformPartitionPMF (n : ℕ) : PMF n.Partition :=
  PMF.ofFintype (fun _ ↦ (partitionCount n : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, ← partitionCount_def, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (partitionCount_cast_ne_zero n) (ENNReal.natCast_ne_top _)])

/-- Definitional unfolding of `uniformPartitionPMF`. -/
theorem uniformPartitionPMF_def (n : ℕ) :
    uniformPartitionPMF n =
      PMF.ofFintype (fun _ ↦ (partitionCount n : ℝ≥0∞)⁻¹) (by
        rw [Finset.sum_const, Finset.card_univ, ← partitionCount_def, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (partitionCount_cast_ne_zero n) (ENNReal.natCast_ne_top _)]) := by
  rw [uniformPartitionPMF]

@[simp, grind =]
theorem uniformPartitionPMF_apply (n : ℕ) (p : n.Partition) :
    uniformPartitionPMF n p = (partitionCount n : ℝ≥0∞)⁻¹ := by
  rw [uniformPartitionPMF, PMF.ofFintype_apply]

@[simp, grind =]
theorem support_uniformPartitionPMF (n : ℕ) :
    (uniformPartitionPMF n).support = Set.univ := by
  ext p
  simp [PMF.mem_support_iff, ENNReal.natCast_ne_top]

/-- The expectation operator `E_n(f)` of a real-valued statistic `f : n.Partition → ℝ` under the
uniform probability measure on partitions of `n`. -/
noncomputable def uniformExpectation (n : ℕ) (f : n.Partition → ℝ) : ℝ :=
  (∑ p : n.Partition, f p) / (partitionCount n : ℝ)

/-- Definitional unfolding of `uniformExpectation`. -/
theorem uniformExpectation_def (n : ℕ) (f : n.Partition → ℝ) :
    uniformExpectation n f = (∑ p : n.Partition, f p) / (partitionCount n : ℝ) := by
  rw [uniformExpectation]

@[simp]
theorem uniformExpectation_const (n : ℕ) (c : ℝ) :
    uniformExpectation n (fun _ ↦ c) = c := by
  rw [uniformExpectation, Finset.sum_const, Finset.card_univ, ← partitionCount_def, nsmul_eq_mul,
    mul_div_cancel_left₀ c (partitionCount_cast_ne_zero n)]

/-- Additivity of `uniformExpectation`. -/
theorem uniformExpectation_add (n : ℕ) (f g : n.Partition → ℝ) :
    uniformExpectation n (fun p ↦ f p + g p) =
      uniformExpectation n f + uniformExpectation n g := by
  rw [uniformExpectation, uniformExpectation, uniformExpectation, Finset.sum_add_distrib, add_div]

/-- Scalar homogeneity of `uniformExpectation`. -/
theorem uniformExpectation_smul (n : ℕ) (c : ℝ) (f : n.Partition → ℝ) :
    uniformExpectation n (fun p ↦ c * f p) = c * uniformExpectation n f := by
  rw [uniformExpectation, uniformExpectation, ← Finset.mul_sum, mul_div_assoc]

/-- Linearity of `uniformExpectation` under subtraction. -/
theorem uniformExpectation_sub (n : ℕ) (f g : n.Partition → ℝ) :
    uniformExpectation n (fun p ↦ f p - g p) =
      uniformExpectation n f - uniformExpectation n g := by
  rw [uniformExpectation, uniformExpectation, uniformExpectation, Finset.sum_sub_distrib, sub_div]

/-- Nonnegativity of `uniformExpectation` for pointwise nonnegative statistics. -/
theorem uniformExpectation_nonneg {n : ℕ} {f : n.Partition → ℝ} (hf : ∀ p, 0 ≤ f p) :
    0 ≤ uniformExpectation n f :=
  div_nonneg (Finset.sum_nonneg fun p _ ↦ hf p) (partitionCount_cast_pos n).le

/-- Monotonicity of `uniformExpectation` with respect to pointwise order. -/
theorem uniformExpectation_mono {n : ℕ} {f g : n.Partition → ℝ} (hfg : ∀ p, f p ≤ g p) :
    uniformExpectation n f ≤ uniformExpectation n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ ↦ hfg p) (partitionCount_cast_pos n).le

/-- Clearing the denominator `p(n)` in `uniformExpectation`:
`p(n) * E_n(f) = ∑_{p ⊢ n} f(p)`. -/
theorem partitionCount_mul_uniformExpectation (n : ℕ) (f : n.Partition → ℝ) :
    (partitionCount n : ℝ) * uniformExpectation n f = ∑ p : n.Partition, f p := by
  rw [uniformExpectation, mul_div_cancel₀ _ (partitionCount_cast_ne_zero n)]

/-- Measure-theoretic probability bridge: `uniformExpectation n f` equals the Bochner integral of
the identity with respect to the pushforward law `((uniformPartitionPMF n).map f).toMeasure`. -/
theorem uniformExpectation_eq_integral (n : ℕ) (f : n.Partition → ℝ) :
    uniformExpectation n f = ∫ x, x ∂((uniformPartitionPMF n).map f).toMeasure := by
  let _ : MeasurableSpace n.Partition := ⊤
  have _ : DiscreteMeasurableSpace n.Partition := ⟨fun _ ↦ trivial⟩
  have hf : Measurable f := Measurable.of_discrete
  rw [← PMF.toMeasure_map f (uniformPartitionPMF n) hf]
  change uniformExpectation n f =
    ∫ y, id y ∂MeasureTheory.Measure.map f (uniformPartitionPMF n).toMeasure
  rw [MeasureTheory.integral_map hf.aemeasurable aestronglyMeasurable_id, PMF.integral_eq_sum]
  simp [uniformExpectation, div_eq_inv_mul, Finset.mul_sum]

/-- The `ℓ`-th moment `E_n(N^ℓ)` of the partition norm under the uniform measure on `n.Partition`.
-/
noncomputable def normMoment (n : ℕ) (ℓ : ℕ) : ℝ :=
  uniformExpectation n (fun p ↦ (partitionNorm p : ℝ) ^ ℓ)

/-- Definitional unfolding of `normMoment`. -/
theorem normMoment_def (n ℓ : ℕ) :
    normMoment n ℓ = uniformExpectation n (fun p ↦ (partitionNorm p : ℝ) ^ ℓ) := by
  rw [normMoment]

/-- Explicit quotient formula `E_n(N^ℓ) = (∑_{p ⊢ n} N(p)^ℓ) / p(n)`. -/
theorem normMoment_eq_div (n ℓ : ℕ) :
    normMoment n ℓ =
      (∑ p : n.Partition, (partitionNorm p : ℝ) ^ ℓ) / (partitionCount n : ℝ) := by
  rw [normMoment, uniformExpectation_def]

@[simp, grind =]
theorem normMoment_zero_right (n : ℕ) : normMoment n 0 = 1 := by
  simp [normMoment]

@[simp, grind =]
theorem normMoment_zero_left (ℓ : ℕ) : normMoment 0 ℓ = 1 := by
  simp [normMoment]

@[simp, grind =]
theorem normMoment_one_left (ℓ : ℕ) : normMoment 1 ℓ = 1 := by
  simp [normMoment]

/-- Every norm moment `normMoment n ℓ` is strictly positive. -/
theorem normMoment_pos (n ℓ : ℕ) : 0 < normMoment n ℓ := by
  rw [normMoment_eq_div]
  refine div_pos (Finset.sum_pos (fun p _ ↦ pow_pos ?_ ℓ) Finset.univ_nonempty)
    (partitionCount_cast_pos n)
  exact Nat.cast_pos.mpr (partitionNorm_pos p)

/-- Clearing `p(n)` in `normMoment`: `p(n) * E_n(N^ℓ) = ∑_{p ⊢ n} N(p)^ℓ`. -/
theorem partitionCount_mul_normMoment (n ℓ : ℕ) :
    (partitionCount n : ℝ) * normMoment n ℓ = ∑ p : n.Partition, (partitionNorm p : ℝ) ^ ℓ :=
  partitionCount_mul_uniformExpectation n _

/-- Cauchy–Schwarz / Jensen inequality for the first two norm moments:
`(E_n(N))^2 ≤ E_n(N^2)`. -/
theorem normMoment_one_sq_le_normMoment_two (n : ℕ) :
    (normMoment n 1) ^ 2 ≤ normMoment n 2 := by
  have hnonneg :
      0 ≤ uniformExpectation n (fun p ↦ ((partitionNorm p : ℝ) - normMoment n 1) ^ 2) :=
    uniformExpectation_nonneg fun _ ↦ sq_nonneg _
  have hexpand :
      uniformExpectation n (fun p ↦ ((partitionNorm p : ℝ) - normMoment n 1) ^ 2) =
        normMoment n 2 - (normMoment n 1) ^ 2 := by
    have hfun :
        (fun p : n.Partition ↦ ((partitionNorm p : ℝ) - normMoment n 1) ^ 2) =
          fun p ↦ (partitionNorm p : ℝ) ^ 2 -
            (2 * normMoment n 1) * (partitionNorm p : ℝ) ^ 1 + (normMoment n 1) ^ 2 := by
      ext p; ring
    rw [hfun, uniformExpectation_add, uniformExpectation_sub, uniformExpectation_smul,
      uniformExpectation_const, ← normMoment_def, ← normMoment_def]
    ring
  linarith

/-- Integer-exponent `ℓ`-th moment `E_n(N^ℓ)` for `ℓ : ℤ`, using `zpow` on
`(partitionNorm p : ℝ)`. -/
noncomputable def normMomentInt (n : ℕ) (ℓ : ℤ) : ℝ :=
  uniformExpectation n (fun p ↦ (partitionNorm p : ℝ) ^ ℓ)

/-- Definitional unfolding of `normMomentInt`. -/
theorem normMomentInt_def (n : ℕ) (ℓ : ℤ) :
    normMomentInt n ℓ = uniformExpectation n (fun p ↦ (partitionNorm p : ℝ) ^ ℓ) := by
  rw [normMomentInt]

@[simp, grind =]
theorem normMomentInt_ofNat (n ℓ : ℕ) : normMomentInt n (ℓ : ℤ) = normMoment n ℓ := by
  simp [normMomentInt, normMoment]

/-- For every nonnegative integer `ℓ ≥ 0`, `normMomentInt n ℓ` agrees with
`normMoment n ℓ.toNat`. -/
theorem normMomentInt_eq_toNat (n : ℕ) {ℓ : ℤ} (hℓ : 0 ≤ ℓ) :
    normMomentInt n ℓ = normMoment n ℓ.toNat := by
  lift ℓ to ℕ using hℓ
  simp

/-! ### Asymptotic moment constants `c_ℓ^{(n_0)}` -/

/-- Positive natural numbers different from `3`, indexing the infinite product in `c_ℓ^{(n_0)}`. -/
abbrev NonThreePosNat : Type :=
  {k : ℕ // 1 ≤ k ∧ k ≠ 3}

/-- Individual Euler-product factor `(1 - k^ℓ · 3^{-kℓ/3} · e^{2πijk/3})⁻¹` appearing in the
asymptotic moment constant `c_ℓ^{(n_0)}`. -/
noncomputable def momentConstFactor (ℓ : ℕ) (j : ℕ) (k : {k : ℕ // 1 ≤ k ∧ k ≠ 3}) : ℂ :=
  (1 - (k.1 : ℂ) ^ ℓ * (3 : ℂ) ^ (-(((k.1 : ℂ) * (ℓ : ℂ)) / 3)) *
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k.1 : ℂ) / 3))⁻¹

/-- Definitional unfolding of `momentConstFactor`. -/
theorem momentConstFactor_def (ℓ j : ℕ) (k : {k : ℕ // 1 ≤ k ∧ k ≠ 3}) :
    momentConstFactor ℓ j k =
      (1 - (k.1 : ℂ) ^ ℓ * (3 : ℂ) ^ (-(((k.1 : ℂ) * (ℓ : ℂ)) / 3)) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k.1 : ℂ) / 3))⁻¹ := by
  rw [momentConstFactor]

/-- The asymptotic moment constant
`c_ℓ^{(n_0)} = ∑_{j=1}^3 e^{-2πijn_0/3} · (1/3) · ∏_{k ≥ 1, k ≠ 3} momentConstFactor ℓ j k`. -/
noncomputable def momentConst (ℓ : ℕ) (n₀ : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc (1 : ℕ) 3,
    Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (n₀ : ℂ) / 3)) *
      ((1 / 3 : ℂ) * ∏' k : {k : ℕ // 1 ≤ k ∧ k ≠ 3}, momentConstFactor ℓ j k)

/-- Definitional unfolding of `momentConst`. -/
theorem momentConst_def (ℓ n₀ : ℕ) :
    momentConst ℓ n₀ =
      ∑ j ∈ Finset.Icc (1 : ℕ) 3,
        Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (n₀ : ℂ) / 3)) *
          ((1 / 3 : ℂ) * ∏' k : {k : ℕ // 1 ≤ k ∧ k ≠ 3}, momentConstFactor ℓ j k) := by
  rw [momentConst]

/-- Integer-exponent counterpart of `momentConstFactor` for `ℓ : ℤ`. -/
noncomputable def momentConstFactorInt (ℓ : ℤ) (j : ℕ) (k : {k : ℕ // 1 ≤ k ∧ k ≠ 3}) : ℂ :=
  (1 - (k.1 : ℂ) ^ ℓ * (3 : ℂ) ^ (-(((k.1 : ℂ) * (ℓ : ℂ)) / 3)) *
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k.1 : ℂ) / 3))⁻¹

/-- Definitional unfolding of `momentConstFactorInt`. -/
theorem momentConstFactorInt_def (ℓ : ℤ) (j : ℕ) (k : {k : ℕ // 1 ≤ k ∧ k ≠ 3}) :
    momentConstFactorInt ℓ j k =
      (1 - (k.1 : ℂ) ^ ℓ * (3 : ℂ) ^ (-(((k.1 : ℂ) * (ℓ : ℂ)) / 3)) *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k.1 : ℂ) / 3))⁻¹ := by
  rw [momentConstFactorInt]

/-- Integer-indexed counterpart `c_ℓ^{(n_0)}` of `momentConst` for `ℓ : ℤ` and `n₀ : ℤ`. -/
noncomputable def momentConstInt (ℓ : ℤ) (n₀ : ℤ) : ℂ :=
  ∑ j ∈ Finset.Icc (1 : ℕ) 3,
    Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (n₀ : ℂ) / 3)) *
      ((1 / 3 : ℂ) * ∏' k : {k : ℕ // 1 ≤ k ∧ k ≠ 3}, momentConstFactorInt ℓ j k)

/-- Definitional unfolding of `momentConstInt`. -/
theorem momentConstInt_def (ℓ : ℤ) (n₀ : ℤ) :
    momentConstInt ℓ n₀ =
      ∑ j ∈ Finset.Icc (1 : ℕ) 3,
        Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (n₀ : ℂ) / 3)) *
          ((1 / 3 : ℂ) * ∏' k : {k : ℕ // 1 ≤ k ∧ k ≠ 3}, momentConstFactorInt ℓ j k) := by
  rw [momentConstInt]

@[simp, grind =]
theorem momentConstFactorInt_natCast (ℓ j : ℕ) (k : {k : ℕ // 1 ≤ k ∧ k ≠ 3}) :
    momentConstFactorInt (ℓ : ℤ) j k = momentConstFactor ℓ j k := by
  simp [momentConstFactorInt, momentConstFactor]

@[simp, grind =]
theorem momentConstInt_natCast (ℓ n₀ : ℕ) :
    momentConstInt (ℓ : ℤ) (n₀ : ℤ) = momentConst ℓ n₀ := by
  simp [momentConstInt, momentConst]

private lemma exp_phase_congr_modEq (j : ℕ) {n₁ n₂ : ℤ} (h : n₁ ≡ n₂ [ZMOD 3]) :
    Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (n₁ : ℂ) / 3)) =
      Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (n₂ : ℂ) / 3)) := by
  obtain ⟨q, hq⟩ := h.symm.dvd
  have hn : (n₁ : ℂ) = (n₂ : ℂ) + 3 * (q : ℂ) := by
    have hz : n₁ = n₂ + 3 * q := by omega
    exact_mod_cast hz
  have hexp :
      -(2 * Real.pi * Complex.I * (j : ℂ) * (n₁ : ℂ) / 3) =
        -(2 * Real.pi * Complex.I * (j : ℂ) * (n₂ : ℂ) / 3) +
          ((-(j : ℤ) * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hn]
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodicity of `momentConstInt` modulo `3` in the residue argument `n₀`. -/
theorem momentConstInt_congr_modEq (ℓ : ℤ) {n₁ n₂ : ℤ} (h : n₁ ≡ n₂ [ZMOD 3]) :
    momentConstInt ℓ n₁ = momentConstInt ℓ n₂ := by
  rw [momentConstInt, momentConstInt]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [exp_phase_congr_modEq j h]

/-- `momentConstInt ℓ (n % 3)` equals `momentConstInt ℓ n` for every `n : ℤ`. -/
theorem momentConstInt_emod_three (ℓ n : ℤ) :
    momentConstInt ℓ (n % 3) = momentConstInt ℓ n :=
  momentConstInt_congr_modEq ℓ (Int.mod_modEq n 3)

/-- Periodicity of `momentConst` modulo `3`: `momentConst ℓ (n % 3) = momentConst ℓ n`. -/
theorem momentConst_mod_three (ℓ n : ℕ) :
    momentConst ℓ (n % 3) = momentConst ℓ n := by
  rw [← momentConstInt_natCast, ← momentConstInt_natCast]
  exact momentConstInt_congr_modEq (ℓ : ℤ) (by exact_mod_cast Nat.mod_modEq n 3)

/-- Identification `c_ℓ^{(3)} = c_ℓ^{(0)}` between residue `3` and least residue `0` modulo `3`. -/
theorem momentConst_three (ℓ : ℕ) :
    momentConst ℓ 3 = momentConst ℓ 0 := by
  simpa using (momentConst_mod_three ℓ 3).symm

/-- Shift periodicity `momentConst ℓ (n + 3) = momentConst ℓ n`. -/
theorem momentConst_add_three (ℓ n : ℕ) :
    momentConst ℓ (n + 3) = momentConst ℓ n := by
  rw [← momentConst_mod_three ℓ (n + 3), Nat.add_mod_right, momentConst_mod_three]

/-- For every integer `ℓ ≥ 0` and `n₀ : ℤ`, `momentConstInt ℓ n₀` agrees with
`momentConst ℓ.toNat (n₀ % 3).toNat`. -/
theorem momentConstInt_eq_momentConst {ℓ : ℤ} (hℓ : 0 ≤ ℓ) (n₀ : ℤ) :
    momentConstInt ℓ n₀ = momentConst ℓ.toNat (n₀ % 3).toNat := by
  have hn0 : 0 ≤ n₀ % 3 := Int.emod_nonneg n₀ (by decide)
  rw [← momentConstInt_natCast, Int.toNat_of_nonneg hℓ, Int.toNat_of_nonneg hn0,
    momentConstInt_emod_three]

end Papers.arxiv_2308_00123
