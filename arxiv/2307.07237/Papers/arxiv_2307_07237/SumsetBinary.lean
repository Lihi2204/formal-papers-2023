module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "On arithmetic sums of
   Cantor-type sequences of integers", arXiv:2307.07237, https://arxiv.org/abs/2307.07237.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_07237/README.md.
-/

public import PaperLib.NumberTheory.Additive.CompleteSequence.FloorScaled
public import PaperLib.NumberTheory.NormalNumber.Cylinders
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import CslibFrontier.Probability.LocalLemma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binary Cantor-Type Sequences and Their Sumset

This module formalizes the Cantor-type floor-scaled sequence `xₙ = ⌊pⁿ α⌋`, its subset-sum set
`C_{p, α} = FS({⌊pⁿ α⌋}_{n=0}^∞)`, the base-`p` digit and `Δ`-difference identity, and the
binary sumset theorem `C_{2, α} + C_{2, α} = ℕ` for every real `α ∈ (1, 2)` from Norbert
Hegyvári's paper *On arithmetic sums of Cantor-type sequences of integers* (`arXiv:2307.07237`).

Using greedy base-`p` digits `Real.digits (Int.fract α) p`, the recursion
`x_{n+1} = p xₙ + η_{n+1}` and the `Δ`-identity `Δₙ = ∑_{i=0}^n ηᵢ` hold unconditionally for all
`α ∈ [1, 2)` and `p ≥ 1`, without needing to restrict to expansions with infinitely many nonzero
digits; consequently `C_{2, α} + C_{2, α} = ℕ` holds for every `α ∈ (1, 2)` (both dyadic rationals
and irrationals).

## Main declarations

- `cantorFloorSeq`, `cantorFloorSeq_def`, `cantorFloorSeq_apply`,
  `cantorFloorSeq_eq_floorScaleSeq`, `cantorFloorSeq_zero`, `one_le_cantorFloorSeq`,
  `cantorFloorSeq_pos`, `cantorFloorSeq_monotone`: the floor-scaled exponential sequence
  `n ↦ ⌊(p : ℝ) ^ n * α⌋₊` and its connection to `Nat.floorScaleSeq`.
- `cantorSumsetSet`, `cantorSumsetSet_def`, `mem_cantorSumsetSet_iff`,
  `zero_mem_cantorSumsetSet`, `cantorFloorSeq_mem_cantorSumsetSet`,
  `prefixSubsetSums_subset_cantorSumsetSet`: the Cantor-type subset-sum set `C_{p, α}`.
- `cantorPrefixSum`, `cantorPrefixSum_def`, `cantorPrefixSum_zero`, `cantorPrefixSum_succ`,
  `cantorPrefixSum_sub_mem_prefixSubsetSums`: finite prefix sums `sₙ = ∑_{i=0}^n xᵢ` and
  complement closure inside `Nat.prefixSubsetSums`.
- `baseDigit`, `baseDigit_zero`, `baseDigit_succ`, `baseDigit_succ_lt`, `baseDigit_lt`,
  `cantorDelta`, `cantorDelta_def`, `cantorDelta_zero`: the base-`p` digits `ηᵢ` of `α ∈ [1, 2)`
  and the difference sequence `Δₖ = xₖ - (p - 1) ∑_{i<k} xᵢ`.
- `cantorFloorSeq_succ`, `cantorDelta_int_eq`, `sub_one_mul_sum_range_le_cantorFloorSeq`,
  `cantorDelta_eq_sum_baseDigit`, `cantorDelta_succ`, `one_le_cantorDelta`: the recursion
  `x_{n+1} = p xₙ + η_{n+1}` and the `Δ`-sum identity in both `ℤ` and `ℕ`.
- `Iic_cantorPrefixSum_subset_prefixSubsetSums_add`, `forall_exists_add_eq_cantorSumsetSet`,
  `sumset_binary_eq_univ`: inductive coverage of `[0, sₙ]` and the binary sumset identity
  `C_{2, α} + C_{2, α} = ℕ` for every `1 < α < 2`.

## Source correspondence

- `main.tex` (Section 2, lines 98–100, 112–123, 143–159):
  - Lines 98–100 (`C_{p,α} := FS(B)` with `B = {⌊p^n α⌋}_{n=0}^∞`): `cantorFloorSeq`,
    `cantorSumsetSet`.
  - Lines 112–123 (Lemma 2.2, `Δₙ = ∑_{i=0}^n ηᵢ` and recursion `x_{n+1} = p xₙ + η_{n+1}`):
    `cantorFloorSeq_zero`, `cantorFloorSeq_succ`, `cantorDelta_int_eq`,
    `sub_one_mul_sum_range_le_cantorFloorSeq`, `cantorDelta_eq_sum_baseDigit`.
  - Lines 143–159 (Theorem 2.4, `C_2 + C_2 = ℕ` for `1 < α < 2`):
    `Iic_cantorPrefixSum_subset_prefixSubsetSums_add`, `forall_exists_add_eq_cantorSumsetSet`,
    `sumset_binary_eq_univ`.

## Formalization Notes

None for the formalizable statements covered by this module.
-/

@[expose] public section

namespace Papers.arxiv_2307_07237

open PaperLib
open scoped Pointwise

/-! ### 1. Cantor Floor Sequence, Subset Sums, and Prefix Sums -/

/-- The Cantor-type floor sequence `n ↦ ⌊(p : ℝ) ^ n * α⌋₊`. -/
noncomputable def cantorFloorSeq (p : ℕ) (α : ℝ) : ℕ → ℕ :=
  fun n ↦ ⌊(p : ℝ) ^ n * α⌋₊

/-- Definitional equality for `cantorFloorSeq`. -/
theorem cantorFloorSeq_def (p : ℕ) (α : ℝ) :
    cantorFloorSeq p α = fun n ↦ ⌊(p : ℝ) ^ n * α⌋₊ :=
  rfl

/-- Pointwise evaluation of `cantorFloorSeq`. -/
@[simp, grind =]
theorem cantorFloorSeq_apply (p : ℕ) (α : ℝ) (n : ℕ) :
    cantorFloorSeq p α n = ⌊(p : ℝ) ^ n * α⌋₊ :=
  rfl

/-- Identification of `cantorFloorSeq p α` with `Nat.floorScaleSeq (fun n ↦ p ^ n) α`. -/
theorem cantorFloorSeq_eq_floorScaleSeq (p : ℕ) (α : ℝ) :
    cantorFloorSeq p α = Nat.floorScaleSeq (fun n ↦ p ^ n) α := by
  ext n
  simp only [cantorFloorSeq_apply, Nat.floorScaleSeq_apply, Nat.cast_pow, mul_comm]

/-- For `1 ≤ α < 2`, the initial term `cantorFloorSeq p α 0` equals `1`. -/
theorem cantorFloorSeq_zero (p : ℕ) {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) :
    cantorFloorSeq p α 0 = 1 := by
  rw [cantorFloorSeq_apply, pow_zero, one_mul, Nat.floor_eq_iff (by linarith)]
  norm_num
  exact ⟨hα1, hα2⟩

/-- For `1 ≤ p` and `1 ≤ α`, every term `cantorFloorSeq p α n` is at least `1`. -/
theorem one_le_cantorFloorSeq {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα1 : 1 ≤ α) (n : ℕ) :
    1 ≤ cantorFloorSeq p α n := by
  rw [cantorFloorSeq_apply]
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpow : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ hp_real
  have hmul : (1 : ℝ) ≤ (p : ℝ) ^ n * α := one_le_mul_of_one_le_of_one_le hpow hα1
  exact Nat.le_floor (by simpa using hmul)

/-- For `1 ≤ p` and `1 ≤ α`, every term `cantorFloorSeq p α n` is strictly positive. -/
theorem cantorFloorSeq_pos {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα1 : 1 ≤ α) (n : ℕ) :
    0 < cantorFloorSeq p α n :=
  one_le_cantorFloorSeq hp hα1 n

/-- For `1 ≤ p` and `0 ≤ α`, `cantorFloorSeq p α` is monotone. -/
theorem cantorFloorSeq_monotone {p : ℕ} (hp : 1 ≤ p) {α : ℝ} (hα0 : 0 ≤ α) :
    Monotone (cantorFloorSeq p α) := by
  rw [cantorFloorSeq_eq_floorScaleSeq]
  exact Nat.floorScaleSeq_monotone (fun _ _ h ↦ Nat.pow_le_pow_right hp h) hα0

/-- The Cantor-type subset-sum set `FS({⌊pⁿ α⌋}_{n=0}^∞)`. -/
noncomputable def cantorSumsetSet (p : ℕ) (α : ℝ) : Set ℕ :=
  Nat.subsetSums (cantorFloorSeq p α)

/-- Definitional equality for `cantorSumsetSet`. -/
theorem cantorSumsetSet_def (p : ℕ) (α : ℝ) :
    cantorSumsetSet p α = Nat.subsetSums (cantorFloorSeq p α) :=
  rfl

/-- Membership characterization for `cantorSumsetSet`. -/
@[simp, grind =]
theorem mem_cantorSumsetSet_iff {p : ℕ} {α : ℝ} {m : ℕ} :
    m ∈ cantorSumsetSet p α ↔ m ∈ Nat.subsetSums (cantorFloorSeq p α) :=
  Iff.rfl

/-- Zero belongs to `cantorSumsetSet p α`. -/
theorem zero_mem_cantorSumsetSet (p : ℕ) (α : ℝ) : 0 ∈ cantorSumsetSet p α :=
  Nat.zero_mem_subsetSums (cantorFloorSeq p α)

/-- Every generator `cantorFloorSeq p α i` belongs to `cantorSumsetSet p α`. -/
theorem cantorFloorSeq_mem_cantorSumsetSet (p : ℕ) (α : ℝ) (i : ℕ) :
    cantorFloorSeq p α i ∈ cantorSumsetSet p α :=
  Nat.apply_mem_subsetSums (cantorFloorSeq p α) i

/-- Every prefix subset sum of `cantorFloorSeq p α` belongs to `cantorSumsetSet p α`. -/
theorem prefixSubsetSums_subset_cantorSumsetSet (p : ℕ) (α : ℝ) (N : ℕ) :
    Nat.prefixSubsetSums (cantorFloorSeq p α) N ⊆ cantorSumsetSet p α :=
  Nat.prefixSubsetSums_subset_subsetSums (cantorFloorSeq p α) N

/-- The finite prefix sum `sₙ = ∑ i ∈ Finset.range (n + 1), cantorFloorSeq p α i`. -/
noncomputable def cantorPrefixSum (p : ℕ) (α : ℝ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), cantorFloorSeq p α i

/-- Definitional equality for `cantorPrefixSum`. -/
theorem cantorPrefixSum_def (p : ℕ) (α : ℝ) (n : ℕ) :
    cantorPrefixSum p α n = ∑ i ∈ Finset.range (n + 1), cantorFloorSeq p α i :=
  rfl

/-- At `n = 0`, `cantorPrefixSum p α 0` equals `cantorFloorSeq p α 0`. -/
@[simp, grind =]
theorem cantorPrefixSum_zero (p : ℕ) (α : ℝ) :
    cantorPrefixSum p α 0 = cantorFloorSeq p α 0 := by
  simp [cantorPrefixSum_def]

/-- One-step recurrence for `cantorPrefixSum`. -/
theorem cantorPrefixSum_succ (p : ℕ) (α : ℝ) (n : ℕ) :
    cantorPrefixSum p α (n + 1) = cantorPrefixSum p α n + cantorFloorSeq p α (n + 1) := by
  simp only [cantorPrefixSum_def, Finset.sum_range_succ]

private lemma sum_range_sub_mem_prefixSubsetSums (a : ℕ → ℕ) {N v : ℕ}
    (hv : v ∈ Nat.prefixSubsetSums a N) :
    (∑ i ∈ Finset.range N, a i) - v ∈ Nat.prefixSubsetSums a N := by
  obtain ⟨F, hFN, rfl⟩ := Nat.mem_prefixSubsetSums_iff.mp hv
  refine Nat.mem_prefixSubsetSums_iff.mpr ⟨Finset.range N \ F, Finset.sdiff_subset, ?_⟩
  have hsum : ∑ i ∈ Finset.range N \ F, a i + ∑ i ∈ F, a i = ∑ i ∈ Finset.range N, a i :=
    Finset.sum_sdiff hFN
  omega

/-- Complement closure in `Nat.prefixSubsetSums`: if `v` is a prefix subset sum on indices
`0, ..., n`, then `cantorPrefixSum p α n - v` is also a prefix subset sum on indices `0, ..., n`.
-/
theorem cantorPrefixSum_sub_mem_prefixSubsetSums (p : ℕ) (α : ℝ) {n v : ℕ}
    (hv : v ∈ Nat.prefixSubsetSums (cantorFloorSeq p α) (n + 1)) :
    cantorPrefixSum p α n - v ∈ Nat.prefixSubsetSums (cantorFloorSeq p α) (n + 1) :=
  sum_range_sub_mem_prefixSubsetSums (cantorFloorSeq p α) hv

/-! ### 2. Base-`p` Digits, Recursion, and the Difference Identity -/

/-- The base-`p` digit sequence `η` of a real number `α ∈ [1, 2)`: `η₀ = 1` and `η_{n+1}` is the
`n`-th greedy base-`p` post-decimal digit of `Int.fract α`. -/
noncomputable def baseDigit (p : ℕ) [NeZero p] (α : ℝ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (Real.digits (Int.fract α) p n : ℕ)

/-- The leading digit `baseDigit p α 0` equals `1`. -/
@[simp, grind =]
theorem baseDigit_zero (p : ℕ) [NeZero p] (α : ℝ) : baseDigit p α 0 = 1 :=
  rfl

/-- Post-decimal evaluation `baseDigit p α (n + 1) = (Real.digits (Int.fract α) p n : ℕ)`. -/
@[simp, grind =]
theorem baseDigit_succ (p : ℕ) [NeZero p] (α : ℝ) (n : ℕ) :
    baseDigit p α (n + 1) = (Real.digits (Int.fract α) p n : ℕ) :=
  rfl

/-- Every post-decimal digit `baseDigit p α (n + 1)` is strictly less than `p`. -/
theorem baseDigit_succ_lt (p : ℕ) [NeZero p] (α : ℝ) (n : ℕ) :
    baseDigit p α (n + 1) < p :=
  (Real.digits (Int.fract α) p n).isLt

/-- For `1 < p`, every digit `baseDigit p α k` is strictly less than `p`. -/
theorem baseDigit_lt {p : ℕ} [NeZero p] (hp : 1 < p) (α : ℝ) : ∀ k, baseDigit p α k < p
  | 0 => hp
  | n + 1 => baseDigit_succ_lt p α n

/-- The difference sequence `Δₖ = xₖ - (p - 1) ∑_{i<k} xᵢ`. -/
noncomputable def cantorDelta (p : ℕ) (α : ℝ) (k : ℕ) : ℕ :=
  cantorFloorSeq p α k - (p - 1) * ∑ i ∈ Finset.range k, cantorFloorSeq p α i

/-- Definitional equality for `cantorDelta`. -/
theorem cantorDelta_def (p : ℕ) (α : ℝ) (k : ℕ) :
    cantorDelta p α k =
      cantorFloorSeq p α k - (p - 1) * ∑ i ∈ Finset.range k, cantorFloorSeq p α i :=
  rfl

/-- At `k = 0`, `cantorDelta p α 0` reduces to `cantorFloorSeq p α 0`. -/
@[simp, grind =]
theorem cantorDelta_zero (p : ℕ) (α : ℝ) :
    cantorDelta p α 0 = cantorFloorSeq p α 0 := by
  simp [cantorDelta_def]

private lemma floor_pow_mul_fract_succ {p : ℕ} [NeZero p] {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    ⌊(p : ℝ) ^ (n + 1) * x⌋₊ = p * ⌊(p : ℝ) ^ n * x⌋₊ + (Real.digits x p n : ℕ) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hpow_ne : (p : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hp_ne
  have hsum1 : ((⌊(p : ℝ) ^ (n + 1) * x⌋₊ : ℕ) : ℝ) =
      (p : ℝ) ^ (n + 1) * ∑ i ∈ Finset.range (n + 1), Real.ofDigitsTerm (Real.digits x p) i :=
    (Real.ofDigits_digits_sum_eq (b := p) hx (n + 1)).symm
  have hsum0 : ((⌊(p : ℝ) ^ n * x⌋₊ : ℕ) : ℝ) =
      (p : ℝ) ^ n * ∑ i ∈ Finset.range n, Real.ofDigitsTerm (Real.digits x p) i :=
    (Real.ofDigits_digits_sum_eq (b := p) hx n).symm
  have hterm : (p : ℝ) ^ (n + 1) * Real.ofDigitsTerm (Real.digits x p) n =
      (Real.digits x p n : ℝ) := by
    rw [Real.ofDigitsTerm, mul_left_comm, mul_inv_cancel₀ hpow_ne, mul_one]
  have hcast : ((⌊(p : ℝ) ^ (n + 1) * x⌋₊ : ℕ) : ℝ) =
      ((p * ⌊(p : ℝ) ^ n * x⌋₊ + (Real.digits x p n : ℕ) : ℕ) : ℝ) := by
    rw [hsum1, Finset.sum_range_succ, mul_add, hterm, pow_succ', mul_assoc, ← hsum0]
    push_cast
    rfl
  exact Nat.cast_injective hcast

private lemma cantorFloorSeq_eq_pow_add_floor_fract (p : ℕ) {α : ℝ}
    (hα1 : 1 ≤ α) (hα2 : α < 2) (k : ℕ) :
    cantorFloorSeq p α k = p ^ k + ⌊(p : ℝ) ^ k * Int.fract α⌋₊ := by
  have hfloor : ⌊α⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; exact hα1, by norm_num; exact hα2⟩
  have hfract : Int.fract α = α - 1 := by
    rw [Int.fract, hfloor, Int.cast_one]
  have hmul : (p : ℝ) ^ k * α = (p : ℝ) ^ k * Int.fract α + ((p ^ k : ℕ) : ℝ) := by
    rw [hfract]
    push_cast
    ring
  have hnn : 0 ≤ (p : ℝ) ^ k * Int.fract α :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg p) k) (Int.fract_nonneg α)
  rw [cantorFloorSeq_apply, hmul, Nat.floor_add_natCast hnn, add_comm]

/-- One-step base-`p` floor recursion: for `1 ≤ α < 2` and `[NeZero p]`,
`cantorFloorSeq p α (n + 1) = p * cantorFloorSeq p α n + baseDigit p α (n + 1)`. -/
theorem cantorFloorSeq_succ {p : ℕ} [NeZero p] {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) (n : ℕ) :
    cantorFloorSeq p α (n + 1) = p * cantorFloorSeq p α n + baseDigit p α (n + 1) := by
  have hx : Int.fract α ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg α, Int.fract_lt_one α⟩
  rw [cantorFloorSeq_eq_pow_add_floor_fract p hα1 hα2 (n + 1),
    cantorFloorSeq_eq_pow_add_floor_fract p hα1 hα2 n,
    floor_pow_mul_fract_succ hx n, baseDigit_succ, pow_succ']
  ring

/-- Integer-cast form of the `Δ`-sum identity: for `1 ≤ α < 2` and `[NeZero p]`,
`xₙ - (p - 1) ∑_{i<n} xᵢ = ∑_{i=0}^n ηᵢ` in `ℤ`. -/
theorem cantorDelta_int_eq {p : ℕ} [NeZero p] {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) :
    ∀ n : ℕ,
      (cantorFloorSeq p α n : ℤ) -
          ((p : ℤ) - 1) * ∑ i ∈ Finset.range n, (cantorFloorSeq p α i : ℤ) =
        ∑ i ∈ Finset.range (n + 1), (baseDigit p α i : ℤ)
  | 0 => by
    rw [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero,
      cantorFloorSeq_zero p hα1 hα2, Finset.sum_range_one, baseDigit_zero]
  | n + 1 => by
    have ih := cantorDelta_int_eq (p := p) hα1 hα2 n
    have hsucc : (cantorFloorSeq p α (n + 1) : ℤ) =
        (p : ℤ) * (cantorFloorSeq p α n : ℤ) + (baseDigit p α (n + 1) : ℤ) := by
      exact_mod_cast cantorFloorSeq_succ (p := p) hα1 hα2 n
    rw [hsucc, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ← ih]
    ring

/-- Nonnegativity bound ensuring no truncation occurs in `cantorDelta`: for `1 ≤ α < 2`,
`(p - 1) * ∑ i ∈ Finset.range n, cantorFloorSeq p α i ≤ cantorFloorSeq p α n`. -/
theorem sub_one_mul_sum_range_le_cantorFloorSeq (p : ℕ) {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    (n : ℕ) :
    (p - 1) * ∑ i ∈ Finset.range n, cantorFloorSeq p α i ≤ cantorFloorSeq p α n := by
  by_cases hp0 : p = 0
  · subst hp0
    simp
  · have : NeZero p := ⟨hp0⟩
    have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
    have hint := cantorDelta_int_eq (p := p) hα1 hα2 n
    have hrhs : 0 ≤ ∑ i ∈ Finset.range (n + 1), (baseDigit p α i : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    have hsub_cast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Int.ofNat_sub hp1
    have hle_int :
        (((p - 1) * ∑ i ∈ Finset.range n, cantorFloorSeq p α i : ℕ) : ℤ) ≤
          (cantorFloorSeq p α n : ℤ) := by
      push_cast
      rw [hsub_cast]
      linarith
    exact Int.ofNat_le.mp hle_int

/-- Natural-number `Δ`-sum identity: for `1 ≤ α < 2` and `[NeZero p]`,
`cantorDelta p α n = ∑ i ∈ Finset.range (n + 1), baseDigit p α i`. -/
theorem cantorDelta_eq_sum_baseDigit {p : ℕ} [NeZero p] {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    (n : ℕ) :
    cantorDelta p α n = ∑ i ∈ Finset.range (n + 1), baseDigit p α i := by
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hle := sub_one_mul_sum_range_le_cantorFloorSeq p hα1 hα2 n
  have hint := cantorDelta_int_eq (p := p) hα1 hα2 n
  have hsub_cast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Int.ofNat_sub hp1
  have hcast : ((cantorDelta p α n : ℕ) : ℤ) =
      ((∑ i ∈ Finset.range (n + 1), baseDigit p α i : ℕ) : ℤ) := by
    rw [cantorDelta_def, Int.ofNat_sub hle]
    push_cast
    rw [hsub_cast]
    exact hint
  exact Nat.cast_injective hcast

/-- One-step recurrence for `cantorDelta`: `Δ_{n+1} = Δₙ + η_{n+1}`. -/
theorem cantorDelta_succ {p : ℕ} [NeZero p] {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) (n : ℕ) :
    cantorDelta p α (n + 1) = cantorDelta p α n + baseDigit p α (n + 1) := by
  rw [cantorDelta_eq_sum_baseDigit hα1 hα2 (n + 1), cantorDelta_eq_sum_baseDigit hα1 hα2 n,
    Finset.sum_range_succ]

/-- Every difference term `cantorDelta p α n` (`[NeZero p]`, `1 ≤ α < 2`) is at least `1`. -/
theorem one_le_cantorDelta {p : ℕ} [NeZero p] {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) (n : ℕ) :
    1 ≤ cantorDelta p α n := by
  rw [cantorDelta_eq_sum_baseDigit hα1 hα2 n]
  calc
    1 = baseDigit p α 0 := rfl
    _ ≤ ∑ i ∈ Finset.range (n + 1), baseDigit p α i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos n))

/-! ### 3. Binary Sumset Theorem (`C₂ + C₂ = ℕ`) -/

private lemma exists_prefix_sum_eq_of_step_le_one {d : ℕ → ℕ} (hd0 : d 0 = 1)
    (hd : ∀ k, d (k + 1) ≤ 1) :
    ∀ n r, 1 ≤ r → r ≤ ∑ i ∈ Finset.range (n + 1), d i →
      ∃ m ≤ n, ∑ i ∈ Finset.range (m + 1), d i = r
  | 0, r, hr1, hr2 => by
    rw [Finset.sum_range_one, hd0] at hr2
    exact ⟨0, le_rfl, by simp [hd0, show r = 1 by omega]⟩
  | n + 1, r, hr1, hr2 => by
    rw [Finset.sum_range_succ] at hr2
    by_cases hle : r ≤ ∑ i ∈ Finset.range (n + 1), d i
    · obtain ⟨m, hm_le, hm_eq⟩ := exists_prefix_sum_eq_of_step_le_one hd0 hd n r hr1 hle
      exact ⟨m, hm_le.trans (Nat.le_succ n), hm_eq⟩
    · have hdn : d (n + 1) ≤ 1 := hd n
      refine ⟨n + 1, le_rfl, ?_⟩
      rw [Finset.sum_range_succ]
      omega

/-- Inductive interval coverage for the binary Cantor sequence: for every `1 ≤ α < 2` and every
`n : ℕ`, the initial interval `[0, cantorPrefixSum 2 α n]` is contained in the sumset of
`Nat.prefixSubsetSums (cantorFloorSeq 2 α) (n + 1)` with itself. -/
theorem Iic_cantorPrefixSum_subset_prefixSubsetSums_add {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) :
    ∀ n : ℕ,
      Set.Iic (cantorPrefixSum 2 α n) ⊆
        Nat.prefixSubsetSums (cantorFloorSeq 2 α) (n + 1) +
          Nat.prefixSubsetSums (cantorFloorSeq 2 α) (n + 1)
  | 0 => by
    intro x hx
    rw [Set.mem_Iic, cantorPrefixSum_zero, cantorFloorSeq_zero 2 hα1 hα2] at hx
    have h0 : 0 ∈ Nat.prefixSubsetSums (cantorFloorSeq 2 α) 1 :=
      Nat.zero_mem_prefixSubsetSums (cantorFloorSeq 2 α) 1
    have h1 : 1 ∈ Nat.prefixSubsetSums (cantorFloorSeq 2 α) 1 := by
      refine Nat.mem_prefixSubsetSums_iff.mpr ⟨{0}, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_singleton] at hi
        subst hi
        exact Finset.mem_range.mpr Nat.zero_lt_one
      · rw [Finset.sum_singleton, cantorFloorSeq_zero 2 hα1 hα2]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl
    · exact Set.add_mem_add h0 h0
    · exact Set.add_mem_add h1 h0
  | n + 1 => by
    intro x hx
    have ih := Iic_cantorPrefixSum_subset_prefixSubsetSums_add hα1 hα2 n
    rw [Set.mem_Iic, cantorPrefixSum_succ] at hx
    set s := cantorPrefixSum 2 α n
    set a := cantorFloorSeq 2 α (n + 1)
    by_cases hxs : x ≤ s
    · obtain ⟨u, hu, v, hv, huv⟩ := ih hxs
      have hmono := Nat.prefixSubsetSums_mono (a := cantorFloorSeq 2 α) (Nat.le_succ (n + 1))
      exact Set.mem_add.mpr ⟨u, hmono hu, v, hmono hv, huv⟩
    · by_cases hax : a ≤ x
      · obtain ⟨u, hu, v, hv, huv⟩ := ih (show x - a ≤ s by omega)
        change u + v = x - a at huv
        obtain ⟨F, hF_sub, rfl⟩ := Nat.mem_prefixSubsetSums_iff.mp hu
        have hn1_notMem : n + 1 ∉ F := fun hmem ↦ (Finset.mem_range.mp (hF_sub hmem)).ne rfl
        have hu_add : ∑ i ∈ F, cantorFloorSeq 2 α i + a ∈
            Nat.prefixSubsetSums (cantorFloorSeq 2 α) (n + 2) := by
          refine Nat.mem_prefixSubsetSums_iff.mpr ⟨insert (n + 1) F, ?_, ?_⟩
          · intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hiF
            · exact Finset.mem_range.mpr (Nat.lt_succ_self (n + 1))
            · exact Finset.range_mono (Nat.le_succ (n + 1)) (hF_sub hiF)
          · rw [Finset.sum_insert hn1_notMem, add_comm]
        have hmono := Nat.prefixSubsetSums_mono (a := cantorFloorSeq 2 α) (Nat.le_succ (n + 1))
        exact Set.mem_add.mpr ⟨_, hu_add, v, hmono hv, by omega⟩
      · have hsx : s < x := Nat.lt_of_not_ge hxs
        have hxa : x < a := Nat.lt_of_not_ge hax
        set r := x - s
        have hr1 : 1 ≤ r := by omega
        have hsa_le : s ≤ a := by
          simpa [s, a, cantorPrefixSum_def] using
            sub_one_mul_sum_range_le_cantorFloorSeq 2 hα1 hα2 (n + 1)
        have hr_lt_delta : r < cantorDelta 2 α (n + 1) := by
          rw [cantorDelta_def]
          have hs_eq : (2 - 1) * ∑ i ∈ Finset.range (n + 1), cantorFloorSeq 2 α i = s := by
            simp [s, cantorPrefixSum_def]
          rw [hs_eq]
          change x - s < a - s
          omega
        have hdelta_succ := cantorDelta_eq_sum_baseDigit (p := 2) hα1 hα2 (n + 1)
        rw [Finset.sum_range_succ] at hdelta_succ
        have hd_le1 : baseDigit 2 α (n + 1) ≤ 1 := by
          have := baseDigit_succ_lt 2 α n
          omega
        have hr_le_sum : r ≤ ∑ i ∈ Finset.range (n + 1), baseDigit 2 α i := by omega
        obtain ⟨m, hm_le, hm_eq⟩ := exists_prefix_sum_eq_of_step_le_one
          (baseDigit_zero 2 α) (fun k ↦ by have := baseDigit_succ_lt 2 α k; omega)
          n r hr1 hr_le_sum
        have hm_delta : cantorDelta 2 α m = r := by
          rw [cantorDelta_eq_sum_baseDigit (p := 2) hα1 hα2 m, hm_eq]
        set w := ∑ i ∈ Finset.range m, cantorFloorSeq 2 α i
        have hw_mem : w ∈ Nat.prefixSubsetSums (cantorFloorSeq 2 α) (n + 1) :=
          Nat.mem_prefixSubsetSums_iff.mpr
            ⟨Finset.range m, Finset.range_mono (Nat.le_succ_of_le hm_le), rfl⟩
        have hcomp_mem : s - w ∈ Nat.prefixSubsetSums (cantorFloorSeq 2 α) (n + 2) :=
          Nat.prefixSubsetSums_mono (Nat.le_succ (n + 1))
            (cantorPrefixSum_sub_mem_prefixSubsetSums 2 α hw_mem)
        have ham_mem :
            cantorFloorSeq 2 α m ∈ Nat.prefixSubsetSums (cantorFloorSeq 2 α) (n + 2) := by
          refine Nat.mem_prefixSubsetSums_iff.mpr ⟨{m}, ?_, by simp⟩
          intro i hi
          rw [Finset.mem_singleton] at hi
          subst hi
          exact Finset.mem_range.mpr (by omega)
        have hw_le_s : w ≤ s :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ_of_le hm_le))
        have hw_le_am : w ≤ cantorFloorSeq 2 α m := by
          simpa [w] using sub_one_mul_sum_range_le_cantorFloorSeq 2 hα1 hα2 m
        have hdelta_m : cantorFloorSeq 2 α m - w = r := by
          simpa [cantorDelta_def, w] using hm_delta
        exact Set.mem_add.mpr ⟨s - w, hcomp_mem, cantorFloorSeq 2 α m, ham_mem, by omega⟩

/-- Every natural number is a sum of two elements of `cantorSumsetSet 2 α` for `1 < α < 2`. -/
theorem forall_exists_add_eq_cantorSumsetSet {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (N : ℕ) :
    ∃ x ∈ cantorSumsetSet 2 α, ∃ y ∈ cantorSumsetSet 2 α, x + y = N := by
  have hN_le : N ≤ cantorPrefixSum 2 α N := by
    calc
      N ≤ N + 1 := Nat.le_succ N
      _ = ∑ _i ∈ Finset.range (N + 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (N + 1), cantorFloorSeq 2 α i :=
        Finset.sum_le_sum fun i _ ↦ one_le_cantorFloorSeq (by norm_num) hα1.le i
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Iic_cantorPrefixSum_subset_prefixSubsetSums_add hα1.le hα2 N hN_le
  exact ⟨x, prefixSubsetSums_subset_cantorSumsetSet 2 α (N + 1) hx,
    y, prefixSubsetSums_subset_cantorSumsetSet 2 α (N + 1) hy, hxy⟩

/-- For every `α : ℝ` with `1 < α < 2`, the sumset `C₂ + C₂` equals all of `ℕ`. -/
theorem sumset_binary_eq_univ {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    cantorSumsetSet 2 α + cantorSumsetSet 2 α = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun N ↦ ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := forall_exists_add_eq_cantorSumsetSet hα1 hα2 N
  exact Set.add_mem_add hx hy

/-! ### 4. Concrete Benchmark Witnesses -/

/-- Concrete evaluation benchmark: `⌊2⁰ * (3 / 2)⌋ = 1`, `⌊2¹ * (3 / 2)⌋ = 3`, and
`⌊2² * (3 / 2)⌋ = 6`. -/
theorem cantorFloorSeq_two_three_halves_eval :
    cantorFloorSeq 2 (3 / 2 : ℝ) 0 = 1 ∧
      cantorFloorSeq 2 (3 / 2 : ℝ) 1 = 3 ∧
      cantorFloorSeq 2 (3 / 2 : ℝ) 2 = 6 := by
  refine ⟨cantorFloorSeq_zero 2 (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [cantorFloorSeq_apply]
    norm_num
  · rw [cantorFloorSeq_apply]
    norm_num

/-- Dyadic-rational non-vacuity benchmark: `α = 3 / 2 ∈ (1, 2)` satisfies
`cantorSumsetSet 2 (3 / 2) + cantorSumsetSet 2 (3 / 2) = Set.univ`. -/
theorem cantorSumsetSet_three_halves_add_self_eq_univ :
    cantorSumsetSet 2 (3 / 2 : ℝ) + cantorSumsetSet 2 (3 / 2 : ℝ) = Set.univ :=
  sumset_binary_eq_univ (by norm_num) (by norm_num)

/-- Irrational non-vacuity benchmark: `α = √2 ∈ (1, 2)` satisfies
`cantorSumsetSet 2 (Real.sqrt 2) + cantorSumsetSet 2 (Real.sqrt 2) = Set.univ`. -/
theorem cantorSumsetSet_sqrt_two_add_self_eq_univ :
    cantorSumsetSet 2 (Real.sqrt 2) + cantorSumsetSet 2 (Real.sqrt 2) = Set.univ := by
  refine sumset_binary_eq_univ ?_ ?_
  · exact Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end Papers.arxiv_2307_07237

namespace Nat

/-- Every `K`-coloring of `Fin N` contains a monochromatic positive-step arithmetic progression of
length `L`. -/
def IsArithProgRamsey (K N L : ℕ) : Prop :=
  ∀ c : Fin N → Fin K, ∃ (r : Fin K) (a d : ℕ), 0 < d ∧
    ∀ v < L, ∃ h : a + v * d < N, c ⟨a + v * d, h⟩ = r

private lemma isArithProgRamsey_mono_length {K N L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (h : IsArithProgRamsey K N L₂) : IsArithProgRamsey K N L₁ := by
  intro c
  obtain ⟨r, a, d, hd, hap⟩ := h c
  exact ⟨r, a, d, hd, fun v hv ↦ hap v (lt_of_lt_of_le hv hL)⟩

private lemma isArithProgRamsey_zero {K N : ℕ} (hK : 0 < K) : IsArithProgRamsey K N 0 :=
  fun _ ↦ ⟨⟨0, hK⟩, 0, 1, Nat.one_pos, fun _ hv ↦ False.elim (Nat.not_lt_zero _ hv)⟩

/-- Inverse van der Waerden function `W⁻¹(K, N)`: the maximum progression length `L ≤ N` forced in
every `K`-coloring of `Fin N` (and `0` when `K = 0`). -/
noncomputable def inverseVanDerWaerden (K N : ℕ) : ℕ :=
  if 0 < K then sSup {L : ℕ | L ≤ N ∧ IsArithProgRamsey K N L} else 0

theorem inverseVanDerWaerden_zero_right (K : ℕ) : inverseVanDerWaerden K 0 = 0 := by
  unfold inverseVanDerWaerden
  split_ifs with hK
  · refine le_antisymm ?_ (Nat.zero_le _)
    exact csSup_le ⟨0, le_rfl, isArithProgRamsey_zero hK⟩ fun L hL ↦ hL.1
  · rfl

theorem inverseVanDerWaerden_one_left (N : ℕ) : inverseVanDerWaerden 1 N = N := by
  unfold inverseVanDerWaerden
  rw [ite_eq_left Nat.one_pos]
  have hmem : N ∈ {L : ℕ | L ≤ N ∧ IsArithProgRamsey 1 N L} := by
    refine ⟨le_rfl, fun c ↦ ⟨0, 0, 1, Nat.one_pos, fun v hv ↦ ⟨by simpa using hv, ?_⟩⟩⟩
    exact Subsingleton.elim _ _
  refine le_antisymm ?_ (le_csSup ⟨N, fun L hL ↦ hL.1⟩ hmem)
  exact csSup_le ⟨N, hmem⟩ fun L hL ↦ hL.1

theorem isArithProgRamsey_inverseVanDerWaerden {K N : ℕ} (h : 0 < K ∨ 0 < N) :
    IsArithProgRamsey K N (inverseVanDerWaerden K N) := by
  unfold inverseVanDerWaerden
  split_ifs with hK
  · have hne : {L : ℕ | L ≤ N ∧ IsArithProgRamsey K N L}.Nonempty :=
      ⟨0, Nat.zero_le N, isArithProgRamsey_zero hK⟩
    have hbdd : BddAbove {L : ℕ | L ≤ N ∧ IsArithProgRamsey K N L} := ⟨N, fun _ hL ↦ hL.1⟩
    exact (Nat.sSup_mem hne hbdd).2
  · rcases h with hK' | hN
    · exact False.elim (hK hK')
    · intro c
      have hK0 : K = 0 := by omega
      subst hK0
      exact (c ⟨0, hN⟩).elim0

theorem inverseVanDerWaerden_mono_right {K N₁ N₂ : ℕ} (hK : 0 < K) (hN : N₁ ≤ N₂) :
    inverseVanDerWaerden K N₁ ≤ inverseVanDerWaerden K N₂ := by
  unfold inverseVanDerWaerden
  rw [ite_eq_left hK, ite_eq_left hK]
  refine csSup_le_csSup ⟨N₂, fun _ hL ↦ hL.1⟩ ⟨0, Nat.zero_le N₁, isArithProgRamsey_zero hK⟩ ?_
  rintro L ⟨hLN, hram⟩
  refine ⟨hLN.trans hN, fun c ↦ ?_⟩
  obtain ⟨r, a, d, hd, hap⟩ := hram (fun i : Fin N₁ ↦ c ⟨i.1, lt_of_lt_of_le i.2 hN⟩)
  exact ⟨r, a, d, hd, fun v hv ↦ let ⟨h1, h2⟩ := hap v hv; ⟨lt_of_lt_of_le h1 hN, h2⟩⟩

theorem inverseVanDerWaerden_lt_of_pow_ge {K N L : ℕ} (hK : 0 < K) (hL : 2 ≤ L)
    (hpow : 4 * L ^ 2 * N ≤ K ^ (L - 1)) : inverseVanDerWaerden K N < L := by
  by_cases hNL : N < L
  · unfold inverseVanDerWaerden
    rw [ite_eq_left hK]
    exact lt_of_le_of_lt
      (csSup_le ⟨0, Nat.zero_le N, isArithProgRamsey_zero hK⟩ fun _ hM ↦ hM.1) hNL
  push Not at hNL
  have hnot : ¬ IsArithProgRamsey K N L := by
    classical
    have hK_ne : (K : ENNReal) ≠ 0 := by exact_mod_cast hK.ne'
    have hK_top : (K : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top K
    let p : Fin N → PMF (Fin K) := fun _ ↦
      ⟨fun _ ↦ (K : ENNReal)⁻¹, by
        simpa [ENNReal.mul_inv_cancel hK_ne hK_top] using
          hasSum_fintype (fun _ : Fin K ↦ (K : ENNReal)⁻¹)⟩
    let ι := {q : Fin N × Fin N // 0 < q.2.1 ∧ q.1.1 + (L - 1) * q.2.1 < N}
    let vbl : ι → Finset (Fin N) := fun i ↦
      Finset.univ.image fun v : Fin L ↦
        ⟨i.1.1.1 + v.1 * i.1.2.1, by
          have h1 : v.1 ≤ L - 1 := by omega
          have h2 : v.1 * i.1.2.1 ≤ (L - 1) * i.1.2.1 := Nat.mul_le_mul_right _ h1
          have := i.2.2
          omega⟩
    have hvbl_card : ∀ i : ι, (vbl i).card = L := fun i ↦ by
      rw [Finset.card_image_of_injective]
      · simp
      · intro v₁ v₂ hv
        have hval : i.1.1.1 + v₁.1 * i.1.2.1 = i.1.1.1 + v₂.1 * i.1.2.1 := congrArg Fin.val hv
        have hmul : v₁.1 * i.1.2.1 = v₂.1 * i.1.2.1 := Nat.add_left_cancel hval
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right i.2.1 hmul)
    let A : ι → Set (Fin N → Fin K) := fun i ↦ {c | ∃ r : Fin K, ∀ x ∈ vbl i, c x = r}
    have hA : ∀ i : ι, DependsOn (· ∈ A i) (vbl i : Set (Fin N)) := by
      intro i c₁ c₂ h
      simp only [A, Set.mem_ofPred_eq]
      exact propext (exists_congr fun r ↦ forall₂_congr fun x hx ↦ by rw [h x hx])
    have hq : ∀ i : ι,
        ((Cslib.Probability.PMF.pi p).toOuterMeasure (A i)).toReal ≤ ((K : ℝ) ^ (L - 1))⁻¹ := by
      intro i
      have hmono : ∀ r : Fin K,
          (Cslib.Probability.PMF.pi p).toOuterMeasure {c | ∀ x ∈ vbl i, c x = r} =
            ((K : ENNReal)⁻¹) ^ L := by
        intro r
        have hset : {c : Fin N → Fin K | ∀ x ∈ vbl i, c x = r} =
            {c | ∀ x : Fin N, c x ∈ if x ∈ vbl i then ({r} : Set (Fin K)) else Set.univ} := by
          ext c
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hc x
            split_ifs with hx
            · exact hc x hx
            · trivial
          · intro hc x hx
            simpa [hx] using hc x
        rw [hset, Cslib.Probability.PMF.toOuterMeasure_pi_forall]
        have hterm : ∀ x : Fin N,
            (p x).toOuterMeasure (if x ∈ vbl i then ({r} : Set (Fin K)) else Set.univ) =
              if x ∈ vbl i then (K : ENNReal)⁻¹ else 1 := by
          intro x
          split_ifs with hx
          · rw [PMF.toOuterMeasure_apply_singleton]
            rfl
          · rw [PMF.toOuterMeasure_apply, Set.indicator_univ, (p x).tsum_coe]
        simp_rw [hterm]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          Finset.filter_mem_eq_inter, Finset.univ_inter, hvbl_card i]
      have hle_enn : (Cslib.Probability.PMF.pi p).toOuterMeasure (A i) ≤
          ((K : ENNReal)⁻¹) ^ (L - 1) := by
        have hAi : A i = ⋃ r : Fin K, {c : Fin N → Fin K | ∀ x ∈ vbl i, c x = r} := by
          ext c; simp [A]
        rw [hAi]
        calc
          (Cslib.Probability.PMF.pi p).toOuterMeasure
              (⋃ r : Fin K, {c : Fin N → Fin K | ∀ x ∈ vbl i, c x = r})
            ≤ ∑ r : Fin K,
                (Cslib.Probability.PMF.pi p).toOuterMeasure
                  {c : Fin N → Fin K | ∀ x ∈ vbl i, c x = r} :=
              MeasureTheory.measure_iUnion_fintype_le _ _
          _ = (K : ENNReal) * ((K : ENNReal)⁻¹) ^ L := by
              simp [hmono]
          _ = ((K : ENNReal)⁻¹) ^ (L - 1) := by
              have hL1 : L = (L - 1) + 1 := by omega
              conv_lhs =>
                rw [hL1, pow_add, pow_one, mul_comm (((K : ENNReal)⁻¹) ^ (L - 1)), ← mul_assoc,
                  ENNReal.mul_inv_cancel hK_ne hK_top, one_mul]
      have hne_top : ((K : ENNReal)⁻¹) ^ (L - 1) ≠ ⊤ :=
        ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hK_ne)
      have hreal := ENNReal.toReal_mono hne_top hle_enn
      simpa [ENNReal.toReal_pow, ENNReal.toReal_inv, inv_pow] using hreal
    have hd : ∀ i : ι,
        (Finset.univ.filter fun j : ι ↦ j ≠ i ∧ ¬Disjoint (vbl i) (vbl j)).card ≤ L ^ 2 * N := by
      intro i
      let S := Finset.univ.filter fun j : ι ↦ j ≠ i ∧ ¬Disjoint (vbl i) (vbl j)
      have hex : ∀ j : S, ∃ u v : Fin L,
          i.1.1.1 + u.1 * i.1.2.1 = j.1.1.1.1 + v.1 * j.1.1.2.1 := by
        intro j
        have hnd : ¬Disjoint (vbl i) (vbl j.1) := (Finset.mem_filter.mp j.2).2.2
        obtain ⟨x, hxi, hxj⟩ := Finset.not_disjoint_iff.mp hnd
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hxi
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hxj
        refine ⟨u, v, ?_⟩
        have h1 : i.1.1.1 + u.1 * i.1.2.1 = x.1 := congrArg Fin.val hu
        have h2 : j.1.1.1.1 + v.1 * j.1.1.2.1 = x.1 := congrArg Fin.val hv
        exact h1.trans h2.symm
      let enc : S → Fin L × Fin L × Fin N := fun j ↦
        ((hex j).choose, (hex j).choose_spec.choose, j.1.1.2)
      have henc : Function.Injective enc := by
        intro j₁ j₂ hEq
        have hu : ((hex j₁).choose : ℕ) = (hex j₂).choose := congrArg (fun t ↦ t.1.1) hEq
        have hv : ((hex j₁).choose_spec.choose : ℕ) = (hex j₂).choose_spec.choose :=
          congrArg (fun t ↦ t.2.1.1) hEq
        have hd_eq : j₁.1.1.2 = j₂.1.1.2 := congrArg (fun t ↦ t.2.2) hEq
        have hd_val : j₁.1.1.2.1 = j₂.1.1.2.1 := congrArg Fin.val hd_eq
        have h1 := (hex j₁).choose_spec.choose_spec
        have h2 := (hex j₂).choose_spec.choose_spec
        have ha : j₁.1.1.1.1 = j₂.1.1.1.1 := by
          have hmul : (hex j₁).choose_spec.choose.1 * j₁.1.1.2.1 =
              (hex j₂).choose_spec.choose.1 * j₂.1.1.2.1 := by rw [hv, hd_val]
          have hmul' : (hex j₁).choose.1 * i.1.2.1 = (hex j₂).choose.1 * i.1.2.1 := by rw [hu]
          omega
        exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext ha) hd_eq))
      have hcard := Fintype.card_le_of_injective enc henc
      rw [Fintype.card_coe] at hcard
      simpa [Fintype.card_prod, sq, mul_assoc] using hcard
    have hlll : Real.exp 1 * ((K : ℝ) ^ (L - 1))⁻¹ * ((L ^ 2 * N : ℕ) + 1) ≤ 1 := by
      have hK_pos : (0 : ℝ) < (K : ℝ) ^ (L - 1) := by positivity
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hL2N : 3 ≤ L ^ 2 * N := by nlinarith
      have hnum : (3 : ℝ) * ((L ^ 2 * N : ℕ) + 1) ≤ (K : ℝ) ^ (L - 1) := by
        have hassoc : 4 * L ^ 2 * N = 4 * (L ^ 2 * N) := by ring
        have hnat : 3 * (L ^ 2 * N + 1) ≤ K ^ (L - 1) := by omega
        exact_mod_cast hnat
      have hmul_le : Real.exp 1 * ((L ^ 2 * N : ℕ) + 1) ≤ (K : ℝ) ^ (L - 1) := by
        calc
          Real.exp 1 * ((L ^ 2 * N : ℕ) + 1)
            ≤ 3 * ((L ^ 2 * N : ℕ) + 1) :=
              mul_le_mul_of_nonneg_right he3 (by positivity)
          _ ≤ (K : ℝ) ^ (L - 1) := hnum
      have hrew : Real.exp 1 * ((K : ℝ) ^ (L - 1))⁻¹ * ((L ^ 2 * N : ℕ) + 1) =
          (Real.exp 1 * ((L ^ 2 * N : ℕ) + 1)) / (K : ℝ) ^ (L - 1) := by ring
      rw [hrew, div_le_one hK_pos]
      exact hmul_le
    have hpos := Cslib.Probability.PMF.pi_iInter_compl_pos p A vbl hA hd hq hlll
    have hne : (⋂ i : ι, (A i)ᶜ).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hpos
      simp at hpos
    obtain ⟨c, hc⟩ := hne
    intro hram
    obtain ⟨r, a, d, hd_pos, hap⟩ := hram c
    obtain ⟨ha, _⟩ := hap 0 (by omega)
    obtain ⟨hlast, _⟩ := hap (L - 1) (by omega)
    have hd_lt : d < N := by
      have : 1 * d ≤ (L - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    let i : ι := ⟨(⟨a, by simpa using ha⟩, ⟨d, hd_lt⟩), hd_pos, hlast⟩
    have hc_not : c ∉ A i := Set.mem_iInter.mp hc i
    apply hc_not
    refine ⟨r, fun x hx ↦ ?_⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, hcv⟩ := hap v.1 v.2
    exact hcv
  unfold inverseVanDerWaerden
  rw [ite_eq_left hK]
  have hle : sSup {M : ℕ | M ≤ N ∧ IsArithProgRamsey K N M} ≤ L - 1 := by
    refine csSup_le ⟨0, Nat.zero_le N, isArithProgRamsey_zero hK⟩ ?_
    rintro M ⟨_, hM⟩
    by_contra hgt
    exact hnot (isArithProgRamsey_mono_length (by omega) hM)
  omega

end Nat
