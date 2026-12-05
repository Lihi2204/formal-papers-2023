module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bunder, Joseph Tonien, "On the
   linear space of the two-sided generalized Fibonacci sequences", arXiv:2304.02871,
   https://arxiv.org/abs/2304.02871v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2304_02871.FibonacciSpace
public import Papers.arxiv_2304_02871.LoebCoefficients

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Generalized Binomial Formulas for Two-Sided Fibonacci Sequences

This module formalizes the explicit generalized binomial formulas of Section 3 of Bunder and
Tonien, *On the linear space of the two-sided generalized Fibonacci sequences* (`arXiv:2304.02871`),
under standard Lean axioms.

Using the Loeb generalized binomial coefficients $\left\langle \binom{n}{i} \right\rangle$ from
`Papers.arxiv_2304_02871.LoebCoefficients`, we characterize the exact finite support of the
shifted generalized binomial coefficients $\left\langle \binom{n - i k}{i - 1} \right\rangle$ in
both the nonnegative ($n \ge 0$) and negative ($n \le -1$) regimes, define the two-sided auxiliary
sequence $A_n$, establish its initial values and two-sided recurrences via Pascal recursion, and
derive closed-form two-sided and finite-interval binomial formulas for the sum sequence $S$, all
standard basis sequences $B^{(j)}$, and arbitrary order-$k$ generalized Fibonacci sequences.

## Main declarations

* `Papers.arxiv_2304_02871.genBinom_shift_ne_zero_iff`: support characterization for
  $\left\langle \binom{n - i k}{i - 1} \right\rangle \neq 0$ across $n \ge 0$ and $n \le -1$.
* `Papers.arxiv_2304_02871.nonneg_shift_bounds_iff_mem_Icc`,
  `Papers.arxiv_2304_02871.nonneg_shift_bounds_iff_rat`,
  `Papers.arxiv_2304_02871.neg_shift_bounds_iff_mem_Icc`,
  `Papers.arxiv_2304_02871.neg_shift_bounds_iff_rat`: rational and floor/ceiling interval
  equivalences for the summation index bounds.
* `Papers.arxiv_2304_02871.finite_support_auxSeqA_term`: finiteness of the support of the
  summand in the generalized binomial sum for $A_n$.
* `Papers.arxiv_2304_02871.auxSeqA`: the auxiliary two-sided sequence $A_n$.
* `Papers.arxiv_2304_02871.auxSeqA_spec`: initial vanishing $A_0 = \dots = A_{k-1} = 0$ and
  recurrences $A_n = \sum_{m=1}^k A_{n-m} - 1$ and $A_n = 2 A_{n-1} - A_{n-k-1}$.
* `Papers.arxiv_2304_02871.auxSeqA_eq_intCast`: integer-valuedness of `auxSeqA K k n` for all
  `2 ≤ k` and `n : ℤ`.
* `Papers.arxiv_2304_02871.sumBasisSeq_eq_one_sub_mul_auxSeqA`,
  `Papers.arxiv_2304_02871.sumBasisSeq_eq_genBinom_finsum`: explicit two-sided generalized
  binomial formula for $S_n$.
* `Papers.arxiv_2304_02871.sumBasisSeq_natCast_eq_choose_sum`,
  `Papers.arxiv_2304_02871.sumBasisSeq_of_nonneg_eq_choose_sum`,
  `Papers.arxiv_2304_02871.sumBasisSeq_of_neg_eq_genBinom_sum`: finite-range binomial formulas
  for $S_n$ on $n \ge 0$ and $n \le -1$.
* `Papers.arxiv_2304_02871.basisSeq_eq_neg_auxSeqA_add_auxSeqA`,
  `Papers.arxiv_2304_02871.basisSeq_eq_genBinom_finsum`: explicit two-sided generalized binomial
  formulas for all standard basis sequences $B^{(j)}_n$ ($0 \le j < k$).
* `Papers.arxiv_2304_02871.fibonacciSeq_eq_sum_genBinom_finsum`,
  `Papers.arxiv_2304_02871.examplePentanacciReal_eq_sum_genBinom_finsum`: explicit two-sided
  generalized binomial expansion for arbitrary order-$k$ Fibonacci sequences and the Section 1
  pentanacci sequence over `ℝ`.

## Source correspondence

* Section 1 (, pentanacci example): `examplePentanacciReal_eq_sum_genBinom_finsum`.
* Section 3, Theorem 4 (, lines 755–814): `genBinom_shift_ne_zero_iff`,
  `finite_support_auxSeqA_term`, `auxSeqA`, `auxSeqA_eq_intCast`, `not_isFibonacciSeq_auxSeqA`,
  `auxSeqA_natCast_of_lt`, `auxSeqA_of_lt_int`, `auxSeqA_self`, `auxSeqA_eq_two_mul_sub`,
  `auxSeqA_eq_sum_sub_one`, `auxSeqA_spec`, `auxSeqA_real_three_three`,
  `auxSeqA_complex_three_neg_four`, `auxSeqA_complex_three_four`.
* Section 3, Theorem 5 (, , lines 821–845):
  `sumBasisSeq_eq_one_sub_mul_auxSeqA`, `sumBasisSeq_eq_genBinom_finsum`.
* Section 3, Theorem 6 (, , ,
  lines 847–869): `nonneg_shift_bounds_iff_mem_Icc`, `nonneg_shift_bounds_iff_rat`,
  `neg_shift_bounds_iff_mem_Icc`, `neg_shift_bounds_iff_rat`, `sumBasisSeq_natCast_eq_choose_sum`,
  `sumBasisSeq_of_nonneg_eq_choose_sum`, `sumBasisSeq_of_neg_eq_genBinom_sum`.
* Section 3, Theorem 7 (, lines 872–899):
  `basisSeq_eq_neg_auxSeqA_add_auxSeqA`, `basisSeq_eq_genBinom_finsum`,
  `basisSeq_last_natCast_eq_choose_sum`, `fibonacciSeq_eq_sum_genBinom_finsum`,
  `basisSeq_real_three_one_neg_two`, `basisSeq_complex_three_one_neg_two`,
  `sumBasisSeq_real_three_five`, `basisSeq_complex_three_one_five`,
  `examplePentanacciReal_eq_sum_genBinom_finsum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02871

/-! ### Support bounds and finite-support guards for shifted generalized binomial sums -/

section SupportBounds

/-- For `2 ≤ k`, the shifted Loeb generalized binomial coefficient
$\left\langle \binom{n - i k}{i - 1} \right\rangle$ is nonzero if and only if either
`0 ≤ n`, `1 ≤ i`, and `i * (k + 1) ≤ n + 1`, or `n ≤ -1`, `n + 1 ≤ i * k`, and
`i * (k + 1) ≤ n + 1`. -/
theorem genBinom_shift_ne_zero_iff {k : ℕ} (hk : 2 ≤ k) (n i : ℤ) :
    genBinom (n - i * (k : ℤ)) (i - 1) ≠ 0 ↔
      (0 ≤ n ∧ 1 ≤ i ∧ i * ((k : ℤ) + 1) ≤ n + 1) ∨
      (n ≤ -1 ∧ n + 1 ≤ i * (k : ℤ) ∧ i * ((k : ℤ) + 1) ≤ n + 1) := by
  have hk_int : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  rw [genBinom_ne_zero_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      refine ⟨?_, by linarith, by linarith⟩
      nlinarith
    · right
      have hi_nonpos : i ≤ 0 := by linarith
      refine ⟨?_, by linarith, by linarith⟩
      nlinarith
  · rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- Rational inequality equivalence for the nonnegative-regime summation index bounds
`1 ≤ i` and `i * (k + 1) ≤ n + 1`. -/
theorem nonneg_shift_bounds_iff_rat {k : ℕ} (n i : ℤ) :
    1 ≤ i ∧ i * ((k : ℤ) + 1) ≤ n + 1 ↔
      (1 : ℚ) ≤ (i : ℚ) ∧ (i : ℚ) ≤ ((n : ℚ) + 1) / ((k : ℚ) + 1) := by
  have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  rw [le_div_iff₀ hk1_pos]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by exact_mod_cast h1, ?_⟩
    exact_mod_cast h2
  · rintro ⟨h1, h2⟩
    refine ⟨by exact_mod_cast h1, ?_⟩
    exact_mod_cast h2

/-- Finite integer-interval equivalence for the nonnegative-regime summation index bounds
`1 ≤ i` and `i * (k + 1) ≤ n + 1`. -/
theorem nonneg_shift_bounds_iff_mem_Icc {k : ℕ} (n i : ℤ) :
    1 ≤ i ∧ i * ((k : ℤ) + 1) ≤ n + 1 ↔
      i ∈ Finset.Icc (1 : ℤ) ⌊((n : ℚ) + 1) / ((k : ℚ) + 1)⌋ := by
  rw [Finset.mem_Icc, Int.le_floor, nonneg_shift_bounds_iff_rat]
  exact and_congr_left' (by norm_cast)

/-- Rational inequality equivalence for the negative-regime summation index bounds
`n + 1 ≤ i * k` and `i * (k + 1) ≤ n + 1` when `2 ≤ k`. -/
theorem neg_shift_bounds_iff_rat {k : ℕ} (hk : 2 ≤ k) (n i : ℤ) :
    n + 1 ≤ i * (k : ℤ) ∧ i * ((k : ℤ) + 1) ≤ n + 1 ↔
      ((n : ℚ) + 1) / (k : ℚ) ≤ (i : ℚ) ∧ (i : ℚ) ≤ ((n : ℚ) + 1) / ((k : ℚ) + 1) := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := by
    have hk0 : 0 < k := by omega
    exact_mod_cast hk0
  have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  rw [div_le_iff₀ hk_pos, le_div_iff₀ hk1_pos]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · exact_mod_cast h1
    · exact_mod_cast h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · exact_mod_cast h1
    · exact_mod_cast h2

/-- Finite integer-interval equivalence for the negative-regime summation index bounds
`n + 1 ≤ i * k` and `i * (k + 1) ≤ n + 1` when `2 ≤ k`. -/
theorem neg_shift_bounds_iff_mem_Icc {k : ℕ} (hk : 2 ≤ k) (n i : ℤ) :
    n + 1 ≤ i * (k : ℤ) ∧ i * ((k : ℤ) + 1) ≤ n + 1 ↔
      i ∈ Finset.Icc ⌈((n : ℚ) + 1) / (k : ℚ)⌉ ⌊((n : ℚ) + 1) / ((k : ℚ) + 1)⌋ := by
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, neg_shift_bounds_iff_rat hk]

/-- For `2 ≤ k` and `0 ≤ n`, $\left\langle \binom{n - i k}{i - 1} \right\rangle \neq 0$ holds
if and only if `1 ≤ (i : ℚ) ≤ (n + 1) / (k + 1)`. -/
theorem genBinom_shift_ne_zero_iff_rat_of_nonneg {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 0 ≤ n)
    (i : ℤ) :
    genBinom (n - i * (k : ℤ)) (i - 1) ≠ 0 ↔
      (1 : ℚ) ≤ (i : ℚ) ∧ (i : ℚ) ≤ ((n : ℚ) + 1) / ((k : ℚ) + 1) := by
  rw [genBinom_shift_ne_zero_iff hk, ← nonneg_shift_bounds_iff_rat]
  refine ⟨?_, fun h ↦ Or.inl ⟨hn, h⟩⟩
  rintro (⟨_, h⟩ | ⟨hn_neg, _⟩)
  · exact h
  · omega

/-- For `2 ≤ k` and `0 ≤ n`, $\left\langle \binom{n - i k}{i - 1} \right\rangle \neq 0$ holds
if and only if `i ∈ Finset.Icc 1 ⌊(n + 1) / (k + 1)⌋`. -/
theorem genBinom_shift_ne_zero_iff_mem_Icc_of_nonneg {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 0 ≤ n)
    (i : ℤ) :
    genBinom (n - i * (k : ℤ)) (i - 1) ≠ 0 ↔
      i ∈ Finset.Icc (1 : ℤ) ⌊((n : ℚ) + 1) / ((k : ℚ) + 1)⌋ := by
  rw [genBinom_shift_ne_zero_iff_rat_of_nonneg hk hn, ← nonneg_shift_bounds_iff_rat,
    nonneg_shift_bounds_iff_mem_Icc]

/-- For `2 ≤ k` and `n ≤ -1`, $\left\langle \binom{n - i k}{i - 1} \right\rangle \neq 0$ holds
if and only if `(n + 1) / k ≤ (i : ℚ) ≤ (n + 1) / (k + 1)`. -/
theorem genBinom_shift_ne_zero_iff_rat_of_neg {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : n ≤ -1)
    (i : ℤ) :
    genBinom (n - i * (k : ℤ)) (i - 1) ≠ 0 ↔
      ((n : ℚ) + 1) / (k : ℚ) ≤ (i : ℚ) ∧ (i : ℚ) ≤ ((n : ℚ) + 1) / ((k : ℚ) + 1) := by
  rw [genBinom_shift_ne_zero_iff hk, ← neg_shift_bounds_iff_rat hk]
  refine ⟨?_, fun h ↦ Or.inr ⟨hn, h⟩⟩
  rintro (⟨hn_nonneg, _⟩ | ⟨_, h⟩)
  · omega
  · exact h

/-- For `2 ≤ k` and `n ≤ -1`, $\left\langle \binom{n - i k}{i - 1} \right\rangle \neq 0$ holds
if and only if `i ∈ Finset.Icc ⌈(n + 1) / k⌉ ⌊(n + 1) / (k + 1)⌋`. -/
theorem genBinom_shift_ne_zero_iff_mem_Icc_of_neg {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : n ≤ -1)
    (i : ℤ) :
    genBinom (n - i * (k : ℤ)) (i - 1) ≠ 0 ↔
      i ∈ Finset.Icc ⌈((n : ℚ) + 1) / (k : ℚ)⌉ ⌊((n : ℚ) + 1) / ((k : ℚ) + 1)⌋ := by
  rw [genBinom_shift_ne_zero_iff_rat_of_neg hk hn, ← neg_shift_bounds_iff_rat hk,
    neg_shift_bounds_iff_mem_Icc hk]

private lemma support_auxSeqA_term_subset_of_nonneg (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k)
    {n : ℤ} (hn : 0 ≤ n) :
    (Function.support fun i : ℤ ↦
      (-1 : K) ^ i * (genBinom (n - i * (k : ℤ)) (i - 1) : K) *
        (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1))) ⊆
      (Finset.Icc (1 : ℤ) ⌊((n : ℚ) + 1) / ((k : ℚ) + 1)⌋ : Set ℤ) := by
  intro i hi
  rw [Function.mem_support] at hi
  have hgb : genBinom (n - i * (k : ℤ)) (i - 1) ≠ 0 := by
    intro hzero
    apply hi
    rw [hzero, Int.cast_zero, mul_zero, zero_mul]
  exact Finset.mem_coe.mpr ((genBinom_shift_ne_zero_iff_mem_Icc_of_nonneg hk hn i).mp hgb)

private lemma support_auxSeqA_term_subset_of_neg (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k)
    {n : ℤ} (hn : n ≤ -1) :
    (Function.support fun i : ℤ ↦
      (-1 : K) ^ i * (genBinom (n - i * (k : ℤ)) (i - 1) : K) *
        (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1))) ⊆
      (Finset.Icc ⌈((n : ℚ) + 1) / (k : ℚ)⌉ ⌊((n : ℚ) + 1) / ((k : ℚ) + 1)⌋ : Set ℤ) := by
  intro i hi
  rw [Function.mem_support] at hi
  have hgb : genBinom (n - i * (k : ℤ)) (i - 1) ≠ 0 := by
    intro hzero
    apply hi
    rw [hzero, Int.cast_zero, mul_zero, zero_mul]
  exact Finset.mem_coe.mpr ((genBinom_shift_ne_zero_iff_mem_Icc_of_neg hk hn i).mp hgb)

/-- For any field `K` and `2 ≤ k`, the summand
$i \mapsto (-1)^i \left\langle \binom{n - i k}{i - 1} \right\rangle 2^{n + 1 - i(k + 1)}$
has finite support on `ℤ`. -/
theorem finite_support_auxSeqA_term (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (Function.support fun i : ℤ ↦
      (-1 : K) ^ i * (genBinom (n - i * (k : ℤ)) (i - 1) : K) *
        (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1))).Finite := by
  by_cases hn : 0 ≤ n
  · exact (Finset.finite_toSet _).subset (support_auxSeqA_term_subset_of_nonneg K hk hn)
  · have hn_neg : n ≤ -1 := by omega
    exact (Finset.finite_toSet _).subset (support_auxSeqA_term_subset_of_neg K hk hn_neg)

end SupportBounds

/-! ### Auxiliary sequence $A_n$ and its two-sided recurrences -/

section AuxSeqA

/-- The two-sided auxiliary sequence
$A_n = \sum_{i \in \mathbb{Z}} (-1)^i \left\langle \binom{n - i k}{i - 1} \right\rangle
2^{n + 1 - i(k + 1)}$ over a field `K`. -/
noncomputable def auxSeqA (K : Type*) [Field K] (k : ℕ) (n : ℤ) : K :=
  ∑ᶠ i : ℤ,
    (-1 : K) ^ i * (genBinom (n - i * (k : ℤ)) (i - 1) : K) *
      (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1))

/-- Unfolding lemma for `auxSeqA`. -/
theorem auxSeqA_def (K : Type*) [Field K] (k : ℕ) (n : ℤ) :
    auxSeqA K k n =
      ∑ᶠ i : ℤ,
        (-1 : K) ^ i * (genBinom (n - i * (k : ℤ)) (i - 1) : K) *
          (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1)) := by
  rfl

/-- Finite-interval classical binomial sum expression for `auxSeqA` when `0 ≤ n` (`2 ≤ k`). -/
theorem auxSeqA_of_nonneg_eq_choose_sum {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) {n : ℤ}
    (hn : 0 ≤ n) :
    auxSeqA K k n =
      ∑ i ∈ Finset.Icc (1 : ℤ) ⌊((n : ℚ) + 1) / ((k : ℚ) + 1)⌋,
        (-1 : K) ^ i * (((n - i * (k : ℤ)).natAbs.choose (i - 1).natAbs : ℕ) : K) *
          (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1)) := by
  rw [auxSeqA_def,
    finsum_eq_sum_of_support_subset _ (support_auxSeqA_term_subset_of_nonneg K hk hn)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi1, hik⟩ := (nonneg_shift_bounds_iff_mem_Icc (k := k) n i).mpr hi
  rw [genBinom_of_nonneg (by omega : 0 ≤ i - 1) (by linarith : i - 1 ≤ n - i * (k : ℤ)),
    Int.cast_natCast]

/-- Natural-number classical binomial sum expression for `auxSeqA K k (n : ℤ)` (`2 ≤ k`). -/
theorem auxSeqA_natCast_eq_choose_sum {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    auxSeqA K k (n : ℤ) =
      ∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
        (-1 : K) ^ i * (((n - i * k).choose (i - 1) : ℕ) : K) *
          (2 : K) ^ (n + 1 - i * (k + 1)) := by
  rw [auxSeqA_of_nonneg_eq_choose_sum hk (Int.natCast_nonneg n)]
  symm
  refine Finset.sum_bij (fun (i : ℕ) _ ↦ (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hik_nat : i * (k + 1) ≤ n + 1 := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp hi.2
    have hik_int : (i : ℤ) * ((k : ℤ) + 1) ≤ (n : ℤ) + 1 := by exact_mod_cast hik_nat
    exact (nonneg_shift_bounds_iff_mem_Icc (k := k) (n : ℤ) (i : ℤ)).mp
      ⟨by exact_mod_cast hi.1, hik_int⟩
  · intro i₁ _ i₂ _ h
    exact Nat.cast_injective h
  · intro j hj
    obtain ⟨hj1, hjk⟩ := (nonneg_shift_bounds_iff_mem_Icc (k := k) (n : ℤ) j).mpr hj
    refine ⟨j.natAbs, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Int.natAbs_of_nonneg (by omega)⟩
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos k)]
    have hja : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg (by omega)
    have hjk' : (j.natAbs : ℤ) * ((k : ℤ) + 1) ≤ (n : ℤ) + 1 := by rwa [hja]
    exact_mod_cast hjk'
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hik_nat : i * (k + 1) ≤ n + 1 := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp hi.2
    have hik_eq : i * (k + 1) = i * k + i := Nat.mul_succ i k
    have hcast_ik : ((i * k : ℕ) : ℤ) = (i : ℤ) * (k : ℤ) := Nat.cast_mul i k
    have hcast_ik1 : ((i * (k + 1) : ℕ) : ℤ) = (i : ℤ) * ((k : ℤ) + 1) := by push_cast; ring
    have habs1 : ((n : ℤ) - (i : ℤ) * (k : ℤ)).natAbs = n - i * k := by omega
    have habs2 : ((i : ℤ) - 1).natAbs = i - 1 := by omega
    have hexp : (n : ℤ) + 1 - (i : ℤ) * ((k : ℤ) + 1) = ((n + 1 - i * (k + 1) : ℕ) : ℤ) := by
      omega
    rw [zpow_natCast, habs1, habs2, hexp, zpow_natCast]

/-- Finite-interval generalized binomial sum expression for `auxSeqA` when `n ≤ -1` (`2 ≤ k`). -/
theorem auxSeqA_of_neg_eq_genBinom_sum {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) {n : ℤ}
    (hn : n ≤ -1) :
    auxSeqA K k n =
      ∑ i ∈ Finset.Icc ⌈((n : ℚ) + 1) / (k : ℚ)⌉ ⌊((n : ℚ) + 1) / ((k : ℚ) + 1)⌋,
        (-1 : K) ^ i * (genBinom (n - i * (k : ℤ)) (i - 1) : K) *
          (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1)) := by
  rw [auxSeqA_def,
    finsum_eq_sum_of_support_subset _ (support_auxSeqA_term_subset_of_neg K hk hn)]

/-- Initial vanishing `A_n = 0` for all integers `0 ≤ n < k` (`2 ≤ k`). -/
theorem auxSeqA_of_lt_int {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) {n : ℤ}
    (hn0 : 0 ≤ n) (hnk : n < (k : ℤ)) : auxSeqA K k n = 0 := by
  rw [auxSeqA_def]
  refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
  have hzero : genBinom (n - i * (k : ℤ)) (i - 1) = 0 := by
    by_contra hne
    rcases (genBinom_shift_ne_zero_iff hk n i).mp hne with ⟨_, hi1, hik⟩ | ⟨hn_neg, _⟩
    · have hk_pos : (0 : ℤ) < (k : ℤ) + 1 := by omega
      nlinarith
    · omega
  rw [hzero, Int.cast_zero, mul_zero, zero_mul]

/-- Initial vanishing `A_n = 0` for all natural numbers `n < k` (`2 ≤ k`). -/
theorem auxSeqA_natCast_of_lt {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    (hn : n < k) : auxSeqA K k (n : ℤ) = 0 :=
  auxSeqA_of_lt_int hk (Int.natCast_nonneg n) (by exact_mod_cast hn)

/-- Evaluation `A_k = -1` for `2 ≤ k`. -/
theorem auxSeqA_self {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) :
    auxSeqA K k (k : ℤ) = -1 := by
  rw [auxSeqA_def]
  rw [finsum_eq_single _ (1 : ℤ)]
  · simp [sub_self]
  · intro i hi1
    have hzero : genBinom ((k : ℤ) - i * (k : ℤ)) (i - 1) = 0 := by
      by_contra hne
      rcases (genBinom_shift_ne_zero_iff hk (k : ℤ) i).mp hne with ⟨_, hge1, hle⟩ | ⟨hk_neg, _⟩
      · apply hi1
        nlinarith
      · omega
    rw [hzero, Int.cast_zero, mul_zero, zero_mul]

/-- Two-term recurrence `A_n = 2 A_{n-1} - A_{n-k-1}` for all `n : ℤ` (`2 ≤ k`). -/
theorem auxSeqA_eq_two_mul_sub {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k)
    (n : ℤ) :
    auxSeqA K k n = 2 * auxSeqA K k (n - 1) - auxSeqA K k (n - (k : ℤ) - 1) := by
  let g₁ : ℤ → K := fun i ↦
    (-1 : K) ^ i * (genBinom (n - i * (k : ℤ) - 1) (i - 1) : K) *
      (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1))
  let g₂ : ℤ → K := fun i ↦
    (-1 : K) ^ i * (genBinom (n - i * (k : ℤ) - 1) (i - 1 - 1) : K) *
      (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1))
  have h2_ne : (2 : K) ≠ 0 := two_ne_zero
  have hm1_ne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hterm1 : ∀ i : ℤ,
      (2 : K) * ((-1 : K) ^ i * (genBinom (n - 1 - i * (k : ℤ)) (i - 1) : K) *
        (2 : K) ^ (n - 1 + 1 - i * ((k : ℤ) + 1))) = g₁ i := by
    intro i
    dsimp only [g₁]
    have hb : n - 1 - i * (k : ℤ) = n - i * (k : ℤ) - 1 := by ring
    have hp : (2 : K) * (2 : K) ^ (n - 1 + 1 - i * ((k : ℤ) + 1)) =
        (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1)) :=
      calc
        (2 : K) * (2 : K) ^ (n - 1 + 1 - i * ((k : ℤ) + 1))
          = (2 : K) ^ (1 : ℤ) * (2 : K) ^ (n - 1 + 1 - i * ((k : ℤ) + 1)) := by rw [zpow_one]
        _ = (2 : K) ^ (1 + (n - 1 + 1 - i * ((k : ℤ) + 1))) := (zpow_add₀ h2_ne _ _).symm
        _ = (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1)) := congrArg ((2 : K) ^ ·) (by ring)
    rw [hb, mul_left_comm (2 : K), mul_assoc, hp, ← mul_assoc]
  have hterm2 : ∀ i : ℤ,
      (-1 : K) * ((-1 : K) ^ (i - 1) *
        (genBinom (n - (k : ℤ) - 1 - (i - 1) * (k : ℤ)) (i - 1 - 1) : K) *
          (2 : K) ^ (n - (k : ℤ) - 1 + 1 - (i - 1) * ((k : ℤ) + 1))) = g₂ i := by
    intro i
    dsimp only [g₂]
    have hs : (-1 : K) * (-1 : K) ^ (i - 1) = (-1 : K) ^ i :=
      calc
        (-1 : K) * (-1 : K) ^ (i - 1)
          = (-1 : K) ^ (1 : ℤ) * (-1 : K) ^ (i - 1) := by rw [zpow_one]
        _ = (-1 : K) ^ (1 + (i - 1)) := (zpow_add₀ hm1_ne _ _).symm
        _ = (-1 : K) ^ i := congrArg ((-1 : K) ^ ·) (by ring)
    have hb : n - (k : ℤ) - 1 - (i - 1) * (k : ℤ) = n - i * (k : ℤ) - 1 := by ring
    have he : n - (k : ℤ) - 1 + 1 - (i - 1) * ((k : ℤ) + 1) = n + 1 - i * ((k : ℤ) + 1) := by
      ring
    rw [hb, he, ← mul_assoc, ← mul_assoc, hs]
  have hg₁_fin : g₁.HasFiniteSupport := by
    refine (finite_support_auxSeqA_term K hk (n - 1)).subset fun i hi ↦ ?_
    rw [Function.mem_support] at hi ⊢
    intro h0
    apply hi
    rw [← hterm1 i, h0, mul_zero]
  have hg₂_fin : g₂.HasFiniteSupport := by
    have hshift : ((fun j : ℤ ↦
        (-1 : K) ^ j * (genBinom (n - (k : ℤ) - 1 - j * (k : ℤ)) (j - 1) : K) *
          (2 : K) ^ (n - (k : ℤ) - 1 + 1 - j * ((k : ℤ) + 1))) ∘
        (Equiv.subRight (1 : ℤ))).HasFiniteSupport :=
      (finite_support_auxSeqA_term K hk (n - (k : ℤ) - 1)).preimage
        (Equiv.subRight (1 : ℤ)).injective.injOn
    refine hshift.subset fun i hi ↦ ?_
    rw [Function.mem_support] at hi ⊢
    simp only [Function.comp_apply, Equiv.subRight_apply]
    intro h0
    apply hi
    rw [← hterm2 i, h0, mul_zero]
  have hsum1 : 2 * auxSeqA K k (n - 1) = ∑ᶠ i : ℤ, g₁ i := by
    rw [auxSeqA_def, ← smul_eq_mul, smul_finsum]
    exact finsum_congr fun i ↦ by simpa only [smul_eq_mul] using hterm1 i
  have hsum2 : -auxSeqA K k (n - (k : ℤ) - 1) = ∑ᶠ i : ℤ, g₂ i := by
    rw [auxSeqA_def, ← finsum_comp_equiv (Equiv.subRight (1 : ℤ)), neg_eq_neg_one_mul,
      ← smul_eq_mul, smul_finsum]
    exact finsum_congr fun i ↦ by simpa only [Equiv.subRight_apply, smul_eq_mul] using hterm2 i
  rw [sub_eq_add_neg, hsum1, hsum2, ← finsum_add_distrib hg₁_fin hg₂_fin, auxSeqA_def]
  refine finsum_congr fun i ↦ ?_
  dsimp only [g₁, g₂]
  rw [← add_mul, ← mul_add, ← Int.cast_add, genBinom_sub_one_add]

private lemma const_of_eq_sub_one {α : Type*} (D : ℤ → α) (hstep : ∀ m : ℤ, D m = D (m - 1)) :
    ∀ n : ℤ, D n = D 0 := by
  have hnat : ∀ a : ℕ, D (a : ℤ) = D 0 := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [hstep ((a + 1 : ℕ) : ℤ), show ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) by push_cast; ring, ih]
  have hneg : ∀ a : ℕ, D (-(a : ℤ)) = D 0 := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      have h := hstep (-(a : ℤ))
      rw [show -(a : ℤ) - 1 = -((a + 1 : ℕ) : ℤ) by push_cast; ring] at h
      exact h.symm.trans ih
  intro n
  by_cases hn : 0 ≤ n
  · rw [← Int.natAbs_of_nonneg hn]
    exact hnat n.natAbs
  · have hn_eq : n = -(((-n).natAbs : ℤ)) := by omega
    rw [hn_eq]
    exact hneg (-n).natAbs

/-- Inhomogeneous `k`-step recurrence `A_n = (∑ m ∈ Finset.Icc 1 k, A_{n - m}) - 1` for all
`n : ℤ` (`2 ≤ k`). -/
theorem auxSeqA_eq_sum_sub_one {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k)
    (n : ℤ) :
    auxSeqA K k n = (∑ m ∈ Finset.Icc 1 k, auxSeqA K k (n - (m : ℤ))) - 1 := by
  let D : ℤ → K := fun t ↦ (∑ m ∈ Finset.Icc 1 k, auxSeqA K k (t - (m : ℤ))) - auxSeqA K k t
  have hrange : ∀ t : ℤ,
      ∑ m ∈ Finset.Icc 1 k, auxSeqA K k (t - (m : ℤ)) =
        ∑ r ∈ Finset.range k, auxSeqA K k (t - 1 - (r : ℤ)) := by
    intro t
    refine Finset.sum_bij (fun m _ ↦ m - 1)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega))
      (fun _ hm₁ _ hm₂ _ ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩,
        by omega⟩)
      fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    exact congrArg (auxSeqA K k) (by omega)
  have hstep : ∀ t : ℤ, D t = D (t - 1) := by
    intro t
    have hdiff : D t - D (t - 1) =
        (∑ r ∈ Finset.range k,
          (auxSeqA K k (t - 1 - (r : ℤ)) - auxSeqA K k (t - 1 - ((r + 1 : ℕ) : ℤ)))) -
          auxSeqA K k t + auxSeqA K k (t - 1) := by
      dsimp only [D]
      rw [hrange t, hrange (t - 1)]
      have hcongr : ∑ r ∈ Finset.range k, auxSeqA K k (t - 1 - 1 - (r : ℤ)) =
          ∑ r ∈ Finset.range k, auxSeqA K k (t - 1 - ((r + 1 : ℕ) : ℤ)) :=
        Finset.sum_congr rfl fun r _ ↦ congrArg (auxSeqA K k) (by push_cast; ring)
      rw [hcongr, Finset.sum_sub_distrib]
      ring
    have htel := Finset.sum_range_sub' (fun r : ℕ ↦ auxSeqA K k (t - 1 - (r : ℤ))) k
    rw [Nat.cast_zero, sub_zero, show t - 1 - (k : ℤ) = t - (k : ℤ) - 1 by ring] at htel
    rw [htel, auxSeqA_eq_two_mul_sub hk t] at hdiff
    linear_combination hdiff
  have hconst : D n = D (k : ℤ) :=
    (const_of_eq_sub_one D hstep n).trans (const_of_eq_sub_one D hstep (k : ℤ)).symm
  have hDk : D (k : ℤ) = 1 := by
    dsimp only [D]
    have hzero_sum : ∑ m ∈ Finset.Icc 1 k, auxSeqA K k ((k : ℤ) - (m : ℤ)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        exact auxSeqA_of_lt_int hk (by omega) (by omega)
    rw [hzero_sum, auxSeqA_self hk]
    ring
  rw [hDk] at hconst
  dsimp only [D] at hconst
  linear_combination -hconst

/-- Combined specification of the auxiliary sequence `auxSeqA`: vanishing on `0, ..., k - 1`,
the `k`-step inhomogeneous recurrence, and the two-term recurrence (`2 ≤ k`). -/
theorem auxSeqA_spec {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    (∀ n : ℕ, n < k → auxSeqA K k (n : ℤ) = 0) ∧
    (∀ n : ℤ, auxSeqA K k n = (∑ m ∈ Finset.Icc 1 k, auxSeqA K k (n - (m : ℤ))) - 1) ∧
    (∀ n : ℤ, auxSeqA K k n = 2 * auxSeqA K k (n - 1) - auxSeqA K k (n - (k : ℤ) - 1)) :=
  ⟨fun _ hn ↦ auxSeqA_natCast_of_lt hk hn, auxSeqA_eq_sum_sub_one hk,
    auxSeqA_eq_two_mul_sub hk⟩

/-- The auxiliary sequence `auxSeqA K k` is not an element of the homogeneous generalized
Fibonacci space (`2 ≤ k`). -/
theorem not_isFibonacciSeq_auxSeqA {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsFibonacciSeq k (auxSeqA K k) := by
  intro hfib
  have h1 := hfib.apply (k : ℤ)
  have h2 := auxSeqA_eq_sum_sub_one (K := K) hk (k : ℤ)
  have h0 : (1 : K) = 0 := by linear_combination h2 - h1
  exact one_ne_zero h0

/-- For any field `K` and `2 ≤ k`, every value `auxSeqA K k n` is the cast of an integer. -/
theorem auxSeqA_eq_intCast {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    ∃ m : ℤ, auxSeqA K k n = (m : K) := by
  let f : ℤ → K := fun i ↦
    (-1 : K) ^ i * (genBinom (n - i * (k : ℤ)) (i - 1) : K) *
      (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1))
  have hm1_inv : (-1 : K)⁻¹ = -1 := by norm_num
  have hterm : ∀ i : ℤ, ∃ c : ℤ, f i = (c : K) := by
    intro i
    dsimp only [f]
    by_cases hgb : genBinom (n - i * (k : ℤ)) (i - 1) = 0
    · refine ⟨0, ?_⟩
      rw [hgb, Int.cast_zero, mul_zero, zero_mul]
    · have hexp_nonneg : 0 ≤ n + 1 - i * ((k : ℤ) + 1) := by
        rcases (genBinom_shift_ne_zero_iff hk n i).mp hgb with ⟨_, _, hle⟩ | ⟨_, _, hle⟩
        · linarith
        · linarith
      set e : ℕ := (n + 1 - i * ((k : ℤ) + 1)).natAbs
      have he : n + 1 - i * ((k : ℤ) + 1) = (e : ℤ) :=
        (Int.natAbs_of_nonneg hexp_nonneg).symm
      have hpow2 : (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1)) = (((2 : ℤ) ^ e : ℤ) : K) := by
        rw [he, zpow_natCast, Int.cast_pow, Int.cast_ofNat]
      have hpowm1 : (-1 : K) ^ i = (((-1 : ℤ) ^ i.natAbs : ℤ) : K) := by
        by_cases hi : 0 ≤ i
        · have hi_eq : i = (i.natAbs : ℤ) := (Int.natAbs_of_nonneg hi).symm
          conv_lhs => rw [hi_eq]
          rw [zpow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
        · have hi_eq : i = -((i.natAbs : ℤ)) := by omega
          conv_lhs => rw [hi_eq]
          rw [zpow_neg, zpow_natCast, ← inv_pow, hm1_inv, Int.cast_pow, Int.cast_neg,
            Int.cast_one]
      refine ⟨(-1 : ℤ) ^ i.natAbs * genBinom (n - i * (k : ℤ)) (i - 1) * (2 : ℤ) ^ e, ?_⟩
      rw [hpowm1, hpow2]
      push_cast
      rfl
  rw [auxSeqA_def, finsum_eq_sum _ (finite_support_auxSeqA_term K hk n)]
  choose c hc using hterm
  refine ⟨∑ i ∈ (finite_support_auxSeqA_term K hk n).toFinset, c i, ?_⟩
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hc i

end AuxSeqA

/-! ### Explicit and finite-range binomial formulas for the sum sequence $S$ -/

section SumBasisFormulas

/-- Explicit relation `S_n = 1 - (k - 1) * A_n` expressing the sum basis sequence `sumBasisSeq`
in terms of `auxSeqA` (`2 ≤ k`). -/
theorem sumBasisSeq_eq_one_sub_mul_auxSeqA {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) (n : ℤ) :
    sumBasisSeq K k n = 1 - ((k : K) - 1) * auxSeqA K k n := by
  let S' : ℤ → K := fun m ↦ 1 - ((k : K) - 1) * auxSeqA K k m
  have hfib : IsFibonacciSeq k S' := by
    rw [isFibonacciSeq_iff]
    intro m
    dsimp only [S']
    have hsum : ∑ i ∈ Finset.Icc 1 k, (1 - ((k : K) - 1) * auxSeqA K k (m - (i : ℤ))) =
        (∑ _i ∈ Finset.Icc 1 k, (1 : K)) -
          ((k : K) - 1) * ∑ i ∈ Finset.Icc 1 k, auxSeqA K k (m - (i : ℤ)) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    have hones : ∑ _i ∈ Finset.Icc 1 k, (1 : K) = (k : K) := by
      rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_one]
    have hA := auxSeqA_eq_sum_sub_one (K := K) hk m
    have hAsum : ∑ i ∈ Finset.Icc 1 k, auxSeqA K k (m - (i : ℤ)) = auxSeqA K k m + 1 := by
      linear_combination -hA
    rw [hsum, hones, hAsum]
    ring
  have heq := eq_of_isFibonacciSeq_of_eq_init isFibonacciSeq_sumBasisSeq hfib fun j hj ↦ by
    dsimp only [S']
    rw [sumBasisSeq_natCast_of_lt hj, auxSeqA_natCast_of_lt hk hj, mul_zero, sub_zero]
  exact congr_fun heq n

/-- Two-sided generalized binomial formula for the sum sequence $S$:
$S_n = 1 - (k - 1) \sum_{i \in \mathbb{Z}} (-1)^i \left\langle \binom{n - i k}{i - 1} \right\rangle
2^{n + 1 - i(k + 1)}$ for all `n : ℤ` (`2 ≤ k`). -/
theorem sumBasisSeq_eq_genBinom_finsum {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) (n : ℤ) :
    sumBasisSeq K k n =
      1 - ((k : K) - 1) *
        ∑ᶠ i : ℤ,
          (-1 : K) ^ i * (genBinom (n - i * (k : ℤ)) (i - 1) : K) *
            (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1)) := by
  rw [sumBasisSeq_eq_one_sub_mul_auxSeqA hk, auxSeqA_def]

/-- Finite-range classical binomial formula for $S_n$ at nonnegative natural indices `n : ℕ`
(`2 ≤ k`). -/
theorem sumBasisSeq_natCast_eq_choose_sum {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) (n : ℕ) :
    sumBasisSeq K k (n : ℤ) =
      1 - ((k : K) - 1) *
        ∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
          (-1 : K) ^ i * (((n - i * k).choose (i - 1) : ℕ) : K) *
            (2 : K) ^ (n + 1 - i * (k + 1)) := by
  rw [sumBasisSeq_eq_one_sub_mul_auxSeqA hk, auxSeqA_natCast_eq_choose_sum hk]

/-- Finite-range classical binomial formula for $S_n$ at nonnegative integer indices `0 ≤ n`
(`2 ≤ k`). -/
theorem sumBasisSeq_of_nonneg_eq_choose_sum {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) {n : ℤ} (hn : 0 ≤ n) :
    sumBasisSeq K k n =
      1 - ((k : K) - 1) *
        ∑ i ∈ Finset.Icc (1 : ℤ) ⌊((n : ℚ) + 1) / ((k : ℚ) + 1)⌋,
          (-1 : K) ^ i * (((n - i * (k : ℤ)).natAbs.choose (i - 1).natAbs : ℕ) : K) *
            (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1)) := by
  rw [sumBasisSeq_eq_one_sub_mul_auxSeqA hk, auxSeqA_of_nonneg_eq_choose_sum hk hn]

/-- Finite-range generalized binomial formula for $S_n$ at negative integer indices `n ≤ -1`
(`2 ≤ k`). -/
theorem sumBasisSeq_of_neg_eq_genBinom_sum {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) {n : ℤ} (hn : n ≤ -1) :
    sumBasisSeq K k n =
      1 - ((k : K) - 1) *
        ∑ i ∈ Finset.Icc ⌈((n : ℚ) + 1) / (k : ℚ)⌉ ⌊((n : ℚ) + 1) / ((k : ℚ) + 1)⌋,
          (-1 : K) ^ i * (genBinom (n - i * (k : ℤ)) (i - 1) : K) *
            (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1)) := by
  rw [sumBasisSeq_eq_one_sub_mul_auxSeqA hk, auxSeqA_of_neg_eq_genBinom_sum hk hn]

end SumBasisFormulas

/-! ### Explicit binomial formulas for all standard basis sequences $B^{(j)}$ -/

section BasisFormulas

/-- Difference representation `B^{(j)}_n = -A_n + A_{n - j - 1}` for every standard basis
sequence (`2 ≤ k`, `j < k`). -/
theorem basisSeq_eq_neg_auxSeqA_add_auxSeqA {K : Type*} [Field K] [CharZero K] {k j : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (n : ℤ) :
    basisSeq K k j n = -auxSeqA K k n + auxSeqA K k (n - (j : ℤ) - 1) := by
  have hk1_ne : (k : K) - 1 ≠ 0 := by
    have hsub : (k : K) - 1 = ((k - 1 : ℕ) : K) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hsub]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hdiff := sumBasisSeq_sub_shift_eq_mul_basisSeq (R := K) hk hj n
  rw [sumBasisSeq_eq_one_sub_mul_auxSeqA hk n,
    sumBasisSeq_eq_one_sub_mul_auxSeqA hk (n - (j : ℤ) - 1)] at hdiff
  apply mul_left_cancel₀ hk1_ne
  linear_combination -hdiff

/-- Explicit two-sided generalized binomial formula for the standard basis sequence $B^{(j)}$
(`2 ≤ k`, `j < k`) across all integer indices `n : ℤ`. -/
theorem basisSeq_eq_genBinom_finsum {K : Type*} [Field K] [CharZero K] {k j : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (n : ℤ) :
    basisSeq K k j n =
      -(∑ᶠ i : ℤ,
          (-1 : K) ^ i * (genBinom (n - i * (k : ℤ)) (i - 1) : K) *
            (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1))) +
        ∑ᶠ i : ℤ,
          (-1 : K) ^ i * (genBinom (n - (j : ℤ) - 1 - i * (k : ℤ)) (i - 1) : K) *
            (2 : K) ^ (n - (j : ℤ) - i * ((k : ℤ) + 1)) := by
  rw [basisSeq_eq_neg_auxSeqA_add_auxSeqA hk hj n, auxSeqA_def, auxSeqA_def]
  congr 1
  refine finsum_congr fun i ↦ ?_
  rw [show n - (j : ℤ) - 1 + 1 - i * ((k : ℤ) + 1) = n - (j : ℤ) - i * ((k : ℤ) + 1) by ring]

/-- Classical binomial sum specialization for the top basis sequence $B^{(k-1)}_n$ at natural
indices `k ≤ n` (`2 ≤ k`). -/
theorem basisSeq_last_natCast_eq_choose_sum {K : Type*} [Field K] [CharZero K] {k n : ℕ}
    (hk : 2 ≤ k) (hn : k ≤ n) :
    basisSeq K k (k - 1) (n : ℤ) =
      -(∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
          (-1 : K) ^ i * (((n - i * k).choose (i - 1) : ℕ) : K) *
            (2 : K) ^ (n + 1 - i * (k + 1))) +
        ∑ i ∈ Finset.Icc 1 ((n - k + 1) / (k + 1)),
          (-1 : K) ^ i * (((n - k - i * k).choose (i - 1) : ℕ) : K) *
            (2 : K) ^ (n - k + 1 - i * (k + 1)) := by
  have hshift : (n : ℤ) - ((k - 1 : ℕ) : ℤ) - 1 = ((n - k : ℕ) : ℤ) := by omega
  rw [basisSeq_eq_neg_auxSeqA_add_auxSeqA hk (by omega : k - 1 < k) (n : ℤ), hshift,
    auxSeqA_natCast_eq_choose_sum hk n, auxSeqA_natCast_eq_choose_sum hk (n - k)]

/-- Explicit two-sided generalized binomial expansion for an arbitrary order-`k` Fibonacci
sequence `F : ℤ → K` in terms of its initial values `F 0, ..., F (k - 1)` (`2 ≤ k`). -/
theorem fibonacciSeq_eq_sum_genBinom_finsum {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 2 ≤ k) {F : ℤ → K} (hF : IsFibonacciSeq k F) (n : ℤ) :
    F n =
      ∑ j ∈ Finset.range k,
        (-(∑ᶠ i : ℤ,
              (-1 : K) ^ i * (genBinom (n - i * (k : ℤ)) (i - 1) : K) *
                (2 : K) ^ (n + 1 - i * ((k : ℤ) + 1))) +
          ∑ᶠ i : ℤ,
            (-1 : K) ^ i * (genBinom (n - (j : ℤ) - 1 - i * (k : ℤ)) (i - 1) : K) *
              (2 : K) ^ (n - (j : ℤ) - i * ((k : ℤ) + 1))) * F (j : ℤ) := by
  rw [fibonacciSeq_eq_sum_basisSeq_mul hk hF n]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [basisSeq_eq_genBinom_finsum hk (Finset.mem_range.mp hj) n]

end BasisFormulas

/-! ### Concrete intended-domain spot-checks over `ℝ` and `ℂ` -/

section Benchmarks

private lemma auxSeqA_three_neg_four_field (K : Type*) [Field K] :
    auxSeqA K 3 (-4) = 2 := by
  rw [auxSeqA_of_neg_eq_genBinom_sum (K := K) (by decide : 2 ≤ 3) (by decide : (-4 : ℤ) ≤ -1)]
  have hIcc : Finset.Icc ⌈((-4 : ℤ) + 1 : ℚ) / ((3 : ℕ) : ℚ)⌉
      ⌊((-4 : ℤ) + 1 : ℚ) / (((3 : ℕ) : ℚ) + 1)⌋ = {-1} := by
    have hc : ⌈((-4 : ℤ) + 1 : ℚ) / ((3 : ℕ) : ℚ)⌉ = -1 := by norm_num
    have hf : ⌊((-4 : ℤ) + 1 : ℚ) / (((3 : ℕ) : ℚ) + 1)⌋ = -1 := by norm_num
    rw [hc, hf]
    decide
  have hgb_val : genBinom (-1) (-2) = -1 := by
    have hp := genBinom_sub_one_add 0 (-1)
    rw [show (0 : ℤ) - 1 = -1 by ring, show (-1 : ℤ) - 1 = -2 by ring, genBinom_self (-1),
      genBinom_zero_neg_one] at hp
    omega
  have harg1 : -4 - (-1 : ℤ) * ((3 : ℕ) : ℤ) = -1 := by norm_num
  have harg2 : (-1 : ℤ) - 1 = -2 := by norm_num
  rw [hIcc, Finset.sum_singleton, harg1, harg2, hgb_val]
  norm_num

private lemma basisSeq_three_one_neg_two_field (K : Type*) [Field K] [CharZero K] :
    basisSeq K 3 1 (-2) = 2 := by
  rw [basisSeq_eq_neg_auxSeqA_add_auxSeqA (by decide : 2 ≤ 3) (by decide : 1 < 3) (-2)]
  have hshift : (-2 : ℤ) - ((1 : ℕ) : ℤ) - 1 = -4 := by norm_num
  rw [hshift,
    auxSeqA_of_neg_eq_genBinom_sum (K := K) (by decide : 2 ≤ 3) (by decide : (-2 : ℤ) ≤ -1),
    auxSeqA_three_neg_four_field K]
  have hIcc1 : Finset.Icc ⌈((-2 : ℤ) + 1 : ℚ) / ((3 : ℕ) : ℚ)⌉
      ⌊((-2 : ℤ) + 1 : ℚ) / (((3 : ℕ) : ℚ) + 1)⌋ = ∅ := by
    have hc : ⌈((-2 : ℤ) + 1 : ℚ) / ((3 : ℕ) : ℚ)⌉ = 0 := by norm_num
    have hf : ⌊((-2 : ℤ) + 1 : ℚ) / (((3 : ℕ) : ℚ) + 1)⌋ = -1 := by norm_num
    rw [hc, hf]
    decide
  rw [hIcc1, Finset.sum_empty]
  norm_num

/-- Concrete verification over `ℝ` for `auxSeqA` at `k = 3`, `n = 3`: $A_3 = -1$. -/
theorem auxSeqA_real_three_three : auxSeqA ℝ 3 3 = -1 :=
  auxSeqA_self (K := ℝ) (by decide : 2 ≤ 3)

/-- Concrete negative-index verification over `ℂ` for `auxSeqA` at `k = 3`, `n = -4`:
$A_{-4} = (-1)^{-1}\left\langle\binom{-1}{-2}\right\rangle 2^1 = 2$. -/
theorem auxSeqA_complex_three_neg_four : auxSeqA ℂ 3 (-4) = 2 :=
  auxSeqA_three_neg_four_field ℂ

/-- Concrete positive-index verification over `ℂ` for `auxSeqA` at `k = 3`, `n = 4`:
$A_4 = -2$. -/
theorem auxSeqA_complex_three_four : auxSeqA ℂ 3 4 = -2 := by
  have h := auxSeqA_natCast_eq_choose_sum (K := ℂ) (by decide : 2 ≤ 3) 4
  have hIcc : Finset.Icc 1 ((4 + 1) / (3 + 1)) = {1} := by decide
  rw [hIcc, Finset.sum_singleton] at h
  norm_num at h
  simpa using h

/-- Concrete negative-index verification over `ℝ`: for tribonacci sequences (`k = 3`), the basis
element $B^{(1)}$ satisfies $B^{(1)}_{-2} = 2$ via the finite-range generalized binomial
formula. -/
theorem basisSeq_real_three_one_neg_two : basisSeq ℝ 3 1 (-2) = 2 :=
  basisSeq_three_one_neg_two_field ℝ

/-- Concrete negative-index verification over `ℂ`: for tribonacci sequences (`k = 3`), the basis
element $B^{(1)}$ satisfies $B^{(1)}_{-2} = 2$ via the finite-range generalized binomial
formula. -/
theorem basisSeq_complex_three_one_neg_two : basisSeq ℂ 3 1 (-2) = 2 :=
  basisSeq_three_one_neg_two_field ℂ

/-- Concrete positive-index verification over `ℝ`: for tribonacci sequences (`k = 3`), the sum
sequence $S$ satisfies $S_5 = 9$ via the classical binomial sum formula. -/
theorem sumBasisSeq_real_three_five : sumBasisSeq ℝ 3 5 = 9 := by
  have h := sumBasisSeq_natCast_eq_choose_sum (K := ℝ) (by decide : 2 ≤ 3) 5
  have hIcc : Finset.Icc 1 ((5 + 1) / (3 + 1)) = {1} := by decide
  rw [hIcc, Finset.sum_singleton] at h
  norm_num at h
  simpa using h

/-- Concrete positive-index verification over `ℂ`: for tribonacci sequences (`k = 3`), the basis
element $B^{(1)}$ satisfies $B^{(1)}_5 = 3$ via the binomial difference formula. -/
theorem basisSeq_complex_three_one_five : basisSeq ℂ 3 1 5 = 3 := by
  have h := basisSeq_eq_neg_auxSeqA_add_auxSeqA (K := ℂ)
    (by decide : 2 ≤ 3) (by decide : 1 < 3) ((5 : ℕ) : ℤ)
  have hshift : ((5 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) - 1 = ((3 : ℕ) : ℤ) := by norm_num
  rw [hshift, auxSeqA_natCast_eq_choose_sum (K := ℂ) (by decide : 2 ≤ 3) 5,
    auxSeqA_self (K := ℂ) (by decide : 2 ≤ 3)] at h
  have hIcc : Finset.Icc 1 ((5 + 1) / (3 + 1)) = {1} := by decide
  rw [hIcc, Finset.sum_singleton] at h
  norm_num at h
  simpa using h

/-- Joint intended-domain benchmark over `ℝ` combining the Section 1 order-`5` pentanacci
sequence `examplePentanacci` with the Section 3 Theorem 7 two-sided generalized binomial
expansion across all integer indices `n : ℤ`. -/
theorem examplePentanacciReal_eq_sum_genBinom_finsum (n : ℤ) :
    (examplePentanacci n : ℝ) =
      ∑ j ∈ Finset.range 5,
        (-(∑ᶠ i : ℤ,
              (-1 : ℝ) ^ i * (genBinom (n - i * 5) (i - 1) : ℝ) *
                (2 : ℝ) ^ (n + 1 - i * 6)) +
          ∑ᶠ i : ℤ,
            (-1 : ℝ) ^ i * (genBinom (n - (j : ℤ) - 1 - i * 5) (i - 1) : ℝ) *
              (2 : ℝ) ^ (n - (j : ℤ) - i * 6)) * (examplePentanacci (j : ℤ) : ℝ) :=
  fibonacciSeq_eq_sum_genBinom_finsum (K := ℝ) (k := 5) (by decide)
    (isFibonacciSeq_examplePentanacci.map (Int.castRingHom ℝ)) n

end Benchmarks

end Papers.arxiv_2304_02871
