module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Muhammet Boran, John Byun, Zhangze Li, Steven J. Miller, Stephanie Reyes, "Sums of Powers of
Primes in Arithmetic Progression", arXiv:2309.16007 (v1), https://arxiv.org/abs/2309.16007v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.AbelSummation

/-!
# Prime Power Sums in Arithmetic Progressions: Definitions and Analytic Preliminaries

This module introduces the arithmetic counting and power-sum functions for primes in arithmetic
progressions, establishes Abel's summation formula for continuously differentiable weight functions
on arbitrary real intervals, and proves the Gerard–Washington integral bound together with the
associated asymptotic limit calculations.

## Main declarations

- `Papers.arxiv_2309_16007.primesAP`: the finset of primes `p ≤ x` satisfying `p ≡ n [MOD m]`.
- `Papers.arxiv_2309_16007.primePowerSum`: the sum `∑ p ≤ x, p ^ k` over primes `p`.
- `Papers.arxiv_2309_16007.primeCountingAP`: the prime-counting function in an arithmetic
  progression, counting primes `p ≤ x` with `p ≡ n [MOD m]`.
- `Papers.arxiv_2309_16007.primePowerSumAP`: the sum `∑ p ≤ x, p ^ k` over primes
  `p ≡ n [MOD m]`.
- `Papers.arxiv_2309_16007.primeAPRelError`: the relative error of approximating
  `primeCountingAP x m n` by `primePowerSumAP k (x ^ (1 / (k + 1))) m n`.
- `Papers.arxiv_2309_16007.partialSum`: the partial sum `∑ n ∈ [1, ⌊t⌋₊], a n` of an arithmetic
  sequence.
- `Papers.arxiv_2309_16007.abel_summation_of_differentiableAt` and
  `Papers.arxiv_2309_16007.abel_summation_formula`: Abel's summation formula.
- `Papers.arxiv_2309_16007.integral_rpow_mul_exp_neg_isBigO`: the Gerard–Washington integral
  estimate `∫ t in 2..x, t ^ k * exp (-f t) = O(x ^ (k + 1) * exp (-f x))`.
- `Papers.arxiv_2309_16007.tendsto_rpow_mul_exp_neg_half_mul_sqrt_log`,
  `Papers.arxiv_2309_16007.hasDerivAt_half_mul_sqrt_log`, and
  `Papers.arxiv_2309_16007.tendsto_mul_deriv_half_mul_sqrt_log`: limit verifications for
  `f(x) = (1 / 2) * α * √(log x)`.

## Source correspondence

Formalizes the core definitions (Sections 1.1–1.2 and Appendix 3.1), Abel's summation formula
(Theorem 2.1), and the Gerard–Washington integral bound and limit verifications (Appendix 3.3) of
`arXiv:2309.16007v1`.
-/

public section

namespace Papers.arxiv_2309_16007

open Filter MeasureTheory
open scoped Topology

/-! ### Core arithmetic progression definitions -/

/-- The finite set of prime numbers `p ≤ x` satisfying `p ≡ n [MOD m]`. -/
noncomputable def primesAP (x : ℝ) (m n : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m])

/-- The sum of `k`-th powers of primes `p ≤ x`. -/
noncomputable def primePowerSum (k : ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) ^ k

/-- The prime-counting function in an arithmetic progression, counting primes `p ≤ x` with
`p ≡ n [MOD m]`. -/
noncomputable def primeCountingAP (x : ℝ) (m n : ℕ) : ℕ :=
  (primesAP x m n).card

/-- The sum of `k`-th powers of primes `p ≤ x` satisfying `p ≡ n [MOD m]`. -/
noncomputable def primePowerSumAP (k : ℝ) (x : ℝ) (m n : ℕ) : ℝ :=
  ∑ p ∈ primesAP x m n, (p : ℝ) ^ k

/-- The relative error of approximating `primeCountingAP x m n` by
`primePowerSumAP k (x ^ (1 / (k + 1))) m n`. -/
noncomputable def primeAPRelError (x k : ℝ) (m n : ℕ) : ℝ :=
  ((primeCountingAP x m n : ℝ) - primePowerSumAP k (x ^ (1 / (k + 1))) m n) /
    (primeCountingAP x m n : ℝ)

theorem primesAP_def (x : ℝ) (m n : ℕ) :
    primesAP x m n = (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]) := by
  rfl

theorem primePowerSum_def (k x : ℝ) :
    primePowerSum k x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) ^ k := by
  rfl

theorem primeCountingAP_def (x : ℝ) (m n : ℕ) :
    primeCountingAP x m n = (primesAP x m n).card := by
  rfl

theorem primePowerSumAP_def (k x : ℝ) (m n : ℕ) :
    primePowerSumAP k x m n = ∑ p ∈ primesAP x m n, (p : ℝ) ^ k := by
  rfl

theorem primeAPRelError_def (x k : ℝ) (m n : ℕ) :
    primeAPRelError x k m n =
      ((primeCountingAP x m n : ℝ) - primePowerSumAP k (x ^ (1 / (k + 1))) m n) /
        (primeCountingAP x m n : ℝ) := by
  rfl

theorem mem_primesAP_iff_le_floor {p : ℕ} {x : ℝ} {m n : ℕ} :
    p ∈ primesAP x m n ↔ p.Prime ∧ p ≤ ⌊x⌋₊ ∧ p ≡ n [MOD m] := by
  simp only [primesAP, Finset.mem_filter, Nat.mem_primesLE]
  tauto

@[simp, grind =]
theorem mem_primesAP_iff {p : ℕ} {x : ℝ} {m n : ℕ} :
    p ∈ primesAP x m n ↔ p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ n [MOD m] := by
  rw [mem_primesAP_iff_le_floor]
  constructor
  · rintro ⟨hp, hle, hmod⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp hle, hmod⟩
  · rintro ⟨hp, hle, hmod⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mpr hle, hmod⟩

/-- For `x < 2`, no prime satisfies `p ≤ x`, so `primesAP x m n` is empty. -/
theorem primesAP_eq_empty_of_lt_two {x : ℝ} (hx : x < 2) (m n : ℕ) :
    primesAP x m n = ∅ := by
  ext p
  simp only [mem_primesAP_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hp, hle, -⟩
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  linarith

/-- Monotonicity of `primesAP` in the upper bound `x`. -/
theorem primesAP_mono {x y : ℝ} (hxy : x ≤ y) (m n : ℕ) :
    primesAP x m n ⊆ primesAP y m n := by
  intro p hp
  rw [mem_primesAP_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans hxy, hp.2.2⟩

@[simp]
theorem primesAP_one_left (x : ℝ) (n : ℕ) :
    primesAP x 1 n = Nat.primesLE ⌊x⌋₊ := by
  ext p
  simp [primesAP, Nat.modEq_one]

@[simp]
theorem primePowerSumAP_zero (x : ℝ) (m n : ℕ) :
    primePowerSumAP 0 x m n = (primeCountingAP x m n : ℝ) := by
  simp [primePowerSumAP, primeCountingAP]

/-- For `x < 2`, `primeCountingAP x m n = 0`. -/
theorem primeCountingAP_of_lt_two {x : ℝ} (hx : x < 2) (m n : ℕ) :
    primeCountingAP x m n = 0 := by
  rw [primeCountingAP, primesAP_eq_empty_of_lt_two hx, Finset.card_empty]

/-- For `x < 2`, `primePowerSumAP k x m n = 0`. -/
theorem primePowerSumAP_of_lt_two (k : ℝ) {x : ℝ} (hx : x < 2) (m n : ℕ) :
    primePowerSumAP k x m n = 0 := by
  rw [primePowerSumAP, primesAP_eq_empty_of_lt_two hx, Finset.sum_empty]

/-- For `x < 2`, `primePowerSum k x = 0`. -/
theorem primePowerSum_of_lt_two (k : ℝ) {x : ℝ} (hx : x < 2) :
    primePowerSum k x = 0 := by
  have hfloor : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).mpr hx
  have hempty : Nat.primesLE ⌊x⌋₊ = ∅ := by
    interval_cases ⌊x⌋₊
    · exact Nat.primesLE_zero
    · exact Nat.primesLE_one
  rw [primePowerSum, hempty, Finset.sum_empty]

/-- Monotonicity of `primeCountingAP` in the upper bound `x`. -/
theorem primeCountingAP_mono {x y : ℝ} (hxy : x ≤ y) (m n : ℕ) :
    primeCountingAP x m n ≤ primeCountingAP y m n :=
  Finset.card_le_card (primesAP_mono hxy m n)

/-- Nonnegativity of `primePowerSumAP k x m n`. -/
theorem primePowerSumAP_nonneg (k x : ℝ) (m n : ℕ) :
    0 ≤ primePowerSumAP k x m n := by
  rw [primePowerSumAP]
  exact Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) k

/-- Monotonicity of `primePowerSumAP k` in the upper bound `x`. -/
theorem primePowerSumAP_mono (k : ℝ) {x y : ℝ} (hxy : x ≤ y) (m n : ℕ) :
    primePowerSumAP k x m n ≤ primePowerSumAP k y m n := by
  rw [primePowerSumAP, primePowerSumAP]
  exact Finset.sum_le_sum_of_subset_of_nonneg (primesAP_mono hxy m n)
    fun p _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) k

@[simp]
theorem primeCountingAP_one_left (x : ℝ) (n : ℕ) :
    primeCountingAP x 1 n = Nat.primeCounting ⌊x⌋₊ := by
  rw [primeCountingAP, primesAP_one_left, Nat.primesLE_card_eq_primeCounting]

@[simp]
theorem primePowerSumAP_one_left (k x : ℝ) (n : ℕ) :
    primePowerSumAP k x 1 n = primePowerSum k x := by
  rw [primePowerSumAP, primesAP_one_left, primePowerSum]

/-! ### Concrete benchmark evaluations -/

private lemma primesAP_ten_four_one : primesAP 10 4 1 = {5} := by
  rw [primesAP, show ⌊(10 : ℝ)⌋₊ = 10 by norm_num]
  decide

private lemma primesAP_ten_four_three : primesAP 10 4 3 = {3, 7} := by
  rw [primesAP, show ⌊(10 : ℝ)⌋₊ = 10 by norm_num]
  decide

/-- There is 1 prime `p ≤ 10` congruent to `1` modulo `4` (namely `p = 5`). -/
theorem primeCountingAP_ten_four_one : primeCountingAP 10 4 1 = 1 := by
  rw [primeCountingAP, primesAP_ten_four_one]
  rfl

/-- There are 2 primes `p ≤ 10` congruent to `3` modulo `4` (namely `p = 3, 7`). -/
theorem primeCountingAP_ten_four_three : primeCountingAP 10 4 3 = 2 := by
  rw [primeCountingAP, primesAP_ten_four_three]
  rfl

/-- The sum of primes `p ≤ 10` congruent to `1` modulo `4` equals `5`. -/
theorem primePowerSumAP_one_ten_four_one : primePowerSumAP 1 10 4 1 = 5 := by
  rw [primePowerSumAP, primesAP_ten_four_one]
  norm_num

/-- The sum of primes `p ≤ 10` congruent to `3` modulo `4` equals `3 + 7 = 10`. -/
theorem primePowerSumAP_one_ten_four_three : primePowerSumAP 1 10 4 3 = 10 := by
  rw [primePowerSumAP, primesAP_ten_four_three]
  norm_num

/-! ### Abel's summation formula -/

/-- The partial sum `∑ n ∈ [1, ⌊t⌋₊], a n` of an arithmetic sequence `a : ℕ → ℝ`. -/
noncomputable def partialSum (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n

theorem partialSum_def (a : ℕ → ℝ) (t : ℝ) :
    partialSum a t = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n := by
  rfl

/-- For `t < 1`, the partial sum `partialSum a t` over `[1, ⌊t⌋₊]` vanishes. -/
theorem partialSum_of_lt_one (a : ℕ → ℝ) {t : ℝ} (ht : t < 1) :
    partialSum a t = 0 := by
  rw [partialSum, Nat.floor_eq_zero.mpr ht]
  simp

private lemma partialSum_eq_sum_Icc_zero (a : ℕ → ℝ) (t : ℝ) :
    partialSum a t = ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, (if n = 0 then 0 else a n) := by
  rw [partialSum]
  have h0 : (0 : ℕ) ∈ Finset.Icc 0 ⌊t⌋₊ := Finset.left_mem_Icc.mpr (Nat.zero_le _)
  rw [← Finset.add_sum_erase _ _ h0, show (if (0 : ℕ) = 0 then (0 : ℝ) else a 0) = 0 by simp,
    zero_add]
  have herase : (Finset.Icc 0 ⌊t⌋₊).erase 0 = Finset.Icc 1 ⌊t⌋₊ := by
    ext n
    simp only [Finset.mem_erase, Finset.mem_Icc, Nat.zero_le, true_and]
    omega
  rw [herase]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by
    have := (Finset.mem_Icc.mp hn).1
    omega
  simp [hn0]

private lemma filter_Icc_one_eq_Ioc_of_nonneg {x y : ℝ} (hx : 0 ≤ x) :
    (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)) = Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_, hny⟩, hxn⟩
    exact ⟨(Nat.floor_lt hx).mpr hxn, hny⟩
  · rintro ⟨hxn, hny⟩
    exact ⟨⟨by omega, hny⟩, (Nat.floor_lt hx).mp hxn⟩

/-- Abel's summation formula on `[x, y]` for `0 ≤ x ≤ y`, given pointwise differentiability of `f`
and integrability of `deriv f` on `[x, y]`. -/
theorem abel_summation_of_differentiableAt (a : ℕ → ℝ) {f : ℝ → ℝ} {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y)
    (hf_diff : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc x y)) :
    ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)), a n * f n =
      partialSum a y * f y - partialSum a x * f x -
        ∫ t in x..y, partialSum a t * deriv f t := by
  let a₀ : ℕ → ℝ := fun n ↦ if n = 0 then 0 else a n
  have habel := sum_mul_eq_sub_sub_integral_mul a₀ hx hxy hf_diff hf_int
  rw [filter_Icc_one_eq_Ioc_of_nonneg hx]
  have hsum : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, a n * f n =
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n * a₀ n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    simp [a₀, hn0, mul_comm]
  rw [hsum, habel, intervalIntegral.integral_of_le hxy]
  simp_rw [partialSum_eq_sum_Icc_zero a, a₀]
  have hint :
      ∫ t in Set.Ioc x y, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k = 0 then 0 else a k) =
        ∫ t in Set.Ioc x y, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k = 0 then 0 else a k)) * deriv f t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ mul_comm _ _
  rw [hint]
  ring

private lemma abel_summation_of_differentiableAt_all (a : ℕ → ℝ) {f : ℝ → ℝ} {x y : ℝ}
    (hxy : x ≤ y)
    (hf_diff : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc x y)) :
    ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)), a n * f n =
      partialSum a y * f y - partialSum a x * f x -
        ∫ t in x..y, partialSum a t * deriv f t := by
  by_cases hx : 0 ≤ x
  · exact abel_summation_of_differentiableAt a hx hxy hf_diff hf_int
  · push Not at hx
    by_cases hy : y ≤ 0
    · have hy1 : y < 1 := by linarith
      have hx1 : x < 1 := by linarith
      have hfloor : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
      have hint0 : ∫ t in x..y, partialSum a t * deriv f t = 0 := by
        rw [intervalIntegral.integral_of_le hxy]
        have hzero : ∀ t ∈ Set.Ioc x y, partialSum a t * deriv f t = 0 := by
          intro t ht
          rw [partialSum_of_lt_one a (lt_of_le_of_lt ht.2 hy1), zero_mul]
        rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]
      rw [hfloor, partialSum_of_lt_one a hy1, partialSum_of_lt_one a hx1, hint0]
      simp
    · push Not at hy
      have hsub : Set.Icc (0 : ℝ) y ⊆ Set.Icc x y := Set.Icc_subset_Icc_left hx.le
      have h0y := abel_summation_of_differentiableAt a le_rfl hy.le
        (fun t ht ↦ hf_diff t (hsub ht)) (hf_int.mono_set hsub)
      have hfilt :
          (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)) =
            (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦ (0 : ℝ) < (n : ℝ)) := by
        refine Finset.filter_congr fun n hn ↦ ?_
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        constructor <;> intro _ <;> linarith
      have hint_x0 : IntervalIntegrable (fun t ↦ partialSum a t * deriv f t) volume x 0 := by
        refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ ?_
        rw [Set.uIoc_of_le hx.le] at ht
        show (0 : ℝ) = partialSum a t * deriv f t
        rw [partialSum_of_lt_one a (by linarith [ht.2]), zero_mul]
      have hint_x0_val : ∫ t in x..0, partialSum a t * deriv f t = 0 := by
        rw [intervalIntegral.integral_of_le hx.le]
        have hzero : ∀ t ∈ Set.Ioc x 0, partialSum a t * deriv f t = 0 := by
          intro t ht
          rw [partialSum_of_lt_one a (by linarith [ht.2]), zero_mul]
        rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]
      have hint_0y : IntervalIntegrable (fun t ↦ partialSum a t * deriv f t) volume 0 y := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy.le]
        have hint' := integrableOn_mul_sum_Icc a (m := 1) (a := (0 : ℝ)) (b := y) le_rfl
          (hf_int.mono_set hsub)
        exact hint'.congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Icc
      rw [hfilt, h0y, partialSum_of_lt_one a (by linarith : x < 1),
        partialSum_of_lt_one a (by norm_num : (0 : ℝ) < 1),
        ← intervalIntegral.integral_add_adjacent_intervals hint_x0 hint_0y, hint_x0_val, zero_add]
      ring

/-- Abel's summation formula: for any arithmetic sequence `a : ℕ → ℝ`, real numbers `x < y`, and
a function `f` continuously differentiable on `[x, y]`,
`∑_{x < n ≤ y} a(n) f(n) = A(y) f(y) - A(x) f(x) - ∫_x^y A(t) f'(t) dt`,
where `A(t) = ∑_{1 ≤ n ≤ t} a(n)`. -/
theorem abel_summation_formula (a : ℕ → ℝ) {f : ℝ → ℝ} {x y : ℝ}
    (hxy : x < y) (hf : ContDiffOn ℝ 1 f (Set.Icc x y)) :
    ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)), a n * f n =
      partialSum a y * f y - partialSum a x * f x -
        ∫ t in x..y, partialSum a t * deriv f t := by
  let d₁ := derivWithin f (Set.Icc x y) x
  let d₂ := derivWithin f (Set.Icc x y) y
  let g : ℝ → ℝ := fun t ↦
    if t < x then f x + d₁ * (t - x)
    else if t ≤ y then f t
    else f y + d₂ * (t - y)
  have hg_eq : ∀ t ∈ Set.Icc x y, g t = f t := by
    intro t ht
    simp only [g, not_lt.mpr ht.1, ↓reduceIte, ht.2]
  have hf_diffOn : DifferentiableOn ℝ f (Set.Icc x y) := hf.differentiableOn one_ne_zero
  have hg_hasDeriv : ∀ t ∈ Set.Icc x y, HasDerivAt g (derivWithin f (Set.Icc x y) t) t := by
    intro t ht
    by_cases htx : t = x
    · subst htx
      change HasDerivAt g d₁ t
      have hleft : HasDerivWithinAt g d₁ (Set.Iic t) t := by
        have hlin : HasDerivAt (fun s ↦ f t + d₁ * (s - t)) d₁ t := by
          simpa using ((hasDerivAt_id t).sub_const t).const_mul d₁ |>.const_add (f t)
        refine hlin.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [g, hxy.le])
        by_cases hlt : s < t
        · simp [g, hlt]
        · have hse : s = t := le_antisymm hs (not_lt.mp hlt)
          subst hse
          simp [g, hxy.le]
      have hright : HasDerivWithinAt g d₁ (Set.Ici t) t := by
        have hmem : Set.Icc t y ∈ 𝓝[Set.Ici t] t := Icc_mem_nhdsGE hxy
        have hf_d : HasDerivWithinAt f d₁ (Set.Icc t y) t :=
          (hf_diffOn t ⟨le_rfl, hxy.le⟩).hasDerivWithinAt
        have hg_d : HasDerivWithinAt g d₁ (Set.Icc t y) t :=
          hf_d.congr (fun s hs ↦ hg_eq s hs) (hg_eq t ⟨le_rfl, hxy.le⟩)
        exact hg_d.mono_of_mem_nhdsWithin hmem
      have hunion : HasDerivWithinAt g d₁ Set.univ t := by
        rw [← Set.Iic_union_Ici]
        exact hleft.union hright
      exact hasDerivWithinAt_univ.mp hunion
    · by_cases hty : t = y
      · subst hty
        change HasDerivAt g d₂ t
        have hleft : HasDerivWithinAt g d₂ (Set.Iic t) t := by
          have hmem : Set.Icc x t ∈ 𝓝[Set.Iic t] t := Icc_mem_nhdsLE hxy
          have hf_d : HasDerivWithinAt f d₂ (Set.Icc x t) t :=
            (hf_diffOn t ⟨hxy.le, le_rfl⟩).hasDerivWithinAt
          have hg_d : HasDerivWithinAt g d₂ (Set.Icc x t) t :=
            hf_d.congr (fun s hs ↦ hg_eq s hs) (hg_eq t ⟨hxy.le, le_rfl⟩)
          exact hg_d.mono_of_mem_nhdsWithin hmem
        have hright : HasDerivWithinAt g d₂ (Set.Ici t) t := by
          have hlin : HasDerivAt (fun s ↦ f t + d₂ * (s - t)) d₂ t := by
            simpa using ((hasDerivAt_id t).sub_const t).const_mul d₂ |>.const_add (f t)
          refine hlin.hasDerivWithinAt.congr (fun s hs ↦ ?_)
            (by simp [g, not_lt.mpr hxy.le])
          by_cases hle : s ≤ t
          · have hse : s = t := le_antisymm hle hs
            subst hse
            simp [g, not_lt.mpr hxy.le]
          · have hgt : x < s := lt_of_lt_of_le hxy hs
            simp [g, not_lt.mpr hgt.le, hle]
        have hunion : HasDerivWithinAt g d₂ Set.univ t := by
          rw [← Set.Iic_union_Ici]
          exact hleft.union hright
        exact hasDerivWithinAt_univ.mp hunion
      · have htoo : t ∈ Set.Ioo x y :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm htx), lt_of_le_of_ne ht.2 hty⟩
        have hnhds : Set.Icc x y ∈ 𝓝 t := Icc_mem_nhds htoo.1 htoo.2
        have hf_d : HasDerivAt f (derivWithin f (Set.Icc x y) t) t :=
          (hf_diffOn t ht).hasDerivWithinAt.hasDerivAt hnhds
        refine hf_d.congr_of_eventuallyEq ?_
        filter_upwards [hnhds] with s hs using hg_eq s hs
  have hg_diff : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ g t :=
    fun t ht ↦ (hg_hasDeriv t ht).differentiableAt
  have hg_deriv_eq : Set.EqOn (deriv g) (derivWithin f (Set.Icc x y)) (Set.Icc x y) :=
    fun t ht ↦ (hg_hasDeriv t ht).deriv
  have hcont_deriv : ContinuousOn (deriv g) (Set.Icc x y) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hxy) le_rfl).congr hg_deriv_eq
  have hg_int : IntegrableOn (deriv g) (Set.Icc x y) := hcont_deriv.integrableOn_Icc
  have hmain := abel_summation_of_differentiableAt_all a hxy.le hg_diff hg_int
  have hsum_eq :
      ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)), a n * g n =
        ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)), a n * f n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff' (by omega)).mp hn.1.2
    rw [hg_eq n ⟨hn.2.le, hny⟩]
  have hint_eq :
      ∫ t in x..y, partialSum a t * deriv g t = ∫ t in x..y, partialSum a t * deriv f t := by
    rw [intervalIntegral.integral_of_le hxy.le, intervalIntegral.integral_of_le hxy.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hnhds : Set.Icc x y ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    rw [hg_deriv_eq ⟨ht.1.le, ht.2.le⟩, derivWithin_of_mem_nhds hnhds]
  rw [hsum_eq, hg_eq y ⟨hxy.le, le_rfl⟩, hg_eq x ⟨le_rfl, hxy.le⟩, hint_eq] at hmain
  exact hmain

/-! ### Gerard–Washington integral bound and limit computations -/

/-- Gerard–Washington integral bound: if `k > -1` and `f` is differentiable on `[2, ∞)` with
`t ^ (k + 1) * exp (-f t) → ∞` and `t * f'(t) → 0` as `t → ∞`, then
`∫ t in 2..x, t ^ k * exp (-f t) = O(x ^ (k + 1) * exp (-f x))` as `x → ∞`. -/
theorem integral_rpow_mul_exp_neg_isBigO {k : ℝ} (hk : -1 < k) {f : ℝ → ℝ}
    (hf_diff : ∀ t ≥ 2, DifferentiableAt ℝ f t)
    (hlim1 : Filter.Tendsto (fun t : ℝ ↦ t ^ (k + 1) * Real.exp (-f t))
      Filter.atTop Filter.atTop)
    (hlim2 : Filter.Tendsto (fun t : ℝ ↦ t * deriv f t) Filter.atTop (nhds 0)) :
    (fun x : ℝ ↦ ∫ t in (2 : ℝ)..x, t ^ k * Real.exp (-f t)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-f x)) := by
  have hk1 : 0 < k + 1 := by linarith
  let φ : ℝ → ℝ := fun t ↦ t ^ k * Real.exp (-f t)
  have hφ_contOn : ContinuousOn φ (Set.Ici (2 : ℝ)) := by
    intro t ht
    have h1 : ContinuousAt (fun s : ℝ ↦ s ^ k) t :=
      Real.continuousAt_rpow_const t k (Or.inl (by linarith [Set.mem_Ici.mp ht]))
    have h2 : ContinuousAt (fun s : ℝ ↦ Real.exp (-f s)) t :=
      Real.continuous_exp.continuousAt.comp (hf_diff t ht).continuousAt.neg
    exact (h1.mul h2).continuousWithinAt
  have hφ_nonneg : ∀ t ≥ (2 : ℝ), 0 ≤ φ t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (by linarith) k) (Real.exp_nonneg _)
  have hφ_int : ∀ a b : ℝ, 2 ≤ a → 2 ≤ b → IntervalIntegrable φ volume a b := by
    intro a b ha hb
    refine (hφ_contOn.mono fun t ht ↦ ?_).intervalIntegrable
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Set.mem_Ici.mpr (by linarith)
  have hev_deriv : ∀ᶠ t : ℝ in atTop, t * deriv f t < (k + 1) / 2 :=
    hlim2.eventually (Iio_mem_nhds (by linarith))
  have hev_T : ∀ᶠ t : ℝ in atTop, (3 : ℝ) ≤ t ∧ t * deriv f t < (k + 1) / 2 :=
    (eventually_ge_atTop (3 : ℝ)).and hev_deriv
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev_T
  have hT3 : 3 ≤ T := (hT T le_rfl).1
  have hT2 : 2 ≤ T := by linarith
  let h : ℝ → ℝ := fun t ↦
    t ^ (k + 1) * Real.exp (-f t) - ((k + 1) / 2) * ∫ s in T..t, φ s
  have hh_deriv : ∀ t ≥ T,
      HasDerivAt h (((k + 1) / 2 - t * deriv f t) * t ^ k * Real.exp (-f t)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have ht2 : 2 ≤ t := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) ((k + 1) * t ^ k) t := by
      simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := k + 1) (Or.inl ht0.ne')
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-f s)) (Real.exp (-f t) * (-deriv f t)) t :=
      (hf_diff t ht2).hasDerivAt.neg.exp
    have hd_prod :
        HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) * Real.exp (-f s))
          ((k + 1) * t ^ k * Real.exp (-f t) +
            t ^ (k + 1) * (Real.exp (-f t) * (-deriv f t))) t :=
      hd1.mul hd2
    have ht_gt2 : (2 : ℝ) < t := by linarith
    have hφ_meas : StronglyMeasurableAtFilter φ (𝓝 t) volume :=
      (hφ_contOn.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_gt2
    have hφ_contAt : ContinuousAt φ t :=
      (hφ_contOn.mono Set.Ioi_subset_Ici_self).continuousAt (Ioi_mem_nhds ht_gt2)
    have hd_int : HasDerivAt (fun s : ℝ ↦ ∫ u in T..s, φ u) (φ t) t :=
      intervalIntegral.integral_hasDerivAt_right (hφ_int T t hT2 ht2) hφ_meas hφ_contAt
    have hd_sub := hd_prod.sub (hd_int.const_mul ((k + 1) / 2))
    convert hd_sub using 1
    have hrpow : t ^ (k + 1) = t ^ k * t := Real.rpow_add_one ht0.ne' k
    simp only [φ, hrpow]
    ring
  have hh_mono : MonotoneOn h (Set.Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T)
    · exact fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hh_deriv t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have htT : T < t := ht
      rw [(hh_deriv t htT.le).deriv]
      have htd : t * deriv f t < (k + 1) / 2 := (hT t htT.le).2
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) k))
        (Real.exp_nonneg _)
  let C₀ : ℝ := ∫ s in (2 : ℝ)..T, φ s
  have hev_big : ∀ᶠ x : ℝ in atTop, max C₀ 1 ≤ x ^ (k + 1) * Real.exp (-f x) :=
    hlim1.eventually (eventually_ge_atTop (max C₀ 1))
  refine Asymptotics.IsBigO.of_bound (1 + 2 / (k + 1)) ?_
  filter_upwards [eventually_ge_atTop T, hev_big] with x hxT hxb
  have hx2 : 2 ≤ x := by linarith
  have hhT_nonneg : 0 ≤ h T := by
    simp only [h, intervalIntegral.integral_same, mul_zero, sub_zero]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_nonneg _)
  have hhx_nonneg : 0 ≤ h x := hhT_nonneg.trans (hh_mono le_rfl hxT hxT)
  have hint_Tx : ∫ s in T..x, φ s ≤ (2 / (k + 1)) * (x ^ (k + 1) * Real.exp (-f x)) := by
    have h1 : ((k + 1) / 2) * ∫ s in T..x, φ s ≤ x ^ (k + 1) * Real.exp (-f x) := by
      dsimp only [h] at hhx_nonneg
      linarith
    calc
      ∫ s in T..x, φ s = (2 / (k + 1)) * (((k + 1) / 2) * ∫ s in T..x, φ s) := by
        field_simp
      _ ≤ (2 / (k + 1)) * (x ^ (k + 1) * Real.exp (-f x)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsplit : ∫ t in (2 : ℝ)..x, φ t = C₀ + ∫ s in T..x, φ s :=
    (intervalIntegral.integral_add_adjacent_intervals (hφ_int 2 T le_rfl hT2)
      (hφ_int T x hT2 hx2)).symm
  have hint_nonneg : 0 ≤ ∫ t in (2 : ℝ)..x, φ t :=
    intervalIntegral.integral_nonneg hx2 fun t ht ↦ hφ_nonneg t ht.1
  have hrhs_nonneg : 0 ≤ x ^ (k + 1) * Real.exp (-f x) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_nonneg _)
  have hC₀_le : C₀ ≤ x ^ (k + 1) * Real.exp (-f x) := (le_max_left C₀ 1).trans hxb
  rw [Real.norm_of_nonneg hint_nonneg, Real.norm_of_nonneg hrhs_nonneg, hsplit]
  calc
    C₀ + ∫ s in T..x, φ s
      ≤ x ^ (k + 1) * Real.exp (-f x) + (2 / (k + 1)) * (x ^ (k + 1) * Real.exp (-f x)) :=
        add_le_add hC₀_le hint_Tx
    _ = (1 + 2 / (k + 1)) * (x ^ (k + 1) * Real.exp (-f x)) := by ring

private lemma tendsto_sqrt_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log x)) atTop atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max b 0 ^ 2)] with x hx
    calc
      b ≤ max b 0 := le_max_left b 0
      _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
      _ ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hx

/-- For `k > -1` and `α > 0`, `x ^ (k + 1) * exp (-(1 / 2) * α * √(log x)) → ∞` as `x → ∞`. -/
theorem tendsto_rpow_mul_exp_neg_half_mul_sqrt_log {k α : ℝ} (hk : -1 < k) (hα : 0 < α) :
    Filter.Tendsto
      (fun x : ℝ ↦ x ^ (k + 1) * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x)))
      Filter.atTop Filter.atTop := by
  have hc : 0 < (4 * k + 4) / α ^ 2 := div_pos (by linarith) (sq_pos_of_pos hα)
  have hy_tendsto : Tendsto (fun x : ℝ ↦ (α / 2) * Real.sqrt (Real.log x)) atTop atTop :=
    tendsto_sqrt_log_atTop.const_mul_atTop (half_pos hα)
  have hquad : Tendsto (fun y : ℝ ↦ ((4 * k + 4) / α ^ 2 * y - 1) * y) atTop atTop :=
    ((tendsto_id.const_mul_atTop hc).atTop_add tendsto_const_nhds).atTop_mul_atTop₀ tendsto_id
  refine (Real.tendsto_exp_atTop.comp (hquad.comp hy_tendsto)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hsq : Real.sqrt (Real.log x) ^ 2 = Real.log x := Real.sq_sqrt (Real.log_pos hx).le
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]
  congr 1
  have hα0 : α ≠ 0 := hα.ne'
  field_simp [hα0]
  linear_combination 4 * (k + 1) * hsq

/-- The derivative of `t ↦ (1 / 2) * α * √(log t)` at `x > 1` is `α / (4 * x * √(log x))`. -/
theorem hasDerivAt_half_mul_sqrt_log (α : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2) * α * Real.sqrt (Real.log t))
      (α / (4 * x * Real.sqrt (Real.log x))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hsqrt : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlog
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (Real.log t))
      (x⁻¹ / (2 * Real.sqrt (Real.log x))) x :=
    (Real.hasDerivAt_log hx0).sqrt hlog.ne'
  have h2 := h1.const_mul ((1 / 2) * α)
  convert h2 using 1
  field_simp [hx0, hsqrt.ne']
  ring

/-- For any `α : ℝ`, `x * deriv (fun t ↦ (1 / 2) * α * √(log t)) x → 0` as `x → ∞`. -/
theorem tendsto_mul_deriv_half_mul_sqrt_log (α : ℝ) :
    Filter.Tendsto
      (fun x : ℝ ↦ x * deriv (fun t ↦ (1 / 2) * α * Real.sqrt (Real.log t)) x)
      Filter.atTop (nhds 0) := by
  have h4sqrt : Tendsto (fun x : ℝ ↦ 4 * Real.sqrt (Real.log x)) atTop atTop :=
    tendsto_sqrt_log_atTop.const_mul_atTop (by norm_num)
  refine ((tendsto_const_nhds (x := α)).div_atTop h4sqrt).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hsqrt0 : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.mpr (Real.log_pos hx)).ne'
  rw [(hasDerivAt_half_mul_sqrt_log α hx).deriv]
  field_simp [hx0, hsqrt0]

end Papers.arxiv_2309_16007
