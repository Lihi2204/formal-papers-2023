module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, "Logarithmic integrals with
   applications to BBP and Euler-type sums", arXiv:2302.06640 (v1),
   https://arxiv.org/abs/2302.06640. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CatalanConstant
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2302_06640.ExplicitLogIntegrals

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Conditional Euler--BBP-Type Alternating Harmonic Series

This module formalizes under standard Lean axioms the conditionally convergent Euler--BBP-type
alternating harmonic series from Section 3 (Theorems 3.1--3.4) and Section 4 (Examples 25--27) of
Necdet Batir, *Logarithmic integrals with applications to BBP and Euler-type sums*
(`arXiv:2302.06640v1`).

Because the alternating harmonic terms $(-1)^{n+1} H_n / (q n + c)$ have magnitude asymptotic to
$(\log n) / (q n)$, they are conditionally convergent rather than absolutely summable
(`not_summable_batir_thm_three_four`). All ordered series evaluations are therefore stated via
`Filter.Tendsto` of partial sums over `Finset.Icc 1 N` as `N → ∞`.

## Main declarations

* `tendsto_eulerBBP_two_mul`, `tendsto_eulerBBP_three_mul`, `tendsto_eulerBBP_four_mul`,
  `tendsto_eulerBBP_parametric`, `not_summable_batir_thm_three_four`.
* `tendsto_eulerBBP_example_twenty_five_three`, `tendsto_eulerBBP_example_twenty_five_five`,
  `tendsto_eulerBBP_example_twenty_five_seven`.
* `tendsto_eulerBBP_example_twenty_six_one`, `tendsto_eulerBBP_example_twenty_six_three`.
* `tendsto_eulerBBP_example_twenty_seven_one`,
  `exists_gt_tendsto_eulerBBP_example_twenty_seven_one_printed`,
  `not_tendsto_eulerBBP_example_twenty_seven_one_printed`,
  `tendsto_eulerBBP_example_twenty_seven_three`,
  `not_tendsto_eulerBBP_example_twenty_seven_three_printed`.

## Source correspondence

* `\label{Theorem3.1}`: `tendsto_eulerBBP_two_mul`.
* `\label{Theorem3.2}`: `tendsto_eulerBBP_three_mul`.
* `\label{Theorem3.3}`: `tendsto_eulerBBP_four_mul`.
* `\label{Theorem3.4}`: `tendsto_eulerBBP_parametric`, `not_summable_batir_thm_three_four`.
* `\label{Example25}`: `tendsto_eulerBBP_example_twenty_five_three`,
  `tendsto_eulerBBP_example_twenty_five_five`, `tendsto_eulerBBP_example_twenty_five_seven`.
* `\label{Example26}`: `tendsto_eulerBBP_example_twenty_six_one`,
  `tendsto_eulerBBP_example_twenty_six_three`.
* `\label{Example27}`: `tendsto_eulerBBP_example_twenty_seven_one`,
  `exists_gt_tendsto_eulerBBP_example_twenty_seven_one_printed`,
  `not_tendsto_eulerBBP_example_twenty_seven_one_printed`,
  `tendsto_eulerBBP_example_twenty_seven_three`,
  `not_tendsto_eulerBBP_example_twenty_seven_three_printed`.

## Formalization Notes

In Example 27 (`\label{Example27}`, `arXiv:2302.06640v1`), specializing Theorem 3.3 to `m = 1` and
`m = 3` contains two typographical slips in the source display formulas:
* For `m = 1`, Theorem 3.3 (`p = 0`) produces the denominator pair `4n + 1` and `4n + 3`
  (`tendsto_eulerBBP_example_twenty_seven_one`), whereas the printed formula writes `4n + 1` and
  `4n + 2`; the printed series converges to a strictly larger real limit and therefore does not
  equal the stated right-hand side (`exists_gt_tendsto_eulerBBP_example_twenty_seven_one_printed`,
  `not_tendsto_eulerBBP_example_twenty_seven_one_printed`).
* For `m = 3`, Theorem 3.3 gives prefactor `3 / 16` on `ψ'(7/8) - ψ'(3/8)` and logarithmic
  argument `21 + 12 * √3` (`tendsto_eulerBBP_example_twenty_seven_three`), whereas the printed
  formula writes `1 / 8` and `21 + 12 * √6`, which evaluates to a strictly larger value
  (`not_tendsto_eulerBBP_example_twenty_seven_three_printed`).
-/

public section

namespace Papers.arxiv_2302_06640

open Filter Finset MeasureTheory Real Set
open scoped Nat Topology

/-! ### Conditional partial-sum integration engine -/

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), Finset.sum_range_succ, ih]

private lemma harmonic_cast_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    exact add_nonneg ih (by positivity)

private lemma one_le_harmonic_cast {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ (harmonic n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by rfl, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast]
    linarith [ih (by omega), show (0 : ℝ) ≤ (((k + 1 + 1 : ℕ) : ℝ))⁻¹ by positivity]

private lemma harmonic_cast_le_two_mul_sqrt (n : ℕ) : (harmonic n : ℝ) ≤ 2 * √(n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsq_diff : (√((n : ℝ) + 1) - √(n : ℝ)) * (√((n : ℝ) + 1) + √(n : ℝ)) = 1 := by
      rw [mul_comm, ← sq_sub_sq, sq_sqrt hpos.le, sq_sqrt (Nat.cast_nonneg n)]; ring
    have hle1 : √(n : ℝ) ≤ √((n : ℝ) + 1) := sqrt_le_sqrt (by linarith)
    have hsqrt_le : √((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      nlinarith [sq_sqrt hpos.le, sq_nonneg (√((n : ℝ) + 1) - 1), Nat.cast_nonneg (α := ℝ) n]
    have hmul : 1 ≤ (2 * √((n : ℝ) + 1) - 2 * √(n : ℝ)) * ((n : ℝ) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left (show √((n : ℝ) + 1) + √(n : ℝ) ≤ 2 * √((n : ℝ) + 1)
          by linarith) (sub_nonneg.mpr hle1),
        mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ 2 * (√((n : ℝ) + 1) - √(n : ℝ)) by linarith)]
    linarith [(inv_le_iff_one_le_mul₀ hpos).mpr hmul]

private lemma alternating_sum_nonneg_and_le {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_anti : ∀ k, a (k + 1) ≤ a k) (N : ℕ) :
    0 ≤ (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k) ∧
      (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k) ≤ a 0 := by
  have hpair : ∀ m : ℕ, 0 ≤ (∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k) ∧
      (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * a k) ≤ a 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have heven : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]
      have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      have h2m : (∑ k ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ k * a k) =
          (∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k) + (a (2 * m) - a (2 * m + 1)) := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ, hodd,
          pow_mul, neg_one_sq, one_pow]; ring
      have h2m1 : (∑ k ∈ Finset.range (2 * (m + 1) + 1), (-1 : ℝ) ^ k * a k) =
          (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * a k) -
            (a (2 * m + 1) - a (2 * m + 2)) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, sum_range_succ,
          show 2 * m + 2 = (2 * m + 1) + 1 by omega, sum_range_succ,
          show (2 * m + 1) + 1 = 2 * m + 2 by omega, heven, hodd]; ring
      exact ⟨by linarith [ih.1, ha_anti (2 * m)], by linarith [ih.2, ha_anti (2 * m + 1)]⟩
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · have hstep : (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * a k) =
        (∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k) + a (2 * m) := by
      rw [sum_range_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    exact ⟨(hpair m).1, by linarith [(hpair m).2, ha_nn (2 * m)]⟩
  · have hstep : (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * a k) =
        (∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k) + a (2 * m) := by
      rw [sum_range_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    exact ⟨by linarith [(hpair m).1, ha_nn (2 * m)], (hpair m).2⟩

private lemma alternating_sum_sub_le {a : ℕ → ℝ} (ha_nn : ∀ k, 0 ≤ a k)
    (ha_anti : ∀ k, a (k + 1) ≤ a k) {N : ℕ} (hN : 2 ≤ N) :
    a 0 - a 1 ≤ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  have hsplit : (∑ k ∈ Finset.range (M + 2), (-1 : ℝ) ^ k * a k) =
      (a 0 - a 1) + ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * a (j + 2) := by
    induction M with
    | zero => simp [sum_range_succ]; ring
    | succ M ih =>
      rw [show M + 1 + 2 = (M + 2) + 1 by omega, sum_range_succ, ih, sum_range_succ,
        pow_add (-1 : ℝ) M 2, neg_one_sq, mul_one]; ring
  have htail := (alternating_sum_nonneg_and_le (a := fun j ↦ a (j + 2))
    (fun j ↦ ha_nn (j + 2)) (fun j ↦ ha_anti (j + 2)) M).1
  linarith

private lemma one_add_mul_sum_harmonic_pow (z : ℝ) (N : ℕ) :
    (1 + z) * (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) * z ^ n) =
      (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * z ^ n / (n : ℝ)) +
        (-1 : ℝ) ^ (N + 1) * (harmonic N : ℝ) * z ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), mul_add, ih,
      harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      pow_succ (-1 : ℝ) (N + 1), mul_neg_one, pow_succ z (N + 1)]
    ring

private lemma odd_alternating_geom_sum {m : ℕ} (hodd : Odd m) (y : ℝ) :
    (1 + y) * (∑ p ∈ Finset.range m, (-1 : ℝ) ^ p * y ^ p) = 1 + y ^ m := by
  have hgeom := geom_sum_mul_neg (-y) m
  rw [hodd.neg_pow y, sub_neg_eq_add, sub_neg_eq_add] at hgeom
  simp_rw [show ∀ p : ℕ, (-y) ^ p = (-1 : ℝ) ^ p * y ^ p from fun p ↦ by
    rw [neg_eq_neg_one_mul, mul_pow]] at hgeom
  linarith

private lemma mercator_partial_bounds {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (N : ℕ) :
    0 ≤ (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * z ^ n / (n : ℝ)) ∧
      (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * z ^ n / (n : ℝ)) ≤ z := by
  let a : ℕ → ℝ := fun k ↦ z ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
  have hrew : (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * z ^ n / (n : ℝ)) =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k := by
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add (-1 : ℝ) k 2, neg_one_sq, mul_one]; dsimp [a]; ring
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ div_nonneg (pow_nonneg hz0 _) (by positivity)
  have ha_anti : ∀ k, a (k + 1) ≤ a k := fun k ↦
    div_le_div₀ (pow_nonneg hz0 _) (pow_le_pow_of_le_one hz0 hz1 (by omega)) (by positivity)
      (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))
  simpa [hrew, a] using alternating_sum_nonneg_and_le ha_nn ha_anti N

private lemma tendsto_mercator_partial {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * z ^ n / (n : ℝ))
      atTop (𝓝 (log (z + 1))) := by
  have habs : |-z| < 1 := by rw [abs_neg, abs_of_nonneg hz0]; exact hz1
  have hsum := (Real.hasSum_pow_div_log_of_abs_lt_one habs).neg
  rw [neg_neg, sub_neg_eq_add, add_comm 1 z] at hsum
  refine hsum.tendsto_sum_nat.congr fun N ↦ ?_
  rw [sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp : (-z) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * z ^ (k + 1) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hs : -((-1 : ℝ) ^ (k + 1)) = (-1 : ℝ) ^ (k + 1 + 1) := by
    rw [pow_succ _ (k + 1), mul_neg_one]
  rw [hp, Nat.cast_add, Nat.cast_one]
  linear_combination (z ^ (k + 1) / ((k : ℝ) + 1)) * hs

private lemma intervalIntegrable_and_integral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b ∧
      (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hj_int := hf j (Finset.mem_insert_self j t)
    simp_rw [Finset.sum_insert hjt]
    exact ⟨hj_int.add ht_int, by rw [intervalIntegral.integral_add hj_int ht_int, ht_eq]⟩

private lemma tendsto_eulerBBP_general {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) *
        ∑ p ∈ Finset.range m, (-1 : ℝ) ^ p *
          (1 / (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 1) +
            1 / (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + 1)))
      atTop
      (𝓝 (∫ x in (0 : ℝ)..1,
        (x ^ (q - 2) + 1) * log (x ^ ((m : ℝ) * q) + 1) / (x ^ q + 1))) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let r : ℝ := (m : ℝ) * q
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr_gt_one : 1 < r := by dsimp [r]; nlinarith
  let F_lhs : ℕ → ℝ → ℝ := fun N x ↦
    ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) *
      ∑ p ∈ Finset.range m, (-1 : ℝ) ^ p *
        (x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 2) +
          x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ)))
  have hS_eq_int : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) *
        ∑ p ∈ Finset.range m, (-1 : ℝ) ^ p *
          (1 / (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 1) +
            1 / (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + 1))) =
        ∫ x, F_lhs N x ∂μ := fun N ↦ by
    have hint_pair : ∀ (n p : ℕ), 1 ≤ n →
        IntervalIntegrable
          (fun x : ℝ ↦ (-1 : ℝ) ^ p *
            (x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 2) +
              x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ)))) volume 0 1 ∧
        (∫ x in (0 : ℝ)..1, (-1 : ℝ) ^ p *
          (x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 2) +
            x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ)))) =
          (-1 : ℝ) ^ p *
            (1 / (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 1) +
              1 / (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + 1)) := fun n p hn ↦ by
      set α₁ : ℝ := q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 2
      set α₂ : ℝ := q * (m : ℝ) * (n : ℝ) + q * (p : ℝ)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hmn : 1 < q * (m : ℝ) * (n : ℝ) := by nlinarith
      have hqp : 0 ≤ q * (p : ℝ) := by positivity
      have hα₁ : 0 < α₁ := by dsimp [α₁]; linarith
      have hα₂ : 0 < α₂ := by dsimp [α₂]; linarith
      have hi1 : IntervalIntegrable (fun x : ℝ ↦ x ^ α₁) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hi2 : IntervalIntegrable (fun x : ℝ ↦ x ^ α₂) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      refine ⟨(hi1.add hi2).const_mul _, ?_⟩
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
        integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
      simp only [one_rpow, zero_rpow (by linarith : α₁ + 1 ≠ 0),
        zero_rpow (by linarith : α₂ + 1 ≠ 0), sub_zero]
      dsimp [α₁, α₂]; ring
    have houter : ∀ n ∈ Finset.Icc 1 N,
        IntervalIntegrable
          (fun x : ℝ ↦ (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) *
            ∑ p ∈ Finset.range m, (-1 : ℝ) ^ p *
              (x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 2) +
                x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ)))) volume 0 1 ∧
        (∫ x in (0 : ℝ)..1, (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) *
          ∑ p ∈ Finset.range m, (-1 : ℝ) ^ p *
            (x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 2) +
              x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ)))) =
          (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) *
            ∑ p ∈ Finset.range m, (-1 : ℝ) ^ p *
              (1 / (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 1) +
                1 / (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + 1)) := fun n hn ↦ by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      obtain ⟨hpi, hpe⟩ := intervalIntegrable_and_integral_finset_sum (Finset.range m) _
        fun p _ ↦ (hint_pair n p hn1).1
      refine ⟨hpi.const_mul _, ?_⟩
      rw [intervalIntegral.integral_const_mul, hpe]
      exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ (hint_pair n p hn1).2)
    have htot := (intervalIntegrable_and_integral_finset_sum (Finset.Icc 1 N) _
      fun n hn ↦ (houter n hn).1).2
    rw [← Finset.sum_congr rfl fun n hn ↦ (houter n hn).2, ← htot,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  let g : ℕ → ℝ → ℝ := fun N x ↦
    (x ^ (q - 2) + 1) / (x ^ q + 1) *
      ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * (x ^ r) ^ n / (n : ℝ)
  let rem : ℕ → ℝ → ℝ := fun N x ↦
    (x ^ (q - 2) + 1) / (x ^ q + 1) *
      ((-1 : ℝ) ^ (N + 1) * (harmonic N : ℝ) * (x ^ r) ^ (N + 1))
  have hdecomp : ∀ N : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, F_lhs N x = g N x + rem N x := fun N x hx ↦ by
    have hx0 : 0 < x := hx.1
    have hxq_pos : 0 < x ^ q + 1 := by linarith [rpow_pos_of_pos hx0 q]
    have inner_eq : ∀ n : ℕ,
        (∑ p ∈ Finset.range m, (-1 : ℝ) ^ p *
          (x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 2) +
            x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ)))) =
          (x ^ (q - 2) + 1) / (x ^ q + 1) * (1 + x ^ r) * (x ^ r) ^ n := fun n ↦ by
      have hp_eq : ∀ p : ℕ,
          x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 2) +
            x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ)) =
            (x ^ (q - 2) + 1) * (x ^ r) ^ n * (x ^ q) ^ p := fun p ↦ by
        have h1 : x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ) + q - 2) =
            x ^ (q - 2) * (x ^ r) ^ n * (x ^ q) ^ p := by
          rw [← rpow_natCast (x ^ r) n, ← rpow_mul hx0.le, ← rpow_natCast (x ^ q) p,
            ← rpow_mul hx0.le, ← rpow_add hx0, ← rpow_add hx0]
          dsimp [r]; congr 1; ring
        have h2 : x ^ (q * (m : ℝ) * (n : ℝ) + q * (p : ℝ)) = (x ^ r) ^ n * (x ^ q) ^ p := by
          rw [← rpow_natCast (x ^ r) n, ← rpow_mul hx0.le, ← rpow_natCast (x ^ q) p,
            ← rpow_mul hx0.le, ← rpow_add hx0]
          dsimp [r]; congr 1; ring
        rw [h1, h2]; ring
      simp_rw [hp_eq]
      have hpull : (∑ p ∈ Finset.range m,
          (-1 : ℝ) ^ p * ((x ^ (q - 2) + 1) * (x ^ r) ^ n * (x ^ q) ^ p)) =
          (x ^ (q - 2) + 1) * (x ^ r) ^ n *
            ∑ p ∈ Finset.range m, (-1 : ℝ) ^ p * (x ^ q) ^ p := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hgeom := odd_alternating_geom_sum hodd (x ^ q)
      have hpow_qm : (x ^ q) ^ m = x ^ r := by
        rw [← rpow_natCast (x ^ q) m, ← rpow_mul hx0.le]; dsimp [r]; congr 1; ring
      rw [hpow_qm, add_comm 1 (x ^ q)] at hgeom
      have hsum_eq : (∑ p ∈ Finset.range m, (-1 : ℝ) ^ p * (x ^ q) ^ p) =
          (1 + x ^ r) / (x ^ q + 1) := (eq_div_iff hxq_pos.ne').mpr (by linarith [hgeom])
      rw [hpull, hsum_eq]; ring
    dsimp [F_lhs, g, rem]
    simp_rw [inner_eq]
    have hfactor : (∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) *
          ((x ^ (q - 2) + 1) / (x ^ q + 1) * (1 + x ^ r) * (x ^ r) ^ n)) =
        (x ^ (q - 2) + 1) / (x ^ q + 1) *
          ((1 + x ^ r) *
            ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) * (x ^ r) ^ n) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor, one_add_mul_sum_harmonic_pow, mul_add]
  have hmaj_int : Integrable (fun x : ℝ ↦ x ^ (q - 2) + 1) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).add intervalIntegrable_const)
  have hg_meas : ∀ N : ℕ, AEStronglyMeasurable (g N) μ := fun _ ↦
    Measurable.aestronglyMeasurable (by fun_prop)
  have hg_bound : ∀ N : ℕ, ∀ᵐ x ∂μ, ‖g N x‖ ≤ x ^ (q - 2) + 1 := fun N ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hq2 : 0 < x ^ (q - 2) + 1 := by linarith [rpow_pos_of_pos hx0 (q - 2)]
    have hxq : 1 < x ^ q + 1 := by linarith [rpow_pos_of_pos hx0 q]
    have hxr0 : 0 ≤ x ^ r := rpow_nonneg hx0.le r
    have hxr1 : x ^ r ≤ 1 := rpow_le_one hx0.le hx.2.le (by linarith)
    obtain ⟨hm0, hm1⟩ := mercator_partial_bounds hxr0 hxr1 N
    have hw0 : 0 ≤ (x ^ (q - 2) + 1) / (x ^ q + 1) := div_nonneg hq2.le (by linarith)
    have hw_le : (x ^ (q - 2) + 1) / (x ^ q + 1) ≤ x ^ (q - 2) + 1 :=
      div_le_self hq2.le hxq.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 hm0)]
    nlinarith [mul_le_mul hw_le hm1 hm0 hq2.le]
  have hg_lim : ∀ᵐ x ∂μ,
      Tendsto (fun N : ℕ ↦ g N x) atTop
        (𝓝 ((x ^ (q - 2) + 1) * log (x ^ ((m : ℝ) * q) + 1) / (x ^ q + 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have ht := (tendsto_mercator_partial (rpow_nonneg hx.1.le r)
      (rpow_lt_one hx.1.le hx.2 (by linarith))).const_mul ((x ^ (q - 2) + 1) / (x ^ q + 1))
    rwa [div_mul_eq_mul_div] at ht
  have hg_tendsto : Tendsto (fun N : ℕ ↦ ∫ x, g N x ∂μ) atTop
      (𝓝 (∫ x in (0 : ℝ)..1,
        (x ^ (q - 2) + 1) * log (x ^ ((m : ℝ) * q) + 1) / (x ^ q + 1))) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ x ^ (q - 2) + 1)
      hg_meas hmaj_int hg_bound hg_lim
  have hrem_int : ∀ N : ℕ, Integrable (rem N) μ := fun N ↦ by
    refine (hmaj_int.mul_const (harmonic N : ℝ)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hq2 : 0 < x ^ (q - 2) + 1 := by linarith [rpow_pos_of_pos hx0 (q - 2)]
    have hxq : 1 < x ^ q + 1 := by linarith [rpow_pos_of_pos hx0 q]
    have hxr_nn : 0 ≤ (x ^ r) ^ (N + 1) := pow_nonneg (rpow_nonneg hx0.le r) _
    have hxr1 : (x ^ r) ^ (N + 1) ≤ 1 :=
      pow_le_one₀ (rpow_nonneg hx0.le r) (rpow_le_one hx0.le hx.2.le (by linarith))
    have hw_nn : 0 ≤ (x ^ (q - 2) + 1) / (x ^ q + 1) := div_nonneg hq2.le (by linarith)
    have hw_le : (x ^ (q - 2) + 1) / (x ^ q + 1) ≤ x ^ (q - 2) + 1 := div_le_self hq2.le hxq.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_nonneg hw_nn, abs_of_nonneg (harmonic_cast_nonneg N), abs_of_nonneg hxr_nn]
    nlinarith [mul_le_mul hw_le (mul_le_mul_of_nonneg_left hxr1 (harmonic_cast_nonneg N))
      (mul_nonneg (harmonic_cast_nonneg N) hxr_nn) hq2.le]
  have hrem_tendsto : Tendsto (fun N : ℕ ↦ ∫ x, rem N x ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (a := fun N : ℕ ↦ 4 / √((N : ℝ) + 1)) ?_
    · set β₁ : ℝ := r * ((N : ℝ) + 1) + q - 2
      set β₂ : ℝ := r * ((N : ℝ) + 1)
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hrN : 1 < r * ((N : ℝ) + 1) := by nlinarith
      have hβ₁ : 0 < β₁ := by dsimp [β₁]; linarith
      have hβ₂ : 0 < β₂ := by dsimp [β₂]; linarith
      have hi1 : IntervalIntegrable (fun x : ℝ ↦ x ^ β₁) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hi2 : IntervalIntegrable (fun x : ℝ ↦ x ^ β₂) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hint_maj : Integrable (fun x : ℝ ↦ (harmonic N : ℝ) * (x ^ β₁ + x ^ β₂)) μ :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          ((hi1.add hi2).const_mul _)
      have hpw : ∀ᵐ x ∂μ, ‖rem N x‖ ≤ (harmonic N : ℝ) * (x ^ β₁ + x ^ β₂) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hx0 : 0 < x := hx.1
        have hq2 : 0 < x ^ (q - 2) + 1 := by linarith [rpow_pos_of_pos hx0 (q - 2)]
        have hxq : 1 < x ^ q + 1 := by linarith [rpow_pos_of_pos hx0 q]
        have hxr_nn : 0 ≤ (x ^ r) ^ (N + 1) := pow_nonneg (rpow_nonneg hx0.le r) _
        have hw_nn : 0 ≤ (x ^ (q - 2) + 1) / (x ^ q + 1) := div_nonneg hq2.le (by linarith)
        have hw_le : (x ^ (q - 2) + 1) / (x ^ q + 1) ≤ x ^ (q - 2) + 1 :=
          div_le_self hq2.le hxq.le
        have hpow_eq : (x ^ (q - 2) + 1) * (x ^ r) ^ (N + 1) = x ^ β₁ + x ^ β₂ := by
          rw [← rpow_natCast (x ^ r) (N + 1), ← rpow_mul hx0.le, add_mul, one_mul,
            ← rpow_add hx0]
          dsimp [β₁, β₂]; push_cast; ring_nf
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
          abs_of_nonneg hw_nn, abs_of_nonneg (harmonic_cast_nonneg N), abs_of_nonneg hxr_nn]
        calc (x ^ (q - 2) + 1) / (x ^ q + 1) * ((harmonic N : ℝ) * (x ^ r) ^ (N + 1))
            ≤ (x ^ (q - 2) + 1) * ((harmonic N : ℝ) * (x ^ r) ^ (N + 1)) :=
              mul_le_mul_of_nonneg_right hw_le (mul_nonneg (harmonic_cast_nonneg N) hxr_nn)
          _ = (harmonic N : ℝ) * ((x ^ (q - 2) + 1) * (x ^ r) ^ (N + 1)) := by ring
          _ = (harmonic N : ℝ) * (x ^ β₁ + x ^ β₂) := by rw [hpow_eq]
      have heval : ∫ x, (harmonic N : ℝ) * (x ^ β₁ + x ^ β₂) ∂μ =
          (harmonic N : ℝ) * (1 / (β₁ + 1) + 1 / (β₂ + 1)) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
          integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
        simp only [one_rpow, zero_rpow (by linarith : β₁ + 1 ≠ 0),
          zero_rpow (by linarith : β₂ + 1 ≠ 0), sub_zero]
      have hfrac : 1 / (β₁ + 1) + 1 / (β₂ + 1) ≤ 2 / ((N : ℝ) + 1) := by
        have h1 : 1 / (β₁ + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by dsimp [β₁]; nlinarith)
        have h2 : 1 / (β₂ + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by dsimp [β₂]; nlinarith)
        rw [show (2 : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) by ring]
        linarith
      have hharm : (harmonic N : ℝ) ≤ 2 * √((N : ℝ) + 1) :=
        (harmonic_cast_le_two_mul_sqrt N).trans
          (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) zero_le_two)
      calc ‖∫ x, rem N x ∂μ‖
          ≤ ∫ x, ‖rem N x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, (harmonic N : ℝ) * (x ^ β₁ + x ^ β₂) ∂μ :=
            integral_mono_ae (hrem_int N).norm hint_maj hpw
        _ = (harmonic N : ℝ) * (1 / (β₁ + 1) + 1 / (β₂ + 1)) := heval
        _ ≤ (2 * √((N : ℝ) + 1)) * (2 / ((N : ℝ) + 1)) :=
            mul_le_mul hharm hfrac (by positivity) (by positivity)
        _ = 4 / √((N : ℝ) + 1) := by
            have hs_ne : √((N : ℝ) + 1) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
            have hn_ne : (N : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hs_ne, hn_ne]
            rw [sq_sqrt (by positivity)]; ring
    · have hsqrt : Tendsto (fun N : ℕ ↦ √((N : ℝ) + 1)) atTop atTop :=
        tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt)
  have hg_int : ∀ N : ℕ, Integrable (g N) μ := fun N ↦ hmaj_int.mono' (hg_meas N) (hg_bound N)
  have hsum_tendsto := hg_tendsto.add hrem_tendsto
  rw [add_zero] at hsum_tendsto
  refine hsum_tendsto.congr fun N ↦ ?_
  rw [← integral_add (hg_int N) (hrem_int N), hS_eq_int N]
  exact (setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ hdecomp N x hx).symm

/-! ### Section 3: Euler--BBP-type series theorems -/

/-- Conditional evaluation of the alternating harmonic BBP-type series with odd-step
denominators `2 * m * n + 2 * j + 1` for odd `m ≥ 1`. -/
theorem tendsto_eulerBBP_two_mul {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) *
        ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j / (2 * (m : ℝ) * (n : ℝ) + 2 * (j : ℝ) + 1))
      atTop
      (𝓝 (((m : ℝ) + 1) * π / 4 * log 2 - (m : ℝ) * catalanConstant +
        π / 2 * ∑ k ∈ Finset.range ((m - 1) / 2),
          log (1 + √((1 - batirCosNode m k) / 2)))) := by
  have hgen := (tendsto_eulerBBP_general one_lt_two hm hodd).const_mul (1 / 2 : ℝ)
  have hint_eq : (1 / 2 : ℝ) *
      (∫ x in (0 : ℝ)..1,
        (x ^ ((2 : ℝ) - 2) + 1) * log (x ^ ((m : ℝ) * 2) + 1) / (x ^ (2 : ℝ) + 1)) =
      ∫ x in (0 : ℝ)..1, log (x ^ (2 * m) + 1) / (x ^ 2 + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [sub_self, rpow_zero, show (m : ℝ) * 2 = ((2 * m : ℕ) : ℝ) by push_cast; ring,
      rpow_natCast, rpow_two]; ring
  rw [hint_eq, integral_unit_log_pow_two_mul_add_one_div_sq_add_one_of_odd hm hodd] at hgen
  refine hgen.congr fun N ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (2 : ℝ) * (m : ℝ) * (n : ℝ) + 2 * (j : ℝ) + 2 - 1 =
      2 * (m : ℝ) * (n : ℝ) + 2 * (j : ℝ) + 1 by ring]; ring

/-- Conditional evaluation of the alternating harmonic BBP-type series with denominator pairs
`3 * m * n + 3 * p + 1` and `3 * m * n + 3 * p + 2` for odd `m ≥ 1`. -/
theorem tendsto_eulerBBP_three_mul {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) *
        ∑ p ∈ Finset.range m,
          ((-1 : ℝ) ^ p / (3 * (m : ℝ) * (n : ℝ) + 3 * (p : ℝ) + 1) +
            (-1 : ℝ) ^ p / (3 * (m : ℝ) * (n : ℝ) + 3 * (p : ℝ) + 2)))
      atTop
      (𝓝 ((m : ℝ) / 12 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) -
        π ^ 2 * (m : ℝ) / 9 + π * √3 / 3 * log 3 - π * ((m : ℝ) - 1) * √3 / 9 * log 2 -
        2 * π * √3 / 9 *
          (2 * (∑ k ∈ Finset.range ((m - 1) / 2),
              log (sin (1 / 3 * arcsin √((batirCosNode m k + 1) / 2)))) -
            (∑ k ∈ Finset.range ((m - 1) / 2),
              log (2 * cos (2 / 3 * arcsin √((1 + batirCosNode m k) / 2)) + 1)) -
            ∑ k ∈ Finset.range ((m - 1) / 2), log (1 + batirCosNode m k)))) := by
  have hgen := tendsto_eulerBBP_general (q := 3) (by norm_num) hm hodd
  have hint_eq : (∫ x in (0 : ℝ)..1,
      (x ^ ((3 : ℝ) - 2) + 1) * log (x ^ ((m : ℝ) * 3) + 1) / (x ^ (3 : ℝ) + 1)) =
      ∫ x in (0 : ℝ)..1, (x + 1) * log (x ^ (3 * m) + 1) / (x ^ 3 + 1) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show (3 : ℝ) - 2 = 1 by norm_num, rpow_one,
      show (m : ℝ) * 3 = ((3 * m : ℕ) : ℝ) by push_cast; ring, rpow_natCast,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [hint_eq, integral_unit_add_one_mul_log_pow_three_mul_div_cube_add_one_of_odd hm hodd] at hgen
  refine hgen.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ congrArg _ ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (3 : ℝ) * (m : ℝ) * (n : ℝ) + 3 * (p : ℝ) + 3 - 1 =
      3 * (m : ℝ) * (n : ℝ) + 3 * (p : ℝ) + 2 by ring]; ring

/-- Conditional evaluation of the alternating harmonic BBP-type series with denominator pairs
`4 * m * n + 4 * p + 3` and `4 * m * n + 4 * p + 1` for odd `m ≥ 1`. -/
theorem tendsto_eulerBBP_four_mul {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) *
        ∑ p ∈ Finset.range m,
          ((-1 : ℝ) ^ p / (4 * (m : ℝ) * (n : ℝ) + 4 * (p : ℝ) + 3) +
            (-1 : ℝ) ^ p / (4 * (m : ℝ) * (n : ℝ) + 4 * (p : ℝ) + 1)))
      atTop
      (𝓝 ((m : ℝ) / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) -
        π ^ 2 * (m : ℝ) * √2 / 8 + π * ((m : ℝ) + 2) * √2 / 4 * log 2 +
        π * √2 / 4 *
          ((∑ k ∈ Finset.range ((m - 1) / 2), log (1 + √((1 - batirCosNode m k) / 2))) +
            2 * ∑ k ∈ Finset.range ((m - 1) / 2),
              log (√2 + √(1 + √((1 - batirCosNode m k) / 2)))))) := by
  have hgen := tendsto_eulerBBP_general (q := 4) (by norm_num) hm hodd
  have hint_eq : (∫ x in (0 : ℝ)..1,
      (x ^ ((4 : ℝ) - 2) + 1) * log (x ^ ((m : ℝ) * 4) + 1) / (x ^ (4 : ℝ) + 1)) =
      ∫ x in (0 : ℝ)..1, (x ^ 2 + 1) * log (x ^ (4 * m) + 1) / (x ^ 4 + 1) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show (4 : ℝ) - 2 = 2 by norm_num, rpow_two,
      show (m : ℝ) * 4 = ((4 * m : ℕ) : ℝ) by push_cast; ring, rpow_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [hint_eq,
    integral_unit_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one_of_odd hm hodd] at hgen
  refine hgen.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ congrArg _ ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (4 : ℝ) * (m : ℝ) * (n : ℝ) + 4 * (p : ℝ) + 4 - 1 =
      4 * (m : ℝ) * (n : ℝ) + 4 * (p : ℝ) + 3 by ring]; ring

/-- Conditional evaluation of the parametric alternating harmonic series with denominator pair
`q * n + q - 1` and `q * n + 1` for real `1 < q`. -/
theorem tendsto_eulerBBP_parametric {q : ℝ} (hq : 1 < q) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) * (harmonic n : ℝ) *
        (1 / (q * (n : ℝ) + q - 1) + 1 / (q * (n : ℝ) + 1)))
      atTop
      (𝓝 (1 / (4 * q) * (polygamma 1 ((2 * q - 1) / (2 * q)) -
          polygamma 1 ((q - 1) / (2 * q))) -
        π / (q * sin (π / q)) * (digamma (1 - 1 / q) - digamma 1))) := by
  have hgen := tendsto_eulerBBP_general hq (m := 1) le_rfl odd_one
  simp only [Nat.cast_one, one_mul, mul_one, Finset.sum_range_one, Nat.cast_zero, mul_zero,
    add_zero, pow_zero] at hgen
  rwa [integral_unit_batir_cor_one hq] at hgen

/-- Non-summability of the parametric alternating harmonic summand for `1 < q` in the
unconditional sense (`Summable` on `ℝ` requires absolute convergence). -/
theorem not_summable_batir_thm_three_four {q : ℝ} (hq : 1 < q) :
    ¬ Summable fun n : ℕ ↦
      (-1 : ℝ) ^ (n + 2) * (harmonic (n + 1) : ℝ) *
        (1 / (q * ((n + 1 : ℕ) : ℝ) + q - 1) + 1 / (q * ((n + 1 : ℕ) : ℝ) + 1)) := by
  intro hsum
  have hnorm := summable_norm_iff.mpr hsum
  have hcmp : Summable fun n : ℕ ↦ (1 / q) * (((n + 2 : ℕ) : ℝ))⁻¹ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hnorm
    have h1 : (1 : ℝ) ≤ (harmonic (n + 1) : ℝ) := one_le_harmonic_cast (by omega)
    have hden_pos : 0 < q * ((n + 1 : ℕ) : ℝ) + q - 1 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      nlinarith
    have hle1 : 1 / (q * ((n + 2 : ℕ) : ℝ)) ≤ 1 / (q * ((n + 1 : ℕ) : ℝ) + q - 1) :=
      one_div_le_one_div_of_le hden_pos (by push_cast; linarith)
    have hterm_ge : (1 / q) * (((n + 2 : ℕ) : ℝ))⁻¹ ≤
        1 / (q * ((n + 1 : ℕ) : ℝ) + q - 1) + 1 / (q * ((n + 1 : ℕ) : ℝ) + 1) := by
      rw [show (1 / q) * (((n + 2 : ℕ) : ℝ))⁻¹ = 1 / (q * ((n + 2 : ℕ) : ℝ)) by ring]
      linarith [show 0 ≤ 1 / (q * ((n + 1 : ℕ) : ℝ) + 1) by positivity]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_nonneg (harmonic_cast_nonneg _), abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul h1 hterm_ge (by positivity) (harmonic_cast_nonneg _)]
  have hshift : Summable fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ))⁻¹ :=
    (hcmp.mul_left q).congr fun n ↦ by field_simp [show q ≠ 0 by linarith]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp hshift)

/-! ### Section 4: Examples 25--27 and errata counterexamples -/

/-- Conditional evaluation of the 3-term modulo-6 alternating harmonic series in terms of
`log 6` and `catalanConstant`. -/
theorem tendsto_eulerBBP_example_twenty_five_three :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) *
        ((harmonic n : ℝ) / (6 * (n : ℝ) + 1) - (harmonic n : ℝ) / (6 * (n : ℝ) + 3) +
          (harmonic n : ℝ) / (6 * (n : ℝ) + 5)))
      atTop
      (𝓝 (π / 2 * log 6 - 3 * catalanConstant)) := by
  have h := tendsto_eulerBBP_two_mul (m := 3) (by omega) (by decide)
  have hrhs : (((3 : ℕ) : ℝ) + 1) * π / 4 * log 2 - ((3 : ℕ) : ℝ) * catalanConstant +
      π / 2 * (∑ k ∈ Finset.range ((3 - 1) / 2), log (1 + √((1 - batirCosNode 3 k) / 2))) =
      π / 2 * log 6 - 3 * catalanConstant := by
    simp only [show (3 - 1) / 2 = 1 by rfl, Finset.sum_range_one, batirCosNode_three_zero,
      Nat.cast_ofNat]
    have hrt : √((1 - (1 / 2 : ℝ)) / 2) = 1 / 2 := by
      rw [show (1 - (1 / 2 : ℝ)) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    have hlog : log (3 / 2 : ℝ) = log 6 - 2 * log 2 := by
      rw [show (6 : ℝ) = 2 ^ 2 * (3 / 2) by norm_num, log_mul (by norm_num) (by norm_num),
        log_pow, Nat.cast_ofNat]; ring
    rw [hrt, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, hlog]; ring
  rw [hrhs] at h
  refine h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; push_cast; ring

/-- Conditional evaluation of the 5-term modulo-10 alternating harmonic series in terms of
`log (10 + 4 * √5)` and `catalanConstant`. -/
theorem tendsto_eulerBBP_example_twenty_five_five :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) *
        ((harmonic n : ℝ) / (10 * (n : ℝ) + 1) - (harmonic n : ℝ) / (10 * (n : ℝ) + 3) +
          (harmonic n : ℝ) / (10 * (n : ℝ) + 5) - (harmonic n : ℝ) / (10 * (n : ℝ) + 7) +
          (harmonic n : ℝ) / (10 * (n : ℝ) + 9)))
      atTop
      (𝓝 (π / 2 * log (10 + 4 * √5) - 5 * catalanConstant)) := by
  have h := tendsto_eulerBBP_two_mul (m := 5) (by omega) (by decide)
  have hrhs : (((5 : ℕ) : ℝ) + 1) * π / 4 * log 2 - ((5 : ℕ) : ℝ) * catalanConstant +
      π / 2 * (∑ k ∈ Finset.range ((5 - 1) / 2), log (1 + √((1 - batirCosNode 5 k) / 2))) =
      π / 2 * log (10 + 4 * √5) - 5 * catalanConstant := by
    simp only [show (5 - 1) / 2 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
      batirCosNode_five_zero, batirCosNode_five_one, Nat.cast_ofNat, zero_add]
    have hs5_gt : (1 : ℝ) < √5 := by
      rw [← sqrt_one]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hrt0 : √((1 - (√5 + 1) / 4) / 2) = (√5 - 1) / 4 := by
      have hsq : (1 - (√5 + 1) / 4) / 2 = ((√5 - 1) / 4) ^ 2 := by
        ring_nf; rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring
      rw [hsq, sqrt_sq (by linarith)]
    have hrt1 : √((1 - (1 - √5) / 4) / 2) = (√5 + 1) / 4 := by
      have hsq : (1 - (1 - √5) / 4) / 2 = ((√5 + 1) / 4) ^ 2 := by
        ring_nf; rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring
      rw [hsq, sqrt_sq (by positivity)]
    rw [hrt0, hrt1]
    have hprod : (2 : ℝ) ^ 3 * (1 + (√5 - 1) / 4) * (1 + (√5 + 1) / 4) = 10 + 4 * √5 := by
      ring_nf; rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring
    have hlogs : 3 * log 2 + log (1 + (√5 - 1) / 4) + log (1 + (√5 + 1) / 4) =
        log (10 + 4 * √5) := by
      rw [← hprod, log_mul (by linarith) (by positivity), log_mul (by positivity) (by linarith),
        log_pow, Nat.cast_ofNat]
    linear_combination (π / 2) * hlogs
  rw [hrhs] at h
  refine h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

/-- Conditional evaluation of the 7-term modulo-14 alternating harmonic series in terms of
heptagonal cosine radicals and `catalanConstant`. -/
theorem tendsto_eulerBBP_example_twenty_five_seven :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) *
        ((harmonic n : ℝ) / (14 * (n : ℝ) + 1) - (harmonic n : ℝ) / (14 * (n : ℝ) + 3) +
          (harmonic n : ℝ) / (14 * (n : ℝ) + 5) - (harmonic n : ℝ) / (14 * (n : ℝ) + 7) +
          (harmonic n : ℝ) / (14 * (n : ℝ) + 9) - (harmonic n : ℝ) / (14 * (n : ℝ) + 11) +
          (harmonic n : ℝ) / (14 * (n : ℝ) + 13)))
      atTop
      (𝓝 (2 * π * log 2 - 7 * catalanConstant +
        π / 2 * (log (1 + √(1 / 2 * (1 - cos (π / 7)))) +
          log (1 + √(1 / 2 * (1 - cos (3 * π / 7)))) +
          log (1 + √(1 / 2 * (1 - cos (5 * π / 7))))))) := by
  have h := tendsto_eulerBBP_two_mul (m := 7) (by omega) (by decide)
  have hrhs : (((7 : ℕ) : ℝ) + 1) * π / 4 * log 2 - ((7 : ℕ) : ℝ) * catalanConstant +
      π / 2 * (∑ k ∈ Finset.range ((7 - 1) / 2), log (1 + √((1 - batirCosNode 7 k) / 2))) =
      2 * π * log 2 - 7 * catalanConstant +
        π / 2 * (log (1 + √(1 / 2 * (1 - cos (π / 7)))) +
          log (1 + √(1 / 2 * (1 - cos (3 * π / 7)))) +
          log (1 + √(1 / 2 * (1 - cos (5 * π / 7))))) := by
    simp only [show (7 - 1) / 2 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_zero,
      batirCosNode_def, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add]
    rw [show (2 * (0 : ℝ) + 1) * π / 7 = π / 7 by ring,
      show (2 * (1 : ℝ) + 1) * π / 7 = 3 * π / 7 by ring,
      show (2 * (2 : ℝ) + 1) * π / 7 = 5 * π / 7 by ring,
      show (1 - cos (π / 7)) / 2 = 1 / 2 * (1 - cos (π / 7)) by ring,
      show (1 - cos (3 * π / 7)) / 2 = 1 / 2 * (1 - cos (3 * π / 7)) by ring,
      show (1 - cos (5 * π / 7)) / 2 = 1 / 2 * (1 - cos (5 * π / 7)) by ring]
    ring
  rw [hrhs] at h
  refine h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

/-- Conditional evaluation of the modulo-3 alternating harmonic series with denominator pair
`3 * n + 1` and `3 * n + 2`. -/
theorem tendsto_eulerBBP_example_twenty_six_one :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) *
        ((harmonic n : ℝ) / (3 * (n : ℝ) + 1) + (harmonic n : ℝ) / (3 * (n : ℝ) + 2)))
      atTop
      (𝓝 (1 / 12 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) - π ^ 2 / 9 +
        π * √3 / 3 * log 3)) := by
  have h := tendsto_eulerBBP_three_mul (m := 1) le_rfl odd_one
  simp only [Nat.cast_one, show (1 - 1) / 2 = 0 by rfl, Finset.sum_range_zero, mul_zero,
    sub_zero, sub_self, zero_mul] at h
  rw [show (1 : ℝ) / 12 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) -
      π ^ 2 * 1 / 9 + π * √3 / 3 * log 3 - 0 / 9 * log 2 =
      1 / 12 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) - π ^ 2 / 9 +
        π * √3 / 3 * log 3 by ring] at h
  refine h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_range_one]; push_cast; ring

/-- Conditional evaluation of the 6-term modulo-9 alternating harmonic series in terms of
`polygamma 1`, `sin (π / 9)`, and `cos (2 * π / 9)`. -/
theorem tendsto_eulerBBP_example_twenty_six_three :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) *
        ((harmonic n : ℝ) / (9 * (n : ℝ) + 1) + (harmonic n : ℝ) / (9 * (n : ℝ) + 2) -
          (harmonic n : ℝ) / (9 * (n : ℝ) + 4) - (harmonic n : ℝ) / (9 * (n : ℝ) + 5) +
          (harmonic n : ℝ) / (9 * (n : ℝ) + 7) + (harmonic n : ℝ) / (9 * (n : ℝ) + 8)))
      atTop
      (𝓝 (1 / 4 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) - π ^ 2 / 3 +
        5 * π * √3 / 9 * log 3 - 4 * π * √3 / 9 * log 2 -
        2 * π * √3 / 9 * (2 * log (sin (π / 9)) - log (2 * cos (2 * π / 9) + 1)))) := by
  have h := tendsto_eulerBBP_three_mul (m := 3) (by omega) (by decide)
  have hrhs : (((3 : ℕ) : ℝ) / 12 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) -
      π ^ 2 * ((3 : ℕ) : ℝ) / 9 + π * √3 / 3 * log 3 -
      π * (((3 : ℕ) : ℝ) - 1) * √3 / 9 * log 2 -
      2 * π * √3 / 9 *
        (2 * (∑ k ∈ Finset.range ((3 - 1) / 2),
            log (sin (1 / 3 * arcsin √((batirCosNode 3 k + 1) / 2)))) -
          (∑ k ∈ Finset.range ((3 - 1) / 2),
            log (2 * cos (2 / 3 * arcsin √((1 + batirCosNode 3 k) / 2)) + 1)) -
          ∑ k ∈ Finset.range ((3 - 1) / 2), log (1 + batirCosNode 3 k))) =
      1 / 4 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) - π ^ 2 / 3 +
        5 * π * √3 / 9 * log 3 - 4 * π * √3 / 9 * log 2 -
        2 * π * √3 / 9 * (2 * log (sin (π / 9)) - log (2 * cos (2 * π / 9) + 1)) := by
    simp only [show (3 - 1) / 2 = 1 by rfl, Finset.sum_range_one, batirCosNode_three_zero,
      Nat.cast_ofNat]
    have hrt : √((1 / 2 + 1 : ℝ) / 2) = √3 / 2 := by
      rw [show (1 / 2 + 1 : ℝ) / 2 = 3 / 4 by norm_num, sqrt_div (by norm_num),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]]
    have harcsin : arcsin (√3 / 2) = π / 3 := by
      rw [← sin_pi_div_three, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
    rw [hrt, show (1 + 1 / 2 : ℝ) / 2 = (1 / 2 + 1 : ℝ) / 2 by ring, hrt, harcsin,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, log_div (by norm_num) (by norm_num),
      show (1 : ℝ) / 3 * (π / 3) = π / 9 by ring,
      show (2 : ℝ) / 3 * (π / 3) = 2 * π / 9 by ring]
    ring
  rw [hrhs] at h
  refine h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

/-- Conditional evaluation of the modulo-4 alternating harmonic series with denominator pair
`4 * n + 1` and `4 * n + 3`. -/
theorem tendsto_eulerBBP_example_twenty_seven_one :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) *
        ((harmonic n : ℝ) / (4 * (n : ℝ) + 1) + (harmonic n : ℝ) / (4 * (n : ℝ) + 3)))
      atTop
      (𝓝 (1 / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) +
        3 * π * √2 / 4 * log 2 - π ^ 2 * √2 / 8)) := by
  have h := tendsto_eulerBBP_four_mul (m := 1) le_rfl odd_one
  simp only [Nat.cast_one, show (1 - 1) / 2 = 0 by rfl, Finset.sum_range_zero, mul_zero,
    add_zero] at h
  rw [show (1 : ℝ) / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) -
      π ^ 2 * 1 * √2 / 8 + π * (1 + 2) * √2 / 4 * log 2 =
      1 / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) +
        3 * π * √2 / 4 * log 2 - π ^ 2 * √2 / 8 by ring] at h
  refine h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_range_one]; push_cast; ring

/-- The alternating harmonic series with denominator pair `4 * n + 1` and `4 * n + 2` converges
to a real limit strictly greater than the modulo-4 `(4 * n + 1, 4 * n + 3)` closed form. -/
theorem exists_gt_tendsto_eulerBBP_example_twenty_seven_one_printed :
    ∃ L : ℝ,
      1 / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) +
          3 * π * √2 / 4 * log 2 - π ^ 2 * √2 / 8 < L ∧
        Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) *
            ((harmonic n : ℝ) / (4 * (n : ℝ) + 1) + (harmonic n : ℝ) / (4 * (n : ℝ) + 2)))
          atTop (𝓝 L) := by
  let b : ℕ → ℝ := fun k ↦
    (harmonic (k + 1) : ℝ) /
      ((4 * ((k + 1 : ℕ) : ℝ) + 2) * (4 * ((k + 1 : ℕ) : ℝ) + 3))
  have hb_pos : ∀ k, 0 < b k := fun k ↦
    div_pos (lt_of_lt_of_le zero_lt_one (one_le_harmonic_cast (by omega))) (by positivity)
  have hb_strict : ∀ k, b (k + 1) < b k := fun k ↦ by
    dsimp [b]
    set m : ℝ := ((k + 1 : ℕ) : ℝ)
    have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast (by omega : 1 ≤ k + 1)
    have hH1 : 1 ≤ (harmonic (k + 1) : ℝ) := one_le_harmonic_cast (by omega)
    have hH_succ : (harmonic (k + 1 + 1) : ℝ) = (harmonic (k + 1) : ℝ) + (m + 1)⁻¹ := by
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]; dsimp [m]; push_cast; rfl
    have hH_step : (m + 1) * (harmonic (k + 1 + 1) : ℝ) ≤ (m + 2) * (harmonic (k + 1) : ℝ) := by
      rw [hH_succ, mul_add, mul_inv_cancel₀ (by positivity)]; nlinarith
    have hpoly : (m + 2) * ((4 * m + 2) * (4 * m + 3)) <
        (m + 1) * ((4 * (m + 1) + 2) * (4 * (m + 1) + 3)) := by nlinarith
    rw [show ((k + 1 + 1 : ℕ) : ℝ) = m + 1 by dsimp [m]; push_cast; ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul1 := mul_le_mul_of_nonneg_right hH_step (show 0 ≤ (4 * m + 2) * (4 * m + 3)
      by positivity)
    have hmul2 := mul_lt_mul_of_pos_right hpoly (by linarith : 0 < (harmonic (k + 1) : ℝ))
    exact lt_of_mul_lt_mul_left (by linarith :
      (m + 1) * ((harmonic (k + 1 + 1) : ℝ) * ((4 * m + 2) * (4 * m + 3))) <
        (m + 1) * ((harmonic (k + 1) : ℝ) * ((4 * (m + 1) + 2) * (4 * (m + 1) + 3))))
      (by positivity : 0 ≤ m + 1)
  have hsum_b : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * b k := by
    refine Summable.of_norm ?_
    have hshift : Summable fun k : ℕ ↦ (2 : ℝ) * ((((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr ((Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hshift
    change |(-1 : ℝ) ^ k * b k| ≤ _
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (hb_pos k)]
    dsimp [b]
    set m : ℝ := ((k + 1 : ℕ) : ℝ)
    have hm_pos : 0 < m := by dsimp [m]; positivity
    calc (harmonic (k + 1) : ℝ) / ((4 * m + 2) * (4 * m + 3))
        ≤ (2 * √m) / m ^ 2 := div_le_div₀ (by positivity) (harmonic_cast_le_two_mul_sqrt (k + 1))
            (by positivity) (by nlinarith)
      _ = 2 * (m ^ (3 / 2 : ℝ))⁻¹ := by
          rw [sqrt_eq_rpow, div_eq_mul_inv, mul_assoc]; congr 1
          rw [← rpow_natCast m 2, Nat.cast_ofNat, ← rpow_neg hm_pos.le, ← rpow_add hm_pos,
            ← rpow_neg hm_pos.le]; congr 1; norm_num
  have htsum_pos : 0 < ∑' k : ℕ, (-1 : ℝ) ^ k * b k := by
    have hle : b 0 - b 1 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * b k :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hsum_b.hasSum.tendsto_sum_nat
        (eventually_atTop.mpr ⟨2, fun N hN ↦
          alternating_sum_sub_le (fun k ↦ (hb_pos k).le) (fun k ↦ (hb_strict k).le) hN⟩)
    linarith [hb_strict 0]
  refine ⟨1 / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) +
      3 * π * √2 / 4 * log 2 - π ^ 2 * √2 / 8 + ∑' k : ℕ, (-1 : ℝ) ^ k * b k,
    by linarith, ?_⟩
  refine (tendsto_eulerBBP_example_twenty_seven_one.add hsum_b.hasSum.tendsto_sum_nat).congr
    fun N ↦ ?_
  rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by
    rw [pow_add (-1 : ℝ) k 2, neg_one_sq, mul_one]
  have hd0 : (4 : ℝ) * ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hd1 : (4 : ℝ) * ((k + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
  have hd2 : (4 : ℝ) * ((k + 1 : ℕ) : ℝ) + 3 ≠ 0 := by positivity
  dsimp [b]; rw [hs]; field_simp [hd0, hd1, hd2]; ring

/-- The alternating harmonic series with denominator pair `4 * n + 1` and `4 * n + 2` does not
converge to `1 / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) + 3 * π * √2 / 4 * log 2 -
π ^ 2 * √2 / 8`. -/
theorem not_tendsto_eulerBBP_example_twenty_seven_one_printed :
    ¬ Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) *
          ((harmonic n : ℝ) / (4 * (n : ℝ) + 1) + (harmonic n : ℝ) / (4 * (n : ℝ) + 2)))
        atTop
        (𝓝 (1 / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) +
          3 * π * √2 / 4 * log 2 - π ^ 2 * √2 / 8)) := by
  intro hbad
  obtain ⟨L, hgt, hL⟩ := exists_gt_tendsto_eulerBBP_example_twenty_seven_one_printed
  linarith [tendsto_nhds_unique hL hbad]

/-- Conditional evaluation of the 6-term modulo-12 alternating harmonic series in terms of
`polygamma 1 (7 / 8) - polygamma 1 (3 / 8)` and `log (21 + 12 * √3)`. -/
theorem tendsto_eulerBBP_example_twenty_seven_three :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) *
        ((harmonic n : ℝ) / (12 * (n : ℝ) + 1) + (harmonic n : ℝ) / (12 * (n : ℝ) + 3) -
          (harmonic n : ℝ) / (12 * (n : ℝ) + 5) - (harmonic n : ℝ) / (12 * (n : ℝ) + 7) +
          (harmonic n : ℝ) / (12 * (n : ℝ) + 9) + (harmonic n : ℝ) / (12 * (n : ℝ) + 11)))
      atTop
      (𝓝 (3 / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) +
        3 * π * √2 / 4 * log 2 - 3 * π ^ 2 * √2 / 8 +
        π * √2 / 4 * log (21 + 12 * √3))) := by
  have h := tendsto_eulerBBP_four_mul (m := 3) (by omega) (by decide)
  have hrhs : (((3 : ℕ) : ℝ) / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) -
      π ^ 2 * ((3 : ℕ) : ℝ) * √2 / 8 + π * (((3 : ℕ) : ℝ) + 2) * √2 / 4 * log 2 +
      π * √2 / 4 *
        ((∑ k ∈ Finset.range ((3 - 1) / 2), log (1 + √((1 - batirCosNode 3 k) / 2))) +
          2 * ∑ k ∈ Finset.range ((3 - 1) / 2),
            log (√2 + √(1 + √((1 - batirCosNode 3 k) / 2))))) =
      3 / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) +
        3 * π * √2 / 4 * log 2 - 3 * π ^ 2 * √2 / 8 +
        π * √2 / 4 * log (21 + 12 * √3) := by
    simp only [show (3 - 1) / 2 = 1 by rfl, Finset.sum_range_one, batirCosNode_three_zero,
      Nat.cast_ofNat]
    have hrt : √((1 - (1 / 2 : ℝ)) / 2) = 1 / 2 := by
      rw [show (1 - (1 / 2 : ℝ)) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [hrt, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
    have hpos : (0 : ℝ) < √2 + √(3 / 2) := by positivity
    have hmul : √2 * √(3 / 2) = √3 := by rw [← sqrt_mul zero_le_two]; congr 1; norm_num
    have hprod : (2 : ℝ) ^ 2 * (3 / 2) * ((√2 + √(3 / 2)) ^ 2) = 21 + 12 * √3 := by
      rw [show (√2 + √(3 / 2)) ^ 2 = √2 ^ 2 + 2 * (√2 * √(3 / 2)) + √(3 / 2) ^ 2 by ring,
        sq_sqrt zero_le_two, hmul, sq_sqrt (by norm_num)]; ring
    have hlogs : 2 * log 2 + log (3 / 2 : ℝ) + 2 * log (√2 + √(3 / 2)) =
        log (21 + 12 * √3) := by
      rw [← hprod, log_mul (by positivity) (pow_pos hpos 2).ne',
        log_mul (by positivity) (by norm_num), log_pow, log_pow, Nat.cast_ofNat]
    linear_combination (π * √2 / 4) * hlogs
  rw [hrhs] at h
  refine h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring

/-- The 6-term modulo-12 alternating harmonic series does not converge to the expression with
prefactor `1 / 8` and logarithmic radical `21 + 12 * √6`. -/
theorem not_tendsto_eulerBBP_example_twenty_seven_three_printed :
    ¬ Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n + 1) *
          ((harmonic n : ℝ) / (12 * (n : ℝ) + 1) + (harmonic n : ℝ) / (12 * (n : ℝ) + 3) -
            (harmonic n : ℝ) / (12 * (n : ℝ) + 5) - (harmonic n : ℝ) / (12 * (n : ℝ) + 7) +
            (harmonic n : ℝ) / (12 * (n : ℝ) + 9) + (harmonic n : ℝ) / (12 * (n : ℝ) + 11)))
        atTop
        (𝓝 (1 / 8 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) +
          3 * π * √2 / 4 * log 2 - 3 * π ^ 2 * √2 / 8 +
          π * √2 / 4 * log (21 + 12 * √6))) := by
  intro hbad
  have heq := tendsto_nhds_unique tendsto_eulerBBP_example_twenty_seven_three hbad
  have hpoly_lt : polygamma 1 (7 / 8) < polygamma 1 (3 / 8) := by
    have hs7 := Real.hasSum_polygamma_of_pos (m := 1) le_rfl (x := 7 / 8) (by norm_num)
    have hs3 := Real.hasSum_polygamma_of_pos (m := 1) le_rfl (x := 3 / 8) (by norm_num)
    rw [← hs7.tsum_eq, ← hs3.tsum_eq]
    refine Summable.tsum_lt_tsum (i := 0) (fun k ↦ ?_) ?_ hs7.summable hs3.summable
    · simp only [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, Nat.factorial_one, Nat.cast_one,
        mul_one]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    · simp only [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, Nat.factorial_one, Nat.cast_one,
        mul_one, Nat.cast_zero, add_zero]; norm_num
  have hs : √3 < √6 := sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlog_lt : log (21 + 12 * √3) < log (21 + 12 * √6) :=
    log_lt_log (by positivity) (by linarith)
  nlinarith [show 0 < π * √2 / 4 by positivity]

end Papers.arxiv_2302_06640
