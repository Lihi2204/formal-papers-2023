module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad-Titus Spătaru, "Runs of Consecutive
   Integers Having the Same Number of Divisors", arXiv:2301.04464,
   https://arxiv.org/abs/2301.04464, DOI: https://doi.org/10.46787/pump.v6i0.3621. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
public import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2301_04464.Basic
public import Papers.arxiv_2301_04464.Elementary

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Bertrand

/-!
# Explicit PNT Bound for Runs of Consecutive Equal-Divisor Integers

This module formalizes Section 3 of Vlad-Titus Spătaru, "Runs of Consecutive Integers Having the
Same Number of Divisors" (`main.tex`), establishing:
- Lemma 3 (`log_primorial_isEquivalent_id`): $\log n\# \sim n$;
- Lemma 4 (`sum_primesLE_inv_log_sub_isBigO`, `sum_primesLE_inv_log_isLittleO`):
  $\sum_{p \le n} \frac{1}{\log p} = \frac{n}{(\log n)^2} + O\left(\frac{n \log\log n}{(\log n)^3}
  \right) = o(1)\frac{n}{\log n}$;
- Equation (5) (`sum_Icc_padicValNat_lt`): Legendre-type double counting
  $\sum_{i=1}^k v_p(n + i) < \frac{\log N}{\log p} + \frac{k}{p - 1}$;
- Equation (6) (`maxPrimorialLe`, `cardFactors_sum_ge_mul_primeCounting`,
  `sum_cardFactors_le_explicit`): explicit prime-factor counting inequality and asymptotics for
  $\pi(M) \sim \log k / \log\log k$;
- Explicit sharpened Theorem 1 (`log_longestEqualDivisorsRun_le_sqrt_explicit`):
  $\log \ell_N \le \sqrt{(1/2 + o(1)) \log N \log\log N}$.

## Main declarations

- `log_primorial_isEquivalent_id`: Lemma 3, `fun n : ℕ ↦ Real.log (primorial n) ~ id`.
- `sum_primesLE_inv_log_sub_isBigO`, `sum_primesLE_inv_log_isLittleO`: Lemma 4,
  asymptotic expansion and little-$o$ bound for $\sum_{p \le n} (\log p)^{-1}$.
- `sum_Icc_padicValNat_lt`, `sum_primesLE_one_div_pred_isBigO`: Legendre $p$-adic valuation sum
  bound (Equation (5)) and shifted Mertens upper bound.
- `maxPrimorialLe`, `maxPrimorialLe_def`, `primorial_maxPrimorialLe_le`,
  `lt_primorial_maxPrimorialLe_succ`, `tendsto_primeCounting_maxPrimorialLe_div`: maximal
  primorial index $M$ with $M\# \le k$ and $\pi(M) \sim \log k / \log\log k$.
- `cardFactors_sum_ge_mul_primeCounting`, `sum_cardFactors_le_explicit`,
  `log_longestEqualDivisorsRun_le_sqrt_explicit`: Section 3 explicit form of Theorem 1.

## Source correspondence

`main.tex` (Section 3, ):
- : `log_primorial_isEquivalent_id`
- : `sum_primesLE_inv_log_sub_isBigO`, `sum_primesLE_inv_log_isLittleO`
- : `sum_Icc_padicValNat_lt`
- : `maxPrimorialLe`, `cardFactors_sum_ge_mul_primeCounting`,
  `sum_cardFactors_le_explicit`
-  (Section 3 explicit form): `log_longestEqualDivisorsRun_le_sqrt_explicit`

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega Topology Asymptotics

namespace Papers.arxiv_2301_04464

/-! ### Lemma 3 (`lem:3`) and Lemma 4 (`lem:4`) -/

/-- Asymptotic equivalence `Real.log (primorial n) ~ n` as `n → ∞`. -/
theorem log_primorial_isEquivalent_id :
    (fun n : ℕ ↦ Real.log (primorial n : ℝ)) ~[atTop] fun n : ℕ ↦ (n : ℝ) := by
  have heq :
      (fun n : ℕ ↦ Real.log (primorial n : ℝ)) = fun n : ℕ ↦ Chebyshev.theta (n : ℝ) := by
    funext n
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  rw [heq]
  exact ArithmeticFunction.theta_isEquivalent_id.comp_tendsto tendsto_natCast_atTop_atTop

private lemma abel_sum_primesLE_inv_log {n : ℕ} (hn : 3 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (Real.log (p : ℝ))⁻¹ =
      (Nat.primeCounting n : ℝ) / Real.log (n : ℝ) +
        ∫ t in (2 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  let c : ℕ → ℝ := fun k ↦ if k.Prime then (1 : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  have hc0 : c 0 = 0 := by simp [c, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [c, Nat.not_prime_one]
  have hf_deriv : ∀ t ∈ Set.Icc (2 : ℝ) (n : ℝ),
      HasDerivAt f (-(t * (Real.log t) ^ 2)⁻¹) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    refine ((Real.hasDerivAt_log ht0).inv hlog_pos.ne').congr_deriv ?_
    ring
  have hcont_inv :
      ContinuousOn (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) (Set.Icc (2 : ℝ) (n : ℝ)) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))).inv₀
      (mul_ne_zero ht0 (pow_ne_zero 2 hlog0))).continuousWithinAt
  have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) (n : ℝ)) :=
    hcont_inv.integrableOn_Icc.neg.congr_fun
      (fun t ht ↦ by rw [Pi.neg_apply, (hf_deriv t ht).deriv]) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 (n : ℝ)
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊(n : ℝ)⌋₊, f k * c k =
      ∑ p ∈ Nat.primesLE n, (Real.log (p : ℝ))⁻¹ := by
    rw [Nat.floor_natCast, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, f]
    split_ifs <;> ring
  have hc_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    simp only [c, ← Finset.sum_filter, ← Nat.primesLE_eq_filter_Icc_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]
  have hc_n : ∑ k ∈ Finset.Icc 0 ⌊(n : ℝ)⌋₊, c k = (Nat.primeCounting n : ℝ) := by
    rw [hc_sum, Nat.floor_natCast]
  have hint_2n : ∫ t in Set.Ioc (2 : ℝ) (n : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -∫ t in (2 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2) := by
    rw [intervalIntegral.integral_of_le hn2, ← integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, hc_sum]
    ring
  have hfn : f (n : ℝ) * (Nat.primeCounting n : ℝ) =
      (Nat.primeCounting n : ℝ) / Real.log (n : ℝ) := by
    simp [f, inv_mul_eq_div]
  rw [hlhs, hc_n, hint_2n, hfn] at habel
  linarith [habel]

private lemma exists_integral_inv_log_cube_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      ∫ t in (3 : ℝ)..x, ((Real.log t) ^ 3)⁻¹ ≤ C * x / (Real.log x) ^ 3 := by
  have hcont : ∀ a b : ℝ, 3 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ ((Real.log t) ^ 3)⁻¹) volume a b := fun a b ha hab ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (((Real.continuousAt_log ht0).pow 3).inv₀ (pow_ne_zero 3 hlog0)).continuousWithinAt
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set C : ℝ := 216 / (Real.log 3) ^ 3 + 8 + (Real.log 9) ^ 3 / (Real.log 3) ^ 3
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rcases le_or_gt 9 x with hx9 | hx9
  · have h3_sq : 3 ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq_x : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_mul_self hx_pos.le
    have hlow : ∫ t in (3 : ℝ)..Real.sqrt x, ((Real.log t) ^ 3)⁻¹ ≤
        Real.sqrt x / (Real.log 3) ^ 3 := by
      have h1 : ∫ t in (3 : ℝ)..Real.sqrt x, ((Real.log t) ^ 3)⁻¹ ≤
          ∫ _ in (3 : ℝ)..Real.sqrt x, ((Real.log 3) ^ 3)⁻¹ := by
        refine intervalIntegral.integral_mono_on h3_sq (hcont 3 (Real.sqrt x) le_rfl h3_sq)
          intervalIntegrable_const fun t ht ↦ ?_
        exact inv_anti₀ (pow_pos hlog3_pos 3)
          (pow_le_pow_left₀ hlog3_pos.le (Real.log_le_log (by norm_num) ht.1) 3)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      calc ∫ t in (3 : ℝ)..Real.sqrt x, ((Real.log t) ^ 3)⁻¹
          ≤ (Real.sqrt x - 3) * ((Real.log 3) ^ 3)⁻¹ := h1
        _ ≤ Real.sqrt x * ((Real.log 3) ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Real.sqrt x / (Real.log 3) ^ 3 := by ring
    have hlog_sq : Real.log x / 2 ≤ Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx_pos.le]
    have hhigh : ∫ t in Real.sqrt x..x, ((Real.log t) ^ 3)⁻¹ ≤
        8 * x / (Real.log x) ^ 3 := by
      have h1 : ∫ t in Real.sqrt x..x, ((Real.log t) ^ 3)⁻¹ ≤
          ∫ _ in Real.sqrt x..x, 8 / (Real.log x) ^ 3 := by
        refine intervalIntegral.integral_mono_on hsq_x (hcont (Real.sqrt x) x h3_sq hsq_x)
          intervalIntegrable_const fun t ht ↦ ?_
        have hlogt : Real.log x / 2 ≤ Real.log t :=
          hlog_sq.trans (Real.log_le_log (Real.sqrt_pos.mpr hx_pos) ht.1)
        have hpow : (Real.log x) ^ 3 / 8 ≤ (Real.log t) ^ 3 := by
          have hcube : (Real.log x / 2) ^ 3 ≤ (Real.log t) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hlogt 3
          linarith
        have h1_le : ((Real.log t) ^ 3)⁻¹ ≤ ((Real.log x) ^ 3 / 8)⁻¹ :=
          inv_anti₀ (by positivity) hpow
        linarith [show ((Real.log x) ^ 3 / 8)⁻¹ = 8 / (Real.log x) ^ 3 by ring]
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      calc ∫ t in Real.sqrt x..x, ((Real.log t) ^ 3)⁻¹
          ≤ (x - Real.sqrt x) * (8 / (Real.log x) ^ 3) := h1
        _ ≤ x * (8 / (Real.log x) ^ 3) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg x]) (by positivity)
        _ = 8 * x / (Real.log x) ^ 3 := by ring
    have hsplit : ∫ t in (3 : ℝ)..x, ((Real.log t) ^ 3)⁻¹ =
        (∫ t in (3 : ℝ)..Real.sqrt x, ((Real.log t) ^ 3)⁻¹) +
          ∫ t in Real.sqrt x..x, ((Real.log t) ^ 3)⁻¹ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont 3 (Real.sqrt x) le_rfl h3_sq) (hcont (Real.sqrt x) x h3_sq hsq_x)).symm
    have hsqrt_le : Real.sqrt x ≤ 216 * x / (Real.log x) ^ 3 := by
      have hexp : Real.log x ≤ 6 * x ^ ((1 : ℝ) / 6) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 6))
        rw [Real.log_rpow hx_pos] at h1
        linarith
      have hcube : (Real.log x) ^ 3 ≤ 216 * Real.sqrt x := by
        have hc := pow_le_pow_left₀ hlogx_pos.le hexp 3
        have hp : (x ^ ((1 : ℝ) / 6)) ^ 3 = Real.sqrt x := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, Real.sqrt_eq_rpow]
          norm_num
        calc (Real.log x) ^ 3 ≤ (6 * x ^ ((1 : ℝ) / 6)) ^ 3 := hc
          _ = 216 * (x ^ ((1 : ℝ) / 6)) ^ 3 := by ring
          _ = 216 * Real.sqrt x := by rw [hp]
      rw [le_div_iff₀ (pow_pos hlogx_pos 3)]
      nlinarith [Real.mul_self_sqrt hx_pos.le]
    have hlow' :
        Real.sqrt x / (Real.log 3) ^ 3 ≤ (216 / (Real.log 3) ^ 3) * x / (Real.log x) ^ 3 := by
      calc Real.sqrt x / (Real.log 3) ^ 3
          = Real.sqrt x * ((Real.log 3) ^ 3)⁻¹ := by ring
        _ ≤ (216 * x / (Real.log x) ^ 3) * ((Real.log 3) ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
        _ = (216 / (Real.log 3) ^ 3) * x / (Real.log x) ^ 3 := by ring
    have hextra : 0 ≤ ((Real.log 9) ^ 3 / (Real.log 3) ^ 3) * x / (Real.log x) ^ 3 := by
      positivity
    rw [hsplit]
    calc (∫ t in (3 : ℝ)..Real.sqrt x, ((Real.log t) ^ 3)⁻¹) +
          ∫ t in Real.sqrt x..x, ((Real.log t) ^ 3)⁻¹
        ≤ (216 / (Real.log 3) ^ 3) * x / (Real.log x) ^ 3 + 8 * x / (Real.log x) ^ 3 :=
          add_le_add (hlow.trans hlow') hhigh
      _ ≤ (216 / (Real.log 3) ^ 3 + 8 + (Real.log 9) ^ 3 / (Real.log 3) ^ 3) *
            x / (Real.log x) ^ 3 := by
          have : (216 / (Real.log 3) ^ 3 + 8 + (Real.log 9) ^ 3 / (Real.log 3) ^ 3) *
              x / (Real.log x) ^ 3 =
              (216 / (Real.log 3) ^ 3) * x / (Real.log x) ^ 3 + 8 * x / (Real.log x) ^ 3 +
              ((Real.log 9) ^ 3 / (Real.log 3) ^ 3) * x / (Real.log x) ^ 3 := by ring
          linarith
  · have h1 : ∫ t in (3 : ℝ)..x, ((Real.log t) ^ 3)⁻¹ ≤
        ∫ _ in (3 : ℝ)..x, ((Real.log 3) ^ 3)⁻¹ := by
      refine intervalIntegral.integral_mono_on hx (hcont 3 x le_rfl hx)
        intervalIntegrable_const fun t ht ↦ ?_
      exact inv_anti₀ (pow_pos hlog3_pos 3)
        (pow_le_pow_left₀ hlog3_pos.le (Real.log_le_log (by norm_num) ht.1) 3)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 : (x - 3) * ((Real.log 3) ^ 3)⁻¹ ≤ x / (Real.log 3) ^ 3 := by
      calc (x - 3) * ((Real.log 3) ^ 3)⁻¹
          ≤ x * ((Real.log 3) ^ 3)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x / (Real.log 3) ^ 3 := by ring
    have hlog_le : (Real.log x) ^ 3 ≤ (Real.log 9) ^ 3 :=
      pow_le_pow_left₀ hlogx_pos.le (Real.log_le_log hx_pos hx9.le) 3
    have h3 : x / (Real.log 3) ^ 3 ≤
        ((Real.log 9) ^ 3 / (Real.log 3) ^ 3) * x / (Real.log x) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hlogx_pos 3)]
      calc (x / (Real.log 3) ^ 3) * (Real.log x) ^ 3
          ≤ (x / (Real.log 3) ^ 3) * (Real.log 9) ^ 3 :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = ((Real.log 9) ^ 3 / (Real.log 3) ^ 3) * x := by ring
    have hextra : 0 ≤ (216 / (Real.log 3) ^ 3 + 8) * x / (Real.log x) ^ 3 := by positivity
    calc ∫ t in (3 : ℝ)..x, ((Real.log t) ^ 3)⁻¹
        ≤ x / (Real.log 3) ^ 3 := h1.trans h2
      _ ≤ ((Real.log 9) ^ 3 / (Real.log 3) ^ 3) * x / (Real.log x) ^ 3 := h3
      _ ≤ C * x / (Real.log x) ^ 3 := by
          have : C * x / (Real.log x) ^ 3 =
              (216 / (Real.log 3) ^ 3 + 8) * x / (Real.log x) ^ 3 +
                ((Real.log 9) ^ 3 / (Real.log 3) ^ 3) * x / (Real.log x) ^ 3 := by
            dsimp only [C]; ring
          linarith

private lemma log_cube_le_const_mul_id {x : ℝ} (hx : 3 ≤ x) :
    (Real.log x) ^ 3 ≤ 6 ^ 3 * x := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 : Real.log x ≤ 6 * x ^ ((1 : ℝ) / 3) := by
    have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 3))
    rw [Real.log_rpow hx_pos] at hsub
    nlinarith
  have hcube := pow_le_pow_left₀ hlogx_pos.le h1 3
  have hpow3 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  calc (Real.log x) ^ 3 ≤ (6 * x ^ ((1 : ℝ) / 3)) ^ 3 := hcube
    _ = 6 ^ 3 * (x ^ ((1 : ℝ) / 3)) ^ 3 := by ring
    _ = 6 ^ 3 * x := by rw [hpow3]

/-- Sharpened asymptotic expansion for reciprocal prime logarithms:
`∑_{p ≤ n} 1 / log p - n / (log n)^2 = O(n / (log n)^3)`. -/
theorem sum_primesLE_inv_log_sub_div_log_sq_isBigO :
    (fun n : ℕ ↦ ∑ p ∈ Nat.primesLE n, (Real.log (p : ℝ))⁻¹ -
        (n : ℝ) / (Real.log (n : ℝ)) ^ 2) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
  obtain ⟨Cpi, hCpi, hpi⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  obtain ⟨Ccube, hCcube, hcube⟩ := exists_integral_inv_log_cube_le
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set I_23 : ℝ := ∫ t in (2 : ℝ)..(3 : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2)
  set M_c : ℝ := |I_23|
  set K : ℝ := Cpi + (1 + Cpi) * Ccube + M_c * 6 ^ 3
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hpi_n : |(Nat.primeCounting n : ℝ) - (n : ℝ) / Real.log (n : ℝ)| ≤
      Cpi * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    simpa [Nat.floor_natCast] using hpi (n : ℝ) hn2
  have hterm1 : |(Nat.primeCounting n : ℝ) / Real.log (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2| ≤
      Cpi * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    have heq : (Nat.primeCounting n : ℝ) / Real.log (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2 =
        ((Nat.primeCounting n : ℝ) - (n : ℝ) / Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      field_simp [hlogn_pos.ne']
    rw [heq, abs_div, abs_of_pos hlogn_pos]
    calc |(Nat.primeCounting n : ℝ) - (n : ℝ) / Real.log (n : ℝ)| / Real.log (n : ℝ)
        ≤ (Cpi * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hpi_n hlogn_pos.le
      _ = Cpi * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by ring
  have hint_pi_ab : ∀ a b : ℝ, 2 ≤ a → a ≤ b → IntervalIntegrable
      (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2)) volume a b := by
    intro a b ha hab
    have hcont_g : ContinuousOn (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) (Set.Icc a b) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact (((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))).inv₀
        (mul_ne_zero ht0 (pow_ne_zero 2 hlog0))).continuousWithinAt
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hsum_eq : ∀ t : ℝ, (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2) =
        (t * (Real.log t) ^ 2)⁻¹ *
          ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime then (1 : ℝ) else 0) := fun t ↦ by
      have hcount : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime then (1 : ℝ) else 0) =
          (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
        rw [← Finset.sum_filter, ← Nat.primesLE_eq_filter_Icc_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]
      rw [hcount, div_eq_inv_mul]
    exact (integrableOn_mul_sum_Icc (fun k ↦ if k.Prime then (1 : ℝ) else 0) (by linarith : 0 ≤ a)
      hcont_g.integrableOn_Icc).congr_fun (fun t _ ↦ (hsum_eq t).symm) measurableSet_Icc
  have hint_pi := hint_pi_ab 3 (n : ℝ) (by norm_num) hn3
  have hint_pi_23 := hint_pi_ab 2 3 le_rfl (by norm_num)
  have hint_err :
      |∫ t in (3 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2)| ≤
        (1 + Cpi) * Ccube * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    have hint_c : IntervalIntegrable (fun t : ℝ ↦ (1 + Cpi) * ((Real.log t) ^ 3)⁻¹)
        volume 3 (n : ℝ) := by
      refine (ContinuousOn.intervalIntegrable ?_).const_mul (1 + Cpi)
      rw [Set.uIcc_of_le hn3]
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact (((Real.continuousAt_log ht0).pow 3).inv₀ (pow_ne_zero 3 hlog0)).continuousWithinAt
    have hpt : ∀ t ∈ Set.Icc (3 : ℝ) (n : ℝ),
        |(Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2)| ≤
          (1 + Cpi) * ((Real.log t) ^ 3)⁻¹ := fun t ht ↦ by
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have h1_le : 1 ≤ Real.log t := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, ht.1])
      have hpi_t := hpi t (by linarith [ht.1])
      have hpi_ub : (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (1 + Cpi) * (t / Real.log t) := by
        have habs : (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ t / Real.log t + Cpi * t / (Real.log t) ^ 2 :=
          by linarith [(abs_le.mp hpi_t).2]
        have hdiv_le : Cpi * t / (Real.log t) ^ 2 ≤ Cpi * (t / Real.log t) := by
          have hsq : Real.log t ≤ (Real.log t) ^ 2 := by nlinarith
          have h1 : Cpi * t / (Real.log t) ^ 2 ≤ Cpi * t / Real.log t :=
            div_le_div_of_nonneg_left (by positivity) hlogt hsq
          linarith [show Cpi * t / Real.log t = Cpi * (t / Real.log t) by ring]
        linarith
      have hnn : 0 ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2) := by positivity
      rw [abs_of_nonneg hnn]
      calc (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2)
          ≤ ((1 + Cpi) * (t / Real.log t)) / (t * (Real.log t) ^ 2) :=
            div_le_div_of_nonneg_right hpi_ub (by positivity)
        _ = (1 + Cpi) * ((Real.log t) ^ 3)⁻¹ := by
            field_simp [ht0.ne', hlogt.ne']
    calc |∫ t in (3 : ℝ)..(n : ℝ),
            (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2)|
        ≤ ∫ t in (3 : ℝ)..(n : ℝ),
            |(Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hn3
      _ ≤ ∫ t in (3 : ℝ)..(n : ℝ), (1 + Cpi) * ((Real.log t) ^ 3)⁻¹ :=
          intervalIntegral.integral_mono_on hn3 hint_pi.abs hint_c hpt
      _ = (1 + Cpi) * ∫ t in (3 : ℝ)..(n : ℝ), ((Real.log t) ^ 3)⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (1 + Cpi) * (Ccube * (n : ℝ) / (Real.log (n : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left (hcube (n : ℝ) hn3) (by positivity)
      _ = (1 + Cpi) * Ccube * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by ring
  have hconst_bd : |I_23| ≤ M_c * 6 ^ 3 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    have h2 : 1 ≤ 6 ^ 3 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
      rw [one_le_div (pow_pos hlogn_pos 3)]
      exact log_cube_le_const_mul_id hn3
    calc |I_23|
        = M_c * 1 := by ring
      _ ≤ M_c * (6 ^ 3 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = M_c * 6 ^ 3 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by ring
  have hsplit : ∫ t in (2 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2) =
      I_23 + ∫ t in (3 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_pi_23 hint_pi).symm
  have hid : ∑ p ∈ Nat.primesLE n, (Real.log (p : ℝ))⁻¹ - (n : ℝ) / (Real.log (n : ℝ)) ^ 2 =
      ((Nat.primeCounting n : ℝ) / Real.log (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2) +
        (∫ t in (3 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2)) +
        I_23 := by
    rw [abel_sum_primesLE_inv_log hn, hsplit]
    ring
  have hnorm_rhs : ‖(n : ℝ) / (Real.log (n : ℝ)) ^ 3‖ = (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    rw [Real.norm_of_nonneg (by positivity)]
  rw [hid, Real.norm_eq_abs, hnorm_rhs]
  have htri1 := abs_add_le
    (((Nat.primeCounting n : ℝ) / Real.log (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2) +
      ∫ t in (3 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2))
    I_23
  have htri2 := abs_add_le
    ((Nat.primeCounting n : ℝ) / Real.log (n : ℝ) - (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
    (∫ t in (3 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t * (Real.log t) ^ 2))
  have hK_eq : K * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) =
      Cpi * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 +
        (1 + Cpi) * Ccube * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 +
        M_c * 6 ^ 3 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    dsimp only [K]; ring
  linarith

private lemma exp_exp_one_le_sixteen : Real.exp (Real.exp 1) ≤ (16 : ℝ) := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp (Real.exp 1) < Real.exp (2.7182818286 : ℝ) := Real.exp_lt_exp.mpr h1
  have h3 : (2.7182818286 : ℝ) ≤ 2.72 := by norm_num
  have hexp_le : Real.exp (2.72 : ℝ) ≤ (16 : ℝ) := by
    have hlog16 : 4 * Real.log 2 = Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h_lt : (2.72 : ℝ) < Real.log 16 := by linarith
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 16)]
    exact Real.exp_le_exp.mpr h_lt.le
  exact (h2.trans_le ((Real.exp_le_exp.mpr h3).trans hexp_le)).le

/-- Asymptotic expansion for reciprocal prime logarithms:
`∑_{p ≤ n} 1 / log p - n / (log n)^2 = O(n * log (log n) / (log n)^3)`. -/
theorem sum_primesLE_inv_log_sub_isBigO :
    (fun n : ℕ ↦ ∑ p ∈ Nat.primesLE n, (Real.log (p : ℝ))⁻¹ -
        (n : ℝ) / (Real.log (n : ℝ)) ^ 2) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 3 := by
  have h1 : (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 3) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 3 := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨16, fun n hn ↦ ?_⟩⟩
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_ge : Real.exp 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp (Real.exp 1)]
      exact Real.log_le_log (Real.exp_pos _) (exp_exp_one_le_sixteen.trans hn16)
    have hll_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hlog_ge
    have hlogn_pos : 0 < Real.log (n : ℝ) := (Real.exp_pos 1).trans_le hlog_ge
    have hnn1 : 0 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by positivity
    have hnn2 : 0 ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 3 := by positivity
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2, one_mul]
    calc (n : ℝ) / (Real.log (n : ℝ)) ^ 3
        = (n : ℝ) * 1 / (Real.log (n : ℝ)) ^ 3 := by ring
      _ ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 3 := by gcongr
  exact sum_primesLE_inv_log_sub_div_log_sq_isBigO.trans h1

/-- Little-`o` bound for reciprocal prime logarithms:
`∑_{p ≤ n} 1 / log p =o(n / log n)`. -/
theorem sum_primesLE_inv_log_isLittleO :
    (fun n : ℕ ↦ ∑ p ∈ Nat.primesLE n, (Real.log (p : ℝ))⁻¹) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ) := by
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ho_main : (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 2) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ) := by
    refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn h0
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      linarith [div_pos hn_pos hlog_pos]
    · have hsub : (fun n : ℕ ↦ ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) /
          ((n : ℝ) / Real.log (n : ℝ))) =ᶠ[atTop] fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have hlog0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
        field_simp
      rw [Filter.tendsto_congr' hsub]
      exact tendsto_inv_atTop_zero.comp htend_log
  have ho_err : (fun n : ℕ ↦ ∑ p ∈ Nat.primesLE n, (Real.log (p : ℝ))⁻¹ -
      (n : ℝ) / (Real.log (n : ℝ)) ^ 2) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ) := by
    have ho_cube : (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ 3) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ) := by
      refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn h0
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        linarith [div_pos hn_pos hlog_pos]
      · have hsub : (fun n : ℕ ↦ ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) /
            ((n : ℝ) / Real.log (n : ℝ))) =ᶠ[atTop] fun n : ℕ ↦ ((Real.log (n : ℝ)) ^ 2)⁻¹ := by
          filter_upwards [eventually_ge_atTop 2] with n hn
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          have hlog0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
          field_simp
        rw [Filter.tendsto_congr' hsub]
        have hsq : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp htend_log
        exact tendsto_inv_atTop_zero.comp hsq
    exact sum_primesLE_inv_log_sub_div_log_sq_isBigO.trans_isLittleO ho_cube
  have hsum := ho_err.add ho_main
  simpa only [sub_add_cancel] using hsum

/-! ### Legendre-Type Valuation Sum (`eq:5`) and Primorial Index `M` (`eq:6`) -/

private lemma card_filter_pow_dvd_add_le {n k q : ℕ} (hq : 2 ≤ q) :
    (((Finset.Icc 1 k).filter (fun i ↦ q ∣ n + i)).card : ℝ) ≤ (k : ℝ) / (q : ℝ) + 1 := by
  set s := (Finset.Icc 1 k).filter (fun i ↦ q ∣ n + i)
  by_cases hs : s.Nonempty
  · set i₀ := s.min' hs
    have hi₀_dvd : q ∣ n + i₀ := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have hcard_le : s.card ≤ (k - 1) / q + 1 := by
      have himg : s.image (fun i ↦ (i - i₀) / q) ⊆ Finset.range ((k - 1) / q + 1) := by
        intro r hr
        rw [Finset.mem_image] at hr
        rcases hr with ⟨i, hi, rfl⟩
        have hi_le : i ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
        have hi₀_ge : 1 ≤ i₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (s.min'_mem hs)).1).1
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.div_le_div_right (by omega)
      have hinj : Set.InjOn (fun i ↦ (i - i₀) / q) s := by
        intro a ha b hb hab
        dsimp only at hab
        have ha_le : i₀ ≤ a := s.min'_le a ha
        have hb_le : i₀ ≤ b := s.min'_le b hb
        have ha_dvd : q ∣ a - i₀ := by
          have hsub : q ∣ (n + a) - (n + i₀) := Nat.dvd_sub (Finset.mem_filter.mp ha).2 hi₀_dvd
          rwa [show n + a - (n + i₀) = a - i₀ by omega] at hsub
        have hb_dvd : q ∣ b - i₀ := by
          have hsub : q ∣ (n + b) - (n + i₀) := Nat.dvd_sub (Finset.mem_filter.mp hb).2 hi₀_dvd
          rwa [show n + b - (n + i₀) = b - i₀ by omega] at hsub
        have hmul : a - i₀ = b - i₀ := by
          calc a - i₀ = q * ((a - i₀) / q) := (Nat.mul_div_cancel' ha_dvd).symm
            _ = q * ((b - i₀) / q) := by rw [hab]
            _ = b - i₀ := Nat.mul_div_cancel' hb_dvd
        omega
      calc s.card = (s.image (fun i ↦ (i - i₀) / q)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range ((k - 1) / q + 1)).card := Finset.card_le_card himg
        _ = (k - 1) / q + 1 := Finset.card_range _
    have hnat_div : (k - 1) / q ≤ k / q := Nat.div_le_div_right (Nat.sub_le k 1)
    have hreal_div : ((k / q : ℕ) : ℝ) ≤ (k : ℝ) / (q : ℝ) := by
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      rw [le_div_iff₀ hq0]
      exact_mod_cast Nat.div_mul_le_self k q
    have h1 : (s.card : ℝ) ≤ ((k / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le.trans (by omega)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    simp only [hs, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma padicValNat_eq_factorization' {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    padicValNat p n = n.factorization p := by
  refine le_antisymm ?_ ?_
  · rw [← hp.pow_dvd_iff_le_factorization hn, Nat.padicValNat_def]
    exact pow_multiplicity_dvd p n
  · rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn]
    exact (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl

/-- Legendre-type double-counting upper bound: for any prime `p`, `k ≥ 1`, and
`n + 1, ..., n + k ≤ N`, `∑_{i=1}^k v_p(n + i) < log N / log p + k / (p - 1)`. -/
theorem sum_Icc_padicValNat_lt {n k N p : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hle : ∀ i ∈ Finset.Icc 1 k, n + i ≤ N) :
    ((∑ i ∈ Finset.Icc 1 k, padicValNat p (n + i) : ℕ) : ℝ) <
      Real.log (N : ℝ) / Real.log (p : ℝ) + (k : ℝ) / ((p : ℝ) - 1) := by
  have hN_ge : 1 ≤ N := by
    have h1 := hle 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
    omega
  set T : ℕ := Nat.log p N
  have hp2 : 2 ≤ p := hp.two_le
  have hlt_pow : N < p ^ (T + 1) := Nat.lt_pow_succ_log_self hp.one_lt N
  have hpadic_le : ∀ i ∈ Finset.Icc 1 k, padicValNat p (n + i) ≤ T := by
    intro i hi
    have hi_le : n + i ≤ N := hle i hi
    have hi_pos : n + i ≠ 0 := by rw [Finset.mem_Icc] at hi; omega
    by_contra! hgt
    have hdvd : p ^ (T + 1) ∣ n + i := by
      rw [hp.pow_dvd_iff_le_factorization hi_pos, ← padicValNat_eq_factorization' hp hi_pos]
      omega
    have hle_pow : p ^ (T + 1) ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans hi_le
    omega
  have hpadic_eq : ∀ i ∈ Finset.Icc 1 k,
      padicValNat p (n + i) = ∑ t ∈ Finset.Icc 1 T, if p ^ t ∣ n + i then 1 else 0 := by
    intro i hi
    have hi_pos : n + i ≠ 0 := by rw [Finset.mem_Icc] at hi; omega
    have hleT : padicValNat p (n + i) ≤ T := hpadic_le i hi
    have hset : (Finset.Icc 1 T).filter (fun t ↦ p ^ t ∣ n + i) =
        Finset.Icc 1 (padicValNat p (n + i)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨ht1, _⟩, hdvd⟩
        have hle_f : t ≤ (n + i).factorization p := (hp.pow_dvd_iff_le_factorization hi_pos).mp hdvd
        rw [← padicValNat_eq_factorization' hp hi_pos] at hle_f
        exact ⟨ht1, hle_f⟩
      · rintro ⟨ht1, ht_le⟩
        refine ⟨⟨ht1, ht_le.trans hleT⟩, ?_⟩
        rw [hp.pow_dvd_iff_le_factorization hi_pos, ← padicValNat_eq_factorization' hp hi_pos]
        exact ht_le
    rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    have h_card : padicValNat p (n + i) + 1 - 1 = padicValNat p (n + i) := by omega
    rw [h_card, Nat.cast_id]
  have hdouble : ∑ i ∈ Finset.Icc 1 k, padicValNat p (n + i) =
      ∑ t ∈ Finset.Icc 1 T, ((Finset.Icc 1 k).filter (fun i ↦ p ^ t ∣ n + i)).card := by
    calc ∑ i ∈ Finset.Icc 1 k, padicValNat p (n + i)
        = ∑ i ∈ Finset.Icc 1 k, ∑ t ∈ Finset.Icc 1 T, if p ^ t ∣ n + i then 1 else 0 :=
          Finset.sum_congr rfl hpadic_eq
      _ = ∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.Icc 1 k, if p ^ t ∣ n + i then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ t ∈ Finset.Icc 1 T, ((Finset.Icc 1 k).filter (fun i ↦ p ^ t ∣ n + i)).card := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rfl
  have hcast_sum : ((∑ i ∈ Finset.Icc 1 k, padicValNat p (n + i) : ℕ) : ℝ) ≤
      (T : ℝ) + ∑ t ∈ Finset.Icc 1 T, (k : ℝ) / (p : ℝ) ^ t := by
    rw [hdouble, Nat.cast_sum]
    calc ∑ t ∈ Finset.Icc 1 T, (((Finset.Icc 1 k).filter (fun i ↦ p ^ t ∣ n + i)).card : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 T, ((k : ℝ) / ((p ^ t : ℕ) : ℝ) + 1) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have hq2 : 2 ≤ p ^ t := hp2.trans (Nat.le_self_pow (by omega) p)
          exact card_filter_pow_dvd_add_le hq2
      _ = (T : ℝ) + ∑ t ∈ Finset.Icc 1 T, (k : ℝ) / (p : ℝ) ^ t := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
          have hsub : T + 1 - 1 = T := by omega
          rw [hsub]
          push_cast
          ring
  have hT_le : (T : ℝ) ≤ Real.log (N : ℝ) / Real.log (p : ℝ) := by
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    rw [le_div_iff₀ hlogp]
    have hpow_le : (p : ℝ) ^ T ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
    have h1 := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at h1
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hgeom : ∑ t ∈ Finset.Icc 1 T, (k : ℝ) / (p : ℝ) ^ t < (k : ℝ) / ((p : ℝ) - 1) := by
    have hsplit : ∑ t ∈ Finset.Icc 1 T, ((p : ℝ)⁻¹) ^ t =
        (∑ t ∈ Finset.range (T + 1), ((p : ℝ)⁻¹) ^ t) - 1 := by
      have h1 : Finset.Icc 1 T = Finset.Ico 1 (T + 1) := rfl
      have hsum : ∑ t ∈ Finset.range (T + 1), ((p : ℝ)⁻¹) ^ t =
          ((p : ℝ)⁻¹) ^ 0 + ∑ t ∈ Finset.Ico 1 (T + 1), ((p : ℝ)⁻¹) ^ t := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < T + 1)]
      rw [h1, hsum, pow_zero]
      ring
    have hgeom_sum : ∑ t ∈ Finset.range (T + 1), ((p : ℝ)⁻¹) ^ t =
        (1 - ((p : ℝ)⁻¹) ^ (T + 1)) / (1 - (p : ℝ)⁻¹) := by
      have hne : (p : ℝ)⁻¹ ≠ 1 := (inv_lt_one_of_one_lt₀ hp_gt1).ne
      rw [geom_sum_eq hne (T + 1)]
      have h1m : (1 : ℝ) - (p : ℝ)⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ hp_gt1]
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    have hsum_eq : ∑ t ∈ Finset.Icc 1 T, (k : ℝ) / (p : ℝ) ^ t =
        (k : ℝ) * ∑ t ∈ Finset.Icc 1 T, ((p : ℝ)⁻¹) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [inv_pow, div_eq_mul_inv]
    have hinv_id : ((p : ℝ)⁻¹) / (1 - (p : ℝ)⁻¹) = 1 / ((p : ℝ) - 1) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      field_simp [hp0, hp_sub_pos.ne']
    have hlt_geom : ∑ t ∈ Finset.Icc 1 T, ((p : ℝ)⁻¹) ^ t < 1 / ((p : ℝ) - 1) := by
      rw [hsplit, hgeom_sum]
      have h1m_pos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp_gt1)
      have hpow_pos : 0 < ((p : ℝ)⁻¹) ^ (T + 1) := by positivity
      calc (1 - ((p : ℝ)⁻¹) ^ (T + 1)) / (1 - (p : ℝ)⁻¹) - 1
          = ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹) ^ (T + 1)) / (1 - (p : ℝ)⁻¹) := by
            field_simp [h1m_pos.ne']
            ring
        _ < (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) := by
            exact div_lt_div_of_pos_right (by linarith) h1m_pos
        _ = 1 / ((p : ℝ) - 1) := hinv_id
    rw [hsum_eq]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    calc (k : ℝ) * ∑ t ∈ Finset.Icc 1 T, ((p : ℝ)⁻¹) ^ t
        < (k : ℝ) * (1 / ((p : ℝ) - 1)) := mul_lt_mul_of_pos_left hlt_geom hk_pos
      _ = (k : ℝ) / ((p : ℝ) - 1) := by ring
  linarith

/-- Shifted Mertens second bound: `∑_{p ≤ k} 1 / (p - 1) = O(log (log k))` for `k ≥ 3`. -/
theorem sum_primesLE_one_div_pred_isBigO :
    (fun k : ℕ ↦ ∑ p ∈ Nat.primesLE k, ((p : ℝ) - 1)⁻¹) =O[atTop]
      fun k : ℕ ↦ Real.log (Real.log (k : ℝ)) := by
  obtain ⟨B', hB', hsum_bd⟩ := ArithmeticFunction.exists_sum_primesLE_inv_pred_sub_log_log_le
  have hlog16 : 1 ≤ Real.log (Real.log (16 : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      (by rw [← Real.log_exp (Real.exp 1)]
          exact Real.log_le_log (Real.exp_pos _) exp_exp_one_le_sixteen)
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 + B', Filter.eventually_atTop.mpr ⟨16, fun k hk ↦ ?_⟩⟩
  have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by linarith
  have hll_ge1 : 1 ≤ Real.log (Real.log (k : ℝ)) :=
    hlog16.trans (Real.log_le_log (Real.log_pos (by norm_num))
      (Real.log_le_log (by norm_num) hk16))
  have hbd := hsum_bd (k : ℝ) hk3
  rw [Nat.floor_natCast] at hbd
  have hsum_nn : 0 ≤ ∑ p ∈ Nat.primesLE k, ((p : ℝ) - 1)⁻¹ := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact inv_nonneg.mpr (by linarith)
  rw [Real.norm_of_nonneg hsum_nn, Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- Greatest positive integer `M` satisfying `M# ≤ k` (with `M = 0` if `k < 1`). -/
noncomputable def maxPrimorialLe (k : ℕ) : ℕ :=
  sSup { M : ℕ | primorial M ≤ k }

/-- Defining equation for `maxPrimorialLe`. -/
lemma maxPrimorialLe_def (k : ℕ) : maxPrimorialLe k = sSup { M : ℕ | primorial M ≤ k } := rfl

private lemma bddAbove_maxPrimorialLe_set (k : ℕ) : BddAbove { M : ℕ | primorial M ≤ k } := by
  refine ⟨2 * k + 1, fun M hM ↦ ?_⟩
  by_cases hM2 : M < 2
  · omega
  · rcases Nat.exists_prime_lt_and_le_two_mul (M / 2) (by omega) with ⟨p, hp, _, hle⟩
    have hp_le_M : p ≤ M := by omega
    have hp_dvd : p ∣ primorial M := (Nat.Prime.dvd_primorial_iff hp).mpr hp_le_M
    have hp_le_k : p ≤ k := (Nat.le_of_dvd (primorial_pos M) hp_dvd).trans hM
    omega

/-- For `1 ≤ k`, `maxPrimorialLe k` satisfies `(maxPrimorialLe k)# ≤ k`. -/
theorem primorial_maxPrimorialLe_le {k : ℕ} (hk : 1 ≤ k) :
    primorial (maxPrimorialLe k) ≤ k := by
  have h0 : 0 ∈ { M : ℕ | primorial M ≤ k } := by
    simp only [Set.mem_ofPred_eq, primorial_zero]; exact hk
  exact Nat.sSup_mem ⟨0, h0⟩ (bddAbove_maxPrimorialLe_set k)

/-- For every `k : ℕ`, `k < (maxPrimorialLe k + 1)#`. -/
theorem lt_primorial_maxPrimorialLe_succ (k : ℕ) :
    k < primorial (maxPrimorialLe k + 1) := by
  by_contra! hle
  have hmem : maxPrimorialLe k + 1 ∈ { M : ℕ | primorial M ≤ k } := hle
  have hle_sup := le_csSup (bddAbove_maxPrimorialLe_set k) hmem
  rw [← maxPrimorialLe_def] at hle_sup
  omega

/-- For `2 ≤ k`, `2 ≤ maxPrimorialLe k`. -/
theorem two_le_maxPrimorialLe {k : ℕ} (hk : 2 ≤ k) : 2 ≤ maxPrimorialLe k := by
  have h2 : 2 ∈ { M : ℕ | primorial M ≤ k } := by
    change primorial 2 ≤ k
    have hp2 : primorial 2 = 2 := by decide
    omega
  exact le_csSup (bddAbove_maxPrimorialLe_set k) h2

/-- `maxPrimorialLe k → ∞` as `k → ∞`. -/
theorem tendsto_maxPrimorialLe_atTop : Tendsto maxPrimorialLe atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨primorial B, fun k hk ↦ ?_⟩
  exact le_csSup (bddAbove_maxPrimorialLe_set k) hk

/-- Asymptotic `maxPrimorialLe k ~ log k`: `(maxPrimorialLe k : ℝ) / Real.log k → 1`. -/
theorem tendsto_maxPrimorialLe_div_log :
    Tendsto (fun k : ℕ ↦ (maxPrimorialLe k : ℝ) / Real.log (k : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun M : ℕ ↦ Real.log (primorial M : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
    have hne : ∀ᶠ M : ℕ in atTop, (M : ℝ) ≠ 0 :=
      eventually_atTop.mpr ⟨1, fun M hM ↦ by exact_mod_cast (by omega : M ≠ 0)⟩
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp log_primorial_isEquivalent_id
  have h2 : Tendsto (fun M : ℕ ↦ Real.log (primorial (M + 1) : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
    have hsucc : Tendsto (fun M : ℕ ↦ Real.log (primorial (M + 1) : ℝ) / ((M + 1 : ℕ) : ℝ))
        atTop (𝓝 1) := h1.comp (tendsto_add_atTop_nat 1)
    have hratio : Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
      have heq : (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) / (M : ℝ)) =ᶠ[atTop]
          fun M : ℕ ↦ 1 + ((M : ℝ))⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        push_cast
        field_simp
      rw [Filter.tendsto_congr' heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hprod := hsucc.mul hratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hlo : Tendsto (fun k : ℕ ↦ Real.log (primorial (maxPrimorialLe k) : ℝ) /
      (maxPrimorialLe k : ℝ)) atTop (𝓝 1) :=
    h1.comp tendsto_maxPrimorialLe_atTop
  have hhi : Tendsto (fun k : ℕ ↦ Real.log (primorial (maxPrimorialLe k + 1) : ℝ) /
      (maxPrimorialLe k : ℝ)) atTop (𝓝 1) :=
    h2.comp tendsto_maxPrimorialLe_atTop
  have hsand : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (maxPrimorialLe k : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hk1 : 1 ≤ k := by omega
      have hM_pos : 0 < (maxPrimorialLe k : ℝ) := by
        exact_mod_cast (by omega : 0 < 2).trans_le (two_le_maxPrimorialLe hk)
      have hle_k : (primorial (maxPrimorialLe k) : ℝ) ≤ (k : ℝ) :=
        by exact_mod_cast primorial_maxPrimorialLe_le hk1
      have hlog_le : Real.log (primorial (maxPrimorialLe k) : ℝ) ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by exact_mod_cast primorial_pos _) hle_k
      exact div_le_div_of_nonneg_right hlog_le hM_pos.le
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hM_pos : 0 < (maxPrimorialLe k : ℝ) := by
        exact_mod_cast (by omega : 0 < 2).trans_le (two_le_maxPrimorialLe hk)
      have hlt_k : (k : ℝ) ≤ (primorial (maxPrimorialLe k + 1) : ℝ) :=
        by exact_mod_cast (lt_primorial_maxPrimorialLe_succ k).le
      have hlog_le : Real.log (k : ℝ) ≤ Real.log (primorial (maxPrimorialLe k + 1) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) hlt_k
      exact div_le_div_of_nonneg_right hlog_le hM_pos.le
  simpa only [inv_div, inv_one] using hsand.inv₀ one_ne_zero

/-- Asymptotic `π(maxPrimorialLe k) ~ log k / log (log k)`:
`((maxPrimorialLe k).primeCounting : ℝ) / (Real.log k / Real.log (Real.log k)) → 1`. -/
theorem tendsto_primeCounting_maxPrimorialLe_div :
    Tendsto (fun k : ℕ ↦ ((Nat.primeCounting (maxPrimorialLe k) : ℝ)) /
      (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) atTop (𝓝 1) := by
  have hpnt : Tendsto (fun M : ℕ ↦ (Nat.primeCounting M : ℝ) / ((M : ℝ) / Real.log (M : ℝ)))
      atTop (𝓝 1) := by
    have hcomp := Nat.tendsto_primeCounting_floor_div_div_log.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Nat.floor_natCast] using hcomp
  have hpnt_M := hpnt.comp tendsto_maxPrimorialLe_atTop
  have hM_div := tendsto_maxPrimorialLe_div_log
  have hlog_ratio :
      Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)) / Real.log (maxPrimorialLe k : ℝ))
        atTop (𝓝 1) := by
    have htend_log_k : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlog_diff :
        Tendsto (fun k : ℕ ↦ Real.log ((maxPrimorialLe k : ℝ) / Real.log (k : ℝ)))
          atTop (𝓝 0) := by
      simpa only [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hM_div
    have hdiv_zero :
        Tendsto (fun k : ℕ ↦
            Real.log ((maxPrimorialLe k : ℝ) / Real.log (k : ℝ)) / Real.log (Real.log (k : ℝ)))
          atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ (Real.log (Real.log (k : ℝ)))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp htend_log_k)
      simpa only [div_eq_mul_inv, mul_zero] using hlog_diff.mul hinv
    have hinv_ratio :
        Tendsto (fun k : ℕ ↦ Real.log (maxPrimorialLe k : ℝ) / Real.log (Real.log (k : ℝ)))
          atTop (𝓝 1) := by
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hdiv_zero
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 4] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk_gt_e : Real.exp 1 < (k : ℝ) := by
        have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        exact h1.trans (by exact_mod_cast (by omega : 3 < k))
      have hlog_k_gt1 : 1 < Real.log (k : ℝ) := by
        rw [Real.lt_log_iff_exp_lt hk_pos]
        exact hk_gt_e
      have hll_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlog_k_gt1
      have hM_pos : 0 < (maxPrimorialLe k : ℝ) := by
        exact_mod_cast (by omega : 0 < 2).trans_le (two_le_maxPrimorialLe (by omega))
      rw [Real.log_div hM_pos.ne' (by linarith)]
      field_simp [hll_pos.ne']
      ring
    simpa only [inv_div, inv_one] using hinv_ratio.inv₀ one_ne_zero
  have hprod := (hpnt_M.mul hM_div).mul hlog_ratio
  rw [one_mul, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_gt_e : Real.exp 1 < (k : ℝ) := by
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    exact h1.trans (by exact_mod_cast (by omega : 3 < k))
  have hlog_k_gt1 : 1 < Real.log (k : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hk_pos]
    exact hk_gt_e
  have hlog_k_pos : 0 < Real.log (k : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlog_k_gt1
  have hM2 : 2 ≤ maxPrimorialLe k := two_le_maxPrimorialLe (by omega)
  have hM_pos : 0 < (maxPrimorialLe k : ℝ) := by exact_mod_cast (by omega : 0 < maxPrimorialLe k)
  have hlogM_pos : 0 < Real.log (maxPrimorialLe k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < maxPrimorialLe k))
  dsimp only [Function.comp_def]
  field_simp [hlog_k_pos.ne', hll_pos.ne', hM_pos.ne', hlogM_pos.ne']

/-- Lower bound for the total multiplicity sum: if `k ≥ 1` and `n + 1, ..., n + k` all have
`D` divisors, then `∑_{i=1}^k Ω(n + i) ≥ k * π(maxPrimorialLe k)`. -/
theorem cardFactors_sum_ge_mul_primeCounting {n k D : ℕ} (hk : 1 ≤ k)
    (heq : ∀ i ∈ Finset.Icc 1 k, (n + i).divisors.card = D) :
    k * Nat.primeCounting (maxPrimorialLe k) ≤ ∑ i ∈ Finset.Icc 1 k, Ω (n + i) := by
  set M := maxPrimorialLe k
  have hM_le : primorial M ≤ k := primorial_maxPrimorialLe_le hk
  have hM_pos : 0 < primorial M := primorial_pos M
  obtain ⟨m, hm, hm_dvd⟩ : ∃ m ∈ Finset.Icc 1 k, primorial M ∣ n + m := by
    by_cases hr : (n + 1) % primorial M = 0
    · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, Nat.dvd_of_mod_eq_zero hr⟩
    · have hlt : (n + 1) % primorial M < primorial M := Nat.mod_lt _ hM_pos
      have hr_pos : 1 ≤ (n + 1) % primorial M := Nat.pos_of_ne_zero hr
      refine ⟨1 + (primorial M - (n + 1) % primorial M),
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      refine Nat.dvd_of_mod_eq_zero ?_
      have heq_add : n + (1 + (primorial M - (n + 1) % primorial M)) =
          (n + 1) + (primorial M - (n + 1) % primorial M) := by omega
      rw [heq_add, Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : primorial M - (n + 1) % primorial M < primorial M)]
      have hsum : (n + 1) % primorial M + (primorial M - (n + 1) % primorial M) = primorial M := by
        omega
      rw [hsum, Nat.mod_self]
  have hω_prim : ω (primorial M) = Nat.primeCounting M := by
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, primeFactors_primorial,
      Nat.primesLE_card_eq_primeCounting]
  have hD_ge : 2 ^ Nat.primeCounting M ≤ D := by
    rw [← heq m hm, ← hω_prim]
    have hm_pos : 1 ≤ n + m := by rw [Finset.mem_Icc] at hm; omega
    have hpow_le : 2 ^ ω (primorial M) ≤ (primorial M).divisors.card :=
      two_pow_cardDistinctFactors_le_divisors_card hM_pos
    have hdvd_card : (primorial M).divisors.card ≤ (n + m).divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hm_dvd)
    exact hpow_le.trans hdvd_card
  have hterm : ∀ i ∈ Finset.Icc 1 k, Nat.primeCounting M ≤ Ω (n + i) := by
    intro i hi
    have hi_pos : 1 ≤ n + i := by rw [Finset.mem_Icc] at hi; omega
    have hpow_le : 2 ^ Nat.primeCounting M ≤ 2 ^ Ω (n + i) := by
      calc 2 ^ Nat.primeCounting M ≤ D := hD_ge
        _ = (n + i).divisors.card := (heq i hi).symm
        _ ≤ 2 ^ Ω (n + i) := divisors_card_le_two_pow_cardFactors hi_pos
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
  calc k * Nat.primeCounting M
      = ∑ _ ∈ Finset.Icc 1 k, Nat.primeCounting M := by simp
    _ ≤ ∑ i ∈ Finset.Icc 1 k, Ω (n + i) := Finset.sum_le_sum hterm

private lemma cardFactors_large_primes_le {m k N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (hk : 2 ≤ k) :
    ((∑ p ∈ m.primeFactors with k < p, padicValNat p m : ℕ) : ℝ) ≤
      Real.log (N : ℝ) / Real.log (k : ℝ) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hm0 : m ≠ 0 := by omega
  have hpow_le : k ^ (∑ p ∈ m.primeFactors with k < p, padicValNat p m) ≤ m := by
    calc k ^ (∑ p ∈ m.primeFactors with k < p, padicValNat p m)
        = ∏ p ∈ m.primeFactors with k < p, k ^ padicValNat p m := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ p ∈ m.primeFactors with k < p, p ^ padicValNat p m := by
          gcongr with p hp
          exact (Finset.mem_filter.mp hp).2.le
      _ ≤ ∏ p ∈ m.primeFactors, p ^ padicValNat p m := by
          refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ ↦ ?_
          have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
          exact Nat.one_le_pow _ _ hp_pos
      _ = m := by
          calc ∏ p ∈ m.primeFactors, p ^ padicValNat p m
              = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
                refine Finset.prod_congr rfl fun p hp ↦ ?_
                rw [padicValNat_eq_factorization' (Nat.prime_of_mem_primeFactors hp) hm0]
            _ = m.factorization.prod (· ^ ·) := by rw [Finsupp.prod, Nat.support_factorization]
            _ = m := Nat.prod_factorization_pow_eq_self hm0
  rw [le_div_iff₀ hlogk_pos]
  have hcast : ((k ^ (∑ p ∈ m.primeFactors with k < p, padicValNat p m) : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hpow_le.trans hmN
  have hlog := Real.log_le_log (by positivity) hcast
  rwa [Nat.cast_pow, Real.log_pow] at hlog

/-- Explicit upper bound on the total prime-factor multiplicity sum: for `2 ≤ k` and
`n + 1, ..., n + k ≤ N`,
`∑_{i=1}^k Ω(n + i) ≤ k * log N / log k + ∑_{p ≤ k} (log N / log p + k / (p - 1))`. -/
theorem sum_cardFactors_le_explicit {n k N : ℕ} (hk : 2 ≤ k)
    (hle : ∀ i ∈ Finset.Icc 1 k, n + i ≤ N) :
    ((∑ i ∈ Finset.Icc 1 k, Ω (n + i) : ℕ) : ℝ) ≤
      (k : ℝ) * Real.log (N : ℝ) / Real.log (k : ℝ) +
        ∑ p ∈ Nat.primesLE k, (Real.log (N : ℝ) / Real.log (p : ℝ) + (k : ℝ) / ((p : ℝ) - 1)) := by
  have hk1 : 1 ≤ k := by omega
  have hsplit : ∀ i ∈ Finset.Icc 1 k, Ω (n + i) =
      (∑ p ∈ (n + i).primeFactors with k < p, padicValNat p (n + i)) +
        ∑ p ∈ Nat.primesLE k, padicValNat p (n + i) := by
    intro i hi
    have hi_pos : 1 ≤ n + i := by rw [Finset.mem_Icc] at hi; omega
    rw [cardFactors_eq_sum_primeFactors_padicValNat hi_pos]
    have hpart := (Finset.sum_filter_add_sum_filter_not (n + i).primeFactors (fun p ↦ k < p)
      (fun p ↦ padicValNat p (n + i))).symm
    rw [hpart]
    congr 1
    have hsub : ((n + i).primeFactors.filter fun p ↦ ¬ k < p) ⊆ Nat.primesLE k := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_of_mem_primeFactors hp.1⟩
    exact Finset.sum_subset (f := fun p ↦ padicValNat p (n + i)) hsub fun p hp hnot ↦ by
      have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
      have hndvd : ¬ p ∣ n + i := fun hdvd ↦ by
        have hmem : p ∈ (n + i).primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, by omega⟩
        have hpk : p ≤ k := Nat.le_of_mem_primesLE hp
        exact hnot (Finset.mem_filter.mpr ⟨hmem, by omega⟩)
      exact (Nat.padicValNat_def (p := p) (n := n + i)).symm ▸
        (multiplicity_eq_zero_of_not_dvd hndvd : multiplicity p (n + i) = 0)
  have hsum_eq : ∑ i ∈ Finset.Icc 1 k, Ω (n + i) =
      (∑ i ∈ Finset.Icc 1 k, ∑ p ∈ (n + i).primeFactors with k < p, padicValNat p (n + i)) +
        ∑ p ∈ Nat.primesLE k, ∑ i ∈ Finset.Icc 1 k, padicValNat p (n + i) := by
    calc ∑ i ∈ Finset.Icc 1 k, Ω (n + i)
        = ∑ i ∈ Finset.Icc 1 k,
            ((∑ p ∈ (n + i).primeFactors with k < p, padicValNat p (n + i)) +
              ∑ p ∈ Nat.primesLE k, padicValNat p (n + i)) := Finset.sum_congr rfl hsplit
      _ = (∑ i ∈ Finset.Icc 1 k, ∑ p ∈ (n + i).primeFactors with k < p, padicValNat p (n + i)) +
            ∑ i ∈ Finset.Icc 1 k, ∑ p ∈ Nat.primesLE k, padicValNat p (n + i) :=
          Finset.sum_add_distrib
      _ = _ := by rw [Finset.sum_comm]
  have hbig_le : ((∑ i ∈ Finset.Icc 1 k,
        ∑ p ∈ (n + i).primeFactors with k < p, padicValNat p (n + i) : ℕ) : ℝ) ≤
      (k : ℝ) * Real.log (N : ℝ) / Real.log (k : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ i ∈ Finset.Icc 1 k,
          ((∑ p ∈ (n + i).primeFactors with k < p, padicValNat p (n + i) : ℕ) : ℝ)
        ≤ ∑ _ ∈ Finset.Icc 1 k, Real.log (N : ℝ) / Real.log (k : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_pos : 1 ≤ n + i := by rw [Finset.mem_Icc] at hi; omega
          exact cardFactors_large_primes_le hi_pos (hle i hi) hk
      _ = (k : ℝ) * Real.log (N : ℝ) / Real.log (k : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
          ring
  have hsmall_le : ((∑ p ∈ Nat.primesLE k, ∑ i ∈ Finset.Icc 1 k, padicValNat p (n + i) : ℕ) : ℝ) ≤
      ∑ p ∈ Nat.primesLE k, (Real.log (N : ℝ) / Real.log (p : ℝ) + (k : ℝ) / ((p : ℝ) - 1)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    exact (sum_Icc_padicValNat_lt (Nat.prime_of_mem_primesLE hp) hk1 hle).le
  rw [hsum_eq, Nat.cast_add]
  exact add_le_add hbig_le hsmall_le

/-- Explicit upper bound on `log (longestEqualDivisorsRun N)`:
for every `ε > 0`, eventually `log ℓ_N ≤ sqrt ((1 / 2 + ε) * log N * log (log N))`. -/
theorem log_longestEqualDivisorsRun_le_sqrt_explicit :
    ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      Real.log (longestEqualDivisorsRun N : ℝ) ≤
        Real.sqrt ((1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
  intro ε hε
  obtain ⟨c_elem, hc_elem, N_elem, hN_elem4, helem⟩ :=
    log_longestEqualDivisorsRun_le_sqrt_elementary
  have h_inv_log_o := sum_primesLE_inv_log_isLittleO
  have h_one_div_pred := sum_primesLE_one_div_pred_isBigO
  have h_pi_tend := tendsto_primeCounting_maxPrimorialLe_div
  let δ : ℝ := min (1 / 8) (ε / (12 * (1 + ε)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_eighth : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (12 * (1 + ε)) := min_le_right _ _
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hk_pred_o : (fun k : ℕ ↦ ∑ p ∈ Nat.primesLE k, ((p : ℝ) - 1)⁻¹) =o[atTop]
      fun k : ℕ ↦ Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by
    have htend_log_k : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlog_ll : (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) =o[atTop]
        fun k : ℕ ↦ Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by
      refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [eventually_ge_atTop 16] with k hk h0
        have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hlogk_ge : Real.exp 1 ≤ Real.log (k : ℝ) := by
          rw [← Real.log_exp (Real.exp 1)]
          exact Real.log_le_log (Real.exp_pos _) (exp_exp_one_le_sixteen.trans hk16)
        have hll_pos : 0 < Real.log (Real.log (k : ℝ)) := by
          have h1 : 1 ≤ Real.log (Real.log (k : ℝ)) := by
            rw [← Real.log_exp 1]
            exact Real.log_le_log (Real.exp_pos 1) hlogk_ge
          linarith
        have hlogk_pos : 0 < Real.log (k : ℝ) := (Real.exp_pos 1).trans_le hlogk_ge
        linarith [div_pos hlogk_pos hll_pos]
      · have hlim : Tendsto (fun k : ℕ ↦ (Real.log (Real.log (k : ℝ))) ^ 2 / Real.log (k : ℝ))
            atTop (𝓝 0) := by
          have hdiv : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
            simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
          exact hdiv.comp htend_log_k
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop 16] with k hk
        have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
        have hll_pos : 0 < Real.log (Real.log (k : ℝ)) := by
          have hlogk_ge : Real.exp 1 ≤ Real.log (k : ℝ) := by
            rw [← Real.log_exp (Real.exp 1)]
            exact Real.log_le_log (Real.exp_pos _) (exp_exp_one_le_sixteen.trans hk16)
          have h1 : 1 ≤ Real.log (Real.log (k : ℝ)) := by
            rw [← Real.log_exp 1]
            exact Real.log_le_log (Real.exp_pos 1) hlogk_ge
          linarith
        field_simp [hlogk_pos.ne', hll_pos.ne']
    exact sum_primesLE_one_div_pred_isBigO.trans_isLittleO hlog_ll
  have hk_conds : ∀ᶠ k : ℕ in atTop,
      16 ≤ k ∧
      (1 - δ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) ≤
        (Nat.primeCounting (maxPrimorialLe k) : ℝ) ∧
      ∑ p ∈ Nat.primesLE k, (Real.log (p : ℝ))⁻¹ ≤ δ * ((k : ℝ) / Real.log (k : ℝ)) ∧
      ∑ p ∈ Nat.primesLE k, ((p : ℝ) - 1)⁻¹ ≤
        δ * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by
    have hpi_ev : ∀ᶠ k : ℕ in atTop,
        (1 - δ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) ≤
          (Nat.primeCounting (maxPrimorialLe k) : ℝ) := by
      have hdist : ∀ᶠ k : ℕ in atTop,
          dist ((Nat.primeCounting (maxPrimorialLe k) : ℝ) /
            (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) 1 < δ :=
        Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp h_pi_tend) δ hδ_pos)
      filter_upwards [hdist, eventually_ge_atTop 16] with k hk_dist hk16
      have hk_r : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
      have hlogk_ge : Real.exp 1 ≤ Real.log (k : ℝ) := by
        rw [← Real.log_exp (Real.exp 1)]
        exact Real.log_le_log (Real.exp_pos _) (exp_exp_one_le_sixteen.trans hk_r)
      have hll_ge1 : 1 ≤ Real.log (Real.log (k : ℝ)) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hlogk_ge
      have hden_pos : 0 < Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) :=
        div_pos ((Real.exp_pos 1).trans_le hlogk_ge) (by linarith)
      rw [Real.dist_eq, abs_lt] at hk_dist
      have hdiv := (lt_div_iff₀ hden_pos).mp (by linarith : 1 - δ <
        (Nat.primeCounting (maxPrimorialLe k) : ℝ) /
          (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))))
      exact hdiv.le
    have hinv_ev : ∀ᶠ k : ℕ in atTop,
        ∑ p ∈ Nat.primesLE k, (Real.log (p : ℝ))⁻¹ ≤ δ * ((k : ℝ) / Real.log (k : ℝ)) := by
      filter_upwards [h_inv_log_o.bound hδ_pos, eventually_ge_atTop 16] with k hk hk16
      have hk_r : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
      have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
      have hsum_nn : 0 ≤ ∑ p ∈ Nat.primesLE k, (Real.log (p : ℝ))⁻¹ := by
        refine Finset.sum_nonneg fun p hp ↦ ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        positivity
      rw [Real.norm_of_nonneg hsum_nn, Real.norm_of_nonneg (div_nonneg (by linarith) hlogk_pos.le)]
        at hk
      exact hk
    have hpred_ev : ∀ᶠ k : ℕ in atTop,
        ∑ p ∈ Nat.primesLE k, ((p : ℝ) - 1)⁻¹ ≤
          δ * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by
      filter_upwards [hk_pred_o.bound hδ_pos, eventually_ge_atTop 16] with k hk hk16
      have hk_r : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
      have hlogk_ge : Real.exp 1 ≤ Real.log (k : ℝ) := by
        rw [← Real.log_exp (Real.exp 1)]
        exact Real.log_le_log (Real.exp_pos _) (exp_exp_one_le_sixteen.trans hk_r)
      have hll_pos : 0 < Real.log (Real.log (k : ℝ)) := by
        have h1 : 1 ≤ Real.log (Real.log (k : ℝ)) := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) hlogk_ge
        linarith
      have hsum_nn : 0 ≤ ∑ p ∈ Nat.primesLE k, ((p : ℝ) - 1)⁻¹ := by
        refine Finset.sum_nonneg fun p hp ↦ ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        exact inv_nonneg.mpr (by linarith)
      rw [Real.norm_of_nonneg hsum_nn,
        Real.norm_of_nonneg (div_nonneg ((Real.exp_pos 1).trans_le hlogk_ge).le hll_pos.le)] at hk
      exact hk
    filter_upwards [eventually_ge_atTop 16, hpi_ev, hinv_ev, hpred_ev] with k h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [Filter.eventually_atTop] at hk_conds
  obtain ⟨K₀, hK₀⟩ := hk_conds
  have htend_N : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htend_logN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_N
  have htend_llN : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_logN
  have hN_ev : ∀ᶠ N : ℕ in atTop,
      N_elem ≤ N ∧ 1 < Real.log (Real.log (N : ℝ)) ∧
      Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ∧
      (K₀ : ℝ) ≤
        Real.exp (Real.sqrt ((1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ∧
      Real.log (c_elem * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ≤
        (1 / 2 + δ) * Real.log (Real.log (N : ℝ)) := by
    have hlog_elem_bound : ∀ᶠ N : ℕ in atTop,
        Real.log (c_elem * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ≤
          (1 / 2 + δ) * Real.log (Real.log (N : ℝ)) := by
      have h_lll_o : (fun N : ℕ ↦ Real.log (Real.log (Real.log (N : ℝ)))) =o[atTop]
          fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) := by
        have hbase : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x := by
          have hlim : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
            simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          exact Asymptotics.isLittleO_of_tendsto'
            (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx h0 ↦ absurd h0 hx.ne') hlim
        exact hbase.comp_tendsto htend_llN
      have hconst_o : (fun _N : ℕ ↦ Real.log c_elem) =o[atTop]
          fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) :=
        (Asymptotics.isLittleO_const_id_atTop (Real.log c_elem)).comp_tendsto htend_llN
      have hsum_o := hconst_o.add (h_lll_o.const_mul_left (1 / 2))
      filter_upwards [hsum_o.bound hδ_pos,
        htend_logN.eventually_gt_atTop 1, htend_llN.eventually_gt_atTop 1]
        with N hbd hlogN hllN
      have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := zero_lt_one.trans hllN
      have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans hlogN
      have h1 : Real.log c_elem + (1 / 2) * Real.log (Real.log (Real.log (N : ℝ))) ≤
          δ * Real.log (Real.log (N : ℝ)) := by
        have hnorm : ‖Real.log c_elem + (1 / 2) * Real.log (Real.log (Real.log (N : ℝ)))‖ ≤
            δ * Real.log (Real.log (N : ℝ)) := by
          simpa [Real.norm_of_nonneg hll_pos.le] using hbd
        exact (le_abs_self _).trans hnorm
      have hlog_eq :
          Real.log (c_elem * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) =
            Real.log c_elem +
              (1 / 2) * (Real.log (Real.log (N : ℝ)) + Real.log (Real.log (Real.log (N : ℝ)))) := by
        have hsqrt_pos : 0 < Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
          Real.sqrt_pos.mpr (mul_pos hlogN_pos hll_pos)
        rw [Real.log_mul hc_elem.ne' hsqrt_pos.ne', Real.sqrt_eq_rpow,
          Real.log_rpow (mul_pos hlogN_pos hll_pos), Real.log_mul hlogN_pos.ne' hll_pos.ne']
      linarith
    have hexp_big : ∀ᶠ N : ℕ in atTop, (K₀ : ℝ) ≤
        Real.exp (Real.sqrt ((1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) := by
      have htend_rhs : Tendsto (fun N : ℕ ↦
          Real.sqrt ((1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))
          atTop atTop := by
        have h1 : Tendsto
            (fun N : ℕ ↦ (1 / 2 + ε) * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))
            atTop atTop :=
          Tendsto.const_mul_atTop (by positivity) (htend_logN.atTop_mul_atTop₀ htend_llN)
        refine (Real.tendsto_sqrt_atTop.comp h1).congr fun N ↦ ?_
        change Real.sqrt ((1 / 2 + ε) * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) =
          Real.sqrt ((1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))
        rw [mul_assoc]
      filter_upwards [htend_rhs.eventually_ge_atTop (Real.log (max (K₀ : ℝ) 1))] with N hN
      have hK_pos : 0 < max (K₀ : ℝ) 1 := by positivity
      calc (K₀ : ℝ) ≤ max (K₀ : ℝ) 1 := le_max_left _ _
        _ = Real.exp (Real.log (max (K₀ : ℝ) 1)) := (Real.exp_log hK_pos).symm
        _ ≤ Real.exp (Real.sqrt ((1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) :=
            Real.exp_le_exp.mpr hN
    filter_upwards [eventually_ge_atTop N_elem, htend_llN.eventually_gt_atTop 1,
      htend_logN.eventually_gt_atTop 0, hexp_big, hlog_elem_bound]
      with N hN_el hllN hlogN hexp hlem
    exact ⟨hN_el, hllN, Real.log_le_self hlogN.le, hexp, hlem⟩
  rw [Filter.eventually_atTop] at hN_ev
  obtain ⟨N₀, hN₀⟩ := hN_ev
  refine ⟨max N₀ 4, le_max_right _ _, fun N hN ↦ ?_⟩
  obtain ⟨hN_elem, hllN_gt1, hllN_le_logN, hexp_K0, hlog_elem_bd⟩ :=
    hN₀ N ((le_max_left N₀ 4).trans hN)
  by_contra! hgt
  set k := longestEqualDivisorsRun N
  have hlogk_gt : Real.sqrt ((1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) <
      Real.log (k : ℝ) := hgt
  have hk_gt_exp :
      Real.exp (Real.sqrt ((1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) <
      (k : ℝ) := by
    by_cases hk0 : k = 0
    · simp only [hk0, Nat.cast_zero, Real.log_zero] at hlogk_gt
      have hnn : 0 ≤ Real.sqrt ((1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
        Real.sqrt_nonneg _
      linarith
    · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      rw [← Real.exp_log hk_pos, Real.exp_lt_exp]
      exact hlogk_gt
  have hk_ge_K0 : K₀ ≤ k := by
    have hk_r : (K₀ : ℝ) ≤ (k : ℝ) := hexp_K0.trans hk_gt_exp.le
    exact_mod_cast hk_r
  obtain ⟨hk16, hpi_lo, hinv_bd, hpred_bd⟩ := hK₀ k hk_ge_K0
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk1
  have hk_r16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
  have hlogk_ge_e : Real.exp 1 ≤ Real.log (k : ℝ) := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_le_log (Real.exp_pos _) (exp_exp_one_le_sixteen.trans hk_r16)
  have hlogk_pos : 0 < Real.log (k : ℝ) := (Real.exp_pos 1).trans_le hlogk_ge_e
  have hllk_ge1 : 1 ≤ Real.log (Real.log (k : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hlogk_ge_e
  have hllk_pos : 0 < Real.log (Real.log (k : ℝ)) := zero_lt_one.trans_le hllk_ge1
  have hlogN_pos : 0 < Real.log (N : ℝ) := (zero_lt_one.trans hllN_gt1).trans_le hllN_le_logN
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := zero_lt_one.trans hllN_gt1
  obtain ⟨n, hlt, heq⟩ := exists_consecutive_eq_divisors_card (N := N)
  have hle_N : ∀ i ∈ Finset.Icc 1 k, n + i ≤ N := fun i hi ↦ (hlt i hi).le
  have h_lo : (k : ℝ) * (Nat.primeCounting (maxPrimorialLe k) : ℝ) ≤
      ((∑ i ∈ Finset.Icc 1 k, Ω (n + i) : ℕ) : ℝ) := by
    exact_mod_cast cardFactors_sum_ge_mul_primeCounting hk1
      (fun i hi ↦ heq i hi 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩))
  have h_hi := sum_cardFactors_le_explicit hk2 hle_N
  have h_sum_split : ∑ p ∈ Nat.primesLE k,
        (Real.log (N : ℝ) / Real.log (p : ℝ) + (k : ℝ) / ((p : ℝ) - 1)) =
      Real.log (N : ℝ) * (∑ p ∈ Nat.primesLE k, (Real.log (p : ℝ))⁻¹) +
        (k : ℝ) * (∑ p ∈ Nat.primesLE k, ((p : ℝ) - 1)⁻¹) := by
    simp only [div_eq_mul_inv, Finset.sum_add_distrib, Finset.mul_sum]
  have h_comb : (k : ℝ) * ((1 - δ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) ≤
      (k : ℝ) * Real.log (N : ℝ) / Real.log (k : ℝ) +
        Real.log (N : ℝ) * (δ * ((k : ℝ) / Real.log (k : ℝ))) +
        (k : ℝ) * (δ * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) := by
    calc (k : ℝ) * ((1 - δ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))))
        ≤ (k : ℝ) * (Nat.primeCounting (maxPrimorialLe k) : ℝ) :=
          mul_le_mul_of_nonneg_left hpi_lo hk_pos.le
      _ ≤ ((∑ i ∈ Finset.Icc 1 k, Ω (n + i) : ℕ) : ℝ) := h_lo
      _ ≤ (k : ℝ) * Real.log (N : ℝ) / Real.log (k : ℝ) +
            (Real.log (N : ℝ) * (∑ p ∈ Nat.primesLE k, (Real.log (p : ℝ))⁻¹) +
              (k : ℝ) * (∑ p ∈ Nat.primesLE k, ((p : ℝ) - 1)⁻¹)) := by
          rw [← h_sum_split]; exact h_hi
      _ ≤ (k : ℝ) * Real.log (N : ℝ) / Real.log (k : ℝ) +
            Real.log (N : ℝ) * (δ * ((k : ℝ) / Real.log (k : ℝ))) +
            (k : ℝ) * (δ * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) := by
          have h1 := mul_le_mul_of_nonneg_left hinv_bd hlogN_pos.le
          have h2 := mul_le_mul_of_nonneg_left hpred_bd hk_pos.le
          linarith
  have h_div_k : (1 - 2 * δ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) ≤
      (1 + δ) * (Real.log (N : ℝ) / Real.log (k : ℝ)) := by
    have hmul_eq : (k : ℝ) * ((1 - 2 * δ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) ≤
        (k : ℝ) * ((1 + δ) * (Real.log (N : ℝ) / Real.log (k : ℝ))) := by
      have hl : (k : ℝ) * ((1 - 2 * δ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) =
          (k : ℝ) * ((1 - δ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) -
            (k : ℝ) * (δ * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) := by ring
      have hr : (k : ℝ) * ((1 + δ) * (Real.log (N : ℝ) / Real.log (k : ℝ))) =
          (k : ℝ) * Real.log (N : ℝ) / Real.log (k : ℝ) +
            Real.log (N : ℝ) * (δ * ((k : ℝ) / Real.log (k : ℝ))) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul_eq hk_pos
  have h_sq_le : (1 - 2 * δ) * (Real.log (k : ℝ)) ^ 2 ≤
      (1 + δ) * Real.log (N : ℝ) * Real.log (Real.log (k : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_div_k hlogk_pos.le) hllk_pos.le
    have hlhs :
        Real.log (k : ℝ) * ((1 - 2 * δ) * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) *
          Real.log (Real.log (k : ℝ)) = (1 - 2 * δ) * (Real.log (k : ℝ)) ^ 2 := by
      field_simp [hllk_pos.ne']
    have hrhs : Real.log (k : ℝ) * ((1 + δ) * (Real.log (N : ℝ) / Real.log (k : ℝ))) *
        Real.log (Real.log (k : ℝ)) = (1 + δ) * Real.log (N : ℝ) * Real.log (Real.log (k : ℝ)) := by
      field_simp [hlogk_pos.ne']
    linarith
  have h_llk_le : Real.log (Real.log (k : ℝ)) ≤ (1 / 2 + δ) * Real.log (Real.log (N : ℝ)) := by
    have hk_elem := helem N hN_elem
    have hlogk_le_elem : Real.log (k : ℝ) ≤
        c_elem * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := hk_elem
    have h1 := Real.log_le_log hlogk_pos hlogk_le_elem
    exact h1.trans hlog_elem_bd
  have h_chain : (1 - 2 * δ) * (Real.log (k : ℝ)) ^ 2 ≤
      (1 + δ) * (1 / 2 + δ) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
    calc (1 - 2 * δ) * (Real.log (k : ℝ)) ^ 2
        ≤ (1 + δ) * Real.log (N : ℝ) * Real.log (Real.log (k : ℝ)) := h_sq_le
      _ ≤ (1 + δ) * Real.log (N : ℝ) * ((1 / 2 + δ) * Real.log (Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left h_llk_le (by positivity)
      _ = (1 + δ) * (1 / 2 + δ) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by ring
  have h_const_le : (1 + δ) * (1 / 2 + δ) / (1 - 2 * δ) ≤ 1 / 2 + ε := by
    have h1m2 : 0 < 1 - 2 * δ := by linarith
    rw [div_le_iff₀ h1m2]
    have hδ_sq : δ ^ 2 ≤ (1 / 8) * δ := by nlinarith
    have hδ1 : δ * (12 * (1 + ε)) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < 12 * (1 + ε))).mp hδ_le_eps
    nlinarith
  have h_logk_sq_gt :
      (1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) < (Real.log (k : ℝ)) ^ 2 := by
    have hsqrt_sq :
        (Real.sqrt ((1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ^ 2 =
          (1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) :=
      Real.sq_sqrt (by positivity)
    rw [← hsqrt_sq]
    exact sq_lt_sq' (by linarith [Real.sqrt_nonneg ((1 / 2 + ε) * Real.log (N : ℝ) *
      Real.log (Real.log (N : ℝ)))]) hlogk_gt
  have h_final_prod : (1 - 2 * δ) * (Real.log (k : ℝ)) ^ 2 ≤
      (1 - 2 * δ) * ((1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
    calc (1 - 2 * δ) * (Real.log (k : ℝ)) ^ 2
        ≤ (1 + δ) * (1 / 2 + δ) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := h_chain
      _ ≤ (1 - 2 * δ) * (1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
          have hmul : (1 + δ) * (1 / 2 + δ) ≤ (1 - 2 * δ) * (1 / 2 + ε) := by
            have h1m2 : 0 < 1 - 2 * δ := by linarith
            rw [mul_comm (1 - 2 * δ)]
            exact (div_le_iff₀ h1m2).mp h_const_le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmul hlogN_pos.le) hllN_pos.le
      _ = (1 - 2 * δ) * ((1 / 2 + ε) * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by ring
  have h1m2 : 0 < 1 - 2 * δ := by linarith
  have h_cancel := le_of_mul_le_mul_left h_final_prod h1m2
  linarith

end Papers.arxiv_2301_04464
