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

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
public import PaperLib.NumberTheory.Jacobsthal.BrunBound
public import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2301_04464.Basic
public import Papers.arxiv_2301_04464.Elementary

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jacobsthal–Brun Sieve Bound for Runs of Consecutive Equal-Divisor Integers

This module formalizes Section 4 of Vlad-Titus Spătaru, "Runs of Consecutive Integers Having the
Same Number of Divisors" (`main.tex`), establishing:
- Lemma 5 (`sum_primesLE_id_sub_isBigO`, `sum_primesLE_id_isEquivalent`):
  $\sum_{p \le n} p = \frac{n^2}{2 \log n} + O\left(\frac{n^2}{(\log n)^2}\right) \sim
  \frac{n^2}{2 \log n}$;
- Lemma 6 (`cardFactors_divisors_card_weighted_le`): for every positive integer $n \ge 2$ with
  smallest prime divisor $p_{\min} = \mathrm{Nat.minFac}\, n$,
  $\frac{\log n}{\log p_{\min}} \ge \sum_p (p - 1) v_p(d(n))$;
- Brun's sieve bound for the Jacobsthal function along primorials $M\#$
  (`maxJacobsthalPrimorialLe`, `jacobsthal_primorial_maxJacobsthalPrimorialLe_le`,
  `lt_jacobsthal_primorial_maxJacobsthalPrimorialLe_succ`, `exists_consecutive_minFac_gt`) via
  `Nat.jacobsthal_primorial_le_mul_primeCounting_pow`;
- Theorem 2 (`log_longestEqualDivisorsRun_le_cbrt`, `log_longestEqualDivisorsRun_isBigO_cbrt`):
  $\log \ell_N \ll (\log N \cdot \log\log N)^{1/3}$.

## Main declarations

- `sum_primesLE_id_sub_isBigO`, `sum_primesLE_id_isEquivalent`: Lemma 5, Abel summation
  asymptotic for $\sum_{p \le n} p$.
- `cardFactors_divisors_card_weighted_le`: Lemma 6,
  `∑ p ∈ n.divisors.card.primeFactors, (p - 1) * padicValNat p n.divisors.card ≤ log n / log p_min`.
- `maxJacobsthalPrimorialLe`, `jacobsthal_primorial_maxJacobsthalPrimorialLe_le`,
  `lt_jacobsthal_primorial_maxJacobsthalPrimorialLe_succ`, `exists_consecutive_minFac_gt`:
  maximal $M$ with $j(M\#) \le k$ and Brun–Jacobsthal lower bound $\log p_{\min}(n + i) \gg \log k$.
- `log_longestEqualDivisorsRun_le_cbrt`, `log_longestEqualDivisorsRun_isBigO_cbrt`:
  Theorem 2, $\log \ell_N \ll \sqrt[3]{\log N \cdot \log\log N}$.

## Source correspondence

`main.tex` (Section 4, ):
- : `sum_primesLE_id_sub_isBigO`, `sum_primesLE_id_isEquivalent`
- , , : `cardFactors_divisors_card_weighted_le`
- Jacobsthal–Brun bound (`\cite{ER2}`): `maxJacobsthalPrimorialLe`,
  `exists_consecutive_minFac_gt`
-  (`eg:9` / Eq. (9)): `log_longestEqualDivisorsRun_le_cbrt`,
  `log_longestEqualDivisorsRun_isBigO_cbrt`

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega Topology Asymptotics

namespace Papers.arxiv_2301_04464

/-! ### Lemma 5 (`lem:5`): Asymptotic for `∑_{p ≤ n} p` -/

private lemma abel_sum_primesLE_id {n : ℕ} (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (p : ℝ) =
      (Nat.primeCounting n : ℝ) * (n : ℝ) -
        ∫ t in (2 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let c : ℕ → ℝ := fun k ↦ if k.Prime then (1 : ℝ) else 0
  let f : ℝ → ℝ := id
  have hc0 : c 0 = 0 := by simp [c, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [c, Nat.not_prime_one]
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) (n : ℝ), DifferentiableAt ℝ f t :=
    fun _ _ ↦ differentiableAt_id
  have hf_deriv : ∀ t ∈ Set.Icc (2 : ℝ) (n : ℝ), deriv f t = 1 :=
    fun _ _ ↦ by simp [f]
  have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) (n : ℝ)) :=
    continuousOn_const.integrableOn_Icc.congr_fun
      (fun t ht ↦ (hf_deriv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 (n : ℝ) hf_diff hf_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊(n : ℝ)⌋₊, f k * c k = ∑ p ∈ Nat.primesLE n, (p : ℝ) := by
    rw [Nat.floor_natCast, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, f, id_eq]
    split_ifs <;> ring
  have hc_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    simp only [c, ← Finset.sum_filter, ← Nat.primesLE_eq_filter_Icc_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]
  have hm2 : ∑ k ∈ Finset.Icc 0 ⌊(2 : ℝ)⌋₊, c k * (f (2 : ℝ) - f k) = 0 := by
    rw [Nat.floor_ofNat]
    have hIcc2 : Finset.Icc 0 2 = {0, 1, 2} := by decide
    rw [hIcc2]
    simp [c, f, Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two]
  have hc_n : ∑ k ∈ Finset.Icc 0 ⌊(n : ℝ)⌋₊, c k = (Nat.primeCounting n : ℝ) := by
    rw [hc_sum, Nat.floor_natCast]
  have hint_eq : ∫ t in Set.Ioc (2 : ℝ) (n : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      ∫ t in (2 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    rw [intervalIntegral.integral_of_le hnR]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hf_deriv t (Set.Ioc_subset_Icc_self ht), one_mul, hc_sum]
  rw [hlhs, hc_n, hint_eq] at habel
  simpa [f, mul_comm] using habel

private lemma integral_div_log_eq {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, t / Real.log t =
      x ^ 2 / (2 * Real.log x) - 2 ^ 2 / (2 * Real.log 2) +
        (1 / 2) * ∫ t in (2 : ℝ)..x, t / (Real.log t) ^ 2 := by
  have hlog_cont : ∀ a b : ℝ, 2 ≤ a → a ≤ b → ∀ k : ℕ,
      IntervalIntegrable (fun t : ℝ ↦ t / (Real.log t) ^ k) volume a b := by
    intro a b ha hab k
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    intro t ht
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (continuousAt_id.div ((Real.continuousAt_log ht0).pow k)
      (pow_ne_zero k hlog0)).continuousWithinAt
  have h1 := hlog_cont 2 x le_rfl hx 1
  have h2 := hlog_cont 2 x le_rfl hx 2
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 * Real.log u))
        (t / Real.log t - (1 / 2) * (t / (Real.log t) ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hd_num : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      have hid := (hasDerivAt_id t).mul (hasDerivAt_id t)
      have h_eq : (fun u : ℝ ↦ u ^ 2) = id * id := funext fun u ↦ sq u
      rw [h_eq]
      convert hid using 1
      simp only [id_eq]
      ring
    have hd_den : HasDerivAt (fun u : ℝ ↦ 2 * Real.log u) (2 * t⁻¹) t :=
      (Real.hasDerivAt_log ht0).const_mul 2
    refine (hd_num.div hd_den (mul_ne_zero two_ne_zero hlog0)).congr_deriv ?_
    field_simp
  have h1' : IntervalIntegrable (fun t : ℝ ↦ t / Real.log t) volume 2 x := by
    simpa only [pow_one] using h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (h1'.sub (h2.const_mul (1 / 2)))
  rw [intervalIntegral.integral_sub h1' (h2.const_mul (1 / 2)),
    intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma exists_integral_div_log_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y →
      ∫ t in (2 : ℝ)..y, t / (Real.log t) ^ 2 ≤ C * y ^ 2 / (Real.log y) ^ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcont : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ t / (Real.log t) ^ 2) volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (continuousAt_id.div ((Real.continuousAt_log ht0).pow 2)
      (pow_ne_zero 2 hlog0)).continuousWithinAt
  set C : ℝ := 4 / (Real.log 2) ^ 2 + 4 + (Real.log 4) ^ 2 / (Real.log 2) ^ 2
  refine ⟨C, by positivity, fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  rcases le_or_gt 4 y with hy4 | hy4
  · have h2_sq : 2 ≤ Real.sqrt y := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq_y : Real.sqrt y ≤ y := by
      calc Real.sqrt y ≤ Real.sqrt (y * y) := Real.sqrt_le_sqrt (by nlinarith)
        _ = y := Real.sqrt_mul_self hy_pos.le
    have hlow : ∫ t in (2 : ℝ)..Real.sqrt y, t / (Real.log t) ^ 2 ≤
        y / (Real.log 2) ^ 2 := by
      have h1 : ∫ t in (2 : ℝ)..Real.sqrt y, t / (Real.log t) ^ 2 ≤
          ∫ _ in (2 : ℝ)..Real.sqrt y, Real.sqrt y / (Real.log 2) ^ 2 := by
        refine intervalIntegral.integral_mono_on h2_sq (hcont 2 (Real.sqrt y) le_rfl h2_sq)
          intervalIntegrable_const fun t ht ↦ ?_
        have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
        exact div_le_div₀ (Real.sqrt_nonneg y) ht.2 (sq_pos_of_pos hlog2_pos)
          (pow_le_pow_left₀ hlog2_pos.le hlogt 2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hsq_sq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
      calc ∫ t in (2 : ℝ)..Real.sqrt y, t / (Real.log t) ^ 2
          ≤ (Real.sqrt y - 2) * (Real.sqrt y / (Real.log 2) ^ 2) := h1
        _ ≤ Real.sqrt y * (Real.sqrt y / (Real.log 2) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (Real.sqrt y * Real.sqrt y) / (Real.log 2) ^ 2 := by ring
        _ = y / (Real.log 2) ^ 2 := by rw [hsq_sq]
    have hlog_sq : Real.log y / 2 ≤ Real.log (Real.sqrt y) := by
      rw [Real.log_sqrt hy_pos.le]
    have hhigh : ∫ t in Real.sqrt y..y, t / (Real.log t) ^ 2 ≤
        4 * y ^ 2 / (Real.log y) ^ 2 := by
      have h1 : ∫ t in Real.sqrt y..y, t / (Real.log t) ^ 2 ≤
          ∫ _ in Real.sqrt y..y, 4 * y / (Real.log y) ^ 2 := by
        refine intervalIntegral.integral_mono_on hsq_y (hcont (Real.sqrt y) y h2_sq hsq_y)
          intervalIntegrable_const fun t ht ↦ ?_
        have hlogt : Real.log y / 2 ≤ Real.log t :=
          hlog_sq.trans (Real.log_le_log (Real.sqrt_pos.mpr hy_pos) ht.1)
        have hsq_le : (Real.log y) ^ 2 / 4 ≤ (Real.log t) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hlogt 2
          linarith
        calc t / (Real.log t) ^ 2
            ≤ y / ((Real.log y) ^ 2 / 4) :=
              div_le_div₀ hy_pos.le ht.2 (by positivity) hsq_le
          _ = 4 * y / (Real.log y) ^ 2 := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      calc ∫ t in Real.sqrt y..y, t / (Real.log t) ^ 2
          ≤ (y - Real.sqrt y) * (4 * y / (Real.log y) ^ 2) := h1
        _ ≤ y * (4 * y / (Real.log y) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg y]) (by positivity)
        _ = 4 * y ^ 2 / (Real.log y) ^ 2 := by ring
    have hlogy_le : (Real.log y) ^ 2 ≤ 4 * y := by
      have h1 : Real.log y ≤ 2 * Real.sqrt y := by
        have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy_pos)
        have hlog_sq' : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy_pos.le
        linarith
      have h2 := pow_le_pow_left₀ hlogy_pos.le h1 2
      have hsq' : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy_pos.le
      calc (Real.log y) ^ 2 ≤ (2 * Real.sqrt y) ^ 2 := h2
        _ = 4 * (Real.sqrt y) ^ 2 := by ring
        _ = 4 * y := by rw [hsq']
    have hlow' : y / (Real.log 2) ^ 2 ≤ (4 / (Real.log 2) ^ 2) * y ^ 2 / (Real.log y) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlogy_pos)]
      calc (y / (Real.log 2) ^ 2) * (Real.log y) ^ 2
          ≤ (y / (Real.log 2) ^ 2) * (4 * y) := mul_le_mul_of_nonneg_left hlogy_le (by positivity)
        _ = (4 / (Real.log 2) ^ 2) * y ^ 2 := by ring
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont 2 (Real.sqrt y) le_rfl h2_sq) (hcont (Real.sqrt y) y h2_sq hsq_y)).symm
    have hextra : 0 ≤ ((Real.log 4) ^ 2 / (Real.log 2) ^ 2) * y ^ 2 / (Real.log y) ^ 2 := by
      positivity
    rw [hsplit]
    calc (∫ t in (2 : ℝ)..Real.sqrt y, t / (Real.log t) ^ 2) +
          ∫ t in Real.sqrt y..y, t / (Real.log t) ^ 2
        ≤ (4 / (Real.log 2) ^ 2) * y ^ 2 / (Real.log y) ^ 2 + 4 * y ^ 2 / (Real.log y) ^ 2 :=
          add_le_add (hlow.trans hlow') hhigh
      _ ≤ C * y ^ 2 / (Real.log y) ^ 2 := by
          have : C * y ^ 2 / (Real.log y) ^ 2 =
              (4 / (Real.log 2) ^ 2) * y ^ 2 / (Real.log y) ^ 2 +
                4 * y ^ 2 / (Real.log y) ^ 2 +
                ((Real.log 4) ^ 2 / (Real.log 2) ^ 2) * y ^ 2 / (Real.log y) ^ 2 := by
            dsimp only [C]; ring
          linarith
  · have h1 : ∫ t in (2 : ℝ)..y, t / (Real.log t) ^ 2 ≤
        ∫ _ in (2 : ℝ)..y, y / (Real.log 2) ^ 2 := by
      refine intervalIntegral.integral_mono_on hy (hcont 2 y le_rfl hy)
        intervalIntegrable_const fun t ht ↦ ?_
      have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
      exact div_le_div₀ hy_pos.le ht.2 (sq_pos_of_pos hlog2_pos)
        (pow_le_pow_left₀ hlog2_pos.le hlogt 2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 : ∫ t in (2 : ℝ)..y, t / (Real.log t) ^ 2 ≤ y ^ 2 / (Real.log 2) ^ 2 := by
      calc ∫ t in (2 : ℝ)..y, t / (Real.log t) ^ 2
          ≤ (y - 2) * (y / (Real.log 2) ^ 2) := h1
        _ ≤ y * (y / (Real.log 2) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = y ^ 2 / (Real.log 2) ^ 2 := by ring
    have hlog_le : (Real.log y) ^ 2 ≤ (Real.log 4) ^ 2 :=
      pow_le_pow_left₀ hlogy_pos.le (Real.log_le_log hy_pos hy4.le) 2
    have h3 : y ^ 2 / (Real.log 2) ^ 2 ≤
        ((Real.log 4) ^ 2 / (Real.log 2) ^ 2) * y ^ 2 / (Real.log y) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlogy_pos)]
      calc (y ^ 2 / (Real.log 2) ^ 2) * (Real.log y) ^ 2
          ≤ (y ^ 2 / (Real.log 2) ^ 2) * (Real.log 4) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = ((Real.log 4) ^ 2 / (Real.log 2) ^ 2) * y ^ 2 := by ring
    have hextra : 0 ≤ (4 / (Real.log 2) ^ 2 + 4) * y ^ 2 / (Real.log y) ^ 2 := by positivity
    calc ∫ t in (2 : ℝ)..y, t / (Real.log t) ^ 2
        ≤ y ^ 2 / (Real.log 2) ^ 2 := h2
      _ ≤ ((Real.log 4) ^ 2 / (Real.log 2) ^ 2) * y ^ 2 / (Real.log y) ^ 2 := h3
      _ ≤ C * y ^ 2 / (Real.log y) ^ 2 := by
          have : C * y ^ 2 / (Real.log y) ^ 2 =
              (4 / (Real.log 2) ^ 2 + 4) * y ^ 2 / (Real.log y) ^ 2 +
                ((Real.log 4) ^ 2 / (Real.log 2) ^ 2) * y ^ 2 / (Real.log y) ^ 2 := by
            dsimp only [C]; ring
          linarith

/-- Asymptotic expansion for the sum of primes up to `n`:
`∑_{p ≤ n} p - n^2 / (2 * log n) = O(n^2 / (log n)^2)`. -/
theorem sum_primesLE_id_sub_isBigO :
    (fun n : ℕ ↦ ∑ p ∈ Nat.primesLE n, (p : ℝ) - (n : ℝ) ^ 2 / (2 * Real.log (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨Cpi, hCpi, hpi⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  obtain ⟨Csq, hCsq, hsq⟩ := exists_integral_div_log_sq_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := Cpi + Cpi * Csq + (1 / 2) * Csq + (2 / Real.log 2) * 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨K, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hpi_n : |(Nat.primeCounting n : ℝ) - (n : ℝ) / Real.log (n : ℝ)| ≤
      Cpi * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    simpa [Nat.floor_natCast] using hpi (n : ℝ) hn2
  have hterm1 : |(Nat.primeCounting n : ℝ) * (n : ℝ) - (n : ℝ) ^ 2 / Real.log (n : ℝ)| ≤
      Cpi * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
    have heq : (Nat.primeCounting n : ℝ) * (n : ℝ) - (n : ℝ) ^ 2 / Real.log (n : ℝ) =
        ((Nat.primeCounting n : ℝ) - (n : ℝ) / Real.log (n : ℝ)) * (n : ℝ) := by
      ring
    rw [heq, abs_mul, abs_of_pos hn_pos]
    calc |(Nat.primeCounting n : ℝ) - (n : ℝ) / Real.log (n : ℝ)| * (n : ℝ)
        ≤ (Cpi * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hpi_n hn_pos.le
      _ = Cpi * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by ring
  have hint_pi : IntervalIntegrable
      (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ)) volume 2 (n : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hn2]
    have hsum_eq : ∀ t : ℝ, (Nat.primeCounting ⌊t⌋₊ : ℝ) =
        (1 : ℝ) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime then (1 : ℝ) else 0) := fun t ↦ by
      rw [one_mul, ← Finset.sum_filter, ← Nat.primesLE_eq_filter_Icc_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]
    exact (integrableOn_mul_sum_Icc (fun k ↦ if k.Prime then (1 : ℝ) else 0)
      (by norm_num : (0 : ℝ) ≤ 2)
      (continuousOn_const.integrableOn_Icc :
        IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (2 : ℝ) (n : ℝ)))).congr_fun
      (fun t _ ↦ (hsum_eq t).symm) measurableSet_Icc
  have hint_t : IntervalIntegrable (fun t : ℝ ↦ t / Real.log t) volume 2 (n : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hn2]
    intro t ht
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (continuousAt_id.div (Real.continuousAt_log (by linarith [ht.1]))
      hlog0).continuousWithinAt
  have hint_err :
      |(∫ t in (2 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ)) -
          ∫ t in (2 : ℝ)..(n : ℝ), t / Real.log t| ≤
        Cpi * Csq * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
    rw [← intervalIntegral.integral_sub hint_pi hint_t]
    have hint_c :
        IntervalIntegrable (fun t : ℝ ↦ Cpi * (t / (Real.log t) ^ 2)) volume 2 (n : ℝ) := by
      refine (ContinuousOn.intervalIntegrable ?_).const_mul Cpi
      rw [Set.uIcc_of_le hn2]
      intro t ht
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact (continuousAt_id.div ((Real.continuousAt_log (by linarith [ht.1])).pow 2)
        (pow_ne_zero 2 hlog0)).continuousWithinAt
    have h_sum_err : ∀ t ∈ Set.Icc (2 : ℝ) (n : ℝ),
        |(Nat.primeCounting ⌊t⌋₊ : ℝ) - t / Real.log t| ≤
          Cpi * (t / (Real.log t) ^ 2) := fun t ht ↦ by
      linarith [hpi t (by linarith [ht.1]),
        show Cpi * t / (Real.log t) ^ 2 = Cpi * (t / (Real.log t) ^ 2) by ring]
    calc |∫ t in (2 : ℝ)..(n : ℝ), ((Nat.primeCounting ⌊t⌋₊ : ℝ) - t / Real.log t)|
        ≤ ∫ t in (2 : ℝ)..(n : ℝ), |(Nat.primeCounting ⌊t⌋₊ : ℝ) - t / Real.log t| :=
          intervalIntegral.abs_integral_le_integral_abs hn2
      _ ≤ ∫ t in (2 : ℝ)..(n : ℝ), Cpi * (t / (Real.log t) ^ 2) :=
          intervalIntegral.integral_mono_on hn2 (hint_pi.sub hint_t).abs hint_c h_sum_err
      _ = Cpi * ∫ t in (2 : ℝ)..(n : ℝ), t / (Real.log t) ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ Cpi * (Csq * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq (n : ℝ) hn2) hCpi.le
      _ = Cpi * Csq * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by ring
  have hint_sq_nn : 0 ≤ ∫ t in (2 : ℝ)..(n : ℝ), t / (Real.log t) ^ 2 :=
    intervalIntegral.integral_nonneg hn2 fun t ht ↦ by
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      positivity
  have hterm_sq : |(1 / 2 : ℝ) * ∫ t in (2 : ℝ)..(n : ℝ), t / (Real.log t) ^ 2| ≤
      (1 / 2) * Csq * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hint_sq_nn)]
    have h1 := hsq (n : ℝ) hn2
    calc (1 / 2 : ℝ) * ∫ t in (2 : ℝ)..(n : ℝ), t / (Real.log t) ^ 2
        ≤ (1 / 2) * (Csq * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (1 / 2) * Csq * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by ring
  have hconst_bd : |2 ^ 2 / (2 * Real.log 2)| ≤
      (2 / Real.log 2) * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self hn_pos.le
    have h1 : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlogn_pos.le hlog_le 2
    have hdiv1 : 1 ≤ (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
      rwa [one_le_div (sq_pos_of_pos hlogn_pos)]
    have hpos_c : 2 ^ 2 / (2 * Real.log 2) = 2 / Real.log 2 := by ring
    rw [hpos_c, abs_of_pos (by positivity)]
    calc 2 / Real.log 2 = (2 / Real.log 2) * 1 := by ring
      _ ≤ (2 / Real.log 2) * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv1 (by positivity)
      _ = (2 / Real.log 2) * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by ring
  have hid : ∑ p ∈ Nat.primesLE n, (p : ℝ) - (n : ℝ) ^ 2 / (2 * Real.log (n : ℝ)) =
      ((Nat.primeCounting n : ℝ) * (n : ℝ) - (n : ℝ) ^ 2 / Real.log (n : ℝ)) -
        ((∫ t in (2 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ)) -
          (∫ t in (2 : ℝ)..(n : ℝ), t / Real.log t)) -
        (1 / 2) * (∫ t in (2 : ℝ)..(n : ℝ), t / (Real.log t) ^ 2) +
        2 ^ 2 / (2 * Real.log 2) := by
    have hint_eq := integral_div_log_eq hn2
    rw [abel_sum_primesLE_id hn, hint_eq]
    ring
  have hnorm_rhs : ‖(n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2‖ =
      (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
    rw [Real.norm_of_nonneg (by positivity)]
  rw [hid, Real.norm_eq_abs, hnorm_rhs]
  have htri1 := abs_add_le
    (((Nat.primeCounting n : ℝ) * (n : ℝ) - (n : ℝ) ^ 2 / Real.log (n : ℝ)) -
      ((∫ t in (2 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ)) -
        (∫ t in (2 : ℝ)..(n : ℝ), t / Real.log t)) -
      (1 / 2) * (∫ t in (2 : ℝ)..(n : ℝ), t / (Real.log t) ^ 2))
    (2 ^ 2 / (2 * Real.log 2))
  have htri2 := abs_sub
    (((Nat.primeCounting n : ℝ) * (n : ℝ) - (n : ℝ) ^ 2 / Real.log (n : ℝ)) -
      ((∫ t in (2 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ)) -
        (∫ t in (2 : ℝ)..(n : ℝ), t / Real.log t)))
    ((1 / 2) * (∫ t in (2 : ℝ)..(n : ℝ), t / (Real.log t) ^ 2))
  have htri3 := abs_sub
    ((Nat.primeCounting n : ℝ) * (n : ℝ) - (n : ℝ) ^ 2 / Real.log (n : ℝ))
    ((∫ t in (2 : ℝ)..(n : ℝ), (Nat.primeCounting ⌊t⌋₊ : ℝ)) -
      (∫ t in (2 : ℝ)..(n : ℝ), t / Real.log t))
  have hK_eq : K * ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2) =
      Cpi * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 +
        Cpi * Csq * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 +
        (1 / 2) * Csq * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 +
        (2 / Real.log 2) * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2 := by
    dsimp only [K]; ring
  linarith

/-- Asymptotic equivalence for the sum of primes up to `n`:
`∑_{p ≤ n} p ~ n^2 / (2 * log n)`. -/
theorem sum_primesLE_id_isEquivalent :
    (fun n : ℕ ↦ ∑ p ∈ Nat.primesLE n, (p : ℝ)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 / (2 * Real.log (n : ℝ)) := by
  have ho : (fun n : ℕ ↦ ∑ p ∈ Nat.primesLE n, (p : ℝ) -
      (n : ℝ) ^ 2 / (2 * Real.log (n : ℝ))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 / (2 * Real.log (n : ℝ)) := by
    have hlog_o : (fun n : ℕ ↦ (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ 2 / (2 * Real.log (n : ℝ)) := by
      refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn h0
        have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        linarith [div_pos (sq_pos_of_pos hn_pos) (mul_pos two_pos hlog_pos)]
      · have hsub : (fun n : ℕ ↦ ((n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 2) /
            ((n : ℝ) ^ 2 / (2 * Real.log (n : ℝ)))) =ᶠ[atTop]
            fun n : ℕ ↦ 2 * (Real.log (n : ℝ))⁻¹ := by
          filter_upwards [eventually_ge_atTop 2] with n hn
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          have hlog0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
          field_simp
        rw [Filter.tendsto_congr' hsub]
        have htend_inv : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        simpa using htend_inv.const_mul 2
    exact sum_primesLE_id_sub_isBigO.trans_isLittleO hlog_o
  exact Asymptotics.IsLittleO.isEquivalent ho

/-! ### Lemma 6 (`lem:6`) and Equations (7)–(8) -/

private lemma padicValNat_eq_factorization' {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    padicValNat p n = n.factorization p := by
  refine le_antisymm ?_ ?_
  · rw [← hp.pow_dvd_iff_le_factorization hn, Nat.padicValNat_def]
    exact pow_multiplicity_dvd p n
  · rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn]
    exact (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl

private lemma nat_pow_sub_one_ge_mul {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    k * (m - 1) ≤ m ^ k - 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      have hpow_pos : 1 ≤ m ^ k := Nat.one_le_pow k m hm
      have hprod_pos : 1 ≤ m ^ k * m := Nat.mul_pos hpow_pos hm
      have h1 : m ^ (k + 1) - 1 = (m ^ k - 1) * m + (m - 1) := by
        rw [pow_succ]
        nlinarith [Nat.sub_add_cancel hpow_pos, Nat.sub_add_cancel hm, Nat.sub_add_cancel hprod_pos]
      have h2 : k * (m - 1) ≤ (m ^ k - 1) * m := by
        calc k * (m - 1) ≤ (m ^ k - 1) * 1 := by simpa using ih
          _ ≤ (m ^ k - 1) * m := Nat.mul_le_mul_left _ hm
      rw [h1, Nat.succ_mul]
      omega

private lemma prod_sub_one_ge_sum_sub_one {S : Finset ℕ} (a : ℕ → ℕ) (ha : ∀ x ∈ S, 1 ≤ a x) :
    ∑ x ∈ S, (a x - 1) ≤ (∏ x ∈ S, a x) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
      have hax : 1 ≤ a x := ha x (Finset.mem_insert_self x S)
      have haS : ∀ y ∈ S, 1 ≤ a y := fun y hy ↦ ha y (Finset.mem_insert_of_mem hy)
      have hprodS : 1 ≤ ∏ y ∈ S, a y := Finset.one_le_prod fun y hy ↦ haS y hy
      have hmul_pos : 1 ≤ a x * ∏ y ∈ S, a y := Nat.mul_pos hax hprodS
      rw [Finset.sum_insert hx, Finset.prod_insert hx]
      have ih' := ih haS
      have hmul : (a x - 1) + (∏ y ∈ S, a y - 1) ≤ a x * (∏ y ∈ S, a y) - 1 := by
        nlinarith [Nat.sub_add_cancel hax, Nat.sub_add_cancel hprodS, Nat.sub_add_cancel hmul_pos]
      omega

/-- Weighted prime-factor valuation inequality: for every `k : ℕ`,
`∑_{p ∣ k + 1} (p - 1) * padicValNat p (k + 1) ≤ k`. -/
theorem sum_primeFactors_weighted_padicValNat_le (k : ℕ) :
    ∑ p ∈ (k + 1).primeFactors, (p - 1) * padicValNat p (k + 1) ≤ k := by
  have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hprod : ∏ p ∈ (k + 1).primeFactors, p ^ padicValNat p (k + 1) = k + 1 := by
    calc ∏ p ∈ (k + 1).primeFactors, p ^ padicValNat p (k + 1)
        = ∏ p ∈ (k + 1).primeFactors, p ^ (k + 1).factorization p := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          rw [padicValNat_eq_factorization' (Nat.prime_of_mem_primeFactors hp) hk1]
      _ = (k + 1).factorization.prod (· ^ ·) := by
          rw [Finsupp.prod, Nat.support_factorization]
      _ = k + 1 := Nat.prod_factorization_pow_eq_self hk1
  have h1 : ∑ p ∈ (k + 1).primeFactors, (p ^ padicValNat p (k + 1) - 1) ≤ k := by
    have hle := prod_sub_one_ge_sum_sub_one (S := (k + 1).primeFactors)
      (fun p ↦ p ^ padicValNat p (k + 1)) fun p hp ↦
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    rwa [hprod, Nat.add_sub_cancel] at hle
  refine (Finset.sum_le_sum fun p hp ↦ ?_).trans h1
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hv_pos : 1 ≤ padicValNat p (k + 1) := by
    rw [padicValNat_eq_factorization' hp_prime hk1]
    exact hp_prime.factorization_pos_of_dvd hk1 (Nat.dvd_of_mem_primeFactors hp)
  rw [mul_comm]
  exact nat_pow_sub_one_ge_mul hp_prime.one_le hv_pos

private lemma padicValNat_prod_eq_sum {S : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ S, f x ≠ 0)
    {p : ℕ} (hp : p.Prime) :
    padicValNat p (∏ x ∈ S, f x) = ∑ x ∈ S, padicValNat p (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [padicValNat]
  | @insert x S hx ih =>
      have hfx : f x ≠ 0 := hf x (Finset.mem_insert_self x S)
      have hfS : ∀ y ∈ S, f y ≠ 0 := fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)
      have hprodS : ∏ y ∈ S, f y ≠ 0 := Finset.prod_ne_zero_iff.mpr hfS
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hmul : padicValNat p (f x * ∏ y ∈ S, f y) =
          padicValNat p (f x) + padicValNat p (∏ y ∈ S, f y) := by
        rw [padicValNat_eq_factorization' hp (mul_ne_zero hfx hprodS),
          padicValNat_eq_factorization' hp hfx,
          padicValNat_eq_factorization' hp hprodS,
          Nat.factorization_mul hfx hprodS, Finsupp.coe_add, Pi.add_apply]
      rw [hmul, ih hfS]

/-- Weighted divisor valuation bound: for every integer `n ≥ 2` with smallest prime divisor
`n.minFac`, `∑_{p ∣ d(n)} (p - 1) * padicValNat p (d(n)) ≤ log n / log (n.minFac)`. -/
theorem cardFactors_divisors_card_weighted_le {n : ℕ} (hn : 2 ≤ n) :
    ((∑ p ∈ n.divisors.card.primeFactors,
        (p - 1) * padicValNat p n.divisors.card : ℕ) : ℝ) ≤
      Real.log (n : ℝ) / Real.log (n.minFac : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hpmin : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpmin_gt1 : (1 : ℝ) < (n.minFac : ℝ) := by exact_mod_cast hpmin.one_lt
  have hlog_pmin : 0 < Real.log (n.minFac : ℝ) := Real.log_pos hpmin_gt1
  have hd_eq : n.divisors.card = ∏ q ∈ n.primeFactors, (padicValNat q n + 1) := by
    rw [Nat.card_divisors hn0]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [padicValNat_eq_factorization' (Nat.prime_of_mem_primeFactors hq) hn0]
  have h7 : ((Ω n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log (n.minFac : ℝ) := by
    rw [le_div_iff₀ hlog_pmin, cardFactors_eq_sum_primeFactors_padicValNat (by omega),
      Nat.cast_sum, Finset.sum_mul]
    have hlog_n : Real.log (n : ℝ) =
        ∑ q ∈ n.primeFactors, (padicValNat q n : ℝ) * Real.log (q : ℝ) := by
      have hfac_nat : ∏ q ∈ n.primeFactors, q ^ padicValNat q n = n := by
        calc ∏ q ∈ n.primeFactors, q ^ padicValNat q n
            = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
              refine Finset.prod_congr rfl fun q hq ↦ ?_
              rw [padicValNat_eq_factorization' (Nat.prime_of_mem_primeFactors hq) hn0]
          _ = n.factorization.prod (· ^ ·) := by rw [Finsupp.prod, Nat.support_factorization]
          _ = n := Nat.prod_factorization_pow_eq_self hn0
      have hfac : ∏ q ∈ n.primeFactors, (q : ℝ) ^ padicValNat q n = (n : ℝ) := by
        exact_mod_cast hfac_nat
      conv_lhs => rw [← hfac]
      rw [Real.log_prod fun q hq ↦ pow_ne_zero _
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)]
      refine Finset.sum_congr rfl fun q _ ↦ Real.log_pow (q : ℝ) _
    rw [hlog_n]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hmin_le_q : (n.minFac : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hpmin.pos) hmin_le_q)
      (Nat.cast_nonneg _)
  have hd_ne : n.divisors.card ≠ 0 := (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn0⟩).ne'
  have h_sum_le_Omega :
      ∑ p ∈ n.divisors.card.primeFactors, (p - 1) * padicValNat p n.divisors.card ≤ Ω n := by
    rw [cardFactors_eq_sum_primeFactors_padicValNat (by omega)]
    calc ∑ p ∈ n.divisors.card.primeFactors, (p - 1) * padicValNat p n.divisors.card
        = ∑ p ∈ n.divisors.card.primeFactors,
            (p - 1) * ∑ q ∈ n.primeFactors, padicValNat p (padicValNat q n + 1) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          congr 1
          rw [hd_eq]
          exact padicValNat_prod_eq_sum (fun q _ ↦ Nat.succ_ne_zero _)
            (Nat.prime_of_mem_primeFactors hp)
      _ = ∑ p ∈ n.divisors.card.primeFactors,
            ∑ q ∈ n.primeFactors, (p - 1) * padicValNat p (padicValNat q n + 1) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ q ∈ n.primeFactors,
            ∑ p ∈ n.divisors.card.primeFactors, (p - 1) * padicValNat p (padicValNat q n + 1) :=
          Finset.sum_comm
      _ ≤ ∑ q ∈ n.primeFactors,
            ∑ p ∈ (padicValNat q n + 1).primeFactors,
              (p - 1) * padicValNat p (padicValNat q n + 1) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hsub : (padicValNat q n + 1).primeFactors ⊆ n.divisors.card.primeFactors := by
            refine Nat.primeFactors_mono ?_ hd_ne
            rw [hd_eq]
            exact Finset.dvd_prod_of_mem _ hq
          have hle_left : ∑ p ∈ (padicValNat q n + 1).primeFactors,
                (p - 1) * padicValNat p (padicValNat q n + 1) =
              ∑ p ∈ n.divisors.card.primeFactors,
                (p - 1) * padicValNat p (padicValNat q n + 1) := by
            refine Finset.sum_subset hsub fun p hp hnot ↦ ?_
            have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hndvd : ¬ p ∣ padicValNat q n + 1 := fun hdvd ↦
              hnot (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, Nat.succ_ne_zero _⟩)
            have hzv : padicValNat p (padicValNat q n + 1) = 0 := by
              rw [Nat.padicValNat_def]
              exact multiplicity_eq_zero_of_not_dvd hndvd
            rw [hzv, mul_zero]
          exact hle_left.symm.le
      _ ≤ ∑ q ∈ n.primeFactors, padicValNat q n :=
          Finset.sum_le_sum fun q _ ↦ sum_primeFactors_weighted_padicValNat_le _
  have hcast : ((∑ p ∈ n.divisors.card.primeFactors,
        (p - 1) * padicValNat p n.divisors.card : ℕ) : ℝ) ≤ (Ω n : ℝ) := by
    exact_mod_cast h_sum_le_Omega
  exact hcast.trans h7

/-! ### Jacobsthal–Brun Primorial Cutoff and Theorem 2 (`thm:2`) -/

/-- Maximal integer `M` satisfying `Nat.jacobsthal (primorial M) ≤ k`. -/
noncomputable def maxJacobsthalPrimorialLe (k : ℕ) : ℕ :=
  sSup { M : ℕ | Nat.jacobsthal (primorial M) ≤ k }

/-- Defining equation for `maxJacobsthalPrimorialLe`. -/
lemma maxJacobsthalPrimorialLe_def (k : ℕ) :
    maxJacobsthalPrimorialLe k = sSup { M : ℕ | Nat.jacobsthal (primorial M) ≤ k } := rfl

private lemma bddAbove_maxJacobsthalPrimorialLe_set (k : ℕ) :
    BddAbove { M : ℕ | Nat.jacobsthal (primorial M) ≤ k } := by
  refine ⟨Nat.nth Nat.Prime k, fun M hM ↦ ?_⟩
  by_contra! hgt
  have hstrict : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hdvd : Nat.primorialProd (k + 1) ∣ primorial M := by
    have hsq : Squarefree (Nat.primorialProd (k + 1)) := Nat.squarefree_primorialProd (k + 1)
    have hprod_eq : ∏ p ∈ (Nat.primorialProd (k + 1)).primeFactors, p = Nat.primorialProd (k + 1) :=
      Nat.prod_primeFactors_of_squarefree hsq
    have hcop_all : Set.Pairwise (↑(Nat.primorialProd (k + 1)).primeFactors : Set ℕ)
        (fun p q ↦ IsCoprime (p : ℤ) (q : ℤ)) := by
      intro p hp q hq hne
      exact Nat.isCoprime_iff_coprime.mpr
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hne)
    rw [← hprod_eq]
    have hdvd_int : (∏ p ∈ (Nat.primorialProd (k + 1)).primeFactors, (p : ℤ)) ∣
        ((primorial M : ℕ) : ℤ) := by
      refine Finset.prod_dvd_of_coprime hcop_all fun p hp ↦ ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ Nat.primorialProd (k + 1) := Nat.dvd_of_mem_primeFactors hp
      rw [Nat.prime_dvd_primorialProd_iff hp_prime] at hpdvd
      rcases hpdvd with ⟨i, hi, rfl⟩
      have hle_M : Nat.nth Nat.Prime i ≤ M :=
        (hstrict.monotone (by omega : i ≤ k)).trans hgt.le
      exact Int.natCast_dvd_natCast.mpr (hp_prime.dvd_primorial_iff.mpr hle_M)
    rw [← Int.natCast_dvd_natCast]
    simpa only [Nat.cast_prod] using hdvd_int
  have hmono_jac : Nat.jacobsthal (Nat.primorialProd (k + 1)) ≤ Nat.jacobsthal (primorial M) :=
    Nat.jacobsthal_mono_dvd (Nat.primorialProd_pos _) (primorial_pos M) hdvd
  have hge_k2 : k + 2 ≤ Nat.jacobsthal (Nat.primorialProd (k + 1)) := by
    have hstrict_j := Nat.strictMono_jacobsthal_primorialProd
    have h0 : 1 ≤ Nat.jacobsthal (Nat.primorialProd 0) := by
      rw [Nat.primorialProd_zero, Nat.jacobsthal_one]
    have hstep : ∀ r : ℕ, r + 1 ≤ Nat.jacobsthal (Nat.primorialProd r) := by
      intro r; induction r with
      | zero => exact h0
      | succ r ih =>
          have hlt := hstrict_j (Nat.lt_succ_self r)
          change Nat.jacobsthal (Nat.primorialProd r) <
            Nat.jacobsthal (Nat.primorialProd (r + 1)) at hlt
          omega
    exact hstep (k + 1)
  have hj_le : Nat.jacobsthal (primorial M) ≤ k := hM
  omega

/-- For `1 ≤ k`, `jacobsthal ((maxJacobsthalPrimorialLe k)#) ≤ k`. -/
theorem jacobsthal_primorial_maxJacobsthalPrimorialLe_le {k : ℕ} (hk : 1 ≤ k) :
    Nat.jacobsthal (primorial (maxJacobsthalPrimorialLe k)) ≤ k := by
  have h0 : 0 ∈ { M : ℕ | Nat.jacobsthal (primorial M) ≤ k } := by
    simp only [Set.mem_ofPred_eq, primorial_zero, Nat.jacobsthal_one]
    exact hk
  exact Nat.sSup_mem ⟨0, h0⟩ (bddAbove_maxJacobsthalPrimorialLe_set k)

/-- For every `k : ℕ`, `k < jacobsthal ((maxJacobsthalPrimorialLe k + 1)#)`. -/
theorem lt_jacobsthal_primorial_maxJacobsthalPrimorialLe_succ (k : ℕ) :
    k < Nat.jacobsthal (primorial (maxJacobsthalPrimorialLe k + 1)) := by
  by_contra! hle
  have hmem : maxJacobsthalPrimorialLe k + 1 ∈
      { M : ℕ | Nat.jacobsthal (primorial M) ≤ k } := hle
  have hle_sup := le_csSup (bddAbove_maxJacobsthalPrimorialLe_set k) hmem
  rw [← maxJacobsthalPrimorialLe_def] at hle_sup
  omega

/-- Among consecutive integers `n + 1, ..., n + k` with `1 ≤ n`, if
`Nat.jacobsthal (primorial M) ≤ k`, then at least one `n + i` has smallest prime divisor
`M < (n + i).minFac`. -/
theorem exists_consecutive_minFac_gt {n k M : ℕ} (hn : 1 ≤ n)
    (hjac : Nat.jacobsthal (primorial M) ≤ k) :
    ∃ i ∈ Finset.Icc 1 k, M < (n + i).minFac := by
  have hM_pos : 1 ≤ primorial M := primorial_pos M
  rw [Nat.jacobsthal_le_iff_forall_nat hM_pos] at hjac
  obtain ⟨r, hr, hcop⟩ := hjac (n + 1)
  refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [show n + (r + 1) = n + 1 + r by omega]
  have hge2 : 2 ≤ n + 1 + r := by omega
  have hmin_prime : (n + 1 + r).minFac.Prime := Nat.minFac_prime (by omega)
  by_contra! hle
  have hdvd_prim : (n + 1 + r).minFac ∣ primorial M := hmin_prime.dvd_primorial_iff.mpr hle
  have hdvd_gcd : (n + 1 + r).minFac ∣ Nat.gcd (n + 1 + r) (primorial M) :=
    Nat.dvd_gcd (Nat.minFac_dvd _) hdvd_prim
  rw [hcop] at hdvd_gcd
  exact hmin_prime.ne_one (Nat.eq_one_of_dvd_one hdvd_gcd)

private lemma pos_of_equal_divisors_ge_two {n k D : ℕ} (hk : 2 ≤ k)
    (heq : ∀ i ∈ Finset.Icc 1 k, (n + i).divisors.card = D) : 1 ≤ n := by
  by_contra! hn0
  have hn : n = 0 := by omega
  have h1 := heq 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have h2 := heq 2 (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
  have h12 : (n + 1).divisors.card = (n + 2).divisors.card := h1.trans h2.symm
  rw [hn] at h12
  exact absurd h12 (by decide)

/-- Lower bound on `∑_{p ≤ m} p`: there exist `c > 0` and `M₀ ≥ 4` such that for all `m ≥ M₀`,
`c * (m ^ 2 / log m) ≤ ∑_{p ≤ m} p`. -/
private lemma exists_sum_primesLE_id_ge :
    ∃ c > (0 : ℝ), ∃ M₀ : ℕ, 4 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      c * ((m : ℝ) ^ 2 / Real.log (m : ℝ)) ≤ ∑ p ∈ Nat.primesLE m, (p : ℝ) := by
  have h_equiv := sum_primesLE_id_isEquivalent
  have hne : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 2 / (2 * Real.log (m : ℝ)) ≠ 0 :=
    eventually_atTop.mpr ⟨2, fun m hm ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
      positivity⟩
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp h_equiv
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
  refine ⟨1 / 4, by norm_num, max M₁ 4, le_max_right _ _, fun m hm ↦ ?_⟩
  have hm_ge : M₁ ≤ m := (le_max_left M₁ 4).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hden_pos : 0 < (m : ℝ) ^ 2 / (2 * Real.log (m : ℝ)) := by positivity
  have hd := hM₁ m hm_ge
  change dist ((∑ p ∈ Nat.primesLE m, (p : ℝ)) /
    ((m : ℝ) ^ 2 / (2 * Real.log (m : ℝ)))) 1 < 1 / 2 at hd
  rw [Real.dist_eq, abs_lt] at hd
  have h1 : 1 / 2 < (∑ p ∈ Nat.primesLE m, (p : ℝ)) / ((m : ℝ) ^ 2 / (2 * Real.log (m : ℝ))) := by
    linarith
  have h2 : (1 / 2 : ℝ) * ((m : ℝ) ^ 2 / (2 * Real.log (m : ℝ))) <
      ∑ p ∈ Nat.primesLE m, (p : ℝ) := (lt_div_iff₀ hden_pos).mp h1
  calc (1 / 4 : ℝ) * ((m : ℝ) ^ 2 / Real.log (m : ℝ))
      = (1 / 2 : ℝ) * ((m : ℝ) ^ 2 / (2 * Real.log (m : ℝ))) := by ring
    _ ≤ ∑ p ∈ Nat.primesLE m, (p : ℝ) := h2.le

/-! ### Theorem 2 (`thm:2`): `log ℓ_N ≪ (log N * log (log N))^(1/3)` via Jacobsthal–Brun -/

/-- Cube-root-logarithmic upper bound for `log (longestEqualDivisorsRun N)`: there exist `C > 0`
and `N₀ ≥ 4` such that for all `N ≥ N₀`,
`log (longestEqualDivisorsRun N) ≤ C * (log N * log (log N)) ^ (1 / 3)`. -/
theorem log_longestEqualDivisorsRun_le_cbrt :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      Real.log (longestEqualDivisorsRun N : ℝ) ≤
        C * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3) := by
  obtain ⟨K_jb, C_jb, hK_jb, hC_jb, hjac_bound⟩ : ∃ K C : ℕ, 0 < K ∧ 0 < C ∧
      ∀ {M : ℕ}, 2 ≤ M → Nat.jacobsthal (primorial M) ≤ K * (Nat.primeCounting M) ^ C :=
    ⟨Nat.jacobsthalBrunPolyCoeff, Nat.jacobsthalBrunPolyExp, Nat.jacobsthalBrunPolyCoeff_pos,
      Nat.jacobsthalBrunPolyExp_pos, fun hM ↦ Nat.jacobsthal_primorial_le_mul_primeCounting_pow hM⟩
  obtain ⟨c_elem, hc_elem, N_elem, hN_elem4, helem⟩ :=
    log_longestEqualDivisorsRun_le_sqrt_elementary
  obtain ⟨c_sum, hc_sum, M₀, hM₀4, hsum_id_ge⟩ := exists_sum_primesLE_id_ge
  have hpi_le_self : ∀ m : ℕ, Nat.primeCounting m ≤ m := fun m ↦ by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hsub : Nat.primesLE m ⊆ Finset.Icc 1 m := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
    exact (Finset.card_le_card hsub).trans_eq (by simp)
  have hk_M_bound : ∃ K₁ : ℕ, 16 ≤ K₁ ∧ ∀ k : ℕ, K₁ ≤ k →
      4 ≤ maxJacobsthalPrimorialLe k ∧
      (1 / (4 * (C_jb : ℝ))) * Real.log (k : ℝ) ≤
        Real.log (maxJacobsthalPrimorialLe k : ℝ) := by
    have hK_pos_r : (0 : ℝ) < (K_jb : ℝ) := by exact_mod_cast hK_jb
    have hC_pos_r : (0 : ℝ) < (C_jb : ℝ) := by exact_mod_cast hC_jb
    have htend_k : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have htend_logk : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp htend_k
    let B_val : ℝ := max ((K_jb : ℝ) * (5 : ℝ) ^ C_jb)
      (Real.exp (2 * Real.log (max (K_jb : ℝ) 1) + 4 * (C_jb : ℝ)))
    have hB_ev : ∀ᶠ k : ℕ in atTop, B_val ≤ (k : ℝ) := htend_k.eventually_ge_atTop B_val
    rw [Filter.eventually_atTop] at hB_ev
    obtain ⟨K₁, hK₁⟩ := hB_ev
    refine ⟨max K₁ 16, le_max_right _ _, fun k hk ↦ ?_⟩
    have hk_geB : B_val ≤ (k : ℝ) := hK₁ k ((le_max_left K₁ 16).trans hk)
    have hk16 : 16 ≤ k := (le_max_right K₁ 16).trans hk
    have hk2 : 2 ≤ k := by omega
    set M := maxJacobsthalPrimorialLe k
    have hlt_jac : k < Nat.jacobsthal (primorial (M + 1)) :=
      lt_jacobsthal_primorial_maxJacobsthalPrimorialLe_succ k
    have hM1_2 : 2 ≤ M + 1 := by
      by_contra! hlt
      have hM0 : M = 0 := by omega
      rw [hM0, zero_add] at hlt_jac
      have hp1 : primorial 1 = 1 := by decide
      rw [hp1, Nat.jacobsthal_one] at hlt_jac
      omega
    have hjac_ub : Nat.jacobsthal (primorial (M + 1)) ≤ K_jb * (M + 1) ^ C_jb := by
      have h1 := hjac_bound hM1_2
      exact h1.trans (Nat.mul_le_mul_left K_jb (Nat.pow_le_pow_left (hpi_le_self (M + 1)) C_jb))
    have hlt_real : (k : ℝ) < (K_jb : ℝ) * ((M : ℝ) + 1) ^ C_jb := by
      exact_mod_cast hlt_jac.trans_le hjac_ub
    have hM_ge4 : 4 ≤ M := by
      have h1 : (K_jb : ℝ) * (5 : ℝ) ^ C_jb ≤ (k : ℝ) := (le_max_left _ _).trans hk_geB
      have h5_lt : (5 : ℝ) ^ C_jb < ((M : ℝ) + 1) ^ C_jb := by
        have hmul : (K_jb : ℝ) * (5 : ℝ) ^ C_jb < (K_jb : ℝ) * ((M : ℝ) + 1) ^ C_jb :=
          h1.trans_lt hlt_real
        exact (mul_lt_mul_iff_of_pos_left hK_pos_r).mp hmul
      have hM1_gt5 : (5 : ℝ) < (M : ℝ) + 1 := by
        by_contra! hle
        have : ((M : ℝ) + 1) ^ C_jb ≤ (5 : ℝ) ^ C_jb :=
          pow_le_pow_left₀ (by positivity) hle C_jb
        linarith
      have hM_gt4 : (4 : ℝ) < (M : ℝ) := by linarith
      have hM_nat : 4 < M := by exact_mod_cast hM_gt4
      omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlog_lt :
        Real.log (k : ℝ) < Real.log (K_jb : ℝ) + (C_jb : ℝ) * Real.log ((M : ℝ) + 1) := by
      have h1 := Real.log_lt_log hk_pos hlt_real
      rw [Real.log_mul hK_pos_r.ne' (by positivity), Real.log_pow] at h1
      exact h1
    have hM1_le_sq : (M : ℝ) + 1 ≤ (M : ℝ) ^ 2 := by
      have hM4r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
      nlinarith
    have hlog_M1 : Real.log ((M : ℝ) + 1) ≤ 2 * Real.log (M : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hM1_le_sq
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlogk_ge : 2 * Real.log (max (K_jb : ℝ) 1) + 4 * (C_jb : ℝ) ≤ Real.log (k : ℝ) := by
      have h2 := (le_max_right _ _).trans hk_geB
      rw [← Real.log_exp (2 * Real.log (max (K_jb : ℝ) 1) + 4 * (C_jb : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) h2
    have hlogK_le : Real.log (K_jb : ℝ) ≤ Real.log (max (K_jb : ℝ) 1) :=
      Real.log_le_log hK_pos_r (le_max_left _ _)
    have hlogM_big : Real.log (k : ℝ) / 2 ≤ 2 * (C_jb : ℝ) * Real.log (M : ℝ) := by
      have h0 : 0 ≤ Real.log (max (K_jb : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
      have hC_ge1 : (1 : ℝ) ≤ (C_jb : ℝ) := by exact_mod_cast hC_jb
      have hsub1 : Real.log (k : ℝ) / 2 ≤ Real.log (k : ℝ) - Real.log (K_jb : ℝ) := by
        linarith
      have hsub2 : Real.log (k : ℝ) - Real.log (K_jb : ℝ) <
          (C_jb : ℝ) * (2 * Real.log (M : ℝ)) := by
        calc Real.log (k : ℝ) - Real.log (K_jb : ℝ)
            < (C_jb : ℝ) * Real.log ((M : ℝ) + 1) := by linarith
          _ ≤ (C_jb : ℝ) * (2 * Real.log (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_M1 hC_pos_r.le
      linarith
    refine ⟨hM_ge4, ?_⟩
    have hdiv := div_le_div_of_nonneg_right hlogM_big (by positivity : (0 : ℝ) ≤ 2 * (C_jb : ℝ))
    have heq1 : (Real.log (k : ℝ) / 2) / (2 * (C_jb : ℝ)) =
        (1 / (4 * (C_jb : ℝ))) * Real.log (k : ℝ) := by ring
    have heq2 : (2 * (C_jb : ℝ) * Real.log (M : ℝ)) / (2 * (C_jb : ℝ)) = Real.log (M : ℝ) := by
      field_simp [hC_pos_r.ne']
    linarith
  obtain ⟨K₁, hK₁16, hk_M⟩ := hk_M_bound
  let K₂ : ℕ := max K₁ (max (2 ^ M₀) 16)
  have hK₂16 : 16 ≤ K₂ := le_max_right _ _ |>.trans' (le_max_right _ _)
  let α : ℝ := 1 / (4 * (C_jb : ℝ))
  have hα_pos : 0 < α := by positivity
  let C_cubed : ℝ := (16 * (Real.log 2) ^ 2) / (α * c_sum)
  have hC_cubed_pos : 0 < C_cubed := by positivity
  let C_final : ℝ := max c_elem (C_cubed ^ ((1 : ℝ) / 3) + 1)
  have hC_final_pos : 0 < C_final := lt_of_lt_of_le hc_elem (le_max_left _ _)
  have htend_N : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htend_logN : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_N
  have htend_llN : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_logN
  have hN_ev : ∀ᶠ N : ℕ in atTop,
      N_elem ≤ N ∧
      1 < Real.log (Real.log (N : ℝ)) ∧
      Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ∧
      (K₂ : ℝ) ≤
        Real.exp (C_final * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)) ∧
      c_elem * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤ Real.log (N : ℝ) := by
    have helem_le : ∀ᶠ N : ℕ in atTop,
        c_elem * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤ Real.log (N : ℝ) := by
      have ho_ll :
          (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) =o[atTop] fun N : ℕ ↦ Real.log (N : ℝ) := by
        have hbase : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x := by
          have hlim : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
            simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          exact Asymptotics.isLittleO_of_tendsto'
            (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx h0 ↦ absurd h0 hx.ne') hlim
        exact hbase.comp_tendsto htend_logN
      have hε_pos : 0 < 1 / c_elem ^ 2 := by positivity
      filter_upwards [ho_ll.bound hε_pos, htend_logN.eventually_gt_atTop 0,
        htend_llN.eventually_gt_atTop 0] with N hbd hlogN hllN
      have h1 : Real.log (Real.log (N : ℝ)) ≤ (1 / c_elem ^ 2) * Real.log (N : ℝ) := by
        simpa [Real.norm_of_nonneg hllN.le, Real.norm_of_nonneg hlogN.le] using hbd
      have hsq : (c_elem * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ^ 2 ≤
          (Real.log (N : ℝ)) ^ 2 := by
        have hsq_r : (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ^ 2 =
            Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) :=
          Real.sq_sqrt (mul_pos hlogN hllN).le
        calc (c_elem * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ^ 2
            = c_elem ^ 2 * (Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ^ 2 := by
              ring
          _ = c_elem ^ 2 * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by rw [hsq_r]
          _ ≤ c_elem ^ 2 * (Real.log (N : ℝ) * ((1 / c_elem ^ 2) * Real.log (N : ℝ))) := by
              gcongr
          _ = (Real.log (N : ℝ)) ^ 2 := by field_simp [hc_elem.ne']
      have hsqrt_le := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hlogN.le] at hsqrt_le
    have hexp_big : ∀ᶠ N : ℕ in atTop,
        (K₂ : ℝ) ≤
          Real.exp
            (C_final * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)) := by
      have htend_rhs : Tendsto (fun N : ℕ ↦
          C_final * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))
          atTop atTop :=
        Tendsto.const_mul_atTop hC_final_pos
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
            (htend_logN.atTop_mul_atTop₀ htend_llN))
      filter_upwards [htend_rhs.eventually_ge_atTop (Real.log (max (K₂ : ℝ) 1))] with N hN
      calc (K₂ : ℝ) ≤ max (K₂ : ℝ) 1 := le_max_left _ _
        _ = Real.exp (Real.log (max (K₂ : ℝ) 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp
              (C_final * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)) :=
            Real.exp_le_exp.mpr hN
    filter_upwards [eventually_ge_atTop N_elem, htend_llN.eventually_gt_atTop 1,
      htend_logN.eventually_gt_atTop 0, hexp_big, helem_le] with N hN_el hllN hlogN hexp hlem
    exact ⟨hN_el, hllN, Real.log_le_self hlogN.le, hexp, hlem⟩
  rw [Filter.eventually_atTop] at hN_ev
  obtain ⟨N₀, hN₀⟩ := hN_ev
  refine ⟨C_final, hC_final_pos, max N₀ 4, le_max_right _ _, fun N hN ↦ ?_⟩
  obtain ⟨hN_el, hllN_gt1, hllN_le_logN, hexp_K2, helem_le⟩ :=
    hN₀ N ((le_max_left N₀ 4).trans hN)
  by_contra! hgt
  set k := longestEqualDivisorsRun N
  have hk_gt_exp :
      Real.exp (C_final * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)) <
        (k : ℝ) := by
    by_cases hk0 : k = 0
    · simp only [hk0, Nat.cast_zero, Real.log_zero] at hgt
      have hlogN_pos : 0 < Real.log (N : ℝ) := (zero_lt_one.trans hllN_gt1).trans_le hllN_le_logN
      have hrhs_nn : 0 ≤
          C_final * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3) :=
        mul_nonneg hC_final_pos.le
          (Real.rpow_nonneg (mul_nonneg hlogN_pos.le (zero_lt_one.trans hllN_gt1).le) _)
      linarith
    · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      rw [← Real.exp_log hk_pos, Real.exp_lt_exp]
      exact hgt
  have hk_ge_K2 : K₂ ≤ k := by
    have hk_r : (K₂ : ℝ) ≤ (k : ℝ) := hexp_K2.trans hk_gt_exp.le
    exact_mod_cast hk_r
  have hk_ge_K1 : K₁ ≤ k := (le_max_left K₁ _).trans hk_ge_K2
  have hk_ge_2M0 : 2 ^ M₀ ≤ k := (le_max_left _ 16 |>.trans (le_max_right K₁ _)).trans hk_ge_K2
  have hk16 : 16 ≤ k := hK₂16.trans hk_ge_K2
  have hk2 : 2 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  obtain ⟨hM_ge4, hlogM_ge⟩ := hk_M k hk_ge_K1
  set M := maxJacobsthalPrimorialLe k
  have hjac_le : Nat.jacobsthal (primorial M) ≤ k :=
    jacobsthal_primorial_maxJacobsthalPrimorialLe_le (by omega)
  obtain ⟨n, hlt, heq⟩ := exists_consecutive_eq_divisors_card (N := N)
  have hn_pos : 1 ≤ n := pos_of_equal_divisors_ge_two hk2
    (fun i hi ↦ heq i hi 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  obtain ⟨i, hi, hpmin_gt⟩ := exists_consecutive_minFac_gt hn_pos hjac_le
  have hmi_ge2 : 2 ≤ n + i := by rw [Finset.mem_Icc] at hi; omega
  have hmi_le_N : n + i ≤ N := (hlt i hi).le
  set D : ℕ := (n + 1).divisors.card
  have hD_eq : (n + i).divisors.card = D :=
    heq i hi 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have h_lemma6 := cardFactors_divisors_card_weighted_le hmi_ge2
  rw [hD_eq] at h_lemma6
  have hlogN_pos : 0 < Real.log (N : ℝ) := (zero_lt_one.trans hllN_gt1).trans_le hllN_le_logN
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := zero_lt_one.trans hllN_gt1
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hpmin_gt_M : (M : ℝ) < ((n + i).minFac : ℝ) := by exact_mod_cast hpmin_gt
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlog_pmin_ge : α * Real.log (k : ℝ) ≤ Real.log ((n + i).minFac : ℝ) :=
    (hlogM_ge).trans (Real.log_le_log hM_pos hpmin_gt_M.le)
  have hαlogk_pos : 0 < α * Real.log (k : ℝ) :=
    mul_pos hα_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
  have hlog_pmin_pos : 0 < Real.log ((n + i).minFac : ℝ) := hαlogk_pos.trans_le hlog_pmin_ge
  have hlog_mi_le_N : Real.log ((n + i : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n + i)) (by exact_mod_cast hmi_le_N)
  have h_weighted_ub :
      ((∑ p ∈ D.primeFactors, (p - 1) * padicValNat p D : ℕ) : ℝ) ≤
        (1 / α) * (Real.log (N : ℝ) / Real.log (k : ℝ)) := by
    calc ((∑ p ∈ D.primeFactors, (p - 1) * padicValNat p D : ℕ) : ℝ)
        ≤ Real.log ((n + i : ℕ) : ℝ) / Real.log ((n + i).minFac : ℝ) := h_lemma6
      _ ≤ Real.log (N : ℝ) / (α * Real.log (k : ℝ)) :=
          div_le_div₀ hlogN_pos.le hlog_mi_le_N hαlogk_pos hlog_pmin_ge
      _ = (1 / α) * (Real.log (N : ℝ) / Real.log (k : ℝ)) := by ring
  have hlcm_dvd : Nat.lcmUpto (Nat.log 2 k) ∣ D :=
    lcmUpto_log_dvd_of_equal_divisors hk3
      (fun j hj ↦ heq j hj 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hD_pos : 0 < D := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  set K : ℕ := Nat.log 2 k
  have hK_ge_M0 : M₀ ≤ K := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hk_ge_2M0
  have hK_ge_4 : 4 ≤ K := hM₀4.trans hK_ge_M0
  have hsub_primes : Nat.primesLE K ⊆ D.primeFactors := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_le_K : p ≤ K := Nat.le_of_mem_primesLE hp
    have hp_dvd_lcm : p ∣ Nat.lcmUpto K :=
      (hp_prime.dvd_primorial_iff.mpr hp_le_K).trans (Nat.primorial_dvd_lcmUpto K)
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_lcm.trans hlcm_dvd, hD_pos.ne'⟩
  have h_weighted_lb_nat :
      ∑ p ∈ Nat.primesLE K, (p - 1) ≤ ∑ p ∈ D.primeFactors, (p - 1) * padicValNat p D := by
    calc ∑ p ∈ Nat.primesLE K, (p - 1)
        ≤ ∑ p ∈ Nat.primesLE K, (p - 1) * padicValNat p D := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_mem : p ∈ D.primeFactors := hsub_primes hp
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
          have hv : 1 ≤ padicValNat p D := by
            rw [padicValNat_eq_factorization' hp_prime hD_pos.ne']
            exact hp_prime.factorization_pos_of_dvd hD_pos.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
          exact Nat.le_mul_of_pos_right (p - 1) hv
      _ ≤ ∑ p ∈ D.primeFactors, (p - 1) * padicValNat p D :=
          Finset.sum_le_sum_of_subset hsub_primes
  have h_sum_primes_lb : (1 / 2 : ℝ) * ∑ p ∈ Nat.primesLE K, (p : ℝ) ≤
      ((∑ p ∈ Nat.primesLE K, (p - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesLE hp).two_le
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ p)
    rw [hcast]
    have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have h_K_sum := hsum_id_ge K hK_ge_M0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hK_ge_log : Real.log (k : ℝ) / (2 * Real.log 2) ≤ (K : ℝ) := by
    have hlt_pow : k < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by omega) k
    have hK_lt : Real.log (k : ℝ) / Real.log 2 < (K : ℝ) + 1 := by
      have h1 : Real.log (k : ℝ) < Real.log ((2 ^ (K + 1) : ℕ) : ℝ) :=
        Real.log_lt_log (by positivity) (by exact_mod_cast hlt_pow)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
      exact (div_lt_iff₀ hlog2_pos).mpr h1
    have h4K : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_4
    have hdiv_le : Real.log (k : ℝ) / (2 * Real.log 2) = (Real.log (k : ℝ) / Real.log 2) / 2 := by
      ring
    linarith
  have hK_le_log : (K : ℝ) ≤ Real.log (k : ℝ) / Real.log 2 := by
    have hpow : 2 ^ K ≤ k := Nat.pow_log_le_self 2 (by omega)
    have h1 :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpow : ((2 ^ K : ℕ) : ℝ) ≤ (k : ℝ))
    rw [Nat.cast_pow, Real.log_pow] at h1
    exact (le_div_iff₀ hlog2_pos).mpr h1
  have hllk_ge1 : 1 ≤ Real.log (Real.log (k : ℝ)) := by
    have hexp_e : Real.exp (Real.exp 1) ≤ (16 : ℝ) := by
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
    have hk_r16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
    have hlogk_ge : Real.exp 1 ≤ Real.log (k : ℝ) := by
      rw [← Real.log_exp (Real.exp 1)]
      exact Real.log_le_log (Real.exp_pos _) (hexp_e.trans hk_r16)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hlogk_ge
  have hllk_pos : 0 < Real.log (Real.log (k : ℝ)) := zero_lt_one.trans_le hllk_ge1
  have hlogK_le : Real.log (K : ℝ) ≤ 2 * Real.log (Real.log (k : ℝ)) := by
    have h1 := Real.log_le_log hK_pos_r hK_le_log
    rw [Real.log_div hlogk_pos.ne' hlog2_pos.ne'] at h1
    have hneg_log2 : -Real.log (Real.log 2) ≤ 1 := by
      have h_ge : (Real.exp 1)⁻¹ ≤ Real.log 2 := by
        have h_inv : (Real.exp 1)⁻¹ < (1 / 2 : ℝ) := by
          rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
          linarith [Real.exp_one_lt_d9, Real.add_one_lt_exp one_ne_zero]
        have h_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        linarith
      have h_log := Real.log_le_log (by positivity) h_ge
      rw [Real.log_inv, Real.log_exp] at h_log
      linarith
    linarith
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have h_sum_lb_final :
      (c_sum / (16 * (Real.log 2) ^ 2)) * ((Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ))) ≤
        ((∑ p ∈ D.primeFactors, (p - 1) * padicValNat p D : ℕ) : ℝ) := by
    have hK_sq : (Real.log (k : ℝ)) ^ 2 / (4 * (Real.log 2) ^ 2) ≤ (K : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hK_ge_log 2
      have h2 : (Real.log (k : ℝ) / (2 * Real.log 2)) ^ 2 =
          (Real.log (k : ℝ)) ^ 2 / (4 * (Real.log 2) ^ 2) := by ring
      linarith
    have h_div_K : ((Real.log (k : ℝ)) ^ 2 / (4 * (Real.log 2) ^ 2)) /
          (2 * Real.log (Real.log (k : ℝ))) ≤ (K : ℝ) ^ 2 / Real.log (K : ℝ) :=
      div_le_div₀ (by positivity) hK_sq (by positivity) hlogK_le
    have h_calc : (c_sum / (16 * (Real.log 2) ^ 2)) *
          ((Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ))) ≤
        (1 / 2 : ℝ) * (c_sum * ((K : ℝ) ^ 2 / Real.log (K : ℝ))) := by
      have heq : (c_sum / (16 * (Real.log 2) ^ 2)) *
            ((Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ))) =
          (1 / 2 : ℝ) * (c_sum *
            (((Real.log (k : ℝ)) ^ 2 / (4 * (Real.log 2) ^ 2)) /
              (2 * Real.log (Real.log (k : ℝ))))) := by
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_div_K hc_sum.le) (by norm_num)
    have h1 : (1 / 2 : ℝ) * (c_sum * ((K : ℝ) ^ 2 / Real.log (K : ℝ))) ≤
        ((∑ p ∈ D.primeFactors, (p - 1) * padicValNat p D : ℕ) : ℝ) := by
      calc (1 / 2 : ℝ) * (c_sum * ((K : ℝ) ^ 2 / Real.log (K : ℝ)))
          ≤ (1 / 2 : ℝ) * ∑ p ∈ Nat.primesLE K, (p : ℝ) := by gcongr
        _ ≤ ((∑ p ∈ Nat.primesLE K, (p - 1) : ℕ) : ℝ) := h_sum_primes_lb
        _ ≤ ((∑ p ∈ D.primeFactors, (p - 1) * padicValNat p D : ℕ) : ℝ) := by
            exact_mod_cast h_weighted_lb_nat
    exact h_calc.trans h1
  have h_chain_cube : (Real.log (k : ℝ)) ^ 3 ≤
      C_cubed * Real.log (N : ℝ) * Real.log (Real.log (k : ℝ)) := by
    have h_ineq : (c_sum / (16 * (Real.log 2) ^ 2)) *
          ((Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ))) ≤
        (1 / α) * (Real.log (N : ℝ) / Real.log (k : ℝ)) :=
      h_sum_lb_final.trans h_weighted_ub
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_ineq hlogk_pos.le) hllk_pos.le
    have hlhs : Real.log (k : ℝ) *
          ((c_sum / (16 * (Real.log 2) ^ 2)) *
            ((Real.log (k : ℝ)) ^ 2 / Real.log (Real.log (k : ℝ)))) *
          Real.log (Real.log (k : ℝ)) =
        (c_sum / (16 * (Real.log 2) ^ 2)) * (Real.log (k : ℝ)) ^ 3 := by
      field_simp [hllk_pos.ne']
    have hrhs : Real.log (k : ℝ) * ((1 / α) * (Real.log (N : ℝ) / Real.log (k : ℝ))) *
          Real.log (Real.log (k : ℝ)) =
        (1 / α) * Real.log (N : ℝ) * Real.log (Real.log (k : ℝ)) := by
      field_simp [hlogk_pos.ne']
    rw [hlhs, hrhs] at hmul
    have hcoef_pos : 0 < c_sum / (16 * (Real.log 2) ^ 2) := by positivity
    have hdiv := div_le_div_of_nonneg_right hmul hcoef_pos.le
    have hlhs2 : (c_sum / (16 * (Real.log 2) ^ 2)) * (Real.log (k : ℝ)) ^ 3 /
          (c_sum / (16 * (Real.log 2) ^ 2)) = (Real.log (k : ℝ)) ^ 3 := by
      field_simp [hcoef_pos.ne']
    have hrhs2 : ((1 / α) * Real.log (N : ℝ) * Real.log (Real.log (k : ℝ))) /
          (c_sum / (16 * (Real.log 2) ^ 2)) =
        C_cubed * Real.log (N : ℝ) * Real.log (Real.log (k : ℝ)) := by
      dsimp only [C_cubed]
      field_simp [hα_pos.ne', hc_sum.ne', hlog2_pos.ne']
    linarith
  have hlogk_le_logN : Real.log (k : ℝ) ≤ Real.log (N : ℝ) := by
    have hk_elem := helem N hN_el
    exact hk_elem.trans helem_le
  have hllk_le_llN : Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log (N : ℝ)) :=
    Real.log_le_log hlogk_pos hlogk_le_logN
  have hcube_le_final : (Real.log (k : ℝ)) ^ 3 ≤
      C_cubed * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
    calc (Real.log (k : ℝ)) ^ 3
        ≤ C_cubed * Real.log (N : ℝ) * Real.log (Real.log (k : ℝ)) := h_chain_cube
      _ ≤ C_cubed * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hllk_le_llN (by positivity)
  have hrhs_cube_lt : C_cubed * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) <
      (C_final * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)) ^ 3 := by
    have hC_cube_lt : C_cubed < C_final ^ 3 := by
      have h1 : C_cubed ^ ((1 : ℝ) / 3) < C_final := by
        have hlt1 : C_cubed ^ ((1 : ℝ) / 3) < C_cubed ^ ((1 : ℝ) / 3) + 1 := by linarith
        exact hlt1.trans_le (le_max_right _ _)
      have hpow3 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 3 ≠ 0)
      have hcubed_eq : (C_cubed ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = C_cubed := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC_cubed_pos.le]
        norm_num
      linarith
    have hprod_pos : 0 < Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) :=
      mul_pos hlogN_pos hllN_pos
    have hpow_prod : ((Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
        Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le]
      norm_num
    calc C_cubed * Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))
        = C_cubed * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by ring
      _ < C_final ^ 3 * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
          mul_lt_mul_of_pos_right hC_cube_lt hprod_pos
      _ = (C_final * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)) ^ 3 := by
          rw [mul_pow, hpow_prod]
  have hcube_gt :
      (C_final * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)) ^ 3 <
        (Real.log (k : ℝ)) ^ 3 :=
    pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)
  linarith

/-- Big-O cube-root-logarithmic upper bound:
`log (longestEqualDivisorsRun N) = O((log N * log (log N)) ^ (1 / 3))`. -/
theorem log_longestEqualDivisorsRun_isBigO_cbrt :
    (fun N : ℕ ↦ Real.log (longestEqualDivisorsRun N : ℝ)) =O[atTop]
      fun N : ℕ ↦ (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3) := by
  obtain ⟨C, hC_pos, N₀, hN₀4, hbound⟩ := log_longestEqualDivisorsRun_le_cbrt
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨max N₀ 4, fun N hN ↦ ?_⟩⟩
  have hN_ge : N₀ ≤ N := (le_max_left N₀ 4).trans hN
  have hN4 : 4 ≤ N := (le_max_right N₀ 4).trans hN
  have h2_le : 2 ≤ longestEqualDivisorsRun N := two_le_longestEqualDivisorsRun hN4
  have hlog_nn : 0 ≤ Real.log (longestEqualDivisorsRun N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ longestEqualDivisorsRun N))
  have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hrhs_nn : 0 ≤ (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (mul_nonneg (by linarith) hllN_pos.le) _
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrhs_nn]
  exact hbound N hN_ge

end Papers.arxiv_2301_04464
