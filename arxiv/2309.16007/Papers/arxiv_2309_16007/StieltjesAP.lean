module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Muhammet Boran, John Byun, Zhangze Li, Steven J. Miller, Stephanie Reyes, "Sums of Powers of
Primes in Arithmetic Progression", arXiv:2309.16007 (v1), https://arxiv.org/abs/2309.16007v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_16007.Defs
public import Papers.arxiv_2309_16007.PrimeCountingAP
public import TauCeti.Order.Northcott.Stieltjes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Prime Counting Bridges and Stieltjes Integration in Arithmetic Progressions

This module bridges `Papers.arxiv_2309_16007.primeCountingAP` with `Nat.primeCountingMod`, derives
the arithmetic-progression Prime Number Theorem relative to `π(x) / φ(m)` (Eq. (1.4)), Siegel's
uniform bound (`2 ≤ x`), and Page's bound, and formalizes the discrete-difference and
Stieltjes-integral representations (Appendix 3.2, Eq. (3.1), Eq. (2.3)) of
Boran--Byun--Li--Miller--Reyes (`arXiv:2309.16007v1`).

## Main declarations

- `Papers.arxiv_2309_16007.primeCountingAP_eq_primeCountingMod`: bridge between `primeCountingAP`
  and `Nat.primeCountingMod`.
- `Papers.arxiv_2309_16007.primeCountingAP_isEquivalent_div_log`,
  `Papers.arxiv_2309_16007.primeCounting_isEquivalent_div_log`,
  `Papers.arxiv_2309_16007.primeCountingAP_isEquivalent_primeCounting_div`: Prime Number Theorem in
  arithmetic progressions (Eq. (1.4), `π(x; m, n) ~ π(x) / φ(m) ~ x / (φ(m) log x)`).
- `Papers.arxiv_2309_16007.exists_primeCountingAP_sub_logIntegral_bound`,
  `Papers.arxiv_2309_16007.exists_primeCountingAP_sub_logIntegral_isBigO`: de la Vallée Poussin /
  Siegel–Walfisz error bound (Eq. (2.1)) for `primeCountingAP`.
- `Papers.arxiv_2309_16007.exists_primeCountingAP_sub_logIntegral_exp_error`,
  `Papers.arxiv_2309_16007.exists_page_primeCountingAP_bound`: uniform Siegel and Page bounds
  (`x ≥ 2`).
- `Papers.arxiv_2309_16007.primeCountingAP_sub_pred_eq_ite`,
  `Papers.arxiv_2309_16007.sum_primesAP_eq_sum_Icc_mul_primeCountingAP_diff`: discrete indicator and
  summation identity (Appendix 3.2).
- `Papers.arxiv_2309_16007.primeCountingAPStieltjes`,
  `Papers.arxiv_2309_16007.setIntegral_Ioc_one_primeCountingAPStieltjes_eq_sum`,
  `Papers.arxiv_2309_16007.setIntegral_Icc_two_primeCountingAPStieltjes_eq_sum`,
  `Papers.arxiv_2309_16007.primePowerSumAP_eq_setIntegral_Ioc_one`: repaired Stieltjes integral
  representations (Eq. (3.1), Eq. (2.3)).
- `Papers.arxiv_2309_16007.setIntegral_Ioc_two_primeCountingAPStieltjes_eq_sum_of_not_modEq`,
  `Papers.arxiv_2309_16007.riemannStieltjesSum`,
  `Papers.arxiv_2309_16007.riemannStieltjesSum_const_one_primeCountingAP_three_two`,
  `Papers.arxiv_2309_16007.setIntegral_Ioc_two_primeCountingAPStieltjes_three_two_ne`: endpoint
  sharpness and counterexample showing why starting at `1` (or `[2, x]`) rather than `(2, x]` /
  `[2, x]` Riemann–Stieltjes sums is required when `2 ≡ n [MOD m]`.
- `Papers.arxiv_2309_16007.primePowerSumAP_eq_rpow_mul_sub_integral`: Abel summation / integration
  by parts formula `π_k(x; m, n) = x^k π(x; m, n) - k ∫_2^x t^(k-1) π(t; m, n) dt`.

## Source correspondence

`main.tex` (`arXiv:2309.16007v1`):
- Section 1.2 (Eq. (1.4), Page, Siegel): `primeCountingAP_isEquivalent_primeCounting_div`,
  `primeCountingAP_isEquivalent_div_log`, `exists_page_primeCountingAP_bound`,
  `exists_primeCountingAP_sub_logIntegral_exp_error`.
- Section 2.1 (Eq. (2.1), Eq. (2.3)):
  `exists_primeCountingAP_sub_logIntegral_isBigO`, `primePowerSumAP_eq_setIntegral_Ioc_one`,
  `primePowerSumAP_eq_rpow_mul_sub_integral`.
- Appendix 3.2 (Eq. (3.1)):
  `primeCountingAP_sub_pred_eq_ite`, `sum_primesAP_eq_sum_Icc_mul_primeCountingAP_diff`,
  `setIntegral_Ioc_one_primeCountingAPStieltjes_eq_sum`,
  `riemannStieltjesSum_const_one_primeCountingAP_three_two`.

## Formalization notes

Eq. (3.1) (and Eq. (2.3)) writes the Riemann–Stieltjes lower limit as `2`
(`∫_2^x f(t) dπ(t; m, n)`). Because `π(t; m, n)` jumps by `1` at `t = 2` whenever `2 ≡ n [MOD m]`
(for example `m = 3, n = 2`, where `gcd(3, 2) = 1`), any Riemann–Stieltjes sum on `[2, x]` misses
the `p = 2` term; replacing the lower limit by `1` (integrating over `(1, x]` or closed `[2, x]`)
gives the exact identity for all coprime positive integers `m, n`.
-/

public section

namespace Papers.arxiv_2309_16007

open Asymptotics Filter Finset MeasureTheory
open scoped Topology

/-! ### Bridges between `primeCountingAP` and `Nat.primeCountingMod` -/

/-- `primeCountingAP x m n` agrees identically with `TauCeti`'s `Nat.primeCountingMod x m n`. -/
theorem primeCountingAP_eq_primeCountingMod (x : ℝ) (m n : ℕ) :
    primeCountingAP x m n = Nat.primeCountingMod x m n := by
  rw [primeCountingMod_eq_card_primesLE_filter, primeCountingAP_def, primesAP_def]

/-- Prime Number Theorem for arithmetic progressions in terms of `primeCountingAP`: for `0 < m`
and `Nat.Coprime m n`, `π(x; m, n) ~ x / (φ(m) log x)` as `x → ∞`. -/
theorem primeCountingAP_isEquivalent_div_log {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    (fun x : ℝ ↦ (primeCountingAP x m n : ℝ)) ~[Filter.atTop]
      (fun x : ℝ ↦ x / ((m.totient : ℝ) * Real.log x)) := by
  simpa only [primeCountingAP_eq_primeCountingMod] using
    primeCountingMod_isEquivalent_div_log hm hcop

/-- Classical Prime Number Theorem `π(⌊x⌋₊) ~ x / log x` as `x → ∞`. -/
theorem primeCounting_isEquivalent_div_log :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[Filter.atTop]
      (fun x : ℝ ↦ x / Real.log x) := by
  have h := primeCountingAP_isEquivalent_div_log (m := 1) (n := 0) one_pos (Nat.coprime_one_left 0)
  simpa only [primeCountingAP_one_left, Nat.totient_one, Nat.cast_one, one_mul] using h

/-- Ratio Prime Number Theorem for arithmetic progressions: for `0 < m` and `Nat.Coprime m n`,
`π(x; m, n) ~ π(⌊x⌋₊) / φ(m)` as `x → ∞`. -/
theorem primeCountingAP_isEquivalent_primeCounting_div {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) :
    (fun x : ℝ ↦ (primeCountingAP x m n : ℝ)) ~[Filter.atTop]
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (m.totient : ℝ)) := by
  have h1 := primeCountingAP_isEquivalent_div_log hm hcop
  have h2 := primeCounting_isEquivalent_div_log
  have htot : (m.totient : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)).ne'
  have hdiv : (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (m.totient : ℝ)) ~[Filter.atTop]
      (fun x : ℝ ↦ x / ((m.totient : ℝ) * Real.log x)) := by
    have hmul :
        (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) * (m.totient : ℝ)⁻¹) ~[Filter.atTop]
          (fun x : ℝ ↦ (x / Real.log x) * (m.totient : ℝ)⁻¹) :=
      h2.mul (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ ↦ (m.totient : ℝ)⁻¹))
    have h1 := hmul.congr_left (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
    refine h1.congr_right (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← div_eq_mul_inv, div_div, mul_comm]
  exact h1.trans hdiv.symm

/-- Fixed-modulus de la Vallée Poussin / Siegel–Walfisz error bound for `primeCountingAP`: for
`0 < m` and `Nat.Coprime m n`, there exist `α > 0` and `C > 0` such that
`|π(x; m, n) - Li(x) / φ(m)| ≤ C x exp(-(1/2) α √(log x))` for all `x ≥ 2`. -/
theorem exists_primeCountingAP_sub_logIntegral_bound {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) :
    ∃ α > 0, ∃ C > 0, ∀ x ≥ 2,
      |(primeCountingAP x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ)| ≤
        C * x * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x)) := by
  simpa only [primeCountingAP_eq_primeCountingMod] using
    exists_primeCountingMod_sub_logIntegral_bound hm hcop

/-- Big-O formulation of the fixed-modulus error bound for `primeCountingAP`: for `0 < m` and
`Nat.Coprime m n`, there exists `α > 0` such that
`π(x; m, n) - Li(x) / φ(m) = O(x exp(-(1/2) α √(log x)))` as `x → ∞`. -/
theorem exists_primeCountingAP_sub_logIntegral_isBigO {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) :
    ∃ α > 0, (fun x : ℝ ↦
        (primeCountingAP x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ))
      =O[Filter.atTop] (fun x : ℝ ↦ x * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by
  simpa only [primeCountingAP_eq_primeCountingMod] using
    exists_primeCountingMod_sub_logIntegral_isBigO hm hcop

private lemma abs_primeCountingAP_sub_logIntegral_le_of_two_le {x : ℝ} (hx : 2 ≤ x) {m : ℕ}
    (hm : 1 ≤ m) (n : ℕ) :
    |(primeCountingAP x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ)| ≤
      (1 + 1 / Real.log 2) * x := by
  have hx0 : 0 ≤ x := by linarith
  have htot1 : (1 : ℝ) ≤ m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hpi_nn : (0 : ℝ) ≤ (primeCountingAP x m n : ℝ) := Nat.cast_nonneg _
  have hpi_le : (primeCountingAP x m n : ℝ) ≤ x := by
    have hcard : primeCountingAP x m n ≤ ⌊x⌋₊ := by
      rw [primeCountingAP_def, primesAP_def, Nat.primesLE_eq_filter_Icc_one]
      exact ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (by simp)
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hx0)
  have hli_nn : 0 ≤ TauCeti.Real.logIntegral x / (m.totient : ℝ) :=
    div_nonneg (TauCeti.Real.logIntegral_nonneg hx) (by positivity)
  have hli_le : TauCeti.Real.logIntegral x / (m.totient : ℝ) ≤ x / Real.log 2 := by
    have h1 : TauCeti.Real.logIntegral x ≤ (x - 2) / Real.log 2 := by
      rw [TauCeti.Real.logIntegral_def]
      simpa using TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two hx
    have h2 : (x - 2) / Real.log 2 ≤ x / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le
    exact (div_le_self (TauCeti.Real.logIntegral_nonneg hx) htot1).trans (h1.trans h2)
  rw [abs_le]
  have hrw : (1 + 1 / Real.log 2) * x = x + x / Real.log 2 := by ring
  rw [hrw]
  exact ⟨by linarith, by linarith⟩

/-- Uniform Siegel–Walfisz bound for `primeCountingAP` on `x ≥ 2`: for every `A > 0`, there exist
`C > 0` and `c > 0` such that `|π(x; m, n) - Li(x) / φ(m)| ≤ C x exp(-c √(log x))` whenever
`x ≥ 2`, `1 ≤ m ≤ (log x)^A`, and `Nat.Coprime m n`. -/
theorem exists_primeCountingAP_sub_logIntegral_exp_error (A : ℝ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x : ℝ), 2 ≤ x →
      ∀ (m : ℕ), 1 ≤ m → (m : ℝ) ≤ (Real.log x) ^ A →
      ∀ (n : ℕ), Nat.Coprime m n →
        |(primeCountingAP x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ)| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨C₁, c, hC₁_pos, hc_pos, hSW⟩ :=
    exists_primeCountingMod_sub_logIntegral_exp_error A hA
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_small : ℝ := (1 + 1 / Real.log 2) * Real.exp (c * Real.sqrt (Real.log 3))
  refine ⟨max C₁ C_small, c, lt_max_of_lt_left hC₁_pos, hc_pos, fun x hx m hm hm_le n hcop ↦ ?_⟩
  rw [primeCountingAP_eq_primeCountingMod]
  by_cases hx3 : 3 ≤ x
  · exact (hSW x hx3 m hm hm_le n hcop).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (Real.exp_pos _).le)
  · push Not at hx3
    have htriv :
        |(Nat.primeCountingMod x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ)| ≤
          (1 + 1 / Real.log 2) * x := by
      simpa only [← primeCountingAP_eq_primeCountingMod] using
        abs_primeCountingAP_sub_logIntegral_le_of_two_le hx hm n
    have hlog_le : Real.log x ≤ Real.log 3 := Real.log_le_log (by linarith) hx3.le
    have hexp_ge : 1 ≤ Real.exp (c * Real.sqrt (Real.log 3)) *
        Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hlog_le])
    calc
      |(Nat.primeCountingMod x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ)|
        ≤ ((1 + 1 / Real.log 2) * x) * 1 := by linarith
      _ ≤ ((1 + 1 / Real.log 2) * x) *
            (Real.exp (c * Real.sqrt (Real.log 3)) * Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = C_small * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
          dsimp only [C_small]; ring
      _ ≤ max C₁ C_small * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_right _ _

/-- Page's theorem (1935) for primes in arithmetic progressions: there exists `δ ∈ (0, 2)` and
`C > 0` such that `|π(x; m, n) - Li(x) / φ(m)| ≤ C x exp(-(log x)^δ)` for all `x ≥ 2`,
`1 ≤ m ≤ (log x)^(2 - δ)`, and `Nat.Coprime m n`. -/
theorem exists_page_primeCountingAP_bound :
    ∃ δ : ℝ, 0 < δ ∧ δ < 2 ∧ ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 2 ≤ x →
      ∀ (m : ℕ), 1 ≤ m → (m : ℝ) ≤ (Real.log x) ^ (2 - δ) →
      ∀ (n : ℕ), Nat.Coprime m n →
        |(primeCountingAP x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ)| ≤
          C * x * Real.exp (-(Real.log x) ^ δ) := by
  obtain ⟨C₁, c, hC₁_pos, hc_pos, hSW⟩ :=
    exists_primeCountingAP_sub_logIntegral_exp_error 2 (by norm_num)
  let δ : ℝ := 1 / 4
  let u₀ : ℝ := max 1 (c⁻¹ ^ 4)
  let X₀ : ℝ := max (Real.exp u₀) (Real.exp 1)
  have hX₀_ge2 : 2 ≤ X₀ := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact he2.trans (le_max_right _ _)
  let C_small : ℝ := (1 + 1 / Real.log 2) * Real.exp ((Real.log X₀) ^ δ)
  refine ⟨δ, by norm_num, by norm_num, max C₁ C_small, lt_max_of_lt_left hC₁_pos,
    fun x hx m hm hm_le n hcop ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hx_big : X₀ ≤ x
  · have hx_exp1 : Real.exp 1 ≤ x := (le_max_right _ _).trans hx_big
    have hlogx_ge1 : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_exp1
    have hx_expu : Real.exp u₀ ≤ x := (le_max_left _ _).trans hx_big
    have hlogx_geu : u₀ ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos u₀) hx_expu
    have hm_le2 : (m : ℝ) ≤ (Real.log x) ^ (2 : ℝ) :=
      hm_le.trans (Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (by norm_num [δ]))
    have hpow4 : c⁻¹ ^ 4 ≤ Real.log x := (le_max_right _ _).trans hlogx_geu
    have hsqrt_le : c⁻¹ ≤ (Real.log x) ^ (1 / 4 : ℝ) := by
      have hr : ((Real.log x) ^ (1 / 4 : ℝ)) ^ 4 = Real.log x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]
        norm_num
      refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
      rw [hr]
      exact hpow4
    have hpow_le : (Real.log x) ^ δ ≤ c * Real.sqrt (Real.log x) := by
      have h14 : (Real.log x) ^ δ * (Real.log x) ^ δ = Real.sqrt (Real.log x) := by
        rw [← Real.rpow_add hlogx_pos, Real.sqrt_eq_rpow]
        norm_num [δ]
      calc
        (Real.log x) ^ δ = c * (c⁻¹ * (Real.log x) ^ δ) := by field_simp [hc_pos.ne']
        _ ≤ c * ((Real.log x) ^ δ * (Real.log x) ^ δ) := by
            gcongr
        _ = c * Real.sqrt (Real.log x) := by rw [h14]
    have hexp : Real.exp (-c * Real.sqrt (Real.log x)) ≤ Real.exp (-(Real.log x) ^ δ) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (hSW x hx m hm hm_le2 n hcop).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hexp
        (Real.exp_pos _).le (by positivity))
  · push Not at hx_big
    have htriv := abs_primeCountingAP_sub_logIntegral_le_of_two_le hx hm n
    have hlog_le : Real.log x ≤ Real.log X₀ := Real.log_le_log (by linarith) hx_big.le
    have hpow_le : (Real.log x) ^ δ ≤ (Real.log X₀) ^ δ :=
      Real.rpow_le_rpow hlogx_pos.le hlog_le (by norm_num [δ])
    have hexp_ge : 1 ≤ Real.exp ((Real.log X₀) ^ δ) * Real.exp (-(Real.log x) ^ δ) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc
      |(primeCountingAP x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ)|
        ≤ ((1 + 1 / Real.log 2) * x) * 1 := by linarith
      _ ≤ ((1 + 1 / Real.log 2) * x) *
            (Real.exp ((Real.log X₀) ^ δ) * Real.exp (-(Real.log x) ^ δ)) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = C_small * x * Real.exp (-(Real.log x) ^ δ) := by
          dsimp only [C_small]; ring
      _ ≤ max C₁ C_small * x * Real.exp (-(Real.log x) ^ δ) := by
          gcongr; exact le_max_right _ _

/-! ### Discrete difference indicator and summation identity -/

/-- For an integer `k ≥ 1` and `m, n : ℕ`, the step `π(k; m, n) - π(k - 1; m, n)` equals `1` if
`k` is a prime congruent to `n` modulo `m`, and `0` otherwise. -/
theorem primeCountingAP_sub_pred_eq_ite {k : ℕ} (hk : 1 ≤ k) (m n : ℕ) :
    (primeCountingAP (k : ℝ) m n : ℝ) - (primeCountingAP ((k - 1 : ℕ) : ℝ) m n : ℝ) =
      if k.Prime ∧ k ≡ n [MOD m] then 1 else 0 := by
  have hsub : primesAP (k - 1 : ℕ) m n ⊆ primesAP k m n := by
    refine primesAP_mono ?_ m n
    exact_mod_cast Nat.sub_le k 1
  have hdiff : primesAP k m n \ primesAP (k - 1 : ℕ) m n =
      if k.Prime ∧ k ≡ n [MOD m] then {k} else ∅ := by
    ext p
    simp only [Finset.mem_sdiff, mem_primesAP_iff]
    split_ifs with hcond
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hp, hpk, hmod⟩, hnot⟩
        have hle : p ≤ k := by exact_mod_cast hpk
        by_contra hne
        apply hnot
        refine ⟨hp, ?_, hmod⟩
        have hlt : p ≤ k - 1 := by omega
        exact_mod_cast hlt
      · intro hpk
        rw [hpk]
        refine ⟨⟨hcond.1, le_rfl, hcond.2⟩, ?_⟩
        rintro ⟨_, hle, _⟩
        have hle' : k ≤ k - 1 := by exact_mod_cast hle
        omega
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨⟨hp, hpk, hmod⟩, hnot⟩
      have hle : p ≤ k := by exact_mod_cast hpk
      have hpeq : p = k := by
        by_contra hne
        apply hnot
        refine ⟨hp, ?_, hmod⟩
        have hlt : p ≤ k - 1 := by omega
        exact_mod_cast hlt
      subst hpeq
      exact hcond ⟨hp, hmod⟩
  rw [primeCountingAP_def, primeCountingAP_def, ← Nat.cast_sub (Finset.card_le_card hsub),
    ← Finset.card_sdiff_of_subset hsub, hdiff]
  split_ifs <;> simp

/-- Real-subtraction form of `primeCountingAP_sub_pred_eq_ite`: for `1 ≤ k` and `m, n : ℕ`,
`π(k; m, n) - π((k : ℝ) - 1; m, n)` equals `1` if `k` is a prime congruent to `n` modulo `m`,
and `0` otherwise. -/
theorem primeCountingAP_sub_real_pred_eq_ite {k : ℕ} (hk : 1 ≤ k) (m n : ℕ) :
    (primeCountingAP (k : ℝ) m n : ℝ) - (primeCountingAP ((k : ℝ) - 1) m n : ℝ) =
      if k.Prime ∧ k ≡ n [MOD m] then 1 else 0 := by
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [← hcast]
  exact primeCountingAP_sub_pred_eq_ite hk m n

/-- Discrete prime-sum representation: for any `f : ℝ → ℝ`, `x : ℝ`, and `m, n : ℕ`,
`∑_{p ≤ x, p ≡ n [MOD m]} f(p) = ∑_{i=2}^{⌊x⌋₊} f(i) (π(i; m, n) - π(i - 1; m, n))`. -/
theorem sum_primesAP_eq_sum_Icc_mul_primeCountingAP_diff (f : ℝ → ℝ) (x : ℝ) (m n : ℕ) :
    ∑ p ∈ primesAP x m n, f p =
      ∑ i ∈ Finset.Icc 2 ⌊x⌋₊,
        f i * ((primeCountingAP (i : ℝ) m n : ℝ) - (primeCountingAP ((i : ℝ) - 1) m n : ℝ)) := by
  have hfilter : primesAP x m n =
      (Finset.Icc 2 ⌊x⌋₊).filter (fun i ↦ i.Prime ∧ i ≡ n [MOD m]) := by
    ext p
    simp only [mem_primesAP_iff_le_floor, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hp, hle, hmod⟩ ↦ ⟨⟨hp.two_le, hle⟩, hp, hmod⟩,
      fun ⟨⟨_, hle⟩, hp, hmod⟩ ↦ ⟨hp, hle, hmod⟩⟩
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [primeCountingAP_sub_real_pred_eq_ite (by omega) m n]
  split_ifs <;> simp

/-! ### Stieltjes measure and Riemann–Stieltjes integration -/

private structure PrimeAPIndex (m n : ℕ) where
  val : ℕ
  prime : val.Prime
  modEq : val ≡ n [MOD m]

private instance instNorthcottPrimeAPIndex (m n : ℕ) :
    Northcott (fun p : PrimeAPIndex m n ↦ p.val) where
  finite_le B := by
    refine ((Set.finite_le_nat B).preimage ?_).to_subtype
    intro a _ b _ hab
    rcases a with ⟨va, pa, ma⟩
    rcases b with ⟨vb, pb, mb⟩
    subst hab
    rfl

private lemma primeCountingAP_eq_summatory (m n : ℕ) (x : ℝ) :
    (primeCountingAP x m n : ℝ) =
      TauCeti.summatory (fun p : PrimeAPIndex m n ↦ p.val) (fun _ ↦ (1 : ℝ)) x := by
  rw [TauCeti.summatory_apply, Finset.sum_const, nsmul_eq_mul, mul_one, primeCountingAP_def]
  congr 1
  refine Finset.card_bij (fun p _ ↦ ⟨p, ?_, ?_⟩) ?_ ?_ ?_
  · exact (mem_primesAP_iff.mp ‹_›).1
  · exact (mem_primesAP_iff.mp ‹_›).2.2
  · intro p hp
    rw [TauCeti.mem_normLE]
    exact (mem_primesAP_iff.mp hp).2.1
  · intro a _ b _ h
    exact congrArg PrimeAPIndex.val h
  · intro q hq
    refine ⟨q.val, mem_primesAP_iff.mpr ⟨q.prime, (TauCeti.mem_normLE _).mp hq, q.modEq⟩, ?_⟩
    cases q; rfl

/-- The prime counting function `t ↦ π(t; m, n)` bundled as a `StieltjesFunction ℝ`. -/
@[expose] noncomputable def primeCountingAPStieltjes (m n : ℕ) : StieltjesFunction ℝ where
  toFun t := (primeCountingAP t m n : ℝ)
  mono' _ _ hxy := Nat.cast_le.mpr (primeCountingAP_mono hxy m n)
  right_continuous' t := by
    have heq : (fun u : ℝ ↦ (primeCountingAP u m n : ℝ)) =
        TauCeti.summatory (fun p : PrimeAPIndex m n ↦ p.val) (fun _ ↦ (1 : ℝ)) :=
      funext (primeCountingAP_eq_summatory m n)
    rw [heq]
    exact TauCeti.continuousWithinAt_summatory_Ici _ _ t

@[simp]
theorem primeCountingAPStieltjes_apply (m n : ℕ) (x : ℝ) :
    primeCountingAPStieltjes m n x = (primeCountingAP x m n : ℝ) := rfl

private lemma primeCountingAPStieltjes_eq_summatoryStieltjes (m n : ℕ) :
    primeCountingAPStieltjes m n =
      TauCeti.summatoryStieltjes (fun p : PrimeAPIndex m n ↦ p.val) (fun _ ↦ zero_le_one) := by
  ext x
  rw [primeCountingAPStieltjes_apply, TauCeti.summatoryStieltjes_apply]
  exact primeCountingAP_eq_summatory m n x

/-- Stieltjes integral identity on `(1, x]`: integrating `f` over `Set.Ioc 1 x` against the
Stieltjes measure of `π(·; m, n)` equals `∑_{p ≤ x, p ≡ n [MOD m]} f(p)` for all `f : ℝ → ℝ`,
`x : ℝ`, and `m, n : ℕ`. -/
theorem setIntegral_Ioc_one_primeCountingAPStieltjes_eq_sum (f : ℝ → ℝ) (x : ℝ) (m n : ℕ) :
    ∫ t in Set.Ioc (1 : ℝ) x, f t ∂(primeCountingAPStieltjes m n).measure =
      ∑ p ∈ primesAP x m n, f p := by
  rw [primeCountingAPStieltjes_eq_summatoryStieltjes,
    TauCeti.setIntegral_Ioc_summatoryStieltjes_of_lt (N := fun p : PrimeAPIndex m n ↦ p.val)
      (fun _ ↦ zero_le_one) f (a := 1) (fun p ↦ by exact_mod_cast p.prime.one_lt) x,
    TauCeti.summatory_apply]
  refine Finset.sum_bij (fun q _ ↦ q.val) (fun q hq ↦ ?_) (fun a _ b _ h ↦ ?_)
    (fun p hp ↦ ?_) (fun q _ ↦ by simp)
  · exact mem_primesAP_iff.mpr ⟨q.prime, (TauCeti.mem_normLE _).mp hq, q.modEq⟩
  · cases a; cases b; simp only at h; subst h; rfl
  · have hp' := mem_primesAP_iff.mp hp
    exact ⟨⟨p, hp'.1, hp'.2.2⟩, (TauCeti.mem_normLE _).mpr hp'.2.1, rfl⟩

/-- Closed-interval `[2, x]` Stieltjes integral identity: for any `f : ℝ → ℝ`, `x ≥ 2`, and
`m, n : ℕ`, integrating `f` over `Set.Icc 2 x` against the Stieltjes measure of `π(·; m, n)`
equals `∑_{p ≤ x, p ≡ n [MOD m]} f(p)`. -/
theorem setIntegral_Icc_two_primeCountingAPStieltjes_eq_sum (f : ℝ → ℝ) {x : ℝ} (hx : 2 ≤ x)
    (m n : ℕ) :
    ∫ t in Set.Icc (2 : ℝ) x, f t ∂(primeCountingAPStieltjes m n).measure =
      ∑ p ∈ primesAP x m n, f p := by
  have hIoc_eq : Set.Ioc (1 : ℝ) x = Set.Icc (2 : ℝ) x ∪ Set.Ioo (1 : ℝ) 2 := by
    ext t
    simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Icc, Set.mem_Ioo]
    constructor
    · intro ht
      rcases lt_or_ge t 2 with ht2 | ht2
      · exact Or.inr ⟨ht.1, ht2⟩
      · exact Or.inl ⟨ht2, ht.2⟩
    · rintro (⟨h2t, htx⟩ | ⟨h1t, ht2⟩)
      · exact ⟨by linarith, htx⟩
      · exact ⟨h1t, by linarith⟩
  have hdisj : Disjoint (Set.Icc (2 : ℝ) x) (Set.Ioo (1 : ℝ) 2) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.1 h2.2
  have hmeas_zero : (primeCountingAPStieltjes m n).measure (Set.Ioo (1 : ℝ) 2) = 0 := by
    have hIoc0 : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 → b < 2 →
        (primeCountingAPStieltjes m n).measure (Set.Ioc a b) = 0 := by
      intro a b _ _ _ hb2
      rw [StieltjesFunction.measure_Ioc, primeCountingAPStieltjes_apply,
        primeCountingAPStieltjes_apply]
      have ha2 : a < 2 := by linarith
      rw [primeCountingAP_of_lt_two ha2, primeCountingAP_of_lt_two hb2, sub_self,
        ENNReal.ofReal_zero]
    have hIoo_union : Set.Ioo (1 : ℝ) 2 =
        ⋃ k : ℕ, Set.Ioc (1 : ℝ) (2 - (1 : ℝ) / (k + 2)) := by
      ext t
      simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro ⟨h1t, ht2⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ht2)
        refine ⟨k, h1t, ?_⟩
        have hle : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · rintro ⟨k, h1t, htk⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        exact ⟨h1t, by linarith⟩
    rw [hIoo_union]
    exact measure_iUnion_null fun k ↦
      hIoc0 1 (2 - 1 / ((k : ℝ) + 2)) le_rfl
        (by
          have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith)
        (by
          have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
          linarith)
        (by
          have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
          linarith)
  have hrestr : (primeCountingAPStieltjes m n).measure.restrict (Set.Ioc (1 : ℝ) x) =
      (primeCountingAPStieltjes m n).measure.restrict (Set.Icc (2 : ℝ) x) := by
    rw [hIoc_eq, Measure.restrict_union hdisj measurableSet_Ioo,
      Measure.restrict_eq_zero.mpr hmeas_zero, add_zero]
  rw [← setIntegral_Ioc_one_primeCountingAPStieltjes_eq_sum f x m n, hrestr]

/-- Stieltjes integral representation of `primePowerSumAP`: for all `k, x : ℝ` and `m, n : ℕ`,
`π_k(x; m, n) = ∫_{(1, x]} t^k dπ(t; m, n)`. -/
theorem primePowerSumAP_eq_setIntegral_Ioc_one (k x : ℝ) (m n : ℕ) :
    primePowerSumAP k x m n =
      ∫ t in Set.Ioc (1 : ℝ) x, t ^ k ∂(primeCountingAPStieltjes m n).measure := by
  rw [setIntegral_Ioc_one_primeCountingAPStieltjes_eq_sum, primePowerSumAP_def]

/-- When `2` is not congruent to `n` modulo `m`, integrating `f` over `(2, x]` against the
Stieltjes measure of `π(·; m, n)` equals `∑_{p ≤ x, p ≡ n [MOD m]} f(p)` for all `x : ℝ`. -/
theorem setIntegral_Ioc_two_primeCountingAPStieltjes_eq_sum_of_not_modEq (f : ℝ → ℝ) (x : ℝ)
    {m n : ℕ} (h2 : ¬ 2 ≡ n [MOD m]) :
    ∫ t in Set.Ioc (2 : ℝ) x, f t ∂(primeCountingAPStieltjes m n).measure =
      ∑ p ∈ primesAP x m n, f p := by
  rw [primeCountingAPStieltjes_eq_summatoryStieltjes,
    TauCeti.setIntegral_Ioc_summatoryStieltjes_of_lt (N := fun p : PrimeAPIndex m n ↦ p.val)
      (fun _ ↦ zero_le_one) f (a := 2) (fun p ↦ by
        have hge2 := p.prime.two_le
        have hne2 : p.val ≠ 2 := fun hp2 ↦ h2 (hp2 ▸ p.modEq)
        exact_mod_cast (by omega : 2 < p.val)) x,
    TauCeti.summatory_apply]
  refine Finset.sum_bij (fun q _ ↦ q.val) (fun q hq ↦ ?_) (fun a _ b _ h ↦ ?_)
    (fun p hp ↦ ?_) (fun q _ ↦ by simp)
  · exact mem_primesAP_iff.mpr ⟨q.prime, (TauCeti.mem_normLE _).mp hq, q.modEq⟩
  · cases a; cases b; simp only at h; subst h; rfl
  · have hp' := mem_primesAP_iff.mp hp
    exact ⟨⟨p, hp'.1, hp'.2.2⟩, (TauCeti.mem_normLE _).mpr hp'.2.1, rfl⟩

/-- Tagged Riemann–Stieltjes sum `∑_{i=1}^N f(t_i) (g(x_i) - g(x_{i-1}))` associated with
partition points `x : Fin (N + 1) → ℝ` and sample tags `t : Fin N → ℝ`. -/
noncomputable def riemannStieltjesSum (f g : ℝ → ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ) (t : Fin N → ℝ) :
    ℝ :=
  ∑ i : Fin N, f (t i) * (g (x i.succ) - g (x i.castSucc))

theorem riemannStieltjesSum_def (f g : ℝ → ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ) (t : Fin N → ℝ) :
    riemannStieltjesSum f g x t = ∑ i : Fin N, f (t i) * (g (x i.succ) - g (x i.castSucc)) := by
  rfl

/-- Telescoping property of `riemannStieltjesSum` for the constant integrand `f = 1`. -/
theorem riemannStieltjesSum_const_one (g : ℝ → ℝ) {N : ℕ} (x : Fin (N + 1) → ℝ)
    (t : Fin N → ℝ) :
    riemannStieltjesSum (fun _ ↦ 1) g x t = g (x ⟨N, Nat.lt_succ_self N⟩) - g (x 0) := by
  simp only [riemannStieltjesSum, one_mul]
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum_cast : (∑ i : Fin k, (g (x i.castSucc.succ) - g (x i.castSucc.castSucc))) =
        g (x ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩) - g (x 0) := by
      have hsub := ih (fun i ↦ x i.castSucc) (fun i ↦ t i.castSucc)
      simpa only [Fin.castSucc_succ, Fin.castSucc_zero, Fin.castSucc_mk] using hsub
    rw [hsum_cast]
    have hlast : (Fin.last k).succ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
    have hcast :
        (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : Fin (k + 2)) = (Fin.last k).castSucc :=
      rfl
    rw [hlast, hcast]
    ring

/-- Left-endpoint jump witness at `p = 2`: for `m = 3` and `n = 2` (coprime positive integers),
every tagged Riemann–Stieltjes sum of `f = 1` against `π(·; 3, 2)` over any partition `x` of
`[2, 5]` (`x 0 = 2`, `x (N + 1) = 5`) equals `1`, whereas `π(5; 3, 2) = 2` (since both `2` and
`5` are primes congruent to `2` modulo `3`). -/
theorem riemannStieltjesSum_const_one_primeCountingAP_three_two {N : ℕ}
    (x : Fin (N + 2) → ℝ) (hx0 : x 0 = 2) (hxN : x ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ = 5)
    (t : Fin (N + 1) → ℝ) :
    0 < (3 : ℕ) ∧ 0 < (2 : ℕ) ∧ Nat.Coprime 3 2 ∧
      riemannStieltjesSum (fun _ ↦ 1) (fun u ↦ (primeCountingAP u 3 2 : ℝ)) x t = 1 ∧
      (primeCountingAP 5 3 2 : ℝ) = 2 ∧
      riemannStieltjesSum (fun _ ↦ 1) (fun u ↦ (primeCountingAP u 3 2 : ℝ)) x t ≠
        (primeCountingAP 5 3 2 : ℝ) := by
  have hpi2 : primeCountingAP 2 3 2 = 1 := by
    have hs : primesAP 2 3 2 = {2} := by
      rw [primesAP_def, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
      decide
    rw [primeCountingAP_def, hs, Finset.card_singleton]
  have hpi5 : primeCountingAP 5 3 2 = 2 := by
    have hs : primesAP 5 3 2 = {2, 5} := by
      rw [primesAP_def, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num]
      decide
    rw [primeCountingAP_def, hs]
    decide
  have hrs : riemannStieltjesSum (fun _ ↦ 1) (fun u ↦ (primeCountingAP u 3 2 : ℝ)) x t = 1 := by
    rw [riemannStieltjesSum_const_one, hx0, hxN, hpi5, hpi2]
    norm_num
  refine ⟨by decide, by decide, by decide, hrs, by rw [hpi5]; norm_num, ?_⟩
  rw [hrs, hpi5]
  norm_num

/-- Half-open `(2, 5]` Stieltjes integral evaluation for `m = 3, n = 2`: integrating `1` over
`Set.Ioc 2 5` against the Stieltjes measure of `π(·; 3, 2)` yields `1`, while `π(5; 3, 2) = 2`. -/
theorem setIntegral_Ioc_two_primeCountingAPStieltjes_three_two_ne :
    ∫ _ in Set.Ioc (2 : ℝ) 5, (1 : ℝ) ∂(primeCountingAPStieltjes 3 2).measure = 1 ∧
      (primeCountingAP 5 3 2 : ℝ) = 2 := by
  have hpi2 : primeCountingAP 2 3 2 = 1 := by
    have hs : primesAP 2 3 2 = {2} := by
      rw [primesAP_def, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
      decide
    rw [primeCountingAP_def, hs, Finset.card_singleton]
  have hpi5 : primeCountingAP 5 3 2 = 2 := by
    have hs : primesAP 5 3 2 = {2, 5} := by
      rw [primesAP_def, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num]
      decide
    rw [primeCountingAP_def, hs]
    decide
  have hint : ∫ _ in Set.Ioc (2 : ℝ) 5, (1 : ℝ) ∂(primeCountingAPStieltjes 3 2).measure = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      StieltjesFunction.measure_Ioc, primeCountingAPStieltjes_apply, primeCountingAPStieltjes_apply,
      hpi5, hpi2]
    norm_num
  exact ⟨hint, by rw [hpi5]; norm_num⟩

/-! ### Abel summation / integration by parts for `primePowerSumAP` -/

/-- Abel summation identity for `π_k(x; m, n)`: for any `k : ℝ`, `x ≥ 2`, and `m, n : ℕ`,
`π_k(x; m, n) = x ^ k * π(x; m, n) - k * ∫ t in 2..x, t ^ (k - 1) * π(t; m, n)`. -/
theorem primePowerSumAP_eq_rpow_mul_sub_integral (k : ℝ) {x : ℝ} (hx : 2 ≤ x) (m n : ℕ) :
    primePowerSumAP k x m n =
      x ^ k * (primeCountingAP x m n : ℝ) -
        k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * (primeCountingAP t m n : ℝ) := by
  let a : ℕ → ℝ := fun j ↦ if j.Prime ∧ j ≡ n [MOD m] then 1 else 0
  have hpartial : ∀ t : ℝ, partialSum a t = (primeCountingAP t m n : ℝ) := by
    intro t
    rw [partialSum_def, primeCountingAP_def, primesAP_def, Nat.primesLE_eq_filter_Icc_one,
      Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]
    split_ifs <;> simp_all
  have hf_diff : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ k) (Set.Icc (1 : ℝ) x) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (Real.contDiffAt_rpow_const (p := k) (Or.inl ht0)).contDiffWithinAt
  have habel := abel_summation_formula a (f := fun t : ℝ ↦ t ^ k) (x := 1) (y := x)
    (by linarith) hf_diff
  have hlhs : ∑ j ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun j : ℕ ↦ (1 : ℝ) < (j : ℝ)),
      a j * (j : ℝ) ^ k = primePowerSumAP k x m n := by
    have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun j : ℕ ↦ (1 : ℝ) < (j : ℝ)) =
        (Finset.Icc 1 ⌊x⌋₊).erase 1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hj1, hjx⟩, h1j⟩
        have hj1' : 1 < j := by exact_mod_cast h1j
        exact ⟨by omega, hj1, hjx⟩
      · rintro ⟨hne1, hj1, hjx⟩
        have h1j : 1 < j := by omega
        exact ⟨⟨hj1, hjx⟩, by exact_mod_cast h1j⟩
    have h1_zero : a 1 * ((1 : ℕ) : ℝ) ^ k = 0 := by simp [a, Nat.not_prime_one]
    have hsum_add : ∑ j ∈ (Finset.Icc 1 ⌊x⌋₊).erase 1, a j * (j : ℝ) ^ k =
        ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, a j * (j : ℝ) ^ k := by
      by_cases h1 : 1 ∈ Finset.Icc 1 ⌊x⌋₊
      · rw [← Finset.add_sum_erase _ _ h1, h1_zero, zero_add]
      · rw [Finset.erase_eq_of_notMem h1]
    rw [hfilt, hsum_add, primePowerSumAP_def, primesAP_def, Nat.primesLE_eq_filter_Icc_one,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]
    split_ifs <;> simp_all
  have hmono_pi : Monotone (fun t : ℝ ↦ (primeCountingAP t m n : ℝ)) :=
    fun _ _ hxy ↦ Nat.cast_le.mpr (primeCountingAP_mono hxy m n)
  have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (k - 1)) (Set.Icc (1 : ℝ) x) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (Real.continuousAt_rpow_const t (k - 1) (Or.inl ht0)).continuousWithinAt
  have hint_12 : IntervalIntegrable (fun t : ℝ ↦ t ^ (k - 1) * (primeCountingAP t m n : ℝ))
      volume 1 2 := by
    have h12 : Set.uIcc (1 : ℝ) 2 ⊆ Set.Icc (1 : ℝ) x := by
      rw [Set.uIcc_of_le one_le_two]; exact Set.Icc_subset_Icc_right hx
    simpa [mul_comm] using (hmono_pi.intervalIntegrable (a := 1) (b := 2)).mul_continuousOn
      (hrpow_cont.mono h12)
  have hint_2x : IntervalIntegrable (fun t : ℝ ↦ t ^ (k - 1) * (primeCountingAP t m n : ℝ))
      volume 2 x := by
    have h2x : Set.uIcc (2 : ℝ) x ⊆ Set.Icc (1 : ℝ) x := by
      rw [Set.uIcc_of_le hx]; exact Set.Icc_subset_Icc_left one_le_two
    simpa [mul_comm] using (hmono_pi.intervalIntegrable (a := 2) (b := x)).mul_continuousOn
      (hrpow_cont.mono h2x)
  have hint_12_zero :
      ∫ t in (1 : ℝ)..2, t ^ (k - 1) * (primeCountingAP t m n : ℝ) = 0 := by
    rw [intervalIntegral.integral_of_le one_le_two, integral_Ioc_eq_integral_Ioo]
    have hzero : ∀ t ∈ Set.Ioo (1 : ℝ) 2,
        t ^ (k - 1) * (primeCountingAP t m n : ℝ) = 0 := fun t ht ↦ by
      rw [primeCountingAP_of_lt_two ht.2, Nat.cast_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero]
  have hint_eq : ∫ t in (1 : ℝ)..x, partialSum a t * deriv (fun u : ℝ ↦ u ^ k) t =
      k * ∫ t in (2 : ℝ)..x, t ^ (k - 1) * (primeCountingAP t m n : ℝ) := by
    have hcongr : ∫ t in (1 : ℝ)..x, partialSum a t * deriv (fun u : ℝ ↦ u ^ k) t =
        ∫ t in (1 : ℝ)..x, k * (t ^ (k - 1) * (primeCountingAP t m n : ℝ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by linarith : (1 : ℝ) ≤ x)] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      rw [hpartial t, (Real.hasDerivAt_rpow_const (p := k) (Or.inl ht0)).deriv]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add_adjacent_intervals hint_12 hint_2x, hint_12_zero, zero_add]
  rw [hlhs, hpartial x, hpartial 1, primeCountingAP_of_lt_two one_lt_two, Nat.cast_zero,
    zero_mul, sub_zero, hint_eq] at habel
  linarith [habel]

end Papers.arxiv_2309_16007
