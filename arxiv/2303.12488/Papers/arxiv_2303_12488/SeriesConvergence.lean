/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the distribution function of a strictly stable law at large X", arXiv:2303.12488,
   https://arxiv.org/abs/2303.12488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12488.AsymptoticExpansion

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Series Convergence and Divergence Regimes (Corollary 1)

This module formalizes Corollary 1 (Eqs. (14)–(16)) across `\alpha < 1`, `\alpha = 1`, and
`\alpha > 1`, together with the `O(|x|^{-\alpha N})` asymptotic expansion for `1 < \alpha \le 2`.

## Main declarations

* `Papers.arxiv_2303_12488.stableFormCCDFSeriesTerm`: `n`-th term of the large-`x` CDF power
  series.
* `Papers.arxiv_2303_12488.hasSum_one_sub_stableFormCCDF_of_lt_one`,
  `Papers.arxiv_2303_12488.hasSum_stableFormCCDF_of_lt_one`,
  `Papers.arxiv_2303_12488.stableFormCCDF_eq_tsum_of_lt_one`: Corollary 1 Item 1, proving global
  `x ≠ 0` convergence for all `0 < α < 1` and all `|θ| ≤ 1` (including the one-sided endpoints
  `θ = ±1`).
* `Papers.arxiv_2303_12488.hasSum_stableFormCCDF_one_eq_tsum`,
  `Papers.arxiv_2303_12488.tendsto_stableFormCCDFSeriesSum_one_of_abs_eq_one`,
  `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesSum_one`,
  `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesTerm_one`,
  `Papers.arxiv_2303_12488.not_summable_stableFormCCDFSeriesTerm_one`: Corollary 1 Item 2,
  convergence for `1 < |x|`, conditional partial-sum convergence on `|x| = 1`, and partial-sum
  divergence / termwise non-vanishing for `0 < |x| < 1` when `|θ| < 1`.
* `Papers.arxiv_2303_12488.tendsto_stableFormCCDFSeriesSum_of_one_lt_of_eq`,
  `Papers.arxiv_2303_12488.summable_stableFormCCDFSeriesTerm_of_one_lt_of_eq`,
  `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesTerm_of_one_lt_of_ne`,
  `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesSum_of_one_lt_of_ne`,
  `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesSum_of_one_lt_iff`,
  `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesTerm_of_one_lt_iff`,
  `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesSum_of_one_lt`,
  `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesTerm_of_one_lt`,
  `Papers.arxiv_2303_12488.not_summable_stableFormCCDFSeriesTerm_of_one_lt_of_ne`,
  `Papers.arxiv_2303_12488.not_summable_stableFormCCDFSeriesTerm_of_one_lt_iff`,
  `Papers.arxiv_2303_12488.not_summable_stableFormCCDFSeriesTerm_of_one_lt`,
  `Papers.arxiv_2303_12488.isBigO_stableFormCCDF_sub_approx`: Corollary 1 Item 3, exact
  partial-sum divergence criterion `θ * sign x ≠ 2 / α - 1`, endpoint vanishing at
  `θ * sign x = 2 / α - 1`, and `O(|x|^{-α N})` asymptotic expansion for all `1 < α ≤ 2` and
  `|θ| ≤ min 1 (2 / α - 1)`.

## Source correspondence

* `cdf_x2inf_eng.tex` (`arXiv:2303.12488v1`):
  * Section 2, Corollary 1 Item 1:
    `Papers.arxiv_2303_12488.hasSum_stableFormCCDF_of_lt_one`,
    `Papers.arxiv_2303_12488.stableFormCCDF_eq_tsum_of_lt_one`.
  * Section 2, Corollary 1 Item 2:
    `Papers.arxiv_2303_12488.hasSum_stableFormCCDF_one_eq_tsum`,
    `Papers.arxiv_2303_12488.tendsto_stableFormCCDFSeriesSum_one_of_abs_eq_one`,
    `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesSum_one`,
    `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesTerm_one`,
    `Papers.arxiv_2303_12488.not_summable_stableFormCCDFSeriesTerm_one`.
  * Section 2, Corollary 1 Item 3:
    `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesSum_of_one_lt`,
    `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesSum_of_one_lt_of_ne`,
    `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesSum_of_one_lt_iff`,
    `Papers.arxiv_2303_12488.not_tendsto_stableFormCCDFSeriesTerm_of_one_lt_iff`,
    `Papers.arxiv_2303_12488.tendsto_stableFormCCDFSeriesSum_of_one_lt_of_eq`,
    `Papers.arxiv_2303_12488.summable_stableFormCCDFSeriesTerm_of_one_lt_of_eq`,
    `Papers.arxiv_2303_12488.isBigO_stableFormCCDF_sub_approx`.

## Formalization Notes

* In Corollary 1 Item 2 (`arXiv:2303.12488v1`, line 219), the proof claims divergence at
  `|x| \le 1` when `\alpha = 1`, whereas at `|x| = 1` the partial sums converge via Dirichlet's
  test (`tendsto_stableFormCCDFSeriesSum_one_of_abs_eq_one`); partial-sum divergence holds on
  `0 < |x| < 1` (`not_tendsto_stableFormCCDFSeriesSum_one`).
* In Corollary 1 Item 3 (`arXiv:2303.12488v1`, line 186), the series is stated to diverge for any
  admissible `\theta` when `\alpha > 1`; at the upper skewness boundary
  `\theta * \mathrm{sign}(x) = 2 / \alpha - 1` (i.e. `\theta = 2 / \alpha - 1` for `x > 0`,
  `\theta = -(2 / \alpha - 1)` for `x < 0`, or `\alpha = 2, \theta = 0`),
  `\sin((\pi/2)\alpha n(1 + \theta^*)) = \sin(\pi n) = 0` for every `n`, so every term vanishes
  identically and the partial sums converge to `0`
  (`tendsto_stableFormCCDFSeriesSum_of_one_lt_of_eq`,
  `summable_stableFormCCDFSeriesTerm_of_one_lt_of_eq`). Sequential partial-sum divergence (as well
  as termwise non-vanishing and non-summability) holds if and only if
  `\theta * \mathrm{sign}(x) \ne 2 / \alpha - 1`
  (`not_tendsto_stableFormCCDFSeriesSum_of_one_lt_iff`), covering both `|\theta| < 2 / \alpha - 1`
  and the opposite-sign endpoint `\theta * \mathrm{sign}(x) = -(2 / \alpha - 1)` for
  `1 < \alpha < 2`.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2303_12488

/-! ### Series terms and Gamma-to-factorial asymptotics -/

/-- Individual `n`-th term of the large-`x` power series (Eq. (5)) for the Form ``C''
CDF. Note that the `n = 0` term vanishes identically because `\sin 0 = 0`. -/
def stableFormCCDFSeriesTerm (x α θ : ℝ) (n : ℕ) : ℝ :=
  Real.pi⁻¹ * ((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) *
    Real.Gamma (α * (n : ℝ)) * Real.sin (Real.pi / 2 * α * (n : ℝ) * (1 + θ)) *
    x ^ (-(α * (n : ℝ))))

theorem stableFormCCDFSeriesTerm_def (x α θ : ℝ) (n : ℕ) :
    stableFormCCDFSeriesTerm x α θ n =
      Real.pi⁻¹ * ((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) *
        Real.Gamma (α * (n : ℝ)) * Real.sin (Real.pi / 2 * α * (n : ℝ) * (1 + θ)) *
        x ^ (-(α * (n : ℝ)))) := by
  rw [stableFormCCDFSeriesTerm]

@[simp]
theorem stableFormCCDFSeriesTerm_zero (x α θ : ℝ) :
    stableFormCCDFSeriesTerm x α θ 0 = 0 := by
  simp [stableFormCCDFSeriesTerm]

theorem stableFormCCDFSeriesSum_eq_sum_range (x α θ : ℝ) (N : ℕ) :
    stableFormCCDFSeriesSum x α θ N =
      ∑ n ∈ Finset.range N, stableFormCCDFSeriesTerm x α θ n := by
  rw [stableFormCCDFSeriesSum_def, Finset.mul_sum]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hN1,
      stableFormCCDFSeriesTerm_zero, zero_add]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [stableFormCCDFSeriesTerm]

private lemma one_le_gamma_of_two_le {y : ℝ} (hy : 2 ≤ y) : 1 ≤ Real.Gamma y := by
  rcases eq_or_lt_of_le hy with rfl | hy2
  · simp
  · have h1 : (0 : ℝ) < y - 1 := by linarith
    have ha : 0 < (y - 2) / (y - 1) := div_pos (by linarith) h1
    have hb : 0 < 1 / (y - 1) := div_pos one_pos h1
    have hab : (y - 2) / (y - 1) + 1 / (y - 1) = 1 := by
      field_simp [h1.ne']; ring
    have hcomb : (y - 2) / (y - 1) * 1 + 1 / (y - 1) * y = 2 := by
      field_simp [h1.ne']; ring
    have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
      zero_lt_one (by linarith : (0 : ℝ) < y) ha hb hab
    rw [hcomb, Real.Gamma_two, Real.Gamma_one, Real.one_rpow, one_mul] at hconv
    have hGpos : 0 < Real.Gamma y := Real.Gamma_pos_of_pos (by linarith)
    by_contra hlt
    push Not at hlt
    have hrpow : Real.Gamma y ^ (1 / (y - 1)) < 1 ^ (1 / (y - 1)) :=
      Real.rpow_lt_rpow hGpos.le hlt hb
    rw [Real.one_rpow] at hrpow
    linarith

lemma gamma_div_factorial_le_rpow_factorial {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) (hαN : 1 ≤ α * (N : ℝ)) :
    Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ) ≤ (N.factorial : ℝ) ^ (α - 1) := by
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hfac_ge_one : (1 : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_sub : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr hN1
  have hsub_fac : ((N - 1).factorial : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
  have hG_le : Real.Gamma (α * (N : ℝ)) ≤ (N.factorial : ℝ) ^ α := by
    rcases eq_or_lt_of_le hαN with h1 | h1
    · rw [← h1, Real.Gamma_one]
      exact Real.one_le_rpow hfac_ge_one hα0.le
    · rcases eq_or_lt_of_le hα1 with rfl | hα_lt
      · rw [one_mul, ← Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.cast_add, Nat.cast_one,
          Real.Gamma_nat_eq_factorial, Nat.sub_add_cancel (by omega : 1 ≤ N), Real.rpow_one]
        exact hsub_fac
      · let b : ℝ := (α * (N : ℝ) - 1) / ((N : ℝ) - 1)
        let a : ℝ := 1 - b
        have hb0 : 0 < b := div_pos (sub_pos.mpr h1) hN_sub
        have hb1 : b < 1 := (div_lt_one hN_sub).mpr (by nlinarith)
        have ha0 : 0 < a := sub_pos.mpr hb1
        have hab : a + b = 1 := sub_add_cancel 1 b
        have hcomb : a * 1 + b * (N : ℝ) = α * (N : ℝ) := by
          dsimp [a, b]; field_simp [hN_sub.ne']; ring
        have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
          zero_lt_one (by positivity : (0 : ℝ) < (N : ℝ)) ha0 hb0 hab
        have hNcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
        rw [hcomb, Real.Gamma_one, Real.one_rpow, one_mul,
          ← Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.cast_add, Nat.cast_one,
          Real.Gamma_nat_eq_factorial, hNcast] at hconv
        have hb_le_α : b ≤ α := by
          rw [div_le_iff₀ hN_sub]; nlinarith
        exact hconv.trans ((Real.rpow_le_rpow (by positivity) hsub_fac hb0.le).trans
          (Real.rpow_le_rpow_of_exponent_le hfac_ge_one hb_le_α))
  calc Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ)
      ≤ (N.factorial : ℝ) ^ α / (N.factorial : ℝ) :=
        div_le_div_of_nonneg_right hG_le hfac_pos.le
    _ = (N.factorial : ℝ) ^ (α - 1) := by
        rw [Real.rpow_sub hfac_pos, Real.rpow_one]

lemma rpow_factorial_sub_one_div_le_gamma_div_factorial {α : ℝ} (hα : 1 < α)
    {N : ℕ} (hN : 2 ≤ N) :
    ((N - 1).factorial : ℝ) ^ (α - 1) / (N : ℝ) ≤
      Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ) := by
  have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hαN_gt : (N : ℝ) < α * (N : ℝ) := by nlinarith
  have hden_pos : (0 : ℝ) < α * (N : ℝ) - 1 := by linarith
  let b : ℝ := ((N : ℝ) - 1) / (α * (N : ℝ) - 1)
  let a : ℝ := 1 - b
  have hb0 : 0 < b := div_pos (sub_pos.mpr hN_gt) hden_pos
  have hb1 : b < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have ha0 : 0 < a := sub_pos.mpr hb1
  have hab : a + b = 1 := sub_add_cancel 1 b
  have hcomb : a * 1 + b * (α * (N : ℝ)) = (N : ℝ) := by
    dsimp [a, b]
    have hden' : (N : ℝ) * α - 1 ≠ 0 := by linarith
    calc (1 - ((N : ℝ) - 1) / (α * (N : ℝ) - 1)) * 1 +
            ((N : ℝ) - 1) / (α * (N : ℝ) - 1) * (α * (N : ℝ))
        = ((α * (N : ℝ) - 1) - ((N : ℝ) - 1) + ((N : ℝ) - 1) * (α * (N : ℝ))) /
            (α * (N : ℝ) - 1) := by field_simp [hden_pos.ne', hden']
      _ = ((N : ℝ) * (α * (N : ℝ) - 1)) / (α * (N : ℝ) - 1) := by congr 1; ring
      _ = (N : ℝ) := mul_div_cancel_right₀ _ hden_pos.ne'
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    zero_lt_one (by positivity : (0 : ℝ) < α * (N : ℝ)) ha0 hb0 hab
  have hNcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  conv_lhs at hconv => rw [hcomb]
  rw [Real.Gamma_one, Real.one_rpow, one_mul,
    ← Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.cast_add, Nat.cast_one,
    Real.Gamma_nat_eq_factorial, hNcast] at hconv
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hG_ge_one : 1 ≤ Real.Gamma (α * (N : ℝ)) :=
    one_le_gamma_of_two_le (by nlinarith : 2 ≤ α * (N : ℝ))
  have hb_le : b ≤ α⁻¹ := by
    rw [div_le_iff₀ hden_pos]
    exact (le_inv_mul_iff₀ (by linarith : (0 : ℝ) < α)).mpr (by nlinarith)
  have h1 : ((N - 1).factorial : ℝ) ≤ Real.Gamma (α * (N : ℝ)) ^ α⁻¹ :=
    hconv.trans (Real.rpow_le_rpow_of_exponent_le hG_ge_one hb_le)
  have h2 : ((N - 1).factorial : ℝ) ^ α ≤ Real.Gamma (α * (N : ℝ)) := by
    have hpow := Real.rpow_le_rpow (by positivity) h1 (by linarith : (0 : ℝ) ≤ α)
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith : α ≠ 0),
      Real.rpow_one] at hpow
  have hfac_succ : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
    conv_lhs =>
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.factorial_succ,
        Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.cast_mul]
  have hsub_pos : (0 : ℝ) < ((N - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (N - 1))
  calc ((N - 1).factorial : ℝ) ^ (α - 1) / (N : ℝ)
      = ((N - 1).factorial : ℝ) ^ α / ((N : ℝ) * ((N - 1).factorial : ℝ)) := by
        rw [Real.rpow_sub hsub_pos, Real.rpow_one]; ring
    _ ≤ Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ) := by
        rw [hfac_succ]; exact div_le_div_of_nonneg_right h2 (by positivity)

private lemma pow_le_factorial_of_two_mul_le {K N : ℕ} (hKN : 2 * K ≤ N) :
    (K : ℝ) ^ (N - K) ≤ (N.factorial : ℝ) := by
  have hnat : K ^ (N - K) ≤ N.factorial := by
    have h1 : K ^ (N - K) ≤ Nat.ascFactorial (K + 1) (N - K) := by
      clear hKN
      induction (N - K) with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.ascFactorial_succ, Nat.mul_comm]
        exact Nat.mul_le_mul (by omega) ih
    have h2 : Nat.ascFactorial (K + 1) (N - K) ∣ N.factorial := by
      have hmul := Nat.factorial_mul_ascFactorial K (N - K)
      rw [Nat.add_sub_of_le (by omega : K ≤ N), Nat.mul_comm] at hmul
      exact ⟨K.factorial, hmul.symm⟩
    exact h1.trans (Nat.le_of_dvd (Nat.factorial_pos N) h2)
  exact_mod_cast hnat

lemma tendsto_rpow_factorial_root_atTop :
    Tendsto (fun N : ℕ ↦ (N.factorial : ℝ) ^ ((N : ℝ)⁻¹)) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_ge ((max B 1) ^ 2)
  filter_upwards [eventually_ge_atTop (max 1 (2 * M))] with N hN
  have hN1 : 1 ≤ N := (le_max_left 1 (2 * M)).trans hN
  have h2M : 2 * M ≤ N := (le_max_right 1 (2 * M)).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    have hsq1 : (1 : ℝ) ≤ (max B 1) ^ 2 := by nlinarith [le_max_right B 1]
    exact hsq1.trans hM
  have hpow : (M : ℝ) ^ (N : ℝ) ≤ (N.factorial : ℝ) ^ (2 : ℝ) := by
    have h1 : (M : ℝ) ^ (N - M) ≤ (N.factorial : ℝ) := pow_le_factorial_of_two_mul_le h2M
    have h2 : ((M : ℝ) ^ (N - M)) ^ (2 : ℝ) ≤ (N.factorial : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 zero_le_two
    have h3 : (M : ℝ) ^ (N : ℝ) ≤ ((M : ℝ) ^ (N - M)) ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast (M : ℝ) (N - M), ← Real.rpow_mul (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le hM1 ?_
      have : (N : ℝ) ≤ 2 * ((N - M : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * (N - M))
      linarith
    exact h3.trans h2
  have hroot : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ (N.factorial : ℝ) ^ ((N : ℝ)⁻¹) := by
    have h4 := Real.rpow_le_rpow (by positivity) hpow
      (inv_nonneg.mpr (mul_nonneg zero_le_two hN_pos.le))
    rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul (by positivity)] at h4
    have he1 : (N : ℝ) * (2 * (N : ℝ))⁻¹ = 1 / 2 := by field_simp [hN_pos.ne']
    have he2 : (2 : ℝ) * (2 * (N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by field_simp [hN_pos.ne']
    rwa [he1, he2] at h4
  have hB_le : B ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
    have h2 : ((max B 1) ^ 2) ^ ((1 : ℝ) / 2) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) hM (by norm_num)
    rw [← Real.rpow_natCast (max B 1) 2, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2.1
  exact hB_le.trans hroot

/-- For `0 < α < 1` and any `C > 0`, `C ^ N * (Γ(α N) / N!) → 0` as `N → ∞`. -/
theorem tendsto_const_pow_mul_gamma_div_factorial_zero {α C : ℝ} (hα : α ∈ Ioo 0 1) (hC : 0 < C) :
    Tendsto (fun N : ℕ ↦ C ^ N * (Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ))) atTop (𝓝 0) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hbase : Tendsto (fun N : ℕ ↦ (N.factorial : ℝ) ^ ((N : ℝ)⁻¹ * (α - 1))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun N : ℕ ↦ ((N.factorial : ℝ) ^ ((N : ℝ)⁻¹)) ^ (α - 1)) atTop (𝓝 0) := by
      have hexp : α - 1 = -(1 - α) := by ring
      simp_rw [hexp]
      exact (tendsto_rpow_neg_atTop h1α).comp tendsto_rpow_factorial_root_atTop
    refine hneg.congr fun N ↦ ?_
    rw [← Real.rpow_mul (by positivity)]
  have hev : ∀ᶠ N : ℕ in atTop,
      (N.factorial : ℝ) ^ ((N : ℝ)⁻¹ * (α - 1)) ≤ (2 * C)⁻¹ :=
    hbase.eventually (ge_mem_nhds (inv_pos.mpr (by positivity)))
  have hlim_half : Tendsto (fun N : ℕ ↦ ((1 : ℝ) / 2) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero_norm' ?_ hlim_half
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil α⁻¹ + 1)), hev] with N hN hN_root
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hαN1 : 1 ≤ α * (N : ℝ) := by
    have hgt : α⁻¹ ≤ (N : ℝ) := (Nat.le_ceil α⁻¹).trans
      (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right 2 _).trans hN))
    exact (inv_le_iff_one_le_mul₀' hα.1).mp hgt
  have hGpos : 0 < Real.Gamma (α * (N : ℝ)) := Real.Gamma_pos_of_pos (by linarith)
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [Real.norm_of_nonneg (by positivity)]
  have hbd1 : Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ) ≤ (N.factorial : ℝ) ^ (α - 1) :=
    gamma_div_factorial_le_rpow_factorial hα.1 hα.2.le hN2 hαN1
  have hbd2 : (N.factorial : ℝ) ^ (α - 1) ≤ (2 * C)⁻¹ ^ N := by
    have hpow := Real.rpow_le_rpow (by positivity) hN_root hN_pos.le
    have hexp_eq : (N : ℝ)⁻¹ * (α - 1) * (N : ℝ) = α - 1 := by field_simp [hN_pos.ne']
    rw [← Real.rpow_mul (by positivity), hexp_eq, Real.rpow_natCast] at hpow
    exact hpow
  calc C ^ N * (Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ))
      ≤ C ^ N * ((2 * C)⁻¹ ^ N) :=
        mul_le_mul_of_nonneg_left (hbd1.trans hbd2) (by positivity)
    _ = ((1 : ℝ) / 2) ^ N := by
        rw [← mul_pow]; congr 1; field_simp [hC.ne']

/-- For `0 < α < 1` and `0 < x`, the majorant series `∑ n, (Γ(α n) / n!) x^{-α n}` is
summable. -/
theorem summable_gamma_div_factorial_mul_rpow {α x : ℝ} (hα : α ∈ Ioo 0 1) (hx : 0 < x) :
    Summable (fun n : ℕ ↦ Real.Gamma (α * (n : ℝ)) / (n.factorial : ℝ) * x ^ (-(α * (n : ℝ)))) := by
  have hlim := tendsto_const_pow_mul_gamma_div_factorial_zero hα (C := 2 * x ^ (-α)) (by positivity)
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖Real.Gamma (α * (n : ℝ)) / (n.factorial : ℝ) * x ^ (-(α * (n : ℝ)))‖ ≤
        ((1 : ℝ) / 2) ^ n := by
    filter_upwards [hlim.eventually (ge_mem_nhds zero_lt_one)] with n hn
    have hpow : x ^ (-(α * (n : ℝ))) = (x ^ (-α)) ^ n := by
      rw [← Real.rpow_natCast (x ^ (-α)) n, ← Real.rpow_mul hx.le]; congr 1; ring
    have hpos : 0 ≤ Real.Gamma (α * (n : ℝ)) / (n.factorial : ℝ) * (x ^ (-α)) ^ n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have : 0 < Real.Gamma (α * (n : ℝ)) :=
          Real.Gamma_pos_of_pos (mul_pos hα.1 (by positivity))
        positivity
    rw [hpow, Real.norm_of_nonneg hpos]
    have hmul : (2 : ℝ) ^ n * (Real.Gamma (α * (n : ℝ)) / (n.factorial : ℝ) * (x ^ (-α)) ^ n) ≤
        1 := by
      have heq : (2 * x ^ (-α)) ^ n * (Real.Gamma (α * (n : ℝ)) / (n.factorial : ℝ)) =
          (2 : ℝ) ^ n * (Real.Gamma (α * (n : ℝ)) / (n.factorial : ℝ) * (x ^ (-α)) ^ n) := by
        rw [mul_pow]; ring
      rwa [← heq]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    rw [div_pow, one_pow, le_div_iff₀ h2pos]
    linarith
  exact Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    (Nat.cofinite_eq_atTop ▸ hev)

private lemma nat_sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | n + 5, _ => by
    have ih := nat_sq_le_two_pow (n + 4) (by omega)
    have hstep : (n + 5) ^ 2 ≤ 2 * (n + 4) ^ 2 := by nlinarith
    calc (n + 5) ^ 2 ≤ 2 * (n + 4) ^ 2 := hstep
      _ ≤ 2 * 2 ^ (n + 4) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 5) := by ring

/-- For `1 < α` and `0 < x`, `(Γ(α N) / N!) x^{-α N} → +∞` as `N → ∞`. -/
theorem tendsto_gamma_div_factorial_mul_rpow_atTop {α x : ℝ} (hα : 1 < α) (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ) * x ^ (-(α * (N : ℝ))))
      atTop atTop := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hsub_root : Tendsto (fun N : ℕ ↦ ((N - 1).factorial : ℝ) ^ ((N - 1 : ℕ) : ℝ)⁻¹)
      atTop atTop :=
    tendsto_rpow_factorial_root_atTop.comp (tendsto_sub_atTop_nat 1)
  have hsub_pow : Tendsto (fun N : ℕ ↦
      (((N - 1).factorial : ℝ) ^ ((N - 1 : ℕ) : ℝ)⁻¹) ^ (α - 1)) atTop atTop :=
    (tendsto_rpow_atTop hα1).comp hsub_root
  let B : ℝ := 4 * (x ^ α + 1) ^ 2
  have hevB : ∀ᶠ N : ℕ in atTop,
      B ≤ (((N - 1).factorial : ℝ) ^ ((N - 1 : ℕ) : ℝ)⁻¹) ^ (α - 1) :=
    hsub_pow.eventually (eventually_ge_atTop B)
  have hgrowth : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N / (N : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 4] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hsq : (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ N := by exact_mod_cast nat_sq_le_two_pow N hN
    rw [le_div_iff₀ hN_pos]
    linarith [show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring]
  refine tendsto_atTop_mono' atTop ?_ hgrowth
  filter_upwards [eventually_ge_atTop 4, hevB] with N hN hBN
  have hN2 : 2 ≤ N := by omega
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
  have hfac_ge_one : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (N - 1)
  have hpow1 : ((((N - 1).factorial : ℝ) ^ ((N - 1 : ℕ) : ℝ)⁻¹) ^ (α - 1)) ^
      ((N - 1 : ℕ) : ℝ) = ((N - 1).factorial : ℝ) ^ (α - 1) := by
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1; field_simp [hNm1_pos.ne']
  have hB_pow : B ^ (N - 1) ≤ ((N - 1).factorial : ℝ) ^ (α - 1) := by
    rw [← hpow1, ← Real.rpow_natCast B (N - 1)]
    exact Real.rpow_le_rpow (by positivity) hBN (by positivity)
  have hx_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hxpow : x ^ (-(α * (N : ℝ))) = (x ^ α)⁻¹ ^ N := by
    rw [← Real.rpow_natCast (x ^ α)⁻¹ N, Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le,
      ← Real.rpow_mul hx.le]
    congr 1; ring
  have h4N : (2 : ℝ) ^ N ≤ 4 ^ (N - 1) := by
    calc (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (2 * (N - 1)) := pow_le_pow_right₀ one_le_two (by omega)
      _ = 4 ^ (N - 1) := by rw [pow_mul]; norm_num
  have h2N : (2 : ℝ) ^ N ≤ B ^ (N - 1) * (x ^ α)⁻¹ ^ N := by
    rcases lt_or_ge (x ^ α) 1 with hx_lt | hx_ge
    · have hB4 : 4 ≤ B := by dsimp [B]; nlinarith
      have hinv1 : 1 ≤ (x ^ α)⁻¹ ^ N := one_le_pow₀ ((one_le_inv₀ hx_pos).mpr hx_lt.le)
      calc (2 : ℝ) ^ N ≤ 4 ^ (N - 1) * 1 := by linarith
        _ ≤ B ^ (N - 1) * (x ^ α)⁻¹ ^ N :=
            mul_le_mul (pow_le_pow_left₀ (by norm_num) hB4 (N - 1)) hinv1
              zero_le_one (by positivity)
    · have hB_ge : 4 * (x ^ α) ^ 2 ≤ B := by dsimp [B]; nlinarith
      have hstep : (4 * (x ^ α) ^ 2) ^ (N - 1) ≤ B ^ (N - 1) :=
        pow_le_pow_left₀ (by positivity) hB_ge (N - 1)
      have heqN : 2 * (N - 1) = N + (N - 2) := by omega
      have hprod_ge : 1 ≤ (x ^ α) ^ (2 * (N - 1)) * (x ^ α)⁻¹ ^ N := by
        rw [heqN, pow_add, mul_comm ((x ^ α) ^ N), mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hx_pos.ne', one_pow, mul_one]
        exact one_le_pow₀ hx_ge
      calc (2 : ℝ) ^ N ≤ 4 ^ (N - 1) * 1 := by linarith
        _ ≤ 4 ^ (N - 1) * ((x ^ α) ^ (2 * (N - 1)) * (x ^ α)⁻¹ ^ N) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
        _ = (4 * (x ^ α) ^ 2) ^ (N - 1) * (x ^ α)⁻¹ ^ N := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ B ^ (N - 1) * (x ^ α)⁻¹ ^ N :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
  calc (2 : ℝ) ^ N / (N : ℝ)
      ≤ (B ^ (N - 1) * (x ^ α)⁻¹ ^ N) / (N : ℝ) :=
        div_le_div_of_nonneg_right h2N (by positivity)
    _ ≤ (((N - 1).factorial : ℝ) ^ (α - 1) * x ^ (-(α * (N : ℝ)))) / (N : ℝ) := by
        rw [hxpow]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB_pow (by positivity)) (by positivity)
    _ = ((N - 1).factorial : ℝ) ^ (α - 1) / (N : ℝ) * x ^ (-(α * (N : ℝ))) := by ring
    _ ≤ Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ) * x ^ (-(α * (N : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (rpow_factorial_sub_one_div_le_gamma_div_factorial hα hN2) (by positivity)

/-! ### Corollary 1: convergence regimes for `α < 1`, `α = 1`, `α > 1`
-/

private lemma norm_stableFormCCDFSeriesTerm_le {x α θ : ℝ} (hα : 0 < α) (hx : 0 < x) (n : ℕ) :
    ‖stableFormCCDFSeriesTerm x α θ n‖ ≤
      Real.pi⁻¹ * (Real.Gamma (α * (n : ℝ)) / (n.factorial : ℝ) * x ^ (-(α * (n : ℝ)))) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
    have hG : 0 < Real.Gamma (α * (n : ℝ)) := Real.Gamma_pos_of_pos (mul_pos hα hn_pos)
    have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hxp : 0 < x ^ (-(α * (n : ℝ))) := Real.rpow_pos_of_pos hx _
    rw [stableFormCCDFSeriesTerm_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr Real.pi_pos), abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos hfac, abs_of_pos hG, abs_of_pos hxp]
    have hsin := Real.abs_sin_le_one (Real.pi / 2 * α * (n : ℝ) * (1 + θ))
    have h1 : Real.pi⁻¹ * ((1 / (n.factorial : ℝ) * Real.Gamma (α * (n : ℝ)) *
          |Real.sin (Real.pi / 2 * α * (n : ℝ) * (1 + θ))|) * x ^ (-(α * (n : ℝ)))) ≤
        Real.pi⁻¹ * ((1 / (n.factorial : ℝ) * Real.Gamma (α * (n : ℝ)) * 1) *
          x ^ (-(α * (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsin (by positivity)) hxp.le) (inv_pos.mpr Real.pi_pos).le
    refine h1.trans_eq ?_; ring

private lemma summable_stableFormCCDFSeriesTerm_of_lt_one {x α θ : ℝ} (hα : α ∈ Ioo 0 1)
    (hx : 0 < x) : Summable (stableFormCCDFSeriesTerm x α θ) :=
  Summable.of_norm_bounded ((summable_gamma_div_factorial_mul_rpow hα hx).mul_left Real.pi⁻¹)
    (norm_stableFormCCDFSeriesTerm_le hα.1 hx)

private lemma tendsto_tsum_of_dominated {f : ℕ → ℕ → ℝ} {F g : ℕ → ℝ} (hg : Summable g)
    (hlim : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ f n k) atTop (𝓝 (F k)))
    (hdom : ∀ (n k : ℕ), ‖f n k‖ ≤ g k) :
    Tendsto (fun n : ℕ ↦ ∑' k : ℕ, f n k) atTop (𝓝 (∑' k : ℕ, F k)) := by
  have hF_dom : ∀ k : ℕ, ‖F k‖ ≤ g k := fun k ↦
    le_of_tendsto (hlim k).norm (Filter.Eventually.of_forall fun n ↦ hdom n k)
  have hsumF : Summable F := Summable.of_norm_bounded hg hF_dom
  have hsumf : ∀ n : ℕ, Summable (f n) := fun n ↦ Summable.of_norm_bounded hg (hdom n)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hg.hasSum.tendsto_sum_nat (ε / 3) (by positivity)
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ (norm_nonneg (F k)).trans (hF_dom k)
  have htail_g : ∑' k : ℕ, g (k + s) < ε / 3 := by
    have hsplit := hg.sum_add_tsum_nat_add s
    have hle : ∑ k ∈ Finset.range s, g k ≤ ∑' k : ℕ, g k :=
      hg.sum_le_tsum (Finset.range s) fun k _ ↦ hg_nonneg k
    have hdist : |∑ k ∈ Finset.range s, g k - ∑' k : ℕ, g k| < ε / 3 := by
      simpa [Real.dist_eq] using hs s le_rfl
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hdist
    linarith
  have hfin_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range s, f n k) atTop
      (𝓝 (∑ k ∈ Finset.range s, F k)) := by
    clear hs htail_g
    induction s with
    | zero => simp
    | succ s ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hlim s)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have htail_f : |∑' k : ℕ, f n (k + s)| ≤ ∑' k : ℕ, g (k + s) := by
    have h1 : |∑' k : ℕ, f n (k + s)| ≤ ∑' k : ℕ, |f n (k + s)| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm ((hsumf n).norm.comp_injective (add_left_injective s))
    exact h1.trans (((hsumf n).norm.comp_injective (add_left_injective s)).tsum_le_tsum
      (fun k ↦ hdom n (k + s)) (hg.comp_injective (add_left_injective s)))
  have htail_F : |∑' k : ℕ, F (k + s)| ≤ ∑' k : ℕ, g (k + s) := by
    have h1 : |∑' k : ℕ, F (k + s)| ≤ ∑' k : ℕ, |F (k + s)| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (hsumF.norm.comp_injective (add_left_injective s))
    exact h1.trans ((hsumF.norm.comp_injective (add_left_injective s)).tsum_le_tsum
      (fun k ↦ hF_dom (k + s)) (hg.comp_injective (add_left_injective s)))
  have hsplit_f := (hsumf n).sum_add_tsum_nat_add s
  have hsplit_F := hsumF.sum_add_tsum_nat_add s
  have hfin_dist : |∑ k ∈ Finset.range s, f n k - ∑ k ∈ Finset.range s, F k| < ε / 3 := by
    simpa [Real.dist_eq] using hN n hn
  rw [Real.dist_eq, ← hsplit_f, ← hsplit_F]
  set Dfin := |∑ k ∈ Finset.range s, f n k - ∑ k ∈ Finset.range s, F k|
  set Df := |∑' k : ℕ, f n (k + s)|
  set DF := |∑' k : ℕ, F (k + s)|
  set Dg := ∑' k : ℕ, g (k + s)
  have htri : |(∑ k ∈ Finset.range s, f n k + ∑' k : ℕ, f n (k + s)) -
      (∑ k ∈ Finset.range s, F k + ∑' k : ℕ, F (k + s))| ≤ Dfin + Df + DF := by
    calc |(∑ k ∈ Finset.range s, f n k + ∑' k : ℕ, f n (k + s)) -
            (∑ k ∈ Finset.range s, F k + ∑' k : ℕ, F (k + s))|
        = |((∑ k ∈ Finset.range s, f n k - ∑ k ∈ Finset.range s, F k) +
            ∑' k : ℕ, f n (k + s)) + (-(∑' k : ℕ, F (k + s)))| := by
          congr 1; ring
      _ ≤ |(∑ k ∈ Finset.range s, f n k - ∑ k ∈ Finset.range s, F k) +
            ∑' k : ℕ, f n (k + s)| + |-(∑' k : ℕ, F (k + s))| := abs_add_le _ _
      _ ≤ (Dfin + Df) + DF := by
          rw [abs_neg]
          have hadd := abs_add_le
            (∑ k ∈ Finset.range s, f n k - ∑ k ∈ Finset.range s, F k)
            (∑' k : ℕ, f n (k + s))
          gcongr
      _ = Dfin + Df + DF := by ring
  linarith

private lemma hasSum_one_sub_stableFormCCDF_of_lt_one_of_abs_lt {α θ x : ℝ} (hα : α ∈ Ioo 0 1)
    (hθ : |θ| < 1) (hx : 0 < x) :
    HasSum (stableFormCCDFSeriesTerm x α θ) (1 - stableFormCCDF α θ 1 x) := by
  have hsum_norm : Summable (fun n ↦ ‖stableFormCCDFSeriesTerm x α θ n‖) :=
    (summable_stableFormCCDFSeriesTerm_of_lt_one hα hx).norm
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm]
  simp_rw [← stableFormCCDFSeriesSum_eq_sum_range]
  have hc_pos : 0 < Real.cos (Real.pi * |θ| / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos, abs_nonneg θ, abs_lt.mp hθ]
  let K : ℝ := Real.cos (Real.pi * |θ| / 2) ^ (-1 : ℝ) / Real.pi
  let C : ℝ := Real.cos (Real.pi * |θ| / 2) ^ (-α) * x ^ (-α)
  have hC_pos : 0 < C := by positivity
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      K * (C ^ N * (Real.Gamma (α * (N : ℝ)) / (N.factorial : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_pow_mul_gamma_div_factorial_zero hα hC_pos).const_mul K
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs)
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, abs_sub_comm]
  refine (abs_one_sub_stableFormCCDF_sub_seriesSum_le_of_lt_one_pos hα hθ hx hN).trans_eq ?_
  dsimp [K, C]
  have hcos_pow : Real.cos (Real.pi * |θ| / 2) ^ (-(α * (N : ℝ) + 1)) =
      Real.cos (Real.pi * |θ| / 2) ^ (-1 : ℝ) * (Real.cos (Real.pi * |θ| / 2) ^ (-α)) ^ N := by
    rw [← Real.rpow_natCast (Real.cos (Real.pi * |θ| / 2) ^ (-α)) N,
      ← Real.rpow_mul hc_pos.le, ← Real.rpow_add hc_pos]
    congr 1; ring
  have hx_pow : x ^ (-(α * (N : ℝ))) = (x ^ (-α)) ^ N := by
    rw [← Real.rpow_natCast (x ^ (-α)) N, ← Real.rpow_mul hx.le]; congr 1; ring
  rw [hcos_pow, hx_pow, mul_pow]
  ring

/-- **Corollary 1, Item 1 (positive half-line)**: for `0 < α < 1`,
any admissible `θ` (`|θ| ≤ 1`), and any `x > 0`, the large-`x` power series converges to
`1 - G(x, α, θ)`. -/
theorem hasSum_one_sub_stableFormCCDF_of_lt_one {α θ x : ℝ} (hα : α ∈ Ioo 0 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hx : 0 < x) :
    HasSum (stableFormCCDFSeriesTerm x α θ) (1 - stableFormCCDF α θ 1 x) := by
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  rcases eq_or_lt_of_le hθ1 with h1 | hlt
  · let θn : ℕ → ℝ := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) * θ
    have hθn_lim : Tendsto θn atTop (𝓝 θ) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa [θn] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul (tendsto_const_nhds (x := θ))
    have hθn_lt : ∀ n : ℕ, |θn n| < 1 := fun n ↦ by
      dsimp [θn]
      have hsub_pos : 0 < 1 - ((n : ℝ) + 2)⁻¹ := by
        have : ((n : ℝ) + 2)⁻¹ < 1 :=
          inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) ≤ n by positivity])
        linarith
      rw [abs_mul, h1, mul_one, abs_of_pos hsub_pos]
      linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
    have htsum_eq : ∀ n : ℕ,
        ∑' k : ℕ, stableFormCCDFSeriesTerm x α (θn n) k =
          1 - stableFormCCDF α (θn n) 1 x := fun n ↦
      (hasSum_one_sub_stableFormCCDF_of_lt_one_of_abs_lt hα (hθn_lt n) hx).tsum_eq
    have hlhs : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, stableFormCCDFSeriesTerm x α (θn n) k) atTop
        (𝓝 (∑' k : ℕ, stableFormCCDFSeriesTerm x α θ k)) := by
      refine tendsto_tsum_of_dominated
        ((summable_gamma_div_factorial_mul_rpow hα hx).mul_left Real.pi⁻¹)
        (fun k ↦ ?_) (fun n k ↦ norm_stableFormCCDFSeriesTerm_le hα.1 hx k)
      dsimp [stableFormCCDFSeriesTerm]
      refine tendsto_const_nhds.mul ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds)
      refine Real.continuous_sin.continuousAt.tendsto.comp ?_
      exact tendsto_const_nhds.mul (tendsto_const_nhds.add hθn_lim)
    have hrhs : Tendsto (fun n : ℕ ↦ 1 - stableFormCCDF α (θn n) 1 x) atTop
        (𝓝 (1 - stableFormCCDF α θ 1 x)) :=
      tendsto_const_nhds.sub
        (tendsto_stableFormCCDF_radial ⟨hα.1, hα.2.trans one_lt_two⟩ hα.2.ne hθ)
    simp_rw [htsum_eq] at hlhs
    have heq : ∑' k : ℕ, stableFormCCDFSeriesTerm x α θ k = 1 - stableFormCCDF α θ 1 x :=
      tendsto_nhds_unique hlhs hrhs
    rw [← heq]
    exact (summable_stableFormCCDFSeriesTerm_of_lt_one hα hx).hasSum
  · exact hasSum_one_sub_stableFormCCDF_of_lt_one_of_abs_lt hα hlt hx

/-- **Corollary 1, Item 1**: for `0 < α < 1`,
any admissible `θ`, and any `x ≠ 0`, the two-sided power series converges to
`G(x, α, θ) - (1 + sign x) / 2`. -/
theorem hasSum_stableFormCCDF_of_lt_one {α θ x : ℝ} (hα : α ∈ Ioo 0 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hx : x ≠ 0) :
    HasSum (fun n : ℕ ↦
        -Real.sign x * stableFormCCDFSeriesTerm |x| α (θ * Real.sign x) n)
      (stableFormCCDF α θ 1 x - 1 / 2 * (1 + Real.sign x)) := by
  rcases hx.lt_or_gt with hneg | hpos
  · have hθneg : |-θ| ≤ min 1 (2 / α - 1) := by simpa [abs_neg] using hθ
    have hinv := stableFormCCDF_neg_eq ⟨hα.1, hα.2.le.trans one_le_two⟩ hθ one_pos
      (Or.inl hα.2.ne) (-x)
    rw [neg_neg] at hinv
    have h := hasSum_one_sub_stableFormCCDF_of_lt_one hα hθneg (neg_pos.mpr hneg)
    have hval : 1 - stableFormCCDF α (-θ) 1 (-x) =
        stableFormCCDF α θ 1 x - 1 / 2 * (1 + Real.sign x) := by
      rw [hinv, Real.sign_of_neg hneg]; ring
    rw [hval] at h
    simpa [Real.sign_of_neg hneg, abs_of_neg hneg] using h
  · have h := (hasSum_one_sub_stableFormCCDF_of_lt_one hα hθ hpos).neg
    have hval : -(1 - stableFormCCDF α θ 1 x) =
        stableFormCCDF α θ 1 x - 1 / 2 * (1 + Real.sign x) := by
      rw [Real.sign_of_pos hpos]; ring
    rw [hval] at h
    simpa [Real.sign_of_pos hpos, abs_of_pos hpos] using h

/-- **Corollary 1, Item 1, `tsum` form**:
`G(x, α, θ) = (1 + sign x) / 2 - sign x * ∑' n, stableFormCCDFSeriesTerm |x| α (θ * sign x) n`
for all `0 < α < 1`, `|θ| ≤ min 1 (2 / α - 1)`, and `x ≠ 0`. -/
theorem stableFormCCDF_eq_tsum_of_lt_one {α θ x : ℝ} (hα : α ∈ Ioo 0 1)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hx : x ≠ 0) :
    stableFormCCDF α θ 1 x =
      1 / 2 * (1 + Real.sign x) -
        Real.sign x * ∑' n : ℕ, stableFormCCDFSeriesTerm |x| α (θ * Real.sign x) n := by
  have h := (hasSum_stableFormCCDF_of_lt_one hα hθ hx).tsum_eq
  rw [tsum_mul_left] at h
  linarith

/-- **Corollary 1, Item 2**: for `α = 1`,
`|θ| ≤ 1`, and `1 < |x|`, the power series converges to `G(x, 1, θ) - (1 + sign x) / 2`. -/
theorem hasSum_stableFormCCDF_one_eq_tsum {θ x : ℝ} (hθ : |θ| ≤ 1) (hx : 1 < |x|) :
    HasSum (fun n : ℕ ↦
        -Real.sign x * stableFormCCDFSeriesTerm |x| 1 (θ * Real.sign x) n)
      (stableFormCCDF 1 θ 1 x - 1 / 2 * (1 + Real.sign x)) := by
  have h0 : stableFormCCDF 1 θ 1 x - 1 / 2 * (1 + Real.sign x) =
      (stableFormCCDF 1 θ 1 x - 1 / 2 * (1 + Real.sign x)) +
        ∑ i ∈ Finset.range 1,
          -Real.sign x * stableFormCCDFSeriesTerm |x| 1 (θ * Real.sign x) i := by
    simp
  rw [h0, ← hasSum_nat_add_iff 1]
  have h := hasSum_stableFormCCDF_one_eq_series hθ hx
  refine h.congr_fun fun n ↦ ?_
  have hG : Real.Gamma ↑(n + 1) / ((n + 1).factorial : ℝ) =
      1 / ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
    have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hfac, hn1]; push_cast; ring
  have hpow : |x| ^ (-((n + 1 : ℕ) : ℝ)) = (|x|⁻¹) ^ (n + 1) := by
    rw [← Real.rpow_natCast (|x|⁻¹) (n + 1), Real.inv_rpow (abs_nonneg x),
      ← Real.rpow_neg (abs_nonneg x)]
  simp only [stableFormCCDFSeriesTerm_def, one_mul, hpow]
  calc -Real.sign x * (Real.pi⁻¹ * ((-1 : ℝ) ^ (n + 1 + 1) / ((n + 1).factorial : ℝ) *
          Real.Gamma ↑(n + 1) *
          Real.sin (Real.pi / 2 * 1 * ((n + 1 : ℕ) : ℝ) * (1 + θ * Real.sign x)) *
          (|x|⁻¹) ^ (n + 1)))
      = -(Real.sign x / Real.pi) * ((-1 : ℝ) ^ n *
          (Real.Gamma ↑(n + 1) / ((n + 1).factorial : ℝ)) *
          Real.sin (Real.pi / 2 * ((n + 1 : ℕ) : ℝ) * (1 + θ * Real.sign x)) *
          (|x|⁻¹) ^ (n + 1)) := by
        rw [pow_succ', neg_one_mul, mul_one]; ring
    _ = -(Real.sign x / Real.pi) *
          ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) *
            Real.sin (Real.pi / 2 * ((n + 1 : ℕ) : ℝ) * (1 + θ * Real.sign x)) *
            (|x|⁻¹) ^ (n + 1)) := by
        rw [hG]; ring

private lemma tendsto_rpow_neg_div_nat_atTop {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ r ^ (-(n : ℝ)) / (n : ℝ)) atTop atTop := by
  have hinv_gt : 1 < r⁻¹ := one_lt_inv₀ hr0 |>.mpr hr1
  obtain ⟨M, hM⟩ := tendsto_pow_atTop_atTop_of_one_lt hinv_gt |>.eventually
    (eventually_ge_atTop (2 : ℝ)) |>.exists
  let M' : ℕ := max 1 M
  have hM'_pos : 0 < M' := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M))
  have hM'_r : (0 : ℝ) < (M' : ℝ) := by exact_mod_cast hM'_pos
  have hM'_pow : (2 : ℝ) ≤ (r⁻¹) ^ M' :=
    hM.trans (pow_le_pow_right₀ hinv_gt.le (le_max_right 1 M))
  have hgrowth : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n / M') / (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_natCast_atTop_atTop.atTop_div_const
        (by positivity : (0 : ℝ) < 2 * (M' : ℝ) ^ 2)).comp (tendsto_sub_atTop_nat M'))
    filter_upwards [eventually_ge_atTop (4 * M' + M')] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hq4 : 4 ≤ n / M' := Nat.le_div_iff_mul_le hM'_pos |>.mpr (by omega)
    have hq_ge : (n - M' : ℕ) ≤ M' * (n / M') := by
      have hmod := Nat.div_add_mod n M'
      have hrem : n % M' < M' := Nat.mod_lt n hM'_pos
      omega
    have hsq : ((n / M' : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n / M') := by
      exact_mod_cast nat_sq_le_two_pow (n / M') hq4
    have hsq_ge : ((n - M' : ℕ) : ℝ) / (2 * (M' : ℝ) ^ 2) * (n : ℝ) ≤
        ((n / M' : ℕ) : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h1 : ((n - M' : ℕ) : ℝ) ≤ (M' : ℝ) * ((n / M' : ℕ) : ℝ) := by exact_mod_cast hq_ge
      have h2 : (n : ℝ) ≤ (M' : ℝ) * ((n / M' : ℕ) : ℝ) + (M' : ℝ) := by
        have : n ≤ M' * (n / M') + M' := by omega
        exact_mod_cast this
      have hq_ge4 : (4 : ℝ) ≤ ((n / M' : ℕ) : ℝ) := by exact_mod_cast hq4
      have hM'_ge1 : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM'_pos
      have hq_le_sq : ((n / M' : ℕ) : ℝ) ≤ ((n / M' : ℕ) : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (((n / M' : ℕ) : ℝ) - 1)]
      have hmul_le : ((n - M' : ℕ) : ℝ) * (n : ℝ) ≤
          ((M' : ℝ) * ((n / M' : ℕ) : ℝ)) * ((M' : ℝ) * ((n / M' : ℕ) : ℝ) + (M' : ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      calc ((n - M' : ℕ) : ℝ) * (n : ℝ)
          ≤ ((M' : ℝ) * ((n / M' : ℕ) : ℝ)) *
              ((M' : ℝ) * ((n / M' : ℕ) : ℝ) + (M' : ℝ)) := hmul_le
        _ = (M' : ℝ) ^ 2 * ((n / M' : ℕ) : ℝ) ^ 2 + (M' : ℝ) ^ 2 * ((n / M' : ℕ) : ℝ) := by
            ring
        _ ≤ (M' : ℝ) ^ 2 * ((n / M' : ℕ) : ℝ) ^ 2 +
              (M' : ℝ) ^ 2 * ((n / M' : ℕ) : ℝ) ^ 2 := by
            gcongr
        _ = ((n / M' : ℕ) : ℝ) ^ 2 * (2 * (M' : ℝ) ^ 2) := by ring
    rw [le_div_iff₀ hn_pos]
    exact hsq_ge.trans hsq
  refine tendsto_atTop_mono' atTop ?_ hgrowth
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_le : (2 : ℝ) ^ (n / M') ≤ r ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg hr0.le, Real.rpow_natCast, ← inv_pow]
    calc (2 : ℝ) ^ (n / M') ≤ ((r⁻¹) ^ M') ^ (n / M') := pow_le_pow_left₀ zero_le_two hM'_pow _
      _ = (r⁻¹) ^ (M' * (n / M')) := (pow_mul _ _ _).symm
      _ ≤ (r⁻¹) ^ n := pow_le_pow_right₀ hinv_gt.le (Nat.mul_div_le n M')
  exact div_le_div_of_nonneg_right hpow_le hn_pos.le

private lemma tendsto_stableFormCCDFSeriesTerm_zero_of_tendsto_seriesSum {x α θ L : ℝ}
    (hL : Tendsto (fun N : ℕ ↦ stableFormCCDFSeriesSum x α θ N) atTop (𝓝 L)) :
    Tendsto (stableFormCCDFSeriesTerm x α θ) atTop (𝓝 0) := by
  have hsub : Tendsto (fun N : ℕ ↦
      stableFormCCDFSeriesSum x α θ (N + 1) - stableFormCCDFSeriesSum x α θ N)
      atTop (𝓝 (L - L)) :=
    (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  rw [sub_self] at hsub
  refine hsub.congr fun N ↦ ?_
  rw [stableFormCCDFSeriesSum_eq_sum_range, stableFormCCDFSeriesSum_eq_sum_range,
    Finset.sum_range_succ, add_sub_cancel_left]

/-- **Corollary 1, Item 2 (termwise non-vanishing on `0 < |x| < 1`)**: for
`α = 1`, `|θ| < 1`, and `0 < |x| < 1`, the power series terms do not tend to `0` (in fact
consecutive pairs `|term n| + |term (n + 1)|` eventually exceed `1`). -/
theorem not_tendsto_stableFormCCDFSeriesTerm_one {θ x : ℝ} (hθ : |θ| < 1) (hx0 : x ≠ 0)
    (hx1 : |x| < 1) :
    ¬ Tendsto (stableFormCCDFSeriesTerm |x| 1 (θ * Real.sign x)) atTop (𝓝 0) := by
  intro h0
  let θ' : ℝ := θ * Real.sign x
  have hsign_abs : |Real.sign x| = 1 := by
    rcases hx0.lt_or_gt with hx' | hx' <;> simp [Real.sign_of_neg, Real.sign_of_pos, hx']
  have hθ' : |θ'| < 1 := by
    dsimp [θ']; rw [abs_mul, hsign_abs, mul_one]; exact hθ
  let φ : ℝ := Real.pi / 2 * (1 + θ')
  have hφ_pos : 0 < φ := by
    dsimp [φ]
    have hlo : -1 < θ' := (abs_lt.mp hθ').1
    have : 0 < 1 + θ' := by linarith
    positivity
  have hφ_lt : φ < Real.pi := by
    dsimp [φ]
    have hhi : θ' < 1 := (abs_lt.mp hθ').2
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
  have hsin_pair : ∀ n : ℕ,
      Real.sin φ ≤ |Real.sin ((n : ℝ) * φ)| + |Real.sin (((n + 1 : ℕ) : ℝ) * φ)| := by
    intro n
    have hdiff : ((n + 1 : ℕ) : ℝ) * φ - (n : ℝ) * φ = φ := by push_cast; ring
    have hsub := Real.sin_sub (((n + 1 : ℕ) : ℝ) * φ) ((n : ℝ) * φ)
    rw [hdiff] at hsub
    have habs : |Real.sin φ| ≤ |Real.sin (((n + 1 : ℕ) : ℝ) * φ) * Real.cos ((n : ℝ) * φ)| +
        |Real.cos (((n + 1 : ℕ) : ℝ) * φ) * Real.sin ((n : ℝ) * φ)| := by
      rw [hsub]; exact abs_sub _ _
    rw [abs_of_pos hsin_pos, abs_mul, abs_mul] at habs
    have h1 : |Real.sin (((n + 1 : ℕ) : ℝ) * φ)| * |Real.cos ((n : ℝ) * φ)| ≤
        |Real.sin (((n + 1 : ℕ) : ℝ) * φ)| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    have h2 : |Real.cos (((n + 1 : ℕ) : ℝ) * φ)| * |Real.sin ((n : ℝ) * φ)| ≤
        1 * |Real.sin ((n : ℝ) * φ)| :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    linarith
  have hlim_inf : Tendsto (fun n : ℕ ↦ |x| ^ (-(n : ℝ)) / (n : ℝ)) atTop atTop :=
    tendsto_rpow_neg_div_nat_atTop (abs_pos.mpr hx0) hx1
  have hlim_sum : Tendsto (fun n : ℕ ↦
      |stableFormCCDFSeriesTerm |x| 1 θ' n| + |stableFormCCDFSeriesTerm |x| 1 θ' (n + 1)|)
      atTop (𝓝 0) := by
    simpa using h0.abs.add (h0.abs.comp (tendsto_add_atTop_nat 1))
  have hev_ge : ∀ᶠ n : ℕ in atTop,
      1 ≤ |stableFormCCDFSeriesTerm |x| 1 θ' n| + |stableFormCCDFSeriesTerm |x| 1 θ' (n + 1)| := by
    let M : ℝ := Real.pi / Real.sin φ
    filter_upwards [eventually_ge_atTop 1, hlim_inf.eventually (eventually_ge_atTop M),
      (tendsto_add_atTop_nat 1).eventually (hlim_inf.eventually (eventually_ge_atTop M))] with
      n hn1 hM0 hM1
    have habs_term : ∀ m : ℕ, 1 ≤ m →
        |stableFormCCDFSeriesTerm |x| 1 θ' m| =
          Real.pi⁻¹ * (|x| ^ (-(m : ℝ)) / (m : ℝ)) * |Real.sin ((m : ℝ) * φ)| := by
      intro m hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hfac_pos : (0 : ℝ) < ((m - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (m - 1))
      have hGn : Real.Gamma (1 * (m : ℝ)) = ((m - 1).factorial : ℝ) := by
        rw [one_mul]
        conv_lhs => rw [← Nat.sub_add_cancel hm1, Nat.cast_add, Nat.cast_one]
        exact Real.Gamma_nat_eq_factorial (m - 1)
      have hfacn : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        have hnat : m.factorial = m * (m - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, Nat.factorial_succ, Nat.sub_add_cancel hm1]
        exact_mod_cast hnat
      have hG : Real.Gamma (1 * (m : ℝ)) / (m.factorial : ℝ) = 1 / (m : ℝ) := by
        rw [hGn, hfacn]; field_simp [hm_pos.ne', hfac_pos.ne']
      have hfac : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hGpos : 0 < Real.Gamma (1 * (m : ℝ)) := Real.Gamma_pos_of_pos (by linarith)
      have hxp : 0 < |x| ^ (-(1 * (m : ℝ))) := Real.rpow_pos_of_pos (abs_pos.mpr hx0) _
      rw [stableFormCCDFSeriesTerm_def, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr Real.pi_pos), abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos hfac, abs_of_pos hGpos, abs_of_pos hxp]
      have harg : Real.pi / 2 * 1 * (m : ℝ) * (1 + θ') = (m : ℝ) * φ := by dsimp [φ]; ring
      rw [harg]
      calc Real.pi⁻¹ * (1 / (m.factorial : ℝ) * Real.Gamma (1 * (m : ℝ)) *
              |Real.sin ((m : ℝ) * φ)| * |x| ^ (-(1 * (m : ℝ))))
          = Real.pi⁻¹ * ((Real.Gamma (1 * (m : ℝ)) / (m.factorial : ℝ)) *
              |x| ^ (-(1 * (m : ℝ))) * |Real.sin ((m : ℝ) * φ)|) := by ring
        _ = Real.pi⁻¹ * (|x| ^ (-(m : ℝ)) / (m : ℝ)) * |Real.sin ((m : ℝ) * φ)| := by
            rw [hG, one_mul]; ring
    rw [habs_term n hn1, habs_term (n + 1) (by omega)]
    have h1 : Real.pi⁻¹ * M * |Real.sin ((n : ℝ) * φ)| ≤
        Real.pi⁻¹ * (|x| ^ (-(n : ℝ)) / (n : ℝ)) * |Real.sin ((n : ℝ) * φ)| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM0 (inv_pos.mpr Real.pi_pos).le) (abs_nonneg _)
    have h2 : Real.pi⁻¹ * M * |Real.sin (((n + 1 : ℕ) : ℝ) * φ)| ≤
        Real.pi⁻¹ * (|x| ^ (-((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
          |Real.sin (((n + 1 : ℕ) : ℝ) * φ)| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM1 (inv_pos.mpr Real.pi_pos).le) (abs_nonneg _)
    have hpiM : Real.pi⁻¹ * M = (Real.sin φ)⁻¹ := by
      dsimp [M]; field_simp [Real.pi_ne_zero, hsin_pos.ne']
    rw [hpiM] at h1 h2
    calc (1 : ℝ) = (Real.sin φ)⁻¹ * Real.sin φ := (inv_mul_cancel₀ hsin_pos.ne').symm
      _ ≤ (Real.sin φ)⁻¹ * (|Real.sin ((n : ℝ) * φ)| + |Real.sin (((n + 1 : ℕ) : ℝ) * φ)|) :=
          mul_le_mul_of_nonneg_left (hsin_pair n) (by positivity)
      _ = (Real.sin φ)⁻¹ * |Real.sin ((n : ℝ) * φ)| +
            (Real.sin φ)⁻¹ * |Real.sin (((n + 1 : ℕ) : ℝ) * φ)| := by ring
      _ ≤ _ := add_le_add h1 h2
  have hge1 : 1 ≤ (0 : ℝ) := ge_of_tendsto hlim_sum hev_ge
  linarith

/-- **Corollary 1, Item 2 (partial-sum divergence on `0 < |x| < 1`)**: for
`α = 1`, `|θ| < 1`, and `0 < |x| < 1`, the partial sums of the large-`x` power series
do not converge to any finite limit as `N → ∞`. -/
theorem not_tendsto_stableFormCCDFSeriesSum_one {θ x : ℝ} (hθ : |θ| < 1) (hx0 : x ≠ 0)
    (hx1 : |x| < 1) :
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ stableFormCCDFSeriesSum |x| 1 (θ * Real.sign x) N)
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_stableFormCCDFSeriesTerm_one hθ hx0 hx1
    (tendsto_stableFormCCDFSeriesTerm_zero_of_tendsto_seriesSum hL)

/-- **Corollary 1, Item 2 (non-summability on `0 < |x| < 1`)**: for
`α = 1`, `|θ| < 1`, and `0 < |x| < 1`, the power series is not summable (implied by
`not_tendsto_stableFormCCDFSeriesTerm_one`). -/
theorem not_summable_stableFormCCDFSeriesTerm_one {θ x : ℝ} (hθ : |θ| < 1) (hx0 : x ≠ 0)
    (hx1 : |x| < 1) :
    ¬ Summable (stableFormCCDFSeriesTerm |x| 1 (θ * Real.sign x)) :=
  fun hsum ↦ not_tendsto_stableFormCCDFSeriesTerm_one hθ hx0 hx1 hsum.tendsto_atTop_zero

private lemma tendsto_sum_range_sin_nat_mul_div_nat {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < 2 * Real.pi) :
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, Real.sin ((n : ℝ) * ψ) / (n : ℝ))
      atTop (𝓝 L) := by
  have hhalf_pos : 0 < Real.sin (ψ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, Real.sin ((k : ℝ) * ψ)
  have hS_bd : ∀ N : ℕ, |S N| ≤ (Real.sin (ψ / 2))⁻¹ := by
    intro N
    have htel : 2 * Real.sin (ψ / 2) * S N =
        Real.cos (ψ / 2) - Real.cos (((N : ℝ) - 1 / 2) * ψ) := by
      dsimp [S]
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, CharP.cast_eq_zero]
        have : ((0 : ℝ) - 1 / 2) * ψ = -(ψ / 2) := by ring
        rw [this, Real.cos_neg, sub_self]
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hprod : 2 * Real.sin (ψ / 2) * Real.sin ((n : ℝ) * ψ) =
            Real.cos (((n : ℝ) - 1 / 2) * ψ) - Real.cos ((((n + 1 : ℕ) : ℝ) - 1 / 2) * ψ) := by
          have h1 : (((n + 1 : ℕ) : ℝ) - 1 / 2) * ψ = (n : ℝ) * ψ + ψ / 2 := by push_cast; ring
          have h2 : ((n : ℝ) - 1 / 2) * ψ = (n : ℝ) * ψ - ψ / 2 := by ring
          rw [h1, h2, Real.cos_sub, Real.cos_add]
          ring
        linarith
    have hnum : |Real.cos (ψ / 2) - Real.cos (((N : ℝ) - 1 / 2) * ψ)| ≤ 2 := by
      have h1 := abs_sub_le (Real.cos (ψ / 2)) 0 (Real.cos (((N : ℝ) - 1 / 2) * ψ))
      simp only [sub_zero, zero_sub, abs_neg] at h1
      linarith [Real.abs_cos_le_one (ψ / 2), Real.abs_cos_le_one (((N : ℝ) - 1 / 2) * ψ)]
    have habs : 2 * Real.sin (ψ / 2) * |S N| ≤ 2 := by
      have : |2 * Real.sin (ψ / 2) * S N| = 2 * Real.sin (ψ / 2) * |S N| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      linarith [htel ▸ hnum]
    by_cases h0 : S N = 0
    · simp only [h0, abs_zero]; exact (inv_pos.mpr hhalf_pos).le
    · have : |S N| ≤ 2 / (2 * Real.sin (ψ / 2)) := (le_div_iff₀' (by positivity)).mpr habs
      have hsimp : 2 / (2 * Real.sin (ψ / 2)) = (Real.sin (ψ / 2))⁻¹ := by
        field_simp [hhalf_pos.ne']
      rwa [hsimp] at this
  let B : ℝ := (Real.sin (ψ / 2))⁻¹
  have hB_pos : 0 < B := inv_pos.mpr hhalf_pos
  have hblock : ∀ {M N : ℕ}, 1 ≤ M → M ≤ N →
      |∑ k ∈ Finset.Ico M N, Real.sin ((k : ℝ) * ψ) / (k : ℝ)| ≤ 2 * B / (M : ℝ) := by
    intro M N hM1 hMN
    rcases eq_or_lt_of_le hMN with rfl | hlt
    · simp only [Finset.Ico_self, Finset.sum_empty, abs_zero]
      positivity
    · have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
      have hparts : ∑ k ∈ Finset.Ico M N, Real.sin ((k : ℝ) * ψ) / (k : ℝ) =
          S N / ((N - 1 : ℕ) : ℝ) - S M / (M : ℝ) +
            ∑ k ∈ Finset.Ico M (N - 1),
              S (k + 1) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
        have hstep : ∀ k ∈ Finset.Ico M N,
            Real.sin ((k : ℝ) * ψ) / (k : ℝ) =
              S (k + 1) / (k : ℝ) - S k / (k : ℝ) := fun k _ ↦ by
          dsimp [S]; rw [Finset.sum_range_succ]; ring
        rw [Finset.sum_congr rfl hstep]
        clear hstep hMN hNm1_pos
        induction N, hlt using Nat.le_induction with
        | base =>
          have hsub : M + 1 - 1 = M := Nat.add_sub_cancel M 1
          rw [hsub, Finset.Ico_self, Finset.sum_empty, add_zero, Nat.Ico_succ_singleton,
            Finset.sum_singleton]
        | succ m hm ih =>
          have hm_le : M ≤ m := Nat.le_of_succ_le hm
          have hm1 : 1 ≤ m := hM1.trans hm_le
          have hIco : Finset.Ico M (m + 1) = insert m (Finset.Ico M m) := by
            rw [← Finset.insert_Ico_right_eq_Ico_add_one hm_le]
          have hIco2 : Finset.Ico M m = insert (m - 1) (Finset.Ico M (m - 1)) := by
            have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
            conv_lhs => rw [← hsub]
            rw [← Finset.insert_Ico_right_eq_Ico_add_one (by omega : M ≤ m - 1)]
          rw [hIco, Finset.sum_insert Finset.right_notMem_Ico, ih, Nat.add_sub_cancel,
            hIco2, Finset.sum_insert Finset.right_notMem_Ico]
          have hsub : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
            congr 1; exact Nat.sub_add_cancel hm1
          have hsub_s : S (m - 1 + 1) = S m := by congr 1; omega
          rw [hsub, hsub_s]
          ring
      rw [hparts]
      have hsum_bd : |∑ k ∈ Finset.Ico M (N - 1),
          S (k + 1) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤
          B * (1 / (M : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)) := by
        calc |∑ k ∈ Finset.Ico M (N - 1),
                S (k + 1) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))|
            ≤ ∑ k ∈ Finset.Ico M (N - 1),
                |S (k + 1) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Ico M (N - 1),
                B * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk1 : 1 ≤ k := hM1.trans (Finset.mem_Ico.mp hk).1
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
              have hdiff_nonneg : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
                have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
                exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one hk_pos this)
              rw [abs_mul, abs_of_nonneg hdiff_nonneg]
              exact mul_le_mul_of_nonneg_right (hS_bd (k + 1)) hdiff_nonneg
          _ = B * (1 / (M : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)) := by
              rw [← Finset.mul_sum]
              congr 1
              have htel2 : ∀ a b : ℕ, a ≤ b →
                  ∑ k ∈ Finset.Ico a b, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
                    1 / (a : ℝ) - 1 / (b : ℝ) := by
                intro a b hab
                induction b, hab using Nat.le_induction with
                | base => simp
                | succ m hm ih =>
                  rw [← Finset.insert_Ico_right_eq_Ico_add_one hm,
                    Finset.sum_insert Finset.right_notMem_Ico, ih]
                  ring
              exact htel2 M (N - 1) (by omega)
      have ht1 : |S N / ((N - 1 : ℕ) : ℝ)| ≤ B / ((N - 1 : ℕ) : ℝ) := by
        rw [abs_div, abs_of_pos hNm1_pos]; exact div_le_div_of_nonneg_right (hS_bd N) hNm1_pos.le
      have ht2 : |S M / (M : ℝ)| ≤ B / (M : ℝ) := by
        rw [abs_div, abs_of_pos hM_pos]; exact div_le_div_of_nonneg_right (hS_bd M) hM_pos.le
      have habs1 := abs_add_le (S N / ((N - 1 : ℕ) : ℝ) - S M / (M : ℝ))
        (∑ k ∈ Finset.Ico M (N - 1), S (k + 1) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)))
      have habs2 := abs_sub_le (S N / ((N - 1 : ℕ) : ℝ)) 0 (S M / (M : ℝ))
      simp only [sub_zero, zero_sub, abs_neg] at habs2
      linarith [show B * (1 / (M : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)) =
          B / (M : ℝ) - B / ((N - 1 : ℕ) : ℝ) by ring,
        show 2 * B / (M : ℝ) = B / (M : ℝ) + B / (M : ℝ) by ring]
  have hcauchy :
      CauchySeq (fun N : ℕ ↦ ∑ n ∈ Finset.range N, Real.sin ((n : ℝ) * ψ) / (n : ℝ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M0, hM0⟩ := exists_nat_gt (2 * B / ε)
    let M : ℕ := max 1 M0
    have hM1 : 1 ≤ M := le_max_left 1 M0
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hM_lt : 2 * B / (M : ℝ) < ε := by
      rw [div_lt_iff₀ hM_pos, mul_comm ε]
      have h1 : 2 * B / ε < (M : ℝ) := hM0.trans_le (by exact_mod_cast le_max_right 1 M0)
      exact (div_lt_iff₀ hε).mp h1
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [Real.dist_eq, abs_sub_comm, ← Finset.sum_Ico_eq_sub _ hmn]
    calc |∑ k ∈ Finset.Ico m n, Real.sin ((k : ℝ) * ψ) / (k : ℝ)|
        ≤ 2 * B / (m : ℝ) := hblock (hM1.trans hm) hmn
      _ ≤ 2 * B / (M : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hM_pos (by exact_mod_cast hm)
      _ < ε := hM_lt
  exact cauchySeq_tendsto_of_complete hcauchy

/-- **Corollary 1, Item 2 (partial-sum convergence on `|x| = 1`)**:
for `α = 1`, `|θ| ≤ 1`, and `|x| = 1` (`x = ±1`), the partial sums of the large-`x` power series
converge as `N → ∞` (via Dirichlet's test for `∑ sin(n ψ) / n` when `|θ| < 1`, and identically
when `θ = ±1`). -/
theorem tendsto_stableFormCCDFSeriesSum_one_of_abs_eq_one {θ x : ℝ} (hθ : |θ| ≤ 1)
    (hx : |x| = 1) :
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ stableFormCCDFSeriesSum |x| 1 (θ * Real.sign x) N)
      atTop (𝓝 L) := by
  simp_rw [stableFormCCDFSeriesSum_eq_sum_range]
  rw [hx]
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hsign_abs : |Real.sign x| = 1 := by
    rcases hx0.lt_or_gt with hx' | hx' <;> simp [Real.sign_of_neg, Real.sign_of_pos, hx']
  let θ' : ℝ := θ * Real.sign x
  have hθ' : |θ'| ≤ 1 := by dsimp [θ']; rw [abs_mul, hsign_abs, mul_one]; exact hθ
  rcases eq_or_lt_of_le hθ' with h1 | hlt
  · refine ⟨0, ?_⟩
    have hzero : ∀ n : ℕ, stableFormCCDFSeriesTerm 1 1 θ' n = 0 := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [stableFormCCDFSeriesTerm_def]
        rcases abs_eq zero_le_one |>.mp h1 with hpos1 | hneg1
        · have hsin : Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ')) = 0 := by
            rw [hpos1]; convert Real.sin_nat_mul_pi n using 2; ring
          rw [hsin]; simp
        · have hsin : Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ')) = 0 := by
            rw [hneg1]; simp
          rw [hsin]; simp
    have hzero_sum : ∀ N : ℕ, ∑ n ∈ Finset.range N, stableFormCCDFSeriesTerm 1 1 θ' n = 0 :=
      fun N ↦ Finset.sum_eq_zero fun n _ ↦ hzero n
    rw [funext hzero_sum]
    exact tendsto_const_nhds
  · let ψ : ℝ := Real.pi / 2 * (1 - θ')
    have hψ0 : 0 < ψ := by
      dsimp [ψ]; have := (abs_lt.mp hlt).2; nlinarith [Real.pi_pos]
    have hψ1 : ψ < 2 * Real.pi := by
      dsimp [ψ]; have := (abs_lt.mp hlt).1; nlinarith [Real.pi_pos]
    obtain ⟨L₀, hL₀⟩ := tendsto_sum_range_sin_nat_mul_div_nat hψ0 hψ1
    refine ⟨Real.pi⁻¹ * L₀, ?_⟩
    have hterm_eq : ∀ n : ℕ, stableFormCCDFSeriesTerm 1 1 θ' n =
        Real.pi⁻¹ * (Real.sin ((n : ℝ) * ψ) / (n : ℝ)) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
        have hGn : Real.Gamma (1 * (n : ℝ)) = ((n - 1).factorial : ℝ) := by
          rw [one_mul]
          conv_lhs => rw [← Nat.sub_add_cancel hn1, Nat.cast_add, Nat.cast_one]
          exact Real.Gamma_nat_eq_factorial (n - 1)
        have hfacn : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
          have hnat : n.factorial = n * (n - 1).factorial := by
            conv_lhs => rw [← Nat.sub_add_cancel hn1, Nat.factorial_succ, Nat.sub_add_cancel hn1]
          exact_mod_cast hnat
        have hG : Real.Gamma (1 * (n : ℝ)) / (n.factorial : ℝ) = 1 / (n : ℝ) := by
          rw [hGn, hfacn]; field_simp [hn_pos.ne', hfac_pos.ne']
        have hsin_eq : (-1 : ℝ) ^ (n + 1) * Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ')) =
            Real.sin ((n : ℝ) * ψ) := by
          have harg : Real.pi / 2 * 1 * (n : ℝ) * (1 + θ') =
              (n : ℝ) * Real.pi - (n : ℝ) * ψ := by
            dsimp [ψ]; ring
          rw [harg, Real.sin_nat_mul_pi_sub]
          calc (-1 : ℝ) ^ (n + 1) * -((-1 : ℝ) ^ n * Real.sin ((n : ℝ) * ψ))
              = ((-1 : ℝ) ^ n) ^ 2 * Real.sin ((n : ℝ) * ψ) := by ring
            _ = Real.sin ((n : ℝ) * ψ) := by
                rw [← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]
        rw [stableFormCCDFSeriesTerm_def, Real.one_rpow, mul_one]
        calc Real.pi⁻¹ * ((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ) * Real.Gamma (1 * (n : ℝ)) *
                Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ')))
            = Real.pi⁻¹ * ((Real.Gamma (1 * (n : ℝ)) / (n.factorial : ℝ)) *
                ((-1 : ℝ) ^ (n + 1) * Real.sin (Real.pi / 2 * 1 * (n : ℝ) * (1 + θ')))) := by
              ring
          _ = Real.pi⁻¹ * (Real.sin ((n : ℝ) * ψ) / (n : ℝ)) := by
              rw [hG, hsin_eq]; ring
    have hsum_eq : ∀ N : ℕ, ∑ n ∈ Finset.range N, stableFormCCDFSeriesTerm 1 1 θ' n =
        Real.pi⁻¹ * ∑ n ∈ Finset.range N, Real.sin ((n : ℝ) * ψ) / (n : ℝ) := by
      intro N
      simp_rw [hterm_eq, ← Finset.mul_sum]
    rw [funext hsum_eq]
    exact hL₀.const_mul Real.pi⁻¹

/-- At the upper skewness boundary `θ * sign x = 2 / α - 1`, every term of the large-`x` CDF
series vanishes identically because `sin((π / 2) * α * n * (1 + θ * sign x)) = sin(n * π) = 0`. -/
theorem stableFormCCDFSeriesTerm_eq_zero_of_mul_sign_eq {α θ x : ℝ} (hα : α ≠ 0)
    (heq : θ * Real.sign x = 2 / α - 1) (n : ℕ) :
    stableFormCCDFSeriesTerm |x| α (θ * Real.sign x) n = 0 := by
  rw [stableFormCCDFSeriesTerm_def, heq]
  have harg : Real.pi / 2 * α * (n : ℝ) * (1 + (2 / α - 1)) = (n : ℝ) * Real.pi := by
    field_simp [hα]
    ring
  rw [harg, Real.sin_nat_mul_pi]
  simp

/-- **Corollary 1, Item 3 (endpoint convergence at `θ * sign x = 2 / α - 1`)**: for `1 < α ≤ 2`
and `θ * sign x = 2 / α - 1`, every series term vanishes identically, so the partial sums
converge to `0` as `N → ∞`. -/
theorem tendsto_stableFormCCDFSeriesSum_of_one_lt_of_eq {α θ x : ℝ} (hα : α ∈ Ioc 1 2)
    (heq : θ * Real.sign x = 2 / α - 1) :
    Tendsto (fun N : ℕ ↦ stableFormCCDFSeriesSum |x| α (θ * Real.sign x) N) atTop (𝓝 0) := by
  have hzero : ∀ N : ℕ, stableFormCCDFSeriesSum |x| α (θ * Real.sign x) N = 0 := fun N ↦ by
    rw [stableFormCCDFSeriesSum_eq_sum_range]
    exact Finset.sum_eq_zero fun n _ ↦
      stableFormCCDFSeriesTerm_eq_zero_of_mul_sign_eq (by linarith [hα.1]) heq n
  simp_rw [hzero]
  exact tendsto_const_nhds

/-- **Corollary 1, Item 3 (endpoint summability at `θ * sign x = 2 / α - 1`)**: for `1 < α ≤ 2`
and `θ * sign x = 2 / α - 1`, every series term vanishes identically, so the series is summable
(with sum `0`). -/
theorem summable_stableFormCCDFSeriesTerm_of_one_lt_of_eq {α θ x : ℝ} (hα : α ∈ Ioc 1 2)
    (heq : θ * Real.sign x = 2 / α - 1) :
    Summable (stableFormCCDFSeriesTerm |x| α (θ * Real.sign x)) := by
  have hzero : stableFormCCDFSeriesTerm |x| α (θ * Real.sign x) = fun _ ↦ 0 :=
    funext (stableFormCCDFSeriesTerm_eq_zero_of_mul_sign_eq (by linarith [hα.1]) heq)
  rw [hzero]
  exact summable_zero

/-- **Corollary 1, Item 3 (sharp termwise non-vanishing for `1 < α ≤ 2`)**: for `1 < α ≤ 2`,
any admissible `|θ| ≤ min 1 (2 / α - 1)`, `x ≠ 0`, and `θ * sign x ≠ 2 / α - 1`, the series terms
do not tend to `0` (consecutive pairs `|term n| + |term (n + 1)|` eventually exceed `1`). This
covers both `|θ| < 2 / α - 1` and the opposite-sign endpoint `θ * sign x = -(2 / α - 1)` when
`1 < α < 2`. -/
theorem not_tendsto_stableFormCCDFSeriesTerm_of_one_lt_of_ne {α θ x : ℝ} (hα : α ∈ Ioc 1 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hne : θ * Real.sign x ≠ 2 / α - 1) (hx : x ≠ 0) :
    ¬ Tendsto (stableFormCCDFSeriesTerm |x| α (θ * Real.sign x)) atTop (𝓝 0) := by
  intro h0
  let θ' : ℝ := θ * Real.sign x
  have hsign_abs : |Real.sign x| = 1 := by
    rcases hx.lt_or_gt with hx' | hx' <;> simp [Real.sign_of_neg, Real.sign_of_pos, hx']
  have hθ'_le : |θ'| ≤ 2 / α - 1 := by
    dsimp [θ']; rw [abs_mul, hsign_abs, mul_one]; exact hθ.trans (min_le_right _ _)
  let φ : ℝ := Real.pi / 2 * α * (1 + θ')
  have hφ_pos : 0 < φ := by
    dsimp [φ]
    have hα0 : 0 < α := by linarith [hα.1]
    have hlo : -(2 / α - 1) ≤ θ' := (abs_le.mp hθ'_le).1
    have h1 : 2 - 2 / α ≤ 1 + θ' := by linarith
    have h2 : 0 < 2 - 2 / α := by
      have : 2 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith [hα.1])
      linarith
    have h1p : 0 < 1 + θ' := h2.trans_le h1
    positivity
  have hφ_lt : φ < Real.pi := by
    dsimp [φ]
    have hhi_le : θ' ≤ 2 / α - 1 := (abs_le.mp hθ'_le).2
    have hhi : θ' < 2 / α - 1 := lt_of_le_of_ne hhi_le hne
    have h1 : α * (1 + θ') < 2 := by
      have hmul := mul_lt_mul_of_pos_left (show 1 + θ' < 2 / α by linarith)
        (by linarith [hα.1] : 0 < α)
      rwa [mul_div_cancel₀ _ (by linarith [hα.1] : α ≠ 0)] at hmul
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
  have hsin_pair : ∀ n : ℕ,
      Real.sin φ ≤ |Real.sin ((n : ℝ) * φ)| + |Real.sin (((n + 1 : ℕ) : ℝ) * φ)| := by
    intro n
    have hdiff : ((n + 1 : ℕ) : ℝ) * φ - (n : ℝ) * φ = φ := by push_cast; ring
    have hsub := Real.sin_sub (((n + 1 : ℕ) : ℝ) * φ) ((n : ℝ) * φ)
    rw [hdiff] at hsub
    have habs : |Real.sin φ| ≤ |Real.sin (((n + 1 : ℕ) : ℝ) * φ) * Real.cos ((n : ℝ) * φ)| +
        |Real.cos (((n + 1 : ℕ) : ℝ) * φ) * Real.sin ((n : ℝ) * φ)| := by
      rw [hsub]; exact abs_sub _ _
    rw [abs_of_pos hsin_pos, abs_mul, abs_mul] at habs
    have h1 : |Real.sin (((n + 1 : ℕ) : ℝ) * φ)| * |Real.cos ((n : ℝ) * φ)| ≤
        |Real.sin (((n + 1 : ℕ) : ℝ) * φ)| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    have h2 : |Real.cos (((n + 1 : ℕ) : ℝ) * φ)| * |Real.sin ((n : ℝ) * φ)| ≤
        1 * |Real.sin ((n : ℝ) * φ)| :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    linarith
  have hlim_inf : Tendsto (fun n : ℕ ↦
      Real.Gamma (α * (n : ℝ)) / (n.factorial : ℝ) * |x| ^ (-(α * (n : ℝ)))) atTop atTop :=
    tendsto_gamma_div_factorial_mul_rpow_atTop hα.1 (abs_pos.mpr hx)
  have hlim_sum : Tendsto (fun n : ℕ ↦
      |stableFormCCDFSeriesTerm |x| α θ' n| + |stableFormCCDFSeriesTerm |x| α θ' (n + 1)|)
      atTop (𝓝 0) := by
    simpa using h0.abs.add (h0.abs.comp (tendsto_add_atTop_nat 1))
  have hev_ge : ∀ᶠ n : ℕ in atTop,
      1 ≤ |stableFormCCDFSeriesTerm |x| α θ' n| + |stableFormCCDFSeriesTerm |x| α θ' (n + 1)| := by
    let M : ℝ := Real.pi / Real.sin φ
    filter_upwards [eventually_ge_atTop 1, hlim_inf.eventually (eventually_ge_atTop M),
      (tendsto_add_atTop_nat 1).eventually (hlim_inf.eventually (eventually_ge_atTop M))] with
      n hn1 hM0 hM1
    have habs_term : ∀ m : ℕ, 1 ≤ m →
        |stableFormCCDFSeriesTerm |x| α θ' m| =
          Real.pi⁻¹ * (Real.Gamma (α * (m : ℝ)) / (m.factorial : ℝ) * |x| ^ (-(α * (m : ℝ)))) *
            |Real.sin ((m : ℝ) * φ)| := by
      intro m hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hG : 0 < Real.Gamma (α * (m : ℝ)) :=
        Real.Gamma_pos_of_pos (mul_pos (by linarith [hα.1]) hm_pos)
      have hfac : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hxp : 0 < |x| ^ (-(α * (m : ℝ))) := Real.rpow_pos_of_pos (abs_pos.mpr hx) _
      rw [stableFormCCDFSeriesTerm_def, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr Real.pi_pos), abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos hfac, abs_of_pos hG, abs_of_pos hxp]
      have harg : Real.pi / 2 * α * (m : ℝ) * (1 + θ') = (m : ℝ) * φ := by dsimp [φ]; ring
      rw [harg]; ring
    rw [habs_term n hn1, habs_term (n + 1) (by omega)]
    have h1 : Real.pi⁻¹ * M * |Real.sin ((n : ℝ) * φ)| ≤
        Real.pi⁻¹ * (Real.Gamma (α * (n : ℝ)) / (n.factorial : ℝ) * |x| ^ (-(α * (n : ℝ)))) *
          |Real.sin ((n : ℝ) * φ)| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM0 (inv_pos.mpr Real.pi_pos).le) (abs_nonneg _)
    have h2 : Real.pi⁻¹ * M * |Real.sin (((n + 1 : ℕ) : ℝ) * φ)| ≤
        Real.pi⁻¹ * (Real.Gamma (α * ((n + 1 : ℕ) : ℝ)) / ((n + 1).factorial : ℝ) *
          |x| ^ (-(α * ((n + 1 : ℕ) : ℝ)))) * |Real.sin (((n + 1 : ℕ) : ℝ) * φ)| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM1 (inv_pos.mpr Real.pi_pos).le) (abs_nonneg _)
    have hpiM : Real.pi⁻¹ * M = (Real.sin φ)⁻¹ := by
      dsimp [M]; field_simp [Real.pi_ne_zero, hsin_pos.ne']
    rw [hpiM] at h1 h2
    calc (1 : ℝ) = (Real.sin φ)⁻¹ * Real.sin φ := (inv_mul_cancel₀ hsin_pos.ne').symm
      _ ≤ (Real.sin φ)⁻¹ * (|Real.sin ((n : ℝ) * φ)| + |Real.sin (((n + 1 : ℕ) : ℝ) * φ)|) :=
          mul_le_mul_of_nonneg_left (hsin_pair n) (by positivity)
      _ = (Real.sin φ)⁻¹ * |Real.sin ((n : ℝ) * φ)| +
            (Real.sin φ)⁻¹ * |Real.sin (((n + 1 : ℕ) : ℝ) * φ)| := by ring
      _ ≤ _ := add_le_add h1 h2
  have hge1 : 1 ≤ (0 : ℝ) := ge_of_tendsto hlim_sum hev_ge
  linarith

/-- **Corollary 1, Item 3 (sharp partial-sum divergence for `1 < α ≤ 2`)**: for `1 < α ≤ 2`,
any admissible `|θ| ≤ min 1 (2 / α - 1)`, `x ≠ 0`, and `θ * sign x ≠ 2 / α - 1`, the partial sums
of the large-`x` power series do not converge to any finite limit as `N → ∞`. This covers both
`|θ| < 2 / α - 1` and the opposite-sign endpoint `θ * sign x = -(2 / α - 1)` when `1 < α < 2`. -/
theorem not_tendsto_stableFormCCDFSeriesSum_of_one_lt_of_ne {α θ x : ℝ} (hα : α ∈ Ioc 1 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hne : θ * Real.sign x ≠ 2 / α - 1) (hx : x ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ stableFormCCDFSeriesSum |x| α (θ * Real.sign x) N)
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_stableFormCCDFSeriesTerm_of_one_lt_of_ne hα hθ hne hx
    (tendsto_stableFormCCDFSeriesTerm_zero_of_tendsto_seriesSum hL)

/-- **Corollary 1, Item 3 (sharp non-summability for `1 < α ≤ 2`)**: for `1 < α ≤ 2`,
any admissible `|θ| ≤ min 1 (2 / α - 1)`, `x ≠ 0`, and `θ * sign x ≠ 2 / α - 1`, the series is
not summable (implied by `not_tendsto_stableFormCCDFSeriesTerm_of_one_lt_of_ne`). -/
theorem not_summable_stableFormCCDFSeriesTerm_of_one_lt_of_ne {α θ x : ℝ} (hα : α ∈ Ioc 1 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hne : θ * Real.sign x ≠ 2 / α - 1) (hx : x ≠ 0) :
    ¬ Summable (stableFormCCDFSeriesTerm |x| α (θ * Real.sign x)) :=
  fun hsum ↦ not_tendsto_stableFormCCDFSeriesTerm_of_one_lt_of_ne hα hθ hne hx
    hsum.tendsto_atTop_zero

/-- **Corollary 1, Item 3 (complete partial-sum divergence iff characterization for `1 < α ≤ 2`)**:
across the full closed admissible region `1 < α ≤ 2`, `|θ| ≤ min 1 (2 / α - 1)`, and `x ≠ 0`, the
partial sums diverge as `N → ∞` if and only if `θ * sign x ≠ 2 / α - 1`. -/
theorem not_tendsto_stableFormCCDFSeriesSum_of_one_lt_iff {α θ x : ℝ} (hα : α ∈ Ioc 1 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hx : x ≠ 0) :
    (¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ stableFormCCDFSeriesSum |x| α (θ * Real.sign x) N)
      atTop (𝓝 L)) ↔ θ * Real.sign x ≠ 2 / α - 1 := by
  constructor
  · intro hdiv heq
    exact hdiv ⟨0, tendsto_stableFormCCDFSeriesSum_of_one_lt_of_eq hα heq⟩
  · intro hne
    exact not_tendsto_stableFormCCDFSeriesSum_of_one_lt_of_ne hα hθ hne hx

/-- **Corollary 1, Item 3 (complete termwise non-vanishing iff characterization for
`1 < α ≤ 2`)**: across the full closed admissible region `1 < α ≤ 2`, `|θ| ≤ min 1 (2 / α - 1)`,
and `x ≠ 0`, the series terms fail to tend to `0` if and only if `θ * sign x ≠ 2 / α - 1`. -/
theorem not_tendsto_stableFormCCDFSeriesTerm_of_one_lt_iff {α θ x : ℝ} (hα : α ∈ Ioc 1 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hx : x ≠ 0) :
    (¬ Tendsto (stableFormCCDFSeriesTerm |x| α (θ * Real.sign x)) atTop (𝓝 0)) ↔
      θ * Real.sign x ≠ 2 / α - 1 := by
  constructor
  · intro hnt heq
    have hzero : stableFormCCDFSeriesTerm |x| α (θ * Real.sign x) = fun _ ↦ 0 :=
      funext (stableFormCCDFSeriesTerm_eq_zero_of_mul_sign_eq (by linarith [hα.1]) heq)
    rw [hzero] at hnt
    exact hnt tendsto_const_nhds
  · intro hne
    exact not_tendsto_stableFormCCDFSeriesTerm_of_one_lt_of_ne hα hθ hne hx

/-- **Corollary 1, Item 3 (complete non-summability iff characterization for `1 < α ≤ 2`)**:
across the full closed admissible region `1 < α ≤ 2`, `|θ| ≤ min 1 (2 / α - 1)`, and `x ≠ 0`, the
series is not summable if and only if `θ * sign x ≠ 2 / α - 1`. -/
theorem not_summable_stableFormCCDFSeriesTerm_of_one_lt_iff {α θ x : ℝ} (hα : α ∈ Ioc 1 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hx : x ≠ 0) :
    ¬ Summable (stableFormCCDFSeriesTerm |x| α (θ * Real.sign x)) ↔
      θ * Real.sign x ≠ 2 / α - 1 := by
  constructor
  · intro hns heq
    exact hns (summable_stableFormCCDFSeriesTerm_of_one_lt_of_eq hα heq)
  · intro hne
    exact not_summable_stableFormCCDFSeriesTerm_of_one_lt_of_ne hα hθ hne hx

private lemma mul_sign_ne_of_abs_lt {α θ x : ℝ} (hα : α ∈ Ioc 1 2)
    (hθ : |θ| < 2 / α - 1) (hx : x ≠ 0) :
    |θ| ≤ min 1 (2 / α - 1) ∧ θ * Real.sign x ≠ 2 / α - 1 := by
  have hlt1 : 2 / α - 1 < 1 := by
    have : 2 / α < 2 := (div_lt_iff₀ (by linarith [hα.1])).mpr (by linarith [hα.1])
    linarith
  refine ⟨le_min (hθ.trans hlt1).le hθ.le, ?_⟩
  have hsign_abs : |Real.sign x| = 1 := by
    rcases hx.lt_or_gt with hx' | hx' <;> simp [Real.sign_of_neg, Real.sign_of_pos, hx']
  intro heq
  have h1 : |θ * Real.sign x| = 2 / α - 1 := by
    rw [heq, abs_of_nonneg]
    exact (abs_nonneg θ).trans hθ.le
  rw [abs_mul, hsign_abs, mul_one] at h1
  linarith

/-- **Corollary 1, Item 3 (partial-sum divergence for `1 < α ≤ 2`, `|\theta| < 2 / α - 1`)**:
for `1 < α ≤ 2`, `|\theta| < 2 / α - 1`, and `x ≠ 0`, the partial sums of the large-`x` power
series diverge as `N → ∞`. -/
theorem not_tendsto_stableFormCCDFSeriesSum_of_one_lt {α θ x : ℝ} (hα : α ∈ Ioc 1 2)
    (hθ : |θ| < 2 / α - 1) (hx : x ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ stableFormCCDFSeriesSum |x| α (θ * Real.sign x) N)
      atTop (𝓝 L) := by
  obtain ⟨hθ_adm, hne⟩ := mul_sign_ne_of_abs_lt hα hθ hx
  exact not_tendsto_stableFormCCDFSeriesSum_of_one_lt_of_ne hα hθ_adm hne hx

/-- **Corollary 1, Item 3 (termwise non-vanishing for `1 < α ≤ 2`, `|\theta| < 2 / α - 1`)**:
for `1 < α ≤ 2`, `|\theta| < 2 / α - 1`, and `x ≠ 0`, the series terms do not tend to `0`. -/
theorem not_tendsto_stableFormCCDFSeriesTerm_of_one_lt {α θ x : ℝ} (hα : α ∈ Ioc 1 2)
    (hθ : |θ| < 2 / α - 1) (hx : x ≠ 0) :
    ¬ Tendsto (stableFormCCDFSeriesTerm |x| α (θ * Real.sign x)) atTop (𝓝 0) := by
  obtain ⟨hθ_adm, hne⟩ := mul_sign_ne_of_abs_lt hα hθ hx
  exact not_tendsto_stableFormCCDFSeriesTerm_of_one_lt_of_ne hα hθ_adm hne hx

/-- **Corollary 1, Item 3 (non-summability for `1 < α ≤ 2`, `|\theta| < 2 / α - 1`)**:
for `1 < α ≤ 2`, `|\theta| < 2 / α - 1`, and `x ≠ 0`, the series is not summable. -/
theorem not_summable_stableFormCCDFSeriesTerm_of_one_lt {α θ x : ℝ} (hα : α ∈ Ioc 1 2)
    (hθ : |θ| < 2 / α - 1) (hx : x ≠ 0) :
    ¬ Summable (stableFormCCDFSeriesTerm |x| α (θ * Real.sign x)) := by
  obtain ⟨hθ_adm, hne⟩ := mul_sign_ne_of_abs_lt hα hθ hx
  exact not_summable_stableFormCCDFSeriesTerm_of_one_lt_of_ne hα hθ_adm hne hx

/-- **Corollary 1, Item 3 (Eq. (16), asymptotic
expansion)**: for `1 < α ≤ 2`, any admissible `θ`, and any `1 ≤ N`, the truncated approximation
error `G(x, α, θ) - G_N(x, α, θ)` is `O(|x|^{-α N})` as `|x| → ∞` (`Filter.cocompact ℝ`). -/
theorem isBigO_stableFormCCDF_sub_approx {α θ : ℝ} (hα : α ∈ Ioc 1 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) {N : ℕ} (hN : 1 ≤ N) :
    (fun x : ℝ ↦ stableFormCCDF α θ 1 x - stableFormCCDFApprox x α θ N) =O[Filter.cocompact ℝ]
      (fun x : ℝ ↦ |x| ^ (-(α * (N : ℝ)))) := by
  have hθ_ne : |θ| ≠ 1 := by
    have hlt : 2 / α - 1 < 1 := by
      have : 2 / α < 2 := (div_lt_iff₀ (by linarith [hα.1])).mpr (by linarith [hα.1])
      linarith
    exact ((hθ.trans (min_le_right _ _)).trans_lt hlt).ne
  have hev_bd := abs_stableFormCCDF_sub_seriesSum_le_eventually ⟨by linarith [hα.1], hα.2⟩
    hθ hθ_ne hN
  have hev_one : ∀ᶠ x : ℝ in Filter.cocompact ℝ, 1 ≤ |x| := by
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    exact ⟨(eventually_le_atBot (-1 : ℝ)).mono fun x hx ↦ by
        rw [abs_of_nonpos (by linarith)]; linarith,
      (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
        rw [abs_of_nonneg (by linarith)]; exact hx⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let C : ℝ := (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) /
    (Real.pi * (N.factorial : ℝ))
  have hC : 0 ≤ C := by
    have hG1 : 0 < Real.Gamma (α * (N : ℝ)) :=
      Real.Gamma_pos_of_pos (mul_pos (by linarith [hα.1]) hN_pos)
    have hG2 : 0 < Real.Gamma (α * ((N : ℝ) + 1)) :=
      Real.Gamma_pos_of_pos (mul_pos (by linarith [hα.1]) (by linarith))
    positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hev_bd, hev_one] with x hx_bd hx1
  have hxp_pos : 0 < |x| ^ (-(α * (N : ℝ))) := Real.rpow_pos_of_pos (by linarith) _
  have hx_neg_le : |x| ^ (-α) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hx1 (by linarith [hα.1]))
  have hG2_pos : 0 < Real.Gamma (α * ((N : ℝ) + 1)) :=
    Real.Gamma_pos_of_pos (mul_pos (by linarith [hα.1]) (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hxp_pos]
  refine hx_bd.trans ?_
  rw [stableFormCCDFRemainderBound_def]
  dsimp [C]
  have hnum : Real.Gamma (α * (N : ℝ)) + |x| ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1)) ≤
      Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1)) := by
    nlinarith
  calc |x| ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) *
        (Real.Gamma (α * (N : ℝ)) + |x| ^ (-α) * Real.Gamma (α * ((N : ℝ) + 1)))
      ≤ |x| ^ (-(α * (N : ℝ))) / (Real.pi * (N.factorial : ℝ)) *
          (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = (Real.Gamma (α * (N : ℝ)) + Real.Gamma (α * ((N : ℝ) + 1))) /
          (Real.pi * (N.factorial : ℝ)) * |x| ^ (-(α * (N : ℝ))) := by ring

end Papers.arxiv_2303_12488
