module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the probability density of a strictly stable law at large $X$", arXiv:2303.03016,
   https://arxiv.org/abs/2303.03016v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03016.PowerSeriesExpansion
public import Papers.arxiv_2303_03016.ZolotarevIntegral

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convergence Regimes, Divergence Refutations, and Threshold Coordinates

This module formalizes Corollary `\ref{corol:pdfCoverg}`, the Stirling root and remainder limits
(`\ref{eq:RN_term}`, `\ref{eq:lim_RN}`), and the threshold coordinate analysis
(`\ref{eq:x_eps_eq}`, `\ref{eq:x_eps_pdf_lim}`, and explicit `x_{ε,1}^N`) of `arXiv:2303.03016`
(`pdf_x2inf_eng.tex:466-573, 692-773, 811-819`).

## Main declarations

* **Stirling root and remainder limits (`eq:RN_term`, `eq:lim_RN`)**:
  `tendsto_remainderRoot_of_lt_one`, `tendsto_remainderRoot_one`, `tendsto_remainderRoot_one'`,
  `tendsto_remainderRoot_of_one_lt`, `tendsto_paperRemainderBound_of_lt_one`,
  `tendsto_paperRemainderBound_one_of_one_lt`, `tendsto_paperRemainderBound_one_of_lt_one`,
  `paperRemainderBound_one_one`, `paperRemainderBound_one_one_zero`,
  `tendsto_paperRemainderBound_one_one`, `not_tendsto_paperRemainderBound_one_one_two_div_pi`,
  `tendsto_paperRemainderBound_of_one_lt`.
* **Corollary `\ref{corol:pdfCoverg}`**:
  * Item 1 (`0 < α < 1`): `summable_stableSeriesTerm_of_lt_one`,
    `tendsto_stableSeriesPartial_of_lt_one`, `hasSum_stableSeriesTerm_of_lt_one`,
    `tendsto_stableSeriesTerm_one_nhdsNE_zero`, `tendsto_stableSeriesPartial_two_nhdsNE_zero`.
  * Item 2 (`α = 1`): recalls `hasSum_stableSeriesTerm_one`, `tendsto_stableSeriesPartial_one`,
    and proves `not_summable_stableSeriesTerm_one_of_le_one`,
    `not_tendsto_stableSeriesPartial_one_of_le_one`.
  * Item 3 (`1 < α ≤ 2`): refutes the literal convergence typo via
    `not_summable_stableSeriesTerm_of_one_lt` and `not_forall_one_lt_summable`, proves
    extremal-zero exactness (`stableSeriesPartial_extremal_eq_zero`,
    `not_tendsto_stableSeriesPartial_extremal`, `stableSeriesPartial_gaussian_eq_zero`,
    `not_tendsto_stableSeriesPartial_gaussian`), and establishes the `o(|x|^{-(α N + 1)})`
    asymptotic expansion `isLittleO_sub_stableSeriesPartial_cobounded`.
* **Threshold coordinates (`eq:x_eps_eq`, `eq:x_eps_pdf_lim`, explicit `x_{ε,1}^N`)**:
  `strictAntiOn_paperRemainderBound`, `continuousOn_paperRemainderBound`,
  `tendsto_paperRemainderBound_nhdsGT_zero`, `tendsto_paperRemainderBound_atTop`,
  `existsUnique_paperRemainderBound_eq`, `thresholdCoord`, `thresholdCoord_pos`,
  `paperRemainderBound_thresholdCoord_eq`, `thresholdCoord_eq_iff`,
  `paperRemainderBound_le_of_thresholdCoord_le`,
  `eventually_abs_sub_le_eps_of_thresholdCoord_le`, `not_forall_thresholdCoord_abs_sub_le`,
  `approxThresholdCoord`, 3-case `N → ∞` limits for both `approxThresholdCoord` and
  `thresholdCoord`, `explicitThresholdCoord`, `paperRemainderBound_le_explicit`,
  `paperRemainderBound_explicitThresholdCoord_lt`, and `thresholdCoord_lt_explicitThresholdCoord`.
* **Non-vacuity witnesses**:
  Concrete witnesses for `IsAdmissible`, `IsNonDegenerate`, and `1 < explicitThresholdCoord`.

## Formalization Notes

* At `pdf_x2inf_eng.tex:518-520` (`eq:lim_RN`), the second Stirling term omits a factor of
  `(α N)^α` when approximating `Γ(α(N + 1) + 1)`, yielding `2 / π` at `α = 1, x = 1`. In truth,
  `paperRemainderBound 1 1 N = (N + 2) / π`, which equals `2 / π` at `N = 0` and diverges to
  `+∞` as `N → ∞`.
* At `pdf_x2inf_eng.tex:467, 536-539` (Corollary `\ref{corol:pdfCoverg}` Item 1), the statement
  omits the domain guard `x ≠ 0` when combining `x > 0` and `x < 0` into `|x| ^ (-(α n + 1))`:
  for `0 < α ≤ 1` and `|θ| < 1`, the `n = 1` term diverges to `+∞` as `x → 0` along `𝓝[≠] 0`,
  whereas `stdStableDensity α θ 0` is finite by `stdStableDensity_zero_eq`.
* At `pdf_x2inf_eng.tex:475` (Corollary `\ref{corol:pdfCoverg}` Item 3), "convergent at `N → ∞`"
  is a typo for "divergent at `N → ∞`" (as stated in the proof at line 552); moreover, at the
  extremal asymmetry `thetaStar θ x = 2 / α - 1` (including `α = 2, θ = 0`), every series term
  vanishes identically while `stdStableDensity α θ x > 0`.
-/

public section

noncomputable section

open Asymptotics Bornology Filter MeasureTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2303_03016

/-! ### Stirling root and remainder limits (`eq:RN_term`, `eq:lim_RN`) -/

private def remLeadTerm (α x : ℝ) (n : ℕ) : ℝ :=
  (Real.Gamma (α * n + 1) / (π * (n.factorial : ℝ))) * x ^ (-(α * n + 1))

private lemma remLeadTerm_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (n : ℕ) :
    0 < remLeadTerm α x n := by
  rw [remLeadTerm]
  have hΓ : 0 < Real.Gamma (α * n + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

private lemma paperRemainderBound_eq_remLeadTerm {α x : ℝ} (hx : 0 < x) (N : ℕ) :
    paperRemainderBound α x N =
      remLeadTerm α x N + ((N : ℝ) + 1) * remLeadTerm α x (N + 1) := by
  rw [paperRemainderBound_def, remLeadTerm, remLeadTerm]
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hfac : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hxpow : x ^ (-(α * ((N + 1 : ℕ) : ℝ) + 1)) = x ^ (-(α * N + 1)) * x ^ (-α) := by
    rw [← Real.rpow_add hx]; congr 1; push_cast; ring
  rw [hfac, hxpow]
  push_cast
  field_simp [pi_ne_zero, hN1]

private lemma log_Gamma_stirling_bounds {t : ℝ} (ht : 0 < t) :
    Real.log (2 * π) / 2 + (t - 1 / 2) * Real.log t - t < Real.log (Real.Gamma t) ∧
      Real.log (Real.Gamma t) <
        Real.log (2 * π) / 2 + (t - 1 / 2) * Real.log t - t + 1 / (12 * t) := by
  have h1 := Real.log_lt_log (by positivity : 0 < √(2 * π) * t ^ (t - 1 / 2) * Real.exp (-t))
    (Real.sqrt_two_pi_mul_rpow_lt_Gamma ht)
  have h2 := Real.log_lt_log (Real.Gamma_pos_of_pos ht)
    (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ht)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos ht _).ne',
    Real.log_sqrt (by positivity), Real.log_rpow ht _, Real.log_exp] at h1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos ht _).ne',
    Real.log_sqrt (by positivity), Real.log_rpow ht _, Real.log_exp, Real.log_exp] at h2
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_log_natCast_div_natCast :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

private lemma tendsto_log_Gamma_sub_mul_log_div {u : ℝ} (hu : 0 < u) (v : ℝ) :
    Tendsto (fun n : ℕ ↦ (Real.log (Real.Gamma (u * n + v)) - u * n * Real.log n) / n)
      atTop (𝓝 (u * Real.log u - u)) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 ((1 - v) / u))
  have hN₀_one : 1 ≤ N₀ := by
    have : (1 : ℝ) < N₀ := (le_max_left _ _).trans_lt hN₀
    exact_mod_cast this.le
  have hN₀_uv : ∀ n : ℕ, N₀ ≤ n → 1 ≤ u * n + v := fun n hn ↦ by
    linarith [(div_lt_iff₀ hu).mp ((le_max_right _ _).trans_lt (hN₀.trans_le (Nat.cast_le.mpr hn)))]
  let main : ℕ → ℝ := fun n ↦
    (Real.log (2 * π) / 2 - v) / n + (v - 1 / 2) * (Real.log n / n) +
      (u + (v - 1 / 2) / n) * Real.log (u + v / n) - u
  have hdivN : Tendsto (fun n : ℕ ↦ v / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have huv : Tendsto (fun n : ℕ ↦ u + v / (n : ℝ)) atTop (𝓝 u) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := u)).add hdivN
  have hcoef : Tendsto (fun n : ℕ ↦ u + (v - 1 / 2) / (n : ℝ)) atTop (𝓝 u) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := u)).add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hmain_lim : Tendsto main atTop (𝓝 (u * Real.log u - u)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (Real.log (2 * π) / 2 - v) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 : Tendsto (fun n : ℕ ↦ (v - 1 / 2) * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_log_natCast_div_natCast.const_mul (v - 1 / 2)
    simpa [main] using
      ((h1.add h2).add (hcoef.mul ((Real.continuousAt_log hu.ne').tendsto.comp huv))).sub_const u
  have herr_lim : Tendsto (fun n : ℕ ↦ main n + 1 / (12 * (u * n + v) * n))
      atTop (𝓝 (u * Real.log u - u)) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / (12 * (u * (n : ℝ) + v) * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hu).atTop_add
          tendsto_const_nhds).const_mul_atTop (by norm_num)).atTop_mul_atTop₀
          (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [add_zero] using hmain_lim.add h0
  have hbd : ∀ᶠ n : ℕ in atTop,
      main n ≤ (Real.log (Real.Gamma (u * n + v)) - u * n * Real.log n) / n ∧
        (Real.log (Real.Gamma (u * n + v)) - u * n * Real.log n) / n ≤
          main n + 1 / (12 * (u * n + v) * n) := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hn_pos : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hN₀_one.trans hn))
    have ht_pos : 0 < u * n + v := lt_of_lt_of_le zero_lt_one (hN₀_uv n hn)
    have huv_pos : 0 < u + v / n := by
      have heq : u + v / n = (u * n + v) / n := by field_simp [hn_pos.ne']
      rw [heq]; exact div_pos ht_pos hn_pos
    have hlog_eq : Real.log (u * n + v) = Real.log n + Real.log (u + v / n) := by
      have heq : u * n + v = (n : ℝ) * (u + v / n) := by field_simp [hn_pos.ne']
      rw [heq, Real.log_mul hn_pos.ne' huv_pos.ne']
    obtain ⟨hgt, hlt⟩ := log_Gamma_stirling_bounds ht_pos
    rw [hlog_eq] at hgt hlt
    have hid1 : ((Real.log (2 * π) / 2 - v) / n + (v - 1 / 2) * (Real.log n / n) +
        (u + (v - 1 / 2) / n) * Real.log (u + v / n) - u) * n =
        Real.log (2 * π) / 2 + (u * n + v - 1 / 2) * (Real.log n + Real.log (u + v / n)) -
          (u * n + v) - u * n * Real.log n := by field_simp [hn_pos.ne']; ring
    have hid2 : ((Real.log (2 * π) / 2 - v) / n + (v - 1 / 2) * (Real.log n / n) +
        (u + (v - 1 / 2) / n) * Real.log (u + v / n) - u + 1 / (12 * (u * n + v) * n)) * n =
        Real.log (2 * π) / 2 + (u * n + v - 1 / 2) * (Real.log n + Real.log (u + v / n)) -
          (u * n + v) + 1 / (12 * (u * n + v)) - u * n * Real.log n := by
      field_simp [hn_pos.ne', ht_pos.ne']; ring
    exact ⟨(lt_div_iff₀ hn_pos).mpr (by dsimp only [main]; linarith) |>.le,
      (div_lt_iff₀ hn_pos).mpr (by dsimp only [main]; linarith) |>.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain_lim herr_lim
    (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)

private lemma remLeadTerm_rpow_inv_eq_exp {α x : ℝ} (hα : 0 < α) (hx : 0 < x) {n : ℕ}
    (hn : 1 ≤ n) :
    remLeadTerm α x n ^ (n : ℝ)⁻¹ =
      Real.exp ((α - 1) * Real.log n +
        ((Real.log (Real.Gamma (α * n + 1)) - α * n * Real.log n) / n -
          (Real.log (Real.Gamma (1 * (n : ℝ) + 1)) - 1 * n * Real.log n) / n -
          α * Real.log x - Real.log (π * x) / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Real.rpow_def_of_pos (remLeadTerm_pos hα hx n)]
  congr 1
  rw [remLeadTerm, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hx _).ne',
    Real.log_div (Real.Gamma_pos_of_pos (by positivity)).ne' (by positivity),
    Real.log_mul pi_ne_zero hfac_ne, Real.log_rpow hx _, ← Real.Gamma_nat_eq_factorial n,
    Real.log_mul pi_ne_zero hx.ne', show ((n : ℝ) + 1) = 1 * (n : ℝ) + 1 by ring]
  field_simp [hn_pos.ne']; ring

private lemma tendsto_remLeadTerm_bracket {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Tendsto (fun n : ℕ ↦
      (Real.log (Real.Gamma (α * n + 1)) - α * n * Real.log n) / n -
        (Real.log (Real.Gamma (1 * (n : ℝ) + 1)) - 1 * n * Real.log n) / n -
        α * Real.log x - Real.log (π * x) / n)
      atTop (𝓝 (α * Real.log α + 1 - α - α * Real.log x)) := by
  have hC : Tendsto (fun n : ℕ ↦ Real.log (π * x) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := (((tendsto_log_Gamma_sub_mul_log_div hα 1).sub
    (tendsto_log_Gamma_sub_mul_log_div zero_lt_one 1)).sub_const (α * Real.log x)).sub hC
  have heq : α * Real.log α - α - (1 * Real.log 1 - 1) - α * Real.log x - 0 =
      α * Real.log α + 1 - α - α * Real.log x := by simp [Real.log_one]; ring
  rwa [heq] at hlim

private lemma tendsto_remLeadTerm_one_root {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ remLeadTerm 1 x n ^ (n : ℝ)⁻¹) atTop (𝓝 x⁻¹) := by
  have hbr := tendsto_remLeadTerm_bracket zero_lt_one x
  rw [show 1 * Real.log 1 + 1 - 1 - 1 * Real.log x = -Real.log x by simp [Real.log_one]] at hbr
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hbr
  rw [Real.exp_neg, Real.exp_log hx] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa [sub_self, zero_mul, zero_add] using (remLeadTerm_rpow_inv_eq_exp zero_lt_one hx hn).symm

/-- **Stirling root limit (`eq:RN_term`, `α < 1`)**: for `0 < α < 1` and `x > 0`, the `n`-th
root of the remainder leading term tends to `0` as `n → ∞`. -/
theorem tendsto_remainderRoot_of_lt_one {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦
      ((Real.Gamma (α * n + 1) / (π * (n.factorial : ℝ))) * x ^ (-(α * n + 1))) ^ (n : ℝ)⁻¹)
      atTop (𝓝 0) := by
  have hneg := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop_of_neg (sub_neg.mpr hα1)
  refine (Real.tendsto_exp_atBot.comp
    (hneg.atBot_add (tendsto_remLeadTerm_bracket hα0 x))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (remLeadTerm_rpow_inv_eq_exp hα0 hx hn).symm

/-- **Stirling root limit (`eq:RN_term`, `α = 1`)**: for `α = 1` and `x > 0`, the `n`-th root
of the remainder leading term tends to `x⁻¹` as `n → ∞`. -/
theorem tendsto_remainderRoot_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦
      ((Real.Gamma ((n : ℝ) + 1) / (π * (n.factorial : ℝ))) * x ^ (-((n : ℝ) + 1))) ^ (n : ℝ)⁻¹)
      atTop (𝓝 x⁻¹) := by
  refine (tendsto_remLeadTerm_one_root hx).congr fun n ↦ ?_
  simp only [remLeadTerm, one_mul]

/-- Variant of `tendsto_remainderRoot_one` written with explicit `1 * (n : ℝ) + 1`. -/
theorem tendsto_remainderRoot_one' {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦
      ((Real.Gamma (1 * (n : ℝ) + 1) / (π * (n.factorial : ℝ))) *
        x ^ (-(1 * (n : ℝ) + 1))) ^ (n : ℝ)⁻¹)
      atTop (𝓝 x⁻¹) :=
  tendsto_remLeadTerm_one_root hx

/-- **Stirling root limit (`eq:RN_term`, `1 < α`)**: for `1 < α` and `x > 0`, the `n`-th root
of the remainder leading term diverges to `atTop` as `n → ∞`. -/
theorem tendsto_remainderRoot_of_one_lt {α x : ℝ} (hα : 1 < α) (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦
      ((Real.Gamma (α * n + 1) / (π * (n.factorial : ℝ))) * x ^ (-(α * n + 1))) ^ (n : ℝ)⁻¹)
      atTop atTop := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hpos := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (sub_pos.mpr hα)
  refine (Real.tendsto_exp_atTop.comp
    (hpos.atTop_add (tendsto_remLeadTerm_bracket hα0 x))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (remLeadTerm_rpow_inv_eq_exp hα0 hx hn).symm

private lemma tendsto_natCast_succ_mul_pow_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ (n + 1)) atTop (𝓝 0) := by
  set c : ℝ := -Real.log r
  have hc : 0 < c := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hlin : Tendsto (fun n : ℕ ↦ c * ((n : ℝ) + 1)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop hc
  have hexp : Tendsto (fun n : ℕ ↦ c⁻¹ * ((c * ((n : ℝ) + 1)) ^ 1 *
      Real.exp (-(c * ((n : ℝ) + 1))))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin).const_mul c⁻¹
  refine hexp.congr fun n ↦ ?_
  have hrpow : r ^ (n + 1) = Real.exp (-(c * ((n : ℝ) + 1))) := by
    rw [← Real.rpow_natCast r (n + 1), Real.rpow_def_of_pos hr0]
    congr 1; dsimp [c]; push_cast; ring
  rw [hrpow, pow_one]; field_simp [hc.ne']

private lemma tendsto_remLeadTerm_zero_of_lt {α x L r : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hroot : Tendsto (fun n : ℕ ↦ remLeadTerm α x n ^ (n : ℝ)⁻¹) atTop (𝓝 L)) (hLr : L < r) :
    Tendsto (remLeadTerm α x) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * remLeadTerm α x (n + 1)) atTop (𝓝 0) := by
  have hev : ∀ᶠ n : ℕ in atTop, remLeadTerm α x n ≤ r ^ n := by
    filter_upwards [eventually_ge_atTop 1, hroot.eventually (Iio_mem_nhds hLr)] with n hn hlt
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hpow : (remLeadTerm α x n ^ (n : ℝ)⁻¹) ^ n ≤ r ^ n :=
      pow_le_pow_left₀ (Real.rpow_nonneg (remLeadTerm_pos hα hx n).le _) hlt.le n
    rwa [← Real.rpow_natCast (remLeadTerm α x n ^ (n : ℝ)⁻¹) n,
      ← Real.rpow_mul (remLeadTerm_pos hα hx n).le, inv_mul_cancel₀ hn_ne, Real.rpow_one] at hpow
  have h1 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
    (Eventually.of_forall fun n ↦ (remLeadTerm_pos hα hx n).le) hev
  have h2 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_natCast_succ_mul_pow_zero hr0 hr1)
    (Eventually.of_forall fun n ↦ mul_nonneg (by positivity) (remLeadTerm_pos hα hx (n + 1)).le)
    (((tendsto_add_atTop_nat 1).eventually hev).mono fun _ hn ↦
      mul_le_mul_of_nonneg_left hn (by positivity))
  exact ⟨h1, h2⟩

private lemma tendsto_remLeadTerm_atTop_of_gt {α x r : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hr : 1 < r) (hev : ∀ᶠ n : ℕ in atTop, r ≤ remLeadTerm α x n ^ (n : ℝ)⁻¹) :
    Tendsto (remLeadTerm α x) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt hr)
  filter_upwards [eventually_ge_atTop 1, hev] with n hn hle
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hpow : r ^ n ≤ (remLeadTerm α x n ^ (n : ℝ)⁻¹) ^ n :=
    pow_le_pow_left₀ (by linarith) hle n
  rwa [← Real.rpow_natCast (remLeadTerm α x n ^ (n : ℝ)⁻¹) n,
    ← Real.rpow_mul (remLeadTerm_pos hα hx n).le, inv_mul_cancel₀ hn_ne, Real.rpow_one] at hpow

/-- **Remainder limit (`eq:lim_RN`, `α < 1`)**: for `0 < α < 1` and `x > 0`,
`paperRemainderBound α x N → 0` as `N → ∞`. -/
theorem tendsto_paperRemainderBound_of_lt_one {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ paperRemainderBound α x N) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := tendsto_remLeadTerm_zero_of_lt hα0 hx (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (tendsto_remainderRoot_of_lt_one hα0 hα1 hx)
    (by norm_num : (0 : ℝ) < 1 / 2)
  simpa only [paperRemainderBound_eq_remLeadTerm hx, add_zero] using h1.add h2

/-- **Remainder limit (`eq:lim_RN`, `α = 1`, `1 < x`)**: for `α = 1` and `x > 1`,
`paperRemainderBound 1 x N → 0` as `N → ∞`. -/
theorem tendsto_paperRemainderBound_one_of_one_lt {x : ℝ} (hx : 1 < x) :
    Tendsto (fun N : ℕ ↦ paperRemainderBound 1 x N) atTop (𝓝 0) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx0
  have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  obtain ⟨h1, h2⟩ :=
    tendsto_remLeadTerm_zero_of_lt zero_lt_one hx0 (by linarith : 0 < (x⁻¹ + 1) / 2)
    (by linarith : (x⁻¹ + 1) / 2 < 1) (tendsto_remLeadTerm_one_root hx0) (by linarith)
  simpa only [paperRemainderBound_eq_remLeadTerm hx0, add_zero] using h1.add h2

/-- **Remainder limit (`eq:lim_RN`, `α = 1`, `0 < x < 1`)**: for `α = 1` and `0 < x < 1`,
`paperRemainderBound 1 x N → atTop` as `N → ∞`. -/
theorem tendsto_paperRemainderBound_one_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun N : ℕ ↦ paperRemainderBound 1 x N) atTop atTop := by
  have hinv_gt : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr hx1
  have hlead := tendsto_remLeadTerm_atTop_of_gt zero_lt_one hx0 (by linarith : 1 < (1 + x⁻¹) / 2)
    (((tendsto_remLeadTerm_one_root hx0).eventually (Ioi_mem_nhds (by linarith))).mono
      fun _ h ↦ h.le)
  refine tendsto_atTop_mono (fun N ↦ ?_) hlead
  rw [paperRemainderBound_eq_remLeadTerm hx0]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (remLeadTerm_pos zero_lt_one hx0 _).le)

/-- Exact formula at `α = 1, x = 1`: `paperRemainderBound 1 1 N = (N + 2) / π`. -/
theorem paperRemainderBound_one_one (N : ℕ) :
    paperRemainderBound 1 1 N = ((N : ℝ) + 2) / π := by
  rw [paperRemainderBound_def]
  have hfac : ((N.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hG1 : Real.Gamma (1 * (N : ℝ) + 1) = (N.factorial : ℝ) := by
    rw [one_mul, Real.Gamma_nat_eq_factorial]
  have hG2 : Real.Gamma (1 * ((N : ℝ) + 1) + 1) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
    rw [show 1 * ((N : ℝ) + 1) + 1 = ((N + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hG1, hG2, Real.one_rpow, Real.one_rpow, one_mul]
  field_simp [pi_ne_zero, hfac]; ring

/-- Value at `α = 1, x = 1, N = 0`: `paperRemainderBound 1 1 0 = 2 / π`. -/
theorem paperRemainderBound_one_one_zero : paperRemainderBound 1 1 0 = 2 / π := by
  simpa using paperRemainderBound_one_one 0

/-- At `α = 1, x = 1`, `paperRemainderBound 1 1 N` diverges to `atTop` as `N → ∞`. -/
theorem tendsto_paperRemainderBound_one_one :
    Tendsto (fun N : ℕ ↦ paperRemainderBound 1 1 N) atTop atTop := by
  simp_rw [paperRemainderBound_one_one]
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).atTop_div_const
    pi_pos

/-- Refutation of the `2 / π` limit claim at `α = 1, x = 1` in `eq:lim_RN`
(`pdf_x2inf_eng.tex:519`): because the second Gamma term grows as `(N + 1) / π`,
`paperRemainderBound 1 1 N` diverges to `atTop` rather than converging to `2 / π`. -/
theorem not_tendsto_paperRemainderBound_one_one_two_div_pi :
    ¬ Tendsto (fun N : ℕ ↦ paperRemainderBound 1 1 N) atTop (𝓝 (2 / π)) :=
  not_tendsto_nhds_of_tendsto_atTop tendsto_paperRemainderBound_one_one (2 / π)

/-- **Remainder limit (`eq:lim_RN`, `1 < α`)**: for `1 < α` and `x > 0`,
`paperRemainderBound α x N → atTop` as `N → ∞`. -/
theorem tendsto_paperRemainderBound_of_one_lt {α x : ℝ} (hα : 1 < α) (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ paperRemainderBound α x N) atTop atTop := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hlead := tendsto_remLeadTerm_atTop_of_gt hα0 hx (by norm_num : (1 : ℝ) < 2)
    ((tendsto_remainderRoot_of_one_lt hα hx).eventually (eventually_ge_atTop 2))
  refine tendsto_atTop_mono (fun N ↦ ?_) hlead
  rw [paperRemainderBound_eq_remLeadTerm hx]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (remLeadTerm_pos hα0 hx _).le)

/-! ### Corollary `\ref{corol:pdfCoverg}` (`pdf_x2inf_eng.tex:466-573`) -/

private lemma abs_inv_pi_mul_stableSeriesTerm_eq {α : ℝ} (hα : 0 < α) (φ : ℝ) {x : ℝ}
    (hx : 0 < x) (n : ℕ) :
    |π⁻¹ * stableSeriesTerm α φ x n| =
      remLeadTerm α x n * |Real.sin (π / 2 * α * n * (1 + φ))| := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hΓ_pos : 0 < Real.Gamma (α * n + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hx_pos : 0 < x ^ (-(α * n + 1)) := Real.rpow_pos_of_pos hx _
  rw [stableSeriesTerm_def, remLeadTerm]
  simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (inv_nonneg.mpr pi_pos.le),
    abs_of_pos hfac_pos, abs_of_pos hΓ_pos, abs_of_pos hx_pos]
  ring

private lemma abs_inv_pi_mul_stableSeriesTerm_le {α : ℝ} (hα : 0 < α) (φ : ℝ) {x : ℝ}
    (hx : 0 < x) (n : ℕ) :
    |π⁻¹ * stableSeriesTerm α φ x n| ≤ remLeadTerm α x n :=
  (abs_inv_pi_mul_stableSeriesTerm_eq hα φ hx n).trans_le
    (mul_le_of_le_one_right (remLeadTerm_pos hα hx n).le (Real.abs_sin_le_one _))

/-- **Corollary `\ref{corol:pdfCoverg}`, Item 1 (summability)**: for `0 < α < 1`, `θ : ℝ`,
and `x ≠ 0`, the series `π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| n` is summable. -/
theorem summable_stableSeriesTerm_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (θ x : ℝ) (hx : x ≠ 0) :
    Summable (fun n ↦ π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| n) := by
  have hxpos : 0 < |x| := abs_pos.mpr hx
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
    summable_geometric_two ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_remainderRoot_of_lt_one hα0 hα1 hxpos).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hlt
  rw [Real.norm_eq_abs]
  refine (abs_inv_pi_mul_stableSeriesTerm_le hα0 (thetaStar θ x) hxpos n).trans ?_
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hpow : (remLeadTerm α |x| n ^ (n : ℝ)⁻¹) ^ n ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_left₀ (Real.rpow_nonneg (remLeadTerm_pos hα0 hxpos n).le _) hlt.le n
  rwa [← Real.rpow_natCast (remLeadTerm α |x| n ^ (n : ℝ)⁻¹) n,
    ← Real.rpow_mul (remLeadTerm_pos hα0 hxpos n).le, inv_mul_cancel₀ hn_ne,
    Real.rpow_one] at hpow

/-- **Corollary `\ref{corol:pdfCoverg}`, Item 1 (partial-sum convergence)**: for `0 < α < 1`,
`|θ| < 1`, and `x ≠ 0`, `stableSeriesPartial α (thetaStar θ x) |x| N` converges to
`stdStableDensity α θ x` as `N → ∞`. -/
theorem tendsto_stableSeriesPartial_of_lt_one {α θ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : |θ| < 1) (hx : x ≠ 0) :
    Tendsto (fun N ↦ stableSeriesPartial α (thetaStar θ x) |x| N) atTop
      (𝓝 (stdStableDensity α θ x)) := by
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hθ_star : |thetaStar θ x| < 1 := by
    rcases lt_or_gt_of_ne hx with hxneg | hxpos'
    · simpa [thetaStar_of_neg hxneg] using hθ
    · simpa [thetaStar_of_pos hxpos'] using hθ
  have hθ_lt := abs_lt.mp hθ_star
  set c : ℝ := Real.cos (π / 2 * thetaStar θ x)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [pi_pos, hθ_lt.1], by nlinarith [pi_pos, hθ_lt.2]⟩
  have hadm : IsAdmissible α θ := by
    have h2 : 1 ≤ 2 / α - 1 := by
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hα0]; linarith
    exact (isAdmissible_iff α θ).mpr ⟨hα0, hα1.le.trans (by norm_num),
      le_min hθ.le (hθ.le.trans h2)⟩
  have hdens : stdStableDensity α θ x = stdStableDensity α (thetaStar θ x) |x| := by
    rcases lt_or_gt_of_ne hx with hxneg | hxpos'
    · rw [thetaStar_of_neg hxneg, abs_of_neg hxneg]
      simpa only [neg_neg] using stdStableDensity_neg_arg hadm (-x)
    · rw [thetaStar_of_pos hxpos', abs_of_pos hxpos']
  have hbound : ∀ N : ℕ,
      |stdStableDensity α θ x - stableSeriesPartial α (thetaStar θ x) |x| N| ≤
        remLeadTerm α (c * |x|) N := fun N ↦ by
    rw [hdens]
    refine (abs_sub_stableSeriesPartial_le_of_lt_one hα0 hα1 hθ_star hxpos N).trans_eq ?_
    rw [remLeadTerm, Real.mul_rpow hc.le hxpos.le, Real.rpow_neg hc.le, Real.rpow_neg hxpos.le]
    dsimp only [c]
    field_simp [pi_ne_zero, (Nat.cast_pos.mpr (Nat.factorial_pos N)).ne',
      (Real.rpow_pos_of_pos hc _).ne']
  have hlead := (tendsto_remLeadTerm_zero_of_lt hα0 (mul_pos hc hxpos)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (tendsto_remainderRoot_of_lt_one hα0 hα1 (mul_pos hc hxpos))
    (by norm_num : (0 : ℝ) < 1 / 2)).1
  refine tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlead
      (Eventually.of_forall fun _ ↦ dist_nonneg) (Eventually.of_forall fun N ↦ ?_))
  rw [dist_comm, Real.dist_eq]; exact hbound N

/-- **Corollary `\ref{corol:pdfCoverg}`, Item 1 (`HasSum`)**: for `0 < α < 1`, `|θ| < 1`, and
`x ≠ 0`, `π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| n` has sum `stdStableDensity α θ x`. -/
theorem hasSum_stableSeriesTerm_of_lt_one {α θ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : |θ| < 1) (hx : x ≠ 0) :
    HasSum (fun n ↦ π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| n) (stdStableDensity α θ x) := by
  have hsum := (summable_stableSeriesTerm_of_lt_one hα0 hα1 θ x hx).hasSum
  have ht1 : Tendsto (fun N ↦ stableSeriesPartial α (thetaStar θ x) |x| N) atTop
      (𝓝 (∑' n, π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| n)) := by
    simpa only [stableSeriesPartial_def, Finset.mul_sum] using hsum.tendsto_sum_nat
  rwa [tendsto_nhds_unique ht1 (tendsto_stableSeriesPartial_of_lt_one hα0 hα1 hθ hx)] at hsum

/-- **Singularity at `x = 0` (`n = 1` term, `0 < α ≤ 1`)**: for `0 < α ≤ 1` and `|θ| < 1`,
the `n = 1` summand `π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| 1` diverges to `+∞` as
`x → 0` along `𝓝[≠] 0`. -/
theorem tendsto_stableSeriesTerm_one_nhdsNE_zero {α θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hθ : |θ| < 1) :
    Tendsto (fun x : ℝ ↦ π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| 1) (𝓝[≠] 0) atTop := by
  set a : ℝ := π / 2 * α * (1 - |θ|)
  set b : ℝ := π / 2 * α * (1 + |θ|)
  have ha_pos : 0 < a := mul_pos (mul_pos (div_pos pi_pos two_pos) hα0) (sub_pos.mpr hθ)
  have hb_lt : b < π := by
    have h1 : α * (1 + |θ|) < 2 :=
      (mul_le_of_le_one_left (by linarith [abs_nonneg θ]) hα1).trans_lt (by linarith)
    dsimp only [b]
    rw [mul_assoc]
    calc π / 2 * (α * (1 + |θ|))
        < π / 2 * 2 := mul_lt_mul_of_pos_left h1 (div_pos pi_pos two_pos)
      _ = π := div_mul_cancel₀ π two_ne_zero
  have hab : a ≤ b :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg θ])
      (mul_pos (div_pos pi_pos two_pos) hα0).le
  set s₀ : ℝ := min (Real.sin a) (Real.sin b)
  have hs₀ : 0 < s₀ :=
    lt_min (Real.sin_pos_of_pos_of_lt_pi ha_pos (hab.trans_lt hb_lt))
      (Real.sin_pos_of_pos_of_lt_pi (ha_pos.trans_le hab) hb_lt)
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  set c : ℝ := π⁻¹ * Real.Gamma (α + 1) * s₀
  have hc : 0 < c := mul_pos (mul_pos (inv_pos.mpr pi_pos) hΓ) hs₀
  have hlim : Tendsto (fun x : ℝ ↦ c * |x| ^ (-(α + 1))) (𝓝[≠] 0) atTop :=
    (tendsto_id.const_mul_atTop hc).comp
      ((tendsto_rpow_neg_nhdsGT_zero (show -(α + 1) < 0 by linarith)).comp
        tendsto_abs_nhdsNE_zero)
  refine tendsto_atTop_mono' (𝓝[≠] 0) ?_ hlim
  filter_upwards [eventually_mem_nhdsWithin] with x (hx : x ≠ 0)
  have hθ_star : 1 - |θ| ≤ 1 + thetaStar θ x ∧ 1 + thetaStar θ x ≤ 1 + |θ| := by
    rcases lt_or_gt_of_ne hx with hxneg | hxpos
    · rw [thetaStar_of_neg hxneg]
      exact ⟨by linarith [le_abs_self θ], by linarith [neg_le_abs θ]⟩
    · rw [thetaStar_of_pos hxpos]
      exact ⟨by linarith [neg_le_abs θ], by linarith [le_abs_self θ]⟩
  set φ : ℝ := π / 2 * α * (1 + thetaStar θ x)
  have hpa_pos : 0 ≤ π / 2 * α := (mul_pos (div_pos pi_pos two_pos) hα0).le
  have haφ : a ≤ φ := mul_le_mul_of_nonneg_left hθ_star.1 hpa_pos
  have hφb : φ ≤ b := mul_le_mul_of_nonneg_left hθ_star.2 hpa_pos
  have hsin_le : s₀ ≤ Real.sin φ := by
    rcases le_total φ (π / 2) with hφ_le | hφ_ge
    · exact (min_le_left _ _).trans
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ha_pos, pi_pos]) hφ_le haφ)
    · refine (min_le_right _ _).trans ?_
      rw [← Real.sin_pi_sub b, ← Real.sin_pi_sub φ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hb_lt, pi_pos])
        (by linarith) (by linarith [hφb])
  have hterm : π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| 1 =
      π⁻¹ * Real.Gamma (α + 1) * Real.sin φ * |x| ^ (-(α + 1)) := by
    rw [stableSeriesTerm_def,
      show ((-1 : ℝ) ^ (1 + 1) / ((1 : ℕ).factorial : ℝ)) = 1 by norm_num]
    dsimp only [φ]
    simp only [Nat.cast_one, mul_one]
    ring
  rw [hterm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsin_le (mul_nonneg (inv_nonneg.mpr pi_pos.le) hΓ.le))
    (Real.rpow_nonneg (abs_nonneg x) _)

/-- **Singularity at `x = 0` (`N = 2` partial sum, `0 < α ≤ 1`)**: for `0 < α ≤ 1` and
`|θ| < 1`, the partial sum `stableSeriesPartial α (thetaStar θ x) |x| 2` diverges to `+∞`
as `x → 0` along `𝓝[≠] 0`. -/
theorem tendsto_stableSeriesPartial_two_nhdsNE_zero {α θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hθ : |θ| < 1) :
    Tendsto (fun x : ℝ ↦ stableSeriesPartial α (thetaStar θ x) |x| 2) (𝓝[≠] 0) atTop := by
  refine (tendsto_stableSeriesTerm_one_nhdsNE_zero hα0 hα1 hθ).congr fun x ↦ ?_
  rw [show (2 : ℕ) = 1 + 1 from rfl, stableSeriesPartial_succ, stableSeriesPartial_one, zero_add]

private lemma not_tendsto_sin_nat_mul_zero {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) :
    ¬ Tendsto (fun n : ℕ ↦ Real.sin (n * φ)) atTop (𝓝 0) := by
  intro hsin
  have hcos_mul : Tendsto (fun n : ℕ ↦ Real.cos (n * φ) * Real.sin φ) atTop (𝓝 0) := by
    have hsub := (hsin.comp (tendsto_add_atTop_nat 1)).sub (hsin.mul_const (Real.cos φ))
    simp only [zero_mul, sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [show ((n + 1 : ℕ) : ℝ) * φ = n * φ + φ by push_cast; ring, Real.sin_add]; ring
  have hcos : Tendsto (fun n : ℕ ↦ Real.cos (n * φ)) atTop (𝓝 0) := by
    simpa only [mul_div_cancel_right₀ _ (Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ).ne', zero_div]
      using hcos_mul.div_const (Real.sin φ)
  have hsq : Tendsto (fun n : ℕ ↦ Real.sin (n * φ) ^ 2 + Real.cos (n * φ) ^ 2) atTop (𝓝 0) := by
    simpa using (hsin.pow 2).add (hcos.pow 2)
  have hone : (1 : ℝ) = 0 := tendsto_nhds_unique (by simp [Real.sin_sq_add_cos_sq]) hsq
  norm_num at hone

private lemma not_tendsto_zero_stableSeriesTerm_one_of_le_one {θ x : ℝ} (hθ : |θ| < 1)
    (hx0 : 0 < |x|) (hx1 : |x| ≤ 1) :
    ¬ Tendsto (fun n ↦ π⁻¹ * stableSeriesTerm 1 (thetaStar θ x) |x| n) atTop (𝓝 0) := by
  intro ht
  have hterm : Tendsto (fun n ↦ |π⁻¹ * stableSeriesTerm 1 (thetaStar θ x) |x| n|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, norm_zero] using ht.norm
  have hθ_star : |thetaStar θ x| < 1 := by
    rcases lt_or_gt_of_ne (abs_pos.mp hx0) with hxneg | hxpos
    · simpa [thetaStar_of_neg hxneg] using hθ
    · simpa [thetaStar_of_pos hxpos] using hθ
  obtain ⟨hθ1, hθ2⟩ := abs_lt.mp hθ_star
  set φ : ℝ := π / 2 * (1 + thetaStar θ x)
  have hsin_le : ∀ n : ℕ, |Real.sin (n * φ)| ≤
      π * |π⁻¹ * stableSeriesTerm 1 (thetaStar θ x) |x| n| := fun n ↦ by
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [abs_inv_pi_mul_stableSeriesTerm_eq zero_lt_one (thetaStar θ x) hx0 n, remLeadTerm,
      one_mul, Real.Gamma_nat_eq_factorial,
      show π / 2 * 1 * (n : ℝ) * (1 + thetaStar θ x) = (n : ℝ) * φ by dsimp [φ]; ring]
    have hpow_ge : 1 ≤ |x| ^ (-((n : ℝ) + 1)) := by
      rw [Real.rpow_neg hx0.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hx0 _)).mpr
        (Real.rpow_le_one hx0.le hx1 (by positivity))
    calc |Real.sin ((n : ℝ) * φ)|
        = |Real.sin ((n : ℝ) * φ)| * 1 := (mul_one _).symm
      _ ≤ |Real.sin ((n : ℝ) * φ)| * |x| ^ (-((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hpow_ge (abs_nonneg _)
      _ = π * (((n.factorial : ℝ) / (π * (n.factorial : ℝ)) * |x| ^ (-((n : ℝ) + 1))) *
            |Real.sin ((n : ℝ) * φ)|) := by
          field_simp [pi_ne_zero, hfac_ne]
  exact not_tendsto_sin_nat_mul_zero (by dsimp [φ]; nlinarith [pi_pos])
    (by dsimp [φ]; nlinarith [pi_pos])
    (tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa [mul_zero] using hterm.const_mul π)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hsin_le)))

/-- **Corollary `\ref{corol:pdfCoverg}`, Item 2 (divergence for `0 < |x| ≤ 1`)**: for `α = 1`,
`|θ| < 1`, and `0 < |x| ≤ 1`, the large-`x` series diverges. -/
theorem not_summable_stableSeriesTerm_one_of_le_one {θ x : ℝ} (hθ : |θ| < 1) (hx0 : 0 < |x|)
    (hx1 : |x| ≤ 1) :
    ¬ Summable (fun n ↦ π⁻¹ * stableSeriesTerm 1 (thetaStar θ x) |x| n) :=
  fun hsum ↦ not_tendsto_zero_stableSeriesTerm_one_of_le_one hθ hx0 hx1 hsum.tendsto_atTop_zero

/-- Partial-sum divergence for `α = 1`, `|θ| < 1`, and `0 < |x| ≤ 1`: the partial sums do not
converge to any finite limit `L`. -/
theorem not_tendsto_stableSeriesPartial_one_of_le_one {θ x : ℝ} (hθ : |θ| < 1) (hx0 : 0 < |x|)
    (hx1 : |x| ≤ 1) (L : ℝ) :
    ¬ Tendsto (fun N ↦ stableSeriesPartial 1 (thetaStar θ x) |x| N) atTop (𝓝 L) := by
  intro ht
  refine not_tendsto_zero_stableSeriesTerm_one_of_le_one hθ hx0 hx1 ?_
  have hsub := (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  rw [sub_self] at hsub
  refine hsub.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [stableSeriesPartial_succ, add_sub_cancel_left]

/-- **Corollary `\ref{corol:pdfCoverg}`, Item 3 (refutation of literal convergence claim)**:
for `1 < α ≤ 2`, `|θ| ≤ 2 / α - 1`, `x ≠ 0`, and non-extremal `thetaStar θ x ≠ 2 / α - 1`, the
series `π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| n` diverges as `n → ∞`. -/
theorem not_summable_stableSeriesTerm_of_one_lt {α θ x : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hθ : |θ| ≤ 2 / α - 1) (hx : x ≠ 0) (hne : thetaStar θ x ≠ 2 / α - 1) :
    ¬ Summable (fun n ↦ π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| n) := by
  intro hsum
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hterm : Tendsto (fun n ↦ |π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| n|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, norm_zero] using hsum.tendsto_atTop_zero.norm
  have hθ_star : |thetaStar θ x| ≤ 2 / α - 1 := by
    rcases lt_or_gt_of_ne hx with hxneg | hxpos'
    · simpa [thetaStar_of_neg hxneg] using hθ
    · simpa [thetaStar_of_pos hxpos'] using hθ
  obtain ⟨hge, hle⟩ := abs_le.mp hθ_star
  set φ : ℝ := π / 2 * α * (1 + thetaStar θ x)
  have h1add_pos : 0 < 1 + thetaStar θ x := by
    rcases eq_or_lt_of_le hα2 with rfl | _
    · exfalso; apply hne; norm_num at hθ_star ⊢; exact hθ_star
    · have hmul : -(2 - α) ≤ α * thetaStar θ x := by
        have := mul_le_mul_of_nonneg_left hge hα0.le
        have hsimp : α * -(2 / α - 1) = -(2 - α) := by field_simp [hα0.ne']
        linarith
      exact pos_of_mul_pos_right (by linarith : 0 < α * (1 + thetaStar θ x)) hα0.le
  have hφ0 : 0 < φ := mul_pos (mul_pos (div_pos pi_pos two_pos) hα0) h1add_pos
  have hφπ : φ < π := by
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle hne) hα0
    have hsimp : α * (2 / α - 1) = 2 - α := by field_simp [hα0.ne']
    have hmul : α * (1 + thetaStar θ x) < 2 := by linarith
    dsimp [φ]; nlinarith [pi_pos]
  have hlead := tendsto_remLeadTerm_atTop_of_gt hα0 hxpos (by norm_num : (1 : ℝ) < 2)
    ((tendsto_remainderRoot_of_one_lt hα1 hxpos).eventually (eventually_ge_atTop 2))
  have hsin_le : ∀ᶠ n : ℕ in atTop,
      |Real.sin (n * φ)| ≤ |π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| n| := by
    filter_upwards [hlead.eventually (eventually_ge_atTop 1)] with n hn1
    rw [abs_inv_pi_mul_stableSeriesTerm_eq hα0 (thetaStar θ x) hxpos n,
      show π / 2 * α * (n : ℝ) * (1 + thetaStar θ x) = (n : ℝ) * φ by dsimp [φ]; ring]
    exact le_mul_of_one_le_left (abs_nonneg _) hn1
  exact not_tendsto_sin_nat_mul_zero hφ0 hφπ
    (tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hterm (Eventually.of_forall fun _ ↦ norm_nonneg _) hsin_le))

/-- Concrete counterexample refuting universal convergence in `1 < α ≤ 2` (`pdf_x2inf_eng.tex:475`):
at `α = 3 / 2, θ = 0, x = 1`, the series diverges. -/
theorem not_forall_one_lt_summable :
    ¬ (∀ α θ : ℝ, 1 < α → α ≤ 2 → |θ| ≤ 2 / α - 1 → ∀ x : ℝ, x ≠ 0 →
      Summable (fun n ↦ π⁻¹ * stableSeriesTerm α (thetaStar θ x) |x| n)) := by
  intro hall
  exact not_summable_stableSeriesTerm_of_one_lt (α := 3 / 2) (θ := 0) (x := 1)
    (by norm_num) (by norm_num) (by norm_num) one_ne_zero (by norm_num [thetaStar_def])
    (hall (3 / 2) 0 (by norm_num) (by norm_num) (by norm_num) 1 one_ne_zero)

/-- Extremal-zero exactness (`1 < α ≤ 2`, `thetaStar θ x = 2 / α - 1`): every series term and
partial sum vanishes identically. -/
theorem stableSeriesPartial_extremal_eq_zero {α θ x : ℝ} (hα1 : 1 < α)
    (hext : thetaStar θ x = 2 / α - 1) (N : ℕ) :
    stableSeriesPartial α (thetaStar θ x) |x| N = 0 := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα1).ne'
  rw [stableSeriesPartial_def, Finset.sum_eq_zero, mul_zero]
  intro n _
  rw [stableSeriesTerm_def, hext,
    show π / 2 * α * (n : ℝ) * (1 + (2 / α - 1)) = (n : ℝ) * π by field_simp [hα0]; ring,
    Real.sin_nat_mul_pi, mul_zero, zero_mul]

/-- Extremal-zero discrepancy (`1 < α ≤ 2`, `thetaStar θ x = 2 / α - 1`): the partial sums
remain `0` while `stdStableDensity α θ x > 0`. -/
theorem not_tendsto_stableSeriesPartial_extremal {α θ x : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hθ : |θ| ≤ 2 / α - 1) (hext : thetaStar θ x = 2 / α - 1) :
    ¬ Tendsto (fun N ↦ stableSeriesPartial α (thetaStar θ x) |x| N) atTop
      (𝓝 (stdStableDensity α θ x)) := by
  intro ht
  have ht0 : Tendsto (fun N ↦ stableSeriesPartial α (thetaStar θ x) |x| N) atTop (𝓝 0) := by
    simp only [stableSeriesPartial_extremal_eq_zero hα1 hext, tendsto_const_nhds]
  have heq : stdStableDensity α θ x = 0 := tendsto_nhds_unique ht ht0
  linarith [stdStableDensity_pos_of_one_lt hα1 hα2 hθ x]

/-- Gaussian specialization (`α = 2, θ = 0`): every partial sum of the large-`x` series
vanishes identically (`thetaStar 0 x = 0 = 2 / 2 - 1`), while `stdStableDensity 2 0 x > 0`. -/
theorem stableSeriesPartial_gaussian_eq_zero (x : ℝ) (N : ℕ) :
    stableSeriesPartial 2 (thetaStar 0 x) |x| N = 0 :=
  stableSeriesPartial_extremal_eq_zero one_lt_two (by norm_num [thetaStar_def]) N

/-- Gaussian discrepancy (`α = 2, θ = 0`): `stableSeriesPartial 2 (thetaStar 0 x) |x| N`
remains `0` while `stdStableDensity 2 0 x > 0`. -/
theorem not_tendsto_stableSeriesPartial_gaussian (x : ℝ) :
    ¬ Tendsto (fun N ↦ stableSeriesPartial 2 (thetaStar 0 x) |x| N) atTop
      (𝓝 (stdStableDensity 2 0 x)) :=
  not_tendsto_stableSeriesPartial_extremal one_lt_two le_rfl (by norm_num)
    (by norm_num [thetaStar_def])

/-- **Corollary `\ref{corol:pdfCoverg}`, Item 3 (asymptotic series in `cobounded ℝ`)**:
for any admissible `(α, θ)` with `|θ| < 1` (in particular, all `1 < α ≤ 2` with
`|θ| ≤ 2 / α - 1`) and any `N : ℕ`,
`stdStableDensity α θ x - stableSeriesPartial α (thetaStar θ x) |x| (N + 1) = o(|x| ^ (-(α N + 1)))`
as `|x| → ∞`. -/
theorem isLittleO_sub_stableSeriesPartial_cobounded {α θ : ℝ} (h : IsAdmissible α θ)
    (hθ : |θ| < 1) (N : ℕ) :
    (fun x : ℝ ↦ stdStableDensity α θ x -
      stableSeriesPartial α (thetaStar θ x) |x| (N + 1)) =o[cobounded ℝ]
      (fun x : ℝ ↦ |x| ^ (-(α * N + 1))) := by
  have hcb : ∀ᶠ x : ℝ in cobounded ℝ, 1 < |x| := by
    refine (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ)).eventually_iff.mpr
      ⟨1, trivial, fun x hx ↦ ?_⟩
    rwa [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
  refine (isBigO_sub_stableSeriesPartial_cobounded h hθ (N + 1)).trans_isLittleO ?_
  rw [Asymptotics.isLittleO_iff_tendsto' ?_]
  · have hlim : Tendsto (fun x : ℝ ↦ |x| ^ (-α)) (cobounded ℝ) (𝓝 0) :=
      (tendsto_rpow_neg_atTop h.alpha_pos).comp tendsto_norm_cobounded_atTop
    refine hlim.congr' ?_
    filter_upwards [hcb] with x hx
    have hxpos : 0 < |x| := zero_lt_one.trans hx
    rw [← Real.rpow_sub hxpos]
    congr 1; push_cast; ring
  · filter_upwards [hcb] with x hx hzero
    exact absurd hzero (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).ne'

/-- Asymptotic expansion in `cobounded ℝ` specialized to the superlinear regime `1 < α ≤ 2`,
`|θ| ≤ 2 / α - 1`. -/
theorem isLittleO_sub_stableSeriesPartial_cobounded_of_one_lt {α θ : ℝ} (hα1 : 1 < α)
    (hα2 : α ≤ 2) (hθ : |θ| ≤ 2 / α - 1) (N : ℕ) :
    (fun x : ℝ ↦ stdStableDensity α θ x -
      stableSeriesPartial α (thetaStar θ x) |x| (N + 1)) =o[cobounded ℝ]
      (fun x : ℝ ↦ |x| ^ (-(α * N + 1))) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have h2_lt : 2 / α - 1 < 1 := by
    rw [sub_lt_iff_lt_add, one_add_one_eq_two, div_lt_iff₀ hα0]; linarith
  have hadm : IsAdmissible α θ :=
    (isAdmissible_iff α θ).mpr ⟨hα0, hα2, le_min (hθ.trans h2_lt.le) hθ⟩
  exact isLittleO_sub_stableSeriesPartial_cobounded hadm (hθ.trans_lt h2_lt) N

/-! ### Threshold coordinates (`eq:x_eps_eq`, `eq:x_eps_pdf_lim`, explicit `x_{ε,1}^N`) -/

/-- `paperRemainderBound α · N` is strictly decreasing on `Ioi 0` for `α > 0`. -/
theorem strictAntiOn_paperRemainderBound {α : ℝ} (hα : 0 < α) (N : ℕ) :
    StrictAntiOn (fun x ↦ paperRemainderBound α x N) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  dsimp only
  rw [paperRemainderBound_def, paperRemainderBound_def]
  have hΓ1 : 0 < Real.Gamma (α * N + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ2 : 0 < Real.Gamma (α * (N + 1) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hfac : (0 : ℝ) < π * (N.factorial : ℝ) :=
    mul_pos pi_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))
  have hexp1 : -(α * (N : ℝ) + 1) < 0 := neg_neg_of_pos (by positivity)
  have hpow1 := Real.rpow_lt_rpow_of_neg hx hxy hexp1
  have hpow2 := Real.rpow_lt_rpow_of_neg hx hxy (neg_neg_of_pos hα)
  exact mul_lt_mul'' (div_lt_div_of_pos_right hpow1 hfac) (by gcongr)
    (by positivity) (by positivity)

/-- `paperRemainderBound α · N` is continuous on `Ioi 0`. -/
theorem continuousOn_paperRemainderBound (α : ℝ) (N : ℕ) :
    ContinuousOn (fun x ↦ paperRemainderBound α x N) (Ioi 0) := by
  simp_rw [paperRemainderBound_def]
  refine (ContinuousOn.div_const (continuousOn_id.rpow_const fun x (hx : 0 < x) ↦
    Or.inl hx.ne') _).mul ?_
  exact continuousOn_const.add ((continuousOn_id.rpow_const fun x (hx : 0 < x) ↦
    Or.inl hx.ne').mul continuousOn_const)

/-- `paperRemainderBound α x N → atTop` as `x → 0⁺` for `α > 0`. -/
theorem tendsto_paperRemainderBound_nhdsGT_zero {α : ℝ} (hα : 0 < α) (N : ℕ) :
    Tendsto (fun x ↦ paperRemainderBound α x N) (𝓝[>] 0) atTop := by
  have hΓ1 : 0 < Real.Gamma (α * N + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ2 : 0 < Real.Gamma (α * (N + 1) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hfac : (0 : ℝ) < π * (N.factorial : ℝ) :=
    mul_pos pi_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))
  have hc : 0 < Real.Gamma (α * N + 1) / (π * (N.factorial : ℝ)) := div_pos hΓ1 hfac
  have hexp : -(α * (N : ℝ) + 1) < 0 := neg_neg_of_pos (by positivity)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    ((tendsto_id.const_mul_atTop hc).comp (tendsto_rpow_neg_nhdsGT_zero hexp))
  filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
  rw [paperRemainderBound_def]
  have hge : Real.Gamma (α * N + 1) ≤
      Real.Gamma (α * N + 1) + x ^ (-α) * Real.Gamma (α * (N + 1) + 1) :=
    le_add_of_nonneg_right (mul_nonneg (Real.rpow_pos_of_pos hx _).le hΓ2.le)
  calc (Real.Gamma (α * N + 1) / (π * (N.factorial : ℝ))) * x ^ (-(α * N + 1))
      = (x ^ (-(α * N + 1)) / (π * (N.factorial : ℝ))) * Real.Gamma (α * N + 1) := by ring
    _ ≤ (x ^ (-(α * N + 1)) / (π * (N.factorial : ℝ))) *
          (Real.Gamma (α * N + 1) + x ^ (-α) * Real.Gamma (α * (N + 1) + 1)) :=
        mul_le_mul_of_nonneg_left hge (by positivity)

/-- `paperRemainderBound α x N → 0` as `x → ∞` for `α > 0`. -/
theorem tendsto_paperRemainderBound_atTop {α : ℝ} (hα : 0 < α) (N : ℕ) :
    Tendsto (fun x ↦ paperRemainderBound α x N) atTop (𝓝 0) := by
  simp_rw [paperRemainderBound_def]
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(α * N + 1)) / (π * (N.factorial : ℝ))) atTop (𝓝 0) := by
    simpa [zero_div] using (tendsto_rpow_neg_atTop (show 0 < α * N + 1 by positivity)).div_const
      (π * (N.factorial : ℝ))
  have h2 : Tendsto (fun x : ℝ ↦ Real.Gamma (α * N + 1) +
      x ^ (-α) * Real.Gamma (α * (N + 1) + 1)) atTop (𝓝 (Real.Gamma (α * N + 1))) := by
    simpa [zero_mul, add_zero] using tendsto_const_nhds.add
      ((tendsto_rpow_neg_atTop hα).mul_const (Real.Gamma (α * (N + 1) + 1)))
  simpa [zero_mul] using h1.mul h2

/-- Existence and uniqueness of the positive solution `x_ε^N > 0` to `eq:x_eps_eq`
(`paperRemainderBound α x N = ε`) for every `α > 0`, `ε > 0`, and `N : ℕ`. -/
theorem existsUnique_paperRemainderBound_eq {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (N : ℕ) :
    ∃! x : ℝ, 0 < x ∧ paperRemainderBound α x N = ε := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨a, ha, ha0⟩ :=
      (((tendsto_paperRemainderBound_nhdsGT_zero hα N).eventually
        (eventually_gt_atTop ε)).and self_mem_nhdsWithin).exists
    obtain ⟨b, hb⟩ :=
      ((eventually_gt_atTop a).and
        ((tendsto_paperRemainderBound_atTop hα N).eventually (Iio_mem_nhds hε))).exists
    have hcont : ContinuousOn (fun x ↦ paperRemainderBound α x N) (Icc a b) :=
      (continuousOn_paperRemainderBound α N).mono fun x hx ↦ lt_of_lt_of_le (ha0 : 0 < a) hx.1
    obtain ⟨x, hxmem, hxeq⟩ := intermediate_value_Icc' hb.1.le hcont ⟨hb.2.le, ha.le⟩
    exact ⟨x, lt_of_lt_of_le ha0 hxmem.1, hxeq⟩
  · intro x y ⟨hx, hxeq⟩ ⟨hy, hyeq⟩
    exact (strictAntiOn_paperRemainderBound hα N).injOn hx hy (hxeq.trans hyeq.symm)

/-- The threshold coordinate `x_ε^N` (`eq:x_eps_eq`), defined as the unique positive solution
to `paperRemainderBound α x N = ε` when `0 < α` and `0 < ε` (and `0` otherwise). -/
def thresholdCoord (α ε : ℝ) (N : ℕ) : ℝ :=
  if h : 0 < α ∧ 0 < ε then
    Classical.choose (existsUnique_paperRemainderBound_eq h.1 h.2 N).exists
  else 0

/-- Unapplied definitional equality for `thresholdCoord`. -/
theorem thresholdCoord_def :
    thresholdCoord = fun α ε N ↦
      if h : 0 < α ∧ 0 < ε then
        Classical.choose (existsUnique_paperRemainderBound_eq h.1 h.2 N).exists
      else 0 := by
  funext α ε N; rw [thresholdCoord]

/-- Positivity of `thresholdCoord α ε N` for `0 < α` and `0 < ε`. -/
theorem thresholdCoord_pos {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (N : ℕ) :
    0 < thresholdCoord α ε N := by
  dsimp only [thresholdCoord]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_paperRemainderBound_eq h.1 h.2 N).exists).1
  · exact absurd ⟨hα, hε⟩ h

/-- Defining equation `eq:x_eps_eq`: `paperRemainderBound α (thresholdCoord α ε N) N = ε`. -/
theorem paperRemainderBound_thresholdCoord_eq {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (N : ℕ) :
    paperRemainderBound α (thresholdCoord α ε N) N = ε := by
  dsimp only [thresholdCoord]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_paperRemainderBound_eq h.1 h.2 N).exists).2
  · exact absurd ⟨hα, hε⟩ h

/-- Uniqueness equivalence for `thresholdCoord`: for `x > 0`,
`thresholdCoord α ε N = x ↔ paperRemainderBound α x N = ε`. -/
theorem thresholdCoord_eq_iff {α ε x : ℝ} (hα : 0 < α) (hε : 0 < ε) (hx : 0 < x) (N : ℕ) :
    thresholdCoord α ε N = x ↔ paperRemainderBound α x N = ε := by
  constructor
  · rintro rfl; exact paperRemainderBound_thresholdCoord_eq hα hε N
  · intro h
    exact (existsUnique_paperRemainderBound_eq hα hε N).unique
      ⟨thresholdCoord_pos hα hε N, paperRemainderBound_thresholdCoord_eq hα hε N⟩ ⟨hx, h⟩

/-- Monotonicity bound: if `thresholdCoord α ε N ≤ x`, then `paperRemainderBound α x N ≤ ε`. -/
theorem paperRemainderBound_le_of_thresholdCoord_le {α ε x : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (N : ℕ) (hx : thresholdCoord α ε N ≤ x) :
    paperRemainderBound α x N ≤ ε := by
  have htpos := thresholdCoord_pos hα hε N
  rw [← paperRemainderBound_thresholdCoord_eq hα hε N]
  exact (strictAntiOn_paperRemainderBound hα N).antitoneOn htpos (lt_of_lt_of_le htpos hx) hx

/-- Eventual accuracy guarantee in `cobounded ℝ` (`eq:g_NInf_calc`): for large `|x|`,
`thresholdCoord α ε N ≤ |x|` ensures `|stdStableDensity α θ x - stableSeriesPartial ...| ≤ ε`. -/
theorem eventually_abs_sub_le_eps_of_thresholdCoord_le {α θ ε : ℝ} (h : IsAdmissible α θ)
    (hθ : |θ| < 1) (hε : 0 < ε) (N : ℕ) :
    ∀ᶠ x : ℝ in cobounded ℝ,
      thresholdCoord α ε N ≤ |x| →
        |stdStableDensity α θ x - stableSeriesPartial α (thetaStar θ x) |x| N| ≤ ε := by
  filter_upwards [eventually_abs_sub_stableSeriesPartial_le_paperRemainderBound h hθ N]
    with x hbd hx
  exact hbd.trans (paperRemainderBound_le_of_thresholdCoord_le h.alpha_pos hε N hx)

/-- Refutation of universal `thresholdCoord` accuracy for all `ε > 0` without a large-`x` /
small-`ε` guard: at `α = 1, θ = 99 / 100, N = 1, x = 101 / 100`, choosing
`ε = paperRemainderBound 1 (101 / 100) 1` makes `thresholdCoord 1 ε 1 = |x|`, yet the actual
error strictly exceeds `ε`. -/
theorem not_forall_thresholdCoord_abs_sub_le :
    ¬ (∀ α θ : ℝ, IsAdmissible α θ → |θ| < 1 → ∀ (ε : ℝ), 0 < ε → ∀ (N : ℕ) (x : ℝ),
      thresholdCoord α ε N ≤ |x| →
        |stdStableDensity α θ x - stableSeriesPartial α (thetaStar θ x) |x| N| ≤ ε) := by
  intro hall
  have hadm : IsAdmissible 1 (99 / 100) := (isAdmissible_iff 1 (99 / 100)).mpr (by norm_num)
  set x₀ : ℝ := 101 / 100
  set ε₀ : ℝ := paperRemainderBound 1 x₀ 1
  have hε₀ : 0 < ε₀ := paperRemainderBound_pos zero_lt_one (by norm_num) 1
  have htc : thresholdCoord 1 ε₀ 1 = x₀ :=
    (thresholdCoord_eq_iff zero_lt_one hε₀ (by norm_num) 1).mpr rfl
  have hxabs : |(x₀ : ℝ)| = x₀ := abs_of_pos (by norm_num)
  have hle := hall 1 (99 / 100) hadm (by norm_num) ε₀ hε₀ 1 x₀ (by rw [htc, hxabs])
  rw [thetaStar_of_pos (by norm_num), hxabs] at hle
  linarith [paperRemainderBound_lt_abs_sub_at_one_witness]

/-- Approximate threshold coordinate `((2 / (π ε)) (Γ(α N + 1) / Γ(N))) ^ (1 / (α N + 1))` from
`eq:x_eps_pdf_lim` (`pdf_x2inf_eng.tex:743`). -/
def approxThresholdCoord (α ε : ℝ) (N : ℕ) : ℝ :=
  ((2 / (π * ε)) * (Real.Gamma (α * N + 1) / Real.Gamma N)) ^ (1 / (α * N + 1))

/-- Unapplied definitional equality for `approxThresholdCoord`. -/
theorem approxThresholdCoord_def :
    approxThresholdCoord = fun (α ε : ℝ) (N : ℕ) ↦
      ((2 / (π * ε)) * (Real.Gamma (α * N + 1) / Real.Gamma N)) ^ (1 / (α * N + 1)) := by
  funext α ε N; rw [approxThresholdCoord]

/-- Applied unfolding of `approxThresholdCoord`. -/
@[simp]
theorem approxThresholdCoord_apply (α ε : ℝ) (N : ℕ) :
    approxThresholdCoord α ε N =
      ((2 / (π * ε)) * (Real.Gamma (α * N + 1) / Real.Gamma N)) ^ (1 / (α * N + 1)) := by
  rw [approxThresholdCoord]

/-- Positivity of `approxThresholdCoord α ε N` for `α > 0`, `ε > 0`, and `1 ≤ N`. -/
theorem approxThresholdCoord_pos {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) :
    0 < approxThresholdCoord α ε N := by
  rw [approxThresholdCoord_apply]
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hΓ1 : 0 < Real.Gamma (α * N + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ2 : 0 < Real.Gamma N := Real.Gamma_pos_of_pos hN0
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma approxThresholdCoord_eq_exp {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {N : ℕ}
    (hN : 1 ≤ N) :
    approxThresholdCoord α ε N =
      Real.exp (((N : ℝ) / (α * N + 1)) * ((α - 1) * Real.log N +
        ((Real.log (Real.Gamma (α * N + 1)) - α * N * Real.log N) / N -
          (Real.log (Real.Gamma (1 * (N : ℝ) + 0)) - 1 * N * Real.log N) / N +
          Real.log (2 / (π * ε)) / N))) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hΓ1 : 0 < Real.Gamma (α * N + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ2 : 0 < Real.Gamma N := Real.Gamma_pos_of_pos hN0
  have hbase : 0 < (2 / (π * ε)) * (Real.Gamma (α * N + 1) / Real.Gamma N) := by positivity
  rw [approxThresholdCoord_apply, Real.rpow_def_of_pos hbase]
  congr 1
  rw [Real.log_mul (by positivity) (div_pos hΓ1 hΓ2).ne', Real.log_div hΓ1.ne' hΓ2.ne',
    show 1 * (N : ℝ) + 0 = N by ring]
  field_simp [hN0.ne', (by positivity : α * (N : ℝ) + 1 ≠ 0)]; ring

private lemma tendsto_approxThresholdCoord_inner {α : ℝ} (hα : 0 < α) (ε : ℝ) :
    Tendsto (fun N : ℕ ↦
      (Real.log (Real.Gamma (α * N + 1)) - α * N * Real.log N) / N -
        (Real.log (Real.Gamma (1 * (N : ℝ) + 0)) - 1 * N * Real.log N) / N +
        Real.log (2 / (π * ε)) / N)
      atTop (𝓝 (α * Real.log α + 1 - α)) := by
  have hC : Tendsto (fun N : ℕ ↦ Real.log (2 / (π * ε)) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := ((tendsto_log_Gamma_sub_mul_log_div hα 1).sub
    (tendsto_log_Gamma_sub_mul_log_div zero_lt_one 0)).add hC
  have heq : α * Real.log α - α - (1 * Real.log 1 - 1) + 0 = α * Real.log α + 1 - α := by
    simp [Real.log_one]; ring
  rwa [heq] at hlim

private lemma tendsto_natCast_div_mul_add_one {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / (α * N + 1)) atTop (𝓝 α⁻¹) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (α + 1 / (N : ℝ))) atTop (𝓝 (1 / α)) := by
    refine tendsto_const_nhds.div ?_ hα.ne'
    simpa only [add_zero] using (tendsto_const_nhds (x := α)).add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [one_div] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  field_simp [hN0]

/-- **Threshold limit (`eq:x_eps_pdf_lim`, `α < 1`)**: for `0 < α < 1` and `ε > 0`,
`approxThresholdCoord α ε N → 0` as `N → ∞`. -/
theorem tendsto_approxThresholdCoord_of_lt_one {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ approxThresholdCoord α ε N) atTop (𝓝 0) := by
  have hneg := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop_of_neg (sub_neg.mpr hα1)
  have hcomm := (hneg.atBot_add (tendsto_approxThresholdCoord_inner hα0 ε)).atBot_mul_pos
    (inv_pos.mpr hα0) (tendsto_natCast_div_mul_add_one hα0)
  refine (Real.tendsto_exp_atBot.comp (hcomm.congr fun N ↦ mul_comm _ _)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (approxThresholdCoord_eq_exp hα0 hε hN).symm

/-- **Threshold limit (`eq:x_eps_pdf_lim`, `α = 1`)**: for `α = 1` and `ε > 0`,
`approxThresholdCoord 1 ε N → 1` as `N → ∞`. -/
theorem tendsto_approxThresholdCoord_one {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ approxThresholdCoord 1 ε N) atTop (𝓝 1) := by
  have hinner := tendsto_approxThresholdCoord_inner zero_lt_one ε
  simp only [one_mul, Real.log_one, mul_zero, zero_add, sub_self] at hinner
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_natCast_div_mul_add_one zero_lt_one).mul hinner)
  simp only [mul_zero, Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  dsimp only [Function.comp_def]
  simpa only [sub_self, zero_mul, zero_add, one_mul] using
    (approxThresholdCoord_eq_exp zero_lt_one hε hN).symm

/-- **Threshold limit (`eq:x_eps_pdf_lim`, `1 < α`)**: for `1 < α` and `ε > 0`,
`approxThresholdCoord α ε N → atTop` as `N → ∞`. -/
theorem tendsto_approxThresholdCoord_of_one_lt {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ approxThresholdCoord α ε N) atTop atTop := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hpos := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (sub_pos.mpr hα)
  have hprod := (tendsto_natCast_div_mul_add_one hα0).pos_mul_atTop (inv_pos.mpr hα0)
    (hpos.atTop_add (tendsto_approxThresholdCoord_inner hα0 ε))
  refine (Real.tendsto_exp_atTop.comp hprod).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (approxThresholdCoord_eq_exp hα0 hε hN).symm

/-- **Exact threshold limit (`α < 1`)**: for `0 < α < 1` and `ε > 0`, the exact threshold
coordinate `thresholdCoord α ε N` converges to `0` as `N → ∞`. -/
theorem tendsto_thresholdCoord_of_lt_one {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ thresholdCoord α ε N) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_paperRemainderBound_of_lt_one hα0 hα1 hδ).eventually (Iio_mem_nhds hε))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (thresholdCoord_pos hα0 hε N)]
  by_contra! hle
  have hlt := (strictAntiOn_paperRemainderBound hα0 N).antitoneOn hδ
    (thresholdCoord_pos hα0 hε N) hle
  rw [paperRemainderBound_thresholdCoord_eq hα0 hε N] at hlt
  linarith [hN₀ N hN]

/-- **Exact threshold limit (`α = 1`)**: for `α = 1` and `ε > 0`, the exact threshold
coordinate `thresholdCoord 1 ε N` converges to `1` as `N → ∞`. -/
theorem tendsto_thresholdCoord_one {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ thresholdCoord 1 ε N) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases le_or_gt a 0 with ha0 | ha0
    · exact Eventually.of_forall fun N ↦ lt_of_le_of_lt ha0 (thresholdCoord_pos zero_lt_one hε N)
    · filter_upwards [(tendsto_paperRemainderBound_one_of_lt_one ha0 ha).eventually
        (eventually_gt_atTop ε)] with N hgt
      by_contra! hle
      linarith [paperRemainderBound_le_of_thresholdCoord_le zero_lt_one hε N hle]
  · filter_upwards [(tendsto_paperRemainderBound_one_of_one_lt hb).eventually
      (Iio_mem_nhds hε)] with N hlt
    by_contra! hle
    have hbd := (strictAntiOn_paperRemainderBound zero_lt_one N).antitoneOn
      (zero_lt_one.trans hb) (thresholdCoord_pos zero_lt_one hε N) hle
    rw [paperRemainderBound_thresholdCoord_eq zero_lt_one hε N] at hbd
    linarith

/-- **Exact threshold limit (`1 < α`)**: for `1 < α` and `ε > 0`, the exact threshold
coordinate `thresholdCoord α ε N` diverges to `atTop` as `N → ∞`. -/
theorem tendsto_thresholdCoord_of_one_lt {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ thresholdCoord α ε N) atTop atTop := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  refine tendsto_atTop_atTop.mpr fun M ↦ ?_
  set y : ℝ := max M 1
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_paperRemainderBound_of_one_lt hα hy0).eventually (eventually_gt_atTop ε))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hy_lt : y < thresholdCoord α ε N := by
    by_contra! hle
    linarith [paperRemainderBound_le_of_thresholdCoord_le hα0 hε N hle, hN₀ N hN]
  exact (le_max_left M 1).trans hy_lt.le

/-- Explicit upper-bound threshold coordinate `x_{ε,1}^N` from `pdf_x2inf_eng.tex:817`:
`((Γ(α N + 1) + Γ(α(N + 1) + 1)) / (π ε Γ(N + 1))) ^ (1 / (α N + 1))`. -/
def explicitThresholdCoord (α ε : ℝ) (N : ℕ) : ℝ :=
  ((Real.Gamma (α * N + 1) + Real.Gamma (α * (N + 1) + 1)) /
    (π * ε * Real.Gamma ((N : ℝ) + 1))) ^ (1 / (α * N + 1))

/-- Unapplied definitional equality for `explicitThresholdCoord`. -/
theorem explicitThresholdCoord_def :
    explicitThresholdCoord = fun (α ε : ℝ) (N : ℕ) ↦
      ((Real.Gamma (α * N + 1) + Real.Gamma (α * (N + 1) + 1)) /
        (π * ε * Real.Gamma ((N : ℝ) + 1))) ^ (1 / (α * N + 1)) := by
  funext α ε N; rw [explicitThresholdCoord]

/-- Applied unfolding of `explicitThresholdCoord`. -/
@[simp]
theorem explicitThresholdCoord_apply (α ε : ℝ) (N : ℕ) :
    explicitThresholdCoord α ε N =
      ((Real.Gamma (α * N + 1) + Real.Gamma (α * (N + 1) + 1)) /
        (π * ε * Real.Gamma ((N : ℝ) + 1))) ^ (1 / (α * N + 1)) := by
  rw [explicitThresholdCoord]

/-- Positivity of `explicitThresholdCoord α ε N` for `α > 0` and `ε > 0`. -/
theorem explicitThresholdCoord_pos {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (N : ℕ) :
    0 < explicitThresholdCoord α ε N := by
  rw [explicitThresholdCoord_apply]
  have hΓ1 : 0 < Real.Gamma (α * N + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ2 : 0 < Real.Gamma (α * (N + 1) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ3 : 0 < Real.Gamma ((N : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Coarse remainder bound for `1 ≤ x` (`pdf_x2inf_eng.tex:813`):
`paperRemainderBound α x N ≤ x ^ (-(α N + 1)) / (π N!) * (Γ(α N + 1) + Γ(α(N + 1) + 1))`. -/
theorem paperRemainderBound_le_explicit {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) (N : ℕ) :
    paperRemainderBound α x N ≤
      x ^ (-(α * N + 1)) / (π * (N.factorial : ℝ)) *
        (Real.Gamma (α * N + 1) + Real.Gamma (α * (N + 1) + 1)) := by
  rw [paperRemainderBound_def]
  have hΓ2 : 0 < Real.Gamma (α * (N + 1) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  gcongr
  exact mul_le_of_le_one_left hΓ2.le (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))

private lemma explicit_bound_at_explicitThresholdCoord {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (N : ℕ) :
    (explicitThresholdCoord α ε N) ^ (-(α * N + 1)) / (π * (N.factorial : ℝ)) *
        (Real.Gamma (α * N + 1) + Real.Gamma (α * (N + 1) + 1)) = ε := by
  set c : ℝ := (Real.Gamma (α * N + 1) + Real.Gamma (α * (N + 1) + 1)) /
    (π * ε * Real.Gamma ((N : ℝ) + 1))
  have hΓ1 : 0 < Real.Gamma (α * N + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ2 : 0 < Real.Gamma (α * (N + 1) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ3 : 0 < Real.Gamma ((N : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hc : 0 < c := by dsimp [c]; positivity
  have hpow : (c ^ (1 / (α * N + 1))) ^ (-(α * N + 1)) = c⁻¹ := by
    rw [← Real.rpow_mul hc.le,
      show 1 / (α * N + 1) * -(α * N + 1) = -1 by
        field_simp [(by positivity : α * (N : ℝ) + 1 ≠ 0)],
      Real.rpow_neg_one]
  rw [explicitThresholdCoord_apply]
  change (c ^ (1 / (α * N + 1))) ^ (-(α * N + 1)) / (π * (N.factorial : ℝ)) *
    (Real.Gamma (α * N + 1) + Real.Gamma (α * (N + 1) + 1)) = ε
  rw [hpow, ← Real.Gamma_nat_eq_factorial N]
  dsimp only [c]
  have hsum_ne : Real.Gamma (α * N + 1) + Real.Gamma (α * (N + 1) + 1) ≠ 0 := by positivity
  field_simp [pi_ne_zero, hΓ3.ne', hsum_ne, hε.ne']

/-- When `1 < explicitThresholdCoord α ε N`, the remainder bound at `explicitThresholdCoord α ε N`
is strictly less than `ε`. -/
theorem paperRemainderBound_explicitThresholdCoord_lt {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (N : ℕ) (hx : 1 < explicitThresholdCoord α ε N) :
    paperRemainderBound α (explicitThresholdCoord α ε N) N < ε := by
  set x := explicitThresholdCoord α ε N
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hΓ2 : 0 < Real.Gamma (α * (N + 1) + 1) := Real.Gamma_pos_of_pos (by positivity)
  calc paperRemainderBound α x N
      = x ^ (-(α * N + 1)) / (π * (N.factorial : ℝ)) *
          (Real.Gamma (α * N + 1) + x ^ (-α) * Real.Gamma (α * (N + 1) + 1)) :=
        paperRemainderBound_def α x N
    _ < x ^ (-(α * N + 1)) / (π * (N.factorial : ℝ)) *
          (Real.Gamma (α * N + 1) + Real.Gamma (α * (N + 1) + 1)) := by
        gcongr
        exact mul_lt_of_lt_one_left hΓ2 (Real.rpow_lt_one_of_one_lt_of_neg hx (neg_neg_of_pos hα))
    _ = ε := explicit_bound_at_explicitThresholdCoord hα hε N

/-- Comparison between exact and explicit threshold coordinates (`pdf_x2inf_eng.tex:818`):
whenever `1 < explicitThresholdCoord α ε N`,
  `thresholdCoord α ε N < explicitThresholdCoord α ε N`. -/
theorem thresholdCoord_lt_explicitThresholdCoord {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (N : ℕ)
    (hx : 1 < explicitThresholdCoord α ε N) :
    thresholdCoord α ε N < explicitThresholdCoord α ε N := by
  have htpos := thresholdCoord_pos hα hε N
  have hxpos : 0 < explicitThresholdCoord α ε N := zero_lt_one.trans hx
  have hlt : paperRemainderBound α (explicitThresholdCoord α ε N) N <
      paperRemainderBound α (thresholdCoord α ε N) N := by
    rw [paperRemainderBound_thresholdCoord_eq hα hε N]
    exact paperRemainderBound_explicitThresholdCoord_lt hα hε N hx
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt'
  · rw [heq] at hlt; exact lt_irrefl _ hlt
  · exact absurd ((strictAntiOn_paperRemainderBound hα N) hxpos htpos hlt') (not_lt_of_gt hlt)

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness for sublinear admissible parameters `(1 / 2, 0)`. -/
theorem isAdmissible_half_zero : IsAdmissible (1 / 2) 0 := by
  rw [isAdmissible_iff]; norm_num

/-- Non-vacuity witness for sublinear non-degenerate parameters `(1 / 2, 0)`. -/
theorem isNonDegenerate_half_zero : IsNonDegenerate (1 / 2) 0 := by
  rw [isNonDegenerate_iff]; exact ⟨isAdmissible_half_zero, by norm_num⟩

/-- Non-vacuity witness for Cauchy admissible parameters `(1, 0)`. -/
theorem isAdmissible_one_zero : IsAdmissible 1 0 := by
  rw [isAdmissible_iff]; norm_num

/-- Non-vacuity witness for Cauchy non-degenerate parameters `(1, 0)`. -/
theorem isNonDegenerate_one_zero : IsNonDegenerate 1 0 := by
  rw [isNonDegenerate_iff]; exact ⟨isAdmissible_one_zero, by norm_num⟩

/-- Non-vacuity witness for superlinear non-extremal admissible parameters `(3 / 2, 1 / 6)`. -/
theorem isAdmissible_three_halves_one_sixth : IsAdmissible (3 / 2) (1 / 6) := by
  rw [isAdmissible_iff]; norm_num

/-- Non-vacuity witness for superlinear non-extremal non-degenerate parameters `(3 / 2, 1 / 6)`. -/
theorem isNonDegenerate_three_halves_one_sixth : IsNonDegenerate (3 / 2) (1 / 6) := by
  rw [isNonDegenerate_iff]; exact ⟨isAdmissible_three_halves_one_sixth, by norm_num⟩

/-- Non-vacuity witness for Gaussian admissible parameters `(2, 0)`. -/
theorem isAdmissible_two_zero : IsAdmissible 2 0 := by
  rw [isAdmissible_iff]; norm_num

/-- Non-vacuity witness for Gaussian non-degenerate parameters `(2, 0)`. -/
theorem isNonDegenerate_two_zero : IsNonDegenerate 2 0 := by
  rw [isNonDegenerate_iff]; exact ⟨isAdmissible_two_zero, by norm_num⟩

/-- Non-vacuity witness showing `1 < explicitThresholdCoord (3 / 2) (1 / 100) 1` and
`thresholdCoord (3 / 2) (1 / 100) 1 < explicitThresholdCoord (3 / 2) (1 / 100) 1`. -/
theorem thresholdCoord_lt_explicitThresholdCoord_witness :
    1 < explicitThresholdCoord (3 / 2) (1 / 100) 1 ∧
      thresholdCoord (3 / 2) (1 / 100) 1 < explicitThresholdCoord (3 / 2) (1 / 100) 1 := by
  have h1 : 1 < explicitThresholdCoord (3 / 2) (1 / 100) 1 := by
    rw [explicitThresholdCoord_apply]
    have hΓ1 : 0 < Real.Gamma ((3 / 2 : ℝ) * ((1 : ℕ) : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by norm_num)
    have hΓ2 : Real.Gamma ((3 / 2 : ℝ) * (((1 : ℕ) : ℝ) + 1) + 1) = 6 := by
      have heq : (3 / 2 : ℝ) * (((1 : ℕ) : ℝ) + 1) + 1 = ((3 : ℕ) : ℝ) + 1 := by norm_num
      rw [heq, Real.Gamma_nat_eq_factorial]; norm_num
    have hΓ3 : Real.Gamma (((1 : ℕ) : ℝ) + 1) = 1 := by
      simpa using Real.Gamma_nat_eq_factorial 1
    rw [hΓ2, hΓ3]
    have hden_pos : 0 < π * (1 / 100 : ℝ) * 1 := by positivity
    have hden_lt : π * (1 / 100 : ℝ) * 1 <
        Real.Gamma ((3 / 2 : ℝ) * ((1 : ℕ) : ℝ) + 1) + 6 := by
      nlinarith [Real.pi_lt_d2, hΓ1]
    have hbase : 1 < (Real.Gamma ((3 / 2 : ℝ) * ((1 : ℕ) : ℝ) + 1) + 6) /
        (π * (1 / 100 : ℝ) * 1) :=
      (one_lt_div hden_pos).mpr (by linarith)
    exact Real.one_lt_rpow hbase (by norm_num)
  exact ⟨h1, thresholdCoord_lt_explicitThresholdCoord (by norm_num) (by norm_num) 1 h1⟩

end Papers.arxiv_2303_03016

end
