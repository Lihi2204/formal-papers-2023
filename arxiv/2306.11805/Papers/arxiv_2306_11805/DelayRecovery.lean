module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, "Closed-form
   expressions for the pure time delay in terms of the input and output Laguerre spectra",
   arXiv:2306.11805, https://arxiv.org/abs/2306.11805. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2306_11805.LaguerreDomain
public import Papers.arxiv_2306_11805.MarkovHankel
public import Papers.arxiv_2306_11805.ToeplitzConvolution

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Closed-Form Time Delay Expressions, Causality, and Disturbance Invariance

This module formalizes the main results of Sections 4 and 5 of `arXiv:2306.11805`:

1. **Continuous- and discrete-time closed-form delay expressions** (Proposition
   `\label{th:delay_value}`, Equations `\eqref{eq:kappa_est}` and `\eqref{eq:tau_est}`),
   recovering `κ = 2 p τ` (and `τ`) from three consecutive deconvolved Laguerre-domain Markov
   parameters `h_{m-1}, h_m, h_{m+1}` (`m ≥ 1`), together with the counterexample `p = 1 / 3`
   at `τ = 2, m = 2` where `L_2^{(2)}(√p) = 0`.
2. **Logarithmic `h_0` delay formulas** (`closed_delay.tex:388-393`) in continuous and discrete
   time.
3. **Laguerre-domain causality and additive disturbance invariance** (`closed_delay.tex:214,
   444-456`), proving that input spectra vanishing on modes `< m` produce output spectra
   vanishing on modes `< m` and remain invariant on modes `≥ m` under disturbances supported
   on modes `< m`.
4. **Section 5 analytical benchmark identities** (`closed_delay.tex:395-455`) for `τ = 5, p = 0.08`
   and the `L²(0, ∞)` input signal energy `‖u‖_2^2 = 50`.

## Main declarations

* `Papers.«arxiv-2306.11805».recoveredMarkov`: deconvolved Markov parameter sequence
  `h_k = ∑_{j=0}^k g_{k-j} y_j`.
* `Papers.«arxiv-2306.11805».contDelay_kappa_formula`,
  `Papers.«arxiv-2306.11805».contDelay_tau_formula`: continuous-time closed-form delay
  formulas (`\eqref{eq:kappa_est}`).
* `Papers.«arxiv-2306.11805».discDelay_tau_linear_identity`,
  `Papers.«arxiv-2306.11805».discDelay_tau_formula`,
  `Papers.«arxiv-2306.11805».discDelay_tau_one_formula`,
  `Papers.«arxiv-2306.11805».discDelay_root_in_unit_interval_counterexample`: discrete-time
  closed-form delay formulas (`\eqref{eq:tau_est}`) and root-location counterexample.
* `Papers.«arxiv-2306.11805».contDelay_log_h0`,
  `Papers.«arxiv-2306.11805».discDelay_log_h0`: logarithmic `h_0` delay identities.
* `Papers.«arxiv-2306.11805».discreteConvolution_eq_zero_of_prefix_zero`,
  `Papers.«arxiv-2306.11805».disturbed_laguerre_spectrum_invariance`: Laguerre-domain causality
  and disturbance invariance.
* `Papers.«arxiv-2306.11805».section_five_example_kappa`,
  `Papers.«arxiv-2306.11805».section_five_input_energy`: Section 5 analytical identities.

## Source correspondence

* Section 4, Proposition `\label{th:delay_value}`, Equations `\eqref{eq:kappa_est}` and
  `\eqref{eq:tau_est}` (`closed_delay.tex`, lines 328--344):
  `recoveredMarkov`, `contDelay_kappa_formula`, `contDelay_tau_formula`,
  `discDelay_tau_linear_identity`, `discDelay_tau_formula`, `discDelay_tau_one_formula`.
* Section 4, root remark (`closed_delay.tex`, lines 359--360, 376):
  `discDelay_root_in_unit_interval_counterexample`.
* Section 4, logarithmic `h_0` identities (`closed_delay.tex`, lines 388--393):
  `contDelay_log_h0`, `discDelay_log_h0`.
* Sections 3 and 5, Laguerre causality, disturbance invariance, and numerical example
  (`closed_delay.tex`, lines 214, 395--456): `discreteConvolution_eq_zero_of_prefix_zero`,
  `disturbed_laguerre_spectrum_invariance`, `section_five_example_kappa`,
  `section_five_input_energy`.
-/

@[expose] public section

namespace Papers.arxiv_2306_11805

open Finset MeasureTheory

/-! ### 1. Closed-Form Time Delay Formulas (`\label{th:delay_value}`) -/

/-- Deconvolved Markov parameter `h_k = ∑_{j=0}^k g_{k-j} y_j` recovered from input and output
Laguerre spectra `u, y : ℕ → ℝ` (`\eqref{eq:markov_conv}`). -/
noncomputable def recoveredMarkov (u y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), toeplitzInvCoeff u (k - j) * y j

/-- Definitional expansion of `recoveredMarkov`. -/
theorem recoveredMarkov_def (u y : ℕ → ℝ) (k : ℕ) :
    recoveredMarkov u y k = ∑ j ∈ range (k + 1), toeplitzInvCoeff u (k - j) * y j :=
  rfl

/-- **Proposition `\label{th:delay_value}`, Continuous time (repaired `\eqref{eq:kappa_est}`)**:
for `0 < p`, `0 < τ`, `κ = 2 p τ`, `1 ≤ m`, and input/output Laguerre spectra `u, y` with
`u 0 ≠ 0` and `y j = ∑_{k=0}^j h_k(κ) u_{j-k}`, the deconvolved Markov parameter `h_m` is nonzero
and `κ = ((m + 1) h_{m+1} + (m - 1) h_{m-1} - 2 m h_m) / h_m` (solving `\eqref{eq:three-term-cont}`
for `κ`; `closed_delay.tex:334` carries an erroneous leading minus sign). -/
theorem contDelay_kappa_formula {p τ : ℝ} (hp : 0 < p) (hτ : 0 < τ) {u y : ℕ → ℝ}
    (hu0 : u 0 ≠ 0) (hy : ∀ j, y j = discreteConvolution (contDelayMarkov (2 * p * τ)) u j)
    {m : ℕ} (hm : 1 ≤ m) :
    recoveredMarkov u y m ≠ 0 ∧
      2 * p * τ =
        (((m : ℝ) + 1) * recoveredMarkov u y (m + 1) +
            ((m : ℝ) - 1) * recoveredMarkov u y (m - 1) -
            2 * (m : ℝ) * recoveredMarkov u y m) /
          recoveredMarkov u y m := by
  have hh : ∀ k, recoveredMarkov u y k = contDelayMarkov (2 * p * τ) k := fun k ↦
    (deconvolve_markov_params hu0 hy k).symm
  have hκ : 0 < 2 * p * τ := by positivity
  have hhm : recoveredMarkov u y m ≠ 0 := by
    rw [hh m]
    exact contDelayMarkov_ne_zero hm hκ
  refine ⟨hhm, ?_⟩
  rw [hh (m + 1), hh (m - 1), hh m]
  have hrec := contDelayMarkov_three_term hm (2 * p * τ)
  have hden : contDelayMarkov (2 * p * τ) m ≠ 0 := contDelayMarkov_ne_zero hm hκ
  field_simp [hden]
  linarith

/-- **Continuous-time delay value `τ`** (`closed_delay.tex:333-336`): under the hypotheses of
`contDelay_kappa_formula`,
`τ = ((m + 1) h_{m+1} + (m - 1) h_{m-1} - 2 m h_m) / (2 p h_m)`. -/
theorem contDelay_tau_formula {p τ : ℝ} (hp : 0 < p) (hτ : 0 < τ) {u y : ℕ → ℝ}
    (hu0 : u 0 ≠ 0) (hy : ∀ j, y j = discreteConvolution (contDelayMarkov (2 * p * τ)) u j)
    {m : ℕ} (hm : 1 ≤ m) :
    τ =
      (((m : ℝ) + 1) * recoveredMarkov u y (m + 1) +
          ((m : ℝ) - 1) * recoveredMarkov u y (m - 1) -
          2 * (m : ℝ) * recoveredMarkov u y m) /
        (2 * p * recoveredMarkov u y m) := by
  obtain ⟨_, hκ⟩ := contDelay_kappa_formula hp hτ hu0 hy hm
  have hp2 : 2 * p ≠ 0 := by positivity
  calc
    τ = (2 * p * τ) / (2 * p) := by field_simp [hp2]
    _ = _ := by
        rw [hκ, div_div]
        ring

/-- **Cleared-denominator discrete-time delay relation** (`\label{th:delay_value}`,
`\eqref{eq:tau_est}`): for all `0 < p < 1`, `τ : ℕ`, `1 ≤ m`, and input/output Laguerre spectra
`u, y` with `u 0 ≠ 0` and `y j = ∑_{k=0}^j h_k u_{j-k}`, with `ξ = √p` and
`h = recoveredMarkov u y`,
`(m + 1) h_{m+1} + (m - 1) h_{m-1} + m (ξ + ξ⁻¹) h_m = -τ (ξ - ξ⁻¹) h_m`. -/
theorem discDelay_tau_linear_identity {p : ℝ} (hp0 : 0 < p) (τ : ℕ) {u y : ℕ → ℝ}
    (hu0 : u 0 ≠ 0) (hy : ∀ j, y j = discreteConvolution (discDelayMarkov p τ) u j)
    {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1) * recoveredMarkov u y (m + 1) +
      ((m : ℝ) - 1) * recoveredMarkov u y (m - 1) +
      (m : ℝ) * (Real.sqrt p + (Real.sqrt p)⁻¹) * recoveredMarkov u y m =
      -(τ : ℝ) * (Real.sqrt p - (Real.sqrt p)⁻¹) * recoveredMarkov u y m := by
  have hh : ∀ k, recoveredMarkov u y k = discDelayMarkov p τ k := fun k ↦
    (deconvolve_markov_params hu0 hy k).symm
  rw [hh (m + 1), hh (m - 1), hh m]
  exact discDelayMarkov_three_term hm τ hp0

/-- **Proposition `\label{th:delay_value}`, Discrete time (`\eqref{eq:tau_est}`)**: whenever
`0 < p < 1`, `1 ≤ m`, and `h_m ≠ 0`, the discrete delay `τ` is recovered in closed form by
`τ = -((m + 1) h_{m+1} + (m - 1) h_{m-1} + m (ξ + ξ⁻¹) h_m) / ((ξ - ξ⁻¹) h_m)`. -/
theorem discDelay_tau_formula {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (τ : ℕ) {u y : ℕ → ℝ}
    (hu0 : u 0 ≠ 0) (hy : ∀ j, y j = discreteConvolution (discDelayMarkov p τ) u j)
    {m : ℕ} (hm : 1 ≤ m) (hhm : recoveredMarkov u y m ≠ 0) :
    (τ : ℝ) =
      -(((m : ℝ) + 1) * recoveredMarkov u y (m + 1) +
          ((m : ℝ) - 1) * recoveredMarkov u y (m - 1) +
          (m : ℝ) * (Real.sqrt p + (Real.sqrt p)⁻¹) * recoveredMarkov u y m) /
        ((Real.sqrt p - (Real.sqrt p)⁻¹) * recoveredMarkov u y m) := by
  have hξ_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hξ_lt_one : Real.sqrt p < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hp0.le hp1
  have hξ_ne : Real.sqrt p ≠ 0 := hξ_pos.ne'
  have hξ_sub_ne : Real.sqrt p - (Real.sqrt p)⁻¹ ≠ 0 := by
    intro heq
    have hsq : (Real.sqrt p) ^ 2 = 1 := by
      have hmul := congrArg (Real.sqrt p * ·) heq
      simp only [mul_zero] at hmul
      calc
        (Real.sqrt p) ^ 2 = Real.sqrt p * (Real.sqrt p - (Real.sqrt p)⁻¹) + 1 := by
          field_simp [hξ_ne]
          ring
        _ = 1 := by rw [hmul, zero_add]
    rw [Real.sq_sqrt hp0.le] at hsq
    linarith
  have hlin := discDelay_tau_linear_identity hp0 τ hu0 hy hm
  rw [eq_div_iff (mul_ne_zero hξ_sub_ne hhm)]
  linear_combination hlin

/-- Unconditional discrete-time delay recovery for `τ = 1` and any `0 < p < 1`, `1 ≤ m`. -/
theorem discDelay_tau_one_formula {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {u y : ℕ → ℝ}
    (hu0 : u 0 ≠ 0) (hy : ∀ j, y j = discreteConvolution (discDelayMarkov p 1) u j)
    {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) =
      -(((m : ℝ) + 1) * recoveredMarkov u y (m + 1) +
          ((m : ℝ) - 1) * recoveredMarkov u y (m - 1) +
          (m : ℝ) * (Real.sqrt p + (Real.sqrt p)⁻¹) * recoveredMarkov u y m) /
        ((Real.sqrt p - (Real.sqrt p)⁻¹) * recoveredMarkov u y m) := by
  have hh : recoveredMarkov u y m = discDelayMarkov p 1 m :=
    (deconvolve_markov_params hu0 hy m).symm
  have hhm : recoveredMarkov u y m ≠ 0 := by
    rw [hh]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [discDelayMarkov_succ, discDelayPoly_def, range_one, sum_singleton]
    have hp_ne : 1 - p ≠ 0 := by linarith
    have hξ_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have hneg_ne : -Real.sqrt p ≠ 0 := neg_ne_zero.mpr hξ_ne
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
      mul_one, pow_zero]
    exact mul_ne_zero hp_ne (zpow_ne_zero _ hneg_ne)
  exact_mod_cast discDelay_tau_formula hp0 hp1 1 hu0 hy hm hhm

/-- **Errata counterexample (`closed_delay.tex:359-360, 376`)**: for `τ = 2`, `m = 2`, and
`p = 1 / 3 ∈ (0, 1)`, `L_2^{(2)}(√(1 / 3)) = 0` and hence `h_2 = 0`. -/
theorem discDelay_root_in_unit_interval_counterexample :
    (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 ∧
      discDelayPoly 2 2 (Real.sqrt (1 / 3)) = 0 ∧
      discDelayMarkov (1 / 3) 2 2 = 0 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have hpoly : discDelayPoly 2 2 (Real.sqrt (1 / 3)) = 0 := by
      rw [discDelayPoly_def]
      have hrange : range 2 = {0, 1} := by decide
      rw [hrange, sum_pair (by decide : (0 : ℕ) ≠ 1)]
      have hexp : ((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = 0 := by norm_num
      rw [hexp, zpow_zero, one_mul]
      have hsq : (Real.sqrt (1 / 3)) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
      norm_num [hsq]
    exact hpoly
  · rw [discDelayMarkov_def]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    have hpoly : discDelayPoly 2 2 (Real.sqrt (1 / 3)) = 0 := by
      rw [discDelayPoly_def]
      have hrange : range 2 = {0, 1} := by decide
      rw [hrange, sum_pair (by decide : (0 : ℕ) ≠ 1)]
      have hexp : ((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = 0 := by norm_num
      rw [hexp, zpow_zero, one_mul]
      have hsq : (Real.sqrt (1 / 3)) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
      norm_num [hsq]
    rw [hpoly, mul_zero]

/-! ### 2. Logarithmic `h_0` Delay Identities (`closed_delay.tex:388-393`) -/

/-- Continuous-time logarithmic `h_0` identity (`closed_delay.tex:389`): `-ln(h_0(2 p τ)) / p = τ`
for `p ≠ 0`. -/
theorem contDelay_log_h0 {p : ℝ} (hp : p ≠ 0) (τ : ℝ) :
    -Real.log (contDelayMarkov (2 * p * τ) 0) / p = τ := by
  rw [contDelayMarkov_zero, Real.log_exp]
  field_simp [hp]

/-- Discrete-time logarithmic `h_0` identity (`closed_delay.tex:392`):
`(2 ln(h_0(√p))) / ln(p) = τ` for `0 < p < 1` and `τ : ℕ`. -/
theorem discDelay_log_h0 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (τ : ℕ) :
    (2 * Real.log (discDelayMarkov p τ 0)) / Real.log p = (τ : ℝ) := by
  rw [discDelayMarkov_zero, Real.log_pow, Real.log_sqrt hp0.le]
  have hlog_ne : Real.log p ≠ 0 := (Real.log_neg hp0 hp1).ne
  field_simp [hlog_ne]

/-! ### 3. Laguerre-Domain Causality and Additive Disturbance Invariance -/

/-- **Laguerre-domain causality** (`closed_delay.tex:214`): if the first `m` input Laguerre
coefficients vanish (`u_i = 0` for `i < m`), then the first `m` output coefficients of
`discreteConvolution h u` also vanish (`y_i = 0` for `i < m`). -/
theorem discreteConvolution_eq_zero_of_prefix_zero (h u : ℕ → ℝ) {m : ℕ}
    (hu : ∀ i < m, u i = 0) {i : ℕ} (hi : i < m) :
    discreteConvolution h u i = 0 := by
  rw [discreteConvolution_def]
  refine sum_eq_zero fun k hk ↦ ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hik : i - k < m := by omega
  rw [hu (i - k) hik, mul_zero]

/-- **Disturbance invariance in Laguerre domain** (`closed_delay.tex:214, 444-456`): if
`y = y_clean + d` where `y_clean = discreteConvolution h u`, `u` vanishes on modes `< m`, and
`d` vanishes on modes `≥ m`, then `y_i = d_i` for `i < m` and `y_j = y_clean_j` for `m ≤ j`. -/
theorem disturbed_laguerre_spectrum_invariance (h u d : ℕ → ℝ) {m : ℕ}
    (hu : ∀ i < m, u i = 0) (hd : ∀ j, m ≤ j → d j = 0) :
    (∀ i < m, discreteConvolution h u i + d i = d i) ∧
      (∀ j, m ≤ j → discreteConvolution h u j + d j = discreteConvolution h u j) := by
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [discreteConvolution_eq_zero_of_prefix_zero h u hu hi, zero_add]
  · rw [hd j hj, add_zero]

/-! ### 4. Section 5 Analytical Example Benchmarks (`closed_delay.tex:395-456`) -/

/-- **Section 5 continuous delay example** (`closed_delay.tex:395-405`): for `τ = 5`,
`p = 8 / 100`, `κ = 2 p τ = 8 / 10`, and `m = 2`, the exact Markov parameters satisfy
`((3 h_3(κ) + h_1(κ) - 4 h_2(κ)) / h_2(κ)) = 8 / 10 = κ` (`closed_delay.tex:403` repeats
the sign typo from `\eqref{eq:kappa_est}`). -/
theorem section_five_example_kappa :
    let p : ℝ := 8 / 100
    let τ : ℝ := 5
    let κ : ℝ := 2 * p * τ
    let h := contDelayMarkov κ
    h 1 = (8 / 10) * Real.exp (-4 / 10) ∧
      h 2 = (112 / 100) * Real.exp (-4 / 10) ∧
      h 3 = (572 / 375) * Real.exp (-4 / 10) ∧
      ((3 * h 3 + h 1 - 4 * h 2) / h 2) = κ := by
  dsimp only
  have hκ_eq : 2 * ((8 : ℝ) / 100) * 5 = 8 / 10 := by norm_num
  have hhalf : -(8 / 10 : ℝ) / 2 = -4 / 10 := by norm_num
  have hh1 : contDelayMarkov (2 * ((8 : ℝ) / 100) * 5) 1 = (8 / 10) * Real.exp (-4 / 10) := by
    rw [contDelayMarkov_one, hκ_eq, hhalf]
    ring
  have hh2 : contDelayMarkov (2 * ((8 : ℝ) / 100) * 5) 2 = (112 / 100) * Real.exp (-4 / 10) := by
    rw [contDelayMarkov_two, hκ_eq, hhalf]
    ring
  have hh3 : contDelayMarkov (2 * ((8 : ℝ) / 100) * 5) 3 = (572 / 375) * Real.exp (-4 / 10) := by
    rw [contDelayMarkov_def, laguerreNegOne_three, hκ_eq, hhalf]
    ring
  refine ⟨hh1, hh2, hh3, ?_⟩
  rw [hh1, hh2, hh3, hκ_eq]
  have hexp : Real.exp (-4 / 10) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp]
  norm_num

/-- **Section 5 `L²(0, ∞)` input signal energy** (`closed_delay.tex:453-455`): for `p = 18 / 100`
and `u(t) = 6 ℓ_4(t) - 3 ℓ_5(t) + 2 ℓ_6(t) - ℓ_7(t)`, `∫_0^∞ u(t)^2 dt = 50`. -/
theorem section_five_input_energy :
    let p : ℝ := 18 / 100
    let c : ℕ → ℝ := fun k ↦
      if k = 4 then 6 else if k = 5 then -3 else if k = 6 then 2 else if k = 7 then -1 else 0
    ∫ t in Set.Ioi (0 : ℝ), (∑ k ∈ range 8, c k * contLaguerreTime p k t) ^ 2 = 50 := by
  dsimp only
  rw [contLaguerre_energy_parseval (by norm_num : (0 : ℝ) < 18 / 100) 8]
  have hr : range 8 = insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 {6, 7}))))) := by
    decide
  rw [hr]
  norm_num

end Papers.arxiv_2306_11805
