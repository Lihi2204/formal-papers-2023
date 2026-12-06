/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Dolce, "A note on some Diophantine
   inequalities over adelic curves", arXiv:2308.02998, https://arxiv.org/abs/2308.02998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02998.Preliminaries

/-!
# Diophantine Inequalities over Adelic Curves: First Gap Principle

This module formalizes Section 3.1 (the first gap principle) of Paolo Dolce,
*A note on some Diophantine inequalities over adelic curves*
(`Dioph_Inequalities.tex`).

## Main declarations

* `Papers.arxiv_2308_02998.setIntegral_neg_log_sub_inter_archSet_ge`,
  `Papers.arxiv_2308_02998.setIntegral_neg_log_sub_inter_nonarchSet_ge`,
  `Papers.arxiv_2308_02998.setIntegral_neg_log_sub_ge_of_isApproxSol`: local set-integral lower
  bounds over `S ∩ X.archSet`, `S ∩ X.nonarchSet`, and their disjoint union `S` for two distinct
  solutions `β₁ ≠ β₂` of system `(1)` with `X.logHeight β₁ ≤ X.logHeight β₂`.
* `Papers.arxiv_2308_02998.pos_log_add_logHeight_of_sharpGap1Threshold`: strict positivity of
  `Real.log A + X.logHeight β` whenever `0 < X.logHeight β` and
  `sharpGap1Threshold X A ε ≤ X.logHeight β`.
* `Papers.arxiv_2308_02998.logHeight_div_ge_one_add_half_eps`: sharp repaired first gap principle,
  yielding `1 + ε / 2 ≤ X.logHeight β₂ / X.logHeight β₁` for distinct solutions with
  `sharpGap1Threshold X A ε ≤ X.logHeight β₁` and `0 < X.logHeight β₁ ≤ X.logHeight β₂`.
* `Papers.arxiv_2308_02998.logHeight_div_ge_one_add_half_eps_of_lintegral`: variant assuming
  `AEMeasurable θ (X.measure.restrict S)` and the `lintegral` lower bound
  `ENNReal.ofReal (2 + ε) ≤ ∫⁻ ω in S, ENNReal.ofReal (θ ω) ∂X.measure`, deducing integrability
  automatically via `integrableOn_of_isApproxSol`.
* `Papers.arxiv_2308_02998.sharpGap1Threshold_neg_of_log_two_le_log`,
  `Papers.arxiv_2308_02998.logHeight_div_ge_of_log_two_le_log`: automatic satisfaction of
  `sharpGap1Threshold X A ε < 0` and the first gap bound when `Real.log 2 ≤ Real.log A ≤ h(β₁)`.
* `Papers.arxiv_2308_02998.logHeight_injOn_of_gap1`,
  `Papers.arxiv_2308_02998.logHeight_injOn_of_log_two_le_log`: injectivity of `X.logHeight` on
  large solutions of system `(1)`.
* `Papers.arxiv_2308_02998.sharpGap1Threshold_nonpos_iff`,
  `Papers.arxiv_2308_02998.logHeight_div_ge_of_large_A`: characterization of when
  `sharpGap1Threshold X A ε ≤ 0` and the resulting unconditional gap bound for all positive-height
  solutions.

## Source correspondence

* `Dioph_Inequalities.tex`:
  * `\label{eps1}`: `Papers.arxiv_2308_02998.setIntegral_neg_log_sub_inter_archSet_ge`.
  * `\label{eps2}`: `Papers.arxiv_2308_02998.setIntegral_neg_log_sub_inter_nonarchSet_ge`.
  * `\label{prop:gap1}` and `\label{eq: cond_h_1}`:
    `Papers.arxiv_2308_02998.logHeight_div_ge_one_add_half_eps`,
    `Papers.arxiv_2308_02998.logHeight_div_ge_one_add_half_eps_of_lintegral`,
    `Papers.arxiv_2308_02998.logHeight_injOn_of_gap1`.
  * Remark 3.2: `Papers.arxiv_2308_02998.sharpGap1Threshold_nonpos_iff`,
    `Papers.arxiv_2308_02998.logHeight_div_ge_of_large_A`.

## Formalization notes

* In `\label{prop:gap1}` (`\label{eq: cond_h_1}`), the source writes the height threshold with the
  opposite overall sign: `h(β₁) ≥ 2 * log A + (4 * log A - 2 * h(2) - log 4) / ε`. Rearranging
  the inequality at the end of the proof of `\label{prop:gap1}` requires
  `h(β₁) ≥ -2 * log A + (2 * h(2) + log 4 - 4 * log A) / ε` (`sharpGap1Threshold X A ε`),
  alongside `0 < h(β₁)` so the quotient `h(β₂) / h(β₁)` is defined.
* In Remark 3.2, matching the sign reversal in `\label{eq: cond_h_1}`, the source states the
  parameter condition as `log A ≤ (2 * h(2) + log 4) / (2 * ε + 4)`, whereas
  `sharpGap1Threshold X A ε ≤ 0` holds if and only if
  `(2 * h(2) + log 4) / (2 * ε + 4) ≤ log A` (`sharpGap1Threshold_nonpos_iff`). Exact
  counterexamples on `NumberField.adelicCurve ℚ` for both `\label{eq: cond_h_1}` and Remark 3.2
  are recorded in `Errata.lean`.
* In the derivations of `\label{eps1}` and `\label{eps2}`, the source integrates over `Ω_∞` and
  `Ω_0` using `∫_Ω θ dμ ≥ ∫_S θ dμ` even though `θ` is only assumed defined and nonnegative on
  `S`. Integrating directly over `S ∩ X.archSet` and `S ∩ X.nonarchSet` yields the same bound
  over `S` without extending `θ` off `S`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2308_02998

section FirstGapPrinciple

variable {K Ω : Type*} [Field K] [MeasurableSpace Ω]

private lemma log_add_logHeight_mul_sub_archExponent_le (X : AdelicCurve K Ω) {n : ℕ}
    (hn : 1 ≤ n) {α : Fin n → K} {A : ℝ} (hA : 0 < A) {S : Set Ω} {θ : Ω → ℝ}
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) {β₁ β₂ : K} (hβ₁ : IsApproxSol X α A S θ β₁)
    (hβ₂ : IsApproxSol X α A S θ β₂) (hne : β₁ ≠ β₂) (h12 : X.logHeight β₁ ≤ X.logHeight β₂)
    {ω : Ω} (hω : ω ∈ S) :
    (Real.log A + X.logHeight β₁) * θ ω - X.archExponent ω * Real.log 2 ≤
      -Real.log (X.absVal ω (β₁ - β₂)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hsub_eq : β₁ - β₂ = (β₁ - α i₀) - (β₂ - α i₀) := by ring
  have htri := X.apply_sub_le_two_rpow_mul_max (β₁ - α i₀) (β₂ - α i₀) ω
  rw [← hsub_eq] at htri
  have hH₁_pos : 0 < X.mulHeight β₁ := X.mulHeight_pos β₁
  have hAH₁_pos : 0 < A * X.mulHeight β₁ := mul_pos hA hH₁_pos
  have hH_le : X.mulHeight β₁ ≤ X.mulHeight β₂ := by
    rw [AdelicCurve.mulHeight_def, AdelicCurve.mulHeight_def]
    exact Real.exp_le_exp.mpr h12
  have hAH_le : A * X.mulHeight β₁ ≤ A * X.mulHeight β₂ :=
    mul_le_mul_of_nonneg_left hH_le hA.le
  have hrpow_le : (A * X.mulHeight β₂) ^ (-θ ω) ≤ (A * X.mulHeight β₁) ^ (-θ ω) :=
    Real.rpow_le_rpow_of_nonpos hAH₁_pos hAH_le (neg_nonpos.mpr (hθ_nn ω hω))
  have hmax : max (X.absVal ω (β₁ - α i₀)) (X.absVal ω (β₂ - α i₀)) ≤
      (A * X.mulHeight β₁) ^ (-θ ω) :=
    max_le (hβ₁.absVal_sub_le i₀ hω) ((hβ₂.absVal_sub_le i₀ hω).trans hrpow_le)
  have h2_pos : 0 < (2 : ℝ) ^ X.archExponent ω := Real.rpow_pos_of_pos zero_lt_two _
  have hbound : X.absVal ω (β₁ - β₂) ≤
      (2 : ℝ) ^ X.archExponent ω * (A * X.mulHeight β₁) ^ (-θ ω) :=
    htri.trans (mul_le_mul_of_nonneg_left hmax h2_pos.le)
  have hsub_pos : 0 < X.absVal ω (β₁ - β₂) := (X.absVal ω).pos (sub_ne_zero.mpr hne)
  have hrpow_pos : 0 < (A * X.mulHeight β₁) ^ (-θ ω) := Real.rpow_pos_of_pos hAH₁_pos _
  have hlog := Real.log_le_log hsub_pos hbound
  rw [Real.log_mul h2_pos.ne' hrpow_pos.ne', Real.log_rpow zero_lt_two, Real.log_rpow hAH₁_pos,
    Real.log_mul hA.ne' hH₁_pos.ne', X.log_mulHeight] at hlog
  linarith

/-- Archimedean local set-integral lower bound on `S ∩ X.archSet` for two distinct solutions
`β₁ ≠ β₂` of system `(1)` with `X.logHeight β₁ ≤ X.logHeight β₂`. -/
theorem setIntegral_neg_log_sub_inter_archSet_ge (X : AdelicCurve K Ω) {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → K} {A : ℝ} (hA : 0 < A) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_int : IntegrableOn θ S X.measure) (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) {β₁ β₂ : K}
    (hβ₁ : IsApproxSol X α A S θ β₁) (hβ₂ : IsApproxSol X α A S θ β₂) (hne : β₁ ≠ β₂)
    (h12 : X.logHeight β₁ ≤ X.logHeight β₂) :
    (Real.log A + X.logHeight β₁) * ∫ ω in S ∩ X.archSet, θ ω ∂X.measure -
        X.logHeight (2 : K) ≤
      ∫ ω in S ∩ X.archSet, -Real.log (X.absVal ω (β₁ - β₂)) ∂X.measure := by
  have hT : MeasurableSet (S ∩ X.archSet) := hS.inter X.measurableSet_archSet
  have hint_θ : IntegrableOn θ (S ∩ X.archSet) X.measure :=
    hθ_int.mono_set Set.inter_subset_left
  have hint_arch : IntegrableOn (fun ω ↦ X.archExponent ω * Real.log 2)
      (S ∩ X.archSet) X.measure :=
    (X.integrable_archExponent.mul_const (Real.log 2)).integrableOn
  have hint_lhs : IntegrableOn
      (fun ω ↦ (Real.log A + X.logHeight β₁) * θ ω - X.archExponent ω * Real.log 2)
      (S ∩ X.archSet) X.measure :=
    (hint_θ.const_mul (Real.log A + X.logHeight β₁)).sub hint_arch
  have hint_rhs : IntegrableOn (fun ω ↦ -Real.log (X.absVal ω (β₁ - β₂)))
      (S ∩ X.archSet) X.measure :=
    (X.integrable_log (sub_ne_zero.mpr hne)).neg.integrableOn
  have hmono := setIntegral_mono_on hint_lhs hint_rhs hT fun ω hω ↦
    log_add_logHeight_mul_sub_archExponent_le X hn hA hθ_nn hβ₁ hβ₂ hne h12 hω.1
  rw [integral_sub (hint_θ.const_mul (Real.log A + X.logHeight β₁)) hint_arch,
    integral_const_mul, integral_mul_const] at hmono
  have hle_univ : ∫ ω in S ∩ X.archSet, X.archExponent ω ∂X.measure ≤
      ∫ ω, X.archExponent ω ∂X.measure :=
    setIntegral_le_integral X.integrable_archExponent (ae_of_all _ X.archExponent_nonneg)
  have harch_le : (∫ ω in S ∩ X.archSet, X.archExponent ω ∂X.measure) * Real.log 2 ≤
      X.logHeight (2 : K) := by
    rw [X.logHeight_two_eq, mul_comm (Real.log 2)]
    exact mul_le_mul_of_nonneg_right hle_univ (Real.log_pos one_lt_two).le
  linarith

/-- Nonarchimedean local set-integral lower bound on `S ∩ X.nonarchSet` for two distinct solutions
`β₁ ≠ β₂` of system `(1)` with `X.logHeight β₁ ≤ X.logHeight β₂`. -/
theorem setIntegral_neg_log_sub_inter_nonarchSet_ge (X : AdelicCurve K Ω) {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → K} {A : ℝ} (hA : 0 < A) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_int : IntegrableOn θ S X.measure) (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) {β₁ β₂ : K}
    (hβ₁ : IsApproxSol X α A S θ β₁) (hβ₂ : IsApproxSol X α A S θ β₂) (hne : β₁ ≠ β₂)
    (h12 : X.logHeight β₁ ≤ X.logHeight β₂) :
    (Real.log A + X.logHeight β₁) * ∫ ω in S ∩ X.nonarchSet, θ ω ∂X.measure ≤
      ∫ ω in S ∩ X.nonarchSet, -Real.log (X.absVal ω (β₁ - β₂)) ∂X.measure := by
  have hT : MeasurableSet (S ∩ X.nonarchSet) := hS.inter X.measurableSet_nonarchSet
  have hint_θ : IntegrableOn θ (S ∩ X.nonarchSet) X.measure :=
    hθ_int.mono_set Set.inter_subset_left
  have hint_lhs : IntegrableOn (fun ω ↦ (Real.log A + X.logHeight β₁) * θ ω)
      (S ∩ X.nonarchSet) X.measure :=
    hint_θ.const_mul (Real.log A + X.logHeight β₁)
  have hint_rhs : IntegrableOn (fun ω ↦ -Real.log (X.absVal ω (β₁ - β₂)))
      (S ∩ X.nonarchSet) X.measure :=
    (X.integrable_log (sub_ne_zero.mpr hne)).neg.integrableOn
  have hmono : ∫ ω in S ∩ X.nonarchSet, (Real.log A + X.logHeight β₁) * θ ω ∂X.measure ≤
      ∫ ω in S ∩ X.nonarchSet, -Real.log (X.absVal ω (β₁ - β₂)) ∂X.measure := by
    refine setIntegral_mono_on hint_lhs hint_rhs hT fun ω hω ↦ ?_
    have hpt := log_add_logHeight_mul_sub_archExponent_le X hn hA hθ_nn hβ₁ hβ₂ hne h12 hω.1
    rw [X.archExponent_eq_zero_of_mem_nonarchSet hω.2, zero_mul, sub_zero] at hpt
    exact hpt
  rwa [integral_const_mul] at hmono

/-- Combined set-integral lower bound over `S = (S ∩ X.archSet) ∪ (S ∩ X.nonarchSet)` for two
distinct solutions `β₁ ≠ β₂` of system `(1)` with `X.logHeight β₁ ≤ X.logHeight β₂`. -/
theorem setIntegral_neg_log_sub_ge_of_isApproxSol (X : AdelicCurve K Ω) {n : ℕ} (hn : 1 ≤ n)
    {α : Fin n → K} {A : ℝ} (hA : 0 < A) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_int : IntegrableOn θ S X.measure) (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) {β₁ β₂ : K}
    (hβ₁ : IsApproxSol X α A S θ β₁) (hβ₂ : IsApproxSol X α A S θ β₂) (hne : β₁ ≠ β₂)
    (h12 : X.logHeight β₁ ≤ X.logHeight β₂) :
    (Real.log A + X.logHeight β₁) * ∫ ω in S, θ ω ∂X.measure - X.logHeight (2 : K) ≤
      ∫ ω in S, -Real.log (X.absVal ω (β₁ - β₂)) ∂X.measure := by
  have h_arch := setIntegral_neg_log_sub_inter_archSet_ge X hn hA hS hθ_int hθ_nn hβ₁ hβ₂ hne h12
  have h_nonarch :=
    setIntegral_neg_log_sub_inter_nonarchSet_ge X hn hA hS hθ_int hθ_nn hβ₁ hβ₂ hne h12
  have hunion : S ∩ X.archSet ∪ S ∩ X.nonarchSet = S := by
    rw [← Set.inter_union_distrib_left, X.archSet_union_nonarchSet, Set.inter_univ]
  have hdisj : Disjoint (S ∩ X.archSet) (S ∩ X.nonarchSet) :=
    X.disjoint_archSet_nonarchSet.mono Set.inter_subset_right Set.inter_subset_right
  have hθ_sum : ∫ ω in S, θ ω ∂X.measure =
      ∫ ω in S ∩ X.archSet, θ ω ∂X.measure + ∫ ω in S ∩ X.nonarchSet, θ ω ∂X.measure := by
    rw [← setIntegral_union hdisj (hS.inter X.measurableSet_nonarchSet)
      (hθ_int.mono_set Set.inter_subset_left) (hθ_int.mono_set Set.inter_subset_left), hunion]
  have hint_log : Integrable (fun ω ↦ -Real.log (X.absVal ω (β₁ - β₂))) X.measure :=
    (X.integrable_log (sub_ne_zero.mpr hne)).neg
  have hlog_sum : ∫ ω in S, -Real.log (X.absVal ω (β₁ - β₂)) ∂X.measure =
      ∫ ω in S ∩ X.archSet, -Real.log (X.absVal ω (β₁ - β₂)) ∂X.measure +
        ∫ ω in S ∩ X.nonarchSet, -Real.log (X.absVal ω (β₁ - β₂)) ∂X.measure := by
    rw [← setIntegral_union hdisj (hS.inter X.measurableSet_nonarchSet)
      hint_log.integrableOn hint_log.integrableOn, hunion]
  rw [hθ_sum, hlog_sum, mul_add]
  linarith

/-- If `0 < ε`, `0 < X.logHeight β`, and `sharpGap1Threshold X A ε ≤ X.logHeight β`, then
`0 < Real.log A + X.logHeight β`. -/
theorem pos_log_add_logHeight_of_sharpGap1Threshold (X : AdelicCurve K Ω) {A ε : ℝ} (hε : 0 < ε)
    {β : K} (hpos : 0 < X.logHeight β) (hthresh : sharpGap1Threshold X A ε ≤ X.logHeight β) :
    0 < Real.log A + X.logHeight β := by
  by_cases hlogA : 0 ≤ Real.log A
  · linarith
  · push Not at hlogA
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hh2 : 0 ≤ X.logHeight (2 : K) := X.logHeight_nonneg (2 : K)
    have hdiv : 0 < (2 * X.logHeight (2 : K) + Real.log 4 - 4 * Real.log A) / ε :=
      div_pos (by linarith) hε
    rw [sharpGap1Threshold_def] at hthresh
    linarith

/-- **First gap principle**: on a proper normalized adelic curve `X`, if `β₁ ≠ β₂` are solutions
of system `(1)` with `0 < X.logHeight β₁ ≤ X.logHeight β₂` and
`sharpGap1Threshold X A ε ≤ X.logHeight β₁`, then
`1 + ε / 2 ≤ X.logHeight β₂ / X.logHeight β₁`. Integrability of `θ` on `S` is deduced
automatically from `2 + ε ≤ ∫ ω in S, θ ω ∂X.measure`. -/
theorem logHeight_div_ge_one_add_half_eps (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {S : Set Ω}
    (hS : MeasurableSet S) {θ : Ω → ℝ} (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω)
    (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) {β₁ β₂ : K} (hβ₁ : IsApproxSol X α A S θ β₁)
    (hβ₂ : IsApproxSol X α A S θ β₂) (hne : β₁ ≠ β₂) (h12 : X.logHeight β₁ ≤ X.logHeight β₂)
    (hpos : 0 < X.logHeight β₁) (hthresh : sharpGap1Threshold X A ε ≤ X.logHeight β₁) :
    1 + ε / 2 ≤ X.logHeight β₂ / X.logHeight β₁ := by
  have hθ_int : IntegrableOn θ S X.measure := by
    by_contra hnot
    have hzero : ∫ ω in S, θ ω ∂X.measure = 0 := MeasureTheory.integral_undef hnot
    linarith
  have hsum := setIntegral_neg_log_sub_ge_of_isApproxSol X hn hA hS hθ_int hθ_nn hβ₁ hβ₂ hne h12
  have hliou := X.setIntegral_neg_log_sub_le hne hS
  have hlog_pos := pos_log_add_logHeight_of_sharpGap1Threshold X hε hpos hthresh
  have hmul : (Real.log A + X.logHeight β₁) * (2 + ε) ≤
      (Real.log A + X.logHeight β₁) * ∫ ω in S, θ ω ∂X.measure :=
    mul_le_mul_of_nonneg_left hθ_ge hlog_pos.le
  have hcomb : (Real.log A + X.logHeight β₁) * (2 + ε) - X.logHeight (2 : K) ≤
      Real.log 2 + X.logHeight β₁ + X.logHeight β₂ := by linarith
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [sharpGap1Threshold_def] at hthresh
  have hthresh_mul : -2 * ε * Real.log A + (2 * X.logHeight (2 : K) + Real.log 4 -
      4 * Real.log A) ≤ ε * X.logHeight β₁ := by
    have h := mul_le_mul_of_nonneg_left hthresh hε.le
    rw [mul_add, mul_div_cancel₀ _ hε.ne'] at h
    linarith
  rw [le_div_iff₀ hpos]
  linarith

/-- Variant of `logHeight_div_ge_one_add_half_eps` assuming `AEMeasurable θ (X.measure.restrict S)`
and the `lintegral` lower bound
`ENNReal.ofReal (2 + ε) ≤ ∫⁻ ω in S, ENNReal.ofReal (θ ω) ∂X.measure`, deducing `IntegrableOn`
via `integrableOn_of_isApproxSol`. -/
theorem logHeight_div_ge_one_add_half_eps_of_lintegral (X : AdelicCurve K Ω) [X.IsProper]
    [X.IsNormalized] {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_meas : AEMeasurable θ (X.measure.restrict S)) (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω)
    (hθ_ge : ENNReal.ofReal (2 + ε) ≤ ∫⁻ ω in S, ENNReal.ofReal (θ ω) ∂X.measure) {β₁ β₂ : K}
    (hβ₁ : IsApproxSol X α A S θ β₁) (hβ₂ : IsApproxSol X α A S θ β₂) (hne : β₁ ≠ β₂)
    (h12 : X.logHeight β₁ ≤ X.logHeight β₂) (hpos : 0 < X.logHeight β₁)
    (hthresh : sharpGap1Threshold X A ε ≤ X.logHeight β₁) :
    1 + ε / 2 ≤ X.logHeight β₂ / X.logHeight β₁ := by
  have hlog₁ : 0 < Real.log A + X.logHeight β₁ :=
    pos_log_add_logHeight_of_sharpGap1Threshold X hε hpos hthresh
  have hlog₂ : 0 < Real.log A + X.logHeight β₂ := by linarith
  let i₀ : Fin n := ⟨0, hn⟩
  have hθ_int : IntegrableOn θ S X.measure := by
    by_cases hβ₁i : β₁ = α i₀
    · have hβ₂i : β₂ ≠ α i₀ := fun h ↦ hne (hβ₁i.trans h.symm)
      exact integrableOn_of_isApproxSol X hA hS hθ_meas hθ_nn hβ₂ hlog₂ ⟨i₀, hβ₂i⟩
    · exact integrableOn_of_isApproxSol X hA hS hθ_meas hθ_nn hβ₁ hlog₁ ⟨i₀, hβ₁i⟩
  have hnn_ae : ∀ᵐ ω ∂(X.measure.restrict S), 0 ≤ θ ω :=
    (ae_restrict_iff' hS).mpr (ae_of_all X.measure hθ_nn)
  have hlint_eq : ENNReal.ofReal (∫ ω in S, θ ω ∂X.measure) =
      ∫⁻ ω in S, ENNReal.ofReal (θ ω) ∂X.measure :=
    ofReal_integral_eq_lintegral_ofReal hθ_int hnn_ae
  have hθ_int_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure := by
    rw [← hlint_eq] at hθ_ge
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hS hθ_nn)).mp hθ_ge
  exact logHeight_div_ge_one_add_half_eps X hn hA hε hS hθ_nn hθ_int_ge hβ₁ hβ₂ hne h12 hpos
    hthresh

/-- When `X` is normalized, `0 < ε`, and `Real.log 2 ≤ Real.log A`, the sharp gap threshold
`sharpGap1Threshold X A ε` is strictly negative. -/
theorem sharpGap1Threshold_neg_of_log_two_le_log (X : AdelicCurve K Ω) [hN : X.IsNormalized]
    {A ε : ℝ} (hε : 0 < ε) (hA2 : Real.log 2 ≤ Real.log A) :
    sharpGap1Threshold X A ε < 0 := by
  have hh2 : X.logHeight (2 : K) ≤ Real.log 2 := hN.logHeight_two_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hnum : 2 * X.logHeight (2 : K) + Real.log 4 - 4 * Real.log A ≤ 0 := by linarith
  have hdiv : (2 * X.logHeight (2 : K) + Real.log 4 - 4 * Real.log A) / ε ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hε.le
  rw [sharpGap1Threshold_def]
  linarith

/-- Corollary of the first gap principle when `X` is normalized and `Real.log 2 ≤ Real.log A`:
any distinct solutions `β₁ ≠ β₂` with `Real.log A ≤ X.logHeight β₁ ≤ X.logHeight β₂` satisfy
`0 < X.logHeight β₁` and `sharpGap1Threshold X A ε ≤ X.logHeight β₁` automatically, hence
`1 + ε / 2 ≤ X.logHeight β₂ / X.logHeight β₁`. -/
theorem logHeight_div_ge_of_log_two_le_log (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hA2 : Real.log 2 ≤ Real.log A) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) {β₁ β₂ : K}
    (hβ₁ : IsApproxSol X α A S θ β₁) (hβ₂ : IsApproxSol X α A S θ β₂) (hne : β₁ ≠ β₂)
    (h12 : X.logHeight β₁ ≤ X.logHeight β₂) (hlogA_le : Real.log A ≤ X.logHeight β₁) :
    1 + ε / 2 ≤ X.logHeight β₂ / X.logHeight β₁ := by
  have hpos : 0 < X.logHeight β₁ := (Real.log_pos one_lt_two).trans_le (hA2.trans hlogA_le)
  have hthresh : sharpGap1Threshold X A ε ≤ X.logHeight β₁ :=
    (sharpGap1Threshold_neg_of_log_two_le_log X hε hA2).le.trans hpos.le
  exact logHeight_div_ge_one_add_half_eps X hn hA hε hS hθ_nn hθ_ge hβ₁ hβ₂ hne h12 hpos hthresh

/-- **Injectivity of logarithmic height on large solutions**: on
`{β : K | IsApproxSol X α A S θ β ∧ 0 < X.logHeight β ∧ sharpGap1Threshold X A ε ≤ X.logHeight β}`,
the map `X.logHeight` is injective. -/
theorem logHeight_injOn_of_gap1 (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized] {n : ℕ}
    (hn : 1 ≤ n) {α : Fin n → K} {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) {S : Set Ω}
    (hS : MeasurableSet S) {θ : Ω → ℝ} (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω)
    (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) :
    Set.InjOn X.logHeight
      {β : K | IsApproxSol X α A S θ β ∧ 0 < X.logHeight β ∧
        sharpGap1Threshold X A ε ≤ X.logHeight β} := by
  rintro β₁ ⟨hβ₁, hpos₁, hthresh₁⟩ β₂ ⟨hβ₂, _, _⟩ h_eq
  by_contra hne
  have hdiv := logHeight_div_ge_one_add_half_eps X hn hA hε hS hθ_nn hθ_ge hβ₁ hβ₂ hne
    h_eq.le hpos₁ hthresh₁
  rw [← h_eq, div_self hpos₁.ne'] at hdiv
  linarith

/-- When `X` is normalized and `Real.log 2 ≤ Real.log A`, `X.logHeight` is injective on
`bigApproxSolSet X α A S θ (Real.log A)`. -/
theorem logHeight_injOn_of_log_two_le_log (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {n : ℕ} (hn : 1 ≤ n) {α : Fin n → K} {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hA2 : Real.log 2 ≤ Real.log A) {S : Set Ω} (hS : MeasurableSet S) {θ : Ω → ℝ}
    (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω) (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) :
    Set.InjOn X.logHeight (bigApproxSolSet X α A S θ (Real.log A)) := by
  refine (logHeight_injOn_of_gap1 X hn hA hε hS hθ_nn hθ_ge (α := α)).mono fun β hβ ↦ ?_
  rw [mem_bigApproxSolSet_iff] at hβ
  have hpos : 0 < X.logHeight β := (Real.log_pos one_lt_two).trans_le (hA2.trans hβ.2)
  have hthresh : sharpGap1Threshold X A ε ≤ X.logHeight β :=
    (sharpGap1Threshold_neg_of_log_two_le_log X hε hA2).le.trans hpos.le
  exact ⟨hβ.1, hpos, hthresh⟩

/-- Characterization of when the sharp gap threshold is nonpositive: for `0 < ε`,
`sharpGap1Threshold X A ε ≤ 0` if and only if
`(2 * X.logHeight (2 : K) + Real.log 4) / (2 * ε + 4) ≤ Real.log A`. -/
theorem sharpGap1Threshold_nonpos_iff (X : AdelicCurve K Ω) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    sharpGap1Threshold X A ε ≤ 0 ↔
      (2 * X.logHeight (2 : K) + Real.log 4) / (2 * ε + 4) ≤ Real.log A := by
  have h2ε4 : 0 < 2 * ε + 4 := by linarith
  rw [sharpGap1Threshold_def, div_le_iff₀ h2ε4]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hε.le
    rw [mul_zero, mul_add, mul_div_cancel₀ _ hε.ne'] at hmul
    linarith
  · intro h
    have hnum : -2 * ε * Real.log A + (2 * X.logHeight (2 : K) + Real.log 4 - 4 * Real.log A) ≤
        0 := by linarith
    have hdiv : (-2 * ε * Real.log A + (2 * X.logHeight (2 : K) + Real.log 4 - 4 * Real.log A)) /
        ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hε.le
    have hrewrite : -2 * Real.log A + (2 * X.logHeight (2 : K) + Real.log 4 - 4 * Real.log A) / ε =
        (-2 * ε * Real.log A + (2 * X.logHeight (2 : K) + Real.log 4 - 4 * Real.log A)) / ε := by
      field_simp [hε.ne']
    rw [hrewrite]
    exact hdiv

/-- When `(2 * X.logHeight (2 : K) + Real.log 4) / (2 * ε + 4) ≤ Real.log A`, the sharp threshold
`sharpGap1Threshold X A ε` is nonpositive, so every pair of distinct solutions with
`0 < X.logHeight β₁ ≤ X.logHeight β₂` satisfies
`1 + ε / 2 ≤ X.logHeight β₂ / X.logHeight β₁`. -/
theorem logHeight_div_ge_of_large_A (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized] {n : ℕ}
    (hn : 1 ≤ n) {α : Fin n → K} {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (hA_large : (2 * X.logHeight (2 : K) + Real.log 4) / (2 * ε + 4) ≤ Real.log A) {S : Set Ω}
    (hS : MeasurableSet S) {θ : Ω → ℝ} (hθ_nn : ∀ ω ∈ S, 0 ≤ θ ω)
    (hθ_ge : 2 + ε ≤ ∫ ω in S, θ ω ∂X.measure) {β₁ β₂ : K} (hβ₁ : IsApproxSol X α A S θ β₁)
    (hβ₂ : IsApproxSol X α A S θ β₂) (hne : β₁ ≠ β₂) (h12 : X.logHeight β₁ ≤ X.logHeight β₂)
    (hpos : 0 < X.logHeight β₁) :
    1 + ε / 2 ≤ X.logHeight β₂ / X.logHeight β₁ := by
  have hthresh : sharpGap1Threshold X A ε ≤ X.logHeight β₁ :=
    ((sharpGap1Threshold_nonpos_iff X A hε).mpr hA_large).trans hpos.le
  exact logHeight_div_ge_one_add_half_eps X hn hA hε hS hθ_nn hθ_ge hβ₁ hβ₂ hne h12 hpos hthresh

end FirstGapPrinciple

end Papers.arxiv_2308_02998
