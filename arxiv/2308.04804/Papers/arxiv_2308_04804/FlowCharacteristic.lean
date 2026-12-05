

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevgeniia Yevgenieva, Alexander Zuyev,
   Peter Benner, Andreas Seidel-Morgenstern, "Periodic optimal control of a plug flow reactor
   model with an isoperimetric constraint", arXiv:2308.04804v1, https://arxiv.org/abs/2308.04804v1,
   DOI: https://doi.org/10.1007/s10957-024-02439-w. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04804.WeakCharacteristic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Cumulative Flow Coordinate, Characteristic Solution, and Periodicity for Time-Varying PFR

Develops the cumulative flow-rate coordinate `V(t) = ∫ ξ in 0..t, v ξ` (`flowIntegral`), its
global order isomorphism `flowOrderIso : ℝ ≃o ℝ`, the characteristic-curve ODE verification, the
closed-form solution `pfrSol2` of the time-varying plug flow reactor model, classical PDE and
weak PDE verification, time-periodicity under periodic controls, and an explicit counterexample
to the reaction-term sign printed in Section `\ref{PFR2}` of `arXiv:2308.04804`.

## Main declarations

* **Cumulative flow coordinate and order isomorphism**: `PlugFlowReactor.flowIntegral`,
  `PlugFlowReactor.flowIntegral_def`, `PlugFlowReactor.flowIntegral_apply`,
  `PlugFlowReactor.flowIntegral_zero`,
  `PlugFlowReactor.locallyIntegrable_of_aestronglyMeasurable_mem_Icc`,
  `PlugFlowReactor.intervalIntegrable_of_aestronglyMeasurable_mem_Icc`,
  `PlugFlowReactor.flowIntegral_sub_eq_intervalIntegral`, `PlugFlowReactor.flowIntegral_sub_bounds`,
  `PlugFlowReactor.strictMono_flowIntegral`, `PlugFlowReactor.tendsto_flowIntegral_atTop`,
  `PlugFlowReactor.tendsto_flowIntegral_atBot`, `PlugFlowReactor.surjective_flowIntegral`,
  `PlugFlowReactor.flowOrderIso`, `PlugFlowReactor.flowOrderIso_def`,
  `PlugFlowReactor.coe_flowOrderIso`, `PlugFlowReactor.flowOrderIso_apply`,
  `PlugFlowReactor.flowOrderIso_symm_eq_invFun`, `PlugFlowReactor.flowOrderIso_strictMono`,
  `PlugFlowReactor.flowOrderIso_sub_bounds`, `PlugFlowReactor.ae_hasDerivAt_flowIntegral`,
  `PlugFlowReactor.hasDerivAt_flowIntegral_of_continuous`.
* **Periodic shifts and residence-time bounds**: `PlugFlowReactor.flowIntegral_add_period`,
  `PlugFlowReactor.flowIntegral_sub_period`, `PlugFlowReactor.flowOrderIso_symm_sub_add_period`,
  `PlugFlowReactor.flowOrderIso_symm_sub_L`, `PlugFlowReactor.flowOrderIso_residence_bounds`,
  `PlugFlowReactor.exists_mem_Icc_neg_flowIntegral_neg_eq`.
* **Time-varying PFR solution, characteristics, PDE, periodicity, and weak formulation**:
  `PlugFlowReactor.pfrSol2`, `PlugFlowReactor.pfrSol2_def`, `PlugFlowReactor.pfrSol2_apply`,
  `PlugFlowReactor.pfrSol2_eq_charShearSol`, `PlugFlowReactor.pfrSol2_one`,
  `PlugFlowReactor.pfrSol2_ne_one`, `PlugFlowReactor.pfrSol2_zero_eq`,
  `PlugFlowReactor.pfrSol2_const_flow`, `PlugFlowReactor.pfrSol2_charCurve_eq`,
  `PlugFlowReactor.charCurves_hasDerivAt`, `PlugFlowReactor.pfrSol2_classical_pde`,
  `PlugFlowReactor.pfrSol2_periodic_in_t`, `PlugFlowReactor.lemma_period`,
  `PlugFlowReactor.pfrSol2_weak_eq_zero`, `PlugFlowReactor.erratum_section3_weak_sign_disproof`.

## Source correspondence

Formalizes Section `\ref{PFR2}` of `main.tex` (`arXiv:2308.04804`):
- Characteristic equations `\eqref{char2-1}`–`\eqref{char2-3}`: `charCurves_hasDerivAt`.
- Closed-form solutions `\eqref{solution2}`, `\eqref{solution2*}` and classical PDE `\eqref{eq2}`,
  `\eqref{bound2}`: `pfrSol2`, `pfrSol2_one`, `pfrSol2_ne_one`, `pfrSol2_zero_eq`,
  `pfrSol2_classical_pde`.
- Lemma `\ref{lemma_period}`: `pfrSol2_periodic_in_t`, `lemma_period`.
- Weak formulation (`L395–399`): sign-corrected `pfrSol2_weak_eq_zero` and counterexample
  `erratum_section3_weak_sign_disproof`.

-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2308_04804.PlugFlowReactor

/-! ### 1. Cumulative Flow Integral `V(t)` and Global Order Equivalence `ℝ ≃o ℝ` -/

section FlowIntegral

/-- Cumulative flow-rate integral `V(t) = ∫ ξ in 0..t, v ξ`. -/
noncomputable def flowIntegral (v : ℝ → ℝ) (t : ℝ) : ℝ := ∫ ξ in (0 : ℝ)..t, v ξ

lemma flowIntegral_def (v : ℝ → ℝ) (t : ℝ) : flowIntegral v t = ∫ ξ in (0 : ℝ)..t, v ξ := rfl

@[simp, grind =]
lemma flowIntegral_apply (v : ℝ → ℝ) (t : ℝ) : flowIntegral v t = ∫ ξ in (0 : ℝ)..t, v ξ := rfl

lemma flowIntegral_zero (v : ℝ → ℝ) : flowIntegral v 0 = 0 := by simp [flowIntegral_apply]

/-- An a.e. strongly measurable function bounded a.e. in `[vMin, vMax]` is locally integrable on
`ℝ`. -/
theorem locallyIntegrable_of_aestronglyMeasurable_mem_Icc {v : ℝ → ℝ} {vMin vMax : ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    LocallyIntegrable v volume := by
  refine (locallyIntegrable_const (max |vMin| |vMax|)).mono hv_meas ?_
  filter_upwards [hv_bounds] with t ht
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le]
  exact ⟨(neg_le_neg (le_max_left |vMin| |vMax|)).trans ((neg_abs_le vMin).trans ht.1),
    ht.2.trans ((le_abs_self vMax).trans (le_max_right |vMin| |vMax|))⟩

/-- An a.e. strongly measurable function bounded a.e. in `[vMin, vMax]` is interval integrable on
every real interval. -/
lemma intervalIntegrable_of_aestronglyMeasurable_mem_Icc {v : ℝ → ℝ} {vMin vMax : ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax)
    (a b : ℝ) : IntervalIntegrable v volume a b :=
  ((locallyIntegrable_of_aestronglyMeasurable_mem_Icc hv_meas hv_bounds).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

lemma flowIntegral_sub_eq_intervalIntegral {v : ℝ → ℝ} {vMin vMax : ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax)
    (s t : ℝ) : flowIntegral v t - flowIntegral v s = ∫ ξ in s..t, v ξ := by
  have hint := intervalIntegrable_of_aestronglyMeasurable_mem_Icc hv_meas hv_bounds
  simp only [flowIntegral_apply]
  exact intervalIntegral.integral_interval_sub_left (hint 0 t) (hint 0 s)

/-- Bi-Lipschitz increment bounds for `flowIntegral v`: for `s ≤ t`,
`vMin * (t - s) ≤ V t - V s ≤ vMax * (t - s)`. -/
theorem flowIntegral_sub_bounds {v : ℝ → ℝ} {vMin vMax : ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax)
    {s t : ℝ} (hst : s ≤ t) :
    vMin * (t - s) ≤ flowIntegral v t - flowIntegral v s ∧
      flowIntegral v t - flowIntegral v s ≤ vMax * (t - s) := by
  have hint := intervalIntegrable_of_aestronglyMeasurable_mem_Icc hv_meas hv_bounds s t
  rw [flowIntegral_sub_eq_intervalIntegral hv_meas hv_bounds s t]
  have hlo : ∫ _ in s..t, vMin ≤ ∫ ξ in s..t, v ξ := by
    refine intervalIntegral.integral_mono_ae hst intervalIntegrable_const hint ?_
    filter_upwards [hv_bounds] with ξ hξ; exact hξ.1
  have hhi : ∫ ξ in s..t, v ξ ≤ ∫ _ in s..t, vMax := by
    refine intervalIntegral.integral_mono_ae hst hint intervalIntegrable_const ?_
    filter_upwards [hv_bounds] with ξ hξ; exact hξ.2
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Positivity of `vMin` makes `flowIntegral v` strictly increasing on `ℝ`. -/
theorem strictMono_flowIntegral {v : ℝ → ℝ} {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    StrictMono (flowIntegral v) := fun s t hst ↦ by
  have hb := (flowIntegral_sub_bounds hv_meas hv_bounds hst.le).1
  have hpos : 0 < vMin * (t - s) := mul_pos hvMin (sub_pos.2 hst)
  linarith

theorem tendsto_flowIntegral_atTop {v : ℝ → ℝ} {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    Tendsto (flowIntegral v) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hvMin)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hb := (flowIntegral_sub_bounds hv_meas hv_bounds ht).1
  rwa [flowIntegral_zero, sub_zero, sub_zero] at hb

theorem tendsto_flowIntegral_atBot {v : ℝ → ℝ} {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    Tendsto (flowIntegral v) atBot atBot := by
  refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot hvMin)
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  have hb := (flowIntegral_sub_bounds hv_meas hv_bounds ht).1
  dsimp; rw [flowIntegral_zero, zero_sub, zero_sub, flowIntegral_apply v t] at hb; linarith

private lemma continuous_flowIntegral {v : ℝ → ℝ} {vMin vMax : ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    Continuous (flowIntegral v) := by
  rw [show flowIntegral v = fun t ↦ ∫ ξ in (0 : ℝ)..t, v ξ from funext (flowIntegral_apply v)]
  exact intervalIntegral.continuous_primitive
    (intervalIntegrable_of_aestronglyMeasurable_mem_Icc hv_meas hv_bounds) 0

theorem surjective_flowIntegral {v : ℝ → ℝ} {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    Function.Surjective (flowIntegral v) := by
  intro y
  obtain ⟨a, ha⟩ := (tendsto_atBot.1 (tendsto_flowIntegral_atBot hvMin hv_meas hv_bounds) y).exists
  obtain ⟨b, hb⟩ := (tendsto_atTop.1 (tendsto_flowIntegral_atTop hvMin hv_meas hv_bounds) y).exists
  exact mem_range_of_exists_le_of_exists_ge (continuous_flowIntegral hv_meas hv_bounds)
    ⟨a, ha⟩ ⟨b, hb⟩

/-- Global order isomorphism `ℝ ≃o ℝ` induced by the cumulative flow integral `flowIntegral v`. -/
noncomputable def flowOrderIso (v : ℝ → ℝ) {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) : ℝ ≃o ℝ :=
  (strictMono_flowIntegral hvMin hv_meas hv_bounds).orderIsoOfSurjective (flowIntegral v)
    (surjective_flowIntegral hvMin hv_meas hv_bounds)

lemma flowOrderIso_def (v : ℝ → ℝ) {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    flowOrderIso v hvMin hv_meas hv_bounds =
      (strictMono_flowIntegral hvMin hv_meas hv_bounds).orderIsoOfSurjective (flowIntegral v)
        (surjective_flowIntegral hvMin hv_meas hv_bounds) := rfl

@[simp, grind =]
lemma coe_flowOrderIso (v : ℝ → ℝ) {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    ((flowOrderIso v hvMin hv_meas hv_bounds : ℝ ≃o ℝ) : ℝ → ℝ) = flowIntegral v :=
  StrictMono.coe_orderIsoOfSurjective (flowIntegral v)
    (strictMono_flowIntegral hvMin hv_meas hv_bounds)
    (surjective_flowIntegral hvMin hv_meas hv_bounds)

lemma flowOrderIso_apply (v : ℝ → ℝ) {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) (t : ℝ) :
    flowOrderIso v hvMin hv_meas hv_bounds t = flowIntegral v t := by simp

lemma flowOrderIso_symm_eq_invFun (v : ℝ → ℝ) {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    ((flowOrderIso v hvMin hv_meas hv_bounds).symm : ℝ → ℝ) = Function.invFun (flowIntegral v) := by
  ext u; let V := flowOrderIso v hvMin hv_meas hv_bounds
  have happ : flowIntegral v (Function.invFun (flowIntegral v) u) = u :=
    Function.rightInverse_invFun (surjective_flowIntegral hvMin hv_meas hv_bounds) u
  calc V.symm u = V.symm (flowIntegral v (Function.invFun (flowIntegral v) u)) := by rw [happ]
    _ = V.symm (V (Function.invFun (flowIntegral v) u)) := by simp [V]
    _ = Function.invFun (flowIntegral v) u := V.symm_apply_apply _

lemma flowOrderIso_strictMono (v : ℝ → ℝ) {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    StrictMono (flowOrderIso v hvMin hv_meas hv_bounds) :=
  (flowOrderIso v hvMin hv_meas hv_bounds).strictMono

lemma flowOrderIso_sub_bounds (v : ℝ → ℝ) {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax)
    {s t : ℝ} (hst : s ≤ t) :
    vMin * (t - s) ≤
        flowOrderIso v hvMin hv_meas hv_bounds t - flowOrderIso v hvMin hv_meas hv_bounds s ∧
      flowOrderIso v hvMin hv_meas hv_bounds t - flowOrderIso v hvMin hv_meas hv_bounds s ≤
        vMax * (t - s) := by
  simp only [coe_flowOrderIso]; exact flowIntegral_sub_bounds hv_meas hv_bounds hst

/-- Lebesgue differentiation theorem for `flowIntegral v`: `V'(t) = v(t)` for a.e. `t : ℝ`. -/
theorem ae_hasDerivAt_flowIntegral {v : ℝ → ℝ} {vMin vMax : ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    ∀ᵐ t, HasDerivAt (flowIntegral v) (v t) t := by
  have hloc := locallyIntegrable_of_aestronglyMeasurable_mem_Icc hv_meas hv_bounds
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with t ht
  simpa only [show (fun x ↦ ∫ ξ in (0 : ℝ)..x, v ξ) = flowIntegral v from
    funext fun x ↦ (flowIntegral_apply v x).symm] using ht 0

/-- Everywhere differentiability of `flowIntegral v` when `v` is continuous. -/
theorem hasDerivAt_flowIntegral_of_continuous {v : ℝ → ℝ} (hv_cont : Continuous v) (t : ℝ) :
    HasDerivAt (flowIntegral v) (v t) t := by
  rw [← show (fun x ↦ ∫ ξ in (0 : ℝ)..x, v ξ) = flowIntegral v from
    funext fun x ↦ (flowIntegral_apply v x).symm]
  exact intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 t)
    (hv_cont.stronglyMeasurable.stronglyMeasurableAtFilter) hv_cont.continuousAt

private lemma ae_hasDerivAt_flowOrderIso {v : ℝ → ℝ} {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    ∀ᵐ t, HasDerivAt (flowOrderIso v hvMin hv_meas hv_bounds) (v t) t := by
  simpa only [coe_flowOrderIso] using ae_hasDerivAt_flowIntegral hv_meas hv_bounds

end FlowIntegral

/-! ### 2. Periodic Shift and Residence-Time Identities -/

section PeriodicFlow

/-- Shifting by one period `τ` adds `V(τ)` to `V(t)`. -/
theorem flowIntegral_add_period {v : ℝ → ℝ} {vMin vMax τ : ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax)
    (hv_per : Function.Periodic v τ) (t : ℝ) :
    flowIntegral v (t + τ) = flowIntegral v t + flowIntegral v τ := by
  have hsub := flowIntegral_sub_eq_intervalIntegral hv_meas hv_bounds t (t + τ)
  have hper_int : ∫ ξ in t..t + τ, v ξ = ∫ ξ in (0 : ℝ)..0 + τ, v ξ :=
    hv_per.intervalIntegral_add_eq t 0
  rw [zero_add, ← flowIntegral_apply v τ] at hper_int
  linarith

/-- Shifting backwards by one period `τ` subtracts `V(τ)` from `V(t)`. -/
theorem flowIntegral_sub_period {v : ℝ → ℝ} {vMin vMax τ : ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax)
    (hv_per : Function.Periodic v τ) (t : ℝ) :
    flowIntegral v (t - τ) = flowIntegral v t - flowIntegral v τ := by
  have hadd := flowIntegral_add_period hv_meas hv_bounds hv_per (t - τ)
  rw [sub_add_cancel] at hadd; linarith

/-- Characteristic-origin shift identity: `V⁻¹(V(t + τ) - x) = V⁻¹(V(t) - x) + τ` for all
`x, t ∈ ℝ`. -/
theorem flowOrderIso_symm_sub_add_period {v : ℝ → ℝ} {vMin vMax τ : ℝ}
    (hvMin : 0 < vMin) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) (hv_per : Function.Periodic v τ) (x t : ℝ) :
    (flowOrderIso v hvMin hv_meas hv_bounds).symm
        (flowOrderIso v hvMin hv_meas hv_bounds (t + τ) - x) =
      (flowOrderIso v hvMin hv_meas hv_bounds).symm
        (flowOrderIso v hvMin hv_meas hv_bounds t - x) + τ := by
  let V := flowOrderIso v hvMin hv_meas hv_bounds
  apply V.injective
  rw [V.apply_symm_apply]; dsimp only [V]; simp only [coe_flowOrderIso]
  rw [flowIntegral_add_period hv_meas hv_bounds hv_per t,
    flowIntegral_add_period hv_meas hv_bounds hv_per]
  have happ : flowIntegral v (V.symm (flowIntegral v t - x)) = flowIntegral v t - x := by
    have h := V.apply_symm_apply (flowIntegral v t - x); dsimp only [V] at h
    rwa [coe_flowOrderIso] at h
  rw [happ]; ring

/-- Under the residence-time condition `∫₀^τ v = L`, `V⁻¹(V(t) - L) = t - τ`. -/
theorem flowOrderIso_symm_sub_L {v : ℝ → ℝ} {vMin vMax τ L : ℝ}
    (hvMin : 0 < vMin) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) (hv_per : Function.Periodic v τ)
    (hv_int : ∫ ξ in (0 : ℝ)..τ, v ξ = L) (t : ℝ) :
    (flowOrderIso v hvMin hv_meas hv_bounds).symm
        (flowOrderIso v hvMin hv_meas hv_bounds t - L) = t - τ := by
  let V := flowOrderIso v hvMin hv_meas hv_bounds
  apply V.injective; rw [V.apply_symm_apply]; dsimp only [V]; simp only [coe_flowOrderIso]
  rw [flowIntegral_sub_period hv_meas hv_bounds hv_per t, flowIntegral_apply v τ, hv_int]

/-- Residence-time bounds on `[0, L] × ℝ`: under `∫₀^τ v = L`, `0 ≤ t - V⁻¹(V(t) - x) ≤ τ`. -/
theorem flowOrderIso_residence_bounds {v : ℝ → ℝ} {vMin vMax τ L : ℝ}
    (hvMin : 0 < vMin) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) (hv_per : Function.Periodic v τ)
    (hv_int : ∫ ξ in (0 : ℝ)..τ, v ξ = L) {x : ℝ} (hx : x ∈ Icc 0 L) (t : ℝ) :
    0 ≤ t - (flowOrderIso v hvMin hv_meas hv_bounds).symm
        (flowOrderIso v hvMin hv_meas hv_bounds t - x) ∧
      t - (flowOrderIso v hvMin hv_meas hv_bounds).symm
        (flowOrderIso v hvMin hv_meas hv_bounds t - x) ≤ τ := by
  let V := flowOrderIso v hvMin hv_meas hv_bounds
  have hle : V.symm (V t - x) ≤ t := by
    have h : V.symm (V t - x) ≤ V.symm (V t) := V.symm.monotone (sub_le_self (V t) hx.1)
    rwa [V.symm_apply_apply] at h
  have hge : t - τ ≤ V.symm (V t - x) := by
    rw [← flowOrderIso_symm_sub_L hvMin hv_meas hv_bounds hv_per hv_int t]
    exact V.symm.monotone (sub_le_sub_left hx.2 (V t))
  exact ⟨sub_nonneg.2 hle, by linarith⟩

/-- For every `x ∈ [0, L]` under `∫₀^τ v = L`, there exists `s ∈ [0, τ]` with `x = -V(-s)`. -/
theorem exists_mem_Icc_neg_flowIntegral_neg_eq {v : ℝ → ℝ} {vMin vMax τ L : ℝ}
    (hvMin : 0 < vMin) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) (hv_per : Function.Periodic v τ)
    (hv_int : ∫ ξ in (0 : ℝ)..τ, v ξ = L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    ∃ s ∈ Icc 0 τ, x = -(flowIntegral v (-s)) := by
  let V := flowOrderIso v hvMin hv_meas hv_bounds
  refine ⟨-(V.symm (-x)), ⟨?_, ?_⟩, ?_⟩
  · have hle : V.symm (-x) ≤ 0 := V.symm_apply_le.2 (by
      dsimp only [V]; rw [coe_flowOrderIso, flowIntegral_zero]; linarith [hx.1])
    linarith
  · have hge : -τ ≤ V.symm (-x) := V.le_symm_apply.2 (by
      dsimp only [V]; rw [coe_flowOrderIso, ← zero_sub τ,
        flowIntegral_sub_period hv_meas hv_bounds hv_per 0, flowIntegral_zero, zero_sub,
        flowIntegral_apply v τ, hv_int]; linarith [hx.2])
    linarith
  · rw [neg_neg]
    have happ := V.apply_symm_apply (-x); dsimp only [V] at happ
    rw [coe_flowOrderIso] at happ; rw [happ, neg_neg]

end PeriodicFlow

/-! ### 3. Time-Varying Characteristic Solution `pfrSol2` and Classical PDE Verification -/

section CharacteristicAndClassicalPDE

/-- Closed-form method-of-characteristics solution `C_A(x, t)` of the time-varying plug flow
reactor along the cumulative flow coordinate `V(t) = ∫₀^t v(ξ) dξ`, defined via `charShearSol`
on `(flowIntegral v, Function.invFun (flowIntegral v))`. -/
noncomputable def pfrSol2 (v : ℝ → ℝ) (k n : ℝ) (c₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  charShearSol (flowIntegral v) (Function.invFun (flowIntegral v)) k n c₀ x t

lemma pfrSol2_def (v : ℝ → ℝ) (k n : ℝ) (c₀ : ℝ → ℝ) (x t : ℝ) : pfrSol2 v k n c₀ x t =
    charShearSol (flowIntegral v) (Function.invFun (flowIntegral v)) k n c₀ x t := rfl

@[simp, grind =]
lemma pfrSol2_apply (v : ℝ → ℝ) (k n : ℝ) (c₀ : ℝ → ℝ) (x t : ℝ) : pfrSol2 v k n c₀ x t =
    charShearSol (flowIntegral v) (Function.invFun (flowIntegral v)) k n c₀ x t := rfl

lemma pfrSol2_eq_charShearSol (v : ℝ → ℝ) {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ s, v s ∈ Icc vMin vMax)
    (k n : ℝ) (c₀ : ℝ → ℝ) (x t : ℝ) : pfrSol2 v k n c₀ x t =
    charShearSol (flowOrderIso v hvMin hv_meas hv_bounds)
      (flowOrderIso v hvMin hv_meas hv_bounds).symm k n c₀ x t := by
  rw [pfrSol2_def, coe_flowOrderIso, flowOrderIso_symm_eq_invFun]

lemma pfrSol2_one (v : ℝ → ℝ) (k : ℝ) (c₀ : ℝ → ℝ) (x t : ℝ) : pfrSol2 v k 1 c₀ x t =
    c₀ (Function.invFun (flowIntegral v) (flowIntegral v t - x)) *
      Real.exp (-k * (t - Function.invFun (flowIntegral v) (flowIntegral v t - x))) := by
  simp [pfrSol2_apply, charShearSol_apply]

lemma pfrSol2_ne_one (v : ℝ → ℝ) (k : ℝ) {n : ℝ} (hn : n ≠ 1) (c₀ : ℝ → ℝ) (x t : ℝ) :
    pfrSol2 v k n c₀ x t = (c₀ (Function.invFun (flowIntegral v) (flowIntegral v t - x)) ^
      (-(n - 1)) + k * (n - 1) * (t - Function.invFun (flowIntegral v) (flowIntegral v t - x))) ^
      (-((n - 1)⁻¹)) := by simp [pfrSol2_apply, charShearSol_apply, hn]

/-- Inlet boundary identity at `x = 0`: `pfrSol2 v k n c₀ 0 t = c₀ t` when `v` is a.e.
measurable and a.e. bounded in `[vMin, vMax]` with `0 < vMin`, and either `0 < c₀ t` or
`n = 1`. -/
lemma pfrSol2_zero_eq (v : ℝ → ℝ) {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ s, v s ∈ Icc vMin vMax)
    (k n : ℝ) (c₀ : ℝ → ℝ) (t : ℝ) (hc : 0 < c₀ t ∨ n = 1) :
    pfrSol2 v k n c₀ 0 t = c₀ t := by
  have hinv : Function.invFun (flowIntegral v) (flowIntegral v t) = t :=
    Function.leftInverse_invFun (strictMono_flowIntegral hvMin hv_meas hv_bounds).injective t
  by_cases hn : n = 1
  · subst hn; rw [pfrSol2_one, sub_zero, hinv, sub_self, mul_zero, Real.exp_zero, mul_one]
  · have hcpos : 0 < c₀ t := hc.resolve_right hn
    rw [pfrSol2_ne_one v k hn, sub_zero, hinv, sub_self, mul_zero, add_zero,
      ← Real.rpow_mul hcpos.le, neg_mul_neg, mul_inv_cancel₀ (sub_ne_zero.2 hn), Real.rpow_one]

/-- Specialization to constant positive flow `v ≡ v₀` recovers `pfrSol1`. -/
lemma pfrSol2_const_flow {v₀ k n : ℝ} (hv₀ : 0 < v₀) (c₀ : ℝ → ℝ) (x t : ℝ) :
    pfrSol2 (fun _ ↦ v₀) k n c₀ x t = pfrSol1 v₀ k n c₀ x t := by
  have hV : flowIntegral (fun _ ↦ v₀) = fun s ↦ v₀ * s := by
    ext s; simp [flowIntegral_apply, intervalIntegral.integral_const, mul_comm]
  have hinv : Function.invFun (fun s ↦ v₀ * s) = fun u ↦ u / v₀ := by
    ext u
    have hinj : Function.Injective (fun s : ℝ ↦ v₀ * s) :=
      fun a b h ↦ mul_left_cancel₀ hv₀.ne' h
    calc Function.invFun (fun s ↦ v₀ * s) u
        = Function.invFun (fun s ↦ v₀ * s) (v₀ * (u / v₀)) := by rw [mul_div_cancel₀ _ hv₀.ne']
      _ = u / v₀ := Function.leftInverse_invFun hinj (u / v₀)
  rw [pfrSol2_def, hV, hinv]
  exact charShearSol_const_flow hv₀.ne' c₀ x t

private lemma base_pos_of_nonExtinct {k n cMin τ c r : ℝ}
    (hcMin : 0 < cMin) (hc : cMin ≤ c) (hk : 0 ≤ k) (hr0 : 0 ≤ r) (hrτ : r ≤ τ)
    (hn1 : n ≠ 1) (hne : NonExtinct τ 1 k n cMin) :
    0 < c ^ (-(n - 1)) + k * (n - 1) * r := by
  have hc_pos : 0 < c := hcMin.trans_le hc
  rcases hn1.lt_or_gt with hn_lt | hn_gt
  · have h1n : 0 < 1 - n := sub_pos.2 hn_lt
    rw [nonExtinct_iff, or_iff_right (not_lt.2 hn_lt.le)] at hne
    have hrpow : cMin ^ (1 - n) ≤ c ^ (1 - n) := Real.rpow_le_rpow hcMin.le hc h1n.le
    have hmul : k * (1 - n) * r ≤ k * τ * (1 - n) := by
      have h1 := mul_le_mul_of_nonneg_left hrτ (mul_nonneg hk h1n.le); linarith
    have hdiv1 : k * τ * (1 - n) / 1 = k * τ * (1 - n) := div_one _
    rw [show -(n - 1) = 1 - n by ring, show k * (n - 1) * r = -(k * (1 - n) * r) by ring]
    linarith
  · have h1 : 0 < c ^ (-(n - 1)) := Real.rpow_pos_of_pos hc_pos _
    have h2 : 0 ≤ k * (n - 1) * r := mul_nonneg (mul_nonneg hk (sub_pos.2 hn_gt).le) hr0
    linarith

/-- Characteristic-curve identity `C_A(x(s, r), t(s, r)) = z(s, r)`. -/
lemma pfrSol2_charCurve_eq {v : ℝ → ℝ} {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax)
    (k n : ℝ) (c₀ : ℝ → ℝ) (s r : ℝ) :
    pfrSol2 v k n c₀ (flowIntegral v (s + r) - flowIntegral v r) (s + r) =
      if n = 1 then c₀ r * Real.exp (-k * s)
      else (c₀ r ^ (-(n - 1)) + k * (n - 1) * s) ^ (-((n - 1)⁻¹)) := by
  have hinv : Function.invFun (flowIntegral v) (flowIntegral v r) = r :=
    Function.leftInverse_invFun (strictMono_flowIntegral hvMin hv_meas hv_bounds).injective r
  by_cases hn : n = 1
  · subst hn; rw [pfrSol2_one, sub_sub_cancel, hinv, add_sub_cancel_right]; simp
  · rw [pfrSol2_ne_one v k hn, sub_sub_cancel, hinv, add_sub_cancel_right]; simp [hn]

/-- Characteristic ODE system along `(t(s, r), x(s, r)) = (s + r, V(s + r) - V(r))`: for
continuous `v` bounded in `[vMin, vMax]` (`0 < vMin`), `0 ≤ k`, `0 < cMin ≤ c₀ r`, and either
`n = 1` or `NonExtinct τ 1 k n cMin`, every `s ∈ [0, τ]` satisfies `dt/ds = 1`,
`dx/ds = v(t(s, r))`, and `dz/ds = -k z(s)^n` for `z(u) = pfrSol2 v k n c₀ (x(u, r)) (u + r)`. -/
theorem charCurves_hasDerivAt {v : ℝ → ℝ} {vMin vMax k n cMin τ : ℝ} {c₀ : ℝ → ℝ}
    (hcMin : 0 < cMin) (hvMin : 0 < vMin) (hk : 0 ≤ k)
    (hv_cont : Continuous v) (hv_bounds : ∀ t, v t ∈ Icc vMin vMax)
    (hn : n = 1 ∨ NonExtinct τ 1 k n cMin)
    {s r : ℝ} (hs : s ∈ Icc 0 τ) (hc : cMin ≤ c₀ r) :
    HasDerivAt (fun u ↦ u + r) 1 s ∧
      HasDerivAt (fun u ↦ flowIntegral v (u + r) - flowIntegral v r) (v (s + r)) s ∧
      HasDerivAt (fun u ↦ pfrSol2 v k n c₀ (flowIntegral v (u + r) - flowIntegral v r) (u + r))
        (-k * pfrSol2 v k n c₀ (flowIntegral v (s + r) - flowIntegral v r) (s + r) ^ n) s := by
  have ht : HasDerivAt (fun u ↦ u + r) 1 s := (hasDerivAt_id s).add_const r
  have hx : HasDerivAt (fun u ↦ flowIntegral v (u + r) - flowIntegral v r) (v (s + r)) s :=
    ((hasDerivAt_flowIntegral_of_continuous hv_cont (s + r)).comp_add_const s r).sub_const _
  refine ⟨ht, hx, ?_⟩
  have hv_meas : AEStronglyMeasurable v volume := hv_cont.aestronglyMeasurable
  have hv_ae : ∀ᵐ t, v t ∈ Icc vMin vMax := Eventually.of_forall hv_bounds
  let z : ℝ → ℝ := fun u ↦
    pfrSol2 v k n c₀ (flowIntegral v (u + r) - flowIntegral v r) (u + r)
  change HasDerivAt z (-k * z s ^ n) s
  by_cases hn1 : n = 1
  · have hz_eq : z = fun u ↦ c₀ r * Real.exp (-k * u) := by
      ext u; dsimp only [z]; rw [pfrSol2_charCurve_eq hvMin hv_meas hv_ae]
      simp only [hn1, ↓reduceIte]
    have hlin : HasDerivAt (fun u ↦ -k * u) (-k) s := by
      simpa using (hasDerivAt_id s).const_mul (-k)
    have hfull : HasDerivAt z (c₀ r * (Real.exp (-k * s) * (-k))) s := by
      rw [hz_eq]; exact ((Real.hasDerivAt_exp (-k * s)).comp s hlin).const_mul _
    refine hfull.congr_deriv ?_
    rw [congrFun hz_eq s, hn1, Real.rpow_one]; ring
  · have hbpos := base_pos_of_nonExtinct hcMin hc hk hs.1 hs.2 hn1 (hn.resolve_left hn1)
    have hz_eq : z = fun u ↦ (c₀ r ^ (-(n - 1)) + k * (n - 1) * u) ^ (-((n - 1)⁻¹)) := by
      ext u; dsimp only [z]; rw [pfrSol2_charCurve_eq hvMin hv_meas hv_ae]
      simp only [hn1, ↓reduceIte]
    have hlin : HasDerivAt (fun u ↦ c₀ r ^ (-(n - 1)) + k * (n - 1) * u) (k * (n - 1)) s := by
      simpa using ((hasDerivAt_id s).const_mul (k * (n - 1))).const_add (c₀ r ^ (-(n - 1)))
    have hfull : HasDerivAt z
        (-((n - 1)⁻¹) * (c₀ r ^ (-(n - 1)) + k * (n - 1) * s) ^ (-((n - 1)⁻¹) - 1) *
          (k * (n - 1))) s := by
      rw [hz_eq]
      exact (Real.hasDerivAt_rpow_const (p := -((n - 1)⁻¹)) (Or.inl hbpos.ne')).comp s hlin
    refine hfull.congr_deriv ?_
    have hne1 : n - 1 ≠ 0 := sub_ne_zero.2 hn1
    have hrpow : (c₀ r ^ (-(n - 1)) + k * (n - 1) * s) ^ (-((n - 1)⁻¹) - 1) = z s ^ n := by
      rw [show -((n - 1)⁻¹) - 1 = -((n - 1)⁻¹) * n by field_simp [hne1]; ring,
        Real.rpow_mul hbpos.le, congrFun hz_eq s]
    have hcancel : -((n - 1)⁻¹) * (k * (n - 1)) = -k := by field_simp [hne1]
    rw [hrpow]; linear_combination (z s ^ n) * hcancel

private lemma flowOrderIso_symm_continuous {v : ℝ → ℝ} {vMin vMax : ℝ} (hvMin : 0 < vMin)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) :
    Continuous (flowOrderIso v hvMin hv_meas hv_bounds).symm := by
  let V := flowOrderIso v hvMin hv_meas hv_bounds
  have hlip : LipschitzWith ⟨vMin⁻¹, by positivity⟩ V.symm := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    wlog hu : u₁ ≤ u₂ generalizing u₁ u₂
    · rw [dist_comm, dist_comm u₁ u₂]; exact this u₂ u₁ (le_of_not_ge hu)
    have hs : V.symm u₁ ≤ V.symm u₂ := V.symm.monotone hu
    have hb := (flowOrderIso_sub_bounds v hvMin hv_meas hv_bounds hs).1
    change vMin * (V.symm u₂ - V.symm u₁) ≤ V (V.symm u₂) - V (V.symm u₁) at hb
    rw [V.apply_symm_apply, V.apply_symm_apply] at hb
    rw [Real.dist_eq, ← abs_neg (V.symm u₁ - V.symm u₂), neg_sub,
      abs_of_nonneg (sub_nonneg.2 hs), Real.dist_eq, ← abs_neg (u₁ - u₂), neg_sub,
      abs_of_nonneg (sub_nonneg.2 hu)]
    change V.symm u₂ - V.symm u₁ ≤ vMin⁻¹ * (u₂ - u₁)
    exact (le_inv_mul_iff₀ hvMin).2 hb
  exact hlip.continuous

private lemma charCoords_hasDerivAt {v : ℝ → ℝ} {vMin vMax : ℝ} {c₀ : ℝ → ℝ}
    (hvMin : 0 < vMin) (hv_meas : AEStronglyMeasurable v volume)
    (hv_ae : ∀ᵐ t, v t ∈ Icc vMin vMax)
    (hV_deriv : ∀ t, HasDerivAt (flowOrderIso v hvMin hv_meas hv_ae) (v t) t)
    (hVsymm_deriv : ∀ u, HasDerivAt (flowOrderIso v hvMin hv_meas hv_ae).symm
      ((v ((flowOrderIso v hvMin hv_meas hv_ae).symm u))⁻¹) u)
    (hc₀_diff : Differentiable ℝ c₀) (x t : ℝ) :
    let V := flowOrderIso v hvMin hv_meas hv_ae
    let r : ℝ := V.symm (V t - x)
    let rt : ℝ := (v r)⁻¹ * v t
    let rx : ℝ := (v r)⁻¹ * (-1)
    HasDerivAt (fun t' ↦ V.symm (V t' - x)) rt t ∧
      HasDerivAt (fun x' ↦ V.symm (V t - x')) rx x ∧
      HasDerivAt (fun t' ↦ t' - V.symm (V t' - x)) (1 - rt) t ∧
      HasDerivAt (fun x' ↦ t - V.symm (V t - x')) (-rx) x ∧
      HasDerivAt (fun t' ↦ c₀ (V.symm (V t' - x))) (deriv c₀ r * rt) t ∧
      HasDerivAt (fun x' ↦ c₀ (V.symm (V t - x'))) (deriv c₀ r * rx) x := by
  intro V r rt rx
  have hrt : HasDerivAt (fun t' ↦ V.symm (V t' - x)) rt t := by
    simpa only [Function.comp_def] using (hVsymm_deriv (V t - x)).comp t ((hV_deriv t).sub_const x)
  have hrx : HasDerivAt (fun x' ↦ V.symm (V t - x')) rx x := by
    simpa only [Function.comp_def] using
      (hVsymm_deriv (V t - x)).comp x ((hasDerivAt_id x).const_sub (V t))
  have hst : HasDerivAt (fun t' ↦ t' - V.symm (V t' - x)) (1 - rt) t :=
    (hasDerivAt_id t).fun_sub hrt
  have hsx : HasDerivAt (fun x' ↦ t - V.symm (V t - x')) (-rx) x := by
    simpa only [zero_sub] using hrx.const_sub t
  have hc₀t : HasDerivAt (fun t' ↦ c₀ (V.symm (V t' - x))) (deriv c₀ r * rt) t := by
    simpa only [Function.comp_def] using (hc₀_diff r).hasDerivAt.comp t hrt
  have hc₀x : HasDerivAt (fun x' ↦ c₀ (V.symm (V t - x'))) (deriv c₀ r * rx) x := by
    simpa only [Function.comp_def] using (hc₀_diff r).hasDerivAt.comp x hrx
  exact ⟨hrt, hrx, hst, hsx, hc₀t, hc₀x⟩

private lemma pfrSol2_classical_pde_one {v : ℝ → ℝ} {vMin vMax k : ℝ} {c₀ : ℝ → ℝ}
    (hvMin : 0 < vMin) (hv_meas : AEStronglyMeasurable v volume)
    (hv_ae : ∀ᵐ t, v t ∈ Icc vMin vMax)
    (hV_deriv : ∀ t, HasDerivAt (flowOrderIso v hvMin hv_meas hv_ae) (v t) t)
    (hVsymm_deriv : ∀ u, HasDerivAt (flowOrderIso v hvMin hv_meas hv_ae).symm
      ((v ((flowOrderIso v hvMin hv_meas hv_ae).symm u))⁻¹) u)
    (hc₀_diff : Differentiable ℝ c₀) (x t : ℝ) :
    HasDerivAt (fun s ↦ pfrSol2 v k 1 c₀ x s)
      (deriv (fun s ↦ pfrSol2 v k 1 c₀ x s) t) t ∧
    HasDerivAt (fun y ↦ pfrSol2 v k 1 c₀ y t)
      (deriv (fun y ↦ pfrSol2 v k 1 c₀ y t) x) x ∧
    deriv (fun s ↦ pfrSol2 v k 1 c₀ x s) t +
      v t * deriv (fun y ↦ pfrSol2 v k 1 c₀ y t) x +
      k * pfrSol2 v k 1 c₀ x t ^ (1 : ℝ) = 0 := by
  let V := flowOrderIso v hvMin hv_meas hv_ae
  let r : ℝ := V.symm (V t - x); let s : ℝ := t - r
  let rt : ℝ := (v r)⁻¹ * v t; let rx : ℝ := (v r)⁻¹ * (-1)
  obtain ⟨_, _, hst, hsx, hc₀t, hc₀x⟩ :=
    charCoords_hasDerivAt hvMin hv_meas hv_ae hV_deriv hVsymm_deriv hc₀_diff x t
  have hexp_t : HasDerivAt (fun t' ↦ Real.exp (-k * (t' - V.symm (V t' - x))))
      (Real.exp (-k * s) * (-k * (1 - rt))) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-k * s)).comp t (hst.const_mul (-k))
  have hexp_x : HasDerivAt (fun x' ↦ Real.exp (-k * (t - V.symm (V t - x'))))
      (Real.exp (-k * s) * (-k * (-rx))) x := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-k * s)).comp x (hsx.const_mul (-k))
  have hchar_t : (fun s' ↦ pfrSol2 v k 1 c₀ x s') =
      fun s' ↦ c₀ (V.symm (V s' - x)) * Real.exp (-k * (s' - V.symm (V s' - x))) := by
    ext s'; dsimp only [V]; rw [pfrSol2_eq_charShearSol v hvMin hv_meas hv_ae]
    simp only [charShearSol_apply, ↓reduceIte]
  have hchar_x : (fun y ↦ pfrSol2 v k 1 c₀ y t) =
      fun y ↦ c₀ (V.symm (V t - y)) * Real.exp (-k * (t - V.symm (V t - y))) := by
    ext y; dsimp only [V]; rw [pfrSol2_eq_charShearSol v hvMin hv_meas hv_ae]
    simp only [charShearSol_apply, ↓reduceIte]
  have hdt : HasDerivAt (fun s' ↦ pfrSol2 v k 1 c₀ x s')
      (deriv c₀ r * rt * Real.exp (-k * s) +
        c₀ r * (Real.exp (-k * s) * (-k * (1 - rt)))) t := by
    rw [hchar_t]; exact hc₀t.fun_mul hexp_t
  have hdx : HasDerivAt (fun y ↦ pfrSol2 v k 1 c₀ y t)
      (deriv c₀ r * rx * Real.exp (-k * s) +
        c₀ r * (Real.exp (-k * s) * (-k * (-rx)))) x := by
    rw [hchar_x]; exact hc₀x.fun_mul hexp_x
  refine ⟨by simpa only [hdt.deriv] using hdt, by simpa only [hdx.deriv] using hdx, ?_⟩
  rw [hdt.deriv, hdx.deriv, congrFun hchar_t t, Real.rpow_one]
  have hrt_cancel : rt + v t * rx = 0 := by dsimp [rt, rx]; ring
  have hst_cancel : (1 - rt) + v t * (-rx) = 1 := by dsimp [rt, rx]; ring
  linear_combination (deriv c₀ r * Real.exp (-k * s)) * hrt_cancel +
    (-k * (c₀ r * Real.exp (-k * s))) * hst_cancel

private lemma pfrSol2_classical_pde_ne_one {v : ℝ → ℝ}
    {L vMin vMax k n cMin cMax τ : ℝ} {c₀ : ℝ → ℝ}
    (hcMin : 0 < cMin) (hvMin : 0 < vMin) (hk : 0 ≤ k) (hn1 : n ≠ 1)
    (hv_meas : AEStronglyMeasurable v volume) (hv_ae : ∀ᵐ t, v t ∈ Icc vMin vMax)
    (hv_per : Function.Periodic v τ) (hv_int : ∫ t in (0 : ℝ)..τ, v t = L)
    (hc₀_bounds : ∀ t, c₀ t ∈ Icc cMin cMax) (hne : NonExtinct τ 1 k n cMin)
    (hV_deriv : ∀ t, HasDerivAt (flowOrderIso v hvMin hv_meas hv_ae) (v t) t)
    (hVsymm_deriv : ∀ u, HasDerivAt (flowOrderIso v hvMin hv_meas hv_ae).symm
      ((v ((flowOrderIso v hvMin hv_meas hv_ae).symm u))⁻¹) u)
    (hc₀_diff : Differentiable ℝ c₀) {x : ℝ} (hx : x ∈ Icc 0 L) (t : ℝ) :
    HasDerivAt (fun s ↦ pfrSol2 v k n c₀ x s)
      (deriv (fun s ↦ pfrSol2 v k n c₀ x s) t) t ∧
    HasDerivAt (fun y ↦ pfrSol2 v k n c₀ y t)
      (deriv (fun y ↦ pfrSol2 v k n c₀ y t) x) x ∧
    deriv (fun s ↦ pfrSol2 v k n c₀ x s) t +
      v t * deriv (fun y ↦ pfrSol2 v k n c₀ y t) x +
      k * pfrSol2 v k n c₀ x t ^ n = 0 := by
  let V := flowOrderIso v hvMin hv_meas hv_ae
  let r : ℝ := V.symm (V t - x); let s : ℝ := t - r
  let rt : ℝ := (v r)⁻¹ * v t; let rx : ℝ := (v r)⁻¹ * (-1)
  obtain ⟨_, _, hst, hsx, hc₀t, hc₀x⟩ :=
    charCoords_hasDerivAt hvMin hv_meas hv_ae hV_deriv hVsymm_deriv hc₀_diff x t
  have hres := flowOrderIso_residence_bounds hvMin hv_meas hv_ae hv_per hv_int hx t
  change 0 ≤ s ∧ s ≤ τ at hres
  have hc_pos : 0 < c₀ r := hcMin.trans_le (hc₀_bounds r).1
  let B : ℝ := c₀ r ^ (-(n - 1)) + k * (n - 1) * s
  have hB_pos := base_pos_of_nonExtinct hcMin (hc₀_bounds r).1 hk hres.1 hres.2 hn1 hne
  let Bt_val := -(n - 1) * c₀ r ^ (-(n - 1) - 1) * (deriv c₀ r * rt) + k * (n - 1) * (1 - rt)
  let Bx_val := -(n - 1) * c₀ r ^ (-(n - 1) - 1) * (deriv c₀ r * rx) + k * (n - 1) * (-rx)
  have hBt : HasDerivAt
      (fun t' ↦ c₀ (V.symm (V t' - x)) ^ (-(n - 1)) + k * (n - 1) * (t' - V.symm (V t' - x)))
      Bt_val t := HasDerivAt.fun_add (by simpa only [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := -(n - 1)) (Or.inl hc_pos.ne')).comp t hc₀t)
      (hst.const_mul (k * (n - 1)))
  have hBx : HasDerivAt
      (fun x' ↦ c₀ (V.symm (V t - x')) ^ (-(n - 1)) + k * (n - 1) * (t - V.symm (V t - x')))
      Bx_val x := HasDerivAt.fun_add (by simpa only [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := -(n - 1)) (Or.inl hc_pos.ne')).comp x hc₀x)
      (hsx.const_mul (k * (n - 1)))
  have hchar_t : (fun s' ↦ pfrSol2 v k n c₀ x s') =
      fun s' ↦ (c₀ (V.symm (V s' - x)) ^ (-(n - 1)) +
        k * (n - 1) * (s' - V.symm (V s' - x))) ^ (-((n - 1)⁻¹)) := by
    ext s'; dsimp only [V]; rw [pfrSol2_eq_charShearSol v hvMin hv_meas hv_ae]
    simp only [charShearSol_apply, hn1, ↓reduceIte]
  have hchar_x : (fun y ↦ pfrSol2 v k n c₀ y t) =
      fun y ↦ (c₀ (V.symm (V t - y)) ^ (-(n - 1)) +
        k * (n - 1) * (t - V.symm (V t - y))) ^ (-((n - 1)⁻¹)) := by
    ext y; dsimp only [V]; rw [pfrSol2_eq_charShearSol v hvMin hv_meas hv_ae]
    simp only [charShearSol_apply, hn1, ↓reduceIte]
  have hdt : HasDerivAt (fun s' ↦ pfrSol2 v k n c₀ x s')
      (-((n - 1)⁻¹) * B ^ (-((n - 1)⁻¹) - 1) * Bt_val) t := by
    rw [hchar_t]; simpa only [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := -((n - 1)⁻¹)) (Or.inl hB_pos.ne')).comp t hBt
  have hdx : HasDerivAt (fun y ↦ pfrSol2 v k n c₀ y t)
      (-((n - 1)⁻¹) * B ^ (-((n - 1)⁻¹) - 1) * Bx_val) x := by
    rw [hchar_x]; simpa only [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := -((n - 1)⁻¹)) (Or.inl hB_pos.ne')).comp x hBx
  refine ⟨by simpa only [hdt.deriv] using hdt, by simpa only [hdx.deriv] using hdx, ?_⟩
  rw [hdt.deriv, hdx.deriv]
  have hne1 : n - 1 ≠ 0 := sub_ne_zero.2 hn1
  have hrpow : B ^ (-((n - 1)⁻¹) - 1) = pfrSol2 v k n c₀ x t ^ n := by
    rw [show -((n - 1)⁻¹) - 1 = -((n - 1)⁻¹) * n by field_simp [hne1]; ring,
      Real.rpow_mul hB_pos.le, ← congrFun hchar_t t]
  have hrt_cancel : rt + v t * rx = 0 := by dsimp [rt, rx]; ring
  have hst_cancel : (1 - rt) + v t * (-rx) = 1 := by dsimp [rt, rx]; ring
  have hB_sum : Bt_val + v t * Bx_val = k * (n - 1) := by
    dsimp [Bt_val, Bx_val]
    linear_combination (-(n - 1) * c₀ r ^ (-(n - 1) - 1) * deriv c₀ r) * hrt_cancel +
      (k * (n - 1)) * hst_cancel
  have hcancel : -((n - 1)⁻¹) * (k * (n - 1)) = -k := by field_simp [hne1]
  rw [hrpow]
  linear_combination (-((n - 1)⁻¹) * pfrSol2 v k n c₀ x t ^ n) * hB_sum +
    (pfrSol2 v k n c₀ x t ^ n) * hcancel

/-- Classical PDE verification on `[0, L] × ℝ`: for `C¹` functions `c₀` bounded in
`[cMin, cMax]` and `τ`-periodic `C¹` `v` bounded in `[vMin, vMax]` with `0 < cMin`,
`0 < vMin`, `0 ≤ k`, `∫₀^τ v = L`, and `n = 1 ∨ NonExtinct τ 1 k n cMin`, `pfrSol2 v k n c₀`
is differentiable in `t` and `x` everywhere on `[0, L] × ℝ` and satisfies
`∂_t C_A + v(t) ∂_x C_A + k C_A^n = 0`. -/
theorem pfrSol2_classical_pde {L k n cMin cMax vMin vMax τ : ℝ} {c₀ v : ℝ → ℝ}
    (hcMin : 0 < cMin) (hvMin : 0 < vMin) (hk : 0 ≤ k)
    (hc₀_cd : ContDiff ℝ 1 c₀) (hv_cd : ContDiff ℝ 1 v)
    (hc₀_bounds : ∀ t, c₀ t ∈ Icc cMin cMax) (hv_bounds : ∀ t, v t ∈ Icc vMin vMax)
    (hv_per : Function.Periodic v τ) (hv_int : ∫ t in (0 : ℝ)..τ, v t = L)
    (hn : n = 1 ∨ NonExtinct τ 1 k n cMin) :
    ∀ p ∈ Icc 0 L ×ˢ (univ : Set ℝ),
      HasDerivAt (fun s ↦ pfrSol2 v k n c₀ p.1 s)
        (deriv (fun s ↦ pfrSol2 v k n c₀ p.1 s) p.2) p.2 ∧
      HasDerivAt (fun y ↦ pfrSol2 v k n c₀ y p.2)
        (deriv (fun y ↦ pfrSol2 v k n c₀ y p.2) p.1) p.1 ∧
      deriv (fun s ↦ pfrSol2 v k n c₀ p.1 s) p.2 +
        v p.2 * deriv (fun y ↦ pfrSol2 v k n c₀ y p.2) p.1 +
        k * pfrSol2 v k n c₀ p.1 p.2 ^ n = 0 := by
  have hv_cont : Continuous v := hv_cd.continuous
  have hv_meas : AEStronglyMeasurable v volume := hv_cont.aestronglyMeasurable
  have hv_ae : ∀ᵐ t, v t ∈ Icc vMin vMax := Eventually.of_forall hv_bounds
  have hc₀_diff : Differentiable ℝ c₀ := hc₀_cd.differentiable one_ne_zero
  let V := flowOrderIso v hvMin hv_meas hv_ae
  have hV_deriv : ∀ t, HasDerivAt V (v t) t := fun t ↦ by
    simpa only [V, coe_flowOrderIso] using hasDerivAt_flowIntegral_of_continuous hv_cont t
  have hVsymm_deriv : ∀ u, HasDerivAt V.symm ((v (V.symm u))⁻¹) u := fun u ↦
    (hV_deriv (V.symm u)).of_local_left_inverse
      (flowOrderIso_symm_continuous hvMin hv_meas hv_ae).continuousAt
      (hvMin.trans_le (hv_bounds _).1).ne' (Eventually.of_forall V.apply_symm_apply)
  rintro ⟨x, t⟩ ⟨hx, _⟩
  by_cases hn1 : n = 1
  · subst hn1
    exact pfrSol2_classical_pde_one hvMin hv_meas hv_ae hV_deriv hVsymm_deriv hc₀_diff x t
  · exact pfrSol2_classical_pde_ne_one hcMin hvMin hk hn1 hv_meas hv_ae hv_per hv_int
      hc₀_bounds (hn.resolve_left hn1) hV_deriv hVsymm_deriv hc₀_diff hx t

end CharacteristicAndClassicalPDE

/-! ### 4. Time-Periodicity -/

section Periodicity

/-- If `c₀` and `v` are `τ`-periodic (with `v` measurable and bounded in `[vMin, vMax]`,
`vMin > 0`), then `pfrSol2 v k n c₀ x` is `τ`-periodic in `t` for every `x : ℝ`. -/
theorem pfrSol2_periodic_in_t {vMin vMax τ k n : ℝ} {c₀ v : ℝ → ℝ}
    (hvMin : 0 < vMin) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bounds : ∀ᵐ s, v s ∈ Icc vMin vMax)
    (hv_per : Function.Periodic v τ) (hc₀_per : Function.Periodic c₀ τ) (x : ℝ) :
    Function.Periodic (pfrSol2 v k n c₀ x) τ := by
  intro t
  rw [pfrSol2_eq_charShearSol v hvMin hv_meas hv_bounds,
    pfrSol2_eq_charShearSol v hvMin hv_meas hv_bounds]
  have hshift := flowOrderIso_symm_sub_add_period hvMin hv_meas hv_bounds hv_per x t
  have hc_eq : c₀ ((flowOrderIso v hvMin hv_meas hv_bounds).symm
      (flowOrderIso v hvMin hv_meas hv_bounds (t + τ) - x)) =
      c₀ ((flowOrderIso v hvMin hv_meas hv_bounds).symm
        (flowOrderIso v hvMin hv_meas hv_bounds t - x)) := by rw [hshift, hc₀_per]
  have hres_eq : (t + τ) - (flowOrderIso v hvMin hv_meas hv_bounds).symm
      (flowOrderIso v hvMin hv_meas hv_bounds (t + τ) - x) =
      t - (flowOrderIso v hvMin hv_meas hv_bounds).symm
        (flowOrderIso v hvMin hv_meas hv_bounds t - x) := by rw [hshift]; ring
  by_cases hn : n = 1 <;> simp only [charShearSol_apply, hn, ↓reduceIte, hc_eq, hres_eq]

/-- Time-periodicity identity: for `τ`-periodic `c₀` and `τ`-periodic measurable `v` bounded
a.e. in `[vMin, vMax]` with `0 < vMin`, `pfrSol2 v k n c₀ x (t + τ) = pfrSol2 v k n c₀ x t`
and `pfrSol2 v k n c₀ x τ = pfrSol2 v k n c₀ x 0`. -/
theorem lemma_period {vMin vMax τ k n : ℝ} {c₀ v : ℝ → ℝ}
    (hvMin : 0 < vMin) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bounds : ∀ᵐ s, v s ∈ Icc vMin vMax)
    (hv_per : Function.Periodic v τ) (hc₀_per : Function.Periodic c₀ τ) (x t : ℝ) :
    pfrSol2 v k n c₀ x (t + τ) = pfrSol2 v k n c₀ x t ∧
      pfrSol2 v k n c₀ x τ = pfrSol2 v k n c₀ x 0 := by
  have hper := pfrSol2_periodic_in_t hvMin hv_meas hv_bounds hv_per hc₀_per (k := k) (n := n) x
  exact ⟨hper t, by simpa using hper 0⟩

end Periodicity

/-! ### 5. Weak PDE Identity and Reaction-Sign Disproof -/

section WeakPDE

/-- Weak PDE identity for `pfrSol2 v k n c₀` on `[0, L] × ℝ`: for `0 < L`, `0 ≤ k`,
measurable a.e. bounded `c₀ ∈ [cMin, cMax]` (`0 < cMin ≤ cMax`) and `τ`-periodic measurable
a.e. bounded `v ∈ [vMin, vMax]` (`0 < vMin ≤ vMax`) with `∫₀^τ v = L` and
`n = 1 ∨ NonExtinct τ 1 k n cMin`, every compactly supported `C¹` test function `φ` vanishing at
`x = 0` and `x = L` satisfies
`∫_{(x, t) ∈ [0, L] × ℝ} (C ∂_t φ + v(t) C ∂_x φ - k C^n φ) dx dt = 0`. -/
theorem pfrSol2_weak_eq_zero {L k n cMin cMax vMin vMax τ : ℝ} {c₀ v : ℝ → ℝ}
    (hL : 0 < L) (hk : 0 ≤ k) (hcMin : 0 < cMin) (hcMinMax : cMin ≤ cMax)
    (hvMin : 0 < vMin) (hvMinMax : vMin ≤ vMax)
    (hv_meas : AEStronglyMeasurable v volume) (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax)
    (hv_per : Function.Periodic v τ) (hv_int : ∫ t in (0 : ℝ)..τ, v t = L)
    (hc₀_meas : AEStronglyMeasurable c₀ volume) (hc₀_bounds : ∀ᵐ t, c₀ t ∈ Icc cMin cMax)
    (hn : n = 1 ∨ NonExtinct τ 1 k n cMin)
    {φ : ℝ × ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ0 : ∀ t, φ (0, t) = 0) (hφL : ∀ t, φ (L, t) = 0) :
    ∫ p in Icc 0 L ×ˢ (univ : Set ℝ),
      (pfrSol2 v k n c₀ p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
       v p.2 * pfrSol2 v k n c₀ p.1 p.2 * deriv (fun y ↦ φ (y, p.2)) p.1 -
       k * pfrSol2 v k n c₀ p.1 p.2 ^ n * φ p) = 0 := by
  let V := flowOrderIso v hvMin hv_meas hv_bounds
  have hweak := integral_charShear_weak_eq_zero V hL hk hcMin hcMinMax hvMin hvMinMax
    (fun x hx t ↦ (flowOrderIso_residence_bounds hvMin hv_meas hv_bounds hv_per hv_int hx t).2)
    hn (fun s t hst ↦ flowOrderIso_sub_bounds v hvMin hv_meas hv_bounds hst)
    (ae_hasDerivAt_flowOrderIso hvMin hv_meas hv_bounds)
    hv_meas hv_bounds hc₀_meas hc₀_bounds hφ_cd hφ_supp hφ0 hφL
  have heq : ∀ p : ℝ × ℝ,
      pfrSol2 v k n c₀ p.1 p.2 = charShearSol V V.symm k n c₀ p.1 p.2 := fun p ↦
    pfrSol2_eq_charShearSol v hvMin hv_meas hv_bounds k n c₀ p.1 p.2
  simpa only [heq] using hweak

private lemma counterexample_flow_props :
    let v : ℝ → ℝ := fun t ↦ 1 + (1 / 2) * Real.sin (2 * Real.pi * t)
    Continuous v ∧ Function.Periodic v 1 ∧ (∀ t, v t ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
      (∫ t in (0 : ℝ)..1, v t = 1) ∧ v (1 / 4) ≠ v 0 := by
  intro v
  have hv_cont : Continuous v := by dsimp [v]; fun_prop
  have hv_per : Function.Periodic v 1 := fun t ↦ by
    dsimp [v]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hv_bounds : ∀ t, v t ∈ Icc (1 / 2 : ℝ) (3 / 2) := fun t ↦ by
    dsimp [v]; have hlo := Real.neg_one_le_sin (2 * Real.pi * t)
    have hhi := Real.sin_le_one (2 * Real.pi * t); exact ⟨by linarith, by linarith⟩
  have hv_int : ∫ t in (0 : ℝ)..1, v t = 1 := by
    let F : ℝ → ℝ := fun t ↦ t - (1 / (4 * Real.pi)) * Real.cos (2 * Real.pi * t)
    have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (v t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hfull := (hasDerivAt_id t).fun_sub
        (((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin).const_mul (1 / (4 * Real.pi)))
      refine hfull.congr_deriv ?_; dsimp [v]; field_simp [Real.pi_ne_zero]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hv_cont.intervalIntegrable 0 1)]
    dsimp [F]; rw [mul_one, mul_zero, Real.cos_two_pi, Real.cos_zero]; ring
  have hv_nonconst : v (1 / 4) ≠ v 0 := by
    dsimp [v]; rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_zero, Real.sin_zero]; norm_num
  exact ⟨hv_cont, hv_per, hv_bounds, hv_int, hv_nonconst⟩

private lemma integrableOn_box_univ_of_zero_outside {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f)
    (hf_out : ∀ p : ℝ × ℝ, p.2 ∉ Icc (-2 : ℝ) 2 → f p = 0) :
    IntegrableOn f (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) volume := by
  have hon : IntegrableOn f (Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2) volume :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hunion : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) =
      (Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2) ∪ (Icc (0 : ℝ) 1 ×ˢ (Icc (-2 : ℝ) 2)ᶜ) := by
    rw [← prod_union, union_compl_self]
  rw [hunion]
  refine hon.union (integrableOn_zero.congr_fun (fun p hp ↦ (hf_out p hp.2).symm)
    (measurableSet_Icc.prod measurableSet_Icc.compl))

private lemma bump_prod_zero_outside {φ : ℝ × ℝ → ℝ}
    (hφ_supp : Function.support φ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
    {p : ℝ × ℝ} (hp : p.2 ∉ Icc (-2 : ℝ) 2) :
    φ p = 0 ∧ deriv (fun s ↦ φ (p.1, s)) p.2 = 0 ∧ deriv (fun y ↦ φ (y, p.2)) p.1 = 0 := by
  rcases p with ⟨x, t⟩
  have ht_far : t < -2 ∨ 2 < t := (not_and_or.1 hp).imp not_le.1 not_le.1
  have hnot_mem : ∀ s, |s - t| < 1 / 2 → (x, s) ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    intro s hs hmem; rw [abs_lt] at hs; rcases ht_far with _ | _ <;> linarith [hmem.2.1, hmem.2.2]
  have h0 : φ (x, t) = 0 := by
    by_contra hne; exact hnot_mem t (by norm_num) (hφ_supp (Function.mem_support.2 hne))
  have hdt0 : deriv (fun s ↦ φ (x, s)) t = 0 := by
    have hcongr : (fun s ↦ φ (x, s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      by_contra hne; rw [Metric.mem_ball, Real.dist_eq] at hs
      exact hnot_mem s hs (hφ_supp (Function.mem_support.2 hne))
    rw [hcongr.deriv_eq, deriv_const']
  have hdx0 : deriv (fun y ↦ φ (y, t)) x = 0 := by
    have hcongr : (fun y ↦ φ (y, t)) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
      by_contra hne; have hmem := hφ_supp (Function.mem_support.2 hne)
      rcases ht_far with _ | _ <;> linarith [hmem.2.1, hmem.2.2]
    rw [hcongr, deriv_const']
  exact ⟨h0, hdt0, hdx0⟩

private lemma counterexample_bump_props (bx : ContDiffBump (1 / 2 : ℝ))
    (bt : ContDiffBump (0 : ℝ)) (hbx_in : bx.rIn = 1 / 4) (hbx_out : bx.rOut = 1 / 2)
    (hbt_in : bt.rIn = 1 / 2) (hbt_out : bt.rOut = 1) :
    let φ : ℝ × ℝ → ℝ := fun p ↦ bx p.1 * bt p.2
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      Function.support φ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧
      (∀ t, φ (0, t) = 0) ∧ (∀ t, φ (1, t) = 0) ∧ (∀ p, 0 ≤ φ p) ∧
      (∀ p ∈ Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2), φ p = 1) ∧
      Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) ∧
      Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (y, p.2)) p.1) := by
  intro φ
  have hcd : ContDiff ℝ ∞ φ :=
    ((bx.contDiff : ContDiff ℝ (⊤ : ℕ∞) bx).comp contDiff_fst).mul
      ((bt.contDiff : ContDiff ℝ (⊤ : ℕ∞) bt).comp contDiff_snd)
  have hsupp : Function.support φ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    intro ⟨x, t⟩ hne
    have hx_b : x ∈ Metric.ball (1 / 2 : ℝ) bx.rOut := by
      rw [← bx.support_eq]; exact Function.mem_support.2 (left_ne_zero_of_mul hne)
    have ht_b : t ∈ Metric.ball (0 : ℝ) bt.rOut := by
      rw [← bt.support_eq]; exact Function.mem_support.2 (right_ne_zero_of_mul hne)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx_b ht_b
    exact ⟨⟨by linarith [hx_b.1, hbx_out], by linarith [hx_b.2, hbx_out]⟩,
      ⟨by linarith [ht_b.1, hbt_out], by linarith [ht_b.2, hbt_out]⟩⟩
  have hcomp : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hsupp.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have h0 : ∀ t, φ (0, t) = 0 := fun t ↦ by
    by_contra h; exact absurd (hsupp (Function.mem_support.2 h)).1.1 (lt_irrefl 0)
  have h1 : ∀ t, φ (1, t) = 0 := fun t ↦ by
    by_contra h; exact absurd (hsupp (Function.mem_support.2 h)).1.2 (lt_irrefl 1)
  have hnn : ∀ p, 0 ≤ φ p := fun p ↦ mul_nonneg bx.nonneg bt.nonneg
  have hbox : ∀ p ∈ Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2), φ p = 1 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hxb : x ∈ Metric.closedBall (1 / 2 : ℝ) bx.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hx.1, hbx_in], by linarith [hx.2, hbx_in]⟩
    have htb : t ∈ Metric.closedBall (0 : ℝ) bt.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [ht.1, hbt_in], by linarith [ht.2, hbt_in]⟩
    dsimp only [φ]; rw [bx.one_of_mem_closedBall hxb, bt.one_of_mem_closedBall htb, mul_one]
  have hcd1 : ContDiff ℝ 1 φ := hcd.of_le (mod_cast le_top)
  have hdiff : Differentiable ℝ φ := hcd1.differentiable one_ne_zero
  have hfd : Continuous (fderiv ℝ φ) := hcd1.continuous_fderiv one_ne_zero
  have hdt : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) =
        fun p ↦ fderiv ℝ φ p (0, 1) := funext fun p ↦ by
      simpa only [Function.comp_def, id_eq] using ((hdiff p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    rw [heq]; exact hfd.clm_apply continuous_const
  have hdx : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (y, p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (y, p.2)) p.1) =
        fun p ↦ fderiv ℝ φ p (1, 0) := funext fun p ↦ by
      simpa only [Function.comp_def, id_eq] using ((hdiff p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    rw [heq]; exact hfd.clm_apply continuous_const
  exact ⟨hcd, hcomp, hsupp, h0, h1, hnn, hbox, hdt, hdx⟩

/-- Explicit counterexample showing that replacing `- k C_A^n φ` with `+ k C_A^n φ` in the weak
PDE integral breaks vanishing: for the non-constant `1`-periodic flow
`v(t) = 1 + (1 / 2) sin(2π t)` (`v ∈ [1/2, 3/2]`, `∫₀¹ v = 1`), `c₀ ≡ 1`, `k = 1`, and `n = 1`,
there exists a `C^∞` compactly supported test function `φ` supported in `(0, 1) × (-1, 1)` and
vanishing at `x = 0, 1` whose integral over `[0, 1] × ℝ` with `+ 1 * C_A^1 * φ` is strictly
positive. -/
theorem erratum_section3_weak_sign_disproof :
    let v : ℝ → ℝ := fun t ↦ 1 + (1 / 2) * Real.sin (2 * Real.pi * t)
    let c₀ : ℝ → ℝ := fun _ ↦ 1
    ∃ φ : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      Function.support φ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧
      (∀ t, φ (0, t) = 0) ∧ (∀ t, φ (1, t) = 0) ∧
      Function.Periodic v 1 ∧ (∀ t, v t ∈ Icc (1 / 2 : ℝ) (3 / 2)) ∧
      (∫ t in (0 : ℝ)..1, v t = 1) ∧ v (1 / 4) ≠ v 0 ∧
      0 < ∫ p in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        (pfrSol2 v 1 1 c₀ p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
         v p.2 * pfrSol2 v 1 1 c₀ p.1 p.2 * deriv (fun y ↦ φ (y, p.2)) p.1 +
         1 * pfrSol2 v 1 1 c₀ p.1 p.2 ^ (1 : ℝ) * φ p) := by
  intro v c₀
  let bx : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let bt : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : ℝ × ℝ → ℝ := fun p ↦ bx p.1 * bt p.2
  obtain ⟨hφ_cd, hφ_compact, hφ_supp_sub, hφ0, hφ1, hφ_nn, hφ_box, hdt_cont, hdx_cont⟩ :=
    counterexample_bump_props bx bt rfl rfl rfl rfl
  obtain ⟨hv_cont, hv_per, hv_bounds, hv_int, hv_nonconst⟩ := counterexample_flow_props
  refine ⟨φ, hφ_cd, hφ_compact, hφ_supp_sub, hφ0, hφ1, hv_per, hv_bounds, hv_int, hv_nonconst, ?_⟩
  have hv_meas : AEStronglyMeasurable v volume := hv_cont.aestronglyMeasurable
  have hv_ae : ∀ᵐ t, v t ∈ Icc (1 / 2 : ℝ) (3 / 2) := Eventually.of_forall hv_bounds
  have hweak := pfrSol2_weak_eq_zero (L := 1) (k := 1) (n := 1) (cMin := 1) (cMax := 1)
    (vMin := 1 / 2) (vMax := 3 / 2) (τ := 1) zero_lt_one zero_le_one zero_lt_one le_rfl
    (by norm_num) (by norm_num) hv_meas hv_ae hv_per hv_int aestronglyMeasurable_const
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩) (Or.inl rfl)
    (hφ_cd.of_le (mod_cast le_top)) hφ_compact hφ0 hφ1
  let C := pfrSol2 v 1 1 c₀
  let dtφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (p.1, s)) p.2
  let dxφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ (y, p.2)) p.1
  let Hplus : ℝ × ℝ → ℝ :=
    fun p ↦ C p.1 p.2 * dtφ p + v p.2 * C p.1 p.2 * dxφ p + 1 * C p.1 p.2 ^ (1 : ℝ) * φ p
  let Hminus : ℝ × ℝ → ℝ :=
    fun p ↦ C p.1 p.2 * dtφ p + v p.2 * C p.1 p.2 * dxφ p - 1 * C p.1 p.2 ^ (1 : ℝ) * φ p
  let Hdiff : ℝ × ℝ → ℝ := fun p ↦ 2 * C p.1 p.2 * φ p
  let V := flowOrderIso v (by norm_num : (0 : ℝ) < 1 / 2) hv_meas hv_ae
  have hC_formula : ∀ p : ℝ × ℝ, C p.1 p.2 = Real.exp (-1 * (p.2 - V.symm (V p.2 - p.1))) := by
    intro p; dsimp only [C, V]; rw [pfrSol2_eq_charShearSol v (by norm_num) hv_meas hv_ae]
    simp only [charShearSol_apply, ↓reduceIte, c₀, one_mul]
  have hC_cont : Continuous (fun p : ℝ × ℝ ↦ C p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ C p.1 p.2) =
        fun p ↦ Real.exp (-1 * (p.2 - V.symm (V p.2 - p.1))) from funext hC_formula]
    have hV_c : Continuous (V : ℝ → ℝ) := by
      simpa [V, coe_flowOrderIso] using continuous_flowIntegral hv_meas hv_ae
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub
      ((flowOrderIso_symm_continuous (by norm_num) hv_meas hv_ae).comp
        ((hV_c.comp continuous_snd).sub continuous_fst))))
  have hlin_cont : Continuous (fun p : ℝ × ℝ ↦ C p.1 p.2 * dtφ p + v p.2 * C p.1 p.2 * dxφ p) :=
    (hC_cont.mul hdt_cont).add (((hv_cont.comp continuous_snd).mul hC_cont).mul hdx_cont)
  have hrhs_cont : Continuous (fun p : ℝ × ℝ ↦ 1 * C p.1 p.2 ^ (1 : ℝ) * φ p) :=
    (continuous_const.mul (hC_cont.rpow_const fun _ ↦ Or.inr zero_le_one)).mul hφ_cd.continuous
  have hHp_int : IntegrableOn Hplus (Icc 0 1 ×ˢ (univ : Set ℝ)) volume :=
    integrableOn_box_univ_of_zero_outside (hlin_cont.add hrhs_cont) fun p hp ↦ by
      have hz := bump_prod_zero_outside hφ_supp_sub hp; dsimp only [Hplus, dtφ, dxφ, φ]
      rw [hz.1, hz.2.1, hz.2.2, mul_zero, mul_zero, zero_add, mul_zero, add_zero]
  have hHm_int : IntegrableOn Hminus (Icc 0 1 ×ˢ (univ : Set ℝ)) volume :=
    integrableOn_box_univ_of_zero_outside (hlin_cont.sub hrhs_cont) fun p hp ↦ by
      have hz := bump_prod_zero_outside hφ_supp_sub hp; dsimp only [Hminus, dtφ, dxφ, φ]
      rw [hz.1, hz.2.1, hz.2.2, mul_zero, mul_zero, zero_add, mul_zero, sub_zero]
  have hdiff_eq : Hplus - Hminus = Hdiff := by
    ext p; dsimp [Hplus, Hminus, Hdiff]; rw [Real.rpow_one]; ring
  have hI_eq : ∫ p in Icc 0 1 ×ˢ (univ : Set ℝ), Hplus p =
      ∫ p in Icc 0 1 ×ˢ (univ : Set ℝ), Hdiff p := by
    have hsub := integral_sub hHp_int hHm_int
    have hcongr : ∫ p in Icc 0 1 ×ˢ (univ : Set ℝ), (Hplus p - Hminus p) =
        ∫ p in Icc 0 1 ×ˢ (univ : Set ℝ), Hdiff p :=
      setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ)
        fun p _ ↦ congrFun hdiff_eq p
    change (∫ p in Icc 0 1 ×ˢ (univ : Set ℝ), (Hplus p - Hminus p)) =
      (∫ p in Icc 0 1 ×ˢ (univ : Set ℝ), Hplus p) -
        (∫ p in Icc 0 1 ×ˢ (univ : Set ℝ), Hminus p) at hsub
    have hHm_zero : ∫ p in Icc 0 1 ×ˢ (univ : Set ℝ), Hminus p = 0 := hweak
    linarith
  change 0 < ∫ p in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Hplus p
  rw [hI_eq]
  have hHd_int : IntegrableOn Hdiff (Icc 0 1 ×ˢ (univ : Set ℝ)) volume :=
    hdiff_eq ▸ hHp_int.sub hHm_int
  have hHd_nonneg : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), 0 ≤ Hdiff p := fun p _ ↦ mul_nonneg
    (mul_nonneg zero_le_two (by rw [hC_formula p]; exact (Real.exp_pos _).le)) (hφ_nn p)
  let K : Set (ℝ × ℝ) := Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
  have hK_sub : K ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) (subset_univ _)
  have hmono : ∫ p in K, Hdiff p ≤ ∫ p in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Hdiff p :=
    setIntegral_mono_set hHd_int (ae_restrict_of_forall_mem
      (measurableSet_Icc.prod MeasurableSet.univ) hHd_nonneg) hK_sub.eventuallySubset
  have hK_lower : Real.exp (-1) ≤ ∫ p in K, Hdiff p := by
    have hpt : ∀ p ∈ K, 2 * Real.exp (-1) ≤ Hdiff p := fun ⟨x, t⟩ hp ↦ by
      have hres := flowOrderIso_residence_bounds (by norm_num) hv_meas hv_ae hv_per hv_int
        (⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ : x ∈ Icc (0 : ℝ) 1) t
      have hC_ge : Real.exp (-1) ≤ C x t := by
        rw [hC_formula (x, t)]; exact Real.exp_le_exp.2 (by linarith [hres.2])
      have hφ1' : φ (x, t) = 1 := hφ_box (x, t) hp
      dsimp only [Hdiff]; rw [hφ1', mul_one]; linarith
    have hle := setIntegral_mono_on
      (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
      (hHd_int.mono_set hK_sub) (measurableSet_Icc.prod measurableSet_Icc) hpt
    have hvol : ∫ _ in K, (2 * Real.exp (-1) : ℝ) = Real.exp (-1) := by
      dsimp only [K]; rw [setIntegral_const, Measure.real_def, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul]
      norm_num [ENNReal.toReal_ofReal]; ring
    change ∫ _ in K, (2 * Real.exp (-1) : ℝ) ≤ ∫ p in K, Hdiff p at hle; linarith
  exact lt_of_lt_of_le (Real.exp_pos _) (hK_lower.trans hmono)

end WeakPDE

end Papers.arxiv_2308_04804.PlugFlowReactor
