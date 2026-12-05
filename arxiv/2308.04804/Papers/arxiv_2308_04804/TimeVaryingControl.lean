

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

public import Papers.arxiv_2308_04804.FlowCharacteristic
public import Papers.arxiv_2308_04804.SingleInputModel

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2308_04804.QuantileSlicing

/-!
# Optimal Control for a Time-Varying Flow-Rate Plug Flow Reactor

Formalizes the two-input isothermal plug flow reactor (PFR) periodic optimal control problem with
time-varying flow rate `v(t)` and inlet concentration `c(t)` from Section `\ref{PFR2}` of
`arXiv:2308.04804` (`main.tex`, lines 324–682).

## Main declarations

* **Admissible class `\mathcal{V}_\tau` (`\eqref{isoperim2}`, `\eqref{assump2}`)**:
  `PlugFlowReactor.IsAdmissibleCtrl2` (`_def`, `_iff`), projections (`.c_periodic`, `.v_periodic`,
  `.c_aestronglyMeasurable`, `.v_aestronglyMeasurable`, `.c_bounds`, `.v_bounds`, `.isoperim_eq`,
  `.v_integral_eq`, `.integrableOn_v_Ico`, `.integrableOn_cv_Ico`, `.L_mem_Icc`, `.L_pos`,
  `.assump2Star`), `PlugFlowReactor.isAdmissibleCtrl2_steady`,
  `PlugFlowReactor.isAdmissibleCtrl2_const`.
* **Cost functional (`\eqref{cost2}`, Lemma `\ref{lemma_cost}`)**: `PlugFlowReactor.cost2` (`_def`,
  `_apply`), `PlugFlowReactor.lemma_cost_one`, `PlugFlowReactor.lemma_cost_ne_one`,
  `PlugFlowReactor.lemma_cost_ne_one_Ico`, `PlugFlowReactor.cost2_one_eq`.
* **Bang-bang class `\mathcal{B}_\tau` (Definition `\ref{B_class}`)**: `PlugFlowReactor.muVPlus`,
  `PlugFlowReactor.muVMinus`, `PlugFlowReactor.kappa2`, `PlugFlowReactor.muCPlusCase1`,
  `PlugFlowReactor.muCMinusCase2`, `PlugFlowReactor.muCPlus`, `PlugFlowReactor.muCMinus`,
  `PlugFlowReactor.nuPlus`, `PlugFlowReactor.nuMinus` (`_def`, `_apply`), switching identities
  (`muVPlus_add_muVMinus`, `muCPlus_add_muCMinus`, `nuPlus_add_nuMinus`,
  `muCPlusCase1_sub_muVMinus_mul`, `muVPlus_sub_muCMinusCase2_mul`, `muCPlus_case1_bounds`,
  `muCMinus_case2_bounds`), `PlugFlowReactor.InClassBTau` (`_def`, `_iff`),
  `PlugFlowReactor.isAdmissibleCtrl2_inClassBTau`, `PlugFlowReactor.cost2_inClassBTau_eq`,
  `PlugFlowReactor.inClassBTau_cost2_eq`, `PlugFlowReactor.oneSwitchPair` (`_def`, `_apply`,
  `_mem_inClassBTau`), `PlugFlowReactor.exists_mem_inClassBTau`.
* **Threshold classes, Lemma `\ref{lem3.4}`, Lemma `\ref{lem3.5}` disproof, and weighted repair**:
  `PlugFlowReactor.InClassAC2` (`_def`, `_iff`), `PlugFlowReactor.erratum_lem3_5_disproof`,
  `PlugFlowReactor.InClassAC2Weighted` (`_def`, `_iff`), `PlugFlowReactor.lem3_5_weighted_repaired`,
  `PlugFlowReactor.lem3_4_weighted`, `PlugFlowReactor.lem3_4_cost_le`.
* **Theorem `\ref{th2}`, Remark `\ref{freq2}`, and non-vacuity**: `PlugFlowReactor.th2_part1`,
  `PlugFlowReactor.th2_part2`, `PlugFlowReactor.th2_part2_exists`,
  `PlugFlowReactor.th2_part2_lt_steady`, `PlugFlowReactor.th2_non_unique_optimal_one_switch`,
  `PlugFlowReactor.exists_th2_witness`.

## Source correspondence

Formalizes Section `\ref{PFR2}` of `main.tex` (`L324–682`):
- `\mathcal{V}_\tau` (`\eqref{isoperim2}`, `\eqref{assump2}`, `\eqref{assump2*}`):
  `IsAdmissibleCtrl2`, `.assump2Star`, `isAdmissibleCtrl2_steady`, `isAdmissibleCtrl2_const`.
- Problem `\ref{prob2}` / Lemma `\ref{lemma_cost}`: `cost2`, `lemma_cost_one`,
  `lemma_cost_ne_one`, `lemma_cost_ne_one_Ico`, `cost2_one_eq`.
- Definition `\ref{B_class}` (`\eqref{v_opt}`–`\eqref{C_opt}`, Cases `(i)`–`(ii)`): `InClassBTau`,
  `isAdmissibleCtrl2_inClassBTau`, `cost2_inClassBTau_eq`, `inClassBTau_cost2_eq`, `oneSwitchPair`,
  `exists_mem_inClassBTau`.
- Definition `\ref{def3.1}`, Lemma `\ref{lem3.4}`, Lemma `\ref{lem3.5}`: `InClassAC2`,
  `erratum_lem3_5_disproof`, `InClassAC2Weighted`, `lem3_5_weighted_repaired`, `lem3_4_weighted`,
  `lem3_4_cost_le`.
- Theorem `\ref{th2}`, Remark `\ref{freq2}`: `th2_part1`, `th2_part2`, `th2_part2_exists`,
  `th2_part2_lt_steady`, `th2_non_unique_optimal_one_switch`, `exists_th2_witness`.

-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2308_04804.PlugFlowReactor

/-! ### 1. Admissible Control Class `\mathcal{V}_\tau` -/

section AdmissibleControl2

/-- Admissible periodic control pair class `\mathcal{V}_\tau`: `τ`-periodic, Lebesgue measurable
functions `(c, v)` taking values in `[cMin, cMax] × [vMin, vMax]` satisfying
`(1 / τ) ∫_0^τ c(t) v(t) dt = cBar * vBar` and `∫_0^τ v(t) dt = L`. -/
def IsAdmissibleCtrl2 (L τ cMin cMax cBar vMin vMax vBar : ℝ) (c v : ℝ → ℝ) : Prop :=
  Function.Periodic c τ ∧ AEStronglyMeasurable c volume ∧ (∀ t, c t ∈ Icc cMin cMax) ∧
    Function.Periodic v τ ∧ AEStronglyMeasurable v volume ∧ (∀ t, v t ∈ Icc vMin vMax) ∧
    (1 / τ) * ∫ t in (0 : ℝ)..τ, c t * v t = cBar * vBar ∧ ∫ t in (0 : ℝ)..τ, v t = L
lemma isAdmissibleCtrl2_def (L τ cMin cMax cBar vMin vMax vBar : ℝ) (c v : ℝ → ℝ) :
    IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v ↔
      Function.Periodic c τ ∧ AEStronglyMeasurable c volume ∧ (∀ t, c t ∈ Icc cMin cMax) ∧
      Function.Periodic v τ ∧ AEStronglyMeasurable v volume ∧ (∀ t, v t ∈ Icc vMin vMax) ∧
      (1 / τ) * ∫ t in (0 : ℝ)..τ, c t * v t = cBar * vBar ∧ ∫ t in (0 : ℝ)..τ, v t = L := Iff.rfl
@[simp, grind =]
lemma isAdmissibleCtrl2_iff (L τ cMin cMax cBar vMin vMax vBar : ℝ) (c v : ℝ → ℝ) :
    IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v ↔
      Function.Periodic c τ ∧ AEStronglyMeasurable c volume ∧ (∀ t, c t ∈ Icc cMin cMax) ∧
      Function.Periodic v τ ∧ AEStronglyMeasurable v volume ∧ (∀ t, v t ∈ Icc vMin vMax) ∧
      (1 / τ) * ∫ t in (0 : ℝ)..τ, c t * v t = cBar * vBar ∧ ∫ t in (0 : ℝ)..τ, v t = L := Iff.rfl

lemma IsAdmissibleCtrl2.c_periodic {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) : Function.Periodic c τ := hc.1
lemma IsAdmissibleCtrl2.c_aestronglyMeasurable {L τ cMin cMax cBar vMin vMax vBar : ℝ}
    {c v : ℝ → ℝ} (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    AEStronglyMeasurable c volume := hc.2.1
lemma IsAdmissibleCtrl2.c_bounds {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    ∀ t, c t ∈ Icc cMin cMax := hc.2.2.1
lemma IsAdmissibleCtrl2.v_periodic {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    Function.Periodic v τ := hc.2.2.2.1
lemma IsAdmissibleCtrl2.v_aestronglyMeasurable {L τ cMin cMax cBar vMin vMax vBar : ℝ}
    {c v : ℝ → ℝ} (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    AEStronglyMeasurable v volume := hc.2.2.2.2.1
lemma IsAdmissibleCtrl2.v_bounds {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    ∀ t, v t ∈ Icc vMin vMax := hc.2.2.2.2.2.1
lemma IsAdmissibleCtrl2.isoperim_eq {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    (1 / τ) * ∫ t in (0 : ℝ)..τ, c t * v t = cBar * vBar := hc.2.2.2.2.2.2.1
lemma IsAdmissibleCtrl2.v_integral_eq {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    ∫ t in (0 : ℝ)..τ, v t = L := hc.2.2.2.2.2.2.2

private lemma integrableOn_Ico_of_bounds {f : ℝ → ℝ} {a b τ : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bounds : ∀ t, f t ∈ Icc a b) :
    IntegrableOn f (Ico 0 τ) volume := by
  refine IntegrableOn.of_bound measure_Ico_lt_top hf_meas.restrict (max |a| |b|)
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans (hf_bounds t).1),
    (hf_bounds t).2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

private lemma integrableOn_mul_Ico_of_bounds {u w : ℝ → ℝ} {cMin cMax vMin vMax τ : ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bd : ∀ t, u t ∈ Icc cMin cMax)
    (hw_meas : AEStronglyMeasurable w volume) (hw_bd : ∀ t, w t ∈ Icc vMin vMax) :
    IntegrableOn (fun t ↦ u t * w t) (Ico 0 τ) volume := by
  refine IntegrableOn.of_bound measure_Ico_lt_top (hu_meas.mul hw_meas).restrict
    (max |cMin| |cMax| * max |vMin| |vMax|) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le cMin).trans (hu_bd t).1),
      (hu_bd t).2.trans ((le_abs_self cMax).trans (le_max_right _ _))⟩)
    (abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le vMin).trans (hw_bd t).1),
      (hw_bd t).2.trans ((le_abs_self vMax).trans (le_max_right _ _))⟩)
    (abs_nonneg _) (by positivity)

lemma IsAdmissibleCtrl2.integrableOn_v_Ico
    {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    IntegrableOn v (Ico 0 τ) volume :=
  integrableOn_Ico_of_bounds hc.v_aestronglyMeasurable hc.v_bounds

lemma IsAdmissibleCtrl2.integrableOn_cv_Ico
    {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    IntegrableOn (fun t ↦ c t * v t) (Ico 0 τ) volume :=
  integrableOn_mul_Ico_of_bounds hc.c_aestronglyMeasurable hc.c_bounds
    hc.v_aestronglyMeasurable hc.v_bounds

private lemma IsAdmissibleCtrl2.v_integral_Ico_eq
    {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hτ : 0 ≤ τ) (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    ∫ t in Ico 0 τ, v t = L := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ]; exact hc.v_integral_eq

private lemma IsAdmissibleCtrl2.isoperim_Ico_eq
    {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hτ : 0 < τ) (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    ∫ t in Ico 0 τ, c t * v t = cBar * vBar * τ := by
  have heq : ∫ t in Ico 0 τ, c t * v t = ∫ t in (0 : ℝ)..τ, c t * v t := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.le]
  calc ∫ t in Ico 0 τ, c t * v t
      = ((1 / τ) * ∫ t in (0 : ℝ)..τ, c t * v t) * τ := by rw [heq]; field_simp [hτ.ne']
    _ = cBar * vBar * τ := by rw [hc.isoperim_eq]

lemma IsAdmissibleCtrl2.L_mem_Icc {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hτ : 0 ≤ τ) (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    L ∈ Icc (vMin * τ) (vMax * τ) := by
  have hval : ∀ a : ℝ, ∫ _ in Ico 0 τ, a = a * τ := fun a ↦ by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal hτ, mul_comm]
  have hlo := setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne))
    hc.integrableOn_v_Ico measurableSet_Ico fun t _ ↦ (hc.v_bounds t).1
  have hhi := setIntegral_mono_on hc.integrableOn_v_Ico
    (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico fun t _ ↦ (hc.v_bounds t).2
  rw [hval vMin, hc.v_integral_Ico_eq hτ] at hlo
  rw [hc.v_integral_Ico_eq hτ, hval vMax] at hhi
  exact ⟨hlo, hhi⟩

lemma IsAdmissibleCtrl2.L_pos {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hτ : 0 < τ) (hvMin : 0 < vMin)
    (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) : 0 < L :=
  (mul_pos hvMin hτ).trans_le (hc.L_mem_Icc hτ.le).1

lemma IsAdmissibleCtrl2.assump2Star {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hτ : 0 < τ) (hvMin : 0 < vMin)
    (hc : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    cBar * vBar * τ / L ∈ Icc cMin cMax := by
  have hL : 0 < L := hc.L_pos hτ hvMin
  have hlo := setIntegral_mono_on (hc.integrableOn_v_Ico.const_mul cMin) hc.integrableOn_cv_Ico
    measurableSet_Ico fun t _ ↦
      mul_le_mul_of_nonneg_right (hc.c_bounds t).1 (hvMin.trans_le (hc.v_bounds t).1).le
  have hhi := setIntegral_mono_on hc.integrableOn_cv_Ico (hc.integrableOn_v_Ico.const_mul cMax)
    measurableSet_Ico fun t _ ↦
      mul_le_mul_of_nonneg_right (hc.c_bounds t).2 (hvMin.trans_le (hc.v_bounds t).1).le
  rw [integral_const_mul, hc.v_integral_Ico_eq hτ.le, hc.isoperim_Ico_eq hτ] at hlo hhi
  exact ⟨(le_div_iff₀ hL).2 hlo, (div_le_iff₀ hL).2 hhi⟩

/-- Constant steady-state pair `(cBar * vBar * τ / L, L / τ)` satisfying the coupled
isoperimetric and residence-time constraints of `\mathcal{V}_\tau`. -/
theorem isAdmissibleCtrl2_steady {L τ cMin cMax cBar vMin vMax vBar : ℝ}
    (hτ : 0 < τ) (hL : L ≠ 0) (hL_mem : L ∈ Icc (vMin * τ) (vMax * τ))
    (hstar : cBar * vBar * τ / L ∈ Icc cMin cMax) :
    IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar
      (fun _ ↦ cBar * vBar * τ / L) (fun _ ↦ L / τ) := by
  refine ⟨fun _ ↦ rfl, aestronglyMeasurable_const, fun _ ↦ hstar,
    fun _ ↦ rfl, aestronglyMeasurable_const,
    fun _ ↦ ⟨(le_div_iff₀ hτ).2 hL_mem.1, (div_le_iff₀ hτ).2 hL_mem.2⟩, ?_, ?_⟩
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hτ.ne', hL]
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hτ.ne']

/-- Constant pair `(cBar, vBar)` is admissible in `\mathcal{V}_\tau` when `L = vBar * τ`. -/
theorem isAdmissibleCtrl2_const {L τ cMin cMax cBar vMin vMax vBar : ℝ}
    (hτ : τ ≠ 0) (hcBar : cBar ∈ Icc cMin cMax) (hvBar : vBar ∈ Icc vMin vMax)
    (hL : L = vBar * τ) :
    IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar (fun _ ↦ cBar) (fun _ ↦ vBar) := by
  refine ⟨fun _ ↦ rfl, aestronglyMeasurable_const, fun _ ↦ hcBar,
    fun _ ↦ rfl, aestronglyMeasurable_const, fun _ ↦ hvBar, ?_, ?_⟩
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hτ]
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, hL]

end AdmissibleControl2

/-! ### 2. Outlet Cost Functional `cost2` -/

section CostFunctional2

/-- Mean outlet molar flux cost functional `J[c₀, v] = (1 / τ) ∫_0^τ C_A(L, t) v(t) dt` for the
time-varying flow-rate plug flow reactor model. -/
noncomputable def cost2 (L k n τ : ℝ) (c₀ v : ℝ → ℝ) : ℝ :=
  (1 / τ) * ∫ t in (0 : ℝ)..τ, pfrSol2 v k n c₀ L t * v t
lemma cost2_def (L k n τ : ℝ) (c₀ v : ℝ → ℝ) :
    cost2 L k n τ c₀ v = (1 / τ) * ∫ t in (0 : ℝ)..τ, pfrSol2 v k n c₀ L t * v t := rfl
@[simp, grind =] lemma cost2_apply (L k n τ : ℝ) (c₀ v : ℝ → ℝ) :
    cost2 L k n τ c₀ v = (1 / τ) * ∫ t in (0 : ℝ)..τ, pfrSol2 v k n c₀ L t * v t := rfl

private lemma cost2_eq_ite_kernel {L k n τ vMin vMax : ℝ} {c₀ v : ℝ → ℝ}
    (hvMin : 0 < vMin) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) (hv_per : Function.Periodic v τ)
    (hv_int : ∫ t in (0 : ℝ)..τ, v t = L) (hc₀_per : Function.Periodic c₀ τ) :
    cost2 L k n τ c₀ v = (1 / τ) * ∫ t in (0 : ℝ)..τ,
      (if n = 1 then c₀ t * Real.exp (-k * τ) else psiFn τ k n (c₀ t)) * v t := by
  let g : ℝ → ℝ := fun s ↦
    (if n = 1 then c₀ s * Real.exp (-k * τ) else psiFn τ k n (c₀ s)) * v s
  have heq : (fun t ↦ pfrSol2 v k n c₀ L t * v t) = fun t ↦ g (t - τ) := by
    ext t
    rw [pfrSol2_eq_charShearSol v hvMin hv_meas hv_bounds, charShearSol_apply,
      flowOrderIso_symm_sub_L hvMin hv_meas hv_bounds hv_per hv_int t]
    have hv_eq : v (t - τ) = v t := by simpa using (hv_per (t - τ)).symm
    dsimp only [g]; rw [hv_eq, show t - (t - τ) = τ by ring]
    split_ifs <;> simp [psiFn_apply]
  have hper : Function.Periodic g τ := fun s ↦ by dsimp only [g]; simp only [hc₀_per s, hv_per s]
  rw [cost2_apply, heq]
  have hshift := intervalIntegral_periodic_sub hper 0 τ
  rw [zero_add] at hshift; exact congrArg ((1 / τ) * ·) hshift

/-- First-order (`n = 1`) cost functional reformulation under residence-time condition
`∫_0^τ v = L`: `cost2 L k 1 τ c₀ v = (1 / τ) ∫_0^τ c₀(t) exp(-k τ) v(t) dt`. -/
theorem lemma_cost_one {L k τ vMin vMax : ℝ} {c₀ v : ℝ → ℝ}
    (hvMin : 0 < vMin) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) (hv_per : Function.Periodic v τ)
    (hv_int : ∫ t in (0 : ℝ)..τ, v t = L) (hc₀_per : Function.Periodic c₀ τ) :
    cost2 L k 1 τ c₀ v = (1 / τ) * ∫ t in (0 : ℝ)..τ, c₀ t * Real.exp (-k * τ) * v t := by
  simpa using cost2_eq_ite_kernel (n := 1) (k := k) hvMin hv_meas hv_bounds hv_per hv_int hc₀_per

/-- Kernel cost reformulation for `n ≠ 1` under residence-time condition `∫_0^τ v = L`:
`cost2 L k n τ c₀ v = (1 / τ) ∫_0^τ psiFn τ k n (c₀ t) * v t dt`. -/
theorem lemma_cost_ne_one {L k n τ vMin vMax : ℝ} {c₀ v : ℝ → ℝ}
    (hn : n ≠ 1) (hvMin : 0 < vMin) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) (hv_per : Function.Periodic v τ)
    (hv_int : ∫ t in (0 : ℝ)..τ, v t = L) (hc₀_per : Function.Periodic c₀ τ) :
    cost2 L k n τ c₀ v = (1 / τ) * ∫ t in (0 : ℝ)..τ, psiFn τ k n (c₀ t) * v t := by
  simpa [hn] using
    cost2_eq_ite_kernel (n := n) (k := k) hvMin hv_meas hv_bounds hv_per hv_int hc₀_per

/-- Set-integral kernel cost reformulation on `[0, τ)` (`τ ≥ 0`) for `n ≠ 1`. -/
theorem lemma_cost_ne_one_Ico {L k n τ vMin vMax : ℝ} {c₀ v : ℝ → ℝ}
    (hτ : 0 ≤ τ) (hn : n ≠ 1) (hvMin : 0 < vMin) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bounds : ∀ᵐ t, v t ∈ Icc vMin vMax) (hv_per : Function.Periodic v τ)
    (hv_int : ∫ t in (0 : ℝ)..τ, v t = L) (hc₀_per : Function.Periodic c₀ τ) :
    cost2 L k n τ c₀ v = (1 / τ) * ∫ t in Ico 0 τ, psiFn τ k n (c₀ t) * v t := by
  rw [lemma_cost_ne_one hn hvMin hv_meas hv_bounds hv_per hv_int hc₀_per,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ]

/-- Exact outlet cost for first-order reactions (`n = 1`): every admissible control pair
`(c₀, v)` in `\mathcal{V}_\tau` gives the constant cost `cBar * vBar * exp (-k τ)`. -/
theorem cost2_one_eq (L k : ℝ) {τ cMin cMax cBar vMin vMax vBar : ℝ} {c₀ v : ℝ → ℝ}
    (hvMin : 0 < vMin) (hcv : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c₀ v) :
    cost2 L k 1 τ c₀ v = cBar * vBar * Real.exp (-k * τ) := by
  rw [lemma_cost_one hvMin hcv.v_aestronglyMeasurable (Eventually.of_forall hcv.v_bounds)
      hcv.v_periodic hcv.v_integral_eq hcv.c_periodic,
    show (fun t ↦ c₀ t * Real.exp (-k * τ) * v t) =
      fun t ↦ (c₀ t * v t) * Real.exp (-k * τ) from funext fun t ↦ by ring,
    intervalIntegral.integral_mul_const,
    show (1 / τ) * ((∫ t in (0 : ℝ)..τ, c₀ t * v t) * Real.exp (-k * τ)) =
      ((1 / τ) * ∫ t in (0 : ℝ)..τ, c₀ t * v t) * Real.exp (-k * τ) by ring,
    hcv.isoperim_eq]

end CostFunctional2

/-! ### 3. Bang-Bang Control Class `\mathcal{B}_\tau` -/

section BangBangClass2

/-- Upper-flow phase duration `\mu_v^+ = (L - τ vMin) / (vMax - vMin)`. -/
noncomputable def muVPlus (L τ vMin vMax : ℝ) : ℝ := (L - τ * vMin) / (vMax - vMin)
lemma muVPlus_def (L τ vMin vMax : ℝ) :
    muVPlus L τ vMin vMax = (L - τ * vMin) / (vMax - vMin) := rfl
@[simp, grind =] lemma muVPlus_apply (L τ vMin vMax : ℝ) :
    muVPlus L τ vMin vMax = (L - τ * vMin) / (vMax - vMin) := rfl

/-- Lower-flow phase duration `\mu_v^- = (τ vMax - L) / (vMax - vMin)`. -/
noncomputable def muVMinus (L τ vMin vMax : ℝ) : ℝ := (τ * vMax - L) / (vMax - vMin)
lemma muVMinus_def (L τ vMin vMax : ℝ) :
    muVMinus L τ vMin vMax = (τ * vMax - L) / (vMax - vMin) := rfl
@[simp, grind =] lemma muVMinus_apply (L τ vMin vMax : ℝ) :
    muVMinus L τ vMin vMax = (τ * vMax - L) / (vMax - vMin) := rfl

/-- Switching-regime discriminant `\kappa` separating Case `(i)` (`\kappa \le 0`) and Case `(ii)`
(`\kappa > 0`). -/
noncomputable def kappa2 (L τ cMin cMax cBar vMin vMax vBar : ℝ) : ℝ :=
  τ * vMax * (cBar * vBar - cMax * vMin) + τ * vMin * (cMin * vMax - cBar * vBar) +
    L * (cMax * vMin - cMin * vMax)
lemma kappa2_def (L τ cMin cMax cBar vMin vMax vBar : ℝ) :
    kappa2 L τ cMin cMax cBar vMin vMax vBar =
      τ * vMax * (cBar * vBar - cMax * vMin) + τ * vMin * (cMin * vMax - cBar * vBar) +
        L * (cMax * vMin - cMin * vMax) := rfl
@[simp, grind =] lemma kappa2_apply (L τ cMin cMax cBar vMin vMax vBar : ℝ) :
    kappa2 L τ cMin cMax cBar vMin vMax vBar =
      τ * vMax * (cBar * vBar - cMax * vMin) + τ * vMin * (cMin * vMax - cBar * vBar) +
        L * (cMax * vMin - cMin * vMax) := rfl

/-- Case `(i)` high-concentration phase duration `(τ cBar vBar - L cMin) / (vMin (cMax - cMin))`.
-/
noncomputable def muCPlusCase1 (L τ cMin cMax cBar vMin vBar : ℝ) : ℝ :=
  (τ * cBar * vBar - L * cMin) / (vMin * (cMax - cMin))
lemma muCPlusCase1_def (L τ cMin cMax cBar vMin vBar : ℝ) :
    muCPlusCase1 L τ cMin cMax cBar vMin vBar =
      (τ * cBar * vBar - L * cMin) / (vMin * (cMax - cMin)) := rfl
@[simp, grind =] lemma muCPlusCase1_apply (L τ cMin cMax cBar vMin vBar : ℝ) :
    muCPlusCase1 L τ cMin cMax cBar vMin vBar =
      (τ * cBar * vBar - L * cMin) / (vMin * (cMax - cMin)) := rfl

/-- Case `(ii)` low-concentration phase duration `(L cMax - τ cBar vBar) / (vMax (cMax - cMin))`.
-/
noncomputable def muCMinusCase2 (L τ cMin cMax cBar vMax vBar : ℝ) : ℝ :=
  (L * cMax - τ * cBar * vBar) / (vMax * (cMax - cMin))
lemma muCMinusCase2_def (L τ cMin cMax cBar vMax vBar : ℝ) :
    muCMinusCase2 L τ cMin cMax cBar vMax vBar =
      (L * cMax - τ * cBar * vBar) / (vMax * (cMax - cMin)) := rfl
@[simp, grind =] lemma muCMinusCase2_apply (L τ cMin cMax cBar vMax vBar : ℝ) :
    muCMinusCase2 L τ cMin cMax cBar vMax vBar =
      (L * cMax - τ * cBar * vBar) / (vMax * (cMax - cMin)) := rfl

/-- Optimal high-concentration phase measure `\mu_c^+` across Cases `(i)` and `(ii)`. -/
noncomputable def muCPlus (L τ cMin cMax cBar vMin vMax vBar : ℝ) : ℝ :=
  if kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0 then muCPlusCase1 L τ cMin cMax cBar vMin vBar
  else τ - muCMinusCase2 L τ cMin cMax cBar vMax vBar
lemma muCPlus_def (L τ cMin cMax cBar vMin vMax vBar : ℝ) :
    muCPlus L τ cMin cMax cBar vMin vMax vBar =
      if kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0 then muCPlusCase1 L τ cMin cMax cBar vMin vBar
      else τ - muCMinusCase2 L τ cMin cMax cBar vMax vBar := rfl
@[simp, grind =] lemma muCPlus_apply (L τ cMin cMax cBar vMin vMax vBar : ℝ) :
    muCPlus L τ cMin cMax cBar vMin vMax vBar =
      if kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0 then muCPlusCase1 L τ cMin cMax cBar vMin vBar
      else τ - muCMinusCase2 L τ cMin cMax cBar vMax vBar := rfl

/-- Optimal low-concentration phase measure `\mu_c^-` across Cases `(i)` and `(ii)`. -/
noncomputable def muCMinus (L τ cMin cMax cBar vMin vMax vBar : ℝ) : ℝ :=
  if kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0 then τ - muCPlusCase1 L τ cMin cMax cBar vMin vBar
  else muCMinusCase2 L τ cMin cMax cBar vMax vBar
lemma muCMinus_def (L τ cMin cMax cBar vMin vMax vBar : ℝ) :
    muCMinus L τ cMin cMax cBar vMin vMax vBar =
      if kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0 then
        τ - muCPlusCase1 L τ cMin cMax cBar vMin vBar
      else muCMinusCase2 L τ cMin cMax cBar vMax vBar := rfl
@[simp, grind =] lemma muCMinus_apply (L τ cMin cMax cBar vMin vMax vBar : ℝ) :
    muCMinus L τ cMin cMax cBar vMin vMax vBar =
      if kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0 then
        τ - muCPlusCase1 L τ cMin cMax cBar vMin vBar
      else muCMinusCase2 L τ cMin cMax cBar vMax vBar := rfl

/-- Flow-weighted high-concentration target `\nu^+ = (τ cBar vBar - L cMin)/(cMax - cMin)`. -/
noncomputable def nuPlus (L τ cMin cMax cBar vBar : ℝ) : ℝ :=
  (τ * cBar * vBar - L * cMin) / (cMax - cMin)
lemma nuPlus_def (L τ cMin cMax cBar vBar : ℝ) :
    nuPlus L τ cMin cMax cBar vBar = (τ * cBar * vBar - L * cMin) / (cMax - cMin) := rfl
@[simp, grind =] lemma nuPlus_apply (L τ cMin cMax cBar vBar : ℝ) :
    nuPlus L τ cMin cMax cBar vBar = (τ * cBar * vBar - L * cMin) / (cMax - cMin) := rfl

/-- Flow-weighted low-concentration target `\nu^- = (L cMax - τ cBar vBar)/(cMax - cMin)`. -/
noncomputable def nuMinus (L τ cMin cMax cBar vBar : ℝ) : ℝ :=
  (L * cMax - τ * cBar * vBar) / (cMax - cMin)
lemma nuMinus_def (L τ cMin cMax cBar vBar : ℝ) :
    nuMinus L τ cMin cMax cBar vBar = (L * cMax - τ * cBar * vBar) / (cMax - cMin) := rfl
@[simp, grind =] lemma nuMinus_apply (L τ cMin cMax cBar vBar : ℝ) :
    nuMinus L τ cMin cMax cBar vBar = (L * cMax - τ * cBar * vBar) / (cMax - cMin) := rfl

lemma muVPlus_add_muVMinus (L τ : ℝ) {vMin vMax : ℝ} (hv : vMin ≠ vMax) :
    muVPlus L τ vMin vMax + muVMinus L τ vMin vMax = τ := by
  simp only [muVPlus_apply, muVMinus_apply]; field_simp [sub_ne_zero.2 hv.symm]; ring

lemma muCPlus_add_muCMinus (L τ cMin cMax cBar vMin vMax vBar : ℝ) :
    muCPlus L τ cMin cMax cBar vMin vMax vBar +
      muCMinus L τ cMin cMax cBar vMin vMax vBar = τ := by
  simp only [muCPlus_apply, muCMinus_apply]; split_ifs <;> ring

lemma nuPlus_add_nuMinus (L τ : ℝ) {cMin cMax : ℝ} (hc : cMin ≠ cMax) (cBar vBar : ℝ) :
    nuPlus L τ cMin cMax cBar vBar + nuMinus L τ cMin cMax cBar vBar = L := by
  simp only [nuPlus_apply, nuMinus_apply]; field_simp [sub_ne_zero.2 hc.symm]; ring

lemma muCPlusCase1_sub_muVMinus_mul (L τ : ℝ) {cMin cMax vMin vMax : ℝ}
    (hc : cMin ≠ cMax) (hv0 : vMin ≠ 0) (hv : vMin ≠ vMax) (cBar vBar : ℝ) :
    (muCPlusCase1 L τ cMin cMax cBar vMin vBar - muVMinus L τ vMin vMax) *
        vMin * (cMax - cMin) * (vMax - vMin) =
      kappa2 L τ cMin cMax cBar vMin vMax vBar := by
  simp only [muCPlusCase1_apply, muVMinus_apply, kappa2_apply]
  field_simp [sub_ne_zero.2 hc.symm, hv0, sub_ne_zero.2 hv.symm]; ring

lemma muVPlus_sub_muCMinusCase2_mul (L τ : ℝ) {cMin cMax vMin vMax : ℝ}
    (hc : cMin ≠ cMax) (hv0 : vMax ≠ 0) (hv : vMin ≠ vMax) (cBar vBar : ℝ) :
    (muVPlus L τ vMin vMax - muCMinusCase2 L τ cMin cMax cBar vMax vBar) *
        vMax * (cMax - cMin) * (vMax - vMin) =
      kappa2 L τ cMin cMax cBar vMin vMax vBar := by
  simp only [muVPlus_apply, muCMinusCase2_apply, kappa2_apply]
  field_simp [sub_ne_zero.2 hc.symm, hv0, sub_ne_zero.2 hv.symm]; ring

private lemma muV_bounds {L τ vMin vMax : ℝ} (hv : vMin < vMax)
    (hL : L ∈ Icc (vMin * τ) (vMax * τ)) :
    0 ≤ muVPlus L τ vMin vMax ∧ muVPlus L τ vMin vMax ≤ τ ∧
      0 ≤ muVMinus L τ vMin vMax ∧ muVMinus L τ vMin vMax ≤ τ := by
  have hv_pos : 0 < vMax - vMin := sub_pos.2 hv
  refine ⟨div_nonneg (by linarith [hL.1]) hv_pos.le, (div_le_iff₀ hv_pos).2 (by linarith [hL.2]),
    div_nonneg (by linarith [hL.2]) hv_pos.le, (div_le_iff₀ hv_pos).2 (by linarith [hL.1])⟩

/-- Case `(i)` parameter ordering and weighted identity: when `κ ≤ 0`,
`0 ≤ μ_c^+ ≤ μ_v^- ≤ τ` and `μ_c^+ vMin = ν⁺`. -/
theorem muCPlus_case1_bounds {L τ cMin cMax cBar vMin vMax vBar : ℝ}
    (hτ : 0 < τ) (hc : cMin < cMax) (hv0 : 0 < vMin) (hv : vMin < vMax)
    (hL : L ∈ Icc (vMin * τ) (vMax * τ)) (hstar : cBar * vBar * τ / L ∈ Icc cMin cMax)
    (hkap : kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0) :
    0 ≤ muCPlus L τ cMin cMax cBar vMin vMax vBar ∧
      muCPlus L τ cMin cMax cBar vMin vMax vBar ≤ muVMinus L τ vMin vMax ∧
      muVMinus L τ vMin vMax ≤ τ ∧
      muCPlus L τ cMin cMax cBar vMin vMax vBar * vMin = nuPlus L τ cMin cMax cBar vBar := by
  have hL_pos : 0 < L := (mul_pos hv0 hτ).trans_le hL.1
  have hden : 0 < vMin * (cMax - cMin) * (vMax - vMin) :=
    mul_pos (mul_pos hv0 (sub_pos.2 hc)) (sub_pos.2 hv)
  have hmul' : (muCPlusCase1 L τ cMin cMax cBar vMin vBar - muVMinus L τ vMin vMax) *
      (vMin * (cMax - cMin) * (vMax - vMin)) ≤ 0 := by
    rw [← mul_assoc, ← mul_assoc, muCPlusCase1_sub_muVMinus_mul L τ hc.ne hv0.ne' hv.ne]; exact hkap
  rw [muCPlus_apply]; simp only [hkap, ↓reduceIte, muCPlusCase1_apply]
  refine ⟨div_nonneg (by nlinarith [(le_div_iff₀ hL_pos).1 hstar.1])
      (mul_pos hv0 (sub_pos.2 hc)).le,
    sub_nonpos.1 (nonpos_of_mul_nonpos_left hmul' hden), (muV_bounds hv hL).2.2.2, ?_⟩
  rw [nuPlus_apply]; field_simp [hv0.ne', (sub_pos.2 hc).ne']

/-- Case `(ii)` parameter ordering and weighted identity: when `0 < κ`,
`0 ≤ μ_c^- < μ_v^+ ≤ τ` and `μ_c^- vMax = ν⁻`. -/
theorem muCMinus_case2_bounds {L τ cMin cMax cBar vMin vMax vBar : ℝ}
    (hτ : 0 < τ) (hc : cMin < cMax) (hv0 : 0 < vMin) (hv : vMin < vMax)
    (hL : L ∈ Icc (vMin * τ) (vMax * τ)) (hstar : cBar * vBar * τ / L ∈ Icc cMin cMax)
    (hkap : 0 < kappa2 L τ cMin cMax cBar vMin vMax vBar) :
    0 ≤ muCMinus L τ cMin cMax cBar vMin vMax vBar ∧
      muCMinus L τ cMin cMax cBar vMin vMax vBar < muVPlus L τ vMin vMax ∧
      muVPlus L τ vMin vMax ≤ τ ∧
      muCMinus L τ cMin cMax cBar vMin vMax vBar * vMax = nuMinus L τ cMin cMax cBar vBar := by
  have hL_pos : 0 < L := (mul_pos hv0 hτ).trans_le hL.1
  have hvMax : 0 < vMax := hv0.trans hv
  have hden : 0 < vMax * (cMax - cMin) * (vMax - vMin) :=
    mul_pos (mul_pos hvMax (sub_pos.2 hc)) (sub_pos.2 hv)
  have hmul' : 0 < (muVPlus L τ vMin vMax - muCMinusCase2 L τ cMin cMax cBar vMax vBar) *
      (vMax * (cMax - cMin) * (vMax - vMin)) := by
    rw [← mul_assoc, ← mul_assoc, muVPlus_sub_muCMinusCase2_mul L τ hc.ne hvMax.ne' hv.ne]
    exact hkap
  rw [muCMinus_apply]; simp only [hkap.not_ge, ↓reduceIte, muCMinusCase2_apply]
  refine ⟨div_nonneg (by nlinarith [(div_le_iff₀ hL_pos).1 hstar.2])
      (mul_pos hvMax (sub_pos.2 hc)).le,
    sub_pos.1 (pos_of_mul_pos_left hmul' hden.le), (muV_bounds hv hL).2.1, ?_⟩
  rw [nuMinus_apply]; field_simp [hvMax.ne', (sub_pos.2 hc).ne']

private lemma muC_bounds {L τ cMin cMax cBar vMin vMax vBar : ℝ}
    (hτ : 0 < τ) (hc : cMin < cMax) (hv0 : 0 < vMin) (hv : vMin < vMax)
    (hL : L ∈ Icc (vMin * τ) (vMax * τ)) (hstar : cBar * vBar * τ / L ∈ Icc cMin cMax) :
    0 ≤ muCPlus L τ cMin cMax cBar vMin vMax vBar ∧
      muCPlus L τ cMin cMax cBar vMin vMax vBar ≤ τ ∧
      0 ≤ muCMinus L τ cMin cMax cBar vMin vMax vBar ∧
      muCMinus L τ cMin cMax cBar vMin vMax vBar ≤ τ := by
  have hsum := muCPlus_add_muCMinus L τ cMin cMax cBar vMin vMax vBar
  by_cases hkap : kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0
  · obtain ⟨hp0, hpv, hvτ, _⟩ := muCPlus_case1_bounds hτ hc hv0 hv hL hstar hkap
    exact ⟨hp0, hpv.trans hvτ, by linarith, by linarith⟩
  · obtain ⟨hm0, hmv, hvτ, _⟩ := muCMinus_case2_bounds hτ hc hv0 hv hL hstar (not_le.1 hkap)
    exact ⟨by linarith, by linarith, hm0, hmv.le.trans hvτ⟩

/-- Bang-bang control class `\mathcal{B}_\tau` of coupled two-level periodic strategies `(c, v)`
achieving maximal overlap of `(C_max, v_min)` (or disjoint `(C_min, v_min)` in Case `(ii)`). -/
def InClassBTau (L τ cMin cMax cBar vMin vMax vBar : ℝ) (c v : ℝ → ℝ) : Prop :=
  ∃ APlus AMinus BPlus BMinus : Set ℝ, NullMeasurableSet APlus volume ∧
    NullMeasurableSet AMinus volume ∧ NullMeasurableSet BPlus volume ∧
    NullMeasurableSet BMinus volume ∧ APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧ BPlus ⊆ Ico 0 τ ∧
    BMinus ⊆ Ico 0 τ ∧ volume (APlus ∩ AMinus) = 0 ∧ volume (APlus ∪ AMinus) = ENNReal.ofReal τ ∧
    volume APlus = ENNReal.ofReal (muCPlus L τ cMin cMax cBar vMin vMax vBar) ∧
    volume AMinus = ENNReal.ofReal (muCMinus L τ cMin cMax cBar vMin vMax vBar) ∧
    volume (BPlus ∩ BMinus) = 0 ∧ volume (BPlus ∪ BMinus) = ENNReal.ofReal τ ∧
    volume BPlus = ENNReal.ofReal (muVPlus L τ vMin vMax) ∧
    volume BMinus = ENNReal.ofReal (muVMinus L τ vMin vMax) ∧
    c = bangCtrl τ cMin cMax AMinus ∧ v = bangCtrl τ vMin vMax BMinus ∧
    if kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0 then APlus ∩ BPlus = ∅ else AMinus ∩ BMinus = ∅
lemma inClassBTau_def (L τ cMin cMax cBar vMin vMax vBar : ℝ) (c v : ℝ → ℝ) :
    InClassBTau L τ cMin cMax cBar vMin vMax vBar c v ↔
      ∃ APlus AMinus BPlus BMinus : Set ℝ, NullMeasurableSet APlus volume ∧
        NullMeasurableSet AMinus volume ∧ NullMeasurableSet BPlus volume ∧
        NullMeasurableSet BMinus volume ∧ APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧
        BPlus ⊆ Ico 0 τ ∧ BMinus ⊆ Ico 0 τ ∧ volume (APlus ∩ AMinus) = 0 ∧
        volume (APlus ∪ AMinus) = ENNReal.ofReal τ ∧
        volume APlus = ENNReal.ofReal (muCPlus L τ cMin cMax cBar vMin vMax vBar) ∧
        volume AMinus = ENNReal.ofReal (muCMinus L τ cMin cMax cBar vMin vMax vBar) ∧
        volume (BPlus ∩ BMinus) = 0 ∧ volume (BPlus ∪ BMinus) = ENNReal.ofReal τ ∧
        volume BPlus = ENNReal.ofReal (muVPlus L τ vMin vMax) ∧
        volume BMinus = ENNReal.ofReal (muVMinus L τ vMin vMax) ∧
        c = bangCtrl τ cMin cMax AMinus ∧ v = bangCtrl τ vMin vMax BMinus ∧
        if kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0 then
          APlus ∩ BPlus = ∅ else AMinus ∩ BMinus = ∅ := Iff.rfl
@[simp, grind =]
lemma inClassBTau_iff (L τ cMin cMax cBar vMin vMax vBar : ℝ) (c v : ℝ → ℝ) :
    InClassBTau L τ cMin cMax cBar vMin vMax vBar c v ↔
      ∃ APlus AMinus BPlus BMinus : Set ℝ, NullMeasurableSet APlus volume ∧
        NullMeasurableSet AMinus volume ∧ NullMeasurableSet BPlus volume ∧
        NullMeasurableSet BMinus volume ∧ APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧
        BPlus ⊆ Ico 0 τ ∧ BMinus ⊆ Ico 0 τ ∧ volume (APlus ∩ AMinus) = 0 ∧
        volume (APlus ∪ AMinus) = ENNReal.ofReal τ ∧
        volume APlus = ENNReal.ofReal (muCPlus L τ cMin cMax cBar vMin vMax vBar) ∧
        volume AMinus = ENNReal.ofReal (muCMinus L τ cMin cMax cBar vMin vMax vBar) ∧
        volume (BPlus ∩ BMinus) = 0 ∧ volume (BPlus ∪ BMinus) = ENNReal.ofReal τ ∧
        volume BPlus = ENNReal.ofReal (muVPlus L τ vMin vMax) ∧
        volume BMinus = ENNReal.ofReal (muVMinus L τ vMin vMax) ∧
        c = bangCtrl τ cMin cMax AMinus ∧ v = bangCtrl τ vMin vMax BMinus ∧
        if kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0 then
          APlus ∩ BPlus = ∅ else AMinus ∩ BMinus = ∅ := Iff.rfl

private lemma bangCtrl_basic_props {τ a b : ℝ} {S : Set ℝ}
    (hτ : 0 < τ) (hab : a ≤ b) (hS : NullMeasurableSet S volume) :
    Function.Periodic (bangCtrl τ a b S) τ ∧
      AEStronglyMeasurable (bangCtrl τ a b S) volume ∧
      ∀ t, bangCtrl τ a b S t ∈ Icc a b := by
  classical
  refine ⟨by rw [bangCtrl_def]; exact PeriodicExtension.periodic_periodicExtend hτ.ne' _, ?_, ?_⟩
  · obtain ⟨B, _, hB_meas, hB_ae⟩ := hS.exists_measurable_subset_ae_eq
    have hm : AEStronglyMeasurable
        (fun t ↦ S.indicator (fun _ ↦ a) t + Sᶜ.indicator (fun _ ↦ b) t)
        (volume.restrict (Ico 0 τ)) := by
      have h1 := (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ a)
        volume).indicator hB_meas
      have h2 := (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ b)
        volume).indicator hB_meas.compl
      refine (h1.add h2).restrict.congr (ae_restrict_of_ae ?_)
      filter_upwards [hB_ae] with t ht
      by_cases htB : t ∈ B
      · have htS : t ∈ S := by rwa [← ht]
        simp [htB, htS]
      · have htS : t ∉ S := by rwa [← ht]
        simp [htB, htS]
    rw [bangCtrl_def]; exact aestronglyMeasurable_periodicExtend_Ico hτ hm
  · intro t; rw [bangCtrl_apply, PeriodicExtension.periodicExtend_apply]
    set w := PeriodicExtension.periodicWrap 0 τ t
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw, Set.indicator_of_notMem (by simp [hw]), add_zero]
      exact ⟨le_rfl, hab⟩
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_mem (by simp [hw]), zero_add]
      exact ⟨hab, le_rfl⟩

private lemma partition_Ico_ae {τ : ℝ} {APlus AMinus : Set ℝ}
    (hAp_null : NullMeasurableSet APlus volume) (hAm_null : NullMeasurableSet AMinus volume)
    (hAp_sub : APlus ⊆ Ico 0 τ) (hAm_sub : AMinus ⊆ Ico 0 τ)
    (hinter : volume (APlus ∩ AMinus) = 0) (hunion : volume (APlus ∪ AMinus) = ENNReal.ofReal τ) :
    (∀ᵐ t ∂volume.restrict (Ico 0 τ), t ∈ APlus ∪ AMinus) ∧
      (∀ᵐ t ∂volume.restrict (Ico 0 τ), t ∉ APlus ∩ AMinus) := by
  refine ⟨?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ico, ae_iff]
    have h0 : volume (Ico 0 τ \ (APlus ∪ AMinus)) = 0 := by
      rw [measure_sdiff (union_subset hAp_sub hAm_sub) (hAp_null.union hAm_null)
        ((measure_mono (union_subset hAp_sub hAm_sub)).trans_lt measure_Ico_lt_top).ne,
        Real.volume_Ico, sub_zero, hunion, tsub_self]
    exact measure_mono_null (fun t ht ↦ by simp only [mem_ofPred_eq, not_imp] at ht; exact ht) h0
  · rw [ae_iff]
    exact measure_mono_null (fun t ht ↦ by simpa using ht)
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hinter) bot_le)

private lemma ae_restrict_Ico_imp {τ : ℝ} {S : Set ℝ} {P : ℝ → Prop}
    (hS : NullMeasurableSet S volume) (hP : ∀ᵐ t ∂volume.restrict S, P t) :
    ∀ᵐ t ∂volume.restrict (Ico 0 τ), t ∈ S → P t := by
  obtain ⟨B, _, hB_meas, hB_ae⟩ := hS.exists_measurable_subset_ae_eq
  have hPB : ∀ᵐ t ∂volume.restrict B, P t := Measure.restrict_congr_set hB_ae ▸ hP
  rw [ae_restrict_iff' hB_meas] at hPB
  filter_upwards [ae_restrict_of_ae hPB, ae_restrict_of_ae hB_ae] with t htB ht_eq htS
  exact htB (by rwa [ht_eq])

private lemma integral_Ico_three_piece {τ : ℝ} {S₁ S₂ : Set ℝ} {m₁ m₂ v₁ v₂ v₃ : ℝ} {g : ℝ → ℝ}
    (hS₁_m : MeasurableSet S₁) (hS₂_m : MeasurableSet S₂)
    (hS₁_s : S₁ ⊆ Ico 0 τ) (hS₂_s : S₂ ⊆ Ico 0 τ) (hdisj : Disjoint S₁ S₂)
    (hm₁_nn : 0 ≤ m₁) (hm₂_nn : 0 ≤ m₂) (hm₁₂ : m₁ + m₂ ≤ τ)
    (hvol₁ : volume S₁ = ENNReal.ofReal m₁) (hvol₂ : volume S₂ = ENNReal.ofReal m₂)
    (hg₁ : ∀ᵐ t ∂volume.restrict S₁, g t = v₁) (hg₂ : ∀ᵐ t ∂volume.restrict S₂, g t = v₂)
    (hg₃ : ∀ᵐ t ∂volume.restrict (Ico 0 τ \ (S₁ ∪ S₂)), g t = v₃) :
    ∫ t in Ico 0 τ, g t = m₁ * v₁ + m₂ * v₂ + (τ - (m₁ + m₂)) * v₃ := by
  let S₃ : Set ℝ := Ico 0 τ \ (S₁ ∪ S₂)
  have hS₃_m : MeasurableSet S₃ := measurableSet_Ico.diff (hS₁_m.union hS₂_m)
  have h12_s : S₁ ∪ S₂ ⊆ Ico 0 τ := union_subset hS₁_s hS₂_s
  have hvol₁₂ : volume (S₁ ∪ S₂) = ENNReal.ofReal (m₁ + m₂) := by
    rw [measure_union hdisj hS₂_m, hvol₁, hvol₂, ← ENNReal.ofReal_add hm₁_nn hm₂_nn]
  have hvol₃ : volume S₃ = ENNReal.ofReal (τ - (m₁ + m₂)) := by
    rw [measure_sdiff h12_s (hS₁_m.union hS₂_m).nullMeasurableSet
      ((measure_mono h12_s).trans_lt measure_Ico_lt_top).ne,
      Real.volume_Ico, sub_zero, hvol₁₂, ← ENNReal.ofReal_sub _ (add_nonneg hm₁_nn hm₂_nn)]
  have hint : ∀ {S : Set ℝ} {val : ℝ}, S ⊆ Ico 0 τ → (∀ᵐ t ∂volume.restrict S, g t = val) →
      IntegrableOn g S volume := fun hSs hgS ↦
    Integrable.congr (integrableOn_const (C := _)
      (hs := ((measure_mono hSs).trans_lt measure_Ico_lt_top).ne)) (hgS.mono fun _ h ↦ h.symm)
  have hsplit : ∫ t in Ico 0 τ, g t = (∫ t in S₁, g t) + (∫ t in S₂, g t) + ∫ t in S₃, g t := by
    have hu1 := setIntegral_union hdisj hS₂_m (hint hS₁_s hg₁) (hint hS₂_s hg₂)
    have hu2 := setIntegral_union disjoint_sdiff_self_right hS₃_m
      ((hint hS₁_s hg₁).union (hint hS₂_s hg₂)) (hint sdiff_subset hg₃)
    rw [union_sdiff_cancel h12_s] at hu2; linarith
  have hi : ∀ {S : Set ℝ} {m val : ℝ}, 0 ≤ m → volume S = ENNReal.ofReal m →
      (∀ᵐ t ∂volume.restrict S, g t = val) → ∫ t in S, g t = m * val := fun hm hv hg ↦ by
    rw [integral_congr_ae hg, setIntegral_const, smul_eq_mul, Measure.real, hv,
      ENNReal.toReal_ofReal hm]
  rw [hsplit, hi hm₁_nn hvol₁ hg₁, hi hm₂_nn hvol₂ hg₂, hi (sub_nonneg.2 hm₁₂) hvol₃ hg₃]

private lemma integral_Ico_inClassBTau_comp {L τ cMin cMax cBar vMin vMax vBar : ℝ}
    {c v : ℝ → ℝ} (hτ : 0 < τ) (hc : cMin < cMax) (hv0 : 0 < vMin) (hv : vMin < vMax)
    (hL : L ∈ Icc (vMin * τ) (vMax * τ)) (hstar : cBar * vBar * τ / L ∈ Icc cMin cMax)
    (hcB : InClassBTau L τ cMin cMax cBar vMin vMax vBar c v) (f : ℝ → ℝ) :
    ∫ t in Ico 0 τ, f (c t) * v t =
      nuPlus L τ cMin cMax cBar vBar * f cMax + nuMinus L τ cMin cMax cBar vBar * f cMin := by
  rcases (inClassBTau_iff _ _ _ _ _ _ _ _ _ _).1 hcB with
    ⟨APlus, AMinus, BPlus, BMinus, hAp_n, hAm_n, hBp_n, hBm_n, hAp_s, hAm_s, hBp_s, hBm_s,
      hA_int, hA_uni, hAp_v, hAm_v, hB_int, hB_uni, hBp_v, hBm_v, rfl, rfl, hkap_set⟩
  obtain ⟨hA_ae_u, hA_ae_d⟩ := partition_Ico_ae hAp_n hAm_n hAp_s hAm_s hA_int hA_uni
  obtain ⟨hB_ae_u, hB_ae_d⟩ := partition_Ico_ae hBp_n hBm_n hBp_s hBm_s hB_int hB_uni
  have hv_b := muV_bounds hv hL; have hc_b := muC_bounds hτ hc hv0 hv hL hstar
  have hsum_v := muVPlus_add_muVMinus L τ hv.ne
  have hL_eq : muVPlus L τ vMin vMax * vMax + muVMinus L τ vMin vMax * vMin = L := by
    simp only [muVPlus_apply, muVMinus_apply]; field_simp [(sub_pos.2 hv).ne']; ring
  have hnu_sum := nuPlus_add_nuMinus L τ hc.ne cBar vBar
  have hmem : ∀ {S : Set ℝ}, S ⊆ Ico 0 τ → ∀ᵐ t ∂volume.restrict S, t ∈ Ico 0 τ := fun hSs ↦
    ae_restrict_of_ae_restrict_of_subset hSs (ae_restrict_mem measurableSet_Ico)
  by_cases hkap : kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0
  · simp only [hkap, ↓reduceIte] at hkap_set
    obtain ⟨_, _, _, hnu⟩ := muCPlus_case1_bounds hτ hc hv0 hv hL hstar hkap
    obtain ⟨A₁, hA₁_sub, hA₁_m, hA₁_ae⟩ := hAp_n.exists_measurable_subset_ae_eq
    obtain ⟨B₁, hB₁_sub, hB₁_m, hB₁_ae⟩ := hBp_n.exists_measurable_subset_ae_eq
    have hA₁_s : A₁ ⊆ Ico 0 τ := hA₁_sub.trans hAp_s
    have hB₁_s : B₁ ⊆ Ico 0 τ := hB₁_sub.trans hBp_s
    have hdisj : Disjoint A₁ B₁ := Set.disjoint_left.2 fun t htA htB ↦
      Set.eq_empty_iff_forall_notMem.1 hkap_set t ⟨hA₁_sub htA, hB₁_sub htB⟩
    have hae_A₁ : ∀ᵐ t ∂volume.restrict A₁,
        f (bangCtrl τ cMin cMax AMinus t) * bangCtrl τ vMin vMax BMinus t = f cMax * vMin := by
      filter_upwards [hmem hA₁_s, ae_restrict_mem hA₁_m,
        ae_restrict_of_ae_restrict_of_subset hA₁_s hA_ae_d,
        ae_restrict_of_ae_restrict_of_subset hA₁_s hB_ae_u] with t ht htA₁ hAd hBu
      have htBm : t ∈ BMinus := hBu.resolve_left fun htBp ↦
        Set.eq_empty_iff_forall_notMem.1 hkap_set t ⟨hA₁_sub htA₁, htBp⟩
      rw [bangCtrl_eq_of_notMem_Ico hτ ht fun h ↦ hAd ⟨hA₁_sub htA₁, h⟩,
        bangCtrl_eq_of_mem_Ico hτ ht htBm]
    have hae_B₁ : ∀ᵐ t ∂volume.restrict B₁,
        f (bangCtrl τ cMin cMax AMinus t) * bangCtrl τ vMin vMax BMinus t = f cMin * vMax := by
      filter_upwards [hmem hB₁_s, ae_restrict_mem hB₁_m,
        ae_restrict_of_ae_restrict_of_subset hB₁_s hB_ae_d,
        ae_restrict_of_ae_restrict_of_subset hB₁_s hA_ae_u] with t ht htB₁ hBd hAu
      have htAm : t ∈ AMinus := hAu.resolve_left fun htAp ↦
        Set.eq_empty_iff_forall_notMem.1 hkap_set t ⟨htAp, hB₁_sub htB₁⟩
      rw [bangCtrl_eq_of_mem_Ico hτ ht htAm,
        bangCtrl_eq_of_notMem_Ico hτ ht fun h ↦ hBd ⟨hB₁_sub htB₁, h⟩]
    have hae_3 : ∀ᵐ t ∂volume.restrict (Ico 0 τ \ (A₁ ∪ B₁)),
        f (bangCtrl τ cMin cMax AMinus t) * bangCtrl τ vMin vMax BMinus t = f cMin * vMin := by
      filter_upwards [ae_restrict_mem (measurableSet_Ico.diff (hA₁_m.union hB₁_m)),
        ae_restrict_of_ae_restrict_of_subset sdiff_subset hA_ae_u,
        ae_restrict_of_ae_restrict_of_subset sdiff_subset hB_ae_u,
        ae_restrict_of_ae hA₁_ae, ae_restrict_of_ae hB₁_ae] with
        t ⟨ht, hnot⟩ hAu hBu hAe hBe
      rw [bangCtrl_eq_of_mem_Ico hτ ht (hAu.resolve_left fun h ↦ hnot (Or.inl (by rwa [hAe]))),
        bangCtrl_eq_of_mem_Ico hτ ht (hBu.resolve_left fun h ↦ hnot (Or.inr (by rwa [hBe])))]
    rw [integral_Ico_three_piece hA₁_m hB₁_m hA₁_s hB₁_s hdisj hc_b.1 hv_b.1
      (by linarith) ((measure_congr hA₁_ae).trans hAp_v) ((measure_congr hB₁_ae).trans hBp_v)
      hae_A₁ hae_B₁ hae_3]
    linear_combination (f cMax - f cMin) * hnu + f cMin * hL_eq - f cMin * hnu_sum -
      vMin * f cMin * hsum_v
  · simp only [hkap, ↓reduceIte] at hkap_set
    obtain ⟨_, _, _, hnu⟩ := muCMinus_case2_bounds hτ hc hv0 hv hL hstar (not_le.1 hkap)
    obtain ⟨A₂, hA₂_sub, hA₂_m, hA₂_ae⟩ := hAm_n.exists_measurable_subset_ae_eq
    obtain ⟨B₂, hB₂_sub, hB₂_m, hB₂_ae⟩ := hBm_n.exists_measurable_subset_ae_eq
    have hA₂_s : A₂ ⊆ Ico 0 τ := hA₂_sub.trans hAm_s
    have hB₂_s : B₂ ⊆ Ico 0 τ := hB₂_sub.trans hBm_s
    have hdisj : Disjoint A₂ B₂ := Set.disjoint_left.2 fun t htA htB ↦
      Set.eq_empty_iff_forall_notMem.1 hkap_set t ⟨hA₂_sub htA, hB₂_sub htB⟩
    have hae_A₂ : ∀ᵐ t ∂volume.restrict A₂,
        f (bangCtrl τ cMin cMax AMinus t) * bangCtrl τ vMin vMax BMinus t = f cMin * vMax := by
      filter_upwards [hmem hA₂_s, ae_restrict_mem hA₂_m] with t ht htA₂
      rw [bangCtrl_eq_of_mem_Ico hτ ht (hA₂_sub htA₂), bangCtrl_eq_of_notMem_Ico hτ ht
        fun htBm ↦ Set.eq_empty_iff_forall_notMem.1 hkap_set t ⟨hA₂_sub htA₂, htBm⟩]
    have hae_B₂ : ∀ᵐ t ∂volume.restrict B₂,
        f (bangCtrl τ cMin cMax AMinus t) * bangCtrl τ vMin vMax BMinus t = f cMax * vMin := by
      filter_upwards [hmem hB₂_s, ae_restrict_mem hB₂_m] with t ht htB₂
      rw [bangCtrl_eq_of_notMem_Ico hτ ht fun htAm ↦
          Set.eq_empty_iff_forall_notMem.1 hkap_set t ⟨htAm, hB₂_sub htB₂⟩,
        bangCtrl_eq_of_mem_Ico hτ ht (hB₂_sub htB₂)]
    have hae_3 : ∀ᵐ t ∂volume.restrict (Ico 0 τ \ (A₂ ∪ B₂)),
        f (bangCtrl τ cMin cMax AMinus t) * bangCtrl τ vMin vMax BMinus t = f cMax * vMax := by
      filter_upwards [ae_restrict_mem (measurableSet_Ico.diff (hA₂_m.union hB₂_m)),
        ae_restrict_of_ae hA₂_ae, ae_restrict_of_ae hB₂_ae] with t ⟨ht, hnot⟩ hAe hBe
      rw [bangCtrl_eq_of_notMem_Ico hτ ht fun h ↦ hnot (Or.inl (by rwa [hAe])),
        bangCtrl_eq_of_notMem_Ico hτ ht fun h ↦ hnot (Or.inr (by rwa [hBe]))]
    rw [integral_Ico_three_piece hA₂_m hB₂_m hA₂_s hB₂_s hdisj hc_b.2.2.1 hv_b.2.2.1
      (by linarith) ((measure_congr hA₂_ae).trans hAm_v) ((measure_congr hB₂_ae).trans hBm_v)
      hae_A₂ hae_B₂ hae_3]
    linear_combination (f cMin - f cMax) * hnu + f cMax * hL_eq - f cMax * hnu_sum -
      vMax * f cMax * hsum_v

/-- Every bang-bang pair `(c, v) ∈ \mathcal{B}_\tau` belongs to the admissible class
`\mathcal{V}_\tau`. -/
theorem isAdmissibleCtrl2_inClassBTau {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hτ : 0 < τ) (hc : cMin < cMax) (hv0 : 0 < vMin) (hv : vMin < vMax)
    (hL : L ∈ Icc (vMin * τ) (vMax * τ)) (hstar : cBar * vBar * τ / L ∈ Icc cMin cMax)
    (hcB : InClassBTau L τ cMin cMax cBar vMin vMax vBar c v) :
    IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v := by
  have hint_cv := integral_Ico_inClassBTau_comp hτ hc hv0 hv hL hstar hcB id
  have hint_v := integral_Ico_inClassBTau_comp hτ hc hv0 hv hL hstar hcB (fun _ ↦ 1)
  simp only [id_eq] at hint_cv; simp only [one_mul, mul_one] at hint_v
  rcases (inClassBTau_iff _ _ _ _ _ _ _ _ _ _).1 hcB with
    ⟨_, AMinus, _, BMinus, _, hAm_n, _, hBm_n, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, _⟩
  obtain ⟨hc_per, hc_meas, hc_bd⟩ := bangCtrl_basic_props hτ hc.le hAm_n
  obtain ⟨hv_per, hv_meas, hv_bd⟩ := bangCtrl_basic_props hτ hv.le hBm_n
  refine ⟨hc_per, hc_meas, hc_bd, hv_per, hv_meas, hv_bd, ?_, ?_⟩
  · rw [intervalIntegral.integral_of_le hτ.le, ← integral_Ico_eq_integral_Ioc, hint_cv]
    simp only [nuPlus_apply, nuMinus_apply]; field_simp [hτ.ne', (sub_pos.2 hc).ne']; ring
  · rw [intervalIntegral.integral_of_le hτ.le, ← integral_Ico_eq_integral_Ioc, hint_v,
      nuPlus_add_nuMinus L τ hc.ne cBar vBar]

/-- Exact closed-form cost for any bang-bang pair `(cB, vB) ∈ \mathcal{B}_\tau` when `n ≠ 1`:
`cost2 L k n τ cB vB = (1 / τ) * (nuPlus * psiFn τ k n cMax + nuMinus * psiFn τ k n cMin)`. -/
theorem cost2_inClassBTau_eq {L k n τ cMin cMax cBar vMin vMax vBar : ℝ} {cB vB : ℝ → ℝ}
    (hτ : 0 < τ) (hc : cMin < cMax) (hv0 : 0 < vMin) (hv : vMin < vMax)
    (hL : L ∈ Icc (vMin * τ) (vMax * τ)) (hstar : cBar * vBar * τ / L ∈ Icc cMin cMax)
    (hn : n ≠ 1) (hcB : InClassBTau L τ cMin cMax cBar vMin vMax vBar cB vB) :
    cost2 L k n τ cB vB =
      (1 / τ) * (nuPlus L τ cMin cMax cBar vBar * psiFn τ k n cMax +
        nuMinus L τ cMin cMax cBar vBar * psiFn τ k n cMin) := by
  have hadm := isAdmissibleCtrl2_inClassBTau hτ hc hv0 hv hL hstar hcB
  rw [lemma_cost_ne_one_Ico hτ.le hn hv0 hadm.v_aestronglyMeasurable
    (Eventually.of_forall hadm.v_bounds) hadm.v_periodic hadm.v_integral_eq hadm.c_periodic,
    integral_Ico_inClassBTau_comp hτ hc hv0 hv hL hstar hcB (psiFn τ k n)]

/-- All bang-bang control pairs in `\mathcal{B}_\tau` yield the exact same cost functional value.
-/
theorem inClassBTau_cost2_eq {L k n τ cMin cMax cBar vMin vMax vBar : ℝ}
    {c₁ v₁ c₂ v₂ : ℝ → ℝ}
    (hτ : 0 < τ) (hc : cMin < cMax) (hv0 : 0 < vMin) (hv : vMin < vMax)
    (hL : L ∈ Icc (vMin * τ) (vMax * τ)) (hstar : cBar * vBar * τ / L ∈ Icc cMin cMax)
    (hc₁ : InClassBTau L τ cMin cMax cBar vMin vMax vBar c₁ v₁)
    (hc₂ : InClassBTau L τ cMin cMax cBar vMin vMax vBar c₂ v₂) :
    cost2 L k n τ c₁ v₁ = cost2 L k n τ c₂ v₂ := by
  by_cases hn : n = 1
  · subst hn
    rw [cost2_one_eq L k hv0 (isAdmissibleCtrl2_inClassBTau hτ hc hv0 hv hL hstar hc₁),
      cost2_one_eq L k hv0 (isAdmissibleCtrl2_inClassBTau hτ hc hv0 hv hL hstar hc₂)]
  · rw [cost2_inClassBTau_eq hτ hc hv0 hv hL hstar hn hc₁,
      cost2_inClassBTau_eq hτ hc hv0 hv hL hstar hn hc₂]

/-- Canonical single-switching representative of `\mathcal{B}_\tau`: `c` is `cMax` on `[0, μ_c^+)`
and `cMin` on `[μ_c^+, τ)`, while `v` is `vMin` on `[0, μ_v^-)` and `vMax` on `[μ_v^-, τ)`. -/
noncomputable def oneSwitchPair (L τ cMin cMax cBar vMin vMax vBar : ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) :=
  (bangCtrl τ cMin cMax (Ico (muCPlus L τ cMin cMax cBar vMin vMax vBar) τ),
    bangCtrl τ vMin vMax (Ico 0 (muVMinus L τ vMin vMax)))
lemma oneSwitchPair_def (L τ cMin cMax cBar vMin vMax vBar : ℝ) :
    oneSwitchPair L τ cMin cMax cBar vMin vMax vBar =
      (bangCtrl τ cMin cMax (Ico (muCPlus L τ cMin cMax cBar vMin vMax vBar) τ),
        bangCtrl τ vMin vMax (Ico 0 (muVMinus L τ vMin vMax))) := rfl
@[simp, grind =] lemma oneSwitchPair_apply (L τ cMin cMax cBar vMin vMax vBar : ℝ) :
    oneSwitchPair L τ cMin cMax cBar vMin vMax vBar =
      (bangCtrl τ cMin cMax (Ico (muCPlus L τ cMin cMax cBar vMin vMax vBar) τ),
        bangCtrl τ vMin vMax (Ico 0 (muVMinus L τ vMin vMax))) := rfl

private lemma Ico_split_props {τ a : ℝ} (ha0 : 0 ≤ a) (haτ : a ≤ τ) :
    NullMeasurableSet (Ico 0 a) volume ∧ NullMeasurableSet (Ico a τ) volume ∧
      Ico 0 a ⊆ Ico 0 τ ∧ Ico a τ ⊆ Ico 0 τ ∧
      volume (Ico 0 a ∩ Ico a τ) = 0 ∧ volume (Ico 0 a ∪ Ico a τ) = ENNReal.ofReal τ ∧
      volume (Ico 0 a) = ENNReal.ofReal a ∧ volume (Ico a τ) = ENNReal.ofReal (τ - a) := by
  have hinter : Ico 0 a ∩ Ico a τ = ∅ := by
    ext t; simp only [mem_inter_iff, mem_Ico, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith
  refine ⟨measurableSet_Ico.nullMeasurableSet, measurableSet_Ico.nullMeasurableSet,
    Ico_subset_Ico_right haτ, Ico_subset_Ico_left ha0, by rw [hinter, measure_empty],
    by rw [Ico_union_Ico_eq_Ico ha0 haτ, Real.volume_Ico, sub_zero],
    by rw [Real.volume_Ico, sub_zero], by rw [Real.volume_Ico]⟩

/-- The single-switching pair `oneSwitchPair` belongs to `\mathcal{B}_\tau` under the standing
feasibility assumptions `L ∈ [vMin τ, vMax τ]` and `cBar vBar τ / L ∈ [cMin, cMax]`. -/
theorem oneSwitchPair_mem_inClassBTau {L τ cMin cMax cBar vMin vMax vBar : ℝ}
    (hτ : 0 < τ) (hc : cMin < cMax) (hv0 : 0 < vMin) (hv : vMin < vMax)
    (hL : L ∈ Icc (vMin * τ) (vMax * τ)) (hstar : cBar * vBar * τ / L ∈ Icc cMin cMax) :
    InClassBTau L τ cMin cMax cBar vMin vMax vBar
      (oneSwitchPair L τ cMin cMax cBar vMin vMax vBar).1
      (oneSwitchPair L τ cMin cMax cBar vMin vMax vBar).2 := by
  have hv_b := muV_bounds hv hL; have hc_b := muC_bounds hτ hc hv0 hv hL hstar
  have hsum_v := muVPlus_add_muVMinus L τ hv.ne
  have hsum_c := muCPlus_add_muCMinus L τ cMin cMax cBar vMin vMax vBar
  obtain ⟨hAp_n, hAm_n, hAp_s, hAm_s, hA_int, hA_uni, hAp_v, hAm_v⟩ :=
    Ico_split_props hc_b.1 hc_b.2.1
  obtain ⟨hBm_n, hBp_n, hBm_s, hBp_s, hB_int, hB_uni, hBm_v, hBp_v⟩ :=
    Ico_split_props hv_b.2.2.1 hv_b.2.2.2
  rw [show τ - muCPlus L τ cMin cMax cBar vMin vMax vBar =
      muCMinus L τ cMin cMax cBar vMin vMax vBar by linarith] at hAm_v
  rw [show τ - muVMinus L τ vMin vMax = muVPlus L τ vMin vMax by linarith] at hBp_v
  rw [inter_comm] at hB_int; rw [union_comm] at hB_uni
  refine ⟨Ico 0 (muCPlus L τ cMin cMax cBar vMin vMax vBar),
    Ico (muCPlus L τ cMin cMax cBar vMin vMax vBar) τ,
    Ico (muVMinus L τ vMin vMax) τ, Ico 0 (muVMinus L τ vMin vMax),
    hAp_n, hAm_n, hBp_n, hBm_n, hAp_s, hAm_s, hBp_s, hBm_s,
    hA_int, hA_uni, hAp_v, hAm_v, hB_int, hB_uni, hBp_v, hBm_v, rfl, rfl, ?_⟩
  split_ifs with hkap
  · obtain ⟨_, hpv, _, _⟩ := muCPlus_case1_bounds hτ hc hv0 hv hL hstar hkap
    ext t; simp only [mem_inter_iff, mem_Ico, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith
  · obtain ⟨_, hmv, _, _⟩ := muCMinus_case2_bounds hτ hc hv0 hv hL hstar (not_le.1 hkap)
    ext t; simp only [mem_inter_iff, mem_Ico, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith

/-- Existence of a bang-bang pair `(cB, vB) ∈ \mathcal{B}_\tau` under the standing feasibility
assumptions. -/
theorem exists_mem_inClassBTau {L τ cMin cMax cBar vMin vMax vBar : ℝ}
    (hτ : 0 < τ) (hc : cMin < cMax) (hv0 : 0 < vMin) (hv : vMin < vMax)
    (hL : L ∈ Icc (vMin * τ) (vMax * τ)) (hstar : cBar * vBar * τ / L ∈ Icc cMin cMax) :
    ∃ cB vB : ℝ → ℝ, InClassBTau L τ cMin cMax cBar vMin vMax vBar cB vB :=
  ⟨_, _, oneSwitchPair_mem_inClassBTau hτ hc hv0 hv hL hstar⟩

end BangBangClass2

/-! ### 4. Threshold Classes, Disproof of Unweighted Slicing, and Weighted Repair -/

section ThresholdClassesAndErratum

/-- Unweighted threshold-partition class `\mathcal{A}_{\widetilde{C}, \nu}`: admissible
controls `(c, v) ∈ \mathcal{V}_\tau` with a measurable partition `APlus ⊔ AMinus = [0, τ)`
separated a.e. by `cTilde` and having unweighted measure `volume APlus = ENNReal.ofReal nu`. -/
def InClassAC2 (L τ cMin cMax cBar vMin vMax vBar cTilde nu : ℝ) (c v : ℝ → ℝ) : Prop :=
  cTilde ∈ Icc cMin cMax ∧ nu ∈ Icc 0 τ ∧ IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v ∧
    ∃ APlus AMinus : Set ℝ, NullMeasurableSet APlus volume ∧ NullMeasurableSet AMinus volume ∧
      APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧ volume (APlus ∩ AMinus) = 0 ∧
      volume (APlus ∪ AMinus) = ENNReal.ofReal τ ∧ volume APlus = ENNReal.ofReal nu ∧
      (∀ᵐ t ∂volume.restrict APlus, cTilde ≤ c t) ∧
      (∀ᵐ t ∂volume.restrict AMinus, c t ≤ cTilde)
lemma inClassAC2_def (L τ cMin cMax cBar vMin vMax vBar cTilde nu : ℝ) (c v : ℝ → ℝ) :
    InClassAC2 L τ cMin cMax cBar vMin vMax vBar cTilde nu c v ↔
      cTilde ∈ Icc cMin cMax ∧ nu ∈ Icc 0 τ ∧
      IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v ∧ ∃ APlus AMinus : Set ℝ,
        NullMeasurableSet APlus volume ∧ NullMeasurableSet AMinus volume ∧
        APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧ volume (APlus ∩ AMinus) = 0 ∧
        volume (APlus ∪ AMinus) = ENNReal.ofReal τ ∧ volume APlus = ENNReal.ofReal nu ∧
        (∀ᵐ t ∂volume.restrict APlus, cTilde ≤ c t) ∧
        (∀ᵐ t ∂volume.restrict AMinus, c t ≤ cTilde) := Iff.rfl
@[simp, grind =]
lemma inClassAC2_iff (L τ cMin cMax cBar vMin vMax vBar cTilde nu : ℝ) (c v : ℝ → ℝ) :
    InClassAC2 L τ cMin cMax cBar vMin vMax vBar cTilde nu c v ↔
      cTilde ∈ Icc cMin cMax ∧ nu ∈ Icc 0 τ ∧
      IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v ∧ ∃ APlus AMinus : Set ℝ,
        NullMeasurableSet APlus volume ∧ NullMeasurableSet AMinus volume ∧
        APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧ volume (APlus ∩ AMinus) = 0 ∧
        volume (APlus ∪ AMinus) = ENNReal.ofReal τ ∧ volume APlus = ENNReal.ofReal nu ∧
        (∀ᵐ t ∂volume.restrict APlus, cTilde ≤ c t) ∧
        (∀ᵐ t ∂volume.restrict AMinus, c t ≤ cTilde) := Iff.rfl

private lemma witness_pair_admissible {L cMin cMax cBar vMin vMax vBar a b₁ b₂ : ℝ}
    (ha_lo : vMin ≤ a - 1 / 4) (ha_hi : a + 1 / 4 ≤ vMax)
    (hb₁ : b₁ ∈ Icc cMin cMax) (hb₂ : b₂ ∈ Icc cMin cMax) (hb_ne : b₁ ≠ b₂)
    (hL : L = 2 * a) (hcv : (b₁ + b₂) * a / 2 = cBar * vBar) :
    let v : ℝ → ℝ := fun t ↦ a + (1 / 4) * Real.sin (2 * Real.pi * t)
    let u : ℝ → ℝ := PeriodicExtension.periodicExtend 0 2 (fun t ↦ if t < 1 then b₁ else b₂)
    IsAdmissibleCtrl2 L 2 cMin cMax cBar vMin vMax vBar u v ∧
      v (1 / 4) ≠ v 0 ∧ u (1 / 2) ≠ u (3 / 2) := by
  intro v u
  have hu_meas : AEStronglyMeasurable u volume :=
    aestronglyMeasurable_periodicExtend_Ico (by norm_num)
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
  have hv_cont : Continuous v := by dsimp [v]; fun_prop
  have hv_per : Function.Periodic v 2 := fun t ↦ by
    dsimp only [v]
    rw [show 2 * Real.pi * (t + 2) = (2 * Real.pi * t + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hv_int_unit : ∀ p q : ℝ, q - p = 1 → ∫ t in p..q, v t = a := fun p q hqp ↦ by
    let F : ℝ → ℝ := fun t ↦ a * t - (1 / (8 * Real.pi)) * Real.cos (2 * Real.pi * t)
    have hFd : ∀ t ∈ uIcc p q, HasDerivAt F (v t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      refine (((hasDerivAt_id t).const_mul a).fun_sub (((Real.hasDerivAt_cos (2 * Real.pi * t)).comp
        t hlin).const_mul (1 / (8 * Real.pi)))).congr_deriv ?_
      dsimp only [v]; field_simp [Real.pi_ne_zero]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hv_cont.intervalIntegrable p q)]
    have hcos : Real.cos (2 * Real.pi * q) = Real.cos (2 * Real.pi * p) := by
      rw [show 2 * Real.pi * q = 2 * Real.pi * p + 2 * Real.pi by
        calc 2 * Real.pi * q = 2 * Real.pi * (p + (q - p)) := by ring
          _ = 2 * Real.pi * p + 2 * Real.pi := by rw [hqp]; ring, Real.cos_add_two_pi]
    dsimp only [F]; rw [hcos]; linear_combination a * hqp
  have hu_01 : ∀ t ∈ Ico (0 : ℝ) 1, u t = b₁ := fun t ht ↦ by
    dsimp only [u]
    rw [PeriodicExtension.eqOn_periodicExtend_Ico (by norm_num) _
      (by simpa using (⟨ht.1, by linarith [ht.2]⟩ : t ∈ Ico (0 : ℝ) 2))]; simp [ht.2]
  have hu_12 : ∀ t ∈ Ico (1 : ℝ) 2, u t = b₂ := fun t ht ↦ by
    dsimp only [u]
    rw [PeriodicExtension.eqOn_periodicExtend_Ico (by norm_num) _
      (by simpa using (⟨by linarith [ht.1], ht.2⟩ : t ∈ Ico (0 : ℝ) 2))]; simp [not_lt.2 ht.1]
  have huv_int : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..2, u t * v t = cBar * vBar := by
    have hpiece : ∀ (p q val : ℝ), p ≤ q → q - p = 1 → (∀ t ∈ Ico p q, u t = val) →
        IntegrableOn (fun t ↦ u t * v t) (Ico p q) volume ∧
          ∫ t in Ico p q, u t * v t = val * a := fun p q val hpq hqp hu_eq ↦
      ⟨((hv_cont.const_mul val).continuousOn.integrableOn_Icc.mono_set
        Ico_subset_Icc_self).congr_fun (fun t ht ↦ by rw [hu_eq t ht]) measurableSet_Ico, by
        rw [setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by rw [hu_eq t ht],
          integral_const_mul, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq,
          hv_int_unit p q hqp]⟩
    obtain ⟨hint_01, hi01⟩ := hpiece 0 1 b₁ zero_le_one (by norm_num) hu_01
    obtain ⟨hint_12, hi12⟩ := hpiece 1 2 b₂ (by norm_num) (by norm_num) hu_12
    have hdisj : Disjoint (Ico (0 : ℝ) 1) (Ico 1 2) := Set.disjoint_left.2 fun t h1 h2 ↦ by
      linarith [h1.2, h2.1]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← integral_Ico_eq_integral_Ioc,
      ← Ico_union_Ico_eq_Ico zero_le_one (by norm_num : (1 : ℝ) ≤ 2),
      setIntegral_union hdisj measurableSet_Ico hint_01 hint_12, hi01, hi12]; linarith
  refine ⟨⟨PeriodicExtension.periodic_periodicExtend (by norm_num) _, hu_meas, fun t ↦ by
    dsimp only [u]; rw [PeriodicExtension.periodicExtend_apply]; split_ifs <;> assumption,
    hv_per, hv_cont.aestronglyMeasurable,
    fun t ↦ by dsimp only [v]; exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * t)],
      by linarith [Real.sin_le_one (2 * Real.pi * t)]⟩, huv_int, ?_⟩, ?_, ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hv_cont.intervalIntegrable 0 1)
      (hv_cont.intervalIntegrable 1 2), hv_int_unit 0 1 (by norm_num),
      hv_int_unit 1 2 (by norm_num), hL]; ring
  · dsimp only [v]; rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_zero, Real.sin_zero]; intro h; linarith
  · rw [hu_01 (1 / 2) (by norm_num), hu_12 (3 / 2) (by norm_num)]; exact hb_ne

/-- Counterexample refuting the unweighted quantile-slicing claim for two-input controls:
for `τ = 2, L = 2, cMin = 1, cMax = 3, cBar = 2, vMin = 1/2, vMax = 3/2, vBar = 1` (`κ > 0`,
`μ_c^+ = 4/3`), the non-constant admissible pair `(u, v)` with `u = 3` on `[0, 1)`, `u = 1` on
`[1, 2)`, and `v(t) = 1 + (1/4) sin(2π t)` fails to lie in `\mathcal{A}_{\widetilde{C}, 4/3}`
for every interior threshold `\widetilde{C} ∈ (1, 3)`. -/
theorem erratum_lem3_5_disproof :
    let τ : ℝ := 2; let L : ℝ := 2; let cMin : ℝ := 1; let cMax : ℝ := 3
    let cBar : ℝ := 2; let vMin : ℝ := 1 / 2; let vMax : ℝ := 3 / 2; let vBar : ℝ := 1
    let v : ℝ → ℝ := fun t ↦ 1 + (1 / 4) * Real.sin (2 * Real.pi * t)
    let u : ℝ → ℝ := PeriodicExtension.periodicExtend 0 2 (fun t ↦ if t < 1 then 3 else 1)
    L ∈ Icc (vMin * τ) (vMax * τ) ∧ cBar * vBar * τ / L ∈ Icc cMin cMax ∧
    0 < kappa2 L τ cMin cMax cBar vMin vMax vBar ∧
    muCPlus L τ cMin cMax cBar vMin vMax vBar = 4 / 3 ∧
    IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar u v ∧
    v (1 / 4) ≠ v 0 ∧ u (1 / 2) ≠ u (3 / 2) ∧
    ∀ cTilde ∈ Ioo cMin cMax, ¬ InClassAC2 L τ cMin cMax cBar vMin vMax vBar cTilde
      (muCPlus L τ cMin cMax cBar vMin vMax vBar) u v := by
  intro τ L cMin cMax cBar vMin vMax vBar v u
  have hkap : 0 < kappa2 L τ cMin cMax cBar vMin vMax vBar := by
    rw [kappa2_apply]; norm_num [τ, L, cMin, cMax, cBar, vMin, vMax, vBar]
  have hmu : muCPlus L τ cMin cMax cBar vMin vMax vBar = 4 / 3 := by
    rw [muCPlus_apply]; simp only [hkap.not_ge, ↓reduceIte, muCMinusCase2_apply]
    norm_num [τ, L, cMin, cMax, cBar, vMin, vMax, vBar]
  obtain ⟨hadm, hv_ne, hu_ne⟩ := witness_pair_admissible (L := 2) (cMin := 1) (cMax := 3)
    (cBar := 2) (vMin := 1 / 2) (vMax := 3 / 2) (vBar := 1) (a := 1) (b₁ := 3) (b₂ := 1)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, hkap, hmu, hadm,
    hv_ne, hu_ne, fun cTilde hcT hAC ↦ ?_⟩
  rw [hmu] at hAC
  rcases (inClassAC2_iff _ _ _ _ _ _ _ _ _ _ _ _).1 hAC with
    ⟨_, _, _, APlus, _, _, _, hAp_sub, _, _, _, hAp_vol, hae_p, _⟩
  have hu_one : ∀ t ∈ Ico (1 : ℝ) 2, u t = 1 := fun t ht ↦ by
    dsimp only [u]; rw [PeriodicExtension.eqOn_periodicExtend_Ico (by norm_num) _ (by simpa using
      (⟨by linarith [ht.1], ht.2⟩ : t ∈ Ico (0 : ℝ) 2))]; simp [not_lt.2 ht.1]
  have hzero_12 : volume (Ico (1 : ℝ) 2 ∩ APlus) = 0 := by
    rw [← Measure.restrict_apply measurableSet_Ico]
    exact measure_mono_null (show Ico (1 : ℝ) 2 ⊆ {t | ¬ cTilde ≤ u t} from
      fun t ht hle ↦ by rw [hu_one t ht] at hle; linarith [hcT.1]) (ae_iff.1 hae_p)
  have hcov : APlus ⊆ (Ico (0 : ℝ) 1 ∩ APlus) ∪ (Ico 1 2 ∩ APlus) := fun t ht ↦ by
    rcases lt_or_ge t 1 with ht1 | ht1
    · exact Or.inl ⟨⟨(hAp_sub ht).1, ht1⟩, ht⟩
    · exact Or.inr ⟨⟨ht1, (hAp_sub ht).2⟩, ht⟩
  have hle_vol : volume APlus ≤ ENNReal.ofReal 1 := calc
    volume APlus ≤ volume ((Ico (0 : ℝ) 1 ∩ APlus) ∪ (Ico 1 2 ∩ APlus)) := measure_mono hcov
    _ ≤ volume (Ico (0 : ℝ) 1 ∩ APlus) + volume (Ico 1 2 ∩ APlus) := measure_union_le _ _
    _ = volume (Ico (0 : ℝ) 1 ∩ APlus) := by rw [hzero_12, add_zero]
    _ ≤ volume (Ico (0 : ℝ) 1) := measure_mono inter_subset_left
    _ = ENNReal.ofReal 1 := by rw [Real.volume_Ico, sub_zero]
  rw [hAp_vol, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle_vol; linarith

/-- Flow-weighted threshold-partition class `\mathcal{A}_{\widetilde{C}}^{\mathrm{w}}`:
admissible controls `(c, v) ∈ \mathcal{V}_\tau` with a measurable partition `APlus ⊔ AMinus`
of `[0, τ)` separated a.e. by `cTilde` and satisfying `∫_{APlus} v = nuPlus`. -/
def InClassAC2Weighted (L τ cMin cMax cBar vMin vMax vBar cTilde : ℝ) (c v : ℝ → ℝ) : Prop :=
  cTilde ∈ Icc cMin cMax ∧ IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v ∧
    ∃ APlus AMinus : Set ℝ, NullMeasurableSet APlus volume ∧ NullMeasurableSet AMinus volume ∧
      APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧ volume (APlus ∩ AMinus) = 0 ∧
      volume (APlus ∪ AMinus) = ENNReal.ofReal τ ∧
      ∫ t in APlus, v t = nuPlus L τ cMin cMax cBar vBar ∧
      (∀ᵐ t ∂volume.restrict APlus, cTilde ≤ c t) ∧
      (∀ᵐ t ∂volume.restrict AMinus, c t ≤ cTilde)
lemma inClassAC2Weighted_def (L τ cMin cMax cBar vMin vMax vBar cTilde : ℝ) (c v : ℝ → ℝ) :
    InClassAC2Weighted L τ cMin cMax cBar vMin vMax vBar cTilde c v ↔
      cTilde ∈ Icc cMin cMax ∧ IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v ∧
      ∃ APlus AMinus : Set ℝ, NullMeasurableSet APlus volume ∧ NullMeasurableSet AMinus volume ∧
        APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧ volume (APlus ∩ AMinus) = 0 ∧
        volume (APlus ∪ AMinus) = ENNReal.ofReal τ ∧
        ∫ t in APlus, v t = nuPlus L τ cMin cMax cBar vBar ∧
        (∀ᵐ t ∂volume.restrict APlus, cTilde ≤ c t) ∧
        (∀ᵐ t ∂volume.restrict AMinus, c t ≤ cTilde) := Iff.rfl
@[simp, grind =]
lemma inClassAC2Weighted_iff (L τ cMin cMax cBar vMin vMax vBar cTilde : ℝ) (c v : ℝ → ℝ) :
    InClassAC2Weighted L τ cMin cMax cBar vMin vMax vBar cTilde c v ↔
      cTilde ∈ Icc cMin cMax ∧ IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v ∧
      ∃ APlus AMinus : Set ℝ, NullMeasurableSet APlus volume ∧ NullMeasurableSet AMinus volume ∧
        APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧ volume (APlus ∩ AMinus) = 0 ∧
        volume (APlus ∪ AMinus) = ENNReal.ofReal τ ∧
        ∫ t in APlus, v t = nuPlus L τ cMin cMax cBar vBar ∧
        (∀ᵐ t ∂volume.restrict APlus, cTilde ≤ c t) ∧
        (∀ᵐ t ∂volume.restrict AMinus, c t ≤ cTilde) := Iff.rfl

/-- Weighted quantile slicing repair: every admissible pair `(c, v) ∈ \mathcal{V}_\tau` belongs
to `InClassAC2Weighted` for some interior threshold `cTilde ∈ (cMin, cMax)`. -/
theorem lem3_5_weighted_repaired {L τ cMin cMax cBar vMin vMax vBar : ℝ} {c v : ℝ → ℝ}
    (hτ : 0 < τ) (hc : cMin < cMax) (hv0 : 0 < vMin)
    (hcv : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c v) :
    ∃ cTilde ∈ Ioo cMin cMax,
      InClassAC2Weighted L τ cMin cMax cBar vMin vMax vBar cTilde c v := by
  obtain ⟨cTilde, APlus, AMinus, hcT_mem, hAp_m, hAm_m, hAp_s, hAm_s, hdisj, hunion,
      hae_p, hae_m, hM⟩ :=
    exists_weighted_quantile_partition_Ico hτ hc hv0
      hcv.c_aestronglyMeasurable.restrict hcv.v_aestronglyMeasurable.restrict
      (ae_of_all _ hcv.c_bounds) (ae_of_all _ hcv.v_bounds)
  have hnum : ∫ t in Ico 0 τ, (c t - cMin) * v t = τ * cBar * vBar - L * cMin := by
    rw [show (fun t ↦ (c t - cMin) * v t) = fun t ↦ c t * v t - cMin * v t from
        funext fun t ↦ by ring,
      integral_sub hcv.integrableOn_cv_Ico (hcv.integrableOn_v_Ico.const_mul cMin),
      integral_const_mul, hcv.isoperim_Ico_eq hτ, hcv.v_integral_Ico_eq hτ.le]; ring
  rw [hnum] at hM
  refine ⟨cTilde, hcT_mem, ⟨hcT_mem.1.le, hcT_mem.2.le⟩, hcv, APlus, AMinus,
    hAp_m.nullMeasurableSet, hAm_m.nullMeasurableSet, hAp_s, hAm_s,
    by rw [hdisj.inter_eq, measure_empty], by rw [hunion, Real.volume_Ico, sub_zero],
    by rw [hM, nuPlus_apply], hae_p, hae_m⟩

private lemma integrableOn_psiFn_mul_v_Ico {k n τ cMin cMax vMin vMax : ℝ} {u w : ℝ → ℝ}
    (hτ : 0 < τ) (hk : 0 < k) (hcMin : 0 < cMin) (hcMinMax : cMin ≤ cMax) (hv0 : 0 < vMin)
    (hn : 1 < n) (hu_meas : AEStronglyMeasurable u volume) (hu_bd : ∀ t, u t ∈ Icc cMin cMax)
    (hw_meas : AEStronglyMeasurable w volume) (hw_bd : ∀ t, w t ∈ Icc vMin vMax) :
    IntegrableOn (fun t ↦ psiFn τ k n (u t) * w t) (Ico 0 τ) volume := by
  let g : ℝ → ℝ := fun x ↦ psiFn τ k n (max cMin x)
  have hg_cont : Continuous g :=
    (continuousOn_psiFn hτ hk hcMin hn.ne' (nonExtinct_of_one_lt hn)).comp_continuous
      (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hg_eq : (fun t ↦ psiFn τ k n (u t) * w t) = fun t ↦ g (u t) * w t := by
    ext t; simp only [g, max_eq_right (hu_bd t).1]
  rw [hg_eq]
  refine IntegrableOn.of_bound measure_Ico_lt_top
    ((hg_cont.comp_aestronglyMeasurable hu_meas).mul hw_meas).restrict
    (psiFn τ k n cMax * vMax) (ae_of_all _ fun t ↦ ?_)
  have hpsi_pos : 0 < g (u t) := by
    simpa [g, max_eq_right (hu_bd t).1] using
      psiFn_pos hτ hk hcMin (hu_bd t).1 hn.ne' (nonExtinct_of_one_lt hn)
  have hpsi_le : g (u t) ≤ psiFn τ k n cMax := by
    simpa [g, max_eq_right (hu_bd t).1] using
      (strictMonoOn_psiFn hτ hk hcMin hn.ne' (nonExtinct_of_one_lt hn)).monotoneOn
        (hu_bd t).1 hcMinMax (hu_bd t).2
  have hw_pos : 0 < w t := hv0.trans_le (hw_bd t).1
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hpsi_pos hw_pos)]
  exact mul_le_mul hpsi_le (hw_bd t).2 hw_pos.le
    (psiFn_pos hτ hk hcMin hcMinMax hn.ne' (nonExtinct_of_one_lt hn)).le

private lemma integral_Ico_bang_weighted_eq {L τ cMin cMax cBar vMin vMax vBar : ℝ}
    {APlus AMinus : Set ℝ} {v : ℝ → ℝ}
    (hτ : 0 < τ) (hc : cMin < cMax) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bd : ∀ t, v t ∈ Icc vMin vMax) (hv_int : ∫ t in Ico 0 τ, v t = L)
    (hAp_n : NullMeasurableSet APlus volume) (hAm_n : NullMeasurableSet AMinus volume)
    (hAp_s : APlus ⊆ Ico 0 τ) (hAm_s : AMinus ⊆ Ico 0 τ)
    (hinter : volume (APlus ∩ AMinus) = 0) (hunion : volume (APlus ∪ AMinus) = ENNReal.ofReal τ)
    (hAv : ∫ t in APlus, v t = nuPlus L τ cMin cMax cBar vBar) (f : ℝ → ℝ) :
    ∫ t in Ico 0 τ, f (bangCtrl τ cMin cMax AMinus t) * v t =
      nuPlus L τ cMin cMax cBar vBar * f cMax + nuMinus L τ cMin cMax cBar vBar * f cMin := by
  obtain ⟨B₁, hB₁_sub, hB₁_m, hB₁_ae⟩ := hAp_n.exists_measurable_subset_ae_eq
  let B₂ : Set ℝ := Ico 0 τ \ B₁
  have hB₁_s : B₁ ⊆ Ico 0 τ := hB₁_sub.trans hAp_s
  have hB₂_m : MeasurableSet B₂ := measurableSet_Ico.diff hB₁_m
  have hunion_B : B₁ ∪ B₂ = Ico 0 τ := union_sdiff_cancel hB₁_s
  obtain ⟨hae_u, hae_d⟩ := partition_Ico_ae hAp_n hAm_n hAp_s hAm_s hinter hunion
  have hv_int_Ico : IntegrableOn v (Ico 0 τ) volume := integrableOn_Ico_of_bounds hv_meas hv_bd
  have hv_B₁ : ∫ t in B₁, v t = nuPlus L τ cMin cMax cBar vBar := by
    rw [Measure.restrict_congr_set hB₁_ae, hAv]
  have hv_B₂ : ∫ t in B₂, v t = nuMinus L τ cMin cMax cBar vBar := by
    have hsplit := setIntegral_union disjoint_sdiff_self_right hB₂_m (hv_int_Ico.mono_set hB₁_s)
      (hv_int_Ico.mono_set sdiff_subset)
    rw [hunion_B, hv_int, hv_B₁] at hsplit; linarith [nuPlus_add_nuMinus L τ hc.ne cBar vBar]
  have hae_B₁ : ∀ᵐ t ∂volume.restrict B₁,
      f (bangCtrl τ cMin cMax AMinus t) * v t = f cMax * v t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₁_s (ae_restrict_mem measurableSet_Ico),
      ae_restrict_mem hB₁_m, ae_restrict_of_ae_restrict_of_subset hB₁_s hae_d] with t ht htB₁ hAd
    rw [bangCtrl_eq_of_notMem_Ico hτ ht fun htAm ↦ hAd ⟨hB₁_sub htB₁, htAm⟩]
  have hae_B₂ : ∀ᵐ t ∂volume.restrict B₂,
      f (bangCtrl τ cMin cMax AMinus t) * v t = f cMin * v t := by
    filter_upwards [ae_restrict_mem hB₂_m,
      ae_restrict_of_ae_restrict_of_subset sdiff_subset hae_u,
      ae_restrict_of_ae hB₁_ae] with t ⟨ht, hnot⟩ hAu hBe
    rw [bangCtrl_eq_of_mem_Ico hτ ht (hAu.resolve_left fun htAp ↦ hnot (by rwa [hBe]))]
  have hsplit := setIntegral_union disjoint_sdiff_self_right hB₂_m
    (Integrable.congr ((hv_int_Ico.mono_set hB₁_s).const_mul (f cMax))
      (hae_B₁.mono fun _ h ↦ h.symm))
    (Integrable.congr ((hv_int_Ico.mono_set sdiff_subset).const_mul (f cMin))
      (hae_B₂.mono fun _ h ↦ h.symm))
  rw [hunion_B] at hsplit
  rw [hsplit, integral_congr_ae hae_B₁, integral_congr_ae hae_B₂,
    integral_const_mul, integral_const_mul, hv_B₁, hv_B₂]; ring

/-- Bang-bang optimality comparison on the repaired `v`-weighted threshold class
`InClassAC2Weighted` for `n > 1`. -/
theorem lem3_4_weighted {L k n τ cMin cMax cBar vMin vMax vBar cTilde : ℝ}
    {cA v cB vB : ℝ → ℝ}
    (hk : 0 < k) (hτ : 0 < τ) (hcMin : 0 < cMin) (hc : cMin < cMax)
    (hv0 : 0 < vMin) (hv : vMin < vMax) (hn : 1 < n)
    (hcB : InClassBTau L τ cMin cMax cBar vMin vMax vBar cB vB)
    (hcA : InClassAC2Weighted L τ cMin cMax cBar vMin vMax vBar cTilde cA v) :
    cost2 L k n τ cB vB ≤ cost2 L k n τ cA v := by
  rcases (inClassAC2Weighted_iff _ _ _ _ _ _ _ _ _ _ _).1 hcA with
    ⟨hcT_Icc, hcv, APlus, AMinus, hAp_n, hAm_n, hAp_s, hAm_s, hinter, hunion, hAv, hae_p, hae_m⟩
  rw [cost2_inClassBTau_eq hτ hc hv0 hv (hcv.L_mem_Icc hτ.le) (hcv.assump2Star hτ hv0) hn.ne' hcB,
    lemma_cost_ne_one_Ico hτ.le hn.ne' hv0 hcv.v_aestronglyMeasurable
      (Eventually.of_forall hcv.v_bounds) hcv.v_periodic hcv.v_integral_eq hcv.c_periodic]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.2 hτ.le)
  let c_b : ℝ → ℝ := bangCtrl τ cMin cMax AMinus
  obtain ⟨_, hc_b_meas, hc_b_bd⟩ := bangCtrl_basic_props hτ hc.le hAm_n
  have hcb_psi := integral_Ico_bang_weighted_eq hτ hc hcv.v_aestronglyMeasurable hcv.v_bounds
    (hcv.v_integral_Ico_eq hτ.le) hAp_n hAm_n hAp_s hAm_s hinter hunion hAv (psiFn τ k n)
  have hcb_lin := integral_Ico_bang_weighted_eq hτ hc hcv.v_aestronglyMeasurable hcv.v_bounds
    (hcv.v_integral_Ico_eq hτ.le) hAp_n hAm_n hAp_s hAm_s hinter hunion hAv id
  simp only [id_eq] at hcb_lin
  have hint_cbv : IntegrableOn (fun t ↦ c_b t * v t) (Ico 0 τ) volume :=
    integrableOn_mul_Ico_of_bounds hc_b_meas hc_b_bd hcv.v_aestronglyMeasurable hcv.v_bounds
  have hlin_zero : ∫ t in Ico 0 τ, (c_b t - cA t) * v t = 0 := by
    rw [show (fun t ↦ (c_b t - cA t) * v t) = fun t ↦ c_b t * v t - cA t * v t from
        funext fun t ↦ by ring,
      integral_sub hint_cbv hcv.integrableOn_cv_Ico, hcb_lin, hcv.isoperim_Ico_eq hτ]
    simp only [nuPlus_apply, nuMinus_apply]; field_simp [(sub_pos.2 hc).ne']; ring
  rw [← hcb_psi]
  have hconc := (strictConcaveOn_psiFn hτ hk hn).concaveOn
  have hanti := antitoneOn_deriv_psiFn hτ hk hn
  let dΨ : ℝ := deriv (psiFn τ k n) cTilde
  obtain ⟨hae_u, hae_d⟩ := partition_Ico_ae hAp_n hAm_n hAp_s hAm_s hinter hunion
  have hpt_ae : ∀ᵐ t ∂volume.restrict (Ico 0 τ),
      psiFn τ k n (c_b t) * v t - psiFn τ k n (cA t) * v t ≤
        dΨ * ((c_b t - cA t) * v t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, hae_u, hae_d,
      ae_restrict_Ico_imp hAp_n hae_p, ae_restrict_Ico_imp hAm_n hae_m] with
      t ht h_u h_d h_p h_m
    have htan := sub_le_deriv_mul_sub_of_concaveOn hconc (hcMin.trans_le (hc_b_bd t).1)
      (hcMin.trans_le (hcv.c_bounds t).1) (hasDerivAt_psiFn hτ hk hcMin (hcv.c_bounds t).1
        hn.ne' (nonExtinct_of_one_lt hn)).differentiableAt
    have hv_nn : 0 ≤ v t := (hv0.trans_le (hcv.v_bounds t).1).le
    have htan_v := mul_le_mul_of_nonneg_right htan hv_nn
    rw [show (psiFn τ k n (c_b t) - psiFn τ k n (cA t)) * v t =
        psiFn τ k n (c_b t) * v t - psiFn τ k n (cA t) * v t by ring] at htan_v
    refine htan_v.trans ?_
    rcases h_u with htAp | htAm
    · have hcb_max : c_b t = cMax := bangCtrl_eq_of_notMem_Ico hτ ht fun h ↦ h_d ⟨htAp, h⟩
      dsimp only [c_b] at hcb_max; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hanti (hcMin.trans_le hcT_Icc.1) (hcMin.trans_le (hcv.c_bounds t).1) (h_p htAp))
        (mul_nonneg (by rw [hcb_max]; linarith [(hcv.c_bounds t).2]) hv_nn)
    · have hcb_min : c_b t = cMin := bangCtrl_eq_of_mem_Ico hτ ht htAm
      dsimp only [c_b] at hcb_min; rw [mul_assoc]
      exact mul_le_mul_of_nonpos_right
        (hanti (hcMin.trans_le (hcv.c_bounds t).1) (hcMin.trans_le hcT_Icc.1) (h_m htAm))
        (mul_nonpos_of_nonpos_of_nonneg (by rw [hcb_min]; linarith [(hcv.c_bounds t).1]) hv_nn)
  have hint_cb := integrableOn_psiFn_mul_v_Ico hτ hk hcMin hc.le hv0 hn
    hc_b_meas hc_b_bd hcv.v_aestronglyMeasurable hcv.v_bounds
  have hint_cA := integrableOn_psiFn_mul_v_Ico hτ hk hcMin hc.le hv0 hn
    hcv.c_aestronglyMeasurable hcv.c_bounds hcv.v_aestronglyMeasurable hcv.v_bounds
  have hint_lin : IntegrableOn (fun t ↦ dΨ * ((c_b t - cA t) * v t)) (Ico 0 τ) volume := by
    rw [show (fun t ↦ dΨ * ((c_b t - cA t) * v t)) =
      fun t ↦ dΨ * (c_b t * v t - cA t * v t) from funext fun t ↦ by ring]
    exact (hint_cbv.sub hcv.integrableOn_cv_Ico).const_mul dΨ
  have hint_le := integral_mono_ae (hint_cb.sub hint_cA) hint_lin hpt_ae
  change (∫ t in Ico 0 τ, (psiFn τ k n (c_b t) * v t - psiFn τ k n (cA t) * v t)) ≤
    ∫ t in Ico 0 τ, dΨ * ((c_b t - cA t) * v t) at hint_le
  rw [integral_sub hint_cb hint_cA, integral_const_mul, hlin_zero, mul_zero, sub_nonpos] at hint_le
  exact hint_le

/-- Bang-bang domination on `InClassAC2 ... (muCPlus ...)`: even though unweighted quantile
slicing fails in general, any `(cA, v)` lying in `InClassAC2` is dominated in cost by a bang-bang
pair `(cB, vB) ∈ \mathcal{B}_\tau` via the weighted quantile repair. -/
theorem lem3_4_cost_le {L k n τ cMin cMax cBar vMin vMax vBar cTilde : ℝ} {cA v : ℝ → ℝ}
    (hn : 1 < n) (hk : 0 < k) (hτ : 0 < τ) (hcMin : 0 < cMin) (hc : cMin < cMax)
    (hv0 : 0 < vMin) (hv : vMin < vMax)
    (hcA : InClassAC2 L τ cMin cMax cBar vMin vMax vBar cTilde
      (muCPlus L τ cMin cMax cBar vMin vMax vBar) cA v) :
    ∃ cB vB : ℝ → ℝ,
      InClassBTau L τ cMin cMax cBar vMin vMax vBar cB vB ∧
        cost2 L k n τ cB vB ≤ cost2 L k n τ cA v := by
  have hcv := ((inClassAC2_iff _ _ _ _ _ _ _ _ _ _ _ _).1 hcA).2.2.1
  obtain ⟨cB, vB, hcB⟩ :=
    exists_mem_inClassBTau hτ hc hv0 hv (hcv.L_mem_Icc hτ.le) (hcv.assump2Star hτ hv0)
  obtain ⟨_, _, hcAw⟩ := lem3_5_weighted_repaired hτ hc hv0 hcv
  exact ⟨cB, vB, hcB, lem3_4_weighted hk hτ hcMin hc hv0 hv hn hcB hcAw⟩

end ThresholdClassesAndErratum

/-! ### 5. Main Theorem `\ref{th2}`, Switching Non-Uniqueness, and Non-Vacuity -/

section MainTheorem2

/-- First-order (`n = 1`) cost invariance for the time-varying flow-rate PFR model: every
admissible control pair `(c₀, v) ∈ \mathcal{V}_\tau` gives `cBar * vBar * exp (-k τ)`. -/
theorem th2_part1 (L k : ℝ) {τ cMin cMax cBar vMin vMax vBar : ℝ} {c₀ v : ℝ → ℝ}
    (hvMin : 0 < vMin) (hcv : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c₀ v) :
    cost2 L k 1 τ c₀ v = cBar * vBar * Real.exp (-k * τ) :=
  cost2_one_eq L k hvMin hcv

/-- Global optimality of every bang-bang control pair `(cB, vB) ∈ \mathcal{B}_\tau` in the
superlinear regime `n > 1` among all admissible pairs `(c₀, v) ∈ \mathcal{V}_\tau`. -/
theorem th2_part2 {L k n τ cMin cMax cBar vMin vMax vBar : ℝ} {c₀ v cB vB : ℝ → ℝ}
    (hk : 0 < k) (hτ : 0 < τ) (hcMin : 0 < cMin) (hc : cMin < cMax)
    (hv0 : 0 < vMin) (hv : vMin < vMax) (hn : 1 < n)
    (hc₀ : IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c₀ v)
    (hcB : InClassBTau L τ cMin cMax cBar vMin vMax vBar cB vB) :
    IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar cB vB ∧
      cost2 L k n τ cB vB ≤ cost2 L k n τ c₀ v := by
  obtain ⟨_, _, hc₀_w⟩ := lem3_5_weighted_repaired hτ hc hv0 hc₀
  exact ⟨isAdmissibleCtrl2_inClassBTau hτ hc hv0 hv (hc₀.L_mem_Icc hτ.le)
    (hc₀.assump2Star hτ hv0) hcB, lem3_4_weighted hk hτ hcMin hc hv0 hv hn hcB hc₀_w⟩

/-- Existence of a globally optimal bang-bang pair `(cB, vB) ∈ \mathcal{B}_\tau` for `n > 1`
under the standing feasibility assumptions. -/
theorem th2_part2_exists {L k n τ cMin cMax cBar vMin vMax vBar : ℝ}
    (hk : 0 < k) (hτ : 0 < τ) (hcMin : 0 < cMin) (hc : cMin < cMax)
    (hv0 : 0 < vMin) (hv : vMin < vMax) (hL : L ∈ Icc (vMin * τ) (vMax * τ))
    (hstar : cBar * vBar * τ / L ∈ Icc cMin cMax) (hn : 1 < n) :
    ∃ cB vB : ℝ → ℝ,
      InClassBTau L τ cMin cMax cBar vMin vMax vBar cB vB ∧
        IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar cB vB ∧
        ∀ c₀ v, IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c₀ v →
          cost2 L k n τ cB vB ≤ cost2 L k n τ c₀ v := by
  obtain ⟨cB, vB, hcB⟩ := exists_mem_inClassBTau hτ hc hv0 hv hL hstar
  exact ⟨cB, vB, hcB, isAdmissibleCtrl2_inClassBTau hτ hc hv0 hv hL hstar hcB,
    fun _ _ hc₀ ↦ (th2_part2 hk hτ hcMin hc hv0 hv hn hc₀ hcB).2⟩

/-- Strict improvement of every bang-bang pair `(cB, vB) ∈ \mathcal{B}_\tau` over the
steady-state strategy `(cBar * vBar * τ / L, L / τ)` when `n > 1` and
`cBar * vBar * τ / L ∈ (cMin, cMax)`. -/
theorem th2_part2_lt_steady {L k n τ cMin cMax cBar vMin vMax vBar : ℝ} {cB vB : ℝ → ℝ}
    (hk : 0 < k) (hτ : 0 < τ) (hcMin : 0 < cMin) (hc : cMin < cMax)
    (hv0 : 0 < vMin) (hv : vMin < vMax) (hL : L ∈ Icc (vMin * τ) (vMax * τ))
    (hstar : cBar * vBar * τ / L ∈ Ioo cMin cMax) (hn : 1 < n)
    (hcB : InClassBTau L τ cMin cMax cBar vMin vMax vBar cB vB) :
    cost2 L k n τ cB vB <
      cost2 L k n τ (fun _ ↦ cBar * vBar * τ / L) (fun _ ↦ L / τ) := by
  have hL_pos : 0 < L := (mul_pos hv0 hτ).trans_le hL.1
  have hsteady := isAdmissibleCtrl2_steady hτ hL_pos.ne' hL ⟨hstar.1.le, hstar.2.le⟩
  rw [cost2_inClassBTau_eq hτ hc hv0 hv hL ⟨hstar.1.le, hstar.2.le⟩ hn.ne' hcB,
    lemma_cost_ne_one_Ico hτ.le hn.ne' hv0 hsteady.v_aestronglyMeasurable
      (Eventually.of_forall hsteady.v_bounds) hsteady.v_periodic hsteady.v_integral_eq
      hsteady.c_periodic,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal hτ.le]
  let cS : ℝ := cBar * vBar * τ / L
  have hsec := secantLine_lt_of_strictConcaveOn (strictConcaveOn_psiFn hτ hk hn)
    hcMin (hcMin.trans hc) hc hstar.1 hstar.2
  have hsec_eq : (L / τ) * secantLine (psiFn τ k n) cMin cMax cS =
      (1 / τ) * (nuPlus L τ cMin cMax cBar vBar * psiFn τ k n cMax +
        nuMinus L τ cMin cMax cBar vBar * psiFn τ k n cMin) := by
    simp only [secantLine_apply, nuPlus_apply, nuMinus_apply, cS]
    field_simp [hτ.ne', hL_pos.ne', (sub_pos.2 hc).ne']; ring
  have hsteady_eq : (1 / τ) * (τ * (psiFn τ k n cS * (L / τ))) = (L / τ) * psiFn τ k n cS := by
    field_simp [hτ.ne']
  rw [← hsec_eq, hsteady_eq]; exact mul_lt_mul_of_pos_left hsec (div_pos hL_pos hτ)

/-- Non-uniqueness of optimal bang-bang control pairs when `n > 1` and
`cBar * vBar * τ / L ∈ (cMin, cMax)`: reversing the single-switching order produces a second
optimal pair `(c₂, v₂) ∈ \mathcal{B}_\tau` with `c₁` not a.e. equal to `c₂` on `[0, τ)` (nor on
`ℝ`) achieving the exact same optimal cost. -/
theorem th2_non_unique_optimal_one_switch {L k n τ cMin cMax cBar vMin vMax vBar : ℝ}
    (hk : 0 < k) (hτ : 0 < τ) (hcMin : 0 < cMin) (hc : cMin < cMax)
    (hv0 : 0 < vMin) (hv : vMin < vMax) (hL : L ∈ Icc (vMin * τ) (vMax * τ))
    (hstar : cBar * vBar * τ / L ∈ Ioo cMin cMax) (hn : 1 < n) :
    let p₁ := oneSwitchPair L τ cMin cMax cBar vMin vMax vBar
    ∃ c₂ v₂ : ℝ → ℝ,
      InClassBTau L τ cMin cMax cBar vMin vMax vBar c₂ v₂ ∧
      IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c₂ v₂ ∧
      ¬ (p₁.1 =ᵐ[volume.restrict (Ico 0 τ)] c₂) ∧ ¬ (p₁.1 =ᵐ[volume] c₂) ∧
      cost2 L k n τ c₂ v₂ = cost2 L k n τ p₁.1 p₁.2 ∧
      ∀ c₀ v, IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c₀ v →
        cost2 L k n τ c₂ v₂ ≤ cost2 L k n τ c₀ v := by
  intro p₁
  have hL_pos : 0 < L := (mul_pos hv0 hτ).trans_le hL.1
  have hstar_Icc : cBar * vBar * τ / L ∈ Icc cMin cMax := ⟨hstar.1.le, hstar.2.le⟩
  have hvMax : 0 < vMax := hv0.trans hv
  have hnu_pos : 0 < nuPlus L τ cMin cMax cBar vBar ∧ 0 < nuMinus L τ cMin cMax cBar vBar := by
    have hlo : L * cMin < τ * cBar * vBar := by nlinarith [(lt_div_iff₀ hL_pos).1 hstar.1]
    have hhi : τ * cBar * vBar < L * cMax := by nlinarith [(div_lt_iff₀ hL_pos).1 hstar.2]
    simp only [nuPlus_apply, nuMinus_apply]
    exact ⟨div_pos (sub_pos.2 hlo) (sub_pos.2 hc), div_pos (sub_pos.2 hhi) (sub_pos.2 hc)⟩
  let muCp := muCPlus L τ cMin cMax cBar vMin vMax vBar
  let muCm := muCMinus L τ cMin cMax cBar vMin vMax vBar
  let muVp := muVPlus L τ vMin vMax; let muVm := muVMinus L τ vMin vMax
  have hsum_c := muCPlus_add_muCMinus L τ cMin cMax cBar vMin vMax vBar
  have hsum_v := muVPlus_add_muVMinus L τ hv.ne
  have hmuCp_pos : 0 < muCp := by
    by_cases hkap : kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0
    · exact pos_of_mul_pos_left
        ((muCPlus_case1_bounds hτ hc hv0 hv hL hstar_Icc hkap).2.2.2.symm ▸ hnu_pos.1) hv0.le
    · obtain ⟨_, hmv, hvτ, _⟩ := muCMinus_case2_bounds hτ hc hv0 hv hL hstar_Icc (not_le.1 hkap)
      have h1 : muCm < τ := hmv.trans_le hvτ; linarith
  have hmuCm_pos : 0 < muCm := by
    by_cases hkap : kappa2 L τ cMin cMax cBar vMin vMax vBar ≤ 0
    · have hmu_lt : muCp < τ := by
        rcases eq_or_lt_of_le hL.1 with hLv | hLv
        · dsimp only [muCp]; rw [muCPlus_apply]; simp only [hkap, ↓reduceIte, muCPlusCase1_apply]
          have hhi : τ * cBar * vBar < L * cMax := by nlinarith [(div_lt_iff₀ hL_pos).1 hstar.2]
          have hlt_Lv : (τ * cBar * vBar - L * cMin) / (vMin * (cMax - cMin)) < L / vMin := by
            rw [div_lt_div_iff₀ (mul_pos hv0 (sub_pos.2 hc)) hv0]; nlinarith
          rw [← hLv] at hlt_Lv ⊢; rwa [mul_div_cancel_left₀ _ hv0.ne'] at hlt_Lv
        · obtain ⟨_, hpv, _, _⟩ := muCPlus_case1_bounds hτ hc hv0 hv hL hstar_Icc hkap
          have hvτ : muVm < τ := by
            dsimp only [muVm]; rw [muVMinus_apply, div_lt_iff₀ (sub_pos.2 hv)]; linarith
          exact hpv.trans_lt hvτ
      linarith
    · exact pos_of_mul_pos_left
        ((muCMinus_case2_bounds hτ hc hv0 hv hL hstar_Icc (not_le.1 hkap)).2.2.2.symm ▸
          hnu_pos.2) hvMax.le
  have hc_b := muC_bounds hτ hc hv0 hv hL hstar_Icc; have hv_b := muV_bounds hv hL
  let c₂ : ℝ → ℝ := bangCtrl τ cMin cMax (Ico 0 muCm)
  let v₂ : ℝ → ℝ := bangCtrl τ vMin vMax (Ico muVp τ)
  obtain ⟨hAm_n, hAp_n, hAm_s, hAp_s, hA_int, hA_uni, hAm_v, hAp_v⟩ :=
    Ico_split_props hc_b.2.2.1 hc_b.2.2.2
  obtain ⟨hBp_n, hBm_n, hBp_s, hBm_s, hB_int, hB_uni, hBp_v, hBm_v⟩ :=
    Ico_split_props hv_b.1 hv_b.2.1
  rw [show τ - muCm = muCp by linarith] at hAp_v
  rw [show τ - muVp = muVm by linarith] at hBm_v
  rw [inter_comm] at hA_int; rw [union_comm] at hA_uni
  have hc₂B : InClassBTau L τ cMin cMax cBar vMin vMax vBar c₂ v₂ := by
    refine ⟨Ico muCm τ, Ico 0 muCm, Ico 0 muVp, Ico muVp τ, hAp_n, hAm_n, hBp_n, hBm_n,
      hAp_s, hAm_s, hBp_s, hBm_s, hA_int, hA_uni, hAp_v, hAm_v, hB_int, hB_uni, hBp_v, hBm_v,
      rfl, rfl, ?_⟩
    split_ifs with hkap
    · obtain ⟨_, hpv, _, _⟩ := muCPlus_case1_bounds hτ hc hv0 hv hL hstar_Icc hkap
      have hle : muVp ≤ muCm := by linarith
      ext t; simp only [mem_inter_iff, mem_Ico, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    · obtain ⟨_, hmv, _, _⟩ := muCMinus_case2_bounds hτ hc hv0 hv hL hstar_Icc (not_le.1 hkap)
      ext t; simp only [mem_inter_iff, mem_Ico, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
  have hnot_ae_Ico : ¬ (p₁.1 =ᵐ[volume.restrict (Ico 0 τ)] c₂) := by
    intro hae
    let a : ℝ := min muCp muCm
    have ha_sub : Ico 0 a ⊆ Ico 0 τ := Ico_subset_Ico_right ((min_le_left _ _).trans hc_b.2.1)
    have hvol_pos : 0 < (volume.restrict (Ico 0 τ)) (Ico 0 a) := by
      rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 ha_sub, Real.volume_Ico,
        sub_zero]
      exact ENNReal.ofReal_pos.2 (lt_min hmuCp_pos hmuCm_pos)
    have hnonempty : (Ico 0 a ∩ {t | p₁.1 t = c₂ t}).Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      exact hvol_pos.ne' (measure_mono_null (show Ico 0 a ⊆ {t | p₁.1 t ≠ c₂ t} from
        fun t ht heq ↦ Set.eq_empty_iff_forall_notMem.1 hempty t ⟨ht, heq⟩) (ae_iff.1 hae))
    obtain ⟨t, ht_a, ht_eq⟩ := hnonempty
    change p₁.1 t = c₂ t at ht_eq
    have hval1 : p₁.1 t = cMax := by
      dsimp only [p₁]; rw [oneSwitchPair_apply]
      exact bangCtrl_eq_of_notMem_Ico hτ (ha_sub ht_a) fun hmem ↦
        (ht_a.2.trans_le (min_le_left _ _)).not_ge hmem.1
    have hval2 : c₂ t = cMin := bangCtrl_eq_of_mem_Ico hτ (ha_sub ht_a)
      ⟨ht_a.1, ht_a.2.trans_le (min_le_right _ _)⟩
    rw [hval1, hval2] at ht_eq; exact hc.ne' ht_eq
  exact ⟨c₂, v₂, hc₂B, isAdmissibleCtrl2_inClassBTau hτ hc hv0 hv hL hstar_Icc hc₂B,
    hnot_ae_Ico, fun h ↦ hnot_ae_Ico (ae_restrict_of_ae h),
    inClassBTau_cost2_eq hτ hc hv0 hv hL hstar_Icc hc₂B
      (oneSwitchPair_mem_inClassBTau hτ hc hv0 hv hL hstar_Icc),
    fun _ _ hc₀ ↦ (th2_part2 hk hτ hcMin hc hv0 hv hn hc₀ hc₂B).2⟩

private lemma exists_th2_case_witness {L k n cMin cMax cBar vMin vMax vBar a b₁ b₂ : ℝ}
    (hk : 0 < k) (hcMin : 0 < cMin) (hc : cMin < cMax) (hv0 : 0 < vMin) (hv : vMin < vMax)
    (hn : 1 < n) (hL_mem : L ∈ Icc (vMin * 2) (vMax * 2))
    (hstar : cBar * vBar * 2 / L ∈ Ioo cMin cMax)
    (ha_lo : vMin ≤ a - 1 / 4) (ha_hi : a + 1 / 4 ≤ vMax)
    (hb₁ : b₁ ∈ Icc cMin cMax) (hb₂ : b₂ ∈ Icc cMin cMax) (hb_ne : b₁ ≠ b₂)
    (hL : L = 2 * a) (hcv : (b₁ + b₂) * a / 2 = cBar * vBar) :
    ∃ (c₀ v cB vB : ℝ → ℝ),
      IsAdmissibleCtrl2 L 2 cMin cMax cBar vMin vMax vBar c₀ v ∧
      (∃ t₁ t₂, c₀ t₁ ≠ c₀ t₂) ∧ (∃ s₁ s₂, v s₁ ≠ v s₂) ∧
      InClassBTau L 2 cMin cMax cBar vMin vMax vBar cB vB ∧
      IsAdmissibleCtrl2 L 2 cMin cMax cBar vMin vMax vBar cB vB ∧
      cost2 L k n 2 cB vB < cost2 L k n 2 (fun _ ↦ cBar * vBar * 2 / L) (fun _ ↦ L / 2) ∧
      cost2 L k n 2 cB vB ≤ cost2 L k n 2 c₀ v := by
  let v : ℝ → ℝ := fun t ↦ a + (1 / 4) * Real.sin (2 * Real.pi * t)
  let c₀ : ℝ → ℝ := PeriodicExtension.periodicExtend 0 2 (fun t ↦ if t < 1 then b₁ else b₂)
  obtain ⟨hadm, hv_ne, hu_ne⟩ := witness_pair_admissible ha_lo ha_hi hb₁ hb₂ hb_ne hL hcv
  let p := oneSwitchPair L 2 cMin cMax cBar vMin vMax vBar
  have hpB := oneSwitchPair_mem_inClassBTau (by norm_num) hc hv0 hv hL_mem ⟨hstar.1.le, hstar.2.le⟩
  exact ⟨c₀, v, p.1, p.2, hadm, ⟨1 / 2, 3 / 2, hu_ne⟩, ⟨1 / 4, 0, hv_ne⟩, hpB,
    (th2_part2 hk (by norm_num) hcMin hc hv0 hv hn hadm hpB).1,
    th2_part2_lt_steady hk (by norm_num) hcMin hc hv0 hv hL_mem hstar hn hpB,
    (th2_part2 hk (by norm_num) hcMin hc hv0 hv hn hadm hpB).2⟩

/-- Joint intended-domain non-vacuity witnesses for both Case `(i)` (`κ < 0`,
`L = 3, τ = 2, cBar = 7/4, vMin = 1, vMax = 2`) and Case `(ii)` (`κ > 0`,
`L = 2, τ = 2, cBar = 2, vMin = 1/2, vMax = 3/2`) with non-constant admissible pairs `(c₀, v)`,
optimal bang-bang pairs `(cB, vB) ∈ \mathcal{B}_\tau`, strict steady-state improvement, and
global optimality over `(c₀, v)`. -/
theorem exists_th2_witness :
    (∃ (L τ k n cMin cMax cBar vMin vMax vBar : ℝ) (c₀ v cB vB : ℝ → ℝ),
      0 < L ∧ 0 < τ ∧ 0 < k ∧ 1 < n ∧ 0 < cMin ∧ cMin < cMax ∧ 0 < vMin ∧ vMin < vMax ∧
      cBar ∈ Icc cMin cMax ∧ vBar ∈ Icc vMin vMax ∧
      L ∈ Icc (vMin * τ) (vMax * τ) ∧ cBar * vBar * τ / L ∈ Ioo cMin cMax ∧
      kappa2 L τ cMin cMax cBar vMin vMax vBar < 0 ∧
      IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c₀ v ∧
      (∃ t₁ t₂, c₀ t₁ ≠ c₀ t₂) ∧ (∃ s₁ s₂, v s₁ ≠ v s₂) ∧
      InClassBTau L τ cMin cMax cBar vMin vMax vBar cB vB ∧
      IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar cB vB ∧
      cost2 L k n τ cB vB < cost2 L k n τ (fun _ ↦ cBar * vBar * τ / L) (fun _ ↦ L / τ) ∧
      cost2 L k n τ cB vB ≤ cost2 L k n τ c₀ v) ∧
    (∃ (L τ k n cMin cMax cBar vMin vMax vBar : ℝ) (c₀ v cB vB : ℝ → ℝ),
      0 < L ∧ 0 < τ ∧ 0 < k ∧ 1 < n ∧ 0 < cMin ∧ cMin < cMax ∧ 0 < vMin ∧ vMin < vMax ∧
      cBar ∈ Icc cMin cMax ∧ vBar ∈ Icc vMin vMax ∧
      L ∈ Icc (vMin * τ) (vMax * τ) ∧ cBar * vBar * τ / L ∈ Ioo cMin cMax ∧
      0 < kappa2 L τ cMin cMax cBar vMin vMax vBar ∧
      IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar c₀ v ∧
      (∃ t₁ t₂, c₀ t₁ ≠ c₀ t₂) ∧ (∃ s₁ s₂, v s₁ ≠ v s₂) ∧
      InClassBTau L τ cMin cMax cBar vMin vMax vBar cB vB ∧
      IsAdmissibleCtrl2 L τ cMin cMax cBar vMin vMax vBar cB vB ∧
      cost2 L k n τ cB vB < cost2 L k n τ (fun _ ↦ cBar * vBar * τ / L) (fun _ ↦ L / τ) ∧
      cost2 L k n τ cB vB ≤ cost2 L k n τ c₀ v) := by
  constructor
  · obtain ⟨c₀, v, cB, vB, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_th2_case_witness (L := 3) (k := 1) (n := 2) (cMin := 1) (cMax := 3) (cBar := 7 / 4)
        (vMin := 1) (vMax := 2) (vBar := 1) (a := 3 / 2) (b₁ := 4 / 3) (b₂ := 1) zero_lt_one
        zero_lt_one (by norm_num) zero_lt_one (by norm_num) one_lt_two ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    exact ⟨3, 2, 1, 2, 1, 3, 7 / 4, 1, 2, 1, c₀, v, cB, vB, by norm_num, by norm_num, zero_lt_one,
      one_lt_two, zero_lt_one, by norm_num, zero_lt_one, by norm_num, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      by rw [kappa2_apply]; norm_num, h1, h2, h3, h4, h5, h6, h7⟩
  · obtain ⟨c₀, v, cB, vB, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_th2_case_witness (L := 2) (k := 1) (n := 2) (cMin := 1) (cMax := 3) (cBar := 2)
        (vMin := 1 / 2) (vMax := 3 / 2) (vBar := 1) (a := 1) (b₁ := 3) (b₂ := 1) zero_lt_one
        zero_lt_one (by norm_num) (by norm_num) (by norm_num) one_lt_two ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    exact ⟨2, 2, 1, 2, 1, 3, 2, 1 / 2, 3 / 2, 1, c₀, v, cB, vB, by norm_num, by norm_num,
      zero_lt_one, one_lt_two, zero_lt_one, by norm_num, by norm_num, by norm_num,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, by rw [kappa2_apply]; norm_num, h1, h2, h3, h4, h5, h6, h7⟩

end MainTheorem2

end Papers.arxiv_2308_04804.PlugFlowReactor
