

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

public import Papers.arxiv_2308_04804.TimeVaryingControl

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Case Study for Periodic Optimal Control of a Plug Flow Reactor

Formalizes the numerical and parametric case study from Section `\ref{case_study}` of
`arXiv:2308.04804` (`main.tex`, lines 683–830) and
`perc1.tikz` (line 130).

## Main declarations

* **Case-study parameter values and kernel reductions**: `PlugFlowReactor.caseCBar`,
  `PlugFlowReactor.caseN`, `PlugFlowReactor.caseK`, `PlugFlowReactor.caseCMax`,
  `PlugFlowReactor.caseL`, `PlugFlowReactor.caseV`, `PlugFlowReactor.caseCMin`,
  `PlugFlowReactor.caseTau`, `PlugFlowReactor.caseVMin`, `PlugFlowReactor.caseVMax`,
  `PlugFlowReactor.caseVBar`, `PlugFlowReactor.case_params_feasible`,
  `PlugFlowReactor.phiFn_case_eq`, `PlugFlowReactor.psiFn_case_eq`.
* **Single-input case study, exact costs, bounds, and comparisons**:
  `PlugFlowReactor.caseSinCtrl` (`_def`, `_apply`, `_mem_isAdmissibleCtrl`),
  `PlugFlowReactor.case1BangCtrl` (`_def`, `_apply`, `_eq_left`, `_eq_right`, `_periodic`,
  `_mem_isBangBangCtrl`, `_mem_isAdmissibleCtrl`, `_optimal`),
  `PlugFlowReactor.cost1_caseSinCtrl_eq`, `PlugFlowReactor.cost1_caseSinCtrl_bounds`,
  `PlugFlowReactor.cost1_case1BangCtrl_eq`, `PlugFlowReactor.cost1_case1BangCtrl_bounds`,
  `PlugFlowReactor.cost1_caseSteady_eq`, `PlugFlowReactor.cost1_caseSteady_bounds`,
  `PlugFlowReactor.erratum_case_study_steady_prefactor_disproof`,
  `PlugFlowReactor.case1_comparison_metrics`.
* **Amplitude laws and single-input improvement bound**: `PlugFlowReactor.costValues1`,
  `PlugFlowReactor.percValues1` (`_def`, `_apply`), `PlugFlowReactor.cost1_bangCtrl_alpha_eq`,
  `PlugFlowReactor.case1_perc_max_erratum`.
* **Two-input case study, inadmissibility analysis, optimal strategy, and residence-time
  collapse**: `PlugFlowReactor.case2EqV` (`_def`, `_apply`, `_eq_left`, `_eq_right`, `_periodic`,
  `_half_100`, `_integral_eq`), `PlugFlowReactor.costValues2`, `PlugFlowReactor.percValues2`
  (`_def`, `_apply`), `PlugFlowReactor.erratum_case2_eq_switching_not_admissible`,
  `PlugFlowReactor.case2_eq_switching_half_values`,
  `PlugFlowReactor.cost2_inClassBTau_eq_cost1_of_L_eq`, `PlugFlowReactor.case2SymmBangPair`
  (`_def`, `_apply`), `PlugFlowReactor.kappa2_case2_eq`,
  `PlugFlowReactor.case2SymmBangPair_mem_inClassBTau`,
  `PlugFlowReactor.case2SymmBangPair_mem_isAdmissibleCtrl2`,
  `PlugFlowReactor.cost2_case2SymmBangPair_eq`,
  `PlugFlowReactor.case2_symm_optimal_and_zero_gain`, `PlugFlowReactor.case2_boundary_degenerate`.

## Source correspondence

Formalizes Section `\ref{case_study}` of `main.tex`
(`arXiv:2308.04804`, lines 683–830):
- `\eqref{values}` (L688–699): `caseCBar`–`caseTau`, `caseVMin`–`caseVBar`,
  `case_params_feasible`, `phiFn_case_eq`, `psiFn_case_eq`.
- Section 4.1 single-input controls, costs, and metrics (L700–734): `caseSinCtrl`,
  `case1BangCtrl`, `cost1_caseSinCtrl_eq`, `cost1_caseSinCtrl_bounds`, `cost1_case1BangCtrl_eq`,
  `cost1_case1BangCtrl_bounds`, `cost1_caseSteady_eq`, `cost1_caseSteady_bounds`,
  `erratum_case_study_steady_prefactor_disproof`, `case1_comparison_metrics`.
- Section 4.2 single-input amplitude laws `\eqref{cost_values_1}`, `\eqref{perc_values_1}` and
  `perc1.tikz` line 130 (L762–793): `costValues1`, `percValues1`, `cost1_bangCtrl_alpha_eq`,
  `case1_perc_max_erratum`.
- Two-input equal-switching example, `\eqref{cost_values_2}`, `\eqref{perc_values_2}`, true
  `\mathcal{B}_{100}` solution, residence-time collapse, and boundary remark (L735–829):
  `case2EqV`, `costValues2`, `percValues2`, `erratum_case2_eq_switching_not_admissible`,
  `case2_eq_switching_half_values`, `cost2_inClassBTau_eq_cost1_of_L_eq`, `case2SymmBangPair`,
  `kappa2_case2_eq`, `case2SymmBangPair_mem_inClassBTau`,
  `case2SymmBangPair_mem_isAdmissibleCtrl2`, `cost2_case2SymmBangPair_eq`,
  `case2_symm_optimal_and_zero_gain`, `case2_boundary_degenerate`.

-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2308_04804.PlugFlowReactor

/-! ### 1. Case-Study Parameters and Kernel Reductions -/

section CaseParameters

/-- Steady-state inlet concentration parameter `\overline{C} = 1` (mol m⁻³). -/
noncomputable def caseCBar : ℝ := 1
lemma caseCBar_def : caseCBar = 1 := rfl
@[simp, grind =] lemma caseCBar_eq : caseCBar = 1 := rfl

/-- Reaction order parameter `n = 2`. -/
noncomputable def caseN : ℝ := 2
lemma caseN_def : caseN = 2 := rfl
@[simp, grind =] lemma caseN_eq : caseN = 2 := rfl

/-- Kinetic rate constant `k = 1 / 1000` (s⁻¹ mol⁻¹). -/
noncomputable def caseK : ℝ := 1 / 1000
lemma caseK_def : caseK = 1 / 1000 := rfl
@[simp, grind =] lemma caseK_eq : caseK = 1 / 1000 := rfl

/-- Maximum inlet concentration bound `C_max = 3 / 2` (mol m⁻³). -/
noncomputable def caseCMax : ℝ := 3 / 2
lemma caseCMax_def : caseCMax = 3 / 2 := rfl
@[simp, grind =] lemma caseCMax_eq : caseCMax = 3 / 2 := rfl

/-- Reactor tube length `L = 1` (m). -/
noncomputable def caseL : ℝ := 1
lemma caseL_def : caseL = 1 := rfl
@[simp, grind =] lemma caseL_eq : caseL = 1 := rfl

/-- Constant flow rate `v = 1 / 100` (m s⁻¹) for the single-input case study. -/
noncomputable def caseV : ℝ := 1 / 100
lemma caseV_def : caseV = 1 / 100 := rfl
@[simp, grind =] lemma caseV_eq : caseV = 1 / 100 := rfl

/-- Minimum inlet concentration bound `C_min = 1 / 2` (mol m⁻³). -/
noncomputable def caseCMin : ℝ := 1 / 2
lemma caseCMin_def : caseCMin = 1 / 2 := rfl
@[simp, grind =] lemma caseCMin_eq : caseCMin = 1 / 2 := rfl

/-- Control period `τ = 100` (s). -/
noncomputable def caseTau : ℝ := 100
lemma caseTau_def : caseTau = 100 := rfl
@[simp, grind =] lemma caseTau_eq : caseTau = 100 := rfl

/-- Minimum flow-rate bound `v_min = 1 / 200` (m s⁻¹) for the 50% two-input case study. -/
noncomputable def caseVMin : ℝ := 1 / 200
lemma caseVMin_def : caseVMin = 1 / 200 := rfl
@[simp, grind =] lemma caseVMin_eq : caseVMin = 1 / 200 := rfl

/-- Maximum flow-rate bound `v_max = 3 / 200` (m s⁻¹) for the 50% two-input case study. -/
noncomputable def caseVMax : ℝ := 3 / 200
lemma caseVMax_def : caseVMax = 3 / 200 := rfl
@[simp, grind =] lemma caseVMax_eq : caseVMax = 3 / 200 := rfl

/-- Mean flow-rate parameter `\overline{v} = 1 / 100` (m s⁻¹) for the two-input case study. -/
noncomputable def caseVBar : ℝ := 1 / 100
lemma caseVBar_def : caseVBar = 1 / 100 := rfl
@[simp, grind =] lemma caseVBar_eq : caseVBar = 1 / 100 := rfl

/-- Feasibility verification for the baseline case-study parameters: positivity, strict interval
ordering, residence-time equality `L = vBar * τ`, and interior isoperimetric average. -/
theorem case_params_feasible :
    0 < caseL ∧ 0 < caseV ∧ 0 < caseK ∧ 1 < caseN ∧ 0 < caseCMin ∧ caseCMin < caseCMax ∧
    caseCBar ∈ Icc caseCMin caseCMax ∧ 0 < caseTau ∧ 0 < caseVMin ∧ caseVMin < caseVMax ∧
    caseVBar ∈ Icc caseVMin caseVMax ∧ caseL = caseVBar * caseTau ∧
    caseL ∈ Icc (caseVMin * caseTau) (caseVMax * caseTau) ∧
    caseCBar * caseVBar * caseTau / caseL ∈ Ioo caseCMin caseCMax := by
  simp only [caseL_eq, caseV_eq, caseK_eq, caseN_eq, caseCMin_eq, caseCMax_eq, caseCBar_eq,
    caseTau_eq, caseVMin_eq, caseVMax_eq, caseVBar_eq, mem_Icc, mem_Ioo]
  norm_num

/-- Closed-form reduction of the constant-velocity cost kernel `\Phi` under the case-study
parameters `L = 1`, `v = 1 / 100`, `k = 1 / 1000`, `n = 2` for `ξ > 0`. -/
theorem phiFn_case_eq {ξ : ℝ} (hξ : 0 < ξ) :
    phiFn 1 (1 / 100) (1 / 1000) 2 ξ = 10 * ξ / (10 + ξ) := by
  rw [phiFn_apply]
  have hexp1 : -((2 : ℝ) - 1) = -1 := by norm_num
  have hexp2 : -(((2 : ℝ) - 1)⁻¹) = -1 := by norm_num
  have hconst : (1 / 1000 : ℝ) * 1 * (2 - 1) / (1 / 100) = 1 / 10 := by norm_num
  rw [hexp1, hexp2, hconst, Real.rpow_neg_one, Real.rpow_neg_one]
  have hden : 10 + ξ ≠ 0 := by linarith
  have hsum : ξ⁻¹ + 1 / 10 ≠ 0 := by positivity
  field_simp [hξ.ne', hden, hsum]

/-- Closed-form reduction of the residence-time cost kernel `\Psi` under the case-study
parameters `τ = 100`, `k = 1 / 1000`, `n = 2` for `ξ > 0`. -/
theorem psiFn_case_eq {ξ : ℝ} (hξ : 0 < ξ) :
    psiFn 100 (1 / 1000) 2 ξ = 10 * ξ / (10 + ξ) := by
  have heq : psiFn 100 (1 / 1000) 2 ξ = phiFn 1 (1 / 100) (1 / 1000) 2 ξ := by
    rw [phiFn_eq_psiFn]
    norm_num
  rw [heq, phiFn_case_eq hξ]

end CaseParameters

/-! ### 2. Single-Input Case Study Controls, Costs, Bounds, and Comparisons -/

section SingleInputCaseStudy

/-- Sinusoidal single-input control with period `100`, range `[1 / 2, 3 / 2]`, and mean `1`. -/
noncomputable def caseSinCtrl : ℝ → ℝ :=
  sinusoidalCtrl 100 (1 / 2) (3 / 2)
lemma caseSinCtrl_def : caseSinCtrl = sinusoidalCtrl 100 (1 / 2) (3 / 2) := rfl
@[simp, grind =]
lemma caseSinCtrl_apply (t : ℝ) :
    caseSinCtrl t = 1 + (1 / 2) * Real.sin (Real.pi * t / 50) := by
  rw [caseSinCtrl_def, sinusoidalCtrl_apply]
  rw [show ((1 / 2 : ℝ) + 3 / 2) / 2 = 1 by norm_num,
    show ((3 / 2 : ℝ) - 1 / 2) / 2 = 1 / 2 by norm_num,
    show 2 * Real.pi / 100 * t = Real.pi * t / 50 by ring]

/-- Admissibility of `caseSinCtrl` in `\mathcal{U}_{100}` with mean `1`. -/
theorem caseSinCtrl_mem_isAdmissibleCtrl :
    IsAdmissibleCtrl 100 (1 / 2) (3 / 2) 1 caseSinCtrl := by
  rw [caseSinCtrl_def]
  have hadm := sinusoidalCtrl_mem_isAdmissibleCtrl (τ := 100) (cMin := 1 / 2) (cMax := 3 / 2)
    (by norm_num) (by norm_num)
  simpa only [show ((1 / 2 : ℝ) + 3 / 2) / 2 = 1 by norm_num] using hadm

/-- Single-switching bang-bang control with period `100`, taking value `3 / 2` on `[0, 50)` and
`1 / 2` on `[50, 100)`. -/
noncomputable def case1BangCtrl : ℝ → ℝ :=
  bangCtrl 100 (1 / 2) (3 / 2) (Ico 50 100)
lemma case1BangCtrl_def : case1BangCtrl = bangCtrl 100 (1 / 2) (3 / 2) (Ico 50 100) := rfl
@[simp, grind =]
lemma case1BangCtrl_apply (t : ℝ) :
    case1BangCtrl t = bangCtrl 100 (1 / 2) (3 / 2) (Ico 50 100) t := rfl

lemma case1BangCtrl_eq_left {t : ℝ} (ht : t ∈ Ico 0 50) : case1BangCtrl t = 3 / 2 := by
  rw [case1BangCtrl_apply]
  exact bangCtrl_eq_of_notMem_Ico (by norm_num) ⟨ht.1, by linarith [ht.2]⟩
    fun h ↦ by linarith [ht.2, h.1]

lemma case1BangCtrl_eq_right {t : ℝ} (ht : t ∈ Ico 50 100) : case1BangCtrl t = 1 / 2 := by
  rw [case1BangCtrl_apply]
  exact bangCtrl_eq_of_mem_Ico (by norm_num) ⟨by linarith [ht.1], ht.2⟩ ht

/-- The bang-bang control `case1BangCtrl` belongs to `IsBangBangCtrl 100 (1 / 2) (3 / 2) 1`. -/
theorem case1BangCtrl_mem_isBangBangCtrl :
    IsBangBangCtrl 100 (1 / 2) (3 / 2) 1 case1BangCtrl := by
  rw [isBangBangCtrl_iff]
  refine ⟨Ico 50 100, measurableSet_Ico.nullMeasurableSet, Ico_subset_Ico_left (by norm_num),
    ?_, case1BangCtrl_def⟩
  rw [Real.volume_Ico]
  norm_num

/-- Admissibility of `case1BangCtrl` in `\mathcal{U}_{100}` with mean `1`. -/
theorem case1BangCtrl_mem_isAdmissibleCtrl :
    IsAdmissibleCtrl 100 (1 / 2) (3 / 2) 1 case1BangCtrl := by
  rw [case1BangCtrl_def]
  refine isAdmissibleCtrl_bangCtrl (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
    measurableSet_Ico.nullMeasurableSet (Ico_subset_Ico_left (by norm_num)) ?_
  rw [Real.volume_Ico]
  norm_num

/-- Periodicity of `case1BangCtrl` with period `100`. -/
theorem case1BangCtrl_periodic : Function.Periodic case1BangCtrl 100 :=
  case1BangCtrl_mem_isAdmissibleCtrl.periodic

/-- Global optimality of `case1BangCtrl` among all admissible `100`-periodic controls with values
in `[1 / 2, 3 / 2]` and mean `1`. -/
theorem case1BangCtrl_optimal {c₀ : ℝ → ℝ} (hc₀ : IsAdmissibleCtrl 100 (1 / 2) (3 / 2) 1 c₀) :
    cost1 1 (1 / 100) (1 / 1000) 2 100 case1BangCtrl ≤
      cost1 1 (1 / 100) (1 / 1000) 2 100 c₀ :=
  (th1_part3 zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_lt_two hc₀ case1BangCtrl_mem_isBangBangCtrl).2

/-- Exact closed-form outlet cost of the sinusoidal control `caseSinCtrl`:
`cost1 1 (1 / 100) (1 / 1000) 2 100 caseSinCtrl = 1 / 10 - 2 / √483`. -/
theorem cost1_caseSinCtrl_eq :
    cost1 1 (1 / 100) (1 / 1000) 2 100 caseSinCtrl = 1 / 10 - 2 / Real.sqrt 483 := by
  rw [cost1_ne_one_eq_phiFn (by norm_num) caseSinCtrl_mem_isAdmissibleCtrl.periodic]
  have hpos_sin : ∀ t : ℝ, 0 < caseSinCtrl t := fun t ↦
    lt_of_lt_of_le (by norm_num) (caseSinCtrl_mem_isAdmissibleCtrl.bounds t).1
  have hpos_den : ∀ t : ℝ, 0 < 11 + (1 / 2) * Real.sin (Real.pi * t / 50) := fun t ↦ by
    linarith [Real.neg_one_le_sin (Real.pi * t / 50)]
  have hintegrand : (fun t ↦ phiFn 1 (1 / 100) (1 / 1000) 2 (caseSinCtrl t)) =
      fun t ↦ 10 - 100 * (11 + (1 / 2) * Real.sin (Real.pi * t / 50))⁻¹ := by
    ext t
    rw [phiFn_case_eq (hpos_sin t), caseSinCtrl_apply,
      show 10 + (1 + (1 / 2) * Real.sin (Real.pi * t / 50)) =
        11 + (1 / 2) * Real.sin (Real.pi * t / 50) by ring]
    have hd' : 11 + (1 / 2) * Real.sin (Real.pi * t / 50) ≠ 0 := (hpos_den t).ne'
    have hadd : 10 * (1 + 1 / 2 * Real.sin (Real.pi * t / 50)) =
        10 * (11 + 1 / 2 * Real.sin (Real.pi * t / 50)) - 100 := by ring
    rw [hadd, sub_div, mul_div_cancel_right₀ _ hd', div_eq_mul_inv]
  let f : ℝ → ℝ := fun t ↦ (11 + (1 / 2) * Real.sin (Real.pi * t / 50))⁻¹
  have hf_cont : Continuous f := by
    refine (continuous_const.add (continuous_const.mul (Real.continuous_sin.comp
      ((continuous_const.mul continuous_id).div_const 50)))).inv₀ fun t ↦ (hpos_den t).ne'
  have hsub : ∫ t in (0 : ℝ)..100, (10 - 100 * f t) =
      (∫ _ in (0 : ℝ)..100, (10 : ℝ)) - 100 * ∫ t in (0 : ℝ)..100, f t := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hf_cont.const_mul 100).intervalIntegrable 0 100), intervalIntegral.integral_const_mul]
  have hcomp : ∫ t in (0 : ℝ)..100, f t =
      (Real.pi / 50)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (11 + (1 / 2) * Real.sin θ)⁻¹ := by
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun θ ↦ (11 + (1 / 2) * Real.sin θ)⁻¹)
      (div_ne_zero Real.pi_ne_zero (by norm_num) : Real.pi / 50 ≠ 0) (a := 0) (b := 100)
    have hrew : (fun t ↦ (11 + (1 / 2) * Real.sin (Real.pi / 50 * t))⁻¹) = f := by
      ext t
      dsimp only [f]
      ring_nf
    rw [hrew, mul_zero, show Real.pi / 50 * 100 = 2 * Real.pi by ring, smul_eq_mul] at hmul
    exact hmul
  have htrig : ∫ θ in (0 : ℝ)..(2 * Real.pi), (11 + (1 / 2) * Real.sin θ)⁻¹ =
      2 * Real.pi / (Real.sqrt 483 / 2) := by
    rw [intervalIntegral_inv_add_mul_sin_two_pi (a := 11) (b := 1 / 2) (by norm_num)]
    have hsqrt : Real.sqrt (11 ^ 2 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 483 / 2 := by
      rw [show (11 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 = 483 / 2 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
  rw [hintegrand]
  change (1 / 100 / 100) * ∫ t in (0 : ℝ)..100, (10 - 100 * f t) = _
  rw [hsub, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hcomp, htrig]
  have hsqrt_ne : Real.sqrt 483 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [Real.pi_ne_zero, hsqrt_ne]
  ring

private lemma cost1_caseSinCtrl_tight_bounds :
    (1 / 10 - 2 / (219772609 / 10 ^ 7 : ℝ)) < cost1 1 (1 / 100) (1 / 1000) 2 100 caseSinCtrl ∧
    cost1 1 (1 / 100) (1 / 1000) 2 100 caseSinCtrl < (1 / 10 - 2 / (219772610 / 10 ^ 7 : ℝ)) := by
  have hlo : (219772609 / 10 ^ 7 : ℝ) < Real.sqrt 483 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 483 < (219772610 / 10 ^ 7 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hdiv_hi : (2 : ℝ) / Real.sqrt 483 < 2 / (219772609 / 10 ^ 7) :=
    div_lt_div_of_pos_left zero_lt_two (by norm_num) hlo
  have hdiv_lo : (2 : ℝ) / (219772610 / 10 ^ 7) < 2 / Real.sqrt 483 :=
    div_lt_div_of_pos_left zero_lt_two (Real.sqrt_pos.2 (by norm_num)) hhi
  rw [cost1_caseSinCtrl_eq]
  exact ⟨by linarith, by linarith⟩

/-- Tight rational bracket `899684 / 10^8 < cost1 ... caseSinCtrl < 899685 / 10^8` matching the
rounded value `8.9968e-3`. -/
theorem cost1_caseSinCtrl_bounds :
    (899684 / 10 ^ 8 : ℝ) < cost1 1 (1 / 100) (1 / 1000) 2 100 caseSinCtrl ∧
    cost1 1 (1 / 100) (1 / 1000) 2 100 caseSinCtrl < 899685 / 10 ^ 8 := by
  obtain ⟨hlo, hhi⟩ := cost1_caseSinCtrl_tight_bounds
  exact ⟨lt_trans (by norm_num) hlo, lt_trans hhi (by norm_num)⟩

/-- Exact rational cost of the bang-bang control `case1BangCtrl`: `43 / 4830`. -/
theorem cost1_case1BangCtrl_eq :
    cost1 1 (1 / 100) (1 / 1000) 2 100 case1BangCtrl = 43 / 4830 := by
  rw [case1BangCtrl_def, cost1_bangCtrl_eq (cBar := 1) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by norm_num) measurableSet_Ico.nullMeasurableSet
    (Ico_subset_Ico_left (by norm_num)) (by rw [Real.volume_Ico]; norm_num),
    phiFn_case_eq (by norm_num), phiFn_case_eq (by norm_num)]
  norm_num

/-- Rational bracket `890269 / 10^8 < cost1 ... case1BangCtrl < 890270 / 10^8` matching the
rounded value `8.9027e-3`. -/
theorem cost1_case1BangCtrl_bounds :
    (890269 / 10 ^ 8 : ℝ) < cost1 1 (1 / 100) (1 / 1000) 2 100 case1BangCtrl ∧
    cost1 1 (1 / 100) (1 / 1000) 2 100 case1BangCtrl < 890270 / 10 ^ 8 := by
  rw [cost1_case1BangCtrl_eq]
  norm_num

/-- Exact rational cost of the steady-state control `c₀ ≡ 1`: `1 / 110`. -/
theorem cost1_caseSteady_eq :
    cost1 1 (1 / 100) (1 / 1000) 2 100 (fun _ ↦ 1) = 1 / 110 := by
  rw [cost1_ne_one_eq_phiFn (by norm_num) (fun _ ↦ rfl), phiFn_case_eq zero_lt_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  norm_num

/-- Rational bracket `909090 / 10^8 < cost1 ... (fun _ ↦ 1) < 909091 / 10^8` matching the
rounded value `9.0909e-3`. -/
theorem cost1_caseSteady_bounds :
    (909090 / 10 ^ 8 : ℝ) < cost1 1 (1 / 100) (1 / 1000) 2 100 (fun _ ↦ 1) ∧
    cost1 1 (1 / 100) (1 / 1000) 2 100 (fun _ ↦ 1) < 909091 / 10 ^ 8 := by
  rw [cost1_caseSteady_eq]
  norm_num

/-- Disproof of the `10^{-2}` prefactor in the displayed steady-state integral: replacing
`v / τ = 10^{-4}` by `10^{-2}` yields `10 / 11`, which disagrees with the true steady-state cost
`1 / 110`. -/
theorem erratum_case_study_steady_prefactor_disproof :
    (1 / 10 : ℝ) ^ 2 * ∫ _ in (0 : ℝ)..100, (10 * 1 / (10 + 1)) = 10 / 11 ∧
    (1 / 10 : ℝ) ^ 2 * ∫ _ in (0 : ℝ)..100, (10 * 1 / (10 + 1)) ≠
      cost1 1 (1 / 100) (1 / 1000) 2 100 (fun _ ↦ 1) := by
  have hval : (1 / 10 : ℝ) ^ 2 * ∫ _ in (0 : ℝ)..100, (10 * 1 / (10 + 1)) = 10 / 11 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, cost1_caseSteady_eq]
  norm_num

/-- Verified comparison metrics between `case1BangCtrl`, `caseSinCtrl`, and steady-state
operation: cost difference in `(9.4155e-5, 9.4160e-5)`, improvement over sinusoidal control in
`(1.046%, 1.047%)`, and improvement over steady state equal to `1000 / 483 % ∈ (2.070%, 2.071%)`.
-/
theorem case1_comparison_metrics :
    let Jsin := cost1 1 (1 / 100) (1 / 1000) 2 100 caseSinCtrl
    let Jbang := cost1 1 (1 / 100) (1 / 1000) 2 100 case1BangCtrl
    let Jsteady := cost1 1 (1 / 100) (1 / 1000) 2 100 (fun _ ↦ 1)
    (94155 / 10 ^ 9 : ℝ) < Jsin - Jbang ∧ Jsin - Jbang < 94160 / 10 ^ 9 ∧
    (1046 / 10 ^ 3 : ℝ) < 100 * (1 - Jbang / Jsin) ∧
    100 * (1 - Jbang / Jsin) < 1047 / 10 ^ 3 ∧
    100 * (1 - Jbang / Jsteady) = 1000 / 483 ∧
    (2070 / 10 ^ 3 : ℝ) < 1000 / 483 ∧ (1000 / 483 : ℝ) < 2071 / 10 ^ 3 := by
  intro Jsin Jbang Jsteady
  obtain ⟨hlo, hhi⟩ := cost1_caseSinCtrl_tight_bounds
  have hlo' : (1 / 10 - 2 / (219772609 / 10 ^ 7 : ℝ)) < Jsin := hlo
  have hhi' : Jsin < (1 / 10 - 2 / (219772610 / 10 ^ 7 : ℝ)) := hhi
  have hJbang : Jbang = 43 / 4830 := cost1_case1BangCtrl_eq
  have hJsteady : Jsteady = 1 / 110 := cost1_caseSteady_eq
  have hJsin_pos : 0 < Jsin := lt_trans (by norm_num) hlo'
  have hlo_pos : (0 : ℝ) < 1 / 10 - 2 / (219772609 / 10 ^ 7) := by norm_num
  have hperc_lo : 100 * (1 - (43 / 4830) / (1 / 10 - 2 / (219772609 / 10 ^ 7 : ℝ))) <
      100 * (1 - Jbang / Jsin) := by
    rw [hJbang]
    have hdiv := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 43 / 4830) hlo_pos hlo'
    linarith
  have hperc_hi : 100 * (1 - Jbang / Jsin) <
      100 * (1 - (43 / 4830) / (1 / 10 - 2 / (219772610 / 10 ^ 7 : ℝ))) := by
    rw [hJbang]
    have hdiv := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 43 / 4830) hJsin_pos hhi'
    linarith
  refine ⟨by rw [hJbang]; linarith, by rw [hJbang]; linarith,
    lt_trans (by norm_num) hperc_lo, lt_trans hperc_hi (by norm_num), ?_, by norm_num, by norm_num⟩
  rw [hJbang, hJsteady]
  norm_num

end SingleInputCaseStudy

/-! ### 3. Amplitude Laws and Maximum Single-Input Improvement Bound -/

section AmplitudeLaws

/-- Single-input bang-bang cost as a function of the normalized concentration amplitude `α`:
`(α^2 - 11) / (10 α^2 - 1210)`. -/
noncomputable def costValues1 (α : ℝ) : ℝ :=
  (α ^ 2 - 11) / (10 * α ^ 2 - 1210)
lemma costValues1_def (α : ℝ) :
    costValues1 α = (α ^ 2 - 11) / (10 * α ^ 2 - 1210) := rfl
@[simp, grind =]
lemma costValues1_apply (α : ℝ) :
    costValues1 α = (α ^ 2 - 11) / (10 * α ^ 2 - 1210) := rfl

/-- Single-input percentage improvement over steady state as a function of the normalized
concentration amplitude `α`: `1000 α^2 / (121 - α^2)`. -/
noncomputable def percValues1 (α : ℝ) : ℝ :=
  1000 * α ^ 2 / (121 - α ^ 2)
lemma percValues1_def (α : ℝ) :
    percValues1 α = 1000 * α ^ 2 / (121 - α ^ 2) := rfl
@[simp, grind =]
lemma percValues1_apply (α : ℝ) :
    percValues1 α = 1000 * α ^ 2 / (121 - α ^ 2) := rfl

/-- Exact amplitude-dependent cost and percentage-improvement formulas for the single-input
bang-bang control `bangCtrl 100 (1 - α) (1 + α) (Ico 50 100)` when `α ∈ (0, 1)`. -/
theorem cost1_bangCtrl_alpha_eq {α : ℝ} (hα : α ∈ Ioo 0 1) :
    let cB := bangCtrl 100 (1 - α) (1 + α) (Ico 50 100)
    IsBangBangCtrl 100 (1 - α) (1 + α) 1 cB ∧
    IsAdmissibleCtrl 100 (1 - α) (1 + α) 1 cB ∧
    cost1 1 (1 / 100) (1 / 1000) 2 100 cB = costValues1 α ∧
    100 * (1 - cost1 1 (1 / 100) (1 / 1000) 2 100 cB /
      cost1 1 (1 / 100) (1 / 1000) 2 100 (fun _ ↦ 1)) = percValues1 α := by
  intro cB
  have hc_lt : 1 - α < 1 + α := by linarith [hα.1]
  have hc_bar : (1 : ℝ) ∈ Icc (1 - α) (1 + α) := ⟨by linarith [hα.1], by linarith [hα.1]⟩
  have hvol : volume (Ico (50 : ℝ) 100) =
      ENNReal.ofReal (((1 + α) - 1) / ((1 + α) - (1 - α)) * 100) := by
    rw [Real.volume_Ico]
    have hfrac : ((1 + α) - 1) / ((1 + α) - (1 - α)) * 100 = 50 := by
      have hαne : α ≠ 0 := hα.1.ne'
      field_simp [hαne]
      ring
    rw [hfrac]
    norm_num
  have hbang : IsBangBangCtrl 100 (1 - α) (1 + α) 1 cB :=
    ⟨Ico 50 100, measurableSet_Ico.nullMeasurableSet, Ico_subset_Ico_left (by norm_num), hvol, rfl⟩
  have hadm : IsAdmissibleCtrl 100 (1 - α) (1 + α) 1 cB :=
    isAdmissibleCtrl_bangCtrl (by norm_num) hc_lt hc_bar measurableSet_Ico.nullMeasurableSet
      (Ico_subset_Ico_left (by norm_num)) hvol
  have hcost : cost1 1 (1 / 100) (1 / 1000) 2 100 cB = costValues1 α := by
    dsimp only [cB]
    rw [cost1_bangCtrl_eq (by norm_num) hc_lt hc_bar (by norm_num)
      measurableSet_Ico.nullMeasurableSet (Ico_subset_Ico_left (by norm_num)) hvol,
      phiFn_case_eq (by linarith [hα.2]), phiFn_case_eq (by linarith [hα.1]), costValues1_apply]
    have hαne : α ≠ 0 := hα.1.ne'
    have h3 : 10 * α ^ 2 - 1210 ≠ 0 := by nlinarith [hα.1, hα.2]
    have h121 : 121 - α ^ 2 ≠ 0 := by nlinarith [hα.1, hα.2]
    have h_lhs : 1 / 100 * ((1 + α - 1) / (1 + α - (1 - α)) * (10 * (1 - α) / (10 + (1 - α))) +
        (1 - (1 - α)) / (1 + α - (1 - α)) * (10 * (1 + α) / (10 + (1 + α)))) =
        (11 - α ^ 2) / (10 * (121 - α ^ 2)) := by
      rw [show (1 + α - 1) = α by ring, show (1 + α - (1 - α)) = 2 * α by ring,
        show (1 - (1 - α)) = α by ring, show 10 + (1 - α) = 11 - α by ring,
        show 10 + (1 + α) = 11 + α by ring]
      have h11m : 11 - α ≠ 0 := by linarith [hα.2]
      have h11p : 11 + α ≠ 0 := by linarith [hα.1]
      field_simp [hαne, h11m, h11p, h121]
      ring
    rw [h_lhs, div_eq_div_iff (by nlinarith [hα.1, hα.2]) h3]
    ring
  refine ⟨hbang, hadm, hcost, ?_⟩
  rw [hcost, cost1_caseSteady_eq, costValues1_apply, percValues1_apply]
  have hden1 : 10 * α ^ 2 - 1210 ≠ 0 := by nlinarith [hα.1, hα.2]
  have hden2 : 121 - α ^ 2 ≠ 0 := by nlinarith [hα.1, hα.2]
  rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, one_sub_div hden1, mul_div_assoc',
    div_eq_div_iff hden1 hden2]
  ring

/-- Rigorous monotonicity and supremum bound for `percValues1`: `percValues1` is strictly
increasing on `[0, 1]`, strictly exceeds `8.26` already at `α = 996 / 1000`, and has least upper
bound `25 / 3` on `(0, 1)` (`8.33333333333333` at `α = 1`). -/
theorem case1_perc_max_erratum :
    StrictMonoOn percValues1 (Icc 0 1) ∧
    (826 / 100 : ℝ) < percValues1 (996 / 1000) ∧
    IsLUB (percValues1 '' Ioo 0 1) (25 / 3) := by
  have hmono : StrictMonoOn percValues1 (Icc 0 1) := by
    intro x hx y hy hxy
    simp only [percValues1_apply]
    have hsq : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1, hxy]
    have hx_den : 0 < 121 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hy_den : 0 < 121 - y ^ 2 := by nlinarith [hy.1, hy.2]
    rw [div_lt_div_iff₀ hx_den hy_den]
    nlinarith
  have h996 : (826 / 100 : ℝ) < percValues1 (996 / 1000) := by
    rw [percValues1_apply]
    norm_num
  have hlub : IsLUB (percValues1 '' Ioo 0 1) (25 / 3) := by
    have hp1 : percValues1 1 = 25 / 3 := by
      rw [percValues1_apply]
      norm_num
    refine ⟨?_, ?_⟩
    · rintro y ⟨α, hα, rfl⟩
      rw [← hp1]
      exact (hmono ⟨hα.1.le, hα.2.le⟩ ⟨zero_le_one, le_rfl⟩ hα.2).le
    · intro b hb
      by_contra hlt
      have hb_lt : b < 25 / 3 := lt_of_not_ge hlt
      let ε : ℝ := 25 / 3 - b
      have hε : 0 < ε := sub_pos.2 hb_lt
      let δ : ℝ := min (1 / 2) (ε / 17)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_le_eps : δ ≤ ε / 17 := min_le_right _ _
      let α : ℝ := 1 - δ
      have hα_mem : α ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
      have hden_ge : (360 : ℝ) ≤ 3 * (121 - α ^ 2) := by
        nlinarith [hα_mem.1, hα_mem.2]
      have hgap : 25 / 3 - percValues1 α = 3025 * (1 - α) * (1 + α) / (3 * (121 - α ^ 2)) := by
        rw [percValues1_apply]
        have hden : 121 - α ^ 2 ≠ 0 := by nlinarith [hα_mem.1, hα_mem.2]
        field_simp [hden]
        ring
      have hnum_lt : 3025 * (1 - α) * (1 + α) < 6050 * δ := by
        have h1a : 1 - α = δ := by dsimp [α]; ring
        have h2a : 1 + α < 2 := by linarith [hα_mem.2]
        rw [h1a]
        nlinarith [hδ_pos]
      have hgap_lt : 25 / 3 - percValues1 α < ε := by
        rw [hgap, div_lt_iff₀ (by linarith)]
        have h1 : 6050 * δ ≤ ε * 360 := by linarith [hδ_le_eps]
        nlinarith [hden_ge, hε]
      have hle_b : percValues1 α ≤ b := hb ⟨α, hα_mem, rfl⟩
      dsimp only [ε] at hgap_lt
      linarith
  exact ⟨hmono, h996, hlub⟩

end AmplitudeLaws

/-! ### 4. Two-Input Case Study, Inadmissibility Erratum, and Residence-Time Collapse -/

section TwoInputCaseStudy

/-- Equal-switching flow-rate control with period `100`, taking value `(1 - β) / 100` on
`[0, 50)` and `(1 + β) / 100` on `[50, 100)`. -/
noncomputable def case2EqV (β : ℝ) : ℝ → ℝ :=
  bangCtrl 100 ((1 - β) / 100) ((1 + β) / 100) (Ico 0 50)
lemma case2EqV_def (β : ℝ) :
    case2EqV β = bangCtrl 100 ((1 - β) / 100) ((1 + β) / 100) (Ico 0 50) := rfl
@[simp, grind =]
lemma case2EqV_apply (β t : ℝ) :
    case2EqV β t = bangCtrl 100 ((1 - β) / 100) ((1 + β) / 100) (Ico 0 50) t := rfl

lemma case2EqV_eq_left {β t : ℝ} (ht : t ∈ Ico 0 50) : case2EqV β t = (1 - β) / 100 := by
  rw [case2EqV_apply]
  exact bangCtrl_eq_of_mem_Ico (by norm_num) ⟨ht.1, by linarith [ht.2]⟩ ht

lemma case2EqV_eq_right {β t : ℝ} (ht : t ∈ Ico 50 100) : case2EqV β t = (1 + β) / 100 := by
  rw [case2EqV_apply]
  exact bangCtrl_eq_of_notMem_Ico (by norm_num) ⟨by linarith [ht.1], ht.2⟩
    fun h ↦ by linarith [ht.1, h.2]

/-- Periodicity of `case2EqV β` with period `100`. -/
theorem case2EqV_periodic (β : ℝ) : Function.Periodic (case2EqV β) 100 := by
  rw [case2EqV_def, bangCtrl_def]
  exact PeriodicExtension.periodic_periodicExtend (by norm_num) _

/-- At `β = 1 / 2` and `t = 100`, `case2EqV (1 / 2) 100 = 1 / 200`. -/
theorem case2EqV_half_100 : case2EqV (1 / 2) 100 = 1 / 200 := by
  have hper := case2EqV_periodic (1 / 2) 0
  rw [zero_add] at hper
  rw [hper, case2EqV_eq_left ⟨le_rfl, by norm_num⟩]
  norm_num

private lemma integral_case2Eq_comp (α β : ℝ) (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..100, f (bangCtrl 100 (1 - α) (1 + α) (Ico 50 100) t) * case2EqV β t =
      50 * (f (1 + α) * ((1 - β) / 100)) + 50 * (f (1 - α) * ((1 + β) / 100)) := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Ico_eq_integral_Ioc,
    ← Ico_union_Ico_eq_Ico (by norm_num : (0 : ℝ) ≤ 50) (by norm_num : (50 : ℝ) ≤ 100)]
  have hdisj : Disjoint (Ico (0 : ℝ) 50) (Ico 50 100) :=
    Set.disjoint_left.2 fun t h1 h2 ↦ by linarith [h1.2, h2.1]
  have hval1 : ∀ t ∈ Ico (0 : ℝ) 50,
      f (bangCtrl 100 (1 - α) (1 + α) (Ico 50 100) t) * case2EqV β t =
        f (1 + α) * ((1 - β) / 100) := fun t ht ↦ by
    rw [bangCtrl_eq_of_notMem_Ico (by norm_num) ⟨ht.1, by linarith [ht.2]⟩
      fun h ↦ by linarith [ht.2, h.1], case2EqV_eq_left ht]
  have hval2 : ∀ t ∈ Ico (50 : ℝ) 100,
      f (bangCtrl 100 (1 - α) (1 + α) (Ico 50 100) t) * case2EqV β t =
        f (1 - α) * ((1 + β) / 100) := fun t ht ↦ by
    rw [bangCtrl_eq_of_mem_Ico (by norm_num) ⟨by linarith [ht.1], ht.2⟩ ht,
      case2EqV_eq_right ht]
  have hint1 : IntegrableOn
      (fun t ↦ f (bangCtrl 100 (1 - α) (1 + α) (Ico 50 100) t) * case2EqV β t)
      (Ico 0 50) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun
      (fun t ht ↦ (hval1 t ht).symm) measurableSet_Ico
  have hint2 : IntegrableOn
      (fun t ↦ f (bangCtrl 100 (1 - α) (1 + α) (Ico 50 100) t) * case2EqV β t)
      (Ico 50 100) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun
      (fun t ht ↦ (hval2 t ht).symm) measurableSet_Ico
  rw [setIntegral_union hdisj measurableSet_Ico hint1 hint2,
    setIntegral_congr_fun measurableSet_Ico hval1,
    setIntegral_congr_fun measurableSet_Ico hval2,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num),
    Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- For every `β : ℝ`, `case2EqV β` has full-period integral `1` (residence time `100`). -/
theorem case2EqV_integral_eq (β : ℝ) : ∫ t in (0 : ℝ)..100, case2EqV β t = 1 := by
  have h := integral_case2Eq_comp 0 β (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [h]
  ring

/-- Cost formula evaluated for the equal-switching two-input pair `(cEq, vEq)` as a function of
concentration amplitude `α` and flow-rate amplitude `β`:
`(α^2 + 10 α β - 11) / (10 α^2 - 1210)`. -/
noncomputable def costValues2 (α β : ℝ) : ℝ :=
  (α ^ 2 + 10 * α * β - 11) / (10 * α ^ 2 - 1210)
lemma costValues2_def (α β : ℝ) :
    costValues2 α β = (α ^ 2 + 10 * α * β - 11) / (10 * α ^ 2 - 1210) := rfl
@[simp, grind =]
lemma costValues2_apply (α β : ℝ) :
    costValues2 α β = (α ^ 2 + 10 * α * β - 11) / (10 * α ^ 2 - 1210) := rfl

/-- Percentage difference formula for the equal-switching two-input pair relative to steady state:
`1000 α (α + 11 β) / (121 - α^2)`. -/
noncomputable def percValues2 (α β : ℝ) : ℝ :=
  1000 * α * (α + 11 * β) / (121 - α ^ 2)
lemma percValues2_def (α β : ℝ) :
    percValues2 α β = 1000 * α * (α + 11 * β) / (121 - α ^ 2) := rfl
@[simp, grind =]
lemma percValues2_apply (α β : ℝ) :
    percValues2 α β = 1000 * α * (α + 11 * β) / (121 - α ^ 2) := rfl

/-- Inadmissibility of the equal-switching two-input pair `(cEq, case2EqV β)` for all
`α, β ∈ (0, 1)`: while `case2EqV β` preserves the residence time `∫₀¹⁰⁰ vEq = 1`, the mean
reactant molar feed rate `(1 / 100) ∫₀¹⁰⁰ cEq vEq = (1 - α β) / 100` is strictly below `1 / 100`,
so `(cEq, vEq) ∉ \mathcal{V}_{100}`; its PDE outlet cost is `costValues2 α β`. -/
theorem erratum_case2_eq_switching_not_admissible {α β : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
    let cEq := bangCtrl 100 (1 - α) (1 + α) (Ico 50 100)
    let vEq := case2EqV β
    (∫ t in (0 : ℝ)..100, vEq t = 1) ∧
    (1 / 100 : ℝ) * ∫ t in (0 : ℝ)..100, cEq t * vEq t = (1 - α * β) / 100 ∧
    (1 - α * β) / 100 < 1 * (1 / 100) ∧
    ¬ IsAdmissibleCtrl2 1 100 (1 - α) (1 + α) 1 ((1 - β) / 100) ((1 + β) / 100) (1 / 100)
      cEq vEq ∧
    cost2 1 (1 / 1000) 2 100 cEq vEq = costValues2 α β ∧
    100 * (1 - costValues2 α β / (1 / 110)) = percValues2 α β := by
  intro cEq vEq
  have hv_int := case2EqV_integral_eq β
  have hfeed : (1 / 100 : ℝ) * ∫ t in (0 : ℝ)..100, cEq t * vEq t = (1 - α * β) / 100 := by
    have hcomp := integral_case2Eq_comp α β id
    simp only [id_eq] at hcomp
    dsimp only [cEq, vEq]
    rw [hcomp]
    ring
  have hfeed_lt : (1 - α * β) / 100 < 1 * (1 / 100) := by
    nlinarith [mul_pos hα.1 hβ.1]
  have hnot_adm :
      ¬ IsAdmissibleCtrl2 1 100 (1 - α) (1 + α) 1 ((1 - β) / 100) ((1 + β) / 100) (1 / 100)
        cEq vEq := fun hadm ↦ by
    have hiso := hadm.isoperim_eq
    linarith [hiso, hfeed, hfeed_lt]
  have hv_adm : IsAdmissibleCtrl 100 ((1 - β) / 100) ((1 + β) / 100) (1 / 100) vEq := by
    rw [show vEq = bangCtrl 100 ((1 - β) / 100) ((1 + β) / 100) (Ico 0 50) from case2EqV_def β]
    refine isAdmissibleCtrl_bangCtrl (by norm_num) (by linarith [hβ.1])
      ⟨by linarith [hβ.1], by linarith [hβ.1]⟩ measurableSet_Ico.nullMeasurableSet
      (Ico_subset_Ico_right (by norm_num)) ?_
    rw [Real.volume_Ico, sub_zero]
    have hfrac : ((1 + β) / 100 - 1 / 100) / ((1 + β) / 100 - (1 - β) / 100) * 100 = 50 := by
      have hβne : β ≠ 0 := hβ.1.ne'
      field_simp [hβne]
      ring
    rw [hfrac]
  have hc_per : Function.Periodic cEq 100 := by
    dsimp only [cEq]
    rw [bangCtrl_def]
    exact PeriodicExtension.periodic_periodicExtend (by norm_num) _
  have hcost : cost2 1 (1 / 1000) 2 100 cEq vEq = costValues2 α β := by
    rw [lemma_cost_ne_one (vMin := (1 - β) / 100) (vMax := (1 + β) / 100) (by norm_num)
      (by linarith [hβ.2]) hv_adm.aestronglyMeasurable (Eventually.of_forall hv_adm.bounds)
      hv_adm.periodic hv_int hc_per]
    dsimp only [cEq, vEq]
    rw [integral_case2Eq_comp α β (psiFn 100 (1 / 1000) 2),
      psiFn_case_eq (by linarith [hα.1]), psiFn_case_eq (by linarith [hα.2]), costValues2_apply,
      show 10 + (1 + α) = 11 + α by ring, show 10 + (1 - α) = 11 - α by ring]
    have h11p : 11 + α ≠ 0 := by linarith [hα.1]
    have h11m : 11 - α ≠ 0 := by linarith [hα.2]
    have h3 : 10 * α ^ 2 - 1210 ≠ 0 := by nlinarith [hα.1, hα.2]
    have h121 : 121 - α ^ 2 ≠ 0 := by nlinarith [hα.1, hα.2]
    have h_lhs : 1 / 100 * (50 * (10 * (1 + α) / (11 + α) * ((1 - β) / 100)) +
        50 * (10 * (1 - α) / (11 - α) * ((1 + β) / 100))) =
        (11 - α ^ 2 - 10 * α * β) / (10 * (121 - α ^ 2)) := by
      field_simp [h11p, h11m, h121]
      ring
    rw [h_lhs, div_eq_div_iff (by nlinarith [hα.1, hα.2]) h3]
    ring
  have hperc : 100 * (1 - costValues2 α β / (1 / 110)) = percValues2 α β := by
    rw [costValues2_apply, percValues2_apply]
    have h1 : 10 * α ^ 2 - 1210 ≠ 0 := by nlinarith [hα.1, hα.2]
    have h2 : 121 - α ^ 2 ≠ 0 := by nlinarith [hα.1, hα.2]
    rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, one_sub_div h1, mul_div_assoc',
      div_eq_div_iff h1 h2]
    ring
  exact ⟨hv_int, hfeed, hfeed_lt, hnot_adm, hcost, hperc⟩

/-- Specialization of the equal-switching two-input example at `α = 1 / 2`, `β = 1 / 2`: average
feed rate is `3 / 400 ≠ 1 / 100`, PDE cost is `11 / 1610 ∈ (6.8322e-3, 6.8324e-3)`, and the
unadjusted reductions over single-input bang-bang and steady state are `1000 / 43 %` and
`4000 / 161 %`. -/
theorem case2_eq_switching_half_values :
    let cEq := bangCtrl 100 (1 / 2) (3 / 2) (Ico 50 100)
    let vEq := case2EqV (1 / 2)
    (1 / 100 : ℝ) * ∫ t in (0 : ℝ)..100, cEq t * vEq t = 3 / 400 ∧
    (3 / 400 : ℝ) ≠ 1 / 100 ∧
    ¬ IsAdmissibleCtrl2 1 100 (1 / 2) (3 / 2) 1 (1 / 200) (3 / 200) (1 / 100) cEq vEq ∧
    cost2 1 (1 / 1000) 2 100 cEq vEq = 11 / 1610 ∧
    (68322 / 10 ^ 7 : ℝ) < cost2 1 (1 / 1000) 2 100 cEq vEq ∧
    cost2 1 (1 / 1000) 2 100 cEq vEq < 68324 / 10 ^ 7 ∧
    100 * (1 - cost2 1 (1 / 1000) 2 100 cEq vEq /
      cost1 1 (1 / 100) (1 / 1000) 2 100 case1BangCtrl) = 1000 / 43 ∧
    (2325 / 10 ^ 2 : ℝ) < 1000 / 43 ∧ (1000 / 43 : ℝ) < 2326 / 10 ^ 2 ∧
    100 * (1 - cost2 1 (1 / 1000) 2 100 cEq vEq /
      cost1 1 (1 / 100) (1 / 1000) 2 100 (fun _ ↦ 1)) = 4000 / 161 ∧
    (2484 / 10 ^ 2 : ℝ) < 4000 / 161 ∧ (4000 / 161 : ℝ) < 2485 / 10 ^ 2 := by
  intro cEq vEq
  obtain ⟨_, hfeed, _, hnot_adm, hcost, _⟩ :=
    erratum_case2_eq_switching_not_admissible (α := 1 / 2) (β := 1 / 2)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have h1200 : ((1 : ℝ) - 1 / 2) / 100 = 1 / 200 := by norm_num
  have h3200 : ((1 : ℝ) + 1 / 2) / 100 = 3 / 200 := by norm_num
  have h3400 : (1 - (1 / 2 : ℝ) * (1 / 2)) / 100 = 3 / 400 := by norm_num
  rw [h12, h32, h3400] at hfeed
  rw [h1200, h3200, h12, h32] at hnot_adm
  rw [h12, h32] at hcost
  have hcost' : cost2 1 (1 / 1000) 2 100 cEq vEq = 11 / 1610 := by
    rw [hcost, costValues2_apply]
    norm_num
  refine ⟨hfeed, by norm_num, hnot_adm, hcost', ?_, ?_, ?_, by norm_num, by norm_num, ?_,
    by norm_num, by norm_num⟩
  · rw [hcost']; norm_num
  · rw [hcost']; norm_num
  · rw [hcost', cost1_case1BangCtrl_eq]; norm_num
  · rw [hcost', cost1_caseSteady_eq]; norm_num

/-- General residence-time collapse: whenever `L = vBar * τ` (`n ≠ 1`, `cBar ∈ [cMin, cMax]`,
`vBar ∈ [vMin, vMax]`, `0 < vMin < vMax`, `0 < τ`), every two-input bang-bang pair
`(cB, vB) ∈ \mathcal{B}_\tau` achieves the exact same cost as every single-input bang-bang control
`c₁ ∈ IsBangBangCtrl τ cMin cMax cBar` at constant flow rate `vBar`. -/
theorem cost2_inClassBTau_eq_cost1_of_L_eq
    {L k n τ cMin cMax cBar vMin vMax vBar : ℝ} {cB vB c₁ : ℝ → ℝ}
    (hτ : 0 < τ) (hc : cMin < cMax) (hv0 : 0 < vMin) (hv : vMin < vMax)
    (hL : L = vBar * τ) (hcBar : cBar ∈ Icc cMin cMax) (hvBar : vBar ∈ Icc vMin vMax)
    (hn : n ≠ 1) (hcB : InClassBTau L τ cMin cMax cBar vMin vMax vBar cB vB)
    (hc₁ : IsBangBangCtrl τ cMin cMax cBar c₁) :
    cost2 L k n τ cB vB = cost1 L vBar k n τ c₁ := by
  have hvBar_pos : 0 < vBar := hv0.trans_le hvBar.1
  have hL_mem : L ∈ Icc (vMin * τ) (vMax * τ) := by
    rw [hL]
    exact ⟨mul_le_mul_of_nonneg_right hvBar.1 hτ.le, mul_le_mul_of_nonneg_right hvBar.2 hτ.le⟩
  have hstar : cBar * vBar * τ / L ∈ Icc cMin cMax := by
    have hdiv : cBar * vBar * τ / (vBar * τ) = cBar := by field_simp [hvBar_pos.ne', hτ.ne']
    rw [hL, hdiv]
    exact hcBar
  rw [cost2_inClassBTau_eq hτ hc hv0 hv hL_mem hstar hn hcB]
  rcases (isBangBangCtrl_iff _ _ _ _ _).1 hc₁ with ⟨AMinus, hAm_n, hAm_s, hAm_v, rfl⟩
  rw [cost1_bangCtrl_eq hτ hc hcBar hn hAm_n hAm_s hAm_v,
    phiFn_eq_psiFn L vBar k n cMin, phiFn_eq_psiFn L vBar k n cMax,
    hL, mul_div_cancel_left₀ τ hvBar_pos.ne', nuPlus_apply, nuMinus_apply]
  have hcne : cMax - cMin ≠ 0 := (sub_pos.2 hc).ne'
  field_simp [hτ.ne', hcne]
  ring

/-- True optimal `\mathcal{B}_{100}` control pair `(c, v)` for the two-input case study with
amplitudes `α, β ∈ (0, 1)`: `c` switches from `1 - α` to `1 + α` at `50 / (1 + β) < 50`, while
`v` switches from `(1 - β) / 100` to `(1 + β) / 100` at `50` (putting `AMinus ∩ BMinus = ∅`). -/
noncomputable def case2SymmBangPair (α β : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (bangCtrl 100 (1 - α) (1 + α) (Ico 0 (50 / (1 + β))),
   bangCtrl 100 ((1 - β) / 100) ((1 + β) / 100) (Ico 50 100))
lemma case2SymmBangPair_def (α β : ℝ) :
    case2SymmBangPair α β =
      (bangCtrl 100 (1 - α) (1 + α) (Ico 0 (50 / (1 + β))),
       bangCtrl 100 ((1 - β) / 100) ((1 + β) / 100) (Ico 50 100)) := rfl
@[simp, grind =]
lemma case2SymmBangPair_apply (α β : ℝ) :
    case2SymmBangPair α β =
      (bangCtrl 100 (1 - α) (1 + α) (Ico 0 (50 / (1 + β))),
       bangCtrl 100 ((1 - β) / 100) ((1 + β) / 100) (Ico 50 100)) := rfl

/-- Exact Case-`(ii)` discriminant `\kappa = α β^2 / 50` for the symmetric two-input case study.
-/
theorem kappa2_case2_eq (α β : ℝ) :
    kappa2 1 100 (1 - α) (1 + α) 1 ((1 - β) / 100) ((1 + β) / 100) (1 / 100) =
      α * β ^ 2 / 50 := by
  rw [kappa2_apply]
  ring

private lemma Ico_inter_Ico_empty_of_le {a b c d : ℝ} (hbc : b ≤ c) :
    Ico a b ∩ Ico c d = ∅ := by
  ext t
  simp only [mem_inter_iff, mem_Ico, mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  linarith

/-- Membership of `case2SymmBangPair α β` in the optimal bang-bang class `\mathcal{B}_{100}` for
all amplitudes `α, β ∈ (0, 1)`. -/
theorem case2SymmBangPair_mem_inClassBTau {α β : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
    InClassBTau 1 100 (1 - α) (1 + α) 1 ((1 - β) / 100) ((1 + β) / 100) (1 / 100)
      (case2SymmBangPair α β).1 (case2SymmBangPair α β).2 := by
  have hβ1 : (0 : ℝ) < 1 + β := by linarith [hβ.1]
  have ht_pos : 0 < 50 / (1 + β) := by positivity
  have ht_lt50 : 50 / (1 + β) < 50 := (div_lt_iff₀ hβ1).2 (by linarith [hβ.1])
  have ht_le100 : 50 / (1 + β) ≤ 100 := by linarith
  have hkap : 0 < kappa2 1 100 (1 - α) (1 + α) 1 ((1 - β) / 100) ((1 + β) / 100) (1 / 100) := by
    rw [kappa2_case2_eq]
    exact div_pos (mul_pos hα.1 (sq_pos_of_pos hβ.1)) (by norm_num)
  have hmuCm : muCMinus 1 100 (1 - α) (1 + α) 1 ((1 - β) / 100) ((1 + β) / 100) (1 / 100) =
      50 / (1 + β) := by
    rw [muCMinus_apply]
    simp only [hkap.not_ge, ↓reduceIte, muCMinusCase2_apply]
    field_simp [hα.1.ne', hβ1.ne']
    ring
  have hmuCp : muCPlus 1 100 (1 - α) (1 + α) 1 ((1 - β) / 100) ((1 + β) / 100) (1 / 100) =
      100 - 50 / (1 + β) := by
    rw [muCPlus_apply]
    simp only [hkap.not_ge, ↓reduceIte, muCMinusCase2_apply]
    field_simp [hα.1.ne', hβ1.ne']
    ring
  have hmuVp : muVPlus 1 100 ((1 - β) / 100) ((1 + β) / 100) = 50 := by
    rw [muVPlus_apply]; field_simp [hβ.1.ne']; ring
  have hmuVm : muVMinus 1 100 ((1 - β) / 100) ((1 + β) / 100) = 50 := by
    rw [muVMinus_apply]; field_simp [hβ.1.ne']; ring
  rw [inClassBTau_iff]
  refine ⟨Ico (50 / (1 + β)) 100, Ico 0 (50 / (1 + β)), Ico 0 50, Ico 50 100,
    measurableSet_Ico.nullMeasurableSet, measurableSet_Ico.nullMeasurableSet,
    measurableSet_Ico.nullMeasurableSet, measurableSet_Ico.nullMeasurableSet,
    Ico_subset_Ico_left ht_pos.le, Ico_subset_Ico_right ht_le100,
    Ico_subset_Ico_right (by norm_num), Ico_subset_Ico_left (by norm_num),
    by rw [inter_comm, Ico_inter_Ico_empty_of_le le_rfl, measure_empty],
    by rw [union_comm, Ico_union_Ico_eq_Ico ht_pos.le ht_le100, Real.volume_Ico, sub_zero],
    by rw [hmuCp, Real.volume_Ico], by rw [hmuCm, Real.volume_Ico, sub_zero],
    by rw [Ico_inter_Ico_empty_of_le le_rfl, measure_empty],
    by rw [Ico_union_Ico_eq_Ico (by norm_num) (by norm_num), Real.volume_Ico, sub_zero],
    by rw [hmuVp, Real.volume_Ico, sub_zero], (by rw [hmuVm, Real.volume_Ico]; norm_num),
    rfl, rfl, ?_⟩
  simp only [hkap.not_ge, ↓reduceIte]
  exact Ico_inter_Ico_empty_of_le ht_lt50.le

/-- Admissibility of `case2SymmBangPair α β` in `\mathcal{V}_{100}` for all `α, β ∈ (0, 1)`. -/
theorem case2SymmBangPair_mem_isAdmissibleCtrl2 {α β : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
    IsAdmissibleCtrl2 1 100 (1 - α) (1 + α) 1 ((1 - β) / 100) ((1 + β) / 100) (1 / 100)
      (case2SymmBangPair α β).1 (case2SymmBangPair α β).2 :=
  isAdmissibleCtrl2_inClassBTau (by norm_num) (by linarith [hα.1]) (by linarith [hβ.2])
    (by linarith [hβ.1]) ⟨by linarith [hβ.1], by linarith [hβ.1]⟩
    ⟨by norm_num; linarith [hα.1], by norm_num; linarith [hα.1]⟩
    (case2SymmBangPair_mem_inClassBTau hα hβ)

/-- Exact cost of the true optimal two-input pair `case2SymmBangPair α β`: collapses to
`costValues1 α`, independent of the flow-rate amplitude `β`. -/
theorem cost2_case2SymmBangPair_eq {α β : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
    cost2 1 (1 / 1000) 2 100 (case2SymmBangPair α β).1 (case2SymmBangPair α β).2 =
      costValues1 α := by
  have hsingle := cost1_bangCtrl_alpha_eq hα
  rw [cost2_inClassBTau_eq_cost1_of_L_eq (by norm_num) (by linarith [hα.1]) (by linarith [hβ.2])
    (by linarith [hβ.1]) (by norm_num) ⟨by linarith [hα.1], by linarith [hα.1]⟩
    ⟨by linarith [hβ.1], by linarith [hβ.1]⟩ (by norm_num)
    (case2SymmBangPair_mem_inClassBTau hα hβ) hsingle.1]
  exact hsingle.2.2.1

/-- Global optimality and zero-gain property of `case2SymmBangPair α β`: it minimizes `cost2`
over all admissible pairs in `\mathcal{V}_{100}`, achieves the exact same cost as single-input
bang-bang control, and yields steady-state percentage improvement `percValues1 α < 25 / 3`. -/
theorem case2_symm_optimal_and_zero_gain {α β : ℝ} (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1) :
    (∀ c₀ v,
      IsAdmissibleCtrl2 1 100 (1 - α) (1 + α) 1 ((1 - β) / 100) ((1 + β) / 100) (1 / 100) c₀ v →
      cost2 1 (1 / 1000) 2 100 (case2SymmBangPair α β).1 (case2SymmBangPair α β).2 ≤
        cost2 1 (1 / 1000) 2 100 c₀ v) ∧
    cost2 1 (1 / 1000) 2 100 (case2SymmBangPair α β).1 (case2SymmBangPair α β).2 =
      cost1 1 (1 / 100) (1 / 1000) 2 100 (bangCtrl 100 (1 - α) (1 + α) (Ico 50 100)) ∧
    100 * (1 - cost2 1 (1 / 1000) 2 100 (case2SymmBangPair α β).1 (case2SymmBangPair α β).2 /
      cost2 1 (1 / 1000) 2 100 (fun _ ↦ 1) (fun _ ↦ 1 / 100)) = percValues1 α ∧
    percValues1 α < 25 / 3 := by
  have hsingle := cost1_bangCtrl_alpha_eq hα
  have hcost2 := cost2_case2SymmBangPair_eq hα hβ
  have hsteady2 : cost2 1 (1 / 1000) 2 100 (fun _ ↦ 1) (fun _ ↦ (1 / 100 : ℝ)) = 1 / 110 := by
    rw [lemma_cost_ne_one (vMin := 1 / 100) (vMax := 1 / 100) (by norm_num) (by norm_num)
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun _ ↦ rfl) (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; norm_num)
      (fun _ ↦ rfl), psiFn_case_eq zero_lt_one, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    norm_num
  have hopt : ∀ c₀ v,
      IsAdmissibleCtrl2 1 100 (1 - α) (1 + α) 1 ((1 - β) / 100) ((1 + β) / 100) (1 / 100) c₀ v →
      cost2 1 (1 / 1000) 2 100 (case2SymmBangPair α β).1 (case2SymmBangPair α β).2 ≤
        cost2 1 (1 / 1000) 2 100 c₀ v := fun c₀ v hcv ↦
    (th2_part2 (by norm_num) (by norm_num) (by linarith [hα.2]) (by linarith [hα.1])
      (by linarith [hβ.2]) (by linarith [hβ.1]) one_lt_two hcv
      (case2SymmBangPair_mem_inClassBTau hα hβ)).2
  have hperc_eq : 100 * (1 - cost2 1 (1 / 1000) 2 100
      (case2SymmBangPair α β).1 (case2SymmBangPair α β).2 /
      cost2 1 (1 / 1000) 2 100 (fun _ ↦ 1) (fun _ ↦ 1 / 100)) = percValues1 α := by
    rw [hcost2, hsteady2, ← hsingle.2.2.1, ← cost1_caseSteady_eq]
    exact hsingle.2.2.2
  have hp1 : percValues1 1 = 25 / 3 := by
    rw [percValues1_apply]
    norm_num
  have hperc_lt : percValues1 α < 25 / 3 := by
    rw [← hp1]
    exact case1_perc_max_erratum.1 ⟨hα.1.le, hα.2.le⟩ ⟨zero_le_one, le_rfl⟩ hα.2
  exact ⟨hopt, hcost2.trans hsingle.2.2.1.symm, hperc_eq, hperc_lt⟩

/-- Degeneracy at the amplitude boundary `α = 1` or `β = 1`: for `α, β ∈ [0, 1]`, the lower
concentration bound `1 - α` and lower flow-rate bound `(1 - β) / 100` remain nonnegative, and
attaining `α = 1` or `β = 1` is equivalent to zero inlet concentration or zero flow rate. -/
theorem case2_boundary_degenerate {α β : ℝ} (hα : α ∈ Icc 0 1) (hβ : β ∈ Icc 0 1) :
    (1 - α ∈ Icc 0 1 ∧ (1 - β) / 100 ∈ Icc 0 (1 / 100)) ∧
    ((α = 1 ∨ β = 1) ↔ (1 - α = 0 ∨ (1 - β) / 100 = 0)) ∧
    ((α = 1 ∨ β = 1) ↔
      (bangCtrl 100 (1 - α) (1 + α) (Ico 50 100) 50 = 0 ∨ case2EqV β 0 = 0)) := by
  have hc50 : bangCtrl 100 (1 - α) (1 + α) (Ico 50 100) 50 = 1 - α :=
    bangCtrl_eq_of_mem_Ico (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩
  have hv0 : case2EqV β 0 = (1 - β) / 100 :=
    case2EqV_eq_left ⟨le_rfl, by norm_num⟩
  refine ⟨⟨⟨by linarith [hα.2], by linarith [hα.1]⟩,
    ⟨by linarith [hβ.2], by linarith [hβ.1]⟩⟩, ?_, ?_⟩
  · constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  · rw [hc50, hv0]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

end TwoInputCaseStudy

end Papers.arxiv_2308_04804.PlugFlowReactor
