module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Song Bo, Bernard T. Agyeman, Xunyuan Yin,
and Jinfeng Liu, "Control invariant set enhanced safe reinforcement learning: improved sampling
efficiency, guaranteed stability and robustness", arXiv:2305.15602 (v1),
https://arxiv.org/abs/2305.15602. Original paper copyright (c) 2023 Song Bo, Bernard T. Agyeman,
Xunyuan Yin, and Jinfeng Liu, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_15602.CSTRModel
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# CSTR Safe-Box Verification, Strict Interior Margins, and Steady-State Comparisons

Formalization of the analytic CSTR verification results for Sections 5 and 6 (`Main_v4.tex`) of
Song Bo, Bernard T. Agyeman, Xunyuan Yin, and Jinfeng Liu, *"Control invariant set enhanced safe
reinforcement learning: improved sampling efficiency, guaranteed stability and robustness"*
(`arXiv:2305.15602v1`) under standard Lean axioms:

1. **Analytic Arrhenius bounds and steady-state feasibility**: explicit enclosure
   `0.90 ≤ cstrRateCoeff T ≤ 1.12` on `[349, 351]`, input admissibility of the nominal
   `T = 350` steady state, and nonemptiness of `cstrSteadyStateOptFeasible` on `cstrSafeBox`.
2. **Constructive backup policy and strict interior RCIS/CIS**: `cstrSafePolicy`, strict
   one-step interior margins on `cstrSafeBox` (both coordinatewise and polytopic),
   `cstrEulerStep_cstrSafePolicy_mem_interior_cstrSafeBox`, verified RCIS
   (`cstrSafeBox_isRobustControlInvariantSet`), nominal CIS (`cstrSafeBox_isControlInvariantSet`),
   and infinite-horizon rollout invariance.
3. **Economic metric parenthesis witness and steady-state optimality gap**: separation of
   `100 * (1 - c_A * V)` vs. `cstrEconomicStage`, and comparison of steady-state economic values
   at `T = 350`, `T = 351`, and `T = 354.98 ∈ cstrStateBox` (`\label{eqn:ss_opt}`).

## Main declarations

- `Papers.«arxiv-2305.15602».cstrRateCoeff_bounds_of_mem_Icc`,
  `Papers.«arxiv-2305.15602».cstrSteadyInput_350_mem_Ioo`,
  `Papers.«arxiv-2305.15602».cstrSteadyStateOptFeasible_safeBox_nonempty`.
- `Papers.«arxiv-2305.15602».cstrSafePolicy`,
  `Papers.«arxiv-2305.15602».cstrEulerStep_cstrSafePolicy_strict_margins`,
  `Papers.«arxiv-2305.15602».cstrEulerStep_cstrSafePolicy_mem_interior_cstrSafeBox`,
  `Papers.«arxiv-2305.15602».cstrEulerStep_cstrSafePolicy_strict_polytope_neg`.
- `Papers.«arxiv-2305.15602».cstrSafeBox_isRobustPositiveInvariantSet`,
  `Papers.«arxiv-2305.15602».cstrSafeBox_isRobustControlInvariantSet`,
  `Papers.«arxiv-2305.15602».cstrSafeBox_isControlInvariantSet`,
  `Papers.«arxiv-2305.15602».cstrSafePolicy_stateRollout_mem_cstrSafeBox`.
- `Papers.«arxiv-2305.15602».cstr_economic_metric_parenthesis_witness`,
  `Papers.«arxiv-2305.15602».cstrSteadyStateOptValue_safeBox_ge_350`,
  `Papers.«arxiv-2305.15602».exists_cstrSteadyState_354_98_gt_safeBox`,
  `Papers.«arxiv-2305.15602».cstrSteadyStateOptValue_safeBox_lt_stateBox`.
-/

public section

namespace Papers.arxiv_2305_15602

open scoped Matrix

/-! ### 1. Analytic Exponential Bounds on `[349, 351]` and Steady-State Feasibility -/

section ExponentialBounds

private lemma exp_neg_twentyfive_bounds :
    (0.3678 : ℝ) ^ 25 < Real.exp (-25) ∧ Real.exp (-25) < (0.368 : ℝ) ^ 25 := by
  have hlo : (0.3678 : ℝ) < Real.exp (-1) := lt_trans (by norm_num) Real.exp_neg_one_gt_d9
  have hhi : Real.exp (-1) < 0.368 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  have hexp : Real.exp (-25) = (Real.exp (-1)) ^ 25 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp]
  refine ⟨pow_lt_pow_left₀ hlo (by norm_num) (by norm_num),
    pow_lt_pow_left₀ hhi (Real.exp_pos (-1)).le (by norm_num)⟩

/-- Analytic lower and upper bounds `0.90 ≤ cstrRateCoeff T ≤ 1.12` on the safe temperature
interval `T ∈ [349, 351]`. -/
theorem cstrRateCoeff_bounds_of_mem_Icc {T : ℝ} (hT : T ∈ Set.Icc 349 351) :
    0.90 ≤ cstrRateCoeff T ∧ cstrRateCoeff T ≤ 1.12 := by
  have hT_pos : 0 < T := by linarith [hT.1]
  have hpow := exp_neg_twentyfive_bounds
  have hexp_lo : -8750 / (349 : ℝ) ≤ -8750 / T := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT.1
  have hexp_hi : -8750 / T ≤ -8750 / (351 : ℝ) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by norm_num) hT_pos hT.2
  have hsplit_lo : (-8750 : ℝ) / 349 = -25 + (-25 / 349) := by norm_num
  have hsplit_hi : (-8750 : ℝ) / 351 = -25 - (-25 / 351) := by norm_num
  have hadd_lo : (324 / 349 : ℝ) ≤ Real.exp (-25 / 349) := by
    linarith [Real.add_one_le_exp (-25 / 349 : ℝ)]
  have hadd_hi : (326 / 351 : ℝ) ≤ Real.exp (-25 / 351) := by
    linarith [Real.add_one_le_exp (-25 / 351 : ℝ)]
  have h349 : Real.exp (-25) * (324 / 349) ≤ Real.exp (-8750 / T) := by
    calc
      Real.exp (-25) * (324 / 349)
          ≤ Real.exp (-25) * Real.exp (-25 / 349) :=
            mul_le_mul_of_nonneg_left hadd_lo (Real.exp_pos _).le
      _ = Real.exp (-25 + (-25 / 349)) := (Real.exp_add _ _).symm
      _ = Real.exp (-8750 / 349) := by rw [hsplit_lo]
      _ ≤ Real.exp (-8750 / T) := Real.exp_le_exp.mpr hexp_lo
  have h351 : Real.exp (-8750 / T) ≤ Real.exp (-25) * (351 / 326) := by
    have hdiv : Real.exp (-25 - (-25 / 351)) = Real.exp (-25) / Real.exp (-25 / 351) :=
      Real.exp_sub _ _
    have hinv : (Real.exp (-25 / 351))⁻¹ ≤ 351 / 326 := by
      have hrec : (326 / 351 : ℝ)⁻¹ = 351 / 326 := by norm_num
      rw [← hrec]
      exact inv_anti₀ (by norm_num) hadd_hi
    calc
      Real.exp (-8750 / T)
          ≤ Real.exp (-8750 / 351) := Real.exp_le_exp.mpr hexp_hi
      _ = Real.exp (-25) / Real.exp (-25 / 351) := by rw [hsplit_hi, hdiv]
      _ = Real.exp (-25) * (Real.exp (-25 / 351))⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.exp (-25) * (351 / 326) := mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
  rw [cstrRateCoeff_def, cstrK0_def, cstrEOverR_def]
  constructor
  · have hk0 : (0.90 : ℝ) ≤ (7.2e10 : ℝ) * ((0.3678 : ℝ) ^ 25 * (324 / 349)) := by norm_num
    have hmul : (7.2e10 : ℝ) * ((0.3678 : ℝ) ^ 25 * (324 / 349)) ≤
        (7.2e10 : ℝ) * Real.exp (-8750 / T) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact le_trans (mul_le_mul_of_nonneg_right hpow.1.le (by norm_num)) h349
    exact le_trans hk0 hmul
  · have hk1 : (7.2e10 : ℝ) * ((0.368 : ℝ) ^ 25 * (351 / 326)) ≤ 1.12 := by norm_num
    have hmul : (7.2e10 : ℝ) * Real.exp (-8750 / T) ≤
        (7.2e10 : ℝ) * ((0.368 : ℝ) ^ 25 * (351 / 326)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact le_trans h351 (mul_le_mul_of_nonneg_right hpow.2.le (by norm_num))
    exact le_trans hmul hk1

/-- At the nominal temperature `T = 350`, the steady-state coolant input `cstrSteadyInput 350`
lies strictly inside `(285, 315)`. -/
theorem cstrSteadyInput_350_mem_Ioo : cstrSteadyInput 350 ∈ Set.Ioo 285 315 := by
  have hk := cstrRateCoeff_bounds_of_mem_Icc (T := 350) ⟨by norm_num, by norm_num⟩
  norm_num at hk
  have hden : (19 / 10 : ℝ) ≤ 1 + cstrRateCoeff 350 ∧ 1 + cstrRateCoeff 350 ≤ 53 / 25 :=
    ⟨by linarith, by linarith⟩
  have hfrac_lo : (9 / 10 : ℝ) / (53 / 25) ≤ cstrRateCoeff 350 / (1 + cstrRateCoeff 350) :=
    div_le_div₀ (by linarith [hk.1]) hk.1 (by linarith [hk.1]) hden.2
  have hfrac_hi : cstrRateCoeff 350 / (1 + cstrRateCoeff 350) ≤ (28 / 25) / (19 / 10) :=
    div_le_div₀ (by linarith [hk.1]) hk.2 (by linarith [hk.1]) hden.1
  rw [Set.mem_Ioo, cstrSteadyInput_def]
  constructor <;> linarith

/-- Any steady state at `x 1 = 350` has coolant input `Tc` strictly inside `(285, 315)` and
`(fun _ : Fin 1 ↦ Tc) ∈ cstrInputBox`. -/
theorem isCSTRSteadyState_350_input_mem_cstrInputBox {x : Fin 2 → ℝ} {Tc : ℝ}
    (hx1 : x 1 = 350) (hss : IsCSTRSteadyState x Tc) :
    Tc ∈ Set.Ioo 285 315 ∧ (fun _ : Fin 1 ↦ Tc) ∈ cstrInputBox := by
  have hTc : Tc = cstrSteadyInput 350 := by
    have heq := ((isCSTRSteadyState_iff x Tc).mp hss).2
    rw [hx1, ← cstrSteadyInput_def] at heq
    exact heq
  have hIoo : Tc ∈ Set.Ioo 285 315 := hTc ▸ cstrSteadyInput_350_mem_Ioo
  rw [mem_cstrInputBox_iff]
  exact ⟨hIoo, ⟨hIoo.1.le, hIoo.2.le⟩⟩

/-- For any `dt ≠ 0`, the steady-state optimization feasible set on `cstrSafeBox` is nonempty
(inhabited at `T = 350` with input inside `cstrInputBox`). -/
theorem cstrSteadyStateOptFeasible_safeBox_nonempty {dt : ℝ} (hdt : dt ≠ 0) :
    ∃ x u, (x, u) ∈ cstrSteadyStateOptFeasible cstrBoxMatrix cstrSafeBoxRHS dt ∧
      u ∈ cstrInputBox := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / (1 + cstrRateCoeff 350) else 350
  let u : Fin 1 → ℝ := fun _ ↦ cstrSteadyInput 350
  have hx1 : x 1 = 350 := rfl
  have hss : IsCSTRSteadyState x (u 0) := by
    rw [isCSTRSteadyState_iff, hx1]
    exact ⟨rfl, cstrSteadyInput_def 350⟩
  have hk := cstrRateCoeff_bounds_of_mem_Icc (T := 350) ⟨by norm_num, by norm_num⟩
  norm_num at hk
  have hx0_lo : (0.42 : ℝ) ≤ 1 / (1 + cstrRateCoeff 350) := by
    rw [le_div_iff₀ (by linarith [hk.1])]
    linarith [hk.2]
  have hx0_hi : 1 / (1 + cstrRateCoeff 350) ≤ 0.58 := by
    rw [div_le_iff₀ (by linarith [hk.1])]
    linarith [hk.1]
  have hxsafe : x ∈ cstrSafeBox := by
    rw [mem_cstrSafeBox_iff, hx1]
    exact ⟨hx0_lo, hx0_hi, by norm_num, by norm_num⟩
  have huin : u ∈ cstrInputBox :=
    (isCSTRSteadyState_350_input_mem_cstrInputBox hx1 hss).2
  refine ⟨x, u, ?_, huin⟩
  rw [mem_cstrSteadyStateOptFeasible_iff cstrBoxMatrix cstrSafeBoxRHS hdt,
    ← cstrSafeBox_eq_matrixPolyhedron]
  exact ⟨hss, hxsafe⟩

end ExponentialBounds

/-! ### 2. Constructive Safe Policy, Strict Interior Margins, and Verified RCIS/CIS -/

section EulerRCIS

/-- Constructive temperature-canceling feedback policy `u₀(x) = 350 - 100 k(x₁) x₀` certifying
robust control invariance of `Papers.«arxiv-2305.15602».cstrSafeBox`. -/
noncomputable def cstrSafePolicy (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ 350 - 100 * cstrRateCoeff (x 1) * x 0

/-- Definitional equality for `Papers.«arxiv-2305.15602».cstrSafePolicy`. -/
theorem cstrSafePolicy_def (x : Fin 2 → ℝ) :
    cstrSafePolicy x = fun _ ↦ 350 - 100 * cstrRateCoeff (x 1) * x 0 := by rfl

/-- Evaluation lemma for `Papers.«arxiv-2305.15602».cstrSafePolicy`. -/
@[simp, grind =]
theorem cstrSafePolicy_apply (x : Fin 2 → ℝ) (i : Fin 1) :
    cstrSafePolicy x i = 350 - 100 * cstrRateCoeff (x 1) * x 0 := by rfl

/-- On `Papers.«arxiv-2305.15602».cstrSafeBox`, `cstrSafePolicy x` lies inside the physical
input box `Papers.«arxiv-2305.15602».cstrInputBox`. -/
theorem cstrSafePolicy_mem_cstrInputBox {x : Fin 2 → ℝ} (hx : x ∈ cstrSafeBox) :
    cstrSafePolicy x ∈ cstrInputBox := by
  rw [mem_cstrSafeBox_iff] at hx
  have hk := cstrRateCoeff_bounds_of_mem_Icc ⟨hx.2.2.1, hx.2.2.2⟩
  have hkx_lo : 0.90 * 0.42 ≤ cstrRateCoeff (x 1) * x 0 :=
    mul_le_mul hk.1 hx.1 (by norm_num) (by linarith)
  have hkx_hi : cstrRateCoeff (x 1) * x 0 ≤ 1.12 * 0.58 :=
    mul_le_mul hk.2 hx.2.1 (by linarith [hx.1]) (by norm_num)
  rw [mem_cstrInputBox_iff, cstrSafePolicy_apply]
  constructor <;> linarith

/-- Explicit strict interior one-step coordinate bounds for `cstrEulerStep 0.1` under
`cstrSafePolicy`: for every `x ∈ cstrSafeBox` and `w ∈ cstrDisturbanceBox`, the next state
satisfies `0.4209 ≤ y 0 ≤ 0.5799` and `349.109 ≤ y 1 ≤ 350.891`. -/
theorem cstrEulerStep_cstrSafePolicy_strict_margins {x w : Fin 2 → ℝ}
    (hx : x ∈ cstrSafeBox) (hw : w ∈ cstrDisturbanceBox) :
    (0.4209 ≤ cstrEulerStep 0.1 x (cstrSafePolicy x) w 0 ∧
      cstrEulerStep 0.1 x (cstrSafePolicy x) w 0 ≤ 0.5799) ∧
    (349.109 ≤ cstrEulerStep 0.1 x (cstrSafePolicy x) w 1 ∧
      cstrEulerStep 0.1 x (cstrSafePolicy x) w 1 ≤ 350.891) := by
  rw [mem_cstrSafeBox_iff] at hx
  rw [mem_cstrDisturbanceBox_iff] at hw
  have hw0 : -0.1 ≤ w 0 ∧ w 0 ≤ 0.1 := abs_le.mp hw.1
  have hw1 : -2.0 ≤ w 1 ∧ w 1 ≤ 2.0 := abs_le.mp hw.2
  have hk := cstrRateCoeff_bounds_of_mem_Icc ⟨hx.2.2.1, hx.2.2.2⟩
  have hstep0 : cstrEulerStep 0.1 x (cstrSafePolicy x) w 0 =
      (0.9 - 0.1 * cstrRateCoeff (x 1)) * x 0 + 0.1 + 0.1 * w 0 := by
    rw [cstrEulerStep_apply, cstrRHS_zero_eq]
    ring
  have hstep1 : cstrEulerStep 0.1 x (cstrSafePolicy x) w 1 =
      350 + (1651 / 2390) * (x 1 - 350) + 0.1 * w 1 := by
    rw [cstrEulerStep_apply, cstrRHS_one_eq, cstrSafePolicy_apply]
    ring
  have hcoeff_lo : (0.788 : ℝ) ≤ 0.9 - 0.1 * cstrRateCoeff (x 1) := by linarith [hk.2]
  have hcoeff_hi : 0.9 - 0.1 * cstrRateCoeff (x 1) ≤ 0.81 := by linarith [hk.1]
  have hmul_lo : 0.788 * 0.42 ≤ (0.9 - 0.1 * cstrRateCoeff (x 1)) * x 0 :=
    mul_le_mul hcoeff_lo hx.1 (by norm_num) (by linarith)
  have hmul_hi : (0.9 - 0.1 * cstrRateCoeff (x 1)) * x 0 ≤ 0.81 * 0.58 :=
    mul_le_mul hcoeff_hi hx.2.1 (by linarith [hx.1]) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hstep0]; linarith [hw0.1]
  · rw [hstep0]; linarith [hw0.2]
  · rw [hstep1]; linarith [hx.2.2.1, hw1.1]
  · rw [hstep1]; linarith [hx.2.2.2, hw1.2]

/-- Every closed-loop Euler step under `cstrSafePolicy` from `x ∈ cstrSafeBox` with
`w ∈ cstrDisturbanceBox` lands strictly in the topological `interior cstrSafeBox`. -/
theorem cstrEulerStep_cstrSafePolicy_mem_interior_cstrSafeBox {x w : Fin 2 → ℝ}
    (hx : x ∈ cstrSafeBox) (hw : w ∈ cstrDisturbanceBox) :
    cstrEulerStep 0.1 x (cstrSafePolicy x) w ∈ interior cstrSafeBox := by
  let U : Set (Fin 2 → ℝ) := {y | 0.42 < y 0 ∧ y 0 < 0.58 ∧ 349 < y 1 ∧ y 1 < 351}
  have hU_open : IsOpen U := by
    have hU_eq : U = (fun y : Fin 2 → ℝ ↦ y 0) ⁻¹' Set.Ioo 0.42 0.58 ∩
        (fun y : Fin 2 → ℝ ↦ y 1) ⁻¹' Set.Ioo 349 351 := by
      ext y
      simp [U, and_assoc]
    rw [hU_eq]
    exact (isOpen_Ioo.preimage (continuous_apply 0)).inter
      (isOpen_Ioo.preimage (continuous_apply 1))
  have hU_sub : U ⊆ cstrSafeBox := fun y hy ↦ by
    rw [mem_cstrSafeBox_iff]
    exact ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩
  have hm := cstrEulerStep_cstrSafePolicy_strict_margins hx hw
  refine mem_interior.mpr ⟨U, hU_sub, hU_open, ?_⟩
  exact ⟨by linarith [hm.1.1], by linarith [hm.1.2], by linarith [hm.2.1], by linarith [hm.2.2]⟩

/-- Strict negative polytopic violation margin: under `cstrSafePolicy`, every half-space residual
of `cstrSafeBox` at the next state is at most `-(1 / 10000)`. -/
theorem cstrEulerStep_cstrSafePolicy_strict_polytope_neg {x w : Fin 2 → ℝ}
    (hx : x ∈ cstrSafeBox) (hw : w ∈ cstrDisturbanceBox) (i : Fin 4) :
    (cstrBoxMatrix *ᵥ cstrEulerStep 0.1 x (cstrSafePolicy x) w) i - cstrSafeBoxRHS i ≤
      -(1 / 10000) := by
  let y : Fin 2 → ℝ := cstrEulerStep 0.1 x (cstrSafePolicy x) w
  have hm := cstrEulerStep_cstrSafePolicy_strict_margins hx hw
  have hrow : ∀ j : Fin 4, (cstrBoxMatrix *ᵥ y) j - cstrSafeBoxRHS j =
      if j = 0 then -y 0 - (-0.42)
      else if j = 1 then y 0 - 0.58
      else if j = 2 then -y 1 - (-349)
      else y 1 - 351 := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cstrBoxMatrix_def,
      cstrSafeBoxRHS_def, Matrix.of_apply]
    fin_cases j <;> norm_num
  rw [hrow i]
  have hy0_lo : 0.4209 ≤ y 0 := hm.1.1
  have hy0_hi : y 0 ≤ 0.5799 := hm.1.2
  have hy1_lo : 349.109 ≤ y 1 := hm.2.1
  have hy1_hi : y 1 ≤ 350.891 := hm.2.2
  fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceEq, ↓reduceIte] <;> linarith

/-- Under `Papers.«arxiv-2305.15602».cstrSafePolicy`, `Papers.«arxiv-2305.15602».cstrSafeBox` is a
robust positive invariant set for `cstrEulerStep 0.1` inside `cstrStateBox` under
`cstrDisturbanceBox`. -/
theorem cstrSafeBox_isRobustPositiveInvariantSet :
    Dynamics.IsRobustPositiveInvariantSet
      (fun x w ↦ cstrEulerStep 0.1 x (cstrSafePolicy x) w)
      cstrStateBox cstrDisturbanceBox cstrSafeBox := by
  rw [Dynamics.isRobustPositiveInvariantSet_iff]
  refine ⟨cstrSafeBox_subset_cstrStateBox, fun x hx w hw ↦ ?_⟩
  have hm := cstrEulerStep_cstrSafePolicy_strict_margins hx hw
  rw [mem_cstrSafeBox_iff]
  exact ⟨by linarith [hm.1.1], by linarith [hm.1.2], by linarith [hm.2.1], by linarith [hm.2.2]⟩

/-- **Verified polytopic RCIS**: `Papers.«arxiv-2305.15602».cstrSafeBox` is a robust control
invariant set for `cstrEulerStep 0.1` inside `cstrStateBox` under `cstrInputBox` and
`cstrDisturbanceBox`. -/
theorem cstrSafeBox_isRobustControlInvariantSet :
    Dynamics.IsRobustControlInvariantSet
      (cstrEulerStep 0.1) cstrStateBox cstrInputBox cstrDisturbanceBox cstrSafeBox :=
  cstrSafeBox_isRobustPositiveInvariantSet.isRobustControlInvariantSet_of_policy
    fun _ hx ↦ cstrSafePolicy_mem_cstrInputBox hx

/-- **Verified nominal CIS**: `Papers.«arxiv-2305.15602».cstrSafeBox` is a control invariant set
for the nominal Euler CSTR dynamics `fun x u ↦ cstrEulerStep 0.1 x u 0` inside `cstrStateBox`
under `cstrInputBox`. -/
theorem cstrSafeBox_isControlInvariantSet :
    Dynamics.IsControlInvariantSet
      (fun x u ↦ cstrEulerStep 0.1 x u 0) cstrStateBox cstrInputBox cstrSafeBox :=
  (Dynamics.isRobustControlInvariantSet_singleton_zero_iff
    (cstrEulerStep 0.1) cstrStateBox cstrInputBox cstrSafeBox).mp
    (cstrSafeBox_isRobustControlInvariantSet.mono_disturbance
      (Set.singleton_subset_iff.mpr zero_mem_cstrDisturbanceBox))

/-- Infinite-horizon closed-loop safety along `Dynamics.stateRollout`: starting from any state in
`Papers.«arxiv-2305.15602».cstrSafeBox`, the closed-loop CSTR trajectory under `cstrSafePolicy`
remains in `cstrSafeBox` for every step `k : ℕ` and every disturbance sequence in
`cstrDisturbanceBox`. -/
theorem cstrSafePolicy_stateRollout_mem_cstrSafeBox {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ cstrSafeBox)
    {w : ℕ → Fin 2 → ℝ} (hw : ∀ k, w k ∈ cstrDisturbanceBox) (k : ℕ) :
    Dynamics.stateRollout (fun _ x p ↦ cstrEulerStep 0.1 x (cstrSafePolicy x) p) x₀ w k ∈
      cstrSafeBox := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [Dynamics.stateRollout_succ]
    exact cstrSafeBox_isRobustPositiveInvariantSet.step_mem ih (hw k)

end EulerRCIS

/-! ### 3. Economic Metric Parenthesis Witness and Steady-State Optimization Comparisons -/

section EconomicAndSteadyState

/-- **Economic metric parenthesis separation**: on the verified CSTR safe box
`Papers.«arxiv-2305.15602».cstrSafeBox` ($0.42 \le c_A \le 0.58$, $V = 100$), the literal stage
expression $100(1 - c_A V)$ is strictly negative ($\le -4100 < 0$), whereas the stage reward
$l_e(x) = 100(1 - c_A) V$ (`Papers.«arxiv-2305.15602».cstrEconomicStage`) is strictly positive
($\ge 4200 > 0$). Along any $200$-step safe CSTR trajectory, the sum
$\sum_{k=1}^{200} 100(1 - c_{A,k} V)$ is at most $-820{,}000 < 0$, whereas
$\sum_{k=1}^{200} l_e(x_k) \ge 840{,}000 > 0$. -/
theorem cstr_economic_metric_parenthesis_witness :
    (∀ x ∈ cstrSafeBox, 100 * (1 - x 0 * cstrV) ≤ -4100 ∧ 4200 ≤ cstrEconomicStage x) ∧
    (∀ x : ℕ → Fin 2 → ℝ, (∀ k, x k ∈ cstrSafeBox) →
      (∑ k ∈ Finset.range 200, 100 * (1 - x (k + 1) 0 * cstrV)) ≤ -820000 ∧
      840000 ≤ ∑ k ∈ Finset.range 200, cstrEconomicStage (x (k + 1))) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_cstrSafeBox_iff] at hx
    rw [cstrV_def, cstrEconomicStage_eq]
    constructor <;> linarith [hx.1, hx.2.1]
  · have hstep : ∀ k ∈ Finset.range 200,
        100 * (1 - x (k + 1) 0 * cstrV) ≤ -4100 ∧
        4200 ≤ cstrEconomicStage (x (k + 1)) := by
      intro k _
      have hk := hx (k + 1)
      rw [mem_cstrSafeBox_iff] at hk
      rw [cstrV_def, cstrEconomicStage_eq]
      constructor <;> linarith [hk.1, hk.2.1]
    constructor
    · calc
        ∑ k ∈ Finset.range 200, 100 * (1 - x (k + 1) 0 * cstrV)
            ≤ ∑ _k ∈ Finset.range 200, (-4100 : ℝ) :=
          Finset.sum_le_sum fun k hk ↦ (hstep k hk).1
        _ = -820000 := by simp; norm_num
    · calc
        (840000 : ℝ) = ∑ _k ∈ Finset.range 200, (4200 : ℝ) := by simp; norm_num
        _ ≤ ∑ k ∈ Finset.range 200, cstrEconomicStage (x (k + 1)) :=
          Finset.sum_le_sum fun k hk ↦ (hstep k hk).2

/-- At steady state, `cstrEconomicStage` at `T = 350` is strictly smaller than at `T = 351`. -/
theorem cstrSteadyStateEcon_350_lt_351 : cstrSteadyStateEcon 350 < cstrSteadyStateEcon 351 :=
  strictMonoOn_cstrSteadyStateEcon (by norm_num) (by norm_num) (by norm_num)

/-- For any `dt ≠ 0`, the optimal steady-state economic value on `cstrSafeBox` is at least the
`T = 350` steady-state economic value. -/
theorem cstrSteadyStateOptValue_safeBox_ge_350 {dt : ℝ} (hdt : dt ≠ 0) :
    cstrSteadyStateEcon 350 ≤ cstrSteadyStateOptValue cstrBoxMatrix cstrSafeBoxRHS dt := by
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / (1 + cstrRateCoeff 350) else 350
  let u : Fin 1 → ℝ := fun _ ↦ cstrSteadyInput 350
  have hx1 : x 1 = 350 := rfl
  have hss : IsCSTRSteadyState x (u 0) := by
    rw [isCSTRSteadyState_iff, hx1]
    exact ⟨rfl, cstrSteadyInput_def 350⟩
  have hk := cstrRateCoeff_bounds_of_mem_Icc (T := 350) ⟨by norm_num, by norm_num⟩
  norm_num at hk
  have hx0_lo : (0.42 : ℝ) ≤ 1 / (1 + cstrRateCoeff 350) := by
    rw [le_div_iff₀ (by linarith [hk.1])]
    linarith [hk.2]
  have hx0_hi : 1 / (1 + cstrRateCoeff 350) ≤ 0.58 := by
    rw [div_le_iff₀ (by linarith [hk.1])]
    linarith [hk.1]
  have hxsafe : x ∈ cstrSafeBox := by
    rw [mem_cstrSafeBox_iff, hx1]
    exact ⟨hx0_lo, hx0_hi, by norm_num, by norm_num⟩
  have hfeas : (x, u) ∈ cstrSteadyStateOptFeasible cstrBoxMatrix cstrSafeBoxRHS dt := by
    rw [mem_cstrSteadyStateOptFeasible_iff cstrBoxMatrix cstrSafeBoxRHS hdt,
      ← cstrSafeBox_eq_matrixPolyhedron]
    exact ⟨hss, hxsafe⟩
  have hbdd : BddAbove (cstrEconomicStage ''
      (Prod.fst '' cstrSteadyStateOptFeasible cstrBoxMatrix cstrSafeBoxRHS dt)) := by
    refine ⟨10000, ?_⟩
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [cstrSteadyStateOptFeasible_def, ← cstrSafeBox_eq_matrixPolyhedron] at hp
    exact (cstrEconomicStage_bounds_of_mem (cstrSafeBox_subset_cstrStateBox hp.2)).2
  have heq : cstrSteadyStateEcon 350 = cstrEconomicStage x := by
    rw [cstrSteadyStateEcon_def]
  rw [cstrSteadyStateOptValue_def, heq]
  exact le_csSup hbdd ⟨x, ⟨(x, u), hfeas, rfl⟩, rfl⟩

/-- Witness matching `Main_v4.tex` (`\label{eqn:ss_opt}`): temperature `T = 354.98` yields a
nominal steady state in `cstrStateBox` whose economic stage reward strictly exceeds that of every
steady state inside `cstrSafeBox`. -/
theorem exists_cstrSteadyState_354_98_gt_safeBox :
    ∃ (x : Fin 2 → ℝ) (Tc : ℝ), x 1 = 354.98 ∧ x ∈ cstrStateBox ∧ IsCSTRSteadyState x Tc ∧
      ∀ y ∈ cstrSafeBox, ∀ u : Fin 1 → ℝ, IsCSTRSteadyState y (u 0) →
        cstrEconomicStage y < cstrEconomicStage x := by
  obtain ⟨x, Tc, hx1, hx_state, hss_x⟩ :=
    exists_cstrSteadyState_of_temp (T := 354.98) ⟨by norm_num, by norm_num⟩
  refine ⟨x, Tc, hx1, hx_state, hss_x, fun y hy u hss_y ↦ ?_⟩
  have hy_ss := (isCSTRSteadyState_iff y (u 0)).mp hss_y
  have hx_ss := (isCSTRSteadyState_iff x Tc).mp hss_x
  have hy1_mem : y 1 ∈ Set.Ioi (0 : ℝ) := by
    rw [mem_cstrSafeBox_iff] at hy
    rw [Set.mem_Ioi]
    linarith [hy.2.2.1]
  have hy1_lt : y 1 < 354.98 := by
    rw [mem_cstrSafeBox_iff] at hy
    linarith [hy.2.2.2]
  have heq_y : cstrEconomicStage y = cstrSteadyStateEcon (y 1) := by
    rw [cstrSteadyStateEcon_def, cstrEconomicStage_eq, cstrEconomicStage_eq]
    simp only [↓reduceIte, hy_ss.1]
  have heq_x : cstrEconomicStage x = cstrSteadyStateEcon 354.98 := by
    rw [cstrSteadyStateEcon_def, cstrEconomicStage_eq, cstrEconomicStage_eq]
    simp only [↓reduceIte, hx_ss.1, hx1]
  rw [heq_y, heq_x]
  exact strictMonoOn_cstrSteadyStateEcon hy1_mem (by norm_num) hy1_lt

/-- Strictly higher optimal steady-state economic value over `cstrStateBox` than over
`cstrSafeBox` for any nonzero sampling time `dt ≠ 0`. -/
theorem cstrSteadyStateOptValue_safeBox_lt_stateBox {dt : ℝ} (hdt : dt ≠ 0) :
    cstrSteadyStateOptValue cstrBoxMatrix cstrSafeBoxRHS dt <
      cstrSteadyStateOptValue cstrBoxMatrix cstrStateBoxRHS dt := by
  obtain ⟨x, Tc, hx1, hx_state, hss_x, hgt⟩ := exists_cstrSteadyState_354_98_gt_safeBox
  let u : Fin 1 → ℝ := fun _ ↦ Tc
  have hfeas_x : (x, u) ∈ cstrSteadyStateOptFeasible cstrBoxMatrix cstrStateBoxRHS dt := by
    rw [mem_cstrSteadyStateOptFeasible_iff cstrBoxMatrix cstrStateBoxRHS hdt,
      ← cstrStateBox_eq_matrixPolyhedron]
    exact ⟨hss_x, hx_state⟩
  have hbdd_state : BddAbove (cstrEconomicStage ''
      (Prod.fst '' cstrSteadyStateOptFeasible cstrBoxMatrix cstrStateBoxRHS dt)) := by
    refine ⟨10000, ?_⟩
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [cstrSteadyStateOptFeasible_def, ← cstrStateBox_eq_matrixPolyhedron] at hp
    exact (cstrEconomicStage_bounds_of_mem hp.2).2
  have hx_le_state : cstrEconomicStage x ≤
      cstrSteadyStateOptValue cstrBoxMatrix cstrStateBoxRHS dt := by
    rw [cstrSteadyStateOptValue_def]
    exact le_csSup hbdd_state ⟨x, ⟨(x, u), hfeas_x, rfl⟩, rfl⟩
  obtain ⟨y₀, u₀, hfeas_y₀, _⟩ := cstrSteadyStateOptFeasible_safeBox_nonempty hdt
  have himg_ne :
      (cstrEconomicStage ''
        (Prod.fst '' cstrSteadyStateOptFeasible cstrBoxMatrix cstrSafeBoxRHS dt)).Nonempty :=
    ⟨cstrEconomicStage y₀, y₀, ⟨(y₀, u₀), hfeas_y₀, rfl⟩, rfl⟩
  have hle_351 : cstrSteadyStateOptValue cstrBoxMatrix cstrSafeBoxRHS dt ≤
      cstrSteadyStateEcon 351 := by
    rw [cstrSteadyStateOptValue_def]
    refine csSup_le himg_ne ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [mem_cstrSteadyStateOptFeasible_iff cstrBoxMatrix cstrSafeBoxRHS hdt,
      ← cstrSafeBox_eq_matrixPolyhedron] at hp
    have hp_ss := (isCSTRSteadyState_iff p.1 (p.2 0)).mp hp.1
    rw [mem_cstrSafeBox_iff] at hp
    have heq_p : cstrEconomicStage p.1 = cstrSteadyStateEcon (p.1 1) := by
      rw [cstrSteadyStateEcon_def, cstrEconomicStage_eq, cstrEconomicStage_eq]
      simp only [↓reduceIte, hp_ss.1]
    rw [heq_p]
    exact strictMonoOn_cstrSteadyStateEcon.monotoneOn
      (by rw [Set.mem_Ioi]; linarith [hp.2.2.2.1]) (by norm_num) hp.2.2.2.2
  have h351_lt_x : cstrSteadyStateEcon 351 < cstrEconomicStage x := by
    have hx_ss := (isCSTRSteadyState_iff x Tc).mp hss_x
    have heq_x : cstrEconomicStage x = cstrSteadyStateEcon 354.98 := by
      rw [cstrSteadyStateEcon_def, cstrEconomicStage_eq, cstrEconomicStage_eq]
      simp only [↓reduceIte, hx_ss.1, hx1]
    rw [heq_x]
    exact strictMonoOn_cstrSteadyStateEcon (by norm_num) (by norm_num) (by norm_num)
  exact lt_of_le_of_lt hle_351 (lt_of_lt_of_le h351_lt_x hx_le_state)

end EconomicAndSteadyState

end Papers.arxiv_2305_15602
