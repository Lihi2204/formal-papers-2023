module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Yuxing Liu, Xiaoyu Wang, Tong
   Zhang, "Accelerated Convergence of Stochastic Heavy Ball Method under Anisotropic Gradient
   Noise", arXiv:2312.14567 (v2), https://arxiv.org/abs/2312.14567. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14567.MatrixProducts

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Step-Decay Parameter Consequences, Scheduler Existence, and Final-Stage Discriminant Bounds

Formalization of the step-decay schedule parameter analysis, scheduler existence, and final-stage
discriminant lower bounds for Stochastic Heavy Ball.

## Main declarations

- `Papers.arxiv_2312_14567.stepDecayAuxH` (`_def`): auxiliary logarithmic parameter
  `4 * log(2^6 * T^4) * log_C(T * √κ)`.
- `Papers.arxiv_2312_14567.stepDecay_two_le_T`, `stepDecay_sqrt_lt_T`,
  `stepDecay_one_lt_logb_sq`, `stepDecay_two_mul_C_mul_sqrt_le_T`, `stepDecay_logb_eq_stages`,
  `stepDecay_pow_stages`, `stepDecay_main_T_ineq`, `one_le_stepDecayAuxH`: parameter consequences.
- `Papers.arxiv_2312_14567.stepDecay_stageLength_ge_sqrt_mul_log`,
  `stepDecay_stageLength_mul_logb_div_auxH_le_T`, `stepDecay_final_stageLr_mul_L_le_div_auxH`,
  `stepDecay_final_stageLr_mul_L_le`, `stepDecay_stageLength_le_div_logb_four_thirds`,
  `stepDecayAuxH_eq_div_stageLength`, `stepDecay_stageLength_ge_two_mul_C_sqrt_log`,
  `stepDecay_stageLength_ge_half_sqrt_log`: all six stage-length requirements.
- `Papers.arxiv_2312_14567.exists_stepDecay_scheduler`: existence of valid step-decay schedule
  parameters for arbitrarily large horizon thresholds.
- `Papers.arxiv_2312_14567.stepDecay_beta_props`, `stepDecay_final_stageLr_mul_le`,
  `stepDecay_final_discriminant_pos`, `stepDecay_final_sqrt_discriminant_ge`,
  `stepDecay_final_inv_sqrt_discriminant_sq_le`: momentum identities and final-stage discriminant
  lower bounds.

## Source correspondence

Anchored to `main.tex` and
`new_proof.tex`:
- `\eqref{eq:req_C}`, `\eqref{eq:req_var_k_l}`, `\eqref{eq:req_var_T}`, and scheduler existence
  (`main.tex` lines 530–547).
- `\eqref{eq:main_T}`, `\eqref{eq:main_h}`, and requirements
  `\eqref{eq:req_sat_lem_6}`–`\eqref{eq:req_sat_large_complex}` (`new_proof.tex` lines 592–668).
- Final-stage discriminant lower bound `\eqref{eq:var_product_real}`
  (`new_proof.tex` lines 904–915).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14567

open Optimization
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Auxiliary Parameter, Step-Decay Consequences, and Scheduler Existence -/

/-- Auxiliary parameter `h(T, κ) = 4 * log (2 ^ 6 * T ^ 4) * log_C (T * √κ)`. -/
noncomputable def stepDecayAuxH (C κ : ℝ) (T : ℕ) : ℝ :=
  4 * Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) * Real.sqrt κ)

/-- Definitional unfolding of `stepDecayAuxH`. -/
theorem stepDecayAuxH_def (C κ : ℝ) (T : ℕ) :
    stepDecayAuxH C κ T =
      4 * Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) * Real.sqrt κ) := by
  rfl

private lemma two_le_sqrt_of_four_le {κ : ℝ} (hκ : 4 ≤ κ) : 2 ≤ Real.sqrt κ := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have h := Real.add_one_le_exp (-(1 / 3 : ℝ))
    have hmul : Real.exp (1 / 3 : ℝ) * Real.exp (-(1 / 3 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hpow : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by nlinarith [Real.exp_pos (1 / 3 : ℝ)]
    have h32 : Real.exp 1 ≤ (3 / 2 : ℝ) ^ 3 := by
      rw [show Real.exp 1 = Real.exp (1 / 3 : ℝ) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hpow 3
    have hsq : Real.exp 1 < 4 := by norm_num at h32; linarith
    have h12 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hexp

private lemma log_2_6_T_4_ge {T : ℕ} (hT : 2 ≤ T) : 5 < Real.log (2 ^ 6 * (T : ℝ) ^ 4) := by
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hle : (2 : ℝ) ^ 10 ≤ 2 ^ 6 * (T : ℝ) ^ 4 := by
    calc (2 : ℝ) ^ 10 = 2 ^ 6 * (2 : ℝ) ^ 4 := by ring
      _ ≤ 2 ^ 6 * (T : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hT2 4) (by norm_num)
  have hlog : (10 : ℝ) * Real.log 2 ≤ Real.log (2 ^ 6 * (T : ℝ) ^ 4) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
  linarith [one_half_lt_log_two]

private lemma log_2_14_T_8_ge {T : ℕ} (hT : 2 ≤ T) : 11 < Real.log (2 ^ 14 * (T : ℝ) ^ 8) := by
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hle : (2 : ℝ) ^ 22 ≤ 2 ^ 14 * (T : ℝ) ^ 8 := by
    calc (2 : ℝ) ^ 22 = 2 ^ 14 * (2 : ℝ) ^ 8 := by ring
      _ ≤ 2 ^ 14 * (T : ℝ) ^ 8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hT2 8) (by norm_num)
  have hlog : (22 : ℝ) * Real.log 2 ≤ Real.log (2 ^ 14 * (T : ℝ) ^ 8) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hle
  linarith [one_half_lt_log_two]

private lemma one_lt_div_log {C : ℝ} (hC1 : 1 < C) : 1 < C / Real.log C := by
  have hlog_pos : 0 < Real.log C := Real.log_pos hC1
  have h := Real.add_one_le_exp (Real.log C - 1)
  rw [Real.exp_sub, Real.exp_log (by linarith), le_div_iff₀ (Real.exp_pos 1)] at h
  have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact (one_lt_div hlog_pos).mpr (by nlinarith)

/-- From the step-decay horizon requirement, `2 ≤ T`. -/
theorem stepDecay_two_le_T {κ C : ℝ} {T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C)
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    2 ≤ T := by
  have hrhs_pos : 0 < 2 * C * Real.sqrt κ := mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  by_contra hT_lt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : T ≤ 1) with rfl | rfl <;>
    (simp at hT_req; linarith)

/-- From the step-decay horizon requirement, `√κ < T`. -/
theorem stepDecay_sqrt_lt_T {κ C : ℝ} {T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C)
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    Real.sqrt κ < (T : ℝ) := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hT_real : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  have hL1 : 11 < Real.log (2 ^ 14 * (T : ℝ) ^ 8) := log_2_14_T_8_ge hT2
  have hL2 : 5 < Real.log (2 ^ 6 * (T : ℝ) ^ 4) := log_2_6_T_4_ge hT2
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC1
  have hlogT_ge : (1 / 2 : ℝ) < Real.log (T : ℝ) :=
    one_half_lt_log_two.trans_le (Real.log_le_log (by norm_num) hT_real)
  have hL3 : Real.logb C ((T : ℝ) ^ 2) = 2 * Real.log (T : ℝ) / Real.log C := by
    rw [Real.logb, Real.log_pow]; push_cast; ring
  have hL3_pos : 0 < Real.logb C ((T : ℝ) ^ 2) := by rw [hL3]; positivity
  rw [le_div_iff₀ (by positivity)] at hT_req
  have hprod : (T : ℝ) ≥ ((4 * (C / Real.log C) * Real.log (T : ℝ)) *
      (Real.log (2 ^ 14 * (T : ℝ) ^ 8) * Real.log (2 ^ 6 * (T : ℝ) ^ 4))) * Real.sqrt κ := by
    calc (T : ℝ) ≥ 2 * C * Real.sqrt κ * (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
          Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)) := hT_req
      _ = ((4 * (C / Real.log C) * Real.log (T : ℝ)) *
          (Real.log (2 ^ 14 * (T : ℝ) ^ 8) * Real.log (2 ^ 6 * (T : ℝ) ^ 4))) *
          Real.sqrt κ := by rw [hL3]; field_simp [hlogC_pos.ne']; ring
  have hCdiv : 1 < C / Real.log C := one_lt_div_log hC1
  have ha : 2 < 4 * (C / Real.log C) * Real.log (T : ℝ) := by nlinarith
  have hb : 55 < Real.log (2 ^ 14 * (T : ℝ) ^ 8) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) := by nlinarith
  have hab : (2 : ℝ) * 55 < (4 * (C / Real.log C) * Real.log (T : ℝ)) *
      (Real.log (2 ^ 14 * (T : ℝ) ^ 8) * Real.log (2 ^ 6 * (T : ℝ) ^ 4)) :=
    mul_lt_mul'' ha hb (by norm_num) (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  nlinarith

/-- `1 < log_C (T ^ 2)` under the step-decay parameter hypotheses. -/
theorem stepDecay_one_lt_logb_sq {κ C : ℝ} {T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C)
    (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    1 < Real.logb C ((T : ℝ) ^ 2) := by
  have hsqrt : Real.sqrt κ < (T : ℝ) := stepDecay_sqrt_lt_T hκ hC1 hT_req
  rw [Real.logb, lt_div_iff₀ (Real.log_pos hC1), one_mul]
  exact Real.log_lt_log (by linarith) (by nlinarith [Real.sqrt_nonneg κ])

/-- `2 * C * √κ ≤ T` under the step-decay parameter hypotheses. -/
theorem stepDecay_two_mul_C_mul_sqrt_le_T {κ C : ℝ} {T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C)
    (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    2 * C * Real.sqrt κ ≤ (T : ℝ) := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hL1 : 11 < Real.log (2 ^ 14 * (T : ℝ) ^ 8) := log_2_14_T_8_ge hT2
  have hL2 : 5 < Real.log (2 ^ 6 * (T : ℝ) ^ 4) := log_2_6_T_4_ge hT2
  have hL3 : 1 < Real.logb C ((T : ℝ) ^ 2) := stepDecay_one_lt_logb_sq hκ hC1 hCT hT_req
  have hL12 : 55 < Real.log (2 ^ 14 * (T : ℝ) ^ 8) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) := by nlinarith
  have hden_ge : 1 ≤ Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
      Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2) := by nlinarith
  rw [le_div_iff₀ (by linarith)] at hT_req
  nlinarith [show 0 ≤ 2 * C * Real.sqrt κ by positivity]

private lemma logb_T_sqrt_pos {κ C : ℝ} {T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C) (hT : 2 ≤ T) :
    0 < Real.logb C ((T : ℝ) * Real.sqrt κ) := by
  have hT_real : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsqrt2 : 2 ≤ Real.sqrt κ := two_le_sqrt_of_four_le hκ
  rw [Real.logb]
  exact div_pos (Real.log_pos (by nlinarith)) (Real.log_pos hC1)

/-- Positivity of `log_C (T * √κ)`, `1 ≤ K`, and `1 ≤ n` from the step-decay assumptions. -/
theorem stepDecay_one_le_stages_and_length {κ C : ℝ} {n K T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C)
    (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    0 < Real.logb C ((T : ℝ) * Real.sqrt κ) ∧ 1 ≤ K ∧ 1 ≤ n := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hT_real : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  have hlogb_pos : 0 < Real.logb C ((T : ℝ) * Real.sqrt κ) := logb_T_sqrt_pos hκ hC1 hT2
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := by rw [hK_eq]; exact div_pos (by linarith) hlogb_pos
  have hK1 : 1 ≤ K := by
    by_contra hK0
    rcases (by omega : K = 0) with rfl; simp at hK_pos_real
  have hn1 : 1 ≤ n := by
    by_contra hn0
    rcases (by omega : n = 0) with rfl; simp at hT_eq; omega
  exact ⟨hlogb_pos, hK1, hn1⟩

/-- Exact stage count identity `log_C (T * √κ) = n`. -/
theorem stepDecay_logb_eq_stages {κ C : ℝ} {n K T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C)
    (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    Real.logb C ((T : ℝ) * Real.sqrt κ) = (n : ℝ) := by
  rcases stepDecay_one_le_stages_and_length hκ hC1 hT_eq hK_eq hT_req with ⟨hlogb_pos, hK1, _⟩
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have h1 : (K : ℝ) * Real.logb C ((T : ℝ) * Real.sqrt κ) = (T : ℝ) := by
    rw [hK_eq, div_mul_cancel₀ _ hlogb_pos.ne']
  have hT_real : (T : ℝ) = (n : ℝ) * (K : ℝ) := by exact_mod_cast hT_eq
  exact mul_left_cancel₀ hK_ne (by linarith)

/-- Exact power identity `C ^ n = T * √κ`. -/
theorem stepDecay_pow_stages {κ C : ℝ} {n K T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C)
    (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    C ^ n = (T : ℝ) * Real.sqrt κ := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  rw [← Real.rpow_natCast C n, ← stepDecay_logb_eq_stages hκ hC1 hT_eq hK_eq hT_req]
  exact Real.rpow_logb (by linarith) hC1.ne' (by positivity)

private lemma log_2_14_T_6_kappa_gt_one {κ : ℝ} {T : ℕ} (hκ : 4 ≤ κ) (hT : 2 ≤ T) :
    1 < Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) := by
  have hT6 : (1 : ℝ) ≤ (T : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ T))
  have h2_14 : (16 : ℝ) ≤ 2 ^ 14 := by norm_num
  have hlog4 : 1 < Real.log 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num; linarith [one_half_lt_log_two]
  exact hlog4.trans_le (Real.log_le_log (by norm_num) (by nlinarith))

/-- Horizon lower bound involving `log (2^14 * T^6 * κ) * log (2^6 * T^4) * log_C (T * √κ)`. -/
theorem stepDecay_main_T_ineq {κ C : ℝ} {T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C)
    (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    2 * C * Real.sqrt κ * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) * Real.sqrt κ) ≤ (T : ℝ) := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hsqrt_lt : Real.sqrt κ < (T : ℝ) := stepDecay_sqrt_lt_T hκ hC1 hT_req
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  have hκ_le_T2 : κ ≤ (T : ℝ) ^ 2 := by
    simpa [Real.sq_sqrt (by linarith : 0 ≤ κ)] using pow_le_pow_left₀ hsqrt_pos.le hsqrt_lt.le 2
  have harg_le : 2 ^ 14 * (T : ℝ) ^ 6 * κ ≤ 2 ^ 14 * (T : ℝ) ^ 8 := by
    calc 2 ^ 14 * (T : ℝ) ^ 6 * κ
        ≤ 2 ^ 14 * (T : ℝ) ^ 6 * (T : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hκ_le_T2 (by positivity)
      _ = 2 ^ 14 * (T : ℝ) ^ 8 := by ring
  have hlog1_le : Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) ≤ Real.log (2 ^ 14 * (T : ℝ) ^ 8) :=
    Real.log_le_log (by positivity) harg_le
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC1
  have hlogb_le : Real.logb C ((T : ℝ) * Real.sqrt κ) ≤ Real.logb C ((T : ℝ) ^ 2) := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by nlinarith)) hlogC_pos.le
  have hlogb_pos : 0 < Real.logb C ((T : ℝ) * Real.sqrt κ) := logb_T_sqrt_pos hκ hC1 hT2
  have hL1 : 11 < Real.log (2 ^ 14 * (T : ℝ) ^ 8) := log_2_14_T_8_ge hT2
  have hL2 : 5 < Real.log (2 ^ 6 * (T : ℝ) ^ 4) := log_2_6_T_4_ge hT2
  have hL3 : 1 < Real.logb C ((T : ℝ) ^ 2) := stepDecay_one_lt_logb_sq hκ hC1 hCT hT_req
  rw [le_div_iff₀ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))] at hT_req
  have hprod_le : Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) *
      Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) * Real.sqrt κ) ≤
      Real.log (2 ^ 14 * (T : ℝ) ^ 8) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) *
      Real.logb C ((T : ℝ) ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hlog1_le (by linarith)) hlogb_le
      hlogb_pos.le (by nlinarith)
  calc 2 * C * Real.sqrt κ * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) * Real.sqrt κ)
      = 2 * C * Real.sqrt κ * (Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) *
          Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) * Real.sqrt κ)) := by ring
    _ ≤ 2 * C * Real.sqrt κ * (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
          Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ ≤ (T : ℝ) := hT_req

/-- Lower bound `1 ≤ stepDecayAuxH C κ T`. -/
theorem one_le_stepDecayAuxH {κ C : ℝ} {T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C)
    (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    1 ≤ stepDecayAuxH C κ T := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hL2 : 5 < Real.log (2 ^ 6 * (T : ℝ) ^ 4) := log_2_6_T_4_ge hT2
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC1
  have hlogb_ge1 : 1 ≤ Real.logb C ((T : ℝ) * Real.sqrt κ) := by
    rw [Real.logb, le_div_iff₀ hlogC_pos, one_mul]
    exact Real.log_le_log (by linarith) hCT
  rw [stepDecayAuxH_def]; nlinarith

private lemma stageLength_ge_main_prod {κ C : ℝ} {K T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C)
    (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    2 * C * Real.sqrt κ * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) *
      Real.log (2 ^ 6 * (T : ℝ) ^ 4) ≤ (K : ℝ) := by
  rw [hK_eq, le_div_iff₀ (logb_T_sqrt_pos hκ hC1 (stepDecay_two_le_T hκ hC1 hT_req))]
  exact stepDecay_main_T_ineq hκ hC1 hCT hT_req

/-- Requirement 1: `√κ * log (8 * T) ≤ K`. -/
theorem stepDecay_stageLength_ge_sqrt_mul_log {κ C : ℝ} {K T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C)
    (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    Real.sqrt κ * Real.log (8 * (T : ℝ)) ≤ (K : ℝ) := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  have hT5 : (1 : ℝ) ≤ (T : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ T))
  have h8T_le : 8 * (T : ℝ) ≤ 2 ^ 14 * (T : ℝ) ^ 6 * κ := by
    have h1 : 8 * (T : ℝ) ≤ 8 * (T : ℝ) ^ 6 := by
      rw [show (T : ℝ) ^ 6 = (T : ℝ) * (T : ℝ) ^ 5 by ring]; nlinarith
    have h2 : (8 : ℝ) ≤ 2 ^ 14 * κ := by
      have : (8 : ℝ) ≤ 2 ^ 14 := by norm_num
      nlinarith
    nlinarith [pow_pos hT_pos 6]
  have hlog8_le : Real.log (8 * (T : ℝ)) ≤ Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) :=
    Real.log_le_log (by positivity) h8T_le
  have hT2r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
  have hlog8_nn : 0 ≤ Real.log (8 * (T : ℝ)) := Real.log_nonneg (by linarith)
  have hL2 : 5 < Real.log (2 ^ 6 * (T : ℝ) ^ 4) := log_2_6_T_4_ge hT2
  have h2C : 1 ≤ 2 * C * Real.log (2 ^ 6 * (T : ℝ) ^ 4) := by nlinarith
  calc Real.sqrt κ * Real.log (8 * (T : ℝ))
      ≤ Real.sqrt κ * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) :=
        mul_le_mul_of_nonneg_left hlog8_le hsqrt_pos.le
    _ ≤ (2 * C * Real.log (2 ^ 6 * (T : ℝ) ^ 4)) *
          (Real.sqrt κ * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ)) :=
        le_mul_of_one_le_left (mul_nonneg hsqrt_pos.le (hlog8_nn.trans hlog8_le)) h2C
    _ = 2 * C * Real.sqrt κ * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) *
          Real.log (2 ^ 6 * (T : ℝ) ^ 4) := by ring
    _ ≤ (K : ℝ) := stageLength_ge_main_prod hκ hC1 hCT hK_eq hT_req

/-- Requirement 2 (stage-length form): `K * log_C (T * √κ / stepDecayAuxH C κ T) ≤ T`. -/
theorem stepDecay_stageLength_mul_logb_div_auxH_le_T {κ C : ℝ} {K T : ℕ} (hκ : 4 ≤ κ)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    (K : ℝ) * Real.logb C ((T : ℝ) * Real.sqrt κ / stepDecayAuxH C κ T) ≤ (T : ℝ) := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  have hh1 : 1 ≤ stepDecayAuxH C κ T := one_le_stepDecayAuxH hκ hC1 hCT hT_req
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC1
  have hlogb_le : Real.logb C ((T : ℝ) * Real.sqrt κ / stepDecayAuxH C κ T) ≤
      Real.logb C ((T : ℝ) * Real.sqrt κ) := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (div_le_self (by positivity) hh1)) hlogC_pos.le
  have hlogb_pos : 0 < Real.logb C ((T : ℝ) * Real.sqrt κ) := logb_T_sqrt_pos hκ hC1 hT2
  calc (K : ℝ) * Real.logb C ((T : ℝ) * Real.sqrt κ / stepDecayAuxH C κ T)
      ≤ (K : ℝ) * Real.logb C ((T : ℝ) * Real.sqrt κ) :=
        mul_le_mul_of_nonneg_left hlogb_le (Nat.cast_nonneg K)
    _ = (T : ℝ) := by rw [hK_eq, div_mul_cancel₀ _ hlogb_pos.ne']

/-- Requirement 2 (stepsize form): `stepDecayStageLr L C n * L = C / (T * √κ)` and
`stepDecayStageLr L C n * L ≤ C * stepDecayAuxH C κ T / (T * √κ)`. -/
theorem stepDecay_final_stageLr_mul_L_le_div_auxH {L κ C : ℝ} {n K T : ℕ}
    (hL : 0 < L) (hκ : 4 ≤ κ) (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    stepDecayStageLr L C n * L = C / ((T : ℝ) * Real.sqrt κ) ∧
      stepDecayStageLr L C n * L ≤ C * stepDecayAuxH C κ T / ((T : ℝ) * Real.sqrt κ) := by
  rcases stepDecay_one_le_stages_and_length hκ hC1 hT_eq hK_eq hT_req with ⟨_, _, hn1⟩
  have hpow := stepDecay_pow_stages hκ hC1 hT_eq hK_eq hT_req
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  have heq : stepDecayStageLr L C n * L = C / ((T : ℝ) * Real.sqrt κ) := by
    rw [stepDecayStageLr_def, ← hpow,
      show C ^ n = C ^ (n - 1) * C by conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]]
    have hC_ne : C ≠ 0 := by linarith
    field_simp [hL.ne', hC_ne, pow_ne_zero (n - 1) hC_ne]
  have hh1 : 1 ≤ stepDecayAuxH C κ T := one_le_stepDecayAuxH hκ hC1 hCT hT_req
  exact ⟨heq, heq ▸ div_le_div_of_nonneg_right (by nlinarith) (by positivity)⟩

/-- Requirement 3 (stepsize form): `stepDecayStageLr L C n * L ≤ 3 / (4 * κ)`. -/
theorem stepDecay_final_stageLr_mul_L_le {L κ C : ℝ} {n K T : ℕ}
    (hL : 0 < L) (hκ : 4 ≤ κ) (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    stepDecayStageLr L C n * L ≤ 3 / (4 * κ) := by
  have heq := (stepDecay_final_stageLr_mul_L_le_div_auxH hL hκ hC1 hCT hT_eq hK_eq hT_req).1
  have hT_ge := stepDecay_two_mul_C_mul_sqrt_le_T hκ hC1 hCT hT_req
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    by exact_mod_cast (by have := stepDecay_two_le_T hκ hC1 hT_req; omega : 0 < T)
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  have hprod : 2 * C * κ ≤ (T : ℝ) * Real.sqrt κ := by
    calc 2 * C * κ = (2 * C * Real.sqrt κ) * Real.sqrt κ := by
          rw [mul_assoc (2 * C), Real.mul_self_sqrt (by linarith)]
      _ ≤ (T : ℝ) * Real.sqrt κ := mul_le_mul_of_nonneg_right hT_ge hsqrt_pos.le
  rw [heq, div_le_div_iff₀ (mul_pos hT_pos hsqrt_pos) (by linarith)]; nlinarith

/-- Requirement 3 (stage-length form): `K ≤ T / (log_C (4 * κ / 3) + 1)`. -/
theorem stepDecay_stageLength_le_div_logb_four_thirds {κ C : ℝ} {K T : ℕ}
    (hκ : 4 ≤ κ) (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    (K : ℝ) ≤ (T : ℝ) / (Real.logb C (4 * κ / 3) + 1) := by
  have hT_ge := stepDecay_two_mul_C_mul_sqrt_le_T hκ hC1 hCT hT_req
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC1
  have h2Cκ : 2 * C * κ ≤ (T : ℝ) * Real.sqrt κ := by
    calc 2 * C * κ = (2 * C * Real.sqrt κ) * Real.sqrt κ := by
          rw [mul_assoc (2 * C), Real.mul_self_sqrt (by linarith)]
      _ ≤ (T : ℝ) * Real.sqrt κ := mul_le_mul_of_nonneg_right hT_ge hsqrt_pos.le
  have hlogb_add : Real.logb C (4 * κ / 3) + 1 = Real.logb C ((4 * κ / 3) * C) := by
    rw [Real.logb, Real.logb, Real.log_mul (by linarith) (by linarith), add_div,
      div_self hlogC_pos.ne']
  have hlogb_le : Real.logb C (4 * κ / 3) + 1 ≤ Real.logb C ((T : ℝ) * Real.sqrt κ) := by
    rw [hlogb_add, Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (mul_pos (by linarith) (by linarith)) (by nlinarith)) hlogC_pos.le
  have hpos1 : 0 < Real.logb C (4 * κ / 3) :=
    div_pos (Real.log_pos (by linarith)) hlogC_pos
  rw [hK_eq]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg T) (by linarith) hlogb_le

/-- Requirement 4: `stepDecayAuxH C κ T = (4 * T / K) * log (2 ^ 6 * T ^ 4)` and
`stepDecayAuxH C κ T / (4 * T) ∈ (0, 1)`. -/
theorem stepDecayAuxH_eq_div_stageLength {κ C : ℝ} {K T : ℕ} (hκ : 4 ≤ κ) (hC1 : 1 < C)
    (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    stepDecayAuxH C κ T = (4 * (T : ℝ) / (K : ℝ)) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) ∧
      0 < stepDecayAuxH C κ T / (4 * (T : ℝ)) ∧
      stepDecayAuxH C κ T / (4 * (T : ℝ)) < 1 := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogb_pos : 0 < Real.logb C ((T : ℝ) * Real.sqrt κ) := logb_T_sqrt_pos hκ hC1 hT2
  have hK_pos : (0 : ℝ) < (K : ℝ) := by rw [hK_eq]; exact div_pos hT_pos hlogb_pos
  have heq : stepDecayAuxH C κ T =
      (4 * (T : ℝ) / (K : ℝ)) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) := by
    rw [stepDecayAuxH_def, hK_eq]; field_simp [hT_pos.ne', hlogb_pos.ne']
  have hL2 : 5 < Real.log (2 ^ 6 * (T : ℝ) ^ 4) := log_2_6_T_4_ge hT2
  have hK_ge := stageLength_ge_main_prod hκ hC1 hCT hK_eq hT_req
  have hL1 : 1 < Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) := log_2_14_T_6_kappa_gt_one hκ hT2
  have hsqrt2 : 2 ≤ Real.sqrt κ := two_le_sqrt_of_four_le hκ
  have hc1 : 4 < 2 * C * Real.sqrt κ := by nlinarith
  have hc2 : 4 < (2 * C * Real.sqrt κ) * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) := by nlinarith
  have hdiv_eq : stepDecayAuxH C κ T / (4 * (T : ℝ)) =
      Real.log (2 ^ 6 * (T : ℝ) ^ 4) / (K : ℝ) := by
    rw [heq]; field_simp [hT_pos.ne', hK_pos.ne']
  exact ⟨heq, hdiv_eq ▸ div_pos (by linarith) hK_pos,
    hdiv_eq ▸ (div_lt_one hK_pos).mpr (by nlinarith)⟩

/-- Requirement 5: `2 * C * √κ * log (2 ^ 12 * T ^ 6) ≤ K`. -/
theorem stepDecay_stageLength_ge_two_mul_C_sqrt_log {κ C : ℝ} {K T : ℕ} (hκ : 4 ≤ κ)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    2 * C * Real.sqrt κ * Real.log (2 ^ 12 * (T : ℝ) ^ 6) ≤ (K : ℝ) := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hL2 : 5 < Real.log (2 ^ 6 * (T : ℝ) ^ 4) := log_2_6_T_4_ge hT2
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hle_arg : 2 ^ 12 * (T : ℝ) ^ 6 ≤ 2 ^ 14 * (T : ℝ) ^ 6 * κ := by
    have h1 : (2 : ℝ) ^ 12 ≤ 2 ^ 14 * κ := by
      have : (2 : ℝ) ^ 12 ≤ 2 ^ 14 * 4 := by norm_num
      linarith
    calc 2 ^ 12 * (T : ℝ) ^ 6 ≤ (2 ^ 14 * κ) * (T : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 ^ 14 * (T : ℝ) ^ 6 * κ := by ring
  have hlog_le : Real.log (2 ^ 12 * (T : ℝ) ^ 6) ≤ Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) :=
    Real.log_le_log (by positivity) hle_arg
  have hlog_nn : 0 ≤ Real.log (2 ^ 12 * (T : ℝ) ^ 6) := by
    apply Real.log_nonneg
    have hT1 : (1 : ℝ) ≤ (T : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ T))
    have h2 : (1 : ℝ) ≤ 2 ^ 12 := by norm_num
    nlinarith
  calc 2 * C * Real.sqrt κ * Real.log (2 ^ 12 * (T : ℝ) ^ 6)
      ≤ 2 * C * Real.sqrt κ * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ ≤ (2 * C * Real.sqrt κ * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ)) *
          Real.log (2 ^ 6 * (T : ℝ) ^ 4) :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) (hlog_nn.trans hlog_le)) (by linarith)
    _ ≤ (K : ℝ) := stageLength_ge_main_prod hκ hC1 hCT hK_eq hT_req

/-- Requirement 6: `(√κ / 2) * log (2 ^ 14 * T ^ 6 * κ) ≤ K`. -/
theorem stepDecay_stageLength_ge_half_sqrt_log {κ C : ℝ} {K T : ℕ} (hκ : 4 ≤ κ)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))) :
    (Real.sqrt κ / 2) * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) ≤ (K : ℝ) := by
  have hT2 : 2 ≤ T := stepDecay_two_le_T hκ hC1 hT_req
  have hL2 : 5 < Real.log (2 ^ 6 * (T : ℝ) ^ 4) := log_2_6_T_4_ge hT2
  have hL1 : 1 < Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) := log_2_14_T_6_kappa_gt_one hκ hT2
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  have hc : (1 / 2 : ℝ) ≤ 2 * C * Real.log (2 ^ 6 * (T : ℝ) ^ 4) := by
    calc (1 / 2 : ℝ) ≤ 2 * 1 * 5 := by norm_num
      _ ≤ 2 * C * Real.log (2 ^ 6 * (T : ℝ) ^ 4) :=
        mul_le_mul (by linarith) hL2.le (by norm_num) (by linarith)
  calc (Real.sqrt κ / 2) * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ)
      = (1 / 2) * (Real.sqrt κ * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ)) := by ring
    _ ≤ (2 * C * Real.log (2 ^ 6 * (T : ℝ) ^ 4)) *
          (Real.sqrt κ * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ)) :=
        mul_le_mul_of_nonneg_right hc (mul_nonneg hsqrt_pos.le (by linarith))
    _ = 2 * C * Real.sqrt κ * Real.log (2 ^ 14 * (T : ℝ) ^ 6 * κ) *
          Real.log (2 ^ 6 * (T : ℝ) ^ 4) := by ring
    _ ≤ (K : ℝ) := stageLength_ge_main_prod hκ hC1 hCT hK_eq hT_req

private lemma two_pow_ge_cube (k : ℕ) (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = 10 + d := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hcube : (10 + d + 1) ^ 3 ≤ 2 * (10 + d) ^ 3 := by
      have hd2 : 3 * (10 + d) ^ 2 + 3 * (10 + d) + 1 ≤ (10 + d) ^ 3 := by nlinarith
      linarith [show (10 + d + 1) ^ 3 = (10 + d) ^ 3 + 3 * (10 + d) ^ 2 + 3 * (10 + d) + 1 by ring]
    calc (10 + (d + 1)) ^ 3 = (10 + d + 1) ^ 3 := by ring
      _ ≤ 2 * (10 + d) ^ 3 := hcube
      _ ≤ 2 * 2 ^ (10 + d) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (10 + (d + 1)) := by rw [← Nat.add_assoc, Nat.pow_succ']

/-- Existence of valid step-decay schedule parameters `n, K, T` and `C ∈ [2, 4]` for any positive
strong convexity `μ`, condition number `κ ≥ 4`, smoothness `L = κ * μ`, and horizon threshold
`T₀`. -/
theorem exists_stepDecay_scheduler {μ κ L : ℝ} (hμ : 0 < μ) (hκ : 4 ≤ κ) (hL : L = κ * μ)
    (T₀ : ℕ) :
    0 < L ∧
      ∃ (n K T : ℕ) (C : ℝ),
        T₀ ≤ T ∧ 1 ≤ n ∧ 1 ≤ K ∧ T = n * K ∧ C ∈ Set.Icc (2 : ℝ) 4 ∧
        (1 < C ∧ C ≤ (T : ℝ) * Real.sqrt κ) ∧
        (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ) ∧
        2 * C * Real.sqrt κ ≤
          (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
            Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)) := by
  refine ⟨by rw [hL]; positivity, ?_⟩
  set S : ℕ := Nat.ceil (Real.sqrt κ) + 1 with hS_def
  set m : ℕ := max (max T₀ 20) (5000 * S) with hm_def
  have hm20 : 20 ≤ m := le_trans (le_max_right T₀ 20) (le_max_left _ _)
  have hmT0 : T₀ ≤ m := le_trans (le_max_left T₀ 20) (le_max_left _ _)
  have hmS : 5000 * S ≤ m := le_max_right _ _
  have hS_gt : Real.sqrt κ < (S : ℝ) := by
    rw [hS_def]; push_cast; linarith [Nat.le_ceil (Real.sqrt κ)]
  have hsqrt2 : 2 ≤ Real.sqrt κ := two_le_sqrt_of_four_le hκ
  have hS_ge1 : 1 ≤ S := by rw [hS_def]; omega
  set K : ℕ := 2 ^ m with hK_def
  set T : ℕ := m * K with hT_def
  have hK1 : 1 ≤ K := by rw [hK_def]; exact Nat.one_le_pow m 2 (by omega)
  have hm1 : 1 ≤ m := by omega
  have hT_ge_T0 : T₀ ≤ T := by rw [hT_def]; exact le_trans hmT0 (Nat.le_mul_of_pos_right m hK1)
  have hm_real : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm20
  have hT_pos : 0 < (T : ℝ) := by exact_mod_cast (by rw [hT_def]; exact Nat.mul_pos hm1 hK1 : 0 < T)
  have hTr : (T : ℝ) = (m : ℝ) * (2 : ℝ) ^ m := by rw [hT_def, hK_def]; push_cast; rfl
  set C : ℝ := ((T : ℝ) * Real.sqrt κ) ^ ((1 : ℝ) / (m : ℝ)) with hC_def
  have hprod_pos : 0 < (T : ℝ) * Real.sqrt κ := mul_pos hT_pos (by linarith)
  have hCm : C ^ m = (T : ℝ) * Real.sqrt κ := by
    rw [hC_def, ← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le,
      one_div_mul_cancel (by linarith : (m : ℝ) ≠ 0), Real.rpow_one]
  have hC_pos : 0 < C := by rw [hC_def]; exact Real.rpow_pos_of_pos hprod_pos _
  have h2m_lt : (2 : ℝ) ^ m < C ^ m := by
    rw [hCm, hTr]
    have h1 : (1 : ℝ) < (m : ℝ) * Real.sqrt κ := by nlinarith
    calc (2 : ℝ) ^ m = 1 * (2 : ℝ) ^ m := (one_mul _).symm
      _ < ((m : ℝ) * Real.sqrt κ) * (2 : ℝ) ^ m :=
          mul_lt_mul_of_pos_right h1 (pow_pos (by norm_num) m)
      _ = (m : ℝ) * (2 : ℝ) ^ m * Real.sqrt κ := by ring
  have hC_gt2 : 2 < C := by
    by_contra hle
    exact not_le_of_gt h2m_lt (pow_le_pow_left₀ hC_pos.le (not_lt.mp hle) m)
  have h2_pow_m : m ^ 3 ≤ 2 ^ m := two_pow_ge_cube m (by omega)
  have hm_sqrt_le : (m : ℝ) * Real.sqrt κ ≤ (2 : ℝ) ^ m := by
    have hm_S : m * S ≤ m ^ 3 := by
      have hSm : S ≤ m := le_trans (Nat.le_mul_of_pos_left S (by omega : 0 < 5000)) hmS
      calc m * S ≤ m * m := Nat.mul_le_mul_left m hSm
        _ ≤ m * m * m := Nat.le_mul_of_pos_right (m * m) hm1
        _ = m ^ 3 := by ring
    have hreal : (m : ℝ) * (S : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast le_trans hm_S h2_pow_m
    exact (mul_le_mul_of_nonneg_left hS_gt.le (Nat.cast_nonneg m)).trans hreal
  have hCm_le_4m : C ^ m ≤ (4 : ℝ) ^ m := by
    rw [hCm, hTr]
    calc (m : ℝ) * (2 : ℝ) ^ m * Real.sqrt κ
        = ((m : ℝ) * Real.sqrt κ) * (2 : ℝ) ^ m := by ring
      _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hm_sqrt_le (by positivity)
      _ = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have hC_le4 : C ≤ 4 := by
    by_contra hgt
    exact not_lt_of_ge hCm_le_4m (pow_lt_pow_left₀ (not_le.mp hgt) (by norm_num) (by omega))
  have hC1 : 1 < C := by linarith
  have hCT : C ≤ (T : ℝ) * Real.sqrt κ := by
    rw [← hCm]; simpa using pow_le_pow_right₀ hC1.le hm1
  have hlogb_eq : Real.logb C ((T : ℝ) * Real.sqrt κ) = (m : ℝ) := by
    rw [← hCm, Real.logb, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos hC1).ne']
  have hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ) := by
    rw [hlogb_eq]
    have hTrK : (T : ℝ) = (m : ℝ) * (K : ℝ) := by rw [hT_def]; push_cast; rfl
    rw [hTrK, mul_div_cancel_left₀ _ (by linarith)]
  have hlog2_lt1 : Real.log 2 < 1 := by
    have he2 : (2 : ℝ) < Real.exp 1 := by
      have h12 := Real.add_one_le_exp (1 / 2 : ℝ)
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) he2
  have hm_le_2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    have hm_cube : m ≤ m ^ 3 := by
      rw [show m ^ 3 = m * m ^ 2 by ring]
      exact Nat.le_mul_of_pos_right m (Nat.pow_pos hm1)
    exact_mod_cast le_trans hm_cube h2_pow_m
  have hT_le_4m : (T : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
    rw [hTr, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
      show (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← mul_pow]; norm_num]
    exact mul_le_mul_of_nonneg_right hm_le_2m (by positivity)
  have hL1_le : Real.log (2 ^ 14 * (T : ℝ) ^ 8) ≤ 17 * (m : ℝ) := by
    have harg : 2 ^ 14 * (T : ℝ) ^ 8 ≤ (2 : ℝ) ^ (17 * m) := by
      have h8 : (T : ℝ) ^ 8 ≤ ((2 : ℝ) ^ (2 * m)) ^ 8 := pow_le_pow_left₀ hT_pos.le hT_le_4m 8
      rw [← pow_mul] at h8
      have h14 : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      calc 2 ^ 14 * (T : ℝ) ^ 8 ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * m * 8) :=
            mul_le_mul h14 h8 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (17 * m) := by rw [← pow_add]; congr 1; ring
    calc Real.log (2 ^ 14 * (T : ℝ) ^ 8)
        ≤ Real.log ((2 : ℝ) ^ (17 * m)) := Real.log_le_log (by positivity) harg
      _ = (17 * m : ℕ) * Real.log 2 := Real.log_pow 2 (17 * m)
      _ ≤ 17 * (m : ℝ) := by push_cast; exact mul_le_of_le_one_right (by positivity) hlog2_lt1.le
  have hL2_le : Real.log (2 ^ 6 * (T : ℝ) ^ 4) ≤ 9 * (m : ℝ) := by
    have harg : 2 ^ 6 * (T : ℝ) ^ 4 ≤ (2 : ℝ) ^ (9 * m) := by
      have h4 : (T : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (2 * m)) ^ 4 := pow_le_pow_left₀ hT_pos.le hT_le_4m 4
      rw [← pow_mul] at h4
      have h6 : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      calc 2 ^ 6 * (T : ℝ) ^ 4 ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * m * 4) :=
            mul_le_mul h6 h4 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (9 * m) := by rw [← pow_add]; congr 1; ring
    calc Real.log (2 ^ 6 * (T : ℝ) ^ 4)
        ≤ Real.log ((2 : ℝ) ^ (9 * m)) := Real.log_le_log (by positivity) harg
      _ = (9 * m : ℕ) * Real.log 2 := Real.log_pow 2 (9 * m)
      _ ≤ 9 * (m : ℝ) := by push_cast; exact mul_le_of_le_one_right (by positivity) hlog2_lt1.le
  have hL3_le : Real.logb C ((T : ℝ) ^ 2) ≤ 4 * (m : ℝ) := by
    have harg : (T : ℝ) ^ 2 ≤ C ^ (4 * m) := by
      calc (T : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (2 * m)) ^ 2 := pow_le_pow_left₀ hT_pos.le hT_le_4m 2
        _ = (2 : ℝ) ^ (4 * m) := by rw [← pow_mul]; congr 1; ring
        _ ≤ C ^ (4 * m) := pow_le_pow_left₀ (by norm_num) hC_gt2.le (4 * m)
    rw [Real.logb, div_le_iff₀ (Real.log_pos hC1)]
    calc Real.log ((T : ℝ) ^ 2) ≤ Real.log (C ^ (4 * m)) := Real.log_le_log (by positivity) harg
      _ = 4 * (m : ℝ) * Real.log C := by rw [Real.log_pow]; push_cast; ring
  have hT2 : 2 ≤ T := by
    rw [hT_def]; exact le_trans (by omega : 2 ≤ m) (Nat.le_mul_of_pos_right m hK1)
  have hL1_pos : 0 < Real.log (2 ^ 14 * (T : ℝ) ^ 8) :=
    lt_trans (by norm_num) (log_2_14_T_8_ge hT2)
  have hL2_pos : 0 < Real.log (2 ^ 6 * (T : ℝ) ^ 4) :=
    lt_trans (by norm_num) (log_2_6_T_4_ge hT2)
  have hL3_pos : 0 < Real.logb C ((T : ℝ) ^ 2) := by
    rw [Real.logb]
    have hTr2 : (1 : ℝ) < (T : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
      nlinarith
    exact div_pos (Real.log_pos hTr2) (Real.log_pos hC1)
  have hden_le : Real.log (2 ^ 14 * (T : ℝ) ^ 8) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) *
      Real.logb C ((T : ℝ) ^ 2) ≤ 612 * (m : ℝ) ^ 3 := by
    have h12 := mul_le_mul hL1_le hL2_le hL2_pos.le (by positivity)
    calc Real.log (2 ^ 14 * (T : ℝ) ^ 8) * Real.log (2 ^ 6 * (T : ℝ) ^ 4) *
          Real.logb C ((T : ℝ) ^ 2)
        ≤ ((17 * (m : ℝ)) * (9 * (m : ℝ))) * (4 * (m : ℝ)) :=
          mul_le_mul h12 hL3_le hL3_pos.le (by positivity)
      _ = 612 * (m : ℝ) ^ 3 := by ring
  have hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)) := by
    rw [le_div_iff₀ (mul_pos (mul_pos hL1_pos hL2_pos) hL3_pos)]
    have h2C_sqrt : 2 * C * Real.sqrt κ ≤ 8 * (S : ℝ) := by
      calc 2 * C * Real.sqrt κ ≤ 2 * 4 * (S : ℝ) :=
            mul_le_mul (by linarith) hS_gt.le (by linarith) (by norm_num)
        _ = 8 * (S : ℝ) := by ring
    have hm3_le_2m : (m : ℝ) ^ 3 ≤ (2 : ℝ) ^ m := by exact_mod_cast h2_pow_m
    have h4896 : 8 * (S : ℝ) * 612 ≤ (m : ℝ) := by
      have hnat : 4896 * S ≤ m := le_trans (Nat.mul_le_mul_right S (by norm_num : 4896 ≤ 5000)) hmS
      have hr : (4896 : ℝ) * (S : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
      linarith
    calc 2 * C * Real.sqrt κ * (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
            Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2))
        ≤ (8 * (S : ℝ)) * (612 * (m : ℝ) ^ 3) :=
          mul_le_mul h2C_sqrt hden_le (by positivity) (by positivity)
      _ = (8 * (S : ℝ) * 612) * (m : ℝ) ^ 3 := by ring
      _ ≤ (m : ℝ) * (2 : ℝ) ^ m := mul_le_mul h4896 hm3_le_2m (by positivity) (by positivity)
      _ = (T : ℝ) := hTr.symm
  exact ⟨m, K, T, C, hT_ge_T0, hm1, hK1, hT_def, ⟨hC_gt2.le, hC_le4⟩, ⟨hC1, hCT⟩, hK_eq, hT_req⟩

/-! ### 2. Final-Stage Discriminant Lower Bound -/

/-- Momentum parameter identities for `β = (1 - 1 / √κ) ^ 2` with `κ ≥ 4`:
`β ∈ [1 / 4, 1)`, `√β = 1 - 1 / √κ`, and `(1 - √β) ^ 2 = 1 / κ`. -/
theorem stepDecay_beta_props {κ β : ℝ} (hκ : 4 ≤ κ) (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2) :
    β ∈ Set.Ico (1 / 4 : ℝ) 1 ∧ Real.sqrt β = 1 - 1 / Real.sqrt κ ∧
      (1 - Real.sqrt β) ^ 2 = 1 / κ := by
  have hsqrt2 : 2 ≤ Real.sqrt κ := two_le_sqrt_of_four_le hκ
  have hsqrt_pos : 0 < Real.sqrt κ := by linarith
  have hinv_le : 1 / Real.sqrt κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hsqrt2
  have hinv_pos : 0 < 1 / Real.sqrt κ := one_div_pos.mpr hsqrt_pos
  have hsqrt_β : Real.sqrt β = 1 - 1 / Real.sqrt κ := by rw [hβ, Real.sqrt_sq (by linarith)]
  have h1s : (1 - Real.sqrt β) ^ 2 = 1 / κ := by
    rw [hsqrt_β, show 1 - (1 - 1 / Real.sqrt κ) = 1 / Real.sqrt κ by ring, div_pow, one_pow,
      Real.sq_sqrt (by linarith)]
  exact ⟨⟨by rw [hβ]; nlinarith, by rw [hβ]; nlinarith⟩, hsqrt_β, h1s⟩

/-- Final-stage stepsize product bound `stepDecayStageLr L C n * lam ≤ (3 / 4) * (1 - √β) ^ 2`. -/
theorem stepDecay_final_stageLr_mul_le {L μ κ C β lam : ℝ} {n K T : ℕ}
    (hμ : 0 < μ) (hκ_def : κ = L / μ) (hκ : 4 ≤ κ)
    (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ) (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hlam : lam ∈ Set.Icc μ L) :
    stepDecayStageLr L C n * lam ≤ (3 / 4 : ℝ) * (1 - Real.sqrt β) ^ 2 := by
  have hL_eq : L = κ * μ := by rw [hκ_def, div_mul_cancel₀ _ hμ.ne']
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  have hstage_nn : 0 ≤ stepDecayStageLr L C n := by
    rw [stepDecayStageLr_def]; have : 0 < C := by linarith
    positivity
  have h1s := (stepDecay_beta_props hκ hβ).2.2
  calc stepDecayStageLr L C n * lam
      ≤ stepDecayStageLr L C n * L := mul_le_mul_of_nonneg_left hlam.2 hstage_nn
    _ ≤ 3 / (4 * κ) := stepDecay_final_stageLr_mul_L_le hL_pos hκ hC1 hCT hT_eq hK_eq hT_req
    _ = (3 / 4 : ℝ) * (1 - Real.sqrt β) ^ 2 := by rw [h1s]; ring

/-- Strict positivity of the final-stage discriminant `(1 + β - η'_n * lam) ^ 2 - 4 * β`. -/
theorem stepDecay_final_discriminant_pos {L μ κ C β lam : ℝ} {n K T : ℕ}
    (hμ : 0 < μ) (hκ_def : κ = L / μ) (hκ : 4 ≤ κ)
    (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ) (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hlam : lam ∈ Set.Icc μ L) :
    0 < (1 + β - stepDecayStageLr L C n * lam) ^ 2 - 4 * β := by
  rcases stepDecay_beta_props hκ hβ with ⟨hβ_mem, _, h1s⟩
  have hle := stepDecay_final_stageLr_mul_le hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam
  have h1s_pos : 0 < (1 - Real.sqrt β) ^ 2 := by rw [h1s]; positivity
  have hfac1 : (1 / 4 : ℝ) * (1 - Real.sqrt β) ^ 2 ≤
      (1 - Real.sqrt β) ^ 2 - stepDecayStageLr L C n * lam := by linarith
  have hfac2 : 1 ≤ (1 + Real.sqrt β) ^ 2 - stepDecayStageLr L C n * lam := by
    have hs : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
    have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt (by linarith [hβ_mem.1])
    have h1s_le : (1 - Real.sqrt β) ^ 2 ≤ 1 / 4 := by
      rw [h1s]; exact one_div_le_one_div_of_le (by norm_num) hκ
    nlinarith
  rw [← momentumDiscriminant_def, momentumDiscriminant_eq_mul (by linarith [hβ_mem.1])]
  exact mul_pos (by linarith) (by linarith)

/-- Final-stage square-root discriminant lower bound
`(1 / 2) * (1 / √κ) ≤ √((1 + β - η'_n * lam) ^ 2 - 4 * β)`. -/
theorem stepDecay_final_sqrt_discriminant_ge {L μ κ C β lam : ℝ} {n K T : ℕ}
    (hμ : 0 < μ) (hκ_def : κ = L / μ) (hκ : 4 ≤ κ)
    (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ) (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hlam : lam ∈ Set.Icc μ L) :
    (1 / 2 : ℝ) * (1 / Real.sqrt κ) ≤
      Real.sqrt ((1 + β - stepDecayStageLr L C n * lam) ^ 2 - 4 * β) := by
  rcases stepDecay_beta_props hκ hβ with ⟨hβ_mem, _, h1s⟩
  have hle := stepDecay_final_stageLr_mul_le hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam
  have h1s_pos : 0 < 1 / κ := by positivity
  have hfac1 : (1 / 4 : ℝ) * (1 / κ) ≤
      (1 - Real.sqrt β) ^ 2 - stepDecayStageLr L C n * lam := by linarith
  have hfac2 : 1 ≤ (1 + Real.sqrt β) ^ 2 - stepDecayStageLr L C n * lam := by
    have hs : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
    have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt (by linarith [hβ_mem.1])
    have h1s_le : (1 - Real.sqrt β) ^ 2 ≤ 1 / 4 := by
      rw [h1s]; exact one_div_le_one_div_of_le (by norm_num) hκ
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  rw [Real.le_sqrt (by positivity)
    (stepDecay_final_discriminant_pos hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam).le,
    ← momentumDiscriminant_def, momentumDiscriminant_eq_mul (by linarith [hβ_mem.1])]
  have hlhs_sq : ((1 / 2 : ℝ) * (1 / Real.sqrt κ)) ^ 2 = (1 / 4 : ℝ) * (1 / κ) * 1 := by
    rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by linarith)]; ring
  rw [hlhs_sq]
  exact mul_le_mul hfac1 hfac2 zero_le_one (by linarith)

/-- Squared inverse-square-root discriminant upper bound at `T - 1`:
`(8 / √|(1 + β - stepDecayLr L C K (T - 1) * lam) ^ 2 - 4 * β|) ^ 2 ≤ 256 * κ`. -/
theorem stepDecay_final_inv_sqrt_discriminant_sq_le {L μ κ C β lam : ℝ} {n K T : ℕ}
    (hμ : 0 < μ) (hκ_def : κ = L / μ) (hκ : 4 ≤ κ)
    (hβ : β = (1 - 1 / Real.sqrt κ) ^ 2)
    (hC1 : 1 < C) (hCT : C ≤ (T : ℝ) * Real.sqrt κ) (hT_eq : T = n * K)
    (hK_eq : (K : ℝ) = (T : ℝ) / Real.logb C ((T : ℝ) * Real.sqrt κ))
    (hT_req : 2 * C * Real.sqrt κ ≤
      (T : ℝ) / (Real.log (2 ^ 14 * (T : ℝ) ^ 8) *
        Real.log (2 ^ 6 * (T : ℝ) ^ 4) * Real.logb C ((T : ℝ) ^ 2)))
    (hlam : lam ∈ Set.Icc μ L) :
    (8 / Real.sqrt |(1 + β - stepDecayLr L C K (T - 1) * lam) ^ 2 - 4 * β|) ^ 2 ≤ 256 * κ := by
  rcases stepDecay_one_le_stages_and_length hκ hC1 hT_eq hK_eq hT_req with ⟨_, hK1, hn1⟩
  have hTm1 : stepDecayLr L C K (T - 1) = stepDecayStageLr L C n := by
    rw [stepDecayLr_def]
    have hidx : T - 1 = K * (n - 1) + (K - 1) := by
      have h1 : n * K = K * (n - 1) + K :=
        calc n * K = (n - 1 + 1) * K := by rw [Nat.sub_add_cancel hn1]
          _ = K * (n - 1) + K := by ring
      omega
    rw [hidx]
    exact multistageLr_stage hn1 (by omega)
  rw [hTm1]
  have hΔ_pos := stepDecay_final_discriminant_pos hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam
  rw [abs_of_pos hΔ_pos, div_pow, Real.sq_sqrt hΔ_pos.le]
  have hge := stepDecay_final_sqrt_discriminant_ge hμ hκ_def hκ hβ hC1 hCT hT_eq hK_eq hT_req hlam
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  have hsq_ge : (1 / (4 * κ) : ℝ) ≤ (1 + β - stepDecayStageLr L C n * lam) ^ 2 - 4 * β := by
    have h1 := pow_le_pow_left₀ (by positivity) hge 2
    have hlhs : ((1 / 2 : ℝ) * (1 / Real.sqrt κ)) ^ 2 = 1 / (4 * κ) := by
      rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by linarith)]; ring
    rwa [hlhs, Real.sq_sqrt hΔ_pos.le] at h1
  rw [div_le_iff₀ hΔ_pos]
  calc (8 : ℝ) ^ 2 = 256 * κ * (1 / (4 * κ)) := by field_simp [show κ ≠ 0 by linarith]; ring
    _ ≤ 256 * κ * ((1 + β - stepDecayStageLr L C n * lam) ^ 2 - 4 * β) :=
        mul_le_mul_of_nonneg_left hsq_ge (by positivity)

end Papers.arxiv_2312_14567
