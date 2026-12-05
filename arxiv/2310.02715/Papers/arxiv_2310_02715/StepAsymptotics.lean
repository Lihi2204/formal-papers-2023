module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Davydov, Stefano Marcugini,
   Fernanda Pambianco, "Further results on covering codes with radius R and codimension tR + 1",
   arXiv:2310.02715 (v1), https://arxiv.org/abs/2310.02715. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02715.ConstantBounds
public import Papers.arxiv_2310_02715.StepEstimates

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step-Count Asymptotics and Feasibility Thresholds for Construction B

This module formalizes the asymptotic limit formulas and feasibility estimates for the step-count
functions `stepCount` and `optStepCount` from Subsection 3.2 (Eqs. (3.16)–(3.19)) of Davydov,
Marcugini, and Pambianco (`arXiv:2310.02715v1`) under standard Lean axioms:

1. **Step counts and basic bounds**: `stepCount`, `optStepCount`, `optStepCount_eq_stepCount`,
   `stepCount_lower_upper`, and `stepCount_lt_add_two`.
2. **Asymptotic limits (Eqs. (3.17)–(3.18))**: `tendsto_dMinus_sub`, `tendsto_dPlus`, and the
   repaired Eq. (3.2) correction-sum limit `tendsto_repaired_correction_sum`.
3. **Large-`q` feasibility thresholds**: `eventually_stepCount_feasible` proving that
   `stepCount k R q * R < q + 1`, `bCount R (stepCount k R q) 1 ≤ q + 1`, and
   `bCount R (stepCount k R q) R + q < (q^R - 1) / (q^(R - 2) - 1)` for all sufficiently
   large `q`.

## Main declarations

* `Papers.arxiv_2310_02715.stepCount`, `Papers.arxiv_2310_02715.optStepCount`,
  `Papers.arxiv_2310_02715.optStepCount_eq_stepCount`,
  `Papers.arxiv_2310_02715.stepCount_lower_upper`,
  `Papers.arxiv_2310_02715.stepCount_lt_add_two`.
* `Papers.arxiv_2310_02715.tendsto_dMinus_sub`, `Papers.arxiv_2310_02715.tendsto_dPlus`,
  `Papers.arxiv_2310_02715.tendsto_repaired_correction_sum`.
* `Papers.arxiv_2310_02715.eventually_stepCount_feasible`.

## Source correspondence

* `main.tex` (`arXiv:2310.02715v1`, Section 3.2, lines 743–784):
  * Lines 743–757: `stepCount`,
    `optStepCount`, `tendsto_dMinus_sub`, `tendsto_dPlus`.
  * Lines 765–778 (`\label{lem42:w>=}` proof): `eventually_stepCount_feasible`.

## Formalization notes

* Eq. (3.2) omits up to `bCount R w 1 * theta (R - 3) q` forbidden points per step;
  `tendsto_repaired_correction_sum` verifies that the resulting cumulative correction vanishes as
  `q → ∞`.
-/

public section

namespace Papers.arxiv_2310_02715

open Finset Function Set

/-! ### 1. Step-count definitions and ceiling inequalities -/

/-- Step-count function `⌈(k * q * log q)^(1 / R)⌉ + 1`. -/
noncomputable def stepCount (k : ℝ) (R q : ℕ) : ℕ :=
  Nat.ceil ((k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ))) + 1

/-- Definitional unfolding of `stepCount`. -/
theorem stepCount_def (k : ℝ) (R q : ℕ) :
    stepCount k R q = Nat.ceil ((k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ))) + 1 := by
  rfl

/-- Optimal asymptotic step-count function `⌈cNew R * (q * log q)^(1 / R)⌉ + 1`. -/
noncomputable def optStepCount (R q : ℕ) : ℕ :=
  Nat.ceil (cNew R * ((q : ℝ) * Real.log q) ^ (1 / (R : ℝ))) + 1

/-- Definitional unfolding of `optStepCount`. -/
theorem optStepCount_def (R q : ℕ) :
    optStepCount R q = Nat.ceil (cNew R * ((q : ℝ) * Real.log q) ^ (1 / (R : ℝ))) + 1 := by
  rfl

/-- Equivalence between `optStepCount R q` and `stepCount (R! / R^(R - 2)) R q` for `2 ≤ q`. -/
theorem optStepCount_eq_stepCount {R q : ℕ} (hR : 1 ≤ R) (hq : 2 ≤ q) :
    optStepCount R q = stepCount ((R.factorial : ℝ) / (R : ℝ) ^ (R - 2)) R q := by
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) * Real.log q := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    exact mul_nonneg (by positivity) (Real.log_nonneg hq1)
  have hfac_nonneg : (0 : ℝ) ≤ (R.factorial : ℝ) / (R : ℝ) ^ (R - 2) := by positivity
  rw [optStepCount_def, stepCount_def, cNew_def, mul_assoc, Real.mul_rpow hfac_nonneg hq_nonneg]

/-- Two-sided ceiling bounds on `stepCount k R q - 1` when `0 < k` and `2 ≤ q`:
`(k * q * log q)^(1 / R) ≤ stepCount k R q - 1 < (k * q * log q)^(1 / R) + 1`. -/
theorem stepCount_lower_upper {k : ℝ} (hk : 0 < k) {R q : ℕ} (hq : 2 ≤ q) :
    (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) ≤ ((stepCount k R q - 1 : ℕ) : ℝ) ∧
      ((stepCount k R q - 1 : ℕ) : ℝ) < (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) + 1 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have harg_nonneg : 0 ≤ k * (q : ℝ) * Real.log q :=
    mul_nonneg (mul_nonneg hk.le (by positivity)) (Real.log_nonneg hq1)
  have hrpow_nonneg : 0 ≤ (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) :=
    Real.rpow_nonneg harg_nonneg _
  rw [stepCount_def, Nat.add_sub_cancel]
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hrpow_nonneg⟩

/-- Strict upper bound `(stepCount k R q : ℝ) < (k * q * log q)^(1 / R) + 2` for `0 < k`,
`2 ≤ q`. -/
theorem stepCount_lt_add_two {k : ℝ} (hk : 0 < k) {R q : ℕ} (hq : 2 ≤ q) :
    (stepCount k R q : ℝ) < (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) + 2 := by
  have hhi := (stepCount_lower_upper hk (R := R) hq).2
  have hceil : ((stepCount k R q - 1 : ℕ) : ℝ) + 1 = (stepCount k R q : ℝ) := by
    rw [stepCount_def, Nat.add_sub_cancel]; push_cast; ring
  linarith

private lemma stepCount_le_three_mul {k : ℝ} (hk : 0 < k) {R q : ℕ} (hq : 2 ≤ q)
    (hbase1 : 1 ≤ (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ))) :
    (stepCount k R q : ℝ) ≤ 3 * (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) := by
  have hlt := stepCount_lt_add_two hk (R := R) hq
  linarith

/-! ### 2. Asymptotic limits (3.17)–(3.18) and feasibility thresholds -/

private lemma tendsto_mul_log_atTop :
    Filter.Tendsto (fun q : ℕ ↦ (q : ℝ) * Real.log q) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun q : ℕ ↦ Real.log (q : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp h1
  exact Filter.Tendsto.atTop_mul_atTop₀ h1 h2

private lemma tendsto_rpow_log_mul_atTop {k α : ℝ} (hk : 0 < k) (hα : 0 < α) :
    Filter.Tendsto (fun q : ℕ ↦ (k * (q : ℝ) * Real.log q) ^ α) Filter.atTop Filter.atTop := by
  refine (tendsto_rpow_atTop hα).comp ?_
  have hk_mul : Filter.Tendsto (fun q : ℕ ↦ k * ((q : ℝ) * Real.log q))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hk tendsto_mul_log_atTop
  simpa [mul_assoc] using hk_mul

private lemma tendsto_log_rpow_div_rpow_nat (r s : ℝ) (hs : 0 < s) :
    Filter.Tendsto (fun q : ℕ ↦ Real.log (q : ℝ) ^ r / (q : ℝ) ^ s) Filter.atTop (nhds 0) :=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_q_log_pow_div_q {k : ℝ} (hk : 0 < k) {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p < 1) :
    Filter.Tendsto (fun q : ℕ ↦ (k * (q : ℝ) * Real.log q) ^ p / (q : ℝ))
      Filter.atTop (nhds 0) := by
  have hdelta : 0 < 1 - p := by linarith
  have hlog : Filter.Tendsto
      (fun q : ℕ ↦ (k ^ p) * (Real.log (q : ℝ) ^ p / (q : ℝ) ^ (1 - p)))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_log_rpow_div_rpow_nat p (1 - p) hdelta).const_mul (k ^ p)
    rwa [mul_zero] at h
  refine hlog.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with q hq
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  rw [mul_assoc, Real.mul_rpow hk.le (mul_nonneg hq_pos.le hlog_pos.le),
    Real.mul_rpow hq_pos.le hlog_pos.le]
  have hqpow : (q : ℝ) ^ p / (q : ℝ) = ((q : ℝ) ^ (1 - p))⁻¹ := by
    have hr1 : (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    conv_lhs => rhs; rw [hr1]
    rw [← Real.rpow_sub hq_pos, ← Real.rpow_neg hq_pos.le, neg_sub]
  calc
    k ^ p * (Real.log (q : ℝ) ^ p / (q : ℝ) ^ (1 - p))
        = k ^ p * (Real.log (q : ℝ) ^ p * ((q : ℝ) ^ (1 - p))⁻¹) := by rw [div_eq_mul_inv]
    _ = k ^ p * (Real.log (q : ℝ) ^ p * ((q : ℝ) ^ p / (q : ℝ))) := by rw [← hqpow]
    _ = k ^ p * ((q : ℝ) ^ p * Real.log (q : ℝ) ^ p) / (q : ℝ) := by ring

private lemma eventually_one_le_stepCount_base {k : ℝ} (hk : 0 < k) (R : ℕ) (hR : 1 ≤ R) :
    ∀ᶠ q : ℕ in Filter.atTop, 1 ≤ (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) :=
  (tendsto_rpow_log_mul_atTop hk (α := 1 / (R : ℝ)) (by positivity)).eventually_ge_atTop 1

private lemma tendsto_stepCount_sub_one_pow_div {k : ℝ} (hk : 0 < k) {R j : ℕ}
    (hR : 3 ≤ R) (hj : 1 ≤ j) (hjR : j ≤ R) :
    Filter.Tendsto
      (fun q : ℕ ↦ ((stepCount k R q - 1 : ℕ) : ℝ) ^ (R - j) / ((q : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hp_nonneg : (0 : ℝ) ≤ ((R - j : ℕ) : ℝ) / (R : ℝ) := by positivity
  have hp_lt : ((R - j : ℕ) : ℝ) / (R : ℝ) < 1 := by
    rw [div_lt_one hR_pos]
    exact_mod_cast (by omega : R - j < R)
  have hmaj : Filter.Tendsto
      (fun q : ℕ ↦
        (2 : ℝ) ^ (R - j) *
          ((k * (q : ℝ) * Real.log q) ^ (((R - j : ℕ) : ℝ) / (R : ℝ)) / (q : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_q_log_pow_div_q hk hp_nonneg hp_lt).const_mul ((2 : ℝ) ^ (R - j))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with q hq; positivity
  · filter_upwards [Filter.eventually_ge_atTop 2, eventually_one_le_stepCount_base hk R (by omega)]
      with q hq2 hbase1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have harg_nonneg : 0 ≤ k * (q : ℝ) * Real.log q :=
      mul_nonneg (mul_nonneg hk.le (by positivity)) (Real.log_nonneg hq1)
    obtain ⟨_, hhi⟩ := stepCount_lower_upper hk (R := R) hq2
    have hbase_le : ((stepCount k R q - 1 : ℕ) : ℝ) ≤
        2 * (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) := by linarith
    have hpow_le : ((stepCount k R q - 1 : ℕ) : ℝ) ^ (R - j) ≤
        (2 : ℝ) ^ (R - j) * (k * (q : ℝ) * Real.log q) ^ (((R - j : ℕ) : ℝ) / (R : ℝ)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase_le (R - j)
      rw [mul_pow, ← Real.rpow_natCast ((k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ))),
        ← Real.rpow_mul harg_nonneg] at h1
      rwa [show (1 / (R : ℝ)) * ((R - j : ℕ) : ℝ) = ((R - j : ℕ) : ℝ) / (R : ℝ) by ring] at h1
    calc
      ((stepCount k R q - 1 : ℕ) : ℝ) ^ (R - j) / ((q : ℝ) + 1)
          ≤ ((stepCount k R q - 1 : ℕ) : ℝ) ^ (R - j) / (q : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hq_pos (by linarith)
      _ ≤ (2 : ℝ) ^ (R - j) *
            (k * (q : ℝ) * Real.log q) ^ (((R - j : ℕ) : ℝ) / (R : ℝ)) / (q : ℝ) :=
        div_le_div_of_nonneg_right hpow_le hq_pos.le
      _ = (2 : ℝ) ^ (R - j) *
            ((k * (q : ℝ) * Real.log q) ^ (((R - j : ℕ) : ℝ) / (R : ℝ)) / (q : ℝ)) := by ring

private lemma tendsto_stepCount_sub_one_top_sub {k : ℝ} (hk : 0 < k) {R : ℕ} (hR : 3 ≤ R) :
    Filter.Tendsto
      (fun q : ℕ ↦
        (((stepCount k R q - 1 : ℕ) : ℝ) ^ R - k * (q : ℝ) * Real.log q) /
          ((R : ℝ) * ((q : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have h1 : Filter.Tendsto
      (fun q : ℕ ↦ ((stepCount k R q - 1 : ℕ) : ℝ) ^ (R - 1) / ((q : ℝ) + 1))
      Filter.atTop (nhds 0) := tendsto_stepCount_sub_one_pow_div hk hR le_rfl (by omega)
  have hmaj : Filter.Tendsto
      (fun q : ℕ ↦ (2 : ℝ) ^ R * (((stepCount k R q - 1 : ℕ) : ℝ) ^ (R - 1) / ((q : ℝ) + 1)))
      Filter.atTop (nhds 0) := by simpa using h1.const_mul ((2 : ℝ) ^ R)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with q hq2
    obtain ⟨hlo, _⟩ := stepCount_lower_upper hk (R := R) hq2
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have harg_nonneg : 0 ≤ k * (q : ℝ) * Real.log q :=
      mul_nonneg (mul_nonneg hk.le (by positivity)) (Real.log_nonneg hq1)
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg harg_nonneg _) hlo R
    rw [← Real.rpow_natCast ((k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ))),
      ← Real.rpow_mul harg_nonneg, one_div_mul_cancel hR_pos.ne', Real.rpow_one] at hpow
    exact div_nonneg (sub_nonneg.mpr hpow) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 2, eventually_one_le_stepCount_base hk R (by omega)]
      with q hq2 hbase1
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have harg_nonneg : 0 ≤ k * (q : ℝ) * Real.log q :=
      mul_nonneg (mul_nonneg hk.le (by positivity)) (Real.log_nonneg hq1)
    obtain ⟨hlo, hhi⟩ := stepCount_lower_upper hk (R := R) hq2
    set a : ℝ := (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ))
    set b : ℝ := ((stepCount k R q - 1 : ℕ) : ℝ)
    have haR : a ^ R = k * (q : ℝ) * Real.log q := by
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul harg_nonneg, one_div_mul_cancel hR_pos.ne',
        Real.rpow_one]
    have hbmvt : b ^ R - a ^ R ≤ (R : ℝ) * b ^ (R - 1) * (b - a) := by
      have hgeom := geom_sum₂_mul b a R
      have hsum_le : ∑ i ∈ Finset.range R, b ^ i * a ^ (R - 1 - i) ≤ (R : ℝ) * b ^ (R - 1) := by
        calc
          ∑ i ∈ Finset.range R, b ^ i * a ^ (R - 1 - i)
              ≤ ∑ _i ∈ Finset.range R, b ^ (R - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiR : i ≤ R - 1 := by have := Finset.mem_range.mp hi; omega
            have hbi := pow_le_pow_left₀ (by positivity) hlo (R - 1 - i)
            calc
              b ^ i * a ^ (R - 1 - i) ≤ b ^ i * b ^ (R - 1 - i) :=
                mul_le_mul_of_nonneg_left hbi (by positivity)
              _ = b ^ (i + (R - 1 - i)) := (pow_add b _ _).symm
              _ = b ^ (R - 1) := by congr 1; omega
          _ = (R : ℝ) * b ^ (R - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnonneg : 0 ≤ b - a := sub_nonneg.mpr hlo
      have hmul := mul_le_mul_of_nonneg_right hsum_le hnonneg
      have heq_geom :
          (∑ i ∈ Finset.range R, b ^ i * a ^ (R - 1 - i)) * (b - a) = b ^ R - a ^ R := by
        simpa [mul_comm] using hgeom
      linarith
    have hdiff : b - a ≤ 1 := by linarith
    have hle_R : b ^ R - k * (q : ℝ) * Real.log q ≤ (R : ℝ) * b ^ (R - 1) := by
      rw [← haR]
      calc
        b ^ R - a ^ R ≤ (R : ℝ) * b ^ (R - 1) * (b - a) := hbmvt
        _ ≤ (R : ℝ) * b ^ (R - 1) * 1 := mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = (R : ℝ) * b ^ (R - 1) := mul_one _
    have h2R : (1 : ℝ) ≤ (2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
    calc
      (b ^ R - k * (q : ℝ) * Real.log q) / ((R : ℝ) * ((q : ℝ) + 1))
          ≤ ((R : ℝ) * b ^ (R - 1)) / ((R : ℝ) * ((q : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hle_R (by positivity)
      _ = b ^ (R - 1) / ((q : ℝ) + 1) := by
        field_simp [hR_pos.ne', (show (q : ℝ) + 1 ≠ 0 by positivity)]
      _ ≤ (2 : ℝ) ^ R * (b ^ (R - 1) / ((q : ℝ) + 1)) := by
        nlinarith [div_nonneg (pow_nonneg (Nat.cast_nonneg (stepCount k R q - 1)) (R - 1))
          (by positivity : 0 ≤ (q : ℝ) + 1)]

/-- Asymptotic difference limit for `dMinus`:
`dMinus q R (stepCount k R q) - k * q * log q / (R * (q + 1)) → 0` as `q → ∞`. -/
theorem tendsto_dMinus_sub {k : ℝ} (hk : 0 < k) {R : ℕ} (hR : 3 ≤ R) :
    Filter.Tendsto
      (fun q : ℕ ↦ dMinus q R (stepCount k R q) - k * (q : ℝ) * Real.log q / ((R : ℝ) * (q + 1)))
      Filter.atTop (nhds 0) := by
  have htop := tendsto_stepCount_sub_one_top_sub hk hR
  have hmid : Filter.Tendsto
      (fun q : ℕ ↦ ((stepCount k R q - 1 : ℕ) : ℝ) ^ (R - 1) / (2 * ((q : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have h :=
      (tendsto_stepCount_sub_one_pow_div hk hR (j := 1) le_rfl (by omega)).const_mul (1 / 2 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun q ↦ ?_
    rw [one_div, ← div_eq_inv_mul, div_div, mul_comm 2 _]
  have hsum : Filter.Tendsto
      (fun q : ℕ ↦
        ∑ j ∈ Finset.Icc 1 ((R - 1) / 2),
          ((bernoulli (2 * j) : ℝ) / (2 * (j : ℝ))) *
            ((Nat.choose (R - 1) (2 * j - 1) : ℝ)) *
            ((((stepCount k R q - 1 : ℕ) : ℝ) ^ (R - 2 * j)) / ((q : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
    have hz : (∑ _j ∈ Finset.Icc 1 ((R - 1) / 2), (0 : ℝ)) = 0 := Finset.sum_const_zero
    rw [← hz]
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hj_ge : 1 ≤ 2 * j := by omega
    have hj_le : 2 * j ≤ R := by omega
    have ht := (tendsto_stepCount_sub_one_pow_div hk hR hj_ge hj_le).const_mul
      (((bernoulli (2 * j) : ℝ) / (2 * (j : ℝ))) * (Nat.choose (R - 1) (2 * j - 1) : ℝ))
    rwa [mul_zero] at ht
  have hall := (htop.add hmid).add hsum
  simp only [add_zero] at hall
  refine hall.congr fun q ↦ ?_
  rw [dMinus_def]
  ring

private lemma tendsto_stepCount_pow_div_q_sq {k : ℝ} (hk : 0 < k) {R j : ℕ}
    (hR : 3 ≤ R) (hj : 1 ≤ j) :
    Filter.Tendsto
      (fun q : ℕ ↦ ((stepCount k R q : ℝ)) ^ (2 * R - j) / (q : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hp_nonneg : (0 : ℝ) ≤ ((2 * R - j : ℕ) : ℝ) / (R : ℝ) := by positivity
  have hp_lt : ((2 * R - j : ℕ) : ℝ) / (R : ℝ) < 2 := by
    rw [div_lt_iff₀ hR_pos]
    have hj' : ((2 * R - j : ℕ) : ℝ) < 2 * (R : ℝ) := by
      exact_mod_cast (by omega : 2 * R - j < 2 * R)
    linarith
  have hdelta : 0 < 2 - ((2 * R - j : ℕ) : ℝ) / (R : ℝ) := by linarith
  have hsplit : Filter.Tendsto
      (fun q : ℕ ↦
        (3 : ℝ) ^ (2 * R - j) * k ^ (((2 * R - j : ℕ) : ℝ) / (R : ℝ)) *
          (Real.log (q : ℝ) ^ (((2 * R - j : ℕ) : ℝ) / (R : ℝ)) /
            (q : ℝ) ^ (2 - ((2 * R - j : ℕ) : ℝ) / (R : ℝ))))
      Filter.atTop (nhds 0) := by
    set p : ℝ := ((2 * R - j : ℕ) : ℝ) / (R : ℝ)
    have h := (tendsto_log_rpow_div_rpow_nat p (2 - p) hdelta).const_mul
      ((3 : ℝ) ^ (2 * R - j) * k ^ p)
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsplit ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with q hq; positivity
  · filter_upwards [Filter.eventually_ge_atTop 3, eventually_one_le_stepCount_base hk R (by omega)]
      with q hq3 hbase1
    have hq2 : 2 ≤ q := by omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have harg_nonneg : 0 ≤ k * (q : ℝ) * Real.log q :=
      mul_nonneg (mul_nonneg hk.le (by positivity)) (Real.log_nonneg hq1)
    have hlog_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
    have hstep_le := stepCount_le_three_mul hk hq2 hbase1
    have hpow_le : (stepCount k R q : ℝ) ^ (2 * R - j) ≤
        (3 : ℝ) ^ (2 * R - j) *
          (k * (q : ℝ) * Real.log q) ^ (((2 * R - j : ℕ) : ℝ) / (R : ℝ)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hstep_le (2 * R - j)
      rw [mul_pow, ← Real.rpow_natCast ((k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ))),
        ← Real.rpow_mul harg_nonneg] at h1
      rwa [show (1 / (R : ℝ)) * ((2 * R - j : ℕ) : ℝ) = ((2 * R - j : ℕ) : ℝ) / (R : ℝ) by ring]
        at h1
    have hdiv_le := div_le_div_of_nonneg_right hpow_le (sq_nonneg (q : ℝ))
    refine hdiv_le.trans_eq ?_
    set p : ℝ := ((2 * R - j : ℕ) : ℝ) / (R : ℝ)
    rw [mul_assoc (k : ℝ), Real.mul_rpow hk.le (mul_nonneg hq_pos.le hlog_nonneg),
      Real.mul_rpow hq_pos.le hlog_nonneg]
    have hq_sq : (q : ℝ) ^ p / (q : ℝ) ^ 2 = ((q : ℝ) ^ (2 - p))⁻¹ := by
      have hr2 : (q : ℝ) ^ (2 : ℕ) = (q : ℝ) ^ (2 : ℝ) := by norm_cast
      rw [hr2, ← Real.rpow_sub hq_pos, ← Real.rpow_neg hq_pos.le, neg_sub]
    calc
      (3 : ℝ) ^ (2 * R - j) * (k ^ p * ((q : ℝ) ^ p * Real.log (q : ℝ) ^ p)) / (q : ℝ) ^ 2
          = (3 : ℝ) ^ (2 * R - j) * k ^ p *
              (Real.log (q : ℝ) ^ p * ((q : ℝ) ^ p / (q : ℝ) ^ 2)) := by ring
      _ = (3 : ℝ) ^ (2 * R - j) * k ^ p * (Real.log (q : ℝ) ^ p / (q : ℝ) ^ (2 - p)) := by
        rw [hq_sq, div_eq_mul_inv]

/-- Vanishing of the higher-order error polynomial `dPlus q R (stepCount k R q) → 0` as
`q → ∞`. -/
theorem tendsto_dPlus {k : ℝ} (hk : 0 < k) {R : ℕ} (hR : 3 ≤ R) :
    Filter.Tendsto (fun q : ℕ ↦ dPlus q R (stepCount k R q)) Filter.atTop (nhds 0) := by
  have hR2 : (2 * (R : ℝ) - 1) ≠ 0 := by
    have : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have h1 : Filter.Tendsto
      (fun q : ℕ ↦
        ((stepCount k R q : ℝ) ^ (2 * R - 1)) / (2 * (2 * (R : ℝ) - 1) * (q : ℝ) ^ 2))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_stepCount_pow_div_q_sq hk hR (j := 1) le_rfl).const_mul
      (1 / (2 * (2 * (R : ℝ) - 1)))
    rw [mul_zero] at h
    refine h.congr fun q ↦ ?_
    rw [one_div, ← div_eq_inv_mul, div_div, mul_comm (2 * (2 * (R : ℝ) - 1)) _]
  have h2 : Filter.Tendsto
      (fun q : ℕ ↦ ((stepCount k R q : ℝ) ^ (2 * R - 2)) / (4 * (q : ℝ) ^ 2))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_stepCount_pow_div_q_sq hk hR (j := 2) (by omega)).const_mul (1 / 4 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun q ↦ ?_
    ring
  have h3 : Filter.Tendsto
      (fun q : ℕ ↦
        ∑ j ∈ Finset.Icc 1 (R - 1),
          ((bernoulli (2 * j) : ℝ) / (2 * (j : ℝ))) *
            ((Nat.choose (2 * R - 2) (2 * j - 1) : ℝ)) *
            (((stepCount k R q : ℝ) ^ (2 * R - 2 * j - 1)) / (2 * (q : ℝ) ^ 2)))
      Filter.atTop (nhds 0) := by
    have hz : (∑ _j ∈ Finset.Icc 1 (R - 1), (0 : ℝ)) = 0 := Finset.sum_const_zero
    rw [← hz]
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpow_eq : ∀ q : ℕ, 2 * R - 2 * j - 1 = 2 * R - (2 * j + 1) := fun _ ↦ by omega
    have ht := (tendsto_stepCount_pow_div_q_sq hk hR (j := 2 * j + 1) (by omega)).const_mul
      (((bernoulli (2 * j) : ℝ) / (2 * (j : ℝ))) *
        (Nat.choose (2 * R - 2) (2 * j - 1) : ℝ) / 2)
    rw [mul_zero] at ht
    refine ht.congr fun q ↦ ?_
    rw [show 2 * R - (2 * j + 1) = 2 * R - 2 * j - 1 by omega]; ring
  have hall := (h1.add h2).add h3
  simp only [add_zero] at hall
  refine hall.congr fun q ↦ ?_
  rw [dPlus_def]

/-- Cumulative forbidden-locus correction sum vanishes as `q → ∞`:
`∑ m ∈ Icc 1 (stepCount k R q), (bCount R m 1 * theta (R - 3) q : ℝ) / (q ^ (R - 2) * (q + 1))`
tends to `0`. -/
theorem tendsto_repaired_correction_sum {k : ℝ} (hk : 0 < k) {R : ℕ} (hR : 3 ≤ R) :
    Filter.Tendsto
      (fun q : ℕ ↦
        ∑ m ∈ Finset.Icc 1 (stepCount k R q),
          ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hlim0 : Filter.Tendsto
      (fun q : ℕ ↦
        (2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) * (3 : ℝ) ^ R *
          ((k * (q : ℝ) * Real.log q) / (q : ℝ) ^ (2 : ℝ)))
      Filter.atTop (nhds 0) := by
    have hlogq : Filter.Tendsto (fun q : ℕ ↦ Real.log (q : ℝ) / (q : ℝ)) Filter.atTop (nhds 0) :=
      by simpa using (tendsto_log_rpow_div_rpow_nat 1 1 zero_lt_one)
    have hk_lim := (hlogq.const_mul
      ((2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) * (3 : ℝ) ^ R * k))
    rw [mul_zero] at hk_lim
    refine hk_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with q hq
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_sq : (q : ℝ) ^ (2 : ℝ) = (q : ℝ) * (q : ℝ) := by norm_cast; ring
    rw [hq_sq]
    field_simp [hq_ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0 ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with q hq
    refine Finset.sum_nonneg fun m _ ↦ by positivity
  · filter_upwards [Filter.eventually_ge_atTop 2, eventually_one_le_stepCount_base hk R (by omega)]
      with q hq2 hbase1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have harg_nonneg : 0 ≤ k * (q : ℝ) * Real.log q :=
      mul_nonneg (mul_nonneg hk.le (by positivity)) (Real.log_nonneg hq1)
    have hth_le : (theta (R - 3) q : ℝ) ≤ 2 * (q : ℝ) ^ (R - 3) := by
      have hsub1 := sub_one_mul_theta (R - 3) (q := q) (by omega)
      have hsub1R : ((q : ℝ) - 1) * (theta (R - 3) q : ℝ) = (q : ℝ) ^ (R - 2) - 1 := by
        have := congrArg (Nat.cast (R := ℝ)) hsub1
        rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
          Nat.cast_pow, Nat.cast_one, show R - 3 + 1 = R - 2 by omega] at this
      have hpow : (q : ℝ) ^ (R - 2) = (q : ℝ) ^ (R - 3) * (q : ℝ) := by
        rw [← pow_succ, show R - 3 + 1 = R - 2 by omega]
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      nlinarith [pow_nonneg hq_pos.le (R - 3)]
    have hsum_term_le : ∀ m ∈ Finset.Icc 1 (stepCount k R q),
        ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)) ≤
          (2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
            ((stepCount k R q : ℝ) ^ (R - 1)) / (q : ℝ) ^ 2 := by
      intro m hm
      obtain ⟨hm1, hmw⟩ := Finset.mem_Icc.mp hm
      obtain ⟨_, hb_hi⟩ := bCount_lower_and_upper hR hm1
      have hm_le : (m : ℝ) ^ (R - 1) ≤ (stepCount k R q : ℝ) ^ (R - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hmw) (R - 1)
      have hnum_le :
          (bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ) ≤
            (2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
              ((stepCount k R q : ℝ) ^ (R - 1)) * (q : ℝ) ^ (R - 3) := by
        have hmul_hi : (m : ℝ) ^ (R - 1) * (R : ℝ) ^ R / (R.factorial : ℝ) ≤
            ((R : ℝ) ^ R / (R.factorial : ℝ)) * (stepCount k R q : ℝ) ^ (R - 1) := by
          have h1 := mul_le_mul_of_nonneg_right hm_le
            (div_nonneg (pow_nonneg (Nat.cast_nonneg R) R) (Nat.cast_nonneg R.factorial))
          linarith [show (m : ℝ) ^ (R - 1) * (R : ℝ) ^ R / (R.factorial : ℝ) =
            (m : ℝ) ^ (R - 1) * ((R : ℝ) ^ R / (R.factorial : ℝ)) by ring,
            show ((R : ℝ) ^ R / (R.factorial : ℝ)) * (stepCount k R q : ℝ) ^ (R - 1) =
              (stepCount k R q : ℝ) ^ (R - 1) * ((R : ℝ) ^ R / (R.factorial : ℝ)) by ring]
        have hb' : (bCount R m 1 : ℝ) ≤
            ((R : ℝ) ^ R / (R.factorial : ℝ)) * (stepCount k R q : ℝ) ^ (R - 1) :=
          hb_hi.le.trans hmul_hi
        calc
          (bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)
              ≤ (((R : ℝ) ^ R / (R.factorial : ℝ)) * (stepCount k R q : ℝ) ^ (R - 1)) *
                  (2 * (q : ℝ) ^ (R - 3)) :=
            mul_le_mul hb' hth_le (Nat.cast_nonneg _) (by positivity)
          _ = (2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
                ((stepCount k R q : ℝ) ^ (R - 1)) * (q : ℝ) ^ (R - 3) := by ring
      have hden_ge : (q : ℝ) ^ (R - 3) * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (R - 2) * ((q : ℝ) + 1) := by
        have hpow : (q : ℝ) ^ (R - 2) = (q : ℝ) ^ (R - 3) * (q : ℝ) := by
          rw [← pow_succ, show R - 3 + 1 = R - 2 by omega]
        rw [hpow]; nlinarith [pow_nonneg hq_pos.le (R - 3)]
      have hq3_pos : (0 : ℝ) < (q : ℝ) ^ (R - 3) := by positivity
      calc
        ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) / ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))
            ≤ ((2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
                  ((stepCount k R q : ℝ) ^ (R - 1)) * (q : ℝ) ^ (R - 3)) /
                ((q : ℝ) ^ (R - 3) * (q : ℝ) ^ 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = (2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
              ((stepCount k R q : ℝ) ^ (R - 1)) / (q : ℝ) ^ 2 := by
          field_simp [hq3_pos.ne', hq_pos.ne']
    have hsum_le :
        (∑ m ∈ Finset.Icc 1 (stepCount k R q),
            ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
              ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1))) ≤
          (2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
            ((stepCount k R q : ℝ) ^ R) / (q : ℝ) ^ 2 := by
      calc
        (∑ m ∈ Finset.Icc 1 (stepCount k R q),
            ((bCount R m 1 : ℝ) * (theta (R - 3) q : ℝ)) /
              ((q : ℝ) ^ (R - 2) * ((q : ℝ) + 1)))
            ≤ ∑ _m ∈ Finset.Icc 1 (stepCount k R q),
                (2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
                  ((stepCount k R q : ℝ) ^ (R - 1)) / (q : ℝ) ^ 2 :=
          Finset.sum_le_sum hsum_term_le
        _ = (stepCount k R q : ℝ) *
              ((2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
                ((stepCount k R q : ℝ) ^ (R - 1)) / (q : ℝ) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            show stepCount k R q + 1 - 1 = stepCount k R q by omega]
        _ = (2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
              ((stepCount k R q : ℝ) ^ R) / (q : ℝ) ^ 2 := by
          have hpow : (stepCount k R q : ℝ) ^ (R - 1) * (stepCount k R q : ℝ) =
              (stepCount k R q : ℝ) ^ R := by
            rw [← pow_succ, show R - 1 + 1 = R by omega]
          calc
            (stepCount k R q : ℝ) *
                ((2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
                  ((stepCount k R q : ℝ) ^ (R - 1)) / (q : ℝ) ^ 2)
                = (2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
                    ((stepCount k R q : ℝ) ^ (R - 1) * (stepCount k R q : ℝ)) / (q : ℝ) ^ 2 := by
                  ring
            _ = (2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
                  ((stepCount k R q : ℝ) ^ R) / (q : ℝ) ^ 2 := by rw [hpow]
    have hstep_le := stepCount_le_three_mul hk hq2 hbase1
    have hpow_le : (stepCount k R q : ℝ) ^ R ≤ (3 : ℝ) ^ R * (k * (q : ℝ) * Real.log q) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hstep_le R
      rw [mul_pow, ← Real.rpow_natCast ((k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ))),
        ← Real.rpow_mul harg_nonneg, one_div_mul_cancel hR_pos.ne', Real.rpow_one] at h1
      exact h1
    refine hsum_le.trans ?_
    have hdiv_le :
        (2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) * ((stepCount k R q : ℝ) ^ R) / (q : ℝ) ^ 2 ≤
          (2 * ((R : ℝ) ^ R / (R.factorial : ℝ))) *
            ((3 : ℝ) ^ R * (k * (q : ℝ) * Real.log q)) / (q : ℝ) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    refine hdiv_le.trans_eq ?_
    have hq_sq : (q : ℝ) ^ (2 : ℝ) = (q : ℝ) ^ 2 := by norm_cast
    rw [hq_sq]; ring

/-- Large-`q` feasibility thresholds for `stepCount k R q`:
(1) `stepCount k R q * R < q + 1`,
(2) `bCount R (stepCount k R q) 1 ≤ q + 1`,
(3) `(bCount R (stepCount k R q) R : ℝ) + q < (q^R - 1) / (q^(R - 2) - 1)`. -/
theorem eventually_stepCount_feasible {k : ℝ} (hk : 0 < k) {R : ℕ} (hR : 3 ≤ R) :
    ∀ᶠ q : ℕ in Filter.atTop,
      stepCount k R q * R < q + 1 ∧
        bCount R (stepCount k R q) 1 ≤ q + 1 ∧
        (bCount R (stepCount k R q) R : ℝ) + (q : ℝ) <
          ((q : ℝ) ^ R - 1) / ((q : ℝ) ^ (R - 2) - 1) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have ht_step : Filter.Tendsto
      (fun q : ℕ ↦ ((stepCount k R q : ℝ) * (R : ℝ)) / (q : ℝ)) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun q : ℕ ↦ (R : ℝ) / (q : ℝ)) Filter.atTop (nhds 0) := by
      have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (R : ℝ)
      rwa [mul_zero] at h
    have hlim_sub : Filter.Tendsto
        (fun q : ℕ ↦ (((stepCount k R q - 1 : ℕ) : ℝ) * (R : ℝ)) / (q : ℝ))
        Filter.atTop (nhds 0) := by
      have hp_lt : (1 : ℝ) / (R : ℝ) < 1 :=
        (div_lt_one hR_pos).mpr (by exact_mod_cast (by omega : 1 < R))
      have h1 := (tendsto_q_log_pow_div_q hk (by positivity) hp_lt).const_mul (2 * (R : ℝ))
      rw [mul_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 2] with q _; positivity
      · filter_upwards [Filter.eventually_ge_atTop 2,
          eventually_one_le_stepCount_base hk R (by omega)] with q hq2 hbase1
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        obtain ⟨_, hhi⟩ := stepCount_lower_upper hk (R := R) hq2
        have hbase_le : ((stepCount k R q - 1 : ℕ) : ℝ) ≤
            2 * (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) := by linarith
        calc
          ((stepCount k R q - 1 : ℕ) : ℝ) * (R : ℝ) / (q : ℝ)
              ≤ (2 * (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ))) * (R : ℝ) / (q : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hbase_le hR_pos.le) hq_pos.le
          _ = 2 * (R : ℝ) * ((k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) / (q : ℝ)) := by ring
    have hadd := hlim_sub.add hinv
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with q hq2
    have hstep1 : 1 ≤ stepCount k R q := by rw [stepCount_def]; omega
    have hcast : ((stepCount k R q - 1 : ℕ) : ℝ) + 1 = (stepCount k R q : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hstep1
    rw [← hcast]; ring
  have ht_bR : Filter.Tendsto
      (fun q : ℕ ↦ (bCount R (stepCount k R q) R : ℝ) / (q : ℝ)) Filter.atTop (nhds 0) := by
    have hq_lim :=
      (tendsto_q_log_pow_div_q hk (p := ((R - 1 : ℕ) : ℝ) / (R : ℝ)) (by positivity)
        ((div_lt_one hR_pos).mpr
          (by exact_mod_cast (by omega : R - 1 < R)))).const_mul
        ((4 : ℝ) ^ (R - 1) * (R : ℝ) ^ (R - 1) / ((R - 1).factorial : ℝ))
    rw [mul_zero] at hq_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with q _; positivity
    · filter_upwards [Filter.eventually_ge_atTop 2,
        eventually_one_le_stepCount_base hk R (by omega)] with q hq2 hbase1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      have harg_nonneg : 0 ≤ k * (q : ℝ) * Real.log q :=
        mul_nonneg (mul_nonneg hk.le (by positivity)) (Real.log_nonneg hq1)
      have hstep_le := stepCount_le_three_mul hk hq2 hbase1
      have hn_le : ((stepCount k R q * R + R - 1 : ℕ) : ℝ) ≤
          4 * (R : ℝ) * (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) := by
        have hcast : ((stepCount k R q * R + R - 1 : ℕ) : ℝ) ≤
            ((stepCount k R q + 1 : ℕ) : ℝ) * (R : ℝ) := by
          have : stepCount k R q * R + R - 1 ≤ (stepCount k R q + 1) * R := by
            rw [Nat.add_mul, one_mul]; omega
          exact_mod_cast this
        have h1 : ((stepCount k R q + 1 : ℕ) : ℝ) ≤
            4 * (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) := by
          push_cast; linarith
        calc
          ((stepCount k R q * R + R - 1 : ℕ) : ℝ)
              ≤ ((stepCount k R q + 1 : ℕ) : ℝ) * (R : ℝ) := hcast
          _ ≤ 4 * (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) * (R : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hR_pos.le
          _ = 4 * (R : ℝ) * (k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ)) := by ring
      have hch := bCount_le_pow_div_factorial R (stepCount k R q) R
      have hpow_le : ((stepCount k R q * R + R - 1 : ℕ) : ℝ) ^ (R - 1) ≤
          (4 : ℝ) ^ (R - 1) * (R : ℝ) ^ (R - 1) *
            (k * (q : ℝ) * Real.log q) ^ (((R - 1 : ℕ) : ℝ) / (R : ℝ)) := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le (R - 1)
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((k * (q : ℝ) * Real.log q) ^ (1 / (R : ℝ))),
          ← Real.rpow_mul harg_nonneg,
          show (1 / (R : ℝ)) * ((R - 1 : ℕ) : ℝ) = ((R - 1 : ℕ) : ℝ) / (R : ℝ) by ring] at h1
        exact h1
      have hfac_pos : (0 : ℝ) < ((R - 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      calc
        (bCount R (stepCount k R q) R : ℝ) / (q : ℝ)
            ≤ ((stepCount k R q * R + R - 1 : ℕ) : ℝ) ^ (R - 1) /
                ((R - 1).factorial : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_right hch hq_pos.le
        _ ≤ ((4 : ℝ) ^ (R - 1) * (R : ℝ) ^ (R - 1) *
              (k * (q : ℝ) * Real.log q) ^ (((R - 1 : ℕ) : ℝ) / (R : ℝ)) /
              ((R - 1).factorial : ℝ)) / (q : ℝ) :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hpow_le hfac_pos.le) hq_pos.le
        _ = ((4 : ℝ) ^ (R - 1) * (R : ℝ) ^ (R - 1) / ((R - 1).factorial : ℝ)) *
              ((k * (q : ℝ) * Real.log q) ^ (((R - 1 : ℕ) : ℝ) / (R : ℝ)) / (q : ℝ)) := by ring
  filter_upwards [Filter.eventually_ge_atTop 2,
    ht_step.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    ht_bR.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with q hq2 h1 h2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hskewR : (stepCount k R q : ℝ) * (R : ℝ) < (q : ℝ) := (div_lt_one hq_pos).mp h1
  have hskew : stepCount k R q * R < q + 1 := by
    have hnat : stepCount k R q * R < q := by exact_mod_cast hskewR
    omega
  have hbRR : (bCount R (stepCount k R q) R : ℝ) < (q : ℝ) := (div_lt_one hq_pos).mp h2
  have hb1 : bCount R (stepCount k R q) 1 ≤ bCount R (stepCount k R q) R :=
    bCount_mono (by omega)
  have hb1' : bCount R (stepCount k R q) 1 ≤ q + 1 := by
    have hbR_nat : bCount R (stepCount k R q) R < q := by exact_mod_cast hbRR
    omega
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hfrac : 2 * (q : ℝ) ≤ ((q : ℝ) ^ R - 1) / ((q : ℝ) ^ (R - 2) - 1) := by
    have hq_sub : 1 < (q : ℝ) ^ (R - 2) := by
      have : (2 : ℕ) ≤ q ^ (R - 2) :=
        (Nat.pow_le_pow_left hq2 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
      exact_mod_cast (by omega : 1 < q ^ (R - 2))
    rw [le_div_iff₀ (by linarith)]
    have hpowR : (q : ℝ) ^ R = (q : ℝ) ^ (R - 2) * (q : ℝ) ^ 2 := by
      rw [← pow_add, show R - 2 + 2 = R by omega]
    rw [hpowR]
    have hsq : 2 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have h1_le : (1 : ℝ) ≤ (q : ℝ) ^ (R - 2) := by linarith
    have hprod : 0 ≤ ((q : ℝ) ^ (R - 2) - 1) * ((q : ℝ) ^ 2 - 2 * (q : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  exact ⟨hskew, hb1', by linarith⟩

end Papers.arxiv_2310_02715
