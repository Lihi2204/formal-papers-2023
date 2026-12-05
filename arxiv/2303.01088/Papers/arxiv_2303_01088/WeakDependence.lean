module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Ning, Zhongquan Tan, "The asymptotic
   relation between the first crossing point and the last exit time of Gaussian order statistics
   sequences", arXiv:2303.01088, https://arxiv.org/abs/2303.01088. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01088.Defs
public import Papers.arxiv_2303_01088.IidLimits
import Papers.arxiv_2303_01088.WeakDependenceBounds
import PaperLib.Probability.Gaussian.OrderStatComparison
import PaperLib.Probability.Gaussian.PolyaKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Weakly Dependent Limits for Gaussian Order Statistics

Formalizes Theorem 2.1 (joint and marginal Gumbel limits for the first crossing point and last
exit time) and Corollary 2.1(1) (stationary Gaussian sequence specialization) of Ning and Tan,
*"The asymptotic relation between the first crossing point and the last exit time of Gaussian
order statistics sequences"* (`arXiv:2303.01088v1`). Lemma 3.1, its literal counterexample, and
the block comparison bounds are proved in `Papers.«arxiv-2303.01088».WeakDependenceBounds`.
All results use only standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_01088

public section

/-! ### 1. Asymptotic Helpers for Weak Dependence -/

private theorem tendsto_zero_of_mul_log_tendsto_zero {r_cov : ℕ → ℝ}
    (hweak : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0)) :
    Tendsto r_cov atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hmul : Tendsto (fun n : ℕ ↦ (r_cov n * Real.log n) * (Real.log n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hweak.mul hlog
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
  rw [mul_inv_cancel_right₀ hne]

private theorem tendsto_pow_log_div_rpow_atTop {η : ℝ} (hη : 0 < η) (m : ℕ) :
    Tendsto (fun y : ℝ ↦ Real.log y ^ m / y ^ η) atTop (𝓝 0) := by
  have hbase : Tendsto (fun z : ℝ ↦ Real.log z ^ m / z) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero
  have hcomp : Tendsto (fun y : ℝ ↦ Real.log (y ^ η) ^ m / y ^ η) atTop (𝓝 0) :=
    hbase.comp (tendsto_rpow_atTop hη)
  have hmul : Tendsto (fun y : ℝ ↦ (η ^ m)⁻¹ * (Real.log (y ^ η) ^ m / y ^ η)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hcomp
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [Real.log_rpow hy η, mul_pow]
  have hne : η ^ m ≠ 0 := pow_ne_zero m hη.ne'
  field_simp [hne]

private theorem tendsto_rpow_mul_pow_log_inv_nhdsGT {η : ℝ} (hη : 0 < η) (m : ℕ) :
    Tendsto (fun β : ℝ ↦ β ^ η * Real.log β⁻¹ ^ m) (𝓝[>] 0) (𝓝 0) := by
  have hcomp := (tendsto_pow_log_div_rpow_atTop hη m).comp tendsto_inv_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  simp only [Function.comp_def, div_eq_mul_inv, Real.inv_rpow hβ.le, inv_inv]
  ring

private theorem weak_tail_sum_bound {r k₀ : ℕ} {β ux d c C₁ : ℝ}
    (hr₁ : 1 ≤ r) (hβ : 0 < β) (hβ1 : β ≤ 1) (hux : 0 < ux) (hβux : 1 ≤ β * ux)
    (hk₀_ge : ux ≤ (k₀ : ℝ)) (hd0 : 0 ≤ d) (hd12 : d ≤ 1 / 2)
    (hc_eq : c = (r : ℝ) / (2 * (1 + d))) (hrβux : (r : ℝ) * β * (β * ux) ≤ 1)
    (hC₁ : 1 ≤ C₁)
    (hexp_le : Real.exp (-(r : ℝ) / 2 * (β * ux) ^ 2) ≤ C₁ * β * (β * ux) ^ ((r : ℝ) + 1)) :
    ∑' k : ℕ, (((k₀ + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
        Real.exp (-c * (((k₀ + k : ℕ) : ℝ) * β) ^ 2) ≤
      ((3 / (r : ℝ)) * C₁) * Real.exp (d * Real.log β⁻¹) * (β * ux) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := by rw [hc_eq]; positivity
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := hux.trans_le hk₀_ge
  have hβu_pos : 0 < β * ux := mul_pos hβ hux
  have hβu_le : β * ux ≤ (k₀ : ℝ) * β := by nlinarith
  have htsum := tsum_pow_exp_neg_sq_le hβ hc_pos (Nat.cast_nonneg (r - 1)) hk₀_pos
  have hrew : (fun k : ℕ ↦ (((k₀ + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
      Real.exp (-c * (((k₀ + k : ℕ) : ℝ) * β) ^ 2)) =
      fun k : ℕ ↦ (((k₀ : ℝ) + (k : ℝ)) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
        Real.exp (-c * (((k₀ : ℝ) + (k : ℝ)) * β) ^ 2) := by
    ext k; push_cast; rfl
  rw [hrew]
  have hpow_le : ((k₀ : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) ≤
      (β * ux) ^ (-((r - 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hβu_pos hβu_le (by simp)
  have hexp_k₀ : Real.exp (-c * ((k₀ : ℝ) * β) ^ 2) ≤ Real.exp (-c * (β * ux) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith) hβu_le])
  have h2c_le_r : 2 * c ≤ (r : ℝ) := by
    rw [hc_eq]
    have h1d : (1 : ℝ) ≤ 1 + d := by linarith
    calc 2 * ((r : ℝ) / (2 * (1 + d))) = (r : ℝ) / (1 + d) := by
          field_simp [show (1 + d : ℝ) ≠ 0 by linarith]
      _ ≤ (r : ℝ) := div_le_self hr_pos.le h1d
  have h2c_ge : (r : ℝ) / 3 ≤ c := by
    rw [hc_eq]
    exact div_le_div_of_nonneg_left hr_pos.le (by positivity) (by linarith)
  have hcβu_pos : 0 < 2 * c * β * (β * ux) := by positivity
  have hcβu_le1 : 2 * c * β * (β * ux) ≤ 1 := by
    calc 2 * c * β * (β * ux) ≤ (r : ℝ) * β * (β * ux) := by gcongr
      _ ≤ 1 := hrβux
  have hfac_le : 1 + (2 * c * (k₀ : ℝ) * β ^ 2)⁻¹ ≤ (c * β * (β * ux))⁻¹ := by
    have hden_le : 2 * c * β * (β * ux) ≤ 2 * c * (k₀ : ℝ) * β ^ 2 := by
      have heq : 2 * c * (k₀ : ℝ) * β ^ 2 = 2 * c * β * ((k₀ : ℝ) * β) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hβu_le (by positivity)
    have hinv1 : (2 * c * (k₀ : ℝ) * β ^ 2)⁻¹ ≤ (2 * c * β * (β * ux))⁻¹ :=
      inv_anti₀ hcβu_pos hden_le
    have hinv2 : (1 : ℝ) ≤ (2 * c * β * (β * ux))⁻¹ := (one_le_inv₀ hcβu_pos).mpr hcβu_le1
    linarith [show (c * β * (β * ux))⁻¹ = 2 * (2 * c * β * (β * ux))⁻¹ by field_simp [hc_pos.ne',
      hβ.ne', hβu_pos.ne']]
  have hcomb1 : ((k₀ : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) * Real.exp (-c * ((k₀ : ℝ) * β) ^ 2) *
      (1 + (2 * c * (k₀ : ℝ) * β ^ 2)⁻¹) ≤
      c⁻¹ * β⁻¹ * (β * ux) ^ (-(r : ℝ)) * Real.exp (-c * (β * ux) ^ 2) := by
    have hpow_mul : (β * ux) ^ (-((r - 1 : ℕ) : ℝ)) * (c * β * (β * ux))⁻¹ =
        c⁻¹ * β⁻¹ * (β * ux) ^ (-(r : ℝ)) := by
      have hrsub : -((r - 1 : ℕ) : ℝ) + -1 = -(r : ℝ) := by
        rw [Nat.cast_sub hr₁]; ring
      calc (β * ux) ^ (-((r - 1 : ℕ) : ℝ)) * (c * β * (β * ux))⁻¹
          = c⁻¹ * β⁻¹ * ((β * ux) ^ (-((r - 1 : ℕ) : ℝ)) * (β * ux)⁻¹) := by
            rw [mul_inv, mul_inv]; ring
        _ = c⁻¹ * β⁻¹ * ((β * ux) ^ (-((r - 1 : ℕ) : ℝ)) * (β * ux) ^ (-1 : ℝ)) := by
              rw [Real.rpow_neg_one]
        _ = c⁻¹ * β⁻¹ * (β * ux) ^ (-(r : ℝ)) := by rw [← Real.rpow_add hβu_pos, hrsub]
    calc ((k₀ : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) * Real.exp (-c * ((k₀ : ℝ) * β) ^ 2) *
          (1 + (2 * c * (k₀ : ℝ) * β ^ 2)⁻¹)
        ≤ (β * ux) ^ (-((r - 1 : ℕ) : ℝ)) * Real.exp (-c * (β * ux) ^ 2) *
            (c * β * (β * ux))⁻¹ := by
          gcongr
      _ = ((β * ux) ^ (-((r - 1 : ℕ) : ℝ)) * (c * β * (β * ux))⁻¹) *
            Real.exp (-c * (β * ux) ^ 2) := by ring
      _ = c⁻¹ * β⁻¹ * (β * ux) ^ (-(r : ℝ)) * Real.exp (-c * (β * ux) ^ 2) := by rw [hpow_mul]
  have hexp_rpow : Real.exp (-c * (β * ux) ^ 2) ≤
      C₁ * β ^ (1 / (1 + d)) * (β * ux) ^ (((r : ℝ) + 1) / (1 + d)) := by
    have hp1d : 0 < 1 / (1 + d) := by positivity
    have hp1d_le : 1 / (1 + d) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have heq : -c * (β * ux) ^ 2 = (-(r : ℝ) / 2 * (β * ux) ^ 2) * (1 / (1 + d)) := by
      rw [hc_eq]; field_simp [show (1 + d : ℝ) ≠ 0 by linarith]
    have hpow_exp : Real.exp (-c * (β * ux) ^ 2) =
        (Real.exp (-(r : ℝ) / 2 * (β * ux) ^ 2)) ^ (1 / (1 + d)) := by
      rw [heq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    rw [hpow_exp]
    have hrp := Real.rpow_le_rpow (Real.exp_nonneg _) hexp_le hp1d.le
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hβ.le] at hrp
    have hC₁_le : C₁ ^ (1 / (1 + d)) ≤ C₁ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hC₁ hp1d_le
    have hmul_pow : (β * ux) ^ (((r : ℝ) + 1) * (1 / (1 + d))) =
        (β * ux) ^ (((r : ℝ) + 1) / (1 + d)) := by
      congr 1; ring
    rw [← Real.rpow_mul hβu_pos.le, hmul_pow] at hrp
    calc (Real.exp (-(r : ℝ) / 2 * (β * ux) ^ 2)) ^ (1 / (1 + d))
        ≤ C₁ ^ (1 / (1 + d)) * β ^ (1 / (1 + d)) * (β * ux) ^ (((r : ℝ) + 1) / (1 + d)) := hrp
      _ ≤ C₁ * β ^ (1 / (1 + d)) * (β * ux) ^ (((r : ℝ) + 1) / (1 + d)) := by gcongr
  have hβ_pow : β⁻¹ * β ^ (1 / (1 + d)) ≤ Real.exp (d * Real.log β⁻¹) := by
    have hsub_eq : -1 + 1 / (1 + d) = -d / (1 + d) := by
      field_simp [show 1 + d ≠ 0 by linarith]; ring
    have hle_exp : -d ≤ -d / (1 + d) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    calc β⁻¹ * β ^ (1 / (1 + d))
        = β ^ (-1 : ℝ) * β ^ (1 / (1 + d)) := by rw [Real.rpow_neg_one]
      _ = β ^ (-d / (1 + d)) := by rw [← Real.rpow_add hβ, hsub_eq]
      _ ≤ β ^ (-d) := Real.rpow_le_rpow_of_exponent_ge hβ hβ1 hle_exp
      _ = (β⁻¹) ^ d := by rw [Real.rpow_neg hβ.le, Real.inv_rpow hβ.le]
      _ = Real.exp (d * Real.log β⁻¹) := by
            rw [Real.rpow_def_of_pos (inv_pos.mpr hβ), mul_comm]
  have hu_pow : (β * ux) ^ (-(r : ℝ)) * (β * ux) ^ (((r : ℝ) + 1) / (1 + d)) ≤ β * ux := by
    have hexp_le1 : -(r : ℝ) + ((r : ℝ) + 1) / (1 + d) ≤ 1 := by
      have h1 : ((r : ℝ) + 1) / (1 + d) ≤ (r : ℝ) + 1 :=
        div_le_self (by positivity) (by linarith)
      linarith
    calc (β * ux) ^ (-(r : ℝ)) * (β * ux) ^ (((r : ℝ) + 1) / (1 + d))
        = (β * ux) ^ (-(r : ℝ) + ((r : ℝ) + 1) / (1 + d)) := by rw [← Real.rpow_add hβu_pos]
      _ ≤ (β * ux) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hβux hexp_le1
      _ = β * ux := Real.rpow_one _
  have hc_inv : c⁻¹ ≤ 3 / (r : ℝ) := by
    rw [show 3 / (r : ℝ) = ((r : ℝ) / 3)⁻¹ by ring]
    exact inv_anti₀ (by positivity) h2c_ge
  calc ∑' k : ℕ, (((k₀ : ℝ) + (k : ℝ)) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
        Real.exp (-c * (((k₀ : ℝ) + (k : ℝ)) * β) ^ 2)
      ≤ ((k₀ : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) * Real.exp (-c * ((k₀ : ℝ) * β) ^ 2) *
          (1 + (2 * c * (k₀ : ℝ) * β ^ 2)⁻¹) := htsum
    _ ≤ c⁻¹ * β⁻¹ * (β * ux) ^ (-(r : ℝ)) * Real.exp (-c * (β * ux) ^ 2) := hcomb1
    _ ≤ c⁻¹ * β⁻¹ * (β * ux) ^ (-(r : ℝ)) *
          (C₁ * β ^ (1 / (1 + d)) * (β * ux) ^ (((r : ℝ) + 1) / (1 + d))) := by gcongr
    _ = c⁻¹ * C₁ * (β⁻¹ * β ^ (1 / (1 + d))) *
          ((β * ux) ^ (-(r : ℝ)) * (β * ux) ^ (((r : ℝ) + 1) / (1 + d))) := by ring
    _ ≤ ((3 / (r : ℝ)) * C₁) * Real.exp (d * Real.log β⁻¹) * (β * ux) := by
          gcongr

private theorem weak_head_sum_bound {r k₀ : ℕ} {β ux δ C₁ : ℝ}
    (hr₁ : 1 ≤ r) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hux : 0 < ux) (hβux : 1 ≤ β * ux) (hk₀_ge : ux ≤ (k₀ : ℝ))
    (hC₁ : 1 ≤ C₁)
    (hexp_le : Real.exp (-(r : ℝ) / 2 * (β * ux) ^ 2) ≤ C₁ * β * (β * ux) ^ ((r : ℝ) + 1)) :
    ∑' k : ℕ, (((k₀ + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
        Real.exp (-((r : ℝ) / (1 + δ)) * (((k₀ + k : ℕ) : ℝ) * β) ^ 2) ≤
      2 * C₁ ^ 2 * β ^ ((1 - δ) / (1 + δ)) * (β * ux) ^ (2 * (r + 1)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcδ_pos : 0 < (r : ℝ) / (1 + δ) := by positivity
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := hux.trans_le hk₀_ge
  have hβu_le : β * ux ≤ (k₀ : ℝ) * β := by nlinarith
  have h1k₀ : 1 ≤ (k₀ : ℝ) * β := hβux.trans hβu_le
  have htsum := tsum_pow_exp_neg_sq_le hβ hcδ_pos (Nat.cast_nonneg (2 * (r - 1))) hk₀_pos
  have hrew : (fun k : ℕ ↦ (((k₀ + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
      Real.exp (-((r : ℝ) / (1 + δ)) * (((k₀ + k : ℕ) : ℝ) * β) ^ 2)) =
      fun k : ℕ ↦ (((k₀ : ℝ) + (k : ℝ)) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
        Real.exp (-((r : ℝ) / (1 + δ)) * (((k₀ : ℝ) + (k : ℝ)) * β) ^ 2) := by
    ext k; push_cast; rfl
  rw [hrew]
  have hpow_le : ((k₀ : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1k₀ (by simp)
  have hexp_k₀ : Real.exp (-((r : ℝ) / (1 + δ)) * ((k₀ : ℝ) * β) ^ 2) ≤
      Real.exp (-((r : ℝ) / (1 + δ)) * (β * ux) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith) hβu_le])
  have hden_ge : β ≤ 2 * ((r : ℝ) / (1 + δ)) * (k₀ : ℝ) * β ^ 2 := by
    have h2r : (1 : ℝ) ≤ 2 * ((r : ℝ) / (1 + δ)) := by
      rw [show (2 : ℝ) * ((r : ℝ) / (1 + δ)) = (2 * (r : ℝ)) / (1 + δ) by ring,
        le_div_iff₀ (by linarith)]
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr₁
      nlinarith
    have hmul : 1 * 1 * β ≤ (2 * ((r : ℝ) / (1 + δ))) * ((k₀ : ℝ) * β) * β :=
      mul_le_mul (mul_le_mul h2r h1k₀ (by positivity) (by positivity)) le_rfl hβ.le
        (by positivity)
    linarith
  have hfac_le : 1 + (2 * ((r : ℝ) / (1 + δ)) * (k₀ : ℝ) * β ^ 2)⁻¹ ≤ 2 * β⁻¹ := by
    have h1β : 1 ≤ β⁻¹ := (one_le_inv₀ hβ).mpr hβ1
    have hinv : (2 * ((r : ℝ) / (1 + δ)) * (k₀ : ℝ) * β ^ 2)⁻¹ ≤ β⁻¹ :=
      inv_anti₀ hβ hden_ge
    linarith
  have hexp_rpow : Real.exp (-((r : ℝ) / (1 + δ)) * (β * ux) ^ 2) ≤
      C₁ ^ 2 * β ^ (2 / (1 + δ)) * (β * ux) ^ (2 * (r + 1)) := by
    have hp : 0 < 2 / (1 + δ) := by positivity
    have hp_le2 : 2 / (1 + δ) ≤ 2 := div_le_self (by norm_num) (by linarith)
    have heq : -((r : ℝ) / (1 + δ)) * (β * ux) ^ 2 =
        (-(r : ℝ) / 2 * (β * ux) ^ 2) * (2 / (1 + δ)) := by ring
    have hpow_exp : Real.exp (-((r : ℝ) / (1 + δ)) * (β * ux) ^ 2) =
        (Real.exp (-(r : ℝ) / 2 * (β * ux) ^ 2)) ^ (2 / (1 + δ)) := by
      rw [heq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    rw [hpow_exp]
    have hrp := Real.rpow_le_rpow (Real.exp_nonneg _) hexp_le hp.le
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hβ.le] at hrp
    have hC₁_le : C₁ ^ (2 / (1 + δ)) ≤ C₁ ^ 2 := by
      rw [← Real.rpow_natCast C₁ 2]
      exact Real.rpow_le_rpow_of_exponent_le hC₁ (by norm_num; exact hp_le2)
    have hu_le : (β * ux) ^ (((r : ℝ) + 1) * (2 / (1 + δ))) ≤
        (β * ux) ^ (2 * (r + 1)) := by
      rw [← Real.rpow_natCast (β * ux) (2 * (r + 1))]
      refine Real.rpow_le_rpow_of_exponent_le hβux ?_
      push_cast
      have h1 : 2 / (1 + δ) ≤ 2 := hp_le2
      nlinarith
    rw [← Real.rpow_mul (by positivity)] at hrp
    calc (Real.exp (-(r : ℝ) / 2 * (β * ux) ^ 2)) ^ (2 / (1 + δ))
        ≤ C₁ ^ (2 / (1 + δ)) * β ^ (2 / (1 + δ)) *
            (β * ux) ^ (((r : ℝ) + 1) * (2 / (1 + δ))) := hrp
      _ ≤ C₁ ^ 2 * β ^ (2 / (1 + δ)) * (β * ux) ^ (2 * (r + 1)) := by gcongr
  have hβ_pow : β⁻¹ * β ^ (2 / (1 + δ)) = β ^ ((1 - δ) / (1 + δ)) := by
    rw [← Real.rpow_neg_one β, ← Real.rpow_add hβ]
    congr 1
    field_simp [show 1 + δ ≠ 0 by linarith]
    ring
  calc ∑' k : ℕ, (((k₀ : ℝ) + (k : ℝ)) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
        Real.exp (-((r : ℝ) / (1 + δ)) * (((k₀ : ℝ) + (k : ℝ)) * β) ^ 2)
      ≤ ((k₀ : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
          Real.exp (-((r : ℝ) / (1 + δ)) * ((k₀ : ℝ) * β) ^ 2) *
          (1 + (2 * ((r : ℝ) / (1 + δ)) * (k₀ : ℝ) * β ^ 2)⁻¹) := htsum
    _ ≤ 1 * Real.exp (-((r : ℝ) / (1 + δ)) * (β * ux) ^ 2) * (2 * β⁻¹) := by gcongr
    _ ≤ 1 * (C₁ ^ 2 * β ^ (2 / (1 + δ)) * (β * ux) ^ (2 * (r + 1))) * (2 * β⁻¹) := by gcongr
    _ = 2 * C₁ ^ 2 * (β⁻¹ * β ^ (2 / (1 + δ))) * (β * ux) ^ (2 * (r + 1)) := by ring
    _ = 2 * C₁ ^ 2 * β ^ ((1 - δ) / (1 + δ)) * (β * ux) ^ (2 * (r + 1)) := by rw [hβ_pow]

private theorem normUWeak_asymptotic_bounds {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) (x : ℝ) :
    Tendsto (fun β : ℝ ↦ β * normUWeak d r β x) (𝓝[>] 0) atTop ∧
    Tendsto (fun β : ℝ ↦ β * (β * normUWeak d r β x)) (𝓝[>] 0) (𝓝 0) ∧
    (∃ C₁ ≥ 1, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      Real.exp (-(r : ℝ) / 2 * (β * normUWeak d r β x) ^ 2) ≤
        C₁ * β * (β * normUWeak d r β x) ^ ((r : ℝ) + 1)) ∧
    (∃ C₂ ≥ 1, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      β * normUWeak d r β x ≤ C₂ * Real.sqrt (Real.log β⁻¹)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r_pos : (0 : ℝ) < 2 / (r : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  have hid : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hβu : Tendsto (fun β : ℝ ↦ β * normUWeak d r β x) (𝓝[>] 0) atTop :=
    ((tendsto_normA_atTop hr₁ hrd).atTop_add ((tendsto_const_nhds (x := x)).div_atTop
      (Tendsto.const_mul_atTop hr_pos (tendsto_normA_atTop hr₁ hrd)))).congr' (by
      filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
      rw [normUWeak_apply]; field_simp [hβ.ne'])
  have hβ2u : Tendsto (fun β : ℝ ↦ β * (β * normUWeak d r β x)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun β ↦ β * normA d r β + β * (x / ((r : ℝ) * normA d r β)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (tendsto_beta_mul_normA_zero hr₁ hrd).add
        (hid.mul ((tendsto_const_nhds (x := x)).div_atTop
          (Tendsto.const_mul_atTop hr_pos (tendsto_normA_atTop hr₁ hrd))))
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    rw [normUWeak_apply]; field_simp [hβ.ne']
  have hpref := tendsto_normUWeak_prefactor hr₁ hrd x
  let C_pre : ℝ := (Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2) * (r : ℝ)⁻¹
  have hC_pre_pos : 0 < C_pre := by dsimp only [C_pre]; positivity
  let C₁ : ℝ := max (C_pre⁻¹ * (Real.exp (-x) + 1)) 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  have hexp_bd : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      Real.exp (-(r : ℝ) / 2 * (β * normUWeak d r β x) ^ 2) ≤
        C₁ * β * (β * normUWeak d r β x) ^ ((r : ℝ) + 1) := by
    filter_upwards [self_mem_nhdsWithin, hβu.eventually_gt_atTop 0,
      hpref.eventually (Iio_mem_nhds (lt_add_one (Real.exp (-x))))] with
      β (hβ : 0 < β) hβu_pos hlt
    have hpre_eq : C_pre * β⁻¹ * (β * normUWeak d r β x) ^ (-((r : ℝ) + 1)) *
        Real.exp (-(r : ℝ) / 2 * (β * normUWeak d r β x) ^ 2) < Real.exp (-x) + 1 := hlt
    have hpos_pow : 0 < (β * normUWeak d r β x) ^ ((r : ℝ) + 1) :=
      Real.rpow_pos_of_pos hβu_pos _
    have hcalc : C_pre⁻¹ * (C_pre * β⁻¹ * (β * normUWeak d r β x) ^ (-((r : ℝ) + 1)) *
        Real.exp (-(r : ℝ) / 2 * (β * normUWeak d r β x) ^ 2)) =
        β⁻¹ * (β * normUWeak d r β x) ^ (-((r : ℝ) + 1)) *
          Real.exp (-(r : ℝ) / 2 * (β * normUWeak d r β x) ^ 2) := by
      field_simp [hC_pre_pos.ne']
    have h1 : β⁻¹ * (β * normUWeak d r β x) ^ (-((r : ℝ) + 1)) *
        Real.exp (-(r : ℝ) / 2 * (β * normUWeak d r β x) ^ 2) ≤ C₁ := by
      have := hcalc ▸ (mul_le_mul_of_nonneg_left hpre_eq.le (inv_nonneg.mpr hC_pre_pos.le))
      exact this.trans (le_max_left _ _)
    rw [Real.rpow_neg hβu_pos.le] at h1
    have hmul2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hβ.le hpos_pow.le)
    have hcancel : β⁻¹ * ((β * normUWeak d r β x) ^ ((r : ℝ) + 1))⁻¹ *
        Real.exp (-(r : ℝ) / 2 * (β * normUWeak d r β x) ^ 2) *
        (β * (β * normUWeak d r β x) ^ ((r : ℝ) + 1)) =
        Real.exp (-(r : ℝ) / 2 * (β * normUWeak d r β x) ^ 2) := by
      field_simp [hβ.ne', hpos_pow.ne']
    rw [hcancel] at hmul2
    linarith [hmul2]
  have hlog_bd : ∃ C₂ ≥ 1, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      β * normUWeak d r β x ≤ C₂ * Real.sqrt (Real.log β⁻¹) := by
    refine ⟨2 * Real.sqrt (2 / (r : ℝ)) + 1, by linarith [Real.sqrt_nonneg (2 / (r : ℝ))], ?_⟩
    have hA_div := tendsto_normA_div_sqrt_log hr₁ hrd
    have hlog_top : Tendsto (fun β : ℝ ↦ Real.log β⁻¹) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    filter_upwards [self_mem_nhdsWithin, hlog_top.eventually_ge_atTop 1,
      (tendsto_normA_atTop hr₁ hrd).eventually_ge_atTop (|x| + 1),
      hA_div.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with
      β (hβ : 0 < β) hL1 hA1 hAd
    have hL_pos : 0 < Real.log β⁻¹ := by linarith
    have hsqrtL_ge1 : 1 ≤ Real.sqrt (Real.log β⁻¹) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL1
    have hsqrt_pos : 0 < Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹) :=
      Real.sqrt_pos.mpr (mul_pos h2r_pos hL_pos)
    have hA_le : normA d r β ≤ 2 * Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹) :=
      ((div_lt_iff₀ hsqrt_pos).mp hAd).le
    rw [Real.sqrt_mul h2r_pos.le] at hA_le
    have hA_nonneg : 0 ≤ normA d r β := (abs_nonneg x).trans (by linarith)
    have hrem_le : x / ((r : ℝ) * normA d r β) ≤ 1 := by
      rw [div_le_one (mul_pos hr_pos (by linarith [abs_nonneg x]))]
      have h1 : x ≤ |x| := le_abs_self x
      have h2 : |x| ≤ normA d r β := by linarith
      have h3 : normA d r β ≤ (r : ℝ) * normA d r β :=
        le_mul_of_one_le_left hA_nonneg (by exact_mod_cast hr₁)
      linarith
    have hβu_eq : β * normUWeak d r β x = normA d r β + x / ((r : ℝ) * normA d r β) := by
      rw [normUWeak_apply]; field_simp [hβ.ne']
    rw [hβu_eq]
    nlinarith [Real.sqrt_nonneg (2 / (r : ℝ)), Real.sqrt_nonneg (Real.log β⁻¹)]
  exact ⟨hβu, hβ2u, ⟨C₁, hC₁, hexp_bd⟩, hlog_bd⟩

/-! ### 2. Head/Tail Asymptotics and Convergence to the I.I.D. Limit -/

private theorem tendsto_head_sum_zero {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (x : ℝ) :
    let ε := (1 - δ) / (2 * (1 + δ))
    Tendsto (fun β : ℝ ↦ ((⌊β ^ (-ε)⌋₊ + 1 : ℕ) : ℝ) *
      ∑' k : ℕ, (((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
        Real.exp (-((r : ℝ) / (1 + δ)) * (((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
  intro ε
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_eq : (1 - δ) / (1 + δ) - ε = ε := by
    dsimp [ε]; field_simp [show 1 + δ ≠ 0 by linarith]; ring
  obtain ⟨hβu, hβ2u, ⟨C₁, hC₁, hexp_bd⟩, ⟨C₂, hC₂, hlog_bd⟩⟩ :=
    normUWeak_asymptotic_bounds hr₁ hrd x
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_top : Tendsto (fun β : ℝ ↦ Real.log β⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hpow_top : Tendsto (fun β : ℝ ↦ β ^ (-ε)) (𝓝[>] 0) atTop := by
    have h1 := (tendsto_rpow_atTop hε_pos).comp tendsto_inv_nhdsGT_zero
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    simp only [Function.comp_def, Real.inv_rpow hβ.le, Real.rpow_neg hβ.le]
  let C_head : ℝ := 4 * C₁ ^ 2 * C₂ ^ (2 * (r + 1))
  have hlim : Tendsto (fun β : ℝ ↦ C_head * (β ^ ε * Real.log β⁻¹ ^ (2 * (r + 1))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C_head)).mul
      (tendsto_rpow_mul_pow_log_inv_nhdsGT hε_pos (2 * (r + 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (by filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
        exact mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hβu.eventually_ge_atTop 1,
    hβ2u.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / (r : ℝ))), hexp_bd, hlog_bd,
    hlog_top.eventually_ge_atTop 1, hpow_top.eventually_ge_atTop 1] with
    β hβ hβu1 hβ2u1 hexp hlog hL1 hpow1
  have hβ_pos : 0 < β := hβ.1
  have hβ_le1 : β ≤ 1 := hβ.2.le
  have hux_pos : 0 < normUWeak d r β x := (mul_pos_iff_of_pos_left hβ_pos).mp (by linarith)
  have hk₀_ge : normUWeak d r β x ≤ ((⌊normUWeak d r β x⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one _).le
  have hrβu : (r : ℝ) * β * (β * normUWeak d r β x) ≤ 1 := by
    rw [mul_assoc, ← le_div_iff₀' hr_pos]; exact hβ2u1
  have hhead := weak_head_sum_bound (k₀ := ⌊normUWeak d r β x⌋₊ + 1) hr₁ hδ0 hδ1 hβ_pos hβ_le1
    hux_pos hβu1 hk₀_ge hC₁ hexp
  have hN_le : ((⌊β ^ (-ε)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * β ^ (-ε) := by
    have hfl : (⌊β ^ (-ε)⌋₊ : ℝ) ≤ β ^ (-ε) := Nat.floor_le (by positivity)
    push_cast; linarith
  have hβux_log : β * normUWeak d r β x ≤ C₂ * Real.log β⁻¹ := by
    have hsqrt_le : Real.sqrt (Real.log β⁻¹) ≤ Real.log β⁻¹ := by
      have h1 : 1 ≤ Real.sqrt (Real.log β⁻¹) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL1
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Real.log β⁻¹)]
    exact hlog.trans (mul_le_mul_of_nonneg_left hsqrt_le (by linarith))
  have hpow_log : (β * normUWeak d r β x) ^ (2 * (r + 1)) ≤
      C₂ ^ (2 * (r + 1)) * Real.log β⁻¹ ^ (2 * (r + 1)) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hβux_log _
  have hβ_mul : β ^ (-ε) * β ^ ((1 - δ) / (1 + δ)) = β ^ ε := by
    rw [← Real.rpow_add hβ_pos, show -ε + (1 - δ) / (1 + δ) = (1 - δ) / (1 + δ) - ε by ring,
      hε_eq]
  calc ((⌊β ^ (-ε)⌋₊ + 1 : ℕ) : ℝ) *
        ∑' k : ℕ, (((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
          Real.exp (-((r : ℝ) / (1 + δ)) * (((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ 2)
      ≤ (2 * β ^ (-ε)) * (2 * C₁ ^ 2 * β ^ ((1 - δ) / (1 + δ)) *
          (β * normUWeak d r β x) ^ (2 * (r + 1))) :=
        mul_le_mul hN_le hhead (tsum_nonneg fun _ ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)) (by positivity)
    _ ≤ (2 * β ^ (-ε)) * (2 * C₁ ^ 2 * β ^ ((1 - δ) / (1 + δ)) *
          (C₂ ^ (2 * (r + 1)) * Real.log β⁻¹ ^ (2 * (r + 1)))) := by gcongr
    _ = C_head * ((β ^ (-ε) * β ^ ((1 - δ) / (1 + δ))) * Real.log β⁻¹ ^ (2 * (r + 1))) := by
        dsimp [C_head]; ring
    _ = C_head * (β ^ ε * Real.log β⁻¹ ^ (2 * (r + 1))) := by rw [hβ_mul]

private theorem weak_tail_tsum_le_const_mul_sqrt {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) (x : ℝ) :
    ∃ M > 0, ∀ (α η : ℝ), 0 < α → 0 < η → η / α ≤ 1 / 2 →
      ∀ᶠ β in 𝓝[>] (0 : ℝ),
        let kx := ⌊normUWeak d r β x⌋₊ + 1
        ∑' k : ℕ, (((kx + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
            Real.exp (-((r : ℝ) / (2 * (1 + η / (α * Real.log β⁻¹)))) *
              (((kx + k : ℕ) : ℝ) * β) ^ 2) ≤
          M * Real.sqrt (Real.log β⁻¹) := by
  obtain ⟨hβu, hβ2u, ⟨C₁, hC₁, hexp_bd⟩, ⟨C₂, hC₂, hlog_bd⟩⟩ :=
    normUWeak_asymptotic_bounds hr₁ hrd x
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let M : ℝ := (3 / (r : ℝ)) * C₁ * C₂ * Real.exp (1 / 2)
  refine ⟨M, by positivity, fun α η hα hη hηα ↦ ?_⟩
  have hlog_top : Tendsto (fun β : ℝ ↦ Real.log β⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hβu.eventually_ge_atTop 1,
    hβ2u.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / (r : ℝ))), hexp_bd, hlog_bd,
    hlog_top.eventually_ge_atTop 1] with β hβ hβu1 hβ2u1 hexp hlog hL1
  intro kx
  have hβ_pos : 0 < β := hβ.1
  have hβ_le1 : β ≤ 1 := hβ.2.le
  have hux_pos : 0 < normUWeak d r β x := (mul_pos_iff_of_pos_left hβ_pos).mp (by linarith)
  have hk₀_ge : normUWeak d r β x ≤ (kx : ℝ) := by
    dsimp [kx]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hrβu : (r : ℝ) * β * (β * normUWeak d r β x) ≤ 1 := by
    rw [mul_assoc, ← le_div_iff₀' hr_pos]; exact hβ2u1
  let d_sup : ℝ := η / (α * Real.log β⁻¹)
  have hd_nn : 0 ≤ d_sup := by dsimp [d_sup]; positivity
  have hd_le : d_sup ≤ 1 / 2 := by
    dsimp [d_sup]
    have h1 : η / (α * Real.log β⁻¹) ≤ η / α := by
      rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ← div_eq_mul_inv]
      exact mul_le_of_le_one_right (div_nonneg hη.le hα.le) ((inv_le_one₀ (by linarith)).mpr hL1)
    exact h1.trans hηα
  have hbound := weak_tail_sum_bound (k₀ := kx) (c := (r : ℝ) / (2 * (1 + d_sup)))
    hr₁ hβ_pos hβ_le1 hux_pos hβu1 hk₀_ge hd_nn hd_le rfl hrβu hC₁ hexp
  have hexp_sup : Real.exp (d_sup * Real.log β⁻¹) ≤ Real.exp (1 / 2) := by
    apply Real.exp_le_exp.mpr
    have hLne : Real.log β⁻¹ ≠ 0 := by linarith
    have heq : d_sup * Real.log β⁻¹ = η / α := by
      dsimp [d_sup]; rw [← div_div, div_mul_cancel₀ _ hLne]
    rw [heq]; exact hηα
  calc ∑' k : ℕ, (((kx + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
        Real.exp (-((r : ℝ) / (2 * (1 + d_sup))) * (((kx + k : ℕ) : ℝ) * β) ^ 2)
      ≤ ((3 / (r : ℝ)) * C₁) * Real.exp (d_sup * Real.log β⁻¹) * (β * normUWeak d r β x) := hbound
    _ ≤ ((3 / (r : ℝ)) * C₁) * Real.exp (1 / 2) * (C₂ * Real.sqrt (Real.log β⁻¹)) := by gcongr
    _ = M * Real.sqrt (Real.log β⁻¹) := by dsimp [M]; ring

private theorem r_cov_le_of_log_ge {r_cov : ℕ → ℝ} {η α β : ℝ} {N₀ lag : ℕ}
    (hN₀ : ∀ n, N₀ ≤ n → |r_cov n * Real.log n| < η) (hη : 0 < η) (hα : 0 < α)
    (hL_pos : 0 < Real.log β⁻¹) (hlag2 : max N₀ 2 ≤ lag)
    (hlog_ge : α * Real.log β⁻¹ ≤ Real.log lag) :
    |r_cov lag| ≤ η / (α * Real.log β⁻¹) := by
  have hlag_N₀ : N₀ ≤ lag := (le_max_left N₀ 2).trans hlag2
  have hlag_2 : 2 ≤ lag := (le_max_right N₀ 2).trans hlag2
  have hlog_pos : 0 < Real.log (lag : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < lag))
  have hrc := hN₀ lag hlag_N₀
  rw [abs_mul, abs_of_pos hlog_pos] at hrc
  exact ((le_div_iff₀ hlog_pos).mpr hrc.le).trans
    (div_le_div_of_nonneg_left hη.le (mul_pos hα hL_pos) hlog_ge)

private theorem weak_tail_piece_lt {K_c M α η B L S1 S2 : ℝ} (hK : 0 ≤ K_c) (hL : 0 < L)
    (hα : 0 < α) (hη : 0 ≤ η) (hS1_nn : 0 ≤ S1) (hS2_nn : 0 ≤ S2)
    (hS1 : S1 ≤ M * Real.sqrt L) (hS2 : S2 ≤ M * Real.sqrt L)
    (hB : K_c * (M ^ 2 / α * η) < B) :
    K_c * ((η / (α * L)) * (S1 * S2)) < B := by
  have hprod : S1 * S2 ≤ M ^ 2 * L := by
    calc S1 * S2 ≤ (M * Real.sqrt L) * (M * Real.sqrt L) :=
          mul_le_mul hS1 hS2 hS2_nn (le_trans hS1_nn hS1)
      _ = M ^ 2 * (Real.sqrt L) ^ 2 := by ring
      _ = M ^ 2 * L := by rw [Real.sq_sqrt hL.le]
  have heq : (η / (α * L)) * (M ^ 2 * L) = M ^ 2 / α * η := by
    field_simp [hα.ne', hL.ne']
  calc K_c * ((η / (α * L)) * (S1 * S2))
      ≤ K_c * ((η / (α * L)) * (M ^ 2 * L)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by positivity)) hK
    _ = K_c * (M ^ 2 / α * η) := by rw [heq]
    _ < B := hB

private theorem weak_marginal_sub_iid_tendsto_zero {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {d r : ℕ}
    {X : ℤ → Fin d → Ω₁ → ℝ} {ξ : ℤ → Fin d → Ω₂ → ℝ} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P₁ r_cov)
    (hξ : IsIndepCopyGaussianArray ξ P₂ (fun n ↦ if n = 0 then 1 else 0))
    (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (hweak : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0))
    (x : ℝ) (sign : ℤ) (hsign : sign = -1 ∨ sign = 1) :
    Tendsto (fun β : ℝ ↦
        |P₁.real (⋂ k : ℕ, {ω |
            orderStatSeq hr₁ hrd X (sign * ((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℤ)) ω ≤
              β * ((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ)}) -
          P₂.real (⋂ k : ℕ, {ω |
            orderStatSeq hr₁ hrd ξ (sign * ((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℤ)) ω ≤
              β * ((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ)})|)
      (𝓝[>] 0) (𝓝 0) := by
  have hd_pos : 0 < d := by omega
  obtain ⟨δ, hδ0, hδ1, hδ_cov⟩ := exists_sup_abs_corr_lt_one (hX.isCovarianceKernel hd_pos)
    hX.corr_zero (tendsto_zero_of_mul_log_tendsto_zero hweak)
  let K_c : ℝ := orderStatComparisonConst d r δ * (d : ℝ)
  have hK_nn : 0 ≤ K_c := mul_nonneg (orderStatComparisonConst_pos hr₁ hrd hδ0 hδ1).le
    (Nat.cast_nonneg d)
  let ε : ℝ := (1 - δ) / (2 * (1 + δ))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨M, hM_pos, htail_bd⟩ := weak_tail_tsum_le_const_mul_sqrt hr₁ hrd x
  have hhead_lim := tendsto_head_sum_zero hr₁ hrd hδ0 hδ1 x
  rw [Metric.tendsto_nhds]
  intro τ hτ
  have hK_lim : Tendsto (fun β : ℝ ↦ K_c * (((⌊β ^ (-ε)⌋₊ + 1 : ℕ) : ℝ) * ∑' k : ℕ,
      (((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
        Real.exp (-((r : ℝ) / (1 + δ)) *
          (((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K_c)).mul hhead_lim
  have hhead_ev := hK_lim.eventually (Iio_mem_nhds (half_pos hτ))
  let η : ℝ := min (ε / 2) ((τ / 2) * ε / ((K_c + 1) * M ^ 2 + 1))
  have hη_pos : 0 < η := by positivity
  have hηε : η / ε ≤ 1 / 2 := by
    rw [div_le_iff₀ hε_pos]
    linarith [min_le_left (ε / 2) ((τ / 2) * ε / ((K_c + 1) * M ^ 2 + 1))]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hweak η hη_pos
  have hN₀' : ∀ n, N₀ ≤ n → |r_cov n * Real.log n| < η := fun n hn ↦ by
    simpa only [Real.dist_eq, sub_zero] using hN₀ n hn
  let M₀ : ℕ := max N₀ 2
  have hpow_top : Tendsto (fun β : ℝ ↦ β ^ (-ε)) (𝓝[>] 0) atTop :=
    ((tendsto_rpow_atTop hε_pos).comp tendsto_inv_nhdsGT_zero).congr' (by
      filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
      simp only [Function.comp_def, Real.inv_rpow hβ.le, Real.rpow_neg hβ.le])
  have hlog_top : Tendsto (fun β : ℝ ↦ Real.log β⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  obtain ⟨hβu, _, _, _⟩ := normUWeak_asymptotic_bounds hr₁ hrd x
  filter_upwards [self_mem_nhdsWithin, hβu.eventually_gt_atTop 0, hhead_ev, htail_bd ε η hε_pos
    hη_pos hηε, hpow_top.eventually_ge_atTop (M₀ : ℝ), hlog_top.eventually_ge_atTop 1] with
    β (hβ : 0 < β) hβu_pos hhead htail hpowM hL1
  have hux_pos : 0 < normUWeak d r β x := (mul_pos_iff_of_pos_left hβ).mp hβu_pos
  let d_tail : ℝ := η / (ε * Real.log β⁻¹)
  have hd_tail0 : 0 ≤ d_tail := by dsimp [d_tail]; positivity
  have hdtail_le : ∀ lag, ⌊β ^ (-ε)⌋₊ + 1 ≤ lag → |r_cov lag| ≤ d_tail := fun lag hlag ↦ by
    have hpow_lt : β ^ (-ε) < (lag : ℝ) :=
      (Nat.lt_floor_add_one (β ^ (-ε))).trans_le (by exact_mod_cast hlag)
    refine r_cov_le_of_log_ge hN₀' hη_pos hε_pos (by linarith)
      (by exact_mod_cast (hpowM.trans hpow_lt.le)) ?_
    rw [show ε * Real.log β⁻¹ = Real.log (β ^ (-ε)) by rw [Real.log_rpow hβ, Real.log_inv]; ring]
    exact Real.log_le_log (Real.rpow_pos_of_pos hβ _) hpow_lt.le
  let s : ℕ → ℤ := fun k ↦ sign * ((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℤ)
  have hs_inj : Function.Injective s := fun a b h ↦ by
    dsimp [s] at h; rcases hsign with rfl | rfl <;> omega
  have hs_diff : ∀ a b : ℕ, (s a - s b).natAbs = (a - b : ℤ).natAbs := fun a b ↦ by
    rcases hsign with rfl | rfl
    · rw [show s a - s b = -((a : ℤ) - (b : ℤ)) by dsimp [s]; omega, Int.natAbs_neg]
    · rw [show s a - s b = (a : ℤ) - (b : ℤ) by dsimp [s]; omega]
  have hcmp := weak_marginal_comparison_bound hX hξ hr₁ hrd hδ0 hδ1 hδ_cov hβ hux_pos s hs_inj
    hs_diff (⌊β ^ (-ε)⌋₊ + 1) hd_tail0 hdtail_le
  have hden_pos : 0 < (K_c + 1) * M ^ 2 + 1 := by positivity
  have hB : K_c * (M ^ 2 / ε * η) < τ / 2 := by
    have hη_le : η ≤ (τ / 2) * ε / ((K_c + 1) * M ^ 2 + 1) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hη_le (by positivity : 0 ≤ K_c * (M ^ 2 / ε))
    have heq : K_c * (M ^ 2 / ε) * ((τ / 2) * ε / ((K_c + 1) * M ^ 2 + 1)) =
        (τ / 2) * ((K_c * M ^ 2) / ((K_c + 1) * M ^ 2 + 1)) := by
      field_simp [hε_pos.ne', hden_pos.ne']
    have hfrac : K_c * M ^ 2 / ((K_c + 1) * M ^ 2 + 1) < 1 :=
      (div_lt_one hden_pos).mpr (by nlinarith [sq_nonneg M])
    nlinarith [half_pos hτ]
  have htail_piece := weak_tail_piece_lt hK_nn (by linarith : 0 < Real.log β⁻¹) hε_pos hη_pos.le
    (tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))
    (tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))
    htail htail hB
  rw [← sq] at htail_piece
  rw [Real.dist_eq, sub_zero, abs_abs]
  let Shead : ℝ → ℕ → ℝ := fun z N ↦ (N : ℝ) * ∑' k : ℕ,
    (((⌊normUWeak d r β z⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
      Real.exp (-((r : ℝ) / (1 + δ)) * (((⌊normUWeak d r β z⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ 2)
  let Stail : ℝ → ℝ → ℝ := fun z d_sup ↦ ∑' k : ℕ,
    (((⌊normUWeak d r β z⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
      Real.exp (-((r : ℝ) / (2 * (1 + d_sup))) *
        (((⌊normUWeak d r β z⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ 2)
  have hcmp_rw : |P₁.real (⋂ k : ℕ, {ω | orderStatSeq hr₁ hrd X (s k) ω ≤
        β * ((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ)}) -
      P₂.real (⋂ k : ℕ, {ω | orderStatSeq hr₁ hrd ξ (s k) ω ≤
        β * ((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ)})| ≤
      K_c * Shead x (⌊β ^ (-ε)⌋₊ + 1) + K_c * (d_tail * Stail x d_tail ^ 2) := by
    refine hcmp.trans_eq ?_; dsimp [K_c, Shead, Stail]; ring
  dsimp [s] at hcmp_rw
  have hhead' : K_c * Shead x (⌊β ^ (-ε)⌋₊ + 1) < τ / 2 := hhead
  have htail' : K_c * (d_tail * Stail x d_tail ^ 2) < τ / 2 := htail_piece
  linarith

private theorem weak_joint_sub_iid_tendsto_zero {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {d r : ℕ}
    {X : ℤ → Fin d → Ω₁ → ℝ} {ξ : ℤ → Fin d → Ω₂ → ℝ} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P₁ r_cov)
    (hξ : IsIndepCopyGaussianArray ξ P₂ (fun n ↦ if n = 0 then 1 else 0))
    (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (hweak : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0))
    (x y : ℝ) :
    Tendsto (fun β : ℝ ↦
        |P₁.real {ω | -(normUWeak d r β x : EReal) ≤ firstCrossing β (orderStatSeq hr₁ hrd X) ω ∧
              lastExit β (orderStatSeq hr₁ hrd X) ω ≤ (normUWeak d r β y : EReal)} -
          P₂.real {ω | -(normUWeak d r β x : EReal) ≤ firstCrossing β (orderStatSeq hr₁ hrd ξ) ω ∧
              lastExit β (orderStatSeq hr₁ hrd ξ) ω ≤ (normUWeak d r β y : EReal)}|)
      (𝓝[>] 0) (𝓝 0) := by
  have hd_pos : 0 < d := by omega
  obtain ⟨δ, hδ0, hδ1, hδ_cov⟩ := exists_sup_abs_corr_lt_one (hX.isCovarianceKernel hd_pos)
    hX.corr_zero (tendsto_zero_of_mul_log_tendsto_zero hweak)
  let K_c : ℝ := orderStatComparisonConst d r δ * (d : ℝ)
  have hK_nn : 0 ≤ K_c := mul_nonneg (orderStatComparisonConst_pos hr₁ hrd hδ0 hδ1).le
    (Nat.cast_nonneg d)
  let ε : ℝ := (1 - δ) / (2 * (1 + δ))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Mx, hMx_pos, htail_x⟩ := weak_tail_tsum_le_const_mul_sqrt hr₁ hrd x
  obtain ⟨My, hMy_pos, htail_y⟩ := weak_tail_tsum_le_const_mul_sqrt hr₁ hrd y
  have hhead_x := tendsto_head_sum_zero hr₁ hrd hδ0 hδ1 x
  have hhead_y := tendsto_head_sum_zero hr₁ hrd hδ0 hδ1 y
  rw [Metric.tendsto_nhds]
  intro τ hτ
  have hK_lim : Tendsto (fun β : ℝ ↦
      K_c * (((⌊β ^ (-ε)⌋₊ + 1 : ℕ) : ℝ) * ∑' k : ℕ,
        (((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
          Real.exp (-((r : ℝ) / (1 + δ)) *
            (((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ 2)) +
      K_c * (((⌊β ^ (-ε)⌋₊ + 1 : ℕ) : ℝ) * ∑' k : ℕ,
        (((⌊normUWeak d r β y⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
          Real.exp (-((r : ℝ) / (1 + δ)) *
            (((⌊normUWeak d r β y⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := K_c)).mul hhead_x).add
        ((tendsto_const_nhds (x := K_c)).mul hhead_y)
  have hhead_ev := hK_lim.eventually (Iio_mem_nhds (half_pos hτ))
  let Mmax : ℝ := max Mx My
  have hMmax_pos : 0 < Mmax := hMx_pos.trans_le (le_max_left _ _)
  let η : ℝ := min (min (ε / 2) (1 / 2)) ((τ / 2) * min ε 1 / (3 * (K_c + 1) * Mmax ^ 2 + 1))
  have hη_pos : 0 < η := by positivity
  have hηε : η / ε ≤ 1 / 2 := by
    rw [div_le_iff₀ hε_pos]
    have h1 := (min_le_left (min (ε / 2) (1 / 2))
      ((τ / 2) * min ε 1 / (3 * (K_c + 1) * Mmax ^ 2 + 1))).trans (min_le_left (ε / 2) (1 / 2))
    linarith
  have hη1 : η / 1 ≤ 1 / 2 := by
    rw [div_one]
    exact (min_le_left (min (ε / 2) (1 / 2)) _).trans (min_le_right (ε / 2) (1 / 2))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hweak η hη_pos
  have hN₀' : ∀ n, N₀ ≤ n → |r_cov n * Real.log n| < η := fun n hn ↦ by
    simpa only [Real.dist_eq, sub_zero] using hN₀ n hn
  let M₀ : ℕ := max N₀ 2
  have hpow_top : Tendsto (fun β : ℝ ↦ β ^ (-ε)) (𝓝[>] 0) atTop :=
    ((tendsto_rpow_atTop hε_pos).comp tendsto_inv_nhdsGT_zero).congr' (by
      filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
      simp only [Function.comp_def, Real.inv_rpow hβ.le, Real.rpow_neg hβ.le])
  have hlog_top : Tendsto (fun β : ℝ ↦ Real.log β⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  obtain ⟨hβux, _, _, _⟩ := normUWeak_asymptotic_bounds hr₁ hrd x
  obtain ⟨hβuy, _, _, _⟩ := normUWeak_asymptotic_bounds hr₁ hrd y
  filter_upwards [self_mem_nhdsWithin, hβux.eventually_ge_atTop 1, hβuy.eventually_ge_atTop 1,
    hhead_ev, htail_x ε η hε_pos hη_pos hηε, htail_y ε η hε_pos hη_pos hηε,
    htail_x 1 η one_pos hη_pos hη1, htail_y 1 η one_pos hη_pos hη1,
    hpow_top.eventually_ge_atTop (M₀ : ℝ), tendsto_inv_nhdsGT_zero.eventually_ge_atTop (M₀ : ℝ),
    hlog_top.eventually_ge_atTop 1] with
    β (hβ : 0 < β) hβux1 hβuy1 hhead htx_tail hty_tail htx_cross hty_cross hpowM hinvM hL1
  have hux_pos : 0 < normUWeak d r β x := (mul_pos_iff_of_pos_left hβ).mp (by linarith)
  have huy_pos : 0 < normUWeak d r β y := (mul_pos_iff_of_pos_left hβ).mp (by linarith)
  let d_tail : ℝ := η / (ε * Real.log β⁻¹)
  let d_cross : ℝ := η / (1 * Real.log β⁻¹)
  have hdtail_le : ∀ lag, ⌊β ^ (-ε)⌋₊ + 1 ≤ lag → |r_cov lag| ≤ d_tail := fun lag hlag ↦ by
    have hpow_lt : β ^ (-ε) < (lag : ℝ) :=
      (Nat.lt_floor_add_one (β ^ (-ε))).trans_le (by exact_mod_cast hlag)
    refine r_cov_le_of_log_ge hN₀' hη_pos hε_pos (by linarith)
      (by exact_mod_cast (hpowM.trans hpow_lt.le)) ?_
    rw [show ε * Real.log β⁻¹ = Real.log (β ^ (-ε)) by rw [Real.log_rpow hβ, Real.log_inv]; ring]
    exact Real.log_le_log (Real.rpow_pos_of_pos hβ _) hpow_lt.le
  have hdcross_le : ∀ lag, (⌊normUWeak d r β x⌋₊ + 1) + (⌊normUWeak d r β y⌋₊ + 1) ≤ lag →
      |r_cov lag| ≤ d_cross := fun lag hlag ↦ by
    have hux_ge_inv : β⁻¹ ≤ normUWeak d r β x :=
      (inv_le_iff_one_le_mul₀ hβ).mpr (by rw [mul_comm]; exact hβux1)
    have hinv_lt : β⁻¹ < (lag : ℝ) := by
      have h1 : normUWeak d r β x < ((⌊normUWeak d r β x⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have h2 : ((⌊normUWeak d r β x⌋₊ + 1 : ℕ) : ℝ) ≤ (lag : ℝ) := by
        exact_mod_cast (by omega : ⌊normUWeak d r β x⌋₊ + 1 ≤ lag)
      linarith
    refine r_cov_le_of_log_ge hN₀' hη_pos one_pos (by linarith)
      (by exact_mod_cast (hinvM.trans hinv_lt.le)) ?_
    rw [one_mul]; exact Real.log_le_log (inv_pos.mpr hβ) hinv_lt.le
  have hcmp := weak_joint_comparison_bound hX hξ hr₁ hrd hδ0 hδ1 hδ_cov hβ hux_pos huy_pos
    (⌊β ^ (-ε)⌋₊ + 1) (by dsimp [d_tail]; positivity) (by dsimp [d_cross]; positivity)
    hdtail_le hdcross_le
  have hden_pos : 0 < 3 * (K_c + 1) * Mmax ^ 2 + 1 := by positivity
  have hB_fn : ∀ {α : ℝ}, 0 < α → min ε 1 ≤ α → K_c * (Mmax ^ 2 / α * η) < τ / 6 :=
    fun {α} hα hmin ↦ by
    have hη_le : η ≤ (τ / 2) * min ε 1 / (3 * (K_c + 1) * Mmax ^ 2 + 1) := min_le_right _ _
    have hmin_pos : 0 < min ε 1 := lt_min hε_pos one_pos
    have hmul := mul_le_mul_of_nonneg_left hη_le (by positivity : 0 ≤ K_c * (Mmax ^ 2 / min ε 1))
    have heq : K_c * (Mmax ^ 2 / min ε 1) *
        ((τ / 2) * min ε 1 / (3 * (K_c + 1) * Mmax ^ 2 + 1)) =
        (τ / 6) * ((3 * K_c * Mmax ^ 2) / (3 * (K_c + 1) * Mmax ^ 2 + 1)) := by
      field_simp [hmin_pos.ne', hden_pos.ne']; ring
    rw [heq] at hmul
    have hfrac : (3 * K_c * Mmax ^ 2) / (3 * (K_c + 1) * Mmax ^ 2 + 1) < 1 :=
      (div_lt_one hden_pos).mpr (by nlinarith [sq_nonneg Mmax])
    have hlt_min : K_c * (Mmax ^ 2 / min ε 1 * η) < τ / 6 := by
      nlinarith [show 0 < τ / 6 by positivity]
    exact lt_of_le_of_lt (by gcongr) hlt_min
  have hx_piece := weak_tail_piece_lt hK_nn (by linarith : 0 < Real.log β⁻¹) hε_pos hη_pos.le
    (tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))
    (tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))
    (htx_tail.trans (mul_le_mul_of_nonneg_right (le_max_left Mx My) (Real.sqrt_nonneg _)))
    (htx_tail.trans (mul_le_mul_of_nonneg_right (le_max_left Mx My) (Real.sqrt_nonneg _)))
    (hB_fn hε_pos (min_le_left _ _))
  have hy_piece := weak_tail_piece_lt hK_nn (by linarith : 0 < Real.log β⁻¹) hε_pos hη_pos.le
    (tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))
    (tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))
    (hty_tail.trans (mul_le_mul_of_nonneg_right (le_max_right Mx My) (Real.sqrt_nonneg _)))
    (hty_tail.trans (mul_le_mul_of_nonneg_right (le_max_right Mx My) (Real.sqrt_nonneg _)))
    (hB_fn hε_pos (min_le_left _ _))
  have hcross_piece := weak_tail_piece_lt hK_nn (by linarith : 0 < Real.log β⁻¹) one_pos hη_pos.le
    (tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))
    (tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _))
    (htx_cross.trans (mul_le_mul_of_nonneg_right (le_max_left Mx My) (Real.sqrt_nonneg _)))
    (hty_cross.trans (mul_le_mul_of_nonneg_right (le_max_right Mx My) (Real.sqrt_nonneg _)))
    (hB_fn one_pos (min_le_right _ _))
  rw [← sq] at hx_piece hy_piece
  rw [← mul_assoc] at hcross_piece
  rw [Real.dist_eq, sub_zero, abs_abs]
  let Shead : ℝ → ℕ → ℝ := fun z N ↦ (N : ℝ) * ∑' k : ℕ,
    (((⌊normUWeak d r β z⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ (-((2 * (r - 1) : ℕ) : ℝ)) *
      Real.exp (-((r : ℝ) / (1 + δ)) * (((⌊normUWeak d r β z⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ 2)
  let Stail : ℝ → ℝ → ℝ := fun z d_sup ↦ ∑' k : ℕ,
    (((⌊normUWeak d r β z⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ (-((r - 1 : ℕ) : ℝ)) *
      Real.exp (-((r : ℝ) / (2 * (1 + d_sup))) *
        (((⌊normUWeak d r β z⌋₊ + 1 + k : ℕ) : ℝ) * β) ^ 2)
  have hcmp_rw : |P₁.real {ω | -(normUWeak d r β x : EReal) ≤
        firstCrossing β (orderStatSeq hr₁ hrd X) ω ∧
        lastExit β (orderStatSeq hr₁ hrd X) ω ≤ (normUWeak d r β y : EReal)} -
      P₂.real {ω | -(normUWeak d r β x : EReal) ≤
        firstCrossing β (orderStatSeq hr₁ hrd ξ) ω ∧
        lastExit β (orderStatSeq hr₁ hrd ξ) ω ≤ (normUWeak d r β y : EReal)}| ≤
      (K_c * Shead x (⌊β ^ (-ε)⌋₊ + 1) + K_c * Shead y (⌊β ^ (-ε)⌋₊ + 1)) +
        K_c * (d_tail * Stail x d_tail ^ 2) + K_c * (d_tail * Stail y d_tail ^ 2) +
        K_c * d_cross * (Stail x d_cross * Stail y d_cross) := by
    refine hcmp.trans_eq ?_; dsimp [K_c, Shead, Stail]; ring
  have hhead' : K_c * Shead x (⌊β ^ (-ε)⌋₊ + 1) + K_c * Shead y (⌊β ^ (-ε)⌋₊ + 1) < τ / 2 := hhead
  have hx' : K_c * (d_tail * Stail x d_tail ^ 2) < τ / 6 := hx_piece
  have hy' : K_c * (d_tail * Stail y d_tail ^ 2) < τ / 6 := hy_piece
  have hcross' : K_c * d_cross * (Stail x d_cross * Stail y d_cross) < τ / 6 := hcross_piece
  linarith

private theorem tendsto_of_abs_sub_tendsto_zero {α : Type*} {l : Filter α} {f g : α → ℝ} {L : ℝ}
    (hfg : Tendsto (fun a ↦ |f a - g a|) l (𝓝 0)) (hg : Tendsto g l (𝓝 L)) :
    Tendsto f l (𝓝 L) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hsum : Tendsto (fun a ↦ |f a - g a| + ‖g a - L‖) l (𝓝 0) := by
    simpa only [add_zero] using hfg.add (tendsto_iff_norm_sub_tendsto_zero.mp hg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun a ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_sub_le (f a) (g a) L

/-! ### 3. Theorem 2.1 and Corollary 2.1(1): Weakly Dependent Crossing Limits -/

/-- Joint Gumbel limit for the first crossing point and last exit time of weakly dependent
Gaussian order statistics sequences satisfying Berman's condition `r_cov n * log n → 0`. -/
theorem theorem_2_1 {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (hweak : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0)) (x y : ℝ) :
    Tendsto (fun β ↦ P.real {ω | -(normUWeak d r β x : EReal) ≤
          firstCrossing β (orderStatSeq hr₁ hrd X) ω ∧
        lastExit β (orderStatSeq hr₁ hrd X) ω ≤ (normUWeak d r β y : EReal)})
      (𝓝[>] 0) (𝓝 (Real.exp (-(Real.exp (-x) + Real.exp (-y))))) := by
  obtain ⟨_, _, _, ξ, hξ⟩ := exists_iid_isIndepCopyGaussianArray d
  exact tendsto_of_abs_sub_tendsto_zero
    (weak_joint_sub_iid_tendsto_zero hX hξ hr₁ hrd hweak x y) (lemma_3_2 hξ hr₁ hrd x y)

/-- Marginal Gumbel limit for the first crossing point under Berman's condition
`r_cov n * log n → 0`. -/
theorem theorem_2_1_marginal_firstCrossing {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (hweak : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun β ↦ P.real {ω | -(normUWeak d r β x : EReal) ≤
        firstCrossing β (orderStatSeq hr₁ hrd X) ω})
      (𝓝[>] 0) (𝓝 (Real.exp (-Real.exp (-x)))) := by
  obtain ⟨_, _, _, ξ, hξ⟩ := exists_iid_isIndepCopyGaussianArray d
  obtain ⟨hβu, _, _, _⟩ := normUWeak_asymptotic_bounds hr₁ hrd x
  refine tendsto_of_abs_sub_tendsto_zero ?_ (lemma_3_2_marginal_firstCrossing hξ hr₁ hrd x)
  refine (weak_marginal_sub_iid_tendsto_zero hX hξ hr₁ hrd hweak x (-1) (Or.inl rfl)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hβu.eventually_gt_atTop 0] with β (hβ : 0 < β) hβux
  have hux : 0 < normUWeak d r β x := (mul_pos_iff_of_pos_left hβ).mp hβux
  simp only [neg_one_mul, firstCrossing_ge_eq_iInter hux]

/-- Marginal Gumbel limit for the last exit time under Berman's condition `r_cov n * log n → 0`. -/
theorem theorem_2_1_marginal_lastExit {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (hweak : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun β ↦ P.real {ω | lastExit β (orderStatSeq hr₁ hrd X) ω ≤
        (normUWeak d r β y : EReal)})
      (𝓝[>] 0) (𝓝 (Real.exp (-Real.exp (-y)))) := by
  obtain ⟨_, _, _, ξ, hξ⟩ := exists_iid_isIndepCopyGaussianArray d
  obtain ⟨hβu, _, _, _⟩ := normUWeak_asymptotic_bounds hr₁ hrd y
  refine tendsto_of_abs_sub_tendsto_zero ?_ (lemma_3_2_marginal_lastExit hξ hr₁ hrd y)
  refine (weak_marginal_sub_iid_tendsto_zero hX hξ hr₁ hrd hweak y 1 (Or.inr rfl)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hβu.eventually_gt_atTop 0] with β (hβ : 0 < β) hβuy
  have huy : 0 < normUWeak d r β y := (mul_pos_iff_of_pos_left hβ).mp hβuy
  simp only [one_mul, lastExit_le_eq_iInter huy]

/-- Joint Gumbel limit for the first crossing point and last exit time of a single weakly dependent
stationary standardized Gaussian sequence (`d = 1`, `r = 1`) satisfying Berman's condition
`r_cov n * log n → 0`. -/
theorem corollary_2_1_part1 {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsStationaryStdGaussianSeq X P r_cov)
    (hweak : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 0)) (x y : ℝ) :
    Tendsto (fun β ↦ P.real {ω | -(normUWeak 1 1 β x : EReal) ≤ firstCrossing β X ω ∧
        lastExit β X ω ≤ (normUWeak 1 1 β y : EReal)})
      (𝓝[>] 0) (𝓝 (Real.exp (-(Real.exp (-x) + Real.exp (-y))))) := by
  have h := theorem_2_1 hX.toIndepCopyOne le_rfl le_rfl hweak x y
  have hos : orderStatSeq (d := 1) (r := 1) le_rfl le_rfl (fun i _ ↦ X i) = X := by
    ext i ω
    rw [orderStatSeq_full_eq_inf' le_rfl]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  simpa only [hos] using h

end

end Papers.arxiv_2303_01088
