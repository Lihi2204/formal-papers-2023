module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Ziyi Guan, and Tiberiu Mosnoi,
   "Depth-3 Circuits for Inner Product", lipics-mfcs-2023-51, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.51. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_51.Defs
public import Papers.lipics_mfcs_2023_51.CoveringLP
public import Papers.lipics_mfcs_2023_51.UpperBound
public import Papers.lipics_mfcs_2023_51.UpperBoundLemma4
public import Papers.lipics_mfcs_2023_51.Structure
public import Papers.lipics_mfcs_2023_51.Remark9
public import Papers.lipics_mfcs_2023_51.LowerBoundBlocks
public import Papers.lipics_mfcs_2023_51.LowerBound
public import Mathlib.Order.LiminfLimsup

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main theorem (Theorem 1) and concrete circuit witnesses for `lipics-mfcs-2023-51`

This module combines the Section 2 upper bound (`sigmaThreeSize_ipFun_upper`) and the Section 3
lower bound (`sigmaThreeSize_ipFun_lower`) to prove **Theorem 1** of Göös (MFCS 2023):

* `alphaSeq`: normalized exponent `log₂(Σ₃^2(IP_n)) / n` for top fan-in `sigmaThreeSize 2`.
* `gateAlphaSeq`: normalized exponent `log₂(size(Σ₃^2(IP_n))) / n` for total gate count
  `sigmaThreeGateSize 2`.
* `theorem1_alpha_bounds`, `theorem1_numeric`:
  `0.847 < log₂(9 / 5) ≤ liminf α_n ≤ limsup α_n ≤ max(H(p), H(X_p)/2) < 0.9655` at
  `p = 3909 / 10000`.
* `theorem1_gateSize_alpha_bounds`, `theorem1_gateSize_numeric`: the identical asymptotic exponent
  bounds for total gate count `sigmaThreeGateSize 2 (ipFun n)`.
* `sigmaThreeSize_ipFun_one` and `sigmaThreeSize_ipFun_two_le`: concrete compiling witnesses
  showing `Σ₃^2(IP_1) = 1` and `Σ₃^2(IP_2) ≤ 2`.
-/

@[expose] public section

namespace Papers.lipics_mfcs_2023_51

open Cslib Cslib.Logic.PL Cslib.BitString
open Filter Topology

/-! ### 1. Normalized growth exponents and explicit parameter `pOpt` -/

/-- Normalized base-2 exponent `log₂(Σ₃^2(IP_n)) / n` for top fan-in
`sigmaThreeSize 2 (ipFun n)`. -/
noncomputable def alphaSeq (n : ℕ) : ℝ :=
  Real.log (sigmaThreeSize 2 (ipFun n) : ℝ) / ((n : ℝ) * Real.log 2)

/-- Normalized base-2 exponent `log₂(size(Σ₃^2(IP_n))) / n` for total gate count
`sigmaThreeGateSize 2 (ipFun n)`. -/
noncomputable def gateAlphaSeq (n : ℕ) : ℝ :=
  Real.log (sigmaThreeGateSize 2 (ipFun n) : ℝ) / ((n : ℝ) * Real.log 2)

/-- Near-optimal balancing parameter `p₀ = 3909 / 10000 ∈ [1/4, 1/2]` for Theorem 1. -/
noncomputable def pOpt : ℝ := 3909 / 10000

/-- Analytic upper-bound constant `max (H(p₀)) (H(X_{p₀}) / 2)` at `p₀ = 3909 / 10000`. -/
noncomputable def upperAlpha : ℝ :=
  max (binEntropy2 pOpt) ((1 / 2 : ℝ) * xPatternEntropy2 pOpt)

/-- Analytic lower-bound constant `log₂(9 / 5) ≈ 0.847997`. -/
noncomputable def lowerAlpha : ℝ :=
  Real.log (9 / 5 : ℝ) / Real.log 2

/-! ### 2. Numerical bounds on `lowerAlpha` and `upperAlpha` -/

private theorem log2_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem lt_log_div_log2_of_pow_lt {x : ℝ} {a b : ℕ} (hb : 0 < b)
    (hpow : (2 : ℝ) ^ a < x ^ b) : (a : ℝ) / b < Real.log x / Real.log 2 := by
  have hlog2 := log2_pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : Real.log ((2 : ℝ) ^ a) < Real.log (x ^ b) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at h1
  rw [div_lt_div_iff₀ hb' hlog2]
  linarith

private theorem log_div_log2_lt_of_pow_lt {x : ℝ} (hx : 0 < x) {a b : ℕ} (hb : 0 < b)
    (hpow : x ^ b < (2 : ℝ) ^ a) : Real.log x / Real.log 2 < (a : ℝ) / b := by
  have hlog2 := log2_pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : Real.log (x ^ b) < Real.log ((2 : ℝ) ^ a) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at h1
  rw [div_lt_div_iff₀ hlog2 hb']
  linarith

/-- Lower numerical bound `0.847 < log₂(9 / 5)` (indeed `log₂(9 / 5) ≈ 0.847997`). -/
theorem lowerAlpha_gt : (847 / 1000 : ℝ) < lowerAlpha := by
  have hpow : (2 : ℝ) ^ 50 < (9 / 5 : ℝ) ^ 59 := by norm_num
  have hlt := lt_log_div_log2_of_pow_lt (by decide : 0 < 59) hpow
  have hfrac : (847 / 1000 : ℝ) < (50 : ℕ) / (59 : ℕ) := by norm_num
  exact hfrac.trans hlt

/-- Upper numerical bound `H(3909 / 10000) < 0.9655`. -/
theorem binEntropy2_pOpt_lt : binEntropy2 pOpt < 9655 / 10000 := by
  have h1 : Real.log (10000 / 3909 : ℝ) / Real.log 2 < (145 : ℕ) / (107 : ℕ) :=
    log_div_log2_lt_of_pow_lt (by norm_num) (by decide) (by norm_num)
  have h2 : Real.log (10000 / 6091 : ℝ) / Real.log 2 < (103 : ℕ) / (144 : ℕ) :=
    log_div_log2_lt_of_pow_lt (by norm_num) (by decide) (by norm_num)
  have hform : binEntropy2 pOpt =
      (3909 / 10000 : ℝ) * (Real.log (10000 / 3909 : ℝ) / Real.log 2) +
        (6091 / 10000 : ℝ) * (Real.log (10000 / 6091 : ℝ) / Real.log 2) := by
    rw [binEntropy2_eq_div, Real.binEntropy, pOpt]
    have hinv1 : (3909 / 10000 : ℝ)⁻¹ = 10000 / 3909 := by norm_num
    have hinv2 : (1 - (3909 / 10000 : ℝ))⁻¹ = 10000 / 6091 := by norm_num
    have hsub : (1 : ℝ) - 3909 / 10000 = 6091 / 10000 := by norm_num
    rw [hinv1, hinv2, hsub]
    ring
  rw [hform]
  push_cast at h1 h2
  nlinarith

/-- Upper numerical bound `(1 / 2) * H(X_{3909 / 10000}) < 0.9655`. -/
theorem half_xPatternEntropy2_pOpt_lt : (1 / 2 : ℝ) * xPatternEntropy2 pOpt < 9655 / 10000 := by
  have h1 : Real.log (10000 / 3909 : ℝ) / Real.log 2 < (145 : ℕ) / (107 : ℕ) :=
    log_div_log2_lt_of_pow_lt (by norm_num) (by decide) (by norm_num)
  have h2 : Real.log (10000 / 6091 : ℝ) / Real.log 2 < (103 : ℕ) / (144 : ℕ) :=
    log_div_log2_lt_of_pow_lt (by norm_num) (by decide) (by norm_num)
  have h3 : Real.log (3 : ℝ) / Real.log 2 < (233 : ℕ) / (147 : ℕ) :=
    log_div_log2_lt_of_pow_lt (by norm_num) (by decide) (by norm_num)
  have hform : xPatternEntropy2 pOpt =
      (6091 / 10000 : ℝ) * (Real.log (3 : ℝ) / Real.log 2) +
        (3909 / 10000 : ℝ) * (Real.log (10000 / 3909 : ℝ) / Real.log 2) +
        (6091 / 10000 : ℝ) * (Real.log (10000 / 6091 : ℝ) / Real.log 2) := by
    rw [xPatternEntropy2_eq_div, Real.qaryEntropy, Real.binEntropy, pOpt]
    have hsub : (1 : ℝ) - 3909 / 10000 = 6091 / 10000 := by norm_num
    have hsub2 : (1 : ℝ) - 6091 / 10000 = 3909 / 10000 := by norm_num
    have hinv1 : (3909 / 10000 : ℝ)⁻¹ = 10000 / 3909 := by norm_num
    have hinv2 : (6091 / 10000 : ℝ)⁻¹ = 10000 / 6091 := by norm_num
    rw [show (((4 : ℕ) - 1 : ℤ) : ℝ) = 3 by norm_num, hsub, hsub2, hinv1, hinv2]
    ring
  rw [hform]
  push_cast at h1 h2 h3
  nlinarith

/-- Combined upper numerical bound `upperAlpha < 0.9655`. -/
theorem upperAlpha_lt : upperAlpha < 9655 / 10000 :=
  max_lt binEntropy2_pOpt_lt half_xPatternEntropy2_pOpt_lt

/-! ### 3. Pointwise sandwich bounds and asymptotic limits -/

private theorem tendsto_const_div_mul_log2 (c : ℝ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ) * Real.log 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (c / Real.log 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (c / Real.log 2)
  refine h1.congr fun n => ?_
  rw [div_div, mul_comm (Real.log 2)]

private theorem tendsto_log_poly_div_mul_log2 (C : ℝ) (hC : 0 < C) (d : ℕ) :
    Tendsto (fun n : ℕ => Real.log (C * ((n : ℝ) + 1) ^ d) / ((n : ℝ) * Real.log 2))
      atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      h0.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)
      rw [add_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    have hmul := hcomp.mul hratio
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
  have hsum : Tendsto (fun n : ℕ =>
      Real.log C / ((n : ℝ) * Real.log 2) +
        ((d : ℝ) / Real.log 2) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 (0 + 0)) :=
    (tendsto_const_div_mul_log2 (Real.log C)).add
      (by simpa [mul_zero] using hlog_div.const_mul ((d : ℝ) / Real.log 2))
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.log_mul hC.ne' (by positivity), Real.log_pow]
  have hlog2 : Real.log 2 ≠ 0 := log2_pos.ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hlog2, hn0]

private theorem alphaSeq_lower_pointwise {n : ℕ} (hn : 1 ≤ n) :
    Real.log (4 / 9 : ℝ) / ((n : ℝ) * Real.log 2) + lowerAlpha ≤ alphaSeq n := by
  have hsz := sigmaThreeSize_ipFun_lower hn
  have hlhs_pos : (0 : ℝ) < (4 / 9 : ℝ) * (9 / 5 : ℝ) ^ n := by positivity
  have hlog := Real.log_le_log hlhs_pos hsz
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  have hdenom : (0 : ℝ) < (n : ℝ) * Real.log 2 := mul_pos (by exact_mod_cast hn) log2_pos
  have hdiv := div_le_div_of_nonneg_right hlog hdenom.le
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hlog2 : Real.log 2 ≠ 0 := log2_pos.ne'
  have heq : (Real.log (4 / 9 : ℝ) + (n : ℝ) * Real.log (9 / 5 : ℝ)) / ((n : ℝ) * Real.log 2) =
      Real.log (4 / 9 : ℝ) / ((n : ℝ) * Real.log 2) + lowerAlpha := by
    rw [lowerAlpha]
    field_simp [hn0, hlog2]
  rwa [heq] at hdiv

private theorem sigmaThreeSize_ipFun_upper_poly {n : ℕ} (hn : 1 ≤ n) :
    (sigmaThreeSize 2 (ipFun n) : ℝ) ≤
      (450 * ((n : ℝ) + 1) ^ 9) * (2 : ℝ) ^ ((n : ℝ) * upperAlpha) := by
  have hup := sigmaThreeSize_ipFun_upper hn (p := pOpt) (by norm_num [pOpt]) (by norm_num [pOpt])
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2_ge : (1 : ℝ) ≤ 2 := by norm_num
  have hpow1 : (2 : ℝ) ^ ((n : ℝ) * binEntropy2 pOpt) ≤ (2 : ℝ) ^ ((n : ℝ) * upperAlpha) :=
    Real.rpow_le_rpow_of_exponent_le h2_ge
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  have hpow2 : (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 pOpt) ≤
      (2 : ℝ) ^ ((n : ℝ) * upperAlpha) := by
    refine Real.rpow_le_rpow_of_exponent_le h2_ge ?_
    have hmul : ((n : ℝ) / 2) * xPatternEntropy2 pOpt =
        (n : ℝ) * ((1 / 2 : ℝ) * xPatternEntropy2 pOpt) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have he_lt : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 := Real.log_le_log (by norm_num) h1
    rwa [Real.log_exp] at h2
  have hlin : 1 + ((n + n : ℕ) : ℝ) * Real.log 2 ≤ 2 * ((n : ℝ) + 1) := by
    push_cast
    nlinarith
  have hpoly :
      1 + 16 * (n : ℝ) ^ 4 * (1 + ((n + n : ℕ) : ℝ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
          (3 * Real.exp 1 * n) ≤
        450 * ((n : ℝ) + 1) ^ 9 := by
    have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hnp : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have h1 : (n : ℝ) ^ 4 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) hn_le 4
    have h2 : (3 * Real.exp 1 * (n : ℝ)) ≤ 9 * ((n : ℝ) + 1) := by nlinarith
    have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 9 := one_le_pow₀ (by linarith)
    have hprod :
        16 * (n : ℝ) ^ 4 * (1 + ((n + n : ℕ) : ℝ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
            (3 * Real.exp 1 * (n : ℝ)) ≤
          16 * ((n : ℝ) + 1) ^ 4 * (2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 3 *
            (9 * ((n : ℝ) + 1)) := by
      have ha : 16 * (n : ℝ) ^ 4 ≤ 16 * ((n : ℝ) + 1) ^ 4 := by linarith
      have hb : 16 * (n : ℝ) ^ 4 * (1 + ((n + n : ℕ) : ℝ) * Real.log 2) ≤
          16 * ((n : ℝ) + 1) ^ 4 * (2 * ((n : ℝ) + 1)) :=
        mul_le_mul ha hlin (by positivity) (by positivity)
      have hc : 16 * (n : ℝ) ^ 4 * (1 + ((n + n : ℕ) : ℝ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) ≤
          16 * ((n : ℝ) + 1) ^ 4 * (2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 3 :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      exact mul_le_mul hc h2 (by positivity) (by positivity)
    have hring : 16 * ((n : ℝ) + 1) ^ 4 * (2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 3 *
        (9 * ((n : ℝ) + 1)) = 288 * ((n : ℝ) + 1) ^ 9 := by ring
    linarith
  calc (sigmaThreeSize 2 (ipFun n) : ℝ)
      ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropy2 pOpt) +
          16 * (n : ℝ) ^ 4 * (1 + ((n + n : ℕ) : ℝ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
            (3 * Real.exp 1 * n) * (2 : ℝ) ^ (((n : ℝ) / 2) * xPatternEntropy2 pOpt) := hup
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * upperAlpha) +
          16 * (n : ℝ) ^ 4 * (1 + ((n + n : ℕ) : ℝ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
            (3 * Real.exp 1 * n) * (2 : ℝ) ^ ((n : ℝ) * upperAlpha) := by
        gcongr
    _ = (1 + 16 * (n : ℝ) ^ 4 * (1 + ((n + n : ℕ) : ℝ) * Real.log 2) * ((n + 1 : ℝ) ^ 3) *
          (3 * Real.exp 1 * n)) * (2 : ℝ) ^ ((n : ℝ) * upperAlpha) := by ring
    _ ≤ (450 * ((n : ℝ) + 1) ^ 9) * (2 : ℝ) ^ ((n : ℝ) * upperAlpha) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)

private theorem alphaSeq_upper_pointwise {n : ℕ} (hn : 1 ≤ n) :
    alphaSeq n ≤ Real.log (450 * ((n : ℝ) + 1) ^ 9) / ((n : ℝ) * Real.log 2) + upperAlpha := by
  have hsz_pos : (0 : ℝ) < (sigmaThreeSize 2 (ipFun n) : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (4 / 9 : ℝ) * (9 / 5 : ℝ) ^ n)
      (sigmaThreeSize_ipFun_lower hn)
  have hup := sigmaThreeSize_ipFun_upper_poly hn
  have hlog := Real.log_le_log hsz_pos hup
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num)] at hlog
  have hdenom : (0 : ℝ) < (n : ℝ) * Real.log 2 := mul_pos (by exact_mod_cast hn) log2_pos
  have hdiv := div_le_div_of_nonneg_right hlog hdenom.le
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hlog2 : Real.log 2 ≠ 0 := log2_pos.ne'
  have heq : (Real.log (450 * ((n : ℝ) + 1) ^ 9) + (n : ℝ) * upperAlpha * Real.log 2) /
      ((n : ℝ) * Real.log 2) =
      Real.log (450 * ((n : ℝ) + 1) ^ 9) / ((n : ℝ) * Real.log 2) + upperAlpha := by
    field_simp [hn0, hlog2]
  rwa [heq] at hdiv

private theorem liminf_ge_and_limsup_le_of_sandwich {u l r : ℕ → ℝ} {L R : ℝ}
    (hl : Tendsto l atTop (𝓝 L)) (hr : Tendsto r atTop (𝓝 R))
    (hlo : ∀ᶠ n in atTop, l n ≤ u n) (hhi : ∀ᶠ n in atTop, u n ≤ r n) :
    L ≤ liminf u atTop ∧ liminf u atTop ≤ limsup u atTop ∧ limsup u atTop ≤ R := by
  have hl_bnd : IsBoundedUnder (· ≥ ·) atTop l := hl.isBoundedUnder_ge
  have hr_bnd : IsBoundedUnder (· ≤ ·) atTop r := hr.isBoundedUnder_le
  have hu_bnd_ge : IsBoundedUnder (· ≥ ·) atTop u := by
    obtain ⟨b, hb⟩ := hl_bnd
    rw [Filter.eventually_map] at hb
    refine ⟨b, Filter.eventually_map.2 ?_⟩
    filter_upwards [hb, hlo] with n h1 h2
    exact le_trans h1 h2
  have hu_bnd_le : IsBoundedUnder (· ≤ ·) atTop u := by
    obtain ⟨b, hb⟩ := hr_bnd
    rw [Filter.eventually_map] at hb
    refine ⟨b, Filter.eventually_map.2 ?_⟩
    filter_upwards [hb, hhi] with n h1 h2
    exact le_trans h2 h1
  have hu_cob_ge : IsCoboundedUnder (· ≥ ·) atTop u :=
    hu_bnd_le.isCoboundedUnder_ge
  have hu_cob_le : IsCoboundedUnder (· ≤ ·) atTop u :=
    hu_bnd_ge.isCoboundedUnder_le
  refine ⟨?_, liminf_le_limsup hu_bnd_le hu_bnd_ge, ?_⟩
  · rw [← hl.liminf_eq]
    exact liminf_le_liminf hlo hl_bnd hu_cob_ge
  · rw [← hr.limsup_eq]
    exact limsup_le_limsup hhi hu_cob_le hr_bnd

/-! ### 4. Theorem 1 (top fan-in and total gate count) -/

/-- **Theorem 1** (analytic form): the asymptotic exponent `α_n = log₂(Σ₃^2(IP_n)) / n` satisfies
`log₂(9 / 5) ≤ liminf α_n ≤ limsup α_n ≤ max(H(3909/10000), H(X_{3909/10000}) / 2)`. -/
theorem theorem1_alpha_bounds :
    lowerAlpha ≤ liminf alphaSeq atTop ∧
      liminf alphaSeq atTop ≤ limsup alphaSeq atTop ∧
      limsup alphaSeq atTop ≤ upperAlpha := by
  have hl : Tendsto (fun n : ℕ => Real.log (4 / 9 : ℝ) / ((n : ℝ) * Real.log 2) + lowerAlpha)
      atTop (𝓝 lowerAlpha) := by
    simpa [zero_add] using (tendsto_const_div_mul_log2 (Real.log (4 / 9 : ℝ))).add
      (tendsto_const_nhds (x := lowerAlpha))
  have hr : Tendsto (fun n : ℕ =>
      Real.log (450 * ((n : ℝ) + 1) ^ 9) / ((n : ℝ) * Real.log 2) + upperAlpha)
      atTop (𝓝 upperAlpha) := by
    simpa [zero_add] using (tendsto_log_poly_div_mul_log2 450 (by norm_num) 9).add
      (tendsto_const_nhds (x := upperAlpha))
  exact liminf_ge_and_limsup_le_of_sandwich hl hr
    (by filter_upwards [eventually_ge_atTop 1] with n hn; exact alphaSeq_lower_pointwise hn)
    (by filter_upwards [eventually_ge_atTop 1] with n hn; exact alphaSeq_upper_pointwise hn)

/-- **Theorem 1** (numerical form): `0.847 < liminf α_n ≤ limsup α_n < 0.9655`. -/
theorem theorem1_numeric :
    (847 / 1000 : ℝ) < liminf alphaSeq atTop ∧
      liminf alphaSeq atTop ≤ limsup alphaSeq atTop ∧
      limsup alphaSeq atTop < 9655 / 10000 := by
  obtain ⟨hlo, hmid, hhi⟩ := theorem1_alpha_bounds
  exact ⟨lowerAlpha_gt.trans_le hlo, hmid, hhi.trans_lt upperAlpha_lt⟩

/-- **Theorem 1** for total gate count `sigmaThreeGateSize 2 (ipFun n)` (analytic form). -/
theorem theorem1_gateSize_alpha_bounds :
    lowerAlpha ≤ liminf gateAlphaSeq atTop ∧
      liminf gateAlphaSeq atTop ≤ limsup gateAlphaSeq atTop ∧
      limsup gateAlphaSeq atTop ≤ upperAlpha := by
  have hl : Tendsto (fun n : ℕ => Real.log (4 / 9 : ℝ) / ((n : ℝ) * Real.log 2) + lowerAlpha)
      atTop (𝓝 lowerAlpha) := by
    simpa [zero_add] using (tendsto_const_div_mul_log2 (Real.log (4 / 9 : ℝ))).add
      (tendsto_const_nhds (x := lowerAlpha))
  have hr : Tendsto (fun n : ℕ =>
      Real.log (13500 * ((n : ℝ) + 1) ^ 11) / ((n : ℝ) * Real.log 2) + upperAlpha)
      atTop (𝓝 upperAlpha) := by
    simpa [zero_add] using (tendsto_log_poly_div_mul_log2 13500 (by norm_num) 11).add
      (tendsto_const_nhds (x := upperAlpha))
  refine liminf_ge_and_limsup_le_of_sandwich hl hr ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hle_gate : (sigmaThreeSize 2 (ipFun n) : ℝ) ≤ (sigmaThreeGateSize 2 (ipFun n) : ℝ) := by
      have h1 := sigmaThreeSize_add_one_le_sigmaThreeGateSize (ipFun n)
      exact_mod_cast (show sigmaThreeSize 2 (ipFun n) ≤ sigmaThreeGateSize 2 (ipFun n) by omega)
    have hsz_pos : (0 : ℝ) < (sigmaThreeSize 2 (ipFun n) : ℝ) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (4 / 9 : ℝ) * (9 / 5 : ℝ) ^ n)
        (sigmaThreeSize_ipFun_lower hn)
    have hlog := Real.log_le_log hsz_pos hle_gate
    have hdenom : (0 : ℝ) < (n : ℝ) * Real.log 2 := mul_pos (by exact_mod_cast hn) log2_pos
    exact (alphaSeq_lower_pointwise hn).trans (div_le_div_of_nonneg_right hlog hdenom.le)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hgate_le : (sigmaThreeGateSize 2 (ipFun n) : ℝ) ≤
        1 + (((2 * (n + n) + 1 : ℕ) : ℝ) ^ 2 + 2) * (sigmaThreeSize 2 (ipFun n) : ℝ) := by
      exact_mod_cast sigmaThreeGateSize_le_mul_sigmaThreeSize (ipFun n)
    have hsz_ge_one : (1 : ℝ) ≤ (sigmaThreeSize 2 (ipFun n) : ℝ) := by
      have hpos : 0 < sigmaThreeSize 2 (ipFun n) := by
        by_contra h0
        have heq0 : sigmaThreeSize 2 (ipFun n) = 0 := by omega
        have hlo := sigmaThreeSize_ipFun_lower hn
        rw [heq0, Nat.cast_zero] at hlo
        linarith [show (0 : ℝ) < (4 / 9 : ℝ) * (9 / 5 : ℝ) ^ n by positivity]
      exact_mod_cast hpos
    have hpoly_fac : 1 + (((2 * (n + n) + 1 : ℕ) : ℝ) ^ 2 + 2) ≤ 30 * ((n : ℝ) + 1) ^ 2 := by
      push_cast
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hgate_bound : (sigmaThreeGateSize 2 (ipFun n) : ℝ) ≤
        (13500 * ((n : ℝ) + 1) ^ 11) * (2 : ℝ) ^ ((n : ℝ) * upperAlpha) := by
      have h1 : (sigmaThreeGateSize 2 (ipFun n) : ℝ) ≤
          (1 + (((2 * (n + n) + 1 : ℕ) : ℝ) ^ 2 + 2)) * (sigmaThreeSize 2 (ipFun n) : ℝ) := by
        nlinarith
      have h2 := sigmaThreeSize_ipFun_upper_poly hn
      calc (sigmaThreeGateSize 2 (ipFun n) : ℝ)
          ≤ (30 * ((n : ℝ) + 1) ^ 2) * (sigmaThreeSize 2 (ipFun n) : ℝ) :=
            h1.trans (mul_le_mul_of_nonneg_right hpoly_fac (by positivity))
        _ ≤ (30 * ((n : ℝ) + 1) ^ 2) *
              ((450 * ((n : ℝ) + 1) ^ 9) * (2 : ℝ) ^ ((n : ℝ) * upperAlpha)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (13500 * ((n : ℝ) + 1) ^ 11) * (2 : ℝ) ^ ((n : ℝ) * upperAlpha) := by ring
    have hgate_pos : (0 : ℝ) < (sigmaThreeGateSize 2 (ipFun n) : ℝ) := by
      have h1 := sigmaThreeSize_add_one_le_sigmaThreeGateSize (ipFun n)
      exact_mod_cast (show 0 < sigmaThreeGateSize 2 (ipFun n) by omega)
    have hlog := Real.log_le_log hgate_pos hgate_bound
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num)] at hlog
    have hdenom : (0 : ℝ) < (n : ℝ) * Real.log 2 := mul_pos (by exact_mod_cast hn) log2_pos
    have hdiv := div_le_div_of_nonneg_right hlog hdenom.le
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hlog2 : Real.log 2 ≠ 0 := log2_pos.ne'
    have heq : (Real.log (13500 * ((n : ℝ) + 1) ^ 11) + (n : ℝ) * upperAlpha * Real.log 2) /
        ((n : ℝ) * Real.log 2) =
        Real.log (13500 * ((n : ℝ) + 1) ^ 11) / ((n : ℝ) * Real.log 2) + upperAlpha := by
      field_simp [hn0, hlog2]
    rwa [heq] at hdiv

/-- **Theorem 1** for total gate count `sigmaThreeGateSize 2 (ipFun n)` (numerical form). -/
theorem theorem1_gateSize_numeric :
    (847 / 1000 : ℝ) < liminf gateAlphaSeq atTop ∧
      liminf gateAlphaSeq atTop ≤ limsup gateAlphaSeq atTop ∧
      limsup gateAlphaSeq atTop < 9655 / 10000 := by
  obtain ⟨hlo, hmid, hhi⟩ := theorem1_gateSize_alpha_bounds
  exact ⟨lowerAlpha_gt.trans_le hlo, hmid, hhi.trans_lt upperAlpha_lt⟩

/-! ### 5. Concrete small-`n` witnesses (joint non-vacuity) -/

/-- Exact $\Sigma_3^2$ top fan-in for `IP_1`: `sigmaThreeSize 2 (ipFun 1) = 1`. -/
theorem sigmaThreeSize_ipFun_one : sigmaThreeSize 2 (ipFun 1) = 1 := by
  have hle : sigmaThreeSize 2 (ipFun 1) ≤ 1 := by
    let φ : CNF (Fin (1 + 1)) := [[(Fin.castAdd 1 0, true)], [(Fin.natAdd 1 0, true)]]
    have hsig : IsSigmaThree 2 (ipFun 1) [φ] := by
      refine ⟨fun ψ hψ => ?_, fun z => ?_⟩
      · simp only [List.mem_singleton] at hψ
        subst hψ
        intro c hc
        simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp
      · simp only [List.any_cons, List.any_nil, Bool.or_false, φ, CNF.eval_cons, CNF.eval_nil,
          Clause.eval_cons, Clause.eval_nil, Literal.eval, Bool.and_true, Bool.or_false,
          ipFun_eq_dotProduct, dotProduct, Fin.sum_univ_one, fstBits_apply, sndBits_apply]
        cases z (Fin.castAdd 1 0) <;> cases z (Fin.natAdd 1 0) <;> decide
    exact Nat.sInf_le ⟨[φ], hsig, rfl⟩
  have hge : 1 ≤ sigmaThreeSize 2 (ipFun 1) := by
    by_contra hlt
    have h0 : sigmaThreeSize 2 (ipFun 1) = 0 := by omega
    have hlo := sigmaThreeSize_ipFun_lower (n := 1) le_rfl
    rw [h0, Nat.cast_zero] at hlo
    norm_num at hlo
  omega

/-- Concrete $\Sigma_3^2$ circuit of top fan-in `2` computing `IP_2`. -/
theorem sigmaThreeSize_ipFun_two_le : sigmaThreeSize 2 (ipFun 2) ≤ 2 := by
  let x0 : Fin (2 + 2) := Fin.castAdd 2 0
  let x1 : Fin (2 + 2) := Fin.castAdd 2 1
  let y0 : Fin (2 + 2) := Fin.natAdd 2 0
  let y1 : Fin (2 + 2) := Fin.natAdd 2 1
  let φ₁ : CNF (Fin (2 + 2)) := [[(x0, true)], [(y0, true)], [(x1, false), (y1, false)]]
  let φ₂ : CNF (Fin (2 + 2)) := [[(x0, false), (y0, false)], [(x1, true)], [(y1, true)]]
  have hsig : IsSigmaThree 2 (ipFun 2) [φ₁, φ₂] := by
    refine ⟨fun ψ hψ => ?_, fun z => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl <;>
      · intro c hc
        simp only [φ₁, φ₂, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> simp
    · simp only [List.any_cons, List.any_nil, Bool.or_false, φ₁, φ₂, CNF.eval_cons, CNF.eval_nil,
        Clause.eval_cons, Clause.eval_nil, Literal.eval, Bool.and_true, Bool.or_false,
        ipFun_eq_dotProduct, dotProduct, Fin.sum_univ_two, fstBits_apply, sndBits_apply]
      change (z x0 * z y0 + z x1 * z y1) =
        ((z x0 == true && (z y0 == true && (z x1 == false || z y1 == false))) ||
          ((z x0 == false || z y0 == false) && (z x1 == true && z y1 == true)))
      cases z x0 <;> cases z x1 <;> cases z y0 <;> cases z y1 <;> decide
  exact Nat.sInf_le ⟨[φ₁, φ₂], hsig, rfl⟩

end Papers.lipics_mfcs_2023_51
