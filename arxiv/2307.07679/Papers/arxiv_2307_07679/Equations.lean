module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v3),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear Exponent Equations and Parameter Conditions for Matching Pursuit

This file formalizes the nonlinear exponent equations and parameter inequalities appearing in
Klusowski and Siegel's sharp lower bound for matching pursuit (the pure greedy algorithm):
1. The Sil'nichenko nonlinear equation with shrinkage parameter `s` and at `s = 1`, together with
   the change of variables `γ = (1 - 2β) / β`, `β = 1 / (2 + γ)`, `α = γ / (2(2 + γ))` relating
   the Sil'nichenko root `γ* > 1` to the root `β* ∈ (0, 1/2)` of the `β`-condition.
2. Strict convexity of the logarithmic profile
   `ψ(β) = β * log (β / (1 - β)) + 2 * log (1 - β) - log (1 - 2β)` on `(0, 1/2)`, its right
   limit `0` at `0`, explicit rational brackets `5/16 < β* < 7/22`, uniqueness of `β*` and `γ*`,
   and the sharp characterization `betaCondition β ↔ β < β*` for `β ∈ (0, 1/2)`.
3. The critical parameter `τ*(β) = ((1 - 2β) / (1 - β)^2)^(1 / β)`, the normalization constant
   `c(β, τ) = β^2 / ((1 - 2β) * (τ^(-β) - 1))`, and the three parameter inequalities for the
   integral-equation construction, together with their strict satisfaction on a left neighborhood
   of `τ*(β)` whenever `0 < β` and `betaCondition β`.

## Main declarations

* Nonlinear exponent equations and coordinate maps (`Papers.«arxiv-2307.07679»`):
  `silnichenkoShrinkageEq`, `silnichenkoShrinkageEq_def`, `silnichenkoShrinkageEq_iff`,
  `silnichenkoEq`, `silnichenkoEq_def`, `silnichenkoEq_iff`,
  `betaCondition`, `betaCondition_def`, `betaCondition_iff`,
  `betaConditionEq`, `betaConditionEq_def`, `betaConditionEq_iff`,
  `gammaOfBeta`, `gammaOfBeta_def`, `betaOfGamma`, `betaOfGamma_def`,
  `alphaOfGamma`, `alphaOfGamma_def`, `alphaOfGamma_eq_half_sub_betaOfGamma`,
  `betaOfGamma_gammaOfBeta`, `gammaOfBeta_betaOfGamma`,
  `silnichenkoEq_gammaOfBeta_iff`, `silnichenkoEq_iff_betaConditionEq_betaOfGamma`.
* Logarithmic profile, unique roots, and numerical brackets (`Papers.«arxiv-2307.07679»`):
  `betaLogProfile`, `betaLogProfile_def`, `strictConvexOn_betaLogProfile`,
  `tendsto_betaLogProfile_zero_right`, `betaLogProfile_one_fourth_neg`,
  `betaLogProfile_five_sixteenths_neg`, `betaLogProfile_seven_twentyseconds_pos`,
  `betaLogProfile_one_third_pos`, `existsUnique_betaStar`, `betaStar`, `betaStar_def`,
  `betaStar_pos`, `betaStar_lt_one_third`, `betaStar_lt_half`, `five_sixteenths_lt_betaStar`,
  `betaStar_lt_seven_twentyseconds`, `betaConditionEq_betaStar`, `betaCondition_iff_lt_betaStar`,
  `existsUnique_gammaStar`, `gammaStar`, `gammaStar_def`, `gammaStar_gt_one`,
  `silnichenkoEq_gammaStar`, `betaStar_eq_betaOfGamma_gammaStar`,
  `alphaStar`, `alphaStar_def`, `alphaStar_eq_half_sub_betaStar`, `alphaStar_pos`,
  `alphaStar_lt_half`.
* Parameter inequalities near `τ*(β)` (`Papers.«arxiv-2307.07679»`):
  `tauStar`, `tauStar_def`, `tauStar_pos`, `tauStar_lt_one`, `tauStar_rpow_neg_beta`,
  `cParam`, `cParam_def`, `cParam_pos`, `cParam_tauStar_eq_one`, `cParam_lt_one_iff`,
  `paramCond2LHS`, `paramCond2LHS_def`, `paramCond3LHS`, `paramCond3LHS_def`,
  `beta_mul_one_sub_rpow_lt_one`, `one_sub_rpow_inv_lt_one`, `paramCond2LHS_tauStar`,
  `paramCond3LHS_tauStar_rpow_beta`, `paramCond3LHS_tauStar_lt_one`,
  `continuousAt_cParam_tauStar`, `continuousAt_cParam_mul_rpow_tauStar`,
  `eventually_tau_param_conditions`, `exists_tau_param_conditions`.

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v3`):
* `gamma-equation` (line 233): `silnichenkoEq`, `existsUnique_gammaStar`, `gammaStar`,
  `alphaStar`.
* `gamma-equation-s` (line 241): `silnichenkoShrinkageEq`.
* `beta-condition` (line 283): `betaCondition`, `betaConditionEq`, `existsUnique_betaStar`,
  `betaStar`, `betaCondition_iff_lt_betaStar`.
* `eq-192` (line 287): `gammaOfBeta`, `betaOfGamma`, `alphaOfGamma`,
  `alphaOfGamma_eq_half_sub_betaOfGamma`, `betaOfGamma_gammaOfBeta`, `gammaOfBeta_betaOfGamma`,
  `silnichenkoEq_gammaOfBeta_iff`, `silnichenkoEq_iff_betaConditionEq_betaOfGamma`.
* `equation-for-c` (line 1174): `cParam`.
* `parameter-conditions-1` (line 1182): `cParam_lt_one_iff`, `tauStar`.
* `parameter-conditions-2` (line 1190): `paramCond2LHS`, `paramCond2LHS_tauStar`.
* `parameter-conditions-3` (line 1193): `paramCond3LHS`, `paramCond3LHS_tauStar_lt_one`.
* `eq-1101` (line 1197): `cParam_lt_one_iff`, `tauStar_rpow_neg_beta`.
* `eq-1105` (line 1201): `beta_mul_one_sub_rpow_lt_one`, `one_sub_rpow_inv_lt_one`,
  `paramCond2LHS_tauStar` (exact evaluation of `paramCond2LHS β (tauStar β)` is
  `-(1 - β)^(1/β)`, so `> -1` is equivalent to `(1 - β)^(1/β) < 1`, which holds on `(0, 1/2)` and
  also implies `β (1 - β)^(1/β) < 1`).
* `eq-1109` (line 1205): `paramCond3LHS_tauStar_rpow_beta`, `paramCond3LHS_tauStar_lt_one`,
  `eventually_tau_param_conditions`, `exists_tau_param_conditions`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2307_07679

/-! ### 1. Nonlinear Exponent Equations and Coordinate Maps -/

/-- Sil'nichenko's nonlinear equation with shrinkage parameter `s` for the convergence exponent
parameter `γ`: `(1 + γ)^(1 / (2 + γ)) * (1 + 1 / (1 + γ)) - 1 - (2 - s) / γ = 0`. -/
def silnichenkoShrinkageEq (s γ : ℝ) : Prop :=
  (1 + γ) ^ (1 / (2 + γ)) * (1 + 1 / (1 + γ)) - 1 - (2 - s) / γ = 0

/-- Definitional equation for `silnichenkoShrinkageEq`. -/
theorem silnichenkoShrinkageEq_def (s γ : ℝ) :
    silnichenkoShrinkageEq s γ =
      ((1 + γ) ^ (1 / (2 + γ)) * (1 + 1 / (1 + γ)) - 1 - (2 - s) / γ = 0) := rfl

/-- Characterization of `silnichenkoShrinkageEq`. -/
@[simp, grind =]
theorem silnichenkoShrinkageEq_iff {s γ : ℝ} :
    silnichenkoShrinkageEq s γ ↔
      (1 + γ) ^ (1 / (2 + γ)) * (1 + 1 / (1 + γ)) - 1 - (2 - s) / γ = 0 := Iff.rfl

/-- Sil'nichenko's nonlinear equation for standard matching pursuit (`s = 1`):
`(1 + γ)^(1 / (2 + γ)) * (1 + 1 / (1 + γ)) - 1 - 1 / γ = 0`. -/
def silnichenkoEq (γ : ℝ) : Prop :=
  silnichenkoShrinkageEq 1 γ

/-- Definitional equation for `silnichenkoEq`. -/
theorem silnichenkoEq_def (γ : ℝ) :
    silnichenkoEq γ = silnichenkoShrinkageEq 1 γ := rfl

/-- Characterization of `silnichenkoEq`. -/
@[simp, grind =]
theorem silnichenkoEq_iff {γ : ℝ} :
    silnichenkoEq γ ↔
      (1 + γ) ^ (1 / (2 + γ)) * (1 + 1 / (1 + γ)) - 1 - 1 / γ = 0 := by
  simp only [silnichenkoEq, silnichenkoShrinkageEq]
  norm_num

/-- Strict inequality condition on `β ∈ (0, 1/2)` ensuring the matching-pursuit lower-bound
construction succeeds: `(β / (1 - β))^β * ((1 - β)^2 / (1 - 2β)) < 1`. -/
def betaCondition (β : ℝ) : Prop :=
  (β / (1 - β)) ^ β * ((1 - β) ^ 2 / (1 - 2 * β)) < 1

/-- Definitional equation for `betaCondition`. -/
theorem betaCondition_def (β : ℝ) :
    betaCondition β = ((β / (1 - β)) ^ β * ((1 - β) ^ 2 / (1 - 2 * β)) < 1) := rfl

/-- Characterization of `betaCondition`. -/
@[simp, grind =]
theorem betaCondition_iff {β : ℝ} :
    betaCondition β ↔ (β / (1 - β)) ^ β * ((1 - β) ^ 2 / (1 - 2 * β)) < 1 := Iff.rfl

/-- Equality boundary of `betaCondition`:
`(β / (1 - β))^β * ((1 - β)^2 / (1 - 2β)) = 1`. -/
def betaConditionEq (β : ℝ) : Prop :=
  (β / (1 - β)) ^ β * ((1 - β) ^ 2 / (1 - 2 * β)) = 1

/-- Definitional equation for `betaConditionEq`. -/
theorem betaConditionEq_def (β : ℝ) :
    betaConditionEq β = ((β / (1 - β)) ^ β * ((1 - β) ^ 2 / (1 - 2 * β)) = 1) := rfl

/-- Characterization of `betaConditionEq`. -/
@[simp, grind =]
theorem betaConditionEq_iff {β : ℝ} :
    betaConditionEq β ↔ (β / (1 - β)) ^ β * ((1 - β) ^ 2 / (1 - 2 * β)) = 1 := Iff.rfl

/-- Change of variables from `β` to Sil'nichenko's parameter `γ = (1 - 2β) / β`. -/
noncomputable def gammaOfBeta (β : ℝ) : ℝ :=
  (1 - 2 * β) / β

/-- Definitional equation for `gammaOfBeta`. -/
theorem gammaOfBeta_def (β : ℝ) : gammaOfBeta β = (1 - 2 * β) / β := rfl

/-- Inverse change of variables from `γ` to `β = 1 / (2 + γ)`. -/
noncomputable def betaOfGamma (γ : ℝ) : ℝ :=
  1 / (2 + γ)

/-- Definitional equation for `betaOfGamma`. -/
theorem betaOfGamma_def (γ : ℝ) : betaOfGamma γ = 1 / (2 + γ) := rfl

/-- Sil'nichenko's convergence exponent `α(γ) = γ / (2 * (2 + γ))`. -/
noncomputable def alphaOfGamma (γ : ℝ) : ℝ :=
  γ / (2 * (2 + γ))

/-- Definitional equation for `alphaOfGamma`. -/
theorem alphaOfGamma_def (γ : ℝ) : alphaOfGamma γ = γ / (2 * (2 + γ)) := rfl

/-- For `γ ≠ -2`, the Sil'nichenko exponent satisfies `α(γ) = 1 / 2 - β(γ)`. -/
theorem alphaOfGamma_eq_half_sub_betaOfGamma {γ : ℝ} (hγ : γ ≠ -2) :
    alphaOfGamma γ = 1 / 2 - betaOfGamma γ := by
  have h2γ : 2 + γ ≠ 0 := by intro h; apply hγ; linarith
  simp only [alphaOfGamma_def, betaOfGamma_def]; field_simp [h2γ]; ring

/-- `betaOfGamma` is a left inverse to `gammaOfBeta` for `β ≠ 0`. -/
@[simp]
theorem betaOfGamma_gammaOfBeta {β : ℝ} (hβ : β ≠ 0) :
    betaOfGamma (gammaOfBeta β) = β := by
  simp only [betaOfGamma_def, gammaOfBeta_def]; field_simp [hβ]; ring

/-- `gammaOfBeta` is a left inverse to `betaOfGamma` for `γ ≠ -2`. -/
@[simp]
theorem gammaOfBeta_betaOfGamma {γ : ℝ} (hγ : γ ≠ -2) :
    gammaOfBeta (betaOfGamma γ) = γ := by
  have h2γ : 2 + γ ≠ 0 := by intro h; apply hγ; linarith
  simp only [gammaOfBeta_def, betaOfGamma_def]; field_simp [h2γ]; ring

/-- For `0 < β < 1/2`, Sil'nichenko's equation at `γ = (1 - 2β) / β` is equivalent to
`betaConditionEq β`. -/
theorem silnichenkoEq_gammaOfBeta_iff {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    silnichenkoEq (gammaOfBeta β) ↔ betaConditionEq β := by
  have h1β : 0 < 1 - β := by linarith
  have h12β : 0 < 1 - 2 * β := by linarith
  have h1γ : 1 + gammaOfBeta β = (1 - β) / β := by
    rw [gammaOfBeta_def]; field_simp [hβ0.ne']; ring
  have h2γ : 1 / (2 + gammaOfBeta β) = β := by
    simpa only [betaOfGamma_def] using betaOfGamma_gammaOfBeta hβ0.ne'
  have hfac1 : 1 + 1 / (1 + gammaOfBeta β) = 1 / (1 - β) := by
    rw [h1γ]; field_simp [hβ0.ne', h1β.ne']; ring
  have hfac2 : 1 + 1 / gammaOfBeta β = (1 - β) / (1 - 2 * β) := by
    rw [gammaOfBeta_def]; field_simp [hβ0.ne', h12β.ne']; ring
  have hrpow_inv : ((1 - β) / β) ^ β * (β / (1 - β)) ^ β = 1 := by
    rw [← Real.mul_rpow (div_pos h1β hβ0).le (div_pos hβ0 h1β).le,
      show (1 - β) / β * (β / (1 - β)) = 1 by field_simp [hβ0.ne', h1β.ne'], Real.one_rpow]
  have hrpow_pos : 0 < (β / (1 - β)) ^ β := Real.rpow_pos_of_pos (div_pos hβ0 h1β) β
  rw [silnichenkoEq_iff, betaConditionEq_iff, h2γ, hfac1, h1γ, sub_sub, sub_eq_zero, hfac2]
  constructor
  · intro h
    calc (β / (1 - β)) ^ β * ((1 - β) ^ 2 / (1 - 2 * β))
        = (β / (1 - β)) ^ β * (((1 - β) / (1 - 2 * β)) * (1 - β)) := by ring
      _ = (((1 - β) / β) ^ β * (β / (1 - β)) ^ β) * ((1 / (1 - β)) * (1 - β)) := by
          rw [← h]; ring
      _ = 1 := by rw [hrpow_inv, one_div_mul_cancel h1β.ne', one_mul]
  · intro h
    refine mul_left_cancel₀ hrpow_pos.ne' ?_
    calc (β / (1 - β)) ^ β * (((1 - β) / β) ^ β * (1 / (1 - β)))
        = (((1 - β) / β) ^ β * (β / (1 - β)) ^ β) * (1 / (1 - β)) := by ring
      _ = 1 / (1 - β) := by rw [hrpow_inv, one_mul]
      _ = (β / (1 - β)) ^ β * ((1 - β) / (1 - 2 * β)) := by
          refine mul_right_cancel₀ h1β.ne' ?_
          calc (1 / (1 - β)) * (1 - β) = 1 := one_div_mul_cancel h1β.ne'
            _ = (β / (1 - β)) ^ β * ((1 - β) ^ 2 / (1 - 2 * β)) := h.symm
            _ = (β / (1 - β)) ^ β * ((1 - β) / (1 - 2 * β)) * (1 - β) := by ring

/-- For `γ > 0`, Sil'nichenko's equation at `γ` is equivalent to `betaConditionEq (1 / (2 + γ))`. -/
theorem silnichenkoEq_iff_betaConditionEq_betaOfGamma {γ : ℝ} (hγ : 0 < γ) :
    silnichenkoEq γ ↔ betaConditionEq (betaOfGamma γ) := by
  have hβ0 : 0 < betaOfGamma γ := by rw [betaOfGamma_def]; exact one_div_pos.mpr (by linarith)
  have hβhalf : betaOfGamma γ < 1 / 2 := by
    rw [betaOfGamma_def]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  simpa only [gammaOfBeta_betaOfGamma (by linarith : γ ≠ -2)] using
    silnichenkoEq_gammaOfBeta_iff hβ0 hβhalf

/-! ### 2. Logarithmic Profile, Strict Convexity, and Unique Roots -/

/-- Logarithmic profile of `betaCondition`:
`ψ(β) = β * log (β / (1 - β)) + 2 * log (1 - β) - log (1 - 2β)`. -/
noncomputable def betaLogProfile (β : ℝ) : ℝ :=
  β * Real.log (β / (1 - β)) + 2 * Real.log (1 - β) - Real.log (1 - 2 * β)

/-- Definitional equation for `betaLogProfile`. -/
theorem betaLogProfile_def (β : ℝ) :
    betaLogProfile β =
      β * Real.log (β / (1 - β)) + 2 * Real.log (1 - β) - Real.log (1 - 2 * β) := rfl

private theorem exp_betaLogProfile {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    Real.exp (betaLogProfile β) =
      (β / (1 - β)) ^ β * ((1 - β) ^ 2 / (1 - 2 * β)) := by
  have h1β : 0 < 1 - β := by linarith
  have h12β : 0 < 1 - 2 * β := by linarith
  have hq : 0 < β / (1 - β) := div_pos hβ0 h1β
  rw [betaLogProfile_def, Real.exp_sub, Real.exp_add, Real.exp_log h12β,
    show 2 * Real.log (1 - β) = ((2 : ℕ) : ℝ) * Real.log (1 - β) by norm_num,
    ← Real.log_pow, Real.exp_log (pow_pos h1β 2),
    mul_comm β (Real.log (β / (1 - β))), ← Real.rpow_def_of_pos hq]
  ring

private theorem betaCondition_iff_betaLogProfile_neg {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    betaCondition β ↔ betaLogProfile β < 0 := by
  rw [betaCondition_iff, ← exp_betaLogProfile hβ0 hβhalf, Real.exp_lt_one_iff]

private theorem betaConditionEq_iff_betaLogProfile_eq_zero {β : ℝ} (hβ0 : 0 < β)
    (hβhalf : β < 1 / 2) :
    betaConditionEq β ↔ betaLogProfile β = 0 := by
  rw [betaConditionEq_iff, ← exp_betaLogProfile hβ0 hβhalf, Real.exp_eq_one_iff]

private theorem betaLogProfile_eq_split {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    betaLogProfile β =
      β * Real.log β + (2 - β) * Real.log (1 - β) - Real.log (1 - 2 * β) := by
  have h1β : 0 < 1 - β := by linarith
  rw [betaLogProfile_def, Real.log_div hβ0.ne' h1β.ne']
  ring

private theorem hasDerivAt_const_sub_mul (c a β : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c - a * x) (-a) β :=
  (by simpa only [mul_one] using (hasDerivAt_id' β).const_mul a :
    HasDerivAt (fun x : ℝ ↦ a * x) a β).const_sub c

private theorem hasDerivAt_log_one_sub {β : ℝ} (h1β : 1 - β ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - β)) β := by
  have h1sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) β := by
    simpa only [one_mul] using hasDerivAt_const_sub_mul 1 1 β
  refine ((Real.hasDerivAt_log h1β).comp β h1sub).congr_deriv ?_; ring

private theorem hasDerivAt_betaLogProfile {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    HasDerivAt betaLogProfile
      (Real.log β - Real.log (1 - β) - 1 / (1 - β) + 2 / (1 - 2 * β)) β := by
  have h1β : 0 < 1 - β := by linarith
  have h12β : 0 < 1 - 2 * β := by linarith
  have hlogβ : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log β + 1) β := by
    refine ((hasDerivAt_id' β).mul (Real.hasDerivAt_log hβ0.ne')).congr_deriv ?_
    simp only [one_mul, mul_inv_cancel₀ hβ0.ne']
  have h2sub : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) β := by
    simpa only [one_mul] using hasDerivAt_const_sub_mul 2 1 β
  have hterm3 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - 2 * x)) (-2 / (1 - 2 * β)) β := by
    refine ((Real.hasDerivAt_log h12β.ne').comp β (hasDerivAt_const_sub_mul 1 2 β)).congr_deriv ?_
    ring
  have hsplit : HasDerivAt
      (fun x : ℝ ↦ x * Real.log x + (2 - x) * Real.log (1 - x) - Real.log (1 - 2 * x))
      (Real.log β - Real.log (1 - β) - 1 / (1 - β) + 2 / (1 - 2 * β)) β := by
    refine ((hlogβ.add (h2sub.mul (hasDerivAt_log_one_sub h1β.ne'))).sub hterm3).congr_deriv ?_
    have h1β' : 1 - β ≠ 0 := h1β.ne'
    have h12β' : 1 - 2 * β ≠ 0 := h12β.ne'
    field_simp; ring
  refine hsplit.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hβ0, hβhalf⟩] with x hx
  exact betaLogProfile_eq_split hx.1 hx.2

private theorem hasDerivAt_deriv_betaLogProfile {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    HasDerivAt (deriv betaLogProfile)
      (1 / (β * (1 - β)) + (3 - 4 * β) / ((1 - β) ^ 2 * (1 - 2 * β) ^ 2)) β := by
  have h1β : 0 < 1 - β := by linarith
  have h12β : 0 < 1 - 2 * β := by linarith
  have h1sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) β := by
    simpa only [one_mul] using hasDerivAt_const_sub_mul 1 1 β
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log x) (1 / β) β := by
    simpa [one_div] using Real.hasDerivAt_log hβ0.ne'
  have hd3 : HasDerivAt (fun x : ℝ ↦ 1 / (1 - x)) (1 / (1 - β) ^ 2) β := by
    refine ((hasDerivAt_const β (1 : ℝ)).div h1sub h1β.ne').congr_deriv ?_; ring
  have hd4 : HasDerivAt (fun x : ℝ ↦ 2 / (1 - 2 * x)) (4 / (1 - 2 * β) ^ 2) β := by
    refine ((hasDerivAt_const β (2 : ℝ)).div (hasDerivAt_const_sub_mul 1 2 β)
      h12β.ne').congr_deriv ?_; ring
  have hd : HasDerivAt
      (fun x : ℝ ↦ Real.log x - Real.log (1 - x) - 1 / (1 - x) + 2 / (1 - 2 * x))
      (1 / (β * (1 - β)) + (3 - 4 * β) / ((1 - β) ^ 2 * (1 - 2 * β) ^ 2)) β := by
    refine (((hd1.sub (hasDerivAt_log_one_sub h1β.ne')).sub hd3).add hd4).congr_deriv ?_
    have ha : 1 / β - -1 / (1 - β) = 1 / (β * (1 - β)) := by
      rw [neg_div, sub_neg_eq_add, div_add_div _ _ hβ0.ne' h1β.ne']; ring
    have hb : -(1 / (1 - β) ^ 2) + 4 / (1 - 2 * β) ^ 2 =
        (3 - 4 * β) / ((1 - β) ^ 2 * (1 - 2 * β) ^ 2) := by
      rw [← neg_div, div_add_div _ _ (pow_ne_zero 2 h1β.ne') (pow_ne_zero 2 h12β.ne')]; ring
    linarith
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hβ0, hβhalf⟩] with x hx
  exact (hasDerivAt_betaLogProfile hx.1 hx.2).deriv

/-- The logarithmic profile `betaLogProfile` is strictly convex on `(0, 1/2)`. -/
theorem strictConvexOn_betaLogProfile :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) (1 / 2)) betaLogProfile := by
  have hcont : ContinuousOn betaLogProfile (Set.Ioo (0 : ℝ) (1 / 2)) :=
    fun x hx ↦ (hasDerivAt_betaLogProfile hx.1 hx.2).continuousAt.continuousWithinAt
  refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 (1 / 2)) hcont ?_
  intro x hx
  rw [isOpen_Ioo.interior_eq] at hx
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have h12x : 0 < 1 - 2 * x := by linarith [hx.2]
  have h34x : 0 < 3 - 4 * x := by linarith [hx.2]
  have hd2 : deriv^[2] betaLogProfile x =
      1 / (x * (1 - x)) + (3 - 4 * x) / ((1 - x) ^ 2 * (1 - 2 * x) ^ 2) := by
    simpa [Function.iterate_succ, Function.iterate_zero] using
      (hasDerivAt_deriv_betaLogProfile hx0 hx.2).deriv
  rw [hd2]; positivity

/-- As `β → 0⁺`, `betaLogProfile β → 0`. -/
theorem tendsto_betaLogProfile_zero_right :
    Tendsto betaLogProfile (𝓝[>] 0) (𝓝 0) := by
  have hcont_split : ContinuousAt
      (fun x : ℝ ↦ x * Real.log x + (2 - x) * Real.log (1 - x) - Real.log (1 - 2 * x)) 0 :=
    (Real.continuous_mul_log.continuousAt.add
      ((continuous_const.sub continuous_id).continuousAt.mul
        ((Real.continuousAt_log (by norm_num)).comp
          (continuous_const.sub continuous_id).continuousAt))).sub
      ((Real.continuousAt_log (by norm_num)).comp
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt)
  have htend :
      Tendsto (fun x : ℝ ↦ x * Real.log x + (2 - x) * Real.log (1 - x) - Real.log (1 - 2 * x))
        (𝓝[>] 0) (𝓝 0) := by
    simpa using hcont_split.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  exact (betaLogProfile_eq_split hx.1 hx.2).symm

private theorem exp_betaLogProfile_rat_pow {p q : ℕ} (hp : 0 < p) (hq : 2 * p < q) :
    (Real.exp (betaLogProfile ((p : ℝ) / q))) ^ q =
      (((p : ℝ) / ((q : ℝ) - p)) ^ p) *
        ((((q : ℝ) - p) ^ 2 / ((q : ℝ) * ((q : ℝ) - 2 * p))) ^ q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hβhalf : (p : ℝ) / q < 1 / 2 := by
    rw [div_lt_div_iff₀ hq0 (by norm_num)]; exact_mod_cast (by omega : p * 2 < 1 * q)
  have hqsubp : (0 : ℝ) < (q : ℝ) - p :=
    sub_pos.mpr (by exact_mod_cast (by omega : p < q))
  have hqsub2p : (0 : ℝ) < (q : ℝ) - 2 * p :=
    sub_pos.mpr (by exact_mod_cast hq)
  rw [exp_betaLogProfile (div_pos hp0 hq0) hβhalf,
    show (p : ℝ) / q / (1 - (p : ℝ) / q) = (p : ℝ) / ((q : ℝ) - p) by
      field_simp [hq0.ne', hqsubp.ne'],
    show (1 - (p : ℝ) / q) ^ 2 / (1 - 2 * ((p : ℝ) / q)) =
      ((q : ℝ) - p) ^ 2 / ((q : ℝ) * ((q : ℝ) - 2 * p)) by
      field_simp [hq0.ne', hqsub2p.ne'],
    mul_pow, ← Real.rpow_natCast (((p : ℝ) / ((q : ℝ) - p)) ^ ((p : ℝ) / q)) q,
    ← Real.rpow_mul (div_pos hp0 hqsubp).le, div_mul_cancel₀ _ hq0.ne', Real.rpow_natCast]

private theorem betaLogProfile_neg_of_pow_lt_one {p q : ℕ} (hp : 0 < p) (hq : 2 * p < q)
    (hpow : (((p : ℝ) / ((q : ℝ) - p)) ^ p) *
        ((((q : ℝ) - p) ^ 2 / ((q : ℝ) * ((q : ℝ) - 2 * p))) ^ q) < 1) :
    betaLogProfile ((p : ℝ) / q) < 0 := by
  rw [← Real.exp_lt_one_iff]
  by_contra hge; push Not at hge
  have hpow_ge : (1 : ℝ) ≤ (Real.exp (betaLogProfile ((p : ℝ) / q))) ^ q := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hge q
  linarith [exp_betaLogProfile_rat_pow hp hq]

private theorem betaLogProfile_pos_of_one_lt_pow {p q : ℕ} (hp : 0 < p) (hq : 2 * p < q)
    (hpow : (1 : ℝ) < (((p : ℝ) / ((q : ℝ) - p)) ^ p) *
        ((((q : ℝ) - p) ^ 2 / ((q : ℝ) * ((q : ℝ) - 2 * p))) ^ q)) :
    0 < betaLogProfile ((p : ℝ) / q) := by
  rw [← Real.one_lt_exp_iff]
  by_contra hle; push Not at hle
  have hpow_le : (Real.exp (betaLogProfile ((p : ℝ) / q))) ^ q ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (Real.exp_pos _).le hle q
  linarith [exp_betaLogProfile_rat_pow hp hq]

/-- `betaLogProfile (1 / 4) < 0`. -/
theorem betaLogProfile_one_fourth_neg : betaLogProfile (1 / 4) < 0 := by
  simpa using betaLogProfile_neg_of_pow_lt_one (p := 1) (q := 4) (by omega) (by omega) (by norm_num)

/-- `betaLogProfile (5 / 16) < 0`, certified via `(5 / 11)^5 * (121 / 96)^16 < 1`. -/
theorem betaLogProfile_five_sixteenths_neg : betaLogProfile (5 / 16) < 0 := by
  simpa using
    betaLogProfile_neg_of_pow_lt_one (p := 5) (q := 16) (by omega) (by omega) (by norm_num)

/-- `betaLogProfile (7 / 22) > 0`, certified via `(7 / 15)^7 * (225 / 176)^22 > 1`. -/
theorem betaLogProfile_seven_twentyseconds_pos : 0 < betaLogProfile (7 / 22) := by
  simpa using
    betaLogProfile_pos_of_one_lt_pow (p := 7) (q := 22) (by omega) (by omega) (by norm_num)

/-- `betaLogProfile (1 / 3) > 0`. -/
theorem betaLogProfile_one_third_pos : 0 < betaLogProfile (1 / 3) := by
  simpa using betaLogProfile_pos_of_one_lt_pow (p := 1) (q := 3) (by omega) (by omega) (by norm_num)

private theorem betaLogProfile_secant_lt {a x b : ℝ} (ha0 : 0 < a) (hbhalf : b < 1 / 2)
    (hax : a < x) (hxb : x < b) :
    betaLogProfile x <
      ((b - x) / (b - a)) * betaLogProfile a + ((x - a) / (b - a)) * betaLogProfile b := by
  have hba : 0 < b - a := by linarith
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    rw [← add_div, show b - x + (x - a) = b - a by ring, div_self hba.ne']
  have hcomb : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← add_div]; rw [div_eq_iff hba.ne']; ring
  have hlt := strictConvexOn_betaLogProfile.2 ⟨ha0, by linarith⟩ ⟨by linarith, hbhalf⟩
    (by linarith) (div_pos (by linarith) hba) (div_pos (by linarith) hba) hsum
  rwa [hcomb, smul_eq_mul, smul_eq_mul] at hlt

private theorem betaLogProfile_le_zero_of_lt_root {β r : ℝ} (hβ0 : 0 < β) (hrhalf : r < 1 / 2)
    (hβr : β < r) (hr0 : betaLogProfile r = 0) : betaLogProfile β ≤ 0 := by
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      betaLogProfile β ≤ ((r - β) / (r - ε)) * betaLogProfile ε := by
    filter_upwards [Ioo_mem_nhdsGT hβ0] with ε hε
    have hlt := betaLogProfile_secant_lt hε.1 hrhalf hε.2 hβr
    rw [hr0, mul_zero, add_zero] at hlt; exact hlt.le
  have hcoeff : Tendsto (fun ε : ℝ ↦ (r - β) / (r - ε)) (𝓝[>] 0) (𝓝 ((r - β) / r)) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (r - β) / (r - ε)) 0 := by fun_prop (disch := linarith)
    simpa only [sub_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto (by simpa only [mul_zero] using hcoeff.mul tendsto_betaLogProfile_zero_right)
    hbound

private theorem betaLogProfile_neg_of_lt_root {β r : ℝ} (hβ0 : 0 < β) (hrhalf : r < 1 / 2)
    (hβr : β < r) (hr0 : betaLogProfile r = 0) : betaLogProfile β < 0 := by
  have hle := betaLogProfile_le_zero_of_lt_root (by linarith : 0 < β / 2) hrhalf (by linarith) hr0
  have hlt := betaLogProfile_secant_lt (by linarith : 0 < β / 2) hrhalf (by linarith) hβr
  rw [hr0, mul_zero, add_zero] at hlt
  have hnonpos : ((r - β) / (r - β / 2)) * betaLogProfile (β / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_pos (by linarith) (by linarith)).le hle
  linarith

private theorem betaLogProfile_pos_of_gt_root {r β : ℝ} (hr0 : 0 < r) (hβhalf : β < 1 / 2)
    (hrβ : r < β) (hr : betaLogProfile r = 0) : 0 < betaLogProfile β := by
  by_contra hle; push Not at hle
  have hhalf_neg := betaLogProfile_neg_of_lt_root (by linarith : 0 < r / 2) (by linarith)
    (by linarith) hr
  have hlt := betaLogProfile_secant_lt (by linarith : 0 < r / 2) hβhalf (by linarith) hrβ
  rw [hr] at hlt
  have ht1 : ((β - r) / (β - r / 2)) * betaLogProfile (r / 2) < 0 :=
    mul_neg_of_pos_of_neg (div_pos (by linarith) (by linarith)) hhalf_neg
  have ht2 : ((r - r / 2) / (β - r / 2)) * betaLogProfile β ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_pos (by linarith) (by linarith)).le hle
  linarith

/-- There exists a unique `β ∈ (0, 1/2)` satisfying `betaConditionEq β`. -/
theorem existsUnique_betaStar :
    ∃! β : ℝ, 0 < β ∧ β < 1 / 2 ∧ betaConditionEq β := by
  have hcont : ContinuousOn betaLogProfile (Set.Icc (5 / 16 : ℝ) (7 / 22)) := fun x hx ↦
    (hasDerivAt_betaLogProfile (by linarith [hx.1])
      (by linarith [hx.2])).continuousAt.continuousWithinAt
  obtain ⟨β, hβ_mem, hβ_zero⟩ := intermediate_value_Icc (by norm_num : (5 / 16 : ℝ) ≤ 7 / 22) hcont
    ⟨betaLogProfile_five_sixteenths_neg.le, betaLogProfile_seven_twentyseconds_pos.le⟩
  have hβ0 : 0 < β := by linarith [hβ_mem.1]
  have hβhalf : β < 1 / 2 := by linarith [hβ_mem.2]
  refine ⟨β, ⟨hβ0, hβhalf, (betaConditionEq_iff_betaLogProfile_eq_zero hβ0 hβhalf).mpr hβ_zero⟩, ?_⟩
  rintro β' ⟨hβ'0, hβ'half, hβ'eq⟩
  have hβ'zero := (betaConditionEq_iff_betaLogProfile_eq_zero hβ'0 hβ'half).mp hβ'eq
  rcases lt_trichotomy β' β with hlt | rfl | hgt
  · exact absurd hβ'zero (betaLogProfile_neg_of_lt_root hβ'0 hβhalf hlt hβ_zero).ne
  · rfl
  · exact absurd hβ'zero (betaLogProfile_pos_of_gt_root hβ0 hβ'half hgt hβ_zero).ne'

/-- The unique root `β* ∈ (0, 1/2)` of `betaConditionEq`. -/
noncomputable def betaStar : ℝ :=
  Classical.choose existsUnique_betaStar.exists

/-- Definitional equation for `betaStar`. -/
theorem betaStar_def : betaStar = Classical.choose existsUnique_betaStar.exists := rfl

private theorem betaStar_spec : 0 < betaStar ∧ betaStar < 1 / 2 ∧ betaConditionEq betaStar :=
  Classical.choose_spec existsUnique_betaStar.exists

/-- `betaStar` is strictly positive. -/
theorem betaStar_pos : 0 < betaStar := betaStar_spec.1

/-- `betaStar` is strictly less than `1 / 2`. -/
theorem betaStar_lt_half : betaStar < 1 / 2 := betaStar_spec.2.1

/-- `betaStar` satisfies `betaConditionEq betaStar`. -/
theorem betaConditionEq_betaStar : betaConditionEq betaStar := betaStar_spec.2.2

private theorem betaLogProfile_betaStar : betaLogProfile betaStar = 0 :=
  (betaConditionEq_iff_betaLogProfile_eq_zero betaStar_pos betaStar_lt_half).mp
    betaConditionEq_betaStar

/-- Sharp characterization of `betaCondition` on `(0, 1/2)`:
`betaCondition β ↔ β < betaStar`. -/
theorem betaCondition_iff_lt_betaStar {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    betaCondition β ↔ β < betaStar := by
  rw [betaCondition_iff_betaLogProfile_neg hβ0 hβhalf]
  refine ⟨fun hneg ↦ ?_, fun hlt ↦
    betaLogProfile_neg_of_lt_root hβ0 betaStar_lt_half hlt betaLogProfile_betaStar⟩
  rcases lt_trichotomy β betaStar with hlt | rfl | hgt
  · exact hlt
  · exact absurd betaLogProfile_betaStar hneg.ne
  · exact absurd hneg
      (betaLogProfile_pos_of_gt_root betaStar_pos hβhalf hgt betaLogProfile_betaStar).not_gt

/-- Lower rational bracket `5 / 16 < betaStar`. -/
theorem five_sixteenths_lt_betaStar : (5 / 16 : ℝ) < betaStar :=
  (betaCondition_iff_lt_betaStar (by norm_num) (by norm_num)).mp <|
    (betaCondition_iff_betaLogProfile_neg (by norm_num) (by norm_num)).mpr
      betaLogProfile_five_sixteenths_neg

/-- Upper rational bracket `betaStar < 7 / 22`. -/
theorem betaStar_lt_seven_twentyseconds : betaStar < 7 / 22 := by
  by_contra hge; push Not at hge
  have hle : betaLogProfile (7 / 22) ≤ 0 := by
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq, betaLogProfile_betaStar]
    · exact (betaLogProfile_neg_of_lt_root (by norm_num) betaStar_lt_half hlt
        betaLogProfile_betaStar).le
  linarith [betaLogProfile_seven_twentyseconds_pos]

/-- Coarse upper bound `betaStar < 1 / 3`. -/
theorem betaStar_lt_one_third : betaStar < 1 / 3 :=
  betaStar_lt_seven_twentyseconds.trans (by norm_num)

/-- There exists a unique `γ > 1` satisfying Sil'nichenko's equation `silnichenkoEq γ`. -/
theorem existsUnique_gammaStar : ∃! γ : ℝ, 1 < γ ∧ silnichenkoEq γ := by
  have hγgt1 : 1 < gammaOfBeta betaStar := by
    rw [gammaOfBeta_def, lt_div_iff₀ betaStar_pos]; linarith [betaStar_lt_one_third]
  refine ⟨gammaOfBeta betaStar,
    ⟨hγgt1, (silnichenkoEq_gammaOfBeta_iff betaStar_pos betaStar_lt_half).mpr
      betaConditionEq_betaStar⟩, ?_⟩
  rintro γ ⟨hγ1, hγs⟩
  have hβ0 : 0 < betaOfGamma γ := by rw [betaOfGamma_def]; exact one_div_pos.mpr (by linarith)
  have hβhalf : betaOfGamma γ < 1 / 2 := by
    rw [betaOfGamma_def]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hβ_eq : betaOfGamma γ = betaStar := existsUnique_betaStar.unique
    ⟨hβ0, hβhalf, (silnichenkoEq_iff_betaConditionEq_betaOfGamma (by linarith)).mp hγs⟩
    betaStar_spec
  rw [← gammaOfBeta_betaOfGamma (by linarith : γ ≠ -2), hβ_eq]

/-- The unique root `γ* > 1` of Sil'nichenko's nonlinear equation `silnichenkoEq`. -/
noncomputable def gammaStar : ℝ :=
  Classical.choose existsUnique_gammaStar.exists

/-- Definitional equation for `gammaStar`. -/
theorem gammaStar_def : gammaStar = Classical.choose existsUnique_gammaStar.exists := rfl

private theorem gammaStar_spec : 1 < gammaStar ∧ silnichenkoEq gammaStar :=
  Classical.choose_spec existsUnique_gammaStar.exists

/-- `gammaStar > 1`. -/
theorem gammaStar_gt_one : 1 < gammaStar := gammaStar_spec.1

/-- `gammaStar` satisfies `silnichenkoEq gammaStar`. -/
theorem silnichenkoEq_gammaStar : silnichenkoEq gammaStar := gammaStar_spec.2

/-- `betaStar = betaOfGamma gammaStar = 1 / (2 + gammaStar)`. -/
theorem betaStar_eq_betaOfGamma_gammaStar : betaStar = betaOfGamma gammaStar := by
  have hγ1 := gammaStar_gt_one
  have hβ0 : 0 < betaOfGamma gammaStar := by
    rw [betaOfGamma_def]; exact one_div_pos.mpr (by linarith)
  have hβhalf : betaOfGamma gammaStar < 1 / 2 := by
    rw [betaOfGamma_def]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  exact existsUnique_betaStar.unique betaStar_spec
    ⟨hβ0, hβhalf, (silnichenkoEq_iff_betaConditionEq_betaOfGamma (by linarith)).mp
      silnichenkoEq_gammaStar⟩

/-- Sil'nichenko's critical convergence exponent `α* = α(γ*) = γ* / (2 * (2 + γ*))`. -/
noncomputable def alphaStar : ℝ :=
  alphaOfGamma gammaStar

/-- Definitional equation for `alphaStar`. -/
theorem alphaStar_def : alphaStar = alphaOfGamma gammaStar := rfl

/-- `alphaStar = 1 / 2 - betaStar`. -/
theorem alphaStar_eq_half_sub_betaStar : alphaStar = 1 / 2 - betaStar := by
  rw [alphaStar_def, alphaOfGamma_eq_half_sub_betaOfGamma (by linarith [gammaStar_gt_one]),
    ← betaStar_eq_betaOfGamma_gammaStar]

/-- `0 < alphaStar`. -/
theorem alphaStar_pos : 0 < alphaStar := by
  rw [alphaStar_eq_half_sub_betaStar]; linarith [betaStar_lt_half]

/-- `alphaStar < 1 / 2`. -/
theorem alphaStar_lt_half : alphaStar < 1 / 2 := by
  rw [alphaStar_eq_half_sub_betaStar]; linarith [betaStar_pos]

/-! ### 3. Parameter Conditions Near `τ*(β)` -/

/-- Critical lower endpoint `τ*(β) = ((1 - 2β) / (1 - β)^2)^(1 / β)` at which `c(β, τ) = 1`. -/
noncomputable def tauStar (β : ℝ) : ℝ :=
  ((1 - 2 * β) / (1 - β) ^ 2) ^ (1 / β)

/-- Definitional equation for `tauStar`. -/
theorem tauStar_def (β : ℝ) : tauStar β = ((1 - 2 * β) / (1 - β) ^ 2) ^ (1 / β) := rfl

/-- For `0 < β < 1/2`, `0 < tauStar β`. -/
theorem tauStar_pos {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) : 0 < tauStar β := by
  rw [tauStar_def]
  exact Real.rpow_pos_of_pos (div_pos (by linarith) (pow_pos (by linarith) 2)) (1 / β)

/-- For `0 < β < 1/2`, `tauStar β < 1`. -/
theorem tauStar_lt_one {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) : tauStar β < 1 := by
  have h1β : 0 < 1 - β := by linarith
  have hfrac_pos : 0 < (1 - 2 * β) / (1 - β) ^ 2 := div_pos (by linarith) (pow_pos h1β 2)
  have hfrac_lt : (1 - 2 * β) / (1 - β) ^ 2 < 1 := by
    rw [div_lt_one (pow_pos h1β 2)]; nlinarith
  rw [tauStar_def]; exact Real.rpow_lt_one hfrac_pos.le hfrac_lt (one_div_pos.mpr hβ0)

/-- For `0 < β < 1/2`, `(tauStar β)^(-β) = (1 - β)^2 / (1 - 2β)`. -/
theorem tauStar_rpow_neg_beta {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    (tauStar β) ^ (-β) = (1 - β) ^ 2 / (1 - 2 * β) := by
  have hfrac_pos : 0 < (1 - 2 * β) / (1 - β) ^ 2 := div_pos (by linarith) (pow_pos (by linarith) 2)
  rw [tauStar_def, ← Real.rpow_mul hfrac_pos.le,
    show 1 / β * -β = -1 by field_simp [hβ0.ne'], Real.rpow_neg_one, inv_div]

/-- Normalization constant `c(β, τ) = β^2 / ((1 - 2β) * (τ^(-β) - 1))`. -/
noncomputable def cParam (β τ : ℝ) : ℝ :=
  β ^ 2 / ((1 - 2 * β) * (τ ^ (-β) - 1))

/-- Definitional equation for `cParam`. -/
theorem cParam_def (β τ : ℝ) :
    cParam β τ = β ^ 2 / ((1 - 2 * β) * (τ ^ (-β) - 1)) := rfl

private theorem one_lt_rpow_neg_beta {β τ : ℝ} (hβ0 : 0 < β) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    1 < τ ^ (-β) := by
  rw [Real.rpow_neg hτ0.le, one_lt_inv_iff₀]
  exact ⟨Real.rpow_pos_of_pos hτ0 β, Real.rpow_lt_one hτ0.le hτ1 hβ0⟩

/-- For `0 < β < 1/2` and `0 < τ < 1`, `0 < cParam β τ`. -/
theorem cParam_pos {β τ : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) : 0 < cParam β τ := by
  rw [cParam_def]
  exact div_pos (pow_pos hβ0 2)
    (mul_pos (by linarith) (sub_pos.mpr (one_lt_rpow_neg_beta hβ0 hτ0 hτ1)))

private theorem tauStar_den_eq_sq {β : ℝ} (hβhalf : β < 1 / 2) :
    (1 - 2 * β) * ((1 - β) ^ 2 / (1 - 2 * β) - 1) = β ^ 2 := by
  rw [mul_sub, mul_div_cancel₀ _ (by linarith : 1 - 2 * β ≠ 0)]; ring

private theorem tauStar_cancel_zero {β : ℝ} (hβhalf : β < 1 / 2) :
    β - 1 + (1 - β) ^ 2 / (1 - 2 * β) * (1 - 2 * β) / (1 - β) = 0 := by
  rw [div_mul_cancel₀ _ (by linarith : 1 - 2 * β ≠ 0), sq,
    mul_div_cancel_right₀ _ (by linarith : 1 - β ≠ 0)]; ring

/-- At `τ = tauStar β`, `cParam β (tauStar β) = 1`. -/
theorem cParam_tauStar_eq_one {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    cParam β (tauStar β) = 1 := by
  rw [cParam_def, tauStar_rpow_neg_beta hβ0 hβhalf, tauStar_den_eq_sq hβhalf,
    div_self (pow_ne_zero 2 hβ0.ne')]

/-- For `0 < β < 1/2` and `0 < τ < 1`, the first parameter condition `cParam β τ < 1` holds if
and only if `τ < tauStar β`. -/
theorem cParam_lt_one_iff {β τ : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    cParam β τ < 1 ↔ τ < tauStar β := by
  have h12β : 0 < 1 - 2 * β := by linarith
  have hden : 0 < (1 - 2 * β) * (τ ^ (-β) - 1) :=
    mul_pos h12β (sub_pos.mpr (one_lt_rpow_neg_beta hβ0 hτ0 hτ1))
  rw [cParam_def, div_lt_one hden]
  have hstep1 : β ^ 2 < (1 - 2 * β) * (τ ^ (-β) - 1) ↔
      (1 - β) ^ 2 / (1 - 2 * β) < τ ^ (-β) := by
    rw [div_lt_iff₀ h12β]; constructor <;> intro h <;> nlinarith
  have hτs0 : 0 < tauStar β := tauStar_pos hβ0 hβhalf
  rw [hstep1, ← tauStar_rpow_neg_beta hβ0 hβhalf, Real.rpow_neg hτs0.le, Real.rpow_neg hτ0.le,
    inv_lt_inv₀ (Real.rpow_pos_of_pos hτs0 β) (Real.rpow_pos_of_pos hτ0 β),
    Real.rpow_lt_rpow_iff hτ0.le hτs0.le hβ0]

/-- Left-hand side of the second parameter condition (`parameter-conditions-2`):
`(β / ((1 - 2β) * (τ^(-β) - 1))) * (β - 1 + τ^(-β) * (1 - 2β) / (1 - β)
  - β * τ⁻¹ * ((1 - 2β) / (1 - β))^(1 / β))`. -/
noncomputable def paramCond2LHS (β τ : ℝ) : ℝ :=
  (β / ((1 - 2 * β) * (τ ^ (-β) - 1))) *
    (β - 1 + τ ^ (-β) * (1 - 2 * β) / (1 - β) -
      β * τ⁻¹ * ((1 - 2 * β) / (1 - β)) ^ (1 / β))

/-- Definitional equation for `paramCond2LHS`. -/
theorem paramCond2LHS_def (β τ : ℝ) :
    paramCond2LHS β τ =
      (β / ((1 - 2 * β) * (τ ^ (-β) - 1))) *
        (β - 1 + τ ^ (-β) * (1 - 2 * β) / (1 - β) -
          β * τ⁻¹ * ((1 - 2 * β) / (1 - β)) ^ (1 / β)) := rfl

/-- Left-hand side of the third parameter condition (`parameter-conditions-3`):
`(β / ((1 - 2β) * (τ^(-β) - 1))) * (β - 1 + τ^(-β) * (1 - 2β) / (1 - β)
  + τ⁻¹ * β^2 / (1 - β))`. -/
noncomputable def paramCond3LHS (β τ : ℝ) : ℝ :=
  (β / ((1 - 2 * β) * (τ ^ (-β) - 1))) *
    (β - 1 + τ ^ (-β) * (1 - 2 * β) / (1 - β) + τ⁻¹ * β ^ 2 / (1 - β))

/-- Definitional equation for `paramCond3LHS`. -/
theorem paramCond3LHS_def (β τ : ℝ) :
    paramCond3LHS β τ =
      (β / ((1 - 2 * β) * (τ ^ (-β) - 1))) *
        (β - 1 + τ ^ (-β) * (1 - 2 * β) / (1 - β) + τ⁻¹ * β ^ 2 / (1 - β)) := rfl

/-- For `0 < β < 1`, `(1 - β)^(1 / β) < 1`. -/
theorem one_sub_rpow_inv_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (1 - β) ^ (1 / β) < 1 :=
  Real.rpow_lt_one (by linarith) (by linarith) (one_div_pos.mpr hβ0)

/-- For `0 < β < 1`, `β * (1 - β)^(1 / β) < 1`. -/
theorem beta_mul_one_sub_rpow_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    β * (1 - β) ^ (1 / β) < 1 := by
  have h1 := one_sub_rpow_inv_lt_one hβ0 hβ1
  have hpos : 0 < (1 - β) ^ (1 / β) := Real.rpow_pos_of_pos (by linarith) (1 / β)
  nlinarith

/-- Exact evaluation of `paramCond2LHS` at `τ = tauStar β`:
`paramCond2LHS β (tauStar β) = -(1 - β)^(1 / β)`. -/
theorem paramCond2LHS_tauStar {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    paramCond2LHS β (tauStar β) = -((1 - β) ^ (1 / β)) := by
  have h1β : 0 < 1 - β := by linarith
  have h12β : 0 < 1 - 2 * β := by linarith
  rw [paramCond2LHS_def, tauStar_rpow_neg_beta hβ0 hβhalf, tauStar_den_eq_sq hβhalf,
    tauStar_cancel_zero hβhalf, zero_sub]
  have hinv_tau : (tauStar β)⁻¹ = ((1 - β) ^ 2 / (1 - 2 * β)) ^ (1 / β) := by
    rw [tauStar_def, ← Real.inv_rpow (div_pos h12β (pow_pos h1β 2)).le, inv_div]
  have hprod : (tauStar β)⁻¹ * ((1 - 2 * β) / (1 - β)) ^ (1 / β) = (1 - β) ^ (1 / β) := by
    rw [hinv_tau, ← Real.mul_rpow (div_pos (pow_pos h1β 2) h12β).le (div_pos h12β h1β).le,
      div_mul_div_comm, mul_comm (1 - 2 * β) (1 - β), mul_div_mul_right _ _ h12β.ne',
      sq, mul_div_cancel_right₀ _ h1β.ne']
  rw [show β / β ^ 2 * -(β * (tauStar β)⁻¹ * ((1 - 2 * β) / (1 - β)) ^ (1 / β)) =
      -((tauStar β)⁻¹ * ((1 - 2 * β) / (1 - β)) ^ (1 / β)) by field_simp [hβ0.ne'], hprod]

/-- Exact evaluation of `(paramCond3LHS β (tauStar β))^β` for `0 < β < 1/2`:
`(paramCond3LHS β (tauStar β))^β = (β / (1 - β))^β * ((1 - β)^2 / (1 - 2β))`. -/
theorem paramCond3LHS_tauStar_rpow_beta {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    (paramCond3LHS β (tauStar β)) ^ β =
      (β / (1 - β)) ^ β * ((1 - β) ^ 2 / (1 - 2 * β)) := by
  have h1β : 0 < 1 - β := by linarith
  have hval : paramCond3LHS β (tauStar β) = (tauStar β)⁻¹ * (β / (1 - β)) := by
    rw [paramCond3LHS_def, tauStar_rpow_neg_beta hβ0 hβhalf, tauStar_den_eq_sq hβhalf,
      tauStar_cancel_zero hβhalf, zero_add]; field_simp [hβ0.ne', h1β.ne']
  have hτs0 : 0 < tauStar β := tauStar_pos hβ0 hβhalf
  rw [hval, Real.mul_rpow (inv_pos.mpr hτs0).le (div_pos hβ0 h1β).le,
    Real.inv_rpow hτs0.le, ← Real.rpow_neg hτs0.le, tauStar_rpow_neg_beta hβ0 hβhalf, mul_comm]

/-- For `0 < β < 1/2`, `betaCondition β` implies `paramCond3LHS β (tauStar β) < 1`. -/
theorem paramCond3LHS_tauStar_lt_one {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hβ : betaCondition β) : paramCond3LHS β (tauStar β) < 1 := by
  have h1β : 0 < 1 - β := by linarith
  have hτs0 : 0 < tauStar β := tauStar_pos hβ0 hβhalf
  have hval_pos : 0 < paramCond3LHS β (tauStar β) := by
    rw [paramCond3LHS_def, tauStar_rpow_neg_beta hβ0 hβhalf, tauStar_den_eq_sq hβhalf,
      tauStar_cancel_zero hβhalf, zero_add]; positivity
  refine (Real.rpow_lt_rpow_iff hval_pos.le zero_le_one hβ0).mp ?_
  rw [Real.one_rpow, paramCond3LHS_tauStar_rpow_beta hβ0 hβhalf]
  exact betaCondition_iff.mp hβ

private theorem den_tauStar_ne_zero {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    (1 - 2 * β) * ((tauStar β) ^ (-β) - 1) ≠ 0 := by
  rw [tauStar_rpow_neg_beta hβ0 hβhalf, tauStar_den_eq_sq hβhalf]
  exact pow_ne_zero 2 hβ0.ne'

private theorem continuousAt_rpow_neg_beta_tauStar {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    ContinuousAt (fun τ : ℝ ↦ τ ^ (-β)) (tauStar β) :=
  continuousAt_id.rpow continuousAt_const (Or.inl (tauStar_pos hβ0 hβhalf).ne')

/-- For `0 < β < 1/2`, `τ ↦ cParam β τ` is continuous at `tauStar β`. -/
theorem continuousAt_cParam_tauStar {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    ContinuousAt (cParam β) (tauStar β) :=
  continuousAt_const.div
    (continuousAt_const.mul
      ((continuousAt_rpow_neg_beta_tauStar hβ0 hβhalf).sub continuousAt_const))
    (den_tauStar_ne_zero hβ0 hβhalf)

/-- For `0 < β < 1/2`, `τ ↦ cParam β τ * τ^(-β)` is continuous at `tauStar β`. -/
theorem continuousAt_cParam_mul_rpow_tauStar {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    ContinuousAt (fun τ : ℝ ↦ cParam β τ * τ ^ (-β)) (tauStar β) :=
  (continuousAt_cParam_tauStar hβ0 hβhalf).mul (continuousAt_rpow_neg_beta_tauStar hβ0 hβhalf)

private theorem continuousAt_paramCond2LHS_tauStar {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    ContinuousAt (paramCond2LHS β) (tauStar β) := by
  have hrpow := continuousAt_rpow_neg_beta_tauStar hβ0 hβhalf
  have hinv := continuousAt_inv₀ (tauStar_pos hβ0 hβhalf).ne'
  exact (continuousAt_const.div (continuousAt_const.mul (hrpow.sub continuousAt_const))
    (den_tauStar_ne_zero hβ0 hβhalf)).mul
    ((continuousAt_const.add ((hrpow.mul continuousAt_const).div_const _)).sub
      ((continuousAt_const.mul hinv).mul continuousAt_const))

private theorem continuousAt_paramCond3LHS_tauStar {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2) :
    ContinuousAt (paramCond3LHS β) (tauStar β) := by
  have hrpow := continuousAt_rpow_neg_beta_tauStar hβ0 hβhalf
  have hinv := continuousAt_inv₀ (tauStar_pos hβ0 hβhalf).ne'
  exact (continuousAt_const.div (continuousAt_const.mul (hrpow.sub continuousAt_const))
    (den_tauStar_ne_zero hβ0 hβhalf)).mul
    ((continuousAt_const.add ((hrpow.mul continuousAt_const).div_const _)).add
      ((hinv.mul continuousAt_const).div_const _))

/-- For `0 < β < 1/2` satisfying `betaCondition β`, all three parameter inequalities hold
strictly for all `τ` in a left neighborhood of `tauStar β`. -/
theorem eventually_tau_param_conditions {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hβ : betaCondition β) :
    ∀ᶠ τ in 𝓝[<] (tauStar β),
      0 < τ ∧ τ < tauStar β ∧ cParam β τ < 1 ∧
        -1 < paramCond2LHS β τ ∧ paramCond3LHS β τ < 1 := by
  have hτs1 : tauStar β < 1 := tauStar_lt_one hβ0 hβhalf
  have hcond2_at : -1 < paramCond2LHS β (tauStar β) := by
    rw [paramCond2LHS_tauStar hβ0 hβhalf]
    linarith [one_sub_rpow_inv_lt_one hβ0 (by linarith : β < 1)]
  have h2 : ∀ᶠ τ in 𝓝[<] (tauStar β), -1 < paramCond2LHS β τ :=
    ((continuousAt_paramCond2LHS_tauStar hβ0 hβhalf).tendsto.mono_left
      nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hcond2_at)
  have h3 : ∀ᶠ τ in 𝓝[<] (tauStar β), paramCond3LHS β τ < 1 :=
    ((continuousAt_paramCond3LHS_tauStar hβ0 hβhalf).tendsto.mono_left
      nhdsWithin_le_nhds).eventually (Iio_mem_nhds (paramCond3LHS_tauStar_lt_one hβ0 hβhalf hβ))
  filter_upwards [Ioo_mem_nhdsLT (tauStar_pos hβ0 hβhalf), h2, h3] with τ hτ hτ2 hτ3
  exact ⟨hτ.1, hτ.2, (cParam_lt_one_iff hβ0 hβhalf hτ.1 (hτ.2.trans hτs1)).mpr hτ.2, hτ2, hτ3⟩

/-- For `0 < β < 1/2` satisfying `betaCondition β`, there exists `τ ∈ (0, tauStar β)` satisfying
all three parameter inequalities simultaneously. -/
theorem exists_tau_param_conditions {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hβ : betaCondition β) :
    ∃ τ : ℝ, 0 < τ ∧ τ < tauStar β ∧ cParam β τ < 1 ∧
      -1 < paramCond2LHS β τ ∧ paramCond3LHS β τ < 1 :=
  (eventually_tau_param_conditions hβ0 hβhalf hβ).exists

end Papers.arxiv_2307_07679
