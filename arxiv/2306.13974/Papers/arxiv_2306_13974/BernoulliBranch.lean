module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, T. Raja Sekhar, "On a
   degenerate boundary value problem to relativistic magnetohydrodynamics with a general
   pressure law", arXiv:2306.13974, https://arxiv.org/abs/2306.13974. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2306_13974.CharacteristicFrame
public import Papers.arxiv_2306_13974.RelativisticMHD

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# EOS Coefficient Functions and Bernoulli Branch Inversion for RMHD

Equation-of-state coefficients `D(ρ)`, `f(w)`, `B(ρ)`, `F₁(ρ, ϖ)`, `F₂`, `F(t)`, Bernoulli-branch
differentiation, and local `C²` sonic-branch inversion in `ϖ = M⁻¹` and `t = cos ω`, following
Barthwal and Raja Sekhar (`arXiv:2306.13974v1`).

## Main declarations

* `eosWeightD`, `eosFactorF`, `eosCoeffB`, `eosF1`, `eosF2`, `eosHodographF`,
  `contDiffOn_eosWeightD`, `contDiffOn_eosFactorF`, `contDiffOn_eosCoeffB`,
  `eosHodographF_eq_div`, `eosHodographF_at_zero`.
* `bernoulliSpeedSq`, `bernoulliSpeed`, `bernoulliMach`, `bernoulliVarpi`, `sonicConst`,
  `hasDerivAt_magnetoAcousticSpeed`, `hasDerivAt_bernoulliSpeed`, `deriv_w_wrt_q`,
  `hasDerivAt_bernoulliMach`, `hasDerivAt_bernoulliVarpi`, `exists_sonic_rho_of_varpi`,
  `exists_sonic_rho_of_t`, `sonicConst_quadraticEOS`.

## Source correspondence

* `main.tex` (`arXiv:2306.13974v1`): Section 2.1
  (`\eqref{eq: 2.20}`–`\eqref{eq: 2.25}`, lines 334–385) and Section 4.1 (`\eqref{eq: 4.4}`,
  lines 506–565).

## Formalization Notes

None for this module (upstream `κ₀ ≠ 0` continuity discrepancy documented in `RelativisticMHD`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Filter Set
open scoped Topology

/-! ### 1. Equation-of-State Coefficient Functions -/

/-- Thermodynamic weight `D(ρ) = i(ρ)^2 p''(ρ) + κ₀^2 n(ρ)^2 (1 - p'(ρ))`. -/
def eosWeightD (eos : EquationOfState) (ρ : ℝ) : ℝ :=
  enthalpy eos ρ ^ 2 * deriv (deriv eos.p) ρ +
    eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2 * (1 - deriv eos.p ρ)
/-- Dimensionless EOS factor `f(w) = γ_w^2 + 2 i^2 w^4 / (I_tot D(ρ))`. -/
def eosFactorF (eos : EquationOfState) (ρ : ℝ) : ℝ :=
  lorentzFactor (magnetoAcousticSpeed eos ρ) ^ 2 +
    2 * enthalpy eos ρ ^ 2 * magnetoAcousticSpeedSq eos ρ ^ 2 /
      (totalEnthalpy eos ρ * eosWeightD eos ρ)
/-- Positive dimensionless coefficient `B(ρ) = I_tot D(ρ) γ_w^2 f(w) / (2 i^2 w^2)`. -/
def eosCoeffB (eos : EquationOfState) (ρ : ℝ) : ℝ :=
  totalEnthalpy eos ρ * eosWeightD eos ρ * lorentzFactor (magnetoAcousticSpeed eos ρ) ^ 2 *
    eosFactorF eos ρ / (2 * enthalpy eos ρ ^ 2 * magnetoAcousticSpeedSq eos ρ)
/-- Characteristic coefficient `F₁(ρ, ϖ) = 2 I_tot D(ρ) γ_w^2 f(w) + 4 i^2 w^2 ϖ^2`. -/
def eosF1 (eos : EquationOfState) (ρ varpi : ℝ) : ℝ :=
  2 * totalEnthalpy eos ρ * eosWeightD eos ρ * lorentzFactor (magnetoAcousticSpeed eos ρ) ^ 2 *
    eosFactorF eos ρ + 4 * enthalpy eos ρ ^ 2 * magnetoAcousticSpeedSq eos ρ * varpi ^ 2
/-- Characteristic auxiliary coefficient `F₂ = I_tot q γ γ_w f(w) D(ρ) cos ω sin(2 ω)`. -/
def eosF2 (eos : EquationOfState) (ρ q ω : ℝ) : ℝ :=
  totalEnthalpy eos ρ * q * lorentzFactor q * lorentzFactor (magnetoAcousticSpeed eos ρ) *
    eosFactorF eos ρ * eosWeightD eos ρ * Real.cos ω * Real.sin (2 * ω)
/-- Hodograph coefficient `F(t) = (1 - t^2) * (B(ρ) + (1 - t^2))`. -/
def eosHodographF (eos : EquationOfState) (ρ t : ℝ) : ℝ :=
  (1 - t ^ 2) * (eosCoeffB eos ρ + (1 - t ^ 2))

theorem eosWeightD_def (eos : EquationOfState) (ρ : ℝ) :
    eosWeightD eos ρ = enthalpy eos ρ ^ 2 * deriv (deriv eos.p) ρ +
      eos.κ₀ ^ 2 * baryonDensity eos ρ ^ 2 * (1 - deriv eos.p ρ) := by rfl
theorem eosFactorF_def (eos : EquationOfState) (ρ : ℝ) :
    eosFactorF eos ρ = lorentzFactor (magnetoAcousticSpeed eos ρ) ^ 2 +
      2 * enthalpy eos ρ ^ 2 * magnetoAcousticSpeedSq eos ρ ^ 2 /
        (totalEnthalpy eos ρ * eosWeightD eos ρ) := by rfl
theorem eosCoeffB_def (eos : EquationOfState) (ρ : ℝ) :
    eosCoeffB eos ρ = totalEnthalpy eos ρ * eosWeightD eos ρ *
      lorentzFactor (magnetoAcousticSpeed eos ρ) ^ 2 * eosFactorF eos ρ /
        (2 * enthalpy eos ρ ^ 2 * magnetoAcousticSpeedSq eos ρ) := by rfl
theorem eosF1_def (eos : EquationOfState) (ρ varpi : ℝ) :
    eosF1 eos ρ varpi = 2 * totalEnthalpy eos ρ * eosWeightD eos ρ *
      lorentzFactor (magnetoAcousticSpeed eos ρ) ^ 2 * eosFactorF eos ρ +
        4 * enthalpy eos ρ ^ 2 * magnetoAcousticSpeedSq eos ρ * varpi ^ 2 := by rfl
theorem eosF2_def (eos : EquationOfState) (ρ q ω : ℝ) :
    eosF2 eos ρ q ω = totalEnthalpy eos ρ * q * lorentzFactor q *
      lorentzFactor (magnetoAcousticSpeed eos ρ) * eosFactorF eos ρ * eosWeightD eos ρ *
        Real.cos ω * Real.sin (2 * ω) := by rfl
theorem eosHodographF_def (eos : EquationOfState) (ρ t : ℝ) :
    eosHodographF eos ρ t = (1 - t ^ 2) * (eosCoeffB eos ρ + (1 - t ^ 2)) := by rfl

/-- Subluminal bound `w(ρ)^2 < 1` on `(0, ρMax)`. -/
theorem magnetoAcousticSpeed_sq_lt_one (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : magnetoAcousticSpeed eos ρ ^ 2 < 1 := by
  rw [magnetoAcousticSpeed_sq eos hρ]; exact magnetoAcousticSpeedSq_lt_one eos hρ

/-- Strict positivity of `D(ρ)` on `(0, ρMax)`. -/
theorem eosWeightD_pos (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    0 < eosWeightD eos ρ := by
  rw [eosWeightD_def]; have := enthalpy_pos eos hρ; have := eos.p_deriv2_pos ρ hρ
  have := sub_pos.mpr (p_deriv_lt_one eos hρ); positivity

/-- Strict positivity of `f(w)` on `(0, ρMax)`. -/
theorem eosFactorF_pos (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    0 < eosFactorF eos ρ := by
  rw [eosFactorF_def]; have := lorentzFactor_pos (magnetoAcousticSpeed_sq_lt_one eos hρ)
  have := enthalpy_pos eos hρ; have := magnetoAcousticSpeedSq_pos eos hρ
  have := totalEnthalpy_pos eos hρ; have := eosWeightD_pos eos hρ; positivity

/-- Strict positivity of `B(ρ)` on `(0, ρMax)`. -/
theorem eosCoeffB_pos (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    0 < eosCoeffB eos ρ := by
  rw [eosCoeffB_def]; have := lorentzFactor_pos (magnetoAcousticSpeed_sq_lt_one eos hρ)
  have := enthalpy_pos eos hρ; have := magnetoAcousticSpeedSq_pos eos hρ
  have := totalEnthalpy_pos eos hρ; have := eosWeightD_pos eos hρ
  have := eosFactorF_pos eos hρ; positivity

/-- Strict positivity of `F₁(ρ, ϖ)` on `(0, ρMax)` for all `ϖ : ℝ`. -/
theorem eosF1_pos (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) (varpi : ℝ) :
    0 < eosF1 eos ρ varpi := by
  rw [eosF1_def]; have := lorentzFactor_pos (magnetoAcousticSpeed_sq_lt_one eos hρ)
  have := enthalpy_pos eos hρ; have := magnetoAcousticSpeedSq_pos eos hρ
  have := totalEnthalpy_pos eos hρ; have := eosWeightD_pos eos hρ
  have := eosFactorF_pos eos hρ; positivity

/-- Normalized identity `F₁(ρ, ϖ) / (4 i^2 w^2) = B(ρ) + ϖ^2` on `(0, ρMax)`. -/
theorem eosF1_div_eq (eos : EquationOfState) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) (varpi : ℝ) :
    eosF1 eos ρ varpi / (4 * enthalpy eos ρ ^ 2 * magnetoAcousticSpeedSq eos ρ) =
      eosCoeffB eos ρ + varpi ^ 2 := by
  rw [eosF1_def, eosCoeffB_def]
  field_simp [ne_of_gt (enthalpy_pos eos hρ), ne_of_gt (magnetoAcousticSpeedSq_pos eos hρ)]; ring

/-- Relation `F(t) = (1 - t^2) F₁(ρ, √(1 - t^2)) / (4 i^2 w^2)` for `t^2 ≤ 1`. -/
theorem eosHodographF_eq_div (eos : EquationOfState) {ρ t : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax)
    (ht : t ^ 2 ≤ 1) :
    eosHodographF eos ρ t = (1 - t ^ 2) * eosF1 eos ρ (Real.sqrt (1 - t ^ 2)) /
      (4 * enthalpy eos ρ ^ 2 * magnetoAcousticSpeedSq eos ρ) := by
  rw [mul_div_assoc, eosF1_div_eq eos hρ, Real.sq_sqrt (by linarith), eosHodographF_def]

/-- Evaluation at the sonic line `t = 0`: `F(0) = 1 + B(ρ)`. -/
theorem eosHodographF_at_zero (eos : EquationOfState) (ρ : ℝ) :
    eosHodographF eos ρ 0 = 1 + eosCoeffB eos ρ := by rw [eosHodographF_def]; ring

/-- Strict lower bound `1 < F(0)` at the sonic line for admissible densities `ρ ∈ (0, ρMax)`. -/
theorem one_lt_eosHodographF_at_zero (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : 1 < eosHodographF eos ρ 0 := by
  rw [eosHodographF_at_zero]; linarith [eosCoeffB_pos eos hρ]

/-- Strict positivity of `F(t)` for admissible density `ρ ∈ (0, ρMax)` and `t^2 < 1`. -/
theorem eosHodographF_pos (eos : EquationOfState) {ρ t : ℝ} (hρ : ρ ∈ Set.Ioo 0 eos.ρMax)
    (ht : t ^ 2 < 1) : 0 < eosHodographF eos ρ t := by
  rw [eosHodographF_def]; exact mul_pos (by linarith) (by linarith [eosCoeffB_pos eos hρ])

/-- `C³` regularity of `w^2(ρ)` on `(0, ρMax)`. -/
theorem contDiffOn_magnetoAcousticSpeedSq (eos : EquationOfState) :
    ContDiffOn ℝ 3 (magnetoAcousticSpeedSq eos) (Set.Ioo 0 eos.ρMax) :=
  (eos.p_contDiff.deriv_of_isOpen isOpen_Ioo (by norm_num)).add
    ((contDiffOn_const.mul (((contDiffOn_baryonDensity eos).of_le (by norm_num)).pow 2)).div
      ((contDiffOn_enthalpy eos).of_le (by norm_num)) fun _ hρ ↦ ne_of_gt (enthalpy_pos eos hρ))

/-- `C³` regularity of `w(ρ)` on `(0, ρMax)`. -/
theorem contDiffOn_magnetoAcousticSpeed (eos : EquationOfState) :
    ContDiffOn ℝ 3 (magnetoAcousticSpeed eos) (Set.Ioo 0 eos.ρMax) :=
  (contDiffOn_magnetoAcousticSpeedSq eos).sqrt fun _ hρ ↦
    ne_of_gt (magnetoAcousticSpeedSq_pos eos hρ)

/-- `C³` regularity of `γ(w(ρ))` on `(0, ρMax)`. -/
theorem contDiffOn_lorentzFactor_sound (eos : EquationOfState) :
    ContDiffOn ℝ 3 (fun ρ ↦ lorentzFactor (magnetoAcousticSpeed eos ρ)) (Set.Ioo 0 eos.ρMax) :=
  (contDiffOn_lorentzFactor.of_le (by simp)).comp (contDiffOn_magnetoAcousticSpeed eos) fun _ hρ ↦
    ⟨by linarith [magnetoAcousticSpeed_pos eos hρ], magnetoAcousticSpeed_lt_one eos hρ⟩

/-- `C²` regularity of `D(ρ)` on `(0, ρMax)`. -/
theorem contDiffOn_eosWeightD (eos : EquationOfState) :
    ContDiffOn ℝ 2 (eosWeightD eos) (Set.Ioo 0 eos.ρMax) := by
  have hp' := eos.p_contDiff.deriv_of_isOpen isOpen_Ioo (m := 3) (by norm_num)
  exact ((((contDiffOn_enthalpy eos).of_le (by norm_num)).pow 2).mul
    (hp'.deriv_of_isOpen isOpen_Ioo (by norm_num))).add
    ((contDiffOn_const.mul (((contDiffOn_baryonDensity eos).of_le (by norm_num)).pow 2)).mul
      (contDiffOn_const.sub (hp'.of_le (by norm_num))))

/-- `C²` regularity of `f(w(ρ))` on `(0, ρMax)`. -/
theorem contDiffOn_eosFactorF (eos : EquationOfState) :
    ContDiffOn ℝ 2 (eosFactorF eos) (Set.Ioo 0 eos.ρMax) :=
  (((contDiffOn_lorentzFactor_sound eos).of_le (by norm_num)).pow 2).add
    (((contDiffOn_const.mul (((contDiffOn_enthalpy eos).of_le (by norm_num)).pow 2)).mul
      (((contDiffOn_magnetoAcousticSpeedSq eos).of_le (by norm_num)).pow 2)).div
      (((contDiffOn_totalEnthalpy eos).of_le (by norm_num)).mul (contDiffOn_eosWeightD eos))
      fun _ hρ ↦ ne_of_gt (mul_pos (totalEnthalpy_pos eos hρ) (eosWeightD_pos eos hρ)))

/-- `C²` regularity of `B(ρ)` on `(0, ρMax)`. -/
theorem contDiffOn_eosCoeffB (eos : EquationOfState) :
    ContDiffOn ℝ 2 (eosCoeffB eos) (Set.Ioo 0 eos.ρMax) :=
  (((((contDiffOn_totalEnthalpy eos).of_le (by norm_num)).mul (contDiffOn_eosWeightD eos)).mul
    (((contDiffOn_lorentzFactor_sound eos).of_le (by norm_num)).pow 2)).mul
    (contDiffOn_eosFactorF eos)).div
    ((contDiffOn_const.mul (((contDiffOn_enthalpy eos).of_le (by norm_num)).pow 2)).mul
      ((contDiffOn_magnetoAcousticSpeedSq eos).of_le (by norm_num)))
    fun _ hρ ↦ ne_of_gt (mul_pos (mul_pos two_pos (sq_pos_of_pos (enthalpy_pos eos hρ)))
      (magnetoAcousticSpeedSq_pos eos hρ))

/-! ### 2. Bernoulli Branch Differentiation and Sonic-Branch Inversion -/

/-- Squared flow speed along a Bernoulli branch: `q^2(ρ) = 1 - (I_tot(ρ) / (C n(ρ)))^2`. -/
def bernoulliSpeedSq (eos : EquationOfState) (C ρ : ℝ) : ℝ :=
  1 - (totalEnthalpy eos ρ / (C * baryonDensity eos ρ)) ^ 2
/-- Flow speed `q(ρ) = √(q^2(ρ))` along a Bernoulli branch with invariant `C`. -/
def bernoulliSpeed (eos : EquationOfState) (C ρ : ℝ) : ℝ := Real.sqrt (bernoulliSpeedSq eos C ρ)
/-- Proper Mach number `M(ρ) = properMach (q(ρ)) (w(ρ))` along a Bernoulli branch `C`. -/
def bernoulliMach (eos : EquationOfState) (C ρ : ℝ) : ℝ :=
  properMach (bernoulliSpeed eos C ρ) (magnetoAcousticSpeed eos ρ)
/-- Inverse proper Mach number `ϖ(ρ) = M(ρ)⁻¹` along a Bernoulli branch `C`. -/
def bernoulliVarpi (eos : EquationOfState) (C ρ : ℝ) : ℝ := (bernoulliMach eos C ρ)⁻¹
/-- Sonic Bernoulli constant `C_s(ρ_s) = γ(w(ρ_s)) I_tot(ρ_s) / n(ρ_s)` at `ρ_s`. -/
def sonicConst (eos : EquationOfState) (ρs : ℝ) : ℝ :=
  lorentzFactor (magnetoAcousticSpeed eos ρs) * totalEnthalpy eos ρs / baryonDensity eos ρs

theorem bernoulliSpeedSq_def (eos : EquationOfState) (C ρ : ℝ) :
    bernoulliSpeedSq eos C ρ = 1 - (totalEnthalpy eos ρ / (C * baryonDensity eos ρ)) ^ 2 := by rfl
theorem bernoulliSpeed_def (eos : EquationOfState) (C ρ : ℝ) :
    bernoulliSpeed eos C ρ = Real.sqrt (bernoulliSpeedSq eos C ρ) := by rfl
theorem bernoulliMach_def (eos : EquationOfState) (C ρ : ℝ) :
    bernoulliMach eos C ρ =
      properMach (bernoulliSpeed eos C ρ) (magnetoAcousticSpeed eos ρ) := by rfl
theorem bernoulliVarpi_def (eos : EquationOfState) (C ρ : ℝ) :
    bernoulliVarpi eos C ρ = (bernoulliMach eos C ρ)⁻¹ := by rfl
theorem sonicConst_def (eos : EquationOfState) (ρs : ℝ) :
    sonicConst eos ρs = lorentzFactor (magnetoAcousticSpeed eos ρs) * totalEnthalpy eos ρs /
      baryonDensity eos ρs := by rfl

/-- Derivative of the magneto-acoustic speed: `dw/dρ = D(ρ) / (2 i(ρ)^2 w(ρ))`. -/
theorem hasDerivAt_magnetoAcousticSpeed (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    HasDerivAt (magnetoAcousticSpeed eos)
      (eosWeightD eos ρ / (2 * enthalpy eos ρ ^ 2 * magnetoAcousticSpeed eos ρ)) ρ := by
  refine ((hasDerivAt_magnetoAcousticSpeedSq eos hρ).sqrt
    (ne_of_gt (magnetoAcousticSpeedSq_pos eos hρ))).congr_deriv ?_
  rw [eosWeightD_def, ← magnetoAcousticSpeed_def]
  field_simp [ne_of_gt (enthalpy_pos eos hρ), ne_of_gt (magnetoAcousticSpeed_pos eos hρ)]

/-- Strict positivity of `dw/dρ` on `(0, ρMax)`. -/
theorem deriv_magnetoAcousticSpeed_pos (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) : 0 < deriv (magnetoAcousticSpeed eos) ρ := by
  rw [(hasDerivAt_magnetoAcousticSpeed eos hρ).deriv]
  have := eosWeightD_pos eos hρ; have := enthalpy_pos eos hρ
  have := magnetoAcousticSpeed_pos eos hρ; positivity

private lemma hasDerivAt_mul_lorentzFactor {x : ℝ} (hx : x ^ 2 < 1) :
    HasDerivAt (fun s ↦ lorentzFactor s * s) (lorentzFactor x ^ 3) x := by
  refine ((hasDerivAt_lorentzFactor hx).mul (hasDerivAt_id x)).congr_deriv ?_
  change lorentzFactor x ^ 3 * x * x + lorentzFactor x * 1 = lorentzFactor x ^ 3
  linear_combination -lorentzFactor x * lorentzFactor_sq_sub_one hx

private lemma hasDerivAt_sound_mul_lorentzFactor (eos : EquationOfState) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) :
    HasDerivAt (fun s ↦ magnetoAcousticSpeed eos s * lorentzFactor (magnetoAcousticSpeed eos s))
      (lorentzFactor (magnetoAcousticSpeed eos ρ) ^ 3 *
        deriv (magnetoAcousticSpeed eos) ρ) ρ := by
  have hw_d := hasDerivAt_magnetoAcousticSpeed eos hρ
  simpa [Function.comp_def, hw_d.deriv, mul_comm (lorentzFactor _)] using
    (hasDerivAt_mul_lorentzFactor (magnetoAcousticSpeed_sq_lt_one eos hρ)).comp ρ hw_d

section BernoulliBranch

variable (eos : EquationOfState) {C ρ : ℝ}
variable (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) (hC : totalEnthalpy eos ρ < C * baryonDensity eos ρ)
include hρ hC

/-- Along a Bernoulli branch with `I_tot(ρ) < C n(ρ)`, `q^2(ρ) ∈ (0, 1)`. -/
theorem bernoulliSpeedSq_mem_Ioo : bernoulliSpeedSq eos C ρ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hCn : 0 < C * baryonDensity eos ρ := lt_trans (totalEnthalpy_pos eos hρ) hC
  have := div_pos (totalEnthalpy_pos eos hρ) hCn; have := (div_lt_one hCn).mpr hC
  rw [bernoulliSpeedSq_def]; exact ⟨by nlinarith, by nlinarith⟩

/-- Along a Bernoulli branch with `I_tot(ρ) < C n(ρ)`, `q(ρ) ∈ (0, 1)`. -/
theorem bernoulliSpeed_mem_Ioo : bernoulliSpeed eos C ρ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hsq := bernoulliSpeedSq_mem_Ioo eos hρ hC
  exact ⟨Real.sqrt_pos.mpr hsq.1,
    by rw [bernoulliSpeed_def, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hsq.1.le hsq.2⟩

/-- Squared Bernoulli speed: `q(ρ)^2 = q^2(ρ)`. -/
theorem bernoulliSpeed_sq : bernoulliSpeed eos C ρ ^ 2 = bernoulliSpeedSq eos C ρ :=
  Real.sq_sqrt (bernoulliSpeedSq_mem_Ioo eos hρ hC).1.le

/-- Lorentz factor on the Bernoulli branch: `γ(q(ρ)) = C n(ρ) / I_tot(ρ)`. -/
theorem lorentzFactor_bernoulliSpeed :
    lorentzFactor (bernoulliSpeed eos C ρ) = C * baryonDensity eos ρ / totalEnthalpy eos ρ := by
  have hr : 0 < totalEnthalpy eos ρ / (C * baryonDensity eos ρ) :=
    div_pos (totalEnthalpy_pos eos hρ) (lt_trans (totalEnthalpy_pos eos hρ) hC)
  rw [lorentzFactor_def, bernoulliSpeed_sq eos hρ hC, bernoulliSpeedSq_def, sub_sub_cancel,
    Real.sqrt_sq hr.le, inv_div]

/-- Bernoulli's law holds identically on the Bernoulli branch. -/
theorem bernoulliQuantity_bernoulliSpeed :
    bernoulliQuantity eos ρ (bernoulliSpeed eos C ρ) = C := by
  rw [bernoulliQuantity_def, lorentzFactor_bernoulliSpeed eos hρ hC]
  field_simp [ne_of_gt (totalEnthalpy_pos eos hρ), ne_of_gt (baryonDensity_pos eos ρ)]

/-- Strict positivity of the proper Mach number along a Bernoulli branch. -/
theorem bernoulliMach_pos : 0 < bernoulliMach eos C ρ := by
  have hq := bernoulliSpeed_mem_Ioo eos hρ hC
  exact properMach_pos hq.1 (by nlinarith [hq.1, hq.2]) (magnetoAcousticSpeed_pos eos hρ)
    (magnetoAcousticSpeed_sq_lt_one eos hρ)

/-- Strict positivity of `ϖ(ρ) = M(ρ)⁻¹` along a Bernoulli branch. -/
theorem bernoulliVarpi_pos : 0 < bernoulliVarpi eos C ρ :=
  inv_pos.mpr (bernoulliMach_pos eos hρ hC)

/-- Derivative of the Bernoulli flow speed: `dq/dρ = -w^2 / (I_tot γ^2 q)`. -/
theorem hasDerivAt_bernoulliSpeed :
    HasDerivAt (bernoulliSpeed eos C)
      (-(magnetoAcousticSpeedSq eos ρ /
        (totalEnthalpy eos ρ * lorentzFactor (bernoulliSpeed eos C ρ) ^ 2 *
          bernoulliSpeed eos C ρ))) ρ := by
  have hCne : C ≠ 0 := ne_of_gt ((mul_pos_iff_of_pos_right (baryonDensity_pos eos ρ)).mp
    (lt_trans (totalEnthalpy_pos eos hρ) hC))
  have hn_ne := ne_of_gt (baryonDensity_pos eos ρ)
  have hH : HasDerivAt (fun s ↦ totalEnthalpy eos s / (C * baryonDensity eos s))
      (magnetoAcousticSpeedSq eos ρ / (C * baryonDensity eos ρ)) ρ := by
    rw [show (fun s ↦ totalEnthalpy eos s / (C * baryonDensity eos s)) =
      fun s ↦ C⁻¹ * (totalEnthalpy eos s / baryonDensity eos s) by ext s; field_simp [hCne]]
    refine ((hasDerivAt_totalEnthalpy_div_baryonDensity eos hρ).const_mul C⁻¹).congr_deriv ?_
    field_simp [hCne, hn_ne]
  have hq2 : HasDerivAt (bernoulliSpeedSq eos C)
      (-(2 * (totalEnthalpy eos ρ / (C * baryonDensity eos ρ)) *
        (magnetoAcousticSpeedSq eos ρ / (C * baryonDensity eos ρ)))) ρ :=
    ((hasDerivAt_const ρ (1 : ℝ)).fun_sub (hH.fun_pow 2)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  refine (hq2.sqrt (ne_of_gt (bernoulliSpeedSq_mem_Ioo eos hρ hC).1)).congr_deriv ?_
  rw [lorentzFactor_bernoulliSpeed eos hρ hC, ← bernoulliSpeed_def]
  field_simp [hCne, hn_ne, ne_of_gt (totalEnthalpy_pos eos hρ),
    ne_of_gt (bernoulliSpeed_mem_Ioo eos hρ hC).1]

/-- Strict negativity of `dq/dρ` along a Bernoulli branch. -/
theorem deriv_bernoulliSpeed_neg : deriv (bernoulliSpeed eos C) ρ < 0 := by
  have hq := bernoulliSpeed_mem_Ioo eos hρ hC; rw [(hasDerivAt_bernoulliSpeed eos hρ hC).deriv]
  have := magnetoAcousticSpeedSq_pos eos hρ; have := totalEnthalpy_pos eos hρ
  have := lorentzFactor_pos (by nlinarith [hq.1, hq.2] : bernoulliSpeed eos C ρ ^ 2 < 1)
  have := hq.1; exact neg_lt_zero.mpr (by positivity)

/-- Ratio `dw/dq = -I_tot q γ^2 D(ρ) / (2 i^2 w^3) < 0` along a Bernoulli branch. -/
theorem deriv_w_wrt_q :
    deriv (magnetoAcousticSpeed eos) ρ / deriv (bernoulliSpeed eos C) ρ =
      -(totalEnthalpy eos ρ * bernoulliSpeed eos C ρ *
          lorentzFactor (bernoulliSpeed eos C ρ) ^ 2 * eosWeightD eos ρ /
        (2 * enthalpy eos ρ ^ 2 * magnetoAcousticSpeed eos ρ ^ 3)) ∧
      deriv (magnetoAcousticSpeed eos) ρ / deriv (bernoulliSpeed eos C) ρ < 0 := by
  have hq := bernoulliSpeed_mem_Ioo eos hρ hC
  have hγ := lorentzFactor_pos (by nlinarith [hq.1, hq.2] : bernoulliSpeed eos C ρ ^ 2 < 1)
  refine ⟨?_, div_neg_of_pos_of_neg (deriv_magnetoAcousticSpeed_pos eos hρ)
    (deriv_bernoulliSpeed_neg eos hρ hC)⟩
  rw [(hasDerivAt_magnetoAcousticSpeed eos hρ).deriv,
    (hasDerivAt_bernoulliSpeed eos hρ hC).deriv, ← magnetoAcousticSpeed_sq eos hρ]
  field_simp [ne_of_gt (enthalpy_pos eos hρ), ne_of_gt (totalEnthalpy_pos eos hρ), ne_of_gt hγ,
    ne_of_gt (magnetoAcousticSpeed_pos eos hρ), ne_of_gt hq.1]

/-- Derivative of the proper Mach number along a Bernoulli branch. -/
theorem hasDerivAt_bernoulliMach :
    HasDerivAt (bernoulliMach eos C)
      (bernoulliMach eos C ρ *
        (deriv (bernoulliSpeed eos C) ρ /
            (bernoulliSpeed eos C ρ * (1 - bernoulliSpeed eos C ρ ^ 2)) -
          deriv (magnetoAcousticSpeed eos) ρ /
            (magnetoAcousticSpeed eos ρ * (1 - magnetoAcousticSpeed eos ρ ^ 2)))) ρ := by
  have hq := bernoulliSpeed_mem_Ioo eos hρ hC
  have hqsq : bernoulliSpeed eos C ρ ^ 2 < 1 := by nlinarith [hq.1, hq.2]
  have hwpos := magnetoAcousticSpeed_pos eos hρ
  have hwsq := magnetoAcousticSpeed_sq_lt_one eos hρ
  have hq_d := hasDerivAt_bernoulliSpeed eos hρ hC
  have hnum : HasDerivAt (fun s ↦ lorentzFactor (bernoulliSpeed eos C s) * bernoulliSpeed eos C s)
      (lorentzFactor (bernoulliSpeed eos C ρ) ^ 3 * deriv (bernoulliSpeed eos C) ρ) ρ := by
    simpa [Function.comp_def, hq_d.deriv] using (hasDerivAt_mul_lorentzFactor hqsq).comp ρ hq_d
  have hM_eq : bernoulliMach eos C = fun s ↦
      (lorentzFactor (bernoulliSpeed eos C s) * bernoulliSpeed eos C s) /
        (magnetoAcousticSpeed eos s * lorentzFactor (magnetoAcousticSpeed eos s)) := by
    ext s; rw [bernoulliMach_def, properMach_def]
  have hM_d : HasDerivAt (bernoulliMach eos C) _ ρ :=
    hM_eq ▸ hnum.fun_div (hasDerivAt_sound_mul_lorentzFactor eos hρ)
      (mul_ne_zero (ne_of_gt hwpos) (ne_of_gt (lorentzFactor_pos hwsq)))
  refine hM_d.congr_deriv ?_
  have hγ3 (x : ℝ) (hx : x ^ 2 < 1) :
      lorentzFactor x ^ 3 = lorentzFactor x * (1 - x ^ 2)⁻¹ := by
    rw [pow_succ, mul_comm _ (lorentzFactor _), lorentzFactor_sq hx]
  rw [bernoulliMach_def, properMach_def, hγ3 _ hqsq, hγ3 _ hwsq]
  field_simp [ne_of_gt hq.1, ne_of_gt hwpos, show 1 - bernoulliSpeed eos C ρ ^ 2 ≠ 0 by linarith,
    show 1 - magnetoAcousticSpeed eos ρ ^ 2 ≠ 0 by linarith,
    ne_of_gt (lorentzFactor_pos hqsq), ne_of_gt (lorentzFactor_pos hwsq)]

/-- Strict negativity of `dM/dρ` and strict positivity of `dM/dq` along a Bernoulli branch. -/
theorem deriv_bernoulliMach_neg :
    deriv (bernoulliMach eos C) ρ < 0 ∧
      0 < deriv (bernoulliMach eos C) ρ / deriv (bernoulliSpeed eos C) ρ := by
  have hq := bernoulliSpeed_mem_Ioo eos hρ hC
  have hneg : deriv (bernoulliMach eos C) ρ < 0 := by
    rw [(hasDerivAt_bernoulliMach eos hρ hC).deriv]
    have h1 := div_neg_of_neg_of_pos (deriv_bernoulliSpeed_neg eos hρ hC)
      (mul_pos hq.1 (by nlinarith [hq.1, hq.2] : 0 < 1 - bernoulliSpeed eos C ρ ^ 2))
    have h2 := div_pos (deriv_magnetoAcousticSpeed_pos eos hρ)
      (mul_pos (magnetoAcousticSpeed_pos eos hρ)
        (by linarith [magnetoAcousticSpeed_sq_lt_one eos hρ] :
          0 < 1 - magnetoAcousticSpeed eos ρ ^ 2))
    exact mul_neg_of_pos_of_neg (bernoulliMach_pos eos hρ hC) (by linarith)
  exact ⟨hneg, div_pos_of_neg_of_neg hneg (deriv_bernoulliSpeed_neg eos hρ hC)⟩

/-- Derivative of `ϖ(ρ) = M(ρ)⁻¹` along a Bernoulli branch:
`dϖ/dρ = ϖ F₁(ρ, ϖ) / (4 i^2 w^2 I_tot γ_w^2)`. -/
theorem hasDerivAt_bernoulliVarpi :
    HasDerivAt (bernoulliVarpi eos C)
      (bernoulliVarpi eos C ρ * eosF1 eos ρ (bernoulliVarpi eos C ρ) /
        (4 * enthalpy eos ρ ^ 2 * magnetoAcousticSpeedSq eos ρ *
          totalEnthalpy eos ρ * lorentzFactor (magnetoAcousticSpeed eos ρ) ^ 2)) ρ := by
  have hMne := ne_of_gt (bernoulliMach_pos eos hρ hC); have hq := bernoulliSpeed_mem_Ioo eos hρ hC
  have hqsq : bernoulliSpeed eos C ρ ^ 2 < 1 := by nlinarith [hq.1, hq.2]
  have hwpos := magnetoAcousticSpeed_pos eos hρ; have hw_sq := magnetoAcousticSpeed_sq eos hρ
  have hwsq := magnetoAcousticSpeed_sq_lt_one eos hρ
  refine ((hasDerivAt_bernoulliMach eos hρ hC).fun_inv hMne).congr_deriv ?_
  rw [(hasDerivAt_bernoulliSpeed eos hρ hC).deriv, (hasDerivAt_magnetoAcousticSpeed eos hρ).deriv]
  set q := bernoulliSpeed eos C ρ; set w := magnetoAcousticSpeed eos ρ
  set γq := lorentzFactor q; set γw := lorentzFactor w; set ϖ := bernoulliVarpi eos C ρ
  have hi := ne_of_gt (enthalpy_pos eos hρ); have hI := ne_of_gt (totalEnthalpy_pos eos hρ)
  have hD := ne_of_gt (eosWeightD_pos eos hρ)
  have hγq : γq ≠ 0 := ne_of_gt (lorentzFactor_pos hqsq)
  have hγw : γw ≠ 0 := ne_of_gt (lorentzFactor_pos hwsq)
  have ⟨h1q, h1w⟩ : 1 - q ^ 2 ≠ 0 ∧ 1 - w ^ 2 ≠ 0 := ⟨by linarith, by linarith⟩
  have hq_inv : q⁻¹ ^ 2 = 1 + ϖ ^ 2 / (w ^ 2 * γw ^ 2) := by
    have hϖ_div : ϖ ^ 2 / (w ^ 2 * γw ^ 2) = (γq ^ 2 * q ^ 2)⁻¹ := by
      have hϖ1 : ϖ = w * γw / (γq * q) := by
        dsimp only [ϖ]; rw [bernoulliVarpi_def, bernoulliMach_def, properMach_def, inv_div]
      rw [hϖ1]; field_simp [ne_of_gt hq.1, ne_of_gt hwpos, hγq, hγw]
    rw [hϖ_div, inv_pow, ← one_div, ← one_div,
      one_add_div (mul_ne_zero (pow_ne_zero 2 hγq) (pow_ne_zero 2 (ne_of_gt hq.1))),
      div_eq_div_iff (pow_ne_zero 2 (ne_of_gt hq.1))
        (mul_ne_zero (pow_ne_zero 2 hγq) (pow_ne_zero 2 (ne_of_gt hq.1)))]
    linear_combination q ^ 2 * lorentzFactor_sq_mul_sub hqsq
  have hF1_exp : eosF1 eos ρ ϖ = 2 * totalEnthalpy eos ρ * eosWeightD eos ρ * γw ^ 4 +
      4 * enthalpy eos ρ ^ 2 * w ^ 4 * γw ^ 2 + 4 * enthalpy eos ρ ^ 2 * w ^ 2 * ϖ ^ 2 := by
    rw [eosF1_def, eosFactorF_def, ← hw_sq]; field_simp [hI, hD]; ring
  have hstep : -(bernoulliMach eos C ρ *
        (-(magnetoAcousticSpeedSq eos ρ / (totalEnthalpy eos ρ * γq ^ 2 * q)) /
            (q * (1 - q ^ 2)) -
          eosWeightD eos ρ / (2 * enthalpy eos ρ ^ 2 * w) / (w * (1 - w ^ 2)))) /
        bernoulliMach eos C ρ ^ 2 =
      ϖ * (w ^ 2 / totalEnthalpy eos ρ * q⁻¹ ^ 2 +
        γw ^ 2 * eosWeightD eos ρ / (2 * enthalpy eos ρ ^ 2 * w ^ 2)) := by
    rw [← hw_sq, show ϖ = (bernoulliMach eos C ρ)⁻¹ from rfl,
      lorentzFactor_sq hqsq, lorentzFactor_sq hwsq]
    field_simp [hMne, hI, hi, ne_of_gt hq.1, ne_of_gt hwpos, h1q, h1w]; ring
  rw [hstep, hq_inv, hF1_exp, ← hw_sq]; field_simp [hi, hI, ne_of_gt hwpos, hγw]; ring

/-- Strict positivity of `dϖ/dρ` along a Bernoulli branch. -/
theorem deriv_bernoulliVarpi_pos : 0 < deriv (bernoulliVarpi eos C) ρ := by
  rw [(hasDerivAt_bernoulliVarpi eos hρ hC).deriv]
  have := bernoulliVarpi_pos eos hρ hC; have := eosF1_pos eos hρ (bernoulliVarpi eos C ρ)
  have := enthalpy_pos eos hρ; have := magnetoAcousticSpeedSq_pos eos hρ
  have := totalEnthalpy_pos eos hρ
  have := lorentzFactor_pos (magnetoAcousticSpeed_sq_lt_one eos hρ); positivity

/-- Ratio `dϖ/dw = ϖ F₁(ρ, ϖ) / (2 I_tot D(ρ) γ_w^2 w)` along a Bernoulli branch. -/
theorem deriv_varpi_wrt_w :
    deriv (bernoulliVarpi eos C) ρ / deriv (magnetoAcousticSpeed eos) ρ =
      bernoulliVarpi eos C ρ * eosF1 eos ρ (bernoulliVarpi eos C ρ) /
        (2 * totalEnthalpy eos ρ * eosWeightD eos ρ *
          lorentzFactor (magnetoAcousticSpeed eos ρ) ^ 2 * magnetoAcousticSpeed eos ρ) := by
  rw [(hasDerivAt_bernoulliVarpi eos hρ hC).deriv, (hasDerivAt_magnetoAcousticSpeed eos hρ).deriv,
    ← magnetoAcousticSpeed_sq eos hρ]
  field_simp [ne_of_gt (enthalpy_pos eos hρ), ne_of_gt (totalEnthalpy_pos eos hρ),
    ne_of_gt (eosWeightD_pos eos hρ), ne_of_gt (magnetoAcousticSpeed_pos eos hρ),
    ne_of_gt (lorentzFactor_pos (magnetoAcousticSpeed_sq_lt_one eos hρ))]; ring

/-- Key Bernoulli derivative identity `d/dρ (w γ_w / γ) = (γ_w / γ) f(w) dw/dρ`. -/
theorem hasDerivAt_w_mul_gamma_div_gamma :
    HasDerivAt (fun s ↦ magnetoAcousticSpeed eos s *
        lorentzFactor (magnetoAcousticSpeed eos s) / lorentzFactor (bernoulliSpeed eos C s))
      (lorentzFactor (magnetoAcousticSpeed eos ρ) / lorentzFactor (bernoulliSpeed eos C ρ) *
        eosFactorF eos ρ * deriv (magnetoAcousticSpeed eos) ρ) ρ := by
  have hq := bernoulliSpeed_mem_Ioo eos hρ hC; have hq_d := hasDerivAt_bernoulliSpeed eos hρ hC
  have hqsq : bernoulliSpeed eos C ρ ^ 2 < 1 := by nlinarith [hq.1, hq.2]
  have hden : HasDerivAt (fun s ↦ lorentzFactor (bernoulliSpeed eos C s))
      (lorentzFactor (bernoulliSpeed eos C ρ) ^ 3 * bernoulliSpeed eos C ρ *
        deriv (bernoulliSpeed eos C) ρ) ρ := by
    simpa [Function.comp_def, hq_d.deriv, mul_assoc] using
      (hasDerivAt_lorentzFactor hqsq).comp ρ hq_d
  refine ((hasDerivAt_sound_mul_lorentzFactor eos hρ).div hden
    (ne_of_gt (lorentzFactor_pos hqsq))).congr_deriv ?_
  rw [hq_d.deriv, (hasDerivAt_magnetoAcousticSpeed eos hρ).deriv, eosFactorF_def,
    ← magnetoAcousticSpeed_sq eos hρ]
  field_simp [ne_of_gt (lorentzFactor_pos hqsq), ne_of_gt (enthalpy_pos eos hρ),
    ne_of_gt (totalEnthalpy_pos eos hρ), ne_of_gt (eosWeightD_pos eos hρ),
    ne_of_gt (magnetoAcousticSpeed_pos eos hρ), ne_of_gt hq.1]; ring

end BernoulliBranch

/-- At a sonic density `ρ_s ∈ (0, ρMax)` with `C_s = sonicConst eos ρ_s`, `q(ρ_s) = w(ρ_s)`,
`M(ρ_s) = 1`, and `ϖ(ρ_s) = 1`. -/
theorem sonicConst_spec (eos : EquationOfState) {ρs : ℝ} (hρs : ρs ∈ Set.Ioo 0 eos.ρMax) :
    totalEnthalpy eos ρs < sonicConst eos ρs * baryonDensity eos ρs ∧
      bernoulliSpeed eos (sonicConst eos ρs) ρs = magnetoAcousticSpeed eos ρs ∧
      bernoulliMach eos (sonicConst eos ρs) ρs = 1 ∧
      bernoulliVarpi eos (sonicConst eos ρs) ρs = 1 := by
  have hw_pos := magnetoAcousticSpeed_pos eos hρs
  have hw_lt := magnetoAcousticSpeed_sq_lt_one eos hρs
  have hγw_gt : 1 < lorentzFactor (magnetoAcousticSpeed eos ρs) := by
    have hsq : 1 < lorentzFactor (magnetoAcousticSpeed eos ρs) ^ 2 :=
      (lorentzFactor_sq hw_lt).symm ▸ one_lt_inv_iff₀.mpr ⟨by linarith, by nlinarith [hw_pos]⟩
    nlinarith [lorentzFactor_pos hw_lt]
  have hn_ne := ne_of_gt (baryonDensity_pos eos ρs)
  have hC : totalEnthalpy eos ρs < sonicConst eos ρs * baryonDensity eos ρs := by
    rw [sonicConst_def, div_mul_cancel₀ _ hn_ne]
    exact lt_mul_of_one_lt_left (totalEnthalpy_pos eos hρs) hγw_gt
  have hq_eq : bernoulliSpeed eos (sonicConst eos ρs) ρs = magnetoAcousticSpeed eos ρs := by
    rw [bernoulliSpeed_def, bernoulliSpeedSq_def, sonicConst_def, div_mul_cancel₀ _ hn_ne,
      div_mul_cancel_right₀ (ne_of_gt (totalEnthalpy_pos eos hρs)), inv_pow,
      lorentzFactor_sq hw_lt, inv_inv, sub_sub_cancel, Real.sqrt_sq hw_pos.le]
  have hM_eq : bernoulliMach eos (sonicConst eos ρs) ρs = 1 := by
    rw [bernoulliMach_def, hq_eq]; exact properMach_self hw_pos hw_lt
  exact ⟨hC, hq_eq, hM_eq, by rw [bernoulliVarpi_def, hM_eq, inv_one]⟩

private lemma contDiffAt_bernoulliVarpi (eos : EquationOfState) {C ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo 0 eos.ρMax) (hC : totalEnthalpy eos ρ < C * baryonDensity eos ρ) :
    ContDiffAt ℝ 2 (bernoulliVarpi eos C) ρ := by
  rw [show bernoulliVarpi eos C = fun s ↦
    ((lorentzFactor (bernoulliSpeed eos C s) * bernoulliSpeed eos C s) /
      (magnetoAcousticSpeed eos s * lorentzFactor (magnetoAcousticSpeed eos s)))⁻¹ by
    ext s; rw [bernoulliVarpi_def, bernoulliMach_def, properMach_def]]
  have hmem : Set.Ioo 0 eos.ρMax ∈ 𝓝 ρ := isOpen_Ioo.mem_nhds hρ
  have hq_cd : ContDiffAt ℝ 2 (bernoulliSpeed eos C) ρ :=
    (contDiffAt_const.sub (((((contDiffOn_totalEnthalpy eos).of_le (by norm_num)).contDiffAt hmem
      : ContDiffAt ℝ 2 _ ρ).div (contDiffAt_const.mul
        (((contDiffOn_baryonDensity eos).of_le (by norm_num)).contDiffAt hmem))
      (ne_of_gt (lt_trans (totalEnthalpy_pos eos hρ) hC))).pow 2)).sqrt
      (ne_of_gt (bernoulliSpeedSq_mem_Ioo eos hρ hC).1)
  have hq_mem := bernoulliSpeed_mem_Ioo eos hρ hC
  exact ((((contDiffOn_lorentzFactor.of_le (by simp)).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hq_mem.1], hq_mem.2⟩)).comp ρ hq_cd |>.mul hq_cd).div
    ((((contDiffOn_magnetoAcousticSpeed eos).of_le (by norm_num)).contDiffAt hmem).mul
      (((contDiffOn_lorentzFactor_sound eos).of_le (by norm_num)).contDiffAt hmem))
    (mul_ne_zero (ne_of_gt (magnetoAcousticSpeed_pos eos hρ))
      (ne_of_gt (lorentzFactor_pos (magnetoAcousticSpeed_sq_lt_one eos hρ))))).inv
    (by simp only [Pi.div_apply, Function.comp_apply, ← properMach_def, ← bernoulliMach_def]
        exact ne_of_gt (bernoulliMach_pos eos hρ hC))

/-- Local `C²` sonic-branch inversion in `ϖ`: for any sonic density `ρ_s ∈ (0, ρMax)` and
`C_s = sonicConst eos ρ_s`, there exist `η ∈ (0, 1)` and a strictly increasing `C²` inverse map
`ρOfVarpi` on `(1 - η, 1 + η)` with `ρOfVarpi 1 = ρ_s` and
`bernoulliVarpi eos C_s (ρOfVarpi ϖ) = ϖ`. -/
theorem exists_sonic_rho_of_varpi (eos : EquationOfState) {ρs : ℝ}
    (hρs : ρs ∈ Set.Ioo 0 eos.ρMax) :
    let Cs := sonicConst eos ρs
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ ρOfVarpi : ℝ → ℝ,
      ContDiffOn ℝ 2 ρOfVarpi (Set.Ioo (1 - η) (1 + η)) ∧
      StrictMonoOn ρOfVarpi (Set.Ioo (1 - η) (1 + η)) ∧
      ρOfVarpi 1 = ρs ∧
      ∀ ϖ ∈ Set.Ioo (1 - η) (1 + η),
        ρOfVarpi ϖ ∈ Set.Ioo 0 eos.ρMax ∧
        totalEnthalpy eos (ρOfVarpi ϖ) < Cs * baryonDensity eos (ρOfVarpi ϖ) ∧
        bernoulliVarpi eos Cs (ρOfVarpi ϖ) = ϖ ∧
        0 < deriv ρOfVarpi ϖ := by
  intro Cs; obtain ⟨hCs, -, -, hϖs⟩ := sonicConst_spec eos hρs
  have hf_cd := contDiffAt_bernoulliVarpi eos hρs hCs
  have hf_d := hasDerivAt_bernoulliVarpi eos hρs hCs
  have hf_fderiv := (hf_d.deriv ▸ hf_d).hasFDerivAt_equiv
    (ne_of_gt (deriv_bernoulliVarpi_pos eos hρs hCs))
  have h2ne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  set g := hf_cd.localInverse hf_fderiv h2ne
  have hg1 : g 1 = ρs := by simpa [hϖs] using hf_cd.localInverse_apply_image hf_fderiv h2ne
  have hg_cd : ContDiffAt ℝ 2 g 1 := by simpa [hϖs] using hf_cd.to_localInverse hf_fderiv h2ne
  have hg_rinv : ∀ᶠ ϖ in 𝓝 (1 : ℝ), bernoulliVarpi eos Cs (g ϖ) = ϖ := by
    have h := (hf_cd.hasStrictFDerivAt hf_fderiv h2ne).eventually_right_inverse; rwa [hϖs] at h
  have hg_tend : Tendsto g (𝓝 1) (𝓝 ρs) := hg1 ▸ hg_cd.continuousAt.tendsto
  have hg_C : ∀ᶠ ϖ in 𝓝 (1 : ℝ), totalEnthalpy eos (g ϖ) < Cs * baryonDensity eos (g ϖ) :=
    hg_tend.eventually (((contDiffOn_totalEnthalpy eos).continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds hρs)).eventually_lt (continuousAt_const.mul
        ((contDiffOn_baryonDensity eos).continuousOn.continuousAt (isOpen_Ioo.mem_nhds hρs))) hCs)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    (((hg_tend.eventually (isOpen_Ioo.mem_nhds hρs)).and hg_C).and
      (hg_rinv.and (hg_cd.eventually (by norm_num))))
  set η := min (ε / 2) (1 / 2 : ℝ)
  have hη : η ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hε_pos) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hprops : ∀ ϖ ∈ Set.Ioo (1 - η) (1 + η), g ϖ ∈ Set.Ioo 0 eos.ρMax ∧
      totalEnthalpy eos (g ϖ) < Cs * baryonDensity eos (g ϖ) ∧
      bernoulliVarpi eos Cs (g ϖ) = ϖ ∧ ContDiffAt ℝ 2 g ϖ := fun ϖ hϖ ↦ by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hball (y := ϖ) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hϖ.1, hϖ.2, min_le_left (ε / 2) (1 / 2)])
    exact ⟨h1, h2, h3, h4⟩
  have hg_cdOn : ContDiffOn ℝ 2 g (Set.Ioo (1 - η) (1 + η)) :=
    fun ϖ hϖ ↦ (hprops ϖ hϖ).2.2.2.contDiffWithinAt
  have hg_dpos : ∀ ϖ ∈ Set.Ioo (1 - η) (1 + η), 0 < deriv g ϖ := fun ϖ hϖ ↦ by
    obtain ⟨h1, h2, -, h4⟩ := hprops ϖ hϖ
    have hfd := hasDerivAt_bernoulliVarpi eos h1 h2; have hp := deriv_bernoulliVarpi_pos eos h1 h2
    have hrev : ∀ᶠ y in 𝓝 ϖ, bernoulliVarpi eos Cs (g y) = y :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hϖ) fun y hy ↦ (hprops y hy).2.2.1
    rw [(hfd.differentiableAt.hasDerivAt.of_local_left_inverse
      h4.continuousAt (ne_of_gt hp) hrev).deriv]
    exact inv_pos.mpr hp
  exact ⟨η, hη, g, hg_cdOn,
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hg_cdOn.continuousOn fun ϖ hϖ ↦
      hg_dpos ϖ (interior_Ioo.subset hϖ),
    hg1, fun ϖ hϖ ↦ ⟨(hprops ϖ hϖ).1, (hprops ϖ hϖ).2.1, (hprops ϖ hϖ).2.2.1, hg_dpos ϖ hϖ⟩⟩

/-- Local even `C²` sonic-branch parameterization in `t = cos ω`: for any sonic density
`ρ_s ∈ (0, ρMax)` and `C_s = sonicConst eos ρ_s`, there exist `δ₀ ∈ (0, 1)` and an even `C²`
function `ρOfT` on `(-δ₀, δ₀)` with `ρOfT 0 = ρ_s`, `ρOfT' 0 = 0`, `ϖ(ρOfT t) = √(1 - t^2)`,
and vanishing derivatives at `t = 0` for `B(ρOfT t)` and `F(ρOfT t, t)`. -/
theorem exists_sonic_rho_of_t (eos : EquationOfState) {ρs : ℝ}
    (hρs : ρs ∈ Set.Ioo 0 eos.ρMax) :
    let Cs := sonicConst eos ρs
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ ρOfT : ℝ → ℝ,
      ContDiffOn ℝ 2 ρOfT (Set.Ioo (-δ₀) δ₀) ∧ ρOfT 0 = ρs ∧ deriv ρOfT 0 = 0 ∧
      (∀ t, ρOfT (-t) = ρOfT t) ∧
      (∀ t ∈ Set.Ioo (-δ₀) δ₀, ρOfT t ∈ Set.Ioo 0 eos.ρMax ∧
        totalEnthalpy eos (ρOfT t) < Cs * baryonDensity eos (ρOfT t) ∧
        bernoulliVarpi eos Cs (ρOfT t) = Real.sqrt (1 - t ^ 2)) ∧
      ContDiffOn ℝ 2 (fun t ↦ eosCoeffB eos (ρOfT t)) (Set.Ioo (-δ₀) δ₀) ∧
      deriv (fun t ↦ eosCoeffB eos (ρOfT t)) 0 = 0 ∧
      ContDiffOn ℝ 2 (fun t ↦ eosHodographF eos (ρOfT t) t) (Set.Ioo (-δ₀) δ₀) ∧
      deriv (fun t ↦ eosHodographF eos (ρOfT t) t) 0 = 0 ∧
      1 < eosHodographF eos (ρOfT 0) 0 := by
  intro Cs; obtain ⟨η, hη, ρOfVarpi, hcd, -, h1, hprop⟩ := exists_sonic_rho_of_varpi eos hρs
  set δ₀ := min (1 / 2 : ℝ) (Real.sqrt η)
  have hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (Real.sqrt_pos.mpr hη.1),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  set ρOfT : ℝ → ℝ := fun t ↦ ρOfVarpi (Real.sqrt (1 - t ^ 2))
  have hsqrt_mem : ∀ t ∈ Set.Ioo (-δ₀) δ₀, Real.sqrt (1 - t ^ 2) ∈ Set.Ioo (1 - η) (1 + η) := by
    intro t ht
    have hδ2 : δ₀ ^ 2 ≤ η :=
      (sq_le_sq' (by linarith [hδ₀.1, Real.sqrt_nonneg η]) (min_le_right _ _)).trans_eq
        (Real.sq_sqrt hη.1.le)
    have h1mt : 1 - η < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hδ2]
    have hle : Real.sqrt (1 - t ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith : 1 - t ^ 2 ≤ 1)).trans_eq Real.sqrt_one
    refine ⟨?_, by linarith [hη.1]⟩
    rw [← Real.sqrt_sq (by linarith [hη.2] : 0 ≤ 1 - η)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [hη.1, hη.2, h1mt])
  have hsqrt_cd : ContDiffOn ℝ 2 (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) (Set.Ioo (-δ₀) δ₀) :=
    (contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt fun t ht ↦ ne_of_gt (by
      dsimp; nlinarith [ht.1, ht.2, hδ₀.2])
  have hρOfT_cd : ContDiffOn ℝ 2 ρOfT (Set.Ioo (-δ₀) δ₀) := hcd.comp hsqrt_cd hsqrt_mem
  have hρ0 : ρOfT 0 = ρs := by simp [ρOfT, h1]
  have h1mt_d0 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) 0 0 :=
    ((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_pow 2 0)).congr_deriv (by norm_num)
  have hsqrt_d0 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) 0 0 :=
    (h1mt_d0.sqrt (by norm_num)).congr_deriv (by norm_num)
  have hρ_d0 : HasDerivAt ρOfT 0 0 := by
    have h1mem : Real.sqrt (1 - (0 : ℝ) ^ 2) ∈ Set.Ioo (1 - η) (1 + η) := by simp [hη.1]
    simpa [ρOfT, Function.comp_def] using ((hcd.contDiffAt (isOpen_Ioo.mem_nhds
      h1mem)).differentiableAt (by norm_num)).hasDerivAt.comp 0 hsqrt_d0
  have hB_cd : ContDiffOn ℝ 2 (fun t ↦ eosCoeffB eos (ρOfT t)) (Set.Ioo (-δ₀) δ₀) :=
    (contDiffOn_eosCoeffB eos).comp hρOfT_cd fun t ht ↦ (hprop _ (hsqrt_mem t ht)).1
  have hB_d0 : HasDerivAt (fun t ↦ eosCoeffB eos (ρOfT t)) 0 0 := by
    simpa [Function.comp_def] using (((contDiffOn_eosCoeffB eos).contDiffAt (isOpen_Ioo.mem_nhds
      (hρ0.symm ▸ hρs))).differentiableAt (by norm_num)).hasDerivAt.comp 0 hρ_d0
  have hF_cd : ContDiffOn ℝ 2 (fun t ↦ eosHodographF eos (ρOfT t) t) (Set.Ioo (-δ₀) δ₀) :=
    (contDiffOn_const.sub (contDiffOn_id.pow 2)).mul
      (hB_cd.add (contDiffOn_const.sub (contDiffOn_id.pow 2)))
  have hF_d0 : HasDerivAt (fun t ↦ eosHodographF eos (ρOfT t) t) 0 0 := by
    simpa [eosHodographF_def] using h1mt_d0.fun_mul (hB_d0.fun_add h1mt_d0)
  exact ⟨δ₀, hδ₀, ρOfT, hρOfT_cd, hρ0, hρ_d0.deriv, fun t ↦ by simp [ρOfT],
    fun t ht ↦ let hp := hprop _ (hsqrt_mem t ht); ⟨hp.1, hp.2.1, hp.2.2.1⟩,
    hB_cd, hB_d0.deriv, hF_cd, hF_d0.deriv, hρ0.symm ▸ one_lt_eosHodographF_at_zero eos hρs⟩

/-- Concrete sonic state at `ρ_s = 1/2 ∈ (0, 1)` for `quadraticEOS κ₀ hκ`. -/
theorem sonicConst_quadraticEOS (κ₀ : ℝ) (hκ : κ₀ ^ 2 ≤ 1 / 10) :
    (1 / 2 : ℝ) ∈ Set.Ioo 0 (quadraticEOS κ₀ hκ).ρMax ∧
      bernoulliVarpi (quadraticEOS κ₀ hκ) (sonicConst (quadraticEOS κ₀ hκ) (1 / 2)) (1 / 2) = 1 ∧
      1 < eosHodographF (quadraticEOS κ₀ hκ) (1 / 2) 0 := by
  have hρ : (1 / 2 : ℝ) ∈ Set.Ioo 0 (quadraticEOS κ₀ hκ).ρMax := by simp; norm_num
  exact ⟨hρ, (sonicConst_spec (quadraticEOS κ₀ hκ) hρ).2.2.2,
    one_lt_eosHodographF_at_zero (quadraticEOS κ₀ hκ) hρ⟩

end Papers.arxiv_2306_13974
