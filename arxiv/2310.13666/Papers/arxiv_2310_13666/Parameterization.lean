module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna C Nelson, Melissa M Rolls,
Maria-Veronica Ciocanel, and Scott A McKinley, "Minimal Mechanisms of Microtubule Length
Regulation in Living Cells", arXiv:2310.13666 (v3), https://arxiv.org/abs/2310.13666v3.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2310_13666.SteadyState
public import Papers.arxiv_2310_13666.GlobalFlow
public import PaperLib.Analysis.SpecialFunctions.PowerLambertW

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Steady-State Parameterization Protocol and Well-Posedness Synthesis

Formalizes Proposition `prop:ode-well-posed` and the steady-state parameterization protocol
(`sec:parameterization`, Table `tab:ode_params`, Constraints `(C1)`–`(C3)`, Eqs. `(17)`–`(23)`
`\label{eq:tubulin-flux-ss}`–`\label{eq:defn-lambda-sg}`, and Figure 5 `\label{fig:H-L-star}`)
from `arXiv:2310.13666v3`, verified under standard Lean axioms.

## Main declarations

- Well-posedness: `Papers.arxiv_2310_13666.prop_ode_well_posed_peano`,
  `Papers.arxiv_2310_13666.prop_ode_well_posed`,
  `Papers.arxiv_2310_13666.prop_ode_well_posed_linear`.
- Inputs and implied parameters: `Papers.arxiv_2310_13666.ObservableInputs`,
  `Papers.arxiv_2310_13666.ObservableInputs.IsValid`, `Papers.arxiv_2310_13666.impliedFHalf`,
  `Papers.arxiv_2310_13666.impliedAlpha`, `Papers.arxiv_2310_13666.plusBranchArg`,
  `Papers.arxiv_2310_13666.impliedLamSgPlus`,
  `Papers.arxiv_2310_13666.impliedLamSgPlusUpper`,
  `Papers.arxiv_2310_13666.impliedLamSgMinus`,
  `Papers.arxiv_2310_13666.ObservableInputs.toDimParams`.
- Root classification and `(C1)`–`(C3)`:
  `Papers.arxiv_2310_13666.plusSeparatedFlux_iff_eq_impliedLamSgPlus`,
  `Papers.arxiv_2310_13666.separatedFlux_iff_eq_impliedLamSg`,
  `Papers.arxiv_2310_13666.exists_pos_separatedFlux_iff`,
  `Papers.arxiv_2310_13666.impliedLamSgPlusUpper_lt_impliedLamSgPlus`,
  `Papers.arxiv_2310_13666.plusBranchArg_le_powerLambertWMax_of_le_exp_neg_one`,
  `Papers.arxiv_2310_13666.satisfies_C2`, `Papers.arxiv_2310_13666.satisfies_C3`,
  `Papers.arxiv_2310_13666.satisfies_C1_unique_dimSteadyState`,
  `Papers.arxiv_2310_13666.satisfies_C1_steadyState`,
  `Papers.arxiv_2310_13666.table1Inputs_calibration`,
  `Papers.arxiv_2310_13666.table1Inputs_baseline_gammas`.

## Source correspondence

- Proposition 3.3 (`\label{prop:ode-well-posed}`, `arXiv:2310.13666v3`, Section 3.2):
  `prop_ode_well_posed_peano`, `prop_ode_well_posed`, `prop_ode_well_posed_linear`.
- Section 3.1 Table 1 and Section 3.3 (`\label{sec:parameterization}`,
  Eqs. `(17)`–`(23)` `\label{eq:tubulin-flux-ss}`–`\label{eq:defn-lambda-sg}`):
  `ObservableInputs`, `impliedFHalf`, `impliedAlpha`, `impliedLamSgPlus`, `impliedLamSgPlusUpper`,
  `impliedLamSgMinus`, `exists_pos_separatedFlux_iff`, `satisfies_C1_unique_dimSteadyState`,
  `satisfies_C1_steadyState`, `satisfies_C2`, `satisfies_C3`, `table1Inputs_calibration`.

## Formalization Notes

Documents and witnesses four statement/normalization discrepancies in Section 3.3 and Table 1
(see `README.md#formalization-notes` Items 2 and 4): `table1_low_Ttot_negative_Fhalf`,
`table1_plus_minus_arg_mismatch`, `unscaled_deltaS_ne_nondim_deltaS`,
`table1_unscaled_deltaS_discrepancy`, `exists_observableInputs_no_parameterization`, and
`table1_nondim_steadyState_lt_one_of_unscaled_floor`.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_13666
open Filter Set
open scoped NNReal Topology

/-! ### Packaged ODE well-posedness synthesis -/

/-- Cauchy--Peano global forward existence and unique equilibrium in `odeDomain p`. -/
theorem prop_ode_well_posed_peano {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ) :
    (∀ x₀ ∈ odeDomain p, ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (nondimVectorField p φ ψ) (odeDomain p) x₀ x) ∧
    (∃! xStar, xStar ∈ odeDomain p ∧ nondimVectorField p φ ψ xStar = 0) :=
  ⟨fun _ hx₀ ↦ exists_globalForwardODESol_peano hp hφ hψ hx₀,
    existsUnique_steadyState_odeDomain hp hφ hψ⟩

/-- Global forward ODE existence, uniqueness, and unique equilibrium for locally Lipschitz `φ`. -/
theorem prop_ode_well_posed {p : NondimParams} {φ ψ : ℝ → ℝ}
    (hp : p.IsValid) (hφ : IsCatastropheShape φ) (hφ_lip : LocallyLipschitzOn (Ioi 0) φ)
    (hψ : IsActiveMTProp ψ) :
    (∀ x₀ ∈ odeDomain p, ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (nondimVectorField p φ ψ) (odeDomain p) x₀ x ∧
      ∀ y, ODE.IsGlobalForwardODESol (nondimVectorField p φ ψ) (odeDomain p) x₀ y →
        EqOn y x (Ici 0)) ∧
    (∃! xStar, xStar ∈ odeDomain p ∧ nondimVectorField p φ ψ xStar = 0) :=
  ⟨fun _ hx₀ ↦ existsUnique_globalForwardODESol_nondim hp hφ hφ_lip hψ hx₀,
    existsUnique_steadyState_odeDomain hp hφ hψ⟩

/-- Specialization of `prop_ode_well_posed` to `linearCatastropheShape` and `weibullActiveMT`. -/
theorem prop_ode_well_posed_linear {p : NondimParams} (hp : p.IsValid) :
    (∀ x₀ ∈ odeDomain p, ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol
        (nondimVectorField p linearCatastropheShape (weibullActiveMT p.alpha)) (odeDomain p) x₀ x ∧
      ∀ y, ODE.IsGlobalForwardODESol
          (nondimVectorField p linearCatastropheShape (weibullActiveMT p.alpha))
          (odeDomain p) x₀ y → EqOn y x (Ici 0)) ∧
    (∃! xStar, xStar ∈ odeDomain p ∧
      nondimVectorField p linearCatastropheShape (weibullActiveMT p.alpha) xStar = 0) :=
  prop_ode_well_posed hp isCatastropheShape_linearCatastropheShape
    lipschitzWith_one_linearCatastropheShape.locallyLipschitz.locallyLipschitzOn
    (isActiveMTProp_weibullActiveMT hp.alpha_pos)

/-! ### Observable input bundle and admissibility -/

/-- Experimentally informed observables and prescribed model inputs for steady-state calibration. -/
@[ext] structure ObservableInputs where
  /-- Maximum plus-end growth-phase polymerization speed. -/ vgPlusMax : ℝ
  /-- Maximum minus-end growth-phase polymerization speed. -/ vgMinusMax : ℝ
  /-- Observed average plus-end growth-phase speed. -/ vgPlusAvg : ℝ
  /-- Observed average minus-end growth-phase speed. -/ vgMinusAvg : ℝ
  /-- Observed average plus-end growth-phase duration. -/ tauGPlusAvg : ℝ
  /-- Observed average minus-end growth-phase duration. -/ tauGMinusAvg : ℝ
  /-- Observed average plus-end shrinking-phase speed. -/ vsPlusAvg : ℝ
  /-- Observed average minus-end shrinking-phase speed. -/ vsMinusAvg : ℝ
  /-- Prescribed total available tubulin pool. -/ Ttot : ℝ
  /-- Target steady-state average microtubule length. -/ LBar : ℝ
  /-- Characteristic microtubule length scale for catastrophe normalization. -/ L0 : ℝ
  /-- Length-dependence slope parameter for the catastrophe rate. -/ γ : ℝ
  /-- Fixed number of microtubules sharing the tubulin pool. -/ N : ℕ

namespace ObservableInputs
/-- Physical admissibility conditions on `ObservableInputs`, including positive speeds/durations,
`N * LBar < Ttot`, `N * L0 < Ttot`, and equal plus/minus Michaelis--Menten saturation ratios. -/
def IsValid (o : ObservableInputs) : Prop :=
  0 < o.vgPlusMax ∧ 0 < o.vgMinusMax ∧ 0 < o.vgPlusAvg ∧ 0 < o.vgMinusAvg ∧
    0 < o.tauGPlusAvg ∧ 0 < o.tauGMinusAvg ∧ 0 < o.vsPlusAvg ∧ 0 < o.vsMinusAvg ∧
    0 < o.Ttot ∧ 0 < o.LBar ∧ 0 < o.L0 ∧ 0 ≤ o.γ ∧ 0 < o.N ∧
    (o.N : ℝ) * o.LBar < o.Ttot ∧ (o.N : ℝ) * o.L0 < o.Ttot ∧
    o.vgPlusAvg < o.vgPlusMax ∧ o.vgMinusAvg < o.vgMinusMax ∧
    o.vgPlusAvg / o.vgPlusMax = o.vgMinusAvg / o.vgMinusMax
theorem isValid_def (o : ObservableInputs) : o.IsValid =
    (0 < o.vgPlusMax ∧ 0 < o.vgMinusMax ∧ 0 < o.vgPlusAvg ∧ 0 < o.vgMinusAvg ∧
      0 < o.tauGPlusAvg ∧ 0 < o.tauGMinusAvg ∧ 0 < o.vsPlusAvg ∧ 0 < o.vsMinusAvg ∧
      0 < o.Ttot ∧ 0 < o.LBar ∧ 0 < o.L0 ∧ 0 ≤ o.γ ∧ 0 < o.N ∧
      (o.N : ℝ) * o.LBar < o.Ttot ∧ (o.N : ℝ) * o.L0 < o.Ttot ∧
      o.vgPlusAvg < o.vgPlusMax ∧ o.vgMinusAvg < o.vgMinusMax ∧
      o.vgPlusAvg / o.vgPlusMax = o.vgMinusAvg / o.vgMinusMax) := by rfl
@[simp, grind =] theorem isValid_iff {o : ObservableInputs} : o.IsValid ↔
    0 < o.vgPlusMax ∧ 0 < o.vgMinusMax ∧ 0 < o.vgPlusAvg ∧ 0 < o.vgMinusAvg ∧
      0 < o.tauGPlusAvg ∧ 0 < o.tauGMinusAvg ∧ 0 < o.vsPlusAvg ∧ 0 < o.vsMinusAvg ∧
      0 < o.Ttot ∧ 0 < o.LBar ∧ 0 < o.L0 ∧ 0 ≤ o.γ ∧ 0 < o.N ∧
      (o.N : ℝ) * o.LBar < o.Ttot ∧ (o.N : ℝ) * o.L0 < o.Ttot ∧
      o.vgPlusAvg < o.vgPlusMax ∧ o.vgMinusAvg < o.vgMinusMax ∧
      o.vgPlusAvg / o.vgPlusMax = o.vgMinusAvg / o.vgMinusMax := by rfl

namespace IsValid
variable {o : ObservableInputs}
theorem vgPlusMax_pos (h : o.IsValid) : 0 < o.vgPlusMax := h.1
theorem vgMinusMax_pos (h : o.IsValid) : 0 < o.vgMinusMax := h.2.1
theorem vgPlusAvg_pos (h : o.IsValid) : 0 < o.vgPlusAvg := h.2.2.1
theorem vgMinusAvg_pos (h : o.IsValid) : 0 < o.vgMinusAvg := h.2.2.2.1
theorem tauGPlusAvg_pos (h : o.IsValid) : 0 < o.tauGPlusAvg := h.2.2.2.2.1
theorem tauGMinusAvg_pos (h : o.IsValid) : 0 < o.tauGMinusAvg := h.2.2.2.2.2.1
theorem vsPlusAvg_pos (h : o.IsValid) : 0 < o.vsPlusAvg := h.2.2.2.2.2.2.1
theorem vsMinusAvg_pos (h : o.IsValid) : 0 < o.vsMinusAvg := h.2.2.2.2.2.2.2.1
theorem Ttot_pos (h : o.IsValid) : 0 < o.Ttot := h.2.2.2.2.2.2.2.2.1
theorem LBar_pos (h : o.IsValid) : 0 < o.LBar := h.2.2.2.2.2.2.2.2.2.1
theorem L0_pos (h : o.IsValid) : 0 < o.L0 := h.2.2.2.2.2.2.2.2.2.2.1
theorem gamma_nonneg (h : o.IsValid) : 0 ≤ o.γ := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem N_pos (h : o.IsValid) : 0 < o.N := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem N_mul_LBar_lt_Ttot (h : o.IsValid) : (o.N : ℝ) * o.LBar < o.Ttot :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem N_mul_L0_lt_Ttot (h : o.IsValid) : (o.N : ℝ) * o.L0 < o.Ttot :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vgPlusAvg_lt_vgPlusMax (h : o.IsValid) : o.vgPlusAvg < o.vgPlusMax :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem vgMinusAvg_lt_vgMinusMax (h : o.IsValid) : o.vgMinusAvg < o.vgMinusMax :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem saturation_ratio_eq (h : o.IsValid) :
    o.vgPlusAvg / o.vgPlusMax = o.vgMinusAvg / o.vgMinusMax :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem inv_saturation_ratio_eq (h : o.IsValid) :
    o.vgPlusMax / o.vgPlusAvg = o.vgMinusMax / o.vgMinusAvg := by
  simpa only [inv_div] using congrArg Inv.inv h.saturation_ratio_eq
theorem freeTubulin_pos (h : o.IsValid) : 0 < o.Ttot - (o.N : ℝ) * o.LBar :=
  sub_pos.mpr h.N_mul_LBar_lt_Ttot
end IsValid
end ObservableInputs

/-! ### Implied model parameters and conversion to `DimParams` -/

/-- Implied Michaelis--Menten half-saturation constant `(vgPlusMax / vgPlusAvg - 1) * F_*`. -/
def impliedFHalf (o : ObservableInputs) : ℝ :=
  (o.vgPlusMax / o.vgPlusAvg - 1) * (o.Ttot - (o.N : ℝ) * o.LBar)
theorem impliedFHalf_def (o : ObservableInputs) :
    impliedFHalf o = (o.vgPlusMax / o.vgPlusAvg - 1) * (o.Ttot - (o.N : ℝ) * o.LBar) := by rfl
/-- Under `o.IsValid`, `impliedFHalf o` coincides with the minus-end formula. -/
theorem impliedFHalf_eq_minus {o : ObservableInputs} (ho : o.IsValid) :
    impliedFHalf o = (o.vgMinusMax / o.vgMinusAvg - 1) * (o.Ttot - (o.N : ℝ) * o.LBar) := by
  rw [impliedFHalf_def, ho.inv_saturation_ratio_eq]
/-- Strict positivity of `impliedFHalf o` for valid observable inputs. -/
theorem impliedFHalf_pos {o : ObservableInputs} (ho : o.IsValid) : 0 < impliedFHalf o := by
  rw [impliedFHalf_def]
  exact mul_pos (sub_pos.mpr ((one_lt_div ho.vgPlusAvg_pos).mpr ho.vgPlusAvg_lt_vgPlusMax))
    ho.freeTubulin_pos

/-- Implied Weibull shape parameter `1 + γ * LBar * tauGPlusAvg`. -/
def impliedAlpha (o : ObservableInputs) : ℝ := 1 + o.γ * o.LBar * o.tauGPlusAvg
theorem impliedAlpha_def (o : ObservableInputs) :
    impliedAlpha o = 1 + o.γ * o.LBar * o.tauGPlusAvg := by rfl
@[simp, grind =] theorem impliedAlpha_of_gamma_zero {o : ObservableInputs} (hγ : o.γ = 0) :
    impliedAlpha o = 1 := by simp [impliedAlpha_def, hγ]
/-- For valid observable inputs, `1 ≤ impliedAlpha o`. -/
theorem one_le_impliedAlpha {o : ObservableInputs} (ho : o.IsValid) : 1 ≤ impliedAlpha o := by
  have := ho.gamma_nonneg; have := ho.LBar_pos; have := ho.tauGPlusAvg_pos
  rw [impliedAlpha_def]; linarith [show 0 ≤ o.γ * o.LBar * o.tauGPlusAvg by positivity]
/-- Strict positivity of `impliedAlpha o` for valid observable inputs. -/
theorem impliedAlpha_pos {o : ObservableInputs} (ho : o.IsValid) : 0 < impliedAlpha o :=
  zero_lt_one.trans_le (one_le_impliedAlpha ho)

/-- Dimensionless plus-end argument entering generalized Lambert-W inversion for rescue rates. -/
def plusBranchArg (o : ObservableInputs) : ℝ :=
  (o.vgPlusAvg * o.tauGPlusAvg / o.LBar) * Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2
theorem plusBranchArg_def (o : ObservableInputs) : plusBranchArg o =
    (o.vgPlusAvg * o.tauGPlusAvg / o.LBar) *
      Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2 := by rfl
/-- Strict positivity of `plusBranchArg o` for valid observable inputs. -/
theorem plusBranchArg_pos {o : ObservableInputs} (ho : o.IsValid) : 0 < plusBranchArg o := by
  rw [plusBranchArg_def]
  exact mul_pos (mul_pos (div_pos (mul_pos ho.vgPlusAvg_pos ho.tauGPlusAvg_pos) ho.LBar_pos)
    (Gamma_one_add_inv_pos (impliedAlpha_pos ho))) (Real.log_pos one_lt_two)

/-- Implied plus-end rescue switch rate on the principal `powerLambertW` branch. -/
def impliedLamSgPlus (o : ObservableInputs) : ℝ :=
  (o.vsPlusAvg / o.LBar) * (Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2) /
    Real.powerLambertW (impliedAlpha o) (plusBranchArg o)
theorem impliedLamSgPlus_def (o : ObservableInputs) : impliedLamSgPlus o =
    (o.vsPlusAvg / o.LBar) * (Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2) /
      Real.powerLambertW (impliedAlpha o) (plusBranchArg o) := by rfl
/-- Implied plus-end rescue switch rate on the upper `powerLambertWUpper` branch. -/
def impliedLamSgPlusUpper (o : ObservableInputs) : ℝ :=
  (o.vsPlusAvg / o.LBar) * (Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2) /
    Real.powerLambertWUpper (impliedAlpha o) (plusBranchArg o)
theorem impliedLamSgPlusUpper_def (o : ObservableInputs) : impliedLamSgPlusUpper o =
    (o.vsPlusAvg / o.LBar) * (Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2) /
      Real.powerLambertWUpper (impliedAlpha o) (plusBranchArg o) := by rfl
/-- Implied minus-end rescue switch rate determined from a plus-end rescue rate `lamSgPlus`. -/
def impliedLamSgMinus (o : ObservableInputs) (lamSgPlus : ℝ) : ℝ :=
  lamSgPlus * (o.vsMinusAvg / o.vsPlusAvg) *
    ((o.vgPlusAvg * o.tauGPlusAvg) / (o.vgMinusAvg * o.tauGMinusAvg))
theorem impliedLamSgMinus_def (o : ObservableInputs) (lamSgPlus : ℝ) :
    impliedLamSgMinus o lamSgPlus = lamSgPlus * (o.vsMinusAvg / o.vsPlusAvg) *
      ((o.vgPlusAvg * o.tauGPlusAvg) / (o.vgMinusAvg * o.tauGMinusAvg)) := by rfl

private lemma lamSgNum_pos {o : ObservableInputs} (ho : o.IsValid) :
    0 < (o.vsPlusAvg / o.LBar) * (Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2) :=
  mul_pos (div_pos ho.vsPlusAvg_pos ho.LBar_pos)
    (mul_pos (Gamma_one_add_inv_pos (impliedAlpha_pos ho)) (Real.log_pos one_lt_two))
/-- Positivity of `impliedLamSgPlus o` up to the power-Lambert envelope maximum. -/
theorem impliedLamSgPlus_pos {o : ObservableInputs} (ho : o.IsValid)
    (hz : plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o)) : 0 < impliedLamSgPlus o := by
  rw [impliedLamSgPlus_def]
  exact div_pos (lamSgNum_pos ho)
    (Real.powerLambertW_pos (impliedAlpha_pos ho) ⟨plusBranchArg_pos ho, hz⟩)
/-- Positivity of `impliedLamSgPlusUpper o` up to the power-Lambert envelope maximum. -/
theorem impliedLamSgPlusUpper_pos {o : ObservableInputs} (ho : o.IsValid)
    (hz : plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o)) :
    0 < impliedLamSgPlusUpper o := by
  rw [impliedLamSgPlusUpper_def]
  exact div_pos (lamSgNum_pos ho)
    (Real.powerLambertWUpper_pos (impliedAlpha_pos ho) ⟨plusBranchArg_pos ho, hz⟩)
/-- Positivity of `impliedLamSgMinus o lamSgPlus` for valid observables and `0 < lamSgPlus`. -/
theorem impliedLamSgMinus_pos {o : ObservableInputs} (ho : o.IsValid) {lamSgPlus : ℝ}
    (hlam : 0 < lamSgPlus) : 0 < impliedLamSgMinus o lamSgPlus := by
  have := ho.vsMinusAvg_pos; have := ho.vsPlusAvg_pos; have := ho.vgPlusAvg_pos
  have := ho.tauGPlusAvg_pos; have := ho.vgMinusAvg_pos; have := ho.tauGMinusAvg_pos
  rw [impliedLamSgMinus_def]; positivity

namespace ObservableInputs
/-- Assembles `DimParams` from observable inputs `o`, rescue rates, and catastrophe floor. -/
def toDimParams (o : ObservableInputs) (lamSgPlus lamSgMinus lamMin : ℝ) : DimParams :=
  { vgPlus := o.vgPlusMax, vgMinus := o.vgMinusMax, vsPlus := o.vsPlusAvg, vsMinus := o.vsMinusAvg,
    lamGsPlus := 1 / o.tauGPlusAvg, lamGsMinus := 1 / o.tauGMinusAvg, lamSgPlus := lamSgPlus,
    lamSgMinus := lamSgMinus, lamMin := lamMin, L0 := o.L0,
    Lcrit := criticalLength o.vsPlusAvg lamSgPlus, Ttot := o.Ttot, Fhalf := impliedFHalf o,
    γ := o.γ, α := impliedAlpha o, N := o.N }
theorem toDimParams_def (o : ObservableInputs) (lamSgPlus lamSgMinus lamMin : ℝ) :
    o.toDimParams lamSgPlus lamSgMinus lamMin =
      { vgPlus := o.vgPlusMax, vgMinus := o.vgMinusMax, vsPlus := o.vsPlusAvg,
        vsMinus := o.vsMinusAvg, lamGsPlus := 1 / o.tauGPlusAvg, lamGsMinus := 1 / o.tauGMinusAvg,
        lamSgPlus := lamSgPlus, lamSgMinus := lamSgMinus, lamMin := lamMin, L0 := o.L0,
        Lcrit := criticalLength o.vsPlusAvg lamSgPlus, Ttot := o.Ttot, Fhalf := impliedFHalf o,
        γ := o.γ, α := impliedAlpha o, N := o.N } := by rfl

section ToDimParamsSimp
variable (o : ObservableInputs) (sP sM m : ℝ)
@[simp] theorem toDimParams_vgPlus : (o.toDimParams sP sM m).vgPlus = o.vgPlusMax := by rfl
@[simp] theorem toDimParams_vgMinus : (o.toDimParams sP sM m).vgMinus = o.vgMinusMax := by rfl
@[simp] theorem toDimParams_vsPlus : (o.toDimParams sP sM m).vsPlus = o.vsPlusAvg := by rfl
@[simp] theorem toDimParams_vsMinus : (o.toDimParams sP sM m).vsMinus = o.vsMinusAvg := by rfl
@[simp] theorem toDimParams_lamGsPlus :
    (o.toDimParams sP sM m).lamGsPlus = 1 / o.tauGPlusAvg := by rfl
@[simp] theorem toDimParams_lamGsMinus :
    (o.toDimParams sP sM m).lamGsMinus = 1 / o.tauGMinusAvg := by rfl
@[simp] theorem toDimParams_lamSgPlus : (o.toDimParams sP sM m).lamSgPlus = sP := by rfl
@[simp] theorem toDimParams_lamSgMinus : (o.toDimParams sP sM m).lamSgMinus = sM := by rfl
@[simp] theorem toDimParams_lamMin : (o.toDimParams sP sM m).lamMin = m := by rfl
@[simp] theorem toDimParams_L0 : (o.toDimParams sP sM m).L0 = o.L0 := by rfl
@[simp] theorem toDimParams_Lcrit :
    (o.toDimParams sP sM m).Lcrit = criticalLength o.vsPlusAvg sP := by rfl
@[simp] theorem toDimParams_Ttot : (o.toDimParams sP sM m).Ttot = o.Ttot := by rfl
@[simp] theorem toDimParams_Fhalf : (o.toDimParams sP sM m).Fhalf = impliedFHalf o := by rfl
@[simp] theorem toDimParams_gamma : (o.toDimParams sP sM m).γ = o.γ := by rfl
@[simp] theorem toDimParams_alpha : (o.toDimParams sP sM m).α = impliedAlpha o := by rfl
@[simp] theorem toDimParams_N : (o.toDimParams sP sM m).N = o.N := by rfl
end ToDimParamsSimp

/-- When `o.L0 = o.LBar`, nondimensional `alpha` of `o.toDimParams` equals `impliedAlpha o`. -/
theorem toDimParams_nondim_alpha {o : ObservableInputs} (hL0 : o.L0 = o.LBar)
    (lamSgPlus lamSgMinus lamMin : ℝ) :
    (o.toDimParams lamSgPlus lamSgMinus lamMin).nondim.alpha = impliedAlpha o := by
  rw [DimParams.nondim_alpha, toDimParams_gamma, toDimParams_L0, toDimParams_lamGsPlus,
    hL0, one_div, div_inv_eq_mul, impliedAlpha_def]
/-- Admissibility of `o.toDimParams` for valid observables and admissible rescue/floor rates. -/
theorem toDimParams_isValid {o : ObservableInputs} {lamSgPlus lamSgMinus lamMin : ℝ}
    (ho : o.IsValid) (hsgP : 0 < lamSgPlus) (hsgM : 0 < lamSgMinus) (hmin : 0 < lamMin)
    (hminP : lamMin < 1 / o.tauGPlusAvg) (hminM : lamMin < 1 / o.tauGMinusAvg) :
    (o.toDimParams lamSgPlus lamSgMinus lamMin).IsValid := by
  rw [DimParams.isValid_iff]
  simp only [toDimParams_vgPlus, toDimParams_vgMinus, toDimParams_vsPlus, toDimParams_vsMinus,
    toDimParams_lamGsPlus, toDimParams_lamGsMinus, toDimParams_lamSgPlus, toDimParams_lamSgMinus,
    toDimParams_lamMin, toDimParams_L0, toDimParams_Lcrit, toDimParams_Ttot, toDimParams_Fhalf,
    toDimParams_gamma, toDimParams_alpha, toDimParams_N]
  exact ⟨ho.vgPlusMax_pos, ho.vgMinusMax_pos, ho.vsPlusAvg_pos, ho.vsMinusAvg_pos,
    one_div_pos.mpr ho.tauGPlusAvg_pos, one_div_pos.mpr ho.tauGMinusAvg_pos,
    hsgP, hsgM, hmin, ho.L0_pos, criticalLength_pos ho.vsPlusAvg_pos hsgP,
    ho.Ttot_pos, impliedFHalf_pos ho, hminP, hminM, ho.gamma_nonneg,
    one_le_impliedAlpha ho, ho.N_pos, ho.N_mul_L0_lt_Ttot⟩
end ObservableInputs

open ObservableInputs

/-! ### Generalized Lambert-W solvability and two-branch root classification -/

private lemma plusFlux_iff_mul_exp_neg_rpow {o : ObservableInputs} (ho : o.IsValid)
    {lamSgPlus : ℝ} (hlamP : 0 < lamSgPlus) :
    (o.vgPlusAvg * lamSgPlus) / (o.vsPlusAvg * (1 / o.tauGPlusAvg)) =
      Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
        (o.LBar * lamSgPlus)) ^ impliedAlpha o)) ↔
    (Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 / (o.LBar * lamSgPlus)) *
      Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
        (o.LBar * lamSgPlus)) ^ impliedAlpha o)) = plusBranchArg o := by
  let w := Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 / (o.LBar * lamSgPlus)
  have hΓ := Gamma_one_add_inv_pos (impliedAlpha_pos ho); have hlog := Real.log_pos one_lt_two
  have hvs := ho.vsPlusAvg_pos; have hL := ho.LBar_pos; have hτ := ho.tauGPlusAvg_pos
  have hw_pos : 0 < w := div_pos (mul_pos (mul_pos hΓ hvs) hlog) (mul_pos hL hlamP)
  rw [show (o.vgPlusAvg * lamSgPlus) / (o.vsPlusAvg * (1 / o.tauGPlusAvg)) = plusBranchArg o / w by
    rw [plusBranchArg_def]; dsimp [w]; field_simp [hvs.ne', hτ.ne', hL.ne', hΓ.ne', hlog.ne'],
    div_eq_iff hw_pos.ne', eq_comm, mul_comm (Real.exp _) w]

private lemma arg_div_eq_iff_lamSgPlus_eq {o : ObservableInputs} (ho : o.IsValid)
    {lamSgPlus u : ℝ} (hlamP : 0 < lamSgPlus) (hu : 0 < u) :
    Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 / (o.LBar * lamSgPlus) = u ↔
      lamSgPlus = (o.vsPlusAvg / o.LBar) *
        (Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2) / u := by
  have hL := ho.LBar_pos.ne'; rw [div_eq_iff (mul_ne_zero hL hlamP.ne'), eq_div_iff hu.ne']
  refine ⟨fun h ↦ by field_simp [hL]; linarith, fun h ↦ ?_⟩
  have h1 := congrArg (· * o.LBar) h; field_simp [hL] at h1; linarith
/-- Characterization of positive plus-end rescue rates solving the separated plus-end balance. -/
theorem plusSeparatedFlux_iff_eq_impliedLamSgPlus {o : ObservableInputs} (ho : o.IsValid)
    (hz : plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o)) {lamSgPlus : ℝ}
    (hlamP : 0 < lamSgPlus) :
    (o.vgPlusAvg * lamSgPlus) / (o.vsPlusAvg * (1 / o.tauGPlusAvg)) =
      Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
        (o.LBar * lamSgPlus)) ^ impliedAlpha o)) ↔
    lamSgPlus = impliedLamSgPlus o ∨ lamSgPlus = impliedLamSgPlusUpper o := by
  have hα := impliedAlpha_pos ho
  have hz_mem : plusBranchArg o ∈ Ioc 0 (Real.powerLambertWMax (impliedAlpha o)) :=
    ⟨plusBranchArg_pos ho, hz⟩
  have hw_nn := div_nonneg
    (mul_nonneg (mul_nonneg (Gamma_one_add_inv_pos hα).le ho.vsPlusAvg_pos.le)
      (Real.log_pos one_lt_two).le) (mul_pos ho.LBar_pos hlamP).le
  rw [plusFlux_iff_mul_exp_neg_rpow ho hlamP, Real.mul_exp_neg_rpow_eq_iff hα hw_nn hz_mem,
    arg_div_eq_iff_lamSgPlus_eq ho hlamP (Real.powerLambertW_pos hα hz_mem),
    arg_div_eq_iff_lamSgPlus_eq ho hlamP (Real.powerLambertWUpper_pos hα hz_mem),
    ← impliedLamSgPlus_def, ← impliedLamSgPlusUpper_def]
/-- Characterization of all positive rescue-rate pairs solving the separated flux equations. -/
theorem separatedFlux_iff_eq_impliedLamSg {o : ObservableInputs} (ho : o.IsValid)
    (hz : plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o)) {lamSgPlus lamSgMinus : ℝ}
    (hlamP : 0 < lamSgPlus) :
    ((o.vgPlusAvg * lamSgPlus) / (o.vsPlusAvg * (1 / o.tauGPlusAvg)) =
        Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
          (o.LBar * lamSgPlus)) ^ impliedAlpha o)) ∧
      (o.vgMinusAvg * lamSgMinus) / (o.vsMinusAvg * (1 / o.tauGMinusAvg)) =
        Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
          (o.LBar * lamSgPlus)) ^ impliedAlpha o))) ↔
    (lamSgPlus = impliedLamSgPlus o ∨ lamSgPlus = impliedLamSgPlusUpper o) ∧
      lamSgMinus = impliedLamSgMinus o lamSgPlus := by
  have hvgM := ho.vgMinusAvg_pos.ne'; have hvsP := ho.vsPlusAvg_pos.ne'
  have hvsM := ho.vsMinusAvg_pos.ne'; have hτP := ho.tauGPlusAvg_pos.ne'
  have hτM := ho.tauGMinusAvg_pos.ne'
  have hm_iff : (o.vgMinusAvg * lamSgMinus) / (o.vsMinusAvg * (1 / o.tauGMinusAvg)) =
      (o.vgPlusAvg * lamSgPlus) / (o.vsPlusAvg * (1 / o.tauGPlusAvg)) ↔
      lamSgMinus = impliedLamSgMinus o lamSgPlus := by
    rw [impliedLamSgMinus_def]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hvsM, hτM, hvsP, hτP, hvgM]⟩
    field_simp [hvsM, hτM, hvsP, hτP] at h; field_simp [hvsP, hvgM, hτM]; linarith
  refine ⟨fun ⟨hp_eq, hm_eq⟩ ↦ ⟨(plusSeparatedFlux_iff_eq_impliedLamSgPlus ho hz hlamP).mp hp_eq,
    hm_iff.mp (hm_eq.trans hp_eq.symm)⟩, fun ⟨hbr, hm_eq⟩ ↦ ?_⟩
  have hp_eq := (plusSeparatedFlux_iff_eq_impliedLamSgPlus ho hz hlamP).mpr hbr
  exact ⟨hp_eq, (hm_iff.mpr hm_eq).trans hp_eq⟩
/-- Principal-branch rescue rates satisfy the separated plus- and minus-end flux equations. -/
theorem separatedFlux_impliedLamSgPlus {o : ObservableInputs} (ho : o.IsValid)
    (hz : plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o)) :
    (o.vgPlusAvg * impliedLamSgPlus o) / (o.vsPlusAvg * (1 / o.tauGPlusAvg)) =
      Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
        (o.LBar * impliedLamSgPlus o)) ^ impliedAlpha o)) ∧
    (o.vgMinusAvg * impliedLamSgMinus o (impliedLamSgPlus o)) /
        (o.vsMinusAvg * (1 / o.tauGMinusAvg)) =
      Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
        (o.LBar * impliedLamSgPlus o)) ^ impliedAlpha o)) :=
  (separatedFlux_iff_eq_impliedLamSg ho hz (impliedLamSgPlus_pos ho hz)).mpr ⟨Or.inl rfl, rfl⟩
/-- Upper-branch rescue rates satisfy the separated plus- and minus-end flux equations. -/
theorem separatedFlux_impliedLamSgPlusUpper {o : ObservableInputs} (ho : o.IsValid)
    (hz : plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o)) :
    (o.vgPlusAvg * impliedLamSgPlusUpper o) / (o.vsPlusAvg * (1 / o.tauGPlusAvg)) =
      Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
        (o.LBar * impliedLamSgPlusUpper o)) ^ impliedAlpha o)) ∧
    (o.vgMinusAvg * impliedLamSgMinus o (impliedLamSgPlusUpper o)) /
        (o.vsMinusAvg * (1 / o.tauGMinusAvg)) =
      Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
        (o.LBar * impliedLamSgPlusUpper o)) ^ impliedAlpha o)) :=
  (separatedFlux_iff_eq_impliedLamSg ho hz (impliedLamSgPlusUpper_pos ho hz)).mpr ⟨Or.inr rfl, rfl⟩
/-- Nonexistence of a positive rescue rate above the generalized Lambert-W envelope. -/
theorem not_exists_pos_separatedFlux_of_gt {o : ObservableInputs} (ho : o.IsValid)
    (hz : Real.powerLambertWMax (impliedAlpha o) < plusBranchArg o) :
    ¬ ∃ lamSgPlus > 0, (o.vgPlusAvg * lamSgPlus) / (o.vsPlusAvg * (1 / o.tauGPlusAvg)) =
        Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
          (o.LBar * lamSgPlus)) ^ impliedAlpha o)) := by
  rintro ⟨lamSgPlus, hlamP, heq⟩
  have hw_nn := div_nonneg (mul_nonneg (mul_nonneg (Gamma_one_add_inv_pos (impliedAlpha_pos ho)).le
    ho.vsPlusAvg_pos.le) (Real.log_pos one_lt_two).le) (mul_pos ho.LBar_pos hlamP).le
  exact Real.not_exists_nonneg_mul_exp_neg_rpow_eq_of_gt (impliedAlpha_pos ho) hz
    ⟨_, hw_nn, (plusFlux_iff_mul_exp_neg_rpow ho hlamP).mp heq⟩
/-- Positive rescue rates exist iff `plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o)`. -/
theorem exists_pos_separatedFlux_iff {o : ObservableInputs} (ho : o.IsValid) :
    (∃ lamSgPlus > 0, ∃ lamSgMinus > 0,
      (o.vgPlusAvg * lamSgPlus) / (o.vsPlusAvg * (1 / o.tauGPlusAvg)) =
        Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
          (o.LBar * lamSgPlus)) ^ impliedAlpha o)) ∧
      (o.vgMinusAvg * lamSgMinus) / (o.vsMinusAvg * (1 / o.tauGMinusAvg)) =
        Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
          (o.LBar * lamSgPlus)) ^ impliedAlpha o))) ↔
    plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o) :=
  ⟨fun ⟨lamP, hP, _, _, hp_eq, _⟩ ↦ le_of_not_gt fun hgt ↦
    not_exists_pos_separatedFlux_of_gt ho hgt ⟨lamP, hP, hp_eq⟩,
    fun hz ↦ ⟨impliedLamSgPlus o, impliedLamSgPlus_pos ho hz, _,
      impliedLamSgMinus_pos ho (impliedLamSgPlus_pos ho hz), separatedFlux_impliedLamSgPlus ho hz⟩⟩
/-- Weak ordering `impliedLamSgPlusUpper o ≤ impliedLamSgPlus o` up to the branch point. -/
theorem impliedLamSgPlusUpper_le_impliedLamSgPlus {o : ObservableInputs} (ho : o.IsValid)
    (hz : plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o)) :
    impliedLamSgPlusUpper o ≤ impliedLamSgPlus o := by
  have hα := impliedAlpha_pos ho
  have hz_mem : plusBranchArg o ∈ Ioc 0 (Real.powerLambertWMax (impliedAlpha o)) :=
    ⟨plusBranchArg_pos ho, hz⟩
  rw [impliedLamSgPlusUpper_def, impliedLamSgPlus_def]
  exact div_le_div_of_nonneg_left (lamSgNum_pos ho).le (Real.powerLambertW_pos hα hz_mem)
    (Real.powerLambertW_le_powerLambertWUpper hα hz_mem)
/-- Strict separation `impliedLamSgPlusUpper o < impliedLamSgPlus o` below the branch point. -/
theorem impliedLamSgPlusUpper_lt_impliedLamSgPlus {o : ObservableInputs} (ho : o.IsValid)
    (hz : plusBranchArg o < Real.powerLambertWMax (impliedAlpha o)) :
    impliedLamSgPlusUpper o < impliedLamSgPlus o := by
  have hα := impliedAlpha_pos ho
  have hz_mem : plusBranchArg o ∈ Ioo 0 (Real.powerLambertWMax (impliedAlpha o)) :=
    ⟨plusBranchArg_pos ho, hz⟩
  rw [impliedLamSgPlusUpper_def, impliedLamSgPlus_def]
  exact div_lt_div_of_pos_left (lamSgNum_pos ho) (Real.powerLambertW_pos hα ⟨hz_mem.1, hz.le⟩)
    (Real.powerLambertW_lt_powerLambertWUpper hα hz_mem)
private lemma plusBranchArg_le_baseArg {o : ObservableInputs} (ho : o.IsValid) :
    plusBranchArg o ≤ (o.vgPlusAvg * o.tauGPlusAvg / o.LBar) * Real.log 2 := by
  have hΓ := Gamma_one_add_inv_le_one (one_le_impliedAlpha ho)
  have hfac := (div_pos (mul_pos ho.vgPlusAvg_pos ho.tauGPlusAvg_pos) ho.LBar_pos).le
  rw [plusBranchArg_def]
  calc (o.vgPlusAvg * o.tauGPlusAvg / o.LBar) * Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2
      ≤ (o.vgPlusAvg * o.tauGPlusAvg / o.LBar) * 1 * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ hfac) (Real.log_pos one_lt_two).le
    _ = (o.vgPlusAvg * o.tauGPlusAvg / o.LBar) * Real.log 2 := by ring
/-- Universal slope-independent solvability criterion for all `o.γ ≥ 0`. -/
theorem plusBranchArg_le_powerLambertWMax_of_le_exp_neg_one {o : ObservableInputs} (ho : o.IsValid)
    (hbase : (o.vgPlusAvg * o.tauGPlusAvg / o.LBar) * Real.log 2 ≤ Real.exp (-1)) :
    plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o) :=
  (plusBranchArg_le_baseArg ho).trans
    (hbase.trans (Real.exp_neg_one_le_powerLambertWMax (impliedAlpha_pos ho)))
/-- Strict slope-independent two-branch solvability criterion for all `o.γ ≥ 0`. -/
theorem plusBranchArg_lt_powerLambertWMax_of_lt_exp_neg_one {o : ObservableInputs} (ho : o.IsValid)
    (hbase : (o.vgPlusAvg * o.tauGPlusAvg / o.LBar) * Real.log 2 < Real.exp (-1)) :
    plusBranchArg o < Real.powerLambertWMax (impliedAlpha o) :=
  (plusBranchArg_le_baseArg ho).trans_lt
    (hbase.trans_le (Real.exp_neg_one_le_powerLambertWMax (impliedAlpha_pos ho)))
private lemma dim_eq_deltaS_iff {vg τ L vs lam E : ℝ} (hL : L ≠ 0) (hvs : vs ≠ 0) (hlam : lam ≠ 0) :
    vg * τ / L = vs / lam / L * E ↔ (vg * lam) / (vs * (1 / τ)) = E :=
  ⟨fun h ↦ by field_simp [hvs]; field_simp [hL, hlam] at h; linarith,
    fun h ↦ by field_simp [hL, hlam]; field_simp [hvs] at h; linarith⟩
/-- Equivalence between the dimensionless `deltaS` Lambert-form equations and dimensional flux. -/
theorem deltaSPlus_lambertForm_iff {o : ObservableInputs} (ho : o.IsValid) (hL0 : o.L0 = o.LBar)
    {lamSgPlus lamSgMinus : ℝ} (hlamP : 0 < lamSgPlus) (hlamM : 0 < lamSgMinus) (lamMin : ℝ) :
    (let d := o.toDimParams lamSgPlus lamSgMinus lamMin;
      o.vgPlusAvg * o.tauGPlusAvg / d.L0 = d.nondim.deltaSPlus *
        Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2 / (o.LBar / d.L0) *
          d.nondim.deltaSPlus) ^ impliedAlpha o)) ∧
      o.vgMinusAvg * o.tauGMinusAvg / d.L0 = d.nondim.deltaSMinus *
        Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2 / (o.LBar / d.L0) *
          d.nondim.deltaSPlus) ^ impliedAlpha o))) ↔
    ((o.vgPlusAvg * lamSgPlus) / (o.vsPlusAvg * (1 / o.tauGPlusAvg)) =
        Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
          (o.LBar * lamSgPlus)) ^ impliedAlpha o)) ∧
      (o.vgMinusAvg * lamSgMinus) / (o.vsMinusAvg * (1 / o.tauGMinusAvg)) =
        Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
          (o.LBar * lamSgPlus)) ^ impliedAlpha o))) := by
  have hL := ho.LBar_pos.ne'
  simp only [DimParams.nondim_deltaSPlus, DimParams.nondim_deltaSMinus, toDimParams_vsPlus,
    toDimParams_vsMinus, toDimParams_lamSgPlus, toDimParams_lamSgMinus, toDimParams_L0, hL0,
    div_self hL, div_one]
  rw [show Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2 * (o.vsPlusAvg / lamSgPlus / o.LBar) =
    Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 / (o.LBar * lamSgPlus) by
      field_simp [hL, hlamP.ne']]
  exact and_congr (dim_eq_deltaS_iff hL ho.vsPlusAvg_pos.ne' hlamP.ne')
    (dim_eq_deltaS_iff hL ho.vsMinusAvg_pos.ne' hlamM.ne')

/-! ### Verification of growth-speed, catastrophe-rate, and steady-state length constraints -/

/-- Calibration of growth speeds and steady-state tubulin uptake flux at `o.LBar`. -/
theorem satisfies_C2 {o : ObservableInputs} (ho : o.IsValid) :
    (o.Ttot - (o.N : ℝ) * o.LBar) / (impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar) =
      o.vgPlusAvg / o.vgPlusMax ∧
    o.vgPlusMax * ((o.Ttot - (o.N : ℝ) * o.LBar) /
      (impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar)) = o.vgPlusAvg ∧
    o.vgMinusMax * ((o.Ttot - (o.N : ℝ) * o.LBar) /
      (impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar)) = o.vgMinusAvg ∧
    ∀ GPlus GMinus : ℝ, o.vgPlusAvg * GPlus + o.vgMinusAvg * GMinus =
      (o.vgPlusMax * GPlus + o.vgMinusMax * GMinus) *
        ((o.Ttot - (o.N : ℝ) * o.LBar) / (impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar)) := by
  have hF := ho.freeTubulin_pos.ne'; have hvgPA := ho.vgPlusAvg_pos.ne'
  have hvgPM := ho.vgPlusMax_pos.ne'; have hvgMM := ho.vgMinusMax_pos.ne'
  have hrat : (o.Ttot - (o.N : ℝ) * o.LBar) / (impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar) =
      o.vgPlusAvg / o.vgPlusMax := by
    rw [show impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar =
      (o.vgPlusMax / o.vgPlusAvg) * (o.Ttot - (o.N : ℝ) * o.LBar) by rw [impliedFHalf_def]; ring]
    field_simp [hF, hvgPA, hvgPM]
  have hp_mul : o.vgPlusMax * (o.vgPlusAvg / o.vgPlusMax) = o.vgPlusAvg := mul_div_cancel₀ _ hvgPM
  have hm_mul : o.vgMinusMax * (o.vgPlusAvg / o.vgPlusMax) = o.vgMinusAvg := by
    rw [ho.saturation_ratio_eq]; exact mul_div_cancel₀ _ hvgMM
  refine ⟨hrat, hrat ▸ hp_mul, hrat ▸ hm_mul, fun GPlus GMinus ↦ ?_⟩
  rw [hrat]; linear_combination GPlus * hp_mul.symm + GMinus * hm_mul.symm
/-- Calibration of steady-state catastrophe rates at `o.LBar = o.L0`. -/
theorem satisfies_C3 {o : ObservableInputs} (ho : o.IsValid) (hL0 : o.L0 = o.LBar)
    {φ : ℝ → ℝ} (hφ : IsCatastropheShape φ) {lamSgPlus lamSgMinus lamMin : ℝ}
    (hminP : lamMin ≤ 1 / o.tauGPlusAvg) (hminM : lamMin ≤ 1 / o.tauGMinusAvg) :
    let d := o.toDimParams lamSgPlus lamSgMinus lamMin
    catastropheRate d.lamMin d.lamGsPlus d.γ d.L0 φ o.LBar = 1 / o.tauGPlusAvg ∧
      catastropheRate d.lamMin d.lamGsMinus d.γ d.L0 φ o.LBar = 1 / o.tauGMinusAvg := by
  dsimp only
  simp only [toDimParams_lamMin, toDimParams_lamGsPlus, toDimParams_lamGsMinus, toDimParams_gamma,
    toDimParams_L0, hL0]
  exact ⟨catastropheRate_self ho.LBar_pos.ne' hminP hφ.eval_one,
    catastropheRate_self ho.LBar_pos.ne' hminM hφ.eval_one⟩
private lemma one_div_one_add_div {g s : ℝ} (hg : 0 < g) (hs : 0 < s) :
    1 / (1 + g / s) = s / (g + s) := by
  have hgs := (add_pos hg hs).ne'; have hs' := hs.ne'; field_simp; ring
private lemma flux_balance_at_LBar {o : ObservableInputs} (ho : o.IsValid)
    (hz : plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o)) {lamSgPlus : ℝ}
    (hbr : lamSgPlus = impliedLamSgPlus o ∨ lamSgPlus = impliedLamSgPlusUpper o) :
    let lamM := impliedLamSgMinus o lamSgPlus
    let gP := lamSgPlus / (1 / o.tauGPlusAvg + lamSgPlus)
    let gM := lamM / (1 / o.tauGMinusAvg + lamM)
    o.vgPlusAvg * gP + o.vgMinusAvg * gM = (o.vsPlusAvg * (1 - gP) + o.vsMinusAvg * (1 - gM)) *
      weibullActiveMT (impliedAlpha o) (o.LBar / criticalLength o.vsPlusAvg lamSgPlus) := by
  have hlamP := hbr.elim (· ▸ impliedLamSgPlus_pos ho hz) (· ▸ impliedLamSgPlusUpper_pos ho hz)
  have hlamM := impliedLamSgMinus_pos ho hlamP
  have hgsP := one_div_pos.mpr ho.tauGPlusAvg_pos; have hgsM := one_div_pos.mpr ho.tauGMinusAvg_pos
  rcases (separatedFlux_iff_eq_impliedLamSg ho hz hlamP).mpr ⟨hbr, rfl⟩ with ⟨hp_eq, hm_eq⟩
  rw [weibullActiveMT_of_pos (div_pos ho.LBar_pos (criticalLength_pos ho.vsPlusAvg_pos hlamP)),
    criticalLength_def, show Real.Gamma (1 + 1 / impliedAlpha o) /
      (o.LBar / (o.vsPlusAvg * Real.log 2 / lamSgPlus)) =
      Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 / (o.LBar * lamSgPlus) by
      have := ho.LBar_pos.ne'; have := ho.vsPlusAvg_pos.ne'
      have := (Real.log_pos one_lt_two).ne'; field_simp [hlamP.ne']]
  set E := Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
    (o.LBar * lamSgPlus)) ^ impliedAlpha o))
  have hp_mul := ((div_eq_iff (mul_pos ho.vsPlusAvg_pos hgsP).ne').mp hp_eq).trans (mul_comm E _)
  have hm_mul := ((div_eq_iff (mul_pos ho.vsMinusAvg_pos hgsM).ne').mp hm_eq).trans (mul_comm E _)
  have hdP := (add_pos hgsP hlamP).ne'; have hdM := (add_pos hgsM hlamM).ne'
  dsimp only; field_simp [hdP, hdM]
  linear_combination (1 / o.tauGMinusAvg + impliedLamSgMinus o lamSgPlus) * hp_mul +
    (1 / o.tauGPlusAvg + lamSgPlus) * hm_mul

/-- Exact equilibrium of `dimVectorField` at length `o.LBar` on both Lambert-W branches. -/
theorem satisfies_C1_dimVectorField {o : ObservableInputs} (ho : o.IsValid) (hL0 : o.L0 = o.LBar)
    {φ : ℝ → ℝ} (hφ : IsCatastropheShape φ)
    (hz : plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o)) {lamSgPlus lamMin : ℝ}
    (hbr : lamSgPlus = impliedLamSgPlus o ∨ lamSgPlus = impliedLamSgPlusUpper o)
    (hminP : lamMin ≤ 1 / o.tauGPlusAvg) (hminM : lamMin ≤ 1 / o.tauGMinusAvg) :
    let lamSgMinus := impliedLamSgMinus o lamSgPlus
    let d := o.toDimParams lamSgPlus lamSgMinus lamMin
    let gP := lamSgPlus / (1 / o.tauGPlusAvg + lamSgPlus)
    let gM := lamSgMinus / (1 / o.tauGMinusAvg + lamSgMinus)
    dimVectorField d φ (weibullActiveMT d.α) (stateVec o.LBar gP gM) = 0 := by
  have hlamP := hbr.elim (· ▸ impliedLamSgPlus_pos ho hz) (· ▸ impliedLamSgPlusUpper_pos ho hz)
  have hdP := (add_pos (one_div_pos.mpr ho.tauGPlusAvg_pos) hlamP).ne'
  have hdM := (add_pos (one_div_pos.mpr ho.tauGMinusAvg_pos) (impliedLamSgMinus_pos ho hlamP)).ne'
  rcases satisfies_C2 ho with ⟨_, _, _, hC2_flux⟩
  rcases satisfies_C3 ho hL0 hφ (lamSgPlus := lamSgPlus)
    (lamSgMinus := impliedLamSgMinus o lamSgPlus) hminP hminM with ⟨hcatP, hcatM⟩
  dsimp only
  rw [dimVectorField_def, show (0 : EuclideanSpace ℝ (Fin 3)) = stateVec 0 0 0 from
    (stateVec_eta 0).symm.trans (by simp), stateVec_inj]
  simp only [stateVec_apply_zero, stateVec_apply_one, stateVec_apply_two, hcatP, hcatM,
    toDimParams_vgPlus, toDimParams_vgMinus, toDimParams_Ttot, toDimParams_N, toDimParams_Fhalf,
    toDimParams_vsPlus, toDimParams_vsMinus, toDimParams_alpha, toDimParams_Lcrit,
    toDimParams_lamSgPlus, toDimParams_lamSgMinus]
  exact ⟨by rw [← hC2_flux, sub_eq_zero]; exact flux_balance_at_LBar ho hz hbr,
    by field_simp [hdP]; ring, by field_simp [hdM]; ring⟩

/-- Unique dimensional equilibrium of `dimVectorField` on `[0, Ttot / N]` at `o.LBar` on both
Lambert-W branches, requiring only `0 < lamMin` and `lamMin ≤ 1 / o.tauG^±`. -/
theorem satisfies_C1_unique_dimSteadyState {o : ObservableInputs} (ho : o.IsValid)
    (hL0 : o.L0 = o.LBar) {φ : ℝ → ℝ} (hφ : IsCatastropheShape φ)
    (hz : plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o)) {lamSgPlus lamMin : ℝ}
    (hbr : lamSgPlus = impliedLamSgPlus o ∨ lamSgPlus = impliedLamSgPlusUpper o)
    (hmin : 0 < lamMin) (hminP : lamMin ≤ 1 / o.tauGPlusAvg)
    (hminM : lamMin ≤ 1 / o.tauGMinusAvg) :
    let lamSgMinus := impliedLamSgMinus o lamSgPlus
    let d := o.toDimParams lamSgPlus lamSgMinus lamMin
    let gP := lamSgPlus / (1 / o.tauGPlusAvg + lamSgPlus)
    let gM := lamSgMinus / (1 / o.tauGMinusAvg + lamSgMinus)
    ∃! xStar : EuclideanSpace ℝ (Fin 3),
      xStar 0 ∈ Ioo 0 (d.Ttot / d.N) ∧ xStar 1 ∈ Ioo 0 1 ∧ xStar 2 ∈ Ioo 0 1 ∧
        dimVectorField d φ (weibullActiveMT d.α) xStar = 0 ∧
        xStar = stateVec o.LBar gP gM := by
  have hlamP := hbr.elim (· ▸ impliedLamSgPlus_pos ho hz) (· ▸ impliedLamSgPlusUpper_pos ho hz)
  let lamM := impliedLamSgMinus o lamSgPlus; have hlamM := impliedLamSgMinus_pos ho hlamP
  let d := o.toDimParams lamSgPlus lamM lamMin
  let gP := lamSgPlus / (1 / o.tauGPlusAvg + lamSgPlus)
  let gM := lamM / (1 / o.tauGMinusAvg + lamM)
  have hgsP := one_div_pos.mpr ho.tauGPlusAvg_pos; have hgsM := one_div_pos.mpr ho.tauGMinusAvg_pos
  have hx0_mem : o.LBar ∈ Ioo 0 (d.Ttot / d.N) :=
    ⟨ho.LBar_pos, (lt_div_iff₀ (Nat.cast_pos.mpr ho.N_pos)).mpr
      (by simpa [d, mul_comm] using ho.N_mul_LBar_lt_Ttot)⟩
  have hgP_mem : gP ∈ Ioo 0 1 := ⟨div_pos hlamP (add_pos hgsP hlamP),
    (div_lt_one (add_pos hgsP hlamP)).mpr (lt_add_of_pos_left _ hgsP)⟩
  have hgM_mem : gM ∈ Ioo 0 1 := ⟨div_pos hlamM (add_pos hgsM hlamM),
    (div_lt_one (add_pos hgsM hlamM)).mpr (lt_add_of_pos_left _ hgsM)⟩
  have hzero := satisfies_C1_dimVectorField ho hL0 hφ hz hbr hminP hminM
  refine ⟨stateVec o.LBar gP gM,
    ⟨by simpa [d] using hx0_mem, by simpa using hgP_mem, by simpa using hgM_mem, hzero, rfl⟩, ?_⟩
  rintro x ⟨hx0, _, _, hx_eq, -⟩
  have hv0 : dimVectorField d φ (weibullActiveMT d.α) x 0 = 0 := by rw [hx_eq]; simp
  have hv1 : dimVectorField d φ (weibullActiveMT d.α) x 1 = 0 := by rw [hx_eq]; simp
  have hv2 : dimVectorField d φ (weibullActiveMT d.α) x 2 = 0 := by rw [hx_eq]; simp
  rw [dimVectorField_apply_one, toDimParams_lamSgPlus, toDimParams_lamMin, toDimParams_lamGsPlus,
    toDimParams_gamma, toDimParams_L0] at hv1
  rw [dimVectorField_apply_two, toDimParams_lamSgMinus, toDimParams_lamMin, toDimParams_lamGsMinus,
    toDimParams_gamma, toDimParams_L0] at hv2
  let rP := fun L ↦ catastropheRate lamMin (1 / o.tauGPlusAvg) o.γ o.L0 φ L
  let rM := fun L ↦ catastropheRate lamMin (1 / o.tauGMinusAvg) o.γ o.L0 φ L
  have hrP_pos : ∀ L, 0 < rP L := catastropheRate_pos hmin _ _ _ _
  have hrM_pos : ∀ L, 0 < rM L := catastropheRate_pos hmin _ _ _ _
  have hx1_eq : x 1 = lamSgPlus / (lamSgPlus + rP (x 0)) := by
    have hd := (add_pos hlamP (hrP_pos (x 0))).ne'; rw [eq_div_iff hd]; linarith
  have hx2_eq : x 2 = lamM / (lamM + rM (x 0)) := by
    have hd := (add_pos hlamM (hrM_pos (x 0))).ne'; rw [eq_div_iff hd]; linarith
  have hrP_LBar : rP o.LBar = 1 / o.tauGPlusAvg :=
    hL0 ▸ catastropheRate_self ho.L0_pos.ne' hminP hφ.eval_one
  have hrM_LBar : rM o.LBar = 1 / o.tauGMinusAvg :=
    hL0 ▸ catastropheRate_self ho.L0_pos.ne' hminM hφ.eval_one
  have hmonoP := monotoneOn_catastropheRate (lamMin := lamMin) (lamGs := 1 / o.tauGPlusAvg)
    ho.L0_pos ho.gamma_nonneg hφ.monotoneOn
  have hmonoM := monotoneOn_catastropheRate (lamMin := lamMin) (lamGs := 1 / o.tauGMinusAvg)
    ho.L0_pos ho.gamma_nonneg hφ.monotoneOn
  have hψ := isActiveMTProp_weibullActiveMT (impliedAlpha_pos ho)
  have hLc := criticalLength_pos ho.vsPlusAvg_pos hlamP
  have hv0_LBar : dimVectorField d φ (weibullActiveMT d.α) (stateVec o.LBar gP gM) 0 = 0 := by
    rw [hzero]; simp
  have hx0_eq : x 0 = o.LBar := by
    rcases lt_trichotomy (x 0) o.LBar with hlt | heq | hgt
    · exfalso
      have hgP_le : gP ≤ x 1 := by
        rw [hx1_eq, show gP = lamSgPlus / (lamSgPlus + rP o.LBar) by rw [hrP_LBar, add_comm]]
        exact div_le_div_of_nonneg_left hlamP.le (add_pos hlamP (hrP_pos (x 0)))
          (add_le_add_right (hmonoP hx0.1.le ho.LBar_pos.le hlt.le) _)
      have hgM_le : gM ≤ x 2 := by
        rw [hx2_eq, show gM = lamM / (lamM + rM o.LBar) by rw [hrM_LBar, add_comm]]
        exact div_le_div_of_nonneg_left hlamM.le (add_pos hlamM (hrM_pos (x 0)))
          (add_le_add_right (hmonoM hx0.1.le ho.LBar_pos.le hlt.le) _)
      have hF_x : 0 < o.Ttot - (o.N : ℝ) * x 0 := by
        have := (lt_div_iff₀ (Nat.cast_pos.mpr ho.N_pos)).mp hx0.2
        simp only [toDimParams_Ttot, toDimParams_N] at this; linarith
      have hmm_lt : (o.Ttot - (o.N : ℝ) * o.LBar) / (impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar) <
          (o.Ttot - (o.N : ℝ) * x 0) / (impliedFHalf o + o.Ttot - (o.N : ℝ) * x 0) := by
        have hFH := impliedFHalf_pos ho; have hFB := ho.freeTubulin_pos
        have hNl : (o.N : ℝ) * x 0 < (o.N : ℝ) * o.LBar :=
          mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr ho.N_pos)
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have hup_lt : (o.vgPlusMax * gP + o.vgMinusMax * gM) *
            ((o.Ttot - (o.N : ℝ) * o.LBar) / (impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar)) <
          (o.vgPlusMax * x 1 + o.vgMinusMax * x 2) *
            ((o.Ttot - (o.N : ℝ) * x 0) / (impliedFHalf o + o.Ttot - (o.N : ℝ) * x 0)) := by
        have hv12 : o.vgPlusMax * gP + o.vgMinusMax * gM ≤
            o.vgPlusMax * x 1 + o.vgMinusMax * x 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hgP_le ho.vgPlusMax_pos.le)
            (mul_le_mul_of_nonneg_left hgM_le ho.vgMinusMax_pos.le)
        have hv_pos : 0 < o.vgPlusMax * gP + o.vgMinusMax * gM :=
          add_pos (mul_pos ho.vgPlusMax_pos hgP_mem.1) (mul_pos ho.vgMinusMax_pos hgM_mem.1)
        have hmm_nn : 0 ≤ (o.Ttot - (o.N : ℝ) * o.LBar) /
            (impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar) :=
          (div_pos ho.freeTubulin_pos (by linarith [impliedFHalf_pos ho, ho.freeTubulin_pos])).le
        exact (mul_le_mul_of_nonneg_right hv12 hmm_nn).trans_lt
          (mul_lt_mul_of_pos_left hmm_lt (hv_pos.trans_le hv12))
      have hψ_lt : weibullActiveMT (impliedAlpha o) (x 0 / criticalLength o.vsPlusAvg lamSgPlus) <
          weibullActiveMT (impliedAlpha o) (o.LBar / criticalLength o.vsPlusAvg lamSgPlus) :=
        hψ.strictMonoOn (div_nonneg hx0.1.le hLc.le) (div_nonneg ho.LBar_pos.le hLc.le)
          (div_lt_div_of_pos_right hlt hLc)
      have h1x : 0 < o.vsPlusAvg * (1 - x 1) + o.vsMinusAvg * (1 - x 2) := by
        have hx1_lt : x 1 < 1 := hx1_eq ▸ (div_lt_one (add_pos hlamP (hrP_pos _))).mpr
          (lt_add_of_pos_right _ (hrP_pos _))
        have hx2_lt : x 2 < 1 := hx2_eq ▸ (div_lt_one (add_pos hlamM (hrM_pos _))).mpr
          (lt_add_of_pos_right _ (hrM_pos _))
        exact add_pos (mul_pos ho.vsPlusAvg_pos (sub_pos.mpr hx1_lt))
          (mul_pos ho.vsMinusAvg_pos (sub_pos.mpr hx2_lt))
      have hdn_lt : (o.vsPlusAvg * (1 - x 1) + o.vsMinusAvg * (1 - x 2)) *
            weibullActiveMT (impliedAlpha o) (x 0 / criticalLength o.vsPlusAvg lamSgPlus) <
          (o.vsPlusAvg * (1 - gP) + o.vsMinusAvg * (1 - gM)) *
            weibullActiveMT (impliedAlpha o) (o.LBar / criticalLength o.vsPlusAvg lamSgPlus) := by
        have hle1 : o.vsPlusAvg * (1 - x 1) + o.vsMinusAvg * (1 - x 2) ≤
            o.vsPlusAvg * (1 - gP) + o.vsMinusAvg * (1 - gM) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) ho.vsPlusAvg_pos.le)
            (mul_le_mul_of_nonneg_left (by linarith) ho.vsMinusAvg_pos.le)
        calc _ < (o.vsPlusAvg * (1 - x 1) + o.vsMinusAvg * (1 - x 2)) *
              weibullActiveMT (impliedAlpha o) (o.LBar / criticalLength o.vsPlusAvg lamSgPlus) :=
              mul_lt_mul_of_pos_left hψ_lt h1x
          _ ≤ _ := mul_le_mul_of_nonneg_right hle1 (hψ.nonneg (div_nonneg ho.LBar_pos.le hLc.le))
      rw [dimVectorField_apply_zero] at hv0 hv0_LBar
      simp only [d, toDimParams_vgPlus, toDimParams_vgMinus, toDimParams_Ttot, toDimParams_N,
        toDimParams_Fhalf, toDimParams_vsPlus, toDimParams_vsMinus, toDimParams_alpha,
        toDimParams_Lcrit, stateVec_apply_zero, stateVec_apply_one, stateVec_apply_two]
        at hv0 hv0_LBar
      linarith
    · exact heq
    · exfalso
      have hgP_ge : x 1 ≤ gP := by
        rw [hx1_eq, show gP = lamSgPlus / (lamSgPlus + rP o.LBar) by rw [hrP_LBar, add_comm]]
        exact div_le_div_of_nonneg_left hlamP.le (add_pos hlamP (hrP_pos o.LBar))
          (add_le_add_right (hmonoP ho.LBar_pos.le hx0.1.le hgt.le) _)
      have hgM_ge : x 2 ≤ gM := by
        rw [hx2_eq, show gM = lamM / (lamM + rM o.LBar) by rw [hrM_LBar, add_comm]]
        exact div_le_div_of_nonneg_left hlamM.le (add_pos hlamM (hrM_pos o.LBar))
          (add_le_add_right (hmonoM ho.LBar_pos.le hx0.1.le hgt.le) _)
      have hF_x : 0 < o.Ttot - (o.N : ℝ) * x 0 := by
        have := (lt_div_iff₀ (Nat.cast_pos.mpr ho.N_pos)).mp hx0.2
        simp only [toDimParams_Ttot, toDimParams_N] at this; linarith
      have hmm_gt : (o.Ttot - (o.N : ℝ) * x 0) / (impliedFHalf o + o.Ttot - (o.N : ℝ) * x 0) <
          (o.Ttot - (o.N : ℝ) * o.LBar) / (impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar) := by
        have hFH := impliedFHalf_pos ho; have hFB := ho.freeTubulin_pos
        have hNl : (o.N : ℝ) * o.LBar < (o.N : ℝ) * x 0 :=
          mul_lt_mul_of_pos_left hgt (Nat.cast_pos.mpr ho.N_pos)
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have hup_gt : (o.vgPlusMax * x 1 + o.vgMinusMax * x 2) *
            ((o.Ttot - (o.N : ℝ) * x 0) / (impliedFHalf o + o.Ttot - (o.N : ℝ) * x 0)) <
          (o.vgPlusMax * gP + o.vgMinusMax * gM) *
            ((o.Ttot - (o.N : ℝ) * o.LBar) / (impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar)) := by
        have hv12 : o.vgPlusMax * x 1 + o.vgMinusMax * x 2 ≤
            o.vgPlusMax * gP + o.vgMinusMax * gM :=
          add_le_add (mul_le_mul_of_nonneg_left hgP_ge ho.vgPlusMax_pos.le)
            (mul_le_mul_of_nonneg_left hgM_ge ho.vgMinusMax_pos.le)
        have hv_pos : 0 < o.vgPlusMax * x 1 + o.vgMinusMax * x 2 :=
          add_pos (mul_pos ho.vgPlusMax_pos (hx1_eq ▸ div_pos hlamP (add_pos hlamP (hrP_pos _))))
            (mul_pos ho.vgMinusMax_pos (hx2_eq ▸ div_pos hlamM (add_pos hlamM (hrM_pos _))))
        have hmm_nn : 0 ≤ (o.Ttot - (o.N : ℝ) * x 0) /
            (impliedFHalf o + o.Ttot - (o.N : ℝ) * x 0) :=
          (div_pos hF_x (by linarith [impliedFHalf_pos ho])).le
        exact (mul_le_mul_of_nonneg_right hv12 hmm_nn).trans_lt
          (mul_lt_mul_of_pos_left hmm_gt (hv_pos.trans_le hv12))
      have hψ_gt :
          weibullActiveMT (impliedAlpha o) (o.LBar / criticalLength o.vsPlusAvg lamSgPlus) <
            weibullActiveMT (impliedAlpha o) (x 0 / criticalLength o.vsPlusAvg lamSgPlus) :=
        hψ.strictMonoOn (div_nonneg ho.LBar_pos.le hLc.le) (div_nonneg hx0.1.le hLc.le)
          (div_lt_div_of_pos_right hgt hLc)
      have h1B : 0 < o.vsPlusAvg * (1 - gP) + o.vsMinusAvg * (1 - gM) :=
        add_pos (mul_pos ho.vsPlusAvg_pos (sub_pos.mpr hgP_mem.2))
          (mul_pos ho.vsMinusAvg_pos (sub_pos.mpr hgM_mem.2))
      have hdn_gt : (o.vsPlusAvg * (1 - gP) + o.vsMinusAvg * (1 - gM)) *
            weibullActiveMT (impliedAlpha o) (o.LBar / criticalLength o.vsPlusAvg lamSgPlus) <
          (o.vsPlusAvg * (1 - x 1) + o.vsMinusAvg * (1 - x 2)) *
            weibullActiveMT (impliedAlpha o) (x 0 / criticalLength o.vsPlusAvg lamSgPlus) := by
        have hle1 : o.vsPlusAvg * (1 - gP) + o.vsMinusAvg * (1 - gM) ≤
            o.vsPlusAvg * (1 - x 1) + o.vsMinusAvg * (1 - x 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) ho.vsPlusAvg_pos.le)
            (mul_le_mul_of_nonneg_left (by linarith) ho.vsMinusAvg_pos.le)
        calc _ < (o.vsPlusAvg * (1 - gP) + o.vsMinusAvg * (1 - gM)) *
              weibullActiveMT (impliedAlpha o) (x 0 / criticalLength o.vsPlusAvg lamSgPlus) :=
              mul_lt_mul_of_pos_left hψ_gt h1B
          _ ≤ _ := mul_le_mul_of_nonneg_right hle1 (hψ.nonneg (div_nonneg hx0.1.le hLc.le))
      rw [dimVectorField_apply_zero] at hv0 hv0_LBar
      simp only [d, toDimParams_vgPlus, toDimParams_vgMinus, toDimParams_Ttot, toDimParams_N,
        toDimParams_Fhalf, toDimParams_vsPlus, toDimParams_vsMinus, toDimParams_alpha,
        toDimParams_Lcrit, stateVec_apply_zero, stateVec_apply_one, stateVec_apply_two]
        at hv0 hv0_LBar
      linarith
  rw [← stateVec_eta x, hx0_eq, stateVec_inj]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hx1_eq, hx0_eq, hrP_LBar]; dsimp [gP]; ring
  · rw [hx2_eq, hx0_eq, hrM_LBar]; dsimp [gM]; ring

/-- On both Lambert-W branches, `steadyStateLength d.nondim = 1` (`d.L0 * steadyStateLength =
o.LBar`) whenever `lamMin` also satisfies `ndLamMin ≤ lamMinus` (`hmin_nd`, needed because
`nondimVectorField` uses `ndLamMin` instead of `lamSg * ndLamMin` in `(g^-)'`). -/
theorem satisfies_C1_steadyState {o : ObservableInputs} (ho : o.IsValid) (hL0 : o.L0 = o.LBar)
    {φ : ℝ → ℝ} (hφ : IsCatastropheShape φ)
    (hz : plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o)) {lamSgPlus lamMin : ℝ}
    (hbr : lamSgPlus = impliedLamSgPlus o ∨ lamSgPlus = impliedLamSgPlusUpper o)
    (hmin : 0 < lamMin) (hminP : lamMin < 1 / o.tauGPlusAvg) (hminM : lamMin < 1 / o.tauGMinusAvg)
    (hmin_nd : lamMin ≤ (o.vsPlusAvg * o.vgMinusAvg) /
      (o.vsMinusAvg * o.vgPlusAvg * o.tauGPlusAvg)) :
    let d := o.toDimParams lamSgPlus (impliedLamSgMinus o lamSgPlus) lamMin
    steadyStateLength d.nondim φ (weibullActiveMT d.α) = 1 ∧
      d.L0 * steadyStateLength d.nondim φ (weibullActiveMT d.α) = o.LBar ∧
      steadyRatioPlus d.nondim 1 = o.vgPlusAvg / o.vsPlusAvg ∧
      steadyRatioMinus d.nondim φ (weibullActiveMT d.α) 1 = o.vgPlusAvg / o.vsPlusAvg := by
  have hlamP := hbr.elim (· ▸ impliedLamSgPlus_pos ho hz) (· ▸ impliedLamSgPlusUpper_pos ho hz)
  let lamM := impliedLamSgMinus o lamSgPlus; have hlamM := impliedLamSgMinus_pos ho hlamP
  let d := o.toDimParams lamSgPlus lamM lamMin
  have hd := toDimParams_isValid ho hlamP hlamM hmin hminP hminM
  have hp := DimParams.nondim_isValid hd; have hψ := isActiveMTProp_weibullActiveMT hd.alpha_pos
  have hvsP := ho.vsPlusAvg_pos.ne'; have hvsM := ho.vsMinusAvg_pos.ne'
  have hndP : d.nondim.ndLamMin ≤ d.nondim.lamPlus := by
    simp only [d, DimParams.nondim_ndLamMin, DimParams.nondim_lamPlus, toDimParams_lamMin,
      toDimParams_lamSgPlus, toDimParams_lamGsPlus]
    exact div_le_div_of_nonneg_right hminP.le hlamP.le
  have hndM : d.nondim.ndLamMin ≤ d.nondim.lamMinus := by
    have := ho.vgPlusAvg_pos.ne'; have := ho.vgMinusAvg_pos.ne'
    have := ho.tauGPlusAvg_pos.ne'; have := ho.tauGMinusAvg_pos.ne'
    simp only [d, DimParams.nondim_ndLamMin, DimParams.nondim_lamMinus, toDimParams_lamMin,
      toDimParams_lamSgPlus, toDimParams_lamGsMinus, toDimParams_lamSgMinus]
    rwa [div_le_iff₀ hlamP, show 1 / o.tauGMinusAvg / lamM * lamSgPlus =
      (o.vsPlusAvg * o.vgMinusAvg) / (o.vsMinusAvg * o.vgPlusAvg * o.tauGPlusAvg) by
        dsimp [lamM]; rw [impliedLamSgMinus_def]; field_simp [hlamP.ne', hvsP, hvsM]]
  have hgP_eq : gPlusStar d.nondim φ 1 = lamSgPlus / (1 / o.tauGPlusAvg + lamSgPlus) := by
    have h1 := gPlusStar_ell0 (p := d.nondim) hp.ell0_pos.ne' hφ.eval_one
    rw [DimParams.nondim_ell0] at h1; rw [h1, max_eq_right hndP, DimParams.nondim_lamPlus,
      toDimParams_lamGsPlus, toDimParams_lamSgPlus,
      one_div_one_add_div (one_div_pos.mpr ho.tauGPlusAvg_pos) hlamP]
  have hgM_eq : gMinusStar d.nondim φ 1 = lamM / (1 / o.tauGMinusAvg + lamM) := by
    have h1 := gMinusStar_ell0 (p := d.nondim) hp.ell0_pos.ne' hφ.eval_one
    rw [DimParams.nondim_ell0] at h1; rw [h1, max_eq_right hndM, DimParams.nondim_lamMinus,
      toDimParams_lamGsMinus, toDimParams_lamSgMinus,
      one_div_one_add_div (one_div_pos.mpr ho.tauGMinusAvg_pos) hlamM]
  have hL := ho.LBar_pos.ne'; rcases satisfies_C2 ho with ⟨hrat_C2, _, _, _⟩
  have hden := (by linarith [impliedFHalf_pos ho, ho.freeTubulin_pos] :
    impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar ≠ 0)
  have hmm_nd : (d.nondim.Tnd - d.nondim.N * 1) /
      (d.nondim.fHalf + d.nondim.Tnd - d.nondim.N * 1) = o.vgPlusAvg / o.vgPlusMax := by
    simp only [d, DimParams.nondim_Tnd, DimParams.nondim_N, DimParams.nondim_fHalf,
      toDimParams_Ttot, toDimParams_L0, toDimParams_N, toDimParams_Fhalf, hL0, mul_one]
    rw [← hrat_C2]; field_simp [hL, hden]
  have hvgPM := ho.vgPlusMax_pos.ne'; have hvgMM := ho.vgMinusMax_pos.ne'
  have hH1 : steadyRatioPlus d.nondim 1 = o.vgPlusAvg / o.vsPlusAvg := by
    rw [steadyRatioPlus_def, hmm_nd, DimParams.nondim_vPlus, toDimParams_vgPlus, toDimParams_vsPlus]
    field_simp [hvgPM, hvsP]
  have hbal_1 : steadyBalance d.nondim φ (weibullActiveMT d.α) 1 = 0 := by
    have hLc := (criticalLength_pos ho.vsPlusAvg_pos hlamP).ne'
    have hp_bal : steadyBalancePlus d.nondim φ 1 =
        (o.vgPlusAvg * gPlusStar d.nondim φ 1 + o.vgMinusAvg * gMinusStar d.nondim φ 1) /
          o.vsPlusAvg := by
      rw [steadyBalancePlus_def, hmm_nd, DimParams.nondim_vPlus, DimParams.nondim_vg,
        toDimParams_vgPlus, toDimParams_vsPlus, toDimParams_vgMinus]
      field_simp [hvgPM, hvgMM, hvsP]
      linear_combination gMinusStar d.nondim φ 1 *
        ((div_eq_div_iff hvgPM hvgMM).mp ho.saturation_ratio_eq)
    have hm_bal : steadyBalanceMinus d.nondim φ (weibullActiveMT d.α) 1 =
        ((o.vsPlusAvg * (1 - gPlusStar d.nondim φ 1) +
            o.vsMinusAvg * (1 - gMinusStar d.nondim φ 1)) *
          weibullActiveMT (impliedAlpha o) (o.LBar / criticalLength o.vsPlusAvg lamSgPlus)) /
          o.vsPlusAvg := by
      rw [steadyBalanceMinus_def, DimParams.nondim_vs, DimParams.nondim_ellCrit, toDimParams_vsPlus,
        toDimParams_vsMinus, toDimParams_Lcrit, toDimParams_L0, toDimParams_alpha, hL0,
        show (1 : ℝ) / (criticalLength o.vsPlusAvg lamSgPlus / o.LBar) =
          o.LBar / criticalLength o.vsPlusAvg lamSgPlus by field_simp [hL, hLc]]
      field_simp [hvsP, hvsM]
    rw [steadyBalance_def, hp_bal, hm_bal, hgP_eq, hgM_eq, flux_balance_at_LBar ho hz hbr, sub_self]
  have h1_lt : 1 < d.nondim.Tnd / d.nondim.N := by
    have h := hp.ell0_lt_Tnd_div_N; rwa [DimParams.nondim_ell0] at h
  have hss := (steadyStateLength_eq_iff hp hφ hψ).mpr ⟨⟨zero_lt_one, h1_lt⟩, hbal_1⟩
  exact ⟨hss, by rw [hss, mul_one, toDimParams_L0, hL0], hH1,
    ((steadyBalance_eq_zero_iff_steadyRatio_eq hp φ (weibullActiveMT d.α) 1).mp hbal_1).symm.trans
      hH1⟩

/-! ### Baseline experimental parameter calibration (`table1Inputs`) and errata witnesses -/

/-- Baseline experimental *Drosophila* dendrite observable inputs parameterized by `(Ttot, γ)`. -/
def table1Inputs (Ttot γ : ℝ) : ObservableInputs :=
  { vgPlusMax := 9, vgMinusMax := 9 / 8, vgPlusAvg := 6, vgMinusAvg := 3 / 4,
    tauGPlusAvg := 2, tauGMinusAvg := 4, vsPlusAvg := 6, vsMinusAvg := 7 / 2,
    Ttot := Ttot, LBar := 35, L0 := 35, γ := γ, N := 20 }
theorem table1Inputs_def (Ttot γ : ℝ) : table1Inputs Ttot γ =
    { vgPlusMax := 9, vgMinusMax := 9 / 8, vgPlusAvg := 6, vgMinusAvg := 3 / 4,
      tauGPlusAvg := 2, tauGMinusAvg := 4, vsPlusAvg := 6, vsMinusAvg := 7 / 2,
      Ttot := Ttot, LBar := 35, L0 := 35, γ := γ, N := 20 } := by rfl
@[grind =] theorem table1Inputs_isValid_iff {Ttot γ : ℝ} :
    (table1Inputs Ttot γ).IsValid ↔ 700 < Ttot ∧ 0 ≤ γ := by
  rw [isValid_iff, table1Inputs_def]; norm_num
  constructor <;> intro h <;> repeat' first | constructor | linarith
/-- Admissibility of `table1Inputs Ttot γ` whenever `700 < Ttot` and `0 ≤ γ`. -/
theorem table1Inputs_isValid {Ttot γ : ℝ} (hT : 700 < Ttot) (hγ : 0 ≤ γ) :
    (table1Inputs Ttot γ).IsValid := table1Inputs_isValid_iff.mpr ⟨hT, hγ⟩
/-- Strict sub-envelope inequality for `table1Inputs Ttot γ` whenever `700 < Ttot` and `0 ≤ γ`. -/
theorem table1Inputs_plusBranchArg_lt_max {Ttot γ : ℝ} (hT : 700 < Ttot) (hγ : 0 ≤ γ) :
    plusBranchArg (table1Inputs Ttot γ) <
      Real.powerLambertWMax (impliedAlpha (table1Inputs Ttot γ)) := by
  refine plusBranchArg_lt_powerLambertWMax_of_lt_exp_neg_one (table1Inputs_isValid hT hγ) ?_
  rw [table1Inputs_def]; norm_num; linarith [Real.log_two_lt_d9, Real.exp_neg_one_gt_d9]

/-- Joint intended-domain calibration for `table1Inputs 1000 γ` (`0 ≤ γ`): two distinct positive
rescue-rate branches, dimensional steady state `35`, `H₁(1) = H₀(1) = 1`, and ODE well-posedness. -/
theorem table1Inputs_calibration {γ : ℝ} (hγ : 0 ≤ γ) :
    let o := table1Inputs 1000 γ
    let dPlus := o.toDimParams (impliedLamSgPlus o) (impliedLamSgMinus o (impliedLamSgPlus o))
      (1 / 20)
    let dUpper := o.toDimParams (impliedLamSgPlusUpper o)
      (impliedLamSgMinus o (impliedLamSgPlusUpper o)) (1 / 20)
    o.IsValid ∧ impliedFHalf o = 150 ∧
      0 < impliedLamSgPlusUpper o ∧ impliedLamSgPlusUpper o < impliedLamSgPlus o ∧
      dPlus.IsValid ∧ dUpper.IsValid ∧
      dPlus.L0 * steadyStateLength dPlus.nondim linearCatastropheShape
        (weibullActiveMT dPlus.nondim.alpha) = 35 ∧
      dUpper.L0 * steadyStateLength dUpper.nondim linearCatastropheShape
        (weibullActiveMT dUpper.nondim.alpha) = 35 ∧
      steadyRatioPlus dPlus.nondim 1 = 1 ∧
      steadyRatioMinus dPlus.nondim linearCatastropheShape
        (weibullActiveMT dPlus.nondim.alpha) 1 = 1 ∧
      ((∀ x₀ ∈ odeDomain dPlus.nondim, ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
          ODE.IsGlobalForwardODESol
            (nondimVectorField dPlus.nondim linearCatastropheShape
              (weibullActiveMT dPlus.nondim.alpha)) (odeDomain dPlus.nondim) x₀ x ∧
          ∀ y, ODE.IsGlobalForwardODESol
              (nondimVectorField dPlus.nondim linearCatastropheShape
                (weibullActiveMT dPlus.nondim.alpha)) (odeDomain dPlus.nondim) x₀ y →
            EqOn y x (Ici 0)) ∧
        (∃! xStar, xStar ∈ odeDomain dPlus.nondim ∧
          nondimVectorField dPlus.nondim linearCatastropheShape
            (weibullActiveMT dPlus.nondim.alpha) xStar = 0)) := by
  let o := table1Inputs 1000 γ; have ho : o.IsValid := table1Inputs_isValid (by norm_num) hγ
  have hz_lt := table1Inputs_plusBranchArg_lt_max (Ttot := 1000) (by norm_num) hγ
  have hL0 : o.L0 = o.LBar := rfl
  have hF : impliedFHalf o = 150 := by simp [o, impliedFHalf_def, table1Inputs_def]; norm_num
  have hmin : (0 : ℝ) < 1 / 20 := by norm_num
  have hminP : (1 / 20 : ℝ) < 1 / o.tauGPlusAvg := by simp [o, table1Inputs_def]; norm_num
  have hminM : (1 / 20 : ℝ) < 1 / o.tauGMinusAvg := by simp [o, table1Inputs_def]; norm_num
  have hmin_nd : (1 / 20 : ℝ) ≤ (o.vsPlusAvg * o.vgMinusAvg) /
      (o.vsMinusAvg * o.vgPlusAvg * o.tauGPlusAvg) := by simp [o, table1Inputs_def]; norm_num
  have hlamU := impliedLamSgPlusUpper_pos ho hz_lt.le
  have hlam_lt := impliedLamSgPlusUpper_lt_impliedLamSgPlus ho hz_lt
  have hlamP := hlamU.trans hlam_lt
  let dPlus := o.toDimParams (impliedLamSgPlus o) (impliedLamSgMinus o (impliedLamSgPlus o))
    (1 / 20)
  let dUpper := o.toDimParams (impliedLamSgPlusUpper o)
    (impliedLamSgMinus o (impliedLamSgPlusUpper o)) (1 / 20)
  have hdP := toDimParams_isValid ho hlamP (impliedLamSgMinus_pos ho hlamP) hmin hminP hminM
  have hdU := toDimParams_isValid ho hlamU (impliedLamSgMinus_pos ho hlamU) hmin hminP hminM
  rcases satisfies_C1_steadyState ho hL0 isCatastropheShape_linearCatastropheShape hz_lt.le
    (Or.inl rfl) hmin hminP hminM hmin_nd with ⟨_, hLP, hH1P, hH0P⟩
  rcases satisfies_C1_steadyState ho hL0 isCatastropheShape_linearCatastropheShape hz_lt.le
    (Or.inr rfl) hmin hminP hminM hmin_nd with ⟨_, hLU, _, _⟩
  have hαP : dPlus.nondim.alpha = dPlus.α :=
    (toDimParams_nondim_alpha hL0 _ _ _).trans (toDimParams_alpha o _ _ _).symm
  have hαU : dUpper.nondim.alpha = dUpper.α :=
    (toDimParams_nondim_alpha hL0 _ _ _).trans (toDimParams_alpha o _ _ _).symm
  have hrat1 : o.vgPlusAvg / o.vsPlusAvg = 1 := by simp [o, table1Inputs_def]
  exact ⟨ho, hF, hlamU, hlam_lt, hdP, hdU, by rw [hαP]; exact hLP, by rw [hαU]; exact hLU,
    hH1P.trans hrat1, by rw [hαP]; exact hH0P.trans hrat1,
    prop_ode_well_posed_linear (DimParams.nondim_isValid hdP)⟩

/-- Calibration across `γ ∈ {0, 0.005, 0.03}` at `Ttot = 1000`, `N = 20`, and `LBar = 35`. -/
theorem table1Inputs_baseline_gammas :
    ∀ γ ∈ ({(0 : ℝ), (0.005 : ℝ), (0.03 : ℝ)} : Set ℝ),
      let o := table1Inputs 1000 γ
      let d := o.toDimParams (impliedLamSgPlus o) (impliedLamSgMinus o (impliedLamSgPlus o))
        (1 / 20)
      o.IsValid ∧ d.IsValid ∧ impliedLamSgPlusUpper o < impliedLamSgPlus o ∧
        d.L0 * steadyStateLength d.nondim linearCatastropheShape
          (weibullActiveMT d.nondim.alpha) = 35 ∧
        steadyRatioPlus d.nondim 1 = 1 ∧
        steadyRatioMinus d.nondim linearCatastropheShape
          (weibullActiveMT d.nondim.alpha) 1 = 1 := by
  intro γ hγ; have hγ_nn : 0 ≤ γ := by rcases hγ with rfl | rfl | rfl <;> norm_num
  rcases table1Inputs_calibration hγ_nn with ⟨ho, _, _, hlt, hdP, _, hL, _, hH1, hH0, _⟩
  exact ⟨ho, hdP, hlt, hL, hH1, hH0⟩

/-- Errata witness at `Ttot = 500` (`N * LBar = 700 > 500`): `impliedFHalf = -100 < 0`. -/
theorem table1_low_Ttot_negative_Fhalf :
    impliedFHalf (table1Inputs 500 0) = -100 ∧ impliedFHalf (table1Inputs 500 0) < 0 ∧
      ¬ (table1Inputs 500 0).IsValid :=
  ⟨by simp [impliedFHalf_def, table1Inputs_def]; norm_num,
    by simp [impliedFHalf_def, table1Inputs_def]; norm_num,
    by rw [table1Inputs_isValid_iff]; norm_num⟩

/-- Errata witness: `vgPlusAvg * tauGPlusAvg = 12 ≠ 3 = vgMinusAvg * tauGMinusAvg`, and using the
minus-end product inside `powerLambertW` violates the plus-end flux equation. -/
theorem table1_plus_minus_arg_mismatch :
    let o := table1Inputs 1000 0
    let zMinus := (o.vgMinusAvg * o.tauGMinusAvg / o.LBar) *
      Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2
    let lamWrong := (o.vsPlusAvg / o.LBar) * (Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2) /
      Real.powerLambertW (impliedAlpha o) zMinus
    o.vgPlusAvg * o.tauGPlusAvg = 12 ∧ o.vgMinusAvg * o.tauGMinusAvg = 3 ∧
      o.vgPlusAvg * o.tauGPlusAvg ≠ o.vgMinusAvg * o.tauGMinusAvg ∧
      (o.vgPlusAvg * lamWrong) / (o.vsPlusAvg * (1 / o.tauGPlusAvg)) ≠
        Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
          (o.LBar * lamWrong)) ^ impliedAlpha o)) := by
  let o := table1Inputs 1000 0
  have ho := table1Inputs_isValid (Ttot := 1000) (by norm_num) le_rfl
  have hz_lt := table1Inputs_plusBranchArg_lt_max (Ttot := 1000) (by norm_num) le_rfl
  have hα := impliedAlpha_pos ho; have hΓ := Gamma_one_add_inv_pos hα
  have hlog := Real.log_pos one_lt_two
  let zM := (o.vgMinusAvg * o.tauGMinusAvg / o.LBar) *
    Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2
  have hp12 : o.vgPlusAvg * o.tauGPlusAvg = 12 := by simp [o, table1Inputs_def]; norm_num
  have hm3 : o.vgMinusAvg * o.tauGMinusAvg = 3 := by simp [o, table1Inputs_def]
  have hzM_pos : 0 < zM := by
    dsimp [zM]; rw [hm3]; exact mul_pos (mul_pos (div_pos (by norm_num) ho.LBar_pos) hΓ) hlog
  have hzM_lt : zM < plusBranchArg o := by
    dsimp [zM]; rw [plusBranchArg_def, hp12, hm3]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by norm_num) ho.LBar_pos) hΓ) hlog
  have hWM_pos := Real.powerLambertW_pos hα ⟨hzM_pos, (hzM_lt.trans hz_lt).le⟩
  have hWM_lt := Real.powerLambertW_strictMonoOn hα ⟨hzM_pos.le, (hzM_lt.trans hz_lt).le⟩
    ⟨(plusBranchArg_pos ho).le, hz_lt.le⟩ hzM_lt
  have hgt_plus : impliedLamSgPlus o < (o.vsPlusAvg / o.LBar) *
      (Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2) / Real.powerLambertW (impliedAlpha o) zM :=
    impliedLamSgPlus_def o ▸ div_lt_div_of_pos_left (lamSgNum_pos ho) hWM_pos hWM_lt
  have hgt_upper := (impliedLamSgPlusUpper_le_impliedLamSgPlus ho hz_lt.le).trans_lt hgt_plus
  refine ⟨hp12, hm3, by rw [hp12, hm3]; norm_num, fun heq ↦ ?_⟩
  rcases (plusSeparatedFlux_iff_eq_impliedLamSgPlus ho hz_lt.le
    (div_pos (lamSgNum_pos ho) hWM_pos)).mp heq with h1 | h2
  · exact hgt_plus.ne' h1
  · exact hgt_upper.ne' h2

/-- Dimensional discrepancy witness: for `d.L0 ≠ 1`, `vs / lamSg ≠ d.nondim.deltaS`. -/
theorem unscaled_deltaS_ne_nondim_deltaS {d : DimParams} (hd : d.IsValid) (hL0 : d.L0 ≠ 1) :
    d.vsPlus / d.lamSgPlus ≠ d.nondim.deltaSPlus ∧
      d.vsMinus / d.lamSgMinus ≠ d.nondim.deltaSMinus := by
  have hP := div_pos hd.vsPlus_pos hd.lamSgPlus_pos
  have hM := div_pos hd.vsMinus_pos hd.lamSgMinus_pos
  rw [DimParams.nondim_deltaSPlus, DimParams.nondim_deltaSMinus]
  exact ⟨fun h ↦ hL0 (by have := (div_eq_iff hd.L0_pos.ne').mp h.symm; nlinarith),
    fun h ↦ hL0 (by have := (div_eq_iff hd.L0_pos.ne').mp h.symm; nlinarith)⟩

/-- Dimensional discrepancy witness at `L_char = 35 ≠ 1`: `d.nondim.deltaSPlus` solves the
dimensionless Lambert-form equation on both branches, whereas `d.vsPlus / d.lamSgPlus` fails it. -/
theorem table1_unscaled_deltaS_discrepancy {lamSgPlus : ℝ}
    (hbr : lamSgPlus = impliedLamSgPlus (table1Inputs 1000 0) ∨
      lamSgPlus = impliedLamSgPlusUpper (table1Inputs 1000 0)) :
    let o := table1Inputs 1000 0
    let d := o.toDimParams lamSgPlus (impliedLamSgMinus o lamSgPlus) (1 / 20)
    o.vgPlusAvg * o.tauGPlusAvg / d.L0 = d.nondim.deltaSPlus *
        Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2 *
          d.nondim.deltaSPlus) ^ impliedAlpha o)) ∧
      o.vgPlusAvg * o.tauGPlusAvg / d.L0 ≠ (d.vsPlus / d.lamSgPlus) *
        Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2 *
          (d.vsPlus / d.lamSgPlus)) ^ impliedAlpha o)) := by
  let o := table1Inputs 1000 0; have ho : o.IsValid := table1Inputs_isValid (by norm_num) le_rfl
  have hz_lt := table1Inputs_plusBranchArg_lt_max (Ttot := 1000) (by norm_num) le_rfl
  have hlamP :=
    hbr.elim (· ▸ impliedLamSgPlus_pos ho hz_lt.le) (· ▸ impliedLamSgPlusUpper_pos ho hz_lt.le)
  have hlamM := impliedLamSgMinus_pos ho hlamP; have hL0 : o.L0 = o.LBar := rfl
  let d := o.toDimParams lamSgPlus (impliedLamSgMinus o lamSgPlus) (1 / 20)
  have hscaled := ((deltaSPlus_lambertForm_iff ho hL0 hlamP hlamM (1 / 20)).mpr
    ((separatedFlux_iff_eq_impliedLamSg ho hz_lt.le hlamP).mpr ⟨hbr, rfl⟩)).1
  rw [show o.LBar / d.L0 = 1 from div_self ho.LBar_pos.ne', div_one] at hscaled
  refine ⟨hscaled, fun hunscaled ↦ ?_⟩
  have h12 : o.vgPlusAvg * o.tauGPlusAvg / d.L0 = 12 / 35 := by
    simp [d, o, table1Inputs_def]; norm_num
  have hα : impliedAlpha o = 1 := impliedAlpha_of_gamma_zero rfl
  have hΓ1 : Real.Gamma (1 + 1 / impliedAlpha o) = 1 := by rw [hα]; norm_num [Real.Gamma_two]
  change o.vgPlusAvg * o.tauGPlusAvg / d.L0 = (d.vsPlus / d.lamSgPlus) *
    Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * Real.log 2 *
      (d.vsPlus / d.lamSgPlus)) ^ impliedAlpha o)) at hunscaled
  rw [h12, hΓ1, hα, one_mul, Real.rpow_one] at hscaled hunscaled
  have hdS_pos : 0 < d.nondim.deltaSPlus := by
    simp only [d, DimParams.nondim_deltaSPlus, toDimParams_vsPlus, toDimParams_lamSgPlus,
      toDimParams_L0]; exact div_pos (div_pos ho.vsPlusAvg_pos hlamP) ho.L0_pos
  have hexp1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_pos (Real.log_pos one_lt_two) hdS_pos).le)
  have hdS_ge : (12 / 35 : ℝ) ≤ d.nondim.deltaSPlus := by
    simpa only [mul_one] using hscaled.trans_le (mul_le_mul_of_nonneg_left hexp1 hdS_pos.le)
  have hu_ge : (12 : ℝ) ≤ d.vsPlus / d.lamSgPlus := by
    have : d.vsPlus / d.lamSgPlus = 35 * d.nondim.deltaSPlus := by
      simp [d, DimParams.nondim_deltaSPlus, o, table1Inputs_def]; ring
    linarith
  let w' := Real.log 2 * (d.vsPlus / d.lamSgPlus)
  have hw'_gt_4 : (4 : ℝ) < w' := by dsimp [w']; nlinarith [Real.log_two_gt_d9]
  have hw'_eq : w' * Real.exp (-(w' ^ (1 : ℝ))) = (12 / 35) * Real.log 2 := by
    rw [Real.rpow_one]; dsimp [w']; linear_combination Real.log 2 * hunscaled.symm
  have hanti := Real.strictAntiOn_mul_exp_neg_rpow one_pos
    (by norm_num : (1 : ℝ) ^ (-(1 / 1 : ℝ)) ≤ 4) (by norm_num; linarith) hw'_gt_4
  have h4_exp : 4 * Real.exp (-((4 : ℝ) ^ (1 : ℝ))) < (12 / 35) * Real.log 2 := by
    rw [Real.rpow_one, show (-4 : ℝ) = (-1 + -1) + (-1 + -1) by norm_num, Real.exp_add,
      Real.exp_add]
    have := Real.exp_neg_one_lt_d9; have he0 := Real.exp_pos (-1)
    have : 0 < Real.exp (-1) * Real.exp (-1) := mul_pos he0 he0
    have : Real.exp (-1) * Real.exp (-1) < 7 / 50 := by nlinarith
    nlinarith [Real.log_two_gt_d9]
  exact (hw'_eq ▸ hanti.trans h4_exp).false

/-- Valid `ObservableInputs` (`LBar = L0 = 10`) admitting no positive rescue-rate solution. -/
theorem exists_observableInputs_no_parameterization :
    ∃ o : ObservableInputs, o.IsValid ∧ o.L0 = o.LBar ∧
      Real.powerLambertWMax (impliedAlpha o) < plusBranchArg o ∧
      ¬ ∃ lamSgPlus > 0,
        (o.vgPlusAvg * lamSgPlus) / (o.vsPlusAvg * (1 / o.tauGPlusAvg)) =
          Real.exp (-((Real.Gamma (1 + 1 / impliedAlpha o) * o.vsPlusAvg * Real.log 2 /
            (o.LBar * lamSgPlus)) ^ impliedAlpha o)) := by
  let o : ObservableInputs := { table1Inputs 1000 0 with LBar := 10, L0 := 10 }
  have ho : o.IsValid := by rw [isValid_iff]; simp only [o, table1Inputs_def]; norm_num
  have hα : impliedAlpha o = 1 := impliedAlpha_of_gamma_zero rfl
  have hz_gt : Real.powerLambertWMax (impliedAlpha o) < plusBranchArg o := by
    rw [hα, Real.powerLambertWMax_one, plusBranchArg_def, hα,
      show Real.Gamma (1 + 1 / (1 : ℝ)) = 1 by norm_num [Real.Gamma_two]]
    simp only [o, table1Inputs_def]; linarith [Real.log_two_gt_d9, Real.exp_neg_one_lt_d9]
  exact ⟨o, ho, rfl, hz_gt, not_exists_pos_separatedFlux_of_gt ho hz_gt⟩

/-- Sharpness witness for `hmin_nd` in `satisfies_C1_steadyState`: at `lamMin = 1 / 5 ∈ (0, 1 / 4)`
on `table1Inputs 1000 0`, `d.IsValid` holds and `dimVectorField` has unique equilibrium at `35`,
yet the unscaled minus-end floor `ndLamMin > lamMinus` in `nondimVectorField` shifts
`steadyStateLength d.nondim` strictly below `1`. -/
theorem table1_nondim_steadyState_lt_one_of_unscaled_floor :
    let o := table1Inputs 1000 0
    let lamP := impliedLamSgPlus o
    let lamM := impliedLamSgMinus o lamP
    let d := o.toDimParams lamP lamM (1 / 5)
    let gP := lamP / (1 / o.tauGPlusAvg + lamP)
    let gM := lamM / (1 / o.tauGMinusAvg + lamM)
    d.IsValid ∧
      dimVectorField d linearCatastropheShape (weibullActiveMT d.α) (stateVec 35 gP gM) = 0 ∧
      steadyStateLength d.nondim linearCatastropheShape (weibullActiveMT d.nondim.alpha) < 1 := by
  let o := table1Inputs 1000 0
  have ho : o.IsValid := table1Inputs_isValid (Ttot := 1000) (by norm_num) le_rfl
  have hz : plusBranchArg o ≤ Real.powerLambertWMax (impliedAlpha o) :=
    (table1Inputs_plusBranchArg_lt_max (Ttot := 1000) (by norm_num) le_rfl).le
  let lamP := impliedLamSgPlus o; have hlamP : 0 < lamP := impliedLamSgPlus_pos ho hz
  let lamM := impliedLamSgMinus o lamP; have hlamM : 0 < lamM := impliedLamSgMinus_pos ho hlamP
  let d := o.toDimParams lamP lamM (1 / 5); have hL0 : o.L0 = o.LBar := rfl
  have hmin : (0 : ℝ) < 1 / 5 := by norm_num
  have hminP : (1 / 5 : ℝ) < 1 / o.tauGPlusAvg := by simp [o, table1Inputs_def]; norm_num
  have hminM : (1 / 5 : ℝ) < 1 / o.tauGMinusAvg := by simp [o, table1Inputs_def]; norm_num
  have hd : d.IsValid := toDimParams_isValid ho hlamP hlamM hmin hminP hminM
  have hp : d.nondim.IsValid := DimParams.nondim_isValid hd
  have hφ := isCatastropheShape_linearCatastropheShape
  have hψ : IsActiveMTProp (weibullActiveMT d.nondim.alpha) :=
    isActiveMTProp_weibullActiveMT hp.alpha_pos
  have hdim := satisfies_C1_dimVectorField ho hL0 hφ hz (Or.inl rfl) hminP.le hminM.le
  refine ⟨hd, by simpa [o, table1Inputs_def] using hdim, ?_⟩
  have hndP : d.nondim.ndLamMin ≤ d.nondim.lamPlus := by
    simp only [d, DimParams.nondim_ndLamMin, DimParams.nondim_lamPlus, toDimParams_lamMin,
      toDimParams_lamSgPlus, toDimParams_lamGsPlus]
    exact div_le_div_of_nonneg_right hminP.le hlamP.le
  have hndM_gt : d.nondim.lamMinus < d.nondim.ndLamMin := by
    simp only [d, DimParams.nondim_ndLamMin, DimParams.nondim_lamMinus, toDimParams_lamMin,
      toDimParams_lamSgPlus, toDimParams_lamGsMinus, toDimParams_lamSgMinus]
    rw [div_lt_div_iff₀ hlamM hlamP]
    have hrel : lamM = (7 / 3 : ℝ) * lamP := by
      dsimp [lamM]; rw [impliedLamSgMinus_def]; simp [o, table1Inputs_def]; ring
    rw [hrel]; simp [o, table1Inputs_def]; linarith
  have hgP_eq : gPlusStar d.nondim linearCatastropheShape 1 =
      lamP / (1 / o.tauGPlusAvg + lamP) := by
    have h1 := gPlusStar_ell0 (p := d.nondim) hp.ell0_pos.ne' hφ.eval_one
    rw [DimParams.nondim_ell0] at h1; rw [h1, max_eq_right hndP, DimParams.nondim_lamPlus,
      toDimParams_lamGsPlus, toDimParams_lamSgPlus,
      one_div_one_add_div (one_div_pos.mpr ho.tauGPlusAvg_pos) hlamP]
  have hgM_lt : gMinusStar d.nondim linearCatastropheShape 1 <
      lamM / (1 / o.tauGMinusAvg + lamM) := by
    have h1 := gMinusStar_ell0 (p := d.nondim) hp.ell0_pos.ne' hφ.eval_one
    rw [DimParams.nondim_ell0] at h1
    rw [h1, max_eq_left hndM_gt.le,
      ← one_div_one_add_div (one_div_pos.mpr ho.tauGMinusAvg_pos) hlamM]
    have hlt' : 1 / o.tauGMinusAvg / lamM < d.nondim.ndLamMin := by
      simpa only [d, DimParams.nondim_lamMinus, toDimParams_lamGsMinus, toDimParams_lamSgMinus]
        using hndM_gt
    exact one_div_lt_one_div_of_lt
      (add_pos zero_lt_one (div_pos (one_div_pos.mpr ho.tauGMinusAvg_pos) hlamM)) (by linarith)
  rcases satisfies_C2 (o := o) ho with ⟨hrat_C2, _, _, _⟩
  have hden := (by linarith [impliedFHalf_pos ho, ho.freeTubulin_pos] :
    impliedFHalf o + o.Ttot - (o.N : ℝ) * o.LBar ≠ 0)
  have hmm_nd : (d.nondim.Tnd - d.nondim.N * 1) /
      (d.nondim.fHalf + d.nondim.Tnd - d.nondim.N * 1) = o.vgPlusAvg / o.vgPlusMax := by
    simp only [d, DimParams.nondim_Tnd, DimParams.nondim_N, DimParams.nondim_fHalf,
      toDimParams_Ttot, toDimParams_L0, toDimParams_N, toDimParams_Fhalf, hL0, mul_one]
    rw [← hrat_C2]; field_simp [ho.LBar_pos.ne', hden]
  have hp_bal : steadyBalancePlus d.nondim linearCatastropheShape 1 =
      (o.vgPlusAvg * gPlusStar d.nondim linearCatastropheShape 1 +
        o.vgMinusAvg * gMinusStar d.nondim linearCatastropheShape 1) / o.vsPlusAvg := by
    rw [steadyBalancePlus_def, hmm_nd, DimParams.nondim_vPlus, DimParams.nondim_vg,
      toDimParams_vgPlus, toDimParams_vsPlus, toDimParams_vgMinus]
    field_simp [ho.vgPlusMax_pos.ne', ho.vgMinusMax_pos.ne', ho.vsPlusAvg_pos.ne']
    linear_combination gMinusStar d.nondim linearCatastropheShape 1 *
      ((div_eq_div_iff ho.vgPlusMax_pos.ne' ho.vgMinusMax_pos.ne').mp ho.saturation_ratio_eq)
  have hα_eq : d.nondim.alpha = impliedAlpha o := toDimParams_nondim_alpha hL0 _ _ _
  have hLc : 0 < criticalLength o.vsPlusAvg lamP := criticalLength_pos ho.vsPlusAvg_pos hlamP
  have hm_bal : steadyBalanceMinus d.nondim linearCatastropheShape
        (weibullActiveMT d.nondim.alpha) 1 =
      ((o.vsPlusAvg * (1 - gPlusStar d.nondim linearCatastropheShape 1) +
          o.vsMinusAvg * (1 - gMinusStar d.nondim linearCatastropheShape 1)) *
        weibullActiveMT (impliedAlpha o) (o.LBar / criticalLength o.vsPlusAvg lamP)) /
        o.vsPlusAvg := by
    rw [steadyBalanceMinus_def, DimParams.nondim_vs, DimParams.nondim_ellCrit, toDimParams_vsPlus,
      toDimParams_vsMinus, toDimParams_Lcrit, toDimParams_L0, hα_eq, hL0,
      show (1 : ℝ) / (criticalLength o.vsPlusAvg lamP / o.LBar) =
        o.LBar / criticalLength o.vsPlusAvg lamP by field_simp [ho.LBar_pos.ne', hLc.ne']]
    field_simp [ho.vsPlusAvg_pos.ne', ho.vsMinusAvg_pos.ne']
  have hψ_pos := (isActiveMTProp_weibullActiveMT (impliedAlpha_pos ho)).pos
    (div_pos ho.LBar_pos hLc)
  have hbal_neg : steadyBalance d.nondim linearCatastropheShape
      (weibullActiveMT d.nondim.alpha) 1 < 0 := by
    have hf := flux_balance_at_LBar (o := o) ho hz (lamSgPlus := lamP) (Or.inl rfl)
    dsimp only at hf; rw [steadyBalance_def, hp_bal, hm_bal, hgP_eq]
    have hnum_lt : o.vgPlusAvg * (lamP / (1 / o.tauGPlusAvg + lamP)) +
          o.vgMinusAvg * gMinusStar d.nondim linearCatastropheShape 1 <
        (o.vsPlusAvg * (1 - lamP / (1 / o.tauGPlusAvg + lamP)) +
          o.vsMinusAvg * (1 - gMinusStar d.nondim linearCatastropheShape 1)) *
        weibullActiveMT (impliedAlpha o) (o.LBar / criticalLength o.vsPlusAvg lamP) := by
      have h1 : o.vgMinusAvg * gMinusStar d.nondim linearCatastropheShape 1 <
          o.vgMinusAvg * (lamM / (1 / o.tauGMinusAvg + lamM)) :=
        mul_lt_mul_of_pos_left hgM_lt ho.vgMinusAvg_pos
      have h2 : o.vsMinusAvg * (1 - lamM / (1 / o.tauGMinusAvg + lamM)) *
            weibullActiveMT (impliedAlpha o) (o.LBar / criticalLength o.vsPlusAvg lamP) <
          o.vsMinusAvg * (1 - gMinusStar d.nondim linearCatastropheShape 1) *
            weibullActiveMT (impliedAlpha o) (o.LBar / criticalLength o.vsPlusAvg lamP) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith) ho.vsMinusAvg_pos) hψ_pos
      linarith
    have := div_lt_div_of_pos_right hnum_lt ho.vsPlusAvg_pos
    linarith
  by_contra hge; push Not at hge
  have hss_mem := steadyStateLength_mem_Ioo hp hφ hψ
  have h1_mem : (1 : ℝ) ∈ Icc 0 (d.nondim.Tnd / d.nondim.N) := by
    have h := hp.ell0_lt_Tnd_div_N; rw [DimParams.nondim_ell0] at h; exact ⟨zero_le_one, h.le⟩
  have hss_Icc : steadyStateLength d.nondim linearCatastropheShape
      (weibullActiveMT d.nondim.alpha) ∈ Icc 0 (d.nondim.Tnd / d.nondim.N) :=
    ⟨hss_mem.1.le, hss_mem.2.le⟩
  have hle := (strictAntiOn_steadyBalance hp hφ hψ).antitoneOn h1_mem hss_Icc hge
  linarith [steadyBalance_steadyStateLength hp hφ hψ]

end Papers.arxiv_2310_13666
