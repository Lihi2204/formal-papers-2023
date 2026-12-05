module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Ruggeri, Shigeru Taniguchi, "Effect
   of the dynamic pressure on the shock structure and sub-shocks formation in a mixture of
   polyatomic gases", arXiv:2305.10802 (v1), https://arxiv.org/abs/2305.10802v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10802.Model
public import Papers.arxiv_2305_10802.Equilibrium
public import PaperLib.Analysis.CompressibleEuler.Entropy
public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rankine–Hugoniot Jump, Characteristic Mach Numbers, and Dimensionless Rescaling

Formalizes Sections 3 (`\label{sec:ShockStruct}`, lines 268–330), 4 (`\label{sezione4}`,
lines 334–371), and 5 (`\label{sec:Numerical}`, lines 539–554) of Ruggeri–Taniguchi
(`arXiv:2305.10802v1`).

## Main declarations

- `soundSpeed`, `machNumber`, `rhDensity`, `rhTemperature`, `rhVelocity`, `eqConsState`,
  `eqFlux`: Rankine–Hugoniot jump relations (`\eqref{eq:RH0}`–`\eqref{eq:RH1}`), bridge to
  `CompressibleEuler.normalShockDensityRatio` and `CompressibleEuler.normalShockPressureRatio`,
  and proofs `rh_satisfiesRankineHugoniot`, `rh_unique_of_satisfiesRankineHugoniot` using
  `MeasureTheory.SatisfiesRankineHugoniot`.
- `charVelOne`, `charVelTwo`, `eqCharVel`, `charVelOneEuler`, `charVelTwoEuler`, `m10`, `m20`,
  `m1I`, `m2I`, `m10E`, `m20E`, `m1IE`, `m2IE`, `postShockCharMach`: characteristic speeds
  (`\eqref{l1l2}`, `\eqref{ll}`, `\eqref{MMM}`), derivations `*_div_soundSpeed`, ordering
  results `m10_gt_one`, `m20_le_m10`, `m10E_lt_m10`, `m20E_lt_m20`, `m1I_gt_self`, and
  `exists_sonic_crossing_of_continuous`.
- `dimlessRho`, `dimlessVel`, `dimlessTemp`, `dimlessDynP`, `dimlessPhi`, `dimlessX`,
  `dimlessT`, `dimlessTau`, `dimlessPsi`, `dimlessTheta`, `dimlessKappa`, `dimlessPhiCoeff`,
  `dimless_stability_iff`: Section 5 dimensionless rescaling and stability equivalence.

## Source correspondence

- `arXiv_shock_binary_ET6.tex` (`arXiv:2305.10802v1`):
  - Section 3 (`\label{sec:ShockStruct}`, `\eqref{eq:RH0}`–`\eqref{eq:RH1}`, lines 268–329):
    `soundSpeed` through `rh_unique_of_satisfiesRankineHugoniot`.
  - Section 4 (`\eqref{l1l2}`, `\eqref{ll}`, `\eqref{MMM}`, lines 334–371): `charVelOne` through
    `m1IE_gt_self_of_one_lt`.
  - Section 5 (lines 539–554): `dimlessRho` through `dimless_stability_iff`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_10802

section ShockJump

/-- Equilibrium sound speed $a = \sqrt{\gamma \frac{k_B}{m} T}$. -/
def soundSpeed (kB m γ T : ℝ) : ℝ := Real.sqrt (γ * (kB / m) * T)
/-- Defining equation of `soundSpeed`. -/
theorem soundSpeed_def (kB m γ T : ℝ) :
    soundSpeed kB m γ T = Real.sqrt (γ * (kB / m) * T) := by rfl

/-- Positivity of `soundSpeed` under positive physical parameters. -/
theorem soundSpeed_pos {kB m γ T : ℝ} (hkB : 0 < kB) (hm : 0 < m) (hγ : 0 < γ) (hT : 0 < T) :
    0 < soundSpeed kB m γ T := by rw [soundSpeed_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- Square of the equilibrium sound speed: $a^2 = \gamma \frac{k_B}{m} T$. -/
theorem soundSpeed_sq {kB m γ T : ℝ} (hkB : 0 ≤ kB) (hm : 0 ≤ m) (hγ : 0 ≤ γ) (hT : 0 ≤ T) :
    soundSpeed kB m γ T ^ 2 = γ * (kB / m) * T := by
  rw [soundSpeed_def]; exact Real.sq_sqrt (by positivity)

/-- Acoustic identity $\rho a^2 = \gamma p$ for a polytropic equilibrium state. -/
theorem mul_soundSpeed_sq {kB m γ ρ T : ℝ} (hkB : 0 ≤ kB) (hm : 0 ≤ m) (hγ : 0 ≤ γ)
    (hT : 0 ≤ T) : ρ * soundSpeed kB m γ T ^ 2 = γ * speciesPressure kB m ρ T := by
  rw [soundSpeed_sq hkB hm hγ hT, speciesPressure_def]; ring

/-- Shock Mach number $M_0 = \frac{s - v_0}{a_0}$ relative to the unperturbed state. -/
def machNumber (s v₀ a₀ : ℝ) : ℝ := (s - v₀) / a₀
/-- Defining equation of `machNumber`. -/
theorem machNumber_def (s v₀ a₀ : ℝ) : machNumber s v₀ a₀ = (s - v₀) / a₀ := by rfl

/-- When the unperturbed fluid is at rest ($v_0 = 0$), $M_0 = s / a_0$. -/
@[simp, grind =]
theorem machNumber_zero (s a₀ : ℝ) :
    machNumber s 0 a₀ = s / a₀ := by rw [machNumber_def, sub_zero]

/-- Downstream Rankine–Hugoniot density `\eqref{eq:RH1}`. -/
def rhDensity (γ₀ ρ₀ M₀ : ℝ) : ℝ := ((γ₀ + 1) * M₀ ^ 2) / (2 + (γ₀ - 1) * M₀ ^ 2) * ρ₀
/-- Defining equation of `rhDensity`. -/
theorem rhDensity_def (γ₀ ρ₀ M₀ : ℝ) :
    rhDensity γ₀ ρ₀ M₀ = ((γ₀ + 1) * M₀ ^ 2) / (2 + (γ₀ - 1) * M₀ ^ 2) * ρ₀ := by rfl

/-- Positivity of `rhDensity` for $\gamma_0 > 1$, $\rho_0 > 0$, and $M_0 > 0$. -/
theorem rhDensity_pos {γ₀ ρ₀ M₀ : ℝ} (hγ₀ : 1 < γ₀) (hρ₀ : 0 < ρ₀) (hM₀ : 0 < M₀) :
    0 < rhDensity γ₀ ρ₀ M₀ := by rw [rhDensity_def]; have := sub_pos.mpr hγ₀; positivity

/-- Identification of `rhDensity` with `CompressibleEuler.normalShockDensityRatio`. -/
theorem rhDensity_eq_normalShockDensityRatio (γ₀ ρ₀ M₀ : ℝ) :
    rhDensity γ₀ ρ₀ M₀ = CompressibleEuler.normalShockDensityRatio γ₀ M₀ * ρ₀ := by
  rw [rhDensity_def, CompressibleEuler.normalShockDensityRatio_def]; ring_nf

/-- Downstream Rankine–Hugoniot temperature `\eqref{eq:RH1}`. -/
def rhTemperature (γ₀ T₀ M₀ : ℝ) : ℝ :=
  ((2 + (γ₀ - 1) * M₀ ^ 2) * (1 + γ₀ * (2 * M₀ ^ 2 - 1))) / ((γ₀ + 1) ^ 2 * M₀ ^ 2) * T₀
/-- Defining equation of `rhTemperature`. -/
theorem rhTemperature_def (γ₀ T₀ M₀ : ℝ) :
    rhTemperature γ₀ T₀ M₀ = ((2 + (γ₀ - 1) * M₀ ^ 2) * (1 + γ₀ * (2 * M₀ ^ 2 - 1))) /
      ((γ₀ + 1) ^ 2 * M₀ ^ 2) * T₀ := by rfl

/-- Positivity of `rhTemperature` for $\gamma_0 > 1$, $T_0 > 0$, and $M_0 \ge 1$. -/
theorem rhTemperature_pos {γ₀ T₀ M₀ : ℝ} (hγ₀ : 1 < γ₀) (hT₀ : 0 < T₀) (hM₀ : 1 ≤ M₀) :
    0 < rhTemperature γ₀ T₀ M₀ := by
  rw [rhTemperature_def]; have := sub_pos.mpr hγ₀
  have := (by nlinarith [sq_nonneg (M₀ - 1)] : 0 < 1 + γ₀ * (2 * M₀ ^ 2 - 1)); positivity

/-- Downstream equilibrium pressure satisfies `CompressibleEuler.normalShockPressureRatio`. -/
theorem rhPressure_eq_normalShockPressureRatio {kB m₀ γ₀ ρ₀ T₀ M₀ : ℝ}
    (hγ₀ : 1 < γ₀) (hM₀ : 0 < M₀) :
    speciesPressure kB m₀ (rhDensity γ₀ ρ₀ M₀) (rhTemperature γ₀ T₀ M₀) =
      CompressibleEuler.normalShockPressureRatio γ₀ M₀ * speciesPressure kB m₀ ρ₀ T₀ := by
  rw [speciesPressure_def, speciesPressure_def, rhDensity_def, rhTemperature_def,
    CompressibleEuler.normalShockPressureRatio_def]; have : 0 < γ₀ - 1 := sub_pos.mpr hγ₀
  field_simp [(by positivity : 2 + (γ₀ - 1) * M₀ ^ 2 ≠ 0), (by linarith : γ₀ + 1 ≠ 0), hM₀.ne']
  ring

/-- Downstream Rankine–Hugoniot velocity `\eqref{eq:RH1}`. -/
def rhVelocity (γ₀ M₀ a₀ : ℝ) : ℝ := 2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) * a₀
/-- Defining equation of `rhVelocity`. -/
theorem rhVelocity_def (γ₀ M₀ a₀ : ℝ) :
    rhVelocity γ₀ M₀ a₀ = 2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) * a₀ := by rfl

/-- Positivity of `rhVelocity` for $\gamma_0 > 1$, $M_0 > 1$, and $a_0 > 0$. -/
theorem rhVelocity_pos {γ₀ M₀ a₀ : ℝ} (hγ₀ : 1 < γ₀) (hM₀ : 1 < M₀) (ha₀ : 0 < a₀) :
    0 < rhVelocity γ₀ M₀ a₀ := by
  rw [rhVelocity_def]; exact mul_pos (div_pos (by nlinarith) (by nlinarith)) ha₀

/-- At sonic Mach number $M_0 = 1$, the downstream velocity vanishes. -/
@[simp, grind =]
theorem rhVelocity_one (γ₀ a₀ : ℝ) : rhVelocity γ₀ 1 a₀ = 0 := by rw [rhVelocity_def]; norm_num

/-- Conserved state vector $(\rho, \rho v, \frac{1}{2}\rho v^2 + \rho \varepsilon_{\mathrm{int}}
^{(\mathrm{eq})}, \rho_1) \in \mathbb{R}^4$ of `\eqref{subsystem:finale}`. -/
def eqConsState (kB m₁ m₂ γ₁ γ₂ ρ v T ρ₁ : ℝ) : Fin 4 → ℝ := fun i ↦ match i with
  | 0 => ρ | 1 => ρ * v | 3 => ρ₁
  | 2 => (1 / 2 : ℝ) * ρ * v ^ 2 +
      ρ * speciesInternalEnergy kB (avgMass m₁ m₂ (ρ₁ / ρ)) (avgGamma m₁ m₂ γ₁ γ₂ (ρ₁ / ρ)) T
/-- Defining equation of `eqConsState`. -/
theorem eqConsState_def (kB m₁ m₂ γ₁ γ₂ ρ v T ρ₁ : ℝ) :
    eqConsState kB m₁ m₂ γ₁ γ₂ ρ v T ρ₁ = fun i ↦ match i with
      | 0 => ρ | 1 => ρ * v | 3 => ρ₁
      | 2 => (1 / 2 : ℝ) * ρ * v ^ 2 + ρ * speciesInternalEnergy kB
          (avgMass m₁ m₂ (ρ₁ / ρ)) (avgGamma m₁ m₂ γ₁ γ₂ (ρ₁ / ρ)) T := by rfl
/-- Componentwise evaluation of `eqConsState`. -/
@[simp, grind =]
theorem eqConsState_apply (kB m₁ m₂ γ₁ γ₂ ρ v T ρ₁ : ℝ) (i : Fin 4) :
    eqConsState kB m₁ m₂ γ₁ γ₂ ρ v T ρ₁ i = match i with
      | 0 => ρ | 1 => ρ * v | 3 => ρ₁
      | 2 => (1 / 2 : ℝ) * ρ * v ^ 2 + ρ * speciesInternalEnergy kB
          (avgMass m₁ m₂ (ρ₁ / ρ)) (avgGamma m₁ m₂ γ₁ γ₂ (ρ₁ / ρ)) T := by rfl

/-- Conservative flux vector $F(U)$ of `\eqref{subsystem:finale}` with
$p^{(\mathrm{eq})} = (\gamma(\rho_1/\rho) - 1)(U_2 - U_1^2 / (2 U_0))$. -/
def eqFlux (m₁ m₂ γ₁ γ₂ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p := (avgGamma m₁ m₂ γ₁ γ₂ (U 3 / U 0) - 1) * (U 2 - U 1 ^ 2 / (2 * U 0))
  fun i ↦ match i with
    | 0 => U 1 | 1 => U 1 ^ 2 / U 0 + p | 2 => (U 2 + p) * (U 1 / U 0) | 3 => U 3 * (U 1 / U 0)
/-- Defining equation of `eqFlux`. -/
theorem eqFlux_def (m₁ m₂ γ₁ γ₂ : ℝ) (U : Fin 4 → ℝ) : eqFlux m₁ m₂ γ₁ γ₂ U =
    let p := (avgGamma m₁ m₂ γ₁ γ₂ (U 3 / U 0) - 1) * (U 2 - U 1 ^ 2 / (2 * U 0))
    fun i ↦ match i with | 0 => U 1 | 1 => U 1 ^ 2 / U 0 + p
                         | 2 => (U 2 + p) * (U 1 / U 0) | 3 => U 3 * (U 1 / U 0) := by rfl
/-- Componentwise evaluation of `eqFlux`. -/
@[simp, grind =]
theorem eqFlux_apply (m₁ m₂ γ₁ γ₂ : ℝ) (U : Fin 4 → ℝ) (i : Fin 4) : eqFlux m₁ m₂ γ₁ γ₂ U i =
    let p := (avgGamma m₁ m₂ γ₁ γ₂ (U 3 / U 0) - 1) * (U 2 - U 1 ^ 2 / (2 * U 0))
    match i with | 0 => U 1 | 1 => U 1 ^ 2 / U 0 + p
                 | 2 => (U 2 + p) * (U 1 / U 0) | 3 => U 3 * (U 1 / U 0) := by rfl

private theorem eqConsState_two_eq {kB m₁ m₂ γ₁ γ₂ ρ v T c : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hρ : ρ ≠ 0) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    eqConsState kB m₁ m₂ γ₁ γ₂ ρ v T (c * ρ) 2 = (1 / 2 : ℝ) * ρ * v ^ 2 +
      speciesPressure kB (avgMass m₁ m₂ c) ρ T / (avgGamma m₁ m₂ γ₁ γ₂ c - 1) := by
  rw [eqConsState_apply, mul_div_cancel_right₀ c hρ, mul_speciesInternalEnergy_eq
    (avgMass_pos hm₁ hm₂ hc₀ hc₁).ne' (avgGamma_gt_one hm₁ hm₂ hγ₁ hγ₂ hc₀ hc₁).ne']

private theorem eqFlux_eqConsState_apply {kB m₁ m₂ γ₁ γ₂ ρ v T c : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hρ : ρ ≠ 0) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    let m₀ := avgMass m₁ m₂ c; let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c
    let p := speciesPressure kB m₀ ρ T; let U := eqConsState kB m₁ m₂ γ₁ γ₂ ρ v T (c * ρ)
    eqFlux m₁ m₂ γ₁ γ₂ U 0 = ρ * v ∧ eqFlux m₁ m₂ γ₁ γ₂ U 1 = ρ * v ^ 2 + p ∧
      eqFlux m₁ m₂ γ₁ γ₂ U 2 = ((1 / 2 : ℝ) * ρ * v ^ 2 + p / (γ₀ - 1) + p) * v ∧
      eqFlux m₁ m₂ γ₁ γ₂ U 3 = (c * ρ) * v := by
  set U := eqConsState kB m₁ m₂ γ₁ γ₂ ρ v T (c * ρ)
  have hv : (ρ * v) / ρ = v := mul_div_cancel_left₀ v hρ
  have hγ₀ := (sub_pos.mpr (avgGamma_gt_one hm₁ hm₂ hγ₁ hγ₂ hc₀ hc₁)).ne'
  have hU2 : U 2 = (1 / 2 : ℝ) * ρ * v ^ 2 + speciesPressure kB (avgMass m₁ m₂ c) ρ T /
      (avgGamma m₁ m₂ γ₁ γ₂ c - 1) := eqConsState_two_eq hm₁ hm₂ hγ₁ hγ₂ hρ hc₀ hc₁
  have hp : (avgGamma m₁ m₂ γ₁ γ₂ (U 3 / U 0) - 1) * (U 2 - U 1 ^ 2 / (2 * U 0)) =
      speciesPressure kB (avgMass m₁ m₂ c) ρ T := by
    change (avgGamma m₁ m₂ γ₁ γ₂ (c * ρ / ρ) - 1) * (U 2 - (ρ * v) ^ 2 / (2 * ρ)) = _
    rw [mul_div_cancel_right₀ c hρ, hU2]; field_simp [hρ, hγ₀]; ring
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change U 1 ^ 2 / U 0 + _ = _; rw [hp]; change (ρ * v) ^ 2 / ρ + _ = _; field_simp [hρ]
  · change (U 2 + _) * (U 1 / U 0) = _; rw [hp, hU2]; change _ * (ρ * v / ρ) = _; rw [hv]
  · change U 3 * (U 1 / U 0) = _; change c * ρ * (ρ * v / ρ) = _; rw [hv]

/-- The Rankine–Hugoniot formulas `\eqref{eq:RH0}`–`\eqref{eq:RH1}` satisfy
`MeasureTheory.SatisfiesRankineHugoniot` for `eqFlux` at shock speed $s = M_0 a_0$ ($M_0 > 0$). -/
theorem rh_satisfiesRankineHugoniot {kB m₁ m₂ γ₁ γ₂ ρ₀ T₀ c₀ M₀ : ℝ}
    (hkB : 0 < kB) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hρ₀ : 0 < ρ₀) (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 0 < M₀) :
    let m₀ := avgMass m₁ m₂ c₀; let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀
    let a₀ := soundSpeed kB m₀ γ₀ T₀; let u₀ := eqConsState kB m₁ m₂ γ₁ γ₂ ρ₀ 0 T₀ (c₀ * ρ₀)
    let ρI := rhDensity γ₀ ρ₀ M₀; let vI := rhVelocity γ₀ M₀ a₀; let TI := rhTemperature γ₀ T₀ M₀
    let uI := eqConsState kB m₁ m₂ γ₁ γ₂ ρI vI TI (c₀ * ρI)
    MeasureTheory.SatisfiesRankineHugoniot (eqFlux m₁ m₂ γ₁ γ₂) (M₀ * a₀) u₀ uI := by
  dsimp only; set m₀ := avgMass m₁ m₂ c₀; set γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀
  set a₀ := soundSpeed kB m₀ γ₀ T₀; set ρI := rhDensity γ₀ ρ₀ M₀
  set vI := rhVelocity γ₀ M₀ a₀; set TI := rhTemperature γ₀ T₀ M₀
  have hm₀ : 0 < m₀ := avgMass_pos hm₁ hm₂ hc₀ hc₁
  have hγ₀ : 1 < γ₀ := avgGamma_gt_one hm₁ hm₂ hγ₁ hγ₂ hc₀ hc₁
  have hγ1 : 0 < γ₀ - 1 := sub_pos.mpr hγ₀; have hρI := rhDensity_pos hγ₀ hρ₀ hM₀
  have hγne := (by linarith : γ₀ ≠ 0); have hγp := (by linarith : γ₀ + 1 ≠ 0)
  have hmul : kB / m₀ * ρ₀ * T₀ = ρ₀ * a₀ ^ 2 / γ₀ := by
    dsimp only [a₀]; rw [soundSpeed_sq hkB.le hm₀.le (zero_lt_one.trans hγ₀).le hT₀.le]
    field_simp [hm₀.ne', hγne]
  have hF0 := @eqFlux_eqConsState_apply kB m₁ m₂ γ₁ γ₂ ρ₀ 0 T₀ c₀ hm₁ hm₂ hγ₁ hγ₂ hρ₀.ne' hc₀ hc₁
  have hFI := @eqFlux_eqConsState_apply kB m₁ m₂ γ₁ γ₂ ρI vI TI c₀ hm₁ hm₂ hγ₁ hγ₂ hρI.ne' hc₀ hc₁
  have hpI := rhPressure_eq_normalShockPressureRatio (kB := kB) (m₀ := m₀) (ρ₀ := ρ₀) (T₀ := T₀)
    hγ₀ hM₀
  have hmass : ρI * vI = M₀ * a₀ * (ρI - ρ₀) := by
    dsimp only [ρI, vI]; rw [rhDensity_def, rhVelocity_def]; field_simp [hγp, hM₀.ne']; ring
  rw [MeasureTheory.satisfiesRankineHugoniot_iff]; ext i
  dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; fin_cases i
  · change eqFlux m₁ m₂ γ₁ γ₂ _ 0 - eqFlux m₁ m₂ γ₁ γ₂ _ 0 = _
    rw [hF0.1, hFI.1]; change ρI * vI - ρ₀ * 0 = M₀ * a₀ * (ρI - ρ₀); linarith [hmass]
  · change eqFlux m₁ m₂ γ₁ γ₂ _ 1 - eqFlux m₁ m₂ γ₁ γ₂ _ 1 = _
    rw [hF0.2.1, hFI.2.1, hpI, CompressibleEuler.normalShockPressureRatio_def,
      speciesPressure_def]
    change ρI * vI ^ 2 + _ - (ρ₀ * 0 ^ 2 + _) = M₀ * a₀ * (ρI * vI - ρ₀ * 0)
    dsimp only [ρI, vI]; rw [rhDensity_def, rhVelocity_def, hmul]
    field_simp [hγp, hM₀.ne', hγne]; ring
  · change eqFlux m₁ m₂ γ₁ γ₂ _ 2 - eqFlux m₁ m₂ γ₁ γ₂ _ 2 = _; rw [hF0.2.2.1, hFI.2.2.1]
    change _ - _ = M₀ * a₀ * (eqConsState _ _ _ _ _ _ _ _ _ 2 - eqConsState _ _ _ _ _ _ _ _ _ 2)
    rw [eqConsState_two_eq hm₁ hm₂ hγ₁ hγ₂ hρ₀.ne' hc₀ hc₁, eqConsState_two_eq hm₁ hm₂ hγ₁ hγ₂
      hρI.ne' hc₀ hc₁, hpI, CompressibleEuler.normalShockPressureRatio_def, speciesPressure_def]
    dsimp only [ρI, vI]; rw [rhDensity_def, rhVelocity_def, hmul]
    field_simp [(show avgGamma m₁ m₂ γ₁ γ₂ c₀ - 1 ≠ 0 from hγ1.ne'), hγp, hM₀.ne', hγne]; ring
  · change eqFlux m₁ m₂ γ₁ γ₂ _ 3 - eqFlux m₁ m₂ γ₁ γ₂ _ 3 = _
    rw [hF0.2.2.2, hFI.2.2.2]; change c₀ * ρI * vI - c₀ * ρ₀ * 0 = M₀ * a₀ * (c₀ * ρI - c₀ * ρ₀)
    linear_combination c₀ * hmass

/-- Uniqueness of the nontrivial Rankine–Hugoniot jump from the unperturbed equilibrium state
`\eqref{eq:RH0}`: any distinct equilibrium state with $\rho > 0$ satisfying
`SatisfiesRankineHugoniot` at speed $s = M_0 a_0$ ($M_0 > 0$) coincides with `\eqref{eq:RH1}`. -/
theorem rh_unique_of_satisfiesRankineHugoniot {kB m₁ m₂ γ₁ γ₂ ρ₀ T₀ c₀ M₀ ρ v T ρ₁ : ℝ}
    (hkB : 0 < kB) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hρ₀ : 0 < ρ₀) (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 0 < M₀) (hρ : 0 < ρ)
    (hne : eqConsState kB m₁ m₂ γ₁ γ₂ ρ v T ρ₁ ≠ eqConsState kB m₁ m₂ γ₁ γ₂ ρ₀ 0 T₀ (c₀ * ρ₀))
    (hrh : MeasureTheory.SatisfiesRankineHugoniot (eqFlux m₁ m₂ γ₁ γ₂)
      (M₀ * soundSpeed kB (avgMass m₁ m₂ c₀) (avgGamma m₁ m₂ γ₁ γ₂ c₀) T₀)
      (eqConsState kB m₁ m₂ γ₁ γ₂ ρ₀ 0 T₀ (c₀ * ρ₀))
      (eqConsState kB m₁ m₂ γ₁ γ₂ ρ v T ρ₁)) :
    let m₀ := avgMass m₁ m₂ c₀; let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀
    let a₀ := soundSpeed kB m₀ γ₀ T₀
    ρ = rhDensity γ₀ ρ₀ M₀ ∧ v = rhVelocity γ₀ M₀ a₀ ∧ T = rhTemperature γ₀ T₀ M₀ ∧
      ρ₁ = c₀ * rhDensity γ₀ ρ₀ M₀ := by
  dsimp only; set m₀ := avgMass m₁ m₂ c₀; set γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀
  set a₀ := soundSpeed kB m₀ γ₀ T₀; set s := M₀ * a₀; set p := speciesPressure kB m₀ ρ T
  set p₀ := speciesPressure kB m₀ ρ₀ T₀
  have hm₀ : 0 < m₀ := avgMass_pos hm₁ hm₂ hc₀ hc₁
  have hγ₀ : 1 < γ₀ := avgGamma_gt_one hm₁ hm₂ hγ₁ hγ₂ hc₀ hc₁
  have ha₀ : 0 < a₀ := soundSpeed_pos hkB hm₀ (zero_lt_one.trans hγ₀) hT₀
  have hs := mul_pos hM₀ ha₀; have hγ1 : 0 < γ₀ - 1 := sub_pos.mpr hγ₀
  have hγ₀p : γ₀ + 1 ≠ 0 := by linarith
  have hrh' := fun i ↦ congrFun (MeasureTheory.satisfiesRankineHugoniot_iff.mp hrh) i
  dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hrh'
  have heq0 : ρ * v = s * (ρ - ρ₀) := by
    have h0 := hrh' 0; change ρ * v - ρ₀ * 0 = s * (ρ - ρ₀) at h0; linarith
  have heq3 : ρ₁ * v = s * (ρ₁ - c₀ * ρ₀) := by
    have h3 := hrh' 3; change ρ₁ * (ρ * v / ρ) - c₀ * ρ₀ * (ρ₀ * 0 / ρ₀) = _ at h3
    rw [mul_div_cancel_left₀ v hρ.ne'] at h3; simpa using h3
  have hρ₁ : ρ₁ = c₀ * ρ := (sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination ρ * heq3 - ρ₁ * heq0 : s * ρ₀ * (c₀ * ρ - ρ₁) = 0)).resolve_left
    (mul_ne_zero hs.ne' hρ₀.ne'))).symm
  have hF0 := @eqFlux_eqConsState_apply kB m₁ m₂ γ₁ γ₂ ρ₀ 0 T₀ c₀ hm₁ hm₂ hγ₁ hγ₂ hρ₀.ne' hc₀ hc₁
  have hF := @eqFlux_eqConsState_apply kB m₁ m₂ γ₁ γ₂ ρ v T c₀ hm₁ hm₂ hγ₁ hγ₂ hρ.ne' hc₀ hc₁
  have heq1 : ρ * v ^ 2 + p - p₀ = s * (ρ * v) := by
    have h1 := hrh' 1; rw [hρ₁, hF.2.1, hF0.2.1] at h1
    change ρ * v ^ 2 + p - (ρ₀ * 0 ^ 2 + p₀) = s * (ρ * v - ρ₀ * 0) at h1; linarith
  have heq2 : ((1 / 2 : ℝ) * ρ * v ^ 2 + p / (γ₀ - 1) + p) * v =
      s * ((1 / 2 : ℝ) * ρ * v ^ 2 + p / (γ₀ - 1) - p₀ / (γ₀ - 1)) := by
    have h2 := hrh' 2; rw [hρ₁, hF.2.2.1, hF0.2.2.1, eqConsState_two_eq hm₁ hm₂ hγ₁ hγ₂
      hρ.ne' hc₀ hc₁, eqConsState_two_eq hm₁ hm₂ hγ₁ hγ₂ hρ₀.ne' hc₀ hc₁] at h2
    simpa [mul_zero, zero_pow, sub_zero, zero_add] using h2
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, mul_zero] at heq0
    have hρ_eq := sub_eq_zero.mp ((mul_eq_zero.mp heq0.symm).resolve_left hs.ne')
    have hp_eq : p = p₀ := by rw [hv0] at heq1; linarith
    dsimp only [p, p₀] at hp_eq; rw [speciesPressure_def, speciesPressure_def, hρ_eq] at hp_eq
    exact hne (by rw [hρ_eq, hv0, mul_left_cancel₀ (mul_ne_zero (div_ne_zero hkB.ne' hm₀.ne')
      hρ₀.ne') hp_eq, hρ₁, hρ_eq])
  have hρsv : ρ * (s - v) = s * ρ₀ := by linarith
  have hp_eq : p = p₀ + s * ρ₀ * v := by linear_combination heq1 + v * hρsv
  have hv_lin : (γ₀ + 1) / 2 * s * ρ₀ * v + γ₀ * p₀ - s ^ 2 * ρ₀ = 0 := by
    have hid : ((γ₀ - 1) / 2) * v ^ 2 * (ρ * v - s * ρ) + γ₀ * p * v - s * (p - p₀) = (γ₀ - 1) *
        (((1 / 2 : ℝ) * ρ * v ^ 2 + p / (γ₀ - 1) + p) * v - s * ((1 / 2 : ℝ) * ρ * v ^ 2 +
          p / (γ₀ - 1) - p₀ / (γ₀ - 1))) := by field_simp [hγ1.ne']; ring
    rw [sub_eq_zero.mpr heq2, mul_zero, show ρ * v - s * ρ = -(s * ρ₀) by linarith, hp_eq] at hid
    exact (mul_eq_zero.mp (by linarith)).resolve_left hv_ne
  have hγp0 : γ₀ * p₀ = ρ₀ * a₀ ^ 2 := by
    dsimp only [p₀, a₀]; rw [← mul_soundSpeed_sq hkB.le hm₀.le (zero_lt_one.trans hγ₀).le hT₀.le]
  have hs_eq : s = M₀ * a₀ := rfl
  have hv_sol : v = rhVelocity γ₀ M₀ a₀ := mul_left_cancel₀
    (by positivity : (γ₀ + 1) / 2 * (M₀ * a₀) * ρ₀ ≠ 0) (by
      rw [hγp0, hs_eq] at hv_lin
      rw [show (γ₀ + 1) / 2 * (M₀ * a₀) * ρ₀ * v = ρ₀ * a₀ ^ 2 * (M₀ ^ 2 - 1) by linarith,
        rhVelocity_def]; field_simp [hγ₀p, hM₀.ne'])
  have hρ_sol : ρ = rhDensity γ₀ ρ₀ M₀ := by
    have hsv : s - v = (2 + (γ₀ - 1) * M₀ ^ 2) / ((γ₀ + 1) * M₀) * a₀ := by
      rw [hs_eq, hv_sol, rhVelocity_def]; field_simp [hγ₀p, hM₀.ne']; ring
    exact mul_right_cancel₀ (b := s - v) (by rw [hsv]; positivity)
      (by rw [hρsv, hs_eq, hsv, rhDensity_def]; field_simp [hγ₀p, hM₀.ne'])
  have hp_rh : p = speciesPressure kB m₀ (rhDensity γ₀ ρ₀ M₀) (rhTemperature γ₀ T₀ M₀) := by
    rw [rhPressure_eq_normalShockPressureRatio hγ₀ hM₀, hp_eq, hs_eq, hv_sol, rhVelocity_def,
      CompressibleEuler.normalShockPressureRatio_def, show M₀ * a₀ * ρ₀ * (2 * (M₀ ^ 2 - 1) /
        ((γ₀ + 1) * M₀) * a₀) = 2 * (M₀ ^ 2 - 1) / (γ₀ + 1) * (ρ₀ * a₀ ^ 2) by
      field_simp [hγ₀p, hM₀.ne'], ← hγp0]; field_simp [hγ₀p]; ring
  dsimp only [p] at hp_rh; rw [hρ_sol, speciesPressure_def, speciesPressure_def] at hp_rh
  exact ⟨hρ_sol, hv_sol, mul_left_cancel₀ (mul_ne_zero (div_ne_zero hkB.ne' hm₀.ne')
    (rhDensity_pos hγ₀ hρ₀ hM₀).ne') hp_rh, by rw [hρ₁, hρ_sol]⟩

end ShockJump

section CharacteristicVelocities

/-- Equilibrium characteristic velocity of constituent 1 (`\eqref{l1l2}`). -/
def charVelOne (kB m₁ v T : ℝ) : ℝ := v + Real.sqrt ((5 / 3 : ℝ) * (kB / m₁) * T)
/-- Defining equation of `charVelOne`. -/
theorem charVelOne_def (kB m₁ v T : ℝ) :
    charVelOne kB m₁ v T = v + Real.sqrt ((5 / 3 : ℝ) * (kB / m₁) * T) := by rfl

/-- Equilibrium characteristic velocity of constituent 2 (`\eqref{l1l2}`). -/
def charVelTwo (kB m₂ v T : ℝ) : ℝ := v + Real.sqrt ((5 / 3 : ℝ) * (kB / m₂) * T)
/-- Defining equation of `charVelTwo`. -/
theorem charVelTwo_def (kB m₂ v T : ℝ) :
    charVelTwo kB m₂ v T = v + Real.sqrt ((5 / 3 : ℝ) * (kB / m₂) * T) := by rfl

/-- Equilibrium subsystem characteristic velocity `\eqref{ll}`. -/
def eqCharVel (kB m γ v T : ℝ) : ℝ := v + Real.sqrt (γ * (kB / m) * T)
/-- Defining equation of `eqCharVel`. -/
theorem eqCharVel_def (kB m γ v T : ℝ) :
    eqCharVel kB m γ v T = v + Real.sqrt (γ * (kB / m) * T) := by rfl

/-- At $v = 0$, the equilibrium subsystem characteristic velocity equals `soundSpeed`. -/
@[simp, grind =]
theorem eqCharVel_zero_eq_soundSpeed (kB m γ T : ℝ) :
    eqCharVel kB m γ 0 T = soundSpeed kB m γ T := by rw [eqCharVel_def, soundSpeed_def, zero_add]

/-- Eulerian equilibrium characteristic velocity of constituent 1. -/
def charVelOneEuler (kB m₁ γ₁ v T : ℝ) : ℝ := v + Real.sqrt (γ₁ * (kB / m₁) * T)
/-- Defining equation of `charVelOneEuler`. -/
theorem charVelOneEuler_def (kB m₁ γ₁ v T : ℝ) :
    charVelOneEuler kB m₁ γ₁ v T = v + Real.sqrt (γ₁ * (kB / m₁) * T) := by rfl

/-- Eulerian equilibrium characteristic velocity of constituent 2. -/
def charVelTwoEuler (kB m₂ γ₂ v T : ℝ) : ℝ := v + Real.sqrt (γ₂ * (kB / m₂) * T)
/-- Defining equation of `charVelTwoEuler`. -/
theorem charVelTwoEuler_def (kB m₂ γ₂ v T : ℝ) :
    charVelTwoEuler kB m₂ γ₂ v T = v + Real.sqrt (γ₂ * (kB / m₂) * T) := by rfl

/-- Dimensionless unperturbed characteristic speed $M_{10}$ (`\eqref{MMM}`). -/
def m10 (μ γ₀ c₀ : ℝ) : ℝ := Real.sqrt (5 / (3 * γ₀ * (c₀ + (1 - c₀) * μ)))
/-- Defining equation of `m10`. -/
theorem m10_def (μ γ₀ c₀ : ℝ) :
    m10 μ γ₀ c₀ = Real.sqrt (5 / (3 * γ₀ * (c₀ + (1 - c₀) * μ))) := by rfl

/-- Dimensionless unperturbed characteristic speed $M_{20}$ (`\eqref{MMM}`). -/
def m20 (μ γ₀ c₀ : ℝ) : ℝ := Real.sqrt (5 * μ / (3 * γ₀ * (c₀ + (1 - c₀) * μ)))
/-- Defining equation of `m20`. -/
theorem m20_def (μ γ₀ c₀ : ℝ) :
    m20 μ γ₀ c₀ = Real.sqrt (5 * μ / (3 * γ₀ * (c₀ + (1 - c₀) * μ))) := by rfl

/-- Dimensionless post-shock characteristic speed $M_{1\mathrm{I}}$ (`\eqref{MMM}`). -/
def m1I (μ γ₀ c₀ M₀ : ℝ) : ℝ :=
  2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) + Real.sqrt (5 * (2 + (γ₀ - 1) * M₀ ^ 2) *
    (1 + γ₀ * (2 * M₀ ^ 2 - 1)) / (3 * γ₀ * (γ₀ + 1) ^ 2 * M₀ ^ 2 * (c₀ + (1 - c₀) * μ)))
/-- Defining equation of `m1I`. -/
theorem m1I_def (μ γ₀ c₀ M₀ : ℝ) : m1I μ γ₀ c₀ M₀ = 2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) +
    Real.sqrt (5 * (2 + (γ₀ - 1) * M₀ ^ 2) * (1 + γ₀ * (2 * M₀ ^ 2 - 1)) /
      (3 * γ₀ * (γ₀ + 1) ^ 2 * M₀ ^ 2 * (c₀ + (1 - c₀) * μ))) := by rfl

/-- Dimensionless post-shock characteristic speed $M_{2\mathrm{I}}$ (`\eqref{MMM}`). -/
def m2I (μ γ₀ c₀ M₀ : ℝ) : ℝ :=
  2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) + Real.sqrt (5 * μ * (2 + (γ₀ - 1) * M₀ ^ 2) *
    (1 + γ₀ * (2 * M₀ ^ 2 - 1)) / (3 * γ₀ * (γ₀ + 1) ^ 2 * M₀ ^ 2 * (c₀ + (1 - c₀) * μ)))
/-- Defining equation of `m2I`. -/
theorem m2I_def (μ γ₀ c₀ M₀ : ℝ) : m2I μ γ₀ c₀ M₀ = 2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) +
    Real.sqrt (5 * μ * (2 + (γ₀ - 1) * M₀ ^ 2) * (1 + γ₀ * (2 * M₀ ^ 2 - 1)) /
      (3 * γ₀ * (γ₀ + 1) ^ 2 * M₀ ^ 2 * (c₀ + (1 - c₀) * μ))) := by rfl

/-- Eulerian unperturbed dimensionless characteristic speed $M_{10}^{(E)}$. -/
def m10E (μ γ₀ γ₁ c₀ : ℝ) : ℝ := Real.sqrt (γ₁ / (γ₀ * (c₀ + (1 - c₀) * μ)))
/-- Defining equation of `m10E`. -/
theorem m10E_def (μ γ₀ γ₁ c₀ : ℝ) :
    m10E μ γ₀ γ₁ c₀ = Real.sqrt (γ₁ / (γ₀ * (c₀ + (1 - c₀) * μ))) := by rfl

/-- Eulerian unperturbed dimensionless characteristic speed $M_{20}^{(E)}$. -/
def m20E (μ γ₀ γ₂ c₀ : ℝ) : ℝ := Real.sqrt (γ₂ * μ / (γ₀ * (c₀ + (1 - c₀) * μ)))
/-- Defining equation of `m20E`. -/
theorem m20E_def (μ γ₀ γ₂ c₀ : ℝ) :
    m20E μ γ₀ γ₂ c₀ = Real.sqrt (γ₂ * μ / (γ₀ * (c₀ + (1 - c₀) * μ))) := by rfl

/-- Eulerian post-shock dimensionless characteristic speed $M_{1\mathrm{I}}^{(E)}$. -/
def m1IE (μ γ₀ γ₁ c₀ M₀ : ℝ) : ℝ :=
  2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) + Real.sqrt (γ₁ * (2 + (γ₀ - 1) * M₀ ^ 2) *
    (1 + γ₀ * (2 * M₀ ^ 2 - 1)) / (γ₀ * (γ₀ + 1) ^ 2 * M₀ ^ 2 * (c₀ + (1 - c₀) * μ)))
/-- Defining equation of `m1IE`. -/
theorem m1IE_def (μ γ₀ γ₁ c₀ M₀ : ℝ) : m1IE μ γ₀ γ₁ c₀ M₀ = 2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) +
    Real.sqrt (γ₁ * (2 + (γ₀ - 1) * M₀ ^ 2) * (1 + γ₀ * (2 * M₀ ^ 2 - 1)) /
      (γ₀ * (γ₀ + 1) ^ 2 * M₀ ^ 2 * (c₀ + (1 - c₀) * μ))) := by rfl

/-- Eulerian post-shock dimensionless characteristic speed $M_{2\mathrm{I}}^{(E)}$. -/
def m2IE (μ γ₀ γ₂ c₀ M₀ : ℝ) : ℝ :=
  2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) + Real.sqrt (γ₂ * μ * (2 + (γ₀ - 1) * M₀ ^ 2) *
    (1 + γ₀ * (2 * M₀ ^ 2 - 1)) / (γ₀ * (γ₀ + 1) ^ 2 * M₀ ^ 2 * (c₀ + (1 - c₀) * μ)))
/-- Defining equation of `m2IE`. -/
theorem m2IE_def (μ γ₀ γ₂ c₀ M₀ : ℝ) : m2IE μ γ₀ γ₂ c₀ M₀ = 2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) +
    Real.sqrt (γ₂ * μ * (2 + (γ₀ - 1) * M₀ ^ 2) * (1 + γ₀ * (2 * M₀ ^ 2 - 1)) /
      (γ₀ * (γ₀ + 1) ^ 2 * M₀ ^ 2 * (c₀ + (1 - c₀) * μ))) := by rfl

private lemma c_mix_pos {μ c₀ : ℝ} (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    0 < c₀ + (1 - c₀) * μ := by rcases hc₀.eq_or_lt with rfl | hc <;> nlinarith

private lemma c_mix_le_one {μ c₀ : ℝ} (hμ : μ ≤ 1) (hc₁ : c₀ ≤ 1) : c₀ + (1 - c₀) * μ ≤ 1 := by
  have : 0 ≤ 1 - c₀ := sub_nonneg.mpr hc₁; nlinarith

private lemma avgMass_div_m₁_mix {m₁ m₂ c₀ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    avgMass m₁ m₂ c₀ / m₁ = 1 / (c₀ + (1 - c₀) * (m₁ / m₂)) :=
  (avgMass_div_m₁ hm₁ hm₂).trans (inv_eq_one_div _)

private theorem charVel_zero_div_mix {kB m₁ m₂ γ₁ γ₂ mα T₀ c₀ κ r : ℝ} (hkB : 0 < kB)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hmα : 0 < mα) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hT₀ : 0 < T₀)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hκ : 0 ≤ κ)
    (hr : avgMass m₁ m₂ c₀ / mα = r / (c₀ + (1 - c₀) * (m₁ / m₂))) :
    (0 + Real.sqrt (κ * (kB / mα) * T₀)) /
        soundSpeed kB (avgMass m₁ m₂ c₀) (avgGamma m₁ m₂ γ₁ γ₂ c₀) T₀ =
      Real.sqrt (κ * r / (avgGamma m₁ m₂ γ₁ γ₂ c₀ * (c₀ + (1 - c₀) * (m₁ / m₂)))) := by
  set m₀ := avgMass m₁ m₂ c₀; set γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀
  have hm₀ := avgMass_pos hm₁ hm₂ hc₀ hc₁; have hγ₀ := avgGamma_gt_one hm₁ hm₂ hγ₁ hγ₂ hc₀ hc₁
  have hd := (c_mix_pos (div_pos hm₁ hm₂) hc₀ hc₁).ne'
  rw [zero_add, soundSpeed_def, ← Real.sqrt_div (by positivity)]; congr 1
  rw [(div_eq_iff hmα.ne').mp hr]; field_simp [hkB.ne', hmα.ne', hd, hγ₀.ne', hT₀.ne']

private theorem charVel_rh_div_mix {kB m₁ m₂ γ₁ γ₂ mα T₀ c₀ M₀ κ r : ℝ} (hkB : 0 < kB)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hmα : 0 < mα) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hT₀ : 0 < T₀)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 1 ≤ M₀) (hκ : 0 ≤ κ)
    (hr : avgMass m₁ m₂ c₀ / mα = r / (c₀ + (1 - c₀) * (m₁ / m₂))) :
    let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀; let a₀ := soundSpeed kB (avgMass m₁ m₂ c₀) γ₀ T₀
    (rhVelocity γ₀ M₀ a₀ + Real.sqrt (κ * (kB / mα) * rhTemperature γ₀ T₀ M₀)) / a₀ =
      2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) +
        Real.sqrt (κ * r * (2 + (γ₀ - 1) * M₀ ^ 2) * (1 + γ₀ * (2 * M₀ ^ 2 - 1)) /
          (γ₀ * (γ₀ + 1) ^ 2 * M₀ ^ 2 * (c₀ + (1 - c₀) * (m₁ / m₂)))) := by
  dsimp only; set m₀ := avgMass m₁ m₂ c₀; set γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀
  have hm₀ := avgMass_pos hm₁ hm₂ hc₀ hc₁; have hγ₀ := avgGamma_gt_one hm₁ hm₂ hγ₁ hγ₂ hc₀ hc₁
  have ha₀ := soundSpeed_pos hkB hm₀ (by linarith) hT₀
  have hT := rhTemperature_pos hγ₀ hT₀ hM₀; have hd := (c_mix_pos (div_pos hm₁ hm₂) hc₀ hc₁).ne'
  rw [add_div, rhVelocity_def, mul_div_cancel_right₀ _ ha₀.ne', soundSpeed_def,
    ← Real.sqrt_div (by positivity), rhTemperature_def]; congr 2
  rw [(div_eq_iff hmα.ne').mp hr]; field_simp [hkB.ne', hmα.ne', hd, hT₀.ne',
    (by linarith : γ₀ ≠ 0), (by linarith : γ₀ + 1 ≠ 0), (by linarith : M₀ ≠ 0)]

/-- Derivation of $M_{10} = \lambda_{10} / a_0$ from `\eqref{l1l2}` and `\eqref{ll}`. -/
theorem charVelOne_zero_div_soundSpeed {kB m₁ m₂ γ₁ γ₂ T₀ c₀ : ℝ} (hkB : 0 < kB) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    charVelOne kB m₁ 0 T₀ / soundSpeed kB (avgMass m₁ m₂ c₀) (avgGamma m₁ m₂ γ₁ γ₂ c₀) T₀ =
      m10 (m₁ / m₂) (avgGamma m₁ m₂ γ₁ γ₂ c₀) c₀ := by
  rw [charVelOne_def, charVel_zero_div_mix hkB hm₁ hm₂ hm₁ hγ₁ hγ₂ hT₀ hc₀ hc₁ (by norm_num)
    (avgMass_div_m₁_mix hm₁.ne' hm₂.ne'), m10_def, mul_one, div_div, mul_assoc 3]

/-- Derivation of $M_{20} = \lambda_{20} / a_0$ from `\eqref{l1l2}` and `\eqref{ll}`. -/
theorem charVelTwo_zero_div_soundSpeed {kB m₁ m₂ γ₁ γ₂ T₀ c₀ : ℝ} (hkB : 0 < kB) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    charVelTwo kB m₂ 0 T₀ / soundSpeed kB (avgMass m₁ m₂ c₀) (avgGamma m₁ m₂ γ₁ γ₂ c₀) T₀ =
      m20 (m₁ / m₂) (avgGamma m₁ m₂ γ₁ γ₂ c₀) c₀ := by
  rw [charVelTwo_def, charVel_zero_div_mix hkB hm₁ hm₂ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁ (by norm_num)
    (avgMass_div_m₂ hm₁.ne' hm₂.ne'), m20_def, div_mul_eq_mul_div, div_div, mul_assoc 3]

/-- Derivation of $M_{1\mathrm{I}} = \lambda_{1\mathrm{I}} / a_0$. -/
theorem charVelOne_rh_div_soundSpeed {kB m₁ m₂ γ₁ γ₂ T₀ c₀ M₀ : ℝ} (hkB : 0 < kB) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (hM₀ : 1 ≤ M₀) :
    let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀; let a₀ := soundSpeed kB (avgMass m₁ m₂ c₀) γ₀ T₀
    charVelOne kB m₁ (rhVelocity γ₀ M₀ a₀) (rhTemperature γ₀ T₀ M₀) / a₀ =
      m1I (m₁ / m₂) γ₀ c₀ M₀ := by
  dsimp only; rw [charVelOne_def, charVel_rh_div_mix hkB hm₁ hm₂ hm₁ hγ₁ hγ₂ hT₀ hc₀ hc₁ hM₀
    (by norm_num) (avgMass_div_m₁_mix hm₁.ne' hm₂.ne'), m1I_def, mul_one, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_div]; congr 2; ring

/-- Derivation of $M_{2\mathrm{I}} = \lambda_{2\mathrm{I}} / a_0$. -/
theorem charVelTwo_rh_div_soundSpeed {kB m₁ m₂ γ₁ γ₂ T₀ c₀ M₀ : ℝ} (hkB : 0 < kB) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (hM₀ : 1 ≤ M₀) :
    let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀; let a₀ := soundSpeed kB (avgMass m₁ m₂ c₀) γ₀ T₀
    charVelTwo kB m₂ (rhVelocity γ₀ M₀ a₀) (rhTemperature γ₀ T₀ M₀) / a₀ =
      m2I (m₁ / m₂) γ₀ c₀ M₀ := by
  dsimp only; rw [charVelTwo_def, charVel_rh_div_mix hkB hm₁ hm₂ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁ hM₀
    (by norm_num) (avgMass_div_m₂ hm₁.ne' hm₂.ne'), m2I_def, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_div]; congr 2; ring

/-- Derivation of $M_{10}^{(E)} = \lambda_{10}^{(E)} / a_0$. -/
theorem charVelOneEuler_zero_div_soundSpeed {kB m₁ m₂ γ₁ γ₂ T₀ c₀ : ℝ} (hkB : 0 < kB)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀)
    (hc₁ : c₀ ≤ 1) : charVelOneEuler kB m₁ γ₁ 0 T₀ / soundSpeed kB (avgMass m₁ m₂ c₀)
      (avgGamma m₁ m₂ γ₁ γ₂ c₀) T₀ = m10E (m₁ / m₂) (avgGamma m₁ m₂ γ₁ γ₂ c₀) γ₁ c₀ := by
  rw [charVelOneEuler_def, charVel_zero_div_mix hkB hm₁ hm₂ hm₁ hγ₁ hγ₂ hT₀ hc₀ hc₁ (by linarith)
    (avgMass_div_m₁_mix hm₁.ne' hm₂.ne'), m10E_def, mul_one]

/-- Derivation of $M_{20}^{(E)} = \lambda_{20}^{(E)} / a_0$. -/
theorem charVelTwoEuler_zero_div_soundSpeed {kB m₁ m₂ γ₁ γ₂ T₀ c₀ : ℝ} (hkB : 0 < kB)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀)
    (hc₁ : c₀ ≤ 1) : charVelTwoEuler kB m₂ γ₂ 0 T₀ / soundSpeed kB (avgMass m₁ m₂ c₀)
      (avgGamma m₁ m₂ γ₁ γ₂ c₀) T₀ = m20E (m₁ / m₂) (avgGamma m₁ m₂ γ₁ γ₂ c₀) γ₂ c₀ := by
  rw [charVelTwoEuler_def, charVel_zero_div_mix hkB hm₁ hm₂ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁ (by linarith)
    (avgMass_div_m₂ hm₁.ne' hm₂.ne'), m20E_def]

/-- Derivation of $M_{1\mathrm{I}}^{(E)} = \lambda_{1\mathrm{I}}^{(E)} / a_0$. -/
theorem charVelOneEuler_rh_div_soundSpeed {kB m₁ m₂ γ₁ γ₂ T₀ c₀ M₀ : ℝ} (hkB : 0 < kB)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀)
    (hc₁ : c₀ ≤ 1) (hM₀ : 1 ≤ M₀) :
    let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀; let a₀ := soundSpeed kB (avgMass m₁ m₂ c₀) γ₀ T₀
    charVelOneEuler kB m₁ γ₁ (rhVelocity γ₀ M₀ a₀) (rhTemperature γ₀ T₀ M₀) / a₀ =
      m1IE (m₁ / m₂) γ₀ γ₁ c₀ M₀ := by
  dsimp only; rw [charVelOneEuler_def, charVel_rh_div_mix hkB hm₁ hm₂ hm₁ hγ₁ hγ₂ hT₀ hc₀ hc₁ hM₀
    (by linarith) (avgMass_div_m₁_mix hm₁.ne' hm₂.ne'), m1IE_def, mul_one]

/-- Derivation of $M_{2\mathrm{I}}^{(E)} = \lambda_{2\mathrm{I}}^{(E)} / a_0$. -/
theorem charVelTwoEuler_rh_div_soundSpeed {kB m₁ m₂ γ₁ γ₂ T₀ c₀ M₀ : ℝ} (hkB : 0 < kB)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀)
    (hc₁ : c₀ ≤ 1) (hM₀ : 1 ≤ M₀) :
    let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀; let a₀ := soundSpeed kB (avgMass m₁ m₂ c₀) γ₀ T₀
    charVelTwoEuler kB m₂ γ₂ (rhVelocity γ₀ M₀ a₀) (rhTemperature γ₀ T₀ M₀) / a₀ =
      m2IE (m₁ / m₂) γ₀ γ₂ c₀ M₀ := by
  dsimp only; rw [charVelTwoEuler_def, charVel_rh_div_mix hkB hm₁ hm₂ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁ hM₀
    (by linarith) (avgMass_div_m₂ hm₁.ne' hm₂.ne'), m2IE_def]

/-- Generic post-shock dimensionless characteristic speed
$M_{\alpha\mathrm{I}}(M_{\alpha 0}, \gamma_0, M_0)$. -/
def postShockCharMach (mAlpha0 γ₀ M₀ : ℝ) : ℝ :=
  2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) + mAlpha0 * Real.sqrt ((2 + (γ₀ - 1) * M₀ ^ 2) *
    (1 + γ₀ * (2 * M₀ ^ 2 - 1)) / ((γ₀ + 1) ^ 2 * M₀ ^ 2))
/-- Defining equation of `postShockCharMach`. -/
theorem postShockCharMach_def (mAlpha0 γ₀ M₀ : ℝ) : postShockCharMach mAlpha0 γ₀ M₀ =
    2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) + mAlpha0 * Real.sqrt ((2 + (γ₀ - 1) * M₀ ^ 2) *
      (1 + γ₀ * (2 * M₀ ^ 2 - 1)) / ((γ₀ + 1) ^ 2 * M₀ ^ 2)) := by rfl

/-- Identification of `m1I` with `postShockCharMach (m10 μ γ₀ c₀)`. -/
theorem m1I_eq_postShockCharMach {μ γ₀ c₀ M₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) : m1I μ γ₀ c₀ M₀ = postShockCharMach (m10 μ γ₀ c₀) γ₀ M₀ := by
  have := c_mix_pos hμ hc₀ hc₁; rw [m1I_def, postShockCharMach_def, m10_def,
    ← Real.sqrt_mul (by positivity), div_mul_div_comm]; congr 2; ring

/-- Identification of `m2I` with `postShockCharMach (m20 μ γ₀ c₀)`. -/
theorem m2I_eq_postShockCharMach {μ γ₀ c₀ M₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) : m2I μ γ₀ c₀ M₀ = postShockCharMach (m20 μ γ₀ c₀) γ₀ M₀ := by
  have := c_mix_pos hμ hc₀ hc₁; rw [m2I_def, postShockCharMach_def, m20_def,
    ← Real.sqrt_mul (by positivity), div_mul_div_comm]; congr 2; ring

/-- Identification of `m1IE` with `postShockCharMach (m10E μ γ₀ γ₁ c₀)`. -/
theorem m1IE_eq_postShockCharMach {μ γ₀ γ₁ c₀ M₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hγ₁ : 0 ≤ γ₁)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    m1IE μ γ₀ γ₁ c₀ M₀ = postShockCharMach (m10E μ γ₀ γ₁ c₀) γ₀ M₀ := by
  have := c_mix_pos hμ hc₀ hc₁; rw [m1IE_def, postShockCharMach_def, m10E_def,
    ← Real.sqrt_mul (by positivity), div_mul_div_comm]; congr 2; ring

/-- Identification of `m2IE` with `postShockCharMach (m20E μ γ₀ γ₂ c₀)`. -/
theorem m2IE_eq_postShockCharMach {μ γ₀ γ₂ c₀ M₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hγ₂ : 0 ≤ γ₂)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    m2IE μ γ₀ γ₂ c₀ M₀ = postShockCharMach (m20E μ γ₀ γ₂ c₀) γ₀ M₀ := by
  have := c_mix_pos hμ hc₀ hc₁; rw [m2IE_def, postShockCharMach_def, m20E_def,
    ← Real.sqrt_mul (by positivity), div_mul_div_comm]; congr 2; ring

private lemma sub_rhVel_div_eq {γ₀ M₀ : ℝ} (hγ₀ : 1 < γ₀) (hM₀ : 1 ≤ M₀) :
    M₀ - 2 * (M₀ ^ 2 - 1) / ((γ₀ + 1) * M₀) = (2 + (γ₀ - 1) * M₀ ^ 2) / ((γ₀ + 1) * M₀) := by
  field_simp [(by linarith : γ₀ + 1 ≠ 0), (by linarith : M₀ ≠ 0)]; ring

private theorem postShockCharMach_sq_diff {mAlpha0 γ₀ M₀ : ℝ} (hγ₀ : 1 < γ₀) (hM₀ : 1 ≤ M₀) :
    mAlpha0 ^ 2 * ((2 + (γ₀ - 1) * M₀ ^ 2) * (1 + γ₀ * (2 * M₀ ^ 2 - 1)) /
        ((γ₀ + 1) ^ 2 * M₀ ^ 2)) - ((2 + (γ₀ - 1) * M₀ ^ 2) / ((γ₀ + 1) * M₀)) ^ 2 =
      (2 + (γ₀ - 1) * M₀ ^ 2) / ((γ₀ + 1) ^ 2 * M₀ ^ 2) *
        ((mAlpha0 ^ 2 - 1) * (1 + γ₀ * (2 * M₀ ^ 2 - 1)) + (γ₀ + 1) * (M₀ ^ 2 - 1)) := by
  field_simp [(by linarith : γ₀ + 1 ≠ 0), (by linarith : M₀ ≠ 0)]; ring

/-- Whenever $M_{\alpha 0} \ge 1$ and $M_0 \ge 1$, $M_{\alpha \mathrm{I}} \ge M_0$. -/
theorem postShockCharMach_ge_self {mAlpha0 γ₀ M₀ : ℝ} (hγ₀ : 1 < γ₀) (hm : 1 ≤ mAlpha0)
    (hM₀ : 1 ≤ M₀) : M₀ ≤ postShockCharMach mAlpha0 γ₀ M₀ := by
  rw [postShockCharMach_def, ← sub_le_iff_le_add', sub_rhVel_div_eq hγ₀ hM₀,
    ← Real.sqrt_sq (by linarith : 0 ≤ mAlpha0), ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.le_sqrt_of_sq_le; rw [← sub_nonneg, postShockCharMach_sq_diff hγ₀ hM₀]
  have := mul_nonneg (show 0 ≤ mAlpha0 ^ 2 - 1 by nlinarith)
    (show 0 ≤ 1 + γ₀ * (2 * M₀ ^ 2 - 1) by nlinarith [sq_nonneg (M₀ - 1)])
  have := (by nlinarith [sq_nonneg (M₀ - 1)] : 0 ≤ (γ₀ + 1) * (M₀ ^ 2 - 1))
  have := sub_pos.mpr hγ₀; positivity

/-- Strict inequality $M_0 < M_{\alpha\mathrm{I}}$ whenever $M_{\alpha 0} \ge 1$, $M_0 \ge 1$,
and $M_0 > 1 \lor M_{\alpha 0} > 1$. -/
theorem postShockCharMach_gt_self {mAlpha0 γ₀ M₀ : ℝ} (hγ₀ : 1 < γ₀) (hm : 1 ≤ mAlpha0)
    (hM₀ : 1 ≤ M₀) (hstrict : 1 < M₀ ∨ 1 < mAlpha0) : M₀ < postShockCharMach mAlpha0 γ₀ M₀ := by
  rw [postShockCharMach_def, ← sub_lt_iff_lt_add', sub_rhVel_div_eq hγ₀ hM₀,
    ← Real.sqrt_sq (by linarith : 0 ≤ mAlpha0), ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.lt_sqrt_of_sq_lt; rw [← sub_pos, postShockCharMach_sq_diff hγ₀ hM₀]
  have hfac : 0 < 1 + γ₀ * (2 * M₀ ^ 2 - 1) := by nlinarith [sq_nonneg (M₀ - 1)]
  have := sub_pos.mpr hγ₀; rcases hstrict with hM_gt | hm_gt
  · have := mul_nonneg (show 0 ≤ mAlpha0 ^ 2 - 1 by nlinarith) hfac.le
    have := (by nlinarith [sq_nonneg (M₀ - 1)] : 0 < (γ₀ + 1) * (M₀ ^ 2 - 1)); positivity
  · have := mul_pos (show 0 < mAlpha0 ^ 2 - 1 by nlinarith) hfac
    have := (by nlinarith [sq_nonneg (M₀ - 1)] : 0 ≤ (γ₀ + 1) * (M₀ ^ 2 - 1)); positivity

/-- For $0 < \mu \le 1$, $1 < \gamma_0 < 5/3$, and $0 \le c_0 \le 1$, $M_{10} > 1$. -/
theorem m10_gt_one {μ γ₀ c₀ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (hγ₀ : 1 < γ₀)
    (hγ₀' : γ₀ < 5 / 3) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) : 1 < m10 μ γ₀ c₀ := by
  rw [m10_def]; apply Real.lt_sqrt_of_sq_lt
  have := c_mix_pos hμ₀ hc₀ hc₁; have := c_mix_le_one hμ₁ hc₁
  rw [one_pow, lt_div_iff₀ (by positivity : 0 < 3 * γ₀ * (c₀ + (1 - c₀) * μ))]; nlinarith

/-- Ordering $M_{20} \le M_{10}$ when $0 \le \mu \le 1$, $\gamma_0 \ge 0$, $0 \le c_0 \le 1$. -/
theorem m20_le_m10 {μ γ₀ c₀ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hγ₀ : 0 ≤ γ₀)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) : m20 μ γ₀ c₀ ≤ m10 μ γ₀ c₀ := by
  rw [m20_def, m10_def]
  have : 0 ≤ c₀ + (1 - c₀) * μ := add_nonneg hc₀ (mul_nonneg (sub_nonneg.mpr hc₁) hμ₀)
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Strict ordering $M_{20} < M_{10}$ for $0 < \mu < 1$, $0 < \gamma_0$, and $0 \le c_0 \le 1$. -/
theorem m20_lt_m10 {μ γ₀ c₀ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ₀)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) : m20 μ γ₀ c₀ < m10 μ γ₀ c₀ := by
  rw [m20_def, m10_def]; have := c_mix_pos hμ₀ hc₀ hc₁
  exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by linarith) (by positivity))

private theorem sqrt_div_lt_sqrt_three_div {a b D : ℝ} (hD : 0 < D) (hb : 0 < b)
    (hab : 3 * a < b) : Real.sqrt (a / D) < Real.sqrt (b / (3 * D)) := by
  by_cases ha : 0 ≤ a
  · rw [show a / D = (3 * a) / (3 * D) by field_simp [hD.ne']]
    exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right hab (by positivity))
  · rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hD.le)]
    exact Real.sqrt_pos.mpr (by positivity)

/-- Comparison between Eulerian and RET$_6$ thresholds for species 1: $M_{10}^{(E)} < M_{10}$. -/
theorem m10E_lt_m10 {μ γ₀ γ₁ c₀ : ℝ} (hμ₀ : 0 < μ) (hγ₀ : 0 < γ₀) (hγ₁' : γ₁ < 5 / 3)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) : m10E μ γ₀ γ₁ c₀ < m10 μ γ₀ c₀ := by
  have := c_mix_pos hμ₀ hc₀ hc₁; rw [m10E_def, m10_def, mul_assoc 3]
  exact sqrt_div_lt_sqrt_three_div (by positivity) (by norm_num) (by linarith)

/-- Comparison between Eulerian and RET$_6$ thresholds for species 2: $M_{20}^{(E)} < M_{20}$. -/
theorem m20E_lt_m20 {μ γ₀ γ₂ c₀ : ℝ} (hμ₀ : 0 < μ) (hγ₀ : 0 < γ₀) (hγ₂' : γ₂ < 5 / 3)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) : m20E μ γ₀ γ₂ c₀ < m20 μ γ₀ c₀ := by
  have := c_mix_pos hμ₀ hc₀ hc₁; rw [m20E_def, m20_def, mul_assoc 3]
  exact sqrt_div_lt_sqrt_three_div (by positivity) (by positivity) (by nlinarith)

/-- Strict ordering $M_0 < M_{1\mathrm{I}}(M_0)$ for $M_0 \ge 1$ since $\gamma_0 < 5/3$. -/
theorem m1I_gt_self {μ γ₀ c₀ M₀ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (hγ₀ : 1 < γ₀)
    (hγ₀' : γ₀ < 5 / 3) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 1 ≤ M₀) :
    M₀ < m1I μ γ₀ c₀ M₀ := by
  rw [m1I_eq_postShockCharMach hμ₀ (by linarith) hc₀ hc₁]
  have hm10 := m10_gt_one hμ₀ hμ₁ hγ₀ hγ₀' hc₀ hc₁
  exact postShockCharMach_gt_self hγ₀ hm10.le hM₀ (Or.inr hm10)

/-- Ordering $M_0 \le M_{1\mathrm{I}}^{(E)}(M_0)$ for $M_{10}^{(E)} \ge 1$ and $M_0 \ge 1$. -/
theorem m1IE_ge_self {μ γ₀ γ₁ c₀ M₀ : ℝ} (hμ₀ : 0 < μ) (hγ₀ : 1 < γ₀) (hγ₁ : 0 ≤ γ₁)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hm : 1 ≤ m10E μ γ₀ γ₁ c₀) (hM₀ : 1 ≤ M₀) :
    M₀ ≤ m1IE μ γ₀ γ₁ c₀ M₀ := by
  rw [m1IE_eq_postShockCharMach hμ₀ (by linarith) hγ₁ hc₀ hc₁]
  exact postShockCharMach_ge_self hγ₀ hm hM₀

/-- Strict ordering $M_0 < M_{1\mathrm{I}}^{(E)}(M_0)$ for $M_{10}^{(E)} \ge 1$ and $M_0 > 1$. -/
theorem m1IE_gt_self {μ γ₀ γ₁ c₀ M₀ : ℝ} (hμ₀ : 0 < μ) (hγ₀ : 1 < γ₀) (hγ₁ : 0 ≤ γ₁)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hm : 1 ≤ m10E μ γ₀ γ₁ c₀) (hM₀ : 1 < M₀) :
    M₀ < m1IE μ γ₀ γ₁ c₀ M₀ := by
  rw [m1IE_eq_postShockCharMach hμ₀ (by linarith) hγ₁ hc₀ hc₁]
  exact postShockCharMach_gt_self hγ₀ hm hM₀.le (Or.inl hM₀)

/-- Strict ordering $M_0 < M_{1\mathrm{I}}^{(E)}(M_0)$ for $M_{10}^{(E)} > 1$ and $M_0 \ge 1$. -/
theorem m1IE_gt_self_of_one_lt {μ γ₀ γ₁ c₀ M₀ : ℝ} (hμ₀ : 0 < μ) (hγ₀ : 1 < γ₀) (hγ₁ : 0 ≤ γ₁)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hm : 1 < m10E μ γ₀ γ₁ c₀) (hM₀ : 1 ≤ M₀) :
    M₀ < m1IE μ γ₀ γ₁ c₀ M₀ := by
  rw [m1IE_eq_postShockCharMach hμ₀ (by linarith) hγ₁ hc₀ hc₁]
  exact postShockCharMach_gt_self hγ₀ hm.le hM₀ (Or.inr hm)

end CharacteristicVelocities

section SonicCrossing

/-- Intermediate-value sonic crossing: a continuous characteristic speed $f$ on $[a, b]$
whose endpoints bracket $s$ attains $s$ at some interior point $\varphi \in (a, b)$. -/
theorem exists_sonic_crossing_of_continuous {a b s : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hcross : (f a < s ∧ s < f b) ∨ (f b < s ∧ s < f a)) :
    ∃ φ ∈ Set.Ioo a b, f φ = s := by
  rcases hcross with hs | hs
  exacts [intermediate_value_Ioo hab hf hs, intermediate_value_Ioo' hab hf hs]

end SonicCrossing

section DimensionlessRescaling

/-- Dimensionless mass density $\hat{\rho} = \rho / \rho_0$. -/
def dimlessRho (ρ ρ₀ : ℝ) : ℝ := ρ / ρ₀
/-- Defining equation of `dimlessRho`. -/
theorem dimlessRho_def (ρ ρ₀ : ℝ) : dimlessRho ρ ρ₀ = ρ / ρ₀ := by rfl

/-- Dimensionless velocity $\hat{v} = v / a_0$. -/
def dimlessVel (v a₀ : ℝ) : ℝ := v / a₀
/-- Defining equation of `dimlessVel`. -/
theorem dimlessVel_def (v a₀ : ℝ) : dimlessVel v a₀ = v / a₀ := by rfl

/-- Dimensionless average temperature $\hat{\mathcal{T}} = \mathcal{T} / T_0$. -/
def dimlessTemp (T T₀ : ℝ) : ℝ := T / T₀
/-- Defining equation of `dimlessTemp`. -/
theorem dimlessTemp_def (T T₀ : ℝ) : dimlessTemp T T₀ = T / T₀ := by rfl

/-- Dimensionless dynamic pressure $\hat{\Pi} = \Pi / (\rho_0 \frac{k_B}{m_0} T_0)$. -/
def dimlessDynP (dynP kB m₀ ρ₀ T₀ : ℝ) : ℝ := dynP / (ρ₀ * (kB / m₀) * T₀)
/-- Defining equation of `dimlessDynP`. -/
theorem dimlessDynP_def (dynP kB m₀ ρ₀ T₀ : ℝ) :
    dimlessDynP dynP kB m₀ ρ₀ T₀ = dynP / (ρ₀ * (kB / m₀) * T₀) := by rfl

/-- `dimlessDynP` equals $\Pi / p_0$ where $p_0 = \frac{k_B}{m_0} \rho_0 T_0$. -/
theorem dimlessDynP_eq_div_speciesPressure (dynP kB m₀ ρ₀ T₀ : ℝ) :
    dimlessDynP dynP kB m₀ ρ₀ T₀ = dynP / speciesPressure kB m₀ ρ₀ T₀ := by
  rw [dimlessDynP_def, speciesPressure_def]; ring_nf

/-- Dimensionless traveling-wave coordinate $\hat{\varphi} = \varphi / (t_c a_0)$. -/
def dimlessPhi (φ t_c a₀ : ℝ) : ℝ := φ / (t_c * a₀)
/-- Defining equation of `dimlessPhi`. -/
theorem dimlessPhi_def (φ t_c a₀ : ℝ) : dimlessPhi φ t_c a₀ = φ / (t_c * a₀) := by rfl

/-- Dimensionless spatial coordinate $\hat{x} = x / (t_c a_0)$. -/
def dimlessX (x t_c a₀ : ℝ) : ℝ := x / (t_c * a₀)
/-- Defining equation of `dimlessX`. -/
theorem dimlessX_def (x t_c a₀ : ℝ) : dimlessX x t_c a₀ = x / (t_c * a₀) := by rfl

/-- Dimensionless time $\hat{t} = t / t_c$. -/
def dimlessT (t t_c : ℝ) : ℝ := t / t_c
/-- Defining equation of `dimlessT`. -/
theorem dimlessT_def (t t_c : ℝ) : dimlessT t t_c = t / t_c := by rfl

/-- Dimensionless relaxation time $\hat{\tau} = \tau / t_c$. -/
def dimlessTau (τ t_c : ℝ) : ℝ := τ / t_c
/-- Defining equation of `dimlessTau`. -/
theorem dimlessTau_def (τ t_c : ℝ) : dimlessTau τ t_c = τ / t_c := by rfl

/-- Dimensionless momentum-interchange $\hat{\psi} = \frac{t_c}{\rho_0 T_0} \psi_{11}$. -/
def dimlessPsi (ψ₁₁ t_c ρ₀ T₀ : ℝ) : ℝ := t_c / (ρ₀ * T₀) * ψ₁₁
/-- Defining equation of `dimlessPsi`. -/
theorem dimlessPsi_def (ψ₁₁ t_c ρ₀ T₀ : ℝ) :
    dimlessPsi ψ₁₁ t_c ρ₀ T₀ = t_c / (ρ₀ * T₀) * ψ₁₁ := by rfl

/-- Dimensionless coefficient $\hat{\theta} = t_c \theta_{11} / (\rho_0 (k_B/m_0) T_0^2)$. -/
def dimlessTheta (θ₁₁ t_c kB m₀ ρ₀ T₀ : ℝ) : ℝ := t_c / (ρ₀ * (kB / m₀) * T₀ ^ 2) * θ₁₁
/-- Defining equation of `dimlessTheta`. -/
theorem dimlessTheta_def (θ₁₁ t_c kB m₀ ρ₀ T₀ : ℝ) :
    dimlessTheta θ₁₁ t_c kB m₀ ρ₀ T₀ = t_c / (ρ₀ * (kB / m₀) * T₀ ^ 2) * θ₁₁ := by rfl

/-- Dimensionless coefficient $\hat{\kappa} = t_c \kappa_{11} / (\rho_0 (k_B/m_0) T_0^2)$. -/
def dimlessKappa (κ₁₁ t_c kB m₀ ρ₀ T₀ : ℝ) : ℝ := t_c / (ρ₀ * (kB / m₀) * T₀ ^ 2) * κ₁₁
/-- Defining equation of `dimlessKappa`. -/
theorem dimlessKappa_def (κ₁₁ t_c kB m₀ ρ₀ T₀ : ℝ) :
    dimlessKappa κ₁₁ t_c kB m₀ ρ₀ T₀ = t_c / (ρ₀ * (kB / m₀) * T₀ ^ 2) * κ₁₁ := by rfl

/-- Dimensionless coefficient $\hat{\phi} = t_c \phi_{11} / (\rho_0 (k_B/m_0) T_0^2)$. -/
def dimlessPhiCoeff (φ₁₁ t_c kB m₀ ρ₀ T₀ : ℝ) : ℝ := t_c / (ρ₀ * (kB / m₀) * T₀ ^ 2) * φ₁₁
/-- Defining equation of `dimlessPhiCoeff`. -/
theorem dimlessPhiCoeff_def (φ₁₁ t_c kB m₀ ρ₀ T₀ : ℝ) :
    dimlessPhiCoeff φ₁₁ t_c kB m₀ ρ₀ T₀ = t_c / (ρ₀ * (kB / m₀) * T₀ ^ 2) * φ₁₁ := by rfl

/-- Equivalence of the thermodynamic stability conditions `\eqref{eq:stability_matrix}` in
dimensional and dimensionless variables (Section 5, lines 553–554). -/
theorem dimless_stability_iff {ψ₁₁ θ₁₁ κ₁₁ φ₁₁ t_c kB m₀ ρ₀ T₀ : ℝ}
    (htc : 0 < t_c) (hkB : 0 < kB) (hm₀ : 0 < m₀) (hρ₀ : 0 < ρ₀) (hT₀ : 0 < T₀) :
    (0 < ψ₁₁ ∧ (stabilityMatrix θ₁₁ κ₁₁ φ₁₁).PosDef) ↔
      0 < dimlessPsi ψ₁₁ t_c ρ₀ T₀ ∧ 0 < dimlessTheta θ₁₁ t_c kB m₀ ρ₀ T₀ ∧
      0 < dimlessTheta θ₁₁ t_c kB m₀ ρ₀ T₀ * dimlessPhiCoeff φ₁₁ t_c kB m₀ ρ₀ T₀ -
        (dimlessKappa κ₁₁ t_c kB m₀ ρ₀ T₀) ^ 2 := by
  rw [stabilityMatrix_posDef_iff, dimlessPsi_def, dimlessTheta_def, dimlessPhiCoeff_def,
    dimlessKappa_def]
  set A := t_c / (ρ₀ * T₀); set B := t_c / (ρ₀ * (kB / m₀) * T₀ ^ 2)
  rw [show (B * θ₁₁) * (B * φ₁₁) - (B * κ₁₁) ^ 2 = B ^ 2 * (θ₁₁ * φ₁₁ - κ₁₁ ^ 2) by ring,
    mul_pos_iff_of_pos_left (by positivity : 0 < A), mul_pos_iff_of_pos_left
    (by positivity : 0 < B), mul_pos_iff_of_pos_left (by positivity : 0 < B ^ 2)]

end DimensionlessRescaling

end Papers.arxiv_2305_10802
