module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianci Huang, Charles Naudet, Matthew J.
   Zahr, "High-order implicit shock tracking boundary conditions for flows with parametrized
   shocks", arXiv:2304.11427 (v1), https://arxiv.org/abs/2304.11427v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_11427.TransformedConservation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressible Euler Equations, Normal-Shock Benchmarks, and Supersonic Mach Schedules

This module formalizes under standard Lean axioms the compressible Euler equations,
Rankine–Hugoniot normal-shock theory, Mach continuation stagnation benchmarks, 1D space-time
unsteady Euler shocks and Sod-to-blast Riemann sweep parameters, and supersonic Mach continuation
schedule properties from Huang, Naudet, and Zahr (`arXiv:2304.11427v1`).

## Main declarations

- **Steady `d`-dimensional compressible Euler equations and ideal-gas closures**:
  `eulerDensity`, `eulerMomentum`, `eulerTotalEnergyDensity`, `eulerVelocity`,
  `eulerSpecificTotalEnergy`, `eulerConsState`, `idealGasPressure`, `idealGasInternalEnergy`,
  `soundSpeedSq`, `soundSpeed`, `machNumber`, `specificTotalEnergy`, `totalEnthalpy`,
  `eulerPressure`, `eulerSteadyFlux`, `isSteadyConservationSol_eulerSteadyFlux_iff`,
  `isSteadyConservationSol_eulerConsState_iff`,
  `isTransformedConservationSol_eulerSteadyFlux_iff`,
  `matrixDiv_transformedFlux_eulerSteadyFlux_const_eq_zero`.
- **Normal-shock Rankine–Hugoniot jumps, Rayleigh–Pitot formula, and Mach benchmarks**:
  `stagnationTempRatio`, `rayleighPitotRatio`, `stagnationPressure`, `normalShockDensityRatio`,
  `normalShockPressureRatio`, `normalShockDownstreamMachSq`, `isSteadyRankineHugoniot_normalShock`,
  `isSteadyRankineHugoniot_transformedFlux_normalShock`, `totalEnthalpy_normalShock_eq`,
  `stagnationTemp_normalShock_eq`, `stagnationPressure_normalShock_eq_rayleighPitot`,
  `rayleighPitotRatio_strictMonoOn`, `rayleighPitotRatio_lt_stagnation_isentropic`,
  `stagnationPressure_normalShock_lt`, `mach3_stagnation_iff`, `rayleighPitotRatio_mach3_bounds`,
  `mach10_stagnation_eq`, `rayleighPitotRatio_mach10_bounds`,
  `rayleighPitotRatio_mach2_lt_mach3_lt_mach10`.
- **Space-time 1D unsteady Euler and Sod-to-blast Riemann sweep**:
  `eulerSpaceTimeFlux`, `eulerSpaceTimeConsState`,
  `isSteadyConservationSol_eulerSpaceTimeFlux_iff`,
  `isTransformedConservationSol_eulerSpaceTimeFlux_iff`,
  `isSpaceTimeRankineHugoniot_iff_shockSpeed`, `movingNormalShock_isSpaceTimeRankineHugoniot`,
  `sodBlastPL`, `sodBlastRhoR`, `sodBlastPR`, `sodBlast_endpoints_and_pos`,
  `sodBlast_strongShock_density_cap`.
- **Supersonic Mach continuation schedules**:
  `euler_supersonic_mach_schedule_properties`, `uniformMachSchedule`,
  `uniformMachSchedule_supersonic_strictMono`, `euler_uniformMachSchedule_properties`,
  `euler_mach2_3_10_schedule_properties`.

## Source correspondence

- `arXiv:2304.11427v1`, `numexp.tex`:
  - Section 5.1: steady `d`-dimensional Euler equations, ideal-gas
    closures, Rayleigh–Pitot total-pressure formula, Mach 2, 3, and 10 benchmarks, and supersonic
    Mach continuation schedules.
  - Section 5.2: 1D unsteady Euler equations in space-time form,
    moving-shock jump speed, and Sod-to-blast parametrized Riemann sweep data.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set
open scoped Matrix.Norms.Elementwise NNReal Topology

namespace Papers.arxiv_2304_11427

/-! ### 1. Steady d-Dimensional Compressible Euler Equations & Ideal-Gas Closures -/

/-- Fluid mass density `ρ = U₀` extracted from a conservative Euler state `U : Fin (d + 2) → ℝ`. -/
def eulerDensity {d : ℕ} (U : Fin (d + 2) → ℝ) : ℝ := U 0
lemma eulerDensity_def {d : ℕ} (U : Fin (d + 2) → ℝ) : eulerDensity U = U 0 := by rfl
@[simp, grind =] lemma eulerDensity_apply {d : ℕ} (U : Fin (d + 2) → ℝ) :
    eulerDensity U = U 0 := by rfl

/-- Fluid momentum vector `(ρ v)ᵢ = U_{i+1}` extracted from a conservative Euler state `U`. -/
def eulerMomentum {d : ℕ} (U : Fin (d + 2) → ℝ) : Fin d → ℝ :=
  fun i ↦ U (Fin.succ (Fin.castSucc i))
lemma eulerMomentum_def {d : ℕ} (U : Fin (d + 2) → ℝ) :
    eulerMomentum U = fun i ↦ U (Fin.succ (Fin.castSucc i)) := by rfl
@[simp, grind =] lemma eulerMomentum_apply {d : ℕ} (U : Fin (d + 2) → ℝ) (i : Fin d) :
    eulerMomentum U i = U (Fin.succ (Fin.castSucc i)) := by rfl

/-- Total energy density `ρ E = U_{d+1}` extracted from a conservative Euler state `U`. -/
def eulerTotalEnergyDensity {d : ℕ} (U : Fin (d + 2) → ℝ) : ℝ := U (Fin.last (d + 1))
lemma eulerTotalEnergyDensity_def {d : ℕ} (U : Fin (d + 2) → ℝ) :
    eulerTotalEnergyDensity U = U (Fin.last (d + 1)) := by rfl
@[simp, grind =] lemma eulerTotalEnergyDensity_apply {d : ℕ} (U : Fin (d + 2) → ℝ) :
    eulerTotalEnergyDensity U = U (Fin.last (d + 1)) := by rfl

/-- Velocity vector `v = ρ⁻¹ • (ρ v)` recovered from a conservative Euler state `U`. -/
noncomputable def eulerVelocity {d : ℕ} (U : Fin (d + 2) → ℝ) : Fin d → ℝ :=
  (eulerDensity U)⁻¹ • eulerMomentum U
lemma eulerVelocity_def {d : ℕ} (U : Fin (d + 2) → ℝ) :
    eulerVelocity U = (eulerDensity U)⁻¹ • eulerMomentum U := by rfl
@[simp, grind =] lemma eulerVelocity_apply {d : ℕ} (U : Fin (d + 2) → ℝ) (i : Fin d) :
    eulerVelocity U i = (eulerDensity U)⁻¹ * eulerMomentum U i := by rfl

/-- Specific total energy `E = (ρ E) / ρ` recovered from a conservative Euler state `U`. -/
noncomputable def eulerSpecificTotalEnergy {d : ℕ} (U : Fin (d + 2) → ℝ) : ℝ :=
  eulerTotalEnergyDensity U / eulerDensity U
lemma eulerSpecificTotalEnergy_def {d : ℕ} (U : Fin (d + 2) → ℝ) :
    eulerSpecificTotalEnergy U = eulerTotalEnergyDensity U / eulerDensity U := by rfl
@[simp, grind =] lemma eulerSpecificTotalEnergy_apply {d : ℕ} (U : Fin (d + 2) → ℝ) :
    eulerSpecificTotalEnergy U = eulerTotalEnergyDensity U / eulerDensity U := by rfl

/-- Conservative Euler state `[ρ, ρ v, ρ E]` assembled from density `ρ`, velocity `v`, and specific
total energy `E`. -/
def eulerConsState {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) : Fin (d + 2) → ℝ :=
  Fin.cases ρ (Fin.lastCases (ρ * E) (fun i ↦ ρ * v i))
lemma eulerConsState_def {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) :
    eulerConsState ρ v E = Fin.cases ρ (Fin.lastCases (ρ * E) (fun i ↦ ρ * v i)) := by rfl
@[simp, grind =] lemma eulerConsState_zero {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) :
    eulerConsState ρ v E 0 = ρ := by rfl
@[simp, grind =] lemma eulerConsState_succ_castSucc {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ)
    (E : ℝ) (i : Fin d) : eulerConsState ρ v E (Fin.succ (Fin.castSucc i)) = ρ * v i := by
  rw [eulerConsState_def]; dsimp only; rw [Fin.cases_succ, Fin.lastCases_castSucc]
@[simp, grind =] lemma eulerConsState_last {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) :
    eulerConsState ρ v E (Fin.last (d + 1)) = ρ * E := by
  rw [eulerConsState_def, ← Fin.succ_last]; dsimp only; rw [Fin.cases_succ, Fin.lastCases_last]

/-- Thermal ideal-gas equation of state `P = ρ R T`. -/
def idealGasPressure (R_gas ρ T : ℝ) : ℝ := ρ * R_gas * T
lemma idealGasPressure_def (R_gas ρ T : ℝ) : idealGasPressure R_gas ρ T = ρ * R_gas * T := by rfl
@[simp, grind =] lemma idealGasPressure_apply (R_gas ρ T : ℝ) :
    idealGasPressure R_gas ρ T = ρ * R_gas * T := by rfl

/-- Caloric ideal-gas equation of state `e = P / ((γ - 1) ρ)`. -/
noncomputable def idealGasInternalEnergy (γ ρ P : ℝ) : ℝ := P / ((γ - 1) * ρ)
lemma idealGasInternalEnergy_def (γ ρ P : ℝ) :
    idealGasInternalEnergy γ ρ P = P / ((γ - 1) * ρ) := by rfl
@[simp, grind =] lemma idealGasInternalEnergy_apply (γ ρ P : ℝ) :
    idealGasInternalEnergy γ ρ P = P / ((γ - 1) * ρ) := by rfl

/-- Squared frozen sound speed `c² = γ P / ρ`. -/
noncomputable def soundSpeedSq (γ ρ P : ℝ) : ℝ := γ * P / ρ
lemma soundSpeedSq_def (γ ρ P : ℝ) : soundSpeedSq γ ρ P = γ * P / ρ := by rfl
@[simp, grind =] lemma soundSpeedSq_apply (γ ρ P : ℝ) :
    soundSpeedSq γ ρ P = γ * P / ρ := by rfl

/-- Frozen sound speed `c = √(γ P / ρ)`. -/
noncomputable def soundSpeed (γ ρ P : ℝ) : ℝ := Real.sqrt (soundSpeedSq γ ρ P)
lemma soundSpeed_def (γ ρ P : ℝ) : soundSpeed γ ρ P = Real.sqrt (soundSpeedSq γ ρ P) := by rfl
@[simp, grind =] lemma soundSpeed_apply (γ ρ P : ℝ) :
    soundSpeed γ ρ P = Real.sqrt (soundSpeedSq γ ρ P) := by rfl

/-- Local Mach number `M = √(v · v) / c`. -/
noncomputable def machNumber {d : ℕ} (γ ρ P : ℝ) (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (dotProduct v v) / soundSpeed γ ρ P
lemma machNumber_def {d : ℕ} (γ ρ P : ℝ) (v : Fin d → ℝ) :
    machNumber γ ρ P v = Real.sqrt (dotProduct v v) / soundSpeed γ ρ P := by rfl
@[simp, grind =] lemma machNumber_apply {d : ℕ} (γ ρ P : ℝ) (v : Fin d → ℝ) :
    machNumber γ ρ P v = Real.sqrt (dotProduct v v) / soundSpeed γ ρ P := by rfl

/-- Specific total energy `E = e + (v · v) / 2`. -/
noncomputable def specificTotalEnergy {d : ℕ} (e : ℝ) (v : Fin d → ℝ) : ℝ := e + dotProduct v v / 2
lemma specificTotalEnergy_def {d : ℕ} (e : ℝ) (v : Fin d → ℝ) :
    specificTotalEnergy e v = e + dotProduct v v / 2 := by rfl
@[simp, grind =] lemma specificTotalEnergy_apply {d : ℕ} (e : ℝ) (v : Fin d → ℝ) :
    specificTotalEnergy e v = e + dotProduct v v / 2 := by rfl

/-- Total enthalpy `H = (ρ E + P) / ρ`. -/
noncomputable def totalEnthalpy (ρ E P : ℝ) : ℝ := (ρ * E + P) / ρ
lemma totalEnthalpy_def (ρ E P : ℝ) : totalEnthalpy ρ E P = (ρ * E + P) / ρ := by rfl
@[simp, grind =] lemma totalEnthalpy_apply (ρ E P : ℝ) :
    totalEnthalpy ρ E P = (ρ * E + P) / ρ := by rfl

/-- Ideal-gas pressure recovered from conservative variables:
`P = (γ - 1) * (ρ E - (ρ v · ρ v) / (2 ρ))`. -/
noncomputable def eulerPressure {d : ℕ} (γ : ℝ) (U : Fin (d + 2) → ℝ) : ℝ :=
  (γ - 1) * (eulerTotalEnergyDensity U -
    dotProduct (eulerMomentum U) (eulerMomentum U) / (2 * eulerDensity U))
lemma eulerPressure_def {d : ℕ} (γ : ℝ) (U : Fin (d + 2) → ℝ) :
    eulerPressure γ U = (γ - 1) * (eulerTotalEnergyDensity U -
      dotProduct (eulerMomentum U) (eulerMomentum U) / (2 * eulerDensity U)) := by rfl
@[simp, grind =] lemma eulerPressure_apply {d : ℕ} (γ : ℝ) (U : Fin (d + 2) → ℝ) :
    eulerPressure γ U = (γ - 1) * (eulerTotalEnergyDensity U -
      dotProduct (eulerMomentum U) (eulerMomentum U) / (2 * eulerDensity U)) := by rfl

@[grind =] theorem eulerDensity_eulerConsState {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) :
    eulerDensity (eulerConsState ρ v E) = ρ := by rfl

@[simp, grind =] theorem eulerMomentum_eulerConsState {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) :
    eulerMomentum (eulerConsState ρ v E) = ρ • v := by ext i; simp
@[grind =] theorem eulerTotalEnergyDensity_eulerConsState {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ)
    (E : ℝ) : eulerTotalEnergyDensity (eulerConsState ρ v E) = ρ * E := eulerConsState_last ρ v E
@[simp] theorem eulerVelocity_eulerConsState {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) (v : Fin d → ℝ)
    (E : ℝ) : eulerVelocity (eulerConsState ρ v E) = v := by ext i; simp [hρ]
theorem eulerSpecificTotalEnergy_eulerConsState {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : Fin d → ℝ) (E : ℝ) : eulerSpecificTotalEnergy (eulerConsState ρ v E) = E := by
  simp [eulerSpecificTotalEnergy_apply, hρ]

/-- Exact reconstruction of any conservative Euler state with nonzero density from `(ρ, v, E)`. -/
theorem eulerConsState_recover {d : ℕ} {U : Fin (d + 2) → ℝ} (hρ : eulerDensity U ≠ 0) :
    eulerConsState (eulerDensity U) (eulerVelocity U) (eulerSpecificTotalEnergy U) = U := by
  ext r; refine Fin.cases rfl (Fin.lastCases ?_ ?_) r
  · rw [Fin.succ_last, eulerConsState_last, eulerSpecificTotalEnergy_apply, mul_div_cancel₀ _ hρ]
    rfl
  · intro i
    rw [eulerConsState_succ_castSucc, eulerVelocity_apply, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
    rfl

/-- Round-trip pressure recovery from conservative variables under ideal-gas closure. -/
theorem eulerPressure_eulerConsState {d : ℕ} {γ ρ P : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0)
    (v : Fin d → ℝ) :
    eulerPressure γ (eulerConsState ρ v (specificTotalEnergy (idealGasInternalEnergy γ ρ P) v)) =
      P := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [eulerPressure_apply, eulerTotalEnergyDensity_eulerConsState, eulerMomentum_eulerConsState,
    eulerDensity_eulerConsState, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    specificTotalEnergy_apply, idealGasInternalEnergy_apply]
  field_simp [hγ1, hρ]; ring

private lemma dotProduct_self_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Positivity of `soundSpeedSq` for `0 < γ`, `0 < ρ`, `0 < P`. -/
theorem soundSpeedSq_pos {γ ρ P : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (hP : 0 < P) :
    0 < soundSpeedSq γ ρ P := div_pos (mul_pos hγ hP) hρ

/-- Positivity of `soundSpeed` for `0 < γ`, `0 < ρ`, `0 < P`. -/
theorem soundSpeed_pos {γ ρ P : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (hP : 0 < P) :
    0 < soundSpeed γ ρ P := Real.sqrt_pos.mpr (soundSpeedSq_pos hγ hρ hP)

/-- Square of `soundSpeed` for `0 ≤ γ`, `0 < ρ`, `0 ≤ P`. -/
theorem soundSpeed_sq {γ ρ P : ℝ} (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hP : 0 ≤ P) :
    soundSpeed γ ρ P ^ 2 = soundSpeedSq γ ρ P :=
  Real.sq_sqrt (div_nonneg (mul_nonneg hγ hP) hρ.le)

/-- Square of `machNumber` relates velocity norm squared to sound speed squared. -/
theorem machNumber_sq {d : ℕ} {γ ρ P : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (hP : 0 < P)
    (v : Fin d → ℝ) : machNumber γ ρ P v ^ 2 = dotProduct v v / soundSpeedSq γ ρ P := by
  rw [machNumber_apply, div_pow, Real.sq_sqrt (dotProduct_self_nonneg v),
    soundSpeed_sq hγ.le hρ hP.le]

/-- Ideal-gas total enthalpy in primitive and Mach-number forms:
`H = (γ / (γ - 1)) (P / ρ) + (v · v) / 2 = (c² / (γ - 1)) (1 + ((γ - 1) / 2) M²)`. -/
theorem totalEnthalpy_eq {d : ℕ} {γ ρ P : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (hP : 0 < P)
    (v : Fin d → ℝ) :
    totalEnthalpy ρ (specificTotalEnergy (idealGasInternalEnergy γ ρ P) v) P =
        γ / (γ - 1) * (P / ρ) + dotProduct v v / 2 ∧
      totalEnthalpy ρ (specificTotalEnergy (idealGasInternalEnergy γ ρ P) v) P =
        soundSpeed γ ρ P ^ 2 / (γ - 1) * (1 + (γ - 1) / 2 * machNumber γ ρ P v ^ 2) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have h1 : totalEnthalpy ρ (specificTotalEnergy (idealGasInternalEnergy γ ρ P) v) P =
      γ / (γ - 1) * (P / ρ) + dotProduct v v / 2 := by
    rw [totalEnthalpy_apply, specificTotalEnergy_apply, idealGasInternalEnergy_apply]
    field_simp [hγ1, hρ.ne']; ring
  refine ⟨h1, ?_⟩
  rw [h1, soundSpeed_sq hγ0.le hρ hP.le, machNumber_sq hγ0 hρ hP v, soundSpeedSq_apply]
  field_simp [hγ0.ne', hγ1, hρ.ne', hP.ne']

/-- Steady `d`-dimensional compressible Euler physical flux matrix
`F(U) : Matrix (Fin (d + 2)) (Fin d) ℝ`. -/
noncomputable def eulerSteadyFlux {d : ℕ} (γ : ℝ) (U : Fin (d + 2) → ℝ) :
    Matrix (Fin (d + 2)) (Fin d) ℝ :=
  Matrix.of fun r j ↦ Fin.cases (eulerMomentum U j)
    (Fin.lastCases ((eulerTotalEnergyDensity U + eulerPressure γ U) * eulerVelocity U j)
      (fun i ↦ eulerMomentum U i * eulerVelocity U j +
        if i = j then eulerPressure γ U else 0)) r
lemma eulerSteadyFlux_def {d : ℕ} (γ : ℝ) (U : Fin (d + 2) → ℝ) :
    eulerSteadyFlux γ U = Matrix.of fun r j ↦ Fin.cases (eulerMomentum U j)
      (Fin.lastCases ((eulerTotalEnergyDensity U + eulerPressure γ U) * eulerVelocity U j)
        (fun i ↦ eulerMomentum U i * eulerVelocity U j +
          if i = j then eulerPressure γ U else 0)) r := by rfl
@[simp, grind =] lemma eulerSteadyFlux_zero {d : ℕ} (γ : ℝ) (U : Fin (d + 2) → ℝ) (j : Fin d) :
    eulerSteadyFlux γ U 0 j = eulerMomentum U j := by rfl
@[simp, grind =] lemma eulerSteadyFlux_mom {d : ℕ} (γ : ℝ) (U : Fin (d + 2) → ℝ) (i j : Fin d) :
    eulerSteadyFlux γ U (Fin.succ (Fin.castSucc i)) j =
      eulerMomentum U i * eulerVelocity U j + if i = j then eulerPressure γ U else 0 := by
  rw [eulerSteadyFlux_def, Matrix.of_apply, Fin.cases_succ, Fin.lastCases_castSucc]
@[simp, grind =] lemma eulerSteadyFlux_last {d : ℕ} (γ : ℝ) (U : Fin (d + 2) → ℝ) (j : Fin d) :
    eulerSteadyFlux γ U (Fin.last (d + 1)) j =
      (eulerTotalEnergyDensity U + eulerPressure γ U) * eulerVelocity U j := by
  rw [eulerSteadyFlux_def, Matrix.of_apply, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]

lemma eulerSteadyFlux_eulerConsState_zero {d : ℕ} (γ ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) (j : Fin d) :
    eulerSteadyFlux γ (eulerConsState ρ v E) 0 j = ρ * v j := by simp
lemma eulerSteadyFlux_eulerConsState_mom {d : ℕ} (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : Fin d → ℝ) (E : ℝ) (i j : Fin d) :
    eulerSteadyFlux γ (eulerConsState ρ v E) (Fin.succ (Fin.castSucc i)) j =
      ρ * v i * v j + if i = j then eulerPressure γ (eulerConsState ρ v E) else 0 := by
  simp [hρ]
lemma eulerSteadyFlux_eulerConsState_last {d : ℕ} (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : Fin d → ℝ) (E : ℝ) (j : Fin d) :
    eulerSteadyFlux γ (eulerConsState ρ v E) (Fin.last (d + 1)) j =
      (ρ * E + eulerPressure γ (eulerConsState ρ v E)) * v j := by simp [hρ]

private lemma fderiv_congr_open {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {x : Fin d → ℝ}
    (hx : x ∈ Ω) {f g : (Fin d → ℝ) → ℝ} (hfg : ∀ y ∈ Ω, f y = g y) (v : Fin d → ℝ) :
    fderiv ℝ f x v = fderiv ℝ g x v := by
  have hev : f =ᶠ[nhds x] g := Filter.eventually_of_mem (hΩ.mem_nhds hx) hfg
  rw [hev.fderiv_eq]

/-- Componentwise equivalence between `IsSteadyConservationSol (eulerSteadyFlux γ) 0 Ω U` and the
`d + 2` scalar steady Euler PDEs (mass, `d` momentum equations, and total energy) on an open
domain `Ω` with nonzero density. -/
theorem isSteadyConservationSol_eulerSteadyFlux_iff {d : ℕ} (γ : ℝ)
    {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {U : (Fin d → ℝ) → (Fin (d + 2) → ℝ)}
    (hρ : ∀ x ∈ Ω, eulerDensity (U x) ≠ 0) :
    IsSteadyConservationSol (eulerSteadyFlux γ) 0 Ω U ↔
      ∀ x ∈ Ω,
        (∑ j : Fin d,
          fderiv ℝ (fun y ↦ eulerDensity (U y) * eulerVelocity (U y) j) x (Pi.single j 1)) = 0 ∧
        (∀ i : Fin d,
          (∑ j : Fin d,
            fderiv ℝ (fun y ↦ eulerDensity (U y) * eulerVelocity (U y) i * eulerVelocity (U y) j +
              if i = j then eulerPressure γ (U y) else 0) x (Pi.single j 1)) = 0) ∧
        (∑ j : Fin d,
          fderiv ℝ (fun y ↦
            (eulerDensity (U y) * eulerSpecificTotalEnergy (U y) + eulerPressure γ (U y)) *
              eulerVelocity (U y) j) x (Pi.single j 1)) = 0 := by
  rw [isSteadyConservationSol_iff]; refine forall₂_congr fun x hx ↦ ?_
  have hmass : ∀ j : Fin d, fderiv ℝ (fun y ↦ eulerSteadyFlux γ (U y) 0 j) x (Pi.single j 1) =
      fderiv ℝ (fun y ↦ eulerDensity (U y) * eulerVelocity (U y) j) x (Pi.single j 1) :=
    fun j ↦ fderiv_congr_open hΩ hx (fun y hy ↦ by
      rw [eulerSteadyFlux_zero, eulerVelocity_apply, ← mul_assoc, mul_inv_cancel₀ (hρ y hy),
        one_mul]) _
  have hmom : ∀ i j : Fin d,
      fderiv ℝ (fun y ↦ eulerSteadyFlux γ (U y) (Fin.succ (Fin.castSucc i)) j) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦ eulerDensity (U y) * eulerVelocity (U y) i * eulerVelocity (U y) j +
          if i = j then eulerPressure γ (U y) else 0) x (Pi.single j 1) :=
    fun i j ↦ fderiv_congr_open hΩ hx (fun y hy ↦ by
      rw [eulerSteadyFlux_mom]; congr 2
      rw [eulerVelocity_apply, ← mul_assoc, mul_inv_cancel₀ (hρ y hy), one_mul]) _
  have hene : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ eulerSteadyFlux γ (U y) (Fin.last (d + 1)) j) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦
          (eulerDensity (U y) * eulerSpecificTotalEnergy (U y) + eulerPressure γ (U y)) *
            eulerVelocity (U y) j) x (Pi.single j 1) :=
    fun j ↦ fderiv_congr_open hΩ hx (fun y hy ↦ by
      rw [eulerSteadyFlux_last, eulerSpecificTotalEnergy_apply, mul_div_cancel₀ _ (hρ y hy)]) _
  constructor
  · intro h; refine ⟨?_, fun i ↦ ?_, ?_⟩
    · simpa only [matrixDiv_apply, Pi.zero_apply, hmass] using congrFun h 0
    · simpa only [matrixDiv_apply, Pi.zero_apply, hmom] using congrFun h (Fin.succ (Fin.castSucc i))
    · simpa only [matrixDiv_apply, Pi.zero_apply, hene] using congrFun h (Fin.last (d + 1))
  · rintro ⟨h0, hi, hlast⟩; ext r; simp only [matrixDiv_apply, Pi.zero_apply]
    refine Fin.cases ?_ (Fin.lastCases ?_ ?_) r
    · simpa only [hmass] using h0
    · rw [Fin.succ_last]; simpa only [hene] using hlast
    · intro i; simpa only [hmom] using hi i

/-- Primitive-variable form of the steady Euler conservation-law equivalence for fields
`(ρ, v, E, P)` satisfying the caloric ideal-gas state equation on an open domain `Ω`. -/
theorem isSteadyConservationSol_eulerConsState_iff {d : ℕ} {γ : ℝ} (hγ : γ ≠ 1)
    {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω)
    {ρ E P : (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    (hρ : ∀ x ∈ Ω, ρ x ≠ 0)
    (hE : ∀ x ∈ Ω, E x = specificTotalEnergy (idealGasInternalEnergy γ (ρ x) (P x)) (v x)) :
    IsSteadyConservationSol (eulerSteadyFlux γ) 0 Ω
        (fun y ↦ eulerConsState (ρ y) (v y) (E y)) ↔
      ∀ x ∈ Ω,
        (∑ j : Fin d, fderiv ℝ (fun y ↦ ρ y * v y j) x (Pi.single j 1)) = 0 ∧
        (∀ i : Fin d,
          (∑ j : Fin d,
            fderiv ℝ (fun y ↦ ρ y * v y i * v y j + if i = j then P y else 0) x
              (Pi.single j 1)) = 0) ∧
        (∑ j : Fin d, fderiv ℝ (fun y ↦ (ρ y * E y + P y) * v y j) x (Pi.single j 1)) = 0 := by
  have hdens : ∀ x ∈ Ω, eulerDensity (eulerConsState (ρ x) (v x) (E x)) ≠ 0 :=
    fun x hx ↦ by simpa using hρ x hx
  rw [isSteadyConservationSol_eulerSteadyFlux_iff γ hΩ hdens]
  refine forall₂_congr fun x hx ↦ ?_
  have hP : ∀ y ∈ Ω, eulerPressure γ (eulerConsState (ρ y) (v y) (E y)) = P y :=
    fun y hy ↦ by rw [hE y hy]; exact eulerPressure_eulerConsState hγ (hρ y hy) (v y)
  have hm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ eulerDensity (eulerConsState (ρ y) (v y) (E y)) *
          eulerVelocity (eulerConsState (ρ y) (v y) (E y)) j) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦ ρ y * v y j) x (Pi.single j 1) :=
    fun j ↦ fderiv_congr_open hΩ hx (fun y hy ↦ by
      rw [eulerDensity_eulerConsState, eulerVelocity_eulerConsState (hρ y hy)]) _
  have hmom : ∀ i j : Fin d, fderiv ℝ (fun y ↦ eulerDensity (eulerConsState (ρ y) (v y) (E y)) *
          eulerVelocity (eulerConsState (ρ y) (v y) (E y)) i *
          eulerVelocity (eulerConsState (ρ y) (v y) (E y)) j +
          if i = j then eulerPressure γ (eulerConsState (ρ y) (v y) (E y)) else 0) x
          (Pi.single j 1) =
        fderiv ℝ (fun y ↦ ρ y * v y i * v y j + if i = j then P y else 0) x (Pi.single j 1) :=
    fun i j ↦ fderiv_congr_open hΩ hx (fun y hy ↦ by
      rw [eulerDensity_eulerConsState, eulerVelocity_eulerConsState (hρ y hy), hP y hy]) _
  have hene : ∀ j : Fin d, fderiv ℝ (fun y ↦ (eulerDensity (eulerConsState (ρ y) (v y) (E y)) *
          eulerSpecificTotalEnergy (eulerConsState (ρ y) (v y) (E y)) +
          eulerPressure γ (eulerConsState (ρ y) (v y) (E y))) *
          eulerVelocity (eulerConsState (ρ y) (v y) (E y)) j) x (Pi.single j 1) =
        fderiv ℝ (fun y ↦ (ρ y * E y + P y) * v y j) x (Pi.single j 1) :=
    fun j ↦ fderiv_congr_open hΩ hx (fun y hy ↦ by
      rw [eulerDensity_eulerConsState, eulerSpecificTotalEnergy_eulerConsState (hρ y hy),
        eulerVelocity_eulerConsState (hρ y hy), hP y hy]) _
  simp only [hm, hmom, hene]

private lemma differentiableOn_eulerSteadyFlux_gen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (γ : ℝ) {Ω : Set E} {U : E → (Fin (d + 2) → ℝ)}
    (hU : DifferentiableOn ℝ U Ω) (hρ : ∀ x ∈ Ω, eulerDensity (U x) ≠ 0) :
    DifferentiableOn ℝ (fun x ↦ eulerSteadyFlux γ (U x)) Ω := by
  have hcomp : ∀ r : Fin (d + 2), DifferentiableOn ℝ (fun x ↦ U x r) Ω :=
    fun r ↦ (differentiableOn_pi.mp hU) r
  have hd : DifferentiableOn ℝ (fun x ↦ eulerDensity (U x)) Ω := hcomp 0
  have hm : ∀ i : Fin d, DifferentiableOn ℝ (fun x ↦ eulerMomentum (U x) i) Ω :=
    fun i ↦ hcomp (Fin.succ (Fin.castSucc i))
  have hE : DifferentiableOn ℝ (fun x ↦ eulerTotalEnergyDensity (U x)) Ω :=
    hcomp (Fin.last (d + 1))
  have hv : ∀ j : Fin d, DifferentiableOn ℝ (fun x ↦ eulerVelocity (U x) j) Ω :=
    fun j ↦ (hd.inv (fun x hx ↦ hρ x hx)).mul (hm j)
  have hP : DifferentiableOn ℝ (fun x ↦ eulerPressure γ (U x)) Ω := by
    have hdot : DifferentiableOn ℝ
        (fun x ↦ dotProduct (eulerMomentum (U x)) (eulerMomentum (U x))) Ω :=
      DifferentiableOn.fun_sum fun k _ ↦ (hm k).mul (hm k)
    have hq : DifferentiableOn ℝ (fun x ↦ dotProduct (eulerMomentum (U x)) (eulerMomentum (U x)) *
          (2 * eulerDensity (U x))⁻¹) Ω :=
      hdot.mul ((hd.const_mul 2).inv fun x hx ↦ mul_ne_zero two_ne_zero (hρ x hx))
    have hsub : DifferentiableOn ℝ (fun x ↦ eulerTotalEnergyDensity (U x) -
        dotProduct (eulerMomentum (U x)) (eulerMomentum (U x)) / (2 * eulerDensity (U x))) Ω := by
      simpa only [div_eq_mul_inv] using hE.fun_sub hq
    exact hsub.const_mul (γ - 1)
  refine differentiableOn_pi.mpr fun r ↦ differentiableOn_pi.mpr fun j ↦ ?_
  refine Fin.cases (by simpa using hm j) (Fin.lastCases ?_ ?_) r
  · rw [Fin.succ_last, show (fun x ↦ eulerSteadyFlux γ (U x) (Fin.last (d + 1)) j) =
        fun x ↦ (eulerTotalEnergyDensity (U x) + eulerPressure γ (U x)) * eulerVelocity (U x) j from
      funext fun x ↦ eulerSteadyFlux_last γ (U x) j]
    exact (hE.fun_add hP).fun_mul (hv j)
  · intro i
    rw [show (fun x ↦ eulerSteadyFlux γ (U x) (Fin.succ (Fin.castSucc i)) j) =
        fun x ↦ eulerMomentum (U x) i * eulerVelocity (U x) j +
          if i = j then eulerPressure γ (U x) else 0 from
      funext fun x ↦ eulerSteadyFlux_mom γ (U x) i j]
    refine ((hm i).mul (hv j)).fun_add ?_; split_ifs <;> [exact hP; exact differentiableOn_const 0]

/-- Differentiability of `eulerSteadyFlux γ (U x)` on `Ω` whenever `U` is differentiable on `Ω`
and `eulerDensity (U x) ≠ 0` on `Ω`. -/
theorem differentiableOn_eulerSteadyFlux {d : ℕ} (γ : ℝ) {Ω : Set (Fin d → ℝ)}
    {U : (Fin d → ℝ) → (Fin (d + 2) → ℝ)} (hU : DifferentiableOn ℝ U Ω)
    (hρ : ∀ x ∈ Ω, eulerDensity (U x) ≠ 0) :
    DifferentiableOn ℝ (fun x ↦ eulerSteadyFlux γ (U x)) Ω :=
  differentiableOn_eulerSteadyFlux_gen γ hU hρ

/-- Exact reference-domain equivalence for the steady `d`-dimensional compressible Euler
equations under any `C²` domain diffeomorphism `Gmap : Ω₀ → Ω`. -/
theorem isTransformedConservationSol_eulerSteadyFlux_iff {d : ℕ} (γ : ℝ)
    {Ω₀ Ω : Set (Fin d → ℝ)} {Gmap : (Fin d → ℝ) → (Fin d → ℝ)}
    {U : (Fin d → ℝ) → (Fin (d + 2) → ℝ)}
    (hΩ₀ : IsOpen Ω₀) (hΩ : IsOpen Ω) (hDiffeo : IsDomainDiffeo Ω₀ Ω Gmap)
    (hU : DifferentiableOn ℝ U Ω) (hρ : ∀ x ∈ Ω, eulerDensity (U x) ≠ 0) :
    IsTransformedConservationSol (eulerSteadyFlux γ) 0 Ω₀ Gmap (transformedSol Gmap U) ↔
      IsSteadyConservationSol (eulerSteadyFlux γ) 0 Ω U :=
  isTransformedConservationSol_iff_isSteadyConservationSol hΩ₀ hΩ hDiffeo
    (differentiableOn_eulerSteadyFlux γ hU hρ)

/-- Curved-mesh free-stream preservation for the steady compressible Euler equations: the reference
divergence of the transformed flux evaluated at any constant state `U_inf` vanishes pointwise at
every `C²` non-degenerate mesh point `X`. -/
theorem matrixDiv_transformedFlux_eulerSteadyFlux_const_eq_zero {d : ℕ} (γ : ℝ)
    (U_inf : Fin (d + 2) → ℝ) {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} {X : Fin d → ℝ}
    (hG : ContDiffAt ℝ 2 Gmap X) (hdet : jacobianDet Gmap X ≠ 0) :
    matrixDiv (fun Y ↦ transformedFlux (eulerSteadyFlux γ) U_inf (defGrad Gmap Y)) X = 0 :=
  matrixDiv_transformedFlux_const_eq_zero (eulerSteadyFlux γ) U_inf hG hdet

/-- Domain-wide free-stream preservation for `eulerSteadyFlux` on open reference domains. -/
theorem isTransformedConservationSol_eulerSteadyFlux_const {d : ℕ} (γ : ℝ)
    (U_inf : Fin (d + 2) → ℝ) {Ω₀ Ω : Set (Fin d → ℝ)} {Gmap : (Fin d → ℝ) → (Fin d → ℝ)}
    (hΩ₀ : IsOpen Ω₀) (hDiffeo : IsDomainDiffeo Ω₀ Ω Gmap) :
    IsTransformedConservationSol (eulerSteadyFlux γ) 0 Ω₀ Gmap (fun _ ↦ U_inf) :=
  isTransformedConservationSol_const (eulerSteadyFlux γ) hΩ₀ hDiffeo rfl

/-! ### 2. Normal-Shock Rankine–Hugoniot Jump, Rayleigh–Pitot Formula, and Mach Benchmarks -/

/-- Isentropic stagnation-to-static temperature ratio `T₀ / T = 1 + ((γ - 1) / 2) M²`. -/
noncomputable def stagnationTempRatio (γ M : ℝ) : ℝ := 1 + (γ - 1) / 2 * M ^ 2
lemma stagnationTempRatio_def (γ M : ℝ) :
    stagnationTempRatio γ M = 1 + (γ - 1) / 2 * M ^ 2 := by rfl
@[simp, grind =] lemma stagnationTempRatio_apply (γ M : ℝ) :
    stagnationTempRatio γ M = 1 + (γ - 1) / 2 * M ^ 2 := by rfl

/-- Rayleigh–Pitot downstream stagnation-to-upstream static pressure ratio
`p₀₂ / P_inf` across a normal shock at upstream Mach number `M`. -/
noncomputable def rayleighPitotRatio (γ M : ℝ) : ℝ :=
  (((γ + 1) * M ^ 2 / 2) ^ (γ / (γ - 1))) /
    ((2 * γ * M ^ 2 / (γ + 1) - (γ - 1) / (γ + 1)) ^ (1 / (γ - 1)))
lemma rayleighPitotRatio_def (γ M : ℝ) :
    rayleighPitotRatio γ M = (((γ + 1) * M ^ 2 / 2) ^ (γ / (γ - 1))) /
      ((2 * γ * M ^ 2 / (γ + 1) - (γ - 1) / (γ + 1)) ^ (1 / (γ - 1))) := by rfl
@[simp, grind =] lemma rayleighPitotRatio_apply (γ M : ℝ) :
    rayleighPitotRatio γ M = (((γ + 1) * M ^ 2 / 2) ^ (γ / (γ - 1))) /
      ((2 * γ * M ^ 2 / (γ + 1) - (γ - 1) / (γ + 1)) ^ (1 / (γ - 1))) := by rfl

/-- Isentropic stagnation pressure `p₀ = P * (1 + ((γ - 1) / 2) M²) ^ (γ / (γ - 1))`. -/
noncomputable def stagnationPressure (γ P M : ℝ) : ℝ :=
  P * (stagnationTempRatio γ M) ^ (γ / (γ - 1))
lemma stagnationPressure_def (γ P M : ℝ) :
    stagnationPressure γ P M = P * (stagnationTempRatio γ M) ^ (γ / (γ - 1)) := by rfl
@[simp, grind =] lemma stagnationPressure_apply (γ P M : ℝ) :
    stagnationPressure γ P M = P * (stagnationTempRatio γ M) ^ (γ / (γ - 1)) := by rfl

/-- Normal-shock Rankine–Hugoniot density ratio `ρ₂ / ρ₁ = (γ + 1) M² / ((γ - 1) M² + 2)`. -/
noncomputable def normalShockDensityRatio (γ M : ℝ) : ℝ :=
  (γ + 1) * M ^ 2 / ((γ - 1) * M ^ 2 + 2)
lemma normalShockDensityRatio_def (γ M : ℝ) :
    normalShockDensityRatio γ M = (γ + 1) * M ^ 2 / ((γ - 1) * M ^ 2 + 2) := by rfl
@[simp, grind =] lemma normalShockDensityRatio_apply (γ M : ℝ) :
    normalShockDensityRatio γ M = (γ + 1) * M ^ 2 / ((γ - 1) * M ^ 2 + 2) := by rfl

/-- Normal-shock Rankine–Hugoniot pressure ratio `P₂ / P₁ = (2 γ M² - (γ - 1)) / (γ + 1)`. -/
noncomputable def normalShockPressureRatio (γ M : ℝ) : ℝ :=
  (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1)
lemma normalShockPressureRatio_def (γ M : ℝ) :
    normalShockPressureRatio γ M = (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1) := by rfl
@[simp, grind =] lemma normalShockPressureRatio_apply (γ M : ℝ) :
    normalShockPressureRatio γ M = (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1) := by rfl

/-- Squared downstream Mach number `M₂² = ((γ - 1) M₁² + 2) / (2 γ M₁² - (γ - 1))`
across a normal shock. -/
noncomputable def normalShockDownstreamMachSq (γ M : ℝ) : ℝ :=
  ((γ - 1) * M ^ 2 + 2) / (2 * γ * M ^ 2 - (γ - 1))
lemma normalShockDownstreamMachSq_def (γ M : ℝ) :
    normalShockDownstreamMachSq γ M =
      ((γ - 1) * M ^ 2 + 2) / (2 * γ * M ^ 2 - (γ - 1)) := by rfl
@[simp, grind =] lemma normalShockDownstreamMachSq_apply (γ M : ℝ) :
    normalShockDownstreamMachSq γ M =
      ((γ - 1) * M ^ 2 + 2) / (2 * γ * M ^ 2 - (γ - 1)) := by rfl

/-- Strictly positive density compression ratio `1 < normalShockDensityRatio γ M` for `γ > 1`
and `M > 1`. -/
theorem normalShockDensityRatio_gt_one {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    1 < normalShockDensityRatio γ M := by
  have hM2 : 1 < M ^ 2 := by nlinarith
  have hden : 0 < (γ - 1) * M ^ 2 + 2 := by nlinarith
  rw [normalShockDensityRatio_def, one_lt_div hden]; nlinarith

/-- Strong-shock compression upper bound `normalShockDensityRatio γ M < (γ + 1) / (γ - 1)`. -/
theorem normalShockDensityRatio_lt_limit {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    normalShockDensityRatio γ M < (γ + 1) / (γ - 1) := by
  have hden : 0 < (γ - 1) * M ^ 2 + 2 := by positivity
  rw [normalShockDensityRatio_def, div_lt_div_iff₀ hden (sub_pos.mpr hγ)]; nlinarith

/-- Strictly positive pressure jump ratio `1 < normalShockPressureRatio γ M` for `γ > 1`
and `M > 1`. -/
theorem normalShockPressureRatio_gt_one {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    1 < normalShockPressureRatio γ M := by
  have hM2 : 1 < M ^ 2 := by nlinarith
  rw [normalShockPressureRatio_def, one_lt_div (by linarith)]; nlinarith

/-- Downstream squared Mach number lies strictly in `(0, 1)` for `γ > 1` and `M > 1`. -/
theorem normalShockDownstreamMachSq_mem_Ioo {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    0 < normalShockDownstreamMachSq γ M ∧ normalShockDownstreamMachSq γ M < 1 := by
  have hM2 : 1 < M ^ 2 := by nlinarith
  have hnum : 0 < (γ - 1) * M ^ 2 + 2 := by nlinarith
  have hden : 0 < 2 * γ * M ^ 2 - (γ - 1) := by nlinarith
  rw [normalShockDownstreamMachSq_def]
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by nlinarith)⟩

/-- Normal-shock upstream velocity along `Pi.single 0 1` in `d + 1` dimensions. -/
noncomputable def normalShockUpstreamVel (d : ℕ) (γ ρ₁ P₁ M₁ : ℝ) : Fin (d + 1) → ℝ :=
  (M₁ * soundSpeed γ ρ₁ P₁) • Pi.single 0 1

/-- Normal-shock downstream velocity along `Pi.single 0 1`, scaled by
`(normalShockDensityRatio)⁻¹`. -/
noncomputable def normalShockDownstreamVel (d : ℕ) (γ ρ₁ P₁ M₁ : ℝ) : Fin (d + 1) → ℝ :=
  (normalShockDensityRatio γ M₁)⁻¹ • normalShockUpstreamVel d γ ρ₁ P₁ M₁

/-- Upstream conservative state for a normal shock along `Pi.single 0 1`. -/
noncomputable def normalShockUpstreamState (d : ℕ) (γ ρ₁ P₁ M₁ : ℝ) : Fin (d + 1 + 2) → ℝ :=
  let v₁ := normalShockUpstreamVel d γ ρ₁ P₁ M₁
  eulerConsState ρ₁ v₁ (specificTotalEnergy (idealGasInternalEnergy γ ρ₁ P₁) v₁)

/-- Downstream conservative state for a normal shock along `Pi.single 0 1`. -/
noncomputable def normalShockDownstreamState (d : ℕ) (γ ρ₁ P₁ M₁ : ℝ) : Fin (d + 1 + 2) → ℝ :=
  let ρ₂ := ρ₁ * normalShockDensityRatio γ M₁
  let P₂ := P₁ * normalShockPressureRatio γ M₁
  let v₂ := normalShockDownstreamVel d γ ρ₁ P₁ M₁
  eulerConsState ρ₂ v₂ (specificTotalEnergy (idealGasInternalEnergy γ ρ₂ P₂) v₂)

lemma normalShockUpstreamVel_zero (d : ℕ) (γ ρ₁ P₁ M₁ : ℝ) :
    normalShockUpstreamVel d γ ρ₁ P₁ M₁ 0 = M₁ * soundSpeed γ ρ₁ P₁ := by
  simp [normalShockUpstreamVel]
lemma normalShockUpstreamVel_of_ne (d : ℕ) (γ ρ₁ P₁ M₁ : ℝ) {i : Fin (d + 1)} (hi : i ≠ 0) :
    normalShockUpstreamVel d γ ρ₁ P₁ M₁ i = 0 := by simp [normalShockUpstreamVel, hi]
lemma dotProduct_normalShockUpstreamVel (d : ℕ) (γ ρ₁ P₁ M₁ : ℝ) :
    dotProduct (normalShockUpstreamVel d γ ρ₁ P₁ M₁) (normalShockUpstreamVel d γ ρ₁ P₁ M₁) =
      (M₁ * soundSpeed γ ρ₁ P₁) ^ 2 := by
  simp only [normalShockUpstreamVel, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
    Pi.smul_apply, Pi.single_eq_same]; ring

/-- Upstream Mach number of `normalShockUpstreamVel` equals `M₁`. -/
theorem machNumber_normalShockUpstream (d : ℕ) {γ ρ₁ P₁ M₁ : ℝ}
    (hγ : 0 < γ) (hρ₁ : 0 < ρ₁) (hP₁ : 0 < P₁) (hM₁ : 0 ≤ M₁) :
    machNumber γ ρ₁ P₁ (normalShockUpstreamVel d γ ρ₁ P₁ M₁) = M₁ := by
  have hc := soundSpeed_pos hγ hρ₁ hP₁
  rw [machNumber_apply, dotProduct_normalShockUpstreamVel, Real.sqrt_sq (mul_nonneg hM₁ hc.le),
    mul_div_cancel_right₀ _ hc.ne']

/-- Subsonic downstream Mach number across a supersonic normal shock:
`M₂ = √(normalShockDownstreamMachSq γ M₁) < 1`. -/
theorem machNumber_normalShockDownstream (d : ℕ) {γ ρ₁ P₁ M₁ : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hP₁ : 0 < P₁) (hM₁ : 1 < M₁) :
    machNumber γ (ρ₁ * normalShockDensityRatio γ M₁) (P₁ * normalShockPressureRatio γ M₁)
        (normalShockDownstreamVel d γ ρ₁ P₁ M₁) = Real.sqrt (normalShockDownstreamMachSq γ M₁) ∧
      machNumber γ (ρ₁ * normalShockDensityRatio γ M₁) (P₁ * normalShockPressureRatio γ M₁)
        (normalShockDownstreamVel d γ ρ₁ P₁ M₁) < 1 := by
  have hγ0 : 0 < γ := by linarith
  have hM2 : 1 < M₁ ^ 2 := by nlinarith
  have hγp : γ + 1 ≠ 0 := by linarith
  have hden1 : (γ - 1) * M₁ ^ 2 + 2 ≠ 0 := by nlinarith
  have hden2 : 2 * γ * M₁ ^ 2 - (γ - 1) ≠ 0 := by nlinarith
  have hM0 : M₁ ≠ 0 := by linarith
  have hratio : dotProduct (normalShockDownstreamVel d γ ρ₁ P₁ M₁)
      (normalShockDownstreamVel d γ ρ₁ P₁ M₁) /
      soundSpeedSq γ (ρ₁ * normalShockDensityRatio γ M₁)
        (P₁ * normalShockPressureRatio γ M₁) = normalShockDownstreamMachSq γ M₁ := by
    rw [normalShockDownstreamVel, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_normalShockUpstreamVel, soundSpeedSq_apply, mul_pow,
      soundSpeed_sq hγ0.le hρ₁ hP₁.le, soundSpeedSq_apply, normalShockDensityRatio_apply,
      normalShockPressureRatio_apply, normalShockDownstreamMachSq_apply]
    field_simp [hγ0.ne', hρ₁.ne', hP₁.ne', hγp, hden1, hden2, hM0]
  have heq : machNumber γ (ρ₁ * normalShockDensityRatio γ M₁) (P₁ * normalShockPressureRatio γ M₁)
      (normalShockDownstreamVel d γ ρ₁ P₁ M₁) = Real.sqrt (normalShockDownstreamMachSq γ M₁) := by
    rw [machNumber_apply, soundSpeed_apply, ← Real.sqrt_div (dotProduct_self_nonneg _), hratio]
  exact ⟨heq, heq ▸ (Real.sqrt_one ▸ Real.sqrt_lt_sqrt
    (normalShockDownstreamMachSq_mem_Ioo hγ hM₁).1.le
    (normalShockDownstreamMachSq_mem_Ioo hγ hM₁).2)⟩

/-- Total enthalpy invariance across a Rankine–Hugoniot normal shock: `H₂ = H₁`. -/
theorem totalEnthalpy_normalShock_eq (d : ℕ) {γ ρ₁ P₁ M₁ : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hP₁ : 0 < P₁) (hM₁ : 1 < M₁) :
    let ρ₂ := ρ₁ * normalShockDensityRatio γ M₁
    let P₂ := P₁ * normalShockPressureRatio γ M₁
    let v₁ := normalShockUpstreamVel d γ ρ₁ P₁ M₁
    let v₂ := normalShockDownstreamVel d γ ρ₁ P₁ M₁
    totalEnthalpy ρ₂ (specificTotalEnergy (idealGasInternalEnergy γ ρ₂ P₂) v₂) P₂ =
      totalEnthalpy ρ₁ (specificTotalEnergy (idealGasInternalEnergy γ ρ₁ P₁) v₁) P₁ := by
  intro ρ₂ P₂ v₁ v₂
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hρ₂ : 0 < ρ₂ := mul_pos hρ₁ (lt_trans zero_lt_one (normalShockDensityRatio_gt_one hγ hM₁))
  have hP₂ : 0 < P₂ := mul_pos hP₁ (lt_trans zero_lt_one (normalShockPressureRatio_gt_one hγ hM₁))
  rw [(totalEnthalpy_eq hγ hρ₂ hP₂ v₂).1, (totalEnthalpy_eq hγ hρ₁ hP₁ v₁).1,
    show dotProduct v₂ v₂ = (normalShockDensityRatio γ M₁)⁻¹ ^ 2 * dotProduct v₁ v₁ by
      rw [show v₂ = (normalShockDensityRatio γ M₁)⁻¹ • v₁ from rfl, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring,
    show dotProduct v₁ v₁ = M₁ ^ 2 * (γ * P₁ / ρ₁) by
      rw [dotProduct_normalShockUpstreamVel, mul_pow, soundSpeed_sq hγ0.le hρ₁ hP₁.le,
        soundSpeedSq_apply]]
  dsimp only [ρ₂, P₂]
  rw [normalShockDensityRatio_apply, normalShockPressureRatio_apply]
  have hγp : γ + 1 ≠ 0 := by linarith
  have hden1 : (γ - 1) * M₁ ^ 2 + 2 ≠ 0 := by nlinarith
  have hM0 : M₁ ≠ 0 := by linarith
  field_simp [hγ1, hρ₁.ne', hγp, hden1, hM0]; ring

/-- Stagnation temperature invariance `T₂ * (1 + (γ - 1)/2 * M₂²) = T₁ * (1 + (γ - 1)/2 * M₁²)`
across a normal shock for an ideal gas with specific gas constant `R_gas > 0`. -/
theorem stagnationTemp_normalShock_eq (d : ℕ) {γ R_gas ρ₁ P₁ T₁ T₂ M₁ : ℝ}
    (hγ : 1 < γ) (hR : 0 < R_gas) (hρ₁ : 0 < ρ₁) (hP₁ : 0 < P₁) (hM₁ : 1 < M₁)
    (hEOS₁ : P₁ = idealGasPressure R_gas ρ₁ T₁)
    (hEOS₂ : P₁ * normalShockPressureRatio γ M₁ =
      idealGasPressure R_gas (ρ₁ * normalShockDensityRatio γ M₁) T₂) :
    let M₂ := machNumber γ (ρ₁ * normalShockDensityRatio γ M₁)
      (P₁ * normalShockPressureRatio γ M₁) (normalShockDownstreamVel d γ ρ₁ P₁ M₁)
    T₂ * stagnationTempRatio γ M₂ = T₁ * stagnationTempRatio γ M₁ := by
  intro M₂
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hr : 0 < normalShockDensityRatio γ M₁ :=
    lt_trans zero_lt_one (normalShockDensityRatio_gt_one hγ hM₁)
  have hρ₂ : 0 < ρ₁ * normalShockDensityRatio γ M₁ := mul_pos hρ₁ hr
  have hP₂ : 0 < P₁ * normalShockPressureRatio γ M₁ :=
    mul_pos hP₁ (lt_trans zero_lt_one (normalShockPressureRatio_gt_one hγ hM₁))
  have hH := totalEnthalpy_normalShock_eq d hγ hρ₁ hP₁ hM₁
  dsimp only at hH
  rw [(totalEnthalpy_eq hγ hρ₂ hP₂ _).2, (totalEnthalpy_eq hγ hρ₁ hP₁ _).2,
    show soundSpeed γ ρ₁ P₁ ^ 2 = γ * R_gas * T₁ by
      rw [soundSpeed_sq hγ0.le hρ₁ hP₁.le, soundSpeedSq_apply, hEOS₁, idealGasPressure_apply]
      field_simp [hρ₁.ne'],
    show soundSpeed γ (ρ₁ * normalShockDensityRatio γ M₁)
        (P₁ * normalShockPressureRatio γ M₁) ^ 2 = γ * R_gas * T₂ by
      rw [soundSpeed_sq hγ0.le hρ₂ hP₂.le, soundSpeedSq_apply, hEOS₂, idealGasPressure_apply]
      field_simp [hρ₁.ne', hr.ne'],
    machNumber_normalShockUpstream d hγ0 hρ₁ hP₁ (by linarith : 0 ≤ M₁)] at hH
  change γ * R_gas * T₂ / (γ - 1) * stagnationTempRatio γ M₂ =
      γ * R_gas * T₁ / (γ - 1) * stagnationTempRatio γ M₁ at hH
  exact mul_left_cancel₀ (div_ne_zero (mul_pos hγ0 hR).ne' hγ1) (by
    linarith [show γ * R_gas * T₂ / (γ - 1) * stagnationTempRatio γ M₂ =
        (γ * R_gas / (γ - 1)) * (T₂ * stagnationTempRatio γ M₂) by ring,
      show γ * R_gas * T₁ / (γ - 1) * stagnationTempRatio γ M₁ =
        (γ * R_gas / (γ - 1)) * (T₁ * stagnationTempRatio γ M₁) by ring])

/-- Exact steady Euler Rankine–Hugoniot jump satisfaction across a normal shock along
`Pi.single 0 1` for `1 < γ`, `0 < ρ₁`, `0 < P₁`, `1 < M₁`, together with `U₂ ≠ U₁`. -/
theorem isSteadyRankineHugoniot_normalShock (d : ℕ) {γ ρ₁ P₁ M₁ : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hP₁ : 0 < P₁) (hM₁ : 1 < M₁) :
    IsSteadyRankineHugoniot (eulerSteadyFlux γ) (normalShockDownstreamState d γ ρ₁ P₁ M₁)
        (normalShockUpstreamState d γ ρ₁ P₁ M₁) (Pi.single 0 1) ∧
      normalShockDownstreamState d γ ρ₁ P₁ M₁ ≠ normalShockUpstreamState d γ ρ₁ P₁ M₁ := by
  let ρ₂ := ρ₁ * normalShockDensityRatio γ M₁; let P₂ := P₁ * normalShockPressureRatio γ M₁
  let v₁ := normalShockUpstreamVel d γ ρ₁ P₁ M₁; let v₂ := normalShockDownstreamVel d γ ρ₁ P₁ M₁
  let E₁ := specificTotalEnergy (idealGasInternalEnergy γ ρ₁ P₁) v₁
  let E₂ := specificTotalEnergy (idealGasInternalEnergy γ ρ₂ P₂) v₂
  let U₁ := normalShockUpstreamState d γ ρ₁ P₁ M₁; let U₂ := normalShockDownstreamState d γ ρ₁ P₁ M₁
  have hγ0 : 0 < γ := by linarith
  have hr : 0 < normalShockDensityRatio γ M₁ :=
    lt_trans zero_lt_one (normalShockDensityRatio_gt_one hγ hM₁)
  have hρ₂ : 0 < ρ₂ := mul_pos hρ₁ hr
  have hPres₁ : eulerPressure γ U₁ = P₁ := eulerPressure_eulerConsState hγ.ne' hρ₁.ne' v₁
  have hPres₂ : eulerPressure γ U₂ = P₂ := eulerPressure_eulerConsState hγ.ne' hρ₂.ne' v₂
  have hc1_sq : soundSpeed γ ρ₁ P₁ ^ 2 = γ * P₁ / ρ₁ := by
    rw [soundSpeed_sq hγ0.le hρ₁ hP₁.le, soundSpeedSq_apply]
  have hmass_eq : ρ₂ * v₂ 0 = ρ₁ * v₁ 0 := by
    dsimp only [ρ₂, v₂, v₁]; rw [normalShockDownstreamVel, Pi.smul_apply, smul_eq_mul]
    field_simp [hr.ne']
  have hne : U₂ ≠ U₁ := fun heq ↦ by
    have h0 := congrFun heq 0
    dsimp only [U₂, U₁, normalShockDownstreamState, normalShockUpstreamState] at h0
    rw [eulerConsState_zero, eulerConsState_zero] at h0
    have : normalShockDensityRatio γ M₁ = 1 := mul_left_cancel₀ hρ₁.ne' (by simpa [ρ₂] using h0)
    linarith [normalShockDensityRatio_gt_one hγ hM₁]
  have hU₁ : U₁ = eulerConsState ρ₁ v₁ E₁ := rfl
  have hU₂ : U₂ = eulerConsState ρ₂ v₂ E₂ := rfl
  refine ⟨?_, hne⟩; rw [isSteadyRankineHugoniot_iff_mulVec_eq]; ext r
  simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply]
  refine Fin.cases ?_ (Fin.lastCases ?_ ?_) r
  · change eulerSteadyFlux γ U₂ 0 0 = eulerSteadyFlux γ U₁ 0 0
    rw [hU₂, hU₁, eulerSteadyFlux_eulerConsState_zero, eulerSteadyFlux_eulerConsState_zero]
    exact hmass_eq
  · rw [Fin.succ_last]
    change eulerSteadyFlux γ U₂ (Fin.last (d + 1 + 1)) 0 =
      eulerSteadyFlux γ U₁ (Fin.last (d + 1 + 1)) 0
    rw [show eulerSteadyFlux γ U₂ (Fin.last (d + 1 + 1)) 0 = (ρ₂ * E₂ + P₂) * v₂ 0 by
        rw [← hPres₂, hU₂, eulerSteadyFlux_eulerConsState_last γ hρ₂.ne'],
      show eulerSteadyFlux γ U₁ (Fin.last (d + 1 + 1)) 0 = (ρ₁ * E₁ + P₁) * v₁ 0 by
        rw [← hPres₁, hU₁, eulerSteadyFlux_eulerConsState_last γ hρ₁.ne']]
    have hH := totalEnthalpy_normalShock_eq d hγ hρ₁ hP₁ hM₁
    dsimp only [E₂, E₁, ρ₂, P₂, v₂, v₁] at hH ⊢
    rw [show ρ₂ * E₂ + P₂ = ρ₂ * totalEnthalpy ρ₂ E₂ P₂ by
        rw [totalEnthalpy_apply]; field_simp [hρ₂.ne'],
      show ρ₁ * E₁ + P₁ = ρ₁ * totalEnthalpy ρ₁ E₁ P₁ by
        rw [totalEnthalpy_apply]; field_simp [hρ₁.ne'], hH]
    calc
      ρ₂ * totalEnthalpy ρ₁ E₁ P₁ * v₂ 0 = totalEnthalpy ρ₁ E₁ P₁ * (ρ₂ * v₂ 0) := by ring
      _ = ρ₁ * totalEnthalpy ρ₁ E₁ P₁ * v₁ 0 := by rw [hmass_eq]; ring
  · intro i
    change eulerSteadyFlux γ U₂ (Fin.succ (Fin.castSucc i)) 0 =
      eulerSteadyFlux γ U₁ (Fin.succ (Fin.castSucc i)) 0
    rw [show eulerSteadyFlux γ U₂ (Fin.succ (Fin.castSucc i)) 0 =
        ρ₂ * v₂ i * v₂ 0 + if i = 0 then P₂ else 0 by
        rw [← hPres₂, hU₂, eulerSteadyFlux_eulerConsState_mom γ hρ₂.ne'],
      show eulerSteadyFlux γ U₁ (Fin.succ (Fin.castSucc i)) 0 =
        ρ₁ * v₁ i * v₁ 0 + if i = 0 then P₁ else 0 by
        rw [← hPres₁, hU₁, eulerSteadyFlux_eulerConsState_mom γ hρ₁.ne']]
    by_cases hi : i = 0
    · subst hi; simp only [ite_true]
      have hv10 : v₁ 0 = M₁ * soundSpeed γ ρ₁ P₁ := normalShockUpstreamVel_zero d γ ρ₁ P₁ M₁
      have hv20 : v₂ 0 = (normalShockDensityRatio γ M₁)⁻¹ * (M₁ * soundSpeed γ ρ₁ P₁) := by
        rw [show v₂ 0 = (normalShockDensityRatio γ M₁)⁻¹ * v₁ 0 from rfl, hv10]
      rw [hv20, hv10]
      have hγp : γ + 1 ≠ 0 := by linarith
      have hden1 : (γ - 1) * M₁ ^ 2 + 2 ≠ 0 := by nlinarith
      have hM0 : M₁ ≠ 0 := by linarith
      calc
        ρ₂ * ((normalShockDensityRatio γ M₁)⁻¹ * (M₁ * soundSpeed γ ρ₁ P₁)) *
            ((normalShockDensityRatio γ M₁)⁻¹ * (M₁ * soundSpeed γ ρ₁ P₁)) + P₂
            = ρ₁ * (normalShockDensityRatio γ M₁)⁻¹ * M₁ ^ 2 * soundSpeed γ ρ₁ P₁ ^ 2 + P₂ := by
              dsimp only [ρ₂]; field_simp [hr.ne']
        _ = ρ₁ * (normalShockDensityRatio γ M₁)⁻¹ * M₁ ^ 2 * (γ * P₁ / ρ₁) +
              P₁ * normalShockPressureRatio γ M₁ := by rw [hc1_sq]
        _ = (γ * M₁ ^ 2 + 1) * P₁ := by
              rw [normalShockDensityRatio_apply, normalShockPressureRatio_apply]
              field_simp [hρ₁.ne', hγp, hden1, hM0]; ring
        _ = ρ₁ * M₁ ^ 2 * (γ * P₁ / ρ₁) + P₁ := by field_simp [hρ₁.ne']
        _ = ρ₁ * (M₁ * soundSpeed γ ρ₁ P₁) * (M₁ * soundSpeed γ ρ₁ P₁) + P₁ := by
              rw [← hc1_sq]; ring
    · split_ifs; simp only [add_zero]
      have hv1i : v₁ i = 0 := normalShockUpstreamVel_of_ne d γ ρ₁ P₁ M₁ hi
      have hv2i : v₂ i = 0 := by
        rw [show v₂ i = (normalShockDensityRatio γ M₁)⁻¹ * v₁ i from rfl, hv1i, mul_zero]
      rw [hv1i, hv2i]; ring

/-- Curvilinear transformed Rankine–Hugoniot jump equivalence across a normal shock under any
nonsingular deformation gradient `Θ`. -/
theorem isSteadyRankineHugoniot_transformedFlux_normalShock (d : ℕ) {γ ρ₁ P₁ M₁ : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hP₁ : 0 < P₁) (hM₁ : 1 < M₁)
    {Θ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hΘ : Θ.det ≠ 0) :
    (transformedFlux (eulerSteadyFlux γ) (normalShockDownstreamState d γ ρ₁ P₁ M₁) Θ -
      transformedFlux (eulerSteadyFlux γ) (normalShockUpstreamState d γ ρ₁ P₁ M₁) Θ).mulVec
        (Θᵀ.mulVec (Pi.single 0 1)) = 0 := by
  rw [isSteadyRankineHugoniot_transformedFlux_iff (eulerSteadyFlux γ) _ _ hΘ]
  have hinvT : Θ⁻¹ᵀ *ᵥ (Θᵀ *ᵥ Pi.single (0 : Fin (d + 1)) (1 : ℝ)) = Pi.single 0 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_mul Θᵀ (by simpa using hΘ), Matrix.one_mulVec]
  rw [hinvT]; exact (isSteadyRankineHugoniot_normalShock d hγ hρ₁ hP₁ hM₁).1

/-- First-principles derivation of the Rayleigh–Pitot formula from the Rankine–Hugoniot normal
shock relations: `stagnationPressure γ P₂ M₂ = P₁ * rayleighPitotRatio γ M₁`. -/
theorem stagnationPressure_normalShock_eq_rayleighPitot {γ P₁ M₁ : ℝ}
    (hγ : 1 < γ) (hM₁ : 1 < M₁) :
    stagnationPressure γ (P₁ * normalShockPressureRatio γ M₁)
        (Real.sqrt (normalShockDownstreamMachSq γ M₁)) =
      P₁ * rayleighPitotRatio γ M₁ := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hM1_sq : 1 < M₁ ^ 2 := by nlinarith
  have ha : 0 < 2 * γ * M₁ ^ 2 - (γ - 1) := by nlinarith
  have hmach2 : Real.sqrt (normalShockDownstreamMachSq γ M₁) ^ 2 =
      normalShockDownstreamMachSq γ M₁ :=
    Real.sq_sqrt (normalShockDownstreamMachSq_mem_Ioo hγ hM₁).1.le
  have hT2 : stagnationTempRatio γ (Real.sqrt (normalShockDownstreamMachSq γ M₁)) =
      ((γ + 1) * M₁ ^ 2 / 2) / ((2 * γ * M₁ ^ 2 - (γ - 1)) / (γ + 1)) := by
    rw [stagnationTempRatio_apply, hmach2, normalShockDownstreamMachSq_apply,
      eq_div_iff (div_pos ha hγp).ne', mul_div_assoc', div_eq_iff hγp.ne', add_mul, one_mul,
      mul_assoc ((γ - 1) / 2), div_mul_cancel₀ _ (by linarith)]
    ring
  have hnum_pos : 0 < (γ + 1) * M₁ ^ 2 / 2 := by positivity
  have hden_pos : 0 < (2 * γ * M₁ ^ 2 - (γ - 1)) / (γ + 1) := div_pos ha hγp
  have hsub_exp : ((2 * γ * M₁ ^ 2 - (γ - 1)) / (γ + 1)) ^ (γ / (γ - 1)) =
      ((2 * γ * M₁ ^ 2 - (γ - 1)) / (γ + 1)) ^ (1 : ℝ) *
        ((2 * γ * M₁ ^ 2 - (γ - 1)) / (γ + 1)) ^ (1 / (γ - 1)) := by
    rw [← Real.rpow_add hden_pos]; congr 1; field_simp [hγ1.ne']; ring
  rw [stagnationPressure_apply, hT2, Real.div_rpow hnum_pos.le hden_pos.le _, hsub_exp,
    Real.rpow_one, normalShockPressureRatio_apply, rayleighPitotRatio_apply,
    ← show (2 * γ * M₁ ^ 2 - (γ - 1)) / (γ + 1) =
      2 * γ * M₁ ^ 2 / (γ + 1) - (γ - 1) / (γ + 1) by ring]
  field_simp [hden_pos.ne']

private noncomputable def logRayleighPitotAux (γ s : ℝ) : ℝ :=
  (γ / (γ - 1)) * Real.log ((γ + 1) * s / 2) -
    (1 / (γ - 1)) * Real.log ((2 * γ * s - (γ - 1)) / (γ + 1))

private lemma hasDerivAt_logRayleighPitotAux {γ s : ℝ} (hγ : 1 < γ) (hs : 1 ≤ s) :
    HasDerivAt (logRayleighPitotAux γ)
      (γ * (2 * s - 1) / (s * (2 * γ * s - (γ - 1)))) s := by
  have hs0 : 0 < s := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have h2_pos : 0 < 2 * γ * s - (γ - 1) := by nlinarith
  have hd1 : HasDerivAt (fun t ↦ (γ + 1) * t / 2) ((γ + 1) / 2) s := by
    simpa using ((hasDerivAt_id s).const_mul (γ + 1)).div_const 2
  have hd2 : HasDerivAt (fun t ↦ (2 * γ * t - (γ - 1)) / (γ + 1)) (2 * γ / (γ + 1)) s := by
    simpa using (((hasDerivAt_id s).const_mul (2 * γ)).sub_const (γ - 1)).div_const (γ + 1)
  refine ((hd1.log (by positivity : (γ + 1) * s / 2 ≠ 0)).const_mul (γ / (γ - 1))).sub
    ((hd2.log (div_pos h2_pos hγp).ne').const_mul (1 / (γ - 1))) |>.congr_deriv ?_
  have hs1 : γ / (γ - 1) * (((γ + 1) / 2) / ((γ + 1) * s / 2)) = γ / ((γ - 1) * s) := by
    rw [div_div_div_cancel_right₀ two_ne_zero, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hγ1.ne' (mul_ne_zero hγp.ne' hs0.ne'))
        (mul_ne_zero hγ1.ne' hs0.ne')]; ring
  have hs2 : 1 / (γ - 1) * ((2 * γ / (γ + 1)) / ((2 * γ * s - (γ - 1)) / (γ + 1))) =
      2 * γ / ((γ - 1) * (2 * γ * s - (γ - 1))) := by
    rw [div_div_div_cancel_right₀ hγp.ne', div_mul_div_comm, one_mul]
  rw [hs1, hs2, div_sub_div _ _ (mul_ne_zero hγ1.ne' hs0.ne') (mul_ne_zero hγ1.ne' h2_pos.ne'),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hγ1.ne' hs0.ne') (mul_ne_zero hγ1.ne' h2_pos.ne'))
      (mul_ne_zero hs0.ne' h2_pos.ne')]; ring

private lemma exp_logRayleighPitotAux {γ M : ℝ} (hγ : 1 < γ) (hM : 1 ≤ M) :
    Real.exp (logRayleighPitotAux γ (M ^ 2)) = rayleighPitotRatio γ M := by
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hγp : 0 < γ + 1 := by linarith
  have hnum : 0 < (γ + 1) * M ^ 2 / 2 := by positivity
  have hden : 0 < (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1) := div_pos (by nlinarith) hγp
  rw [logRayleighPitotAux, Real.exp_sub, mul_comm (γ / (γ - 1)), mul_comm (1 / (γ - 1)),
    Real.exp_mul, Real.exp_mul, Real.exp_log hnum, Real.exp_log hden, rayleighPitotRatio_apply,
    show 2 * γ * M ^ 2 / (γ + 1) - (γ - 1) / (γ + 1) =
      (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1) by ring]

/-- Strict monotonicity of `rayleighPitotRatio γ` for `M ≥ 1`. -/
theorem rayleighPitotRatio_strictMonoOn {γ : ℝ} (hγ : 1 < γ) :
    StrictMonoOn (rayleighPitotRatio γ) (Set.Ici 1) := by
  have hmono : StrictMonoOn (logRayleighPitotAux γ) (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun s hs ↦ (hasDerivAt_logRayleighPitotAux hγ hs).continuousAt.continuousWithinAt)
      fun s hs ↦ ?_
    simp only [interior_Ici, Set.mem_Ioi] at hs
    rw [(hasDerivAt_logRayleighPitotAux hγ hs.le).deriv]
    have hden : 0 < 2 * γ * s - (γ - 1) := by nlinarith
    have hs1 : 0 < 2 * s - 1 := by linarith
    have hs0 : 0 < s := by linarith
    have hγ0 : 0 < γ := by linarith
    positivity
  intro M₁ hM₁ M₂ hM₂ hlt
  simp only [Set.mem_Ici] at hM₁ hM₂
  rw [← exp_logRayleighPitotAux hγ hM₁, ← exp_logRayleighPitotAux hγ hM₂, Real.exp_lt_exp]
  exact hmono (by nlinarith : 1 ≤ M₁ ^ 2) (by nlinarith : 1 ≤ M₂ ^ 2)
    (by nlinarith : M₁ ^ 2 < M₂ ^ 2)

/-- Strictly positive amplification `1 < rayleighPitotRatio γ M` for all `γ > 1` and `M ≥ 1`. -/
theorem one_lt_rayleighPitotRatio {γ M : ℝ} (hγ : 1 < γ) (hM : 1 ≤ M) :
    1 < rayleighPitotRatio γ M := by
  have h1 : 1 < rayleighPitotRatio γ 1 := by
    have hden : 2 * γ * 1 ^ 2 / (γ + 1) - (γ - 1) / (γ + 1) = 1 := by
      have hγp : γ + 1 ≠ 0 := by linarith
      field_simp [hγp]; ring
    rw [rayleighPitotRatio_apply, hden, Real.one_rpow, div_one]
    exact Real.one_lt_rpow (by linarith) (div_pos (by linarith) (sub_pos.mpr hγ))
  rcases eq_or_lt_of_le hM with rfl | hlt
  · exact h1
  · exact lt_trans h1 (rayleighPitotRatio_strictMonoOn hγ (Set.mem_Ici.mpr le_rfl) hM hlt)

private noncomputable def logStagPressureRatioAux (γ s : ℝ) : ℝ :=
  (γ / (γ - 1)) * Real.log ((γ + 1) * s / ((γ - 1) * s + 2)) -
    (1 / (γ - 1)) * Real.log ((2 * γ * s - (γ - 1)) / (γ + 1))

private lemma hasDerivAt_logStagPressureRatioAux {γ s : ℝ} (hγ : 1 < γ) (hs : 1 ≤ s) :
    HasDerivAt (logStagPressureRatioAux γ)
      (-(2 * γ * (s - 1) ^ 2 / (s * ((γ - 1) * s + 2) * (2 * γ * s - (γ - 1))))) s := by
  have hs0 : 0 < s := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hA : 0 < (γ - 1) * s + 2 := by nlinarith
  have hB : 0 < 2 * γ * s - (γ - 1) := by nlinarith
  have hd1 : HasDerivAt (fun t ↦ (γ + 1) * t / ((γ - 1) * t + 2))
      (2 * (γ + 1) / ((γ - 1) * s + 2) ^ 2) s := by
    refine (((hasDerivAt_id s).const_mul (γ + 1)).div
      (((hasDerivAt_id s).const_mul (γ - 1)).add_const 2) hA.ne').congr_deriv ?_
    simp only [id_eq, mul_one]; field_simp [hA.ne']; ring
  have hd2 : HasDerivAt (fun t ↦ (2 * γ * t - (γ - 1)) / (γ + 1)) (2 * γ / (γ + 1)) s := by
    simpa using (((hasDerivAt_id s).const_mul (2 * γ)).sub_const (γ - 1)).div_const (γ + 1)
  refine ((hd1.log (div_pos (by positivity) hA).ne').const_mul (γ / (γ - 1))).sub
    ((hd2.log (div_pos hB hγp).ne').const_mul (1 / (γ - 1))) |>.congr_deriv ?_
  have hs1 : γ / (γ - 1) * ((2 * (γ + 1) / ((γ - 1) * s + 2) ^ 2) /
      ((γ + 1) * s / ((γ - 1) * s + 2))) = 2 * γ / ((γ - 1) * (s * ((γ - 1) * s + 2))) := by
    field_simp [hγ1.ne', hγp.ne', hs0.ne', hA.ne']
  have hs2 : 1 / (γ - 1) * ((2 * γ / (γ + 1)) / ((2 * γ * s - (γ - 1)) / (γ + 1))) =
      2 * γ / ((γ - 1) * (2 * γ * s - (γ - 1))) := by
    rw [div_div_div_cancel_right₀ hγp.ne', div_mul_div_comm, one_mul]
  rw [hs1, hs2, div_sub_div _ _ (mul_ne_zero hγ1.ne' (mul_ne_zero hs0.ne' hA.ne'))
      (mul_ne_zero hγ1.ne' hB.ne'), eq_neg_iff_add_eq_zero,
    div_add_div _ _ (mul_ne_zero (mul_ne_zero hγ1.ne' (mul_ne_zero hs0.ne' hA.ne'))
      (mul_ne_zero hγ1.ne' hB.ne')) (mul_ne_zero (mul_ne_zero hs0.ne' hA.ne') hB.ne'),
    div_eq_zero_iff]
  left; ring

/-- **Strict total-pressure loss across supersonic normal shocks**: for `γ > 1` and `M > 1`, the
Rayleigh–Pitot downstream stagnation pressure ratio is strictly less than the isentropic
stagnation-to-static pressure ratio `(1 + ((γ - 1) / 2) M²)^(γ / (γ - 1))`. -/
theorem rayleighPitotRatio_lt_stagnation_isentropic {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    rayleighPitotRatio γ M < (stagnationTempRatio γ M) ^ (γ / (γ - 1)) := by
  have hanti : StrictAntiOn (logStagPressureRatioAux γ) (Set.Ici 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 1)
      (fun s hs ↦ (hasDerivAt_logStagPressureRatioAux hγ hs).continuousAt.continuousWithinAt)
      fun s hs ↦ ?_
    simp only [interior_Ici, Set.mem_Ioi] at hs
    rw [(hasDerivAt_logStagPressureRatioAux hγ hs.le).deriv]
    have hs0 : 0 < s := by linarith
    have hA : 0 < (γ - 1) * s + 2 := by nlinarith
    have hB : 0 < 2 * γ * s - (γ - 1) := by nlinarith
    have hs1 : 0 < (s - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs)
    have hγ0 : 0 < γ := by linarith
    exact neg_lt_zero.mpr (by positivity)
  have h1_val : logStagPressureRatioAux γ 1 = 0 := by
    have hγp : γ + 1 ≠ 0 := by linarith
    rw [logStagPressureRatioAux,
      show ((γ + 1) * 1 / ((γ - 1) * 1 + 2)) = 1 by field_simp [hγp]; ring,
      show ((2 * γ * 1 - (γ - 1)) / (γ + 1)) = 1 by field_simp [hγp]; ring,
      Real.log_one, mul_zero, mul_zero, sub_zero]
  have hM2 : 1 < M ^ 2 := by nlinarith
  have hlt_log : logStagPressureRatioAux γ (M ^ 2) < 0 := by
    rw [← h1_val]; exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hM2.le) hM2
  have hγp : 0 < γ + 1 := by linarith
  have hA : 0 < (γ - 1) * M ^ 2 + 2 := by nlinarith
  have hB : 0 < 2 * γ * M ^ 2 - (γ - 1) := by nlinarith
  have hT_pos : 0 < stagnationTempRatio γ M := by rw [stagnationTempRatio_apply]; positivity
  have hnum_pos : 0 < (γ + 1) * M ^ 2 / 2 := by positivity
  have hden_pos : 0 < (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1) := div_pos hB hγp
  have hq_pos : 0 < (γ + 1) * M ^ 2 / ((γ - 1) * M ^ 2 + 2) := div_pos (by positivity) hA
  have hexp_eq : Real.exp (logStagPressureRatioAux γ (M ^ 2)) =
      rayleighPitotRatio γ M / (stagnationTempRatio γ M) ^ (γ / (γ - 1)) := by
    rw [logStagPressureRatioAux, Real.exp_sub, mul_comm (γ / (γ - 1)), mul_comm (1 / (γ - 1)),
      Real.exp_mul, Real.exp_mul, Real.exp_log hq_pos, Real.exp_log hden_pos,
      show (γ + 1) * M ^ 2 / ((γ - 1) * M ^ 2 + 2) =
        ((γ + 1) * M ^ 2 / 2) / stagnationTempRatio γ M by
        rw [stagnationTempRatio_apply]; field_simp [hA.ne', hT_pos.ne']; ring,
      Real.div_rpow hnum_pos.le hT_pos.le, rayleighPitotRatio_apply,
      show 2 * γ * M ^ 2 / (γ + 1) - (γ - 1) / (γ + 1) =
        (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1) by ring]; ring
  exact (div_lt_one (Real.rpow_pos_of_pos hT_pos _)).mp
    (by rw [← hexp_eq, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr hlt_log)

/-- Total-pressure loss corollary for `stagnationPressure`: downstream stagnation pressure is
strictly smaller than upstream stagnation pressure across every supersonic normal shock. -/
theorem stagnationPressure_normalShock_lt {γ P₁ M₁ : ℝ}
    (hγ : 1 < γ) (hP₁ : 0 < P₁) (hM₁ : 1 < M₁) :
    stagnationPressure γ (P₁ * normalShockPressureRatio γ M₁)
        (Real.sqrt (normalShockDownstreamMachSq γ M₁)) <
      stagnationPressure γ P₁ M₁ := by
  rw [stagnationPressure_normalShock_eq_rayleighPitot hγ hM₁, stagnationPressure_apply]
  exact mul_lt_mul_of_pos_left (rayleighPitotRatio_lt_stagnation_isentropic hγ hM₁) hP₁

/-- Mach 3 cylinder/sphere benchmark parameter equivalence (`γ = 7 / 5`, `P_inf = 1`):
`T₀ = 2 ∧ H₀ = 7` if and only if `T_inf = 5 / 7 ∧ R_gas = 1` (hence `ρ_inf = 7 / 5`). -/
theorem mach3_stagnation_iff (d : ℕ) {R_gas ρ_inf T_inf : ℝ}
    (hR : 0 < R_gas) (hρ : 0 < ρ_inf) (hT : 0 < T_inf)
    (hEOS : 1 = idealGasPressure R_gas ρ_inf T_inf) :
    let v := normalShockUpstreamVel d (7 / 5) ρ_inf 1 3
    let E := specificTotalEnergy (idealGasInternalEnergy (7 / 5) ρ_inf 1) v
    (T_inf * stagnationTempRatio (7 / 5) 3 = 2 ∧ totalEnthalpy ρ_inf E 1 = 7) ↔
      (T_inf = 5 / 7 ∧ R_gas = 1) := by
  intro v E
  have hH := (totalEnthalpy_eq (by norm_num : (1 : ℝ) < 7 / 5) hρ zero_lt_one v).2
  have hM : machNumber (7 / 5) ρ_inf 1 v = 3 :=
    machNumber_normalShockUpstream d (by norm_num) hρ zero_lt_one (by norm_num)
  have hc2 : soundSpeed (7 / 5) ρ_inf 1 ^ 2 = (7 / 5 : ℝ) / ρ_inf := by
    rw [soundSpeed_sq (by norm_num) hρ zero_le_one, soundSpeedSq_apply, mul_one]
  rw [hM, hc2] at hH; rw [idealGasPressure_apply] at hEOS; rw [stagnationTempRatio_apply, hH]
  norm_num; constructor
  · rintro ⟨hT0, hH0⟩
    have hT_val : T_inf = 5 / 7 := by linarith
    have hρ_val : ρ_inf = 7 / 5 := by field_simp [hρ.ne'] at hH0; linarith
    exact ⟨hT_val, by rw [hT_val, hρ_val] at hEOS; linarith⟩
  · rintro ⟨rfl, rfl⟩; rw [show ρ_inf = 7 / 5 by linarith]; norm_num

private lemma rpow_7_5_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a ^ (7 / 2 : ℝ) / b ^ (5 / 2 : ℝ)) ^ 2 = a ^ 7 / b ^ 5 := by
  rw [div_pow, sq, sq, ← Real.rpow_add ha, ← Real.rpow_add hb,
    show (7 / 2 + 7 / 2 : ℝ) = (7 : ℕ) by norm_num,
    show (5 / 2 + 5 / 2 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]

/-- Exact closed form of `rayleighPitotRatio (7 / 5) 3`. -/
theorem rayleighPitotRatio_mach3_eq :
    rayleighPitotRatio (7 / 5) 3 = (54 / 5 : ℝ) ^ (7 / 2 : ℝ) / (31 / 3 : ℝ) ^ (5 / 2 : ℝ) := by
  rw [rayleighPitotRatio_apply]; norm_num

/-- Certified decimal bracket `12.0609 < rayleighPitotRatio (7 / 5) 3 < 12.0610`
matching `12.061`. -/
theorem rayleighPitotRatio_mach3_bounds :
    120609 / 10000 < rayleighPitotRatio (7 / 5) 3 ∧
      rayleighPitotRatio (7 / 5) 3 < 120610 / 10000 := by
  rw [rayleighPitotRatio_mach3_eq]
  have hpos : 0 < (54 / 5 : ℝ) ^ (7 / 2 : ℝ) / (31 / 3 : ℝ) ^ (5 / 2 : ℝ) := by positivity
  have hsq := rpow_7_5_sq (by norm_num : (0 : ℝ) < 54 / 5) (by norm_num : (0 : ℝ) < 31 / 3)
  exact ⟨(sq_lt_sq₀ (by norm_num) hpos.le).mp (by rw [hsq]; norm_num),
    (sq_lt_sq₀ hpos.le (by norm_num)).mp (by rw [hsq]; norm_num)⟩

/-- Mach 10 cylinder stagnation values (`γ = 7 / 5`, `P_inf = 1`, `T_inf = 5 / 7`, `ρ_inf = 7 / 5`):
`T₀ = 15` and `H₀ = 105 / 2`. -/
theorem mach10_stagnation_eq (d : ℕ) :
    let v := normalShockUpstreamVel d (7 / 5) (7 / 5) 1 10
    let E := specificTotalEnergy (idealGasInternalEnergy (7 / 5) (7 / 5) 1) v
    (5 / 7 : ℝ) * stagnationTempRatio (7 / 5) 10 = 15 ∧
      totalEnthalpy (7 / 5) E 1 = 105 / 2 := by
  intro v E
  have hρ : (0 : ℝ) < 7 / 5 := by norm_num
  have hH := (totalEnthalpy_eq (by norm_num : (1 : ℝ) < 7 / 5) hρ zero_lt_one v).2
  have hM : machNumber (7 / 5) (7 / 5) 1 v = 10 :=
    machNumber_normalShockUpstream d (by norm_num) hρ zero_lt_one (by norm_num)
  have hc2 : soundSpeed (7 / 5) (7 / 5) 1 ^ 2 = 1 := by
    rw [soundSpeed_sq (by norm_num) hρ zero_le_one, soundSpeedSq_apply]; norm_num
  rw [hM, hc2] at hH; rw [stagnationTempRatio_apply, hH]; norm_num

/-- Exact closed form of `rayleighPitotRatio (7 / 5) 10`. -/
theorem rayleighPitotRatio_mach10_eq :
    rayleighPitotRatio (7 / 5) 10 = (120 : ℝ) ^ (7 / 2 : ℝ) / (233 / 2 : ℝ) ^ (5 / 2 : ℝ) := by
  rw [rayleighPitotRatio_apply]; norm_num

/-- Certified decimal bracket `129.2169 < rayleighPitotRatio (7 / 5) 10 < 129.2170`
matching `129.217`. -/
theorem rayleighPitotRatio_mach10_bounds :
    1292169 / 10000 < rayleighPitotRatio (7 / 5) 10 ∧
      rayleighPitotRatio (7 / 5) 10 < 1292170 / 10000 := by
  rw [rayleighPitotRatio_mach10_eq]
  have hpos : 0 < (120 : ℝ) ^ (7 / 2 : ℝ) / (233 / 2 : ℝ) ^ (5 / 2 : ℝ) := by positivity
  have hsq := rpow_7_5_sq (by norm_num : (0 : ℝ) < 120) (by norm_num : (0 : ℝ) < 233 / 2)
  exact ⟨(sq_lt_sq₀ (by norm_num) hpos.le).mp (by rw [hsq]; norm_num),
    (sq_lt_sq₀ hpos.le (by norm_num)).mp (by rw [hsq]; norm_num)⟩

/-- Strict ordering of Rayleigh–Pitot stagnation pressure ratios across the Mach 2, Mach 3, and
Mach 10 continuation benchmarks (`γ = 7 / 5`). -/
theorem rayleighPitotRatio_mach2_lt_mach3_lt_mach10 :
    rayleighPitotRatio (7 / 5) 2 < rayleighPitotRatio (7 / 5) 3 ∧
      rayleighPitotRatio (7 / 5) 3 < rayleighPitotRatio (7 / 5) 10 :=
  ⟨rayleighPitotRatio_strictMonoOn (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    rayleighPitotRatio_strictMonoOn (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### 3. Space-Time 1D Unsteady Euler System and Sod-to-Blast Riemann Sweep -/

/-- Space-time conservative flux matrix `F(U) : Matrix (Fin 3) (Fin 2) ℝ` for the 1D unsteady
compressible Euler equations in coordinates `z = (x, t)`: column `0` is the spatial Euler flux
`[ρ u, ρ u² + P, (ρ E + P) u]ᵀ` and column `1` is the conserved state `U = [ρ, ρ u, ρ E]ᵀ`. -/
noncomputable def eulerSpaceTimeFlux (γ : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun r k ↦ if k = 0 then eulerSteadyFlux (d := 1) γ U r 0 else U r

lemma eulerSpaceTimeFlux_def (γ : ℝ) (U : Fin 3 → ℝ) :
    eulerSpaceTimeFlux γ U =
      Matrix.of fun r k ↦ if k = 0 then eulerSteadyFlux (d := 1) γ U r 0 else U r := by rfl

@[simp, grind =] lemma eulerSpaceTimeFlux_col_zero (γ : ℝ) (U : Fin 3 → ℝ) (r : Fin 3) :
    eulerSpaceTimeFlux γ U r 0 = eulerSteadyFlux (d := 1) γ U r 0 := by rfl

@[simp, grind =] lemma eulerSpaceTimeFlux_col_one (γ : ℝ) (U : Fin 3 → ℝ) (r : Fin 3) :
    eulerSpaceTimeFlux γ U r 1 = U r := by rfl

/-- Conservative 1D unsteady Euler state `[ρ, ρ u, ρ E]` assembled from primitive density `ρ`,
scalar velocity `u`, and specific total energy `E`. -/
def eulerSpaceTimeConsState (ρ u E : ℝ) : Fin 3 → ℝ :=
  eulerConsState (d := 1) ρ (fun _ ↦ u) E

lemma eulerSpaceTimeConsState_def (ρ u E : ℝ) :
    eulerSpaceTimeConsState ρ u E = eulerConsState (d := 1) ρ (fun _ ↦ u) E := by rfl

@[simp, grind =] lemma eulerSpaceTimeConsState_zero (ρ u E : ℝ) :
    eulerSpaceTimeConsState ρ u E 0 = ρ := by rfl

@[simp, grind =] lemma eulerSpaceTimeConsState_one (ρ u E : ℝ) :
    eulerSpaceTimeConsState ρ u E 1 = ρ * u := eulerConsState_succ_castSucc ρ _ E 0

@[simp, grind =] lemma eulerSpaceTimeConsState_two (ρ u E : ℝ) :
    eulerSpaceTimeConsState ρ u E 2 = ρ * E := eulerConsState_last ρ _ E

/-- Componentwise equivalence between `IsSteadyConservationSol (eulerSpaceTimeFlux γ) 0 Ω U`
and the three 1D unsteady compressible Euler equations `(∂_t ρ + ∂_x (ρ u) = 0, ...)`. -/
theorem isSteadyConservationSol_eulerSpaceTimeFlux_iff (γ : ℝ) {Ω : Set (Fin 2 → ℝ)}
    (hΩ : IsOpen Ω) {U : (Fin 2 → ℝ) → (Fin 3 → ℝ)} (hρ : ∀ z ∈ Ω, eulerDensity (U z) ≠ 0) :
    IsSteadyConservationSol (eulerSpaceTimeFlux γ) 0 Ω U ↔
      ∀ z ∈ Ω,
        (fderiv ℝ (fun w ↦ eulerDensity (U w) * eulerVelocity (U w) 0) z (Pi.single 0 1) +
          fderiv ℝ (fun w ↦ eulerDensity (U w)) z (Pi.single 1 1) = 0) ∧
        (fderiv ℝ (fun w ↦ eulerDensity (U w) * eulerVelocity (U w) 0 ^ 2 +
            eulerPressure γ (U w)) z (Pi.single 0 1) +
          fderiv ℝ (fun w ↦ eulerDensity (U w) * eulerVelocity (U w) 0) z (Pi.single 1 1) = 0) ∧
        (fderiv ℝ (fun w ↦ (eulerDensity (U w) * eulerSpecificTotalEnergy (U w) +
            eulerPressure γ (U w)) * eulerVelocity (U w) 0) z (Pi.single 0 1) +
          fderiv ℝ (fun w ↦ eulerDensity (U w) * eulerSpecificTotalEnergy (U w)) z
            (Pi.single 1 1) = 0) := by
  rw [isSteadyConservationSol_iff]; refine forall₂_congr fun z hz ↦ ?_
  have hc00 : fderiv ℝ (fun w ↦ eulerSpaceTimeFlux γ (U w) 0 0) z (Pi.single 0 1) =
      fderiv ℝ (fun w ↦ eulerDensity (U w) * eulerVelocity (U w) 0) z (Pi.single 0 1) :=
    fderiv_congr_open hΩ hz (fun w hw ↦ by
      rw [eulerSpaceTimeFlux_col_zero, eulerSteadyFlux_zero, eulerVelocity_apply, ← mul_assoc,
        mul_inv_cancel₀ (hρ w hw), one_mul]) _
  have hc01 : fderiv ℝ (fun w ↦ eulerSpaceTimeFlux γ (U w) 0 1) z (Pi.single 1 1) =
      fderiv ℝ (fun w ↦ eulerDensity (U w)) z (Pi.single 1 1) := rfl
  have hc10 : fderiv ℝ (fun w ↦ eulerSpaceTimeFlux γ (U w) 1 0) z (Pi.single 0 1) =
      fderiv ℝ (fun w ↦ eulerDensity (U w) * eulerVelocity (U w) 0 ^ 2 +
        eulerPressure γ (U w)) z (Pi.single 0 1) :=
    fderiv_congr_open hΩ hz (fun w hw ↦ by
      change eulerSteadyFlux (d := 1) γ (U w) (Fin.succ (Fin.castSucc 0)) 0 = _
      rw [eulerSteadyFlux_mom]; simp only [ite_true]; rw [eulerVelocity_apply]
      field_simp [hρ w hw]) _
  have hc11 : fderiv ℝ (fun w ↦ eulerSpaceTimeFlux γ (U w) 1 1) z (Pi.single 1 1) =
      fderiv ℝ (fun w ↦ eulerDensity (U w) * eulerVelocity (U w) 0) z (Pi.single 1 1) :=
    fderiv_congr_open hΩ hz (fun w hw ↦ by
      rw [eulerSpaceTimeFlux_col_one, eulerVelocity_apply]
      have h1 : U w 1 = eulerMomentum (U w) 0 := rfl
      rw [h1, ← mul_assoc, mul_inv_cancel₀ (hρ w hw), one_mul]) _
  have hc20 : fderiv ℝ (fun w ↦ eulerSpaceTimeFlux γ (U w) 2 0) z (Pi.single 0 1) =
      fderiv ℝ (fun w ↦ (eulerDensity (U w) * eulerSpecificTotalEnergy (U w) +
        eulerPressure γ (U w)) * eulerVelocity (U w) 0) z (Pi.single 0 1) :=
    fderiv_congr_open hΩ hz (fun w hw ↦ by
      change eulerSteadyFlux (d := 1) γ (U w) (Fin.last 2) 0 = _
      rw [eulerSteadyFlux_last, eulerSpecificTotalEnergy_apply, mul_div_cancel₀ _ (hρ w hw)]) _
  have hc21 : fderiv ℝ (fun w ↦ eulerSpaceTimeFlux γ (U w) 2 1) z (Pi.single 1 1) =
      fderiv ℝ (fun w ↦ eulerDensity (U w) * eulerSpecificTotalEnergy (U w)) z (Pi.single 1 1) :=
    fderiv_congr_open hΩ hz (fun w hw ↦ by
      rw [eulerSpaceTimeFlux_col_one, eulerSpecificTotalEnergy_apply]
      have h2 : U w 2 = eulerTotalEnergyDensity (U w) := rfl
      rw [h2, mul_div_cancel₀ _ (hρ w hw)]) _
  simp only [funext_iff, matrixDiv_apply, Fin.sum_univ_two, Pi.zero_apply, Fin.isValue]
  constructor
  · intro h; refine ⟨?_, ?_, ?_⟩
    · simpa only [hc00, hc01] using h 0
    · simpa only [hc10, hc11] using h 1
    · simpa only [hc20, hc21] using h 2
  · rintro ⟨h0, h1, h2⟩ r; fin_cases r
    · change (fderiv ℝ (fun y ↦ eulerSpaceTimeFlux γ (U y) 0 0) z (Pi.single 0 1) +
        fderiv ℝ (fun y ↦ eulerSpaceTimeFlux γ (U y) 0 1) z (Pi.single 1 1)) = 0
      rw [hc00, hc01]; exact h0
    · change (fderiv ℝ (fun y ↦ eulerSpaceTimeFlux γ (U y) 1 0) z (Pi.single 0 1) +
        fderiv ℝ (fun y ↦ eulerSpaceTimeFlux γ (U y) 1 1) z (Pi.single 1 1)) = 0
      rw [hc10, hc11]; exact h1
    · change (fderiv ℝ (fun y ↦ eulerSpaceTimeFlux γ (U y) 2 0) z (Pi.single 0 1) +
        fderiv ℝ (fun y ↦ eulerSpaceTimeFlux γ (U y) 2 1) z (Pi.single 1 1)) = 0
      rw [hc20, hc21]; exact h2

/-- Differentiability of `eulerSpaceTimeFlux γ (U z)` on an open domain `Ω` with nonzero density. -/
theorem differentiableOn_eulerSpaceTimeFlux (γ : ℝ) {Ω : Set (Fin 2 → ℝ)}
    {U : (Fin 2 → ℝ) → (Fin 3 → ℝ)} (hU : DifferentiableOn ℝ U Ω)
    (hρ : ∀ z ∈ Ω, eulerDensity (U z) ≠ 0) :
    DifferentiableOn ℝ (fun z ↦ eulerSpaceTimeFlux γ (U z)) Ω := by
  have hS := differentiableOn_eulerSteadyFlux_gen (d := 1) γ hU hρ
  refine differentiableOn_pi.mpr fun r ↦ differentiableOn_pi.mpr fun k ↦ ?_
  fin_cases k
  · exact (differentiableOn_pi.mp ((differentiableOn_pi.mp hS) r)) 0
  · exact (differentiableOn_pi.mp hU) r

/-- Space-time reference-domain conservation equivalence under any `C²` space-time mesh map. -/
theorem isTransformedConservationSol_eulerSpaceTimeFlux_iff (γ : ℝ)
    {Ω₀ Ω : Set (Fin 2 → ℝ)} {Gmap : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {U : (Fin 2 → ℝ) → (Fin 3 → ℝ)} (hΩ₀ : IsOpen Ω₀) (hΩ : IsOpen Ω)
    (hDiffeo : IsDomainDiffeo Ω₀ Ω Gmap) (hU : DifferentiableOn ℝ U Ω)
    (hρ : ∀ z ∈ Ω, eulerDensity (U z) ≠ 0) :
    IsTransformedConservationSol (eulerSpaceTimeFlux γ) 0 Ω₀ Gmap (transformedSol Gmap U) ↔
      IsSteadyConservationSol (eulerSpaceTimeFlux γ) 0 Ω U :=
  isTransformedConservationSol_iff_isSteadyConservationSol hΩ₀ hΩ hDiffeo
    (differentiableOn_eulerSpaceTimeFlux γ hU hρ)

/-- Space-time free-stream preservation on any curved space-time domain map `Gmap`. -/
theorem isTransformedConservationSol_eulerSpaceTimeFlux_const (γ : ℝ) (U_inf : Fin 3 → ℝ)
    {Ω₀ Ω : Set (Fin 2 → ℝ)} {Gmap : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hΩ₀ : IsOpen Ω₀)
    (hDiffeo : IsDomainDiffeo Ω₀ Ω Gmap) :
    IsTransformedConservationSol (eulerSpaceTimeFlux γ) 0 Ω₀ Gmap (fun _ ↦ U_inf) :=
  isTransformedConservationSol_const (eulerSpaceTimeFlux γ) hΩ₀ hDiffeo rfl

/-- Exact 1D space-time Rankine–Hugoniot jump law along shock speed `s`
(`[[F_x(U)]] = s • [[U]]`). -/
theorem isSpaceTimeRankineHugoniot_iff_shockSpeed (γ : ℝ) (U₂ U₁ : Fin 3 → ℝ) (s : ℝ) :
    IsSteadyRankineHugoniot (eulerSpaceTimeFlux γ) U₂ U₁ ![1, -s] ↔
      ∀ r : Fin 3, eulerSteadyFlux (d := 1) γ U₂ r 0 - eulerSteadyFlux (d := 1) γ U₁ r 0 =
        s * (U₂ r - U₁ r) := by
  rw [isSteadyRankineHugoniot_iff_mulVec_eq, funext_iff]; refine forall_congr' fun r ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, eulerSpaceTimeFlux_col_zero,
    eulerSpaceTimeFlux_col_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  constructor <;> intro h <;> linarith

/-- Galilean-boosted moving normal shock into a quiescent state `(ρ₁, 0, P₁)` at shock Mach
number `M_s > 1` satisfies the 1D space-time Rankine–Hugoniot law at speed `s = M_s * c₁`. -/
theorem movingNormalShock_isSpaceTimeRankineHugoniot {γ ρ₁ P₁ M_s : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hP₁ : 0 < P₁) (hM : 1 < M_s) :
    let c₁ := soundSpeed γ ρ₁ P₁; let s := M_s * c₁
    let rρ := normalShockDensityRatio γ M_s; let qP := normalShockPressureRatio γ M_s
    let ρ₂ := ρ₁ * rρ; let P₂ := P₁ * qP; let u₂ := s * (1 - rρ⁻¹)
    let U₁ := eulerSpaceTimeConsState ρ₁ 0
      (specificTotalEnergy (d := 1) (idealGasInternalEnergy γ ρ₁ P₁) 0)
    let U₂ := eulerSpaceTimeConsState ρ₂ u₂
      (specificTotalEnergy (d := 1) (idealGasInternalEnergy γ ρ₂ P₂) (fun _ ↦ u₂))
    IsSteadyRankineHugoniot (eulerSpaceTimeFlux γ) U₂ U₁ ![1, -s] ∧ U₂ ≠ U₁ := by
  intro c₁ s rρ qP ρ₂ P₂ u₂ U₁ U₂
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hr : 0 < rρ := lt_trans zero_lt_one (normalShockDensityRatio_gt_one hγ hM)
  have hρ₂ : 0 < ρ₂ := mul_pos hρ₁ hr
  have hc1_sq : c₁ ^ 2 = γ * P₁ / ρ₁ := by
    rw [show c₁ = soundSpeed γ ρ₁ P₁ from rfl, soundSpeed_sq hγ0.le hρ₁ hP₁.le, soundSpeedSq_apply]
  have hne : U₂ ≠ U₁ := fun heq ↦ by
    have : rρ = 1 := mul_left_cancel₀ hρ₁.ne' (by simpa [U₂, U₁, ρ₂] using congrFun heq 0)
    linarith [normalShockDensityRatio_gt_one hγ hM]
  refine ⟨(isSpaceTimeRankineHugoniot_iff_shockSpeed γ U₂ U₁ s).mpr fun r ↦ ?_, hne⟩
  have hP1 : eulerPressure γ U₁ = P₁ := eulerPressure_eulerConsState hγ.ne' hρ₁.ne' _
  have hP2 : eulerPressure γ U₂ = P₂ := eulerPressure_eulerConsState hγ.ne' hρ₂.ne' _
  have hγp : γ + 1 ≠ 0 := by linarith
  have hden1 : (γ - 1) * M_s ^ 2 + 2 ≠ 0 := by nlinarith
  have hM0 : M_s ≠ 0 := by linarith
  fin_cases r
  · change eulerSteadyFlux (d := 1) γ U₂ 0 0 - eulerSteadyFlux (d := 1) γ U₁ 0 0 = s * (U₂ 0 - U₁ 0)
    simp only [U₂, U₁, eulerSpaceTimeConsState_def]
    rw [eulerSteadyFlux_eulerConsState_zero, eulerSteadyFlux_eulerConsState_zero,
      eulerConsState_zero, eulerConsState_zero]
    dsimp only [ρ₂, u₂]; field_simp [hr.ne']; ring
  · change eulerSteadyFlux (d := 1) γ U₂ (Fin.succ (Fin.castSucc 0)) 0 -
        eulerSteadyFlux (d := 1) γ U₁ (Fin.succ (Fin.castSucc 0)) 0 =
      s * (U₂ (Fin.succ (Fin.castSucc 0)) - U₁ (Fin.succ (Fin.castSucc 0)))
    simp only [U₂, U₁, eulerSpaceTimeConsState_def] at hP2 hP1 ⊢
    rw [eulerSteadyFlux_eulerConsState_mom γ hρ₂.ne', eulerSteadyFlux_eulerConsState_mom γ hρ₁.ne',
      hP2, hP1, eulerConsState_succ_castSucc, eulerConsState_succ_castSucc]
    simp only [ite_true]; dsimp only [ρ₂, P₂, u₂, s, rρ, qP]
    rw [show ρ₁ * normalShockDensityRatio γ M_s *
        (M_s * c₁ * (1 - (normalShockDensityRatio γ M_s)⁻¹)) *
        (M_s * c₁ * (1 - (normalShockDensityRatio γ M_s)⁻¹)) =
        ρ₁ * normalShockDensityRatio γ M_s * M_s ^ 2 * c₁ ^ 2 *
        (1 - (normalShockDensityRatio γ M_s)⁻¹) ^ 2 by ring, hc1_sq,
      normalShockDensityRatio_apply, normalShockPressureRatio_apply]
    field_simp [hρ₁.ne', hγp, hden1, hM0]; ring_nf; rw [hc1_sq]; field_simp [hρ₁.ne']; ring
  · change eulerSteadyFlux (d := 1) γ U₂ (Fin.last 2) 0 -
        eulerSteadyFlux (d := 1) γ U₁ (Fin.last 2) 0 = s * (U₂ (Fin.last 2) - U₁ (Fin.last 2))
    simp only [U₂, U₁, eulerSpaceTimeConsState_def] at hP2 hP1 ⊢
    rw [eulerSteadyFlux_eulerConsState_last γ hρ₂.ne',
      eulerSteadyFlux_eulerConsState_last γ hρ₁.ne', hP2, hP1, eulerConsState_last,
      eulerConsState_last, specificTotalEnergy_apply, specificTotalEnergy_apply,
      idealGasInternalEnergy_apply, idealGasInternalEnergy_apply]
    simp only [dotProduct, Fin.sum_univ_one, Pi.zero_apply, mul_zero]
    dsimp only [ρ₂, P₂, u₂, s, rρ, qP]
    rw [show M_s * c₁ * (1 - (normalShockDensityRatio γ M_s)⁻¹) *
        (M_s * c₁ * (1 - (normalShockDensityRatio γ M_s)⁻¹)) =
        M_s ^ 2 * c₁ ^ 2 * (1 - (normalShockDensityRatio γ M_s)⁻¹) ^ 2 by ring, hc1_sq,
      normalShockDensityRatio_apply, normalShockPressureRatio_apply]
    field_simp [hγ1, hρ₁.ne', hγp, hden1, hM0]; ring

/-- Parametrized left pressure `P_L(μ) = 25 μ + (1 - μ)` in the Sod-to-blast Riemann sweep. -/
def sodBlastPL (μ : ℝ) : ℝ := 25 * μ + (1 - μ)
/-- Parametrized right density `ρ_R(μ) = 0.35 μ + 0.125 (1 - μ)`. -/
noncomputable def sodBlastRhoR (μ : ℝ) : ℝ := 7 / 20 * μ + 1 / 8 * (1 - μ)
/-- Parametrized right pressure `P_R(μ) = 0.075 μ + 0.1 (1 - μ)`. -/
noncomputable def sodBlastPR (μ : ℝ) : ℝ := 3 / 40 * μ + 1 / 10 * (1 - μ)

/-- Positivity and endpoint values (`μ = 0` Sod, `μ = 1` blast endpoint) of the Riemann sweep. -/
theorem sodBlast_endpoints_and_pos {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (0 < sodBlastPL μ ∧ 0 < sodBlastRhoR μ ∧ 0 < sodBlastPR μ) ∧
    (sodBlastPL 0 = 1 ∧ sodBlastRhoR 0 = 1 / 8 ∧ sodBlastPR 0 = 1 / 10) ∧
    (sodBlastPL 1 = 25 ∧ sodBlastRhoR 1 = 7 / 20 ∧ sodBlastPR 1 = 3 / 40) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [sodBlastPL, sodBlastRhoR, sodBlastPR] <;> nlinarith

/-- Strong-shock ideal-gas density compression cap `normalShockDensityRatio (7 / 5) M < 6`. -/
theorem sodBlast_strongShock_density_cap {M : ℝ} (hM : 1 < M) :
    normalShockDensityRatio (7 / 5) M < 6 := by
  have hlim := normalShockDensityRatio_lt_limit (by norm_num : (1 : ℝ) < 7 / 5) hM
  linarith [show ((7 / 5 : ℝ) + 1) / (7 / 5 - 1) = 6 by norm_num]

/-! ### 4. Supersonic Mach Continuation Schedules -/

/-- Along any strictly increasing supersonic Mach continuation schedule `Ξ : Fin (N + 2) → ℝ`
(`∀ k, 1 < Ξ k` and `StrictMono Ξ`), at every stage `k : Fin (N + 2)`:
1. `(normalShockDownstreamState d γ ρ₁ P₁ (Ξ k), normalShockUpstreamState d γ ρ₁ P₁ (Ξ k))`
   satisfies the curvilinear transformed Rankine–Hugoniot jump condition along `Θᵀ *ᵥ e₀` for
   every nonsingular deformation gradient `Θ` (`Θ.det ≠ 0`) with a nonzero conservative state jump,
2. Downstream flow is strictly subsonic (`0 < M₂(Ξ k) < 1`), total enthalpy and ideal-gas
   stagnation temperature are invariant across the shock, and post-shock stagnation pressure equals
   `P₁ * rayleighPitotRatio γ (Ξ k) < stagnationPressure γ P₁ (Ξ k)`, and
3. Both the post-shock stagnation pressure `k ↦ P₁ * rayleighPitotRatio γ (Ξ k)` and the static
   pressure jump ratio `k ↦ normalShockPressureRatio γ (Ξ k)` are strictly increasing along `Ξ`. -/
theorem euler_supersonic_mach_schedule_properties {N : ℕ} (d : ℕ) {γ ρ₁ P₁ : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hP₁ : 0 < P₁)
    {Ξ : Fin (N + 2) → ℝ} (hM : ∀ k : Fin (N + 2), 1 < Ξ k) (hMono : StrictMono Ξ) :
    (∀ k : Fin (N + 2),
      let U₂ := normalShockDownstreamState d γ ρ₁ P₁ (Ξ k)
      let U₁ := normalShockUpstreamState d γ ρ₁ P₁ (Ξ k)
      (∀ {Θ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}, Θ.det ≠ 0 →
        (transformedFlux (eulerSteadyFlux γ) U₂ Θ -
          transformedFlux (eulerSteadyFlux γ) U₁ Θ).mulVec (Θᵀ.mulVec (Pi.single 0 1)) = 0) ∧
        U₂ ≠ U₁) ∧
    (∀ k : Fin (N + 2),
      let ρ₂ := ρ₁ * normalShockDensityRatio γ (Ξ k)
      let P₂ := P₁ * normalShockPressureRatio γ (Ξ k)
      let v₁ := normalShockUpstreamVel d γ ρ₁ P₁ (Ξ k)
      let v₂ := normalShockDownstreamVel d γ ρ₁ P₁ (Ξ k)
      let M₂ := machNumber γ ρ₂ P₂ v₂
      (0 < M₂ ∧ M₂ < 1) ∧
      totalEnthalpy ρ₂ (specificTotalEnergy (idealGasInternalEnergy γ ρ₂ P₂) v₂) P₂ =
        totalEnthalpy ρ₁ (specificTotalEnergy (idealGasInternalEnergy γ ρ₁ P₁) v₁) P₁ ∧
      (∀ {R_gas T₁ T₂ : ℝ}, 0 < R_gas → P₁ = idealGasPressure R_gas ρ₁ T₁ →
        P₂ = idealGasPressure R_gas ρ₂ T₂ →
        T₂ * stagnationTempRatio γ M₂ = T₁ * stagnationTempRatio γ (Ξ k)) ∧
      stagnationPressure γ P₂ M₂ = P₁ * rayleighPitotRatio γ (Ξ k) ∧
      stagnationPressure γ P₂ M₂ < stagnationPressure γ P₁ (Ξ k)) ∧
    StrictMono (fun k : Fin (N + 2) ↦ P₁ * rayleighPitotRatio γ (Ξ k)) ∧
    StrictMono (fun k : Fin (N + 2) ↦ normalShockPressureRatio γ (Ξ k)) := by
  refine ⟨fun k ↦ ⟨fun hΘ ↦
      isSteadyRankineHugoniot_transformedFlux_normalShock d hγ hρ₁ hP₁ (hM k) hΘ,
    (isSteadyRankineHugoniot_normalShock d hγ hρ₁ hP₁ (hM k)).2⟩, fun k ↦ ?_, ?_, ?_⟩
  · have hM₂ := machNumber_normalShockDownstream d hγ hρ₁ hP₁ (hM k)
    have hM₂_pos : 0 < Real.sqrt (normalShockDownstreamMachSq γ (Ξ k)) :=
      Real.sqrt_pos.mpr (normalShockDownstreamMachSq_mem_Ioo hγ (hM k)).1
    exact ⟨⟨by rw [hM₂.1]; exact hM₂_pos, hM₂.2⟩,
      totalEnthalpy_normalShock_eq d hγ hρ₁ hP₁ (hM k),
      fun hR hEOS₁ hEOS₂ ↦ stagnationTemp_normalShock_eq d hγ hR hρ₁ hP₁ (hM k) hEOS₁ hEOS₂,
      by rw [hM₂.1]; exact stagnationPressure_normalShock_eq_rayleighPitot hγ (hM k),
      by rw [hM₂.1]; exact stagnationPressure_normalShock_lt hγ hP₁ (hM k)⟩
  · intro i j hij
    exact mul_lt_mul_of_pos_left
      (rayleighPitotRatio_strictMonoOn hγ (Set.mem_Ici.mpr (hM i).le)
        (Set.mem_Ici.mpr (hM j).le) (hMono hij)) hP₁
  · intro i j hij
    have hsq : Ξ i ^ 2 < Ξ j ^ 2 := by nlinarith [hMono hij, hM i]
    change normalShockPressureRatio γ (Ξ i) < normalShockPressureRatio γ (Ξ j)
    rw [normalShockPressureRatio_apply, normalShockPressureRatio_apply]
    exact div_lt_div_of_pos_right (by nlinarith) (by linarith)

/-- Uniformly spaced `(N + 2)`-stage Mach continuation schedule interpolating linearly from
`M_init` at `k = 0` to `M_final` at `k = Fin.last (N + 1)`. -/
noncomputable def uniformMachSchedule (N : ℕ) (M_init M_final : ℝ) (k : Fin (N + 2)) : ℝ :=
  (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (M_final - M_init) + M_init
lemma uniformMachSchedule_def (N : ℕ) (M_init M_final : ℝ) (k : Fin (N + 2)) :
    uniformMachSchedule N M_init M_final k =
      (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (M_final - M_init) + M_init := by rfl
@[grind =] lemma uniformMachSchedule_apply (N : ℕ) (M_init M_final : ℝ) (k : Fin (N + 2)) :
    uniformMachSchedule N M_init M_final k =
      (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (M_final - M_init) + M_init := by rfl
@[simp, grind =] lemma uniformMachSchedule_zero (N : ℕ) (M_init M_final : ℝ) :
    uniformMachSchedule N M_init M_final 0 = M_init := by simp [uniformMachSchedule]
@[simp, grind =] lemma uniformMachSchedule_last (N : ℕ) (M_init M_final : ℝ) :
    uniformMachSchedule N M_init M_final (Fin.last (N + 1)) = M_final := by
  have hden : ((N : ℝ) + 1) ≠ 0 := by positivity
  simp [uniformMachSchedule, div_self hden]

/-- Supersonic admissibility and strict monotonicity of `uniformMachSchedule N M_init M_final`
whenever `1 < M_init` and `M_init < M_final`. -/
theorem uniformMachSchedule_supersonic_strictMono (N : ℕ) {M_init M_final : ℝ}
    (hInit : 1 < M_init) (hLt : M_init < M_final) :
    (∀ k : Fin (N + 2), 1 < uniformMachSchedule N M_init M_final k) ∧
      StrictMono (uniformMachSchedule N M_init M_final) := by
  have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hdiff : 0 < M_final - M_init := sub_pos.mpr hLt
  refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [uniformMachSchedule_apply]
    linarith [show 0 ≤ (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (M_final - M_init) by positivity]
  · rw [uniformMachSchedule_apply, uniformMachSchedule_apply]
    have hdiv : (i : ℝ) / ((N + 1 : ℕ) : ℝ) < (j : ℝ) / ((N + 1 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hden
    linarith [mul_lt_mul_of_pos_right hdiv hdiff]

/-- Instantiation of `euler_supersonic_mach_schedule_properties` on the uniform supersonic Mach
step schedule `uniformMachSchedule N M_init M_final` for `1 < M_init < M_final`. -/
theorem euler_uniformMachSchedule_properties (N d : ℕ) {γ ρ₁ P₁ M_init M_final : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hP₁ : 0 < P₁) (hInit : 1 < M_init) (hLt : M_init < M_final) :
    let Ξ := uniformMachSchedule N M_init M_final
    (∀ k : Fin (N + 2),
      let U₂ := normalShockDownstreamState d γ ρ₁ P₁ (Ξ k)
      let U₁ := normalShockUpstreamState d γ ρ₁ P₁ (Ξ k)
      (∀ {Θ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}, Θ.det ≠ 0 →
        (transformedFlux (eulerSteadyFlux γ) U₂ Θ -
          transformedFlux (eulerSteadyFlux γ) U₁ Θ).mulVec (Θᵀ.mulVec (Pi.single 0 1)) = 0) ∧
        U₂ ≠ U₁) ∧
    (∀ k : Fin (N + 2),
      let ρ₂ := ρ₁ * normalShockDensityRatio γ (Ξ k)
      let P₂ := P₁ * normalShockPressureRatio γ (Ξ k)
      let v₁ := normalShockUpstreamVel d γ ρ₁ P₁ (Ξ k)
      let v₂ := normalShockDownstreamVel d γ ρ₁ P₁ (Ξ k)
      let M₂ := machNumber γ ρ₂ P₂ v₂
      (0 < M₂ ∧ M₂ < 1) ∧
      totalEnthalpy ρ₂ (specificTotalEnergy (idealGasInternalEnergy γ ρ₂ P₂) v₂) P₂ =
        totalEnthalpy ρ₁ (specificTotalEnergy (idealGasInternalEnergy γ ρ₁ P₁) v₁) P₁ ∧
      (∀ {R_gas T₁ T₂ : ℝ}, 0 < R_gas → P₁ = idealGasPressure R_gas ρ₁ T₁ →
        P₂ = idealGasPressure R_gas ρ₂ T₂ →
        T₂ * stagnationTempRatio γ M₂ = T₁ * stagnationTempRatio γ (Ξ k)) ∧
      stagnationPressure γ P₂ M₂ = P₁ * rayleighPitotRatio γ (Ξ k) ∧
      stagnationPressure γ P₂ M₂ < stagnationPressure γ P₁ (Ξ k)) ∧
    StrictMono (fun k : Fin (N + 2) ↦ P₁ * rayleighPitotRatio γ (Ξ k)) ∧
    StrictMono (fun k : Fin (N + 2) ↦ normalShockPressureRatio γ (Ξ k)) :=
  let hsched := uniformMachSchedule_supersonic_strictMono N hInit hLt
  euler_supersonic_mach_schedule_properties d hγ hρ₁ hP₁ hsched.1 hsched.2

/-- Concrete instantiation of `euler_supersonic_mach_schedule_properties` on the 3-stage
cylinder/sphere Mach continuation schedule `![2, 3, 10]` (`γ = 7 / 5`, `ρ₁ = 7 / 5`, `P₁ = 1`),
together with certified Rayleigh–Pitot stagnation-pressure brackets at `M = 3` and `M = 10`. -/
theorem euler_mach2_3_10_schedule_properties (d : ℕ) :
    let Ξ : Fin 3 → ℝ := ![(2 : ℝ), 3, 10]
    (∀ k : Fin 3, 1 < Ξ k) ∧ StrictMono Ξ ∧
    (∀ k : Fin 3,
      let U₂ := normalShockDownstreamState d (7 / 5) (7 / 5) 1 (Ξ k)
      let U₁ := normalShockUpstreamState d (7 / 5) (7 / 5) 1 (Ξ k)
      (∀ {Θ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}, Θ.det ≠ 0 →
        (transformedFlux (eulerSteadyFlux (7 / 5)) U₂ Θ -
          transformedFlux (eulerSteadyFlux (7 / 5)) U₁ Θ).mulVec (Θᵀ.mulVec (Pi.single 0 1)) = 0) ∧
        U₂ ≠ U₁) ∧
    (∀ k : Fin 3,
      let ρ₂ := (7 / 5 : ℝ) * normalShockDensityRatio (7 / 5) (Ξ k)
      let P₂ := (1 : ℝ) * normalShockPressureRatio (7 / 5) (Ξ k)
      let v₁ := normalShockUpstreamVel d (7 / 5) (7 / 5) 1 (Ξ k)
      let v₂ := normalShockDownstreamVel d (7 / 5) (7 / 5) 1 (Ξ k)
      let M₂ := machNumber (7 / 5) ρ₂ P₂ v₂
      (0 < M₂ ∧ M₂ < 1) ∧
      totalEnthalpy ρ₂ (specificTotalEnergy (idealGasInternalEnergy (7 / 5) ρ₂ P₂) v₂) P₂ =
        totalEnthalpy (7 / 5)
          (specificTotalEnergy (idealGasInternalEnergy (7 / 5) (7 / 5) 1) v₁) 1 ∧
      (∀ {R_gas T₁ T₂ : ℝ}, 0 < R_gas → (1 : ℝ) = idealGasPressure R_gas (7 / 5) T₁ →
        P₂ = idealGasPressure R_gas ρ₂ T₂ →
        T₂ * stagnationTempRatio (7 / 5) M₂ = T₁ * stagnationTempRatio (7 / 5) (Ξ k)) ∧
      stagnationPressure (7 / 5) P₂ M₂ = 1 * rayleighPitotRatio (7 / 5) (Ξ k) ∧
      stagnationPressure (7 / 5) P₂ M₂ < stagnationPressure (7 / 5) 1 (Ξ k)) ∧
    StrictMono (fun k : Fin 3 ↦ (1 : ℝ) * rayleighPitotRatio (7 / 5) (Ξ k)) ∧
    StrictMono (fun k : Fin 3 ↦ normalShockPressureRatio (7 / 5) (Ξ k)) ∧
    (120609 / 10000 < rayleighPitotRatio (7 / 5) (Ξ 1) ∧
      rayleighPitotRatio (7 / 5) (Ξ 1) < 120610 / 10000) ∧
    (1292169 / 10000 < rayleighPitotRatio (7 / 5) (Ξ 2) ∧
      rayleighPitotRatio (7 / 5) (Ξ 2) < 1292170 / 10000) := by
  let Ξ : Fin 3 → ℝ := ![(2 : ℝ), 3, 10]
  have hM : ∀ k : Fin 3, 1 < Ξ k := fun k ↦ by fin_cases k <;> norm_num [Ξ]
  have hMono : StrictMono Ξ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Ξ] <;> norm_num
  have hprop := euler_supersonic_mach_schedule_properties (N := 1) d
    (by norm_num : (1 : ℝ) < 7 / 5) (by norm_num : (0 : ℝ) < 7 / 5) zero_lt_one hM hMono
  exact ⟨hM, hMono, hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2,
    by simpa [Ξ] using rayleighPitotRatio_mach3_bounds,
    by simpa [Ξ] using rayleighPitotRatio_mach10_bounds⟩

end Papers.arxiv_2304_11427
