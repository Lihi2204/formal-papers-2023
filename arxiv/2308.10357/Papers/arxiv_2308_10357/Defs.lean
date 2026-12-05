module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "An Explicit Fourth-Order
   Hybrid-Variable Method for Euler Equations with A Residual-Consistent Viscosity",
   arXiv:2308.10357, https://arxiv.org/abs/2308.10357v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.RadialEquations
public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.CellAverage
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid-Variable Discretization for Compressible Euler Equations (`arXiv:2308.10357v1`, §2)

Core definitions, thermodynamic identities, hybrid-variable (HV) spatial discretizations,
artificial-viscosity operators, explicit fourth-order Runge–Kutta time marching, Courant step-size
selection, and two-point Gauss–Legendre initialization from Section 2 of Xianyi Zeng,
*An Explicit Fourth-Order Hybrid-Variable Method for Euler Equations with A Residual-Consistent
Viscosity* (`arXiv:2308.10357v1`), proved under standard Lean axioms.

## Main declarations

* `eulerState`, `eulerFlux`, `eulerInternalEnergy`, `eulerSpecificEntropy`,
  `eulerConservativeEntropy`, `eulerSoundSpeed`: conservative state vector, flux matrix,
  polytropic equation of state, specific/conservative entropies, and speed of sound in `d`
  dimensions (`eq:hv_euler`–`eq:hv_sps`).
* `eulerState1D`, `eulerFlux1D`, `eulerMaxCharSpeed1D`: closed-form 1D Euler conservative
  variables, flux, primitive extractors, and maximum wave speed (`eq:hv_1d_node`, `eq:hv_time_dt`;
  characteristic decomposition and `CompressibleEuler` bridges are in `EulerBridge1D`).
* `gridNode`, `cellCenter`, `exactCellAverage`, `ddoLeft`, `ddoRight`, `ddoLeft_error_bound`,
  `ddoRight_error_bound`, `ddoChar1D`, `hvSemiCellRhs1D`, `hvSemiNodeRhs1D`: uniform 1D mesh
  (bridged to `NumericalAnalysis.uniformGridNode` and `uniformGridPoint`), third-order upwind-biased
  Hermite discrete differential operators (`eq:hv_1d_ddo_l`, `eq:hv_1d_ddo_r`, `eq:hv_1d_ddo`) with
  cubic polynomial exactness and `O(h³)` remainder bounds, and inviscid semi-discrete ODEs
  (`eq:hv_1d_cell`, `eq:hv_1d_node`).
* `eulerScalingMatrix1D`, `eulerScalingTensor1D`, `hasDerivAt_eulerScalingMatrix1D`,
  `ddoCentralFirst`, `ddoCentralSecond`, `tensorVecContract1D`, `hvViscousCellRhs1D`,
  `sum_hvViscousCellRhs1D_periodic_eq_zero`, `hvViscousNodeRhs1D`: artificial-viscosity scaling
  matrix (`eq:hv_av_scale`) preserving total-energy conservation, partial-derivative tensor
  verification, second-order centered HV operators (`eq:hv_av_dx_c` delegating to
  `NumericalAnalysis.FiniteVolume.backwardDiff`, `eq:hv_av_dxx_c`), third-order tensor contraction,
  and regularized semi-discrete ODEs (`eq:hv_av_semi_cell`, `eq:hv_av_semi_node`).
* `hvRk4Step`, `cflTimeStep1D`, `gaussLegendreCellInit1D`: classical RK4 update for
  `U' + R(U) = 0` (`eq:hv_time_rk4`) bridged to `rk4Step`, Courant step size (`eq:hv_time_dt`),
  and fourth-order two-point Gauss–Legendre cell-average initialization (`eq:hv_time_ic`).

## Source correspondence

* `section_hv.tex`:
  - `eq:hv_euler`–`eq:hv_sps` (L1–30): `eulerState`, `eulerFlux`, `eulerInternalEnergy`,
    `eulerPressure`, `eulerSpecificEntropy`, `eulerConservativeEntropy`, `eulerSoundSpeed`.
  - `eq:hv_1d_cell`–`eq:hv_1d_ddo` (L39–84): `gridNode`, `cellCenter`, `exactCellAverage`,
    `ddoLeft`, `ddoRight`, `ddoLeft_exact_cubic`, `ddoRight_exact_cubic`, `ddoLeft_error_bound`,
    `ddoRight_error_bound`, `ddoChar1D`, `hvSemiCellRhs1D`, `hvSemiNodeRhs1D`.
  - `eq:hv_av`–`eq:hv_av_dxx_c` (L90–120): `eulerScalingMatrix1D`,
    `eulerScalingMatrix1D_mulVec`, `eulerScalingTensor1D`, `hasDerivAt_eulerScalingMatrix1D`,
    `ddoCentralFirst`, `ddoCentralSecond`, `tensorVecContract1D`, `hvViscousCellRhs1D`,
    `sum_hvViscousCellRhs1D_periodic_eq_zero`, `hvViscousNodeRhs1D`.
  - `eq:hv_time_rk4`–`eq:hv_time_ic` (L124–155): `hvRk4Step`, `hvRk4Step_eq_rk4Step`,
    `cflTimeStep1D`, `gaussLegendreCellInit1D`, `gaussLegendreCellInit1D_exact_cubic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10357

open PaperLib.CompressibleEuler Quadrature
open scoped Matrix

/-! ### Multi-dimensional Compressible Euler Equations and Polytropic Thermodynamics -/

section Thermodynamics

/-- Conservative state vector `W = [ρ, ρ v, ρ E]^T ∈ ℝ × (Fin d → ℝ) × ℝ` for the `d`-dimensional
Euler equations, represented uniformly on `Fin (d + 2) → ℝ` with index `0` for density `ρ`,
indices `1..d` for momentum `ρ v`, and last index `d + 1` for total energy `ρ E`. -/
noncomputable def eulerState {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) : Fin (d + 2) → ℝ :=
  Fin.cons ρ (Fin.snoc (fun i ↦ ρ * v i) (ρ * E))

theorem eulerState_def {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) :
    eulerState ρ v E = Fin.cons ρ (Fin.snoc (fun i ↦ ρ * v i) (ρ * E)) := by rfl

@[simp]
theorem eulerState_zero {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) :
    eulerState ρ v E 0 = ρ := by rfl

@[simp]
theorem eulerState_momentum {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) (i : Fin d) :
    eulerState ρ v E i.castSucc.succ = ρ * v i := by
  simp [eulerState_def]

@[simp]
theorem eulerState_energy {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) :
    eulerState ρ v E (Fin.last (d + 1)) = ρ * E := by
  rw [eulerState_def]
  have hlast : (Fin.last (d + 1) : Fin (d + 2)) = (Fin.last d).succ := by rfl
  rw [hlast]
  simp

/-- Specific internal energy `e = E - (v · v) / 2` in `d` spatial dimensions. -/
noncomputable def eulerInternalEnergy {d : ℕ} (v : Fin d → ℝ) (E : ℝ) : ℝ :=
  E - (∑ i : Fin d, v i ^ 2) / 2

theorem eulerInternalEnergy_def {d : ℕ} (v : Fin d → ℝ) (E : ℝ) :
    eulerInternalEnergy v E = E - (∑ i : Fin d, v i ^ 2) / 2 := by rfl

@[simp]
theorem eulerInternalEnergy_multiDSpecificTotalEnergy {d : ℕ} (e : ℝ) (v : Fin d → ℝ) :
    eulerInternalEnergy v (multiDSpecificTotalEnergy e v) = e := by
  rw [eulerInternalEnergy_def, PaperLib.CompressibleEuler.multiDSpecificTotalEnergy_def]
  ring

/-- Polytropic gas pressure `p(γ, ρ, v, E) = (γ - 1) ρ (E - |v|² / 2)`, reusing
`CompressibleEuler.polytropicPressure`. -/
noncomputable def eulerPressure {d : ℕ} (γ ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) : ℝ :=
  polytropicPressure γ ρ (eulerInternalEnergy v E)

theorem eulerPressure_def {d : ℕ} (γ ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) :
    eulerPressure γ ρ v E = polytropicPressure γ ρ (eulerInternalEnergy v E) := by rfl

@[simp]
theorem eulerPressure_apply {d : ℕ} (γ ρ : ℝ) (v : Fin d → ℝ) (E : ℝ) :
    eulerPressure γ ρ v E = (γ - 1) * ρ * (E - (∑ i : Fin d, v i ^ 2) / 2) := by
  rw [eulerPressure_def, polytropicPressure_def, eulerInternalEnergy_def]

/-- Euler flux matrix `F(W) ∈ ℝ^{(d+2) × d}` whose rows are `ρ v^T`, `ρ v v^T + p I_d`, and
`(ρ E + p) v^T`. -/
noncomputable def eulerFlux {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E p : ℝ) :
    Matrix (Fin (d + 2)) (Fin d) ℝ :=
  Matrix.of fun a b ↦
    Fin.cons (α := fun _ ↦ ℝ) (ρ * v b)
      (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ ρ * v i * v b + if i = b then p else 0)
        ((ρ * E + p) * v b)) a

theorem eulerFlux_def {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E p : ℝ) :
    eulerFlux ρ v E p = Matrix.of fun a b ↦
      Fin.cons (α := fun _ ↦ ℝ) (ρ * v b)
        (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ ρ * v i * v b + if i = b then p else 0)
          ((ρ * E + p) * v b)) a := by rfl

@[simp]
theorem eulerFlux_mass {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E p : ℝ) (b : Fin d) :
    eulerFlux ρ v E p 0 b = ρ * v b := by rfl

@[simp]
theorem eulerFlux_momentum {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E p : ℝ) (i b : Fin d) :
    eulerFlux ρ v E p i.castSucc.succ b = ρ * v i * v b + if i = b then p else 0 := by
  simp [eulerFlux_def]

@[simp]
theorem eulerFlux_energy {d : ℕ} (ρ : ℝ) (v : Fin d → ℝ) (E p : ℝ) (b : Fin d) :
    eulerFlux ρ v E p (Fin.last (d + 1)) b = (ρ * E + p) * v b := by
  rw [eulerFlux_def]
  have hlast : (Fin.last (d + 1) : Fin (d + 2)) = (Fin.last d).succ := by rfl
  rw [hlast]
  simp

/-- Specific entropy `s = p / ρ^γ` of a polytropic ideal gas (`eq:hv_etp`). -/
noncomputable def eulerSpecificEntropy (γ ρ p : ℝ) : ℝ :=
  p / ρ ^ γ

theorem eulerSpecificEntropy_def (γ ρ p : ℝ) :
    eulerSpecificEntropy γ ρ p = p / ρ ^ γ := by rfl

@[simp]
theorem eulerSpecificEntropy_apply (γ ρ p : ℝ) :
    eulerSpecificEntropy γ ρ p = p / ρ ^ γ := by rfl

/-- Conservative entropy `S = ρ s = p / ρ^{γ - 1}` of a polytropic ideal gas. -/
noncomputable def eulerConservativeEntropy (γ ρ p : ℝ) : ℝ :=
  p / ρ ^ (γ - 1)

theorem eulerConservativeEntropy_def (γ ρ p : ℝ) :
    eulerConservativeEntropy γ ρ p = p / ρ ^ (γ - 1) := by rfl

@[simp]
theorem eulerConservativeEntropy_apply (γ ρ p : ℝ) :
    eulerConservativeEntropy γ ρ p = p / ρ ^ (γ - 1) := by rfl

/-- Conservative entropy satisfies `S = ρ s` whenever `ρ > 0`. -/
theorem eulerConservativeEntropy_eq_mul_specificEntropy {γ ρ p : ℝ} (hρ : 0 < ρ) :
    eulerConservativeEntropy γ ρ p = ρ * eulerSpecificEntropy γ ρ p := by
  rw [eulerConservativeEntropy_apply, eulerSpecificEntropy_apply]
  have hpow : ρ ^ γ = ρ * ρ ^ (γ - 1) := by
    conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
    rw [Real.rpow_add hρ, Real.rpow_one]
  have hne : ρ ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hρ (γ - 1)).ne'
  rw [hpow]
  field_simp [hρ.ne', hne]

/-- Speed of sound `c_s = √(γ p / ρ)` of a polytropic ideal gas (`eq:hv_sps`), built on
`CompressibleEuler.polytropicSoundSpeedSq`. -/
noncomputable def eulerSoundSpeed (γ ρ p : ℝ) : ℝ :=
  Real.sqrt (polytropicSoundSpeedSq γ ρ p)

theorem eulerSoundSpeed_def (γ ρ p : ℝ) :
    eulerSoundSpeed γ ρ p = Real.sqrt (polytropicSoundSpeedSq γ ρ p) := by rfl

@[simp]
theorem eulerSoundSpeed_apply (γ ρ p : ℝ) :
    eulerSoundSpeed γ ρ p = Real.sqrt (γ * p / ρ) := by
  rw [eulerSoundSpeed_def, polytropicSoundSpeedSq_def]

/-- Thermodynamic identity `(∂p / ∂ρ)|_s = γ p / ρ = c_s²` for `p(ρ, s) = s ρ^γ` (`eq:hv_sps`). -/
theorem hasDerivAt_pressure_at_const_entropy {γ ρ s : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (hs : 0 ≤ s) :
    HasDerivAt (fun r ↦ s * r ^ γ) (eulerSoundSpeed γ ρ (s * ρ ^ γ) ^ 2) ρ := by
  have hd : HasDerivAt (fun r ↦ s * r ^ γ) (s * (γ * ρ ^ (γ - 1))) ρ := by
    simpa [mul_assoc] using (Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).const_mul s
  convert hd using 1
  rw [eulerSoundSpeed_apply]
  have hnonneg : 0 ≤ γ * (s * ρ ^ γ) / ρ := by
    have hpow : 0 ≤ ρ ^ γ := Real.rpow_nonneg hρ.le γ
    positivity
  rw [Real.sq_sqrt hnonneg]
  have hpow : ρ ^ γ = ρ * ρ ^ (γ - 1) := by
    conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
    rw [Real.rpow_add hρ, Real.rpow_one]
  rw [hpow]
  field_simp [hρ.ne']

end Thermodynamics

/-! ### 1D Conservative Variables, Flux Jacobian, and Characteristic Decomposition -/

section Euler1D

/-- 1D conservative state vector `W = [ρ, ρ v, ρ E]^T ∈ Fin 3 → ℝ`. -/
noncomputable def eulerState1D (ρ v E : ℝ) : Fin 3 → ℝ :=
  ![ρ, ρ * v, ρ * E]

theorem eulerState1D_def (ρ v E : ℝ) : eulerState1D ρ v E = ![ρ, ρ * v, ρ * E] := by rfl

@[simp] theorem eulerState1D_zero (ρ v E : ℝ) : eulerState1D ρ v E 0 = ρ := by rfl
@[simp] theorem eulerState1D_one (ρ v E : ℝ) : eulerState1D ρ v E 1 = ρ * v := by rfl
@[simp] theorem eulerState1D_two (ρ v E : ℝ) : eulerState1D ρ v E 2 = ρ * E := by rfl

/-- Density extracted from a 1D conservative state `W = [W₀, W₁, W₂]^T`. -/
def density1D (W : Fin 3 → ℝ) : ℝ := W 0

/-- Velocity `v = W₁ / W₀` extracted from a 1D conservative state `W`. -/
noncomputable def velocity1D (W : Fin 3 → ℝ) : ℝ := W 1 / W 0

/-- Specific total energy `E = W₂ / W₀` extracted from a 1D conservative state `W`. -/
noncomputable def totalEnergy1D (W : Fin 3 → ℝ) : ℝ := W 2 / W 0

/-- Specific internal energy `e(W) = W₂ / W₀ - (W₁ / W₀)² / 2` in 1D. -/
noncomputable def internalEnergy1D (W : Fin 3 → ℝ) : ℝ :=
  totalEnergy1D W - velocity1D W ^ 2 / 2

/-- Polytropic pressure `p(W) = (γ - 1)(W₂ - W₁² / (2 W₀))` in 1D conservative variables. -/
noncomputable def pressure1D (γ : ℝ) (W : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (W 2 - W 1 ^ 2 / (2 * W 0))

/-- Specific entropy `s(W) = p(W) / ρ(W)^γ` in 1D conservative variables. -/
noncomputable def specificEntropy1D (γ : ℝ) (W : Fin 3 → ℝ) : ℝ :=
  eulerSpecificEntropy γ (density1D W) (pressure1D γ W)

/-- Conservative entropy `S(W) = p(W) / ρ(W)^{γ - 1}` in 1D conservative variables. -/
noncomputable def conservativeEntropy1D (γ : ℝ) (W : Fin 3 → ℝ) : ℝ :=
  eulerConservativeEntropy γ (density1D W) (pressure1D γ W)

/-- Speed of sound `c_s(W) = √(γ p(W) / ρ(W))` in 1D conservative variables. -/
noncomputable def soundSpeed1D (γ : ℝ) (W : Fin 3 → ℝ) : ℝ :=
  eulerSoundSpeed γ (density1D W) (pressure1D γ W)

/-- Maximum characteristic wave speed `v_max(W) = |v(W)| + c_s(W)` (`eq:hv_time_dt`). -/
noncomputable def eulerMaxCharSpeed1D (γ : ℝ) (W : Fin 3 → ℝ) : ℝ :=
  |velocity1D W| + soundSpeed1D γ W

@[simp] theorem density1D_apply (W : Fin 3 → ℝ) : density1D W = W 0 := by rfl
@[simp] theorem velocity1D_apply (W : Fin 3 → ℝ) : velocity1D W = W 1 / W 0 := by rfl
@[simp] theorem totalEnergy1D_apply (W : Fin 3 → ℝ) : totalEnergy1D W = W 2 / W 0 := by rfl

@[simp]
theorem internalEnergy1D_apply (W : Fin 3 → ℝ) :
    internalEnergy1D W = W 2 / W 0 - (W 1 / W 0) ^ 2 / 2 := by rfl

@[simp]
theorem pressure1D_apply (γ : ℝ) (W : Fin 3 → ℝ) :
    pressure1D γ W = (γ - 1) * (W 2 - W 1 ^ 2 / (2 * W 0)) := by rfl

@[simp]
theorem specificEntropy1D_apply (γ : ℝ) (W : Fin 3 → ℝ) :
    specificEntropy1D γ W = pressure1D γ W / (W 0) ^ γ := by rfl

@[simp]
theorem conservativeEntropy1D_apply (γ : ℝ) (W : Fin 3 → ℝ) :
    conservativeEntropy1D γ W = pressure1D γ W / (W 0) ^ (γ - 1) := by rfl

@[simp]
theorem soundSpeed1D_apply (γ : ℝ) (W : Fin 3 → ℝ) :
    soundSpeed1D γ W = Real.sqrt (γ * pressure1D γ W / W 0) := by rfl

@[simp]
theorem eulerMaxCharSpeed1D_apply (γ : ℝ) (W : Fin 3 → ℝ) :
    eulerMaxCharSpeed1D γ W = |W 1 / W 0| + Real.sqrt (γ * pressure1D γ W / W 0) := by rfl

theorem pressure1D_eulerState1D (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v E : ℝ) :
    pressure1D γ (eulerState1D ρ v E) = polytropicPressure γ ρ (E - v ^ 2 / 2) := by
  rw [pressure1D_apply, polytropicPressure_def, eulerState1D_zero, eulerState1D_one,
    eulerState1D_two]
  field_simp [hρ]

/-- Closed-form pressure evaluation on a 1D conservative state `eulerState1D ρ v E`:
`p = (γ - 1) ρ (E - v² / 2)`. -/
theorem pressure1D_eulerState1D_apply (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (v E : ℝ) :
    pressure1D γ (eulerState1D ρ v E) = (γ - 1) * ρ * (E - v ^ 2 / 2) := by
  rw [pressure1D_eulerState1D γ hρ v E, polytropicPressure_def]

/-- Velocity extracted from `eulerState1D ρ v E` equals `v` whenever `ρ ≠ 0`. -/
theorem velocity1D_eulerState1D {ρ : ℝ} (hρ : ρ ≠ 0) (v E : ℝ) :
    velocity1D (eulerState1D ρ v E) = v := by
  simp [mul_div_cancel_left₀ _ hρ]

/-- Specific total energy extracted from `eulerState1D ρ v E` equals `E` whenever `ρ ≠ 0`. -/
theorem totalEnergy1D_eulerState1D {ρ : ℝ} (hρ : ρ ≠ 0) (v E : ℝ) :
    totalEnergy1D (eulerState1D ρ v E) = E := by
  simp [mul_div_cancel_left₀ _ hρ]

/-- Conservative-to-primitive-to-conservative round-trip identity
`eulerState1D (density1D W) (velocity1D W) (totalEnergy1D W) = W` whenever `W 0 ≠ 0`. -/
theorem eulerState1D_density_velocity_totalEnergy {W : Fin 3 → ℝ} (hρ : W 0 ≠ 0) :
    eulerState1D (density1D W) (velocity1D W) (totalEnergy1D W) = W := by
  ext i
  fin_cases i
  · rfl
  · simp [mul_div_cancel₀ _ hρ]
  · simp [mul_div_cancel₀ _ hρ]

/-- 1D Euler flux vector `F(W) = [W₁, W₁² / W₀ + p(W), (W₂ + p(W)) W₁ / W₀]^T`. -/
noncomputable def eulerFlux1D (γ : ℝ) (W : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![W 1, W 1 ^ 2 / W 0 + pressure1D γ W, (W 2 + pressure1D γ W) * (W 1 / W 0)]

theorem eulerFlux1D_def (γ : ℝ) (W : Fin 3 → ℝ) :
    eulerFlux1D γ W =
      ![W 1, W 1 ^ 2 / W 0 + pressure1D γ W, (W 2 + pressure1D γ W) * (W 1 / W 0)] := by rfl

@[simp] theorem eulerFlux1D_zero (γ : ℝ) (W : Fin 3 → ℝ) : eulerFlux1D γ W 0 = W 1 := by rfl

@[simp]
theorem eulerFlux1D_one (γ : ℝ) (W : Fin 3 → ℝ) :
    eulerFlux1D γ W 1 = W 1 ^ 2 / W 0 + pressure1D γ W := by rfl

@[simp]
theorem eulerFlux1D_two (γ : ℝ) (W : Fin 3 → ℝ) :
    eulerFlux1D γ W 2 = (W 2 + pressure1D γ W) * (W 1 / W 0) := by rfl

end Euler1D

/-! ### 1D Hybrid-Variable Grid, Third-Order Upwind DDOs, and Inviscid Semi-Discretization -/

section HybridVariable1D

/-- Uniform 1D grid node `x_j = j h` (`j : ℤ`), delegating to
`NumericalAnalysis.uniformGridNode`. -/
def gridNode (h : ℝ) (j : ℤ) : ℝ :=
  NumericalAnalysis.uniformGridNode h j

theorem gridNode_def (h : ℝ) (j : ℤ) : gridNode h j = (j : ℝ) * h := by rfl

@[simp]
theorem gridNode_apply (h : ℝ) (j : ℤ) : gridNode h j = (j : ℝ) * h := by rfl

theorem gridNode_eq_uniformGridNode (h : ℝ) (j : ℤ) :
    gridNode h j = NumericalAnalysis.uniformGridNode h j := by rfl

theorem gridNode_eq_uniformGridPoint (h : ℝ) (j : ℤ) :
    gridNode h j = NumericalAnalysis.uniformGridPoint h j := by
  rw [gridNode_def, NumericalAnalysis.uniformGridPoint_def]

theorem gridNode_zero (h : ℝ) : gridNode h 0 = 0 := by simp

theorem gridNode_add_one (h : ℝ) (j : ℤ) : gridNode h (j + 1) = gridNode h j + h := by
  simp [add_mul]

/-- Uniform 1D cell center `x_{j+1/2} = (x_j + x_{j+1}) / 2 = (j + 1/2) h`. -/
noncomputable def cellCenter (h : ℝ) (j : ℤ) : ℝ :=
  (gridNode h j + gridNode h (j + 1)) / 2

theorem cellCenter_def (h : ℝ) (j : ℤ) :
    cellCenter h j = (gridNode h j + gridNode h (j + 1)) / 2 := by rfl

@[simp]
theorem cellCenter_apply (h : ℝ) (j : ℤ) : cellCenter h j = ((j : ℝ) + 1 / 2) * h := by
  rw [cellCenter_def, gridNode_apply, gridNode_apply]
  push_cast
  ring

/-- Exact cell average `w̄⋆_{j+1/2} = (1 / h) ∫_{x_j}^{x_{j+1}} w(x) dx` over `Ω_j^{j+1}`. -/
noncomputable def exactCellAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (w : ℝ → E) (j : ℤ) : E :=
  h⁻¹ • ∫ x in gridNode h j..gridNode h (j + 1), w x

theorem exactCellAverage_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (w : ℝ → E) (j : ℤ) :
    exactCellAverage h w j = h⁻¹ • ∫ x in gridNode h j..gridNode h (j + 1), w x := by rfl

@[simp]
theorem exactCellAverage_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (w : ℝ → E) (j : ℤ) :
    exactCellAverage h w j = h⁻¹ • ∫ x in gridNode h j..gridNode h (j + 1), w x := by rfl

/-- Linearity of `exactCellAverage` under subtraction of interval-integrable functions. -/
theorem exactCellAverage_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} {u v : ℝ → E} {j : ℤ}
    (hu : IntervalIntegrable u MeasureTheory.volume (gridNode h j) (gridNode h (j + 1)))
    (hv : IntervalIntegrable v MeasureTheory.volume (gridNode h j) (gridNode h (j + 1))) :
    exactCellAverage h (fun x ↦ u x - v x) j =
      exactCellAverage h u j - exactCellAverage h v j := by
  simp only [exactCellAverage_def, intervalIntegral.integral_sub hu hv, smul_sub]

/-- Leftward-biased third-order Hermite discrete differential operator (`eq:hv_1d_ddo_l`):
`[D_x^- w]_j = h⁻¹ (w_{j-1} - (7/2) w̄_{j-1/2} + 2 w_j + (1/2) w̄_{j+1/2})`. -/
noncomputable def ddoLeft {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (wNode wCell : ℤ → E) (j : ℤ) : E :=
  h⁻¹ • (wNode (j - 1) - (7 / 2 : ℝ) • wCell (j - 1) + (2 : ℝ) • wNode j +
    (1 / 2 : ℝ) • wCell j)

theorem ddoLeft_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (wNode wCell : ℤ → E) (j : ℤ) :
    ddoLeft h wNode wCell j =
      h⁻¹ • (wNode (j - 1) - (7 / 2 : ℝ) • wCell (j - 1) + (2 : ℝ) • wNode j +
        (1 / 2 : ℝ) • wCell j) := by rfl

@[simp]
theorem ddoLeft_real_apply (h : ℝ) (wNode wCell : ℤ → ℝ) (j : ℤ) :
    ddoLeft h wNode wCell j =
      (wNode (j - 1) - (7 / 2 : ℝ) * wCell (j - 1) + 2 * wNode j + (1 / 2 : ℝ) * wCell j) / h := by
  simp [ddoLeft_def, div_eq_inv_mul]

/-- Linearity of `ddoLeft` under arbitrary `ℝ`-linear combinations of nodal and cell inputs. -/
theorem ddoLeft_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h a b : ℝ) (uNode uCell vNode vCell : ℤ → E) (j : ℤ) :
    ddoLeft h (fun k ↦ a • uNode k + b • vNode k)
        (fun k ↦ a • uCell k + b • vCell k) j =
      a • ddoLeft h uNode uCell j + b • ddoLeft h vNode vCell j := by
  simp only [ddoLeft_def]
  module

theorem ddoLeft_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (uNode uCell vNode vCell : ℤ → E) (j : ℤ) :
    ddoLeft h (fun k ↦ uNode k + vNode k) (fun k ↦ uCell k + vCell k) j =
      ddoLeft h uNode uCell j + ddoLeft h vNode vCell j := by
  simp only [ddoLeft_def]
  module

theorem ddoLeft_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (uNode uCell vNode vCell : ℤ → E) (j : ℤ) :
    ddoLeft h (fun k ↦ uNode k - vNode k) (fun k ↦ uCell k - vCell k) j =
      ddoLeft h uNode uCell j - ddoLeft h vNode vCell j := by
  simp only [ddoLeft_def]
  module

theorem ddoLeft_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h a : ℝ) (wNode wCell : ℤ → E) (j : ℤ) :
    ddoLeft h (fun k ↦ a • wNode k) (fun k ↦ a • wCell k) j =
      a • ddoLeft h wNode wCell j := by
  simp only [ddoLeft_def]
  module

/-- Rightward-biased third-order Hermite discrete differential operator (`eq:hv_1d_ddo_r`):
`[D_x^+ w]_j = h⁻¹ (-(1/2) w̄_{j-1/2} - 2 w_j + (7/2) w̄_{j+1/2} - w_{j+1})`. -/
noncomputable def ddoRight {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (wNode wCell : ℤ → E) (j : ℤ) : E :=
  h⁻¹ • (-(1 / 2 : ℝ) • wCell (j - 1) - (2 : ℝ) • wNode j +
    (7 / 2 : ℝ) • wCell j - wNode (j + 1))

theorem ddoRight_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (wNode wCell : ℤ → E) (j : ℤ) :
    ddoRight h wNode wCell j =
      h⁻¹ • (-(1 / 2 : ℝ) • wCell (j - 1) - (2 : ℝ) • wNode j +
        (7 / 2 : ℝ) • wCell j - wNode (j + 1)) := by rfl

@[simp]
theorem ddoRight_real_apply (h : ℝ) (wNode wCell : ℤ → ℝ) (j : ℤ) :
    ddoRight h wNode wCell j =
      (-(1 / 2 : ℝ) * wCell (j - 1) - 2 * wNode j + (7 / 2 : ℝ) * wCell j - wNode (j + 1)) / h := by
  simp [ddoRight_def, div_eq_inv_mul]

/-- Linearity of `ddoRight` under arbitrary `ℝ`-linear combinations of nodal and cell inputs. -/
theorem ddoRight_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h a b : ℝ) (uNode uCell vNode vCell : ℤ → E) (j : ℤ) :
    ddoRight h (fun k ↦ a • uNode k + b • vNode k)
        (fun k ↦ a • uCell k + b • vCell k) j =
      a • ddoRight h uNode uCell j + b • ddoRight h vNode vCell j := by
  simp only [ddoRight_def]
  module

theorem ddoRight_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (uNode uCell vNode vCell : ℤ → E) (j : ℤ) :
    ddoRight h (fun k ↦ uNode k + vNode k) (fun k ↦ uCell k + vCell k) j =
      ddoRight h uNode uCell j + ddoRight h vNode vCell j := by
  simp only [ddoRight_def]
  module

theorem ddoRight_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (uNode uCell vNode vCell : ℤ → E) (j : ℤ) :
    ddoRight h (fun k ↦ uNode k - vNode k) (fun k ↦ uCell k - vCell k) j =
      ddoRight h uNode uCell j - ddoRight h vNode vCell j := by
  simp only [ddoRight_def]
  module

theorem ddoRight_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h a : ℝ) (wNode wCell : ℤ → E) (j : ℤ) :
    ddoRight h (fun k ↦ a • wNode k) (fun k ↦ a • wCell k) j =
      a • ddoRight h wNode wCell j := by
  simp only [ddoRight_def]
  module

private lemma exactCellAverage_cubic (a₀ a₁ a₂ a₃ : ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    exactCellAverage h (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) j =
      a₀ + a₁ * (gridNode h j + h / 2) +
        a₂ * (gridNode h j ^ 2 + gridNode h j * h + h ^ 2 / 3) +
        a₃ * (gridNode h j ^ 3 + (3 / 2 : ℝ) * gridNode h j ^ 2 * h +
          gridNode h j * h ^ 2 + h ^ 3 / 4) := by
  let F : ℝ → ℝ := fun x ↦ a₀ * x + a₁ / 2 * x ^ 2 + a₂ / 3 * x ^ 3 + a₃ / 4 * x ^ 4
  have hderiv : ∀ x ∈ Set.uIcc (gridNode h j) (gridNode h (j + 1)),
      HasDerivAt F (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ a₀ * y) a₀ x := by
      simpa using (hasDerivAt_id x).const_mul a₀
    have h2 : HasDerivAt (fun y : ℝ ↦ a₁ / 2 * y ^ 2) (a₁ * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (a₁ / 2) using 1; ring
    have h3 : HasDerivAt (fun y : ℝ ↦ a₂ / 3 * y ^ 3) (a₂ * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (a₂ / 3) using 1; ring
    have h4 : HasDerivAt (fun y : ℝ ↦ a₃ / 4 * y ^ 4) (a₃ * x ^ 3) x := by
      convert (hasDerivAt_pow 4 x).const_mul (a₃ / 4) using 1; ring
    exact ((h1.add h2).add h3).add h4
  have hint : IntervalIntegrable (fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3)
      MeasureTheory.volume (gridNode h j) (gridNode h (j + 1)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3).intervalIntegrable
      _ _
  rw [exactCellAverage_apply, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, gridNode_add_one]
  dsimp [F]
  field_simp [hh]
  ring

/-- Third-order spatial consistency: `ddoLeft` is exact on every cubic polynomial
`w(x) = a₀ + a₁ x + a₂ x² + a₃ x³` (returning `w'(x_j)` identically), so Taylor expansion gives
`[D_x^- w⋆]_j = w'(x_j) + O(h³)` (`section_hv.tex` L65–69). -/
theorem ddoLeft_exact_cubic (a₀ a₁ a₂ a₃ : ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    let w : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3
    ddoLeft h (fun k ↦ w (gridNode h k)) (exactCellAverage h w) j =
      a₁ + 2 * a₂ * gridNode h j + 3 * a₃ * gridNode h j ^ 2 := by
  intro w
  rw [ddoLeft_real_apply, exactCellAverage_cubic a₀ a₁ a₂ a₃ hh (j - 1),
    exactCellAverage_cubic a₀ a₁ a₂ a₃ hh j]
  dsimp [w]
  simp only [gridNode_apply]
  push_cast
  field_simp [hh]
  ring

/-- Third-order spatial consistency: `ddoRight` is exact on every cubic polynomial
`w(x) = a₀ + a₁ x + a₂ x² + a₃ x³` (returning `w'(x_j)` identically), so Taylor expansion gives
`[D_x^+ w⋆]_j = w'(x_j) + O(h³)` (`section_hv.tex` L65–69). -/
theorem ddoRight_exact_cubic (a₀ a₁ a₂ a₃ : ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    let w : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3
    ddoRight h (fun k ↦ w (gridNode h k)) (exactCellAverage h w) j =
      a₁ + 2 * a₂ * gridNode h j + 3 * a₃ * gridNode h j ^ 2 := by
  intro w
  rw [ddoRight_real_apply, exactCellAverage_cubic a₀ a₁ a₂ a₃ hh (j - 1),
    exactCellAverage_cubic a₀ a₁ a₂ a₃ hh j]
  dsimp [w]
  simp only [gridNode_apply]
  push_cast
  field_simp [hh]
  ring

private lemma gridNode_mem_uIcc (h : ℝ) (j : ℤ) :
    gridNode h j ∈ Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1)) := by
  rw [Set.mem_uIcc]
  simp only [gridNode_apply]
  push_cast
  rcases le_total 0 h with hh | hh
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

private lemma uIcc_gridNode_left_subset (h : ℝ) (j : ℤ) :
    Set.uIcc (gridNode h (j - 1)) (gridNode h j) ⊆
      Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1)) :=
  Set.uIcc_subset_uIcc Set.left_mem_uIcc (gridNode_mem_uIcc h j)

private lemma uIcc_gridNode_right_subset (h : ℝ) (j : ℤ) :
    Set.uIcc (gridNode h j) (gridNode h (j + 1)) ⊆
      Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1)) :=
  Set.uIcc_subset_uIcc (gridNode_mem_uIcc h j) Set.right_mem_uIcc

private lemma abs_sub_gridNode_le {h : ℝ} (j : ℤ) {x : ℝ}
    (hx : x ∈ Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1))) :
    |x - gridNode h j| ≤ |h| := by
  rw [Set.mem_uIcc] at hx
  simp only [gridNode_apply] at hx ⊢
  push_cast at hx
  rw [abs_le]
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [abs_of_nonpos hh]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

private noncomputable def cubicTaylorPoly (w : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  let a₀ := w x₀
  let a₁ := iteratedDeriv 1 w x₀
  let a₂ := iteratedDeriv 2 w x₀ / 2
  let a₃ := iteratedDeriv 3 w x₀ / 6
  (a₀ - a₁ * x₀ + a₂ * x₀ ^ 2 - a₃ * x₀ ^ 3) +
    (a₁ - 2 * a₂ * x₀ + 3 * a₃ * x₀ ^ 2) * x +
    (a₂ - 3 * a₃ * x₀) * x ^ 2 + a₃ * x ^ 3

private lemma cubicTaylorPoly_eq_expanded (w : ℝ → ℝ) (x₀ x : ℝ) :
    cubicTaylorPoly w x₀ x =
      w x₀ + iteratedDeriv 1 w x₀ * (x - x₀) +
        (iteratedDeriv 2 w x₀ / 2) * (x - x₀) ^ 2 +
        (iteratedDeriv 3 w x₀ / 6) * (x - x₀) ^ 3 := by
  simp only [cubicTaylorPoly]
  ring

private lemma continuous_cubicTaylorPoly (w : ℝ → ℝ) (x₀ : ℝ) :
    Continuous (cubicTaylorPoly w x₀) := by
  unfold cubicTaylorPoly
  fun_prop

private lemma cubicTaylorPoly_eq_poly (w : ℝ → ℝ) (x₀ : ℝ) :
    cubicTaylorPoly w x₀ = fun x ↦
      (w x₀ - iteratedDeriv 1 w x₀ * x₀ + (iteratedDeriv 2 w x₀ / 2) * x₀ ^ 2 -
        (iteratedDeriv 3 w x₀ / 6) * x₀ ^ 3) +
      (iteratedDeriv 1 w x₀ - 2 * (iteratedDeriv 2 w x₀ / 2) * x₀ +
        3 * (iteratedDeriv 3 w x₀ / 6) * x₀ ^ 2) * x +
      (iteratedDeriv 2 w x₀ / 2 - 3 * (iteratedDeriv 3 w x₀ / 6) * x₀) * x ^ 2 +
      (iteratedDeriv 3 w x₀ / 6) * x ^ 3 := by
  ext x
  rfl

private lemma ddoLeft_cubicTaylorPoly (w : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    ddoLeft h (fun k ↦ cubicTaylorPoly w (gridNode h j) (gridNode h k))
      (exactCellAverage h (cubicTaylorPoly w (gridNode h j))) j = deriv w (gridNode h j) := by
  rw [cubicTaylorPoly_eq_poly, ddoLeft_exact_cubic _ _ _ _ hh j, ← iteratedDeriv_one]
  ring

private lemma ddoRight_cubicTaylorPoly (w : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    ddoRight h (fun k ↦ cubicTaylorPoly w (gridNode h j) (gridNode h k))
      (exactCellAverage h (cubicTaylorPoly w (gridNode h j))) j = deriv w (gridNode h j) := by
  rw [cubicTaylorPoly_eq_poly, ddoRight_exact_cubic _ _ _ _ hh j, ← iteratedDeriv_one]
  ring

private lemma abs_sub_cubicTaylorPoly_le {w : ℝ → ℝ} {h M : ℝ} (hw : ContDiff ℝ 4 w) (j : ℤ)
    (hM : ∀ x ∈ Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1)), |iteratedDeriv 4 w x| ≤ M)
    {x : ℝ} (hx : x ∈ Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1))) :
    |w x - cubicTaylorPoly w (gridNode h j) x| ≤ (M / 24) * |h| ^ 4 := by
  set x₀ := gridNode h j
  have hM0 : 0 ≤ M :=
    (abs_nonneg (iteratedDeriv 4 w x₀)).trans (hM x₀ (gridNode_mem_uIcc h j))
  by_cases hx0 : x = x₀
  · subst hx0
    have hzero : w x₀ - cubicTaylorPoly w x₀ x₀ = 0 := by
      rw [cubicTaylorPoly_eq_expanded]
      ring
    rw [hzero, abs_zero]
    positivity
  · have htaylor := taylor_mean_remainder_lagrange_iteratedDeriv (f := w) (x := x) (x₀ := x₀)
      (n := 3) (Ne.symm hx0) hw.contDiffOn
    rcases htaylor with ⟨x', hx', hrem⟩
    have hid (k : ℕ) (hk : k ≤ 3) :
        iteratedDerivWithin k w (Set.uIcc x₀ x) x₀ = iteratedDeriv k w x₀ := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc (Ne.symm hx0))
          ((hw.of_le (by exact_mod_cast (by omega : k ≤ 4))).contDiffAt) Set.left_mem_uIcc]
    have hpoly : taylorWithinEval w 3 (Set.uIcc x₀ x) x₀ x = cubicTaylorPoly w x₀ x := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), hid 3 (by omega),
        iteratedDeriv_zero, cubicTaylorPoly_eq_expanded]
      simp only [Nat.factorial, Nat.cast_mul, smul_eq_mul, pow_zero, mul_one, pow_one]
      ring
    rw [hpoly] at hrem
    have hx'mem : x' ∈ Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1)) :=
      Set.uIcc_subset_uIcc (gridNode_mem_uIcc h j) hx (Set.uIoo_subset_uIcc_self hx')
    have hderiv4 : |iteratedDeriv 4 w x'| ≤ M := hM x' hx'mem
    have hdist : |x - x₀| ≤ |h| := abs_sub_gridNode_le j hx
    rw [hrem, abs_div, abs_mul, abs_pow]
    have hfact : |(((3 + 1).factorial : ℕ) : ℝ)| = 24 := by norm_num [Nat.factorial]
    rw [hfact]
    calc |iteratedDeriv 4 w x'| * |x - x₀| ^ 4 / 24
        ≤ M * |h| ^ 4 / 24 := by gcongr
      _ = (M / 24) * |h| ^ 4 := by ring

private lemma abs_exactCellAverage_sub_cubicTaylorPoly_le {w : ℝ → ℝ} {h M : ℝ} (hh : h ≠ 0)
    (hw : ContDiff ℝ 4 w) (j k : ℤ)
    (hM : ∀ x ∈ Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1)), |iteratedDeriv 4 w x| ≤ M)
    (hk : Set.uIcc (gridNode h k) (gridNode h (k + 1)) ⊆
      Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1))) :
    |exactCellAverage h (fun x ↦ w x - cubicTaylorPoly w (gridNode h j) x) k| ≤
      (M / 24) * |h| ^ 4 := by
  let r : ℝ → ℝ := fun x ↦ w x - cubicTaylorPoly w (gridNode h j) x
  have hint : |∫ x in gridNode h k..gridNode h (k + 1), r x| ≤
      ((M / 24) * |h| ^ 4) * |gridNode h (k + 1) - gridNode h k| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := gridNode h k)
        (b := gridNode h (k + 1)) (f := r) (C := (M / 24) * |h| ^ 4)
        fun x hxI ↦ abs_sub_cubicTaylorPoly_le hw j hM (hk (Set.uIoc_subset_uIcc hxI))
  have hdiff : gridNode h (k + 1) - gridNode h k = h := by
    rw [gridNode_add_one]
    ring
  rw [hdiff] at hint
  rw [exactCellAverage_apply, smul_eq_mul, abs_mul, abs_inv]
  have hha : |h| ≠ 0 := abs_ne_zero.mpr hh
  calc |h|⁻¹ * |∫ x in gridNode h k..gridNode h (k + 1), r x|
      ≤ |h|⁻¹ * (((M / 24) * |h| ^ 4) * |h|) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (abs_nonneg h))
    _ = (M / 24) * |h| ^ 4 := by
        field_simp [hha]

/-- Third-order spatial consistency bound (`section_hv.tex` L65–69): for any `C⁴` function
`w : ℝ → ℝ` with `|w⁽⁴⁾| ≤ M` on `Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1))` and
`h ≠ 0`, `|[D_x^- w⋆]_j - w'(x_j)| ≤ (5 M / 24) |h|³`. -/
theorem ddoLeft_error_bound {w : ℝ → ℝ} {h M : ℝ} (hh : h ≠ 0) (hw : ContDiff ℝ 4 w)
    (j : ℤ)
    (hM : ∀ x ∈ Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1)), |iteratedDeriv 4 w x| ≤ M) :
    |ddoLeft h (fun k ↦ w (gridNode h k)) (exactCellAverage h w) j - deriv w (gridNode h j)| ≤
      (5 * M / 24) * |h| ^ 3 := by
  let P : ℝ → ℝ := cubicTaylorPoly w (gridNode h j)
  let r : ℝ → ℝ := fun x ↦ w x - P x
  have hPcont : Continuous P := continuous_cubicTaylorPoly w (gridNode h j)
  have hsub :
      ddoLeft h (fun k ↦ w (gridNode h k)) (exactCellAverage h w) j - deriv w (gridNode h j) =
        ddoLeft h (fun k ↦ r (gridNode h k)) (exactCellAverage h r) j := by
    rw [← ddoLeft_cubicTaylorPoly w hh j, ← ddoLeft_sub]
    congr 1
    ext k
    exact (exactCellAverage_sub (hw.continuous.intervalIntegrable _ _)
      (hPcont.intervalIntegrable _ _)).symm
  have hr0 : r (gridNode h j) = 0 := by
    simp only [r, P, cubicTaylorPoly_eq_expanded]
    ring
  have hr_left : |r (gridNode h (j - 1))| ≤ (M / 24) * |h| ^ 4 :=
    abs_sub_cubicTaylorPoly_le hw j hM Set.left_mem_uIcc
  have hc_left : |exactCellAverage h r (j - 1)| ≤ (M / 24) * |h| ^ 4 :=
    abs_exactCellAverage_sub_cubicTaylorPoly_le hh hw j (j - 1) hM (by
      simpa using uIcc_gridNode_left_subset h j)
  have hc_right : |exactCellAverage h r j| ≤ (M / 24) * |h| ^ 4 :=
    abs_exactCellAverage_sub_cubicTaylorPoly_le hh hw j j hM (uIcc_gridNode_right_subset h j)
  rw [hsub, ddoLeft_real_apply, hr0, mul_zero, add_zero, abs_div]
  have hnum :
      |r (gridNode h (j - 1)) - (7 / 2 : ℝ) * exactCellAverage h r (j - 1) +
          (1 / 2 : ℝ) * exactCellAverage h r j| ≤
        (5 * M / 24) * |h| ^ 4 := by
    have htri :
        |r (gridNode h (j - 1)) - (7 / 2 : ℝ) * exactCellAverage h r (j - 1) +
            (1 / 2 : ℝ) * exactCellAverage h r j| ≤
          |r (gridNode h (j - 1))| + (7 / 2 : ℝ) * |exactCellAverage h r (j - 1)| +
            (1 / 2 : ℝ) * |exactCellAverage h r j| := by
      have h1 := abs_add_le
        (r (gridNode h (j - 1)) - (7 / 2 : ℝ) * exactCellAverage h r (j - 1))
        ((1 / 2 : ℝ) * exactCellAverage h r j)
      have h2 := abs_sub (r (gridNode h (j - 1))) ((7 / 2 : ℝ) * exactCellAverage h r (j - 1))
      rw [abs_mul, show |(7 / 2 : ℝ)| = 7 / 2 by norm_num] at h2
      rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at h1
      linarith
    linarith
  have hha : |h| ≠ 0 := abs_ne_zero.mpr hh
  calc |r (gridNode h (j - 1)) - (7 / 2 : ℝ) * exactCellAverage h r (j - 1) +
          (1 / 2 : ℝ) * exactCellAverage h r j| / |h|
      ≤ ((5 * M / 24) * |h| ^ 4) / |h| :=
        div_le_div_of_nonneg_right hnum (abs_nonneg h)
    _ = (5 * M / 24) * |h| ^ 3 := by
        field_simp [hha]

/-- Third-order spatial consistency bound (`section_hv.tex` L65–69): for any `C⁴` function
`w : ℝ → ℝ` with `|w⁽⁴⁾| ≤ M` on `Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1))` and
`h ≠ 0`, `|[D_x^+ w⋆]_j - w'(x_j)| ≤ (5 M / 24) |h|³`. -/
theorem ddoRight_error_bound {w : ℝ → ℝ} {h M : ℝ} (hh : h ≠ 0) (hw : ContDiff ℝ 4 w)
    (j : ℤ)
    (hM : ∀ x ∈ Set.uIcc (gridNode h (j - 1)) (gridNode h (j + 1)), |iteratedDeriv 4 w x| ≤ M) :
    |ddoRight h (fun k ↦ w (gridNode h k)) (exactCellAverage h w) j - deriv w (gridNode h j)| ≤
      (5 * M / 24) * |h| ^ 3 := by
  let P : ℝ → ℝ := cubicTaylorPoly w (gridNode h j)
  let r : ℝ → ℝ := fun x ↦ w x - P x
  have hPcont : Continuous P := continuous_cubicTaylorPoly w (gridNode h j)
  have hsub :
      ddoRight h (fun k ↦ w (gridNode h k)) (exactCellAverage h w) j - deriv w (gridNode h j) =
        ddoRight h (fun k ↦ r (gridNode h k)) (exactCellAverage h r) j := by
    rw [← ddoRight_cubicTaylorPoly w hh j, ← ddoRight_sub]
    congr 1
    ext k
    exact (exactCellAverage_sub (hw.continuous.intervalIntegrable _ _)
      (hPcont.intervalIntegrable _ _)).symm
  have hr0 : r (gridNode h j) = 0 := by
    simp only [r, P, cubicTaylorPoly_eq_expanded]
    ring
  have hr_right : |r (gridNode h (j + 1))| ≤ (M / 24) * |h| ^ 4 :=
    abs_sub_cubicTaylorPoly_le hw j hM Set.right_mem_uIcc
  have hc_left : |exactCellAverage h r (j - 1)| ≤ (M / 24) * |h| ^ 4 :=
    abs_exactCellAverage_sub_cubicTaylorPoly_le hh hw j (j - 1) hM (by
      simpa using uIcc_gridNode_left_subset h j)
  have hc_right : |exactCellAverage h r j| ≤ (M / 24) * |h| ^ 4 :=
    abs_exactCellAverage_sub_cubicTaylorPoly_le hh hw j j hM (uIcc_gridNode_right_subset h j)
  rw [hsub, ddoRight_real_apply, hr0, mul_zero, sub_zero, abs_div]
  have hnum :
      |-(1 / 2 : ℝ) * exactCellAverage h r (j - 1) + (7 / 2 : ℝ) * exactCellAverage h r j -
          r (gridNode h (j + 1))| ≤
        (5 * M / 24) * |h| ^ 4 := by
    have htri :
        |-(1 / 2 : ℝ) * exactCellAverage h r (j - 1) + (7 / 2 : ℝ) * exactCellAverage h r j -
            r (gridNode h (j + 1))| ≤
          (1 / 2 : ℝ) * |exactCellAverage h r (j - 1)| +
            (7 / 2 : ℝ) * |exactCellAverage h r j| + |r (gridNode h (j + 1))| := by
      have h1 := abs_sub
        (-(1 / 2 : ℝ) * exactCellAverage h r (j - 1) + (7 / 2 : ℝ) * exactCellAverage h r j)
        (r (gridNode h (j + 1)))
      have h2 := abs_add_le
        (-(1 / 2 : ℝ) * exactCellAverage h r (j - 1))
        ((7 / 2 : ℝ) * exactCellAverage h r j)
      rw [abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num] at h2
      rw [abs_mul, show |(7 / 2 : ℝ)| = 7 / 2 by norm_num] at h2
      linarith
    linarith
  have hha : |h| ≠ 0 := abs_ne_zero.mpr hh
  calc |-(1 / 2 : ℝ) * exactCellAverage h r (j - 1) + (7 / 2 : ℝ) * exactCellAverage h r j -
          r (gridNode h (j + 1))| / |h|
      ≤ ((5 * M / 24) * |h| ^ 4) / |h| :=
        div_le_div_of_nonneg_right hnum (abs_nonneg h)
    _ = (5 * M / 24) * |h| ^ 3 := by
        field_simp [hha]

/-- Characteristic-wise upwind discrete differential operator `[D_x (R_{j₀}⁻¹ W)]_{j₀}`
(`eq:hv_1d_ddo`), choosing `ddoLeft` when `λ_{j₀,k} > 0` and `ddoRight` when `λ_{j₀,k} ≤ 0`. -/
noncomputable def ddoChar1D {m : ℕ} (h : ℝ) (Rinv : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (WNode WCell : ℤ → Fin m → ℝ) (j₀ : ℤ) (k : Fin m) : ℝ :=
  let yNode : ℤ → ℝ := fun j ↦ (Rinv *ᵥ WNode j) k
  let yCell : ℤ → ℝ := fun j ↦ (Rinv *ᵥ WCell j) k
  if 0 < lam k then ddoLeft h yNode yCell j₀ else ddoRight h yNode yCell j₀

theorem ddoChar1D_def {m : ℕ} (h : ℝ) (Rinv : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (WNode WCell : ℤ → Fin m → ℝ) (j₀ : ℤ) (k : Fin m) :
    ddoChar1D h Rinv lam WNode WCell j₀ k =
      if 0 < lam k then
        ddoLeft h (fun j ↦ (Rinv *ᵥ WNode j) k) (fun j ↦ (Rinv *ᵥ WCell j) k) j₀
      else
        ddoRight h (fun j ↦ (Rinv *ᵥ WNode j) k) (fun j ↦ (Rinv *ᵥ WCell j) k) j₀ := by rfl

@[simp]
theorem ddoChar1D_of_pos {m : ℕ} (h : ℝ) (Rinv : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (WNode WCell : ℤ → Fin m → ℝ) (j₀ : ℤ) {k : Fin m}
    (hk : 0 < lam k) :
    ddoChar1D h Rinv lam WNode WCell j₀ k =
      ddoLeft h (fun j ↦ (Rinv *ᵥ WNode j) k) (fun j ↦ (Rinv *ᵥ WCell j) k) j₀ := by
  rw [ddoChar1D_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]

@[simp]
theorem ddoChar1D_of_nonpos {m : ℕ} (h : ℝ) (Rinv : Matrix (Fin m) (Fin m) ℝ)
    (lam : Fin m → ℝ) (WNode WCell : ℤ → Fin m → ℝ) (j₀ : ℤ) {k : Fin m}
    (hk : lam k ≤ 0) :
    ddoChar1D h Rinv lam WNode WCell j₀ k =
      ddoRight h (fun j ↦ (Rinv *ᵥ WNode j) k) (fun j ↦ (Rinv *ᵥ WCell j) k) j₀ := by
  rw [ddoChar1D_def, ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (not_lt.mpr hk)]

/-- Inviscid semi-discrete cell-average residual `(1 / h) (F(W_{j+1}) - F(W_j))` in
`W̄'_{j+1/2} + R_cell = 0` (`eq:hv_1d_cell`). -/
noncomputable def hvSemiCellRhs1D {m : ℕ} (h : ℝ) (F : (Fin m → ℝ) → (Fin m → ℝ))
    (WNode : ℤ → Fin m → ℝ) (j : ℤ) : Fin m → ℝ :=
  h⁻¹ • (F (WNode (j + 1)) - F (WNode j))

theorem hvSemiCellRhs1D_def {m : ℕ} (h : ℝ) (F : (Fin m → ℝ) → (Fin m → ℝ))
    (WNode : ℤ → Fin m → ℝ) (j : ℤ) :
    hvSemiCellRhs1D h F WNode j = h⁻¹ • (F (WNode (j + 1)) - F (WNode j)) := by rfl

@[simp]
theorem hvSemiCellRhs1D_apply {m : ℕ} (h : ℝ) (F : (Fin m → ℝ) → (Fin m → ℝ))
    (WNode : ℤ → Fin m → ℝ) (j : ℤ) (k : Fin m) :
    hvSemiCellRhs1D h F WNode j k = (F (WNode (j + 1)) k - F (WNode j) k) / h := by
  simp [hvSemiCellRhs1D_def, div_eq_inv_mul]

/-- Discrete conservation of cell averages on an `N`-cell periodic grid:
`∑_{j=0}^{N-1} h R_cell,j = 0`. -/
theorem sum_hvSemiCellRhs1D_periodic_eq_zero {m N : ℕ} {h : ℝ} (hh : h ≠ 0)
    (F : (Fin m → ℝ) → (Fin m → ℝ)) {WNode : ℤ → Fin m → ℝ}
    (hper : Function.Periodic WNode (N : ℤ)) :
    ∑ j ∈ Finset.range N, h • hvSemiCellRhs1D h F WNode (j : ℤ) = 0 := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvSemiCellRhs1D_apply,
    mul_div_cancel₀ _ hh, Pi.zero_apply]
  have htel :
      ∑ j ∈ Finset.range N, (F (WNode ((j : ℤ) + 1)) k - F (WNode (j : ℤ)) k) =
        F (WNode (N : ℤ)) k - F (WNode 0) k := by
    simpa using Finset.sum_range_sub (fun n : ℕ ↦ F (WNode (n : ℤ)) k) N
  rw [htel]
  have hN0 : WNode (N : ℤ) = WNode 0 := by simpa using hper 0
  rw [hN0, sub_self]

/-- Inviscid semi-discrete nodal residual `R_j Λ_j [D_x (R_j⁻¹ W)]_j` in `W'_j + R_node = 0`
(`eq:hv_1d_node`). -/
noncomputable def hvSemiNodeRhs1D {m : ℕ} (h : ℝ)
    (R Rinv : ℤ → Matrix (Fin m) (Fin m) ℝ) (lam : ℤ → Fin m → ℝ)
    (WNode WCell : ℤ → Fin m → ℝ) (j : ℤ) : Fin m → ℝ :=
  (R j * Matrix.diagonal (lam j)) *ᵥ ddoChar1D h (Rinv j) (lam j) WNode WCell j

theorem hvSemiNodeRhs1D_def {m : ℕ} (h : ℝ)
    (R Rinv : ℤ → Matrix (Fin m) (Fin m) ℝ) (lam : ℤ → Fin m → ℝ)
    (WNode WCell : ℤ → Fin m → ℝ) (j : ℤ) :
    hvSemiNodeRhs1D h R Rinv lam WNode WCell j =
      (R j * Matrix.diagonal (lam j)) *ᵥ ddoChar1D h (Rinv j) (lam j) WNode WCell j := by rfl

end HybridVariable1D

/-! ### Artificial Viscosity Scaling Matrix and Centered Discretization (§2.2) -/

section ArtificialViscosity1D

/-- 1D Euler artificial-viscosity scaling matrix `A(W) = [[1,0,0],[-v,1,0],[-E,0,1]]`
(`eq:hv_av_scale`). -/
noncomputable def eulerScalingMatrix1D (W : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 0
    | 1, 0 => -velocity1D W
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => -totalEnergy1D W
    | 2, 1 => 0
    | 2, 2 => 1

theorem eulerScalingMatrix1D_def (W : Fin 3 → ℝ) :
    eulerScalingMatrix1D W = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => -velocity1D W | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => -totalEnergy1D W | 2, 1 => 0 | 2, 2 => 1 := by rfl

/-- Action of `eulerScalingMatrix1D` on `W_x = [(ρ)_x, (ρ v)_x, (ρ E)_x]^T`: for smooth states
with `ρ v_x = (ρ v)_x - v ρ_x` and `ρ E_x = (ρ E)_x - E ρ_x`, the diffusive flux equals
`[ρ_x, ρ v_x, ρ E_x]^T` (`eq:hv_av_scale`), vanishing on spatially uniform velocity and total
energy when `E_x = 0` so total energy conservation is preserved in divergence form. -/
theorem eulerScalingMatrix1D_mulVec {ρ v E ρx vx Ex : ℝ} (hρ : ρ ≠ 0) :
    eulerScalingMatrix1D (eulerState1D ρ v E) *ᵥ
        ![ρx, ρ * vx + v * ρx, ρ * Ex + E * ρx] =
      ![ρx, ρ * vx, ρ * Ex] := by
  ext i
  fin_cases i <;>
    simp [eulerScalingMatrix1D, velocity1D, totalEnergy1D, eulerState1D,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp [hρ] <;> ring

/-- Centered first-derivative HV operator `[D_x^c W]_j = h⁻¹ (W̄_{j+1/2} - W̄_{j-1/2})`
(`eq:hv_av_dx_c`), delegating to `NumericalAnalysis.FiniteVolume.backwardDiff`. -/
noncomputable def ddoCentralFirst {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (WCell : ℤ → E) (j : ℤ) : E :=
  NumericalAnalysis.FiniteVolume.backwardDiff h WCell j

theorem ddoCentralFirst_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (WCell : ℤ → E) (j : ℤ) :
    ddoCentralFirst h WCell j = h⁻¹ • (WCell j - WCell (j - 1)) := by rfl

theorem ddoCentralFirst_eq_backwardDiff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (WCell : ℤ → E) (j : ℤ) :
    ddoCentralFirst h WCell j = NumericalAnalysis.FiniteVolume.backwardDiff h WCell j := by rfl

@[simp]
theorem ddoCentralFirst_real_apply (h : ℝ) (WCell : ℤ → ℝ) (j : ℤ) :
    ddoCentralFirst h WCell j = (WCell j - WCell (j - 1)) / h := by
  simp [ddoCentralFirst_def, div_eq_inv_mul]

theorem ddoCentralFirst_real_eq_bwdDiff (h : ℝ) (WCell : ℤ → ℝ) (j : ℤ) :
    ddoCentralFirst h WCell j = NumericalAnalysis.bwdDiff h WCell j := by
  rw [ddoCentralFirst_real_apply, NumericalAnalysis.bwdDiff_def]

/-- Centered second-derivative HV operator
`[D_{xx}^c W]_j = h⁻² (3 W̄_{j-1/2} - 6 W_j + 3 W̄_{j+1/2})` (`eq:hv_av_dxx_c`). -/
noncomputable def ddoCentralSecond {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (WNode WCell : ℤ → E) (j : ℤ) : E :=
  (h ^ 2)⁻¹ • ((3 : ℝ) • WCell (j - 1) - (6 : ℝ) • WNode j + (3 : ℝ) • WCell j)

theorem ddoCentralSecond_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (WNode WCell : ℤ → E) (j : ℤ) :
    ddoCentralSecond h WNode WCell j =
      (h ^ 2)⁻¹ • ((3 : ℝ) • WCell (j - 1) - (6 : ℝ) • WNode j + (3 : ℝ) • WCell j) := by rfl

@[simp]
theorem ddoCentralSecond_real_apply (h : ℝ) (WNode WCell : ℤ → ℝ) (j : ℤ) :
    ddoCentralSecond h WNode WCell j =
      (3 * WCell (j - 1) - 6 * WNode j + 3 * WCell j) / h ^ 2 := by
  simp [ddoCentralSecond_def, div_eq_inv_mul]

/-- Second-order spatial consistency: `ddoCentralFirst` is exact on quadratic polynomials
`w(x) = a₀ + a₁ x + a₂ x²`, returning `w'(x_j)`. -/
theorem ddoCentralFirst_exact_quadratic (a₀ a₁ a₂ : ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    let w : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2
    ddoCentralFirst h (exactCellAverage h w) j = a₁ + 2 * a₂ * gridNode h j := by
  intro w
  have hw : w = fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + 0 * x ^ 3 := by ext x; simp [w]
  rw [ddoCentralFirst_real_apply, hw, exactCellAverage_cubic a₀ a₁ a₂ 0 hh j,
    exactCellAverage_cubic a₀ a₁ a₂ 0 hh (j - 1)]
  simp only [gridNode_apply]
  push_cast
  field_simp [hh]
  ring

/-- Second-order spatial consistency: `ddoCentralSecond` is exact on cubic polynomials
`w(x) = a₀ + a₁ x + a₂ x² + a₃ x³`, returning `w''(x_j)`. -/
theorem ddoCentralSecond_exact_cubic (a₀ a₁ a₂ a₃ : ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    let w : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3
    ddoCentralSecond h (fun k ↦ w (gridNode h k)) (exactCellAverage h w) j =
      2 * a₂ + 6 * a₃ * gridNode h j := by
  intro w
  rw [ddoCentralSecond_real_apply, exactCellAverage_cubic a₀ a₁ a₂ a₃ hh (j - 1),
    exactCellAverage_cubic a₀ a₁ a₂ a₃ hh j]
  dsimp [w]
  simp only [gridNode_apply]
  push_cast
  field_simp [hh]
  ring

/-- Third-order tensor `T_{abc} = ∂A_{ab} / ∂W_c` for `eulerScalingMatrix1D` (`section_hv.tex`
L119–120). -/
noncomputable def eulerScalingTensor1D (W : Fin 3 → ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ
  | 1, 0, 0 => W 1 / W 0 ^ 2
  | 1, 0, 1 => -1 / W 0
  | 2, 0, 0 => W 2 / W 0 ^ 2
  | 2, 0, 2 => -1 / W 0
  | _, _, _ => 0

theorem eulerScalingTensor1D_def (W : Fin 3 → ℝ) (a b c : Fin 3) :
    eulerScalingTensor1D W a b c =
      match a, b, c with
      | 1, 0, 0 => W 1 / W 0 ^ 2
      | 1, 0, 1 => -1 / W 0
      | 2, 0, 0 => W 2 / W 0 ^ 2
      | 2, 0, 2 => -1 / W 0
      | _, _, _ => 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

private lemma hasDerivAt_neg_div_coord {W : Fin 3 → ℝ} (hρ : W 0 ≠ 0) (k c : Fin 3) :
    HasDerivAt
      (fun t : ℝ ↦
        -((W + t • (Pi.single c (1 : ℝ) : Fin 3 → ℝ)) k /
          (W + t • (Pi.single c (1 : ℝ) : Fin 3 → ℝ)) 0))
      (-(((Pi.single c (1 : ℝ) : Fin 3 → ℝ) k * W 0 -
        W k * (Pi.single c (1 : ℝ) : Fin 3 → ℝ) 0) / W 0 ^ 2)) 0 := by
  let e : Fin 3 → ℝ := Pi.single c (1 : ℝ)
  have hk : HasDerivAt (fun t : ℝ ↦ (W + t • e) k) (e k) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (e k)).const_add (W k))
  have h0 : HasDerivAt (fun t : ℝ ↦ (W + t • e) 0) (e 0) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (e 0)).const_add (W 0))
  have h0ne : (W + (0 : ℝ) • e) 0 ≠ 0 := by simpa using hρ
  have hd := (hk.div h0 h0ne).neg
  simp only [zero_smul, add_zero] at hd
  exact hd

/-- Exact partial derivatives `T_{abc} = ∂A_{ab}/∂W_c` of `eulerScalingMatrix1D` (`section_hv.tex`
L119–120): for every `W : Fin 3 → ℝ` with `W 0 ≠ 0` and every `a b c : Fin 3`,
`HasDerivAt (fun t ↦ eulerScalingMatrix1D (W + t • Pi.single c 1) a b)
  (eulerScalingTensor1D W a b c) 0`. -/
theorem hasDerivAt_eulerScalingMatrix1D {W : Fin 3 → ℝ} (hρ : W 0 ≠ 0) (a b c : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ eulerScalingMatrix1D (W + t • Pi.single c 1) a b)
      (eulerScalingTensor1D W a b c) 0 := by
  fin_cases a <;> fin_cases b
  · fin_cases c <;>
      simpa [eulerScalingMatrix1D, eulerScalingTensor1D] using hasDerivAt_const 0 (1 : ℝ)
  · fin_cases c <;>
      simpa [eulerScalingMatrix1D, eulerScalingTensor1D] using hasDerivAt_const 0 (0 : ℝ)
  · fin_cases c <;>
      simpa [eulerScalingMatrix1D, eulerScalingTensor1D] using hasDerivAt_const 0 (0 : ℝ)
  · have h := hasDerivAt_neg_div_coord hρ 1 c
    convert h using 1
    · ext t
      simp [eulerScalingMatrix1D, velocity1D]
    · fin_cases c <;> simp [eulerScalingTensor1D] <;> field_simp [hρ]
  · fin_cases c <;>
      simpa [eulerScalingMatrix1D, eulerScalingTensor1D] using hasDerivAt_const 0 (1 : ℝ)
  · fin_cases c <;>
      simpa [eulerScalingMatrix1D, eulerScalingTensor1D] using hasDerivAt_const 0 (0 : ℝ)
  · have h := hasDerivAt_neg_div_coord hρ 2 c
    convert h using 1
    · ext t
      simp [eulerScalingMatrix1D, totalEnergy1D]
    · fin_cases c <;> simp [eulerScalingTensor1D] <;> field_simp [hρ]
  · fin_cases c <;>
      simpa [eulerScalingMatrix1D, eulerScalingTensor1D] using hasDerivAt_const 0 (0 : ℝ)
  · fin_cases c <;>
      simpa [eulerScalingMatrix1D, eulerScalingTensor1D] using hasDerivAt_const 0 (1 : ℝ)

/-- Contraction `(T : u)_{ab} = ∑_c T_{abc} u_c` along the last index of a third-order tensor
(`section_hv.tex` L119–120). -/
def tensorVecContract1D {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (u : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦ ∑ c : Fin m, T a b c * u c

theorem tensorVecContract1D_def {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (u : Fin m → ℝ) :
    tensorVecContract1D T u = Matrix.of fun a b ↦ ∑ c : Fin m, T a b c * u c := by rfl

@[simp]
theorem tensorVecContract1D_apply {m : ℕ} (T : Fin m → Fin m → Fin m → ℝ) (u : Fin m → ℝ)
    (a b : Fin m) :
    tensorVecContract1D T u a b = ∑ c : Fin m, T a b c * u c := by rfl

/-- Regularized cell-average semi-discrete residual (`eq:hv_av_semi_cell`):
`h⁻¹ (F(W_{j+1}) - F(W_j)) - h⁻¹ (ν_{j+1} A_{j+1} [D_x^c W]_{j+1} - ν_j A_j [D_x^c W]_j)`. -/
noncomputable def hvViscousCellRhs1D {m : ℕ} (h : ℝ) (F : (Fin m → ℝ) → (Fin m → ℝ))
    (A : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (ν : ℤ → ℝ)
    (WNode WCell : ℤ → Fin m → ℝ) (j : ℤ) : Fin m → ℝ :=
  hvSemiCellRhs1D h F WNode j -
    h⁻¹ • (ν (j + 1) • (A (WNode (j + 1)) *ᵥ ddoCentralFirst h WCell (j + 1)) -
      ν j • (A (WNode j) *ᵥ ddoCentralFirst h WCell j))

theorem hvViscousCellRhs1D_def {m : ℕ} (h : ℝ) (F : (Fin m → ℝ) → (Fin m → ℝ))
    (A : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (ν : ℤ → ℝ)
    (WNode WCell : ℤ → Fin m → ℝ) (j : ℤ) :
    hvViscousCellRhs1D h F A ν WNode WCell j =
      hvSemiCellRhs1D h F WNode j -
        h⁻¹ • (ν (j + 1) • (A (WNode (j + 1)) *ᵥ ddoCentralFirst h WCell (j + 1)) -
          ν j • (A (WNode j) *ᵥ ddoCentralFirst h WCell j)) := by rfl

/-- Discrete conservation of cell averages (including total energy) for the regularized 1D HV
scheme on an `N`-cell periodic grid: `∑_{j=0}^{N-1} h R_cell^{visc},j = 0` (`eq:hv_av_semi_cell`,
`section_hv.tex` L101). -/
theorem sum_hvViscousCellRhs1D_periodic_eq_zero {m N : ℕ} {h : ℝ} (hh : h ≠ 0)
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (A : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    {ν : ℤ → ℝ} (hν : Function.Periodic ν (N : ℤ))
    {WNode WCell : ℤ → Fin m → ℝ}
    (hperNode : Function.Periodic WNode (N : ℤ))
    (hperCell : Function.Periodic WCell (N : ℤ)) :
    ∑ j ∈ Finset.range N, h • hvViscousCellRhs1D h F A ν WNode WCell (j : ℤ) = 0 := by
  let fluxDiff : ℤ → Fin m → ℝ :=
    fun j ↦ ν j • (A (WNode j) *ᵥ ddoCentralFirst h WCell j)
  have hterm : ∀ j : ℤ,
      h • hvViscousCellRhs1D h F A ν WNode WCell j =
        h • hvSemiCellRhs1D h F WNode j - (fluxDiff (j + 1) - fluxDiff j) := by
    intro j
    rw [hvViscousCellRhs1D_def, smul_sub, smul_smul, mul_inv_cancel₀ hh, one_smul]
  have hsum :
      ∑ j ∈ Finset.range N, h • hvViscousCellRhs1D h F A ν WNode WCell (j : ℤ) =
        (∑ j ∈ Finset.range N, h • hvSemiCellRhs1D h F WNode (j : ℤ)) -
          ∑ j ∈ Finset.range N, (fluxDiff ((j : ℤ) + 1) - fluxDiff (j : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ hterm (j : ℤ)
  have htel :
      ∑ j ∈ Finset.range N, (fluxDiff ((j : ℤ) + 1) - fluxDiff (j : ℤ)) =
        fluxDiff (N : ℤ) - fluxDiff 0 := by
    simpa using Finset.sum_range_sub (fun n : ℕ ↦ fluxDiff (n : ℤ)) N
  have hddo : ddoCentralFirst h WCell (N : ℤ) = ddoCentralFirst h WCell 0 := by
    rw [ddoCentralFirst_def, ddoCentralFirst_def]
    have h0 : WCell (N : ℤ) = WCell 0 := by simpa using hperCell 0
    have hm1 : WCell ((N : ℤ) - 1) = WCell (-1) := by
      have hp := hperCell (-1)
      simpa [sub_eq_add_neg, add_comm] using hp
    rw [h0, hm1, zero_sub]
  have hflux : fluxDiff (N : ℤ) = fluxDiff 0 := by
    dsimp [fluxDiff]
    have hν0 : ν (N : ℤ) = ν 0 := by simpa using hν 0
    have hnode0 : WNode (N : ℤ) = WNode 0 := by simpa using hperNode 0
    rw [hν0, hnode0, hddo]
  rw [hsum, sum_hvSemiCellRhs1D_periodic_eq_zero hh F hperNode, htel, hflux, sub_self, sub_zero]

/-- Regularized nodal semi-discrete residual (`eq:hv_av_semi_node`):
`R_j Λ_j [D_x (R_j⁻¹ W)]_j - ν_j (A_j [D_{xx}^c W]_j + ((∂A/∂W : [D_x^c W]_j) [D_x^c W]_j))`. -/
noncomputable def hvViscousNodeRhs1D {m : ℕ} (h : ℝ)
    (R Rinv : ℤ → Matrix (Fin m) (Fin m) ℝ) (lam : ℤ → Fin m → ℝ)
    (A : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (dA : (Fin m → ℝ) → Fin m → Fin m → Fin m → ℝ) (ν : ℤ → ℝ)
    (WNode WCell : ℤ → Fin m → ℝ) (j : ℤ) : Fin m → ℝ :=
  let dxc := ddoCentralFirst h WCell j
  let dxxc := ddoCentralSecond h WNode WCell j
  hvSemiNodeRhs1D h R Rinv lam WNode WCell j -
    ν j • (A (WNode j) *ᵥ dxxc + tensorVecContract1D (dA (WNode j)) dxc *ᵥ dxc)

theorem hvViscousNodeRhs1D_def {m : ℕ} (h : ℝ)
    (R Rinv : ℤ → Matrix (Fin m) (Fin m) ℝ) (lam : ℤ → Fin m → ℝ)
    (A : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (dA : (Fin m → ℝ) → Fin m → Fin m → Fin m → ℝ) (ν : ℤ → ℝ)
    (WNode WCell : ℤ → Fin m → ℝ) (j : ℤ) :
    hvViscousNodeRhs1D h R Rinv lam A dA ν WNode WCell j =
      hvSemiNodeRhs1D h R Rinv lam WNode WCell j -
        ν j • (A (WNode j) *ᵥ ddoCentralSecond h WNode WCell j +
          tensorVecContract1D (dA (WNode j)) (ddoCentralFirst h WCell j) *ᵥ
            ddoCentralFirst h WCell j) := by rfl

end ArtificialViscosity1D

/-! ### Explicit RK4 Time Marching, CFL Step Size, and Gauss–Legendre Initialization (§2.3) -/

section TimeMarching

/-- Explicit classical fourth-order Runge–Kutta step (`eq:hv_time_rk4`) for the autonomous
method-of-lines system `U' + R(U) = 0`. -/
noncomputable def hvRk4Step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E → E) (dt : ℝ) (U : E) : E :=
  let U1 := U - (1 / 2 : ℝ) • (dt • R U)
  let U2 := U - (1 / 2 : ℝ) • (dt • R U1)
  let U3 := U - dt • R U2
  U - (1 / 6 : ℝ) • (dt • R U) - (1 / 3 : ℝ) • (dt • R U1) -
    (1 / 3 : ℝ) • (dt • R U2) - (1 / 6 : ℝ) • (dt • R U3)

theorem hvRk4Step_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E → E) (dt : ℝ) (U : E) :
    hvRk4Step R dt U =
      let U1 := U - (1 / 2 : ℝ) • (dt • R U)
      let U2 := U - (1 / 2 : ℝ) • (dt • R U1)
      let U3 := U - dt • R U2
      U - (1 / 6 : ℝ) • (dt • R U) - (1 / 3 : ℝ) • (dt • R U1) -
        (1 / 3 : ℝ) • (dt • R U2) - (1 / 6 : ℝ) • (dt • R U3) := by rfl

/-- Equivalence between `hvRk4Step R dt U` (`eq:hv_time_rk4`) and the canonical
`PaperLib` `rk4Step (fun _ u ↦ -R u) dt t U`. -/
theorem hvRk4Step_eq_rk4Step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E → E) (dt t : ℝ) (U : E) :
    hvRk4Step R dt U = rk4Step (fun _ u ↦ -R u) dt t U := by
  rw [hvRk4Step_def, rk4Step_eq_add_div_six_smul, rk4Stage4_apply, rk4Stage3_apply,
    rk4Stage2_apply, rk4Stage1_apply]
  dsimp only
  have hstage1 : U + (dt / 2) • -R U = U - (1 / 2 : ℝ) • (dt • R U) := by module
  rw [hstage1]
  set U1 := U - (1 / 2 : ℝ) • (dt • R U)
  have hstage2 : U + (dt / 2) • -R U1 = U - (1 / 2 : ℝ) • (dt • R U1) := by module
  rw [hstage2]
  set U2 := U - (1 / 2 : ℝ) • (dt • R U1)
  have hstage3 : U + dt • -R U2 = U - dt • R U2 := by module
  rw [hstage3]
  module

/-- Courant–Friedrichs–Lewy (CFL) time-step size (`eq:hv_time_dt`) on a grid with `(N + 1)` nodes
and `N` cells:
`Δt_n = α_cfl h / max(max_{0 ≤ j ≤ N} v_max(W_j), max_{0 ≤ j < N} v_max(W̄_{j+1/2}))`. -/
noncomputable def cflTimeStep1D {N : ℕ} (hN : 0 < N) (γ αCfl h : ℝ)
    (WNode : Fin (N + 1) → Fin 3 → ℝ) (WCell : Fin N → Fin 3 → ℝ) : ℝ :=
  let maxNode := Finset.univ.sup' Finset.univ_nonempty fun j ↦ eulerMaxCharSpeed1D γ (WNode j)
  let maxCell := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
    fun j ↦ eulerMaxCharSpeed1D γ (WCell j)
  αCfl * h / max maxNode maxCell

theorem cflTimeStep1D_def {N : ℕ} (hN : 0 < N) (γ αCfl h : ℝ)
    (WNode : Fin (N + 1) → Fin 3 → ℝ) (WCell : Fin N → Fin 3 → ℝ) :
    cflTimeStep1D hN γ αCfl h WNode WCell =
      αCfl * h / max
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ eulerMaxCharSpeed1D γ (WNode j))
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
          fun j ↦ eulerMaxCharSpeed1D γ (WCell j)) := by rfl

/-- Under `cflTimeStep1D`, every nodal and cellular characteristic speed satisfies the Courant
bound `v_max * Δt ≤ α_cfl * h`. -/
theorem maxCharSpeed_mul_cflTimeStep1D_le {N : ℕ} (hN : 0 < N) {γ αCfl h : ℝ}
    (hα : 0 ≤ αCfl) (hh : 0 ≤ h)
    {WNode : Fin (N + 1) → Fin 3 → ℝ} {WCell : Fin N → Fin 3 → ℝ}
    (hvpos : 0 < eulerMaxCharSpeed1D γ (WNode 0)) :
    (∀ j : Fin (N + 1),
      eulerMaxCharSpeed1D γ (WNode j) * cflTimeStep1D hN γ αCfl h WNode WCell ≤ αCfl * h) ∧
    (∀ j : Fin N,
      eulerMaxCharSpeed1D γ (WCell j) * cflTimeStep1D hN γ αCfl h WNode WCell ≤ αCfl * h) := by
  set maxNode := Finset.univ.sup' Finset.univ_nonempty fun j ↦ eulerMaxCharSpeed1D γ (WNode j)
  set maxCell := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
    fun j ↦ eulerMaxCharSpeed1D γ (WCell j)
  set M := max maxNode maxCell
  have hM0 : eulerMaxCharSpeed1D γ (WNode 0) ≤ M :=
    (Finset.le_sup' (fun j ↦ eulerMaxCharSpeed1D γ (WNode j)) (Finset.mem_univ 0)).trans
      (le_max_left _ _)
  have hMpos : 0 < M := lt_of_lt_of_le hvpos hM0
  constructor
  · intro j
    have hj : eulerMaxCharSpeed1D γ (WNode j) ≤ M :=
      (Finset.le_sup' (fun k ↦ eulerMaxCharSpeed1D γ (WNode k)) (Finset.mem_univ j)).trans
        (le_max_left _ _)
    rw [cflTimeStep1D_def]
    calc eulerMaxCharSpeed1D γ (WNode j) * (αCfl * h / M)
        ≤ M * (αCfl * h / M) :=
          mul_le_mul_of_nonneg_right hj (div_nonneg (mul_nonneg hα hh) hMpos.le)
      _ = αCfl * h := mul_div_cancel₀ _ hMpos.ne'
  · intro j
    have hj : eulerMaxCharSpeed1D γ (WCell j) ≤ M :=
      (Finset.le_sup' (fun k ↦ eulerMaxCharSpeed1D γ (WCell k)) (Finset.mem_univ j)).trans
        (le_max_right _ _)
    rw [cflTimeStep1D_def]
    calc eulerMaxCharSpeed1D γ (WCell j) * (αCfl * h / M)
        ≤ M * (αCfl * h / M) :=
          mul_le_mul_of_nonneg_right hj (div_nonneg (mul_nonneg hα hh) hMpos.le)
      _ = αCfl * h := mul_div_cancel₀ _ hMpos.ne'

/-- Two-point fourth-order Gauss–Legendre cell-average initialization (`eq:hv_time_ic_cell`):
`W̄⁰_{j+1/2} = (1/2) W₀(x_{j+1/2} - h / (2 √3)) + (1/2) W₀(x_{j+1/2} + h / (2 √3))`. -/
noncomputable def gaussLegendreCellInit1D {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (W₀ : ℝ → E) (j : ℤ) : E :=
  (1 / 2 : ℝ) • W₀ (cellCenter h j - h / (2 * Real.sqrt 3)) +
    (1 / 2 : ℝ) • W₀ (cellCenter h j + h / (2 * Real.sqrt 3))

theorem gaussLegendreCellInit1D_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : ℝ) (W₀ : ℝ → E) (j : ℤ) :
    gaussLegendreCellInit1D h W₀ j =
      (1 / 2 : ℝ) • W₀ (cellCenter h j - h / (2 * Real.sqrt 3)) +
        (1 / 2 : ℝ) • W₀ (cellCenter h j + h / (2 * Real.sqrt 3)) := by rfl

@[simp]
theorem gaussLegendreCellInit1D_real_apply (h : ℝ) (W₀ : ℝ → ℝ) (j : ℤ) :
    gaussLegendreCellInit1D h W₀ j =
      (1 / 2 : ℝ) * W₀ (cellCenter h j - h / (2 * Real.sqrt 3)) +
        (1 / 2 : ℝ) * W₀ (cellCenter h j + h / (2 * Real.sqrt 3)) := by
  simp [gaussLegendreCellInit1D_def]

/-- Alignment of `gaussLegendreCellInit1D` with the canonical `PaperLib` 2-point
Gauss–Legendre unit rule `Quadrature.gaussLegendreUnitRule 1` affinely mapped onto
`[x_j, x_{j+1}]`. -/
theorem gaussLegendreCellInit1D_eq_gaussLegendreUnitRule (h : ℝ) (W₀ : ℝ → ℝ) (j : ℤ) :
    gaussLegendreCellInit1D h W₀ j =
      (gaussLegendreUnitRule 1).eval fun ξ ↦ W₀ (gridNode h j + ξ * h) := by
  rw [gaussLegendreCellInit1D_real_apply, UnitRule.eval_apply, Fin.sum_univ_two,
    gaussLegendreUnitRule_nodes, gaussLegendreUnitRule_one_weights_zero,
    gaussLegendreUnitRule_one_weights_one, gaussLegendreUnitNodes_one_zero,
    gaussLegendreUnitNodes_one_one, cellCenter_apply, gridNode_apply]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hnode0 : ((j : ℝ) + 1 / 2) * h - h / (2 * Real.sqrt 3) =
      (j : ℝ) * h + (Real.sqrt 3 - 1) / (2 * Real.sqrt 3) * h := by
    field_simp [hs3]; ring
  have hnode1 : ((j : ℝ) + 1 / 2) * h + h / (2 * Real.sqrt 3) =
      (j : ℝ) * h + (Real.sqrt 3 + 1) / (2 * Real.sqrt 3) * h := by
    field_simp [hs3]; ring
  rw [hnode0, hnode1, smul_eq_mul, smul_eq_mul]

/-- Fourth-order accuracy of `gaussLegendreCellInit1D`: the two-point Gauss–Legendre cell-average
formula integrates every cubic polynomial `w(x) = a₀ + a₁ x + a₂ x² + a₃ x³` on `[x_j, x_{j+1}]`
with zero error (`section_hv.tex` L145–156). -/
theorem gaussLegendreCellInit1D_exact_cubic (a₀ a₁ a₂ a₃ : ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    let w : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3
    gaussLegendreCellInit1D h w j = exactCellAverage h w j := by
  intro w
  rw [gaussLegendreCellInit1D_real_apply, exactCellAverage_cubic a₀ a₁ a₂ a₃ hh j,
    cellCenter_apply, gridNode_apply]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq]
  dsimp [w]
  field_simp [hh, hs3]
  ring_nf
  rw [hcube]
  ring

end TimeMarching

end Papers.arxiv_2308_10357
