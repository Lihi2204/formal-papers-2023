module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, David Lee, Kenneth Duru,
   "Entropy and energy conservation for thermal atmospheric dynamics using mixed compatible
   finite elements", arXiv:2305.12343, https://arxiv.org/abs/2305.12343v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous 3D Compressible Euler Equations and Thermogeostrophic Balance

This module formalizes the continuous Hamiltonian formulations of the 3D compressible Euler
equations in flux and coupled forms together with the spherical thermogeostrophic balance
steady-state profile, verified under standard Lean axioms.

## Main declarations

- `cross3D`, `inner_cross3D_self`, `inner_cross3D_skew`: 3D vector cross product on
  `EuclideanSpace ℝ (Fin 3)` and its orthogonality and skew-symmetry properties.
- `IdealGasConstants`, `exnerPressure`, `internalEnergyDensity`, `hasDerivAt_internalEnergyDensity`:
  ideal gas equation of state and the variational derivative identity
  `\partial_{\Theta}((c_v / c_p) \Theta \Pi) = \Pi`.
- `eulerFluxEnergy`, `eulerEnergyVarDeriv`, `eulerEntropy`, `eulerEntropyVarDeriv`: global energy
  and mathematical entropy functionals together with their variational derivatives.
- `eulerFluxSkewRHS`, `eulerCoupledSkewRHS`, `eulerFluxSkew_skew`, `eulerCoupledSkew_skew`,
  `eulerFlux_energy_rate_zero`, `eulerCoupled_energy_rate_zero`,
  `eulerCoupled_entropy_rate_zero`: skew-symmetric flux and coupled operators, energy conservation,
  and chain-rule-free mathematical entropy conservation.
- `ThermogeostrophicConstants`, `thermogeostrophicU`, `thermogeostrophicV`,
  `thermogeostrophicH`, `thermogeostrophicB`, `thermogeostrophicH_pos`,
  `thermogeostrophic_balance`: analytical spherical thermogeostrophic steady-state profile,
  positivity of layer depth, and exact meridional thermogeostrophic balance.
- `shearFlowBuoyancy`, `shearFlowBuoyancy_bounds`, `shearFlowBuoyancy_le_gravity`: perturbed
  shear-flow buoyancy field of Section 3.2 and its strict positivity and range bounds.

## Source correspondence

- `ThermalAtmos.tex`, Section 1.2 (lines 416–483), Eqs. (16)–(20), `\label{eq::ce_coupled}`
  (`arXiv:2305.12343`).
- `ThermalAtmos.tex`, Section 3.1 (lines 944–956), Eqs. (44a)–(44d)
  and Section 3.2 (lines 1005–1008), Eq. (45) (`arXiv:2305.12343`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_12343

open MeasureTheory
open scoped InnerProductSpace

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ### 3D Cross Product -/

/-- The 3D vector cross product `q × U` on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3D (q U : Vec3) : Vec3 :=
  WithLp.toLp 2 ![q 1 * U 2 - q 2 * U 1, q 2 * U 0 - q 0 * U 2, q 0 * U 1 - q 1 * U 0]

theorem cross3D_def (q U : Vec3) :
    cross3D q U =
      WithLp.toLp 2 ![q 1 * U 2 - q 2 * U 1, q 2 * U 0 - q 0 * U 2, q 0 * U 1 - q 1 * U 0] := by
  unfold cross3D
  rfl

@[simp]
theorem cross3D_apply_zero (q U : Vec3) :
    cross3D q U 0 = q 1 * U 2 - q 2 * U 1 := by
  unfold cross3D
  rfl

@[simp]
theorem cross3D_apply_one (q U : Vec3) :
    cross3D q U 1 = q 2 * U 0 - q 0 * U 2 := by
  unfold cross3D
  rfl

@[simp]
theorem cross3D_apply_two (q U : Vec3) :
    cross3D q U 2 = q 0 * U 1 - q 1 * U 0 := by
  unfold cross3D
  rfl

/-- Orthogonality of `q × U` to `U`: `⟪U, q × U⟫_ℝ = 0`. -/
theorem inner_cross3D_self (q U : Vec3) : ⟪U, cross3D q U⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two]
  ring

/-- Skew-symmetry of the cross product operator `U ↦ q × U`: `⟪V, q × U⟫_ℝ = -⟪U, q × V⟫_ℝ`. -/
theorem inner_cross3D_skew (q U V : Vec3) : ⟪V, cross3D q U⟫_ℝ = -⟪U, cross3D q V⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two]
  ring

/-! ### Ideal Gas Thermodynamics and Variational Derivative of Internal Energy -/

/-- Thermodynamic constants of an ideal gas: specific heats at constant volume `c_v` and
constant pressure `c_p` with `0 < c_v < c_p`, and surface reference pressure `p_0 > 0`. -/
structure IdealGasConstants where
  /-- Specific heat at constant volume `c_v`. -/
  c_v : ℝ
  /-- Specific heat at constant pressure `c_p`. -/
  c_p : ℝ
  /-- Surface reference pressure `p_0`. -/
  p_0 : ℝ
  /-- Positivity of `c_v`. -/
  hc_v : 0 < c_v
  /-- Positivity of `c_p`. -/
  hc_p : 0 < c_p
  /-- Positivity of `p_0`. -/
  hp_0 : 0 < p_0
  /-- Physical ordering `c_v < c_p` ensuring positive gas constant `R = c_p - c_v`. -/
  hR : c_v < c_p

/-- The ideal gas constant `R = c_p - c_v`. -/
def IdealGasConstants.gasConst (gas : IdealGasConstants) : ℝ :=
  gas.c_p - gas.c_v

theorem IdealGasConstants.gasConst_def (gas : IdealGasConstants) :
    gas.gasConst = gas.c_p - gas.c_v := by
  unfold IdealGasConstants.gasConst
  rfl

theorem IdealGasConstants.gasConst_pos (gas : IdealGasConstants) :
    0 < gas.gasConst :=
  sub_pos.mpr gas.hR

/-- Exner pressure `\Pi(\Theta) = c_p (R \Theta / p_0)^{R / c_v}` from the ideal gas law
(Eq. 17). -/
def exnerPressure (gas : IdealGasConstants) (Θ : ℝ) : ℝ :=
  gas.c_p * (gas.gasConst * Θ / gas.p_0) ^ (gas.gasConst / gas.c_v)

theorem exnerPressure_def (gas : IdealGasConstants) :
    exnerPressure gas =
      fun Θ ↦ gas.c_p * (gas.gasConst * Θ / gas.p_0) ^ (gas.gasConst / gas.c_v) := by
  unfold exnerPressure
  rfl

@[simp]
theorem exnerPressure_apply (gas : IdealGasConstants) (Θ : ℝ) :
    exnerPressure gas Θ = gas.c_p * (gas.gasConst * Θ / gas.p_0) ^ (gas.gasConst / gas.c_v) := by
  unfold exnerPressure
  rfl

/-- Positivity of the Exner pressure for positive density-weighted potential temperature. -/
theorem exnerPressure_pos (gas : IdealGasConstants) {Θ : ℝ} (hΘ : 0 < Θ) :
    0 < exnerPressure gas Θ := by
  rw [exnerPressure_apply]
  have hbase : 0 < gas.gasConst * Θ / gas.p_0 :=
    div_pos (mul_pos gas.gasConst_pos hΘ) gas.hp_0
  exact mul_pos gas.hc_p (Real.rpow_pos_of_pos hbase _)

/-- Internal energy density `(c_v / c_p) \Theta \Pi(\Theta)` appearing in Eq. (16). -/
def internalEnergyDensity (gas : IdealGasConstants) (Θ : ℝ) : ℝ :=
  (gas.c_v / gas.c_p) * Θ * exnerPressure gas Θ

theorem internalEnergyDensity_def (gas : IdealGasConstants) :
    internalEnergyDensity gas = fun Θ ↦ (gas.c_v / gas.c_p) * Θ * exnerPressure gas Θ := by
  unfold internalEnergyDensity
  rfl

@[simp]
theorem internalEnergyDensity_apply (gas : IdealGasConstants) (Θ : ℝ) :
    internalEnergyDensity gas Θ = (gas.c_v / gas.c_p) * Θ * exnerPressure gas Θ := by
  unfold internalEnergyDensity
  rfl

/-- Variational derivative identity for internal energy density (Eq. 18):
for `\Theta > 0`, `\frac{d}{d\Theta}\left(\frac{c_v}{c_p}\Theta\Pi(\Theta)\right) = \Pi(\Theta)`. -/
theorem hasDerivAt_internalEnergyDensity (gas : IdealGasConstants) {Θ : ℝ} (hΘ : 0 < Θ) :
    HasDerivAt (internalEnergyDensity gas) (exnerPressure gas Θ) Θ := by
  set R := gas.gasConst
  set α := R / gas.c_v
  have hR_pos : 0 < R := gas.gasConst_pos
  have hcv_ne : gas.c_v ≠ 0 := ne_of_gt gas.hc_v
  have hcp_ne : gas.c_p ≠ 0 := ne_of_gt gas.hc_p
  have hp0_ne : gas.p_0 ≠ 0 := ne_of_gt gas.hp_0
  have hbase_pos : 0 < R * Θ / gas.p_0 := div_pos (mul_pos hR_pos hΘ) gas.hp_0
  have hbase_ne : R * Θ / gas.p_0 ≠ 0 := ne_of_gt hbase_pos
  have h_lin : HasDerivAt (fun x ↦ R * x / gas.p_0) (R / gas.p_0) Θ := by
    simpa [mul_div_assoc] using ((hasDerivAt_id Θ).const_mul R).div_const gas.p_0
  have h_pow : HasDerivAt (fun x ↦ (R * x / gas.p_0) ^ α)
      (α * (R * Θ / gas.p_0) ^ (α - 1) * (R / gas.p_0)) Θ :=
    HasDerivAt.comp Θ (Real.hasDerivAt_rpow_const (Or.inl hbase_ne)) h_lin
  have h_pre : HasDerivAt (fun x ↦ gas.c_v * x) gas.c_v Θ := by
    simpa using (hasDerivAt_id Θ).const_mul gas.c_v
  have h_prod := h_pre.mul h_pow
  have h_eq : ((fun x ↦ gas.c_v * x) * fun x ↦ (R * x / gas.p_0) ^ α) =
      internalEnergyDensity gas := by
    ext x
    simp only [Pi.mul_apply, internalEnergyDensity_apply, exnerPressure_apply, R, α]
    field_simp
  rw [h_eq] at h_prod
  convert h_prod using 1
  have h_rpow : (R * Θ / gas.p_0) ^ (α - 1) * (R * Θ / gas.p_0) = (R * Θ / gas.p_0) ^ α := by
    rw [← Real.rpow_add_one hbase_ne, sub_add_cancel]
  have h_alg :
      gas.c_v * (R * Θ / gas.p_0) ^ α +
        gas.c_v * Θ * (α * (R * Θ / gas.p_0) ^ (α - 1) * (R / gas.p_0)) =
      (gas.c_v + R) * (R * Θ / gas.p_0) ^ α := by
    have hcvα : gas.c_v * α = R := by
      simp only [α]
      field_simp
    have h_step :
        gas.c_v * Θ * (α * (R * Θ / gas.p_0) ^ (α - 1) * (R / gas.p_0)) =
          (gas.c_v * α) * ((R * Θ / gas.p_0) ^ (α - 1) * (R * Θ / gas.p_0)) := by
      ring
    rw [h_step, hcvα, h_rpow]
    ring
  rw [h_alg, exnerPressure_apply]
  have hcvR : gas.c_v + R = gas.c_p := by
    simp only [R, IdealGasConstants.gasConst_def]
    ring
  rw [hcvR]

/-- Derivative form of the variational derivative identity for internal energy density. -/
theorem deriv_internalEnergyDensity (gas : IdealGasConstants) {Θ : ℝ} (hΘ : 0 < Θ) :
    deriv (internalEnergyDensity gas) Θ = exnerPressure gas Θ :=
  (hasDerivAt_internalEnergyDensity gas hΘ).deriv

/-! ### Global Energy, Mathematical Entropy, and Variational Derivatives -/

/-- A triple of 3D compressible Euler fields `(vel, dens, temp)` on a spatial domain `Ω`,
representing either prognostic variables `(u, ρ, Θ)` or variational derivatives `(U, Φ, Π)`. -/
structure EulerFields (Ω : Type*) where
  /-- Velocity or mass-flux vector field. -/
  vel : Ω → Vec3
  /-- Density or Bernoulli-head scalar field. -/
  dens : Ω → ℝ
  /-- Density-weighted potential temperature or Exner-pressure scalar field. -/
  temp : Ω → ℝ

/-- Global energy functional `\mathcal{H}_f^{ce}(u, \rho, \Theta)` for the 3D compressible
Euler equations in flux form (Eq. 16). -/
def eulerFluxEnergy {Ω : Type*} [MeasurableSpace Ω] (gas : IdealGasConstants)
    (g : ℝ) (z : Ω → ℝ) (μ : Measure Ω)
    (u : Ω → Vec3) (ρ Θ : Ω → ℝ) : ℝ :=
  ∫ x, ((1 / 2) * ρ x * ⟪u x, u x⟫_ℝ + ρ x * g * z x +
    internalEnergyDensity gas (Θ x)) ∂μ

theorem eulerFluxEnergy_def {Ω : Type*} [MeasurableSpace Ω] (gas : IdealGasConstants)
    (g : ℝ) (z : Ω → ℝ) (μ : Measure Ω)
    (u : Ω → Vec3) (ρ Θ : Ω → ℝ) :
    eulerFluxEnergy gas g z μ u ρ Θ =
      ∫ x, ((1 / 2) * ρ x * ⟪u x, u x⟫_ℝ + ρ x * g * z x +
        internalEnergyDensity gas (Θ x)) ∂μ := by
  unfold eulerFluxEnergy
  rfl

/-- Vector of variational derivatives `\nabla \mathcal{H}_f^{ce} = [U, \Phi, \Pi]^\top`
with `U = \rho u`, `\Phi = \frac{1}{2} u \cdot u + g z`, and `\Pi = \Pi(\Theta)`
(Eq. 18). -/
def eulerEnergyVarDeriv {Ω : Type*} (gas : IdealGasConstants)
    (g : ℝ) (z : Ω → ℝ) (u : Ω → Vec3) (ρ Θ : Ω → ℝ) : EulerFields Ω where
  vel := fun x ↦ ρ x • u x
  dens := fun x ↦ (1 / 2) * ⟪u x, u x⟫_ℝ + g * z x
  temp := fun x ↦ exnerPressure gas (Θ x)

@[simp]
theorem eulerEnergyVarDeriv_vel {Ω : Type*} (gas : IdealGasConstants)
    (g : ℝ) (z : Ω → ℝ) (u : Ω → Vec3) (ρ Θ : Ω → ℝ) (x : Ω) :
    (eulerEnergyVarDeriv gas g z u ρ Θ).vel x = ρ x • u x := by
  unfold eulerEnergyVarDeriv
  rfl

@[simp]
theorem eulerEnergyVarDeriv_dens {Ω : Type*} (gas : IdealGasConstants)
    (g : ℝ) (z : Ω → ℝ) (u : Ω → Vec3) (ρ Θ : Ω → ℝ) (x : Ω) :
    (eulerEnergyVarDeriv gas g z u ρ Θ).dens x = (1 / 2) * ⟪u x, u x⟫_ℝ + g * z x := by
  unfold eulerEnergyVarDeriv
  rfl

@[simp]
theorem eulerEnergyVarDeriv_temp {Ω : Type*} (gas : IdealGasConstants)
    (g : ℝ) (z : Ω → ℝ) (u : Ω → Vec3) (ρ Θ : Ω → ℝ) (x : Ω) :
    (eulerEnergyVarDeriv gas g z u ρ Θ).temp x = exnerPressure gas (Θ x) := by
  unfold eulerEnergyVarDeriv
  rfl

/-- Pointwise first variation of the energy density integrand along `(du, dρ, dΘ)` at `Θ > 0`. -/
theorem hasDerivAt_eulerEnergyDensity {Ω : Type*} (gas : IdealGasConstants)
    (g : ℝ) (z : Ω → ℝ) (u du : Ω → Vec3) (ρ dρ Θ dΘ : Ω → ℝ) (x : Ω) (hΘ : 0 < Θ x) :
    HasDerivAt
      (fun ε : ℝ ↦
        (1 / 2) * (ρ x + ε * dρ x) * ⟪u x + ε • du x, u x + ε • du x⟫_ℝ +
          (ρ x + ε * dρ x) * g * z x +
          internalEnergyDensity gas (Θ x + ε * dΘ x))
      (⟪(eulerEnergyVarDeriv gas g z u ρ Θ).vel x, du x⟫_ℝ +
        (eulerEnergyVarDeriv gas g z u ρ Θ).dens x * dρ x +
        (eulerEnergyVarDeriv gas g z u ρ Θ).temp x * dΘ x)
      0 := by
  have hρ : HasDerivAt (fun ε : ℝ ↦ ρ x + ε * dρ x) (dρ x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dρ x)).const_add (ρ x)
  have hu : HasDerivAt (fun ε : ℝ ↦ u x + ε • du x) (du x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (du x)).const_add (u x)
  have h_norm : HasDerivAt (fun ε : ℝ ↦ ⟪u x + ε • du x, u x + ε • du x⟫_ℝ)
      (⟪u x, du x⟫_ℝ + ⟪du x, u x⟫_ℝ) 0 := by
    convert hu.inner ℝ hu using 1
    simp
  have h_kin : HasDerivAt
      (fun ε : ℝ ↦ (1 / 2) * (ρ x + ε * dρ x) * ⟪u x + ε • du x, u x + ε • du x⟫_ℝ)
      (((1 / 2) * dρ x) * ⟪u x, u x⟫_ℝ +
        ((1 / 2) * ρ x) * (⟪u x, du x⟫_ℝ + ⟪du x, u x⟫_ℝ)) 0 := by
    have hm := (hρ.const_mul (1 / 2)).mul h_norm
    convert hm using 1
    simp only [zero_smul, zero_mul, add_zero]
  have h_pot : HasDerivAt (fun ε : ℝ ↦ (ρ x + ε * dρ x) * g * z x) (dρ x * g * z x) 0 := by
    simpa using (hρ.mul_const g).mul_const (z x)
  have hΘ_lin : HasDerivAt (fun ε : ℝ ↦ Θ x + ε * dΘ x) (dΘ x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dΘ x)).const_add (Θ x)
  have h_int : HasDerivAt (fun ε : ℝ ↦ internalEnergyDensity gas (Θ x + ε * dΘ x))
      (exnerPressure gas (Θ x) * dΘ x) 0 := by
    have h0 : Θ x + 0 * dΘ x = Θ x := by ring
    have hd := hasDerivAt_internalEnergyDensity gas (h0 ▸ hΘ)
    have hc := HasDerivAt.comp (0 : ℝ) hd hΘ_lin
    convert hc using 1
    · rfl
    · rw [h0]
  convert (h_kin.add h_pot).add h_int using 1
  simp only [eulerEnergyVarDeriv_vel, eulerEnergyVarDeriv_dens, eulerEnergyVarDeriv_temp,
    inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm (du x) (u x)]
  ring

/-- Potential temperature `\theta = \Theta / \rho`. -/
def potentialTemp {Ω : Type*} (ρ Θ : Ω → ℝ) (x : Ω) : ℝ :=
  Θ x / ρ x

theorem potentialTemp_def {Ω : Type*} (ρ Θ : Ω → ℝ) :
    potentialTemp ρ Θ = fun x ↦ Θ x / ρ x := by
  unfold potentialTemp
  rfl

@[simp]
theorem potentialTemp_apply {Ω : Type*} (ρ Θ : Ω → ℝ) (x : Ω) :
    potentialTemp ρ Θ x = Θ x / ρ x := by
  unfold potentialTemp
  rfl

/-- Mathematical entropy functional `\mathcal{S}^{ce} = \frac{1}{2}\int \rho \theta^2 \, d\Omega`
with `\theta = \Theta / \rho` (Section 1.2, line 478). -/
def eulerEntropy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ρ Θ : Ω → ℝ) : ℝ :=
  (1 / 2) * ∫ x, ρ x * (potentialTemp ρ Θ x) ^ 2 ∂μ

theorem eulerEntropy_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ρ Θ : Ω → ℝ) :
    eulerEntropy μ ρ Θ = (1 / 2) * ∫ x, ρ x * (potentialTemp ρ Θ x) ^ 2 ∂μ := by
  unfold eulerEntropy
  rfl

/-- Variational derivatives `\nabla \mathcal{S}^{ce} = [0, -\frac{1}{2}\theta^2, \theta]^\top`
of the mathematical entropy (Section 1.2, line 480). -/
def eulerEntropyVarDeriv {Ω : Type*} (ρ Θ : Ω → ℝ) : EulerFields Ω where
  vel := fun _ ↦ 0
  dens := fun x ↦ -(1 / 2) * (potentialTemp ρ Θ x) ^ 2
  temp := fun x ↦ potentialTemp ρ Θ x

@[simp]
theorem eulerEntropyVarDeriv_vel {Ω : Type*} (ρ Θ : Ω → ℝ) (x : Ω) :
    (eulerEntropyVarDeriv ρ Θ).vel x = 0 := by
  unfold eulerEntropyVarDeriv
  rfl

@[simp]
theorem eulerEntropyVarDeriv_dens {Ω : Type*} (ρ Θ : Ω → ℝ) (x : Ω) :
    (eulerEntropyVarDeriv ρ Θ).dens x = -(1 / 2) * (potentialTemp ρ Θ x) ^ 2 := by
  unfold eulerEntropyVarDeriv
  rfl

@[simp]
theorem eulerEntropyVarDeriv_temp {Ω : Type*} (ρ Θ : Ω → ℝ) (x : Ω) :
    (eulerEntropyVarDeriv ρ Θ).temp x = potentialTemp ρ Θ x := by
  unfold eulerEntropyVarDeriv
  rfl

/-- Pointwise first variation of the mathematical entropy density `\frac{1}{2}\rho(\Theta/\rho)^2`
at `\rho(x) \neq 0`. -/
theorem hasDerivAt_eulerEntropyDensity {Ω : Type*}
    (du : Ω → Vec3) (ρ dρ Θ dΘ : Ω → ℝ) (x : Ω) (hρ : ρ x ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦
        (1 / 2) * (ρ x + ε * dρ x) * ((Θ x + ε * dΘ x) / (ρ x + ε * dρ x)) ^ 2)
      (⟪(eulerEntropyVarDeriv ρ Θ).vel x, du x⟫_ℝ +
        (eulerEntropyVarDeriv ρ Θ).dens x * dρ x +
        (eulerEntropyVarDeriv ρ Θ).temp x * dΘ x)
      0 := by
  have hρ_lin : HasDerivAt (fun ε : ℝ ↦ ρ x + ε * dρ x) (dρ x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dρ x)).const_add (ρ x)
  have hΘ_lin : HasDerivAt (fun ε : ℝ ↦ Θ x + ε * dΘ x) (dΘ x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dΘ x)).const_add (Θ x)
  have hρ0 : ρ x + 0 * dρ x ≠ 0 := by simpa using hρ
  have h_quot : HasDerivAt (fun ε : ℝ ↦ (Θ x + ε * dΘ x) / (ρ x + ε * dρ x))
      ((dΘ x * ρ x - Θ x * dρ x) / (ρ x) ^ 2) 0 := by
    have hd := hΘ_lin.div hρ_lin hρ0
    convert hd using 1
    simp only [zero_mul, add_zero]
  have h_sq : HasDerivAt (fun ε : ℝ ↦ ((Θ x + ε * dΘ x) / (ρ x + ε * dρ x)) ^ 2)
      (2 * (Θ x / ρ x) * ((dΘ x * ρ x - Θ x * dρ x) / (ρ x) ^ 2)) 0 := by
    have hm := h_quot.mul h_quot
    convert hm using 1
    · ext ε; simp only [Pi.mul_apply]; ring
    · ring
  have h_prod := (hρ_lin.const_mul (1 / 2)).mul h_sq
  convert h_prod using 1
  simp only [eulerEntropyVarDeriv_vel, eulerEntropyVarDeriv_dens, eulerEntropyVarDeriv_temp,
    potentialTemp_apply, inner_zero_left, zero_mul, add_zero]
  field_simp
  ring

/-! ### Skew-Symmetric Flux and Coupled Operators (Eqs. 19–20) -/

/-- Spatial gradient `\nabla f` on `Vec3 = EuclideanSpace ℝ (Fin 3)` via `fderiv`. -/
def grad3D (f : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ fderiv ℝ f x (EuclideanSpace.single i 1))

@[simp]
theorem grad3D_apply (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    grad3D f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  unfold grad3D
  rfl

/-- Spatial divergence `\nabla \cdot F` on `Vec3 = EuclideanSpace ℝ (Fin 3)` via `fderiv`. -/
def div3D (F : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)

theorem div3D_def (F : Vec3 → Vec3) (x : Vec3) :
    div3D F x = ∑ i : Fin 3, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by
  unfold div3D
  rfl

/-- Pointwise product rule `\nabla \cdot (f F) = \langle \nabla f, F \rangle + f (\nabla \cdot F)`
for differentiable scalar and vector fields on `ℝ³`. -/
theorem div3D_smul (f : Vec3 → ℝ) (F : Vec3 → Vec3) (x : Vec3)
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    div3D (fun y ↦ f y • F y) x = ⟪grad3D f x, F x⟫_ℝ + f x * div3D F x := by
  have h_comp : ∀ i : Fin 3, DifferentiableAt ℝ (⇑(EuclideanSpace.proj i) ∘ F) x := fun i ↦
    (EuclideanSpace.proj i).differentiableAt.comp x hF
  have h_term : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ (f y • F y) i) x (EuclideanSpace.single i 1) =
        F x i * grad3D f x i + f x * fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) := by
    intro i
    have hmul := fderiv_mul hf (h_comp i)
    have h_eq : (fun y ↦ (f y • F y) i) = f * (⇑(EuclideanSpace.proj i) ∘ F) := rfl
    have h_ev := congrFun (congrArg DFunLike.coe hmul) (EuclideanSpace.single i 1)
    rw [h_eq]
    simp only [add_apply, smul_apply, smul_eq_mul, grad3D_apply] at h_ev ⊢
    change (fderiv ℝ (f * (⇑(EuclideanSpace.proj i) ∘ F)) x) (EuclideanSpace.single i 1) = _
    rw [h_ev]
    change f x * (fderiv ℝ (fun y ↦ F y i) x) (EuclideanSpace.single i 1) +
        F x i * (fderiv ℝ f x) (EuclideanSpace.single i 1) = _
    ring
  simp only [div3D_def, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Fin.sum_univ_three, h_term]
  ring

private theorem div3D_add (F G : Vec3 → Vec3) (x : Vec3)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    div3D (fun y ↦ F y + G y) x = div3D F x + div3D G x := by
  simp only [div3D_def]
  have h_term : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ (F y + G y) i) x (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ G y i) x (EuclideanSpace.single i 1) := by
    intro i
    have dF : DifferentiableAt ℝ (⇑(EuclideanSpace.proj i) ∘ F) x :=
      (EuclideanSpace.proj i).differentiableAt.comp x hF
    have dG : DifferentiableAt ℝ (⇑(EuclideanSpace.proj i) ∘ G) x :=
      (EuclideanSpace.proj i).differentiableAt.comp x hG
    have h_eq : (fun y ↦ (F y + G y) i) =
        (⇑(EuclideanSpace.proj i) ∘ F) + (⇑(EuclideanSpace.proj i) ∘ G) := rfl
    rw [h_eq, fderiv_add dF dG]
    rfl
  simp only [Fin.sum_univ_three, h_term]
  ring

/-- Skew-symmetric operator `\mathcal{J}_{ss}(\theta)` acting on `[U, \Phi, \Pi]^\top` in the
flux-form 3D compressible Euler system (Eq. 19). -/
def eulerFluxSkewOp (q : Vec3 → Vec3) (θ : Vec3 → ℝ)
    (Y : EulerFields Vec3) : EulerFields Vec3 where
  vel := fun x ↦ cross3D (q x) (Y.vel x) + grad3D Y.dens x + θ x • grad3D Y.temp x
  dens := fun x ↦ div3D Y.vel x
  temp := fun x ↦ div3D (fun y ↦ θ y • Y.vel y) x

/-- Skew-symmetric operator `\mathcal{J}_{coupled}(\theta)` acting on `[U, \Phi, \Pi]^\top` in
the coupled 3D compressible Euler system (Eq. 20). -/
def eulerCoupledSkewOp (q : Vec3 → Vec3) (θ : Vec3 → ℝ)
    (Y : EulerFields Vec3) : EulerFields Vec3 where
  vel := fun x ↦
    cross3D (q x) (Y.vel x) + grad3D Y.dens x +
      (1 / 2 : ℝ) • (θ x • grad3D Y.temp x + grad3D (fun y ↦ θ y * Y.temp y) x -
        Y.temp x • grad3D θ x)
  dens := fun x ↦ div3D Y.vel x
  temp := fun x ↦
    (1 / 2 : ℝ) * (div3D (fun y ↦ θ y • Y.vel y) x + θ x * div3D Y.vel x +
      ⟪grad3D θ x, Y.vel x⟫_ℝ)

/-- Pointwise L² inner product pairing of two `EulerFields Vec3` triples. -/
def eulerFieldPairing (W Y : EulerFields Vec3) (x : Vec3) : ℝ :=
  ⟪W.vel x, Y.vel x⟫_ℝ + W.dens x * Y.dens x + W.temp x * Y.temp x

/-- Pointwise skew-symmetry identity for the flux-form operator (Eq. 19): the symmetric pairing
`\langle W, \mathcal{J}_{ss}(\theta) Y \rangle + \langle Y, \mathcal{J}_{ss}(\theta) W \rangle`
is an exact total divergence. -/
theorem eulerFluxSkewOp_pointwise_skew (q : Vec3 → Vec3) (θ : Vec3 → ℝ)
    (W Y : EulerFields Vec3) (x : Vec3)
    (hθ : DifferentiableAt ℝ θ x)
    (hW_vel : DifferentiableAt ℝ W.vel x) (hY_vel : DifferentiableAt ℝ Y.vel x)
    (hW_dens : DifferentiableAt ℝ W.dens x) (hY_dens : DifferentiableAt ℝ Y.dens x)
    (hW_temp : DifferentiableAt ℝ W.temp x) (hY_temp : DifferentiableAt ℝ Y.temp x) :
    eulerFieldPairing W (eulerFluxSkewOp q θ Y) x +
        eulerFieldPairing Y (eulerFluxSkewOp q θ W) x =
      div3D (fun y ↦ Y.dens y • W.vel y + W.dens y • Y.vel y +
        (Y.temp y * θ y) • W.vel y + (W.temp y * θ y) • Y.vel y) x := by
  have d1 : DifferentiableAt ℝ (fun y ↦ Y.dens y • W.vel y) x := hY_dens.smul hW_vel
  have d2 : DifferentiableAt ℝ (fun y ↦ W.dens y • Y.vel y) x := hW_dens.smul hY_vel
  have d3 : DifferentiableAt ℝ (fun y ↦ (Y.temp y * θ y) • W.vel y) x :=
    (hY_temp.mul hθ).smul hW_vel
  have d4 : DifferentiableAt ℝ (fun y ↦ (W.temp y * θ y) • Y.vel y) x :=
    (hW_temp.mul hθ).smul hY_vel
  rw [div3D_add (fun y ↦ Y.dens y • W.vel y + W.dens y • Y.vel y +
        (Y.temp y * θ y) • W.vel y) (fun y ↦ (W.temp y * θ y) • Y.vel y) x
        ((d1.add d2).add d3) d4,
    div3D_add (fun y ↦ Y.dens y • W.vel y + W.dens y • Y.vel y)
        (fun y ↦ (Y.temp y * θ y) • W.vel y) x (d1.add d2) d3,
    div3D_add (fun y ↦ Y.dens y • W.vel y) (fun y ↦ W.dens y • Y.vel y) x d1 d2]
  have h1 := div3D_smul Y.dens W.vel x hY_dens hW_vel
  have h2 := div3D_smul W.dens Y.vel x hW_dens hY_vel
  have h3 := div3D_smul Y.temp (fun y ↦ θ y • W.vel y) x hY_temp (hθ.smul hW_vel)
  have h4 := div3D_smul W.temp (fun y ↦ θ y • Y.vel y) x hW_temp (hθ.smul hY_vel)
  have heq3 : (fun y ↦ (Y.temp y * θ y) • W.vel y) = (fun y ↦ Y.temp y • (θ y • W.vel y)) :=
    funext fun y ↦ mul_smul (Y.temp y) (θ y) (W.vel y)
  have heq4 : (fun y ↦ (W.temp y * θ y) • Y.vel y) = (fun y ↦ W.temp y • (θ y • Y.vel y)) :=
    funext fun y ↦ mul_smul (W.temp y) (θ y) (Y.vel y)
  rw [heq3, heq4, h1, h2, h3, h4]
  simp only [eulerFieldPairing, eulerFluxSkewOp, inner_add_right, inner_smul_right,
    inner_cross3D_skew (q x) (Y.vel x) (W.vel x),
    real_inner_comm (grad3D Y.dens x) (W.vel x), real_inner_comm (grad3D W.dens x) (Y.vel x),
    real_inner_comm (grad3D Y.temp x) (W.vel x), real_inner_comm (grad3D W.temp x) (Y.vel x)]
  ring

/-- Local Borel measurable space instance on `Vec3`. -/
local instance instMeasurableSpaceVec3 : MeasurableSpace Vec3 := borel Vec3

/-- Global skew-symmetry of `\mathcal{J}_{ss}(\theta)` under periodic/zero-boundary conditions
(where total divergences integrate to zero). -/
theorem eulerFluxSkewOp_skew (μ : Measure Vec3)
    (q : Vec3 → Vec3) (θ : Vec3 → ℝ) (W Y : EulerFields Vec3)
    (hθ : Differentiable ℝ θ)
    (hW_vel : Differentiable ℝ W.vel) (hY_vel : Differentiable ℝ Y.vel)
    (hW_dens : Differentiable ℝ W.dens) (hY_dens : Differentiable ℝ Y.dens)
    (hW_temp : Differentiable ℝ W.temp) (hY_temp : Differentiable ℝ Y.temp)
    (h_int_WY : Integrable (eulerFieldPairing W (eulerFluxSkewOp q θ Y)) μ)
    (h_int_YW : Integrable (eulerFieldPairing Y (eulerFluxSkewOp q θ W)) μ)
    (h_bc : ∫ x, div3D (fun y ↦ Y.dens y • W.vel y + W.dens y • Y.vel y +
      (Y.temp y * θ y) • W.vel y + (W.temp y * θ y) • Y.vel y) x ∂μ = 0) :
    ∫ x, eulerFieldPairing W (eulerFluxSkewOp q θ Y) x ∂μ =
      -∫ x, eulerFieldPairing Y (eulerFluxSkewOp q θ W) x ∂μ := by
  have h_sum : ∫ x, (eulerFieldPairing W (eulerFluxSkewOp q θ Y) x +
      eulerFieldPairing Y (eulerFluxSkewOp q θ W) x) ∂μ = 0 := by
    have h_eq : (fun x ↦ eulerFieldPairing W (eulerFluxSkewOp q θ Y) x +
        eulerFieldPairing Y (eulerFluxSkewOp q θ W) x) =
      fun x ↦ div3D (fun y ↦ Y.dens y • W.vel y + W.dens y • Y.vel y +
        (Y.temp y * θ y) • W.vel y + (W.temp y * θ y) • Y.vel y) x :=
      funext fun x ↦ eulerFluxSkewOp_pointwise_skew q θ W Y x
        (hθ x) (hW_vel x) (hY_vel x) (hW_dens x) (hY_dens x) (hW_temp x) (hY_temp x)
    rw [h_eq, h_bc]
  rw [integral_add h_int_WY h_int_YW] at h_sum
  linarith

/-- Energy conservation `\frac{d\mathcal{H}_f^{ce}}{dt} = 0` for the flux-form 3D
compressible Euler equations (Eq. 19): pairing `\nabla\mathcal{H}_f^{ce}` with
`\mathcal{J}_{ss}(\theta)\nabla\mathcal{H}_f^{ce}` integrates to zero under periodic boundary
conditions. -/
theorem eulerFlux_energy_rate_zero (μ : Measure Vec3)
    (gas : IdealGasConstants) (g : ℝ) (z : Vec3 → ℝ) (q : Vec3 → Vec3)
    (u : Vec3 → Vec3) (ρ Θ : Vec3 → ℝ)
    (hθ : Differentiable ℝ (potentialTemp ρ Θ))
    (h_vel : Differentiable ℝ (eulerEnergyVarDeriv gas g z u ρ Θ).vel)
    (h_dens : Differentiable ℝ (eulerEnergyVarDeriv gas g z u ρ Θ).dens)
    (h_temp : Differentiable ℝ (eulerEnergyVarDeriv gas g z u ρ Θ).temp)
    (h_int : Integrable (eulerFieldPairing (eulerEnergyVarDeriv gas g z u ρ Θ)
      (eulerFluxSkewOp q (potentialTemp ρ Θ) (eulerEnergyVarDeriv gas g z u ρ Θ))) μ)
    (h_bc : let Y := eulerEnergyVarDeriv gas g z u ρ Θ
      let θ := potentialTemp ρ Θ
      ∫ x, div3D (fun y ↦ Y.dens y • Y.vel y + Y.dens y • Y.vel y +
        (Y.temp y * θ y) • Y.vel y + (Y.temp y * θ y) • Y.vel y) x ∂μ = 0) :
    -(∫ x, eulerFieldPairing (eulerEnergyVarDeriv gas g z u ρ Θ)
      (eulerFluxSkewOp q (potentialTemp ρ Θ) (eulerEnergyVarDeriv gas g z u ρ Θ)) x ∂μ) = 0 := by
  set Y := eulerEnergyVarDeriv gas g z u ρ Θ
  have h_skew := eulerFluxSkewOp_skew μ q (potentialTemp ρ Θ) Y Y hθ
    h_vel h_vel h_dens h_dens h_temp h_temp h_int h_int h_bc
  linarith

/-- Pointwise skew-symmetry identity for the coupled 3D compressible Euler operator
`\mathcal{J}_{coupled}(\theta)` (Eq. 20): the symmetric pairing
`\langle W, \mathcal{J}_{coupled}(\theta) Y \rangle` plus
`\langle Y, \mathcal{J}_{coupled}(\theta) W \rangle` is an exact total divergence. -/
theorem eulerCoupledSkewOp_pointwise_skew (q : Vec3 → Vec3) (θ : Vec3 → ℝ)
    (W Y : EulerFields Vec3) (x : Vec3)
    (hθ : DifferentiableAt ℝ θ x)
    (hW_vel : DifferentiableAt ℝ W.vel x) (hY_vel : DifferentiableAt ℝ Y.vel x)
    (hW_dens : DifferentiableAt ℝ W.dens x) (hY_dens : DifferentiableAt ℝ Y.dens x)
    (hW_temp : DifferentiableAt ℝ W.temp x) (hY_temp : DifferentiableAt ℝ Y.temp x) :
    eulerFieldPairing W (eulerCoupledSkewOp q θ Y) x +
        eulerFieldPairing Y (eulerCoupledSkewOp q θ W) x =
      div3D (fun y ↦ Y.dens y • W.vel y + W.dens y • Y.vel y +
        (Y.temp y * θ y) • W.vel y + (W.temp y * θ y) • Y.vel y) x := by
  have d1 : DifferentiableAt ℝ (fun y ↦ Y.dens y • W.vel y) x := hY_dens.smul hW_vel
  have d2 : DifferentiableAt ℝ (fun y ↦ W.dens y • Y.vel y) x := hW_dens.smul hY_vel
  have d3 : DifferentiableAt ℝ (fun y ↦ (Y.temp y * θ y) • W.vel y) x :=
    (hY_temp.mul hθ).smul hW_vel
  have d4 : DifferentiableAt ℝ (fun y ↦ (W.temp y * θ y) • Y.vel y) x :=
    (hW_temp.mul hθ).smul hY_vel
  rw [div3D_add (fun y ↦ Y.dens y • W.vel y + W.dens y • Y.vel y +
        (Y.temp y * θ y) • W.vel y) (fun y ↦ (W.temp y * θ y) • Y.vel y) x
        ((d1.add d2).add d3) d4,
    div3D_add (fun y ↦ Y.dens y • W.vel y + W.dens y • Y.vel y)
        (fun y ↦ (Y.temp y * θ y) • W.vel y) x (d1.add d2) d3,
    div3D_add (fun y ↦ Y.dens y • W.vel y) (fun y ↦ W.dens y • Y.vel y) x d1 d2]
  have h1 := div3D_smul Y.dens W.vel x hY_dens hW_vel
  have h2 := div3D_smul W.dens Y.vel x hW_dens hY_vel
  have h3a : div3D (fun y ↦ (Y.temp y * θ y) • W.vel y) x =
      ⟪grad3D Y.temp x, θ x • W.vel x⟫_ℝ + Y.temp x * div3D (fun y ↦ θ y • W.vel y) x := by
    have heq : (fun y ↦ (Y.temp y * θ y) • W.vel y) = (fun y ↦ Y.temp y • (θ y • W.vel y)) :=
      funext fun y ↦ mul_smul (Y.temp y) (θ y) (W.vel y)
    rw [heq]; exact div3D_smul Y.temp (fun y ↦ θ y • W.vel y) x hY_temp (hθ.smul hW_vel)
  have h3b : div3D (fun y ↦ (Y.temp y * θ y) • W.vel y) x =
      ⟪grad3D (fun y ↦ θ y * Y.temp y) x, W.vel x⟫_ℝ + (θ x * Y.temp x) * div3D W.vel x := by
    have heq : (fun y ↦ (Y.temp y * θ y) • W.vel y) = (fun y ↦ (θ y * Y.temp y) • W.vel y) := by
      ext y; rw [mul_comm]
    rw [heq]; exact div3D_smul (fun y ↦ θ y * Y.temp y) W.vel x (hθ.mul hY_temp) hW_vel
  have h4a : div3D (fun y ↦ (W.temp y * θ y) • Y.vel y) x =
      ⟪grad3D W.temp x, θ x • Y.vel x⟫_ℝ + W.temp x * div3D (fun y ↦ θ y • Y.vel y) x := by
    have heq : (fun y ↦ (W.temp y * θ y) • Y.vel y) = (fun y ↦ W.temp y • (θ y • Y.vel y)) :=
      funext fun y ↦ mul_smul (W.temp y) (θ y) (Y.vel y)
    rw [heq]; exact div3D_smul W.temp (fun y ↦ θ y • Y.vel y) x hW_temp (hθ.smul hY_vel)
  have h4b : div3D (fun y ↦ (W.temp y * θ y) • Y.vel y) x =
      ⟪grad3D (fun y ↦ θ y * W.temp y) x, Y.vel x⟫_ℝ + (θ x * W.temp x) * div3D Y.vel x := by
    have heq : (fun y ↦ (W.temp y * θ y) • Y.vel y) = (fun y ↦ (θ y * W.temp y) • Y.vel y) := by
      ext y; rw [mul_comm]
    rw [heq]; exact div3D_smul (fun y ↦ θ y * W.temp y) Y.vel x (hθ.mul hW_temp) hY_vel
  have h3 : div3D (fun y ↦ (Y.temp y * θ y) • W.vel y) x =
      (1 / 2) * (⟪grad3D Y.temp x, θ x • W.vel x⟫_ℝ + Y.temp x * div3D (fun y ↦ θ y • W.vel y) x +
        ⟪grad3D (fun y ↦ θ y * Y.temp y) x, W.vel x⟫_ℝ + (θ x * Y.temp x) * div3D W.vel x) := by
    linarith
  have h4 : div3D (fun y ↦ (W.temp y * θ y) • Y.vel y) x =
      (1 / 2) * (⟪grad3D W.temp x, θ x • Y.vel x⟫_ℝ + W.temp x * div3D (fun y ↦ θ y • Y.vel y) x +
        ⟪grad3D (fun y ↦ θ y * W.temp y) x, Y.vel x⟫_ℝ + (θ x * W.temp x) * div3D Y.vel x) := by
    linarith
  rw [h1, h2, h3, h4]
  simp only [eulerFieldPairing, eulerCoupledSkewOp, inner_add_right, inner_sub_right,
    inner_smul_right, inner_cross3D_skew (q x) (Y.vel x) (W.vel x),
    real_inner_comm (grad3D Y.dens x) (W.vel x), real_inner_comm (grad3D W.dens x) (Y.vel x),
    real_inner_comm (grad3D Y.temp x) (W.vel x), real_inner_comm (grad3D W.temp x) (Y.vel x),
    real_inner_comm (grad3D (fun y ↦ θ y * Y.temp y) x) (W.vel x),
    real_inner_comm (grad3D (fun y ↦ θ y * W.temp y) x) (Y.vel x),
    real_inner_comm (grad3D θ x) (W.vel x), real_inner_comm (grad3D θ x) (Y.vel x)]
  ring

/-- Global skew-symmetry of `\mathcal{J}_{coupled}(\theta)` under periodic/zero-boundary
conditions. -/
theorem eulerCoupledSkewOp_skew (μ : Measure Vec3)
    (q : Vec3 → Vec3) (θ : Vec3 → ℝ) (W Y : EulerFields Vec3)
    (hθ : Differentiable ℝ θ)
    (hW_vel : Differentiable ℝ W.vel) (hY_vel : Differentiable ℝ Y.vel)
    (hW_dens : Differentiable ℝ W.dens) (hY_dens : Differentiable ℝ Y.dens)
    (hW_temp : Differentiable ℝ W.temp) (hY_temp : Differentiable ℝ Y.temp)
    (h_int_WY : Integrable (eulerFieldPairing W (eulerCoupledSkewOp q θ Y)) μ)
    (h_int_YW : Integrable (eulerFieldPairing Y (eulerCoupledSkewOp q θ W)) μ)
    (h_bc : ∫ x, div3D (fun y ↦ Y.dens y • W.vel y + W.dens y • Y.vel y +
      (Y.temp y * θ y) • W.vel y + (W.temp y * θ y) • Y.vel y) x ∂μ = 0) :
    ∫ x, eulerFieldPairing W (eulerCoupledSkewOp q θ Y) x ∂μ =
      -∫ x, eulerFieldPairing Y (eulerCoupledSkewOp q θ W) x ∂μ := by
  have h_sum : ∫ x, (eulerFieldPairing W (eulerCoupledSkewOp q θ Y) x +
      eulerFieldPairing Y (eulerCoupledSkewOp q θ W) x) ∂μ = 0 := by
    have h_eq : (fun x ↦ eulerFieldPairing W (eulerCoupledSkewOp q θ Y) x +
        eulerFieldPairing Y (eulerCoupledSkewOp q θ W) x) =
      fun x ↦ div3D (fun y ↦ Y.dens y • W.vel y + W.dens y • Y.vel y +
        (Y.temp y * θ y) • W.vel y + (W.temp y * θ y) • Y.vel y) x :=
      funext fun x ↦ eulerCoupledSkewOp_pointwise_skew q θ W Y x
        (hθ x) (hW_vel x) (hY_vel x) (hW_dens x) (hY_dens x) (hW_temp x) (hY_temp x)
    rw [h_eq, h_bc]
  rw [integral_add h_int_WY h_int_YW] at h_sum
  linarith

/-- Energy conservation `\frac{d\mathcal{H}_f^{ce}}{dt} = 0` for the coupled 3D compressible
Euler system (Eq. 20) under periodic boundary conditions. -/
theorem eulerCoupled_energy_rate_zero (μ : Measure Vec3)
    (gas : IdealGasConstants) (g : ℝ) (z : Vec3 → ℝ) (q : Vec3 → Vec3)
    (u : Vec3 → Vec3) (ρ Θ : Vec3 → ℝ)
    (hθ : Differentiable ℝ (potentialTemp ρ Θ))
    (h_vel : Differentiable ℝ (eulerEnergyVarDeriv gas g z u ρ Θ).vel)
    (h_dens : Differentiable ℝ (eulerEnergyVarDeriv gas g z u ρ Θ).dens)
    (h_temp : Differentiable ℝ (eulerEnergyVarDeriv gas g z u ρ Θ).temp)
    (h_int : Integrable (eulerFieldPairing (eulerEnergyVarDeriv gas g z u ρ Θ)
      (eulerCoupledSkewOp q (potentialTemp ρ Θ) (eulerEnergyVarDeriv gas g z u ρ Θ))) μ)
    (h_bc : let Y := eulerEnergyVarDeriv gas g z u ρ Θ
      let θ := potentialTemp ρ Θ
      ∫ x, div3D (fun y ↦ Y.dens y • Y.vel y + Y.dens y • Y.vel y +
        (Y.temp y * θ y) • Y.vel y + (Y.temp y * θ y) • Y.vel y) x ∂μ = 0) :
    -(∫ x, eulerFieldPairing (eulerEnergyVarDeriv gas g z u ρ Θ)
      (eulerCoupledSkewOp q (potentialTemp ρ Θ) (eulerEnergyVarDeriv gas g z u ρ Θ)) x ∂μ) = 0 := by
  set Y := eulerEnergyVarDeriv gas g z u ρ Θ
  have h_skew := eulerCoupledSkewOp_skew μ q (potentialTemp ρ Θ) Y Y hθ
    h_vel h_vel h_dens h_dens h_temp h_temp h_int h_int h_bc
  linarith

/-- Pointwise chain-rule-free entropy conservation identity (Section 1.2, lines 481–482):
pairing `\nabla\mathcal{S}^{ce} = [0, -\frac{1}{2}\theta^2, \theta]^\top` with
`\mathcal{J}_{coupled}(\theta) Y` cancels `\pm \frac{1}{2}\theta^2 \nabla\cdot Y_{vel}`
algebraically and reduces the remaining terms to `\frac{1}{2}\nabla\cdot(\theta^2 Y_{vel})`
via a single product rule without differentiating `\theta^2`. -/
theorem eulerCoupled_entropy_pointwise_div (q : Vec3 → Vec3) (ρ Θ : Vec3 → ℝ)
    (Y : EulerFields Vec3) (x : Vec3)
    (hθ : DifferentiableAt ℝ (potentialTemp ρ Θ) x)
    (hY_vel : DifferentiableAt ℝ Y.vel x) :
    let θ := potentialTemp ρ Θ
    eulerFieldPairing (eulerEntropyVarDeriv ρ Θ) (eulerCoupledSkewOp q θ Y) x =
      (1 / 2) * div3D (fun y ↦ θ y • (θ y • Y.vel y)) x := by
  intro θ
  have h_div := div3D_smul θ (fun y ↦ θ y • Y.vel y) x hθ (hθ.smul hY_vel)
  rw [h_div]
  simp only [eulerFieldPairing, eulerEntropyVarDeriv_vel, eulerEntropyVarDeriv_dens,
    eulerEntropyVarDeriv_temp, eulerCoupledSkewOp, inner_zero_left, zero_add, inner_smul_right]
  dsimp only [θ]
  ring

/-- Global chain-rule-free mathematical entropy conservation `\frac{d\mathcal{S}^{ce}}{dt} = 0`
for the coupled 3D compressible Euler system (Eq. 20) under periodic boundary conditions. -/
theorem eulerCoupled_entropy_rate_zero (μ : Measure Vec3)
    (q : Vec3 → Vec3) (ρ Θ : Vec3 → ℝ) (Y : EulerFields Vec3)
    (hθ : Differentiable ℝ (potentialTemp ρ Θ))
    (hY_vel : Differentiable ℝ Y.vel)
    (h_bc : let θ := potentialTemp ρ Θ
      ∫ x, div3D (fun y ↦ θ y • (θ y • Y.vel y)) x ∂μ = 0) :
    -(∫ x, eulerFieldPairing (eulerEntropyVarDeriv ρ Θ)
      (eulerCoupledSkewOp q (potentialTemp ρ Θ) Y) x ∂μ) = 0 := by
  set θ := potentialTemp ρ Θ
  have h_eq : (fun x ↦ eulerFieldPairing (eulerEntropyVarDeriv ρ Θ)
      (eulerCoupledSkewOp q θ Y) x) =
      fun x ↦ (1 / 2) * div3D (fun y ↦ θ y • (θ y • Y.vel y)) x :=
    funext fun x ↦ eulerCoupled_entropy_pointwise_div q ρ Θ Y x (hθ x) (hY_vel x)
  rw [h_eq, integral_const_mul, h_bc]
  ring

/-! ### Analytical Thermogeostrophic Balance Steady State (Section 3.1, Eqs. 44a–44d) -/

/-- Physical constants defining the spherical thermogeostrophic steady state (Section 3.1):
gravity `g`, planetary radius `r_e`, planetary angular velocity `\omega_e`, reference zonal
velocity `u_0`, and reference fluid depth `h_0`. -/
structure ThermogeostrophicConstants where
  /-- Gravitational acceleration `g`. -/
  g : ℝ
  /-- Planetary radius `r_e`. -/
  r_e : ℝ
  /-- Planetary angular frequency `\omega_e`. -/
  ω_e : ℝ
  /-- Reference zonal velocity `u_0`. -/
  u_0 : ℝ
  /-- Reference fluid depth `h_0`. -/
  h_0 : ℝ
  /-- Positivity of gravity. -/
  hg : 0 < g
  /-- Positivity of planetary radius. -/
  hr_e : 0 < r_e
  /-- Positivity of reference depth. -/
  hh_0 : 0 < h_0

/-- Earth radius `r_e = 6371220.0` m in Section 3.1 (line 953). -/
def earthRadius : ℝ := 6371220

/-- Day period `T = 12` days in seconds (`12 * 86400` s) in Section 3.1 (line 953). -/
def earthDayPeriod : ℝ := 12 * 86400

/-- Earth angular frequency `\omega_e = 7.292 \times 10^{-5}\text{ s}^{-1}` in Section 3.1
(line 954). -/
def earthAngularVelocity : ℝ := 7.292e-5

/-- Standard gravitational acceleration `g = 9.80616\text{ m s}^{-2}`. -/
def earthGravity : ℝ := 9.80616

/-- Reference depth `h_0 = 2.94 \times 10^4 / g` in Section 3.1 (line 954). -/
def earthMeanDepth : ℝ := 2.94e4 / earthGravity

/-- Reference zonal speed `u_0 = 2\pi r_e / T` in Section 3.1 (line 953). -/
def earthZonalSpeed : ℝ := 2 * Real.pi * earthRadius / earthDayPeriod

/-- Earth benchmark instance of `ThermogeostrophicConstants`. -/
def earthThermogeostrophicConstants : ThermogeostrophicConstants where
  g := earthGravity
  r_e := earthRadius
  ω_e := earthAngularVelocity
  u_0 := earthZonalSpeed
  h_0 := earthMeanDepth
  hg := by unfold earthGravity; norm_num
  hr_e := by unfold earthRadius; norm_num
  hh_0 := by unfold earthMeanDepth earthGravity; norm_num

/-- Zonal velocity `u(\lambda, \chi) = u_0 \cos(\chi)` of the thermogeostrophic steady state
(Eq. 44a). -/
def thermogeostrophicU (u_0 χ : ℝ) : ℝ :=
  u_0 * Real.cos χ

theorem thermogeostrophicU_def (u_0 : ℝ) :
    thermogeostrophicU u_0 = fun χ ↦ u_0 * Real.cos χ := by
  unfold thermogeostrophicU
  rfl

@[simp]
theorem thermogeostrophicU_apply (u_0 χ : ℝ) :
    thermogeostrophicU u_0 χ = u_0 * Real.cos χ := by
  unfold thermogeostrophicU
  rfl

/-- Meridional velocity `v(\lambda, \chi) = 0` of the thermogeostrophic steady state (Eq. 44b). -/
def thermogeostrophicV (_χ : ℝ) : ℝ :=
  0

theorem thermogeostrophicV_def :
    thermogeostrophicV = fun _ ↦ 0 := by
  unfold thermogeostrophicV
  rfl

@[simp]
theorem thermogeostrophicV_apply (χ : ℝ) :
    thermogeostrophicV χ = 0 := by
  unfold thermogeostrophicV
  rfl

/-- Fluid depth `h(\lambda, \chi) = h_0 - \frac{u_0}{g}(r_e \omega_e + \frac{1}{2}u_0)\sin^2(\chi)`
of the thermogeostrophic steady state (Eq. 44c). -/
def thermogeostrophicH (g r_e ω_e u_0 h_0 χ : ℝ) : ℝ :=
  h_0 - (u_0 / g) * (r_e * ω_e + (1 / 2) * u_0) * (Real.sin χ) ^ 2

theorem thermogeostrophicH_def (g r_e ω_e u_0 h_0 : ℝ) :
    thermogeostrophicH g r_e ω_e u_0 h_0 =
      fun χ ↦ h_0 - (u_0 / g) * (r_e * ω_e + (1 / 2) * u_0) * (Real.sin χ) ^ 2 := by
  unfold thermogeostrophicH
  rfl

@[simp]
theorem thermogeostrophicH_apply (g r_e ω_e u_0 h_0 χ : ℝ) :
    thermogeostrophicH g r_e ω_e u_0 h_0 χ =
      h_0 - (u_0 / g) * (r_e * ω_e + (1 / 2) * u_0) * (Real.sin χ) ^ 2 := by
  unfold thermogeostrophicH
  rfl

/-- Buoyancy `b(\lambda, \chi) = g(1 + 0.05 (h_0 / h(\chi))^2)` of the thermogeostrophic steady
state (Eq. 44d). -/
def thermogeostrophicB (g r_e ω_e u_0 h_0 χ : ℝ) : ℝ :=
  g * (1 + 0.05 * (h_0 / thermogeostrophicH g r_e ω_e u_0 h_0 χ) ^ 2)

theorem thermogeostrophicB_def (g r_e ω_e u_0 h_0 : ℝ) :
    thermogeostrophicB g r_e ω_e u_0 h_0 =
      fun χ ↦ g * (1 + 0.05 * (h_0 / thermogeostrophicH g r_e ω_e u_0 h_0 χ) ^ 2) := by
  unfold thermogeostrophicB
  rfl

@[simp]
theorem thermogeostrophicB_apply (g r_e ω_e u_0 h_0 χ : ℝ) :
    thermogeostrophicB g r_e ω_e u_0 h_0 χ =
      g * (1 + 0.05 * (h_0 / thermogeostrophicH g r_e ω_e u_0 h_0 χ) ^ 2) := by
  unfold thermogeostrophicB
  rfl

/-- Strict positivity of the fluid depth `h(\chi) > 0` across all latitudes `\chi` whenever
`|u_0| (r_e |\omega_e| + \frac{1}{2}|u_0|) < g h_0`. -/
theorem thermogeostrophicH_pos {g r_e ω_e u_0 h_0 : ℝ}
    (hg : 0 < g) (hr_e : 0 < r_e)
    (h_bound : |u_0| * (r_e * |ω_e| + (1 / 2) * |u_0|) < g * h_0) (χ : ℝ) :
    0 < thermogeostrophicH g r_e ω_e u_0 h_0 χ := by
  rw [thermogeostrophicH_apply]
  have hsin_le : (Real.sin χ) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq χ, sq_nonneg (Real.cos χ)]
  have hsin_nonneg : 0 ≤ (Real.sin χ) ^ 2 := sq_nonneg _
  have habs_mid : |r_e * ω_e + (1 / 2) * u_0| ≤ r_e * |ω_e| + (1 / 2) * |u_0| := by
    calc
      |r_e * ω_e + (1 / 2) * u_0| ≤ |r_e * ω_e| + |(1 / 2) * u_0| := abs_add_le _ _
      _ = r_e * |ω_e| + (1 / 2) * |u_0| := by
        rw [abs_mul, abs_of_pos hr_e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : 0 ≤ |u_0| / g := div_nonneg (abs_nonneg _) (le_of_lt hg)
  have h2 : 0 ≤ r_e * |ω_e| + (1 / 2) * |u_0| := by positivity
  have h_step1 :
      (|u_0| / g) * |r_e * ω_e + (1 / 2) * u_0| ≤
        (|u_0| / g) * (r_e * |ω_e| + (1 / 2) * |u_0|) :=
    mul_le_mul_of_nonneg_left habs_mid h1
  have h_step2 :
      (|u_0| / g) * |r_e * ω_e + (1 / 2) * u_0| * (Real.sin χ) ^ 2 ≤
        (|u_0| / g) * (r_e * |ω_e| + (1 / 2) * |u_0|) * 1 :=
    mul_le_mul h_step1 hsin_le hsin_nonneg (mul_nonneg h1 h2)
  have h_term_le :
      (u_0 / g) * (r_e * ω_e + (1 / 2) * u_0) * (Real.sin χ) ^ 2 ≤
        (|u_0| / g) * (r_e * |ω_e| + (1 / 2) * |u_0|) := by
    calc
      (u_0 / g) * (r_e * ω_e + (1 / 2) * u_0) * (Real.sin χ) ^ 2
        ≤ |(u_0 / g) * (r_e * ω_e + (1 / 2) * u_0) * (Real.sin χ) ^ 2| := le_abs_self _
      _ = (|u_0| / g) * |r_e * ω_e + (1 / 2) * u_0| * (Real.sin χ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hg, abs_of_nonneg hsin_nonneg]
      _ ≤ (|u_0| / g) * (r_e * |ω_e| + (1 / 2) * |u_0|) * 1 := h_step2
      _ = (|u_0| / g) * (r_e * |ω_e| + (1 / 2) * |u_0|) := mul_one _
  have h_lt : (|u_0| / g) * (r_e * |ω_e| + (1 / 2) * |u_0|) < h_0 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hg]
    linarith
  linarith

/-- Derivative of the thermogeostrophic fluid depth `h(\chi)` with respect to latitude `\chi`. -/
theorem hasDerivAt_thermogeostrophicH (g r_e ω_e u_0 h_0 χ : ℝ) :
    HasDerivAt (thermogeostrophicH g r_e ω_e u_0 h_0)
      (-2 * (u_0 / g) * (r_e * ω_e + (1 / 2) * u_0) * Real.sin χ * Real.cos χ) χ := by
  have h_sin2 : HasDerivAt (fun η : ℝ ↦ (Real.sin η) ^ 2) (2 * Real.sin χ * Real.cos χ) χ := by
    have hm := (Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ)
    convert hm using 1
    · ext η; simp only [Pi.mul_apply]; ring
    · ring
  have h_sub := (hasDerivAt_const χ h_0).sub
    (h_sin2.const_mul ((u_0 / g) * (r_e * ω_e + (1 / 2) * u_0)))
  rw [thermogeostrophicH_def]
  convert h_sub using 1
  ring

/-- Derivative of the thermogeostrophic buoyancy `b(\chi)` with respect to latitude `\chi`
whenever `h(\chi) \neq 0`. -/
theorem hasDerivAt_thermogeostrophicB (g r_e ω_e u_0 h_0 χ : ℝ)
    (hh : thermogeostrophicH g r_e ω_e u_0 h_0 χ ≠ 0) :
    HasDerivAt (thermogeostrophicB g r_e ω_e u_0 h_0)
      (-2 * g * 0.05 * h_0 ^ 2 *
        (-2 * (u_0 / g) * (r_e * ω_e + (1 / 2) * u_0) * Real.sin χ * Real.cos χ) /
        (thermogeostrophicH g r_e ω_e u_0 h_0 χ) ^ 3) χ := by
  have hh_deriv := hasDerivAt_thermogeostrophicH g r_e ω_e u_0 h_0 χ
  have h_inv : HasDerivAt (fun η ↦ h_0 / thermogeostrophicH g r_e ω_e u_0 h_0 η)
      ((0 * thermogeostrophicH g r_e ω_e u_0 h_0 χ -
          h_0 * (-2 * (u_0 / g) * (r_e * ω_e + (1 / 2) * u_0) * Real.sin χ * Real.cos χ)) /
        (thermogeostrophicH g r_e ω_e u_0 h_0 χ) ^ 2) χ :=
    (hasDerivAt_const χ h_0).div hh_deriv hh
  have h_sq : HasDerivAt (fun η ↦ (h_0 / thermogeostrophicH g r_e ω_e u_0 h_0 η) ^ 2)
      (2 * (h_0 / thermogeostrophicH g r_e ω_e u_0 h_0 χ) *
        ((0 * thermogeostrophicH g r_e ω_e u_0 h_0 χ -
            h_0 * (-2 * (u_0 / g) * (r_e * ω_e + (1 / 2) * u_0) * Real.sin χ * Real.cos χ)) /
          (thermogeostrophicH g r_e ω_e u_0 h_0 χ) ^ 2)) χ := by
    have hm := h_inv.mul h_inv
    convert hm using 1
    · ext η; simp only [Pi.mul_apply]; ring
    · ring
  have h_b := ((h_sq.const_mul (0.05 : ℝ)).const_add 1).const_mul g
  rw [thermogeostrophicB_def]
  convert h_b using 1
  field_simp
  ring

/-- Exact spherical thermogeostrophic balance identity (Section 3.1, Eqs. 44a–44d):
the meridional Coriolis and spherical curvature acceleration balances the pressure and
buoyancy gradients `\frac{1}{r_e}(\partial_\chi(h b) - \frac{1}{2}h\,\partial_\chi b)`
identically at every non-polar latitude `\cos(\chi) \neq 0`. -/
theorem thermogeostrophic_balance (g r_e ω_e u_0 h_0 χ : ℝ)
    (hg : g ≠ 0) (hr_e : r_e ≠ 0) (hcos : Real.cos χ ≠ 0)
    (hh : thermogeostrophicH g r_e ω_e u_0 h_0 χ ≠ 0) :
    thermogeostrophicU u_0 χ *
        (2 * ω_e * Real.sin χ + thermogeostrophicU u_0 χ * Real.tan χ / r_e) +
      (1 / r_e) *
        (deriv (fun η ↦ thermogeostrophicH g r_e ω_e u_0 h_0 η *
            thermogeostrophicB g r_e ω_e u_0 h_0 η) χ -
          (1 / 2) * thermogeostrophicH g r_e ω_e u_0 h_0 χ *
            deriv (thermogeostrophicB g r_e ω_e u_0 h_0) χ) = 0 := by
  have hh_d := hasDerivAt_thermogeostrophicH g r_e ω_e u_0 h_0 χ
  have hb_d := hasDerivAt_thermogeostrophicB g r_e ω_e u_0 h_0 χ hh
  have hhb_d : HasDerivAt
      (fun η ↦ thermogeostrophicH g r_e ω_e u_0 h_0 η *
        thermogeostrophicB g r_e ω_e u_0 h_0 η)
      ((-2 * (u_0 / g) * (r_e * ω_e + (1 / 2) * u_0) * Real.sin χ * Real.cos χ) *
          thermogeostrophicB g r_e ω_e u_0 h_0 χ +
        thermogeostrophicH g r_e ω_e u_0 h_0 χ *
          (-2 * g * 0.05 * h_0 ^ 2 *
            (-2 * (u_0 / g) * (r_e * ω_e + (1 / 2) * u_0) * Real.sin χ * Real.cos χ) /
            (thermogeostrophicH g r_e ω_e u_0 h_0 χ) ^ 3)) χ :=
    hh_d.mul hb_d
  rw [hhb_d.deriv, hb_d.deriv, thermogeostrophicU_apply, Real.tan_eq_sin_div_cos,
    thermogeostrophicB_apply]
  field_simp
  ring

/-- Spherical thermogeostrophic balance specialized to positive `ThermogeostrophicConstants`
satisfying the depth positivity bound `|u_0| (r_e |\omega_e| + \frac{1}{2}|u_0|) < g h_0`. -/
theorem thermogeostrophic_balance_of_constants (c : ThermogeostrophicConstants)
    (h_bound : |c.u_0| * (c.r_e * |c.ω_e| + (1 / 2) * |c.u_0|) < c.g * c.h_0)
    {χ : ℝ} (hcos : Real.cos χ ≠ 0) :
    thermogeostrophicU c.u_0 χ *
        (2 * c.ω_e * Real.sin χ + thermogeostrophicU c.u_0 χ * Real.tan χ / c.r_e) +
      (1 / c.r_e) *
        (deriv (fun η ↦ thermogeostrophicH c.g c.r_e c.ω_e c.u_0 c.h_0 η *
            thermogeostrophicB c.g c.r_e c.ω_e c.u_0 c.h_0 η) χ -
          (1 / 2) * thermogeostrophicH c.g c.r_e c.ω_e c.u_0 c.h_0 χ *
            deriv (thermogeostrophicB c.g c.r_e c.ω_e c.u_0 c.h_0) χ) = 0 :=
  thermogeostrophic_balance c.g c.r_e c.ω_e c.u_0 c.h_0 χ
    (ne_of_gt c.hg) (ne_of_gt c.hr_e) hcos
    (ne_of_gt (thermogeostrophicH_pos c.hg c.hr_e h_bound χ))

/-! ### Perturbed Buoyancy Profile for Shear-Flow Instability (Section 3.2, Eq. 45) -/

/-- Perturbed buoyancy field
`b(\lambda, \chi) = g (1 - 0.1 \cos(\chi) \exp(-(3\lambda)^2 - (15(\pi/4 - \chi))^2))`
used in the Section 3.2 shear-flow instability test case (Eq. 45). -/
def shearFlowBuoyancy (g lam χ : ℝ) : ℝ :=
  g * (1 - 0.1 * Real.cos χ *
    Real.exp (-((3 * lam) ^ 2) - (15 * (Real.pi / 4 - χ)) ^ 2))

theorem shearFlowBuoyancy_def (g : ℝ) :
    shearFlowBuoyancy g = fun lam χ ↦
      g * (1 - 0.1 * Real.cos χ *
        Real.exp (-((3 * lam) ^ 2) - (15 * (Real.pi / 4 - χ)) ^ 2)) := by
  unfold shearFlowBuoyancy
  rfl

@[simp]
theorem shearFlowBuoyancy_apply (g lam χ : ℝ) :
    shearFlowBuoyancy g lam χ =
      g * (1 - 0.1 * Real.cos χ *
        Real.exp (-((3 * lam) ^ 2) - (15 * (Real.pi / 4 - χ)) ^ 2)) := by
  unfold shearFlowBuoyancy
  rfl

/-- Strict positivity and `0.9 g ≤ b(\lambda, \chi) ≤ 1.1 g` bounds for the Section 3.2
perturbed shear-flow buoyancy field when `0 < g`, with `b(\lambda, \chi) ≤ g` on `|\chi| ≤ π/2`. -/
theorem shearFlowBuoyancy_bounds {g : ℝ} (hg : 0 < g) (lam χ : ℝ) :
    0.9 * g ≤ shearFlowBuoyancy g lam χ ∧
      shearFlowBuoyancy g lam χ ≤ 1.1 * g ∧
      0 < shearFlowBuoyancy g lam χ := by
  rw [shearFlowBuoyancy_apply]
  have hexp_pos :
      0 < Real.exp (-((3 * lam) ^ 2) - (15 * (Real.pi / 4 - χ)) ^ 2) :=
    Real.exp_pos _
  have hexp_le :
      Real.exp (-((3 * lam) ^ 2) - (15 * (Real.pi / 4 - χ)) ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (3 * lam), sq_nonneg (15 * (Real.pi / 4 - χ))]
  have hcos_abs : |Real.cos χ| ≤ 1 := Real.abs_cos_le_one χ
  have hpert_abs :
      |0.1 * Real.cos χ * Real.exp (-((3 * lam) ^ 2) - (15 * (Real.pi / 4 - χ)) ^ 2)| ≤
        0.1 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.1), abs_of_pos hexp_pos]
    nlinarith [hcos_abs, hexp_le]
  have hpert_lo :
      -0.1 ≤ 0.1 * Real.cos χ *
        Real.exp (-((3 * lam) ^ 2) - (15 * (Real.pi / 4 - χ)) ^ 2) :=
    (abs_le.mp hpert_abs).1
  have hpert_hi :
      0.1 * Real.cos χ *
          Real.exp (-((3 * lam) ^ 2) - (15 * (Real.pi / 4 - χ)) ^ 2) ≤
        0.1 :=
    (abs_le.mp hpert_abs).2
  refine ⟨by nlinarith, by nlinarith, mul_pos hg (by linarith)⟩

/-- On physical latitudes `\cos(\chi) ≥ 0` (such as `-\pi/2 ≤ \chi ≤ \pi/2`), the Section 3.2
buoyancy perturbation satisfies `0.9 g ≤ b(\lambda, \chi) ≤ g`. -/
theorem shearFlowBuoyancy_le_gravity {g lam χ : ℝ} (hg : 0 < g) (hcos : 0 ≤ Real.cos χ) :
    shearFlowBuoyancy g lam χ ≤ g := by
  rw [shearFlowBuoyancy_apply]
  have hterm :
      0 ≤ 0.1 * Real.cos χ * Real.exp (-((3 * lam) ^ 2) - (15 * (Real.pi / 4 - χ)) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hcos) (le_of_lt (Real.exp_pos _))
  nlinarith

end Papers.arxiv_2305_12343
