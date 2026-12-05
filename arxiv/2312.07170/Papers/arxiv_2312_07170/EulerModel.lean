module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirco Ciallella, Stephane Clain, Elena Gaburro, Mario Ricchiuto, "Very high order treatment of
embedded curved boundaries in compressible flows: ADER discontinuous Galerkin with a space-time
Reconstruction for Off-site data", arXiv:2312.07170, https://arxiv.org/abs/2312.07170. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Two-Dimensional Ideal-Gas Compressible Euler Model, Hyperbolicity, and Wall Fluxes

Analytical and algebraic foundation for the 2D ideal-gas compressible Euler equations ($\gamma > 1$)
in the ADER-DG / ROD embedded-boundary framework of Ciallella et al. (arXiv:2312.07170):
states and thermodynamics, directional and normal fluxes, exact $4 \times 4$ normal flux Jacobian
and hyperbolic eigenstructure, Rusanov numerical flux, reflecting slip-wall ghost states and the
Berger–Krivodonova curvature-corrected shock-limiter wall flux, classical PDE predicates, and a
concrete air ($\gamma = 7/5$) witness.

## Main declarations

* States & thermodynamics: `density`, `momentum`, `totalEnergy`, `velocity`, `kineticEnergy`,
  `pressure`, `internalEnergy`, `specificEnthalpy`, `totalEnthalpy`, `entropy`, `soundSpeed`,
  `IsPhysical`, `eos_eq`, `totalEnergy_eq`, `totalEnthalpy_eq_specificEnthalpy_add`,
  `totalEnthalpy_eq_soundSpeed`, `soundSpeed_pos`, `soundSpeed_sq`, `entropy_pos`, `primToCons`,
  `consToPrim`, `primToCons_consToPrim`, `consToPrim_primToCons`, `isPhysical_primToCons_iff`,
  `velocity_primToCons`, `pressure_primToCons`, `entropy_primToCons`, `totalEnthalpy_primToCons`.
* Fluxes: `eulerFluxX`, `eulerFluxY`, `normalFlux`, `eulerFluxX_primToCons`,
  `eulerFluxY_primToCons`, `normalFlux_primToCons`, `normalFlux_neg`, `normalFlux_add`,
  `normalFlux_smul`.
* Hyperbolicity: `normalFluxJacobian`, `hasFDerivAt_normalFlux`, `eulerEigenvalues`,
  `eulerRightEigenvectors`, `normalFluxJacobian_mulVec_eulerRightEigenvectors`,
  `linearIndependent_eulerRightEigenvectors`, `maxEigenvalueAbs_eq`.
* Rusanov flux: `rusanovWaveSpeed`, `rusanovMaxSpeed`, `eulerRusanovFlux`,
  `eulerRusanovFlux_consistent`, `eulerRusanovFlux_reverse`, `eulerRusanovFlux_eq_paper`.
* Wall states & Berger flux: `reflectState`, `reflectState_involutive`, `density_reflectState`,
  `pressure_reflectState`, `internalEnergy_reflectState`, `totalEnthalpy_reflectState`,
  `entropy_reflectState`, `soundSpeed_reflectState`, `isPhysical_reflectState_iff`,
  `inner_velocity_reflectState_normal`, `inner_velocity_reflectState_tangent`,
  `eulerRusanovFlux_reflectState_mass_zero`, `eulerRusanovFlux_reflectState_energy_zero`,
  `reflectState_eq_self_of_slip`, `normalFlux_eq_pressure_of_slip`, `bergerFlux`,
  `normalFlux_eq_bergerFlux_of_slip`, `bergerFlux_self_normal`.
* Classical PDE & witnesses: `SatisfiesEuler2DAt`, `SatisfiesSteadyEuler2DAt`,
  `satisfiesSteadyEuler2DAt_iff_forall_time`, `airWitnessState`, `airWitnessState_isPhysical`,
  `airWitnessState_soundSpeed`, `airWitnessState_eigenvalues`,
  `airWitnessState_rusanov_reflect_zero`.

## Source correspondence

Paper: `ms.tex` (Ciallella–Clain–Gaburro–Ricchiuto, 2023).
* `\label{sec:model}`, `\eqref{eq:euler0a}`, `\eqref{eq:EOS}` (lines 293–326): Sections 1–2.
* `\eqref{eq:constistencyDG}`, `\eqref{eq:rusanov flux}` (lines 362–371): Sections 3–4.
* Section 4.1 (lines 461–479), line 585 ($S = p \rho^{-\gamma}$), and Section 5.3.2
  `\eqref{eq:BergerFlux}` (lines 1005–1023): Section 5.
* `\eqref{eq:euler0}`, `\eqref{eq:euler1}` (lines 297–325): Section 6.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2312_07170

open Matrix
open scoped InnerProductSpace

/-! ### Auxiliary 2D Euclidean inner-product and orthonormal-frame identities -/

private lemma inner_eq_sum_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_eq_sum_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_two]; ring

private lemma sq_add_sq_eq_one_of_norm_eq_one {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    n 0 ^ 2 + n 1 ^ 2 = 1 := by
  have h := norm_sq_eq_sum_two n; rw [hn, one_pow] at h; exact h.symm

private lemma inner_orthonormal_decomp {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪v, n⟫_ℝ • n + ⟪v, τ⟫_ℝ • τ := by
  have hn' := sq_add_sq_eq_one_of_norm_eq_one hn
  have hτ' := sq_add_sq_eq_one_of_norm_eq_one hτ
  have hnt' : n 0 * τ 0 + n 1 * τ 1 = 0 := by simpa [inner_eq_sum_two] using hnt
  have hdet : (n 0 * τ 1 - n 1 * τ 0) ^ 2 = 1 := by
    linear_combination (τ 0 ^ 2 + τ 1 ^ 2) * hn' + hτ' - (n 0 * τ 0 + n 1 * τ 1) * hnt'
  have hcases : (τ 0 = -n 1 ∧ τ 1 = n 0) ∨ (τ 0 = n 1 ∧ τ 1 = -n 0) := by
    rcases sq_eq_one_iff.mp hdet with hd | hd
    · left; exact ⟨by linear_combination -τ 0 * hn' + n 0 * hnt' - n 1 * hd,
        by linear_combination -τ 1 * hn' + n 1 * hnt' + n 0 * hd⟩
    · right; exact ⟨by linear_combination -τ 0 * hn' + n 0 * hnt' - n 1 * hd,
        by linear_combination -τ 1 * hn' + n 1 * hnt' + n 0 * hd⟩
  rcases hcases with ⟨hτ0, hτ1⟩ | ⟨hτ0, hτ1⟩ <;>
    (ext i; fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, inner_eq_sum_two, hτ0, hτ1] <;>
      first | linear_combination -v 0 * hn' | linear_combination -v 1 * hn')

/-! ### 1. 2D ideal-gas compressible Euler states and thermodynamics -/

section StateAndThermodynamics

/-- Mass density $\rho = U_0$ of a 2D conservative Euler state $U$. -/
def density (U : Fin 4 → ℝ) : ℝ := U 0
/-- Two-dimensional momentum vector $\rho \mathbf{u} = (U_1, U_2)$ of $U$. -/
def momentum (U : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![U 1, U 2]
/-- Total energy density $\rho E = U_3$ of a 2D conservative Euler state $U$. -/
def totalEnergy (U : Fin 4 → ℝ) : ℝ := U 3
/-- Fluid velocity vector $\mathbf{u} = (U_1 / U_0, U_2 / U_0)$ of $U$. -/
def velocity (U : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![U 1 / U 0, U 2 / U 0]
/-- Kinetic energy density $\frac{1}{2} \rho \|\mathbf{u}\|^2 = (U_1^2 + U_2^2)/(2 U_0)$. -/
def kineticEnergy (U : Fin 4 → ℝ) : ℝ := ((U 1) ^ 2 + (U 2) ^ 2) / (2 * U 0)
/-- Ideal-gas pressure $p = (\gamma - 1)(\rho E - \frac{1}{2} \rho \|\mathbf{u}\|^2)$. -/
def pressure (γ : ℝ) (U : Fin 4 → ℝ) : ℝ := (γ - 1) * (U 3 - kineticEnergy U)
/-- Specific internal energy $e = p / ((\gamma - 1) \rho)$ from the ideal-gas EOS. -/
def internalEnergy (γ : ℝ) (U : Fin 4 → ℝ) : ℝ := pressure γ U / ((γ - 1) * U 0)
/-- Specific enthalpy $h = e + p / \rho$ of a conservative ideal-gas state $U$. -/
def specificEnthalpy (γ : ℝ) (U : Fin 4 → ℝ) : ℝ := internalEnergy γ U + pressure γ U / U 0
/-- Specific total enthalpy $H = (\rho E + p) / \rho$ of a conservative ideal-gas state $U$. -/
def totalEnthalpy (γ : ℝ) (U : Fin 4 → ℝ) : ℝ := (U 3 + pressure γ U) / U 0
/-- Thermodynamic entropy $S = p \rho^{-\gamma}$ (matching Ciallella et al., Section 4.2). -/
def entropy (γ : ℝ) (U : Fin 4 → ℝ) : ℝ := pressure γ U * (U 0) ^ (-γ)
/-- Acoustic speed $c = \sqrt{\gamma p / \rho}$ of a conservative ideal-gas state $U$. -/
def soundSpeed (γ : ℝ) (U : Fin 4 → ℝ) : ℝ := Real.sqrt (γ * pressure γ U / U 0)
/-- Physical admissibility predicate for a 2D ideal-gas state: $\gamma > 1$, $\rho > 0$, $p > 0$. -/
def IsPhysical (γ : ℝ) (U : Fin 4 → ℝ) : Prop := 1 < γ ∧ 0 < U 0 ∧ 0 < pressure γ U

section
variable (γ : ℝ) (U : Fin 4 → ℝ)
theorem density_def : density U = U 0 := rfl
theorem momentum_def : momentum U = WithLp.toLp 2 ![U 1, U 2] := rfl
theorem totalEnergy_def : totalEnergy U = U 3 := rfl
theorem velocity_def : velocity U = WithLp.toLp 2 ![U 1 / U 0, U 2 / U 0] := rfl
theorem kineticEnergy_def : kineticEnergy U = ((U 1) ^ 2 + (U 2) ^ 2) / (2 * U 0) := rfl
theorem pressure_def : pressure γ U = (γ - 1) * (U 3 - kineticEnergy U) := rfl
theorem internalEnergy_def : internalEnergy γ U = pressure γ U / ((γ - 1) * U 0) := rfl
theorem specificEnthalpy_def :
    specificEnthalpy γ U = internalEnergy γ U + pressure γ U / U 0 := rfl
theorem totalEnthalpy_def : totalEnthalpy γ U = (U 3 + pressure γ U) / U 0 := rfl
theorem entropy_def : entropy γ U = pressure γ U * (U 0) ^ (-γ) := rfl
theorem soundSpeed_def : soundSpeed γ U = Real.sqrt (γ * pressure γ U / U 0) := rfl
@[simp, grind =] theorem momentum_zero : momentum U 0 = U 1 := rfl
@[simp, grind =] theorem momentum_one : momentum U 1 = U 2 := rfl
@[simp, grind =] theorem velocity_zero : velocity U 0 = U 1 / U 0 := rfl
@[simp, grind =] theorem velocity_one : velocity U 1 = U 2 / U 0 := rfl
/-- The acoustic speed is always nonnegative. -/
theorem soundSpeed_nonneg : 0 ≤ soundSpeed γ U := Real.sqrt_nonneg _
end

section
variable {γ : ℝ} {U : Fin 4 → ℝ}
@[simp, grind =] theorem isPhysical_iff :
    IsPhysical γ U ↔ 1 < γ ∧ 0 < U 0 ∧ 0 < pressure γ U := Iff.rfl
/-- Adiabatic index bound $\gamma > 1$ for a physical state. -/
theorem IsPhysical.one_lt_gamma (h : IsPhysical γ U) : 1 < γ := h.1
/-- Strict positivity of density for a physical state. -/
theorem IsPhysical.density_pos (h : IsPhysical γ U) : 0 < U 0 := h.2.1
/-- Strict positivity of pressure for a physical state. -/
theorem IsPhysical.pressure_pos (h : IsPhysical γ U) : 0 < pressure γ U := h.2.2
/-- Non-vanishing density for a physical state. -/
theorem IsPhysical.density_ne_zero (h : IsPhysical γ U) : U 0 ≠ 0 := ne_of_gt h.density_pos
/-- Strict positivity of $\gamma$ for a physical state. -/
theorem IsPhysical.gamma_pos (h : IsPhysical γ U) : 0 < γ := lt_trans zero_lt_one h.one_lt_gamma
/-- Strict positivity of $\gamma - 1$ for a physical state. -/
theorem IsPhysical.gamma_sub_one_pos (h : IsPhysical γ U) : 0 < γ - 1 := sub_pos.mpr h.one_lt_gamma
/-- Non-equality $\gamma \ne 1$ for a physical state. -/
theorem IsPhysical.gamma_ne_one (h : IsPhysical γ U) : γ ≠ 1 := ne_of_gt h.one_lt_gamma
/-- Ideal-gas equation of state $p = (\gamma - 1) \rho e$ (`\eqref{eq:EOS}`). -/
theorem eos_eq (hγ : γ ≠ 1) (hρ : U 0 ≠ 0) :
    pressure γ U = (γ - 1) * U 0 * internalEnergy γ U := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [internalEnergy_def]; field_simp [hγ1, hρ]
/-- Total energy decomposition $\rho E = \rho (e + \frac{1}{2} \|\mathbf{u}\|^2)$. -/
theorem totalEnergy_eq (hγ : γ ≠ 1) (hρ : U 0 ≠ 0) :
    U 3 = U 0 * (internalEnergy γ U + ‖velocity U‖ ^ 2 / 2) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [internalEnergy_def, pressure_def, kineticEnergy_def, norm_sq_eq_sum_two,
    velocity_zero, velocity_one]
  field_simp [hγ1, hρ]; ring
/-- Specific total enthalpy decomposition $H = h + \frac{1}{2} \|\mathbf{u}\|^2$. -/
theorem totalEnthalpy_eq_specificEnthalpy_add (hγ : γ ≠ 1) (hρ : U 0 ≠ 0) :
    totalEnthalpy γ U = specificEnthalpy γ U + ‖velocity U‖ ^ 2 / 2 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [totalEnthalpy_def, specificEnthalpy_def, internalEnergy_def, pressure_def,
    kineticEnergy_def, norm_sq_eq_sum_two, velocity_zero, velocity_one]
  field_simp [hγ1, hρ]; ring
/-- Every physically admissible ideal-gas state has strictly positive sound speed. -/
theorem soundSpeed_pos (hU : IsPhysical γ U) : 0 < soundSpeed γ U :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hU.gamma_pos hU.pressure_pos) hU.density_pos)
/-- Square of the acoustic speed on any physically admissible ideal-gas state. -/
theorem soundSpeed_sq (hU : IsPhysical γ U) : (soundSpeed γ U) ^ 2 = γ * pressure γ U / U 0 :=
  Real.sq_sqrt (le_of_lt (div_pos (mul_pos hU.gamma_pos hU.pressure_pos) hU.density_pos))
/-- Every physically admissible ideal-gas state has strictly positive entropy
$S = p \rho^{-\gamma}$. -/
theorem entropy_pos (hU : IsPhysical γ U) : 0 < entropy γ U :=
  mul_pos hU.pressure_pos (Real.rpow_pos_of_pos hU.density_pos (-γ))
/-- Thermodynamic enthalpy identity $H = c^2 / (\gamma - 1) + \frac{1}{2} \|\mathbf{u}\|^2$
for every physically admissible ideal-gas state. -/
theorem totalEnthalpy_eq_soundSpeed (hU : IsPhysical γ U) :
    totalEnthalpy γ U = (soundSpeed γ U) ^ 2 / (γ - 1) + ‖velocity U‖ ^ 2 / 2 := by
  have hρ := hU.density_ne_zero; have hγ := ne_of_gt hU.gamma_sub_one_pos
  rw [totalEnthalpy_def, soundSpeed_sq hU, pressure_def, kineticEnergy_def, norm_sq_eq_sum_two,
    velocity_zero, velocity_one]
  field_simp [hρ, hγ]; ring
end

/-- Map from 2D primitive variables $V = (\rho, u_1, u_2, p)$ to conservative variables $U$. -/
def primToCons (γ : ℝ) (V : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![V 0, V 0 * V 1, V 0 * V 2, V 3 / (γ - 1) + V 0 * ((V 1) ^ 2 + (V 2) ^ 2) / 2]
/-- Map from 2D conservative variables $U$ to primitive variables $V = (\rho, u_1, u_2, p)$. -/
def consToPrim (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 0, U 1 / U 0, U 2 / U 0, pressure γ U]

section
variable (γ : ℝ) (U V : Fin 4 → ℝ)
theorem primToCons_def :
    primToCons γ V =
      ![V 0, V 0 * V 1, V 0 * V 2, V 3 / (γ - 1) + V 0 * ((V 1) ^ 2 + (V 2) ^ 2) / 2] := rfl
theorem consToPrim_def : consToPrim γ U = ![U 0, U 1 / U 0, U 2 / U 0, pressure γ U] := rfl
@[simp, grind =] theorem primToCons_zero : primToCons γ V 0 = V 0 := rfl
@[simp, grind =] theorem primToCons_one : primToCons γ V 1 = V 0 * V 1 := rfl
@[simp, grind =] theorem primToCons_two : primToCons γ V 2 = V 0 * V 2 := rfl
@[simp, grind =] theorem primToCons_three :
    primToCons γ V 3 = V 3 / (γ - 1) + V 0 * ((V 1) ^ 2 + (V 2) ^ 2) / 2 := rfl
@[simp, grind =] theorem consToPrim_zero : consToPrim γ U 0 = U 0 := rfl
@[simp, grind =] theorem consToPrim_one : consToPrim γ U 1 = U 1 / U 0 := rfl
@[simp, grind =] theorem consToPrim_two : consToPrim γ U 2 = U 2 / U 0 := rfl
@[simp, grind =] theorem consToPrim_three : consToPrim γ U 3 = pressure γ U := rfl
@[simp, grind =] theorem density_primToCons : density (primToCons γ V) = V 0 := rfl
end

/-- Velocity of a primitive-constructed state `primToCons γ V` for $\rho \neq 0$. -/
theorem velocity_primToCons {γ : ℝ} {V : Fin 4 → ℝ} (hρ : V 0 ≠ 0) :
    velocity (primToCons γ V) = WithLp.toLp 2 ![V 1, V 2] := by
  ext i; fin_cases i <;> simp [hρ]
/-- Kinetic energy density of `primToCons γ V` for $\rho \neq 0$. -/
theorem kineticEnergy_primToCons {γ : ℝ} {V : Fin 4 → ℝ} (hρ : V 0 ≠ 0) :
    kineticEnergy (primToCons γ V) = V 0 * ((V 1) ^ 2 + (V 2) ^ 2) / 2 := by
  rw [kineticEnergy_def]; simp only [primToCons_zero, primToCons_one, primToCons_two]
  field_simp [hρ]
/-- Pressure of `primToCons γ V` recovers $V_3$ for $\gamma \neq 1$ and $\rho \neq 0$. -/
theorem pressure_primToCons {γ : ℝ} {V : Fin 4 → ℝ} (hγ : γ ≠ 1) (hρ : V 0 ≠ 0) :
    pressure γ (primToCons γ V) = V 3 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [pressure_def, kineticEnergy_primToCons hρ, primToCons_three]; field_simp [hγ1]; ring
/-- Entropy of `primToCons γ V` equals $p \rho^{-\gamma}$ for $\gamma \neq 1, \rho \neq 0$. -/
theorem entropy_primToCons {γ : ℝ} {V : Fin 4 → ℝ} (hγ : γ ≠ 1) (hρ : V 0 ≠ 0) :
    entropy γ (primToCons γ V) = V 3 * (V 0) ^ (-γ) := by
  rw [entropy_def, pressure_primToCons hγ hρ, primToCons_zero]
/-- Total enthalpy of `primToCons γ V` in primitive variables for $\gamma \neq 1, \rho \neq 0$. -/
theorem totalEnthalpy_primToCons {γ : ℝ} {V : Fin 4 → ℝ} (hγ : γ ≠ 1) (hρ : V 0 ≠ 0) :
    totalEnthalpy γ (primToCons γ V) =
      γ / (γ - 1) * (V 3 / V 0) + ((V 1) ^ 2 + (V 2) ^ 2) / 2 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [totalEnthalpy_def, pressure_primToCons hγ hρ, primToCons_three, primToCons_zero]
  field_simp [hγ1, hρ]; ring
/-- Left-inverse identity: `primToCons γ (consToPrim γ U) = U` for $\gamma \neq 1, \rho \neq 0$. -/
theorem primToCons_consToPrim {γ : ℝ} {U : Fin 4 → ℝ} (hγ : γ ≠ 1) (hρ : U 0 ≠ 0) :
    primToCons γ (consToPrim γ U) = U := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext i; fin_cases i <;>
    simp [consToPrim_def, pressure_def, kineticEnergy_def] <;> field_simp [hρ, hγ1]; ring
/-- Right-inverse identity: `consToPrim γ (primToCons γ V) = V` for $\gamma \neq 1, \rho \neq 0$. -/
theorem consToPrim_primToCons {γ : ℝ} {V : Fin 4 → ℝ} (hγ : γ ≠ 1) (hρ : V 0 ≠ 0) :
    consToPrim γ (primToCons γ V) = V := by
  ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hρ, pressure_primToCons hγ hρ]
/-- A primitive state $V = (\rho, u_1, u_2, p)$ is physically admissible iff
$\gamma > 1$, $\rho > 0$, and $p > 0$. -/
theorem isPhysical_primToCons_iff {γ : ℝ} {V : Fin 4 → ℝ} :
    IsPhysical γ (primToCons γ V) ↔ 1 < γ ∧ 0 < V 0 ∧ 0 < V 3 := by
  constructor
  · rintro ⟨hγ, hρ, hp⟩
    rw [primToCons_zero] at hρ
    rw [pressure_primToCons (ne_of_gt hγ) (ne_of_gt hρ)] at hp; exact ⟨hγ, hρ, hp⟩
  · rintro ⟨hγ, hρ, hp⟩
    exact ⟨hγ, hρ, by rwa [pressure_primToCons (ne_of_gt hγ) (ne_of_gt hρ)]⟩

end StateAndThermodynamics

/-! ### 2. Directional and normal 2D Euler fluxes -/

section Fluxes

/-- First spatial directional Euler flux $\mathcal{F}_x(U)$ (`\eqref{eq:euler0a}`). -/
def eulerFluxX (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p := pressure γ U
  ![U 1, U 1 * U 1 / U 0 + p, U 1 * U 2 / U 0, (U 3 + p) * U 1 / U 0]
/-- Second spatial directional Euler flux $\mathcal{F}_y(U)$ (`\eqref{eq:euler0a}`). -/
def eulerFluxY (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let p := pressure γ U
  ![U 2, U 2 * U 1 / U 0, U 2 * U 2 / U 0 + p, (U 3 + p) * U 2 / U 0]
/-- Normal 2D Euler flux $\mathcal{F}(U) \cdot \mathbf{n} = n_0 \mathcal{F}_x(U) +
n_1 \mathcal{F}_y(U)$ for $\mathbf{n} \in \mathbb{R}^2$. -/
def normalFlux (γ : ℝ) (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  n 0 • eulerFluxX γ U + n 1 • eulerFluxY γ U

section
variable (γ : ℝ) (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2))
theorem eulerFluxX_def : eulerFluxX γ U =
    ![U 1, U 1 * U 1 / U 0 + pressure γ U, U 1 * U 2 / U 0,
      (U 3 + pressure γ U) * U 1 / U 0] := rfl
theorem eulerFluxY_def : eulerFluxY γ U =
    ![U 2, U 2 * U 1 / U 0, U 2 * U 2 / U 0 + pressure γ U,
      (U 3 + pressure γ U) * U 2 / U 0] := rfl
theorem normalFlux_def :
    normalFlux γ U n = n 0 • eulerFluxX γ U + n 1 • eulerFluxY γ U := rfl
@[simp, grind =] theorem eulerFluxX_zero : eulerFluxX γ U 0 = U 1 := rfl
@[simp, grind =] theorem eulerFluxX_one :
    eulerFluxX γ U 1 = U 1 * U 1 / U 0 + pressure γ U := rfl
@[simp, grind =] theorem eulerFluxX_two : eulerFluxX γ U 2 = U 1 * U 2 / U 0 := rfl
@[simp, grind =] theorem eulerFluxX_three :
    eulerFluxX γ U 3 = (U 3 + pressure γ U) * U 1 / U 0 := rfl
@[simp, grind =] theorem eulerFluxY_zero : eulerFluxY γ U 0 = U 2 := rfl
@[simp, grind =] theorem eulerFluxY_one : eulerFluxY γ U 1 = U 2 * U 1 / U 0 := rfl
@[simp, grind =] theorem eulerFluxY_two :
    eulerFluxY γ U 2 = U 2 * U 2 / U 0 + pressure γ U := rfl
@[simp, grind =] theorem eulerFluxY_three :
    eulerFluxY γ U 3 = (U 3 + pressure γ U) * U 2 / U 0 := rfl
/-- Negating the direction negates the normal Euler flux. -/
@[simp, grind =] theorem normalFlux_neg : normalFlux γ U (-n) = -normalFlux γ U n := by
  ext i; simp [normalFlux_def]; ring
/-- Additivity of the normal Euler flux in the direction vector. -/
theorem normalFlux_add (n₁ n₂ : EuclideanSpace ℝ (Fin 2)) :
    normalFlux γ U (n₁ + n₂) = normalFlux γ U n₁ + normalFlux γ U n₂ := by
  ext i; simp [normalFlux_def]; ring
/-- Homogeneity of the normal Euler flux in the direction vector. -/
theorem normalFlux_smul (a : ℝ) : normalFlux γ U (a • n) = a • normalFlux γ U n := by
  ext i; simp [normalFlux_def]; ring
end

section
variable {γ ρ u v p : ℝ}
/-- Primitive-variable formula for the $x$-directional 2D Euler flux $\mathcal{F}_x$. -/
theorem eulerFluxX_primToCons (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerFluxX γ (primToCons γ ![ρ, u, v, p]) =
      ![ρ * u, ρ * u ^ 2 + p, ρ * u * v, u * (primToCons γ ![ρ, u, v, p] 3 + p)] := by
  have hp := pressure_primToCons (V := ![ρ, u, v, p]) hγ hρ
  ext i; fin_cases i <;> simp [hp] <;> field_simp [hρ]
/-- Primitive-variable formula for the $y$-directional 2D Euler flux $\mathcal{F}_y$. -/
theorem eulerFluxY_primToCons (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerFluxY γ (primToCons γ ![ρ, u, v, p]) =
      ![ρ * v, ρ * v * u, ρ * v ^ 2 + p, v * (primToCons γ ![ρ, u, v, p] 3 + p)] := by
  have hp := pressure_primToCons (V := ![ρ, u, v, p]) hγ hρ
  ext i; fin_cases i <;> simp [hp] <;> field_simp [hρ]
/-- Primitive-variable formula for the normal 2D Euler flux $\mathcal{F}(U) \cdot \mathbf{n}$. -/
theorem normalFlux_primToCons (hγ : γ ≠ 1) (hρ : ρ ≠ 0) (n : EuclideanSpace ℝ (Fin 2)) :
    normalFlux γ (primToCons γ ![ρ, u, v, p]) n =
      let un := u * n 0 + v * n 1
      ![ρ * un, ρ * un * u + p * n 0, ρ * un * v + p * n 1,
        un * (primToCons γ ![ρ, u, v, p] 3 + p)] := by
  rw [normalFlux_def, eulerFluxX_primToCons hγ hρ, eulerFluxY_primToCons hγ hρ]
  ext i; fin_cases i <;> simp <;> ring
end
end Fluxes

/-! ### 3. Hyperbolicity and normal flux Jacobian -/

section Hyperbolicity

/-- Explicit $4 \times 4$ normal flux Jacobian
$A_n(U) = \partial (\mathcal{F}(U) \cdot \mathbf{n}) / \partial U$ for the 2D ideal-gas
compressible Euler equations in direction $\mathbf{n}$. -/
def normalFluxJacobian (γ : ℝ) (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let u := U 1 / U 0; let v := U 2 / U 0
  let un := u * n 0 + v * n 1; let k := (u ^ 2 + v ^ 2) / 2
  let H := totalEnthalpy γ U; let α := γ - 1
  Matrix.of ![
    ![0, n 0, n 1, 0],
    ![-u * un + α * k * n 0, un + (1 - α) * u * n 0, u * n 1 - α * v * n 0, α * n 0],
    ![-v * un + α * k * n 1, v * n 0 - α * u * n 1, un + (1 - α) * v * n 1, α * n 1],
    ![un * (α * k - H), H * n 0 - α * u * un, H * n 1 - α * v * un, γ * un]
  ]

private abbrev proj4 (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
private lemma hasFDerivAt_eq_of_apply {f : (Fin 4 → ℝ) → ℝ} {f' g' : (Fin 4 → ℝ) →L[ℝ] ℝ}
    {U : Fin 4 → ℝ} (hf : HasFDerivAt f f' U) (h : ∀ v, f' v = g' v) : HasFDerivAt f g' U :=
  (ContinuousLinearMap.ext h) ▸ hf
private lemma hasFDerivAt_eq_of_fun {f g : (Fin 4 → ℝ) → ℝ} {f' g' : (Fin 4 → ℝ) →L[ℝ] ℝ}
    {U : Fin 4 → ℝ} (hf : HasFDerivAt f f' U) (hfg : ∀ q, f q = g q) (h : ∀ v, f' v = g' v) :
    HasFDerivAt g g' U := (funext hfg) ▸ hasFDerivAt_eq_of_apply hf h
private lemma hasFDerivAt_div_rho {f : (Fin 4 → ℝ) → ℝ} {f' : (Fin 4 → ℝ) →L[ℝ] ℝ}
    {U : Fin 4 → ℝ} (hf : HasFDerivAt f f' U) (hρ : U 0 ≠ 0) :
    HasFDerivAt (fun q ↦ f q / q 0) ((U 0)⁻¹ • f' + (-(f U / (U 0) ^ 2)) • proj4 0) U := by
  have hinv := hasFDerivAt_eq_of_apply
    ((hasFDerivAt_inv hρ).comp U ((proj4 0).hasFDerivAt (x := U)))
    (fun v ↦ by simp [proj4]; ring) (g' := (-(U 0 ^ 2)⁻¹) • proj4 0)
  rw [show (fun q ↦ f q / q 0) = (fun q ↦ f q * (q 0)⁻¹) from funext fun _ ↦ div_eq_mul_inv _ _]
  exact hasFDerivAt_eq_of_apply (hf.mul hinv) (fun v ↦ by simp [proj4, smul_eq_mul]; ring)
private lemma hasFDerivAt_pressure (γ : ℝ) {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt (pressure γ)
      ((γ - 1) • (proj4 3 - ((2 : ℝ)⁻¹ • ((U 0)⁻¹ • ((2 * U 1) • proj4 1 +
        (2 * U 2) • proj4 2) + (-(((U 1) ^ 2 + (U 2) ^ 2) / (U 0) ^ 2)) • proj4 0)))) U := by
  have hnum : HasFDerivAt (fun q : Fin 4 → ℝ ↦ (q 1) ^ 2 + (q 2) ^ 2)
      ((2 * U 1) • proj4 1 + (2 * U 2) • proj4 2) U :=
    hasFDerivAt_eq_of_apply
      ((((proj4 1).hasFDerivAt (x := U)).pow 2).add (((proj4 2).hasFDerivAt (x := U)).pow 2))
      (fun _ ↦ by simp [proj4])
  rw [show pressure γ = fun q ↦ (γ - 1) * (q 3 - (2 : ℝ)⁻¹ * (((q 1) ^ 2 + (q 2) ^ 2) / q 0)) from
    funext fun q ↦ by rw [pressure_def, kineticEnergy_def]; ring]
  exact (((proj4 3).hasFDerivAt (x := U)).sub
    ((hasFDerivAt_div_rho hnum hρ).const_mul (2 : ℝ)⁻¹)).const_mul (γ - 1)
private lemma normalFlux_apply_eq (γ : ℝ) (q : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    (n 0 * q 1 + n 1 * q 2 = normalFlux γ q n 0) ∧
    (q 1 * (n 0 * q 1 + n 1 * q 2) / q 0 + n 0 * pressure γ q = normalFlux γ q n 1) ∧
    (q 2 * (n 0 * q 1 + n 1 * q 2) / q 0 + n 1 * pressure γ q = normalFlux γ q n 2) ∧
    ((q 3 + pressure γ q) * (n 0 * q 1 + n 1 * q 2) / q 0 = normalFlux γ q n 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [normalFlux_def] <;> ring
private lemma hasFDerivAt_normalFlux_comp (γ : ℝ) {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0)
    (n : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    HasFDerivAt (fun W ↦ normalFlux γ W n i)
      ((proj4 i).comp (Matrix.toLin' (normalFluxJacobian γ U n)).toContinuousLinearMap) U :=
  let h1 := (proj4 1).hasFDerivAt (x := U); let h2 := (proj4 2).hasFDerivAt (x := U)
  let h3 := (proj4 3).hasFDerivAt (x := U); let hp := hasFDerivAt_pressure γ hρ
  let hMn : HasFDerivAt (fun q : Fin 4 → ℝ ↦ n 0 * q 1 + n 1 * q 2)
      (n 0 • proj4 1 + n 1 • proj4 2) U := (h1.const_mul (n 0)).add (h2.const_mul (n 1))
  match i with
  | 0 => hasFDerivAt_eq_of_fun hMn (fun q ↦ (normalFlux_apply_eq γ q n).1) fun _ ↦ by
      simp [proj4, normalFluxJacobian, dotProduct, Fin.sum_univ_four]
  | 1 => hasFDerivAt_eq_of_fun ((hasFDerivAt_div_rho (h1.mul hMn) hρ).add (hp.const_mul _))
      (fun q ↦ (normalFlux_apply_eq γ q n).2.1) fun _ ↦ by
      simp [proj4, normalFluxJacobian, dotProduct, Fin.sum_univ_four]; field_simp [hρ]; ring
  | 2 => hasFDerivAt_eq_of_fun ((hasFDerivAt_div_rho (h2.mul hMn) hρ).add (hp.const_mul _))
      (fun q ↦ (normalFlux_apply_eq γ q n).2.2.1) fun _ ↦ by
      simp [proj4, normalFluxJacobian, dotProduct, Fin.sum_univ_four]; field_simp [hρ]; ring
  | 3 => hasFDerivAt_eq_of_fun (hasFDerivAt_div_rho ((h3.add hp).mul hMn) hρ)
      (fun q ↦ (normalFlux_apply_eq γ q n).2.2.2) fun _ ↦ by
      simp [proj4, normalFluxJacobian, dotProduct, Fin.sum_univ_four,
        totalEnthalpy_def, pressure_def, kineticEnergy_def]; field_simp [hρ]; ring

/-- The explicit $4 \times 4$ matrix `normalFluxJacobian γ U n` is the exact Fréchet derivative of
the normal 2D Euler flux $W \mapsto \mathcal{F}(W) \cdot \mathbf{n}$ at every state $U$ with
$U_0 \neq 0$. -/
theorem hasFDerivAt_normalFlux (γ : ℝ) {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0)
    (n : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun W ↦ normalFlux γ W n)
      (Matrix.toLin' (normalFluxJacobian γ U n)).toContinuousLinearMap U := by
  have hpi := hasFDerivAt_pi.mpr (hasFDerivAt_normalFlux_comp γ hρ n)
  have heq : ContinuousLinearMap.pi (fun i : Fin 4 ↦
      (proj4 i).comp (Matrix.toLin' (normalFluxJacobian γ U n)).toContinuousLinearMap) =
      (Matrix.toLin' (normalFluxJacobian γ U n)).toContinuousLinearMap := by ext v i; rfl
  rw [← heq]; exact hpi

/-- Characteristic eigenvalues $(u_n - c, u_n, u_n, u_n + c)$ of `normalFluxJacobian γ U n`. -/
def eulerEigenvalues (γ : ℝ) (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  let un := ⟪velocity U, n⟫_ℝ; let c := soundSpeed γ U
  ![un - c, un, un, un + c]

section
variable (γ : ℝ) (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2))
theorem eulerEigenvalues_def :
    eulerEigenvalues γ U n =
      ![⟪velocity U, n⟫_ℝ - soundSpeed γ U, ⟪velocity U, n⟫_ℝ,
        ⟪velocity U, n⟫_ℝ, ⟪velocity U, n⟫_ℝ + soundSpeed γ U] := rfl
@[simp, grind =] theorem eulerEigenvalues_zero :
    eulerEigenvalues γ U n 0 = ⟪velocity U, n⟫_ℝ - soundSpeed γ U := rfl
@[simp, grind =] theorem eulerEigenvalues_one :
    eulerEigenvalues γ U n 1 = ⟪velocity U, n⟫_ℝ := rfl
@[simp, grind =] theorem eulerEigenvalues_two :
    eulerEigenvalues γ U n 2 = ⟪velocity U, n⟫_ℝ := rfl
@[simp, grind =] theorem eulerEigenvalues_three :
    eulerEigenvalues γ U n 3 = ⟪velocity U, n⟫_ℝ + soundSpeed γ U := rfl
end

/-- The four explicit right eigenvectors of `normalFluxJacobian γ U n` for an orthonormal frame
$(\mathbf{n}, \boldsymbol{\tau})$ in $\mathbb{R}^2$: acoustic ($r_0, r_3$), entropy ($r_1$), and
shear ($r_2$) modes. -/
def eulerRightEigenvectors (γ : ℝ) (U : Fin 4 → ℝ)
    (n τ : EuclideanSpace ℝ (Fin 2)) : Fin 4 → Fin 4 → ℝ :=
  let u := U 1 / U 0; let v := U 2 / U 0
  let un := ⟪velocity U, n⟫_ℝ; let c := soundSpeed γ U
  let k := (u ^ 2 + v ^ 2) / 2; let H := totalEnthalpy γ U
  ![![1, u - c * n 0, v - c * n 1, H - c * un], ![1, u, v, k],
    ![0, τ 0, τ 1, ⟪velocity U, τ⟫_ℝ], ![1, u + c * n 0, v + c * n 1, H + c * un]]

private lemma vec4_eq_smul {a0 a1 a2 a3 b0 b1 b2 b3 c : ℝ}
    (h0 : a0 = c * b0) (h1 : a1 = c * b1) (h2 : a2 = c * b2) (h3 : a3 = c * b3) :
    ![a0, a1, a2, a3] = c • ![b0, b1, b2, b3] := by ext i; fin_cases i <;> simp [h0, h1, h2, h3]

private lemma normalFluxJacobian_mulVec_eq (γ : ℝ) (U : Fin 4 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (r0 r1 r2 r3 : ℝ) :
    let u := U 1 / U 0; let v := U 2 / U 0
    let un := u * n 0 + v * n 1; let k := (u ^ 2 + v ^ 2) / 2
    let H := totalEnthalpy γ U; let rn := r1 * n 0 + r2 * n 1
    let dp := (γ - 1) * (k * r0 - (u * r1 + v * r2) + r3)
    normalFluxJacobian γ U n *ᵥ ![r0, r1, r2, r3] =
      ![rn, -u * un * r0 + un * r1 + u * rn + n 0 * dp,
        -v * un * r0 + un * r2 + v * rn + n 1 * dp,
        -H * un * r0 + H * rn + un * r3 + un * dp] := by
  ext i; fin_cases i <;>
    simp [normalFluxJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private lemma inner_velocity_eq (U : Fin 4 → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪velocity U, v⟫_ℝ = U 1 / U 0 * v 0 + U 2 / U 0 * v 1 := by
  rw [inner_eq_sum_two, velocity_zero, velocity_one]

private lemma normalFluxJacobian_mulVec_acoustic {γ : ℝ} {U : Fin 4 → ℝ}
    {n : EuclideanSpace ℝ (Fin 2)} (hU : IsPhysical γ U) (hn : ‖n‖ = 1)
    {s : ℝ} (hs : s ^ 2 = (soundSpeed γ U) ^ 2) :
    let u := U 1 / U 0; let v := U 2 / U 0
    let un := ⟪velocity U, n⟫_ℝ; let H := totalEnthalpy γ U
    normalFluxJacobian γ U n *ᵥ ![1, u + s * n 0, v + s * n 1, H + s * un] =
      (un + s) • ![1, u + s * n 0, v + s * n 1, H + s * un] := by
  have hH : (γ - 1) * (totalEnthalpy γ U - ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2) / 2) = s ^ 2 := by
    have h := totalEnthalpy_eq_soundSpeed hU
    rw [← hs, norm_sq_eq_sum_two, velocity_zero, velocity_one] at h
    have hγ1 : γ - 1 ≠ 0 := ne_of_gt hU.gamma_sub_one_pos
    field_simp [hγ1] at h ⊢; linear_combination h
  have hn' : n 0 * n 0 + n 1 * n 1 = 1 := by simpa [sq] using sq_add_sq_eq_one_of_norm_eq_one hn
  dsimp only; rw [normalFluxJacobian_mulVec_eq, inner_velocity_eq]
  exact vec4_eq_smul (by linear_combination s * hn')
    (by linear_combination (U 1 / U 0) * s * hn' + n 0 * hH)
    (by linear_combination (U 2 / U 0) * s * hn' + n 1 * hH)
    (by linear_combination totalEnthalpy γ U * s * hn' +
      (U 1 / U 0 * n 0 + U 2 / U 0 * n 1) * hH)

/-- Exact right-eigenvector equation $A_n(U) r_k = \lambda_k r_k$ for all four characteristic modes
when $U$ is physically admissible, $\|\mathbf{n}\| = 1$, and $\mathbf{n} \perp \boldsymbol{\tau}$.
-/
theorem normalFluxJacobian_mulVec_eulerRightEigenvectors {γ : ℝ} {U : Fin 4 → ℝ}
    {n τ : EuclideanSpace ℝ (Fin 2)} (hU : IsPhysical γ U) (hn : ‖n‖ = 1)
    (hnt : ⟪n, τ⟫_ℝ = 0) (k : Fin 4) :
    normalFluxJacobian γ U n *ᵥ eulerRightEigenvectors γ U n τ k =
      eulerEigenvalues γ U n k • eulerRightEigenvectors γ U n τ k := by
  match k with
  | 0 => simpa [eulerRightEigenvectors, sub_eq_add_neg, neg_mul] using
      normalFluxJacobian_mulVec_acoustic hU hn (s := -soundSpeed γ U) (by ring)
  | 1 => dsimp only [eulerRightEigenvectors, eulerEigenvalues, Matrix.cons_val_one,
           Matrix.cons_val_zero]
         rw [normalFluxJacobian_mulVec_eq, inner_velocity_eq]
         exact vec4_eq_smul (by ring) (by ring) (by ring) (by ring)
  | 2 => have ht' : τ 0 * n 0 + τ 1 * n 1 = 0 := by rw [inner_eq_sum_two] at hnt; linarith
         change normalFluxJacobian γ U n *ᵥ ![0, τ 0, τ 1, ⟪velocity U, τ⟫_ℝ] =
           ⟪velocity U, n⟫_ℝ • ![0, τ 0, τ 1, ⟪velocity U, τ⟫_ℝ]
         rw [normalFluxJacobian_mulVec_eq, inner_velocity_eq, inner_velocity_eq]
         exact vec4_eq_smul (by linear_combination ht') (by linear_combination (U 1 / U 0) * ht')
           (by linear_combination (U 2 / U 0) * ht')
           (by linear_combination totalEnthalpy γ U * ht')
  | 3 => exact normalFluxJacobian_mulVec_acoustic hU hn (s := soundSpeed γ U) rfl
/-- Linear independence of the four right eigenvectors on every physically admissible state and
every orthonormal frame $(\mathbf{n}, \boldsymbol{\tau})$ in $\mathbb{R}^2$. -/
theorem linearIndependent_eulerRightEigenvectors {γ : ℝ} {U : Fin 4 → ℝ}
    {n τ : EuclideanSpace ℝ (Fin 2)} (hU : IsPhysical γ U)
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0) :
    LinearIndependent ℝ (eulerRightEigenvectors γ U n τ) := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  set u := U 1 / U 0; set v := U 2 / U 0; set c := soundSpeed γ U
  have hc : 0 < c := soundSpeed_pos hU
  have hHsub : totalEnthalpy γ U - (u ^ 2 + v ^ 2) / 2 = c ^ 2 / (γ - 1) := by
    have hH := totalEnthalpy_eq_soundSpeed hU
    rw [norm_sq_eq_sum_two, velocity_zero, velocity_one] at hH; linarith
  have hcomp : ∀ i : Fin 4, ∑ k : Fin 4, a k * eulerRightEigenvectors γ U n τ k i = 0 :=
    fun i ↦ by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun ha i
  have h0 : a 0 + a 1 + a 3 = 0 := by
    simpa [Fin.sum_univ_four, eulerRightEigenvectors] using hcomp 0
  have hv0 : (a 3 - a 0) * c * n 0 + a 2 * τ 0 = 0 := by
    have h := hcomp 1; simp [Fin.sum_univ_four, eulerRightEigenvectors] at h
    linear_combination h - u * h0
  have hv1 : (a 3 - a 0) * c * n 1 + a 2 * τ 1 = 0 := by
    have h := hcomp 2; simp [Fin.sum_univ_four, eulerRightEigenvectors] at h
    linear_combination h - v * h0
  have hn' := sq_add_sq_eq_one_of_norm_eq_one hn; have hτ' := sq_add_sq_eq_one_of_norm_eq_one hτ
  have hnt' : n 0 * τ 0 + n 1 * τ 1 = 0 := by simpa [inner_eq_sum_two] using hnt
  have ha30 : a 3 = a 0 := sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination n 0 * hv0 + n 1 * hv1 - (a 3 - a 0) * c * hn' - a 2 * hnt' :
      (a 3 - a 0) * c = 0)).resolve_right (ne_of_gt hc))
  have ha2 : a 2 = 0 := by
    linear_combination τ 0 * hv0 + τ 1 * hv1 - (a 3 - a 0) * c * hnt' - a 2 * hτ'
  have ha1 : a 1 = -(2 * a 0) := by linarith
  have h3' : 2 * a 0 * (c ^ 2 / (γ - 1)) = 0 := by
    have h3 := hcomp 3; simp [Fin.sum_univ_four, eulerRightEigenvectors, ha30, ha2, ha1] at h3
    rw [← hHsub]; linarith
  have ha0 : a 0 = 0 := by
    have hpos : 0 < c ^ 2 / (γ - 1) := div_pos (sq_pos_of_pos hc) hU.gamma_sub_one_pos
    linarith [(mul_eq_zero.mp h3').resolve_right (ne_of_gt hpos)]
  intro k; fin_cases k <;> simp [ha0, ha1, ha2, ha30]
/-- Exact spectral-radius identity for the 2D Euler characteristic eigenvalues:
$\max(|u_n - c|, |u_n|, |u_n + c|) = |u_n| + c$. -/
theorem maxEigenvalueAbs_eq (γ : ℝ) (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    max |⟪velocity U, n⟫_ℝ - soundSpeed γ U|
      (max |⟪velocity U, n⟫_ℝ| |⟪velocity U, n⟫_ℝ + soundSpeed γ U|) =
      |⟪velocity U, n⟫_ℝ| + soundSpeed γ U := by
  set a := ⟪velocity U, n⟫_ℝ; set c := soundSpeed γ U; have hc : 0 ≤ c := soundSpeed_nonneg γ U
  apply le_antisymm
  · refine max_le ?_ (max_le (by linarith) ?_)
    · simpa [sub_eq_add_neg, abs_neg, abs_of_nonneg hc] using abs_add_le a (-c)
    · simpa [abs_of_nonneg hc] using abs_add_le a c
  · by_cases ha : 0 ≤ a
    · rw [show |a| + c = |a + c| by rw [abs_of_nonneg ha, abs_of_nonneg (add_nonneg ha hc)]]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    · push Not at ha
      rw [show |a| + c = |a - c| by rw [abs_of_neg ha, abs_of_neg (by linarith)]; ring]
      exact le_max_left _ _
end Hyperbolicity

/-! ### 4. Rusanov (local Lax–Friedrichs) numerical flux -/

section RusanovFlux

/-- Single-state Rusanov characteristic spectral radius $|u_n| + c$ in direction $\mathbf{n}$. -/
def rusanovWaveSpeed (γ : ℝ) (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |⟪velocity U, n⟫_ℝ| + soundSpeed γ U
/-- Two-state Rusanov maximum wave speed $s_{\max}(U_L, U_R, \mathbf{n})$
(`\eqref{eq:rusanov flux}`). -/
def rusanovMaxSpeed (γ : ℝ) (UL UR : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (rusanovWaveSpeed γ UL n) (rusanovWaveSpeed γ UR n)
/-- Rusanov (local Lax–Friedrichs) numerical flux for the 2D compressible Euler equations
(`\eqref{eq:rusanov flux}`), built on `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`. -/
def eulerRusanovFlux (γ : ℝ) (UL UR : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
    (fun W ↦ normalFlux γ W n) (rusanovMaxSpeed γ UL UR n) UL UR

section
variable (γ : ℝ) (U UL UR : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2))
theorem rusanovWaveSpeed_def :
    rusanovWaveSpeed γ U n = |⟪velocity U, n⟫_ℝ| + soundSpeed γ U := rfl
theorem rusanovMaxSpeed_def :
    rusanovMaxSpeed γ UL UR n = max (rusanovWaveSpeed γ UL n) (rusanovWaveSpeed γ UR n) := rfl
theorem eulerRusanovFlux_def :
    eulerRusanovFlux γ UL UR n = NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
      (fun W ↦ normalFlux γ W n) (rusanovMaxSpeed γ UL UR n) UL UR := rfl
/-- Nonnegativity of the single-state Rusanov wave speed. -/
theorem rusanovWaveSpeed_nonneg : 0 ≤ rusanovWaveSpeed γ U n :=
  add_nonneg (abs_nonneg _) (soundSpeed_nonneg γ U)
@[simp, grind =] theorem rusanovWaveSpeed_neg :
    rusanovWaveSpeed γ U (-n) = rusanovWaveSpeed γ U n := by
  rw [rusanovWaveSpeed_def, rusanovWaveSpeed_def, inner_neg_right, abs_neg]
/-- Nonnegativity of the two-state Rusanov maximum wave speed. -/
theorem rusanovMaxSpeed_nonneg : 0 ≤ rusanovMaxSpeed γ UL UR n :=
  le_trans (rusanovWaveSpeed_nonneg γ UL n) (le_max_left _ _)
/-- Symmetry of the two-state Rusanov maximum wave speed. -/
theorem rusanovMaxSpeed_comm :
    rusanovMaxSpeed γ UL UR n = rusanovMaxSpeed γ UR UL n := max_comm _ _
@[simp, grind =] theorem rusanovMaxSpeed_neg :
    rusanovMaxSpeed γ UL UR (-n) = rusanovMaxSpeed γ UL UR n := by
  rw [rusanovMaxSpeed_def, rusanovMaxSpeed_def, rusanovWaveSpeed_neg, rusanovWaveSpeed_neg]
/-- Invariance of the two-state Rusanov maximum wave speed under state swap and normal negation. -/
theorem rusanovMaxSpeed_swap_neg :
    rusanovMaxSpeed γ UR UL (-n) = rusanovMaxSpeed γ UL UR n := by
  rw [rusanovMaxSpeed_neg, rusanovMaxSpeed_comm]
/-- Consistency of the 2D Euler Rusanov numerical flux (`\eqref{eq:constistencyDG}`):
$\hat{\mathcal{F}}(U, U) \cdot \mathbf{n} = \mathcal{F}(U) \cdot \mathbf{n}$. -/
@[simp, grind =] theorem eulerRusanovFlux_consistent :
    eulerRusanovFlux γ U U n = normalFlux γ U n :=
  NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_self _ _ _
/-- Paper form of the Rusanov numerical flux (`\eqref{eq:rusanov flux}`):
$\frac{1}{2}(\mathcal{F}(U_R)\cdot\mathbf{n} + \mathcal{F}(U_L)\cdot\mathbf{n}) -
\frac{1}{2} s_{\max} (U_R - U_L)$. -/
theorem eulerRusanovFlux_eq_paper :
    eulerRusanovFlux γ UL UR n =
      (1 / 2 : ℝ) • (normalFlux γ UR n + normalFlux γ UL n) -
        (1 / 2 * rusanovMaxSpeed γ UL UR n) • (UR - UL) := by
  rw [eulerRusanovFlux_def, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]
  ext i; simp; ring
/-- Interface conservation under state swap and normal reversal:
$\hat{\mathcal{F}}(U_R, U_L) \cdot (-\mathbf{n}) = -\hat{\mathcal{F}}(U_L, U_R) \cdot \mathbf{n}$.
-/
theorem eulerRusanovFlux_reverse :
    eulerRusanovFlux γ UR UL (-n) = -eulerRusanovFlux γ UL UR n := by
  rw [eulerRusanovFlux_eq_paper, eulerRusanovFlux_eq_paper, normalFlux_neg, normalFlux_neg,
    rusanovMaxSpeed_swap_neg]
  ext i; simp; ring
end
end RusanovFlux

/-! ### 5. Reflecting slip-wall ghost state and curvature-corrected Berger flux -/

section WallBoundaryFluxes

/-- Classical reflecting slip-wall ghost state (Section 4.1, lines 473–476): preserves $\rho$ and
$\rho E$ while reflecting momentum across the hyperplane orthogonal to $\mathbf{n}$ via
$\mathbf{m}_{\mathrm{refl}} = \mathbf{m} - 2 \langle \mathbf{m}, \mathbf{n} \rangle \mathbf{n}$. -/
def reflectState (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  let m := momentum U
  let mRefl := m - (2 * ⟪m, n⟫_ℝ) • n
  ![U 0, mRefl 0, mRefl 1, U 3]

section
variable (U : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2))
theorem reflectState_def :
    reflectState U n =
      let m := momentum U; let mRefl := m - (2 * ⟪m, n⟫_ℝ) • n
      ![U 0, mRefl 0, mRefl 1, U 3] := rfl
@[simp, grind =] theorem reflectState_zero : reflectState U n 0 = U 0 := rfl
@[simp, grind =] theorem reflectState_three : reflectState U n 3 = U 3 := rfl
@[simp, grind =] theorem density_reflectState : density (reflectState U n) = density U := rfl
private lemma reflectState_one_eq :
    reflectState U n 1 = U 1 - 2 * (U 1 * n 0 + U 2 * n 1) * n 0 := by
  simp [reflectState_def, inner_eq_sum_two]
private lemma reflectState_two_eq :
    reflectState U n 2 = U 2 - 2 * (U 1 * n 0 + U 2 * n 1) * n 1 := by
  simp [reflectState_def, inner_eq_sum_two]
end

section
variable {γ : ℝ} {U : Fin 4 → ℝ} {n τ : EuclideanSpace ℝ (Fin 2)}

/-- Reflecting twice across a unit normal $\mathbf{n}$ recovers the original state $U$. -/
theorem reflectState_involutive (hn : ‖n‖ = 1) : reflectState (reflectState U n) n = U := by
  have hn' := sq_add_sq_eq_one_of_norm_eq_one hn
  ext i; match i with
  | 0 => rfl
  | 1 => rw [reflectState_one_eq, reflectState_one_eq, reflectState_two_eq]
         linear_combination 4 * (U 1 * n 0 + U 2 * n 1) * n 0 * hn'
  | 2 => rw [reflectState_two_eq, reflectState_one_eq, reflectState_two_eq]
         linear_combination 4 * (U 1 * n 0 + U 2 * n 1) * n 1 * hn'
  | 3 => rfl
/-- Reflecting momentum across a unit normal preserves kinetic energy density. -/
theorem kineticEnergy_reflectState (hn : ‖n‖ = 1) :
    kineticEnergy (reflectState U n) = kineticEnergy U := by
  have hn' := sq_add_sq_eq_one_of_norm_eq_one hn
  rw [kineticEnergy_def, kineticEnergy_def, reflectState_zero, reflectState_one_eq,
    reflectState_two_eq]
  congr 1; linear_combination 4 * (U 1 * n 0 + U 2 * n 1) ^ 2 * hn'
/-- Reflecting across a unit normal preserves ideal-gas pressure. -/
theorem pressure_reflectState (hn : ‖n‖ = 1) : pressure γ (reflectState U n) = pressure γ U := by
  rw [pressure_def, pressure_def, reflectState_three, kineticEnergy_reflectState hn]
/-- Reflecting across a unit normal preserves specific internal energy. -/
theorem internalEnergy_reflectState (hn : ‖n‖ = 1) :
    internalEnergy γ (reflectState U n) = internalEnergy γ U := by
  rw [internalEnergy_def, internalEnergy_def, pressure_reflectState hn, reflectState_zero]
/-- Reflecting across a unit normal preserves specific total enthalpy. -/
theorem totalEnthalpy_reflectState (hn : ‖n‖ = 1) :
    totalEnthalpy γ (reflectState U n) = totalEnthalpy γ U := by
  rw [totalEnthalpy_def, totalEnthalpy_def, reflectState_three, reflectState_zero,
    pressure_reflectState hn]
/-- Reflecting across a unit normal preserves thermodynamic entropy $S = p \rho^{-\gamma}$. -/
theorem entropy_reflectState (hn : ‖n‖ = 1) : entropy γ (reflectState U n) = entropy γ U := by
  rw [entropy_def, entropy_def, pressure_reflectState hn, reflectState_zero]
/-- Reflecting across a unit normal preserves acoustic speed. -/
theorem soundSpeed_reflectState (hn : ‖n‖ = 1) :
    soundSpeed γ (reflectState U n) = soundSpeed γ U := by
  rw [soundSpeed_def, soundSpeed_def, pressure_reflectState hn, reflectState_zero]
/-- Reflection across a unit normal preserves physical admissibility. -/
theorem isPhysical_reflectState_iff (hn : ‖n‖ = 1) :
    IsPhysical γ (reflectState U n) ↔ IsPhysical γ U := by
  rw [isPhysical_iff, isPhysical_iff, reflectState_zero, pressure_reflectState hn]
/-- Reflection across a unit normal reverses the normal velocity component
$\mathbf{u} \cdot \mathbf{n}$. -/
theorem inner_velocity_reflectState_normal (hn : ‖n‖ = 1) :
    ⟪velocity (reflectState U n), n⟫_ℝ = -⟪velocity U, n⟫_ℝ := by
  have hn' := sq_add_sq_eq_one_of_norm_eq_one hn
  rw [inner_velocity_eq, inner_velocity_eq, reflectState_zero, reflectState_one_eq,
    reflectState_two_eq]
  have h : (U 1 - 2 * (U 1 * n 0 + U 2 * n 1) * n 0) * n 0 +
      (U 2 - 2 * (U 1 * n 0 + U 2 * n 1) * n 1) * n 1 = -(U 1 * n 0 + U 2 * n 1) := by
    linear_combination -2 * (U 1 * n 0 + U 2 * n 1) * hn'
  calc _ = ((U 1 - 2 * (U 1 * n 0 + U 2 * n 1) * n 0) * n 0 +
          (U 2 - 2 * (U 1 * n 0 + U 2 * n 1) * n 1) * n 1) / U 0 := by ring
    _ = -(U 1 * n 0 + U 2 * n 1) / U 0 := by rw [h]
    _ = _ := by ring
/-- Reflection across $\mathbf{n}$ preserves any orthogonal tangential velocity component
$\mathbf{u} \cdot \boldsymbol{\tau}$. -/
theorem inner_velocity_reflectState_tangent (hnt : ⟪n, τ⟫_ℝ = 0) :
    ⟪velocity (reflectState U n), τ⟫_ℝ = ⟪velocity U, τ⟫_ℝ := by
  have hnt' : n 0 * τ 0 + n 1 * τ 1 = 0 := by simpa [inner_eq_sum_two] using hnt
  rw [inner_velocity_eq, inner_velocity_eq, reflectState_zero, reflectState_one_eq,
    reflectState_two_eq]
  have h : (U 1 - 2 * (U 1 * n 0 + U 2 * n 1) * n 0) * τ 0 +
      (U 2 - 2 * (U 1 * n 0 + U 2 * n 1) * n 1) * τ 1 = U 1 * τ 0 + U 2 * τ 1 := by
    linear_combination -2 * (U 1 * n 0 + U 2 * n 1) * hnt'
  calc _ = ((U 1 - 2 * (U 1 * n 0 + U 2 * n 1) * n 0) * τ 0 +
          (U 2 - 2 * (U 1 * n 0 + U 2 * n 1) * n 1) * τ 1) / U 0 := by ring
    _ = (U 1 * τ 0 + U 2 * τ 1) / U 0 := by rw [h]
    _ = _ := by ring
/-- The Rusanov numerical mass flux between $U$ and its slip-wall reflection vanishes
identically. -/
theorem eulerRusanovFlux_reflectState_mass_zero (hn : ‖n‖ = 1) :
    eulerRusanovFlux γ U (reflectState U n) n 0 = 0 := by
  have hn' := sq_add_sq_eq_one_of_norm_eq_one hn
  rw [eulerRusanovFlux_eq_paper]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, normalFlux_def,
    eulerFluxX_zero, eulerFluxY_zero, reflectState_zero, reflectState_one_eq, reflectState_two_eq]
  linear_combination -(U 1 * n 0 + U 2 * n 1) * hn'
/-- The Rusanov numerical energy flux between $U$ and its slip-wall reflection vanishes
identically. -/
theorem eulerRusanovFlux_reflectState_energy_zero (hn : ‖n‖ = 1) :
    eulerRusanovFlux γ U (reflectState U n) n 3 = 0 := by
  have hn' := sq_add_sq_eq_one_of_norm_eq_one hn
  rw [eulerRusanovFlux_eq_paper]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, normalFlux_def,
    eulerFluxX_three, eulerFluxY_three, reflectState_zero, reflectState_three,
    reflectState_one_eq, reflectState_two_eq, pressure_reflectState hn,
    sub_self, mul_zero, sub_zero]
  have hmom : n 0 * (U 1 - 2 * (U 1 * n 0 + U 2 * n 1) * n 0) +
      n 1 * (U 2 - 2 * (U 1 * n 0 + U 2 * n 1) * n 1) + (n 0 * U 1 + n 1 * U 2) = 0 := by
    linear_combination -2 * (U 1 * n 0 + U 2 * n 1) * hn'
  calc _ = 1 / 2 * ((U 3 + pressure γ U) *
          (n 0 * (U 1 - 2 * (U 1 * n 0 + U 2 * n 1) * n 0) +
           n 1 * (U 2 - 2 * (U 1 * n 0 + U 2 * n 1) * n 1) + (n 0 * U 1 + n 1 * U 2)) / U 0) := by
          ring
    _ = 0 := by rw [hmom]; ring

private lemma mom_dot_zero_of_slip (hρ : U 0 ≠ 0) (hslip : ⟪velocity U, n⟫_ℝ = 0) :
    U 1 * n 0 + U 2 * n 1 = 0 := by
  rw [inner_velocity_eq] at hslip
  have h : (U 1 * n 0 + U 2 * n 1) / U 0 = 0 := by
    linarith [show (U 1 * n 0 + U 2 * n 1) / U 0 = U 1 / U 0 * n 0 + U 2 / U 0 * n 1 by ring]
  exact (div_eq_zero_iff.mp h).resolve_right hρ

/-- If a state satisfies the slip condition $\mathbf{u} \cdot \mathbf{n} = 0$ with $\rho \neq 0$,
then `reflectState U n = U`. -/
theorem reflectState_eq_self_of_slip (hρ : U 0 ≠ 0) (hslip : ⟪velocity U, n⟫_ℝ = 0) :
    reflectState U n = U := by
  have hm := mom_dot_zero_of_slip hρ hslip
  ext i; fin_cases i <;> simp [reflectState_one_eq, reflectState_two_eq, hm]

/-- On any slip-wall state ($\mathbf{u} \cdot \mathbf{n} = 0$, $\rho \neq 0$), the physical normal
Euler flux reduces to pure normal pressure $(0, p n_0, p n_1, 0)$. -/
theorem normalFlux_eq_pressure_of_slip (hρ : U 0 ≠ 0) (hslip : ⟪velocity U, n⟫_ℝ = 0) :
    normalFlux γ U n = ![0, pressure γ U * n 0, pressure γ U * n 1, 0] := by
  have hm := mom_dot_zero_of_slip hρ hslip
  ext i; match i with
  | 0 => change n 0 * U 1 + n 1 * U 2 = 0; linear_combination hm
  | 1 => change n 0 * (U 1 * U 1 / U 0 + pressure γ U) + n 1 * (U 2 * U 1 / U 0) =
           pressure γ U * n 0; field_simp [hρ]; linear_combination U 1 * hm
  | 2 => change n 0 * (U 1 * U 2 / U 0) + n 1 * (U 2 * U 2 / U 0 + pressure γ U) =
           pressure γ U * n 1; field_simp [hρ]; linear_combination U 2 * hm
  | 3 => change n 0 * ((U 3 + pressure γ U) * U 1 / U 0) +
           n 1 * ((U 3 + pressure γ U) * U 2 / U 0) = 0
         field_simp [hρ]; linear_combination (U 3 + pressure γ U) * hm
end

/-- Curvature-corrected shock-limiter wall flux $\mathcal{F}^{bc}_{\tilde{n}}$
(`\eqref{eq:BergerFlux}`, Section 5.3.2, lines 1011–1022) on a discretized boundary normal
$\tilde{\mathbf{n}}$ relative to the real curved boundary frame $(\mathbf{n}, \boldsymbol{\tau})$.
-/
def bergerFlux (γ : ℝ) (U : Fin 4 → ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ :=
  fun _ τ nTilde ↦
    let uτ := ⟪velocity U, τ⟫_ℝ; let c := ⟪nTilde, τ⟫_ℝ * U 0 * uτ
    ![c, ⟪nTilde, τ⟫_ℝ * U 0 * velocity U 0 * uτ + pressure γ U * nTilde 0,
      ⟪nTilde, τ⟫_ℝ * U 0 * velocity U 1 * uτ + pressure γ U * nTilde 1, c * totalEnthalpy γ U]

theorem bergerFlux_def (γ : ℝ) (U : Fin 4 → ℝ) (n τ nTilde : EuclideanSpace ℝ (Fin 2)) :
    bergerFlux γ U n τ nTilde =
      let uτ := ⟪velocity U, τ⟫_ℝ
      ![⟪nTilde, τ⟫_ℝ * U 0 * uτ,
        ⟪nTilde, τ⟫_ℝ * U 0 * velocity U 0 * uτ + pressure γ U * nTilde 0,
        ⟪nTilde, τ⟫_ℝ * U 0 * velocity U 1 * uτ + pressure γ U * nTilde 1,
        ⟪nTilde, τ⟫_ℝ * U 0 * uτ * totalEnthalpy γ U] := rfl

/-- Exact identity for the curvature-corrected shock-limiter wall flux (`\eqref{eq:BergerFlux}`):
for any orthonormal frame $(\mathbf{n}, \boldsymbol{\tau})$, any discretized face normal
$\tilde{\mathbf{n}}$, and any slip state $U$ ($\rho \neq 0$, $\mathbf{u} \cdot \mathbf{n} = 0$),
the physical flux $\mathcal{F}(U) \cdot \tilde{\mathbf{n}}$ coincides with
`bergerFlux γ U n τ nTilde`. -/
theorem normalFlux_eq_bergerFlux_of_slip {γ : ℝ} {U : Fin 4 → ℝ}
    {n τ nTilde : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (hnt : ⟪n, τ⟫_ℝ = 0)
    (hρ : U 0 ≠ 0) (hslip : ⟪velocity U, n⟫_ℝ = 0) :
    normalFlux γ U nTilde = bergerFlux γ U n τ nTilde := by
  have hun : ⟪velocity U, nTilde⟫_ℝ = ⟪nTilde, τ⟫_ℝ * ⟪velocity U, τ⟫_ℝ := by
    conv_lhs => rw [inner_orthonormal_decomp hn hτ hnt nTilde]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hslip, mul_zero, zero_add]
  have hmn : nTilde 0 * U 1 + nTilde 1 * U 2 = ⟪nTilde, τ⟫_ℝ * U 0 * ⟪velocity U, τ⟫_ℝ := by
    have h1 := congr_arg (· * U 0)
      ((show (nTilde 0 * U 1 + nTilde 1 * U 2) / U 0 = ⟪velocity U, nTilde⟫_ℝ by
        rw [inner_velocity_eq]; ring).trans hun)
    rw [div_mul_cancel₀ _ hρ] at h1; linarith
  ext i; match i with
  | 0 => exact hmn
  | 1 => change nTilde 0 * (U 1 * U 1 / U 0 + pressure γ U) + nTilde 1 * (U 2 * U 1 / U 0) =
           ⟪nTilde, τ⟫_ℝ * U 0 * (U 1 / U 0) * ⟪velocity U, τ⟫_ℝ + pressure γ U * nTilde 0
         rw [show nTilde 0 * (U 1 * U 1 / U 0 + pressure γ U) + nTilde 1 * (U 2 * U 1 / U 0) =
           (nTilde 0 * U 1 + nTilde 1 * U 2) * (U 1 / U 0) + pressure γ U * nTilde 0 by ring, hmn]
         ring
  | 2 => change nTilde 0 * (U 1 * U 2 / U 0) + nTilde 1 * (U 2 * U 2 / U 0 + pressure γ U) =
           ⟪nTilde, τ⟫_ℝ * U 0 * (U 2 / U 0) * ⟪velocity U, τ⟫_ℝ + pressure γ U * nTilde 1
         rw [show nTilde 0 * (U 1 * U 2 / U 0) + nTilde 1 * (U 2 * U 2 / U 0 + pressure γ U) =
           (nTilde 0 * U 1 + nTilde 1 * U 2) * (U 2 / U 0) + pressure γ U * nTilde 1 by ring, hmn]
         ring
  | 3 => change nTilde 0 * ((U 3 + pressure γ U) * U 1 / U 0) +
           nTilde 1 * ((U 3 + pressure γ U) * U 2 / U 0) =
           ⟪nTilde, τ⟫_ℝ * U 0 * ⟪velocity U, τ⟫_ℝ * ((U 3 + pressure γ U) / U 0)
         rw [show nTilde 0 * ((U 3 + pressure γ U) * U 1 / U 0) +
           nTilde 1 * ((U 3 + pressure γ U) * U 2 / U 0) =
           (nTilde 0 * U 1 + nTilde 1 * U 2) * ((U 3 + pressure γ U) / U 0) by ring, hmn]

/-- When the discretized face normal coincides with the real boundary normal ($\tilde{\mathbf{n}} =
\mathbf{n} \perp \boldsymbol{\tau}$), `bergerFlux` reduces to the pure normal pressure flux
$(0, p n_0, p n_1, 0)$. -/
theorem bergerFlux_self_normal {γ : ℝ} {U : Fin 4 → ℝ} {n τ : EuclideanSpace ℝ (Fin 2)}
    (hnt : ⟪n, τ⟫_ℝ = 0) :
    bergerFlux γ U n τ n = ![0, pressure γ U * n 0, pressure γ U * n 1, 0] := by
  ext i; fin_cases i <;> simp [bergerFlux_def, hnt]

end WallBoundaryFluxes

/-! ### 6. Classical 2D Euler PDE predicates and air witness -/

section ClassicalPDE

/-- Pointwise classical solution predicate for the 2D inhomogeneous compressible Euler PDE
$\partial_t U + \partial_x \mathcal{F}_x(U) + \partial_y \mathcal{F}_y(U) = S$ at $(t, x)$
(`\eqref{eq:euler0}`, `\eqref{eq:euler1}`). -/
def SatisfiesEuler2DAt (γ : ℝ) (U S : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ U τ x) t ∧
  DifferentiableAt ℝ (fun y ↦ eulerFluxX γ (U t y)) x ∧
  DifferentiableAt ℝ (fun y ↦ eulerFluxY γ (U t y)) x ∧
  deriv (fun τ ↦ U τ x) t +
    fderiv ℝ (fun y ↦ eulerFluxX γ (U t y)) x (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ eulerFluxY γ (U t y)) x (EuclideanSpace.single 1 1) = S t x

/-- Pointwise classical solution predicate for the steady 2D compressible Euler PDE
$\partial_x \mathcal{F}_x(U) + \partial_y \mathcal{F}_y(U) = S$ at $x$. -/
def SatisfiesSteadyEuler2DAt (γ : ℝ) (U S : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  DifferentiableAt ℝ (fun y ↦ eulerFluxX γ (U y)) x ∧
  DifferentiableAt ℝ (fun y ↦ eulerFluxY γ (U y)) x ∧
  fderiv ℝ (fun y ↦ eulerFluxX γ (U y)) x (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ eulerFluxY γ (U y)) x (EuclideanSpace.single 1 1) = S x

@[simp, grind =] theorem satisfiesEuler2DAt_iff (γ : ℝ)
    (U S : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesEuler2DAt γ U S t x ↔
      DifferentiableAt ℝ (fun τ ↦ U τ x) t ∧
      DifferentiableAt ℝ (fun y ↦ eulerFluxX γ (U t y)) x ∧
      DifferentiableAt ℝ (fun y ↦ eulerFluxY γ (U t y)) x ∧
      deriv (fun τ ↦ U τ x) t +
        fderiv ℝ (fun y ↦ eulerFluxX γ (U t y)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ eulerFluxY γ (U t y)) x (EuclideanSpace.single 1 1) = S t x := Iff.rfl

@[simp, grind =] theorem satisfiesSteadyEuler2DAt_iff (γ : ℝ)
    (U S : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesSteadyEuler2DAt γ U S x ↔
      DifferentiableAt ℝ (fun y ↦ eulerFluxX γ (U y)) x ∧
      DifferentiableAt ℝ (fun y ↦ eulerFluxY γ (U y)) x ∧
      fderiv ℝ (fun y ↦ eulerFluxX γ (U y)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ eulerFluxY γ (U y)) x (EuclideanSpace.single 1 1) = S x := Iff.rfl

/-- A time-independent field satisfies the steady 2D Euler PDE at $x$ iff its constant-in-time
extension satisfies the unsteady 2D Euler PDE at every $(t, x)$. -/
theorem satisfiesSteadyEuler2DAt_iff_forall_time {γ : ℝ}
    {U S : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    SatisfiesSteadyEuler2DAt γ U S x ↔
      ∀ t : ℝ, SatisfiesEuler2DAt γ (fun _ y ↦ U y) (fun _ y ↦ S y) t x := by
  constructor
  · rintro ⟨hfx, hfy, heq⟩ t
    refine ⟨differentiableAt_const _, hfx, hfy, ?_⟩; rw [deriv_const, zero_add]; exact heq
  · intro h; rcases h 0 with ⟨_, hfx, hfy, heq⟩; rw [deriv_const, zero_add] at heq
    exact ⟨hfx, hfy, heq⟩

/-- Every spatially constant state satisfies the homogeneous steady 2D Euler PDE everywhere. -/
theorem satisfiesSteadyEuler2DAt_const (γ : ℝ) (U₀ : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    SatisfiesSteadyEuler2DAt γ (fun _ ↦ U₀) (fun _ ↦ 0) x := by
  refine ⟨differentiableAt_const _, differentiableAt_const _, ?_⟩; simp

/-- Intended-domain air witness ($\gamma = 7/5$, $\rho = 7/5$, $\mathbf{u} = (2, 1)$, $p = 1$),
with exact acoustic speed $c = 1$. -/
def airWitnessState : Fin 4 → ℝ := primToCons (7 / 5) ![7 / 5, 2, 1, 1]
theorem airWitnessState_def : airWitnessState = primToCons (7 / 5) ![7 / 5, 2, 1, 1] := rfl
/-- Non-vacuity witness: `airWitnessState` is physically admissible for air ($\gamma = 7/5$). -/
theorem airWitnessState_isPhysical : IsPhysical (7 / 5) airWitnessState := by
  rw [airWitnessState_def, isPhysical_primToCons_iff]; norm_num
/-- Non-tautology witness: a zero-pressure state is not physically admissible. -/
theorem not_isPhysical_zero_pressure :
    ¬ IsPhysical (7 / 5) (primToCons (7 / 5) ![7 / 5, 2, 1, 0]) := by
  rw [isPhysical_primToCons_iff]; norm_num
/-- Exact acoustic speed $c = 1$ of `airWitnessState`. -/
theorem airWitnessState_soundSpeed : soundSpeed (7 / 5) airWitnessState = 1 := by
  rw [soundSpeed_def, airWitnessState_def,
    pressure_primToCons (by norm_num) (by norm_num), primToCons_zero]; norm_num
/-- Exact characteristic eigenvalues $(1, 2, 2, 3)$ of `airWitnessState` along $\mathbf{e}_x$. -/
theorem airWitnessState_eigenvalues :
    eulerEigenvalues (7 / 5) airWitnessState (EuclideanSpace.single 0 1) = ![1, 2, 2, 3] := by
  have hv : velocity airWitnessState = WithLp.toLp 2 ![2, 1] :=
    velocity_primToCons (γ := 7 / 5) (V := ![7 / 5, 2, 1, 1]) (by norm_num)
  have hun : ⟪velocity airWitnessState, EuclideanSpace.single 0 1⟫_ℝ = 2 := by
    rw [hv, inner_eq_sum_two]; simp
  ext i; fin_cases i <;> simp [hun, airWitnessState_soundSpeed] <;> norm_num
/-- Reflecting slip-wall Rusanov mass and energy fluxes vanish on `airWitnessState` along
$\mathbf{e}_x$, while the reflected state remains physically admissible. -/
theorem airWitnessState_rusanov_reflect_zero :
    let ex : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    IsPhysical (7 / 5) (reflectState airWitnessState ex) ∧
    eulerRusanovFlux (7 / 5) airWitnessState (reflectState airWitnessState ex) ex 0 = 0 ∧
    eulerRusanovFlux (7 / 5) airWitnessState (reflectState airWitnessState ex) ex 3 = 0 := by
  have hn : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  exact ⟨(isPhysical_reflectState_iff hn).mpr airWitnessState_isPhysical,
    eulerRusanovFlux_reflectState_mass_zero hn,
    eulerRusanovFlux_reflectState_energy_zero hn⟩

end ClassicalPDE

end Papers.arxiv_2312_07170
