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

public import Papers.arxiv_2308_10357.Extensions2D
public import Papers.arxiv_2308_10357.EulerBridge2D
public import Papers.arxiv_2308_10357.ResidualViscosity2D
public import Papers.arxiv_2308_10357.BoundaryExtensions2D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Numerical Benchmark Formulations and Exact Solutions (`arXiv:2308.10357v1`, §6.2)

Formalization of the 2D numerical benchmarks, domain and boundary-condition specifications,
symmetry reductions, positivity properties, entropy residual extensions, and exact traveling/steady
Euler PDE solutions from Section 6 of Xianyi Zeng, *An Explicit Fourth-Order Hybrid-Variable
Method for Euler Equations with A Residual-Consistent Viscosity* (`arXiv:2308.10357v1`), proved
under standard Lean axioms.

## Main declarations

* 2D KPP scalar problem (`eq:num_2d_kpp_eqn`, `eq:num_2d_kpp_ic`, `section_num.tex:155-156`):
  `kppFlux`, `kppEntropy`, `kppCharVel`, `kppInitial2D`, `kppDomain2D`, `kppDirichletBoundary2D`,
  `kppInitial2D_eq_dirichlet_on_boundary`,
  `kppSemiCellEntropyResidual2D_eq_semiCellEntropyResidual2D`.
* 2D traveling isentropic vortex (`eq:num_2d_vortex_ic`): `vortexExact2D`, `vortexExact2D_pos`,
  `specificEntropy2D_vortexExact2D`, `vortexExact2D_periodic_ten`,
  `vortexExact2D_is_euler_solution`.
* 2D steady Taylor–Green vortex with volumetric heat source and source-term entropy residual
  (`eq:num_2d_tg_eqn`, `eq:num_2d_tg_sol`, `section_num.tex:226`): `taylorGreenHeatSource`,
  `taylorGreen_is_steady_euler_solution`, `taylorGreenSourceVec`, `specificEntropy2DGrad`,
  `hasFDerivAt_specificEntropy2D`, `taylorGreenEntropySourceTerm`,
  `taylorGreenCellEntropyResidual2D`, `taylorGreen_steady_entropy_balance`.
* 2D shock-bubble interaction setup, domains, wall/inflow/outflow BCs, and half-domain symmetry
  reduction (`fg:num_2d_sb_setup`, `section_num.tex:240-265`): `shockBubbleInitial2D`,
  `shockBubbleFullDomain2D`, `shockBubbleHalfDomain2D`, `shockBubbleInflowState2D`,
  `IsShockBubbleFullBC`, `IsShockBubbleHalfBC`, `isShockBubbleHalfBC_of_full_symm`,
  `isShockBubbleBC_initial_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10357

/-! ### 2D Scalar KPP Problem -/

section Kpp2D

/-- Non-convex 2D scalar KPP flux vector `f(w) = [sin w, cos w]^T` (`eq:num_2d_kpp_eqn`). -/
noncomputable def kppFlux (w : ℝ) : Fin 2 → ℝ := ![Real.sin w, Real.cos w]

theorem kppFlux_def (w : ℝ) : kppFlux w = ![Real.sin w, Real.cos w] := by rfl
@[simp] theorem kppFlux_zero (w : ℝ) : kppFlux w 0 = Real.sin w := by rfl
@[simp] theorem kppFlux_one (w : ℝ) : kppFlux w 1 = Real.cos w := by rfl

/-- Scalar entropy `s(w) = w² / 2` used for artificial viscosity in the KPP problem. -/
noncomputable def kppEntropy (w : ℝ) : ℝ := w ^ 2 / 2

theorem kppEntropy_def (w : ℝ) : kppEntropy w = w ^ 2 / 2 := by rfl
@[simp] theorem kppEntropy_apply (w : ℝ) : kppEntropy w = w ^ 2 / 2 := by rfl

/-- Characteristic velocity `v(w) = [cos w, -sin w]^T` of the KPP conservation law. -/
noncomputable def kppCharVel (w : ℝ) : Fin 2 → ℝ := ![Real.cos w, -Real.sin w]

theorem kppCharVel_def (w : ℝ) : kppCharVel w = ![Real.cos w, -Real.sin w] := by rfl
@[simp] theorem kppCharVel_zero (w : ℝ) : kppCharVel w 0 = Real.cos w := by rfl
@[simp] theorem kppCharVel_one (w : ℝ) : kppCharVel w 1 = -Real.sin w := by rfl

/-- Initial condition `w(x, y, 0)` for the KPP problem (`eq:num_2d_kpp_ic`): `7 π / 2` inside
the unit disk `√(x² + y²) ≤ 1` and `π / 4` outside. -/
noncomputable def kppInitial2D (x y : ℝ) : ℝ :=
  if Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 then 7 * Real.pi / 2 else Real.pi / 4

theorem kppInitial2D_def (x y : ℝ) :
    kppInitial2D x y =
      if Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 then 7 * Real.pi / 2 else Real.pi / 4 := by rfl

@[simp]
theorem kppInitial2D_apply (x y : ℝ) :
    kppInitial2D x y =
      if Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 then 7 * Real.pi / 2 else Real.pi / 4 := by rfl

/-- Exact flux derivative `HasDerivAt kppFlux (kppCharVel w) w` for the KPP flux. -/
theorem hasDerivAt_kppFlux (w : ℝ) : HasDerivAt kppFlux (kppCharVel w) w := by
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · simpa [kppFlux_def, kppCharVel_def] using Real.hasDerivAt_sin w
  · simpa [kppFlux_def, kppCharVel_def] using Real.hasDerivAt_cos w

/-- Verification that `kppCharVel w = [deriv sin w, deriv cos w]^T`. -/
theorem kppCharVel_eq_deriv_flux (w : ℝ) :
    kppCharVel w = ![deriv Real.sin w, deriv Real.cos w] := by
  rw [(Real.hasDerivAt_sin w).deriv, (Real.hasDerivAt_cos w).deriv]; rfl

/-- Exact derivative `s'(w) = w` of the KPP quadratic entropy `kppEntropy`. -/
theorem hasDerivAt_kppEntropy (w : ℝ) : HasDerivAt kppEntropy w w := by
  have h : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) w w := by
    convert (hasDerivAt_pow 2 w).div_const 2 using 1; ring
  exact h

/-- Computational rectangular domain `[-2, 2] × [-2.5, 1.5]` for the 2D KPP problem
(`eq:num_2d_kpp_eqn`). -/
noncomputable def kppDomain2D : Set (ℝ × ℝ) :=
  Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-(5 / 2 : ℝ)) (3 / 2 : ℝ)

theorem kppDomain2D_def :
    kppDomain2D = Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-(5 / 2 : ℝ)) (3 / 2 : ℝ) := by rfl

/-- Constant Dirichlet boundary condition `w = π / 4` enforced on `∂Ω` (`section_num.tex:155`). -/
noncomputable def kppDirichletBoundary2D (_p : ℝ × ℝ) : ℝ := Real.pi / 4

theorem kppDirichletBoundary2D_def (p : ℝ × ℝ) :
    kppDirichletBoundary2D p = Real.pi / 4 := by rfl

@[simp]
theorem kppDirichletBoundary2D_apply (p : ℝ × ℝ) :
    kppDirichletBoundary2D p = Real.pi / 4 := by rfl

/-- Compatibility of `kppInitial2D` with `kppDirichletBoundary2D = π / 4` along every boundary
edge of `kppDomain2D = [-2, 2] × [-2.5, 1.5]` (`√(x² + y²) ≥ 1.5 > 1`). -/
theorem kppInitial2D_eq_dirichlet_on_boundary {x y : ℝ}
    (hbdy : x = -2 ∨ x = 2 ∨ y = -(5 / 2 : ℝ) ∨ y = (3 / 2 : ℝ)) :
    kppInitial2D x y = kppDirichletBoundary2D (x, y) := by
  have hsq : 1 < x ^ 2 + y ^ 2 := by
    rcases hbdy with rfl | rfl | rfl | rfl
    · nlinarith [sq_nonneg y]
    · nlinarith [sq_nonneg y]
    · nlinarith [sq_nonneg x]
    · nlinarith [sq_nonneg x]
  have hgt : 1 < Real.sqrt (x ^ 2 + y ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  rw [kppInitial2D_apply, kppDirichletBoundary2D_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]

/-- Semi-discrete cellular entropy residual for the 2D KPP problem (`section_num.tex:156`) with
`s(w) = w² / 2`, characteristic velocity `v(w) = [cos w, -sin w]^T`, and unit density `ρ̄ ≡ 1`. -/
noncomputable def kppSemiCellEntropyResidual2D (hx hy dsCellDt wCell w00 w10 w01 w11 : ℝ) : ℝ :=
  dsCellDt +
    kppCharVel wCell 0 * ((kppEntropy w10 + kppEntropy w11 - kppEntropy w00 - kppEntropy w01) /
      (2 * hx)) +
    kppCharVel wCell 1 * ((kppEntropy w01 + kppEntropy w11 - kppEntropy w00 - kppEntropy w10) /
      (2 * hy))

theorem kppSemiCellEntropyResidual2D_def (hx hy dsCellDt wCell w00 w10 w01 w11 : ℝ) :
    kppSemiCellEntropyResidual2D hx hy dsCellDt wCell w00 w10 w01 w11 =
      dsCellDt +
        kppCharVel wCell 0 * ((kppEntropy w10 + kppEntropy w11 - kppEntropy w00 -
          kppEntropy w01) / (2 * hx)) +
        kppCharVel wCell 1 * ((kppEntropy w01 + kppEntropy w11 - kppEntropy w00 -
          kppEntropy w10) / (2 * hy)) := by rfl

/-- Exact bridge aligning `kppSemiCellEntropyResidual2D` with `semiCellEntropyResidual2D` using
`WCell = eulerState2D 1 (cos wCell) (-sin wCell) 0` and unit-density entropy corner states
(`section_num.tex:156`, for any `γ ≠ 1`). -/
theorem kppSemiCellEntropyResidual2D_eq_semiCellEntropyResidual2D
    {γ : ℝ} (hγ : γ ≠ 1) (hx hy dsCellDt wCell w00 w10 w01 w11 : ℝ) :
    kppSemiCellEntropyResidual2D hx hy dsCellDt wCell w00 w10 w01 w11 =
      semiCellEntropyResidual2D γ hx hy dsCellDt
        (eulerState2D 1 (kppCharVel wCell 0) (kppCharVel wCell 1) 0)
        (eulerState2D 1 0 0 (kppEntropy w00 / (γ - 1)))
        (eulerState2D 1 0 0 (kppEntropy w10 / (γ - 1)))
        (eulerState2D 1 0 0 (kppEntropy w01 / (γ - 1)))
        (eulerState2D 1 0 0 (kppEntropy w11 / (γ - 1))) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hs : ∀ w : ℝ,
      specificEntropy2D γ (eulerState2D 1 0 0 (kppEntropy w / (γ - 1))) = kppEntropy w := by
    intro w
    simp only [specificEntropy2D_apply, pressure2D_apply, eulerState2D_zero, eulerState2D_one,
      eulerState2D_two, eulerState2D_three, Real.one_rpow, div_one]
    field_simp [hγ1]
    ring
  rw [kppSemiCellEntropyResidual2D_def, semiCellEntropyResidual2D_def, hs w00, hs w10, hs w01,
    hs w11]
  simp [velocityX2D_apply, velocityY2D_apply]

end Kpp2D

/-! ### 2D Isentropic Vortex Exact Solution -/

section IsentropicVortex2D

/-- Radial thermodynamic factor `1 - (ε² / 8) ((γ - 1) / (γ π²)) exp(1 - x² - y²)` for the
2D isentropic vortex (`eq:num_2d_vortex_ic`). -/
noncomputable def vortexRadialFactor (γ ε x y : ℝ) : ℝ :=
  1 - (ε ^ 2 / 8) * ((γ - 1) / (γ * Real.pi ^ 2)) * Real.exp (1 - x ^ 2 - y ^ 2)

theorem vortexRadialFactor_def (γ ε x y : ℝ) :
    vortexRadialFactor γ ε x y =
      1 - (ε ^ 2 / 8) * ((γ - 1) / (γ * Real.pi ^ 2)) * Real.exp (1 - x ^ 2 - y ^ 2) := by rfl

@[simp]
theorem vortexRadialFactor_apply (γ ε x y : ℝ) :
    vortexRadialFactor γ ε x y =
      1 - (ε ^ 2 / 8) * ((γ - 1) / (γ * Real.pi ^ 2)) * Real.exp (1 - x ^ 2 - y ^ 2) := by rfl

/-- Isentropic vortex density profile `ρ = f^{1/(γ - 1)}` (`eq:num_2d_vortex_ic`). -/
noncomputable def vortexDensity (γ ε x y : ℝ) : ℝ :=
  (vortexRadialFactor γ ε x y) ^ (1 / (γ - 1))

theorem vortexDensity_def (γ ε x y : ℝ) :
    vortexDensity γ ε x y = (vortexRadialFactor γ ε x y) ^ (1 / (γ - 1)) := by rfl

@[simp]
theorem vortexDensity_apply (γ ε x y : ℝ) :
    vortexDensity γ ε x y = (vortexRadialFactor γ ε x y) ^ (1 / (γ - 1)) := by rfl

/-- Isentropic vortex `x`-velocity `v₁ = 1 - (ε y / (2 π)) exp((1 - x² - y²) / 2)`
(`eq:num_2d_vortex_ic`). -/
noncomputable def vortexVelX (ε x y : ℝ) : ℝ :=
  1 - (ε * y / (2 * Real.pi)) * Real.exp ((1 - x ^ 2 - y ^ 2) / 2)

theorem vortexVelX_def (ε x y : ℝ) :
    vortexVelX ε x y = 1 - (ε * y / (2 * Real.pi)) * Real.exp ((1 - x ^ 2 - y ^ 2) / 2) := by rfl

@[simp]
theorem vortexVelX_apply (ε x y : ℝ) :
    vortexVelX ε x y = 1 - (ε * y / (2 * Real.pi)) * Real.exp ((1 - x ^ 2 - y ^ 2) / 2) := by rfl

/-- Isentropic vortex `y`-velocity `v₂ = 1 + (ε x / (2 π)) exp((1 - x² - y²) / 2)`
(`eq:num_2d_vortex_ic`). -/
noncomputable def vortexVelY (ε x y : ℝ) : ℝ :=
  1 + (ε * x / (2 * Real.pi)) * Real.exp ((1 - x ^ 2 - y ^ 2) / 2)

theorem vortexVelY_def (ε x y : ℝ) :
    vortexVelY ε x y = 1 + (ε * x / (2 * Real.pi)) * Real.exp ((1 - x ^ 2 - y ^ 2) / 2) := by rfl

@[simp]
theorem vortexVelY_apply (ε x y : ℝ) :
    vortexVelY ε x y = 1 + (ε * x / (2 * Real.pi)) * Real.exp ((1 - x ^ 2 - y ^ 2) / 2) := by rfl

/-- Isentropic vortex pressure profile `p = f^{γ/(γ - 1)}` (`eq:num_2d_vortex_ic`). -/
noncomputable def vortexPressure (γ ε x y : ℝ) : ℝ :=
  (vortexRadialFactor γ ε x y) ^ (γ / (γ - 1))

theorem vortexPressure_def (γ ε x y : ℝ) :
    vortexPressure γ ε x y = (vortexRadialFactor γ ε x y) ^ (γ / (γ - 1)) := by rfl

@[simp]
theorem vortexPressure_apply (γ ε x y : ℝ) :
    vortexPressure γ ε x y = (vortexRadialFactor γ ε x y) ^ (γ / (γ - 1)) := by rfl

/-- Exact traveling 2D isentropic vortex conservative state `W(x, y, t)` evaluated at shifted
coordinates `(x - t, y - t)` corresponding to advection velocity `(1, 1)`
(`eq:num_2d_vortex_ic`). -/
noncomputable def vortexExact2D (γ ε x y t : ℝ) : Fin 4 → ℝ :=
  let X := x - t
  let Y := y - t
  eulerStateFromPrim2D γ (vortexDensity γ ε X Y) (vortexVelX ε X Y) (vortexVelY ε X Y)
    (vortexPressure γ ε X Y)

theorem vortexExact2D_def (γ ε x y t : ℝ) :
    vortexExact2D γ ε x y t =
      let X := x - t
      let Y := y - t
      eulerStateFromPrim2D γ (vortexDensity γ ε X Y) (vortexVelX ε X Y) (vortexVelY ε X Y)
        (vortexPressure γ ε X Y) := by rfl

/-- Strict positivity `0 < vortexRadialFactor (7 / 5) 5 x y` everywhere on `ℝ²` for the
benchmark parameters `γ = 7 / 5` and `ε = 5`. -/
theorem vortexRadialFactor_pos (x y : ℝ) : 0 < vortexRadialFactor (7 / 5) 5 x y := by
  rw [vortexRadialFactor_apply]
  have hexp_le : Real.exp (1 - x ^ 2 - y ^ 2) ≤ 3 :=
    (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x, sq_nonneg y])).trans
      (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hcoef : (5 ^ 2 / 8 : ℝ) * ((7 / 5 - 1) / (7 / 5 * Real.pi ^ 2)) =
      25 / (28 * Real.pi ^ 2) := by
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi0]; ring
  rw [hcoef]
  have h1 : 25 / (28 * Real.pi ^ 2) * Real.exp (1 - x ^ 2 - y ^ 2) ≤
      25 / (28 * Real.pi ^ 2) * 3 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hdiv : 25 / (28 * Real.pi ^ 2) < 25 / (28 * 9 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  linarith

/-- Strict positivity of `vortexDensity` whenever `vortexRadialFactor > 0`. -/
theorem vortexDensity_pos {γ ε x y : ℝ} (hf : 0 < vortexRadialFactor γ ε x y) :
    0 < vortexDensity γ ε x y := by
  rw [vortexDensity_apply]; exact Real.rpow_pos_of_pos hf _

/-- Strict positivity of `vortexPressure` whenever `vortexRadialFactor > 0`. -/
theorem vortexPressure_pos {γ ε x y : ℝ} (hf : 0 < vortexRadialFactor γ ε x y) :
    0 < vortexPressure γ ε x y := by
  rw [vortexPressure_apply]; exact Real.rpow_pos_of_pos hf _

/-- Strict positivity of density and pressure everywhere in space-time for the benchmark
isentropic vortex (`γ = 7 / 5`, `ε = 5`). -/
theorem vortexExact2D_pos (x y t : ℝ) :
    0 < density2D (vortexExact2D (7 / 5) 5 x y t) ∧
      0 < pressure2D (7 / 5) (vortexExact2D (7 / 5) 5 x y t) := by
  have hf := vortexRadialFactor_pos (x - t) (y - t)
  have hρ := vortexDensity_pos hf
  rw [vortexExact2D_def]; dsimp only
  rw [density2D_eulerStateFromPrim2D, pressure2D_eulerStateFromPrim2D (by norm_num) hρ.ne']
  exact ⟨hρ, vortexPressure_pos hf⟩

/-- Constant specific entropy `s(W) = p / ρ^γ = 1` for the isentropic vortex whenever
`γ > 1` and `vortexRadialFactor γ ε (x - t) (y - t) > 0`. -/
theorem specificEntropy2D_vortexExact2D_of_pos {γ : ℝ} (hγ : 1 < γ) {ε x y t : ℝ}
    (hf : 0 < vortexRadialFactor γ ε (x - t) (y - t)) :
    specificEntropy2D γ (vortexExact2D γ ε x y t) = 1 := by
  have hρ := vortexDensity_pos hf
  rw [specificEntropy2D_apply, vortexExact2D_def]; dsimp only
  rw [pressure2D_eulerStateFromPrim2D hγ.ne' hρ.ne', eulerStateFromPrim2D_def, eulerState2D_zero,
    vortexPressure_apply, vortexDensity_apply, ← Real.rpow_mul hf.le,
    show (1 / (γ - 1)) * γ = γ / (γ - 1) by ring, div_self (Real.rpow_pos_of_pos hf _).ne']

/-- Constant specific entropy `s(W) = 1` everywhere for the benchmark isentropic vortex
(`γ = 7 / 5`, `ε = 5`). -/
theorem specificEntropy2D_vortexExact2D (x y t : ℝ) :
    specificEntropy2D (7 / 5) (vortexExact2D (7 / 5) 5 x y t) = 1 :=
  specificEntropy2D_vortexExact2D_of_pos (by norm_num) (vortexRadialFactor_pos (x - t) (y - t))

/-- Diagonal shift identity showing that at `T = 10` on the `10`-periodic square `[-5, 5]²`,
the shifted vortex reproduces the initial condition `vortexExact2D γ ε x y 0`. -/
theorem vortexExact2D_periodic_ten (γ ε x y : ℝ) :
    vortexExact2D γ ε (x + 10) (y + 10) 10 = vortexExact2D γ ε x y 0 := by
  simp [vortexExact2D_def]

private lemma fin4_eq_iff {α : Type*} (u v : Fin 4 → α) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h0, h1, h2, h3⟩ ↦ ?_⟩
  ext i; fin_cases i <;> assumption

private lemma eulerStateFromPrim2D_eq_vec {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) (v₁ v₂ p : ℝ) :
    eulerStateFromPrim2D γ ρ v₁ v₂ p =
      ![ρ, ρ * v₁, ρ * v₂, p / (γ - 1) + (1 / 2 : ℝ) * ρ * (v₁ ^ 2 + v₂ ^ 2)] := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [eulerStateFromPrim2D_def, eulerState2D_def, fin4_eq_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, Nat.succ_eq_add_one,
    Nat.reduceAdd, true_and]
  field_simp [hγ1, hρ]

private lemma eulerFluxX2D_eulerStateFromPrim2D {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0)
    (v₁ v₂ p : ℝ) :
    eulerFluxX2D γ (eulerStateFromPrim2D γ ρ v₁ v₂ p) =
      ![ρ * v₁, ρ * v₁ ^ 2 + p, ρ * v₁ * v₂,
        ((p / (γ - 1) + (1 / 2 : ℝ) * ρ * (v₁ ^ 2 + v₂ ^ 2)) + p) * v₁] := by
  have hpres := pressure2D_eulerStateFromPrim2D hγ hρ v₁ v₂ p
  rw [eulerFluxX2D_def, hpres, eulerStateFromPrim2D_eq_vec hγ hρ, fin4_eq_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, Nat.succ_eq_add_one,
    Nat.reduceAdd, true_and]
  refine ⟨by field_simp [hρ], by field_simp [hρ], ?_⟩
  field_simp [hρ]

private lemma eulerFluxY2D_eulerStateFromPrim2D {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0)
    (v₁ v₂ p : ℝ) :
    eulerFluxY2D γ (eulerStateFromPrim2D γ ρ v₁ v₂ p) =
      ![ρ * v₂, ρ * v₁ * v₂, ρ * v₂ ^ 2 + p,
        ((p / (γ - 1) + (1 / 2 : ℝ) * ρ * (v₁ ^ 2 + v₂ ^ 2)) + p) * v₂] := by
  have hpres := pressure2D_eulerStateFromPrim2D hγ hρ v₁ v₂ p
  rw [eulerFluxY2D_def, hpres, eulerStateFromPrim2D_eq_vec hγ hρ, fin4_eq_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, Nat.succ_eq_add_one,
    Nat.reduceAdd, true_and]
  refine ⟨by field_simp [hρ], by field_simp [hρ], ?_⟩
  field_simp [hρ]

private lemma hasDerivAt_vortexLine {γ ε : ℝ} (hγ : 1 < γ) {X Y : ℝ → ℝ}
    {s₀ dX dY : ℝ} (hX : HasDerivAt X dX s₀) (hY : HasDerivAt Y dY s₀)
    (hf : 0 < vortexRadialFactor γ ε (X s₀) (Y s₀)) :
    let X₀ := X s₀; let Y₀ := Y s₀
    let E₀ := Real.exp ((1 - X₀ ^ 2 - Y₀ ^ 2) / 2)
    let k := ε / (2 * Real.pi); let c := (ε ^ 2 / 8) * ((γ - 1) / (γ * Real.pi ^ 2))
    let f₀ := vortexRadialFactor γ ε X₀ Y₀; let ρ₀ := vortexDensity γ ε X₀ Y₀
    let v₁₀ := vortexVelX ε X₀ Y₀; let v₂₀ := vortexVelY ε X₀ Y₀
    let p₀ := vortexPressure γ ε X₀ Y₀
    let g₀ := p₀ / (γ - 1) + (1 / 2 : ℝ) * ρ₀ * (v₁₀ ^ 2 + v₂₀ ^ 2)
    let dE := -(X₀ * dX + Y₀ * dY) * E₀
    let df := 2 * c * (X₀ * dX + Y₀ * dY) * E₀ ^ 2
    let dρ := (1 / (γ - 1)) * f₀ ^ (1 / (γ - 1) - 1) * df
    let dv₁ := -k * (dY * E₀ + Y₀ * dE); let dv₂ := k * (dX * E₀ + X₀ * dE)
    let dp := (γ / (γ - 1)) * ρ₀ * df
    let dg := dp / (γ - 1) + (1 / 2 : ℝ) * dρ * (v₁₀ ^ 2 + v₂₀ ^ 2) +
      ρ₀ * (v₁₀ * dv₁ + v₂₀ * dv₂)
    HasDerivAt (fun s ↦ eulerStateFromPrim2D γ (vortexDensity γ ε (X s) (Y s))
        (vortexVelX ε (X s) (Y s)) (vortexVelY ε (X s) (Y s)) (vortexPressure γ ε (X s) (Y s)))
      ![dρ, dρ * v₁₀ + ρ₀ * dv₁, dρ * v₂₀ + ρ₀ * dv₂, dg] s₀ ∧
    HasDerivAt (fun s ↦ eulerFluxX2D γ (eulerStateFromPrim2D γ (vortexDensity γ ε (X s) (Y s))
        (vortexVelX ε (X s) (Y s)) (vortexVelY ε (X s) (Y s)) (vortexPressure γ ε (X s) (Y s))))
      ![dρ * v₁₀ + ρ₀ * dv₁, dρ * v₁₀ ^ 2 + 2 * ρ₀ * v₁₀ * dv₁ + dp,
        dρ * v₁₀ * v₂₀ + ρ₀ * (dv₁ * v₂₀ + v₁₀ * dv₂),
        (dg + dp) * v₁₀ + (g₀ + p₀) * dv₁] s₀ ∧
    HasDerivAt (fun s ↦ eulerFluxY2D γ (eulerStateFromPrim2D γ (vortexDensity γ ε (X s) (Y s))
        (vortexVelX ε (X s) (Y s)) (vortexVelY ε (X s) (Y s)) (vortexPressure γ ε (X s) (Y s))))
      ![dρ * v₂₀ + ρ₀ * dv₂, dρ * v₁₀ * v₂₀ + ρ₀ * (dv₁ * v₂₀ + v₁₀ * dv₂),
        dρ * v₂₀ ^ 2 + 2 * ρ₀ * v₂₀ * dv₂ + dp,
        (dg + dp) * v₂₀ + (g₀ + p₀) * dv₂] s₀ := by
  intro X₀ Y₀ E₀ k c f₀ ρ₀ v₁₀ v₂₀ p₀ g₀ dE df dρ dv₁ dv₂ dp dg
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  let ρs : ℝ → ℝ := fun s ↦ vortexDensity γ ε (X s) (Y s)
  let v1s : ℝ → ℝ := fun s ↦ vortexVelX ε (X s) (Y s)
  let v2s : ℝ → ℝ := fun s ↦ vortexVelY ε (X s) (Y s)
  let ps : ℝ → ℝ := fun s ↦ vortexPressure γ ε (X s) (Y s)
  let gs : ℝ → ℝ := fun s ↦ ps s / (γ - 1) + (1 / 2 : ℝ) * ρs s * (v1s s ^ 2 + v2s s ^ 2)
  have hexp_arg : HasDerivAt (fun s ↦ 1 - X s ^ 2 - Y s ^ 2) (-2 * (X₀ * dX + Y₀ * dY)) s₀ :=
    (((hasDerivAt_const s₀ 1).sub (hX.fun_pow 2)).sub (hY.fun_pow 2)).congr_deriv
      (by dsimp [X₀, Y₀]; ring)
  have hE : HasDerivAt (fun s ↦ Real.exp ((1 - X s ^ 2 - Y s ^ 2) / 2)) dE s₀ :=
    ((hexp_arg.div_const 2).exp).congr_deriv (by dsimp [dE, E₀, X₀, Y₀]; ring)
  have hE2 : Real.exp (1 - X₀ ^ 2 - Y₀ ^ 2) = E₀ ^ 2 := by
    dsimp [E₀]; rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 1; ring
  have hf_deriv : HasDerivAt (fun s ↦ vortexRadialFactor γ ε (X s) (Y s)) df s₀ := by
    have hfun : (fun s ↦ vortexRadialFactor γ ε (X s) (Y s)) =
        fun s ↦ 1 - c * Real.exp (1 - X s ^ 2 - Y s ^ 2) := by
      ext s; simp [vortexRadialFactor_apply, c]
    rw [hfun]
    have hexp_full : HasDerivAt (fun s ↦ Real.exp (1 - X s ^ 2 - Y s ^ 2))
        ((-2 * (X₀ * dX + Y₀ * dY)) * E₀ ^ 2) s₀ :=
      (hexp_arg.exp).congr_deriv
        (by rw [show X s₀ = X₀ from rfl, show Y s₀ = Y₀ from rfl, hE2]; ring)
    exact ((hasDerivAt_const s₀ 1).sub (hexp_full.const_mul c)).congr_deriv (by dsimp [df]; ring)
  have hρ_deriv : HasDerivAt ρs dρ s₀ := by
    have hfun : ρs = fun s ↦ (vortexRadialFactor γ ε (X s) (Y s)) ^ (1 / (γ - 1)) := by
      ext s; dsimp only [ρs]; rw [vortexDensity_apply]
    rw [hfun]
    exact ((Real.hasDerivAt_rpow_const (p := 1 / (γ - 1)) (Or.inl hf.ne')).comp s₀
      hf_deriv).congr_deriv (by dsimp [dρ, f₀, X₀, Y₀])
  have hp_deriv : HasDerivAt ps dp s₀ := by
    have hfun : ps = fun s ↦ (vortexRadialFactor γ ε (X s) (Y s)) ^ (γ / (γ - 1)) := by
      ext s; dsimp only [ps]; rw [vortexPressure_apply]
    have hexp_id : γ / (γ - 1) - 1 = 1 / (γ - 1) := by field_simp [hγ1]; ring
    rw [hfun]
    refine ((Real.hasDerivAt_rpow_const (p := γ / (γ - 1)) (Or.inl hf.ne')).comp s₀
      hf_deriv).congr_deriv ?_
    dsimp [dp, ρ₀, f₀, X₀, Y₀]; rw [vortexDensity_apply, hexp_id]
  have hv1_deriv : HasDerivAt v1s dv₁ s₀ := by
    have hfun : v1s = fun s ↦ 1 - k * (Y s * Real.exp ((1 - X s ^ 2 - Y s ^ 2) / 2)) := by
      ext s; simp only [v1s, vortexVelX_apply, k]; ring
    rw [hfun]
    exact ((hasDerivAt_const s₀ 1).sub ((hY.mul hE).const_mul k)).congr_deriv
      (by dsimp [dv₁, X₀, Y₀, E₀]; ring)
  have hv2_deriv : HasDerivAt v2s dv₂ s₀ := by
    have hfun : v2s = fun s ↦ 1 + k * (X s * Real.exp ((1 - X s ^ 2 - Y s ^ 2) / 2)) := by
      ext s; simp only [v2s, vortexVelY_apply, k]; ring
    rw [hfun]
    exact ((hasDerivAt_const s₀ 1).add ((hX.mul hE).const_mul k)).congr_deriv
      (by dsimp [dv₂, X₀, Y₀, E₀]; ring)
  have hg_deriv : HasDerivAt gs dg s₀ := by
    have hkin : HasDerivAt (fun s ↦ v1s s ^ 2 + v2s s ^ 2) (2 * (v₁₀ * dv₁ + v₂₀ * dv₂)) s₀ :=
      (((hv1_deriv.fun_pow 2).congr_deriv (by dsimp [v₁₀, X₀, Y₀])).add
        ((hv2_deriv.fun_pow 2).congr_deriv (by dsimp [v₂₀, X₀, Y₀]))).congr_deriv (by ring)
    exact ((hp_deriv.div_const (γ - 1)).add
      ((hρ_deriv.const_mul (1 / 2 : ℝ)).mul hkin)).congr_deriv
      (by dsimp [dg, ρ₀, v₁₀, v₂₀, X₀, Y₀]; ring)
  have hev_f : ∀ᶠ s in nhds s₀, 0 < vortexRadialFactor γ ε (X s) (Y s) :=
    hf_deriv.continuousAt.eventually (lt_mem_nhds hf)
  have hW_eq : (fun s ↦ eulerStateFromPrim2D γ (ρs s) (v1s s) (v2s s) (ps s)) =ᶠ[nhds s₀]
      fun s ↦ ![ρs s, ρs s * v1s s, ρs s * v2s s, gs s] :=
    hev_f.mono fun s hs ↦ eulerStateFromPrim2D_eq_vec hγ.ne' (vortexDensity_pos hs).ne' _ _ _
  have hFx_eq : (fun s ↦ eulerFluxX2D γ (eulerStateFromPrim2D γ (ρs s) (v1s s) (v2s s) (ps s)))
      =ᶠ[nhds s₀] fun s ↦ ![ρs s * v1s s, ρs s * v1s s ^ 2 + ps s,
        ρs s * v1s s * v2s s, (gs s + ps s) * v1s s] :=
    hev_f.mono fun s hs ↦
      eulerFluxX2D_eulerStateFromPrim2D hγ.ne' (vortexDensity_pos hs).ne' _ _ _
  have hFy_eq : (fun s ↦ eulerFluxY2D γ (eulerStateFromPrim2D γ (ρs s) (v1s s) (v2s s) (ps s)))
      =ᶠ[nhds s₀] fun s ↦ ![ρs s * v2s s, ρs s * v1s s * v2s s,
        ρs s * v2s s ^ 2 + ps s, (gs s + ps s) * v2s s] :=
    hev_f.mono fun s hs ↦
      eulerFluxY2D_eulerStateFromPrim2D hγ.ne' (vortexDensity_pos hs).ne' _ _ _
  have hd_rv1 : HasDerivAt (fun s ↦ ρs s * v1s s) (dρ * v₁₀ + ρ₀ * dv₁) s₀ :=
    (hρ_deriv.mul hv1_deriv).congr_deriv (by dsimp [ρ₀, v₁₀, X₀, Y₀])
  have hd_rv2 : HasDerivAt (fun s ↦ ρs s * v2s s) (dρ * v₂₀ + ρ₀ * dv₂) s₀ :=
    (hρ_deriv.mul hv2_deriv).congr_deriv (by dsimp [ρ₀, v₂₀, X₀, Y₀])
  have hd_rv1v2 : HasDerivAt (fun s ↦ ρs s * v1s s * v2s s)
      (dρ * v₁₀ * v₂₀ + ρ₀ * (dv₁ * v₂₀ + v₁₀ * dv₂)) s₀ :=
    ((hρ_deriv.mul hv1_deriv).mul hv2_deriv).congr_deriv (by dsimp [ρ₀, v₁₀, v₂₀, X₀, Y₀]; ring)
  have hd_rv1sq : HasDerivAt (fun s ↦ ρs s * v1s s ^ 2 + ps s)
      (dρ * v₁₀ ^ 2 + 2 * ρ₀ * v₁₀ * dv₁ + dp) s₀ :=
    ((hρ_deriv.mul (hv1_deriv.fun_pow 2)).add hp_deriv).congr_deriv
      (by dsimp [ρ₀, v₁₀, X₀, Y₀]; ring)
  have hd_rv2sq : HasDerivAt (fun s ↦ ρs s * v2s s ^ 2 + ps s)
      (dρ * v₂₀ ^ 2 + 2 * ρ₀ * v₂₀ * dv₂ + dp) s₀ :=
    ((hρ_deriv.mul (hv2_deriv.fun_pow 2)).add hp_deriv).congr_deriv
      (by dsimp [ρ₀, v₂₀, X₀, Y₀]; ring)
  have hd_en1 : HasDerivAt (fun s ↦ (gs s + ps s) * v1s s)
      ((dg + dp) * v₁₀ + (g₀ + p₀) * dv₁) s₀ :=
    ((hg_deriv.add hp_deriv).mul hv1_deriv).congr_deriv (by dsimp [g₀, p₀, ρ₀, v₁₀, v₂₀, X₀, Y₀])
  have hd_en2 : HasDerivAt (fun s ↦ (gs s + ps s) * v2s s)
      ((dg + dp) * v₂₀ + (g₀ + p₀) * dv₂) s₀ :=
    ((hg_deriv.add hp_deriv).mul hv2_deriv).congr_deriv (by dsimp [g₀, p₀, ρ₀, v₁₀, v₂₀, X₀, Y₀])
  refine ⟨?_, ?_, ?_⟩
  · exact (hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i; exacts [hρ_deriv, hd_rv1, hd_rv2, hg_deriv]).congr_of_eventuallyEq hW_eq
  · exact (hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i; exacts [hd_rv1, hd_rv1sq, hd_rv1v2, hd_en1]).congr_of_eventuallyEq hFx_eq
  · exact (hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i; exacts [hd_rv2, hd_rv1v2, hd_rv2sq, hd_en2]).congr_of_eventuallyEq hFy_eq

/-- Exact time-dependent 2D Euler PDE verification `∂_t W + ∂_x F₁(W) + ∂_y F₂(W) = 0` for
all four conservative components of the traveling isentropic vortex `vortexExact2D`, valid for
every `γ > 1`, `ε : ℝ`, and `(x, y, t)` where `0 < vortexRadialFactor γ ε (x - t) (y - t)`. -/
theorem vortexExact2D_is_euler_solution {γ : ℝ} (hγ : 1 < γ) (ε x y t : ℝ)
    (hf : 0 < vortexRadialFactor γ ε (x - t) (y - t)) :
    HasDerivAt (fun τ ↦ vortexExact2D γ ε x y τ)
      (-(deriv (fun ξ ↦ eulerFluxX2D γ (vortexExact2D γ ε ξ y t)) x +
        deriv (fun η ↦ eulerFluxY2D γ (vortexExact2D γ ε x η t)) y)) t := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hγ0 : γ ≠ 0 := by linarith
  have ht_line := hasDerivAt_vortexLine hγ ((hasDerivAt_id' t).const_sub x)
    ((hasDerivAt_id' t).const_sub y) hf
  have hx_line := hasDerivAt_vortexLine hγ ((hasDerivAt_id' x).sub_const t)
    (hasDerivAt_const x (y - t)) hf
  have hy_line := hasDerivAt_vortexLine hγ (hasDerivAt_const y (x - t))
    ((hasDerivAt_id' y).sub_const t) hf
  dsimp only at ht_line hx_line hy_line
  simp_rw [vortexExact2D_def]
  rw [hx_line.2.1.deriv, hy_line.2.2.deriv]
  refine ht_line.1.congr_deriv ?_
  set X := x - t; set Y := y - t
  set E₀ := Real.exp ((1 - X ^ 2 - Y ^ 2) / 2); set k := ε / (2 * Real.pi)
  set c := (ε ^ 2 / 8) * ((γ - 1) / (γ * Real.pi ^ 2)); set ρ₀ := vortexDensity γ ε X Y
  have hc_id : 2 * c * (γ / (γ - 1)) = k ^ 2 := by
    dsimp [c, k]; field_simp [hγ1, hγ0, Real.pi_ne_zero]; ring
  have h2c : (γ / (γ - 1)) * ρ₀ * (2 * c * (X * 1 + Y * 0) * E₀ ^ 2) =
      ρ₀ * k ^ 2 * X * E₀ ^ 2 := by linear_combination ρ₀ * X * E₀ ^ 2 * hc_id
  have h2cy : (γ / (γ - 1)) * ρ₀ * (2 * c * (X * 0 + Y * 1) * E₀ ^ 2) =
      ρ₀ * k ^ 2 * Y * E₀ ^ 2 := by linear_combination ρ₀ * Y * E₀ ^ 2 * hc_id
  have h2ct : (γ / (γ - 1)) * ρ₀ * (2 * c * (X * (-1) + Y * (-1)) * E₀ ^ 2) =
      -(ρ₀ * k ^ 2 * (X + Y) * E₀ ^ 2) := by linear_combination -(ρ₀ * (X + Y) * E₀ ^ 2 * hc_id)
  have hv1_eq : vortexVelX ε X Y = 1 - k * Y * E₀ := by
    rw [vortexVelX_apply]; dsimp only [k, E₀]; ring
  have hv2_eq : vortexVelY ε X Y = 1 + k * X * E₀ := by
    rw [vortexVelY_apply]; dsimp only [k, E₀]; ring
  rw [fin4_eq_iff]
  simp only [Pi.neg_apply, Pi.add_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val,
    hv1_eq, hv2_eq]
  refine ⟨by ring, ?_, ?_, ?_⟩
  · rw [h2c]; ring
  · rw [h2cy]; ring
  · rw [h2c, h2cy, h2ct]; field_simp [hγ1]; ring

end IsentropicVortex2D

/-! ### Exact Steady Taylor–Green Vortex with Heat Source -/

section TaylorGreen2D

/-- Steady Taylor–Green vortex density `ρ(x, y) = 1` (`eq:num_2d_tg_sol`). -/
def taylorGreenDensity (_x _y : ℝ) : ℝ := 1

theorem taylorGreenDensity_def (x y : ℝ) : taylorGreenDensity x y = 1 := by rfl
@[simp] theorem taylorGreenDensity_apply (x y : ℝ) : taylorGreenDensity x y = 1 := by rfl

/-- Steady Taylor–Green vortex `x`-velocity `v₁(x, y) = sin(π x) cos(π y)`
(`eq:num_2d_tg_sol`). -/
noncomputable def taylorGreenVelX (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.cos (Real.pi * y)

theorem taylorGreenVelX_def (x y : ℝ) :
    taylorGreenVelX x y = Real.sin (Real.pi * x) * Real.cos (Real.pi * y) := by rfl

@[simp]
theorem taylorGreenVelX_apply (x y : ℝ) :
    taylorGreenVelX x y = Real.sin (Real.pi * x) * Real.cos (Real.pi * y) := by rfl

/-- Steady Taylor–Green vortex `y`-velocity `v₂(x, y) = -cos(π x) sin(π y)`
(`eq:num_2d_tg_sol`). -/
noncomputable def taylorGreenVelY (x y : ℝ) : ℝ :=
  -Real.cos (Real.pi * x) * Real.sin (Real.pi * y)

theorem taylorGreenVelY_def (x y : ℝ) :
    taylorGreenVelY x y = -Real.cos (Real.pi * x) * Real.sin (Real.pi * y) := by rfl

@[simp]
theorem taylorGreenVelY_apply (x y : ℝ) :
    taylorGreenVelY x y = -Real.cos (Real.pi * x) * Real.sin (Real.pi * y) := by rfl

/-- Steady Taylor–Green vortex pressure `p(x, y) = (1/4)(cos(2 π x) + cos(2 π y)) + 1`
(`eq:num_2d_tg_sol`). -/
noncomputable def taylorGreenPressure (x y : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)) + 1

theorem taylorGreenPressure_def (x y : ℝ) :
    taylorGreenPressure x y =
      (1 / 4 : ℝ) * (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)) + 1 := by rfl

@[simp]
theorem taylorGreenPressure_apply (x y : ℝ) :
    taylorGreenPressure x y =
      (1 / 4 : ℝ) * (Real.cos (2 * Real.pi * x) + Real.cos (2 * Real.pi * y)) + 1 := by rfl

/-- Steady Taylor–Green vortex volumetric heat source
`r(x, y) = (3 π / 8)(cos(3 π x) cos(π y) - cos(π x) cos(3 π y))` (`eq:num_2d_tg_eqn`). -/
noncomputable def taylorGreenHeatSource (x y : ℝ) : ℝ :=
  (3 * Real.pi / 8) *
    (Real.cos (3 * Real.pi * x) * Real.cos (Real.pi * y) -
      Real.cos (Real.pi * x) * Real.cos (3 * Real.pi * y))

theorem taylorGreenHeatSource_def (x y : ℝ) :
    taylorGreenHeatSource x y =
      (3 * Real.pi / 8) *
        (Real.cos (3 * Real.pi * x) * Real.cos (Real.pi * y) -
          Real.cos (Real.pi * x) * Real.cos (3 * Real.pi * y)) := by rfl

@[simp]
theorem taylorGreenHeatSource_apply (x y : ℝ) :
    taylorGreenHeatSource x y =
      (3 * Real.pi / 8) *
        (Real.cos (3 * Real.pi * x) * Real.cos (Real.pi * y) -
          Real.cos (Real.pi * x) * Real.cos (3 * Real.pi * y)) := by rfl

/-- Strict positivity `p(x, y) > 0` of the Taylor–Green pressure field everywhere on `ℝ²`. -/
theorem taylorGreenPressure_pos (x y : ℝ) : 0 < taylorGreenPressure x y := by
  rw [taylorGreenPressure_apply]
  have h1 : -1 ≤ Real.cos (2 * Real.pi * x) := Real.neg_one_le_cos _
  have h2 : -1 ≤ Real.cos (2 * Real.pi * y) := Real.neg_one_le_cos _
  linarith

private lemma hasDerivAt_sin_pi_mul (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (Real.pi * s)) (Real.pi * Real.cos (Real.pi * t)) t :=
  ((Real.hasDerivAt_sin (Real.pi * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul Real.pi)).congr_deriv (by ring)

private lemma hasDerivAt_cos_pi_mul (t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (Real.pi * s)) (-Real.pi * Real.sin (Real.pi * t)) t :=
  ((Real.hasDerivAt_cos (Real.pi * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul Real.pi)).congr_deriv (by ring)

private lemma hasDerivAt_cos_two_pi_mul (t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (2 * Real.pi * s))
      (-2 * Real.pi * Real.sin (2 * Real.pi * t)) t :=
  ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (2 * Real.pi))).congr_deriv (by ring)

/-- Exact steady-state verification for the 2D Taylor–Green vortex with heat source (`γ = 5 / 3`)
on `[0, 1]²` (`eq:num_2d_tg_eqn`, `eq:num_2d_tg_sol`): for every `(x, y) : ℝ × ℝ`, the steady
mass, `x`-momentum, `y`-momentum, and energy-with-heat-source PDE residuals vanish identically,
and the slippery-wall zero normal velocity holds on all four sides of `[0, 1]²`. -/
theorem taylorGreen_is_steady_euler_solution (x y : ℝ) :
    let γ : ℝ := 5 / 3
    let ρ := taylorGreenDensity
    let v₁ := taylorGreenVelX
    let v₂ := taylorGreenVelY
    let p := taylorGreenPressure
    let r := taylorGreenHeatSource
    let ρE := fun a b ↦ p a b / (γ - 1) + (1 / 2 : ℝ) * ρ a b * (v₁ a b ^ 2 + v₂ a b ^ 2)
    HasDerivAt (fun s ↦ ρ s y * v₁ s y)
      (-(deriv (fun t ↦ ρ x t * v₂ x t) y)) x ∧
    HasDerivAt (fun s ↦ ρ s y * v₁ s y ^ 2 + p s y)
      (-(deriv (fun t ↦ ρ x t * v₁ x t * v₂ x t) y)) x ∧
    HasDerivAt (fun s ↦ ρ s y * v₁ s y * v₂ s y)
      (-(deriv (fun t ↦ ρ x t * v₂ x t ^ 2 + p x t) y)) x ∧
    HasDerivAt (fun s ↦ (ρE s y + p s y) * v₁ s y)
      (ρ x y * r x y - deriv (fun t ↦ (ρE x t + p x t) * v₂ x t) y) x ∧
    (v₁ 0 y = 0 ∧ v₁ 1 y = 0 ∧ v₂ x 0 = 0 ∧ v₂ x 1 = 0) := by
  intro γ ρ v₁ v₂ p r ρE
  have hvxx : HasDerivAt (fun s ↦ taylorGreenVelX s y)
      (Real.pi * Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) x :=
    ((hasDerivAt_sin_pi_mul x).mul_const (Real.cos (Real.pi * y))).congr_deriv (by ring)
  have hvxy : HasDerivAt (fun t ↦ taylorGreenVelX x t)
      (-Real.pi * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) y :=
    ((hasDerivAt_cos_pi_mul y).const_mul (Real.sin (Real.pi * x))).congr_deriv (by ring)
  have hvyx : HasDerivAt (fun s ↦ taylorGreenVelY s y)
      (Real.pi * Real.sin (Real.pi * x) * Real.sin (Real.pi * y)) x :=
    ((hasDerivAt_cos_pi_mul x).neg.mul_const (Real.sin (Real.pi * y))).congr_deriv (by ring)
  have hvyy : HasDerivAt (fun t ↦ taylorGreenVelY x t)
      (-Real.pi * Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) y :=
    ((hasDerivAt_sin_pi_mul y).const_mul (-Real.cos (Real.pi * x))).congr_deriv (by ring)
  have hpx : HasDerivAt (fun s ↦ taylorGreenPressure s y)
      (-(Real.pi / 2) * Real.sin (2 * Real.pi * x)) x :=
    ((((hasDerivAt_cos_two_pi_mul x).add_const (Real.cos (2 * Real.pi * y))).const_mul
      (1 / 4 : ℝ)).add_const (1 : ℝ)).congr_deriv (by ring)
  have hpy : HasDerivAt (fun t ↦ taylorGreenPressure x t)
      (-(Real.pi / 2) * Real.sin (2 * Real.pi * y)) y :=
    ((((hasDerivAt_cos_two_pi_mul y).const_add (Real.cos (2 * Real.pi * x))).const_mul
      (1 / 4 : ℝ)).add_const (1 : ℝ)).congr_deriv (by ring)
  have hmass_y : HasDerivAt (fun t ↦ ρ x t * v₂ x t)
      (-Real.pi * Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) y := by
    simpa [ρ, v₂] using hvyy
  have hmomX_y : HasDerivAt (fun t ↦ ρ x t * v₁ x t * v₂ x t)
      (Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) *
        (Real.sin (Real.pi * y) ^ 2 - Real.cos (Real.pi * y) ^ 2)) y := by
    have hm : (fun t ↦ ρ x t * v₁ x t * v₂ x t) = fun t ↦ v₁ x t * v₂ x t := by
      ext t; simp [ρ]
    rw [hm]
    exact (hvxy.mul hvyy).congr_deriv
      (by simp [taylorGreenVelX_apply, taylorGreenVelY_apply]; ring)
  have hmomY_y : HasDerivAt (fun t ↦ ρ x t * v₂ x t ^ 2 + p x t)
      (2 * Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y) *
        Real.cos (Real.pi * x) ^ 2 - (Real.pi / 2) * Real.sin (2 * Real.pi * y)) y := by
    have hm : (fun t ↦ ρ x t * v₂ x t ^ 2 + p x t) = fun t ↦ v₂ x t * v₂ x t + p x t := by
      ext t; simp [ρ, sq]
    rw [hm]
    exact ((hvyy.mul hvyy).add hpy).congr_deriv (by simp [taylorGreenVelY_apply]; ring)
  have henergy_y : HasDerivAt (fun t ↦ (ρE x t + p x t) * v₂ x t)
      (((5 / 2 : ℝ) * (-(Real.pi / 2) * Real.sin (2 * Real.pi * y)) +
          Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y) *
            (Real.cos (Real.pi * x) ^ 2 - Real.sin (Real.pi * x) ^ 2)) * v₂ x y +
        ((5 / 2 : ℝ) * p x y + (1 / 2 : ℝ) * (v₁ x y ^ 2 + v₂ x y ^ 2)) *
          (-Real.pi * Real.cos (Real.pi * x) * Real.cos (Real.pi * y))) y := by
    have hm : (fun t ↦ (ρE x t + p x t) * v₂ x t) = fun t ↦
        ((5 / 2 : ℝ) * p x t + (1 / 2 : ℝ) * (v₁ x t * v₁ x t + v₂ x t * v₂ x t)) * v₂ x t := by
      ext t; simp only [ρE, γ, ρ, taylorGreenDensity_apply]; ring
    rw [hm]
    have hkin := ((hvxy.mul hvxy).add (hvyy.mul hvyy)).const_mul (1 / 2 : ℝ)
    exact (((hpy.const_mul (5 / 2 : ℝ)).add hkin).mul hvyy).congr_deriv
      (by simp [p, v₁, v₂]; ring)
  have hsin2x : Real.sin (2 * Real.pi * x) =
      2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
  have hsin2y : Real.sin (2 * Real.pi * y) =
      2 * Real.sin (Real.pi * y) * Real.cos (Real.pi * y) := by
    rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.sin_two_mul]
  have hcos3x : Real.cos (3 * Real.pi * x) =
      4 * Real.cos (Real.pi * x) ^ 3 - 3 * Real.cos (Real.pi * x) := by
    rw [show 3 * Real.pi * x = 3 * (Real.pi * x) by ring, Real.cos_three_mul]
  have hcos3y : Real.cos (3 * Real.pi * y) =
      4 * Real.cos (Real.pi * y) ^ 3 - 3 * Real.cos (Real.pi * y) := by
    rw [show 3 * Real.pi * y = 3 * (Real.pi * y) by ring, Real.cos_three_mul]
  have hpythX := Real.sin_sq_add_cos_sq (Real.pi * x)
  have hpythY := Real.sin_sq_add_cos_sq (Real.pi * y)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hmass_y.deriv]
    have hm : (fun s ↦ ρ s y * v₁ s y) = fun s ↦ v₁ s y := by ext s; simp [ρ]
    rw [hm]; exact hvxx.congr_deriv (by ring)
  · rw [hmomX_y.deriv]
    have hm : (fun s ↦ ρ s y * v₁ s y ^ 2 + p s y) = fun s ↦ v₁ s y * v₁ s y + p s y := by
      ext s; simp [ρ, sq]
    rw [hm]
    refine ((hvxx.mul hvxx).add hpx).congr_deriv ?_
    simp only [taylorGreenVelX_apply]; rw [hsin2x]
    linear_combination Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) * hpythY
  · rw [hmomY_y.deriv]
    have hm : (fun s ↦ ρ s y * v₁ s y * v₂ s y) = fun s ↦ v₁ s y * v₂ s y := by
      ext s; simp [ρ]
    rw [hm]
    refine (hvxx.mul hvyx).congr_deriv ?_
    simp only [taylorGreenVelX_apply, taylorGreenVelY_apply]; rw [hsin2y]
    linear_combination Real.pi * Real.sin (Real.pi * y) * Real.cos (Real.pi * y) * hpythX
  · rw [henergy_y.deriv]
    have hm : (fun s ↦ (ρE s y + p s y) * v₁ s y) = fun s ↦
        ((5 / 2 : ℝ) * p s y + (1 / 2 : ℝ) * (v₁ s y * v₁ s y + v₂ s y * v₂ s y)) * v₁ s y := by
      ext s; simp only [ρE, γ, ρ, taylorGreenDensity_apply]; ring
    rw [hm]
    have hkin := ((hvxx.mul hvxx).add (hvyx.mul hvyx)).const_mul (1 / 2 : ℝ)
    refine (((hpx.const_mul (5 / 2 : ℝ)).add hkin).mul hvxx).congr_deriv ?_
    simp only [ρ, r, Pi.add_apply, Pi.mul_apply, taylorGreenDensity_apply,
      taylorGreenHeatSource_apply, v₁, v₂, taylorGreenVelX_apply, taylorGreenVelY_apply]
    have hcos3x' : Real.cos (3 * Real.pi * x) =
        Real.cos (Real.pi * x) * (1 - 4 * Real.sin (Real.pi * x) ^ 2) := by
      rw [hcos3x]; linear_combination 4 * Real.cos (Real.pi * x) * hpythX
    have hcos3y' : Real.cos (3 * Real.pi * y) =
        Real.cos (Real.pi * y) * (1 - 4 * Real.sin (Real.pi * y) ^ 2) := by
      rw [hcos3y]; linear_combination 4 * Real.cos (Real.pi * y) * hpythY
    have hcosX : Real.cos (Real.pi * x) ^ 2 = 1 - Real.sin (Real.pi * x) ^ 2 :=
      eq_sub_of_add_eq' hpythX
    have hcosY : Real.cos (Real.pi * y) ^ 2 = 1 - Real.sin (Real.pi * y) ^ 2 :=
      eq_sub_of_add_eq' hpythY
    have hpow3X :
        Real.cos (Real.pi * x) ^ 3 = Real.cos (Real.pi * x) * Real.cos (Real.pi * x) ^ 2 := by
      ring
    have hpow3Y :
        Real.cos (Real.pi * y) ^ 3 = Real.cos (Real.pi * y) * Real.cos (Real.pi * y) ^ 2 := by
      ring
    rw [hsin2x, hsin2y, hcos3x', hcos3y']; ring_nf
    simp only [hpow3X, hpow3Y, hcosX, hcosY]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [v₁, v₂, Real.sin_pi]

/-- Heat-source conservative vector `B(W₀, r) = [0, 0, 0, -W₀ r]^T` (`eq:num_2d_tg_eqn`). -/
def taylorGreenSourceVec (W0 r : ℝ) : Fin 4 → ℝ := ![0, 0, 0, -W0 * r]

theorem taylorGreenSourceVec_def (W0 r : ℝ) :
    taylorGreenSourceVec W0 r = ![0, 0, 0, -W0 * r] := by rfl

@[simp] theorem taylorGreenSourceVec_zero (W0 r : ℝ) : taylorGreenSourceVec W0 r 0 = 0 := by rfl
@[simp] theorem taylorGreenSourceVec_one (W0 r : ℝ) : taylorGreenSourceVec W0 r 1 = 0 := by rfl
@[simp] theorem taylorGreenSourceVec_two (W0 r : ℝ) : taylorGreenSourceVec W0 r 2 = 0 := by rfl
@[simp] theorem taylorGreenSourceVec_three (W0 r : ℝ) :
    taylorGreenSourceVec W0 r 3 = -W0 * r := by rfl

/-- Exact gradient vector `∂s/∂W` of the polytropic specific entropy `s(W) = p(W) / W₀^γ`
for `0 < W₀`. -/
noncomputable def specificEntropy2DGrad (γ : ℝ) (W : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![((γ - 1) * (W 1 ^ 2 + W 2 ^ 2) / (2 * W 0) - γ * pressure2D γ W) / W 0 ^ (γ + 1),
    -((γ - 1) * W 1) / W 0 ^ (γ + 1),
    -((γ - 1) * W 2) / W 0 ^ (γ + 1),
    (γ - 1) / W 0 ^ γ]

theorem specificEntropy2DGrad_def (γ : ℝ) (W : Fin 4 → ℝ) :
    specificEntropy2DGrad γ W =
      ![((γ - 1) * (W 1 ^ 2 + W 2 ^ 2) / (2 * W 0) - γ * pressure2D γ W) / W 0 ^ (γ + 1),
        -((γ - 1) * W 1) / W 0 ^ (γ + 1),
        -((γ - 1) * W 2) / W 0 ^ (γ + 1),
        (γ - 1) / W 0 ^ γ] := by rfl

@[simp]
theorem specificEntropy2DGrad_zero (γ : ℝ) (W : Fin 4 → ℝ) :
    specificEntropy2DGrad γ W 0 =
      ((γ - 1) * (W 1 ^ 2 + W 2 ^ 2) / (2 * W 0) - γ * pressure2D γ W) / W 0 ^ (γ + 1) := by
  rfl

@[simp]
theorem specificEntropy2DGrad_one (γ : ℝ) (W : Fin 4 → ℝ) :
    specificEntropy2DGrad γ W 1 = -((γ - 1) * W 1) / W 0 ^ (γ + 1) := by rfl

@[simp]
theorem specificEntropy2DGrad_two (γ : ℝ) (W : Fin 4 → ℝ) :
    specificEntropy2DGrad γ W 2 = -((γ - 1) * W 2) / W 0 ^ (γ + 1) := by rfl

@[simp]
theorem specificEntropy2DGrad_three (γ : ℝ) (W : Fin 4 → ℝ) :
    specificEntropy2DGrad γ W 3 = (γ - 1) / W 0 ^ γ := by rfl

/-- Continuous linear functional `u ↦ ∂s/∂W(W) · u` representing the Fréchet derivative of
`specificEntropy2D γ` at `W`. -/
noncomputable def specificEntropy2DFDeriv (γ : ℝ) (W : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 4, (specificEntropy2DGrad γ W i) •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i)

theorem specificEntropy2DFDeriv_apply (γ : ℝ) (W u : Fin 4 → ℝ) :
    specificEntropy2DFDeriv γ W u = dotProduct (specificEntropy2DGrad γ W) u := by
  simp [specificEntropy2DFDeriv, dotProduct, Fin.sum_univ_four]

private lemma hasFDerivAt_fun_div_entropy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x :=
    (hasDerivAt_inv hgx).comp_hasFDerivAt x hg
  convert hf.mul hinv using 1
  · ext y; simp [div_eq_mul_inv]
  · ext u; simp [sub_eq_add_neg]; ring

/-- Exact Fréchet derivative of `specificEntropy2D γ` at any 2D conservative state `W` with
positive density `0 < W 0`, expressed via `specificEntropy2DFDeriv` and `specificEntropy2DGrad`. -/
theorem hasFDerivAt_specificEntropy2D (γ : ℝ) {W : Fin 4 → ℝ} (hW0 : 0 < W 0) :
    HasFDerivAt (specificEntropy2D γ) (specificEntropy2DFDeriv γ W) W := by
  let p₀ : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p₂ : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  let p₃ : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 3
  have hp₀ : HasFDerivAt (fun V : Fin 4 → ℝ ↦ V 0) p₀ W := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun V : Fin 4 → ℝ ↦ V 1) p₁ W := p₁.hasFDerivAt
  have hp₂ : HasFDerivAt (fun V : Fin 4 → ℝ ↦ V 2) p₂ W := p₂.hasFDerivAt
  have hp₃ : HasFDerivAt (fun V : Fin 4 → ℝ ↦ V 3) p₃ W := p₃.hasFDerivAt
  have h2W0 : 2 * W 0 ≠ 0 := mul_ne_zero two_ne_zero hW0.ne'
  have hke : HasFDerivAt (fun V : Fin 4 → ℝ ↦ V 1 ^ 2 + V 2 ^ 2)
      ((2 • W 1 ^ 1) • p₁ + (2 • W 2 ^ 1) • p₂) W :=
    (hp₁.pow 2).add (hp₂.pow 2)
  have hkin : HasFDerivAt (fun V : Fin 4 → ℝ ↦ (V 1 ^ 2 + V 2 ^ 2) / (2 * V 0))
      ((2 * W 0)⁻¹ • ((2 • W 1 ^ 1) • p₁ + (2 • W 2 ^ 1) • p₂) -
        ((W 1 ^ 2 + W 2 ^ 2) / (2 * W 0) ^ 2) • ((2 : ℝ) • p₀)) W :=
    hasFDerivAt_fun_div_entropy hke (hp₀.const_mul 2) h2W0
  have hpres : HasFDerivAt (pressure2D γ)
      ((γ - 1) • (p₃ - ((2 * W 0)⁻¹ • ((2 • W 1 ^ 1) • p₁ + (2 • W 2 ^ 1) • p₂) -
        ((W 1 ^ 2 + W 2 ^ 2) / (2 * W 0) ^ 2) • ((2 : ℝ) • p₀)))) W := by
    rw [show pressure2D γ = fun V ↦ (γ - 1) * (V 3 - (V 1 ^ 2 + V 2 ^ 2) / (2 * V 0)) from
      funext fun V ↦ pressure2D_apply γ V]
    exact (hp₃.sub hkin).const_mul (γ - 1)
  have hpow : HasFDerivAt (fun V : Fin 4 → ℝ ↦ (V 0) ^ γ)
      ((γ * W 0 ^ (γ - 1)) • p₀) W :=
    hp₀.rpow_const (Or.inl hW0.ne')
  have hpowPos : 0 < W 0 ^ γ := Real.rpow_pos_of_pos hW0 γ
  have hquot := hasFDerivAt_fun_div_entropy hpres hpow hpowPos.ne'
  rw [show (fun V : Fin 4 → ℝ ↦ pressure2D γ V / V 0 ^ γ) = specificEntropy2D γ from
    funext fun V ↦ (specificEntropy2D_apply γ V).symm] at hquot
  refine hquot.congr_fderiv ?_
  ext u
  rw [specificEntropy2DFDeriv_apply]
  have hpow1 : W 0 ^ (γ + 1) = W 0 ^ γ * W 0 := by
    rw [Real.rpow_add hW0, Real.rpow_one]
  have hpowm1 : W 0 ^ γ = W 0 * W 0 ^ (γ - 1) := by
    conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
    rw [Real.rpow_add hW0, Real.rpow_one]
  have hpowm1_pos : 0 < W 0 ^ (γ - 1) := Real.rpow_pos_of_pos hW0 (γ - 1)
  simp only [sub_apply, smul_apply, add_apply, smul_eq_mul, p₀, p₁, p₂, p₃,
    ContinuousLinearMap.proj_apply, dotProduct, Fin.sum_univ_four,
    specificEntropy2DGrad_zero, specificEntropy2DGrad_one, specificEntropy2DGrad_two,
    specificEntropy2DGrad_three, hpow1]
  rw [hpowm1]
  field_simp [hW0.ne', hpowm1_pos.ne']
  ring

/-- Source-term contribution `∂s/∂W(W) · B(W₀, r)` added to the 2D cellular entropy residual
for the Taylor–Green vortex (`section_num.tex:226`). -/
noncomputable def taylorGreenEntropySourceTerm (γ r : ℝ) (W : Fin 4 → ℝ) : ℝ :=
  dotProduct (specificEntropy2DGrad γ W) (taylorGreenSourceVec (W 0) r)

theorem taylorGreenEntropySourceTerm_def (γ r : ℝ) (W : Fin 4 → ℝ) :
    taylorGreenEntropySourceTerm γ r W =
      dotProduct (specificEntropy2DGrad γ W) (taylorGreenSourceVec (W 0) r) := by rfl

/-- Closed-form identity `∂s/∂W(W) · B(W₀, r) = -((γ - 1) / W₀^(γ - 1)) r` for `0 < W₀`. -/
theorem taylorGreenEntropySourceTerm_eq (γ r : ℝ) {W : Fin 4 → ℝ} (hW0 : 0 < W 0) :
    taylorGreenEntropySourceTerm γ r W = -((γ - 1) / W 0 ^ (γ - 1)) * r := by
  have hpow : W 0 ^ γ = W 0 * W 0 ^ (γ - 1) := by
    conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
    rw [Real.rpow_add hW0, Real.rpow_one]
  have hpow_pos : 0 < W 0 ^ (γ - 1) := Real.rpow_pos_of_pos hW0 (γ - 1)
  rw [taylorGreenEntropySourceTerm_def, dotProduct, Fin.sum_univ_four]
  simp only [specificEntropy2DGrad_zero, specificEntropy2DGrad_one, specificEntropy2DGrad_two,
    specificEntropy2DGrad_three, taylorGreenSourceVec_zero, taylorGreenSourceVec_one,
    taylorGreenSourceVec_two, taylorGreenSourceVec_three]
  rw [hpow]
  field_simp [hW0.ne', hpow_pos.ne']
  ring

/-- 2D semi-discrete cellular specific-entropy residual with heat source
(`section_num.tex:226`, extending `semiCellEntropyResidual2D` via
`∂s/∂W(W̄_{i+1/2,j+1/2}) · B(W̄_{i+1/2,j+1/2})`). -/
noncomputable def taylorGreenCellEntropyResidual2D (γ hx hy dsCellDt r : ℝ)
    (WCell W00 W10 W01 W11 : Fin 4 → ℝ) : ℝ :=
  semiCellEntropyResidual2D γ hx hy dsCellDt WCell W00 W10 W01 W11 +
    taylorGreenEntropySourceTerm γ r WCell

theorem taylorGreenCellEntropyResidual2D_def (γ hx hy dsCellDt r : ℝ)
    (WCell W00 W10 W01 W11 : Fin 4 → ℝ) :
    taylorGreenCellEntropyResidual2D γ hx hy dsCellDt r WCell W00 W10 W01 W11 =
      semiCellEntropyResidual2D γ hx hy dsCellDt WCell W00 W10 W01 W11 +
        taylorGreenEntropySourceTerm γ r WCell := by rfl

/-- Explicit expansion of `taylorGreenCellEntropyResidual2D` when `0 < WCell 0`. -/
theorem taylorGreenCellEntropyResidual2D_apply (γ hx hy dsCellDt r : ℝ)
    {WCell : Fin 4 → ℝ} (hW0 : 0 < WCell 0) (W00 W10 W01 W11 : Fin 4 → ℝ) :
    taylorGreenCellEntropyResidual2D γ hx hy dsCellDt r WCell W00 W10 W01 W11 =
      semiCellEntropyResidual2D γ hx hy dsCellDt WCell W00 W10 W01 W11 -
        ((γ - 1) / WCell 0 ^ (γ - 1)) * r := by
  rw [taylorGreenCellEntropyResidual2D_def, taylorGreenEntropySourceTerm_eq γ r hW0]
  ring

/-- Fully discrete BDF form of `taylorGreenCellEntropyResidual2D`. -/
theorem taylorGreenCellEntropyResidual2D_discrete (γ hx hy dt : ℝ) (n : ℕ) (sCellHist : ℕ → ℝ)
    (r : ℝ) (WCell W00 W10 W01 W11 : Fin 4 → ℝ) :
    taylorGreenCellEntropyResidual2D γ hx hy (bdfTimeDeriv dt n sCellHist) r
        WCell W00 W10 W01 W11 =
      discreteCellEntropyResidual2D γ hx hy dt n sCellHist WCell W00 W10 W01 W11 +
        taylorGreenEntropySourceTerm γ r WCell := by
  rw [taylorGreenCellEntropyResidual2D_def, discreteCellEntropyResidual2D_def]

/-- Exact continuous steady entropy balance `v₁ ∂_x s + v₂ ∂_y s + ∂s/∂W · B = 0` for the
Taylor–Green vortex at `γ = 5 / 3` (`section_num.tex:226`). -/
theorem taylorGreen_steady_entropy_balance (x y : ℝ) :
    let γ : ℝ := 5 / 3
    let W : ℝ → ℝ → Fin 4 → ℝ := fun a b ↦
      eulerStateFromPrim2D γ (taylorGreenDensity a b) (taylorGreenVelX a b) (taylorGreenVelY a b)
        (taylorGreenPressure a b)
    taylorGreenVelX x y * deriv (fun ξ ↦ specificEntropy2D γ (W ξ y)) x +
      taylorGreenVelY x y * deriv (fun η ↦ specificEntropy2D γ (W x η)) y +
      taylorGreenEntropySourceTerm γ (taylorGreenHeatSource x y) (W x y) = 0 := by
  intro γ W
  have hs_eq : ∀ a b : ℝ, specificEntropy2D γ (W a b) = taylorGreenPressure a b := by
    intro a b
    rw [specificEntropy2D_apply]
    dsimp only [W]
    rw [eulerStateFromPrim2D_def, eulerState2D_zero, taylorGreenDensity_apply,
      Real.one_rpow, div_one, ← eulerStateFromPrim2D_def,
      pressure2D_eulerStateFromPrim2D (by norm_num [γ]) one_ne_zero]
  have hpx : HasDerivAt (fun ξ ↦ taylorGreenPressure ξ y)
      (-(Real.pi / 2) * Real.sin (2 * Real.pi * x)) x :=
    ((((hasDerivAt_cos_two_pi_mul x).add_const (Real.cos (2 * Real.pi * y))).const_mul
      (1 / 4 : ℝ)).add_const (1 : ℝ)).congr_deriv (by ring)
  have hpy : HasDerivAt (fun η ↦ taylorGreenPressure x η)
      (-(Real.pi / 2) * Real.sin (2 * Real.pi * y)) y :=
    ((((hasDerivAt_cos_two_pi_mul y).const_add (Real.cos (2 * Real.pi * x))).const_mul
      (1 / 4 : ℝ)).add_const (1 : ℝ)).congr_deriv (by ring)
  have hsx : deriv (fun ξ ↦ specificEntropy2D γ (W ξ y)) x =
      -(Real.pi / 2) * Real.sin (2 * Real.pi * x) := by
    rw [show (fun ξ ↦ specificEntropy2D γ (W ξ y)) = fun ξ ↦ taylorGreenPressure ξ y from
      funext fun ξ ↦ hs_eq ξ y, hpx.deriv]
  have hsy : deriv (fun η ↦ specificEntropy2D γ (W x η)) y =
      -(Real.pi / 2) * Real.sin (2 * Real.pi * y) := by
    rw [show (fun η ↦ specificEntropy2D γ (W x η)) = fun η ↦ taylorGreenPressure x η from
      funext fun η ↦ hs_eq x η, hpy.deriv]
  have hW01 : W x y 0 = 1 := by
    dsimp only [W]
    rw [eulerStateFromPrim2D_def, eulerState2D_zero, taylorGreenDensity_apply]
  have hW0 : 0 < W x y 0 := by rw [hW01]; norm_num
  have hsrc := taylorGreenEntropySourceTerm_eq γ (taylorGreenHeatSource x y) hW0
  rw [hsx, hsy, hsrc, hW01, Real.one_rpow]
  simp only [γ, taylorGreenVelX_apply, taylorGreenVelY_apply, taylorGreenHeatSource_apply]
  have hsin2x : Real.sin (2 * Real.pi * x) =
      2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul]
  have hsin2y : Real.sin (2 * Real.pi * y) =
      2 * Real.sin (Real.pi * y) * Real.cos (Real.pi * y) := by
    rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.sin_two_mul]
  have hcos3x : Real.cos (3 * Real.pi * x) =
      Real.cos (Real.pi * x) * (1 - 4 * Real.sin (Real.pi * x) ^ 2) := by
    rw [show 3 * Real.pi * x = 3 * (Real.pi * x) by ring, Real.cos_three_mul]
    linear_combination 4 * Real.cos (Real.pi * x) * Real.sin_sq_add_cos_sq (Real.pi * x)
  have hcos3y : Real.cos (3 * Real.pi * y) =
      Real.cos (Real.pi * y) * (1 - 4 * Real.sin (Real.pi * y) ^ 2) := by
    rw [show 3 * Real.pi * y = 3 * (Real.pi * y) by ring, Real.cos_three_mul]
    linear_combination 4 * Real.cos (Real.pi * y) * Real.sin_sq_add_cos_sq (Real.pi * y)
  rw [hsin2x, hsin2y, hcos3x, hcos3y]
  ring

end TaylorGreen2D

/-! ### 2D Shock-Bubble Interaction Domains, Initial Setup, and Boundary Conditions -/

section ShockBubble2D

/-- Full physical rectangular domain `[-0.1, 1.6] × [-0.5, 0.5]` for the 2D shock-bubble
interaction problem (`fg:num_2d_sb_setup`). -/
noncomputable def shockBubbleFullDomain2D : Set (ℝ × ℝ) :=
  Set.Icc (-(1 / 10 : ℝ)) (8 / 5) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)

theorem shockBubbleFullDomain2D_def :
    shockBubbleFullDomain2D =
      Set.Icc (-(1 / 10 : ℝ)) (8 / 5) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by rfl

/-- Symmetry-reduced upper-half computational domain `[-0.1, 1.6] × [0.0, 0.5]` for the 2D
shock-bubble interaction problem (`section_num.tex:265`). -/
noncomputable def shockBubbleHalfDomain2D : Set (ℝ × ℝ) :=
  Set.Icc (-(1 / 10 : ℝ)) (8 / 5) ×ˢ Set.Icc (0 : ℝ) (1 / 2)

theorem shockBubbleHalfDomain2D_def :
    shockBubbleHalfDomain2D =
      Set.Icc (-(1 / 10 : ℝ)) (8 / 5) ×ˢ Set.Icc (0 : ℝ) (1 / 2) := by rfl

/-- Inclusion `[-0.1, 1.6] × [0.0, 0.5] ⊆ [-0.1, 1.6] × [-0.5, 0.5]` of the reduced half-domain
inside the full shock-bubble domain. -/
theorem shockBubbleHalfDomain2D_subset_full :
    shockBubbleHalfDomain2D ⊆ shockBubbleFullDomain2D := by
  intro p hp
  rcases p with ⟨x, y⟩
  rcases hp with ⟨hx, hy0, hy1⟩
  exact ⟨hx, by linarith, hy1⟩

/-- Post-shock inflow state `(ρ, v₁, v₂, p) = (3.81, 2.58, 0, 10)` prescribed on the left boundary
`x = -0.1` (`fg:num_2d_sb_setup`, `γ = 7 / 5`). -/
noncomputable def shockBubbleInflowState2D : Fin 4 → ℝ :=
  eulerStateFromPrim2D (7 / 5) (381 / 100) (258 / 100) 0 10

theorem shockBubbleInflowState2D_def :
    shockBubbleInflowState2D =
      eulerStateFromPrim2D (7 / 5) (381 / 100) (258 / 100) 0 10 := by rfl

/-- Conservative 2D Euler initial state (`γ = 7 / 5`) for the shock-bubble interaction problem
(`fg:num_2d_sb_setup`): post-shock state behind `x = 0`, light circular bubble of radius
`1 / 5` centered at `(3 / 10, 0)`, and quiescent ambient gas elsewhere. -/
noncomputable def shockBubbleInitial2D (x y : ℝ) : Fin 4 → ℝ :=
  let γ : ℝ := 7 / 5
  if x ≤ 0 then eulerStateFromPrim2D γ (381 / 100) (258 / 100) 0 10
  else if (x - 3 / 10) ^ 2 + y ^ 2 ≤ (1 / 5) ^ 2 then eulerStateFromPrim2D γ (1 / 2) 0 0 1
  else eulerStateFromPrim2D γ 1 0 0 1

theorem shockBubbleInitial2D_def (x y : ℝ) :
    shockBubbleInitial2D x y =
      let γ : ℝ := 7 / 5
      if x ≤ 0 then eulerStateFromPrim2D γ (381 / 100) (258 / 100) 0 10
      else if (x - 3 / 10) ^ 2 + y ^ 2 ≤ (1 / 5) ^ 2 then eulerStateFromPrim2D γ (1 / 2) 0 0 1
      else eulerStateFromPrim2D γ 1 0 0 1 := by rfl

/-- Reflection symmetry `W(x, -y) = W(x, y)` of the shock-bubble initial data across `y = 0`,
justifying restriction to the upper half-domain `[-0.1, 1.6] × [0.0, 0.5]`. -/
theorem shockBubbleInitial2D_symm_y (x y : ℝ) :
    shockBubbleInitial2D x (-y) = shockBubbleInitial2D x y := by
  simp [shockBubbleInitial2D_def]

/-- Strict positivity of density and pressure (`γ = 7 / 5`) everywhere in the shock-bubble
initial state. -/
theorem shockBubbleInitial2D_pos (x y : ℝ) :
    0 < density2D (shockBubbleInitial2D x y) ∧
      0 < pressure2D (7 / 5) (shockBubbleInitial2D x y) := by
  rw [shockBubbleInitial2D_def]
  dsimp only
  split_ifs <;>
    rw [density2D_eulerStateFromPrim2D,
      pressure2D_eulerStateFromPrim2D (by norm_num) (by norm_num)] <;>
    norm_num

/-- For `x ≤ 0` (in particular at the left inflow boundary `x = -0.1`), `shockBubbleInitial2D`
equals `shockBubbleInflowState2D`. -/
theorem shockBubbleInitial2D_eq_inflow {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    shockBubbleInitial2D x y = shockBubbleInflowState2D := by
  rw [shockBubbleInitial2D_def, shockBubbleInflowState2D_def]
  dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private lemma wallNodeProjectY2D_eq_self_of_two_eq_zero {W : Fin 4 → ℝ} (h2 : W 2 = 0) :
    wallNodeProjectY2D W = W := by
  ext i; fin_cases i <;> simp [h2]

/-- Wall-ghost reflection symmetry `W(x, -y) = wallGhostStateY2D (W(x, y))` of
`shockBubbleInitial2D` across the horizontal symmetry axis `y = 0`. -/
theorem shockBubbleInitial2D_wallGhostY (x y : ℝ) :
    shockBubbleInitial2D x (-y) = wallGhostStateY2D (shockBubbleInitial2D x y) := by
  have hwg : ∀ γ ρ v₁ p : ℝ,
      wallGhostStateY2D (eulerStateFromPrim2D γ ρ v₁ 0 p) =
        eulerStateFromPrim2D γ ρ v₁ 0 p := by
    intro γ ρ v₁ p
    have h2 : (eulerStateFromPrim2D γ ρ v₁ 0 p) 2 = 0 := by
      rw [eulerStateFromPrim2D_def, eulerState2D_two, mul_zero]
    ext i; fin_cases i <;> simp [h2]
  rw [shockBubbleInitial2D_symm_y, shockBubbleInitial2D_def]
  dsimp only
  split_ifs <;> exact (hwg _ _ _ _).symm

/-- Boundary-condition specification on the full shock-bubble domain `[-0.1, 1.6] × [-0.5, 0.5]`
(`fg:num_2d_sb_setup`): post-shock inflow at `x = -0.1`, zero-normal-derivative outflow at
`x = 1.6`, and slippery wall conditions (`wallNodeProjectY2D`) at `y = ±0.5`. -/
def IsShockBubbleFullBC (W : ℝ → ℝ → Fin 4 → ℝ) : Prop :=
  (∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), W (-(1 / 10)) y = shockBubbleInflowState2D) ∧
  (∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt (fun ξ ↦ W ξ y) 0 (8 / 5)) ∧
  (∀ x ∈ Set.Icc (-(1 / 10 : ℝ)) (8 / 5),
    wallNodeProjectY2D (W x (-(1 / 2))) = W x (-(1 / 2))) ∧
  (∀ x ∈ Set.Icc (-(1 / 10 : ℝ)) (8 / 5), wallNodeProjectY2D (W x (1 / 2)) = W x (1 / 2))

/-- Boundary-condition specification on the symmetry-reduced upper half-domain
`[-0.1, 1.6] × [0.0, 0.5]` (`section_num.tex:265`): inflow at `x = -0.1`, outflow at `x = 1.6`,
symmetry/no-penetration at `y = 0`, and slippery wall at `y = 0.5`. -/
def IsShockBubbleHalfBC (W : ℝ → ℝ → Fin 4 → ℝ) : Prop :=
  (∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), W (-(1 / 10)) y = shockBubbleInflowState2D) ∧
  (∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt (fun ξ ↦ W ξ y) 0 (8 / 5)) ∧
  (∀ x ∈ Set.Icc (-(1 / 10 : ℝ)) (8 / 5), wallNodeProjectY2D (W x 0) = W x 0) ∧
  (∀ x ∈ Set.Icc (-(1 / 10 : ℝ)) (8 / 5), wallNodeProjectY2D (W x (1 / 2)) = W x (1 / 2))

/-- Any field satisfying the full-domain boundary conditions `IsShockBubbleFullBC` and horizontal
wall-ghost symmetry `W(x, -y) = wallGhostStateY2D (W(x, y))` across `y = 0` automatically
satisfies the reduced upper-half boundary conditions `IsShockBubbleHalfBC`. -/
theorem isShockBubbleHalfBC_of_full_symm {W : ℝ → ℝ → Fin 4 → ℝ}
    (hfull : IsShockBubbleFullBC W)
    (hsymm : ∀ x y : ℝ, W x (-y) = wallGhostStateY2D (W x y)) :
    IsShockBubbleHalfBC W := by
  refine ⟨?_, ?_, ?_, hfull.2.2.2⟩
  · intro y hy
    exact hfull.1 y ⟨by linarith [hy.1], hy.2⟩
  · intro y hy
    exact hfull.2.1 y ⟨by linarith [hy.1], hy.2⟩
  · intro x _hx
    have h0 := congrFun (hsymm x 0) 2
    rw [neg_zero, wallGhostStateY2D_two] at h0
    exact wallNodeProjectY2D_eq_self_of_two_eq_zero (by linarith)

/-- Along any horizontal wall or symmetry edge satisfying `wallNodeProjectY2D W = W`, the
normal Euler `y`-flux simplifies to pure pressure `![0, 0, p, 0]`. -/
theorem shockBubble_wall_eulerFluxY2D_eq {W : Fin 4 → ℝ} (hw : wallNodeProjectY2D W = W) :
    eulerFluxY2D (7 / 5) W = ![0, 0, pressure2D (7 / 5) W, 0] := by
  conv_lhs => rw [← hw]
  exact eulerFluxY2D_wallNodeProjectY2D (7 / 5) W

/-- Joint non-vacuity witness showing that `shockBubbleInitial2D` satisfies
`IsShockBubbleFullBC`, `IsShockBubbleHalfBC`, and horizontal wall-ghost reflection symmetry. -/
theorem isShockBubbleBC_initial_witness :
    IsShockBubbleFullBC shockBubbleInitial2D ∧
      IsShockBubbleHalfBC shockBubbleInitial2D ∧
      (∀ x y : ℝ, shockBubbleInitial2D x (-y) = wallGhostStateY2D (shockBubbleInitial2D x y)) := by
  have hzero2 : ∀ x y : ℝ, shockBubbleInitial2D x y 2 = 0 := by
    intro x y
    rw [shockBubbleInitial2D_def]; dsimp only
    split_ifs <;> rw [eulerStateFromPrim2D_def, eulerState2D_two, mul_zero]
  have hfull : IsShockBubbleFullBC shockBubbleInitial2D := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y _hy
      exact shockBubbleInitial2D_eq_inflow (by norm_num) y
    · intro y _hy
      have hev : (fun ξ ↦ shockBubbleInitial2D ξ y) =ᶠ[nhds (8 / 5 : ℝ)]
          fun _ ↦ eulerStateFromPrim2D (7 / 5) 1 0 0 1 := by
        filter_upwards [Ioi_mem_nhds (by norm_num : (3 / 5 : ℝ) < 8 / 5)] with ξ hξ
        have hξ' : (3 / 5 : ℝ) < ξ := hξ
        have h1 : ¬ ξ ≤ 0 := by linarith
        have h2 : ¬ (ξ - 3 / 10) ^ 2 + y ^ 2 ≤ (1 / 5) ^ 2 := by
          have hsq : (1 / 5 : ℝ) ^ 2 < (ξ - 3 / 10) ^ 2 := by nlinarith
          nlinarith [sq_nonneg y]
        rw [shockBubbleInitial2D_def]; dsimp only
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      exact (hasDerivAt_const (8 / 5 : ℝ)
        (eulerStateFromPrim2D (7 / 5) 1 0 0 1)).congr_of_eventuallyEq hev
    · intro x _hx
      exact wallNodeProjectY2D_eq_self_of_two_eq_zero (hzero2 x (-(1 / 2)))
    · intro x _hx
      exact wallNodeProjectY2D_eq_self_of_two_eq_zero (hzero2 x (1 / 2))
  exact ⟨hfull, isShockBubbleHalfBC_of_full_symm hfull shockBubbleInitial2D_wallGhostY,
    shockBubbleInitial2D_wallGhostY⟩

end ShockBubble2D

end Papers.arxiv_2308_10357
