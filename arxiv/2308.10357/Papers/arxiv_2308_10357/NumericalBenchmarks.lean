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
public import Papers.arxiv_2308_10357.ResidualViscosity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Numerical Benchmark Formulations and Exact Solutions (`arXiv:2308.10357v1`, §6.1)

Formalization of the 1D numerical benchmarks, symmetries, positivity bounds, entropy residual
bridge, and exact traveling-wave PDE solutions from Section 6 of Xianyi Zeng, *An Explicit
Fourth-Order Hybrid-Variable Method for Euler Equations with A Residual-Consistent Viscosity*
(`arXiv:2308.10357v1`), proved under standard Lean axioms. (The 2D numerical benchmarks reside in
`Papers.arxiv_2308_10357.NumericalBenchmarks2D`.)

## Main declarations

* 1D linear advection Cauchy/IBVP (`eq:num_1d_cauchy_ic`) and entropy residual bridge
  (`section_num.tex:7`): `cauchyInitial1D`, `cauchyExact1D`, `cauchyExact1D_is_advection_sol`,
  `ibvpDirichlet1D_eq_traveling`, `linearAdvectionEntropy1D`,
  `linearAdvectionSemiCellEntropyResidual1D_eq_semiCellEntropyResidual1D`.
* 1D composite wave (`eq:num_1d_gste_ic`): `gsteGaussian1D`, `gsteHalfEllipse1D`, `gsteInitial1D`,
  `gsteInitial1D_nonneg`, `gsteInitial1D_le_one`.
* 1D Euler wave collision (`eq:num_1d_col_ic`, `eq:num_1d_col_bump`) and Sod shock tube
  (`eq:num_1d_sod_ic`): `collisionBump1D`, `collisionInitial1D`, `collisionInitial1D_pos`,
  `hvSemiCellRhs1D_wallGhost_symm`, `sodInitial1D`, `sodInitial1D_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10357

/-! ### 1D Linear Advection Cauchy and Dirichlet IBVP Tests -/

section LinearAdvection1D

/-- Initial profile `w(x, 0) = sin(2 π x) + cos(4 π x)` for the 1D linear advection Cauchy and
IBVP tests (`eq:num_1d_cauchy_ic`). -/
noncomputable def cauchyInitial1D (x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x) + Real.cos (4 * Real.pi * x)

theorem cauchyInitial1D_def (x : ℝ) :
    cauchyInitial1D x = Real.sin (2 * Real.pi * x) + Real.cos (4 * Real.pi * x) := by rfl

@[simp]
theorem cauchyInitial1D_apply (x : ℝ) :
    cauchyInitial1D x = Real.sin (2 * Real.pi * x) + Real.cos (4 * Real.pi * x) := by rfl

/-- Unit spatial periodicity `w(x + 1, 0) = w(x, 0)` of `cauchyInitial1D`. -/
theorem cauchyInitial1D_periodic : Function.Periodic cauchyInitial1D 1 := by
  intro x
  rw [cauchyInitial1D_apply, cauchyInitial1D_apply]
  have hsin : Real.sin (2 * Real.pi * (x + 1)) = Real.sin (2 * Real.pi * x) := by
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hcos : Real.cos (4 * Real.pi * (x + 1)) = Real.cos (4 * Real.pi * x) := by
    rw [show 4 * Real.pi * (x + 1) = (4 * Real.pi * x + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  rw [hsin, hcos]

/-- Smoothness `ContDiff ℝ p cauchyInitial1D` for every `p : ℕ`. -/
theorem cauchyInitial1D_contDiff (p : ℕ) : ContDiff ℝ p cauchyInitial1D := by
  have htop : ContDiff ℝ ⊤ cauchyInitial1D :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).add
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  exact htop.of_le le_top

/-- Exact solution of `w_t + w_x = 0` at `T = 1` equals the initial data `w(x, 0)` on the
unit periodic domain. -/
theorem cauchyInitial1D_exact_at_one (x : ℝ) : cauchyInitial1D (x - 1) = cauchyInitial1D x := by
  simpa [sub_add_cancel] using (cauchyInitial1D_periodic (x - 1)).symm

/-- Dirichlet inflow trace `w(0, t) = -sin(2 π t) + cos(4 π t)` for the 1D linear advection
initial-boundary-value test, matching the traveling wave `cauchyInitial1D (0 - t)`. -/
theorem ibvpDirichlet1D_eq_traveling (t : ℝ) :
    -Real.sin (2 * Real.pi * t) + Real.cos (4 * Real.pi * t) = cauchyInitial1D (0 - t) := by
  rw [cauchyInitial1D_apply, zero_sub, mul_neg, mul_neg, Real.sin_neg, Real.cos_neg]

/-- Traveling-wave exact solution `w(x, t) = cauchyInitial1D (x - t)` of the 1D linear
advection equation `w_t + w_x = 0`. -/
noncomputable def cauchyExact1D (x t : ℝ) : ℝ := cauchyInitial1D (x - t)

theorem cauchyExact1D_def (x t : ℝ) : cauchyExact1D x t = cauchyInitial1D (x - t) := by rfl

@[simp]
theorem cauchyExact1D_apply (x t : ℝ) : cauchyExact1D x t = cauchyInitial1D (x - t) := by rfl

/-- Exact PDE verification `w_t + w_x = 0` for `cauchyExact1D`. -/
theorem cauchyExact1D_is_advection_sol (x t : ℝ) :
    HasDerivAt (fun τ ↦ cauchyExact1D x τ) (-(deriv (fun ξ ↦ cauchyExact1D ξ t) x)) t := by
  have hbase : HasDerivAt cauchyInitial1D
      (2 * Real.pi * Real.cos (2 * Real.pi * (x - t)) -
        4 * Real.pi * Real.sin (4 * Real.pi * (x - t))) (x - t) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
        (2 * Real.pi * Real.cos (2 * Real.pi * (x - t))) (x - t) :=
      ((Real.hasDerivAt_sin _).comp (x - t)
        (by simpa using (hasDerivAt_id (x - t)).const_mul (2 * Real.pi))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (4 * Real.pi * s))
        (-4 * Real.pi * Real.sin (4 * Real.pi * (x - t))) (x - t) :=
      ((Real.hasDerivAt_cos _).comp (x - t)
        (by simpa using (hasDerivAt_id (x - t)).const_mul (4 * Real.pi))).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  have hx : HasDerivAt (fun ξ : ℝ ↦ cauchyExact1D ξ t)
      (2 * Real.pi * Real.cos (2 * Real.pi * (x - t)) -
        4 * Real.pi * Real.sin (4 * Real.pi * (x - t))) x :=
    (hbase.comp x ((hasDerivAt_id x).sub_const t)).congr_deriv (by ring)
  have ht : HasDerivAt (fun τ : ℝ ↦ cauchyExact1D x τ)
      (-(2 * Real.pi * Real.cos (2 * Real.pi * (x - t)) -
        4 * Real.pi * Real.sin (4 * Real.pi * (x - t)))) t :=
    (hbase.comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t))).congr_deriv (by ring)
  rw [hx.deriv]
  exact ht

/-- Scalar quadratic entropy `s(w) = S(w) = w² / 2` chosen for artificial viscosity in the 1D
linear advection tests `w_t + λ w_x = 0` (`section_num.tex:7`). -/
noncomputable def linearAdvectionEntropy1D (w : ℝ) : ℝ := w ^ 2 / 2

theorem linearAdvectionEntropy1D_def (w : ℝ) :
    linearAdvectionEntropy1D w = w ^ 2 / 2 := by rfl

@[simp]
theorem linearAdvectionEntropy1D_apply (w : ℝ) :
    linearAdvectionEntropy1D w = w ^ 2 / 2 := by rfl

/-- Exact derivative `s'(w) = w` of `linearAdvectionEntropy1D`. -/
theorem hasDerivAt_linearAdvectionEntropy1D (w : ℝ) :
    HasDerivAt linearAdvectionEntropy1D w w := by
  have h : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) w w := by
    convert (hasDerivAt_pow 2 w).div_const 2 using 1; ring
  exact h

/-- Semi-discrete cellular entropy residual for 1D linear advection (`section_num.tex:7`) with
constant advection velocity `v̄ ≡ λ` and unit density `ρ̄ ≡ 1`. -/
noncomputable def linearAdvectionSemiCellEntropyResidual1D (lam h dsCellDt wNodeL wNodeR : ℝ) :
    ℝ :=
  dsCellDt + lam * ((linearAdvectionEntropy1D wNodeR - linearAdvectionEntropy1D wNodeL) / h)

theorem linearAdvectionSemiCellEntropyResidual1D_def (lam h dsCellDt wNodeL wNodeR : ℝ) :
    linearAdvectionSemiCellEntropyResidual1D lam h dsCellDt wNodeL wNodeR =
      dsCellDt +
        lam * ((linearAdvectionEntropy1D wNodeR - linearAdvectionEntropy1D wNodeL) / h) := by
  rfl

/-- Exact bridge aligning `linearAdvectionSemiCellEntropyResidual1D` with
`semiCellEntropyResidual1D` via `WCell = eulerState1D 1 lam 0` (`ρ̄ ≡ 1, v̄ ≡ λ`) and unit-density
nodal states (`γ ≠ 1`). -/
theorem linearAdvectionSemiCellEntropyResidual1D_eq_semiCellEntropyResidual1D
    {γ : ℝ} (hγ : γ ≠ 1) (lam h dsCellDt wNodeL wNodeR : ℝ) :
    linearAdvectionSemiCellEntropyResidual1D lam h dsCellDt wNodeL wNodeR =
      semiCellEntropyResidual1D γ h dsCellDt (eulerState1D 1 lam 0)
        (eulerState1D 1 0 (linearAdvectionEntropy1D wNodeL / (γ - 1)))
        (eulerState1D 1 0 (linearAdvectionEntropy1D wNodeR / (γ - 1))) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hs : ∀ w : ℝ,
      specificEntropy1D γ (eulerState1D 1 0 (linearAdvectionEntropy1D w / (γ - 1))) =
        linearAdvectionEntropy1D w := by
    intro w
    simp only [specificEntropy1D_apply, pressure1D_apply, eulerState1D_zero, eulerState1D_one,
      eulerState1D_two, Real.one_rpow, div_one]
    field_simp [hγ1]
    ring
  rw [linearAdvectionSemiCellEntropyResidual1D_def, semiCellEntropyResidual1D_def, hs wNodeL,
    hs wNodeR]
  simp [velocity1D_apply]

end LinearAdvection1D

/-! ### 1D Composite Wave Profile -/

section CompositeWave1D

/-- Gaussian wave profile `G_{β, z}(x) = exp(-β (x - z)²)` (`eq:num_1d_gste_ic`). -/
noncomputable def gsteGaussian1D (β z x : ℝ) : ℝ :=
  Real.exp (-β * (x - z) ^ 2)

theorem gsteGaussian1D_def (β z x : ℝ) :
    gsteGaussian1D β z x = Real.exp (-β * (x - z) ^ 2) := by rfl

@[simp]
theorem gsteGaussian1D_apply (β z x : ℝ) :
    gsteGaussian1D β z x = Real.exp (-β * (x - z) ^ 2) := by rfl

/-- Nonnegativity `0 ≤ G_{β, z}(x)`. -/
theorem gsteGaussian1D_nonneg (β z x : ℝ) : 0 ≤ gsteGaussian1D β z x :=
  (Real.exp_pos _).le

/-- Upper bound `G_{β, z}(x) ≤ 1` whenever `0 ≤ β`. -/
theorem gsteGaussian1D_le_one {β : ℝ} (hβ : 0 ≤ β) (z x : ℝ) :
    gsteGaussian1D β z x ≤ 1 := by
  rw [gsteGaussian1D_apply, Real.exp_le_one_iff]
  nlinarith [sq_nonneg (x - z)]

/-- Half-ellipse profile `L_{α, a}(x) = √(max(1 - α² (x - a)², 0))` (`eq:num_1d_gste_ic`). -/
noncomputable def gsteHalfEllipse1D (α a x : ℝ) : ℝ :=
  Real.sqrt (max (1 - α ^ 2 * (x - a) ^ 2) 0)

theorem gsteHalfEllipse1D_def (α a x : ℝ) :
    gsteHalfEllipse1D α a x = Real.sqrt (max (1 - α ^ 2 * (x - a) ^ 2) 0) := by rfl

@[simp]
theorem gsteHalfEllipse1D_apply (α a x : ℝ) :
    gsteHalfEllipse1D α a x = Real.sqrt (max (1 - α ^ 2 * (x - a) ^ 2) 0) := by rfl

/-- Nonnegativity `0 ≤ L_{α, a}(x)`. -/
theorem gsteHalfEllipse1D_nonneg (α a x : ℝ) : 0 ≤ gsteHalfEllipse1D α a x :=
  Real.sqrt_nonneg _

/-- Upper bound `L_{α, a}(x) ≤ 1`. -/
theorem gsteHalfEllipse1D_le_one (α a x : ℝ) : gsteHalfEllipse1D α a x ≤ 1 := by
  rw [gsteHalfEllipse1D_apply]
  exact Real.sqrt_le_one.mpr (max_le (by nlinarith [sq_nonneg (α * (x - a))]) zero_le_one)

/-- Composite initial wave `w(x, 0)` (`eq:num_1d_gste_ic`) combining smoothed Gaussians, a square
wave, a sharp triangle wave, and smoothed half ellipses. -/
noncomputable def gsteInitial1D (x : ℝ) : ℝ :=
  let a : ℝ := 1 / 2
  let z : ℝ := -(7 / 10 : ℝ)
  let δ : ℝ := 1 / 200
  let α : ℝ := 10
  let β : ℝ := Real.log 2 / (36 * δ ^ 2)
  if -(4 / 5 : ℝ) ≤ x ∧ x ≤ -(3 / 5 : ℝ) then
    (1 / 6 : ℝ) *
      (gsteGaussian1D β (z - δ) x + 4 * gsteGaussian1D β z x + gsteGaussian1D β (z + δ) x)
  else if -(2 / 5 : ℝ) ≤ x ∧ x ≤ -(1 / 5 : ℝ) then 1
  else if 0 ≤ x ∧ x ≤ (1 / 5 : ℝ) then 1 - |10 * (x - (1 / 10 : ℝ))|
  else if (2 / 5 : ℝ) ≤ x ∧ x ≤ (3 / 5 : ℝ) then
    (1 / 6 : ℝ) *
      (gsteHalfEllipse1D α (a - δ) x + 4 * gsteHalfEllipse1D α a x +
        gsteHalfEllipse1D α (a + δ) x)
  else 0

theorem gsteInitial1D_def (x : ℝ) :
    gsteInitial1D x =
      let a : ℝ := 1 / 2
      let z : ℝ := -(7 / 10 : ℝ)
      let δ : ℝ := 1 / 200
      let α : ℝ := 10
      let β : ℝ := Real.log 2 / (36 * δ ^ 2)
      if -(4 / 5 : ℝ) ≤ x ∧ x ≤ -(3 / 5 : ℝ) then
        (1 / 6 : ℝ) *
          (gsteGaussian1D β (z - δ) x + 4 * gsteGaussian1D β z x + gsteGaussian1D β (z + δ) x)
      else if -(2 / 5 : ℝ) ≤ x ∧ x ≤ -(1 / 5 : ℝ) then 1
      else if 0 ≤ x ∧ x ≤ (1 / 5 : ℝ) then 1 - |10 * (x - (1 / 10 : ℝ))|
      else if (2 / 5 : ℝ) ≤ x ∧ x ≤ (3 / 5 : ℝ) then
        (1 / 6 : ℝ) *
          (gsteHalfEllipse1D α (a - δ) x + 4 * gsteHalfEllipse1D α a x +
            gsteHalfEllipse1D α (a + δ) x)
      else 0 := by rfl

/-- Nonnegativity `0 ≤ gsteInitial1D x` everywhere on `ℝ`. -/
theorem gsteInitial1D_nonneg (x : ℝ) : 0 ≤ gsteInitial1D x := by
  rw [gsteInitial1D_def]; dsimp only
  split_ifs with h1 h2 h3 h4
  · have h0 := gsteGaussian1D_nonneg (Real.log 2 / (36 * (1 / 200 : ℝ) ^ 2))
    linarith [h0 (-(7 / 10 : ℝ) - 1 / 200) x, h0 (-(7 / 10 : ℝ)) x,
      h0 (-(7 / 10 : ℝ) + 1 / 200) x]
  · norm_num
  · have habs : |10 * (x - (1 / 10 : ℝ))| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have h0 := gsteHalfEllipse1D_nonneg 10
    linarith [h0 ((1 / 2 : ℝ) - 1 / 200) x, h0 (1 / 2 : ℝ) x, h0 ((1 / 2 : ℝ) + 1 / 200) x]
  · exact le_rfl

/-- Upper bound `gsteInitial1D x ≤ 1` everywhere on `ℝ`. -/
theorem gsteInitial1D_le_one (x : ℝ) : gsteInitial1D x ≤ 1 := by
  rw [gsteInitial1D_def]; dsimp only
  split_ifs with h1 h2 h3 h4
  · have hβ : 0 ≤ Real.log 2 / (36 * (1 / 200 : ℝ) ^ 2) :=
      div_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
    have h1' := gsteGaussian1D_le_one hβ
    linarith [h1' (-(7 / 10 : ℝ) - 1 / 200) x, h1' (-(7 / 10 : ℝ)) x,
      h1' (-(7 / 10 : ℝ) + 1 / 200) x]
  · exact le_rfl
  · linarith [abs_nonneg (10 * (x - (1 / 10 : ℝ)))]
  · have h1' := gsteHalfEllipse1D_le_one 10
    linarith [h1' ((1 / 2 : ℝ) - 1 / 200) x, h1' (1 / 2 : ℝ) x, h1' ((1 / 2 : ℝ) + 1 / 200) x]
  · norm_num

end CompositeWave1D

/-! ### 1D Euler Wave Collision and Wall-Boundary Equivalence -/

section WaveCollision1D

/-- Symmetric smooth bump `B(x)` for the 1D Euler wave collision test (`eq:num_1d_col_bump`). -/
noncomputable def collisionBump1D (x : ℝ) : ℝ :=
  if -(3 / 2 : ℝ) ≤ x ∧ x ≤ -(1 / 2 : ℝ) then
    ((1 / 2 : ℝ) * (1 - Real.cos (2 * Real.pi * (x + (1 / 2 : ℝ))))) ^ 4
  else if (1 / 2 : ℝ) ≤ x ∧ x ≤ (3 / 2 : ℝ) then
    ((1 / 2 : ℝ) * (1 - Real.cos (2 * Real.pi * (x - (1 / 2 : ℝ))))) ^ 4
  else 0

theorem collisionBump1D_def (x : ℝ) :
    collisionBump1D x =
      if -(3 / 2 : ℝ) ≤ x ∧ x ≤ -(1 / 2 : ℝ) then
        ((1 / 2 : ℝ) * (1 - Real.cos (2 * Real.pi * (x + (1 / 2 : ℝ))))) ^ 4
      else if (1 / 2 : ℝ) ≤ x ∧ x ≤ (3 / 2 : ℝ) then
        ((1 / 2 : ℝ) * (1 - Real.cos (2 * Real.pi * (x - (1 / 2 : ℝ))))) ^ 4
      else 0 := by rfl

/-- Even reflection symmetry `B(-x) = B(x)` of `collisionBump1D`. -/
theorem collisionBump1D_even : ∀ x : ℝ, collisionBump1D (-x) = collisionBump1D x := by
  intro x
  have eq1 : (-(3 / 2 : ℝ) ≤ -x ∧ -x ≤ -(1 / 2 : ℝ)) ↔ ((1 / 2 : ℝ) ≤ x ∧ x ≤ (3 / 2 : ℝ)) :=
    ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have eq2 : ((1 / 2 : ℝ) ≤ -x ∧ -x ≤ (3 / 2 : ℝ)) ↔ (-(3 / 2 : ℝ) ≤ x ∧ x ≤ -(1 / 2 : ℝ)) :=
    ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [collisionBump1D_def, collisionBump1D_def]; simp only [eq1, eq2]
  split_ifs with h1 h2 h3
  · linarith [h1.1, h2.2]
  · rw [show 2 * Real.pi * (-x + 1 / 2) = -(2 * Real.pi * (x - 1 / 2)) by ring, Real.cos_neg]
  · rw [show 2 * Real.pi * (-x - 1 / 2) = -(2 * Real.pi * (x + 1 / 2)) by ring, Real.cos_neg]
  · rfl

/-- Range containment `collisionBump1D x ∈ [0, 1]` everywhere on `ℝ`. -/
theorem collisionBump1D_mem_Icc (x : ℝ) : collisionBump1D x ∈ Set.Icc 0 1 := by
  rw [collisionBump1D_def]
  split_ifs
  · have hcos1 := Real.cos_le_one (2 * Real.pi * (x + 1 / 2))
    have hcos2 := Real.neg_one_le_cos (2 * Real.pi * (x + 1 / 2))
    exact ⟨pow_nonneg (by linarith) 4, pow_le_one₀ (by linarith) (by linarith)⟩
  · have hcos1 := Real.cos_le_one (2 * Real.pi * (x - 1 / 2))
    have hcos2 := Real.neg_one_le_cos (2 * Real.pi * (x - 1 / 2))
    exact ⟨pow_nonneg (by linarith) 4, pow_le_one₀ (by linarith) (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Conservative 1D Euler initial data (`γ = 7 / 5`, `ε = 1 / 10`) for the symmetric wave
collision test (`eq:num_1d_col_ic`). -/
noncomputable def collisionInitial1D (x : ℝ) : Fin 3 → ℝ :=
  let γ : ℝ := 7 / 5
  let ε : ℝ := 1 / 10
  let ρ := 7 / 5 + (7 / 5) * ε * collisionBump1D x
  let p := 1 + ε * collisionBump1D x
  let E := p / ((γ - 1) * ρ)
  eulerState1D ρ 0 E

theorem collisionInitial1D_def (x : ℝ) :
    collisionInitial1D x =
      let γ : ℝ := 7 / 5
      let ε : ℝ := 1 / 10
      let ρ := 7 / 5 + (7 / 5) * ε * collisionBump1D x
      let p := 1 + ε * collisionBump1D x
      let E := p / ((γ - 1) * ρ)
      eulerState1D ρ 0 E := by rfl

/-- Strict positivity of density and pressure (`γ = 7 / 5`) for `collisionInitial1D`. -/
theorem collisionInitial1D_pos (x : ℝ) :
    0 < density1D (collisionInitial1D x) ∧ 0 < pressure1D (7 / 5) (collisionInitial1D x) := by
  have hb := (collisionBump1D_mem_Icc x).1
  rw [collisionInitial1D_def]; dsimp only
  have hρpos : 0 < 7 / 5 + (7 / 5 : ℝ) * (1 / 10) * collisionBump1D x := by linarith
  refine ⟨?_, ?_⟩
  · rw [density1D_apply, eulerState1D_zero]; exact hρpos
  · rw [pressure1D_eulerState1D_apply (7 / 5) hρpos.ne']
    have hγ : ((7 / 5 : ℝ) - 1) * (7 / 5 + (7 / 5 : ℝ) * (1 / 10) * collisionBump1D x) ≠ 0 := by
      linarith
    field_simp [hγ]; linarith

/-- Wall-reflection symmetry `W(-x) = wallGhostState1D (W(x))` of `collisionInitial1D`. -/
theorem collisionInitial1D_symm (x : ℝ) :
    collisionInitial1D (-x) = wallGhostState1D (collisionInitial1D x) := by
  rw [collisionInitial1D_def, collisionInitial1D_def, wallGhostState1D_eulerState1D, neg_zero]
  dsimp only; rw [collisionBump1D_even x]

/-- Reflection law for the 1D Euler flux under `wallGhostState1D`:
`F(wallGhostState1D W) = [-F(W)₀, F(W)₁, -F(W)₂]^T`. -/
theorem eulerFlux1D_wallGhostState1D (γ : ℝ) (W : Fin 3 → ℝ) :
    eulerFlux1D γ (wallGhostState1D W) =
      ![-eulerFlux1D γ W 0, eulerFlux1D γ W 1, -eulerFlux1D γ W 2] := by
  ext i
  fin_cases i
  · simp [eulerFlux1D_zero, wallGhostState1D_one]
  · simp [eulerFlux1D_one, wallGhostState1D_zero, wallGhostState1D_one]
  · simp [eulerFlux1D_two, wallGhostState1D_zero, wallGhostState1D_one, wallGhostState1D_two,
      neg_div, mul_neg]

/-- Equivalence between periodic and wall-reflected semi-discrete cell residuals: if nodal
states satisfy `WNode (-k) = wallGhostState1D (WNode k)` for all `k : ℤ`, then the cell
residual on mirror cell `-1 - j` equals `wallGhostState1D` of the cell residual on cell `j`. -/
theorem hvSemiCellRhs1D_wallGhost_symm (γ h : ℝ) (WNode : ℤ → Fin 3 → ℝ)
    (hsymm : ∀ k : ℤ, WNode (-k) = wallGhostState1D (WNode k)) (j : ℤ) :
    hvSemiCellRhs1D h (eulerFlux1D γ) WNode (-1 - j) =
      wallGhostState1D (hvSemiCellRhs1D h (eulerFlux1D γ) WNode j) := by
  rw [hvSemiCellRhs1D_def, hvSemiCellRhs1D_def]
  rw [show (-1 - j) + 1 = -j by ring, show (-1 - j) = -(j + 1) by ring]
  rw [hsymm j, hsymm (j + 1), eulerFlux1D_wallGhostState1D, eulerFlux1D_wallGhostState1D]
  have h012 : ∀ u v : Fin 3 → ℝ, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2; ext i; fin_cases i <;> assumption
  refine h012 _ _ ?_ ?_ ?_ <;>
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, wallGhostState1D_zero,
      wallGhostState1D_one, wallGhostState1D_two, Matrix.cons_val_zero, Matrix.cons_val,
      Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd] <;>
    ring

/-- Symmetric nodal evaluation of `collisionInitial1D` satisfies the wall-reflection hypothesis of
`hvSemiCellRhs1D_wallGhost_symm`. -/
theorem collisionInitial1D_node_symm (h : ℝ) (k : ℤ) :
    collisionInitial1D (gridNode h (-k)) =
      wallGhostState1D (collisionInitial1D (gridNode h k)) := by
  have hgrid : gridNode h (-k) = -gridNode h k := by
    simp [gridNode_apply]
  rw [hgrid, collisionInitial1D_symm]

end WaveCollision1D

/-! ### 1D Sod Shock Tube Problem -/

section SodShockTube1D

/-- Conservative 1D Euler initial data (`γ = 7 / 5`) for the Sod shock tube problem
(`eq:num_1d_sod_ic`). -/
noncomputable def sodInitial1D (x : ℝ) : Fin 3 → ℝ :=
  let γ : ℝ := 7 / 5
  if x ≤ 0 then eulerState1D 1 0 (1 / ((γ - 1) * 1))
  else eulerState1D (1 / 8) 0 ((1 / 10) / ((γ - 1) * (1 / 8)))

theorem sodInitial1D_def (x : ℝ) :
    sodInitial1D x =
      let γ : ℝ := 7 / 5
      if x ≤ 0 then eulerState1D 1 0 (1 / ((γ - 1) * 1))
      else eulerState1D (1 / 8) 0 ((1 / 10) / ((γ - 1) * (1 / 8))) := by rfl

/-- Left-state density identity `ρ = 1` for `x ≤ 0`. -/
theorem density1D_sodInitial1D_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    density1D (sodInitial1D x) = 1 := by
  rw [sodInitial1D_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, density1D_apply, eulerState1D_zero]

/-- Right-state density identity `ρ = 1 / 8` for `0 < x`. -/
theorem density1D_sodInitial1D_of_pos {x : ℝ} (hx : 0 < x) :
    density1D (sodInitial1D x) = 1 / 8 := by
  rw [sodInitial1D_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx), density1D_apply, eulerState1D_zero]

/-- Left-state pressure identity `p = 1` for `x ≤ 0` (`γ = 7 / 5`). -/
theorem pressure1D_sodInitial1D_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    pressure1D (7 / 5) (sodInitial1D x) = 1 := by
  rw [sodInitial1D_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, pressure1D_eulerState1D_apply (7 / 5) one_ne_zero]
  norm_num

/-- Right-state pressure identity `p = 1 / 10` for `0 < x` (`γ = 7 / 5`). -/
theorem pressure1D_sodInitial1D_of_pos {x : ℝ} (hx : 0 < x) :
    pressure1D (7 / 5) (sodInitial1D x) = 1 / 10 := by
  rw [sodInitial1D_def]; dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx),
    pressure1D_eulerState1D_apply (7 / 5) (by norm_num)]
  norm_num

/-- Zero initial velocity `v = 0` everywhere for `sodInitial1D`. -/
theorem velocity1D_sodInitial1D (x : ℝ) : velocity1D (sodInitial1D x) = 0 := by
  rw [sodInitial1D_def]; dsimp only; split_ifs <;> simp [velocity1D_apply, eulerState1D_def]

/-- Strict positivity of density and pressure (`γ = 7 / 5`) everywhere for `sodInitial1D`. -/
theorem sodInitial1D_pos (x : ℝ) :
    0 < density1D (sodInitial1D x) ∧ 0 < pressure1D (7 / 5) (sodInitial1D x) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [density1D_sodInitial1D_of_nonpos hx, pressure1D_sodInitial1D_of_nonpos hx]; norm_num
  · rw [density1D_sodInitial1D_of_pos hx, pressure1D_sodInitial1D_of_pos hx]; norm_num

end SodShockTube1D

end Papers.arxiv_2308_10357
