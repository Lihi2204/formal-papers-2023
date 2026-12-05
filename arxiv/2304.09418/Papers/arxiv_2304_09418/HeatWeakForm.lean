module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya, "Hidden
   convexity in the heat, linear transport, and Euler's rigid body equations: A computational
   approach", arXiv:2304.09418 (v1), https://arxiv.org/abs/2304.09418. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2304_09418.HeatDuality

import PaperLib.Analysis.Variational.SmoothCutoffTrace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak Formulation and Primal Recovery for the Dual Heat Equation

This module formalizes the mixed Neumann-right and Dirichlet-right weak formulations of the dual
heat equation, their concavity and optimality properties, classical solution consistency, and
variational primal recovery (both interior PDE and boundary traces) in Lean under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2304.09418».dualHeatFunctional`,
  `Papers.«arxiv-2304.09418».dualHeatWeakResidual`,
  `Papers.«arxiv-2304.09418».dualHeatDirichletFunctional`,
  `Papers.«arxiv-2304.09418».dualHeatDirichletWeakResidual`: dual action functionals and their
  first-variation weak residuals for mixed Neumann-right and Dirichlet-right boundary conditions.
- `Papers.«arxiv-2304.09418».dualHeatFunctional_perturbation_eq`,
  `Papers.«arxiv-2304.09418».hasDerivAt_dualHeatFunctional`,
  `Papers.«arxiv-2304.09418».dualHeatFunctional_le_of_weakResidual_eq_zero`,
  `Papers.«arxiv-2304.09418».dualHeatDirichletFunctional_perturbation_eq`,
  `Papers.«arxiv-2304.09418».hasDerivAt_dualHeatDirichletFunctional`,
  `Papers.«arxiv-2304.09418».dualHeatDirichletFunctional_le_of_weakResidual_eq_zero`: exact
  quadratic expansions, Gâteaux first derivatives, and concavity global maximizer optimality.
- `Papers.«arxiv-2304.09418».dualHeatWeakResidual_eq_zero_of_solution`,
  `Papers.«arxiv-2304.09418».dualHeatDirichletWeakResidual_eq_zero_of_solution`,
  `Papers.«arxiv-2304.09418».primal_recovery_of_dualHeatWeakResidual_eq_zero`,
  `Papers.«arxiv-2304.09418».primal_recovery_of_dualHeatDirichletWeakResidual_eq_zero`: classical
  solution consistency and weak-to-strong primal recovery (dual PDE, first-order primal PDE, and
  initial/lateral boundary traces).

## Source correspondence

- Subsection 2.2 (`\label{eq:primal_bc}`, `\label{eq:weak_heat}`): dual action functionals,
  Gâteaux first variations, consistency, and primal recovery for mixed and Dirichlet-right BCs.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_09418

/-! ### Dual Functionals and Weak Residuals -/

/-- Dual action functional $S[l, p]$ for the heat equation with mixed lateral boundary conditions
(prescribed temperature $\theta_l(t)$ at $x = 0$, prescribed gradient $\pi_r(t)$ at $x = L$, and
initial temperature $\theta_0(x)$ at $t = 0$). -/
def dualHeatFunctional (k L T : ℝ) (θ₀ θ_l π_r : ℝ → ℝ) (l p : ℝ → ℝ → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) -
    (∫ x in (0 : ℝ)..L, θ₀ x * l x 0) -
    (∫ t in (0 : ℝ)..T, θ_l t * p 0 t) -
    (∫ t in (0 : ℝ)..T, k * π_r t * l L t)

/-- Definitional unfolding of `dualHeatFunctional`. -/
theorem dualHeatFunctional_def (k L T : ℝ) (θ₀ θ_l π_r : ℝ → ℝ) (l p : ℝ → ℝ → ℝ) :
    dualHeatFunctional k L T θ₀ θ_l π_r l p =
      -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) -
        (∫ x in (0 : ℝ)..L, θ₀ x * l x 0) -
        (∫ t in (0 : ℝ)..T, θ_l t * p 0 t) -
        (∫ t in (0 : ℝ)..T, k * π_r t * l L t) := by rfl

/-- Pointwise evaluation of `dualHeatFunctional`. -/
@[simp, grind =]
theorem dualHeatFunctional_apply (k L T : ℝ) (θ₀ θ_l π_r : ℝ → ℝ) (l p : ℝ → ℝ → ℝ) :
    dualHeatFunctional k L T θ₀ θ_l π_r l p =
      -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) -
        (∫ x in (0 : ℝ)..L, θ₀ x * l x 0) -
        (∫ t in (0 : ℝ)..T, θ_l t * p 0 t) -
        (∫ t in (0 : ℝ)..T, k * π_r t * l L t) := by rfl

/-- First-variation weak residual of `dualHeatFunctional` at `(l, p)` in direction `(δl, δp)`. -/
def dualHeatWeakResidual (k L T : ℝ) (θ₀ θ_l π_r : ℝ → ℝ) (l p δl δp : ℝ → ℝ → ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialX δp x t * (partialX p x t + partialT l x t)) -
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) -
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialT δl x t * (partialX p x t + partialT l x t)) +
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialX δl x t * (k * (p x t - k * partialX l x t))) -
    (∫ x in (0 : ℝ)..L, θ₀ x * δl x 0) -
    (∫ t in (0 : ℝ)..T, θ_l t * δp 0 t) -
    (∫ t in (0 : ℝ)..T, k * π_r t * δl L t)

/-- Definitional unfolding of `dualHeatWeakResidual`. -/
theorem dualHeatWeakResidual_def (k L T : ℝ) (θ₀ θ_l π_r : ℝ → ℝ) (l p δl δp : ℝ → ℝ → ℝ) :
    dualHeatWeakResidual k L T θ₀ θ_l π_r l p δl δp =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δp x t * (partialX p x t + partialT l x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δl x t * (partialX p x t + partialT l x t)) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δl x t * (k * (p x t - k * partialX l x t))) -
        (∫ x in (0 : ℝ)..L, θ₀ x * δl x 0) -
        (∫ t in (0 : ℝ)..T, θ_l t * δp 0 t) -
        (∫ t in (0 : ℝ)..T, k * π_r t * δl L t) := by rfl

/-- Pointwise evaluation of `dualHeatWeakResidual`. -/
@[simp, grind =]
theorem dualHeatWeakResidual_apply (k L T : ℝ) (θ₀ θ_l π_r : ℝ → ℝ) (l p δl δp : ℝ → ℝ → ℝ) :
    dualHeatWeakResidual k L T θ₀ θ_l π_r l p δl δp =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δp x t * (partialX p x t + partialT l x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δl x t * (partialX p x t + partialT l x t)) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δl x t * (k * (p x t - k * partialX l x t))) -
        (∫ x in (0 : ℝ)..L, θ₀ x * δl x 0) -
        (∫ t in (0 : ℝ)..T, θ_l t * δp 0 t) -
        (∫ t in (0 : ℝ)..T, k * π_r t * δl L t) := by rfl

/-- Dual action functional $S_{\mathrm{Dir}}[l, p]$ for the heat equation with Dirichlet boundary
conditions at both spatial endpoints ($\theta_l(t)$ at $x = 0$ and $\theta_r(t)$ at $x = L$). -/
def dualHeatDirichletFunctional (k L T : ℝ) (θ₀ θ_l θ_r : ℝ → ℝ) (l p : ℝ → ℝ → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) -
    (∫ x in (0 : ℝ)..L, θ₀ x * l x 0) +
    (∫ t in (0 : ℝ)..T, θ_r t * p L t) -
    (∫ t in (0 : ℝ)..T, θ_l t * p 0 t)

/-- Definitional unfolding of `dualHeatDirichletFunctional`. -/
theorem dualHeatDirichletFunctional_def (k L T : ℝ) (θ₀ θ_l θ_r : ℝ → ℝ) (l p : ℝ → ℝ → ℝ) :
    dualHeatDirichletFunctional k L T θ₀ θ_l θ_r l p =
      -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) -
        (∫ x in (0 : ℝ)..L, θ₀ x * l x 0) +
        (∫ t in (0 : ℝ)..T, θ_r t * p L t) -
        (∫ t in (0 : ℝ)..T, θ_l t * p 0 t) := by rfl

/-- Pointwise evaluation of `dualHeatDirichletFunctional`. -/
@[simp, grind =]
theorem dualHeatDirichletFunctional_apply (k L T : ℝ) (θ₀ θ_l θ_r : ℝ → ℝ) (l p : ℝ → ℝ → ℝ) :
    dualHeatDirichletFunctional k L T θ₀ θ_l θ_r l p =
      -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) -
        (∫ x in (0 : ℝ)..L, θ₀ x * l x 0) +
        (∫ t in (0 : ℝ)..T, θ_r t * p L t) -
        (∫ t in (0 : ℝ)..T, θ_l t * p 0 t) := by rfl

/-- First-variation weak residual of `dualHeatDirichletFunctional` at `(l, p)` in direction
`(δl, δp)`. -/
def dualHeatDirichletWeakResidual (k L T : ℝ) (θ₀ θ_l θ_r : ℝ → ℝ) (l p δl δp : ℝ → ℝ → ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialX δp x t * (partialX p x t + partialT l x t)) -
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) -
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialT δl x t * (partialX p x t + partialT l x t)) +
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialX δl x t * (k * (p x t - k * partialX l x t))) -
    (∫ x in (0 : ℝ)..L, θ₀ x * δl x 0) +
    (∫ t in (0 : ℝ)..T, θ_r t * δp L t) -
    (∫ t in (0 : ℝ)..T, θ_l t * δp 0 t)

/-- Definitional unfolding of `dualHeatDirichletWeakResidual`. -/
theorem dualHeatDirichletWeakResidual_def (k L T : ℝ) (θ₀ θ_l θ_r : ℝ → ℝ)
    (l p δl δp : ℝ → ℝ → ℝ) :
    dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r l p δl δp =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δp x t * (partialX p x t + partialT l x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δl x t * (partialX p x t + partialT l x t)) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δl x t * (k * (p x t - k * partialX l x t))) -
        (∫ x in (0 : ℝ)..L, θ₀ x * δl x 0) +
        (∫ t in (0 : ℝ)..T, θ_r t * δp L t) -
        (∫ t in (0 : ℝ)..T, θ_l t * δp 0 t) := by rfl

/-- Pointwise evaluation of `dualHeatDirichletWeakResidual`. -/
@[simp, grind =]
theorem dualHeatDirichletWeakResidual_apply (k L T : ℝ) (θ₀ θ_l θ_r : ℝ → ℝ)
    (l p δl δp : ℝ → ℝ → ℝ) :
    dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r l p δl δp =
      -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δp x t * (partialX p x t + partialT l x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δl x t * (partialX p x t + partialT l x t)) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δl x t * (k * (p x t - k * partialX l x t))) -
        (∫ x in (0 : ℝ)..L, θ₀ x * δl x 0) +
        (∫ t in (0 : ℝ)..T, θ_r t * δp L t) -
        (∫ t in (0 : ℝ)..T, θ_l t * δp 0 t) := by rfl

/-! ### Quadratic Expansions, Gâteaux First Variations, and Concavity Optimality -/

private theorem bulk_perturbation_quadratic (k L T ε : ℝ) {l p δl δp : ℝ → ℝ → ℝ}
    (hl : ContDiff ℝ 1 (Function.uncurry l)) (hp : ContDiff ℝ 1 (Function.uncurry p))
    (hδl : ContDiff ℝ 1 (Function.uncurry δl)) (hδp : ContDiff ℝ 1 (Function.uncurry δp)) :
    -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      ((partialX (fun y s ↦ p y s + ε * δp y s) x t +
          partialT (fun y s ↦ l y s + ε * δl y s) x t) ^ 2 +
        ((p x t + ε * δp x t) - k * partialX (fun y s ↦ l y s + ε * δl y s) x t) ^ 2)) =
    -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) +
      ε * (-(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
              partialX δp x t * (partialX p x t + partialT l x t)) -
            (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) -
            (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
              partialT δl x t * (partialX p x t + partialT l x t)) +
            (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
              partialX δl x t * (k * (p x t - k * partialX l x t)))) -
      (1 / 2 : ℝ) * ε ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        ((partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2)) := by
  have hc0 : Continuous (Function.uncurry fun x t ↦
      (partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2) :=
    (((continuous_uncurry_partialX hp).add (continuous_uncurry_partialT hl)).pow 2).add
      ((hp.continuous.sub (continuous_const.mul (continuous_uncurry_partialX hl))).pow 2)
  have hc2 : Continuous (Function.uncurry fun x t ↦
      (partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2) :=
    (((continuous_uncurry_partialX hδp).add (continuous_uncurry_partialT hδl)).pow 2).add
      ((hδp.continuous.sub (continuous_const.mul (continuous_uncurry_partialX hδl))).pow 2)
  have hca : Continuous (Function.uncurry fun x t ↦
      partialX δp x t * (partialX p x t + partialT l x t)) :=
    (continuous_uncurry_partialX hδp).mul
      ((continuous_uncurry_partialX hp).add (continuous_uncurry_partialT hl))
  have hcb : Continuous (Function.uncurry fun x t ↦ δp x t * (p x t - k * partialX l x t)) :=
    hδp.continuous.mul (hp.continuous.sub (continuous_const.mul (continuous_uncurry_partialX hl)))
  have hcc : Continuous (Function.uncurry fun x t ↦
      partialT δl x t * (partialX p x t + partialT l x t)) :=
    (continuous_uncurry_partialT hδl).mul
      ((continuous_uncurry_partialX hp).add (continuous_uncurry_partialT hl))
  have hcd : Continuous (Function.uncurry fun x t ↦
      partialX δl x t * (k * (p x t - k * partialX l x t))) :=
    (continuous_uncurry_partialX hδl).mul
      (continuous_const.mul
        (hp.continuous.sub (continuous_const.mul (continuous_uncurry_partialX hl))))
  have hc1 : Continuous (Function.uncurry fun x t ↦
      2 * ε * (partialX δp x t * (partialX p x t + partialT l x t) +
        δp x t * (p x t - k * partialX l x t) +
        partialT δl x t * (partialX p x t + partialT l x t) -
        partialX δl x t * (k * (p x t - k * partialX l x t)))) :=
    continuous_const.mul (((hca.add hcb).add hcc).sub hcd)
  have hce2 : Continuous (Function.uncurry fun x t ↦
      ε ^ 2 * ((partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2)) :=
    continuous_const.mul hc2
  have hpt : ∀ x t,
      ((partialX (fun y s ↦ p y s + ε * δp y s) x t +
          partialT (fun y s ↦ l y s + ε * δl y s) x t) ^ 2 +
        ((p x t + ε * δp x t) - k * partialX (fun y s ↦ l y s + ε * δl y s) x t) ^ 2) =
      ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2) +
        2 * ε * (partialX δp x t * (partialX p x t + partialT l x t) +
          δp x t * (p x t - k * partialX l x t) +
          partialT δl x t * (partialX p x t + partialT l x t) -
          partialX δl x t * (k * (p x t - k * partialX l x t))) +
        ε ^ 2 * ((partialX δp x t + partialT δl x t) ^ 2 +
          (δp x t - k * partialX δl x t) ^ 2) := fun x t ↦ by
    rw [partialX_add (differentiableAt_partialX_arg hp x t)
      ((differentiableAt_partialX_arg hδp x t).const_mul ε),
      partialT_add (differentiableAt_partialT_arg hl x t)
      ((differentiableAt_partialT_arg hδl x t).const_mul ε),
      partialX_add (differentiableAt_partialX_arg hl x t)
      ((differentiableAt_partialX_arg hδl x t).const_mul ε),
      partialX_const_mul, partialT_const_mul, partialX_const_mul]
    ring
  have hexp : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      ((partialX (fun y s ↦ p y s + ε * δp y s) x t +
          partialT (fun y s ↦ l y s + ε * δl y s) x t) ^ 2 +
        ((p x t + ε * δp x t) - k * partialX (fun y s ↦ l y s + ε * δl y s) x t) ^ 2)) =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) +
      2 * ε * ((∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δp x t * (partialX p x t + partialT l x t)) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δl x t * (partialX p x t + partialT l x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δl x t * (k * (p x t - k * partialX l x t)))) +
      ε ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        ((partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2)) := by
    have h1 : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        ((partialX (fun y s ↦ p y s + ε * δp y s) x t +
            partialT (fun y s ↦ l y s + ε * δl y s) x t) ^ 2 +
          ((p x t + ε * δp x t) - k * partialX (fun y s ↦ l y s + ε * δl y s) x t) ^ 2)) =
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          ((partialX p x t + partialT l x t) ^ 2 + (p x t - k * partialX l x t) ^ 2)) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          2 * ε * (partialX δp x t * (partialX p x t + partialT l x t) +
            δp x t * (p x t - k * partialX l x t) +
            partialT δl x t * (partialX p x t + partialT l x t) -
            partialX δl x t * (k * (p x t - k * partialX l x t)))) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          ε ^ 2 * ((partialX δp x t + partialT δl x t) ^ 2 +
            (δp x t - k * partialX δl x t) ^ 2)) := by
      have hi0 := intervalIntegrable_intX L 0 T hc0
      have hi1 := intervalIntegrable_intX L 0 T hc1
      have hi2 := intervalIntegrable_intX L 0 T hce2
      rw [← intervalIntegral.integral_add hi0 hi1,
        ← intervalIntegral.integral_add (hi0.add hi1) hi2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hx0 := intervalIntegrable_sliceX 0 L t hc0
      have hx1 := intervalIntegrable_sliceX 0 L t hc1
      have hx2 := intervalIntegrable_sliceX 0 L t hce2
      rw [← intervalIntegral.integral_add hx0 hx1,
        ← intervalIntegral.integral_add (hx0.add hx1) hx2]
      exact intervalIntegral.integral_congr fun x _ ↦ hpt x t
    have hlin : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        2 * ε * (partialX δp x t * (partialX p x t + partialT l x t) +
          δp x t * (p x t - k * partialX l x t) +
          partialT δl x t * (partialX p x t + partialT l x t) -
          partialX δl x t * (k * (p x t - k * partialX l x t)))) =
        2 * ε * ((∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
            partialX δp x t * (partialX p x t + partialT l x t)) +
          (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) +
          (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
            partialT δl x t * (partialX p x t + partialT l x t)) -
          (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
            partialX δl x t * (k * (p x t - k * partialX l x t)))) := by
      have hia := intervalIntegrable_intX L 0 T hca
      have hib := intervalIntegrable_intX L 0 T hcb
      have hic := intervalIntegrable_intX L 0 T hcc
      have hid := intervalIntegrable_intX L 0 T hcd
      rw [← intervalIntegral.integral_add hia hib,
        ← intervalIntegral.integral_add (hia.add hib) hic,
        ← intervalIntegral.integral_sub ((hia.add hib).add hic) hid,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hxa := intervalIntegrable_sliceX 0 L t hca
      have hxb := intervalIntegrable_sliceX 0 L t hcb
      have hxc := intervalIntegrable_sliceX 0 L t hcc
      have hxd := intervalIntegrable_sliceX 0 L t hcd
      rw [← intervalIntegral.integral_add hxa hxb,
        ← intervalIntegral.integral_add (hxa.add hxb) hxc,
        ← intervalIntegral.integral_sub ((hxa.add hxb).add hxc) hxd,
        ← intervalIntegral.integral_const_mul]
    have hquad : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        ε ^ 2 * ((partialX δp x t + partialT δl x t) ^ 2 +
          (δp x t - k * partialX δl x t) ^ 2)) =
        ε ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          ((partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_const_mul _ _
    rw [h1, hlin, hquad]
  rw [hexp]; ring

private theorem bdry_perturbation_time (a b ε : ℝ) {w : ℝ → ℝ} {f δf : ℝ → ℝ → ℝ}
    (x : ℝ) (hw : ContinuousOn w (Set.uIcc a b))
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hδf : ContDiff ℝ 1 (Function.uncurry δf)) :
    (∫ t in a..b, w t * (f x t + ε * δf x t)) =
      (∫ t in a..b, w t * f x t) + ε * (∫ t in a..b, w t * δf x t) := by
  have hi1 : IntervalIntegrable (fun t ↦ w t * f x t) MeasureTheory.volume a b :=
    (hw.mul (hf.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ ε * (w t * δf x t)) MeasureTheory.volume a b :=
    (continuousOn_const.mul (hw.mul (hδf.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn)).intervalIntegrable
  rw [show (fun t ↦ w t * (f x t + ε * δf x t)) =
      fun t ↦ w t * f x t + ε * (w t * δf x t) by ext t; ring,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]

private theorem bdry_perturbation_space (a b ε : ℝ) {w : ℝ → ℝ} {f δf : ℝ → ℝ → ℝ}
    (t : ℝ) (hw : ContinuousOn w (Set.uIcc a b))
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hδf : ContDiff ℝ 1 (Function.uncurry δf)) :
    (∫ x in a..b, w x * (f x t + ε * δf x t)) =
      (∫ x in a..b, w x * f x t) + ε * (∫ x in a..b, w x * δf x t) := by
  have hi1 : IntervalIntegrable (fun x ↦ w x * f x t) MeasureTheory.volume a b :=
    (hw.mul (hf.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x ↦ ε * (w x * δf x t)) MeasureTheory.volume a b :=
    (continuousOn_const.mul (hw.mul (hδf.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn)).intervalIntegrable
  rw [show (fun x ↦ w x * (f x t + ε * δf x t)) =
      fun x ↦ w x * f x t + ε * (w x * δf x t) by ext x; ring,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]

/-- Exact quadratic expansion and concavity identity for `dualHeatFunctional` along any $C^1$
perturbation `(l + ε • δl, p + ε • δp)` with continuous boundary data `(θ₀, θ_l, π_r)`. -/
theorem dualHeatFunctional_perturbation_eq (k L T ε : ℝ) {θ₀ θ_l π_r : ℝ → ℝ}
    {l p δl δp : ℝ → ℝ → ℝ}
    (hθ₀ : ContinuousOn θ₀ (Set.uIcc 0 L)) (hθ_l : ContinuousOn θ_l (Set.uIcc 0 T))
    (hπ_r : ContinuousOn π_r (Set.uIcc 0 T))
    (hl : ContDiff ℝ 1 (Function.uncurry l)) (hp : ContDiff ℝ 1 (Function.uncurry p))
    (hδl : ContDiff ℝ 1 (Function.uncurry δl)) (hδp : ContDiff ℝ 1 (Function.uncurry δp)) :
    dualHeatFunctional k L T θ₀ θ_l π_r
      (fun x t ↦ l x t + ε * δl x t) (fun x t ↦ p x t + ε * δp x t) =
    dualHeatFunctional k L T θ₀ θ_l π_r l p +
      ε * dualHeatWeakResidual k L T θ₀ θ_l π_r l p δl δp -
      (1 / 2 : ℝ) * ε ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        ((partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2)) := by
  have hbulk := bulk_perturbation_quadratic k L T ε hl hp hδl hδp
  have hb1 := bdry_perturbation_space 0 L ε 0 hθ₀ hl hδl
  have hb2 := bdry_perturbation_time 0 T ε 0 hθ_l hp hδp
  have hb3 := bdry_perturbation_time 0 T ε L (w := fun t ↦ k * π_r t)
    (continuousOn_const.mul hπ_r) hl hδl
  simp only [dualHeatFunctional_apply, dualHeatWeakResidual_apply]
  rw [hbulk, hb1, hb2, hb3]; ring

/-- Exact Gâteaux derivative of `dualHeatFunctional` at `(l, p)` in direction `(δl, δp)`:
`deriv` at `0` equals `dualHeatWeakResidual`. -/
theorem hasDerivAt_dualHeatFunctional (k L T : ℝ) {θ₀ θ_l π_r : ℝ → ℝ}
    {l p δl δp : ℝ → ℝ → ℝ}
    (hθ₀ : ContinuousOn θ₀ (Set.uIcc 0 L)) (hθ_l : ContinuousOn θ_l (Set.uIcc 0 T))
    (hπ_r : ContinuousOn π_r (Set.uIcc 0 T))
    (hl : ContDiff ℝ 1 (Function.uncurry l)) (hp : ContDiff ℝ 1 (Function.uncurry p))
    (hδl : ContDiff ℝ 1 (Function.uncurry δl)) (hδp : ContDiff ℝ 1 (Function.uncurry δp)) :
    HasDerivAt
      (fun ε ↦ dualHeatFunctional k L T θ₀ θ_l π_r
        (fun x t ↦ l x t + ε * δl x t) (fun x t ↦ p x t + ε * δp x t))
      (dualHeatWeakResidual k L T θ₀ θ_l π_r l p δl δp) 0 := by
  let S0 := dualHeatFunctional k L T θ₀ θ_l π_r l p
  let R := dualHeatWeakResidual k L T θ₀ θ_l π_r l p δl δp
  let Q := ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
    ((partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2)
  have hfn : (fun ε ↦ dualHeatFunctional k L T θ₀ θ_l π_r
      (fun x t ↦ l x t + ε * δl x t) (fun x t ↦ p x t + ε * δp x t)) =
      fun ε ↦ S0 + ε * R - (1 / 2 : ℝ) * ε ^ 2 * Q :=
    funext fun ε ↦ dualHeatFunctional_perturbation_eq k L T ε hθ₀ hθ_l hπ_r hl hp hδl hδp
  rw [hfn]
  have hd : HasDerivAt (fun ε : ℝ ↦ S0 + ε * R - (1 / 2 : ℝ) * (ε ^ 2) * Q)
      (0 + 1 * R - (1 / 2 : ℝ) * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * Q) 0 :=
    ((hasDerivAt_const 0 S0).add ((hasDerivAt_id 0).mul_const R)).sub
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const Q)
  dsimp only [R]
  exact hd.congr_deriv (by ring)

/-- Exact quadratic expansion for `dualHeatDirichletFunctional` along any $C^1$ perturbation
`(l + ε • δl, p + ε • δp)` with continuous boundary data `(θ₀, θ_l, θ_r)`. -/
theorem dualHeatDirichletFunctional_perturbation_eq (k L T ε : ℝ) {θ₀ θ_l θ_r : ℝ → ℝ}
    {l p δl δp : ℝ → ℝ → ℝ}
    (hθ₀ : ContinuousOn θ₀ (Set.uIcc 0 L)) (hθ_l : ContinuousOn θ_l (Set.uIcc 0 T))
    (hθ_r : ContinuousOn θ_r (Set.uIcc 0 T))
    (hl : ContDiff ℝ 1 (Function.uncurry l)) (hp : ContDiff ℝ 1 (Function.uncurry p))
    (hδl : ContDiff ℝ 1 (Function.uncurry δl)) (hδp : ContDiff ℝ 1 (Function.uncurry δp)) :
    dualHeatDirichletFunctional k L T θ₀ θ_l θ_r
      (fun x t ↦ l x t + ε * δl x t) (fun x t ↦ p x t + ε * δp x t) =
    dualHeatDirichletFunctional k L T θ₀ θ_l θ_r l p +
      ε * dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r l p δl δp -
      (1 / 2 : ℝ) * ε ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        ((partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2)) := by
  have hbulk := bulk_perturbation_quadratic k L T ε hl hp hδl hδp
  have hb1 := bdry_perturbation_space 0 L ε 0 hθ₀ hl hδl
  have hb2 := bdry_perturbation_time 0 T ε L hθ_r hp hδp
  have hb3 := bdry_perturbation_time 0 T ε 0 hθ_l hp hδp
  simp only [dualHeatDirichletFunctional_apply, dualHeatDirichletWeakResidual_apply]
  rw [hbulk, hb1, hb2, hb3]; ring

/-- Exact Gâteaux derivative of `dualHeatDirichletFunctional` at `(l, p)` in direction
`(δl, δp)`. -/
theorem hasDerivAt_dualHeatDirichletFunctional (k L T : ℝ) {θ₀ θ_l θ_r : ℝ → ℝ}
    {l p δl δp : ℝ → ℝ → ℝ}
    (hθ₀ : ContinuousOn θ₀ (Set.uIcc 0 L)) (hθ_l : ContinuousOn θ_l (Set.uIcc 0 T))
    (hθ_r : ContinuousOn θ_r (Set.uIcc 0 T))
    (hl : ContDiff ℝ 1 (Function.uncurry l)) (hp : ContDiff ℝ 1 (Function.uncurry p))
    (hδl : ContDiff ℝ 1 (Function.uncurry δl)) (hδp : ContDiff ℝ 1 (Function.uncurry δp)) :
    HasDerivAt
      (fun ε ↦ dualHeatDirichletFunctional k L T θ₀ θ_l θ_r
        (fun x t ↦ l x t + ε * δl x t) (fun x t ↦ p x t + ε * δp x t))
      (dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r l p δl δp) 0 := by
  let S0 := dualHeatDirichletFunctional k L T θ₀ θ_l θ_r l p
  let R := dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r l p δl δp
  let Q := ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
    ((partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2)
  have hfn : (fun ε ↦ dualHeatDirichletFunctional k L T θ₀ θ_l θ_r
      (fun x t ↦ l x t + ε * δl x t) (fun x t ↦ p x t + ε * δp x t)) =
      fun ε ↦ S0 + ε * R - (1 / 2 : ℝ) * ε ^ 2 * Q :=
    funext fun ε ↦ dualHeatDirichletFunctional_perturbation_eq k L T ε hθ₀ hθ_l hθ_r hl hp hδl hδp
  rw [hfn]
  have hd : HasDerivAt (fun ε : ℝ ↦ S0 + ε * R - (1 / 2 : ℝ) * (ε ^ 2) * Q)
      (0 + 1 * R - (1 / 2 : ℝ) * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * Q) 0 :=
    ((hasDerivAt_const 0 S0).add ((hasDerivAt_id 0).mul_const R)).sub
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const Q)
  dsimp only [R]
  exact hd.congr_deriv (by ring)

/-- Concavity upper bound (global maximizer optimality) for `dualHeatFunctional`: whenever the
weak residual vanishes along `(δl, δp)` and `0 ≤ L`, `0 ≤ T`, the perturbed action never exceeds
`dualHeatFunctional k L T θ₀ θ_l π_r l p`. -/
theorem dualHeatFunctional_le_of_weakResidual_eq_zero {k L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    {θ₀ θ_l π_r : ℝ → ℝ} {l p δl δp : ℝ → ℝ → ℝ}
    (hθ₀ : ContinuousOn θ₀ (Set.uIcc 0 L)) (hθ_l : ContinuousOn θ_l (Set.uIcc 0 T))
    (hπ_r : ContinuousOn π_r (Set.uIcc 0 T))
    (hl : ContDiff ℝ 1 (Function.uncurry l)) (hp : ContDiff ℝ 1 (Function.uncurry p))
    (hδl : ContDiff ℝ 1 (Function.uncurry δl)) (hδp : ContDiff ℝ 1 (Function.uncurry δp))
    (hres : dualHeatWeakResidual k L T θ₀ θ_l π_r l p δl δp = 0) (ε : ℝ) :
    dualHeatFunctional k L T θ₀ θ_l π_r
      (fun x t ↦ l x t + ε * δl x t) (fun x t ↦ p x t + ε * δp x t) ≤
      dualHeatFunctional k L T θ₀ θ_l π_r l p := by
  rw [dualHeatFunctional_perturbation_eq k L T ε hθ₀ hθ_l hπ_r hl hp hδl hδp, hres, mul_zero,
    add_zero]
  have hQ : 0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      ((partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2) :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦
      intervalIntegral.integral_nonneg hL fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hterm : 0 ≤ (1 / 2 : ℝ) * ε ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      ((partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2)) :=
    mul_nonneg (by positivity) hQ
  linarith

/-- Concavity upper bound (global maximizer optimality) for `dualHeatDirichletFunctional`:
whenever the weak residual vanishes along `(δl, δp)` and `0 ≤ L`, `0 ≤ T`, the perturbed action
never exceeds `dualHeatDirichletFunctional k L T θ₀ θ_l θ_r l p`. -/
theorem dualHeatDirichletFunctional_le_of_weakResidual_eq_zero {k L T : ℝ} (hL : 0 ≤ L)
    (hT : 0 ≤ T) {θ₀ θ_l θ_r : ℝ → ℝ} {l p δl δp : ℝ → ℝ → ℝ}
    (hθ₀ : ContinuousOn θ₀ (Set.uIcc 0 L)) (hθ_l : ContinuousOn θ_l (Set.uIcc 0 T))
    (hθ_r : ContinuousOn θ_r (Set.uIcc 0 T))
    (hl : ContDiff ℝ 1 (Function.uncurry l)) (hp : ContDiff ℝ 1 (Function.uncurry p))
    (hδl : ContDiff ℝ 1 (Function.uncurry δl)) (hδp : ContDiff ℝ 1 (Function.uncurry δp))
    (hres : dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r l p δl δp = 0) (ε : ℝ) :
    dualHeatDirichletFunctional k L T θ₀ θ_l θ_r
      (fun x t ↦ l x t + ε * δl x t) (fun x t ↦ p x t + ε * δp x t) ≤
      dualHeatDirichletFunctional k L T θ₀ θ_l θ_r l p := by
  rw [dualHeatDirichletFunctional_perturbation_eq k L T ε hθ₀ hθ_l hθ_r hl hp hδl hδp, hres,
    mul_zero, add_zero]
  have hQ : 0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      ((partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2) :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦
      intervalIntegral.integral_nonneg hL fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hterm : 0 ≤ (1 / 2 : ℝ) * ε ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      ((partialX δp x t + partialT δl x t) ^ 2 + (δp x t - k * partialX δl x t) ^ 2)) :=
    mul_nonneg (by positivity) hQ
  linarith

/-! ### Classical Solution Consistency and Primal Recovery -/

/-- Consistency of the mixed-BC weak formulation with smooth classical dual solutions: if `(p, l)`
solves `IsDualHeatSolution k L T p l` and satisfies the primal initial/lateral boundary conditions
`θ = θ₀` at `t = 0`, `θ = θ_l` at `x = 0`, and `π = π_r` at `x = L`, then
`dualHeatWeakResidual` vanishes for every $C^1$ test pair `(δl, δp)` with `δl(0, ·) = 0`,
`δp(L, ·) = 0`, and `δl(·, T) = 0`. -/
theorem dualHeatWeakResidual_eq_zero_of_solution {k L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {θ₀ θ_l π_r : ℝ → ℝ} {l p δl δp : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l))
    (hsol : IsDualHeatSolution k L T p l)
    (hθ₀ : ∀ x ∈ Set.Icc 0 L, heatDtPTheta p l x 0 = θ₀ x)
    (hθ_l : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p l 0 t = θ_l t)
    (hπ_r : ∀ t ∈ Set.Icc 0 T, heatDtPPi k p l L t = π_r t)
    (hδl : ContDiff ℝ 1 (Function.uncurry δl)) (hδp : ContDiff ℝ 1 (Function.uncurry δp))
    (hδl_left : ∀ t ∈ Set.Icc 0 T, δl 0 t = 0)
    (hδp_right : ∀ t ∈ Set.Icc 0 T, δp L t = 0)
    (hδl_top : ∀ x ∈ Set.Icc 0 L, δl x T = 0) :
    dualHeatWeakResidual k L T θ₀ θ_l π_r l p δl δp = 0 := by
  have hweak := dualHeatUnconstrainedWeakIdentity hL hT hp hl hsol hδp hδl
  have hb_p : (∫ t in (0 : ℝ)..T,
      (δp L t * (partialX p L t + partialT l L t) -
        δp 0 t * (partialX p 0 t + partialT l 0 t))) =
      -(∫ t in (0 : ℝ)..T, θ_l t * δp 0 t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have h0 := hθ_l t ht; simp only [heatDtPTheta_apply] at h0
    rw [hδp_right t ht, h0]; ring
  have hb_tb : (∫ x in (0 : ℝ)..L,
      (δl x T * (partialX p x T + partialT l x T) -
        δl x 0 * (partialX p x 0 + partialT l x 0))) =
      -(∫ x in (0 : ℝ)..L, θ₀ x * δl x 0) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hL.le] at hx
    have h0 := hθ₀ x hx; simp only [heatDtPTheta_apply] at h0
    rw [hδl_top x hx, h0]; ring
  have hb_lx : (∫ t in (0 : ℝ)..T,
      (δl L t * (k * (p L t - k * partialX l L t)) -
        δl 0 t * (k * (p 0 t - k * partialX l 0 t)))) =
      ∫ t in (0 : ℝ)..T, k * π_r t * δl L t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have hL' := hπ_r t ht; simp only [heatDtPPi_apply] at hL'
    rw [hδl_left t ht, hL']; ring
  rw [dualHeatWeakResidual_apply]
  linarith [hweak, hb_p, hb_tb, hb_lx]

/-- Consistency of the Dirichlet-BC weak formulation with smooth classical dual solutions: if
`(p, l)` solves `IsDualHeatSolution k L T p l` and satisfies `θ = θ₀` at `t = 0`, `θ = θ_l` at
`x = 0`, and `θ = θ_r` at `x = L`, then `dualHeatDirichletWeakResidual` vanishes for every $C^1$
test pair `(δl, δp)` with `δl(0, ·) = 0`, `δl(L, ·) = 0`, and `δl(·, T) = 0`. -/
theorem dualHeatDirichletWeakResidual_eq_zero_of_solution {k L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {θ₀ θ_l θ_r : ℝ → ℝ} {l p δl δp : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l))
    (hsol : IsDualHeatSolution k L T p l)
    (hθ₀ : ∀ x ∈ Set.Icc 0 L, heatDtPTheta p l x 0 = θ₀ x)
    (hθ_l : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p l 0 t = θ_l t)
    (hθ_r : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p l L t = θ_r t)
    (hδl : ContDiff ℝ 1 (Function.uncurry δl)) (hδp : ContDiff ℝ 1 (Function.uncurry δp))
    (hδl_left : ∀ t ∈ Set.Icc 0 T, δl 0 t = 0)
    (hδl_right : ∀ t ∈ Set.Icc 0 T, δl L t = 0)
    (hδl_top : ∀ x ∈ Set.Icc 0 L, δl x T = 0) :
    dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r l p δl δp = 0 := by
  have hp1 : ContDiff ℝ 1 (Function.uncurry p) := hp.of_le (by norm_num)
  have hl1 : ContDiff ℝ 1 (Function.uncurry l) := hl.of_le (by norm_num)
  have hweak := dualHeatUnconstrainedWeakIdentity hL hT hp hl hsol hδp hδl
  have hb_p : (∫ t in (0 : ℝ)..T,
      (δp L t * (partialX p L t + partialT l L t) -
        δp 0 t * (partialX p 0 t + partialT l 0 t))) =
      (∫ t in (0 : ℝ)..T, θ_r t * δp L t) - (∫ t in (0 : ℝ)..T, θ_l t * δp 0 t) := by
    have hcR : IntervalIntegrable (fun t ↦ θ_r t * δp L t) MeasureTheory.volume 0 T := by
      have hcontR : ContinuousOn (fun t ↦ θ_r t * δp L t) (Set.Icc 0 T) := by
        have hc : Continuous (fun t ↦ heatDtPTheta p l L t * δp L t) :=
          ((continuous_uncurry_heatDtPTheta hp1 hl1).comp
            (continuous_const.prodMk continuous_id)).mul
            (hδp.continuous.comp (continuous_const.prodMk continuous_id))
        exact hc.continuousOn.congr fun t ht ↦ by dsimp only; rw [hθ_r t ht]
      exact hcontR.intervalIntegrable_of_Icc hT.le
    have hcL : IntervalIntegrable (fun t ↦ θ_l t * δp 0 t) MeasureTheory.volume 0 T := by
      have hcontL : ContinuousOn (fun t ↦ θ_l t * δp 0 t) (Set.Icc 0 T) := by
        have hc : Continuous (fun t ↦ heatDtPTheta p l 0 t * δp 0 t) :=
          ((continuous_uncurry_heatDtPTheta hp1 hl1).comp
            (continuous_const.prodMk continuous_id)).mul
            (hδp.continuous.comp (continuous_const.prodMk continuous_id))
        exact hc.continuousOn.congr fun t ht ↦ by dsimp only; rw [hθ_l t ht]
      exact hcontL.intervalIntegrable_of_Icc hT.le
    rw [← intervalIntegral.integral_sub hcR hcL]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have h0 := hθ_l t ht; have hR := hθ_r t ht
    simp only [heatDtPTheta_apply] at h0 hR
    rw [h0, hR]; ring
  have hb_tb : (∫ x in (0 : ℝ)..L,
      (δl x T * (partialX p x T + partialT l x T) -
        δl x 0 * (partialX p x 0 + partialT l x 0))) =
      -(∫ x in (0 : ℝ)..L, θ₀ x * δl x 0) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hL.le] at hx
    have h0 := hθ₀ x hx; simp only [heatDtPTheta_apply] at h0
    rw [hδl_top x hx, h0]; ring
  have hb_lx : (∫ t in (0 : ℝ)..T,
      (δl L t * (k * (p L t - k * partialX l L t)) -
        δl 0 t * (k * (p 0 t - k * partialX l 0 t)))) = 0 := by
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hT.le] at ht
    rw [hδl_left t ht, hδl_right t ht]; ring
  rw [dualHeatDirichletWeakResidual_apply]
  linarith [hweak, hb_p, hb_tb, hb_lx]

private theorem contDiff_prod_field {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun x t ↦ φ x * ψ t) :=
  (hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd)

private theorem hasCompactSupport_prod_field {φ ψ : ℝ → ℝ}
    (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (Function.uncurry fun x t ↦ φ x * ψ t) :=
  HasCompactSupport.of_support_subset_isCompact (hφ.isCompact.prod hψ.isCompact) fun _ hp ↦
    ⟨subset_tsupport φ (left_ne_zero_of_mul hp), subset_tsupport ψ (right_ne_zero_of_mul hp)⟩

private theorem hasCompactSupport_zero_fun :
    HasCompactSupport (Function.uncurry (fun _ _ : ℝ ↦ (0 : ℝ))) := by
  rw [HasCompactSupport, show Function.uncurry (fun _ _ : ℝ ↦ (0 : ℝ)) = 0 from rfl,
    tsupport_zero]
  exact isCompact_empty

private theorem bulk_ibp_p (k L T : ℝ) {p l δp : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l))
    (hδp : ContDiff ℝ 1 (Function.uncurry δp)) :
    -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialX δp x t * (partialX p x t + partialT l x t)) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) =
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (partialXX p x t + partialXT l x t + k * partialX l x t - p x t) * δp x t) -
    (∫ t in (0 : ℝ)..T,
      (δp L t * heatDtPTheta p l L t - δp 0 t * heatDtPTheta p l 0 t)) := by
  have hp1 : ContDiff ℝ 1 (Function.uncurry p) := hp.of_le (by norm_num)
  have hl1 : ContDiff ℝ 1 (Function.uncurry l) := hl.of_le (by norm_num)
  have hθ1 : ContDiff ℝ 1 (Function.uncurry (heatDtPTheta p l)) := by
    have heq : Function.uncurry (heatDtPTheta p l) =
        fun q : ℝ × ℝ ↦ Function.uncurry (partialX p) q + Function.uncurry (partialT l) q := by
      ext ⟨x, t⟩; simp [heatDtPTheta_apply]
    rw [heq]
    exact (contDiff_one_uncurry_partialX hp).add (contDiff_one_uncurry_partialT hl)
  have hibp := double_spatial_ibp L T hδp hθ1
  have h1 : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      δp x t * partialX (heatDtPTheta p l) x t) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * heatDtPPi k p l x t) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialXX p x t + partialXT l x t + k * partialX l x t - p x t) * δp x t := by
    have hcA : Continuous (Function.uncurry fun x t ↦ δp x t * partialX (heatDtPTheta p l) x t) :=
      hδp.continuous.mul (continuous_uncurry_partialX hθ1)
    have hcB : Continuous (Function.uncurry fun x t ↦ δp x t * heatDtPPi k p l x t) :=
      hδp.continuous.mul (continuous_uncurry_heatDtPPi k hp1 hl1)
    rw [← intervalIntegral.integral_sub (intervalIntegrable_intX L 0 T hcA)
      (intervalIntegrable_intX L 0 T hcB)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_sub (intervalIntegrable_sliceX 0 L t hcA)
      (intervalIntegrable_sliceX 0 L t hcB)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [partialX_heatDtPTheta hp hl x t, heatDtPPi_apply]; ring
  have hθ_eq : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      partialX δp x t * (partialX p x t + partialT l x t)) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialX δp x t * heatDtPTheta p l x t := by
    simp only [heatDtPTheta_apply]
  have hπ_eq : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * heatDtPPi k p l x t := by
    simp only [heatDtPPi_apply]
  rw [hθ_eq, hπ_eq]
  linarith [hibp, h1]

private theorem bulk_ibp_l (k L T : ℝ) {p l δl : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l))
    (hδl : ContDiff ℝ 1 (Function.uncurry δl)) :
    -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialT δl x t * (partialX p x t + partialT l x t)) +
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialX δl x t * (k * (p x t - k * partialX l x t))) =
    (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      (k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t) *
        δl x t) -
    (∫ x in (0 : ℝ)..L, (δl x T * heatDtPTheta p l x T - δl x 0 * heatDtPTheta p l x 0)) +
    (∫ t in (0 : ℝ)..T,
      (δl L t * (k * heatDtPPi k p l L t) - δl 0 t * (k * heatDtPPi k p l 0 t))) := by
  have hp1 : ContDiff ℝ 1 (Function.uncurry p) := hp.of_le (by norm_num)
  have hl1 : ContDiff ℝ 1 (Function.uncurry l) := hl.of_le (by norm_num)
  have hθ1 : ContDiff ℝ 1 (Function.uncurry (heatDtPTheta p l)) := by
    have heq : Function.uncurry (heatDtPTheta p l) =
        fun q : ℝ × ℝ ↦ Function.uncurry (partialX p) q + Function.uncurry (partialT l) q := by
      ext ⟨x, t⟩; simp [heatDtPTheta_apply]
    rw [heq]
    exact (contDiff_one_uncurry_partialX hp).add (contDiff_one_uncurry_partialT hl)
  have hπ1 : ContDiff ℝ 1 (Function.uncurry (fun x t ↦ k * heatDtPPi k p l x t)) := by
    have heq : Function.uncurry (fun x t ↦ k * heatDtPPi k p l x t) =
        fun q : ℝ × ℝ ↦ k * (Function.uncurry p q - k * Function.uncurry (partialX l) q) := by
      ext ⟨x, t⟩; simp [heatDtPPi_apply]
    rw [heq]
    exact contDiff_const.mul (hp1.sub (contDiff_const.mul (contDiff_one_uncurry_partialX hl)))
  have hibp_t := double_temporal_ibp L T hδl hθ1
  have hibp_x := double_spatial_ibp L T hδl hπ1
  have h2 : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      δl x t * partialT (heatDtPTheta p l) x t) -
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        δl x t * partialX (fun y s ↦ k * heatDtPPi k p l y s) x t) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t) *
          δl x t := by
    have hcA : Continuous (Function.uncurry fun x t ↦ δl x t * partialT (heatDtPTheta p l) x t) :=
      hδl.continuous.mul (continuous_uncurry_partialT hθ1)
    have hcB : Continuous (Function.uncurry fun x t ↦
        δl x t * partialX (fun y s ↦ k * heatDtPPi k p l y s) x t) :=
      hδl.continuous.mul (continuous_uncurry_partialX hπ1)
    rw [← intervalIntegral.integral_sub (intervalIntegrable_intX L 0 T hcA)
      (intervalIntegrable_intX L 0 T hcB)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_sub (intervalIntegrable_sliceX 0 L t hcA)
      (intervalIntegrable_sliceX 0 L t hcB)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [partialT_heatDtPTheta hp hl x t, partialX_const_mul_heatDtPPi k hp hl x t]; ring
  have hθ_eq : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      partialT δl x t * (partialX p x t + partialT l x t)) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, partialT δl x t * heatDtPTheta p l x t := by
    simp only [heatDtPTheta_apply]
  have hπ_eq : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
      partialX δl x t * (k * (p x t - k * partialX l x t))) =
      ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        partialX δl x t * (k * heatDtPPi k p l x t) := by
    simp only [heatDtPPi_apply]
  rw [hθ_eq, hπ_eq]
  linarith [hibp_t, hibp_x, h2]

private theorem recover_pde1_of_bulk_vanish {k L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {p l : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l))
    (hvanish : ∀ φ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 L → ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioo 0 T →
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialXX p x t + partialXT l x t + k * partialX l x t - p x t) * (φ x * ψ t)) = 0) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
      partialXX p x t + partialXT l x t + k * partialX l x t - p x t = 0 := by
  have hl1 : ContDiff ℝ 1 (Function.uncurry l) := hl.of_le (by norm_num)
  let G : ℝ → ℝ → ℝ := fun x t ↦
    partialXX p x t + partialXT l x t + k * partialX l x t - p x t
  have hGcont : Continuous (Function.uncurry G) := by
    have heq : Function.uncurry G = fun q : ℝ × ℝ ↦
        Function.uncurry (partialXX p) q + Function.uncurry (partialXT l) q +
          k * Function.uncurry (partialX l) q - Function.uncurry p q := rfl
    rw [heq]
    exact (((continuous_uncurry_partialXX hp).add (continuous_uncurry_partialXT hl)).add
      (continuous_const.mul (continuous_uncurry_partialX hl1))).sub hp.continuous
  have hslice : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 L →
      ∀ t ∈ Set.Icc 0 T, (∫ x in (0 : ℝ)..L, G x t * φ x) = 0 := fun φ hφ hφ_supp hφ_ts t ht ↦ by
    refine TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hT
      (TauCeti.continuousOn_intervalIntegral_snd hL.le
        (hGcont.comp continuous_swap).continuousOn hφ.continuous.continuousOn)
      (fun ψ hψ hψ_supp hψ_ts ↦ ?_) t ht
    have hswap : (∫ s in (0 : ℝ)..T, (∫ x in (0 : ℝ)..L, (Function.uncurry G ∘ Prod.swap) (s, x) *
          φ x) * ψ s) =
        ∫ s in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, G x s * (φ x * ψ s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const (ψ s)
        (fun x ↦ (Function.uncurry G ∘ Prod.swap) (s, x) * φ x)]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair]; ring
    rw [hswap]
    exact hvanish φ ψ hφ hφ_supp hφ_ts hψ hψ_supp hψ_ts
  intro x hx t ht
  exact TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hL
    ((hGcont.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (fun φ hφ hφ_supp hφ_ts ↦ hslice φ hφ hφ_supp hφ_ts t ht) x hx

private theorem recover_pde2_of_bulk_vanish {k L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {p l : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l))
    (hvanish : ∀ φ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 L → ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioo 0 T →
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t) *
          (φ x * ψ t)) = 0) :
    ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
      k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t = 0 := by
  have hp1 : ContDiff ℝ 1 (Function.uncurry p) := hp.of_le (by norm_num)
  let G : ℝ → ℝ → ℝ := fun x t ↦
    k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t
  have hGcont : Continuous (Function.uncurry G) := by
    have heq : Function.uncurry G = fun q : ℝ × ℝ ↦
        k ^ 2 * Function.uncurry (partialXX l) q + Function.uncurry (partialTT l) q +
          Function.uncurry (partialTX p) q - k * Function.uncurry (partialX p) q := rfl
    rw [heq]
    exact (((continuous_const.mul (continuous_uncurry_partialXX hl)).add
      (continuous_uncurry_partialTT hl)).add (continuous_uncurry_partialTX hp)).sub
      (continuous_const.mul (continuous_uncurry_partialX hp1))
  have hslice : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 L →
      ∀ t ∈ Set.Icc 0 T, (∫ x in (0 : ℝ)..L, G x t * φ x) = 0 := fun φ hφ hφ_supp hφ_ts t ht ↦ by
    refine TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hT
      (TauCeti.continuousOn_intervalIntegral_snd hL.le
        (hGcont.comp continuous_swap).continuousOn hφ.continuous.continuousOn)
      (fun ψ hψ hψ_supp hψ_ts ↦ ?_) t ht
    have hswap : (∫ s in (0 : ℝ)..T, (∫ x in (0 : ℝ)..L, (Function.uncurry G ∘ Prod.swap) (s, x) *
          φ x) * ψ s) =
        ∫ s in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, G x s * (φ x * ψ s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const (ψ s)
        (fun x ↦ (Function.uncurry G ∘ Prod.swap) (s, x) * φ x)]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair]; ring
    rw [hswap]
    exact hvanish φ ψ hφ hφ_supp hφ_ts hψ hψ_supp hψ_ts
  intro x hx t ht
  exact TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hL
    ((hGcont.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (fun φ hφ hφ_supp hφ_ts ↦ hslice φ hφ hφ_supp hφ_ts t ht) x hx

private theorem cutoff_zero_val {a b : ℝ} (hab : a < b) :
    TauCeti.smoothEndpointCutoff (b - a) 1 (a - a) = 1 ∧
      TauCeti.smoothEndpointCutoff (b - a) 1 (b - a) = 0 := by
  refine ⟨by simp [TauCeti.smoothEndpointCutoff_zero],
    TauCeti.smoothEndpointCutoff_eq_zero_of_le_abs (by linarith) ?_⟩
  rw [div_one, abs_of_pos (by linarith)]

private theorem cutoff_right_val {a b : ℝ} (hab : a < b) :
    TauCeti.smoothEndpointCutoff (b - a) 1 (b - b) = 1 ∧
      TauCeti.smoothEndpointCutoff (b - a) 1 (a - b) = 0 := by
  refine ⟨by simp [TauCeti.smoothEndpointCutoff_zero],
    TauCeti.smoothEndpointCutoff_eq_zero_of_le_abs (by linarith) ?_⟩
  rw [div_one, abs_of_neg (by linarith)]; linarith

/-- Variational primal recovery theorem (mixed Neumann-right boundary conditions): if $C^2$ dual
fields `(p, l)` on `[0, L] × [0, T]` (`0 < k`, `0 < L`, `0 < T`) with continuous boundary data
`(θ₀, θ_l, π_r)` satisfy `dualHeatWeakResidual k L T θ₀ θ_l π_r l p δl δp = 0` for all smooth
compactly supported test pairs `(δl, δp)` vanishing on the essential dual boundaries
`δl(0, ·) = 0`, `δp(L, ·) = 0`, `δl(·, T) = 0`, then `(p, l)` solves `IsDualHeatSolution k L T p l`
(equivalently `(heatDtPTheta p l, heatDtPPi k p l)` solves `IsPrimalHeatFirstOrder k L T`) and
recovers the primal initial and lateral boundary traces `heatDtPTheta p l x 0 = θ₀ x` on `[0, L]`,
`heatDtPTheta p l 0 t = θ_l t` on `[0, T]`, and `heatDtPPi k p l L t = π_r t` on `[0, T]`. -/
theorem primal_recovery_of_dualHeatWeakResidual_eq_zero {k L T : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hT : 0 < T) {θ₀ θ_l π_r : ℝ → ℝ} {l p : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l))
    (hθ₀ : ContinuousOn θ₀ (Set.Icc 0 L)) (hθ_l : ContinuousOn θ_l (Set.Icc 0 T))
    (hπ_r : ContinuousOn π_r (Set.Icc 0 T))
    (hweak : ∀ δl δp : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δl) → HasCompactSupport (Function.uncurry δl) →
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δp) → HasCompactSupport (Function.uncurry δp) →
      (∀ t ∈ Set.Icc 0 T, δl 0 t = 0) →
      (∀ t ∈ Set.Icc 0 T, δp L t = 0) →
      (∀ x ∈ Set.Icc 0 L, δl x T = 0) →
      dualHeatWeakResidual k L T θ₀ θ_l π_r l p δl δp = 0) :
    IsDualHeatSolution k L T p l ∧
      IsPrimalHeatFirstOrder k L T (heatDtPTheta p l) (heatDtPPi k p l) ∧
      (∀ x ∈ Set.Icc 0 L, heatDtPTheta p l x 0 = θ₀ x) ∧
      (∀ t ∈ Set.Icc 0 T, heatDtPTheta p l 0 t = θ_l t) ∧
      (∀ t ∈ Set.Icc 0 T, heatDtPPi k p l L t = π_r t) := by
  have hp1 : ContDiff ℝ 1 (Function.uncurry p) := hp.of_le (by norm_num)
  have hl1 : ContDiff ℝ 1 (Function.uncurry l) := hl.of_le (by norm_num)
  have hp_id : ∀ δp : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δp) → HasCompactSupport (Function.uncurry δp) →
      (∀ t ∈ Set.Icc 0 T, δp L t = 0) →
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialXX p x t + partialXT l x t + k * partialX l x t - p x t) * δp x t) +
      (∫ t in (0 : ℝ)..T, (heatDtPTheta p l 0 t - θ_l t) * δp 0 t) = 0 := by
    intro δp hδp hδp_s hδp_R
    have hw := hweak (fun _ _ ↦ 0) δp contDiff_const hasCompactSupport_zero_fun
      hδp hδp_s (fun _ _ ↦ rfl) hδp_R (fun _ _ ↦ rfl)
    have hibp := bulk_ibp_p k L T hp hl (hδp.of_le (by exact mod_cast le_top))
    have hbR : (∫ t in (0 : ℝ)..T,
        (δp L t * heatDtPTheta p l L t - δp 0 t * heatDtPTheta p l 0 t)) =
        -(∫ t in (0 : ℝ)..T, heatDtPTheta p l 0 t * δp 0 t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht; rw [hδp_R t ht]; ring
    have hθ_int : IntervalIntegrable (fun t ↦ θ_l t * δp 0 t) MeasureTheory.volume 0 T :=
      (hθ_l.mul (hδp.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn).intervalIntegrable_of_Icc hT.le
    have hdtp_int : IntervalIntegrable (fun t ↦ heatDtPTheta p l 0 t * δp 0 t)
        MeasureTheory.volume 0 T :=
      ((((continuous_uncurry_heatDtPTheta hp1 hl1).comp
        (continuous_const.prodMk continuous_id)).mul
        (hδp.continuous.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable 0 T)
    have hdiff : (∫ t in (0 : ℝ)..T, (heatDtPTheta p l 0 t - θ_l t) * δp 0 t) =
        (∫ t in (0 : ℝ)..T, heatDtPTheta p l 0 t * δp 0 t) -
          (∫ t in (0 : ℝ)..T, θ_l t * δp 0 t) := by
      rw [← intervalIntegral.integral_sub hdtp_int hθ_int]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hzero_l : dualHeatWeakResidual k L T θ₀ θ_l π_r l p (fun _ _ ↦ 0) δp =
        -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δp x t * (partialX p x t + partialT l x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) -
        (∫ t in (0 : ℝ)..T, θ_l t * δp 0 t) := by
      simp [dualHeatWeakResidual_apply]
    linarith [hw, hibp, hbR, hdiff, hzero_l]
  have hl_id : ∀ δl : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δl) → HasCompactSupport (Function.uncurry δl) →
      (∀ t ∈ Set.Icc 0 T, δl 0 t = 0) → (∀ x ∈ Set.Icc 0 L, δl x T = 0) →
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t) *
          δl x t) +
      (∫ x in (0 : ℝ)..L, (heatDtPTheta p l x 0 - θ₀ x) * δl x 0) +
      (∫ t in (0 : ℝ)..T, (k * (heatDtPPi k p l L t - π_r t)) * δl L t) = 0 := by
    intro δl hδl hδl_s hδl_L hδl_T
    have hw := hweak δl (fun _ _ ↦ 0) hδl hδl_s contDiff_const hasCompactSupport_zero_fun
      hδl_L (fun _ _ ↦ rfl) hδl_T
    have hibp := bulk_ibp_l k L T hp hl (hδl.of_le (by exact mod_cast le_top))
    have hbtb : (∫ x in (0 : ℝ)..L,
        (δl x T * heatDtPTheta p l x T - δl x 0 * heatDtPTheta p l x 0)) =
        -(∫ x in (0 : ℝ)..L, heatDtPTheta p l x 0 * δl x 0) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hL.le] at hx; rw [hδl_T x hx]; ring
    have hblx : (∫ t in (0 : ℝ)..T,
        (δl L t * (k * heatDtPPi k p l L t) - δl 0 t * (k * heatDtPPi k p l 0 t))) =
        ∫ t in (0 : ℝ)..T, (k * heatDtPPi k p l L t) * δl L t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht; rw [hδl_L t ht]; ring
    have hθ₀_int : IntervalIntegrable (fun x ↦ θ₀ x * δl x 0) MeasureTheory.volume 0 L :=
      (hθ₀.mul (hδl.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn).intervalIntegrable_of_Icc hL.le
    have hdtp0_int : IntervalIntegrable (fun x ↦ heatDtPTheta p l x 0 * δl x 0)
        MeasureTheory.volume 0 L :=
      ((((continuous_uncurry_heatDtPTheta hp1 hl1).comp
        (continuous_id.prodMk continuous_const)).mul
        (hδl.continuous.comp
          (continuous_id.prodMk continuous_const))).intervalIntegrable 0 L)
    have hπ_int : IntervalIntegrable (fun t ↦ k * π_r t * δl L t) MeasureTheory.volume 0 T :=
      ((continuousOn_const.mul hπ_r).mul (hδl.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn).intervalIntegrable_of_Icc hT.le
    have hdtpπ_int : IntervalIntegrable (fun t ↦ (k * heatDtPPi k p l L t) * δl L t)
        MeasureTheory.volume 0 T :=
      (((continuous_const.mul ((continuous_uncurry_heatDtPPi k hp1 hl1).comp
        (continuous_const.prodMk continuous_id))).mul
        (hδl.continuous.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable 0 T)
    have hd1 : (∫ x in (0 : ℝ)..L, (heatDtPTheta p l x 0 - θ₀ x) * δl x 0) =
        (∫ x in (0 : ℝ)..L, heatDtPTheta p l x 0 * δl x 0) -
          (∫ x in (0 : ℝ)..L, θ₀ x * δl x 0) := by
      rw [← intervalIntegral.integral_sub hdtp0_int hθ₀_int]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hd2 : (∫ t in (0 : ℝ)..T, (k * (heatDtPPi k p l L t - π_r t)) * δl L t) =
        (∫ t in (0 : ℝ)..T, (k * heatDtPPi k p l L t) * δl L t) -
          (∫ t in (0 : ℝ)..T, k * π_r t * δl L t) := by
      rw [← intervalIntegral.integral_sub hdtpπ_int hπ_int]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hzero_p : dualHeatWeakResidual k L T θ₀ θ_l π_r l p δl (fun _ _ ↦ 0) =
        -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δl x t * (partialX p x t + partialT l x t)) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δl x t * (k * (p x t - k * partialX l x t))) -
        (∫ x in (0 : ℝ)..L, θ₀ x * δl x 0) -
        (∫ t in (0 : ℝ)..T, k * π_r t * δl L t) := by
      simp [dualHeatWeakResidual_apply]
    linarith [hw, hibp, hbtb, hblx, hd1, hd2, hzero_p]
  have hpde1_Icc : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
      partialXX p x t + partialXT l x t + k * partialX l x t - p x t = 0 := by
    refine recover_pde1_of_bulk_vanish hL hT hp hl fun φ ψ hφ hφ_s hφ_t hψ hψ_s hψ_t ↦ ?_
    have hφL : φ L = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl L (hφ_t hm).2
    have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hφ_t hm).1
    have h := hp_id (fun x t ↦ φ x * ψ t) (contDiff_prod_field hφ hψ)
      (hasCompactSupport_prod_field hφ_s hψ_s) (fun t _ ↦ by simp [hφL])
    simpa [hφ0] using h
  have hpde2_Icc : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
      k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t = 0 := by
    refine recover_pde2_of_bulk_vanish hL hT hp hl fun φ ψ hφ hφ_s hφ_t hψ hψ_s hψ_t ↦ ?_
    have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hφ_t hm).1
    have hφL : φ L = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl L (hφ_t hm).2
    have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hψ_t hm).1
    have hψT : ψ T = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl T (hψ_t hm).2
    have h := hl_id (fun x t ↦ φ x * ψ t) (contDiff_prod_field hφ hψ)
      (hasCompactSupport_prod_field hφ_s hψ_s) (fun t _ ↦ by simp [hφ0])
      (fun x _ ↦ by simp [hψT])
    simpa [hψ0, hφL] using h
  have hsol : IsDualHeatSolution k L T p l :=
    (isDualHeatSolution_iff k L T p l).mpr fun x hx t ht ↦
      ⟨hpde1_Icc x (Set.Ioo_subset_Icc_self hx) t (Set.Ioo_subset_Icc_self ht),
        hpde2_Icc x (Set.Ioo_subset_Icc_self hx) t (Set.Ioo_subset_Icc_self ht)⟩
  have hprimal := (isDualHeatSolution_iff_isPrimalHeatFirstOrder k L T hp hl).mp hsol
  have hθ_l_cont : ContinuousOn (fun t ↦ heatDtPTheta p l 0 t - θ_l t) (Set.Icc 0 T) :=
    ((continuous_uncurry_heatDtPTheta hp1 hl1).comp
      (continuous_const.prodMk continuous_id)).continuousOn.sub hθ_l
  have hθ_l_rec : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p l 0 t = θ_l t := by
    have hzero : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p l 0 t - θ_l t = 0 := by
      refine TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_eq_zero hT hθ_l_cont
        fun ψ hψ hψ_s ↦ ?_
      let χ : ℝ → ℝ := fun x ↦ TauCeti.smoothEndpointCutoff (L - 0) 1 (x - 0)
      have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
        (TauCeti.contDiff_smoothEndpointCutoff (L - 0) 1 (n := (⊤ : ℕ∞))).comp
          (contDiff_id.sub contDiff_const)
      have hχ_s : HasCompactSupport χ :=
        (TauCeti.hasCompactSupport_smoothEndpointCutoff (L - 0) 1).comp_homeomorph
          (Homeomorph.subRight 0)
      obtain ⟨hχ0, hχL⟩ := cutoff_zero_val hL
      have hχ0' : χ 0 = 1 := hχ0
      have hχL' : χ L = 0 := hχL
      have h := hp_id (fun x t ↦ χ x * ψ t) (contDiff_prod_field hχ hψ)
        (hasCompactSupport_prod_field hχ_s hψ_s) (fun t _ ↦ by simp [hχL'])
      have hbulk0 : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          (partialXX p x t + partialXT l x t + k * partialX l x t - p x t) * (χ x * ψ t)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hT.le] at ht
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hL.le] at hx; rw [hpde1_Icc x hx t ht, zero_mul]
      rw [hbulk0, zero_add] at h
      simpa [hχ0'] using h
    exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)
  have hθ₀_cont : ContinuousOn (fun x ↦ heatDtPTheta p l x 0 - θ₀ x) (Set.Icc 0 L) :=
    ((continuous_uncurry_heatDtPTheta hp1 hl1).comp
      (continuous_id.prodMk continuous_const)).continuousOn.sub hθ₀
  have hθ₀_rec : ∀ x ∈ Set.Icc 0 L, heatDtPTheta p l x 0 = θ₀ x := by
    have hzero : ∀ x ∈ Set.Icc 0 L, heatDtPTheta p l x 0 - θ₀ x = 0 := by
      refine TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hL hθ₀_cont
        fun φ hφ hφ_s hφ_t ↦ ?_
      have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hφ_t hm).1
      have hφL : φ L = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl L (hφ_t hm).2
      let χ : ℝ → ℝ := fun t ↦ TauCeti.smoothEndpointCutoff (T - 0) 1 (t - 0)
      have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
        (TauCeti.contDiff_smoothEndpointCutoff (T - 0) 1 (n := (⊤ : ℕ∞))).comp
          (contDiff_id.sub contDiff_const)
      have hχ_s : HasCompactSupport χ :=
        (TauCeti.hasCompactSupport_smoothEndpointCutoff (T - 0) 1).comp_homeomorph
          (Homeomorph.subRight 0)
      obtain ⟨hχ0, hχT⟩ := cutoff_zero_val hT
      have hχ0' : χ 0 = 1 := hχ0
      have hχT' : χ T = 0 := hχT
      have h := hl_id (fun x t ↦ φ x * χ t) (contDiff_prod_field hφ hχ)
        (hasCompactSupport_prod_field hφ_s hχ_s) (fun t _ ↦ by simp [hφ0])
        (fun x _ ↦ by simp [hχT'])
      have hbulk0 : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          (k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t) *
            (φ x * χ t)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hT.le] at ht
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hL.le] at hx; rw [hpde2_Icc x hx t ht, zero_mul]
      rw [hbulk0, zero_add] at h
      simpa [hφL, hχ0'] using h
    exact fun x hx ↦ sub_eq_zero.mp (hzero x hx)
  have hπ_r_cont : ContinuousOn (fun t ↦ k * (heatDtPPi k p l L t - π_r t)) (Set.Icc 0 T) :=
    continuousOn_const.mul (((continuous_uncurry_heatDtPPi k hp1 hl1).comp
      (continuous_const.prodMk continuous_id)).continuousOn.sub hπ_r)
  have hπ_r_rec : ∀ t ∈ Set.Icc 0 T, heatDtPPi k p l L t = π_r t := by
    have hzero : ∀ t ∈ Set.Icc 0 T, k * (heatDtPPi k p l L t - π_r t) = 0 := by
      refine TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hT hπ_r_cont
        fun ψ hψ hψ_s hψ_t ↦ ?_
      have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hψ_t hm).1
      have hψT : ψ T = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl T (hψ_t hm).2
      let χ : ℝ → ℝ := fun x ↦ TauCeti.smoothEndpointCutoff (L - 0) 1 (x - L)
      have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
        (TauCeti.contDiff_smoothEndpointCutoff (L - 0) 1 (n := (⊤ : ℕ∞))).comp
          (contDiff_id.sub contDiff_const)
      have hχ_s : HasCompactSupport χ :=
        (TauCeti.hasCompactSupport_smoothEndpointCutoff (L - 0) 1).comp_homeomorph
          (Homeomorph.subRight L)
      obtain ⟨hχL, hχ0⟩ := cutoff_right_val hL
      have hχL' : χ L = 1 := hχL
      have hχ0' : χ 0 = 0 := hχ0
      have h := hl_id (fun x t ↦ χ x * ψ t) (contDiff_prod_field hχ hψ)
        (hasCompactSupport_prod_field hχ_s hψ_s) (fun t _ ↦ by simp [hχ0'])
        (fun x _ ↦ by simp [hψT])
      have hbulk0 : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          (k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t) *
            (χ x * ψ t)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hT.le] at ht
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hL.le] at hx; rw [hpde2_Icc x hx t ht, zero_mul]
      rw [hbulk0, zero_add] at h
      simpa [hψ0, hχL'] using h
    exact fun t ht ↦ sub_eq_zero.mp ((mul_eq_zero.mp (hzero t ht)).resolve_left hk.ne')
  exact ⟨hsol, hprimal, hθ₀_rec, hθ_l_rec, hπ_r_rec⟩

/-- Variational primal recovery theorem (Dirichlet boundary conditions at both lateral endpoints):
if $C^2$ dual fields `(p, l)` on `[0, L] × [0, T]` (`0 < L`, `0 < T`) with continuous boundary data
`(θ₀, θ_l, θ_r)` satisfy `dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r l p δl δp = 0` for all
smooth compactly supported test pairs `(δl, δp)` vanishing on the essential dual boundaries
`δl(0, ·) = 0`, `δl(L, ·) = 0`, `δl(·, T) = 0`, then `(p, l)` solves `IsDualHeatSolution k L T p l`
(equivalently `(heatDtPTheta p l, heatDtPPi k p l)` solves `IsPrimalHeatFirstOrder k L T`) and
recovers the primal initial and lateral boundary traces `heatDtPTheta p l x 0 = θ₀ x` on `[0, L]`,
`heatDtPTheta p l 0 t = θ_l t` on `[0, T]`, and `heatDtPTheta p l L t = θ_r t` on `[0, T]`. -/
theorem primal_recovery_of_dualHeatDirichletWeakResidual_eq_zero {k L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) {θ₀ θ_l θ_r : ℝ → ℝ} {l p : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hl : ContDiff ℝ 2 (Function.uncurry l))
    (hθ₀ : ContinuousOn θ₀ (Set.Icc 0 L)) (hθ_l : ContinuousOn θ_l (Set.Icc 0 T))
    (hθ_r : ContinuousOn θ_r (Set.Icc 0 T))
    (hweak : ∀ δl δp : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δl) → HasCompactSupport (Function.uncurry δl) →
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δp) → HasCompactSupport (Function.uncurry δp) →
      (∀ t ∈ Set.Icc 0 T, δl 0 t = 0) →
      (∀ t ∈ Set.Icc 0 T, δl L t = 0) →
      (∀ x ∈ Set.Icc 0 L, δl x T = 0) →
      dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r l p δl δp = 0) :
    IsDualHeatSolution k L T p l ∧
      IsPrimalHeatFirstOrder k L T (heatDtPTheta p l) (heatDtPPi k p l) ∧
      (∀ x ∈ Set.Icc 0 L, heatDtPTheta p l x 0 = θ₀ x) ∧
      (∀ t ∈ Set.Icc 0 T, heatDtPTheta p l 0 t = θ_l t) ∧
      (∀ t ∈ Set.Icc 0 T, heatDtPTheta p l L t = θ_r t) := by
  have hp1 : ContDiff ℝ 1 (Function.uncurry p) := hp.of_le (by norm_num)
  have hl1 : ContDiff ℝ 1 (Function.uncurry l) := hl.of_le (by norm_num)
  have hp_id : ∀ δp : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δp) → HasCompactSupport (Function.uncurry δp) →
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (partialXX p x t + partialXT l x t + k * partialX l x t - p x t) * δp x t) -
      (∫ t in (0 : ℝ)..T, (heatDtPTheta p l L t - θ_r t) * δp L t) +
      (∫ t in (0 : ℝ)..T, (heatDtPTheta p l 0 t - θ_l t) * δp 0 t) = 0 := by
    intro δp hδp hδp_s
    have hw := hweak (fun _ _ ↦ 0) δp contDiff_const hasCompactSupport_zero_fun
      hδp hδp_s (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hibp := bulk_ibp_p k L T hp hl (hδp.of_le (by exact mod_cast le_top))
    have hθr_int : IntervalIntegrable (fun t ↦ θ_r t * δp L t) MeasureTheory.volume 0 T :=
      (hθ_r.mul (hδp.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn).intervalIntegrable_of_Icc hT.le
    have hθl_int : IntervalIntegrable (fun t ↦ θ_l t * δp 0 t) MeasureTheory.volume 0 T :=
      (hθ_l.mul (hδp.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn).intervalIntegrable_of_Icc hT.le
    have hdtpR_int : IntervalIntegrable (fun t ↦ heatDtPTheta p l L t * δp L t)
        MeasureTheory.volume 0 T :=
      ((((continuous_uncurry_heatDtPTheta hp1 hl1).comp
        (continuous_const.prodMk continuous_id)).mul
        (hδp.continuous.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable 0 T)
    have hdtpL_int : IntervalIntegrable (fun t ↦ heatDtPTheta p l 0 t * δp 0 t)
        MeasureTheory.volume 0 T :=
      ((((continuous_uncurry_heatDtPTheta hp1 hl1).comp
        (continuous_const.prodMk continuous_id)).mul
        (hδp.continuous.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable 0 T)
    have hsub1 : (∫ t in (0 : ℝ)..T, (heatDtPTheta p l L t - θ_r t) * δp L t) =
        (∫ t in (0 : ℝ)..T, heatDtPTheta p l L t * δp L t) -
          (∫ t in (0 : ℝ)..T, θ_r t * δp L t) := by
      rw [← intervalIntegral.integral_sub hdtpR_int hθr_int]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hsub2 : (∫ t in (0 : ℝ)..T, (heatDtPTheta p l 0 t - θ_l t) * δp 0 t) =
        (∫ t in (0 : ℝ)..T, heatDtPTheta p l 0 t * δp 0 t) -
          (∫ t in (0 : ℝ)..T, θ_l t * δp 0 t) := by
      rw [← intervalIntegral.integral_sub hdtpL_int hθl_int]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hb_split : (∫ t in (0 : ℝ)..T,
        (δp L t * heatDtPTheta p l L t - δp 0 t * heatDtPTheta p l 0 t)) =
        (∫ t in (0 : ℝ)..T, heatDtPTheta p l L t * δp L t) -
          (∫ t in (0 : ℝ)..T, heatDtPTheta p l 0 t * δp 0 t) := by
      rw [← intervalIntegral.integral_sub hdtpR_int hdtpL_int]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hzero_l : dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r l p (fun _ _ ↦ 0) δp =
        -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δp x t * (partialX p x t + partialT l x t)) -
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, δp x t * (p x t - k * partialX l x t)) +
        (∫ t in (0 : ℝ)..T, θ_r t * δp L t) - (∫ t in (0 : ℝ)..T, θ_l t * δp 0 t) := by
      simp [dualHeatDirichletWeakResidual_apply]
    linarith [hw, hibp, hsub1, hsub2, hb_split, hzero_l]
  have hl_id : ∀ δl : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry δl) → HasCompactSupport (Function.uncurry δl) →
      (∀ t ∈ Set.Icc 0 T, δl 0 t = 0) → (∀ t ∈ Set.Icc 0 T, δl L t = 0) →
      (∀ x ∈ Set.Icc 0 L, δl x T = 0) →
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
        (k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t) *
          δl x t) +
      (∫ x in (0 : ℝ)..L, (heatDtPTheta p l x 0 - θ₀ x) * δl x 0) = 0 := by
    intro δl hδl hδl_s hδl_L hδl_R hδl_T
    have hw := hweak δl (fun _ _ ↦ 0) hδl hδl_s contDiff_const hasCompactSupport_zero_fun
      hδl_L hδl_R hδl_T
    have hibp := bulk_ibp_l k L T hp hl (hδl.of_le (by exact mod_cast le_top))
    have hbtb : (∫ x in (0 : ℝ)..L,
        (δl x T * heatDtPTheta p l x T - δl x 0 * heatDtPTheta p l x 0)) =
        -(∫ x in (0 : ℝ)..L, heatDtPTheta p l x 0 * δl x 0) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hL.le] at hx; rw [hδl_T x hx]; ring
    have hblx : (∫ t in (0 : ℝ)..T,
        (δl L t * (k * heatDtPPi k p l L t) - δl 0 t * (k * heatDtPPi k p l 0 t))) = 0 := by
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le hT.le] at ht; rw [hδl_L t ht, hδl_R t ht]; ring
    have hθ₀_int : IntervalIntegrable (fun x ↦ θ₀ x * δl x 0) MeasureTheory.volume 0 L :=
      (hθ₀.mul (hδl.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn).intervalIntegrable_of_Icc hL.le
    have hdtp0_int : IntervalIntegrable (fun x ↦ heatDtPTheta p l x 0 * δl x 0)
        MeasureTheory.volume 0 L :=
      ((((continuous_uncurry_heatDtPTheta hp1 hl1).comp
        (continuous_id.prodMk continuous_const)).mul
        (hδl.continuous.comp
          (continuous_id.prodMk continuous_const))).intervalIntegrable 0 L)
    have hd1 : (∫ x in (0 : ℝ)..L, (heatDtPTheta p l x 0 - θ₀ x) * δl x 0) =
        (∫ x in (0 : ℝ)..L, heatDtPTheta p l x 0 * δl x 0) -
          (∫ x in (0 : ℝ)..L, θ₀ x * δl x 0) := by
      rw [← intervalIntegral.integral_sub hdtp0_int hθ₀_int]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hzero_p : dualHeatDirichletWeakResidual k L T θ₀ θ_l θ_r l p δl (fun _ _ ↦ 0) =
        -(∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialT δl x t * (partialX p x t + partialT l x t)) +
        (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          partialX δl x t * (k * (p x t - k * partialX l x t))) -
        (∫ x in (0 : ℝ)..L, θ₀ x * δl x 0) := by
      simp [dualHeatDirichletWeakResidual_apply]
    linarith [hw, hibp, hbtb, hblx, hd1, hzero_p]
  have hpde1_Icc : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
      partialXX p x t + partialXT l x t + k * partialX l x t - p x t = 0 := by
    refine recover_pde1_of_bulk_vanish hL hT hp hl fun φ ψ hφ hφ_s hφ_t hψ hψ_s hψ_t ↦ ?_
    have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hφ_t hm).1
    have hφL : φ L = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl L (hφ_t hm).2
    have h := hp_id (fun x t ↦ φ x * ψ t) (contDiff_prod_field hφ hψ)
      (hasCompactSupport_prod_field hφ_s hψ_s)
    simpa [hφ0, hφL] using h
  have hpde2_Icc : ∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
      k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t = 0 := by
    refine recover_pde2_of_bulk_vanish hL hT hp hl fun φ ψ hφ hφ_s hφ_t hψ hψ_s hψ_t ↦ ?_
    have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hφ_t hm).1
    have hφL : φ L = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl L (hφ_t hm).2
    have hψ0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hψ_t hm).1
    have hψT : ψ T = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl T (hψ_t hm).2
    have h := hl_id (fun x t ↦ φ x * ψ t) (contDiff_prod_field hφ hψ)
      (hasCompactSupport_prod_field hφ_s hψ_s) (fun t _ ↦ by simp [hφ0])
      (fun t _ ↦ by simp [hφL]) (fun x _ ↦ by simp [hψT])
    simpa [hψ0] using h
  have hsol : IsDualHeatSolution k L T p l :=
    (isDualHeatSolution_iff k L T p l).mpr fun x hx t ht ↦
      ⟨hpde1_Icc x (Set.Ioo_subset_Icc_self hx) t (Set.Ioo_subset_Icc_self ht),
        hpde2_Icc x (Set.Ioo_subset_Icc_self hx) t (Set.Ioo_subset_Icc_self ht)⟩
  have hprimal := (isDualHeatSolution_iff_isPrimalHeatFirstOrder k L T hp hl).mp hsol
  have hθ_l_cont : ContinuousOn (fun t ↦ heatDtPTheta p l 0 t - θ_l t) (Set.Icc 0 T) :=
    ((continuous_uncurry_heatDtPTheta hp1 hl1).comp
      (continuous_const.prodMk continuous_id)).continuousOn.sub hθ_l
  have hθ_l_rec : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p l 0 t = θ_l t := by
    have hzero : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p l 0 t - θ_l t = 0 := by
      refine TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_eq_zero hT hθ_l_cont
        fun ψ hψ hψ_s ↦ ?_
      let χ : ℝ → ℝ := fun x ↦ TauCeti.smoothEndpointCutoff (L - 0) 1 (x - 0)
      have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
        (TauCeti.contDiff_smoothEndpointCutoff (L - 0) 1 (n := (⊤ : ℕ∞))).comp
          (contDiff_id.sub contDiff_const)
      have hχ_s : HasCompactSupport χ :=
        (TauCeti.hasCompactSupport_smoothEndpointCutoff (L - 0) 1).comp_homeomorph
          (Homeomorph.subRight 0)
      obtain ⟨hχ0, hχL⟩ := cutoff_zero_val hL
      have hχ0' : χ 0 = 1 := hχ0
      have hχL' : χ L = 0 := hχL
      have h := hp_id (fun x t ↦ χ x * ψ t) (contDiff_prod_field hχ hψ)
        (hasCompactSupport_prod_field hχ_s hψ_s)
      have hbulk0 : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          (partialXX p x t + partialXT l x t + k * partialX l x t - p x t) * (χ x * ψ t)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hT.le] at ht
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hL.le] at hx; rw [hpde1_Icc x hx t ht, zero_mul]
      rw [hbulk0] at h
      simpa [hχL', hχ0'] using h
    exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)
  have hθ_r_cont : ContinuousOn (fun t ↦ heatDtPTheta p l L t - θ_r t) (Set.Icc 0 T) :=
    ((continuous_uncurry_heatDtPTheta hp1 hl1).comp
      (continuous_const.prodMk continuous_id)).continuousOn.sub hθ_r
  have hθ_r_rec : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p l L t = θ_r t := by
    have hzero : ∀ t ∈ Set.Icc 0 T, heatDtPTheta p l L t - θ_r t = 0 := by
      refine TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_eq_zero hT hθ_r_cont
        fun ψ hψ hψ_s ↦ ?_
      let χ : ℝ → ℝ := fun x ↦ TauCeti.smoothEndpointCutoff (L - 0) 1 (x - L)
      have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
        (TauCeti.contDiff_smoothEndpointCutoff (L - 0) 1 (n := (⊤ : ℕ∞))).comp
          (contDiff_id.sub contDiff_const)
      have hχ_s : HasCompactSupport χ :=
        (TauCeti.hasCompactSupport_smoothEndpointCutoff (L - 0) 1).comp_homeomorph
          (Homeomorph.subRight L)
      obtain ⟨hχL, hχ0⟩ := cutoff_right_val hL
      have hχL' : χ L = 1 := hχL
      have hχ0' : χ 0 = 0 := hχ0
      have h := hp_id (fun x t ↦ χ x * ψ t) (contDiff_prod_field hχ hψ)
        (hasCompactSupport_prod_field hχ_s hψ_s)
      have hbulk0 : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          (partialXX p x t + partialXT l x t + k * partialX l x t - p x t) * (χ x * ψ t)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hT.le] at ht
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hL.le] at hx; rw [hpde1_Icc x hx t ht, zero_mul]
      rw [hbulk0, zero_sub] at h
      have h' : -(∫ t in (0 : ℝ)..T, (heatDtPTheta p l L t - θ_r t) * ψ t) = 0 := by
        simpa [hχL', hχ0'] using h
      exact neg_eq_zero.mp h'
    exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)
  have hθ₀_cont : ContinuousOn (fun x ↦ heatDtPTheta p l x 0 - θ₀ x) (Set.Icc 0 L) :=
    ((continuous_uncurry_heatDtPTheta hp1 hl1).comp
      (continuous_id.prodMk continuous_const)).continuousOn.sub hθ₀
  have hθ₀_rec : ∀ x ∈ Set.Icc 0 L, heatDtPTheta p l x 0 = θ₀ x := by
    have hzero : ∀ x ∈ Set.Icc 0 L, heatDtPTheta p l x 0 - θ₀ x = 0 := by
      refine TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero hL hθ₀_cont
        fun φ hφ hφ_s hφ_t ↦ ?_
      have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hφ_t hm).1
      have hφL : φ L = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl L (hφ_t hm).2
      let χ : ℝ → ℝ := fun t ↦ TauCeti.smoothEndpointCutoff (T - 0) 1 (t - 0)
      have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
        (TauCeti.contDiff_smoothEndpointCutoff (T - 0) 1 (n := (⊤ : ℕ∞))).comp
          (contDiff_id.sub contDiff_const)
      have hχ_s : HasCompactSupport χ :=
        (TauCeti.hasCompactSupport_smoothEndpointCutoff (T - 0) 1).comp_homeomorph
          (Homeomorph.subRight 0)
      obtain ⟨hχ0, hχT⟩ := cutoff_zero_val hT
      have hχ0' : χ 0 = 1 := hχ0
      have hχT' : χ T = 0 := hχT
      have h := hl_id (fun x t ↦ φ x * χ t) (contDiff_prod_field hφ hχ)
        (hasCompactSupport_prod_field hφ_s hχ_s) (fun t _ ↦ by simp [hφ0])
        (fun t _ ↦ by simp [hφL]) (fun x _ ↦ by simp [hχT'])
      have hbulk0 : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L,
          (k ^ 2 * partialXX l x t + partialTT l x t + partialTX p x t - k * partialX p x t) *
            (φ x * χ t)) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hT.le] at ht
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le hL.le] at hx; rw [hpde2_Icc x hx t ht, zero_mul]
      rw [hbulk0, zero_add] at h
      simpa [hχ0'] using h
    exact fun x hx ↦ sub_eq_zero.mp (hzero x hx)
  exact ⟨hsol, hprimal, hθ₀_rec, hθ_l_rec, hθ_r_rec⟩

end Papers.arxiv_2304_09418
