module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Oleksandr
   Bobrovnikov, Noah Palmer, Ekaterina Pniushkova, Daniel Abramowicz, "Inverse non-linear
   problem of the long wave run-up on coast", arXiv:2309.14553 (v1),
   https://arxiv.org/abs/2309.14553. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Shallow Water Equations and Carrier–Greenspan Transformation

Formalization of the 1+1 non-linear shallow water equations (SWE) for power-shaped bays with
cross-section `|y|^m`, dimensional scaling, the moving shoreline kinematic condition, and the
Carrier–Greenspan hodograph transformation from Section 2 and Section 3 of Rybkin, Pelinovsky,
Bobrovnikov, Palmer, Pniushkova, and Abramowicz (`arXiv:2309.14553v1`). All results in this
module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_14553.bayCoeff`: the bay geometry parameter `m / (m + 1)` and its
  plane-beach limit `tendsto_bayCoeff_atTop : Tendsto bayCoeff atTop (𝓝 1)`.
* `Papers.arxiv_2309_14553.partialX`, `Papers.arxiv_2309_14553.partialT`: spatial and temporal
  partial derivatives on physical fields `f : ℝ → ℝ → ℝ` (`f x t`).
* `Papers.arxiv_2309_14553.partialTau`, `Papers.arxiv_2309_14553.partialSigma`: delayed-time
  and transformed-space partial derivatives on hodograph fields `f : ℝ → ℝ → ℝ` (`f τ σ`).
* `Papers.arxiv_2309_14553.IsPowerBaySWESolution`,
  `Papers.arxiv_2309_14553.IsPlaneBeachSWESolution`,
  `Papers.arxiv_2309_14553.IsDimensionalPowerBaySWESolution`: non-dimensional and dimensional
  1+1 shallow water PDE systems and their scaling equivalence
  `isDimensionalPowerBaySWESolution_of_isPowerBaySWESolution`.
* `Papers.arxiv_2309_14553.IsShorelineCurve`,
  `Papers.arxiv_2309_14553.shoreline_velocity_eq_deriv`: the wet/dry boundary
  `x₀(t) + η(x₀(t), t) = 0` and the kinematic shoreline velocity identity
  `u(x₀(t), t) = deriv x₀ t`.
* `Papers.arxiv_2309_14553.cgSigma`, `Papers.arxiv_2309_14553.cgPsi`,
  `Papers.arxiv_2309_14553.cgTau`, `Papers.arxiv_2309_14553.hodographX`,
  `Papers.arxiv_2309_14553.hodographT`, `Papers.arxiv_2309_14553.nonBreakingJacobian`:
  Carrier–Greenspan forward and inverse hodograph coordinates and the non-breaking Jacobian.
* `Papers.arxiv_2309_14553.cg_linearizes_swe`, `Papers.arxiv_2309_14553.cg_second_order_pde`,
  `Papers.arxiv_2309_14553.cg_initial_condition`,
  `Papers.arxiv_2309_14553.cg_shoreline_energy`: linearization of the non-linear SWE to the
  linear hyperbolic system, the second-order Euler–Poisson–Darboux PDE, transformed initial
  conditions at zero initial velocity, and shoreline energy evaluation at `σ = 0`.
-/

open Filter Topology

public section

namespace Papers.arxiv_2309_14553

/-! ### Power-shaped bay coefficient and partial derivatives -/

/-- The geometric coefficient `m / (m + 1)` appearing in the 1+1 shallow water equations for a
power-shaped bay with cross-section `|y|^m` (`m = 0` gives a rectangular channel, `m = 2` a
parabolic bay, and `m → ∞` the plane beach limit `1`). -/
@[expose] noncomputable def bayCoeff (m : ℝ) : ℝ := m / (m + 1)

theorem bayCoeff_def : bayCoeff = fun m ↦ m / (m + 1) := rfl

@[simp, grind =]
theorem bayCoeff_apply (m : ℝ) : bayCoeff m = m / (m + 1) := rfl

/-- For `m > 0`, the power-shaped bay coefficient `m / (m + 1)` is strictly positive. -/
theorem bayCoeff_pos {m : ℝ} (hm : 0 < m) : 0 < bayCoeff m := by
  rw [bayCoeff_apply]
  positivity

/-- For `m ≥ 0`, the power-shaped bay coefficient `m / (m + 1)` is nonnegative. -/
theorem bayCoeff_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ bayCoeff m := by
  rw [bayCoeff_apply]
  positivity

/-- For `m > -1`, the power-shaped bay coefficient `m / (m + 1)` is strictly less than `1`. -/
theorem bayCoeff_lt_one {m : ℝ} (hm : -1 < m) : bayCoeff m < 1 := by
  rw [bayCoeff_apply, div_lt_one (by linarith)]
  linarith

/-- In the plane beach limit `m → ∞`, the bay coefficient `m / (m + 1)` converges to `1`. -/
theorem tendsto_bayCoeff_atTop : Tendsto bayCoeff atTop (𝓝 1) := by
  have hinv : Tendsto (fun m : ℝ ↦ (1 + m⁻¹)⁻¹) atTop (𝓝 ((1 + (0 : ℝ))⁻¹)) :=
    (tendsto_const_nhds.add tendsto_inv_atTop_zero).inv₀ (by norm_num)
  rw [add_zero, inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  rw [bayCoeff_apply]
  have hm0 : m ≠ 0 := hm.ne'
  have hm1 : m + 1 ≠ 0 := by linarith
  field_simp

/-- Spatial partial derivative `∂_x f(x, t)` of a physical field `f : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def partialX (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun x' ↦ f x' t) x

theorem partialX_def : partialX = fun f x t ↦ deriv (fun x' ↦ f x' t) x := rfl

@[simp, grind =]
theorem partialX_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX f x t = deriv (fun x' ↦ f x' t) x := rfl

/-- Temporal partial derivative `∂_t f(x, t)` of a physical field `f : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def partialT (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun t' ↦ f x t') t

theorem partialT_def : partialT = fun f x t ↦ deriv (fun t' ↦ f x t') t := rfl

@[simp, grind =]
theorem partialT_apply (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT f x t = deriv (fun t' ↦ f x t') t := rfl

/-- Delayed-time partial derivative `∂_τ f(τ, σ)` of a hodograph field `f : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def partialTau (f : ℝ → ℝ → ℝ) (τ σ : ℝ) : ℝ :=
  deriv (fun τ' ↦ f τ' σ) τ

theorem partialTau_def : partialTau = fun f τ σ ↦ deriv (fun τ' ↦ f τ' σ) τ := rfl

@[simp, grind =]
theorem partialTau_apply (f : ℝ → ℝ → ℝ) (τ σ : ℝ) :
    partialTau f τ σ = deriv (fun τ' ↦ f τ' σ) τ := rfl

/-- Transformed-space partial derivative `∂_σ f(τ, σ)` of a hodograph field `f : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def partialSigma (f : ℝ → ℝ → ℝ) (τ σ : ℝ) : ℝ :=
  deriv (fun σ' ↦ f τ σ') σ

theorem partialSigma_def : partialSigma = fun f τ σ ↦ deriv (fun σ' ↦ f τ σ') σ := rfl

@[simp, grind =]
theorem partialSigma_apply (f : ℝ → ℝ → ℝ) (τ σ : ℝ) :
    partialSigma f τ σ = deriv (fun σ' ↦ f τ σ') σ := rfl

/-! ### Private two-variable chain rule helpers -/

private theorem hasDerivAt_first_of_differentiableAt {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (a, b)) :
    HasDerivAt (fun a' ↦ f a' b) (deriv (fun a' ↦ f a' b) a) a := by
  have hp : HasDerivAt (fun a' : ℝ ↦ (a', b)) (1, 0) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt a hp
  rw [← hcomp.deriv] at hcomp
  exact hcomp

private theorem hasDerivAt_second_of_differentiableAt {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (a, b)) :
    HasDerivAt (fun b' ↦ f a b') (deriv (fun b' ↦ f a b') b) b := by
  have hp : HasDerivAt (fun b' : ℝ ↦ (a, b')) (0, 1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt b hp
  rw [← hcomp.deriv] at hcomp
  exact hcomp

private theorem hasDerivAt_eval_comp {f : ℝ → ℝ → ℝ} {u v : ℝ → ℝ} {s u' v' : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (u s, v s))
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun s' ↦ f (u s') (v s'))
      (u' * partialX f (u s) (v s) + v' * partialT f (u s) (v s)) s := by
  have hp : HasDerivAt (fun s' ↦ (u s', v s')) (u', v') s := hu.prodMk hv
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt s hp
  have hp₁ : HasDerivAt (fun x' : ℝ ↦ (x', v s)) (1, 0) (u s) :=
    (hasDerivAt_id (u s)).prodMk (hasDerivAt_const (u s) (v s))
  have hp₂ : HasDerivAt (fun t' : ℝ ↦ (u s, t')) (0, 1) (v s) :=
    (hasDerivAt_const (v s) (u s)).prodMk (hasDerivAt_id (v s))
  have hcomp₁ := hf.hasFDerivAt.comp_hasDerivAt (u s) hp₁
  have hcomp₂ := hf.hasFDerivAt.comp_hasDerivAt (v s) hp₂
  have hL₁ : fderiv ℝ (Function.uncurry f) (u s, v s) (1, 0) = partialX f (u s) (v s) :=
    hcomp₁.deriv.symm
  have hL₂ : fderiv ℝ (Function.uncurry f) (u s, v s) (0, 1) = partialT f (u s) (v s) :=
    hcomp₂.deriv.symm
  have hlin : fderiv ℝ (Function.uncurry f) (u s, v s) (u', v') =
      u' * partialX f (u s) (v s) + v' * partialT f (u s) (v s) := by
    have hvec : (u', v') = u' • ((1 : ℝ), (0 : ℝ)) + v' • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hL₁, hL₂]
  rw [hlin] at hcomp
  exact hcomp

/-! ### Non-dimensional and dimensional shallow water equations -/

/-- Pointwise satisfaction at `(x, t)` of the 1+1 non-dimensional non-linear shallow water
equations for a power-shaped bay with cross-section `|y|^m`. -/
@[expose] def IsPowerBaySWESolutionAt (m : ℝ) (η u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  partialT η x t + u x t * (1 + partialX η x t) +
      bayCoeff m * (x + η x t) * partialX u x t = 0 ∧
    partialT u x t + u x t * partialX u x t + partialX η x t = 0

theorem isPowerBaySWESolutionAt_def :
    IsPowerBaySWESolutionAt = fun m η u x t ↦
      partialT η x t + u x t * (1 + partialX η x t) +
        bayCoeff m * (x + η x t) * partialX u x t = 0 ∧
      partialT u x t + u x t * partialX u x t + partialX η x t = 0 := rfl

theorem isPowerBaySWESolutionAt_iff (m : ℝ) (η u : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsPowerBaySWESolutionAt m η u x t ↔
      partialT η x t + u x t * (1 + partialX η x t) +
        bayCoeff m * (x + η x t) * partialX u x t = 0 ∧
      partialT u x t + u x t * partialX u x t + partialX η x t = 0 := Iff.rfl

/-- Global solution of the 1+1 non-dimensional non-linear shallow water equations for a
power-shaped bay with cross-section `|y|^m`. -/
@[expose] def IsPowerBaySWESolution (m : ℝ) (η u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, IsPowerBaySWESolutionAt m η u x t

theorem isPowerBaySWESolution_def :
    IsPowerBaySWESolution = fun m η u ↦ ∀ x t,
      partialT η x t + u x t * (1 + partialX η x t) +
        bayCoeff m * (x + η x t) * partialX u x t = 0 ∧
      partialT u x t + u x t * partialX u x t + partialX η x t = 0 := rfl

theorem isPowerBaySWESolution_iff (m : ℝ) (η u : ℝ → ℝ → ℝ) :
    IsPowerBaySWESolution m η u ↔ ∀ x t,
      partialT η x t + u x t * (1 + partialX η x t) +
        bayCoeff m * (x + η x t) * partialX u x t = 0 ∧
      partialT u x t + u x t * partialX u x t + partialX η x t = 0 := Iff.rfl

/-- Solution of the 1+1 non-dimensional non-linear shallow water equations on an infinite plane
beach (the `m → ∞` limit where `bayCoeff m` is replaced by `1`). -/
@[expose] def IsPlaneBeachSWESolution (η u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, partialT η x t + u x t * (1 + partialX η x t) + (x + η x t) * partialX u x t = 0 ∧
    partialT u x t + u x t * partialX u x t + partialX η x t = 0

theorem isPlaneBeachSWESolution_def :
    IsPlaneBeachSWESolution = fun η u ↦ ∀ x t,
      partialT η x t + u x t * (1 + partialX η x t) + (x + η x t) * partialX u x t = 0 ∧
      partialT u x t + u x t * partialX u x t + partialX η x t = 0 := rfl

theorem isPlaneBeachSWESolution_iff (η u : ℝ → ℝ → ℝ) :
    IsPlaneBeachSWESolution η u ↔ ∀ x t,
      partialT η x t + u x t * (1 + partialX η x t) + (x + η x t) * partialX u x t = 0 ∧
      partialT u x t + u x t * partialX u x t + partialX η x t = 0 := Iff.rfl

/-- Plane beach limit of the power-bay SWE continuity residual as `m → ∞`. -/
theorem tendsto_powerBayContinuityResidual_atTop (η u : ℝ → ℝ → ℝ) (x t : ℝ) :
    Tendsto
      (fun m ↦ partialT η x t + u x t * (1 + partialX η x t) +
        bayCoeff m * (x + η x t) * partialX u x t)
      atTop
      (𝓝 (partialT η x t + u x t * (1 + partialX η x t) +
        (x + η x t) * partialX u x t)) := by
  have hmul : Tendsto (fun m ↦ bayCoeff m * (x + η x t) * partialX u x t) atTop
      (𝓝 (1 * (x + η x t) * partialX u x t)) :=
    (tendsto_bayCoeff_atTop.mul_const (x + η x t)).mul_const (partialX u x t)
  rw [one_mul] at hmul
  exact tendsto_const_nhds.add hmul

/-- Dimensional 1+1 non-linear shallow water equations for a power-shaped bay with characteristic
wave height `H₀`, bathymetry slope `α`, and gravitational acceleration `g`. -/
@[expose] def IsDimensionalPowerBaySWESolution (m α g : ℝ) (η u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, partialT η x t + u x t * (α + partialX η x t) +
      bayCoeff m * (α * x + η x t) * partialX u x t = 0 ∧
    partialT u x t + u x t * partialX u x t + g * partialX η x t = 0

theorem isDimensionalPowerBaySWESolution_def :
    IsDimensionalPowerBaySWESolution = fun m α g η u ↦ ∀ x t,
      partialT η x t + u x t * (α + partialX η x t) +
        bayCoeff m * (α * x + η x t) * partialX u x t = 0 ∧
      partialT u x t + u x t * partialX u x t + g * partialX η x t = 0 := rfl

theorem isDimensionalPowerBaySWESolution_iff (m α g : ℝ) (η u : ℝ → ℝ → ℝ) :
    IsDimensionalPowerBaySWESolution m α g η u ↔ ∀ x t,
      partialT η x t + u x t * (α + partialX η x t) +
        bayCoeff m * (α * x + η x t) * partialX u x t = 0 ∧
      partialT u x t + u x t * partialX u x t + g * partialX η x t = 0 := Iff.rfl

/-- Dimensional scaling equivalence: for `H₀ > 0`, `α > 0`, `g > 0`, if `(η_tilde, u_tilde)` is
differentiable and solves the non-dimensional SWE `IsPowerBaySWESolution m η_tilde u_tilde`, then
`η x t = H₀ * η_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t)` and
`u x t = Real.sqrt (H₀ * g) * u_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t)` solve the
dimensional SWE. -/
theorem isDimensionalPowerBaySWESolution_of_isPowerBaySWESolution
    {m H₀ α g : ℝ} (hH₀ : 0 < H₀) (hg : 0 < g)
    {η_tilde u_tilde : ℝ → ℝ → ℝ}
    (hη_diff : Differentiable ℝ (Function.uncurry η_tilde))
    (hu_diff : Differentiable ℝ (Function.uncurry u_tilde))
    (hsol : IsPowerBaySWESolution m η_tilde u_tilde) :
    IsDimensionalPowerBaySWESolution m α g
      (fun x t ↦ H₀ * η_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t))
      (fun x t ↦ Real.sqrt (H₀ * g) * u_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t)) := by
  intro x t
  set x' : ℝ := α * x / H₀
  set t' : ℝ := α * Real.sqrt (g / H₀) * t
  have hx' : HasDerivAt (fun s ↦ α * s / H₀) (α / H₀) x := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id x).const_mul α).div_const H₀
  have ht' : HasDerivAt (fun s ↦ α * Real.sqrt (g / H₀) * s) (α * Real.sqrt (g / H₀)) t := by
    simpa using (hasDerivAt_id t).const_mul (α * Real.sqrt (g / H₀))
  have hsqrt_prod : H₀ * Real.sqrt (g / H₀) = Real.sqrt (H₀ * g) := by
    rw [Real.sqrt_div hg.le, mul_div_assoc', div_eq_iff (Real.sqrt_ne_zero'.mpr hH₀)]
    calc
      H₀ * Real.sqrt g = (Real.sqrt H₀ * Real.sqrt H₀) * Real.sqrt g := by
        rw [Real.mul_self_sqrt hH₀.le]
      _ = Real.sqrt (H₀ * g) * Real.sqrt H₀ := by
        rw [Real.sqrt_mul hH₀.le]
        ring
  have hsqrt_div : Real.sqrt (H₀ * g) / H₀ = Real.sqrt (g / H₀) := by
    rw [Real.sqrt_mul hH₀.le, Real.sqrt_div hg.le,
      div_eq_div_iff hH₀.ne' (Real.sqrt_ne_zero'.mpr hH₀)]
    calc
      Real.sqrt H₀ * Real.sqrt g * Real.sqrt H₀
          = Real.sqrt g * (Real.sqrt H₀ * Real.sqrt H₀) := by ring
      _ = Real.sqrt g * H₀ := by rw [Real.mul_self_sqrt hH₀.le]
  have hsqrt_sq : Real.sqrt (H₀ * g) * Real.sqrt (g / H₀) = g := by
    rw [Real.sqrt_mul hH₀.le, Real.sqrt_div hg.le, mul_div_assoc',
      div_eq_iff (Real.sqrt_ne_zero'.mpr hH₀)]
    calc
      Real.sqrt H₀ * Real.sqrt g * Real.sqrt g
          = Real.sqrt H₀ * (Real.sqrt g * Real.sqrt g) := by ring
      _ = Real.sqrt H₀ * g := by rw [Real.mul_self_sqrt hg.le]
      _ = g * Real.sqrt H₀ := by ring
  have hη_x : partialX (fun x₁ t₁ ↦ H₀ * η_tilde (α * x₁ / H₀) (α * Real.sqrt (g / H₀) * t₁)) x t =
      α * partialX η_tilde x' t' := by
    have hd := (hasDerivAt_eval_comp (hη_diff (x', t')) hx' (hasDerivAt_const x t')).const_mul H₀
    have hval := hd.deriv
    simp only [zero_mul, add_zero] at hval
    rw [partialX_apply, hval]
    have hH₀_ne : H₀ ≠ 0 := hH₀.ne'
    dsimp only [x', t']
    field_simp
  have hη_t : partialT (fun x₁ t₁ ↦ H₀ * η_tilde (α * x₁ / H₀) (α * Real.sqrt (g / H₀) * t₁)) x t =
      α * Real.sqrt (H₀ * g) * partialT η_tilde x' t' := by
    have hd := (hasDerivAt_eval_comp (hη_diff (x', t')) (hasDerivAt_const t x') ht').const_mul H₀
    have hval := hd.deriv
    simp only [zero_mul, zero_add] at hval
    rw [partialT_apply, hval]
    dsimp only [x', t']
    calc
      H₀ * (α * Real.sqrt (g / H₀) * partialT η_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t))
          = α * (H₀ * Real.sqrt (g / H₀)) *
              partialT η_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t) := by ring
      _ = α * Real.sqrt (H₀ * g) *
            partialT η_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t) := by rw [hsqrt_prod]
  have hu_x : partialX (fun x₁ t₁ ↦
      Real.sqrt (H₀ * g) * u_tilde (α * x₁ / H₀) (α * Real.sqrt (g / H₀) * t₁)) x t =
      α * Real.sqrt (g / H₀) * partialX u_tilde x' t' := by
    have hd := (hasDerivAt_eval_comp (hu_diff (x', t')) hx'
      (hasDerivAt_const x t')).const_mul (Real.sqrt (H₀ * g))
    have hval := hd.deriv
    simp only [zero_mul, add_zero] at hval
    rw [partialX_apply, hval]
    dsimp only [x', t']
    calc
      Real.sqrt (H₀ * g) * (α / H₀ * partialX u_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t))
          = α * (Real.sqrt (H₀ * g) / H₀) *
              partialX u_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t) := by ring
      _ = α * Real.sqrt (g / H₀) *
            partialX u_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t) := by rw [hsqrt_div]
  have hu_t : partialT (fun x₁ t₁ ↦
      Real.sqrt (H₀ * g) * u_tilde (α * x₁ / H₀) (α * Real.sqrt (g / H₀) * t₁)) x t =
      α * g * partialT u_tilde x' t' := by
    have hd := (hasDerivAt_eval_comp (hu_diff (x', t')) (hasDerivAt_const t x')
      ht').const_mul (Real.sqrt (H₀ * g))
    have hval := hd.deriv
    simp only [zero_mul, zero_add] at hval
    rw [partialT_apply, hval]
    dsimp only [x', t']
    calc
      Real.sqrt (H₀ * g) *
          (α * Real.sqrt (g / H₀) * partialT u_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t))
        = α * (Real.sqrt (H₀ * g) * Real.sqrt (g / H₀)) *
            partialT u_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t) := by ring
      _ = α * g * partialT u_tilde (α * x / H₀) (α * Real.sqrt (g / H₀) * t) := by rw [hsqrt_sq]
  rcases hsol x' t' with ⟨h1, h2⟩
  rw [hη_x, hη_t, hu_x, hu_t]
  have hαx : α * x = H₀ * x' := by
    dsimp only [x']
    have hH₀_ne : H₀ ≠ 0 := hH₀.ne'
    field_simp
  refine ⟨?_, ?_⟩
  · calc
      α * Real.sqrt (H₀ * g) * partialT η_tilde x' t' +
          Real.sqrt (H₀ * g) * u_tilde x' t' * (α + α * partialX η_tilde x' t') +
          bayCoeff m * (α * x + H₀ * η_tilde x' t') *
            (α * Real.sqrt (g / H₀) * partialX u_tilde x' t')
        = α * Real.sqrt (H₀ * g) * partialT η_tilde x' t' +
            α * Real.sqrt (H₀ * g) * (u_tilde x' t' * (1 + partialX η_tilde x' t')) +
            α * bayCoeff m * (x' + η_tilde x' t') *
              (H₀ * Real.sqrt (g / H₀)) * partialX u_tilde x' t' := by
          rw [hαx]
          ring
      _ = α * Real.sqrt (H₀ * g) *
            (partialT η_tilde x' t' + u_tilde x' t' * (1 + partialX η_tilde x' t') +
              bayCoeff m * (x' + η_tilde x' t') * partialX u_tilde x' t') := by
          rw [hsqrt_prod]
          ring
      _ = 0 := by rw [h1, mul_zero]
  · calc
      α * g * partialT u_tilde x' t' +
          Real.sqrt (H₀ * g) * u_tilde x' t' *
            (α * Real.sqrt (g / H₀) * partialX u_tilde x' t') +
          g * (α * partialX η_tilde x' t')
        = α * g * partialT u_tilde x' t' +
            α * (Real.sqrt (H₀ * g) * Real.sqrt (g / H₀)) *
              (u_tilde x' t' * partialX u_tilde x' t') +
            α * g * partialX η_tilde x' t' := by ring
      _ = α * g * (partialT u_tilde x' t' + u_tilde x' t' * partialX u_tilde x' t' +
            partialX η_tilde x' t') := by
          rw [hsqrt_sq]
          ring
      _ = 0 := by rw [h2, mul_zero]

/-! ### Moving shoreline kinematic condition -/

/-- A curve `x₀ : ℝ → ℝ` is the moving shoreline (wet/dry boundary) for wave displacement `η`
when `x₀(t) + η(x₀(t), t) = 0` for all `t`. -/
@[expose] def IsShorelineCurve (η : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ) : Prop :=
  ∀ t, x₀ t + η (x₀ t) t = 0

theorem isShorelineCurve_def :
    IsShorelineCurve = fun η x₀ ↦ ∀ t, x₀ t + η (x₀ t) t = 0 := rfl

@[simp, grind =]
theorem isShorelineCurve_iff (η : ℝ → ℝ → ℝ) (x₀ : ℝ → ℝ) :
    IsShorelineCurve η x₀ ↔ ∀ t, x₀ t + η (x₀ t) t = 0 := Iff.rfl

/-- Pointwise kinematic shoreline velocity identity: along a differentiable shoreline `x₀(t)` of a
`C¹` SWE solution `(η, u)` with non-vertical surface slope `1 + ∂_x η(x₀(t), t) ≠ 0`, the flow
velocity at the shoreline equals the shoreline speed `u(x₀(t), t) = deriv x₀ t`. -/
theorem shoreline_velocity_eq_deriv_at {m t : ℝ} {η u : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ}
    (hη : Differentiable ℝ (Function.uncurry η))
    (hsol : IsPowerBaySWESolutionAt m η u (x₀ t) t)
    (hx₀ : DifferentiableAt ℝ x₀ t)
    (hshore : IsShorelineCurve η x₀)
    (hslope : 1 + partialX η (x₀ t) t ≠ 0) :
    u (x₀ t) t = deriv x₀ t := by
  have hsum : HasDerivAt (fun s ↦ x₀ s + η (x₀ s) s)
      (deriv x₀ t + (deriv x₀ t * partialX η (x₀ t) t + 1 * partialT η (x₀ t) t)) t :=
    hx₀.hasDerivAt.fun_add
      (hasDerivAt_eval_comp (hη (x₀ t, t)) hx₀.hasDerivAt (hasDerivAt_id t))
  have hzero : deriv x₀ t + (deriv x₀ t * partialX η (x₀ t) t + 1 * partialT η (x₀ t) t) = 0 := by
    have hfun : (fun s ↦ x₀ s + η (x₀ s) s) = fun _ ↦ (0 : ℝ) := funext hshore
    have hderiv := hsum.deriv
    rw [hfun] at hderiv
    simpa using hderiv.symm
  rcases hsol with ⟨h1, _⟩
  rw [hshore t, mul_zero, zero_mul, add_zero] at h1
  have hdiff : (u (x₀ t) t - deriv x₀ t) * (1 + partialX η (x₀ t) t) = 0 := by
    linear_combination h1 - hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hslope)

/-- Kinematic shoreline velocity identity for a global SWE solution `(η, u)`: at any time `t`
where `x₀` is differentiable and `1 + ∂_x η(x₀(t), t) ≠ 0`, `u(x₀(t), t) = deriv x₀ t`. -/
theorem shoreline_velocity_eq_deriv {m t : ℝ} {η u : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ}
    (hη : Differentiable ℝ (Function.uncurry η))
    (hsol : IsPowerBaySWESolution m η u)
    (hx₀ : DifferentiableAt ℝ x₀ t)
    (hshore : IsShorelineCurve η x₀)
    (hslope : 1 + partialX η (x₀ t) t ≠ 0) :
    u (x₀ t) t = deriv x₀ t :=
  shoreline_velocity_eq_deriv_at hη (hsol (x₀ t) t) hx₀ hshore hslope

/-! ### Carrier–Greenspan hodograph transformation -/

/-- Carrier–Greenspan spatial hodograph coordinate `σ = x + η`. -/
@[expose] def cgSigma (x η_val : ℝ) : ℝ := x + η_val

theorem cgSigma_def : cgSigma = fun x η_val ↦ x + η_val := rfl

@[simp, grind =]
theorem cgSigma_apply (x η_val : ℝ) : cgSigma x η_val = x + η_val := rfl

/-- Carrier–Greenspan energy/potential hodograph coordinate `ψ = η + u^2 / 2`. -/
@[expose] noncomputable def cgPsi (η_val u_val : ℝ) : ℝ := η_val + u_val ^ 2 / 2

theorem cgPsi_def : cgPsi = fun η_val u_val ↦ η_val + u_val ^ 2 / 2 := rfl

@[simp, grind =]
theorem cgPsi_apply (η_val u_val : ℝ) : cgPsi η_val u_val = η_val + u_val ^ 2 / 2 := rfl

/-- Carrier–Greenspan delayed time coordinate `τ = t - u`. -/
@[expose] def cgTau (t u_val : ℝ) : ℝ := t - u_val

theorem cgTau_def : cgTau = fun t u_val ↦ t - u_val := rfl

@[simp, grind =]
theorem cgTau_apply (t u_val : ℝ) : cgTau t u_val = t - u_val := rfl

/-- Inverse Carrier–Greenspan physical spatial coordinate
`x(τ, σ) = σ - ψ(τ, σ) + φ(τ, σ)^2 / 2`. -/
@[expose] noncomputable def hodographX (φ ψ : ℝ → ℝ → ℝ) (τ σ : ℝ) : ℝ :=
  σ - ψ τ σ + (φ τ σ) ^ 2 / 2

theorem hodographX_def :
    hodographX = fun φ ψ τ σ ↦ σ - ψ τ σ + (φ τ σ) ^ 2 / 2 := rfl

@[simp, grind =]
theorem hodographX_apply (φ ψ : ℝ → ℝ → ℝ) (τ σ : ℝ) :
    hodographX φ ψ τ σ = σ - ψ τ σ + (φ τ σ) ^ 2 / 2 := rfl

/-- Inverse Carrier–Greenspan physical time coordinate `t(τ, σ) = τ + φ(τ, σ)`. -/
@[expose] def hodographT (φ : ℝ → ℝ → ℝ) (τ σ : ℝ) : ℝ :=
  τ + φ τ σ

theorem hodographT_def : hodographT = fun φ τ σ ↦ τ + φ τ σ := rfl

@[simp, grind =]
theorem hodographT_apply (φ : ℝ → ℝ → ℝ) (τ σ : ℝ) :
    hodographT φ τ σ = τ + φ τ σ := rfl

/-- Non-breaking Jacobian determinant `(1 + η_x)^2 - (m / (m + 1)) * σ * u_x^2` governing local
invertibility of the Carrier–Greenspan hodograph map. -/
@[expose] noncomputable def nonBreakingJacobian (m σ u_x η_x : ℝ) : ℝ :=
  (1 + η_x) ^ 2 - bayCoeff m * σ * u_x ^ 2

theorem nonBreakingJacobian_def :
    nonBreakingJacobian = fun m σ u_x η_x ↦ (1 + η_x) ^ 2 - bayCoeff m * σ * u_x ^ 2 := rfl

theorem nonBreakingJacobian_apply (m σ u_x η_x : ℝ) :
    nonBreakingJacobian m σ u_x η_x = (1 + η_x) ^ 2 - bayCoeff m * σ * u_x ^ 2 := rfl

/-- Algebraic round-trip identity between forward Carrier–Greenspan coordinates `(σ, ψ, τ)` and
inverse hodograph coordinates `(x, t)`. -/
theorem cg_hodograph_roundtrip (φ ψ : ℝ → ℝ → ℝ) (τ σ : ℝ) :
    cgSigma (hodographX φ ψ τ σ) (ψ τ σ - (φ τ σ) ^ 2 / 2) = σ ∧
      cgPsi (ψ τ σ - (φ τ σ) ^ 2 / 2) (φ τ σ) = ψ τ σ ∧
      cgTau (hodographT φ τ σ) (φ τ σ) = τ := by
  simp only [cgSigma_apply, cgPsi_apply, cgTau_apply, hodographX_apply, hodographT_apply]
  refine ⟨by ring, by ring, by ring⟩

/-- Carrier–Greenspan linearization of the 1+1 non-linear shallow water equations: under the
inverse hodograph correspondence `u(x(τ, σ), t(τ, σ)) = φ(τ, σ)` and
`η(x(τ, σ), t(τ, σ)) = ψ(τ, σ) - φ(τ, σ)^2 / 2`, away from wave breaking
(`nonBreakingJacobian m σ (∂_x u) (∂_x η) ≠ 0`), `(φ, ψ)` satisfies the linear first-order
hyperbolic system `∂_τ φ + ∂_σ ψ = 0` and `∂_τ ψ + (m / (m + 1)) σ ∂_σ φ + φ = 0`. -/
theorem cg_linearizes_swe {m τ σ : ℝ} {η u φ ψ : ℝ → ℝ → ℝ}
    (hη : Differentiable ℝ (Function.uncurry η))
    (hu : Differentiable ℝ (Function.uncurry u))
    (hφ : Differentiable ℝ (Function.uncurry φ))
    (hψ : Differentiable ℝ (Function.uncurry ψ))
    (hu_cg : ∀ τ' σ', u (hodographX φ ψ τ' σ') (hodographT φ τ' σ') = φ τ' σ')
    (hη_cg : ∀ τ' σ', η (hodographX φ ψ τ' σ') (hodographT φ τ' σ') = ψ τ' σ' - (φ τ' σ') ^ 2 / 2)
    (hsol : IsPowerBaySWESolutionAt m η u (hodographX φ ψ τ σ) (hodographT φ τ σ))
    (hjac : nonBreakingJacobian m σ
      (partialX u (hodographX φ ψ τ σ) (hodographT φ τ σ))
      (partialX η (hodographX φ ψ τ σ) (hodographT φ τ σ)) ≠ 0) :
    partialTau φ τ σ + partialSigma ψ τ σ = 0 ∧
      partialTau ψ τ σ + bayCoeff m * σ * partialSigma φ τ σ + φ τ σ = 0 := by
  set x : ℝ := hodographX φ ψ τ σ
  set t : ℝ := hodographT φ τ σ
  have hφ_τ : HasDerivAt (fun τ' ↦ φ τ' σ) (partialTau φ τ σ) τ :=
    hasDerivAt_first_of_differentiableAt (hφ (τ, σ))
  have hφ_σ : HasDerivAt (fun σ' ↦ φ τ σ') (partialSigma φ τ σ) σ :=
    hasDerivAt_second_of_differentiableAt (hφ (τ, σ))
  have hψ_τ : HasDerivAt (fun τ' ↦ ψ τ' σ) (partialTau ψ τ σ) τ :=
    hasDerivAt_first_of_differentiableAt (hψ (τ, σ))
  have hψ_σ : HasDerivAt (fun σ' ↦ ψ τ σ') (partialSigma ψ τ σ) σ :=
    hasDerivAt_second_of_differentiableAt (hψ (τ, σ))
  have hφ_sq_τ : HasDerivAt (fun τ' : ℝ ↦ (φ τ' σ) ^ 2 / 2) (φ τ σ * partialTau φ τ σ) τ := by
    convert (hφ_τ.pow 2).div_const 2 using 1
    ring
  have hφ_sq_σ : HasDerivAt (fun σ' : ℝ ↦ (φ τ σ') ^ 2 / 2) (φ τ σ * partialSigma φ τ σ) σ := by
    convert (hφ_σ.pow 2).div_const 2 using 1
    ring
  have hx_τ : HasDerivAt (fun τ' ↦ hodographX φ ψ τ' σ)
      (-partialTau ψ τ σ + φ τ σ * partialTau φ τ σ) τ := by
    have h1 : HasDerivAt (fun τ' : ℝ ↦ σ - ψ τ' σ) (0 - partialTau ψ τ σ) τ :=
      (hasDerivAt_const τ σ).fun_sub hψ_τ
    have h2 : HasDerivAt (fun τ' : ℝ ↦ σ - ψ τ' σ + (φ τ' σ) ^ 2 / 2)
        (0 - partialTau ψ τ σ + φ τ σ * partialTau φ τ σ) τ :=
      h1.fun_add hφ_sq_τ
    have h3 : (0 - partialTau ψ τ σ + φ τ σ * partialTau φ τ σ) =
        -partialTau ψ τ σ + φ τ σ * partialTau φ τ σ := by ring
    rwa [h3] at h2
  have ht_τ : HasDerivAt (fun τ' ↦ hodographT φ τ' σ) (1 + partialTau φ τ σ) τ :=
    (hasDerivAt_id τ).fun_add hφ_τ
  have hx_σ : HasDerivAt (fun σ' ↦ hodographX φ ψ τ σ')
      (1 - partialSigma ψ τ σ + φ τ σ * partialSigma φ τ σ) σ :=
    ((hasDerivAt_id σ).fun_sub hψ_σ).fun_add hφ_sq_σ
  have ht_σ : HasDerivAt (fun σ' ↦ hodographT φ τ σ') (partialSigma φ τ σ) σ := by
    have h1 : HasDerivAt (fun σ' : ℝ ↦ τ + φ τ σ') (0 + partialSigma φ τ σ) σ :=
      (hasDerivAt_const σ τ).fun_add hφ_σ
    simpa [hodographT_apply] using h1
  have hu_τ_chain : (-partialTau ψ τ σ + φ τ σ * partialTau φ τ σ) * partialX u x t +
      (1 + partialTau φ τ σ) * partialT u x t = partialTau φ τ σ := by
    have hd := hasDerivAt_eval_comp (hu (x, t)) hx_τ ht_τ
    have hfun : (fun τ' ↦ u (hodographX φ ψ τ' σ) (hodographT φ τ' σ)) = fun τ' ↦ φ τ' σ :=
      funext (fun τ' ↦ hu_cg τ' σ)
    have hderiv := hd.deriv
    rw [hfun, ← partialTau_apply] at hderiv
    exact hderiv.symm
  have hη_τ_chain : (-partialTau ψ τ σ + φ τ σ * partialTau φ τ σ) * partialX η x t +
      (1 + partialTau φ τ σ) * partialT η x t = partialTau ψ τ σ - φ τ σ * partialTau φ τ σ := by
    have hd := hasDerivAt_eval_comp (hη (x, t)) hx_τ ht_τ
    have hrhs : HasDerivAt (fun τ' ↦ ψ τ' σ - (φ τ' σ) ^ 2 / 2)
        (partialTau ψ τ σ - φ τ σ * partialTau φ τ σ) τ :=
      hψ_τ.fun_sub hφ_sq_τ
    have hfun : (fun τ' ↦ η (hodographX φ ψ τ' σ) (hodographT φ τ' σ)) =
        fun τ' ↦ ψ τ' σ - (φ τ' σ) ^ 2 / 2 :=
      funext (fun τ' ↦ hη_cg τ' σ)
    have hderiv := hd.deriv
    rw [hfun, hrhs.deriv] at hderiv
    exact hderiv.symm
  have hu_σ_chain : (1 - partialSigma ψ τ σ + φ τ σ * partialSigma φ τ σ) * partialX u x t +
      partialSigma φ τ σ * partialT u x t = partialSigma φ τ σ := by
    have hd := hasDerivAt_eval_comp (hu (x, t)) hx_σ ht_σ
    have hfun : (fun σ' ↦ u (hodographX φ ψ τ σ') (hodographT φ τ σ')) = fun σ' ↦ φ τ σ' :=
      funext (fun σ' ↦ hu_cg τ σ')
    have hderiv := hd.deriv
    rw [hfun, ← partialSigma_apply] at hderiv
    exact hderiv.symm
  have hη_σ_chain : (1 - partialSigma ψ τ σ + φ τ σ * partialSigma φ τ σ) * partialX η x t +
      partialSigma φ τ σ * partialT η x t = partialSigma ψ τ σ - φ τ σ * partialSigma φ τ σ := by
    have hd := hasDerivAt_eval_comp (hη (x, t)) hx_σ ht_σ
    have hrhs : HasDerivAt (fun σ' ↦ ψ τ σ' - (φ τ σ') ^ 2 / 2)
        (partialSigma ψ τ σ - φ τ σ * partialSigma φ τ σ) σ :=
      hψ_σ.fun_sub hφ_sq_σ
    have hfun : (fun σ' ↦ η (hodographX φ ψ τ σ') (hodographT φ τ σ')) =
        fun σ' ↦ ψ τ σ' - (φ τ σ') ^ 2 / 2 :=
      funext (fun σ' ↦ hη_cg τ σ')
    have hderiv := hd.deriv
    rw [hfun, hrhs.deriv] at hderiv
    exact hderiv.symm
  rcases hsol with ⟨hswe1, hswe2⟩
  have hsum_xη : x + η x t = σ := by
    dsimp only [x]
    rw [hη_cg τ σ, hodographX_apply]
    ring
  have hu_val : u x t = φ τ σ := hu_cg τ σ
  rw [hsum_xη, hu_val] at hswe1
  rw [hu_val] at hswe2
  set c : ℝ := bayCoeff m
  set ux : ℝ := partialX u x t
  set ut : ℝ := partialT u x t
  set ηx : ℝ := partialX η x t
  set ηt : ℝ := partialT η x t
  set φτ : ℝ := partialTau φ τ σ
  set φσ : ℝ := partialSigma φ τ σ
  set ψτ : ℝ := partialTau ψ τ σ
  set ψσ : ℝ := partialSigma ψ τ σ
  set Δ : ℝ := nonBreakingJacobian m σ ux ηx
  have hA : (1 + ηx) * φτ + ux * ψτ = -φ τ σ * ux - ηx := by
    linear_combination (1 + φτ) * hswe2 - hu_τ_chain
  have hB : c * σ * ux * φτ + (1 + ηx) * ψτ = -φ τ σ * (1 + ηx) - c * σ * ux := by
    linear_combination (1 + φτ) * hswe1 - hη_τ_chain
  have hC : (1 + ηx) * φσ + ux * ψσ = ux := by
    linear_combination φσ * hswe2 - hu_σ_chain
  have hD : c * σ * ux * φσ + (1 + ηx) * ψσ = ηx := by
    linear_combination φσ * hswe1 - hη_σ_chain
  have hΔ_def : Δ = (1 + ηx) ^ 2 - c * σ * ux ^ 2 := rfl
  have heq1_mul : Δ * (φτ + ψσ) = 0 := by
    rw [hΔ_def]
    linear_combination (1 + ηx) * hA - ux * hB + (1 + ηx) * hD - c * σ * ux * hC
  have heq2_mul : Δ * (ψτ + c * σ * φσ + φ τ σ) = 0 := by
    rw [hΔ_def]
    linear_combination (1 + ηx) * hB - c * σ * ux * hA + c * σ * (1 + ηx) * hC - c * σ * ux * hD
  exact ⟨(mul_eq_zero.mp heq1_mul).resolve_left hjac,
    (mul_eq_zero.mp heq2_mul).resolve_left hjac⟩

/-- Second-order Carrier–Greenspan linear hyperbolic PDE
(`∂_τ^2 ψ = (m / (m + 1)) σ ∂_σ^2 ψ + ∂_σ ψ`) derived from the first-order Carrier–Greenspan
system and equality of mixed partial derivatives of `φ`. -/
theorem cg_second_order_pde {m τ σ : ℝ} {φ ψ : ℝ → ℝ → ℝ}
    (hφ_σ : DifferentiableAt ℝ (fun τ' ↦ partialSigma φ τ' σ) τ)
    (hφ_τ : DifferentiableAt ℝ (fun τ' ↦ φ τ' σ) τ)
    (hψ_τ : DifferentiableAt ℝ (fun τ' ↦ partialTau ψ τ' σ) τ)
    (hmixed : partialTau (partialSigma φ) τ σ = partialSigma (partialTau φ) τ σ)
    (hsys : ∀ τ' σ', partialTau φ τ' σ' + partialSigma ψ τ' σ' = 0 ∧
      partialTau ψ τ' σ' + bayCoeff m * σ' * partialSigma φ τ' σ' + φ τ' σ' = 0) :
    partialTau (partialTau ψ) τ σ =
      bayCoeff m * σ * partialSigma (partialSigma ψ) τ σ + partialSigma ψ τ σ := by
  have h1 : ∀ τ' σ', partialTau φ τ' σ' = -partialSigma ψ τ' σ' := fun τ' σ' ↦
    eq_neg_of_add_eq_zero_left (hsys τ' σ').1
  have h2 : ∀ τ' : ℝ, partialTau ψ τ' σ + bayCoeff m * σ * partialSigma φ τ' σ + φ τ' σ = 0 :=
    fun τ' ↦ (hsys τ' σ).2
  have hd_lhs : HasDerivAt
      (fun τ' ↦ partialTau ψ τ' σ + bayCoeff m * σ * partialSigma φ τ' σ + φ τ' σ)
      (partialTau (partialTau ψ) τ σ + bayCoeff m * σ * partialTau (partialSigma φ) τ σ +
        partialTau φ τ σ) τ :=
    (hψ_τ.hasDerivAt.fun_add
      (hφ_σ.hasDerivAt.const_mul (bayCoeff m * σ))).fun_add hφ_τ.hasDerivAt
  have hzero : partialTau (partialTau ψ) τ σ + bayCoeff m * σ * partialTau (partialSigma φ) τ σ +
      partialTau φ τ σ = 0 := by
    have hfun : (fun τ' ↦ partialTau ψ τ' σ + bayCoeff m * σ * partialSigma φ τ' σ + φ τ' σ) =
        fun _ ↦ (0 : ℝ) := funext h2
    have hderiv := hd_lhs.deriv
    rw [hfun] at hderiv
    simpa using hderiv.symm
  have hσσ : partialSigma (partialTau φ) τ σ = -partialSigma (partialSigma ψ) τ σ := by
    have hfun : (fun σ' ↦ partialTau φ τ σ') = fun σ' ↦ -partialSigma ψ τ σ' :=
      funext (fun σ' ↦ h1 τ σ')
    rw [partialSigma_apply, hfun]
    simp [partialSigma_apply]
  rw [hmixed, hσσ, h1 τ σ] at hzero
  linarith

/-- Transformed Carrier–Greenspan initial conditions at `τ = 0` when the initial velocity vanishes
(`u(x, 0) = 0`) and `x = γ(σ)` inverts `σ = x + η₀(x)`: `φ(0, σ) = 0` and `ψ(0, σ) = η₀(γ(σ))`. -/
theorem cg_initial_condition {σ : ℝ} {η u φ ψ : ℝ → ℝ → ℝ} {η₀ γ : ℝ → ℝ}
    (hu0 : ∀ x, u x 0 = 0)
    (hη0 : ∀ x, η x 0 = η₀ x)
    (hγ : γ σ + η₀ (γ σ) = σ)
    (hφ0 : φ 0 σ = u (γ σ) 0)
    (hψ0 : ψ 0 σ = cgPsi (η (γ σ) 0) (u (γ σ) 0)) :
    φ 0 σ = 0 ∧ ψ 0 σ = η₀ (γ σ) ∧ cgSigma (γ σ) (η (γ σ) 0) = σ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hφ0, hu0]
  · rw [hψ0, cgPsi_apply, hη0, hu0]
    ring
  · rw [cgSigma_apply, hη0, hγ]

/-- Shoreline mechanical energy and delayed time in hodograph coordinates at `σ = 0`: along a
moving shoreline `x₀(t)` with velocity `u(x₀(t), t) = deriv x₀ t`, we have
`τ = t - deriv x₀ t` and `ψ(τ, 0) = -x₀(t) + (deriv x₀ t)^2 / 2`. -/
theorem cg_shoreline_energy {t τ : ℝ} {η u ψ : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ}
    (hshore : IsShorelineCurve η x₀)
    (hu : u (x₀ t) t = deriv x₀ t)
    (hτ : τ = cgTau t (u (x₀ t) t))
    (hψ : ψ τ 0 = cgPsi (η (x₀ t) t) (u (x₀ t) t)) :
    τ = t - deriv x₀ t ∧ ψ τ 0 = -x₀ t + (deriv x₀ t) ^ 2 / 2 := by
  have hη_shore : η (x₀ t) t = -x₀ t := eq_neg_of_add_eq_zero_right (hshore t)
  refine ⟨?_, ?_⟩
  · rw [hτ, cgTau_apply, hu]
  · rw [hψ, cgPsi_apply, hη_shore, hu]

/-- Shoreline mechanical energy and delayed time directly from a `C¹` SWE solution `(η, u)`
along a differentiable shoreline curve `x₀` with non-vertical surface slope
`1 + ∂_x η(x₀(t), t) ≠ 0`. -/
theorem cg_shoreline_energy_of_swe {m t τ : ℝ} {η u ψ : ℝ → ℝ → ℝ} {x₀ : ℝ → ℝ}
    (hη : Differentiable ℝ (Function.uncurry η))
    (hsol : IsPowerBaySWESolution m η u)
    (hx₀ : DifferentiableAt ℝ x₀ t)
    (hshore : IsShorelineCurve η x₀)
    (hslope : 1 + partialX η (x₀ t) t ≠ 0)
    (hτ : τ = cgTau t (u (x₀ t) t))
    (hψ : ψ τ 0 = cgPsi (η (x₀ t) t) (u (x₀ t) t)) :
    τ = t - deriv x₀ t ∧ ψ τ 0 = -x₀ t + (deriv x₀ t) ^ 2 / 2 :=
  cg_shoreline_energy hshore (shoreline_velocity_eq_deriv hη hsol hx₀ hshore hslope) hτ hψ

end Papers.arxiv_2309_14553
