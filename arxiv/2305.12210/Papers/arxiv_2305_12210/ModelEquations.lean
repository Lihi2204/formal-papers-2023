module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Alipour, "The dual reciprocity
   boundary elements method for one-dimensional nonlinear parabolic partial differential
   equations", arXiv:2305.12210, https://arxiv.org/abs/2305.12210v1, DOI:
   https://doi.org/10.22541/au.168434996.63834082/v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Nonlinear Parabolic Model Equations

This module formalizes under standard Lean axioms the continuous partial differential equation
framework from Section 1 and the Poisson source reformulation from Section 2 of Peyman Alipour,
*"The dual reciprocity boundary elements method for one-dimensional nonlinear parabolic partial
differential equations"* (`arXiv:2305.12210v1`).

We work directly with genuine space-time functions $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
and real scalar derivatives (`deriv`), defining the temporal derivative $u_t$, spatial derivative
$u_x$, one-dimensional spatial Laplacian $u_{xx}$, the general time-dependent
advection-diffusion-reaction residual
$$u_t + \nu(t) u_x - \mu(t) u_{xx} - \eta(t) F(u) = 0,$$
classical initial-boundary value problem solutions on $[a, b] \times [0, T]$, linear/nonlinear
reaction splittings $F(u) = F_l(u) + F_n(u)$, the Poisson inhomogeneous right-hand side $b(x, t)$
used by the dual reciprocity boundary element formulation when $\mu(t) \neq 0$, and the named
reaction-diffusion families (FitzHugh–Nagumo, real Newell–Whitehead, Fisher, Allen–Cahn, and
generalized Fisher).

## Main declarations

* `Papers.arxiv_2305_12210.timeDeriv`, `Papers.arxiv_2305_12210.spaceDeriv`,
  `Papers.arxiv_2305_12210.spaceLaplacian`: partial differential operators $u_t$, $u_x$, and
  $u_{xx}$ on $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$.
* `Papers.arxiv_2305_12210.parabolicResidual`: left-hand side of the general one-dimensional
  nonlinear parabolic PDE $u_t + \nu(t) u_x - \mu(t) u_{xx} - \eta(t) F(u) = 0$.
* `Papers.arxiv_2305_12210.IsClassicalParabolicSolutionOn`: classical solution predicate on
  $[a, b] \times [0, T]$ (interior differentiability on $(a, b) \times (0, T)$ and continuity up
  to the boundary) together with projection lemmas and `IsClassicalParabolicSolutionOn.of_global`.
* `Papers.arxiv_2305_12210.IsReactionSplitting`: decomposition $F(u) = F_l(u) + F_n(u)$ into an
  $\mathbb{R}$-linear part $F_l$ and a nonlinear part $F_n$.
* `Papers.arxiv_2305_12210.inhomogeneousSource`,
  `Papers.arxiv_2305_12210.spaceLaplacian_eq_inhomogeneousSource_iff`: Poisson reformulation
  $u_{xx} = b(x, t)$ for $\mu(t) \neq 0$.
* `Papers.arxiv_2305_12210.fitzhughNagumoReaction`,
  `Papers.arxiv_2305_12210.newellWhiteheadReaction`,
  `Papers.arxiv_2305_12210.fisherReaction`,
  `Papers.arxiv_2305_12210.allenCahnReaction`,
  `Papers.arxiv_2305_12210.generalizedFisherReaction`: named reaction terms, linear/nonlinear
  splittings, and specialization theorems for `parabolicResidual`.
* `Papers.arxiv_2305_12210.literalCaseOne_residual_ne_classicFitzhughNagumo`,
  `Papers.arxiv_2305_12210.literalCaseThree_residual_ne_classicFisher`,
  `Papers.arxiv_2305_12210.literalCaseFour_residual_ne_generalizedFisher`: smooth counterexamples
  documenting the parameter mismatch in Cases 1, 3, and 4 of Section 1.
* `Papers.arxiv_2305_12210.isClassicalParabolicSolutionOn_quadraticHeat`,
  `Papers.arxiv_2305_12210.isClassicalParabolicSolutionOn_logisticFisher`: non-degenerate
  classical solutions verifying joint satisfiability of `IsClassicalParabolicSolutionOn`.

## Source correspondence

* Section 1, Equations (1)–(3) (lines 91–102): `parabolicResidual`,
  `IsClassicalParabolicSolutionOn`, and `IsReactionSplitting`.
* Section 1, Cases 1–4 (lines 103–130), cross-referenced with Section 3 Examples 1–3
  (Eq. (31) line 428, Eq. (35) line 491, Eq. (37) line 548):
  `fitzhughNagumoReaction`, `newellWhiteheadReaction`, `fisherReaction`, `allenCahnReaction`,
  `generalizedFisherReaction`, and the `parabolicResidual_*` specialization theorems.
* Section 2, Equation (6) (line 153): `inhomogeneousSource` and
  `spaceLaplacian_eq_inhomogeneousSource_iff`.

## Formalization Notes

* In `arXiv:2305.12210v1`, Section 1, Cases 1, 3, and 4 (lines 104, 118, and 129) state that
  setting $\nu(t) = \mu(t) = \eta(t) = 1$ in Equation (1) yields the classic FitzHugh–Nagumo,
  Fisher, Allen–Cahn, and generalized Fisher equations. Substituting $\nu = 1$ retains an
  advection term $+u_x$ absent from those reaction-diffusion equations, and in Case 1 setting
  $\eta = 1$ also reverses the sign of $F(u) = u(1 - u)(\rho - u)$ relative to Equation (31)
  ($u_t = u_{xx} - u(1 - u)(\rho - u)$). Classic FitzHugh–Nagumo corresponds to
  $\nu = 0, \mu = 1, \eta = -1$, while classic Fisher, Allen–Cahn, and generalized Fisher
  (Equation (37), $u_t = u_{xx} + u(1 - u^\alpha)$) correspond to
  $\nu = 0, \mu = 1, \eta = 1$. Both the repaired specializations and smooth counterexamples to
  the literal $\nu = \mu = \eta = 1$ assignment are proved below.
-/

public section

namespace Papers.arxiv_2305_12210

/-! ## Partial Differential Operators on Space-Time Functions -/

/-- Partial derivative $\partial_t u(x, t)$ of $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ with
respect to time $t$ at fixed spatial coordinate $x$. -/
noncomputable def timeDeriv (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t

/-- Curried unfolding equation for `timeDeriv`. -/
theorem timeDeriv_def (u : ℝ → ℝ → ℝ) :
    timeDeriv u = fun x t ↦ deriv (fun s ↦ u x s) t := by rfl

/-- Pointwise evaluation of `timeDeriv` as a one-dimensional `deriv` in time. -/
@[simp, grind =]
theorem timeDeriv_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) : timeDeriv u x t = deriv (fun s ↦ u x s) t := by
  rfl

/-- Computes `timeDeriv u x t` from a `HasDerivAt` certificate in the time variable. -/
theorem HasDerivAt.timeDeriv_eq {u : ℝ → ℝ → ℝ} {x t d : ℝ}
    (h : HasDerivAt (fun s ↦ u x s) d t) : timeDeriv u x t = d :=
  h.deriv

/-- Partial derivative $\partial_x u(x, t)$ of $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ with
respect to space $x$ at fixed time $t$. -/
noncomputable def spaceDeriv (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ u y t) x

/-- Curried unfolding equation for `spaceDeriv`. -/
theorem spaceDeriv_def (u : ℝ → ℝ → ℝ) :
    spaceDeriv u = fun x t ↦ deriv (fun y ↦ u y t) x := by rfl

/-- Pointwise evaluation of `spaceDeriv` as a one-dimensional `deriv` in space. -/
@[simp, grind =]
theorem spaceDeriv_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceDeriv u x t = deriv (fun y ↦ u y t) x := by rfl

/-- Computes `spaceDeriv u x t` from a `HasDerivAt` certificate in the spatial variable. -/
theorem HasDerivAt.spaceDeriv_eq {u : ℝ → ℝ → ℝ} {x t d : ℝ}
    (h : HasDerivAt (fun y ↦ u y t) d x) : spaceDeriv u x t = d :=
  h.deriv

/-- Second spatial partial derivative $\partial_{xx} u(x, t)$ (one-dimensional Laplacian) of
$u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ at $(x, t)$. -/
noncomputable def spaceLaplacian (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (deriv (fun y ↦ u y t)) x

/-- Curried unfolding equation for `spaceLaplacian`. -/
theorem spaceLaplacian_def (u : ℝ → ℝ → ℝ) :
    spaceLaplacian u = fun x t ↦ deriv (deriv (fun y ↦ u y t)) x := by rfl

/-- Pointwise evaluation of `spaceLaplacian` as the iterated spatial `deriv`. -/
@[simp, grind =]
theorem spaceLaplacian_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceLaplacian u x t = deriv (deriv (fun y ↦ u y t)) x := by rfl

/-- `spaceLaplacian` coincides definitionally with iterating `spaceDeriv` twice. -/
theorem spaceLaplacian_eq_spaceDeriv_spaceDeriv (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceLaplacian u x t = spaceDeriv (spaceDeriv u) x t := by rfl

/-- Computes `spaceLaplacian u x t` from a `HasDerivAt` certificate on the first spatial
derivative. -/
theorem HasDerivAt.spaceLaplacian_eq {u : ℝ → ℝ → ℝ} {x t d : ℝ}
    (h : HasDerivAt (deriv (fun y ↦ u y t)) d x) : spaceLaplacian u x t = d :=
  h.deriv

/-- Computes `spaceLaplacian u x t` from global first-derivative certificates in space together
with a second-derivative certificate at `x`. -/
theorem spaceLaplacian_eq_of_hasDerivAt {u : ℝ → ℝ → ℝ} {u' : ℝ → ℝ} {x t d : ℝ}
    (h₁ : ∀ y, HasDerivAt (fun z ↦ u z t) (u' y) y) (h₂ : HasDerivAt u' d x) :
    spaceLaplacian u x t = d := by
  have hfun : deriv (fun z ↦ u z t) = u' := funext fun y ↦ (h₁ y).deriv
  rw [spaceLaplacian_apply, hfun]
  exact h₂.deriv

/-! ### Linearity and Constant Rules for Partial Derivatives -/

/-- The time derivative of a time-independent profile vanishes. -/
theorem timeDeriv_const (g : ℝ → ℝ) (x t : ℝ) : timeDeriv (fun y _ ↦ g y) x t = 0 := by simp

/-- Linearity of `timeDeriv` under addition. -/
theorem timeDeriv_add {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u x s) t) (hv : DifferentiableAt ℝ (fun s ↦ v x s) t) :
    timeDeriv (fun y s ↦ u y s + v y s) x t = timeDeriv u x t + timeDeriv v x t :=
  deriv_add hu hv

/-- Linearity of `timeDeriv` under subtraction. -/
theorem timeDeriv_sub {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u x s) t) (hv : DifferentiableAt ℝ (fun s ↦ v x s) t) :
    timeDeriv (fun y s ↦ u y s - v y s) x t = timeDeriv u x t - timeDeriv v x t :=
  deriv_sub hu hv

/-- Scalar-multiplication rule for `timeDeriv`. -/
theorem timeDeriv_const_mul (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv (fun y s ↦ c * u y s) x t = c * timeDeriv u x t :=
  deriv_const_mul_field c

/-- The spatial derivative of a spatially uniform profile vanishes. -/
theorem spaceDeriv_const (h : ℝ → ℝ) (x t : ℝ) : spaceDeriv (fun _ s ↦ h s) x t = 0 := by simp

/-- Linearity of `spaceDeriv` under addition. -/
theorem spaceDeriv_add {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) (hv : DifferentiableAt ℝ (fun y ↦ v y t) x) :
    spaceDeriv (fun y s ↦ u y s + v y s) x t = spaceDeriv u x t + spaceDeriv v x t :=
  deriv_add hu hv

/-- Linearity of `spaceDeriv` under subtraction. -/
theorem spaceDeriv_sub {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u y t) x) (hv : DifferentiableAt ℝ (fun y ↦ v y t) x) :
    spaceDeriv (fun y s ↦ u y s - v y s) x t = spaceDeriv u x t - spaceDeriv v x t :=
  deriv_sub hu hv

/-- Scalar-multiplication rule for `spaceDeriv`. -/
theorem spaceDeriv_const_mul (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceDeriv (fun y s ↦ c * u y s) x t = c * spaceDeriv u x t :=
  deriv_const_mul_field c

/-- The spatial Laplacian of a spatially uniform profile vanishes. -/
theorem spaceLaplacian_const (h : ℝ → ℝ) (x t : ℝ) : spaceLaplacian (fun _ s ↦ h s) x t = 0 := by
  have hfun : deriv (fun _ : ℝ ↦ h t) = fun _ ↦ 0 := funext fun y ↦ deriv_const y (h t)
  rw [spaceLaplacian_apply, hfun, deriv_const]

/-- Linearity of `spaceLaplacian` under addition for functions globally differentiable in space. -/
theorem spaceLaplacian_add {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : Differentiable ℝ (fun y ↦ u y t)) (hv : Differentiable ℝ (fun y ↦ v y t))
    (hu' : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hv' : DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x) :
    spaceLaplacian (fun y s ↦ u y s + v y s) x t =
      spaceLaplacian u x t + spaceLaplacian v x t := by
  have hderiv : deriv (fun y ↦ u y t + v y t) =
      fun y ↦ deriv (fun z ↦ u z t) y + deriv (fun z ↦ v z t) y :=
    funext fun y ↦ deriv_add (hu y) (hv y)
  rw [spaceLaplacian_apply, hderiv]
  exact deriv_add hu' hv'

/-- Linearity of `spaceLaplacian` under subtraction for functions globally differentiable in
space. -/
theorem spaceLaplacian_sub {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : Differentiable ℝ (fun y ↦ u y t)) (hv : Differentiable ℝ (fun y ↦ v y t))
    (hu' : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hv' : DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x) :
    spaceLaplacian (fun y s ↦ u y s - v y s) x t =
      spaceLaplacian u x t - spaceLaplacian v x t := by
  have hderiv : deriv (fun y ↦ u y t - v y t) =
      fun y ↦ deriv (fun z ↦ u z t) y - deriv (fun z ↦ v z t) y :=
    funext fun y ↦ deriv_sub (hu y) (hv y)
  rw [spaceLaplacian_apply, hderiv]
  exact deriv_sub hu' hv'

/-- Scalar-multiplication rule for `spaceLaplacian`. -/
theorem spaceLaplacian_const_mul (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceLaplacian (fun y s ↦ c * u y s) x t = c * spaceLaplacian u x t := by
  have hderiv : deriv (fun y ↦ c * u y t) = fun y ↦ c * deriv (fun z ↦ u z t) y :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [spaceLaplacian_apply, hderiv]
  exact deriv_const_mul_field c

/-! ## General Nonlinear Parabolic PDE and Classical IBVP Solutions -/

/-- Residual $u_t(x, t) + \nu(t) u_x(x, t) - \mu(t) u_{xx}(x, t) - \eta(t) F(u(x, t))$ of the
one-dimensional nonlinear parabolic partial differential equation with time-dependent coefficients
$\nu, \mu, \eta$ and nonlinear reaction function $F$. -/
noncomputable def parabolicResidual (ν μ η F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + ν t * spaceDeriv u x t - μ t * spaceLaplacian u x t - η t * F (u x t)

/-- Curried unfolding equation for `parabolicResidual`. -/
theorem parabolicResidual_def (ν μ η F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    parabolicResidual ν μ η F u = fun x t ↦
      timeDeriv u x t + ν t * spaceDeriv u x t - μ t * spaceLaplacian u x t - η t * F (u x t) := by
  rfl

/-- Pointwise unfolding of `parabolicResidual`. -/
@[simp, grind =]
theorem parabolicResidual_apply (ν μ η F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual ν μ η F u x t =
      timeDeriv u x t + ν t * spaceDeriv u x t - μ t * spaceLaplacian u x t - η t * F (u x t) := by
  rfl

/-- Vanishing of `parabolicResidual` expressed as an evolution equation for `timeDeriv`. -/
theorem parabolicResidual_eq_zero_iff (ν μ η F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual ν μ η F u x t = 0 ↔
      timeDeriv u x t + ν t * spaceDeriv u x t =
        μ t * spaceLaplacian u x t + η t * F (u x t) := by
  rw [parabolicResidual_apply]
  constructor <;> intro h <;> linarith

/-- Classical solution predicate for the initial-boundary value problem
$$u_t + \nu(t) u_x - \mu(t) u_{xx} - \eta(t) F(u) = 0$$
on the space-time rectangle $[a, b] \times [0, T]$ with initial profile $u(x, 0) = f(x)$ on
$[a, b]$ and Dirichlet boundary data $u(a, t) = g_1(t)$, $u(b, t) = g_2(t)$ on $[0, T]$, requiring
continuity up to the closed rectangle $[a, b] \times [0, T]$ (and continuous spatial derivatives up
to $[a, b]$ at interior times $t \in (0, T)$) together with classical differentiability and PDE
satisfaction on the space-time interior $(a, b) \times (0, T)$. -/
def IsClassicalParabolicSolutionOn (a b T : ℝ) (ν μ η F f g₁ g₂ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc a b, ContinuousOn (fun s ↦ u x s) (Set.Icc 0 T)) ∧
    (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t ∈ Set.Icc 0 T, ContinuousOn (fun y ↦ u y t) (Set.Icc a b)) ∧
    (∀ t ∈ Set.Ioo 0 T, ContinuousOn (deriv (fun y ↦ u y t)) (Set.Icc a b)) ∧
    (∀ t ∈ Set.Ioo 0 T, ContinuousOn (deriv (deriv (fun y ↦ u y t))) (Set.Icc a b)) ∧
    (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) ∧
    (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, parabolicResidual ν μ η F u x t = 0) ∧
    (∀ x ∈ Set.Icc a b, u x 0 = f x) ∧
    (∀ t ∈ Set.Icc 0 T, u a t = g₁ t ∧ u b t = g₂ t)

/-- Unfolding equation for `IsClassicalParabolicSolutionOn`. -/
theorem isClassicalParabolicSolutionOn_def (a b T : ℝ) (ν μ η F f g₁ g₂ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u =
      ((∀ x ∈ Set.Icc a b, ContinuousOn (fun s ↦ u x s) (Set.Icc 0 T)) ∧
        (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t ∈ Set.Icc 0 T, ContinuousOn (fun y ↦ u y t) (Set.Icc a b)) ∧
        (∀ t ∈ Set.Ioo 0 T, ContinuousOn (deriv (fun y ↦ u y t)) (Set.Icc a b)) ∧
        (∀ t ∈ Set.Ioo 0 T, ContinuousOn (deriv (deriv (fun y ↦ u y t))) (Set.Icc a b)) ∧
        (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T,
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
            DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) ∧
        (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, parabolicResidual ν μ η F u x t = 0) ∧
        (∀ x ∈ Set.Icc a b, u x 0 = f x) ∧
        (∀ t ∈ Set.Icc 0 T, u a t = g₁ t ∧ u b t = g₂ t)) := by rfl

/-- Equivalence characterization of `IsClassicalParabolicSolutionOn`. -/
theorem isClassicalParabolicSolutionOn_iff {a b T : ℝ} {ν μ η F f g₁ g₂ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} :
    IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u ↔
      (∀ x ∈ Set.Icc a b, ContinuousOn (fun s ↦ u x s) (Set.Icc 0 T)) ∧
        (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t ∈ Set.Icc 0 T, ContinuousOn (fun y ↦ u y t) (Set.Icc a b)) ∧
        (∀ t ∈ Set.Ioo 0 T, ContinuousOn (deriv (fun y ↦ u y t)) (Set.Icc a b)) ∧
        (∀ t ∈ Set.Ioo 0 T, ContinuousOn (deriv (deriv (fun y ↦ u y t))) (Set.Icc a b)) ∧
        (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T,
          DifferentiableAt ℝ (fun y ↦ u y t) x ∧
            DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) ∧
        (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo 0 T, parabolicResidual ν μ η F u x t = 0) ∧
        (∀ x ∈ Set.Icc a b, u x 0 = f x) ∧
        (∀ t ∈ Set.Icc 0 T, u a t = g₁ t ∧ u b t = g₂ t) := by exact Iff.rfl

/-- Temporal continuity of $s \mapsto u(x, s)$ on $[0, T]$ for every $x \in [a, b]$. -/
theorem IsClassicalParabolicSolutionOn.continuousOn_time {a b T : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ContinuousOn (fun s ↦ u x s) (Set.Icc 0 T) :=
  h.1 x hx

/-- Interior temporal differentiability of a classical parabolic solution at
$(x, t) \in (a, b) \times (0, T)$. -/
theorem IsClassicalParabolicSolutionOn.differentiableAt_time {a b T : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u)
    {x t : ℝ} (hx : x ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo 0 T) :
    DifferentiableAt ℝ (fun s ↦ u x s) t :=
  h.2.1 x hx t ht

/-- Spatial continuity of $y \mapsto u(y, t)$ on $[a, b]$ for $t \in [0, T]$. -/
theorem IsClassicalParabolicSolutionOn.continuousOn_space {a b T : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContinuousOn (fun y ↦ u y t) (Set.Icc a b) :=
  h.2.2.1 t ht

/-- Spatial continuity of $y \mapsto u_x(y, t)$ on $[a, b]$ for interior times $t \in (0, T)$. -/
theorem IsClassicalParabolicSolutionOn.continuousOn_spaceDeriv {a b T : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    ContinuousOn (deriv (fun y ↦ u y t)) (Set.Icc a b) :=
  h.2.2.2.1 t ht

/-- Spatial continuity of $y \mapsto u_{xx}(y, t)$ on $[a, b]$ for interior times $t \in (0, T)$.
-/
theorem IsClassicalParabolicSolutionOn.continuousOn_spaceLaplacian {a b T : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    ContinuousOn (deriv (deriv (fun y ↦ u y t))) (Set.Icc a b) :=
  h.2.2.2.2.1 t ht

/-- First-order spatial differentiability of $y \mapsto u(y, t)$ at
$(x, t) \in (a, b) \times (0, T)$. -/
theorem IsClassicalParabolicSolutionOn.differentiableAt_space {a b T : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u)
    {x t : ℝ} (hx : x ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo 0 T) :
    DifferentiableAt ℝ (fun y ↦ u y t) x :=
  (h.2.2.2.2.2.1 x hx t ht).1

/-- Second-order spatial differentiability (differentiability of $u_x$) at
$(x, t) \in (a, b) \times (0, T)$. -/
theorem IsClassicalParabolicSolutionOn.differentiableAt_spaceDeriv {a b T : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u)
    {x t : ℝ} (hx : x ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo 0 T) :
    DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x :=
  (h.2.2.2.2.2.1 x hx t ht).2

/-- Pointwise PDE satisfaction on $(a, b) \times (0, T)$ for a classical parabolic solution. -/
theorem IsClassicalParabolicSolutionOn.residual_eq_zero {a b T : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u)
    {x t : ℝ} (hx : x ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo 0 T) :
    parabolicResidual ν μ η F u x t = 0 :=
  h.2.2.2.2.2.2.1 x hx t ht

/-- Initial condition $u(x, 0) = f(x)$ on $[a, b]$ for a classical parabolic solution. -/
theorem IsClassicalParabolicSolutionOn.init_eq {a b T : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    u x 0 = f x :=
  h.2.2.2.2.2.2.2.1 x hx

/-- Left Dirichlet boundary condition $u(a, t) = g_1(t)$ on $[0, T]$. -/
theorem IsClassicalParabolicSolutionOn.left_bc_eq {a b T : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u a t = g₁ t :=
  (h.2.2.2.2.2.2.2.2 t ht).1

/-- Right Dirichlet boundary condition $u(b, t) = g_2(t)$ on $[0, T]$. -/
theorem IsClassicalParabolicSolutionOn.right_bc_eq {a b T : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u b t = g₂ t :=
  (h.2.2.2.2.2.2.2.2 t ht).2

/-- Global regularity constructor for `IsClassicalParabolicSolutionOn`: any function differentiable
in time everywhere and $C^2$ in space at every time that satisfies the PDE, initial condition, and
Dirichlet boundary conditions on $[a, b] \times [0, T]$ is a classical solution. -/
theorem IsClassicalParabolicSolutionOn.of_global {a b T : ℝ} {ν μ η F f g₁ g₂ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ}
    (hut : ∀ x t, DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hux : ∀ t, ContDiff ℝ 2 (fun y ↦ u y t))
    (hpde : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, parabolicResidual ν μ η F u x t = 0)
    (hic : ∀ x ∈ Set.Icc a b, u x 0 = f x)
    (hbc : ∀ t ∈ Set.Icc 0 T, u a t = g₁ t ∧ u b t = g₂ t) :
    IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u := by
  refine ⟨fun x _ ↦ Differentiable.continuous (fun t ↦ hut x t) |>.continuousOn,
    fun x _ t _ ↦ hut x t,
    fun t _ ↦ (hux t).continuous.continuousOn,
    fun t _ ↦ ((hux t).continuous_deriv (by decide)).continuousOn,
    fun t _ ↦ ?_,
    fun x _ t _ ↦ ⟨(hux t).differentiable (by decide) x, (hux t).differentiable_deriv_two x⟩,
    fun x hx t ht ↦ hpde x (Set.Ioo_subset_Icc_self hx) t (Set.Ioo_subset_Icc_self ht),
    hic, hbc⟩
  have hderiv : ContDiff ℝ (1 + 1) (fun y ↦ u y t) := hux t
  exact (hderiv.deriv'.continuous_deriv_one).continuousOn

/-- Splitting $F(u) = F_l(u) + F_n(u)$ of a reaction function into an $\mathbb{R}$-linear part
$F_l$ and a nonlinear part $F_n$. -/
def IsReactionSplitting (F Fl Fn : ℝ → ℝ) : Prop :=
  (∀ u, F u = Fl u + Fn u) ∧
    (∀ u v, Fl (u + v) = Fl u + Fl v) ∧
    (∀ c u, Fl (c * u) = c * Fl u)

/-- Unfolding equation for `IsReactionSplitting`. -/
theorem isReactionSplitting_def (F Fl Fn : ℝ → ℝ) :
    IsReactionSplitting F Fl Fn =
      ((∀ u, F u = Fl u + Fn u) ∧
        (∀ u v, Fl (u + v) = Fl u + Fl v) ∧
        (∀ c u, Fl (c * u) = c * Fl u)) := by rfl

/-- Characterization of `IsReactionSplitting`. -/
theorem isReactionSplitting_iff {F Fl Fn : ℝ → ℝ} :
    IsReactionSplitting F Fl Fn ↔
      (∀ u, F u = Fl u + Fn u) ∧
        (∀ u v, Fl (u + v) = Fl u + Fl v) ∧
        (∀ c u, Fl (c * u) = c * Fl u) := by exact Iff.rfl

/-- Evaluates a reaction splitting $F(u) = F_l(u) + F_n(u)$ at $u$. -/
theorem IsReactionSplitting.apply_eq {F Fl Fn : ℝ → ℝ}
    (h : IsReactionSplitting F Fl Fn) (u : ℝ) : F u = Fl u + Fn u :=
  h.1 u

/-- Additivity of the linear reaction component $F_l$. -/
theorem IsReactionSplitting.linear_add {F Fl Fn : ℝ → ℝ}
    (h : IsReactionSplitting F Fl Fn) (u v : ℝ) : Fl (u + v) = Fl u + Fl v :=
  h.2.1 u v

/-- Scalar homogeneity of the linear reaction component $F_l$. -/
theorem IsReactionSplitting.linear_mul {F Fl Fn : ℝ → ℝ}
    (h : IsReactionSplitting F Fl Fn) (c u : ℝ) : Fl (c * u) = c * Fl u :=
  h.2.2 c u

/-- Every $\mathbb{R}$-linear reaction component satisfies $F_l(u) = F_l(1) \cdot u$. -/
theorem IsReactionSplitting.linear_eq_mul {F Fl Fn : ℝ → ℝ}
    (h : IsReactionSplitting F Fl Fn) (u : ℝ) : Fl u = Fl 1 * u := by
  simpa [mul_comm] using h.2.2 u 1

/-- Vanishing of the linear reaction component at $0$: $F_l(0) = 0$. -/
theorem IsReactionSplitting.linear_zero {F Fl Fn : ℝ → ℝ}
    (h : IsReactionSplitting F Fl Fn) : Fl 0 = 0 := by
  simpa using h.2.2 0 0

/-- Rewrites `parabolicResidual` using a reaction splitting $F = F_l + F_n$. -/
theorem IsReactionSplitting.parabolicResidual_eq {F Fl Fn : ℝ → ℝ}
    (h : IsReactionSplitting F Fl Fn) (ν μ η : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual ν μ η F u x t =
      timeDeriv u x t + ν t * spaceDeriv u x t - μ t * spaceLaplacian u x t -
        η t * (Fl (u x t) + Fn (u x t)) := by
  rw [parabolicResidual_apply, h.apply_eq]

/-! ## Poisson Source Reformulation -/

/-- Inhomogeneous Poisson source term
$$b(x, t) = \frac{u_t(x, t)}{\mu(t)} + \frac{\nu(t)}{\mu(t)} u_x(x, t)
  - \frac{\eta(t)}{\mu(t)} F(u(x, t))$$
obtained by solving the parabolic PDE for $u_{xx}(x, t)$ when $\mu(t) \neq 0$. -/
noncomputable def inhomogeneousSource (ν μ η F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t / μ t + (ν t / μ t) * spaceDeriv u x t - (η t / μ t) * F (u x t)

/-- Curried unfolding equation for `inhomogeneousSource`. -/
theorem inhomogeneousSource_def (ν μ η F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    inhomogeneousSource ν μ η F u = fun x t ↦
      timeDeriv u x t / μ t + (ν t / μ t) * spaceDeriv u x t - (η t / μ t) * F (u x t) := by rfl

/-- Pointwise evaluation of `inhomogeneousSource`. -/
@[simp, grind =]
theorem inhomogeneousSource_apply (ν μ η F : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    inhomogeneousSource ν μ η F u x t =
      timeDeriv u x t / μ t + (ν t / μ t) * spaceDeriv u x t - (η t / μ t) * F (u x t) := by rfl

/-- Rewrites `inhomogeneousSource` using a reaction splitting $F = F_l + F_n$. -/
theorem IsReactionSplitting.inhomogeneousSource_eq {F Fl Fn : ℝ → ℝ}
    (h : IsReactionSplitting F Fl Fn) (ν μ η : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    inhomogeneousSource ν μ η F u x t =
      timeDeriv u x t / μ t + (ν t / μ t) * spaceDeriv u x t -
        (η t / μ t) * (Fl (u x t) + Fn (u x t)) := by
  rw [inhomogeneousSource_apply, h.apply_eq]

/-- When the diffusion coefficient satisfies $\mu(t) \neq 0$, the Poisson equation
$u_{xx}(x, t) = b(x, t)$ is equivalent to vanishing of the parabolic residual. -/
theorem spaceLaplacian_eq_inhomogeneousSource_iff {ν μ η F : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {x t : ℝ} (hμ : μ t ≠ 0) :
    spaceLaplacian u x t = inhomogeneousSource ν μ η F u x t ↔
      parabolicResidual ν μ η F u x t = 0 := by
  rw [inhomogeneousSource_apply, parabolicResidual_apply]
  constructor <;> intro h
  · field_simp [hμ] at h; linarith
  · field_simp [hμ]; linarith

/-- Every classical parabolic solution satisfies the Poisson reformulation
$u_{xx}(x, t) = b(x, t)$ at interior points $(x, t) \in (a, b) \times (0, T)$ where
$\mu(t) \neq 0$. -/
theorem IsClassicalParabolicSolutionOn.spaceLaplacian_eq_inhomogeneousSource {a b T : ℝ}
    {ν μ η F f g₁ g₂ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalParabolicSolutionOn a b T ν μ η F f g₁ g₂ u)
    {x t : ℝ} (hx : x ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo 0 T) (hμ : μ t ≠ 0) :
    spaceLaplacian u x t = inhomogeneousSource ν μ η F u x t :=
  (spaceLaplacian_eq_inhomogeneousSource_iff hμ).mpr (h.residual_eq_zero hx ht)

/-! ## Named Reaction Families and Linear-Nonlinear Splittings -/

/-- Cubic FitzHugh–Nagumo reaction function $F(u) = u(1 - u)(\rho - u)$ with threshold parameter
$\rho \in \mathbb{R}$. -/
def fitzhughNagumoReaction (ρ u : ℝ) : ℝ := u * (1 - u) * (ρ - u)

/-- Curried unfolding equation for `fitzhughNagumoReaction`. -/
theorem fitzhughNagumoReaction_def (ρ : ℝ) :
    fitzhughNagumoReaction ρ = fun u ↦ u * (1 - u) * (ρ - u) := by rfl

/-- Pointwise evaluation of `fitzhughNagumoReaction`. -/
@[simp, grind =]
theorem fitzhughNagumoReaction_apply (ρ u : ℝ) :
    fitzhughNagumoReaction ρ u = u * (1 - u) * (ρ - u) := by rfl

/-- Linear part $F_l(u) = \rho u$ of the FitzHugh–Nagumo reaction polynomial. -/
def fitzhughNagumoLinear (ρ u : ℝ) : ℝ := ρ * u

/-- Curried unfolding equation for `fitzhughNagumoLinear`. -/
theorem fitzhughNagumoLinear_def (ρ : ℝ) : fitzhughNagumoLinear ρ = fun u ↦ ρ * u := by rfl

/-- Pointwise evaluation of `fitzhughNagumoLinear`. -/
@[simp, grind =]
theorem fitzhughNagumoLinear_apply (ρ u : ℝ) : fitzhughNagumoLinear ρ u = ρ * u := by rfl

/-- Additivity of `fitzhughNagumoLinear ρ`. -/
theorem fitzhughNagumoLinear_add (ρ u v : ℝ) :
    fitzhughNagumoLinear ρ (u + v) = fitzhughNagumoLinear ρ u + fitzhughNagumoLinear ρ v := by
  simp [mul_add]

/-- Homogeneity of `fitzhughNagumoLinear ρ` under scalar multiplication. -/
theorem fitzhughNagumoLinear_mul (ρ c u : ℝ) :
    fitzhughNagumoLinear ρ (c * u) = c * fitzhughNagumoLinear ρ u := by simp; ring

/-- Bundled $\mathbb{R}$-linear map realizing `fitzhughNagumoLinear ρ`. -/
def fitzhughNagumoLinearMap (ρ : ℝ) : ℝ →ₗ[ℝ] ℝ where
  toFun := fitzhughNagumoLinear ρ
  map_add' := by exact fitzhughNagumoLinear_add ρ
  map_smul' c u := by exact fitzhughNagumoLinear_mul ρ c u

/-- Coercion of `fitzhughNagumoLinearMap ρ` agrees with `fitzhughNagumoLinear ρ`. -/
@[simp, grind =]
theorem fitzhughNagumoLinearMap_apply (ρ u : ℝ) : fitzhughNagumoLinearMap ρ u = ρ * u := by rfl

/-- Nonlinear polynomial part $F_n(u) = -(1 + \rho) u^2 + u^3$ of the FitzHugh–Nagumo reaction. -/
def fitzhughNagumoNonlinear (ρ u : ℝ) : ℝ := -(1 + ρ) * u ^ 2 + u ^ 3

/-- Curried unfolding equation for `fitzhughNagumoNonlinear`. -/
theorem fitzhughNagumoNonlinear_def (ρ : ℝ) :
    fitzhughNagumoNonlinear ρ = fun u ↦ -(1 + ρ) * u ^ 2 + u ^ 3 := by rfl

/-- Pointwise evaluation of `fitzhughNagumoNonlinear`. -/
@[simp, grind =]
theorem fitzhughNagumoNonlinear_apply (ρ u : ℝ) :
    fitzhughNagumoNonlinear ρ u = -(1 + ρ) * u ^ 2 + u ^ 3 := by rfl

/-- Exact decomposition $u(1 - u)(\rho - u) = \rho u + (-(1 + \rho) u^2 + u^3)$ into linear and
higher-order nonlinear parts. -/
theorem isReactionSplitting_fitzhughNagumo (ρ : ℝ) :
    IsReactionSplitting (fitzhughNagumoReaction ρ)
      (fitzhughNagumoLinear ρ) (fitzhughNagumoNonlinear ρ) :=
  ⟨fun u ↦ by simp; ring, fitzhughNagumoLinear_add ρ, fitzhughNagumoLinear_mul ρ⟩

/-- Equilibrium root $u = 0$ of `fitzhughNagumoReaction ρ`. -/
theorem fitzhughNagumoReaction_zero (ρ : ℝ) : fitzhughNagumoReaction ρ 0 = 0 := by simp

/-- Equilibrium root $u = 1$ of `fitzhughNagumoReaction ρ`. -/
theorem fitzhughNagumoReaction_one (ρ : ℝ) : fitzhughNagumoReaction ρ 1 = 0 := by simp

/-- Equilibrium root $u = \rho$ of `fitzhughNagumoReaction ρ`. -/
theorem fitzhughNagumoReaction_self (ρ : ℝ) : fitzhughNagumoReaction ρ ρ = 0 := by simp

/-- Complete characterization of the roots of `fitzhughNagumoReaction ρ`. -/
theorem fitzhughNagumoReaction_eq_zero_iff (ρ u : ℝ) :
    fitzhughNagumoReaction ρ u = 0 ↔ u = 0 ∨ u = 1 ∨ u = ρ := by
  rw [fitzhughNagumoReaction_apply, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  tauto

/-- Cubic reaction $F(u) = u(1 - u^2)$ of the real Newell–Whitehead amplitude equation. -/
def newellWhiteheadReaction (u : ℝ) : ℝ := u * (1 - u ^ 2)

/-- Curried unfolding equation for `newellWhiteheadReaction`. -/
theorem newellWhiteheadReaction_def : newellWhiteheadReaction = fun u ↦ u * (1 - u ^ 2) := by rfl

/-- Pointwise evaluation of `newellWhiteheadReaction`. -/
@[simp, grind =]
theorem newellWhiteheadReaction_apply (u : ℝ) : newellWhiteheadReaction u = u * (1 - u ^ 2) := by
  rfl

/-- Setting $\rho = -1$ in the negated FitzHugh–Nagumo reaction $-u(1 - u)(\rho - u)$ yields the
real Newell–Whitehead reaction $u(1 - u^2)$. -/
theorem neg_fitzhughNagumoReaction_neg_one (u : ℝ) :
    -fitzhughNagumoReaction (-1) u = newellWhiteheadReaction u := by simp; ring

/-- Linear-nonlinear splitting $u(1 - u^2) = u + (-u^3)$ for `newellWhiteheadReaction`. -/
theorem isReactionSplitting_newellWhitehead :
    IsReactionSplitting newellWhiteheadReaction (fun u ↦ u) (fun u ↦ -u ^ 3) :=
  ⟨fun u ↦ by simp; ring, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Logistic Fisher reaction $F(u) = u(1 - u)$. -/
def fisherReaction (u : ℝ) : ℝ := u * (1 - u)

/-- Curried unfolding equation for `fisherReaction`. -/
theorem fisherReaction_def : fisherReaction = fun u ↦ u * (1 - u) := by rfl

/-- Pointwise evaluation of `fisherReaction`. -/
@[simp, grind =]
theorem fisherReaction_apply (u : ℝ) : fisherReaction u = u * (1 - u) := by rfl

/-- Equilibrium root $u = 0$ of `fisherReaction`. -/
theorem fisherReaction_zero : fisherReaction 0 = 0 := by simp

/-- Equilibrium root $u = 1$ of `fisherReaction`. -/
theorem fisherReaction_one : fisherReaction 1 = 0 := by simp

/-- Linear-nonlinear splitting $u(1 - u) = u + (-u^2)$ for `fisherReaction`. -/
theorem isReactionSplitting_fisher :
    IsReactionSplitting fisherReaction (fun u ↦ u) (fun u ↦ -u ^ 2) :=
  ⟨fun u ↦ by simp; ring, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Bistable cubic Allen–Cahn reaction $F(u) = u(1 - u^2)$. -/
def allenCahnReaction (u : ℝ) : ℝ := u * (1 - u ^ 2)

/-- Curried unfolding equation for `allenCahnReaction`. -/
theorem allenCahnReaction_def : allenCahnReaction = fun u ↦ u * (1 - u ^ 2) := by rfl

/-- Pointwise evaluation of `allenCahnReaction`. -/
@[simp, grind =]
theorem allenCahnReaction_apply (u : ℝ) : allenCahnReaction u = u * (1 - u ^ 2) := by rfl

/-- `allenCahnReaction` and `newellWhiteheadReaction` are identical functions on $\mathbb{R}$. -/
theorem allenCahnReaction_eq_newellWhiteheadReaction :
    allenCahnReaction = newellWhiteheadReaction := by rfl

/-- Linear-nonlinear splitting $u(1 - u^2) = u + (-u^3)$ for `allenCahnReaction`. -/
theorem isReactionSplitting_allenCahn :
    IsReactionSplitting allenCahnReaction (fun u ↦ u) (fun u ↦ -u ^ 3) :=
  ⟨fun u ↦ by simp; ring, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Generalized Fisher reaction $F_\alpha(u) = u(1 - u^\alpha)$ defined via real exponentiation
`Real.rpow`. -/
noncomputable def generalizedFisherReaction (α u : ℝ) : ℝ := u * (1 - u ^ α)

/-- Curried unfolding equation for `generalizedFisherReaction`. -/
theorem generalizedFisherReaction_def (α : ℝ) :
    generalizedFisherReaction α = fun u ↦ u * (1 - u ^ α) := by rfl

/-- Pointwise evaluation of `generalizedFisherReaction`. -/
@[grind =]
theorem generalizedFisherReaction_apply (α u : ℝ) :
    generalizedFisherReaction α u = u * (1 - u ^ α) := by rfl

/-- At exponent $\alpha = 1$, `generalizedFisherReaction` reduces to `fisherReaction`. -/
@[simp]
theorem generalizedFisherReaction_one (u : ℝ) :
    generalizedFisherReaction 1 u = fisherReaction u := by
  rw [generalizedFisherReaction_apply, fisherReaction_apply, Real.rpow_one]

/-- At exponent $\alpha = 2$, `generalizedFisherReaction` reduces to `allenCahnReaction` for all
$u \in \mathbb{R}$. -/
@[simp]
theorem generalizedFisherReaction_two (u : ℝ) :
    generalizedFisherReaction 2 u = allenCahnReaction u := by
  rw [generalizedFisherReaction_apply, allenCahnReaction_apply, Real.rpow_two]

/-- Equilibrium root $u = 0$ of `generalizedFisherReaction α`. -/
theorem generalizedFisherReaction_zero (α : ℝ) : generalizedFisherReaction α 0 = 0 := by
  rw [generalizedFisherReaction_apply, zero_mul]

/-- Equilibrium root $u = 1$ of `generalizedFisherReaction α`. -/
theorem generalizedFisherReaction_one_right (α : ℝ) : generalizedFisherReaction α 1 = 0 := by
  rw [generalizedFisherReaction_apply, Real.one_rpow, sub_self, mul_zero]

/-- Linear-nonlinear splitting $u(1 - u^\alpha) = u + (-u \cdot u^\alpha)$ for
`generalizedFisherReaction α`. -/
theorem isReactionSplitting_generalizedFisher (α : ℝ) :
    IsReactionSplitting (generalizedFisherReaction α) (fun u ↦ u) (fun u ↦ -u * u ^ α) :=
  ⟨fun u ↦ by rw [generalizedFisherReaction_apply]; ring, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-! ## Repaired Specializations of the Parabolic Residual -/

/-- Specialization of `parabolicResidual` with $\nu = 0$, $\mu = 1$, $\eta = -1$, and
$F = \mathrm{fitzhughNagumoReaction}\,\rho$ to the classic FitzHugh–Nagumo residual
$u_t - (u_{xx} - u(1 - u)(\rho - u))$. -/
theorem parabolicResidual_classicFitzhughNagumo (ρ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1)
      (fitzhughNagumoReaction ρ) u x t =
      timeDeriv u x t - (spaceLaplacian u x t - fitzhughNagumoReaction ρ (u x t)) := by
  rw [parabolicResidual_apply]; ring

/-- Vanishing of the classic FitzHugh–Nagumo `parabolicResidual` is equivalent to
$u_t = u_{xx} - u(1 - u)(\rho - u)$. -/
theorem parabolicResidual_classicFitzhughNagumo_eq_zero_iff (ρ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1)
      (fitzhughNagumoReaction ρ) u x t = 0 ↔
      timeDeriv u x t = spaceLaplacian u x t - fitzhughNagumoReaction ρ (u x t) := by
  rw [parabolicResidual_classicFitzhughNagumo, sub_eq_zero]

/-- Setting $\rho = -1$ in the classic FitzHugh–Nagumo residual yields the real Newell–Whitehead
residual $u_t - (u_{xx} + u(1 - u^2))$. -/
theorem parabolicResidual_realNewellWhitehead (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1)
      (fitzhughNagumoReaction (-1)) u x t =
      timeDeriv u x t - (spaceLaplacian u x t + newellWhiteheadReaction (u x t)) := by
  rw [parabolicResidual_classicFitzhughNagumo, ← neg_fitzhughNagumoReaction_neg_one]; ring

/-- Direct specialization of `parabolicResidual` with $\nu = 0$, $\mu = 1$, $\eta = 1$, and
$F = \mathrm{newellWhiteheadReaction}$ to $u_t - (u_{xx} + u(1 - u^2))$. -/
theorem parabolicResidual_newellWhitehead (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) newellWhiteheadReaction u x t =
      timeDeriv u x t - (spaceLaplacian u x t + newellWhiteheadReaction (u x t)) := by
  rw [parabolicResidual_apply]; ring

/-- Specialization of `parabolicResidual` to the generalized FitzHugh–Nagumo equation with
arbitrary time-dependent coefficients $\nu, \mu, \eta$ and cubic reaction
$F(u) = u(1 - u)(\rho - u)$. -/
theorem parabolicResidual_generalizedFitzhughNagumo (ν μ η : ℝ → ℝ) (ρ : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual ν μ η (fitzhughNagumoReaction ρ) u x t =
      timeDeriv u x t + ν t * spaceDeriv u x t - μ t * spaceLaplacian u x t -
        η t * (u x t * (1 - u x t) * (ρ - u x t)) := by
  rw [parabolicResidual_apply, fitzhughNagumoReaction_apply]

/-- Specialization of `parabolicResidual` with $\nu = 0$, $\mu = 1$, $\eta = 1$, and
$F = \mathrm{fisherReaction}$ to the classic Fisher residual $u_t - (u_{xx} + u(1 - u))$. -/
theorem parabolicResidual_classicFisher (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fisherReaction u x t =
      timeDeriv u x t - (spaceLaplacian u x t + fisherReaction (u x t)) := by
  rw [parabolicResidual_apply]; ring

/-- Vanishing of the classic Fisher `parabolicResidual` is equivalent to
$u_t = u_{xx} + u(1 - u)$. -/
theorem parabolicResidual_classicFisher_eq_zero_iff (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fisherReaction u x t = 0 ↔
      timeDeriv u x t = spaceLaplacian u x t + fisherReaction (u x t) := by
  rw [parabolicResidual_classicFisher, sub_eq_zero]

/-- Specialization of `parabolicResidual` with $\nu = 0$, $\mu = 1$, $\eta = 1$, and
$F = \mathrm{allenCahnReaction}$ to the Allen–Cahn residual $u_t - (u_{xx} + u(1 - u^2))$. -/
theorem parabolicResidual_allenCahn (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) allenCahnReaction u x t =
      timeDeriv u x t - (spaceLaplacian u x t + allenCahnReaction (u x t)) := by
  rw [parabolicResidual_apply]; ring

/-- Specialization of `parabolicResidual` with $\nu = 0$, $\mu = 1$, $\eta = 1$, and
$F = \mathrm{generalizedFisherReaction}\,\alpha$ to the generalized Fisher residual
$u_t - (u_{xx} + u(1 - u^\alpha))$. -/
theorem parabolicResidual_generalizedFisher (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
      (generalizedFisherReaction α) u x t =
      timeDeriv u x t - (spaceLaplacian u x t + generalizedFisherReaction α (u x t)) := by
  rw [parabolicResidual_apply]; ring

/-- Vanishing of the generalized Fisher `parabolicResidual` is equivalent to
$u_t = u_{xx} + u(1 - u^\alpha)$. -/
theorem parabolicResidual_generalizedFisher_eq_zero_iff (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
      (generalizedFisherReaction α) u x t = 0 ↔
      timeDeriv u x t = spaceLaplacian u x t + generalizedFisherReaction α (u x t) := by
  rw [parabolicResidual_generalizedFisher, sub_eq_zero]

/-! ## Counterexamples to the Literal $\nu = \mu = \eta = 1$ Parameter Assignment -/

private theorem spatialLinear_timeDeriv (x t : ℝ) : timeDeriv (fun y _ ↦ y) x t = 0 :=
  timeDeriv_const id x t

private theorem spatialLinear_spaceDeriv (x t : ℝ) : spaceDeriv (fun y _ ↦ y) x t = 1 :=
  HasDerivAt.spaceDeriv_eq (hasDerivAt_id x)

private theorem spatialLinear_spaceLaplacian (x t : ℝ) : spaceLaplacian (fun y _ ↦ y) x t = 0 :=
  spaceLaplacian_eq_of_hasDerivAt (u' := fun _ ↦ 1)
    (fun y ↦ hasDerivAt_id y) (hasDerivAt_const x 1)

/-- Evaluating `parabolicResidual` with $\nu = \mu = \eta = 1$ on the smooth profile $u(x, t) = x$
at $(0, 0)$ gives $1 - F(0)$ due to the uncancelled advection derivative $u_x(0, 0) = 1$. -/
theorem literalUnitCoeffs_parabolicResidual_spatialLinear (F : ℝ → ℝ) :
    parabolicResidual (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) F (fun x _ ↦ x) 0 0 = 1 - F 0 := by
  rw [parabolicResidual_apply, spatialLinear_timeDeriv, spatialLinear_spaceDeriv,
    spatialLinear_spaceLaplacian]
  ring

/-- Whenever $F(0) = 0$, the literal assignment $\nu = \mu = \eta = 1$ evaluates to $1$ on
$u(x, t) = x$ at $(0, 0)$, whereas both reaction-diffusion residuals $u_t - (u_{xx} \mp F(u))$
evaluate to $0$. -/
theorem literalUnitCoeffs_parabolicResidual_eq_one_of_map_zero {F : ℝ → ℝ} (hF : F 0 = 0) :
    parabolicResidual (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) F (fun x _ ↦ x) 0 0 = 1 ∧
      timeDeriv (fun x _ ↦ x) 0 0 - (spaceLaplacian (fun x _ ↦ x) 0 0 - F 0) = 0 ∧
      timeDeriv (fun x _ ↦ x) 0 0 - (spaceLaplacian (fun x _ ↦ x) 0 0 + F 0) = 0 := by
  rw [literalUnitCoeffs_parabolicResidual_spatialLinear, spatialLinear_timeDeriv,
    spatialLinear_spaceLaplacian, hF]
  norm_num

/-- Smooth counterexample showing that for every $\rho \in \mathbb{R}$ (in particular for
$0 \le \rho \le 1$ and $\rho = -1$), the literal assignment $\nu = \mu = \eta = 1$ with
$F = \mathrm{fitzhughNagumoReaction}\,\rho$ does not coincide with the classic FitzHugh–Nagumo
residual $u_t - (u_{xx} - u(1 - u)(\rho - u))$. -/
theorem literalCaseOne_residual_ne_classicFitzhughNagumo (ρ : ℝ) :
    parabolicResidual (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fitzhughNagumoReaction ρ) (fun x _ ↦ x) 0 0 ≠
      parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1)
        (fitzhughNagumoReaction ρ) (fun x _ ↦ x) 0 0 := by
  have h := literalUnitCoeffs_parabolicResidual_eq_one_of_map_zero (fitzhughNagumoReaction_zero ρ)
  rw [parabolicResidual_classicFitzhughNagumo, h.1, h.2.1]
  exact one_ne_zero

/-- Even on spatially constant profiles (where $u_x = 0$, isolating the sign of $\eta$), the
literal assignment $\eta = 1$ differs from the classic FitzHugh–Nagumo sign $\eta = -1$ at
$u \equiv 1 / 2$ whenever $\rho \neq 1 / 2$ (for instance at $\rho = 0$, $1$, or $-1$). -/
theorem literalCaseOne_sign_ne_classicFitzhughNagumo_on_const {ρ : ℝ} (hρ : ρ ≠ 1 / 2) :
    parabolicResidual (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fitzhughNagumoReaction ρ) (fun _ _ ↦ 1 / 2) 0 0 ≠
      parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1)
        (fitzhughNagumoReaction ρ) (fun _ _ ↦ 1 / 2) 0 0 := by
  rw [parabolicResidual_classicFitzhughNagumo, parabolicResidual_apply,
    timeDeriv_const, spaceDeriv_const, spaceLaplacian_const, fitzhughNagumoReaction_apply]
  intro h
  apply hρ
  linarith

/-- Smooth counterexample showing that the literal assignment $\nu = \mu = \eta = 1$ with
$F = \mathrm{fisherReaction}$ does not coincide with the classic Fisher residual
$u_t - (u_{xx} + u(1 - u))$. -/
theorem literalCaseThree_residual_ne_classicFisher :
    parabolicResidual (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      fisherReaction (fun x _ ↦ x) 0 0 ≠
      parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
        fisherReaction (fun x _ ↦ x) 0 0 := by
  have h := literalUnitCoeffs_parabolicResidual_eq_one_of_map_zero fisherReaction_zero
  rw [parabolicResidual_classicFisher, h.1, h.2.2]
  exact one_ne_zero

/-- Smooth counterexample showing that for every $\alpha \in \mathbb{R}$ (in particular $\alpha = 2$
for Allen–Cahn and $\alpha > 2$ for generalized Fisher), the literal assignment
$\nu = \mu = \eta = 1$ with $F = \mathrm{generalizedFisherReaction}\,\alpha$ does not coincide with
the generalized Fisher residual $u_t - (u_{xx} + u(1 - u^\alpha))$. -/
theorem literalCaseFour_residual_ne_generalizedFisher (α : ℝ) :
    parabolicResidual (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (generalizedFisherReaction α) (fun x _ ↦ x) 0 0 ≠
      parabolicResidual (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
        (generalizedFisherReaction α) (fun x _ ↦ x) 0 0 := by
  have h := literalUnitCoeffs_parabolicResidual_eq_one_of_map_zero
    (generalizedFisherReaction_zero α)
  rw [parabolicResidual_generalizedFisher, h.1, h.2.2]
  exact one_ne_zero

/-! ## Non-Vacuity Witnesses for `IsClassicalParabolicSolutionOn` -/

/-- The non-degenerate spatially quadratic, temporally evolving diffusion profile
$u(x, t) = x^2 + 2 \kappa t$ (with $u_t = 2 \kappa$, $u_x = 2 x$, and $u_{xx} = 2$) is a classical
parabolic solution on any rectangle $[a, b] \times [0, T]$. -/
theorem isClassicalParabolicSolutionOn_quadraticHeat (a b T κ : ℝ) (F : ℝ → ℝ) :
    IsClassicalParabolicSolutionOn a b T (fun _ ↦ 0) (fun _ ↦ κ) (fun _ ↦ 0) F
      (fun x ↦ x ^ 2) (fun t ↦ a ^ 2 + 2 * κ * t) (fun t ↦ b ^ 2 + 2 * κ * t)
      (fun x t ↦ x ^ 2 + 2 * κ * t) := by
  have hdt : ∀ x t, HasDerivAt (fun s ↦ x ^ 2 + 2 * κ * s) (2 * κ) t := fun x t ↦ by
    simpa using (hasDerivAt_const t (x ^ 2)).fun_add ((hasDerivAt_id' t).const_mul (2 * κ))
  have hdx : ∀ t y, HasDerivAt (fun z ↦ z ^ 2 + 2 * κ * t) (2 * y) y := fun t y ↦ by
    simpa using (hasDerivAt_pow 2 y).fun_add (hasDerivAt_const y (2 * κ * t))
  have hdxx : ∀ x, HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := fun x ↦ by
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  refine IsClassicalParabolicSolutionOn.of_global
    (fun x t ↦ (hdt x t).differentiableAt)
    (fun _ ↦ (contDiff_id.pow 2).add contDiff_const)
    (fun x _ t _ ↦ ?_) (fun x _ ↦ by ring) (fun _ _ ↦ ⟨rfl, rfl⟩)
  have hlap : spaceLaplacian (fun x t ↦ x ^ 2 + 2 * κ * t) x t = 2 :=
    spaceLaplacian_eq_of_hasDerivAt (u := fun x t ↦ x ^ 2 + 2 * κ * t) (hdx t) (hdxx x)
  rw [parabolicResidual_apply, HasDerivAt.timeDeriv_eq (hdt x t), hlap]
  ring

/-- The logistic profile $u(x, t) = (1 + e^{-t})^{-1}$ is a smooth, strictly non-constant
classical solution of the classic Fisher equation $u_t = u_{xx} + u(1 - u)$ on any rectangle
$[a, b] \times [0, T]$, exercising `IsClassicalParabolicSolutionOn` with nonzero diffusion
$\mu = 1$ and active nonlinear reaction $\eta = 1$, $F = \mathrm{fisherReaction}$. -/
theorem isClassicalParabolicSolutionOn_logisticFisher (a b T : ℝ) :
    IsClassicalParabolicSolutionOn a b T (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) fisherReaction
      (fun _ ↦ (1 + Real.exp 0)⁻¹)
      (fun t ↦ (1 + Real.exp (-t))⁻¹)
      (fun t ↦ (1 + Real.exp (-t))⁻¹)
      (fun _ t ↦ (1 + Real.exp (-t))⁻¹) := by
  have hpos : ∀ t : ℝ, 1 + Real.exp (-t) ≠ 0 := fun t ↦ by positivity
  have hdt : ∀ t : ℝ,
      HasDerivAt (fun s ↦ (1 + Real.exp (-s))⁻¹)
        (Real.exp (-t) / (1 + Real.exp (-t)) ^ 2) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (((hasDerivAt_id' t).fun_neg).exp)
    simpa [neg_div, neg_neg] using hexp.fun_inv (hpos t)
  refine IsClassicalParabolicSolutionOn.of_global
    (fun _ t ↦ (hdt t).differentiableAt) (fun _ ↦ contDiff_const)
    (fun x _ t _ ↦ ?_) (fun _ _ ↦ by simp) (fun _ _ ↦ ⟨rfl, rfl⟩)
  rw [parabolicResidual_classicFisher, HasDerivAt.timeDeriv_eq (hdt t),
    spaceLaplacian_const (fun s ↦ (1 + Real.exp (-s))⁻¹) x t, fisherReaction_apply]
  have hne := hpos t
  field_simp [hne]
  ring

end Papers.arxiv_2305_12210
