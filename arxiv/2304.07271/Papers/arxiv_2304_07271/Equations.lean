module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassil M. Vassilev, "Exact solutions to a
   family of complex Ginzburg-Landau equations with cubic-quintic nonlinearity",
   arXiv:2304.07271 (v1), https://arxiv.org/abs/2304.07271v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex Cubic-Quintic Ginzburg-Landau Equation and Differential Constraint Reduction

This module formalizes the family of $(1+1)$-dimensional complex Ginzburg-Landau equations with
cubic-quintic nonlinearity (Section 1), its reduction via traveling-wave chirped-soliton ansätze
to a coupled second-order ODE system (Section 2), and its further reduction via differential
constraints to a single fifth-order-nonlinearity amplitude ODE and cubic sub-equation (Section 3).

## Main declarations

* `Papers.arxiv_2304_07271.IsCCQGLESolution`: pointwise classical solution predicate for the
  complex cubic-quintic Ginzburg-Landau PDE.
* `Papers.arxiv_2304_07271.travelingAnsatz`: traveling-wave chirped-soliton ansatz
  $U(x, t) = \rho(t - v x) \exp(i(\phi(t - v x) - k x))$.
* `Papers.arxiv_2304_07271.IsReducedODESystem`: coupled nonlinear ODE system for $(\rho, \phi)$.
* `Papers.arxiv_2304_07271.IsPhaseConstraint`,
  `Papers.arxiv_2304_07271.IsReducedParameters`,
  `Papers.arxiv_2304_07271.IsReducedAmplitudeODE`,
  `Papers.arxiv_2304_07271.IsCubicConstraint`,
  `Papers.arxiv_2304_07271.IsCubicCompatibilityParams`: differential constraints, reduced
  equations, and quintic polynomial compatibility conditions.
* `Papers.arxiv_2304_07271.phaseFromSqAntideriv`: chirped phase reconstructed from an
  antiderivative of $\rho^2$.
* `Papers.arxiv_2304_07271.isReducedODESystem_of_isCCQGLESolution`,
  `Papers.arxiv_2304_07271.isCCQGLESolution_of_isReducedODESystem`,
  `Papers.arxiv_2304_07271.isCCQGLESolution_travelingAnsatz_iff_isReducedODESystem`,
  `Papers.arxiv_2304_07271.isCCQGLESolution_of_isReducedAmplitudeODE`,
  `Papers.arxiv_2304_07271.isCCQGLESolution_of_isReducedAmplitudeODE_of_sqAntideriv`,
  `Papers.arxiv_2304_07271.secondDeriv_of_isCubicConstraint`,
  `Papers.arxiv_2304_07271.isReducedAmplitudeODE_of_isCubicCompatibilityParams`: exact PDE-to-ODE
  and differential constraint reduction theorems.

## Source correspondence

* `VMVassilev_arXiv_article-2023.tex` (`arXiv:2304.07271v1`):
  - Section 1, Eq. (1): `IsCCQGLESolution`.
  - Section 2, Eqs. (2)–(4): `travelingAnsatz`, `IsReducedODESystem`,
    `isReducedODESystem_of_isCCQGLESolution`, `isCCQGLESolution_of_isReducedODESystem`,
    `isCCQGLESolution_travelingAnsatz_iff_isReducedODESystem`.
  - Section 3, Eqs. (5)–(11): `IsPhaseConstraint`, `IsReducedParameters`,
    `IsReducedAmplitudeODE`, `IsCubicConstraint`, `IsCubicCompatibilityParams`,
    `phaseFromSqAntideriv`, `phaseSecondDeriv_of_isPhaseConstraint`,
    `isPhaseConstraint_phaseFromSqAntideriv`, `isPhaseConstraint_phaseFromSqIntegral`,
    `isReducedODESystem_of_isReducedAmplitudeODE`,
    `isReducedODESystem_of_isReducedAmplitudeODE_of_sqAntideriv`,
    `isCCQGLESolution_of_isReducedAmplitudeODE`,
    `isCCQGLESolution_of_isReducedAmplitudeODE_of_sqAntideriv`,
    `secondDeriv_of_isCubicConstraint`,
    `isReducedAmplitudeODE_of_isCubicCompatibilityParams`.
-/

public section

namespace Papers.arxiv_2304_07271

/-- A function $U : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ is a classical solution to the
complex cubic-quintic Ginzburg-Landau equation with real parameters
$(\tau_R, \alpha, \beta, \gamma, \delta, \varepsilon, \mu, \lambda)$ if $U$ has the required
partial derivatives everywhere on $\mathbb{R}^2$ and satisfies
$$i \frac{\partial U}{\partial x} - \tau_R U \frac{\partial |U|^2}{\partial t}
  + \left(\frac{\alpha}{2} - i\beta\right) \frac{\partial^2 U}{\partial t^2}
  - i\delta U + (\gamma - i\varepsilon)|U|^2 U + (\lambda - i\mu)|U|^4 U = 0.$$ -/
def IsCCQGLESolution (τ_R α β γ δ ε μ lam : ℝ) (U : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ,
    DifferentiableAt ℝ (fun x' ↦ U x' t) x ∧
    DifferentiableAt ℝ (fun t' ↦ U x t') t ∧
    DifferentiableAt ℝ (deriv (fun t' ↦ U x t')) t ∧
    DifferentiableAt ℝ (fun t' : ℝ ↦ (Complex.normSq (U x t') : ℝ)) t ∧
    Complex.I * deriv (fun x' ↦ U x' t) x -
      (τ_R : ℂ) * U x t * ((deriv (fun t' : ℝ ↦ (Complex.normSq (U x t') : ℝ)) t : ℝ) : ℂ) +
      ((α / 2 : ℂ) - Complex.I * (β : ℂ)) * deriv (deriv (fun t' ↦ U x t')) t -
      Complex.I * (δ : ℂ) * U x t +
      ((γ : ℂ) - Complex.I * (ε : ℂ)) * (Complex.normSq (U x t) : ℂ) * U x t +
      ((lam : ℂ) - Complex.I * (μ : ℂ)) * ((Complex.normSq (U x t) : ℂ) ^ 2) * U x t = 0

/-- Definitional unfolding of `IsCCQGLESolution`. -/
theorem isCCQGLESolution_def (τ_R α β γ δ ε μ lam : ℝ) (U : ℝ → ℝ → ℂ) :
    IsCCQGLESolution τ_R α β γ δ ε μ lam U ↔
      ∀ x t : ℝ,
        DifferentiableAt ℝ (fun x' ↦ U x' t) x ∧
        DifferentiableAt ℝ (fun t' ↦ U x t') t ∧
        DifferentiableAt ℝ (deriv (fun t' ↦ U x t')) t ∧
        DifferentiableAt ℝ (fun t' : ℝ ↦ (Complex.normSq (U x t') : ℝ)) t ∧
        Complex.I * deriv (fun x' ↦ U x' t) x -
          (τ_R : ℂ) * U x t * ((deriv (fun t' : ℝ ↦ (Complex.normSq (U x t') : ℝ)) t : ℝ) : ℂ) +
          ((α / 2 : ℂ) - Complex.I * (β : ℂ)) * deriv (deriv (fun t' ↦ U x t')) t -
          Complex.I * (δ : ℂ) * U x t +
          ((γ : ℂ) - Complex.I * (ε : ℂ)) * (Complex.normSq (U x t) : ℂ) * U x t +
          ((lam : ℂ) - Complex.I * (μ : ℂ)) * ((Complex.normSq (U x t) : ℂ) ^ 2) * U x t = 0 :=
  Iff.rfl

/-- Traveling-wave chirped-soliton ansatz
$U(x, t) = \rho(t - v x) \exp(i(\phi(t - v x) - k x))$. -/
@[expose] noncomputable def travelingAnsatz (ρ φ : ℝ → ℝ) (v k : ℝ) (x t : ℝ) : ℂ :=
  (ρ (t - v * x) : ℂ) * Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ))

/-- Definitional unfolding of `travelingAnsatz`. -/
theorem travelingAnsatz_def (ρ φ : ℝ → ℝ) (v k : ℝ) :
    travelingAnsatz ρ φ v k =
      fun x t ↦ (ρ (t - v * x) : ℂ) *
        Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ)) :=
  rfl

@[simp, grind =]
theorem travelingAnsatz_apply (ρ φ : ℝ → ℝ) (v k x t : ℝ) :
    travelingAnsatz ρ φ v k x t =
      (ρ (t - v * x) : ℂ) * Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ)) :=
  rfl

/-- Coupled second-order nonlinear ODE system for the amplitude $\rho(\xi)$ and phase $\phi(\xi)$
obtained by substituting the traveling-wave ansatz into the complex cubic-quintic
Ginzburg-Landau equation (with the second equation stated at points where $\rho(\xi) \neq 0$). -/
def IsReducedODESystem (τ_R α β γ δ ε μ lam v k : ℝ) (ρ φ : ℝ → ℝ) : Prop :=
  ∀ ξ : ℝ,
    DifferentiableAt ℝ ρ ξ ∧
    DifferentiableAt ℝ (deriv ρ) ξ ∧
    DifferentiableAt ℝ φ ξ ∧
    DifferentiableAt ℝ (deriv φ) ξ ∧
    deriv (deriv ρ) ξ -
      4 * deriv ρ ξ * ((α * τ_R * ρ ξ ^ 2 - β * v) / (α ^ 2 + 4 * β ^ 2)) +
      ρ ξ * deriv φ ξ * (2 * α * v - (α ^ 2 + 4 * β ^ 2) * deriv φ ξ) /
        (α ^ 2 + 4 * β ^ 2) +
      2 * (2 * β * δ + α * k) * ρ ξ / (α ^ 2 + 4 * β ^ 2) +
      2 * (α * γ + 2 * β * ε) * ρ ξ ^ 3 / (α ^ 2 + 4 * β ^ 2) +
      2 * (α * lam + 2 * β * μ) * ρ ξ ^ 5 / (α ^ 2 + 4 * β ^ 2) = 0 ∧
    (ρ ξ ≠ 0 →
      deriv (deriv φ) ξ +
        4 * β * v * deriv φ ξ / (α ^ 2 + 4 * β ^ 2) -
        deriv ρ ξ * (8 * β * τ_R * ρ ξ / (α ^ 2 + 4 * β ^ 2) +
          (2 * α * v - 2 * (α ^ 2 + 4 * β ^ 2) * deriv φ ξ) /
            ((α ^ 2 + 4 * β ^ 2) * ρ ξ)) -
        (2 * α * δ - 4 * β * k) / (α ^ 2 + 4 * β ^ 2) -
        (2 * α * ε - 4 * β * γ) * ρ ξ ^ 2 / (α ^ 2 + 4 * β ^ 2) -
        (2 * α * μ - 4 * β * lam) * ρ ξ ^ 4 / (α ^ 2 + 4 * β ^ 2) = 0)

/-- Definitional unfolding of `IsReducedODESystem`. -/
theorem isReducedODESystem_def (τ_R α β γ δ ε μ lam v k : ℝ) (ρ φ : ℝ → ℝ) :
    IsReducedODESystem τ_R α β γ δ ε μ lam v k ρ φ ↔
      ∀ ξ : ℝ,
        DifferentiableAt ℝ ρ ξ ∧
        DifferentiableAt ℝ (deriv ρ) ξ ∧
        DifferentiableAt ℝ φ ξ ∧
        DifferentiableAt ℝ (deriv φ) ξ ∧
        deriv (deriv ρ) ξ -
          4 * deriv ρ ξ * ((α * τ_R * ρ ξ ^ 2 - β * v) / (α ^ 2 + 4 * β ^ 2)) +
          ρ ξ * deriv φ ξ * (2 * α * v - (α ^ 2 + 4 * β ^ 2) * deriv φ ξ) /
            (α ^ 2 + 4 * β ^ 2) +
          2 * (2 * β * δ + α * k) * ρ ξ / (α ^ 2 + 4 * β ^ 2) +
          2 * (α * γ + 2 * β * ε) * ρ ξ ^ 3 / (α ^ 2 + 4 * β ^ 2) +
          2 * (α * lam + 2 * β * μ) * ρ ξ ^ 5 / (α ^ 2 + 4 * β ^ 2) = 0 ∧
        (ρ ξ ≠ 0 →
          deriv (deriv φ) ξ +
            4 * β * v * deriv φ ξ / (α ^ 2 + 4 * β ^ 2) -
            deriv ρ ξ * (8 * β * τ_R * ρ ξ / (α ^ 2 + 4 * β ^ 2) +
              (2 * α * v - 2 * (α ^ 2 + 4 * β ^ 2) * deriv φ ξ) /
                ((α ^ 2 + 4 * β ^ 2) * ρ ξ)) -
            (2 * α * δ - 4 * β * k) / (α ^ 2 + 4 * β ^ 2) -
            (2 * α * ε - 4 * β * γ) * ρ ξ ^ 2 / (α ^ 2 + 4 * β ^ 2) -
            (2 * α * μ - 4 * β * lam) * ρ ξ ^ 4 / (α ^ 2 + 4 * β ^ 2) = 0) :=
  Iff.rfl

/-- First-order differential constraint relating the phase derivative $\phi'$ to $\rho^2$:
$$\phi'(\xi) = \frac{2 \tau_R \beta}{\alpha^2 + 4\beta^2} \rho(\xi)^2
  + \frac{\alpha(\alpha\varepsilon - 2\beta\gamma)}{4\tau_R\beta^2}.$$ -/
def IsPhaseConstraint (τ_R α β γ ε : ℝ) (ρ φ : ℝ → ℝ) : Prop :=
  ∀ ξ : ℝ,
    DifferentiableAt ℝ φ ξ ∧
    deriv φ ξ =
      2 * τ_R * β / (α ^ 2 + 4 * β ^ 2) * ρ ξ ^ 2 +
        α * (α * ε - 2 * β * γ) / (4 * τ_R * β ^ 2)

/-- Definitional unfolding of `IsPhaseConstraint`. -/
theorem isPhaseConstraint_def (τ_R α β γ ε : ℝ) (ρ φ : ℝ → ℝ) :
    IsPhaseConstraint τ_R α β γ ε ρ φ ↔
      ∀ ξ : ℝ,
        DifferentiableAt ℝ φ ξ ∧
        deriv φ ξ =
          2 * τ_R * β / (α ^ 2 + 4 * β ^ 2) * ρ ξ ^ 2 +
            α * (α * ε - 2 * β * γ) / (4 * τ_R * β ^ 2) :=
  Iff.rfl

/-- Compatibility parameter relations eliminating $v$, $k$, and $\mu$ under the phase
differential constraint:
$$v = \frac{(\alpha^2 + 4\beta^2)(\alpha\varepsilon - 2\beta\gamma)}{4\tau_R\beta^2}, \quad
  k = \frac{\alpha\delta}{2\beta}
    - \frac{\alpha(\alpha^2 + 4\beta^2)(\alpha\varepsilon - 2\beta\gamma)^2}{16\tau_R^2\beta^4},
  \quad \mu = \frac{2\beta\lambda}{\alpha}.$$ -/
def IsReducedParameters (τ_R α β γ δ ε μ lam v k : ℝ) : Prop :=
  v = (α ^ 2 + 4 * β ^ 2) * (α * ε - 2 * β * γ) / (4 * τ_R * β ^ 2) ∧
  k = α * δ / (2 * β) -
    α * (α ^ 2 + 4 * β ^ 2) * (α * ε - 2 * β * γ) ^ 2 / (16 * τ_R ^ 2 * β ^ 4) ∧
  μ = 2 * β * lam / α

/-- Definitional unfolding of `IsReducedParameters`. -/
theorem isReducedParameters_def (τ_R α β γ δ ε μ lam v k : ℝ) :
    IsReducedParameters τ_R α β γ δ ε μ lam v k ↔
      v = (α ^ 2 + 4 * β ^ 2) * (α * ε - 2 * β * γ) / (4 * τ_R * β ^ 2) ∧
      k = α * δ / (2 * β) -
        α * (α ^ 2 + 4 * β ^ 2) * (α * ε - 2 * β * γ) ^ 2 / (16 * τ_R ^ 2 * β ^ 4) ∧
      μ = 2 * β * lam / α :=
  Iff.rfl

/-- Reduced second-order ordinary differential equation for $\rho(\xi)$ alone:
$$\rho'' + \left(\frac{\alpha\varepsilon - 2\beta\gamma}{\tau_R\beta}
    - \frac{4\alpha\tau_R}{\alpha^2 + 4\beta^2}\rho^2\right)\rho'
  + \left[\frac{\delta}{\beta}
    - \frac{\alpha^2(\alpha\varepsilon - 2\beta\gamma)^2}{16\tau_R^2\beta^4}\right]\rho
  + \frac{2\alpha\gamma + 4\beta\varepsilon}{\alpha^2 + 4\beta^2}\rho^3
  + \left(\frac{2\lambda}{\alpha} - \frac{4\tau_R^2\beta^2}{(\alpha^2 + 4\beta^2)^2}\right)\rho^5
  = 0.$$ -/
def IsReducedAmplitudeODE (τ_R α β γ δ ε lam : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ ξ : ℝ,
    DifferentiableAt ℝ ρ ξ ∧
    DifferentiableAt ℝ (deriv ρ) ξ ∧
    deriv (deriv ρ) ξ +
      ((α * ε - 2 * β * γ) / (τ_R * β) - 4 * α * τ_R / (α ^ 2 + 4 * β ^ 2) * ρ ξ ^ 2) *
        deriv ρ ξ +
      (δ / β - α ^ 2 * (α * ε - 2 * β * γ) ^ 2 / (16 * τ_R ^ 2 * β ^ 4)) * ρ ξ +
      (2 * α * γ + 4 * β * ε) / (α ^ 2 + 4 * β ^ 2) * ρ ξ ^ 3 +
      (2 * lam / α - 4 * τ_R ^ 2 * β ^ 2 / (α ^ 2 + 4 * β ^ 2) ^ 2) * ρ ξ ^ 5 = 0

/-- Definitional unfolding of `IsReducedAmplitudeODE`. -/
theorem isReducedAmplitudeODE_def (τ_R α β γ δ ε lam : ℝ) (ρ : ℝ → ℝ) :
    IsReducedAmplitudeODE τ_R α β γ δ ε lam ρ ↔
      ∀ ξ : ℝ,
        DifferentiableAt ℝ ρ ξ ∧
        DifferentiableAt ℝ (deriv ρ) ξ ∧
        deriv (deriv ρ) ξ +
          ((α * ε - 2 * β * γ) / (τ_R * β) - 4 * α * τ_R / (α ^ 2 + 4 * β ^ 2) * ρ ξ ^ 2) *
            deriv ρ ξ +
          (δ / β - α ^ 2 * (α * ε - 2 * β * γ) ^ 2 / (16 * τ_R ^ 2 * β ^ 4)) * ρ ξ +
          (2 * α * γ + 4 * β * ε) / (α ^ 2 + 4 * β ^ 2) * ρ ξ ^ 3 +
          (2 * lam / α - 4 * τ_R ^ 2 * β ^ 2 / (α ^ 2 + 4 * β ^ 2) ^ 2) * ρ ξ ^ 5 = 0 :=
  Iff.rfl

/-- First-order cubic differential constraint $\rho'(\xi) = c (a - \rho(\xi))^2 (b - \rho(\xi))$.
-/
def IsCubicConstraint (a b c : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ ξ : ℝ, DifferentiableAt ℝ ρ ξ ∧ deriv ρ ξ = c * (a - ρ ξ) ^ 2 * (b - ρ ξ)

/-- Definitional unfolding of `IsCubicConstraint`. -/
theorem isCubicConstraint_def (a b c : ℝ) (ρ : ℝ → ℝ) :
    IsCubicConstraint a b c ρ ↔
      ∀ ξ : ℝ, DifferentiableAt ℝ ρ ξ ∧ deriv ρ ξ = c * (a - ρ ξ) ^ 2 * (b - ρ ξ) :=
  Iff.rfl

/-! ### Private calculus helpers for the traveling-wave reduction -/

private lemma denom_ne_zero (α : ℝ) {β : ℝ} (hβ : β ≠ 0) : α ^ 2 + 4 * β ^ 2 ≠ 0 := by
  have h1 : 0 ≤ α ^ 2 := sq_nonneg α
  have h2 : 0 < 4 * β ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hβ)
  linarith

private lemma complex_exp_phase_ne_zero (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

private lemma normSq_travelingAnsatz (ρ φ : ℝ → ℝ) (v k x t : ℝ) :
    Complex.normSq (travelingAnsatz ρ φ v k x t) = ρ (t - v * x) ^ 2 := by
  rw [travelingAnsatz_apply, map_mul, Complex.normSq_ofReal]
  have hunit : Complex.normSq
      (Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hunit, mul_one, sq]

private lemma hasDerivAt_travelingAnsatz_x {ρ φ : ℝ → ℝ} (v k x t : ℝ)
    (hρ : DifferentiableAt ℝ ρ (t - v * x))
    (hφ : DifferentiableAt ℝ φ (t - v * x)) :
    HasDerivAt (fun x' ↦ travelingAnsatz ρ φ v k x' t)
      (((-v * deriv ρ (t - v * x) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ)) +
        (ρ (t - v * x) : ℂ) *
          (Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ)) *
            (Complex.I * ((-v * deriv φ (t - v * x) - k : ℝ) : ℂ)))) x := by
  have hξ : HasDerivAt (fun x' ↦ t - v * x') (-v) x := by
    simpa using ((hasDerivAt_id x).const_mul v).const_sub t
  have hρx : HasDerivAt (fun x' ↦ (ρ (t - v * x') : ℂ))
      ((-v * deriv ρ (t - v * x) : ℝ) : ℂ) x := by
    simpa [mul_comm] using ((hρ.hasDerivAt).comp x hξ).ofReal_comp
  have hθ : HasDerivAt (fun x' ↦ ((φ (t - v * x') - k * x' : ℝ) : ℂ))
      ((-v * deriv φ (t - v * x) - k : ℝ) : ℂ) x := by
    simpa [mul_comm] using
      (((hφ.hasDerivAt).comp x hξ).fun_sub ((hasDerivAt_id x).const_mul k)).ofReal_comp
  have hexp : HasDerivAt
      (fun x' ↦ Complex.exp (Complex.I * ((φ (t - v * x') - k * x' : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ)) *
        (Complex.I * ((-v * deriv φ (t - v * x) - k : ℝ) : ℂ))) x :=
    (hθ.const_mul Complex.I).cexp
  simpa [travelingAnsatz_apply] using hρx.fun_mul hexp

private lemma hasDerivAt_travelingAnsatz_t {ρ φ : ℝ → ℝ} (v k x t : ℝ)
    (hρ : DifferentiableAt ℝ ρ (t - v * x))
    (hφ : DifferentiableAt ℝ φ (t - v * x)) :
    HasDerivAt (fun t' ↦ travelingAnsatz ρ φ v k x t')
      (((deriv ρ (t - v * x) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ)) +
        (ρ (t - v * x) : ℂ) *
          (Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ)) *
            (Complex.I * ((deriv φ (t - v * x) : ℝ) : ℂ)))) t := by
  have hξ : HasDerivAt (fun t' ↦ t' - v * x) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (v * x)
  have hρt : HasDerivAt (fun t' ↦ (ρ (t' - v * x) : ℂ))
      ((deriv ρ (t - v * x) : ℝ) : ℂ) t := by
    have h1 := ((hρ.hasDerivAt).comp t hξ).ofReal_comp
    simpa using h1
  have hθ : HasDerivAt (fun t' ↦ ((φ (t' - v * x) - k * x : ℝ) : ℂ))
      ((deriv φ (t - v * x) : ℝ) : ℂ) t := by
    have h1 := (((hφ.hasDerivAt).comp t hξ).sub_const (k * x)).ofReal_comp
    simpa using h1
  have hexp : HasDerivAt
      (fun t' ↦ Complex.exp (Complex.I * ((φ (t' - v * x) - k * x : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ)) *
        (Complex.I * ((deriv φ (t - v * x) : ℝ) : ℂ))) t :=
    (hθ.const_mul Complex.I).cexp
  simpa [travelingAnsatz_apply] using hρt.fun_mul hexp

private lemma deriv_travelingAnsatz_t_eq (ρ φ : ℝ → ℝ) (v k x : ℝ)
    (hρ : ∀ ξ, DifferentiableAt ℝ ρ ξ) (hφ : ∀ ξ, DifferentiableAt ℝ φ ξ) :
    deriv (fun t' ↦ travelingAnsatz ρ φ v k x t') =
      fun t' ↦ (((deriv ρ (t' - v * x) : ℝ) : ℂ) +
        Complex.I * (ρ (t' - v * x) : ℂ) * ((deriv φ (t' - v * x) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((φ (t' - v * x) - k * x : ℝ) : ℂ)) := by
  ext t'
  rw [(hasDerivAt_travelingAnsatz_t v k x t' (hρ _) (hφ _)).deriv]
  ring

private lemma hasDerivAt_deriv_travelingAnsatz_t {ρ φ : ℝ → ℝ} (v k x t : ℝ)
    (hρ : ∀ ξ, DifferentiableAt ℝ ρ ξ)
    (hρ' : DifferentiableAt ℝ (deriv ρ) (t - v * x))
    (hφ : ∀ ξ, DifferentiableAt ℝ φ ξ)
    (hφ' : DifferentiableAt ℝ (deriv φ) (t - v * x)) :
    HasDerivAt (deriv (fun t' ↦ travelingAnsatz ρ φ v k x t'))
      ((((deriv (deriv ρ) (t - v * x) : ℝ) : ℂ) +
          Complex.I * ((deriv ρ (t - v * x) : ℝ) : ℂ) * ((deriv φ (t - v * x) : ℝ) : ℂ) +
          Complex.I * (ρ (t - v * x) : ℂ) * ((deriv (deriv φ) (t - v * x) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ)) +
        (((deriv ρ (t - v * x) : ℝ) : ℂ) +
          Complex.I * (ρ (t - v * x) : ℂ) * ((deriv φ (t - v * x) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ)) *
            (Complex.I * ((deriv φ (t - v * x) : ℝ) : ℂ)))) t := by
  rw [deriv_travelingAnsatz_t_eq ρ φ v k x hρ hφ]
  have hξ : HasDerivAt (fun t' ↦ t' - v * x) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (v * x)
  have h1 : HasDerivAt (fun t' ↦ ((deriv ρ (t' - v * x) : ℝ) : ℂ))
      ((deriv (deriv ρ) (t - v * x) : ℝ) : ℂ) t := by
    simpa using ((hρ'.hasDerivAt).comp t hξ).ofReal_comp
  have h2 : HasDerivAt (fun t' ↦ (ρ (t' - v * x) : ℂ))
      ((deriv ρ (t - v * x) : ℝ) : ℂ) t := by
    simpa using (((hρ _).hasDerivAt).comp t hξ).ofReal_comp
  have h3 : HasDerivAt (fun t' ↦ ((deriv φ (t' - v * x) : ℝ) : ℂ))
      ((deriv (deriv φ) (t - v * x) : ℝ) : ℂ) t := by
    simpa using ((hφ'.hasDerivAt).comp t hξ).ofReal_comp
  have h4 : HasDerivAt (fun t' ↦ ((φ (t' - v * x) - k * x : ℝ) : ℂ))
      ((deriv φ (t - v * x) : ℝ) : ℂ) t := by
    simpa using ((((hφ _).hasDerivAt).comp t hξ).sub_const (k * x)).ofReal_comp
  have hamp : HasDerivAt
      (fun t' ↦ ((deriv ρ (t' - v * x) : ℝ) : ℂ) +
        Complex.I * (ρ (t' - v * x) : ℂ) * ((deriv φ (t' - v * x) : ℝ) : ℂ))
      (((deriv (deriv ρ) (t - v * x) : ℝ) : ℂ) +
        Complex.I * ((deriv ρ (t - v * x) : ℝ) : ℂ) * ((deriv φ (t - v * x) : ℝ) : ℂ) +
        Complex.I * (ρ (t - v * x) : ℂ) * ((deriv (deriv φ) (t - v * x) : ℝ) : ℂ)) t := by
    convert h1.fun_add ((h2.const_mul Complex.I).fun_mul h3) using 1
    ring
  have hexp : HasDerivAt
      (fun t' ↦ Complex.exp (Complex.I * ((φ (t' - v * x) - k * x : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((φ (t - v * x) - k * x : ℝ) : ℂ)) *
        (Complex.I * ((deriv φ (t - v * x) : ℝ) : ℂ))) t :=
    (h4.const_mul Complex.I).cexp
  exact hamp.fun_mul hexp

private lemma hasDerivAt_normSq_travelingAnsatz_t (ρ φ : ℝ → ℝ) (v k x t : ℝ)
    (hρ : DifferentiableAt ℝ ρ (t - v * x)) :
    HasDerivAt (fun t' : ℝ ↦ (Complex.normSq (travelingAnsatz ρ φ v k x t') : ℝ))
      (2 * ρ (t - v * x) * deriv ρ (t - v * x)) t := by
  have heq : (fun t' : ℝ ↦ (Complex.normSq (travelingAnsatz ρ φ v k x t') : ℝ)) =
      fun t' ↦ ρ (t' - v * x) ^ 2 := by
    ext t'
    exact normSq_travelingAnsatz ρ φ v k x t'
  rw [heq]
  have hξ : HasDerivAt (fun t' ↦ t' - v * x) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (v * x)
  have h1 : HasDerivAt (fun t' ↦ ρ (t' - v * x) ^ 2)
      (2 * ρ (t - v * x) ^ (2 - 1) * (deriv ρ (t - v * x) * 1)) t :=
    ((hρ.hasDerivAt).comp t hξ).pow 2
  convert h1 using 1
  ring

private noncomputable def pdeRealPart (τ_R α β γ lam v k r rp rpp pp ppp : ℝ) : ℝ :=
  r * (v * pp + k) - τ_R * r * (2 * r * rp) +
    (α / 2) * (rpp - r * pp ^ 2) + β * (2 * rp * pp + r * ppp) +
    γ * r ^ 3 + lam * r ^ 5

private noncomputable def pdeImagPart (α β δ ε μ v r rp rpp pp ppp : ℝ) : ℝ :=
  -v * rp + (α / 2) * (2 * rp * pp + r * ppp) - β * (rpp - r * pp ^ 2) -
    δ * r - ε * r ^ 3 - μ * r ^ 5

private noncomputable def odeEq1 (τ_R α β γ δ ε μ lam v k r rp rpp pp : ℝ) : ℝ :=
  rpp - 4 * rp * ((α * τ_R * r ^ 2 - β * v) / (α ^ 2 + 4 * β ^ 2)) +
    r * pp * (2 * α * v - (α ^ 2 + 4 * β ^ 2) * pp) / (α ^ 2 + 4 * β ^ 2) +
    2 * (2 * β * δ + α * k) * r / (α ^ 2 + 4 * β ^ 2) +
    2 * (α * γ + 2 * β * ε) * r ^ 3 / (α ^ 2 + 4 * β ^ 2) +
    2 * (α * lam + 2 * β * μ) * r ^ 5 / (α ^ 2 + 4 * β ^ 2)

private noncomputable def odeEq2TimesR (τ_R α β γ δ ε μ lam v k r rp pp ppp : ℝ) : ℝ :=
  r * ppp + 4 * β * v * r * pp / (α ^ 2 + 4 * β ^ 2) -
    rp * (8 * β * τ_R * r ^ 2 / (α ^ 2 + 4 * β ^ 2) +
      (2 * α * v - 2 * (α ^ 2 + 4 * β ^ 2) * pp) / (α ^ 2 + 4 * β ^ 2)) -
    (2 * α * δ - 4 * β * k) * r / (α ^ 2 + 4 * β ^ 2) -
    (2 * α * ε - 4 * β * γ) * r ^ 3 / (α ^ 2 + 4 * β ^ 2) -
    (2 * α * μ - 4 * β * lam) * r ^ 5 / (α ^ 2 + 4 * β ^ 2)

private lemma pde_residual_factor (τ_R α β γ δ ε μ lam v k : ℝ) {ρ φ : ℝ → ℝ}
    (hρ : ∀ ξ, DifferentiableAt ℝ ρ ξ)
    (hρ' : ∀ ξ, DifferentiableAt ℝ (deriv ρ) ξ)
    (hφ : ∀ ξ, DifferentiableAt ℝ φ ξ)
    (hφ' : ∀ ξ, DifferentiableAt ℝ (deriv φ) ξ) (x t : ℝ) :
    let ξ := t - v * x
    let E := Complex.exp (Complex.I * ((φ ξ - k * x : ℝ) : ℂ))
    Complex.I * deriv (fun x' ↦ travelingAnsatz ρ φ v k x' t) x -
      (τ_R : ℂ) * travelingAnsatz ρ φ v k x t *
        ((deriv (fun t' : ℝ ↦ (Complex.normSq (travelingAnsatz ρ φ v k x t') : ℝ)) t : ℝ) : ℂ) +
      ((α / 2 : ℂ) - Complex.I * (β : ℂ)) *
        deriv (deriv (fun t' ↦ travelingAnsatz ρ φ v k x t')) t -
      Complex.I * (δ : ℂ) * travelingAnsatz ρ φ v k x t +
      ((γ : ℂ) - Complex.I * (ε : ℂ)) *
        (Complex.normSq (travelingAnsatz ρ φ v k x t) : ℂ) * travelingAnsatz ρ φ v k x t +
      ((lam : ℂ) - Complex.I * (μ : ℂ)) *
        ((Complex.normSq (travelingAnsatz ρ φ v k x t) : ℂ) ^ 2) *
        travelingAnsatz ρ φ v k x t =
    ((pdeRealPart τ_R α β γ lam v k (ρ ξ) (deriv ρ ξ) (deriv (deriv ρ) ξ)
        (deriv φ ξ) (deriv (deriv φ) ξ) : ℝ) +
      Complex.I * (pdeImagPart α β δ ε μ v (ρ ξ) (deriv ρ ξ) (deriv (deriv ρ) ξ)
        (deriv φ ξ) (deriv (deriv φ) ξ) : ℝ)) * E := by
  intro ξ E
  rw [(hasDerivAt_travelingAnsatz_x v k x t (hρ ξ) (hφ ξ)).deriv]
  rw [(hasDerivAt_deriv_travelingAnsatz_t v k x t hρ (hρ' ξ) hφ (hφ' ξ)).deriv]
  rw [(hasDerivAt_normSq_travelingAnsatz_t ρ φ v k x t (hρ ξ)).deriv]
  rw [normSq_travelingAnsatz, travelingAnsatz_apply]
  dsimp only [pdeRealPart, pdeImagPart, ξ, E]
  push_cast
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

private lemma pdeParts_eq_zero_iff {τ_R α β γ δ ε μ lam v k r rp rpp pp ppp : ℝ}
    (hD : α ^ 2 + 4 * β ^ 2 ≠ 0) :
    (pdeRealPart τ_R α β γ lam v k r rp rpp pp ppp = 0 ∧
      pdeImagPart α β δ ε μ v r rp rpp pp ppp = 0) ↔
    (odeEq1 τ_R α β γ δ ε μ lam v k r rp rpp pp = 0 ∧
      odeEq2TimesR τ_R α β γ δ ε μ lam v k r rp pp ppp = 0) := by
  have hD' : α ^ 2 + β ^ 2 * 4 ≠ 0 := by
    intro h
    apply hD
    linear_combination h
  constructor
  · rintro ⟨hRe, hIm⟩
    have h1 : odeEq1 τ_R α β γ δ ε μ lam v k r rp rpp pp =
        (2 * α * pdeRealPart τ_R α β γ lam v k r rp rpp pp ppp -
          4 * β * pdeImagPart α β δ ε μ v r rp rpp pp ppp) /
          (α ^ 2 + 4 * β ^ 2) := by
      dsimp only [odeEq1, pdeRealPart, pdeImagPart]
      field_simp [hD, hD']
      ring
    have h2 : odeEq2TimesR τ_R α β γ δ ε μ lam v k r rp pp ppp =
        (4 * β * pdeRealPart τ_R α β γ lam v k r rp rpp pp ppp +
          2 * α * pdeImagPart α β δ ε μ v r rp rpp pp ppp) /
          (α ^ 2 + 4 * β ^ 2) := by
      dsimp only [odeEq2TimesR, pdeRealPart, pdeImagPart]
      field_simp [hD, hD']
      ring
    rw [h1, h2, hRe, hIm]
    simp
  · rintro ⟨h1, h2⟩
    have hRe : pdeRealPart τ_R α β γ lam v k r rp rpp pp ppp =
        (α / 2) * odeEq1 τ_R α β γ δ ε μ lam v k r rp rpp pp +
          β * odeEq2TimesR τ_R α β γ δ ε μ lam v k r rp pp ppp := by
      dsimp only [odeEq1, odeEq2TimesR, pdeRealPart]
      field_simp [hD, hD']
      ring
    have hIm : pdeImagPart α β δ ε μ v r rp rpp pp ppp =
        -β * odeEq1 τ_R α β γ δ ε μ lam v k r rp rpp pp +
          (α / 2) * odeEq2TimesR τ_R α β γ δ ε μ lam v k r rp pp ppp := by
      dsimp only [odeEq1, odeEq2TimesR, pdeImagPart]
      field_simp [hD, hD']
      ring
    rw [hRe, hIm, h1, h2]
    ring_nf
    exact ⟨trivial, trivial⟩

/-! ### Section 2: Reduction to Ordinary Differential Equations -/

/-- **Section 2 (Forward Reduction)**: If $U(x, t) = \rho(t - v x)\exp(i(\phi(t - v x) - k x))$
solves the cubic-quintic complex Ginzburg-Landau equation with $\beta \neq 0$ and twice
differentiable $(\rho, \phi)$, then $(\rho, \phi)$ satisfies the coupled ODE system. -/
theorem isReducedODESystem_of_isCCQGLESolution {τ_R α β γ δ ε μ lam v k : ℝ}
    (hβ : β ≠ 0) {ρ φ : ℝ → ℝ}
    (hρ : ∀ ξ, DifferentiableAt ℝ ρ ξ)
    (hρ' : ∀ ξ, DifferentiableAt ℝ (deriv ρ) ξ)
    (hφ : ∀ ξ, DifferentiableAt ℝ φ ξ)
    (hφ' : ∀ ξ, DifferentiableAt ℝ (deriv φ) ξ)
    (hU : IsCCQGLESolution τ_R α β γ δ ε μ lam (travelingAnsatz ρ φ v k)) :
    IsReducedODESystem τ_R α β γ δ ε μ lam v k ρ φ := by
  intro ξ
  refine ⟨hρ ξ, hρ' ξ, hφ ξ, hφ' ξ, ?_⟩
  obtain ⟨_, _, _, _, hpde⟩ := hU 0 ξ
  have hfac := pde_residual_factor τ_R α β γ δ ε μ lam v k hρ hρ' hφ hφ' 0 ξ
  simp only [mul_zero, sub_zero] at hpde hfac
  rw [hfac] at hpde
  have hE : Complex.exp (Complex.I * ((φ ξ : ℝ) : ℂ)) ≠ 0 := complex_exp_phase_ne_zero (φ ξ)
  have hzero : ((pdeRealPart τ_R α β γ lam v k (ρ ξ) (deriv ρ ξ) (deriv (deriv ρ) ξ)
      (deriv φ ξ) (deriv (deriv φ) ξ) : ℝ) : ℂ) +
      Complex.I * ((pdeImagPart α β δ ε μ v (ρ ξ) (deriv ρ ξ) (deriv (deriv ρ) ξ)
        (deriv φ ξ) (deriv (deriv φ) ξ) : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hpde).resolve_right hE
  have hRe : pdeRealPart τ_R α β γ lam v k (ρ ξ) (deriv ρ ξ) (deriv (deriv ρ) ξ)
      (deriv φ ξ) (deriv (deriv φ) ξ) = 0 := by
    have := congrArg Complex.re hzero
    simpa using this
  have hIm : pdeImagPart α β δ ε μ v (ρ ξ) (deriv ρ ξ) (deriv (deriv ρ) ξ)
      (deriv φ ξ) (deriv (deriv φ) ξ) = 0 := by
    have := congrArg Complex.im hzero
    simpa using this
  obtain ⟨h1, h2⟩ := (pdeParts_eq_zero_iff (denom_ne_zero α hβ)).mp ⟨hRe, hIm⟩
  refine ⟨h1, fun hr ↦ ?_⟩
  have hdiv : odeEq2TimesR τ_R α β γ δ ε μ lam v k (ρ ξ) (deriv ρ ξ)
      (deriv φ ξ) (deriv (deriv φ) ξ) / ρ ξ = 0 := by
    rw [h2, zero_div]
  convert hdiv using 1
  dsimp only [odeEq2TimesR]
  field_simp [hr, denom_ne_zero α hβ]

/-- **Section 2 (Backward Reconstruction)**: If $(\rho, \phi)$ solves the coupled ODE system with
$\beta \neq 0$ and nonvanishing $\rho$, then $U(x, t) = \rho(t - v x)\exp(i(\phi(t - v x) - k x))$
solves the cubic-quintic complex Ginzburg-Landau equation everywhere on $\mathbb{R}^2$. -/
theorem isCCQGLESolution_of_isReducedODESystem {τ_R α β γ δ ε μ lam v k : ℝ}
    (hβ : β ≠ 0) {ρ φ : ℝ → ℝ} (hρne : ∀ ξ, ρ ξ ≠ 0)
    (hode : IsReducedODESystem τ_R α β γ δ ε μ lam v k ρ φ) :
    IsCCQGLESolution τ_R α β γ δ ε μ lam (travelingAnsatz ρ φ v k) := by
  have hρ : ∀ ξ, DifferentiableAt ℝ ρ ξ := fun ξ ↦ (hode ξ).1
  have hρ' : ∀ ξ, DifferentiableAt ℝ (deriv ρ) ξ := fun ξ ↦ (hode ξ).2.1
  have hφ : ∀ ξ, DifferentiableAt ℝ φ ξ := fun ξ ↦ (hode ξ).2.2.1
  have hφ' : ∀ ξ, DifferentiableAt ℝ (deriv φ) ξ := fun ξ ↦ (hode ξ).2.2.2.1
  intro x t
  let ξ := t - v * x
  refine ⟨(hasDerivAt_travelingAnsatz_x v k x t (hρ ξ) (hφ ξ)).differentiableAt,
    (hasDerivAt_travelingAnsatz_t v k x t (hρ ξ) (hφ ξ)).differentiableAt,
    (hasDerivAt_deriv_travelingAnsatz_t v k x t hρ (hρ' ξ) hφ (hφ' ξ)).differentiableAt,
    (hasDerivAt_normSq_travelingAnsatz_t ρ φ v k x t (hρ ξ)).differentiableAt, ?_⟩
  rw [pde_residual_factor τ_R α β γ δ ε μ lam v k hρ hρ' hφ hφ' x t]
  obtain ⟨_, _, _, _, h1, h2⟩ := hode ξ
  have h2r : odeEq2TimesR τ_R α β γ δ ε μ lam v k (ρ ξ) (deriv ρ ξ)
      (deriv φ ξ) (deriv (deriv φ) ξ) = 0 := by
    have h2' := h2 (hρne ξ)
    have hmul : ρ ξ * (deriv (deriv φ) ξ +
        4 * β * v * deriv φ ξ / (α ^ 2 + 4 * β ^ 2) -
        deriv ρ ξ * (8 * β * τ_R * ρ ξ / (α ^ 2 + 4 * β ^ 2) +
          (2 * α * v - 2 * (α ^ 2 + 4 * β ^ 2) * deriv φ ξ) /
            ((α ^ 2 + 4 * β ^ 2) * ρ ξ)) -
        (2 * α * δ - 4 * β * k) / (α ^ 2 + 4 * β ^ 2) -
        (2 * α * ε - 4 * β * γ) * ρ ξ ^ 2 / (α ^ 2 + 4 * β ^ 2) -
        (2 * α * μ - 4 * β * lam) * ρ ξ ^ 4 / (α ^ 2 + 4 * β ^ 2)) = 0 := by
      rw [h2', mul_zero]
    convert hmul using 1
    dsimp only [odeEq2TimesR]
    field_simp [hρne ξ, denom_ne_zero α hβ]
  obtain ⟨hRe, hIm⟩ := (pdeParts_eq_zero_iff (denom_ne_zero α hβ)).mpr ⟨h1, h2r⟩
  rw [hRe, hIm]
  simp

/-- **Section 2 (Traveling-Wave Equivalence)**: For $\beta \neq 0$ and twice differentiable
$(\rho, \phi)$ with nonvanishing $\rho$, the traveling-wave ansatz solves the cubic-quintic
complex Ginzburg-Landau equation if and only if $(\rho, \phi)$ solves the coupled ODE system. -/
theorem isCCQGLESolution_travelingAnsatz_iff_isReducedODESystem
    {τ_R α β γ δ ε μ lam v k : ℝ} (hβ : β ≠ 0) {ρ φ : ℝ → ℝ}
    (hρ : ∀ ξ, DifferentiableAt ℝ ρ ξ)
    (hρ' : ∀ ξ, DifferentiableAt ℝ (deriv ρ) ξ)
    (hφ : ∀ ξ, DifferentiableAt ℝ φ ξ)
    (hφ' : ∀ ξ, DifferentiableAt ℝ (deriv φ) ξ)
    (hρne : ∀ ξ, ρ ξ ≠ 0) :
    IsCCQGLESolution τ_R α β γ δ ε μ lam (travelingAnsatz ρ φ v k) ↔
      IsReducedODESystem τ_R α β γ δ ε μ lam v k ρ φ :=
  ⟨isReducedODESystem_of_isCCQGLESolution hβ hρ hρ' hφ hφ',
   isCCQGLESolution_of_isReducedODESystem hβ hρne⟩

/-! ### Section 3: Differential Constraints -/

/-- **Section 3 (Differential Consequence of the Phase Constraint)**: Differentiating
$\phi'(\xi) = \frac{2\tau_R\beta}{\alpha^2+4\beta^2}\rho(\xi)^2
  + \frac{\alpha(\alpha\varepsilon - 2\beta\gamma)}{4\tau_R\beta^2}$
yields $\phi''(\xi) = \frac{4\tau_R\beta}{\alpha^2 + 4\beta^2}\rho(\xi)\rho'(\xi)$. -/
theorem phaseSecondDeriv_of_isPhaseConstraint {τ_R α β γ ε : ℝ} {ρ φ : ℝ → ℝ}
    (hρ : ∀ ξ, DifferentiableAt ℝ ρ ξ)
    (hdc : IsPhaseConstraint τ_R α β γ ε ρ φ) (ξ : ℝ) :
    DifferentiableAt ℝ (deriv φ) ξ ∧
    deriv (deriv φ) ξ = 4 * τ_R * β / (α ^ 2 + 4 * β ^ 2) * ρ ξ * deriv ρ ξ := by
  have heq : deriv φ = fun η ↦
      2 * τ_R * β / (α ^ 2 + 4 * β ^ 2) * ρ η ^ 2 +
        α * (α * ε - 2 * β * γ) / (4 * τ_R * β ^ 2) := by
    ext η
    exact (hdc η).2
  rw [heq]
  have h1 : HasDerivAt
      (fun η ↦ 2 * τ_R * β / (α ^ 2 + 4 * β ^ 2) * ρ η ^ 2 +
        α * (α * ε - 2 * β * γ) / (4 * τ_R * β ^ 2))
      (2 * τ_R * β / (α ^ 2 + 4 * β ^ 2) * (2 * ρ ξ ^ (2 - 1) * deriv ρ ξ)) ξ :=
    (((hρ ξ).hasDerivAt.pow 2).const_mul _).add_const _
  refine ⟨h1.differentiableAt, ?_⟩
  rw [h1.deriv]
  ring

/-- Chirped phase reconstructed from an antiderivative $I(\xi)$ of $\rho(\xi)^2$:
$$\phi(\xi) = \frac{2\tau_R\beta}{\alpha^2 + 4\beta^2} I(\xi)
  + \frac{\alpha(\alpha\varepsilon - 2\beta\gamma)}{4\tau_R\beta^2}\xi + \phi_0.$$ -/
@[expose] noncomputable def phaseFromSqAntideriv (τ_R α β γ ε φ₀ : ℝ)
    (I : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  2 * τ_R * β / (α ^ 2 + 4 * β ^ 2) * I ξ +
    α * (α * ε - 2 * β * γ) / (4 * τ_R * β ^ 2) * ξ + φ₀

/-- Definitional unfolding of `phaseFromSqAntideriv`. -/
theorem phaseFromSqAntideriv_def (τ_R α β γ ε φ₀ : ℝ) (I : ℝ → ℝ) :
    phaseFromSqAntideriv τ_R α β γ ε φ₀ I =
      fun ξ ↦ 2 * τ_R * β / (α ^ 2 + 4 * β ^ 2) * I ξ +
        α * (α * ε - 2 * β * γ) / (4 * τ_R * β ^ 2) * ξ + φ₀ :=
  rfl

@[simp, grind =]
theorem phaseFromSqAntideriv_apply (τ_R α β γ ε φ₀ : ℝ) (I : ℝ → ℝ) (ξ : ℝ) :
    phaseFromSqAntideriv τ_R α β γ ε φ₀ I ξ =
      2 * τ_R * β / (α ^ 2 + 4 * β ^ 2) * I ξ +
        α * (α * ε - 2 * β * γ) / (4 * τ_R * β ^ 2) * ξ + φ₀ :=
  rfl

/-- **Section 3 (Phase Constraint from Antiderivative)**: If $I'(\xi) = \rho(\xi)^2$ everywhere,
then `phaseFromSqAntideriv` satisfies the first-order phase differential constraint. -/
theorem isPhaseConstraint_phaseFromSqAntideriv {τ_R α β γ ε φ₀ : ℝ} {ρ I : ℝ → ℝ}
    (hI : ∀ ξ : ℝ, HasDerivAt I (ρ ξ ^ 2) ξ) :
    IsPhaseConstraint τ_R α β γ ε ρ (phaseFromSqAntideriv τ_R α β γ ε φ₀ I) := by
  intro ξ
  have h1 : HasDerivAt (phaseFromSqAntideriv τ_R α β γ ε φ₀ I)
      (2 * τ_R * β / (α ^ 2 + 4 * β ^ 2) * ρ ξ ^ 2 +
        α * (α * ε - 2 * β * γ) / (4 * τ_R * β ^ 2) * 1) ξ := by
    unfold phaseFromSqAntideriv
    exact (((hI ξ).const_mul _).fun_add ((hasDerivAt_id ξ).const_mul _)).add_const φ₀
  refine ⟨h1.differentiableAt, ?_⟩
  rw [h1.deriv]
  ring

/-- **Section 3 (Phase Constraint from Definite Integral)**: For any everywhere differentiable
amplitude $\rho$, using $I(\xi) = \int_0^\xi \rho(\eta)^2\,d\eta$ in `phaseFromSqAntideriv`
satisfies the first-order phase differential constraint. -/
theorem isPhaseConstraint_phaseFromSqIntegral {τ_R α β γ ε φ₀ : ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ ξ, DifferentiableAt ℝ ρ ξ) :
    IsPhaseConstraint τ_R α β γ ε ρ
      (phaseFromSqAntideriv τ_R α β γ ε φ₀ (fun ξ ↦ ∫ η in (0 : ℝ)..ξ, ρ η ^ 2)) := by
  have hcont : Continuous (fun η ↦ ρ η ^ 2) :=
    continuous_iff_continuousAt.mpr fun η ↦ (hρ η).continuousAt.pow 2
  refine isPhaseConstraint_phaseFromSqAntideriv fun ξ ↦ ?_
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 ξ)
    (hcont.stronglyMeasurableAtFilter _ _)
    hcont.continuousAt

/-- **Section 3 (Reduction to Single Amplitude ODE)**: Under the phase differential constraint
and parameter relations, any solution $\rho$ of the reduced amplitude ODE yields a solution
$(\rho, \phi)$ of the coupled ODE system. -/
theorem isReducedODESystem_of_isReducedAmplitudeODE {τ_R α β γ δ ε μ lam v k : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {ρ φ : ℝ → ℝ}
    (hdc : IsPhaseConstraint τ_R α β γ ε ρ φ)
    (hpar : IsReducedParameters τ_R α β γ δ ε μ lam v k)
    (hode : IsReducedAmplitudeODE τ_R α β γ δ ε lam ρ) :
    IsReducedODESystem τ_R α β γ δ ε μ lam v k ρ φ := by
  have hD := denom_ne_zero α hβ
  obtain ⟨hv, hk, hμ⟩ := hpar
  intro ξ
  obtain ⟨hρξ, hρ'ξ, heq8⟩ := hode ξ
  obtain ⟨hφξ, hφ'eq⟩ := hdc ξ
  obtain ⟨hφ'ξ, hφ''eq⟩ := phaseSecondDeriv_of_isPhaseConstraint (fun η ↦ (hode η).1) hdc ξ
  refine ⟨hρξ, hρ'ξ, hφξ, hφ'ξ, ?_, fun hr ↦ ?_⟩
  · have hdiff : odeEq1 τ_R α β γ δ ε μ lam v k (ρ ξ) (deriv ρ ξ) (deriv (deriv ρ) ξ) (deriv φ ξ) -
        (deriv (deriv ρ) ξ +
          ((α * ε - 2 * β * γ) / (τ_R * β) - 4 * α * τ_R / (α ^ 2 + 4 * β ^ 2) * ρ ξ ^ 2) *
            deriv ρ ξ +
          (δ / β - α ^ 2 * (α * ε - 2 * β * γ) ^ 2 / (16 * τ_R ^ 2 * β ^ 4)) * ρ ξ +
          (2 * α * γ + 4 * β * ε) / (α ^ 2 + 4 * β ^ 2) * ρ ξ ^ 3 +
          (2 * lam / α - 4 * τ_R ^ 2 * β ^ 2 / (α ^ 2 + 4 * β ^ 2) ^ 2) * ρ ξ ^ 5) = 0 := by
      dsimp only [odeEq1]
      rw [hφ'eq, hv, hk, hμ]
      field_simp [hτ, hα, hβ, hD]
      ring
    dsimp only [odeEq1] at hdiff
    linarith [heq8, hdiff]
  · have hmul : ρ ξ * (deriv (deriv φ) ξ +
        4 * β * v * deriv φ ξ / (α ^ 2 + 4 * β ^ 2) -
        deriv ρ ξ * (8 * β * τ_R * ρ ξ / (α ^ 2 + 4 * β ^ 2) +
          (2 * α * v - 2 * (α ^ 2 + 4 * β ^ 2) * deriv φ ξ) /
            ((α ^ 2 + 4 * β ^ 2) * ρ ξ)) -
        (2 * α * δ - 4 * β * k) / (α ^ 2 + 4 * β ^ 2) -
        (2 * α * ε - 4 * β * γ) * ρ ξ ^ 2 / (α ^ 2 + 4 * β ^ 2) -
        (2 * α * μ - 4 * β * lam) * ρ ξ ^ 4 / (α ^ 2 + 4 * β ^ 2)) = 0 := by
      rw [hφ''eq, hφ'eq, hv, hk, hμ]
      field_simp [hτ, hα, hβ, hr, hD]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left hr

/-- **Section 3 (Coupled ODE Solution from Antiderivative)**: Combining a solution $\rho$ of
the reduced amplitude ODE, the parameter relations, and an antiderivative $I$ of $\rho^2$
yields a solution $(\rho, \phi)$ of the coupled ODE system. -/
theorem isReducedODESystem_of_isReducedAmplitudeODE_of_sqAntideriv
    {τ_R α β γ δ ε μ lam v k φ₀ : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {ρ I : ℝ → ℝ}
    (hI : ∀ ξ : ℝ, HasDerivAt I (ρ ξ ^ 2) ξ)
    (hpar : IsReducedParameters τ_R α β γ δ ε μ lam v k)
    (hode : IsReducedAmplitudeODE τ_R α β γ δ ε lam ρ) :
    IsReducedODESystem τ_R α β γ δ ε μ lam v k ρ
      (phaseFromSqAntideriv τ_R α β γ ε φ₀ I) :=
  isReducedODESystem_of_isReducedAmplitudeODE hτ hα hβ
    (isPhaseConstraint_phaseFromSqAntideriv hI) hpar hode

/-- **Section 3 (Global PDE Solution Theorem)**: Under the phase differential constraint and
parameter relations, any solution $\rho$ of the reduced amplitude ODE produces a global
classical solution $U(x, t) = \rho(t - v x)\exp(i(\phi(t - v x) - k x))$ to the cubic-quintic
complex Ginzburg-Landau equation on all of $\mathbb{R}^2$ (including at any zeros of $\rho$). -/
theorem isCCQGLESolution_of_isReducedAmplitudeODE {τ_R α β γ δ ε μ lam v k : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {ρ φ : ℝ → ℝ}
    (hdc : IsPhaseConstraint τ_R α β γ ε ρ φ)
    (hpar : IsReducedParameters τ_R α β γ δ ε μ lam v k)
    (hode : IsReducedAmplitudeODE τ_R α β γ δ ε lam ρ) :
    IsCCQGLESolution τ_R α β γ δ ε μ lam (travelingAnsatz ρ φ v k) := by
  have hD := denom_ne_zero α hβ
  obtain ⟨hv, hk, hμ⟩ := hpar
  have hρ : ∀ ξ, DifferentiableAt ℝ ρ ξ := fun ξ ↦ (hode ξ).1
  have hρ' : ∀ ξ, DifferentiableAt ℝ (deriv ρ) ξ := fun ξ ↦ (hode ξ).2.1
  have hφ : ∀ ξ, DifferentiableAt ℝ φ ξ := fun ξ ↦ (hdc ξ).1
  have hφ' : ∀ ξ, DifferentiableAt ℝ (deriv φ) ξ :=
    fun ξ ↦ (phaseSecondDeriv_of_isPhaseConstraint hρ hdc ξ).1
  intro x t
  let ξ := t - v * x
  refine ⟨(hasDerivAt_travelingAnsatz_x v k x t (hρ ξ) (hφ ξ)).differentiableAt,
    (hasDerivAt_travelingAnsatz_t v k x t (hρ ξ) (hφ ξ)).differentiableAt,
    (hasDerivAt_deriv_travelingAnsatz_t v k x t hρ (hρ' ξ) hφ (hφ' ξ)).differentiableAt,
    (hasDerivAt_normSq_travelingAnsatz_t ρ φ v k x t (hρ ξ)).differentiableAt, ?_⟩
  rw [pde_residual_factor τ_R α β γ δ ε μ lam v k hρ hρ' hφ hφ' x t]
  obtain ⟨_, _, heq8⟩ := hode ξ
  have hφ'eq := (hdc ξ).2
  have hφ''eq := (phaseSecondDeriv_of_isPhaseConstraint hρ hdc ξ).2
  have h1 : odeEq1 τ_R α β γ δ ε μ lam v k (ρ ξ) (deriv ρ ξ)
      (deriv (deriv ρ) ξ) (deriv φ ξ) = 0 := by
    have hdiff : odeEq1 τ_R α β γ δ ε μ lam v k (ρ ξ) (deriv ρ ξ)
        (deriv (deriv ρ) ξ) (deriv φ ξ) -
        (deriv (deriv ρ) ξ +
          ((α * ε - 2 * β * γ) / (τ_R * β) - 4 * α * τ_R / (α ^ 2 + 4 * β ^ 2) * ρ ξ ^ 2) *
            deriv ρ ξ +
          (δ / β - α ^ 2 * (α * ε - 2 * β * γ) ^ 2 / (16 * τ_R ^ 2 * β ^ 4)) * ρ ξ +
          (2 * α * γ + 4 * β * ε) / (α ^ 2 + 4 * β ^ 2) * ρ ξ ^ 3 +
          (2 * lam / α - 4 * τ_R ^ 2 * β ^ 2 / (α ^ 2 + 4 * β ^ 2) ^ 2) * ρ ξ ^ 5) = 0 := by
      dsimp only [odeEq1]
      rw [hφ'eq, hv, hk, hμ]
      field_simp [hτ, hα, hβ, hD]
      ring
    dsimp only [odeEq1] at hdiff ⊢
    linarith [heq8, hdiff]
  have h2r : odeEq2TimesR τ_R α β γ δ ε μ lam v k (ρ ξ) (deriv ρ ξ)
      (deriv φ ξ) (deriv (deriv φ) ξ) = 0 := by
    dsimp only [odeEq2TimesR]
    rw [hφ''eq, hφ'eq, hv, hk, hμ]
    field_simp [hτ, hα, hβ, hD]
    ring
  obtain ⟨hRe, hIm⟩ := (pdeParts_eq_zero_iff hD).mpr ⟨h1, h2r⟩
  rw [hRe, hIm]
  simp

/-- **Section 3 (Global PDE Solution from Antiderivative)**: Combining a solution $\rho$ of
the reduced amplitude ODE, the parameter relations, and an antiderivative $I$ of $\rho^2$
yields a global classical solution to the cubic-quintic complex Ginzburg-Landau equation. -/
theorem isCCQGLESolution_of_isReducedAmplitudeODE_of_sqAntideriv
    {τ_R α β γ δ ε μ lam v k φ₀ : ℝ}
    (hτ : τ_R ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) {ρ I : ℝ → ℝ}
    (hI : ∀ ξ : ℝ, HasDerivAt I (ρ ξ ^ 2) ξ)
    (hpar : IsReducedParameters τ_R α β γ δ ε μ lam v k)
    (hode : IsReducedAmplitudeODE τ_R α β γ δ ε lam ρ) :
    IsCCQGLESolution τ_R α β γ δ ε μ lam
      (travelingAnsatz ρ (phaseFromSqAntideriv τ_R α β γ ε φ₀ I) v k) :=
  isCCQGLESolution_of_isReducedAmplitudeODE hτ hα hβ
    (isPhaseConstraint_phaseFromSqAntideriv hI) hpar hode

/-- **Section 3 (Differential Consequence of the Cubic Constraint)**: Differentiating
$\rho'(\xi) = c(a - \rho(\xi))^2(b - \rho(\xi))$ gives
$$\rho''(\xi) = -3 c^2 (a - \rho(\xi))^3 (b - \rho(\xi))
  \left(\frac{a + 2b}{3} - \rho(\xi)\right).$$ -/
theorem secondDeriv_of_isCubicConstraint {a b c : ℝ} {ρ : ℝ → ℝ}
    (hcub : IsCubicConstraint a b c ρ) (ξ : ℝ) :
    DifferentiableAt ℝ (deriv ρ) ξ ∧
    deriv (deriv ρ) ξ =
      -3 * c ^ 2 * (a - ρ ξ) ^ 3 * (b - ρ ξ) * ((a + 2 * b) / 3 - ρ ξ) := by
  have heq : deriv ρ = fun η ↦ c * (a - ρ η) ^ 2 * (b - ρ η) := by
    ext η
    exact (hcub η).2
  rw [heq]
  have hρ := (hcub ξ).1.hasDerivAt
  have ha : HasDerivAt (fun η ↦ a - ρ η) (-deriv ρ ξ) ξ := by
    simpa using hρ.const_sub a
  have hb : HasDerivAt (fun η ↦ b - ρ η) (-deriv ρ ξ) ξ := by
    simpa using hρ.const_sub b
  have ha2 : HasDerivAt (fun η ↦ (a - ρ η) ^ 2) (2 * (a - ρ ξ) ^ (2 - 1) * (-deriv ρ ξ)) ξ :=
    ha.pow 2
  have hprod : HasDerivAt (fun η ↦ c * (a - ρ η) ^ 2 * (b - ρ η))
      (c * (2 * (a - ρ ξ) ^ (2 - 1) * (-deriv ρ ξ)) * (b - ρ ξ) +
        c * (a - ρ ξ) ^ 2 * (-deriv ρ ξ)) ξ :=
    (ha2.const_mul c).fun_mul hb
  refine ⟨hprod.differentiableAt, ?_⟩
  rw [hprod.deriv, (hcub ξ).2]
  ring

/-- Algebraic compatibility relations between $(a, b, c)$ and
$(\tau_R, \alpha, \beta, \gamma, \delta, \varepsilon, \lambda)$ obtained by equating to zero
the coefficients of $1, \rho, \rho^2, \rho^3, \rho^4, \rho^5$ after substituting
$\rho' = c(a - \rho)^2(b - \rho)$ into the reduced amplitude ODE. -/
def IsCubicCompatibilityParams (τ_R α β γ δ ε lam a b c : ℝ) : Prop :=
  c * a ^ 2 * b * ((α * ε - 2 * β * γ) / (τ_R * β) - c * a * (a + 2 * b)) = 0 ∧
  c ^ 2 * a ^ 2 * (a ^ 2 + 8 * a * b + 6 * b ^ 2) -
    (α * ε - 2 * β * γ) / (τ_R * β) * c * a * (a + 2 * b) +
    (δ / β - α ^ 2 * (α * ε - 2 * β * γ) ^ 2 / (16 * τ_R ^ 2 * β ^ 4)) = 0 ∧
  -6 * c ^ 2 * a * (a ^ 2 + 3 * a * b + b ^ 2) +
    (α * ε - 2 * β * γ) / (τ_R * β) * c * (2 * a + b) -
    4 * α * τ_R / (α ^ 2 + 4 * β ^ 2) * c * a ^ 2 * b = 0 ∧
  2 * c ^ 2 * (6 * a ^ 2 + 8 * a * b + b ^ 2) -
    (α * ε - 2 * β * γ) / (τ_R * β) * c +
    4 * α * τ_R / (α ^ 2 + 4 * β ^ 2) * c * a * (a + 2 * b) +
    (2 * α * γ + 4 * β * ε) / (α ^ 2 + 4 * β ^ 2) = 0 ∧
  -c * (2 * a + b) * (5 * c + 4 * α * τ_R / (α ^ 2 + 4 * β ^ 2)) = 0 ∧
  3 * c ^ 2 + 4 * α * τ_R / (α ^ 2 + 4 * β ^ 2) * c +
    (2 * lam / α - 4 * τ_R ^ 2 * β ^ 2 / (α ^ 2 + 4 * β ^ 2) ^ 2) = 0

/-- Definitional unfolding of `IsCubicCompatibilityParams`. -/
theorem isCubicCompatibilityParams_def (τ_R α β γ δ ε lam a b c : ℝ) :
    IsCubicCompatibilityParams τ_R α β γ δ ε lam a b c ↔
      c * a ^ 2 * b * ((α * ε - 2 * β * γ) / (τ_R * β) - c * a * (a + 2 * b)) = 0 ∧
      c ^ 2 * a ^ 2 * (a ^ 2 + 8 * a * b + 6 * b ^ 2) -
        (α * ε - 2 * β * γ) / (τ_R * β) * c * a * (a + 2 * b) +
        (δ / β - α ^ 2 * (α * ε - 2 * β * γ) ^ 2 / (16 * τ_R ^ 2 * β ^ 4)) = 0 ∧
      -6 * c ^ 2 * a * (a ^ 2 + 3 * a * b + b ^ 2) +
        (α * ε - 2 * β * γ) / (τ_R * β) * c * (2 * a + b) -
        4 * α * τ_R / (α ^ 2 + 4 * β ^ 2) * c * a ^ 2 * b = 0 ∧
      2 * c ^ 2 * (6 * a ^ 2 + 8 * a * b + b ^ 2) -
        (α * ε - 2 * β * γ) / (τ_R * β) * c +
        4 * α * τ_R / (α ^ 2 + 4 * β ^ 2) * c * a * (a + 2 * b) +
        (2 * α * γ + 4 * β * ε) / (α ^ 2 + 4 * β ^ 2) = 0 ∧
      -c * (2 * a + b) * (5 * c + 4 * α * τ_R / (α ^ 2 + 4 * β ^ 2)) = 0 ∧
      3 * c ^ 2 + 4 * α * τ_R / (α ^ 2 + 4 * β ^ 2) * c +
        (2 * lam / α - 4 * τ_R ^ 2 * β ^ 2 / (α ^ 2 + 4 * β ^ 2) ^ 2) = 0 :=
  Iff.rfl

/-- **Section 3 (Cubic-to-Amplitude Compatibility)**: If the parameters satisfy the six
quintic polynomial compatibility equations, then every solution of the cubic differential
constraint $\rho' = c(a - \rho)^2(b - \rho)$ solves the reduced amplitude ODE. -/
theorem isReducedAmplitudeODE_of_isCubicCompatibilityParams
    {τ_R α β γ δ ε lam a b c : ℝ} {ρ : ℝ → ℝ}
    (hcub : IsCubicConstraint a b c ρ)
    (hcompat : IsCubicCompatibilityParams τ_R α β γ δ ε lam a b c) :
    IsReducedAmplitudeODE τ_R α β γ δ ε lam ρ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hcompat
  intro ξ
  obtain ⟨hρξ, hρ'eq⟩ := hcub ξ
  obtain ⟨hρ'ξ, hρ''eq⟩ := secondDeriv_of_isCubicConstraint hcub ξ
  refine ⟨hρξ, hρ'ξ, ?_⟩
  rw [hρ''eq, hρ'eq]
  linear_combination
    h0 + ρ ξ * h1 + ρ ξ ^ 2 * h2 + ρ ξ ^ 3 * h3 + ρ ξ ^ 4 * h4 + ρ ξ ^ 5 * h5

end Papers.arxiv_2304_07271
