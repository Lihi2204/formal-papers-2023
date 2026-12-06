module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. F. Barna, L. Matyas, "Analytic solutions
   for irregular diffusion equations with concentration dependent diffusion coefficients",
   arXiv:2310.01466 (v1), https://arxiv.org/abs/2310.01466v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2310_01466.SelfSimilarReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Traveling Wave Solutions for Power-Law Concentration-Dependent Diffusion

Formalizes the traveling wave Ansatz, reduced ODE, first integral, implicit quadrature, and
closed-form / implicit solutions for $n = 0$, $n = 1$, and $n = -1$ from Subsection 2.4 of
Barna and Mátyás (`arXiv:2310.01466v1`).

## Main declarations

- **Traveling wave Ansatz and reduced ODE (Eqs. (29)–(31))**:
  - `travelingWaveAnsatz`: $C(x,t) = g(x + c t)$ (Eq. (29)).
  - `IsTravelingWavePowerLawODE`: reduced ODE (Eq. (31)).
  - `isPowerLawDiffusionSol_travelingWaveAnsatz_iff`: PDE–ODE equivalence along $\omega = x + c t$.
- **First integral and implicit quadrature (Eq. (32), line 531)**:
  - `travelingWaveMomentum`: $a g(\omega)^n g'(\omega) - \rho c_p c g(\omega)$.
  - `isTravelingWavePowerLawODE_iff_deriv_travelingWaveMomentum_eq_zero`,
    `travelingWaveQuadrature_deriv_eq_one`.
- **Solutions by exponent**:
  - `travelingWaveLinearFront`, `isTravelingWavePowerLawODE_travelingWaveLinearFront`,
    `isPowerLawDiffusionSol_travelingWaveLinearFront` (`n = 0`).
  - `travelingWaveLinearCondImplicit`, `hasDerivAt_travelingWaveLinearCondImplicit`,
    `isTravelingWavePowerLawODE_of_travelingWaveLinearCondImplicit`,
    `travelingWaveLinearCondLambertWShape`, `travelingWaveLinearCondLambertWSol`,
    `isPowerLawDiffusionSol_travelingWaveLinearCondLambertWSol`,
    `tendsto_travelingWaveLinearCondLambertWShape_atTop` (`n = 1`, via `Real.lambertW`).
  - `travelingWaveNegOneShape`, `travelingWaveNegOneSol`,
    `isTravelingWavePowerLawODE_travelingWaveNegOneShape`,
    `isPowerLawDiffusionSol_travelingWaveNegOneSol` (`n = -1`, Eqs. (33)–(34)), plus strict
    positivity and PDE verification on Figure 3 (lines 571–576).

## Source correspondence

* `non-linear-diffusion-5h.tex`, Subsection 2.4 (lines 504–577: Eqs. (29)–(34) and Figure 3).

## Formalization Notes

* For $n = 1$, the paper mentions only in prose (lines 536–537) that the solution is expressible
  via the Lambert-$W$ function ("with the pure argument of $\omega$ plus a function of $\omega$")
  and diverges at large $x, t$. Inverting Eq. (32) at $n = 1$ yields the implicit logarithmic
  relation `travelingWaveLinearCondImplicit` and the exact Lambert-$W$ branch
  $g(\omega) = -\frac{c_1 a}{\rho c_p c}\bigl(1 + W_0(-\frac{1}{c_1 a}
  e^{-1 - (\rho c_p c)^2 (\omega + c_2) / (c_1 a^2)})\bigr)$
  (`travelingWaveLinearCondLambertWShape`), whose ODE/PDE satisfaction and divergence to
  $+\infty$ as $\omega \to +\infty$ (for $\rho c_p c > 0, c_1 < 0, a > 0$) are proved here.
* See `README.md#formalization-notes` for notes on Subsection 2.3.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2310_01466

/-! ### Traveling wave Ansatz and reduced ODE -/

/-- Traveling wave Ansatz $C(x,t) = g(x + c t)$. -/
def travelingWaveAnsatz (c : ℝ) (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  g (x + c * t)

/-- Definitional equation for `travelingWaveAnsatz`. -/
theorem travelingWaveAnsatz_def (c : ℝ) :
    travelingWaveAnsatz c = fun g x t ↦ g (x + c * t) := by
  rfl

/-- Pointwise evaluation of `travelingWaveAnsatz`. -/
@[simp]
theorem travelingWaveAnsatz_apply (c : ℝ) (g : ℝ → ℝ) (x t : ℝ) :
    travelingWaveAnsatz c g x t = g (x + c * t) := by
  rfl

/-- Pointwise reduced ordinary differential equation for the traveling wave Ansatz:
$\rho c_p c g'(\omega) = a (n g(\omega)^{n-1} g'(\omega)^2 + g(\omega)^n g''(\omega))$. -/
def IsTravelingWavePowerLawODE (ρ cp c a n : ℝ) (g : ℝ → ℝ) (ω : ℝ) : Prop :=
  ρ * cp * c * deriv g ω =
    a * (n * (g ω) ^ (n - 1) * (deriv g ω) ^ 2 + (g ω) ^ n * deriv (deriv g) ω)

/-- Unfolding lemma for `IsTravelingWavePowerLawODE`. -/
@[simp]
theorem isTravelingWavePowerLawODE_iff (ρ cp c a n : ℝ) (g : ℝ → ℝ) (ω : ℝ) :
    IsTravelingWavePowerLawODE ρ cp c a n g ω ↔
      ρ * cp * c * deriv g ω =
        a * (n * (g ω) ^ (n - 1) * (deriv g ω) ^ 2 + (g ω) ^ n * deriv (deriv g) ω) := by
  rfl

/-- Time derivative of the traveling wave Ansatz. -/
theorem hasDerivAt_travelingWaveAnsatz_time {c x t : ℝ} {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (x + c * t)) :
    HasDerivAt (fun τ ↦ travelingWaveAnsatz c g x τ) (c * deriv g (x + c * t)) t := by
  have harg : HasDerivAt (fun τ : ℝ ↦ x + c * τ) (c * 1) t :=
    ((hasDerivAt_id t).const_mul c).const_add x
  exact (hg.hasDerivAt.comp t harg).congr_deriv (by ring)

/-- Spatial first derivative of the traveling wave Ansatz. -/
theorem hasDerivAt_travelingWaveAnsatz_space {c x t : ℝ} {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (x + c * t)) :
    HasDerivAt (fun ξ ↦ travelingWaveAnsatz c g ξ t) (deriv g (x + c * t)) x := by
  have harg : HasDerivAt (fun ξ : ℝ ↦ ξ + c * t) 1 x :=
    (hasDerivAt_id x).add_const (c * t)
  exact (hg.hasDerivAt.comp x harg).congr_deriv (by ring)

/-- Spatial second derivative of the traveling wave Ansatz. -/
theorem hasDerivAt_deriv_travelingWaveAnsatz_space {c x t : ℝ} {g : ℝ → ℝ}
    (hg_nhds : ∀ᶠ ω in 𝓝 (x + c * t), DifferentiableAt ℝ g ω)
    (hg'_at : DifferentiableAt ℝ (deriv g) (x + c * t)) :
    HasDerivAt (deriv (fun ξ ↦ travelingWaveAnsatz c g ξ t))
      (deriv (deriv g) (x + c * t)) x := by
  have hmap : Tendsto (fun ξ : ℝ ↦ ξ + c * t) (𝓝 x) (𝓝 (x + c * t)) :=
    (continuous_id.add continuous_const).tendsto x
  have hev : deriv (fun ξ ↦ travelingWaveAnsatz c g ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ deriv g (ξ + c * t) := by
    filter_upwards [hmap.eventually hg_nhds] with ξ hξ
    exact (hasDerivAt_travelingWaveAnsatz_space hξ).deriv
  have harg : HasDerivAt (fun ξ : ℝ ↦ ξ + c * t) 1 x :=
    (hasDerivAt_id x).add_const (c * t)
  exact ((hg'_at.hasDerivAt.comp x harg).congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- Equivalence between the power-law diffusion PDE and the reduced traveling wave ODE along
$\omega = x + c t$. -/
theorem isPowerLawDiffusionSol_travelingWaveAnsatz_iff {ρ cp c a n x t : ℝ} {g : ℝ → ℝ}
    (hg_pos : 0 < g (x + c * t))
    (hg_nhds : ∀ᶠ ω in 𝓝 (x + c * t), DifferentiableAt ℝ g ω)
    (hg'_at : DifferentiableAt ℝ (deriv g) (x + c * t)) :
    IsPowerLawDiffusionSol ρ cp a n (travelingWaveAnsatz c g) x t ↔
      IsTravelingWavePowerLawODE ρ cp c a n g (x + c * t) := by
  have hg_at : DifferentiableAt ℝ g (x + c * t) := hg_nhds.self_of_nhds
  have hC_pos : 0 < travelingWaveAnsatz c g x t := by
    simpa only [travelingWaveAnsatz_apply] using hg_pos
  have hmap : Tendsto (fun ξ : ℝ ↦ ξ + c * t) (𝓝 x) (𝓝 (x + c * t)) :=
    (continuous_id.add continuous_const).tendsto x
  have hC_nhds : ∀ᶠ ξ in 𝓝 x, DifferentiableAt ℝ (fun y ↦ travelingWaveAnsatz c g y t) ξ := by
    filter_upwards [hmap.eventually hg_nhds] with ξ hξ
    exact (hasDerivAt_travelingWaveAnsatz_space hξ).differentiableAt
  have hCx_at : DifferentiableAt ℝ (deriv (fun y ↦ travelingWaveAnsatz c g y t)) x :=
    (hasDerivAt_deriv_travelingWaveAnsatz_space hg_nhds hg'_at).differentiableAt
  rw [isPowerLawDiffusionSol_iff_expanded hC_pos hC_nhds hCx_at, isTravelingWavePowerLawODE_iff,
    (hasDerivAt_travelingWaveAnsatz_time hg_at).deriv,
    (hasDerivAt_travelingWaveAnsatz_space hg_at).deriv,
    (hasDerivAt_deriv_travelingWaveAnsatz_space hg_nhds hg'_at).deriv,
    travelingWaveAnsatz_apply]
  have hlhs : ρ * cp * (c * deriv g (x + c * t)) = ρ * cp * c * deriv g (x + c * t) := by ring
  rw [hlhs]

/-! ### First integral and implicit quadrature equation (Eq. (32), line 531) -/

/-- First integral $a g(\omega)^n g'(\omega) - \rho c_p c g(\omega)$ associated with the
traveling wave ODE. -/
noncomputable def travelingWaveMomentum (ρ cp c a n : ℝ) (g : ℝ → ℝ) (ω : ℝ) : ℝ :=
  a * (g ω) ^ n * deriv g ω - ρ * cp * c * g ω

/-- Pointwise evaluation of `travelingWaveMomentum`. -/
@[simp]
theorem travelingWaveMomentum_apply (ρ cp c a n : ℝ) (g : ℝ → ℝ) (ω : ℝ) :
    travelingWaveMomentum ρ cp c a n g ω =
      a * (g ω) ^ n * deriv g ω - ρ * cp * c * g ω := by
  rfl

/-- Derivative of `travelingWaveMomentum` at a positive twice-differentiable point. -/
theorem hasDerivAt_travelingWaveMomentum {ρ cp c a n ω : ℝ} {g : ℝ → ℝ}
    (hg_pos : 0 < g ω) (hg_at : DifferentiableAt ℝ g ω)
    (hg'_at : DifferentiableAt ℝ (deriv g) ω) :
    HasDerivAt (travelingWaveMomentum ρ cp c a n g)
      (a * (n * (g ω) ^ (n - 1) * (deriv g ω) ^ 2 + (g ω) ^ n * deriv (deriv g) ω) -
        ρ * cp * c * deriv g ω) ω := by
  have hpow : HasDerivAt (fun ξ ↦ (g ξ) ^ n) (n * (g ω) ^ (n - 1) * deriv g ω) ω := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      HasDerivAt.rpow_const (p := n) hg_at.hasDerivAt (Or.inl hg_pos.ne')
  have hflux : HasDerivAt (fun ξ ↦ a * (g ξ) ^ n * deriv g ξ)
      (a * (n * (g ω) ^ (n - 1) * deriv g ω) * deriv g ω +
        a * (g ω) ^ n * deriv (deriv g) ω) ω :=
    ((hpow.const_mul a).mul hg'_at.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hconv : HasDerivAt (fun ξ ↦ ρ * cp * c * g ξ) (ρ * cp * c * deriv g ω) ω :=
    hg_at.hasDerivAt.const_mul (ρ * cp * c)
  exact ((hflux.sub hconv).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

/-- The reduced traveling wave ODE holds at $\omega$ iff the first integral
`travelingWaveMomentum` has zero derivative at $\omega$. -/
theorem isTravelingWavePowerLawODE_iff_deriv_travelingWaveMomentum_eq_zero
    {ρ cp c a n ω : ℝ} {g : ℝ → ℝ}
    (hg_pos : 0 < g ω) (hg_at : DifferentiableAt ℝ g ω)
    (hg'_at : DifferentiableAt ℝ (deriv g) ω) :
    IsTravelingWavePowerLawODE ρ cp c a n g ω ↔
      deriv (travelingWaveMomentum ρ cp c a n g) ω = 0 := by
  rw [isTravelingWavePowerLawODE_iff,
    (hasDerivAt_travelingWaveMomentum hg_pos hg_at hg'_at).deriv, sub_eq_zero, eq_comm]

/-- Differentiated form of the implicit quadrature equation (Eq. (32), line 531): when the first
integral equals $c_1 a$ and $c_1 a + g(\omega) \rho c_p c \ne 0$,
$\frac{a g(\omega)^n}{c_1 a + g(\omega) \rho c_p c} g'(\omega) = 1$. -/
theorem travelingWaveQuadrature_deriv_eq_one {ρ cp c a n c₁ ω : ℝ} {g : ℝ → ℝ}
    (hmom : travelingWaveMomentum ρ cp c a n g ω = c₁ * a)
    (hden : c₁ * a + g ω * ρ * cp * c ≠ 0) :
    a * (g ω) ^ n / (c₁ * a + g ω * ρ * cp * c) * deriv g ω = 1 := by
  rw [travelingWaveMomentum_apply] at hmom
  have hnum : a * (g ω) ^ n * deriv g ω = c₁ * a + g ω * ρ * cp * c := by linarith
  rw [div_mul_eq_mul_div, hnum, div_self hden]

/-! ### Case `n = 0` exponential front solution -/

/-- Closed-form exponential front profile $g(\omega) = A + B e^{(\rho c_p c / a) \omega}$
for the constant-diffusivity (`n = 0`) traveling wave ODE (Subsection 2.4). -/
noncomputable def travelingWaveLinearFront (ρ cp c a A B ω : ℝ) : ℝ :=
  A + B * Real.exp (ρ * cp * c / a * ω)

/-- Pointwise evaluation of `travelingWaveLinearFront`. -/
@[simp]
theorem travelingWaveLinearFront_apply (ρ cp c a A B ω : ℝ) :
    travelingWaveLinearFront ρ cp c a A B ω =
      A + B * Real.exp (ρ * cp * c / a * ω) := by
  rfl

private lemma hasDerivAt_travelingWaveLinearFront (ρ cp c a A B ω : ℝ) :
    HasDerivAt (travelingWaveLinearFront ρ cp c a A B)
      (B * (Real.exp (ρ * cp * c / a * ω) * (ρ * cp * c / a))) ω := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ ρ * cp * c / a * ξ) (ρ * cp * c / a * 1) ω :=
    (hasDerivAt_id ω).const_mul (ρ * cp * c / a)
  exact ((hlin.exp.const_mul B).const_add A).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)

private lemma hasDerivAt_deriv_travelingWaveLinearFront (ρ cp c a A B ω : ℝ) :
    HasDerivAt (deriv (travelingWaveLinearFront ρ cp c a A B))
      (B * (Real.exp (ρ * cp * c / a * ω) * (ρ * cp * c / a)) * (ρ * cp * c / a)) ω := by
  have hd : deriv (travelingWaveLinearFront ρ cp c a A B) =
      fun ξ ↦ B * (Real.exp (ρ * cp * c / a * ξ) * (ρ * cp * c / a)) := by
    ext ξ
    exact (hasDerivAt_travelingWaveLinearFront ρ cp c a A B ξ).deriv
  rw [hd]
  have hlin : HasDerivAt (fun ξ : ℝ ↦ ρ * cp * c / a * ξ) (ρ * cp * c / a * 1) ω :=
    (hasDerivAt_id ω).const_mul (ρ * cp * c / a)
  exact ((hlin.exp.mul_const (ρ * cp * c / a)).const_mul B).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)

/-- The exponential front profile `travelingWaveLinearFront` solves the reduced traveling wave
ODE at $n = 0$ whenever $a \ne 0$. -/
theorem isTravelingWavePowerLawODE_travelingWaveLinearFront {ρ cp c a A B ω : ℝ}
    (ha : a ≠ 0) :
    IsTravelingWavePowerLawODE ρ cp c a 0 (travelingWaveLinearFront ρ cp c a A B) ω := by
  rw [isTravelingWavePowerLawODE_iff,
    (hasDerivAt_travelingWaveLinearFront ρ cp c a A B ω).deriv,
    (hasDerivAt_deriv_travelingWaveLinearFront ρ cp c a A B ω).deriv,
    Real.rpow_zero]
  field_simp [ha]
  ring

/-- The traveling wave $C(x,t) = A + B e^{(\rho c_p c / a)(x + c t)}$ solves the power-law
diffusion PDE at $n = 0$ wherever it is positive and $a \ne 0$. -/
theorem isPowerLawDiffusionSol_travelingWaveLinearFront {ρ cp c a A B x t : ℝ}
    (ha : a ≠ 0) (hpos : 0 < travelingWaveLinearFront ρ cp c a A B (x + c * t)) :
    IsPowerLawDiffusionSol ρ cp a 0
      (travelingWaveAnsatz c (travelingWaveLinearFront ρ cp c a A B)) x t := by
  rw [isPowerLawDiffusionSol_travelingWaveAnsatz_iff hpos
    (Eventually.of_forall fun ξ ↦
      (hasDerivAt_travelingWaveLinearFront ρ cp c a A B ξ).differentiableAt)
    (hasDerivAt_deriv_travelingWaveLinearFront ρ cp c a A B (x + c * t)).differentiableAt]
  exact isTravelingWavePowerLawODE_travelingWaveLinearFront ha

/-! ### Case `n = 1` logarithmic / Lambert-W implicit solution -/

/-- Implicit integral relation for the linear-conductivity ($n = 1$) traveling wave
(Eq. (32), line 531 at $n = 1$, whose inversion yields the Lambert-$W$ form in Subsection 2.4):
$\frac{a}{\rho c_p c} y - \frac{c_1 a^2}{(\rho c_p c)^2} \ln \lvert c_1 a + \rho c_p c y \rvert
  - \omega - c_2$. -/
noncomputable def travelingWaveLinearCondImplicit (ρ cp c a c₁ c₂ y ω : ℝ) : ℝ :=
  (a / (ρ * cp * c)) * y -
    (c₁ * a ^ 2 / (ρ * cp * c) ^ 2) * Real.log |c₁ * a + ρ * cp * c * y| - ω - c₂

/-- Pointwise evaluation of `travelingWaveLinearCondImplicit`. -/
@[simp]
theorem travelingWaveLinearCondImplicit_apply (ρ cp c a c₁ c₂ y ω : ℝ) :
    travelingWaveLinearCondImplicit ρ cp c a c₁ c₂ y ω =
      (a / (ρ * cp * c)) * y -
        (c₁ * a ^ 2 / (ρ * cp * c) ^ 2) * Real.log |c₁ * a + ρ * cp * c * y| - ω - c₂ := by
  rfl

/-- Partial derivative with respect to $y$ of `travelingWaveLinearCondImplicit` recovers the
$n = 1$ quadrature integrand $\frac{a y}{c_1 a + y \rho c_p c}$. -/
theorem hasDerivAt_travelingWaveLinearCondImplicit {ρ cp c a c₁ c₂ y ω : ℝ}
    (hρcpc : ρ * cp * c ≠ 0) (hden : c₁ * a + ρ * cp * c * y ≠ 0) :
    HasDerivAt (fun u ↦ travelingWaveLinearCondImplicit ρ cp c a c₁ c₂ u ω)
      (a * y / (c₁ * a + y * ρ * cp * c)) y := by
  have hlin1 : HasDerivAt (fun u : ℝ ↦ (a / (ρ * cp * c)) * u) (a / (ρ * cp * c) * 1) y :=
    (hasDerivAt_id y).const_mul (a / (ρ * cp * c))
  have haff : HasDerivAt (fun u : ℝ ↦ c₁ * a + ρ * cp * c * u) (ρ * cp * c * 1) y :=
    ((hasDerivAt_id y).const_mul (ρ * cp * c)).const_add (c₁ * a)
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log |c₁ * a + ρ * cp * c * u|)
      ((c₁ * a + ρ * cp * c * y)⁻¹ * (ρ * cp * c * 1)) y :=
    ((Real.hasDerivAt_log hden).comp y haff).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp only [Function.comp_apply, Real.log_abs])
  have hterm2 : HasDerivAt
      (fun u : ℝ ↦ (c₁ * a ^ 2 / (ρ * cp * c) ^ 2) * Real.log |c₁ * a + ρ * cp * c * u|)
      ((c₁ * a ^ 2 / (ρ * cp * c) ^ 2) * ((c₁ * a + ρ * cp * c * y)⁻¹ * (ρ * cp * c * 1))) y :=
    hlog.const_mul (c₁ * a ^ 2 / (ρ * cp * c) ^ 2)
  have hden'' : a * c₁ + ρ * cp * c * y ≠ 0 := by
    convert hden using 1
    ring
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hρcpc)
  have hcp : cp ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hρcpc)
  have hc : c ≠ 0 := right_ne_zero_of_mul hρcpc
  refine (((hlin1.sub hterm2).sub_const ω).sub_const c₂).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  field_simp [hρ, hcp, hc, hden'']
  ring

private lemma travelingWaveMomentum_eq_of_travelingWaveLinearCondImplicit
    {ρ cp c a c₁ c₂ ξ : ℝ} {g : ℝ → ℝ}
    (hρcpc : ρ * cp * c ≠ 0) (hden : c₁ * a + ρ * cp * c * g ξ ≠ 0)
    (hg_at : DifferentiableAt ℝ g ξ)
    (himpl : ∀ᶠ ζ in 𝓝 ξ, travelingWaveLinearCondImplicit ρ cp c a c₁ c₂ (g ζ) ζ = 0) :
    travelingWaveMomentum ρ cp c a 1 g ξ = c₁ * a := by
  have hΦ := (hasDerivAt_travelingWaveLinearCondImplicit (c₂ := c₂) (ω := 0) hρcpc hden).comp ξ
    hg_at.hasDerivAt
  have hF : HasDerivAt (fun ζ ↦ travelingWaveLinearCondImplicit ρ cp c a c₁ c₂ (g ζ) ζ)
      (a * g ξ / (c₁ * a + g ξ * ρ * cp * c) * deriv g ξ - 1) ξ := by
    refine (hΦ.sub (hasDerivAt_id ξ)).congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ ?_)
    simp only [Pi.sub_apply, Function.comp_apply, travelingWaveLinearCondImplicit_apply, id_eq]
    ring
  have hzero : HasDerivAt (fun ζ ↦ travelingWaveLinearCondImplicit ρ cp c a c₁ c₂ (g ζ) ζ) 0 ξ :=
    (hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq himpl
  have hderiv_eq : a * g ξ / (c₁ * a + g ξ * ρ * cp * c) * deriv g ξ - 1 = 0 :=
    hF.unique hzero
  have hden' : c₁ * a + g ξ * ρ * cp * c ≠ 0 := by
    convert hden using 1
    ring
  have hquad : a * g ξ / (c₁ * a + g ξ * ρ * cp * c) * deriv g ξ = 1 := sub_eq_zero.mp hderiv_eq
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hden'] at hquad
  rw [travelingWaveMomentum_apply, Real.rpow_one]
  linarith

/-- Any positive twice-differentiable solution $g$ of the implicit logarithmic relation
`travelingWaveLinearCondImplicit` solves the reduced traveling wave ODE at
$n = 1$. -/
theorem isTravelingWavePowerLawODE_of_travelingWaveLinearCondImplicit
    {ρ cp c a c₁ c₂ ω : ℝ} {g : ℝ → ℝ}
    (hρcpc : ρ * cp * c ≠ 0) (hg_pos : 0 < g ω)
    (hden : c₁ * a + ρ * cp * c * g ω ≠ 0)
    (hg_nhds : ∀ᶠ ξ in 𝓝 ω, DifferentiableAt ℝ g ξ)
    (hg'_at : DifferentiableAt ℝ (deriv g) ω)
    (himpl : ∀ᶠ ξ in 𝓝 ω, travelingWaveLinearCondImplicit ρ cp c a c₁ c₂ (g ξ) ξ = 0) :
    IsTravelingWavePowerLawODE ρ cp c a 1 g ω := by
  have hg_at : DifferentiableAt ℝ g ω := hg_nhds.self_of_nhds
  have hcont : ContinuousAt (fun ξ ↦ c₁ * a + ρ * cp * c * g ξ) ω :=
    continuousAt_const.add (continuousAt_const.mul hg_at.continuousAt)
  have hev_den : ∀ᶠ ξ in 𝓝 ω, c₁ * a + ρ * cp * c * g ξ ≠ 0 :=
    hcont.eventually_ne hden
  have hmom_ev : ∀ᶠ ξ in 𝓝 ω, travelingWaveMomentum ρ cp c a 1 g ξ = c₁ * a := by
    filter_upwards [himpl.eventually_nhds, hg_nhds, hev_den] with ξ hξ_impl hξ_diff hξ_den
    exact travelingWaveMomentum_eq_of_travelingWaveLinearCondImplicit hρcpc hξ_den hξ_diff hξ_impl
  have hderiv_zero : deriv (travelingWaveMomentum ρ cp c a 1 g) ω = 0 :=
    ((hasDerivAt_const ω (c₁ * a)).congr_of_eventuallyEq hmom_ev).deriv
  exact (isTravelingWavePowerLawODE_iff_deriv_travelingWaveMomentum_eq_zero
    hg_pos hg_at hg'_at).mpr hderiv_zero

/-- Explicit Lambert-$W$ traveling wave profile for $n = 1$ (inverting Eq. (32), Subsection 2.4):
$g(\omega) = -\frac{c_1 a}{\rho c_p c}\left(1 + W_0\!\left(-\frac{1}{c_1 a}
  e^{-1 - \frac{(\rho c_p c)^2}{c_1 a^2}(\omega + c_2)}\right)\right)$. -/
noncomputable def travelingWaveLinearCondLambertWShape (ρ cp c a c₁ c₂ ω : ℝ) : ℝ :=
  -(c₁ * a / (ρ * cp * c)) *
    (1 + Real.lambertW
      (-(1 / (c₁ * a)) * Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂))))

/-- Explicit Lambert-$W$ spacetime solution $C(x,t) = g(x + c t)$ for the $n = 1$ power-law
diffusion equation (Subsection 2.4). -/
noncomputable def travelingWaveLinearCondLambertWSol (ρ cp c a c₁ c₂ x t : ℝ) : ℝ :=
  travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂ (x + c * t)

private lemma linearCondLambertW_den_pos {ρ cp c a c₁ c₂ ω : ℝ}
    (hc₁ : c₁ ≠ 0) (ha : a ≠ 0) (hρcpc : ρ * cp * c ≠ 0)
    (hz : -Real.exp (-1) <
      -(1 / (c₁ * a)) * Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂))) :
    0 < c₁ * a + ρ * cp * c * travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂ ω := by
  set z := -(1 / (c₁ * a)) * Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂))
  have hden_eq : c₁ * a + ρ * cp * c * travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂ ω =
      -c₁ * a * Real.lambertW z := by
    change c₁ * a + ρ * cp * c * (-(c₁ * a / (ρ * cp * c)) * (1 + Real.lambertW z)) =
      -c₁ * a * Real.lambertW z
    rw [show ρ * cp * c * (-(c₁ * a / (ρ * cp * c)) * (1 + Real.lambertW z)) =
      -(ρ * cp * c * (c₁ * a / (ρ * cp * c)) * (1 + Real.lambertW z)) by ring,
      mul_div_cancel₀ _ hρcpc]
    ring
  rw [hden_eq]
  rcases lt_or_gt_of_ne (mul_ne_zero hc₁ ha) with hneg | hpos
  · have hz_pos : 0 < z := by
      dsimp [z]
      exact mul_pos (neg_pos.mpr (one_div_neg.mpr hneg)) (Real.exp_pos _)
    have hw_pos : 0 < Real.lambertW z := Real.lambertW_pos hz_pos
    nlinarith
  · have hz_neg : z < 0 := by
      dsimp [z]
      exact mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (one_div_pos.mpr hpos)) (Real.exp_pos _)
    have hw_neg : Real.lambertW z < 0 :=
      not_le.mp ((Real.lambertW_nonneg_iff hz.le).not.mpr (not_le_of_gt hz_neg))
    nlinarith

/-- `travelingWaveLinearCondLambertWShape` satisfies the $n = 1$ implicit logarithmic quadrature
`travelingWaveLinearCondImplicit` on its Lambert-$W$ domain. -/
theorem travelingWaveLinearCondImplicit_lambertWShape {ρ cp c a c₁ c₂ ω : ℝ}
    (hc₁ : c₁ ≠ 0) (ha : a ≠ 0) (hρcpc : ρ * cp * c ≠ 0)
    (hz : -Real.exp (-1) <
      -(1 / (c₁ * a)) * Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂))) :
    travelingWaveLinearCondImplicit ρ cp c a c₁ c₂
      (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂ ω) ω = 0 := by
  set z := -(1 / (c₁ * a)) * Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂))
  set w := Real.lambertW z
  have hden_pos := linearCondLambertW_den_pos hc₁ ha hρcpc hz
  have hden_eq : c₁ * a + ρ * cp * c * travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂ ω =
      -c₁ * a * w := by
    change c₁ * a + ρ * cp * c * (-(c₁ * a / (ρ * cp * c)) * (1 + w)) = -c₁ * a * w
    rw [show ρ * cp * c * (-(c₁ * a / (ρ * cp * c)) * (1 + w)) =
      -(ρ * cp * c * (c₁ * a / (ρ * cp * c)) * (1 + w)) by ring, mul_div_cancel₀ _ hρcpc]
    ring
  have hu_pos : 0 < -c₁ * a * w := hden_eq ▸ hden_pos
  have hexp_eq : (-c₁ * a * w) * Real.exp w =
      Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂)) := by
    have hmul := Real.lambertW_mul_exp hz.le
    calc
      (-c₁ * a * w) * Real.exp w = -(c₁ * a) * (w * Real.exp w) := by ring
      _ = -(c₁ * a) * z := by rw [hmul]
      _ = Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂)) := by
        dsimp [z]; field_simp [hc₁, ha]
  have hlog_eq : Real.log (-c₁ * a * w) + w =
      -1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂) := by
    have h1 := congrArg Real.log hexp_eq
    rw [Real.log_mul hu_pos.ne' (Real.exp_pos w).ne', Real.log_exp, Real.log_exp] at h1
    exact h1
  rw [travelingWaveLinearCondImplicit_apply, hden_eq, abs_of_pos hu_pos]
  have hy_eq : travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂ ω =
      -(c₁ * a / (ρ * cp * c)) * (1 + w) := rfl
  have hsub : Real.log (-c₁ * a * w) =
      -1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂) - w := by linarith
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hρcpc)
  have hcp : cp ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hρcpc)
  have hc : c ≠ 0 := right_ne_zero_of_mul hρcpc
  rw [hy_eq, hsub]
  field_simp [hc₁, ha, hρ, hcp, hc]
  ring

/-- Strict positivity of `travelingWaveLinearCondLambertWShape` when
`-(c₁ * a / (ρ * cp * c)) > 0` on the Lambert-$W$ domain. -/
theorem travelingWaveLinearCondLambertWShape_pos {ρ cp c a c₁ c₂ ω : ℝ}
    (hpref : 0 < -(c₁ * a / (ρ * cp * c)))
    (hz : -Real.exp (-1) <
      -(1 / (c₁ * a)) * Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂))) :
    0 < travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂ ω := by
  have hw := Real.lambertW_neg_one_lt hz
  exact mul_pos hpref (by linarith)

/-- `travelingWaveLinearCondLambertWShape` solves the $n = 1$ reduced traveling wave ODE on its
positive Lambert-$W$ domain. -/
theorem isTravelingWavePowerLawODE_travelingWaveLinearCondLambertWShape
    {ρ cp c a c₁ c₂ ω : ℝ}
    (hc₁ : c₁ ≠ 0) (ha : a ≠ 0) (hρcpc : ρ * cp * c ≠ 0)
    (hpref : 0 < -(c₁ * a / (ρ * cp * c)))
    (hz : -Real.exp (-1) <
      -(1 / (c₁ * a)) * Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂))) :
    IsTravelingWavePowerLawODE ρ cp c a 1
      (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂) ω := by
  let z : ℝ → ℝ := fun ξ ↦
    -(1 / (c₁ * a)) * Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ξ + c₂))
  let z' : ℝ → ℝ := fun ξ ↦
    -(1 / (c₁ * a)) * (Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ξ + c₂)) *
      (-((ρ * cp * c) ^ 2 / (c₁ * a ^ 2))))
  have hz_cont : Continuous z := by dsimp [z]; fun_prop
  have hz_nhds : ∀ᶠ ξ in 𝓝 ω, -Real.exp (-1) < z ξ :=
    hz_cont.continuousAt.eventually (eventually_gt_nhds hz)
  have hz_deriv : ∀ ξ : ℝ, HasDerivAt z (z' ξ) ξ := fun ξ ↦ by
    have hlin : HasDerivAt
        (fun τ : ℝ ↦ -1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (τ + c₂))
        (-((ρ * cp * c) ^ 2 / (c₁ * a ^ 2))) ξ := by
      simpa using (((hasDerivAt_id ξ).add_const c₂).const_mul
        ((ρ * cp * c) ^ 2 / (c₁ * a ^ 2))).const_sub (-1 : ℝ)
    exact (hlin.exp.const_mul (-(1 / (c₁ * a)))).congr_deriv (by ring)
  have hg_deriv : ∀ᶠ ξ in 𝓝 ω,
      HasDerivAt (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂)
        (-(c₁ * a / (ρ * cp * c)) *
          ((Real.exp (-Real.lambertW (z ξ)) / (1 + Real.lambertW (z ξ))) * z' ξ)) ξ := by
    filter_upwards [hz_nhds] with ξ hξ
    have hW := (Real.hasDerivAt_lambertW hξ).comp ξ (hz_deriv ξ)
    exact ((hW.const_add 1).const_mul (-(c₁ * a / (ρ * cp * c)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hg_nhds : ∀ᶠ ξ in 𝓝 ω,
      DifferentiableAt ℝ (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂) ξ :=
    hg_deriv.mono fun ξ hξ ↦ hξ.differentiableAt
  have hg'_at : DifferentiableAt ℝ
      (deriv (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂)) ω := by
    have hev : deriv (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂) =ᶠ[𝓝 ω]
        fun ξ ↦ -(c₁ * a / (ρ * cp * c)) *
          ((Real.exp (-Real.lambertW (z ξ)) / (1 + Real.lambertW (z ξ))) * z' ξ) :=
      hg_deriv.mono fun ξ hξ ↦ hξ.deriv
    have hWz : DifferentiableAt ℝ (fun ξ ↦ Real.lambertW (z ξ)) ω :=
      ((Real.hasDerivAt_lambertW hz).comp ω (hz_deriv ω)).differentiableAt
    have hden_ne : 1 + Real.lambertW (z ω) ≠ 0 := by linarith [Real.lambertW_neg_one_lt hz]
    have hz'_diff : DifferentiableAt ℝ z' ω := by dsimp [z']; fun_prop
    have hprod_diff : DifferentiableAt ℝ
        (fun ξ ↦ -(c₁ * a / (ρ * cp * c)) *
          ((Real.exp (-Real.lambertW (z ξ)) / (1 + Real.lambertW (z ξ))) * z' ξ)) ω :=
      ((hWz.neg.exp.div ((differentiableAt_const 1).add hWz) hden_ne).mul hz'_diff).const_mul
        (-(c₁ * a / (ρ * cp * c)))
    exact hprod_diff.congr_of_eventuallyEq hev
  have himpl : ∀ᶠ ξ in 𝓝 ω,
      travelingWaveLinearCondImplicit ρ cp c a c₁ c₂
        (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂ ξ) ξ = 0 :=
    hz_nhds.mono fun ξ hξ ↦ travelingWaveLinearCondImplicit_lambertWShape hc₁ ha hρcpc hξ
  exact isTravelingWavePowerLawODE_of_travelingWaveLinearCondImplicit hρcpc
    (travelingWaveLinearCondLambertWShape_pos hpref hz)
    (linearCondLambertW_den_pos hc₁ ha hρcpc hz).ne' hg_nhds hg'_at himpl

/-- `travelingWaveLinearCondLambertWSol` solves the power-law diffusion PDE at $n = 1$ on its
positive Lambert-$W$ domain. -/
theorem isPowerLawDiffusionSol_travelingWaveLinearCondLambertWSol
    {ρ cp c a c₁ c₂ x t : ℝ}
    (hc₁ : c₁ ≠ 0) (ha : a ≠ 0) (hρcpc : ρ * cp * c ≠ 0)
    (hpref : 0 < -(c₁ * a / (ρ * cp * c)))
    (hz : -Real.exp (-1) <
      -(1 / (c₁ * a)) * Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (x + c * t + c₂))) :
    IsPowerLawDiffusionSol ρ cp a 1
      (travelingWaveLinearCondLambertWSol ρ cp c a c₁ c₂) x t := by
  let z : ℝ → ℝ := fun ξ ↦
    -(1 / (c₁ * a)) * Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ξ + c₂))
  let z' : ℝ → ℝ := fun ξ ↦
    -(1 / (c₁ * a)) * (Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ξ + c₂)) *
      (-((ρ * cp * c) ^ 2 / (c₁ * a ^ 2))))
  have hz_cont : Continuous z := by dsimp [z]; fun_prop
  have hz_nhds : ∀ᶠ ξ in 𝓝 (x + c * t), -Real.exp (-1) < z ξ :=
    hz_cont.continuousAt.eventually (eventually_gt_nhds hz)
  have hz_deriv : ∀ ξ : ℝ, HasDerivAt z (z' ξ) ξ := fun ξ ↦ by
    have hlin : HasDerivAt
        (fun τ : ℝ ↦ -1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (τ + c₂))
        (-((ρ * cp * c) ^ 2 / (c₁ * a ^ 2))) ξ := by
      simpa using (((hasDerivAt_id ξ).add_const c₂).const_mul
        ((ρ * cp * c) ^ 2 / (c₁ * a ^ 2))).const_sub (-1 : ℝ)
    exact (hlin.exp.const_mul (-(1 / (c₁ * a)))).congr_deriv (by ring)
  have hg_deriv : ∀ᶠ ξ in 𝓝 (x + c * t),
      HasDerivAt (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂)
        (-(c₁ * a / (ρ * cp * c)) *
          ((Real.exp (-Real.lambertW (z ξ)) / (1 + Real.lambertW (z ξ))) * z' ξ)) ξ := by
    filter_upwards [hz_nhds] with ξ hξ
    have hW := (Real.hasDerivAt_lambertW hξ).comp ξ (hz_deriv ξ)
    exact ((hW.const_add 1).const_mul (-(c₁ * a / (ρ * cp * c)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hg_nhds : ∀ᶠ ξ in 𝓝 (x + c * t),
      DifferentiableAt ℝ (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂) ξ :=
    hg_deriv.mono fun ξ hξ ↦ hξ.differentiableAt
  have hg'_at : DifferentiableAt ℝ
      (deriv (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂)) (x + c * t) := by
    have hev : deriv (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂) =ᶠ[𝓝 (x + c * t)]
        fun ξ ↦ -(c₁ * a / (ρ * cp * c)) *
          ((Real.exp (-Real.lambertW (z ξ)) / (1 + Real.lambertW (z ξ))) * z' ξ) :=
      hg_deriv.mono fun ξ hξ ↦ hξ.deriv
    have hWz : DifferentiableAt ℝ (fun ξ ↦ Real.lambertW (z ξ)) (x + c * t) :=
      ((Real.hasDerivAt_lambertW hz).comp (x + c * t) (hz_deriv (x + c * t))).differentiableAt
    have hden_ne : 1 + Real.lambertW (z (x + c * t)) ≠ 0 := by
      linarith [Real.lambertW_neg_one_lt hz]
    have hz'_diff : DifferentiableAt ℝ z' (x + c * t) := by dsimp [z']; fun_prop
    have hprod_diff : DifferentiableAt ℝ
        (fun ξ ↦ -(c₁ * a / (ρ * cp * c)) *
          ((Real.exp (-Real.lambertW (z ξ)) / (1 + Real.lambertW (z ξ))) * z' ξ)) (x + c * t) :=
      ((hWz.neg.exp.div ((differentiableAt_const 1).add hWz) hden_ne).mul hz'_diff).const_mul
        (-(c₁ * a / (ρ * cp * c)))
    exact hprod_diff.congr_of_eventuallyEq hev
  change IsPowerLawDiffusionSol ρ cp a 1
    (travelingWaveAnsatz c (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂)) x t
  rw [isPowerLawDiffusionSol_travelingWaveAnsatz_iff
    (travelingWaveLinearCondLambertWShape_pos hpref hz) hg_nhds hg'_at]
  exact isTravelingWavePowerLawODE_travelingWaveLinearCondLambertWShape hc₁ ha hρcpc hpref hz

/-- Divergence of the $n = 1$ Lambert-$W$ traveling wave profile as $\omega \to +\infty$ when
$\rho c_p c > 0$, $c_1 < 0$, and $a > 0$ (Subsection 2.4, line 537). -/
theorem tendsto_travelingWaveLinearCondLambertWShape_atTop {ρ cp c a c₁ c₂ : ℝ}
    (hρcpc : 0 < ρ * cp * c) (hc₁ : c₁ < 0) (ha : 0 < a) :
    Tendsto (travelingWaveLinearCondLambertWShape ρ cp c a c₁ c₂) atTop atTop := by
  have hc₁a : c₁ * a < 0 := mul_neg_of_neg_of_pos hc₁ ha
  have hslope : 0 < -(ρ * cp * c) ^ 2 / (c₁ * a ^ 2) := by
    have hnum : 0 < (ρ * cp * c) ^ 2 := sq_pos_of_ne_zero hρcpc.ne'
    have hden : c₁ * a ^ 2 < 0 := mul_neg_of_neg_of_pos hc₁ (sq_pos_of_pos ha)
    exact div_pos_of_neg_of_neg (neg_neg_iff_pos.mpr hnum) hden
  have harg : Tendsto
      (fun ω : ℝ ↦ -(1 / (c₁ * a)) * Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂)))
      atTop atTop := by
    have hexp_arg : Tendsto
        (fun ω : ℝ ↦ -1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂)) atTop atTop := by
      have heq : (fun ω : ℝ ↦ -1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂)) =
          fun ω ↦ (-(ρ * cp * c) ^ 2 / (c₁ * a ^ 2)) * ω +
            (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * c₂) := by ext ω; ring
      rw [heq]
      exact (tendsto_id.const_mul_atTop hslope).atTop_add tendsto_const_nhds
    exact (Real.tendsto_exp_atTop.comp hexp_arg).const_mul_atTop
      (neg_pos.mpr (one_div_neg.mpr hc₁a))
  have hW : Tendsto
      (fun ω : ℝ ↦ 1 + Real.lambertW
        (-(1 / (c₁ * a)) * Real.exp (-1 - (ρ * cp * c) ^ 2 / (c₁ * a ^ 2) * (ω + c₂))))
      atTop atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_lambertW_atTop.comp harg)
  have hpref : 0 < -(c₁ * a / (ρ * cp * c)) :=
    neg_pos.mpr (div_neg_of_neg_of_pos hc₁a hρcpc)
  exact hW.const_mul_atTop hpref

/-- Non-vacuity witness for the $n = 1$ traveling wave: at `(ρ, cp, c, a, c₁, c₂) =
(1, 1, 1, 1, -1, 0)`, `travelingWaveLinearCondLambertWSol` is strictly positive and solves
`IsPowerLawDiffusionSol 1 1 1 1` globally for all `x t : ℝ`. -/
theorem isPowerLawDiffusionSol_travelingWaveLinearCondLambertWSol_witness (x t : ℝ) :
    0 < travelingWaveLinearCondLambertWSol 1 1 1 1 (-1) 0 x t ∧
      IsPowerLawDiffusionSol 1 1 1 1
        (travelingWaveLinearCondLambertWSol 1 1 1 1 (-1) 0) x t := by
  have hz : -Real.exp (-1) <
      -(1 / ((-1 : ℝ) * 1)) *
        Real.exp (-1 - (1 * 1 * 1 : ℝ) ^ 2 / ((-1) * 1 ^ 2) * (x + 1 * t + 0)) := by
    have hpos : 0 < -(1 / ((-1 : ℝ) * 1)) *
        Real.exp (-1 - (1 * 1 * 1 : ℝ) ^ 2 / ((-1) * 1 ^ 2) * (x + 1 * t + 0)) := by
      rw [show -(1 / ((-1 : ℝ) * 1)) = 1 by norm_num, one_mul]
      exact Real.exp_pos _
    linarith [Real.exp_pos (-1 : ℝ)]
  exact ⟨travelingWaveLinearCondLambertWShape_pos (by norm_num) hz,
    isPowerLawDiffusionSol_travelingWaveLinearCondLambertWSol
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz⟩

/-! ### Case `n = -1` closed-form solution -/

/-- Closed-form traveling wave profile for $n = -1$ (Eq. (33), line 542):
$g(\omega) = e^{-(\omega + c_2)/(c_1 a)} / (c_1 \rho c_p c \, e^{-(\omega + c_2)/(c_1 a)} - 1)$. -/
noncomputable def travelingWaveNegOneShape (ρ cp c a c₁ c₂ ω : ℝ) : ℝ :=
  Real.exp (-(ω + c₂) / (c₁ * a)) /
    (c₁ * ρ * cp * c * Real.exp (-(ω + c₂) / (c₁ * a)) - 1)

/-- Pointwise evaluation of `travelingWaveNegOneShape`. -/
@[simp]
theorem travelingWaveNegOneShape_apply (ρ cp c a c₁ c₂ ω : ℝ) :
    travelingWaveNegOneShape ρ cp c a c₁ c₂ ω =
      Real.exp (-(ω + c₂) / (c₁ * a)) /
        (c₁ * ρ * cp * c * Real.exp (-(ω + c₂) / (c₁ * a)) - 1) := by
  rfl

/-- Closed-form concentration field $C(x,t)$ for $n = -1$:
$C(x,t) = e^{-((x + c t) + c_2)/(c_1 a)} /
  (c_1 \rho c_p c \, e^{-((x + c t) + c_2)/(c_1 a)} - 1)$. -/
noncomputable def travelingWaveNegOneSol (ρ cp c a c₁ c₂ x t : ℝ) : ℝ :=
  travelingWaveNegOneShape ρ cp c a c₁ c₂ (x + c * t)

/-- `travelingWaveNegOneSol` is the traveling wave Ansatz applied to `travelingWaveNegOneShape`. -/
theorem travelingWaveNegOneSol_eq_ansatz (ρ cp c a c₁ c₂ : ℝ) :
    travelingWaveNegOneSol ρ cp c a c₁ c₂ =
      travelingWaveAnsatz c (travelingWaveNegOneShape ρ cp c a c₁ c₂) := by
  rfl

/-- Pointwise evaluation of `travelingWaveNegOneSol`. -/
@[simp]
theorem travelingWaveNegOneSol_apply (ρ cp c a c₁ c₂ x t : ℝ) :
    travelingWaveNegOneSol ρ cp c a c₁ c₂ x t =
      travelingWaveNegOneShape ρ cp c a c₁ c₂ (x + c * t) := by
  rfl

/-- Strict positivity of `travelingWaveNegOneShape` on the positive-denominator locus. -/
theorem travelingWaveNegOneShape_pos {ρ cp c a c₁ c₂ ω : ℝ}
    (hden : 0 < c₁ * ρ * cp * c * Real.exp (-(ω + c₂) / (c₁ * a)) - 1) :
    0 < travelingWaveNegOneShape ρ cp c a c₁ c₂ ω :=
  div_pos (Real.exp_pos _) hden

private lemma hasDerivAt_travelingWaveNegOneExp (c₁ a c₂ ω : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Real.exp (-(ξ + c₂) / (c₁ * a)))
      (-(1 / (c₁ * a)) * Real.exp (-(ω + c₂) / (c₁ * a))) ω := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ -(ξ + c₂) / (c₁ * a)) (-(1 / (c₁ * a))) ω :=
    (((hasDerivAt_id ω).add_const c₂).neg.div_const (c₁ * a)).congr_deriv (by ring)
  exact hlin.exp.congr_deriv (by ring)

private lemma hasDerivAt_travelingWaveNegOneShape {ρ cp c a c₁ c₂ ω : ℝ}
    (hc₁ : c₁ ≠ 0) (ha : a ≠ 0)
    (hden : c₁ * ρ * cp * c * Real.exp (-(ω + c₂) / (c₁ * a)) - 1 ≠ 0) :
    HasDerivAt (travelingWaveNegOneShape ρ cp c a c₁ c₂)
      (Real.exp (-(ω + c₂) / (c₁ * a)) /
        (c₁ * a * (c₁ * ρ * cp * c * Real.exp (-(ω + c₂) / (c₁ * a)) - 1) ^ 2)) ω := by
  have hexp := hasDerivAt_travelingWaveNegOneExp c₁ a c₂ ω
  have hbot := (hexp.const_mul (c₁ * ρ * cp * c)).sub_const 1
  refine ((hexp.div hbot hden).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hc₁a : c₁ * a ≠ 0 := mul_ne_zero hc₁ ha
  field_simp [hc₁, ha, hc₁a, hden]
  ring

private lemma hasDerivAt_deriv_travelingWaveNegOneShape {ρ cp c a c₁ c₂ ω : ℝ}
    (hc₁ : c₁ ≠ 0) (ha : a ≠ 0)
    (hden : c₁ * ρ * cp * c * Real.exp (-(ω + c₂) / (c₁ * a)) - 1 ≠ 0) :
    HasDerivAt (deriv (travelingWaveNegOneShape ρ cp c a c₁ c₂))
      (Real.exp (-(ω + c₂) / (c₁ * a)) *
        (c₁ * ρ * cp * c * Real.exp (-(ω + c₂) / (c₁ * a)) + 1) /
        ((c₁ * a) ^ 2 * (c₁ * ρ * cp * c * Real.exp (-(ω + c₂) / (c₁ * a)) - 1) ^ 3)) ω := by
  have hcont : Continuous (fun ξ : ℝ ↦ c₁ * ρ * cp * c * Real.exp (-(ξ + c₂) / (c₁ * a)) - 1) := by
    fun_prop
  have hev : deriv (travelingWaveNegOneShape ρ cp c a c₁ c₂) =ᶠ[𝓝 ω]
      fun ξ ↦ Real.exp (-(ξ + c₂) / (c₁ * a)) /
        (c₁ * a * (c₁ * ρ * cp * c * Real.exp (-(ξ + c₂) / (c₁ * a)) - 1) ^ 2) := by
    filter_upwards [hcont.continuousAt.eventually_ne hden] with ξ hξ
    exact (hasDerivAt_travelingWaveNegOneShape hc₁ ha hξ).deriv
  have hexp := hasDerivAt_travelingWaveNegOneExp c₁ a c₂ ω
  have hlin := (hexp.const_mul (c₁ * ρ * cp * c)).sub_const 1
  have hbot : HasDerivAt
      (fun ξ : ℝ ↦ c₁ * a * (c₁ * ρ * cp * c * Real.exp (-(ξ + c₂) / (c₁ * a)) - 1) ^ 2)
      (c₁ * a * (2 * (c₁ * ρ * cp * c * Real.exp (-(ω + c₂) / (c₁ * a)) - 1) ^ 1 *
        (c₁ * ρ * cp * c * (-(1 / (c₁ * a)) * Real.exp (-(ω + c₂) / (c₁ * a)))))) ω :=
    (hlin.pow 2).const_mul (c₁ * a)
  have hbot_ne : c₁ * a * (c₁ * ρ * cp * c * Real.exp (-(ω + c₂) / (c₁ * a)) - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc₁ ha) (pow_ne_zero 2 hden)
  refine ((hexp.div hbot hbot_ne).congr_of_eventuallyEq hev).congr_deriv ?_
  have hc₁a : c₁ * a ≠ 0 := mul_ne_zero hc₁ ha
  field_simp [hc₁, ha, hc₁a, hden]
  ring

/-- The closed-form profile `travelingWaveNegOneShape` solves the reduced traveling wave ODE at
$n = -1$ whenever $c_1 \ne 0$, $a \ne 0$, and the denominator is positive. -/
theorem isTravelingWavePowerLawODE_travelingWaveNegOneShape {ρ cp c a c₁ c₂ ω : ℝ}
    (hc₁ : c₁ ≠ 0) (ha : a ≠ 0)
    (hden : 0 < c₁ * ρ * cp * c * Real.exp (-(ω + c₂) / (c₁ * a)) - 1) :
    IsTravelingWavePowerLawODE ρ cp c a (-1) (travelingWaveNegOneShape ρ cp c a c₁ c₂) ω := by
  have hg_pos : 0 < travelingWaveNegOneShape ρ cp c a c₁ c₂ ω :=
    travelingWaveNegOneShape_pos hden
  rw [isTravelingWavePowerLawODE_iff,
    (hasDerivAt_travelingWaveNegOneShape hc₁ ha hden.ne').deriv,
    (hasDerivAt_deriv_travelingWaveNegOneShape hc₁ ha hden.ne').deriv]
  have hexp1 : (-1 : ℝ) - 1 = -2 := by norm_num
  rw [hexp1, Real.rpow_neg hg_pos.le 2, Real.rpow_two, Real.rpow_neg_one,
    travelingWaveNegOneShape_apply]
  have hc₁a : c₁ * a ≠ 0 := mul_ne_zero hc₁ ha
  have hexp_ne : Real.exp (-(ω + c₂) / (c₁ * a)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hc₁, ha, hc₁a, hden.ne', hexp_ne]
  ring

/-- The closed-form concentration `travelingWaveNegOneSol` solves the power-law diffusion PDE at
$n = -1$ whenever $c_1 \ne 0$, $a \ne 0$, and the denominator is positive. -/
theorem isPowerLawDiffusionSol_travelingWaveNegOneSol {ρ cp c a c₁ c₂ x t : ℝ}
    (hc₁ : c₁ ≠ 0) (ha : a ≠ 0)
    (hden : 0 < c₁ * ρ * cp * c * Real.exp (-(x + c * t + c₂) / (c₁ * a)) - 1) :
    IsPowerLawDiffusionSol ρ cp a (-1) (travelingWaveNegOneSol ρ cp c a c₁ c₂) x t := by
  rw [travelingWaveNegOneSol_eq_ansatz,
    isPowerLawDiffusionSol_travelingWaveAnsatz_iff
      (travelingWaveNegOneShape_pos hden)
      ?_
      (hasDerivAt_deriv_travelingWaveNegOneShape hc₁ ha hden.ne').differentiableAt]
  · exact isTravelingWavePowerLawODE_travelingWaveNegOneShape hc₁ ha hden
  · have hcont : Continuous
        (fun ω : ℝ ↦ c₁ * ρ * cp * c * Real.exp (-(ω + c₂) / (c₁ * a)) - 1) := by
      fun_prop
    filter_upwards [hcont.continuousAt.eventually_ne hden.ne'] with ω hω
    exact (hasDerivAt_travelingWaveNegOneShape hc₁ ha hω).differentiableAt

/-! ### Non-vacuity and strict positivity on the Figure 3 parameter regime -/

private lemma fig3_den_pos {ρ cp x t : ℝ} (hρcp : ρ * cp = 1) (hxt : x + t < Real.log 10) :
    0 < 10 * ρ * cp * 1 * Real.exp (-(x + 1 * t + 0) / (10 * 0.1)) - 1 := by
  have harg : -(x + 1 * t + 0) / (10 * 0.1) = -(x + t) := by ring
  have h10 : 10 * ρ * cp * 1 = 10 := by linear_combination 10 * hρcp
  rw [harg, h10]
  have hexp : (10 : ℝ)⁻¹ < Real.exp (-(x + t)) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 10), ← Real.exp_neg]
    exact Real.exp_lt_exp.mpr (neg_lt_neg hxt)
  linarith

/-- Strict positivity of `travelingWaveNegOneSol` on the Figure 3 parameter
regime $c_2 = 0, \rho c_p = 1, c = 1, c_1 = 10, a = 0.1$ throughout $x + t < \ln 10$. -/
theorem travelingWaveNegOneSol_fig3_pos {ρ cp x t : ℝ}
    (hρcp : ρ * cp = 1) (hxt : x + t < Real.log 10) :
    0 < travelingWaveNegOneSol ρ cp 1 0.1 10 0 x t :=
  travelingWaveNegOneShape_pos (fig3_den_pos hρcp hxt)

/-- PDE satisfaction for `travelingWaveNegOneSol` on the Figure 3 parameter
regime $c_2 = 0, \rho c_p = 1, c = 1, c_1 = 10, a = 0.1$ for all $x + t < \ln 10$. -/
theorem isPowerLawDiffusionSol_travelingWaveNegOneSol_fig3 {ρ cp x t : ℝ}
    (hρcp : ρ * cp = 1) (hxt : x + t < Real.log 10) :
    IsPowerLawDiffusionSol ρ cp 0.1 (-1) (travelingWaveNegOneSol ρ cp 1 0.1 10 0) x t :=
  isPowerLawDiffusionSol_travelingWaveNegOneSol
    (by norm_num) (by norm_num) (fig3_den_pos hρcp hxt)

/-- Joint strict positivity and PDE satisfaction on the Figure 3 plot domain
$(x, t) \in [-1, 1] \times [0, 1]$ with $c_2 = 0, \rho c_p = 1, c = 1, c_1 = 10, a = 0.1$. -/
theorem isPowerLawDiffusionSol_travelingWaveNegOneSol_fig3_box {ρ cp x t : ℝ}
    (hρcp : ρ * cp = 1) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < travelingWaveNegOneSol ρ cp 1 0.1 10 0 x t ∧
      IsPowerLawDiffusionSol ρ cp 0.1 (-1) (travelingWaveNegOneSol ρ cp 1 0.1 10 0) x t := by
  have htwo_lt_log10 : (2 : ℝ) < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10)]
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      have h2 : (2 : ℝ) = 1 + 1 := by norm_num
      rw [h2, Real.exp_add]
    have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have he1_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
    nlinarith
  have hxt : x + t < Real.log 10 := by linarith [hx.2, ht.2]
  exact ⟨travelingWaveNegOneSol_fig3_pos hρcp hxt,
    isPowerLawDiffusionSol_travelingWaveNegOneSol_fig3 hρcp hxt⟩

end Papers.arxiv_2310_01466
